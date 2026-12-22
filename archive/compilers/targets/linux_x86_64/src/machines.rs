//! Canonical standalone zero-`libc` Linux `x86_64` ELF64 machine builders
//! (`Seats`, `Store`, `DurableStore`, `ArxCrypto`, leaky negative controls, and
//! batched 58-op silicon differential conformance runners).
//!
//! Every emitted instruction belongs strictly to `specs/targets/linux_x86_64/isa.hol`
//! (58 instructions) and `specs/targets/linux_x86_64/syscalls.hol` (20 syscalls).

use holw_sdk::v2::HashV2;

use crate::elf::{
    build_static_elf64, emit_exit_group, emit_start_prologue, predict_layout, BuiltElf64,
    USER_RODATA_VADDR,
};
use crate::isa::{emit_guarded_div_r, emit_guarded_idiv_r, encode_instr, nr, Cc, Reg, X64Instr, Xmm};
use crate::{TargetError, TAG_V2_DISK_BLK};

/// Emits a `write(1, buf_addr_reg, len)` stdout syscall.
fn emit_write_stdout(buf_reg: Reg, len: u64, out: &mut Vec<u8>) {
    if buf_reg != Reg::Rsi {
        encode_instr(
            X64Instr::MovRr {
                dst: Reg::Rsi,
                src: buf_reg,
            },
            out,
        );
    }
    encode_instr(
        X64Instr::MovRi64 {
            dst: Reg::Rdi,
            imm: 1,
        },
        out,
    );
    encode_instr(
        X64Instr::MovRi64 {
            dst: Reg::Rdx,
            imm: len,
        },
        out,
    );
    encode_instr(
        X64Instr::MovRi64 {
            dst: Reg::Rax,
            imm: nr::WRITE,
        },
        out,
    );
    encode_instr(X64Instr::Syscall, out);
}

/// Emits a single `Seats` bitset booking attempt (`seat_idx` in `0..64`, bitset in `R12`):
/// if bit `seat_idx` is already set -> `R13` stays unchanged (double-booking rejected!),
/// else sets bit `seat_idx` in `R12` and increments booking counter `R13`.
/// Strictly branchless constant-time via `SHL` + `TEST` + `OR` + `CMOVcc`!
fn emit_seats_book_op(seat_idx: u8, out: &mut Vec<u8>) {
    // r8 = 1 << seat_idx
    encode_instr(X64Instr::MovRi64 { dst: Reg::R8, imm: 1 }, out);
    encode_instr(
        X64Instr::ShlRi8 {
            dst: Reg::R8,
            imm: seat_idx & 63,
        },
        out,
    );
    // r9 = r13 + 1 (computed via LEA so flags stay untouched, or before TEST)
    encode_instr(
        X64Instr::LeaRbDisp {
            dst: Reg::R9,
            base: Reg::R13,
            disp: 1,
        },
        out,
    );
    // test r12, r8 -> ZF=1 iff seat is free
    encode_instr(
        X64Instr::TestRr {
            lhs: Reg::R12,
            rhs: Reg::R8,
        },
        out,
    );
    // cmove r13, r9 (increment count ONLY if seat was free!)
    encode_instr(
        X64Instr::CmovccRr {
            cc: Cc::E,
            dst: Reg::R13,
            src: Reg::R9,
        },
        out,
    );
    // r12 |= r8 (idempotent when already booked)
    encode_instr(
        X64Instr::OrRr {
            dst: Reg::R12,
            src: Reg::R8,
        },
        out,
    );
}

/// Emits a `Seats` release attempt (`seat_idx` in `0..64`, bitset in `R12`):
/// clears bit `seat_idx` in `R12` and decrements `R13` iff seat was booked.
fn emit_seats_release_op(seat_idx: u8, out: &mut Vec<u8>) {
    encode_instr(X64Instr::MovRi64 { dst: Reg::R8, imm: 1 }, out);
    encode_instr(
        X64Instr::ShlRi8 {
            dst: Reg::R8,
            imm: seat_idx & 63,
        },
        out,
    );
    // r9 = r13 - 1 via LEA (does not clobber flags)
    encode_instr(
        X64Instr::LeaRbDisp {
            dst: Reg::R9,
            base: Reg::R13,
            disp: -1,
        },
        out,
    );
    encode_instr(
        X64Instr::TestRr {
            lhs: Reg::R12,
            rhs: Reg::R8,
        },
        out,
    );
    // cmovne r13, r9 (decrement count ONLY if seat was booked!)
    encode_instr(
        X64Instr::CmovccRr {
            cc: Cc::Ne,
            dst: Reg::R13,
            src: Reg::R9,
        },
        out,
    );
    // r8 = !r8 (via xor with -1); r12 &= r8
    encode_instr(
        X64Instr::MovRi64 {
            dst: Reg::R10,
            imm: u64::MAX,
        },
        out,
    );
    encode_instr(
        X64Instr::XorRr {
            dst: Reg::R8,
            src: Reg::R10,
        },
        out,
    );
    encode_instr(
        X64Instr::AndRr {
            dst: Reg::R12,
            src: Reg::R8,
        },
        out,
    );
}

/// Compiles the canonical `Seats` `.wrela` machine to a standalone zero-`libc` static
/// Linux `x86_64` ELF64 binary.
///
/// Runs sequence: `book(3), book(7), book(3) [dup rejected], book(15), release(7), book(7)`:
/// Final bitset = `(1<<3) | (1<<7) | (1<<15) = 0x8088`, final booked count = `3`.
/// Writes 16-byte LE `[bitset: u64, booked_count: u64]` to `stdout` and exits `0`.
pub fn build_seats_elf64() -> Result<BuiltElf64, TargetError> {
    let emit_body = |data_vaddr: u64| -> Vec<u8> {
        let mut text = Vec::new();
        emit_start_prologue(&mut text);
        encode_instr(
            X64Instr::XorRr {
                dst: Reg::R12,
                src: Reg::R12,
            },
            &mut text,
        );
        encode_instr(
            X64Instr::XorRr {
                dst: Reg::R13,
                src: Reg::R13,
            },
            &mut text,
        );
        emit_seats_book_op(3, &mut text);
        emit_seats_book_op(7, &mut text);
        emit_seats_book_op(3, &mut text); // double-booking rejected!
        emit_seats_book_op(15, &mut text);
        emit_seats_release_op(7, &mut text);
        emit_seats_book_op(7, &mut text);

        // Store [r12, r13] at data_vaddr and write(1, data_vaddr, 16)
        encode_instr(
            X64Instr::MovRi64 {
                dst: Reg::Rbx,
                imm: data_vaddr,
            },
            &mut text,
        );
        encode_instr(
            X64Instr::Store64 {
                base: Reg::Rbx,
                disp: 0,
                src: Reg::R12,
            },
            &mut text,
        );
        encode_instr(
            X64Instr::Store64 {
                base: Reg::Rbx,
                disp: 8,
                src: Reg::R13,
            },
            &mut text,
        );
        emit_write_stdout(Reg::Rbx, 16, &mut text);
        encode_instr(
            X64Instr::XorRr {
                dst: Reg::Rdi,
                src: Reg::Rdi,
            },
            &mut text,
        );
        emit_exit_group(Reg::Rdi, &mut text);
        text
    };

    let draft = emit_body(0x0040_2000);
    let (_tv, dv) = predict_layout(0, draft.len());
    let text = emit_body(dv);
    build_static_elf64(&[], &text, &[], 4096)
}

/// Compiles the canonical `Store` `.wrela` machine to a standalone zero-`libc` static
/// Linux `x86_64` ELF64 binary.
///
/// Maintains a deterministic 16-slot KV table in `.bss`:
/// `put(2, 0x1122334455667788), put(5, 0xCAFEBABE), put(2, 0xDEADBEEF01020304)`
/// then reads `slot[2]` and `slot[5]` and writes `[slot[2], slot[5]]` (16 bytes LE) to `stdout`.
pub fn build_store_elf64() -> Result<BuiltElf64, TargetError> {
    let emit_body = |data_vaddr: u64| -> Vec<u8> {
        let mut text = Vec::new();
        emit_start_prologue(&mut text);
        encode_instr(
            X64Instr::MovRi64 {
                dst: Reg::Rbx,
                imm: data_vaddr,
            },
            &mut text,
        );
        // put(2, 0x1122334455667788)
        encode_instr(
            X64Instr::MovRi64 {
                dst: Reg::R8,
                imm: 0x1122_3344_5566_7788,
            },
            &mut text,
        );
        encode_instr(
            X64Instr::Store64 {
                base: Reg::Rbx,
                disp: 16,
                src: Reg::R8,
            },
            &mut text,
        );
        // put(5, 0xCAFEBABE)
        encode_instr(
            X64Instr::MovRi64 {
                dst: Reg::R9,
                imm: 0x0000_0000_CAFE_BABE,
            },
            &mut text,
        );
        encode_instr(
            X64Instr::Store64 {
                base: Reg::Rbx,
                disp: 40,
                src: Reg::R9,
            },
            &mut text,
        );
        // overwrite put(2, 0xDEADBEEF01020304)
        encode_instr(
            X64Instr::MovRi64 {
                dst: Reg::R8,
                imm: 0xDEAD_BEEF_0102_0304,
            },
            &mut text,
        );
        encode_instr(
            X64Instr::Store64 {
                base: Reg::Rbx,
                disp: 16,
                src: Reg::R8,
            },
            &mut text,
        );
        // get(2) -> data[128], get(5) -> data[136]
        encode_instr(
            X64Instr::LoadU64 {
                dst: Reg::R12,
                base: Reg::Rbx,
                disp: 16,
            },
            &mut text,
        );
        encode_instr(
            X64Instr::LoadU64 {
                dst: Reg::R13,
                base: Reg::Rbx,
                disp: 40,
            },
            &mut text,
        );
        encode_instr(
            X64Instr::Store64 {
                base: Reg::Rbx,
                disp: 128,
                src: Reg::R12,
            },
            &mut text,
        );
        encode_instr(
            X64Instr::Store64 {
                base: Reg::Rbx,
                disp: 136,
                src: Reg::R13,
            },
            &mut text,
        );
        encode_instr(
            X64Instr::LeaRbDisp {
                dst: Reg::Rsi,
                base: Reg::Rbx,
                disp: 128,
            },
            &mut text,
        );
        emit_write_stdout(Reg::Rsi, 16, &mut text);
        encode_instr(
            X64Instr::XorRr {
                dst: Reg::Rdi,
                src: Reg::Rdi,
            },
            &mut text,
        );
        emit_exit_group(Reg::Rdi, &mut text);
        text
    };

    let draft = emit_body(0x0040_2000);
    let (_tv, dv) = predict_layout(0, draft.len());
    let text = emit_body(dv);
    build_static_elf64(&[], &text, &[], 4096)
}

/// Frames a `PosixDisk` hash-chained record per Lock 3 §1.3 & §2.2:
/// `magic("WLOG") || le64(epoch) || le64(seq) || prev_digest[128] || le32(len) || payload || record_digest[128]`.
pub fn encode_wlog_record(
    epoch: u64,
    seq: u64,
    prev_digest: &[u8; 128],
    payload: &[u8],
) -> Vec<u8> {
    let mut h = HashV2::new_tagged(TAG_V2_DISK_BLK);
    h.update(&epoch.to_le_bytes());
    h.update(&seq.to_le_bytes());
    h.update(prev_digest);
    h.update(&(payload.len() as u32).to_le_bytes());
    h.update(payload);
    let rec_digest = h.finalize();

    let mut out = Vec::with_capacity(4 + 8 + 8 + 128 + 4 + payload.len() + 128);
    out.extend_from_slice(b"WLOG");
    out.extend_from_slice(&epoch.to_le_bytes());
    out.extend_from_slice(&seq.to_le_bytes());
    out.extend_from_slice(prev_digest);
    out.extend_from_slice(&(payload.len() as u32).to_le_bytes());
    out.extend_from_slice(payload);
    out.extend_from_slice(&rec_digest.0);
    out
}

/// Configuration knobs for `build_durable_store_elf64_variant` (used for both the genuine
/// `DurableStore` machine and the negative-control variants omitting `fsync(tmp)` / `fsync(dir)`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DurableProtocolConfig {
    pub include_fsync_tmp: bool,
    pub include_fsync_dir: bool,
}

impl Default for DurableProtocolConfig {
    fn default() -> Self {
        Self {
            include_fsync_tmp: true,
            include_fsync_dir: true,
        }
    }
}

/// Compiles the canonical `DurableStore` `.wrela` machine implementing the exact `PosixDisk`
/// atomic-write durability protocol:
/// `openat(dir_fd, "state.tmp", O_WRONLY|O_CREAT|O_TRUNC, 0644)` ->
/// `write(tmp_fd, wlog_record)` ->
/// `fsync(tmp_fd)` ->
/// `close(tmp_fd)` ->
/// `renameat(dir_fd, "state.tmp", dir_fd, "state.wlog")` ->
/// `fsync(dir_fd)` ->
/// `close(dir_fd)` ->
/// `write(1, "DURABLE_OK\n")` -> `exit_group(0)`!
///
/// Takes the target directory path as `argv[1]` (falls back to `"."` when `argc < 2`).
pub fn build_durable_store_elf64(payload: &[u8]) -> Result<BuiltElf64, TargetError> {
    build_durable_store_elf64_variant(payload, DurableProtocolConfig::default())
}

/// Variant builder allowing negative controls (`include_fsync_tmp=false` or `include_fsync_dir=false`).
pub fn build_durable_store_elf64_variant(
    payload: &[u8],
    cfg: DurableProtocolConfig,
) -> Result<BuiltElf64, TargetError> {
    let record = encode_wlog_record(1, 1, &[0u8; 128], payload);
    let mut rodata = Vec::new();
    let dot_off = rodata.len();
    rodata.extend_from_slice(b".\0");
    let tmp_off = rodata.len();
    rodata.extend_from_slice(b"state.tmp\0");
    let tgt_off = rodata.len();
    rodata.extend_from_slice(b"state.wlog\0");
    let ok_off = rodata.len();
    let ok_msg = b"DURABLE_OK\n";
    rodata.extend_from_slice(ok_msg);
    let rec_off = rodata.len();
    rodata.extend_from_slice(&record);

    let dot_vaddr = USER_RODATA_VADDR + dot_off as u64;
    let tmp_vaddr = USER_RODATA_VADDR + tmp_off as u64;
    let tgt_vaddr = USER_RODATA_VADDR + tgt_off as u64;
    let ok_vaddr = USER_RODATA_VADDR + ok_off as u64;
    let rec_vaddr = USER_RODATA_VADDR + rec_off as u64;

    let mut text = Vec::new();
    emit_start_prologue(&mut text);

    // Load dir_path pointer from initial stack (`RBP` holds original `RSP`):
    // argc = [RBP+0]; dir_path = (argc >= 2) ? [RBP+16] : dot_vaddr
    encode_instr(
        X64Instr::LoadU64 {
            dst: Reg::R8,
            base: Reg::Rbp,
            disp: 0,
        },
        &mut text,
    );
    encode_instr(
        X64Instr::MovRi64 {
            dst: Reg::R14,
            imm: dot_vaddr,
        },
        &mut text,
    );
    encode_instr(X64Instr::CmpRi32 { lhs: Reg::R8, imm: 2 }, &mut text);
    let mut load_argv1 = Vec::new();
    encode_instr(
        X64Instr::LoadU64 {
            dst: Reg::R14,
            base: Reg::Rbp,
            disp: 16,
        },
        &mut load_argv1,
    );
    encode_instr(
        X64Instr::JccRel32 {
            cc: Cc::B,
            rel: load_argv1.len() as i32,
        },
        &mut text,
    );
    text.extend_from_slice(&load_argv1);

    // 1. Open target directory: dir_fd = openat(AT_FDCWD, dir_path, O_RDONLY | O_DIRECTORY, 0)
    encode_instr(
        X64Instr::MovRi64 {
            dst: Reg::Rdi,
            imm: nr::AT_FDCWD as u64,
        },
        &mut text,
    );
    encode_instr(
        X64Instr::MovRr {
            dst: Reg::Rsi,
            src: Reg::R14,
        },
        &mut text,
    );
    encode_instr(
        X64Instr::MovRi64 {
            dst: Reg::Rdx,
            imm: nr::O_RDONLY | nr::O_DIRECTORY,
        },
        &mut text,
    );
    encode_instr(
        X64Instr::XorRr {
            dst: Reg::R10,
            src: Reg::R10,
        },
        &mut text,
    );
    encode_instr(
        X64Instr::MovRi64 {
            dst: Reg::Rax,
            imm: nr::OPENAT,
        },
        &mut text,
    );
    encode_instr(X64Instr::Syscall, &mut text);
    // Fail closed if dir_fd < 0
    emit_fail_closed_on_neg_rax(&mut text);
    encode_instr(
        X64Instr::MovRr {
            dst: Reg::R12,
            src: Reg::Rax,
        },
        &mut text,
    ); // R12 = dir_fd

    // 2. Open temp file inside dir_fd: openat(dir_fd, "state.tmp", O_WRONLY|O_CREAT|O_TRUNC, 0644)
    encode_instr(
        X64Instr::MovRr {
            dst: Reg::Rdi,
            src: Reg::R12,
        },
        &mut text,
    );
    encode_instr(
        X64Instr::MovRi64 {
            dst: Reg::Rsi,
            imm: tmp_vaddr,
        },
        &mut text,
    );
    encode_instr(
        X64Instr::MovRi64 {
            dst: Reg::Rdx,
            imm: nr::O_WRONLY | nr::O_CREAT | nr::O_TRUNC,
        },
        &mut text,
    );
    encode_instr(
        X64Instr::MovRi64 {
            dst: Reg::R10,
            imm: 0o644,
        },
        &mut text,
    );
    encode_instr(
        X64Instr::MovRi64 {
            dst: Reg::Rax,
            imm: nr::OPENAT,
        },
        &mut text,
    );
    encode_instr(X64Instr::Syscall, &mut text);
    emit_fail_closed_on_neg_rax(&mut text);
    encode_instr(
        X64Instr::MovRr {
            dst: Reg::R13,
            src: Reg::Rax,
        },
        &mut text,
    ); // R13 = tmp_fd

    // 3. write(tmp_fd, rec_vaddr, record.len())
    encode_instr(
        X64Instr::MovRr {
            dst: Reg::Rdi,
            src: Reg::R13,
        },
        &mut text,
    );
    encode_instr(
        X64Instr::MovRi64 {
            dst: Reg::Rsi,
            imm: rec_vaddr,
        },
        &mut text,
    );
    encode_instr(
        X64Instr::MovRi64 {
            dst: Reg::Rdx,
            imm: record.len() as u64,
        },
        &mut text,
    );
    encode_instr(
        X64Instr::MovRi64 {
            dst: Reg::Rax,
            imm: nr::WRITE,
        },
        &mut text,
    );
    encode_instr(X64Instr::Syscall, &mut text);
    emit_fail_closed_on_neg_rax(&mut text);

    // 4. fsync(tmp_fd)
    if cfg.include_fsync_tmp {
        encode_instr(
            X64Instr::MovRr {
                dst: Reg::Rdi,
                src: Reg::R13,
            },
            &mut text,
        );
        encode_instr(
            X64Instr::MovRi64 {
                dst: Reg::Rax,
                imm: nr::FSYNC,
            },
            &mut text,
        );
        encode_instr(X64Instr::Syscall, &mut text);
        emit_fail_closed_on_neg_rax(&mut text);
    }

    // 5. close(tmp_fd)
    encode_instr(
        X64Instr::MovRr {
            dst: Reg::Rdi,
            src: Reg::R13,
        },
        &mut text,
    );
    encode_instr(
        X64Instr::MovRi64 {
            dst: Reg::Rax,
            imm: nr::CLOSE,
        },
        &mut text,
    );
    encode_instr(X64Instr::Syscall, &mut text);

    // 6. renameat(dir_fd, "state.tmp", dir_fd, "state.wlog")
    encode_instr(
        X64Instr::MovRr {
            dst: Reg::Rdi,
            src: Reg::R12,
        },
        &mut text,
    );
    encode_instr(
        X64Instr::MovRi64 {
            dst: Reg::Rsi,
            imm: tmp_vaddr,
        },
        &mut text,
    );
    encode_instr(
        X64Instr::MovRr {
            dst: Reg::Rdx,
            src: Reg::R12,
        },
        &mut text,
    );
    encode_instr(
        X64Instr::MovRi64 {
            dst: Reg::R10,
            imm: tgt_vaddr,
        },
        &mut text,
    );
    encode_instr(
        X64Instr::MovRi64 {
            dst: Reg::Rax,
            imm: nr::RENAMEAT,
        },
        &mut text,
    );
    encode_instr(X64Instr::Syscall, &mut text);
    emit_fail_closed_on_neg_rax(&mut text);

    // 7. fsync(dir_fd)
    if cfg.include_fsync_dir {
        encode_instr(
            X64Instr::MovRr {
                dst: Reg::Rdi,
                src: Reg::R12,
            },
            &mut text,
        );
        encode_instr(
            X64Instr::MovRi64 {
                dst: Reg::Rax,
                imm: nr::FSYNC,
            },
            &mut text,
        );
        encode_instr(X64Instr::Syscall, &mut text);
        emit_fail_closed_on_neg_rax(&mut text);
    }

    // 8. close(dir_fd)
    encode_instr(
        X64Instr::MovRr {
            dst: Reg::Rdi,
            src: Reg::R12,
        },
        &mut text,
    );
    encode_instr(
        X64Instr::MovRi64 {
            dst: Reg::Rax,
            imm: nr::CLOSE,
        },
        &mut text,
    );
    encode_instr(X64Instr::Syscall, &mut text);

    // 9. write(1, "DURABLE_OK\n", 11) + exit_group(0)
    encode_instr(
        X64Instr::MovRi64 {
            dst: Reg::Rsi,
            imm: ok_vaddr,
        },
        &mut text,
    );
    emit_write_stdout(Reg::Rsi, ok_msg.len() as u64, &mut text);
    encode_instr(
        X64Instr::XorRr {
            dst: Reg::Rdi,
            src: Reg::Rdi,
        },
        &mut text,
    );
    emit_exit_group(Reg::Rdi, &mut text);

    build_static_elf64(&rodata, &text, &[], 4096)
}

fn emit_fail_closed_on_neg_rax(out: &mut Vec<u8>) {
    // if (rax as i64) < 0 { exit_group(1); }
    let mut err_exit = Vec::new();
    encode_instr(
        X64Instr::MovRi64 {
            dst: Reg::Rdi,
            imm: 1,
        },
        &mut err_exit,
    );
    emit_exit_group(Reg::Rdi, &mut err_exit);
    encode_instr(
        X64Instr::CmpRi32 {
            lhs: Reg::Rax,
            imm: 0,
        },
        out,
    );
    encode_instr(
        X64Instr::JccRel32 {
            cc: Cc::Ge,
            rel: err_exit.len() as i32,
        },
        out,
    );
    out.extend_from_slice(&err_exit);
}

/// Compiles a constant-time ARX quarter-round + branchless `CMOVcc` secret select with
/// public-address stack spills `[RSP+off]` (positive CT witness!).
pub fn build_ct_arx_elf64() -> Result<BuiltElf64, TargetError> {
    let mut text = Vec::new();
    // Prologue aligns RSP; RDI/RSI carry secret inputs in CT analysis.
    encode_instr(X64Instr::SubRi32 { dst: Reg::Rsp, imm: 32 }, &mut text);
    // Stack spill secret RDI at [RSP + 0] (allowed by address-vs-value CT rule!)
    encode_instr(
        X64Instr::Store64 {
            base: Reg::Rsp,
            disp: 0,
            src: Reg::Rdi,
        },
        &mut text,
    );
    // ARX quarter round: a += b; d ^= a; d = ror(d, 32); c += d; b ^= c; b = ror(b, 24)
    encode_instr(
        X64Instr::AddRr {
            dst: Reg::Rdi,
            src: Reg::Rsi,
        },
        &mut text,
    );
    encode_instr(
        X64Instr::XorRr {
            dst: Reg::R8,
            src: Reg::Rdi,
        },
        &mut text,
    );
    encode_instr(X64Instr::RorRi8 { dst: Reg::R8, imm: 32 }, &mut text);
    encode_instr(
        X64Instr::AddRr {
            dst: Reg::R9,
            src: Reg::R8,
        },
        &mut text,
    );
    encode_instr(
        X64Instr::XorRr {
            dst: Reg::Rsi,
            src: Reg::R9,
        },
        &mut text,
    );
    encode_instr(X64Instr::RorRi8 { dst: Reg::Rsi, imm: 24 }, &mut text);
    // Reload spilled secret from [RSP + 0] and branchless select via CMOVcc
    encode_instr(
        X64Instr::LoadU64 {
            dst: Reg::R10,
            base: Reg::Rsp,
            disp: 0,
        },
        &mut text,
    );
    encode_instr(
        X64Instr::CmpRr {
            lhs: Reg::Rdi,
            rhs: Reg::Rsi,
        },
        &mut text,
    );
    encode_instr(
        X64Instr::CmovccRr {
            cc: Cc::E,
            dst: Reg::Rdi,
            src: Reg::R10,
        },
        &mut text,
    );
    // Self-zero secret before exit_group (satisfies NoSecretLeak on syscall!)
    encode_instr(
        X64Instr::XorRr {
            dst: Reg::Rdi,
            src: Reg::Rdi,
        },
        &mut text,
    );
    encode_instr(
        X64Instr::XorRr {
            dst: Reg::Rsi,
            src: Reg::Rsi,
        },
        &mut text,
    );
    encode_instr(
        X64Instr::XorRr {
            dst: Reg::R8,
            src: Reg::R8,
        },
        &mut text,
    );
    encode_instr(
        X64Instr::XorRr {
            dst: Reg::R9,
            src: Reg::R9,
        },
        &mut text,
    );
    encode_instr(
        X64Instr::XorRr {
            dst: Reg::R10,
            src: Reg::R10,
        },
        &mut text,
    );
    encode_instr(X64Instr::AddRi32 { dst: Reg::Rsp, imm: 32 }, &mut text);
    emit_exit_group(Reg::Rdi, &mut text);
    build_static_elf64(&[], &text, &[], 4096)
}

/// Negative CT witness: secret-dependent `Jcc` branch (MUST be rejected!).
pub fn build_leaky_branch_elf64() -> Result<BuiltElf64, TargetError> {
    let mut text = Vec::new();
    encode_instr(X64Instr::CmpRi32 { lhs: Reg::Rdi, imm: 0 }, &mut text);
    encode_instr(X64Instr::JccRel32 { cc: Cc::E, rel: 3 }, &mut text);
    encode_instr(
        X64Instr::AddRr {
            dst: Reg::Rax,
            src: Reg::Rbx,
        },
        &mut text,
    );
    encode_instr(
        X64Instr::XorRr {
            dst: Reg::Rdi,
            src: Reg::Rdi,
        },
        &mut text,
    );
    emit_exit_group(Reg::Rdi, &mut text);
    build_static_elf64(&[], &text, &[], 4096)
}

/// Negative CT witness: secret-indexed `LOAD_U8` (`sbox[secret]`, MUST be rejected!).
pub fn build_leaky_load_elf64() -> Result<BuiltElf64, TargetError> {
    let mut text = Vec::new();
    encode_instr(
        X64Instr::LoadU8 {
            dst: Reg::Rax,
            base: Reg::Rdi,
            disp: 0,
        },
        &mut text,
    );
    encode_instr(
        X64Instr::XorRr {
            dst: Reg::Rdi,
            src: Reg::Rdi,
        },
        &mut text,
    );
    emit_exit_group(Reg::Rdi, &mut text);
    build_static_elf64(&[], &text, &[], 4096)
}

/// Negative CT witness: secret variable-latency `DIV_R` (MUST be rejected!).
pub fn build_leaky_div_elf64() -> Result<BuiltElf64, TargetError> {
    let mut text = Vec::new();
    encode_instr(
        X64Instr::XorRr {
            dst: Reg::Rdx,
            src: Reg::Rdx,
        },
        &mut text,
    );
    encode_instr(X64Instr::DivR { src: Reg::Rdi }, &mut text);
    encode_instr(
        X64Instr::XorRr {
            dst: Reg::Rdi,
            src: Reg::Rdi,
        },
        &mut text,
    );
    emit_exit_group(Reg::Rdi, &mut text);
    build_static_elf64(&[], &text, &[], 4096)
}

/// Standalone guarded `DIV_R` / `IDIV_R` trap test binary (traps with `SIGILL` via `UD2`
/// when `div_by_zero` or `i64::MIN / -1` occurs; otherwise prints quotient+remainder and exits 0).
pub fn build_guarded_div_trap_elf64(
    signed: bool,
    dividend: u64,
    divisor: u64,
) -> Result<BuiltElf64, TargetError> {
    let emit_body = |data_vaddr: u64| -> Result<Vec<u8>, TargetError> {
        let mut text = Vec::new();
        emit_start_prologue(&mut text);
        encode_instr(
            X64Instr::MovRi64 {
                dst: Reg::Rax,
                imm: dividend,
            },
            &mut text,
        );
        encode_instr(
            X64Instr::MovRi64 {
                dst: Reg::Rcx,
                imm: divisor,
            },
            &mut text,
        );
        if signed {
            emit_guarded_idiv_r(Reg::Rcx, Reg::R10, &mut text)?;
        } else {
            encode_instr(
                X64Instr::XorRr {
                    dst: Reg::Rdx,
                    src: Reg::Rdx,
                },
                &mut text,
            );
            emit_guarded_div_r(Reg::Rcx, &mut text);
        }
        encode_instr(
            X64Instr::MovRi64 {
                dst: Reg::Rbx,
                imm: data_vaddr,
            },
            &mut text,
        );
        encode_instr(
            X64Instr::Store64 {
                base: Reg::Rbx,
                disp: 0,
                src: Reg::Rax,
            },
            &mut text,
        );
        encode_instr(
            X64Instr::Store64 {
                base: Reg::Rbx,
                disp: 8,
                src: Reg::Rdx,
            },
            &mut text,
        );
        emit_write_stdout(Reg::Rbx, 16, &mut text);
        encode_instr(
            X64Instr::XorRr {
                dst: Reg::Rdi,
                src: Reg::Rdi,
            },
            &mut text,
        );
        emit_exit_group(Reg::Rdi, &mut text);
        Ok(text)
    };
    let draft = emit_body(0x0040_2000)?;
    let (_tv, dv) = predict_layout(0, draft.len());
    let text = emit_body(dv)?;
    build_static_elf64(&[], &text, &[], 4096)
}

/// One randomized differential conformance test case covering the 58-op `isa.hol` subset.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DiffCase {
    pub init_regs: [u64; 8], // Rax, Rcx, Rdx, Rbx, Rsi, Rdi, R8, R9
    pub init_xmm: [u128; 4], // Xmm0..Xmm3
    pub init_mem64: [u64; 4],
    pub instrs: Vec<X64Instr>,
}

/// Bytes written per conformance case by `build_batch_conformance_elf64`:
/// 8 GP regs (64B) + 4 XMM regs (64B) + 4 mem64 words (32B) = 160 bytes!
pub const DIFF_CASE_OUTPUT_BYTES: usize = 160;

/// Compiles a batch of `DiffCase`s into a single standalone zero-`libc` static Linux `x86_64`
/// ELF64 binary that executes EVERY case natively on real `x86_64` silicon and streams
/// `cases.len() * 160` bytes of exact architectural state to `stdout`!
///
/// Reserved sandbox registers inside `DiffCase::instrs`:
/// - `R15`: points to the 64-byte per-case scratch memory buffer (`data_vaddr + 0`)
/// - `R14`: points to the output buffer write cursor
/// - `R13`: holds base `data_vaddr`
/// - `R12`: holds `text_vaddr` (optional)
///
/// All 8 test GP regs (`Rax, Rcx, Rdx, Rbx, Rsi, Rdi, R8, R9`), `R10`/`R11`, `Rsp`, and
/// `Xmm0..Xmm3` are initialized fresh per case and captured bit-exact after execution!
pub fn build_batch_conformance_elf64(cases: &[DiffCase]) -> Result<BuiltElf64, TargetError> {
    let out_bytes_total = cases.len().saturating_mul(DIFF_CASE_OUTPUT_BYTES);
    // Layout in `.bss`:
    // [0..64):     scratch memory for current case (R15 points here!)
    // [64..128):   XMM init/staging area
    // [128..4096): private stack for PUSH/POP/CALL/RET inside cases
    // [4096..):    output buffer (cases.len() * 160 bytes)
    let bss_len = 4096 + out_bytes_total + 4096;

    let emit_batch = |data_vaddr: u64| -> Vec<u8> {
        let scratch_addr = data_vaddr;
        let xmm_stage_addr = data_vaddr + 64;
        let stack_top_addr = data_vaddr + 4096 - 64;
        let out_base_addr = data_vaddr + 4096;

        let mut text = Vec::with_capacity(cases.len() * 256);
        emit_start_prologue(&mut text);
        encode_instr(
            X64Instr::MovRi64 {
                dst: Reg::R15,
                imm: scratch_addr,
            },
            &mut text,
        );
        encode_instr(
            X64Instr::MovRi64 {
                dst: Reg::R14,
                imm: out_base_addr,
            },
            &mut text,
        );
        encode_instr(
            X64Instr::MovRi64 {
                dst: Reg::R13,
                imm: xmm_stage_addr,
            },
            &mut text,
        );

        let gp_regs = [
            Reg::Rax,
            Reg::Rcx,
            Reg::Rdx,
            Reg::Rbx,
            Reg::Rsi,
            Reg::Rdi,
            Reg::R8,
            Reg::R9,
        ];
        let xmms = [Xmm::Xmm0, Xmm::Xmm1, Xmm::Xmm2, Xmm::Xmm3];

        for case in cases {
            // Reset stack pointer to deterministic sandbox stack top
            encode_instr(
                X64Instr::MovRi64 {
                    dst: Reg::Rsp,
                    imm: stack_top_addr,
                },
                &mut text,
            );
            // Initialize scratch memory [R15 + 0..32)
            for (k, &w) in case.init_mem64.iter().enumerate() {
                encode_instr(X64Instr::MovRi64 { dst: Reg::R10, imm: w }, &mut text);
                encode_instr(
                    X64Instr::Store64 {
                        base: Reg::R15,
                        disp: (k * 8) as i32,
                        src: Reg::R10,
                    },
                    &mut text,
                );
            }
            // Initialize XMM0..XMM3 via R13 staging buffer
            for (k, &xv) in case.init_xmm.iter().enumerate() {
                let lo = xv as u64;
                let hi = (xv >> 64) as u64;
                encode_instr(X64Instr::MovRi64 { dst: Reg::R10, imm: lo }, &mut text);
                encode_instr(X64Instr::MovRi64 { dst: Reg::R11, imm: hi }, &mut text);
                encode_instr(
                    X64Instr::Store64 {
                        base: Reg::R13,
                        disp: 0,
                        src: Reg::R10,
                    },
                    &mut text,
                );
                encode_instr(
                    X64Instr::Store64 {
                        base: Reg::R13,
                        disp: 8,
                        src: Reg::R11,
                    },
                    &mut text,
                );
                encode_instr(
                    X64Instr::MovdquLoad {
                        dst: xmms[k],
                        base: Reg::R13,
                        disp: 0,
                    },
                    &mut text,
                );
            }
            // Clear flags deterministically (`xor r10, r10`)
            encode_instr(
                X64Instr::XorRr {
                    dst: Reg::R10,
                    src: Reg::R10,
                },
                &mut text,
            );
            // Initialize 8 GP regs
            for (k, &val) in case.init_regs.iter().enumerate() {
                encode_instr(
                    X64Instr::MovRi64 {
                        dst: gp_regs[k],
                        imm: val,
                    },
                    &mut text,
                );
            }
            // Execute the randomized instruction sequence!
            for &ins in &case.instrs {
                encode_instr(ins, &mut text);
            }
            // Capture 8 GP regs -> [R14 + 0..64)
            for (k, &r) in gp_regs.iter().enumerate() {
                encode_instr(
                    X64Instr::Store64 {
                        base: Reg::R14,
                        disp: (k * 8) as i32,
                        src: r,
                    },
                    &mut text,
                );
            }
            // Capture XMM0..XMM3 -> [R14 + 64..128)
            for (k, &x) in xmms.iter().enumerate() {
                encode_instr(
                    X64Instr::MovdquStore {
                        base: Reg::R14,
                        disp: (64 + k * 16) as i32,
                        src: x,
                    },
                    &mut text,
                );
            }
            // Capture scratch mem64[0..4] -> [R14 + 128..160)
            for k in 0..4usize {
                encode_instr(
                    X64Instr::LoadU64 {
                        dst: Reg::R10,
                        base: Reg::R15,
                        disp: (k * 8) as i32,
                    },
                    &mut text,
                );
                encode_instr(
                    X64Instr::Store64 {
                        base: Reg::R14,
                        disp: (128 + k * 8) as i32,
                        src: Reg::R10,
                    },
                    &mut text,
                );
            }
            encode_instr(
                X64Instr::AddRi32 {
                    dst: Reg::R14,
                    imm: DIFF_CASE_OUTPUT_BYTES as i32,
                },
                &mut text,
            );
        }

        // Stream entire output buffer to stdout via write(1, out_base_addr, out_bytes_total)
        // Loop in case of partial write!
        encode_instr(
            X64Instr::MovRi64 {
                dst: Reg::R12,
                imm: out_base_addr,
            },
            &mut text,
        );
        encode_instr(
            X64Instr::MovRi64 {
                dst: Reg::Rbx,
                imm: out_bytes_total as u64,
            },
            &mut text,
        );
        let loop_top = text.len();
        encode_instr(X64Instr::CmpRi32 { lhs: Reg::Rbx, imm: 0 }, &mut text);
        let jz_done_pos = text.len();
        encode_instr(X64Instr::JccRel32 { cc: Cc::E, rel: 0 }, &mut text);
        encode_instr(X64Instr::MovRi64 { dst: Reg::Rdi, imm: 1 }, &mut text);
        encode_instr(
            X64Instr::MovRr {
                dst: Reg::Rsi,
                src: Reg::R12,
            },
            &mut text,
        );
        encode_instr(
            X64Instr::MovRr {
                dst: Reg::Rdx,
                src: Reg::Rbx,
            },
            &mut text,
        );
        encode_instr(
            X64Instr::MovRi64 {
                dst: Reg::Rax,
                imm: nr::WRITE,
            },
            &mut text,
        );
        encode_instr(X64Instr::Syscall, &mut text);
        emit_fail_closed_on_neg_rax(&mut text);
        encode_instr(
            X64Instr::AddRr {
                dst: Reg::R12,
                src: Reg::Rax,
            },
            &mut text,
        );
        encode_instr(
            X64Instr::SubRr {
                dst: Reg::Rbx,
                src: Reg::Rax,
            },
            &mut text,
        );
        let jmp_back_end = text.len() + 5;
        let back_rel = (loop_top as i64 - jmp_back_end as i64) as i32;
        encode_instr(X64Instr::JmpRel32 { rel: back_rel }, &mut text);
        let loop_done = text.len();
        // Patch jz_done_pos rel32
        let fwd_rel = (loop_done as i64 - (jz_done_pos + 6) as i64) as i32;
        text[jz_done_pos + 2..jz_done_pos + 6].copy_from_slice(&fwd_rel.to_le_bytes());

        encode_instr(
            X64Instr::XorRr {
                dst: Reg::Rdi,
                src: Reg::Rdi,
            },
            &mut text,
        );
        emit_exit_group(Reg::Rdi, &mut text);
        text
    };

    let draft = emit_batch(0x0040_2000);
    let (_tv, dv) = predict_layout(0, draft.len());
    let text = emit_batch(dv);
    build_static_elf64(&[], &text, &[], bss_len)
}
