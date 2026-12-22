#![forbid(unsafe_code)]

//! Lowering canonical `.wrela` machines (`Seats`, `Store`, `DurableStore`),
//! constant-time cryptographic kernels (`CtSelect`, `ArxQuarterRound`), and
//! guarded arithmetic binaries to standalone zero-`libc` Linux ARM64 ELF64
//! executables.
//!
//! Zero `unsafe`, zero `.unwrap()`, zero `.expect()`, zero `panic!`.

use std::fmt;

use crate::elf64::{
    emit_static_elf64_arm64, Elf64Image, ElfError, ELF64_RODATA_VADDR,
};
use crate::isa::{
    enc_add_imm_64, enc_add_reg_64, enc_and_reg_64, enc_ands_reg_64, enc_b_cond, enc_csel_64,
    enc_csinc_64, enc_dsb_ish, enc_eor_reg_64, enc_ldr_x_uimm, enc_lslv_64, enc_mov_reg_64,
    enc_movz_64, enc_mul_64, enc_orr_reg_64, enc_rorv_64, enc_str_x_uimm, enc_sub_imm_64,
    enc_subs_imm_64, Arm64Asm, Arm64Error, Cond, Reg,
};
use crate::runtime::{
    emit_exit_group_imm, emit_posix_disk_atomic_write, emit_start_sigpipe_ign, emit_write_stdout,
};
use crate::spec_loader::LinuxArm64Spec;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CompileError {
    Asm(Arm64Error),
    Elf(ElfError),
    InvalidInput(String),
}

impl From<Arm64Error> for CompileError {
    fn from(e: Arm64Error) -> Self {
        Self::Asm(e)
    }
}

impl From<ElfError> for CompileError {
    fn from(e: ElfError) -> Self {
        Self::Elf(e)
    }
}

impl fmt::Display for CompileError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Asm(e) => write!(f, "ARM64 asm error: {e}"),
            Self::Elf(e) => write!(f, "ELF64 emit error: {e}"),
            Self::InvalidInput(s) => write!(f, "invalid compiler input: {s}"),
        }
    }
}

impl std::error::Error for CompileError {}

/// Compiled standalone ELF64 binary plus section/slice metadata for `K_arm64_eval`.
#[derive(Debug, Clone)]
pub struct CompiledArm64Binary {
    pub name: String,
    pub image: Elf64Image,
    pub code_words: Vec<u32>,
    /// Optional byte range within `.text` covering a constant-time kernel (`(start, len)`).
    pub ct_slice: Option<(u32, u32)>,
    /// Bitmask of initially-secret GP registers for `ct_taint_check`.
    pub ct_init_secret_mask: u32,
    pub require_div_guards: bool,
    pub require_durability: bool,
}

/// Operation in the canonical `Seats` bitset machine (64-seat bitset).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SeatsOp {
    Reserve(u8),
    Release(u8),
}

/// Reference oracle for `Seats` (bitset state + successful-ops count).
pub fn eval_seats_reference(ops: &[SeatsOp]) -> (u64, u64) {
    let mut mask = 0u64;
    let mut ok_count = 0u64;
    for &op in ops {
        match op {
            SeatsOp::Reserve(seat) if seat < 64 => {
                let bit = 1u64 << seat;
                if (mask & bit) == 0 {
                    mask |= bit;
                    ok_count += 1;
                }
            }
            SeatsOp::Release(seat) if seat < 64 => {
                let bit = 1u64 << seat;
                if (mask & bit) != 0 {
                    mask &= !bit;
                    ok_count += 1;
                }
            }
            _ => {}
        }
    }
    (mask, ok_count)
}

/// Lowers the canonical `Seats` bitset machine to a standalone static Linux ARM64 ELF64
/// executable that runs the operation trace, writes `[le64(final_mask), le64(ok_count)]`
/// (16 bytes) to stdout, and exits `0`.
pub fn compile_seats_machine(
    spec: &LinuxArm64Spec,
    ops: &[SeatsOp],
) -> Result<CompiledArm64Binary, CompileError> {
    let mut asm = Arm64Asm::new(spec);
    emit_start_sigpipe_ign(&mut asm, spec)?;

    // X19 = bitset mask (init 0), X20 = ok_count (init 0), X21 = 1
    asm.emit(enc_movz_64(Reg::X19, 0, 0)?)?;
    asm.emit(enc_movz_64(Reg::X20, 0, 0)?)?;
    asm.emit(enc_movz_64(Reg::X21, 1, 0)?)?;

    for &op in ops {
        match op {
            SeatsOp::Reserve(seat) => {
                if seat >= 64 {
                    return Err(CompileError::InvalidInput(format!("seat {seat} >= 64")));
                }
                let skip = asm.new_label();
                asm.emit(enc_movz_64(Reg::X9, u16::from(seat), 0)?)?;
                asm.emit(enc_lslv_64(Reg::X10, Reg::X21, Reg::X9)?)?; // bit = 1 << seat
                asm.emit(enc_ands_reg_64(Reg::XZR, Reg::X19, Reg::X10)?)?;
                asm.emit_b_cond_label(Cond::Ne, skip)?; // already reserved -> no double booking!
                asm.emit(enc_orr_reg_64(Reg::X19, Reg::X19, Reg::X10)?)?;
                asm.emit(enc_add_imm_64(Reg::X20, Reg::X20, 1, false)?)?;
                asm.bind_label(skip)?;
            }
            SeatsOp::Release(seat) => {
                if seat >= 64 {
                    return Err(CompileError::InvalidInput(format!("seat {seat} >= 64")));
                }
                let skip = asm.new_label();
                asm.emit(enc_movz_64(Reg::X9, u16::from(seat), 0)?)?;
                asm.emit(enc_lslv_64(Reg::X10, Reg::X21, Reg::X9)?)?;
                asm.emit(enc_ands_reg_64(Reg::XZR, Reg::X19, Reg::X10)?)?;
                asm.emit_b_cond_label(Cond::Eq, skip)?; // not reserved
                asm.emit(enc_eor_reg_64(Reg::X19, Reg::X19, Reg::X10)?)?;
                asm.emit(enc_add_imm_64(Reg::X20, Reg::X20, 1, false)?)?;
                asm.bind_label(skip)?;
            }
        }
    }

    // Store 16-byte result on 16B-aligned stack and write(1, SP, 16)
    asm.emit(enc_sub_imm_64(Reg::SP, Reg::SP, 16, false)?)?;
    asm.emit(enc_str_x_uimm(Reg::X19, Reg::SP, 0)?)?;
    asm.emit(enc_str_x_uimm(Reg::X20, Reg::SP, 8)?)?;
    asm.emit(enc_add_imm_64(Reg::X1, Reg::SP, 0, false)?)?;
    emit_write_stdout(&mut asm, spec, Reg::X1, 16)?;
    asm.emit(enc_add_imm_64(Reg::SP, Reg::SP, 16, false)?)?;
    emit_exit_group_imm(&mut asm, spec, 0)?;

    let code_words = asm.finish_words()?;
    let text_bytes = words_to_le_bytes(&code_words);
    let image = emit_static_elf64_arm64(&[], &text_bytes, &[], 4096)?;

    Ok(CompiledArm64Binary {
        name: "seats_arm64".into(),
        image,
        code_words,
        ct_slice: None,
        ct_init_secret_mask: 0,
        require_div_guards: false,
        require_durability: false,
    })
}

/// Operation in the canonical `Store` linear-memory key-value machine (8 slots).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StoreOp {
    Put { slot: u8, value: u64 },
    AddToSlot { slot: u8, delta: u64 },
    GetIntoAcc { slot: u8 },
}

/// Reference oracle for `Store` (returns final `(acc, sum_of_8_slots)`).
pub fn eval_store_reference(ops: &[StoreOp]) -> (u64, u64) {
    let mut slots = [0u64; 8];
    let mut acc = 0u64;
    for &op in ops {
        match op {
            StoreOp::Put { slot, value } if slot < 8 => {
                slots[usize::from(slot)] = value;
            }
            StoreOp::AddToSlot { slot, delta } if slot < 8 => {
                let s = usize::from(slot);
                slots[s] = slots[s].wrapping_add(delta);
            }
            StoreOp::GetIntoAcc { slot } if slot < 8 => {
                acc = acc.wrapping_add(slots[usize::from(slot)]);
            }
            _ => {}
        }
    }
    let mut sum = 0u64;
    for v in slots {
        sum = sum.wrapping_add(v);
    }
    (acc, sum)
}

/// Lowers the canonical `Store` machine (8 × `u64` slots on stack-backed `LinMem`)
/// to a standalone static ELF64 ARM64 executable writing `[le64(acc), le64(sum)]` to stdout.
pub fn compile_store_machine(
    spec: &LinuxArm64Spec,
    ops: &[StoreOp],
) -> Result<CompiledArm64Binary, CompileError> {
    let mut asm = Arm64Asm::new(spec);
    emit_start_sigpipe_ign(&mut asm, spec)?;

    // Allocate 80-byte 16B-aligned frame: [SP+0..64) = 8 u64 slots, [SP+64..80) = output
    asm.emit(enc_sub_imm_64(Reg::SP, Reg::SP, 80, false)?)?;
    for slot in 0..8u16 {
        asm.emit(enc_str_x_uimm(Reg::XZR, Reg::SP, slot * 8)?)?;
    }
    asm.emit(enc_movz_64(Reg::X19, 0, 0)?)?; // X19 = acc

    for &op in ops {
        match op {
            StoreOp::Put { slot, value } => {
                if slot >= 8 {
                    return Err(CompileError::InvalidInput(format!("slot {slot} >= 8")));
                }
                asm.emit_mov_imm64(Reg::X9, value)?;
                asm.emit(enc_str_x_uimm(Reg::X9, Reg::SP, u16::from(slot) * 8)?)?;
            }
            StoreOp::AddToSlot { slot, delta } => {
                if slot >= 8 {
                    return Err(CompileError::InvalidInput(format!("slot {slot} >= 8")));
                }
                asm.emit(enc_ldr_x_uimm(Reg::X9, Reg::SP, u16::from(slot) * 8)?)?;
                asm.emit_mov_imm64(Reg::X10, delta)?;
                asm.emit(enc_add_reg_64(Reg::X9, Reg::X9, Reg::X10)?)?;
                asm.emit(enc_str_x_uimm(Reg::X9, Reg::SP, u16::from(slot) * 8)?)?;
            }
            StoreOp::GetIntoAcc { slot } => {
                if slot >= 8 {
                    return Err(CompileError::InvalidInput(format!("slot {slot} >= 8")));
                }
                asm.emit(enc_ldr_x_uimm(Reg::X9, Reg::SP, u16::from(slot) * 8)?)?;
                asm.emit(enc_add_reg_64(Reg::X19, Reg::X19, Reg::X9)?)?;
            }
        }
    }

    // Sum all 8 slots into X20
    asm.emit(enc_movz_64(Reg::X20, 0, 0)?)?;
    for slot in 0..8u16 {
        asm.emit(enc_ldr_x_uimm(Reg::X9, Reg::SP, slot * 8)?)?;
        asm.emit(enc_add_reg_64(Reg::X20, Reg::X20, Reg::X9)?)?;
    }
    asm.emit(enc_str_x_uimm(Reg::X19, Reg::SP, 64)?)?;
    asm.emit(enc_str_x_uimm(Reg::X20, Reg::SP, 72)?)?;
    asm.emit(enc_add_imm_64(Reg::X1, Reg::SP, 64, false)?)?;
    emit_write_stdout(&mut asm, spec, Reg::X1, 16)?;
    asm.emit(enc_add_imm_64(Reg::SP, Reg::SP, 80, false)?)?;
    emit_exit_group_imm(&mut asm, spec, 0)?;

    let code_words = asm.finish_words()?;
    let text_bytes = words_to_le_bytes(&code_words);
    let image = emit_static_elf64_arm64(&[], &text_bytes, &[], 4096)?;

    Ok(CompiledArm64Binary {
        name: "store_arm64".into(),
        image,
        code_words,
        ct_slice: None,
        ct_init_secret_mask: 0,
        require_div_guards: false,
        require_durability: false,
    })
}

/// Lowers the canonical `DurableStore` machine executing the full `PosixDisk`
/// atomic-write durability protocol (`openat -> write -> fsync(tmp) -> close -> renameat -> fsync(dir) -> close`)
/// into a standalone zero-`libc` static ELF64 ARM64 executable.
///
/// `include_fsync_tmp` and `include_fsync_dir` MUST both be `true` for valid durable
/// binaries (exposed as flags so `K_arm64_eval` negative controls can construct
/// missing-`fsync` counterexamples cleanly).
pub fn compile_durable_store_machine(
    spec: &LinuxArm64Spec,
    dir_path: &str,
    tmp_name: &str,
    target_name: &str,
    payload: &[u8],
    include_fsync_tmp: bool,
    include_fsync_dir: bool,
) -> Result<CompiledArm64Binary, CompileError> {
    if dir_path.contains('\0') || tmp_name.contains('\0') || target_name.contains('\0') {
        return Err(CompileError::InvalidInput(
            "paths must not contain interior NUL bytes".into(),
        ));
    }

    // Pack NUL-terminated strings + payload + "ACK\n" into `.rodata`.
    let mut rodata = Vec::new();
    let dir_off = rodata.len() as u64;
    rodata.extend_from_slice(dir_path.as_bytes());
    rodata.push(0);

    let tmp_off = rodata.len() as u64;
    rodata.extend_from_slice(tmp_name.as_bytes());
    rodata.push(0);

    let tgt_off = rodata.len() as u64;
    rodata.extend_from_slice(target_name.as_bytes());
    rodata.push(0);

    let pay_off = rodata.len() as u64;
    rodata.extend_from_slice(payload);

    let ack_off = rodata.len() as u64;
    rodata.extend_from_slice(b"DURABLE_ACK\n");

    let mut asm = Arm64Asm::new(spec);
    emit_start_sigpipe_ign(&mut asm, spec)?;
    emit_posix_disk_atomic_write(
        &mut asm,
        spec,
        ELF64_RODATA_VADDR + dir_off,
        ELF64_RODATA_VADDR + tmp_off,
        ELF64_RODATA_VADDR + tgt_off,
        ELF64_RODATA_VADDR + pay_off,
        payload.len() as u64,
        include_fsync_tmp,
        include_fsync_dir,
    )?;

    // Emit "DURABLE_ACK\n" to stdout ONLY after renameat + fsync(dir).
    asm.emit_mov_imm64(Reg::X1, ELF64_RODATA_VADDR + ack_off)?;
    emit_write_stdout(&mut asm, spec, Reg::X1, 12)?;
    emit_exit_group_imm(&mut asm, spec, 0)?;

    let code_words = asm.finish_words()?;
    let text_bytes = words_to_le_bytes(&code_words);
    let image = emit_static_elf64_arm64(&rodata, &text_bytes, &[], 4096)?;

    Ok(CompiledArm64Binary {
        name: "durable_store_arm64".into(),
        image,
        code_words,
        ct_slice: None,
        ct_init_secret_mask: 0,
        require_div_guards: false,
        require_durability: true,
    })
}

/// Lowers a guarded division & arithmetic kernel exercising explicit `CBZ -> BRK`
/// (`UDIV`) and `INT64_MIN / -1 -> BRK` (`SDIV`) trap parity (Lock 3 Rule 3.4).
pub fn compile_guarded_div_binary(
    spec: &LinuxArm64Spec,
    ua: u64,
    ub: u64,
    sa: i64,
    sb: i64,
    guarded: bool,
) -> Result<CompiledArm64Binary, CompileError> {
    let mut asm = Arm64Asm::new(spec);
    emit_start_sigpipe_ign(&mut asm, spec)?;

    asm.emit_mov_imm64(Reg::X9, ua)?;
    asm.emit_mov_imm64(Reg::X10, ub)?;
    if guarded {
        asm.emit_udiv_guarded(Reg::X11, Reg::X9, Reg::X10)?;
    } else {
        asm.emit(crate::isa::enc_udiv_64(Reg::X11, Reg::X9, Reg::X10)?)?;
    }

    asm.emit_mov_imm64(Reg::X12, sa as u64)?;
    asm.emit_mov_imm64(Reg::X13, sb as u64)?;
    if guarded {
        asm.emit_sdiv_guarded(Reg::X14, Reg::X12, Reg::X13)?;
    } else {
        asm.emit(crate::isa::enc_sdiv_64(Reg::X14, Reg::X12, Reg::X13)?)?;
    }

    asm.emit(enc_sub_imm_64(Reg::SP, Reg::SP, 16, false)?)?;
    asm.emit(enc_str_x_uimm(Reg::X11, Reg::SP, 0)?)?;
    asm.emit(enc_str_x_uimm(Reg::X14, Reg::SP, 8)?)?;
    asm.emit(enc_add_imm_64(Reg::X1, Reg::SP, 0, false)?)?;
    emit_write_stdout(&mut asm, spec, Reg::X1, 16)?;
    asm.emit(enc_add_imm_64(Reg::SP, Reg::SP, 16, false)?)?;
    emit_exit_group_imm(&mut asm, spec, 0)?;

    let code_words = asm.finish_words()?;
    let text_bytes = words_to_le_bytes(&code_words);
    let image = emit_static_elf64_arm64(&[], &text_bytes, &[], 4096)?;

    Ok(CompiledArm64Binary {
        name: "guarded_div_arm64".into(),
        image,
        code_words,
        ct_slice: None,
        ct_init_secret_mask: 0,
        require_div_guards: true,
        require_durability: false,
    })
}

/// Lowers a constant-time ARX quarter-round + branchless `CSEL_64` select with
/// secret stack spills (`[SP + 0]`, `[SP + 8]`) that:
/// - runs live under `qemu-aarch64` with exact bit-identical output, AND
/// - passes `K_arm64_eval`'s `ct_taint_check` (allowing secret `SP` spills!).
pub fn compile_ct_arx_kernel(
    spec: &LinuxArm64Spec,
    secret_a: u64,
    secret_b: u64,
    secret_cond: u64,
) -> Result<CompiledArm64Binary, CompileError> {
    let mut asm = Arm64Asm::new(spec);
    emit_start_sigpipe_ign(&mut asm, spec)?;

    // Setup inputs (X9 = secret_a, X10 = secret_b, X11 = secret_cond; SP public)
    asm.emit(enc_sub_imm_64(Reg::SP, Reg::SP, 32, false)?)?;
    asm.emit_mov_imm64(Reg::X9, secret_a)?;
    asm.emit_mov_imm64(Reg::X10, secret_b)?;
    asm.emit_mov_imm64(Reg::X11, secret_cond)?;
    asm.emit(enc_movz_64(Reg::X12, 13, 0)?)?; // public rotation amount

    // ---- Constant-time verified slice begins here ----
    let ct_start_bytes = asm.pc_bytes() as u32;
    // Spill secret X9 to public SP slot [SP + 0] (ALLOWED by Lock 3 §2.4!)
    asm.emit(enc_str_x_uimm(Reg::X9, Reg::SP, 0)?)?;
    // ARX step: a += b; b ^= a; b = ror(b, 13)
    asm.emit(enc_add_reg_64(Reg::X9, Reg::X9, Reg::X10)?)?;
    asm.emit(enc_eor_reg_64(Reg::X10, Reg::X10, Reg::X9)?)?;
    asm.emit(enc_rorv_64(Reg::X10, Reg::X10, Reg::X12)?)?;
    // Reload original secret_a from public SP slot [SP + 0]
    asm.emit(enc_ldr_x_uimm(Reg::X13, Reg::SP, 0)?)?;
    // Branchless constant-time select using SUBS + CSEL_64 (zero secret branch!)
    asm.emit(enc_subs_imm_64(Reg::XZR, Reg::X11, 0, false)?)?;
    asm.emit(enc_csel_64(Reg::X14, Reg::X9, Reg::X13, Cond::Ne)?)?;
    // CSINC_64 constant-time increment
    asm.emit(enc_csinc_64(Reg::X15, Reg::X14, Reg::X10, Cond::Eq)?)?;
    // Self-zeroing EOR X13, X13, X13 resets X13 to Public
    asm.emit(enc_eor_reg_64(Reg::X13, Reg::X13, Reg::X13)?)?;
    asm.emit(enc_dsb_ish())?;
    let ct_end_bytes = asm.pc_bytes() as u32;
    // ---- Constant-time verified slice ends here ----

    // Write [X14, X15] to stdout
    asm.emit(enc_str_x_uimm(Reg::X14, Reg::SP, 16)?)?;
    asm.emit(enc_str_x_uimm(Reg::X15, Reg::SP, 24)?)?;
    asm.emit(enc_add_imm_64(Reg::X1, Reg::SP, 16, false)?)?;
    emit_write_stdout(&mut asm, spec, Reg::X1, 16)?;
    asm.emit(enc_add_imm_64(Reg::SP, Reg::SP, 32, false)?)?;
    emit_exit_group_imm(&mut asm, spec, 0)?;

    let code_words = asm.finish_words()?;
    let text_bytes = words_to_le_bytes(&code_words);
    let image = emit_static_elf64_arm64(&[], &text_bytes, &[], 4096)?;

    // X9, X10, X11 are Secret (`(1<<9)|(1<<10)|(1<<11)`)
    let secret_mask = (1u32 << 9) | (1u32 << 10) | (1u32 << 11);

    Ok(CompiledArm64Binary {
        name: "ct_arx_arm64".into(),
        image,
        code_words,
        ct_slice: Some((ct_start_bytes, ct_end_bytes - ct_start_bytes)),
        ct_init_secret_mask: secret_mask,
        require_div_guards: false,
        require_durability: false,
    })
}

/// Reference oracle for `compile_ct_arx_kernel`.
pub fn eval_ct_arx_reference(secret_a: u64, secret_b: u64, secret_cond: u64) -> (u64, u64) {
    let a1 = secret_a.wrapping_add(secret_b);
    let b1 = (secret_b ^ a1).rotate_right(13);
    let x14 = if secret_cond != 0 { a1 } else { secret_a };
    let x15 = if secret_cond == 0 {
        x14
    } else {
        b1.wrapping_add(1)
    };
    (x14, x15)
}

/// Helper for building leaky CT negative-control binaries (used by `K_arm64_eval` tests).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CtLeakKind {
    SecretBranchBCond,
    SecretBranchCbz,
    SecretIndexedLoad,
    SecretUdiv,
}

/// Compiles a deliberately leaky ARM64 binary (valid ELF64 + valid 58-op ISA,
/// violating `ConstantTimeSecrets`) to test `K_arm64_eval` negative control NC4.
pub fn compile_ct_leaky_binary(
    spec: &LinuxArm64Spec,
    kind: CtLeakKind,
) -> Result<CompiledArm64Binary, CompileError> {
    let mut asm = Arm64Asm::new(spec);
    emit_start_sigpipe_ign(&mut asm, spec)?;
    asm.emit(enc_sub_imm_64(Reg::SP, Reg::SP, 32, false)?)?;
    asm.emit(enc_movz_64(Reg::X9, 7, 0)?)?; // secret
    asm.emit(enc_movz_64(Reg::X10, 3, 0)?)?; // public

    let ct_start_bytes = asm.pc_bytes() as u32;
    match kind {
        CtLeakKind::SecretBranchBCond => {
            asm.emit(enc_subs_imm_64(Reg::XZR, Reg::X9, 0, false)?)?;
            asm.emit(enc_b_cond(Cond::Eq, 1)?)?;
        }
        CtLeakKind::SecretBranchCbz => {
            asm.emit(crate::isa::enc_cbz_64(Reg::X9, 1)?)?;
        }
        CtLeakKind::SecretIndexedLoad => {
            // addr = SP + (secret & 8) -> base register X11 is Secret!
            asm.emit(enc_movz_64(Reg::X12, 8, 0)?)?;
            asm.emit(enc_and_reg_64(Reg::X11, Reg::X9, Reg::X12)?)?;
            asm.emit(enc_add_imm_64(Reg::X12, Reg::SP, 0, false)?)?;
            asm.emit(enc_add_reg_64(Reg::X11, Reg::X12, Reg::X11)?)?;
            asm.emit(enc_ldr_x_uimm(Reg::X13, Reg::X11, 0)?)?;
        }
        CtLeakKind::SecretUdiv => {
            asm.emit(crate::isa::enc_udiv_64(Reg::X11, Reg::X9, Reg::X10)?)?;
        }
    }
    let ct_end_bytes = asm.pc_bytes() as u32;

    asm.emit(enc_add_imm_64(Reg::SP, Reg::SP, 32, false)?)?;
    emit_exit_group_imm(&mut asm, spec, 0)?;

    let code_words = asm.finish_words()?;
    let text_bytes = words_to_le_bytes(&code_words);
    let image = emit_static_elf64_arm64(&[], &text_bytes, &[], 4096)?;

    Ok(CompiledArm64Binary {
        name: format!("ct_leaky_{kind:?}"),
        image,
        code_words,
        ct_slice: Some((ct_start_bytes, ct_end_bytes - ct_start_bytes)),
        ct_init_secret_mask: 1u32 << 9, // X9 is Secret
        require_div_guards: false,
        require_durability: false,
    })
}

/// Converts a slice of 32-bit ARM64 instruction words into little-endian bytes.
pub fn words_to_le_bytes(words: &[u32]) -> Vec<u8> {
    let mut out = Vec::with_capacity(words.len() * 4);
    for &w in words {
        out.extend_from_slice(&w.to_le_bytes());
    }
    out
}

/// Convenience helper compiling a tiny single-return multiplication/addition binary.
pub fn compile_simple_mul_add(
    spec: &LinuxArm64Spec,
    a: u64,
    b: u64,
    c: u64,
) -> Result<CompiledArm64Binary, CompileError> {
    let mut asm = Arm64Asm::new(spec);
    emit_start_sigpipe_ign(&mut asm, spec)?;
    asm.emit_mov_imm64(Reg::X9, a)?;
    asm.emit_mov_imm64(Reg::X10, b)?;
    asm.emit_mov_imm64(Reg::X11, c)?;
    asm.emit(enc_mul_64(Reg::X12, Reg::X9, Reg::X10)?)?;
    asm.emit(enc_add_reg_64(Reg::X12, Reg::X12, Reg::X11)?)?;
    asm.emit(enc_mov_reg_64(Reg::X0, Reg::X12)?)?;
    asm.emit(enc_sub_imm_64(Reg::SP, Reg::SP, 16, false)?)?;
    asm.emit(enc_str_x_uimm(Reg::X0, Reg::SP, 0)?)?;
    asm.emit(enc_add_imm_64(Reg::X1, Reg::SP, 0, false)?)?;
    emit_write_stdout(&mut asm, spec, Reg::X1, 8)?;
    asm.emit(enc_add_imm_64(Reg::SP, Reg::SP, 16, false)?)?;
    emit_exit_group_imm(&mut asm, spec, 0)?;

    let code_words = asm.finish_words()?;
    let text_bytes = words_to_le_bytes(&code_words);
    let image = emit_static_elf64_arm64(&[], &text_bytes, &[], 4096)?;

    Ok(CompiledArm64Binary {
        name: "simple_mul_add_arm64".into(),
        image,
        code_words,
        ct_slice: None,
        ct_init_secret_mask: 0,
        require_div_guards: false,
        require_durability: false,
    })
}
