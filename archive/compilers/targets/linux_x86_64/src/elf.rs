//! Deterministic zero-`libc` static `ET_EXEC` ELF64 emitter & validator for `linux_x86_64`
//! (Lock 3 §1.2, §1.3, §3.6).
//!
//! Layout:
//! - Fixed base `0x400000`, `e_machine = 0x3E`, `p_align = 0x1000`, `e_shnum = 0`.
//! - Zero `PT_INTERP`, zero `PT_DYNAMIC`, zero relocations, zero timestamps/UUIDs.
//! - Exact 4 Phdrs:
//!   - `PT_LOAD 0` (`PF_R`): ELF64 header (64B) + 4 Phdrs (224B) + `.rodata` (incl. 32B `SIG_IGN` sigaction struct)
//!   - `PT_LOAD 1` (`PF_R | PF_X`): `.text` (`_start` + user code)
//!   - `PT_LOAD 2` (`PF_R | PF_W`): `.data` + `.bss`
//!   - `PT_GNU_STACK` (`PF_R | PF_W`): non-executable stack

use holw_sdk::v2::{Digest128, HashV2};

use crate::isa::{decode_all, encode_instr, nr, Reg, X64Instr};
use crate::{TargetError, FORMAT_ID_ELF64, TAG_V2_NATIVE_BIN, TARGET_ID_LINUX_X86_64};

pub const ELF_BASE_VADDR: u64 = 0x0040_0000;
pub const ELF_PAGE_ALIGN: u64 = 0x1000;
pub const ELF_HDR_SIZE: usize = 64;
pub const ELF_PHDR_SIZE: usize = 56;
pub const ELF_PHDR_COUNT: usize = 4;
pub const ELF_RODATA_START: usize = ELF_HDR_SIZE + ELF_PHDR_SIZE * ELF_PHDR_COUNT; // 288 = 0x120

pub const PT_LOAD: u32 = 1;
pub const PT_DYNAMIC: u32 = 2;
pub const PT_INTERP: u32 = 3;
pub const PT_GNU_STACK: u32 = 0x6474_E551;

pub const PF_X: u32 = 1;
pub const PF_W: u32 = 2;
pub const PF_R: u32 = 4;

/// Fixed `.rodata` offset of the 32-byte `struct kernel_sigaction` (`sa_handler = SIG_IGN (1)`).
pub const SIGACTION_IGN_RODATA_OFF: usize = ELF_RODATA_START;
/// Fixed virtual address of `sa_ign` in `LOAD 0 (PF_R)`.
pub const SIGACTION_IGN_VADDR: u64 = ELF_BASE_VADDR + SIGACTION_IGN_RODATA_OFF as u64;
/// Start of user `.rodata` bytes immediately after the 32-byte `sa_ign` struct.
pub const USER_RODATA_VADDR: u64 = SIGACTION_IGN_VADDR + 32;

/// Built static ELF64 artifact plus exact segment addresses and dual-family digest.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BuiltElf64 {
    pub bytes: Vec<u8>,
    pub entry_vaddr: u64,
    pub rodata_vaddr: u64,
    pub text_off: usize,
    pub text_vaddr: u64,
    pub text_len: usize,
    pub data_off: usize,
    pub data_vaddr: u64,
    pub data_filesz: usize,
    pub data_memsz: usize,
    pub digest: Digest128,
}

/// Validated ELF64 layout returned by `validate_elf64`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Elf64Layout {
    pub entry_vaddr: u64,
    pub text_off: usize,
    pub text_vaddr: u64,
    pub text_len: usize,
    pub data_vaddr: u64,
    pub data_memsz: usize,
    pub n_text_instrs: usize,
}

const fn align_up(v: usize, align: usize) -> usize {
    if align == 0 {
        return v;
    }
    (v + align - 1) & !(align - 1)
}

/// Computes the canonical Lock 3 §1.3 `WRELA-V2-NATIVE-BIN\0` dual-family digest:
/// `H("WRELA-V2-NATIVE-BIN\0", le16(0x0002) || u8(1) || u8(0) || le64(len) || image_bytes)`.
pub fn native_bin_digest(image_bytes: &[u8]) -> Digest128 {
    let mut h = HashV2::new_tagged(TAG_V2_NATIVE_BIN);
    h.update(&TARGET_ID_LINUX_X86_64.to_le_bytes());
    h.update(&[FORMAT_ID_ELF64, 0u8]);
    h.update(&(image_bytes.len() as u64).to_le_bytes());
    h.update(image_bytes);
    h.finalize()
}

/// Emits the mandatory `_start` prologue using strictly the 58-op `isa.hol` subset:
/// 1. Preserves initial Linux stack pointer (`[RSP] = argc`, `[RSP+8] = argv[0]`, ...) in `RBP`.
/// 2. Aligns `RSP` to 16 bytes (`AND RSP, -16`).
/// 3. Installs `rt_sigaction(SIGPIPE=13, &sa_ign, NULL, 8)` (nr `13`) so broken pipes return
///    `-EPIPE` cleanly instead of terminating the process.
pub fn emit_start_prologue(out: &mut Vec<u8>) {
    encode_instr(
        X64Instr::MovRr {
            dst: Reg::Rbp,
            src: Reg::Rsp,
        },
        out,
    );
    encode_instr(
        X64Instr::AndRi32 {
            dst: Reg::Rsp,
            imm: -16,
        },
        out,
    );
    encode_instr(
        X64Instr::MovRi64 {
            dst: Reg::Rax,
            imm: nr::RT_SIGACTION,
        },
        out,
    );
    encode_instr(
        X64Instr::MovRi64 {
            dst: Reg::Rdi,
            imm: nr::SIGPIPE,
        },
        out,
    );
    encode_instr(
        X64Instr::MovRi64 {
            dst: Reg::Rsi,
            imm: SIGACTION_IGN_VADDR,
        },
        out,
    );
    encode_instr(
        X64Instr::XorRr {
            dst: Reg::Rdx,
            src: Reg::Rdx,
        },
        out,
    );
    encode_instr(
        X64Instr::MovRi64 {
            dst: Reg::R10,
            imm: 8,
        },
        out,
    );
    encode_instr(X64Instr::Syscall, out);
}

/// Emits `exit_group(status_reg)` (nr `231`, noreturn) using strictly the 58-op subset.
pub fn emit_exit_group(status_reg: Reg, out: &mut Vec<u8>) {
    if status_reg != Reg::Rdi {
        encode_instr(
            X64Instr::MovRr {
                dst: Reg::Rdi,
                src: status_reg,
            },
            out,
        );
    }
    encode_instr(
        X64Instr::MovRi64 {
            dst: Reg::Rax,
            imm: nr::EXIT_GROUP,
        },
        out,
    );
    encode_instr(X64Instr::Syscall, out);
    encode_instr(X64Instr::Ud2, out);
}

/// Builds a deterministic zero-`libc` static ELF64 executable from pre-assembled sections.
///
/// - `user_rodata`: placed at `USER_RODATA_VADDR` (`0x400140`), immediately after the
///   32-byte `sa_ign` struct (`0x400120`).
/// - `text`: raw machine code (must decode strictly inside the 58-op `isa.hol` subset!).
/// - `data`: initial `.data` bytes placed at `data_vaddr`.
/// - `bss_len`: additional zero-initialized `.bss` bytes after `.data`.
pub fn build_static_elf64(
    user_rodata: &[u8],
    text: &[u8],
    data: &[u8],
    bss_len: usize,
) -> Result<BuiltElf64, TargetError> {
    if text.is_empty() {
        return Err(TargetError::Elf(".text segment must be non-empty".to_string()));
    }
    // Enforce strict 58-op `isa.hol` decoding on every emitted binary!
    let _ = decode_all(text)?;

    let page = ELF_PAGE_ALIGN as usize;
    let ro_filesz = ELF_RODATA_START + 32 + user_rodata.len();
    let text_off = align_up(ro_filesz, page);
    let text_vaddr = ELF_BASE_VADDR + text_off as u64;
    let text_len = text.len();

    let data_off = align_up(text_off + text_len, page);
    let data_vaddr = ELF_BASE_VADDR + data_off as u64;
    let data_filesz = data.len();
    let data_memsz = data_filesz.saturating_add(bss_len).max(page);

    let total_file_len = data_off + data_filesz;
    let mut img = vec![0u8; total_file_len];

    // 1. ELF64 Header (64 bytes)
    img[0..4].copy_from_slice(b"\x7fELF");
    img[4] = 2; // EI_CLASS = ELFCLASS64
    img[5] = 1; // EI_DATA  = ELFDATA2LSB
    img[6] = 1; // EI_VERSION = EV_CURRENT
    img[7] = 0; // EI_OSABI = ELFOSABI_NONE (SysV)
    put_u16(&mut img, 16, 2); // e_type = ET_EXEC
    put_u16(&mut img, 18, 0x3E); // e_machine = EM_X86_64
    put_u32(&mut img, 20, 1); // e_version = 1
    put_u64(&mut img, 24, text_vaddr); // e_entry
    put_u64(&mut img, 32, ELF_HDR_SIZE as u64); // e_phoff = 64
    put_u64(&mut img, 40, 0); // e_shoff = 0
    put_u32(&mut img, 48, 0); // e_flags = 0
    put_u16(&mut img, 52, ELF_HDR_SIZE as u16); // e_ehsize = 64
    put_u16(&mut img, 54, ELF_PHDR_SIZE as u16); // e_phentsize = 56
    put_u16(&mut img, 56, ELF_PHDR_COUNT as u16); // e_phnum = 4
    put_u16(&mut img, 58, 0); // e_shentsize = 0
    put_u16(&mut img, 60, 0); // e_shnum = 0
    put_u16(&mut img, 62, 0); // e_shstrndx = 0

    // 2. Program Headers (4 * 56 = 224 bytes)
    // Phdr 0: LOAD 0 (PF_R) — headers + .rodata
    write_phdr(
        &mut img,
        ELF_HDR_SIZE,
        PT_LOAD,
        PF_R,
        0,
        ELF_BASE_VADDR,
        ro_filesz as u64,
        ro_filesz as u64,
        ELF_PAGE_ALIGN,
    );
    // Phdr 1: LOAD 1 (PF_R | PF_X) — .text
    write_phdr(
        &mut img,
        ELF_HDR_SIZE + ELF_PHDR_SIZE,
        PT_LOAD,
        PF_R | PF_X,
        text_off as u64,
        text_vaddr,
        text_len as u64,
        text_len as u64,
        ELF_PAGE_ALIGN,
    );
    // Phdr 2: LOAD 2 (PF_R | PF_W) — .data + .bss
    write_phdr(
        &mut img,
        ELF_HDR_SIZE + 2 * ELF_PHDR_SIZE,
        PT_LOAD,
        PF_R | PF_W,
        data_off as u64,
        data_vaddr,
        data_filesz as u64,
        data_memsz as u64,
        ELF_PAGE_ALIGN,
    );
    // Phdr 3: PT_GNU_STACK (PF_R | PF_W) — non-executable stack
    write_phdr(
        &mut img,
        ELF_HDR_SIZE + 3 * ELF_PHDR_SIZE,
        PT_GNU_STACK,
        PF_R | PF_W,
        0,
        0,
        0,
        0,
        16,
    );

    // 3. `.rodata`: 32-byte `struct kernel_sigaction` (`sa_handler = SIG_IGN (1)`) + user_rodata
    put_u64(&mut img, SIGACTION_IGN_RODATA_OFF, nr::SIG_IGN);
    img[SIGACTION_IGN_RODATA_OFF + 32..SIGACTION_IGN_RODATA_OFF + 32 + user_rodata.len()]
        .copy_from_slice(user_rodata);

    // 4. `.text`
    img[text_off..text_off + text_len].copy_from_slice(text);

    // 5. `.data`
    if !data.is_empty() {
        img[data_off..data_off + data_filesz].copy_from_slice(data);
    }

    let digest = native_bin_digest(&img);
    Ok(BuiltElf64 {
        bytes: img,
        entry_vaddr: text_vaddr,
        rodata_vaddr: USER_RODATA_VADDR,
        text_off,
        text_vaddr,
        text_len,
        data_off,
        data_vaddr,
        data_filesz,
        data_memsz,
        digest,
    })
}

/// Computes the deterministic `(text_vaddr, data_vaddr)` layout addresses for a given
/// `(user_rodata_len, text_len)` before final code emission (useful for resolving data addresses).
pub const fn predict_layout(user_rodata_len: usize, text_len: usize) -> (u64, u64) {
    let page = ELF_PAGE_ALIGN as usize;
    let ro_filesz = ELF_RODATA_START + 32 + user_rodata_len;
    let text_off = align_up(ro_filesz, page);
    let data_off = align_up(text_off + text_len, page);
    (
        ELF_BASE_VADDR + text_off as u64,
        ELF_BASE_VADDR + data_off as u64,
    )
}

#[allow(clippy::too_many_arguments)]
fn write_phdr(
    img: &mut [u8],
    off: usize,
    p_type: u32,
    p_flags: u32,
    p_offset: u64,
    p_vaddr: u64,
    p_filesz: u64,
    p_memsz: u64,
    p_align: u64,
) {
    put_u32(img, off, p_type);
    put_u32(img, off + 4, p_flags);
    put_u64(img, off + 8, p_offset);
    put_u64(img, off + 16, p_vaddr);
    put_u64(img, off + 24, p_vaddr); // p_paddr = p_vaddr
    put_u64(img, off + 32, p_filesz);
    put_u64(img, off + 40, p_memsz);
    put_u64(img, off + 48, p_align);
}

fn put_u16(buf: &mut [u8], off: usize, v: u16) {
    if let Some(sl) = buf.get_mut(off..off + 2) {
        sl.copy_from_slice(&v.to_le_bytes());
    }
}

fn put_u32(buf: &mut [u8], off: usize, v: u32) {
    if let Some(sl) = buf.get_mut(off..off + 4) {
        sl.copy_from_slice(&v.to_le_bytes());
    }
}

fn put_u64(buf: &mut [u8], off: usize, v: u64) {
    if let Some(sl) = buf.get_mut(off..off + 8) {
        sl.copy_from_slice(&v.to_le_bytes());
    }
}

fn get_u16(buf: &[u8], off: usize) -> Result<u16, TargetError> {
    let sl = buf
        .get(off..off.saturating_add(2))
        .ok_or_else(|| TargetError::Elf("short u16".to_string()))?;
    let arr: [u8; 2] = sl
        .try_into()
        .map_err(|_| TargetError::Elf("u16 conv".to_string()))?;
    Ok(u16::from_le_bytes(arr))
}

fn get_u32(buf: &[u8], off: usize) -> Result<u32, TargetError> {
    let sl = buf
        .get(off..off.saturating_add(4))
        .ok_or_else(|| TargetError::Elf("short u32".to_string()))?;
    let arr: [u8; 4] = sl
        .try_into()
        .map_err(|_| TargetError::Elf("u32 conv".to_string()))?;
    Ok(u32::from_le_bytes(arr))
}

fn get_u64(buf: &[u8], off: usize) -> Result<u64, TargetError> {
    let sl = buf
        .get(off..off.saturating_add(8))
        .ok_or_else(|| TargetError::Elf("short u64".to_string()))?;
    let arr: [u8; 8] = sl
        .try_into()
        .map_err(|_| TargetError::Elf("u64 conv".to_string()))?;
    Ok(u64::from_le_bytes(arr))
}

/// Strictly validates a static zero-`libc` `linux_x86_64` ELF64 image per Lock 3 §3.6,
/// including W^X, NX `PT_GNU_STACK`, `p_align == 0x1000`, zero `PT_INTERP`/`PT_DYNAMIC`,
/// and single-pass 58-op `isa.hol` decoding of `.text`.
pub fn validate_elf64(img: &[u8]) -> Result<Elf64Layout, TargetError> {
    if img.len() < ELF_RODATA_START {
        return Err(TargetError::Elf("ELF64 image shorter than headers".to_string()));
    }
    if &img[0..4] != b"\x7fELF" {
        return Err(TargetError::Elf("bad ELF magic".to_string()));
    }
    if img[4] != 2 || img[5] != 1 || img[6] != 1 {
        return Err(TargetError::Elf("must be ELF64 little-endian v1".to_string()));
    }
    if get_u16(img, 16)? != 2 {
        return Err(TargetError::Elf("e_type must be ET_EXEC (2)".to_string()));
    }
    if get_u16(img, 18)? != 0x3E {
        return Err(TargetError::Elf("e_machine must be EM_X86_64 (0x3E)".to_string()));
    }
    let e_entry = get_u64(img, 24)?;
    let e_phoff = get_u64(img, 32)? as usize;
    let e_phentsize = get_u16(img, 54)? as usize;
    let e_phnum = get_u16(img, 56)? as usize;
    let e_shnum = get_u16(img, 60)?;
    if e_phoff != ELF_HDR_SIZE || e_phentsize != ELF_PHDR_SIZE || e_phnum != ELF_PHDR_COUNT {
        return Err(TargetError::Elf(format!(
            "unexpected phdr geometry: off={e_phoff} entsz={e_phentsize} num={e_phnum}"
        )));
    }
    if e_shnum != 0 {
        return Err(TargetError::Elf(format!("e_shnum must be 0, got {e_shnum}")));
    }

    let mut seen_r = false;
    let mut seen_rx: Option<(usize, u64, usize)> = None;
    let mut seen_rw: Option<(u64, usize)> = None;
    let mut seen_nx_stack = false;

    for i in 0..e_phnum {
        let off = e_phoff + i * e_phentsize;
        let p_type = get_u32(img, off)?;
        let p_flags = get_u32(img, off + 4)?;
        let p_offset = get_u64(img, off + 8)?;
        let p_vaddr = get_u64(img, off + 16)?;
        let p_filesz = get_u64(img, off + 32)?;
        let p_memsz = get_u64(img, off + 40)?;
        let p_align = get_u64(img, off + 48)?;

        if p_type == PT_INTERP || p_type == PT_DYNAMIC {
            return Err(TargetError::Elf(format!(
                "forbidden dynamic phdr type 0x{p_type:x}"
            )));
        }
        if p_type == PT_LOAD {
            if (p_flags & (PF_W | PF_X)) == (PF_W | PF_X) {
                return Err(TargetError::Elf("W^X violation: PT_LOAD is RWX".to_string()));
            }
            if p_align != ELF_PAGE_ALIGN {
                return Err(TargetError::Elf(format!(
                    "PT_LOAD p_align=0x{p_align:x} != 0x1000"
                )));
            }
            if p_offset.saturating_add(p_filesz) > img.len() as u64 {
                return Err(TargetError::Elf("PT_LOAD exceeds image length".to_string()));
            }
            if p_memsz < p_filesz {
                return Err(TargetError::Elf("PT_LOAD memsz < filesz".to_string()));
            }
            match p_flags {
                f if f == PF_R => {
                    if p_vaddr != ELF_BASE_VADDR || p_offset != 0 {
                        return Err(TargetError::Elf("LOAD R must start at 0x400000/off 0".to_string()));
                    }
                    seen_r = true;
                }
                f if f == (PF_R | PF_X) => {
                    seen_rx = Some((p_offset as usize, p_vaddr, p_filesz as usize));
                }
                f if f == (PF_R | PF_W) => {
                    seen_rw = Some((p_vaddr, p_memsz as usize));
                }
                other => {
                    return Err(TargetError::Elf(format!(
                        "unexpected PT_LOAD flags 0x{other:x}"
                    )));
                }
            }
        } else if p_type == PT_GNU_STACK {
            if (p_flags & PF_X) != 0 {
                return Err(TargetError::Elf("PT_GNU_STACK must be NX".to_string()));
            }
            seen_nx_stack = true;
        } else {
            return Err(TargetError::Elf(format!("unexpected phdr type 0x{p_type:x}")));
        }
    }

    if !seen_r || !seen_nx_stack {
        return Err(TargetError::Elf(
            "missing required R PT_LOAD or NX PT_GNU_STACK".to_string(),
        ));
    }
    let (text_off, text_vaddr, text_len) =
        seen_rx.ok_or_else(|| TargetError::Elf("missing RX .text PT_LOAD".to_string()))?;
    let (data_vaddr, data_memsz) =
        seen_rw.ok_or_else(|| TargetError::Elf("missing RW .data PT_LOAD".to_string()))?;
    if e_entry < text_vaddr || e_entry >= text_vaddr.saturating_add(text_len as u64) {
        return Err(TargetError::Elf("e_entry outside RX .text segment".to_string()));
    }

    let text = img
        .get(text_off..text_off.saturating_add(text_len))
        .ok_or_else(|| TargetError::Elf("text slice out of bounds".to_string()))?;
    let decoded = decode_all(text)?;

    Ok(Elf64Layout {
        entry_vaddr: e_entry,
        text_off,
        text_vaddr,
        text_len,
        data_vaddr,
        data_memsz,
        n_text_instrs: decoded.len(),
    })
}
