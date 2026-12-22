#![forbid(unsafe_code)]

//! Deterministic zero-`libc` static ELF64 ARM64 container emitter & structural
//! validator (Lock 3 §1.3, §3.6).
//!
//! Layout:
//! - Static `ET_EXEC` (`e_type = 2`), `EM_AARCH64` (`e_machine = 0x00B7`),
//!   fixed base `0x0040_0000`, **`p_align = 0x10000` (64 KiB)**, `e_shnum = 0`,
//!   zero `PT_INTERP`, zero `PT_DYNAMIC`, zero timestamps/UUIDs.
//! - 3 W^X `PT_LOAD` segments (`R`, `RX`, `RW`) + `PT_GNU_STACK` (NX `RW`):
//!   - `LOAD 0` (`PF_R = 4`): file `0x0`, vaddr `0x400000`, ELF header + 4 Phdrs + `.rodata`
//!   - `LOAD 1` (`PF_R | PF_X = 5`): file `0x10000`, vaddr `0x410000`, `.text` (`_start`)
//!   - `LOAD 2` (`PF_R | PF_W = 6`): file `data_off`, vaddr `0x400000 + data_off`, `.data` + `.bss`
//!   - `PT_GNU_STACK` (`0x6474e551`): `PF_R | PF_W = 6` (NX)
//! - Canonical dual-family digest under `WRELA-V2-NATIVE-BIN\0`
//!   (`target_id = 0x0003`, `format_id = 1`).
//!
//! Zero `unsafe`, zero `.unwrap()`, zero `.expect()`, zero `panic!`.

use std::fmt;

use holw_sdk::v2::{hv2_tagged, Digest128};

use crate::spec_loader::{FORMAT_ID_ELF64, TARGET_ID_LINUX_ARM64};

pub const ELF64_BASE_VADDR: u64 = 0x0040_0000;
pub const ELF64_PAGE_ALIGN: u64 = 0x0001_0000; // 64 KiB (Lock 3 §3.6)
pub const ELF64_EHDR_SIZE: usize = 64;
pub const ELF64_PHDR_SIZE: usize = 56;
pub const ELF64_PHDR_COUNT: u16 = 4;
pub const ELF64_RODATA_OFFSET: u64 = 0x0200;
pub const ELF64_RODATA_VADDR: u64 = ELF64_BASE_VADDR + ELF64_RODATA_OFFSET;
pub const ELF64_TEXT_OFFSET: u64 = ELF64_PAGE_ALIGN; // 0x10000
pub const ELF64_TEXT_VADDR: u64 = ELF64_BASE_VADDR + ELF64_TEXT_OFFSET; // 0x410000

pub const EM_AARCH64: u16 = 0x00B7;
pub const ET_EXEC: u16 = 2;
pub const PT_LOAD: u32 = 1;
pub const PT_DYNAMIC: u32 = 2;
pub const PT_INTERP: u32 = 3;
pub const PT_GNU_STACK: u32 = 0x6474_E551;
pub const PF_X: u32 = 1;
pub const PF_W: u32 = 2;
pub const PF_R: u32 = 4;

/// Lock 3 §1.3 domain tag for native binary digests.
pub const TAG_NATIVE_BIN: &[u8] = b"WRELA-V2-NATIVE-BIN\0";

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ElfError {
    EmptyCode,
    UnalignedCode(usize),
    RodataTooLarge(usize),
    InvalidHeader(String),
    InvalidPhdr(String),
}

impl fmt::Display for ElfError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::EmptyCode => write!(f, "ELF64 .text section must be non-empty"),
            Self::UnalignedCode(n) => write!(f, "ARM64 .text size {n} is not a multiple of 4"),
            Self::RodataTooLarge(n) => write!(f, ".rodata size {n} exceeds first 64 KiB page"),
            Self::InvalidHeader(s) => write!(f, "invalid ELF64 header: {s}"),
            Self::InvalidPhdr(s) => write!(f, "invalid ELF64 program header: {s}"),
        }
    }
}

impl std::error::Error for ElfError {}

/// Complete emitted static zero-`libc` ELF64 ARM64 artifact.
#[derive(Debug, Clone)]
pub struct Elf64Image {
    pub bytes: Vec<u8>,
    pub entry_vaddr: u64,
    pub rodata_vaddr: u64,
    pub text_offset: u64,
    pub text_vaddr: u64,
    pub text_len: u64,
    pub data_offset: u64,
    pub data_vaddr: u64,
    pub data_filesz: u64,
    pub data_memsz: u64,
    pub digest: Digest128,
}

const fn align_up(val: u64, align: u64) -> u64 {
    if align == 0 {
        return val;
    }
    (val + align - 1) & !(align - 1)
}

/// Computes the Lock 3 §1.3 `WRELA-V2-NATIVE-BIN\0` dual-family digest for a
/// `linux_arm64` static ELF64 image (`target_id = 0x0003`, `format_id = 1`).
pub fn compute_native_bin_digest(image_bytes: &[u8]) -> Digest128 {
    let mut payload = Vec::with_capacity(12 + image_bytes.len());
    payload.extend_from_slice(&TARGET_ID_LINUX_ARM64.to_le_bytes());
    payload.push(FORMAT_ID_ELF64);
    payload.push(0u8);
    payload.extend_from_slice(&(image_bytes.len() as u64).to_le_bytes());
    payload.extend_from_slice(image_bytes);
    hv2_tagged(TAG_NATIVE_BIN, &payload)
}

/// Computes the virtual address of the `.data` segment for a `.text` of `text_len` bytes.
pub const fn compute_data_vaddr(text_len: usize) -> u64 {
    let data_offset = align_up(ELF64_TEXT_OFFSET + text_len as u64, ELF64_PAGE_ALIGN);
    ELF64_BASE_VADDR + data_offset
}

/// Emits a deterministic static zero-`libc` ELF64 ARM64 executable (`ET_EXEC`,
/// `EM_AARCH64`, `p_align = 0x10000`, 3 W^X `PT_LOAD`s + NX `PT_GNU_STACK`).
pub fn emit_static_elf64_arm64(
    rodata: &[u8],
    text: &[u8],
    data: &[u8],
    bss_len: u64,
) -> Result<Elf64Image, ElfError> {
    if text.is_empty() {
        return Err(ElfError::EmptyCode);
    }
    if text.len() % 4 != 0 {
        return Err(ElfError::UnalignedCode(text.len()));
    }
    let ro_end = ELF64_RODATA_OFFSET + rodata.len() as u64;
    if ro_end > ELF64_TEXT_OFFSET {
        return Err(ElfError::RodataTooLarge(rodata.len()));
    }

    let text_len = text.len() as u64;
    let data_offset = align_up(ELF64_TEXT_OFFSET + text_len, ELF64_PAGE_ALIGN);
    let data_vaddr = ELF64_BASE_VADDR + data_offset;
    let data_filesz = data.len() as u64;
    // Always reserve at least one page of RW memory so LOAD 2 has nonzero memsz.
    let data_memsz = align_up((data_filesz + bss_len).max(4096), 4096);
    let total_file_len = (data_offset + data_filesz) as usize;

    let mut img = vec![0u8; total_file_len];

    // ---- 64-byte ELF64 header ----
    img[0..4].copy_from_slice(&[0x7F, b'E', b'L', b'F']);
    img[4] = 2; // EI_CLASS = ELFCLASS64
    img[5] = 1; // EI_DATA = ELFDATA2LSB
    img[6] = 1; // EI_VERSION = EV_CURRENT
    img[7] = 0; // EI_OSABI = ELFOSABI_NONE (SYSV)
    // [8..16) zero padding
    write_le16(&mut img, 16, ET_EXEC);
    write_le16(&mut img, 18, EM_AARCH64);
    write_le32(&mut img, 20, 1); // e_version
    write_le64(&mut img, 24, ELF64_TEXT_VADDR); // e_entry = _start
    write_le64(&mut img, 32, ELF64_EHDR_SIZE as u64); // e_phoff = 64
    write_le64(&mut img, 40, 0); // e_shoff = 0
    write_le32(&mut img, 48, 0); // e_flags = 0
    write_le16(&mut img, 52, ELF64_EHDR_SIZE as u16); // e_ehsize = 64
    write_le16(&mut img, 54, ELF64_PHDR_SIZE as u16); // e_phentsize = 56
    write_le16(&mut img, 56, ELF64_PHDR_COUNT); // e_phnum = 4
    write_le16(&mut img, 58, 0); // e_shentsize = 0
    write_le16(&mut img, 60, 0); // e_shnum = 0
    write_le16(&mut img, 62, 0); // e_shstrndx = 0

    // ---- 4 Program Headers at offset 64 (224 bytes total -> ends at 288 < 0x200) ----
    // Phdr 0: LOAD 0 (PF_R) — header + phdrs + .rodata
    write_phdr(
        &mut img,
        ELF64_EHDR_SIZE,
        PT_LOAD,
        PF_R,
        0,
        ELF64_BASE_VADDR,
        ro_end,
        ro_end,
        ELF64_PAGE_ALIGN,
    );
    // Phdr 1: LOAD 1 (PF_R | PF_X) — .text
    write_phdr(
        &mut img,
        ELF64_EHDR_SIZE + ELF64_PHDR_SIZE,
        PT_LOAD,
        PF_R | PF_X,
        ELF64_TEXT_OFFSET,
        ELF64_TEXT_VADDR,
        text_len,
        text_len,
        ELF64_PAGE_ALIGN,
    );
    // Phdr 2: LOAD 2 (PF_R | PF_W) — .data + .bss
    write_phdr(
        &mut img,
        ELF64_EHDR_SIZE + 2 * ELF64_PHDR_SIZE,
        PT_LOAD,
        PF_R | PF_W,
        data_offset,
        data_vaddr,
        data_filesz,
        data_memsz,
        ELF64_PAGE_ALIGN,
    );
    // Phdr 3: PT_GNU_STACK (PF_R | PF_W, NX)
    write_phdr(
        &mut img,
        ELF64_EHDR_SIZE + 3 * ELF64_PHDR_SIZE,
        PT_GNU_STACK,
        PF_R | PF_W,
        0,
        0,
        0,
        0,
        16,
    );

    // ---- Copy section payloads ----
    let ro_start = ELF64_RODATA_OFFSET as usize;
    img[ro_start..ro_start + rodata.len()].copy_from_slice(rodata);
    let txt_start = ELF64_TEXT_OFFSET as usize;
    img[txt_start..txt_start + text.len()].copy_from_slice(text);
    let dat_start = data_offset as usize;
    img[dat_start..dat_start + data.len()].copy_from_slice(data);

    let digest = compute_native_bin_digest(&img);

    Ok(Elf64Image {
        bytes: img,
        entry_vaddr: ELF64_TEXT_VADDR,
        rodata_vaddr: ELF64_RODATA_VADDR,
        text_offset: ELF64_TEXT_OFFSET,
        text_vaddr: ELF64_TEXT_VADDR,
        text_len,
        data_offset,
        data_vaddr,
        data_filesz,
        data_memsz,
        digest,
    })
}

/// Validates every Lock 3 §3.6 static ELF64 ARM64 container invariant on raw bytes,
/// returning `(text_file_offset, text_len)` on success.
pub fn validate_elf64_arm64(img: &[u8]) -> Result<(usize, usize), ElfError> {
    if img.len() < ELF64_EHDR_SIZE + 4 * ELF64_PHDR_SIZE {
        return Err(ElfError::InvalidHeader("image truncated".into()));
    }
    if &img[0..4] != b"\x7fELF" {
        return Err(ElfError::InvalidHeader("bad ELF magic".into()));
    }
    if img[4] != 2 || img[5] != 1 || img[6] != 1 {
        return Err(ElfError::InvalidHeader("must be ELF64 LE v1".into()));
    }
    let e_type = rd_le16(img, 16);
    let e_machine = rd_le16(img, 18);
    let e_entry = rd_le64(img, 24);
    let e_phoff = rd_le64(img, 32);
    let e_phentsize = rd_le16(img, 54);
    let e_phnum = rd_le16(img, 56);
    let e_shnum = rd_le16(img, 60);

    if e_type != ET_EXEC {
        return Err(ElfError::InvalidHeader(format!(
            "expected ET_EXEC (2), got {e_type}"
        )));
    }
    if e_machine != EM_AARCH64 {
        return Err(ElfError::InvalidHeader(format!(
            "expected EM_AARCH64 (0xB7), got 0x{e_machine:x}"
        )));
    }
    if e_phoff != 64 || e_phentsize != 56 || e_phnum != 4 || e_shnum != 0 {
        return Err(ElfError::InvalidHeader(format!(
            "unexpected phoff={e_phoff} phentsize={e_phentsize} phnum={e_phnum} shnum={e_shnum}"
        )));
    }

    let mut load_count = 0usize;
    let mut saw_gnu_stack = false;
    let mut text_slice: Option<(usize, usize)> = None;

    for idx in 0..usize::from(e_phnum) {
        let off = (e_phoff as usize) + idx * ELF64_PHDR_SIZE;
        let p_type = rd_le32(img, off);
        let p_flags = rd_le32(img, off + 4);
        let p_offset = rd_le64(img, off + 8);
        let p_vaddr = rd_le64(img, off + 16);
        let p_filesz = rd_le64(img, off + 32);
        let p_memsz = rd_le64(img, off + 40);
        let p_align = rd_le64(img, off + 48);

        if p_type == PT_INTERP || p_type == PT_DYNAMIC {
            return Err(ElfError::InvalidPhdr(format!(
                "forbidden dynamic phdr p_type={p_type}"
            )));
        }
        if p_type == PT_LOAD {
            if (p_flags & (PF_W | PF_X)) == (PF_W | PF_X) {
                return Err(ElfError::InvalidPhdr(format!(
                    "W^X violation in PT_LOAD[{idx}]: flags=0x{p_flags:x}"
                )));
            }
            if p_align != ELF64_PAGE_ALIGN {
                return Err(ElfError::InvalidPhdr(format!(
                    "PT_LOAD[{idx}] p_align=0x{p_align:x} != 0x10000"
                )));
            }
            if p_offset % p_align != p_vaddr % p_align {
                return Err(ElfError::InvalidPhdr(format!(
                    "PT_LOAD[{idx}] offset/vaddr alignment mismatch"
                )));
            }
            if p_offset.saturating_add(p_filesz) > img.len() as u64 || p_filesz > p_memsz {
                return Err(ElfError::InvalidPhdr(format!(
                    "PT_LOAD[{idx}] out of image bounds"
                )));
            }
            if load_count == 0 && (p_vaddr != ELF64_BASE_VADDR || p_flags != PF_R) {
                return Err(ElfError::InvalidPhdr(
                    "LOAD 0 must be PF_R at 0x400000".into(),
                ));
            }
            if load_count == 1 {
                if p_flags != (PF_R | PF_X) {
                    return Err(ElfError::InvalidPhdr("LOAD 1 must be PF_R|PF_X".into()));
                }
                if e_entry < p_vaddr || e_entry >= p_vaddr + p_filesz {
                    return Err(ElfError::InvalidPhdr("e_entry outside LOAD 1".into()));
                }
                if p_filesz % 4 != 0 || p_filesz == 0 {
                    return Err(ElfError::InvalidPhdr("LOAD 1 .text invalid length".into()));
                }
                text_slice = Some((p_offset as usize, p_filesz as usize));
            }
            if load_count == 2 && p_flags != (PF_R | PF_W) {
                return Err(ElfError::InvalidPhdr("LOAD 2 must be PF_R|PF_W".into()));
            }
            load_count += 1;
        } else if p_type == PT_GNU_STACK {
            if (p_flags & PF_X) != 0 {
                return Err(ElfError::InvalidPhdr("PT_GNU_STACK must be NX".into()));
            }
            saw_gnu_stack = true;
        } else {
            return Err(ElfError::InvalidPhdr(format!(
                "unexpected phdr p_type=0x{p_type:x}"
            )));
        }
    }

    if load_count != 3 || !saw_gnu_stack {
        return Err(ElfError::InvalidPhdr(
            "expected exactly 3 PT_LOAD + 1 PT_GNU_STACK".into(),
        ));
    }

    text_slice.ok_or_else(|| ElfError::InvalidPhdr("missing LOAD 1 text slice".into()))
}

#[allow(clippy::too_many_arguments)]
fn write_phdr(
    buf: &mut [u8],
    off: usize,
    p_type: u32,
    p_flags: u32,
    p_offset: u64,
    p_vaddr: u64,
    p_filesz: u64,
    p_memsz: u64,
    p_align: u64,
) {
    write_le32(buf, off, p_type);
    write_le32(buf, off + 4, p_flags);
    write_le64(buf, off + 8, p_offset);
    write_le64(buf, off + 16, p_vaddr);
    write_le64(buf, off + 24, p_vaddr); // p_paddr == p_vaddr
    write_le64(buf, off + 32, p_filesz);
    write_le64(buf, off + 40, p_memsz);
    write_le64(buf, off + 48, p_align);
}

fn write_le16(buf: &mut [u8], off: usize, v: u16) {
    buf[off..off + 2].copy_from_slice(&v.to_le_bytes());
}

fn write_le32(buf: &mut [u8], off: usize, v: u32) {
    buf[off..off + 4].copy_from_slice(&v.to_le_bytes());
}

fn write_le64(buf: &mut [u8], off: usize, v: u64) {
    buf[off..off + 8].copy_from_slice(&v.to_le_bytes());
}

fn rd_le16(buf: &[u8], off: usize) -> u16 {
    u16::from_le_bytes([buf[off], buf[off + 1]])
}

fn rd_le32(buf: &[u8], off: usize) -> u32 {
    u32::from_le_bytes([buf[off], buf[off + 1], buf[off + 2], buf[off + 3]])
}

fn rd_le64(buf: &[u8], off: usize) -> u64 {
    u64::from_le_bytes([
        buf[off],
        buf[off + 1],
        buf[off + 2],
        buf[off + 3],
        buf[off + 4],
        buf[off + 5],
        buf[off + 6],
        buf[off + 7],
    ])
}
