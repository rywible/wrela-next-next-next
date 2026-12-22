//! Comprehensive Tier-D Offline PE32+ Structural, ISA, Win64 ABI, Durability,
//! and Security Validator for `windows_x86_64` (Lock 3 §4.1 & §5.2).
//!
//! Enforces every mandatory `windows_x86_64` invariant directly on raw PE32+ bytes:
//! - 64B DOS stub (`MZ`, `e_lfanew = 0x40`), `PE\0\0`, `Machine = 0x8664`, `TimeDateStamp = 0`,
//!   `Magic = 0x020B`, `Subsystem = WINDOWS_CUI (3)`, `SectionAlignment = 0x1000`,
//!   `FileAlignment = 0x200`, `DllCharacteristics = 0x8160`
//! - 3 W^X sections (`.text` RX, `.rdata` R, `.data` RW)
//! - SINGLE-DLL `KERNEL32.dll` IDT/ILT/IAT (rejecting extra DLLs and ANSI `*A` path APIs)
//! - Full `.text` x86_64 instruction decode:
//!   - **BANS raw `SYSCALL` (`0x0F 0x05`)**
//!   - **100% RIP-relative** (zero absolute 64-bit ImageBase addresses)
//!   - **Win64 ABI:** `>= 32`-byte shadow space, `RSP % 16 == 0` strictly prior to every `CALL`,
//!     and callee-saved `RDI`/`RSI` preserved
//!   - **UTF-16LE wide paths** strictly verified for `CreateFileW` & `MoveFileExW`
//!   - **Durability:** `FlushFileBuffers` requires `GENERIC_WRITE (0x40000000)` handle and
//!     `MoveFileExW` requires `MOVEFILE_WRITE_THROUGH (0x08)` (and `0x09` for `DurableStore`).

use std::collections::BTreeMap;

use crate::lower::{WIN_GENERIC_WRITE, WIN_MOVEFILE_ATOMIC_FLAGS, WIN_MOVEFILE_WRITE_THROUGH};
use crate::pe32plus::{
    DOS_MAGIC_MZ, IMAGE_FILE_MACHINE_AMD64, IMAGE_SUBSYSTEM_WINDOWS_CUI, PE32PLUS_MAGIC,
    PE_DLL_CHARS, PE_E_LFANEW, PE_FILE_ALIGNMENT, PE_IMAGE_BASE, PE_SECTION_ALIGNMENT,
    PE_SIGNATURE, SCN_DATA_RW, SCN_RDATA_R, SCN_TEXT_RX,
};
use crate::spec::WindowsTargetSpec;
use crate::x64_enc::decode_utf16le_nul_strict;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PeValidationReport {
    pub imported_dlls: Vec<String>,
    pub imported_symbols: Vec<String>,
    pub decoded_instr_count: usize,
    pub max_shadow_space_bytes: i64,
    pub flush_file_buffers_calls: usize,
    pub move_file_ex_w_write_through_calls: usize,
    pub utf16le_paths_verified: Vec<String>,
}

#[derive(Debug, Clone)]
struct SectionInfo {
    name: String,
    vsize: u32,
    vaddr: u32,
    raw_size: u32,
    raw_off: u32,
    chars: u32,
}

fn read_u16_le(img: &[u8], off: usize) -> Result<u16, String> {
    let sl = img
        .get(off..off + 2)
        .ok_or_else(|| format!("PE OOB read_u16_le at 0x{off:x}"))?;
    Ok(u16::from_le_bytes([sl[0], sl[1]]))
}

fn read_u32_le(img: &[u8], off: usize) -> Result<u32, String> {
    let sl = img
        .get(off..off + 4)
        .ok_or_else(|| format!("PE OOB read_u32_le at 0x{off:x}"))?;
    Ok(u32::from_le_bytes([sl[0], sl[1], sl[2], sl[3]]))
}

fn read_u64_le(img: &[u8], off: usize) -> Result<u64, String> {
    let sl = img
        .get(off..off + 8)
        .ok_or_else(|| format!("PE OOB read_u64_le at 0x{off:x}"))?;
    Ok(u64::from_le_bytes([
        sl[0], sl[1], sl[2], sl[3], sl[4], sl[5], sl[6], sl[7],
    ]))
}

fn read_cstr_at(img: &[u8], off: usize) -> Result<String, String> {
    if off >= img.len() {
        return Err(format!("PE OOB cstr at 0x{off:x}"));
    }
    let end = img[off..]
        .iter()
        .position(|&b| b == 0)
        .ok_or_else(|| format!("unterminated PE cstr at 0x{off:x}"))?;
    String::from_utf8(img[off..off + end].to_vec())
        .map_err(|e| format!("invalid utf8 PE cstr: {e}"))
}

fn rva_to_file_off(sections: &[SectionInfo], rva: u32) -> Result<usize, String> {
    for s in sections {
        let span = s.vsize.max(s.raw_size);
        if rva >= s.vaddr && rva < s.vaddr + span {
            let delta = rva - s.vaddr;
            if delta < s.raw_size {
                return Ok((s.raw_off + delta) as usize);
            }
        }
    }
    Err(format!("RVA 0x{rva:08x} outside PE32+ sections"))
}

/// Validates a raw `windows_x86_64` PE32+ executable against `spec` and Lock 3 §4.1.
pub fn validate_windows_pe32plus(
    img: &[u8],
    spec: &WindowsTargetSpec,
    require_durable_flush_move: bool,
) -> Result<PeValidationReport, String> {
    if img.len() < 0x200 {
        return Err("PE32+ image shorter than 512-byte header".to_string());
    }
    let mz = read_u16_le(img, 0)?;
    if mz != DOS_MAGIC_MZ {
        return Err(format!("invalid DOS MZ magic: 0x{mz:04x}"));
    }
    let e_lfanew = read_u32_le(img, 0x3C)?;
    if e_lfanew != PE_E_LFANEW {
        return Err(format!("expected e_lfanew=0x40, got 0x{e_lfanew:x}"));
    }
    let pe_off = e_lfanew as usize;
    let pe_sig = read_u32_le(img, pe_off)?;
    if pe_sig != PE_SIGNATURE {
        return Err(format!("invalid PE signature: 0x{pe_sig:08x}"));
    }

    // COFF Header
    let coff = pe_off + 4;
    let machine = read_u16_le(img, coff)?;
    if machine != IMAGE_FILE_MACHINE_AMD64 {
        return Err(format!("expected Machine=0x8664, got 0x{machine:04x}"));
    }
    let num_sections = read_u16_le(img, coff + 2)?;
    if num_sections != 3 {
        return Err(format!("expected 3 W^X PE sections, got {num_sections}"));
    }
    let timestamp = read_u32_le(img, coff + 4)?;
    if timestamp != 0 {
        return Err(format!("non-deterministic TimeDateStamp: {timestamp}"));
    }
    let opt_size = read_u16_le(img, coff + 16)?;
    if opt_size < 240 {
        return Err(format!("PE32+ OptionalHeader too small: {opt_size}"));
    }

    // Optional Header
    let opt = coff + 20;
    let opt_magic = read_u16_le(img, opt)?;
    if opt_magic != PE32PLUS_MAGIC {
        return Err(format!("expected PE32+ Magic 0x020B, got 0x{opt_magic:04x}"));
    }
    let image_base = read_u64_le(img, opt + 24)?;
    let sec_align = read_u32_le(img, opt + 32)?;
    let file_align = read_u32_le(img, opt + 36)?;
    let subsystem = read_u16_le(img, opt + 68)?;
    let dll_chars = read_u16_le(img, opt + 70)?;
    if sec_align != PE_SECTION_ALIGNMENT || file_align != PE_FILE_ALIGNMENT {
        return Err(format!(
            "unexpected PE alignments: sec=0x{sec_align:x}, file=0x{file_align:x}"
        ));
    }
    if subsystem != IMAGE_SUBSYSTEM_WINDOWS_CUI {
        return Err(format!("expected Subsystem=WINDOWS_CUI (3), got {subsystem}"));
    }
    if (dll_chars & PE_DLL_CHARS) != PE_DLL_CHARS {
        return Err(format!(
            "missing required DllCharacteristics (0x8160), got 0x{dll_chars:04x}"
        ));
    }

    let idt_rva = read_u32_le(img, opt + 112 + 8)?;
    let idt_size = read_u32_le(img, opt + 112 + 12)?;
    let iat_dir_rva = read_u32_le(img, opt + 112 + 12 * 8)?;
    let _iat_dir_size = read_u32_le(img, opt + 112 + 12 * 8 + 4)?;

    // Section Table
    let sec_base = opt + opt_size as usize;
    let mut sections = Vec::with_capacity(3);
    for i in 0..3usize {
        let sh = sec_base + i * 40;
        let name_bytes = img
            .get(sh..sh + 8)
            .ok_or_else(|| "truncated PE section header".to_string())?;
        let end = name_bytes.iter().position(|&b| b == 0).unwrap_or(8);
        let name = String::from_utf8(name_bytes[..end].to_vec())
            .map_err(|e| format!("invalid section name: {e}"))?;
        let vsize = read_u32_le(img, sh + 8)?;
        let vaddr = read_u32_le(img, sh + 12)?;
        let raw_size = read_u32_le(img, sh + 16)?;
        let raw_off = read_u32_le(img, sh + 20)?;
        let chars = read_u32_le(img, sh + 36)?;
        // Enforce W^X: never BOTH MEM_WRITE (0x80000000) and MEM_EXECUTE (0x20000000)
        if (chars & 0xA000_0000) == 0xA000_0000 {
            return Err(format!("W^X violation on PE section {name}: 0x{chars:08x}"));
        }
        if vaddr % PE_SECTION_ALIGNMENT != 0 || raw_off % PE_FILE_ALIGNMENT != 0 {
            return Err(format!("misaligned PE section {name}"));
        }
        if (raw_off as usize) + (raw_size as usize) > img.len() {
            return Err(format!("PE section {name} exceeds image size"));
        }
        sections.push(SectionInfo {
            name,
            vsize,
            vaddr,
            raw_size,
            raw_off,
            chars,
        });
    }

    let text_sec = sections
        .iter()
        .find(|s| s.name == ".text")
        .ok_or_else(|| "missing .text section".to_string())?;
    let rdata_sec = sections
        .iter()
        .find(|s| s.name == ".rdata")
        .ok_or_else(|| "missing .rdata section".to_string())?;
    let data_sec = sections
        .iter()
        .find(|s| s.name == ".data")
        .ok_or_else(|| "missing .data section".to_string())?;
    if text_sec.chars != SCN_TEXT_RX {
        return Err(format!(".text must be RX (0x60000020), got 0x{:08x}", text_sec.chars));
    }
    if rdata_sec.chars != SCN_RDATA_R {
        return Err(format!(".rdata must be R (0x40000040), got 0x{:08x}", rdata_sec.chars));
    }
    if data_sec.chars != SCN_DATA_RW {
        return Err(format!(".data must be RW (0xC0000040), got 0x{:08x}", data_sec.chars));
    }

    // Parse Import Directory Table (IDT) — enforce SINGLE-DLL KERNEL32.dll + allowed imports!
    if idt_rva == 0 || idt_size < 40 {
        return Err("missing PE32+ Import Directory Table".to_string());
    }
    let idt_off = rva_to_file_off(&sections, idt_rva)?;
    let mut imported_dlls = Vec::new();
    let mut iat_rva_to_sym: BTreeMap<u32, String> = BTreeMap::new();
    let mut imported_symbols = Vec::new();
    let mut d_idx = 0usize;
    loop {
        let entry_off = idt_off + d_idx * 20;
        let orig_first_thunk = read_u32_le(img, entry_off)?;
        let name_rva = read_u32_le(img, entry_off + 12)?;
        let first_thunk = read_u32_le(img, entry_off + 16)?;
        if orig_first_thunk == 0 && name_rva == 0 && first_thunk == 0 {
            break;
        }
        let dll_off = rva_to_file_off(&sections, name_rva)?;
        let dll = read_cstr_at(img, dll_off)?;
        imported_dlls.push(dll.clone());

        // Walk ILT & IAT in lockstep
        let ilt_off = rva_to_file_off(&sections, orig_first_thunk)?;
        let iat_off = rva_to_file_off(&sections, first_thunk)?;
        let mut s_idx = 0usize;
        loop {
            let ilt_val = read_u64_le(img, ilt_off + s_idx * 8)?;
            let iat_val = read_u64_le(img, iat_off + s_idx * 8)?;
            if ilt_val == 0 && iat_val == 0 {
                break;
            }
            if ilt_val != iat_val {
                return Err(format!("ILT/IAT mismatch at slot {s_idx}"));
            }
            if (ilt_val & (1u64 << 63)) != 0 {
                return Err("ordinal imports are banned; must import by name".to_string());
            }
            let hn_off = rva_to_file_off(&sections, ilt_val as u32)?;
            let sym = read_cstr_at(img, hn_off + 2)?;
            if !spec.is_allowed_import(&sym) {
                return Err(format!(
                    "disallowed or banned Win32 import '{sym}' (must be allowed KERNEL32.dll wide API)"
                ));
            }
            let slot_rva = first_thunk + (s_idx as u32) * 8;
            iat_rva_to_sym.insert(slot_rva, sym.clone());
            imported_symbols.push(sym);
            s_idx += 1;
        }
        d_idx += 1;
    }

    if imported_dlls.len() != 1 || imported_dlls[0] != spec.dll_name {
        return Err(format!(
            "PE32+ MUST import ONLY '{}', found DLLs={imported_dlls:?}",
            spec.dll_name
        ));
    }
    if iat_dir_rva == 0 {
        return Err("missing PE32+ IAT data directory".to_string());
    }

    // Decode `.text` bytes strictly against Win64 ABI + `isa.hol` + RIP-relative + UTF-16LE + durability rules!
    let text_start = text_sec.raw_off as usize;
    let text_end = text_start + text_sec.vsize as usize;
    let code = &img[text_start..text_end];

    let mut pos = 0usize;
    let mut decoded_instr_count = 0usize;
    // On Win64 function entry, RSP % 16 == 8 (return address pushed).
    // Track `rsp_offset` relative to initial entry RSP (negative as stack grows downward).
    let mut rsp_offset: i64 = 0;
    let mut shadow_space_bytes: i64 = 0;
    let mut max_shadow_space_bytes: i64 = 0;
    let mut rdi_pushed = false;
    let mut rsi_pushed = false;
    let mut rdi_modified = false;
    let mut rsi_modified = false;

    let mut reg_const: [Option<u64>; 16] = [None; 16];
    let mut reg_rip_rva: [Option<u32>; 16] = [None; 16];
    let mut reg_iat_sym: [Option<String>; 16] = std::array::from_fn(|_| None);
    let mut reg_has_generic_write_handle: [bool; 16] = [false; 16];

    let mut flush_file_buffers_calls = 0usize;
    let mut move_file_ex_w_write_through_calls = 0usize;
    let mut utf16le_paths_verified = Vec::new();
    let mut call_sequence: Vec<String> = Vec::new();

    while pos < code.len() {
        decoded_instr_count += 1;
        let b0 = code[pos];

        // Hard ban on raw SYSCALL (`0x0F 0x05`)!
        if b0 == 0x0F && pos + 1 < code.len() && code[pos + 1] == 0x05 {
            return Err(format!(
                "BANNED raw x86_64 SYSCALL (0x0F 0x05) detected at .text+0x{pos:x}"
            ));
        }

        // Optional REX prefix (0x40..=0x4F)
        let (rex_b, mut cursor) = if (0x40..=0x4F).contains(&b0) {
            (Some(b0), pos + 1)
        } else {
            (None, pos)
        };
        if cursor >= code.len() {
            return Err(format!("truncated instruction after REX at .text+0x{pos:x}"));
        }
        let op = code[cursor];
        let rex_w = rex_b.map_or(false, |r| (r & 0x08) != 0);
        let rex_r = rex_b.map_or(0u8, |r| ((r & 0x04) >> 2) << 3);
        let rex_b_bit = rex_b.map_or(0u8, |r| (r & 0x01) << 3);

        match op {
            // PUSH_R (50+rd)
            0x50..=0x57 => {
                let reg = ((op - 0x50) | rex_b_bit) as usize;
                rsp_offset -= 8;
                if reg == 7 {
                    rdi_pushed = true;
                } else if reg == 6 {
                    rsi_pushed = true;
                }
                cursor += 1;
            }
            // POP_R (58+rd)
            0x58..=0x5F => {
                rsp_offset += 8;
                cursor += 1;
            }
            // RET (C3)
            0xC3 => {
                cursor += 1;
            }
            // MOV_RI64 (48+ B8+rd imm64)
            0xB8..=0xBF if rex_w => {
                let reg = ((op - 0xB8) | rex_b_bit) as usize;
                let imm_bytes = code
                    .get(cursor + 1..cursor + 9)
                    .ok_or_else(|| format!("truncated MOV_RI64 at .text+0x{pos:x}"))?;
                let imm = u64::from_le_bytes([
                    imm_bytes[0], imm_bytes[1], imm_bytes[2], imm_bytes[3],
                    imm_bytes[4], imm_bytes[5], imm_bytes[6], imm_bytes[7],
                ]);
                // Enforce 100% RIP-relative: forbid absolute 64-bit addresses in ImageBase range!
                if imm >= image_base && imm < image_base + 0x1000_0000 {
                    return Err(format!(
                        "absolute 64-bit ImageBase address 0x{imm:016x} in MOV_RI64 at .text+0x{pos:x} violates 100% RIP-relative rule"
                    ));
                }
                if imm >= PE_IMAGE_BASE && imm < PE_IMAGE_BASE + 0x1000_0000 {
                    return Err(format!(
                        "absolute 64-bit address 0x{imm:016x} in MOV_RI64 at .text+0x{pos:x} violates 100% RIP-relative rule"
                    ));
                }
                reg_const[reg] = Some(imm);
                reg_rip_rva[reg] = None;
                reg_iat_sym[reg] = None;
                reg_has_generic_write_handle[reg] = false;
                if reg == 7 {
                    rdi_modified = true;
                } else if reg == 6 {
                    rsi_modified = true;
                }
                cursor += 9;
            }
            // ADD_RI32 / SUB_RI32 / CMP_RI32 (48 81 /0|/5|/7 imm32)
            0x81 if rex_w => {
                let modrm = *code
                    .get(cursor + 1)
                    .ok_or_else(|| format!("truncated 0x81 at .text+0x{pos:x}"))?;
                let ext = (modrm >> 3) & 0x7;
                let rm = ((modrm & 0x7) | rex_b_bit) as usize;
                let imm_b = code
                    .get(cursor + 2..cursor + 6)
                    .ok_or_else(|| format!("truncated 0x81 imm32 at .text+0x{pos:x}"))?;
                let imm = i32::from_le_bytes([imm_b[0], imm_b[1], imm_b[2], imm_b[3]]);
                if rm == 4 {
                    // RSP adjustment
                    if ext == 5 {
                        // SUB RSP, imm
                        rsp_offset -= i64::from(imm);
                        shadow_space_bytes += i64::from(imm);
                        if shadow_space_bytes > max_shadow_space_bytes {
                            max_shadow_space_bytes = shadow_space_bytes;
                        }
                    } else if ext == 0 {
                        // ADD RSP, imm
                        rsp_offset += i64::from(imm);
                        shadow_space_bytes -= i64::from(imm);
                    }
                } else if ext != 7 {
                    reg_const[rm] = None;
                }
                cursor += 6;
            }
            // LEA_RIP (48 8D /r disp32)
            0x8D if rex_w => {
                let modrm = *code
                    .get(cursor + 1)
                    .ok_or_else(|| format!("truncated LEA at .text+0x{pos:x}"))?;
                let reg = (((modrm >> 3) & 0x7) | rex_r) as usize;
                if (modrm & 0xC7) != 0x05 {
                    return Err(format!("expected RIP-relative LEA at .text+0x{pos:x}"));
                }
                let disp_b = code
                    .get(cursor + 2..cursor + 6)
                    .ok_or_else(|| format!("truncated LEA disp32 at .text+0x{pos:x}"))?;
                let disp = i32::from_le_bytes([disp_b[0], disp_b[1], disp_b[2], disp_b[3]]);
                let next_ip_rva = text_sec.vaddr + (cursor + 6) as u32;
                let target_rva = (i64::from(next_ip_rva) + i64::from(disp)) as u32;
                reg_rip_rva[reg] = Some(target_rva);
                reg_const[reg] = None;
                reg_iat_sym[reg] = None;
                if reg == 7 {
                    rdi_modified = true;
                } else if reg == 6 {
                    rsi_modified = true;
                }
                cursor += 6;
            }
            // LOAD_U64 (48 8B /r ...) — supports [RIP+disp32] and [base+disp32]
            0x8B if rex_w => {
                let modrm = *code
                    .get(cursor + 1)
                    .ok_or_else(|| format!("truncated MOV load at .text+0x{pos:x}"))?;
                let reg = (((modrm >> 3) & 0x7) | rex_r) as usize;
                let md = modrm >> 6;
                let rm = modrm & 0x7;
                if md == 0 && rm == 5 {
                    let disp_b = code
                        .get(cursor + 2..cursor + 6)
                        .ok_or_else(|| format!("truncated RIP load disp32 at .text+0x{pos:x}"))?;
                    let disp = i32::from_le_bytes([disp_b[0], disp_b[1], disp_b[2], disp_b[3]]);
                    let next_ip_rva = text_sec.vaddr + (cursor + 6) as u32;
                    let target_rva = (i64::from(next_ip_rva) + i64::from(disp)) as u32;
                    reg_iat_sym[reg] = iat_rva_to_sym.get(&target_rva).cloned();
                    reg_const[reg] = None;
                    reg_rip_rva[reg] = None;
                    cursor += 6;
                } else if md == 2 && rm != 4 {
                    reg_const[reg] = None;
                    reg_iat_sym[reg] = None;
                    cursor += 6;
                } else {
                    return Err(format!("unsupported 0x8B ModRM 0x{modrm:02x} at .text+0x{pos:x}"));
                }
                if reg == 7 {
                    rdi_modified = true;
                } else if reg == 6 {
                    rsi_modified = true;
                }
            }
            // MOV_RR / STORE_64 (48 89 /r ...)
            0x89 if rex_w => {
                let modrm = *code
                    .get(cursor + 1)
                    .ok_or_else(|| format!("truncated 0x89 at .text+0x{pos:x}"))?;
                let src = (((modrm >> 3) & 0x7) | rex_r) as usize;
                let md = modrm >> 6;
                let rm_lo = modrm & 0x7;
                let dst = (rm_lo | rex_b_bit) as usize;
                if md == 3 {
                    // Register-to-register MOV dst, src
                    reg_const[dst] = reg_const[src];
                    reg_rip_rva[dst] = reg_rip_rva[src];
                    reg_iat_sym[dst] = reg_iat_sym[src].clone();
                    reg_has_generic_write_handle[dst] = reg_has_generic_write_handle[src];
                    if dst == 7 {
                        rdi_modified = true;
                    } else if dst == 6 {
                        rsi_modified = true;
                    }
                    cursor += 2;
                } else if md == 2 && rm_lo == 4 {
                    // [RSP + disp32], src (SIB + disp32)
                    cursor += 7;
                } else if md == 2 {
                    // [base + disp32], src
                    cursor += 6;
                } else {
                    return Err(format!("unsupported 0x89 ModRM 0x{modrm:02x} at .text+0x{pos:x}"));
                }
            }
            // XOR_RR / OR_RR / AND_RR / CMP_RR / TEST_RR (48 31|09|21|39|85 /r)
            0x31 | 0x09 | 0x21 | 0x39 | 0x85 if rex_w => {
                let modrm = *code
                    .get(cursor + 1)
                    .ok_or_else(|| format!("truncated ALU at .text+0x{pos:x}"))?;
                let src = (((modrm >> 3) & 0x7) | rex_r) as usize;
                let dst = ((modrm & 0x7) | rex_b_bit) as usize;
                if op == 0x31 && src == dst {
                    reg_const[dst] = Some(0);
                    reg_rip_rva[dst] = None;
                    reg_iat_sym[dst] = None;
                    reg_has_generic_write_handle[dst] = false;
                } else if matches!(op, 0x31 | 0x09 | 0x21) {
                    reg_const[dst] = None;
                }
                if matches!(op, 0x31 | 0x09 | 0x21) {
                    if dst == 7 {
                        rdi_modified = true;
                    } else if dst == 6 {
                        rsi_modified = true;
                    }
                }
                cursor += 2;
            }
            // Two-byte 0x0F opcodes: Jcc_REL32 (0F 8x cd) and CMOVcc_RR (48 0F 4x /r)
            0x0F => {
                let op2 = *code
                    .get(cursor + 1)
                    .ok_or_else(|| format!("truncated 0x0F at .text+0x{pos:x}"))?;
                if op2 == 0x05 {
                    return Err(format!(
                        "BANNED raw x86_64 SYSCALL (0x0F 0x05) detected at .text+0x{pos:x}"
                    ));
                } else if (0x80..=0x8F).contains(&op2) {
                    cursor += 6;
                } else if (0x40..=0x4F).contains(&op2) && rex_w {
                    let modrm = *code
                        .get(cursor + 2)
                        .ok_or_else(|| format!("truncated CMOVcc at .text+0x{pos:x}"))?;
                    let dst = (((modrm >> 3) & 0x7) | rex_r) as usize;
                    reg_const[dst] = None;
                    if dst == 7 {
                        rdi_modified = true;
                    } else if dst == 6 {
                        rsi_modified = true;
                    }
                    cursor += 3;
                } else {
                    return Err(format!("unsupported 0x0F 0x{op2:02x} at .text+0x{pos:x}"));
                }
            }
            // CALL_R (FF /2)
            0xFF => {
                let modrm = *code
                    .get(cursor + 1)
                    .ok_or_else(|| format!("truncated 0xFF at .text+0x{pos:x}"))?;
                let ext = (modrm >> 3) & 0x7;
                let reg = ((modrm & 0x7) | rex_b_bit) as usize;
                if ext != 2 || (modrm >> 6) != 3 {
                    return Err(format!("unsupported 0xFF ModRM 0x{modrm:02x} at .text+0x{pos:x}"));
                }
                // Enforce Win64 ABI at every CALL site:
                // 1. At least 32 bytes of shadow space allocated!
                if shadow_space_bytes < 32 {
                    return Err(format!(
                        "Win64 ABI violation at .text+0x{pos:x}: shadow space is {shadow_space_bytes}B (< 32B)"
                    ));
                }
                // 2. RSP % 16 == 0 prior to CALL! (Entry RSP was 8 mod 16, so `(8 + rsp_offset) % 16 == 0`)
                if (8 + rsp_offset).rem_euclid(16) != 0 {
                    return Err(format!(
                        "Win64 ABI violation at .text+0x{pos:x}: RSP not 16-byte aligned before CALL (rsp_offset={rsp_offset})"
                    ));
                }

                if let Some(sym) = reg_iat_sym[reg].clone() {
                    call_sequence.push(sym.clone());
                    match sym.as_str() {
                        "CreateFileW" => {
                            let path_rva = reg_rip_rva[1].ok_or_else(|| {
                                format!("CreateFileW at .text+0x{pos:x} missing RIP-relative UTF-16LE path in RCX")
                            })?;
                            let path_off = rva_to_file_off(&sections, path_rva)?;
                            let decoded_path = decode_utf16le_nul_strict(&img[path_off..])
                                .map_err(|e| format!("CreateFileW path UTF-16LE invalid: {e}"))?;
                            utf16le_paths_verified.push(decoded_path);
                            let access = reg_const[2].unwrap_or(0);
                            reg_has_generic_write_handle[0] = (access & WIN_GENERIC_WRITE) != 0;
                        }
                        "FlushFileBuffers" => {
                            if !reg_has_generic_write_handle[1] {
                                return Err(format!(
                                    "FlushFileBuffers at .text+0x{pos:x} called on handle lacking GENERIC_WRITE (0x40000000)"
                                ));
                            }
                            flush_file_buffers_calls += 1;
                        }
                        "MoveFileExW" => {
                            let src_rva = reg_rip_rva[1].ok_or_else(|| {
                                format!("MoveFileExW at .text+0x{pos:x} missing UTF-16LE src path in RCX")
                            })?;
                            let dst_rva = reg_rip_rva[2].ok_or_else(|| {
                                format!("MoveFileExW at .text+0x{pos:x} missing UTF-16LE dst path in RDX")
                            })?;
                            let src_off = rva_to_file_off(&sections, src_rva)?;
                            let dst_off = rva_to_file_off(&sections, dst_rva)?;
                            let p1 = decode_utf16le_nul_strict(&img[src_off..])
                                .map_err(|e| format!("MoveFileExW src path UTF-16LE invalid: {e}"))?;
                            let p2 = decode_utf16le_nul_strict(&img[dst_off..])
                                .map_err(|e| format!("MoveFileExW dst path UTF-16LE invalid: {e}"))?;
                            utf16le_paths_verified.push(p1);
                            utf16le_paths_verified.push(p2);

                            let dw_flags = reg_const[8].ok_or_else(|| {
                                format!("MoveFileExW at .text+0x{pos:x} missing static dwFlags in R8")
                            })?;
                            if (dw_flags & WIN_MOVEFILE_WRITE_THROUGH) == 0 {
                                return Err(format!(
                                    "BANNED MoveFileExW without MOVEFILE_WRITE_THROUGH (0x08) at .text+0x{pos:x}: dwFlags=0x{dw_flags:x}"
                                ));
                            }
                            if (dw_flags & WIN_MOVEFILE_ATOMIC_FLAGS) == WIN_MOVEFILE_ATOMIC_FLAGS {
                                move_file_ex_w_write_through_calls += 1;
                            }
                        }
                        _ => {}
                    }
                    // Clear caller-saved regs (RCX=1, RDX=2, R8=8, R9=9, R10=10, R11=11; RAX=0 holds return)
                    for cr in [1usize, 2, 8, 9, 10, 11] {
                        reg_const[cr] = None;
                        reg_rip_rva[cr] = None;
                        reg_iat_sym[cr] = None;
                        reg_has_generic_write_handle[cr] = false;
                    }
                    reg_const[0] = None;
                    reg_rip_rva[0] = None;
                    reg_iat_sym[0] = None;
                    if sym != "CreateFileW" {
                        reg_has_generic_write_handle[0] = false;
                    }
                }
                cursor += 2;
            }
            other => {
                return Err(format!(
                    "unsupported x86_64 opcode 0x{other:02x} at .text+0x{pos:x}"
                ));
            }
        }
        pos = cursor;
    }

    // Enforce callee-saved RDI/RSI invariant on Win64!
    if rdi_modified && !rdi_pushed {
        return Err("Win64 ABI violation: callee-saved RDI modified without saving".to_string());
    }
    if rsi_modified && !rsi_pushed {
        return Err("Win64 ABI violation: callee-saved RSI modified without saving".to_string());
    }

    if require_durable_flush_move {
        if flush_file_buffers_calls < 1 {
            return Err("DurableStore requires FlushFileBuffers on GENERIC_WRITE handle".to_string());
        }
        if move_file_ex_w_write_through_calls < 1 {
            return Err("DurableStore requires MoveFileExW with dwFlags=0x09 (REPLACE_EXISTING|WRITE_THROUGH)".to_string());
        }
        let pos_flush = call_sequence
            .iter()
            .position(|s| s == "FlushFileBuffers")
            .ok_or_else(|| "missing FlushFileBuffers in call sequence".to_string())?;
        let pos_move = call_sequence
            .iter()
            .position(|s| s == "MoveFileExW")
            .ok_or_else(|| "missing MoveFileExW in call sequence".to_string())?;
        if pos_flush >= pos_move {
            return Err(format!(
                "DurableStore MUST call FlushFileBuffers BEFORE MoveFileExW; sequence={call_sequence:?}"
            ));
        }
    }

    Ok(PeValidationReport {
        imported_dlls,
        imported_symbols,
        decoded_instr_count,
        max_shadow_space_bytes,
        flush_file_buffers_calls,
        move_file_ex_w_write_through_calls,
        utf16le_paths_verified,
    })
}
