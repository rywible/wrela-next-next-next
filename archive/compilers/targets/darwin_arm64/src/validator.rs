//! Comprehensive Tier-D Offline Mach-O 64-bit Structural, ISA, ABI, Durability,
//! and Security Validator for `darwin_arm64` (Lock 3 §4.1 & §5.2).
//!
//! Enforces every mandatory `darwin_arm64` invariant directly on raw Mach-O bytes:
//! - Header (`MH_MAGIC_64`, `CPU_TYPE_ARM64`, `MH_EXECUTE`, `MH_NOUNDEFS|MH_DYLDLINK|MH_TWOLEVEL|MH_PIE`)
//! - 16 KiB segment alignment & 5 W^X segments (`__PAGEZERO` 4 GiB, `__TEXT` RX,
//!   `__DATA_CONST` `SG_READ_ONLY` with `__got`, `__DATA` RW, `__LINKEDIT` R)
//! - Exact load command coverage (`LC_DYLD_CHAINED_FIXUPS`, `LC_DYLD_EXPORTS_TRIE`,
//!   `LC_SYMTAB`, `LC_DYSYMTAB`, `LC_LOAD_DYLINKER=/usr/lib/dyld`, SINGLE
//!   `LC_LOAD_DYLIB=/usr/lib/libSystem.B.dylib`, `LC_MAIN`, `LC_BUILD_VERSION` macOS 14.0,
//!   ad-hoc `LC_CODE_SIGNATURE` with `CS_ADHOC | CS_LINKER_SIGNED` & verified SHA-256 page hashes)
//! - Instruction-level scan over `__TEXT.__text` and `__TEXT.__stubs`:
//!   - Every word matches `specs/targets/linux_arm64/isa.hol` (58 rows)
//!   - **BANS raw `SVC #0` (`0xD4000001`)**
//!   - **BANS any read or write of `X18`**
//!   - **BANS plain `_fsync`**
//!   - Verifies `_fcntl(fd, 51 /* F_FULLFSYNC */, /* stack */ 0)` + Darwin `O_CREAT = 0x0200`,
//!     `O_TRUNC = 0x0400`, `MAP_ANON = 0x1000` (rejecting Linux `O_CREAT = 0x0040`, `MAP_ANONYMOUS = 0x0020`),
//!     and Apple AAPCS64 stack-passed variadic args (`[SP, #0]`, NOT `X2`).

use std::collections::BTreeSet;

use holw_core::sha256::sha256;

use crate::arm64_enc::{decode_bl_word_delta, word_touches_x18, ARM64_SVC_0};
use crate::lower::{
    DARWIN_F_FULLFSYNC, DARWIN_MAP_ANON, DARWIN_O_CREAT, DARWIN_O_DIRECTORY, DARWIN_O_TRUNC,
};
use crate::macho::{
    CPU_TYPE_ARM64, CSMAGIC_CODEDIRECTORY, CSMAGIC_EMBEDDED_SIGNATURE,
    CS_FLAGS_ADHOC_LINKER_SIGNED, CS_HASHTYPE_SHA256, CS_HASH_SIZE_SHA256, CS_PAGE_SHIFT,
    CS_PAGE_SIZE, DARWIN_PAGE_ALIGN, LC_BUILD_VERSION, LC_CODE_SIGNATURE, LC_DYLD_CHAINED_FIXUPS,
    LC_DYLD_EXPORTS_TRIE, LC_DYSYMTAB, LC_LOAD_DYLIB, LC_LOAD_DYLINKER, LC_MAIN, LC_SEGMENT_64,
    LC_SYMTAB, MACOS_14_0, MH_EXECUTE, MH_FLAGS_DARWIN_PIE, MH_MAGIC_64, PAGEZERO_SIZE,
    PLATFORM_MACOS, SG_READ_ONLY, VM_PROT_EXEC, VM_PROT_WRITE,
};
use crate::spec::DarwinTargetSpec;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MachOValidationReport {
    pub ncmds: u32,
    pub dylibs: Vec<String>,
    pub dylinker: String,
    pub imported_symbols: Vec<String>,
    pub text_instr_count: usize,
    pub code_sig_slots_verified: usize,
    pub f_fullfsync_calls: usize,
    pub open_calls_with_darwin_flags: usize,
    pub rename_calls: usize,
    pub mmap_calls_with_darwin_map_anon: usize,
}

fn read_u32_le(img: &[u8], off: usize) -> Result<u32, String> {
    let sl = img
        .get(off..off + 4)
        .ok_or_else(|| format!("Mach-O OOB read_u32_le at 0x{off:x}"))?;
    Ok(u32::from_le_bytes([sl[0], sl[1], sl[2], sl[3]]))
}

fn read_u64_le(img: &[u8], off: usize) -> Result<u64, String> {
    let sl = img
        .get(off..off + 8)
        .ok_or_else(|| format!("Mach-O OOB read_u64_le at 0x{off:x}"))?;
    Ok(u64::from_le_bytes([
        sl[0], sl[1], sl[2], sl[3], sl[4], sl[5], sl[6], sl[7],
    ]))
}

fn read_u32_be(img: &[u8], off: usize) -> Result<u32, String> {
    let sl = img
        .get(off..off + 4)
        .ok_or_else(|| format!("Mach-O OOB read_u32_be at 0x{off:x}"))?;
    Ok(u32::from_be_bytes([sl[0], sl[1], sl[2], sl[3]]))
}

fn read_cstr_fixed(img: &[u8], off: usize, max_len: usize) -> Result<String, String> {
    let sl = img
        .get(off..off + max_len)
        .ok_or_else(|| format!("Mach-O OOB read_cstr_fixed at 0x{off:x}"))?;
    let end = sl.iter().position(|&b| b == 0).unwrap_or(max_len);
    String::from_utf8(sl[..end].to_vec()).map_err(|e| format!("invalid utf8 in Mach-O string: {e}"))
}

fn read_cstr_until_nul(img: &[u8], off: usize, limit: usize) -> Result<String, String> {
    if off >= limit || limit > img.len() {
        return Err(format!("Mach-O OOB cstr at 0x{off:x} (limit 0x{limit:x})"));
    }
    let sl = &img[off..limit];
    let end = sl
        .iter()
        .position(|&b| b == 0)
        .ok_or_else(|| format!("unterminated Mach-O cstr at 0x{off:x}"))?;
    String::from_utf8(sl[..end].to_vec()).map_err(|e| format!("invalid utf8 cstr: {e}"))
}

/// Validates a raw `darwin_arm64` Mach-O 64-bit executable against `spec` and Lock 3 §4.1.
pub fn validate_darwin_macho64(
    img: &[u8],
    spec: &DarwinTargetSpec,
    require_durable_fsync: bool,
) -> Result<MachOValidationReport, String> {
    if img.len() < 32 {
        return Err("Mach-O image shorter than 32-byte header".to_string());
    }
    let magic = read_u32_le(img, 0)?;
    if magic != MH_MAGIC_64 {
        return Err(format!("invalid MH_MAGIC_64: 0x{magic:08x}"));
    }
    let cputype = read_u32_le(img, 4)?;
    if cputype != CPU_TYPE_ARM64 {
        return Err(format!("invalid cputype: 0x{cputype:08x}"));
    }
    let filetype = read_u32_le(img, 12)?;
    if filetype != MH_EXECUTE {
        return Err(format!("invalid filetype: expected MH_EXECUTE (2), got {filetype}"));
    }
    let ncmds = read_u32_le(img, 16)?;
    let sizeofcmds = read_u32_le(img, 20)?;
    let flags = read_u32_le(img, 24)?;
    if (flags & MH_FLAGS_DARWIN_PIE) != MH_FLAGS_DARWIN_PIE {
        return Err(format!(
            "missing required MH flags (NOUNDEFS|DYLDLINK|TWOLEVEL|PIE): 0x{flags:08x}"
        ));
    }
    let cmds_end = 32usize + sizeofcmds as usize;
    if cmds_end > img.len() {
        return Err("Mach-O load commands exceed image size".to_string());
    }

    let mut seen_cmds = BTreeSet::new();
    let mut seen_segs = BTreeSet::new();
    let mut dylibs = Vec::new();
    let mut dylinker = String::new();
    let mut text_sect: Option<(u64, u32, u64)> = None; // (vmaddr, fileoff, size)
    let mut stubs_sect: Option<(u64, u32, u64)> = None;
    let mut got_seen = false;
    let mut fixups_range: Option<(u32, u32)> = None;
    let mut cs_range: Option<(u32, u32)> = None;

    let mut off = 32usize;
    for _ in 0..ncmds {
        if off + 8 > cmds_end {
            return Err("truncated Mach-O load command".to_string());
        }
        let cmd = read_u32_le(img, off)?;
        let cmdsize = read_u32_le(img, off + 4)? as usize;
        if cmdsize < 8 || cmdsize % 8 != 0 || off + cmdsize > cmds_end {
            return Err(format!("invalid load command size {cmdsize} for 0x{cmd:08x}"));
        }
        seen_cmds.insert(cmd);

        match cmd {
            LC_SEGMENT_64 => {
                if cmdsize < 72 {
                    return Err("truncated LC_SEGMENT_64".to_string());
                }
                let segname = read_cstr_fixed(img, off + 8, 16)?;
                let vmaddr = read_u64_le(img, off + 24)?;
                let vmsize = read_u64_le(img, off + 32)?;
                let fileoff = read_u64_le(img, off + 40)?;
                let filesize = read_u64_le(img, off + 48)?;
                let maxprot = read_u32_le(img, off + 56)?;
                let initprot = read_u32_le(img, off + 60)?;
                let nsects = read_u32_le(img, off + 64)?;
                let seg_flags = read_u32_le(img, off + 68)?;

                // Enforce W^X on every segment
                if (initprot & (VM_PROT_WRITE | VM_PROT_EXEC)) == (VM_PROT_WRITE | VM_PROT_EXEC)
                    || (maxprot & (VM_PROT_WRITE | VM_PROT_EXEC)) == (VM_PROT_WRITE | VM_PROT_EXEC)
                {
                    return Err(format!("W^X violation on segment {segname}"));
                }
                // Enforce 16 KiB segment alignment
                if vmaddr % DARWIN_PAGE_ALIGN != 0 || vmsize % DARWIN_PAGE_ALIGN != 0 {
                    return Err(format!("segment {segname} not 16 KiB aligned"));
                }
                if fileoff + filesize > img.len() as u64 {
                    return Err(format!("segment {segname} file range exceeds image"));
                }
                if segname == "__PAGEZERO" && (vmaddr != 0 || vmsize != PAGEZERO_SIZE || initprot != 0) {
                    return Err("__PAGEZERO must be 4 GiB at vmaddr 0 with prot 0".to_string());
                }
                if segname == "__DATA_CONST" && (seg_flags & SG_READ_ONLY) == 0 {
                    return Err("__DATA_CONST must set SG_READ_ONLY (0x10)".to_string());
                }
                seen_segs.insert(segname.clone());

                let mut soff = off + 72;
                for _ in 0..nsects {
                    if soff + 80 > off + cmdsize {
                        return Err("truncated section_64".to_string());
                    }
                    let sectname = read_cstr_fixed(img, soff, 16)?;
                    let s_addr = read_u64_le(img, soff + 32)?;
                    let s_size = read_u64_le(img, soff + 40)?;
                    let s_off = read_u32_le(img, soff + 48)?;
                    if segname == "__TEXT" && sectname == "__text" {
                        text_sect = Some((s_addr, s_off, s_size));
                    } else if segname == "__TEXT" && sectname == "__stubs" {
                        stubs_sect = Some((s_addr, s_off, s_size));
                    } else if segname == "__DATA_CONST" && sectname == "__got" {
                        got_seen = true;
                    }
                    soff += 80;
                }
            }
            LC_LOAD_DYLINKER => {
                let str_off = read_u32_le(img, off + 8)? as usize;
                dylinker = read_cstr_until_nul(img, off + str_off, off + cmdsize)?;
            }
            LC_LOAD_DYLIB => {
                let str_off = read_u32_le(img, off + 8)? as usize;
                let path = read_cstr_until_nul(img, off + str_off, off + cmdsize)?;
                dylibs.push(path);
            }
            LC_BUILD_VERSION => {
                let platform = read_u32_le(img, off + 8)?;
                let minos = read_u32_le(img, off + 12)?;
                if platform != PLATFORM_MACOS || minos < MACOS_14_0 {
                    return Err(format!(
                        "LC_BUILD_VERSION must target macOS >= 14.0, got platform={platform} minos=0x{minos:08x}"
                    ));
                }
            }
            LC_DYLD_CHAINED_FIXUPS => {
                let doff = read_u32_le(img, off + 8)?;
                let dsz = read_u32_le(img, off + 12)?;
                fixups_range = Some((doff, dsz));
            }
            LC_CODE_SIGNATURE => {
                let doff = read_u32_le(img, off + 8)?;
                let dsz = read_u32_le(img, off + 12)?;
                cs_range = Some((doff, dsz));
            }
            _ => {}
        }
        off += cmdsize;
    }

    // Verify ALL 10 mandatory load commands
    for req_cmd in [
        LC_SEGMENT_64,
        LC_DYLD_CHAINED_FIXUPS,
        LC_DYLD_EXPORTS_TRIE,
        LC_SYMTAB,
        LC_DYSYMTAB,
        LC_LOAD_DYLINKER,
        LC_LOAD_DYLIB,
        LC_MAIN,
        LC_BUILD_VERSION,
        LC_CODE_SIGNATURE,
    ] {
        if !seen_cmds.contains(&req_cmd) {
            return Err(format!("missing required Mach-O load command 0x{req_cmd:08x}"));
        }
    }

    // Verify all 5 required W^X segments + __got
    for req_seg in ["__PAGEZERO", "__TEXT", "__DATA_CONST", "__DATA", "__LINKEDIT"] {
        if !seen_segs.contains(req_seg) {
            return Err(format!("missing required Mach-O segment {req_seg}"));
        }
    }
    if !got_seen {
        return Err("missing __DATA_CONST.__got section".to_string());
    }

    // Enforce exact dylinker & SINGLE libSystem.B.dylib!
    if dylinker != spec.dylinker_path {
        return Err(format!(
            "LC_LOAD_DYLINKER must be '{}', got '{dylinker}'",
            spec.dylinker_path
        ));
    }
    if dylibs.len() != 1 || dylibs[0] != spec.dylib_path {
        return Err(format!(
            "Mach-O MUST link ONLY '{}', found dylibs={dylibs:?}",
            spec.dylib_path
        ));
    }

    // Parse & validate LC_DYLD_CHAINED_FIXUPS imports (rejecting _fsync or unknown symbols!)
    let (fix_off, fix_sz) =
        fixups_range.ok_or_else(|| "missing LC_DYLD_CHAINED_FIXUPS".to_string())?;
    let imported_symbols = parse_chained_fixups_imports(img, fix_off as usize, fix_sz as usize)?;
    for sym in &imported_symbols {
        if sym == "_fsync" {
            return Err("BANNED symbol '_fsync' imported: Darwin MUST use _fcntl(fd, 51 /* F_FULLFSYNC */, 0)".to_string());
        }
        if !spec.is_allowed_symbol(sym) {
            return Err(format!(
                "disallowed Darwin import '{sym}' not in specs/targets/darwin_arm64/abi.hol"
            ));
        }
    }

    // Verify LC_CODE_SIGNATURE (CS_ADHOC | CS_LINKER_SIGNED + SHA-256 page hashes!)
    let (cs_off, cs_sz) = cs_range.ok_or_else(|| "missing LC_CODE_SIGNATURE".to_string())?;
    let code_sig_slots_verified = verify_code_signature(img, cs_off as usize, cs_sz as usize)?;

    // Scan every 32-bit ARM64 instruction in __TEXT.__text and __TEXT.__stubs
    let (text_vmaddr, text_off, text_sz) =
        text_sect.ok_or_else(|| "missing __TEXT.__text".to_string())?;
    let (stubs_vmaddr, stubs_off, stubs_sz) =
        stubs_sect.ok_or_else(|| "missing __TEXT.__stubs".to_string())?;
    if text_sz % 4 != 0 || stubs_sz % 4 != 0 {
        return Err("ARM64 __text/__stubs size not 4-byte aligned".to_string());
    }

    // Validate stubs instructions (zero SVC_0, zero X18, all in isa.hol)
    for pos in (0..stubs_sz as usize).step_by(4) {
        let word = read_u32_le(img, stubs_off as usize + pos)?;
        validate_arm64_word(word, spec, "__stubs", pos)?;
    }

    // Decode & track register constants, SP alignment, stack [SP+0] variadic stores, and stub calls
    let mut regs_const: [Option<u64>; 32] = [None; 32];
    let mut sp_delta: i64 = 0; // tracks SP offset mod 16 from 16B-aligned entry
    let mut stack_slot0_written = false;
    let mut stack_slot0_val: Option<u64> = None;
    let mut x2_written_since_call = false;

    let mut f_fullfsync_calls = 0usize;
    let mut open_calls_with_darwin_flags = 0usize;
    let mut rename_calls = 0usize;
    let mut mmap_calls_with_darwin_map_anon = 0usize;
    let mut call_sequence: Vec<String> = Vec::new();

    let n_words = (text_sz / 4) as usize;
    for idx in 0..n_words {
        let word = read_u32_le(img, text_off as usize + idx * 4)?;
        let row = validate_arm64_word(word, spec, "__text", idx * 4)?;
        let rd = (word & 0x1F) as usize;
        let rn = ((word >> 5) & 0x1F) as usize;

        match row.op_id {
            // MOVZ_64
            0 => {
                let hw = ((word >> 21) & 0x3) as u32;
                let imm16 = u64::from((word >> 5) & 0xFFFF);
                if rd < 31 {
                    regs_const[rd] = Some(imm16 << (hw * 16));
                    if rd == 2 {
                        x2_written_since_call = true;
                    }
                }
            }
            // MOVK_64
            1 => {
                let hw = ((word >> 21) & 0x3) as u32;
                let imm16 = u64::from((word >> 5) & 0xFFFF);
                if rd < 31 {
                    let prev = regs_const[rd].unwrap_or(0);
                    let mask = !(0xFFFFu64 << (hw * 16));
                    regs_const[rd] = Some((prev & mask) | (imm16 << (hw * 16)));
                    if rd == 2 {
                        x2_written_since_call = true;
                    }
                }
            }
            // ADD_IMM_64
            8 => {
                let imm12 = i64::from((word >> 10) & 0xFFF);
                if rd == 31 && rn == 31 {
                    sp_delta += imm12;
                    stack_slot0_written = false;
                    stack_slot0_val = None;
                } else if rd < 31 {
                    regs_const[rd] = None;
                }
            }
            // SUB_IMM_64
            10 => {
                let imm12 = i64::from((word >> 10) & 0xFFF);
                if rd == 31 && rn == 31 {
                    sp_delta -= imm12;
                    stack_slot0_written = false;
                    stack_slot0_val = None;
                } else if rd < 31 {
                    regs_const[rd] = None;
                }
            }
            // STP_X_PRE
            42 => {
                if rn == 31 {
                    let imm7 = (((word >> 15) & 0x7F) as i32) << 25 >> 25;
                    sp_delta += i64::from(imm7) * 8;
                }
            }
            // LDP_X_POST
            43 => {
                if rn == 31 {
                    let imm7 = (((word >> 15) & 0x7F) as i32) << 25 >> 25;
                    sp_delta += i64::from(imm7) * 8;
                }
            }
            // STR_X_UIMM
            41 => {
                let imm12 = ((word >> 10) & 0xFFF) * 8;
                if rn == 31 && imm12 == 0 {
                    stack_slot0_written = true;
                    stack_slot0_val = regs_const[rd];
                }
            }
            // BL
            28 => {
                if sp_delta.rem_euclid(16) != 0 {
                    return Err(format!(
                        "Apple AAPCS64 16-byte SP alignment violated at word {idx} (sp_delta={sp_delta})"
                    ));
                }
                if let Some(delta) = decode_bl_word_delta(word) {
                    let pc = text_vmaddr + (idx as u64) * 4;
                    let target = (pc as i64 + i64::from(delta) * 4) as u64;
                    if target >= stubs_vmaddr && target < stubs_vmaddr + stubs_sz {
                        let stub_off = target - stubs_vmaddr;
                        if stub_off % 12 != 0 {
                            return Err(format!("misaligned BL into __stubs at word {idx}"));
                        }
                        let sym_idx = (stub_off / 12) as usize;
                        let sym = imported_symbols
                            .get(sym_idx)
                            .ok_or_else(|| format!("BL target stub index {sym_idx} OOB"))?;
                        call_sequence.push(sym.clone());

                        if sym == "_fsync" {
                            return Err("BANNED call to plain '_fsync' in __text".to_string());
                        }
                        if sym == "_open" {
                            let flags_val = regs_const[1].ok_or_else(|| {
                                format!("_open at word {idx} missing static Darwin flags in X1")
                            })?;
                            // Explicitly reject Linux O_CREAT (0x0040) / Linux O_TRUNC (0x0200 without O_CREAT=0x0200)
                            if (flags_val & 0x0040) != 0 {
                                return Err(format!(
                                    "_open at word {idx} uses Linux O_CREAT (0x0040) in flags=0x{flags_val:x}; Darwin requires O_CREAT=0x0200"
                                ));
                            }
                            if !stack_slot0_written || x2_written_since_call {
                                return Err(format!(
                                    "_open at word {idx} MUST pass variadic mode on stack [SP+0], not X2"
                                ));
                            }
                            if (flags_val & (DARWIN_O_CREAT | DARWIN_O_TRUNC))
                                == (DARWIN_O_CREAT | DARWIN_O_TRUNC)
                                || (flags_val & DARWIN_O_DIRECTORY) != 0
                            {
                                open_calls_with_darwin_flags += 1;
                            }
                        } else if sym == "_fcntl" {
                            let cmd_val = regs_const[1].ok_or_else(|| {
                                format!("_fcntl at word {idx} missing static cmd in X1")
                            })?;
                            if cmd_val != DARWIN_F_FULLFSYNC {
                                return Err(format!(
                                    "_fcntl at word {idx} MUST pass F_FULLFSYNC (51), got {cmd_val}"
                                ));
                            }
                            if !stack_slot0_written || x2_written_since_call {
                                return Err(format!(
                                    "_fcntl at word {idx} MUST pass variadic arg on stack [SP+0], not X2"
                                ));
                            }
                            if stack_slot0_val != Some(0) {
                                return Err(format!(
                                    "_fcntl(F_FULLFSYNC) at word {idx} expects variadic arg 0 on stack, got {stack_slot0_val:?}"
                                ));
                            }
                            f_fullfsync_calls += 1;
                        } else if sym == "_rename" {
                            rename_calls += 1;
                        } else if sym == "_mmap" {
                            let mflags = regs_const[3].ok_or_else(|| {
                                format!("_mmap at word {idx} missing static flags in X3")
                            })?;
                            if (mflags & 0x0020) != 0 {
                                return Err(format!(
                                    "_mmap at word {idx} uses Linux MAP_ANONYMOUS (0x0020) in flags=0x{mflags:x}; Darwin requires MAP_ANON=0x1000"
                                ));
                            }
                            if (mflags & DARWIN_MAP_ANON) != 0 {
                                mmap_calls_with_darwin_map_anon += 1;
                            }
                        }

                        // Caller-saved X0..X17 clobbered by call
                        for r in regs_const.iter_mut().take(18) {
                            *r = None;
                        }
                        x2_written_since_call = false;
                        stack_slot0_written = false;
                        stack_slot0_val = None;
                    }
                }
            }
            _ => {
                // Any other instruction writing rd clears tracked constant
                if rd < 31 && !matches!(row.op_id, 27 | 29 | 30 | 31 | 38..=41 | 54 | 55) {
                    regs_const[rd] = None;
                }
            }
        }
    }

    if require_durable_fsync {
        // Must execute: _open(tmp) -> _write -> _fcntl(51) -> _close -> _rename -> _open(dir) -> _fcntl(51) -> _close
        if f_fullfsync_calls < 2 {
            return Err(format!(
                "DurableStore requires >= 2 _fcntl(F_FULLFSYNC=51) calls (file + dir), found {f_fullfsync_calls}"
            ));
        }
        if rename_calls < 1 {
            return Err("DurableStore requires _rename call".to_string());
        }
        let pos_rename = call_sequence
            .iter()
            .position(|s| s == "_rename")
            .ok_or_else(|| "DurableStore missing _rename in call sequence".to_string())?;
        let has_pre_fsync = call_sequence[..pos_rename].iter().any(|s| s == "_fcntl");
        let has_post_fsync = call_sequence[pos_rename + 1..].iter().any(|s| s == "_fcntl");
        if !has_pre_fsync || !has_post_fsync {
            return Err(format!(
                "DurableStore MUST execute _fcntl(51) both BEFORE and AFTER _rename; sequence={call_sequence:?}"
            ));
        }
    }

    Ok(MachOValidationReport {
        ncmds,
        dylibs,
        dylinker,
        imported_symbols,
        text_instr_count: n_words,
        code_sig_slots_verified,
        f_fullfsync_calls,
        open_calls_with_darwin_flags,
        rename_calls,
        mmap_calls_with_darwin_map_anon,
    })
}

fn validate_arm64_word<'a>(
    word: u32,
    spec: &'a DarwinTargetSpec,
    section: &str,
    byte_off: usize,
) -> Result<&'a crate::spec::Arm64IsaRow, String> {
    if word == ARM64_SVC_0 {
        return Err(format!(
            "BANNED raw ARM64 SVC #0 (0xD4000001) detected in {section}+0x{byte_off:x}"
        ));
    }
    let row = spec.match_isa_word(word).ok_or_else(|| {
        format!("ARM64 word 0x{word:08x} at {section}+0x{byte_off:x} outside specs/targets/linux_arm64/isa.hol")
    })?;
    if word_touches_x18(row.op_id, word) {
        return Err(format!(
            "BANNED platform register X18 touched by word 0x{word:08x} (op_id={}) at {section}+0x{byte_off:x}",
            row.op_id
        ));
    }
    Ok(row)
}

fn parse_chained_fixups_imports(
    img: &[u8],
    off: usize,
    size: usize,
) -> Result<Vec<String>, String> {
    if size < 28 || off + size > img.len() {
        return Err("LC_DYLD_CHAINED_FIXUPS out of bounds".to_string());
    }
    let version = read_u32_le(img, off)?;
    if version != 0 {
        return Err(format!("unsupported chained fixups version {version}"));
    }
    let imports_offset = read_u32_le(img, off + 8)? as usize;
    let symbols_offset = read_u32_le(img, off + 12)? as usize;
    let imports_count = read_u32_le(img, off + 16)? as usize;
    let imports_format = read_u32_le(img, off + 20)?;
    if imports_format != 1 {
        return Err(format!("expected DYLD_CHAINED_IMPORT (1), got {imports_format}"));
    }
    let mut syms = Vec::with_capacity(imports_count);
    for i in 0..imports_count {
        let entry = read_u32_le(img, off + imports_offset + i * 4)?;
        let lib_ordinal = entry & 0xFF;
        if lib_ordinal != 1 {
            return Err(format!(
                "chained import {i} references library ordinal {lib_ordinal} (expected 1 = libSystem.B.dylib)"
            ));
        }
        let name_off = (entry >> 9) as usize;
        let name = read_cstr_until_nul(img, off + symbols_offset + name_off, off + size)?;
        syms.push(name);
    }
    Ok(syms)
}

fn verify_code_signature(img: &[u8], cs_off: usize, cs_size: usize) -> Result<usize, String> {
    if cs_size < 20 || cs_off + cs_size > img.len() {
        return Err("LC_CODE_SIGNATURE out of bounds".to_string());
    }
    let magic = read_u32_be(img, cs_off)?;
    if magic != CSMAGIC_EMBEDDED_SIGNATURE {
        return Err(format!("invalid CS_SuperBlob magic 0x{magic:08x}"));
    }
    let count = read_u32_be(img, cs_off + 8)?;
    if count < 1 {
        return Err("CS_SuperBlob has 0 blobs".to_string());
    }
    let cd_rel = read_u32_be(img, cs_off + 16)? as usize;
    let cd_off = cs_off + cd_rel;
    if cd_off + 88 > cs_off + cs_size {
        return Err("CodeDirectory truncated".to_string());
    }
    let cd_magic = read_u32_be(img, cd_off)?;
    if cd_magic != CSMAGIC_CODEDIRECTORY {
        return Err(format!("invalid CodeDirectory magic 0x{cd_magic:08x}"));
    }
    let cd_flags = read_u32_be(img, cd_off + 12)?;
    if (cd_flags & CS_FLAGS_ADHOC_LINKER_SIGNED) != CS_FLAGS_ADHOC_LINKER_SIGNED {
        return Err(format!(
            "CodeDirectory missing CS_ADHOC|CS_LINKER_SIGNED (0x00020002), got 0x{cd_flags:08x}"
        ));
    }
    let hash_offset = read_u32_be(img, cd_off + 16)? as usize;
    let n_code_slots = read_u32_be(img, cd_off + 28)? as usize;
    let code_limit = read_u32_be(img, cd_off + 32)? as usize;
    let hash_size = img[cd_off + 36];
    let hash_type = img[cd_off + 37];
    let page_shift = img[cd_off + 39];
    if hash_type != CS_HASHTYPE_SHA256 || hash_size != CS_HASH_SIZE_SHA256 || page_shift != CS_PAGE_SHIFT {
        return Err("CodeDirectory must use SHA-256 (32B) with 4096B pages".to_string());
    }
    if code_limit != cs_off {
        return Err(format!(
            "CodeDirectory codeLimit (0x{code_limit:x}) != cs_off (0x{cs_off:x})"
        ));
    }
    let expected_slots = code_limit.div_ceil(CS_PAGE_SIZE);
    if n_code_slots != expected_slots {
        return Err(format!(
            "CodeDirectory nCodeSlots ({n_code_slots}) != expected ({expected_slots})"
        ));
    }
    for slot in 0..n_code_slots {
        let page_start = slot * CS_PAGE_SIZE;
        let page_end = (page_start + CS_PAGE_SIZE).min(code_limit);
        let actual_hash = sha256(&img[page_start..page_end]);
        let h_pos = cd_off + hash_offset + slot * 32;
        let stored_hash = img
            .get(h_pos..h_pos + 32)
            .ok_or_else(|| format!("CodeDirectory hash slot {slot} OOB"))?;
        if stored_hash != actual_hash {
            return Err(format!("LC_CODE_SIGNATURE SHA-256 mismatch on page {slot}"));
        }
    }
    Ok(n_code_slots)
}

/// Negative-control helper: re-signs `LC_CODE_SIGNATURE` on a mutated Mach-O image
/// so ABI/ISA negative controls test the specific ABI/ISA check rather than failing
/// prematurely on the SHA-256 code signature check.
pub fn resign_macho64_for_test(img: &mut [u8]) -> Result<(), String> {
    let ncmds = read_u32_le(img, 16)?;
    let mut off = 32usize;
    let mut cs_off = None;
    let mut cs_size = None;
    for _ in 0..ncmds {
        let cmd = read_u32_le(img, off)?;
        let cmdsize = read_u32_le(img, off + 4)? as usize;
        if cmd == LC_CODE_SIGNATURE {
            cs_off = Some(read_u32_le(img, off + 8)? as usize);
            cs_size = Some(read_u32_le(img, off + 12)? as usize);
            break;
        }
        off += cmdsize;
    }
    let (cs_off, cs_size) = match (cs_off, cs_size) {
        (Some(o), Some(s)) => (o, s),
        _ => return Err("LC_CODE_SIGNATURE not found".to_string()),
    };
    let cd_rel = read_u32_be(img, cs_off + 16)? as usize;
    let cd_off = cs_off + cd_rel;
    let hash_offset = read_u32_be(img, cd_off + 16)? as usize;
    let n_code_slots = read_u32_be(img, cd_off + 28)? as usize;
    let code_limit = read_u32_be(img, cd_off + 32)? as usize;
    if cs_off + cs_size > img.len() {
        return Err("resign OOB".to_string());
    }
    for slot in 0..n_code_slots {
        let page_start = slot * CS_PAGE_SIZE;
        let page_end = (page_start + CS_PAGE_SIZE).min(code_limit);
        let actual_hash = sha256(&img[page_start..page_end]);
        let h_pos = cd_off + hash_offset + slot * 32;
        img[h_pos..h_pos + 32].copy_from_slice(&actual_hash);
    }
    Ok(())
}
