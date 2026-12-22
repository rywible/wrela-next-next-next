//! Deterministic Mach-O 64-bit executable emitter for `darwin_arm64` (Lock 3 §4.1).
//!
//! Emits byte-deterministic Apple Silicon (`CPU_TYPE_ARM64`) executables with:
//! - `MH_MAGIC_64 (0xFEEDFACF)`, `MH_EXECUTE`, `MH_NOUNDEFS | MH_DYLDLINK | MH_TWOLEVEL | MH_PIE`
//! - 16 KiB (`0x4000`) segment alignment, 5 W^X segments (`__PAGEZERO` 4 GiB, `__TEXT` RX,
//!   `__DATA_CONST` `SG_READ_ONLY` with `__got`, `__DATA` RW, `__LINKEDIT` R)
//! - `LC_DYLD_CHAINED_FIXUPS`, `LC_DYLD_EXPORTS_TRIE`, `LC_SYMTAB`, `LC_DYSYMTAB`,
//!   `LC_LOAD_DYLINKER` (`/usr/lib/dyld`), SINGLE `LC_LOAD_DYLIB` (`/usr/lib/libSystem.B.dylib`),
//!   `LC_MAIN`, `LC_BUILD_VERSION` (macOS 14.0), and deterministic ad-hoc `LC_CODE_SIGNATURE`
//!   (`CS_ADHOC | CS_LINKER_SIGNED = 0x00020002`, real SHA-256 4096-byte page hashes).

use holw_core::sha256::sha256;

use crate::arm64_enc::{enc_adrp, enc_br, enc_ldr_x_uimm, Arm64Reg};

// Mach-O 64-bit header constants
pub const MH_MAGIC_64: u32 = 0xFEED_FACF;
pub const CPU_TYPE_ARM64: u32 = 0x0100_000C;
pub const CPU_SUBTYPE_ARM64_ALL: u32 = 0;
pub const MH_EXECUTE: u32 = 2;
pub const MH_FLAGS_DARWIN_PIE: u32 = 0x0020_0085; // NOUNDEFS | DYLDLINK | TWOLEVEL | PIE

// Segment alignment & base addresses
pub const DARWIN_PAGE_ALIGN: u64 = 0x4000; // 16 KiB
pub const PAGEZERO_SIZE: u64 = 0x1_0000_0000; // 4 GiB
pub const TEXT_VMADDR: u64 = PAGEZERO_SIZE;
pub const TEXT_CODE_OFFSET: u64 = 0x1000; // code begins cleanly after headers/load commands

// Load command IDs
pub const LC_SYMTAB: u32 = 0x0000_0002;
pub const LC_DYSYMTAB: u32 = 0x0000_000B;
pub const LC_LOAD_DYLIB: u32 = 0x0000_000C;
pub const LC_LOAD_DYLINKER: u32 = 0x0000_000E;
pub const LC_SEGMENT_64: u32 = 0x0000_0019;
pub const LC_CODE_SIGNATURE: u32 = 0x0000_001D;
pub const LC_BUILD_VERSION: u32 = 0x0000_0032;
pub const LC_MAIN: u32 = 0x8000_0028;
pub const LC_DYLD_EXPORTS_TRIE: u32 = 0x8000_0033;
pub const LC_DYLD_CHAINED_FIXUPS: u32 = 0x8000_0034;

// VM protection flags
pub const VM_PROT_NONE: u32 = 0x0;
pub const VM_PROT_READ: u32 = 0x1;
pub const VM_PROT_WRITE: u32 = 0x2;
pub const VM_PROT_EXEC: u32 = 0x4;
pub const SG_READ_ONLY: u32 = 0x10;

// Section flags
pub const S_REGULAR: u32 = 0x0;
pub const S_CSTRING_LITERALS: u32 = 0x2;
pub const S_NON_LAZY_SYMBOL_POINTERS: u32 = 0x6;
pub const S_SYMBOL_STUBS: u32 = 0x8;
pub const S_ATTR_PURE_INSTRUCTIONS: u32 = 0x8000_0000;
pub const S_ATTR_SOME_INSTRUCTIONS: u32 = 0x0000_0400;

// Build version
pub const PLATFORM_MACOS: u32 = 1;
pub const MACOS_14_0: u32 = 0x000E_0000;

// Code signature constants (Apple cs_blobs.h)
pub const CSMAGIC_EMBEDDED_SIGNATURE: u32 = 0xFADE_0CC0;
pub const CSMAGIC_CODEDIRECTORY: u32 = 0xFADE_0C02;
pub const CSSLOT_CODEDIRECTORY: u32 = 0;
pub const CS_VERSION_EXECSEG: u32 = 0x0002_0400;
pub const CS_ADHOC: u32 = 0x0000_0002;
pub const CS_LINKER_SIGNED: u32 = 0x0002_0000;
pub const CS_FLAGS_ADHOC_LINKER_SIGNED: u32 = CS_ADHOC | CS_LINKER_SIGNED;
pub const CS_HASHTYPE_SHA256: u8 = 2;
pub const CS_HASH_SIZE_SHA256: u8 = 32;
pub const CS_PAGE_SHIFT: u8 = 12; // 4096-byte code-signing pages
pub const CS_PAGE_SIZE: usize = 1 << 12;
pub const CS_EXECSEG_MAIN_BINARY: u64 = 0x1;

// Chained fixups constants
pub const DYLD_CHAINED_IMPORT: u32 = 1;
pub const DYLD_CHAINED_PTR_64: u16 = 2;
pub const DYLD_CHAINED_PTR_START_NONE: u16 = 0xFFFF;

/// Input specification for building a deterministic Mach-O 64-bit binary.
#[derive(Debug, Clone)]
pub struct MachOInput {
    /// Deterministic ad-hoc code-signature identifier (e.g. `"wrela.darwin_arm64.seats"`).
    pub identifier: String,
    /// Ordered unique `libSystem.B.dylib` symbols imported via `__DATA_CONST.__got` + `__TEXT.__stubs`.
    pub imports: Vec<String>,
    /// ARM64 machine code words for `__TEXT.__text` (entry point at word 0).
    pub text_words: Vec<u32>,
    /// Read-only NUL-terminated C strings placed in `__TEXT.__cstring`.
    pub cstring_bytes: Vec<u8>,
    /// Initial `__DATA.__data` bytes (padded to 16 KiB segment).
    pub data_bytes: Vec<u8>,
}

/// Computed deterministic layout offsets returned alongside emitted bytes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MachOLayout {
    pub text_fileoff: u64,
    pub text_vmaddr: u64,
    pub text_size: u64,
    pub stubs_fileoff: u64,
    pub stubs_vmaddr: u64,
    pub stubs_size: u64,
    pub cstring_fileoff: u64,
    pub cstring_vmaddr: u64,
    pub cstring_size: u64,
    pub text_seg_size: u64,
    pub got_fileoff: u64,
    pub got_vmaddr: u64,
    pub data_fileoff: u64,
    pub data_vmaddr: u64,
    pub linkedit_fileoff: u64,
    pub linkedit_vmaddr: u64,
    pub code_sig_fileoff: u32,
    pub code_sig_size: u32,
}

fn align_up(val: u64, align: u64) -> u64 {
    if align == 0 {
        return val;
    }
    let rem = val % align;
    if rem == 0 {
        val
    } else {
        val + (align - rem)
    }
}

fn align_up_usize(val: usize, align: usize) -> usize {
    if align == 0 {
        return val;
    }
    let rem = val % align;
    if rem == 0 {
        val
    } else {
        val + (align - rem)
    }
}

fn fixed_name16(name: &str) -> [u8; 16] {
    let mut out = [0u8; 16];
    let bytes = name.as_bytes();
    let n = bytes.len().min(16);
    out[..n].copy_from_slice(&bytes[..n]);
    out
}

fn push_u16_le(buf: &mut Vec<u8>, v: u16) {
    buf.extend_from_slice(&v.to_le_bytes());
}

fn push_u32_le(buf: &mut Vec<u8>, v: u32) {
    buf.extend_from_slice(&v.to_le_bytes());
}

fn push_u64_le(buf: &mut Vec<u8>, v: u64) {
    buf.extend_from_slice(&v.to_le_bytes());
}

fn push_u32_be(buf: &mut Vec<u8>, v: u32) {
    buf.extend_from_slice(&v.to_be_bytes());
}

fn push_u64_be(buf: &mut Vec<u8>, v: u64) {
    buf.extend_from_slice(&v.to_be_bytes());
}

/// Computes the exact layout of `__TEXT`, `__DATA_CONST`, and `__DATA` given code,
/// import count, and cstring payload size so callers can resolve exact `ADRP`/`ADD`/`BL`
/// PC-relative addresses before calling [`emit_macho64`].
pub fn compute_text_layout(
    text_word_count: usize,
    import_count: usize,
    cstring_len: usize,
) -> Result<MachOLayout, String> {
    let text_fileoff = TEXT_CODE_OFFSET;
    let text_vmaddr = TEXT_VMADDR + text_fileoff;
    let text_size = (text_word_count as u64) * 4;
    let stubs_fileoff = align_up(text_fileoff + text_size, 4);
    let stubs_vmaddr = TEXT_VMADDR + stubs_fileoff;
    let stubs_size = (import_count as u64) * 12;
    let cstring_fileoff = align_up(stubs_fileoff + stubs_size, 4);
    let cstring_vmaddr = TEXT_VMADDR + cstring_fileoff;
    let cstring_size = cstring_len as u64;
    let text_seg_size = align_up(cstring_fileoff + cstring_size, DARWIN_PAGE_ALIGN);
    let got_fileoff = text_seg_size;
    let got_vmaddr = TEXT_VMADDR + got_fileoff;
    let data_fileoff = got_fileoff + DARWIN_PAGE_ALIGN;
    let data_vmaddr = TEXT_VMADDR + data_fileoff;
    let linkedit_fileoff = data_fileoff + DARWIN_PAGE_ALIGN;
    let linkedit_vmaddr = TEXT_VMADDR + linkedit_fileoff;
    if import_count * 8 > DARWIN_PAGE_ALIGN as usize {
        return Err("too many GOT imports for single 16 KiB __DATA_CONST segment".to_string());
    }
    Ok(MachOLayout {
        text_fileoff,
        text_vmaddr,
        text_size,
        stubs_fileoff,
        stubs_vmaddr,
        stubs_size,
        cstring_fileoff,
        cstring_vmaddr,
        cstring_size,
        text_seg_size,
        got_fileoff,
        got_vmaddr,
        data_fileoff,
        data_vmaddr,
        linkedit_fileoff,
        linkedit_vmaddr,
        code_sig_fileoff: 0,
        code_sig_size: 0,
    })
}

/// Emits a complete, deterministic, ad-hoc linker-signed Mach-O 64-bit executable.
pub fn emit_macho64(input: &MachOInput) -> Result<(Vec<u8>, MachOLayout), String> {
    if input.data_bytes.len() > DARWIN_PAGE_ALIGN as usize {
        return Err("initial __DATA exceeds 16 KiB segment".to_string());
    }
    let mut layout = compute_text_layout(
        input.text_words.len(),
        input.imports.len(),
        input.cstring_bytes.len(),
    )?;

    // Build __TEXT.__stubs (3 instructions = 12 bytes per import):
    //   ADRP X16, got_page
    //   LDR  X16, [X16, #got_page_off]
    //   BR   X16
    let mut stubs_bytes = Vec::with_capacity(input.imports.len() * 12);
    for idx in 0..input.imports.len() {
        let stub_pc = layout.stubs_vmaddr + (idx as u64) * 12;
        let got_slot_addr = layout.got_vmaddr + (idx as u64) * 8;
        let pc_page = stub_pc & !0xFFF;
        let got_page = got_slot_addr & !0xFFF;
        let page_delta = ((got_page as i64 - pc_page as i64) >> 12) as i32;
        let page_off = (got_slot_addr & 0xFFF) as u16;
        let w0 = enc_adrp(Arm64Reg::X16, page_delta)?;
        let w1 = enc_ldr_x_uimm(Arm64Reg::X16, Arm64Reg::X16, page_off)?;
        let w2 = enc_br(Arm64Reg::X16);
        push_u32_le(&mut stubs_bytes, w0);
        push_u32_le(&mut stubs_bytes, w1);
        push_u32_le(&mut stubs_bytes, w2);
    }

    // Build __DATA_CONST.__got chained bind pointers (DYLD_CHAINED_PTR_64_BIND):
    // bit 63 = bind(1), bits 62..51 = next(stride in 4B units = 2, or 0 for last),
    // bits 50..32 = addend(0), bits 31..24 = 0, bits 23..0 = ordinal(idx).
    let mut got_bytes = Vec::with_capacity(input.imports.len() * 8);
    for idx in 0..input.imports.len() {
        let next_stride: u64 = if idx + 1 < input.imports.len() { 2 } else { 0 };
        let entry: u64 = (1u64 << 63) | (next_stride << 51) | (idx as u64 & 0x00FF_FFFF);
        push_u64_le(&mut got_bytes, entry);
    }

    // Build __LINKEDIT payloads:
    // 1. LC_DYLD_CHAINED_FIXUPS
    let fixups_blob = build_chained_fixups(&input.imports, layout.got_fileoff)?;
    // 2. LC_DYLD_EXPORTS_TRIE (minimal valid empty trie, 8B aligned)
    let exports_blob = vec![0u8; 8];
    // 3. LC_SYMTAB + LC_DYSYMTAB (1 local _main + N undefined libSystem.B.dylib imports)
    let (symtab_blob, strtab_blob, indirect_blob, nsyms) =
        build_symtab(&input.imports, layout.text_vmaddr);

    let fixups_off = layout.linkedit_fileoff as u32;
    let fixups_size = fixups_blob.len() as u32;
    let exports_off = align_up(u64::from(fixups_off + fixups_size), 8) as u32;
    let exports_size = exports_blob.len() as u32;
    let symoff = align_up(u64::from(exports_off + exports_size), 8) as u32;
    let indirectsymoff = align_up(u64::from(symoff) + symtab_blob.len() as u64, 8) as u32;
    let stroff = align_up(u64::from(indirectsymoff) + indirect_blob.len() as u64, 8) as u32;
    let strsize = strtab_blob.len() as u32;
    let cs_off = align_up(u64::from(stroff + strsize), 16) as u32;

    // Exact deterministic size of LC_CODE_SIGNATURE SuperBlob + CodeDirectory
    let cs_size = compute_code_signature_size(cs_off, &input.identifier) as u32;
    layout.code_sig_fileoff = cs_off;
    layout.code_sig_size = cs_size;

    let linkedit_filesize = u64::from(cs_off + cs_size) - layout.linkedit_fileoff;
    let linkedit_vmsize = align_up(linkedit_filesize, DARWIN_PAGE_ALIGN);

    // Build all 14 Load Commands
    let mut cmds = Vec::new();
    let mut ncmds = 0u32;

    // 1. __PAGEZERO
    emit_segment_64(
        &mut cmds,
        "__PAGEZERO",
        0,
        PAGEZERO_SIZE,
        0,
        0,
        VM_PROT_NONE,
        VM_PROT_NONE,
        0,
        &[],
    );
    ncmds += 1;

    // 2. __TEXT (__text, __stubs, __cstring)
    let text_sects = [
        Section64Spec {
            sectname: "__text",
            segname: "__TEXT",
            addr: layout.text_vmaddr,
            size: layout.text_size,
            offset: layout.text_fileoff as u32,
            align_log2: 2,
            flags: S_ATTR_PURE_INSTRUCTIONS | S_ATTR_SOME_INSTRUCTIONS,
            reserved1: 0,
            reserved2: 0,
        },
        Section64Spec {
            sectname: "__stubs",
            segname: "__TEXT",
            addr: layout.stubs_vmaddr,
            size: layout.stubs_size,
            offset: layout.stubs_fileoff as u32,
            align_log2: 2,
            flags: S_SYMBOL_STUBS | S_ATTR_PURE_INSTRUCTIONS | S_ATTR_SOME_INSTRUCTIONS,
            reserved1: 0,
            reserved2: 12,
        },
        Section64Spec {
            sectname: "__cstring",
            segname: "__TEXT",
            addr: layout.cstring_vmaddr,
            size: layout.cstring_size,
            offset: layout.cstring_fileoff as u32,
            align_log2: 0,
            flags: S_CSTRING_LITERALS,
            reserved1: 0,
            reserved2: 0,
        },
    ];
    emit_segment_64(
        &mut cmds,
        "__TEXT",
        TEXT_VMADDR,
        layout.text_seg_size,
        0,
        layout.text_seg_size,
        VM_PROT_READ | VM_PROT_EXEC,
        VM_PROT_READ | VM_PROT_EXEC,
        0,
        &text_sects,
    );
    ncmds += 1;

    // 3. __DATA_CONST (__got, SG_READ_ONLY)
    let got_sects = [Section64Spec {
        sectname: "__got",
        segname: "__DATA_CONST",
        addr: layout.got_vmaddr,
        size: got_bytes.len() as u64,
        offset: layout.got_fileoff as u32,
        align_log2: 3,
        flags: S_NON_LAZY_SYMBOL_POINTERS,
        reserved1: input.imports.len() as u32,
        reserved2: 0,
    }];
    emit_segment_64(
        &mut cmds,
        "__DATA_CONST",
        layout.got_vmaddr,
        DARWIN_PAGE_ALIGN,
        layout.got_fileoff,
        DARWIN_PAGE_ALIGN,
        VM_PROT_READ | VM_PROT_WRITE,
        VM_PROT_READ | VM_PROT_WRITE,
        SG_READ_ONLY,
        &got_sects,
    );
    ncmds += 1;

    // 4. __DATA (__data)
    let data_sects = [Section64Spec {
        sectname: "__data",
        segname: "__DATA",
        addr: layout.data_vmaddr,
        size: (input.data_bytes.len().max(64)) as u64,
        offset: layout.data_fileoff as u32,
        align_log2: 3,
        flags: S_REGULAR,
        reserved1: 0,
        reserved2: 0,
    }];
    emit_segment_64(
        &mut cmds,
        "__DATA",
        layout.data_vmaddr,
        DARWIN_PAGE_ALIGN,
        layout.data_fileoff,
        DARWIN_PAGE_ALIGN,
        VM_PROT_READ | VM_PROT_WRITE,
        VM_PROT_READ | VM_PROT_WRITE,
        0,
        &data_sects,
    );
    ncmds += 1;

    // 5. __LINKEDIT
    emit_segment_64(
        &mut cmds,
        "__LINKEDIT",
        layout.linkedit_vmaddr,
        linkedit_vmsize,
        layout.linkedit_fileoff,
        linkedit_filesize,
        VM_PROT_READ,
        VM_PROT_READ,
        0,
        &[],
    );
    ncmds += 1;

    // 6. LC_DYLD_CHAINED_FIXUPS
    emit_linkedit_data_cmd(&mut cmds, LC_DYLD_CHAINED_FIXUPS, fixups_off, fixups_size);
    ncmds += 1;

    // 7. LC_DYLD_EXPORTS_TRIE
    emit_linkedit_data_cmd(&mut cmds, LC_DYLD_EXPORTS_TRIE, exports_off, exports_size);
    ncmds += 1;

    // 8. LC_SYMTAB
    push_u32_le(&mut cmds, LC_SYMTAB);
    push_u32_le(&mut cmds, 24);
    push_u32_le(&mut cmds, symoff);
    push_u32_le(&mut cmds, nsyms);
    push_u32_le(&mut cmds, stroff);
    push_u32_le(&mut cmds, strsize);
    ncmds += 1;

    // 9. LC_DYSYMTAB
    push_u32_le(&mut cmds, LC_DYSYMTAB);
    push_u32_le(&mut cmds, 80);
    push_u32_le(&mut cmds, 0); // ilocalsym
    push_u32_le(&mut cmds, 1); // nlocalsym (_main)
    push_u32_le(&mut cmds, 1); // iextdefsym
    push_u32_le(&mut cmds, 0); // nextdefsym
    push_u32_le(&mut cmds, 1); // iundefsym
    push_u32_le(&mut cmds, input.imports.len() as u32); // nundefsym
    for _ in 0..6 {
        push_u32_le(&mut cmds, 0); // toc/modtab/extrefsym
    }
    push_u32_le(&mut cmds, indirectsymoff);
    push_u32_le(&mut cmds, (input.imports.len() * 2) as u32); // nindirectsyms (__stubs + __got)
    for _ in 0..4 {
        push_u32_le(&mut cmds, 0); // extrel/locrel
    }
    ncmds += 1;

    // 10. LC_LOAD_DYLINKER (/usr/lib/dyld)
    emit_dylinker_cmd(&mut cmds, "/usr/lib/dyld");
    ncmds += 1;

    // 11. SINGLE LC_LOAD_DYLIB (/usr/lib/libSystem.B.dylib)
    emit_dylib_cmd(&mut cmds, "/usr/lib/libSystem.B.dylib");
    ncmds += 1;

    // 12. LC_MAIN
    push_u32_le(&mut cmds, LC_MAIN);
    push_u32_le(&mut cmds, 24);
    push_u64_le(&mut cmds, layout.text_fileoff); // entryoff from __TEXT
    push_u64_le(&mut cmds, 0); // stacksize default
    ncmds += 1;

    // 13. LC_BUILD_VERSION (macOS 14.0)
    push_u32_le(&mut cmds, LC_BUILD_VERSION);
    push_u32_le(&mut cmds, 24);
    push_u32_le(&mut cmds, PLATFORM_MACOS);
    push_u32_le(&mut cmds, MACOS_14_0);
    push_u32_le(&mut cmds, MACOS_14_0);
    push_u32_le(&mut cmds, 0); // ntools
    ncmds += 1;

    // 14. LC_CODE_SIGNATURE
    emit_linkedit_data_cmd(&mut cmds, LC_CODE_SIGNATURE, cs_off, cs_size);
    ncmds += 1;

    let header_and_cmds_len = 32 + cmds.len();
    if header_and_cmds_len > TEXT_CODE_OFFSET as usize {
        return Err(format!(
            "Mach-O headers ({header_and_cmds_len}B) exceed TEXT_CODE_OFFSET ({TEXT_CODE_OFFSET}B)"
        ));
    }

    // Assemble complete binary up to `cs_off`
    let total_file_len = (cs_off + cs_size) as usize;
    let mut img = vec![0u8; total_file_len];

    // Write mach_header_64 (32B)
    let mut hdr = Vec::with_capacity(32);
    push_u32_le(&mut hdr, MH_MAGIC_64);
    push_u32_le(&mut hdr, CPU_TYPE_ARM64);
    push_u32_le(&mut hdr, CPU_SUBTYPE_ARM64_ALL);
    push_u32_le(&mut hdr, MH_EXECUTE);
    push_u32_le(&mut hdr, ncmds);
    push_u32_le(&mut hdr, cmds.len() as u32);
    push_u32_le(&mut hdr, MH_FLAGS_DARWIN_PIE);
    push_u32_le(&mut hdr, 0); // reserved
    img[0..32].copy_from_slice(&hdr);
    img[32..32 + cmds.len()].copy_from_slice(&cmds);

    // Write __TEXT.__text
    let mut text_pos = layout.text_fileoff as usize;
    for &w in &input.text_words {
        img[text_pos..text_pos + 4].copy_from_slice(&w.to_le_bytes());
        text_pos += 4;
    }
    // Write __TEXT.__stubs
    let stubs_pos = layout.stubs_fileoff as usize;
    img[stubs_pos..stubs_pos + stubs_bytes.len()].copy_from_slice(&stubs_bytes);
    // Write __TEXT.__cstring
    let cs_str_pos = layout.cstring_fileoff as usize;
    img[cs_str_pos..cs_str_pos + input.cstring_bytes.len()].copy_from_slice(&input.cstring_bytes);
    // Write __DATA_CONST.__got
    let got_pos = layout.got_fileoff as usize;
    img[got_pos..got_pos + got_bytes.len()].copy_from_slice(&got_bytes);
    // Write __DATA.__data
    let data_pos = layout.data_fileoff as usize;
    img[data_pos..data_pos + input.data_bytes.len()].copy_from_slice(&input.data_bytes);

    // Write __LINKEDIT sections before LC_CODE_SIGNATURE
    img[fixups_off as usize..fixups_off as usize + fixups_blob.len()]
        .copy_from_slice(&fixups_blob);
    img[exports_off as usize..exports_off as usize + exports_blob.len()]
        .copy_from_slice(&exports_blob);
    img[symoff as usize..symoff as usize + symtab_blob.len()].copy_from_slice(&symtab_blob);
    img[indirectsymoff as usize..indirectsymoff as usize + indirect_blob.len()]
        .copy_from_slice(&indirect_blob);
    img[stroff as usize..stroff as usize + strtab_blob.len()].copy_from_slice(&strtab_blob);

    // Compute and write deterministic ad-hoc LC_CODE_SIGNATURE (SHA-256 page hashes over img[0..cs_off])
    let cs_blob = build_code_signature(&img[..cs_off as usize], &input.identifier, layout.text_seg_size)?;
    if cs_blob.len() != cs_size as usize {
        return Err(format!(
            "LC_CODE_SIGNATURE size mismatch: expected {cs_size}, built {}",
            cs_blob.len()
        ));
    }
    img[cs_off as usize..cs_off as usize + cs_blob.len()].copy_from_slice(&cs_blob);

    Ok((img, layout))
}

struct Section64Spec<'a> {
    sectname: &'a str,
    segname: &'a str,
    addr: u64,
    size: u64,
    offset: u32,
    align_log2: u32,
    flags: u32,
    reserved1: u32,
    reserved2: u32,
}

#[allow(clippy::too_many_arguments)]
fn emit_segment_64(
    out: &mut Vec<u8>,
    segname: &str,
    vmaddr: u64,
    vmsize: u64,
    fileoff: u64,
    filesize: u64,
    maxprot: u32,
    initprot: u32,
    flags: u32,
    sections: &[Section64Spec<'_>],
) {
    let cmdsize = 72u32 + (sections.len() as u32) * 80;
    push_u32_le(out, LC_SEGMENT_64);
    push_u32_le(out, cmdsize);
    out.extend_from_slice(&fixed_name16(segname));
    push_u64_le(out, vmaddr);
    push_u64_le(out, vmsize);
    push_u64_le(out, fileoff);
    push_u64_le(out, filesize);
    push_u32_le(out, maxprot);
    push_u32_le(out, initprot);
    push_u32_le(out, sections.len() as u32);
    push_u32_le(out, flags);
    for s in sections {
        out.extend_from_slice(&fixed_name16(s.sectname));
        out.extend_from_slice(&fixed_name16(s.segname));
        push_u64_le(out, s.addr);
        push_u64_le(out, s.size);
        push_u32_le(out, s.offset);
        push_u32_le(out, s.align_log2);
        push_u32_le(out, 0); // reloff
        push_u32_le(out, 0); // nreloc
        push_u32_le(out, s.flags);
        push_u32_le(out, s.reserved1);
        push_u32_le(out, s.reserved2);
        push_u32_le(out, 0); // reserved3
    }
}

fn emit_linkedit_data_cmd(out: &mut Vec<u8>, cmd: u32, dataoff: u32, datasize: u32) {
    push_u32_le(out, cmd);
    push_u32_le(out, 16);
    push_u32_le(out, dataoff);
    push_u32_le(out, datasize);
}

fn emit_dylinker_cmd(out: &mut Vec<u8>, path: &str) {
    let str_off = 12u32;
    let raw_len = str_off as usize + path.len() + 1;
    let cmdsize = align_up_usize(raw_len, 8);
    push_u32_le(out, LC_LOAD_DYLINKER);
    push_u32_le(out, cmdsize as u32);
    push_u32_le(out, str_off);
    out.extend_from_slice(path.as_bytes());
    out.push(0);
    while out.len() % 8 != 0 {
        out.push(0);
    }
}

fn emit_dylib_cmd(out: &mut Vec<u8>, path: &str) {
    let str_off = 24u32;
    let raw_len = str_off as usize + path.len() + 1;
    let cmdsize = align_up_usize(raw_len, 8);
    push_u32_le(out, LC_LOAD_DYLIB);
    push_u32_le(out, cmdsize as u32);
    push_u32_le(out, str_off);
    push_u32_le(out, 2); // deterministic timestamp (Apple ld64 standard constant 2)
    push_u32_le(out, 0x0547_0000); // current_version (libSystem.B.dylib 1351.0.0)
    push_u32_le(out, 0x0001_0000); // compatibility_version (1.0.0)
    out.extend_from_slice(path.as_bytes());
    out.push(0);
    while out.len() % 8 != 0 {
        out.push(0);
    }
}

/// Builds a valid `LC_DYLD_CHAINED_FIXUPS` blob binding `imports` into `__DATA_CONST.__got`
/// (segment index 2 in our 5-segment layout: 0=__PAGEZERO, 1=__TEXT, 2=__DATA_CONST, 3=__DATA, 4=__LINKEDIT).
fn build_chained_fixups(imports: &[String], data_const_fileoff: u64) -> Result<Vec<u8>, String> {
    // 1. Symbol pool starts with 1 NUL byte
    let mut syms_pool = vec![0u8];
    let mut import_entries = Vec::with_capacity(imports.len());
    for sym in imports {
        let name_off = syms_pool.len() as u32;
        if name_off >= (1u32 << 23) {
            return Err("chained fixups symbol pool overflow".to_string());
        }
        // dyld_chained_import: bits 0..8 = lib_ordinal(1), bit 8 = weak(0), bits 9..32 = name_offset
        let entry = 1u32 | (name_off << 9);
        import_entries.push(entry);
        syms_pool.extend_from_slice(sym.as_bytes());
        syms_pool.push(0);
    }

    // 2. dyld_chained_starts_in_image (5 segments) + 1 dyld_chained_starts_in_segment for __DATA_CONST
    let starts_header_size = 4 + 5 * 4; // seg_count(u32) + 5 seg_info_offset(u32) = 24B
    let seg_info_offset_in_starts = starts_header_size as u32;
    let mut seg_info = Vec::new();
    // dyld_chained_starts_in_segment: size(u32), page_size(u16), pointer_format(u16),
    // segment_offset(u64), max_valid_pointer(u32), page_count(u16), page_start[1](u16) = 24B
    let seg_info_size = 24u32;
    push_u32_le(&mut seg_info, seg_info_size);
    push_u16_le(&mut seg_info, DARWIN_PAGE_ALIGN as u16);
    push_u16_le(&mut seg_info, DYLD_CHAINED_PTR_64);
    push_u64_le(&mut seg_info, data_const_fileoff);
    push_u32_le(&mut seg_info, 0);
    push_u16_le(&mut seg_info, 1); // 1 page
    let first_start = if imports.is_empty() {
        DYLD_CHAINED_PTR_START_NONE
    } else {
        0u16
    };
    push_u16_le(&mut seg_info, first_start);

    let mut starts_blob = Vec::with_capacity(starts_header_size + seg_info.len());
    push_u32_le(&mut starts_blob, 5); // seg_count
    push_u32_le(&mut starts_blob, 0); // __PAGEZERO
    push_u32_le(&mut starts_blob, 0); // __TEXT
    push_u32_le(&mut starts_blob, seg_info_offset_in_starts); // __DATA_CONST
    push_u32_le(&mut starts_blob, 0); // __DATA
    push_u32_le(&mut starts_blob, 0); // __LINKEDIT
    starts_blob.extend_from_slice(&seg_info);

    // 3. dyld_chained_fixups_header (28 bytes -> padded to 32)
    let starts_offset = 32u32;
    let imports_offset = starts_offset + align_up_usize(starts_blob.len(), 4) as u32;
    let symbols_offset = imports_offset + (import_entries.len() as u32) * 4;

    let mut out = Vec::new();
    push_u32_le(&mut out, 0); // fixups_version
    push_u32_le(&mut out, starts_offset);
    push_u32_le(&mut out, imports_offset);
    push_u32_le(&mut out, symbols_offset);
    push_u32_le(&mut out, import_entries.len() as u32);
    push_u32_le(&mut out, DYLD_CHAINED_IMPORT);
    push_u32_le(&mut out, 0); // symbols_format (uncompressed)
    push_u32_le(&mut out, 0); // padding to 32B
    out.extend_from_slice(&starts_blob);
    while out.len() < imports_offset as usize {
        out.push(0);
    }
    for e in import_entries {
        push_u32_le(&mut out, e);
    }
    out.extend_from_slice(&syms_pool);
    while out.len() % 8 != 0 {
        out.push(0);
    }
    Ok(out)
}

/// Builds `LC_SYMTAB` + `LC_DYSYMTAB` tables: 1 local `_main` + N undefined external imports.
fn build_symtab(imports: &[String], main_vmaddr: u64) -> (Vec<u8>, Vec<u8>, Vec<u8>, u32) {
    let mut strtab = vec![0u8];
    let mut symtab = Vec::new();

    // Symbol 0: local _main in section 1 (__TEXT.__text)
    let main_strx = strtab.len() as u32;
    strtab.extend_from_slice(b"_main\0");
    push_u32_le(&mut symtab, main_strx);
    symtab.push(0x0E); // N_SECT
    symtab.push(1); // n_sect = 1 (__TEXT.__text)
    push_u16_le(&mut symtab, 0); // n_desc
    push_u64_le(&mut symtab, main_vmaddr);

    // Symbols 1..=N: undefined external imports from libSystem.B.dylib (two-level ordinal 1)
    for sym in imports {
        let strx = strtab.len() as u32;
        strtab.extend_from_slice(sym.as_bytes());
        strtab.push(0);
        push_u32_le(&mut symtab, strx);
        symtab.push(0x01); // N_EXT | N_UNDF
        symtab.push(0); // NO_SECT
        push_u16_le(&mut symtab, 1u16 << 8); // GET_LIBRARY_ORDINAL = 1
        push_u64_le(&mut symtab, 0);
    }
    while strtab.len() % 8 != 0 {
        strtab.push(0);
    }

    // Indirect symbol table: first N entries for __stubs, next N entries for __got
    let mut indirect = Vec::with_capacity(imports.len() * 8);
    for _pass in 0..2 {
        for idx in 0..imports.len() {
            push_u32_le(&mut indirect, (idx + 1) as u32);
        }
    }

    (symtab, strtab, indirect, (imports.len() + 1) as u32)
}

/// Computes exact byte size of the deterministic SuperBlob + CodeDirectory (`CS_VERSION_EXECSEG`).
pub fn compute_code_signature_size(code_limit: u32, identifier: &str) -> usize {
    let n_code_slots = (code_limit as usize).div_ceil(CS_PAGE_SIZE);
    // SuperBlob header (12B) + 1 BlobIndex (8B) = 20B
    let super_hdr = 20usize;
    // CodeDirectory v0x20400 fixed header = 88B (up through execSegFlags)
    let cd_hdr = 88usize;
    let ident_len = identifier.len() + 1;
    let cd_len = cd_hdr + ident_len + n_code_slots * (CS_HASH_SIZE_SHA256 as usize);
    align_up_usize(super_hdr + cd_len, 16)
}

/// Builds a deterministic Apple Silicon linker-signed ad-hoc `LC_CODE_SIGNATURE`
/// (`CSMAGIC_EMBEDDED_SIGNATURE` + `CSMAGIC_CODEDIRECTORY`, `CS_ADHOC | CS_LINKER_SIGNED`,
/// real FIPS 180-4 SHA-256 hashes over every 4096-byte page of `image_before_sig`).
pub fn build_code_signature(
    image_before_sig: &[u8],
    identifier: &str,
    text_seg_size: u64,
) -> Result<Vec<u8>, String> {
    let code_limit = image_before_sig.len() as u32;
    let n_code_slots = (code_limit as usize).div_ceil(CS_PAGE_SIZE);
    let cd_hdr: u32 = 88;
    let ident_offset: u32 = cd_hdr;
    let ident_bytes_len = (identifier.len() + 1) as u32;
    let hash_offset: u32 = ident_offset + ident_bytes_len;
    let cd_len: u32 = hash_offset + (n_code_slots as u32) * u32::from(CS_HASH_SIZE_SHA256);

    let super_hdr: u32 = 20;
    let total_len = align_up_usize((super_hdr + cd_len) as usize, 16) as u32;

    let mut out = Vec::with_capacity(total_len as usize);
    // CS_SuperBlob (all fields big-endian per Apple cs_blobs.h)
    push_u32_be(&mut out, CSMAGIC_EMBEDDED_SIGNATURE);
    push_u32_be(&mut out, total_len);
    push_u32_be(&mut out, 1); // count = 1 (CodeDirectory)
    // CS_BlobIndex[0]
    push_u32_be(&mut out, CSSLOT_CODEDIRECTORY);
    push_u32_be(&mut out, super_hdr);

    // CS_CodeDirectory (version 0x20400, 88-byte fixed header)
    push_u32_be(&mut out, CSMAGIC_CODEDIRECTORY); // 0
    push_u32_be(&mut out, cd_len); // 4
    push_u32_be(&mut out, CS_VERSION_EXECSEG); // 8
    push_u32_be(&mut out, CS_FLAGS_ADHOC_LINKER_SIGNED); // 12
    push_u32_be(&mut out, hash_offset); // 16
    push_u32_be(&mut out, ident_offset); // 20
    push_u32_be(&mut out, 0); // 24: nSpecialSlots
    push_u32_be(&mut out, n_code_slots as u32); // 28: nCodeSlots
    push_u32_be(&mut out, code_limit); // 32: codeLimit
    out.push(CS_HASH_SIZE_SHA256); // 36: hashSize
    out.push(CS_HASHTYPE_SHA256); // 37: hashType
    out.push(0); // 38: platform
    out.push(CS_PAGE_SHIFT); // 39: pageSize (log2 = 12 -> 4096B)
    push_u32_be(&mut out, 0); // 40: spare2
    push_u32_be(&mut out, 0); // 44: scatterOffset
    push_u32_be(&mut out, 0); // 48: teamOffset
    push_u32_be(&mut out, 0); // 52: spare3
    push_u64_be(&mut out, 0); // 56: codeLimit64 (0 => use 32-bit codeLimit)
    push_u64_be(&mut out, 0); // 64: execSegBase
    push_u64_be(&mut out, text_seg_size); // 72: execSegLimit
    push_u64_be(&mut out, CS_EXECSEG_MAIN_BINARY); // 80: execSegFlags (end=88)

    // Identifier string (NUL-terminated)
    out.extend_from_slice(identifier.as_bytes());
    out.push(0);

    // Real SHA-256 page hashes over every 4096-byte page of image_before_sig
    let mut off = 0usize;
    while off < image_before_sig.len() {
        let end = (off + CS_PAGE_SIZE).min(image_before_sig.len());
        let page_hash = sha256(&image_before_sig[off..end]);
        out.extend_from_slice(&page_hash);
        off = end;
    }

    while out.len() < total_len as usize {
        out.push(0);
    }
    Ok(out)
}
