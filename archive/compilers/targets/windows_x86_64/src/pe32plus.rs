//! Deterministic PE32+ (Windows x86_64) executable emitter (Lock 3 §4.1).
//!
//! Emits byte-deterministic Windows x86_64 console executables with:
//! - 64-byte DOS header (`MZ`, `e_lfanew = 0x40`)
//! - `PE\0\0`, `Machine = 0x8664`, `TimeDateStamp = 0`, `Magic = 0x020B`,
//!   `Subsystem = WINDOWS_CUI (3)`, `SectionAlignment = 0x1000`, `FileAlignment = 0x200`
//! - `DllCharacteristics = 0x8160` (`HIGH_ENTROPY_VA | DYNAMIC_BASE | NX_COMPAT | TERMINAL_SERVER_AWARE`)
//! - 3 W^X sections:
//!   1. `.text` (`0x60000020` RX, RVA `0x1000`)
//!   2. `.rdata` (`0x40000040` R, single-DLL `KERNEL32.dll` IDT/ILT/IAT + UTF-16LE wide strings + rodata)
//!   3. `.data` (`0xC0000040` RW, zero-initialized scratch/state)
//! - 100% RIP-relative code/data, zero absolute 64-bit addresses.

pub const DOS_MAGIC_MZ: u16 = 0x5A4D;
pub const PE_E_LFANEW: u32 = 0x40;
pub const PE_SIGNATURE: u32 = 0x0000_4550; // "PE\0\0"
pub const IMAGE_FILE_MACHINE_AMD64: u16 = 0x8664;
pub const PE_FILE_CHARS: u16 = 0x0022; // EXECUTABLE_IMAGE | LARGE_ADDRESS_AWARE
pub const PE32PLUS_MAGIC: u16 = 0x020B;
pub const IMAGE_SUBSYSTEM_WINDOWS_CUI: u16 = 3;
pub const PE_SECTION_ALIGNMENT: u32 = 0x1000;
pub const PE_FILE_ALIGNMENT: u32 = 0x0200;
pub const PE_IMAGE_BASE: u64 = 0x0000_0001_4000_0000;
pub const PE_DLL_CHARS: u16 = 0x8160; // HIGH_ENTROPY_VA | DYNAMIC_BASE | NX_COMPAT | TERMINAL_SERVER_AWARE

pub const SCN_TEXT_RX: u32 = 0x6000_0020; // CNT_CODE | MEM_EXECUTE | MEM_READ
pub const SCN_RDATA_R: u32 = 0x4000_0040; // CNT_INITIALIZED_DATA | MEM_READ
pub const SCN_DATA_RW: u32 = 0xC000_0040; // CNT_INITIALIZED_DATA | MEM_READ | MEM_WRITE

pub const TEXT_RVA: u32 = 0x1000;
pub const HEADERS_FILE_SIZE: u32 = 0x0200;

/// Deterministic `.rdata` layout computed before code emission so `.text` can emit
/// exact RIP-relative `[RIP + disp32]` offsets to IAT slots and UTF-16LE strings.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PeRdataLayout {
    pub rdata_rva: u32,
    pub iat_rva: u32,
    pub iat_size: u32,
    pub idt_rva: u32,
    pub idt_size: u32,
    pub ilt_rva: u32,
    pub rodata_start_rva: u32,
    pub rdata_bytes: Vec<u8>,
    pub data_rva: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PeLayout {
    pub text_rva: u32,
    pub text_raw_off: u32,
    pub text_vsize: u32,
    pub rdata_rva: u32,
    pub rdata_raw_off: u32,
    pub rdata_vsize: u32,
    pub iat_rva: u32,
    pub iat_size: u32,
    pub idt_rva: u32,
    pub idt_size: u32,
    pub data_rva: u32,
    pub data_raw_off: u32,
    pub data_vsize: u32,
    pub size_of_image: u32,
}

fn align_up_u32(val: u32, align: u32) -> u32 {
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

fn push_u16_le(buf: &mut Vec<u8>, v: u16) {
    buf.extend_from_slice(&v.to_le_bytes());
}

fn push_u32_le(buf: &mut Vec<u8>, v: u32) {
    buf.extend_from_slice(&v.to_le_bytes());
}

fn push_u64_le(buf: &mut Vec<u8>, v: u64) {
    buf.extend_from_slice(&v.to_le_bytes());
}

fn fixed_name8(name: &str) -> [u8; 8] {
    let mut out = [0u8; 8];
    let bytes = name.as_bytes();
    let n = bytes.len().min(8);
    out[..n].copy_from_slice(&bytes[..n]);
    out
}

/// Builds the complete `.rdata` section (SINGLE-DLL `KERNEL32.dll` IAT + IDT + ILT +
/// Hint/Name entries + `rodata_payload` containing UTF-16LE wide paths & read-only data)
/// at `rdata_rva`, returning exact RVAs for every IAT slot and the start of `rodata_payload`.
pub fn build_rdata_section(
    text_vsize: u32,
    imports: &[String],
    rodata_payload: &[u8],
) -> PeRdataLayout {
    let text_aligned_va = align_up_u32(text_vsize.max(1), PE_SECTION_ALIGNMENT);
    let rdata_rva = TEXT_RVA + text_aligned_va;

    // Layout inside .rdata:
    //   [0 .. iat_size): IAT (8B per import + 8B NUL terminator)
    //   [idt_off .. idt_off + 40): IDT (1 × 20B descriptor for KERNEL32.dll + 20B zero terminator)
    //   [ilt_off .. ilt_off + iat_size): ILT (identical to IAT pre-binding)
    //   [dll_name_off ..): "KERNEL32.dll\0" (padded to 2B)
    //   [hints_off ..): Hint/Name entries (le16(0) || ascii || \0, 2B aligned)
    //   [rodata_off ..): 8B-aligned rodata_payload (UTF-16LE paths + bytes)
    let iat_size = ((imports.len() + 1) * 8) as u32;
    let iat_off = 0u32;
    let idt_off = iat_off + iat_size;
    let idt_size = 40u32; // 2 descriptors (KERNEL32.dll + NUL)
    let ilt_off = align_up_u32(idt_off + idt_size, 8);
    let dll_name_off = ilt_off + iat_size;
    let dll_name = b"KERNEL32.dll\0";
    let hints_off = align_up_u32(dll_name_off + dll_name.len() as u32, 2);

    let mut hint_name_bytes = Vec::new();
    let mut hint_rvas = Vec::with_capacity(imports.len());
    for sym in imports {
        while hint_name_bytes.len() % 2 != 0 {
            hint_name_bytes.push(0);
        }
        let rva = rdata_rva + hints_off + hint_name_bytes.len() as u32;
        hint_rvas.push(rva);
        push_u16_le(&mut hint_name_bytes, 0); // hint = 0
        hint_name_bytes.extend_from_slice(sym.as_bytes());
        hint_name_bytes.push(0);
    }
    let rodata_off = align_up_u32(hints_off + hint_name_bytes.len() as u32, 8);
    let total_rdata = rodata_off as usize + rodata_payload.len();
    let mut rdata = vec![0u8; total_rdata];

    // Write IAT & ILT
    for (idx, &hn_rva) in hint_rvas.iter().enumerate() {
        let iat_pos = iat_off as usize + idx * 8;
        let ilt_pos = ilt_off as usize + idx * 8;
        let entry = u64::from(hn_rva).to_le_bytes();
        rdata[iat_pos..iat_pos + 8].copy_from_slice(&entry);
        rdata[ilt_pos..ilt_pos + 8].copy_from_slice(&entry);
    }

    // Write IDT[0] for KERNEL32.dll (20 bytes)
    let idt0 = idt_off as usize;
    rdata[idt0..idt0 + 4].copy_from_slice(&(rdata_rva + ilt_off).to_le_bytes()); // OriginalFirstThunk (ILT)
    // TimeDateStamp = 0, ForwarderChain = 0 (already 0)
    rdata[idt0 + 12..idt0 + 16].copy_from_slice(&(rdata_rva + dll_name_off).to_le_bytes()); // Name RVA
    rdata[idt0 + 16..idt0 + 20].copy_from_slice(&(rdata_rva + iat_off).to_le_bytes()); // FirstThunk (IAT)

    // Write DLL name, Hint/Name table, and rodata payload
    rdata[dll_name_off as usize..dll_name_off as usize + dll_name.len()].copy_from_slice(dll_name);
    rdata[hints_off as usize..hints_off as usize + hint_name_bytes.len()]
        .copy_from_slice(&hint_name_bytes);
    rdata[rodata_off as usize..rodata_off as usize + rodata_payload.len()]
        .copy_from_slice(rodata_payload);

    let rdata_aligned_va = align_up_u32((rdata.len() as u32).max(1), PE_SECTION_ALIGNMENT);
    let data_rva = rdata_rva + rdata_aligned_va;

    PeRdataLayout {
        rdata_rva,
        iat_rva: rdata_rva + iat_off,
        iat_size,
        idt_rva: rdata_rva + idt_off,
        idt_size,
        ilt_rva: rdata_rva + ilt_off,
        rodata_start_rva: rdata_rva + rodata_off,
        rdata_bytes: rdata,
        data_rva,
    }
}

/// Emits a complete, deterministic PE32+ Windows x86_64 console executable.
pub fn emit_pe32plus(
    text_bytes: &[u8],
    rdata: &PeRdataLayout,
    data_bytes: &[u8],
) -> Result<(Vec<u8>, PeLayout), String> {
    if text_bytes.is_empty() {
        return Err("PE32+ .text section cannot be empty".to_string());
    }
    let text_vsize = text_bytes.len() as u32;
    let text_raw_size = align_up_u32(text_vsize, PE_FILE_ALIGNMENT);
    let rdata_vsize = rdata.rdata_bytes.len() as u32;
    let rdata_raw_size = align_up_u32(rdata_vsize.max(1), PE_FILE_ALIGNMENT);
    let data_vsize = (data_bytes.len() as u32).max(64);
    let data_raw_size = align_up_u32(data_vsize, PE_FILE_ALIGNMENT);

    let text_raw_off = HEADERS_FILE_SIZE;
    let rdata_raw_off = text_raw_off + text_raw_size;
    let data_raw_off = rdata_raw_off + rdata_raw_size;
    let total_file_size = (data_raw_off + data_raw_size) as usize;

    let size_of_image = rdata.data_rva + align_up_u32(data_vsize, PE_SECTION_ALIGNMENT);

    let mut img = vec![0u8; total_file_size];

    // 1. 64-byte DOS Header (e_magic = "MZ", e_lfanew = 0x40)
    img[0..2].copy_from_slice(&DOS_MAGIC_MZ.to_le_bytes());
    img[0x3C..0x40].copy_from_slice(&PE_E_LFANEW.to_le_bytes());

    // 2. PE Signature ("PE\0\0") at 0x40
    let mut hdr = Vec::with_capacity(400);
    push_u32_le(&mut hdr, PE_SIGNATURE);

    // 3. COFF File Header (20 bytes)
    push_u16_le(&mut hdr, IMAGE_FILE_MACHINE_AMD64);
    push_u16_le(&mut hdr, 3); // NumberOfSections (.text, .rdata, .data)
    push_u32_le(&mut hdr, 0); // TimeDateStamp = 0 (deterministic!)
    push_u32_le(&mut hdr, 0); // PointerToSymbolTable
    push_u32_le(&mut hdr, 0); // NumberOfSymbols
    push_u16_le(&mut hdr, 240); // SizeOfOptionalHeader (PE32+ with 16 data directories)
    push_u16_le(&mut hdr, PE_FILE_CHARS);

    // 4. PE32+ Optional Header (240 bytes)
    push_u16_le(&mut hdr, PE32PLUS_MAGIC);
    hdr.push(14); // MajorLinkerVersion
    hdr.push(0); // MinorLinkerVersion
    push_u32_le(&mut hdr, text_raw_size); // SizeOfCode
    push_u32_le(&mut hdr, rdata_raw_size + data_raw_size); // SizeOfInitializedData
    push_u32_le(&mut hdr, 0); // SizeOfUninitializedData
    push_u32_le(&mut hdr, TEXT_RVA); // AddressOfEntryPoint
    push_u32_le(&mut hdr, TEXT_RVA); // BaseOfCode
    push_u64_le(&mut hdr, PE_IMAGE_BASE); // ImageBase = 0x140000000
    push_u32_le(&mut hdr, PE_SECTION_ALIGNMENT); // SectionAlignment = 0x1000
    push_u32_le(&mut hdr, PE_FILE_ALIGNMENT); // FileAlignment = 0x200
    push_u16_le(&mut hdr, 6); // MajorOperatingSystemVersion
    push_u16_le(&mut hdr, 0); // MinorOperatingSystemVersion
    push_u16_le(&mut hdr, 0); // MajorImageVersion
    push_u16_le(&mut hdr, 0); // MinorImageVersion
    push_u16_le(&mut hdr, 6); // MajorSubsystemVersion
    push_u16_le(&mut hdr, 0); // MinorSubsystemVersion
    push_u32_le(&mut hdr, 0); // Win32VersionValue
    push_u32_le(&mut hdr, size_of_image); // SizeOfImage
    push_u32_le(&mut hdr, HEADERS_FILE_SIZE); // SizeOfHeaders = 0x200
    push_u32_le(&mut hdr, 0); // CheckSum
    push_u16_le(&mut hdr, IMAGE_SUBSYSTEM_WINDOWS_CUI); // Subsystem = 3
    push_u16_le(&mut hdr, PE_DLL_CHARS); // DllCharacteristics = 0x8160
    push_u64_le(&mut hdr, 0x10_0000); // SizeOfStackReserve (1 MiB)
    push_u64_le(&mut hdr, 0x1000); // SizeOfStackCommit (4 KiB)
    push_u64_le(&mut hdr, 0x10_0000); // SizeOfHeapReserve (1 MiB)
    push_u64_le(&mut hdr, 0x1000); // SizeOfHeapCommit (4 KiB)
    push_u32_le(&mut hdr, 0); // LoaderFlags
    push_u32_le(&mut hdr, 16); // NumberOfRvaAndSizes

    // 16 Data Directories (16 × 8 = 128 bytes)
    for idx in 0..16usize {
        match idx {
            1 => {
                // Import Table (IDT)
                push_u32_le(&mut hdr, rdata.idt_rva);
                push_u32_le(&mut hdr, rdata.idt_size);
            }
            12 => {
                // IAT
                push_u32_le(&mut hdr, rdata.iat_rva);
                push_u32_le(&mut hdr, rdata.iat_size);
            }
            _ => {
                push_u32_le(&mut hdr, 0);
                push_u32_le(&mut hdr, 0);
            }
        }
    }

    // 5. 3 W^X Section Headers (3 × 40 = 120 bytes)
    emit_section_hdr(&mut hdr, ".text", text_vsize, TEXT_RVA, text_raw_size, text_raw_off, SCN_TEXT_RX);
    emit_section_hdr(
        &mut hdr,
        ".rdata",
        rdata_vsize,
        rdata.rdata_rva,
        rdata_raw_size,
        rdata_raw_off,
        SCN_RDATA_R,
    );
    emit_section_hdr(
        &mut hdr,
        ".data",
        data_vsize,
        rdata.data_rva,
        data_raw_size,
        data_raw_off,
        SCN_DATA_RW,
    );

    if PE_E_LFANEW as usize + hdr.len() > HEADERS_FILE_SIZE as usize {
        return Err("PE32+ headers overflow FileAlignment (0x200)".to_string());
    }
    img[PE_E_LFANEW as usize..PE_E_LFANEW as usize + hdr.len()].copy_from_slice(&hdr);

    // Write section bodies
    img[text_raw_off as usize..text_raw_off as usize + text_bytes.len()].copy_from_slice(text_bytes);
    img[rdata_raw_off as usize..rdata_raw_off as usize + rdata.rdata_bytes.len()]
        .copy_from_slice(&rdata.rdata_bytes);
    img[data_raw_off as usize..data_raw_off as usize + data_bytes.len()].copy_from_slice(data_bytes);

    Ok((
        img,
        PeLayout {
            text_rva: TEXT_RVA,
            text_raw_off,
            text_vsize,
            rdata_rva: rdata.rdata_rva,
            rdata_raw_off,
            rdata_vsize,
            iat_rva: rdata.iat_rva,
            iat_size: rdata.iat_size,
            idt_rva: rdata.idt_rva,
            idt_size: rdata.idt_size,
            data_rva: rdata.data_rva,
            data_raw_off,
            data_vsize,
            size_of_image,
        },
    ))
}

fn emit_section_hdr(
    out: &mut Vec<u8>,
    name: &str,
    vsize: u32,
    vaddr: u32,
    raw_size: u32,
    raw_off: u32,
    characteristics: u32,
) {
    out.extend_from_slice(&fixed_name8(name));
    push_u32_le(out, vsize);
    push_u32_le(out, vaddr);
    push_u32_le(out, raw_size);
    push_u32_le(out, raw_off);
    push_u32_le(out, 0); // PointerToRelocations
    push_u32_le(out, 0); // PointerToLinenumbers
    push_u16_le(out, 0); // NumberOfRelocations
    push_u16_le(out, 0); // NumberOfLinenumbers
    push_u32_le(out, characteristics);
}
