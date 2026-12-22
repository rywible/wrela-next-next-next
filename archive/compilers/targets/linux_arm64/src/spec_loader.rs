#![forbid(unsafe_code)]

//! Parser and validator for `specs/targets/linux_arm64/{isa.hol,syscalls.hol}`.
//!
//! Uses `holw_sdk::v2::parse_hol_v2(..., true)` to cryptographically verify each
//! `.hol` v2 `WRELA-V2-HOLFILE\0` pin and extracts all 58 baseline ARMv8.0-A +
//! NEON `IsaRow` entries (`0x3036_0100..=0x3036_0139`) and all 20 Linux AArch64
//! `SyscallRow` entries (`0x3036_1100..=0x3036_1113`) directly from the AST.
//!
//! Zero `unsafe`, zero `.unwrap()`, zero `.expect()`, zero `panic!`.

use std::collections::HashMap;
use std::fmt;
use std::path::Path;

use holw_sdk::v2::{parse_hol_v2, Digest128, HolV2Form, V2Term};

/// External ID block reserved for `linux_arm64` compiler defs (Lock 3 §1.1).
pub const LINUX_ARM64_COMPILER_ID_RANGE: (u32, u32) = (0x303D_1000, 0x303D_1FFF);

/// Canonical Lock 3 §1.2 target & format identifiers for `linux_arm64`.
pub const TARGET_ID_LINUX_ARM64: u16 = 0x0003;
pub const FORMAT_ID_ELF64: u8 = 1;

/// Exact instruction and syscall counts pinned by Lock 3 §3.4–§3.5.
pub const EXPECTED_ISA_ROW_COUNT: usize = 58;
pub const EXPECTED_SYSCALL_ROW_COUNT: usize = 20;

/// Globally reserved platform register (`x18`) per Lock 3 §3.4.
pub const RESERVED_REG_X18: u8 = 18;

// Reconciled `0x3011`/`0x3012`/`0x3034`/`0x3036` constant IDs from `isa.hol` & `syscalls.hol`.
const C_BOOL_TRUE: u32 = 0x0000_0064;
const C_BOOL_FALSE: u32 = 0x3000_0002;
const C_NIB_BASE: u32 = 0x3011_0020;
const C_BNIL: u32 = 0x3012_0000;
const C_BCONS: u32 = 0x3012_0001;
const C_B8: u32 = 0x3012_0002;
const C_SYSCALL_ROW: u32 = 0x3034_0021;
const C_ISA_ROW: u32 = 0x3034_0080;

const C_ARM64_NAT_U16: u32 = 0x3036_0001;
const C_ARM64_BV8_NIBS: u32 = 0x3036_0002;
const C_ARM64_BV32_NIBS: u32 = 0x3036_0003;
const C_ARM64_ISA_ROW_BASE: u32 = 0x3036_0100;

const C_ARM64_SYS_NAT_U16: u32 = 0x3036_1001;
const C_ARM64_SYS_BV8_NIBS: u32 = 0x3036_1002;
const C_ARM64_SYS_ROW_BASE: u32 = 0x3036_1100;

/// Role flag bits on `IsaRow::role_flags` (Lock 3 §2.4, §3.2).
pub const RF_IS_MEM: u8 = 0x01;
pub const RF_IS_COND_BRANCH: u8 = 0x02;
pub const RF_IS_INDIRECT_CF: u8 = 0x04;
pub const RF_IS_VARLAT: u8 = 0x08;
pub const RF_IS_SYSCALL: u8 = 0x10;
pub const RF_IS_TRAP: u8 = 0x20;
pub const RF_READS_FLAGS: u8 = 0x40;
pub const RF_WRITES_FLAGS: u8 = 0x80;

/// Canonical mnemonic names matching `op_id = 0..=57` in `specs/targets/linux_arm64/isa.hol`.
pub const ARM64_MNEMONICS: [&str; EXPECTED_ISA_ROW_COUNT] = [
    "MOVZ_64",
    "MOVK_64",
    "ORR_REG_64",
    "ADR",
    "ADRP",
    "CSEL_64",
    "CSINC_64",
    "ADD_REG_64",
    "ADD_IMM_64",
    "SUB_REG_64",
    "SUB_IMM_64",
    "SUBS_REG_64",
    "SUBS_IMM_64",
    "MUL_64",
    "UMULH_64",
    "MSUB_64",
    "AND_REG_64",
    "ANDS_REG_64",
    "EOR_REG_64",
    "LSLV_64",
    "LSRV_64",
    "ASRV_64",
    "RORV_64",
    "UBFM_64",
    "SBFM_64",
    "UDIV_64",
    "SDIV_64",
    "B",
    "BL",
    "RET",
    "B_COND",
    "CBZ_64",
    "BLR",
    "BR",
    "LDRB_UIMM",
    "LDRH_UIMM",
    "LDR_W_UIMM",
    "LDR_X_UIMM",
    "STRB_UIMM",
    "STRH_UIMM",
    "STR_W_UIMM",
    "STR_X_UIMM",
    "STP_X_PRE",
    "LDP_X_POST",
    "LDR_Q_UIMM",
    "STR_Q_UIMM",
    "ADD_4S",
    "SUB_4S",
    "MUL_4S",
    "AND_16B",
    "ORR_16B",
    "EOR_16B",
    "DUP_4S_GP",
    "UMOV_W_LANE",
    "DSB_ISH",
    "CSDB",
    "BRK",
    "SVC_0",
];

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SpecError {
    Io(String),
    Parse(String),
    MalformedTerm(String),
    InvariantViolation(String),
}

impl fmt::Display for SpecError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Io(s) => write!(f, "spec I/O error: {s}"),
            Self::Parse(s) => write!(f, "spec parse error: {s}"),
            Self::MalformedTerm(s) => write!(f, "malformed spec term: {s}"),
            Self::InvariantViolation(s) => write!(f, "spec invariant violation: {s}"),
        }
    }
}

impl std::error::Error for SpecError {}

/// One parsed `IsaRow` from `specs/targets/linux_arm64/isa.hol`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IsaSpecRow {
    pub op_id: u16,
    pub ext_id: u32,
    pub mnemonic: &'static str,
    pub match_word: u32,
    pub mask_word: u32,
    pub op_class: u8,
    pub role_flags: u8,
    pub is_constant_time: bool,
}

impl IsaSpecRow {
    /// Returns `true` iff 32-bit LE instruction `word` matches this row's `(match, mask)`.
    pub const fn matches(&self, word: u32) -> bool {
        (word & self.mask_word) == self.match_word
    }
}

/// One parsed `SyscallRow` from `specs/targets/linux_arm64/syscalls.hol`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SyscallSpecRow {
    pub row_id: u16,
    pub ext_id: u32,
    pub nr: u16,
    pub eff_tag: u8,
    pub n_args: u8,
    pub abi_flags: u8,
    pub name: String,
}

/// Complete parsed & pin-verified Linux ARM64 Category-2 specification.
#[derive(Debug, Clone)]
pub struct LinuxArm64Spec {
    pub isa_pin: Digest128,
    pub syscalls_pin: Digest128,
    pub isa_rows: Vec<IsaSpecRow>,
    pub syscall_rows: Vec<SyscallSpecRow>,
    pub reserved_reg: u8,
    pub em_aarch64: u16,
    pub base_vaddr: u32,
    pub page_align: u32,
}

impl LinuxArm64Spec {
    /// Loads and pin-verifies `specs/targets/linux_arm64/{isa.hol,syscalls.hol}`
    /// relative to the workspace root (resolved from `CARGO_MANIFEST_DIR`).
    pub fn load_workspace_default() -> Result<Self, SpecError> {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../..");
        let isa_path = root.join("specs/targets/linux_arm64/isa.hol");
        let sys_path = root.join("specs/targets/linux_arm64/syscalls.hol");
        Self::load_from_paths(&isa_path, &sys_path)
    }

    /// Loads and pin-verifies explicit `isa.hol` and `syscalls.hol` paths.
    pub fn load_from_paths(isa_path: &Path, syscalls_path: &Path) -> Result<Self, SpecError> {
        let isa_src = std::fs::read_to_string(isa_path)
            .map_err(|e| SpecError::Io(format!("{}: {e}", isa_path.display())))?;
        let sys_src = std::fs::read_to_string(syscalls_path)
            .map_err(|e| SpecError::Io(format!("{}: {e}", syscalls_path.display())))?;
        Self::parse_sources(&isa_src, &sys_src)
    }

    /// Parses and cryptographically pin-verifies `isa.hol` and `syscalls.hol` source text.
    pub fn parse_sources(isa_src: &str, sys_src: &str) -> Result<Self, SpecError> {
        let isa_file =
            parse_hol_v2(isa_src, true).map_err(|e| SpecError::Parse(format!("isa.hol: {e}")))?;
        let sys_file = parse_hol_v2(sys_src, true)
            .map_err(|e| SpecError::Parse(format!("syscalls.hol: {e}")))?;

        let isa_defs = index_defs(&isa_file.forms);
        let sys_defs = index_defs(&sys_file.forms);

        let mut isa_rows = Vec::with_capacity(EXPECTED_ISA_ROW_COUNT);
        for op_idx in 0..EXPECTED_ISA_ROW_COUNT {
            let ext_id = C_ARM64_ISA_ROW_BASE + op_idx as u32;
            let rhs = isa_defs.get(&ext_id).ok_or_else(|| {
                SpecError::InvariantViolation(format!("missing IsaRow def 0x{ext_id:08x}"))
            })?;
            let row = decode_isa_row(ext_id, op_idx, rhs)?;
            if usize::from(row.op_id) != op_idx {
                return Err(SpecError::InvariantViolation(format!(
                    "IsaRow 0x{ext_id:08x} op_id {} != expected {op_idx}",
                    row.op_id
                )));
            }
            if (row.match_word & row.mask_word) != row.match_word {
                return Err(SpecError::InvariantViolation(format!(
                    "IsaRow {} (0x{ext_id:08x}): (match & mask) != match",
                    row.mnemonic
                )));
            }
            if (row.role_flags & 0x3F) != 0 && row.is_constant_time {
                return Err(SpecError::InvariantViolation(format!(
                    "IsaRow {} violates Rule 3.2: role_flags=0x{:02x} but CT=true",
                    row.mnemonic, row.role_flags
                )));
            }
            isa_rows.push(row);
        }

        // Verify all 58 `(match, mask)` patterns are pairwise disjoint.
        for i in 0..isa_rows.len() {
            for j in (i + 1)..isa_rows.len() {
                let common = isa_rows[i].mask_word & isa_rows[j].mask_word;
                if (isa_rows[i].match_word & common) == (isa_rows[j].match_word & common) {
                    return Err(SpecError::InvariantViolation(format!(
                        "overlapping IsaRow encodings: {} and {}",
                        isa_rows[i].mnemonic, isa_rows[j].mnemonic
                    )));
                }
            }
        }

        // Verify key ABI constants from `isa.hol` (`0x3036_2005`, `0x3036_2020..0x3036_2022`).
        let reserved_reg = decode_bv8_term(
            isa_defs
                .get(&0x3036_2005)
                .ok_or_else(|| SpecError::InvariantViolation("missing 0x30362005".into()))?,
            C_ARM64_BV8_NIBS,
        )?;
        if reserved_reg != RESERVED_REG_X18 {
            return Err(SpecError::InvariantViolation(format!(
                "expected reserved_reg == 18, got {reserved_reg}"
            )));
        }
        let em_aarch64 = decode_nat_u16_term(
            isa_defs
                .get(&0x3036_2020)
                .ok_or_else(|| SpecError::InvariantViolation("missing 0x30362020".into()))?,
            C_ARM64_NAT_U16,
        )?;
        let base_vaddr = decode_bv32_term(
            isa_defs
                .get(&0x3036_2021)
                .ok_or_else(|| SpecError::InvariantViolation("missing 0x30362021".into()))?,
            C_ARM64_BV32_NIBS,
        )?;
        let page_align = decode_bv32_term(
            isa_defs
                .get(&0x3036_2022)
                .ok_or_else(|| SpecError::InvariantViolation("missing 0x30362022".into()))?,
            C_ARM64_BV32_NIBS,
        )?;
        if em_aarch64 != 0x00B7 || base_vaddr != 0x0040_0000 || page_align != 0x0001_0000 {
            return Err(SpecError::InvariantViolation(format!(
                "unexpected ELF64 constants: e_machine=0x{em_aarch64:x} base=0x{base_vaddr:x} p_align=0x{page_align:x}"
            )));
        }

        let mut syscall_rows = Vec::with_capacity(EXPECTED_SYSCALL_ROW_COUNT);
        for row_idx in 0..EXPECTED_SYSCALL_ROW_COUNT {
            let ext_id = C_ARM64_SYS_ROW_BASE + row_idx as u32;
            let rhs = sys_defs.get(&ext_id).ok_or_else(|| {
                SpecError::InvariantViolation(format!("missing SyscallRow def 0x{ext_id:08x}"))
            })?;
            let row = decode_syscall_row(ext_id, rhs)?;
            if usize::from(row.row_id) != row_idx {
                return Err(SpecError::InvariantViolation(format!(
                    "SyscallRow 0x{ext_id:08x} row_id {} != expected {row_idx}",
                    row.row_id
                )));
            }
            syscall_rows.push(row);
        }

        Ok(Self {
            isa_pin: isa_file.pin,
            syscalls_pin: sys_file.pin,
            isa_rows,
            syscall_rows,
            reserved_reg,
            em_aarch64,
            base_vaddr,
            page_align,
        })
    }

    /// Decodes a 32-bit LE ARM64 instruction word strictly against the 58-row table.
    pub fn decode_word(&self, word: u32) -> Option<&IsaSpecRow> {
        self.isa_rows.iter().find(|row| row.matches(word))
    }

    /// Looks up a Linux ARM64 syscall number by canonical name (e.g. `"openat"`, `"fsync"`).
    pub fn syscall_nr(&self, name: &str) -> Option<u16> {
        self.syscall_rows
            .iter()
            .find(|r| r.name == name)
            .map(|r| r.nr)
    }

    /// Returns `true` iff `nr` is in the 20-entry `linux_arm64/syscalls.hol` table.
    pub fn is_allowed_syscall(&self, nr: u16) -> bool {
        self.syscall_rows.iter().any(|r| r.nr == nr)
    }
}

/// Checks whether a decoded 32-bit ARM64 instruction word (with `op_id` in `0..58`)
/// reads or writes the globally reserved GP register `x18` (Lock 3 §3.4).
pub fn word_touches_x18(op_id: u16, word: u32) -> bool {
    let rd = (word & 0x1F) as u8;
    let rn = ((word >> 5) & 0x1F) as u8;
    let rm = ((word >> 16) & 0x1F) as u8;
    let ra = ((word >> 10) & 0x1F) as u8;

    match op_id {
        // Rd only (GP): MOVZ, MOVK, ADR, ADRP, CBZ_64
        0 | 1 | 3 | 4 | 31 => rd == RESERVED_REG_X18,
        // Rd, Rn (GP): ADD_IMM, SUB_IMM, SUBS_IMM, UBFM, SBFM, LDRB..STR_X
        8 | 10 | 12 | 23 | 24 | 34..=41 => rd == RESERVED_REG_X18 || rn == RESERVED_REG_X18,
        // Rd, Rn, Rm (GP): ORR_REG, CSEL, CSINC, ADD_REG, SUB_REG, SUBS_REG, MUL, UMULH,
        // AND_REG, ANDS_REG, EOR_REG, LSLV, LSRV, ASRV, RORV, UDIV, SDIV
        2 | 5 | 6 | 7 | 9 | 11 | 13 | 14 | 16..=22 | 25 | 26 => {
            rd == RESERVED_REG_X18 || rn == RESERVED_REG_X18 || rm == RESERVED_REG_X18
        }
        // Rd, Rn, Rm, Ra (GP): MSUB_64
        15 => {
            rd == RESERVED_REG_X18
                || rn == RESERVED_REG_X18
                || rm == RESERVED_REG_X18
                || ra == RESERVED_REG_X18
        }
        // Rt, Rt2, Rn (GP): STP_X_PRE, LDP_X_POST
        42 | 43 => rd == RESERVED_REG_X18 || ra == RESERVED_REG_X18 || rn == RESERVED_REG_X18,
        // Rn only (GP): BLR, BR, LDR_Q_UIMM, STR_Q_UIMM, DUP_4S_GP
        32 | 33 | 44 | 45 | 52 => rn == RESERVED_REG_X18,
        // Rd only (GP dst from NEON): UMOV_W_LANE
        53 => rd == RESERVED_REG_X18,
        // No GP register operands: B, BL, RET (X30 fixed), B_COND, NEON reg-reg, DSB_ISH, CSDB, BRK, SVC_0
        27 | 28 | 29 | 30 | 46..=51 | 54..=57 => false,
        _ => true,
    }
}

fn index_defs(forms: &[HolV2Form]) -> HashMap<u32, &V2Term> {
    let mut map = HashMap::with_capacity(forms.len());
    for form in forms {
        if let HolV2Form::Def { ext_id, rhs, .. } = form {
            map.insert(*ext_id, rhs);
        }
    }
    map
}

fn unroll_app(mut tm: &V2Term) -> (&V2Term, Vec<&V2Term>) {
    let mut args = Vec::new();
    while let V2Term::App(f, x) = tm {
        args.push(x.as_ref());
        tm = f.as_ref();
    }
    args.reverse();
    (tm, args)
}

fn const_id_of(tm: &V2Term) -> Result<u32, SpecError> {
    match tm {
        V2Term::Const(ext_id, _) => Ok(*ext_id),
        other => Err(SpecError::MalformedTerm(format!(
            "expected Const, got {other:?}"
        ))),
    }
}

fn decode_nibble(tm: &V2Term) -> Result<u8, SpecError> {
    let id = const_id_of(tm)?;
    if (C_NIB_BASE..C_NIB_BASE + 16).contains(&id) {
        Ok((id - C_NIB_BASE) as u8)
    } else {
        Err(SpecError::MalformedTerm(format!(
            "expected nibble const 0x30110020..2f, got 0x{id:08x}"
        )))
    }
}

fn decode_b8(tm: &V2Term) -> Result<u8, SpecError> {
    let (head, args) = unroll_app(tm);
    if const_id_of(head)? != C_B8 || args.len() != 2 {
        return Err(SpecError::MalformedTerm(format!(
            "expected C_B8(lo, hi), got head={head:?} args={}",
            args.len()
        )));
    }
    let lo = decode_nibble(args[0])?;
    let hi = decode_nibble(args[1])?;
    Ok((hi << 4) | lo)
}

fn decode_nat_u16_term(tm: &V2Term, expected_ctor: u32) -> Result<u16, SpecError> {
    let (head, args) = unroll_app(tm);
    if const_id_of(head)? != expected_ctor || args.len() != 2 {
        return Err(SpecError::MalformedTerm(format!(
            "expected nat_u16 0x{expected_ctor:08x}, got {head:?}"
        )));
    }
    let lo = decode_b8(args[0])?;
    let hi = decode_b8(args[1])?;
    Ok(u16::from_le_bytes([lo, hi]))
}

fn decode_bv8_term(tm: &V2Term, expected_ctor: u32) -> Result<u8, SpecError> {
    let (head, args) = unroll_app(tm);
    if const_id_of(head)? != expected_ctor || args.len() != 2 {
        return Err(SpecError::MalformedTerm(format!(
            "expected bv8 0x{expected_ctor:08x}, got {head:?}"
        )));
    }
    let lo = decode_nibble(args[0])?;
    let hi = decode_nibble(args[1])?;
    Ok((hi << 4) | lo)
}

fn decode_bv32_term(tm: &V2Term, expected_ctor: u32) -> Result<u32, SpecError> {
    let (head, args) = unroll_app(tm);
    if const_id_of(head)? != expected_ctor || args.len() != 8 {
        return Err(SpecError::MalformedTerm(format!(
            "expected bv32 0x{expected_ctor:08x} with 8 nibbles, got {}",
            args.len()
        )));
    }
    let mut val = 0u32;
    for (idx, arg) in args.iter().enumerate() {
        let nib = u32::from(decode_nibble(arg)?);
        val |= nib << (idx * 4);
    }
    Ok(val)
}

fn decode_bool_const(tm: &V2Term) -> Result<bool, SpecError> {
    match const_id_of(tm)? {
        C_BOOL_TRUE => Ok(true),
        C_BOOL_FALSE => Ok(false),
        other => Err(SpecError::MalformedTerm(format!(
            "expected literal bool const, got 0x{other:08x}"
        ))),
    }
}

fn decode_bytes_list(mut tm: &V2Term) -> Result<Vec<u8>, SpecError> {
    let mut out = Vec::new();
    loop {
        let (head, args) = unroll_app(tm);
        match const_id_of(head)? {
            C_BNIL if args.is_empty() => return Ok(out),
            C_BCONS if args.len() == 2 => {
                out.push(decode_b8(args[0])?);
                tm = args[1];
            }
            other => {
                return Err(SpecError::MalformedTerm(format!(
                    "expected C_BNIL/C_BCONS, got 0x{other:08x} (args={})",
                    args.len()
                )));
            }
        }
    }
}

fn decode_isa_row(ext_id: u32, op_idx: usize, rhs: &V2Term) -> Result<IsaSpecRow, SpecError> {
    let (head, args) = unroll_app(rhs);
    if const_id_of(head)? != C_ISA_ROW || args.len() != 7 {
        return Err(SpecError::MalformedTerm(format!(
            "IsaRow 0x{ext_id:08x}: expected C_ISA_ROW with 7 args, got {}",
            args.len()
        )));
    }
    let op_id = decode_nat_u16_term(args[0], C_ARM64_NAT_U16)?;
    let match_word = decode_bv32_term(args[1], C_ARM64_BV32_NIBS)?;
    let mask_word = decode_bv32_term(args[2], C_ARM64_BV32_NIBS)?;
    let op_class = decode_bv8_term(args[3], C_ARM64_BV8_NIBS)?;
    let role_flags = decode_bv8_term(args[4], C_ARM64_BV8_NIBS)?;
    let _sem_fn = args[5];
    let is_constant_time = decode_bool_const(args[6])?;
    let mnemonic = ARM64_MNEMONICS
        .get(op_idx)
        .copied()
        .ok_or_else(|| SpecError::InvariantViolation(format!("op_idx {op_idx} out of range")))?;

    Ok(IsaSpecRow {
        op_id,
        ext_id,
        mnemonic,
        match_word,
        mask_word,
        op_class,
        role_flags,
        is_constant_time,
    })
}

fn decode_syscall_row(ext_id: u32, rhs: &V2Term) -> Result<SyscallSpecRow, SpecError> {
    let (head, args) = unroll_app(rhs);
    if const_id_of(head)? != C_SYSCALL_ROW || args.len() != 6 {
        return Err(SpecError::MalformedTerm(format!(
            "SyscallRow 0x{ext_id:08x}: expected C_SYSCALL_ROW with 6 args, got {}",
            args.len()
        )));
    }
    let row_id = decode_nat_u16_term(args[0], C_ARM64_SYS_NAT_U16)?;
    let nr = decode_nat_u16_term(args[1], C_ARM64_SYS_NAT_U16)?;
    let eff_tag = decode_bv8_term(args[2], C_ARM64_SYS_BV8_NIBS)?;
    let n_args = decode_bv8_term(args[3], C_ARM64_SYS_BV8_NIBS)?;
    let abi_flags = decode_bv8_term(args[4], C_ARM64_SYS_BV8_NIBS)?;
    let name_bytes = decode_bytes_list(args[5])?;
    let name = String::from_utf8(name_bytes)
        .map_err(|e| SpecError::MalformedTerm(format!("syscall name UTF-8: {e}")))?;

    Ok(SyscallSpecRow {
        row_id,
        ext_id,
        nr,
        eff_tag,
        n_args,
        abi_flags,
        name,
    })
}
