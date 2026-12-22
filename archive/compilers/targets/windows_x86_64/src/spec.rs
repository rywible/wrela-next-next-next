//! Category-2 `.hol` v2 specification parser for `windows_x86_64`.
//!
//! Loads and verifies `specs/targets/linux_x86_64/isa.hol` (`0x3035_xxxx`) and
//! `specs/targets/windows_x86_64/abi.hol` (`0x3038_xxxx`), including canonical
//! `WRELA-V2-HOLFILE\0` `v2:sha512+sha3_512` pins and all Win64 ABI invariants.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use holw_sdk::v2::{parse_hol_v2, Digest128, HolV2Form, V2Term, C_B8, C_BCONS, C_BNIL, C_NIB_BASE, C_W32};

const C_BOOL_TRUE_EXT: u32 = 0x0000_0064;
const C_BOOL_FALSE_EXT: u32 = 0x3000_0002;
const C_ISA_ROW_EXT: u32 = 0x3034_0080;

// linux_x86_64/isa.hol local constructors
const C_X64_BV8_OF_B8: u32 = 0x3035_000D;
const C_X64_BV32_OF_W32: u32 = 0x3035_000E;
const C_X64_NAT_OF_U16: u32 = 0x3035_000F;
const C_X64_ISA_ROW_BASE: u32 = 0x3035_0100;

// windows_x86_64/abi.hol IDs
const C_WIN64_TARGET_ID: u32 = 0x3038_0000;
const C_WIN64_FORMAT_ID: u32 = 0x3038_0001;
const C_WIN64_REUSED_ISA: u32 = 0x3038_0002;
const C_WIN64_DLL_NAME: u32 = 0x3038_0003;
const C_WIN64_BYTES_CAT: u32 = 0x3038_0013;
const C_WIN64_ABI_ROW: u32 = 0x3038_0020;
const C_WIN64_FLAG_ROW: u32 = 0x3038_0021;
const C_WIN64_BAN_ROW: u32 = 0x3038_0022;
const C_WIN64_PE_FIELD_ROW: u32 = 0x3038_0023;
const C_WIN64_SEC_ROW: u32 = 0x3038_0024;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct X8664IsaRow {
    pub op_id: u16,
    pub enc_prefix: u32,
    pub enc_form: u32,
    pub op_class: u8,
    pub role_flags: u8,
    pub is_constant_time: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Win64AbiRow {
    pub effect_tag: u8,
    pub symbol: String,
    pub arg_count: u8,
    pub requires_utf16le: bool,
    pub mandatory_mask: u32,
    pub requires_mask: bool,
    pub err_kind: u8,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Win64FlagRow {
    pub flag_id: u8,
    pub value: u32,
    pub durability_critical: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Win64BanRow {
    pub ban_id: u8,
    pub banned_word: u32,
    pub banned_symbol: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Win64PeFieldRow {
    pub field_id: u8,
    pub value: u32,
    pub required: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Win64SecRow {
    pub section_name: String,
    pub pe_characteristics: u32,
    pub wx_safe: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WindowsTargetSpec {
    pub isa_pin: Digest128,
    pub abi_pin: Digest128,
    pub target_id: u32,
    pub format_id: u8,
    pub reused_isa_block: u32,
    pub dll_name: String,
    pub isa_rows: Vec<X8664IsaRow>,
    pub abi_rows: Vec<Win64AbiRow>,
    pub flag_rows: Vec<Win64FlagRow>,
    pub ban_rows: Vec<Win64BanRow>,
    pub pe_field_rows: Vec<Win64PeFieldRow>,
    pub sec_rows: Vec<Win64SecRow>,
}

impl WindowsTargetSpec {
    /// Resolves the workspace root from `CARGO_MANIFEST_DIR` and parses both
    /// `specs/targets/linux_x86_64/isa.hol` and `specs/targets/windows_x86_64/abi.hol`.
    pub fn load_default() -> Result<Self, String> {
        let root = workspace_root();
        Self::load_from_root(&root)
    }

    /// Loads and validates `linux_x86_64/isa.hol` + `windows_x86_64/abi.hol` from `repo_root`.
    pub fn load_from_root(repo_root: &Path) -> Result<Self, String> {
        let isa_path = repo_root.join("specs/targets/linux_x86_64/isa.hol");
        let abi_path = repo_root.join("specs/targets/windows_x86_64/abi.hol");
        let isa_src = std::fs::read_to_string(&isa_path)
            .map_err(|e| format!("read {}: {e}", isa_path.display()))?;
        let abi_src = std::fs::read_to_string(&abi_path)
            .map_err(|e| format!("read {}: {e}", abi_path.display()))?;
        Self::parse_sources(&isa_src, &abi_src)
    }

    /// Parses and cross-checks raw `.hol` v2 sources (verifying both pins).
    pub fn parse_sources(isa_src: &str, abi_src: &str) -> Result<Self, String> {
        let isa_file = parse_hol_v2(isa_src, true)
            .map_err(|e| format!("parse linux_x86_64/isa.hol: {e}"))?;
        let abi_file = parse_hol_v2(abi_src, true)
            .map_err(|e| format!("parse windows_x86_64/abi.hol: {e}"))?;

        let isa_defs = collect_defs(&isa_file.forms);
        let abi_defs = collect_defs(&abi_file.forms);

        let mut isa_rows = Vec::with_capacity(58);
        for i in 0..58u32 {
            let id = C_X64_ISA_ROW_BASE + i;
            let tm = isa_defs
                .get(&id)
                .ok_or_else(|| format!("missing linux_x86_64/isa.hol row 0x{id:08x}"))?;
            let row = decode_x64_isa_row(tm)?;
            if u32::from(row.op_id) != i {
                return Err(format!(
                    "isa row 0x{id:08x} op_id mismatch: expected {i}, got {}",
                    row.op_id
                ));
            }
            isa_rows.push(row);
        }

        let target_id = abi_defs
            .get(&C_WIN64_TARGET_ID)
            .ok_or_else(|| "missing WIN64_TARGET_ID".to_string())
            .and_then(|t| decode_w32(t))?;
        let format_id = abi_defs
            .get(&C_WIN64_FORMAT_ID)
            .ok_or_else(|| "missing WIN64_FORMAT_ID".to_string())
            .and_then(|t| decode_b8(t))?;
        let reused_isa_block = abi_defs
            .get(&C_WIN64_REUSED_ISA)
            .ok_or_else(|| "missing WIN64_REUSED_ISA_BLOCK".to_string())
            .and_then(|t| decode_w32(t))?;
        let dll_name = abi_defs
            .get(&C_WIN64_DLL_NAME)
            .ok_or_else(|| "missing WIN64_DLL_NAME".to_string())
            .and_then(|t| decode_ascii_bytes(t, C_WIN64_BYTES_CAT))?;

        let mut abi_rows = Vec::new();
        for id in 0x3038_0100u32..=0x3038_0115u32 {
            let tm = abi_defs
                .get(&id)
                .ok_or_else(|| format!("missing win64 abi row 0x{id:08x}"))?;
            abi_rows.push(decode_win64_abi_row(tm)?);
        }

        let mut flag_rows = Vec::new();
        for id in 0x3038_0200u32..=0x3038_0214u32 {
            let tm = abi_defs
                .get(&id)
                .ok_or_else(|| format!("missing win64 flag row 0x{id:08x}"))?;
            flag_rows.push(decode_win64_flag_row(tm)?);
        }

        let mut pe_field_rows = Vec::new();
        for id in 0x3038_1000u32..=0x3038_100Bu32 {
            let tm = abi_defs
                .get(&id)
                .ok_or_else(|| format!("missing win64 pe field row 0x{id:08x}"))?;
            pe_field_rows.push(decode_win64_pe_field_row(tm)?);
        }

        let mut sec_rows = Vec::new();
        for id in 0x3038_1100u32..=0x3038_1102u32 {
            let tm = abi_defs
                .get(&id)
                .ok_or_else(|| format!("missing win64 section row 0x{id:08x}"))?;
            sec_rows.push(decode_win64_sec_row(tm)?);
        }

        let mut ban_rows = Vec::new();
        for id in 0x3038_1200u32..=0x3038_1203u32 {
            let tm = abi_defs
                .get(&id)
                .ok_or_else(|| format!("missing win64 ban row 0x{id:08x}"))?;
            ban_rows.push(decode_win64_ban_row(tm)?);
        }

        let spec = Self {
            isa_pin: isa_file.pin,
            abi_pin: abi_file.pin,
            target_id,
            format_id,
            reused_isa_block,
            dll_name,
            isa_rows,
            abi_rows,
            flag_rows,
            ban_rows,
            pe_field_rows,
            sec_rows,
        };
        spec.verify_invariants()?;
        Ok(spec)
    }

    /// Checks mandatory Lock 3 §4.1 Windows x86_64 spec invariants against parsed tables.
    pub fn verify_invariants(&self) -> Result<(), String> {
        if self.target_id != 5 {
            return Err(format!("expected target_id=5, got {}", self.target_id));
        }
        if self.format_id != 3 {
            return Err(format!("expected format_id=3, got {}", self.format_id));
        }
        if self.reused_isa_block != 0x3035_0000 {
            return Err(format!(
                "expected reused_isa_block=0x30350000, got 0x{:08x}",
                self.reused_isa_block
            ));
        }
        if self.dll_name != "KERNEL32.dll" {
            return Err(format!("unexpected dll_name: {}", self.dll_name));
        }
        if self.isa_rows.len() != 58 {
            return Err(format!("expected 58 x86_64 ISA rows, got {}", self.isa_rows.len()));
        }
        // Verify FlushFileBuffers (0x07) requires GENERIC_WRITE (0x40000000)
        let ffb = self
            .abi_rows
            .iter()
            .find(|r| r.effect_tag == 0x07)
            .ok_or_else(|| "missing FsFsyncFile row".to_string())?;
        if ffb.symbol != "FlushFileBuffers" || !ffb.requires_mask || ffb.mandatory_mask != 0x4000_0000 {
            return Err(format!("FlushFileBuffers row invalid: {ffb:?}"));
        }
        // Verify FsFsyncDir (0x08) and FsRename (0x09) both bind MoveFileExW with 0x09 + UTF-16LE
        for tag in [0x08u8, 0x09u8] {
            let row = self
                .abi_rows
                .iter()
                .find(|r| r.effect_tag == tag)
                .ok_or_else(|| format!("missing abi row for tag 0x{tag:02x}"))?;
            if row.symbol != "MoveFileExW"
                || !row.requires_utf16le
                || !row.requires_mask
                || row.mandatory_mask != 0x09
            {
                return Err(format!("tag 0x{tag:02x} must bind UTF-16LE MoveFileExW(0x09), got {row:?}"));
            }
        }
        // Verify bans include SYSCALL (0x050F LE) and MOVEFILE_WRITE_THROUGH (0x08)
        if !self.ban_rows.iter().any(|b| b.banned_word == 0x050F) {
            return Err("windows abi.hol missing SYSCALL (0x0F 0x05) ban".to_string());
        }
        if !self.ban_rows.iter().any(|b| b.banned_word == 0x08) {
            return Err("windows abi.hol missing MOVEFILE_WRITE_THROUGH (0x08) ban".to_string());
        }
        // Verify critical Win32 flags
        let has_flag = |val: u32| self.flag_rows.iter().any(|f| f.value == val);
        for (name, val) in [
            ("GENERIC_WRITE", 0x4000_0000u32),
            ("MOVEFILE_REPLACE_EXISTING", 0x01u32),
            ("MOVEFILE_WRITE_THROUGH", 0x08u32),
            ("MOVEFILE_ATOMIC_FLAGS", 0x09u32),
        ] {
            if !has_flag(val) {
                return Err(format!("windows abi.hol missing flag {name}=0x{val:x}"));
            }
        }
        Ok(())
    }

    /// Returns whether `sym` is an allowed `KERNEL32.dll` import (rejecting ANSI `*A` path APIs
    /// and unconditional symbol bans where `banned_word == 0`). Conditional flag-requirement
    /// bans (`MoveFileExW` missing `0x08`, `FlushFileBuffers` missing `0x40000000`) are enforced
    /// at the call-site level by the Tier-D validator.
    pub fn is_allowed_import(&self, sym: &str) -> bool {
        if self
            .ban_rows
            .iter()
            .any(|b| b.banned_word == 0 && !b.banned_symbol.is_empty() && b.banned_symbol == sym)
        {
            return false;
        }
        self.abi_rows.iter().any(|r| r.symbol == sym)
    }
}

pub fn workspace_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../../..")
}

fn collect_defs(forms: &[HolV2Form]) -> BTreeMap<u32, &V2Term> {
    let mut map = BTreeMap::new();
    for f in forms {
        if let HolV2Form::Def { ext_id, rhs, .. } = f {
            map.insert(*ext_id, rhs);
        }
    }
    map
}

fn unroll_app(mut tm: &V2Term) -> (u32, Vec<&V2Term>) {
    let mut args = Vec::new();
    while let V2Term::App(f, x) = tm {
        args.push(x.as_ref());
        tm = f.as_ref();
    }
    args.reverse();
    let head = match tm {
        V2Term::Const(ext, _) => *ext,
        _ => 0,
    };
    (head, args)
}

fn decode_nib(tm: &V2Term) -> Result<u8, String> {
    match tm {
        V2Term::Const(ext, _) if *ext >= C_NIB_BASE && *ext < C_NIB_BASE + 16 => {
            Ok((*ext - C_NIB_BASE) as u8)
        }
        other => Err(format!("expected nibble const, got {other:?}")),
    }
}

fn decode_b8(tm: &V2Term) -> Result<u8, String> {
    let (head, args) = unroll_app(tm);
    if head == C_X64_BV8_OF_B8 && args.len() == 1 {
        return decode_b8(args[0]);
    }
    if head == C_B8 && args.len() == 2 {
        let lo = decode_nib(args[0])?;
        let hi = decode_nib(args[1])?;
        Ok(lo | (hi << 4))
    } else {
        Err(format!("expected C_B8/BV8_OF_B8, got head 0x{head:08x} ({} args)", args.len()))
    }
}

fn decode_w32(tm: &V2Term) -> Result<u32, String> {
    let (head, args) = unroll_app(tm);
    if head == C_X64_BV32_OF_W32 && args.len() == 1 {
        return decode_w32(args[0]);
    }
    if head == C_W32 && args.len() == 8 {
        let mut acc = 0u32;
        for (i, a) in args.iter().enumerate() {
            let n = u32::from(decode_nib(a)?);
            acc |= n << (4 * i);
        }
        Ok(acc)
    } else {
        Err(format!("expected C_W32/BV32_OF_W32, got head 0x{head:08x} ({} args)", args.len()))
    }
}

fn decode_u16(tm: &V2Term) -> Result<u16, String> {
    let (head, args) = unroll_app(tm);
    if head == C_X64_NAT_OF_U16 && args.len() == 2 {
        let lo = u16::from(decode_b8(args[0])?);
        let hi = u16::from(decode_b8(args[1])?);
        Ok(lo | (hi << 8))
    } else {
        Err(format!("expected NAT_OF_U16, got head 0x{head:08x}"))
    }
}

fn decode_bool(tm: &V2Term) -> Result<bool, String> {
    match tm {
        V2Term::Const(C_BOOL_TRUE_EXT, _) => Ok(true),
        V2Term::Const(C_BOOL_FALSE_EXT, _) => Ok(false),
        other => Err(format!("expected bool literal, got {other:?}")),
    }
}

fn decode_bytes(tm: &V2Term, cat_ext: u32, out: &mut Vec<u8>) -> Result<(), String> {
    let (head, args) = unroll_app(tm);
    if head == C_BNIL && args.is_empty() {
        return Ok(());
    }
    if head == C_BCONS && args.len() == 2 {
        out.push(decode_b8(args[0])?);
        return decode_bytes(args[1], cat_ext, out);
    }
    if head == cat_ext && args.len() == 2 {
        decode_bytes(args[0], cat_ext, out)?;
        return decode_bytes(args[1], cat_ext, out);
    }
    Err(format!("expected bytes tree, got head 0x{head:08x} ({} args)", args.len()))
}

fn decode_ascii_bytes(tm: &V2Term, cat_ext: u32) -> Result<String, String> {
    let mut raw = Vec::new();
    decode_bytes(tm, cat_ext, &mut raw)?;
    String::from_utf8(raw).map_err(|e| format!("invalid utf8 in .hol bytes: {e}"))
}

fn decode_x64_isa_row(tm: &V2Term) -> Result<X8664IsaRow, String> {
    let (head, args) = unroll_app(tm);
    if head != C_ISA_ROW_EXT || args.len() != 7 {
        return Err(format!("expected IsaRow (7 args), got head 0x{head:08x} ({})", args.len()));
    }
    Ok(X8664IsaRow {
        op_id: decode_u16(args[0])?,
        enc_prefix: decode_w32(args[1])?,
        enc_form: decode_w32(args[2])?,
        op_class: decode_b8(args[3])?,
        role_flags: decode_b8(args[4])?,
        is_constant_time: decode_bool(args[6])?,
    })
}

fn decode_win64_abi_row(tm: &V2Term) -> Result<Win64AbiRow, String> {
    let (head, args) = unroll_app(tm);
    if head != C_WIN64_ABI_ROW || args.len() != 7 {
        return Err(format!("expected WIN64_ABI_ROW (7 args), got 0x{head:08x} ({})", args.len()));
    }
    Ok(Win64AbiRow {
        effect_tag: decode_b8(args[0])?,
        symbol: decode_ascii_bytes(args[1], C_WIN64_BYTES_CAT)?,
        arg_count: decode_b8(args[2])?,
        requires_utf16le: decode_bool(args[3])?,
        mandatory_mask: decode_w32(args[4])?,
        requires_mask: decode_bool(args[5])?,
        err_kind: decode_b8(args[6])?,
    })
}

fn decode_win64_flag_row(tm: &V2Term) -> Result<Win64FlagRow, String> {
    let (head, args) = unroll_app(tm);
    if head != C_WIN64_FLAG_ROW || args.len() != 3 {
        return Err(format!("expected WIN64_FLAG_ROW (3 args), got 0x{head:08x}"));
    }
    Ok(Win64FlagRow {
        flag_id: decode_b8(args[0])?,
        value: decode_w32(args[1])?,
        durability_critical: decode_bool(args[2])?,
    })
}

fn decode_win64_ban_row(tm: &V2Term) -> Result<Win64BanRow, String> {
    let (head, args) = unroll_app(tm);
    if head != C_WIN64_BAN_ROW || args.len() != 3 {
        return Err(format!("expected WIN64_BAN_ROW (3 args), got 0x{head:08x}"));
    }
    Ok(Win64BanRow {
        ban_id: decode_b8(args[0])?,
        banned_word: decode_w32(args[1])?,
        banned_symbol: decode_ascii_bytes(args[2], C_WIN64_BYTES_CAT)?,
    })
}

fn decode_win64_pe_field_row(tm: &V2Term) -> Result<Win64PeFieldRow, String> {
    let (head, args) = unroll_app(tm);
    if head != C_WIN64_PE_FIELD_ROW || args.len() != 3 {
        return Err(format!("expected WIN64_PE_FIELD_ROW (3 args), got 0x{head:08x}"));
    }
    Ok(Win64PeFieldRow {
        field_id: decode_b8(args[0])?,
        value: decode_w32(args[1])?,
        required: decode_bool(args[2])?,
    })
}

fn decode_win64_sec_row(tm: &V2Term) -> Result<Win64SecRow, String> {
    let (head, args) = unroll_app(tm);
    if head != C_WIN64_SEC_ROW || args.len() != 3 {
        return Err(format!("expected WIN64_SEC_ROW (3 args), got 0x{head:08x}"));
    }
    Ok(Win64SecRow {
        section_name: decode_ascii_bytes(args[0], C_WIN64_BYTES_CAT)?,
        pe_characteristics: decode_w32(args[1])?,
        wx_safe: decode_bool(args[2])?,
    })
}
