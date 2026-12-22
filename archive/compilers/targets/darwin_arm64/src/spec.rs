//! Category-2 `.hol` v2 specification parser for `darwin_arm64`.
//!
//! Loads and verifies `specs/targets/linux_arm64/isa.hol` (`0x3036_xxxx`) and
//! `specs/targets/darwin_arm64/abi.hol` (`0x3037_xxxx`), including canonical
//! `WRELA-V2-HOLFILE\0` `v2:sha512+sha3_512` pins and all Darwin ABI invariants.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use holw_sdk::v2::{parse_hol_v2, Digest128, HolV2Form, V2Term, C_B8, C_BCONS, C_BNIL, C_NIB_BASE, C_W32};

const C_BOOL_TRUE_EXT: u32 = 0x0000_0064;
const C_BOOL_FALSE_EXT: u32 = 0x3000_0002;
const C_ISA_ROW_EXT: u32 = 0x3034_0080;

// linux_arm64/isa.hol local constructors
const C_ARM64_NAT_OF_U16: u32 = 0x3036_0001;
const C_ARM64_BV8_OF_NIBS: u32 = 0x3036_0002;
const C_ARM64_BV32_OF_NIBS: u32 = 0x3036_0003;
const C_ARM64_ISA_ROW_BASE: u32 = 0x3036_0100;
const C_ARM64_X18_RESERVED: u32 = 0x3036_2005;

// darwin_arm64/abi.hol IDs
const C_DARWIN_TARGET_ID: u32 = 0x3037_0000;
const C_DARWIN_FORMAT_ID: u32 = 0x3037_0001;
const C_DARWIN_REUSED_ISA: u32 = 0x3037_0002;
const C_DARWIN_DYLIB_PATH: u32 = 0x3037_0003;
const C_DARWIN_DYLINKER_PATH: u32 = 0x3037_0004;
const C_DARWIN_BYTES_CAT: u32 = 0x3037_0013;
const C_DARWIN_ABI_ROW: u32 = 0x3037_0020;
const C_DARWIN_FLAG_ROW: u32 = 0x3037_0021;
const C_DARWIN_BAN_ROW: u32 = 0x3037_0022;
const C_DARWIN_MACHO_CMD_ROW: u32 = 0x3037_0023;
const C_DARWIN_SEG_ROW: u32 = 0x3037_0024;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Arm64IsaRow {
    pub op_id: u16,
    pub match_word: u32,
    pub mask_word: u32,
    pub op_class: u8,
    pub role_flags: u8,
    pub is_constant_time: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DarwinAbiRow {
    pub effect_tag: u8,
    pub symbol: String,
    pub fixed_args: u8,
    pub has_variadic: bool,
    pub mandatory_arg1: u32,
    pub requires_arg1: bool,
    pub err_kind: u8,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DarwinFlagRow {
    pub flag_id: u8,
    pub value: u32,
    pub distinct_from_linux: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DarwinBanRow {
    pub ban_id: u8,
    pub banned_word: u32,
    pub banned_symbol: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DarwinMachoCmdRow {
    pub lc_cmd: u32,
    pub required: bool,
    pub param: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DarwinSegRow {
    pub seg_name: String,
    pub initprot: u32,
    pub maxprot: u32,
    pub align_bytes: u32,
    pub seg_flags: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DarwinTargetSpec {
    pub isa_pin: Digest128,
    pub abi_pin: Digest128,
    pub target_id: u32,
    pub format_id: u8,
    pub reused_isa_block: u32,
    pub dylib_path: String,
    pub dylinker_path: String,
    pub x18_reserved_reg: u32,
    pub isa_rows: Vec<Arm64IsaRow>,
    pub abi_rows: Vec<DarwinAbiRow>,
    pub flag_rows: Vec<DarwinFlagRow>,
    pub ban_rows: Vec<DarwinBanRow>,
    pub cmd_rows: Vec<DarwinMachoCmdRow>,
    pub seg_rows: Vec<DarwinSegRow>,
}

impl DarwinTargetSpec {
    /// Resolves the workspace root from `CARGO_MANIFEST_DIR` and parses both
    /// `specs/targets/linux_arm64/isa.hol` and `specs/targets/darwin_arm64/abi.hol`.
    pub fn load_default() -> Result<Self, String> {
        let root = workspace_root();
        Self::load_from_root(&root)
    }

    /// Loads and validates `linux_arm64/isa.hol` + `darwin_arm64/abi.hol` from `repo_root`.
    pub fn load_from_root(repo_root: &Path) -> Result<Self, String> {
        let isa_path = repo_root.join("specs/targets/linux_arm64/isa.hol");
        let abi_path = repo_root.join("specs/targets/darwin_arm64/abi.hol");
        let isa_src = std::fs::read_to_string(&isa_path)
            .map_err(|e| format!("read {}: {e}", isa_path.display()))?;
        let abi_src = std::fs::read_to_string(&abi_path)
            .map_err(|e| format!("read {}: {e}", abi_path.display()))?;
        Self::parse_sources(&isa_src, &abi_src)
    }

    /// Parses and cross-checks raw `.hol` v2 sources (verifying both pins).
    pub fn parse_sources(isa_src: &str, abi_src: &str) -> Result<Self, String> {
        let isa_file = parse_hol_v2(isa_src, true)
            .map_err(|e| format!("parse linux_arm64/isa.hol: {e}"))?;
        let abi_file = parse_hol_v2(abi_src, true)
            .map_err(|e| format!("parse darwin_arm64/abi.hol: {e}"))?;

        let isa_defs = collect_defs(&isa_file.forms);
        let abi_defs = collect_defs(&abi_file.forms);

        let mut isa_rows = Vec::with_capacity(58);
        for i in 0..58u32 {
            let id = C_ARM64_ISA_ROW_BASE + i;
            let tm = isa_defs
                .get(&id)
                .ok_or_else(|| format!("missing linux_arm64/isa.hol row 0x{id:08x}"))?;
            let row = decode_arm64_isa_row(tm)?;
            if u32::from(row.op_id) != i {
                return Err(format!(
                    "isa row 0x{id:08x} op_id mismatch: expected {i}, got {}",
                    row.op_id
                ));
            }
            isa_rows.push(row);
        }

        let x18_reserved_reg = isa_defs
            .get(&C_ARM64_X18_RESERVED)
            .ok_or_else(|| "missing C_ARM64_X18_RESERVED (0x3036_2005)".to_string())
            .and_then(|t| decode_u16_or_w32(t))?;
        if x18_reserved_reg != 18 {
            return Err(format!("expected x18_reserved_reg=18, got {x18_reserved_reg}"));
        }

        let target_id = abi_defs
            .get(&C_DARWIN_TARGET_ID)
            .ok_or_else(|| "missing DARWIN_TARGET_ID".to_string())
            .and_then(|t| decode_w32(t))?;
        let format_id = abi_defs
            .get(&C_DARWIN_FORMAT_ID)
            .ok_or_else(|| "missing DARWIN_FORMAT_ID".to_string())
            .and_then(|t| decode_b8(t))?;
        let reused_isa_block = abi_defs
            .get(&C_DARWIN_REUSED_ISA)
            .ok_or_else(|| "missing DARWIN_REUSED_ISA_BLOCK".to_string())
            .and_then(|t| decode_w32(t))?;
        let dylib_path = abi_defs
            .get(&C_DARWIN_DYLIB_PATH)
            .ok_or_else(|| "missing DARWIN_DYLIB_PATH".to_string())
            .and_then(|t| decode_ascii_bytes(t, C_DARWIN_BYTES_CAT))?;
        let dylinker_path = abi_defs
            .get(&C_DARWIN_DYLINKER_PATH)
            .ok_or_else(|| "missing DARWIN_DYLINKER_PATH".to_string())
            .and_then(|t| decode_ascii_bytes(t, C_DARWIN_BYTES_CAT))?;

        let mut abi_rows = Vec::new();
        for id in 0x3037_0100u32..=0x3037_0111u32 {
            let tm = abi_defs
                .get(&id)
                .ok_or_else(|| format!("missing darwin abi row 0x{id:08x}"))?;
            abi_rows.push(decode_darwin_abi_row(tm)?);
        }

        let mut flag_rows = Vec::new();
        for id in 0x3037_0200u32..=0x3037_0211u32 {
            let tm = abi_defs
                .get(&id)
                .ok_or_else(|| format!("missing darwin flag row 0x{id:08x}"))?;
            flag_rows.push(decode_darwin_flag_row(tm)?);
        }

        let mut cmd_rows = Vec::new();
        for id in 0x3037_1000u32..=0x3037_1009u32 {
            let tm = abi_defs
                .get(&id)
                .ok_or_else(|| format!("missing darwin Mach-O cmd row 0x{id:08x}"))?;
            cmd_rows.push(decode_darwin_cmd_row(tm)?);
        }

        let mut seg_rows = Vec::new();
        for id in 0x3037_1100u32..=0x3037_1104u32 {
            let tm = abi_defs
                .get(&id)
                .ok_or_else(|| format!("missing darwin seg row 0x{id:08x}"))?;
            seg_rows.push(decode_darwin_seg_row(tm)?);
        }

        let mut ban_rows = Vec::new();
        for id in 0x3037_1200u32..=0x3037_1202u32 {
            let tm = abi_defs
                .get(&id)
                .ok_or_else(|| format!("missing darwin ban row 0x{id:08x}"))?;
            ban_rows.push(decode_darwin_ban_row(tm)?);
        }

        let spec = Self {
            isa_pin: isa_file.pin,
            abi_pin: abi_file.pin,
            target_id,
            format_id,
            reused_isa_block,
            dylib_path,
            dylinker_path,
            x18_reserved_reg,
            isa_rows,
            abi_rows,
            flag_rows,
            ban_rows,
            cmd_rows,
            seg_rows,
        };
        spec.verify_invariants()?;
        Ok(spec)
    }

    /// Checks mandatory Lock 3 §4.1 Darwin spec invariants against parsed tables.
    pub fn verify_invariants(&self) -> Result<(), String> {
        if self.target_id != 4 {
            return Err(format!("expected target_id=4, got {}", self.target_id));
        }
        if self.format_id != 2 {
            return Err(format!("expected format_id=2, got {}", self.format_id));
        }
        if self.reused_isa_block != 0x3036_0000 {
            return Err(format!(
                "expected reused_isa_block=0x30360000, got 0x{:08x}",
                self.reused_isa_block
            ));
        }
        if self.dylib_path != "/usr/lib/libSystem.B.dylib" {
            return Err(format!("unexpected dylib_path: {}", self.dylib_path));
        }
        if self.dylinker_path != "/usr/lib/dyld" {
            return Err(format!("unexpected dylinker_path: {}", self.dylinker_path));
        }
        if self.isa_rows.len() != 58 {
            return Err(format!("expected 58 ARM64 ISA rows, got {}", self.isa_rows.len()));
        }
        // Verify FsFsyncFile (0x07) and FsFsyncDir (0x08) both bind _fcntl with mandatory_arg1 = 51
        for tag in [0x07u8, 0x08u8] {
            let row = self
                .abi_rows
                .iter()
                .find(|r| r.effect_tag == tag)
                .ok_or_else(|| format!("missing abi row for effect tag 0x{tag:02x}"))?;
            if row.symbol != "_fcntl" || !row.has_variadic || !row.requires_arg1 || row.mandatory_arg1 != 51 {
                return Err(format!(
                    "effect tag 0x{tag:02x} must bind variadic _fcntl(fd, 51, 0), got {row:?}"
                ));
            }
        }
        // Verify _open is variadic on stack
        let open_row = self
            .abi_rows
            .iter()
            .find(|r| r.effect_tag == 0x01)
            .ok_or_else(|| "missing FsOpen row".to_string())?;
        if open_row.symbol != "_open" || !open_row.has_variadic {
            return Err(format!("FsOpen must bind variadic _open, got {open_row:?}"));
        }
        // Verify bans include SVC #0 (0xD4000001), X18 (18), and _fsync
        if !self.ban_rows.iter().any(|b| b.banned_word == 0xD400_0001) {
            return Err("darwin abi.hol missing SVC #0 ban (0xD4000001)".to_string());
        }
        if !self.ban_rows.iter().any(|b| b.banned_word == 18) {
            return Err("darwin abi.hol missing X18 ban (18)".to_string());
        }
        if !self.ban_rows.iter().any(|b| b.banned_symbol == "_fsync") {
            return Err("darwin abi.hol missing _fsync ban".to_string());
        }
        // Verify critical Darwin OS flags (distinct from Linux)
        let has_flag = |val: u32| self.flag_rows.iter().any(|f| f.value == val);
        for (name, val) in [
            ("O_WRONLY", 0x0001u32),
            ("O_CREAT", 0x0200u32),
            ("O_TRUNC", 0x0400u32),
            ("O_DIRECTORY", 0x0010_0000u32),
            ("F_FULLFSYNC", 51u32),
            ("MAP_ANON", 0x1000u32),
        ] {
            if !has_flag(val) {
                return Err(format!("darwin abi.hol missing flag {name}=0x{val:x}"));
            }
        }
        Ok(())
    }

    /// Returns whether `sym` is in the allowed `libSystem.B.dylib` symbol table
    /// (and not explicitly banned like `_fsync`).
    pub fn is_allowed_symbol(&self, sym: &str) -> bool {
        if self.ban_rows.iter().any(|b| !b.banned_symbol.is_empty() && b.banned_symbol == sym) {
            return false;
        }
        self.abi_rows.iter().any(|r| r.symbol == sym)
    }

    /// Matches a 32-bit ARM64 instruction word against the 58-row `linux_arm64/isa.hol` table.
    pub fn match_isa_word(&self, word: u32) -> Option<&Arm64IsaRow> {
        self.isa_rows
            .iter()
            .find(|row| (word & row.mask_word) == row.match_word)
    }
}

pub fn workspace_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../../..")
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
    if (head == C_B8 || head == C_ARM64_BV8_OF_NIBS) && args.len() == 2 {
        let lo = decode_nib(args[0])?;
        let hi = decode_nib(args[1])?;
        Ok(lo | (hi << 4))
    } else {
        Err(format!("expected C_B8/BV8_OF_NIBS, got head 0x{head:08x} ({} args)", args.len()))
    }
}

fn decode_w32(tm: &V2Term) -> Result<u32, String> {
    let (head, args) = unroll_app(tm);
    if (head == C_W32 || head == C_ARM64_BV32_OF_NIBS) && args.len() == 8 {
        let mut acc = 0u32;
        for (i, a) in args.iter().enumerate() {
            let n = u32::from(decode_nib(a)?);
            acc |= n << (4 * i);
        }
        Ok(acc)
    } else {
        Err(format!("expected C_W32/BV32_OF_NIBS, got head 0x{head:08x} ({} args)", args.len()))
    }
}

fn decode_u16_or_w32(tm: &V2Term) -> Result<u32, String> {
    let (head, args) = unroll_app(tm);
    if head == C_ARM64_NAT_OF_U16 && args.len() == 2 {
        let lo = u32::from(decode_b8(args[0])?);
        let hi = u32::from(decode_b8(args[1])?);
        Ok(lo | (hi << 8))
    } else if head == C_W32 || head == C_ARM64_BV32_OF_NIBS {
        decode_w32(tm)
    } else if head == C_B8 || head == C_ARM64_BV8_OF_NIBS {
        Ok(u32::from(decode_b8(tm)?))
    } else {
        Err(format!("expected u16/w32 literal, got head 0x{head:08x}"))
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

fn decode_arm64_isa_row(tm: &V2Term) -> Result<Arm64IsaRow, String> {
    let (head, args) = unroll_app(tm);
    if head != C_ISA_ROW_EXT || args.len() != 7 {
        return Err(format!("expected IsaRow (7 args), got head 0x{head:08x} ({})", args.len()));
    }
    let op_id = decode_u16_or_w32(args[0])? as u16;
    let match_word = decode_w32(args[1])?;
    let mask_word = decode_w32(args[2])?;
    let op_class = decode_b8(args[3])?;
    let role_flags = decode_b8(args[4])?;
    let is_constant_time = decode_bool(args[6])?;
    Ok(Arm64IsaRow {
        op_id,
        match_word,
        mask_word,
        op_class,
        role_flags,
        is_constant_time,
    })
}

fn decode_darwin_abi_row(tm: &V2Term) -> Result<DarwinAbiRow, String> {
    let (head, args) = unroll_app(tm);
    if head != C_DARWIN_ABI_ROW || args.len() != 7 {
        return Err(format!("expected DARWIN_ABI_ROW (7 args), got 0x{head:08x} ({})", args.len()));
    }
    Ok(DarwinAbiRow {
        effect_tag: decode_b8(args[0])?,
        symbol: decode_ascii_bytes(args[1], C_DARWIN_BYTES_CAT)?,
        fixed_args: decode_b8(args[2])?,
        has_variadic: decode_bool(args[3])?,
        mandatory_arg1: decode_w32(args[4])?,
        requires_arg1: decode_bool(args[5])?,
        err_kind: decode_b8(args[6])?,
    })
}

fn decode_darwin_flag_row(tm: &V2Term) -> Result<DarwinFlagRow, String> {
    let (head, args) = unroll_app(tm);
    if head != C_DARWIN_FLAG_ROW || args.len() != 3 {
        return Err(format!("expected DARWIN_FLAG_ROW (3 args), got 0x{head:08x}"));
    }
    Ok(DarwinFlagRow {
        flag_id: decode_b8(args[0])?,
        value: decode_w32(args[1])?,
        distinct_from_linux: decode_bool(args[2])?,
    })
}

fn decode_darwin_ban_row(tm: &V2Term) -> Result<DarwinBanRow, String> {
    let (head, args) = unroll_app(tm);
    if head != C_DARWIN_BAN_ROW || args.len() != 3 {
        return Err(format!("expected DARWIN_BAN_ROW (3 args), got 0x{head:08x}"));
    }
    Ok(DarwinBanRow {
        ban_id: decode_b8(args[0])?,
        banned_word: decode_w32(args[1])?,
        banned_symbol: decode_ascii_bytes(args[2], C_DARWIN_BYTES_CAT)?,
    })
}

fn decode_darwin_cmd_row(tm: &V2Term) -> Result<DarwinMachoCmdRow, String> {
    let (head, args) = unroll_app(tm);
    if head != C_DARWIN_MACHO_CMD_ROW || args.len() != 3 {
        return Err(format!("expected DARWIN_MACHO_CMD_ROW (3 args), got 0x{head:08x}"));
    }
    Ok(DarwinMachoCmdRow {
        lc_cmd: decode_w32(args[0])?,
        required: decode_bool(args[1])?,
        param: decode_w32(args[2])?,
    })
}

fn decode_darwin_seg_row(tm: &V2Term) -> Result<DarwinSegRow, String> {
    let (head, args) = unroll_app(tm);
    if head != C_DARWIN_SEG_ROW || args.len() != 5 {
        return Err(format!("expected DARWIN_SEG_ROW (5 args), got 0x{head:08x}"));
    }
    Ok(DarwinSegRow {
        seg_name: decode_ascii_bytes(args[0], C_DARWIN_BYTES_CAT)?,
        initprot: decode_w32(args[1])?,
        maxprot: decode_w32(args[2])?,
        align_bytes: decode_w32(args[3])?,
        seg_flags: decode_w32(args[4])?,
    })
}
