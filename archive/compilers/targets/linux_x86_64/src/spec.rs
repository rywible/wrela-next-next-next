//! Parser & validator for Category-2 `specs/targets/linux_x86_64/{isa.hol,syscalls.hol}`
//! via `holw_sdk::v2::parse_hol_v2`.

use std::collections::BTreeMap;
use std::path::Path;

use holw_sdk::v2::{parse_hol_v2, Digest128, HolV2File, HolV2Form, V2Term, C_B8, C_NIB_BASE, C_W32};

use crate::{TargetError, FORMAT_ID_ELF64, TARGET_ID_LINUX_X86_64};

/// Exact number of baseline `x86_64-v1` + SSE2 instructions in `isa.hol`.
pub const X86_64_ISA_COUNT: usize = 58;
/// Exact number of Linux `x86_64` syscalls in `syscalls.hol`.
pub const X86_64_SYSCALL_COUNT: usize = 20;

const C_BOOL_TRUE: u32 = 0x0000_0064;
const C_BOOL_FALSE: u32 = 0x3000_0002;
const C_TBL_LEAF: u32 = 0x3034_0010;
const C_TBL_NODE: u32 = 0x3034_0011;
const C_SYSCALL_ROW: u32 = 0x3034_0021;
const C_ISA_ROW: u32 = 0x3034_0080;

const C_ISA_BV8_OF_B8: u32 = 0x3035_000D;
const C_ISA_BV32_OF_W32: u32 = 0x3035_000E;
const C_ISA_NAT_OF_U16: u32 = 0x3035_000F;
const C_ISA_ROW_BASE: u32 = 0x3035_0100;
const C_ISA_TABLE_ROOT: u32 = 0x3035_0FFF;

const C_SYS_BV8_OF_B8: u32 = 0x3035_100D;
const C_SYS_NAT_OF_U16: u32 = 0x3035_100F;
const C_SYS_ROW_BASE: u32 = 0x3035_1100;
const C_SYS_TABLE_ROOT: u32 = 0x3035_1FFF;

/// `role_flags` bit masks (Lock 3 §2.4, §3.2).
pub const RF_IS_MEM: u8 = 1 << 0;
pub const RF_IS_COND_BRANCH: u8 = 1 << 1;
pub const RF_IS_INDIRECT_CF: u8 = 1 << 2;
pub const RF_IS_VARLAT: u8 = 1 << 3;
pub const RF_IS_SYSCALL: u8 = 1 << 4;
pub const RF_IS_TRAP: u8 = 1 << 5;
pub const RF_READS_FLAGS: u8 = 1 << 6;
pub const RF_WRITES_FLAGS: u8 = 1 << 7;
pub const RF_LEAK_MASK: u8 = 0x3F;

/// Parsed `IsaRow` entry from `specs/targets/linux_x86_64/isa.hol`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IsaRowSpec {
    pub def_ext: u32,
    pub op_id: u16,
    pub enc_prefix: u32,
    pub enc_form_or_mask: u32,
    pub op_class: u8,
    pub role_flags: u8,
    pub sem_fn_head: u32,
    pub sem_fn_inner: Option<u32>,
    pub is_constant_time: bool,
}

/// Parsed `SyscallRow` entry from `specs/targets/linux_x86_64/syscalls.hol`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SyscallRowSpec {
    pub def_ext: u32,
    pub row_id: u16,
    pub syscall_nr: u16,
    pub eff_tag: u8,
    pub arg_count: u8,
    pub ret_kind: u8,
    pub guard_flags: u8,
    pub posix_bind: u16,
}

/// Complete parsed & verified `linux_x86_64` Category-2 specification.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct X86_64Specs {
    pub isa_pin: Digest128,
    pub syscalls_pin: Digest128,
    pub isa_rows: Vec<IsaRowSpec>,
    pub syscall_rows: Vec<SyscallRowSpec>,
    pub target_id: u16,
    pub format_id: u8,
    pub e_machine: u16,
    pub elf_type: u16,
    pub base_vaddr: u32,
    pub page_align: u32,
}

impl X86_64Specs {
    /// Returns the `IsaRowSpec` for `op_id` (`0..58`), or `None` if out of range.
    pub fn isa_row(&self, op_id: u16) -> Option<&IsaRowSpec> {
        self.isa_rows.get(usize::from(op_id))
    }

    /// Looks up a verified Linux `x86_64` syscall row by `__NR_*` number.
    pub fn syscall_by_nr(&self, nr: u16) -> Option<&SyscallRowSpec> {
        self.syscall_rows.iter().find(|r| r.syscall_nr == nr)
    }

    /// Returns whether `syscall_nr` is in the verified 20-syscall `syscalls.hol` table.
    pub fn is_allowed_syscall(&self, nr: u16) -> bool {
        self.syscall_by_nr(nr).is_some()
    }
}

fn unroll_app(mut tm: &V2Term) -> (&V2Term, Vec<&V2Term>) {
    let mut rev_args = Vec::new();
    while let V2Term::App(f, x) = tm {
        rev_args.push(x.as_ref());
        tm = f.as_ref();
    }
    rev_args.reverse();
    (tm, rev_args)
}

fn const_id(tm: &V2Term) -> Result<u32, TargetError> {
    match tm {
        V2Term::Const(id, _) => Ok(*id),
        _ => Err(TargetError::Spec("expected constant term".to_string())),
    }
}

fn decode_nibble(tm: &V2Term) -> Result<u8, TargetError> {
    let id = const_id(tm)?;
    if (C_NIB_BASE..C_NIB_BASE + 16).contains(&id) {
        Ok((id - C_NIB_BASE) as u8)
    } else {
        Err(TargetError::Spec(format!(
            "expected nibble constant 0x30110020..2f, got 0x{id:08x}"
        )))
    }
}

fn decode_b8(tm: &V2Term) -> Result<u8, TargetError> {
    let (head, args) = unroll_app(tm);
    let hid = const_id(head)?;
    if hid != C_B8 || args.len() != 2 {
        return Err(TargetError::Spec(format!(
            "expected C_B8(lo, hi), got head=0x{hid:08x} args={}",
            args.len()
        )));
    }
    let lo = decode_nibble(args[0])?;
    let hi = decode_nibble(args[1])?;
    Ok((hi << 4) | lo)
}

fn decode_bv8(tm: &V2Term, expected_helper: u32) -> Result<u8, TargetError> {
    let (head, args) = unroll_app(tm);
    let hid = const_id(head)?;
    if hid != expected_helper || args.len() != 1 {
        return Err(TargetError::Spec(format!(
            "expected BV8_OF_B8 (0x{expected_helper:08x}), got 0x{hid:08x}"
        )));
    }
    decode_b8(args[0])
}

fn decode_u16(tm: &V2Term, expected_helper: u32) -> Result<u16, TargetError> {
    let (head, args) = unroll_app(tm);
    let hid = const_id(head)?;
    if hid != expected_helper || args.len() != 2 {
        return Err(TargetError::Spec(format!(
            "expected NAT_OF_U16 (0x{expected_helper:08x}), got 0x{hid:08x}"
        )));
    }
    let lo = u16::from(decode_b8(args[0])?);
    let hi = u16::from(decode_b8(args[1])?);
    Ok(lo | (hi << 8))
}

fn decode_bv32(tm: &V2Term, expected_helper: u32) -> Result<u32, TargetError> {
    let (head, args) = unroll_app(tm);
    let hid = const_id(head)?;
    if hid != expected_helper || args.len() != 1 {
        return Err(TargetError::Spec(format!(
            "expected BV32_OF_W32 (0x{expected_helper:08x}), got 0x{hid:08x}"
        )));
    }
    let (w_head, nibs) = unroll_app(args[0]);
    if const_id(w_head)? != C_W32 || nibs.len() != 8 {
        return Err(TargetError::Spec("expected C_W32 with 8 nibbles".to_string()));
    }
    let mut val = 0u32;
    for (i, n) in nibs.iter().enumerate() {
        let nib = u32::from(decode_nibble(n)?);
        val |= nib << (i * 4);
    }
    Ok(val)
}

fn decode_bool(tm: &V2Term) -> Result<bool, TargetError> {
    match const_id(tm)? {
        C_BOOL_TRUE => Ok(true),
        C_BOOL_FALSE => Ok(false),
        other => Err(TargetError::Spec(format!(
            "expected literal C_BOOL_TRUE/FALSE for is_constant_time, got 0x{other:08x}"
        ))),
    }
}

fn collect_table_leaves(tm: &V2Term, out: &mut Vec<u32>) -> Result<(), TargetError> {
    let (head, args) = unroll_app(tm);
    let hid = const_id(head)?;
    if hid == C_TBL_LEAF && args.len() == 1 {
        out.push(const_id(args[0])?);
        Ok(())
    } else if hid == C_TBL_NODE && args.len() == 2 {
        collect_table_leaves(args[0], out)?;
        collect_table_leaves(args[1], out)?;
        Ok(())
    } else {
        Err(TargetError::Spec(format!(
            "unexpected Table node head=0x{hid:08x} arity={}",
            args.len()
        )))
    }
}

fn index_defs(file: &HolV2File) -> Result<BTreeMap<u32, &V2Term>, TargetError> {
    let mut map = BTreeMap::new();
    for form in &file.forms {
        match form {
            HolV2Form::Def { ext_id, arity, rhs } => {
                if *arity != 0 {
                    return Err(TargetError::Spec(format!(
                        "expected arity 0 def for 0x{ext_id:08x}, got {arity}"
                    )));
                }
                if map.insert(*ext_id, rhs).is_some() {
                    return Err(TargetError::Spec(format!(
                        "duplicate def 0x{ext_id:08x}"
                    )));
                }
            }
            _ => {
                return Err(TargetError::Spec(
                    "linux_x86_64 spec must contain only conservative Def forms".to_string(),
                ));
            }
        }
    }
    Ok(map)
}

/// Parses and validates `isa.hol` and `syscalls.hol` strings with full pin verification.
pub fn parse_specs(isa_src: &str, syscalls_src: &str) -> Result<X86_64Specs, TargetError> {
    let isa_file =
        parse_hol_v2(isa_src, true).map_err(|e| TargetError::Spec(format!("isa.hol: {e}")))?;
    let sys_file = parse_hol_v2(syscalls_src, true)
        .map_err(|e| TargetError::Spec(format!("syscalls.hol: {e}")))?;

    let isa_defs = index_defs(&isa_file)?;
    let sys_defs = index_defs(&sys_file)?;

    // Verify balanced ISA Table root contains all 58 rows in exact order.
    let isa_root = isa_defs
        .get(&C_ISA_TABLE_ROOT)
        .ok_or_else(|| TargetError::Spec("missing LINUX_X86_64_ISA_TABLE 0x30350fff".to_string()))?;
    let mut isa_leaves = Vec::new();
    collect_table_leaves(isa_root, &mut isa_leaves)?;
    if isa_leaves.len() != X86_64_ISA_COUNT {
        return Err(TargetError::Spec(format!(
            "expected {X86_64_ISA_COUNT} ISA rows, found {}",
            isa_leaves.len()
        )));
    }

    let mut isa_rows = Vec::with_capacity(X86_64_ISA_COUNT);
    for (idx, &leaf_ext) in isa_leaves.iter().enumerate() {
        let expected_ext = C_ISA_ROW_BASE + idx as u32;
        if leaf_ext != expected_ext {
            return Err(TargetError::Spec(format!(
                "ISA table leaf[{idx}] = 0x{leaf_ext:08x}, expected 0x{expected_ext:08x}"
            )));
        }
        let rhs = isa_defs
            .get(&leaf_ext)
            .ok_or_else(|| TargetError::Spec(format!("missing ISA row def 0x{leaf_ext:08x}")))?;
        let (head, args) = unroll_app(rhs);
        if const_id(head)? != C_ISA_ROW || args.len() != 7 {
            return Err(TargetError::Spec(format!(
                "row 0x{leaf_ext:08x} is not 7-arg C_ISA_ROW"
            )));
        }
        let op_id = decode_u16(args[0], C_ISA_NAT_OF_U16)?;
        if usize::from(op_id) != idx {
            return Err(TargetError::Spec(format!(
                "row 0x{leaf_ext:08x} op_id={op_id} != {idx}"
            )));
        }
        let enc_prefix = decode_bv32(args[1], C_ISA_BV32_OF_W32)?;
        let enc_form_or_mask = decode_bv32(args[2], C_ISA_BV32_OF_W32)?;
        let op_class = decode_bv8(args[3], C_ISA_BV8_OF_B8)?;
        let role_flags = decode_bv8(args[4], C_ISA_BV8_OF_B8)?;
        let (sem_head_tm, sem_args) = unroll_app(args[5]);
        let sem_fn_head = const_id(sem_head_tm)?;
        let sem_fn_inner = if sem_args.len() == 1 {
            Some(const_id(sem_args[0])?)
        } else {
            None
        };
        let is_constant_time = decode_bool(args[6])?;

        // Lock 3 Rule 3.2: any row with leak role bits MUST set is_constant_time = false.
        if (role_flags & RF_LEAK_MASK) != 0 && is_constant_time {
            return Err(TargetError::Spec(format!(
                "Rule 3.2 violation on op_id={op_id}: role_flags=0x{role_flags:02x} but CT=true"
            )));
        }

        isa_rows.push(IsaRowSpec {
            def_ext: leaf_ext,
            op_id,
            enc_prefix,
            enc_form_or_mask,
            op_class,
            role_flags,
            sem_fn_head,
            sem_fn_inner,
            is_constant_time,
        });
    }

    // Verify target/ELF constants in `isa.hol` (`0x3035_2000..=0x3035_2005`).
    let target_id = decode_u16(
        isa_defs
            .get(&0x3035_2000)
            .ok_or_else(|| TargetError::Spec("missing target_id 0x30352000".to_string()))?,
        C_ISA_NAT_OF_U16,
    )?;
    let format_id = decode_bv8(
        isa_defs
            .get(&0x3035_2001)
            .ok_or_else(|| TargetError::Spec("missing format_id 0x30352001".to_string()))?,
        C_ISA_BV8_OF_B8,
    )?;
    let e_machine = decode_u16(
        isa_defs
            .get(&0x3035_2002)
            .ok_or_else(|| TargetError::Spec("missing e_machine 0x30352002".to_string()))?,
        C_ISA_NAT_OF_U16,
    )?;
    let elf_type = decode_u16(
        isa_defs
            .get(&0x3035_2003)
            .ok_or_else(|| TargetError::Spec("missing elf_type 0x30352003".to_string()))?,
        C_ISA_NAT_OF_U16,
    )?;
    let base_vaddr = decode_bv32(
        isa_defs
            .get(&0x3035_2004)
            .ok_or_else(|| TargetError::Spec("missing base_vaddr 0x30352004".to_string()))?,
        C_ISA_BV32_OF_W32,
    )?;
    let page_align = decode_bv32(
        isa_defs
            .get(&0x3035_2005)
            .ok_or_else(|| TargetError::Spec("missing page_align 0x30352005".to_string()))?,
        C_ISA_BV32_OF_W32,
    )?;

    if target_id != TARGET_ID_LINUX_X86_64
        || format_id != FORMAT_ID_ELF64
        || e_machine != 0x3E
        || elf_type != 2
        || base_vaddr != 0x0040_0000
        || page_align != 0x1000
    {
        return Err(TargetError::Spec(format!(
            "unexpected linux_x86_64 target constants: target=0x{target_id:04x} fmt={format_id} mach=0x{e_machine:02x} type={elf_type} base=0x{base_vaddr:x} align=0x{page_align:x}"
        )));
    }

    // Verify balanced Syscall Table root contains all 20 rows in exact order.
    let sys_root = sys_defs
        .get(&C_SYS_TABLE_ROOT)
        .ok_or_else(|| TargetError::Spec("missing LINUX_X86_64_SYSCALL_TABLE 0x30351fff".to_string()))?;
    let mut sys_leaves = Vec::new();
    collect_table_leaves(sys_root, &mut sys_leaves)?;
    if sys_leaves.len() != X86_64_SYSCALL_COUNT {
        return Err(TargetError::Spec(format!(
            "expected {X86_64_SYSCALL_COUNT} syscall rows, found {}",
            sys_leaves.len()
        )));
    }

    let mut syscall_rows = Vec::with_capacity(X86_64_SYSCALL_COUNT);
    for (idx, &leaf_ext) in sys_leaves.iter().enumerate() {
        let expected_ext = C_SYS_ROW_BASE + idx as u32;
        if leaf_ext != expected_ext {
            return Err(TargetError::Spec(format!(
                "syscall table leaf[{idx}] = 0x{leaf_ext:08x}, expected 0x{expected_ext:08x}"
            )));
        }
        let rhs = sys_defs
            .get(&leaf_ext)
            .ok_or_else(|| TargetError::Spec(format!("missing syscall row def 0x{leaf_ext:08x}")))?;
        let (head, args) = unroll_app(rhs);
        if const_id(head)? != C_SYSCALL_ROW || args.len() != 7 {
            return Err(TargetError::Spec(format!(
                "row 0x{leaf_ext:08x} is not 7-arg C_SYSCALL_ROW"
            )));
        }
        let row_id = decode_u16(args[0], C_SYS_NAT_OF_U16)?;
        if usize::from(row_id) != idx {
            return Err(TargetError::Spec(format!(
                "syscall row 0x{leaf_ext:08x} row_id={row_id} != {idx}"
            )));
        }
        let syscall_nr = decode_u16(args[1], C_SYS_NAT_OF_U16)?;
        let eff_tag = decode_bv8(args[2], C_SYS_BV8_OF_B8)?;
        let arg_count = decode_bv8(args[3], C_SYS_BV8_OF_B8)?;
        let ret_kind = decode_bv8(args[4], C_SYS_BV8_OF_B8)?;
        let guard_flags = decode_bv8(args[5], C_SYS_BV8_OF_B8)?;
        let posix_bind = decode_u16(args[6], C_SYS_NAT_OF_U16)?;
        syscall_rows.push(SyscallRowSpec {
            def_ext: leaf_ext,
            row_id,
            syscall_nr,
            eff_tag,
            arg_count,
            ret_kind,
            guard_flags,
            posix_bind,
        });
    }

    Ok(X86_64Specs {
        isa_pin: isa_file.pin,
        syscalls_pin: sys_file.pin,
        isa_rows,
        syscall_rows,
        target_id,
        format_id,
        e_machine,
        elf_type,
        base_vaddr,
        page_align,
    })
}

/// Loads and validates `specs/targets/linux_x86_64/{isa.hol,syscalls.hol}` from disk.
pub fn load_specs_from_dir(target_spec_dir: &Path) -> Result<X86_64Specs, TargetError> {
    let isa_src = std::fs::read_to_string(target_spec_dir.join("isa.hol"))
        .map_err(|e| TargetError::Io(format!("read isa.hol: {e}")))?;
    let sys_src = std::fs::read_to_string(target_spec_dir.join("syscalls.hol"))
        .map_err(|e| TargetError::Io(format!("read syscalls.hol: {e}")))?;
    parse_specs(&isa_src, &sys_src)
}

/// Loads and validates the pinned repository `specs/targets/linux_x86_64/` specs.
pub fn load_repo_specs() -> Result<X86_64Specs, TargetError> {
    let spec_dir = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../../../specs/targets/linux_x86_64");
    load_specs_from_dir(&spec_dir)
}
