//! Category-2 WebGPU `.hol` v2 specification loader & verifier
//! (`specs/targets/webgpu/dispatch.hol`, ID block `0x303A_0000..=0x303A_1FFF`).
//!
//! Strictly verifies the canonical `v2:sha512+sha3_512` `(pin <256hex>)` under
//! `WRELA-V2-HOLFILE\0`, checks canonical round-trip formatting, and extracts
//! the authoritative WGSL subset rules, GPU-resident dispatch primitives,
//! PCIe stall cost constants, fail-closed `device.limits` bounds, and Pareto
//! workgroup sizes directly from the audited Category-2 spec file.

use std::collections::BTreeMap;
use std::path::Path;

use holw_sdk::v2::{
    parse_hol_v2, print_hol_v2_file, Digest128, HolV2Form, V2Term, C_B8, C_BCONS, C_BNIL,
    C_NIB_BASE,
};

/// Locked `0x303A_xxxx` IDs from `specs/targets/webgpu/dispatch.hol`.
pub const C_WEBGPU_TARGET_ID: u32 = 0x303A_0000;
pub const C_WEBGPU_FORMAT_ID: u32 = 0x303A_0001;
pub const C_GPU_NAT_OF_U16: u32 = 0x303A_0002;
pub const C_GPU_NAT_OF_U32: u32 = 0x303A_0003;
pub const C_GPU_TBL_LEAF: u32 = 0x303A_0004;
pub const C_GPU_TBL_NODE: u32 = 0x303A_0005;
pub const C_GPU_BYTES_CAT: u32 = 0x303A_0006;
pub const C_WGSL_MOD_TAG: u32 = 0x303A_0007;
pub const C_WGSL_SHIFT_MASK_U32: u32 = 0x303A_0008;
pub const C_WGSL_I32_MIN_BITS: u32 = 0x303A_0009;
pub const C_WGSL_I32_NEG1_BITS: u32 = 0x303A_000A;
pub const C_WGSL_DIV_SAFE_FALLBACK: u32 = 0x303A_000B;
pub const C_WGSL_BAN_FLOATS: u32 = 0x303A_000C;
pub const C_WGSL_BAN_ATOMICS: u32 = 0x303A_000D;
pub const C_WGSL_BAN_SUBGROUPS: u32 = 0x303A_000E;

pub const C_WGSL_TYPE_TABLE_ROOT: u32 = 0x303A_002F;
pub const C_WGSL_OP_TABLE_ROOT: u32 = 0x303A_005F;
pub const C_WGSL_GUARD_TABLE_ROOT: u32 = 0x303A_006F;

pub const C_GPU_DISPATCH_TABLE_ROOT: u32 = 0x303A_101F;
pub const C_ALLOC_GPU_BUF_BASE_COST: u32 = 0x303A_1020;
pub const C_PCIE_UPLOAD_STALL_COST: u32 = 0x303A_1021;
pub const C_PCIE_UPLOAD_PER_BYTE_COST: u32 = 0x303A_1022;
pub const C_SUBMIT_BATCH_BASE_COST: u32 = 0x303A_1023;
pub const C_SUBMIT_PASS_BASE_COST: u32 = 0x303A_1024;
pub const C_PRESENT_TEXTURE_COST: u32 = 0x303A_1025;
pub const C_PCIE_READBACK_STALL_COST: u32 = 0x303A_1026;
pub const C_PCIE_READBACK_PER_BYTE_COST: u32 = 0x303A_1027;
pub const C_RENDER_60TICK_MAX_READBACKS: u32 = 0x303A_1028;

pub const C_GPU_LIMIT_TABLE_ROOT: u32 = 0x303A_103F;
pub const C_GPU_BUF_ALIGN_BYTES: u32 = 0x303A_1036;
pub const C_GPU_PARETO_WG_SIZES: u32 = 0x303A_1040;
pub const C_GPU_DETPAR_TABLE_ROOT: u32 = 0x303A_104F;
pub const C_WEBGPU_DISPATCH_SPEC_ROOT: u32 = 0x303A_1FFF;

const C_BOOL_TRUE_LEGACY: u32 = 0x0000_0064;
const C_BOOL_FALSE_LEGACY: u32 = 0x3000_0002;
const C_NAT_ZERO_LEGACY: u32 = 0x3000_0107;

/// Parsed WGSL type row from `0x303A_0020..=0x303A_002A`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WgslTypeRow {
    pub ext_id: u32,
    pub type_id: u8,
    pub name: String,
    pub allowed: bool,
    pub bit_width: u8,
}

/// Parsed WGSL op row from `0x303A_0040..=0x303A_0059`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WgslOpRow {
    pub ext_id: u32,
    pub op_id: u8,
    pub name: String,
    pub sem_ref_id: u32,
    pub guard_kind: u8,
    pub allowed: bool,
}

/// Parsed GPU dispatch primitive row from `0x303A_1010..=0x303A_1014`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GpuDispatchOpRow {
    pub ext_id: u32,
    pub effect_tag: u8,
    pub name: String,
    pub host_api: String,
    pub zero_readback: bool,
    pub base_cost: u32,
    pub aux_cost: u32,
}

/// Parsed fail-closed `device.limits` bound row from `0x303A_1030..=0x303A_1035`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GpuLimitRow {
    pub ext_id: u32,
    pub limit_id: u8,
    pub name: String,
    pub min_required: u32,
    pub err_code: u8,
}

/// Parsed `CostModel` integer constants extracted from `specs/targets/webgpu/dispatch.hol`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SpecCostConstants {
    pub alloc_gpu_buf_base: u64,
    pub pcie_upload_stall: u64,
    pub pcie_upload_per_byte: u64,
    pub submit_batch_base: u64,
    pub submit_pass_base: u64,
    pub present_texture: u64,
    pub pcie_readback_stall: u64,
    pub pcie_readback_per_byte: u64,
    pub render_60tick_max_readbacks: u64,
}

/// Complete verified view of `specs/targets/webgpu/dispatch.hol`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WebGpuSpec {
    pub pin: Digest128,
    pub def_count: usize,
    pub target_id: u16,
    pub format_id: u8,
    pub wgsl_mod_tag: Vec<u8>,
    pub shift_mask_u32: u32,
    pub i32_min_bits: u32,
    pub i32_neg1_bits: u32,
    pub div_safe_fallback: u32,
    pub ban_floats: bool,
    pub ban_atomics: bool,
    pub ban_subgroups: bool,
    pub buf_align_bytes: u32,
    pub pareto_wg_sizes: Vec<u32>,
    pub wgsl_types: Vec<WgslTypeRow>,
    pub wgsl_ops: Vec<WgslOpRow>,
    pub dispatch_ops: Vec<GpuDispatchOpRow>,
    pub limit_rows: Vec<GpuLimitRow>,
    pub cost_constants: SpecCostConstants,
}

fn decode_nibble(tm: &V2Term) -> Result<u8, String> {
    match tm {
        V2Term::Const(id, args)
            if args.is_empty() && *id >= C_NIB_BASE && *id < C_NIB_BASE + 16 =>
        {
            Ok((*id - C_NIB_BASE) as u8)
        }
        other => Err(format!("expected nibble constant, got {other:?}")),
    }
}

fn decode_byte(tm: &V2Term) -> Result<u8, String> {
    match tm {
        V2Term::App(f1, hi_tm) => match f1.as_ref() {
            V2Term::App(c, lo_tm) => match c.as_ref() {
                V2Term::Const(id, _) if *id == C_B8 => {
                    let lo = decode_nibble(lo_tm)?;
                    let hi = decode_nibble(hi_tm)?;
                    Ok((hi << 4) | lo)
                }
                _ => Err("expected C_B8 byte constructor".to_string()),
            },
            _ => Err("expected curried C_B8 application".to_string()),
        },
        _ => Err("expected byte literal term".to_string()),
    }
}

fn decode_bytes_term(tm: &V2Term, out: &mut Vec<u8>) -> Result<(), String> {
    match tm {
        V2Term::Const(id, _) if *id == C_BNIL => Ok(()),
        V2Term::App(f1, rhs) => match f1.as_ref() {
            V2Term::App(op, lhs) => match op.as_ref() {
                V2Term::Const(id, _) if *id == C_BCONS => {
                    out.push(decode_byte(lhs)?);
                    decode_bytes_term(rhs, out)
                }
                V2Term::Const(id, _) if *id == C_GPU_BYTES_CAT => {
                    decode_bytes_term(lhs, out)?;
                    decode_bytes_term(rhs, out)
                }
                _ => Err(format!("unexpected bytes op {op:?}")),
            },
            _ => Err("malformed bytes app".to_string()),
        },
        _ => Err("unexpected bytes term".to_string()),
    }
}

fn decode_u16_term(tm: &V2Term) -> Result<u16, String> {
    match tm {
        V2Term::App(f1, b1) => match f1.as_ref() {
            V2Term::App(op, b0) => match op.as_ref() {
                V2Term::Const(id, _) if *id == C_GPU_NAT_OF_U16 => {
                    let lo = u16::from(decode_byte(b0)?);
                    let hi = u16::from(decode_byte(b1)?);
                    Ok(lo | (hi << 8))
                }
                _ => Err("expected GPU_NAT_OF_U16".to_string()),
            },
            _ => Err("malformed GPU_NAT_OF_U16".to_string()),
        },
        _ => Err("expected GPU_NAT_OF_U16 app".to_string()),
    }
}

fn decode_u32_term(tm: &V2Term) -> Result<u32, String> {
    let (head, args) = flatten_app(tm);
    match (head, args.len()) {
        (V2Term::Const(id, _), 0) if *id == C_NAT_ZERO_LEGACY => Ok(0),
        (V2Term::Const(id, _), 2) if *id == C_B8 => decode_byte(tm).map(u32::from),
        (V2Term::Const(id, _), 2) if *id == C_GPU_NAT_OF_U16 => decode_u16_term(tm).map(u32::from),
        (V2Term::Const(id, _), 4) if *id == C_GPU_NAT_OF_U32 => {
            let v0 = u32::from(decode_byte(args[0])?);
            let v1 = u32::from(decode_byte(args[1])?);
            let v2 = u32::from(decode_byte(args[2])?);
            let v3 = u32::from(decode_byte(args[3])?);
            Ok(v0 | (v1 << 8) | (v2 << 16) | (v3 << 24))
        }
        _ => Err(format!(
            "expected u32/u16/0 nat term, got head={head:?} argc={}",
            args.len()
        )),
    }
}

fn decode_bool_term(tm: &V2Term) -> Result<bool, String> {
    match tm {
        V2Term::Const(id, _) if *id == C_BOOL_TRUE_LEGACY => Ok(true),
        V2Term::Const(id, _) if *id == C_BOOL_FALSE_LEGACY => Ok(false),
        other => Err(format!("expected bool literal constant, got {other:?}")),
    }
}

fn flatten_app(mut tm: &V2Term) -> (&V2Term, Vec<&V2Term>) {
    let mut args = Vec::new();
    while let V2Term::App(f, a) = tm {
        args.push(a.as_ref());
        tm = f.as_ref();
    }
    args.reverse();
    (tm, args)
}

fn decode_nat_tree(tm: &V2Term, out: &mut Vec<u32>) -> Result<(), String> {
    let (head, args) = flatten_app(tm);
    match head {
        V2Term::Const(id, _) if *id == C_GPU_TBL_LEAF && args.len() == 1 => {
            out.push(decode_u32_term(args[0])?);
            Ok(())
        }
        V2Term::Const(id, _) if *id == C_GPU_TBL_NODE && args.len() == 2 => {
            decode_nat_tree(args[0], out)?;
            decode_nat_tree(args[1], out)
        }
        _ => Err(format!("unexpected nat tree node {head:?}")),
    }
}

fn decode_string(tm: &V2Term) -> Result<String, String> {
    let mut bytes = Vec::new();
    decode_bytes_term(tm, &mut bytes)?;
    String::from_utf8(bytes).map_err(|e| format!("invalid UTF-8 in spec string: {e}"))
}

fn get_def<'a>(defs: &'a BTreeMap<u32, V2Term>, id: u32) -> Result<&'a V2Term, String> {
    defs.get(&id)
        .ok_or_else(|| format!("missing required spec def 0x{id:08x}"))
}

/// Parses and pin-verifies `specs/targets/webgpu/dispatch.hol` from raw text.
pub fn parse_webgpu_dispatch_hol(src: &str) -> Result<WebGpuSpec, String> {
    let parsed = parse_hol_v2(src, true).map_err(|e| format!("parse_hol_v2 failed: {e}"))?;
    let roundtrip = print_hol_v2_file(&parsed);
    if roundtrip != src {
        return Err("specs/targets/webgpu/dispatch.hol failed canonical byte-exact round-trip".to_string());
    }

    let mut defs = BTreeMap::new();
    for form in &parsed.forms {
        if let HolV2Form::Def { ext_id, rhs, .. } = form {
            defs.insert(*ext_id, rhs.clone());
        }
    }

    if !defs.contains_key(&C_WEBGPU_DISPATCH_SPEC_ROOT)
        || !defs.contains_key(&C_WGSL_TYPE_TABLE_ROOT)
        || !defs.contains_key(&C_WGSL_OP_TABLE_ROOT)
        || !defs.contains_key(&C_WGSL_GUARD_TABLE_ROOT)
        || !defs.contains_key(&C_GPU_DISPATCH_TABLE_ROOT)
        || !defs.contains_key(&C_GPU_LIMIT_TABLE_ROOT)
        || !defs.contains_key(&C_GPU_DETPAR_TABLE_ROOT)
    {
        return Err("specs/targets/webgpu/dispatch.hol missing required table roots".to_string());
    }

    let target_id = decode_u16_term(get_def(&defs, C_WEBGPU_TARGET_ID)?)?;
    let format_id = decode_byte(get_def(&defs, C_WEBGPU_FORMAT_ID)?)?;
    if target_id != 0x0007 || format_id != 5 {
        return Err(format!(
            "unexpected WebGPU target_id=0x{target_id:04x} format_id={format_id}"
        ));
    }

    let mut wgsl_mod_tag = Vec::new();
    decode_bytes_term(get_def(&defs, C_WGSL_MOD_TAG)?, &mut wgsl_mod_tag)?;
    if wgsl_mod_tag.as_slice() != b"WRELA-V2-WGSL-MOD\0" {
        return Err("WGSL domain tag mismatch in dispatch.hol".to_string());
    }

    let shift_mask_u32 = decode_u32_term(get_def(&defs, C_WGSL_SHIFT_MASK_U32)?)?;
    let i32_min_bits = decode_u32_term(get_def(&defs, C_WGSL_I32_MIN_BITS)?)?;
    let i32_neg1_bits = decode_u32_term(get_def(&defs, C_WGSL_I32_NEG1_BITS)?)?;
    let div_safe_fallback = decode_u32_term(get_def(&defs, C_WGSL_DIV_SAFE_FALLBACK)?)?;
    let ban_floats = decode_bool_term(get_def(&defs, C_WGSL_BAN_FLOATS)?)?;
    let ban_atomics = decode_bool_term(get_def(&defs, C_WGSL_BAN_ATOMICS)?)?;
    let ban_subgroups = decode_bool_term(get_def(&defs, C_WGSL_BAN_SUBGROUPS)?)?;
    let buf_align_bytes = decode_u32_term(get_def(&defs, C_GPU_BUF_ALIGN_BYTES)?)?;

    let mut pareto_wg_sizes = Vec::new();
    decode_nat_tree(get_def(&defs, C_GPU_PARETO_WG_SIZES)?, &mut pareto_wg_sizes)?;

    let mut wgsl_types = Vec::new();
    for id in 0x303A_0020..=0x303A_002A {
        let (_, args) = flatten_app(get_def(&defs, id)?);
        if args.len() != 4 {
            return Err(format!("malformed WGSL type row 0x{id:08x}"));
        }
        wgsl_types.push(WgslTypeRow {
            ext_id: id,
            type_id: decode_byte(args[0])?,
            name: decode_string(args[1])?,
            allowed: decode_bool_term(args[2])?,
            bit_width: decode_byte(args[3])?,
        });
    }

    let mut wgsl_ops = Vec::new();
    for id in 0x303A_0040..=0x303A_0059 {
        let (_, args) = flatten_app(get_def(&defs, id)?);
        if args.len() != 5 {
            return Err(format!("malformed WGSL op row 0x{id:08x}"));
        }
        wgsl_ops.push(WgslOpRow {
            ext_id: id,
            op_id: decode_byte(args[0])?,
            name: decode_string(args[1])?,
            sem_ref_id: decode_u32_term(args[2])?,
            guard_kind: decode_byte(args[3])?,
            allowed: decode_bool_term(args[4])?,
        });
    }

    let mut dispatch_ops = Vec::new();
    for id in 0x303A_1010..=0x303A_1014 {
        let (_, args) = flatten_app(get_def(&defs, id)?);
        if args.len() != 6 {
            return Err(format!("malformed GPU dispatch op row 0x{id:08x}"));
        }
        dispatch_ops.push(GpuDispatchOpRow {
            ext_id: id,
            effect_tag: decode_byte(args[0])?,
            name: decode_string(args[1])?,
            host_api: decode_string(args[2])?,
            zero_readback: decode_bool_term(args[3])?,
            base_cost: decode_u32_term(args[4])?,
            aux_cost: decode_u32_term(args[5])?,
        });
    }

    let mut limit_rows = Vec::new();
    for id in 0x303A_1030..=0x303A_1035 {
        let (_, args) = flatten_app(get_def(&defs, id)?);
        if args.len() != 4 {
            return Err(format!("malformed GPU limit row 0x{id:08x}"));
        }
        limit_rows.push(GpuLimitRow {
            ext_id: id,
            limit_id: decode_byte(args[0])?,
            name: decode_string(args[1])?,
            min_required: decode_u32_term(args[2])?,
            err_code: decode_byte(args[3])?,
        });
    }

    let cost_constants = SpecCostConstants {
        alloc_gpu_buf_base: u64::from(decode_u32_term(get_def(&defs, C_ALLOC_GPU_BUF_BASE_COST)?)?),
        pcie_upload_stall: u64::from(decode_u32_term(get_def(&defs, C_PCIE_UPLOAD_STALL_COST)?)?),
        pcie_upload_per_byte: u64::from(decode_u32_term(get_def(
            &defs,
            C_PCIE_UPLOAD_PER_BYTE_COST,
        )?)?),
        submit_batch_base: u64::from(decode_u32_term(get_def(&defs, C_SUBMIT_BATCH_BASE_COST)?)?),
        submit_pass_base: u64::from(decode_u32_term(get_def(&defs, C_SUBMIT_PASS_BASE_COST)?)?),
        present_texture: u64::from(decode_u32_term(get_def(&defs, C_PRESENT_TEXTURE_COST)?)?),
        pcie_readback_stall: u64::from(decode_u32_term(get_def(
            &defs,
            C_PCIE_READBACK_STALL_COST,
        )?)?),
        pcie_readback_per_byte: u64::from(decode_u32_term(get_def(
            &defs,
            C_PCIE_READBACK_PER_BYTE_COST,
        )?)?),
        render_60tick_max_readbacks: u64::from(decode_u32_term(get_def(
            &defs,
            C_RENDER_60TICK_MAX_READBACKS,
        )?)?),
    };

    Ok(WebGpuSpec {
        pin: parsed.pin,
        def_count: defs.len(),
        target_id,
        format_id,
        wgsl_mod_tag,
        shift_mask_u32,
        i32_min_bits,
        i32_neg1_bits,
        div_safe_fallback,
        ban_floats,
        ban_atomics,
        ban_subgroups,
        buf_align_bytes,
        pareto_wg_sizes,
        wgsl_types,
        wgsl_ops,
        dispatch_ops,
        limit_rows,
        cost_constants,
    })
}

/// Loads and verifies `specs/targets/webgpu/dispatch.hol` from the given path.
pub fn load_webgpu_spec(path: &Path) -> Result<WebGpuSpec, String> {
    let raw = std::fs::read_to_string(path)
        .map_err(|e| format!("failed reading {}: {e}", path.display()))?;
    parse_webgpu_dispatch_hol(&raw)
}
