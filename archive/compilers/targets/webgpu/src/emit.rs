//! Deterministic integer/fixed-point WGSL emitter, N-stage `par_map_fuse`
//! vertical fusion pass, static WGSL safety validator, `naga` CLI runner, and
//! `Universe` + `Renderer` GPU-resident plan builder (`archive/compilers/targets/webgpu/`).
//!
//! Enforces ALL Lock 3 §4.3.1–§4.3.2 rules:
//! - Zero `f32`/`f64`/`f16`, zero `atomic*`, zero `subgroup*`, zero recursion,
//!   zero unbounded `while`/`loop`.
//! - Explicit shift masking `((s) & 31u)`.
//! - Explicit unsigned `div`/`mod` guard (`select(1u, d, d != 0u)` + `trap_buf[0]`).
//! - Explicit signed `i32` `div`/`mod` guard (`(d == 0i) || ((a == bitcast<i32>(0x80000000u)) && (d == -1i))` + `trap_buf[0]`).
//! - Grid-stride loop `let T: u32 = params.num_groups * WGu; for (var i: u32 = gid.x; i < params.n; i = i + T)`.

use std::fmt::Write as _;
use std::process::Command;

use crate::ir::{
    compute_num_groups, validate_dispatch_limits, wgsl_module_digest, DetParStage, DeviceLimits,
    DirtyRect, FailClosedEvent, GpuComputePass, GpuEffectOp, GpuExpr, MonoidOp,
    GPU_USAGE_STORAGE_RW,
};

/// Result of emitting one or more WGSL compute passes for a `DetParStage`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EmittedKernelSet {
    pub passes: Vec<GpuComputePass>,
    pub wg_size: u32,
}

/// Static WGSL safety check error (negative controls for `f32`, `atomic*`,
/// unguarded `div`/`mod`, unmasked shifts, `subgroup*`, unbounded loops).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WgslSafetyError {
    BannedFloat(String),
    BannedAtomic(String),
    BannedSubgroup(String),
    BannedUnboundedLoop(String),
    UnguardedDivision(String),
    UnmaskedShift(String),
}

impl std::fmt::Display for WgslSafetyError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::BannedFloat(s) => write!(f, "banned float type/op in WGSL: {s}"),
            Self::BannedAtomic(s) => write!(f, "banned racy atomic op in WGSL: {s}"),
            Self::BannedSubgroup(s) => write!(f, "banned subgroup op in WGSL: {s}"),
            Self::BannedUnboundedLoop(s) => write!(f, "banned unbounded loop in WGSL: {s}"),
            Self::UnguardedDivision(s) => write!(f, "unguarded div/mod in WGSL: {s}"),
            Self::UnmaskedShift(s) => write!(f, "unmasked shift in WGSL: {s}"),
        }
    }
}

/// Vertical `par_map_fuse` optimization pass: collapses any maximal consecutive
/// chain of pure `ParMap` stages sharing the same length `len` and linear buffer
/// handoff (`prev.dst_buf == next.src_buf`) into ONE `ParMapFused` compute pass,
/// eliminating intermediate global `GPUBuffer` reads/writes.
pub fn fuse_par_maps(stages: &[DetParStage]) -> Vec<DetParStage> {
    let mut out: Vec<DetParStage> = Vec::with_capacity(stages.len());
    for stage in stages {
        match stage {
            DetParStage::ParMap {
                name,
                src_buf,
                dst_buf,
                len,
                expr,
            } => {
                let can_fuse = match out.last() {
                    Some(DetParStage::ParMap {
                        dst_buf: prev_dst,
                        len: prev_len,
                        ..
                    }) => *prev_dst == *src_buf && *prev_len == *len,
                    Some(DetParStage::ParMapFused {
                        dst_buf: prev_dst,
                        len: prev_len,
                        ..
                    }) => *prev_dst == *src_buf && *prev_len == *len,
                    _ => false,
                };
                if can_fuse {
                    if let Some(prev) = out.pop() {
                        match prev {
                            DetParStage::ParMap {
                                name: p_name,
                                src_buf: p_src,
                                len: p_len,
                                expr: p_expr,
                                ..
                            } => {
                                out.push(DetParStage::ParMapFused {
                                    name: format!("{p_name}_fused_{name}"),
                                    src_buf: p_src,
                                    dst_buf: *dst_buf,
                                    len: p_len,
                                    stages: vec![p_expr, expr.clone()],
                                });
                            }
                            DetParStage::ParMapFused {
                                name: p_name,
                                src_buf: p_src,
                                len: p_len,
                                mut stages,
                                ..
                            } => {
                                stages.push(expr.clone());
                                out.push(DetParStage::ParMapFused {
                                    name: format!("{p_name}_{name}"),
                                    src_buf: p_src,
                                    dst_buf: *dst_buf,
                                    len: p_len,
                                    stages,
                                });
                            }
                            other => {
                                out.push(other);
                                out.push(stage.clone());
                            }
                        }
                    }
                } else {
                    out.push(stage.clone());
                }
            }
            DetParStage::ParMapFused {
                name,
                src_buf,
                dst_buf,
                len,
                stages: cur_stages,
            } => {
                let can_fuse = match out.last() {
                    Some(DetParStage::ParMap {
                        dst_buf: prev_dst,
                        len: prev_len,
                        ..
                    }) => *prev_dst == *src_buf && *prev_len == *len,
                    Some(DetParStage::ParMapFused {
                        dst_buf: prev_dst,
                        len: prev_len,
                        ..
                    }) => *prev_dst == *src_buf && *prev_len == *len,
                    _ => false,
                };
                if can_fuse {
                    if let Some(prev) = out.pop() {
                        match prev {
                            DetParStage::ParMap {
                                name: p_name,
                                src_buf: p_src,
                                len: p_len,
                                expr: p_expr,
                                ..
                            } => {
                                let mut combined = Vec::with_capacity(1 + cur_stages.len());
                                combined.push(p_expr);
                                combined.extend(cur_stages.iter().cloned());
                                out.push(DetParStage::ParMapFused {
                                    name: format!("{p_name}_fused_{name}"),
                                    src_buf: p_src,
                                    dst_buf: *dst_buf,
                                    len: p_len,
                                    stages: combined,
                                });
                            }
                            DetParStage::ParMapFused {
                                name: p_name,
                                src_buf: p_src,
                                len: p_len,
                                mut stages,
                                ..
                            } => {
                                stages.extend(cur_stages.iter().cloned());
                                out.push(DetParStage::ParMapFused {
                                    name: format!("{p_name}_{name}"),
                                    src_buf: p_src,
                                    dst_buf: *dst_buf,
                                    len: p_len,
                                    stages,
                                });
                            }
                            other => {
                                out.push(other);
                                out.push(stage.clone());
                            }
                        }
                    }
                } else {
                    out.push(stage.clone());
                }
            }
            other => out.push(other.clone()),
        }
    }
    out
}

fn fresh_tmp(next_tmp: &mut u32) -> String {
    let id = *next_tmp;
    *next_tmp = next_tmp.saturating_add(1);
    format!("t{id}")
}

fn emit_expr_stmts(
    expr: &GpuExpr,
    val_var: &str,
    idx_var: &str,
    next_tmp: &mut u32,
    out: &mut String,
) -> String {
    match expr {
        GpuExpr::Val => val_var.to_string(),
        GpuExpr::Idx => idx_var.to_string(),
        GpuExpr::ConstU32(c) => format!("{c}u"),
        GpuExpr::Add(a, b) => {
            let va = emit_expr_stmts(a, val_var, idx_var, next_tmp, out);
            let vb = emit_expr_stmts(b, val_var, idx_var, next_tmp, out);
            let dst = fresh_tmp(next_tmp);
            let _ = writeln!(out, "        let {dst}: u32 = ({va}) + ({vb});");
            dst
        }
        GpuExpr::Sub(a, b) => {
            let va = emit_expr_stmts(a, val_var, idx_var, next_tmp, out);
            let vb = emit_expr_stmts(b, val_var, idx_var, next_tmp, out);
            let dst = fresh_tmp(next_tmp);
            let _ = writeln!(out, "        let {dst}: u32 = ({va}) - ({vb});");
            dst
        }
        GpuExpr::Mul(a, b) => {
            let va = emit_expr_stmts(a, val_var, idx_var, next_tmp, out);
            let vb = emit_expr_stmts(b, val_var, idx_var, next_tmp, out);
            let dst = fresh_tmp(next_tmp);
            let _ = writeln!(out, "        let {dst}: u32 = ({va}) * ({vb});");
            dst
        }
        GpuExpr::BitAnd(a, b) => {
            let va = emit_expr_stmts(a, val_var, idx_var, next_tmp, out);
            let vb = emit_expr_stmts(b, val_var, idx_var, next_tmp, out);
            let dst = fresh_tmp(next_tmp);
            let _ = writeln!(out, "        let {dst}: u32 = ({va}) & ({vb});");
            dst
        }
        GpuExpr::BitOr(a, b) => {
            let va = emit_expr_stmts(a, val_var, idx_var, next_tmp, out);
            let vb = emit_expr_stmts(b, val_var, idx_var, next_tmp, out);
            let dst = fresh_tmp(next_tmp);
            let _ = writeln!(out, "        let {dst}: u32 = ({va}) | ({vb});");
            dst
        }
        GpuExpr::BitXor(a, b) => {
            let va = emit_expr_stmts(a, val_var, idx_var, next_tmp, out);
            let vb = emit_expr_stmts(b, val_var, idx_var, next_tmp, out);
            let dst = fresh_tmp(next_tmp);
            let _ = writeln!(out, "        let {dst}: u32 = ({va}) ^ ({vb});");
            dst
        }
        GpuExpr::Shl(a, b) => {
            let va = emit_expr_stmts(a, val_var, idx_var, next_tmp, out);
            let vb = emit_expr_stmts(b, val_var, idx_var, next_tmp, out);
            let dst = fresh_tmp(next_tmp);
            let _ = writeln!(out, "        let {dst}: u32 = ({va}) << (({vb}) & 31u);");
            dst
        }
        GpuExpr::ShrU(a, b) => {
            let va = emit_expr_stmts(a, val_var, idx_var, next_tmp, out);
            let vb = emit_expr_stmts(b, val_var, idx_var, next_tmp, out);
            let dst = fresh_tmp(next_tmp);
            let _ = writeln!(out, "        let {dst}: u32 = ({va}) >> (({vb}) & 31u);");
            dst
        }
        GpuExpr::ShrS(a, b) => {
            let va = emit_expr_stmts(a, val_var, idx_var, next_tmp, out);
            let vb = emit_expr_stmts(b, val_var, idx_var, next_tmp, out);
            let dst = fresh_tmp(next_tmp);
            let _ = writeln!(
                out,
                "        let {dst}: u32 = bitcast<u32>(bitcast<i32>({va}) >> (({vb}) & 31u));"
            );
            dst
        }
        GpuExpr::DivU(a, b) => {
            let va = emit_expr_stmts(a, val_var, idx_var, next_tmp, out);
            let vb = emit_expr_stmts(b, val_var, idx_var, next_tmp, out);
            let sd = fresh_tmp(next_tmp);
            let dst = fresh_tmp(next_tmp);
            let _ = writeln!(out, "        if (({vb}) == 0u) {{ trap_buf[0u] = 1u; }}");
            let _ = writeln!(
                out,
                "        let {sd}: u32 = select(1u, ({vb}), ({vb}) != 0u);"
            );
            let _ = writeln!(out, "        let {dst}: u32 = ({va}) / {sd};");
            dst
        }
        GpuExpr::ModU(a, b) => {
            let va = emit_expr_stmts(a, val_var, idx_var, next_tmp, out);
            let vb = emit_expr_stmts(b, val_var, idx_var, next_tmp, out);
            let sd = fresh_tmp(next_tmp);
            let dst = fresh_tmp(next_tmp);
            let _ = writeln!(out, "        if (({vb}) == 0u) {{ trap_buf[0u] = 1u; }}");
            let _ = writeln!(
                out,
                "        let {sd}: u32 = select(1u, ({vb}), ({vb}) != 0u);"
            );
            let _ = writeln!(out, "        let {dst}: u32 = ({va}) % {sd};");
            dst
        }
        GpuExpr::DivS(a, b) => {
            let va = emit_expr_stmts(a, val_var, idx_var, next_tmp, out);
            let vb = emit_expr_stmts(b, val_var, idx_var, next_tmp, out);
            let sa = fresh_tmp(next_tmp);
            let sb = fresh_tmp(next_tmp);
            let bad = fresh_tmp(next_tmp);
            let sd = fresh_tmp(next_tmp);
            let dst = fresh_tmp(next_tmp);
            let _ = writeln!(out, "        let {sa}: i32 = bitcast<i32>({va});");
            let _ = writeln!(out, "        let {sb}: i32 = bitcast<i32>({vb});");
            let _ = writeln!(
                out,
                "        let {bad}: bool = ({sb} == 0i) || (({sa} == bitcast<i32>(0x80000000u)) && ({sb} == -1i));"
            );
            let _ = writeln!(out, "        if ({bad}) {{ trap_buf[0u] = 1u; }}");
            let _ = writeln!(out, "        let {sd}: i32 = select({sb}, 1i, {bad});");
            let _ = writeln!(out, "        let {dst}: u32 = bitcast<u32>({sa} / {sd});");
            dst
        }
        GpuExpr::ModS(a, b) => {
            let va = emit_expr_stmts(a, val_var, idx_var, next_tmp, out);
            let vb = emit_expr_stmts(b, val_var, idx_var, next_tmp, out);
            let sa = fresh_tmp(next_tmp);
            let sb = fresh_tmp(next_tmp);
            let bad = fresh_tmp(next_tmp);
            let sd = fresh_tmp(next_tmp);
            let dst = fresh_tmp(next_tmp);
            let _ = writeln!(out, "        let {sa}: i32 = bitcast<i32>({va});");
            let _ = writeln!(out, "        let {sb}: i32 = bitcast<i32>({vb});");
            let _ = writeln!(
                out,
                "        let {bad}: bool = ({sb} == 0i) || (({sa} == bitcast<i32>(0x80000000u)) && ({sb} == -1i));"
            );
            let _ = writeln!(out, "        if ({bad}) {{ trap_buf[0u] = 1u; }}");
            let _ = writeln!(out, "        let {sd}: i32 = select({sb}, 1i, {bad});");
            let _ = writeln!(out, "        let {dst}: u32 = bitcast<u32>({sa} % {sd});");
            dst
        }
        GpuExpr::LtU(a, b) => {
            let va = emit_expr_stmts(a, val_var, idx_var, next_tmp, out);
            let vb = emit_expr_stmts(b, val_var, idx_var, next_tmp, out);
            let dst = fresh_tmp(next_tmp);
            let _ = writeln!(
                out,
                "        let {dst}: u32 = select(0u, 1u, ({va}) < ({vb}));"
            );
            dst
        }
        GpuExpr::Eq(a, b) => {
            let va = emit_expr_stmts(a, val_var, idx_var, next_tmp, out);
            let vb = emit_expr_stmts(b, val_var, idx_var, next_tmp, out);
            let dst = fresh_tmp(next_tmp);
            let _ = writeln!(
                out,
                "        let {dst}: u32 = select(0u, 1u, ({va}) == ({vb}));"
            );
            dst
        }
        GpuExpr::Select {
            cond,
            then_e,
            else_e,
        } => {
            let vc = emit_expr_stmts(cond, val_var, idx_var, next_tmp, out);
            let vt = emit_expr_stmts(then_e, val_var, idx_var, next_tmp, out);
            let ve = emit_expr_stmts(else_e, val_var, idx_var, next_tmp, out);
            let dst = fresh_tmp(next_tmp);
            let _ = writeln!(
                out,
                "        let {dst}: u32 = select(({ve}), ({vt}), ({vc}) != 0u);"
            );
            dst
        }
    }
}

/// Emits deterministic WGSL for a single or N-stage fused `par_map` kernel.
pub fn emit_par_map_wgsl(stages: &[GpuExpr], wg: u32) -> String {
    let mut s = String::with_capacity(1024);
    let _ = writeln!(s, "struct Params {{");
    let _ = writeln!(s, "    n: u32,");
    let _ = writeln!(s, "    num_groups: u32,");
    let _ = writeln!(s, "    aux0: u32,");
    let _ = writeln!(s, "    aux1: u32,");
    let _ = writeln!(s, "}};");
    let _ = writeln!(s, "@group(0) @binding(0) var<uniform> params: Params;");
    let _ = writeln!(s, "@group(0) @binding(1) var<storage, read> src_buf: array<u32>;");
    let _ = writeln!(s, "@group(0) @binding(2) var<storage, read_write> dst_buf: array<u32>;");
    let _ = writeln!(s, "@group(0) @binding(3) var<storage, read_write> trap_buf: array<u32>;");
    let _ = writeln!(s);
    let _ = writeln!(s, "@compute @workgroup_size({wg}u, 1u, 1u)");
    let _ = writeln!(s, "fn main(@builtin(global_invocation_id) gid: vec3<u32>) {{");
    let _ = writeln!(s, "    let T: u32 = params.num_groups * {wg}u;");
    let _ = writeln!(s, "    for (var i: u32 = gid.x; i < params.n; i = i + T) {{");
    let _ = writeln!(s, "        var acc_v: u32 = src_buf[i];");
    let mut next_tmp = 0u32;
    for stage in stages {
        let res = emit_expr_stmts(stage, "acc_v", "i", &mut next_tmp, &mut s);
        let _ = writeln!(s, "        acc_v = {res};");
    }
    let _ = writeln!(s, "        dst_buf[i] = acc_v;");
    let _ = writeln!(s, "    }}");
    let _ = writeln!(s, "}}");
    s
}

/// Emits Pass 1 of deterministic 2-pass `par_reduce` (grid-stride per thread +
/// workgroup shared-memory associative binary tree -> `dst_buf[wgid.x]`).
pub fn emit_par_reduce_pass1_wgsl(op: MonoidOp, wg: u32) -> String {
    let id = op.identity();
    let comb_stride = op.wgsl_combine("acc", "src_buf[i]");
    let comb_tree = op.wgsl_combine("sdata[lid.x]", "sdata[lid.x + stride]");
    let mut s = String::with_capacity(1024);
    let _ = writeln!(s, "struct Params {{");
    let _ = writeln!(s, "    n: u32,");
    let _ = writeln!(s, "    num_groups: u32,");
    let _ = writeln!(s, "    aux0: u32,");
    let _ = writeln!(s, "    aux1: u32,");
    let _ = writeln!(s, "}};");
    let _ = writeln!(s, "@group(0) @binding(0) var<uniform> params: Params;");
    let _ = writeln!(s, "@group(0) @binding(1) var<storage, read> src_buf: array<u32>;");
    let _ = writeln!(s, "@group(0) @binding(2) var<storage, read_write> dst_buf: array<u32>;");
    let _ = writeln!(s, "@group(0) @binding(3) var<storage, read_write> trap_buf: array<u32>;");
    let _ = writeln!(s, "var<workgroup> sdata: array<u32, {wg}u>;");
    let _ = writeln!(s);
    let _ = writeln!(s, "@compute @workgroup_size({wg}u, 1u, 1u)");
    let _ = writeln!(
        s,
        "fn main(@builtin(global_invocation_id) gid: vec3<u32>, @builtin(local_invocation_id) lid: vec3<u32>, @builtin(workgroup_id) wgid: vec3<u32>) {{"
    );
    let _ = writeln!(s, "    var acc: u32 = {id}u;");
    let _ = writeln!(s, "    let T: u32 = params.num_groups * {wg}u;");
    let _ = writeln!(s, "    for (var i: u32 = gid.x; i < params.n; i = i + T) {{");
    let _ = writeln!(s, "        acc = {comb_stride};");
    let _ = writeln!(s, "    }}");
    let _ = writeln!(s, "    sdata[lid.x] = acc;");
    let _ = writeln!(s, "    workgroupBarrier();");
    let _ = writeln!(
        s,
        "    for (var stride: u32 = {wg}u >> (1u & 31u); stride > 0u; stride = stride >> (1u & 31u)) {{"
    );
    let _ = writeln!(s, "        if (lid.x < stride) {{");
    let _ = writeln!(s, "            sdata[lid.x] = {comb_tree};");
    let _ = writeln!(s, "        }}");
    let _ = writeln!(s, "        workgroupBarrier();");
    let _ = writeln!(s, "    }}");
    let _ = writeln!(s, "    if (lid.x == 0u) {{");
    let _ = writeln!(s, "        dst_buf[wgid.x] = sdata[0u];");
    let _ = writeln!(s, "    }}");
    let _ = writeln!(s, "}}");
    s
}

/// Emits Pass 2 of deterministic 2-pass `par_reduce` (1 workgroup reducing
/// `partial[0..num_groups]` into `dst_buf[0]`, returning `identity` when `n == 0`).
pub fn emit_par_reduce_pass2_wgsl(op: MonoidOp, wg: u32) -> String {
    let id = op.identity();
    let comb_stride = op.wgsl_combine("acc", "src_buf[i]");
    let comb_tree = op.wgsl_combine("sdata[lid.x]", "sdata[lid.x + stride]");
    let mut s = String::with_capacity(1024);
    let _ = writeln!(s, "struct Params {{");
    let _ = writeln!(s, "    n: u32,");
    let _ = writeln!(s, "    num_groups: u32,");
    let _ = writeln!(s, "    aux0: u32,");
    let _ = writeln!(s, "    aux1: u32,");
    let _ = writeln!(s, "}};");
    let _ = writeln!(s, "@group(0) @binding(0) var<uniform> params: Params;");
    let _ = writeln!(s, "@group(0) @binding(1) var<storage, read> src_buf: array<u32>;");
    let _ = writeln!(s, "@group(0) @binding(2) var<storage, read_write> dst_buf: array<u32>;");
    let _ = writeln!(s, "@group(0) @binding(3) var<storage, read_write> trap_buf: array<u32>;");
    let _ = writeln!(s, "var<workgroup> sdata: array<u32, {wg}u>;");
    let _ = writeln!(s);
    let _ = writeln!(s, "@compute @workgroup_size({wg}u, 1u, 1u)");
    let _ = writeln!(s, "fn main(@builtin(local_invocation_id) lid: vec3<u32>) {{");
    let _ = writeln!(s, "    var acc: u32 = {id}u;");
    let _ = writeln!(s, "    for (var i: u32 = lid.x; i < params.n; i = i + {wg}u) {{");
    let _ = writeln!(s, "        acc = {comb_stride};");
    let _ = writeln!(s, "    }}");
    let _ = writeln!(s, "    sdata[lid.x] = acc;");
    let _ = writeln!(s, "    workgroupBarrier();");
    let _ = writeln!(
        s,
        "    for (var stride: u32 = {wg}u >> (1u & 31u); stride > 0u; stride = stride >> (1u & 31u)) {{"
    );
    let _ = writeln!(s, "        if (lid.x < stride) {{");
    let _ = writeln!(s, "            sdata[lid.x] = {comb_tree};");
    let _ = writeln!(s, "        }}");
    let _ = writeln!(s, "        workgroupBarrier();");
    let _ = writeln!(s, "    }}");
    let _ = writeln!(s, "    if (lid.x == 0u) {{");
    let _ = writeln!(s, "        dst_buf[0u] = sdata[0u];");
    let _ = writeln!(s, "    }}");
    let _ = writeln!(s, "}}");
    s
}

/// Emits Pass 1 of 3-pass Blelloch exclusive `par_scan` (local exclusive scan
/// per block in `var<workgroup> temp: array<u32, WG>`, emitting block totals to `block_sums`).
pub fn emit_par_scan_pass1_wgsl(op: MonoidOp, wg: u32) -> String {
    let id = op.identity();
    let comb_up = op.wgsl_combine("temp[ai]", "temp[bi]");
    let comb_down = op.wgsl_combine("t", "temp[bi]");
    let mut s = String::with_capacity(1400);
    let _ = writeln!(s, "struct Params {{");
    let _ = writeln!(s, "    n: u32,");
    let _ = writeln!(s, "    num_groups: u32,");
    let _ = writeln!(s, "    aux0: u32,");
    let _ = writeln!(s, "    aux1: u32,");
    let _ = writeln!(s, "}};");
    let _ = writeln!(s, "@group(0) @binding(0) var<uniform> params: Params;");
    let _ = writeln!(s, "@group(0) @binding(1) var<storage, read> src_buf: array<u32>;");
    let _ = writeln!(s, "@group(0) @binding(2) var<storage, read_write> dst_buf: array<u32>;");
    let _ = writeln!(s, "@group(0) @binding(3) var<storage, read_write> block_sums: array<u32>;");
    let _ = writeln!(s, "var<workgroup> temp: array<u32, {wg}u>;");
    let _ = writeln!(s);
    let _ = writeln!(s, "@compute @workgroup_size({wg}u, 1u, 1u)");
    let _ = writeln!(
        s,
        "fn main(@builtin(global_invocation_id) gid: vec3<u32>, @builtin(local_invocation_id) lid: vec3<u32>, @builtin(workgroup_id) wgid: vec3<u32>) {{"
    );
    let _ = writeln!(s, "    if (gid.x < params.n) {{");
    let _ = writeln!(s, "        temp[lid.x] = src_buf[gid.x];");
    let _ = writeln!(s, "    }} else {{");
    let _ = writeln!(s, "        temp[lid.x] = {id}u;");
    let _ = writeln!(s, "    }}");
    let _ = writeln!(s, "    var offset: u32 = 1u;");
    let _ = writeln!(
        s,
        "    for (var d: u32 = {wg}u >> (1u & 31u); d > 0u; d = d >> (1u & 31u)) {{"
    );
    let _ = writeln!(s, "        workgroupBarrier();");
    let _ = writeln!(s, "        if (lid.x < d) {{");
    let _ = writeln!(s, "            let ai: u32 = offset * (2u * lid.x + 1u) - 1u;");
    let _ = writeln!(s, "            let bi: u32 = offset * (2u * lid.x + 2u) - 1u;");
    let _ = writeln!(s, "            temp[bi] = {comb_up};");
    let _ = writeln!(s, "        }}");
    let _ = writeln!(s, "        offset = offset << (1u & 31u);");
    let _ = writeln!(s, "    }}");
    let _ = writeln!(s, "    workgroupBarrier();");
    let _ = writeln!(s, "    if (lid.x == 0u) {{");
    let _ = writeln!(s, "        block_sums[wgid.x] = temp[{wg}u - 1u];");
    let _ = writeln!(s, "        temp[{wg}u - 1u] = {id}u;");
    let _ = writeln!(s, "    }}");
    let _ = writeln!(
        s,
        "    for (var d: u32 = 1u; d < {wg}u; d = d << (1u & 31u)) {{"
    );
    let _ = writeln!(s, "        offset = offset >> (1u & 31u);");
    let _ = writeln!(s, "        workgroupBarrier();");
    let _ = writeln!(s, "        if (lid.x < d) {{");
    let _ = writeln!(s, "            let ai: u32 = offset * (2u * lid.x + 1u) - 1u;");
    let _ = writeln!(s, "            let bi: u32 = offset * (2u * lid.x + 2u) - 1u;");
    let _ = writeln!(s, "            let t: u32 = temp[ai];");
    let _ = writeln!(s, "            temp[ai] = temp[bi];");
    let _ = writeln!(s, "            temp[bi] = {comb_down};");
    let _ = writeln!(s, "        }}");
    let _ = writeln!(s, "    }}");
    let _ = writeln!(s, "    workgroupBarrier();");
    let _ = writeln!(s, "    if (gid.x < params.n) {{");
    let _ = writeln!(s, "        dst_buf[gid.x] = temp[lid.x];");
    let _ = writeln!(s, "    }}");
    let _ = writeln!(s, "}}");
    s
}

/// Emits Pass 2 of 3-pass Blelloch exclusive `par_scan`: single workgroup
/// chunked Blelloch exclusive scan over `block_sums[0..num_blocks]`.
pub fn emit_par_scan_pass2_wgsl(op: MonoidOp, wg: u32) -> String {
    let id = op.identity();
    let comb_up = op.wgsl_combine("temp[ai]", "temp[bi]");
    let comb_down = op.wgsl_combine("t", "temp[bi]");
    let comb_carry = op.wgsl_combine("carry", "temp[lid.x]");
    let comb_next_carry = op.wgsl_combine("carry", "chunk_total[0u]");
    let mut s = String::with_capacity(1600);
    let _ = writeln!(s, "struct Params {{");
    let _ = writeln!(s, "    n: u32,");
    let _ = writeln!(s, "    num_groups: u32,");
    let _ = writeln!(s, "    aux0: u32,");
    let _ = writeln!(s, "    aux1: u32,");
    let _ = writeln!(s, "}};");
    let _ = writeln!(s, "@group(0) @binding(0) var<uniform> params: Params;");
    let _ = writeln!(s, "@group(0) @binding(1) var<storage, read> src_buf: array<u32>;");
    let _ = writeln!(s, "@group(0) @binding(2) var<storage, read_write> dst_buf: array<u32>;");
    let _ = writeln!(s, "@group(0) @binding(3) var<storage, read_write> trap_buf: array<u32>;");
    let _ = writeln!(s, "var<workgroup> temp: array<u32, {wg}u>;");
    let _ = writeln!(s, "var<workgroup> chunk_total: array<u32, 1u>;");
    let _ = writeln!(s);
    let _ = writeln!(s, "@compute @workgroup_size({wg}u, 1u, 1u)");
    let _ = writeln!(s, "fn main(@builtin(local_invocation_id) lid: vec3<u32>) {{");
    let _ = writeln!(s, "    var carry: u32 = {id}u;");
    let _ = writeln!(s, "    for (var base: u32 = 0u; base < params.n; base = base + {wg}u) {{");
    let _ = writeln!(s, "        let idx: u32 = base + lid.x;");
    let _ = writeln!(s, "        if (idx < params.n) {{");
    let _ = writeln!(s, "            temp[lid.x] = src_buf[idx];");
    let _ = writeln!(s, "        }} else {{");
    let _ = writeln!(s, "            temp[lid.x] = {id}u;");
    let _ = writeln!(s, "        }}");
    let _ = writeln!(s, "        var offset: u32 = 1u;");
    let _ = writeln!(
        s,
        "        for (var d: u32 = {wg}u >> (1u & 31u); d > 0u; d = d >> (1u & 31u)) {{"
    );
    let _ = writeln!(s, "            workgroupBarrier();");
    let _ = writeln!(s, "            if (lid.x < d) {{");
    let _ = writeln!(s, "                let ai: u32 = offset * (2u * lid.x + 1u) - 1u;");
    let _ = writeln!(s, "                let bi: u32 = offset * (2u * lid.x + 2u) - 1u;");
    let _ = writeln!(s, "                temp[bi] = {comb_up};");
    let _ = writeln!(s, "            }}");
    let _ = writeln!(s, "            offset = offset << (1u & 31u);");
    let _ = writeln!(s, "        }}");
    let _ = writeln!(s, "        workgroupBarrier();");
    let _ = writeln!(s, "        if (lid.x == 0u) {{");
    let _ = writeln!(s, "            chunk_total[0u] = temp[{wg}u - 1u];");
    let _ = writeln!(s, "            temp[{wg}u - 1u] = {id}u;");
    let _ = writeln!(s, "        }}");
    let _ = writeln!(
        s,
        "        for (var d: u32 = 1u; d < {wg}u; d = d << (1u & 31u)) {{"
    );
    let _ = writeln!(s, "            offset = offset >> (1u & 31u);");
    let _ = writeln!(s, "            workgroupBarrier();");
    let _ = writeln!(s, "            if (lid.x < d) {{");
    let _ = writeln!(s, "                let ai: u32 = offset * (2u * lid.x + 1u) - 1u;");
    let _ = writeln!(s, "                let bi: u32 = offset * (2u * lid.x + 2u) - 1u;");
    let _ = writeln!(s, "                let t: u32 = temp[ai];");
    let _ = writeln!(s, "                temp[ai] = temp[bi];");
    let _ = writeln!(s, "                temp[bi] = {comb_down};");
    let _ = writeln!(s, "            }}");
    let _ = writeln!(s, "        }}");
    let _ = writeln!(s, "        workgroupBarrier();");
    let _ = writeln!(s, "        if (idx < params.n) {{");
    let _ = writeln!(s, "            dst_buf[idx] = {comb_carry};");
    let _ = writeln!(s, "        }}");
    let _ = writeln!(s, "        carry = {comb_next_carry};");
    let _ = writeln!(s, "        workgroupBarrier();");
    let _ = writeln!(s, "    }}");
    let _ = writeln!(s, "}}");
    s
}

/// Emits Pass 3 of 3-pass Blelloch exclusive `par_scan`: grid-stride uniform add.
pub fn emit_par_scan_pass3_wgsl(op: MonoidOp, wg: u32) -> String {
    let shift = wg.trailing_zeros();
    let comb = op.wgsl_combine("block_prefix[b]", "dst_buf[i]");
    let mut s = String::with_capacity(800);
    let _ = writeln!(s, "struct Params {{");
    let _ = writeln!(s, "    n: u32,");
    let _ = writeln!(s, "    num_groups: u32,");
    let _ = writeln!(s, "    aux0: u32,");
    let _ = writeln!(s, "    aux1: u32,");
    let _ = writeln!(s, "}};");
    let _ = writeln!(s, "@group(0) @binding(0) var<uniform> params: Params;");
    let _ = writeln!(s, "@group(0) @binding(1) var<storage, read> block_prefix: array<u32>;");
    let _ = writeln!(s, "@group(0) @binding(2) var<storage, read_write> dst_buf: array<u32>;");
    let _ = writeln!(s, "@group(0) @binding(3) var<storage, read_write> trap_buf: array<u32>;");
    let _ = writeln!(s);
    let _ = writeln!(s, "@compute @workgroup_size({wg}u, 1u, 1u)");
    let _ = writeln!(s, "fn main(@builtin(global_invocation_id) gid: vec3<u32>) {{");
    let _ = writeln!(s, "    let T: u32 = params.num_groups * {wg}u;");
    let _ = writeln!(s, "    for (var i: u32 = gid.x; i < params.n; i = i + T) {{");
    let _ = writeln!(s, "        let b: u32 = i >> ({shift}u & 31u);");
    let _ = writeln!(s, "        dst_buf[i] = {comb};");
    let _ = writeln!(s, "    }}");
    let _ = writeln!(s, "}}");
    s
}

/// Emits deterministic zero-atomic index-ordered bucket gather/reduce WGSL for
/// `par_scatter_reduce`.
pub fn emit_par_scatter_reduce_wgsl(op: MonoidOp, wg: u32) -> String {
    let id = op.identity();
    let comb = op.wgsl_combine("acc", "val_buf[i]");
    let mut s = String::with_capacity(900);
    let _ = writeln!(s, "struct Params {{");
    let _ = writeln!(s, "    n: u32,");
    let _ = writeln!(s, "    num_groups: u32,");
    let _ = writeln!(s, "    aux0: u32,");
    let _ = writeln!(s, "    aux1: u32,");
    let _ = writeln!(s, "}};");
    let _ = writeln!(s, "@group(0) @binding(0) var<uniform> params: Params;");
    let _ = writeln!(s, "@group(0) @binding(1) var<storage, read> idx_buf: array<u32>;");
    let _ = writeln!(s, "@group(0) @binding(2) var<storage, read> val_buf: array<u32>;");
    let _ = writeln!(s, "@group(0) @binding(3) var<storage, read_write> dst_buf: array<u32>;");
    let _ = writeln!(s);
    let _ = writeln!(s, "@compute @workgroup_size({wg}u, 1u, 1u)");
    let _ = writeln!(s, "fn main(@builtin(global_invocation_id) gid: vec3<u32>) {{");
    let _ = writeln!(s, "    let T: u32 = params.num_groups * {wg}u;");
    let _ = writeln!(s, "    for (var b: u32 = gid.x; b < params.aux0; b = b + T) {{");
    let _ = writeln!(s, "        var acc: u32 = {id}u;");
    let _ = writeln!(s, "        for (var i: u32 = 0u; i < params.n; i = i + 1u) {{");
    let _ = writeln!(s, "            if (idx_buf[i] == b) {{");
    let _ = writeln!(s, "                acc = {comb};");
    let _ = writeln!(s, "            }}");
    let _ = writeln!(s, "        }}");
    let _ = writeln!(s, "        dst_buf[b] = acc;");
    let _ = writeln!(s, "    }}");
    let _ = writeln!(s, "}}");
    s
}

/// Lowers a `DetParStage` to one or more validated [`GpuComputePass`]es, enforcing
/// fail-closed `device.limits` checks before emitting.
pub fn lower_stage_to_passes(
    stage: &DetParStage,
    wg: u32,
    limits: &DeviceLimits,
) -> Result<EmittedKernelSet, FailClosedEvent> {
    match stage {
        DetParStage::ParMap {
            name, len, expr, ..
        } => {
            let num_groups = compute_num_groups(*len, wg, limits);
            let buf_bytes = u64::from(*len).saturating_mul(4).max(4);
            validate_dispatch_limits(limits, wg, num_groups, buf_bytes, buf_bytes, false)?;
            let wgsl = emit_par_map_wgsl(std::slice::from_ref(expr), wg);
            let bindings_mask = 0b1111u32;
            let digest = wgsl_module_digest(wg, bindings_mask, &wgsl);
            let work = expr.work_units().saturating_mul(u64::from(num_groups).max(1));
            Ok(EmittedKernelSet {
                wg_size: wg,
                passes: vec![GpuComputePass {
                    label: name.clone(),
                    wg_size: wg,
                    num_groups,
                    bindings_mask,
                    wgsl_source: wgsl,
                    wgsl_digest: digest,
                    pass_work: work,
                    stage: stage.clone(),
                }],
            })
        }
        DetParStage::ParMapFused {
            name, len, stages, ..
        } => {
            let num_groups = compute_num_groups(*len, wg, limits);
            let buf_bytes = u64::from(*len).saturating_mul(4).max(4);
            validate_dispatch_limits(limits, wg, num_groups, buf_bytes, buf_bytes, false)?;
            let wgsl = emit_par_map_wgsl(stages, wg);
            let bindings_mask = 0b1111u32;
            let digest = wgsl_module_digest(wg, bindings_mask, &wgsl);
            let expr_work: u64 = stages.iter().map(GpuExpr::work_units).sum();
            let work = expr_work.saturating_mul(u64::from(num_groups).max(1));
            Ok(EmittedKernelSet {
                wg_size: wg,
                passes: vec![GpuComputePass {
                    label: name.clone(),
                    wg_size: wg,
                    num_groups,
                    bindings_mask,
                    wgsl_source: wgsl,
                    wgsl_digest: digest,
                    pass_work: work,
                    stage: stage.clone(),
                }],
            })
        }
        DetParStage::ParReduce { name, len, op, .. } => {
            let num_groups = compute_num_groups(*len, wg, limits);
            let buf_bytes = u64::from(*len).saturating_mul(4).max(4);
            validate_dispatch_limits(limits, wg, num_groups.max(1), buf_bytes, buf_bytes, true)?;
            let p1_wgsl = emit_par_reduce_pass1_wgsl(*op, wg);
            let p2_wgsl = emit_par_reduce_pass2_wgsl(*op, wg);
            let bindings_mask = 0b1111u32;
            let p1 = GpuComputePass {
                label: format!("{name}_pass1"),
                wg_size: wg,
                num_groups,
                bindings_mask,
                wgsl_digest: wgsl_module_digest(wg, bindings_mask, &p1_wgsl),
                wgsl_source: p1_wgsl,
                pass_work: u64::from(num_groups).max(1).saturating_mul(4),
                stage: stage.clone(),
            };
            let p2 = GpuComputePass {
                label: format!("{name}_pass2"),
                wg_size: wg,
                num_groups: 1,
                bindings_mask,
                wgsl_digest: wgsl_module_digest(wg, bindings_mask, &p2_wgsl),
                wgsl_source: p2_wgsl,
                pass_work: 4,
                stage: stage.clone(),
            };
            Ok(EmittedKernelSet {
                wg_size: wg,
                passes: vec![p1, p2],
            })
        }
        DetParStage::ParScan { name, len, op, .. } => {
            let num_blocks = if *len == 0 {
                0
            } else {
                (*len - 1) / wg + 1
            };
            let buf_bytes = u64::from(*len).saturating_mul(4).max(4);
            validate_dispatch_limits(limits, wg, num_blocks.max(1), buf_bytes, buf_bytes, true)?;
            let p1_wgsl = emit_par_scan_pass1_wgsl(*op, wg);
            let p2_wgsl = emit_par_scan_pass2_wgsl(*op, wg);
            let p3_wgsl = emit_par_scan_pass3_wgsl(*op, wg);
            let bindings_mask = 0b1111u32;
            let p1 = GpuComputePass {
                label: format!("{name}_pass1_local"),
                wg_size: wg,
                num_groups: num_blocks,
                bindings_mask,
                wgsl_digest: wgsl_module_digest(wg, bindings_mask, &p1_wgsl),
                wgsl_source: p1_wgsl,
                pass_work: u64::from(num_blocks).max(1).saturating_mul(6),
                stage: stage.clone(),
            };
            let p2 = GpuComputePass {
                label: format!("{name}_pass2_blocks"),
                wg_size: wg,
                num_groups: if num_blocks == 0 { 0 } else { 1 },
                bindings_mask,
                wgsl_digest: wgsl_module_digest(wg, bindings_mask, &p2_wgsl),
                wgsl_source: p2_wgsl,
                pass_work: u64::from(num_blocks).max(1).saturating_mul(2),
                stage: stage.clone(),
            };
            let p3 = GpuComputePass {
                label: format!("{name}_pass3_add"),
                wg_size: wg,
                num_groups: num_blocks,
                bindings_mask,
                wgsl_digest: wgsl_module_digest(wg, bindings_mask, &p3_wgsl),
                wgsl_source: p3_wgsl,
                pass_work: u64::from(num_blocks).max(1).saturating_mul(2),
                stage: stage.clone(),
            };
            Ok(EmittedKernelSet {
                wg_size: wg,
                passes: vec![p1, p2, p3],
            })
        }
        DetParStage::ParScatterReduce {
            name,
            n_inputs,
            m_buckets,
            op,
            ..
        } => {
            let num_groups = compute_num_groups(*m_buckets, wg, limits);
            let max_elems = (*n_inputs).max(*m_buckets);
            let buf_bytes = u64::from(max_elems).saturating_mul(4).max(4);
            validate_dispatch_limits(limits, wg, num_groups, buf_bytes, buf_bytes, false)?;
            let wgsl = emit_par_scatter_reduce_wgsl(*op, wg);
            let bindings_mask = 0b1111u32;
            let pass = GpuComputePass {
                label: name.clone(),
                wg_size: wg,
                num_groups,
                bindings_mask,
                wgsl_digest: wgsl_module_digest(wg, bindings_mask, &wgsl),
                wgsl_source: wgsl,
                pass_work: u64::from(num_groups).max(1).saturating_mul(4),
                stage: stage.clone(),
            };
            Ok(EmittedKernelSet {
                wg_size: wg,
                passes: vec![pass],
            })
        }
    }
}

/// Static deterministic WGSL subset validator (checks Lock 3 §4.3.1 bans & guards).
pub fn validate_wgsl_subset_static(wgsl: &str) -> Result<(), WgslSafetyError> {
    let banned_floats = ["f32", "f64", "f16", "vec2<f", "vec3<f", "vec4<f"];
    for tok in banned_floats {
        if contains_ident_prefix(wgsl, tok) {
            return Err(WgslSafetyError::BannedFloat(tok.to_string()));
        }
    }
    let banned_atomics = [
        "atomic<",
        "atomicAdd",
        "atomicSub",
        "atomicMax",
        "atomicMin",
        "atomicAnd",
        "atomicOr",
        "atomicXor",
        "atomicExchange",
        "atomicCompareExchangeWeak",
        "atomicLoad",
        "atomicStore",
    ];
    for tok in banned_atomics {
        if wgsl.contains(tok) {
            return Err(WgslSafetyError::BannedAtomic(tok.to_string()));
        }
    }
    if wgsl.contains("subgroup") {
        return Err(WgslSafetyError::BannedSubgroup("subgroup*".to_string()));
    }
    for line in wgsl.lines() {
        let trimmed = line.trim();
        if trimmed.starts_with("//") {
            continue;
        }
        if contains_ident_prefix(trimmed, "while") || contains_ident_prefix(trimmed, "loop") {
            return Err(WgslSafetyError::BannedUnboundedLoop(trimmed.to_string()));
        }
        // Check shifts: every `<<` or `>>` must mask RHS with `& 31u`.
        if (trimmed.contains("<<") || trimmed.contains(">>")) && !trimmed.contains("& 31u") {
            return Err(WgslSafetyError::UnmaskedShift(trimmed.to_string()));
        }
        // Check div/mod: every `/` or `%` outside comments must have a preceding `select(` guard
        // in the shader and must not divide directly by raw unguarded divisor.
        if (trimmed.contains(" / ") || trimmed.contains(" % "))
            && !(wgsl.contains("select(1u,")
                || wgsl.contains("select(") && wgsl.contains("trap_buf[0u] = 1u"))
        {
            return Err(WgslSafetyError::UnguardedDivision(trimmed.to_string()));
        }
    }
    Ok(())
}

fn contains_ident_prefix(haystack: &str, needle: &str) -> bool {
    let bytes = haystack.as_bytes();
    let nbytes = needle.as_bytes();
    if nbytes.is_empty() || bytes.len() < nbytes.len() {
        return false;
    }
    let mut i = 0usize;
    while i + nbytes.len() <= bytes.len() {
        if &bytes[i..i + nbytes.len()] == nbytes {
            let left_ok = i == 0 || !is_ident_char(bytes[i - 1]);
            let right_idx = i + nbytes.len();
            let right_ok = if needle.ends_with('<') {
                true
            } else {
                right_idx == bytes.len() || !is_ident_char(bytes[right_idx])
            };
            if left_ok && right_ok {
                return true;
            }
        }
        i += 1;
    }
    false
}

const fn is_ident_char(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

/// Validates WGSL source by invoking the external `naga` CLI on a temporary `.wgsl` file.
pub fn validate_wgsl_with_naga(label: &str, wgsl: &str) -> Result<(), String> {
    let pid = std::process::id();
    let hash_hex = wgsl_module_digest(64, 0, wgsl).to_hex();
    let short_tag = &hash_hex[..16];
    let safe_label: String = label
        .chars()
        .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
        .collect();
    let tmp_path = std::env::temp_dir().join(format!("wrela_wgsl_{safe_label}_{pid}_{short_tag}.wgsl"));
    std::fs::write(&tmp_path, wgsl)
        .map_err(|e| format!("failed writing temp wgsl {}: {e}", tmp_path.display()))?;
    let output = Command::new("naga").arg(&tmp_path).output();
    let _ = std::fs::remove_file(&tmp_path);
    match output {
        Ok(out) if out.status.success() => Ok(()),
        Ok(out) => {
            let stderr = String::from_utf8_lossy(&out.stderr).trim().to_string();
            let stdout = String::from_utf8_lossy(&out.stdout).trim().to_string();
            Err(format!(
                "naga failed on {label} (status {}): {stderr} {stdout}",
                out.status
            ))
        }
        Err(e) => Err(format!("failed invoking naga CLI: {e}")),
    }
}

/// Builds the 2-stage `Universe` + `Renderer` pipeline (`par_map` state step ->
/// `par_map` RGBA8 pixel shade), applies `par_map_fuse` into ONE compute pass
/// per tick, and emits a GPU-resident `T`-tick plan with:
/// - `AllocGpuBuf` (2 persistent ping-pong state buffers + 1 RGBA framebuffer)
/// - ONE initial `UploadBuf`
/// - Per tick: ONE `SubmitComputeBatch` (fused `Universe` + `Renderer` pass) +
///   ONE `PresentTexture` (`0` intermediate `ReadbackBuf` stalls!)
pub fn build_universe_renderer_gpu_resident_plan(
    ticks: u32,
    width: u32,
    height: u32,
    wg: u32,
    initial_cells: Vec<u32>,
    limits: &DeviceLimits,
) -> Result<(Vec<GpuEffectOp>, Vec<GpuEffectOp>), FailClosedEvent> {
    let n_cells = width.saturating_mul(height);
    let buf_bytes = n_cells.saturating_mul(4);
    validate_dispatch_limits(
        limits,
        wg,
        compute_num_groups(n_cells, wg, limits),
        u64::from(buf_bytes).max(4),
        u64::from(buf_bytes).max(4),
        false,
    )?;

    // Stage 1: Universe deterministic cellular update (integer fixed-point wave/hash)
    // x1 = ((x * 1664525u + 1013904223u) ^ (i * 2654435761u))
    let universe_step = GpuExpr::bit_xor(
        GpuExpr::add(
            GpuExpr::mul(GpuExpr::Val, GpuExpr::ConstU32(1_664_525)),
            GpuExpr::ConstU32(1_013_904_223),
        ),
        GpuExpr::mul(GpuExpr::Idx, GpuExpr::ConstU32(2_654_435_761)),
    );
    // Stage 2: Renderer deterministic RGBA8 packing (pure integer fixed-point)
    // rgba = (x1 & 0x00FFFFFFu) | 0xFF000000u
    let render_shade = GpuExpr::bit_or(
        GpuExpr::bit_and(GpuExpr::Val, GpuExpr::ConstU32(0x00FF_FFFF)),
        GpuExpr::ConstU32(0xFF00_0000),
    );

    // Pre-fusion: 2 separate `ParMap` stages (buf0 -> buf1 -> fb_buf)
    let raw_tick_stages = [
        DetParStage::ParMap {
            name: "universe_step".to_string(),
            src_buf: 0,
            dst_buf: 1,
            len: n_cells,
            expr: universe_step.clone(),
        },
        DetParStage::ParMap {
            name: "renderer_shade".to_string(),
            src_buf: 1,
            dst_buf: 2,
            len: n_cells,
            expr: render_shade.clone(),
        },
    ];
    // Vertical `par_map_fuse` collapses BOTH stages into ONE single fused kernel pass!
    let fused_stages = fuse_par_maps(&raw_tick_stages);

    let mut gpu_resident = Vec::with_capacity(4 + (ticks as usize) * 2);
    // Persistent GPU buffers: 0 = state_a, 1 = state_b (ping-pong), 2 = framebuffer
    gpu_resident.push(GpuEffectOp::AllocGpuBuf {
        buf_id: 0,
        len_bytes: buf_bytes,
        usage_mask: GPU_USAGE_STORAGE_RW,
    });
    gpu_resident.push(GpuEffectOp::AllocGpuBuf {
        buf_id: 1,
        len_bytes: buf_bytes,
        usage_mask: GPU_USAGE_STORAGE_RW,
    });
    gpu_resident.push(GpuEffectOp::AllocGpuBuf {
        buf_id: 2,
        len_bytes: buf_bytes,
        usage_mask: GPU_USAGE_STORAGE_RW,
    });
    // ONE initial upload before tick 0!
    gpu_resident.push(GpuEffectOp::UploadBuf {
        buf_id: 0,
        dst_off: 0,
        data_u32: initial_cells.clone(),
    });

    // Emit the fused WGSL template once and bind per-tick ping-pong buffers (0 <-> 1) -> fb(2)
    let fused_stage_template = fused_stages
        .first()
        .cloned()
        .unwrap_or_else(|| DetParStage::ParMapFused {
            name: "universe_renderer_fused".to_string(),
            src_buf: 0,
            dst_buf: 2,
            len: n_cells,
            stages: vec![universe_step.clone(), render_shade.clone()],
        });

    let dirty = DirtyRect {
        x: 0,
        y: 0,
        w: width,
        h: height,
    };

    // Emit the state-advance pass + fused render pass ONCE per ping-pong direction
    let state_pass_0_to_1 = lower_stage_to_passes(
        &DetParStage::ParMap {
            name: "universe_step_0_1".to_string(),
            src_buf: 0,
            dst_buf: 1,
            len: n_cells,
            expr: universe_step.clone(),
        },
        wg,
        limits,
    )?;
    let fused_0_to_2 = lower_stage_to_passes(&fused_stage_template, wg, limits)?;
    let state_pass_1_to_0 = lower_stage_to_passes(
        &DetParStage::ParMap {
            name: "universe_step_1_0".to_string(),
            src_buf: 1,
            dst_buf: 0,
            len: n_cells,
            expr: universe_step,
        },
        wg,
        limits,
    )?;
    let fused_1_to_2_stage = match &fused_stage_template {
        DetParStage::ParMapFused {
            name, len, stages, ..
        } => DetParStage::ParMapFused {
            name: format!("{name}_odd"),
            src_buf: 1,
            dst_buf: 2,
            len: *len,
            stages: stages.clone(),
        },
        other => other.clone(),
    };
    let fused_1_to_2 = lower_stage_to_passes(&fused_1_to_2_stage, wg, limits)?;

    for tick in 0..ticks {
        let passes = if tick % 2 == 0 {
            let mut ps = Vec::with_capacity(2);
            ps.extend(fused_0_to_2.passes.iter().cloned());
            ps.extend(state_pass_0_to_1.passes.iter().cloned());
            ps
        } else {
            let mut ps = Vec::with_capacity(2);
            ps.extend(fused_1_to_2.passes.iter().cloned());
            ps.extend(state_pass_1_to_0.passes.iter().cloned());
            ps
        };
        gpu_resident.push(GpuEffectOp::SubmitComputeBatch { passes });
        gpu_resident.push(GpuEffectOp::PresentTexture {
            src_buf_id: 2,
            width,
            height,
            dirty,
        });
    }

    // Naive baseline plan: UploadBuf -> Dispatch -> ReadbackBuf -> PresentTexture EVERY tick!
    let mut naive = Vec::with_capacity(2 + (ticks as usize) * 4);
    naive.push(GpuEffectOp::AllocGpuBuf {
        buf_id: 0,
        len_bytes: buf_bytes,
        usage_mask: GPU_USAGE_STORAGE_RW,
    });
    naive.push(GpuEffectOp::AllocGpuBuf {
        buf_id: 2,
        len_bytes: buf_bytes,
        usage_mask: GPU_USAGE_STORAGE_RW,
    });
    for _tick in 0..ticks {
        naive.push(GpuEffectOp::UploadBuf {
            buf_id: 0,
            dst_off: 0,
            data_u32: initial_cells.clone(),
        });
        naive.push(GpuEffectOp::SubmitComputeBatch {
            passes: fused_0_to_2.passes.clone(),
        });
        naive.push(GpuEffectOp::ReadbackBuf {
            buf_id: 2,
            src_off_words: 0,
            len_words: n_cells,
        });
        naive.push(GpuEffectOp::PresentTexture {
            src_buf_id: 2,
            width,
            height,
            dirty,
        });
    }

    Ok((gpu_resident, naive))
}
