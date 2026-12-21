use std::fmt;

use holw_sdk::detwasm::{eval_module_bytes, parse_det_wasm, Val, VmOutcome};
use wrela_ir::MachineIr;

use crate::abi::LowerError;
use crate::wasm_mem::WasmMemBuilder;

pub const Q16_ONE: i32 = 1 << 16;
pub const UNIVERSE_MAX_PARTICLES: u32 = 256;

const OUT_X_BASE: i32 = 0x8000;
const OUT_V_BASE: i32 = 0x9000;
const AOS_BASE: i32 = 0xA000;

const FNV_OFFSET_BASIS: u32 = 0x811c_9dc5;
const FNV_PRIME: u32 = 0x0100_0193;

/// Deterministic 16.16 signed fixed-point multiply: `((a as i64 * b as i64) >> 16) as i32`.
#[inline]
pub fn q16_mul(a: i32, b: i32) -> i32 {
    ((i64::from(a) * i64::from(b)) >> 16) as i32
}

/// Pure 32-bit exact decomposition of `q16_mul` (bit-identical for all `2^64` `(a, b)` pairs).
#[inline]
pub fn q16_mul_i32_exact(a: i32, b: i32) -> i32 {
    let ah = a >> 16;
    let al = (a as u32) & 0xffff;
    let bh = b >> 16;
    let bl = (b as u32) & 0xffff;
    let p_hh = (ah.wrapping_mul(bh) as u32) << 16;
    let p_hl = (ah as u32).wrapping_mul(bl);
    let p_lh = al.wrapping_mul(bh as u32);
    let p_ll = al.wrapping_mul(bl) >> 16;
    p_hh.wrapping_add(p_hl)
        .wrapping_add(p_lh)
        .wrapping_add(p_ll) as i32
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UniversePlanKind {
    AosTwoPass,
    FusedSoa,
    ApproxSymplectic,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompiledUniversePlan {
    pub name: String,
    pub plan_kind: UniversePlanKind,
    pub wasm: Vec<u8>,
    pub code_size: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UniverseTrace {
    pub init_x: Vec<i32>,
    pub init_v: Vec<i32>,
    pub ticks: Vec<(i32, i32)>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UniverseRunResult {
    pub final_x: Vec<i32>,
    pub final_v: Vec<i32>,
    pub digest: u32,
    pub fuel_used: u64,
    pub code_size: usize,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct UniverseAccuracyContract {
    pub name: &'static str,
    pub max_pos_error_q16: u32,
    pub max_vel_error_q16: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UniverseValidationReport {
    pub plan_name: String,
    pub plan_kind: UniversePlanKind,
    pub max_pos_error_q16: u32,
    pub max_vel_error_q16: u32,
    pub fuel_used: u64,
    pub code_size: usize,
    pub exact_match: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum UniverseValidationError {
    Lower(LowerError),
    AccuracyContractViolated {
        plan_name: String,
        max_pos_error_q16: u32,
        max_vel_error_q16: u32,
        allowed_pos_error_q16: u32,
        allowed_vel_error_q16: u32,
        has_explicit_contract: bool,
    },
}

impl fmt::Display for UniverseValidationError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Lower(e) => write!(f, "{e}"),
            Self::AccuracyContractViolated {
                plan_name,
                max_pos_error_q16,
                max_vel_error_q16,
                allowed_pos_error_q16,
                allowed_vel_error_q16,
                has_explicit_contract,
            } => write!(
                f,
                "plan `{plan_name}` violated accuracy contract (explicit={has_explicit_contract}): pos_err={max_pos_error_q16} (limit={allowed_pos_error_q16}), vel_err={max_vel_error_q16} (limit={allowed_vel_error_q16})"
            ),
        }
    }
}

impl std::error::Error for UniverseValidationError {}

impl From<LowerError> for UniverseValidationError {
    fn from(e: LowerError) -> Self {
        Self::Lower(e)
    }
}

pub fn encode_universe_trace(trace: &UniverseTrace) -> Vec<u8> {
    assert_eq!(trace.init_x.len(), trace.init_v.len());
    let n = trace.init_x.len() as u32;
    let t = trace.ticks.len() as u32;
    let mut buf = Vec::with_capacity(8 + (n as usize) * 8 + (t as usize) * 8);
    buf.extend_from_slice(&n.to_le_bytes());
    buf.extend_from_slice(&t.to_le_bytes());
    for &x in &trace.init_x {
        buf.extend_from_slice(&x.to_le_bytes());
    }
    for &v in &trace.init_v {
        buf.extend_from_slice(&v.to_le_bytes());
    }
    for &(a, dt) in &trace.ticks {
        buf.extend_from_slice(&a.to_le_bytes());
        buf.extend_from_slice(&dt.to_le_bytes());
    }
    buf
}

fn digest_universe_state(xs: &[i32], vs: &[i32]) -> u32 {
    let mut hash = FNV_OFFSET_BASIS;
    for (&x, &v) in xs.iter().zip(vs.iter()) {
        hash = (hash ^ (x as u32)).wrapping_mul(FNV_PRIME);
        hash = (hash ^ (v as u32)).wrapping_mul(FNV_PRIME);
    }
    hash
}

/// Exact explicit-Euler reference model (`next x = x + v * dt; next v = v + a * dt`).
pub fn eval_universe_reference(trace: &UniverseTrace) -> (Vec<i32>, Vec<i32>, u32) {
    assert_eq!(trace.init_x.len(), trace.init_v.len());
    let mut xs = trace.init_x.clone();
    let mut vs = trace.init_v.clone();
    for &(a, dt) in &trace.ticks {
        let dv = q16_mul(a, dt);
        for i in 0..xs.len() {
            let old_v = vs[i];
            xs[i] = xs[i].wrapping_add(q16_mul(old_v, dt));
            vs[i] = old_v.wrapping_add(dv);
        }
    }
    let digest = digest_universe_state(&xs, &vs);
    (xs, vs, digest)
}

fn validate_universe_ir(ir: &MachineIr) -> Result<(), LowerError> {
    if !ir.state_fields.iter().any(|f| f.name == "x")
        || !ir.state_fields.iter().any(|f| f.name == "v")
    {
        return Err(LowerError::new(
            "Universe lowering requires state fields `x` and `v`",
        ));
    }
    if !ir.events.iter().any(|e| e.name == "tick" && e.params.len() == 2) {
        return Err(LowerError::new("Universe lowering requires `tick(a, dt)`"));
    }
    Ok(())
}

/// Emits exact `q16_mul(a, b)` given `a_loc` and pre-split `bh_loc = b >>s 16`, `bl_loc = b & 0xffff`.
fn emit_q16_mul_with_split_b(
    b: &mut WasmMemBuilder,
    a_loc: u32,
    bh_loc: u32,
    bl_loc: u32,
    ah_loc: u32,
    al_loc: u32,
) {
    b.local_get(a_loc).i32_const(16).i32_shr_s().local_set(ah_loc);
    b.local_get(a_loc)
        .i32_const(0xffff)
        .i32_and()
        .local_set(al_loc);
    // ((ah * bh) << 16) + (ah * bl) + (al * bh) + ((al * bl) >>> 16)
    b.local_get(ah_loc)
        .local_get(bh_loc)
        .i32_mul()
        .i32_const(16)
        .i32_shl()
        .local_get(ah_loc)
        .local_get(bl_loc)
        .i32_mul()
        .i32_add()
        .local_get(al_loc)
        .local_get(bh_loc)
        .i32_mul()
        .i32_add()
        .local_get(al_loc)
        .local_get(bl_loc)
        .i32_mul()
        .i32_const(16)
        .i32_shr_u()
        .i32_add();
}

/// Emits full un-hoisted `q16_mul(a, b)` splitting both `a` and `b`.
fn emit_q16_mul_full(
    b: &mut WasmMemBuilder,
    a_loc: u32,
    b_loc: u32,
    ah_loc: u32,
    al_loc: u32,
    bh_loc: u32,
    bl_loc: u32,
) {
    b.local_get(b_loc).i32_const(16).i32_shr_s().local_set(bh_loc);
    b.local_get(b_loc)
        .i32_const(0xffff)
        .i32_and()
        .local_set(bl_loc);
    emit_q16_mul_with_split_b(b, a_loc, bh_loc, bl_loc, ah_loc, al_loc);
}

fn emit_universe_digest(
    b: &mut WasmMemBuilder,
    byte_len_loc: u32,
    off_loc: u32,
    hash_loc: u32,
) {
    b.i32_const(FNV_OFFSET_BASIS as i32).local_set(hash_loc);
    b.i32_const(0).local_set(off_loc);
    b.block_void().loop_void();
    b.local_get(off_loc).local_get(byte_len_loc).i32_ge_u().br_if(1);
    b.local_get(hash_loc)
        .local_get(off_loc)
        .i32_load(2, OUT_X_BASE as u32)
        .i32_xor()
        .i32_const(FNV_PRIME as i32)
        .i32_mul()
        .local_get(off_loc)
        .i32_load(2, OUT_V_BASE as u32)
        .i32_xor()
        .i32_const(FNV_PRIME as i32)
        .i32_mul()
        .local_set(hash_loc);
    b.local_get(off_loc).i32_const(4).i32_add().local_set(off_loc);
    b.br(0);
    b.end().end();
}

/// Baseline plan: AoS layout `[x0, v0, x1, v1, ...]` with two separate passes per tick
/// (Pass 1 updates `x` using old `v`; Pass 2 updates `v` using `a * dt`).
pub fn lower_universe_aos(ir: &MachineIr) -> Result<CompiledUniversePlan, LowerError> {
    validate_universe_ir(ir)?;
    let mut b = WasmMemBuilder::new("check", 2, 1, Some(1));
    // Params: 0=ptr, 1=len
    // Locals:
    //  2=n, 3=t, 4=n_bytes (4*n), 5=tick_ptr, 6=tick_i
    //  7=i, 8=a, 9=dt, 10=addr, 11=old_v, 12=ah, 13=al, 14=bh, 15=bl, 16=hash
    b.local_i32s(15);

    b.i32_const(0).i32_load(2, 0).local_set(2);
    b.i32_const(4).i32_load(2, 0).local_set(3);
    b.local_get(2).i32_const(2).i32_shl().local_set(4);

    // Pack init_x and init_v into AoS [x0, v0, x1, v1, ...] at AOS_BASE.
    b.i32_const(0).local_set(7);
    b.block_void().loop_void();
    b.local_get(7).local_get(2).i32_ge_u().br_if(1);
    b.i32_const(AOS_BASE)
        .local_get(7)
        .i32_const(3)
        .i32_shl()
        .i32_add()
        .local_set(10);
    // AoS[i].x = init_x[i] at 8 + i*4
    b.local_get(10)
        .local_get(7)
        .i32_const(2)
        .i32_shl()
        .i32_load(2, 8)
        .i32_store(2, 0);
    // AoS[i].v = init_v[i] at 8 + n_bytes + i*4
    b.local_get(10)
        .local_get(4)
        .local_get(7)
        .i32_const(2)
        .i32_shl()
        .i32_add()
        .i32_load(2, 8)
        .i32_store(2, 4);
    b.local_get(7).i32_const(1).i32_add().local_set(7);
    b.br(0);
    b.end().end();

    // tick_ptr = 8 + 8*n
    b.i32_const(8)
        .local_get(4)
        .i32_const(1)
        .i32_shl()
        .i32_add()
        .local_set(5);
    b.i32_const(0).local_set(6);

    b.block_void().loop_void();
    b.local_get(6).local_get(3).i32_ge_u().br_if(1);
    b.local_get(5).i32_load(2, 0).local_set(8);
    b.local_get(5).i32_load(2, 4).local_set(9);
    b.local_get(5).i32_const(8).i32_add().local_set(5);

    // Pass 1: update positions x[i] = x[i] + q16_mul(v[i], dt) reading OLD velocities.
    b.i32_const(0).local_set(7);
    b.block_void().loop_void();
    b.local_get(7).local_get(2).i32_ge_u().br_if(1);
    b.i32_const(AOS_BASE)
        .local_get(7)
        .i32_const(3)
        .i32_shl()
        .i32_add()
        .local_tee(10);
    b.i32_load(2, 4).local_set(11);
    b.local_get(10);
    b.local_get(10).i32_load(2, 0);
    emit_q16_mul_full(&mut b, 11, 9, 12, 13, 14, 15);
    b.i32_add().i32_store(2, 0);
    b.local_get(7).i32_const(1).i32_add().local_set(7);
    b.br(0);
    b.end().end();

    // Pass 2: update velocities v[i] = v[i] + q16_mul(a, dt).
    b.i32_const(0).local_set(7);
    b.block_void().loop_void();
    b.local_get(7).local_get(2).i32_ge_u().br_if(1);
    b.i32_const(AOS_BASE)
        .local_get(7)
        .i32_const(3)
        .i32_shl()
        .i32_add()
        .local_tee(10);
    b.local_get(10).i32_load(2, 4);
    emit_q16_mul_full(&mut b, 8, 9, 12, 13, 14, 15);
    b.i32_add().i32_store(2, 4);
    b.local_get(7).i32_const(1).i32_add().local_set(7);
    b.br(0);
    b.end().end();

    b.local_get(6).i32_const(1).i32_add().local_set(6);
    b.br(0);
    b.end().end();

    // Scatter AoS back into canonical OUT_X_BASE and OUT_V_BASE.
    b.i32_const(0).local_set(7);
    b.block_void().loop_void();
    b.local_get(7).local_get(2).i32_ge_u().br_if(1);
    b.i32_const(AOS_BASE)
        .local_get(7)
        .i32_const(3)
        .i32_shl()
        .i32_add()
        .local_set(10);
    b.local_get(7)
        .i32_const(2)
        .i32_shl()
        .local_get(10)
        .i32_load(2, 0)
        .i32_store(2, OUT_X_BASE as u32);
    b.local_get(7)
        .i32_const(2)
        .i32_shl()
        .local_get(10)
        .i32_load(2, 4)
        .i32_store(2, OUT_V_BASE as u32);
    b.local_get(7).i32_const(1).i32_add().local_set(7);
    b.br(0);
    b.end().end();

    emit_universe_digest(&mut b, 4, 7, 16);
    b.local_get(16);

    let wasm = b
        .finish_mem_verified()
        .map_err(|e| LowerError::new(format!("universe aos wasm failed: {e:?}")))?;
    let code_size = wasm.len();
    Ok(CompiledUniversePlan {
        name: "universe_aos_two_pass".to_owned(),
        plan_kind: UniversePlanKind::AosTwoPass,
        wasm,
        code_size,
    })
}

fn lower_universe_soa_common(
    ir: &MachineIr,
    symplectic_approx: bool,
) -> Result<CompiledUniversePlan, LowerError> {
    validate_universe_ir(ir)?;
    let mut b = WasmMemBuilder::new("check", 2, 1, Some(1));
    // Params: 0=ptr, 1=len
    // Locals:
    //  2=n, 3=t, 4=n_bytes (4*n), 5=tick_ptr, 6=tick_i
    //  7=off, 8=a, 9=dt, 10=dv, 11=old_or_new_v, 12=ah, 13=al, 14=dt_h, 15=dt_l, 16=hash
    b.local_i32s(15);

    b.i32_const(0).i32_load(2, 0).local_set(2);
    b.i32_const(4).i32_load(2, 0).local_set(3);
    b.local_get(2).i32_const(2).i32_shl().local_set(4);

    // Bulk copy init_x -> OUT_X_BASE and init_v -> OUT_V_BASE via memory.copy!
    b.i32_const(OUT_X_BASE)
        .i32_const(8)
        .local_get(4)
        .memory_copy();
    b.i32_const(OUT_V_BASE)
        .i32_const(8)
        .local_get(4)
        .i32_add()
        .local_get(4)
        .memory_copy();

    // tick_ptr = 8 + 2 * n_bytes
    b.i32_const(8)
        .local_get(4)
        .i32_const(1)
        .i32_shl()
        .i32_add()
        .local_set(5);
    b.i32_const(0).local_set(6);

    b.block_void().loop_void();
    b.local_get(6).local_get(3).i32_ge_u().br_if(1);
    b.local_get(5).i32_load(2, 0).local_set(8);
    b.local_get(5).i32_load(2, 4).local_set(9);
    b.local_get(5).i32_const(8).i32_add().local_set(5);

    // Loop-invariant hoisting: split dt once and compute dv = q16_mul(a, dt) once per tick!
    b.local_get(9).i32_const(16).i32_shr_s().local_set(14);
    b.local_get(9)
        .i32_const(0xffff)
        .i32_and()
        .local_set(15);
    emit_q16_mul_with_split_b(&mut b, 8, 14, 15, 12, 13);
    b.local_set(10);

    // Single fused SoA loop over off = 0, 4, ..., n_bytes - 4.
    b.i32_const(0).local_set(7);
    b.block_void().loop_void();
    b.local_get(7).local_get(4).i32_ge_u().br_if(1);

    if !symplectic_approx {
        // Exact fused Euler: load OLD v, compute new_x = x + q16_mul(old_v, dt), then store new_v = old_v + dv!
        b.local_get(7)
            .i32_load(2, OUT_V_BASE as u32)
            .local_set(11);
        b.local_get(7);
        b.local_get(7).i32_load(2, OUT_X_BASE as u32);
        emit_q16_mul_with_split_b(&mut b, 11, 14, 15, 12, 13);
        b.i32_add().i32_store(2, OUT_X_BASE as u32);
        b.local_get(7)
            .local_get(11)
            .local_get(10)
            .i32_add()
            .i32_store(2, OUT_V_BASE as u32);
    } else {
        // Approximate semi-implicit/symplectic Euler: updates v FIRST, then uses NEW v for x!
        b.local_get(7)
            .i32_load(2, OUT_V_BASE as u32)
            .local_get(10)
            .i32_add()
            .local_tee(11);
        b.local_get(7).local_get(11).i32_store(2, OUT_V_BASE as u32);
        b.drop_val();
        b.local_get(7);
        b.local_get(7).i32_load(2, OUT_X_BASE as u32);
        emit_q16_mul_with_split_b(&mut b, 11, 14, 15, 12, 13);
        b.i32_add().i32_store(2, OUT_X_BASE as u32);
    }

    b.local_get(7).i32_const(4).i32_add().local_set(7);
    b.br(0);
    b.end().end();

    b.local_get(6).i32_const(1).i32_add().local_set(6);
    b.br(0);
    b.end().end();

    emit_universe_digest(&mut b, 4, 7, 16);
    b.local_get(16);

    let wasm = b
        .finish_mem_verified()
        .map_err(|e| LowerError::new(format!("universe soa wasm failed: {e:?}")))?;
    let code_size = wasm.len();
    Ok(CompiledUniversePlan {
        name: if symplectic_approx {
            "universe_approx_symplectic".to_owned()
        } else {
            "universe_fused_soa".to_owned()
        },
        plan_kind: if symplectic_approx {
            UniversePlanKind::ApproxSymplectic
        } else {
            UniversePlanKind::FusedSoa
        },
        wasm,
        code_size,
    })
}

/// Optimized schedule: SoA layout + `memory.copy` bulk init + hoisted `a * dt` + single fused loop
/// reading OLD velocity for `x`. Exact bit-for-bit step equivalence with AoS baseline at lower fuel.
pub fn lower_universe_fused_soa(ir: &MachineIr) -> Result<CompiledUniversePlan, LowerError> {
    lower_universe_soa_common(ir, false)
}

/// Approximate integrator (semi-implicit / symplectic Euler): uses NEW `v` to update `x`, introducing
/// a bounded `O(a * dt^2)` discrepancy that MUST be rejected without an explicit `ε`-accuracy contract.
pub fn lower_universe_approx_symplectic(
    ir: &MachineIr,
) -> Result<CompiledUniversePlan, LowerError> {
    lower_universe_soa_common(ir, true)
}

pub fn run_universe_plan_wasm(
    plan: &CompiledUniversePlan,
    trace: &UniverseTrace,
    fuel: u64,
) -> Result<UniverseRunResult, LowerError> {
    let module = parse_det_wasm(&plan.wasm)
        .map_err(|e| LowerError::new(format!("parse universe wasm failed: {e:?}")))?;
    let input = encode_universe_trace(trace);
    let run = eval_module_bytes(&module, &input, fuel);
    let digest = match run.outcome {
        VmOutcome::Ok(Some(Val::I32(v))) => v,
        other => {
            return Err(LowerError::new(format!(
                "universe plan `{}` trapped or returned unexpected outcome: {other:?} (fuel_used={})",
                plan.name, run.fuel_used
            )));
        }
    };

    let n = trace.init_x.len();
    let mut final_x = Vec::with_capacity(n);
    let mut final_v = Vec::with_capacity(n);
    for i in 0..n {
        let xo = OUT_X_BASE as usize + i * 4;
        let vo = OUT_V_BASE as usize + i * 4;
        final_x.push(i32::from_le_bytes(run.memory[xo..xo + 4].try_into().unwrap()));
        final_v.push(i32::from_le_bytes(run.memory[vo..vo + 4].try_into().unwrap()));
    }

    Ok(UniverseRunResult {
        final_x,
        final_v,
        digest,
        fuel_used: run.fuel_used,
        code_size: plan.code_size,
    })
}

/// Validates a `Universe` plan against the exact reference `Q16` model and an optional explicit
/// `ε`-accuracy contract. When `contract` is `None`, exact step equivalence (`ε = 0`) is enforced.
pub fn validate_universe_plan(
    plan: &CompiledUniversePlan,
    trace: &UniverseTrace,
    contract: Option<&UniverseAccuracyContract>,
    fuel: u64,
) -> Result<UniverseValidationReport, UniverseValidationError> {
    let (ref_x, ref_v, ref_digest) = eval_universe_reference(trace);
    let actual = run_universe_plan_wasm(plan, trace, fuel)?;

    let mut max_pos_err = 0u32;
    let mut max_vel_err = 0u32;
    for i in 0..ref_x.len() {
        let pe = i64::from(actual.final_x[i]).abs_diff(i64::from(ref_x[i]));
        let ve = i64::from(actual.final_v[i]).abs_diff(i64::from(ref_v[i]));
        max_pos_err = max_pos_err.max(pe.min(u64::from(u32::MAX)) as u32);
        max_vel_err = max_vel_err.max(ve.min(u64::from(u32::MAX)) as u32);
    }

    let (allowed_pos, allowed_vel) = match contract {
        Some(c) => (c.max_pos_error_q16, c.max_vel_error_q16),
        None => (0, 0),
    };
    let exact_match = max_pos_err == 0 && max_vel_err == 0 && actual.digest == ref_digest;

    if max_pos_err > allowed_pos
        || max_vel_err > allowed_vel
        || (allowed_pos == 0 && allowed_vel == 0 && !exact_match)
    {
        return Err(UniverseValidationError::AccuracyContractViolated {
            plan_name: plan.name.clone(),
            max_pos_error_q16: max_pos_err,
            max_vel_error_q16: max_vel_err,
            allowed_pos_error_q16: allowed_pos,
            allowed_vel_error_q16: allowed_vel,
            has_explicit_contract: contract.is_some(),
        });
    }

    Ok(UniverseValidationReport {
        plan_name: plan.name.clone(),
        plan_kind: plan.plan_kind,
        max_pos_error_q16: max_pos_err,
        max_vel_error_q16: max_vel_err,
        fuel_used: actual.fuel_used,
        code_size: actual.code_size,
        exact_match,
    })
}

/// Deterministic 32-particle x 24-tick benchmark trace in `Q16`.
pub fn particle_batch_trace() -> UniverseTrace {
    let n = 32usize;
    let mut init_x = Vec::with_capacity(n);
    let mut init_v = Vec::with_capacity(n);
    for i in 0..n {
        let sign = if i % 2 == 0 { 1 } else { -1 };
        init_x.push(sign * ((i as i32 + 1) * 4096));
        init_v.push(-sign * ((i as i32 + 2) * 1024));
    }
    let mut ticks = Vec::with_capacity(24);
    for t in 0..24i32 {
        let a = if t % 3 == 0 {
            32_768 // +0.5
        } else if t % 3 == 1 {
            -16_384 // -0.25
        } else {
            8_192 // +0.125
        };
        let dt = 2_048; // 1/32 = 0.03125
        ticks.push((a, dt));
    }
    UniverseTrace {
        init_x,
        init_v,
        ticks,
    }
}
