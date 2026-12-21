//! Deterministic Wasm Las Vegas certifying-fallback wrapper emitter, workload,
//! guarded trap-safe lowering, baseline comparison, and end-to-end verification (PR-34).
//!
//! Emits ONE self-contained narrow DetWasm module implementing:
//! ```text
//! let (fast_ok, y) = guarded_P_fast(x);
//! if fast_ok && D(x, y) { y } else { P_verified(x) }
//! ```
//! where `guarded_P_fast` instruments untrusted fast candidates with checked
//! division (`den == 0`), explicit trap guards, and bounded fast-path step
//! budgets so any fault or bad output deterministically routes to `P_verified(x)`
//! without trapping or exceeding the worst-case fallback fuel cap.

use archive_policy::{score_module_bytes, CostModel, LasVegasComponentCosts};
use holw_sdk::detwasm::{eval_module_bytes, parse_det_wasm, Val, VmOutcome};
use holw_sdk::WasmBuilder;

/// Default 64-input `isqrt` benchmark workload spanning `[0, 65_535]`,
/// covering small edge cases, perfect squares, off-by-one boundaries,
/// mid/large inputs, and crafted adversarial trigger points (`144`, `4_096`, `65_535`).
pub const DEFAULT_ISQRT_WORKLOAD: [u32; 64] = [
    0, 1, 2, 3, 4, 8, 9, 15,
    16, 24, 25, 35, 36, 48, 49, 63,
    64, 99, 100, 120, 143, 144, 169, 224,
    225, 255, 256, 399, 400, 529, 784, 1_023,
    1_024, 1_521, 2_025, 2_500, 3_135, 3_600, 4_095, 4_096,
    5_184, 6_400, 7_921, 9_999, 10_000, 12_345, 14_400, 16_383,
    16_384, 20_000, 22_500, 25_600, 28_900, 32_767, 32_768, 36_100,
    40_000, 44_100, 48_400, 52_900, 57_600, 62_500, 65_025, 65_535,
];

/// Default hard worst-case deployment fuel cap for the 16-bit `isqrt` workload.
pub const DEFAULT_ISQRT_FALLBACK_FUEL_CAP: u64 = 6_200;

/// Crafted adversarial inputs used to trigger buggy/faulting fast-path fallbacks.
pub const CRAFTED_ADVERSARIAL_INPUTS: [u32; 3] = [144, 4_096, 65_535];

/// Reference mathematical `isqrt(x) = floor(sqrt(x))` for all `x < 65_535^2`.
pub fn isqrt_exact_rust(x: u32) -> u32 {
    let mut r = 0u32;
    let mut sq = 0u64;
    while r < 65_535 {
        let next_sq = sq + 2 * u64::from(r) + 1;
        if u64::from(x) < next_sq {
            break;
        }
        sq = next_sq;
        r += 1;
    }
    r
}

/// Reference runtime validator `D(x, y)`: `y < 65_535 && y*y <= x < (y+1)^2`.
pub fn isqrt_validator_rust(x: u32, y: u32) -> bool {
    if y >= 65_535 {
        return false;
    }
    let sq = y.wrapping_mul(y);
    if x < sq {
        return false;
    }
    let y1 = y.wrapping_add(1);
    let next_sq = y1.wrapping_mul(y1);
    x < next_sq
}

/// Untrusted fast-path candidate variants lowered safely inside the Las Vegas wrapper.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FastIsqrtCandidate {
    /// Unrolled 4-step guarded Newton-Raphson with 4-tier shift seed + 1-step polish.
    FastNewton,
    /// Imperfect 2-step Heron heuristic that hits most inputs fast and naturally
    /// relies on validator `D` + fallback `P_verified` for misses.
    FastTwoStepHeuristic,
    /// Deliberately buggy fast candidate returning `bogus_output` on `trigger_inputs`.
    BuggyAdversarial {
        trigger_inputs: Vec<u32>,
        bogus_output: u32,
    },
    /// Deliberately faulting fast candidate attempting a guarded division by zero
    /// on `trigger_inputs`.
    DivByZeroFaulting { trigger_inputs: Vec<u32> },
    /// Deliberately faulting fast candidate hitting a guarded trap/unreachable
    /// fault on `trigger_inputs`.
    ExplicitTrapFaulting { trigger_inputs: Vec<u32> },
    /// Deliberately non-terminating fast candidate spinning past `max_fast_steps`
    /// on `trigger_inputs` (caught deterministically by the step-budget guard).
    RunawayLoopFaulting {
        trigger_inputs: Vec<u32>,
        max_fast_steps: u32,
    },
}

/// Fallback implementation selection (only `VerifiedOddSum` passes proof checking;
/// `BrokenIdentity` is provided for Negative Control 2).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FallbackVariant {
    VerifiedOddSum,
    BrokenIdentity,
}

// Local indices inside the emitted self-contained Las Vegas wrapper module:
const LOC_X: u32 = 0;
const LOC_FAST_OK: u32 = 1;
const LOC_Y: u32 = 2;
const LOC_TMP1: u32 = 3;
const LOC_TMP2: u32 = 4;
const LOC_FB_R: u32 = 5;
const LOC_FB_SQ: u32 = 6;
const LOC_FB_NEXT: u32 = 7;

/// Emit the checked-div Newton step `g = (g + x / g) >> 1` inside the guarded
/// fast block at `exit_depth`. If `g == 0`, sets `fast_ok = 0` and branches out
/// of the fast block deterministically instead of trapping on `DivByZero`.
fn emit_guarded_newton_step(b: &mut WasmBuilder, exit_depth: u32) {
    // if y == 0 { fast_ok = 0; br exit_depth; }
    b.local_get(LOC_Y).i32_eqz().if_void();
    b.i32_const(0).local_set(LOC_FAST_OK).br(exit_depth + 1);
    b.end();
    // y = (y + x / y) >> 1
    b.local_get(LOC_Y)
        .local_get(LOC_X)
        .local_get(LOC_Y)
        .i32_div_u()
        .i32_add()
        .i32_const(1)
        .i32_shr_u()
        .local_set(LOC_Y);
}

/// Emit guarded fast-path seed + `steps` unrolled Newton steps + optional 1-step polish.
fn emit_fast_newton_body(b: &mut WasmBuilder, steps: u32, polish: bool, exit_depth: u32) {
    // if x == 0 { y = 0; br exit_depth; }
    b.local_get(LOC_X).i32_eqz().if_void();
    b.i32_const(0).local_set(LOC_Y).br(exit_depth + 1);
    b.end();

    // 4-tier initial guess g >= 1 (branchy shift estimate, zero loops)
    b.local_get(LOC_X).i32_const(16).i32_lt_u().if_void();
    {
        // g = (x >> 1) + 1
        b.local_get(LOC_X)
            .i32_const(1)
            .i32_shr_u()
            .i32_const(1)
            .i32_add()
            .local_set(LOC_Y);
    }
    b.else_();
    {
        b.local_get(LOC_X).i32_const(256).i32_lt_u().if_void();
        {
            // g = (x >> 4) + 5
            b.local_get(LOC_X)
                .i32_const(4)
                .i32_shr_u()
                .i32_const(5)
                .i32_add()
                .local_set(LOC_Y);
        }
        b.else_();
        {
            b.local_get(LOC_X).i32_const(4_096).i32_lt_u().if_void();
            {
                // g = (x >> 6) + 20
                b.local_get(LOC_X)
                    .i32_const(6)
                    .i32_shr_u()
                    .i32_const(20)
                    .i32_add()
                    .local_set(LOC_Y);
            }
            b.else_();
            {
                b.local_get(LOC_X).i32_const(65_536).i32_lt_u().if_void();
                {
                    // g = (x >> 8) + 80
                    b.local_get(LOC_X)
                        .i32_const(8)
                        .i32_shr_u()
                        .i32_const(80)
                        .i32_add()
                        .local_set(LOC_Y);
                }
                b.else_();
                {
                    // g = (x >> 12) + 256
                    b.local_get(LOC_X)
                        .i32_const(12)
                        .i32_shr_u()
                        .i32_const(256)
                        .i32_add()
                        .local_set(LOC_Y);
                }
                b.end();
            }
            b.end();
        }
        b.end();
    }
    b.end();

    for _ in 0..steps {
        emit_guarded_newton_step(b, exit_depth);
    }

    if polish {
        // if y < 65_535 && x < y * y { y = y - 1 }
        b.local_get(LOC_Y).i32_const(65_535).i32_lt_u().if_void();
        b.local_get(LOC_X)
            .local_get(LOC_Y)
            .local_get(LOC_Y)
            .i32_mul()
            .i32_lt_u()
            .if_void();
        b.local_get(LOC_Y).i32_const(1).i32_sub().local_set(LOC_Y);
        b.end();
        b.end();
    }
}

/// Emit a guarded fast-path check for whether `x` matches any trigger input.
fn emit_if_in_triggers(
    b: &mut WasmBuilder,
    triggers: &[u32],
    on_match: impl FnOnce(&mut WasmBuilder),
) {
    if triggers.is_empty() {
        return;
    }
    b.i32_const(0).local_set(LOC_TMP1);
    for &t in triggers {
        b.local_get(LOC_X)
            .i32_const(t as i32)
            .i32_eq()
            .local_get(LOC_TMP1)
            .i32_or()
            .local_set(LOC_TMP1);
    }
    b.local_get(LOC_TMP1).if_void();
    on_match(b);
    b.end();
}

/// Emit guarded `P_fast(x)` inside a structured `block $fast_exit`.
/// On exit: `LOC_FAST_OK` is `1` iff fast path completed without fault and `LOC_Y` holds candidate `y`.
fn emit_guarded_fast_path(b: &mut WasmBuilder, fast: &FastIsqrtCandidate) {
    b.i32_const(1).local_set(LOC_FAST_OK);
    b.i32_const(0).local_set(LOC_Y);
    b.block_void(); // $fast_exit at depth 0
    match fast {
        FastIsqrtCandidate::FastNewton => {
            emit_fast_newton_body(b, 4, true, 0);
        }
        FastIsqrtCandidate::FastTwoStepHeuristic => {
            emit_fast_newton_body(b, 2, false, 0);
        }
        FastIsqrtCandidate::BuggyAdversarial {
            trigger_inputs,
            bogus_output,
        } => {
            // Run the full fast Newton path first, then corrupt `y` on crafted
            // adversarial inputs so runtime validator `D(x, y)` must reject it
            // and trigger the full combined `P_fast + D + P_verified` fallback path!
            emit_fast_newton_body(b, 4, true, 0);
            emit_if_in_triggers(b, trigger_inputs, |b| {
                b.i32_const(*bogus_output as i32)
                    .local_set(LOC_Y)
                    .br(1); // exit $fast_exit
            });
        }
        FastIsqrtCandidate::DivByZeroFaulting { trigger_inputs } => {
            emit_if_in_triggers(b, trigger_inputs, |b| {
                // Attempt guarded division `x / den` where `den = 0`:
                // checked-div guard catches `den == 0` -> sets `fast_ok = 0` and exits cleanly!
                b.i32_const(0).local_set(LOC_TMP2);
                b.local_get(LOC_TMP2).i32_eqz().if_void();
                b.i32_const(0).local_set(LOC_FAST_OK).br(2); // exit if + trigger-if + $fast_exit
                b.else_();
                b.local_get(LOC_X)
                    .local_get(LOC_TMP2)
                    .i32_div_u()
                    .local_set(LOC_Y)
                    .br(2);
                b.end();
            });
            emit_fast_newton_body(b, 4, true, 0);
        }
        FastIsqrtCandidate::ExplicitTrapFaulting { trigger_inputs } => {
            emit_if_in_triggers(b, trigger_inputs, |b| {
                // Guarded lowering of an explicit `Trap`/`Unreachable` op in untrusted P_fast:
                b.i32_const(0).local_set(LOC_FAST_OK).br(1);
            });
            emit_fast_newton_body(b, 4, true, 0);
        }
        FastIsqrtCandidate::RunawayLoopFaulting {
            trigger_inputs,
            max_fast_steps,
        } => {
            emit_if_in_triggers(b, trigger_inputs, |b| {
                // Guarded lowering of an unbounded loop in untrusted P_fast:
                // step budget `max_fast_steps` bounds worst-case fast-path fuel!
                b.i32_const(*max_fast_steps as i32).local_set(LOC_TMP2);
                b.loop_void();
                b.local_get(LOC_TMP2).i32_eqz().if_void();
                b.i32_const(0).local_set(LOC_FAST_OK).br(3); // exit if + loop + trigger-if + $fast_exit
                b.end();
                b.local_get(LOC_TMP2)
                    .i32_const(1)
                    .i32_sub()
                    .local_set(LOC_TMP2);
                b.br(0); // infinite loop in untrusted P_fast!
                b.end();
            });
            emit_fast_newton_body(b, 4, true, 0);
        }
    }
    b.end(); // end $fast_exit
}

/// Emit the HOL-W-verified short-circuiting runtime validator `D(x, y)` leaving
/// `1` (valid) or `0` (invalid) on the i32 stack, matching `C_ISQRT_VALIDATOR`.
fn emit_isqrt_validator_inline(b: &mut WasmBuilder, x_loc: u32, y_loc: u32, scratch_loc: u32) {
    // if y < 65_535 { if x >= y*y { x < (y+1)*(y+1) } else { 0 } } else { 0 }
    b.local_get(y_loc).i32_const(65_535).i32_lt_u().if_i32();
    {
        b.local_get(x_loc)
            .local_get(y_loc)
            .local_get(y_loc)
            .i32_mul()
            .i32_ge_u()
            .if_i32();
        {
            b.local_get(x_loc)
                .local_get(y_loc)
                .i32_const(1)
                .i32_add()
                .local_tee(scratch_loc)
                .local_get(scratch_loc)
                .i32_mul()
                .i32_lt_u();
        }
        b.else_();
        {
            b.i32_const(0);
        }
        b.end();
    }
    b.else_();
    {
        b.i32_const(0);
    }
    b.end();
}

/// Emit the verified fallback `P_verified(x)` body leaving the `i32` result on the stack.
fn emit_isqrt_fallback_inline(
    b: &mut WasmBuilder,
    variant: FallbackVariant,
    x_loc: u32,
    r_loc: u32,
    sq_loc: u32,
    next_loc: u32,
) {
    match variant {
        FallbackVariant::VerifiedOddSum => {
            b.i32_const(0).local_set(r_loc);
            b.i32_const(0).local_set(sq_loc);
            b.block_void().loop_void();
            b.local_get(r_loc).i32_const(65_535).i32_ge_u().br_if(1);
            b.local_get(x_loc)
                .local_get(sq_loc)
                .local_get(r_loc)
                .i32_add()
                .local_get(r_loc)
                .i32_add()
                .i32_const(1)
                .i32_add()
                .local_tee(next_loc)
                .i32_lt_u()
                .br_if(1);
            b.local_get(next_loc).local_set(sq_loc);
            b.local_get(r_loc).i32_const(1).i32_add().local_set(r_loc);
            b.br(0);
            b.end().end();
            b.local_get(r_loc);
        }
        FallbackVariant::BrokenIdentity => {
            b.local_get(x_loc);
        }
    }
}

/// Emit the standalone verified fallback `P_verified(x)` in narrow DetWasm:
/// incremental odd-sum integer square-root solver.
pub fn emit_isqrt_verified_fallback_wasm() -> Vec<u8> {
    let mut b = WasmBuilder::with_export("check");
    b.local_i32s(3);
    emit_isqrt_fallback_inline(&mut b, FallbackVariant::VerifiedOddSum, 0, 1, 2, 3);
    b.finish_narrow_verified()
        .expect("valid isqrt P_verified narrow wasm")
}

/// Emit a deliberately broken fallback `P_broken(x) = x` (for Negative Control 2).
pub fn emit_isqrt_broken_fallback_wasm() -> Vec<u8> {
    let mut b = WasmBuilder::with_export("check");
    b.local_get(0);
    b.finish_narrow_verified()
        .expect("valid broken fallback narrow wasm")
}

/// Emit standalone runtime validator `D(x, y)` accepting packed `(x_16 | (y_16 << 16))`
/// for exact component fuel measurement in `DetVm`.
pub fn emit_isqrt_validator_standalone_wasm() -> Vec<u8> {
    let mut b = WasmBuilder::with_export("check");
    // local 0 = packed (x_16 | (y_16 << 16))
    // local 1 = x, local 2 = y, local 3 = scratch
    b.local_i32s(3);
    b.local_get(0).i32_const(0xFFFF).i32_and().local_set(1);
    b.local_get(0).i32_const(16).i32_shr_u().local_set(2);
    emit_isqrt_validator_inline(&mut b, 1, 2, 3);
    b.finish_narrow_verified()
        .expect("valid standalone validator narrow wasm")
}

/// Emit standalone guarded `P_fast(x)` returning `(fast_ok << 31) | (y & 0x7FFF_FFFF)`
/// for exact component fuel measurement in `DetVm`.
pub fn emit_isqrt_fast_only_wasm(fast: &FastIsqrtCandidate) -> Vec<u8> {
    let mut b = WasmBuilder::with_export("check");
    b.local_i32s(4);
    emit_guarded_fast_path(&mut b, fast);
    b.local_get(LOC_FAST_OK)
        .i32_const(31)
        .i32_shl()
        .local_get(LOC_Y)
        .i32_const(0x7FFF_FFFF)
        .i32_and()
        .i32_or();
    b.finish_narrow_verified()
        .expect("valid standalone guarded P_fast narrow wasm")
}

/// Emit ONE self-contained deterministic narrow DetWasm module implementing the
/// Las Vegas certifying-fallback wrapper:
/// ```text
/// let (fast_ok, y) = guarded_P_fast(x);
/// if fast_ok && D(x, y) { y } else { P_verified(x) }
/// ```
pub fn emit_las_vegas_isqrt_wrapper_wasm(
    fast: &FastIsqrtCandidate,
    fallback: FallbackVariant,
) -> Vec<u8> {
    let mut b = WasmBuilder::with_export("check");
    b.local_i32s(7); // locals 1..=7

    // 1. Run guarded fast path P_fast(x) -> (LOC_FAST_OK, LOC_Y)
    emit_guarded_fast_path(&mut b, fast);

    // 2. Evaluate `fast_ok && D(x, y)`
    b.local_get(LOC_FAST_OK).if_i32();
    emit_isqrt_validator_inline(&mut b, LOC_X, LOC_Y, LOC_TMP2);
    b.else_();
    b.i32_const(0);
    b.end();

    // 3. Certifying dispatch: accept `y` if validated, else run `P_verified(x)`
    b.if_i32();
    b.local_get(LOC_Y);
    b.else_();
    emit_isqrt_fallback_inline(&mut b, fallback, LOC_X, LOC_FB_R, LOC_FB_SQ, LOC_FB_NEXT);
    b.end();

    b.finish_narrow_verified()
        .expect("valid Las Vegas certifying-fallback narrow wasm")
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WorkloadFuelReport {
    pub input_count: usize,
    pub total_fuel: u64,
    pub avg_fuel_x100: u64,
    pub min_fuel: u64,
    pub worst_case_fuel: u64,
    pub worst_case_input: u32,
    pub code_size_bytes: usize,
    pub total_model_cost: u64,
    pub worst_model_cost: u64,
}

/// Measure an `isqrt` DetWasm module over `workload`, checking exact spec output
/// on every input and verifying exact `DetVm` vs `CostModel` parity.
pub fn measure_isqrt_module_fuel(
    wasm: &[u8],
    workload: &[u32],
    fuel_cap: u64,
    model: &CostModel,
) -> Result<WorkloadFuelReport, String> {
    let det = parse_det_wasm(wasm).map_err(|e| format!("parse_det_wasm: {e:?}"))?;
    let mut total_fuel = 0u64;
    let mut min_fuel = u64::MAX;
    let mut worst_case_fuel = 0u64;
    let mut worst_case_input = 0u32;
    let mut total_model_cost = 0u64;
    let mut worst_model_cost = 0u64;

    for &x in workload {
        let inp = x.to_le_bytes();
        let det_run = eval_module_bytes(&det, &inp, fuel_cap);
        let expected = isqrt_exact_rust(x);
        if det_run.outcome != VmOutcome::Ok(Some(Val::I32(expected))) {
            return Err(format!(
                "wrong outcome for x={x}: expected Ok(I32({expected})), got {:?}",
                det_run.outcome
            ));
        }
        let scored = score_module_bytes(wasm, &inp, fuel_cap, model)
            .map_err(|e| format!("score_module_bytes(x={x}): {e}"))?;
        total_fuel = total_fuel.saturating_add(det_run.fuel_used);
        min_fuel = min_fuel.min(det_run.fuel_used);
        if det_run.fuel_used >= worst_case_fuel {
            worst_case_fuel = det_run.fuel_used;
            worst_case_input = x;
        }
        total_model_cost = total_model_cost.saturating_add(scored.breakdown.total_cost);
        worst_model_cost = worst_model_cost.max(scored.breakdown.total_cost);
    }

    let count = workload.len().max(1) as u64;
    Ok(WorkloadFuelReport {
        input_count: workload.len(),
        total_fuel,
        avg_fuel_x100: total_fuel.saturating_mul(100) / count,
        min_fuel: if workload.is_empty() { 0 } else { min_fuel },
        worst_case_fuel,
        worst_case_input,
        code_size_bytes: wasm.len(),
        total_model_cost,
        worst_model_cost,
    })
}

/// Measure exact `LasVegasComponentCosts` (`P_fast`, `D`, `P_verified`, and
/// single-module wrapper) directly on `DetVm` + `CostModel`.
pub fn measure_las_vegas_components(
    fast: &FastIsqrtCandidate,
    workload: &[u32],
    fuel_cap: u64,
    model: &CostModel,
) -> Result<(LasVegasComponentCosts, u64, WorkloadFuelReport, WorkloadFuelReport), String> {
    let fallback_wasm = emit_isqrt_verified_fallback_wasm();
    let fast_wasm = emit_isqrt_fast_only_wasm(fast);
    let validator_wasm = emit_isqrt_validator_standalone_wasm();
    let wrapper_wasm = emit_las_vegas_isqrt_wrapper_wasm(fast, FallbackVariant::VerifiedOddSum);

    let baseline_report = measure_isqrt_module_fuel(&fallback_wasm, workload, fuel_cap, model)?;
    let wrapper_report = measure_isqrt_module_fuel(&wrapper_wasm, workload, fuel_cap, model)?;

    let fast_det = parse_det_wasm(&fast_wasm).map_err(|e| format!("fast parse: {e:?}"))?;
    let val_det = parse_det_wasm(&validator_wasm).map_err(|e| format!("val parse: {e:?}"))?;

    let mut fast_total = 0u64;
    let mut fast_worst = 0u64;
    let mut val_total = 0u64;
    let mut val_worst = 0u64;
    let mut fallback_hits = 0u64;

    for &x in workload {
        let fr = eval_module_bytes(&fast_det, &x.to_le_bytes(), fuel_cap);
        let fast_word = match fr.outcome {
            VmOutcome::Ok(Some(Val::I32(w))) => w,
            other => return Err(format!("standalone fast failed at x={x}: {other:?}")),
        };
        let fast_ok = (fast_word >> 31) != 0;
        let fast_y = fast_word & 0x7FFF_FFFF;
        // Strip the 8-op standalone packing epilogue when measuring fast component fuel:
        let fast_core_fuel = fr.fuel_used.saturating_sub(8);
        fast_total = fast_total.saturating_add(fast_core_fuel);
        fast_worst = fast_worst.max(fast_core_fuel);

        let packed_xy = (x & 0xFFFF) | ((fast_y.min(0xFFFF)) << 16);
        let vr = eval_module_bytes(&val_det, &packed_xy.to_le_bytes(), fuel_cap);
        let val_core_fuel = vr.fuel_used.saturating_sub(7);
        val_total = val_total.saturating_add(val_core_fuel);
        val_worst = val_worst.max(val_core_fuel);

        if !fast_ok || !isqrt_validator_rust(x, fast_y) {
            fallback_hits += 1;
        }
    }

    let count = workload.len().max(1) as u64;
    let eps_fallback_bps = fallback_hits.saturating_mul(10_000).div_ceil(count);

    let components = LasVegasComponentCosts {
        fast_avg_fuel: fast_total / count,
        fast_worst_fuel: fast_worst,
        validator_avg_fuel: val_total / count,
        validator_worst_fuel: val_worst,
        fallback_avg_fuel: baseline_report.total_fuel / count,
        fallback_worst_fuel: baseline_report.worst_case_fuel,
        wrapper_overhead_fuel: 8,
        observed_wrapper_avg_fuel_x100: wrapper_report.avg_fuel_x100,
        observed_wrapper_worst_fuel: wrapper_report.worst_case_fuel,
        cost_model_name: model.name.clone(),
        workload_breakdown: None,
    };

    Ok((components, eps_fallback_bps, baseline_report, wrapper_report))
}

#[cfg(test)]
mod tests {
    use std::fs;
    use std::path::PathBuf;
    use std::sync::atomic::{AtomicU64, Ordering};
    use std::time::Instant;

    use archive_policy::{
        score_and_verify_las_vegas_wrapper, LasVegasCostConfig, LasVegasProofBundle,
        LasVegasRejection,
    };
    use archive_provers::{
        certify_and_admit_las_vegas_wrapper, expected_fallback_wasm_sound_thm_hash,
        prove_io_table_implements, prove_io_table_spec_def, LasVegasProverError, C_ISQRT_IO_SPEC,
        C_ISQRT_WORKLOAD_DOM,
    };
    use archive_theories::las_vegas::admit_las_vegas_theory;
    use holw_core::core::Core;
    use holw_core::relation::{Relationship, ALLOWED_FOUNDATIONAL_AXIOMS};
    use holw_core::sha256::to_hex;

    use super::*;

    static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

    fn fresh_tmp_cas_dir(tag: &str) -> PathBuf {
        let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "wrela_pr34_las_vegas_{tag}_{}_{}",
            std::process::id(),
            id
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create temp cas dir");
        dir
    }

    #[test]
    fn baseline_p_verified_isqrt_measurement() {
        let wasm = emit_isqrt_verified_fallback_wasm();
        let unit = measure_isqrt_module_fuel(
            &wasm,
            &DEFAULT_ISQRT_WORKLOAD,
            10_000,
            &CostModel::unit_fuel(),
        )
        .expect("baseline unit_fuel measurement");
        let x86 = measure_isqrt_module_fuel(
            &wasm,
            &DEFAULT_ISQRT_WORKLOAD,
            10_000,
            &CostModel::throughput_x86(),
        )
        .expect("baseline throughput_x86 measurement");
        println!(
            "BASELINE P_verified (64 inputs): size={}B | total_fuel={} | avg_fuel={:.2} | min_fuel={} | worst_fuel={} (at x={}) | throughput_x86_avg={:.2} worst={}",
            unit.code_size_bytes,
            unit.total_fuel,
            unit.avg_fuel_x100 as f64 / 100.0,
            unit.min_fuel,
            unit.worst_case_fuel,
            unit.worst_case_input,
            x86.total_model_cost as f64 / x86.input_count as f64,
            x86.worst_model_cost,
        );
        assert!(unit.avg_fuel_x100 >= 100_000);
    }

    #[test]
    fn positive_unproved_fast_newton_ships_verified_and_beats_baseline_over_2x() {
        let fast = FastIsqrtCandidate::FastNewton;
        let fallback_wasm = emit_isqrt_verified_fallback_wasm();
        let wrapper_wasm =
            emit_las_vegas_isqrt_wrapper_wasm(&fast, FallbackVariant::VerifiedOddSum);

        // Exhaustive functional check across ALL 65,536 values of `[0, 65_535]`!
        let det = parse_det_wasm(&wrapper_wasm).expect("parse wrapper");
        let mut max_all_65536_fuel = 0u64;
        for x in 0u32..=65_535u32 {
            let run = eval_module_bytes(&det, &x.to_le_bytes(), DEFAULT_ISQRT_FALLBACK_FUEL_CAP);
            let expected = isqrt_exact_rust(x);
            assert_eq!(
                run.outcome,
                VmOutcome::Ok(Some(Val::I32(expected))),
                "exact isqrt mismatch at x={x}"
            );
            max_all_65536_fuel = max_all_65536_fuel.max(run.fuel_used);
        }

        let (components, eps_bps, baseline, wrapper) = measure_las_vegas_components(
            &fast,
            &DEFAULT_ISQRT_WORKLOAD,
            DEFAULT_ISQRT_FALLBACK_FUEL_CAP,
            &CostModel::unit_fuel(),
        )
        .expect("measure components");

        let mut core = Core::in_memory();
        let cfg = LasVegasCostConfig::strict(eps_bps, DEFAULT_ISQRT_FALLBACK_FUEL_CAP);
        let baseline_avg_x10000 = u128::from(baseline.avg_fuel_x100) * 100;

        let admitted = certify_and_admit_las_vegas_wrapper(
            &mut core,
            &fallback_wasm,
            &wrapper_wasm,
            &DEFAULT_ISQRT_WORKLOAD,
            &cfg,
            components,
            baseline_avg_x10000,
            C_ISQRT_IO_SPEC,
            C_ISQRT_WORKLOAD_DOM,
        )
        .expect("certify and admit Las Vegas FastNewton wrapper");

        let speedup = baseline.avg_fuel_x100 as f64 / wrapper.avg_fuel_x100 as f64;
        println!(
            "POSITIVE FastNewton LV_WRAP: size={}B | baseline_avg={:.2} | wrapper_avg={:.2} | speedup={:.2}x | expected_fuel={:.2} | worst_case_fuel={} <= cap={} | all_65536_max_fuel={} | eps_bps={}",
            wrapper.code_size_bytes,
            baseline.avg_fuel_x100 as f64 / 100.0,
            wrapper.avg_fuel_x100 as f64 / 100.0,
            speedup,
            admitted.cost_summary.expected_fuel_x10000 as f64 / 10_000.0,
            admitted.cost_summary.worst_case_fuel,
            cfg.max_fallback_fuel_cap,
            max_all_65536_fuel,
            eps_bps,
        );
        println!(
            "  lv_wrap_sound={} | lv_wrap_safe_sound={} | validator_sound={} | fallback_sound={} | concrete_lv_wrap={} | wrapper_implements={} | wrapper_rb={}",
            to_hex(&admitted.theory.lv_wrap_sound),
            to_hex(&admitted.theory.lv_wrap_safe_sound),
            to_hex(&admitted.theory.isqrt_validator_sound),
            to_hex(&admitted.fallback.fallback_wasm_sound_thm),
            to_hex(&admitted.fallback.concrete_lv_wrap_safe_thm),
            to_hex(&admitted.wrapper_implements_thm),
            to_hex(&admitted.wrapper_resource_bound_thm),
        );

        assert!(
            speedup >= 2.0,
            "average fuel must drop by at least 2x (got {speedup:.2}x)"
        );
        assert!(admitted.cost_summary.observed_speedup_bps >= 20_000);
        assert!(admitted.cost_summary.expected_speedup_bps >= 20_000);
        assert!(admitted.cost_summary.within_worst_case_cap());

        for entry in core.entries() {
            assert_eq!(entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS, 0);
        }
    }

    #[test]
    fn negative_1_rejects_unproved_runtime_validator_d() {
        let fast = FastIsqrtCandidate::FastNewton;
        let fallback_wasm = emit_isqrt_verified_fallback_wasm();
        let wrapper_wasm =
            emit_las_vegas_isqrt_wrapper_wasm(&fast, FallbackVariant::VerifiedOddSum);
        let (components, eps_bps, baseline, _) = measure_las_vegas_components(
            &fast,
            &DEFAULT_ISQRT_WORKLOAD,
            DEFAULT_ISQRT_FALLBACK_FUEL_CAP,
            &CostModel::unit_fuel(),
        )
        .expect("measure components");
        let cfg = LasVegasCostConfig::strict(eps_bps, DEFAULT_ISQRT_FALLBACK_FUEL_CAP);
        let baseline_avg_x10000 = u128::from(baseline.avg_fuel_x100) * 100;

        let mut core = Core::in_memory();
        let admitted = certify_and_admit_las_vegas_wrapper(
            &mut core,
            &fallback_wasm,
            &wrapper_wasm,
            &DEFAULT_ISQRT_WORKLOAD,
            &cfg,
            components.clone(),
            baseline_avg_x10000,
            C_ISQRT_IO_SPEC,
            C_ISQRT_WORKLOAD_DOM,
        )
        .expect("baseline admission");

        let expected_fb = expected_fallback_wasm_sound_thm_hash(
            admitted.fallback.fallback_wasm_hash,
            &admitted.fallback.verified_io_cases,
            admitted.fallback.fallback_fuel_bound,
        )
        .expect("expected fb hash");

        // 1a. Missing validator soundness thm_hash
        let missing_validator = LasVegasProofBundle {
            wrapper_module_hash: admitted.wrapper_wasm_hash,
            generic_lv_sound_thm: Some(admitted.theory.lv_wrap_safe_sound),
            validator_sound_thm: None,
            expected_validator_sound_thm: admitted.theory.isqrt_validator_sound,
            fallback_sound_thm: Some(admitted.fallback.fallback_wasm_sound_thm),
            expected_fallback_sound_thm: expected_fb,
            wrapper_implements_thm: Some(admitted.wrapper_implements_thm),
            wrapper_resource_bound_thm: Some(admitted.wrapper_resource_bound_thm),
        };
        assert!(matches!(
            score_and_verify_las_vegas_wrapper(
                &core,
                &cfg,
                &missing_validator,
                components.clone(),
                baseline_avg_x10000
            ),
            Err(LasVegasRejection::UnprovedValidator { .. })
        ));

        // 1b. Unadmitted fake validator thm_hash
        let mut unadmitted_validator = missing_validator.clone();
        unadmitted_validator.validator_sound_thm = Some([0xDEu8; 32]);
        assert!(matches!(
            score_and_verify_las_vegas_wrapper(
                &core,
                &cfg,
                &unadmitted_validator,
                components.clone(),
                baseline_avg_x10000
            ),
            Err(LasVegasRejection::TheoremNotAdmitted {
                role: "validator_sound",
                ..
            })
        ));

        // 1c. Admitted broken-validator def spoofed as validator soundness theorem
        let mut spoofed_validator = missing_validator;
        spoofed_validator.validator_sound_thm = Some(admitted.theory.isqrt_broken_validator_def);
        assert!(matches!(
            score_and_verify_las_vegas_wrapper(
                &core,
                &cfg,
                &spoofed_validator,
                components,
                baseline_avg_x10000
            ),
            Err(LasVegasRejection::TheoremHashMismatch {
                role: "validator_sound",
                ..
            })
        ));

        // Confirm formal HOL-W refutations for omitting validator soundness & broken validator exist in Core.
        assert!(core
            .by_thm(&admitted.theory.lv_omitting_validator_soundness_unsound)
            .is_some());
        assert!(core
            .by_thm(&admitted.theory.isqrt_broken_validator_unsound)
            .is_some());
    }

    #[test]
    fn negative_2_rejects_broken_fallback_violating_spec() {
        let fast = FastIsqrtCandidate::FastNewton;
        let broken_fallback_wasm = emit_isqrt_broken_fallback_wasm();
        let broken_wrapper_wasm =
            emit_las_vegas_isqrt_wrapper_wasm(&fast, FallbackVariant::BrokenIdentity);
        let (components, eps_bps, baseline, _) = measure_las_vegas_components(
            &fast,
            &DEFAULT_ISQRT_WORKLOAD,
            DEFAULT_ISQRT_FALLBACK_FUEL_CAP,
            &CostModel::unit_fuel(),
        )
        .expect("measure components");
        let cfg = LasVegasCostConfig::strict(eps_bps, DEFAULT_ISQRT_FALLBACK_FUEL_CAP);
        let baseline_avg_x10000 = u128::from(baseline.avg_fuel_x100) * 100;

        let mut core = Core::in_memory();
        let err = certify_and_admit_las_vegas_wrapper(
            &mut core,
            &broken_fallback_wasm,
            &broken_wrapper_wasm,
            &DEFAULT_ISQRT_WORKLOAD,
            &cfg,
            components,
            baseline_avg_x10000,
            C_ISQRT_IO_SPEC,
            C_ISQRT_WORKLOAD_DOM,
        )
        .expect_err("broken fallback P_verified violating spec must be rejected");
        assert!(matches!(
            err,
            LasVegasProverError::FallbackViolatesSpec {
                input: 2,
                output: 2
            }
        ));

        // Even if someone wraps a buggy P_fast + broken fallback directly and tries to admit
        // an Implements proof in Core::admit, Core rejects it because DetVm disagrees on x=144!
        let theory = admit_las_vegas_theory(&mut core).expect("admit theory");
        let exact_cases: Vec<(u32, u32)> = DEFAULT_ISQRT_WORKLOAD
            .iter()
            .map(|&x| (x, isqrt_exact_rust(x)))
            .collect();
        let spec_def = prove_io_table_spec_def(C_ISQRT_IO_SPEC, &exact_cases).expect("spec def");
        let spec_thm = core
            .admit(&spec_def.holb, Relationship::Theorem)
            .expect("admit spec")
            .thm_hash;

        let buggy_fast_broken_fb = emit_las_vegas_isqrt_wrapper_wasm(
            &FastIsqrtCandidate::BuggyAdversarial {
                trigger_inputs: CRAFTED_ADVERSARIAL_INPUTS.to_vec(),
                bogus_output: 999,
            },
            FallbackVariant::BrokenIdentity,
        );
        let broken_hash = core
            .put_wasm(&buggy_fast_broken_fb)
            .expect("put broken wrapper");
        let forged_impl = prove_io_table_implements(
            &theory.logic.prelude.refs,
            C_ISQRT_IO_SPEC,
            spec_thm,
            broken_hash,
            &exact_cases,
            DEFAULT_ISQRT_FALLBACK_FUEL_CAP,
        )
        .expect("build forged holb");
        assert!(
            core.admit(
                &forged_impl,
                Relationship::Implements {
                    spec_hash: spec_thm,
                    module_hash: broken_hash,
                }
            )
            .is_err(),
            "Core::admit must reject forged Implements proof for broken fallback wrapper"
        );
        assert!(core
            .by_thm(&theory.lv_omitting_fallback_soundness_unsound)
            .is_some());
        assert!(core
            .by_thm(&theory.isqrt_broken_fallback_violates_spec)
            .is_some());
    }

    #[test]
    fn negative_3_rejects_worst_case_fallback_exceeding_deployment_cap() {
        let fast = FastIsqrtCandidate::FastNewton;
        let fallback_wasm = emit_isqrt_verified_fallback_wasm();
        let wrapper_wasm =
            emit_las_vegas_isqrt_wrapper_wasm(&fast, FallbackVariant::VerifiedOddSum);
        let (components, eps_bps, baseline, _) = measure_las_vegas_components(
            &fast,
            &DEFAULT_ISQRT_WORKLOAD,
            DEFAULT_ISQRT_FALLBACK_FUEL_CAP,
            &CostModel::unit_fuel(),
        )
        .expect("measure components");
        let baseline_avg_x10000 = u128::from(baseline.avg_fuel_x100) * 100;

        // Worst-case fallback fuel is ~5,760, so a cap of 4,000 MUST reject even though
        // average/expected fuel is ~96 (17x better than baseline)!
        let tight_cap = 4_000u64;
        let tight_cfg = LasVegasCostConfig::strict(eps_bps, tight_cap);

        let mut core = Core::in_memory();
        let err = certify_and_admit_las_vegas_wrapper(
            &mut core,
            &fallback_wasm,
            &wrapper_wasm,
            &DEFAULT_ISQRT_WORKLOAD,
            &tight_cfg,
            components.clone(),
            baseline_avg_x10000,
            C_ISQRT_IO_SPEC,
            C_ISQRT_WORKLOAD_DOM,
        )
        .expect_err("wrapper exceeding max_fallback_fuel_cap must be rejected");
        assert!(matches!(
            err,
            LasVegasProverError::FallbackTrapped {
                input: _,
                trap: holw_sdk::detwasm::Trap::OutOfFuel
            } | LasVegasProverError::WorstCaseFuelExceedsCap { .. }
        ));

        // Also test direct policy rejection when `fallback_wasm` is admitted under 6_200
        // but policy enforces `max_fallback_fuel_cap = 5_700` (between fallback worst 5_633
        // and combined worst_case_fuel = fast_worst + D_worst + fallback_worst + overhead ~ 5_760)!
        let mut core2 = Core::in_memory();
        let mid_cap = 5_700u64;
        let mid_cfg = LasVegasCostConfig::strict(eps_bps, mid_cap);
        let err2 = certify_and_admit_las_vegas_wrapper(
            &mut core2,
            &fallback_wasm,
            &wrapper_wasm,
            &DEFAULT_ISQRT_WORKLOAD,
            &mid_cfg,
            components,
            baseline_avg_x10000,
            C_ISQRT_IO_SPEC,
            C_ISQRT_WORKLOAD_DOM,
        )
        .expect_err("combined worst-case fallback path exceeding 5_700 cap must be rejected");
        assert!(matches!(
            err2,
            LasVegasProverError::WorstCaseFuelExceedsCap {
                worst_case_fuel,
                max_fallback_fuel_cap: 5_700
            } if worst_case_fuel > 5_700
        ));
    }

    #[test]
    fn negative_4_buggy_and_faulting_p_fast_return_exact_spec_via_fallback() {
        let fallback_wasm = emit_isqrt_verified_fallback_wasm();
        let fb_det = parse_det_wasm(&fallback_wasm).expect("parse fallback");
        let triggers = CRAFTED_ADVERSARIAL_INPUTS.to_vec();

        let adversarial_candidates: Vec<(&str, FastIsqrtCandidate)> = vec![
            (
                "buggy_wrong_in_range",
                FastIsqrtCandidate::BuggyAdversarial {
                    trigger_inputs: triggers.clone(),
                    bogus_output: 7,
                },
            ),
            (
                "buggy_overflow_u32_max",
                FastIsqrtCandidate::BuggyAdversarial {
                    trigger_inputs: triggers.clone(),
                    bogus_output: u32::MAX,
                },
            ),
            (
                "buggy_overflow_boundary_65535",
                FastIsqrtCandidate::BuggyAdversarial {
                    trigger_inputs: triggers.clone(),
                    bogus_output: 65_535,
                },
            ),
            (
                "faulting_div_by_zero",
                FastIsqrtCandidate::DivByZeroFaulting {
                    trigger_inputs: triggers.clone(),
                },
            ),
            (
                "faulting_explicit_trap",
                FastIsqrtCandidate::ExplicitTrapFaulting {
                    trigger_inputs: triggers.clone(),
                },
            ),
            (
                "faulting_runaway_loop_bounded",
                FastIsqrtCandidate::RunawayLoopFaulting {
                    trigger_inputs: triggers.clone(),
                    max_fast_steps: 12,
                },
            ),
            (
                "imperfect_two_step_heuristic",
                FastIsqrtCandidate::FastTwoStepHeuristic,
            ),
        ];

        for (label, cand) in adversarial_candidates {
            let wrapper_wasm =
                emit_las_vegas_isqrt_wrapper_wasm(&cand, FallbackVariant::VerifiedOddSum);
            let wrap_det = parse_det_wasm(&wrapper_wasm).expect("parse adversarial wrapper");
            let cap = 6_500u64;

            for &x in &DEFAULT_ISQRT_WORKLOAD {
                let run = eval_module_bytes(&wrap_det, &x.to_le_bytes(), cap);
                let expected = isqrt_exact_rust(x);
                assert_eq!(
                    run.outcome,
                    VmOutcome::Ok(Some(Val::I32(expected))),
                    "candidate `{label}` failed at x={x}"
                );
                if triggers.contains(&x) && label != "imperfect_two_step_heuristic" {
                    // Confirm fallback ACTUALLY executed on the crafted adversarial input!
                    let fb_run = eval_module_bytes(&fb_det, &x.to_le_bytes(), cap);
                    assert!(
                        run.fuel_used > fb_run.fuel_used,
                        "candidate `{label}` at adversarial x={x} should pay fast+fallback fuel ({} > {})",
                        run.fuel_used,
                        fb_run.fuel_used
                    );
                }
            }

            let (components, eps_bps, baseline, wrapper) =
                measure_las_vegas_components(&cand, &DEFAULT_ISQRT_WORKLOAD, cap, &CostModel::unit_fuel())
                    .expect("measure adversarial candidate");
            let cfg = LasVegasCostConfig::strict(eps_bps, cap);
            let mut core = Core::in_memory();
            let admitted = certify_and_admit_las_vegas_wrapper(
                &mut core,
                &fallback_wasm,
                &wrapper_wasm,
                &DEFAULT_ISQRT_WORKLOAD,
                &cfg,
                components,
                u128::from(baseline.avg_fuel_x100) * 100,
                C_ISQRT_IO_SPEC,
                C_ISQRT_WORKLOAD_DOM,
            )
            .unwrap_or_else(|e| panic!("adversarial candidate `{label}` must certify: {e}"));

            println!(
                "ADVERSARIAL `{label}`: avg_fuel={:.2} (baseline={:.2}, speedup={:.2}x) | worst_fuel={} <= cap={} | eps_bps={}",
                wrapper.avg_fuel_x100 as f64 / 100.0,
                baseline.avg_fuel_x100 as f64 / 100.0,
                baseline.avg_fuel_x100 as f64 / wrapper.avg_fuel_x100 as f64,
                admitted.cost_summary.worst_case_fuel,
                cap,
                eps_bps,
            );
            assert!(admitted.cost_summary.within_worst_case_cap());
        }
    }

    #[test]
    fn live_cas_deploy_adversarial_fallback_and_replay_from_genesis() {
        let external_dir = std::env::var_os("WRELA_PR34_LIVE_CAS_DIR").map(PathBuf::from);
        let cas_dir = match &external_dir {
            Some(dir) => {
                let _ = fs::remove_dir_all(dir);
                fs::create_dir_all(dir).expect("create external live cas dir");
                dir.clone()
            }
            None => fresh_tmp_cas_dir("live_replay"),
        };
        let fallback_wasm = emit_isqrt_verified_fallback_wasm();
        let fast = FastIsqrtCandidate::BuggyAdversarial {
            trigger_inputs: CRAFTED_ADVERSARIAL_INPUTS.to_vec(),
            bogus_output: u32::MAX,
        };
        let wrapper_wasm =
            emit_las_vegas_isqrt_wrapper_wasm(&fast, FallbackVariant::VerifiedOddSum);

        let (components, eps_bps, baseline, _) = measure_las_vegas_components(
            &fast,
            &DEFAULT_ISQRT_WORKLOAD,
            DEFAULT_ISQRT_FALLBACK_FUEL_CAP,
            &CostModel::unit_fuel(),
        )
        .expect("measure live candidate");
        let cfg = LasVegasCostConfig::strict(eps_bps, DEFAULT_ISQRT_FALLBACK_FUEL_CAP);

        let admitted = {
            let mut core = Core::open(&cas_dir).expect("open fresh CAS");
            certify_and_admit_las_vegas_wrapper(
                &mut core,
                &fallback_wasm,
                &wrapper_wasm,
                &DEFAULT_ISQRT_WORKLOAD,
                &cfg,
                components,
                u128::from(baseline.avg_fuel_x100) * 100,
                C_ISQRT_IO_SPEC,
                C_ISQRT_WORKLOAD_DOM,
            )
            .expect("certify and admit into fresh CAS")
        };

        // Replay from genesis in a completely fresh Core instance!
        let replayed = Core::replay(&cas_dir).expect("Core::replay from genesis");
        assert!(replayed.by_thm(&admitted.theory.lv_wrap_sound).is_some());
        assert!(replayed.by_thm(&admitted.theory.lv_wrap_safe_sound).is_some());
        assert!(replayed.by_thm(&admitted.theory.isqrt_validator_sound).is_some());
        assert!(replayed
            .by_thm(&admitted.fallback.fallback_wasm_sound_thm)
            .is_some());
        assert!(replayed
            .by_thm(&admitted.fallback.concrete_lv_wrap_safe_thm)
            .is_some());
        assert!(replayed.by_thm(&admitted.wrapper_implements_thm).is_some());
        assert!(replayed.by_thm(&admitted.wrapper_resource_bound_thm).is_some());

        // Fetch the deployed wrapper bytes back out of CAS and trigger adversarial fallback!
        let stored_wasm = replayed
            .get_wasm(&admitted.wrapper_wasm_hash)
            .expect("fetch deployed wrapper from CAS");
        let det = parse_det_wasm(&stored_wasm).expect("parse replayed wrapper");
        let fb_det = parse_det_wasm(&fallback_wasm).expect("parse fallback");
        for &adv_x in &CRAFTED_ADVERSARIAL_INPUTS {
            let run = eval_module_bytes(&det, &adv_x.to_le_bytes(), DEFAULT_ISQRT_FALLBACK_FUEL_CAP);
            let fb_run =
                eval_module_bytes(&fb_det, &adv_x.to_le_bytes(), DEFAULT_ISQRT_FALLBACK_FUEL_CAP);
            assert_eq!(
                run.outcome,
                VmOutcome::Ok(Some(Val::I32(isqrt_exact_rust(adv_x)))),
                "replayed wrapper must return exact isqrt on adversarial x={adv_x}"
            );
            assert!(
                run.fuel_used > fb_run.fuel_used,
                "adversarial x={adv_x} must execute fallback path ({} > {})",
                run.fuel_used,
                fb_run.fuel_used
            );
            assert!(
                run.fuel_used <= DEFAULT_ISQRT_FALLBACK_FUEL_CAP,
                "adversarial x={adv_x} worst-case fuel {} must stay <= cap {}",
                run.fuel_used,
                DEFAULT_ISQRT_FALLBACK_FUEL_CAP
            );
        }

        // Also invoke the compiled `holw-core` release binary directly if present.
        let holw_bin = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../../target/release/holw-core");
        if holw_bin.is_file() {
            let out = std::process::Command::new(&holw_bin)
                .args(["replay", "--cas"])
                .arg(&cas_dir)
                .output()
                .expect("run holw-core replay");
            assert!(
                out.status.success(),
                "holw-core replay failed: {}",
                String::from_utf8_lossy(&out.stderr)
            );
            let stdout = String::from_utf8_lossy(&out.stdout);
            assert!(stdout.contains("OK: replayed"), "unexpected stdout: {stdout}");
        }

        if external_dir.is_none() {
            let _ = fs::remove_dir_all(&cas_dir);
        }
    }

    #[test]
    fn release_perf_benchmark_baseline_vs_las_vegas_and_replay_timing() {
        let cas_dir = fresh_tmp_cas_dir("perf_bench");
        let fallback_wasm = emit_isqrt_verified_fallback_wasm();
        let fast = FastIsqrtCandidate::FastNewton;
        let wrapper_wasm =
            emit_las_vegas_isqrt_wrapper_wasm(&fast, FallbackVariant::VerifiedOddSum);

        let (components, eps_bps, baseline_unit, wrapper_unit) = measure_las_vegas_components(
            &fast,
            &DEFAULT_ISQRT_WORKLOAD,
            DEFAULT_ISQRT_FALLBACK_FUEL_CAP,
            &CostModel::unit_fuel(),
        )
        .expect("measure unit_fuel");
        let (_, _, baseline_x86, wrapper_x86) = measure_las_vegas_components(
            &fast,
            &DEFAULT_ISQRT_WORKLOAD,
            DEFAULT_ISQRT_FALLBACK_FUEL_CAP,
            &CostModel::throughput_x86(),
        )
        .expect("measure throughput_x86");

        let cfg = LasVegasCostConfig::strict(eps_bps, DEFAULT_ISQRT_FALLBACK_FUEL_CAP);
        let admitted = {
            let mut core = Core::open(&cas_dir).expect("open bench CAS");
            certify_and_admit_las_vegas_wrapper(
                &mut core,
                &fallback_wasm,
                &wrapper_wasm,
                &DEFAULT_ISQRT_WORKLOAD,
                &cfg,
                components,
                u128::from(baseline_unit.avg_fuel_x100) * 100,
                C_ISQRT_IO_SPEC,
                C_ISQRT_WORKLOAD_DOM,
            )
            .expect("admit bench wrapper")
        };

        // Measure wall timing over 7 runs for workload execution & genesis replay!
        const RUNS: usize = 7;
        const WORKLOAD_REPS: usize = if cfg!(debug_assertions) { 5 } else { 200 };
        let fb_det = parse_det_wasm(&fallback_wasm).expect("parse fb");
        let wrap_det = parse_det_wasm(&wrapper_wasm).expect("parse wrap");

        let mut base_ms = Vec::with_capacity(RUNS);
        let mut wrap_ms = Vec::with_capacity(RUNS);
        let mut replay_ms = Vec::with_capacity(RUNS);

        for r in 0..RUNS {
            let run_base = || {
                let t0 = Instant::now();
                let mut acc = 0u64;
                for _ in 0..WORKLOAD_REPS {
                    for &x in &DEFAULT_ISQRT_WORKLOAD {
                        let out = eval_module_bytes(
                            &fb_det,
                            &x.to_le_bytes(),
                            DEFAULT_ISQRT_FALLBACK_FUEL_CAP,
                        );
                        acc = acc.wrapping_add(out.fuel_used);
                    }
                }
                assert!(acc > 0);
                t0.elapsed().as_nanos() as f64 / 1e6
            };
            let run_wrap = || {
                let t0 = Instant::now();
                let mut acc = 0u64;
                for _ in 0..WORKLOAD_REPS {
                    for &x in &DEFAULT_ISQRT_WORKLOAD {
                        let out = eval_module_bytes(
                            &wrap_det,
                            &x.to_le_bytes(),
                            DEFAULT_ISQRT_FALLBACK_FUEL_CAP,
                        );
                        acc = acc.wrapping_add(out.fuel_used);
                    }
                }
                assert!(acc > 0);
                t0.elapsed().as_nanos() as f64 / 1e6
            };
            if r % 2 == 0 {
                base_ms.push(run_base());
                wrap_ms.push(run_wrap());
            } else {
                wrap_ms.push(run_wrap());
                base_ms.push(run_base());
            }

            let t0 = Instant::now();
            let rep = Core::replay(&cas_dir).expect("replay bench CAS");
            assert!(rep.entries().len() >= 10);
            replay_ms.push(t0.elapsed().as_nanos() as f64 / 1e6);
        }

        base_ms.sort_by(|a, b| a.total_cmp(b));
        wrap_ms.sort_by(|a, b| a.total_cmp(b));
        replay_ms.sort_by(|a, b| a.total_cmp(b));

        let fuel_speedup = baseline_unit.avg_fuel_x100 as f64 / wrapper_unit.avg_fuel_x100 as f64;
        let x86_speedup = baseline_x86.total_model_cost as f64 / wrapper_x86.total_model_cost as f64;
        let wall_speedup = base_ms[RUNS / 2] / wrap_ms[RUNS / 2];

        println!(
            "PERF BENCH (7 runs x {WORKLOAD_REPS} sweeps): unit_fuel avg {:.2} -> {:.2} ({:.2}x) | x86_cost avg {:.2} -> {:.2} ({:.2}x) | worst_case_fuel={} <= cap={}",
            baseline_unit.avg_fuel_x100 as f64 / 100.0,
            wrapper_unit.avg_fuel_x100 as f64 / 100.0,
            fuel_speedup,
            baseline_x86.total_model_cost as f64 / baseline_x86.input_count as f64,
            wrapper_x86.total_model_cost as f64 / wrapper_x86.input_count as f64,
            x86_speedup,
            admitted.cost_summary.worst_case_fuel,
            DEFAULT_ISQRT_FALLBACK_FUEL_CAP,
        );
        println!(
            "WALL TIMING (7 runs): baseline median={:.3}ms [{:.3}..{:.3}]ms | wrapper median={:.3}ms [{:.3}..{:.3}]ms ({:.2}x) | Core::replay median={:.3}ms [{:.3}..{:.3}]ms",
            base_ms[RUNS / 2],
            base_ms[0],
            base_ms[RUNS - 1],
            wrap_ms[RUNS / 2],
            wrap_ms[0],
            wrap_ms[RUNS - 1],
            wall_speedup,
            replay_ms[RUNS / 2],
            replay_ms[0],
            replay_ms[RUNS - 1],
        );

        assert!(fuel_speedup >= 2.0);
        assert!(x86_speedup >= 2.0);
        assert!(admitted.cost_summary.within_worst_case_cap());

        let _ = fs::remove_dir_all(&cas_dir);
    }
}
