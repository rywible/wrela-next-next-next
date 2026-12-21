//! HOL-W proof producer and `Core` admission orchestrator for Las Vegas
//! certifying-fallback wrappers (PR-34).
//!
//! Produces and admits `.holb` proofs for:
//! 1. Generic `LV_WRAP` & `LV_WRAP_SAFE` total-soundness theorems
//!    (`archive_theories::las_vegas`),
//! 2. Concrete runtime validator `D` soundness (`ISQRT_VALIDATOR x y ==> ISQRT_SPEC x y`),
//! 3. Verified fallback `P_verified` soundness (`WasmEval` + `ISQRT_SPEC x y` across
//!    the workload, plus `∀ x. DOM x ==> ISQRT_SPEC x (ISQRT_SPEC_FB x)` and concrete
//!    `LV_WRAP_SAFE` instantiation with zero proof obligations on `P_fast`),
//! 4. Emitted wrapper `WasmEval` `Relationship::Implements` and
//!    `Relationship::ResourceBound` proofs including the worst-case fallback fuel bound.

use std::fmt;

use archive_policy::{
    score_and_verify_las_vegas_wrapper, LasVegasComponentCosts, LasVegasCostConfig,
    LasVegasCostSummary, LasVegasProofBundle, LasVegasRejection,
};
use archive_theories::las_vegas::{
    admit_las_vegas_theory, mk_isqrt_lv_wrap_sound_concl, mk_isqrt_spec_app, mk_lv_wrap_safe,
    prove_isqrt_spec_at_lit, register_las_vegas_sigs, LasVegasTheoryHashes, C_ISQRT_VALIDATOR,
    ISQRT_MAX_ROOT_EXCLUSIVE,
};
use archive_theories::logic::{
    admit_or_reuse_def_const, admit_unfold_eq, mk_c_forall, mk_c_or, mk_lam, ty_pair, Step,
    TheoryArena, TheoryProof,
};
use holw_core::core::Core;
use holw_core::hol::{ConstSig, HolArena, HolError, TermId, TermKind, CONST_CHOICE};
use holw_core::holb::hash_thm_concl;
use holw_core::relation::Relationship;
use holw_core::sha256::Hash;
use holw_sdk::detwasm::{eval_module_bytes, parse_det_wasm, Trap, Val, VmOutcome};
use holw_sdk::{mk_c_and, mk_c_imp, mk_eval_eq_term, mk_le32_input};

use crate::seats::{
    prove_io_table_implements, prove_io_table_resource_bound, prove_io_table_spec_def,
};

/// Dedicated spec constant ID for `Relationship::Implements` on the default `isqrt` workload.
pub const C_ISQRT_IO_SPEC: u32 = 0x2000_0050;

/// Dedicated constant ID for the `HOL_CHOICE`-defined fallback specification function
/// `ISQRT_SPEC_FB := λ x : U32. CHOICE (λ y : U32. ISQRT_SPEC x y)`.
pub const C_ISQRT_SPEC_FB: u32 = 0x300A_0100;

/// Default constant ID for the finite workload domain predicate `DOM(x)`.
pub const C_ISQRT_WORKLOAD_DOM: u32 = 0x300A_0101;

/// Explicit errors from the Las Vegas certifying-fallback proof producer.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LasVegasProverError {
    EmptyWorkload,
    InvalidWasm {
        role: &'static str,
        detail: String,
    },
    FallbackTrapped {
        input: u32,
        trap: Trap,
    },
    FallbackWrongReturnType {
        input: u32,
        outcome: String,
    },
    FallbackViolatesSpec {
        input: u32,
        output: u32,
    },
    WrapperTrapped {
        input: u32,
        trap: Trap,
    },
    WrapperViolatesSpec {
        input: u32,
        expected: u32,
        actual: u32,
    },
    WorstCaseFuelExceedsCap {
        worst_case_fuel: u64,
        max_fallback_fuel_cap: u64,
    },
    Hol(String),
    Core(String),
    Policy(LasVegasRejection),
}

impl fmt::Display for LasVegasProverError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::EmptyWorkload => write!(f, "Las Vegas workload must not be empty"),
            Self::InvalidWasm { role, detail } => write!(f, "invalid {role} wasm: {detail}"),
            Self::FallbackTrapped { input, trap } => {
                write!(f, "verified fallback P_verified trapped at x={input}: {trap:?}")
            }
            Self::FallbackWrongReturnType { input, outcome } => {
                write!(f, "fallback returned non-i32 at x={input}: {outcome}")
            }
            Self::FallbackViolatesSpec { input, output } => write!(
                f,
                "fallback P_verified violates ISQRT_SPEC at x={input}: returned y={output}"
            ),
            Self::WrapperTrapped { input, trap } => {
                write!(f, "wrapper trapped at x={input}: {trap:?}")
            }
            Self::WrapperViolatesSpec {
                input,
                expected,
                actual,
            } => write!(
                f,
                "wrapper output mismatch at x={input}: expected {expected}, got {actual}"
            ),
            Self::WorstCaseFuelExceedsCap {
                worst_case_fuel,
                max_fallback_fuel_cap,
            } => write!(
                f,
                "worst-case fallback fuel {worst_case_fuel} exceeds deployment cap {max_fallback_fuel_cap}"
            ),
            Self::Hol(msg) => write!(f, "HOL error: {msg}"),
            Self::Core(msg) => write!(f, "Core error: {msg}"),
            Self::Policy(e) => write!(f, "policy rejection: {e}"),
        }
    }
}

impl std::error::Error for LasVegasProverError {}

impl From<HolError> for LasVegasProverError {
    fn from(e: HolError) -> Self {
        Self::Hol(format!("{e:?}"))
    }
}

impl From<LasVegasRejection> for LasVegasProverError {
    fn from(e: LasVegasRejection) -> Self {
        Self::Policy(e)
    }
}

/// Admitted HOL-W soundness theorems for the verified fallback `P_verified`
/// and the concrete `LV_WRAP_SAFE` instantiation over the workload domain.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FallbackSoundnessBundle {
    pub fallback_wasm_hash: Hash,
    pub fallback_fuel_bound: u64,
    /// `⊢ ⋀_i (EVAL_WASM fallback_hash (le32 x_i) fuel = Ok(Some(I32(y_i))) ∧ ISQRT_SPEC x_i y_i)`
    pub fallback_wasm_sound_thm: Hash,
    pub isqrt_spec_fb_def: Hash,
    pub isqrt_spec_fb_unfold: Hash,
    pub dom_const_id: u32,
    pub workload_dom_def: Hash,
    pub workload_dom_unfold: Hash,
    /// `⊢ ∀ x. DOM x ==> ISQRT_SPEC x (ISQRT_SPEC_FB x)`
    pub fallback_domain_sound_thm: Hash,
    /// `⊢ ∀ P_fast_safe. ∀ x. DOM x ==> ISQRT_SPEC x (LV_WRAP_SAFE P_fast_safe ISQRT_VALIDATOR ISQRT_SPEC_FB x)`
    pub concrete_lv_wrap_safe_thm: Hash,
    pub verified_io_cases: Vec<(u32, u32)>,
    pub fallback_worst_fuel: u64,
    pub fallback_avg_fuel_x100: u64,
}

/// Complete admitted proof and policy-score record for a deployed Las Vegas
/// certifying-fallback DetWasm module.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AdmittedLasVegasWrapper {
    pub theory: LasVegasTheoryHashes,
    pub fallback: FallbackSoundnessBundle,
    pub spec_const_id: u32,
    pub spec_def_thm: Hash,
    pub wrapper_wasm_hash: Hash,
    pub wrapper_implements_thm: Hash,
    pub wrapper_resource_bound_thm: Hash,
    pub worst_case_fuel_bound: u64,
    pub cost_summary: LasVegasCostSummary,
}

fn check_isqrt_spec_rust(x: u32, y: u32) -> bool {
    if y >= ISQRT_MAX_ROOT_EXCLUSIVE {
        return false;
    }
    let sq = y.wrapping_mul(y);
    let y1 = y.wrapping_add(1);
    let next_sq = y1.wrapping_mul(y1);
    x >= sq && x < next_sq
}

fn register_prover_lv_sigs(arena: &mut TheoryArena, dom_const_id: u32) {
    register_las_vegas_sigs(arena);
    let u = arena.ty_u32();
    let b = arena.ty_bool();
    let u_u = arena.ty_fun(u, u);
    let u_b = arena.ty_fun(u, b);
    arena.consts.entry(C_ISQRT_SPEC_FB).or_insert(ConstSig {
        ty_arity: 0,
        ty: u_u,
    });
    arena.consts.entry(dom_const_id).or_insert(ConstSig {
        ty_arity: 0,
        ty: u_b,
    });
}

fn mk_isqrt_spec_fb_rhs(arena: &mut HolArena) -> TermId {
    let u = arena.ty_u32();
    let vx = arena.mk_fvar(0, u);
    let vy = arena.mk_fvar(1, u);
    let sp = mk_isqrt_spec_app(arena, vx, vy);
    let pred = mk_lam(arena, 1, u, sp);
    let ch = arena.mk_const(CONST_CHOICE, vec![u]);
    let chosen = arena.mk_app(ch, pred);
    mk_lam(arena, 0, u, chosen)
}

fn mk_workload_dom_body(arena: &mut HolArena, vx: TermId, workload: &[u32]) -> TermId {
    let u = arena.ty_u32();
    let mut iter = workload.iter().rev();
    let last = *iter.next().expect("non-empty workload");
    let t_last = arena.intern_term(TermKind::U32Lit(last));
    let mut acc = arena.mk_eq_typed(u, vx, t_last);
    for &x in iter {
        let tx = arena.intern_term(TermKind::U32Lit(x));
        let eq = arena.mk_eq_typed(u, vx, tx);
        acc = mk_c_or(arena, eq, acc);
    }
    acc
}

fn mk_workload_dom_rhs(arena: &mut HolArena, workload: &[u32]) -> TermId {
    let u = arena.ty_u32();
    let vx = arena.mk_fvar(0, u);
    let body = mk_workload_dom_body(arena, vx, workload);
    mk_lam(arena, 0, u, body)
}

/// Compute the canonical expected conclusion hash of the `WasmEval` + `ISQRT_SPEC`
/// conjunction theorem proving that `fallback_wasm_hash` satisfies `ISQRT_SPEC`
/// on every `(x, y)` in `cases` within `fallback_fuel`.
pub fn expected_fallback_wasm_sound_thm_hash(
    fallback_wasm_hash: Hash,
    cases: &[(u32, u32)],
    fallback_fuel: u64,
) -> Result<Hash, HolError> {
    if cases.is_empty() {
        return Err(HolError::EmptyProof);
    }
    let mut a = HolArena::new();
    let m_lit = a.intern_term(TermKind::HashLit(fallback_wasm_hash));
    let f_lit = a.intern_term(TermKind::U64Lit(fallback_fuel));

    let mut items = Vec::with_capacity(cases.len());
    for &(x, y) in cases {
        let inp = mk_le32_input(&mut a, x);
        let eval_eq = mk_eval_eq_term(
            &mut a,
            m_lit,
            inp,
            f_lit,
            VmOutcome::Ok(Some(Val::I32(y))),
        );
        let tx = a.intern_term(TermKind::U32Lit(x));
        let ty = a.intern_term(TermKind::U32Lit(y));
        let spec_tm = mk_isqrt_spec_app(&mut a, tx, ty);
        items.push(mk_c_and(&mut a, eval_eq, spec_tm));
    }
    let mut iter = items.into_iter().rev();
    let mut concl = iter.next().ok_or(HolError::EmptyProof)?;
    for item in iter {
        concl = mk_c_and(&mut a, item, concl);
    }
    hash_thm_concl(&a, concl)
}

/// Produce and admit HOL-W soundness proofs for the verified fallback `P_verified`
/// (both its concrete DetWasm `WasmEval ∧ ISQRT_SPEC` theorem and the domain-level
/// `LV_WRAP_SAFE` instantiation citing `isqrt_lv_wrap_safe_sound` via `RefThm`).
///
/// Rejects immediately if `fallback_wasm` traps or violates `ISQRT_SPEC` on ANY
/// input in `workload`.
pub fn prove_and_admit_isqrt_fallback_soundness(
    core: &mut Core,
    theory: &LasVegasTheoryHashes,
    fallback_wasm: &[u8],
    workload: &[u32],
    fallback_fuel_limit: u64,
    dom_const_id: u32,
) -> Result<FallbackSoundnessBundle, LasVegasProverError> {
    if workload.is_empty() {
        return Err(LasVegasProverError::EmptyWorkload);
    }
    let det = parse_det_wasm(fallback_wasm).map_err(|e| LasVegasProverError::InvalidWasm {
        role: "fallback",
        detail: format!("{e:?}"),
    })?;

    let mut verified_io_cases = Vec::with_capacity(workload.len());
    let mut total_fuel = 0u64;
    let mut worst_fuel = 0u64;

    for &x in workload {
        let run = eval_module_bytes(&det, &x.to_le_bytes(), fallback_fuel_limit);
        let y = match run.outcome {
            VmOutcome::Ok(Some(Val::I32(v))) => v,
            VmOutcome::Trap(trap) => {
                return Err(LasVegasProverError::FallbackTrapped { input: x, trap });
            }
            other => {
                return Err(LasVegasProverError::FallbackWrongReturnType {
                    input: x,
                    outcome: format!("{other:?}"),
                });
            }
        };
        if !check_isqrt_spec_rust(x, y) {
            return Err(LasVegasProverError::FallbackViolatesSpec {
                input: x,
                output: y,
            });
        }
        total_fuel = total_fuel.saturating_add(run.fuel_used);
        worst_fuel = worst_fuel.max(run.fuel_used);
        verified_io_cases.push((x, y));
    }

    let fallback_wasm_hash = core
        .put_wasm(fallback_wasm)
        .map_err(|e| LasVegasProverError::Core(e.to_string()))?;

    // 1. Concrete DetWasm fallback soundness proof:
    //    `⊢ ⋀_i (EVAL_WASM fallback_hash (le32 x_i) fuel = Ok(Some(I32(y_i))) ∧ ISQRT_SPEC x_i y_i)`
    let fallback_wasm_sound_thm = {
        let mut a = TheoryArena::new();
        register_las_vegas_sigs(&mut a);
        let m_lit = a.intern_term(TermKind::HashLit(fallback_wasm_hash));
        let f_lit = a.intern_term(TermKind::U64Lit(fallback_fuel_limit));

        let mut tp = TheoryProof::new(&mut a);
        let mut pair_steps: Vec<Step> = Vec::with_capacity(verified_io_cases.len());
        for &(x, y) in &verified_io_cases {
            let inp = mk_le32_input(tp.arena_mut(), x);
            let eval_concl = mk_eval_eq_term(
                tp.arena_mut(),
                m_lit,
                inp,
                f_lit,
                VmOutcome::Ok(Some(Val::I32(y))),
            );
            let th_eval = tp.wasm_eval(
                fallback_wasm_hash,
                x.to_le_bytes().to_vec(),
                fallback_fuel_limit,
                eval_concl,
            );
            let th_spec = prove_isqrt_spec_at_lit(&mut tp, theory, x, y)
                .map_err(LasVegasProverError::Hol)?;
            pair_steps.push(tp.conj(&theory.logic, th_eval, th_spec));
        }
        let mut iter = pair_steps.into_iter().rev();
        let mut acc = iter.next().ok_or(LasVegasProverError::EmptyWorkload)?;
        for s in iter {
            acc = tp.conj(&theory.logic, s, acc);
        }
        let _ = acc;
        let holb = tp.encode_holb()?;
        core.admit(&holb, Relationship::Theorem)
            .map_err(|e| LasVegasProverError::Core(e.to_string()))?
            .thm_hash
    };

    debug_assert_eq!(
        fallback_wasm_sound_thm,
        expected_fallback_wasm_sound_thm_hash(
            fallback_wasm_hash,
            &verified_io_cases,
            fallback_fuel_limit
        )?
    );

    // 2. Define `C_ISQRT_SPEC_FB` and workload domain predicate `dom_const_id`.
    let isqrt_spec_fb_def = admit_or_reuse_def_const(
        core,
        C_ISQRT_SPEC_FB,
        0,
        |a| register_prover_lv_sigs(a, dom_const_id),
        mk_isqrt_spec_fb_rhs,
    )
    .map_err(|e| LasVegasProverError::Core(e.to_string()))?;

    let isqrt_spec_fb_unfold = admit_unfold_eq(
        core,
        C_ISQRT_SPEC_FB,
        0,
        isqrt_spec_fb_def,
        |a| vec![a.ty_u32()],
        |a| register_prover_lv_sigs(a, dom_const_id),
        mk_isqrt_spec_fb_rhs,
    )
    .map_err(|e| LasVegasProverError::Core(e.to_string()))?;

    let workload_dom_def = admit_or_reuse_def_const(
        core,
        dom_const_id,
        0,
        |a| register_prover_lv_sigs(a, dom_const_id),
        |a| mk_workload_dom_rhs(a, workload),
    )
    .map_err(|e| LasVegasProverError::Core(e.to_string()))?;

    let workload_dom_unfold = admit_unfold_eq(
        core,
        dom_const_id,
        0,
        workload_dom_def,
        |a| vec![a.ty_u32()],
        |a| register_prover_lv_sigs(a, dom_const_id),
        |a| mk_workload_dom_rhs(a, workload),
    )
    .map_err(|e| LasVegasProverError::Core(e.to_string()))?;

    // 3. Prove `⊢ ∀ x. DOM x ==> ISQRT_SPEC x (ISQRT_SPEC_FB x)` via `HOL_CHOICE` + `or_elim`.
    let fallback_domain_sound_thm = {
        let mut a = TheoryArena::new();
        register_prover_lv_sigs(&mut a, dom_const_id);
        let u = a.ty_u32();
        let b = a.ty_bool();
        let vx = a.mk_fvar(0, u);
        let vz = a.mk_fvar(10, u);

        let c_fb = a.mk_const0(C_ISQRT_SPEC_FB);
        let c_dom = a.mk_const0(dom_const_id);
        let fb_unf_schema = {
            let v0 = a.mk_fvar(0, u);
            let v1 = a.mk_fvar(1, u);
            let lhs = a.mk_app(c_fb, v0);
            let sp = mk_isqrt_spec_app(&mut a, v0, v1);
            let pred = mk_lam(&mut a, 1, u, sp);
            let ch = a.mk_const(CONST_CHOICE, vec![u]);
            let rhs = a.mk_app(ch, pred);
            a.mk_eq_typed(u, lhs, rhs)
        };
        let dom_unf_schema = {
            let lhs = a.mk_app(c_dom, vx);
            let rhs = mk_workload_dom_body(&mut a, vx, workload);
            a.mk_eq_typed(b, lhs, rhs)
        };
        let goal_template = {
            let fb_z = a.mk_app(c_fb, vz);
            mk_isqrt_spec_app(&mut a, vz, fb_z)
        };
        let dom_x = a.mk_app(c_dom, vx);

        let mut tp = TheoryProof::new(&mut a);
        let fb_unf_r = tp.ref_thm_concl(isqrt_spec_fb_unfold, fb_unf_schema);
        let mut branch_imps: Vec<(TermId, Step)> = Vec::with_capacity(verified_io_cases.len());

        for &(x, y) in &verified_io_cases {
            let tx = tp.arena_mut().intern_term(TermKind::U32Lit(x));
            let ty = tp.arena_mut().intern_term(TermKind::U32Lit(y));
            let th_spec = prove_isqrt_spec_at_lit(&mut tp, theory, x, y)
                .map_err(LasVegasProverError::Hol)?;

            let vy = tp.arena_mut().mk_fvar(11, u);
            let sp_xy = mk_isqrt_spec_app(tp.arena_mut(), tx, vy);
            let pred_x = mk_lam(tp.arena_mut(), 11, u, sp_xy);

            // `pred_x y ==> pred_x (CHOICE pred_x)`
            let ch_imp = tp.choice_inst(&theory.logic, u, pred_x, ty);
            let b_y = tp.beta(pred_x, ty);
            let th_pred_y = tp.eq_mp_rev(b_y, th_spec);
            let th_pred_ch = tp.mp(&theory.logic, ch_imp, th_pred_y);

            let ch_c = tp.arena_mut().mk_const(CONST_CHOICE, vec![u]);
            let chosen = tp.arena_mut().mk_app(ch_c, pred_x);
            let b_ch = tp.beta(pred_x, chosen);
            let th_spec_ch = tp.eq_mp(b_ch, th_pred_ch);

            // Fold `CHOICE pred_x` back to `ISQRT_SPEC_FB x`
            let fb_unf_x = tp.inst_term(fb_unf_r, vec![(0, u, tx)]);
            let fb_unf_sym = tp.sym(fb_unf_x);
            let c_spec = tp.arena_mut().mk_const0(archive_theories::las_vegas::C_ISQRT_SPEC);
            let spec_tx = tp.arena_mut().mk_app(c_spec, tx);
            let eq_sp = tp.app_eq(spec_tx, fb_unf_sym);
            let th_spec_fb = tp.eq_mp(eq_sp, th_spec_ch);

            // `(vx = tx) ==> ISQRT_SPEC vx (ISQRT_SPEC_FB vx)`
            let eq_vx_tx = tp.arena_mut().mk_eq_typed(u, vx, tx);
            let a_eq = tp.assume(eq_vx_tx);
            let eq_tx_vx = tp.sym(a_eq);
            let th_at_vx = tp.subst_thm(10, u, goal_template, eq_tx_vx, th_spec_fb);
            let imp = tp.disch(&theory.logic, eq_vx_tx, th_at_vx);
            branch_imps.push((eq_vx_tx, imp));
        }

        // Fold right-nested `C_OR` disjunction from right to left.
        let mut iter = branch_imps.into_iter().rev();
        let (mut acc_disj, mut acc_imp) = iter.next().ok_or(LasVegasProverError::EmptyWorkload)?;
        for (eq_i, imp_i) in iter {
            let cur_disj = mk_c_or(tp.arena_mut(), eq_i, acc_disj);
            let a_or = tp.assume(cur_disj);
            let th_g = tp.or_elim(&theory.logic, a_or, imp_i, acc_imp);
            acc_imp = tp.disch(&theory.logic, cur_disj, th_g);
            acc_disj = cur_disj;
        }

        // Rewrite `DOM vx` via `workload_dom_unfold`
        let dom_unf = tp.ref_thm_concl(workload_dom_unfold, dom_unf_schema);
        let a_dom = tp.assume(dom_x);
        let th_body = tp.eq_mp(dom_unf, a_dom);
        let th_goal = tp.mp(&theory.logic, acc_imp, th_body);
        let dom_imp = tp.disch(&theory.logic, dom_x, th_goal);
        let _ = tp.forall_intro(&theory.logic, 0, u, dom_imp);

        let holb = tp.encode_holb()?;
        core.admit(&holb, Relationship::Theorem)
            .map_err(|e| LasVegasProverError::Core(e.to_string()))?
            .thm_hash
    };

    // 4. Instantiate `isqrt_lv_wrap_safe_sound` via `RefThm` + `MP` to derive
    //    `⊢ ∀ P_fast_safe. ∀ x. DOM x ==> ISQRT_SPEC x (LV_WRAP_SAFE P_fast_safe ISQRT_VALIDATOR ISQRT_SPEC_FB x)`
    //    with ZERO proof obligations on `P_fast_safe`!
    let concrete_lv_wrap_safe_thm = {
        let mut a = TheoryArena::new();
        register_prover_lv_sigs(&mut a, dom_const_id);
        let u = a.ty_u32();
        let b = a.ty_bool();
        let ty_pu = ty_pair(&mut a, b, u);
        let ty_fast_safe = a.ty_fun(u, ty_pu);

        let c_dom = a.mk_const0(dom_const_id);
        let c_fb = a.mk_const0(C_ISQRT_SPEC_FB);
        let v_fast_safe = a.mk_fvar(1, ty_fast_safe);

        let isqrt_lv_concl = mk_isqrt_lv_wrap_sound_concl(&mut a, true);
        let fb_dom_concl = {
            let vx = a.mk_fvar(0, u);
            let dx = a.mk_app(c_dom, vx);
            let fbx = a.mk_app(c_fb, vx);
            let sp = mk_isqrt_spec_app(&mut a, vx, fbx);
            let imp = mk_c_imp(&mut a, dx, sp);
            mk_c_forall(&mut a, 0, u, imp)
        };

        let mut tp = TheoryProof::new(&mut a);
        let lv_r = tp.ref_thm_concl(theory.isqrt_lv_wrap_safe_sound, isqrt_lv_concl);
        let lv_inst = tp.forall_elim_many(&theory.logic, lv_r, &[c_dom, v_fast_safe, c_fb]);
        let fb_r = tp.ref_thm_concl(fallback_domain_sound_thm, fb_dom_concl);
        let wrapped = tp.mp(&theory.logic, lv_inst, fb_r);
        let _ = tp.forall_intro(&theory.logic, 1, ty_fast_safe, wrapped);

        let holb = tp.encode_holb()?;
        core.admit(&holb, Relationship::Theorem)
            .map_err(|e| LasVegasProverError::Core(e.to_string()))?
            .thm_hash
    };

    let count = workload.len() as u64;
    Ok(FallbackSoundnessBundle {
        fallback_wasm_hash,
        fallback_fuel_bound: fallback_fuel_limit,
        fallback_wasm_sound_thm,
        isqrt_spec_fb_def,
        isqrt_spec_fb_unfold,
        dom_const_id,
        workload_dom_def,
        workload_dom_unfold,
        fallback_domain_sound_thm,
        concrete_lv_wrap_safe_thm,
        verified_io_cases,
        fallback_worst_fuel: worst_fuel,
        fallback_avg_fuel_x100: total_fuel.saturating_mul(100) / count,
    })
}

/// Compute the canonical expected conclusion hash of `concrete_lv_wrap_safe_thm`:
/// `∀ P_fast_safe. ∀ x. DOM x ==> ISQRT_SPEC x (LV_WRAP_SAFE P_fast_safe ISQRT_VALIDATOR ISQRT_SPEC_FB x)`.
pub fn expected_concrete_lv_wrap_safe_thm_hash(dom_const_id: u32) -> Result<Hash, HolError> {
    let mut a = HolArena::new();
    let u = a.ty_u32();
    let b = a.ty_bool();
    let ty_pu = ty_pair(&mut a, b, u);
    let ty_fast_safe = a.ty_fun(u, ty_pu);

    let c_dom = a.mk_const0(dom_const_id);
    let c_val = a.mk_const0(C_ISQRT_VALIDATOR);
    let c_fb = a.mk_const0(C_ISQRT_SPEC_FB);
    let v_fast = a.mk_fvar(0, ty_fast_safe);
    let vx = a.mk_fvar(1, u);

    let dx = a.mk_app(c_dom, vx);
    let wrap_x = mk_lv_wrap_safe(&mut a, u, u, v_fast, c_val, c_fb, vx);
    let sp = mk_isqrt_spec_app(&mut a, vx, wrap_x);
    let imp = mk_c_imp(&mut a, dx, sp);
    let inner = mk_c_forall(&mut a, 1, u, imp);
    let concl = mk_c_forall(&mut a, 0, ty_fast_safe, inner);
    hash_thm_concl(&a, concl)
}

/// End-to-end certification, `Core` admission, and policy scoring for a
/// Las Vegas certifying-fallback DetWasm wrapper.
#[allow(clippy::too_many_arguments)]
pub fn certify_and_admit_las_vegas_wrapper(
    core: &mut Core,
    fallback_wasm: &[u8],
    wrapper_wasm: &[u8],
    workload: &[u32],
    cost_config: &LasVegasCostConfig,
    component_costs: LasVegasComponentCosts,
    baseline_avg_fuel_x10000: u128,
    spec_const_id: u32,
    dom_const_id: u32,
) -> Result<AdmittedLasVegasWrapper, LasVegasProverError> {
    if workload.is_empty() {
        return Err(LasVegasProverError::EmptyWorkload);
    }

    // 1. Admit generic `LV_WRAP`, `LV_WRAP_SAFE`, and `ISQRT_VALIDATOR` soundness theories.
    let theory = admit_las_vegas_theory(core)
        .map_err(|e| LasVegasProverError::Core(e.to_string()))?;

    // 2. Prove & admit verified fallback `P_verified` soundness (rejects broken fallback!).
    let fallback = prove_and_admit_isqrt_fallback_soundness(
        core,
        &theory,
        fallback_wasm,
        workload,
        cost_config.max_fallback_fuel_cap,
        dom_const_id,
    )?;

    // 3. Validate emitted wrapper Wasm against `verified_io_cases` and `max_fallback_fuel_cap`.
    let wrapper_det = parse_det_wasm(wrapper_wasm).map_err(|e| LasVegasProverError::InvalidWasm {
        role: "wrapper",
        detail: format!("{e:?}"),
    })?;
    let mut observed_worst = 0u64;
    for &(x, expected_y) in &fallback.verified_io_cases {
        let run = eval_module_bytes(
            &wrapper_det,
            &x.to_le_bytes(),
            cost_config.max_fallback_fuel_cap,
        );
        match run.outcome {
            VmOutcome::Ok(Some(Val::I32(actual))) if actual == expected_y => {
                observed_worst = observed_worst.max(run.fuel_used);
            }
            VmOutcome::Ok(Some(Val::I32(actual))) => {
                return Err(LasVegasProverError::WrapperViolatesSpec {
                    input: x,
                    expected: expected_y,
                    actual,
                });
            }
            VmOutcome::Trap(trap) => {
                return Err(LasVegasProverError::WrapperTrapped { input: x, trap });
            }
            other => {
                return Err(LasVegasProverError::InvalidWasm {
                    role: "wrapper",
                    detail: format!("unexpected return outcome at x={x}: {other:?}"),
                });
            }
        }
    }

    let worst_case_fuel_bound = observed_worst
        .max(component_costs.observed_wrapper_worst_fuel)
        .max(
            component_costs
                .fast_worst_fuel
                .saturating_add(component_costs.validator_worst_fuel)
                .saturating_add(component_costs.fallback_worst_fuel)
                .saturating_add(component_costs.wrapper_overhead_fuel),
        );
    if worst_case_fuel_bound > cost_config.max_fallback_fuel_cap {
        return Err(LasVegasProverError::WorstCaseFuelExceedsCap {
            worst_case_fuel: worst_case_fuel_bound,
            max_fallback_fuel_cap: cost_config.max_fallback_fuel_cap,
        });
    }

    // 4. Admit I/O spec definition, register wrapper Wasm, and admit `Implements` + `ResourceBound`.
    let spec_def = prove_io_table_spec_def(spec_const_id, &fallback.verified_io_cases)?;
    let spec_def_thm = if core.kernel().get_thm(&spec_def.expected_thm_hash).is_some() {
        spec_def.expected_thm_hash
    } else {
        core.admit(&spec_def.holb, Relationship::Theorem)
            .map_err(|e| LasVegasProverError::Core(e.to_string()))?
            .thm_hash
    };

    let wrapper_wasm_hash = core
        .put_wasm(wrapper_wasm)
        .map_err(|e| LasVegasProverError::Core(e.to_string()))?;

    let impl_holb = prove_io_table_implements(
        &theory.logic.prelude.refs,
        spec_const_id,
        spec_def_thm,
        wrapper_wasm_hash,
        &fallback.verified_io_cases,
        worst_case_fuel_bound,
    )?;
    let wrapper_implements_thm = core
        .admit(
            &impl_holb,
            Relationship::Implements {
                spec_hash: spec_def_thm,
                module_hash: wrapper_wasm_hash,
            },
        )
        .map_err(|e| LasVegasProverError::Core(e.to_string()))?
        .thm_hash;

    let rb_holb = prove_io_table_resource_bound(
        &theory.logic.prelude.refs,
        wrapper_wasm_hash,
        &fallback.verified_io_cases,
        worst_case_fuel_bound,
    )?;
    let wrapper_resource_bound_thm = core
        .admit(
            &rb_holb,
            Relationship::ResourceBound {
                module_hash: wrapper_wasm_hash,
                max_fuel: worst_case_fuel_bound,
            },
        )
        .map_err(|e| LasVegasProverError::Core(e.to_string()))?
        .thm_hash;

    // 5. Enforce policy expected-fuel & hard worst-case cap scoring + Core theorem checks.
    let expected_fb_thm = expected_fallback_wasm_sound_thm_hash(
        fallback.fallback_wasm_hash,
        &fallback.verified_io_cases,
        fallback.fallback_fuel_bound,
    )?;
    let bundle = LasVegasProofBundle {
        wrapper_module_hash: wrapper_wasm_hash,
        generic_lv_sound_thm: Some(theory.lv_wrap_safe_sound),
        validator_sound_thm: Some(theory.isqrt_validator_sound),
        expected_validator_sound_thm: theory.isqrt_validator_sound,
        fallback_sound_thm: Some(fallback.fallback_wasm_sound_thm),
        expected_fallback_sound_thm: expected_fb_thm,
        wrapper_implements_thm: Some(wrapper_implements_thm),
        wrapper_resource_bound_thm: Some(wrapper_resource_bound_thm),
    };
    let cost_summary = score_and_verify_las_vegas_wrapper(
        core,
        cost_config,
        &bundle,
        component_costs,
        baseline_avg_fuel_x10000,
    )?;

    Ok(AdmittedLasVegasWrapper {
        theory,
        fallback,
        spec_const_id,
        spec_def_thm,
        wrapper_wasm_hash,
        wrapper_implements_thm,
        wrapper_resource_bound_thm,
        worst_case_fuel_bound,
        cost_summary,
    })
}

#[cfg(test)]
mod tests {
    use holw_core::core::Core;
    use holw_core::relation::ALLOWED_FOUNDATIONAL_AXIOMS;
    use holw_sdk::WasmBuilder;

    use super::*;

    fn test_verified_isqrt_wasm() -> Vec<u8> {
        let mut b = WasmBuilder::with_export("check");
        b.local_i32s(3);
        b.i32_const(0).local_set(1);
        b.i32_const(0).local_set(2);
        b.block_void().loop_void();
        b.local_get(1).i32_const(65_535).i32_ge_u().br_if(1);
        b.local_get(0)
            .local_get(2)
            .local_get(1)
            .i32_add()
            .local_get(1)
            .i32_add()
            .i32_const(1)
            .i32_add()
            .local_tee(3)
            .i32_lt_u()
            .br_if(1);
        b.local_get(3).local_set(2);
        b.local_get(1).i32_const(1).i32_add().local_set(1);
        b.br(0);
        b.end().end();
        b.local_get(1);
        b.finish_narrow_verified().expect("valid test fallback")
    }

    fn test_broken_fallback_wasm() -> Vec<u8> {
        let mut b = WasmBuilder::with_export("check");
        b.local_get(0); // returns x instead of isqrt(x)!
        b.finish_narrow_verified().expect("valid broken fallback")
    }

    #[test]
    fn fallback_soundness_prover_admits_verified_and_rejects_broken_fallback() {
        let mut core = Core::in_memory();
        let theory = admit_las_vegas_theory(&mut core).expect("admit base theory");
        let small_workload = [0u32, 1, 9, 10, 144, 4_096, 65_535];

        let ok_fb = prove_and_admit_isqrt_fallback_soundness(
            &mut core,
            &theory,
            &test_verified_isqrt_wasm(),
            &small_workload,
            6_000,
            C_ISQRT_WORKLOAD_DOM,
        )
        .expect("verified fallback must prove");

        assert_eq!(
            ok_fb.concrete_lv_wrap_safe_thm,
            expected_concrete_lv_wrap_safe_thm_hash(C_ISQRT_WORKLOAD_DOM).expect("expected hash")
        );
        for th in [
            ok_fb.fallback_wasm_sound_thm,
            ok_fb.fallback_domain_sound_thm,
            ok_fb.concrete_lv_wrap_safe_thm,
        ] {
            let entry = core.by_thm(&th).expect("admitted");
            assert_eq!(entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS, 0);
        }

        // Negative Control 2: broken fallback violating ISQRT_SPEC at x=9/10 must be rejected!
        let err = prove_and_admit_isqrt_fallback_soundness(
            &mut core,
            &theory,
            &test_broken_fallback_wasm(),
            &small_workload,
            6_000,
            C_ISQRT_WORKLOAD_DOM + 1,
        )
        .expect_err("broken fallback must be rejected");
        assert!(matches!(
            err,
            LasVegasProverError::FallbackViolatesSpec {
                input: 9,
                output: 9
            }
        ));
    }
}
