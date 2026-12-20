//! Generic HOL-W Las Vegas certifying-fallback combinators, total-soundness
//! theorems, concrete `isqrt` validator soundness, and formal negative-control
//! refutation theorems (PR-34).
//!
//! Every constant is introduced conservatively via `ProofOp::DefConst`, every
//! theorem uses ONLY `ALLOWED_FOUNDATIONAL_AXIOMS` and the existing 15
//! `ProofOp` variants, and this crate has zero dependency on
//! `archive-optimizers`, `archive-provers`, or `archive-policy`.
//!
//! # Key Generic Theorems
//!
//! 1. **Direct certifying fallback (`lv_wrap_sound`)**:
//!    ```text
//!    LV_WRAP P_fast D P_verified x := COND (D x (P_fast x)) (P_fast x) (P_verified x)
//!
//!    ⊢ ∀ Spec P_fast D P_verified.
//!        ((∀ x y. D x y ==> Spec x y) ∧ (∀ x. Spec x (P_verified x)))
//!        ==> (∀ x. Spec x (LV_WRAP P_fast D P_verified x))
//!    ```
//!    Notice `P_fast` has **zero** proof obligations: total `eps = 0` spec
//!    soundness follows strictly from the soundness of runtime validator `D`
//!    and verified fallback `P_verified`.
//!
//! 2. **Trap-safe / fault-aware certifying fallback (`lv_wrap_safe_sound`)**:
//!    ```text
//!    LV_WRAP_SAFE P_fast_safe D P_verified x :=
//!      COND (AND (FST (P_fast_safe x)) (D x (SND (P_fast_safe x))))
//!           (SND (P_fast_safe x))
//!           (P_verified x)
//!    ```
//!    Models guarded DetWasm fast paths returning `(fast_ok, y)` where trapped,
//!    div-by-zero, OOB, or step-budget-exhausted fast paths yield `fast_ok = FALSE`
//!    and deterministically route to `P_verified(x)` with zero proof obligations
//!    on `P_fast_safe`.
//!
//! 3. **Formal premise-necessity refutations**:
//!    - `lv_omitting_validator_soundness_unsound`: omitting `D x y ==> Spec x y`
//!      is refutable in HOL-W with zero hypotheses.
//!    - `lv_omitting_fallback_soundness_unsound`: omitting `Spec x (P_verified x)`
//!      is refutable in HOL-W with zero hypotheses.

use holw_core::core::{Core, CoreError};
use holw_core::hol::{
    ConstSig, FoundationalAxiomKind, HolArena, HolError, TermId, TermKind, TypeId, CONST_WASM_STEP,
};
use holw_core::holb::hash_thm_concl;
use holw_core::relation::Relationship;
use holw_core::sha256::Hash;
use holw_core::wasm_axioms::{SymbolicAluOp, WasmAxiomKind};
use holw_sdk::{mk_c_and, mk_c_imp, mk_c_true};

use crate::logic::{
    admit_logic, admit_or_reuse_def_const, admit_unfold_eq, mk_app2, mk_app_many, mk_c_cond,
    mk_c_false, mk_c_forall, mk_c_not, mk_forall_many, mk_fst, mk_lam, mk_lam_many, mk_snd,
    register_logic_sigs, ty_pair, LogicHashes, Step, TheoryArena, TheoryProof,
};

// ============================================================================
// Dedicated Constant ID Block (`0x300A_0000..=0x300A_00FF`)
// ============================================================================

pub const C_LV_WRAP: u32 = 0x300A_0001;
pub const C_LV_WRAP_SAFE: u32 = 0x300A_0002;

pub const C_ISQRT_SPEC: u32 = 0x300A_0010;
pub const C_ISQRT_VALIDATOR: u32 = 0x300A_0011;
pub const C_ISQRT_BROKEN_VALIDATOR: u32 = 0x300A_0012;
pub const C_ISQRT_BROKEN_FALLBACK: u32 = 0x300A_0013;

/// Strict upper bound on `y` in `ISQRT_SPEC`: `y < 65_535` guarantees that
/// both `y * y <= 65_534^2` and `(y + 1) * (y + 1) <= 65_535^2 < 2^32`
/// never overflow unsigned 32-bit arithmetic.
pub const ISQRT_MAX_ROOT_EXCLUSIVE: u32 = 65_535;

/// Admitted HOL-W theorem catalog for PR-34 Las Vegas certifying fallback.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LasVegasTheoryHashes {
    pub logic: LogicHashes,

    // Generic direct Las Vegas combinator `LV_WRAP`
    pub lv_wrap_def: Hash,
    pub lv_wrap_unfold: Hash,
    /// `⊢ ∀ Spec P_fast D P_verified. ((∀ x y. D x y ==> Spec x y) ∧ (∀ x. Spec x (P_verified x))) ==> ∀ x. Spec x (LV_WRAP P_fast D P_verified x)`
    pub lv_wrap_sound: Hash,

    // Generic trap-safe / fault-aware Las Vegas combinator `LV_WRAP_SAFE`
    pub lv_wrap_safe_def: Hash,
    pub lv_wrap_safe_unfold: Hash,
    /// `⊢ ∀ Spec P_fast_safe D P_verified. ((∀ x y. D x y ==> Spec x y) ∧ (∀ x. Spec x (P_verified x))) ==> ∀ x. Spec x (LV_WRAP_SAFE P_fast_safe D P_verified x)`
    pub lv_wrap_safe_sound: Hash,

    // Domain-restricted specializations derived via `RefThm` from the generic theorems
    pub lv_wrap_domain_sound: Hash,
    pub lv_wrap_safe_domain_sound: Hash,

    // Formal HOL-W premise-necessity refutations (zero hypotheses)
    pub lv_omitting_validator_soundness_unsound: Hash,
    pub lv_omitting_fallback_soundness_unsound: Hash,

    // Concrete `isqrt` specification and short-circuiting runtime validator `D`
    pub isqrt_spec_def: Hash,
    pub isqrt_spec_unfold: Hash,
    pub isqrt_validator_def: Hash,
    pub isqrt_validator_unfold: Hash,
    /// Universal over all `x, y : U32`: `⊢ ∀ x y. ISQRT_VALIDATOR x y ==> ISQRT_SPEC x y`
    pub isqrt_validator_sound: Hash,

    // Concrete `isqrt` instantiations of `LV_WRAP` and `LV_WRAP_SAFE` (zero obligations on `P_fast`)
    pub isqrt_lv_wrap_sound: Hash,
    pub isqrt_lv_wrap_safe_sound: Hash,

    // Concrete negative-control counterexamples for broken validator and broken fallback
    pub isqrt_broken_validator_def: Hash,
    pub isqrt_broken_validator_unfold: Hash,
    pub isqrt_broken_validator_unsound: Hash,
    pub isqrt_broken_fallback_def: Hash,
    pub isqrt_broken_fallback_unfold: Hash,
    pub isqrt_broken_fallback_violates_spec: Hash,
}

// ============================================================================
// Signature Registration & Term Builders
// ============================================================================

pub fn register_las_vegas_sigs(arena: &mut TheoryArena) {
    register_logic_sigs(arena);

    let b = arena.ty_bool();
    let tv0 = arena.ty_var(0);
    let tv1 = arena.ty_var(1);
    let ty_ab = arena.ty_fun(tv0, tv1);
    let ty_b_bool = arena.ty_fun(tv1, b);
    let ty_abb = arena.ty_fun(tv0, ty_b_bool);
    let ty_p_bool_b = ty_pair(arena, b, tv1);
    let ty_a_pb = arena.ty_fun(tv0, ty_p_bool_b);

    let lv_wrap_ty = {
        let t1 = arena.ty_fun(ty_ab, ty_ab);
        let t2 = arena.ty_fun(ty_abb, t1);
        arena.ty_fun(ty_ab, t2)
    };
    let lv_wrap_safe_ty = {
        let t1 = arena.ty_fun(ty_ab, ty_ab);
        let t2 = arena.ty_fun(ty_abb, t1);
        arena.ty_fun(ty_a_pb, t2)
    };

    arena.consts.entry(C_LV_WRAP).or_insert(ConstSig {
        ty_arity: 2,
        ty: lv_wrap_ty,
    });
    arena.consts.entry(C_LV_WRAP_SAFE).or_insert(ConstSig {
        ty_arity: 2,
        ty: lv_wrap_safe_ty,
    });

    let u = arena.ty_u32();
    let u_b = arena.ty_fun(u, b);
    let uu_b = arena.ty_fun(u, u_b);
    let u_u = arena.ty_fun(u, u);

    arena.consts.entry(C_ISQRT_SPEC).or_insert(ConstSig {
        ty_arity: 0,
        ty: uu_b,
    });
    arena.consts.entry(C_ISQRT_VALIDATOR).or_insert(ConstSig {
        ty_arity: 0,
        ty: uu_b,
    });
    arena
        .consts
        .entry(C_ISQRT_BROKEN_VALIDATOR)
        .or_insert(ConstSig {
            ty_arity: 0,
            ty: uu_b,
        });
    arena
        .consts
        .entry(C_ISQRT_BROKEN_FALLBACK)
        .or_insert(ConstSig {
            ty_arity: 0,
            ty: u_u,
        });
}

pub fn mk_wasm_step_u32(arena: &mut HolArena, op: SymbolicAluOp, a: TermId, b: TermId) -> TermId {
    let c = arena.mk_const0(CONST_WASM_STEP);
    let op_lit = arena.intern_term(TermKind::U32Lit(u32::from(op.opcode_byte())));
    mk_app_many(arena, c, &[op_lit, a, b])
}

pub fn mk_lv_wrap(
    arena: &mut HolArena,
    ty_a: TypeId,
    ty_b: TypeId,
    p_fast: TermId,
    d: TermId,
    p_ver: TermId,
    x: TermId,
) -> TermId {
    let c = arena.mk_const(C_LV_WRAP, vec![ty_a, ty_b]);
    mk_app_many(arena, c, &[p_fast, d, p_ver, x])
}

pub fn mk_lv_wrap_safe(
    arena: &mut HolArena,
    ty_a: TypeId,
    ty_b: TypeId,
    p_fast_safe: TermId,
    d: TermId,
    p_ver: TermId,
    x: TermId,
) -> TermId {
    let c = arena.mk_const(C_LV_WRAP_SAFE, vec![ty_a, ty_b]);
    mk_app_many(arena, c, &[p_fast_safe, d, p_ver, x])
}

pub fn mk_isqrt_spec_app(arena: &mut HolArena, x: TermId, y: TermId) -> TermId {
    let c = arena.mk_const0(C_ISQRT_SPEC);
    mk_app2(arena, c, x, y)
}

pub fn mk_isqrt_validator_app(arena: &mut HolArena, x: TermId, y: TermId) -> TermId {
    let c = arena.mk_const0(C_ISQRT_VALIDATOR);
    mk_app2(arena, c, x, y)
}

pub fn mk_isqrt_clauses(arena: &mut HolArena, x: TermId, y: TermId) -> (TermId, TermId, TermId) {
    let u = arena.ty_u32();
    let one = arena.intern_term(TermKind::U32Lit(1));
    let max_root = arena.intern_term(TermKind::U32Lit(ISQRT_MAX_ROOT_EXCLUSIVE));

    let lt_max = mk_wasm_step_u32(arena, SymbolicAluOp::I32LtU, y, max_root);
    let c1 = arena.mk_eq_typed(u, lt_max, one);

    let y_sq = mk_wasm_step_u32(arena, SymbolicAluOp::I32Mul, y, y);
    let ge_sq = mk_wasm_step_u32(arena, SymbolicAluOp::I32GeU, x, y_sq);
    let c2 = arena.mk_eq_typed(u, ge_sq, one);

    let y_plus_1 = mk_wasm_step_u32(arena, SymbolicAluOp::I32Add, y, one);
    let next_sq = mk_wasm_step_u32(arena, SymbolicAluOp::I32Mul, y_plus_1, y_plus_1);
    let lt_next = mk_wasm_step_u32(arena, SymbolicAluOp::I32LtU, x, next_sq);
    let c3 = arena.mk_eq_typed(u, lt_next, one);

    (c1, c2, c3)
}

fn mk_lv_wrap_rhs(arena: &mut HolArena) -> TermId {
    let b = arena.ty_bool();
    let tv0 = arena.ty_var(0);
    let tv1 = arena.ty_var(1);
    let ty_ab = arena.ty_fun(tv0, tv1);
    let ty_abb = {
        let t = arena.ty_fun(tv1, b);
        arena.ty_fun(tv0, t)
    };
    let vf = arena.mk_fvar(0, ty_ab);
    let vd = arena.mk_fvar(1, ty_abb);
    let vv = arena.mk_fvar(2, ty_ab);
    let vx = arena.mk_fvar(3, tv0);

    let fx = arena.mk_app(vf, vx);
    let d_x_fx = mk_app2(arena, vd, vx, fx);
    let vx_ver = arena.mk_app(vv, vx);
    let body = mk_c_cond(arena, tv1, d_x_fx, fx, vx_ver);
    mk_lam_many(arena, &[(0, ty_ab), (1, ty_abb), (2, ty_ab), (3, tv0)], body)
}

fn mk_lv_wrap_safe_rhs(arena: &mut HolArena) -> TermId {
    let b = arena.ty_bool();
    let tv0 = arena.ty_var(0);
    let tv1 = arena.ty_var(1);
    let ty_ab = arena.ty_fun(tv0, tv1);
    let ty_abb = {
        let t = arena.ty_fun(tv1, b);
        arena.ty_fun(tv0, t)
    };
    let ty_pb = ty_pair(arena, b, tv1);
    let ty_apb = arena.ty_fun(tv0, ty_pb);
    let vf = arena.mk_fvar(0, ty_apb);
    let vd = arena.mk_fvar(1, ty_abb);
    let vv = arena.mk_fvar(2, ty_ab);
    let vx = arena.mk_fvar(3, tv0);

    let px = arena.mk_app(vf, vx);
    let ok = mk_fst(arena, b, tv1, px);
    let y_fast = mk_snd(arena, b, tv1, px);
    let d_xy = mk_app2(arena, vd, vx, y_fast);
    let guard = mk_c_and(arena, ok, d_xy);
    let y_ver = arena.mk_app(vv, vx);
    let body = mk_c_cond(arena, tv1, guard, y_fast, y_ver);
    mk_lam_many(
        arena,
        &[(0, ty_apb), (1, ty_abb), (2, ty_ab), (3, tv0)],
        body,
    )
}

fn mk_isqrt_spec_rhs(arena: &mut HolArena) -> TermId {
    let u = arena.ty_u32();
    let vx = arena.mk_fvar(0, u);
    let vy = arena.mk_fvar(1, u);
    let (c1, c2, c3) = mk_isqrt_clauses(arena, vx, vy);
    let c23 = mk_c_and(arena, c2, c3);
    let body = mk_c_and(arena, c1, c23);
    mk_lam_many(arena, &[(0, u), (1, u)], body)
}

fn mk_isqrt_validator_rhs(arena: &mut HolArena) -> TermId {
    let b = arena.ty_bool();
    let u = arena.ty_u32();
    let vx = arena.mk_fvar(0, u);
    let vy = arena.mk_fvar(1, u);
    let (c1, c2, c3) = mk_isqrt_clauses(arena, vx, vy);
    let cf = mk_c_false(arena);
    let inner = mk_c_cond(arena, b, c2, c3, cf);
    let body = mk_c_cond(arena, b, c1, inner, cf);
    mk_lam_many(arena, &[(0, u), (1, u)], body)
}

fn mk_isqrt_broken_validator_rhs(arena: &mut HolArena) -> TermId {
    let u = arena.ty_u32();
    let vx = arena.mk_fvar(0, u);
    let vy = arena.mk_fvar(1, u);
    let one = arena.intern_term(TermKind::U32Lit(1));
    let ge = mk_wasm_step_u32(arena, SymbolicAluOp::I32GeU, vx, vy);
    let body = arena.mk_eq_typed(u, ge, one);
    mk_lam_many(arena, &[(0, u), (1, u)], body)
}

fn mk_isqrt_broken_fallback_rhs(arena: &mut HolArena) -> TermId {
    let u = arena.ty_u32();
    let vx = arena.mk_fvar(0, u);
    mk_lam(arena, 0, u, vx)
}

// ============================================================================
// Canonical Theorem Conclusion Builders & Expected Hashes
// ============================================================================

pub fn mk_lv_wrap_sound_concl(arena: &mut HolArena, ty_a: TypeId, ty_b: TypeId) -> TermId {
    let b = arena.ty_bool();
    let ty_ab = arena.ty_fun(ty_a, ty_b);
    let ty_abb = {
        let t = arena.ty_fun(ty_b, b);
        arena.ty_fun(ty_a, t)
    };
    let v_spec = arena.mk_fvar(0, ty_abb);
    let v_fast = arena.mk_fvar(1, ty_ab);
    let v_d = arena.mk_fvar(2, ty_abb);
    let v_ver = arena.mk_fvar(3, ty_ab);
    let v_x = arena.mk_fvar(4, ty_a);
    let v_y = arena.mk_fvar(5, ty_b);

    let d_xy = mk_app2(arena, v_d, v_x, v_y);
    let spec_xy = mk_app2(arena, v_spec, v_x, v_y);
    let imp_d = mk_c_imp(arena, d_xy, spec_xy);
    let hyp_d = mk_forall_many(arena, &[(4, ty_a), (5, ty_b)], imp_d);

    let ver_x = arena.mk_app(v_ver, v_x);
    let spec_ver = mk_app2(arena, v_spec, v_x, ver_x);
    let hyp_ver = mk_c_forall(arena, 4, ty_a, spec_ver);

    let hyps = mk_c_and(arena, hyp_d, hyp_ver);

    let wrap_x = mk_lv_wrap(arena, ty_a, ty_b, v_fast, v_d, v_ver, v_x);
    let spec_wrap = mk_app2(arena, v_spec, v_x, wrap_x);
    let goal = mk_c_forall(arena, 4, ty_a, spec_wrap);

    let body = mk_c_imp(arena, hyps, goal);
    mk_forall_many(
        arena,
        &[(0, ty_abb), (1, ty_ab), (2, ty_abb), (3, ty_ab)],
        body,
    )
}

pub fn mk_lv_wrap_safe_sound_concl(arena: &mut HolArena, ty_a: TypeId, ty_b: TypeId) -> TermId {
    let b = arena.ty_bool();
    let ty_ab = arena.ty_fun(ty_a, ty_b);
    let ty_abb = {
        let t = arena.ty_fun(ty_b, b);
        arena.ty_fun(ty_a, t)
    };
    let ty_pb = ty_pair(arena, b, ty_b);
    let ty_apb = arena.ty_fun(ty_a, ty_pb);

    let v_spec = arena.mk_fvar(0, ty_abb);
    let v_fast = arena.mk_fvar(1, ty_apb);
    let v_d = arena.mk_fvar(2, ty_abb);
    let v_ver = arena.mk_fvar(3, ty_ab);
    let v_x = arena.mk_fvar(4, ty_a);
    let v_y = arena.mk_fvar(5, ty_b);

    let d_xy = mk_app2(arena, v_d, v_x, v_y);
    let spec_xy = mk_app2(arena, v_spec, v_x, v_y);
    let imp_d = mk_c_imp(arena, d_xy, spec_xy);
    let hyp_d = mk_forall_many(arena, &[(4, ty_a), (5, ty_b)], imp_d);

    let ver_x = arena.mk_app(v_ver, v_x);
    let spec_ver = mk_app2(arena, v_spec, v_x, ver_x);
    let hyp_ver = mk_c_forall(arena, 4, ty_a, spec_ver);

    let hyps = mk_c_and(arena, hyp_d, hyp_ver);

    let wrap_x = mk_lv_wrap_safe(arena, ty_a, ty_b, v_fast, v_d, v_ver, v_x);
    let spec_wrap = mk_app2(arena, v_spec, v_x, wrap_x);
    let goal = mk_c_forall(arena, 4, ty_a, spec_wrap);

    let body = mk_c_imp(arena, hyps, goal);
    mk_forall_many(
        arena,
        &[(0, ty_abb), (1, ty_apb), (2, ty_abb), (3, ty_ab)],
        body,
    )
}

pub fn mk_lv_wrap_domain_sound_concl(
    arena: &mut HolArena,
    ty_a: TypeId,
    ty_b: TypeId,
    safe_fast: bool,
) -> TermId {
    let b = arena.ty_bool();
    let ty_dom = arena.ty_fun(ty_a, b);
    let ty_ab = arena.ty_fun(ty_a, ty_b);
    let ty_abb = {
        let t = arena.ty_fun(ty_b, b);
        arena.ty_fun(ty_a, t)
    };
    let ty_fast = if safe_fast {
        let ty_pb = ty_pair(arena, b, ty_b);
        arena.ty_fun(ty_a, ty_pb)
    } else {
        ty_ab
    };

    let v_dom = arena.mk_fvar(0, ty_dom);
    let v_spec = arena.mk_fvar(1, ty_abb);
    let v_fast = arena.mk_fvar(2, ty_fast);
    let v_d = arena.mk_fvar(3, ty_abb);
    let v_ver = arena.mk_fvar(4, ty_ab);
    let v_x = arena.mk_fvar(5, ty_a);
    let v_y = arena.mk_fvar(6, ty_b);

    let d_xy = mk_app2(arena, v_d, v_x, v_y);
    let spec_xy = mk_app2(arena, v_spec, v_x, v_y);
    let imp_d = mk_c_imp(arena, d_xy, spec_xy);
    let hyp_d = mk_forall_many(arena, &[(5, ty_a), (6, ty_b)], imp_d);

    let dom_x = arena.mk_app(v_dom, v_x);
    let ver_x = arena.mk_app(v_ver, v_x);
    let spec_ver = mk_app2(arena, v_spec, v_x, ver_x);
    let dom_imp_ver = mk_c_imp(arena, dom_x, spec_ver);
    let hyp_ver = mk_c_forall(arena, 5, ty_a, dom_imp_ver);

    let hyps = mk_c_and(arena, hyp_d, hyp_ver);

    let wrap_x = if safe_fast {
        mk_lv_wrap_safe(arena, ty_a, ty_b, v_fast, v_d, v_ver, v_x)
    } else {
        mk_lv_wrap(arena, ty_a, ty_b, v_fast, v_d, v_ver, v_x)
    };
    let spec_wrap = mk_app2(arena, v_spec, v_x, wrap_x);
    let dom_imp_wrap = mk_c_imp(arena, dom_x, spec_wrap);
    let goal = mk_c_forall(arena, 5, ty_a, dom_imp_wrap);

    let body = mk_c_imp(arena, hyps, goal);
    mk_forall_many(
        arena,
        &[
            (0, ty_dom),
            (1, ty_abb),
            (2, ty_fast),
            (3, ty_abb),
            (4, ty_ab),
        ],
        body,
    )
}

pub fn mk_isqrt_validator_sound_concl(arena: &mut HolArena) -> TermId {
    let u = arena.ty_u32();
    let vx = arena.mk_fvar(0, u);
    let vy = arena.mk_fvar(1, u);
    let val_xy = mk_isqrt_validator_app(arena, vx, vy);
    let spec_xy = mk_isqrt_spec_app(arena, vx, vy);
    let imp = mk_c_imp(arena, val_xy, spec_xy);
    mk_forall_many(arena, &[(0, u), (1, u)], imp)
}

pub fn mk_isqrt_lv_wrap_sound_concl(arena: &mut HolArena, safe_fast: bool) -> TermId {
    let b = arena.ty_bool();
    let u = arena.ty_u32();
    let ty_dom = arena.ty_fun(u, b);
    let ty_uu = arena.ty_fun(u, u);
    let ty_fast = if safe_fast {
        let ty_pu = ty_pair(arena, b, u);
        arena.ty_fun(u, ty_pu)
    } else {
        ty_uu
    };
    let v_dom = arena.mk_fvar(0, ty_dom);
    let v_fast = arena.mk_fvar(1, ty_fast);
    let v_ver = arena.mk_fvar(2, ty_uu);
    let v_x = arena.mk_fvar(3, u);

    let dom_x = arena.mk_app(v_dom, v_x);
    let ver_x = arena.mk_app(v_ver, v_x);
    let spec_ver = mk_isqrt_spec_app(arena, v_x, ver_x);
    let imp_ver = mk_c_imp(arena, dom_x, spec_ver);
    let hyp_ver = mk_c_forall(arena, 3, u, imp_ver);

    let c_val = arena.mk_const0(C_ISQRT_VALIDATOR);
    let wrap_x = if safe_fast {
        mk_lv_wrap_safe(arena, u, u, v_fast, c_val, v_ver, v_x)
    } else {
        mk_lv_wrap(arena, u, u, v_fast, c_val, v_ver, v_x)
    };
    let spec_wrap = mk_isqrt_spec_app(arena, v_x, wrap_x);
    let imp_wrap = mk_c_imp(arena, dom_x, spec_wrap);
    let goal = mk_c_forall(arena, 3, u, imp_wrap);

    let body = mk_c_imp(arena, hyp_ver, goal);
    mk_forall_many(arena, &[(0, ty_dom), (1, ty_fast), (2, ty_uu)], body)
}

pub fn expected_lv_wrap_sound_hash() -> Result<Hash, HolError> {
    let mut a = HolArena::new();
    let tv0 = a.ty_var(0);
    let tv1 = a.ty_var(1);
    let concl = mk_lv_wrap_sound_concl(&mut a, tv0, tv1);
    hash_thm_concl(&a, concl)
}

pub fn expected_lv_wrap_safe_sound_hash() -> Result<Hash, HolError> {
    let mut a = HolArena::new();
    let tv0 = a.ty_var(0);
    let tv1 = a.ty_var(1);
    let concl = mk_lv_wrap_safe_sound_concl(&mut a, tv0, tv1);
    hash_thm_concl(&a, concl)
}

pub fn expected_lv_wrap_domain_sound_hash() -> Result<Hash, HolError> {
    let mut a = HolArena::new();
    let tv0 = a.ty_var(0);
    let tv1 = a.ty_var(1);
    let concl = mk_lv_wrap_domain_sound_concl(&mut a, tv0, tv1, false);
    hash_thm_concl(&a, concl)
}

pub fn expected_lv_wrap_safe_domain_sound_hash() -> Result<Hash, HolError> {
    let mut a = HolArena::new();
    let tv0 = a.ty_var(0);
    let tv1 = a.ty_var(1);
    let concl = mk_lv_wrap_domain_sound_concl(&mut a, tv0, tv1, true);
    hash_thm_concl(&a, concl)
}

pub fn expected_isqrt_validator_sound_hash() -> Result<Hash, HolError> {
    let mut a = HolArena::new();
    let concl = mk_isqrt_validator_sound_concl(&mut a);
    hash_thm_concl(&a, concl)
}

pub fn expected_isqrt_lv_wrap_sound_hash() -> Result<Hash, HolError> {
    let mut a = HolArena::new();
    let concl = mk_isqrt_lv_wrap_sound_concl(&mut a, false);
    hash_thm_concl(&a, concl)
}

pub fn expected_isqrt_lv_wrap_safe_sound_hash() -> Result<Hash, HolError> {
    let mut a = HolArena::new();
    let concl = mk_isqrt_lv_wrap_sound_concl(&mut a, true);
    hash_thm_concl(&a, concl)
}

// ============================================================================
// Reusable Proof Helpers (`AluStepEval`, Concrete `ISQRT_SPEC` Discharge)
// ============================================================================

pub fn alu_eval_step(tp: &mut TheoryProof<'_>, op: SymbolicAluOp, a: u32, b: u32) -> Step {
    let u = tp.arena().ty_u32();
    let ta = tp.arena_mut().intern_term(TermKind::U32Lit(a));
    let tb = tp.arena_mut().intern_term(TermKind::U32Lit(b));
    let lhs = mk_wasm_step_u32(tp.arena_mut(), op, ta, tb);
    let rhs = tp.arena_mut().intern_term(TermKind::U32Lit(op.eval(a, b)));
    let concl = tp.arena_mut().mk_eq_typed(u, lhs, rhs);
    tp.foundational_axiom(
        FoundationalAxiomKind::Wasm(WasmAxiomKind::AluStepEval { op, a, b }),
        concl,
    )
}

/// Derive `⊢ ISQRT_SPEC (U32Lit x) (U32Lit y)` using `AluStepEval` and
/// `isqrt_spec_unfold`. Returns `Err` if `(x, y)` violates `ISQRT_SPEC`.
pub fn prove_isqrt_spec_at_lit(
    tp: &mut TheoryProof<'_>,
    h: &LasVegasTheoryHashes,
    x: u32,
    y: u32,
) -> Result<Step, String> {
    if y >= ISQRT_MAX_ROOT_EXCLUSIVE {
        return Err(format!(
            "ISQRT_SPEC violated at (x={x}, y={y}): y >= {ISQRT_MAX_ROOT_EXCLUSIVE}"
        ));
    }
    let y_sq = y.wrapping_mul(y);
    if x < y_sq {
        return Err(format!(
            "ISQRT_SPEC violated at (x={x}, y={y}): x < y*y ({y_sq})"
        ));
    }
    let y1 = y.wrapping_add(1);
    let next_sq = y1.wrapping_mul(y1);
    if x >= next_sq {
        return Err(format!(
            "ISQRT_SPEC violated at (x={x}, y={y}): x >= (y+1)^2 ({next_sq})"
        ));
    }

    let u = tp.arena().ty_u32();
    let b = tp.arena().ty_bool();
    let tx = tp.arena_mut().intern_term(TermKind::U32Lit(x));
    let ty = tp.arena_mut().intern_term(TermKind::U32Lit(y));

    // 1. `WASM_STEP I32LtU y 65535 = 1`
    let th_c1 = alu_eval_step(tp, SymbolicAluOp::I32LtU, y, ISQRT_MAX_ROOT_EXCLUSIVE);

    // 2. `WASM_STEP I32GeU x (WASM_STEP I32Mul y y) = 1`
    let th_mul_yy = alu_eval_step(tp, SymbolicAluOp::I32Mul, y, y);
    let c_step = tp.arena_mut().mk_const0(CONST_WASM_STEP);
    let op_ge = tp
        .arena_mut()
        .intern_term(TermKind::U32Lit(u32::from(SymbolicAluOp::I32GeU.opcode_byte())));
    let ge_pref = mk_app2(tp.arena_mut(), c_step, op_ge, tx);
    let th_ge_rew = tp.app_eq(ge_pref, th_mul_yy);
    let th_ge_lit = alu_eval_step(tp, SymbolicAluOp::I32GeU, x, y_sq);
    let th_c2 = tp.trans(th_ge_rew, th_ge_lit);

    // 3. `WASM_STEP I32LtU x (WASM_STEP I32Mul (WASM_STEP I32Add y 1) (WASM_STEP I32Add y 1)) = 1`
    let th_y1 = alu_eval_step(tp, SymbolicAluOp::I32Add, y, 1);
    let op_mul = tp
        .arena_mut()
        .intern_term(TermKind::U32Lit(u32::from(SymbolicAluOp::I32Mul.opcode_byte())));
    let mul_c = tp.arena_mut().mk_app(c_step, op_mul);
    let th_mul_rew = tp.app2_eq(mul_c, th_y1, th_y1);
    let th_mul_lit = alu_eval_step(tp, SymbolicAluOp::I32Mul, y1, y1);
    let th_next_sq = tp.trans(th_mul_rew, th_mul_lit);

    let op_lt = tp
        .arena_mut()
        .intern_term(TermKind::U32Lit(u32::from(SymbolicAluOp::I32LtU.opcode_byte())));
    let lt_pref = mk_app2(tp.arena_mut(), c_step, op_lt, tx);
    let th_lt_rew = tp.app_eq(lt_pref, th_next_sq);
    let th_lt_lit = alu_eval_step(tp, SymbolicAluOp::I32LtU, x, next_sq);
    let th_c3 = tp.trans(th_lt_rew, th_lt_lit);

    let th_c23 = tp.conj(&h.logic, th_c2, th_c3);
    let th_all = tp.conj(&h.logic, th_c1, th_c23);

    // Fold back via `isqrt_spec_unfold`
    let unfold_schema = {
        let vx = tp.arena_mut().mk_fvar(0, u);
        let vy = tp.arena_mut().mk_fvar(1, u);
        let lhs = mk_isqrt_spec_app(tp.arena_mut(), vx, vy);
        let (c1, c2, c3) = mk_isqrt_clauses(tp.arena_mut(), vx, vy);
        let c23 = mk_c_and(tp.arena_mut(), c2, c3);
        let rhs = mk_c_and(tp.arena_mut(), c1, c23);
        tp.arena_mut().mk_eq_typed(b, lhs, rhs)
    };
    let unf_r = tp.ref_thm_concl(h.isqrt_spec_unfold, unfold_schema);
    let unf_inst = tp.inst_term(unf_r, vec![(0, u, tx), (1, u, ty)]);
    Ok(tp.eq_mp_rev(unf_inst, th_all))
}

// ============================================================================
// Theorem Admission Entrypoint
// ============================================================================

/// Conservatively admit all PR-34 Las Vegas certifying-fallback constants and
/// theorems into `Core` using ONLY `DefConst` and `ALLOWED_FOUNDATIONAL_AXIOMS`.
pub fn admit_las_vegas_theory(core: &mut Core) -> Result<LasVegasTheoryHashes, CoreError> {
    let logic = admit_logic(core)?;

    // 1. Direct `LV_WRAP` definition & unfold
    let lv_wrap_def = admit_or_reuse_def_const(
        core,
        C_LV_WRAP,
        2,
        register_las_vegas_sigs,
        mk_lv_wrap_rhs,
    )?;
    let lv_wrap_unfold = admit_unfold_eq(
        core,
        C_LV_WRAP,
        2,
        lv_wrap_def,
        |a| {
            let b = a.ty_bool();
            let tv0 = a.ty_var(0);
            let tv1 = a.ty_var(1);
            let ty_ab = a.ty_fun(tv0, tv1);
            let ty_abb = {
                let t = a.ty_fun(tv1, b);
                a.ty_fun(tv0, t)
            };
            vec![ty_ab, ty_abb, ty_ab, tv0]
        },
        register_las_vegas_sigs,
        mk_lv_wrap_rhs,
    )?;

    // 2. Generic total-soundness theorem `lv_wrap_sound`
    let lv_wrap_sound = prove_and_admit_lv_wrap_sound(core, &logic, lv_wrap_unfold)?;

    // 3. Trap-safe / fault-aware `LV_WRAP_SAFE` definition & unfold
    let lv_wrap_safe_def = admit_or_reuse_def_const(
        core,
        C_LV_WRAP_SAFE,
        2,
        register_las_vegas_sigs,
        mk_lv_wrap_safe_rhs,
    )?;
    let lv_wrap_safe_unfold = admit_unfold_eq(
        core,
        C_LV_WRAP_SAFE,
        2,
        lv_wrap_safe_def,
        |a| {
            let b = a.ty_bool();
            let tv0 = a.ty_var(0);
            let tv1 = a.ty_var(1);
            let ty_ab = a.ty_fun(tv0, tv1);
            let ty_abb = {
                let t = a.ty_fun(tv1, b);
                a.ty_fun(tv0, t)
            };
            let ty_pb = ty_pair(a, b, tv1);
            let ty_apb = a.ty_fun(tv0, ty_pb);
            vec![ty_apb, ty_abb, ty_ab, tv0]
        },
        register_las_vegas_sigs,
        mk_lv_wrap_safe_rhs,
    )?;

    // 4. Generic trap-safe total-soundness theorem `lv_wrap_safe_sound`
    let lv_wrap_safe_sound = prove_and_admit_lv_wrap_safe_sound(core, &logic, lv_wrap_safe_unfold)?;

    // 5. Domain-restricted specializations citing `lv_wrap_sound` / `lv_wrap_safe_sound` via `RefThm`
    let lv_wrap_domain_sound =
        prove_and_admit_lv_wrap_domain_sound(core, &logic, lv_wrap_sound, false)?;
    let lv_wrap_safe_domain_sound =
        prove_and_admit_lv_wrap_domain_sound(core, &logic, lv_wrap_safe_sound, true)?;

    // 6. Formal HOL-W premise-necessity refutations (zero hypotheses)
    let lv_omitting_validator_soundness_unsound =
        prove_and_admit_omitting_validator_unsound(core, &logic, lv_wrap_unfold)?;
    let lv_omitting_fallback_soundness_unsound =
        prove_and_admit_omitting_fallback_unsound(core, &logic, lv_wrap_unfold)?;

    // 7. Concrete `ISQRT_SPEC` and short-circuiting runtime validator `ISQRT_VALIDATOR`
    let isqrt_spec_def = admit_or_reuse_def_const(
        core,
        C_ISQRT_SPEC,
        0,
        register_las_vegas_sigs,
        mk_isqrt_spec_rhs,
    )?;
    let isqrt_spec_unfold = admit_unfold_eq(
        core,
        C_ISQRT_SPEC,
        0,
        isqrt_spec_def,
        |a| vec![a.ty_u32(), a.ty_u32()],
        register_las_vegas_sigs,
        mk_isqrt_spec_rhs,
    )?;

    let isqrt_validator_def = admit_or_reuse_def_const(
        core,
        C_ISQRT_VALIDATOR,
        0,
        register_las_vegas_sigs,
        mk_isqrt_validator_rhs,
    )?;
    let isqrt_validator_unfold = admit_unfold_eq(
        core,
        C_ISQRT_VALIDATOR,
        0,
        isqrt_validator_def,
        |a| vec![a.ty_u32(), a.ty_u32()],
        register_las_vegas_sigs,
        mk_isqrt_validator_rhs,
    )?;

    let isqrt_validator_sound = prove_and_admit_isqrt_validator_sound(
        core,
        &logic,
        isqrt_spec_unfold,
        isqrt_validator_unfold,
    )?;

    // 8. Concrete `ISQRT` instantiations of `LV_WRAP` & `LV_WRAP_SAFE`
    let isqrt_lv_wrap_sound = prove_and_admit_isqrt_lv_wrap_sound(
        core,
        &logic,
        lv_wrap_domain_sound,
        isqrt_validator_sound,
        false,
    )?;
    let isqrt_lv_wrap_safe_sound = prove_and_admit_isqrt_lv_wrap_sound(
        core,
        &logic,
        lv_wrap_safe_domain_sound,
        isqrt_validator_sound,
        true,
    )?;

    // 9. Concrete broken validator & broken fallback counterexample theorems
    let isqrt_broken_validator_def = admit_or_reuse_def_const(
        core,
        C_ISQRT_BROKEN_VALIDATOR,
        0,
        register_las_vegas_sigs,
        mk_isqrt_broken_validator_rhs,
    )?;
    let isqrt_broken_validator_unfold = admit_unfold_eq(
        core,
        C_ISQRT_BROKEN_VALIDATOR,
        0,
        isqrt_broken_validator_def,
        |a| vec![a.ty_u32(), a.ty_u32()],
        register_las_vegas_sigs,
        mk_isqrt_broken_validator_rhs,
    )?;
    let isqrt_broken_validator_unsound = prove_and_admit_broken_validator_unsound(
        core,
        &logic,
        isqrt_spec_unfold,
        isqrt_broken_validator_unfold,
    )?;

    let isqrt_broken_fallback_def = admit_or_reuse_def_const(
        core,
        C_ISQRT_BROKEN_FALLBACK,
        0,
        register_las_vegas_sigs,
        mk_isqrt_broken_fallback_rhs,
    )?;
    let isqrt_broken_fallback_unfold = admit_unfold_eq(
        core,
        C_ISQRT_BROKEN_FALLBACK,
        0,
        isqrt_broken_fallback_def,
        |a| vec![a.ty_u32()],
        register_las_vegas_sigs,
        mk_isqrt_broken_fallback_rhs,
    )?;
    let isqrt_broken_fallback_violates_spec = prove_and_admit_broken_fallback_violates_spec(
        core,
        &logic,
        isqrt_spec_unfold,
        isqrt_broken_fallback_unfold,
    )?;

    Ok(LasVegasTheoryHashes {
        logic,
        lv_wrap_def,
        lv_wrap_unfold,
        lv_wrap_sound,
        lv_wrap_safe_def,
        lv_wrap_safe_unfold,
        lv_wrap_safe_sound,
        lv_wrap_domain_sound,
        lv_wrap_safe_domain_sound,
        lv_omitting_validator_soundness_unsound,
        lv_omitting_fallback_soundness_unsound,
        isqrt_spec_def,
        isqrt_spec_unfold,
        isqrt_validator_def,
        isqrt_validator_unfold,
        isqrt_validator_sound,
        isqrt_lv_wrap_sound,
        isqrt_lv_wrap_safe_sound,
        isqrt_broken_validator_def,
        isqrt_broken_validator_unfold,
        isqrt_broken_validator_unsound,
        isqrt_broken_fallback_def,
        isqrt_broken_fallback_unfold,
        isqrt_broken_fallback_violates_spec,
    })
}

// ============================================================================
// Internal Proof Builders
// ============================================================================

fn prove_and_admit_lv_wrap_sound(
    core: &mut Core,
    l: &LogicHashes,
    lv_wrap_unfold: Hash,
) -> Result<Hash, CoreError> {
    let mut a = TheoryArena::new();
    register_las_vegas_sigs(&mut a);

    let b = a.ty_bool();
    let tv0 = a.ty_var(0);
    let tv1 = a.ty_var(1);
    let ty_ab = a.ty_fun(tv0, tv1);
    let ty_abb = {
        let t = a.ty_fun(tv1, b);
        a.ty_fun(tv0, t)
    };

    let v_spec = a.mk_fvar(0, ty_abb);
    let v_fast = a.mk_fvar(1, ty_ab);
    let v_d = a.mk_fvar(2, ty_abb);
    let v_ver = a.mk_fvar(3, ty_ab);
    let v_x = a.mk_fvar(4, tv0);
    let v_y = a.mk_fvar(5, tv1);
    let v_b = a.mk_fvar(6, b);

    let hyp_d = {
        let d_xy = mk_app2(&mut a, v_d, v_x, v_y);
        let spec_xy = mk_app2(&mut a, v_spec, v_x, v_y);
        let imp = mk_c_imp(&mut a, d_xy, spec_xy);
        mk_forall_many(&mut a, &[(4, tv0), (5, tv1)], imp)
    };
    let hyp_ver = {
        let ver_x = a.mk_app(v_ver, v_x);
        let spec_vx = mk_app2(&mut a, v_spec, v_x, ver_x);
        mk_c_forall(&mut a, 4, tv0, spec_vx)
    };
    let hyps = mk_c_and(&mut a, hyp_d, hyp_ver);

    let y_fast = a.mk_app(v_fast, v_x);
    let b_cond = mk_app2(&mut a, v_d, v_x, y_fast);
    let y_ver = a.mk_app(v_ver, v_x);
    let spec_x = a.mk_app(v_spec, v_x);
    let ct = mk_c_true(&mut a);
    let cf = mk_c_false(&mut a);

    let pred = {
        let eq_b = a.mk_eq_typed(b, b_cond, v_b);
        let cond_b = mk_c_cond(&mut a, tv1, v_b, y_fast, y_ver);
        let spec_c = a.mk_app(spec_x, cond_b);
        let body = mk_c_imp(&mut a, eq_b, spec_c);
        mk_lam(&mut a, 6, b, body)
    };
    let eq_t = a.mk_eq_typed(b, b_cond, ct);
    let eq_f = a.mk_eq_typed(b, b_cond, cf);

    let unfold_schema = {
        let f0 = a.mk_fvar(0, ty_ab);
        let d1 = a.mk_fvar(1, ty_abb);
        let v2 = a.mk_fvar(2, ty_ab);
        let x3 = a.mk_fvar(3, tv0);
        let lhs = mk_lv_wrap(&mut a, tv0, tv1, f0, d1, v2, x3);
        let f0x = a.mk_app(f0, x3);
        let d_f0x = mk_app2(&mut a, d1, x3, f0x);
        let v2x = a.mk_app(v2, x3);
        let rhs = mk_c_cond(&mut a, tv1, d_f0x, f0x, v2x);
        a.mk_eq_typed(tv1, lhs, rhs)
    };

    let mut tp = TheoryProof::new(&mut a);
    let a_hyps = tp.assume(hyps);
    let h_d = tp.conj_l(l, a_hyps);
    let h_ver = tp.conj_r(l, a_hyps);

    // Case TRUE: `b_cond = TRUE ==> Spec x (COND TRUE y_fast y_ver)`
    let case_t = {
        let a_eq_t = tp.assume(eq_t);
        let t_eq_bc = tp.sym(a_eq_t);
        let tr = tp.truth(l);
        let d_xy = tp.eq_mp(t_eq_bc, tr);
        let h_d_x = tp.forall_elim(l, h_d, v_x);
        let h_d_xy = tp.forall_elim(l, h_d_x, y_fast);
        let spec_yf = tp.mp(l, h_d_xy, d_xy);
        let ct_eq = tp.cond_true_step(l, tv1, y_fast, y_ver);
        let ct_sym = tp.sym(ct_eq);
        let eq_sp = tp.app_eq(spec_x, ct_sym);
        let goal_t = tp.eq_mp(eq_sp, spec_yf);
        tp.disch(l, eq_t, goal_t)
    };

    // Case FALSE: `b_cond = FALSE ==> Spec x (COND FALSE y_fast y_ver)`
    let case_f = {
        let spec_yv = tp.forall_elim(l, h_ver, v_x);
        let cf_eq = tp.cond_false_step(l, tv1, y_fast, y_ver);
        let cf_sym = tp.sym(cf_eq);
        let eq_sp = tp.app_eq(spec_x, cf_sym);
        let goal_f = tp.eq_mp(eq_sp, spec_yv);
        tp.disch(l, eq_f, goal_f)
    };

    let all_b = tp.bool_ind_step(l, pred, case_t, case_f);
    let at_bc = tp.forall_elim(l, all_b, b_cond);
    let r_bc = tp.refl(b_cond);
    let spec_cond = tp.mp(l, at_bc, r_bc);

    let unf_r = tp.ref_thm_concl(lv_wrap_unfold, unfold_schema);
    let unf_inst = tp.inst_term(
        unf_r,
        vec![
            (0, ty_ab, v_fast),
            (1, ty_abb, v_d),
            (2, ty_ab, v_ver),
            (3, tv0, v_x),
        ],
    );
    let unf_sym = tp.sym(unf_inst);
    let eq_wrap = tp.app_eq(spec_x, unf_sym);
    let spec_wrap = tp.eq_mp(eq_wrap, spec_cond);

    let all_x = tp.forall_intro(l, 4, tv0, spec_wrap);
    let imp_th = tp.disch(l, hyps, all_x);
    let _ = tp.forall_intro_many(l, &[(0, ty_abb), (1, ty_ab), (2, ty_abb), (3, ty_ab)], imp_th);

    let holb = tp.encode_holb()?;
    Ok(core.admit(&holb, Relationship::Theorem)?.thm_hash)
}

fn prove_and_admit_lv_wrap_safe_sound(
    core: &mut Core,
    l: &LogicHashes,
    lv_wrap_safe_unfold: Hash,
) -> Result<Hash, CoreError> {
    let mut a = TheoryArena::new();
    register_las_vegas_sigs(&mut a);

    let b = a.ty_bool();
    let tv0 = a.ty_var(0);
    let tv1 = a.ty_var(1);
    let ty_ab = a.ty_fun(tv0, tv1);
    let ty_abb = {
        let t = a.ty_fun(tv1, b);
        a.ty_fun(tv0, t)
    };
    let ty_pb = ty_pair(&mut a, b, tv1);
    let ty_apb = a.ty_fun(tv0, ty_pb);

    let v_spec = a.mk_fvar(0, ty_abb);
    let v_fast = a.mk_fvar(1, ty_apb);
    let v_d = a.mk_fvar(2, ty_abb);
    let v_ver = a.mk_fvar(3, ty_ab);
    let v_x = a.mk_fvar(4, tv0);
    let v_y = a.mk_fvar(5, tv1);
    let v_b = a.mk_fvar(6, b);

    let hyp_d = {
        let d_xy = mk_app2(&mut a, v_d, v_x, v_y);
        let spec_xy = mk_app2(&mut a, v_spec, v_x, v_y);
        let imp = mk_c_imp(&mut a, d_xy, spec_xy);
        mk_forall_many(&mut a, &[(4, tv0), (5, tv1)], imp)
    };
    let hyp_ver = {
        let ver_x = a.mk_app(v_ver, v_x);
        let spec_vx = mk_app2(&mut a, v_spec, v_x, ver_x);
        mk_c_forall(&mut a, 4, tv0, spec_vx)
    };
    let hyps = mk_c_and(&mut a, hyp_d, hyp_ver);

    let px = a.mk_app(v_fast, v_x);
    let ok = mk_fst(&mut a, b, tv1, px);
    let y_fast = mk_snd(&mut a, b, tv1, px);
    let d_xy = mk_app2(&mut a, v_d, v_x, y_fast);
    let b_cond = mk_c_and(&mut a, ok, d_xy);
    let y_ver = a.mk_app(v_ver, v_x);
    let spec_x = a.mk_app(v_spec, v_x);
    let ct = mk_c_true(&mut a);
    let cf = mk_c_false(&mut a);

    let pred = {
        let eq_b = a.mk_eq_typed(b, b_cond, v_b);
        let cond_b = mk_c_cond(&mut a, tv1, v_b, y_fast, y_ver);
        let spec_c = a.mk_app(spec_x, cond_b);
        let body = mk_c_imp(&mut a, eq_b, spec_c);
        mk_lam(&mut a, 6, b, body)
    };
    let eq_t = a.mk_eq_typed(b, b_cond, ct);
    let eq_f = a.mk_eq_typed(b, b_cond, cf);

    let unfold_schema = {
        let f0 = a.mk_fvar(0, ty_apb);
        let d1 = a.mk_fvar(1, ty_abb);
        let v2 = a.mk_fvar(2, ty_ab);
        let x3 = a.mk_fvar(3, tv0);
        let lhs = mk_lv_wrap_safe(&mut a, tv0, tv1, f0, d1, v2, x3);
        let f0x = a.mk_app(f0, x3);
        let ok0 = mk_fst(&mut a, b, tv1, f0x);
        let y0 = mk_snd(&mut a, b, tv1, f0x);
        let d0 = mk_app2(&mut a, d1, x3, y0);
        let g0 = mk_c_and(&mut a, ok0, d0);
        let v2x = a.mk_app(v2, x3);
        let rhs = mk_c_cond(&mut a, tv1, g0, y0, v2x);
        a.mk_eq_typed(tv1, lhs, rhs)
    };

    let mut tp = TheoryProof::new(&mut a);
    let a_hyps = tp.assume(hyps);
    let h_d = tp.conj_l(l, a_hyps);
    let h_ver = tp.conj_r(l, a_hyps);

    // Case TRUE: `AND ok (D x y_fast) = TRUE ==> Spec x (COND TRUE y_fast y_ver)`
    let case_t = {
        let a_eq_t = tp.assume(eq_t);
        let t_eq_bc = tp.sym(a_eq_t);
        let tr = tp.truth(l);
        let both_ok_d = tp.eq_mp(t_eq_bc, tr);
        let d_th = tp.conj_r(l, both_ok_d);
        let h_d_x = tp.forall_elim(l, h_d, v_x);
        let h_d_xy = tp.forall_elim(l, h_d_x, y_fast);
        let spec_yf = tp.mp(l, h_d_xy, d_th);
        let ct_eq = tp.cond_true_step(l, tv1, y_fast, y_ver);
        let ct_sym = tp.sym(ct_eq);
        let eq_sp = tp.app_eq(spec_x, ct_sym);
        let goal_t = tp.eq_mp(eq_sp, spec_yf);
        tp.disch(l, eq_t, goal_t)
    };

    // Case FALSE: `AND ok (D x y_fast) = FALSE ==> Spec x (COND FALSE y_fast y_ver)`
    let case_f = {
        let spec_yv = tp.forall_elim(l, h_ver, v_x);
        let cf_eq = tp.cond_false_step(l, tv1, y_fast, y_ver);
        let cf_sym = tp.sym(cf_eq);
        let eq_sp = tp.app_eq(spec_x, cf_sym);
        let goal_f = tp.eq_mp(eq_sp, spec_yv);
        tp.disch(l, eq_f, goal_f)
    };

    let all_b = tp.bool_ind_step(l, pred, case_t, case_f);
    let at_bc = tp.forall_elim(l, all_b, b_cond);
    let r_bc = tp.refl(b_cond);
    let spec_cond = tp.mp(l, at_bc, r_bc);

    let unf_r = tp.ref_thm_concl(lv_wrap_safe_unfold, unfold_schema);
    let unf_inst = tp.inst_term(
        unf_r,
        vec![
            (0, ty_apb, v_fast),
            (1, ty_abb, v_d),
            (2, ty_ab, v_ver),
            (3, tv0, v_x),
        ],
    );
    let unf_sym = tp.sym(unf_inst);
    let eq_wrap = tp.app_eq(spec_x, unf_sym);
    let spec_wrap = tp.eq_mp(eq_wrap, spec_cond);

    let all_x = tp.forall_intro(l, 4, tv0, spec_wrap);
    let imp_th = tp.disch(l, hyps, all_x);
    let _ = tp.forall_intro_many(
        l,
        &[(0, ty_abb), (1, ty_apb), (2, ty_abb), (3, ty_ab)],
        imp_th,
    );

    let holb = tp.encode_holb()?;
    Ok(core.admit(&holb, Relationship::Theorem)?.thm_hash)
}

fn prove_and_admit_lv_wrap_domain_sound(
    core: &mut Core,
    l: &LogicHashes,
    generic_sound_hash: Hash,
    safe_fast: bool,
) -> Result<Hash, CoreError> {
    let mut a = TheoryArena::new();
    register_las_vegas_sigs(&mut a);

    let b = a.ty_bool();
    let tv0 = a.ty_var(0);
    let tv1 = a.ty_var(1);
    let ty_dom = a.ty_fun(tv0, b);
    let ty_ab = a.ty_fun(tv0, tv1);
    let ty_abb = {
        let t = a.ty_fun(tv1, b);
        a.ty_fun(tv0, t)
    };
    let ty_fast = if safe_fast {
        let ty_pb = ty_pair(&mut a, b, tv1);
        a.ty_fun(tv0, ty_pb)
    } else {
        ty_ab
    };

    let v_dom = a.mk_fvar(0, ty_dom);
    let v_spec = a.mk_fvar(1, ty_abb);
    let v_fast = a.mk_fvar(2, ty_fast);
    let v_d = a.mk_fvar(3, ty_abb);
    let v_ver = a.mk_fvar(4, ty_ab);
    let v_x = a.mk_fvar(5, tv0);
    let v_y = a.mk_fvar(6, tv1);

    let hyp_d = {
        let d_xy = mk_app2(&mut a, v_d, v_x, v_y);
        let spec_xy = mk_app2(&mut a, v_spec, v_x, v_y);
        let imp = mk_c_imp(&mut a, d_xy, spec_xy);
        mk_forall_many(&mut a, &[(5, tv0), (6, tv1)], imp)
    };
    let dom_x = a.mk_app(v_dom, v_x);
    let ver_x = a.mk_app(v_ver, v_x);
    let hyp_ver = {
        let spec_vx = mk_app2(&mut a, v_spec, v_x, ver_x);
        let imp = mk_c_imp(&mut a, dom_x, spec_vx);
        mk_c_forall(&mut a, 5, tv0, imp)
    };
    let hyps = mk_c_and(&mut a, hyp_d, hyp_ver);

    // Instantiated specification `Spec' := λ x y. Dom x ==> Spec x y`
    let spec_dom_lam = {
        let vx = a.mk_fvar(10, tv0);
        let vy = a.mk_fvar(11, tv1);
        let dx = a.mk_app(v_dom, vx);
        let sxy = mk_app2(&mut a, v_spec, vx, vy);
        let imp = mk_c_imp(&mut a, dx, sxy);
        mk_lam_many(&mut a, &[(10, tv0), (11, tv1)], imp)
    };

    let generic_concl = if safe_fast {
        mk_lv_wrap_safe_sound_concl(&mut a, tv0, tv1)
    } else {
        mk_lv_wrap_sound_concl(&mut a, tv0, tv1)
    };
    let d_xy_tm = mk_app2(&mut a, v_d, v_x, v_y);
    let wrap_x = if safe_fast {
        mk_lv_wrap_safe(&mut a, tv0, tv1, v_fast, v_d, v_ver, v_x)
    } else {
        mk_lv_wrap(&mut a, tv0, tv1, v_fast, v_d, v_ver, v_x)
    };

    let mut tp = TheoryProof::new(&mut a);
    let a_hyps = tp.assume(hyps);
    let h_d = tp.conj_l(l, a_hyps);
    let h_ver = tp.conj_r(l, a_hyps);

    // 1. `∀ x y. D x y ==> Spec' x y`
    let h_d_prime = {
        let a_d = tp.assume(d_xy_tm);
        let s1 = tp.forall_elim(l, h_d, v_x);
        let s2 = tp.forall_elim(l, s1, v_y);
        let spec_xy = tp.mp(l, s2, a_d);
        let dom_imp = tp.disch(l, dom_x, spec_xy);
        let beta_sp = tp.beta_n(spec_dom_lam, &[v_x, v_y]);
        let folded = tp.eq_mp_rev(beta_sp, dom_imp);
        let imp = tp.disch(l, d_xy_tm, folded);
        tp.forall_intro_many(l, &[(5, tv0), (6, tv1)], imp)
    };

    // 2. `∀ x. Spec' x (P_verified x)`
    let h_ver_prime = {
        let dom_imp = tp.forall_elim(l, h_ver, v_x);
        let beta_sp = tp.beta_n(spec_dom_lam, &[v_x, ver_x]);
        let folded = tp.eq_mp_rev(beta_sp, dom_imp);
        tp.forall_intro(l, 5, tv0, folded)
    };

    // 3. Instantiate generic `lv_wrap_sound` / `lv_wrap_safe_sound` via `RefThm`
    let gen_ref = tp.ref_thm_concl(generic_sound_hash, generic_concl);
    let gen_inst = tp.forall_elim_many(l, gen_ref, &[spec_dom_lam, v_fast, v_d, v_ver]);
    let both_prime = tp.conj(l, h_d_prime, h_ver_prime);
    let all_wrap_prime = tp.mp(l, gen_inst, both_prime);

    // 4. Beta-reduce back to `∀ x. Dom x ==> Spec x (LV_WRAP... x)`
    let at_x = tp.forall_elim(l, all_wrap_prime, v_x);
    let beta_wrap = tp.beta_n(spec_dom_lam, &[v_x, wrap_x]);
    let unwrapped = tp.eq_mp(beta_wrap, at_x);
    let all_x = tp.forall_intro(l, 5, tv0, unwrapped);
    let imp_th = tp.disch(l, hyps, all_x);
    let _ = tp.forall_intro_many(
        l,
        &[
            (0, ty_dom),
            (1, ty_abb),
            (2, ty_fast),
            (3, ty_abb),
            (4, ty_ab),
        ],
        imp_th,
    );

    let holb = tp.encode_holb()?;
    Ok(core.admit(&holb, Relationship::Theorem)?.thm_hash)
}

fn prove_and_admit_omitting_validator_unsound(
    core: &mut Core,
    l: &LogicHashes,
    lv_wrap_unfold: Hash,
) -> Result<Hash, CoreError> {
    let mut a = TheoryArena::new();
    register_las_vegas_sigs(&mut a);

    let b = a.ty_bool();
    let ty_bb = a.ty_fun(b, b);
    let ty_bbb = a.ty_fun(b, ty_bb);
    let ct = mk_c_true(&mut a);
    let cf = mk_c_false(&mut a);

    let v_spec = a.mk_fvar(0, ty_bbb);
    let v_fast = a.mk_fvar(1, ty_bb);
    let v_d = a.mk_fvar(2, ty_bbb);
    let v_ver = a.mk_fvar(3, ty_bb);
    let v_x = a.mk_fvar(4, b);

    let claim = {
        let ver_x = a.mk_app(v_ver, v_x);
        let sp_ver = mk_app2(&mut a, v_spec, v_x, ver_x);
        let hyp_ver = mk_c_forall(&mut a, 4, b, sp_ver);
        let wrap_x = mk_lv_wrap(&mut a, b, b, v_fast, v_d, v_ver, v_x);
        let sp_wrap = mk_app2(&mut a, v_spec, v_x, wrap_x);
        let goal = mk_c_forall(&mut a, 4, b, sp_wrap);
        let imp = mk_c_imp(&mut a, hyp_ver, goal);
        mk_forall_many(
            &mut a,
            &[(0, ty_bbb), (1, ty_bb), (2, ty_bbb), (3, ty_bb)],
            imp,
        )
    };

    // Counterexample witnesses: Spec = \x y. y, P_fast = \x. FALSE, D = \x y. TRUE, P_ver = \x. TRUE
    let w_spec = {
        let vy = a.mk_fvar(11, b);
        mk_lam_many(&mut a, &[(10, b), (11, b)], vy)
    };
    let w_fast = mk_lam(&mut a, 10, b, cf);
    let w_d = mk_lam_many(&mut a, &[(10, b), (11, b)], ct);
    let w_ver = mk_lam(&mut a, 10, b, ct);

    let tv0 = a.ty_var(0);
    let tv1 = a.ty_var(1);
    let ty_ab_p = a.ty_fun(tv0, tv1);
    let ty_abb_p = {
        let t = a.ty_fun(tv1, b);
        a.ty_fun(tv0, t)
    };
    let unfold_poly = {
        let f0 = a.mk_fvar(0, ty_ab_p);
        let d1 = a.mk_fvar(1, ty_abb_p);
        let v2 = a.mk_fvar(2, ty_ab_p);
        let x3 = a.mk_fvar(3, tv0);
        let lhs = mk_lv_wrap(&mut a, tv0, tv1, f0, d1, v2, x3);
        let f0x = a.mk_app(f0, x3);
        let d_f0x = mk_app2(&mut a, d1, x3, f0x);
        let v2x = a.mk_app(v2, x3);
        let rhs = mk_c_cond(&mut a, tv1, d_f0x, f0x, v2x);
        a.mk_eq_typed(tv1, lhs, rhs)
    };

    let mut tp = TheoryProof::new(&mut a);
    let a_claim = tp.assume(claim);
    let inst_claim = tp.forall_elim_many(l, a_claim, &[w_spec, w_fast, w_d, w_ver]);

    // Prove `∀ x. w_spec x (w_ver x)`
    let hyp_ok = {
        let vx = tp.arena_mut().mk_fvar(4, b);
        let vx_ver = tp.arena_mut().mk_app(w_ver, vx);
        let b1 = tp.beta_n(w_spec, &[vx, vx_ver]); // w_spec x (w_ver x) = w_ver x
        let b2 = tp.beta(w_ver, vx); // w_ver x = TRUE
        let eq_t = tp.trans(b1, b2);
        let tr = tp.truth(l);
        let th_x = tp.eq_mp_rev(eq_t, tr);
        tp.forall_intro(l, 4, b, th_x)
    };

    let all_wrap = tp.mp(l, inst_claim, hyp_ok);
    let at_true = tp.forall_elim(l, all_wrap, ct); // w_spec TRUE (LV_WRAP w_fast w_d w_ver TRUE)

    // Reduce `w_spec TRUE (LV_WRAP w_fast w_d w_ver TRUE) = FALSE`
    let wrap_t = mk_lv_wrap(tp.arena_mut(), b, b, w_fast, w_d, w_ver, ct);
    let b_sp = tp.beta_n(w_spec, &[ct, wrap_t]);
    let th_wrap = tp.eq_mp(b_sp, at_true);

    let unf_p = tp.ref_thm_concl(lv_wrap_unfold, unfold_poly);
    let unf_b = tp.inst_type(unf_p, vec![(0, b), (1, b)]);
    let unf_w = tp.inst_term(
        unf_b,
        vec![
            (0, ty_bb, w_fast),
            (1, ty_bbb, w_d),
            (2, ty_bb, w_ver),
            (3, b, ct),
        ],
    );
    let fast_t = tp.arena_mut().mk_app(w_fast, ct);
    let b_d = tp.beta_n(w_d, &[ct, fast_t]); // w_d TRUE (w_fast TRUE) = TRUE
    let b_f = tp.beta(w_fast, ct); // w_fast TRUE = FALSE
    let b_v = tp.beta(w_ver, ct); // w_ver TRUE = TRUE
    let cond_c = tp.arena_mut().mk_const(crate::logic::C_COND, vec![b]);
    let cond_rew = tp.app_many_eq(cond_c, &[b_d, b_f, b_v]);
    let cond_t = tp.cond_true_step(l, b, cf, ct);
    let wrap_eq_f = tp.trans_chain(&[unf_w, cond_rew, cond_t]);
    let fals = tp.eq_mp(wrap_eq_f, th_wrap);
    let _ = tp.not_intro(l, claim, fals);

    let holb = tp.encode_holb()?;
    Ok(core.admit(&holb, Relationship::Theorem)?.thm_hash)
}

fn prove_and_admit_omitting_fallback_unsound(
    core: &mut Core,
    l: &LogicHashes,
    lv_wrap_unfold: Hash,
) -> Result<Hash, CoreError> {
    let mut a = TheoryArena::new();
    register_las_vegas_sigs(&mut a);

    let b = a.ty_bool();
    let ty_bb = a.ty_fun(b, b);
    let ty_bbb = a.ty_fun(b, ty_bb);
    let ct = mk_c_true(&mut a);
    let cf = mk_c_false(&mut a);

    let v_spec = a.mk_fvar(0, ty_bbb);
    let v_fast = a.mk_fvar(1, ty_bb);
    let v_d = a.mk_fvar(2, ty_bbb);
    let v_ver = a.mk_fvar(3, ty_bb);
    let v_x = a.mk_fvar(4, b);
    let v_y = a.mk_fvar(5, b);

    let claim = {
        let d_xy = mk_app2(&mut a, v_d, v_x, v_y);
        let spec_xy = mk_app2(&mut a, v_spec, v_x, v_y);
        let imp_d = mk_c_imp(&mut a, d_xy, spec_xy);
        let hyp_d = mk_forall_many(&mut a, &[(4, b), (5, b)], imp_d);
        let wrap_x = mk_lv_wrap(&mut a, b, b, v_fast, v_d, v_ver, v_x);
        let sp_wrap = mk_app2(&mut a, v_spec, v_x, wrap_x);
        let goal = mk_c_forall(&mut a, 4, b, sp_wrap);
        let imp = mk_c_imp(&mut a, hyp_d, goal);
        mk_forall_many(
            &mut a,
            &[(0, ty_bbb), (1, ty_bb), (2, ty_bbb), (3, ty_bb)],
            imp,
        )
    };

    // Counterexample witnesses: Spec = \x y. y, D = \x y. y (100% sound!), P_fast = \x. FALSE, P_ver = \x. FALSE (broken!)
    let w_spec = {
        let vy = a.mk_fvar(11, b);
        mk_lam_many(&mut a, &[(10, b), (11, b)], vy)
    };
    let w_d = w_spec;
    let w_fast = mk_lam(&mut a, 10, b, cf);
    let w_ver = w_fast;

    let tv0 = a.ty_var(0);
    let tv1 = a.ty_var(1);
    let ty_ab_p = a.ty_fun(tv0, tv1);
    let ty_abb_p = {
        let t = a.ty_fun(tv1, b);
        a.ty_fun(tv0, t)
    };
    let unfold_poly = {
        let f0 = a.mk_fvar(0, ty_ab_p);
        let d1 = a.mk_fvar(1, ty_abb_p);
        let v2 = a.mk_fvar(2, ty_ab_p);
        let x3 = a.mk_fvar(3, tv0);
        let lhs = mk_lv_wrap(&mut a, tv0, tv1, f0, d1, v2, x3);
        let f0x = a.mk_app(f0, x3);
        let d_f0x = mk_app2(&mut a, d1, x3, f0x);
        let v2x = a.mk_app(v2, x3);
        let rhs = mk_c_cond(&mut a, tv1, d_f0x, f0x, v2x);
        a.mk_eq_typed(tv1, lhs, rhs)
    };

    let mut tp = TheoryProof::new(&mut a);
    let a_claim = tp.assume(claim);
    let inst_claim = tp.forall_elim_many(l, a_claim, &[w_spec, w_fast, w_d, w_ver]);

    // Prove `∀ x y. w_d x y ==> w_spec x y` (reflexive since w_d == w_spec)
    let hyp_d_ok = {
        let vx = tp.arena_mut().mk_fvar(4, b);
        let vy = tp.arena_mut().mk_fvar(5, b);
        let tm = mk_app2(tp.arena_mut(), w_d, vx, vy);
        let a_tm = tp.assume(tm);
        let imp = tp.disch(l, tm, a_tm);
        tp.forall_intro_many(l, &[(4, b), (5, b)], imp)
    };

    let all_wrap = tp.mp(l, inst_claim, hyp_d_ok);
    let at_true = tp.forall_elim(l, all_wrap, ct);

    let wrap_t = mk_lv_wrap(tp.arena_mut(), b, b, w_fast, w_d, w_ver, ct);
    let b_sp = tp.beta_n(w_spec, &[ct, wrap_t]);
    let th_wrap = tp.eq_mp(b_sp, at_true);

    let unf_p = tp.ref_thm_concl(lv_wrap_unfold, unfold_poly);
    let unf_b = tp.inst_type(unf_p, vec![(0, b), (1, b)]);
    let unf_w = tp.inst_term(
        unf_b,
        vec![
            (0, ty_bb, w_fast),
            (1, ty_bbb, w_d),
            (2, ty_bb, w_ver),
            (3, b, ct),
        ],
    );
    let fast_t = tp.arena_mut().mk_app(w_fast, ct);
    let b_d1 = tp.beta_n(w_d, &[ct, fast_t]); // w_d TRUE (w_fast TRUE) = w_fast TRUE
    let b_f = tp.beta(w_fast, ct); // w_fast TRUE = FALSE
    let b_d = tp.trans(b_d1, b_f);
    let b_v = b_f; // w_ver == w_fast
    let cond_c = tp.arena_mut().mk_const(crate::logic::C_COND, vec![b]);
    let cond_rew = tp.app_many_eq(cond_c, &[b_d, b_f, b_v]);
    let cond_f = tp.cond_false_step(l, b, cf, cf);
    let wrap_eq_f = tp.trans_chain(&[unf_w, cond_rew, cond_f]);
    let fals = tp.eq_mp(wrap_eq_f, th_wrap);
    let _ = tp.not_intro(l, claim, fals);

    let holb = tp.encode_holb()?;
    Ok(core.admit(&holb, Relationship::Theorem)?.thm_hash)
}

fn prove_and_admit_isqrt_validator_sound(
    core: &mut Core,
    l: &LogicHashes,
    isqrt_spec_unfold: Hash,
    isqrt_validator_unfold: Hash,
) -> Result<Hash, CoreError> {
    let mut a = TheoryArena::new();
    register_las_vegas_sigs(&mut a);

    let b = a.ty_bool();
    let u = a.ty_u32();
    let vx = a.mk_fvar(0, u);
    let vy = a.mk_fvar(1, u);
    let vb1 = a.mk_fvar(2, b);
    let vb2 = a.mk_fvar(3, b);

    let (c1, c2, c3) = mk_isqrt_clauses(&mut a, vx, vy);
    let ct = mk_c_true(&mut a);
    let cf = mk_c_false(&mut a);
    let c23 = mk_c_and(&mut a, c2, c3);
    let target_conj = mk_c_and(&mut a, c1, c23);

    let inner_cond = mk_c_cond(&mut a, b, c2, c3, cf);
    let outer_cond = mk_c_cond(&mut a, b, c1, inner_cond, cf);

    let spec_unf_schema = {
        let lhs = mk_isqrt_spec_app(&mut a, vx, vy);
        a.mk_eq_typed(b, lhs, target_conj)
    };
    let val_unf_schema = {
        let lhs = mk_isqrt_validator_app(&mut a, vx, vy);
        a.mk_eq_typed(b, lhs, outer_cond)
    };
    let val_xy = mk_isqrt_validator_app(&mut a, vx, vy);

    // Outer bool_ind predicate on `b1 = c1`:
    // `\b1. (c1 = b1) ==> COND b1 (COND c2 c3 FALSE) FALSE ==> AND c1 (AND c2 c3)`
    let pred1 = {
        let eq1 = a.mk_eq_typed(b, c1, vb1);
        let cond1 = mk_c_cond(&mut a, b, vb1, inner_cond, cf);
        let i2 = mk_c_imp(&mut a, cond1, target_conj);
        let body = mk_c_imp(&mut a, eq1, i2);
        mk_lam(&mut a, 2, b, body)
    };

    // Inner bool_ind predicate on `b2 = c2` (under `c1 = TRUE`):
    // `\b2. (c2 = b2) ==> COND b2 c3 FALSE ==> AND c1 (AND c2 c3)`
    let pred2 = {
        let eq2 = a.mk_eq_typed(b, c2, vb2);
        let cond2 = mk_c_cond(&mut a, b, vb2, c3, cf);
        let i2 = mk_c_imp(&mut a, cond2, target_conj);
        let body = mk_c_imp(&mut a, eq2, i2);
        mk_lam(&mut a, 3, b, body)
    };

    let eq1_t = a.mk_eq_typed(b, c1, ct);
    let eq1_f = a.mk_eq_typed(b, c1, cf);
    let cond1_t = mk_c_cond(&mut a, b, ct, inner_cond, cf);
    let cond1_f = mk_c_cond(&mut a, b, cf, inner_cond, cf);

    let eq2_t = a.mk_eq_typed(b, c2, ct);
    let eq2_f = a.mk_eq_typed(b, c2, cf);
    let cond2_t = mk_c_cond(&mut a, b, ct, c3, cf);
    let cond2_f = mk_c_cond(&mut a, b, cf, c3, cf);

    let mut tp = TheoryProof::new(&mut a);

    // Outer Case `b1 = FALSE`: `COND FALSE inner FALSE` implies `FALSE` implies `target_conj`
    let outer_case_f = {
        let a_c1f = tp.assume(cond1_f);
        let red = tp.cond_false_step(l, b, inner_cond, cf);
        let fals = tp.eq_mp(red, a_c1f);
        let goal = tp.false_elim(l, fals, target_conj);
        let i2 = tp.disch(l, cond1_f, goal);
        tp.disch(l, eq1_f, i2)
    };

    // Outer Case `b1 = TRUE`: `c1` holds, simplify `COND TRUE inner FALSE` to `inner`, split `c2`
    let outer_case_t = {
        let a_eq1_t = tp.assume(eq1_t);
        let t_eq_c1 = tp.sym(a_eq1_t);
        let tr = tp.truth(l);
        let th_c1 = tp.eq_mp(t_eq_c1, tr);

        let inner_case_f = {
            let a_c2f = tp.assume(cond2_f);
            let red = tp.cond_false_step(l, b, c3, cf);
            let fals = tp.eq_mp(red, a_c2f);
            let goal = tp.false_elim(l, fals, target_conj);
            let i2 = tp.disch(l, cond2_f, goal);
            tp.disch(l, eq2_f, i2)
        };
        let inner_case_t = {
            let a_eq2_t = tp.assume(eq2_t);
            let t_eq_c2 = tp.sym(a_eq2_t);
            let tr2 = tp.truth(l);
            let th_c2 = tp.eq_mp(t_eq_c2, tr2);
            let a_c2t = tp.assume(cond2_t);
            let red = tp.cond_true_step(l, b, c3, cf);
            let th_c3 = tp.eq_mp(red, a_c2t);
            let th_c23 = tp.conj(l, th_c2, th_c3);
            let goal = tp.conj(l, th_c1, th_c23);
            let i2 = tp.disch(l, cond2_t, goal);
            tp.disch(l, eq2_t, i2)
        };

        let all_b2 = tp.bool_ind_step(l, pred2, inner_case_t, inner_case_f);
        let at_c2 = tp.forall_elim(l, all_b2, c2);
        let r_c2 = tp.refl(c2);
        let inner_imp = tp.mp(l, at_c2, r_c2); // `COND c2 c3 FALSE ==> target_conj`

        let a_c1t = tp.assume(cond1_t);
        let red1 = tp.cond_true_step(l, b, inner_cond, cf);
        let th_inner = tp.eq_mp(red1, a_c1t);
        let goal = tp.mp(l, inner_imp, th_inner);
        let i2 = tp.disch(l, cond1_t, goal);
        tp.disch(l, eq1_t, i2)
    };

    let all_b1 = tp.bool_ind_step(l, pred1, outer_case_t, outer_case_f);
    let at_c1 = tp.forall_elim(l, all_b1, c1);
    let r_c1 = tp.refl(c1);
    let outer_imp = tp.mp(l, at_c1, r_c1); // `outer_cond ==> target_conj`

    let a_val = tp.assume(val_xy);
    let val_unf = tp.ref_thm_concl(isqrt_validator_unfold, val_unf_schema);
    let th_outer = tp.eq_mp(val_unf, a_val);
    let th_conj = tp.mp(l, outer_imp, th_outer);
    let spec_unf = tp.ref_thm_concl(isqrt_spec_unfold, spec_unf_schema);
    let th_spec = tp.eq_mp_rev(spec_unf, th_conj);
    let imp = tp.disch(l, val_xy, th_spec);
    let _ = tp.forall_intro_many(l, &[(0, u), (1, u)], imp);

    let holb = tp.encode_holb()?;
    Ok(core.admit(&holb, Relationship::Theorem)?.thm_hash)
}

fn prove_and_admit_isqrt_lv_wrap_sound(
    core: &mut Core,
    l: &LogicHashes,
    lv_wrap_domain_sound: Hash,
    isqrt_validator_sound: Hash,
    safe_fast: bool,
) -> Result<Hash, CoreError> {
    let mut a = TheoryArena::new();
    register_las_vegas_sigs(&mut a);

    let b = a.ty_bool();
    let u = a.ty_u32();
    let tv0 = a.ty_var(0);
    let tv1 = a.ty_var(1);
    let ty_dom = a.ty_fun(u, b);
    let ty_uu = a.ty_fun(u, u);
    let ty_fast = if safe_fast {
        let ty_pu = ty_pair(&mut a, b, u);
        a.ty_fun(u, ty_pu)
    } else {
        ty_uu
    };

    let v_dom = a.mk_fvar(0, ty_dom);
    let v_fast = a.mk_fvar(1, ty_fast);
    let v_ver = a.mk_fvar(2, ty_uu);
    let v_x = a.mk_fvar(3, u);

    let c_spec = a.mk_const0(C_ISQRT_SPEC);
    let c_val = a.mk_const0(C_ISQRT_VALIDATOR);

    let dom_sound_poly = mk_lv_wrap_domain_sound_concl(&mut a, tv0, tv1, safe_fast);
    let val_sound_concl = mk_isqrt_validator_sound_concl(&mut a);

    let dom_x = a.mk_app(v_dom, v_x);
    let ver_x = a.mk_app(v_ver, v_x);
    let spec_ver = mk_isqrt_spec_app(&mut a, v_x, ver_x);
    let imp_ver = mk_c_imp(&mut a, dom_x, spec_ver);
    let hyp_ver = mk_c_forall(&mut a, 3, u, imp_ver);

    let mut tp = TheoryProof::new(&mut a);
    let dom_r = tp.ref_thm_concl(lv_wrap_domain_sound, dom_sound_poly);
    let dom_uu = tp.inst_type(dom_r, vec![(0, u), (1, u)]);
    let dom_inst = tp.forall_elim_many(l, dom_uu, &[v_dom, c_spec, v_fast, c_val, v_ver]);

    let val_th = tp.ref_thm_concl(isqrt_validator_sound, val_sound_concl);
    let a_hyp_ver = tp.assume(hyp_ver);
    let both = tp.conj(l, val_th, a_hyp_ver);
    let goal = tp.mp(l, dom_inst, both);
    let imp = tp.disch(l, hyp_ver, goal);
    let _ = tp.forall_intro_many(l, &[(0, ty_dom), (1, ty_fast), (2, ty_uu)], imp);

    let holb = tp.encode_holb()?;
    Ok(core.admit(&holb, Relationship::Theorem)?.thm_hash)
}

fn prove_and_admit_broken_validator_unsound(
    core: &mut Core,
    l: &LogicHashes,
    isqrt_spec_unfold: Hash,
    isqrt_broken_validator_unfold: Hash,
) -> Result<Hash, CoreError> {
    let mut a = TheoryArena::new();
    register_las_vegas_sigs(&mut a);

    let b = a.ty_bool();
    let u = a.ty_u32();
    let vx = a.mk_fvar(0, u);
    let vy = a.mk_fvar(1, u);
    let z = a.intern_term(TermKind::U32Lit(0));
    let one = a.intern_term(TermKind::U32Lit(1));
    let t10 = a.intern_term(TermKind::U32Lit(10));
    let t5 = a.intern_term(TermKind::U32Lit(5));

    let eq_0_1 = a.mk_eq_typed(u, z, one);
    let neq_0_1 = mk_c_not(&mut a, eq_0_1);

    let c_broken = a.mk_const0(C_ISQRT_BROKEN_VALIDATOR);
    let claim = {
        let bv = mk_app2(&mut a, c_broken, vx, vy);
        let sp = mk_isqrt_spec_app(&mut a, vx, vy);
        let imp = mk_c_imp(&mut a, bv, sp);
        mk_forall_many(&mut a, &[(0, u), (1, u)], imp)
    };

    let bv_unf_schema = {
        let lhs = mk_app2(&mut a, c_broken, vx, vy);
        let ge = mk_wasm_step_u32(&mut a, SymbolicAluOp::I32GeU, vx, vy);
        let rhs = a.mk_eq_typed(u, ge, one);
        a.mk_eq_typed(b, lhs, rhs)
    };
    let spec_unf_schema = {
        let lhs = mk_isqrt_spec_app(&mut a, vx, vy);
        let (c1, c2, c3) = mk_isqrt_clauses(&mut a, vx, vy);
        let c23 = mk_c_and(&mut a, c2, c3);
        let rhs = mk_c_and(&mut a, c1, c23);
        a.mk_eq_typed(b, lhs, rhs)
    };

    let mut tp = TheoryProof::new(&mut a);
    let a_neq = tp.assume(neq_0_1);
    let a_claim = tp.assume(claim);

    // Instantiate broken validator soundness claim at witness `(x = 10, y = 5)`
    let imp_10_5 = tp.forall_elim_many(l, a_claim, &[t10, t5]);
    // Prove `ISQRT_BROKEN_VALIDATOR 10 5` (`10 >= 5` is `1`)
    let ge_10_5 = alu_eval_step(&mut tp, SymbolicAluOp::I32GeU, 10, 5);
    let bv_u = tp.ref_thm_concl(isqrt_broken_validator_unfold, bv_unf_schema);
    let bv_u_10_5 = tp.inst_term(bv_u, vec![(0, u, t10), (1, u, t5)]);
    let bv_10_5 = tp.eq_mp_rev(bv_u_10_5, ge_10_5);

    // Derive `ISQRT_SPEC 10 5`, extract `WASM_STEP I32GeU 10 (WASM_STEP I32Mul 5 5) = 1`
    let sp_10_5 = tp.mp(l, imp_10_5, bv_10_5);
    let sp_u = tp.ref_thm_concl(isqrt_spec_unfold, spec_unf_schema);
    let sp_u_10_5 = tp.inst_term(sp_u, vec![(0, u, t10), (1, u, t5)]);
    let sp_conj = tp.eq_mp(sp_u_10_5, sp_10_5);
    let c23 = tp.conj_r(l, sp_conj);
    let c2_eq_1 = tp.conj_l(l, c23); // `WASM_STEP I32GeU 10 (WASM_STEP I32Mul 5 5) = 1`

    // Evaluate `WASM_STEP I32GeU 10 (WASM_STEP I32Mul 5 5) = 0`
    let mul_5_5 = alu_eval_step(&mut tp, SymbolicAluOp::I32Mul, 5, 5);
    let c_step = tp.arena_mut().mk_const0(CONST_WASM_STEP);
    let op_ge = tp
        .arena_mut()
        .intern_term(TermKind::U32Lit(u32::from(SymbolicAluOp::I32GeU.opcode_byte())));
    let ge_pref = mk_app2(tp.arena_mut(), c_step, op_ge, t10);
    let ge_rew = tp.app_eq(ge_pref, mul_5_5);
    let ge_10_25 = alu_eval_step(&mut tp, SymbolicAluOp::I32GeU, 10, 25); // = 0
    let c2_eq_0 = tp.trans(ge_rew, ge_10_25);

    let zero_eq_c2 = tp.sym(c2_eq_0);
    let zero_eq_one = tp.trans(zero_eq_c2, c2_eq_1);
    let fals = tp.not_elim(l, a_neq, zero_eq_one);
    let not_claim = tp.not_intro(l, claim, fals);
    let _ = tp.disch(l, neq_0_1, not_claim);

    let holb = tp.encode_holb()?;
    Ok(core.admit(&holb, Relationship::Theorem)?.thm_hash)
}

fn prove_and_admit_broken_fallback_violates_spec(
    core: &mut Core,
    l: &LogicHashes,
    isqrt_spec_unfold: Hash,
    isqrt_broken_fallback_unfold: Hash,
) -> Result<Hash, CoreError> {
    let mut a = TheoryArena::new();
    register_las_vegas_sigs(&mut a);

    let b = a.ty_bool();
    let u = a.ty_u32();
    let vx = a.mk_fvar(0, u);
    let vy = a.mk_fvar(1, u);
    let z = a.intern_term(TermKind::U32Lit(0));
    let one = a.intern_term(TermKind::U32Lit(1));
    let t10 = a.intern_term(TermKind::U32Lit(10));

    let eq_0_1 = a.mk_eq_typed(u, z, one);
    let neq_0_1 = mk_c_not(&mut a, eq_0_1);

    let c_bf = a.mk_const0(C_ISQRT_BROKEN_FALLBACK);
    let claim = {
        let bfx = a.mk_app(c_bf, vx);
        let sp = mk_isqrt_spec_app(&mut a, vx, bfx);
        mk_c_forall(&mut a, 0, u, sp)
    };

    let bf_unf_schema = {
        let lhs = a.mk_app(c_bf, vx);
        a.mk_eq_typed(u, lhs, vx)
    };
    let spec_unf_schema = {
        let lhs = mk_isqrt_spec_app(&mut a, vx, vy);
        let (c1, c2, c3) = mk_isqrt_clauses(&mut a, vx, vy);
        let c23 = mk_c_and(&mut a, c2, c3);
        let rhs = mk_c_and(&mut a, c1, c23);
        a.mk_eq_typed(b, lhs, rhs)
    };

    let mut tp = TheoryProof::new(&mut a);
    let a_neq = tp.assume(neq_0_1);
    let a_claim = tp.assume(claim);

    let sp_bf10 = tp.forall_elim(l, a_claim, t10);
    let bf_u = tp.ref_thm_concl(isqrt_broken_fallback_unfold, bf_unf_schema);
    let bf_10 = tp.inst_term(bf_u, vec![(0, u, t10)]); // `BROKEN_FALLBACK 10 = 10`
    let c_spec = tp.arena_mut().mk_const0(C_ISQRT_SPEC);
    let spec_10_pref = tp.arena_mut().mk_app(c_spec, t10);
    let eq_sp = tp.app_eq(spec_10_pref, bf_10);
    let sp_10_10 = tp.eq_mp(eq_sp, sp_bf10);

    let sp_u = tp.ref_thm_concl(isqrt_spec_unfold, spec_unf_schema);
    let sp_u_10_10 = tp.inst_term(sp_u, vec![(0, u, t10), (1, u, t10)]);
    let sp_conj = tp.eq_mp(sp_u_10_10, sp_10_10);
    let c23 = tp.conj_r(l, sp_conj);
    let c2_eq_1 = tp.conj_l(l, c23); // `WASM_STEP I32GeU 10 (WASM_STEP I32Mul 10 10) = 1`

    let mul_10_10 = alu_eval_step(&mut tp, SymbolicAluOp::I32Mul, 10, 10);
    let c_step = tp.arena_mut().mk_const0(CONST_WASM_STEP);
    let op_ge = tp
        .arena_mut()
        .intern_term(TermKind::U32Lit(u32::from(SymbolicAluOp::I32GeU.opcode_byte())));
    let ge_pref = mk_app2(tp.arena_mut(), c_step, op_ge, t10);
    let ge_rew = tp.app_eq(ge_pref, mul_10_10);
    let ge_10_100 = alu_eval_step(&mut tp, SymbolicAluOp::I32GeU, 10, 100); // = 0
    let c2_eq_0 = tp.trans(ge_rew, ge_10_100);

    let zero_eq_c2 = tp.sym(c2_eq_0);
    let zero_eq_one = tp.trans(zero_eq_c2, c2_eq_1);
    let fals = tp.not_elim(l, a_neq, zero_eq_one);
    let not_claim = tp.not_intro(l, claim, fals);
    let _ = tp.disch(l, neq_0_1, not_claim);

    let holb = tp.encode_holb()?;
    Ok(core.admit(&holb, Relationship::Theorem)?.thm_hash)
}

#[cfg(test)]
mod tests {
    use holw_core::core::Core;
    use holw_core::relation::ALLOWED_FOUNDATIONAL_AXIOMS;
    use holw_core::sha256::to_hex;

    use super::*;

    #[test]
    fn admit_las_vegas_theory_is_closed_and_matches_expected_hashes() {
        let mut core = Core::in_memory();
        let h = admit_las_vegas_theory(&mut core).expect("admit las_vegas theory");

        assert_eq!(
            h.lv_wrap_sound,
            expected_lv_wrap_sound_hash().expect("expected lv_wrap_sound hash")
        );
        assert_eq!(
            h.lv_wrap_safe_sound,
            expected_lv_wrap_safe_sound_hash().expect("expected lv_wrap_safe_sound hash")
        );
        assert_eq!(
            h.lv_wrap_domain_sound,
            expected_lv_wrap_domain_sound_hash().expect("expected lv_wrap_domain_sound hash")
        );
        assert_eq!(
            h.lv_wrap_safe_domain_sound,
            expected_lv_wrap_safe_domain_sound_hash()
                .expect("expected lv_wrap_safe_domain_sound hash")
        );
        assert_eq!(
            h.isqrt_validator_sound,
            expected_isqrt_validator_sound_hash().expect("expected isqrt_validator_sound hash")
        );
        assert_eq!(
            h.isqrt_lv_wrap_sound,
            expected_isqrt_lv_wrap_sound_hash().expect("expected isqrt_lv_wrap_sound hash")
        );
        assert_eq!(
            h.isqrt_lv_wrap_safe_sound,
            expected_isqrt_lv_wrap_safe_sound_hash()
                .expect("expected isqrt_lv_wrap_safe_sound hash")
        );

        let all_hashes = [
            h.lv_wrap_def,
            h.lv_wrap_unfold,
            h.lv_wrap_sound,
            h.lv_wrap_safe_def,
            h.lv_wrap_safe_unfold,
            h.lv_wrap_safe_sound,
            h.lv_wrap_domain_sound,
            h.lv_wrap_safe_domain_sound,
            h.lv_omitting_validator_soundness_unsound,
            h.lv_omitting_fallback_soundness_unsound,
            h.isqrt_spec_def,
            h.isqrt_spec_unfold,
            h.isqrt_validator_def,
            h.isqrt_validator_unfold,
            h.isqrt_validator_sound,
            h.isqrt_lv_wrap_sound,
            h.isqrt_lv_wrap_safe_sound,
            h.isqrt_broken_validator_def,
            h.isqrt_broken_validator_unfold,
            h.isqrt_broken_validator_unsound,
            h.isqrt_broken_fallback_def,
            h.isqrt_broken_fallback_unfold,
            h.isqrt_broken_fallback_violates_spec,
        ];

        for thm_hash in all_hashes {
            let entry = core.by_thm(&thm_hash).expect("admitted entry");
            let thm = core.kernel().get_thm(&thm_hash).expect("kernel thm");
            assert!(thm.hyps.is_empty(), "theorem must have zero open hyps");
            assert_eq!(
                entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS,
                0,
                "only ALLOWED_FOUNDATIONAL_AXIOMS permitted"
            );
        }

        // Idempotent re-admission must return identical hashes.
        let h2 = admit_las_vegas_theory(&mut core).expect("idempotent re-admit");
        assert_eq!(h, h2);

        println!("lv_wrap_sound:           {}", to_hex(&h.lv_wrap_sound));
        println!("lv_wrap_safe_sound:      {}", to_hex(&h.lv_wrap_safe_sound));
        println!("isqrt_validator_sound:   {}", to_hex(&h.isqrt_validator_sound));
        println!("isqrt_lv_wrap_sound:     {}", to_hex(&h.isqrt_lv_wrap_sound));
        println!("isqrt_lv_wrap_safe_sound:{}", to_hex(&h.isqrt_lv_wrap_safe_sound));
    }

    #[test]
    fn prove_isqrt_spec_at_lit_accepts_exact_and_rejects_bad_candidates() {
        let mut core = Core::in_memory();
        let h = admit_las_vegas_theory(&mut core).expect("admit theory");

        for (x, y) in [(0, 0), (1, 1), (10, 3), (144, 12), (4_096, 64), (65_535, 255)] {
            let mut a = TheoryArena::new();
            register_las_vegas_sigs(&mut a);
            let mut tp = TheoryProof::new(&mut a);
            let _ = prove_isqrt_spec_at_lit(&mut tp, &h, x, y).expect("exact isqrt must prove");
            let holb = tp.encode_holb().expect("holb");
            let entry = core
                .admit(&holb, Relationship::Theorem)
                .expect("Core::admit exact ISQRT_SPEC");
            assert_eq!(entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS, 0);
        }

        // Bad candidates must be rejected before proof emission:
        let mut a = TheoryArena::new();
        register_las_vegas_sigs(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        assert!(prove_isqrt_spec_at_lit(&mut tp, &h, 10, 5).is_err());
        assert!(prove_isqrt_spec_at_lit(&mut tp, &h, 144, 11).is_err());
        assert!(prove_isqrt_spec_at_lit(&mut tp, &h, 144, 13).is_err());
        assert!(prove_isqrt_spec_at_lit(&mut tp, &h, 144, 65_535).is_err());
        assert!(prove_isqrt_spec_at_lit(&mut tp, &h, 144, u32::MAX).is_err());
    }
}
