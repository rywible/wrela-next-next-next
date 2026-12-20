//! Reusable HOL-W effect-trace refinement, WAL crash-recovery durability,
//! and zero-copy dirty-rect framebuffer equivalence theories (PR-40).
//!
//! Every constant is introduced conservatively via `ProofOp::DefConst`, every
//! theorem uses ONLY `ALLOWED_FOUNDATIONAL_AXIOMS` and the existing 15
//! `ProofOp` variants, and this crate has zero dependency on
//! `archive-optimizers`, `archive-discovery`, or `archive-policy`.
//!
//! # Core Reusable Theorems
//!
//! 1. **Exact ordered effect-trace refinement (strict default)**:
//!    ```text
//!    EXACT_EFFECT_REFINES ref_eff opt_eff := ∀ tr. opt_eff tr = ref_eff tr
//!    ⊢ exact_effect_refines_refl
//!    ⊢ exact_effect_refines_trans
//!    ⊢ exact_effect_refines_preserves_pred
//!    ```
//! 2. **Opt-in quotient effect equivalence**:
//!    ```text
//!    QUOTIENT_EFFECT_REFINES equiv ref_eff opt_eff := ∀ tr. equiv (ref_eff tr) (opt_eff tr)
//!    ⊢ exact_implies_reflexive_quotient
//!    ⊢ quotient_preserves_invariant
//!    ```
//! 3. **WAL `durable_before_reply(max_batch_ticks)` crash-recovery safety**:
//!    ```text
//!    DURABLE_BEFORE_REPLY responded_ok fsync_acked durable_after_crash batch_len max_batch_ticks
//!      ==> CRASH_RECOVERY_SAFE responded_ok durable_after_crash
//!    ⊢ durable_before_reply_preserves_crash_safety
//!    ⊢ group_commit_batch_preserves_crash_safety
//!    ```
//! 4. **Zero-copy `dirty_rect` framebuffer equivalence**:
//!    ```text
//!    DIRTY_RECT_UPDATE in_dirty fb_prev fb_patch p := COND (in_dirty p) (fb_patch p) (fb_prev p)
//!    FRAMEBUFFER_EQUIV pixel_rel fb_a fb_b := ∀ p. pixel_rel (fb_a p) (fb_b p)
//!    ⊢ dirty_rect_preserves_pixel_equiv
//!    ⊢ dirty_rect_exact_preserves_all_pixels
//!    ```
//! 5. **Formal HOL-W negative-control refutations**:
//!    - `dropped_fsync_violates_exact_effect_refines` (0 hypotheses)
//!    - `reordered_fsync_violates_exact_effect_refines` (0 hypotheses)
//!    - `premature_respond_violates_crash_safety` (0 hypotheses)
//!    - `batch_overflow_violates_durable_before_reply` (`¬(0 = 1) ==> ...`)
//!    - `stale_pixel_violates_dirty_rect_equiv` (0 hypotheses)
//!    - `stale_rgba_pixel_violates_pixel_tolerance` (`¬(0 = 1) ==> ...`)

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
    admit_or_reuse_def_const, admit_unfold_eq, mk_app2, mk_app_many, mk_c_cond, mk_c_false,
    mk_c_forall, mk_c_not, mk_forall_many, mk_lam, mk_lam_many, mk_unit_val, ty_unit, LogicHashes,
    Step, TheoryArena, TheoryProof, C_COND,
};
use crate::nat_list::{
    admit_nat_list, list_cons_inj_step, list_cons_neq_nil_step, mk_cons, mk_nil,
    register_nat_list_sigs, ty_list, NatListHashes,
};

// ============================================================================
// Dedicated Constant ID Block (`0x300C_0000..=0x300C_00FF`)
// ============================================================================

pub const C_EXACT_EFFECT_REFINES: u32 = 0x300C_0001;
pub const C_QUOTIENT_EFFECT_REFINES: u32 = 0x300C_0002;

pub const C_DURABLE_BEFORE_REPLY: u32 = 0x300C_0010;
pub const C_CRASH_RECOVERY_SAFE: u32 = 0x300C_0011;

pub const C_PIXEL_WITHIN_TOL: u32 = 0x300C_0020;
pub const C_DIRTY_RECT_UPDATE: u32 = 0x300C_0021;
pub const C_FRAMEBUFFER_EQUIV: u32 = 0x300C_0022;

/// Admitted HOL-W theorem catalog for PR-40 typed effects, WAL durability,
/// and zero-copy dirty-rect framebuffer equivalence.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct EffectsTheoryHashes {
    pub nat_list: NatListHashes,

    // Exact ordered effect-trace refinement (strict default)
    pub exact_effect_refines_def: Hash,
    pub exact_effect_refines_unfold: Hash,
    pub exact_effect_refines_refl: Hash,
    pub exact_effect_refines_trans: Hash,
    pub exact_effect_refines_preserves_pred: Hash,

    // Opt-in quotient effect equivalence
    pub quotient_effect_refines_def: Hash,
    pub quotient_effect_refines_unfold: Hash,
    pub exact_implies_reflexive_quotient: Hash,
    pub quotient_preserves_invariant: Hash,

    // WAL durable_before_reply(max_batch_ticks) crash-recovery safety
    pub durable_before_reply_def: Hash,
    pub durable_before_reply_unfold: Hash,
    pub crash_recovery_safe_def: Hash,
    pub crash_recovery_safe_unfold: Hash,
    pub durable_before_reply_preserves_crash_safety: Hash,
    pub group_commit_batch_preserves_crash_safety: Hash,

    // Zero-copy dirty-rect framebuffer equivalence
    pub pixel_within_tol_def: Hash,
    pub pixel_within_tol_unfold: Hash,
    pub dirty_rect_update_def: Hash,
    pub dirty_rect_update_unfold: Hash,
    pub framebuffer_equiv_def: Hash,
    pub framebuffer_equiv_unfold: Hash,
    pub dirty_rect_preserves_pixel_equiv: Hash,
    pub dirty_rect_exact_preserves_all_pixels: Hash,

    // Formal negative-control refutations
    pub dropped_fsync_violates_exact_effect_refines: Hash,
    pub reordered_fsync_violates_exact_effect_refines: Hash,
    pub premature_respond_violates_crash_safety: Hash,
    pub batch_overflow_violates_durable_before_reply: Hash,
    pub stale_pixel_violates_dirty_rect_equiv: Hash,
    pub stale_rgba_pixel_violates_pixel_tolerance: Hash,
}

// ============================================================================
// Signature Registration & Term Builders
// ============================================================================

pub fn register_effects_sigs(arena: &mut TheoryArena) {
    register_nat_list_sigs(arena);

    let b = arena.ty_bool();
    let u = arena.ty_u32();
    let tv0 = arena.ty_var(0);
    let tv1 = arena.ty_var(1);

    let lb = ty_list(arena, tv1);
    let ty_a_lb = arena.ty_fun(tv0, lb);
    let exact_ty = {
        let t1 = arena.ty_fun(ty_a_lb, b);
        arena.ty_fun(ty_a_lb, t1)
    };
    arena
        .consts
        .entry(C_EXACT_EFFECT_REFINES)
        .or_insert(ConstSig {
            ty_arity: 2,
            ty: exact_ty,
        });

    let lb_lb_b = {
        let t = arena.ty_fun(lb, b);
        arena.ty_fun(lb, t)
    };
    let quot_ty = {
        let t1 = arena.ty_fun(ty_a_lb, b);
        let t2 = arena.ty_fun(ty_a_lb, t1);
        arena.ty_fun(lb_lb_b, t2)
    };
    arena
        .consts
        .entry(C_QUOTIENT_EFFECT_REFINES)
        .or_insert(ConstSig {
            ty_arity: 2,
            ty: quot_ty,
        });

    let kt_b = {
        let t = arena.ty_fun(tv1, b);
        arena.ty_fun(tv0, t)
    };
    let dbr_ty = {
        let t1 = arena.ty_fun(u, b);
        let t2 = arena.ty_fun(u, t1);
        let t3 = arena.ty_fun(kt_b, t2);
        let t4 = arena.ty_fun(kt_b, t3);
        arena.ty_fun(kt_b, t4)
    };
    arena
        .consts
        .entry(C_DURABLE_BEFORE_REPLY)
        .or_insert(ConstSig {
            ty_arity: 2,
            ty: dbr_ty,
        });

    let crs_ty = {
        let t1 = arena.ty_fun(kt_b, b);
        arena.ty_fun(kt_b, t1)
    };
    arena
        .consts
        .entry(C_CRASH_RECOVERY_SAFE)
        .or_insert(ConstSig {
            ty_arity: 2,
            ty: crs_ty,
        });

    let pwt_ty = {
        let t1 = arena.ty_fun(u, b);
        let t2 = arena.ty_fun(u, t1);
        arena.ty_fun(u, t2)
    };
    arena.consts.entry(C_PIXEL_WITHIN_TOL).or_insert(ConstSig {
        ty_arity: 0,
        ty: pwt_ty,
    });

    let p_b = arena.ty_fun(tv0, b);
    let p_c = arena.ty_fun(tv0, tv1);
    let dru_ty = {
        let t1 = arena.ty_fun(p_c, p_c);
        let t2 = arena.ty_fun(p_c, t1);
        arena.ty_fun(p_b, t2)
    };
    arena
        .consts
        .entry(C_DIRTY_RECT_UPDATE)
        .or_insert(ConstSig {
            ty_arity: 2,
            ty: dru_ty,
        });

    let cc_b = {
        let t = arena.ty_fun(tv1, b);
        arena.ty_fun(tv1, t)
    };
    let fbe_ty = {
        let t1 = arena.ty_fun(p_c, b);
        let t2 = arena.ty_fun(p_c, t1);
        arena.ty_fun(cc_b, t2)
    };
    arena
        .consts
        .entry(C_FRAMEBUFFER_EQUIV)
        .or_insert(ConstSig {
            ty_arity: 2,
            ty: fbe_ty,
        });
}

fn mk_wasm_step_u32(arena: &mut HolArena, op: SymbolicAluOp, a: TermId, b: TermId) -> TermId {
    let c = arena.mk_const0(CONST_WASM_STEP);
    let op_lit = arena.intern_term(TermKind::U32Lit(u32::from(op.opcode_byte())));
    mk_app_many(arena, c, &[op_lit, a, b])
}

fn alu_eval_step(tp: &mut TheoryProof<'_>, op: SymbolicAluOp, a: u32, b: u32) -> Step {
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

pub fn mk_exact_effect_refines(
    arena: &mut HolArena,
    ty_a: TypeId,
    ty_b: TypeId,
    ref_eff: TermId,
    opt_eff: TermId,
) -> TermId {
    let c = arena.mk_const(C_EXACT_EFFECT_REFINES, vec![ty_a, ty_b]);
    mk_app2(arena, c, ref_eff, opt_eff)
}

pub fn mk_quotient_effect_refines(
    arena: &mut HolArena,
    ty_a: TypeId,
    ty_b: TypeId,
    equiv: TermId,
    ref_eff: TermId,
    opt_eff: TermId,
) -> TermId {
    let c = arena.mk_const(C_QUOTIENT_EFFECT_REFINES, vec![ty_a, ty_b]);
    mk_app_many(arena, c, &[equiv, ref_eff, opt_eff])
}

#[allow(clippy::too_many_arguments)]
pub fn mk_durable_before_reply(
    arena: &mut HolArena,
    ty_k: TypeId,
    ty_t: TypeId,
    responded_ok: TermId,
    fsync_acked: TermId,
    durable_after_crash: TermId,
    batch_len: TermId,
    max_batch_ticks: TermId,
) -> TermId {
    let c = arena.mk_const(C_DURABLE_BEFORE_REPLY, vec![ty_k, ty_t]);
    mk_app_many(
        arena,
        c,
        &[
            responded_ok,
            fsync_acked,
            durable_after_crash,
            batch_len,
            max_batch_ticks,
        ],
    )
}

pub fn mk_crash_recovery_safe(
    arena: &mut HolArena,
    ty_k: TypeId,
    ty_t: TypeId,
    responded_ok: TermId,
    durable_after_crash: TermId,
) -> TermId {
    let c = arena.mk_const(C_CRASH_RECOVERY_SAFE, vec![ty_k, ty_t]);
    mk_app2(arena, c, responded_ok, durable_after_crash)
}

pub fn mk_pixel_within_tol(arena: &mut HolArena, a: TermId, b: TermId, tol: TermId) -> TermId {
    let c = arena.mk_const0(C_PIXEL_WITHIN_TOL);
    mk_app_many(arena, c, &[a, b, tol])
}

#[allow(clippy::too_many_arguments)]
pub fn mk_dirty_rect_update(
    arena: &mut HolArena,
    ty_p: TypeId,
    ty_c: TypeId,
    in_dirty: TermId,
    fb_prev: TermId,
    fb_patch: TermId,
    p: TermId,
) -> TermId {
    let c = arena.mk_const(C_DIRTY_RECT_UPDATE, vec![ty_p, ty_c]);
    mk_app_many(arena, c, &[in_dirty, fb_prev, fb_patch, p])
}

pub fn mk_dirty_rect_update_fn(
    arena: &mut HolArena,
    ty_p: TypeId,
    ty_c: TypeId,
    in_dirty: TermId,
    fb_prev: TermId,
    fb_patch: TermId,
) -> TermId {
    let c = arena.mk_const(C_DIRTY_RECT_UPDATE, vec![ty_p, ty_c]);
    mk_app_many(arena, c, &[in_dirty, fb_prev, fb_patch])
}

pub fn mk_framebuffer_equiv(
    arena: &mut HolArena,
    ty_p: TypeId,
    ty_c: TypeId,
    pixel_rel: TermId,
    fb_a: TermId,
    fb_b: TermId,
) -> TermId {
    let c = arena.mk_const(C_FRAMEBUFFER_EQUIV, vec![ty_p, ty_c]);
    mk_app_many(arena, c, &[pixel_rel, fb_a, fb_b])
}

// ============================================================================
// Constant Definition RHS Builders
// ============================================================================

fn mk_exact_effect_refines_rhs(arena: &mut HolArena) -> TermId {
    let tv0 = arena.ty_var(0);
    let tv1 = arena.ty_var(1);
    let lb = ty_list(arena, tv1);
    let ty_f = arena.ty_fun(tv0, lb);
    let v_ref = arena.mk_fvar(0, ty_f);
    let v_opt = arena.mk_fvar(1, ty_f);
    let v_tr = arena.mk_fvar(2, tv0);
    let lhs = arena.mk_app(v_opt, v_tr);
    let rhs = arena.mk_app(v_ref, v_tr);
    let eq = arena.mk_eq_typed(lb, lhs, rhs);
    let body = mk_c_forall(arena, 2, tv0, eq);
    mk_lam_many(arena, &[(0, ty_f), (1, ty_f)], body)
}

fn mk_quotient_effect_refines_rhs(arena: &mut HolArena) -> TermId {
    let b = arena.ty_bool();
    let tv0 = arena.ty_var(0);
    let tv1 = arena.ty_var(1);
    let lb = ty_list(arena, tv1);
    let ty_f = arena.ty_fun(tv0, lb);
    let ty_eq = {
        let t = arena.ty_fun(lb, b);
        arena.ty_fun(lb, t)
    };
    let v_eq = arena.mk_fvar(0, ty_eq);
    let v_ref = arena.mk_fvar(1, ty_f);
    let v_opt = arena.mk_fvar(2, ty_f);
    let v_tr = arena.mk_fvar(3, tv0);
    let r_tr = arena.mk_app(v_ref, v_tr);
    let o_tr = arena.mk_app(v_opt, v_tr);
    let rel = mk_app2(arena, v_eq, r_tr, o_tr);
    let body = mk_c_forall(arena, 3, tv0, rel);
    mk_lam_many(arena, &[(0, ty_eq), (1, ty_f), (2, ty_f)], body)
}

fn mk_durable_before_reply_rhs(arena: &mut HolArena) -> TermId {
    let b = arena.ty_bool();
    let u = arena.ty_u32();
    let tv0 = arena.ty_var(0);
    let tv1 = arena.ty_var(1);
    let kt_b = {
        let t = arena.ty_fun(tv1, b);
        arena.ty_fun(tv0, t)
    };
    let v_resp = arena.mk_fvar(0, kt_b);
    let v_fsync = arena.mk_fvar(1, kt_b);
    let v_dur = arena.mk_fvar(2, kt_b);
    let v_blen = arena.mk_fvar(3, u);
    let v_max = arena.mk_fvar(4, u);
    let v_k = arena.mk_fvar(5, tv0);
    let v_t = arena.mk_fvar(6, tv1);

    // Unsigned `batch_len <= max_batch_ticks` encoded as `I32GeU(max_batch_ticks, batch_len) = 1`.
    let one = arena.intern_term(TermKind::U32Lit(1));
    let le = mk_wasm_step_u32(arena, SymbolicAluOp::I32GeU, v_max, v_blen);
    let c_batch = arena.mk_eq_typed(u, le, one);

    let r_kt = mk_app2(arena, v_resp, v_k, v_t);
    let f_kt = mk_app2(arena, v_fsync, v_k, v_t);
    let d_kt = mk_app2(arena, v_dur, v_k, v_t);
    let imp_rf = mk_c_imp(arena, r_kt, f_kt);
    let imp_fd = mk_c_imp(arena, f_kt, d_kt);
    let c_rf = mk_forall_many(arena, &[(5, tv0), (6, tv1)], imp_rf);
    let c_fd = mk_forall_many(arena, &[(5, tv0), (6, tv1)], imp_fd);

    let c_rf_fd = mk_c_and(arena, c_rf, c_fd);
    let body = mk_c_and(arena, c_batch, c_rf_fd);
    mk_lam_many(
        arena,
        &[(0, kt_b), (1, kt_b), (2, kt_b), (3, u), (4, u)],
        body,
    )
}

fn mk_crash_recovery_safe_rhs(arena: &mut HolArena) -> TermId {
    let b = arena.ty_bool();
    let tv0 = arena.ty_var(0);
    let tv1 = arena.ty_var(1);
    let kt_b = {
        let t = arena.ty_fun(tv1, b);
        arena.ty_fun(tv0, t)
    };
    let v_resp = arena.mk_fvar(0, kt_b);
    let v_dur = arena.mk_fvar(1, kt_b);
    let v_k = arena.mk_fvar(2, tv0);
    let v_t = arena.mk_fvar(3, tv1);
    let r_kt = mk_app2(arena, v_resp, v_k, v_t);
    let d_kt = mk_app2(arena, v_dur, v_k, v_t);
    let imp = mk_c_imp(arena, r_kt, d_kt);
    let body = mk_forall_many(arena, &[(2, tv0), (3, tv1)], imp);
    mk_lam_many(arena, &[(0, kt_b), (1, kt_b)], body)
}

fn mk_pixel_within_tol_rhs(arena: &mut HolArena) -> TermId {
    let b = arena.ty_bool();
    let u = arena.ty_u32();
    let va = arena.mk_fvar(0, u);
    let vb = arena.mk_fvar(1, u);
    let vt = arena.mk_fvar(2, u);
    let one = arena.intern_term(TermKind::U32Lit(1));

    let ge = mk_wasm_step_u32(arena, SymbolicAluOp::I32GeU, va, vb);
    let cond = arena.mk_eq_typed(u, ge, one);

    // `a - b <= tol` encoded as `I32GeU(tol, a - b) = 1`.
    let ab = mk_wasm_step_u32(arena, SymbolicAluOp::I32Sub, va, vb);
    let le_ab = mk_wasm_step_u32(arena, SymbolicAluOp::I32GeU, vt, ab);
    let then_b = arena.mk_eq_typed(u, le_ab, one);

    // `b - a <= tol` encoded as `I32GeU(tol, b - a) = 1`.
    let ba = mk_wasm_step_u32(arena, SymbolicAluOp::I32Sub, vb, va);
    let le_ba = mk_wasm_step_u32(arena, SymbolicAluOp::I32GeU, vt, ba);
    let else_b = arena.mk_eq_typed(u, le_ba, one);

    let body = mk_c_cond(arena, b, cond, then_b, else_b);
    mk_lam_many(arena, &[(0, u), (1, u), (2, u)], body)
}

fn mk_dirty_rect_update_rhs(arena: &mut HolArena) -> TermId {
    let b = arena.ty_bool();
    let tv0 = arena.ty_var(0);
    let tv1 = arena.ty_var(1);
    let p_b = arena.ty_fun(tv0, b);
    let p_c = arena.ty_fun(tv0, tv1);
    let v_dirty = arena.mk_fvar(0, p_b);
    let v_prev = arena.mk_fvar(1, p_c);
    let v_patch = arena.mk_fvar(2, p_c);
    let v_p = arena.mk_fvar(3, tv0);
    let d_p = arena.mk_app(v_dirty, v_p);
    let patch_p = arena.mk_app(v_patch, v_p);
    let prev_p = arena.mk_app(v_prev, v_p);
    let body = mk_c_cond(arena, tv1, d_p, patch_p, prev_p);
    mk_lam_many(arena, &[(0, p_b), (1, p_c), (2, p_c), (3, tv0)], body)
}

fn mk_framebuffer_equiv_rhs(arena: &mut HolArena) -> TermId {
    let b = arena.ty_bool();
    let tv0 = arena.ty_var(0);
    let tv1 = arena.ty_var(1);
    let p_c = arena.ty_fun(tv0, tv1);
    let cc_b = {
        let t = arena.ty_fun(tv1, b);
        arena.ty_fun(tv1, t)
    };
    let v_rel = arena.mk_fvar(0, cc_b);
    let v_a = arena.mk_fvar(1, p_c);
    let v_b = arena.mk_fvar(2, p_c);
    let v_p = arena.mk_fvar(3, tv0);
    let a_p = arena.mk_app(v_a, v_p);
    let b_p = arena.mk_app(v_b, v_p);
    let rel_ab = mk_app2(arena, v_rel, a_p, b_p);
    let body = mk_c_forall(arena, 3, tv0, rel_ab);
    mk_lam_many(arena, &[(0, cc_b), (1, p_c), (2, p_c)], body)
}

// ============================================================================
// Canonical Theorem Conclusions & Expected Hashes (for `archive/policy`)
// ============================================================================

pub fn mk_exact_effect_refines_preserves_pred_concl(
    arena: &mut HolArena,
    ty_a: TypeId,
    ty_b: TypeId,
) -> TermId {
    let b = arena.ty_bool();
    let lb = ty_list(arena, ty_b);
    let ty_f = arena.ty_fun(ty_a, lb);
    let ty_p = arena.ty_fun(lb, b);
    let v_ref = arena.mk_fvar(0, ty_f);
    let v_opt = arena.mk_fvar(1, ty_f);
    let v_p = arena.mk_fvar(2, ty_p);
    let v_tr = arena.mk_fvar(3, ty_a);

    let h_exact = mk_exact_effect_refines(arena, ty_a, ty_b, v_ref, v_opt);
    let p_ref = {
        let r_tr = arena.mk_app(v_ref, v_tr);
        let pr = arena.mk_app(v_p, r_tr);
        mk_c_forall(arena, 3, ty_a, pr)
    };
    let p_opt = {
        let o_tr = arena.mk_app(v_opt, v_tr);
        let po = arena.mk_app(v_p, o_tr);
        mk_c_forall(arena, 3, ty_a, po)
    };
    let hyps = mk_c_and(arena, h_exact, p_ref);
    let body = mk_c_imp(arena, hyps, p_opt);
    mk_forall_many(arena, &[(0, ty_f), (1, ty_f), (2, ty_p)], body)
}

pub fn mk_durable_before_reply_preserves_crash_safety_concl(
    arena: &mut HolArena,
    ty_k: TypeId,
    ty_t: TypeId,
) -> TermId {
    let b = arena.ty_bool();
    let u = arena.ty_u32();
    let kt_b = {
        let t = arena.ty_fun(ty_t, b);
        arena.ty_fun(ty_k, t)
    };
    let v_resp = arena.mk_fvar(0, kt_b);
    let v_fsync = arena.mk_fvar(1, kt_b);
    let v_dur = arena.mk_fvar(2, kt_b);
    let v_blen = arena.mk_fvar(3, u);
    let v_max = arena.mk_fvar(4, u);

    let hyp = mk_durable_before_reply(arena, ty_k, ty_t, v_resp, v_fsync, v_dur, v_blen, v_max);
    let goal = mk_crash_recovery_safe(arena, ty_k, ty_t, v_resp, v_dur);
    let body = mk_c_imp(arena, hyp, goal);
    mk_forall_many(
        arena,
        &[(0, kt_b), (1, kt_b), (2, kt_b), (3, u), (4, u)],
        body,
    )
}

pub fn mk_dirty_rect_preserves_pixel_equiv_concl(
    arena: &mut HolArena,
    ty_p: TypeId,
    ty_c: TypeId,
) -> TermId {
    let b = arena.ty_bool();
    let p_b = arena.ty_fun(ty_p, b);
    let p_c = arena.ty_fun(ty_p, ty_c);
    let cc_b = {
        let t = arena.ty_fun(ty_c, b);
        arena.ty_fun(ty_c, t)
    };
    let v_rel = arena.mk_fvar(0, cc_b);
    let v_dirty = arena.mk_fvar(1, p_b);
    let v_prev = arena.mk_fvar(2, p_c);
    let v_ref = arena.mk_fvar(3, p_c);
    let v_patch = arena.mk_fvar(4, p_c);
    let v_p = arena.mk_fvar(5, ty_p);

    let dp = arena.mk_app(v_dirty, v_p);
    let not_dp = mk_c_not(arena, dp);
    let patch_p = arena.mk_app(v_patch, v_p);
    let prev_p = arena.mk_app(v_prev, v_p);
    let ref_p = arena.mk_app(v_ref, v_p);

    let h_dirty = {
        let rel = mk_app2(arena, v_rel, patch_p, ref_p);
        let imp = mk_c_imp(arena, dp, rel);
        mk_c_forall(arena, 5, ty_p, imp)
    };
    let h_clean = {
        let rel = mk_app2(arena, v_rel, prev_p, ref_p);
        let imp = mk_c_imp(arena, not_dp, rel);
        mk_c_forall(arena, 5, ty_p, imp)
    };
    let hyps = mk_c_and(arena, h_dirty, h_clean);

    let opt_fb = mk_dirty_rect_update_fn(arena, ty_p, ty_c, v_dirty, v_prev, v_patch);
    let goal = mk_framebuffer_equiv(arena, ty_p, ty_c, v_rel, opt_fb, v_ref);
    let body = mk_c_imp(arena, hyps, goal);
    mk_forall_many(
        arena,
        &[(0, cc_b), (1, p_b), (2, p_c), (3, p_c), (4, p_c)],
        body,
    )
}

pub fn expected_exact_effect_refines_preserves_pred_hash() -> Result<Hash, HolError> {
    let mut a = HolArena::new();
    let tv0 = a.ty_var(0);
    let tv1 = a.ty_var(1);
    let concl = mk_exact_effect_refines_preserves_pred_concl(&mut a, tv0, tv1);
    hash_thm_concl(&a, concl)
}

pub fn expected_durable_before_reply_preserves_crash_safety_hash() -> Result<Hash, HolError> {
    let mut a = HolArena::new();
    let tv0 = a.ty_var(0);
    let tv1 = a.ty_var(1);
    let concl = mk_durable_before_reply_preserves_crash_safety_concl(&mut a, tv0, tv1);
    hash_thm_concl(&a, concl)
}

pub fn expected_dirty_rect_preserves_pixel_equiv_hash() -> Result<Hash, HolError> {
    let mut a = HolArena::new();
    let tv0 = a.ty_var(0);
    let tv1 = a.ty_var(1);
    let concl = mk_dirty_rect_preserves_pixel_equiv_concl(&mut a, tv0, tv1);
    hash_thm_concl(&a, concl)
}

// ============================================================================
// Entrypoint: Conservatively Admit All PR-40 Effect Theories
// ============================================================================

pub fn admit_effects_theory(core: &mut Core) -> Result<EffectsTheoryHashes, CoreError> {
    let nat_list = admit_nat_list(core)?;
    let l = &nat_list.logic;

    // 1. EXACT_EFFECT_REFINES
    let exact_effect_refines_def = admit_or_reuse_def_const(
        core,
        C_EXACT_EFFECT_REFINES,
        2,
        register_effects_sigs,
        mk_exact_effect_refines_rhs,
    )?;
    let exact_effect_refines_unfold = admit_unfold_eq(
        core,
        C_EXACT_EFFECT_REFINES,
        2,
        exact_effect_refines_def,
        |a| {
            let tv0 = a.ty_var(0);
            let tv1 = a.ty_var(1);
            let lb = ty_list(a, tv1);
            let ty_f = a.ty_fun(tv0, lb);
            vec![ty_f, ty_f]
        },
        register_effects_sigs,
        mk_exact_effect_refines_rhs,
    )?;
    let exact_effect_refines_refl =
        prove_and_admit_exact_effect_refines_refl(core, l, exact_effect_refines_unfold)?;
    let exact_effect_refines_trans =
        prove_and_admit_exact_effect_refines_trans(core, l, exact_effect_refines_unfold)?;
    let exact_effect_refines_preserves_pred =
        prove_and_admit_exact_effect_refines_preserves_pred(core, l, exact_effect_refines_unfold)?;

    // 2. QUOTIENT_EFFECT_REFINES
    let quotient_effect_refines_def = admit_or_reuse_def_const(
        core,
        C_QUOTIENT_EFFECT_REFINES,
        2,
        register_effects_sigs,
        mk_quotient_effect_refines_rhs,
    )?;
    let quotient_effect_refines_unfold = admit_unfold_eq(
        core,
        C_QUOTIENT_EFFECT_REFINES,
        2,
        quotient_effect_refines_def,
        |a| {
            let b = a.ty_bool();
            let tv0 = a.ty_var(0);
            let tv1 = a.ty_var(1);
            let lb = ty_list(a, tv1);
            let ty_f = a.ty_fun(tv0, lb);
            let ty_eq = {
                let t = a.ty_fun(lb, b);
                a.ty_fun(lb, t)
            };
            vec![ty_eq, ty_f, ty_f]
        },
        register_effects_sigs,
        mk_quotient_effect_refines_rhs,
    )?;
    let exact_implies_reflexive_quotient = prove_and_admit_exact_implies_reflexive_quotient(
        core,
        l,
        exact_effect_refines_unfold,
        quotient_effect_refines_unfold,
    )?;
    let quotient_preserves_invariant = prove_and_admit_quotient_preserves_invariant(
        core,
        l,
        quotient_effect_refines_unfold,
    )?;

    // 3. DURABLE_BEFORE_REPLY & CRASH_RECOVERY_SAFE
    let durable_before_reply_def = admit_or_reuse_def_const(
        core,
        C_DURABLE_BEFORE_REPLY,
        2,
        register_effects_sigs,
        mk_durable_before_reply_rhs,
    )?;
    let durable_before_reply_unfold = admit_unfold_eq(
        core,
        C_DURABLE_BEFORE_REPLY,
        2,
        durable_before_reply_def,
        |a| {
            let b = a.ty_bool();
            let u = a.ty_u32();
            let tv0 = a.ty_var(0);
            let tv1 = a.ty_var(1);
            let kt_b = {
                let t = a.ty_fun(tv1, b);
                a.ty_fun(tv0, t)
            };
            vec![kt_b, kt_b, kt_b, u, u]
        },
        register_effects_sigs,
        mk_durable_before_reply_rhs,
    )?;

    let crash_recovery_safe_def = admit_or_reuse_def_const(
        core,
        C_CRASH_RECOVERY_SAFE,
        2,
        register_effects_sigs,
        mk_crash_recovery_safe_rhs,
    )?;
    let crash_recovery_safe_unfold = admit_unfold_eq(
        core,
        C_CRASH_RECOVERY_SAFE,
        2,
        crash_recovery_safe_def,
        |a| {
            let b = a.ty_bool();
            let tv0 = a.ty_var(0);
            let tv1 = a.ty_var(1);
            let kt_b = {
                let t = a.ty_fun(tv1, b);
                a.ty_fun(tv0, t)
            };
            vec![kt_b, kt_b]
        },
        register_effects_sigs,
        mk_crash_recovery_safe_rhs,
    )?;

    let durable_before_reply_preserves_crash_safety =
        prove_and_admit_durable_before_reply_preserves_crash_safety(
            core,
            l,
            durable_before_reply_unfold,
            crash_recovery_safe_unfold,
        )?;
    let group_commit_batch_preserves_crash_safety =
        prove_and_admit_group_commit_batch_preserves_crash_safety(
            core,
            l,
            durable_before_reply_unfold,
            durable_before_reply_preserves_crash_safety,
        )?;

    // 4. PIXEL_WITHIN_TOL, DIRTY_RECT_UPDATE & FRAMEBUFFER_EQUIV
    let pixel_within_tol_def = admit_or_reuse_def_const(
        core,
        C_PIXEL_WITHIN_TOL,
        0,
        register_effects_sigs,
        mk_pixel_within_tol_rhs,
    )?;
    let pixel_within_tol_unfold = admit_unfold_eq(
        core,
        C_PIXEL_WITHIN_TOL,
        0,
        pixel_within_tol_def,
        |a| vec![a.ty_u32(), a.ty_u32(), a.ty_u32()],
        register_effects_sigs,
        mk_pixel_within_tol_rhs,
    )?;

    let dirty_rect_update_def = admit_or_reuse_def_const(
        core,
        C_DIRTY_RECT_UPDATE,
        2,
        register_effects_sigs,
        mk_dirty_rect_update_rhs,
    )?;
    let dirty_rect_update_unfold = admit_unfold_eq(
        core,
        C_DIRTY_RECT_UPDATE,
        2,
        dirty_rect_update_def,
        |a| {
            let b = a.ty_bool();
            let tv0 = a.ty_var(0);
            let tv1 = a.ty_var(1);
            let p_b = a.ty_fun(tv0, b);
            let p_c = a.ty_fun(tv0, tv1);
            vec![p_b, p_c, p_c, tv0]
        },
        register_effects_sigs,
        mk_dirty_rect_update_rhs,
    )?;

    let framebuffer_equiv_def = admit_or_reuse_def_const(
        core,
        C_FRAMEBUFFER_EQUIV,
        2,
        register_effects_sigs,
        mk_framebuffer_equiv_rhs,
    )?;
    let framebuffer_equiv_unfold = admit_unfold_eq(
        core,
        C_FRAMEBUFFER_EQUIV,
        2,
        framebuffer_equiv_def,
        |a| {
            let b = a.ty_bool();
            let tv0 = a.ty_var(0);
            let tv1 = a.ty_var(1);
            let p_c = a.ty_fun(tv0, tv1);
            let cc_b = {
                let t = a.ty_fun(tv1, b);
                a.ty_fun(tv1, t)
            };
            vec![cc_b, p_c, p_c]
        },
        register_effects_sigs,
        mk_framebuffer_equiv_rhs,
    )?;

    let dirty_rect_preserves_pixel_equiv = prove_and_admit_dirty_rect_preserves_pixel_equiv(
        core,
        l,
        dirty_rect_update_unfold,
        framebuffer_equiv_unfold,
    )?;
    let dirty_rect_exact_preserves_all_pixels =
        prove_and_admit_dirty_rect_exact_preserves_all_pixels(
            core,
            l,
            dirty_rect_preserves_pixel_equiv,
            framebuffer_equiv_unfold,
        )?;

    // 5. Formal Negative-Control Refutations
    let dropped_fsync_violates_exact_effect_refines =
        prove_and_admit_dropped_fsync_violates_exact(core, &nat_list, exact_effect_refines_unfold)?;
    let reordered_fsync_violates_exact_effect_refines =
        prove_and_admit_reordered_fsync_violates_exact(
            core,
            &nat_list,
            exact_effect_refines_unfold,
        )?;
    let premature_respond_violates_crash_safety =
        prove_and_admit_premature_respond_violates_crash_safety(
            core,
            l,
            crash_recovery_safe_unfold,
        )?;
    let batch_overflow_violates_durable_before_reply =
        prove_and_admit_batch_overflow_violates_dbr(core, l, durable_before_reply_unfold)?;
    let stale_pixel_violates_dirty_rect_equiv =
        prove_and_admit_stale_pixel_violates_dirty_rect(
            core,
            l,
            dirty_rect_update_unfold,
            framebuffer_equiv_unfold,
        )?;
    let stale_rgba_pixel_violates_pixel_tolerance =
        prove_and_admit_stale_rgba_pixel_violates_tol(core, l, pixel_within_tol_unfold)?;

    Ok(EffectsTheoryHashes {
        nat_list,
        exact_effect_refines_def,
        exact_effect_refines_unfold,
        exact_effect_refines_refl,
        exact_effect_refines_trans,
        exact_effect_refines_preserves_pred,
        quotient_effect_refines_def,
        quotient_effect_refines_unfold,
        exact_implies_reflexive_quotient,
        quotient_preserves_invariant,
        durable_before_reply_def,
        durable_before_reply_unfold,
        crash_recovery_safe_def,
        crash_recovery_safe_unfold,
        durable_before_reply_preserves_crash_safety,
        group_commit_batch_preserves_crash_safety,
        pixel_within_tol_def,
        pixel_within_tol_unfold,
        dirty_rect_update_def,
        dirty_rect_update_unfold,
        framebuffer_equiv_def,
        framebuffer_equiv_unfold,
        dirty_rect_preserves_pixel_equiv,
        dirty_rect_exact_preserves_all_pixels,
        dropped_fsync_violates_exact_effect_refines,
        reordered_fsync_violates_exact_effect_refines,
        premature_respond_violates_crash_safety,
        batch_overflow_violates_durable_before_reply,
        stale_pixel_violates_dirty_rect_equiv,
        stale_rgba_pixel_violates_pixel_tolerance,
    })
}

// ============================================================================
// Internal Proof Builders
// ============================================================================

fn exact_unfold_schema(a: &mut HolArena) -> TermId {
    let b = a.ty_bool();
    let tv0 = a.ty_var(0);
    let tv1 = a.ty_var(1);
    let lb = ty_list(a, tv1);
    let ty_f = a.ty_fun(tv0, lb);
    let f0 = a.mk_fvar(0, ty_f);
    let f1 = a.mk_fvar(1, ty_f);
    let tr = a.mk_fvar(2, tv0);
    let lhs = mk_exact_effect_refines(a, tv0, tv1, f0, f1);
    let o_tr = a.mk_app(f1, tr);
    let r_tr = a.mk_app(f0, tr);
    let eq = a.mk_eq_typed(lb, o_tr, r_tr);
    let rhs = mk_c_forall(a, 2, tv0, eq);
    a.mk_eq_typed(b, lhs, rhs)
}

fn quotient_unfold_schema(a: &mut HolArena) -> TermId {
    let b = a.ty_bool();
    let tv0 = a.ty_var(0);
    let tv1 = a.ty_var(1);
    let lb = ty_list(a, tv1);
    let ty_f = a.ty_fun(tv0, lb);
    let ty_eq = {
        let t = a.ty_fun(lb, b);
        a.ty_fun(lb, t)
    };
    let e0 = a.mk_fvar(0, ty_eq);
    let f1 = a.mk_fvar(1, ty_f);
    let f2 = a.mk_fvar(2, ty_f);
    let tr = a.mk_fvar(3, tv0);
    let lhs = mk_quotient_effect_refines(a, tv0, tv1, e0, f1, f2);
    let r_tr = a.mk_app(f1, tr);
    let o_tr = a.mk_app(f2, tr);
    let rel = mk_app2(a, e0, r_tr, o_tr);
    let rhs = mk_c_forall(a, 3, tv0, rel);
    a.mk_eq_typed(b, lhs, rhs)
}

fn dbr_unfold_schema(a: &mut HolArena) -> TermId {
    let b = a.ty_bool();
    let u = a.ty_u32();
    let tv0 = a.ty_var(0);
    let tv1 = a.ty_var(1);
    let kt_b = {
        let t = a.ty_fun(tv1, b);
        a.ty_fun(tv0, t)
    };
    let v_resp = a.mk_fvar(0, kt_b);
    let v_fsync = a.mk_fvar(1, kt_b);
    let v_dur = a.mk_fvar(2, kt_b);
    let v_blen = a.mk_fvar(3, u);
    let v_max = a.mk_fvar(4, u);
    let v_k = a.mk_fvar(5, tv0);
    let v_t = a.mk_fvar(6, tv1);

    let lhs = mk_durable_before_reply(a, tv0, tv1, v_resp, v_fsync, v_dur, v_blen, v_max);
    let one = a.intern_term(TermKind::U32Lit(1));
    let le = mk_wasm_step_u32(a, SymbolicAluOp::I32GeU, v_max, v_blen);
    let c_batch = a.mk_eq_typed(u, le, one);
    let r_kt = mk_app2(a, v_resp, v_k, v_t);
    let f_kt = mk_app2(a, v_fsync, v_k, v_t);
    let d_kt = mk_app2(a, v_dur, v_k, v_t);
    let imp_rf = mk_c_imp(a, r_kt, f_kt);
    let imp_fd = mk_c_imp(a, f_kt, d_kt);
    let c_rf = mk_forall_many(a, &[(5, tv0), (6, tv1)], imp_rf);
    let c_fd = mk_forall_many(a, &[(5, tv0), (6, tv1)], imp_fd);
    let c_rf_fd = mk_c_and(a, c_rf, c_fd);
    let rhs = mk_c_and(a, c_batch, c_rf_fd);
    a.mk_eq_typed(b, lhs, rhs)
}

fn crs_unfold_schema(a: &mut HolArena) -> TermId {
    let b = a.ty_bool();
    let tv0 = a.ty_var(0);
    let tv1 = a.ty_var(1);
    let kt_b = {
        let t = a.ty_fun(tv1, b);
        a.ty_fun(tv0, t)
    };
    let v_resp = a.mk_fvar(0, kt_b);
    let v_dur = a.mk_fvar(1, kt_b);
    let v_k = a.mk_fvar(2, tv0);
    let v_t = a.mk_fvar(3, tv1);
    let lhs = mk_crash_recovery_safe(a, tv0, tv1, v_resp, v_dur);
    let r_kt = mk_app2(a, v_resp, v_k, v_t);
    let d_kt = mk_app2(a, v_dur, v_k, v_t);
    let imp_rd = mk_c_imp(a, r_kt, d_kt);
    let rhs = mk_forall_many(a, &[(2, tv0), (3, tv1)], imp_rd);
    a.mk_eq_typed(b, lhs, rhs)
}

fn dru_unfold_schema(a: &mut HolArena) -> TermId {
    let b = a.ty_bool();
    let tv0 = a.ty_var(0);
    let tv1 = a.ty_var(1);
    let p_b = a.ty_fun(tv0, b);
    let p_c = a.ty_fun(tv0, tv1);
    let v_d = a.mk_fvar(0, p_b);
    let v_prev = a.mk_fvar(1, p_c);
    let v_patch = a.mk_fvar(2, p_c);
    let v_p = a.mk_fvar(3, tv0);
    let lhs = mk_dirty_rect_update(a, tv0, tv1, v_d, v_prev, v_patch, v_p);
    let dp = a.mk_app(v_d, v_p);
    let pp = a.mk_app(v_patch, v_p);
    let prp = a.mk_app(v_prev, v_p);
    let rhs = mk_c_cond(a, tv1, dp, pp, prp);
    a.mk_eq_typed(tv1, lhs, rhs)
}

fn fbe_unfold_schema(a: &mut HolArena) -> TermId {
    let b = a.ty_bool();
    let tv0 = a.ty_var(0);
    let tv1 = a.ty_var(1);
    let p_c = a.ty_fun(tv0, tv1);
    let cc_b = {
        let t = a.ty_fun(tv1, b);
        a.ty_fun(tv1, t)
    };
    let v_rel = a.mk_fvar(0, cc_b);
    let v_a = a.mk_fvar(1, p_c);
    let v_b = a.mk_fvar(2, p_c);
    let v_p = a.mk_fvar(3, tv0);
    let lhs = mk_framebuffer_equiv(a, tv0, tv1, v_rel, v_a, v_b);
    let ap = a.mk_app(v_a, v_p);
    let bp = a.mk_app(v_b, v_p);
    let rel_ab = mk_app2(a, v_rel, ap, bp);
    let rhs = mk_c_forall(a, 3, tv0, rel_ab);
    a.mk_eq_typed(b, lhs, rhs)
}

fn prove_and_admit_exact_effect_refines_refl(
    core: &mut Core,
    l: &LogicHashes,
    exact_unfold: Hash,
) -> Result<Hash, CoreError> {
    let mut a = TheoryArena::new();
    register_effects_sigs(&mut a);
    let tv0 = a.ty_var(0);
    let tv1 = a.ty_var(1);
    let lb = ty_list(&mut a, tv1);
    let ty_f = a.ty_fun(tv0, lb);
    let v_f = a.mk_fvar(0, ty_f);
    let v_tr = a.mk_fvar(1, tv0);
    let f_tr = a.mk_app(v_f, v_tr);
    let schema = exact_unfold_schema(&mut a);

    let mut tp = TheoryProof::new(&mut a);
    let r = tp.refl(f_tr);
    let all_tr = tp.forall_intro(l, 1, tv0, r);
    let u = tp.ref_thm_concl(exact_unfold, schema);
    let u_ff = tp.inst_term(u, vec![(0, ty_f, v_f), (1, ty_f, v_f)]);
    let ex_ff = tp.eq_mp_rev(u_ff, all_tr);
    let _ = tp.forall_intro(l, 0, ty_f, ex_ff);

    let holb = tp.encode_holb()?;
    Ok(core.admit(&holb, Relationship::Theorem)?.thm_hash)
}

fn prove_and_admit_exact_effect_refines_trans(
    core: &mut Core,
    l: &LogicHashes,
    exact_unfold: Hash,
) -> Result<Hash, CoreError> {
    let mut a = TheoryArena::new();
    register_effects_sigs(&mut a);
    let tv0 = a.ty_var(0);
    let tv1 = a.ty_var(1);
    let lb = ty_list(&mut a, tv1);
    let ty_f = a.ty_fun(tv0, lb);
    let v_f = a.mk_fvar(0, ty_f);
    let v_g = a.mk_fvar(1, ty_f);
    let v_h = a.mk_fvar(2, ty_f);
    let v_tr = a.mk_fvar(3, tv0);
    let h_fg = mk_exact_effect_refines(&mut a, tv0, tv1, v_f, v_g);
    let h_gh = mk_exact_effect_refines(&mut a, tv0, tv1, v_g, v_h);
    let hyps = mk_c_and(&mut a, h_fg, h_gh);
    let schema = exact_unfold_schema(&mut a);

    let mut tp = TheoryProof::new(&mut a);
    let a_hyps = tp.assume(hyps);
    let th_fg = tp.conj_l(l, a_hyps);
    let th_gh = tp.conj_r(l, a_hyps);

    let u1 = tp.ref_thm_concl(exact_unfold, schema);
    let u_fg = tp.inst_term(u1, vec![(0, ty_f, v_f), (1, ty_f, v_g)]);
    let all_fg = tp.eq_mp(u_fg, th_fg);
    let eq_gf = tp.forall_elim(l, all_fg, v_tr);

    let u2 = tp.ref_thm_concl(exact_unfold, schema);
    let u_gh = tp.inst_term(u2, vec![(0, ty_f, v_g), (1, ty_f, v_h)]);
    let all_gh = tp.eq_mp(u_gh, th_gh);
    let eq_hg = tp.forall_elim(l, all_gh, v_tr);

    let eq_hf = tp.trans(eq_hg, eq_gf);
    let all_hf = tp.forall_intro(l, 3, tv0, eq_hf);

    let u3 = tp.ref_thm_concl(exact_unfold, schema);
    let u_fh = tp.inst_term(u3, vec![(0, ty_f, v_f), (1, ty_f, v_h)]);
    let ex_fh = tp.eq_mp_rev(u_fh, all_hf);

    let imp = tp.disch(l, hyps, ex_fh);
    let _ = tp.forall_intro_many(l, &[(0, ty_f), (1, ty_f), (2, ty_f)], imp);

    let holb = tp.encode_holb()?;
    Ok(core.admit(&holb, Relationship::Theorem)?.thm_hash)
}

fn prove_and_admit_exact_effect_refines_preserves_pred(
    core: &mut Core,
    l: &LogicHashes,
    exact_unfold: Hash,
) -> Result<Hash, CoreError> {
    let mut a = TheoryArena::new();
    register_effects_sigs(&mut a);
    let b = a.ty_bool();
    let tv0 = a.ty_var(0);
    let tv1 = a.ty_var(1);
    let lb = ty_list(&mut a, tv1);
    let ty_f = a.ty_fun(tv0, lb);
    let ty_p = a.ty_fun(lb, b);
    let v_ref = a.mk_fvar(0, ty_f);
    let v_opt = a.mk_fvar(1, ty_f);
    let v_p = a.mk_fvar(2, ty_p);
    let v_tr = a.mk_fvar(3, tv0);

    let h_exact = mk_exact_effect_refines(&mut a, tv0, tv1, v_ref, v_opt);
    let h_pref = {
        let r_tr = a.mk_app(v_ref, v_tr);
        let pr = a.mk_app(v_p, r_tr);
        mk_c_forall(&mut a, 3, tv0, pr)
    };
    let hyps = mk_c_and(&mut a, h_exact, h_pref);
    let schema = exact_unfold_schema(&mut a);

    let mut tp = TheoryProof::new(&mut a);
    let a_hyps = tp.assume(hyps);
    let th_ex = tp.conj_l(l, a_hyps);
    let th_pr = tp.conj_r(l, a_hyps);

    let u = tp.ref_thm_concl(exact_unfold, schema);
    let u_ro = tp.inst_term(u, vec![(0, ty_f, v_ref), (1, ty_f, v_opt)]);
    let all_eq = tp.eq_mp(u_ro, th_ex);
    let eq_or = tp.forall_elim(l, all_eq, v_tr);
    let eq_ro = tp.sym(eq_or);
    let pr_tr = tp.forall_elim(l, th_pr, v_tr);
    let p_eq = tp.app_eq(v_p, eq_ro);
    let po_tr = tp.eq_mp(p_eq, pr_tr);
    let all_po = tp.forall_intro(l, 3, tv0, po_tr);

    let imp = tp.disch(l, hyps, all_po);
    let _ = tp.forall_intro_many(l, &[(0, ty_f), (1, ty_f), (2, ty_p)], imp);

    let holb = tp.encode_holb()?;
    Ok(core.admit(&holb, Relationship::Theorem)?.thm_hash)
}

fn prove_and_admit_exact_implies_reflexive_quotient(
    core: &mut Core,
    l: &LogicHashes,
    exact_unfold: Hash,
    quot_unfold: Hash,
) -> Result<Hash, CoreError> {
    let mut a = TheoryArena::new();
    register_effects_sigs(&mut a);
    let b = a.ty_bool();
    let tv0 = a.ty_var(0);
    let tv1 = a.ty_var(1);
    let lb = ty_list(&mut a, tv1);
    let ty_f = a.ty_fun(tv0, lb);
    let ty_eq = {
        let t = a.ty_fun(lb, b);
        a.ty_fun(lb, t)
    };
    let v_eq = a.mk_fvar(0, ty_eq);
    let v_ref = a.mk_fvar(1, ty_f);
    let v_opt = a.mk_fvar(2, ty_f);
    let v_tr = a.mk_fvar(3, tv0);
    let v_xs = a.mk_fvar(4, lb);

    let eq_xx = mk_app2(&mut a, v_eq, v_xs, v_xs);
    let h_refl = mk_c_forall(&mut a, 4, lb, eq_xx);
    let h_exact = mk_exact_effect_refines(&mut a, tv0, tv1, v_ref, v_opt);
    let hyps = mk_c_and(&mut a, h_refl, h_exact);

    let ex_schema = exact_unfold_schema(&mut a);
    let q_schema = quotient_unfold_schema(&mut a);
    let r_tr = a.mk_app(v_ref, v_tr);
    let eq_r = a.mk_app(v_eq, r_tr);

    let mut tp = TheoryProof::new(&mut a);
    let a_hyps = tp.assume(hyps);
    let th_refl = tp.conj_l(l, a_hyps);
    let th_ex = tp.conj_r(l, a_hyps);

    let ue = tp.ref_thm_concl(exact_unfold, ex_schema);
    let ue_ro = tp.inst_term(ue, vec![(0, ty_f, v_ref), (1, ty_f, v_opt)]);
    let all_eq = tp.eq_mp(ue_ro, th_ex);
    let eq_or = tp.forall_elim(l, all_eq, v_tr);
    let eq_ro = tp.sym(eq_or);

    let refl_r = tp.forall_elim(l, th_refl, r_tr);
    let eq_rel = tp.app_eq(eq_r, eq_ro);
    let rel_ro = tp.eq_mp(eq_rel, refl_r);
    let all_rel = tp.forall_intro(l, 3, tv0, rel_ro);

    let uq = tp.ref_thm_concl(quot_unfold, q_schema);
    let uq_inst = tp.inst_term(
        uq,
        vec![(0, ty_eq, v_eq), (1, ty_f, v_ref), (2, ty_f, v_opt)],
    );
    let quot_th = tp.eq_mp_rev(uq_inst, all_rel);

    let imp = tp.disch(l, hyps, quot_th);
    let _ = tp.forall_intro_many(l, &[(0, ty_eq), (1, ty_f), (2, ty_f)], imp);

    let holb = tp.encode_holb()?;
    Ok(core.admit(&holb, Relationship::Theorem)?.thm_hash)
}

fn prove_and_admit_quotient_preserves_invariant(
    core: &mut Core,
    l: &LogicHashes,
    quot_unfold: Hash,
) -> Result<Hash, CoreError> {
    let mut a = TheoryArena::new();
    register_effects_sigs(&mut a);
    let b = a.ty_bool();
    let tv0 = a.ty_var(0);
    let tv1 = a.ty_var(1);
    let lb = ty_list(&mut a, tv1);
    let ty_f = a.ty_fun(tv0, lb);
    let ty_p = a.ty_fun(lb, b);
    let ty_eq = {
        let t = a.ty_fun(lb, b);
        a.ty_fun(lb, t)
    };
    let v_eq = a.mk_fvar(0, ty_eq);
    let v_inv = a.mk_fvar(1, ty_p);
    let v_ref = a.mk_fvar(2, ty_f);
    let v_opt = a.mk_fvar(3, ty_f);
    let v_tr = a.mk_fvar(4, tv0);
    let v_xs = a.mk_fvar(5, lb);
    let v_ys = a.mk_fvar(6, lb);

    let h_compat = {
        let i_x = a.mk_app(v_inv, v_xs);
        let eq_xy = mk_app2(&mut a, v_eq, v_xs, v_ys);
        let i_y = a.mk_app(v_inv, v_ys);
        let both = mk_c_and(&mut a, i_x, eq_xy);
        let imp = mk_c_imp(&mut a, both, i_y);
        mk_forall_many(&mut a, &[(5, lb), (6, lb)], imp)
    };
    let h_quot = mk_quotient_effect_refines(&mut a, tv0, tv1, v_eq, v_ref, v_opt);
    let h_ref_inv = {
        let r_tr = a.mk_app(v_ref, v_tr);
        let ir = a.mk_app(v_inv, r_tr);
        mk_c_forall(&mut a, 4, tv0, ir)
    };
    let h_q_r = mk_c_and(&mut a, h_quot, h_ref_inv);
    let hyps = mk_c_and(&mut a, h_compat, h_q_r);
    let q_schema = quotient_unfold_schema(&mut a);
    let r_tr = a.mk_app(v_ref, v_tr);
    let o_tr = a.mk_app(v_opt, v_tr);

    let mut tp = TheoryProof::new(&mut a);
    let a_hyps = tp.assume(hyps);
    let th_compat = tp.conj_l(l, a_hyps);
    let rest = tp.conj_r(l, a_hyps);
    let th_quot = tp.conj_l(l, rest);
    let th_ref_inv = tp.conj_r(l, rest);

    let uq = tp.ref_thm_concl(quot_unfold, q_schema);
    let uq_i = tp.inst_term(
        uq,
        vec![(0, ty_eq, v_eq), (1, ty_f, v_ref), (2, ty_f, v_opt)],
    );
    let all_eq = tp.eq_mp(uq_i, th_quot);
    let eq_ro = tp.forall_elim(l, all_eq, v_tr);
    let ir_tr = tp.forall_elim(l, th_ref_inv, v_tr);
    let both = tp.conj(l, ir_tr, eq_ro);
    let c_ro = tp.forall_elim_many(l, th_compat, &[r_tr, o_tr]);
    let io_tr = tp.mp(l, c_ro, both);
    let all_io = tp.forall_intro(l, 4, tv0, io_tr);

    let imp = tp.disch(l, hyps, all_io);
    let _ = tp.forall_intro_many(l, &[(0, ty_eq), (1, ty_p), (2, ty_f), (3, ty_f)], imp);

    let holb = tp.encode_holb()?;
    Ok(core.admit(&holb, Relationship::Theorem)?.thm_hash)
}

fn prove_and_admit_durable_before_reply_preserves_crash_safety(
    core: &mut Core,
    l: &LogicHashes,
    dbr_unfold: Hash,
    crs_unfold: Hash,
) -> Result<Hash, CoreError> {
    let mut a = TheoryArena::new();
    register_effects_sigs(&mut a);
    let b = a.ty_bool();
    let u = a.ty_u32();
    let tv0 = a.ty_var(0);
    let tv1 = a.ty_var(1);
    let kt_b = {
        let t = a.ty_fun(tv1, b);
        a.ty_fun(tv0, t)
    };
    let v_resp = a.mk_fvar(0, kt_b);
    let v_fsync = a.mk_fvar(1, kt_b);
    let v_dur = a.mk_fvar(2, kt_b);
    let v_blen = a.mk_fvar(3, u);
    let v_max = a.mk_fvar(4, u);
    let v_k = a.mk_fvar(5, tv0);
    let v_t = a.mk_fvar(6, tv1);

    let hyp = mk_durable_before_reply(&mut a, tv0, tv1, v_resp, v_fsync, v_dur, v_blen, v_max);
    let r_kt = mk_app2(&mut a, v_resp, v_k, v_t);
    let dbr_sch = dbr_unfold_schema(&mut a);
    let crs_sch = crs_unfold_schema(&mut a);

    let mut tp = TheoryProof::new(&mut a);
    let a_hyp = tp.assume(hyp);
    let u_dbr = tp.ref_thm_concl(dbr_unfold, dbr_sch);
    let u_dbr_i = tp.inst_term(
        u_dbr,
        vec![
            (0, kt_b, v_resp),
            (1, kt_b, v_fsync),
            (2, kt_b, v_dur),
            (3, u, v_blen),
            (4, u, v_max),
        ],
    );
    let conj_all = tp.eq_mp(u_dbr_i, a_hyp);
    let conj_rf_fd = tp.conj_r(l, conj_all);
    let h_rf = tp.conj_l(l, conj_rf_fd);
    let h_fd = tp.conj_r(l, conj_rf_fd);

    let a_r = tp.assume(r_kt);
    let rf_kt = tp.forall_elim_many(l, h_rf, &[v_k, v_t]);
    let f_kt = tp.mp(l, rf_kt, a_r);
    let fd_kt = tp.forall_elim_many(l, h_fd, &[v_k, v_t]);
    let d_kt = tp.mp(l, fd_kt, f_kt);
    let r_imp_d = tp.disch(l, r_kt, d_kt);
    let all_rd = tp.forall_intro_many(l, &[(5, tv0), (6, tv1)], r_imp_d);

    let u_crs = tp.ref_thm_concl(crs_unfold, crs_sch);
    let u_crs_i = tp.inst_term(u_crs, vec![(0, kt_b, v_resp), (1, kt_b, v_dur)]);
    let crs_th = tp.eq_mp_rev(u_crs_i, all_rd);

    let imp = tp.disch(l, hyp, crs_th);
    let _ = tp.forall_intro_many(
        l,
        &[(0, kt_b), (1, kt_b), (2, kt_b), (3, u), (4, u)],
        imp,
    );

    let holb = tp.encode_holb()?;
    Ok(core.admit(&holb, Relationship::Theorem)?.thm_hash)
}

fn prove_and_admit_group_commit_batch_preserves_crash_safety(
    core: &mut Core,
    l: &LogicHashes,
    dbr_unfold: Hash,
    dbr_preserves_crs: Hash,
) -> Result<Hash, CoreError> {
    let mut a = TheoryArena::new();
    register_effects_sigs(&mut a);
    let b = a.ty_bool();
    let u = a.ty_u32();
    let tv0 = a.ty_var(0);
    let tv1 = a.ty_var(1);
    let kt_b = {
        let t = a.ty_fun(tv1, b);
        a.ty_fun(tv0, t)
    };
    let v_resp = a.mk_fvar(0, kt_b);
    let v_wal = a.mk_fvar(1, kt_b);
    let v_bar = a.mk_fvar(2, kt_b);
    let v_dur = a.mk_fvar(3, kt_b);
    let v_blen = a.mk_fvar(4, u);
    let v_max = a.mk_fvar(5, u);
    let v_k = a.mk_fvar(6, tv0);
    let v_t = a.mk_fvar(7, tv1);

    let ack_fn = {
        let w_kt = mk_app2(&mut a, v_wal, v_k, v_t);
        let b_kt = mk_app2(&mut a, v_bar, v_k, v_t);
        let both = mk_c_and(&mut a, w_kt, b_kt);
        mk_lam_many(&mut a, &[(6, tv0), (7, tv1)], both)
    };

    let one = a.intern_term(TermKind::U32Lit(1));
    let le = mk_wasm_step_u32(&mut a, SymbolicAluOp::I32GeU, v_max, v_blen);
    let h_batch = a.mk_eq_typed(u, le, one);

    let r_kt = mk_app2(&mut a, v_resp, v_k, v_t);
    let w_kt = mk_app2(&mut a, v_wal, v_k, v_t);
    let b_kt = mk_app2(&mut a, v_bar, v_k, v_t);
    let wb_kt = mk_c_and(&mut a, w_kt, b_kt);
    let d_kt = mk_app2(&mut a, v_dur, v_k, v_t);

    let imp_hold = mk_c_imp(&mut a, r_kt, wb_kt);
    let imp_rep = mk_c_imp(&mut a, wb_kt, d_kt);
    let h_hold = mk_forall_many(&mut a, &[(6, tv0), (7, tv1)], imp_hold);
    let h_replay = mk_forall_many(&mut a, &[(6, tv0), (7, tv1)], imp_rep);
    let h_hr = mk_c_and(&mut a, h_hold, h_replay);
    let hyps = mk_c_and(&mut a, h_batch, h_hr);

    let dbr_sch = dbr_unfold_schema(&mut a);
    let crs_thm_sch = mk_durable_before_reply_preserves_crash_safety_concl(&mut a, tv0, tv1);
    let ack_kt = mk_app2(&mut a, ack_fn, v_k, v_t);

    let mut tp = TheoryProof::new(&mut a);
    let a_hyps = tp.assume(hyps);
    let th_batch = tp.conj_l(l, a_hyps);
    let rest = tp.conj_r(l, a_hyps);
    let th_hold = tp.conj_l(l, rest);
    let th_replay = tp.conj_r(l, rest);

    let beta_ack = tp.beta_n(ack_fn, &[v_k, v_t]);

    let r_imp_ack = {
        let a_r = tp.assume(r_kt);
        let h_kt = tp.forall_elim_many(l, th_hold, &[v_k, v_t]);
        let wb = tp.mp(l, h_kt, a_r);
        let ack_th = tp.eq_mp_rev(beta_ack, wb);
        tp.disch(l, r_kt, ack_th)
    };
    let all_r_ack = tp.forall_intro_many(l, &[(6, tv0), (7, tv1)], r_imp_ack);

    let ack_imp_d = {
        let a_ack = tp.assume(ack_kt);
        let wb = tp.eq_mp(beta_ack, a_ack);
        let rep_kt = tp.forall_elim_many(l, th_replay, &[v_k, v_t]);
        let d = tp.mp(l, rep_kt, wb);
        tp.disch(l, ack_kt, d)
    };
    let all_ack_d = tp.forall_intro_many(l, &[(6, tv0), (7, tv1)], ack_imp_d);

    let c_tail = tp.conj(l, all_r_ack, all_ack_d);
    let dbr_body = tp.conj(l, th_batch, c_tail);
    let u_dbr = tp.ref_thm_concl(dbr_unfold, dbr_sch);
    let u_dbr_i = tp.inst_term(
        u_dbr,
        vec![
            (0, kt_b, v_resp),
            (1, kt_b, ack_fn),
            (2, kt_b, v_dur),
            (3, u, v_blen),
            (4, u, v_max),
        ],
    );
    let dbr_th = tp.eq_mp_rev(u_dbr_i, dbr_body);

    let crs_rule = tp.ref_thm_concl(dbr_preserves_crs, crs_thm_sch);
    let crs_inst = tp.forall_elim_many(l, crs_rule, &[v_resp, ack_fn, v_dur, v_blen, v_max]);
    let crs_th = tp.mp(l, crs_inst, dbr_th);

    let imp = tp.disch(l, hyps, crs_th);
    let _ = tp.forall_intro_many(
        l,
        &[(0, kt_b), (1, kt_b), (2, kt_b), (3, kt_b), (4, u), (5, u)],
        imp,
    );

    let holb = tp.encode_holb()?;
    Ok(core.admit(&holb, Relationship::Theorem)?.thm_hash)
}

fn prove_and_admit_dirty_rect_preserves_pixel_equiv(
    core: &mut Core,
    l: &LogicHashes,
    dru_unfold: Hash,
    fbe_unfold: Hash,
) -> Result<Hash, CoreError> {
    let mut a = TheoryArena::new();
    register_effects_sigs(&mut a);
    let b = a.ty_bool();
    let tv0 = a.ty_var(0);
    let tv1 = a.ty_var(1);
    let p_b = a.ty_fun(tv0, b);
    let p_c = a.ty_fun(tv0, tv1);
    let cc_b = {
        let t = a.ty_fun(tv1, b);
        a.ty_fun(tv1, t)
    };
    let v_rel = a.mk_fvar(0, cc_b);
    let v_dirty = a.mk_fvar(1, p_b);
    let v_prev = a.mk_fvar(2, p_c);
    let v_ref = a.mk_fvar(3, p_c);
    let v_patch = a.mk_fvar(4, p_c);
    let v_p = a.mk_fvar(5, tv0);
    let v_b = a.mk_fvar(6, b);

    let dp = a.mk_app(v_dirty, v_p);
    let not_dp = mk_c_not(&mut a, dp);
    let patch_p = a.mk_app(v_patch, v_p);
    let prev_p = a.mk_app(v_prev, v_p);
    let ref_p = a.mk_app(v_ref, v_p);

    let rel_patch_ref = mk_app2(&mut a, v_rel, patch_p, ref_p);
    let imp_dirty = mk_c_imp(&mut a, dp, rel_patch_ref);
    let h_dirty = mk_c_forall(&mut a, 5, tv0, imp_dirty);

    let rel_prev_ref = mk_app2(&mut a, v_rel, prev_p, ref_p);
    let imp_clean = mk_c_imp(&mut a, not_dp, rel_prev_ref);
    let h_clean = mk_c_forall(&mut a, 5, tv0, imp_clean);
    let hyps = mk_c_and(&mut a, h_dirty, h_clean);

    let ct = mk_c_true(&mut a);
    let cf = mk_c_false(&mut a);
    let eq_t = a.mk_eq_typed(b, dp, ct);
    let eq_f = a.mk_eq_typed(b, dp, cf);

    let pred = {
        let eq_b = a.mk_eq_typed(b, dp, v_b);
        let cond_b = mk_c_cond(&mut a, tv1, v_b, patch_p, prev_p);
        let rel_c = mk_app2(&mut a, v_rel, cond_b, ref_p);
        let body = mk_c_imp(&mut a, eq_b, rel_c);
        mk_lam(&mut a, 6, b, body)
    };

    let dru_sch = dru_unfold_schema(&mut a);
    let fbe_sch = fbe_unfold_schema(&mut a);
    let opt_fb = mk_dirty_rect_update_fn(&mut a, tv0, tv1, v_dirty, v_prev, v_patch);

    let mut tp = TheoryProof::new(&mut a);
    let a_hyps = tp.assume(hyps);
    let th_dirty = tp.conj_l(l, a_hyps);
    let th_clean = tp.conj_r(l, a_hyps);

    let case_t = {
        let a_eq_t = tp.assume(eq_t);
        let t_eq_dp = tp.sym(a_eq_t);
        let tr = tp.truth(l);
        let dp_th = tp.eq_mp(t_eq_dp, tr);
        let imp_d = tp.forall_elim(l, th_dirty, v_p);
        let rel_patch = tp.mp(l, imp_d, dp_th);
        let ct_eq = tp.cond_true_step(l, tv1, patch_p, prev_p);
        let ct_sym = tp.sym(ct_eq);
        let rel_l = tp.app_eq(v_rel, ct_sym);
        let ref_r = tp.refl(ref_p);
        let eq_goal = tp.mk_comb(rel_l, ref_r);
        let goal_t = tp.eq_mp(eq_goal, rel_patch);
        tp.disch(l, eq_t, goal_t)
    };

    let case_f = {
        let a_eq_f = tp.assume(eq_f);
        let a_dp = tp.assume(dp);
        let fals = tp.eq_mp(a_eq_f, a_dp);
        let not_dp_th = tp.not_intro(l, dp, fals);
        let imp_c = tp.forall_elim(l, th_clean, v_p);
        let rel_prev = tp.mp(l, imp_c, not_dp_th);
        let cf_eq = tp.cond_false_step(l, tv1, patch_p, prev_p);
        let cf_sym = tp.sym(cf_eq);
        let rel_l = tp.app_eq(v_rel, cf_sym);
        let ref_r = tp.refl(ref_p);
        let eq_goal = tp.mk_comb(rel_l, ref_r);
        let goal_f = tp.eq_mp(eq_goal, rel_prev);
        tp.disch(l, eq_f, goal_f)
    };

    let all_b = tp.bool_ind_step(l, pred, case_t, case_f);
    let at_dp = tp.forall_elim(l, all_b, dp);
    let r_dp = tp.refl(dp);
    let rel_cond = tp.mp(l, at_dp, r_dp);

    let u_dru = tp.ref_thm_concl(dru_unfold, dru_sch);
    let u_dru_i = tp.inst_term(
        u_dru,
        vec![
            (0, p_b, v_dirty),
            (1, p_c, v_prev),
            (2, p_c, v_patch),
            (3, tv0, v_p),
        ],
    );
    let dru_sym = tp.sym(u_dru_i);
    let rel_l = tp.app_eq(v_rel, dru_sym);
    let ref_r = tp.refl(ref_p);
    let eq_opt = tp.mk_comb(rel_l, ref_r);
    let rel_opt = tp.eq_mp(eq_opt, rel_cond);
    let all_p = tp.forall_intro(l, 5, tv0, rel_opt);

    let u_fbe = tp.ref_thm_concl(fbe_unfold, fbe_sch);
    let u_fbe_i = tp.inst_term(
        u_fbe,
        vec![(0, cc_b, v_rel), (1, p_c, opt_fb), (2, p_c, v_ref)],
    );
    let fbe_th = tp.eq_mp_rev(u_fbe_i, all_p);

    let imp = tp.disch(l, hyps, fbe_th);
    let _ = tp.forall_intro_many(
        l,
        &[(0, cc_b), (1, p_b), (2, p_c), (3, p_c), (4, p_c)],
        imp,
    );

    let holb = tp.encode_holb()?;
    Ok(core.admit(&holb, Relationship::Theorem)?.thm_hash)
}

fn prove_and_admit_dirty_rect_exact_preserves_all_pixels(
    core: &mut Core,
    l: &LogicHashes,
    dirty_rect_gen: Hash,
    fbe_unfold: Hash,
) -> Result<Hash, CoreError> {
    let mut a = TheoryArena::new();
    register_effects_sigs(&mut a);
    let b = a.ty_bool();
    let tv0 = a.ty_var(0);
    let tv1 = a.ty_var(1);
    let p_b = a.ty_fun(tv0, b);
    let p_c = a.ty_fun(tv0, tv1);
    let cc_b = {
        let t = a.ty_fun(tv1, b);
        a.ty_fun(tv1, t)
    };
    let v_dirty = a.mk_fvar(0, p_b);
    let v_prev = a.mk_fvar(1, p_c);
    let v_ref = a.mk_fvar(2, p_c);
    let v_patch = a.mk_fvar(3, p_c);
    let v_p = a.mk_fvar(4, tv0);
    let v_c1 = a.mk_fvar(5, tv1);
    let v_c2 = a.mk_fvar(6, tv1);

    let eq_rel = {
        let eq = a.mk_eq_typed(tv1, v_c1, v_c2);
        mk_lam_many(&mut a, &[(5, tv1), (6, tv1)], eq)
    };
    let dp = a.mk_app(v_dirty, v_p);
    let not_dp = mk_c_not(&mut a, dp);
    let patch_p = a.mk_app(v_patch, v_p);
    let prev_p = a.mk_app(v_prev, v_p);
    let ref_p = a.mk_app(v_ref, v_p);

    let eq_patch_ref = a.mk_eq_typed(tv1, patch_p, ref_p);
    let imp_dirty = mk_c_imp(&mut a, dp, eq_patch_ref);
    let h_dirty = mk_c_forall(&mut a, 4, tv0, imp_dirty);

    let eq_prev_ref = a.mk_eq_typed(tv1, prev_p, ref_p);
    let imp_clean = mk_c_imp(&mut a, not_dp, eq_prev_ref);
    let h_clean = mk_c_forall(&mut a, 4, tv0, imp_clean);
    let hyps = mk_c_and(&mut a, h_dirty, h_clean);

    let gen_sch = mk_dirty_rect_preserves_pixel_equiv_concl(&mut a, tv0, tv1);
    let fbe_sch = fbe_unfold_schema(&mut a);
    let opt_fb = mk_dirty_rect_update_fn(&mut a, tv0, tv1, v_dirty, v_prev, v_patch);
    let opt_p = mk_dirty_rect_update(&mut a, tv0, tv1, v_dirty, v_prev, v_patch, v_p);

    let mut tp = TheoryProof::new(&mut a);
    let a_hyps = tp.assume(hyps);
    let th_dirty = tp.conj_l(l, a_hyps);
    let th_clean = tp.conj_r(l, a_hyps);

    let h_dirty_rel = {
        let a_dp = tp.assume(dp);
        let imp = tp.forall_elim(l, th_dirty, v_p);
        let eq_pr = tp.mp(l, imp, a_dp);
        let beta = tp.beta_n(eq_rel, &[patch_p, ref_p]);
        let rel = tp.eq_mp_rev(beta, eq_pr);
        let d = tp.disch(l, dp, rel);
        tp.forall_intro(l, 4, tv0, d)
    };
    let h_clean_rel = {
        let a_ndp = tp.assume(not_dp);
        let imp = tp.forall_elim(l, th_clean, v_p);
        let eq_pr = tp.mp(l, imp, a_ndp);
        let beta = tp.beta_n(eq_rel, &[prev_p, ref_p]);
        let rel = tp.eq_mp_rev(beta, eq_pr);
        let d = tp.disch(l, not_dp, rel);
        tp.forall_intro(l, 4, tv0, d)
    };
    let both = tp.conj(l, h_dirty_rel, h_clean_rel);

    let gen_r = tp.ref_thm_concl(dirty_rect_gen, gen_sch);
    let gen_i = tp.forall_elim_many(l, gen_r, &[eq_rel, v_dirty, v_prev, v_ref, v_patch]);
    let fbe_th = tp.mp(l, gen_i, both);

    let u_fbe = tp.ref_thm_concl(fbe_unfold, fbe_sch);
    let u_fbe_i = tp.inst_term(
        u_fbe,
        vec![(0, cc_b, eq_rel), (1, p_c, opt_fb), (2, p_c, v_ref)],
    );
    let all_rel = tp.eq_mp(u_fbe_i, fbe_th);
    let rel_p = tp.forall_elim(l, all_rel, v_p);
    let beta_opt = tp.beta_n(eq_rel, &[opt_p, ref_p]);
    let eq_opt = tp.eq_mp(beta_opt, rel_p);
    let all_eq = tp.forall_intro(l, 4, tv0, eq_opt);

    let imp = tp.disch(l, hyps, all_eq);
    let _ = tp.forall_intro_many(l, &[(0, p_b), (1, p_c), (2, p_c), (3, p_c)], imp);

    let holb = tp.encode_holb()?;
    Ok(core.admit(&holb, Relationship::Theorem)?.thm_hash)
}

// ============================================================================
// Formal Negative-Control Refutations
// ============================================================================

/// Negative Control 1a (0 hypotheses): Dropping `Fsync` (`[TRUE, FALSE]` vs
/// `[TRUE]`) violates `EXACT_EFFECT_REFINES`.
fn prove_and_admit_dropped_fsync_violates_exact(
    core: &mut Core,
    nl: &NatListHashes,
    exact_unfold: Hash,
) -> Result<Hash, CoreError> {
    let l = &nl.logic;
    let mut a = TheoryArena::new();
    register_effects_sigs(&mut a);
    let b = a.ty_bool();
    let ty_u = ty_unit(&mut a);
    let lb = ty_list(&mut a, b);
    let ty_f = a.ty_fun(ty_u, lb);

    let ct = mk_c_true(&mut a);
    let cf = mk_c_false(&mut a);
    let nil_b = mk_nil(&mut a, b);
    let unit_val = mk_unit_val(&mut a);

    let tail_ref = mk_cons(&mut a, b, cf, nil_b);
    let trace_ref = mk_cons(&mut a, b, ct, tail_ref);
    let trace_drop = mk_cons(&mut a, b, ct, nil_b);

    let f_ref = mk_lam(&mut a, 10, ty_u, trace_ref);
    let f_drop = mk_lam(&mut a, 11, ty_u, trace_drop);
    let claim = mk_exact_effect_refines(&mut a, ty_u, b, f_ref, f_drop);
    let ex_sch = exact_unfold_schema(&mut a);

    let mut tp = TheoryProof::new(&mut a);
    let a_claim = tp.assume(claim);
    let u = tp.ref_thm_concl(exact_unfold, ex_sch);
    let u_ty = tp.inst_type(u, vec![(0, ty_u), (1, b)]);
    let u_i = tp.inst_term(u_ty, vec![(0, ty_f, f_ref), (1, ty_f, f_drop)]);
    let all_eq = tp.eq_mp(u_i, a_claim);
    let at_u = tp.forall_elim(l, all_eq, unit_val);
    let b_drop = tp.beta_n(f_drop, &[unit_val]);
    let b_ref = tp.beta_n(f_ref, &[unit_val]);
    let b_drop_sym = tp.sym(b_drop);
    let eq_1 = tp.trans(b_drop_sym, at_u);
    let eq_traces = tp.trans(eq_1, b_ref); // `[TRUE] = [TRUE, FALSE]`

    let eq_pair = list_cons_inj_step(&mut tp, nl, b, eq_traces);
    let nil_eq_cons = tp.conj_r(l, eq_pair);
    let cons_eq_nil = tp.sym(nil_eq_cons);

    let neq = list_cons_neq_nil_step(&mut tp, nl, b, cf, nil_b);
    let fals = tp.not_elim(l, neq, cons_eq_nil);
    let _ = tp.not_intro(l, claim, fals);

    let holb = tp.encode_holb()?;
    Ok(core.admit(&holb, Relationship::Theorem)?.thm_hash)
}

/// Negative Control 1b (0 hypotheses): Reordering `Fsync` before `WalAppend`
/// (`[TRUE, FALSE]` vs `[FALSE, TRUE]`) violates `EXACT_EFFECT_REFINES`.
fn prove_and_admit_reordered_fsync_violates_exact(
    core: &mut Core,
    nl: &NatListHashes,
    exact_unfold: Hash,
) -> Result<Hash, CoreError> {
    let l = &nl.logic;
    let mut a = TheoryArena::new();
    register_effects_sigs(&mut a);
    let b = a.ty_bool();
    let ty_u = ty_unit(&mut a);
    let lb = ty_list(&mut a, b);
    let ty_f = a.ty_fun(ty_u, lb);

    let ct = mk_c_true(&mut a);
    let cf = mk_c_false(&mut a);
    let nil_b = mk_nil(&mut a, b);
    let unit_val = mk_unit_val(&mut a);

    let tail_ref = mk_cons(&mut a, b, cf, nil_b);
    let trace_ref = mk_cons(&mut a, b, ct, tail_ref);
    let tail_reord = mk_cons(&mut a, b, ct, nil_b);
    let trace_reord = mk_cons(&mut a, b, cf, tail_reord);

    let f_ref = mk_lam(&mut a, 10, ty_u, trace_ref);
    let f_reord = mk_lam(&mut a, 11, ty_u, trace_reord);
    let claim = mk_exact_effect_refines(&mut a, ty_u, b, f_ref, f_reord);
    let ex_sch = exact_unfold_schema(&mut a);
    let eq_tf = a.mk_eq_typed(b, ct, cf);
    let not_tf_concl = mk_c_not(&mut a, eq_tf);

    let mut tp = TheoryProof::new(&mut a);
    let a_claim = tp.assume(claim);
    let u = tp.ref_thm_concl(exact_unfold, ex_sch);
    let u_ty = tp.inst_type(u, vec![(0, ty_u), (1, b)]);
    let u_i = tp.inst_term(u_ty, vec![(0, ty_f, f_ref), (1, ty_f, f_reord)]);
    let all_eq = tp.eq_mp(u_i, a_claim);
    let at_u = tp.forall_elim(l, all_eq, unit_val);
    let b_reord = tp.beta_n(f_reord, &[unit_val]);
    let b_ref = tp.beta_n(f_ref, &[unit_val]);
    let b_reord_sym = tp.sym(b_reord);
    let eq_1 = tp.trans(b_reord_sym, at_u);
    let eq_traces = tp.trans(eq_1, b_ref); // `[FALSE, TRUE] = [TRUE, FALSE]`

    let eq_pair = list_cons_inj_step(&mut tp, nl, b, eq_traces);
    let f_eq_t = tp.conj_l(l, eq_pair);
    let t_eq_f = tp.sym(f_eq_t);

    let not_tf = tp.ref_thm_concl(l.not_true_eq_false, not_tf_concl);
    let fals = tp.not_elim(l, not_tf, t_eq_f);
    let _ = tp.not_intro(l, claim, fals);

    let holb = tp.encode_holb()?;
    Ok(core.admit(&holb, Relationship::Theorem)?.thm_hash)
}

/// Negative Control 2a (0 hypotheses): Emitting `Respond(Ok)` before `fsync_done`
/// (where a crash drops the write so `durable_after_crash = FALSE`) violates
/// `CRASH_RECOVERY_SAFE`.
fn prove_and_admit_premature_respond_violates_crash_safety(
    core: &mut Core,
    l: &LogicHashes,
    crs_unfold: Hash,
) -> Result<Hash, CoreError> {
    let mut a = TheoryArena::new();
    register_effects_sigs(&mut a);
    let b = a.ty_bool();
    let ty_u = ty_unit(&mut a);
    let uu_b = {
        let t = a.ty_fun(ty_u, b);
        a.ty_fun(ty_u, t)
    };
    let ct = mk_c_true(&mut a);
    let cf = mk_c_false(&mut a);
    let unit_val = mk_unit_val(&mut a);

    let resp_premature = mk_lam_many(&mut a, &[(10, ty_u), (11, ty_u)], ct);
    let dur_lost_on_crash = mk_lam_many(&mut a, &[(12, ty_u), (13, ty_u)], cf);
    let claim = mk_crash_recovery_safe(&mut a, ty_u, ty_u, resp_premature, dur_lost_on_crash);
    let crs_sch = crs_unfold_schema(&mut a);

    let mut tp = TheoryProof::new(&mut a);
    let a_claim = tp.assume(claim);
    let u = tp.ref_thm_concl(crs_unfold, crs_sch);
    let u_ty = tp.inst_type(u, vec![(0, ty_u), (1, ty_u)]);
    let u_i = tp.inst_term(
        u_ty,
        vec![(0, uu_b, resp_premature), (1, uu_b, dur_lost_on_crash)],
    );
    let all_imp = tp.eq_mp(u_i, a_claim);
    let imp_uu = tp.forall_elim_many(l, all_imp, &[unit_val, unit_val]);
    let b_resp = tp.beta_n(resp_premature, &[unit_val, unit_val]);
    let tr = tp.truth(l);
    let resp_th = tp.eq_mp_rev(b_resp, tr);
    let dur_th = tp.mp(l, imp_uu, resp_th);
    let b_dur = tp.beta_n(dur_lost_on_crash, &[unit_val, unit_val]);
    let fals = tp.eq_mp(b_dur, dur_th);
    let _ = tp.not_intro(l, claim, fals);

    let holb = tp.encode_holb()?;
    Ok(core.admit(&holb, Relationship::Theorem)?.thm_hash)
}

/// Negative Control 2b: Batching 9 writes when `max_batch_ticks = 8` violates
/// `DURABLE_BEFORE_REPLY` (via `AluStepEval(I32GeU, 8, 9) = 0 ≠ 1`).
fn prove_and_admit_batch_overflow_violates_dbr(
    core: &mut Core,
    l: &LogicHashes,
    dbr_unfold: Hash,
) -> Result<Hash, CoreError> {
    let mut a = TheoryArena::new();
    register_effects_sigs(&mut a);
    let b = a.ty_bool();
    let u = a.ty_u32();
    let ty_u = ty_unit(&mut a);
    let uu_b = {
        let t = a.ty_fun(ty_u, b);
        a.ty_fun(ty_u, t)
    };
    let z = a.intern_term(TermKind::U32Lit(0));
    let one = a.intern_term(TermKind::U32Lit(1));
    let t9 = a.intern_term(TermKind::U32Lit(9));
    let t8 = a.intern_term(TermKind::U32Lit(8));
    let eq_0_1 = a.mk_eq_typed(u, z, one);
    let neq_0_1 = mk_c_not(&mut a, eq_0_1);

    let v_resp = a.mk_fvar(0, uu_b);
    let v_fsync = a.mk_fvar(1, uu_b);
    let v_dur = a.mk_fvar(2, uu_b);
    let claim = mk_durable_before_reply(&mut a, ty_u, ty_u, v_resp, v_fsync, v_dur, t9, t8);
    let dbr_sch = dbr_unfold_schema(&mut a);

    let mut tp = TheoryProof::new(&mut a);
    let a_neq = tp.assume(neq_0_1);
    let a_claim = tp.assume(claim);
    let u_dbr = tp.ref_thm_concl(dbr_unfold, dbr_sch);
    let u_ty = tp.inst_type(u_dbr, vec![(0, ty_u), (1, ty_u)]);
    let u_i = tp.inst_term(
        u_ty,
        vec![
            (0, uu_b, v_resp),
            (1, uu_b, v_fsync),
            (2, uu_b, v_dur),
            (3, u, t9),
            (4, u, t8),
        ],
    );
    let conj_all = tp.eq_mp(u_i, a_claim);
    let le_eq_1 = tp.conj_l(l, conj_all); // `WASM_STEP I32GeU 8 9 = 1`
    let le_eq_0 = alu_eval_step(&mut tp, SymbolicAluOp::I32GeU, 8, 9); // `WASM_STEP I32GeU 8 9 = 0`
    let le_eq_0_sym = tp.sym(le_eq_0);
    let zero_eq_one = tp.trans(le_eq_0_sym, le_eq_1);
    let fals = tp.not_elim(l, a_neq, zero_eq_one);
    let not_claim = tp.not_intro(l, claim, fals);
    let all_not = tp.forall_intro_many(l, &[(0, uu_b), (1, uu_b), (2, uu_b)], not_claim);
    let _ = tp.disch(l, neq_0_1, all_not);

    let holb = tp.encode_holb()?;
    Ok(core.admit(&holb, Relationship::Theorem)?.thm_hash)
}

/// Negative Control 3a (0 hypotheses): Leaving a stale pixel outside the dirty
/// rect (`in_dirty = FALSE`, `fb_prev = TRUE`, `fb_ref = FALSE`) violates exact
/// `FRAMEBUFFER_EQUIV`.
fn prove_and_admit_stale_pixel_violates_dirty_rect(
    core: &mut Core,
    l: &LogicHashes,
    dru_unfold: Hash,
    fbe_unfold: Hash,
) -> Result<Hash, CoreError> {
    let mut a = TheoryArena::new();
    register_effects_sigs(&mut a);
    let b = a.ty_bool();
    let ty_u = ty_unit(&mut a);
    let u_b = a.ty_fun(ty_u, b);
    let bb_b = {
        let t = a.ty_fun(b, b);
        a.ty_fun(b, t)
    };
    let ct = mk_c_true(&mut a);
    let cf = mk_c_false(&mut a);
    let unit_val = mk_unit_val(&mut a);

    let eq_rel = {
        let x = a.mk_fvar(10, b);
        let y = a.mk_fvar(11, b);
        let eq_xy = a.mk_eq_typed(b, x, y);
        mk_lam_many(&mut a, &[(10, b), (11, b)], eq_xy)
    };
    let in_dirty_none = mk_lam(&mut a, 12, ty_u, cf);
    let fb_prev_stale = mk_lam(&mut a, 13, ty_u, ct);
    let fb_ref_bg = mk_lam(&mut a, 14, ty_u, cf);
    let opt_fb = mk_dirty_rect_update_fn(&mut a, ty_u, b, in_dirty_none, fb_prev_stale, fb_ref_bg);
    let claim = mk_framebuffer_equiv(&mut a, ty_u, b, eq_rel, opt_fb, fb_ref_bg);

    let dru_sch = dru_unfold_schema(&mut a);
    let fbe_sch = fbe_unfold_schema(&mut a);
    let eq_tf = a.mk_eq_typed(b, ct, cf);
    let not_tf_concl = mk_c_not(&mut a, eq_tf);

    let mut tp = TheoryProof::new(&mut a);
    let a_claim = tp.assume(claim);
    let u_fbe = tp.ref_thm_concl(fbe_unfold, fbe_sch);
    let u_fbe_ty = tp.inst_type(u_fbe, vec![(0, ty_u), (1, b)]);
    let u_fbe_i = tp.inst_term(
        u_fbe_ty,
        vec![(0, bb_b, eq_rel), (1, u_b, opt_fb), (2, u_b, fb_ref_bg)],
    );
    let all_p = tp.eq_mp(u_fbe_i, a_claim);
    let at_u = tp.forall_elim(l, all_p, unit_val);
    let opt_u = tp.arena_mut().mk_app(opt_fb, unit_val);
    let ref_u = tp.arena_mut().mk_app(fb_ref_bg, unit_val);
    let beta_rel = tp.beta_n(eq_rel, &[opt_u, ref_u]);
    let eq_opt_ref = tp.eq_mp(beta_rel, at_u);

    let u_dru = tp.ref_thm_concl(dru_unfold, dru_sch);
    let u_dru_ty = tp.inst_type(u_dru, vec![(0, ty_u), (1, b)]);
    let u_dru_i = tp.inst_term(
        u_dru_ty,
        vec![
            (0, u_b, in_dirty_none),
            (1, u_b, fb_prev_stale),
            (2, u_b, fb_ref_bg),
            (3, ty_u, unit_val),
        ],
    );
    let b_dirty = tp.beta_n(in_dirty_none, &[unit_val]);
    let b_prev = tp.beta_n(fb_prev_stale, &[unit_val]);
    let b_ref = tp.beta_n(fb_ref_bg, &[unit_val]);
    let c_cond = tp.arena_mut().mk_const(C_COND, vec![b]);
    let cond_eq = tp.app_many_eq(c_cond, &[b_dirty, b_ref, b_prev]);
    let cf_eval = tp.cond_false_step(l, b, cf, ct);
    let opt_eq_true = tp.trans_chain(&[u_dru_i, cond_eq, cf_eval]);

    let opt_eq_true_sym = tp.sym(opt_eq_true);
    let t_eq_ref = tp.trans(opt_eq_true_sym, eq_opt_ref);
    let t_eq_f = tp.trans(t_eq_ref, b_ref);
    let not_tf = tp.ref_thm_concl(l.not_true_eq_false, not_tf_concl);
    let fals = tp.not_elim(l, not_tf, t_eq_f);
    let _ = tp.not_intro(l, claim, fals);

    let holb = tp.encode_holb()?;
    Ok(core.admit(&holb, Relationship::Theorem)?.thm_hash)
}

/// Negative Control 3b: Concrete RGBA stale pixel (`0x00FF0000` vs background
/// `0x00101010`) violates `PIXEL_WITHIN_TOL` at `tol = 0` via `AluStepEval`.
fn prove_and_admit_stale_rgba_pixel_violates_tol(
    core: &mut Core,
    l: &LogicHashes,
    pwt_unfold: Hash,
) -> Result<Hash, CoreError> {
    let mut a = TheoryArena::new();
    register_effects_sigs(&mut a);
    let b = a.ty_bool();
    let u = a.ty_u32();
    let z = a.intern_term(TermKind::U32Lit(0));
    let one = a.intern_term(TermKind::U32Lit(1));
    let stale_val: u32 = 0x00FF_0000;
    let bg_val: u32 = 0x0010_1010;
    let t_stale = a.intern_term(TermKind::U32Lit(stale_val));
    let t_bg = a.intern_term(TermKind::U32Lit(bg_val));
    let eq_0_1 = a.mk_eq_typed(u, z, one);
    let neq_0_1 = mk_c_not(&mut a, eq_0_1);

    let claim = mk_pixel_within_tol(&mut a, t_stale, t_bg, z);

    let pwt_sch = {
        let va = a.mk_fvar(0, u);
        let vb = a.mk_fvar(1, u);
        let vt = a.mk_fvar(2, u);
        let lhs = mk_pixel_within_tol(&mut a, va, vb, vt);
        let ge = mk_wasm_step_u32(&mut a, SymbolicAluOp::I32GeU, va, vb);
        let cond = a.mk_eq_typed(u, ge, one);
        let ab = mk_wasm_step_u32(&mut a, SymbolicAluOp::I32Sub, va, vb);
        let le_ab = mk_wasm_step_u32(&mut a, SymbolicAluOp::I32GeU, vt, ab);
        let then_b = a.mk_eq_typed(u, le_ab, one);
        let ba = mk_wasm_step_u32(&mut a, SymbolicAluOp::I32Sub, vb, va);
        let le_ba = mk_wasm_step_u32(&mut a, SymbolicAluOp::I32GeU, vt, ba);
        let else_b = a.mk_eq_typed(u, le_ba, one);
        let rhs = mk_c_cond(&mut a, b, cond, then_b, else_b);
        a.mk_eq_typed(b, lhs, rhs)
    };

    let then_b = {
        let ab = mk_wasm_step_u32(&mut a, SymbolicAluOp::I32Sub, t_stale, t_bg);
        let le_ab = mk_wasm_step_u32(&mut a, SymbolicAluOp::I32GeU, z, ab);
        a.mk_eq_typed(u, le_ab, one)
    };
    let else_b = {
        let ba = mk_wasm_step_u32(&mut a, SymbolicAluOp::I32Sub, t_bg, t_stale);
        let le_ba = mk_wasm_step_u32(&mut a, SymbolicAluOp::I32GeU, z, ba);
        a.mk_eq_typed(u, le_ba, one)
    };

    let mut tp = TheoryProof::new(&mut a);
    let a_neq = tp.assume(neq_0_1);
    let a_claim = tp.assume(claim);

    let u_pwt = tp.ref_thm_concl(pwt_unfold, pwt_sch);
    let u_i = tp.inst_term(u_pwt, vec![(0, u, t_stale), (1, u, t_bg), (2, u, z)]);
    let cond_th = tp.eq_mp(u_i, a_claim);

    // `WASM_STEP I32GeU stale bg = 1` ==> `(ge = 1) = TRUE` via `deduct_antisym`
    let ge_1 = alu_eval_step(&mut tp, SymbolicAluOp::I32GeU, stale_val, bg_val);
    let tr = tp.truth(l);
    let cond_eq_t = tp.deduct(ge_1, tr);
    let c_cond = tp.arena_mut().mk_const(C_COND, vec![b]);
    let r_then = tp.refl(then_b);
    let r_else = tp.refl(else_b);
    let eq_cond_t = tp.app_many_eq(c_cond, &[cond_eq_t, r_then, r_else]);
    let ct_step = tp.cond_true_step(l, b, then_b, else_b);
    let cond_to_then = tp.trans(eq_cond_t, ct_step);
    let then_th = tp.eq_mp(cond_to_then, cond_th); // `WASM_STEP I32GeU 0 (WASM_STEP I32Sub stale bg) = 1`

    let sub_step = alu_eval_step(&mut tp, SymbolicAluOp::I32Sub, stale_val, bg_val);
    let diff = stale_val.wrapping_sub(bg_val);
    let c_step = tp.arena_mut().mk_const0(CONST_WASM_STEP);
    let op_ge = tp
        .arena_mut()
        .intern_term(TermKind::U32Lit(u32::from(SymbolicAluOp::I32GeU.opcode_byte())));
    let ge_pref = mk_app2(tp.arena_mut(), c_step, op_ge, z);
    let ge_rew = tp.app_eq(ge_pref, sub_step);
    let ge_0 = alu_eval_step(&mut tp, SymbolicAluOp::I32GeU, 0, diff);
    let lhs_eq_0 = tp.trans(ge_rew, ge_0);

    let lhs_eq_0_sym = tp.sym(lhs_eq_0);
    let zero_eq_one = tp.trans(lhs_eq_0_sym, then_th);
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
    fn admit_effects_theory_is_closed_idempotent_and_matches_expected_hashes() {
        let mut core = Core::in_memory();
        let h = admit_effects_theory(&mut core).expect("admit effects theory");

        assert_eq!(
            h.exact_effect_refines_preserves_pred,
            expected_exact_effect_refines_preserves_pred_hash().expect("expected exact hash")
        );
        assert_eq!(
            h.durable_before_reply_preserves_crash_safety,
            expected_durable_before_reply_preserves_crash_safety_hash().expect("expected dbr hash")
        );
        assert_eq!(
            h.dirty_rect_preserves_pixel_equiv,
            expected_dirty_rect_preserves_pixel_equiv_hash().expect("expected dirty_rect hash")
        );

        for entry in core.entries() {
            assert_eq!(
                entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS,
                0,
                "forbidden axiom bits in {}",
                to_hex(&entry.thm_hash)
            );
        }

        let h2 = admit_effects_theory(&mut core).expect("idempotent re-admit");
        assert_eq!(h, h2);

        println!(
            "EFFECTS_THEORY_HASHES exact_preserves_pred={} durable_before_reply_crash_safe={} group_commit_crash_safe={} dirty_rect_pixel_equiv={} dirty_rect_exact={} neg_drop_fsync={} neg_reorder_fsync={} neg_premature_respond={} neg_batch_overflow={} neg_stale_pixel={} neg_stale_rgba={}",
            to_hex(&h.exact_effect_refines_preserves_pred),
            to_hex(&h.durable_before_reply_preserves_crash_safety),
            to_hex(&h.group_commit_batch_preserves_crash_safety),
            to_hex(&h.dirty_rect_preserves_pixel_equiv),
            to_hex(&h.dirty_rect_exact_preserves_all_pixels),
            to_hex(&h.dropped_fsync_violates_exact_effect_refines),
            to_hex(&h.reordered_fsync_violates_exact_effect_refines),
            to_hex(&h.premature_respond_violates_crash_safety),
            to_hex(&h.batch_overflow_violates_durable_before_reply),
            to_hex(&h.stale_pixel_violates_dirty_rect_equiv),
            to_hex(&h.stale_rgba_pixel_violates_pixel_tolerance),
        );
    }
}
