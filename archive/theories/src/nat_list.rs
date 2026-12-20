//! Natural numbers (`Nat`, derived from `HOL_INFINITY`) and polymorphic finite
//! lists/traces (`List<α>`, derived conservatively via witnessed `DefType`) with
//! Peano induction, structural list induction, `LIST_FOLD` primitive recursion,
//! and `APPEND`.
//!
//! Zero new axioms: every type and induction principle is a derived `.holb`
//! theorem using only `HOL_INFINITY`, `HOL_CHOICE`, and `HOL_ETA` from
//! `ALLOWED_FOUNDATIONAL_AXIOMS`.

use holw_core::core::{Core, CoreError};
use holw_core::hol::{
    ConstSig, FoundationalAxiomKind, HolArena, TermId, TypeId, CONST_CHOICE,
};
use holw_core::relation::Relationship;
use holw_core::sha256::Hash;
use holw_sdk::{mk_c_and, mk_c_imp, C_AND, C_IMP};

use crate::logic::{
    admit_logic, admit_or_reuse_def_const, admit_type_with_bijection, admit_unfold_eq, dest_app,
    dest_binop_const, dest_quant_const, mk_app2, mk_app3, mk_app_many, mk_c_cond, mk_c_exists,
    mk_c_exists_pred, mk_c_false, mk_c_forall, mk_c_forall_pred, mk_c_not, mk_c_or, mk_lam,
    register_logic_sigs, LogicHashes, Step, TheoryArena, TheoryProof, TypeBijectionHashes, C_EXISTS, C_FORALL,
    C_NOT, C_OR,
};

// Dedicated constant & type ID block for `nat_list.rs` (`0x3000_0100..0x3000_01FF`).
pub const C_IND_SUC: u32 = 0x3000_0101;
pub const C_IND_ZERO: u32 = 0x3000_0102;
pub const C_IS_NAT_REP: u32 = 0x3000_0103;
pub const TY_NAT: u32 = 0x3000_0104;
pub const C_ABS_NAT: u32 = 0x3000_0105;
pub const C_REP_NAT: u32 = 0x3000_0106;
pub const C_NAT_ZERO: u32 = 0x3000_0107;
pub const C_NAT_SUC: u32 = 0x3000_0108;
pub const C_NAT_PRED: u32 = 0x3000_0109;

pub const C_NIL_REP: u32 = 0x3000_0120;
pub const C_CONS_REP: u32 = 0x3000_0121;
pub const C_IS_LIST_REP: u32 = 0x3000_0122;
pub const TY_LIST: u32 = 0x3000_0123;
pub const C_ABS_LIST: u32 = 0x3000_0124;
pub const C_REP_LIST: u32 = 0x3000_0125;
pub const C_NIL: u32 = 0x3000_0126;
pub const C_CONS: u32 = 0x3000_0127;
pub const C_FOLD_REL: u32 = 0x3000_0128;
pub const C_LIST_FOLD: u32 = 0x3000_0129;
pub const C_APPEND: u32 = 0x3000_012A;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct NatListHashes {
    pub logic: LogicHashes,

    // Nat
    pub infinity_thm: Hash,
    pub ind_suc_def: Hash,
    pub ind_suc_inj: Hash,
    pub ind_suc_not_surj: Hash,
    pub ind_zero_def: Hash,
    pub ind_suc_neq_zero: Hash,
    pub is_nat_rep_def: Hash,
    pub is_nat_rep_unfold: Hash,
    pub is_nat_rep_zero: Hash,
    pub is_nat_rep_suc: Hash,
    pub nat_bij: TypeBijectionHashes,
    pub nat_zero_def: Hash,
    pub nat_suc_def: Hash,
    pub nat_suc_unfold: Hash,
    pub nat_pred_def: Hash,
    pub nat_pred_unfold: Hash,
    pub rep_nat_zero: Hash,
    pub rep_nat_suc: Hash,
    pub nat_suc_neq_zero: Hash,
    pub nat_suc_inj: Hash,
    pub nat_pred_suc: Hash,
    pub nat_induction: Hash,

    // List
    pub nil_rep_def: Hash,
    pub nil_rep_unfold: Hash,
    pub cons_rep_def: Hash,
    pub cons_rep_unfold: Hash,
    pub cons_rep_neq_nil_rep: Hash,
    pub cons_rep_inj: Hash,
    pub is_list_rep_def: Hash,
    pub is_list_rep_unfold: Hash,
    pub is_list_rep_nil: Hash,
    pub is_list_rep_cons: Hash,
    pub list_bij: TypeBijectionHashes,
    pub nil_def: Hash,
    pub cons_def: Hash,
    pub cons_unfold: Hash,
    pub rep_nil: Hash,
    pub rep_cons: Hash,
    pub list_cons_neq_nil: Hash,
    pub list_cons_inj: Hash,
    pub list_induction: Hash,

    // List fold & append
    pub fold_rel_def: Hash,
    pub fold_rel_unfold: Hash,
    pub fold_rel_nil: Hash,
    pub fold_rel_cons: Hash,
    pub fold_rel_ex: Hash,
    pub fold_rel_nil_inv: Hash,
    pub fold_rel_cons_inv: Hash,
    pub fold_rel_uniq: Hash,
    pub list_fold_def: Hash,
    pub list_fold_unfold: Hash,
    pub list_fold_nil: Hash,
    pub list_fold_cons: Hash,
    pub append_def: Hash,
    pub append_unfold: Hash,
    pub append_nil: Hash,
    pub append_cons: Hash,
}

// ============================================================================
// Type & Term Constructors
// ============================================================================

pub fn ty_nat(arena: &mut HolArena) -> TypeId {
    arena.ty_app(TY_NAT, Vec::new())
}

pub fn ty_list(arena: &mut HolArena, elem: TypeId) -> TypeId {
    arena.ty_app(TY_LIST, vec![elem])
}

pub fn ty_list_rep(arena: &mut HolArena, elem: TypeId) -> TypeId {
    let n = ty_nat(arena);
    let b = arena.ty_bool();
    let e_b = arena.ty_fun(elem, b);
    arena.ty_fun(n, e_b)
}

pub fn register_nat_list_sigs(arena: &mut TheoryArena) {
    register_logic_sigs(arena);
    let b = arena.ty_bool();
    let ind = arena.ty_ind();
    let ind_fn = arena.ty_fun(ind, ind);
    let ind_b = arena.ty_fun(ind, b);
    arena.consts.entry(C_IND_SUC).or_insert(ConstSig {
        ty_arity: 0,
        ty: ind_fn,
    });
    arena
        .consts
        .entry(C_IND_ZERO)
        .or_insert(ConstSig { ty_arity: 0, ty: ind });
    arena.consts.entry(C_IS_NAT_REP).or_insert(ConstSig {
        ty_arity: 0,
        ty: ind_b,
    });

    arena.type_arities.entry(TY_NAT).or_insert(0);
    let nat = ty_nat(arena);
    let ind_nat = arena.ty_fun(ind, nat);
    let nat_ind = arena.ty_fun(nat, ind);
    let nat_nat = arena.ty_fun(nat, nat);
    arena.consts.entry(C_ABS_NAT).or_insert(ConstSig {
        ty_arity: 0,
        ty: ind_nat,
    });
    arena.consts.entry(C_REP_NAT).or_insert(ConstSig {
        ty_arity: 0,
        ty: nat_ind,
    });
    arena
        .consts
        .entry(C_NAT_ZERO)
        .or_insert(ConstSig { ty_arity: 0, ty: nat });
    arena.consts.entry(C_NAT_SUC).or_insert(ConstSig {
        ty_arity: 0,
        ty: nat_nat,
    });
    arena.consts.entry(C_NAT_PRED).or_insert(ConstSig {
        ty_arity: 0,
        ty: nat_nat,
    });

    arena.type_arities.entry(TY_LIST).or_insert(1);
    let tv0 = arena.ty_var(0);
    let tv1 = arena.ty_var(1);
    let lrep = ty_list_rep(arena, tv0);
    let cons_rep_ty = {
        let r_r = arena.ty_fun(lrep, lrep);
        arena.ty_fun(tv0, r_r)
    };
    let is_lrep_ty = arena.ty_fun(lrep, b);
    let list0 = ty_list(arena, tv0);
    let abs_l_ty = arena.ty_fun(lrep, list0);
    let rep_l_ty = arena.ty_fun(list0, lrep);
    let cons_ty = {
        let l_l = arena.ty_fun(list0, list0);
        arena.ty_fun(tv0, l_l)
    };
    let step_ty = {
        let b_b = arena.ty_fun(tv1, tv1);
        arena.ty_fun(tv0, b_b)
    };
    let fold_rel_ty = {
        let v_b = arena.ty_fun(tv1, b);
        let l_v_b = arena.ty_fun(list0, v_b);
        let f_l = arena.ty_fun(step_ty, l_v_b);
        arena.ty_fun(tv1, f_l)
    };
    let list_fold_ty = {
        let l_v = arena.ty_fun(list0, tv1);
        let f_l = arena.ty_fun(step_ty, l_v);
        arena.ty_fun(tv1, f_l)
    };
    let append_ty = {
        let l_l = arena.ty_fun(list0, list0);
        arena.ty_fun(list0, l_l)
    };

    arena.consts.entry(C_NIL_REP).or_insert(ConstSig {
        ty_arity: 1,
        ty: lrep,
    });
    arena.consts.entry(C_CONS_REP).or_insert(ConstSig {
        ty_arity: 1,
        ty: cons_rep_ty,
    });
    arena.consts.entry(C_IS_LIST_REP).or_insert(ConstSig {
        ty_arity: 1,
        ty: is_lrep_ty,
    });
    arena.consts.entry(C_ABS_LIST).or_insert(ConstSig {
        ty_arity: 1,
        ty: abs_l_ty,
    });
    arena.consts.entry(C_REP_LIST).or_insert(ConstSig {
        ty_arity: 1,
        ty: rep_l_ty,
    });
    arena.consts.entry(C_NIL).or_insert(ConstSig {
        ty_arity: 1,
        ty: list0,
    });
    arena.consts.entry(C_CONS).or_insert(ConstSig {
        ty_arity: 1,
        ty: cons_ty,
    });
    arena.consts.entry(C_FOLD_REL).or_insert(ConstSig {
        ty_arity: 2,
        ty: fold_rel_ty,
    });
    arena.consts.entry(C_LIST_FOLD).or_insert(ConstSig {
        ty_arity: 2,
        ty: list_fold_ty,
    });
    arena.consts.entry(C_APPEND).or_insert(ConstSig {
        ty_arity: 1,
        ty: append_ty,
    });
}

pub fn mk_nat_zero(arena: &mut HolArena) -> TermId {
    arena.mk_const0(C_NAT_ZERO)
}

pub fn mk_nat_suc(arena: &mut HolArena, n: TermId) -> TermId {
    let c = arena.mk_const0(C_NAT_SUC);
    arena.mk_app(c, n)
}

pub fn mk_nat_pred(arena: &mut HolArena, n: TermId) -> TermId {
    let c = arena.mk_const0(C_NAT_PRED);
    arena.mk_app(c, n)
}

pub fn mk_nil(arena: &mut HolArena, elem_ty: TypeId) -> TermId {
    arena.mk_const(C_NIL, vec![elem_ty])
}

pub fn mk_cons(arena: &mut HolArena, elem_ty: TypeId, e: TermId, t: TermId) -> TermId {
    let c = arena.mk_const(C_CONS, vec![elem_ty]);
    mk_app2(arena, c, e, t)
}

pub fn mk_list_fold(
    arena: &mut HolArena,
    elem_ty: TypeId,
    acc_ty: TypeId,
    base: TermId,
    step: TermId,
    list: TermId,
) -> TermId {
    let c = arena.mk_const(C_LIST_FOLD, vec![elem_ty, acc_ty]);
    mk_app3(arena, c, base, step, list)
}

pub fn mk_append(arena: &mut HolArena, elem_ty: TypeId, xs: TermId, ys: TermId) -> TermId {
    let c = arena.mk_const(C_APPEND, vec![elem_ty]);
    mk_app2(arena, c, xs, ys)
}

// ============================================================================
// Reusable Proof Helpers for `Nat` and `List`
// ============================================================================

/// From `⊢ NOT p`, derive `⊢ p = FALSE`.
pub fn not_to_eq_false(tp: &mut TheoryProof<'_>, l: &LogicHashes, th_not_p: Step) -> Step {
    let (_, p) = dest_app(tp.arena(), th_not_p.concl).expect("not_to_eq_false");
    let cf = mk_c_false(tp.arena_mut());
    let a_p = tp.assume(p);
    let f_from_p = tp.not_elim(l, th_not_p, a_p);
    let a_f = tp.assume(cf);
    let p_from_f = tp.false_elim(l, a_f, p);
    tp.deduct(p_from_f, f_from_p)
}

/// Apply `list_induction` to prove `⊢ ∀t:List<elem_ty>. pred t` from `th_nil` (`pred NIL`)
/// and `th_step` (`∀e t. pred t → pred (CONS e t)`).
pub fn list_induction_step(
    tp: &mut TheoryProof<'_>,
    nl: &NatListHashes,
    elem_ty: TypeId,
    pred: TermId,
    th_nil: Step,
    th_step: Step,
) -> Step {
    let l = &nl.logic;
    let tv0 = tp.arena_mut().ty_var(0);
    let b = tp.arena().ty_bool();
    let l0 = ty_list(tp.arena_mut(), tv0);
    let pty = tp.arena_mut().ty_fun(l0, b);
    let vp = tp.arena_mut().mk_fvar(0, pty);
    let ve = tp.arena_mut().mk_fvar(1, tv0);
    let vt = tp.arena_mut().mk_fvar(2, l0);
    let nil0 = mk_nil(tp.arena_mut(), tv0);
    let p_nil = tp.arena_mut().mk_app(vp, nil0);
    let p_t = tp.arena_mut().mk_app(vp, vt);
    let cons_et = mk_cons(tp.arena_mut(), tv0, ve, vt);
    let p_cons = tp.arena_mut().mk_app(vp, cons_et);
    let imp_step = mk_c_imp(tp.arena_mut(), p_t, p_cons);
    let all_t = mk_c_forall(tp.arena_mut(), 2, l0, imp_step);
    let all_et = mk_c_forall(tp.arena_mut(), 1, tv0, all_t);
    let hyp = mk_c_and(tp.arena_mut(), p_nil, all_et);
    let concl_all = mk_c_forall_pred(tp.arena_mut(), l0, vp);
    let schema = mk_c_imp(tp.arena_mut(), hyp, concl_all);

    let r = tp.ref_thm_concl(nl.list_induction, schema);
    let it = tp.inst_type(r, vec![(0, elem_ty)]);
    let lc = ty_list(tp.arena_mut(), elem_ty);
    let pty_c = tp.arena_mut().ty_fun(lc, b);
    let inst = tp.inst_term(it, vec![(0, pty_c, pred)]);
    let both = tp.conj(l, th_nil, th_step);
    tp.mp(l, inst, both)
}

pub fn list_cons_neq_nil_step(
    tp: &mut TheoryProof<'_>,
    nl: &NatListHashes,
    elem_ty: TypeId,
    e: TermId,
    t: TermId,
) -> Step {
    let tv0 = tp.arena_mut().ty_var(0);
    let l0 = ty_list(tp.arena_mut(), tv0);
    let ve = tp.arena_mut().mk_fvar(0, tv0);
    let vt = tp.arena_mut().mk_fvar(1, l0);
    let c = mk_cons(tp.arena_mut(), tv0, ve, vt);
    let n = mk_nil(tp.arena_mut(), tv0);
    let eq = tp.arena_mut().mk_eq_typed(l0, c, n);
    let schema = mk_c_not(tp.arena_mut(), eq);
    let r = tp.ref_thm_concl(nl.list_cons_neq_nil, schema);
    let it = tp.inst_type(r, vec![(0, elem_ty)]);
    let lc = ty_list(tp.arena_mut(), elem_ty);
    tp.inst_term(it, vec![(0, elem_ty, e), (1, lc, t)])
}

pub fn list_cons_inj_step(
    tp: &mut TheoryProof<'_>,
    nl: &NatListHashes,
    elem_ty: TypeId,
    eq_step: Step,
) -> Step {
    let l = &nl.logic;
    let (_, lhs, rhs) = tp.arena().dest_eq(eq_step.concl).expect("cons_inj eq");
    let (f1, t1) = dest_app(tp.arena(), lhs).expect("cons_inj lhs");
    let (_, e1) = dest_app(tp.arena(), f1).expect("cons_inj e1");
    let (f2, t2) = dest_app(tp.arena(), rhs).expect("cons_inj rhs");
    let (_, e2) = dest_app(tp.arena(), f2).expect("cons_inj e2");

    let tv0 = tp.arena_mut().ty_var(0);
    let l0 = ty_list(tp.arena_mut(), tv0);
    let ve1 = tp.arena_mut().mk_fvar(0, tv0);
    let vt1 = tp.arena_mut().mk_fvar(1, l0);
    let ve2 = tp.arena_mut().mk_fvar(2, tv0);
    let vt2 = tp.arena_mut().mk_fvar(3, l0);
    let c1 = mk_cons(tp.arena_mut(), tv0, ve1, vt1);
    let c2 = mk_cons(tp.arena_mut(), tv0, ve2, vt2);
    let hyp = tp.arena_mut().mk_eq_typed(l0, c1, c2);
    let ee = tp.arena_mut().mk_eq_typed(tv0, ve1, ve2);
    let tt = tp.arena_mut().mk_eq_typed(l0, vt1, vt2);
    let both = mk_c_and(tp.arena_mut(), ee, tt);
    let schema = mk_c_imp(tp.arena_mut(), hyp, both);
    let r = tp.ref_thm_concl(nl.list_cons_inj, schema);
    let it = tp.inst_type(r, vec![(0, elem_ty)]);
    let lc = ty_list(tp.arena_mut(), elem_ty);
    let inst = tp.inst_term(
        it,
        vec![(0, elem_ty, e1), (1, lc, t1), (2, elem_ty, e2), (3, lc, t2)],
    );
    tp.mp(l, inst, eq_step)
}

pub fn list_fold_nil_step(
    tp: &mut TheoryProof<'_>,
    nl: &NatListHashes,
    elem_ty: TypeId,
    acc_ty: TypeId,
    base: TermId,
    step: TermId,
) -> Step {
    let tv0 = tp.arena_mut().ty_var(0);
    let tv1 = tp.arena_mut().ty_var(1);
    let vb = tp.arena_mut().mk_fvar(0, tv1);
    let fty = {
        let bb = tp.arena_mut().ty_fun(tv1, tv1);
        tp.arena_mut().ty_fun(tv0, bb)
    };
    let vf = tp.arena_mut().mk_fvar(1, fty);
    let nil0 = mk_nil(tp.arena_mut(), tv0);
    let lhs = mk_list_fold(tp.arena_mut(), tv0, tv1, vb, vf, nil0);
    let schema = tp.arena_mut().mk_eq_typed(tv1, lhs, vb);
    let r = tp.ref_thm_concl(nl.list_fold_nil, schema);
    let it = tp.inst_type(r, vec![(0, elem_ty), (1, acc_ty)]);
    let fty_c = {
        let bb = tp.arena_mut().ty_fun(acc_ty, acc_ty);
        tp.arena_mut().ty_fun(elem_ty, bb)
    };
    tp.inst_term(it, vec![(0, acc_ty, base), (1, fty_c, step)])
}

#[allow(clippy::too_many_arguments)]
pub fn list_fold_cons_step(
    tp: &mut TheoryProof<'_>,
    nl: &NatListHashes,
    elem_ty: TypeId,
    acc_ty: TypeId,
    base: TermId,
    step: TermId,
    e: TermId,
    t: TermId,
) -> Step {
    let tv0 = tp.arena_mut().ty_var(0);
    let tv1 = tp.arena_mut().ty_var(1);
    let l0 = ty_list(tp.arena_mut(), tv0);
    let vb = tp.arena_mut().mk_fvar(0, tv1);
    let fty = {
        let bb = tp.arena_mut().ty_fun(tv1, tv1);
        tp.arena_mut().ty_fun(tv0, bb)
    };
    let vf = tp.arena_mut().mk_fvar(1, fty);
    let ve = tp.arena_mut().mk_fvar(2, tv0);
    let vt = tp.arena_mut().mk_fvar(3, l0);
    let cons_et = mk_cons(tp.arena_mut(), tv0, ve, vt);
    let lhs = mk_list_fold(tp.arena_mut(), tv0, tv1, vb, vf, cons_et);
    let rec = mk_list_fold(tp.arena_mut(), tv0, tv1, vb, vf, vt);
    let rhs = mk_app2(tp.arena_mut(), vf, ve, rec);
    let schema = tp.arena_mut().mk_eq_typed(tv1, lhs, rhs);
    let r = tp.ref_thm_concl(nl.list_fold_cons, schema);
    let it = tp.inst_type(r, vec![(0, elem_ty), (1, acc_ty)]);
    let fty_c = {
        let bb = tp.arena_mut().ty_fun(acc_ty, acc_ty);
        tp.arena_mut().ty_fun(elem_ty, bb)
    };
    let lc = ty_list(tp.arena_mut(), elem_ty);
    tp.inst_term(
        it,
        vec![
            (0, acc_ty, base),
            (1, fty_c, step),
            (2, elem_ty, e),
            (3, lc, t),
        ],
    )
}

pub fn append_nil_step(
    tp: &mut TheoryProof<'_>,
    nl: &NatListHashes,
    elem_ty: TypeId,
    ys: TermId,
) -> Step {
    let tv0 = tp.arena_mut().ty_var(0);
    let l0 = ty_list(tp.arena_mut(), tv0);
    let vys = tp.arena_mut().mk_fvar(0, l0);
    let nil0 = mk_nil(tp.arena_mut(), tv0);
    let lhs = mk_append(tp.arena_mut(), tv0, nil0, vys);
    let schema = tp.arena_mut().mk_eq_typed(l0, lhs, vys);
    let r = tp.ref_thm_concl(nl.append_nil, schema);
    let it = tp.inst_type(r, vec![(0, elem_ty)]);
    let lc = ty_list(tp.arena_mut(), elem_ty);
    tp.inst_term(it, vec![(0, lc, ys)])
}

pub fn append_cons_step(
    tp: &mut TheoryProof<'_>,
    nl: &NatListHashes,
    elem_ty: TypeId,
    e: TermId,
    xs: TermId,
    ys: TermId,
) -> Step {
    let tv0 = tp.arena_mut().ty_var(0);
    let l0 = ty_list(tp.arena_mut(), tv0);
    let ve = tp.arena_mut().mk_fvar(0, tv0);
    let vxs = tp.arena_mut().mk_fvar(1, l0);
    let vys = tp.arena_mut().mk_fvar(2, l0);
    let c_ex = mk_cons(tp.arena_mut(), tv0, ve, vxs);
    let lhs = mk_append(tp.arena_mut(), tv0, c_ex, vys);
    let app_xy = mk_append(tp.arena_mut(), tv0, vxs, vys);
    let rhs = mk_cons(tp.arena_mut(), tv0, ve, app_xy);
    let schema = tp.arena_mut().mk_eq_typed(l0, lhs, rhs);
    let r = tp.ref_thm_concl(nl.append_cons, schema);
    let it = tp.inst_type(r, vec![(0, elem_ty)]);
    let lc = ty_list(tp.arena_mut(), elem_ty);
    tp.inst_term(it, vec![(0, elem_ty, e), (1, lc, xs), (2, lc, ys)])
}

// ============================================================================
// Private Definition RHS Builders
// ============================================================================

fn mk_ind_suc_pred_body(arena: &mut HolArena, vf: TermId) -> TermId {
    let ind = arena.ty_ind();
    let vx = arena.mk_fvar(1, ind);
    let vy = arena.mk_fvar(2, ind);
    let fx = arena.mk_app(vf, vx);
    let fy = arena.mk_app(vf, vy);
    let fx_fy = arena.mk_eq_typed(ind, fx, fy);
    let x_y = arena.mk_eq_typed(ind, vx, vy);
    let inj_body = mk_c_imp(arena, fx_fy, x_y);
    let inj_y = mk_c_forall(arena, 2, ind, inj_body);
    let inj = mk_c_forall(arena, 1, ind, inj_y);
    let fx_y = arena.mk_eq_typed(ind, fx, vy);
    let ex_x = mk_c_exists(arena, 1, ind, fx_y);
    let surj = mk_c_forall(arena, 2, ind, ex_x);
    let not_surj = mk_c_not(arena, surj);
    mk_c_and(arena, inj, not_surj)
}

fn mk_ind_suc_rhs(arena: &mut HolArena) -> TermId {
    let ind = arena.ty_ind();
    let ind_fn = arena.ty_fun(ind, ind);
    let vf = arena.mk_fvar(0, ind_fn);
    let body = mk_ind_suc_pred_body(arena, vf);
    let pred = mk_lam(arena, 0, ind_fn, body);
    let ch = arena.mk_const(CONST_CHOICE, vec![ind_fn]);
    arena.mk_app(ch, pred)
}

fn mk_ind_zero_rhs(arena: &mut HolArena) -> TermId {
    let ind = arena.ty_ind();
    let vz = arena.mk_fvar(0, ind);
    let vx = arena.mk_fvar(1, ind);
    let suc = arena.mk_const0(C_IND_SUC);
    let sx = arena.mk_app(suc, vx);
    let eq = arena.mk_eq_typed(ind, sx, vz);
    let neq = mk_c_not(arena, eq);
    let all_x = mk_c_forall(arena, 1, ind, neq);
    let pred = mk_lam(arena, 0, ind, all_x);
    let ch = arena.mk_const(CONST_CHOICE, vec![ind]);
    arena.mk_app(ch, pred)
}

fn mk_is_nat_rep_rhs(arena: &mut HolArena) -> TermId {
    let ind = arena.ty_ind();
    let b = arena.ty_bool();
    let pty = arena.ty_fun(ind, b);
    let vn = arena.mk_fvar(0, ind);
    let vp = arena.mk_fvar(1, pty);
    let vk = arena.mk_fvar(2, ind);
    let z = arena.mk_const0(C_IND_ZERO);
    let s = arena.mk_const0(C_IND_SUC);
    let pz = arena.mk_app(vp, z);
    let pk = arena.mk_app(vp, vk);
    let sk = arena.mk_app(s, vk);
    let psk = arena.mk_app(vp, sk);
    let step_body = mk_c_imp(arena, pk, psk);
    let step_all = mk_c_forall(arena, 2, ind, step_body);
    let pn = arena.mk_app(vp, vn);
    let i2 = mk_c_imp(arena, step_all, pn);
    let i1 = mk_c_imp(arena, pz, i2);
    let all_p = mk_c_forall(arena, 1, pty, i1);
    mk_lam(arena, 0, ind, all_p)
}

fn mk_nat_zero_rhs(arena: &mut HolArena) -> TermId {
    let abs = arena.mk_const0(C_ABS_NAT);
    let z = arena.mk_const0(C_IND_ZERO);
    arena.mk_app(abs, z)
}

fn mk_nat_suc_rhs(arena: &mut HolArena) -> TermId {
    let nat = ty_nat(arena);
    let vn = arena.mk_fvar(0, nat);
    let abs = arena.mk_const0(C_ABS_NAT);
    let rep = arena.mk_const0(C_REP_NAT);
    let isuc = arena.mk_const0(C_IND_SUC);
    let rn = arena.mk_app(rep, vn);
    let irn = arena.mk_app(isuc, rn);
    let body = arena.mk_app(abs, irn);
    mk_lam(arena, 0, nat, body)
}

fn mk_nat_pred_rhs(arena: &mut HolArena) -> TermId {
    let nat = ty_nat(arena);
    let vn = arena.mk_fvar(0, nat);
    let vk = arena.mk_fvar(1, nat);
    let sk = mk_nat_suc(arena, vk);
    let eq = arena.mk_eq_typed(nat, sk, vn);
    let pred = mk_lam(arena, 1, nat, eq);
    let ch = arena.mk_const(CONST_CHOICE, vec![nat]);
    let body = arena.mk_app(ch, pred);
    mk_lam(arena, 0, nat, body)
}

fn mk_nil_rep_rhs(arena: &mut HolArena) -> TermId {
    let tv0 = arena.ty_var(0);
    let nat = ty_nat(arena);
    let cf = mk_c_false(arena);
    let lx = arena.mk_abs(tv0, cf);
    arena.mk_abs(nat, lx)
}

fn mk_cons_rep_rhs(arena: &mut HolArena) -> TermId {
    let tv0 = arena.ty_var(0);
    let nat = ty_nat(arena);
    let b = arena.ty_bool();
    let e_b = arena.ty_fun(tv0, b);
    let lrep = ty_list_rep(arena, tv0);
    let ve = arena.mk_fvar(0, tv0);
    let vr = arena.mk_fvar(1, lrep);
    let vn = arena.mk_fvar(2, nat);
    let vx = arena.mk_fvar(3, tv0);
    let nz = mk_nat_zero(arena);
    let is_z = arena.mk_eq_typed(nat, vn, nz);
    let x_eq_e = arena.mk_eq_typed(tv0, vx, ve);
    let hd_fn = mk_lam(arena, 3, tv0, x_eq_e);
    let pn = mk_nat_pred(arena, vn);
    let tl_fn = arena.mk_app(vr, pn);
    let cond = mk_c_cond(arena, e_b, is_z, hd_fn, tl_fn);
    let ln = mk_lam(arena, 2, nat, cond);
    let lr = mk_lam(arena, 1, lrep, ln);
    mk_lam(arena, 0, tv0, lr)
}

fn mk_is_list_rep_rhs(arena: &mut HolArena) -> TermId {
    let tv0 = arena.ty_var(0);
    let b = arena.ty_bool();
    let lrep = ty_list_rep(arena, tv0);
    let pty = arena.ty_fun(lrep, b);
    let vl = arena.mk_fvar(0, lrep);
    let vp = arena.mk_fvar(1, pty);
    let ve = arena.mk_fvar(2, tv0);
    let vr = arena.mk_fvar(3, lrep);
    let nil_r = arena.mk_const(C_NIL_REP, vec![tv0]);
    let cons_r = arena.mk_const(C_CONS_REP, vec![tv0]);
    let p_nil = arena.mk_app(vp, nil_r);
    let p_r = arena.mk_app(vp, vr);
    let c_er = mk_app2(arena, cons_r, ve, vr);
    let p_cer = arena.mk_app(vp, c_er);
    let imp_step = mk_c_imp(arena, p_r, p_cer);
    let all_r = mk_c_forall(arena, 3, lrep, imp_step);
    let all_er = mk_c_forall(arena, 2, tv0, all_r);
    let p_l = arena.mk_app(vp, vl);
    let i2 = mk_c_imp(arena, all_er, p_l);
    let i1 = mk_c_imp(arena, p_nil, i2);
    let all_p = mk_c_forall(arena, 1, pty, i1);
    mk_lam(arena, 0, lrep, all_p)
}

fn mk_nil_rhs(arena: &mut HolArena) -> TermId {
    let tv0 = arena.ty_var(0);
    let abs = arena.mk_const(C_ABS_LIST, vec![tv0]);
    let nr = arena.mk_const(C_NIL_REP, vec![tv0]);
    arena.mk_app(abs, nr)
}

fn mk_cons_rhs(arena: &mut HolArena) -> TermId {
    let tv0 = arena.ty_var(0);
    let l0 = ty_list(arena, tv0);
    let ve = arena.mk_fvar(0, tv0);
    let vt = arena.mk_fvar(1, l0);
    let abs = arena.mk_const(C_ABS_LIST, vec![tv0]);
    let rep = arena.mk_const(C_REP_LIST, vec![tv0]);
    let cons_r = arena.mk_const(C_CONS_REP, vec![tv0]);
    let rt = arena.mk_app(rep, vt);
    let cr = mk_app2(arena, cons_r, ve, rt);
    let body = arena.mk_app(abs, cr);
    let lt = mk_lam(arena, 1, l0, body);
    mk_lam(arena, 0, tv0, lt)
}

fn mk_fold_rel_rhs(arena: &mut HolArena) -> TermId {
    let tv0 = arena.ty_var(0);
    let tv1 = arena.ty_var(1);
    let b = arena.ty_bool();
    let l0 = ty_list(arena, tv0);
    let fty = {
        let bb = arena.ty_fun(tv1, tv1);
        arena.ty_fun(tv0, bb)
    };
    let rty = {
        let vb = arena.ty_fun(tv1, b);
        arena.ty_fun(l0, vb)
    };
    let vb = arena.mk_fvar(0, tv1);
    let vf = arena.mk_fvar(1, fty);
    let vl = arena.mk_fvar(2, l0);
    let vv = arena.mk_fvar(3, tv1);
    let vr = arena.mk_fvar(4, rty);
    let ve = arena.mk_fvar(5, tv0);
    let vt = arena.mk_fvar(6, l0);
    let vy = arena.mk_fvar(7, tv1);

    let nil0 = mk_nil(arena, tv0);
    let r_nil = mk_app2(arena, vr, nil0, vb);
    let r_ty = mk_app2(arena, vr, vt, vy);
    let c_et = mk_cons(arena, tv0, ve, vt);
    let fey = mk_app2(arena, vf, ve, vy);
    let r_cons = mk_app2(arena, vr, c_et, fey);
    let step_imp = mk_c_imp(arena, r_ty, r_cons);
    let all_y = mk_c_forall(arena, 7, tv1, step_imp);
    let all_t = mk_c_forall(arena, 6, l0, all_y);
    let all_e = mk_c_forall(arena, 5, tv0, all_t);
    let r_lv = mk_app2(arena, vr, vl, vv);
    let i2 = mk_c_imp(arena, all_e, r_lv);
    let i1 = mk_c_imp(arena, r_nil, i2);
    let all_r = mk_c_forall(arena, 4, rty, i1);
    let lv = mk_lam(arena, 3, tv1, all_r);
    let ll = mk_lam(arena, 2, l0, lv);
    let lf = mk_lam(arena, 1, fty, ll);
    mk_lam(arena, 0, tv1, lf)
}

fn mk_list_fold_rhs(arena: &mut HolArena) -> TermId {
    let tv0 = arena.ty_var(0);
    let tv1 = arena.ty_var(1);
    let l0 = ty_list(arena, tv0);
    let fty = {
        let bb = arena.ty_fun(tv1, tv1);
        arena.ty_fun(tv0, bb)
    };
    let vb = arena.mk_fvar(0, tv1);
    let vf = arena.mk_fvar(1, fty);
    let vl = arena.mk_fvar(2, l0);
    let vv = arena.mk_fvar(3, tv1);
    let fr_c = arena.mk_const(C_FOLD_REL, vec![tv0, tv1]);
    let fr = mk_app_many(arena, fr_c, &[vb, vf, vl, vv]);
    let pred = mk_lam(arena, 3, tv1, fr);
    let ch = arena.mk_const(CONST_CHOICE, vec![tv1]);
    let body = arena.mk_app(ch, pred);
    let ll = mk_lam(arena, 2, l0, body);
    let lf = mk_lam(arena, 1, fty, ll);
    mk_lam(arena, 0, tv1, lf)
}

fn mk_append_rhs(arena: &mut HolArena) -> TermId {
    let tv0 = arena.ty_var(0);
    let l0 = ty_list(arena, tv0);
    let vxs = arena.mk_fvar(0, l0);
    let vys = arena.mk_fvar(1, l0);
    let cons_c = arena.mk_const(C_CONS, vec![tv0]);
    let body = mk_list_fold(arena, tv0, l0, vys, cons_c, vxs);
    let lys = mk_lam(arena, 1, l0, body);
    mk_lam(arena, 0, l0, lys)
}

// ============================================================================
// Internal Helpers
// ============================================================================

fn eta_reduce_forall(tp: &mut TheoryProof<'_>, dom_ty: TypeId, pred: TermId, all_eta: Step) -> Step {
    let b = tp.arena().ty_bool();
    let pty = tp.arena_mut().ty_fun(dom_ty, b);
    let eta_schema = {
        let ta = tp.arena_mut().ty_var(0);
        let tb = tp.arena_mut().ty_var(1);
        let ab = tp.arena_mut().ty_fun(ta, tb);
        let f = tp.arena_mut().mk_fvar(0, ab);
        let x = tp.arena_mut().mk_bvar(0, ta);
        let fx = tp.arena_mut().mk_app(f, x);
        let lhs = tp.arena_mut().mk_abs(ta, fx);
        tp.arena_mut().mk_eq_typed(ab, lhs, f)
    };
    let eta = tp.foundational_axiom(FoundationalAxiomKind::HolEta, eta_schema);
    let eta_t = tp.inst_type(eta, vec![(0, dom_ty), (1, b)]);
    let eta_p = tp.inst_term(eta_t, vec![(0, pty, pred)]);
    let fa_c = tp.arena_mut().mk_const(C_FORALL, vec![dom_ty]);
    let eq = tp.app_eq(fa_c, eta_p);
    tp.eq_mp(eq, all_eta)
}

fn prim_forall_step(
    tp: &mut TheoryProof<'_>,
    l: &LogicHashes,
    var_id: u32,
    var_ty: TypeId,
    body_eq: Step,
) -> Step {
    let abs_eq = tp.abs(var_id, var_ty, body_eq);
    let (_, _, rhs_lam) = tp.arena().dest_eq(abs_eq.concl).expect("prim_forall abs");
    let b = tp.arena().ty_bool();
    let pty = tp.arena_mut().ty_fun(var_ty, b);
    let pt = tp.arena_mut().mk_true();
    let abs_pt = tp.arena_mut().mk_abs(var_ty, pt);
    let eq_c = tp.arena_mut().mk_eq_const(pty);
    let r_abs_pt = tp.refl(abs_pt);
    let s1 = tp.app2_eq(eq_c, abs_eq, r_abs_pt);

    let tv0 = tp.arena_mut().ty_var(0);
    let pty0 = tp.arena_mut().ty_fun(tv0, b);
    let vp0 = tp.arena_mut().mk_fvar(0, pty0);
    let abs_pt0 = tp.arena_mut().mk_abs(tv0, pt);
    let lhs0 = tp.arena_mut().mk_eq_typed(pty0, vp0, abs_pt0);
    let rhs0 = mk_c_forall_pred(tp.arena_mut(), tv0, vp0);
    let schema = tp.arena_mut().mk_eq_typed(b, lhs0, rhs0);
    let pf_r = tp.ref_thm_concl(l.prim_forall_eq, schema);
    let pf_t = tp.inst_type(pf_r, vec![(0, var_ty)]);
    let pf_inst = tp.inst_term(pf_t, vec![(0, pty, rhs_lam)]);
    tp.trans(s1, pf_inst)
}

fn prim_exists_step(
    tp: &mut TheoryProof<'_>,
    l: &LogicHashes,
    x_id: u32,
    x_ty: TypeId,
    q_id: u32,
    body_eq: Step,
) -> Step {
    let b = tp.arena().ty_bool();
    let (_, old_body, new_body) = tp.arena().dest_eq(body_eq.concl).expect("prim_exists body");
    let vq = tp.arena_mut().mk_fvar(q_id, b);

    let pie_schema = {
        let v0 = tp.arena_mut().mk_fvar(0, b);
        let v1 = tp.arena_mut().mk_fvar(1, b);
        let lhs = tp.arena_mut().mk_imp(v0, v1);
        let rhs = mk_c_imp(tp.arena_mut(), v0, v1);
        tp.arena_mut().mk_eq_typed(b, lhs, rhs)
    };
    let pie_r = tp.ref_thm_concl(l.prim_imp_eq, pie_schema);
    let pie_1 = tp.inst_term(pie_r, vec![(0, b, old_body), (1, b, vq)]);
    let c_imp = tp.arena_mut().mk_const0(C_IMP);
    let rq = tp.refl(vq);
    let imp_cong = tp.app2_eq(c_imp, body_eq, rq);
    let inner_eq = tp.trans(pie_1, imp_cong);

    let all_x_eq = prim_forall_step(tp, l, x_id, x_ty, inner_eq);
    let (_, old_all_x, _) = tp.arena().dest_eq(all_x_eq.concl).expect("prim_exists all_x");

    let pie_2 = tp.inst_term(pie_r, vec![(0, b, old_all_x), (1, b, vq)]);
    let outer_cong = tp.app2_eq(c_imp, all_x_eq, rq);
    let outer_eq = tp.trans(pie_2, outer_cong);

    let all_q_eq = prim_forall_step(tp, l, q_id, b, outer_eq);

    let pred = mk_lam(tp.arena_mut(), x_id, x_ty, new_body);
    let vx = tp.arena_mut().mk_fvar(x_id, x_ty);
    let b_pred = tp.beta(pred, vx);
    let imp_pred_eq = tp.app2_eq(c_imp, b_pred, rq);
    let lam_pred_eq = tp.abs(x_id, x_ty, imp_pred_eq);
    let fa_x = tp.arena_mut().mk_const(C_FORALL, vec![x_ty]);
    let fa_pred_eq = tp.app_eq(fa_x, lam_pred_eq);
    let imp_outer_pred = tp.app2_eq(c_imp, fa_pred_eq, rq);
    let lam_q_eq = tp.abs(q_id, b, imp_outer_pred);
    let fa_b = tp.arena_mut().mk_const(C_FORALL, vec![b]);
    let fa_q_eq = tp.app_eq(fa_b, lam_q_eq);

    let ex_unf_schema = {
        let tv0 = tp.arena_mut().ty_var(0);
        let pty = tp.arena_mut().ty_fun(tv0, b);
        let vp = tp.arena_mut().mk_fvar(0, pty);
        let qv = tp.arena_mut().mk_fvar(1, b);
        let xv = tp.arena_mut().mk_fvar(2, tv0);
        let px = tp.arena_mut().mk_app(vp, xv);
        let px_q = mk_c_imp(tp.arena_mut(), px, qv);
        let ax = mk_c_forall(tp.arena_mut(), 2, tv0, px_q);
        let oq = mk_c_imp(tp.arena_mut(), ax, qv);
        let rhs = mk_c_forall(tp.arena_mut(), 1, b, oq);
        let lhs = mk_c_exists_pred(tp.arena_mut(), tv0, vp);
        tp.arena_mut().mk_eq_typed(b, lhs, rhs)
    };
    let ex_r = tp.ref_thm_concl(l.exists_unfold, ex_unf_schema);
    let ex_t = tp.inst_type(ex_r, vec![(0, x_ty)]);
    let pty_c = tp.arena_mut().ty_fun(x_ty, b);
    let ex_u = tp.inst_term(ex_t, vec![(0, pty_c, pred)]);
    let ex_full = tp.trans(ex_u, fa_q_eq);
    let ex_full_s = tp.sym(ex_full);
    tp.trans(all_q_eq, ex_full_s)
}

fn mk_is_nat_rep_unf_schema(a: &mut HolArena) -> TermId {
    let ind = a.ty_ind();
    let b = a.ty_bool();
    let pty = a.ty_fun(ind, b);
    let vn = a.mk_fvar(0, ind);
    let vp = a.mk_fvar(1, pty);
    let vk = a.mk_fvar(2, ind);
    let z = a.mk_const0(C_IND_ZERO);
    let s = a.mk_const0(C_IND_SUC);
    let is_nat = a.mk_const0(C_IS_NAT_REP);
    let lhs = a.mk_app(is_nat, vn);
    let pz = a.mk_app(vp, z);
    let pk = a.mk_app(vp, vk);
    let sk = a.mk_app(s, vk);
    let psk = a.mk_app(vp, sk);
    let imp_k = mk_c_imp(a, pk, psk);
    let step = mk_c_forall(a, 2, ind, imp_k);
    let pn = a.mk_app(vp, vn);
    let i2 = mk_c_imp(a, step, pn);
    let i1 = mk_c_imp(a, pz, i2);
    let rhs = mk_c_forall(a, 1, pty, i1);
    a.mk_eq_typed(b, lhs, rhs)
}

fn mk_is_list_rep_unf_schema(a: &mut HolArena) -> TermId {
    let tv0 = a.ty_var(0);
    let b = a.ty_bool();
    let lrep = ty_list_rep(a, tv0);
    let pty = a.ty_fun(lrep, b);
    let vl = a.mk_fvar(0, lrep);
    let vp = a.mk_fvar(1, pty);
    let ve = a.mk_fvar(2, tv0);
    let vr = a.mk_fvar(3, lrep);
    let nr = a.mk_const(C_NIL_REP, vec![tv0]);
    let cr = a.mk_const(C_CONS_REP, vec![tv0]);
    let is_l = a.mk_const(C_IS_LIST_REP, vec![tv0]);
    let lhs = a.mk_app(is_l, vl);
    let pn = a.mk_app(vp, nr);
    let p_r = a.mk_app(vp, vr);
    let c_er = mk_app2(a, cr, ve, vr);
    let p_cer = a.mk_app(vp, c_er);
    let imp_step = mk_c_imp(a, p_r, p_cer);
    let all_r = mk_c_forall(a, 3, lrep, imp_step);
    let step = mk_c_forall(a, 2, tv0, all_r);
    let pl = a.mk_app(vp, vl);
    let i2 = mk_c_imp(a, step, pl);
    let i1 = mk_c_imp(a, pn, i2);
    let rhs = mk_c_forall(a, 1, pty, i1);
    a.mk_eq_typed(b, lhs, rhs)
}

fn mk_fold_rel_unf_schema(a: &mut HolArena) -> TermId {
    let tv0 = a.ty_var(0);
    let tv1 = a.ty_var(1);
    let b = a.ty_bool();
    let l0 = ty_list(a, tv0);
    let fty = {
        let bb = a.ty_fun(tv1, tv1);
        a.ty_fun(tv0, bb)
    };
    let rty = {
        let vb = a.ty_fun(tv1, b);
        a.ty_fun(l0, vb)
    };
    let vb = a.mk_fvar(0, tv1);
    let vf = a.mk_fvar(1, fty);
    let vl = a.mk_fvar(2, l0);
    let vv = a.mk_fvar(3, tv1);
    let vr = a.mk_fvar(4, rty);
    let ve = a.mk_fvar(5, tv0);
    let vt = a.mk_fvar(6, l0);
    let vy = a.mk_fvar(7, tv1);
    let fr_c = a.mk_const(C_FOLD_REL, vec![tv0, tv1]);
    let lhs = mk_app_many(a, fr_c, &[vb, vf, vl, vv]);
    let nil0 = mk_nil(a, tv0);
    let r_nil = mk_app2(a, vr, nil0, vb);
    let r_ty = mk_app2(a, vr, vt, vy);
    let c_et = mk_cons(a, tv0, ve, vt);
    let fey = mk_app2(a, vf, ve, vy);
    let r_cons = mk_app2(a, vr, c_et, fey);
    let step_imp = mk_c_imp(a, r_ty, r_cons);
    let all_y = mk_c_forall(a, 7, tv1, step_imp);
    let all_t = mk_c_forall(a, 6, l0, all_y);
    let step = mk_c_forall(a, 5, tv0, all_t);
    let r_lv = mk_app2(a, vr, vl, vv);
    let i2 = mk_c_imp(a, step, r_lv);
    let i1 = mk_c_imp(a, r_nil, i2);
    let rhs = mk_c_forall(a, 4, rty, i1);
    a.mk_eq_typed(b, lhs, rhs)
}

// ============================================================================
// Admitting `Nat` and `List` (`admit_nat_list`)
// ============================================================================

pub fn admit_nat_list(core: &mut Core) -> Result<NatListHashes, CoreError> {
    let l = admit_logic(core)?;
    let z = [0u8; 32];
    let zb = TypeBijectionHashes {
        abs_rep_fn: z,
        rep_abs_fn: z,
        abs_rep: z,
        rep_abs: z,
        rep_prop: z,
        rep_inj: z,
    };
    let mut nl = NatListHashes {
        logic: l,
        infinity_thm: z,
        ind_suc_def: z,
        ind_suc_inj: z,
        ind_suc_not_surj: z,
        ind_zero_def: z,
        ind_suc_neq_zero: z,
        is_nat_rep_def: z,
        is_nat_rep_unfold: z,
        is_nat_rep_zero: z,
        is_nat_rep_suc: z,
        nat_bij: zb,
        nat_zero_def: z,
        nat_suc_def: z,
        nat_suc_unfold: z,
        nat_pred_def: z,
        nat_pred_unfold: z,
        rep_nat_zero: z,
        rep_nat_suc: z,
        nat_suc_neq_zero: z,
        nat_suc_inj: z,
        nat_pred_suc: z,
        nat_induction: z,
        nil_rep_def: z,
        nil_rep_unfold: z,
        cons_rep_def: z,
        cons_rep_unfold: z,
        cons_rep_neq_nil_rep: z,
        cons_rep_inj: z,
        is_list_rep_def: z,
        is_list_rep_unfold: z,
        is_list_rep_nil: z,
        is_list_rep_cons: z,
        list_bij: zb,
        nil_def: z,
        cons_def: z,
        cons_unfold: z,
        rep_nil: z,
        rep_cons: z,
        list_cons_neq_nil: z,
        list_cons_inj: z,
        list_induction: z,
        fold_rel_def: z,
        fold_rel_unfold: z,
        fold_rel_nil: z,
        fold_rel_cons: z,
        fold_rel_ex: z,
        fold_rel_nil_inv: z,
        fold_rel_cons_inv: z,
        fold_rel_uniq: z,
        list_fold_def: z,
        list_fold_unfold: z,
        list_fold_nil: z,
        list_fold_cons: z,
        append_def: z,
        append_unfold: z,
        append_nil: z,
        append_cons: z,
    };

    // ---- Part 1: Natural Numbers from `HOL_INFINITY` ----
    nl.infinity_thm = {
        let mut a = TheoryArena::new();
        register_logic_sigs(&mut a);
        let ind = a.ty_ind();
        let ind_fn = a.ty_fun(ind, ind);
        let b = a.ty_bool();
        let vf = a.mk_fvar(0, ind_fn);
        let vx = a.mk_fvar(1, ind);
        let vy = a.mk_fvar(2, ind);
        let fx = a.mk_app(vf, vx);
        let fy = a.mk_app(vf, vy);
        let fx_fy = a.mk_eq_typed(ind, fx, fy);
        let x_y = a.mk_eq_typed(ind, vx, vy);
        let fx_y = a.mk_eq_typed(ind, fx, vy);

        let prim_inf = {
            let inj = a.mk_imp(fx_fy, x_y);
            let inj = a.mk_forall(2, ind, inj);
            let inj = a.mk_forall(1, ind, inj);
            let ex_x = a.mk_exists(1, ind, fx_y, 10);
            let surj = a.mk_forall(2, ind, ex_x);
            let not_surj = a.mk_not(surj);
            let both = a.mk_and(inj, not_surj);
            a.mk_exists(0, ind_fn, both, 11)
        };

        let pie_schema = {
            let v0 = a.mk_fvar(0, b);
            let v1 = a.mk_fvar(1, b);
            let lhs = a.mk_imp(v0, v1);
            let rhs = mk_c_imp(&mut a, v0, v1);
            a.mk_eq_typed(b, lhs, rhs)
        };
        let pae_schema = {
            let v0 = a.mk_fvar(0, b);
            let v1 = a.mk_fvar(1, b);
            let lhs = a.mk_and(v0, v1);
            let rhs = mk_c_and(&mut a, v0, v1);
            a.mk_eq_typed(b, lhs, rhs)
        };
        let pne_schema = {
            let v0 = a.mk_fvar(0, b);
            let lhs = a.mk_not(v0);
            let rhs = mk_c_not(&mut a, v0);
            a.mk_eq_typed(b, lhs, rhs)
        };

        let mut tp = TheoryProof::new(&mut a);
        let ax = tp.foundational_axiom(FoundationalAxiomKind::HolInfinity, prim_inf);
        let pie_r = tp.ref_thm_concl(l.prim_imp_eq, pie_schema);
        let pae_r = tp.ref_thm_concl(l.prim_and_eq, pae_schema);
        let pne_r = tp.ref_thm_concl(l.prim_not_eq, pne_schema);

        let inj_body_eq = tp.inst_term(pie_r, vec![(0, b, fx_fy), (1, b, x_y)]);
        let inj_y_eq = prim_forall_step(&mut tp, &l, 2, ind, inj_body_eq);
        let inj_eq = prim_forall_step(&mut tp, &l, 1, ind, inj_y_eq);
        let (_, old_inj, _) = tp.arena().dest_eq(inj_eq.concl).expect("inj_eq");

        let r_fxy = tp.refl(fx_y);
        let ex_x_eq = prim_exists_step(&mut tp, &l, 1, ind, 10, r_fxy);
        let surj_eq = prim_forall_step(&mut tp, &l, 2, ind, ex_x_eq);
        let (_, old_surj, _) = tp.arena().dest_eq(surj_eq.concl).expect("surj_eq");
        let pne_surj = tp.inst_term(pne_r, vec![(0, b, old_surj)]);
        let c_not = tp.arena_mut().mk_const0(C_NOT);
        let not_cong = tp.app_eq(c_not, surj_eq);
        let not_surj_eq = tp.trans(pne_surj, not_cong);
        let (_, old_not_surj, _) = tp.arena().dest_eq(not_surj_eq.concl).expect("not_surj_eq");

        let pae_both = tp.inst_term(pae_r, vec![(0, b, old_inj), (1, b, old_not_surj)]);
        let c_and = tp.arena_mut().mk_const0(C_AND);
        let and_cong = tp.app2_eq(c_and, inj_eq, not_surj_eq);
        let both_eq = tp.trans(pae_both, and_cong);

        let full_eq = prim_exists_step(&mut tp, &l, 0, ind_fn, 11, both_eq);
        let _ = tp.eq_mp(full_eq, ax);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    nl.ind_suc_def = admit_or_reuse_def_const(core, C_IND_SUC, 0, register_nat_list_sigs, mk_ind_suc_rhs)?;

    let (ind_suc_inj, ind_suc_not_surj) = {
        let prove_part = |core: &mut Core, pick_left: bool| -> Result<Hash, CoreError> {
            let mut a = TheoryArena::new();
            register_nat_list_sigs(&mut a);
            let ind = a.ty_ind();
            let ind_fn = a.ty_fun(ind, ind);
            let vf = a.mk_fvar(0, ind_fn);
            let body = mk_ind_suc_pred_body(&mut a, vf);
            let pred = mk_lam(&mut a, 0, ind_fn, body);
            let inf_concl = mk_c_exists_pred(&mut a, ind_fn, pred);
            let suc_c = a.mk_const0(C_IND_SUC);
            let suc_rhs = mk_ind_suc_rhs(&mut a);
            let suc_def_concl = a.mk_eq_typed(ind_fn, suc_c, suc_rhs);

            let mut tp = TheoryProof::new(&mut a);
            let th_inf = tp.ref_thm_concl(nl.infinity_thm, inf_concl);
            let suc_def = tp.ref_thm_concl(nl.ind_suc_def, suc_def_concl);
            let suc_def_s = tp.sym(suc_def);

            let a_body = tp.assume(body);
            let b_f = tp.beta(pred, vf);
            let pf = tp.eq_mp_rev(b_f, a_body);
            let ch_imp = tp.choice_inst(&l, ind_fn, pred, vf);
            let p_ch = tp.mp(&l, ch_imp, pf);
            let p_eq = tp.app_eq(pred, suc_def_s);
            let p_suc = tp.eq_mp(p_eq, p_ch);
            let b_suc = tp.beta(pred, suc_c);
            let suc_both = tp.eq_mp(b_suc, p_suc);
            let part = if pick_left {
                tp.conj_l(&l, suc_both)
            } else {
                tp.conj_r(&l, suc_both)
            };
            let _ = tp.exists_elim(&l, th_inf, 0, ind_fn, part);
            Ok(core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash)
        };
        (prove_part(core, true)?, prove_part(core, false)?)
    };
    nl.ind_suc_inj = ind_suc_inj;
    nl.ind_suc_not_surj = ind_suc_not_surj;

    nl.ind_zero_def = admit_or_reuse_def_const(core, C_IND_ZERO, 0, register_nat_list_sigs, mk_ind_zero_rhs)?;

    nl.ind_suc_neq_zero = {
        let mut a = TheoryArena::new();
        register_nat_list_sigs(&mut a);
        let ind = a.ty_ind();
        let b = a.ty_bool();
        let pty = a.ty_fun(ind, b);
        let suc = a.mk_const0(C_IND_SUC);
        let zero = a.mk_const0(C_IND_ZERO);
        let zero_rhs = mk_ind_zero_rhs(&mut a);
        let zero_def_concl = a.mk_eq_typed(ind, zero, zero_rhs);

        let vx = a.mk_fvar(1, ind);
        let vy = a.mk_fvar(2, ind);
        let sx = a.mk_app(suc, vx);
        let sx_y = a.mk_eq_typed(ind, sx, vy);
        let ex_x = mk_c_exists(&mut a, 1, ind, sx_y);
        let surj_pred = mk_lam(&mut a, 2, ind, ex_x);
        let surj = mk_c_forall_pred(&mut a, ind, surj_pred);
        let not_surj_concl = mk_c_not(&mut a, surj);

        let nf_schema = {
            let tv0 = a.ty_var(0);
            let pt0 = a.ty_fun(tv0, b);
            let vp = a.mk_fvar(0, pt0);
            let x0 = a.mk_fvar(1, tv0);
            let px0 = a.mk_app(vp, x0);
            let npx0 = mk_c_not(&mut a, px0);
            let all_vp = mk_c_forall_pred(&mut a, tv0, vp);
            let lhs = mk_c_not(&mut a, all_vp);
            let rhs = mk_c_exists(&mut a, 1, tv0, npx0);
            mk_c_imp(&mut a, lhs, rhs)
        };

        let mut tp = TheoryProof::new(&mut a);
        let th_ns = tp.ref_thm_concl(nl.ind_suc_not_surj, not_surj_concl);
        let nf_r = tp.ref_thm_concl(l.not_forall, nf_schema);
        let nf_t = tp.inst_type(nf_r, vec![(0, ind)]);
        let nf_i = tp.inst_term(nf_t, vec![(0, pty, surj_pred)]);
        let ex_not_ex = tp.mp(&l, nf_i, th_ns);

        let b_sy = tp.beta(surj_pred, vy);
        let c_not = tp.arena_mut().mk_const0(C_NOT);
        let not_b_sy = tp.app_eq(c_not, b_sy);
        let (_, not_app_y, _) = tp.arena().dest_eq(not_b_sy.concl).expect("not_b_sy");
        let a_not_app = tp.assume(not_app_y);
        let th_not_ex = tp.eq_mp(not_b_sy, a_not_app);

        let a_sxy = tp.assume(sx_y);
        let pred_x = mk_lam(tp.arena_mut(), 1, ind, sx_y);
        let th_ex = tp.exists_intro(&l, ind, pred_x, vx, a_sxy);
        let th_f = tp.not_elim(&l, th_not_ex, th_ex);
        let th_neq_y = tp.not_intro(&l, sx_y, th_f);
        let all_x_neq_y = tp.forall_intro(&l, 1, ind, th_neq_y);

        let (_, z_pred) = dest_app(tp.arena(), zero_rhs).expect("zero_rhs");
        let b_z = tp.beta(z_pred, vy);
        let pz_y = tp.eq_mp_rev(b_z, all_x_neq_y);
        let ch_imp = tp.choice_inst(&l, ind, z_pred, vy);
        let p_ch = tp.mp(&l, ch_imp, pz_y);
        let zd = tp.ref_thm_concl(nl.ind_zero_def, zero_def_concl);
        let zd_s = tp.sym(zd);
        let p_eq = tp.app_eq(z_pred, zd_s);
        let p_zero = tp.eq_mp(p_eq, p_ch);
        let b_zero = tp.beta(z_pred, zero);
        let all_x_neq_z = tp.eq_mp(b_zero, p_zero);
        let _ = tp.exists_elim(&l, ex_not_ex, 2, ind, all_x_neq_z);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    nl.is_nat_rep_def = admit_or_reuse_def_const(core, C_IS_NAT_REP, 0, register_nat_list_sigs, mk_is_nat_rep_rhs)?;
    nl.is_nat_rep_unfold = admit_unfold_eq(
        core,
        C_IS_NAT_REP,
        0,
        nl.is_nat_rep_def,
        |a| vec![a.ty_ind()],
        register_nat_list_sigs,
        mk_is_nat_rep_rhs,
    )?;

    nl.is_nat_rep_zero = {
        let mut a = TheoryArena::new();
        register_nat_list_sigs(&mut a);
        let ind = a.ty_ind();
        let b = a.ty_bool();
        let pty = a.ty_fun(ind, b);
        let vp = a.mk_fvar(1, pty);
        let vk = a.mk_fvar(2, ind);
        let z = a.mk_const0(C_IND_ZERO);
        let s = a.mk_const0(C_IND_SUC);
        let pz = a.mk_app(vp, z);
        let pk = a.mk_app(vp, vk);
        let sk = a.mk_app(s, vk);
        let psk = a.mk_app(vp, sk);
        let imp_k = mk_c_imp(&mut a, pk, psk);
        let step = mk_c_forall(&mut a, 2, ind, imp_k);
        let unf_schema = mk_is_nat_rep_unf_schema(&mut a);

        let mut tp = TheoryProof::new(&mut a);
        let a_pz = tp.assume(pz);
        let d1 = tp.disch(&l, step, a_pz);
        let d2 = tp.disch(&l, pz, d1);
        let all_p = tp.forall_intro(&l, 1, pty, d2);
        let unf_r = tp.ref_thm_concl(nl.is_nat_rep_unfold, unf_schema);
        let unf = tp.inst_term(unf_r, vec![(0, ind, z)]);
        let _ = tp.eq_mp_rev(unf, all_p);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    nl.is_nat_rep_suc = {
        let mut a = TheoryArena::new();
        register_nat_list_sigs(&mut a);
        let ind = a.ty_ind();
        let b = a.ty_bool();
        let pty = a.ty_fun(ind, b);
        let vk = a.mk_fvar(0, ind);
        let vp = a.mk_fvar(1, pty);
        let v2 = a.mk_fvar(2, ind);
        let z = a.mk_const0(C_IND_ZERO);
        let s = a.mk_const0(C_IND_SUC);
        let is_nat = a.mk_const0(C_IS_NAT_REP);
        let hyp = a.mk_app(is_nat, vk);
        let sk = a.mk_app(s, vk);
        let pz = a.mk_app(vp, z);
        let pv2 = a.mk_app(vp, v2);
        let sv2 = a.mk_app(s, v2);
        let psv2 = a.mk_app(vp, sv2);
        let imp2 = mk_c_imp(&mut a, pv2, psv2);
        let step = mk_c_forall(&mut a, 2, ind, imp2);
        let unf_schema = mk_is_nat_rep_unf_schema(&mut a);

        let mut tp = TheoryProof::new(&mut a);
        let unf_r = tp.ref_thm_concl(nl.is_nat_rep_unfold, unf_schema);
        let unf_k = tp.inst_term(unf_r, vec![(0, ind, vk)]);
        let unf_sk = tp.inst_term(unf_r, vec![(0, ind, sk)]);

        let a_hk = tp.assume(hyp);
        let all_pk = tp.eq_mp(unf_k, a_hk);
        let inst_p = tp.forall_elim(&l, all_pk, vp);
        let a_pz = tp.assume(pz);
        let a_step = tp.assume(step);
        let t1 = tp.mp(&l, inst_p, a_pz);
        let th_pk = tp.mp(&l, t1, a_step);
        let step_k = tp.forall_elim(&l, a_step, vk);
        let th_psk = tp.mp(&l, step_k, th_pk);
        let d1 = tp.disch(&l, step, th_psk);
        let d2 = tp.disch(&l, pz, d1);
        let all_p = tp.forall_intro(&l, 1, pty, d2);
        let is_sk = tp.eq_mp_rev(unf_sk, all_p);
        let _ = tp.disch(&l, hyp, is_sk);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    let nat_pred_and_rep = |a: &mut HolArena| (a.mk_const0(C_IS_NAT_REP), a.ty_ind());
    nl.nat_bij = admit_type_with_bijection(
        core,
        &l,
        TY_NAT,
        0,
        C_ABS_NAT,
        C_REP_NAT,
        register_nat_list_sigs,
        nat_pred_and_rep,
        |tp| {
            let z = tp.arena_mut().mk_const0(C_IND_ZERO);
            let is_nat = tp.arena_mut().mk_const0(C_IS_NAT_REP);
            let concl = tp.arena_mut().mk_app(is_nat, z);
            tp.ref_thm_concl(nl.is_nat_rep_zero, concl)
        },
    )?;

    nl.nat_zero_def = admit_or_reuse_def_const(core, C_NAT_ZERO, 0, register_nat_list_sigs, mk_nat_zero_rhs)?;
    nl.nat_suc_def = admit_or_reuse_def_const(core, C_NAT_SUC, 0, register_nat_list_sigs, mk_nat_suc_rhs)?;
    nl.nat_suc_unfold = admit_unfold_eq(
        core,
        C_NAT_SUC,
        0,
        nl.nat_suc_def,
        |a| vec![ty_nat(a)],
        register_nat_list_sigs,
        mk_nat_suc_rhs,
    )?;
    nl.nat_pred_def = admit_or_reuse_def_const(core, C_NAT_PRED, 0, register_nat_list_sigs, mk_nat_pred_rhs)?;
    nl.nat_pred_unfold = admit_unfold_eq(
        core,
        C_NAT_PRED,
        0,
        nl.nat_pred_def,
        |a| vec![ty_nat(a)],
        register_nat_list_sigs,
        mk_nat_pred_rhs,
    )?;

    nl.rep_nat_zero = {
        let mut a = TheoryArena::new();
        register_nat_list_sigs(&mut a);
        let ind = a.ty_ind();
        let nat = ty_nat(&mut a);
        let b = a.ty_bool();
        let abs = a.mk_const0(C_ABS_NAT);
        let rep = a.mk_const0(C_REP_NAT);
        let is_nat = a.mk_const0(C_IS_NAT_REP);
        let iz = a.mk_const0(C_IND_ZERO);
        let nz = mk_nat_zero(&mut a);
        let abs_iz = a.mk_app(abs, iz);
        let nz_def_concl = a.mk_eq_typed(nat, nz, abs_iz);
        let ra_schema = {
            let vr = a.mk_fvar(0, ind);
            let pr = a.mk_app(is_nat, vr);
            let ar = a.mk_app(abs, vr);
            let rar = a.mk_app(rep, ar);
            let eq = a.mk_eq_typed(ind, rar, vr);
            a.mk_eq_typed(b, pr, eq)
        };
        let is_z_concl = a.mk_app(is_nat, iz);

        let mut tp = TheoryProof::new(&mut a);
        let zd = tp.ref_thm_concl(nl.nat_zero_def, nz_def_concl);
        let rep_zd = tp.app_eq(rep, zd);
        let ra_s = tp.ref_thm_concl(nl.nat_bij.rep_abs, ra_schema);
        let ra_z = tp.inst_term(ra_s, vec![(0, ind, iz)]);
        let is_z = tp.ref_thm_concl(nl.is_nat_rep_zero, is_z_concl);
        let ra_eq = tp.eq_mp(ra_z, is_z);
        let _ = tp.trans(rep_zd, ra_eq);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    nl.rep_nat_suc = {
        let mut a = TheoryArena::new();
        register_nat_list_sigs(&mut a);
        let ind = a.ty_ind();
        let nat = ty_nat(&mut a);
        let b = a.ty_bool();
        let vn = a.mk_fvar(0, nat);
        let abs = a.mk_const0(C_ABS_NAT);
        let rep = a.mk_const0(C_REP_NAT);
        let isuc = a.mk_const0(C_IND_SUC);
        let is_nat = a.mk_const0(C_IS_NAT_REP);
        let rn = a.mk_app(rep, vn);
        let irn = a.mk_app(isuc, rn);
        let sn = mk_nat_suc(&mut a, vn);
        let abs_irn = a.mk_app(abs, irn);
        let ns_unf_concl = a.mk_eq_typed(nat, sn, abs_irn);
        let rp_concl = a.mk_app(is_nat, rn);
        let is_suc_schema = {
            let vk = a.mk_fvar(0, ind);
            let isk = a.mk_app(is_nat, vk);
            let sk = a.mk_app(isuc, vk);
            let issk = a.mk_app(is_nat, sk);
            mk_c_imp(&mut a, isk, issk)
        };
        let ra_schema = {
            let vr = a.mk_fvar(0, ind);
            let pr = a.mk_app(is_nat, vr);
            let ar = a.mk_app(abs, vr);
            let rar = a.mk_app(rep, ar);
            let eq = a.mk_eq_typed(ind, rar, vr);
            a.mk_eq_typed(b, pr, eq)
        };

        let mut tp = TheoryProof::new(&mut a);
        let nsu = tp.ref_thm_concl(nl.nat_suc_unfold, ns_unf_concl);
        let rep_nsu = tp.app_eq(rep, nsu);
        let rp = tp.ref_thm_concl(nl.nat_bij.rep_prop, rp_concl);
        let is_s_r = tp.ref_thm_concl(nl.is_nat_rep_suc, is_suc_schema);
        let is_s_rn = tp.inst_term(is_s_r, vec![(0, ind, rn)]);
        let is_irn = tp.mp(&l, is_s_rn, rp);
        let ra_s = tp.ref_thm_concl(nl.nat_bij.rep_abs, ra_schema);
        let ra_irn = tp.inst_term(ra_s, vec![(0, ind, irn)]);
        let ra_eq = tp.eq_mp(ra_irn, is_irn);
        let _ = tp.trans(rep_nsu, ra_eq);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    nl.nat_suc_neq_zero = {
        let mut a = TheoryArena::new();
        register_nat_list_sigs(&mut a);
        let ind = a.ty_ind();
        let nat = ty_nat(&mut a);
        let vn = a.mk_fvar(0, nat);
        let rep = a.mk_const0(C_REP_NAT);
        let isuc = a.mk_const0(C_IND_SUC);
        let iz = a.mk_const0(C_IND_ZERO);
        let nz = mk_nat_zero(&mut a);
        let sn = mk_nat_suc(&mut a, vn);
        let hyp = a.mk_eq_typed(nat, sn, nz);
        let rn = a.mk_app(rep, vn);
        let rep_sn = a.mk_app(rep, sn);
        let isuc_rn = a.mk_app(isuc, rn);
        let rns_concl = a.mk_eq_typed(ind, rep_sn, isuc_rn);
        let rep_nz = a.mk_app(rep, nz);
        let rnz_concl = a.mk_eq_typed(ind, rep_nz, iz);
        let neq_all_concl = {
            let vx = a.mk_fvar(1, ind);
            let sx = a.mk_app(isuc, vx);
            let eq = a.mk_eq_typed(ind, sx, iz);
            let neq = mk_c_not(&mut a, eq);
            mk_c_forall(&mut a, 1, ind, neq)
        };

        let mut tp = TheoryProof::new(&mut a);
        let a_h = tp.assume(hyp);
        let rep_eq = tp.app_eq(rep, a_h);
        let rns = tp.ref_thm_concl(nl.rep_nat_suc, rns_concl);
        let rnz = tp.ref_thm_concl(nl.rep_nat_zero, rnz_concl);
        let rns_s = tp.sym(rns);
        let t1 = tp.trans(rns_s, rep_eq);
        let ind_eq = tp.trans(t1, rnz);
        let neq_all = tp.ref_thm_concl(nl.ind_suc_neq_zero, neq_all_concl);
        let neq_rn = tp.forall_elim(&l, neq_all, rn);
        let f = tp.not_elim(&l, neq_rn, ind_eq);
        let _ = tp.not_intro(&l, hyp, f);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    nl.nat_suc_inj = {
        let mut a = TheoryArena::new();
        register_nat_list_sigs(&mut a);
        let ind = a.ty_ind();
        let nat = ty_nat(&mut a);
        let vm = a.mk_fvar(0, nat);
        let vn = a.mk_fvar(1, nat);
        let rep = a.mk_const0(C_REP_NAT);
        let isuc = a.mk_const0(C_IND_SUC);
        let sm = mk_nat_suc(&mut a, vm);
        let sn = mk_nat_suc(&mut a, vn);
        let hyp = a.mk_eq_typed(nat, sm, sn);
        let rm = a.mk_app(rep, vm);
        let rn = a.mk_app(rep, vn);
        let rep_sm = a.mk_app(rep, sm);
        let isuc_rm = a.mk_app(isuc, rm);
        let rns_schema = a.mk_eq_typed(ind, rep_sm, isuc_rm);
        let inj_all_concl = {
            let vx = a.mk_fvar(1, ind);
            let vy = a.mk_fvar(2, ind);
            let sx = a.mk_app(isuc, vx);
            let sy = a.mk_app(isuc, vy);
            let fx_fy = a.mk_eq_typed(ind, sx, sy);
            let xy = a.mk_eq_typed(ind, vx, vy);
            let imp = mk_c_imp(&mut a, fx_fy, xy);
            let ay = mk_c_forall(&mut a, 2, ind, imp);
            mk_c_forall(&mut a, 1, ind, ay)
        };
        let eq_r = a.mk_eq_typed(ind, rm, rn);
        let eq_mn = a.mk_eq_typed(nat, vm, vn);
        let rep_inj_concl = mk_c_imp(&mut a, eq_r, eq_mn);

        let mut tp = TheoryProof::new(&mut a);
        let a_h = tp.assume(hyp);
        let rep_eq = tp.app_eq(rep, a_h);
        let rns_m = tp.ref_thm_concl(nl.rep_nat_suc, rns_schema);
        let rns_n = tp.inst_term(rns_m, vec![(0, nat, vn)]);
        let rns_ms = tp.sym(rns_m);
        let t1 = tp.trans(rns_ms, rep_eq);
        let isuc_eq = tp.trans(t1, rns_n);
        let inj_all = tp.ref_thm_concl(nl.ind_suc_inj, inj_all_concl);
        let inj_1 = tp.forall_elim(&l, inj_all, rm);
        let inj_2 = tp.forall_elim(&l, inj_1, rn);
        let rm_eq_rn = tp.mp(&l, inj_2, isuc_eq);
        let ri = tp.ref_thm_concl(nl.nat_bij.rep_inj, rep_inj_concl);
        let m_eq_n = tp.mp(&l, ri, rm_eq_rn);
        let _ = tp.disch(&l, hyp, m_eq_n);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    nl.nat_pred_suc = {
        let mut a = TheoryArena::new();
        register_nat_list_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let vn = a.mk_fvar(0, nat);
        let sn = mk_nat_suc(&mut a, vn);
        let pred_unf_schema = {
            let x = a.mk_fvar(0, nat);
            let vk = a.mk_fvar(1, nat);
            let sk = mk_nat_suc(&mut a, vk);
            let eq = a.mk_eq_typed(nat, sk, x);
            let pred = mk_lam(&mut a, 1, nat, eq);
            let ch = a.mk_const(CONST_CHOICE, vec![nat]);
            let px = mk_nat_pred(&mut a, x);
            let rhs = a.mk_app(ch, pred);
            a.mk_eq_typed(nat, px, rhs)
        };
        let inj_schema = {
            let vm = a.mk_fvar(0, nat);
            let vn1 = a.mk_fvar(1, nat);
            let sm = mk_nat_suc(&mut a, vm);
            let sn1 = mk_nat_suc(&mut a, vn1);
            let lhs = a.mk_eq_typed(nat, sm, sn1);
            let rhs = a.mk_eq_typed(nat, vm, vn1);
            mk_c_imp(&mut a, lhs, rhs)
        };

        let mut tp = TheoryProof::new(&mut a);
        let pu_r = tp.ref_thm_concl(nl.nat_pred_unfold, pred_unf_schema);
        let pu = tp.inst_term(pu_r, vec![(0, nat, sn)]);
        let (_, _, ch_pred) = tp.arena().dest_eq(pu.concl).expect("nat_pred_suc pu");
        let (_, pred) = dest_app(tp.arena(), ch_pred).expect("nat_pred_suc pred");

        let r_sn = tp.refl(sn);
        let b_n = tp.beta(pred, vn);
        let pn = tp.eq_mp_rev(b_n, r_sn);
        let ch_imp = tp.choice_inst(&l, nat, pred, vn);
        let p_ch = tp.mp(&l, ch_imp, pn);
        let b_ch = tp.beta(pred, ch_pred);
        let suc_ch_eq_sn = tp.eq_mp(b_ch, p_ch);
        let inj_r = tp.ref_thm_concl(nl.nat_suc_inj, inj_schema);
        let inj_i = tp.inst_term(inj_r, vec![(0, nat, ch_pred), (1, nat, vn)]);
        let ch_eq_n = tp.mp(&l, inj_i, suc_ch_eq_sn);
        let _ = tp.trans(pu, ch_eq_n);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    nl.nat_induction = {
        let mut a = TheoryArena::new();
        register_nat_list_sigs(&mut a);
        let ind = a.ty_ind();
        let nat = ty_nat(&mut a);
        let b = a.ty_bool();
        let pty = a.ty_fun(nat, b);
        let vp = a.mk_fvar(0, pty);
        let vn = a.mk_fvar(1, nat);
        let vk = a.mk_fvar(2, ind);
        let nz = mk_nat_zero(&mut a);
        let iz = a.mk_const0(C_IND_ZERO);
        let isuc = a.mk_const0(C_IND_SUC);
        let abs = a.mk_const0(C_ABS_NAT);
        let rep = a.mk_const0(C_REP_NAT);
        let is_nat = a.mk_const0(C_IS_NAT_REP);

        let p_z = a.mk_app(vp, nz);
        let p_n = a.mk_app(vp, vn);
        let sn = mk_nat_suc(&mut a, vn);
        let p_sn = a.mk_app(vp, sn);
        let imp_st = mk_c_imp(&mut a, p_n, p_sn);
        let all_step = mk_c_forall(&mut a, 1, nat, imp_st);
        let hyp = mk_c_and(&mut a, p_z, all_step);

        let isk = a.mk_app(is_nat, vk);
        let abs_k = a.mk_app(abs, vk);
        let p_ak = a.mk_app(vp, abs_k);
        let q_body = mk_c_and(&mut a, isk, p_ak);
        let q_pred = mk_lam(&mut a, 2, ind, q_body);

        let abs_iz = a.mk_app(abs, iz);
        let nz_def_concl = a.mk_eq_typed(nat, nz, abs_iz);
        let is_z_concl = a.mk_app(is_nat, iz);
        let is_suc_schema = {
            let k0 = a.mk_fvar(0, ind);
            let h1 = a.mk_app(is_nat, k0);
            let sk0 = a.mk_app(isuc, k0);
            let h2 = a.mk_app(is_nat, sk0);
            mk_c_imp(&mut a, h1, h2)
        };
        let ra_schema = {
            let r0 = a.mk_fvar(0, ind);
            let pr = a.mk_app(is_nat, r0);
            let ar = a.mk_app(abs, r0);
            let rar = a.mk_app(rep, ar);
            let eq = a.mk_eq_typed(ind, rar, r0);
            a.mk_eq_typed(b, pr, eq)
        };
        let ns_unf_schema = {
            let n0 = a.mk_fvar(0, nat);
            let sn0 = mk_nat_suc(&mut a, n0);
            let rn0 = a.mk_app(rep, n0);
            let irn0 = a.mk_app(isuc, rn0);
            let rhs = a.mk_app(abs, irn0);
            a.mk_eq_typed(nat, sn0, rhs)
        };
        let unf_nat_schema = mk_is_nat_rep_unf_schema(&mut a);
        let rn = a.mk_app(rep, vn);
        let rp_schema = {
            let n0 = a.mk_fvar(0, nat);
            let rn0 = a.mk_app(rep, n0);
            a.mk_app(is_nat, rn0)
        };
        let ar_schema = {
            let n0 = a.mk_fvar(0, nat);
            let rn0 = a.mk_app(rep, n0);
            let arn0 = a.mk_app(abs, rn0);
            a.mk_eq_typed(nat, arn0, n0)
        };

        let mut tp = TheoryProof::new(&mut a);
        let a_h = tp.assume(hyp);
        let th_pz = tp.conj_l(&l, a_h);
        let th_step = tp.conj_r(&l, a_h);

        let is_z = tp.ref_thm_concl(nl.is_nat_rep_zero, is_z_concl);
        let nzd = tp.ref_thm_concl(nl.nat_zero_def, nz_def_concl);
        let p_nzd = tp.app_eq(vp, nzd);
        let p_abs_z = tp.eq_mp(p_nzd, th_pz);
        let qz_red = tp.conj(&l, is_z, p_abs_z);
        let b_qz = tp.beta(q_pred, iz);
        let qz = tp.eq_mp_rev(b_qz, qz_red);

        let qk_app = tp.arena_mut().mk_app(q_pred, vk);
        let a_qk = tp.assume(qk_app);
        let b_qk = tp.beta(q_pred, vk);
        let qk_red = tp.eq_mp(b_qk, a_qk);
        let is_k = tp.conj_l(&l, qk_red);
        let p_abs_k = tp.conj_r(&l, qk_red);

        let is_s_r = tp.ref_thm_concl(nl.is_nat_rep_suc, is_suc_schema);
        let is_s_k = tp.inst_term(is_s_r, vec![(0, ind, vk)]);
        let is_sk = tp.mp(&l, is_s_k, is_k);

        let step_ak = tp.forall_elim(&l, th_step, abs_k);
        let p_suc_ak = tp.mp(&l, step_ak, p_abs_k);
        let nsu_r = tp.ref_thm_concl(nl.nat_suc_unfold, ns_unf_schema);
        let nsu_ak = tp.inst_term(nsu_r, vec![(0, nat, abs_k)]);
        let ra_r = tp.ref_thm_concl(nl.nat_bij.rep_abs, ra_schema);
        let ra_k = tp.inst_term(ra_r, vec![(0, ind, vk)]);
        let rep_abs_k = tp.eq_mp(ra_k, is_k);
        let isuc_eq = tp.app_eq(isuc, rep_abs_k);
        let abs_isuc_eq = tp.app_eq(abs, isuc_eq);
        let suc_ak_eq = tp.trans(nsu_ak, abs_isuc_eq);
        let p_eq = tp.app_eq(vp, suc_ak_eq);
        let p_abs_sk = tp.eq_mp(p_eq, p_suc_ak);

        let qsk_red = tp.conj(&l, is_sk, p_abs_sk);
        let sk = tp.arena_mut().mk_app(isuc, vk);
        let b_qsk = tp.beta(q_pred, sk);
        let qsk = tp.eq_mp_rev(b_qsk, qsk_red);
        let q_imp = tp.disch(&l, qk_app, qsk);
        let q_step = tp.forall_intro(&l, 2, ind, q_imp);

        let rp_r = tp.ref_thm_concl(nl.nat_bij.rep_prop, rp_schema);
        let rp_n = tp.inst_term(rp_r, vec![(0, nat, vn)]);
        let unf_r = tp.ref_thm_concl(nl.is_nat_rep_unfold, unf_nat_schema);
        let unf_rn = tp.inst_term(unf_r, vec![(0, ind, rn)]);
        let all_q_rn = tp.eq_mp(unf_rn, rp_n);
        let inst_q = tp.forall_elim(&l, all_q_rn, q_pred);
        let t1 = tp.mp(&l, inst_q, qz);
        let q_rn = tp.mp(&l, t1, q_step);
        let b_qrn = tp.beta(q_pred, rn);
        let q_rn_red = tp.eq_mp(b_qrn, q_rn);
        let p_abs_rn = tp.conj_r(&l, q_rn_red);

        let ar_r = tp.ref_thm_concl(nl.nat_bij.abs_rep, ar_schema);
        let ar_n = tp.inst_term(ar_r, vec![(0, nat, vn)]);
        let p_ar = tp.app_eq(vp, ar_n);
        let th_pn = tp.eq_mp(p_ar, p_abs_rn);
        let all_p_eta = tp.forall_intro(&l, 1, nat, th_pn);
        let all_p = eta_reduce_forall(&mut tp, nat, vp, all_p_eta);
        let _ = tp.disch(&l, hyp, all_p);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // ---- Part 2: Polymorphic `List<α>` ----
    nl.nil_rep_def = admit_or_reuse_def_const(core, C_NIL_REP, 1, register_nat_list_sigs, mk_nil_rep_rhs)?;
    nl.nil_rep_unfold = admit_unfold_eq(
        core,
        C_NIL_REP,
        1,
        nl.nil_rep_def,
        |a| vec![ty_nat(a), a.ty_var(0)],
        register_nat_list_sigs,
        mk_nil_rep_rhs,
    )?;

    nl.cons_rep_def = admit_or_reuse_def_const(core, C_CONS_REP, 1, register_nat_list_sigs, mk_cons_rep_rhs)?;
    nl.cons_rep_unfold = admit_unfold_eq(
        core,
        C_CONS_REP,
        1,
        nl.cons_rep_def,
        |a| {
            let tv0 = a.ty_var(0);
            vec![tv0, ty_list_rep(a, tv0), ty_nat(a)]
        },
        register_nat_list_sigs,
        mk_cons_rep_rhs,
    )?;

    nl.cons_rep_neq_nil_rep = {
        let mut a = TheoryArena::new();
        register_nat_list_sigs(&mut a);
        let tv0 = a.ty_var(0);
        let nat = ty_nat(&mut a);
        let b = a.ty_bool();
        let e_b = a.ty_fun(tv0, b);
        let lrep = ty_list_rep(&mut a, tv0);
        let ve = a.mk_fvar(0, tv0);
        let vr = a.mk_fvar(1, lrep);
        let nz = mk_nat_zero(&mut a);
        let cons_r = a.mk_const(C_CONS_REP, vec![tv0]);
        let nil_r = a.mk_const(C_NIL_REP, vec![tv0]);
        let c_er = mk_app2(&mut a, cons_r, ve, vr);
        let hyp = a.mk_eq_typed(lrep, c_er, nil_r);

        let cons_unf_schema = {
            let e0 = a.mk_fvar(0, tv0);
            let r0 = a.mk_fvar(1, lrep);
            let n0 = a.mk_fvar(2, nat);
            let x3 = a.mk_fvar(3, tv0);
            let lhs = mk_app3(&mut a, cons_r, e0, r0, n0);
            let is_z = a.mk_eq_typed(nat, n0, nz);
            let x_eq_e0 = a.mk_eq_typed(tv0, x3, e0);
            let hd = mk_lam(&mut a, 3, tv0, x_eq_e0);
            let pn0 = mk_nat_pred(&mut a, n0);
            let tl = a.mk_app(r0, pn0);
            let rhs = mk_c_cond(&mut a, e_b, is_z, hd, tl);
            a.mk_eq_typed(e_b, lhs, rhs)
        };
        let nil_unf_schema = {
            let n0 = a.mk_fvar(0, nat);
            let x1 = a.mk_fvar(1, tv0);
            let cf = mk_c_false(&mut a);
            let lhs = mk_app2(&mut a, nil_r, n0, x1);
            a.mk_eq_typed(b, lhs, cf)
        };

        let mut tp = TheoryProof::new(&mut a);
        let a_h = tp.assume(hyp);
        let r_nz = tp.refl(nz);
        let r_e = tp.refl(ve);
        let app_nz = tp.mk_comb(a_h, r_nz);
        let app_e = tp.mk_comb(app_nz, r_e);

        let cu_r = tp.ref_thm_concl(nl.cons_rep_unfold, cons_unf_schema);
        let cu = tp.inst_term(cu_r, vec![(0, tv0, ve), (1, lrep, vr), (2, nat, nz)]);
        let z_eq_z = tp.refl(nz);
        let tr = tp.truth(&l);
        let zz_eq_t = tp.deduct(z_eq_z, tr);
        let (_, _, cu_rhs) = tp.arena().dest_eq(cu.concl).expect("cu_rhs");
        let (c_cond_bt, tl_fn) = dest_app(tp.arena(), cu_rhs).expect("cu_rhs tl");
        let (c_cond_b, hd_fn) = dest_app(tp.arena(), c_cond_bt).expect("cu_rhs hd");
        let (cond_c, _) = dest_app(tp.arena(), c_cond_b).expect("cu_rhs cond");
        let r_hd = tp.refl(hd_fn);
        let r_tl = tp.refl(tl_fn);
        let c1 = tp.app_eq(cond_c, zz_eq_t);
        let c2 = tp.mk_comb(c1, r_hd);
        let c3 = tp.mk_comb(c2, r_tl);
        let ct_step = tp.cond_true_step(&l, e_b, hd_fn, tl_fn);
        let t1 = tp.trans(cu, c3);
        let lhs_fn_eq = tp.trans(t1, ct_step);
        let lhs_e_eq = tp.mk_comb(lhs_fn_eq, r_e);
        let b_hd = tp.beta(hd_fn, ve);
        let lhs_red = tp.trans(lhs_e_eq, b_hd);

        let nu_r = tp.ref_thm_concl(nl.nil_rep_unfold, nil_unf_schema);
        let nu = tp.inst_term(nu_r, vec![(0, nat, nz), (1, tv0, ve)]);

        let lhs_red_s = tp.sym(lhs_red);
        let t2 = tp.trans(lhs_red_s, app_e);
        let eq_ee_f = tp.trans(t2, nu);
        let th_f = tp.eq_mp(eq_ee_f, r_e);
        let _ = tp.not_intro(&l, hyp, th_f);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    nl.cons_rep_inj = {
        let mut a = TheoryArena::new();
        register_nat_list_sigs(&mut a);
        let tv0 = a.ty_var(0);
        let nat = ty_nat(&mut a);
        let b = a.ty_bool();
        let e_b = a.ty_fun(tv0, b);
        let lrep = ty_list_rep(&mut a, tv0);
        let ve1 = a.mk_fvar(0, tv0);
        let vr1 = a.mk_fvar(1, lrep);
        let ve2 = a.mk_fvar(2, tv0);
        let vr2 = a.mk_fvar(3, lrep);
        let vk = a.mk_fvar(4, nat);
        let nz = mk_nat_zero(&mut a);
        let sk = mk_nat_suc(&mut a, vk);
        let cons_r = a.mk_const(C_CONS_REP, vec![tv0]);
        let c1 = mk_app2(&mut a, cons_r, ve1, vr1);
        let c2 = mk_app2(&mut a, cons_r, ve2, vr2);
        let hyp = a.mk_eq_typed(lrep, c1, c2);

        let cons_unf_schema = {
            let e0 = a.mk_fvar(0, tv0);
            let r0 = a.mk_fvar(1, lrep);
            let n0 = a.mk_fvar(2, nat);
            let x3 = a.mk_fvar(3, tv0);
            let lhs = mk_app3(&mut a, cons_r, e0, r0, n0);
            let is_z = a.mk_eq_typed(nat, n0, nz);
            let x_eq_e0 = a.mk_eq_typed(tv0, x3, e0);
            let hd = mk_lam(&mut a, 3, tv0, x_eq_e0);
            let pn0 = mk_nat_pred(&mut a, n0);
            let tl = a.mk_app(r0, pn0);
            let rhs = mk_c_cond(&mut a, e_b, is_z, hd, tl);
            a.mk_eq_typed(e_b, lhs, rhs)
        };
        let neq_z_schema = {
            let n0 = a.mk_fvar(0, nat);
            let sn0 = mk_nat_suc(&mut a, n0);
            let eq = a.mk_eq_typed(nat, sn0, nz);
            mk_c_not(&mut a, eq)
        };
        let pred_suc_schema = {
            let n0 = a.mk_fvar(0, nat);
            let sn0 = mk_nat_suc(&mut a, n0);
            let psn0 = mk_nat_pred(&mut a, sn0);
            a.mk_eq_typed(nat, psn0, n0)
        };
        let fun_ext_schema = {
            let ta = a.ty_var(0);
            let tb = a.ty_var(1);
            let ab = a.ty_fun(ta, tb);
            let vf = a.mk_fvar(0, ab);
            let vg = a.mk_fvar(1, ab);
            let vx = a.mk_fvar(2, ta);
            let fx = a.mk_app(vf, vx);
            let gx = a.mk_app(vg, vx);
            let eqx = a.mk_eq_typed(tb, fx, gx);
            let all_x = mk_c_forall(&mut a, 2, ta, eqx);
            let fg = a.mk_eq_typed(ab, vf, vg);
            mk_c_imp(&mut a, all_x, fg)
        };

        let mut tp = TheoryProof::new(&mut a);
        let a_h = tp.assume(hyp);
        let cu_r = tp.ref_thm_concl(nl.cons_rep_unfold, cons_unf_schema);
        let tr = tp.truth(&l);
        let r_nz = tp.refl(nz);
        let zz_eq_t = tp.deduct(r_nz, tr);

        let red_at_zero = |tp: &mut TheoryProof<'_>, e: TermId, r: TermId| -> Step {
            let cu = tp.inst_term(cu_r, vec![(0, tv0, e), (1, lrep, r), (2, nat, nz)]);
            let (_, _, cu_rhs) = tp.arena().dest_eq(cu.concl).expect("cu_rhs");
            let (c_bt, tl_fn) = dest_app(tp.arena(), cu_rhs).expect("tl");
            let (c_b, hd_fn) = dest_app(tp.arena(), c_bt).expect("hd");
            let (cond_c, _) = dest_app(tp.arena(), c_b).expect("cond");
            let s1 = tp.app_eq(cond_c, zz_eq_t);
            let r_hd = tp.refl(hd_fn);
            let s2 = tp.mk_comb(s1, r_hd);
            let r_tl = tp.refl(tl_fn);
            let s3 = tp.mk_comb(s2, r_tl);
            let ct = tp.cond_true_step(&l, e_b, hd_fn, tl_fn);
            let t1 = tp.trans(cu, s3);
            tp.trans(t1, ct)
        };

        let r_e1 = tp.refl(ve1);
        let app_z = tp.mk_comb(a_h, r_nz);
        let app_z_e1 = tp.mk_comb(app_z, r_e1);
        let lz = red_at_zero(&mut tp, ve1, vr1);
        let (_, _, hd1) = tp.arena().dest_eq(lz.concl).expect("hd1");
        let lz_c = tp.mk_comb(lz, r_e1);
        let lz_b = tp.beta(hd1, ve1);
        let lz_e1 = tp.trans(lz_c, lz_b);
        let rz = red_at_zero(&mut tp, ve2, vr2);
        let (_, _, hd2) = tp.arena().dest_eq(rz.concl).expect("hd2");
        let rz_c = tp.mk_comb(rz, r_e1);
        let rz_b = tp.beta(hd2, ve1);
        let rz_e1 = tp.trans(rz_c, rz_b);
        let lz_e1_s = tp.sym(lz_e1);
        let t_e = tp.trans(lz_e1_s, app_z_e1);
        let eq_e1e1_e1e2 = tp.trans(t_e, rz_e1);
        let e1_eq_e2 = tp.eq_mp(eq_e1e1_e1e2, r_e1);

        let neq_r = tp.ref_thm_concl(nl.nat_suc_neq_zero, neq_z_schema);
        let neq_k = tp.inst_term(neq_r, vec![(0, nat, vk)]);
        let sk_eq_z_f = not_to_eq_false(&mut tp, &l, neq_k);
        let ps_r = tp.ref_thm_concl(nl.nat_pred_suc, pred_suc_schema);
        let ps_k = tp.inst_term(ps_r, vec![(0, nat, vk)]);

        let red_at_suc = |tp: &mut TheoryProof<'_>, e: TermId, r: TermId| -> Step {
            let cu = tp.inst_term(cu_r, vec![(0, tv0, e), (1, lrep, r), (2, nat, sk)]);
            let (_, _, cu_rhs) = tp.arena().dest_eq(cu.concl).expect("cu_rhs");
            let (c_bt, tl_fn) = dest_app(tp.arena(), cu_rhs).expect("tl");
            let (c_b, hd_fn) = dest_app(tp.arena(), c_bt).expect("hd");
            let (cond_c, _) = dest_app(tp.arena(), c_b).expect("cond");
            let s1 = tp.app_eq(cond_c, sk_eq_z_f);
            let r_hd = tp.refl(hd_fn);
            let s2 = tp.mk_comb(s1, r_hd);
            let r_tl = tp.refl(tl_fn);
            let s3 = tp.mk_comb(s2, r_tl);
            let cf = tp.cond_false_step(&l, e_b, hd_fn, tl_fn);
            let r_ps = tp.app_eq(r, ps_k);
            let t1 = tp.trans(cu, s3);
            let t2 = tp.trans(t1, cf);
            tp.trans(t2, r_ps)
        };

        let r_sk = tp.refl(sk);
        let app_sk = tp.mk_comb(a_h, r_sk);
        let ls = red_at_suc(&mut tp, ve1, vr1);
        let rs = red_at_suc(&mut tp, ve2, vr2);
        let ls_s = tp.sym(ls);
        let t_r = tp.trans(ls_s, app_sk);
        let r1k_eq_r2k = tp.trans(t_r, rs);
        let all_k = tp.forall_intro(&l, 4, nat, r1k_eq_r2k);
        let fe_r = tp.ref_thm_concl(l.fun_ext, fun_ext_schema);
        let fe_t = tp.inst_type(fe_r, vec![(0, nat), (1, e_b)]);
        let fe_i = tp.inst_term(fe_t, vec![(0, lrep, vr1), (1, lrep, vr2)]);
        let r1_eq_r2 = tp.mp(&l, fe_i, all_k);

        let both = tp.conj(&l, e1_eq_e2, r1_eq_r2);
        let _ = tp.disch(&l, hyp, both);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    nl.is_list_rep_def =
        admit_or_reuse_def_const(core, C_IS_LIST_REP, 1, register_nat_list_sigs, mk_is_list_rep_rhs)?;
    nl.is_list_rep_unfold = admit_unfold_eq(
        core,
        C_IS_LIST_REP,
        1,
        nl.is_list_rep_def,
        |a| {
            let tv0 = a.ty_var(0);
            vec![ty_list_rep(a, tv0)]
        },
        register_nat_list_sigs,
        mk_is_list_rep_rhs,
    )?;

    nl.is_list_rep_nil = {
        let mut a = TheoryArena::new();
        register_nat_list_sigs(&mut a);
        let tv0 = a.ty_var(0);
        let b = a.ty_bool();
        let lrep = ty_list_rep(&mut a, tv0);
        let pty = a.ty_fun(lrep, b);
        let vp = a.mk_fvar(1, pty);
        let ve = a.mk_fvar(2, tv0);
        let vr = a.mk_fvar(3, lrep);
        let nr = a.mk_const(C_NIL_REP, vec![tv0]);
        let cr = a.mk_const(C_CONS_REP, vec![tv0]);
        let pn = a.mk_app(vp, nr);
        let p_r = a.mk_app(vp, vr);
        let c_er = mk_app2(&mut a, cr, ve, vr);
        let p_cer = a.mk_app(vp, c_er);
        let imp_st = mk_c_imp(&mut a, p_r, p_cer);
        let all_r = mk_c_forall(&mut a, 3, lrep, imp_st);
        let step = mk_c_forall(&mut a, 2, tv0, all_r);
        let unf_schema = mk_is_list_rep_unf_schema(&mut a);

        let mut tp = TheoryProof::new(&mut a);
        let a_pn = tp.assume(pn);
        let d1 = tp.disch(&l, step, a_pn);
        let d2 = tp.disch(&l, pn, d1);
        let all_p = tp.forall_intro(&l, 1, pty, d2);
        let unf_r = tp.ref_thm_concl(nl.is_list_rep_unfold, unf_schema);
        let unf = tp.inst_term(unf_r, vec![(0, lrep, nr)]);
        let _ = tp.eq_mp_rev(unf, all_p);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    nl.is_list_rep_cons = {
        let mut a = TheoryArena::new();
        register_nat_list_sigs(&mut a);
        let tv0 = a.ty_var(0);
        let b = a.ty_bool();
        let lrep = ty_list_rep(&mut a, tv0);
        let pty = a.ty_fun(lrep, b);
        let ve0 = a.mk_fvar(0, tv0);
        let vr0 = a.mk_fvar(1, lrep);
        let vp = a.mk_fvar(2, pty);
        let ve2 = a.mk_fvar(3, tv0);
        let vr2 = a.mk_fvar(4, lrep);
        let nr = a.mk_const(C_NIL_REP, vec![tv0]);
        let cr = a.mk_const(C_CONS_REP, vec![tv0]);
        let is_l = a.mk_const(C_IS_LIST_REP, vec![tv0]);
        let hyp = a.mk_app(is_l, vr0);
        let c_er = mk_app2(&mut a, cr, ve0, vr0);
        let pn = a.mk_app(vp, nr);
        let p_r2 = a.mk_app(vp, vr2);
        let c_er2 = mk_app2(&mut a, cr, ve2, vr2);
        let p_cer2 = a.mk_app(vp, c_er2);
        let imp_st = mk_c_imp(&mut a, p_r2, p_cer2);
        let all_r2 = mk_c_forall(&mut a, 4, lrep, imp_st);
        let step = mk_c_forall(&mut a, 3, tv0, all_r2);
        let unf_schema = mk_is_list_rep_unf_schema(&mut a);

        let mut tp = TheoryProof::new(&mut a);
        let unf_r = tp.ref_thm_concl(nl.is_list_rep_unfold, unf_schema);
        let unf_r0 = tp.inst_term(unf_r, vec![(0, lrep, vr0)]);
        let unf_cer = tp.inst_term(unf_r, vec![(0, lrep, c_er)]);

        let a_hr = tp.assume(hyp);
        let all_pr = tp.eq_mp(unf_r0, a_hr);
        let inst_p = tp.forall_elim(&l, all_pr, vp);
        let a_pn = tp.assume(pn);
        let a_step = tp.assume(step);
        let t1 = tp.mp(&l, inst_p, a_pn);
        let th_pr = tp.mp(&l, t1, a_step);
        let s1 = tp.forall_elim(&l, a_step, ve0);
        let s2 = tp.forall_elim(&l, s1, vr0);
        let th_pcer = tp.mp(&l, s2, th_pr);
        let d1 = tp.disch(&l, step, th_pcer);
        let d2 = tp.disch(&l, pn, d1);
        let all_p = tp.forall_intro(&l, 2, pty, d2);
        let is_cer = tp.eq_mp_rev(unf_cer, all_p);
        let _ = tp.disch(&l, hyp, is_cer);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    let list_pred_and_rep = |a: &mut HolArena| {
        let tv0 = a.ty_var(0);
        (a.mk_const(C_IS_LIST_REP, vec![tv0]), ty_list_rep(a, tv0))
    };
    nl.list_bij = admit_type_with_bijection(
        core,
        &l,
        TY_LIST,
        1,
        C_ABS_LIST,
        C_REP_LIST,
        register_nat_list_sigs,
        list_pred_and_rep,
        |tp| {
            let tv0 = tp.arena_mut().ty_var(0);
            let nr = tp.arena_mut().mk_const(C_NIL_REP, vec![tv0]);
            let is_l = tp.arena_mut().mk_const(C_IS_LIST_REP, vec![tv0]);
            let concl = tp.arena_mut().mk_app(is_l, nr);
            tp.ref_thm_concl(nl.is_list_rep_nil, concl)
        },
    )?;

    nl.nil_def = admit_or_reuse_def_const(core, C_NIL, 1, register_nat_list_sigs, mk_nil_rhs)?;
    nl.cons_def = admit_or_reuse_def_const(core, C_CONS, 1, register_nat_list_sigs, mk_cons_rhs)?;
    nl.cons_unfold = admit_unfold_eq(
        core,
        C_CONS,
        1,
        nl.cons_def,
        |a| {
            let tv0 = a.ty_var(0);
            vec![tv0, ty_list(a, tv0)]
        },
        register_nat_list_sigs,
        mk_cons_rhs,
    )?;

    nl.rep_nil = {
        let mut a = TheoryArena::new();
        register_nat_list_sigs(&mut a);
        let tv0 = a.ty_var(0);
        let b = a.ty_bool();
        let l0 = ty_list(&mut a, tv0);
        let lrep = ty_list_rep(&mut a, tv0);
        let abs = a.mk_const(C_ABS_LIST, vec![tv0]);
        let rep = a.mk_const(C_REP_LIST, vec![tv0]);
        let is_l = a.mk_const(C_IS_LIST_REP, vec![tv0]);
        let nr = a.mk_const(C_NIL_REP, vec![tv0]);
        let nil0 = mk_nil(&mut a, tv0);
        let abs_nr = a.mk_app(abs, nr);
        let nil_def_concl = a.mk_eq_typed(l0, nil0, abs_nr);
        let ra_schema = {
            let vr = a.mk_fvar(0, lrep);
            let pr = a.mk_app(is_l, vr);
            let ar = a.mk_app(abs, vr);
            let rar = a.mk_app(rep, ar);
            let eq = a.mk_eq_typed(lrep, rar, vr);
            a.mk_eq_typed(b, pr, eq)
        };
        let is_nr_concl = a.mk_app(is_l, nr);

        let mut tp = TheoryProof::new(&mut a);
        let nd = tp.ref_thm_concl(nl.nil_def, nil_def_concl);
        let rep_nd = tp.app_eq(rep, nd);
        let ra_r = tp.ref_thm_concl(nl.list_bij.rep_abs, ra_schema);
        let ra_nr = tp.inst_term(ra_r, vec![(0, lrep, nr)]);
        let is_nr = tp.ref_thm_concl(nl.is_list_rep_nil, is_nr_concl);
        let ra_eq = tp.eq_mp(ra_nr, is_nr);
        let _ = tp.trans(rep_nd, ra_eq);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    nl.rep_cons = {
        let mut a = TheoryArena::new();
        register_nat_list_sigs(&mut a);
        let tv0 = a.ty_var(0);
        let b = a.ty_bool();
        let l0 = ty_list(&mut a, tv0);
        let lrep = ty_list_rep(&mut a, tv0);
        let ve = a.mk_fvar(0, tv0);
        let vt = a.mk_fvar(1, l0);
        let abs = a.mk_const(C_ABS_LIST, vec![tv0]);
        let rep = a.mk_const(C_REP_LIST, vec![tv0]);
        let is_l = a.mk_const(C_IS_LIST_REP, vec![tv0]);
        let cr = a.mk_const(C_CONS_REP, vec![tv0]);
        let rt = a.mk_app(rep, vt);
        let c_ert = mk_app2(&mut a, cr, ve, rt);
        let c_et = mk_cons(&mut a, tv0, ve, vt);
        let abs_cert = a.mk_app(abs, c_ert);
        let cons_unf_concl = a.mk_eq_typed(l0, c_et, abs_cert);
        let rp_schema = {
            let t0 = a.mk_fvar(0, l0);
            let rt0 = a.mk_app(rep, t0);
            a.mk_app(is_l, rt0)
        };
        let is_cons_schema = {
            let e0 = a.mk_fvar(0, tv0);
            let r1 = a.mk_fvar(1, lrep);
            let isr1 = a.mk_app(is_l, r1);
            let cer1 = mk_app2(&mut a, cr, e0, r1);
            let iscer1 = a.mk_app(is_l, cer1);
            mk_c_imp(&mut a, isr1, iscer1)
        };
        let ra_schema = {
            let vr = a.mk_fvar(0, lrep);
            let pr = a.mk_app(is_l, vr);
            let ar = a.mk_app(abs, vr);
            let rar = a.mk_app(rep, ar);
            let eq = a.mk_eq_typed(lrep, rar, vr);
            a.mk_eq_typed(b, pr, eq)
        };

        let mut tp = TheoryProof::new(&mut a);
        let cu = tp.ref_thm_concl(nl.cons_unfold, cons_unf_concl);
        let rep_cu = tp.app_eq(rep, cu);
        let rp_r = tp.ref_thm_concl(nl.list_bij.rep_prop, rp_schema);
        let rp_t = tp.inst_term(rp_r, vec![(0, l0, vt)]);
        let ic_r = tp.ref_thm_concl(nl.is_list_rep_cons, is_cons_schema);
        let ic_et = tp.inst_term(ic_r, vec![(0, tv0, ve), (1, lrep, rt)]);
        let is_cert = tp.mp(&l, ic_et, rp_t);
        let ra_r = tp.ref_thm_concl(nl.list_bij.rep_abs, ra_schema);
        let ra_cert = tp.inst_term(ra_r, vec![(0, lrep, c_ert)]);
        let ra_eq = tp.eq_mp(ra_cert, is_cert);
        let _ = tp.trans(rep_cu, ra_eq);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    nl.list_cons_neq_nil = {
        let mut a = TheoryArena::new();
        register_nat_list_sigs(&mut a);
        let tv0 = a.ty_var(0);
        let l0 = ty_list(&mut a, tv0);
        let lrep = ty_list_rep(&mut a, tv0);
        let ve = a.mk_fvar(0, tv0);
        let vt = a.mk_fvar(1, l0);
        let rep = a.mk_const(C_REP_LIST, vec![tv0]);
        let nr = a.mk_const(C_NIL_REP, vec![tv0]);
        let cr = a.mk_const(C_CONS_REP, vec![tv0]);
        let c_et = mk_cons(&mut a, tv0, ve, vt);
        let nil0 = mk_nil(&mut a, tv0);
        let hyp = a.mk_eq_typed(l0, c_et, nil0);
        let rt = a.mk_app(rep, vt);
        let rep_cet = a.mk_app(rep, c_et);
        let c_ert = mk_app2(&mut a, cr, ve, rt);
        let rc_concl = a.mk_eq_typed(lrep, rep_cet, c_ert);
        let rep_nil = a.mk_app(rep, nil0);
        let rn_concl = a.mk_eq_typed(lrep, rep_nil, nr);
        let neq_rep_schema = {
            let e0 = a.mk_fvar(0, tv0);
            let r1 = a.mk_fvar(1, lrep);
            let cer = mk_app2(&mut a, cr, e0, r1);
            let eq = a.mk_eq_typed(lrep, cer, nr);
            mk_c_not(&mut a, eq)
        };

        let mut tp = TheoryProof::new(&mut a);
        let a_h = tp.assume(hyp);
        let rep_eq = tp.app_eq(rep, a_h);
        let rc = tp.ref_thm_concl(nl.rep_cons, rc_concl);
        let rn = tp.ref_thm_concl(nl.rep_nil, rn_concl);
        let rc_s = tp.sym(rc);
        let t1 = tp.trans(rc_s, rep_eq);
        let crep_eq = tp.trans(t1, rn);
        let neq_r = tp.ref_thm_concl(nl.cons_rep_neq_nil_rep, neq_rep_schema);
        let neq_i = tp.inst_term(neq_r, vec![(0, tv0, ve), (1, lrep, rt)]);
        let f = tp.not_elim(&l, neq_i, crep_eq);
        let _ = tp.not_intro(&l, hyp, f);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    nl.list_cons_inj = {
        let mut a = TheoryArena::new();
        register_nat_list_sigs(&mut a);
        let tv0 = a.ty_var(0);
        let l0 = ty_list(&mut a, tv0);
        let lrep = ty_list_rep(&mut a, tv0);
        let ve1 = a.mk_fvar(0, tv0);
        let vt1 = a.mk_fvar(1, l0);
        let ve2 = a.mk_fvar(2, tv0);
        let vt2 = a.mk_fvar(3, l0);
        let rep = a.mk_const(C_REP_LIST, vec![tv0]);
        let cr = a.mk_const(C_CONS_REP, vec![tv0]);
        let c1 = mk_cons(&mut a, tv0, ve1, vt1);
        let c2 = mk_cons(&mut a, tv0, ve2, vt2);
        let hyp = a.mk_eq_typed(l0, c1, c2);
        let rt1 = a.mk_app(rep, vt1);
        let rt2 = a.mk_app(rep, vt2);
        let rep_c1 = a.mk_app(rep, c1);
        let cr1 = mk_app2(&mut a, cr, ve1, rt1);
        let rc_schema = a.mk_eq_typed(lrep, rep_c1, cr1);
        let cinj_schema = {
            let e1 = a.mk_fvar(0, tv0);
            let r1 = a.mk_fvar(1, lrep);
            let e2 = a.mk_fvar(2, tv0);
            let r2 = a.mk_fvar(3, lrep);
            let lhs_c = mk_app2(&mut a, cr, e1, r1);
            let rhs_c = mk_app2(&mut a, cr, e2, r2);
            let ceq = a.mk_eq_typed(lrep, lhs_c, rhs_c);
            let eeq = a.mk_eq_typed(tv0, e1, e2);
            let req = a.mk_eq_typed(lrep, r1, r2);
            let both = mk_c_and(&mut a, eeq, req);
            mk_c_imp(&mut a, ceq, both)
        };
        let rinj_schema = {
            let a0 = a.mk_fvar(0, l0);
            let b1 = a.mk_fvar(1, l0);
            let ra0 = a.mk_app(rep, a0);
            let rb1 = a.mk_app(rep, b1);
            let req = a.mk_eq_typed(lrep, ra0, rb1);
            let abeq = a.mk_eq_typed(l0, a0, b1);
            mk_c_imp(&mut a, req, abeq)
        };

        let mut tp = TheoryProof::new(&mut a);
        let a_h = tp.assume(hyp);
        let rep_eq = tp.app_eq(rep, a_h);
        let rc1 = tp.ref_thm_concl(nl.rep_cons, rc_schema);
        let rc2 = tp.inst_term(rc1, vec![(0, tv0, ve2), (1, l0, vt2)]);
        let rc1_s = tp.sym(rc1);
        let t1 = tp.trans(rc1_s, rep_eq);
        let crep_eq = tp.trans(t1, rc2);
        let cinj_r = tp.ref_thm_concl(nl.cons_rep_inj, cinj_schema);
        let cinj = tp.inst_term(
            cinj_r,
            vec![(0, tv0, ve1), (1, lrep, rt1), (2, tv0, ve2), (3, lrep, rt2)],
        );
        let both_r = tp.mp(&l, cinj, crep_eq);
        let e_eq = tp.conj_l(&l, both_r);
        let rt_eq = tp.conj_r(&l, both_r);
        let rinj_r = tp.ref_thm_concl(nl.list_bij.rep_inj, rinj_schema);
        let rinj = tp.inst_term(rinj_r, vec![(0, l0, vt1), (1, l0, vt2)]);
        let t_eq = tp.mp(&l, rinj, rt_eq);
        let both = tp.conj(&l, e_eq, t_eq);
        let _ = tp.disch(&l, hyp, both);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    nl.list_induction = {
        let mut a = TheoryArena::new();
        register_nat_list_sigs(&mut a);
        let tv0 = a.ty_var(0);
        let b = a.ty_bool();
        let l0 = ty_list(&mut a, tv0);
        let lrep = ty_list_rep(&mut a, tv0);
        let pty = a.ty_fun(l0, b);
        let vp = a.mk_fvar(0, pty);
        let ve = a.mk_fvar(1, tv0);
        let vt = a.mk_fvar(2, l0);
        let vr = a.mk_fvar(3, lrep);
        let nil0 = mk_nil(&mut a, tv0);
        let nr = a.mk_const(C_NIL_REP, vec![tv0]);
        let cr = a.mk_const(C_CONS_REP, vec![tv0]);
        let abs = a.mk_const(C_ABS_LIST, vec![tv0]);
        let rep = a.mk_const(C_REP_LIST, vec![tv0]);
        let is_l = a.mk_const(C_IS_LIST_REP, vec![tv0]);

        let p_nil = a.mk_app(vp, nil0);
        let p_t = a.mk_app(vp, vt);
        let c_et = mk_cons(&mut a, tv0, ve, vt);
        let p_cet = a.mk_app(vp, c_et);
        let imp_st = mk_c_imp(&mut a, p_t, p_cet);
        let all_t = mk_c_forall(&mut a, 2, l0, imp_st);
        let all_step = mk_c_forall(&mut a, 1, tv0, all_t);
        let hyp = mk_c_and(&mut a, p_nil, all_step);

        let isr = a.mk_app(is_l, vr);
        let abs_r = a.mk_app(abs, vr);
        let p_ar = a.mk_app(vp, abs_r);
        let q_body = mk_c_and(&mut a, isr, p_ar);
        let q_pred = mk_lam(&mut a, 3, lrep, q_body);

        let abs_nr = a.mk_app(abs, nr);
        let nil_def_concl = a.mk_eq_typed(l0, nil0, abs_nr);
        let is_nr_concl = a.mk_app(is_l, nr);
        let is_cons_schema = {
            let e0 = a.mk_fvar(0, tv0);
            let r1 = a.mk_fvar(1, lrep);
            let h1 = a.mk_app(is_l, r1);
            let cer = mk_app2(&mut a, cr, e0, r1);
            let h2 = a.mk_app(is_l, cer);
            mk_c_imp(&mut a, h1, h2)
        };
        let ra_schema = {
            let r0 = a.mk_fvar(0, lrep);
            let pr = a.mk_app(is_l, r0);
            let ar = a.mk_app(abs, r0);
            let rar = a.mk_app(rep, ar);
            let eq = a.mk_eq_typed(lrep, rar, r0);
            a.mk_eq_typed(b, pr, eq)
        };
        let cons_unf_schema = {
            let e0 = a.mk_fvar(0, tv0);
            let t1 = a.mk_fvar(1, l0);
            let lhs = mk_cons(&mut a, tv0, e0, t1);
            let rt1 = a.mk_app(rep, t1);
            let cert = mk_app2(&mut a, cr, e0, rt1);
            let rhs = a.mk_app(abs, cert);
            a.mk_eq_typed(l0, lhs, rhs)
        };
        let unf_lrep_schema = mk_is_list_rep_unf_schema(&mut a);
        let rp_schema = {
            let t0 = a.mk_fvar(0, l0);
            let rt0 = a.mk_app(rep, t0);
            a.mk_app(is_l, rt0)
        };
        let ar_schema = {
            let t0 = a.mk_fvar(0, l0);
            let rt0 = a.mk_app(rep, t0);
            let art0 = a.mk_app(abs, rt0);
            a.mk_eq_typed(l0, art0, t0)
        };

        let mut tp = TheoryProof::new(&mut a);
        let a_h = tp.assume(hyp);
        let th_pnil = tp.conj_l(&l, a_h);
        let th_step = tp.conj_r(&l, a_h);

        let is_nr = tp.ref_thm_concl(nl.is_list_rep_nil, is_nr_concl);
        let nd = tp.ref_thm_concl(nl.nil_def, nil_def_concl);
        let p_nd = tp.app_eq(vp, nd);
        let p_abs_nr = tp.eq_mp(p_nd, th_pnil);
        let qn_red = tp.conj(&l, is_nr, p_abs_nr);
        let b_qn = tp.beta(q_pred, nr);
        let qn = tp.eq_mp_rev(b_qn, qn_red);

        let qr_app = tp.arena_mut().mk_app(q_pred, vr);
        let a_qr = tp.assume(qr_app);
        let b_qr = tp.beta(q_pred, vr);
        let qr_red = tp.eq_mp(b_qr, a_qr);
        let is_r = tp.conj_l(&l, qr_red);
        let p_abs_r = tp.conj_r(&l, qr_red);

        let ic_r = tp.ref_thm_concl(nl.is_list_rep_cons, is_cons_schema);
        let ic_er = tp.inst_term(ic_r, vec![(0, tv0, ve), (1, lrep, vr)]);
        let is_cer = tp.mp(&l, ic_er, is_r);

        let s1 = tp.forall_elim(&l, th_step, ve);
        let s2 = tp.forall_elim(&l, s1, abs_r);
        let p_cons_ar = tp.mp(&l, s2, p_abs_r);
        let cu_r = tp.ref_thm_concl(nl.cons_unfold, cons_unf_schema);
        let cu_ar = tp.inst_term(cu_r, vec![(0, tv0, ve), (1, l0, abs_r)]);
        let ra_r = tp.ref_thm_concl(nl.list_bij.rep_abs, ra_schema);
        let ra_vr = tp.inst_term(ra_r, vec![(0, lrep, vr)]);
        let rep_abs_r = tp.eq_mp(ra_vr, is_r);
        let cr_e = tp.arena_mut().mk_app(cr, ve);
        let cr_eq = tp.app_eq(cr_e, rep_abs_r);
        let abs_cr_eq = tp.app_eq(abs, cr_eq);
        let cons_ar_eq = tp.trans(cu_ar, abs_cr_eq);
        let p_ca_eq = tp.app_eq(vp, cons_ar_eq);
        let p_abs_cer = tp.eq_mp(p_ca_eq, p_cons_ar);

        let c_er = mk_app2(tp.arena_mut(), cr, ve, vr);
        let q_cer_red = tp.conj(&l, is_cer, p_abs_cer);
        let b_qcer = tp.beta(q_pred, c_er);
        let q_cer = tp.eq_mp_rev(b_qcer, q_cer_red);
        let q_imp = tp.disch(&l, qr_app, q_cer);
        let q_step_r = tp.forall_intro(&l, 3, lrep, q_imp);
        let q_step = tp.forall_intro(&l, 1, tv0, q_step_r);

        let rt = tp.arena_mut().mk_app(rep, vt);
        let rp_r = tp.ref_thm_concl(nl.list_bij.rep_prop, rp_schema);
        let rp_t = tp.inst_term(rp_r, vec![(0, l0, vt)]);
        let unf_r = tp.ref_thm_concl(nl.is_list_rep_unfold, unf_lrep_schema);
        let unf_rt = tp.inst_term(unf_r, vec![(0, lrep, rt)]);
        let all_q_rt = tp.eq_mp(unf_rt, rp_t);
        let inst_q = tp.forall_elim(&l, all_q_rt, q_pred);
        let iq1 = tp.mp(&l, inst_q, qn);
        let q_rt = tp.mp(&l, iq1, q_step);
        let b_qrt = tp.beta(q_pred, rt);
        let q_rt_red = tp.eq_mp(b_qrt, q_rt);
        let p_abs_rt = tp.conj_r(&l, q_rt_red);

        let ar_r = tp.ref_thm_concl(nl.list_bij.abs_rep, ar_schema);
        let ar_t = tp.inst_term(ar_r, vec![(0, l0, vt)]);
        let p_ar_eq = tp.app_eq(vp, ar_t);
        let th_pt = tp.eq_mp(p_ar_eq, p_abs_rt);
        let all_p_eta = tp.forall_intro(&l, 2, l0, th_pt);
        let all_p = eta_reduce_forall(&mut tp, l0, vp, all_p_eta);
        let _ = tp.disch(&l, hyp, all_p);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // ---- Part 3: `FOLD_REL`, `LIST_FOLD`, and `APPEND` ----
    nl.fold_rel_def = admit_or_reuse_def_const(core, C_FOLD_REL, 2, register_nat_list_sigs, mk_fold_rel_rhs)?;
    nl.fold_rel_unfold = admit_unfold_eq(
        core,
        C_FOLD_REL,
        2,
        nl.fold_rel_def,
        |a| {
            let tv0 = a.ty_var(0);
            let tv1 = a.ty_var(1);
            let l0 = ty_list(a, tv0);
            let fty = {
                let bb = a.ty_fun(tv1, tv1);
                a.ty_fun(tv0, bb)
            };
            vec![tv1, fty, l0, tv1]
        },
        register_nat_list_sigs,
        mk_fold_rel_rhs,
    )?;

    nl.fold_rel_nil = {
        let mut a = TheoryArena::new();
        register_nat_list_sigs(&mut a);
        let tv0 = a.ty_var(0);
        let tv1 = a.ty_var(1);
        let b = a.ty_bool();
        let l0 = ty_list(&mut a, tv0);
        let fty = {
            let bb = a.ty_fun(tv1, tv1);
            a.ty_fun(tv0, bb)
        };
        let rty = {
            let vb = a.ty_fun(tv1, b);
            a.ty_fun(l0, vb)
        };
        let vb = a.mk_fvar(0, tv1);
        let vf = a.mk_fvar(1, fty);
        let vr = a.mk_fvar(4, rty);
        let ve = a.mk_fvar(5, tv0);
        let vt = a.mk_fvar(6, l0);
        let vy = a.mk_fvar(7, tv1);
        let nil0 = mk_nil(&mut a, tv0);
        let r_nil = mk_app2(&mut a, vr, nil0, vb);
        let r_ty = mk_app2(&mut a, vr, vt, vy);
        let c_et = mk_cons(&mut a, tv0, ve, vt);
        let fey = mk_app2(&mut a, vf, ve, vy);
        let r_cons = mk_app2(&mut a, vr, c_et, fey);
        let imp_st = mk_c_imp(&mut a, r_ty, r_cons);
        let ay = mk_c_forall(&mut a, 7, tv1, imp_st);
        let at = mk_c_forall(&mut a, 6, l0, ay);
        let step = mk_c_forall(&mut a, 5, tv0, at);
        let unf_schema = mk_fold_rel_unf_schema(&mut a);

        let mut tp = TheoryProof::new(&mut a);
        let a_rn = tp.assume(r_nil);
        let d1 = tp.disch(&l, step, a_rn);
        let d2 = tp.disch(&l, r_nil, d1);
        let all_r = tp.forall_intro(&l, 4, rty, d2);
        let unf_r = tp.ref_thm_concl(nl.fold_rel_unfold, unf_schema);
        let unf = tp.inst_term(unf_r, vec![(0, tv1, vb), (1, fty, vf), (2, l0, nil0), (3, tv1, vb)]);
        let _ = tp.eq_mp_rev(unf, all_r);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    nl.fold_rel_cons = {
        let mut a = TheoryArena::new();
        register_nat_list_sigs(&mut a);
        let tv0 = a.ty_var(0);
        let tv1 = a.ty_var(1);
        let b = a.ty_bool();
        let l0 = ty_list(&mut a, tv0);
        let fty = {
            let bb = a.ty_fun(tv1, tv1);
            a.ty_fun(tv0, bb)
        };
        let rty = {
            let vb = a.ty_fun(tv1, b);
            a.ty_fun(l0, vb)
        };
        let vb = a.mk_fvar(0, tv1);
        let vf = a.mk_fvar(1, fty);
        let ve = a.mk_fvar(2, tv0);
        let vt = a.mk_fvar(3, l0);
        let vy = a.mk_fvar(4, tv1);
        let vr = a.mk_fvar(5, rty);
        let ve2 = a.mk_fvar(6, tv0);
        let vt2 = a.mk_fvar(7, l0);
        let vy2 = a.mk_fvar(8, tv1);
        let fr_c = a.mk_const(C_FOLD_REL, vec![tv0, tv1]);
        let hyp = mk_app_many(&mut a, fr_c, &[vb, vf, vt, vy]);
        let c_et = mk_cons(&mut a, tv0, ve, vt);
        let fey = mk_app2(&mut a, vf, ve, vy);
        let nil0 = mk_nil(&mut a, tv0);
        let r_nil = mk_app2(&mut a, vr, nil0, vb);
        let r_t2y2 = mk_app2(&mut a, vr, vt2, vy2);
        let c_e2t2 = mk_cons(&mut a, tv0, ve2, vt2);
        let fe2y2 = mk_app2(&mut a, vf, ve2, vy2);
        let r_c2 = mk_app2(&mut a, vr, c_e2t2, fe2y2);
        let imp_st = mk_c_imp(&mut a, r_t2y2, r_c2);
        let ay2 = mk_c_forall(&mut a, 8, tv1, imp_st);
        let at2 = mk_c_forall(&mut a, 7, l0, ay2);
        let step = mk_c_forall(&mut a, 6, tv0, at2);
        let unf_schema = mk_fold_rel_unf_schema(&mut a);

        let mut tp = TheoryProof::new(&mut a);
        let unf_r = tp.ref_thm_concl(nl.fold_rel_unfold, unf_schema);
        let unf_t = tp.inst_term(unf_r, vec![(0, tv1, vb), (1, fty, vf), (2, l0, vt), (3, tv1, vy)]);
        let unf_c = tp.inst_term(unf_r, vec![(0, tv1, vb), (1, fty, vf), (2, l0, c_et), (3, tv1, fey)]);

        let a_h = tp.assume(hyp);
        let all_rt = tp.eq_mp(unf_t, a_h);
        let inst_r = tp.forall_elim(&l, all_rt, vr);
        let a_rn = tp.assume(r_nil);
        let a_st = tp.assume(step);
        let t1 = tp.mp(&l, inst_r, a_rn);
        let th_rty = tp.mp(&l, t1, a_st);
        let s1 = tp.forall_elim(&l, a_st, ve);
        let s2 = tp.forall_elim(&l, s1, vt);
        let s3 = tp.forall_elim(&l, s2, vy);
        let th_rc = tp.mp(&l, s3, th_rty);
        let d1 = tp.disch(&l, step, th_rc);
        let d2 = tp.disch(&l, r_nil, d1);
        let all_r = tp.forall_intro(&l, 5, rty, d2);
        let fr_c_th = tp.eq_mp_rev(unf_c, all_r);
        let _ = tp.disch(&l, hyp, fr_c_th);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    nl.fold_rel_ex = {
        let mut a = TheoryArena::new();
        register_nat_list_sigs(&mut a);
        let tv0 = a.ty_var(0);
        let tv1 = a.ty_var(1);
        let l0 = ty_list(&mut a, tv0);
        let fty = {
            let bb = a.ty_fun(tv1, tv1);
            a.ty_fun(tv0, bb)
        };
        let vb = a.mk_fvar(0, tv1);
        let vf = a.mk_fvar(1, fty);
        let vl = a.mk_fvar(2, l0);
        let vv = a.mk_fvar(3, tv1);
        let ve = a.mk_fvar(4, tv0);
        let vt = a.mk_fvar(5, l0);
        let vy = a.mk_fvar(6, tv1);
        let fr_c = a.mk_const(C_FOLD_REL, vec![tv0, tv1]);
        let nil0 = mk_nil(&mut a, tv0);

        let pred_l = {
            let fr_lv = mk_app_many(&mut a, fr_c, &[vb, vf, vl, vv]);
            let ex_v = mk_c_exists(&mut a, 3, tv1, fr_lv);
            mk_lam(&mut a, 2, l0, ex_v)
        };
        let fr_nil_concl = mk_app_many(&mut a, fr_c, &[vb, vf, nil0, vb]);
        let fr_cons_schema = {
            let e0 = a.mk_fvar(2, tv0);
            let t0 = a.mk_fvar(3, l0);
            let y0 = a.mk_fvar(4, tv1);
            let h1 = mk_app_many(&mut a, fr_c, &[vb, vf, t0, y0]);
            let c0 = mk_cons(&mut a, tv0, e0, t0);
            let f0 = mk_app2(&mut a, vf, e0, y0);
            let h2 = mk_app_many(&mut a, fr_c, &[vb, vf, c0, f0]);
            mk_c_imp(&mut a, h1, h2)
        };

        let mut tp = TheoryProof::new(&mut a);
        let fnil = tp.ref_thm_concl(nl.fold_rel_nil, fr_nil_concl);
        let fr_nil_v = mk_app_many(tp.arena_mut(), fr_c, &[vb, vf, nil0, vv]);
        let pred_v_nil = mk_lam(tp.arena_mut(), 3, tv1, fr_nil_v);
        let ex_nil = tp.exists_intro(&l, tv1, pred_v_nil, vb, fnil);
        let b_nil = tp.beta(pred_l, nil0);
        let p_nil = tp.eq_mp_rev(b_nil, ex_nil);

        let pt_app = tp.arena_mut().mk_app(pred_l, vt);
        let a_pt = tp.assume(pt_app);
        let b_pt = tp.beta(pred_l, vt);
        let ex_t = tp.eq_mp(b_pt, a_pt);
        let fr_ty_tm = mk_app_many(tp.arena_mut(), fr_c, &[vb, vf, vt, vy]);
        let a_fr_ty = tp.assume(fr_ty_tm);
        let fc_r = tp.ref_thm_concl(nl.fold_rel_cons, fr_cons_schema);
        let fc_i = tp.inst_term(fc_r, vec![(2, tv0, ve), (3, l0, vt), (4, tv1, vy)]);
        let fr_cet = tp.mp(&l, fc_i, a_fr_ty);
        let c_et = mk_cons(tp.arena_mut(), tv0, ve, vt);
        let fey = mk_app2(tp.arena_mut(), vf, ve, vy);
        let fr_cet_v = mk_app_many(tp.arena_mut(), fr_c, &[vb, vf, c_et, vv]);
        let pred_v_cet = mk_lam(tp.arena_mut(), 3, tv1, fr_cet_v);
        let ex_cet_inner = tp.exists_intro(&l, tv1, pred_v_cet, fey, fr_cet);
        let ex_cet = tp.exists_elim(&l, ex_t, 6, tv1, ex_cet_inner);
        let b_cet = tp.beta(pred_l, c_et);
        let p_cet = tp.eq_mp_rev(b_cet, ex_cet);
        let imp_step = tp.disch(&l, pt_app, p_cet);
        let all_t = tp.forall_intro(&l, 5, l0, imp_step);
        let all_et = tp.forall_intro(&l, 4, tv0, all_t);

        let _ = list_induction_step(&mut tp, &nl, tv0, pred_l, p_nil, all_et);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    nl.fold_rel_nil_inv = {
        let mut a = TheoryArena::new();
        register_nat_list_sigs(&mut a);
        let tv0 = a.ty_var(0);
        let tv1 = a.ty_var(1);
        let l0 = ty_list(&mut a, tv0);
        let fty = {
            let bb = a.ty_fun(tv1, tv1);
            a.ty_fun(tv0, bb)
        };
        let vb = a.mk_fvar(0, tv1);
        let vf = a.mk_fvar(1, fty);
        let vv = a.mk_fvar(2, tv1);
        let vl = a.mk_fvar(3, l0);
        let vy = a.mk_fvar(4, tv1);
        let ve = a.mk_fvar(5, tv0);
        let vt = a.mk_fvar(6, l0);
        let fr_c = a.mk_const(C_FOLD_REL, vec![tv0, tv1]);
        let nil0 = mk_nil(&mut a, tv0);
        let hyp = mk_app_many(&mut a, fr_c, &[vb, vf, nil0, vv]);

        let l_eq_n = a.mk_eq_typed(l0, vl, nil0);
        let y_eq_b = a.mk_eq_typed(tv1, vy, vb);
        let r_body = mk_c_imp(&mut a, l_eq_n, y_eq_b);
        let r_lam_y = mk_lam(&mut a, 4, tv1, r_body);
        let r_rel = mk_lam(&mut a, 3, l0, r_lam_y);
        let unf_schema = mk_fold_rel_unf_schema(&mut a);

        let mut tp = TheoryProof::new(&mut a);
        let a_h = tp.assume(hyp);
        let unf_r = tp.ref_thm_concl(nl.fold_rel_unfold, unf_schema);
        let unf = tp.inst_term(unf_r, vec![(0, tv1, vb), (1, fty, vf), (2, l0, nil0), (3, tv1, vv)]);
        let all_r = tp.eq_mp(unf, a_h);
        let inst_r = tp.forall_elim(&l, all_r, r_rel);

        let beta_r = |tp: &mut TheoryProof<'_>, arg_l: TermId, arg_y: TermId| -> Step {
            let b1 = tp.beta(r_rel, arg_l);
            let (_, _, mid) = tp.arena().dest_eq(b1.concl).expect("b1");
            let r_y = tp.refl(arg_y);
            let c1 = tp.mk_comb(b1, r_y);
            let b2 = tp.beta(mid, arg_y);
            tp.trans(c1, b2)
        };

        let nil_eq_nil = tp.arena_mut().mk_eq_typed(l0, nil0, nil0);
        let b_eq_b = tp.refl(vb);
        let base_red = tp.disch(&l, nil_eq_nil, b_eq_b);
        let br_nil = beta_r(&mut tp, nil0, vb);
        let base = tp.eq_mp_rev(br_nil, base_red);

        let c_et = mk_cons(tp.arena_mut(), tv0, ve, vt);
        let fey = mk_app2(tp.arena_mut(), vf, ve, vy);
        let c_eq_nil = tp.arena_mut().mk_eq_typed(l0, c_et, nil0);
        let a_cn = tp.assume(c_eq_nil);
        let neq = list_cons_neq_nil_step(&mut tp, &nl, tv0, ve, vt);
        let f_th = tp.not_elim(&l, neq, a_cn);
        let fey_eq_b = tp.arena_mut().mk_eq_typed(tv1, fey, vb);
        let fe_th = tp.false_elim(&l, f_th, fey_eq_b);
        let step_body = tp.disch(&l, c_eq_nil, fe_th);
        let br_step = beta_r(&mut tp, c_et, fey);
        let r_cet_fey = tp.eq_mp_rev(br_step, step_body);
        let r_ty_tm = mk_app2(tp.arena_mut(), r_rel, vt, vy);
        let step_imp = tp.disch(&l, r_ty_tm, r_cet_fey);
        let all_y = tp.forall_intro(&l, 4, tv1, step_imp);
        let all_t = tp.forall_intro(&l, 6, l0, all_y);
        let all_e = tp.forall_intro(&l, 5, tv0, all_t);

        let t1 = tp.mp(&l, inst_r, base);
        let r_nil_v = tp.mp(&l, t1, all_e);
        let br_fin = beta_r(&mut tp, nil0, vv);
        let imp_vb = tp.eq_mp(br_fin, r_nil_v);
        let r_nil = tp.refl(nil0);
        let v_eq_b = tp.mp(&l, imp_vb, r_nil);
        let _ = tp.disch(&l, hyp, v_eq_b);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    nl.fold_rel_cons_inv = {
        let mut a = TheoryArena::new();
        register_nat_list_sigs(&mut a);
        let tv0 = a.ty_var(0);
        let tv1 = a.ty_var(1);
        let l0 = ty_list(&mut a, tv0);
        let fty = {
            let bb = a.ty_fun(tv1, tv1);
            a.ty_fun(tv0, bb)
        };
        let vb = a.mk_fvar(0, tv1);
        let vf = a.mk_fvar(1, fty);
        let ve = a.mk_fvar(2, tv0);
        let vt = a.mk_fvar(3, l0);
        let vv = a.mk_fvar(4, tv1);

        let vl = a.mk_fvar(10, l0);
        let vw = a.mk_fvar(11, tv1);
        let ve1 = a.mk_fvar(12, tv0);
        let vt1 = a.mk_fvar(13, l0);
        let vy1 = a.mk_fvar(14, tv1);

        let fr_c = a.mk_const(C_FOLD_REL, vec![tv0, tv1]);
        let nil0 = mk_nil(&mut a, tv0);
        let c_et = mk_cons(&mut a, tv0, ve, vt);
        let hyp = mk_app_many(&mut a, fr_c, &[vb, vf, c_et, vv]);

        let l_eq_n = a.mk_eq_typed(l0, vl, nil0);
        let w_eq_b = a.mk_eq_typed(tv1, vw, vb);
        let d_nil = mk_c_and(&mut a, l_eq_n, w_eq_b);

        let c_e1t1 = mk_cons(&mut a, tv0, ve1, vt1);
        let l_eq_c = a.mk_eq_typed(l0, vl, c_e1t1);
        let fr_t1y1 = mk_app_many(&mut a, fr_c, &[vb, vf, vt1, vy1]);
        let fe1y1 = mk_app2(&mut a, vf, ve1, vy1);
        let w_eq_f = a.mk_eq_typed(tv1, vw, fe1y1);
        let inner_and = mk_c_and(&mut a, fr_t1y1, w_eq_f);
        let d_cons_body = mk_c_and(&mut a, l_eq_c, inner_and);
        let ex_y1 = mk_c_exists(&mut a, 14, tv1, d_cons_body);
        let ex_t1 = mk_c_exists(&mut a, 13, l0, ex_y1);
        let d_cons = mk_c_exists(&mut a, 12, tv0, ex_t1);
        let or_body = mk_c_or(&mut a, d_nil, d_cons);
        let r_lam_w = mk_lam(&mut a, 11, tv1, or_body);
        let r_rel = mk_lam(&mut a, 10, l0, r_lam_w);

        let unf_schema = mk_fold_rel_unf_schema(&mut a);
        let fr_nil_concl = mk_app_many(&mut a, fr_c, &[vb, vf, nil0, vb]);
        let fr_cons_schema = {
            let e0 = a.mk_fvar(2, tv0);
            let t0 = a.mk_fvar(3, l0);
            let y0 = a.mk_fvar(4, tv1);
            let h1 = mk_app_many(&mut a, fr_c, &[vb, vf, t0, y0]);
            let c0 = mk_cons(&mut a, tv0, e0, t0);
            let f0 = mk_app2(&mut a, vf, e0, y0);
            let h2 = mk_app_many(&mut a, fr_c, &[vb, vf, c0, f0]);
            mk_c_imp(&mut a, h1, h2)
        };

        let mut tp = TheoryProof::new(&mut a);
        let beta_r = |tp: &mut TheoryProof<'_>, arg_l: TermId, arg_w: TermId| -> Step {
            let b1 = tp.beta(r_rel, arg_l);
            let (_, _, mid) = tp.arena().dest_eq(b1.concl).expect("b1");
            let rw = tp.refl(arg_w);
            let c1 = tp.mk_comb(b1, rw);
            let b2 = tp.beta(mid, arg_w);
            tp.trans(c1, b2)
        };

        let a_h = tp.assume(hyp);
        let unf_r = tp.ref_thm_concl(nl.fold_rel_unfold, unf_schema);
        let unf = tp.inst_term(unf_r, vec![(0, tv1, vb), (1, fty, vf), (2, l0, c_et), (3, tv1, vv)]);
        let all_r_h = tp.eq_mp(unf, a_h);
        let inst_r = tp.forall_elim(&l, all_r_h, r_rel);

        let b_r_nil = beta_r(&mut tp, nil0, vb);
        let (_, _, rhs_nil_or) = tp.arena().dest_eq(b_r_nil.concl).expect("rhs_nil_or");
        let (_, d_cons_nil) = dest_binop_const(tp.arena(), rhs_nil_or, C_OR).expect("or");
        let r_nil0 = tp.refl(nil0);
        let r_vb = tp.refl(vb);
        let base_l = tp.conj(&l, r_nil0, r_vb);
        let base_or = tp.or_intro_l(&l, base_l, d_cons_nil);
        let base = tp.eq_mp_rev(b_r_nil, base_or);

        let ve0 = tp.arena_mut().mk_fvar(20, tv0);
        let vt0 = tp.arena_mut().mk_fvar(21, l0);
        let vy0 = tp.arena_mut().mk_fvar(22, tv1);
        let r_t0_y0 = mk_app2(tp.arena_mut(), r_rel, vt0, vy0);
        let a_rty = tp.assume(r_t0_y0);
        let br_t0 = beta_r(&mut tp, vt0, vy0);
        let or_t0y0 = tp.eq_mp(br_t0, a_rty);
        let (dn_t0, dc_t0) = dest_binop_const(tp.arena(), or_t0y0.concl, C_OR).expect("or_t0");

        let a_dn = tp.assume(dn_t0);
        let t0_eq_n = tp.conj_l(&l, a_dn);
        let y0_eq_b = tp.conj_r(&l, a_dn);
        let fnil = tp.ref_thm_concl(nl.fold_rel_nil, fr_nil_concl);
        let fr_c_bf = mk_app2(tp.arena_mut(), fr_c, vb, vf);
        let t0_eq_n_s = tp.sym(t0_eq_n);
        let y0_eq_b_s = tp.sym(y0_eq_b);
        let eq_fr1 = tp.app2_eq(fr_c_bf, t0_eq_n_s, y0_eq_b_s);
        let fr_from_dn = tp.eq_mp(eq_fr1, fnil);
        let imp_dn = tp.disch(&l, dn_t0, fr_from_dn);

        let a_dc = tp.assume(dc_t0);
        let (_, ex_e_pred) = dest_quant_const(tp.arena(), dc_t0, C_EXISTS).expect("ex_e");
        let b_e1 = tp.beta(ex_e_pred, ve1);
        let (_, _, ex_t_tm) = tp.arena().dest_eq(b_e1.concl).expect("ex_t");
        let (_, ex_t_pred) = dest_quant_const(tp.arena(), ex_t_tm, C_EXISTS).expect("ex_t_pred");
        let b_t1 = tp.beta(ex_t_pred, vt1);
        let (_, _, ex_y_tm) = tp.arena().dest_eq(b_t1.concl).expect("ex_y");
        let (_, ex_y_pred) = dest_quant_const(tp.arena(), ex_y_tm, C_EXISTS).expect("ex_y_pred");
        let b_y1 = tp.beta(ex_y_pred, vy1);
        let (_, _, body_1_tm) = tp.arena().dest_eq(b_y1.concl).expect("body_1");
        let a_b1 = tp.assume(body_1_tm);
        let t0_eq_c = tp.conj_l(&l, a_b1);
        let rest_1 = tp.conj_r(&l, a_b1);
        let fr_t1y1_th = tp.conj_l(&l, rest_1);
        let y0_eq_f = tp.conj_r(&l, rest_1);
        let fc_r = tp.ref_thm_concl(nl.fold_rel_cons, fr_cons_schema);
        let fc_i = tp.inst_term(fc_r, vec![(2, tv0, ve1), (3, l0, vt1), (4, tv1, vy1)]);
        let fr_c_e1t1 = tp.mp(&l, fc_i, fr_t1y1_th);
        let t0_eq_c_s = tp.sym(t0_eq_c);
        let y0_eq_f_s = tp.sym(y0_eq_f);
        let eq_fr2 = tp.app2_eq(fr_c_bf, t0_eq_c_s, y0_eq_f_s);
        let fr_from_b1 = tp.eq_mp(eq_fr2, fr_c_e1t1);
        let a_ex_y = tp.assume(ex_y_tm);
        let fr_ex_y = tp.exists_elim(&l, a_ex_y, 14, tv1, fr_from_b1);
        let a_ex_t = tp.assume(ex_t_tm);
        let fr_ex_t = tp.exists_elim(&l, a_ex_t, 13, l0, fr_ex_y);
        let fr_from_dc = tp.exists_elim(&l, a_dc, 12, tv0, fr_ex_t);
        let imp_dc = tp.disch(&l, dc_t0, fr_from_dc);

        let th_fr_t0y0 = tp.or_elim(&l, or_t0y0, imp_dn, imp_dc);

        let c_e0t0 = mk_cons(tp.arena_mut(), tv0, ve0, vt0);
        let fe0y0 = mk_app2(tp.arena_mut(), vf, ve0, vy0);
        let b_r_step = beta_r(&mut tp, c_e0t0, fe0y0);
        let (_, _, or_step_tm) = tp.arena().dest_eq(b_r_step.concl).expect("or_step");
        let (dn_step, dc_step) = dest_binop_const(tp.arena(), or_step_tm, C_OR).expect("or_step_parts");
        let (_, pe_s) = dest_quant_const(tp.arena(), dc_step, C_EXISTS).expect("pe_s");
        let be_s = tp.beta(pe_s, ve0);
        let (_, _, ex_t_s) = tp.arena().dest_eq(be_s.concl).expect("ex_t_s");
        let (_, pt_s) = dest_quant_const(tp.arena(), ex_t_s, C_EXISTS).expect("pt_s");
        let bt_s = tp.beta(pt_s, vt0);
        let (_, _, ex_y_s) = tp.arena().dest_eq(bt_s.concl).expect("ex_y_s");
        let (_, py_s) = dest_quant_const(tp.arena(), ex_y_s, C_EXISTS).expect("py_s");
        let r_c_e0t0 = tp.refl(c_e0t0);
        let r_fe0y0 = tp.refl(fe0y0);
        let w_inner = tp.conj(&l, th_fr_t0y0, r_fe0y0);
        let w_body = tp.conj(&l, r_c_e0t0, w_inner);
        let e_y_s = tp.exists_intro(&l, tv1, py_s, vy0, w_body);
        let e_t_s = tp.exists_intro(&l, l0, pt_s, vt0, e_y_s);
        let e_e_s = tp.exists_intro(&l, tv0, pe_s, ve0, e_t_s);
        let r_step_or = tp.or_intro_r(&l, dn_step, e_e_s);
        let r_step_concl = tp.eq_mp_rev(b_r_step, r_step_or);
        let step_imp = tp.disch(&l, r_t0_y0, r_step_concl);
        let st_y = tp.forall_intro(&l, 22, tv1, step_imp);
        let st_t = tp.forall_intro(&l, 21, l0, st_y);
        let all_step = tp.forall_intro(&l, 20, tv0, st_t);

        let r1 = tp.mp(&l, inst_r, base);
        let r_cet_v = tp.mp(&l, r1, all_step);
        let br_fin = beta_r(&mut tp, c_et, vv);
        let or_final = tp.eq_mp(br_fin, r_cet_v);
        let (dn_fin, dc_fin) = dest_binop_const(tp.arena(), or_final.concl, C_OR).expect("or_fin");

        let vy_g = tp.arena_mut().mk_fvar(30, tv1);
        let fr_t_yg = mk_app_many(tp.arena_mut(), fr_c, &[vb, vf, vt, vy_g]);
        let fe_yg = mk_app2(tp.arena_mut(), vf, ve, vy_g);
        let v_eq_feyg = tp.arena_mut().mk_eq_typed(tv1, vv, fe_yg);
        let goal_body = mk_c_and(tp.arena_mut(), fr_t_yg, v_eq_feyg);
        let goal_pred = mk_lam(tp.arena_mut(), 30, tv1, goal_body);
        let goal = mk_c_exists_pred(tp.arena_mut(), tv1, goal_pred);

        let a_dn_fin = tp.assume(dn_fin);
        let cet_eq_n = tp.conj_l(&l, a_dn_fin);
        let neq_cet = list_cons_neq_nil_step(&mut tp, &nl, tv0, ve, vt);
        let f_cet = tp.not_elim(&l, neq_cet, cet_eq_n);
        let g_from_f = tp.false_elim(&l, f_cet, goal);
        let imp_fin_l = tp.disch(&l, dn_fin, g_from_f);

        let a_dc_fin = tp.assume(dc_fin);
        let (_, pe_f) = dest_quant_const(tp.arena(), dc_fin, C_EXISTS).expect("pe_f");
        let be_f = tp.beta(pe_f, ve1);
        let (_, _, ex_t_f) = tp.arena().dest_eq(be_f.concl).expect("ex_t_f");
        let (_, pt_f) = dest_quant_const(tp.arena(), ex_t_f, C_EXISTS).expect("pt_f");
        let bt_f = tp.beta(pt_f, vt1);
        let (_, _, ex_y_f) = tp.arena().dest_eq(bt_f.concl).expect("ex_y_f");
        let (_, py_f) = dest_quant_const(tp.arena(), ex_y_f, C_EXISTS).expect("py_f");
        let by_f = tp.beta(py_f, vy1);
        let (_, _, bf_tm) = tp.arena().dest_eq(by_f.concl).expect("bf_tm");
        let a_bf = tp.assume(bf_tm);
        let eq_cons = tp.conj_l(&l, a_bf);
        let rest_f = tp.conj_r(&l, a_bf);
        let fr_t1y1_f = tp.conj_l(&l, rest_f);
        let v_eq_f1 = tp.conj_r(&l, rest_f);
        let et_eqs = list_cons_inj_step(&mut tp, &nl, tv0, eq_cons);
        let e_eq_e1 = tp.conj_l(&l, et_eqs);
        let t_eq_t1 = tp.conj_r(&l, et_eqs);
        let t_eq_t1_s = tp.sym(t_eq_t1);
        let r_vy1 = tp.refl(vy1);
        let eq_fr_ty1 = tp.app2_eq(fr_c_bf, t_eq_t1_s, r_vy1);
        let fr_ty1 = tp.eq_mp(eq_fr_ty1, fr_t1y1_f);
        let e_eq_e1_s = tp.sym(e_eq_e1);
        let fe1_eq_fe = tp.app2_eq(vf, e_eq_e1_s, r_vy1);
        let v_eq_fe = tp.trans(v_eq_f1, fe1_eq_fe);
        let g_conj = tp.conj(&l, fr_ty1, v_eq_fe);
        let g_inner = tp.exists_intro(&l, tv1, goal_pred, vy1, g_conj);
        let a_ex_y_f = tp.assume(ex_y_f);
        let g_y = tp.exists_elim(&l, a_ex_y_f, 14, tv1, g_inner);
        let a_ex_t_f = tp.assume(ex_t_f);
        let g_t = tp.exists_elim(&l, a_ex_t_f, 13, l0, g_y);
        let g_r = tp.exists_elim(&l, a_dc_fin, 12, tv0, g_t);
        let imp_fin_r = tp.disch(&l, dc_fin, g_r);

        let th_goal = tp.or_elim(&l, or_final, imp_fin_l, imp_fin_r);
        let _ = tp.disch(&l, hyp, th_goal);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    nl.fold_rel_uniq = {
        let mut a = TheoryArena::new();
        register_nat_list_sigs(&mut a);
        let tv0 = a.ty_var(0);
        let tv1 = a.ty_var(1);
        let l0 = ty_list(&mut a, tv0);
        let fty = {
            let bb = a.ty_fun(tv1, tv1);
            a.ty_fun(tv0, bb)
        };
        let vb = a.mk_fvar(0, tv1);
        let vf = a.mk_fvar(1, fty);
        let vl = a.mk_fvar(2, l0);
        let vv1 = a.mk_fvar(3, tv1);
        let vv2 = a.mk_fvar(4, tv1);
        let ve = a.mk_fvar(5, tv0);
        let vt = a.mk_fvar(6, l0);
        let fr_c = a.mk_const(C_FOLD_REL, vec![tv0, tv1]);
        let nil0 = mk_nil(&mut a, tv0);

        let fr_l_1 = mk_app_many(&mut a, fr_c, &[vb, vf, vl, vv1]);
        let fr_l_2 = mk_app_many(&mut a, fr_c, &[vb, vf, vl, vv2]);
        let v1_eq_v2 = a.mk_eq_typed(tv1, vv1, vv2);
        let i2 = mk_c_imp(&mut a, fr_l_2, v1_eq_v2);
        let i1 = mk_c_imp(&mut a, fr_l_1, i2);
        let a_v2 = mk_c_forall(&mut a, 4, tv1, i1);
        let pred_body = mk_c_forall(&mut a, 3, tv1, a_v2);
        let pred_l = mk_lam(&mut a, 2, l0, pred_body);

        let nil_inv_schema = {
            let v = a.mk_fvar(2, tv1);
            let h1 = mk_app_many(&mut a, fr_c, &[vb, vf, nil0, v]);
            let eq = a.mk_eq_typed(tv1, v, vb);
            mk_c_imp(&mut a, h1, eq)
        };
        let cons_inv_schema = {
            let e0 = a.mk_fvar(2, tv0);
            let t0 = a.mk_fvar(3, l0);
            let v0 = a.mk_fvar(4, tv1);
            let y0 = a.mk_fvar(30, tv1);
            let c0 = mk_cons(&mut a, tv0, e0, t0);
            let h1 = mk_app_many(&mut a, fr_c, &[vb, vf, c0, v0]);
            let fr_t0y0 = mk_app_many(&mut a, fr_c, &[vb, vf, t0, y0]);
            let fe0y0 = mk_app2(&mut a, vf, e0, y0);
            let veq = a.mk_eq_typed(tv1, v0, fe0y0);
            let both = mk_c_and(&mut a, fr_t0y0, veq);
            let ex = mk_c_exists(&mut a, 30, tv1, both);
            mk_c_imp(&mut a, h1, ex)
        };

        let mut tp = TheoryProof::new(&mut a);
        let ni_r = tp.ref_thm_concl(nl.fold_rel_nil_inv, nil_inv_schema);
        let ci_r = tp.ref_thm_concl(nl.fold_rel_cons_inv, cons_inv_schema);

        let h1_n = mk_app_many(tp.arena_mut(), fr_c, &[vb, vf, nil0, vv1]);
        let h2_n = mk_app_many(tp.arena_mut(), fr_c, &[vb, vf, nil0, vv2]);
        let ni1 = tp.inst_term(ni_r, vec![(2, tv1, vv1)]);
        let a_h1_n = tp.assume(h1_n);
        let v1_b = tp.mp(&l, ni1, a_h1_n);
        let ni2 = tp.inst_term(ni_r, vec![(2, tv1, vv2)]);
        let a_h2_n = tp.assume(h2_n);
        let v2_b = tp.mp(&l, ni2, a_h2_n);
        let v2_b_s = tp.sym(v2_b);
        let v1_v2_n = tp.trans(v1_b, v2_b_s);
        let d_n2 = tp.disch(&l, h2_n, v1_v2_n);
        let d_n1 = tp.disch(&l, h1_n, d_n2);
        let av2_n = tp.forall_intro(&l, 4, tv1, d_n1);
        let base_body = tp.forall_intro(&l, 3, tv1, av2_n);
        let b_pnil = tp.beta(pred_l, nil0);
        let p_nil = tp.eq_mp_rev(b_pnil, base_body);

        let pt_app = tp.arena_mut().mk_app(pred_l, vt);
        let a_pt = tp.assume(pt_app);
        let b_pt = tp.beta(pred_l, vt);
        let ih = tp.eq_mp(b_pt, a_pt);

        let c_et = mk_cons(tp.arena_mut(), tv0, ve, vt);
        let h1_c = mk_app_many(tp.arena_mut(), fr_c, &[vb, vf, c_et, vv1]);
        let h2_c = mk_app_many(tp.arena_mut(), fr_c, &[vb, vf, c_et, vv2]);
        let ci1 = tp.inst_term(ci_r, vec![(2, tv0, ve), (3, l0, vt), (4, tv1, vv1)]);
        let a_h1_c = tp.assume(h1_c);
        let ex1 = tp.mp(&l, ci1, a_h1_c);
        let ci2 = tp.inst_term(ci_r, vec![(2, tv0, ve), (3, l0, vt), (4, tv1, vv2)]);
        let a_h2_c = tp.assume(h2_c);
        let ex2 = tp.mp(&l, ci2, a_h2_c);

        let vy1 = tp.arena_mut().mk_fvar(40, tv1);
        let vy2 = tp.arena_mut().mk_fvar(41, tv1);
        let fr_t_y1 = mk_app_many(tp.arena_mut(), fr_c, &[vb, vf, vt, vy1]);
        let fe_y1 = mk_app2(tp.arena_mut(), vf, ve, vy1);
        let v1_eq_fey1 = tp.arena_mut().mk_eq_typed(tv1, vv1, fe_y1);
        let b1_tm = mk_c_and(tp.arena_mut(), fr_t_y1, v1_eq_fey1);

        let fr_t_y2 = mk_app_many(tp.arena_mut(), fr_c, &[vb, vf, vt, vy2]);
        let fe_y2 = mk_app2(tp.arena_mut(), vf, ve, vy2);
        let v2_eq_fey2 = tp.arena_mut().mk_eq_typed(tv1, vv2, fe_y2);
        let b2_tm = mk_c_and(tp.arena_mut(), fr_t_y2, v2_eq_fey2);

        let a_b1 = tp.assume(b1_tm);
        let a_b2 = tp.assume(b2_tm);
        let ih_1 = tp.forall_elim(&l, ih, vy1);
        let ih_2 = tp.forall_elim(&l, ih_1, vy2);
        let fr1 = tp.conj_l(&l, a_b1);
        let fr2 = tp.conj_l(&l, a_b2);
        let ih_3 = tp.mp(&l, ih_2, fr1);
        let y1_eq_y2 = tp.mp(&l, ih_3, fr2);
        let vf_ve = tp.arena_mut().mk_app(vf, ve);
        let fe_y = tp.app_eq(vf_ve, y1_eq_y2);
        let v1_f1 = tp.conj_r(&l, a_b1);
        let v2_f2 = tp.conj_r(&l, a_b2);
        let v2_f2_s = tp.sym(v2_f2);
        let t_v = tp.trans(v1_f1, fe_y);
        let v1_eq_v2_inner = tp.trans(t_v, v2_f2_s);
        let v1_eq_v2_2 = tp.exists_elim(&l, ex2, 41, tv1, v1_eq_v2_inner);
        let v1_eq_v2 = tp.exists_elim(&l, ex1, 40, tv1, v1_eq_v2_2);

        let d_c2 = tp.disch(&l, h2_c, v1_eq_v2);
        let d_c1 = tp.disch(&l, h1_c, d_c2);
        let av2_c = tp.forall_intro(&l, 4, tv1, d_c1);
        let step_concl = tp.forall_intro(&l, 3, tv1, av2_c);
        let b_pcet = tp.beta(pred_l, c_et);
        let p_cet = tp.eq_mp_rev(b_pcet, step_concl);
        let imp_pt = tp.disch(&l, pt_app, p_cet);
        let all_t_st = tp.forall_intro(&l, 6, l0, imp_pt);
        let all_step = tp.forall_intro(&l, 5, tv0, all_t_st);

        let _ = list_induction_step(&mut tp, &nl, tv0, pred_l, p_nil, all_step);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    nl.list_fold_def = admit_or_reuse_def_const(core, C_LIST_FOLD, 2, register_nat_list_sigs, mk_list_fold_rhs)?;
    nl.list_fold_unfold = admit_unfold_eq(
        core,
        C_LIST_FOLD,
        2,
        nl.list_fold_def,
        |a| {
            let tv0 = a.ty_var(0);
            let tv1 = a.ty_var(1);
            let l0 = ty_list(a, tv0);
            let fty = {
                let bb = a.ty_fun(tv1, tv1);
                a.ty_fun(tv0, bb)
            };
            vec![tv1, fty, l0]
        },
        register_nat_list_sigs,
        mk_list_fold_rhs,
    )?;

    nl.list_fold_nil = {
        let mut a = TheoryArena::new();
        register_nat_list_sigs(&mut a);
        let tv0 = a.ty_var(0);
        let tv1 = a.ty_var(1);
        let l0 = ty_list(&mut a, tv0);
        let fty = {
            let bb = a.ty_fun(tv1, tv1);
            a.ty_fun(tv0, bb)
        };
        let vb = a.mk_fvar(0, tv1);
        let vf = a.mk_fvar(1, fty);
        let nil0 = mk_nil(&mut a, tv0);
        let fr_c = a.mk_const(C_FOLD_REL, vec![tv0, tv1]);
        let lf_unf_schema = {
            let vl = a.mk_fvar(2, l0);
            let vv = a.mk_fvar(3, tv1);
            let fr_lv = mk_app_many(&mut a, fr_c, &[vb, vf, vl, vv]);
            let pred = mk_lam(&mut a, 3, tv1, fr_lv);
            let ch = a.mk_const(CONST_CHOICE, vec![tv1]);
            let lhs = mk_list_fold(&mut a, tv0, tv1, vb, vf, vl);
            let rhs = a.mk_app(ch, pred);
            a.mk_eq_typed(tv1, lhs, rhs)
        };
        let fr_nil_concl = mk_app_many(&mut a, fr_c, &[vb, vf, nil0, vb]);
        let nil_inv_schema = {
            let v = a.mk_fvar(2, tv1);
            let h1 = mk_app_many(&mut a, fr_c, &[vb, vf, nil0, v]);
            let eq = a.mk_eq_typed(tv1, v, vb);
            mk_c_imp(&mut a, h1, eq)
        };

        let mut tp = TheoryProof::new(&mut a);
        let lfu_r = tp.ref_thm_concl(nl.list_fold_unfold, lf_unf_schema);
        let lfu = tp.inst_term(lfu_r, vec![(2, l0, nil0)]);
        let (_, _, ch_pred) = tp.arena().dest_eq(lfu.concl).expect("lfu");
        let (_, pred) = dest_app(tp.arena(), ch_pred).expect("pred");
        let fnil = tp.ref_thm_concl(nl.fold_rel_nil, fr_nil_concl);
        let b_pb = tp.beta(pred, vb);
        let pb = tp.eq_mp_rev(b_pb, fnil);
        let ch_i = tp.choice_inst(&l, tv1, pred, vb);
        let p_ch = tp.mp(&l, ch_i, pb);
        let b_ch = tp.beta(pred, ch_pred);
        let fr_ch = tp.eq_mp(b_ch, p_ch);
        let ni_r = tp.ref_thm_concl(nl.fold_rel_nil_inv, nil_inv_schema);
        let ni_i = tp.inst_term(ni_r, vec![(2, tv1, ch_pred)]);
        let ch_eq_b = tp.mp(&l, ni_i, fr_ch);
        let _ = tp.trans(lfu, ch_eq_b);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    nl.list_fold_cons = {
        let mut a = TheoryArena::new();
        register_nat_list_sigs(&mut a);
        let tv0 = a.ty_var(0);
        let tv1 = a.ty_var(1);
        let l0 = ty_list(&mut a, tv0);
        let fty = {
            let bb = a.ty_fun(tv1, tv1);
            a.ty_fun(tv0, bb)
        };
        let vb = a.mk_fvar(0, tv1);
        let vf = a.mk_fvar(1, fty);
        let ve = a.mk_fvar(2, tv0);
        let vt = a.mk_fvar(3, l0);
        let fr_c = a.mk_const(C_FOLD_REL, vec![tv0, tv1]);
        let c_et = mk_cons(&mut a, tv0, ve, vt);
        let lf_t = mk_list_fold(&mut a, tv0, tv1, vb, vf, vt);
        let lf_cet = mk_list_fold(&mut a, tv0, tv1, vb, vf, c_et);

        let lf_unf_schema = {
            let vl = a.mk_fvar(2, l0);
            let vv = a.mk_fvar(3, tv1);
            let fr_lv = mk_app_many(&mut a, fr_c, &[vb, vf, vl, vv]);
            let pred = mk_lam(&mut a, 3, tv1, fr_lv);
            let ch = a.mk_const(CONST_CHOICE, vec![tv1]);
            let lhs = mk_list_fold(&mut a, tv0, tv1, vb, vf, vl);
            let rhs = a.mk_app(ch, pred);
            a.mk_eq_typed(tv1, lhs, rhs)
        };
        let ex_schema = {
            let vl = a.mk_fvar(2, l0);
            let vv = a.mk_fvar(3, tv1);
            let fr_lv = mk_app_many(&mut a, fr_c, &[vb, vf, vl, vv]);
            let ex = mk_c_exists(&mut a, 3, tv1, fr_lv);
            mk_c_forall(&mut a, 2, l0, ex)
        };
        let fc_schema = {
            let e0 = a.mk_fvar(2, tv0);
            let t0 = a.mk_fvar(3, l0);
            let y0 = a.mk_fvar(4, tv1);
            let h1 = mk_app_many(&mut a, fr_c, &[vb, vf, t0, y0]);
            let c0 = mk_cons(&mut a, tv0, e0, t0);
            let f0 = mk_app2(&mut a, vf, e0, y0);
            let h2 = mk_app_many(&mut a, fr_c, &[vb, vf, c0, f0]);
            mk_c_imp(&mut a, h1, h2)
        };
        let uniq_schema = {
            let vl = a.mk_fvar(2, l0);
            let v1 = a.mk_fvar(3, tv1);
            let v2 = a.mk_fvar(4, tv1);
            let h1 = mk_app_many(&mut a, fr_c, &[vb, vf, vl, v1]);
            let h2 = mk_app_many(&mut a, fr_c, &[vb, vf, vl, v2]);
            let eq = a.mk_eq_typed(tv1, v1, v2);
            let i2 = mk_c_imp(&mut a, h2, eq);
            let i1 = mk_c_imp(&mut a, h1, i2);
            let a2 = mk_c_forall(&mut a, 4, tv1, i1);
            let a1 = mk_c_forall(&mut a, 3, tv1, a2);
            mk_c_forall(&mut a, 2, l0, a1)
        };

        let mut tp = TheoryProof::new(&mut a);
        let lfu_r = tp.ref_thm_concl(nl.list_fold_unfold, lf_unf_schema);
        let lfu_t = tp.inst_term(lfu_r, vec![(2, l0, vt)]);
        let (_, _, ch_t) = tp.arena().dest_eq(lfu_t.concl).expect("ch_t");
        let (_, pred_t) = dest_app(tp.arena(), ch_t).expect("pred_t");

        let ex_all = tp.ref_thm_concl(nl.fold_rel_ex, ex_schema);
        let ex_t = tp.forall_elim(&l, ex_all, vt);
        let vy = tp.arena_mut().mk_fvar(20, tv1);
        let fr_ty_tm = mk_app_many(tp.arena_mut(), fr_c, &[vb, vf, vt, vy]);
        let a_fr_ty = tp.assume(fr_ty_tm);
        let b_py = tp.beta(pred_t, vy);
        let p_y = tp.eq_mp_rev(b_py, a_fr_ty);
        let ch_i = tp.choice_inst(&l, tv1, pred_t, vy);
        let p_cht = tp.mp(&l, ch_i, p_y);
        let b_cht = tp.beta(pred_t, ch_t);
        let fr_cht = tp.eq_mp(b_cht, p_cht);
        let fr_cht_closed = tp.exists_elim(&l, ex_t, 20, tv1, fr_cht);
        let fr_bf_t = mk_app3(tp.arena_mut(), fr_c, vb, vf, vt);
        let lfu_t_s = tp.sym(lfu_t);
        let eq_fr_t = tp.app_eq(fr_bf_t, lfu_t_s);
        let fr_lft = tp.eq_mp(eq_fr_t, fr_cht_closed);

        let fc_r = tp.ref_thm_concl(nl.fold_rel_cons, fc_schema);
        let fc_i = tp.inst_term(fc_r, vec![(2, tv0, ve), (3, l0, vt), (4, tv1, lf_t)]);
        let fr_rhs = tp.mp(&l, fc_i, fr_lft);

        let lfu_c = tp.inst_term(lfu_r, vec![(2, l0, c_et)]);
        let (_, _, ch_c) = tp.arena().dest_eq(lfu_c.concl).expect("ch_c");
        let (_, pred_c) = dest_app(tp.arena(), ch_c).expect("pred_c");
        let fe_lft = mk_app2(tp.arena_mut(), vf, ve, lf_t);
        let b_pcw = tp.beta(pred_c, fe_lft);
        let pc_w = tp.eq_mp_rev(b_pcw, fr_rhs);
        let ch_ic = tp.choice_inst(&l, tv1, pred_c, fe_lft);
        let p_chc = tp.mp(&l, ch_ic, pc_w);
        let b_chc = tp.beta(pred_c, ch_c);
        let fr_chc = tp.eq_mp(b_chc, p_chc);
        let fr_bf_c = mk_app3(tp.arena_mut(), fr_c, vb, vf, c_et);
        let lfu_c_s = tp.sym(lfu_c);
        let eq_fr_c = tp.app_eq(fr_bf_c, lfu_c_s);
        let fr_lhs = tp.eq_mp(eq_fr_c, fr_chc);

        let uniq_all = tp.ref_thm_concl(nl.fold_rel_uniq, uniq_schema);
        let u1 = tp.forall_elim(&l, uniq_all, c_et);
        let u2 = tp.forall_elim(&l, u1, lf_cet);
        let u3 = tp.forall_elim(&l, u2, fe_lft);
        let u4 = tp.mp(&l, u3, fr_lhs);
        let _ = tp.mp(&l, u4, fr_rhs);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    nl.append_def = admit_or_reuse_def_const(core, C_APPEND, 1, register_nat_list_sigs, mk_append_rhs)?;
    nl.append_unfold = admit_unfold_eq(
        core,
        C_APPEND,
        1,
        nl.append_def,
        |a| {
            let tv0 = a.ty_var(0);
            let l0 = ty_list(a, tv0);
            vec![l0, l0]
        },
        register_nat_list_sigs,
        mk_append_rhs,
    )?;

    nl.append_nil = {
        let mut a = TheoryArena::new();
        register_nat_list_sigs(&mut a);
        let tv0 = a.ty_var(0);
        let l0 = ty_list(&mut a, tv0);
        let vys = a.mk_fvar(0, l0);
        let nil0 = mk_nil(&mut a, tv0);
        let cons_c = a.mk_const(C_CONS, vec![tv0]);
        let app_unf_schema = {
            let xs = a.mk_fvar(0, l0);
            let ys = a.mk_fvar(1, l0);
            let lhs = mk_append(&mut a, tv0, xs, ys);
            let rhs = mk_list_fold(&mut a, tv0, l0, ys, cons_c, xs);
            a.mk_eq_typed(l0, lhs, rhs)
        };
        let mut tp = TheoryProof::new(&mut a);
        let au_r = tp.ref_thm_concl(nl.append_unfold, app_unf_schema);
        let au = tp.inst_term(au_r, vec![(0, l0, nil0), (1, l0, vys)]);
        let fnil = list_fold_nil_step(&mut tp, &nl, tv0, l0, vys, cons_c);
        let _ = tp.trans(au, fnil);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    nl.append_cons = {
        let mut a = TheoryArena::new();
        register_nat_list_sigs(&mut a);
        let tv0 = a.ty_var(0);
        let l0 = ty_list(&mut a, tv0);
        let ve = a.mk_fvar(0, tv0);
        let vxs = a.mk_fvar(1, l0);
        let vys = a.mk_fvar(2, l0);
        let c_ex = mk_cons(&mut a, tv0, ve, vxs);
        let cons_c = a.mk_const(C_CONS, vec![tv0]);
        let app_unf_schema = {
            let xs = a.mk_fvar(0, l0);
            let ys = a.mk_fvar(1, l0);
            let lhs = mk_append(&mut a, tv0, xs, ys);
            let rhs = mk_list_fold(&mut a, tv0, l0, ys, cons_c, xs);
            a.mk_eq_typed(l0, lhs, rhs)
        };
        let mut tp = TheoryProof::new(&mut a);
        let au_r = tp.ref_thm_concl(nl.append_unfold, app_unf_schema);
        let au_c = tp.inst_term(au_r, vec![(0, l0, c_ex), (1, l0, vys)]);
        let fcons = list_fold_cons_step(&mut tp, &nl, tv0, l0, vys, cons_c, ve, vxs);
        let au_xs = tp.inst_term(au_r, vec![(0, l0, vxs), (1, l0, vys)]);
        let cons_e = tp.arena_mut().mk_app(cons_c, ve);
        let au_xs_s = tp.sym(au_xs);
        let fold_tail = tp.app_eq(cons_e, au_xs_s);
        let t1 = tp.trans(au_c, fcons);
        let _ = tp.trans(t1, fold_tail);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    Ok(nl)
}

#[cfg(test)]
mod tests {
    use std::fs;
    use std::sync::atomic::{AtomicU64, Ordering};

    use holw_core::core::Core;
    use holw_core::relation::ALLOWED_FOUNDATIONAL_AXIOMS;

    use super::admit_nat_list;

    static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

    #[test]
    fn nat_and_list_induction_admit_idempotently_and_replay_from_genesis() {
        let n = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "archive_theories_nat_list_{}_{n}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);

        let mut core = Core::open(&dir).expect("open cas");
        let h1 = admit_nat_list(&mut core).expect("admit nat_list");
        let h2 = admit_nat_list(&mut core).expect("idempotent nat_list");
        assert_eq!(h1, h2);

        for entry in core.entries() {
            assert_eq!(entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS, 0);
        }

        let replayed = Core::replay(&dir).expect("replay nat_list from genesis");
        assert_eq!(replayed.entries().len(), core.entries().len());
        let _ = fs::remove_dir_all(&dir);
    }
}
