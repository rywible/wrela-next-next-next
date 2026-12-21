//! Reusable `0x07` reflected `HOL_DERIVABLE` combinator library over
//! `archive_theories::prov_holw_v2` (`0x3010_xxxx`).
//!
//! Because `prov_holw_v2::HOL_DERIVABLE` contains only the 10 primitive HOL-W
//! inference rules + 3 `0x07` axioms + `RefCtx` (zero `DefConst` unfolding),
//! checkers (`K_1`/`K_2`, `K_wasm_eval`, `K_policy`, and tests) use this module
//! to build `C_PROV_HOLW_V2 (ENCODE_PKG sig ctx claim)` derivations cleanly
//! from `ctx` lemmas with zero axioms beyond `0x07` (`used_axioms <= 0x07`).
//!
//! Zero external crates, zero `unsafe`, zero panics in production code.

use archive_theories::logic::{
    mk_app2, mk_app3, mk_app_many, mk_c_forall, mk_c_or, mk_fst, mk_lam, mk_lam_many, mk_pair,
    mk_snd, ty_pair, Step, TheoryArena, TheoryProof, C_FST, C_SND,
};
use archive_theories::nat_list::{
    mk_append, mk_cons, mk_list_fold, mk_nat_suc, mk_nat_zero, mk_nil, ty_list, ty_nat, C_APPEND,
    C_CONS, C_NAT_SUC,
};
use archive_theories::prov_holw_v2::{
    mk_hol_derivable, mk_htm_abs, mk_htm_app, mk_htm_bvar, mk_htm_const, mk_htm_fvar, mk_htm_rec,
    mk_hty_var, mk_list_all, mk_list_len, mk_list_mem, mk_list_nth, mk_nat_le, mk_nat_lit,
    mk_nat_lt, register_prov_holw_v2_sigs, ty_htm, ty_hty, ty_sig, ProvHolwV2Theorems,
    C_HOL_DERIVABLE, C_HTM_ABS, C_HTM_AND, C_HTM_APP, C_HTM_BVAR, C_HTM_EQ, C_HTM_FALSE,
    C_HTM_FORALL, C_HTM_IMP, C_HTM_NOT, C_HTM_TRUE, C_HTY_APP, C_HTY_BOOL, C_HTY_FUN, C_HTY_IND,
    C_LIST_FILTER_NEQ, C_LIST_MAP, C_LIST_MEM, C_LIST_NTH, C_LIST_STRICT_ASC, C_LIST_SUBSET, C_N2,
    C_NAT_LE, C_NAT_LT, C_PKG_WF, C_SIG_CONST_SIG, C_SIG_CTOR_ARITY, C_SIG_EXTENDS, C_SIG_WF,
    C_TM_ABSTRACT, C_TM_HAS_TY, C_TM_INST_BVAR, C_TY_SUBST_LIST, C_TY_WF,
};
use holw_core::core::Core;
use holw_core::hol::{HolArena, TermId, TypeId};
use holw_core::sha256::Hash;
use holw_sdk::{mk_c_and, mk_c_imp, mk_c_true};

use crate::num_lemmas::{lookup_const_def_thm, lookup_thm_concl};
use crate::proof_helpers::{
    admit_tp, cond_if_false, cond_if_true, dest_app_res, dest_eq_res, nat_induction_step,
    nat_pred_suc_step, nat_suc_inj_step, nat_suc_neq_zero_step, rewrite_subterms,
};

// ============================================================================
// Reflected AST Term & Type Builders (`0x3010_xxxx`)
// ============================================================================

/// Builds `C_HTY_BOOL : HTy`.
pub fn mk_hty_bool(a: &mut HolArena) -> TermId {
    a.mk_const0(C_HTY_BOOL)
}

/// Builds `C_HTY_FUN dom cod : HTy`.
pub fn mk_hty_fun(a: &mut HolArena, dom: TermId, cod: TermId) -> TermId {
    let c = a.mk_const0(C_HTY_FUN);
    mk_app2(a, c, dom, cod)
}

/// Builds `C_HTY_IND : HTy`.
pub fn mk_hty_ind(a: &mut HolArena) -> TermId {
    a.mk_const0(C_HTY_IND)
}

/// Builds `C_HTM_EQ ty lhs rhs : HTm`.
pub fn mk_htm_eq(a: &mut HolArena, ty: TermId, lhs: TermId, rhs: TermId) -> TermId {
    let c = a.mk_const0(C_HTM_EQ);
    mk_app3(a, c, ty, lhs, rhs)
}

/// Builds `C_HTM_TRUE : HTm`.
pub fn mk_htm_true(a: &mut HolArena) -> TermId {
    a.mk_const0(C_HTM_TRUE)
}

/// Builds `C_HTM_FALSE : HTm`.
pub fn mk_htm_false(a: &mut HolArena) -> TermId {
    a.mk_const0(C_HTM_FALSE)
}

/// Builds `C_HTM_AND p q : HTm`.
pub fn mk_htm_and(a: &mut HolArena, p: TermId, q: TermId) -> TermId {
    let c = a.mk_const0(C_HTM_AND);
    mk_app2(a, c, p, q)
}

/// Builds `C_HTM_IMP p q : HTm`.
pub fn mk_htm_imp(a: &mut HolArena, p: TermId, q: TermId) -> TermId {
    let c = a.mk_const0(C_HTM_IMP);
    mk_app2(a, c, p, q)
}

/// Builds `C_HTM_NOT p : HTm`.
pub fn mk_htm_not(a: &mut HolArena, p: TermId) -> TermId {
    let c = a.mk_const0(C_HTM_NOT);
    a.mk_app(c, p)
}

/// Builds `C_HTM_FORALL id ty body : HTm`.
pub fn mk_htm_forall(a: &mut HolArena, id: TermId, ty: TermId, body: TermId) -> TermId {
    let c = a.mk_const0(C_HTM_FORALL);
    mk_app3(a, c, id, ty, body)
}

/// Builds a concrete `List<HTm>` literal `[elems[0], ..., elems[n-1]]`.
pub fn mk_htm_list(a: &mut HolArena, elems: &[TermId]) -> TermId {
    let htm = ty_htm(a);
    let mut acc = mk_nil(a, htm);
    for &t in elems.iter().rev() {
        acc = mk_cons(a, htm, t, acc);
    }
    acc
}

/// Builds the empty signature `sig0 = (NIL, NIL) : Sig`.
pub fn mk_sig0(a: &mut HolArena) -> TermId {
    let nat = ty_nat(a);
    let hty = ty_hty(a);
    let tyc_e = ty_pair(a, nat, nat);
    let ltyc = ty_list(a, tyc_e);
    let ar_ty = ty_pair(a, nat, hty);
    let const_e = ty_pair(a, nat, ar_ty);
    let lconst = ty_list(a, const_e);
    let nil_tyc = mk_nil(a, tyc_e);
    let nil_const = mk_nil(a, const_e);
    mk_pair(a, ltyc, lconst, nil_tyc, nil_const)
}

/// Builds `C_TM_HAS_TY sig env tm ty : bool`.
pub fn mk_tm_has_ty(
    a: &mut HolArena,
    sig: TermId,
    env: TermId,
    tm: TermId,
    ty: TermId,
) -> TermId {
    let c = a.mk_const0(C_TM_HAS_TY);
    mk_app_many(a, c, &[sig, env, tm, ty])
}

/// Builds `C_TY_WF sig ty : bool`.
pub fn mk_ty_wf(a: &mut HolArena, sig: TermId, ty: TermId) -> TermId {
    let c = a.mk_const0(C_TY_WF);
    mk_app2(a, c, sig, ty)
}

/// Builds `C_PKG_WF sig ctx claim : bool`.
pub fn mk_pkg_wf(a: &mut HolArena, sig: TermId, ctx: TermId, claim: TermId) -> TermId {
    let c = a.mk_const0(C_PKG_WF);
    mk_app3(a, c, sig, ctx, claim)
}

// ============================================================================
// Admitted `0x07` Reflected HOL-W Theorem Bundle
// ============================================================================

/// Admitted `0x07` (`hyps = 0`) derived rules over `prov_holw_v2::HOL_DERIVABLE`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReflectedHolTheorems {
    // List & Signature helpers
    pub list_mem_head: Hash,
    pub list_mem_tail: Hash,
    pub list_filter_neq_nil: Hash,
    pub list_subset_refl: Hash,
    pub sig_extends_refl: Hash,
    pub sig0_wf: Hash,

    // Typing & BVar closure helpers
    pub ty_wf_bool: Hash,
    pub ty_wf_fun: Hash,
    pub tm_has_ty_bvar: Hash,
    pub tm_has_ty_fvar: Hash,
    pub tm_has_ty_eq_const: Hash,
    pub tm_has_ty_app: Hash,
    pub tm_has_ty_abs: Hash,
    pub tm_has_ty_eq: Hash,
    pub tm_has_ty_true: Hash,
    pub tm_has_ty_and: Hash,
    pub tm_has_ty_imp: Hash,
    pub tm_has_ty_forall: Hash,
    pub tm_has_ty_weaken_env: Hash,
    pub tm_inst_bvar_closed: Hash,
    pub tm_inst_bvar_nil: Hash,

    // Primitive HOL_DERIVABLE rules (re-exported / NIL-normalized)
    pub rh_refl: Hash,
    pub rh_ref_ctx: Hash,
    pub rh_trans: Hash,
    pub rh_mk_comb: Hash,
    pub rh_abs: Hash,
    pub rh_beta: Hash,
    pub rh_assume: Hash,
    pub rh_eq_mp: Hash,
    pub rh_deduct_antisym: Hash,
    pub rh_inst_type: Hash,
    pub rh_inst_term: Hash,

    // Derived propositional & equational combinators inside HOL_DERIVABLE
    pub rh_truth: Hash,
    pub rh_eq_sym: Hash,
    pub rh_eqt_intro: Hash,
    pub rh_eqt_elim: Hash,
    pub rh_and_intro: Hash,
    pub rh_and_elim1: Hash,
    pub rh_and_elim2: Hash,
    pub rh_mp: Hash,
    pub rh_forall_elim: Hash,
    pub rh_cong_arg: Hash,
    pub rh_cong_fun: Hash,
    pub rh_rewrite_lhs: Hash,
    pub rh_rewrite_rhs: Hash,

    // Final C_PROV_HOLW_V2 closer
    pub rh_close_prov_holw: Hash,
}

fn ref_core(core: &Core, tp: &mut TheoryProof<'_>, h: Hash) -> Result<Step, String> {
    let concl = lookup_thm_concl(core, h, tp.arena_mut())?;
    Ok(tp.ref_thm_concl(h, concl))
}

fn unfold_const_app_in_tp(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    cid: u32,
    ty_inst: &[(u16, TypeId)],
    args: &[TermId],
) -> Result<Step, String> {
    let (dh, dc, _) = lookup_const_def_thm(core, cid, tp.arena_mut())?;
    let mut d = tp.ref_thm_concl(dh, dc);
    if !ty_inst.is_empty() {
        d = tp.inst_type(d, ty_inst.to_vec());
    }
    Ok(tp.unfold_const_app(d, args))
}

fn beta_app(tp: &mut TheoryProof<'_>, app_tm: TermId) -> Result<Step, String> {
    if let Ok((f, x)) = dest_app_res(tp, app_tm, "beta_app") {
        if matches!(
            tp.arena().terms.get(f),
            Ok(holw_core::hol::TermKind::Abs(_, _))
        ) {
            return Ok(tp.beta(f, x));
        }
    }
    Ok(tp.refl(app_tm))
}

fn dest_and_tm(tp: &TheoryProof<'_>, t: TermId) -> Result<(TermId, TermId), String> {
    let (f, r) = dest_app_res(tp, t, "dest_and r")?;
    let (_, l_tm) = dest_app_res(tp, f, "dest_and l")?;
    Ok((l_tm, r))
}

/// Admits the complete `0x07` reflected `HOL_DERIVABLE` combinator bundle in `core`.
pub fn admit_reflected_hol_theorems(
    core: &mut Core,
    prov: &ProvHolwV2Theorems,
) -> Result<ReflectedHolTheorems, String> {
    let nl = &prov.nat_list;
    let l = &nl.logic;

    // 1. `list_mem_head`: `⊢ LIST_MEM x (CONS x xs)`
    let list_mem_head = {
        let mut a = TheoryArena::new();
        register_prov_holw_v2_sigs(&mut a);
        let tv0 = a.ty_var(0);
        let b = a.ty_bool();
        let l0 = ty_list(&mut a, tv0);
        let vx = a.mk_fvar(0, tv0);
        let vxs = a.mk_fvar(1, l0);
        let cxs = mk_cons(&mut a, tv0, vx, vxs);
        let mut tp = TheoryProof::new(&mut a);
        let u = unfold_const_app_in_tp(core, &mut tp, C_LIST_MEM, &[], &[vx, cxs])?;
        let fc = ref_core(core, &mut tp, nl.list_fold_cons)?;
        let fc_t = tp.inst_type(fc, vec![(0, tv0), (1, b)]);
        let cf = archive_theories::logic::mk_c_false(tp.arena_mut());
        let vh = tp.arena_mut().mk_fvar(2, tv0);
        let vac = tp.arena_mut().mk_fvar(3, b);
        let eq_hx = tp.arena_mut().mk_eq_typed(tv0, vh, vx);
        let step_fn = {
            let or_t = mk_c_or(tp.arena_mut(), eq_hx, vac);
            mk_lam_many(tp.arena_mut(), &[(2, tv0), (3, b)], or_t)
        };
        let fn_ty = {
            let bb = tp.arena_mut().ty_fun(b, b);
            tp.arena_mut().ty_fun(tv0, bb)
        };
        let fc_i = tp.inst_term(
            fc_t,
            vec![
                (0, b, cf),
                (1, fn_ty, step_fn),
                (2, tv0, vx),
                (3, l0, vxs),
            ],
        );
        let fold_tail = mk_list_fold(tp.arena_mut(), tv0, b, cf, step_fn, vxs);
        let bt = tp.beta_n(step_fn, &[vx, fold_tail]);
        let eq_all = tp.trans_chain(&[u, fc_i, bt]);
        let rx = tp.refl(vx);
        let disj = tp.or_intro_l(l, rx, fold_tail);
        let _ = tp.eq_mp_rev(eq_all, disj);
        admit_tp(core, &tp, "rh_list_mem_head")?
    };

    // 2. `list_mem_tail`: `⊢ LIST_MEM x xs ==> LIST_MEM x (CONS y xs)`
    let list_mem_tail = {
        let mut a = TheoryArena::new();
        register_prov_holw_v2_sigs(&mut a);
        let tv0 = a.ty_var(0);
        let b = a.ty_bool();
        let l0 = ty_list(&mut a, tv0);
        let vx = a.mk_fvar(0, tv0);
        let vy = a.mk_fvar(1, tv0);
        let vxs = a.mk_fvar(2, l0);
        let cxs = mk_cons(&mut a, tv0, vy, vxs);
        let mut tp = TheoryProof::new(&mut a);
        let u_xs = unfold_const_app_in_tp(core, &mut tp, C_LIST_MEM, &[], &[vx, vxs])?;
        let u_c = unfold_const_app_in_tp(core, &mut tp, C_LIST_MEM, &[], &[vx, cxs])?;
        let fc = ref_core(core, &mut tp, nl.list_fold_cons)?;
        let fc_t = tp.inst_type(fc, vec![(0, tv0), (1, b)]);
        let cf = archive_theories::logic::mk_c_false(tp.arena_mut());
        let vh = tp.arena_mut().mk_fvar(3, tv0);
        let vac = tp.arena_mut().mk_fvar(4, b);
        let eq_hx = tp.arena_mut().mk_eq_typed(tv0, vh, vx);
        let step_fn = {
            let or_t = mk_c_or(tp.arena_mut(), eq_hx, vac);
            mk_lam_many(tp.arena_mut(), &[(3, tv0), (4, b)], or_t)
        };
        let fn_ty = {
            let bb = tp.arena_mut().ty_fun(b, b);
            tp.arena_mut().ty_fun(tv0, bb)
        };
        let fc_i = tp.inst_term(
            fc_t,
            vec![
                (0, b, cf),
                (1, fn_ty, step_fn),
                (2, tv0, vy),
                (3, l0, vxs),
            ],
        );
        let fold_tail = mk_list_fold(tp.arena_mut(), tv0, b, cf, step_fn, vxs);
        let bt = tp.beta_n(step_fn, &[vy, fold_tail]);
        let eq_all = tp.trans_chain(&[u_c, fc_i, bt]);
        let hyp = mk_list_mem(tp.arena_mut(), tv0, vx, vxs);
        let a_hyp = tp.assume(hyp);
        let in_tail = tp.eq_mp(u_xs, a_hyp);
        let eq_yx = tp.arena_mut().mk_eq_typed(tv0, vy, vx);
        let disj = tp.or_intro_r(l, eq_yx, in_tail);
        let res = tp.eq_mp_rev(eq_all, disj);
        let _ = tp.disch(l, hyp, res);
        admit_tp(core, &tp, "rh_list_mem_tail")?
    };

    // 3. `list_filter_neq_nil`: `⊢ LIST_FILTER_NEQ x NIL = NIL`
    let list_filter_neq_nil = {
        let mut a = TheoryArena::new();
        register_prov_holw_v2_sigs(&mut a);
        let tv0 = a.ty_var(0);
        let l0 = ty_list(&mut a, tv0);
        let vx = a.mk_fvar(0, tv0);
        let nil0 = mk_nil(&mut a, tv0);
        let mut tp = TheoryProof::new(&mut a);
        let u = unfold_const_app_in_tp(core, &mut tp, C_LIST_FILTER_NEQ, &[], &[vx, nil0])?;
        let fnil = ref_core(core, &mut tp, nl.list_fold_nil)?;
        let fnil_t = tp.inst_type(fnil, vec![(0, tv0), (1, l0)]);
        let (_, _, u_rhs) = dest_eq_res(&tp, u.concl, "filter_nil u")?;
        let (f_app1, _) = dest_app_res(&tp, u_rhs, "filter_nil app1")?;
        let (_, step_tm) = dest_app_res(&tp, f_app1, "filter_nil app2")?;
        let fn_ty = {
            let ll = tp.arena_mut().ty_fun(l0, l0);
            tp.arena_mut().ty_fun(tv0, ll)
        };
        let fnil_i = tp.inst_term(fnil_t, vec![(0, l0, nil0), (1, fn_ty, step_tm)]);
        let _ = tp.trans(u, fnil_i);
        admit_tp(core, &tp, "rh_list_filter_neq_nil")?
    };

    // 4. `list_subset_refl`: `⊢ LIST_SUBSET xs xs`
    let list_subset_refl = {
        let mut a = TheoryArena::new();
        register_prov_holw_v2_sigs(&mut a);
        let tv0 = a.ty_var(0);
        let b = a.ty_bool();
        let l0 = ty_list(&mut a, tv0);
        let vxs = a.mk_fvar(0, l0);
        let mut tp = TheoryProof::new(&mut a);

        let all_nil = {
            let r = ref_core(core, &mut tp, prov.list_all_nil)?;
            tp.inst_type(r, vec![(0, tv0)])
        };
        let all_cons = {
            let r = ref_core(core, &mut tp, prov.list_all_cons)?;
            tp.inst_type(r, vec![(0, tv0)])
        };
        let mem_hd = ref_core(core, &mut tp, list_mem_head)?;
        let mem_tl = ref_core(core, &mut tp, list_mem_tail)?;
        let lind = {
            let r = ref_core(core, &mut tp, nl.list_induction)?;
            tp.inst_type(r, vec![(0, tv0)])
        };

        let pty = tp.arena_mut().ty_fun(tv0, b);
        let lpty = tp.arena_mut().ty_fun(l0, b);
        let mk_mem_pred = |a: &mut HolArena, ys: TermId| -> TermId {
            let vx = a.mk_fvar(10, tv0);
            let m = mk_list_mem(a, tv0, vx, ys);
            mk_lam(a, 10, tv0, m)
        };

        let vy = tp.arena_mut().mk_fvar(1, tv0);
        let vys = tp.arena_mut().mk_fvar(2, l0);
        let vzs = tp.arena_mut().mk_fvar(3, l0);
        let cyys = mk_cons(tp.arena_mut(), tv0, vy, vys);
        let p_ys = mk_mem_pred(tp.arena_mut(), vys);
        let p_cyys = mk_mem_pred(tp.arena_mut(), cyys);

        let mono_pred = {
            let h1 = mk_list_all(tp.arena_mut(), tv0, p_ys, vzs);
            let h2 = mk_list_all(tp.arena_mut(), tv0, p_cyys, vzs);
            let imp = mk_c_imp(tp.arena_mut(), h1, h2);
            mk_lam(tp.arena_mut(), 3, l0, imp)
        };
        let mono_nil = {
            let nil0 = mk_nil(tp.arena_mut(), tv0);
            let h1 = mk_list_all(tp.arena_mut(), tv0, p_ys, nil0);
            let an = tp.inst_term(all_nil, vec![(0, pty, p_cyys)]);
            let tr = tp.truth(l);
            let rhs = tp.eq_mp_rev(an, tr);
            let imp = tp.disch(l, h1, rhs);
            let bt = tp.beta(mono_pred, nil0);
            tp.eq_mp_rev(bt, imp)
        };
        let mono_cons = {
            let vh = tp.arena_mut().mk_fvar(4, tv0);
            let vt = tp.arena_mut().mk_fvar(5, l0);
            let cht = mk_cons(tp.arena_mut(), tv0, vh, vt);
            let ih_app = tp.arena_mut().mk_app(mono_pred, vt);
            let ih_bt = tp.beta(mono_pred, vt);
            let a_ih = tp.assume(ih_app);
            let ih_imp = tp.eq_mp(ih_bt, a_ih);

            let hyp_cht = mk_list_all(tp.arena_mut(), tv0, p_ys, cht);
            let a_hyp = tp.assume(hyp_cht);
            let ac1 = tp.inst_term(all_cons, vec![(0, pty, p_ys), (1, tv0, vh), (2, l0, vt)]);
            let cj = tp.eq_mp(ac1, a_hyp);
            let h_in_ys_app = tp.conj_l(l, cj);
            let t_in_ys = tp.conj_r(l, cj);
            let h_bt = tp.beta(p_ys, vh);
            let h_in_ys = tp.eq_mp(h_bt, h_in_ys_app);

            let mt = tp.inst_term(mem_tl, vec![(0, tv0, vh), (1, tv0, vy), (2, l0, vys)]);
            let h_in_cyys = tp.mp(l, mt, h_in_ys);
            let h_bt2 = tp.beta(p_cyys, vh);
            let h_in_cyys_app = tp.eq_mp_rev(h_bt2, h_in_cyys);
            let t_in_cyys = tp.mp(l, ih_imp, t_in_ys);
            let both = tp.conj(l, h_in_cyys_app, t_in_cyys);
            let ac2 = tp.inst_term(all_cons, vec![(0, pty, p_cyys), (1, tv0, vh), (2, l0, vt)]);
            let res = tp.eq_mp_rev(ac2, both);
            let imp = tp.disch(l, hyp_cht, res);
            let step_bt = tp.beta(mono_pred, cht);
            let step_res = tp.eq_mp_rev(step_bt, imp);
            let d = tp.disch(l, ih_app, step_res);
            let g1 = tp.forall_intro(l, 5, l0, d);
            tp.forall_intro(l, 4, tv0, g1)
        };
        let mono_all = {
            let li = tp.inst_term(lind, vec![(0, lpty, mono_pred)]);
            let both = tp.conj(l, mono_nil, mono_cons);
            let all_z = tp.mp(l, li, both);
            let g1 = tp.forall_intro(l, 2, l0, all_z);
            tp.forall_intro(l, 1, tv0, g1)
        };

        let refl_pred = {
            let p_xs = mk_mem_pred(tp.arena_mut(), vxs);
            let body = mk_list_all(tp.arena_mut(), tv0, p_xs, vxs);
            mk_lam(tp.arena_mut(), 0, l0, body)
        };
        let refl_nil = {
            let nil0 = mk_nil(tp.arena_mut(), tv0);
            let p_nil = mk_mem_pred(tp.arena_mut(), nil0);
            let an = tp.inst_term(all_nil, vec![(0, pty, p_nil)]);
            let tr = tp.truth(l);
            let rhs = tp.eq_mp_rev(an, tr);
            let bt = tp.beta(refl_pred, nil0);
            tp.eq_mp_rev(bt, rhs)
        };
        let refl_cons = {
            let vh = tp.arena_mut().mk_fvar(6, tv0);
            let vt = tp.arena_mut().mk_fvar(7, l0);
            let cht = mk_cons(tp.arena_mut(), tv0, vh, vt);
            let ih_app = tp.arena_mut().mk_app(refl_pred, vt);
            let ih_bt = tp.beta(refl_pred, vt);
            let a_ih = tp.assume(ih_app);
            let ih_body = tp.eq_mp(ih_bt, a_ih);

            let p_cht = mk_mem_pred(tp.arena_mut(), cht);
            let mh = tp.inst_term(mem_hd, vec![(0, tv0, vh), (1, l0, vt)]);
            let mh_bt = tp.beta(p_cht, vh);
            let mh_app = tp.eq_mp_rev(mh_bt, mh);

            let m_inst = tp.forall_elim_many(l, mono_all, &[vh, vt, vt]);
            let m_bt = beta_app(&mut tp, m_inst.concl)?;
            let m_imp = tp.eq_mp(m_bt, m_inst);
            let tl_ok = tp.mp(l, m_imp, ih_body);

            let both = tp.conj(l, mh_app, tl_ok);
            let ac = tp.inst_term(all_cons, vec![(0, pty, p_cht), (1, tv0, vh), (2, l0, vt)]);
            let res = tp.eq_mp_rev(ac, both);
            let step_bt = tp.beta(refl_pred, cht);
            let step_res = tp.eq_mp_rev(step_bt, res);
            let d = tp.disch(l, ih_app, step_res);
            let g1 = tp.forall_intro(l, 7, l0, d);
            tp.forall_intro(l, 6, tv0, g1)
        };
        let refl_all = {
            let li = tp.inst_term(lind, vec![(0, lpty, refl_pred)]);
            let both = tp.conj(l, refl_nil, refl_cons);
            tp.mp(l, li, both)
        };
        let inst_xs = tp.forall_elim(l, refl_all, vxs);
        let bt_xs = beta_app(&mut tp, inst_xs.concl)?;
        let body_xs = tp.eq_mp(bt_xs, inst_xs);
        let u_sub = unfold_const_app_in_tp(core, &mut tp, C_LIST_SUBSET, &[], &[vxs, vxs])?;
        let _ = tp.eq_mp_rev(u_sub, body_xs);
        admit_tp(core, &tp, "rh_list_subset_refl")?
    };

    // 5. `sig_extends_refl`: `⊢ SIG_WF sig ==> SIG_EXTENDS sig sig`
    let sig_extends_refl = {
        let mut a = TheoryArena::new();
        register_prov_holw_v2_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let hty = ty_hty(&mut a);
        let sig = ty_sig(&mut a);
        let tyc_e = ty_pair(&mut a, nat, nat);
        let ltyc = ty_list(&mut a, tyc_e);
        let ar_ty = ty_pair(&mut a, nat, hty);
        let const_e = ty_pair(&mut a, nat, ar_ty);
        let lconst = ty_list(&mut a, const_e);
        let vsig = a.mk_fvar(0, sig);
        let c_swf = a.mk_const0(C_SIG_WF);
        let hyp = a.mk_app(c_swf, vsig);
        let mut tp = TheoryProof::new(&mut a);
        let u = unfold_const_app_in_tp(core, &mut tp, C_SIG_EXTENDS, &[], &[vsig, vsig])?;
        let sr = ref_core(core, &mut tp, list_subset_refl)?;
        let tycs = mk_fst(tp.arena_mut(), ltyc, lconst, vsig);
        let consts = mk_snd(tp.arena_mut(), ltyc, lconst, vsig);
        let sr1 = {
            let t = tp.inst_type(sr, vec![(0, tyc_e)]);
            tp.inst_term(t, vec![(0, ltyc, tycs)])
        };
        let sr2 = {
            let t = tp.inst_type(sr, vec![(0, const_e)]);
            tp.inst_term(t, vec![(0, lconst, consts)])
        };
        let a_hyp = tp.assume(hyp);
        let cj2 = tp.conj(l, sr1, sr2);
        let cj1 = tp.conj(l, a_hyp, cj2);
        let res = tp.eq_mp_rev(u, cj1);
        let _ = tp.disch(l, hyp, res);
        admit_tp(core, &tp, "rh_sig_extends_refl")?
    };

    // 6. `sig0_wf`: `⊢ SIG_WF (NIL, NIL)`
    let sig0_wf = {
        let mut a = TheoryArena::new();
        register_prov_holw_v2_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let b = a.ty_bool();
        let hty = ty_hty(&mut a);
        let tyc_e = ty_pair(&mut a, nat, nat);
        let ltyc = ty_list(&mut a, tyc_e);
        let ar_ty = ty_pair(&mut a, nat, hty);
        let const_e = ty_pair(&mut a, nat, ar_ty);
        let lconst = ty_list(&mut a, const_e);
        let nil_tyc = mk_nil(&mut a, tyc_e);
        let nil_const = mk_nil(&mut a, const_e);
        let sig0 = mk_sig0(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let u = unfold_const_app_in_tp(core, &mut tp, C_SIG_WF, &[], &[sig0])?;
        let fst_eq = tp.fst_pair_step(l, ltyc, lconst, nil_tyc, nil_const);
        let snd_eq = tp.snd_pair_step(l, ltyc, lconst, nil_tyc, nil_const);
        let (_, fst_tm, _) = dest_eq_res(&tp, fst_eq.concl, "sig0 fst")?;
        let (_, snd_tm, _) = dest_eq_res(&tp, snd_eq.concl, "sig0 snd")?;
        let (_, _, u_rhs) = dest_eq_res(&tp, u.concl, "sig0 u")?;
        let rw = rewrite_subterms(&mut tp, u_rhs, &[(fst_tm, fst_eq), (snd_tm, snd_eq)])?;
        let u2 = tp.trans(u, rw);
        let (_, _, rhs2) = dest_eq_res(&tp, u2.concl, "sig0 u2")?;
        let (lt1, rest0) = dest_and_tm(&tp, rhs2)?;
        let (lt2, rest1) = dest_and_tm(&tp, rest0)?;
        let (sa1, rest2) = dest_and_tm(&tp, rest1)?;
        let (sa2, rest3) = dest_and_tm(&tp, rest2)?;
        let (la1, la2) = dest_and_tm(&tp, rest3)?;
        let _ = (lt1, lt2);

        // Prove `0 < C_POW2_32` cleanly by unfolding `C_N8 -> C_N16 -> C_POW2_8 -> C_POW2_16 -> C_POW2_32` to `SUC _`
        let zero_lt_p32 = {
            let nz = mk_nat_zero(tp.arena_mut());
            let as_r = ref_core(core, &mut tp, prov.nat_add_suc)?;
            let ms_r = ref_core(core, &mut tp, prov.nat_mul_suc)?;
            let add_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_NAT_ADD);
            let mul_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_NAT_MUL);
            let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
            let lsi = ref_core(core, &mut tp, prov.nat_lt_suc_iff)?;
            let le_z = ref_core(core, &mut tp, prov.nat_le_zero)?;

            let n8_eq = ref_core(core, &mut tp, prov.n8_def)?;
            let (_, _, n8_suc) = dest_eq_res(&tp, n8_eq.concl, "n8_def")?;
            let (_, n7) = dest_app_res(&tp, n8_suc, "n7")?;
            let n8_tm = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_N8);
            let n16_def = ref_core(core, &mut tp, prov.n16_def)?;
            let r_n8 = tp.refl(n8_tm);
            let a1 = tp.app2_eq(add_c, n8_eq, r_n8);
            let a2 = tp.inst_term(as_r, vec![(0, nat, n7), (1, nat, n8_tm)]);
            let n16_eq = tp.trans_chain(&[n16_def, a1, a2]);

            let step_sq = |tp: &mut TheoryProof<'_>, sq_def_h: Hash, x_eq: Step, x_tm: TermId| -> Result<Step, String> {
                let sq_def = ref_core(core, tp, sq_def_h)?;
                let (_, _, x_suc) = dest_eq_res(tp, x_eq.concl, "sq x_suc")?;
                let (_, xm1) = dest_app_res(tp, x_suc, "sq xm1")?;
                let r_x = tp.refl(x_tm);
                let m1 = tp.app2_eq(mul_c, x_eq, r_x);
                let m2 = tp.inst_term(ms_r, vec![(0, nat, xm1), (1, nat, x_tm)]);
                let xm1_x = archive_theories::prov_holw_v2::mk_nat_mul(tp.arena_mut(), xm1, x_tm);
                let r_xm1x = tp.refl(xm1_x);
                let a1 = tp.app2_eq(add_c, x_eq, r_xm1x);
                let a2 = tp.inst_term(as_r, vec![(0, nat, xm1), (1, nat, xm1_x)]);
                Ok(tp.trans_chain(&[sq_def, m1, m2, a1, a2]))
            };
            let n16_tm = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_N16);
            let p8_eq = step_sq(&mut tp, prov.pow2_8_def, n16_eq, n16_tm)?;
            let p8_tm = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_POW2_8);
            let p16_eq = step_sq(&mut tp, prov.pow2_16_def, p8_eq, p8_tm)?;
            let p16_tm = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_POW2_16);
            let p32_eq = step_sq(&mut tp, prov.pow2_32_def, p16_eq, p16_tm)?;
            let (_, _, p32_suc) = dest_eq_res(&tp, p32_eq.concl, "p32_suc")?;
            let (_, p32_m1) = dest_app_res(&tp, p32_suc, "p32_m1")?;
            let zl = tp.inst_term(le_z, vec![(0, nat, p32_m1)]);
            let lsi_i = tp.inst_term(lsi, vec![(0, nat, nz), (1, nat, p32_m1)]);
            let lt_s = tp.eq_mp_rev(lsi_i, zl);
            let r_nz = tp.refl(nz);
            let rw = tp.app2_eq(lt_c, r_nz, p32_eq);
            tp.eq_mp_rev(rw, lt_s)
        };
        let prove_len_nil_lt_p32 = |tp: &mut TheoryProof<'_>, elem_ty: TypeId| -> Result<Step, String> {
            let ln = ref_core(core, tp, prov.list_len_nil)?;
            let ln_t = tp.inst_type(ln, vec![(0, elem_ty)]);
            let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
            let p32_tm = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_POW2_32);
            let r_p32 = tp.refl(p32_tm);
            let rw = tp.app2_eq(lt_c, ln_t, r_p32);
            Ok(tp.eq_mp_rev(rw, zero_lt_p32))
        };

        let prove_strict_asc_nil =
            |tp: &mut TheoryProof<'_>, elem_ty: TypeId, tm: TermId| -> Result<Step, String> {
                let (f, _) = dest_app_res(tp, tm, "sasc nil")?;
                let (_, key_fn) = dest_app_res(tp, f, "sasc key")?;
                let nil_e = mk_nil(tp.arena_mut(), elem_ty);
                let us = unfold_const_app_in_tp(
                    core,
                    tp,
                    C_LIST_STRICT_ASC,
                    &[(0, elem_ty)],
                    &[key_fn, nil_e],
                )?;
                let (_, _, us_rhs) = dest_eq_res(tp, us.concl, "sasc us")?;
                let (fst_c, fold_tm) = dest_app_res(tp, us_rhs, "sasc fst")?;
                let (f1, _) = dest_app_res(tp, fold_tm, "sasc fold1")?;
                let (f2, step_tm) = dest_app_res(tp, f1, "sasc fold2")?;
                let (_, base_tm) = dest_app_res(tp, f2, "sasc fold3")?;
                let bn = ty_pair(tp.arena_mut(), b, nat);
                let acc_ty = ty_pair(tp.arena_mut(), b, bn);
                let fn_ty = {
                    let aa = tp.arena_mut().ty_fun(acc_ty, acc_ty);
                    tp.arena_mut().ty_fun(elem_ty, aa)
                };
                let fnil = ref_core(core, tp, nl.list_fold_nil)?;
                let fnil_t = tp.inst_type(fnil, vec![(0, elem_ty), (1, acc_ty)]);
                let fnil_i = tp.inst_term(fnil_t, vec![(0, acc_ty, base_tm), (1, fn_ty, step_tm)]);
                let fst_fold = tp.app_eq(fst_c, fnil_i);
                let (pf, b_snd) = dest_app_res(tp, base_tm, "sasc base1")?;
                let (_, b_fst) = dest_app_res(tp, pf, "sasc base2")?;
                let fp = tp.fst_pair_step(l, b, bn, b_fst, b_snd);
                let eq = tp.trans_chain(&[us, fst_fold, fp]);
                let tr = tp.truth(l);
                Ok(tp.eq_mp_rev(eq, tr))
            };
        let prove_list_all_nil =
            |tp: &mut TheoryProof<'_>, elem_ty: TypeId, tm: TermId| -> Result<Step, String> {
                let (f, _) = dest_app_res(tp, tm, "la nil")?;
                let (_, pred_fn) = dest_app_res(tp, f, "la pred")?;
                let pty = tp.arena_mut().ty_fun(elem_ty, b);
                let an = ref_core(core, tp, prov.list_all_nil)?;
                let an_t = tp.inst_type(an, vec![(0, elem_ty)]);
                let an_i = tp.inst_term(an_t, vec![(0, pty, pred_fn)]);
                let tr = tp.truth(l);
                Ok(tp.eq_mp_rev(an_i, tr))
            };

        let p_lt1 = prove_len_nil_lt_p32(&mut tp, tyc_e)?;
        let p_lt2 = prove_len_nil_lt_p32(&mut tp, const_e)?;
        let p_sa1 = prove_strict_asc_nil(&mut tp, tyc_e, sa1)?;
        let p_sa2 = prove_strict_asc_nil(&mut tp, const_e, sa2)?;
        let p_la1 = prove_list_all_nil(&mut tp, tyc_e, la1)?;
        let p_la2 = prove_list_all_nil(&mut tp, const_e, la2)?;
        let c5 = tp.conj(l, p_la1, p_la2);
        let c4 = tp.conj(l, p_sa2, c5);
        let c3 = tp.conj(l, p_sa1, c4);
        let c2 = tp.conj(l, p_lt2, c3);
        let c1 = tp.conj(l, p_lt1, c2);
        let _ = tp.eq_mp_rev(u2, c1);
        admit_tp(core, &tp, "rh_sig0_wf")?
    };

    // 7. `ty_wf_bool`: `⊢ TY_WF sig HTY_BOOL`
    let ty_wf_bool = {
        let mut a = TheoryArena::new();
        register_prov_holw_v2_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let b = a.ty_bool();
        let hty = ty_hty(&mut a);
        let lhty = ty_list(&mut a, hty);
        let lb = ty_list(&mut a, b);
        let sig = ty_sig(&mut a);
        let vsig = a.mk_fvar(0, sig);
        let hbool = mk_hty_bool(&mut a);
        let nz = mk_nat_zero(&mut a);
        let nil_ty = mk_nil(&mut a, hty);
        let mut tp = TheoryProof::new(&mut a);

        let u_wf = unfold_const_app_in_tp(core, &mut tp, C_TY_WF, &[], &[vsig, hbool])?;
        let u_hb = unfold_const_app_in_tp(core, &mut tp, C_HTY_BOOL, &[], &[])?;
        let (_, _, u_rhs) = dest_eq_res(&tp, u_wf.concl, "ty_wf_bool u")?;
        let (rec_fn, _) = dest_app_res(&tp, u_rhs, "ty_wf_bool rec")?;
        let rw_hb = tp.app_eq(rec_fn, u_hb);

        let hra = ref_core(core, &mut tp, prov.hty_rec_app)?;
        let hra_t = tp.inst_type(hra, vec![(0, b)]);
        let (r1, fa_tm) = dest_app_res(&tp, rec_fn, "ty_wf_bool fa")?;
        let (_, fv_tm) = dest_app_res(&tp, r1, "ty_wf_bool fv")?;
        let fv_ty = tp.arena_mut().ty_fun(nat, b);
        let fa_ty = {
            let t1 = tp.arena_mut().ty_fun(lb, b);
            let t2 = tp.arena_mut().ty_fun(lhty, t1);
            tp.arena_mut().ty_fun(nat, t2)
        };
        let hra_i = tp.inst_term(
            hra_t,
            vec![
                (0, fv_ty, fv_tm),
                (1, fa_ty, fa_tm),
                (2, nat, nz),
                (3, lhty, nil_ty),
            ],
        );
        let eq1 = tp.trans_chain(&[u_wf, rw_hb, hra_i]);
        let (_, _, fa_app) = dest_eq_res(&tp, eq1.concl, "ty_wf_bool eq1")?;
        let (_, map_nil) = dest_app_res(&tp, fa_app, "fa2")?;
        let bt = tp.beta_n(fa_tm, &[nz, nil_ty, map_nil]);
        let eq2 = tp.trans(eq1, bt);

        let u_ca = unfold_const_app_in_tp(core, &mut tp, C_SIG_CTOR_ARITY, &[], &[vsig, nz])?;
        let (_, _, ca_rhs) = dest_eq_res(&tp, u_ca.concl, "ca_rhs")?;
        let (ca_f1, ca_else) = dest_app_res(&tp, ca_rhs, "ca else")?;
        let (_, ca_then) = dest_app_res(&tp, ca_f1, "ca then")?;
        let p_bn = ty_pair(tp.arena_mut(), b, nat);
        let ct = mk_c_true(tp.arena_mut());
        let eq_00 = tp.arena_mut().mk_eq_typed(nat, nz, nz);
        let r_nz = tp.refl(nz);
        let ca_ct = cond_if_true(&mut tp, l, p_bn, eq_00, ca_then, ca_else, r_nz);
        let ca_eq = tp.trans(u_ca, ca_ct);

        let fst_c = tp.arena_mut().mk_const(C_FST, vec![b, nat]);
        let snd_c = tp.arena_mut().mk_const(C_SND, vec![b, nat]);
        let fst_ca = {
            let s1 = tp.app_eq(fst_c, ca_eq);
            let s2 = tp.fst_pair_step(l, b, nat, ct, nz);
            tp.trans(s1, s2)
        };
        let snd_ca = {
            let s1 = tp.app_eq(snd_c, ca_eq);
            let s2 = tp.snd_pair_step(l, b, nat, ct, nz);
            tp.trans(s1, s2)
        };
        let tr = tp.truth(l);
        let h_fst = tp.eq_mp_rev(fst_ca, tr);

        let ln_nil = {
            let r = ref_core(core, &mut tp, prov.list_len_nil)?;
            tp.inst_type(r, vec![(0, hty)])
        };
        let snd_ca_sym = tp.sym(snd_ca);
        let h_len = tp.trans(ln_nil, snd_ca_sym);

        let (_, _, rhs_final) = dest_eq_res(&tp, eq2.concl, "ty_wf_bool rhs_final")?;
        let (_, la_tm) = dest_and_tm(&tp, rhs_final)?;
        let (la_fn, map_tm) = dest_app_res(&tp, la_tm, "la_tm")?;
        let (_, la_pred) = dest_app_res(&tp, la_fn, "la_pred")?;
        let (map_f, _) = dest_app_res(&tp, map_tm, "map_tm")?;
        let (_, map_fn) = dest_app_res(&tp, map_f, "map_fn")?;

        let u_map =
            unfold_const_app_in_tp(core, &mut tp, C_LIST_MAP, &[(0, hty), (1, b)], &[map_fn, nil_ty])?;
        let (_, _, um_rhs) = dest_eq_res(&tp, u_map.concl, "um_rhs")?;
        let (uf1, _) = dest_app_res(&tp, um_rhs, "uf1")?;
        let (uf2, ustep) = dest_app_res(&tp, uf1, "uf2")?;
        let (_, ubase) = dest_app_res(&tp, uf2, "uf3")?;
        let fnil = ref_core(core, &mut tp, nl.list_fold_nil)?;
        let fnil_t = tp.inst_type(fnil, vec![(0, hty), (1, lb)]);
        let ufn_ty = {
            let ll = tp.arena_mut().ty_fun(lb, lb);
            tp.arena_mut().ty_fun(hty, ll)
        };
        let fnil_i = tp.inst_term(fnil_t, vec![(0, lb, ubase), (1, ufn_ty, ustep)]);
        let map_eq_nil = tp.trans(u_map, fnil_i);
        let la_rw = tp.app_eq(la_fn, map_eq_nil);
        let an = {
            let r = ref_core(core, &mut tp, prov.list_all_nil)?;
            let rt = tp.inst_type(r, vec![(0, b)]);
            let bb = tp.arena_mut().ty_fun(b, b);
            tp.inst_term(rt, vec![(0, bb, la_pred)])
        };
        let la_eq_t = tp.trans(la_rw, an);
        let h_all = tp.eq_mp_rev(la_eq_t, tr);
        let cj_ok = tp.conj(l, h_fst, h_len);
        let cj = tp.conj(l, cj_ok, h_all);
        let _ = tp.eq_mp_rev(eq2, cj);
        admit_tp(core, &tp, "rh_ty_wf_bool")?
    };

    // 8. `ty_wf_fun`: `⊢ TY_WF sig t1 ==> TY_WF sig t2 ==> TY_WF sig (HTY_FUN t1 t2)`
    let ty_wf_fun = {
        let mut a = TheoryArena::new();
        register_prov_holw_v2_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let b = a.ty_bool();
        let hty = ty_hty(&mut a);
        let lhty = ty_list(&mut a, hty);
        let lb = ty_list(&mut a, b);
        let sig = ty_sig(&mut a);
        let vsig = a.mk_fvar(0, sig);
        let vt1 = a.mk_fvar(1, hty);
        let vt2 = a.mk_fvar(2, hty);
        let fty = mk_hty_fun(&mut a, vt1, vt2);
        let nz = mk_nat_zero(&mut a);
        let n1 = mk_nat_lit(&mut a, 1);
        let nil_ty = mk_nil(&mut a, hty);
        let t2_list = mk_cons(&mut a, hty, vt2, nil_ty);
        let args_list = mk_cons(&mut a, hty, vt1, t2_list);
        let mut tp = TheoryProof::new(&mut a);

        let u_wf = unfold_const_app_in_tp(core, &mut tp, C_TY_WF, &[], &[vsig, fty])?;
        let u_hf = unfold_const_app_in_tp(core, &mut tp, C_HTY_FUN, &[], &[vt1, vt2])?;
        let (_, _, u_rhs) = dest_eq_res(&tp, u_wf.concl, "ty_wf_fun u")?;
        let (rec_fn, _) = dest_app_res(&tp, u_rhs, "ty_wf_fun rec")?;
        let rw_hf = tp.app_eq(rec_fn, u_hf);

        let hra = ref_core(core, &mut tp, prov.hty_rec_app)?;
        let hra_t = tp.inst_type(hra, vec![(0, b)]);
        let (r1, fa_tm) = dest_app_res(&tp, rec_fn, "ty_wf_fun fa")?;
        let (_, fv_tm) = dest_app_res(&tp, r1, "ty_wf_fun fv")?;
        let fv_ty = tp.arena_mut().ty_fun(nat, b);
        let fa_ty = {
            let t1 = tp.arena_mut().ty_fun(lb, b);
            let t2 = tp.arena_mut().ty_fun(lhty, t1);
            tp.arena_mut().ty_fun(nat, t2)
        };
        let hra_i = tp.inst_term(
            hra_t,
            vec![
                (0, fv_ty, fv_tm),
                (1, fa_ty, fa_tm),
                (2, nat, n1),
                (3, lhty, args_list),
            ],
        );
        let eq1 = tp.trans_chain(&[u_wf, rw_hf, hra_i]);
        let (_, _, fa_app) = dest_eq_res(&tp, eq1.concl, "ty_wf_fun eq1")?;
        let (_, map_args) = dest_app_res(&tp, fa_app, "fa2")?;
        let bt = tp.beta_n(fa_tm, &[n1, args_list, map_args]);
        let eq2 = tp.trans(eq1, bt);

        let u_ca = unfold_const_app_in_tp(core, &mut tp, C_SIG_CTOR_ARITY, &[], &[vsig, n1])?;
        let (_, _, ca_rhs) = dest_eq_res(&tp, u_ca.concl, "ca_rhs")?;
        let (ca_f1, ca_else1) = dest_app_res(&tp, ca_rhs, "ca1")?;
        let (_, ca_then1) = dest_app_res(&tp, ca_f1, "ca1t")?;
        let p_bn = ty_pair(tp.arena_mut(), b, nat);
        let neq_1_0 = nat_suc_neq_zero_step(&mut tp, nl, nz);
        let eq_10 = tp.arena_mut().mk_eq_typed(nat, n1, nz);
        let ca_cf1 = cond_if_false(&mut tp, l, p_bn, eq_10, ca_then1, ca_else1, neq_1_0);
        let (ca_f2, ca_else2) = dest_app_res(&tp, ca_else1, "ca2")?;
        let (_, ca_then2) = dest_app_res(&tp, ca_f2, "ca2t")?;
        let eq_11 = tp.arena_mut().mk_eq_typed(nat, n1, n1);
        let r_n1 = tp.refl(n1);
        let ca_ct2 = cond_if_true(&mut tp, l, p_bn, eq_11, ca_then2, ca_else2, r_n1);
        let ca_eq = tp.trans_chain(&[u_ca, ca_cf1, ca_ct2]);

        let ct = mk_c_true(tp.arena_mut());
        let fst_c = tp.arena_mut().mk_const(C_FST, vec![b, nat]);
        let snd_c = tp.arena_mut().mk_const(C_SND, vec![b, nat]);
        let (_, _, ca_pair) = dest_eq_res(&tp, ca_eq.concl, "ca_pair")?;
        let (_, ca_n2_tm) = dest_app_res(&tp, ca_pair, "ca_n2")?;
        let fst_ca = {
            let s1 = tp.app_eq(fst_c, ca_eq);
            let s2 = tp.fst_pair_step(l, b, nat, ct, ca_n2_tm);
            tp.trans(s1, s2)
        };
        let snd_ca = {
            let s1 = tp.app_eq(snd_c, ca_eq);
            let s2 = tp.snd_pair_step(l, b, nat, ct, ca_n2_tm);
            tp.trans(s1, s2)
        };
        let tr = tp.truth(l);
        let h_fst = tp.eq_mp_rev(fst_ca, tr);

        let u_n2 = unfold_const_app_in_tp(core, &mut tp, C_N2, &[], &[])?;
        let snd_ca_2 = tp.trans(snd_ca, u_n2);

        let ln_nil = {
            let r = ref_core(core, &mut tp, prov.list_len_nil)?;
            tp.inst_type(r, vec![(0, hty)])
        };
        let ln_cons = {
            let r = ref_core(core, &mut tp, prov.list_len_cons)?;
            tp.inst_type(r, vec![(0, hty)])
        };
        let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
        let len_t2 = {
            let s1 = tp.inst_term(ln_cons, vec![(0, hty, vt2), (1, lhty, nil_ty)]);
            let s2 = tp.app_eq(suc_c, ln_nil);
            tp.trans(s1, s2)
        };
        let len_args = {
            let s1 = tp.inst_term(ln_cons, vec![(0, hty, vt1), (1, lhty, t2_list)]);
            let s2 = tp.app_eq(suc_c, len_t2);
            tp.trans(s1, s2)
        };
        let snd_ca_2_sym = tp.sym(snd_ca_2);
        let h_len = tp.trans(len_args, snd_ca_2_sym);

        let (_, _, rhs_final) = dest_eq_res(&tp, eq2.concl, "ty_wf_fun rhs_final")?;
        let (_, la_tm) = dest_and_tm(&tp, rhs_final)?;
        let (la_fn, map_tm) = dest_app_res(&tp, la_tm, "la_tm")?;
        let (_, la_pred) = dest_app_res(&tp, la_fn, "la_pred")?;
        let (map_f, _) = dest_app_res(&tp, map_tm, "map_tm")?;
        let (_, map_fn) = dest_app_res(&tp, map_f, "map_fn")?;

        let u_map = unfold_const_app_in_tp(
            core,
            &mut tp,
            C_LIST_MAP,
            &[(0, hty), (1, b)],
            &[map_fn, args_list],
        )?;
        let (_, _, um_rhs) = dest_eq_res(&tp, u_map.concl, "um_rhs")?;
        let (uf1, _) = dest_app_res(&tp, um_rhs, "uf1")?;
        let (uf2, ustep) = dest_app_res(&tp, uf1, "uf2")?;
        let (_, ubase) = dest_app_res(&tp, uf2, "uf3")?;
        let fnil = {
            let r = ref_core(core, &mut tp, nl.list_fold_nil)?;
            tp.inst_type(r, vec![(0, hty), (1, lb)])
        };
        let fcons = {
            let r = ref_core(core, &mut tp, nl.list_fold_cons)?;
            tp.inst_type(r, vec![(0, hty), (1, lb)])
        };
        let ufn_ty = {
            let ll = tp.arena_mut().ty_fun(lb, lb);
            tp.arena_mut().ty_fun(hty, ll)
        };

        let s1 = tp.inst_term(
            fcons,
            vec![
                (0, lb, ubase),
                (1, ufn_ty, ustep),
                (2, hty, vt1),
                (3, lhty, t2_list),
            ],
        );
        let (_, _, s1_rhs) = dest_eq_res(&tp, s1.concl, "s1")?;
        let (_, fold_t2) = dest_app_res(&tp, s1_rhs, "s1_f")?;
        let s1_bt = tp.beta_n(ustep, &[vt1, fold_t2]);

        let s2 = tp.inst_term(
            fcons,
            vec![
                (0, lb, ubase),
                (1, ufn_ty, ustep),
                (2, hty, vt2),
                (3, lhty, nil_ty),
            ],
        );
        let (_, _, s2_rhs) = dest_eq_res(&tp, s2.concl, "s2")?;
        let (_, fold_nil) = dest_app_res(&tp, s2_rhs, "s2_f")?;
        let s2_bt = tp.beta_n(ustep, &[vt2, fold_nil]);
        let s3 = tp.inst_term(fnil, vec![(0, lb, ubase), (1, ufn_ty, ustep)]);

        let cons_b = tp.arena_mut().mk_const(C_CONS, vec![b]);
        let m1_tm = tp.arena_mut().mk_app(map_fn, vt1);
        let m2_tm = tp.arena_mut().mk_app(map_fn, vt2);
        let r_m1 = tp.refl(m1_tm);
        let r_m2 = tp.refl(m2_tm);
        let c2_rw = tp.app2_eq(cons_b, r_m2, s3);
        let s23 = tp.trans_chain(&[s2, s2_bt, c2_rw]);
        let c1_rw = tp.app2_eq(cons_b, r_m1, s23);
        let map_eq = tp.trans_chain(&[u_map, s1, s1_bt, c1_rw]);

        let h1 = mk_ty_wf(tp.arena_mut(), vsig, vt1);
        let h2 = mk_ty_wf(tp.arena_mut(), vsig, vt2);
        let u_t1 = unfold_const_app_in_tp(core, &mut tp, C_TY_WF, &[], &[vsig, vt1])?;
        let u_t2 = unfold_const_app_in_tp(core, &mut tp, C_TY_WF, &[], &[vsig, vt2])?;
        let a_h1 = tp.assume(h1);
        let a_h2 = tp.assume(h2);
        let p_t1 = tp.eq_mp(u_t1, a_h1);
        let p_t2 = tp.eq_mp(u_t2, a_h2);

        let nil_b = mk_nil(tp.arena_mut(), b);
        let l2_b = mk_cons(tp.arena_mut(), b, m2_tm, nil_b);
        let an = {
            let r = ref_core(core, &mut tp, prov.list_all_nil)?;
            tp.inst_type(r, vec![(0, b)])
        };
        let ac = {
            let r = ref_core(core, &mut tp, prov.list_all_cons)?;
            tp.inst_type(r, vec![(0, b)])
        };
        let bb = tp.arena_mut().ty_fun(b, b);

        let an_i = tp.inst_term(an, vec![(0, bb, la_pred)]);
        let p_all_nil = tp.eq_mp_rev(an_i, tr);
        let bt_m2 = tp.beta(la_pred, m2_tm);
        let p_m2_app = tp.eq_mp_rev(bt_m2, p_t2);
        let ac_2 = tp.inst_term(ac, vec![(0, bb, la_pred), (1, b, m2_tm), (2, lb, nil_b)]);
        let cj_2 = tp.conj(l, p_m2_app, p_all_nil);
        let p_all_2 = tp.eq_mp_rev(ac_2, cj_2);

        let bt_m1 = tp.beta(la_pred, m1_tm);
        let p_m1_app = tp.eq_mp_rev(bt_m1, p_t1);
        let ac_1 = tp.inst_term(ac, vec![(0, bb, la_pred), (1, b, m1_tm), (2, lb, l2_b)]);
        let cj_1 = tp.conj(l, p_m1_app, p_all_2);
        let p_all_1 = tp.eq_mp_rev(ac_1, cj_1);

        let la_rw = tp.app_eq(la_fn, map_eq);
        let h_all = tp.eq_mp_rev(la_rw, p_all_1);
        let cj_ok = tp.conj(l, h_fst, h_len);
        let cj = tp.conj(l, cj_ok, h_all);
        let res = tp.eq_mp_rev(eq2, cj);
        let _ = tp.disch_many(l, &[h1, h2], res);
        admit_tp(core, &tp, "rh_ty_wf_fun")?
    };

    let proj_conj_5 = |tp: &mut TheoryProof<'_>, step: Step, idx: usize| -> Step {
        match idx {
            0 => tp.conj_l(l, step),
            1 => {
                let r1 = tp.conj_r(l, step);
                tp.conj_l(l, r1)
            }
            2 => {
                let r1 = tp.conj_r(l, step);
                let r2 = tp.conj_r(l, r1);
                tp.conj_l(l, r2)
            }
            3 => {
                let r1 = tp.conj_r(l, step);
                let r2 = tp.conj_r(l, r1);
                let r3 = tp.conj_r(l, r2);
                tp.conj_l(l, r3)
            }
            _ => {
                let r1 = tp.conj_r(l, step);
                let r2 = tp.conj_r(l, r1);
                let r3 = tp.conj_r(l, r2);
                tp.conj_r(l, r3)
            }
        }
    };

    // 9. `tm_has_ty_bvar`
    let tm_has_ty_bvar = {
        let mut a = TheoryArena::new();
        register_prov_holw_v2_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let b = a.ty_bool();
        let hty = ty_hty(&mut a);
        let lhty = ty_list(&mut a, hty);
        let htm = ty_htm(&mut a);
        let sig = ty_sig(&mut a);
        let rel_ty = {
            let tb = a.ty_fun(hty, b);
            let htb = a.ty_fun(htm, tb);
            a.ty_fun(lhty, htb)
        };
        let vsig = a.mk_fvar(0, sig);
        let venv = a.mk_fvar(1, lhty);
        let vi = a.mk_fvar(2, nat);
        let vty = a.mk_fvar(3, hty);
        let vr = a.mk_fvar(4, rel_ty);
        let bv = mk_htm_bvar(&mut a, vi, vty);
        let opt_ty = ty_pair(&mut a, b, hty);
        let h1 = mk_ty_wf(&mut a, vsig, vty);
        let h2 = {
            let nth = mk_list_nth(&mut a, hty, venv, vi);
            let ct = mk_c_true(&mut a);
            let p = mk_pair(&mut a, b, hty, ct, vty);
            a.mk_eq_typed(opt_ty, nth, p)
        };
        let mut tp = TheoryProof::new(&mut a);
        let u = unfold_const_app_in_tp(core, &mut tp, C_TM_HAS_TY, &[], &[vsig, venv, bv, vty])?;
        let (_, _, u_rhs) = dest_eq_res(&tp, u.concl, "ht_bvar u")?;
        let (_, lam_r) = dest_app_res(&tp, u_rhs, "ht_bvar all")?;
        let bt = tp.beta(lam_r, vr);
        let (_, _, body_r) = dest_eq_res(&tp, bt.concl, "ht_bvar bt")?;
        let (imp_f, _) = dest_app_res(&tp, body_r, "ht_bvar imp")?;
        let (_, closed_r) = dest_app_res(&tp, imp_f, "ht_bvar closed")?;
        let a_cl = tp.assume(closed_r);
        let c1 = proj_conj_5(&mut tp, a_cl, 0);
        let c1_i = tp.forall_elim_many(l, c1, &[venv, vi, vty]);
        let a1 = tp.assume(h1);
        let a2 = tp.assume(h2);
        let cj = tp.conj(l, a1, a2);
        let r_bv = tp.mp(l, c1_i, cj);
        let imp_r = tp.disch(l, closed_r, r_bv);
        let all_r = tp.forall_intro(l, 4, rel_ty, imp_r);
        let res = tp.eq_mp_rev(u, all_r);
        let _ = tp.disch_many(l, &[h1, h2], res);
        admit_tp(core, &tp, "rh_tm_has_ty_bvar")?
    };

    // 10. `tm_has_ty_fvar`
    let tm_has_ty_fvar = {
        let mut a = TheoryArena::new();
        register_prov_holw_v2_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let b = a.ty_bool();
        let hty = ty_hty(&mut a);
        let lhty = ty_list(&mut a, hty);
        let htm = ty_htm(&mut a);
        let sig = ty_sig(&mut a);
        let rel_ty = {
            let tb = a.ty_fun(hty, b);
            let htb = a.ty_fun(htm, tb);
            a.ty_fun(lhty, htb)
        };
        let vsig = a.mk_fvar(0, sig);
        let venv = a.mk_fvar(1, lhty);
        let vid = a.mk_fvar(2, nat);
        let vty = a.mk_fvar(3, hty);
        let vr = a.mk_fvar(4, rel_ty);
        let fv = mk_htm_fvar(&mut a, vid, vty);
        let h1 = mk_ty_wf(&mut a, vsig, vty);
        let mut tp = TheoryProof::new(&mut a);
        let u = unfold_const_app_in_tp(core, &mut tp, C_TM_HAS_TY, &[], &[vsig, venv, fv, vty])?;
        let (_, _, u_rhs) = dest_eq_res(&tp, u.concl, "ht_fvar u")?;
        let (_, lam_r) = dest_app_res(&tp, u_rhs, "ht_fvar all")?;
        let bt = tp.beta(lam_r, vr);
        let (_, _, body_r) = dest_eq_res(&tp, bt.concl, "ht_fvar bt")?;
        let (imp_f, _) = dest_app_res(&tp, body_r, "ht_fvar imp")?;
        let (_, closed_r) = dest_app_res(&tp, imp_f, "ht_fvar closed")?;
        let a_cl = tp.assume(closed_r);
        let c2 = proj_conj_5(&mut tp, a_cl, 1);
        let c2_i = tp.forall_elim_many(l, c2, &[venv, vid, vty]);
        let a1 = tp.assume(h1);
        let r_fv = tp.mp(l, c2_i, a1);
        let imp_r = tp.disch(l, closed_r, r_fv);
        let all_r = tp.forall_intro(l, 4, rel_ty, imp_r);
        let res = tp.eq_mp_rev(u, all_r);
        let _ = tp.disch(l, h1, res);
        admit_tp(core, &tp, "rh_tm_has_ty_fvar")?
    };

    // 11. `tm_has_ty_app`
    let tm_has_ty_app = {
        let mut a = TheoryArena::new();
        register_prov_holw_v2_sigs(&mut a);
        let b = a.ty_bool();
        let hty = ty_hty(&mut a);
        let lhty = ty_list(&mut a, hty);
        let htm = ty_htm(&mut a);
        let sig = ty_sig(&mut a);
        let rel_ty = {
            let tb = a.ty_fun(hty, b);
            let htb = a.ty_fun(htm, tb);
            a.ty_fun(lhty, htb)
        };
        let vsig = a.mk_fvar(0, sig);
        let venv = a.mk_fvar(1, lhty);
        let vf = a.mk_fvar(2, htm);
        let vx = a.mk_fvar(3, htm);
        let vdom = a.mk_fvar(4, hty);
        let vcod = a.mk_fvar(5, hty);
        let vr = a.mk_fvar(6, rel_ty);
        let fty = mk_hty_fun(&mut a, vdom, vcod);
        let app_fx = mk_htm_app(&mut a, vf, vx);
        let h1 = mk_tm_has_ty(&mut a, vsig, venv, vf, fty);
        let h2 = mk_tm_has_ty(&mut a, vsig, venv, vx, vdom);
        let mut tp = TheoryProof::new(&mut a);
        let u1 = unfold_const_app_in_tp(core, &mut tp, C_TM_HAS_TY, &[], &[vsig, venv, vf, fty])?;
        let u2 = unfold_const_app_in_tp(core, &mut tp, C_TM_HAS_TY, &[], &[vsig, venv, vx, vdom])?;
        let u3 =
            unfold_const_app_in_tp(core, &mut tp, C_TM_HAS_TY, &[], &[vsig, venv, app_fx, vcod])?;
        let (_, _, u3_rhs) = dest_eq_res(&tp, u3.concl, "ht_app u3")?;
        let (_, lam_r) = dest_app_res(&tp, u3_rhs, "ht_app all")?;
        let bt = tp.beta(lam_r, vr);
        let (_, _, body_r) = dest_eq_res(&tp, bt.concl, "ht_app bt")?;
        let (imp_f, _) = dest_app_res(&tp, body_r, "ht_app imp")?;
        let (_, closed_r) = dest_app_res(&tp, imp_f, "ht_app closed")?;
        let a_cl = tp.assume(closed_r);
        let a1 = tp.assume(h1);
        let a2 = tp.assume(h2);
        let e1 = tp.eq_mp(u1, a1);
        let e2 = tp.eq_mp(u2, a2);
        let f1 = tp.forall_elim(l, e1, vr);
        let f2 = tp.forall_elim(l, e2, vr);
        let rf = tp.mp(l, f1, a_cl);
        let rx = tp.mp(l, f2, a_cl);
        let c4 = proj_conj_5(&mut tp, a_cl, 3);
        let c4_i = tp.forall_elim_many(l, c4, &[venv, vf, vx, vdom, vcod]);
        let cj = tp.conj(l, rf, rx);
        let r_app = tp.mp(l, c4_i, cj);
        let imp_r = tp.disch(l, closed_r, r_app);
        let all_r = tp.forall_intro(l, 6, rel_ty, imp_r);
        let res = tp.eq_mp_rev(u3, all_r);
        let _ = tp.disch_many(l, &[h1, h2], res);
        admit_tp(core, &tp, "rh_tm_has_ty_app")?
    };

    // 12. `tm_has_ty_abs`
    let tm_has_ty_abs = {
        let mut a = TheoryArena::new();
        register_prov_holw_v2_sigs(&mut a);
        let b = a.ty_bool();
        let hty = ty_hty(&mut a);
        let lhty = ty_list(&mut a, hty);
        let htm = ty_htm(&mut a);
        let sig = ty_sig(&mut a);
        let rel_ty = {
            let tb = a.ty_fun(hty, b);
            let htb = a.ty_fun(htm, tb);
            a.ty_fun(lhty, htb)
        };
        let vsig = a.mk_fvar(0, sig);
        let venv = a.mk_fvar(1, lhty);
        let vdom = a.mk_fvar(2, hty);
        let vbody = a.mk_fvar(3, htm);
        let vcod = a.mk_fvar(4, hty);
        let vr = a.mk_fvar(5, rel_ty);
        let env2 = mk_cons(&mut a, hty, vdom, venv);
        let abs_t = mk_htm_abs(&mut a, vdom, vbody);
        let fty = mk_hty_fun(&mut a, vdom, vcod);
        let h1 = mk_ty_wf(&mut a, vsig, vdom);
        let h2 = mk_tm_has_ty(&mut a, vsig, env2, vbody, vcod);
        let mut tp = TheoryProof::new(&mut a);
        let u2 =
            unfold_const_app_in_tp(core, &mut tp, C_TM_HAS_TY, &[], &[vsig, env2, vbody, vcod])?;
        let u3 =
            unfold_const_app_in_tp(core, &mut tp, C_TM_HAS_TY, &[], &[vsig, venv, abs_t, fty])?;
        let (_, _, u3_rhs) = dest_eq_res(&tp, u3.concl, "ht_abs u3")?;
        let (_, lam_r) = dest_app_res(&tp, u3_rhs, "ht_abs all")?;
        let bt = tp.beta(lam_r, vr);
        let (_, _, body_r) = dest_eq_res(&tp, bt.concl, "ht_abs bt")?;
        let (imp_f, _) = dest_app_res(&tp, body_r, "ht_abs imp")?;
        let (_, closed_r) = dest_app_res(&tp, imp_f, "ht_abs closed")?;
        let a_cl = tp.assume(closed_r);
        let a1 = tp.assume(h1);
        let a2 = tp.assume(h2);
        let e2 = tp.eq_mp(u2, a2);
        let f2 = tp.forall_elim(l, e2, vr);
        let rb = tp.mp(l, f2, a_cl);
        let c5 = proj_conj_5(&mut tp, a_cl, 4);
        let c5_i = tp.forall_elim_many(l, c5, &[venv, vdom, vbody, vcod]);
        let cj = tp.conj(l, a1, rb);
        let r_abs = tp.mp(l, c5_i, cj);
        let imp_r = tp.disch(l, closed_r, r_abs);
        let all_r = tp.forall_intro(l, 5, rel_ty, imp_r);
        let res = tp.eq_mp_rev(u3, all_r);
        let _ = tp.disch_many(l, &[h1, h2], res);
        admit_tp(core, &tp, "rh_tm_has_ty_abs")?
    };

    // 13. `tm_has_ty_eq_const`
    let tm_has_ty_eq_const = {
        let mut a = TheoryArena::new();
        register_prov_holw_v2_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let b = a.ty_bool();
        let hty = ty_hty(&mut a);
        let lhty = ty_list(&mut a, hty);
        let htm = ty_htm(&mut a);
        let sig = ty_sig(&mut a);
        let rel_ty = {
            let tb = a.ty_fun(hty, b);
            let htb = a.ty_fun(htm, tb);
            a.ty_fun(lhty, htb)
        };
        let vsig = a.mk_fvar(0, sig);
        let venv = a.mk_fvar(1, lhty);
        let vty = a.mk_fvar(2, hty);
        let vr = a.mk_fvar(3, rel_ty);
        let nz = mk_nat_zero(&mut a);
        let n1 = mk_nat_lit(&mut a, 1);
        let nil_ty = mk_nil(&mut a, hty);
        let tys1 = mk_cons(&mut a, hty, vty, nil_ty);
        let eq_c = mk_htm_const(&mut a, nz, tys1);
        let hbool = mk_hty_bool(&mut a);
        let ty_b = mk_hty_fun(&mut a, vty, hbool);
        let eq_ty = mk_hty_fun(&mut a, vty, ty_b);
        let h1 = mk_ty_wf(&mut a, vsig, vty);
        let mut tp = TheoryProof::new(&mut a);

        let u_cs = unfold_const_app_in_tp(core, &mut tp, C_SIG_CONST_SIG, &[], &[vsig, nz])?;
        let (_, _, cs_rhs) = dest_eq_res(&tp, u_cs.concl, "cs_rhs")?;
        let (cs_f1, cs_else1) = dest_app_res(&tp, cs_rhs, "cs1")?;
        let (_, cs_then1) = dest_app_res(&tp, cs_f1, "cs1t")?;
        let ar_ty = ty_pair(tp.arena_mut(), nat, hty);
        let opt_ar = ty_pair(tp.arena_mut(), b, ar_ty);
        let eq_00 = tp.arena_mut().mk_eq_typed(nat, nz, nz);
        let r_nz = tp.refl(nz);
        let cs_ct = cond_if_true(&mut tp, l, opt_ar, eq_00, cs_then1, cs_else1, r_nz);
        let cs_eq = tp.trans(u_cs, cs_ct);
        let (_, _, cs_pair) = dest_eq_res(&tp, cs_eq.concl, "cs_pair")?;
        let (_, ar_pair) = dest_app_res(&tp, cs_pair, "ar_pair")?;
        let (_, sig_ty_tm) = dest_app_res(&tp, ar_pair, "sig_ty_tm")?;
        let ct = mk_c_true(tp.arena_mut());
        let fst_c = tp.arena_mut().mk_const(C_FST, vec![b, ar_ty]);
        let snd_c = tp.arena_mut().mk_const(C_SND, vec![b, ar_ty]);
        let fst_ar = tp.arena_mut().mk_const(C_FST, vec![nat, hty]);
        let snd_ar = tp.arena_mut().mk_const(C_SND, vec![nat, hty]);

        let tr = tp.truth(l);
        let h_lu_fst = {
            let s1 = tp.app_eq(fst_c, cs_eq);
            let s2 = tp.fst_pair_step(l, b, ar_ty, ct, ar_pair);
            let eq = tp.trans(s1, s2);
            tp.eq_mp_rev(eq, tr)
        };
        let lu_snd = {
            let s1 = tp.app_eq(snd_c, cs_eq);
            let s2 = tp.snd_pair_step(l, b, ar_ty, ct, ar_pair);
            tp.trans(s1, s2)
        };
        let c_ar_eq = {
            let s1 = tp.app_eq(fst_ar, lu_snd);
            let s2 = tp.fst_pair_step(l, nat, hty, n1, sig_ty_tm);
            tp.trans(s1, s2)
        };
        let c_st_eq = {
            let s1 = tp.app_eq(snd_ar, lu_snd);
            let s2 = tp.snd_pair_step(l, nat, hty, n1, sig_ty_tm);
            tp.trans(s1, s2)
        };

        let ln_nil = {
            let r = ref_core(core, &mut tp, prov.list_len_nil)?;
            tp.inst_type(r, vec![(0, hty)])
        };
        let ln_cons = {
            let r = ref_core(core, &mut tp, prov.list_len_cons)?;
            tp.inst_type(r, vec![(0, hty)])
        };
        let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
        let len_1 = {
            let s1 = tp.inst_term(ln_cons, vec![(0, hty, vty), (1, lhty, nil_ty)]);
            let s2 = tp.app_eq(suc_c, ln_nil);
            tp.trans(s1, s2)
        };
        let c_ar_sym = tp.sym(c_ar_eq);
        let h_len = tp.trans(len_1, c_ar_sym);

        let tywf_sig = {
            let c = tp.arena_mut().mk_const0(C_TY_WF);
            tp.arena_mut().mk_app(c, vsig)
        };
        let tywf_pty = tp.arena_mut().ty_fun(hty, b);
        let an = {
            let r = ref_core(core, &mut tp, prov.list_all_nil)?;
            tp.inst_type(r, vec![(0, hty)])
        };
        let ac = {
            let r = ref_core(core, &mut tp, prov.list_all_cons)?;
            tp.inst_type(r, vec![(0, hty)])
        };
        let an_i = tp.inst_term(an, vec![(0, tywf_pty, tywf_sig)]);
        let h_all_nil = tp.eq_mp_rev(an_i, tr);
        let a_h1 = tp.assume(h1);
        let cj_a = tp.conj(l, a_h1, h_all_nil);
        let ac_i = tp.inst_term(ac, vec![(0, tywf_pty, tywf_sig), (1, hty, vty), (2, lhty, nil_ty)]);
        let h_all = tp.eq_mp_rev(ac_i, cj_a);

        let c_tsl = tp.arena_mut().mk_const0(C_TY_SUBST_LIST);
        let tsl_tys = tp.arena_mut().mk_app(c_tsl, tys1);
        let tsl_rw_st = tp.app_eq(tsl_tys, c_st_eq);
        let u_tsl_0 = unfold_const_app_in_tp(core, &mut tp, C_TY_SUBST_LIST, &[], &[tys1, sig_ty_tm])?;
        let (_, _, tsl0_rhs) = dest_eq_res(&tp, u_tsl_0.concl, "tsl0")?;
        let (rec_tsl, _) = dest_app_res(&tp, tsl0_rhs, "rec_tsl")?;
        let (r1_t, fa_t) = dest_app_res(&tp, rec_tsl, "fa_t")?;
        let (_, fv_t) = dest_app_res(&tp, r1_t, "fv_t")?;
        let fv_t_ty = tp.arena_mut().ty_fun(nat, hty);
        let fa_t_ty = {
            let t1 = tp.arena_mut().ty_fun(lhty, hty);
            let t2 = tp.arena_mut().ty_fun(lhty, t1);
            tp.arena_mut().ty_fun(nat, t2)
        };
        let hrv = {
            let r = ref_core(core, &mut tp, prov.hty_rec_var)?;
            tp.inst_type(r, vec![(0, hty)])
        };
        let hra = {
            let r = ref_core(core, &mut tp, prov.hty_rec_app)?;
            tp.inst_type(r, vec![(0, hty)])
        };
        let n0_hty = {
            let r = ref_core(core, &mut tp, prov.list_nth_zero)?;
            tp.inst_type(r, vec![(0, hty)])
        };
        let fnil_h = {
            let r = ref_core(core, &mut tp, nl.list_fold_nil)?;
            tp.inst_type(r, vec![(0, hty), (1, lhty)])
        };
        let fcons_h = {
            let r = ref_core(core, &mut tp, nl.list_fold_cons)?;
            tp.inst_type(r, vec![(0, hty), (1, lhty)])
        };
        let map_fn_ty = {
            let ll = tp.arena_mut().ty_fun(lhty, lhty);
            tp.arena_mut().ty_fun(hty, ll)
        };

        let v0_ty = mk_hty_var(tp.arena_mut(), nz);
        let rec_v0 = {
            let s1 = tp.inst_term(hrv, vec![(0, fv_t_ty, fv_t), (1, fa_t_ty, fa_t), (2, nat, nz)]);
            let bt = tp.beta(fv_t, nz);
            let s12 = tp.trans(s1, bt);
            let (_, _, cond_tm) = dest_eq_res(&tp, s12.concl, "rv0 cond")?;
            let (cf1, c_else) = dest_app_res(&tp, cond_tm, "rv0 c1")?;
            let (cf2, c_then) = dest_app_res(&tp, cf1, "rv0 c2")?;
            let (_, c_pred) = dest_app_res(&tp, cf2, "rv0 c3")?;
            let nth_eq = tp.inst_term(n0_hty, vec![(0, hty, vty), (1, lhty, nil_ty)]);
            let fst_h = tp.arena_mut().mk_const(C_FST, vec![b, hty]);
            let snd_h = tp.arena_mut().mk_const(C_SND, vec![b, hty]);
            let f_eq = {
                let a = tp.app_eq(fst_h, nth_eq);
                let b_s = tp.fst_pair_step(l, b, hty, ct, vty);
                tp.trans(a, b_s)
            };
            let h_c = tp.eq_mp_rev(f_eq, tr);
            let ct_s = cond_if_true(&mut tp, l, hty, c_pred, c_then, c_else, h_c);
            let snd_s = {
                let a = tp.app_eq(snd_h, nth_eq);
                let b_s = tp.snd_pair_step(l, b, hty, ct, vty);
                tp.trans(a, b_s)
            };
            tp.trans_chain(&[s12, ct_s, snd_s])
        };

        let rec_bool = {
            let u_hb = unfold_const_app_in_tp(core, &mut tp, C_HTY_BOOL, &[], &[])?;
            let rw = tp.app_eq(rec_tsl, u_hb);
            let s1 = tp.inst_term(
                hra,
                vec![(0, fv_t_ty, fv_t), (1, fa_t_ty, fa_t), (2, nat, nz), (3, lhty, nil_ty)],
            );
            let (_, _, fa_app) = dest_eq_res(&tp, s1.concl, "rb s1")?;
            let (_, map_nil) = dest_app_res(&tp, fa_app, "rb fa2")?;
            let bt = tp.beta_n(fa_t, &[nz, nil_ty, map_nil]);
            let s2 = tp.trans_chain(&[rw, s1, bt]);
            let (mf, _) = dest_app_res(&tp, map_nil, "rb mf")?;
            let (_, map_fn) = dest_app_res(&tp, mf, "rb mfn")?;
            let um = unfold_const_app_in_tp(
                core,
                &mut tp,
                C_LIST_MAP,
                &[(0, hty), (1, hty)],
                &[map_fn, nil_ty],
            )?;
            let (_, _, um_r) = dest_eq_res(&tp, um.concl, "rb um")?;
            let (uf1, _) = dest_app_res(&tp, um_r, "rb uf1")?;
            let (uf2, ustep) = dest_app_res(&tp, uf1, "rb uf2")?;
            let (_, ubase) = dest_app_res(&tp, uf2, "rb uf3")?;
            let fi = tp.inst_term(fnil_h, vec![(0, lhty, ubase), (1, map_fn_ty, ustep)]);
            let m_nil = tp.trans(um, fi);
            let hty_app_0 = {
                let c = tp.arena_mut().mk_const0(C_HTY_APP);
                tp.arena_mut().mk_app(c, nz)
            };
            let ap_eq = tp.app_eq(hty_app_0, m_nil);
            let u_hb_sym = tp.sym(u_hb);
            tp.trans_chain(&[s2, ap_eq, u_hb_sym])
        };

        let rec_fun = |tp: &mut TheoryProof<'_>,
                       ta: TermId,
                       tb: TermId,
                       eq_a: Step,
                       eq_b: Step|
         -> Result<Step, String> {
            let u_hf = unfold_const_app_in_tp(core, tp, C_HTY_FUN, &[], &[ta, tb])?;
            let l2 = mk_cons(tp.arena_mut(), hty, tb, nil_ty);
            let l12 = mk_cons(tp.arena_mut(), hty, ta, l2);
            let rw = tp.app_eq(rec_tsl, u_hf);
            let s1 = tp.inst_term(
                hra,
                vec![(0, fv_t_ty, fv_t), (1, fa_t_ty, fa_t), (2, nat, n1), (3, lhty, l12)],
            );
            let (_, _, fa_app) = dest_eq_res(tp, s1.concl, "rf s1")?;
            let (_, map_l12) = dest_app_res(tp, fa_app, "rf fa2")?;
            let bt = tp.beta_n(fa_t, &[n1, l12, map_l12]);
            let s2 = tp.trans_chain(&[rw, s1, bt]);
            let (mf, _) = dest_app_res(tp, map_l12, "rf mf")?;
            let (_, map_fn) = dest_app_res(tp, mf, "rf mfn")?;
            let um = unfold_const_app_in_tp(
                core,
                tp,
                C_LIST_MAP,
                &[(0, hty), (1, hty)],
                &[map_fn, l12],
            )?;
            let (_, _, um_r) = dest_eq_res(tp, um.concl, "rf um")?;
            let (uf1, _) = dest_app_res(tp, um_r, "rf uf1")?;
            let (uf2, ustep) = dest_app_res(tp, uf1, "rf uf2")?;
            let (_, ubase) = dest_app_res(tp, uf2, "rf uf3")?;

            let c1 = tp.inst_term(
                fcons_h,
                vec![(0, lhty, ubase), (1, map_fn_ty, ustep), (2, hty, ta), (3, lhty, l2)],
            );
            let (_, _, c1_r) = dest_eq_res(tp, c1.concl, "rf c1")?;
            let (_, fold2) = dest_app_res(tp, c1_r, "rf c1f")?;
            let c1_bt = tp.beta_n(ustep, &[ta, fold2]);

            let c2 = tp.inst_term(
                fcons_h,
                vec![(0, lhty, ubase), (1, map_fn_ty, ustep), (2, hty, tb), (3, lhty, nil_ty)],
            );
            let (_, _, c2_r) = dest_eq_res(tp, c2.concl, "rf c2")?;
            let (_, fold0) = dest_app_res(tp, c2_r, "rf c2f")?;
            let c2_bt = tp.beta_n(ustep, &[tb, fold0]);
            let c3 = tp.inst_term(fnil_h, vec![(0, lhty, ubase), (1, map_fn_ty, ustep)]);

            let cons_h = tp.arena_mut().mk_const(C_CONS, vec![hty]);
            let l2_rw = tp.app2_eq(cons_h, eq_b, c3);
            let l2_eq = tp.trans_chain(&[c2, c2_bt, l2_rw]);
            let l12_rw = tp.app2_eq(cons_h, eq_a, l2_eq);
            let l12_eq = tp.trans_chain(&[um, c1, c1_bt, l12_rw]);
            let (_, _, a_p) = dest_eq_res(tp, eq_a.concl, "rf ap")?;
            let (_, _, b_p) = dest_eq_res(tp, eq_b.concl, "rf bp")?;
            let u_hf_p = unfold_const_app_in_tp(core, tp, C_HTY_FUN, &[], &[a_p, b_p])?;
            let hty_app_1 = {
                let c = tp.arena_mut().mk_const0(C_HTY_APP);
                tp.arena_mut().mk_app(c, n1)
            };
            let ap_eq = tp.app_eq(hty_app_1, l12_eq);
            let u_hf_p_sym = tp.sym(u_hf_p);
            Ok(tp.trans_chain(&[s2, ap_eq, u_hf_p_sym]))
        };

        let v0_b = mk_hty_fun(tp.arena_mut(), v0_ty, hbool);
        let rec_v0_b = rec_fun(&mut tp, v0_ty, hbool, rec_v0, rec_bool)?;
        let rec_full = rec_fun(&mut tp, v0_ty, v0_b, rec_v0, rec_v0_b)?;
        let tsl_eq = tp.trans_chain(&[tsl_rw_st, u_tsl_0, rec_full]);

        let u_ht =
            unfold_const_app_in_tp(core, &mut tp, C_TM_HAS_TY, &[], &[vsig, venv, eq_c, eq_ty])?;
        let (_, _, u_rhs) = dest_eq_res(&tp, u_ht.concl, "eq_c u")?;
        let (_, lam_r) = dest_app_res(&tp, u_rhs, "eq_c all")?;
        let bt = tp.beta(lam_r, vr);
        let (_, _, body_r) = dest_eq_res(&tp, bt.concl, "eq_c bt")?;
        let (imp_f, _) = dest_app_res(&tp, body_r, "eq_c imp")?;
        let (_, closed_r) = dest_app_res(&tp, imp_f, "eq_c closed")?;
        let a_cl = tp.assume(closed_r);
        let c3 = proj_conj_5(&mut tp, a_cl, 2);
        let c3_i = tp.forall_elim_many(l, c3, &[venv, nz, tys1]);
        let cj2 = tp.conj(l, h_len, h_all);
        let cj1 = tp.conj(l, h_lu_fst, cj2);
        let r_const_raw = tp.mp(l, c3_i, cj1);
        let r_fn = mk_app2(tp.arena_mut(), vr, venv, eq_c);
        let r_rw = tp.app_eq(r_fn, tsl_eq);
        let r_const = tp.eq_mp(r_rw, r_const_raw);
        let imp_r = tp.disch(l, closed_r, r_const);
        let all_r = tp.forall_intro(l, 3, rel_ty, imp_r);
        let res = tp.eq_mp_rev(u_ht, all_r);
        let _ = tp.disch(l, h1, res);
        admit_tp(core, &tp, "rh_tm_has_ty_eq_const")?
    };

    // 14. `tm_has_ty_eq`
    let tm_has_ty_eq = {
        let mut a = TheoryArena::new();
        register_prov_holw_v2_sigs(&mut a);
        let hty = ty_hty(&mut a);
        let lhty = ty_list(&mut a, hty);
        let htm = ty_htm(&mut a);
        let sig = ty_sig(&mut a);
        let vsig = a.mk_fvar(0, sig);
        let venv = a.mk_fvar(1, lhty);
        let vty = a.mk_fvar(2, hty);
        let vt1 = a.mk_fvar(3, htm);
        let vt2 = a.mk_fvar(4, htm);
        let hbool = mk_hty_bool(&mut a);
        let h1 = mk_ty_wf(&mut a, vsig, vty);
        let h2 = mk_tm_has_ty(&mut a, vsig, venv, vt1, vty);
        let h3 = mk_tm_has_ty(&mut a, vsig, venv, vt2, vty);
        let mut tp = TheoryProof::new(&mut a);
        let heqc = ref_core(core, &mut tp, tm_has_ty_eq_const)?;
        let happ = ref_core(core, &mut tp, tm_has_ty_app)?;
        let nz = mk_nat_zero(tp.arena_mut());
        let nil_ty = mk_nil(tp.arena_mut(), hty);
        let tys1 = mk_cons(tp.arena_mut(), hty, vty, nil_ty);
        let eq_c = mk_htm_const(tp.arena_mut(), nz, tys1);
        let ty_b = mk_hty_fun(tp.arena_mut(), vty, hbool);
        let a1 = tp.assume(h1);
        let a2 = tp.assume(h2);
        let a3 = tp.assume(h3);
        let heqc_i = tp.inst_term(heqc, vec![(0, sig, vsig), (1, lhty, venv), (2, hty, vty)]);
        let p_eqc = tp.mp(l, heqc_i, a1);
        let happ1 = tp.inst_term(
            happ,
            vec![(0, sig, vsig), (1, lhty, venv), (2, htm, eq_c), (3, htm, vt1), (4, hty, vty), (5, hty, ty_b)],
        );
        let p_app1 = tp.mp_many(l, happ1, &[p_eqc, a2]);
        let eq_t1 = mk_htm_app(tp.arena_mut(), eq_c, vt1);
        let happ2 = tp.inst_term(
            happ,
            vec![(0, sig, vsig), (1, lhty, venv), (2, htm, eq_t1), (3, htm, vt2), (4, hty, vty), (5, hty, hbool)],
        );
        let p_app2 = tp.mp_many(l, happ2, &[p_app1, a3]);
        let u_eq = unfold_const_app_in_tp(core, &mut tp, C_HTM_EQ, &[], &[vty, vt1, vt2])?;
        let c_ht = tp.arena_mut().mk_const0(C_TM_HAS_TY);
        let ht_fn = mk_app2(tp.arena_mut(), c_ht, vsig, venv);
        let s1 = tp.app_eq(ht_fn, u_eq);
        let r_hb = tp.refl(hbool);
        let rw = tp.mk_comb(s1, r_hb);
        let res = tp.eq_mp_rev(rw, p_app2);
        let _ = tp.disch_many(l, &[h1, h2, h3], res);
        admit_tp(core, &tp, "rh_tm_has_ty_eq")?
    };

    // 15. `tm_has_ty_true`
    let tm_has_ty_true = {
        let mut a = TheoryArena::new();
        register_prov_holw_v2_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let hty = ty_hty(&mut a);
        let lhty = ty_list(&mut a, hty);
        let htm = ty_htm(&mut a);
        let sig = ty_sig(&mut a);
        let vsig = a.mk_fvar(0, sig);
        let venv = a.mk_fvar(1, lhty);
        let hbool = mk_hty_bool(&mut a);
        let bb = mk_hty_fun(&mut a, hbool, hbool);
        let nz = mk_nat_zero(&mut a);
        let bv0 = mk_htm_bvar(&mut a, nz, hbool);
        let id_tm = mk_htm_abs(&mut a, hbool, bv0);
        let mut tp = TheoryProof::new(&mut a);

        let wf_b = {
            let r = ref_core(core, &mut tp, ty_wf_bool)?;
            tp.inst_term(r, vec![(0, sig, vsig)])
        };
        let wf_bb = {
            let r = ref_core(core, &mut tp, ty_wf_fun)?;
            let i = tp.inst_term(r, vec![(0, sig, vsig), (1, hty, hbool), (2, hty, hbool)]);
            tp.mp_many(l, i, &[wf_b, wf_b])
        };
        let env1 = mk_cons(tp.arena_mut(), hty, hbool, venv);
        let n0 = {
            let r = ref_core(core, &mut tp, prov.list_nth_zero)?;
            tp.inst_type(r, vec![(0, hty)])
        };
        let nth0 = tp.inst_term(n0, vec![(0, hty, hbool), (1, lhty, venv)]);
        let p_bv0 = {
            let r = ref_core(core, &mut tp, tm_has_ty_bvar)?;
            let i = tp.inst_term(r, vec![(0, sig, vsig), (1, lhty, env1), (2, nat, nz), (3, hty, hbool)]);
            tp.mp_many(l, i, &[wf_b, nth0])
        };
        let p_id = {
            let r = ref_core(core, &mut tp, tm_has_ty_abs)?;
            let i = tp.inst_term(r, vec![(0, sig, vsig), (1, lhty, venv), (2, hty, hbool), (3, htm, bv0), (4, hty, hbool)]);
            tp.mp_many(l, i, &[wf_b, p_bv0])
        };
        let p_eq = {
            let r = ref_core(core, &mut tp, tm_has_ty_eq)?;
            let i = tp.inst_term(r, vec![(0, sig, vsig), (1, lhty, venv), (2, hty, bb), (3, htm, id_tm), (4, htm, id_tm)]);
            tp.mp_many(l, i, &[wf_bb, p_id, p_id])
        };
        let u_tr = unfold_const_app_in_tp(core, &mut tp, C_HTM_TRUE, &[], &[])?;
        let c_ht = tp.arena_mut().mk_const0(C_TM_HAS_TY);
        let ht_fn = mk_app2(tp.arena_mut(), c_ht, vsig, venv);
        let s1 = tp.app_eq(ht_fn, u_tr);
        let r_hb = tp.refl(hbool);
        let rw = tp.mk_comb(s1, r_hb);
        let _ = tp.eq_mp_rev(rw, p_eq);
        admit_tp(core, &tp, "rh_tm_has_ty_true")?
    };

    // 16. `tm_has_ty_weaken_env`
    let tm_has_ty_weaken_env = {
        let mut a = TheoryArena::new();
        register_prov_holw_v2_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let b = a.ty_bool();
        let hty = ty_hty(&mut a);
        let lhty = ty_list(&mut a, hty);
        let htm = ty_htm(&mut a);
        let sig = ty_sig(&mut a);
        let rel_ty = {
            let tb = a.ty_fun(hty, b);
            let htb = a.ty_fun(htm, tb);
            a.ty_fun(lhty, htb)
        };
        let vsig = a.mk_fvar(0, sig);
        let venv0 = a.mk_fvar(1, lhty);
        let vt0 = a.mk_fvar(2, htm);
        let vty0 = a.mk_fvar(3, hty);
        let mut tp = TheoryProof::new(&mut a);

        let nth_app_ok = {
            let opt_ty = ty_pair(tp.arena_mut(), b, hty);
            let ct = mk_c_true(tp.arena_mut());
            let ve = tp.arena_mut().mk_fvar(20, lhty);
            let vi = tp.arena_mut().mk_fvar(21, nat);
            let vext = tp.arena_mut().mk_fvar(22, lhty);
            let vty = tp.arena_mut().mk_fvar(23, hty);
            let mk_body = |a: &mut HolArena, env_t: TermId| -> TermId {
                let p_t = mk_pair(a, b, hty, ct, vty);
                let nth_1 = mk_list_nth(a, hty, env_t, vi);
                let h1 = a.mk_eq_typed(opt_ty, nth_1, p_t);
                let app_e = mk_append(a, hty, env_t, vext);
                let nth_2 = mk_list_nth(a, hty, app_e, vi);
                let h2 = a.mk_eq_typed(opt_ty, nth_2, p_t);
                let imp = mk_c_imp(a, h1, h2);
                let g1 = mk_c_forall(a, 23, hty, imp);
                let g2 = mk_c_forall(a, 22, lhty, g1);
                mk_c_forall(a, 21, nat, g2)
            };
            let body_e = mk_body(tp.arena_mut(), ve);
            let pred = mk_lam(tp.arena_mut(), 20, lhty, body_e);
            let nil_ty = mk_nil(tp.arena_mut(), hty);
            let tr = tp.truth(l);

            let p_nil = {
                let p_t = mk_pair(tp.arena_mut(), b, hty, ct, vty);
                let nth_1 = mk_list_nth(tp.arena_mut(), hty, nil_ty, vi);
                let h1 = tp.arena_mut().mk_eq_typed(opt_ty, nth_1, p_t);
                let app_e = mk_append(tp.arena_mut(), hty, nil_ty, vext);
                let nth_2 = mk_list_nth(tp.arena_mut(), hty, app_e, vi);
                let h2 = tp.arena_mut().mk_eq_typed(opt_ty, nth_2, p_t);
                let u_nth_1 =
                    unfold_const_app_in_tp(core, &mut tp, C_LIST_NTH, &[(0, hty)], &[nil_ty])?;
                let r_vi0 = tp.refl(vi);
                let u_nth = tp.mk_comb(u_nth_1, r_vi0);
                let (_, _, un_r) = dest_eq_res(&tp, u_nth.concl, "nth nil")?;
                let (fold_tm, _) = dest_app_res(&tp, un_r, "nth nil fold")?;
                let (f1, _) = dest_app_res(&tp, fold_tm, "nth nil f1")?;
                let (f2, ustep) = dest_app_res(&tp, f1, "nth nil f2")?;
                let (_, ubase) = dest_app_res(&tp, f2, "nth nil f3")?;
                let acc_ty = tp.arena_mut().ty_fun(nat, opt_ty);
                let fn_ty = {
                    let aa = tp.arena_mut().ty_fun(acc_ty, acc_ty);
                    tp.arena_mut().ty_fun(hty, aa)
                };
                let fnil = {
                    let r = ref_core(core, &mut tp, nl.list_fold_nil)?;
                    tp.inst_type(r, vec![(0, hty), (1, acc_ty)])
                };
                let f_eq = tp.inst_term(fnil, vec![(0, acc_ty, ubase), (1, fn_ty, ustep)]);
                let r_vi = tp.refl(vi);
                let ap_eq = tp.mk_comb(f_eq, r_vi);
                let bt = tp.beta(ubase, vi);
                let (_, _, bt_r) = dest_eq_res(&tp, bt.concl, "nth nil bt")?;
                let (pf, ps) = dest_app_res(&tp, bt_r, "nth nil pair")?;
                let (_, cf_tm) = dest_app_res(&tp, pf, "nth nil cf")?;
                let nth_eq_f = tp.trans_chain(&[u_nth, ap_eq, bt]);
                let nth_sym = tp.sym(nth_eq_f);
                let a_h1 = tp.assume(h1);
                let eq_pairs = tp.trans(nth_sym, a_h1);
                let fst_c = tp.arena_mut().mk_const(C_FST, vec![b, hty]);
                let f1_s = tp.fst_pair_step(l, b, hty, cf_tm, ps);
                let f1_sym = tp.sym(f1_s);
                let ap_p = tp.app_eq(fst_c, eq_pairs);
                let f2_s = tp.fst_pair_step(l, b, hty, ct, vty);
                let f_eq_t = tp.trans_chain(&[f1_sym, ap_p, f2_s]);
                let t_eq_f = tp.sym(f_eq_t);
                let false_th = tp.eq_mp(t_eq_f, tr);
                let res = tp.false_elim(l, false_th, h2);
                let d = tp.disch(l, h1, res);
                let g1 = tp.forall_intro(l, 23, hty, d);
                let g2 = tp.forall_intro(l, 22, lhty, g1);
                let g3 = tp.forall_intro(l, 21, nat, g2);
                let bt_p = tp.beta(pred, nil_ty);
                tp.eq_mp_rev(bt_p, g3)
            };

            let p_cons = {
                let vh = tp.arena_mut().mk_fvar(24, hty);
                let vt = tp.arena_mut().mk_fvar(25, lhty);
                let cht = mk_cons(tp.arena_mut(), hty, vh, vt);
                let ih_app = tp.arena_mut().mk_app(pred, vt);
                let ih_bt = tp.beta(pred, vt);
                let a_ih = tp.assume(ih_app);
                let ih_body = tp.eq_mp(ih_bt, a_ih);

                let app_cons = {
                    let r = ref_core(core, &mut tp, nl.append_cons)?;
                    tp.inst_type(r, vec![(0, hty)])
                };
                let app_eq = tp.inst_term(app_cons, vec![(0, hty, vh), (1, lhty, vt), (2, lhty, vext)]);
                let nth_c = tp.arena_mut().mk_const(C_LIST_NTH, vec![hty]);
                let n0 = {
                    let r = ref_core(core, &mut tp, prov.list_nth_zero)?;
                    tp.inst_type(r, vec![(0, hty)])
                };
                let ns = {
                    let r = ref_core(core, &mut tp, prov.list_nth_suc)?;
                    tp.inst_type(r, vec![(0, hty)])
                };

                let p_i = {
                    let p_t = mk_pair(tp.arena_mut(), b, hty, ct, vty);
                    let n1 = mk_list_nth(tp.arena_mut(), hty, cht, vi);
                    let h1 = tp.arena_mut().mk_eq_typed(opt_ty, n1, p_t);
                    let app_e = mk_append(tp.arena_mut(), hty, cht, vext);
                    let n2 = mk_list_nth(tp.arena_mut(), hty, app_e, vi);
                    let h2 = tp.arena_mut().mk_eq_typed(opt_ty, n2, p_t);
                    let imp = mk_c_imp(tp.arena_mut(), h1, h2);
                    let g1 = mk_c_forall(tp.arena_mut(), 23, hty, imp);
                    let g2 = mk_c_forall(tp.arena_mut(), 22, lhty, g1);
                    mk_lam(tp.arena_mut(), 21, nat, g2)
                };
                let nz = mk_nat_zero(tp.arena_mut());
                let pi_zero = {
                    let p_t = mk_pair(tp.arena_mut(), b, hty, ct, vty);
                    let n1 = mk_list_nth(tp.arena_mut(), hty, cht, nz);
                    let h1 = tp.arena_mut().mk_eq_typed(opt_ty, n1, p_t);
                    let e1 = tp.inst_term(n0, vec![(0, hty, vh), (1, lhty, vt)]);
                    let app_vt = mk_append(tp.arena_mut(), hty, vt, vext);
                    let e2 = tp.inst_term(n0, vec![(0, hty, vh), (1, lhty, app_vt)]);
                    let r_nz = tp.refl(nz);
                    let rw_app = tp.app2_eq(nth_c, app_eq, r_nz);
                    let e1_sym = tp.sym(e1);
                    let a_h1 = tp.assume(h1);
                    let res = tp.trans_chain(&[rw_app, e2, e1_sym, a_h1]);
                    let d = tp.disch(l, h1, res);
                    let g1 = tp.forall_intro(l, 23, hty, d);
                    let g2 = tp.forall_intro(l, 22, lhty, g1);
                    let bt_0 = tp.beta(p_i, nz);
                    tp.eq_mp_rev(bt_0, g2)
                };
                let pi_suc = {
                    let vk = tp.arena_mut().mk_fvar(26, nat);
                    let sk = mk_nat_suc(tp.arena_mut(), vk);
                    let ih_k = tp.arena_mut().mk_app(p_i, vk);
                    let p_t = mk_pair(tp.arena_mut(), b, hty, ct, vty);
                    let n1 = mk_list_nth(tp.arena_mut(), hty, cht, sk);
                    let h1 = tp.arena_mut().mk_eq_typed(opt_ty, n1, p_t);
                    let e1 = tp.inst_term(ns, vec![(0, hty, vh), (1, lhty, vt), (2, nat, vk)]);
                    let app_vt = mk_append(tp.arena_mut(), hty, vt, vext);
                    let e2 = tp.inst_term(ns, vec![(0, hty, vh), (1, lhty, app_vt), (2, nat, vk)]);
                    let e1_sym = tp.sym(e1);
                    let a_h1 = tp.assume(h1);
                    let h_t = tp.trans(e1_sym, a_h1);
                    let ih_i = tp.forall_elim_many(l, ih_body, &[vk, vext, vty]);
                    let h_app_t = tp.mp(l, ih_i, h_t);
                    let r_sk = tp.refl(sk);
                    let rw_app = tp.app2_eq(nth_c, app_eq, r_sk);
                    let res = tp.trans_chain(&[rw_app, e2, h_app_t]);
                    let d = tp.disch(l, h1, res);
                    let g1 = tp.forall_intro(l, 23, hty, d);
                    let g2 = tp.forall_intro(l, 22, lhty, g1);
                    let bt_s = tp.beta(p_i, sk);
                    let res_s = tp.eq_mp_rev(bt_s, g2);
                    let d_k = tp.disch(l, ih_k, res_s);
                    tp.forall_intro(l, 26, nat, d_k)
                };
                let all_i_raw = nat_induction_step(&mut tp, nl, p_i, pi_zero, pi_suc);
                let inst_i = tp.forall_elim(l, all_i_raw, vi);
                let bt_i = beta_app(&mut tp, inst_i.concl)?;
                let body_i = tp.eq_mp(bt_i, inst_i);
                let g_i = tp.forall_intro(l, 21, nat, body_i);
                let bt_cht = tp.beta(pred, cht);
                let res_cht = tp.eq_mp_rev(bt_cht, g_i);
                let d = tp.disch(l, ih_app, res_cht);
                let g1 = tp.forall_intro(l, 25, lhty, d);
                tp.forall_intro(l, 24, hty, g1)
            };
            let lind = {
                let r = ref_core(core, &mut tp, nl.list_induction)?;
                tp.inst_type(r, vec![(0, hty)])
            };
            let lpty = tp.arena_mut().ty_fun(lhty, b);
            let li = tp.inst_term(lind, vec![(0, lpty, pred)]);
            let both = tp.conj(l, p_nil, p_cons);
            tp.mp(l, li, both)
        };

        let venv = tp.arena_mut().mk_fvar(5, lhty);
        let vt = tp.arena_mut().mk_fvar(6, htm);
        let vty = tp.arena_mut().mk_fvar(7, hty);
        let vext = tp.arena_mut().mk_fvar(8, lhty);
        let rw_rel = {
            let app_e = mk_append(tp.arena_mut(), hty, venv, vext);
            let ht = mk_tm_has_ty(tp.arena_mut(), vsig, app_e, vt, vty);
            let all_e = mk_c_forall(tp.arena_mut(), 8, lhty, ht);
            mk_lam_many(tp.arena_mut(), &[(5, lhty), (6, htm), (7, hty)], all_e)
        };
        let hyp = mk_tm_has_ty(tp.arena_mut(), vsig, venv0, vt0, vty0);
        let u_ht =
            unfold_const_app_in_tp(core, &mut tp, C_TM_HAS_TY, &[], &[vsig, venv0, vt0, vty0])?;
        let a_hyp = tp.assume(hyp);
        let all_r = tp.eq_mp(u_ht, a_hyp);
        let inst_r = tp.forall_elim(l, all_r, rw_rel);

        let ht_bv = ref_core(core, &mut tp, tm_has_ty_bvar)?;
        let ht_fv = ref_core(core, &mut tp, tm_has_ty_fvar)?;
        let ht_ap = ref_core(core, &mut tp, tm_has_ty_app)?;
        let ht_ab = ref_core(core, &mut tp, tm_has_ty_abs)?;

        // Clause 1: BVar
        let p_cl1 = {
            let ve = tp.arena_mut().mk_fvar(30, lhty);
            let vn = tp.arena_mut().mk_fvar(31, nat);
            let vy = tp.arena_mut().mk_fvar(32, hty);
            let opt_ty = ty_pair(tp.arena_mut(), b, hty);
            let h_wf = mk_ty_wf(tp.arena_mut(), vsig, vy);
            let nth_t = mk_list_nth(tp.arena_mut(), hty, ve, vn);
            let ct = mk_c_true(tp.arena_mut());
            let pt = mk_pair(tp.arena_mut(), b, hty, ct, vy);
            let h_nth = tp.arena_mut().mk_eq_typed(opt_ty, nth_t, pt);
            let hc = mk_c_and(tp.arena_mut(), h_wf, h_nth);
            let a_hc = tp.assume(hc);
            let p_wf = tp.conj_l(l, a_hc);
            let p_nth = tp.conj_r(l, a_hc);
            let na_e = tp.forall_elim(l, nth_app_ok, ve);
            let na_bt = beta_app(&mut tp, na_e.concl)?;
            let na_e_b = tp.eq_mp(na_bt, na_e);
            let na_i = tp.forall_elim_many(l, na_e_b, &[vn, vext, vy]);
            let p_nth2 = tp.mp(l, na_i, p_nth);
            let e_app = mk_append(tp.arena_mut(), hty, ve, vext);
            let hb_i = tp.inst_term(ht_bv, vec![(0, sig, vsig), (1, lhty, e_app), (2, nat, vn), (3, hty, vy)]);
            let res_e = tp.mp_many(l, hb_i, &[p_wf, p_nth2]);
            let g_ext = tp.forall_intro(l, 8, lhty, res_e);
            let bv = mk_htm_bvar(tp.arena_mut(), vn, vy);
            let b3 = tp.beta_n(rw_rel, &[ve, bv, vy]);
            let r_eq = tp.eq_mp_rev(b3, g_ext);
            let d = tp.disch(l, hc, r_eq);
            let g1 = tp.forall_intro(l, 32, hty, d);
            let g2 = tp.forall_intro(l, 31, nat, g1);
            tp.forall_intro(l, 30, lhty, g2)
        };

        // Clause 2: FVar
        let p_cl2 = {
            let ve = tp.arena_mut().mk_fvar(30, lhty);
            let vn = tp.arena_mut().mk_fvar(31, nat);
            let vy = tp.arena_mut().mk_fvar(32, hty);
            let h_wf = mk_ty_wf(tp.arena_mut(), vsig, vy);
            let e_app = mk_append(tp.arena_mut(), hty, ve, vext);
            let hf_i = tp.inst_term(ht_fv, vec![(0, sig, vsig), (1, lhty, e_app), (2, nat, vn), (3, hty, vy)]);
            let a_wf = tp.assume(h_wf);
            let res_e = tp.mp(l, hf_i, a_wf);
            let g_ext = tp.forall_intro(l, 8, lhty, res_e);
            let fv = mk_htm_fvar(tp.arena_mut(), vn, vy);
            let b3 = tp.beta_n(rw_rel, &[ve, fv, vy]);
            let r_eq = tp.eq_mp_rev(b3, g_ext);
            let d = tp.disch(l, h_wf, r_eq);
            let g1 = tp.forall_intro(l, 32, hty, d);
            let g2 = tp.forall_intro(l, 31, nat, g1);
            tp.forall_intro(l, 30, lhty, g2)
        };

        // Clause 3: Const
        let p_cl3 = {
            let ve = tp.arena_mut().mk_fvar(30, lhty);
            let vn = tp.arena_mut().mk_fvar(31, nat);
            let vtys = tp.arena_mut().mk_fvar(32, lhty);
            let ar_ty = ty_pair(tp.arena_mut(), nat, hty);
            let c_cs = tp.arena_mut().mk_const0(C_SIG_CONST_SIG);
            let lu = mk_app2(tp.arena_mut(), c_cs, vsig, vn);
            let lu_s = mk_snd(tp.arena_mut(), b, ar_ty, lu);
            let c_ar = mk_fst(tp.arena_mut(), nat, hty, lu_s);
            let c_st = mk_snd(tp.arena_mut(), nat, hty, lu_s);
            let h_lu = mk_fst(tp.arena_mut(), b, ar_ty, lu);
            let len_t = mk_list_len(tp.arena_mut(), hty, vtys);
            let h_len = tp.arena_mut().mk_eq_typed(nat, len_t, c_ar);
            let tywf_s = {
                let c = tp.arena_mut().mk_const0(C_TY_WF);
                tp.arena_mut().mk_app(c, vsig)
            };
            let h_all = mk_list_all(tp.arena_mut(), hty, tywf_s, vtys);
            let hc2 = mk_c_and(tp.arena_mut(), h_len, h_all);
            let hc = mk_c_and(tp.arena_mut(), h_lu, hc2);
            let c_tm = mk_htm_const(tp.arena_mut(), vn, vtys);
            let c_tsl = tp.arena_mut().mk_const0(C_TY_SUBST_LIST);
            let c_ty = mk_app2(tp.arena_mut(), c_tsl, vtys, c_st);
            let e_app = mk_append(tp.arena_mut(), hty, ve, vext);
            let u_c = unfold_const_app_in_tp(core, &mut tp, C_TM_HAS_TY, &[], &[vsig, e_app, c_tm, c_ty])?;
            let (_, _, u_c_r) = dest_eq_res(&tp, u_c.concl, "wk c3")?;
            let (_, lam_r) = dest_app_res(&tp, u_c_r, "wk c3 all")?;
            let vr_in = tp.arena_mut().mk_fvar(33, rel_ty);
            let bt = tp.beta(lam_r, vr_in);
            let (_, _, body_r) = dest_eq_res(&tp, bt.concl, "wk c3 bt")?;
            let (imp_f_c, _) = dest_app_res(&tp, body_r, "wk c3 imp")?;
            let (_, closed_in) = dest_app_res(&tp, imp_f_c, "wk c3 cl")?;
            let a_cl_in = tp.assume(closed_in);
            let c3_in = proj_conj_5(&mut tp, a_cl_in, 2);
            let c3_i = tp.forall_elim_many(l, c3_in, &[e_app, vn, vtys]);
            let a_hc = tp.assume(hc);
            let r_c = tp.mp(l, c3_i, a_hc);
            let imp_c = tp.disch(l, closed_in, r_c);
            let all_r_c = tp.forall_intro(l, 33, rel_ty, imp_c);
            let res_e = tp.eq_mp_rev(u_c, all_r_c);
            let g_ext = tp.forall_intro(l, 8, lhty, res_e);
            let b3 = tp.beta_n(rw_rel, &[ve, c_tm, c_ty]);
            let r_eq = tp.eq_mp_rev(b3, g_ext);
            let d = tp.disch(l, hc, r_eq);
            let g1 = tp.forall_intro(l, 32, lhty, d);
            let g2 = tp.forall_intro(l, 31, nat, g1);
            tp.forall_intro(l, 30, lhty, g2)
        };

        // Clause 4: App
        let p_cl4 = {
            let ve = tp.arena_mut().mk_fvar(30, lhty);
            let vf = tp.arena_mut().mk_fvar(31, htm);
            let vx = tp.arena_mut().mk_fvar(32, htm);
            let vdom = tp.arena_mut().mk_fvar(33, hty);
            let vcod = tp.arena_mut().mk_fvar(34, hty);
            let fty = mk_hty_fun(tp.arena_mut(), vdom, vcod);
            let hf = mk_app3(tp.arena_mut(), rw_rel, ve, vf, fty);
            let hx = mk_app3(tp.arena_mut(), rw_rel, ve, vx, vdom);
            let hc = mk_c_and(tp.arena_mut(), hf, hx);
            let a_hc = tp.assume(hc);
            let bf = tp.beta_n(rw_rel, &[ve, vf, fty]);
            let bx = tp.beta_n(rw_rel, &[ve, vx, vdom]);
            let cf = tp.conj_l(l, a_hc);
            let cx = tp.conj_r(l, a_hc);
            let pf_all = tp.eq_mp(bf, cf);
            let px_all = tp.eq_mp(bx, cx);
            let pf = tp.forall_elim(l, pf_all, vext);
            let px = tp.forall_elim(l, px_all, vext);
            let e_app = mk_append(tp.arena_mut(), hty, ve, vext);
            let ha_i = tp.inst_term(ht_ap, vec![(0, sig, vsig), (1, lhty, e_app), (2, htm, vf), (3, htm, vx), (4, hty, vdom), (5, hty, vcod)]);
            let res_e = tp.mp_many(l, ha_i, &[pf, px]);
            let g_ext = tp.forall_intro(l, 8, lhty, res_e);
            let ap = mk_htm_app(tp.arena_mut(), vf, vx);
            let b3 = tp.beta_n(rw_rel, &[ve, ap, vcod]);
            let r_eq = tp.eq_mp_rev(b3, g_ext);
            let d = tp.disch(l, hc, r_eq);
            let g1 = tp.forall_intro(l, 34, hty, d);
            let g2 = tp.forall_intro(l, 33, hty, g1);
            let g3 = tp.forall_intro(l, 32, htm, g2);
            let g4 = tp.forall_intro(l, 31, htm, g3);
            tp.forall_intro(l, 30, lhty, g4)
        };

        // Clause 5: Abs
        let p_cl5 = {
            let ve = tp.arena_mut().mk_fvar(30, lhty);
            let vdom = tp.arena_mut().mk_fvar(31, hty);
            let vf = tp.arena_mut().mk_fvar(32, htm);
            let vcod = tp.arena_mut().mk_fvar(33, hty);
            let ce = mk_cons(tp.arena_mut(), hty, vdom, ve);
            let h_wf = mk_ty_wf(tp.arena_mut(), vsig, vdom);
            let h_b = mk_app3(tp.arena_mut(), rw_rel, ce, vf, vcod);
            let hc = mk_c_and(tp.arena_mut(), h_wf, h_b);
            let a_hc = tp.assume(hc);
            let p_wf = tp.conj_l(l, a_hc);
            let cb = tp.conj_r(l, a_hc);
            let bb = tp.beta_n(rw_rel, &[ce, vf, vcod]);
            let pb_all = tp.eq_mp(bb, cb);
            let pb_raw = tp.forall_elim(l, pb_all, vext);
            let app_cons = {
                let r = ref_core(core, &mut tp, nl.append_cons)?;
                tp.inst_type(r, vec![(0, hty)])
            };
            let ac_eq = tp.inst_term(app_cons, vec![(0, hty, vdom), (1, lhty, ve), (2, lhty, vext)]);
            let ht_s = {
                let c = tp.arena_mut().mk_const0(C_TM_HAS_TY);
                tp.arena_mut().mk_app(c, vsig)
            };
            let rw1 = tp.app_eq(ht_s, ac_eq);
            let r_vf = tp.refl(vf);
            let rw2 = tp.mk_comb(rw1, r_vf);
            let r_vc = tp.refl(vcod);
            let rw3 = tp.mk_comb(rw2, r_vc);
            let pb = tp.eq_mp(rw3, pb_raw);
            let e_app = mk_append(tp.arena_mut(), hty, ve, vext);
            let hab_i = tp.inst_term(ht_ab, vec![(0, sig, vsig), (1, lhty, e_app), (2, hty, vdom), (3, htm, vf), (4, hty, vcod)]);
            let res_e = tp.mp_many(l, hab_i, &[p_wf, pb]);
            let g_ext = tp.forall_intro(l, 8, lhty, res_e);
            let abs_t = mk_htm_abs(tp.arena_mut(), vdom, vf);
            let fty = mk_hty_fun(tp.arena_mut(), vdom, vcod);
            let b3 = tp.beta_n(rw_rel, &[ve, abs_t, fty]);
            let r_eq = tp.eq_mp_rev(b3, g_ext);
            let d = tp.disch(l, hc, r_eq);
            let g1 = tp.forall_intro(l, 33, hty, d);
            let g2 = tp.forall_intro(l, 32, htm, g1);
            let g3 = tp.forall_intro(l, 31, hty, g2);
            tp.forall_intro(l, 30, lhty, g3)
        };

        let cl45 = tp.conj(l, p_cl4, p_cl5);
        let cl345 = tp.conj(l, p_cl3, cl45);
        let cl2345 = tp.conj(l, p_cl2, cl345);
        let cl_all = tp.conj(l, p_cl1, cl2345);
        let res_app = tp.mp(l, inst_r, cl_all);
        let b3_0 = tp.beta_n(rw_rel, &[venv0, vt0, vty0]);
        let res = tp.eq_mp(b3_0, res_app);
        let _ = tp.disch(l, hyp, res);
        admit_tp(core, &tp, "rh_tm_has_ty_weaken_env")?
    };

    // 17. `tm_has_ty_and`
    let tm_has_ty_and = {
        let mut a = TheoryArena::new();
        register_prov_holw_v2_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let hty = ty_hty(&mut a);
        let lhty = ty_list(&mut a, hty);
        let htm = ty_htm(&mut a);
        let sig = ty_sig(&mut a);
        let vsig = a.mk_fvar(0, sig);
        let venv = a.mk_fvar(1, lhty);
        let vp = a.mk_fvar(2, htm);
        let vq = a.mk_fvar(3, htm);
        let nil_ty = mk_nil(&mut a, hty);
        let hbool = mk_hty_bool(&mut a);
        let bb = mk_hty_fun(&mut a, hbool, hbool);
        let bbb = mk_hty_fun(&mut a, hbool, bb);
        let bbb_b = mk_hty_fun(&mut a, bbb, hbool);
        let h1 = mk_tm_has_ty(&mut a, vsig, nil_ty, vp, hbool);
        let h2 = mk_tm_has_ty(&mut a, vsig, nil_ty, vq, hbool);
        let mut tp = TheoryProof::new(&mut a);

        let wf_b = {
            let r = ref_core(core, &mut tp, ty_wf_bool)?;
            tp.inst_term(r, vec![(0, sig, vsig)])
        };
        let wff = ref_core(core, &mut tp, ty_wf_fun)?;
        let wf_bb = {
            let i = tp.inst_term(wff, vec![(0, sig, vsig), (1, hty, hbool), (2, hty, hbool)]);
            tp.mp_many(l, i, &[wf_b, wf_b])
        };
        let wf_bbb = {
            let i = tp.inst_term(wff, vec![(0, sig, vsig), (1, hty, hbool), (2, hty, bb)]);
            tp.mp_many(l, i, &[wf_b, wf_bb])
        };
        let wf_bbb_b = {
            let i = tp.inst_term(wff, vec![(0, sig, vsig), (1, hty, bbb), (2, hty, hbool)]);
            tp.mp_many(l, i, &[wf_bbb, wf_b])
        };

        let env1 = mk_cons(tp.arena_mut(), hty, bbb, venv);
        let wk = ref_core(core, &mut tp, tm_has_ty_weaken_env)?;
        let app_nil = {
            let r = ref_core(core, &mut tp, nl.append_nil)?;
            tp.inst_type(r, vec![(0, hty)])
        };
        let an_e1 = tp.inst_term(app_nil, vec![(0, lhty, env1)]);
        let ht_s = {
            let c = tp.arena_mut().mk_const0(C_TM_HAS_TY);
            tp.arena_mut().mk_app(c, vsig)
        };
        let weaken_to_env1 = |tp: &mut TheoryProof<'_>, t: TermId, th: Step| -> Step {
            let wi = tp.inst_term(wk, vec![(0, sig, vsig), (1, lhty, nil_ty), (2, htm, t), (3, hty, hbool)]);
            let w1 = tp.mp(l, wi, th);
            let w2 = tp.forall_elim(l, w1, env1);
            let rw1 = tp.app_eq(ht_s, an_e1);
            let rt = tp.refl(t);
            let rw2 = tp.mk_comb(rw1, rt);
            let rh = tp.refl(hbool);
            let rw3 = tp.mk_comb(rw2, rh);
            tp.eq_mp(rw3, w2)
        };
        let a1 = tp.assume(h1);
        let a2 = tp.assume(h2);
        let p_in = weaken_to_env1(&mut tp, vp, a1);
        let q_in = weaken_to_env1(&mut tp, vq, a2);
        let t_in = {
            let r = ref_core(core, &mut tp, tm_has_ty_true)?;
            tp.inst_term(r, vec![(0, sig, vsig), (1, lhty, env1)])
        };

        let nz = mk_nat_zero(tp.arena_mut());
        let f_bv = mk_htm_bvar(tp.arena_mut(), nz, bbb);
        let n0 = {
            let r = ref_core(core, &mut tp, prov.list_nth_zero)?;
            tp.inst_type(r, vec![(0, hty)])
        };
        let nth_f = tp.inst_term(n0, vec![(0, hty, bbb), (1, lhty, venv)]);
        let p_f = {
            let r = ref_core(core, &mut tp, tm_has_ty_bvar)?;
            let i = tp.inst_term(r, vec![(0, sig, vsig), (1, lhty, env1), (2, nat, nz), (3, hty, bbb)]);
            tp.mp_many(l, i, &[wf_bbb, nth_f])
        };
        let happ = ref_core(core, &mut tp, tm_has_ty_app)?;
        let habs = ref_core(core, &mut tp, tm_has_ty_abs)?;
        let heq = ref_core(core, &mut tp, tm_has_ty_eq)?;

        let p_fp = {
            let i = tp.inst_term(happ, vec![(0, sig, vsig), (1, lhty, env1), (2, htm, f_bv), (3, htm, vp), (4, hty, hbool), (5, hty, bb)]);
            tp.mp_many(l, i, &[p_f, p_in])
        };
        let fp = mk_htm_app(tp.arena_mut(), f_bv, vp);
        let p_fpq = {
            let i = tp.inst_term(happ, vec![(0, sig, vsig), (1, lhty, env1), (2, htm, fp), (3, htm, vq), (4, hty, hbool), (5, hty, hbool)]);
            tp.mp_many(l, i, &[p_fp, q_in])
        };
        let fpq = mk_htm_app(tp.arena_mut(), fp, vq);
        let p_lhs = {
            let i = tp.inst_term(habs, vec![(0, sig, vsig), (1, lhty, venv), (2, hty, bbb), (3, htm, fpq), (4, hty, hbool)]);
            tp.mp_many(l, i, &[wf_bbb, p_fpq])
        };

        let htrue = mk_htm_true(tp.arena_mut());
        let p_ft = {
            let i = tp.inst_term(happ, vec![(0, sig, vsig), (1, lhty, env1), (2, htm, f_bv), (3, htm, htrue), (4, hty, hbool), (5, hty, bb)]);
            tp.mp_many(l, i, &[p_f, t_in])
        };
        let ft = mk_htm_app(tp.arena_mut(), f_bv, htrue);
        let p_ftt = {
            let i = tp.inst_term(happ, vec![(0, sig, vsig), (1, lhty, env1), (2, htm, ft), (3, htm, htrue), (4, hty, hbool), (5, hty, hbool)]);
            tp.mp_many(l, i, &[p_ft, t_in])
        };
        let ftt = mk_htm_app(tp.arena_mut(), ft, htrue);
        let p_rhs = {
            let i = tp.inst_term(habs, vec![(0, sig, vsig), (1, lhty, venv), (2, hty, bbb), (3, htm, ftt), (4, hty, hbool)]);
            tp.mp_many(l, i, &[wf_bbb, p_ftt])
        };

        let lhs = mk_htm_abs(tp.arena_mut(), bbb, fpq);
        let rhs = mk_htm_abs(tp.arena_mut(), bbb, ftt);
        let p_and_raw = {
            let i = tp.inst_term(heq, vec![(0, sig, vsig), (1, lhty, venv), (2, hty, bbb_b), (3, htm, lhs), (4, htm, rhs)]);
            tp.mp_many(l, i, &[wf_bbb_b, p_lhs, p_rhs])
        };
        let u_and = unfold_const_app_in_tp(core, &mut tp, C_HTM_AND, &[], &[vp, vq])?;
        let c_ht = tp.arena_mut().mk_const0(C_TM_HAS_TY);
        let ht_fn = mk_app2(tp.arena_mut(), c_ht, vsig, venv);
        let rw1 = tp.app_eq(ht_fn, u_and);
        let r_hb = tp.refl(hbool);
        let rw = tp.mk_comb(rw1, r_hb);
        let res = tp.eq_mp_rev(rw, p_and_raw);
        let _ = tp.disch_many(l, &[h1, h2], res);
        admit_tp(core, &tp, "rh_tm_has_ty_and")?
    };

    // 18. `tm_has_ty_imp`
    let tm_has_ty_imp = {
        let mut a = TheoryArena::new();
        register_prov_holw_v2_sigs(&mut a);
        let hty = ty_hty(&mut a);
        let lhty = ty_list(&mut a, hty);
        let htm = ty_htm(&mut a);
        let sig = ty_sig(&mut a);
        let vsig = a.mk_fvar(0, sig);
        let vp = a.mk_fvar(1, htm);
        let vq = a.mk_fvar(2, htm);
        let nil_ty = mk_nil(&mut a, hty);
        let hbool = mk_hty_bool(&mut a);
        let h1 = mk_tm_has_ty(&mut a, vsig, nil_ty, vp, hbool);
        let h2 = mk_tm_has_ty(&mut a, vsig, nil_ty, vq, hbool);
        let mut tp = TheoryProof::new(&mut a);

        let wf_b = {
            let r = ref_core(core, &mut tp, ty_wf_bool)?;
            tp.inst_term(r, vec![(0, sig, vsig)])
        };
        let a1 = tp.assume(h1);
        let a2 = tp.assume(h2);
        let p_and = {
            let r = ref_core(core, &mut tp, tm_has_ty_and)?;
            let i = tp.inst_term(r, vec![(0, sig, vsig), (1, lhty, nil_ty), (2, htm, vp), (3, htm, vq)]);
            tp.mp_many(l, i, &[a1, a2])
        };
        let and_pq = mk_htm_and(tp.arena_mut(), vp, vq);
        let p_eq = {
            let r = ref_core(core, &mut tp, tm_has_ty_eq)?;
            let i = tp.inst_term(r, vec![(0, sig, vsig), (1, lhty, nil_ty), (2, hty, hbool), (3, htm, and_pq), (4, htm, vp)]);
            tp.mp_many(l, i, &[wf_b, p_and, a1])
        };
        let u_imp = unfold_const_app_in_tp(core, &mut tp, C_HTM_IMP, &[], &[vp, vq])?;
        let c_ht = tp.arena_mut().mk_const0(C_TM_HAS_TY);
        let ht_fn = mk_app2(tp.arena_mut(), c_ht, vsig, nil_ty);
        let rw1 = tp.app_eq(ht_fn, u_imp);
        let r_hb = tp.refl(hbool);
        let rw = tp.mk_comb(rw1, r_hb);
        let res = tp.eq_mp_rev(rw, p_eq);
        let _ = tp.disch_many(l, &[h1, h2], res);
        admit_tp(core, &tp, "rh_tm_has_ty_imp")?
    };

    // 19. `tm_has_ty_forall`
    let tm_has_ty_forall = {
        let mut a = TheoryArena::new();
        register_prov_holw_v2_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let hty = ty_hty(&mut a);
        let lhty = ty_list(&mut a, hty);
        let htm = ty_htm(&mut a);
        let sig = ty_sig(&mut a);
        let vsig = a.mk_fvar(0, sig);
        let venv = a.mk_fvar(1, lhty);
        let vid = a.mk_fvar(2, nat);
        let vty = a.mk_fvar(3, hty);
        let vbody = a.mk_fvar(4, htm);
        let nz = mk_nat_zero(&mut a);
        let hbool = mk_hty_bool(&mut a);
        let tb = mk_hty_fun(&mut a, vty, hbool);
        let c_abs = a.mk_const0(C_TM_ABSTRACT);
        let abs_b = mk_app_many(&mut a, c_abs, &[vid, vty, nz, vbody]);
        let env1 = mk_cons(&mut a, hty, vty, venv);
        let h1 = mk_ty_wf(&mut a, vsig, vty);
        let h2 = mk_tm_has_ty(&mut a, vsig, env1, abs_b, hbool);
        let mut tp = TheoryProof::new(&mut a);

        let wf_b = {
            let r = ref_core(core, &mut tp, ty_wf_bool)?;
            tp.inst_term(r, vec![(0, sig, vsig)])
        };
        let a1 = tp.assume(h1);
        let a2 = tp.assume(h2);
        let wf_tb = {
            let r = ref_core(core, &mut tp, ty_wf_fun)?;
            let i = tp.inst_term(r, vec![(0, sig, vsig), (1, hty, vty), (2, hty, hbool)]);
            tp.mp_many(l, i, &[a1, wf_b])
        };
        let habs = ref_core(core, &mut tp, tm_has_ty_abs)?;
        let p_lhs = {
            let i = tp.inst_term(habs, vec![(0, sig, vsig), (1, lhty, venv), (2, hty, vty), (3, htm, abs_b), (4, hty, hbool)]);
            tp.mp_many(l, i, &[a1, a2])
        };
        let htrue = mk_htm_true(tp.arena_mut());
        let p_tr = {
            let r = ref_core(core, &mut tp, tm_has_ty_true)?;
            tp.inst_term(r, vec![(0, sig, vsig), (1, lhty, env1)])
        };
        let p_rhs = {
            let i = tp.inst_term(habs, vec![(0, sig, vsig), (1, lhty, venv), (2, hty, vty), (3, htm, htrue), (4, hty, hbool)]);
            tp.mp_many(l, i, &[a1, p_tr])
        };
        let lhs = mk_htm_abs(tp.arena_mut(), vty, abs_b);
        let rhs = mk_htm_abs(tp.arena_mut(), vty, htrue);
        let p_eq = {
            let r = ref_core(core, &mut tp, tm_has_ty_eq)?;
            let i = tp.inst_term(r, vec![(0, sig, vsig), (1, lhty, venv), (2, hty, tb), (3, htm, lhs), (4, htm, rhs)]);
            tp.mp_many(l, i, &[wf_tb, p_lhs, p_rhs])
        };
        let u_fa = unfold_const_app_in_tp(core, &mut tp, C_HTM_FORALL, &[], &[vid, vty, vbody])?;
        let c_ht = tp.arena_mut().mk_const0(C_TM_HAS_TY);
        let ht_fn = mk_app2(tp.arena_mut(), c_ht, vsig, venv);
        let rw1 = tp.app_eq(ht_fn, u_fa);
        let r_hb = tp.refl(hbool);
        let rw = tp.mk_comb(rw1, r_hb);
        let res = tp.eq_mp_rev(rw, p_eq);
        let _ = tp.disch_many(l, &[h1, h2], res);
        admit_tp(core, &tp, "rh_tm_has_ty_forall")?
    };

    // 20. `tm_inst_bvar_closed`
    let tm_inst_bvar_closed = {
        let mut a = TheoryArena::new();
        register_prov_holw_v2_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let b = a.ty_bool();
        let hty = ty_hty(&mut a);
        let lhty = ty_list(&mut a, hty);
        let htm = ty_htm(&mut a);
        let sig = ty_sig(&mut a);
        let vsig = a.mk_fvar(0, sig);
        let venv0 = a.mk_fvar(1, lhty);
        let vt0 = a.mk_fvar(2, htm);
        let vty0 = a.mk_fvar(3, hty);
        let mut tp = TheoryProof::new(&mut a);
        let tr = tp.truth(l);

        let nth_some_lt_len = {
            let opt_ty = ty_pair(tp.arena_mut(), b, hty);
            let ct = mk_c_true(tp.arena_mut());
            let ve = tp.arena_mut().mk_fvar(20, lhty);
            let vi = tp.arena_mut().mk_fvar(21, nat);
            let vy = tp.arena_mut().mk_fvar(22, hty);
            let mk_b = |a: &mut HolArena, env_t: TermId| -> TermId {
                let nth_t = mk_list_nth(a, hty, env_t, vi);
                let pt = mk_pair(a, b, hty, ct, vy);
                let h1 = a.mk_eq_typed(opt_ty, nth_t, pt);
                let len_t = mk_list_len(a, hty, env_t);
                let h2 = mk_nat_lt(a, vi, len_t);
                let imp = mk_c_imp(a, h1, h2);
                let g1 = mk_c_forall(a, 22, hty, imp);
                mk_c_forall(a, 21, nat, g1)
            };
            let body_e = mk_b(tp.arena_mut(), ve);
            let pred = mk_lam(tp.arena_mut(), 20, lhty, body_e);
            let nil_ty = mk_nil(tp.arena_mut(), hty);

            let p_nil = {
                let nth_t = mk_list_nth(tp.arena_mut(), hty, nil_ty, vi);
                let pt = mk_pair(tp.arena_mut(), b, hty, ct, vy);
                let h1 = tp.arena_mut().mk_eq_typed(opt_ty, nth_t, pt);
                let len_t = mk_list_len(tp.arena_mut(), hty, nil_ty);
                let h2 = mk_nat_lt(tp.arena_mut(), vi, len_t);
                let u_nth_1 =
                    unfold_const_app_in_tp(core, &mut tp, C_LIST_NTH, &[(0, hty)], &[nil_ty])?;
                let r_vi0 = tp.refl(vi);
                let u_nth = tp.mk_comb(u_nth_1, r_vi0);
                let (_, _, un_r) = dest_eq_res(&tp, u_nth.concl, "nlt nil")?;
                let (fold_tm, _) = dest_app_res(&tp, un_r, "nlt fold")?;
                let (f1, _) = dest_app_res(&tp, fold_tm, "nlt f1")?;
                let (f2, ustep) = dest_app_res(&tp, f1, "nlt f2")?;
                let (_, ubase) = dest_app_res(&tp, f2, "nlt f3")?;
                let acc_ty = tp.arena_mut().ty_fun(nat, opt_ty);
                let fn_ty = {
                    let aa = tp.arena_mut().ty_fun(acc_ty, acc_ty);
                    tp.arena_mut().ty_fun(hty, aa)
                };
                let fnil = {
                    let r = ref_core(core, &mut tp, nl.list_fold_nil)?;
                    tp.inst_type(r, vec![(0, hty), (1, acc_ty)])
                };
                let f_eq = tp.inst_term(fnil, vec![(0, acc_ty, ubase), (1, fn_ty, ustep)]);
                let r_vi = tp.refl(vi);
                let ap_eq = tp.mk_comb(f_eq, r_vi);
                let bt = tp.beta(ubase, vi);
                let (_, _, bt_r) = dest_eq_res(&tp, bt.concl, "nlt bt")?;
                let (pf, ps) = dest_app_res(&tp, bt_r, "nlt pair")?;
                let (_, cf_tm) = dest_app_res(&tp, pf, "nlt cf")?;
                let nth_f = tp.trans_chain(&[u_nth, ap_eq, bt]);
                let nth_f_sym = tp.sym(nth_f);
                let a_h1 = tp.assume(h1);
                let eq_pairs = tp.trans(nth_f_sym, a_h1);
                let fst_c = tp.arena_mut().mk_const(C_FST, vec![b, hty]);
                let f1_s = tp.fst_pair_step(l, b, hty, cf_tm, ps);
                let f1_sym = tp.sym(f1_s);
                let ap_p = tp.app_eq(fst_c, eq_pairs);
                let f2_s = tp.fst_pair_step(l, b, hty, ct, vy);
                let f_eq_t = tp.trans_chain(&[f1_sym, ap_p, f2_s]);
                let t_eq_f = tp.sym(f_eq_t);
                let fls = tp.eq_mp(t_eq_f, tr);
                let res = tp.false_elim(l, fls, h2);
                let d = tp.disch(l, h1, res);
                let g1 = tp.forall_intro(l, 22, hty, d);
                let g2 = tp.forall_intro(l, 21, nat, g1);
                let bt_p = tp.beta(pred, nil_ty);
                tp.eq_mp_rev(bt_p, g2)
            };

            let p_cons = {
                let vh = tp.arena_mut().mk_fvar(24, hty);
                let vt = tp.arena_mut().mk_fvar(25, lhty);
                let cht = mk_cons(tp.arena_mut(), hty, vh, vt);
                let ih_app = tp.arena_mut().mk_app(pred, vt);
                let ih_bt = tp.beta(pred, vt);
                let a_ih = tp.assume(ih_app);
                let ih_body = tp.eq_mp(ih_bt, a_ih);
                let ln_cons = {
                    let r = ref_core(core, &mut tp, prov.list_len_cons)?;
                    tp.inst_type(r, vec![(0, hty)])
                };
                let len_eq = tp.inst_term(ln_cons, vec![(0, hty, vh), (1, lhty, vt)]);
                let lsi = ref_core(core, &mut tp, prov.nat_lt_suc_iff)?;
                let le_z = ref_core(core, &mut tp, prov.nat_le_zero)?;
                let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
                let ns = {
                    let r = ref_core(core, &mut tp, prov.list_nth_suc)?;
                    tp.inst_type(r, vec![(0, hty)])
                };

                let p_i = {
                    let nth_t = mk_list_nth(tp.arena_mut(), hty, cht, vi);
                    let pt = mk_pair(tp.arena_mut(), b, hty, ct, vy);
                    let h1 = tp.arena_mut().mk_eq_typed(opt_ty, nth_t, pt);
                    let len_c = mk_list_len(tp.arena_mut(), hty, cht);
                    let h2 = mk_nat_lt(tp.arena_mut(), vi, len_c);
                    let imp = mk_c_imp(tp.arena_mut(), h1, h2);
                    let g = mk_c_forall(tp.arena_mut(), 22, hty, imp);
                    mk_lam(tp.arena_mut(), 21, nat, g)
                };
                let nz = mk_nat_zero(tp.arena_mut());
                let pi_zero = {
                    let nth_t = mk_list_nth(tp.arena_mut(), hty, cht, nz);
                    let pt = mk_pair(tp.arena_mut(), b, hty, ct, vy);
                    let h1 = tp.arena_mut().mk_eq_typed(opt_ty, nth_t, pt);
                    let len_t = mk_list_len(tp.arena_mut(), hty, vt);
                    let z_le = tp.inst_term(le_z, vec![(0, nat, len_t)]);
                    let lsi_i = tp.inst_term(lsi, vec![(0, nat, nz), (1, nat, len_t)]);
                    let z_lt_s = tp.eq_mp_rev(lsi_i, z_le);
                    let r_nz = tp.refl(nz);
                    let rw = tp.app2_eq(lt_c, r_nz, len_eq);
                    let res = tp.eq_mp_rev(rw, z_lt_s);
                    let d = tp.disch(l, h1, res);
                    let g = tp.forall_intro(l, 22, hty, d);
                    let bt0 = tp.beta(p_i, nz);
                    tp.eq_mp_rev(bt0, g)
                };
                let pi_suc = {
                    let vk = tp.arena_mut().mk_fvar(26, nat);
                    let sk = mk_nat_suc(tp.arena_mut(), vk);
                    let ih_k = tp.arena_mut().mk_app(p_i, vk);
                    let nth_t = mk_list_nth(tp.arena_mut(), hty, cht, sk);
                    let pt = mk_pair(tp.arena_mut(), b, hty, ct, vy);
                    let h1 = tp.arena_mut().mk_eq_typed(opt_ty, nth_t, pt);
                    let e1 = tp.inst_term(ns, vec![(0, hty, vh), (1, lhty, vt), (2, nat, vk)]);
                    let e1_sym = tp.sym(e1);
                    let a_h1 = tp.assume(h1);
                    let h_t = tp.trans(e1_sym, a_h1);
                    let ih_i = tp.forall_elim_many(l, ih_body, &[vk, vy]);
                    let k_lt = tp.mp(l, ih_i, h_t);
                    let len_t = mk_list_len(tp.arena_mut(), hty, vt);
                    let u_lt = unfold_const_app_in_tp(core, &mut tp, C_NAT_LT, &[], &[vk, len_t])?;
                    let sk_le = tp.eq_mp(u_lt, k_lt);
                    let lsi_i = tp.inst_term(lsi, vec![(0, nat, sk), (1, nat, len_t)]);
                    let sk_lt = tp.eq_mp_rev(lsi_i, sk_le);
                    let r_sk = tp.refl(sk);
                    let rw = tp.app2_eq(lt_c, r_sk, len_eq);
                    let res = tp.eq_mp_rev(rw, sk_lt);
                    let d = tp.disch(l, h1, res);
                    let g = tp.forall_intro(l, 22, hty, d);
                    let bts = tp.beta(p_i, sk);
                    let res_s = tp.eq_mp_rev(bts, g);
                    let d_k = tp.disch(l, ih_k, res_s);
                    tp.forall_intro(l, 26, nat, d_k)
                };
                let all_i = nat_induction_step(&mut tp, nl, p_i, pi_zero, pi_suc);
                let inst_i = tp.forall_elim(l, all_i, vi);
                let bt_i = beta_app(&mut tp, inst_i.concl)?;
                let body_i = tp.eq_mp(bt_i, inst_i);
                let g_i = tp.forall_intro(l, 21, nat, body_i);
                let bt_c = tp.beta(pred, cht);
                let res_cht = tp.eq_mp_rev(bt_c, g_i);
                let d = tp.disch(l, ih_app, res_cht);
                let g1 = tp.forall_intro(l, 25, lhty, d);
                tp.forall_intro(l, 24, hty, g1)
            };
            let lind = {
                let r = ref_core(core, &mut tp, nl.list_induction)?;
                tp.inst_type(r, vec![(0, hty)])
            };
            let lpty = tp.arena_mut().ty_fun(lhty, b);
            let li = tp.inst_term(lind, vec![(0, lpty, pred)]);
            let both = tp.conj(l, p_nil, p_cons);
            tp.mp(l, li, both)
        };

        let venv = tp.arena_mut().mk_fvar(5, lhty);
        let vt = tp.arena_mut().mk_fvar(6, htm);
        let _vty = tp.arena_mut().mk_fvar(7, hty);
        let vd = tp.arena_mut().mk_fvar(8, nat);
        let varg = tp.arena_mut().mk_fvar(9, htm);
        let c_ib = tp.arena_mut().mk_const0(C_TM_INST_BVAR);
        let cl_rel = {
            let len_e = mk_list_len(tp.arena_mut(), hty, venv);
            let le_h = mk_nat_le(tp.arena_mut(), len_e, vd);
            let ib_t = mk_app3(tp.arena_mut(), c_ib, vd, varg, vt);
            let eq_t = tp.arena_mut().mk_eq_typed(htm, ib_t, vt);
            let imp = mk_c_imp(tp.arena_mut(), le_h, eq_t);
            let g1 = mk_c_forall(tp.arena_mut(), 9, htm, imp);
            let all_da = mk_c_forall(tp.arena_mut(), 8, nat, g1);
            mk_lam_many(tp.arena_mut(), &[(5, lhty), (6, htm), (7, hty)], all_da)
        };
        let hyp = mk_tm_has_ty(tp.arena_mut(), vsig, venv0, vt0, vty0);
        let u_ht =
            unfold_const_app_in_tp(core, &mut tp, C_TM_HAS_TY, &[], &[vsig, venv0, vt0, vty0])?;
        let a_hyp = tp.assume(hyp);
        let all_r = tp.eq_mp(u_ht, a_hyp);
        let inst_r = tp.forall_elim(l, all_r, cl_rel);

        let nh = tp.arena_mut().ty_fun(nat, htm);
        let rec_bvar = {
            let r = ref_core(core, &mut tp, prov.htm_rec_bvar)?;
            tp.inst_type(r, vec![(0, nh)])
        };
        let rec_fvar = {
            let r = ref_core(core, &mut tp, prov.htm_rec_fvar)?;
            tp.inst_type(r, vec![(0, nh)])
        };
        let rec_const = {
            let r = ref_core(core, &mut tp, prov.htm_rec_const)?;
            tp.inst_type(r, vec![(0, nh)])
        };
        let rec_app = {
            let r = ref_core(core, &mut tp, prov.htm_rec_app)?;
            tp.inst_type(r, vec![(0, nh)])
        };
        let rec_abs = {
            let r = ref_core(core, &mut tp, prov.htm_rec_abs)?;
            tp.inst_type(r, vec![(0, nh)])
        };

        let (fb_t, ff_t, fc_t, fa_t, fl_t, fb_ty, ff_ty, fc_ty, fa_ty, fl_ty) = {
            let u_d = unfold_const_app_in_tp(core, &mut tp, C_TM_INST_BVAR, &[], &[vd, varg, vt])?;
            let (_, _, ur) = dest_eq_res(&tp, u_d.concl, "ib ud")?;
            let (rec_t, _) = dest_app_res(&tp, ur, "ib rec_t")?;
            let (r5, _) = dest_app_res(&tp, rec_t, "ib r5")?;
            let (r4, fl) = dest_app_res(&tp, r5, "ib fl")?;
            let (r3, fa) = dest_app_res(&tp, r4, "ib fa")?;
            let (r2, fc) = dest_app_res(&tp, r3, "ib fc")?;
            let (r1, ff) = dest_app_res(&tp, r2, "ib ff")?;
            let (_, fb) = dest_app_res(&tp, r1, "ib fb")?;
            let fb_ty = {
                let t1 = tp.arena_mut().ty_fun(hty, nh);
                tp.arena_mut().ty_fun(nat, t1)
            };
            let ff_ty = fb_ty;
            let fc_ty = {
                let t1 = tp.arena_mut().ty_fun(lhty, nh);
                tp.arena_mut().ty_fun(nat, t1)
            };
            let fa_ty = {
                let t1 = tp.arena_mut().ty_fun(nh, nh);
                let t2 = tp.arena_mut().ty_fun(nh, t1);
                let t3 = tp.arena_mut().ty_fun(htm, t2);
                tp.arena_mut().ty_fun(htm, t3)
            };
            let fl_ty = {
                let t1 = tp.arena_mut().ty_fun(nh, nh);
                let t2 = tp.arena_mut().ty_fun(htm, t1);
                tp.arena_mut().ty_fun(hty, t2)
            };
            (fb, ff, fc, fa, fl, fb_ty, ff_ty, fc_ty, fa_ty, fl_ty)
        };

        let lt_le_tr = ref_core(core, &mut tp, prov.nat_lt_le_trans)?;
        let lt_neq = ref_core(core, &mut tp, prov.nat_lt_not_eq)?;
        let le_refl_h = ref_core(core, &mut tp, prov.nat_le_refl)?;
        let le_suc_r_h = ref_core(core, &mut tp, prov.nat_le_suc_r)?;
        let le_trans_h = ref_core(core, &mut tp, prov.nat_le_trans)?;

        // Clause 1: BVar
        let p_cl1 = {
            let ve = tp.arena_mut().mk_fvar(30, lhty);
            let vn = tp.arena_mut().mk_fvar(31, nat);
            let vy = tp.arena_mut().mk_fvar(32, hty);
            let opt_ty = ty_pair(tp.arena_mut(), b, hty);
            let h_wf = mk_ty_wf(tp.arena_mut(), vsig, vy);
            let nth_t = mk_list_nth(tp.arena_mut(), hty, ve, vn);
            let ct = mk_c_true(tp.arena_mut());
            let pt = mk_pair(tp.arena_mut(), b, hty, ct, vy);
            let h_nth = tp.arena_mut().mk_eq_typed(opt_ty, nth_t, pt);
            let hc = mk_c_and(tp.arena_mut(), h_wf, h_nth);
            let len_e = mk_list_len(tp.arena_mut(), hty, ve);
            let h_le = mk_nat_le(tp.arena_mut(), len_e, vd);

            let a_hc = tp.assume(hc);
            let p_nth = tp.conj_r(l, a_hc);
            let e_i = tp.forall_elim(l, nth_some_lt_len, ve);
            let e_bt = beta_app(&mut tp, e_i.concl)?;
            let e_b = tp.eq_mp(e_bt, e_i);
            let e_ii = tp.forall_elim_many(l, e_b, &[vn, vy]);
            let n_lt_len = tp.mp(l, e_ii, p_nth);

            let a_le = tp.assume(h_le);
            let llt_i = tp.inst_term(lt_le_tr, vec![(0, nat, vn), (1, nat, len_e), (2, nat, vd)]);
            let n_lt_d = tp.mp_many(l, llt_i, &[n_lt_len, a_le]);
            let lneq_i = tp.inst_term(lt_neq, vec![(0, nat, vn), (1, nat, vd)]);
            let neq_nd = tp.mp(l, lneq_i, n_lt_d);

            let not_d_lt_n = {
                let d_lt_n = mk_nat_lt(tp.arena_mut(), vd, vn);
                let u_lt = unfold_const_app_in_tp(core, &mut tp, C_NAT_LT, &[], &[vn, vd])?;
                let sn_le_d = tp.eq_mp(u_lt, n_lt_d);
                let le_r = tp.inst_term(le_refl_h, vec![(0, nat, vn)]);
                let lsr_i = tp.inst_term(le_suc_r_h, vec![(0, nat, vn), (1, nat, vn)]);
                let n_le_sn = tp.mp(l, lsr_i, le_r);
                let sn = mk_nat_suc(tp.arena_mut(), vn);
                let ltr_i = tp.inst_term(le_trans_h, vec![(0, nat, vn), (1, nat, sn), (2, nat, vd)]);
                let n_le_d = tp.mp_many(l, ltr_i, &[n_le_sn, sn_le_d]);
                let a_dlt = tp.assume(d_lt_n);
                let llt2 = tp.inst_term(lt_le_tr, vec![(0, nat, vd), (1, nat, vn), (2, nat, vd)]);
                let d_lt_d = tp.mp_many(l, llt2, &[a_dlt, n_le_d]);
                let lneq2 = tp.inst_term(lt_neq, vec![(0, nat, vd), (1, nat, vd)]);
                let neq_dd = tp.mp(l, lneq2, d_lt_d);
                let r_vd = tp.refl(vd);
                let fls = tp.not_elim(l, neq_dd, r_vd);
                tp.not_intro(l, d_lt_n, fls)
            };

            let bv = mk_htm_bvar(tp.arena_mut(), vn, vy);
            let u_ib = unfold_const_app_in_tp(core, &mut tp, C_TM_INST_BVAR, &[], &[vd, varg, bv])?;
            let r_bv = tp.inst_term(
                rec_bvar,
                vec![
                    (0, fb_ty, fb_t), (1, ff_ty, ff_t), (2, fc_ty, fc_t), (3, fa_ty, fa_t), (4, fl_ty, fl_t),
                    (8, nat, vn), (9, hty, vy),
                ],
            );
            let r_vd = tp.refl(vd);
            let r_bv_d = tp.mk_comb(r_bv, r_vd);
            let bt = tp.beta_n(fb_t, &[vn, vy, vd]);
            let s2 = tp.trans_chain(&[u_ib, r_bv_d, bt]);
            let (_, _, c1_tm) = dest_eq_res(&tp, s2.concl, "ib bv c1")?;
            let (c1f, c1e) = dest_app_res(&tp, c1_tm, "ib bv c1e")?;
            let (c1f2, c1t) = dest_app_res(&tp, c1f, "ib bv c1t")?;
            let (_, c1p) = dest_app_res(&tp, c1f2, "ib bv c1p")?;
            let cf1 = cond_if_false(&mut tp, l, htm, c1p, c1t, c1e, neq_nd);
            let (c2f, c2e) = dest_app_res(&tp, c1e, "ib bv c2e")?;
            let (c2f2, c2t) = dest_app_res(&tp, c2f, "ib bv c2t")?;
            let (_, c2p) = dest_app_res(&tp, c2f2, "ib bv c2p")?;
            let cf2 = cond_if_false(&mut tp, l, htm, c2p, c2t, c2e, not_d_lt_n);
            let res_eq = tp.trans_chain(&[s2, cf1, cf2]);
            let d_le = tp.disch(l, h_le, res_eq);
            let g_a = tp.forall_intro(l, 9, htm, d_le);
            let g_da = tp.forall_intro(l, 8, nat, g_a);
            let b3 = tp.beta_n(cl_rel, &[ve, bv, vy]);
            let r_eq = tp.eq_mp_rev(b3, g_da);
            let d = tp.disch(l, hc, r_eq);
            let g1 = tp.forall_intro(l, 32, hty, d);
            let g2 = tp.forall_intro(l, 31, nat, g1);
            tp.forall_intro(l, 30, lhty, g2)
        };

        // Clause 2: FVar
        let p_cl2 = {
            let ve = tp.arena_mut().mk_fvar(30, lhty);
            let vn = tp.arena_mut().mk_fvar(31, nat);
            let vy = tp.arena_mut().mk_fvar(32, hty);
            let h_wf = mk_ty_wf(tp.arena_mut(), vsig, vy);
            let len_e = mk_list_len(tp.arena_mut(), hty, ve);
            let h_le = mk_nat_le(tp.arena_mut(), len_e, vd);
            let fv = mk_htm_fvar(tp.arena_mut(), vn, vy);
            let u_ib = unfold_const_app_in_tp(core, &mut tp, C_TM_INST_BVAR, &[], &[vd, varg, fv])?;
            let r_fv = tp.inst_term(
                rec_fvar,
                vec![
                    (0, fb_ty, fb_t), (1, ff_ty, ff_t), (2, fc_ty, fc_t), (3, fa_ty, fa_t), (4, fl_ty, fl_t),
                    (8, nat, vn), (9, hty, vy),
                ],
            );
            let r_vd = tp.refl(vd);
            let r_fv_d = tp.mk_comb(r_fv, r_vd);
            let bt = tp.beta_n(ff_t, &[vn, vy, vd]);
            let res_eq = tp.trans_chain(&[u_ib, r_fv_d, bt]);
            let d_le = tp.disch(l, h_le, res_eq);
            let g_a = tp.forall_intro(l, 9, htm, d_le);
            let g_da = tp.forall_intro(l, 8, nat, g_a);
            let b3 = tp.beta_n(cl_rel, &[ve, fv, vy]);
            let r_eq = tp.eq_mp_rev(b3, g_da);
            let d = tp.disch(l, h_wf, r_eq);
            let g1 = tp.forall_intro(l, 32, hty, d);
            let g2 = tp.forall_intro(l, 31, nat, g1);
            tp.forall_intro(l, 30, lhty, g2)
        };

        // Clause 3: Const
        let p_cl3 = {
            let ve = tp.arena_mut().mk_fvar(30, lhty);
            let vn = tp.arena_mut().mk_fvar(31, nat);
            let vtys = tp.arena_mut().mk_fvar(32, lhty);
            let ar_ty = ty_pair(tp.arena_mut(), nat, hty);
            let c_cs = tp.arena_mut().mk_const0(C_SIG_CONST_SIG);
            let lu = mk_app2(tp.arena_mut(), c_cs, vsig, vn);
            let lu_s = mk_snd(tp.arena_mut(), b, ar_ty, lu);
            let c_ar = mk_fst(tp.arena_mut(), nat, hty, lu_s);
            let c_st = mk_snd(tp.arena_mut(), nat, hty, lu_s);
            let h_lu = mk_fst(tp.arena_mut(), b, ar_ty, lu);
            let len_t = mk_list_len(tp.arena_mut(), hty, vtys);
            let h_len = tp.arena_mut().mk_eq_typed(nat, len_t, c_ar);
            let tywf_s = {
                let c = tp.arena_mut().mk_const0(C_TY_WF);
                tp.arena_mut().mk_app(c, vsig)
            };
            let h_all = mk_list_all(tp.arena_mut(), hty, tywf_s, vtys);
            let hc2 = mk_c_and(tp.arena_mut(), h_len, h_all);
            let hc = mk_c_and(tp.arena_mut(), h_lu, hc2);
            let len_e = mk_list_len(tp.arena_mut(), hty, ve);
            let h_le = mk_nat_le(tp.arena_mut(), len_e, vd);
            let c_tm = mk_htm_const(tp.arena_mut(), vn, vtys);
            let c_tsl = tp.arena_mut().mk_const0(C_TY_SUBST_LIST);
            let c_ty = mk_app2(tp.arena_mut(), c_tsl, vtys, c_st);
            let u_ib = unfold_const_app_in_tp(core, &mut tp, C_TM_INST_BVAR, &[], &[vd, varg, c_tm])?;
            let r_c = tp.inst_term(
                rec_const,
                vec![
                    (0, fb_ty, fb_t), (1, ff_ty, ff_t), (2, fc_ty, fc_t), (3, fa_ty, fa_t), (4, fl_ty, fl_t),
                    (8, nat, vn), (10, lhty, vtys),
                ],
            );
            let r_vd = tp.refl(vd);
            let r_c_d = tp.mk_comb(r_c, r_vd);
            let bt = tp.beta_n(fc_t, &[vn, vtys, vd]);
            let res_eq = tp.trans_chain(&[u_ib, r_c_d, bt]);
            let d_le = tp.disch(l, h_le, res_eq);
            let g_a = tp.forall_intro(l, 9, htm, d_le);
            let g_da = tp.forall_intro(l, 8, nat, g_a);
            let b3 = tp.beta_n(cl_rel, &[ve, c_tm, c_ty]);
            let r_eq = tp.eq_mp_rev(b3, g_da);
            let d = tp.disch(l, hc, r_eq);
            let g1 = tp.forall_intro(l, 32, lhty, d);
            let g2 = tp.forall_intro(l, 31, nat, g1);
            tp.forall_intro(l, 30, lhty, g2)
        };

        // Clause 4: App
        let p_cl4 = {
            let ve = tp.arena_mut().mk_fvar(30, lhty);
            let vf = tp.arena_mut().mk_fvar(31, htm);
            let vx = tp.arena_mut().mk_fvar(32, htm);
            let vdom = tp.arena_mut().mk_fvar(33, hty);
            let vcod = tp.arena_mut().mk_fvar(34, hty);
            let fty = mk_hty_fun(tp.arena_mut(), vdom, vcod);
            let hf = mk_app3(tp.arena_mut(), cl_rel, ve, vf, fty);
            let hx = mk_app3(tp.arena_mut(), cl_rel, ve, vx, vdom);
            let hc = mk_c_and(tp.arena_mut(), hf, hx);
            let a_hc = tp.assume(hc);
            let len_e = mk_list_len(tp.arena_mut(), hty, ve);
            let h_le = mk_nat_le(tp.arena_mut(), len_e, vd);
            let a_le = tp.assume(h_le);

            let bf = tp.beta_n(cl_rel, &[ve, vf, fty]);
            let bx = tp.beta_n(cl_rel, &[ve, vx, vdom]);
            let cf = tp.conj_l(l, a_hc);
            let cx = tp.conj_r(l, a_hc);
            let ef = tp.eq_mp(bf, cf);
            let ex = tp.eq_mp(bx, cx);
            let ef_i = tp.forall_elim_many(l, ef, &[vd, varg]);
            let ex_i = tp.forall_elim_many(l, ex, &[vd, varg]);
            let ih_f = tp.mp(l, ef_i, a_le);
            let ih_x = tp.mp(l, ex_i, a_le);

            let app_fx = mk_htm_app(tp.arena_mut(), vf, vx);
            let u_ib = unfold_const_app_in_tp(core, &mut tp, C_TM_INST_BVAR, &[], &[vd, varg, app_fx])?;
            let u_ib_f = unfold_const_app_in_tp(core, &mut tp, C_TM_INST_BVAR, &[], &[vd, varg, vf])?;
            let u_ib_x = unfold_const_app_in_tp(core, &mut tp, C_TM_INST_BVAR, &[], &[vd, varg, vx])?;
            let r_a = tp.inst_term(
                rec_app,
                vec![
                    (0, fb_ty, fb_t), (1, ff_ty, ff_t), (2, fc_ty, fc_t), (3, fa_ty, fa_t), (4, fl_ty, fl_t),
                    (11, htm, vf), (12, htm, vx),
                ],
            );
            let r_vd = tp.refl(vd);
            let r_a_d = tp.mk_comb(r_a, r_vd);
            let rf_rec = mk_htm_rec(tp.arena_mut(), nh, fb_t, ff_t, fc_t, fa_t, fl_t, vf);
            let rx_rec = mk_htm_rec(tp.arena_mut(), nh, fb_t, ff_t, fc_t, fa_t, fl_t, vx);
            let bt = tp.beta_n(fa_t, &[vf, vx, rf_rec, rx_rec, vd]);
            let uf_sym = tp.sym(u_ib_f);
            let ux_sym = tp.sym(u_ib_x);
            let eq_f_rec = tp.trans(uf_sym, ih_f);
            let eq_x_rec = tp.trans(ux_sym, ih_x);
            let app_c = tp.arena_mut().mk_const0(C_HTM_APP);
            let ap_rw = tp.app2_eq(app_c, eq_f_rec, eq_x_rec);
            let res_eq = tp.trans_chain(&[u_ib, r_a_d, bt, ap_rw]);
            let d_le = tp.disch(l, h_le, res_eq);
            let g_a = tp.forall_intro(l, 9, htm, d_le);
            let g_da = tp.forall_intro(l, 8, nat, g_a);
            let b3 = tp.beta_n(cl_rel, &[ve, app_fx, vcod]);
            let r_eq = tp.eq_mp_rev(b3, g_da);
            let d = tp.disch(l, hc, r_eq);
            let g1 = tp.forall_intro(l, 34, hty, d);
            let g2 = tp.forall_intro(l, 33, hty, g1);
            let g3 = tp.forall_intro(l, 32, htm, g2);
            let g4 = tp.forall_intro(l, 31, htm, g3);
            tp.forall_intro(l, 30, lhty, g4)
        };

        // Clause 5: Abs
        let p_cl5 = {
            let ve = tp.arena_mut().mk_fvar(30, lhty);
            let vdom = tp.arena_mut().mk_fvar(31, hty);
            let vf = tp.arena_mut().mk_fvar(32, htm);
            let vcod = tp.arena_mut().mk_fvar(33, hty);
            let ce = mk_cons(tp.arena_mut(), hty, vdom, ve);
            let h_wf = mk_ty_wf(tp.arena_mut(), vsig, vdom);
            let h_b = mk_app3(tp.arena_mut(), cl_rel, ce, vf, vcod);
            let hc = mk_c_and(tp.arena_mut(), h_wf, h_b);
            let a_hc = tp.assume(hc);
            let len_e = mk_list_len(tp.arena_mut(), hty, ve);
            let h_le = mk_nat_le(tp.arena_mut(), len_e, vd);
            let a_le = tp.assume(h_le);

            let ln_cons = {
                let r = ref_core(core, &mut tp, prov.list_len_cons)?;
                tp.inst_type(r, vec![(0, hty)])
            };
            let len_ce = tp.inst_term(ln_cons, vec![(0, hty, vdom), (1, lhty, ve)]);
            let lsi = ref_core(core, &mut tp, prov.nat_lt_suc_iff)?;
            let sd = mk_nat_suc(tp.arena_mut(), vd);
            let lsi_i = tp.inst_term(lsi, vec![(0, nat, len_e), (1, nat, vd)]);
            let len_lt_sd = tp.eq_mp_rev(lsi_i, a_le);
            let u_lt = unfold_const_app_in_tp(core, &mut tp, C_NAT_LT, &[], &[len_e, sd])?;
            let slen_le_sd = tp.eq_mp(u_lt, len_lt_sd);
            let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
            let r_sd = tp.refl(sd);
            let le_rw = tp.app2_eq(le_c, len_ce, r_sd);
            let h_le_ce = tp.eq_mp_rev(le_rw, slen_le_sd);

            let bb = tp.beta_n(cl_rel, &[ce, vf, vcod]);
            let cb = tp.conj_r(l, a_hc);
            let eb = tp.eq_mp(bb, cb);
            let eb_i = tp.forall_elim_many(l, eb, &[sd, varg]);
            let ih_f = tp.mp(l, eb_i, h_le_ce);

            let abs_f = mk_htm_abs(tp.arena_mut(), vdom, vf);
            let u_ib = unfold_const_app_in_tp(core, &mut tp, C_TM_INST_BVAR, &[], &[vd, varg, abs_f])?;
            let u_ib_f = unfold_const_app_in_tp(core, &mut tp, C_TM_INST_BVAR, &[], &[sd, varg, vf])?;
            let r_l = tp.inst_term(
                rec_abs,
                vec![
                    (0, fb_ty, fb_t), (1, ff_ty, ff_t), (2, fc_ty, fc_t), (3, fa_ty, fa_t), (4, fl_ty, fl_t),
                    (9, hty, vdom), (11, htm, vf),
                ],
            );
            let r_vd = tp.refl(vd);
            let r_l_d = tp.mk_comb(r_l, r_vd);
            let rf_rec = mk_htm_rec(tp.arena_mut(), nh, fb_t, ff_t, fc_t, fa_t, fl_t, vf);
            let bt = tp.beta_n(fl_t, &[vdom, vf, rf_rec, vd]);
            let uf_sym = tp.sym(u_ib_f);
            let eq_f_rec = tp.trans(uf_sym, ih_f);
            let abs_c = tp.arena_mut().mk_const0(C_HTM_ABS);
            let r_dom = tp.refl(vdom);
            let abs_rw = tp.app2_eq(abs_c, r_dom, eq_f_rec);
            let res_eq = tp.trans_chain(&[u_ib, r_l_d, bt, abs_rw]);
            let d_le = tp.disch(l, h_le, res_eq);
            let g_a = tp.forall_intro(l, 9, htm, d_le);
            let g_da = tp.forall_intro(l, 8, nat, g_a);
            let fty = mk_hty_fun(tp.arena_mut(), vdom, vcod);
            let b3 = tp.beta_n(cl_rel, &[ve, abs_f, fty]);
            let r_eq = tp.eq_mp_rev(b3, g_da);
            let d = tp.disch(l, hc, r_eq);
            let g1 = tp.forall_intro(l, 33, hty, d);
            let g2 = tp.forall_intro(l, 32, htm, g1);
            let g3 = tp.forall_intro(l, 31, hty, g2);
            tp.forall_intro(l, 30, lhty, g3)
        };

        let cl45 = tp.conj(l, p_cl4, p_cl5);
        let cl345 = tp.conj(l, p_cl3, cl45);
        let cl2345 = tp.conj(l, p_cl2, cl345);
        let cl_all = tp.conj(l, p_cl1, cl2345);
        let res_app = tp.mp(l, inst_r, cl_all);
        let b3_0 = tp.beta_n(cl_rel, &[venv0, vt0, vty0]);
        let res = tp.eq_mp(b3_0, res_app);
        let _ = tp.disch(l, hyp, res);
        admit_tp(core, &tp, "rh_tm_inst_bvar_closed")?
    };

    // 21. `tm_inst_bvar_nil`
    let tm_inst_bvar_nil = {
        let mut a = TheoryArena::new();
        register_prov_holw_v2_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let hty = ty_hty(&mut a);
        let lhty = ty_list(&mut a, hty);
        let htm = ty_htm(&mut a);
        let sig = ty_sig(&mut a);
        let vsig = a.mk_fvar(0, sig);
        let vt = a.mk_fvar(1, htm);
        let vty = a.mk_fvar(2, hty);
        let vd = a.mk_fvar(3, nat);
        let varg = a.mk_fvar(4, htm);
        let nil_ty = mk_nil(&mut a, hty);
        let h1 = mk_tm_has_ty(&mut a, vsig, nil_ty, vt, vty);
        let mut tp = TheoryProof::new(&mut a);
        let cl = ref_core(core, &mut tp, tm_inst_bvar_closed)?;
        let cl_i = tp.inst_term(cl, vec![(0, sig, vsig), (1, lhty, nil_ty), (2, htm, vt), (3, hty, vty)]);
        let a1 = tp.assume(h1);
        let p_all = tp.mp(l, cl_i, a1);
        let ln_nil = {
            let r = ref_core(core, &mut tp, prov.list_len_nil)?;
            tp.inst_type(r, vec![(0, hty)])
        };
        let z_le_d = {
            let r = ref_core(core, &mut tp, prov.nat_le_zero)?;
            tp.inst_term(r, vec![(0, nat, vd)])
        };
        let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
        let r_vd = tp.refl(vd);
        let le_rw = tp.app2_eq(le_c, ln_nil, r_vd);
        let h_le = tp.eq_mp_rev(le_rw, z_le_d);
        let p_i = tp.forall_elim_many(l, p_all, &[vd, varg]);
        let res = tp.mp(l, p_i, h_le);
        let _ = tp.disch(l, h1, res);
        admit_tp(core, &tp, "rh_tm_inst_bvar_nil")?
    };

    // 22. `rh_trans` (NIL hyps)
    let rh_trans = {
        let mut a = TheoryArena::new();
        register_prov_holw_v2_sigs(&mut a);
        let hty = ty_hty(&mut a);
        let htm = ty_htm(&mut a);
        let lhtm = ty_list(&mut a, htm);
        let sig = ty_sig(&mut a);
        let vsig = a.mk_fvar(0, sig);
        let vctx = a.mk_fvar(1, lhtm);
        let vty = a.mk_fvar(2, hty);
        let vt1 = a.mk_fvar(3, htm);
        let vt2 = a.mk_fvar(4, htm);
        let vt3 = a.mk_fvar(5, htm);
        let nil_tm = mk_nil(&mut a, htm);
        let eq12 = mk_htm_eq(&mut a, vty, vt1, vt2);
        let eq23 = mk_htm_eq(&mut a, vty, vt2, vt3);
        let eq13 = mk_htm_eq(&mut a, vty, vt1, vt3);
        let h1 = mk_hol_derivable(&mut a, vsig, vctx, nil_tm, eq12);
        let h2 = mk_hol_derivable(&mut a, vsig, vctx, nil_tm, eq23);
        let mut tp = TheoryProof::new(&mut a);
        let tr = ref_core(core, &mut tp, prov.hol_deriv_trans)?;
        let tr_i = tp.inst_term(
            tr,
            vec![
                (0, sig, vsig), (1, lhtm, vctx), (10, lhtm, nil_tm), (11, lhtm, nil_tm),
                (16, hty, vty), (12, htm, vt1), (13, htm, vt2), (14, htm, vt3),
            ],
        );
        let a1 = tp.assume(h1);
        let a2 = tp.assume(h2);
        let raw = tp.mp_many(l, tr_i, &[a1, a2]);
        let an = {
            let r = ref_core(core, &mut tp, nl.append_nil)?;
            let rt = tp.inst_type(r, vec![(0, htm)]);
            tp.inst_term(rt, vec![(0, lhtm, nil_tm)])
        };
        let c_hd = tp.arena_mut().mk_const0(C_HOL_DERIVABLE);
        let hd_sc = mk_app2(tp.arena_mut(), c_hd, vsig, vctx);
        let rw1 = tp.app_eq(hd_sc, an);
        let r_13 = tp.refl(eq13);
        let rw = tp.mk_comb(rw1, r_13);
        let res = tp.eq_mp(rw, raw);
        let _ = tp.disch_many(l, &[h1, h2], res);
        admit_tp(core, &tp, "rh_trans")?
    };

    // 23. `rh_mk_comb` (NIL hyps)
    let rh_mk_comb = {
        let mut a = TheoryArena::new();
        register_prov_holw_v2_sigs(&mut a);
        let hty = ty_hty(&mut a);
        let htm = ty_htm(&mut a);
        let lhtm = ty_list(&mut a, htm);
        let sig = ty_sig(&mut a);
        let vsig = a.mk_fvar(0, sig);
        let vctx = a.mk_fvar(1, lhtm);
        let vty1 = a.mk_fvar(2, hty);
        let vty2 = a.mk_fvar(3, hty);
        let vf1 = a.mk_fvar(4, htm);
        let vf2 = a.mk_fvar(5, htm);
        let va1 = a.mk_fvar(6, htm);
        let va2 = a.mk_fvar(7, htm);
        let nil_tm = mk_nil(&mut a, htm);
        let fty = mk_hty_fun(&mut a, vty1, vty2);
        let eqf = mk_htm_eq(&mut a, fty, vf1, vf2);
        let eqa = mk_htm_eq(&mut a, vty1, va1, va2);
        let h1 = mk_hol_derivable(&mut a, vsig, vctx, nil_tm, eqf);
        let h2 = mk_hol_derivable(&mut a, vsig, vctx, nil_tm, eqa);
        let mut tp = TheoryProof::new(&mut a);
        let mc = ref_core(core, &mut tp, prov.hol_deriv_mk_comb)?;
        let mc_i = tp.inst_term(
            mc,
            vec![
                (0, sig, vsig), (1, lhtm, vctx), (10, lhtm, nil_tm), (11, lhtm, nil_tm),
                (16, hty, vty1), (17, hty, vty2), (12, htm, vf1), (13, htm, vf2), (14, htm, va1), (15, htm, va2),
            ],
        );
        let a1 = tp.assume(h1);
        let a2 = tp.assume(h2);
        let raw = tp.mp_many(l, mc_i, &[a1, a2]);
        let an = {
            let r = ref_core(core, &mut tp, nl.append_nil)?;
            let rt = tp.inst_type(r, vec![(0, htm)]);
            tp.inst_term(rt, vec![(0, lhtm, nil_tm)])
        };
        let c_hd = tp.arena_mut().mk_const0(C_HOL_DERIVABLE);
        let hd_sc = mk_app2(tp.arena_mut(), c_hd, vsig, vctx);
        let f1a1 = mk_htm_app(tp.arena_mut(), vf1, va1);
        let f2a2 = mk_htm_app(tp.arena_mut(), vf2, va2);
        let oc = mk_htm_eq(tp.arena_mut(), vty2, f1a1, f2a2);
        let rw1 = tp.app_eq(hd_sc, an);
        let r_oc = tp.refl(oc);
        let rw = tp.mk_comb(rw1, r_oc);
        let res = tp.eq_mp(rw, raw);
        let _ = tp.disch_many(l, &[h1, h2], res);
        admit_tp(core, &tp, "rh_mk_comb")?
    };

    // 24. `rh_eq_mp` (NIL hyps)
    let rh_eq_mp = {
        let mut a = TheoryArena::new();
        register_prov_holw_v2_sigs(&mut a);
        let htm = ty_htm(&mut a);
        let lhtm = ty_list(&mut a, htm);
        let sig = ty_sig(&mut a);
        let vsig = a.mk_fvar(0, sig);
        let vctx = a.mk_fvar(1, lhtm);
        let vp = a.mk_fvar(2, htm);
        let vq = a.mk_fvar(3, htm);
        let nil_tm = mk_nil(&mut a, htm);
        let hbool = mk_hty_bool(&mut a);
        let eqpq = mk_htm_eq(&mut a, hbool, vp, vq);
        let h1 = mk_hol_derivable(&mut a, vsig, vctx, nil_tm, eqpq);
        let h2 = mk_hol_derivable(&mut a, vsig, vctx, nil_tm, vp);
        let mut tp = TheoryProof::new(&mut a);
        let em = ref_core(core, &mut tp, prov.hol_deriv_eq_mp)?;
        let em_i = tp.inst_term(
            em,
            vec![
                (0, sig, vsig), (1, lhtm, vctx), (10, lhtm, nil_tm), (11, lhtm, nil_tm),
                (12, htm, vp), (13, htm, vq),
            ],
        );
        let a1 = tp.assume(h1);
        let a2 = tp.assume(h2);
        let raw = tp.mp_many(l, em_i, &[a1, a2]);
        let an = {
            let r = ref_core(core, &mut tp, nl.append_nil)?;
            let rt = tp.inst_type(r, vec![(0, htm)]);
            tp.inst_term(rt, vec![(0, lhtm, nil_tm)])
        };
        let c_hd = tp.arena_mut().mk_const0(C_HOL_DERIVABLE);
        let hd_sc = mk_app2(tp.arena_mut(), c_hd, vsig, vctx);
        let rw1 = tp.app_eq(hd_sc, an);
        let r_q = tp.refl(vq);
        let rw = tp.mk_comb(rw1, r_q);
        let res = tp.eq_mp(rw, raw);
        let _ = tp.disch_many(l, &[h1, h2], res);
        admit_tp(core, &tp, "rh_eq_mp")?
    };

    // 25. `rh_truth`
    let rh_truth = {
        let mut a = TheoryArena::new();
        register_prov_holw_v2_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let hty = ty_hty(&mut a);
        let lhty = ty_list(&mut a, hty);
        let htm = ty_htm(&mut a);
        let lhtm = ty_list(&mut a, htm);
        let sig = ty_sig(&mut a);
        let vsig = a.mk_fvar(0, sig);
        let vctx = a.mk_fvar(1, lhtm);
        let nil_ty = mk_nil(&mut a, hty);
        let nil_tm = mk_nil(&mut a, htm);
        let hbool = mk_hty_bool(&mut a);
        let bb = mk_hty_fun(&mut a, hbool, hbool);
        let nz = mk_nat_zero(&mut a);
        let bv0 = mk_htm_bvar(&mut a, nz, hbool);
        let id_tm = mk_htm_abs(&mut a, hbool, bv0);
        let mut tp = TheoryProof::new(&mut a);

        let wf_b = {
            let r = ref_core(core, &mut tp, ty_wf_bool)?;
            tp.inst_term(r, vec![(0, sig, vsig)])
        };
        let env1 = mk_cons(tp.arena_mut(), hty, hbool, nil_ty);
        let nth0 = {
            let r = ref_core(core, &mut tp, prov.list_nth_zero)?;
            let rt = tp.inst_type(r, vec![(0, hty)]);
            tp.inst_term(rt, vec![(0, hty, hbool), (1, lhty, nil_ty)])
        };
        let p_bv0 = {
            let r = ref_core(core, &mut tp, tm_has_ty_bvar)?;
            let i = tp.inst_term(r, vec![(0, sig, vsig), (1, lhty, env1), (2, nat, nz), (3, hty, hbool)]);
            tp.mp_many(l, i, &[wf_b, nth0])
        };
        let p_id = {
            let r = ref_core(core, &mut tp, tm_has_ty_abs)?;
            let i = tp.inst_term(r, vec![(0, sig, vsig), (1, lhty, nil_ty), (2, hty, hbool), (3, htm, bv0), (4, hty, hbool)]);
            tp.mp_many(l, i, &[wf_b, p_bv0])
        };
        let rf = ref_core(core, &mut tp, prov.hol_deriv_refl)?;
        let rf_i = tp.inst_term(rf, vec![(0, sig, vsig), (1, lhtm, vctx), (12, htm, id_tm), (16, hty, bb)]);
        let d_id = tp.mp(l, rf_i, p_id);
        let u_tr = unfold_const_app_in_tp(core, &mut tp, C_HTM_TRUE, &[], &[])?;
        let c_hd = tp.arena_mut().mk_const0(C_HOL_DERIVABLE);
        let hd_fn = mk_app3(tp.arena_mut(), c_hd, vsig, vctx, nil_tm);
        let rw = tp.app_eq(hd_fn, u_tr);
        let _ = tp.eq_mp_rev(rw, d_id);
        admit_tp(core, &tp, "rh_truth")?
    };

    // 26. `rh_eq_sym`
    let rh_eq_sym = {
        let mut a = TheoryArena::new();
        register_prov_holw_v2_sigs(&mut a);
        let hty = ty_hty(&mut a);
        let lhty = ty_list(&mut a, hty);
        let htm = ty_htm(&mut a);
        let lhtm = ty_list(&mut a, htm);
        let sig = ty_sig(&mut a);
        let vsig = a.mk_fvar(0, sig);
        let vctx = a.mk_fvar(1, lhtm);
        let vty = a.mk_fvar(2, hty);
        let vt1 = a.mk_fvar(3, htm);
        let vt2 = a.mk_fvar(4, htm);
        let nil_ty = mk_nil(&mut a, hty);
        let nil_tm = mk_nil(&mut a, htm);
        let hbool = mk_hty_bool(&mut a);
        let h1 = mk_ty_wf(&mut a, vsig, vty);
        let h2 = mk_tm_has_ty(&mut a, vsig, nil_ty, vt1, vty);
        let eq12 = mk_htm_eq(&mut a, vty, vt1, vt2);
        let h3 = mk_hol_derivable(&mut a, vsig, vctx, nil_tm, eq12);
        let mut tp = TheoryProof::new(&mut a);

        let nz = mk_nat_zero(tp.arena_mut());
        let tys1 = mk_cons(tp.arena_mut(), hty, vty, nil_ty);
        let eq_c = mk_htm_const(tp.arena_mut(), nz, tys1);
        let ty_b = mk_hty_fun(tp.arena_mut(), vty, hbool);
        let eq_ty = mk_hty_fun(tp.arena_mut(), vty, ty_b);
        let a1 = tp.assume(h1);
        let a2 = tp.assume(h2);
        let a3 = tp.assume(h3);

        let p_eqc = {
            let r = ref_core(core, &mut tp, tm_has_ty_eq_const)?;
            let i = tp.inst_term(r, vec![(0, sig, vsig), (1, lhty, nil_ty), (2, hty, vty)]);
            tp.mp(l, i, a1)
        };
        let rf = ref_core(core, &mut tp, prov.hol_deriv_refl)?;
        let mc = ref_core(core, &mut tp, rh_mk_comb)?;
        let em = ref_core(core, &mut tp, rh_eq_mp)?;

        let rf_eq = tp.inst_term(rf, vec![(0, sig, vsig), (1, lhtm, vctx), (12, htm, eq_c), (16, hty, eq_ty)]);
        let d_req = tp.mp(l, rf_eq, p_eqc);
        let mc1 = tp.inst_term(mc, vec![(0, sig, vsig), (1, lhtm, vctx), (2, hty, vty), (3, hty, ty_b), (4, htm, eq_c), (5, htm, eq_c), (6, htm, vt1), (7, htm, vt2)]);
        let d_e1 = tp.mp_many(l, mc1, &[d_req, a3]);
        let rf_t1 = tp.inst_term(rf, vec![(0, sig, vsig), (1, lhtm, vctx), (12, htm, vt1), (16, hty, vty)]);
        let d_rt1 = tp.mp(l, rf_t1, a2);
        let eq_t1 = mk_htm_app(tp.arena_mut(), eq_c, vt1);
        let eq_t2 = mk_htm_app(tp.arena_mut(), eq_c, vt2);
        let mc2 = tp.inst_term(mc, vec![(0, sig, vsig), (1, lhtm, vctx), (2, hty, vty), (3, hty, hbool), (4, htm, eq_t1), (5, htm, eq_t2), (6, htm, vt1), (7, htm, vt1)]);
        let d_e2 = tp.mp_many(l, mc2, &[d_e1, d_rt1]);

        let u_11 = unfold_const_app_in_tp(core, &mut tp, C_HTM_EQ, &[], &[vty, vt1, vt1])?;
        let u_21 = unfold_const_app_in_tp(core, &mut tp, C_HTM_EQ, &[], &[vty, vt2, vt1])?;
        let c_hd = tp.arena_mut().mk_const0(C_HOL_DERIVABLE);
        let hd_fn = mk_app3(tp.arena_mut(), c_hd, vsig, vctx, nil_tm);
        let rw11 = tp.app_eq(hd_fn, u_11);
        let d_rt1_raw = tp.eq_mp(rw11, d_rt1);
        let eq_11_raw = mk_htm_app(tp.arena_mut(), eq_t1, vt1);
        let eq_21_raw = mk_htm_app(tp.arena_mut(), eq_t2, vt1);
        let em_i = tp.inst_term(em, vec![(0, sig, vsig), (1, lhtm, vctx), (2, htm, eq_11_raw), (3, htm, eq_21_raw)]);
        let d_21_raw = tp.mp_many(l, em_i, &[d_e2, d_rt1_raw]);
        let rw21 = tp.app_eq(hd_fn, u_21);
        let res = tp.eq_mp_rev(rw21, d_21_raw);
        let _ = tp.disch_many(l, &[h1, h2, h3], res);
        admit_tp(core, &tp, "rh_eq_sym")?
    };

    // 27. `rh_eqt_intro`
    let rh_eqt_intro = {
        let mut a = TheoryArena::new();
        register_prov_holw_v2_sigs(&mut a);
        let htm = ty_htm(&mut a);
        let lhtm = ty_list(&mut a, htm);
        let sig = ty_sig(&mut a);
        let vsig = a.mk_fvar(0, sig);
        let vctx = a.mk_fvar(1, lhtm);
        let vp = a.mk_fvar(2, htm);
        let nil_tm = mk_nil(&mut a, htm);
        let htrue = mk_htm_true(&mut a);
        let hbool = mk_hty_bool(&mut a);
        let h1 = mk_hol_derivable(&mut a, vsig, vctx, nil_tm, vp);
        let mut tp = TheoryProof::new(&mut a);

        let da = ref_core(core, &mut tp, prov.hol_deriv_deduct_antisym)?;
        let d_tr = {
            let r = ref_core(core, &mut tp, rh_truth)?;
            tp.inst_term(r, vec![(0, sig, vsig), (1, lhtm, vctx)])
        };
        let da_i = tp.inst_term(
            da,
            vec![
                (0, sig, vsig), (1, lhtm, vctx), (10, lhtm, nil_tm), (11, lhtm, nil_tm),
                (12, htm, vp), (13, htm, htrue),
            ],
        );
        let a1 = tp.assume(h1);
        let raw = tp.mp_many(l, da_i, &[a1, d_tr]);
        let fnil = {
            let r = ref_core(core, &mut tp, list_filter_neq_nil)?;
            tp.inst_type(r, vec![(0, htm)])
        };
        let f1 = tp.inst_term(fnil, vec![(0, htm, htrue)]);
        let f2 = tp.inst_term(fnil, vec![(0, htm, vp)]);
        let app_c = tp.arena_mut().mk_const(C_APPEND, vec![htm]);
        let an = {
            let r = ref_core(core, &mut tp, nl.append_nil)?;
            let rt = tp.inst_type(r, vec![(0, htm)]);
            tp.inst_term(rt, vec![(0, lhtm, nil_tm)])
        };
        let ap_rw = tp.app2_eq(app_c, f1, f2);
        let hyps_eq = tp.trans(ap_rw, an);
        let c_hd = tp.arena_mut().mk_const0(C_HOL_DERIVABLE);
        let hd_sc = mk_app2(tp.arena_mut(), c_hd, vsig, vctx);
        let eq_pt = mk_htm_eq(tp.arena_mut(), hbool, vp, htrue);
        let rw1 = tp.app_eq(hd_sc, hyps_eq);
        let r_pt = tp.refl(eq_pt);
        let rw = tp.mk_comb(rw1, r_pt);
        let res = tp.eq_mp(rw, raw);
        let _ = tp.disch(l, h1, res);
        admit_tp(core, &tp, "rh_eqt_intro")?
    };

    // 28. `rh_eqt_elim`
    let rh_eqt_elim = {
        let mut a = TheoryArena::new();
        register_prov_holw_v2_sigs(&mut a);
        let hty = ty_hty(&mut a);
        let htm = ty_htm(&mut a);
        let lhtm = ty_list(&mut a, htm);
        let sig = ty_sig(&mut a);
        let vsig = a.mk_fvar(0, sig);
        let vctx = a.mk_fvar(1, lhtm);
        let vp = a.mk_fvar(2, htm);
        let nil_ty = mk_nil(&mut a, hty);
        let nil_tm = mk_nil(&mut a, htm);
        let hbool = mk_hty_bool(&mut a);
        let htrue = mk_htm_true(&mut a);
        let h1 = mk_tm_has_ty(&mut a, vsig, nil_ty, vp, hbool);
        let eq_pt = mk_htm_eq(&mut a, hbool, vp, htrue);
        let h2 = mk_hol_derivable(&mut a, vsig, vctx, nil_tm, eq_pt);
        let mut tp = TheoryProof::new(&mut a);

        let wf_b = {
            let r = ref_core(core, &mut tp, ty_wf_bool)?;
            tp.inst_term(r, vec![(0, sig, vsig)])
        };
        let a1 = tp.assume(h1);
        let a2 = tp.assume(h2);
        let d_sym = {
            let r = ref_core(core, &mut tp, rh_eq_sym)?;
            let i = tp.inst_term(r, vec![(0, sig, vsig), (1, lhtm, vctx), (2, hty, hbool), (3, htm, vp), (4, htm, htrue)]);
            tp.mp_many(l, i, &[wf_b, a1, a2])
        };
        let d_tr = {
            let r = ref_core(core, &mut tp, rh_truth)?;
            tp.inst_term(r, vec![(0, sig, vsig), (1, lhtm, vctx)])
        };
        let em = ref_core(core, &mut tp, rh_eq_mp)?;
        let em_i = tp.inst_term(em, vec![(0, sig, vsig), (1, lhtm, vctx), (2, htm, htrue), (3, htm, vp)]);
        let res = tp.mp_many(l, em_i, &[d_sym, d_tr]);
        let _ = tp.disch_many(l, &[h1, h2], res);
        admit_tp(core, &tp, "rh_eqt_elim")?
    };

    // Helper: compute `TM_INST_BVAR d arg tm` on small BVAR/APP/ABS + closed subterms
    let eval_inst_bvar_step = |core: &Core,
                               tp: &mut TheoryProof<'_>,
                               d_n: u32,
                               arg: TermId,
                               tm: TermId,
                               closed_eqs: &[(TermId, Step)]|
     -> Result<Step, String> {
        let nat = ty_nat(tp.arena_mut());
        let htm = ty_htm(tp.arena_mut());
        let nh = tp.arena_mut().ty_fun(nat, htm);
        let rec_bvar = {
            let r = ref_core(core, tp, prov.htm_rec_bvar)?;
            tp.inst_type(r, vec![(0, nh)])
        };
        let rec_app = {
            let r = ref_core(core, tp, prov.htm_rec_app)?;
            tp.inst_type(r, vec![(0, nh)])
        };
        let rec_abs = {
            let r = ref_core(core, tp, prov.htm_rec_abs)?;
            tp.inst_type(r, vec![(0, nh)])
        };
        let vd_tm = mk_nat_lit(tp.arena_mut(), d_n);
        let u0 = unfold_const_app_in_tp(core, tp, C_TM_INST_BVAR, &[], &[vd_tm, arg, tm])?;
        let (_, _, ur0) = dest_eq_res(tp, u0.concl, "ev u0")?;
        let (rec_t, _) = dest_app_res(tp, ur0, "ev rec_t")?;
        let (r5, _) = dest_app_res(tp, rec_t, "ev r5")?;
        let (r4, fl) = dest_app_res(tp, r5, "ev fl")?;
        let (r3, fa) = dest_app_res(tp, r4, "ev fa")?;
        let (r2, fc) = dest_app_res(tp, r3, "ev fc")?;
        let (r1, ff) = dest_app_res(tp, r2, "ev ff")?;
        let (_, fb) = dest_app_res(tp, r1, "ev fb")?;
        let hty = ty_hty(tp.arena_mut());
        let lhty = ty_list(tp.arena_mut(), hty);
        let fb_ty = {
            let t1 = tp.arena_mut().ty_fun(hty, nh);
            tp.arena_mut().ty_fun(nat, t1)
        };
        let ff_ty = fb_ty;
        let fc_ty = {
            let t1 = tp.arena_mut().ty_fun(lhty, nh);
            tp.arena_mut().ty_fun(nat, t1)
        };
        let fa_ty = {
            let t1 = tp.arena_mut().ty_fun(nh, nh);
            let t2 = tp.arena_mut().ty_fun(nh, t1);
            let t3 = tp.arena_mut().ty_fun(htm, t2);
            tp.arena_mut().ty_fun(htm, t3)
        };
        let fl_ty = {
            let t1 = tp.arena_mut().ty_fun(nh, nh);
            let t2 = tp.arena_mut().ty_fun(htm, t1);
            tp.arena_mut().ty_fun(hty, t2)
        };
        let c_bvar = tp.arena_mut().mk_const0(C_HTM_BVAR);
        let c_app = tp.arena_mut().mk_const0(C_HTM_APP);
        let c_abs = tp.arena_mut().mk_const0(C_HTM_ABS);
        let lsi = ref_core(core, tp, prov.nat_lt_suc_iff)?;
        let le_z = ref_core(core, tp, prov.nat_le_zero)?;
        let nlt_z = ref_core(core, tp, prov.nat_not_lt_zero)?;

        #[allow(clippy::too_many_arguments)]
        fn go(
            core: &Core,
            tp: &mut TheoryProof<'_>,
            l: &archive_theories::logic::LogicHashes,
            nl: &archive_theories::nat_list::NatListHashes,
            d_n: u32,
            arg: TermId,
            cur: TermId,
            closed_eqs: &[(TermId, Step)],
            fb: TermId, ff: TermId, fc: TermId, fa: TermId, fl: TermId,
            fb_ty: TypeId, ff_ty: TypeId, fc_ty: TypeId, fa_ty: TypeId, fl_ty: TypeId,
            rec_bvar: Step, rec_app: Step, rec_abs: Step,
            c_bvar: TermId, c_app: TermId, c_abs: TermId,
            lsi: Step, le_z: Step, nlt_z: Step,
        ) -> Result<Step, String> {
            let nat = ty_nat(tp.arena_mut());
            let hty = ty_hty(tp.arena_mut());
            let htm = ty_htm(tp.arena_mut());
            let nh = tp.arena_mut().ty_fun(nat, htm);
            let d_tm = mk_nat_lit(tp.arena_mut(), d_n);
            for &(ctm, eq_all) in closed_eqs {
                if cur == ctm {
                    return Ok(tp.inst_term(eq_all, vec![(3, nat, d_tm), (4, htm, arg)]));
                }
            }
            let (f1, a2) = dest_app_res(tp, cur, "ev go 1")?;
            let (hd, a1) = dest_app_res(tp, f1, "ev go 2")?;
            let u_ib = unfold_const_app_in_tp(core, tp, C_TM_INST_BVAR, &[], &[d_tm, arg, cur])?;
            if hd == c_bvar {
                let r = tp.inst_term(
                    rec_bvar,
                    vec![
                        (0, fb_ty, fb), (1, ff_ty, ff), (2, fc_ty, fc), (3, fa_ty, fa), (4, fl_ty, fl),
                        (8, nat, a1), (9, hty, a2),
                    ],
                );
                let r_d = tp.refl(d_tm);
                let rc = tp.mk_comb(r, r_d);
                let bt = tp.beta_n(fb, &[a1, a2, d_tm]);
                let s1 = tp.trans_chain(&[u_ib, rc, bt]);
                let nz = mk_nat_zero(tp.arena_mut());
                let n1 = mk_nat_lit(tp.arena_mut(), 1);
                let n2 = mk_nat_lit(tp.arena_mut(), 2);
                let idx_val = if a1 == nz {
                    0u32
                } else if a1 == n1 {
                    1u32
                } else if a1 == n2 {
                    2u32
                } else {
                    return Err("eval_inst_bvar: unsupported bvar index > 2".to_string());
                };
                let (_, _, c1_tm) = dest_eq_res(tp, s1.concl, "ev bv c1")?;
                let (c1f, c1e) = dest_app_res(tp, c1_tm, "ev bv c1e")?;
                let (c1f2, c1t) = dest_app_res(tp, c1f, "ev bv c1t")?;
                let (_, c1p) = dest_app_res(tp, c1f2, "ev bv c1p")?;
                if idx_val == d_n {
                    let r_a1 = tp.refl(a1);
                    let ct_s = cond_if_true(tp, l, htm, c1p, c1t, c1e, r_a1);
                    return Ok(tp.trans(s1, ct_s));
                }
                let neq_step = {
                    let tx = mk_nat_lit(tp.arena_mut(), idx_val);
                    let ty_n = mk_nat_lit(tp.arena_mut(), d_n);
                    let eq_xy = tp.arena_mut().mk_eq_typed(nat, tx, ty_n);
                    let mut h = tp.assume(eq_xy);
                    let (mut aa, mut bb) = (idx_val, d_n);
                    while aa > 0 && bb > 0 {
                        h = nat_suc_inj_step(tp, nl, h)?;
                        aa -= 1;
                        bb -= 1;
                    }
                    let fls = if aa > 0 {
                        let m = mk_nat_lit(tp.arena_mut(), aa - 1);
                        let nz_step = nat_suc_neq_zero_step(tp, nl, m);
                        tp.not_elim(l, nz_step, h)
                    } else {
                        let m = mk_nat_lit(tp.arena_mut(), bb - 1);
                        let nz_step = nat_suc_neq_zero_step(tp, nl, m);
                        let hs = tp.sym(h);
                        tp.not_elim(l, nz_step, hs)
                    };
                    tp.not_intro(l, eq_xy, fls)
                };
                let cf1 = cond_if_false(tp, l, htm, c1p, c1t, c1e, neq_step);
                let (c2f, c2e) = dest_app_res(tp, c1e, "ev bv c2e")?;
                let (c2f2, c2t) = dest_app_res(tp, c2f, "ev bv c2t")?;
                let (_, c2p) = dest_app_res(tp, c2f2, "ev bv c2p")?;
                if d_n < idx_val {
                    let mut lt_s = {
                        let rem = mk_nat_lit(tp.arena_mut(), idx_val - d_n - 1);
                        let zl = tp.inst_term(le_z, vec![(0, nat, rem)]);
                        let lsi_i = tp.inst_term(lsi, vec![(0, nat, nz), (1, nat, rem)]);
                        tp.eq_mp_rev(lsi_i, zl)
                    };
                    for k in 0..d_n {
                        let lx = mk_nat_lit(tp.arena_mut(), k);
                        let ly = mk_nat_lit(tp.arena_mut(), idx_val - d_n + k);
                        let u_lt = unfold_const_app_in_tp(core, tp, C_NAT_LT, &[], &[lx, ly])?;
                        let sl = tp.eq_mp(u_lt, lt_s);
                        let slx = mk_nat_suc(tp.arena_mut(), lx);
                        let lsi_i = tp.inst_term(lsi, vec![(0, nat, slx), (1, nat, ly)]);
                        lt_s = tp.eq_mp_rev(lsi_i, sl);
                    }
                    let ct2 = cond_if_true(tp, l, htm, c2p, c2t, c2e, lt_s);
                    let m = mk_nat_lit(tp.arena_mut(), idx_val - 1);
                    let pred_eq = nat_pred_suc_step(tp, nl, m);
                    let r_a2 = tp.refl(a2);
                    let bv_rw = tp.app2_eq(c_bvar, pred_eq, r_a2);
                    Ok(tp.trans_chain(&[s1, cf1, ct2, bv_rw]))
                } else {
                    let not_lt = if idx_val == 0 {
                        tp.inst_term(nlt_z, vec![(0, nat, d_tm)])
                    } else {
                        let hyp_lt = mk_nat_lt(tp.arena_mut(), d_tm, a1);
                        let a_h = tp.assume(hyp_lt);
                        let m_tm = mk_nat_lit(tp.arena_mut(), idx_val - 1);
                        let lsi_i = tp.inst_term(lsi, vec![(0, nat, d_tm), (1, nat, m_tm)]);
                        let le_m = tp.eq_mp(lsi_i, a_h);
                        let d_m1 = mk_nat_lit(tp.arena_mut(), d_n - 1);
                        let u_lt2 = unfold_const_app_in_tp(core, tp, C_NAT_LT, &[], &[d_m1, m_tm])?;
                        let dm1_lt_0 = tp.eq_mp_rev(u_lt2, le_m);
                        let nlt = tp.inst_term(nlt_z, vec![(0, nat, d_m1)]);
                        let fls = tp.not_elim(l, nlt, dm1_lt_0);
                        tp.not_intro(l, hyp_lt, fls)
                    };
                    let cf2 = cond_if_false(tp, l, htm, c2p, c2t, c2e, not_lt);
                    Ok(tp.trans_chain(&[s1, cf1, cf2]))
                }
            } else if hd == c_app {
                let r = tp.inst_term(
                    rec_app,
                    vec![
                        (0, fb_ty, fb), (1, ff_ty, ff), (2, fc_ty, fc), (3, fa_ty, fa), (4, fl_ty, fl),
                        (11, htm, a1), (12, htm, a2),
                    ],
                );
                let r_d = tp.refl(d_tm);
                let rc = tp.mk_comb(r, r_d);
                let rf_rec = mk_htm_rec(tp.arena_mut(), nh, fb, ff, fc, fa, fl, a1);
                let rx_rec = mk_htm_rec(tp.arena_mut(), nh, fb, ff, fc, fa, fl, a2);
                let bt = tp.beta_n(fa, &[a1, a2, rf_rec, rx_rec, d_tm]);
                let eq1 = go(core, tp, l, nl, d_n, arg, a1, closed_eqs, fb, ff, fc, fa, fl, fb_ty, ff_ty, fc_ty, fa_ty, fl_ty, rec_bvar, rec_app, rec_abs, c_bvar, c_app, c_abs, lsi, le_z, nlt_z)?;
                let eq2 = go(core, tp, l, nl, d_n, arg, a2, closed_eqs, fb, ff, fc, fa, fl, fb_ty, ff_ty, fc_ty, fa_ty, fl_ty, rec_bvar, rec_app, rec_abs, c_bvar, c_app, c_abs, lsi, le_z, nlt_z)?;
                let u1 = unfold_const_app_in_tp(core, tp, C_TM_INST_BVAR, &[], &[d_tm, arg, a1])?;
                let u2 = unfold_const_app_in_tp(core, tp, C_TM_INST_BVAR, &[], &[d_tm, arg, a2])?;
                let u1s = tp.sym(u1);
                let u2s = tp.sym(u2);
                let s1 = tp.trans(u1s, eq1);
                let s2 = tp.trans(u2s, eq2);
                let ap_rw = tp.app2_eq(c_app, s1, s2);
                Ok(tp.trans_chain(&[u_ib, rc, bt, ap_rw]))
            } else if hd == c_abs {
                let r = tp.inst_term(
                    rec_abs,
                    vec![
                        (0, fb_ty, fb), (1, ff_ty, ff), (2, fc_ty, fc), (3, fa_ty, fa), (4, fl_ty, fl),
                        (9, hty, a1), (11, htm, a2),
                    ],
                );
                let r_d = tp.refl(d_tm);
                let rc = tp.mk_comb(r, r_d);
                let rf_rec = mk_htm_rec(tp.arena_mut(), nh, fb, ff, fc, fa, fl, a2);
                let bt = tp.beta_n(fl, &[a1, a2, rf_rec, d_tm]);
                let sd_tm = mk_nat_lit(tp.arena_mut(), d_n + 1);
                let eq_b = go(core, tp, l, nl, d_n + 1, arg, a2, closed_eqs, fb, ff, fc, fa, fl, fb_ty, ff_ty, fc_ty, fa_ty, fl_ty, rec_bvar, rec_app, rec_abs, c_bvar, c_app, c_abs, lsi, le_z, nlt_z)?;
                let u_b = unfold_const_app_in_tp(core, tp, C_TM_INST_BVAR, &[], &[sd_tm, arg, a2])?;
                let ubs = tp.sym(u_b);
                let sb = tp.trans(ubs, eq_b);
                let r_a1 = tp.refl(a1);
                let abs_rw = tp.app2_eq(c_abs, r_a1, sb);
                Ok(tp.trans_chain(&[u_ib, rc, bt, abs_rw]))
            } else {
                Err("eval_inst_bvar: unexpected term shape".to_string())
            }
        }

        go(
            core, tp, l, nl, d_n, arg, tm, closed_eqs,
            fb, ff, fc, fa, fl, fb_ty, ff_ty, fc_ty, fa_ty, fl_ty,
            rec_bvar, rec_app, rec_abs, c_bvar, c_app, c_abs, lsi, le_z, nlt_z,
        )
    };

    // 29. `rh_and_intro`
    let rh_and_intro = {
        let mut a = TheoryArena::new();
        register_prov_holw_v2_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let hty = ty_hty(&mut a);
        let lhty = ty_list(&mut a, hty);
        let htm = ty_htm(&mut a);
        let lhtm = ty_list(&mut a, htm);
        let sig = ty_sig(&mut a);
        let vsig = a.mk_fvar(0, sig);
        let vctx = a.mk_fvar(1, lhtm);
        let vp = a.mk_fvar(2, htm);
        let vq = a.mk_fvar(3, htm);
        let nil_ty = mk_nil(&mut a, hty);
        let nil_tm = mk_nil(&mut a, htm);
        let hbool = mk_hty_bool(&mut a);
        let bb = mk_hty_fun(&mut a, hbool, hbool);
        let bbb = mk_hty_fun(&mut a, hbool, bb);
        let bbb_b = mk_hty_fun(&mut a, bbb, hbool);
        let htrue = mk_htm_true(&mut a);
        let h1 = mk_tm_has_ty(&mut a, vsig, nil_ty, vp, hbool);
        let h2 = mk_tm_has_ty(&mut a, vsig, nil_ty, vq, hbool);
        let h3 = mk_hol_derivable(&mut a, vsig, vctx, nil_tm, vp);
        let h4 = mk_hol_derivable(&mut a, vsig, vctx, nil_tm, vq);
        let mut tp = TheoryProof::new(&mut a);

        let nz = mk_nat_zero(tp.arena_mut());
        let n1 = mk_nat_lit(tp.arena_mut(), 1);
        let n2 = mk_nat_lit(tp.arena_mut(), 2);
        let wf_b = {
            let r = ref_core(core, &mut tp, ty_wf_bool)?;
            tp.inst_term(r, vec![(0, sig, vsig)])
        };
        let wff = ref_core(core, &mut tp, ty_wf_fun)?;
        let wf_bb = {
            let i = tp.inst_term(wff, vec![(0, sig, vsig), (1, hty, hbool), (2, hty, hbool)]);
            tp.mp_many(l, i, &[wf_b, wf_b])
        };
        let wf_bbb = {
            let i = tp.inst_term(wff, vec![(0, sig, vsig), (1, hty, hbool), (2, hty, bb)]);
            tp.mp_many(l, i, &[wf_b, wf_bb])
        };
        let wf_bbb_b = {
            let i = tp.inst_term(wff, vec![(0, sig, vsig), (1, hty, bbb), (2, hty, hbool)]);
            tp.mp_many(l, i, &[wf_bbb, wf_b])
        };
        let ty_b_bbb_b = mk_hty_fun(tp.arena_mut(), hbool, bbb_b);
        let ty_and_lam = mk_hty_fun(tp.arena_mut(), hbool, ty_b_bbb_b);

        let f_bv = mk_htm_bvar(tp.arena_mut(), nz, bbb);
        let y_bv = mk_htm_bvar(tp.arena_mut(), n1, hbool);
        let x_bv = mk_htm_bvar(tp.arena_mut(), n2, hbool);
        let fx_bv = mk_htm_app(tp.arena_mut(), f_bv, x_bv);
        let body_f = mk_htm_app(tp.arena_mut(), fx_bv, y_bv);
        let lam_f = mk_htm_abs(tp.arena_mut(), bbb, body_f);
        let lam_y = mk_htm_abs(tp.arena_mut(), hbool, lam_f);
        let and_lam = mk_htm_abs(tp.arena_mut(), hbool, lam_y);

        let hbvar = ref_core(core, &mut tp, tm_has_ty_bvar)?;
        let happ = ref_core(core, &mut tp, tm_has_ty_app)?;
        let habs = ref_core(core, &mut tp, tm_has_ty_abs)?;
        let n0 = {
            let r = ref_core(core, &mut tp, prov.list_nth_zero)?;
            tp.inst_type(r, vec![(0, hty)])
        };
        let ns = {
            let r = ref_core(core, &mut tp, prov.list_nth_suc)?;
            tp.inst_type(r, vec![(0, hty)])
        };

        let env1 = mk_cons(tp.arena_mut(), hty, hbool, nil_ty);
        let env2 = mk_cons(tp.arena_mut(), hty, hbool, env1);
        let env3 = mk_cons(tp.arena_mut(), hty, bbb, env2);
        let nth_f = tp.inst_term(n0, vec![(0, hty, bbb), (1, lhty, env2)]);
        let nth_y = {
            let s1 = tp.inst_term(ns, vec![(0, hty, bbb), (1, lhty, env2), (2, nat, nz)]);
            let s2 = tp.inst_term(n0, vec![(0, hty, hbool), (1, lhty, env1)]);
            tp.trans(s1, s2)
        };
        let nth_x = {
            let s1 = tp.inst_term(ns, vec![(0, hty, bbb), (1, lhty, env2), (2, nat, n1)]);
            let s2 = tp.inst_term(ns, vec![(0, hty, hbool), (1, lhty, env1), (2, nat, nz)]);
            let s3 = tp.inst_term(n0, vec![(0, hty, hbool), (1, lhty, nil_ty)]);
            tp.trans_chain(&[s1, s2, s3])
        };
        let p_f = {
            let i = tp.inst_term(hbvar, vec![(0, sig, vsig), (1, lhty, env3), (2, nat, nz), (3, hty, bbb)]);
            tp.mp_many(l, i, &[wf_bbb, nth_f])
        };
        let p_y = {
            let i = tp.inst_term(hbvar, vec![(0, sig, vsig), (1, lhty, env3), (2, nat, n1), (3, hty, hbool)]);
            tp.mp_many(l, i, &[wf_b, nth_y])
        };
        let p_x = {
            let i = tp.inst_term(hbvar, vec![(0, sig, vsig), (1, lhty, env3), (2, nat, n2), (3, hty, hbool)]);
            tp.mp_many(l, i, &[wf_b, nth_x])
        };
        let p_fx = {
            let i = tp.inst_term(happ, vec![(0, sig, vsig), (1, lhty, env3), (2, htm, f_bv), (3, htm, x_bv), (4, hty, hbool), (5, hty, bb)]);
            tp.mp_many(l, i, &[p_f, p_x])
        };
        let p_fxy = {
            let i = tp.inst_term(happ, vec![(0, sig, vsig), (1, lhty, env3), (2, htm, fx_bv), (3, htm, y_bv), (4, hty, hbool), (5, hty, hbool)]);
            tp.mp_many(l, i, &[p_fx, p_y])
        };
        let p_lam_f = {
            let i = tp.inst_term(habs, vec![(0, sig, vsig), (1, lhty, env2), (2, hty, bbb), (3, htm, body_f), (4, hty, hbool)]);
            tp.mp_many(l, i, &[wf_bbb, p_fxy])
        };
        let p_lam_y = {
            let i = tp.inst_term(habs, vec![(0, sig, vsig), (1, lhty, env1), (2, hty, hbool), (3, htm, lam_f), (4, hty, bbb_b)]);
            tp.mp_many(l, i, &[wf_b, p_lam_f])
        };
        let p_and_lam = {
            let i = tp.inst_term(habs, vec![(0, sig, vsig), (1, lhty, nil_ty), (2, hty, hbool), (3, htm, lam_y), (4, hty, ty_b_bbb_b)]);
            tp.mp_many(l, i, &[wf_b, p_lam_y])
        };

        let p_htrue = {
            let r = ref_core(core, &mut tp, tm_has_ty_true)?;
            tp.inst_term(r, vec![(0, sig, vsig), (1, lhty, nil_ty)])
        };
        let wk = ref_core(core, &mut tp, tm_has_ty_weaken_env)?;
        let ib_nil = ref_core(core, &mut tp, tm_inst_bvar_nil)?;
        let beta_r = ref_core(core, &mut tp, prov.hol_deriv_beta)?;
        let rf = ref_core(core, &mut tp, prov.hol_deriv_refl)?;
        let mc = ref_core(core, &mut tp, rh_mk_comb)?;
        let tr = ref_core(core, &mut tp, rh_trans)?;
        let sym_r = ref_core(core, &mut tp, rh_eq_sym)?;
        let app_nil_h = {
            let r = ref_core(core, &mut tp, nl.append_nil)?;
            tp.inst_type(r, vec![(0, hty)])
        };
        let ht_s = {
            let c = tp.arena_mut().mk_const0(C_TM_HAS_TY);
            tp.arena_mut().mk_app(c, vsig)
        };
        let c_hd = tp.arena_mut().mk_const0(C_HOL_DERIVABLE);
        let hd_fn = mk_app3(tp.arena_mut(), c_hd, vsig, vctx, nil_tm);
        let heq_c = tp.arena_mut().mk_const0(C_HTM_EQ);

        let prove_and_lam_beta = |tp: &mut TheoryProof<'_>,
                                  ta: TermId,
                                  tb: TermId,
                                  p_ta: Step,
                                  p_tb: Step|
         -> Result<Step, String> {
            let b1_i = tp.inst_term(
                beta_r,
                vec![(0, sig, vsig), (1, lhtm, vctx), (16, hty, hbool), (17, hty, ty_b_bbb_b), (12, htm, lam_y), (13, htm, ta)],
            );
            let b1_raw = tp.mp_many(l, b1_i, &[p_lam_y, p_ta]);
            let ib_ta_i = tp.inst_term(ib_nil, vec![(0, sig, vsig), (1, htm, ta), (2, hty, hbool)]);
            let ib_ta = tp.mp(l, ib_ta_i, p_ta);
            let ev1 = eval_inst_bvar_step(core, tp, 0, ta, lam_y, &[])?;
            let (_, _, ev1_rhs) = dest_eq_res(tp, ev1.concl, "and ev1")?;
            let al_ta = mk_htm_app(tp.arena_mut(), and_lam, ta);
            let heq_t1 = tp.arena_mut().mk_app(heq_c, ty_b_bbb_b);
            let r_alta = tp.refl(al_ta);
            let eq_rw1 = tp.app2_eq(heq_t1, r_alta, ev1);
            let hd_rw1 = tp.app_eq(hd_fn, eq_rw1);
            let b1 = tp.eq_mp(hd_rw1, b1_raw);

            let rf_tb = tp.inst_term(rf, vec![(0, sig, vsig), (1, lhtm, vctx), (12, htm, tb), (16, hty, hbool)]);
            let r_tb = tp.mp(l, rf_tb, p_tb);
            let mc_i = tp.inst_term(
                mc,
                vec![(0, sig, vsig), (1, lhtm, vctx), (2, hty, hbool), (3, hty, bbb_b), (4, htm, al_ta), (5, htm, ev1_rhs), (6, htm, tb), (7, htm, tb)],
            );
            let step12 = tp.mp_many(l, mc_i, &[b1, r_tb]);

            let (_, lam_f_a) = dest_app_res(tp, ev1_rhs, "and lam_f_a")?;
            let env_fa = mk_cons(tp.arena_mut(), hty, bbb, env1);
            let p_ta_e = {
                let wi = tp.inst_term(wk, vec![(0, sig, vsig), (1, lhty, nil_ty), (2, htm, ta), (3, hty, hbool)]);
                let w1 = tp.mp(l, wi, p_ta);
                let w = tp.forall_elim(l, w1, env_fa);
                let an = tp.inst_term(app_nil_h, vec![(0, lhty, env_fa)]);
                let rw1 = tp.app_eq(ht_s, an);
                let rta = tp.refl(ta);
                let rw2 = tp.mk_comb(rw1, rta);
                let rhb = tp.refl(hbool);
                let rw3 = tp.mk_comb(rw2, rhb);
                tp.eq_mp(rw3, w)
            };
            let nth_f2 = tp.inst_term(n0, vec![(0, hty, bbb), (1, lhty, env1)]);
            let p_f2 = {
                let i = tp.inst_term(hbvar, vec![(0, sig, vsig), (1, lhty, env_fa), (2, nat, nz), (3, hty, bbb)]);
                tp.mp_many(l, i, &[wf_bbb, nth_f2])
            };
            let nth_y2 = {
                let s1 = tp.inst_term(ns, vec![(0, hty, bbb), (1, lhty, env1), (2, nat, nz)]);
                let s2 = tp.inst_term(n0, vec![(0, hty, hbool), (1, lhty, nil_ty)]);
                tp.trans(s1, s2)
            };
            let p_y2 = {
                let i = tp.inst_term(hbvar, vec![(0, sig, vsig), (1, lhty, env_fa), (2, nat, n1), (3, hty, hbool)]);
                tp.mp_many(l, i, &[wf_b, nth_y2])
            };
            let p_fta = {
                let i = tp.inst_term(happ, vec![(0, sig, vsig), (1, lhty, env_fa), (2, htm, f_bv), (3, htm, ta), (4, hty, hbool), (5, hty, bb)]);
                tp.mp_many(l, i, &[p_f2, p_ta_e])
            };
            let f_ta = mk_htm_app(tp.arena_mut(), f_bv, ta);
            let f_ta_y = mk_htm_app(tp.arena_mut(), f_ta, y_bv);
            let p_ftay = {
                let i = tp.inst_term(happ, vec![(0, sig, vsig), (1, lhty, env_fa), (2, htm, f_ta), (3, htm, y_bv), (4, hty, hbool), (5, hty, hbool)]);
                tp.mp_many(l, i, &[p_fta, p_y2])
            };
            let p_lam_f_a = {
                let i = tp.inst_term(habs, vec![(0, sig, vsig), (1, lhty, env1), (2, hty, bbb), (3, htm, f_ta_y), (4, hty, hbool)]);
                tp.mp_many(l, i, &[wf_bbb, p_ftay])
            };

            let b2_i = tp.inst_term(
                beta_r,
                vec![(0, sig, vsig), (1, lhtm, vctx), (16, hty, hbool), (17, hty, bbb_b), (12, htm, lam_f_a), (13, htm, tb)],
            );
            let b2_raw = tp.mp_many(l, b2_i, &[p_lam_f_a, p_tb]);
            let ev2 = eval_inst_bvar_step(core, tp, 0, tb, lam_f_a, &[(ta, ib_ta)])?;
            let (_, _, ev2_rhs) = dest_eq_res(tp, ev2.concl, "and ev2")?;
            let ev1_tb = mk_htm_app(tp.arena_mut(), ev1_rhs, tb);
            let heq_t2 = tp.arena_mut().mk_app(heq_c, bbb_b);
            let r_ev1tb = tp.refl(ev1_tb);
            let eq_rw2 = tp.app2_eq(heq_t2, r_ev1tb, ev2);
            let hd_rw2 = tp.app_eq(hd_fn, eq_rw2);
            let b2 = tp.eq_mp(hd_rw2, b2_raw);

            let al_tatb = mk_htm_app(tp.arena_mut(), al_ta, tb);
            let tr_i = tp.inst_term(
                tr,
                vec![(0, sig, vsig), (1, lhtm, vctx), (2, hty, bbb_b), (3, htm, al_tatb), (4, htm, ev1_tb), (5, htm, ev2_rhs)],
            );
            Ok(tp.mp_many(l, tr_i, &[step12, b2]))
        };

        let a1 = tp.assume(h1);
        let a2 = tp.assume(h2);
        let a3 = tp.assume(h3);
        let a4 = tp.assume(h4);
        let eq_pq_beta = prove_and_lam_beta(&mut tp, vp, vq, a1, a2)?;
        let eq_tt_beta = prove_and_lam_beta(&mut tp, htrue, htrue, p_htrue, p_htrue)?;

        let eqt_i = ref_core(core, &mut tp, rh_eqt_intro)?;
        let p_eq_t = {
            let i = tp.inst_term(eqt_i, vec![(0, sig, vsig), (1, lhtm, vctx), (2, htm, vp)]);
            tp.mp(l, i, a3)
        };
        let q_eq_t = {
            let i = tp.inst_term(eqt_i, vec![(0, sig, vsig), (1, lhtm, vctx), (2, htm, vq)]);
            tp.mp(l, i, a4)
        };
        let r_al = {
            let i = tp.inst_term(rf, vec![(0, sig, vsig), (1, lhtm, vctx), (12, htm, and_lam), (16, hty, ty_and_lam)]);
            tp.mp(l, i, p_and_lam)
        };
        let al_p = mk_htm_app(tp.arena_mut(), and_lam, vp);
        let al_t = mk_htm_app(tp.arena_mut(), and_lam, htrue);
        let al_p_eq = {
            let i = tp.inst_term(mc, vec![(0, sig, vsig), (1, lhtm, vctx), (2, hty, hbool), (3, hty, ty_b_bbb_b), (4, htm, and_lam), (5, htm, and_lam), (6, htm, vp), (7, htm, htrue)]);
            tp.mp_many(l, i, &[r_al, p_eq_t])
        };
        let al_pq = mk_htm_app(tp.arena_mut(), al_p, vq);
        let al_tt = mk_htm_app(tp.arena_mut(), al_t, htrue);
        let al_pq_eq = {
            let i = tp.inst_term(mc, vec![(0, sig, vsig), (1, lhtm, vctx), (2, hty, hbool), (3, hty, bbb_b), (4, htm, al_p), (5, htm, al_t), (6, htm, vq), (7, htm, htrue)]);
            tp.mp_many(l, i, &[al_p_eq, q_eq_t])
        };

        let p_al_p = {
            let i = tp.inst_term(happ, vec![(0, sig, vsig), (1, lhty, nil_ty), (2, htm, and_lam), (3, htm, vp), (4, hty, hbool), (5, hty, ty_b_bbb_b)]);
            tp.mp_many(l, i, &[p_and_lam, a1])
        };
        let p_al_pq = {
            let i = tp.inst_term(happ, vec![(0, sig, vsig), (1, lhty, nil_ty), (2, htm, al_p), (3, htm, vq), (4, hty, hbool), (5, hty, bbb_b)]);
            tp.mp_many(l, i, &[p_al_p, a2])
        };

        let fp_bv = mk_htm_app(tp.arena_mut(), f_bv, vp);
        let fpq_bv = mk_htm_app(tp.arena_mut(), fp_bv, vq);
        let lhs_and = mk_htm_abs(tp.arena_mut(), bbb, fpq_bv);
        let ft_bv = mk_htm_app(tp.arena_mut(), f_bv, htrue);
        let ftt_bv = mk_htm_app(tp.arena_mut(), ft_bv, htrue);
        let rhs_and = mk_htm_abs(tp.arena_mut(), bbb, ftt_bv);

        let eq_pq_sym = {
            let i = tp.inst_term(sym_r, vec![(0, sig, vsig), (1, lhtm, vctx), (2, hty, bbb_b), (3, htm, al_pq), (4, htm, lhs_and)]);
            tp.mp_many(l, i, &[wf_bbb_b, p_al_pq, eq_pq_beta])
        };
        let s_mid = {
            let i = tp.inst_term(tr, vec![(0, sig, vsig), (1, lhtm, vctx), (2, hty, bbb_b), (3, htm, lhs_and), (4, htm, al_pq), (5, htm, al_tt)]);
            tp.mp_many(l, i, &[eq_pq_sym, al_pq_eq])
        };
        let s_fin = {
            let i = tp.inst_term(tr, vec![(0, sig, vsig), (1, lhtm, vctx), (2, hty, bbb_b), (3, htm, lhs_and), (4, htm, al_tt), (5, htm, rhs_and)]);
            tp.mp_many(l, i, &[s_mid, eq_tt_beta])
        };
        let u_and = unfold_const_app_in_tp(core, &mut tp, C_HTM_AND, &[], &[vp, vq])?;
        let rw = tp.app_eq(hd_fn, u_and);
        let res = tp.eq_mp_rev(rw, s_fin);
        let _ = tp.disch_many(l, &[h1, h2, h3, h4], res);
        admit_tp(core, &tp, "rh_and_intro")?
    };

    // 30 & 31. `rh_and_elim1` and `rh_and_elim2`
    let prove_and_elim = |core: &mut Core, pick_first: bool, label: &str| -> Result<Hash, String> {
        let mut a = TheoryArena::new();
        register_prov_holw_v2_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let hty = ty_hty(&mut a);
        let lhty = ty_list(&mut a, hty);
        let htm = ty_htm(&mut a);
        let lhtm = ty_list(&mut a, htm);
        let sig = ty_sig(&mut a);
        let vsig = a.mk_fvar(0, sig);
        let vctx = a.mk_fvar(1, lhtm);
        let vp = a.mk_fvar(2, htm);
        let vq = a.mk_fvar(3, htm);
        let nil_ty = mk_nil(&mut a, hty);
        let nil_tm = mk_nil(&mut a, htm);
        let hbool = mk_hty_bool(&mut a);
        let bb = mk_hty_fun(&mut a, hbool, hbool);
        let bbb = mk_hty_fun(&mut a, hbool, bb);
        let htrue = mk_htm_true(&mut a);
        let h1 = mk_tm_has_ty(&mut a, vsig, nil_ty, vp, hbool);
        let h2 = mk_tm_has_ty(&mut a, vsig, nil_ty, vq, hbool);
        let and_pq = mk_htm_and(&mut a, vp, vq);
        let h3 = mk_hol_derivable(&mut a, vsig, vctx, nil_tm, and_pq);
        let mut tp = TheoryProof::new(&mut a);

        let nz = mk_nat_zero(tp.arena_mut());
        let n1 = mk_nat_lit(tp.arena_mut(), 1);
        let wf_b = {
            let r = ref_core(core, &mut tp, ty_wf_bool)?;
            tp.inst_term(r, vec![(0, sig, vsig)])
        };
        let wff = ref_core(core, &mut tp, ty_wf_fun)?;
        let wf_bb = {
            let i = tp.inst_term(wff, vec![(0, sig, vsig), (1, hty, hbool), (2, hty, hbool)]);
            tp.mp_many(l, i, &[wf_b, wf_b])
        };
        let wf_bbb = {
            let i = tp.inst_term(wff, vec![(0, sig, vsig), (1, hty, hbool), (2, hty, bb)]);
            tp.mp_many(l, i, &[wf_b, wf_bb])
        };

        let k_body = mk_htm_bvar(tp.arena_mut(), if pick_first { n1 } else { nz }, hbool);
        let k_lam_y = mk_htm_abs(tp.arena_mut(), hbool, k_body);
        let k_tm = mk_htm_abs(tp.arena_mut(), hbool, k_lam_y);

        let hbvar = ref_core(core, &mut tp, tm_has_ty_bvar)?;
        let happ = ref_core(core, &mut tp, tm_has_ty_app)?;
        let habs = ref_core(core, &mut tp, tm_has_ty_abs)?;
        let n0 = {
            let r = ref_core(core, &mut tp, prov.list_nth_zero)?;
            tp.inst_type(r, vec![(0, hty)])
        };
        let ns = {
            let r = ref_core(core, &mut tp, prov.list_nth_suc)?;
            tp.inst_type(r, vec![(0, hty)])
        };
        let env1 = mk_cons(tp.arena_mut(), hty, hbool, nil_ty);
        let env2 = mk_cons(tp.arena_mut(), hty, hbool, env1);
        let p_k_body = if pick_first {
            let s1 = tp.inst_term(ns, vec![(0, hty, hbool), (1, lhty, env1), (2, nat, nz)]);
            let s2 = tp.inst_term(n0, vec![(0, hty, hbool), (1, lhty, nil_ty)]);
            let nth1 = tp.trans(s1, s2);
            let i = tp.inst_term(hbvar, vec![(0, sig, vsig), (1, lhty, env2), (2, nat, n1), (3, hty, hbool)]);
            tp.mp_many(l, i, &[wf_b, nth1])
        } else {
            let nth0 = tp.inst_term(n0, vec![(0, hty, hbool), (1, lhty, env1)]);
            let i = tp.inst_term(hbvar, vec![(0, sig, vsig), (1, lhty, env2), (2, nat, nz), (3, hty, hbool)]);
            tp.mp_many(l, i, &[wf_b, nth0])
        };
        let p_k_lam_y = {
            let i = tp.inst_term(habs, vec![(0, sig, vsig), (1, lhty, env1), (2, hty, hbool), (3, htm, k_body), (4, hty, hbool)]);
            tp.mp_many(l, i, &[wf_b, p_k_body])
        };
        let p_k = {
            let i = tp.inst_term(habs, vec![(0, sig, vsig), (1, lhty, nil_ty), (2, hty, hbool), (3, htm, k_lam_y), (4, hty, bb)]);
            tp.mp_many(l, i, &[wf_b, p_k_lam_y])
        };

        let c_hd = tp.arena_mut().mk_const0(C_HOL_DERIVABLE);
        let hd_fn = mk_app3(tp.arena_mut(), c_hd, vsig, vctx, nil_tm);
        let heq_c = tp.arena_mut().mk_const0(C_HTM_EQ);
        let rf = ref_core(core, &mut tp, prov.hol_deriv_refl)?;
        let mc = ref_core(core, &mut tp, rh_mk_comb)?;
        let tr = ref_core(core, &mut tp, rh_trans)?;
        let sym_r = ref_core(core, &mut tp, rh_eq_sym)?;
        let beta_r = ref_core(core, &mut tp, prov.hol_deriv_beta)?;
        let wk = ref_core(core, &mut tp, tm_has_ty_weaken_env)?;
        let ib_nil = ref_core(core, &mut tp, tm_inst_bvar_nil)?;
        let app_nil_h = {
            let r = ref_core(core, &mut tp, nl.append_nil)?;
            tp.inst_type(r, vec![(0, hty)])
        };
        let ht_s = {
            let c = tp.arena_mut().mk_const0(C_TM_HAS_TY);
            tp.arena_mut().mk_app(c, vsig)
        };

        let a1 = tp.assume(h1);
        let a2 = tp.assume(h2);
        let a3 = tp.assume(h3);
        let u_and = unfold_const_app_in_tp(core, &mut tp, C_HTM_AND, &[], &[vp, vq])?;
        let rw_and = tp.app_eq(hd_fn, u_and);
        let d_and_eq = tp.eq_mp(rw_and, a3);
        let f_bv = mk_htm_bvar(tp.arena_mut(), nz, bbb);
        let fp_bv = mk_htm_app(tp.arena_mut(), f_bv, vp);
        let fpq_bv = mk_htm_app(tp.arena_mut(), fp_bv, vq);
        let lhs_and = mk_htm_abs(tp.arena_mut(), bbb, fpq_bv);
        let ft_bv = mk_htm_app(tp.arena_mut(), f_bv, htrue);
        let ftt_bv = mk_htm_app(tp.arena_mut(), ft_bv, htrue);
        let rhs_and = mk_htm_abs(tp.arena_mut(), bbb, ftt_bv);

        let r_k = {
            let i = tp.inst_term(rf, vec![(0, sig, vsig), (1, lhtm, vctx), (12, htm, k_tm), (16, hty, bbb)]);
            tp.mp(l, i, p_k)
        };
        let eq_app_k = {
            let i = tp.inst_term(mc, vec![(0, sig, vsig), (1, lhtm, vctx), (2, hty, bbb), (3, hty, hbool), (4, htm, lhs_and), (5, htm, rhs_and), (6, htm, k_tm), (7, htm, k_tm)]);
            tp.mp_many(l, i, &[d_and_eq, r_k])
        };

        let prove_sel = |tp: &mut TheoryProof<'_>,
                         ta: TermId,
                         tb: TermId,
                         p_ta: Step,
                         p_tb: Step|
         -> Result<(Step, Step), String> {
            let env_f = mk_cons(tp.arena_mut(), hty, bbb, nil_ty);
            let an_f = tp.inst_term(app_nil_h, vec![(0, lhty, env_f)]);
            let weaken_to = |tp: &mut TheoryProof<'_>, env_dst: TermId, an_dst: Step, t: TermId, p_t: Step| -> Step {
                let wi = tp.inst_term(wk, vec![(0, sig, vsig), (1, lhty, nil_ty), (2, htm, t), (3, hty, hbool)]);
                let w1 = tp.mp(l, wi, p_t);
                let w2 = tp.forall_elim(l, w1, env_dst);
                let rw1 = tp.app_eq(ht_s, an_dst);
                let rt = tp.refl(t);
                let rw2 = tp.mk_comb(rw1, rt);
                let rh = tp.refl(hbool);
                let rw3 = tp.mk_comb(rw2, rh);
                tp.eq_mp(rw3, w2)
            };
            let p_ta_f = weaken_to(tp, env_f, an_f, ta, p_ta);
            let p_tb_f = weaken_to(tp, env_f, an_f, tb, p_tb);
            let nth_f = tp.inst_term(n0, vec![(0, hty, bbb), (1, lhty, nil_ty)]);
            let p_f = {
                let i = tp.inst_term(hbvar, vec![(0, sig, vsig), (1, lhty, env_f), (2, nat, nz), (3, hty, bbb)]);
                tp.mp_many(l, i, &[wf_bbb, nth_f])
            };
            let f_ta = mk_htm_app(tp.arena_mut(), f_bv, ta);
            let body_fab = mk_htm_app(tp.arena_mut(), f_ta, tb);
            let p_fa = {
                let i = tp.inst_term(happ, vec![(0, sig, vsig), (1, lhty, env_f), (2, htm, f_bv), (3, htm, ta), (4, hty, hbool), (5, hty, bb)]);
                tp.mp_many(l, i, &[p_f, p_ta_f])
            };
            let p_fab = {
                let i = tp.inst_term(happ, vec![(0, sig, vsig), (1, lhty, env_f), (2, htm, f_ta), (3, htm, tb), (4, hty, hbool), (5, hty, hbool)]);
                tp.mp_many(l, i, &[p_fa, p_tb_f])
            };
            let abs_fab = mk_htm_abs(tp.arena_mut(), bbb, body_fab);
            let p_abs_fab = {
                let i = tp.inst_term(habs, vec![(0, sig, vsig), (1, lhty, nil_ty), (2, hty, bbb), (3, htm, body_fab), (4, hty, hbool)]);
                tp.mp_many(l, i, &[wf_bbb, p_fab])
            };
            let p_app_k = {
                let i = tp.inst_term(happ, vec![(0, sig, vsig), (1, lhty, nil_ty), (2, htm, abs_fab), (3, htm, k_tm), (4, hty, bbb), (5, hty, hbool)]);
                tp.mp_many(l, i, &[p_abs_fab, p_k])
            };

            let ib_ta = {
                let i = tp.inst_term(ib_nil, vec![(0, sig, vsig), (1, htm, ta), (2, hty, hbool)]);
                tp.mp(l, i, p_ta)
            };
            let ib_tb = {
                let i = tp.inst_term(ib_nil, vec![(0, sig, vsig), (1, htm, tb), (2, hty, hbool)]);
                tp.mp(l, i, p_tb)
            };

            let b1_raw = {
                let i = tp.inst_term(beta_r, vec![(0, sig, vsig), (1, lhtm, vctx), (16, hty, bbb), (17, hty, hbool), (12, htm, body_fab), (13, htm, k_tm)]);
                tp.mp_many(l, i, &[p_fab, p_k])
            };
            let ev1 = eval_inst_bvar_step(core, tp, 0, k_tm, body_fab, &[(ta, ib_ta), (tb, ib_tb)])?;
            let k_ta = mk_htm_app(tp.arena_mut(), k_tm, ta);
            let k_ab = mk_htm_app(tp.arena_mut(), k_ta, tb);
            let abs_k = mk_htm_app(tp.arena_mut(), abs_fab, k_tm);
            let heq_b = tp.arena_mut().mk_app(heq_c, hbool);
            let r_absk = tp.refl(abs_k);
            let eq_rw1 = tp.app2_eq(heq_b, r_absk, ev1);
            let hd_rw1 = tp.app_eq(hd_fn, eq_rw1);
            let b1 = tp.eq_mp(hd_rw1, b1_raw);

            let b2_raw = {
                let i = tp.inst_term(beta_r, vec![(0, sig, vsig), (1, lhtm, vctx), (16, hty, hbool), (17, hty, bb), (12, htm, k_lam_y), (13, htm, ta)]);
                tp.mp_many(l, i, &[p_k_lam_y, p_ta])
            };
            let ev2 = eval_inst_bvar_step(core, tp, 0, ta, k_lam_y, &[])?;
            let (_, _, ev2_rhs) = dest_eq_res(tp, ev2.concl, "sel ev2")?;
            let heq_bb = tp.arena_mut().mk_app(heq_c, bb);
            let r_kta = tp.refl(k_ta);
            let eq_rw2 = tp.app2_eq(heq_bb, r_kta, ev2);
            let hd_rw2 = tp.app_eq(hd_fn, eq_rw2);
            let b2 = tp.eq_mp(hd_rw2, b2_raw);
            let r_tb = {
                let i = tp.inst_term(rf, vec![(0, sig, vsig), (1, lhtm, vctx), (12, htm, tb), (16, hty, hbool)]);
                tp.mp(l, i, p_tb)
            };
            let b2_app = {
                let i = tp.inst_term(mc, vec![(0, sig, vsig), (1, lhtm, vctx), (2, hty, hbool), (3, hty, hbool), (4, htm, k_ta), (5, htm, ev2_rhs), (6, htm, tb), (7, htm, tb)]);
                tp.mp_many(l, i, &[b2, r_tb])
            };

            let (_, inner_body) = dest_app_res(tp, ev2_rhs, "sel inner")?;
            let p_inner = if pick_first {
                let an1 = tp.inst_term(app_nil_h, vec![(0, lhty, env1)]);
                weaken_to(tp, env1, an1, ta, p_ta)
            } else {
                let nth0 = tp.inst_term(n0, vec![(0, hty, hbool), (1, lhty, nil_ty)]);
                let i = tp.inst_term(hbvar, vec![(0, sig, vsig), (1, lhty, env1), (2, nat, nz), (3, hty, hbool)]);
                tp.mp_many(l, i, &[wf_b, nth0])
            };
            let b3_raw = {
                let i = tp.inst_term(beta_r, vec![(0, sig, vsig), (1, lhtm, vctx), (16, hty, hbool), (17, hty, hbool), (12, htm, inner_body), (13, htm, tb)]);
                tp.mp_many(l, i, &[p_inner, p_tb])
            };
            let ev3 = eval_inst_bvar_step(core, tp, 0, tb, inner_body, &[(ta, ib_ta)])?;
            let (_, _, res_tm) = dest_eq_res(tp, ev3.concl, "sel ev3")?;
            let ev2_tb = mk_htm_app(tp.arena_mut(), ev2_rhs, tb);
            let r_ev2tb = tp.refl(ev2_tb);
            let eq_rw3 = tp.app2_eq(heq_b, r_ev2tb, ev3);
            let hd_rw3 = tp.app_eq(hd_fn, eq_rw3);
            let b3 = tp.eq_mp(hd_rw3, b3_raw);

            let s12 = {
                let i = tp.inst_term(tr, vec![(0, sig, vsig), (1, lhtm, vctx), (2, hty, hbool), (3, htm, abs_k), (4, htm, k_ab), (5, htm, ev2_tb)]);
                tp.mp_many(l, i, &[b1, b2_app])
            };
            let s123 = {
                let i = tp.inst_term(tr, vec![(0, sig, vsig), (1, lhtm, vctx), (2, hty, hbool), (3, htm, abs_k), (4, htm, ev2_tb), (5, htm, res_tm)]);
                tp.mp_many(l, i, &[s12, b3])
            };
            Ok((s123, p_app_k))
        };

        let p_htrue = {
            let r = ref_core(core, &mut tp, tm_has_ty_true)?;
            tp.inst_term(r, vec![(0, sig, vsig), (1, lhty, nil_ty)])
        };
        let (sel_pq, p_lhs_k) = prove_sel(&mut tp, vp, vq, a1, a2)?;
        let (sel_tt, _) = prove_sel(&mut tp, htrue, htrue, p_htrue, p_htrue)?;
        let target = if pick_first { vp } else { vq };
        let p_target = if pick_first { a1 } else { a2 };
        let lhs_k = mk_htm_app(tp.arena_mut(), lhs_and, k_tm);
        let rhs_k = mk_htm_app(tp.arena_mut(), rhs_and, k_tm);
        let sel_pq_sym = {
            let i = tp.inst_term(sym_r, vec![(0, sig, vsig), (1, lhtm, vctx), (2, hty, hbool), (3, htm, lhs_k), (4, htm, target)]);
            tp.mp_many(l, i, &[wf_b, p_lhs_k, sel_pq])
        };
        let mid = {
            let i = tp.inst_term(tr, vec![(0, sig, vsig), (1, lhtm, vctx), (2, hty, hbool), (3, htm, target), (4, htm, lhs_k), (5, htm, rhs_k)]);
            tp.mp_many(l, i, &[sel_pq_sym, eq_app_k])
        };
        let eq_t = {
            let i = tp.inst_term(tr, vec![(0, sig, vsig), (1, lhtm, vctx), (2, hty, hbool), (3, htm, target), (4, htm, rhs_k), (5, htm, htrue)]);
            tp.mp_many(l, i, &[mid, sel_tt])
        };
        let res = {
            let r = ref_core(core, &mut tp, rh_eqt_elim)?;
            let i = tp.inst_term(r, vec![(0, sig, vsig), (1, lhtm, vctx), (2, htm, target)]);
            tp.mp_many(l, i, &[p_target, eq_t])
        };
        let _ = tp.disch_many(l, &[h1, h2, h3], res);
        admit_tp(core, &tp, label)
    };

    let rh_and_elim1 = prove_and_elim(core, true, "rh_and_elim1")?;
    let rh_and_elim2 = prove_and_elim(core, false, "rh_and_elim2")?;

    // 32. `rh_mp`
    let rh_mp = {
        let mut a = TheoryArena::new();
        register_prov_holw_v2_sigs(&mut a);
        let hty = ty_hty(&mut a);
        let lhty = ty_list(&mut a, hty);
        let htm = ty_htm(&mut a);
        let lhtm = ty_list(&mut a, htm);
        let sig = ty_sig(&mut a);
        let vsig = a.mk_fvar(0, sig);
        let vctx = a.mk_fvar(1, lhtm);
        let vp = a.mk_fvar(2, htm);
        let vq = a.mk_fvar(3, htm);
        let nil_ty = mk_nil(&mut a, hty);
        let nil_tm = mk_nil(&mut a, htm);
        let hbool = mk_hty_bool(&mut a);
        let h1 = mk_tm_has_ty(&mut a, vsig, nil_ty, vp, hbool);
        let h2 = mk_tm_has_ty(&mut a, vsig, nil_ty, vq, hbool);
        let imp_pq = mk_htm_imp(&mut a, vp, vq);
        let h3 = mk_hol_derivable(&mut a, vsig, vctx, nil_tm, imp_pq);
        let h4 = mk_hol_derivable(&mut a, vsig, vctx, nil_tm, vp);
        let mut tp = TheoryProof::new(&mut a);

        let u_imp = unfold_const_app_in_tp(core, &mut tp, C_HTM_IMP, &[], &[vp, vq])?;
        let c_hd = tp.arena_mut().mk_const0(C_HOL_DERIVABLE);
        let hd_fn = mk_app3(tp.arena_mut(), c_hd, vsig, vctx, nil_tm);
        let a1 = tp.assume(h1);
        let a2 = tp.assume(h2);
        let a3 = tp.assume(h3);
        let a4 = tp.assume(h4);
        let rw_imp = tp.app_eq(hd_fn, u_imp);
        let d_eq = tp.eq_mp(rw_imp, a3);
        let wf_b = {
            let r = ref_core(core, &mut tp, ty_wf_bool)?;
            tp.inst_term(r, vec![(0, sig, vsig)])
        };
        let p_and = {
            let r = ref_core(core, &mut tp, tm_has_ty_and)?;
            let i = tp.inst_term(r, vec![(0, sig, vsig), (1, lhty, nil_ty), (2, htm, vp), (3, htm, vq)]);
            tp.mp_many(l, i, &[a1, a2])
        };
        let and_pq = mk_htm_and(tp.arena_mut(), vp, vq);
        let d_sym = {
            let r = ref_core(core, &mut tp, rh_eq_sym)?;
            let i = tp.inst_term(r, vec![(0, sig, vsig), (1, lhtm, vctx), (2, hty, hbool), (3, htm, and_pq), (4, htm, vp)]);
            tp.mp_many(l, i, &[wf_b, p_and, d_eq])
        };
        let d_and = {
            let r = ref_core(core, &mut tp, rh_eq_mp)?;
            let i = tp.inst_term(r, vec![(0, sig, vsig), (1, lhtm, vctx), (2, htm, vp), (3, htm, and_pq)]);
            tp.mp_many(l, i, &[d_sym, a4])
        };
        let res = {
            let r = ref_core(core, &mut tp, rh_and_elim2)?;
            let i = tp.inst_term(r, vec![(0, sig, vsig), (1, lhtm, vctx), (2, htm, vp), (3, htm, vq)]);
            tp.mp_many(l, i, &[a1, a2, d_and])
        };
        let _ = tp.disch_many(l, &[h1, h2, h3, h4], res);
        admit_tp(core, &tp, "rh_mp")?
    };

    // 33. `rh_forall_elim`
    let rh_forall_elim = {
        let mut a = TheoryArena::new();
        register_prov_holw_v2_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let hty = ty_hty(&mut a);
        let lhty = ty_list(&mut a, hty);
        let htm = ty_htm(&mut a);
        let lhtm = ty_list(&mut a, htm);
        let sig = ty_sig(&mut a);
        let vsig = a.mk_fvar(0, sig);
        let vctx = a.mk_fvar(1, lhtm);
        let vid = a.mk_fvar(2, nat);
        let vty = a.mk_fvar(3, hty);
        let vbody = a.mk_fvar(4, htm);
        let vt = a.mk_fvar(5, htm);
        let nz = mk_nat_zero(&mut a);
        let nil_ty = mk_nil(&mut a, hty);
        let nil_tm = mk_nil(&mut a, htm);
        let hbool = mk_hty_bool(&mut a);
        let htrue = mk_htm_true(&mut a);
        let env1 = mk_cons(&mut a, hty, vty, nil_ty);
        let c_abs = a.mk_const0(C_TM_ABSTRACT);
        let abs_b = mk_app_many(&mut a, c_abs, &[vid, vty, nz, vbody]);
        let c_ib = a.mk_const0(C_TM_INST_BVAR);
        let inst_b = mk_app3(&mut a, c_ib, nz, vt, abs_b);
        let h1 = mk_ty_wf(&mut a, vsig, vty);
        let h2 = mk_tm_has_ty(&mut a, vsig, env1, abs_b, hbool);
        let h3 = mk_tm_has_ty(&mut a, vsig, nil_ty, vt, vty);
        let fa_t = mk_htm_forall(&mut a, vid, vty, vbody);
        let h4 = mk_hol_derivable(&mut a, vsig, vctx, nil_tm, fa_t);
        let h5 = mk_tm_has_ty(&mut a, vsig, nil_ty, inst_b, hbool);
        let mut tp = TheoryProof::new(&mut a);

        let wf_b = {
            let r = ref_core(core, &mut tp, ty_wf_bool)?;
            tp.inst_term(r, vec![(0, sig, vsig)])
        };
        let a1 = tp.assume(h1);
        let a2 = tp.assume(h2);
        let a3 = tp.assume(h3);
        let a4 = tp.assume(h4);
        let a5 = tp.assume(h5);

        let c_hd = tp.arena_mut().mk_const0(C_HOL_DERIVABLE);
        let hd_fn = mk_app3(tp.arena_mut(), c_hd, vsig, vctx, nil_tm);
        let u_fa = unfold_const_app_in_tp(core, &mut tp, C_HTM_FORALL, &[], &[vid, vty, vbody])?;
        let rw_fa = tp.app_eq(hd_fn, u_fa);
        let d_fa_eq = tp.eq_mp(rw_fa, a4);
        let lhs_fa = mk_htm_abs(tp.arena_mut(), vty, abs_b);
        let rhs_fa = mk_htm_abs(tp.arena_mut(), vty, htrue);

        let rf = ref_core(core, &mut tp, prov.hol_deriv_refl)?;
        let mc = ref_core(core, &mut tp, rh_mk_comb)?;
        let tr = ref_core(core, &mut tp, rh_trans)?;
        let sym_r = ref_core(core, &mut tp, rh_eq_sym)?;
        let beta_r = ref_core(core, &mut tp, prov.hol_deriv_beta)?;
        let ib_nil = ref_core(core, &mut tp, tm_inst_bvar_nil)?;

        let r_t = {
            let i = tp.inst_term(rf, vec![(0, sig, vsig), (1, lhtm, vctx), (12, htm, vt), (16, hty, vty)]);
            tp.mp(l, i, a3)
        };
        let eq_app = {
            let i = tp.inst_term(mc, vec![(0, sig, vsig), (1, lhtm, vctx), (2, hty, vty), (3, hty, hbool), (4, htm, lhs_fa), (5, htm, rhs_fa), (6, htm, vt), (7, htm, vt)]);
            tp.mp_many(l, i, &[d_fa_eq, r_t])
        };
        let b_lhs = {
            let i = tp.inst_term(beta_r, vec![(0, sig, vsig), (1, lhtm, vctx), (16, hty, vty), (17, hty, hbool), (12, htm, abs_b), (13, htm, vt)]);
            tp.mp_many(l, i, &[a2, a3])
        };
        let p_tr_env1 = {
            let r = ref_core(core, &mut tp, tm_has_ty_true)?;
            tp.inst_term(r, vec![(0, sig, vsig), (1, lhty, env1)])
        };
        let b_rhs_raw = {
            let i = tp.inst_term(beta_r, vec![(0, sig, vsig), (1, lhtm, vctx), (16, hty, vty), (17, hty, hbool), (12, htm, htrue), (13, htm, vt)]);
            tp.mp_many(l, i, &[p_tr_env1, a3])
        };
        let p_tr_nil = {
            let r = ref_core(core, &mut tp, tm_has_ty_true)?;
            tp.inst_term(r, vec![(0, sig, vsig), (1, lhty, nil_ty)])
        };
        let ib_tr = {
            let i = tp.inst_term(ib_nil, vec![(0, sig, vsig), (1, htm, htrue), (2, hty, hbool), (3, nat, nz), (4, htm, vt)]);
            tp.mp(l, i, p_tr_nil)
        };
        let heq_b = {
            let c = tp.arena_mut().mk_const0(C_HTM_EQ);
            tp.arena_mut().mk_app(c, hbool)
        };
        let rhs_app = mk_htm_app(tp.arena_mut(), rhs_fa, vt);
        let r_rhsa = tp.refl(rhs_app);
        let eq_rw = tp.app2_eq(heq_b, r_rhsa, ib_tr);
        let hd_rw = tp.app_eq(hd_fn, eq_rw);
        let b_rhs = tp.eq_mp(hd_rw, b_rhs_raw);

        let p_lhs_fa = {
            let r = ref_core(core, &mut tp, tm_has_ty_abs)?;
            let i = tp.inst_term(r, vec![(0, sig, vsig), (1, lhty, nil_ty), (2, hty, vty), (3, htm, abs_b), (4, hty, hbool)]);
            tp.mp_many(l, i, &[a1, a2])
        };
        let p_lhs_app = {
            let r = ref_core(core, &mut tp, tm_has_ty_app)?;
            let i = tp.inst_term(r, vec![(0, sig, vsig), (1, lhty, nil_ty), (2, htm, lhs_fa), (3, htm, vt), (4, hty, vty), (5, hty, hbool)]);
            tp.mp_many(l, i, &[p_lhs_fa, a3])
        };
        let lhs_app = mk_htm_app(tp.arena_mut(), lhs_fa, vt);
        let b_lhs_sym = {
            let i = tp.inst_term(sym_r, vec![(0, sig, vsig), (1, lhtm, vctx), (2, hty, hbool), (3, htm, lhs_app), (4, htm, inst_b)]);
            tp.mp_many(l, i, &[wf_b, p_lhs_app, b_lhs])
        };
        let mid = {
            let i = tp.inst_term(tr, vec![(0, sig, vsig), (1, lhtm, vctx), (2, hty, hbool), (3, htm, inst_b), (4, htm, lhs_app), (5, htm, rhs_app)]);
            tp.mp_many(l, i, &[b_lhs_sym, eq_app])
        };
        let eq_t = {
            let i = tp.inst_term(tr, vec![(0, sig, vsig), (1, lhtm, vctx), (2, hty, hbool), (3, htm, inst_b), (4, htm, rhs_app), (5, htm, htrue)]);
            tp.mp_many(l, i, &[mid, b_rhs])
        };
        let res = {
            let r = ref_core(core, &mut tp, rh_eqt_elim)?;
            let i = tp.inst_term(r, vec![(0, sig, vsig), (1, lhtm, vctx), (2, htm, inst_b)]);
            tp.mp_many(l, i, &[a5, eq_t])
        };
        let _ = tp.disch_many(l, &[h1, h2, h3, h4, h5], res);
        admit_tp(core, &tp, "rh_forall_elim")?
    };

    // 34. `rh_cong_arg`
    let rh_cong_arg = {
        let mut a = TheoryArena::new();
        register_prov_holw_v2_sigs(&mut a);
        let hty = ty_hty(&mut a);
        let htm = ty_htm(&mut a);
        let lhtm = ty_list(&mut a, htm);
        let sig = ty_sig(&mut a);
        let vsig = a.mk_fvar(0, sig);
        let vctx = a.mk_fvar(1, lhtm);
        let vty1 = a.mk_fvar(2, hty);
        let vty2 = a.mk_fvar(3, hty);
        let vf = a.mk_fvar(4, htm);
        let va1 = a.mk_fvar(5, htm);
        let va2 = a.mk_fvar(6, htm);
        let nil_ty = mk_nil(&mut a, hty);
        let nil_tm = mk_nil(&mut a, htm);
        let fty = mk_hty_fun(&mut a, vty1, vty2);
        let h1 = mk_tm_has_ty(&mut a, vsig, nil_ty, vf, fty);
        let eq_a = mk_htm_eq(&mut a, vty1, va1, va2);
        let h2 = mk_hol_derivable(&mut a, vsig, vctx, nil_tm, eq_a);
        let mut tp = TheoryProof::new(&mut a);
        let a1 = tp.assume(h1);
        let a2 = tp.assume(h2);
        let rf = {
            let r = ref_core(core, &mut tp, prov.hol_deriv_refl)?;
            let i = tp.inst_term(r, vec![(0, sig, vsig), (1, lhtm, vctx), (12, htm, vf), (16, hty, fty)]);
            tp.mp(l, i, a1)
        };
        let mc = ref_core(core, &mut tp, rh_mk_comb)?;
        let mc_i = tp.inst_term(mc, vec![(0, sig, vsig), (1, lhtm, vctx), (2, hty, vty1), (3, hty, vty2), (4, htm, vf), (5, htm, vf), (6, htm, va1), (7, htm, va2)]);
        let res = tp.mp_many(l, mc_i, &[rf, a2]);
        let _ = tp.disch_many(l, &[h1, h2], res);
        admit_tp(core, &tp, "rh_cong_arg")?
    };

    // 35. `rh_cong_fun`
    let rh_cong_fun = {
        let mut a = TheoryArena::new();
        register_prov_holw_v2_sigs(&mut a);
        let hty = ty_hty(&mut a);
        let htm = ty_htm(&mut a);
        let lhtm = ty_list(&mut a, htm);
        let sig = ty_sig(&mut a);
        let vsig = a.mk_fvar(0, sig);
        let vctx = a.mk_fvar(1, lhtm);
        let vty1 = a.mk_fvar(2, hty);
        let vty2 = a.mk_fvar(3, hty);
        let vf1 = a.mk_fvar(4, htm);
        let vf2 = a.mk_fvar(5, htm);
        let va = a.mk_fvar(6, htm);
        let nil_ty = mk_nil(&mut a, hty);
        let nil_tm = mk_nil(&mut a, htm);
        let fty = mk_hty_fun(&mut a, vty1, vty2);
        let h1 = mk_tm_has_ty(&mut a, vsig, nil_ty, va, vty1);
        let eq_f = mk_htm_eq(&mut a, fty, vf1, vf2);
        let h2 = mk_hol_derivable(&mut a, vsig, vctx, nil_tm, eq_f);
        let mut tp = TheoryProof::new(&mut a);
        let a1 = tp.assume(h1);
        let a2 = tp.assume(h2);
        let ra = {
            let r = ref_core(core, &mut tp, prov.hol_deriv_refl)?;
            let i = tp.inst_term(r, vec![(0, sig, vsig), (1, lhtm, vctx), (12, htm, va), (16, hty, vty1)]);
            tp.mp(l, i, a1)
        };
        let mc = ref_core(core, &mut tp, rh_mk_comb)?;
        let mc_i = tp.inst_term(mc, vec![(0, sig, vsig), (1, lhtm, vctx), (2, hty, vty1), (3, hty, vty2), (4, htm, vf1), (5, htm, vf2), (6, htm, va), (7, htm, va)]);
        let res = tp.mp_many(l, mc_i, &[a2, ra]);
        let _ = tp.disch_many(l, &[h1, h2], res);
        admit_tp(core, &tp, "rh_cong_fun")?
    };

    // 36. `rh_rewrite_lhs`
    let rh_rewrite_lhs = {
        let mut a = TheoryArena::new();
        register_prov_holw_v2_sigs(&mut a);
        let hty = ty_hty(&mut a);
        let htm = ty_htm(&mut a);
        let lhtm = ty_list(&mut a, htm);
        let sig = ty_sig(&mut a);
        let vsig = a.mk_fvar(0, sig);
        let vctx = a.mk_fvar(1, lhtm);
        let vty = a.mk_fvar(2, hty);
        let vt1 = a.mk_fvar(3, htm);
        let vt2 = a.mk_fvar(4, htm);
        let vt3 = a.mk_fvar(5, htm);
        let nil_ty = mk_nil(&mut a, hty);
        let nil_tm = mk_nil(&mut a, htm);
        let h1 = mk_ty_wf(&mut a, vsig, vty);
        let h2 = mk_tm_has_ty(&mut a, vsig, nil_ty, vt1, vty);
        let eq12 = mk_htm_eq(&mut a, vty, vt1, vt2);
        let eq13 = mk_htm_eq(&mut a, vty, vt1, vt3);
        let h3 = mk_hol_derivable(&mut a, vsig, vctx, nil_tm, eq12);
        let h4 = mk_hol_derivable(&mut a, vsig, vctx, nil_tm, eq13);
        let mut tp = TheoryProof::new(&mut a);
        let a1 = tp.assume(h1);
        let a2 = tp.assume(h2);
        let a3 = tp.assume(h3);
        let a4 = tp.assume(h4);
        let s1 = {
            let r = ref_core(core, &mut tp, rh_eq_sym)?;
            let i = tp.inst_term(r, vec![(0, sig, vsig), (1, lhtm, vctx), (2, hty, vty), (3, htm, vt1), (4, htm, vt2)]);
            tp.mp_many(l, i, &[a1, a2, a3])
        };
        let tr = ref_core(core, &mut tp, rh_trans)?;
        let tr_i = tp.inst_term(tr, vec![(0, sig, vsig), (1, lhtm, vctx), (2, hty, vty), (3, htm, vt2), (4, htm, vt1), (5, htm, vt3)]);
        let res = tp.mp_many(l, tr_i, &[s1, a4]);
        let _ = tp.disch_many(l, &[h1, h2, h3, h4], res);
        admit_tp(core, &tp, "rh_rewrite_lhs")?
    };

    // 37. `rh_rewrite_rhs`
    let rh_rewrite_rhs = {
        let mut a = TheoryArena::new();
        register_prov_holw_v2_sigs(&mut a);
        let hty = ty_hty(&mut a);
        let htm = ty_htm(&mut a);
        let lhtm = ty_list(&mut a, htm);
        let sig = ty_sig(&mut a);
        let vsig = a.mk_fvar(0, sig);
        let vctx = a.mk_fvar(1, lhtm);
        let vty = a.mk_fvar(2, hty);
        let vt1 = a.mk_fvar(3, htm);
        let vt2 = a.mk_fvar(4, htm);
        let vt3 = a.mk_fvar(5, htm);
        let nil_ty = mk_nil(&mut a, hty);
        let nil_tm = mk_nil(&mut a, htm);
        let h1 = mk_ty_wf(&mut a, vsig, vty);
        let h2 = mk_tm_has_ty(&mut a, vsig, nil_ty, vt3, vty);
        let eq12 = mk_htm_eq(&mut a, vty, vt1, vt2);
        let eq32 = mk_htm_eq(&mut a, vty, vt3, vt2);
        let h3 = mk_hol_derivable(&mut a, vsig, vctx, nil_tm, eq12);
        let h4 = mk_hol_derivable(&mut a, vsig, vctx, nil_tm, eq32);
        let mut tp = TheoryProof::new(&mut a);
        let a1 = tp.assume(h1);
        let a2 = tp.assume(h2);
        let a3 = tp.assume(h3);
        let a4 = tp.assume(h4);
        let s2 = {
            let r = ref_core(core, &mut tp, rh_eq_sym)?;
            let i = tp.inst_term(r, vec![(0, sig, vsig), (1, lhtm, vctx), (2, hty, vty), (3, htm, vt3), (4, htm, vt2)]);
            tp.mp_many(l, i, &[a1, a2, a4])
        };
        let tr = ref_core(core, &mut tp, rh_trans)?;
        let tr_i = tp.inst_term(tr, vec![(0, sig, vsig), (1, lhtm, vctx), (2, hty, vty), (3, htm, vt1), (4, htm, vt2), (5, htm, vt3)]);
        let res = tp.mp_many(l, tr_i, &[a3, s2]);
        let _ = tp.disch_many(l, &[h1, h2, h3, h4], res);
        admit_tp(core, &tp, "rh_rewrite_rhs")?
    };

    // 38. `rh_close_prov_holw`
    let rh_close_prov_holw = {
        let mut a = TheoryArena::new();
        register_prov_holw_v2_sigs(&mut a);
        let hty = ty_hty(&mut a);
        let htm = ty_htm(&mut a);
        let lhtm = ty_list(&mut a, htm);
        let sig = ty_sig(&mut a);
        let vsig = a.mk_fvar(0, sig);
        let vctx = a.mk_fvar(1, lhtm);
        let vcl = a.mk_fvar(2, htm);
        let va = a.mk_fvar(5, htm);
        let nil_ty = mk_nil(&mut a, hty);
        let nil_tm = mk_nil(&mut a, htm);
        let hbool = mk_hty_bool(&mut a);
        let h1 = mk_pkg_wf(&mut a, vsig, vctx, vcl);
        let h2 = {
            let ht = mk_tm_has_ty(&mut a, vsig, nil_ty, va, hbool);
            let pred = mk_lam(&mut a, 5, htm, ht);
            mk_list_all(&mut a, htm, pred, vctx)
        };
        let h3 = mk_tm_has_ty(&mut a, vsig, nil_ty, vcl, hbool);
        let h4 = mk_hol_derivable(&mut a, vsig, vctx, nil_tm, vcl);
        let mut tp = TheoryProof::new(&mut a);
        let a1 = tp.assume(h1);
        let a2 = tp.assume(h2);
        let a3 = tp.assume(h3);
        let a4 = tp.assume(h4);
        let u_pwf = unfold_const_app_in_tp(core, &mut tp, C_PKG_WF, &[], &[vsig, vctx, vcl])?;
        let pwf_b = tp.eq_mp(u_pwf, a1);
        let p_swf = tp.conj_l(l, pwf_b);
        let p_ext = {
            let r = ref_core(core, &mut tp, sig_extends_refl)?;
            let i = tp.inst_term(r, vec![(0, sig, vsig)]);
            tp.mp(l, i, p_swf)
        };
        let intro = ref_core(core, &mut tp, prov.prov_holw_intro)?;
        let intro_i = tp.inst_term(intro, vec![(1, sig, vsig), (2, lhtm, vctx), (3, htm, vcl), (4, sig, vsig)]);
        let res = tp.mp_many(l, intro_i, &[a1, p_ext, a2, a3, a4]);
        let _ = tp.disch_many(l, &[h1, h2, h3, h4], res);
        admit_tp(core, &tp, "rh_close_prov_holw")?
    };

    Ok(ReflectedHolTheorems {
        list_mem_head,
        list_mem_tail,
        list_filter_neq_nil,
        list_subset_refl,
        sig_extends_refl,
        sig0_wf,
        ty_wf_bool,
        ty_wf_fun,
        tm_has_ty_bvar,
        tm_has_ty_fvar,
        tm_has_ty_eq_const,
        tm_has_ty_app,
        tm_has_ty_abs,
        tm_has_ty_eq,
        tm_has_ty_true,
        tm_has_ty_and,
        tm_has_ty_imp,
        tm_has_ty_forall,
        tm_has_ty_weaken_env,
        tm_inst_bvar_closed,
        tm_inst_bvar_nil,
        rh_refl: prov.hol_deriv_refl,
        rh_ref_ctx: prov.hol_deriv_ref_ctx,
        rh_trans,
        rh_mk_comb,
        rh_abs: prov.hol_deriv_abs,
        rh_beta: prov.hol_deriv_beta,
        rh_assume: prov.hol_deriv_assume,
        rh_eq_mp,
        rh_deduct_antisym: prov.hol_deriv_deduct_antisym,
        rh_inst_type: prov.hol_deriv_inst_type,
        rh_inst_term: prov.hol_deriv_inst_term,
        rh_truth,
        rh_eq_sym,
        rh_eqt_intro,
        rh_eqt_elim,
        rh_and_intro,
        rh_and_elim1,
        rh_and_elim2,
        rh_mp,
        rh_forall_elim,
        rh_cong_arg,
        rh_cong_fun,
        rh_rewrite_lhs,
        rh_rewrite_rhs,
        rh_close_prov_holw,
    })
}

// ============================================================================
// Ergonomic Proof-Step Combinators inside `TheoryProof`
// ============================================================================

/// Proves `⊢ LIST_MEM elems[idx] (mk_htm_list elems)` for any `idx < elems.len()`.
pub fn prove_list_mem_nth(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    prov: &ProvHolwV2Theorems,
    rhol: &ReflectedHolTheorems,
    elem_ty: TypeId,
    elems: &[TermId],
    idx: usize,
) -> Result<Step, String> {
    if idx >= elems.len() {
        return Err(format!("prove_list_mem_nth: idx {idx} >= len {}", elems.len()));
    }
    let l = &prov.nat_list.logic;
    let l_ty = ty_list(tp.arena_mut(), elem_ty);
    let mh_r = ref_core(core, tp, rhol.list_mem_head)?;
    let mh = tp.inst_type(mh_r, vec![(0, elem_ty)]);
    let mt_r = ref_core(core, tp, rhol.list_mem_tail)?;
    let mt = tp.inst_type(mt_r, vec![(0, elem_ty)]);

    let mut tails = Vec::with_capacity(elems.len() + 1);
    let mut acc = mk_nil(tp.arena_mut(), elem_ty);
    tails.push(acc);
    for &e in elems.iter().rev() {
        acc = mk_cons(tp.arena_mut(), elem_ty, e, acc);
        tails.push(acc);
    }
    tails.reverse();

    let x = elems[idx];
    let mut cur = tp.inst_term(mh, vec![(0, elem_ty, x), (1, l_ty, tails[idx + 1])]);
    for i in (0..idx).rev() {
        let imp = tp.inst_term(mt, vec![(0, elem_ty, x), (1, elem_ty, elems[i]), (2, l_ty, tails[i + 1])]);
        cur = tp.mp(l, imp, cur);
    }
    Ok(cur)
}

/// Applies `rh_ref_ctx`: from `h_mem: ⊢ LIST_MEM thm ctx` and `h_ty: ⊢ TM_HAS_TY sig NIL thm HTY_BOOL`,
/// derives `⊢ HOL_DERIVABLE sig ctx NIL thm`.
#[allow(clippy::too_many_arguments)]
pub fn rh_ref_ctx(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    prov: &ProvHolwV2Theorems,
    rhol: &ReflectedHolTheorems,
    sig: TermId,
    ctx: TermId,
    thm: TermId,
    h_mem: Step,
    h_ty: Step,
) -> Result<Step, String> {
    let l = &prov.nat_list.logic;
    let htm = ty_htm(tp.arena_mut());
    let lhtm = ty_list(tp.arena_mut(), htm);
    let sig_ty = ty_sig(tp.arena_mut());
    let r = ref_core(core, tp, rhol.rh_ref_ctx)?;
    let inst = tp.inst_term(r, vec![(0, sig_ty, sig), (1, lhtm, ctx), (12, htm, thm)]);
    Ok(tp.mp_many(l, inst, &[h_mem, h_ty]))
}

/// Proves `⊢ HOL_DERIVABLE sig (mk_htm_list ctx_elems) NIL ctx_elems[idx]` in one call!
#[allow(clippy::too_many_arguments)]
pub fn rh_ctx_nth(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    prov: &ProvHolwV2Theorems,
    rhol: &ReflectedHolTheorems,
    sig: TermId,
    ctx_elems: &[TermId],
    idx: usize,
    h_ty: Step,
) -> Result<Step, String> {
    if idx >= ctx_elems.len() {
        return Err(format!("rh_ctx_nth: idx {idx} >= len {}", ctx_elems.len()));
    }
    let htm = ty_htm(tp.arena_mut());
    let ctx = mk_htm_list(tp.arena_mut(), ctx_elems);
    let h_mem = prove_list_mem_nth(core, tp, prov, rhol, htm, ctx_elems, idx)?;
    rh_ref_ctx(core, tp, prov, rhol, sig, ctx, ctx_elems[idx], h_mem, h_ty)
}

/// Applies `rh_refl`: `⊢ HOL_DERIVABLE sig ctx NIL (HTM_EQ ty tm tm)`.
#[allow(clippy::too_many_arguments)]
pub fn rh_refl(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    prov: &ProvHolwV2Theorems,
    rhol: &ReflectedHolTheorems,
    sig: TermId,
    ctx: TermId,
    ty: TermId,
    tm: TermId,
    h_ty: Step,
) -> Result<Step, String> {
    let l = &prov.nat_list.logic;
    let hty = ty_hty(tp.arena_mut());
    let htm = ty_htm(tp.arena_mut());
    let lhtm = ty_list(tp.arena_mut(), htm);
    let sig_ty = ty_sig(tp.arena_mut());
    let r = ref_core(core, tp, rhol.rh_refl)?;
    let inst = tp.inst_term(r, vec![(0, sig_ty, sig), (1, lhtm, ctx), (12, htm, tm), (16, hty, ty)]);
    Ok(tp.mp(l, inst, h_ty))
}

/// Applies `rh_trans` (NIL hyps).
#[allow(clippy::too_many_arguments)]
pub fn rh_trans(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    prov: &ProvHolwV2Theorems,
    rhol: &ReflectedHolTheorems,
    sig: TermId,
    ctx: TermId,
    ty: TermId,
    t1: TermId,
    t2: TermId,
    t3: TermId,
    h1: Step,
    h2: Step,
) -> Result<Step, String> {
    let l = &prov.nat_list.logic;
    let hty = ty_hty(tp.arena_mut());
    let htm = ty_htm(tp.arena_mut());
    let lhtm = ty_list(tp.arena_mut(), htm);
    let sig_ty = ty_sig(tp.arena_mut());
    let r = ref_core(core, tp, rhol.rh_trans)?;
    let inst = tp.inst_term(r, vec![(0, sig_ty, sig), (1, lhtm, ctx), (2, hty, ty), (3, htm, t1), (4, htm, t2), (5, htm, t3)]);
    Ok(tp.mp_many(l, inst, &[h1, h2]))
}

/// Applies `rh_eq_sym` (`rh_sym`).
#[allow(clippy::too_many_arguments)]
pub fn rh_sym(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    prov: &ProvHolwV2Theorems,
    rhol: &ReflectedHolTheorems,
    sig: TermId,
    ctx: TermId,
    ty: TermId,
    t1: TermId,
    t2: TermId,
    h_ty_wf: Step,
    h_t1_ty: Step,
    h_eq: Step,
) -> Result<Step, String> {
    let l = &prov.nat_list.logic;
    let hty = ty_hty(tp.arena_mut());
    let htm = ty_htm(tp.arena_mut());
    let lhtm = ty_list(tp.arena_mut(), htm);
    let sig_ty = ty_sig(tp.arena_mut());
    let r = ref_core(core, tp, rhol.rh_eq_sym)?;
    let inst = tp.inst_term(r, vec![(0, sig_ty, sig), (1, lhtm, ctx), (2, hty, ty), (3, htm, t1), (4, htm, t2)]);
    Ok(tp.mp_many(l, inst, &[h_ty_wf, h_t1_ty, h_eq]))
}

/// Alias for [`rh_sym`].
#[allow(clippy::too_many_arguments)]
pub fn rh_eq_sym(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    prov: &ProvHolwV2Theorems,
    rhol: &ReflectedHolTheorems,
    sig: TermId,
    ctx: TermId,
    ty: TermId,
    t1: TermId,
    t2: TermId,
    h_ty_wf: Step,
    h_t1_ty: Step,
    h_eq: Step,
) -> Result<Step, String> {
    rh_sym(core, tp, prov, rhol, sig, ctx, ty, t1, t2, h_ty_wf, h_t1_ty, h_eq)
}

/// Applies `rh_mk_comb` (NIL hyps).
#[allow(clippy::too_many_arguments)]
pub fn rh_mk_comb(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    prov: &ProvHolwV2Theorems,
    rhol: &ReflectedHolTheorems,
    sig: TermId,
    ctx: TermId,
    ty1: TermId,
    ty2: TermId,
    f1: TermId,
    f2: TermId,
    a1: TermId,
    a2: TermId,
    hf: Step,
    ha: Step,
) -> Result<Step, String> {
    let l = &prov.nat_list.logic;
    let hty = ty_hty(tp.arena_mut());
    let htm = ty_htm(tp.arena_mut());
    let lhtm = ty_list(tp.arena_mut(), htm);
    let sig_ty = ty_sig(tp.arena_mut());
    let r = ref_core(core, tp, rhol.rh_mk_comb)?;
    let inst = tp.inst_term(r, vec![
        (0, sig_ty, sig), (1, lhtm, ctx), (2, hty, ty1), (3, hty, ty2),
        (4, htm, f1), (5, htm, f2), (6, htm, a1), (7, htm, a2),
    ]);
    Ok(tp.mp_many(l, inst, &[hf, ha]))
}

/// Applies `rh_eq_mp` (NIL hyps).
#[allow(clippy::too_many_arguments)]
pub fn rh_eq_mp(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    prov: &ProvHolwV2Theorems,
    rhol: &ReflectedHolTheorems,
    sig: TermId,
    ctx: TermId,
    p: TermId,
    q: TermId,
    h_eq: Step,
    h_p: Step,
) -> Result<Step, String> {
    let l = &prov.nat_list.logic;
    let htm = ty_htm(tp.arena_mut());
    let lhtm = ty_list(tp.arena_mut(), htm);
    let sig_ty = ty_sig(tp.arena_mut());
    let r = ref_core(core, tp, rhol.rh_eq_mp)?;
    let inst = tp.inst_term(r, vec![(0, sig_ty, sig), (1, lhtm, ctx), (2, htm, p), (3, htm, q)]);
    Ok(tp.mp_many(l, inst, &[h_eq, h_p]))
}

/// Applies `rh_eqt_intro`: `p ==> (p = T)`.
#[allow(clippy::too_many_arguments)]
pub fn rh_eqt_intro(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    prov: &ProvHolwV2Theorems,
    rhol: &ReflectedHolTheorems,
    sig: TermId,
    ctx: TermId,
    p: TermId,
    h_p: Step,
) -> Result<Step, String> {
    let l = &prov.nat_list.logic;
    let htm = ty_htm(tp.arena_mut());
    let lhtm = ty_list(tp.arena_mut(), htm);
    let sig_ty = ty_sig(tp.arena_mut());
    let r = ref_core(core, tp, rhol.rh_eqt_intro)?;
    let inst = tp.inst_term(r, vec![(0, sig_ty, sig), (1, lhtm, ctx), (2, htm, p)]);
    Ok(tp.mp(l, inst, h_p))
}

/// Applies `rh_eqt_elim`: `(p = T) ==> p`.
#[allow(clippy::too_many_arguments)]
pub fn rh_eqt_elim(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    prov: &ProvHolwV2Theorems,
    rhol: &ReflectedHolTheorems,
    sig: TermId,
    ctx: TermId,
    p: TermId,
    h_p_ty: Step,
    h_eq: Step,
) -> Result<Step, String> {
    let l = &prov.nat_list.logic;
    let htm = ty_htm(tp.arena_mut());
    let lhtm = ty_list(tp.arena_mut(), htm);
    let sig_ty = ty_sig(tp.arena_mut());
    let r = ref_core(core, tp, rhol.rh_eqt_elim)?;
    let inst = tp.inst_term(r, vec![(0, sig_ty, sig), (1, lhtm, ctx), (2, htm, p)]);
    Ok(tp.mp_many(l, inst, &[h_p_ty, h_eq]))
}

/// Applies `rh_and_intro`.
#[allow(clippy::too_many_arguments)]
pub fn rh_and_intro(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    prov: &ProvHolwV2Theorems,
    rhol: &ReflectedHolTheorems,
    sig: TermId,
    ctx: TermId,
    p: TermId,
    q: TermId,
    hp_ty: Step,
    hq_ty: Step,
    hp: Step,
    hq: Step,
) -> Result<Step, String> {
    let l = &prov.nat_list.logic;
    let htm = ty_htm(tp.arena_mut());
    let lhtm = ty_list(tp.arena_mut(), htm);
    let sig_ty = ty_sig(tp.arena_mut());
    let r = ref_core(core, tp, rhol.rh_and_intro)?;
    let inst = tp.inst_term(r, vec![(0, sig_ty, sig), (1, lhtm, ctx), (2, htm, p), (3, htm, q)]);
    Ok(tp.mp_many(l, inst, &[hp_ty, hq_ty, hp, hq]))
}

/// Applies `rh_and_elim1`.
#[allow(clippy::too_many_arguments)]
pub fn rh_and_elim1(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    prov: &ProvHolwV2Theorems,
    rhol: &ReflectedHolTheorems,
    sig: TermId,
    ctx: TermId,
    p: TermId,
    q: TermId,
    hp_ty: Step,
    hq_ty: Step,
    h_and: Step,
) -> Result<Step, String> {
    let l = &prov.nat_list.logic;
    let htm = ty_htm(tp.arena_mut());
    let lhtm = ty_list(tp.arena_mut(), htm);
    let sig_ty = ty_sig(tp.arena_mut());
    let r = ref_core(core, tp, rhol.rh_and_elim1)?;
    let inst = tp.inst_term(r, vec![(0, sig_ty, sig), (1, lhtm, ctx), (2, htm, p), (3, htm, q)]);
    Ok(tp.mp_many(l, inst, &[hp_ty, hq_ty, h_and]))
}

/// Applies `rh_and_elim2`.
#[allow(clippy::too_many_arguments)]
pub fn rh_and_elim2(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    prov: &ProvHolwV2Theorems,
    rhol: &ReflectedHolTheorems,
    sig: TermId,
    ctx: TermId,
    p: TermId,
    q: TermId,
    hp_ty: Step,
    hq_ty: Step,
    h_and: Step,
) -> Result<Step, String> {
    let l = &prov.nat_list.logic;
    let htm = ty_htm(tp.arena_mut());
    let lhtm = ty_list(tp.arena_mut(), htm);
    let sig_ty = ty_sig(tp.arena_mut());
    let r = ref_core(core, tp, rhol.rh_and_elim2)?;
    let inst = tp.inst_term(r, vec![(0, sig_ty, sig), (1, lhtm, ctx), (2, htm, p), (3, htm, q)]);
    Ok(tp.mp_many(l, inst, &[hp_ty, hq_ty, h_and]))
}

/// Applies `rh_mp`.
#[allow(clippy::too_many_arguments)]
pub fn rh_mp(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    prov: &ProvHolwV2Theorems,
    rhol: &ReflectedHolTheorems,
    sig: TermId,
    ctx: TermId,
    p: TermId,
    q: TermId,
    hp_ty: Step,
    hq_ty: Step,
    h_imp: Step,
    h_p: Step,
) -> Result<Step, String> {
    let l = &prov.nat_list.logic;
    let htm = ty_htm(tp.arena_mut());
    let lhtm = ty_list(tp.arena_mut(), htm);
    let sig_ty = ty_sig(tp.arena_mut());
    let r = ref_core(core, tp, rhol.rh_mp)?;
    let inst = tp.inst_term(r, vec![(0, sig_ty, sig), (1, lhtm, ctx), (2, htm, p), (3, htm, q)]);
    Ok(tp.mp_many(l, inst, &[hp_ty, hq_ty, h_imp, h_p]))
}

/// Applies `rh_forall_elim`.
#[allow(clippy::too_many_arguments)]
pub fn rh_forall_elim(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    prov: &ProvHolwV2Theorems,
    rhol: &ReflectedHolTheorems,
    sig: TermId,
    ctx: TermId,
    id: TermId,
    ty: TermId,
    body: TermId,
    t: TermId,
    h_ty_wf: Step,
    h_abs_ty: Step,
    h_t_ty: Step,
    h_forall: Step,
    h_inst_ty: Step,
) -> Result<Step, String> {
    let l = &prov.nat_list.logic;
    let nat = ty_nat(tp.arena_mut());
    let hty = ty_hty(tp.arena_mut());
    let htm = ty_htm(tp.arena_mut());
    let lhtm = ty_list(tp.arena_mut(), htm);
    let sig_ty = ty_sig(tp.arena_mut());
    let r = ref_core(core, tp, rhol.rh_forall_elim)?;
    let inst = tp.inst_term(r, vec![
        (0, sig_ty, sig), (1, lhtm, ctx), (2, nat, id), (3, hty, ty), (4, htm, body), (5, htm, t),
    ]);
    Ok(tp.mp_many(l, inst, &[h_ty_wf, h_abs_ty, h_t_ty, h_forall, h_inst_ty]))
}

/// Applies `rh_cong_arg`.
#[allow(clippy::too_many_arguments)]
pub fn rh_cong_arg(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    prov: &ProvHolwV2Theorems,
    rhol: &ReflectedHolTheorems,
    sig: TermId,
    ctx: TermId,
    ty1: TermId,
    ty2: TermId,
    f: TermId,
    a1: TermId,
    a2: TermId,
    hf_ty: Step,
    h_eq: Step,
) -> Result<Step, String> {
    let l = &prov.nat_list.logic;
    let hty = ty_hty(tp.arena_mut());
    let htm = ty_htm(tp.arena_mut());
    let lhtm = ty_list(tp.arena_mut(), htm);
    let sig_ty = ty_sig(tp.arena_mut());
    let r = ref_core(core, tp, rhol.rh_cong_arg)?;
    let inst = tp.inst_term(r, vec![
        (0, sig_ty, sig), (1, lhtm, ctx), (2, hty, ty1), (3, hty, ty2),
        (4, htm, f), (5, htm, a1), (6, htm, a2),
    ]);
    Ok(tp.mp_many(l, inst, &[hf_ty, h_eq]))
}

/// Applies `rh_cong_fun`.
#[allow(clippy::too_many_arguments)]
pub fn rh_cong_fun(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    prov: &ProvHolwV2Theorems,
    rhol: &ReflectedHolTheorems,
    sig: TermId,
    ctx: TermId,
    ty1: TermId,
    ty2: TermId,
    f1: TermId,
    f2: TermId,
    a: TermId,
    ha_ty: Step,
    h_eq: Step,
) -> Result<Step, String> {
    let l = &prov.nat_list.logic;
    let hty = ty_hty(tp.arena_mut());
    let htm = ty_htm(tp.arena_mut());
    let lhtm = ty_list(tp.arena_mut(), htm);
    let sig_ty = ty_sig(tp.arena_mut());
    let r = ref_core(core, tp, rhol.rh_cong_fun)?;
    let inst = tp.inst_term(r, vec![
        (0, sig_ty, sig), (1, lhtm, ctx), (2, hty, ty1), (3, hty, ty2),
        (4, htm, f1), (5, htm, f2), (6, htm, a),
    ]);
    Ok(tp.mp_many(l, inst, &[ha_ty, h_eq]))
}

/// Applies `rh_rewrite_lhs`.
#[allow(clippy::too_many_arguments)]
pub fn rh_rewrite_lhs(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    prov: &ProvHolwV2Theorems,
    rhol: &ReflectedHolTheorems,
    sig: TermId,
    ctx: TermId,
    ty: TermId,
    t1: TermId,
    t2: TermId,
    t3: TermId,
    h_ty_wf: Step,
    h_t1_ty: Step,
    h_12: Step,
    h_13: Step,
) -> Result<Step, String> {
    let l = &prov.nat_list.logic;
    let hty = ty_hty(tp.arena_mut());
    let htm = ty_htm(tp.arena_mut());
    let lhtm = ty_list(tp.arena_mut(), htm);
    let sig_ty = ty_sig(tp.arena_mut());
    let r = ref_core(core, tp, rhol.rh_rewrite_lhs)?;
    let inst = tp.inst_term(r, vec![
        (0, sig_ty, sig), (1, lhtm, ctx), (2, hty, ty), (3, htm, t1), (4, htm, t2), (5, htm, t3),
    ]);
    Ok(tp.mp_many(l, inst, &[h_ty_wf, h_t1_ty, h_12, h_13]))
}

/// Applies `rh_rewrite_rhs`.
#[allow(clippy::too_many_arguments)]
pub fn rh_rewrite_rhs(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    prov: &ProvHolwV2Theorems,
    rhol: &ReflectedHolTheorems,
    sig: TermId,
    ctx: TermId,
    ty: TermId,
    t1: TermId,
    t2: TermId,
    t3: TermId,
    h_ty_wf: Step,
    h_t3_ty: Step,
    h_12: Step,
    h_32: Step,
) -> Result<Step, String> {
    let l = &prov.nat_list.logic;
    let hty = ty_hty(tp.arena_mut());
    let htm = ty_htm(tp.arena_mut());
    let lhtm = ty_list(tp.arena_mut(), htm);
    let sig_ty = ty_sig(tp.arena_mut());
    let r = ref_core(core, tp, rhol.rh_rewrite_rhs)?;
    let inst = tp.inst_term(r, vec![
        (0, sig_ty, sig), (1, lhtm, ctx), (2, hty, ty), (3, htm, t1), (4, htm, t2), (5, htm, t3),
    ]);
    Ok(tp.mp_many(l, inst, &[h_ty_wf, h_t3_ty, h_12, h_32]))
}

/// Applies `rh_abs` (primitive HOL-W `Abs` rule inside `HOL_DERIVABLE`).
#[allow(clippy::too_many_arguments)]
pub fn rh_abs(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    prov: &ProvHolwV2Theorems,
    rhol: &ReflectedHolTheorems,
    sig: TermId,
    ctx: TermId,
    hyps: TermId,
    id: TermId,
    ty1: TermId,
    ty2: TermId,
    t1: TermId,
    t2: TermId,
    h_ty_wf: Step,
    h_eq: Step,
    h_not_free: Step,
) -> Result<Step, String> {
    let l = &prov.nat_list.logic;
    let nat = ty_nat(tp.arena_mut());
    let hty = ty_hty(tp.arena_mut());
    let htm = ty_htm(tp.arena_mut());
    let lhtm = ty_list(tp.arena_mut(), htm);
    let sig_ty = ty_sig(tp.arena_mut());
    let r = ref_core(core, tp, rhol.rh_abs)?;
    let inst = tp.inst_term(r, vec![
        (0, sig_ty, sig), (1, lhtm, ctx), (10, lhtm, hyps), (18, nat, id),
        (16, hty, ty1), (17, hty, ty2), (12, htm, t1), (13, htm, t2),
    ]);
    Ok(tp.mp_many(l, inst, &[h_ty_wf, h_eq, h_not_free]))
}

/// Applies `rh_beta` (primitive HOL-W `Beta` rule inside `HOL_DERIVABLE`).
#[allow(clippy::too_many_arguments)]
pub fn rh_beta(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    prov: &ProvHolwV2Theorems,
    rhol: &ReflectedHolTheorems,
    sig: TermId,
    ctx: TermId,
    ty1: TermId,
    ty2: TermId,
    body: TermId,
    arg: TermId,
    h_body_ty: Step,
    h_arg_ty: Step,
) -> Result<Step, String> {
    let l = &prov.nat_list.logic;
    let hty = ty_hty(tp.arena_mut());
    let htm = ty_htm(tp.arena_mut());
    let lhtm = ty_list(tp.arena_mut(), htm);
    let sig_ty = ty_sig(tp.arena_mut());
    let r = ref_core(core, tp, rhol.rh_beta)?;
    let inst = tp.inst_term(r, vec![
        (0, sig_ty, sig), (1, lhtm, ctx), (16, hty, ty1), (17, hty, ty2), (12, htm, body), (13, htm, arg),
    ]);
    Ok(tp.mp_many(l, inst, &[h_body_ty, h_arg_ty]))
}

/// Applies `rh_assume` (primitive HOL-W `Assume` rule inside `HOL_DERIVABLE`).
#[allow(clippy::too_many_arguments)]
pub fn rh_assume(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    prov: &ProvHolwV2Theorems,
    rhol: &ReflectedHolTheorems,
    sig: TermId,
    ctx: TermId,
    p: TermId,
    h_ty: Step,
) -> Result<Step, String> {
    let l = &prov.nat_list.logic;
    let htm = ty_htm(tp.arena_mut());
    let lhtm = ty_list(tp.arena_mut(), htm);
    let sig_ty = ty_sig(tp.arena_mut());
    let r = ref_core(core, tp, rhol.rh_assume)?;
    let inst = tp.inst_term(r, vec![(0, sig_ty, sig), (1, lhtm, ctx), (12, htm, p)]);
    Ok(tp.mp(l, inst, h_ty))
}

/// Applies `rh_deduct_antisym` (primitive HOL-W `DeductAntisym` rule inside `HOL_DERIVABLE`).
#[allow(clippy::too_many_arguments)]
pub fn rh_deduct_antisym(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    prov: &ProvHolwV2Theorems,
    rhol: &ReflectedHolTheorems,
    sig: TermId,
    ctx: TermId,
    g1: TermId,
    g2: TermId,
    t1: TermId,
    t2: TermId,
    h1: Step,
    h2: Step,
) -> Result<Step, String> {
    let l = &prov.nat_list.logic;
    let htm = ty_htm(tp.arena_mut());
    let lhtm = ty_list(tp.arena_mut(), htm);
    let sig_ty = ty_sig(tp.arena_mut());
    let r = ref_core(core, tp, rhol.rh_deduct_antisym)?;
    let inst = tp.inst_term(r, vec![
        (0, sig_ty, sig), (1, lhtm, ctx), (10, lhtm, g1), (11, lhtm, g2), (12, htm, t1), (13, htm, t2),
    ]);
    Ok(tp.mp_many(l, inst, &[h1, h2]))
}

/// Applies `rh_inst_type` (primitive HOL-W `InstType` rule inside `HOL_DERIVABLE`).
#[allow(clippy::too_many_arguments)]
pub fn rh_inst_type(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    prov: &ProvHolwV2Theorems,
    rhol: &ReflectedHolTheorems,
    sig: TermId,
    ctx: TermId,
    g1: TermId,
    t1: TermId,
    tsub: TermId,
    h_nodup: Step,
    h_wf: Step,
    h_deriv: Step,
) -> Result<Step, String> {
    let l = &prov.nat_list.logic;
    let nat = ty_nat(tp.arena_mut());
    let hty = ty_hty(tp.arena_mut());
    let htm = ty_htm(tp.arena_mut());
    let lhtm = ty_list(tp.arena_mut(), htm);
    let sig_ty = ty_sig(tp.arena_mut());
    let ty_sub_e = ty_pair(tp.arena_mut(), nat, hty);
    let ty_sub_l = ty_list(tp.arena_mut(), ty_sub_e);
    let r = ref_core(core, tp, rhol.rh_inst_type)?;
    let inst = tp.inst_term(r, vec![
        (0, sig_ty, sig), (1, lhtm, ctx), (10, lhtm, g1), (12, htm, t1), (19, ty_sub_l, tsub),
    ]);
    Ok(tp.mp_many(l, inst, &[h_nodup, h_wf, h_deriv]))
}

/// Applies `rh_inst_term` (primitive HOL-W `InstTerm` rule inside `HOL_DERIVABLE`).
#[allow(clippy::too_many_arguments)]
pub fn rh_inst_term(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    prov: &ProvHolwV2Theorems,
    rhol: &ReflectedHolTheorems,
    sig: TermId,
    ctx: TermId,
    g1: TermId,
    t1: TermId,
    fsub: TermId,
    h_nodup: Step,
    h_wf: Step,
    h_deriv: Step,
) -> Result<Step, String> {
    let l = &prov.nat_list.logic;
    let nat = ty_nat(tp.arena_mut());
    let hty = ty_hty(tp.arena_mut());
    let htm = ty_htm(tp.arena_mut());
    let lhtm = ty_list(tp.arena_mut(), htm);
    let sig_ty = ty_sig(tp.arena_mut());
    let fv_key = ty_pair(tp.arena_mut(), nat, hty);
    let fv_sub_e = ty_pair(tp.arena_mut(), fv_key, htm);
    let fv_sub_l = ty_list(tp.arena_mut(), fv_sub_e);
    let r = ref_core(core, tp, rhol.rh_inst_term)?;
    let inst = tp.inst_term(r, vec![
        (0, sig_ty, sig), (1, lhtm, ctx), (10, lhtm, g1), (12, htm, t1), (20, fv_sub_l, fsub),
    ]);
    Ok(tp.mp_many(l, inst, &[h_nodup, h_wf, h_deriv]))
}

/// Applies `rh_close_prov_holw` to derive `⊢ C_PROV_HOLW_V2 (ENCODE_PKG sig ctx claim)`.
#[allow(clippy::too_many_arguments)]
pub fn rh_close_prov_holw(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    prov: &ProvHolwV2Theorems,
    rhol: &ReflectedHolTheorems,
    sig: TermId,
    ctx: TermId,
    claim: TermId,
    h_pkg_wf: Step,
    h_ctx_ty: Step,
    h_claim_ty: Step,
    h_deriv: Step,
) -> Result<Step, String> {
    let l = &prov.nat_list.logic;
    let htm = ty_htm(tp.arena_mut());
    let lhtm = ty_list(tp.arena_mut(), htm);
    let sig_ty = ty_sig(tp.arena_mut());
    let r = ref_core(core, tp, rhol.rh_close_prov_holw)?;
    let inst = tp.inst_term(r, vec![(0, sig_ty, sig), (1, lhtm, ctx), (2, htm, claim)]);
    Ok(tp.mp_many(l, inst, &[h_pkg_wf, h_ctx_ty, h_claim_ty, h_deriv]))
}

#[cfg(test)]
mod tests {
    use super::*;
    use archive_theories::prov_holw_v2::admit_prov_holw_v2;
    use holw_sdk::v2::ALLOWED_AXIOMS_V2;

    #[test]
    fn admit_reflected_hol_bundle_0x07() -> Result<(), String> {
        let mut core = Core::in_memory();
        let prov = admit_prov_holw_v2(&mut core).map_err(|e| format!("admit_prov_holw_v2: {e}"))?;
        let rhol = admit_reflected_hol_theorems(&mut core, &prov)?;
        for h in [
            rhol.list_mem_head,
            rhol.list_mem_tail,
            rhol.list_filter_neq_nil,
            rhol.list_subset_refl,
            rhol.sig_extends_refl,
            rhol.sig0_wf,
            rhol.ty_wf_bool,
            rhol.ty_wf_fun,
            rhol.tm_has_ty_bvar,
            rhol.tm_has_ty_fvar,
            rhol.tm_has_ty_eq_const,
            rhol.tm_has_ty_app,
            rhol.tm_has_ty_abs,
            rhol.tm_has_ty_eq,
            rhol.tm_has_ty_true,
            rhol.tm_has_ty_and,
            rhol.tm_has_ty_imp,
            rhol.tm_has_ty_forall,
            rhol.tm_has_ty_weaken_env,
            rhol.tm_inst_bvar_closed,
            rhol.tm_inst_bvar_nil,
            rhol.rh_trans,
            rhol.rh_mk_comb,
            rhol.rh_eq_mp,
            rhol.rh_truth,
            rhol.rh_eq_sym,
            rhol.rh_eqt_intro,
            rhol.rh_eqt_elim,
            rhol.rh_and_intro,
            rhol.rh_and_elim1,
            rhol.rh_and_elim2,
            rhol.rh_mp,
            rhol.rh_forall_elim,
            rhol.rh_cong_arg,
            rhol.rh_cong_fun,
            rhol.rh_rewrite_lhs,
            rhol.rh_rewrite_rhs,
            rhol.rh_close_prov_holw,
        ] {
            let thm = core
                .kernel()
                .get_thm(&h)
                .ok_or_else(|| "missing reflected_hol theorem".to_string())?;
            if !thm.hyps.is_empty() {
                return Err("non-empty hyps in reflected_hol theorem".to_string());
            }
            if thm.used_axioms.0 & !ALLOWED_AXIOMS_V2 != 0 {
                return Err(format!("disallowed axioms 0x{:02x}", thm.used_axioms.0));
            }
        }
        Ok(())
    }
}
