//! Reusable zero-panic `0x07` proof helpers for `checker-forge` and downstream
//! proved checkers (`K_1`, `K_2`, `K_wasm_eval`, `K_policy`).

use archive_theories::logic::{
    admit_or_reuse_def_const, admit_unfold_eq, dest_app, mk_c_forall, mk_c_forall_pred, mk_c_not,
    mk_c_or, LogicHashes, Step, TheoryArena, TheoryProof, C_COND,
};
use archive_theories::nat_list::{
    mk_nat_pred, mk_nat_suc, mk_nat_zero, not_to_eq_false as nl_not_to_eq_false, ty_nat,
    NatListHashes,
};
use holw_core::core::{Core, CoreError};
use holw_core::hol::{HolArena, TermId, TypeId};
use holw_core::relation::Relationship;
use holw_core::sha256::Hash;
use holw_sdk::{mk_c_and, mk_c_imp, mk_c_true};

/// Admits (or reuses an identical already-admitted) `DefConst` in `core`.
pub fn admit_def(
    core: &mut Core,
    const_id: u32,
    ty_arity: u16,
    setup_sigs: impl Fn(&mut TheoryArena),
    build_rhs: impl Fn(&mut HolArena) -> TermId,
) -> Result<Hash, String> {
    admit_or_reuse_def_const(core, const_id, ty_arity, setup_sigs, build_rhs)
        .map_err(|e| format!("admit_def(0x{const_id:08x}): {e}"))
}

/// Admits the beta-unfolded equation `⊢ C v0 ... v_{k-1} = body` for a `DefConst`.
pub fn admit_unfold(
    core: &mut Core,
    const_id: u32,
    ty_arity: u16,
    def_hash: Hash,
    arg_tys_fn: impl Fn(&mut HolArena) -> Vec<TypeId>,
    setup_sigs: impl Fn(&mut TheoryArena),
    build_rhs: impl Fn(&mut HolArena) -> TermId,
) -> Result<Hash, String> {
    admit_unfold_eq(
        core,
        const_id,
        ty_arity,
        def_hash,
        arg_tys_fn,
        setup_sigs,
        build_rhs,
    )
    .map_err(|e| format!("admit_unfold(0x{const_id:08x}): {e}"))
}

/// Encodes and admits a `TheoryProof` as a `Theorem` in `core`, returning its theorem hash.
/// If an identical theorem conclusion is already admitted in `core`, reuses its hash cleanly.
pub fn admit_tp(core: &mut Core, tp: &TheoryProof<'_>, label: &str) -> Result<Hash, String> {
    let holb = tp
        .encode_holb()
        .map_err(|e| format!("{label}: encode_holb: {e:?}"))?;
    match core.admit(&holb, Relationship::Theorem) {
        Ok(e) => Ok(e.thm_hash),
        Err(CoreError::DuplicateEntry(h)) if core.kernel().get_thm(&h).is_some() => Ok(h),
        Err(e) => Err(format!("{label}: admit: {e}")),
    }
}

pub fn dest_eq_res(
    tp: &TheoryProof<'_>,
    t: TermId,
    ctx: &str,
) -> Result<(TypeId, TermId, TermId), String> {
    tp.arena()
        .dest_eq(t)
        .map_err(|e| format!("{ctx}: dest_eq: {e:?}"))
}

pub fn dest_app_res(
    tp: &TheoryProof<'_>,
    t: TermId,
    ctx: &str,
) -> Result<(TermId, TermId), String> {
    dest_app(tp.arena(), t).map_err(|e| format!("{ctx}: dest_app: {e:?}"))
}

/// Applies `nat_induction` to prove `⊢ ∀n:Nat. pred n` from `th_zero` and `th_step`.
pub fn nat_induction_step(
    tp: &mut TheoryProof<'_>,
    nl: &NatListHashes,
    pred: TermId,
    th_zero: Step,
    th_step: Step,
) -> Step {
    let l = &nl.logic;
    let nat = ty_nat(tp.arena_mut());
    let b = tp.arena().ty_bool();
    let pty = tp.arena_mut().ty_fun(nat, b);
    let vp = tp.arena_mut().mk_fvar(0, pty);
    let vn = tp.arena_mut().mk_fvar(1, nat);
    let nz = mk_nat_zero(tp.arena_mut());
    let sn = mk_nat_suc(tp.arena_mut(), vn);
    let pz = tp.arena_mut().mk_app(vp, nz);
    let pn = tp.arena_mut().mk_app(vp, vn);
    let psn = tp.arena_mut().mk_app(vp, sn);
    let imp = mk_c_imp(tp.arena_mut(), pn, psn);
    let all_step = mk_c_forall(tp.arena_mut(), 1, nat, imp);
    let hyp = mk_c_and(tp.arena_mut(), pz, all_step);
    let all_p = mk_c_forall_pred(tp.arena_mut(), nat, vp);
    let schema = mk_c_imp(tp.arena_mut(), hyp, all_p);

    let r = tp.ref_thm_concl(nl.nat_induction, schema);
    let inst = tp.inst_term(r, vec![(0, pty, pred)]);
    let both = tp.conj(l, th_zero, th_step);
    tp.mp(l, inst, both)
}

pub fn nat_suc_neq_zero_step(tp: &mut TheoryProof<'_>, nl: &NatListHashes, n: TermId) -> Step {
    let nat = ty_nat(tp.arena_mut());
    let vn = tp.arena_mut().mk_fvar(0, nat);
    let sn = mk_nat_suc(tp.arena_mut(), vn);
    let nz = mk_nat_zero(tp.arena_mut());
    let eq = tp.arena_mut().mk_eq_typed(nat, sn, nz);
    let schema = mk_c_not(tp.arena_mut(), eq);
    let r = tp.ref_thm_concl(nl.nat_suc_neq_zero, schema);
    tp.inst_term(r, vec![(0, nat, n)])
}

pub fn nat_suc_inj_step(
    tp: &mut TheoryProof<'_>,
    nl: &NatListHashes,
    eq_step: Step,
) -> Result<Step, String> {
    let l = &nl.logic;
    let (_, lhs, rhs) = dest_eq_res(tp, eq_step.concl, "nat_suc_inj")?;
    let (_, m) = dest_app_res(tp, lhs, "nat_suc_inj lhs")?;
    let (_, n) = dest_app_res(tp, rhs, "nat_suc_inj rhs")?;
    let nat = ty_nat(tp.arena_mut());
    let vm = tp.arena_mut().mk_fvar(0, nat);
    let vn = tp.arena_mut().mk_fvar(1, nat);
    let sm = mk_nat_suc(tp.arena_mut(), vm);
    let sn = mk_nat_suc(tp.arena_mut(), vn);
    let hyp = tp.arena_mut().mk_eq_typed(nat, sm, sn);
    let res = tp.arena_mut().mk_eq_typed(nat, vm, vn);
    let schema = mk_c_imp(tp.arena_mut(), hyp, res);
    let r = tp.ref_thm_concl(nl.nat_suc_inj, schema);
    let inst = tp.inst_term(r, vec![(0, nat, m), (1, nat, n)]);
    Ok(tp.mp(l, inst, eq_step))
}

pub fn nat_pred_suc_step(tp: &mut TheoryProof<'_>, nl: &NatListHashes, n: TermId) -> Step {
    let nat = ty_nat(tp.arena_mut());
    let vn = tp.arena_mut().mk_fvar(0, nat);
    let sn = mk_nat_suc(tp.arena_mut(), vn);
    let psn = mk_nat_pred(tp.arena_mut(), sn);
    let schema = tp.arena_mut().mk_eq_typed(nat, psn, vn);
    let r = tp.ref_thm_concl(nl.nat_pred_suc, schema);
    tp.inst_term(r, vec![(0, nat, n)])
}

pub fn excluded_middle_step(tp: &mut TheoryProof<'_>, l: &LogicHashes, p: TermId) -> Step {
    let b = tp.arena().ty_bool();
    let vp = tp.arena_mut().mk_fvar(0, b);
    let np = mk_c_not(tp.arena_mut(), vp);
    let schema = mk_c_or(tp.arena_mut(), vp, np);
    let r = tp.ref_thm_concl(l.excluded_middle, schema);
    tp.inst_term(r, vec![(0, b, p)])
}

pub fn fun_ext_step(
    tp: &mut TheoryProof<'_>,
    l: &LogicHashes,
    ty_a: TypeId,
    ty_b: TypeId,
    f: TermId,
    g: TermId,
    th_all: Step,
) -> Step {
    let ta = tp.arena_mut().ty_var(0);
    let tb = tp.arena_mut().ty_var(1);
    let ab = tp.arena_mut().ty_fun(ta, tb);
    let vf = tp.arena_mut().mk_fvar(0, ab);
    let vg = tp.arena_mut().mk_fvar(1, ab);
    let vx = tp.arena_mut().mk_fvar(2, ta);
    let fx = tp.arena_mut().mk_app(vf, vx);
    let gx = tp.arena_mut().mk_app(vg, vx);
    let eq_x = tp.arena_mut().mk_eq_typed(tb, fx, gx);
    let hyp = mk_c_forall(tp.arena_mut(), 2, ta, eq_x);
    let eq_fg = tp.arena_mut().mk_eq_typed(ab, vf, vg);
    let schema = mk_c_imp(tp.arena_mut(), hyp, eq_fg);
    let r = tp.ref_thm_concl(l.fun_ext, schema);
    let it = tp.inst_type(r, vec![(0, ty_a), (1, ty_b)]);
    let ab_c = tp.arena_mut().ty_fun(ty_a, ty_b);
    let inst = tp.inst_term(it, vec![(0, ab_c, f), (1, ab_c, g)]);
    tp.mp(l, inst, th_all)
}

/// From `⊢ P`, derives `⊢ P = TRUE`.
pub fn thm_to_eq_true(tp: &mut TheoryProof<'_>, l: &LogicHashes, th_p: Step) -> Step {
    let tr = tp.truth(l);
    tp.deduct(th_p, tr)
}

/// From `⊢ ~P`, derives `⊢ P = FALSE`.
pub fn not_to_eq_false(tp: &mut TheoryProof<'_>, l: &LogicHashes, th_np: Step) -> Step {
    nl_not_to_eq_false(tp, l, th_np)
}

/// From `⊢ p`, derives `⊢ COND p t e = t`.
pub fn cond_if_true(
    tp: &mut TheoryProof<'_>,
    l: &LogicHashes,
    ty: TypeId,
    _p: TermId,
    t: TermId,
    e: TermId,
    th_p: Step,
) -> Step {
    let p_eq_t = thm_to_eq_true(tp, l, th_p);
    let c = tp.arena_mut().mk_const(C_COND, vec![ty]);
    let rt = tp.refl(t);
    let re = tp.refl(e);
    let eq1 = tp.app_many_eq(c, &[p_eq_t, rt, re]);
    let ct = tp.cond_true_step(l, ty, t, e);
    tp.trans(eq1, ct)
}

/// From `⊢ ~p`, derives `⊢ COND p t e = e`.
pub fn cond_if_false(
    tp: &mut TheoryProof<'_>,
    l: &LogicHashes,
    ty: TypeId,
    _p: TermId,
    t: TermId,
    e: TermId,
    th_np: Step,
) -> Step {
    let p_eq_f = not_to_eq_false(tp, l, th_np);
    let c = tp.arena_mut().mk_const(C_COND, vec![ty]);
    let rt = tp.refl(t);
    let re = tp.refl(e);
    let eq1 = tp.app_many_eq(c, &[p_eq_f, rt, re]);
    let cf = tp.cond_false_step(l, ty, t, e);
    tp.trans(eq1, cf)
}

/// Classical case split on `p`: from `p ==> goal` and `~p ==> goal`, derives `goal`.
pub fn cases_on_prop(
    tp: &mut TheoryProof<'_>,
    l: &LogicHashes,
    p: TermId,
    th_t: Step,
    th_f: Step,
) -> Step {
    let em = excluded_middle_step(tp, l, p);
    tp.or_elim(l, em, th_t, th_f)
}

/// From `⊢ ~(T = F)` (re-export convenience).
pub fn not_true_eq_false_step(tp: &mut TheoryProof<'_>, l: &LogicHashes) -> Step {
    let b = tp.arena().ty_bool();
    let ct = mk_c_true(tp.arena_mut());
    let cf = archive_theories::logic::mk_c_false(tp.arena_mut());
    let eq = tp.arena_mut().mk_eq_typed(b, ct, cf);
    let concl = mk_c_not(tp.arena_mut(), eq);
    tp.ref_thm_concl(l.not_true_eq_false, concl)
}

/// Rewrites every syntactic occurrence of closed/free subterms `from_tm` inside `tm`
/// using `rules: &[(from_tm, eq_step)]` (where each `eq_step` proves `⊢ from_tm = to_tm`),
/// returning `⊢ tm = tm'`.
pub fn rewrite_subterms(
    tp: &mut TheoryProof<'_>,
    tm: TermId,
    rules: &[(TermId, Step)],
) -> Result<Step, String> {
    for &(from_tm, eq_step) in rules {
        if tm == from_tm {
            return Ok(eq_step);
        }
    }
    let kind = tp
        .arena()
        .terms
        .get(tm)
        .map_err(|e| format!("rewrite_subterms: {e:?}"))?
        .clone();
    match kind {
        holw_core::hol::TermKind::App(f, x) => {
            let sf = rewrite_subterms(tp, f, rules)?;
            let sx = rewrite_subterms(tp, x, rules)?;
            let (_, _, f2) = dest_eq_res(tp, sf.concl, "rewrite_subterms f")?;
            let (_, _, x2) = dest_eq_res(tp, sx.concl, "rewrite_subterms x")?;
            if f2 == f && x2 == x {
                Ok(tp.refl(tm))
            } else {
                Ok(tp.mk_comb(sf, sx))
            }
        }
        _ => Ok(tp.refl(tm)),
    }
}
