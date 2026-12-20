//! Generic abstract/concrete machine transition systems, forward simulation,
//! trace refinement, and live-migration preservation theorems derived in HOL-W.
//!
//! Ports Sections 1 and 2 of `metatheory/Metatheory/MachineRefinement.lean`
//! (`SpecTrace.append`, `SpecTrace.preserves_inv`, `forward_simulation_runFrom`,
//! `forward_simulation_trace_refines_state`, `forward_simulation_trace_refines`,
//! `live_migration_trace_refines_state`, `live_migration_trace_refines`, and
//! `underspec_choose_allows_distinct_refinements`) plus deterministic
//! relational forward-simulation and live-migration observation-equality
//! theorems.

use holw_core::core::{Core, CoreError};
use holw_core::hol::{ConstSig, HolArena, TermId, TypeId};
use holw_core::relation::Relationship;
use holw_core::sha256::Hash;
use holw_sdk::{mk_c_and, mk_c_imp, mk_c_true};

use crate::logic::{
    admit_or_reuse_def_const, admit_unfold_eq, dest_binop_const, dest_quant_const, mk_app2,
    mk_app3, mk_app_many, mk_c_exists, mk_c_exists_pred, mk_c_false, mk_c_forall, mk_c_or,
    mk_exists_many, mk_forall_many, mk_fst, mk_lam, mk_lam_many, mk_pair, mk_snd, mk_unit_val,
    ty_pair, ty_unit, Step, TheoryArena, TheoryProof, C_EXISTS, C_FST, C_OR, C_PAIR, C_SND,
};
use crate::nat_list::{
    admit_nat_list, append_cons_step, append_nil_step, list_cons_inj_step, list_cons_neq_nil_step,
    list_fold_cons_step, list_fold_nil_step, list_induction_step, mk_append, mk_cons,
    mk_list_fold, mk_nil, register_nat_list_sigs, ty_list, NatListHashes, C_APPEND, C_CONS,
};

// Dedicated constant ID block for `simulation.rs` (`0x3001_0000..0x3001_00FF`).
pub const C_SPEC_TRACE: u32 = 0x3001_0001;
pub const C_ALLOWED_TRACE: u32 = 0x3001_0002;
pub const C_IMPL_RUN_FROM: u32 = 0x3001_0003;
pub const C_IMPL_RUN: u32 = 0x3001_0004;
pub const C_RUN_WITH_MIGRATION: u32 = 0x3001_0005;
pub const C_FORWARD_SIM: u32 = 0x3001_0006;
pub const C_REL_FORWARD_SIM: u32 = 0x3001_0007;

pub const C_CHOOSE_BOOL_STEP: u32 = 0x3001_0010;
pub const C_ALWAYS_FALSE_STEP: u32 = 0x3001_0011;
pub const C_ALWAYS_TRUE_STEP: u32 = 0x3001_0012;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SimulationHashes {
    pub nat_list: NatListHashes,

    pub spec_trace_def: Hash,
    pub spec_trace_unfold: Hash,
    pub allowed_trace_def: Hash,
    pub allowed_trace_unfold: Hash,
    pub impl_run_from_def: Hash,
    pub impl_run_from_unfold: Hash,
    pub impl_run_def: Hash,
    pub impl_run_unfold: Hash,
    pub run_with_migration_def: Hash,
    pub run_with_migration_unfold: Hash,
    pub forward_sim_def: Hash,
    pub forward_sim_unfold: Hash,
    pub rel_forward_sim_def: Hash,
    pub rel_forward_sim_unfold: Hash,

    pub spec_trace_nil: Hash,
    pub spec_trace_cons: Hash,
    pub spec_trace_cons_inv: Hash,
    pub spec_trace_append: Hash,
    pub spec_trace_preserves_inv: Hash,

    pub impl_run_from_nil: Hash,
    pub impl_run_from_cons: Hash,
    pub impl_run_from_append: Hash,

    pub forward_simulation_run_from: Hash,
    pub forward_simulation_trace_refines_state: Hash,
    pub forward_simulation_trace_refines: Hash,
    pub live_migration_trace_refines_state: Hash,
    pub live_migration_trace_refines: Hash,

    pub rel_forward_sim_run_from_obs_eq: Hash,
    pub rel_forward_sim_obs_eq: Hash,
    pub det_live_migration_obs_eq: Hash,

    pub choose_bool_step_def: Hash,
    pub choose_bool_step_unfold: Hash,
    pub always_false_step_def: Hash,
    pub always_true_step_def: Hash,
    pub underspec_choose_allows_distinct_refinements: Hash,
}

// ============================================================================
// Type Signatures & Term Constructors
// ============================================================================

pub fn ty_spec_step(arena: &mut HolArena, s: TypeId, e: TypeId, o: TypeId) -> TypeId {
    let b = arena.ty_bool();
    let ob = arena.ty_fun(o, b);
    let sob = arena.ty_fun(s, ob);
    let esob = arena.ty_fun(e, sob);
    arena.ty_fun(s, esob)
}

pub fn ty_impl_step(arena: &mut HolArena, r: TypeId, e: TypeId, o: TypeId) -> TypeId {
    let ro = ty_pair(arena, r, o);
    let ero = arena.ty_fun(e, ro);
    arena.ty_fun(r, ero)
}

pub fn register_simulation_sigs(arena: &mut TheoryArena) {
    register_nat_list_sigs(arena);
    let b = arena.ty_bool();
    let t0 = arena.ty_var(0);
    let t1 = arena.ty_var(1);
    let t2 = arena.ty_var(2);
    let t3 = arena.ty_var(3);

    let st_step = ty_spec_step(arena, t0, t1, t2);
    let le1 = ty_list(arena, t1);
    let lo2 = ty_list(arena, t2);
    let spec_trace_ty = {
        let p5 = arena.ty_fun(lo2, b);
        let p4 = arena.ty_fun(t0, p5);
        let p3 = arena.ty_fun(le1, p4);
        let p2 = arena.ty_fun(t0, p3);
        arena.ty_fun(st_step, p2)
    };
    arena.consts.entry(C_SPEC_TRACE).or_insert(ConstSig {
        ty_arity: 3,
        ty: spec_trace_ty,
    });

    let allowed_ty = {
        let p4 = arena.ty_fun(lo2, b);
        let p3 = arena.ty_fun(le1, p4);
        let p2 = arena.ty_fun(st_step, p3);
        arena.ty_fun(t0, p2)
    };
    arena.consts.entry(C_ALLOWED_TRACE).or_insert(ConstSig {
        ty_arity: 3,
        ty: allowed_ty,
    });

    let imp_step = ty_impl_step(arena, t0, t1, t2);
    let res_pair = ty_pair(arena, t0, lo2);
    let run_from_ty = {
        let p3 = arena.ty_fun(le1, res_pair);
        let p2 = arena.ty_fun(t0, p3);
        arena.ty_fun(imp_step, p2)
    };
    arena.consts.entry(C_IMPL_RUN_FROM).or_insert(ConstSig {
        ty_arity: 3,
        ty: run_from_ty,
    });

    let run_ty = {
        let p3 = arena.ty_fun(le1, res_pair);
        let p2 = arena.ty_fun(imp_step, p3);
        arena.ty_fun(t0, p2)
    };
    arena.consts.entry(C_IMPL_RUN).or_insert(ConstSig {
        ty_arity: 3,
        ty: run_ty,
    });

    let le2 = ty_list(arena, t2);
    let lo3 = ty_list(arena, t3);
    let s1_ty = ty_impl_step(arena, t0, t2, t3);
    let s2_ty = ty_impl_step(arena, t1, t2, t3);
    let mig_ty = arena.ty_fun(t0, t1);
    let mig_res = ty_pair(arena, t1, lo3);
    let run_mig_ty = {
        let p6 = arena.ty_fun(le2, mig_res);
        let p5 = arena.ty_fun(le2, p6);
        let p4 = arena.ty_fun(mig_ty, p5);
        let p3 = arena.ty_fun(s2_ty, p4);
        let p2 = arena.ty_fun(s1_ty, p3);
        arena.ty_fun(t0, p2)
    };
    arena
        .consts
        .entry(C_RUN_WITH_MIGRATION)
        .or_insert(ConstSig {
            ty_arity: 4,
            ty: run_mig_ty,
        });

    let s_step_4 = ty_spec_step(arena, t0, t2, t3);
    let i_step_4 = ty_impl_step(arena, t1, t2, t3);
    let abs_ty = arena.ty_fun(t1, t0);
    let fsim_ty = {
        let p5 = arena.ty_fun(abs_ty, b);
        let p4 = arena.ty_fun(i_step_4, p5);
        let p3 = arena.ty_fun(t1, p4);
        let p2 = arena.ty_fun(s_step_4, p3);
        arena.ty_fun(t0, p2)
    };
    arena.consts.entry(C_FORWARD_SIM).or_insert(ConstSig {
        ty_arity: 4,
        ty: fsim_ty,
    });

    let sa_step = ty_impl_step(arena, t0, t2, t3);
    let sc_step = ty_impl_step(arena, t1, t2, t3);
    let rel_ty = {
        let cb = arena.ty_fun(t1, b);
        arena.ty_fun(t0, cb)
    };
    let rfsim_ty = {
        let p5 = arena.ty_fun(rel_ty, b);
        let p4 = arena.ty_fun(sc_step, p5);
        let p3 = arena.ty_fun(t1, p4);
        let p2 = arena.ty_fun(sa_step, p3);
        arena.ty_fun(t0, p2)
    };
    arena.consts.entry(C_REL_FORWARD_SIM).or_insert(ConstSig {
        ty_arity: 4,
        ty: rfsim_ty,
    });

    let ty_u = ty_unit(arena);
    let choose_ty = ty_spec_step(arena, ty_u, ty_u, b);
    let impl_u_ty = ty_impl_step(arena, ty_u, ty_u, b);
    arena
        .consts
        .entry(C_CHOOSE_BOOL_STEP)
        .or_insert(ConstSig {
            ty_arity: 0,
            ty: choose_ty,
        });
    arena
        .consts
        .entry(C_ALWAYS_FALSE_STEP)
        .or_insert(ConstSig {
            ty_arity: 0,
            ty: impl_u_ty,
        });
    arena
        .consts
        .entry(C_ALWAYS_TRUE_STEP)
        .or_insert(ConstSig {
            ty_arity: 0,
            ty: impl_u_ty,
        });
}

#[allow(clippy::too_many_arguments)]
pub fn mk_spec_trace(
    arena: &mut HolArena,
    s_ty: TypeId,
    e_ty: TypeId,
    o_ty: TypeId,
    step_rel: TermId,
    s0: TermId,
    tr: TermId,
    s_end: TermId,
    outs: TermId,
) -> TermId {
    let c = arena.mk_const(C_SPEC_TRACE, vec![s_ty, e_ty, o_ty]);
    mk_app_many(arena, c, &[step_rel, s0, tr, s_end, outs])
}

#[allow(clippy::too_many_arguments)]
pub fn mk_allowed_trace(
    arena: &mut HolArena,
    s_ty: TypeId,
    e_ty: TypeId,
    o_ty: TypeId,
    s_init: TermId,
    step_rel: TermId,
    tr: TermId,
    outs: TermId,
) -> TermId {
    let c = arena.mk_const(C_ALLOWED_TRACE, vec![s_ty, e_ty, o_ty]);
    mk_app_many(arena, c, &[s_init, step_rel, tr, outs])
}

pub fn mk_impl_run_from(
    arena: &mut HolArena,
    r_ty: TypeId,
    e_ty: TypeId,
    o_ty: TypeId,
    step: TermId,
    r: TermId,
    tr: TermId,
) -> TermId {
    let c = arena.mk_const(C_IMPL_RUN_FROM, vec![r_ty, e_ty, o_ty]);
    mk_app3(arena, c, step, r, tr)
}

pub fn mk_impl_run(
    arena: &mut HolArena,
    r_ty: TypeId,
    e_ty: TypeId,
    o_ty: TypeId,
    init: TermId,
    step: TermId,
    tr: TermId,
) -> TermId {
    let c = arena.mk_const(C_IMPL_RUN, vec![r_ty, e_ty, o_ty]);
    mk_app3(arena, c, init, step, tr)
}

#[allow(clippy::too_many_arguments)]
pub fn mk_run_with_migration(
    arena: &mut HolArena,
    r1_ty: TypeId,
    r2_ty: TypeId,
    e_ty: TypeId,
    o_ty: TypeId,
    init1: TermId,
    step1: TermId,
    step2: TermId,
    mig: TermId,
    tr1: TermId,
    tr2: TermId,
) -> TermId {
    let c = arena.mk_const(C_RUN_WITH_MIGRATION, vec![r1_ty, r2_ty, e_ty, o_ty]);
    mk_app_many(arena, c, &[init1, step1, step2, mig, tr1, tr2])
}

#[allow(clippy::too_many_arguments)]
pub fn mk_forward_sim(
    arena: &mut HolArena,
    s_ty: TypeId,
    r_ty: TypeId,
    e_ty: TypeId,
    o_ty: TypeId,
    s_init: TermId,
    s_step: TermId,
    i_init: TermId,
    i_step: TermId,
    abs: TermId,
) -> TermId {
    let c = arena.mk_const(C_FORWARD_SIM, vec![s_ty, r_ty, e_ty, o_ty]);
    mk_app_many(arena, c, &[s_init, s_step, i_init, i_step, abs])
}

#[allow(clippy::too_many_arguments)]
pub fn mk_rel_forward_sim(
    arena: &mut HolArena,
    sa_ty: TypeId,
    sc_ty: TypeId,
    e_ty: TypeId,
    o_ty: TypeId,
    init_a: TermId,
    step_a: TermId,
    init_c: TermId,
    step_c: TermId,
    rel: TermId,
) -> TermId {
    let c = arena.mk_const(C_REL_FORWARD_SIM, vec![sa_ty, sc_ty, e_ty, o_ty]);
    mk_app_many(arena, c, &[init_a, step_a, init_c, step_c, rel])
}

// ============================================================================
// Public Schema & Instantiation Helpers (for `seats.rs` and downstream theories)
// ============================================================================

pub fn impl_run_from_nil_step(
    tp: &mut TheoryProof<'_>,
    sh: &SimulationHashes,
    r_ty: TypeId,
    e_ty: TypeId,
    o_ty: TypeId,
    step: TermId,
    r: TermId,
) -> Step {
    let schema = {
        let a = tp.arena_mut();
        let r0 = a.ty_var(0);
        let e1 = a.ty_var(1);
        let o2 = a.ty_var(2);
        let imp0 = ty_impl_step(a, r0, e1, o2);
        let lo2 = ty_list(a, o2);
        let rp = ty_pair(a, r0, lo2);
        let v0 = a.mk_fvar(0, imp0);
        let v1 = a.mk_fvar(1, r0);
        let ne = mk_nil(a, e1);
        let no = mk_nil(a, o2);
        let lhs = mk_impl_run_from(a, r0, e1, o2, v0, v1, ne);
        let rhs = mk_pair(a, r0, lo2, v1, no);
        a.mk_eq_typed(rp, lhs, rhs)
    };
    let raw = tp.ref_thm_concl(sh.impl_run_from_nil, schema);
    let it = tp.inst_type(raw, vec![(0, r_ty), (1, e_ty), (2, o_ty)]);
    let st_ty = ty_impl_step(tp.arena_mut(), r_ty, e_ty, o_ty);
    tp.inst_term(it, vec![(0, st_ty, step), (1, r_ty, r)])
}

#[allow(clippy::too_many_arguments)]
pub fn impl_run_from_cons_step(
    tp: &mut TheoryProof<'_>,
    sh: &SimulationHashes,
    r_ty: TypeId,
    e_ty: TypeId,
    o_ty: TypeId,
    step: TermId,
    r: TermId,
    e: TermId,
    es: TermId,
) -> Step {
    let schema = {
        let a = tp.arena_mut();
        let r0 = a.ty_var(0);
        let e1 = a.ty_var(1);
        let o2 = a.ty_var(2);
        let imp0 = ty_impl_step(a, r0, e1, o2);
        let le1 = ty_list(a, e1);
        let lo2 = ty_list(a, o2);
        let rp = ty_pair(a, r0, lo2);
        let v0 = a.mk_fvar(0, imp0);
        let r1 = a.mk_fvar(1, r0);
        let e2 = a.mk_fvar(2, e1);
        let es3 = a.mk_fvar(3, le1);
        let c = mk_cons(a, e1, e2, es3);
        let lhs = mk_impl_run_from(a, r0, e1, o2, v0, r1, c);
        let sr = mk_app2(a, v0, r1, e2);
        let nr = mk_fst(a, r0, o2, sr);
        let oo = mk_snd(a, r0, o2, sr);
        let rr = mk_impl_run_from(a, r0, e1, o2, v0, nr, es3);
        let fr = mk_fst(a, r0, lo2, rr);
        let ros = mk_snd(a, r0, lo2, rr);
        let aos = mk_cons(a, o2, oo, ros);
        let rhs = mk_pair(a, r0, lo2, fr, aos);
        a.mk_eq_typed(rp, lhs, rhs)
    };
    let raw = tp.ref_thm_concl(sh.impl_run_from_cons, schema);
    let it = tp.inst_type(raw, vec![(0, r_ty), (1, e_ty), (2, o_ty)]);
    let st_ty = ty_impl_step(tp.arena_mut(), r_ty, e_ty, o_ty);
    let le = ty_list(tp.arena_mut(), e_ty);
    tp.inst_term(it, vec![(0, st_ty, step), (1, r_ty, r), (2, e_ty, e), (3, le, es)])
}

#[allow(clippy::too_many_arguments)]
pub fn impl_run_unfold_step(
    tp: &mut TheoryProof<'_>,
    sh: &SimulationHashes,
    r_ty: TypeId,
    e_ty: TypeId,
    o_ty: TypeId,
    init: TermId,
    step: TermId,
    tr: TermId,
) -> Step {
    let schema = {
        let a = tp.arena_mut();
        let r0 = a.ty_var(0);
        let e1 = a.ty_var(1);
        let o2 = a.ty_var(2);
        let imp0 = ty_impl_step(a, r0, e1, o2);
        let le1 = ty_list(a, e1);
        let lo2 = ty_list(a, o2);
        let rp = ty_pair(a, r0, lo2);
        let x0 = a.mk_fvar(0, r0);
        let x1 = a.mk_fvar(1, imp0);
        let x2 = a.mk_fvar(2, le1);
        let lhs = mk_impl_run(a, r0, e1, o2, x0, x1, x2);
        let rhs = mk_impl_run_from(a, r0, e1, o2, x1, x0, x2);
        a.mk_eq_typed(rp, lhs, rhs)
    };
    let raw = tp.ref_thm_concl(sh.impl_run_unfold, schema);
    let it = tp.inst_type(raw, vec![(0, r_ty), (1, e_ty), (2, o_ty)]);
    let st_ty = ty_impl_step(tp.arena_mut(), r_ty, e_ty, o_ty);
    let le = ty_list(tp.arena_mut(), e_ty);
    tp.inst_term(it, vec![(0, r_ty, init), (1, st_ty, step), (2, le, tr)])
}

#[allow(clippy::too_many_arguments)]
pub fn allowed_trace_unfold_step(
    tp: &mut TheoryProof<'_>,
    sh: &SimulationHashes,
    s_ty: TypeId,
    e_ty: TypeId,
    o_ty: TypeId,
    s_init: TermId,
    s_step: TermId,
    tr: TermId,
    outs: TermId,
) -> Step {
    let schema = {
        let a = tp.arena_mut();
        let b = a.ty_bool();
        let s0 = a.ty_var(0);
        let e1 = a.ty_var(1);
        let o2 = a.ty_var(2);
        let st_0 = ty_spec_step(a, s0, e1, o2);
        let le1 = ty_list(a, e1);
        let lo2 = ty_list(a, o2);
        let v0 = a.mk_fvar(0, s0);
        let v1 = a.mk_fvar(1, st_0);
        let v2 = a.mk_fvar(2, le1);
        let v3 = a.mk_fvar(3, lo2);
        let v4 = a.mk_fvar(4, s0);
        let lhs = mk_allowed_trace(a, s0, e1, o2, v0, v1, v2, v3);
        let st_tm = mk_spec_trace(a, s0, e1, o2, v1, v0, v2, v4, v3);
        let rhs = mk_c_exists(a, 4, s0, st_tm);
        a.mk_eq_typed(b, lhs, rhs)
    };
    let raw = tp.ref_thm_concl(sh.allowed_trace_unfold, schema);
    let it = tp.inst_type(raw, vec![(0, s_ty), (1, e_ty), (2, o_ty)]);
    let st_ty = ty_spec_step(tp.arena_mut(), s_ty, e_ty, o_ty);
    let le = ty_list(tp.arena_mut(), e_ty);
    let lo = ty_list(tp.arena_mut(), o_ty);
    tp.inst_term(it, vec![(0, s_ty, s_init), (1, st_ty, s_step), (2, le, tr), (3, lo, outs)])
}

#[allow(clippy::too_many_arguments)]
pub fn run_with_migration_unfold_step(
    tp: &mut TheoryProof<'_>,
    sh: &SimulationHashes,
    r1_ty: TypeId,
    r2_ty: TypeId,
    e_ty: TypeId,
    o_ty: TypeId,
    init1: TermId,
    step1: TermId,
    step2: TermId,
    mig: TermId,
    tr1: TermId,
    tr2: TermId,
) -> Step {
    let schema = {
        let a = tp.arena_mut();
        let p_r1 = a.ty_var(0);
        let p_r2 = a.ty_var(1);
        let p_e = a.ty_var(2);
        let p_o = a.ty_var(3);
        let p_le = ty_list(a, p_e);
        let p_lo = ty_list(a, p_o);
        let p_s1 = ty_impl_step(a, p_r1, p_e, p_o);
        let p_s2 = ty_impl_step(a, p_r2, p_e, p_o);
        let p_m = a.ty_fun(p_r1, p_r2);
        let rp = ty_pair(a, p_r2, p_lo);
        let x0 = a.mk_fvar(0, p_r1);
        let x1 = a.mk_fvar(1, p_s1);
        let x2 = a.mk_fvar(2, p_s2);
        let x3 = a.mk_fvar(3, p_m);
        let x4 = a.mk_fvar(4, p_le);
        let x5 = a.mk_fvar(5, p_le);
        let lhs = mk_run_with_migration(a, p_r1, p_r2, p_e, p_o, x0, x1, x2, x3, x4, x5);
        let m = mk_impl_run(a, p_r1, p_e, p_o, x0, x1, x4);
        let mr = mk_fst(a, p_r1, p_lo, m);
        let mos = mk_snd(a, p_r1, p_lo, m);
        let mmr = a.mk_app(x3, mr);
        let tl = mk_impl_run_from(a, p_r2, p_e, p_o, x2, mmr, x5);
        let tl_r = mk_fst(a, p_r2, p_lo, tl);
        let tl_os = mk_snd(a, p_r2, p_lo, tl);
        let outs = mk_append(a, p_o, mos, tl_os);
        let rhs = mk_pair(a, p_r2, p_lo, tl_r, outs);
        a.mk_eq_typed(rp, lhs, rhs)
    };
    let raw = tp.ref_thm_concl(sh.run_with_migration_unfold, schema);
    let it = tp.inst_type(raw, vec![(0, r1_ty), (1, r2_ty), (2, e_ty), (3, o_ty)]);
    let s1_ty = ty_impl_step(tp.arena_mut(), r1_ty, e_ty, o_ty);
    let s2_ty = ty_impl_step(tp.arena_mut(), r2_ty, e_ty, o_ty);
    let mig_ty = tp.arena_mut().ty_fun(r1_ty, r2_ty);
    let le = ty_list(tp.arena_mut(), e_ty);
    tp.inst_term(
        it,
        vec![
            (0, r1_ty, init1),
            (1, s1_ty, step1),
            (2, s2_ty, step2),
            (3, mig_ty, mig),
            (4, le, tr1),
            (5, le, tr2),
        ],
    )
}

#[allow(clippy::too_many_arguments)]
pub fn forward_sim_unfold_step(
    tp: &mut TheoryProof<'_>,
    sh: &SimulationHashes,
    s_ty: TypeId,
    r_ty: TypeId,
    e_ty: TypeId,
    o_ty: TypeId,
    s_init: TermId,
    s_step: TermId,
    i_init: TermId,
    i_step: TermId,
    abs: TermId,
) -> Step {
    let schema = {
        let a = tp.arena_mut();
        let b = a.ty_bool();
        let p_s = a.ty_var(0);
        let p_r = a.ty_var(1);
        let p_e = a.ty_var(2);
        let p_o = a.ty_var(3);
        let p_st = ty_spec_step(a, p_s, p_e, p_o);
        let p_it = ty_impl_step(a, p_r, p_e, p_o);
        let p_at = a.ty_fun(p_r, p_s);
        let x0 = a.mk_fvar(0, p_s);
        let x1 = a.mk_fvar(1, p_st);
        let x2 = a.mk_fvar(2, p_r);
        let x3 = a.mk_fvar(3, p_it);
        let x4 = a.mk_fvar(4, p_at);
        let x5 = a.mk_fvar(5, p_r);
        let x6 = a.mk_fvar(6, p_e);
        let lhs = mk_forward_sim(a, p_s, p_r, p_e, p_o, x0, x1, x2, x3, x4);
        let ax2 = a.mk_app(x4, x2);
        let ie = a.mk_eq_typed(p_s, ax2, x0);
        let sr = mk_app2(a, x3, x5, x6);
        let nr = mk_fst(a, p_r, p_o, sr);
        let ax5 = a.mk_app(x4, x5);
        let anr = a.mk_app(x4, nr);
        let oo = mk_snd(a, p_r, p_o, sr);
        let ok = mk_app_many(a, x1, &[ax5, x6, anr, oo]);
        let ss = mk_forall_many(a, &[(5, p_r), (6, p_e)], ok);
        let rhs = mk_c_and(a, ie, ss);
        a.mk_eq_typed(b, lhs, rhs)
    };
    let raw = tp.ref_thm_concl(sh.forward_sim_unfold, schema);
    let it = tp.inst_type(raw, vec![(0, s_ty), (1, r_ty), (2, e_ty), (3, o_ty)]);
    let st_ty = ty_spec_step(tp.arena_mut(), s_ty, e_ty, o_ty);
    let it_ty = ty_impl_step(tp.arena_mut(), r_ty, e_ty, o_ty);
    let abs_ty = tp.arena_mut().ty_fun(r_ty, s_ty);
    tp.inst_term(
        it,
        vec![
            (0, s_ty, s_init),
            (1, st_ty, s_step),
            (2, r_ty, i_init),
            (3, it_ty, i_step),
            (4, abs_ty, abs),
        ],
    )
}

#[allow(clippy::too_many_arguments)]
pub fn forward_sim_trace_refines_step(
    tp: &mut TheoryProof<'_>,
    sh: &SimulationHashes,
    s_ty: TypeId,
    r_ty: TypeId,
    e_ty: TypeId,
    o_ty: TypeId,
    s_init: TermId,
    s_step: TermId,
    i_init: TermId,
    i_step: TermId,
    abs: TermId,
    sim_th: Step,
) -> Step {
    let schema = {
        let a = tp.arena_mut();
        let p_s = a.ty_var(0);
        let p_r = a.ty_var(1);
        let p_e = a.ty_var(2);
        let p_o = a.ty_var(3);
        let p_le = ty_list(a, p_e);
        let p_lo = ty_list(a, p_o);
        let p_st = ty_spec_step(a, p_s, p_e, p_o);
        let p_it = ty_impl_step(a, p_r, p_e, p_o);
        let p_at = a.ty_fun(p_r, p_s);
        let x0 = a.mk_fvar(0, p_s);
        let x1 = a.mk_fvar(1, p_st);
        let x2 = a.mk_fvar(2, p_r);
        let x3 = a.mk_fvar(3, p_it);
        let x4 = a.mk_fvar(4, p_at);
        let x5 = a.mk_fvar(5, p_le);
        let h = mk_forward_sim(a, p_s, p_r, p_e, p_o, x0, x1, x2, x3, x4);
        let run = mk_impl_run(a, p_r, p_e, p_o, x2, x3, x5);
        let os = mk_snd(a, p_r, p_lo, run);
        let al = mk_allowed_trace(a, p_s, p_e, p_o, x0, x1, x5, os);
        let all_tr = mk_c_forall(a, 5, p_le, al);
        mk_c_imp(a, h, all_tr)
    };
    let raw = tp.ref_thm_concl(sh.forward_simulation_trace_refines, schema);
    let it = tp.inst_type(raw, vec![(0, s_ty), (1, r_ty), (2, e_ty), (3, o_ty)]);
    let st_ty = ty_spec_step(tp.arena_mut(), s_ty, e_ty, o_ty);
    let it_ty = ty_impl_step(tp.arena_mut(), r_ty, e_ty, o_ty);
    let abs_ty = tp.arena_mut().ty_fun(r_ty, s_ty);
    let inst = tp.inst_term(
        it,
        vec![
            (0, s_ty, s_init),
            (1, st_ty, s_step),
            (2, r_ty, i_init),
            (3, it_ty, i_step),
            (4, abs_ty, abs),
        ],
    );
    tp.mp(&sh.nat_list.logic, inst, sim_th)
}

#[allow(clippy::too_many_arguments)]
pub fn live_migration_trace_refines_step(
    tp: &mut TheoryProof<'_>,
    sh: &SimulationHashes,
    s_ty: TypeId,
    r1_ty: TypeId,
    r2_ty: TypeId,
    e_ty: TypeId,
    o_ty: TypeId,
    s_init: TermId,
    s_step: TermId,
    i1_init: TermId,
    i1_step: TermId,
    i2_init: TermId,
    i2_step: TermId,
    abs1: TermId,
    abs2: TermId,
    mig: TermId,
    sim1_th: Step,
    sim2_th: Step,
    mig_th: Step,
) -> Step {
    let schema = {
        let a = tp.arena_mut();
        let p_s = a.ty_var(0);
        let p_r1 = a.ty_var(1);
        let p_r2 = a.ty_var(2);
        let p_e = a.ty_var(3);
        let p_o = a.ty_var(4);
        let p_le = ty_list(a, p_e);
        let p_lo = ty_list(a, p_o);
        let p_st = ty_spec_step(a, p_s, p_e, p_o);
        let p_i1 = ty_impl_step(a, p_r1, p_e, p_o);
        let p_i2 = ty_impl_step(a, p_r2, p_e, p_o);
        let p_a1 = a.ty_fun(p_r1, p_s);
        let p_a2 = a.ty_fun(p_r2, p_s);
        let p_m = a.ty_fun(p_r1, p_r2);
        let x0 = a.mk_fvar(0, p_s);
        let x1 = a.mk_fvar(1, p_st);
        let x2 = a.mk_fvar(2, p_r1);
        let x3 = a.mk_fvar(3, p_i1);
        let x4 = a.mk_fvar(4, p_r2);
        let x5 = a.mk_fvar(5, p_i2);
        let x6 = a.mk_fvar(6, p_a1);
        let x7 = a.mk_fvar(7, p_a2);
        let x8 = a.mk_fvar(8, p_m);
        let x9 = a.mk_fvar(9, p_le);
        let x10 = a.mk_fvar(10, p_le);
        let h1 = mk_forward_sim(a, p_s, p_r1, p_e, p_o, x0, x1, x2, x3, x6);
        let h2 = mk_forward_sim(a, p_s, p_r2, p_e, p_o, x0, x1, x4, x5, x7);
        let kr = a.mk_fvar(11, p_r1);
        let mr = a.mk_app(x8, kr);
        let a2mr = a.mk_app(x7, mr);
        let a1kr = a.mk_app(x6, kr);
        let eq_ab = a.mk_eq_typed(p_s, a2mr, a1kr);
        let hm = mk_c_forall(a, 11, p_r1, eq_ab);
        let rwm = mk_run_with_migration(a, p_r1, p_r2, p_e, p_o, x2, x3, x5, x8, x9, x10);
        let os = mk_snd(a, p_r2, p_lo, rwm);
        let app_t = mk_append(a, p_e, x9, x10);
        let al = mk_allowed_trace(a, p_s, p_e, p_o, x0, x1, app_t, os);
        let all_12 = mk_forall_many(a, &[(9, p_le), (10, p_le)], al);
        let i3 = mk_c_imp(a, hm, all_12);
        let i2 = mk_c_imp(a, h2, i3);
        mk_c_imp(a, h1, i2)
    };
    let raw = tp.ref_thm_concl(sh.live_migration_trace_refines, schema);
    let it = tp.inst_type(
        raw,
        vec![(0, s_ty), (1, r1_ty), (2, r2_ty), (3, e_ty), (4, o_ty)],
    );
    let st_ty = ty_spec_step(tp.arena_mut(), s_ty, e_ty, o_ty);
    let i1_ty = ty_impl_step(tp.arena_mut(), r1_ty, e_ty, o_ty);
    let i2_ty = ty_impl_step(tp.arena_mut(), r2_ty, e_ty, o_ty);
    let a1_ty = tp.arena_mut().ty_fun(r1_ty, s_ty);
    let a2_ty = tp.arena_mut().ty_fun(r2_ty, s_ty);
    let m_ty = tp.arena_mut().ty_fun(r1_ty, r2_ty);
    let inst = tp.inst_term(
        it,
        vec![
            (0, s_ty, s_init),
            (1, st_ty, s_step),
            (2, r1_ty, i1_init),
            (3, i1_ty, i1_step),
            (4, r2_ty, i2_init),
            (5, i2_ty, i2_step),
            (6, a1_ty, abs1),
            (7, a2_ty, abs2),
            (8, m_ty, mig),
        ],
    );
    tp.mp_many(&sh.nat_list.logic, inst, &[sim1_th, sim2_th, mig_th])
}

#[allow(clippy::too_many_arguments)]
pub fn spec_trace_cons_inv_step(
    tp: &mut TheoryProof<'_>,
    sh: &SimulationHashes,
    s_ty: TypeId,
    e_ty: TypeId,
    o_ty: TypeId,
    s_step: TermId,
    s: TermId,
    e: TermId,
    es: TermId,
    s_end: TermId,
    o: TermId,
    os: TermId,
    th_tr: Step,
) -> Step {
    let schema = {
        let a = tp.arena_mut();
        let ts = a.ty_var(0);
        let te = a.ty_var(1);
        let to = a.ty_var(2);
        let le = ty_list(a, te);
        let lo = ty_list(a, to);
        let st_ty = ty_spec_step(a, ts, te, to);
        let vstep = a.mk_fvar(0, st_ty);
        let vs = a.mk_fvar(1, ts);
        let ve = a.mk_fvar(2, te);
        let ves = a.mk_fvar(3, le);
        let vsend = a.mk_fvar(4, ts);
        let vo = a.mk_fvar(5, to);
        let vos = a.mk_fvar(6, lo);
        let ce = mk_cons(a, te, ve, ves);
        let co = mk_cons(a, to, vo, vos);
        let hyp = mk_spec_trace(a, ts, te, to, vstep, vs, ce, vsend, co);
        let gs1 = a.mk_fvar(30, ts);
        let g1 = mk_app_many(a, vstep, &[vs, ve, gs1, vo]);
        let g2 = mk_spec_trace(a, ts, te, to, vstep, gs1, ves, vsend, vos);
        let g12 = mk_c_and(a, g1, g2);
        let ex = mk_c_exists(a, 30, ts, g12);
        mk_c_imp(a, hyp, ex)
    };
    let raw = tp.ref_thm_concl(sh.spec_trace_cons_inv, schema);
    let it = tp.inst_type(raw, vec![(0, s_ty), (1, e_ty), (2, o_ty)]);
    let st_ty = ty_spec_step(tp.arena_mut(), s_ty, e_ty, o_ty);
    let le = ty_list(tp.arena_mut(), e_ty);
    let lo = ty_list(tp.arena_mut(), o_ty);
    let inst = tp.inst_term(
        it,
        vec![
            (0, st_ty, s_step),
            (1, s_ty, s),
            (2, e_ty, e),
            (3, le, es),
            (4, s_ty, s_end),
            (5, o_ty, o),
            (6, lo, os),
        ],
    );
    tp.mp(&sh.nat_list.logic, inst, th_tr)
}

#[allow(clippy::too_many_arguments)]
pub fn rel_forward_sim_unfold_step(
    tp: &mut TheoryProof<'_>,
    sh: &SimulationHashes,
    a_ty: TypeId,
    c_ty: TypeId,
    e_ty: TypeId,
    o_ty: TypeId,
    init_a: TermId,
    step_a: TermId,
    init_c: TermId,
    step_c: TermId,
    rel: TermId,
) -> Step {
    let schema = {
        let a = tp.arena_mut();
        let b = a.ty_bool();
        let ta = a.ty_var(0);
        let tc = a.ty_var(1);
        let te = a.ty_var(2);
        let to = a.ty_var(3);
        let sa_ty = ty_impl_step(a, ta, te, to);
        let sc_ty = ty_impl_step(a, tc, te, to);
        let rel_ty = {
            let cb = a.ty_fun(tc, b);
            a.ty_fun(ta, cb)
        };
        let x0 = a.mk_fvar(0, ta);
        let x1 = a.mk_fvar(1, sa_ty);
        let x2 = a.mk_fvar(2, tc);
        let x3 = a.mk_fvar(3, sc_ty);
        let x4 = a.mk_fvar(4, rel_ty);
        let lhs = mk_rel_forward_sim(a, ta, tc, te, to, x0, x1, x2, x3, x4);
        let r_init = mk_app2(a, x4, x0, x2);
        let va = a.mk_fvar(5, ta);
        let vc = a.mk_fvar(6, tc);
        let ve = a.mk_fvar(7, te);
        let r_ac = mk_app2(a, x4, va, vc);
        let s_a = mk_app2(a, x1, va, ve);
        let s_c = mk_app2(a, x3, vc, ve);
        let na = mk_fst(a, ta, to, s_a);
        let nc = mk_fst(a, tc, to, s_c);
        let oa = mk_snd(a, ta, to, s_a);
        let oc = mk_snd(a, tc, to, s_c);
        let r_next = mk_app2(a, x4, na, nc);
        let o_eq = a.mk_eq_typed(to, oa, oc);
        let post = mk_c_and(a, r_next, o_eq);
        let imp = mk_c_imp(a, r_ac, post);
        let all_st = mk_forall_many(a, &[(5, ta), (6, tc), (7, te)], imp);
        let rhs = mk_c_and(a, r_init, all_st);
        a.mk_eq_typed(b, lhs, rhs)
    };
    let raw = tp.ref_thm_concl(sh.rel_forward_sim_unfold, schema);
    let it = tp.inst_type(raw, vec![(0, a_ty), (1, c_ty), (2, e_ty), (3, o_ty)]);
    let sa_ty = ty_impl_step(tp.arena_mut(), a_ty, e_ty, o_ty);
    let sc_ty = ty_impl_step(tp.arena_mut(), c_ty, e_ty, o_ty);
    let rel_ty = {
        let b = tp.arena().ty_bool();
        let cb = tp.arena_mut().ty_fun(c_ty, b);
        tp.arena_mut().ty_fun(a_ty, cb)
    };
    tp.inst_term(
        it,
        vec![
            (0, a_ty, init_a),
            (1, sa_ty, step_a),
            (2, c_ty, init_c),
            (3, sc_ty, step_c),
            (4, rel_ty, rel),
        ],
    )
}

#[allow(clippy::too_many_arguments)]
pub fn rel_forward_sim_obs_eq_step(
    tp: &mut TheoryProof<'_>,
    sh: &SimulationHashes,
    a_ty: TypeId,
    c_ty: TypeId,
    e_ty: TypeId,
    o_ty: TypeId,
    init_a: TermId,
    step_a: TermId,
    init_c: TermId,
    step_c: TermId,
    rel: TermId,
    sim_th: Step,
) -> Step {
    let schema = {
        let a = tp.arena_mut();
        let b = a.ty_bool();
        let ta = a.ty_var(0);
        let tc = a.ty_var(1);
        let te = a.ty_var(2);
        let to = a.ty_var(3);
        let le = ty_list(a, te);
        let lo = ty_list(a, to);
        let sa_ty = ty_impl_step(a, ta, te, to);
        let sc_ty = ty_impl_step(a, tc, te, to);
        let rel_ty = {
            let cb = a.ty_fun(tc, b);
            a.ty_fun(ta, cb)
        };
        let x0 = a.mk_fvar(0, ta);
        let x1 = a.mk_fvar(1, sa_ty);
        let x2 = a.mk_fvar(2, tc);
        let x3 = a.mk_fvar(3, sc_ty);
        let x4 = a.mk_fvar(4, rel_ty);
        let x5 = a.mk_fvar(5, le);
        let hyp = mk_rel_forward_sim(a, ta, tc, te, to, x0, x1, x2, x3, x4);
        let ra = mk_impl_run(a, ta, te, to, x0, x1, x5);
        let rc = mk_impl_run(a, tc, te, to, x2, x3, x5);
        let oa = mk_snd(a, ta, lo, ra);
        let oc = mk_snd(a, tc, lo, rc);
        let eq = a.mk_eq_typed(lo, oa, oc);
        let all_tr = mk_c_forall(a, 5, le, eq);
        mk_c_imp(a, hyp, all_tr)
    };
    let raw = tp.ref_thm_concl(sh.rel_forward_sim_obs_eq, schema);
    let it = tp.inst_type(raw, vec![(0, a_ty), (1, c_ty), (2, e_ty), (3, o_ty)]);
    let sa_ty = ty_impl_step(tp.arena_mut(), a_ty, e_ty, o_ty);
    let sc_ty = ty_impl_step(tp.arena_mut(), c_ty, e_ty, o_ty);
    let rel_ty = {
        let b = tp.arena().ty_bool();
        let cb = tp.arena_mut().ty_fun(c_ty, b);
        tp.arena_mut().ty_fun(a_ty, cb)
    };
    let inst = tp.inst_term(
        it,
        vec![
            (0, a_ty, init_a),
            (1, sa_ty, step_a),
            (2, c_ty, init_c),
            (3, sc_ty, step_c),
            (4, rel_ty, rel),
        ],
    );
    tp.mp(&sh.nat_list.logic, inst, sim_th)
}

#[allow(clippy::too_many_arguments)]
pub fn det_live_migration_obs_eq_step(
    tp: &mut TheoryProof<'_>,
    sh: &SimulationHashes,
    r1_ty: TypeId,
    r2_ty: TypeId,
    e_ty: TypeId,
    o_ty: TypeId,
    init1: TermId,
    step1: TermId,
    step2: TermId,
    mig: TermId,
    rel: TermId,
    h_step_th: Step,
    h_mig_th: Step,
) -> Step {
    let schema = {
        let a = tp.arena_mut();
        let b = a.ty_bool();
        let tr1 = a.ty_var(0);
        let tr2 = a.ty_var(1);
        let te = a.ty_var(2);
        let to = a.ty_var(3);
        let le = ty_list(a, te);
        let lo = ty_list(a, to);
        let s1_ty = ty_impl_step(a, tr1, te, to);
        let s2_ty = ty_impl_step(a, tr2, te, to);
        let mig_ty = a.ty_fun(tr1, tr2);
        let rel_ty = {
            let cb = a.ty_fun(tr2, b);
            a.ty_fun(tr1, cb)
        };
        let x0 = a.mk_fvar(0, tr1);
        let x1 = a.mk_fvar(1, s1_ty);
        let x2 = a.mk_fvar(2, s2_ty);
        let x3 = a.mk_fvar(3, mig_ty);
        let x4 = a.mk_fvar(4, rel_ty);
        let x5 = a.mk_fvar(5, le);
        let x6 = a.mk_fvar(6, le);
        let ka = a.mk_fvar(10, tr1);
        let kc = a.mk_fvar(11, tr2);
        let ke = a.mk_fvar(12, te);
        let r_ac = mk_app2(a, x4, ka, kc);
        let s_a = mk_app2(a, x1, ka, ke);
        let s_c = mk_app2(a, x2, kc, ke);
        let na = mk_fst(a, tr1, to, s_a);
        let nc = mk_fst(a, tr2, to, s_c);
        let oa = mk_snd(a, tr1, to, s_a);
        let oc = mk_snd(a, tr2, to, s_c);
        let r_n = mk_app2(a, x4, na, nc);
        let oe = a.mk_eq_typed(to, oa, oc);
        let post = mk_c_and(a, r_n, oe);
        let imp = mk_c_imp(a, r_ac, post);
        let h_step = mk_forall_many(a, &[(10, tr1), (11, tr2), (12, te)], imp);
        let kr = a.mk_fvar(13, tr1);
        let mr = a.mk_app(x3, kr);
        let r_km = mk_app2(a, x4, kr, mr);
        let h_mig = mk_c_forall(a, 13, tr1, r_km);
        let rwm = mk_run_with_migration(a, tr1, tr2, te, to, x0, x1, x2, x3, x5, x6);
        let os_mig = mk_snd(a, tr2, lo, rwm);
        let app_t = mk_append(a, te, x5, x6);
        let r1 = mk_impl_run(a, tr1, te, to, x0, x1, app_t);
        let os_orig = mk_snd(a, tr1, lo, r1);
        let eq = a.mk_eq_typed(lo, os_mig, os_orig);
        let all_12 = mk_forall_many(a, &[(5, le), (6, le)], eq);
        let i2 = mk_c_imp(a, h_mig, all_12);
        mk_c_imp(a, h_step, i2)
    };
    let raw = tp.ref_thm_concl(sh.det_live_migration_obs_eq, schema);
    let it = tp.inst_type(raw, vec![(0, r1_ty), (1, r2_ty), (2, e_ty), (3, o_ty)]);
    let s1_ty = ty_impl_step(tp.arena_mut(), r1_ty, e_ty, o_ty);
    let s2_ty = ty_impl_step(tp.arena_mut(), r2_ty, e_ty, o_ty);
    let mig_ty = tp.arena_mut().ty_fun(r1_ty, r2_ty);
    let rel_ty = {
        let b = tp.arena().ty_bool();
        let cb = tp.arena_mut().ty_fun(r2_ty, b);
        tp.arena_mut().ty_fun(r1_ty, cb)
    };
    let inst = tp.inst_term(
        it,
        vec![
            (0, r1_ty, init1),
            (1, s1_ty, step1),
            (2, s2_ty, step2),
            (3, mig_ty, mig),
            (4, rel_ty, rel),
        ],
    );
    tp.mp_many(&sh.nat_list.logic, inst, &[h_step_th, h_mig_th])
}

// ============================================================================
// Private Definition RHS Builders
// ============================================================================

fn mk_spec_trace_rhs(arena: &mut HolArena) -> TermId {
    let ts = arena.ty_var(0);
    let te = arena.ty_var(1);
    let to = arena.ty_var(2);
    let b = arena.ty_bool();
    let le = ty_list(arena, te);
    let lo = ty_list(arena, to);
    let st_ty = ty_spec_step(arena, ts, te, to);
    let rty = {
        let p4 = arena.ty_fun(lo, b);
        let p3 = arena.ty_fun(ts, p4);
        let p2 = arena.ty_fun(le, p3);
        arena.ty_fun(ts, p2)
    };

    let vstep = arena.mk_fvar(0, st_ty);
    let vs0 = arena.mk_fvar(1, ts);
    let vtr = arena.mk_fvar(2, le);
    let vsend = arena.mk_fvar(3, ts);
    let vouts = arena.mk_fvar(4, lo);

    let vr = arena.mk_fvar(5, rty);
    let vs = arena.mk_fvar(6, ts);
    let vs1 = arena.mk_fvar(7, ts);
    let vs2 = arena.mk_fvar(8, ts);
    let ve = arena.mk_fvar(9, te);
    let vo = arena.mk_fvar(10, to);
    let ves = arena.mk_fvar(11, le);
    let vos = arena.mk_fvar(12, lo);

    let nil_e = mk_nil(arena, te);
    let nil_o = mk_nil(arena, to);
    let base_body = mk_app_many(arena, vr, &[vs, nil_e, vs, nil_o]);
    let base_all = mk_c_forall(arena, 6, ts, base_body);

    let h_step = mk_app_many(arena, vstep, &[vs, ve, vs1, vo]);
    let h_rest = mk_app_many(arena, vr, &[vs1, ves, vs2, vos]);
    let c_e = mk_cons(arena, te, ve, ves);
    let c_o = mk_cons(arena, to, vo, vos);
    let r_cons = mk_app_many(arena, vr, &[vs, c_e, vs2, c_o]);
    let i2 = mk_c_imp(arena, h_rest, r_cons);
    let i1 = mk_c_imp(arena, h_step, i2);
    let step_all = mk_forall_many(
        arena,
        &[
            (6, ts),
            (7, ts),
            (8, ts),
            (9, te),
            (10, to),
            (11, le),
            (12, lo),
        ],
        i1,
    );

    let goal = mk_app_many(arena, vr, &[vs0, vtr, vsend, vouts]);
    let o2 = mk_c_imp(arena, step_all, goal);
    let o1 = mk_c_imp(arena, base_all, o2);
    let all_r = mk_c_forall(arena, 5, rty, o1);
    mk_lam_many(arena, &[(0, st_ty), (1, ts), (2, le), (3, ts), (4, lo)], all_r)
}

fn mk_allowed_trace_rhs(arena: &mut HolArena) -> TermId {
    let ts = arena.ty_var(0);
    let te = arena.ty_var(1);
    let to = arena.ty_var(2);
    let le = ty_list(arena, te);
    let lo = ty_list(arena, to);
    let st_ty = ty_spec_step(arena, ts, te, to);

    let vinit = arena.mk_fvar(0, ts);
    let vstep = arena.mk_fvar(1, st_ty);
    let vtr = arena.mk_fvar(2, le);
    let vouts = arena.mk_fvar(3, lo);
    let vsend = arena.mk_fvar(4, ts);

    let st = mk_spec_trace(arena, ts, te, to, vstep, vinit, vtr, vsend, vouts);
    let ex = mk_c_exists(arena, 4, ts, st);
    mk_lam_many(arena, &[(0, ts), (1, st_ty), (2, le), (3, lo)], ex)
}

fn mk_impl_run_from_fold_parts(
    arena: &mut HolArena,
    tr_ty: TypeId,
    te_ty: TypeId,
    to_ty: TypeId,
    vstep: TermId,
) -> (TypeId, TermId, TermId) {
    let lo = ty_list(arena, to_ty);
    let res_ty = ty_pair(arena, tr_ty, lo);
    let acc_ty = arena.ty_fun(tr_ty, res_ty);

    let vr0 = arena.mk_fvar(10, tr_ty);
    let nil_o = mk_nil(arena, to_ty);
    let base_body = mk_pair(arena, tr_ty, lo, vr0, nil_o);
    let base_fn = mk_lam(arena, 10, tr_ty, base_body);

    let ve = arena.mk_fvar(11, te_ty);
    let vrest = arena.mk_fvar(12, acc_ty);
    let vr1 = arena.mk_fvar(13, tr_ty);
    let step_res = mk_app2(arena, vstep, vr1, ve);
    let next_r = mk_fst(arena, tr_ty, to_ty, step_res);
    let out_o = mk_snd(arena, tr_ty, to_ty, step_res);
    let rest_res = arena.mk_app(vrest, next_r);
    let fin_r = mk_fst(arena, tr_ty, lo, rest_res);
    let rest_os = mk_snd(arena, tr_ty, lo, rest_res);
    let all_os = mk_cons(arena, to_ty, out_o, rest_os);
    let step_body = mk_pair(arena, tr_ty, lo, fin_r, all_os);
    let step_fn = mk_lam_many(arena, &[(11, te_ty), (12, acc_ty), (13, tr_ty)], step_body);
    (acc_ty, base_fn, step_fn)
}

fn mk_impl_run_from_rhs(arena: &mut HolArena) -> TermId {
    let tr = arena.ty_var(0);
    let te = arena.ty_var(1);
    let to = arena.ty_var(2);
    let le = ty_list(arena, te);
    let imp_ty = ty_impl_step(arena, tr, te, to);

    let vstep = arena.mk_fvar(0, imp_ty);
    let vr = arena.mk_fvar(1, tr);
    let vtr = arena.mk_fvar(2, le);

    let (acc_ty, base_fn, step_fn) = mk_impl_run_from_fold_parts(arena, tr, te, to, vstep);
    let folded = mk_list_fold(arena, te, acc_ty, base_fn, step_fn, vtr);
    let body = arena.mk_app(folded, vr);
    mk_lam_many(arena, &[(0, imp_ty), (1, tr), (2, le)], body)
}

fn mk_impl_run_rhs(arena: &mut HolArena) -> TermId {
    let tr = arena.ty_var(0);
    let te = arena.ty_var(1);
    let to = arena.ty_var(2);
    let le = ty_list(arena, te);
    let imp_ty = ty_impl_step(arena, tr, te, to);

    let vinit = arena.mk_fvar(0, tr);
    let vstep = arena.mk_fvar(1, imp_ty);
    let vtr = arena.mk_fvar(2, le);
    let body = mk_impl_run_from(arena, tr, te, to, vstep, vinit, vtr);
    mk_lam_many(arena, &[(0, tr), (1, imp_ty), (2, le)], body)
}

fn mk_run_with_migration_rhs(arena: &mut HolArena) -> TermId {
    let tr1 = arena.ty_var(0);
    let tr2 = arena.ty_var(1);
    let te = arena.ty_var(2);
    let to = arena.ty_var(3);
    let le = ty_list(arena, te);
    let lo = ty_list(arena, to);
    let s1_ty = ty_impl_step(arena, tr1, te, to);
    let s2_ty = ty_impl_step(arena, tr2, te, to);
    let mig_ty = arena.ty_fun(tr1, tr2);

    let vi1 = arena.mk_fvar(0, tr1);
    let vs1 = arena.mk_fvar(1, s1_ty);
    let vs2 = arena.mk_fvar(2, s2_ty);
    let vmig = arena.mk_fvar(3, mig_ty);
    let vtr1 = arena.mk_fvar(4, le);
    let vtr2 = arena.mk_fvar(5, le);

    let mid = mk_impl_run(arena, tr1, te, to, vi1, vs1, vtr1);
    let mid_r = mk_fst(arena, tr1, lo, mid);
    let mid_os = mk_snd(arena, tr1, lo, mid);
    let mig_r = arena.mk_app(vmig, mid_r);
    let tail = mk_impl_run_from(arena, tr2, te, to, vs2, mig_r, vtr2);
    let tail_r = mk_fst(arena, tr2, lo, tail);
    let tail_os = mk_snd(arena, tr2, lo, tail);
    let outs = mk_append(arena, to, mid_os, tail_os);
    let body = mk_pair(arena, tr2, lo, tail_r, outs);
    mk_lam_many(
        arena,
        &[(0, tr1), (1, s1_ty), (2, s2_ty), (3, mig_ty), (4, le), (5, le)],
        body,
    )
}

fn mk_forward_sim_rhs(arena: &mut HolArena) -> TermId {
    let ts = arena.ty_var(0);
    let tr = arena.ty_var(1);
    let te = arena.ty_var(2);
    let to = arena.ty_var(3);
    let s_ty = ty_spec_step(arena, ts, te, to);
    let i_ty = ty_impl_step(arena, tr, te, to);
    let abs_ty = arena.ty_fun(tr, ts);

    let vsi = arena.mk_fvar(0, ts);
    let vss = arena.mk_fvar(1, s_ty);
    let vii = arena.mk_fvar(2, tr);
    let vis = arena.mk_fvar(3, i_ty);
    let vabs = arena.mk_fvar(4, abs_ty);
    let vr = arena.mk_fvar(5, tr);
    let ve = arena.mk_fvar(6, te);

    let abs_ii = arena.mk_app(vabs, vii);
    let init_eq = arena.mk_eq_typed(ts, abs_ii, vsi);
    let abs_r = arena.mk_app(vabs, vr);
    let step_re = mk_app2(arena, vis, vr, ve);
    let next_r = mk_fst(arena, tr, to, step_re);
    let abs_next = arena.mk_app(vabs, next_r);
    let out_o = mk_snd(arena, tr, to, step_re);
    let st_ok = mk_app_many(arena, vss, &[abs_r, ve, abs_next, out_o]);
    let step_sim = mk_forall_many(arena, &[(5, tr), (6, te)], st_ok);
    let body = mk_c_and(arena, init_eq, step_sim);
    mk_lam_many(arena, &[(0, ts), (1, s_ty), (2, tr), (3, i_ty), (4, abs_ty)], body)
}

fn mk_rel_forward_sim_rhs(arena: &mut HolArena) -> TermId {
    let ta = arena.ty_var(0);
    let tc = arena.ty_var(1);
    let te = arena.ty_var(2);
    let to = arena.ty_var(3);
    let b = arena.ty_bool();
    let sa_ty = ty_impl_step(arena, ta, te, to);
    let sc_ty = ty_impl_step(arena, tc, te, to);
    let rel_ty = {
        let cb = arena.ty_fun(tc, b);
        arena.ty_fun(ta, cb)
    };

    let via = arena.mk_fvar(0, ta);
    let vsa = arena.mk_fvar(1, sa_ty);
    let vic = arena.mk_fvar(2, tc);
    let vsc = arena.mk_fvar(3, sc_ty);
    let vrel = arena.mk_fvar(4, rel_ty);
    let va = arena.mk_fvar(5, ta);
    let vc = arena.mk_fvar(6, tc);
    let ve = arena.mk_fvar(7, te);

    let r_init = mk_app2(arena, vrel, via, vic);
    let r_ac = mk_app2(arena, vrel, va, vc);
    let step_a = mk_app2(arena, vsa, va, ve);
    let step_c = mk_app2(arena, vsc, vc, ve);
    let next_a = mk_fst(arena, ta, to, step_a);
    let next_c = mk_fst(arena, tc, to, step_c);
    let obs_a = mk_snd(arena, ta, to, step_a);
    let obs_c = mk_snd(arena, tc, to, step_c);
    let r_next = mk_app2(arena, vrel, next_a, next_c);
    let obs_eq = arena.mk_eq_typed(to, obs_a, obs_c);
    let post = mk_c_and(arena, r_next, obs_eq);
    let imp = mk_c_imp(arena, r_ac, post);
    let all_st = mk_forall_many(arena, &[(5, ta), (6, tc), (7, te)], imp);
    let body = mk_c_and(arena, r_init, all_st);
    mk_lam_many(arena, &[(0, ta), (1, sa_ty), (2, tc), (3, sc_ty), (4, rel_ty)], body)
}

fn mk_spec_trace_unf_schema(a: &mut HolArena) -> TermId {
    let ts = a.ty_var(0);
    let te = a.ty_var(1);
    let to = a.ty_var(2);
    let b = a.ty_bool();
    let le = ty_list(a, te);
    let lo = ty_list(a, to);
    let st_ty = ty_spec_step(a, ts, te, to);
    let rty = {
        let p4 = a.ty_fun(lo, b);
        let p3 = a.ty_fun(ts, p4);
        let p2 = a.ty_fun(le, p3);
        a.ty_fun(ts, p2)
    };
    let vstep = a.mk_fvar(0, st_ty);
    let vs0 = a.mk_fvar(1, ts);
    let vtr = a.mk_fvar(2, le);
    let vsend = a.mk_fvar(3, ts);
    let vouts = a.mk_fvar(4, lo);
    let vr = a.mk_fvar(5, rty);
    let vs = a.mk_fvar(6, ts);
    let vs1 = a.mk_fvar(7, ts);
    let vs2 = a.mk_fvar(8, ts);
    let ve = a.mk_fvar(9, te);
    let vo = a.mk_fvar(10, to);
    let ves = a.mk_fvar(11, le);
    let vos = a.mk_fvar(12, lo);

    let lhs = mk_spec_trace(a, ts, te, to, vstep, vs0, vtr, vsend, vouts);
    let nil_e = mk_nil(a, te);
    let nil_o = mk_nil(a, to);
    let base_body = mk_app_many(a, vr, &[vs, nil_e, vs, nil_o]);
    let base_all = mk_c_forall(a, 6, ts, base_body);
    let h_step = mk_app_many(a, vstep, &[vs, ve, vs1, vo]);
    let h_rest = mk_app_many(a, vr, &[vs1, ves, vs2, vos]);
    let c_e = mk_cons(a, te, ve, ves);
    let c_o = mk_cons(a, to, vo, vos);
    let r_cons = mk_app_many(a, vr, &[vs, c_e, vs2, c_o]);
    let i2 = mk_c_imp(a, h_rest, r_cons);
    let i1 = mk_c_imp(a, h_step, i2);
    let step_all = mk_forall_many(
        a,
        &[(6, ts), (7, ts), (8, ts), (9, te), (10, to), (11, le), (12, lo)],
        i1,
    );
    let goal = mk_app_many(a, vr, &[vs0, vtr, vsend, vouts]);
    let o2 = mk_c_imp(a, step_all, goal);
    let o1 = mk_c_imp(a, base_all, o2);
    let rhs = mk_c_forall(a, 5, rty, o1);
    a.mk_eq_typed(b, lhs, rhs)
}

fn mk_spec_trace_cons_schema(a: &mut HolArena) -> TermId {
    let ts = a.ty_var(0);
    let te = a.ty_var(1);
    let to = a.ty_var(2);
    let le = ty_list(a, te);
    let lo = ty_list(a, to);
    let st_ty = ty_spec_step(a, ts, te, to);
    let vstep = a.mk_fvar(0, st_ty);
    let ps = a.mk_fvar(1, ts);
    let ps1 = a.mk_fvar(2, ts);
    let ps2 = a.mk_fvar(3, ts);
    let pe = a.mk_fvar(4, te);
    let po = a.mk_fvar(5, to);
    let pes = a.mk_fvar(6, le);
    let pos = a.mk_fvar(7, lo);
    let h1 = mk_app_many(a, vstep, &[ps, pe, ps1, po]);
    let h2 = mk_spec_trace(a, ts, te, to, vstep, ps1, pes, ps2, pos);
    let ce = mk_cons(a, te, pe, pes);
    let co = mk_cons(a, to, po, pos);
    let g = mk_spec_trace(a, ts, te, to, vstep, ps, ce, ps2, co);
    let i2 = mk_c_imp(a, h2, g);
    mk_c_imp(a, h1, i2)
}

fn mk_rel_obs_run_from_schema(a: &mut HolArena) -> TermId {
    let ta = a.ty_var(0);
    let tc = a.ty_var(1);
    let te = a.ty_var(2);
    let to = a.ty_var(3);
    let b = a.ty_bool();
    let le = ty_list(a, te);
    let lo = ty_list(a, to);
    let sa_ty = ty_impl_step(a, ta, te, to);
    let sc_ty = ty_impl_step(a, tc, te, to);
    let cb = a.ty_fun(tc, b);
    let rel_ty = a.ty_fun(ta, cb);
    let vsa = a.mk_fvar(0, sa_ty);
    let vsc = a.mk_fvar(1, sc_ty);
    let vrel = a.mk_fvar(2, rel_ty);
    let ka = a.mk_fvar(10, ta);
    let kc = a.mk_fvar(11, tc);
    let ke = a.mk_fvar(12, te);
    let r_ac = mk_app2(a, vrel, ka, kc);
    let s_a = mk_app2(a, vsa, ka, ke);
    let s_c = mk_app2(a, vsc, kc, ke);
    let na = mk_fst(a, ta, to, s_a);
    let nc = mk_fst(a, tc, to, s_c);
    let oa = mk_snd(a, ta, to, s_a);
    let oc = mk_snd(a, tc, to, s_c);
    let r_n = mk_app2(a, vrel, na, nc);
    let oe = a.mk_eq_typed(to, oa, oc);
    let post = mk_c_and(a, r_n, oe);
    let imp_st = mk_c_imp(a, r_ac, post);
    let h_step = mk_forall_many(a, &[(10, ta), (11, tc), (12, te)], imp_st);

    let vtr = a.mk_fvar(3, le);
    let va = a.mk_fvar(4, ta);
    let vc = a.mk_fvar(5, tc);
    let r_45 = mk_app2(a, vrel, va, vc);
    let rf_a = mk_impl_run_from(a, ta, te, to, vsa, va, vtr);
    let rf_c = mk_impl_run_from(a, tc, te, to, vsc, vc, vtr);
    let osa = mk_snd(a, ta, lo, rf_a);
    let osc = mk_snd(a, tc, lo, rf_c);
    let eq = a.mk_eq_typed(lo, osa, osc);
    let imp_g = mk_c_imp(a, r_45, eq);
    let goal = mk_forall_many(a, &[(3, le), (4, ta), (5, tc)], imp_g);
    mk_c_imp(a, h_step, goal)
}

// ============================================================================
// Admitting Generic Simulation & Migration Theory (`admit_simulation`)
// ============================================================================

pub fn admit_simulation(core: &mut Core) -> Result<SimulationHashes, CoreError> {
    let nl = admit_nat_list(core)?;
    let l = nl.logic;
    let z = [0u8; 32];
    let mut sh = SimulationHashes {
        nat_list: nl,
        spec_trace_def: z,
        spec_trace_unfold: z,
        allowed_trace_def: z,
        allowed_trace_unfold: z,
        impl_run_from_def: z,
        impl_run_from_unfold: z,
        impl_run_def: z,
        impl_run_unfold: z,
        run_with_migration_def: z,
        run_with_migration_unfold: z,
        forward_sim_def: z,
        forward_sim_unfold: z,
        rel_forward_sim_def: z,
        rel_forward_sim_unfold: z,
        spec_trace_nil: z,
        spec_trace_cons: z,
        spec_trace_cons_inv: z,
        spec_trace_append: z,
        spec_trace_preserves_inv: z,
        impl_run_from_nil: z,
        impl_run_from_cons: z,
        impl_run_from_append: z,
        forward_simulation_run_from: z,
        forward_simulation_trace_refines_state: z,
        forward_simulation_trace_refines: z,
        live_migration_trace_refines_state: z,
        live_migration_trace_refines: z,
        rel_forward_sim_run_from_obs_eq: z,
        rel_forward_sim_obs_eq: z,
        det_live_migration_obs_eq: z,
        choose_bool_step_def: z,
        choose_bool_step_unfold: z,
        always_false_step_def: z,
        always_true_step_def: z,
        underspec_choose_allows_distinct_refinements: z,
    };

    // ---- 1. Definitions & Unfold Equations ----
    sh.spec_trace_def =
        admit_or_reuse_def_const(core, C_SPEC_TRACE, 3, register_simulation_sigs, mk_spec_trace_rhs)?;
    sh.spec_trace_unfold = admit_unfold_eq(
        core,
        C_SPEC_TRACE,
        3,
        sh.spec_trace_def,
        |a| {
            let ts = a.ty_var(0);
            let te = a.ty_var(1);
            let to = a.ty_var(2);
            let st_ty = ty_spec_step(a, ts, te, to);
            let le = ty_list(a, te);
            let lo = ty_list(a, to);
            vec![st_ty, ts, le, ts, lo]
        },
        register_simulation_sigs,
        mk_spec_trace_rhs,
    )?;

    sh.allowed_trace_def = admit_or_reuse_def_const(
        core,
        C_ALLOWED_TRACE,
        3,
        register_simulation_sigs,
        mk_allowed_trace_rhs,
    )?;
    sh.allowed_trace_unfold = admit_unfold_eq(
        core,
        C_ALLOWED_TRACE,
        3,
        sh.allowed_trace_def,
        |a| {
            let ts = a.ty_var(0);
            let te = a.ty_var(1);
            let to = a.ty_var(2);
            let st_ty = ty_spec_step(a, ts, te, to);
            let le = ty_list(a, te);
            let lo = ty_list(a, to);
            vec![ts, st_ty, le, lo]
        },
        register_simulation_sigs,
        mk_allowed_trace_rhs,
    )?;

    sh.impl_run_from_def = admit_or_reuse_def_const(
        core,
        C_IMPL_RUN_FROM,
        3,
        register_simulation_sigs,
        mk_impl_run_from_rhs,
    )?;
    sh.impl_run_from_unfold = admit_unfold_eq(
        core,
        C_IMPL_RUN_FROM,
        3,
        sh.impl_run_from_def,
        |a| {
            let tr = a.ty_var(0);
            let te = a.ty_var(1);
            let to = a.ty_var(2);
            let imp_ty = ty_impl_step(a, tr, te, to);
            let le = ty_list(a, te);
            vec![imp_ty, tr, le]
        },
        register_simulation_sigs,
        mk_impl_run_from_rhs,
    )?;

    sh.impl_run_def =
        admit_or_reuse_def_const(core, C_IMPL_RUN, 3, register_simulation_sigs, mk_impl_run_rhs)?;
    sh.impl_run_unfold = admit_unfold_eq(
        core,
        C_IMPL_RUN,
        3,
        sh.impl_run_def,
        |a| {
            let tr = a.ty_var(0);
            let te = a.ty_var(1);
            let to = a.ty_var(2);
            let imp_ty = ty_impl_step(a, tr, te, to);
            let le = ty_list(a, te);
            vec![tr, imp_ty, le]
        },
        register_simulation_sigs,
        mk_impl_run_rhs,
    )?;

    sh.run_with_migration_def = admit_or_reuse_def_const(
        core,
        C_RUN_WITH_MIGRATION,
        4,
        register_simulation_sigs,
        mk_run_with_migration_rhs,
    )?;
    sh.run_with_migration_unfold = admit_unfold_eq(
        core,
        C_RUN_WITH_MIGRATION,
        4,
        sh.run_with_migration_def,
        |a| {
            let tr1 = a.ty_var(0);
            let tr2 = a.ty_var(1);
            let te = a.ty_var(2);
            let to = a.ty_var(3);
            let s1_ty = ty_impl_step(a, tr1, te, to);
            let s2_ty = ty_impl_step(a, tr2, te, to);
            let mig_ty = a.ty_fun(tr1, tr2);
            let le = ty_list(a, te);
            vec![tr1, s1_ty, s2_ty, mig_ty, le, le]
        },
        register_simulation_sigs,
        mk_run_with_migration_rhs,
    )?;

    sh.forward_sim_def = admit_or_reuse_def_const(
        core,
        C_FORWARD_SIM,
        4,
        register_simulation_sigs,
        mk_forward_sim_rhs,
    )?;
    sh.forward_sim_unfold = admit_unfold_eq(
        core,
        C_FORWARD_SIM,
        4,
        sh.forward_sim_def,
        |a| {
            let ts = a.ty_var(0);
            let tr = a.ty_var(1);
            let te = a.ty_var(2);
            let to = a.ty_var(3);
            let s_ty = ty_spec_step(a, ts, te, to);
            let i_ty = ty_impl_step(a, tr, te, to);
            let abs_ty = a.ty_fun(tr, ts);
            vec![ts, s_ty, tr, i_ty, abs_ty]
        },
        register_simulation_sigs,
        mk_forward_sim_rhs,
    )?;

    sh.rel_forward_sim_def = admit_or_reuse_def_const(
        core,
        C_REL_FORWARD_SIM,
        4,
        register_simulation_sigs,
        mk_rel_forward_sim_rhs,
    )?;
    sh.rel_forward_sim_unfold = admit_unfold_eq(
        core,
        C_REL_FORWARD_SIM,
        4,
        sh.rel_forward_sim_def,
        |a| {
            let ta = a.ty_var(0);
            let tc = a.ty_var(1);
            let te = a.ty_var(2);
            let to = a.ty_var(3);
            let b = a.ty_bool();
            let sa_ty = ty_impl_step(a, ta, te, to);
            let sc_ty = ty_impl_step(a, tc, te, to);
            let cb = a.ty_fun(tc, b);
            let rel_ty = a.ty_fun(ta, cb);
            vec![ta, sa_ty, tc, sc_ty, rel_ty]
        },
        register_simulation_sigs,
        mk_rel_forward_sim_rhs,
    )?;

    // ---- 2. SpecTrace Constructors, Inversion, Append, PreservesInv ----
    sh.spec_trace_nil = {
        let mut a = TheoryArena::new();
        register_simulation_sigs(&mut a);
        let ts = a.ty_var(0);
        let te = a.ty_var(1);
        let to = a.ty_var(2);
        let b = a.ty_bool();
        let le = ty_list(&mut a, te);
        let lo = ty_list(&mut a, to);
        let st_ty = ty_spec_step(&mut a, ts, te, to);
        let rty = {
            let p4 = a.ty_fun(lo, b);
            let p3 = a.ty_fun(ts, p4);
            let p2 = a.ty_fun(le, p3);
            a.ty_fun(ts, p2)
        };
        let vstep = a.mk_fvar(0, st_ty);
        let vs0 = a.mk_fvar(1, ts);
        let vr = a.mk_fvar(5, rty);
        let vs = a.mk_fvar(6, ts);
        let vs1 = a.mk_fvar(7, ts);
        let vs2 = a.mk_fvar(8, ts);
        let ve = a.mk_fvar(9, te);
        let vo = a.mk_fvar(10, to);
        let ves = a.mk_fvar(11, le);
        let vos = a.mk_fvar(12, lo);
        let nil_e = mk_nil(&mut a, te);
        let nil_o = mk_nil(&mut a, to);
        let base_body = mk_app_many(&mut a, vr, &[vs, nil_e, vs, nil_o]);
        let base_all = mk_c_forall(&mut a, 6, ts, base_body);
        let h_step = mk_app_many(&mut a, vstep, &[vs, ve, vs1, vo]);
        let h_rest = mk_app_many(&mut a, vr, &[vs1, ves, vs2, vos]);
        let c_e = mk_cons(&mut a, te, ve, ves);
        let c_o = mk_cons(&mut a, to, vo, vos);
        let r_cons = mk_app_many(&mut a, vr, &[vs, c_e, vs2, c_o]);
        let i2 = mk_c_imp(&mut a, h_rest, r_cons);
        let i1 = mk_c_imp(&mut a, h_step, i2);
        let step_all = mk_forall_many(
            &mut a,
            &[(6, ts), (7, ts), (8, ts), (9, te), (10, to), (11, le), (12, lo)],
            i1,
        );
        let unf_schema = mk_spec_trace_unf_schema(&mut a);

        let mut tp = TheoryProof::new(&mut a);
        let a_base = tp.assume(base_all);
        let goal = tp.forall_elim(&l, a_base, vs0);
        let d = tp.disch_many(&l, &[base_all, step_all], goal);
        let all_r = tp.forall_intro(&l, 5, rty, d);
        let unf_r = tp.ref_thm_concl(sh.spec_trace_unfold, unf_schema);
        let unf = tp.inst_term(
            unf_r,
            vec![(0, st_ty, vstep), (1, ts, vs0), (2, le, nil_e), (3, ts, vs0), (4, lo, nil_o)],
        );
        let _ = tp.eq_mp_rev(unf, all_r);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    sh.spec_trace_cons = {
        let mut a = TheoryArena::new();
        register_simulation_sigs(&mut a);
        let ts = a.ty_var(0);
        let te = a.ty_var(1);
        let to = a.ty_var(2);
        let b = a.ty_bool();
        let le = ty_list(&mut a, te);
        let lo = ty_list(&mut a, to);
        let st_ty = ty_spec_step(&mut a, ts, te, to);
        let rty = {
            let p4 = a.ty_fun(lo, b);
            let p3 = a.ty_fun(ts, p4);
            let p2 = a.ty_fun(le, p3);
            a.ty_fun(ts, p2)
        };
        let vstep = a.mk_fvar(0, st_ty);
        let vs = a.mk_fvar(1, ts);
        let vs1 = a.mk_fvar(2, ts);
        let vs2 = a.mk_fvar(3, ts);
        let ve = a.mk_fvar(4, te);
        let vo = a.mk_fvar(5, to);
        let ves = a.mk_fvar(6, le);
        let vos = a.mk_fvar(7, lo);

        let vr = a.mk_fvar(10, rty);
        let ks = a.mk_fvar(11, ts);
        let ks1 = a.mk_fvar(12, ts);
        let ks2 = a.mk_fvar(13, ts);
        let ke = a.mk_fvar(14, te);
        let ko = a.mk_fvar(15, to);
        let kes = a.mk_fvar(16, le);
        let kos = a.mk_fvar(17, lo);

        let nil_e = mk_nil(&mut a, te);
        let nil_o = mk_nil(&mut a, to);
        let base_body = mk_app_many(&mut a, vr, &[ks, nil_e, ks, nil_o]);
        let base_all = mk_c_forall(&mut a, 11, ts, base_body);
        let h_st = mk_app_many(&mut a, vstep, &[ks, ke, ks1, ko]);
        let h_re = mk_app_many(&mut a, vr, &[ks1, kes, ks2, kos]);
        let kc_e = mk_cons(&mut a, te, ke, kes);
        let kc_o = mk_cons(&mut a, to, ko, kos);
        let kr_c = mk_app_many(&mut a, vr, &[ks, kc_e, ks2, kc_o]);
        let ki2 = mk_c_imp(&mut a, h_re, kr_c);
        let ki1 = mk_c_imp(&mut a, h_st, ki2);
        let step_all = mk_forall_many(
            &mut a,
            &[(11, ts), (12, ts), (13, ts), (14, te), (15, to), (16, le), (17, lo)],
            ki1,
        );

        let hyp1 = mk_app_many(&mut a, vstep, &[vs, ve, vs1, vo]);
        let hyp2 = mk_spec_trace(&mut a, ts, te, to, vstep, vs1, ves, vs2, vos);
        let c_e = mk_cons(&mut a, te, ve, ves);
        let c_o = mk_cons(&mut a, to, vo, vos);
        let unf_schema = mk_spec_trace_unf_schema(&mut a);

        let mut tp = TheoryProof::new(&mut a);
        let unf_r = tp.ref_thm_concl(sh.spec_trace_unfold, unf_schema);
        let unf_rest = tp.inst_term(
            unf_r,
            vec![(0, st_ty, vstep), (1, ts, vs1), (2, le, ves), (3, ts, vs2), (4, lo, vos)],
        );
        let unf_goal = tp.inst_term(
            unf_r,
            vec![(0, st_ty, vstep), (1, ts, vs), (2, le, c_e), (3, ts, vs2), (4, lo, c_o)],
        );

        let a_h1 = tp.assume(hyp1);
        let a_h2 = tp.assume(hyp2);
        let all_r_rest = tp.eq_mp(unf_rest, a_h2);
        let inst_r = tp.forall_elim(&l, all_r_rest, vr);
        let a_base = tp.assume(base_all);
        let a_step = tp.assume(step_all);
        let r_rest = tp.mp_many(&l, inst_r, &[a_base, a_step]);

        let st_i = tp.forall_elim_many(&l, a_step, &[vs, vs1, vs2, ve, vo, ves, vos]);
        let r_goal = tp.mp_many(&l, st_i, &[a_h1, r_rest]);
        let d = tp.disch_many(&l, &[base_all, step_all], r_goal);
        let all_r = tp.forall_intro(&l, 10, rty, d);
        let st_cons = tp.eq_mp_rev(unf_goal, all_r);
        let _ = tp.disch_many(&l, &[hyp1, hyp2], st_cons);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    sh.spec_trace_cons_inv = {
        let mut a = TheoryArena::new();
        register_simulation_sigs(&mut a);
        let ts = a.ty_var(0);
        let te = a.ty_var(1);
        let to = a.ty_var(2);
        let le = ty_list(&mut a, te);
        let lo = ty_list(&mut a, to);
        let st_ty = ty_spec_step(&mut a, ts, te, to);

        let vstep = a.mk_fvar(0, st_ty);
        let vs = a.mk_fvar(1, ts);
        let ve = a.mk_fvar(2, te);
        let ves = a.mk_fvar(3, le);
        let vsend = a.mk_fvar(4, ts);
        let vo = a.mk_fvar(5, to);
        let vos = a.mk_fvar(6, lo);

        let ks0 = a.mk_fvar(10, ts);
        let ktr = a.mk_fvar(11, le);
        let ksend = a.mk_fvar(12, ts);
        let kouts = a.mk_fvar(13, lo);

        let ke1 = a.mk_fvar(14, te);
        let kes1 = a.mk_fvar(15, le);
        let ko1 = a.mk_fvar(16, to);
        let kos1 = a.mk_fvar(17, lo);
        let ks1 = a.mk_fvar(18, ts);

        let nil_e = mk_nil(&mut a, te);
        let nil_o = mk_nil(&mut a, to);
        let c_e = mk_cons(&mut a, te, ve, ves);
        let c_o = mk_cons(&mut a, to, vo, vos);
        let hyp = mk_spec_trace(&mut a, ts, te, to, vstep, vs, c_e, vsend, c_o);

        let dn1 = a.mk_eq_typed(le, ktr, nil_e);
        let dn2 = a.mk_eq_typed(lo, kouts, nil_o);
        let dn3 = a.mk_eq_typed(ts, ks0, ksend);
        let dn23 = mk_c_and(&mut a, dn2, dn3);
        let d_nil = mk_c_and(&mut a, dn1, dn23);

        let kc_e1 = mk_cons(&mut a, te, ke1, kes1);
        let kc_o1 = mk_cons(&mut a, to, ko1, kos1);
        let dc1 = a.mk_eq_typed(le, ktr, kc_e1);
        let dc2 = a.mk_eq_typed(lo, kouts, kc_o1);
        let dc3 = mk_app_many(&mut a, vstep, &[ks0, ke1, ks1, ko1]);
        let dc4 = mk_spec_trace(&mut a, ts, te, to, vstep, ks1, kes1, ksend, kos1);
        let dc34 = mk_c_and(&mut a, dc3, dc4);
        let dc234 = mk_c_and(&mut a, dc2, dc34);
        let dc_body = mk_c_and(&mut a, dc1, dc234);
        let d_cons = mk_exists_many(&mut a, &[(14, te), (15, le), (16, to), (17, lo), (18, ts)], dc_body);
        let r_body = mk_c_or(&mut a, d_nil, d_cons);
        let r_rel = mk_lam_many(&mut a, &[(10, ts), (11, le), (12, ts), (13, lo)], r_body);

        let unf_schema = mk_spec_trace_unf_schema(&mut a);
        let nil_schema = {
            let s0 = a.mk_fvar(1, ts);
            mk_spec_trace(&mut a, ts, te, to, vstep, s0, nil_e, s0, nil_o)
        };
        let cons_schema = mk_spec_trace_cons_schema(&mut a);

        let mut tp = TheoryProof::new(&mut a);
        let a_h = tp.assume(hyp);
        let unf_r = tp.ref_thm_concl(sh.spec_trace_unfold, unf_schema);
        let unf = tp.inst_term(
            unf_r,
            vec![(0, st_ty, vstep), (1, ts, vs), (2, le, c_e), (3, ts, vsend), (4, lo, c_o)],
        );
        let all_r_h = tp.eq_mp(unf, a_h);
        let inst_r = tp.forall_elim(&l, all_r_h, r_rel);

        let js = tp.arena_mut().mk_fvar(20, ts);
        let br_b = tp.beta_n(r_rel, &[js, nil_e, js, nil_o]);
        let (_, _, or_b) = tp.arena().dest_eq(br_b.concl).expect("or_b");
        let (_, dc_b) = dest_binop_const(tp.arena(), or_b, C_OR).expect("or_b_c");
        let r_ne = tp.refl(nil_e);
        let r_no = tp.refl(nil_o);
        let r_js = tp.refl(js);
        let c_no_js = tp.conj(&l, r_no, r_js);
        let b_conj = tp.conj(&l, r_ne, c_no_js);
        let b_or = tp.or_intro_l(&l, b_conj, dc_b);
        let r_base_js = tp.eq_mp_rev(br_b, b_or);
        let base_all = tp.forall_intro(&l, 20, ts, r_base_js);

        let ps = tp.arena_mut().mk_fvar(21, ts);
        let ps1 = tp.arena_mut().mk_fvar(22, ts);
        let ps2 = tp.arena_mut().mk_fvar(23, ts);
        let pe = tp.arena_mut().mk_fvar(24, te);
        let po = tp.arena_mut().mk_fvar(25, to);
        let pes = tp.arena_mut().mk_fvar(26, le);
        let pos = tp.arena_mut().mk_fvar(27, lo);
        let st_h_tm = mk_app_many(tp.arena_mut(), vstep, &[ps, pe, ps1, po]);
        let r_h_tm = mk_app_many(tp.arena_mut(), r_rel, &[ps1, pes, ps2, pos]);
        let a_sth = tp.assume(st_h_tm);
        let a_rh = tp.assume(r_h_tm);

        let br_rh = tp.beta_n(r_rel, &[ps1, pes, ps2, pos]);
        let or_rh = tp.eq_mp(br_rh, a_rh);
        let (dn_rh, dc_rh) = dest_binop_const(tp.arena(), or_rh.concl, C_OR).expect("or_rh");

        let st_c = tp.arena_mut().mk_const(C_SPEC_TRACE, vec![ts, te, to]);
        let st_step_c = tp.arena_mut().mk_app(st_c, vstep);

        // Case nil
        let a_dn_rh = tp.assume(dn_rh);
        let es_eq_n = tp.conj_l(&l, a_dn_rh);
        let rest_dn = tp.conj_r(&l, a_dn_rh);
        let os_eq_n = tp.conj_l(&l, rest_dn);
        let s1_eq_s2 = tp.conj_r(&l, rest_dn);
        let st_nil_r = tp.ref_thm_concl(sh.spec_trace_nil, nil_schema);
        let st_nil_s1 = tp.inst_term(st_nil_r, vec![(1, ts, ps1)]);
        let r_ps1 = tp.refl(ps1);
        let es_eq_n_s = tp.sym(es_eq_n);
        let os_eq_n_s = tp.sym(os_eq_n);
        let eq_dn = tp.app_many_eq(st_step_c, &[r_ps1, es_eq_n_s, s1_eq_s2, os_eq_n_s]);
        let st_from_dn = tp.eq_mp(eq_dn, st_nil_s1);
        let imp_dn_rh = tp.disch(&l, dn_rh, st_from_dn);

        // Case cons
        let a_dc_rh = tp.assume(dc_rh);
        let (_, q_e) = dest_quant_const(tp.arena(), dc_rh, C_EXISTS).expect("q_e");
        let b_e = tp.beta(q_e, ke1);
        let (_, _, ex_es_tm) = tp.arena().dest_eq(b_e.concl).expect("ex_es");
        let (_, q_es) = dest_quant_const(tp.arena(), ex_es_tm, C_EXISTS).expect("q_es");
        let b_es = tp.beta(q_es, kes1);
        let (_, _, ex_o_tm) = tp.arena().dest_eq(b_es.concl).expect("ex_o");
        let (_, q_o) = dest_quant_const(tp.arena(), ex_o_tm, C_EXISTS).expect("q_o");
        let b_o = tp.beta(q_o, ko1);
        let (_, _, ex_os_tm) = tp.arena().dest_eq(b_o.concl).expect("ex_os");
        let (_, q_os) = dest_quant_const(tp.arena(), ex_os_tm, C_EXISTS).expect("q_os");
        let b_os = tp.beta(q_os, kos1);
        let (_, _, ex_s1_tm) = tp.arena().dest_eq(b_os.concl).expect("ex_s1");
        let (_, q_s1) = dest_quant_const(tp.arena(), ex_s1_tm, C_EXISTS).expect("q_s1");
        let b_s1 = tp.beta(q_s1, ks1);
        let (_, _, body_rh_tm) = tp.arena().dest_eq(b_s1.concl).expect("body_rh");
        let a_brh = tp.assume(body_rh_tm);
        let es_eq_c = tp.conj_l(&l, a_brh);
        let r1 = tp.conj_r(&l, a_brh);
        let os_eq_c = tp.conj_l(&l, r1);
        let r2 = tp.conj_r(&l, r1);
        let h_st1 = tp.conj_l(&l, r2);
        let h_tr1 = tp.conj_r(&l, r2);
        let cons_r = tp.ref_thm_concl(sh.spec_trace_cons, cons_schema);
        let cons_i = tp.inst_term(
            cons_r,
            vec![
                (1, ts, ps1),
                (2, ts, ks1),
                (3, ts, ps2),
                (4, te, ke1),
                (5, to, ko1),
                (6, le, kes1),
                (7, lo, kos1),
            ],
        );
        let st_c1 = tp.mp_many(&l, cons_i, &[h_st1, h_tr1]);
        let r_ps2 = tp.refl(ps2);
        let es_eq_c_s = tp.sym(es_eq_c);
        let os_eq_c_s = tp.sym(os_eq_c);
        let eq_dc = tp.app_many_eq(st_step_c, &[r_ps1, es_eq_c_s, r_ps2, os_eq_c_s]);
        let st_from_brh = tp.eq_mp(eq_dc, st_c1);
        let a_ex_s1 = tp.assume(ex_s1_tm);
        let e_s1 = tp.exists_elim(&l, a_ex_s1, 18, ts, st_from_brh);
        let a_ex_os = tp.assume(ex_os_tm);
        let e_os = tp.exists_elim(&l, a_ex_os, 17, lo, e_s1);
        let a_ex_o = tp.assume(ex_o_tm);
        let e_o = tp.exists_elim(&l, a_ex_o, 16, to, e_os);
        let a_ex_es = tp.assume(ex_es_tm);
        let e_es = tp.exists_elim(&l, a_ex_es, 15, le, e_o);
        let st_from_dc = tp.exists_elim(&l, a_dc_rh, 14, te, e_es);
        let imp_dc_rh = tp.disch(&l, dc_rh, st_from_dc);

        let th_st_rest = tp.or_elim(&l, or_rh, imp_dn_rh, imp_dc_rh);

        let pc_e = mk_cons(tp.arena_mut(), te, pe, pes);
        let pc_o = mk_cons(tp.arena_mut(), to, po, pos);
        let br_step = tp.beta_n(r_rel, &[ps, pc_e, ps2, pc_o]);
        let (_, _, or_st) = tp.arena().dest_eq(br_step.concl).expect("or_st");
        let (dn_st, dc_st) = dest_binop_const(tp.arena(), or_st, C_OR).expect("or_st_p");
        let (_, qe_s) = dest_quant_const(tp.arena(), dc_st, C_EXISTS).expect("qe_s");
        let be_s = tp.beta(qe_s, pe);
        let (_, _, xt_es) = tp.arena().dest_eq(be_s.concl).expect("xt_es");
        let (_, qes_s) = dest_quant_const(tp.arena(), xt_es, C_EXISTS).expect("qes_s");
        let bes_s = tp.beta(qes_s, pes);
        let (_, _, xt_o) = tp.arena().dest_eq(bes_s.concl).expect("xt_o");
        let (_, qo_s) = dest_quant_const(tp.arena(), xt_o, C_EXISTS).expect("qo_s");
        let bo_s = tp.beta(qo_s, po);
        let (_, _, xt_os) = tp.arena().dest_eq(bo_s.concl).expect("xt_os");
        let (_, qos_s) = dest_quant_const(tp.arena(), xt_os, C_EXISTS).expect("qos_s");
        let bos_s = tp.beta(qos_s, pos);
        let (_, _, xt_s1) = tp.arena().dest_eq(bos_s.concl).expect("xt_s1");
        let (_, qs1_s) = dest_quant_const(tp.arena(), xt_s1, C_EXISTS).expect("qs1_s");
        let r_pce = tp.refl(pc_e);
        let r_pco = tp.refl(pc_o);
        let w_inner2 = tp.conj(&l, a_sth, th_st_rest);
        let w_inner1 = tp.conj(&l, r_pco, w_inner2);
        let w_c = tp.conj(&l, r_pce, w_inner1);
        let w5 = tp.exists_intro(&l, ts, qs1_s, ps1, w_c);
        let w4 = tp.exists_intro(&l, lo, qos_s, pos, w5);
        let w3 = tp.exists_intro(&l, to, qo_s, po, w4);
        let w2 = tp.exists_intro(&l, le, qes_s, pes, w3);
        let w1 = tp.exists_intro(&l, te, qe_s, pe, w2);
        let r_st_or = tp.or_intro_r(&l, dn_st, w1);
        let r_st_goal = tp.eq_mp_rev(br_step, r_st_or);
        let st_imp = tp.disch_many(&l, &[st_h_tm, r_h_tm], r_st_goal);
        let step_all = tp.forall_intro_many(
            &l,
            &[(21, ts), (22, ts), (23, ts), (24, te), (25, to), (26, le), (27, lo)],
            st_imp,
        );

        let r_fin = tp.mp_many(&l, inst_r, &[base_all, step_all]);
        let br_fin = tp.beta_n(r_rel, &[vs, c_e, vsend, c_o]);
        let or_fin = tp.eq_mp(br_fin, r_fin);
        let (dn_fin, dc_fin) = dest_binop_const(tp.arena(), or_fin.concl, C_OR).expect("or_fin");

        let vg_s1 = tp.arena_mut().mk_fvar(30, ts);
        let g_st = mk_app_many(tp.arena_mut(), vstep, &[vs, ve, vg_s1, vo]);
        let g_tr = mk_spec_trace(tp.arena_mut(), ts, te, to, vstep, vg_s1, ves, vsend, vos);
        let g_body = mk_c_and(tp.arena_mut(), g_st, g_tr);
        let g_pred = mk_lam(tp.arena_mut(), 30, ts, g_body);
        let goal = mk_c_exists_pred(tp.arena_mut(), ts, g_pred);

        let a_dn_fin = tp.assume(dn_fin);
        let ce_eq_n = tp.conj_l(&l, a_dn_fin);
        let neq_ce = list_cons_neq_nil_step(&mut tp, &nl, te, ve, ves);
        let f_fin = tp.not_elim(&l, neq_ce, ce_eq_n);
        let fe_fin = tp.false_elim(&l, f_fin, goal);
        let imp_l = tp.disch(&l, dn_fin, fe_fin);

        let a_dc_fin = tp.assume(dc_fin);
        let (_, fe_q) = dest_quant_const(tp.arena(), dc_fin, C_EXISTS).expect("fe_q");
        let bfe = tp.beta(fe_q, ke1);
        let (_, _, f_ex_es) = tp.arena().dest_eq(bfe.concl).expect("f_ex_es");
        let (_, fes_q) = dest_quant_const(tp.arena(), f_ex_es, C_EXISTS).expect("fes_q");
        let bfes = tp.beta(fes_q, kes1);
        let (_, _, f_ex_o) = tp.arena().dest_eq(bfes.concl).expect("f_ex_o");
        let (_, fo_q) = dest_quant_const(tp.arena(), f_ex_o, C_EXISTS).expect("fo_q");
        let bfo = tp.beta(fo_q, ko1);
        let (_, _, f_ex_os) = tp.arena().dest_eq(bfo.concl).expect("f_ex_os");
        let (_, fos_q) = dest_quant_const(tp.arena(), f_ex_os, C_EXISTS).expect("fos_q");
        let bfos = tp.beta(fos_q, kos1);
        let (_, _, f_ex_s1) = tp.arena().dest_eq(bfos.concl).expect("f_ex_s1");
        let (_, fs1_q) = dest_quant_const(tp.arena(), f_ex_s1, C_EXISTS).expect("fs1_q");
        let bfs1 = tp.beta(fs1_q, ks1);
        let (_, _, f_body_tm) = tp.arena().dest_eq(bfs1.concl).expect("f_body");
        let a_fb = tp.assume(f_body_tm);
        let ce_eq = tp.conj_l(&l, a_fb);
        let fr1 = tp.conj_r(&l, a_fb);
        let co_eq = tp.conj_l(&l, fr1);
        let fr2 = tp.conj_r(&l, fr1);
        let f_st = tp.conj_l(&l, fr2);
        let f_tr = tp.conj_r(&l, fr2);

        let e_es_eq = list_cons_inj_step(&mut tp, &nl, te, ce_eq);
        let e_eq = tp.conj_l(&l, e_es_eq);
        let es_eq = tp.conj_r(&l, e_es_eq);
        let o_os_eq = list_cons_inj_step(&mut tp, &nl, to, co_eq);
        let o_eq = tp.conj_l(&l, o_os_eq);
        let os_eq = tp.conj_r(&l, o_os_eq);

        let r_vs = tp.refl(vs);
        let r_ks1 = tp.refl(ks1);
        let r_vsend = tp.refl(vsend);
        let e_eq_s = tp.sym(e_eq);
        let es_eq_s = tp.sym(es_eq);
        let o_eq_s = tp.sym(o_eq);
        let os_eq_s = tp.sym(os_eq);
        let st_eq = tp.app_many_eq(vstep, &[r_vs, e_eq_s, r_ks1, o_eq_s]);
        let g_st_th = tp.eq_mp(st_eq, f_st);
        let tr_eq = tp.app_many_eq(st_step_c, &[r_ks1, es_eq_s, r_vsend, os_eq_s]);
        let g_tr_th = tp.eq_mp(tr_eq, f_tr);

        let g_conj = tp.conj(&l, g_st_th, g_tr_th);
        let g_inner = tp.exists_intro(&l, ts, g_pred, ks1, g_conj);
        let a_f_s1 = tp.assume(f_ex_s1);
        let g_5 = tp.exists_elim(&l, a_f_s1, 18, ts, g_inner);
        let a_f_os = tp.assume(f_ex_os);
        let g_4 = tp.exists_elim(&l, a_f_os, 17, lo, g_5);
        let a_f_o = tp.assume(f_ex_o);
        let g_3 = tp.exists_elim(&l, a_f_o, 16, to, g_4);
        let a_f_es = tp.assume(f_ex_es);
        let g_2 = tp.exists_elim(&l, a_f_es, 15, le, g_3);
        let g_1 = tp.exists_elim(&l, a_dc_fin, 14, te, g_2);
        let imp_r = tp.disch(&l, dc_fin, g_1);

        let th_goal = tp.or_elim(&l, or_fin, imp_l, imp_r);
        let _ = tp.disch(&l, hyp, th_goal);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    sh.spec_trace_append = {
        let mut a = TheoryArena::new();
        register_simulation_sigs(&mut a);
        let ts = a.ty_var(0);
        let te = a.ty_var(1);
        let to = a.ty_var(2);
        let le = ty_list(&mut a, te);
        let lo = ty_list(&mut a, to);
        let st_ty = ty_spec_step(&mut a, ts, te, to);

        let vstep = a.mk_fvar(0, st_ty);
        let vs0 = a.mk_fvar(1, ts);
        let vs1 = a.mk_fvar(2, ts);
        let vs2 = a.mk_fvar(3, ts);
        let vtr1 = a.mk_fvar(4, le);
        let vtr2 = a.mk_fvar(5, le);
        let vouts1 = a.mk_fvar(6, lo);
        let vouts2 = a.mk_fvar(7, lo);

        let hyp1 = mk_spec_trace(&mut a, ts, te, to, vstep, vs0, vtr1, vs1, vouts1);
        let hyp2 = mk_spec_trace(&mut a, ts, te, to, vstep, vs1, vtr2, vs2, vouts2);

        let ka0 = a.mk_fvar(10, ts);
        let ktr1 = a.mk_fvar(11, le);
        let ka1 = a.mk_fvar(12, ts);
        let kouts1 = a.mk_fvar(13, lo);
        let ks2 = a.mk_fvar(14, ts);
        let ktr2 = a.mk_fvar(15, le);
        let kouts2 = a.mk_fvar(16, lo);

        let r_h2 = mk_spec_trace(&mut a, ts, te, to, vstep, ka1, ktr2, ks2, kouts2);
        let app_tr = mk_append(&mut a, te, ktr1, ktr2);
        let app_os = mk_append(&mut a, to, kouts1, kouts2);
        let r_g = mk_spec_trace(&mut a, ts, te, to, vstep, ka0, app_tr, ks2, app_os);
        let imp_r = mk_c_imp(&mut a, r_h2, r_g);
        let r_body = mk_forall_many(&mut a, &[(14, ts), (15, le), (16, lo)], imp_r);
        let r_rel = mk_lam_many(&mut a, &[(10, ts), (11, le), (12, ts), (13, lo)], r_body);

        let unf_schema = mk_spec_trace_unf_schema(&mut a);
        let cons_schema = mk_spec_trace_cons_schema(&mut a);

        let mut tp = TheoryProof::new(&mut a);
        let a_h1 = tp.assume(hyp1);
        let a_h2 = tp.assume(hyp2);
        let unf_r = tp.ref_thm_concl(sh.spec_trace_unfold, unf_schema);
        let unf = tp.inst_term(
            unf_r,
            vec![(0, st_ty, vstep), (1, ts, vs0), (2, le, vtr1), (3, ts, vs1), (4, lo, vouts1)],
        );
        let all_r_h = tp.eq_mp(unf, a_h1);
        let inst_r = tp.forall_elim(&l, all_r_h, r_rel);

        let st_c = tp.arena_mut().mk_const(C_SPEC_TRACE, vec![ts, te, to]);
        let st_step_c = tp.arena_mut().mk_app(st_c, vstep);

        let js = tp.arena_mut().mk_fvar(20, ts);
        let nil_e = mk_nil(tp.arena_mut(), te);
        let nil_o = mk_nil(tp.arena_mut(), to);
        let h_b = mk_spec_trace(tp.arena_mut(), ts, te, to, vstep, js, ktr2, ks2, kouts2);
        let a_hb = tp.assume(h_b);
        let an_e = append_nil_step(&mut tp, &nl, te, ktr2);
        let an_o = append_nil_step(&mut tp, &nl, to, kouts2);
        let r_js = tp.refl(js);
        let r_ks2 = tp.refl(ks2);
        let an_e_s = tp.sym(an_e);
        let an_o_s = tp.sym(an_o);
        let eq_b = tp.app_many_eq(st_step_c, &[r_js, an_e_s, r_ks2, an_o_s]);
        let g_b = tp.eq_mp(eq_b, a_hb);
        let d_b = tp.disch(&l, h_b, g_b);
        let b_all = tp.forall_intro_many(&l, &[(14, ts), (15, le), (16, lo)], d_b);
        let br_b = tp.beta_n(r_rel, &[js, nil_e, js, nil_o]);
        let r_b_js = tp.eq_mp_rev(br_b, b_all);
        let base_all = tp.forall_intro(&l, 20, ts, r_b_js);

        let ps = tp.arena_mut().mk_fvar(21, ts);
        let ps1 = tp.arena_mut().mk_fvar(22, ts);
        let ps2 = tp.arena_mut().mk_fvar(23, ts);
        let pe = tp.arena_mut().mk_fvar(24, te);
        let po = tp.arena_mut().mk_fvar(25, to);
        let pes = tp.arena_mut().mk_fvar(26, le);
        let pos = tp.arena_mut().mk_fvar(27, lo);
        let st_h = mk_app_many(tp.arena_mut(), vstep, &[ps, pe, ps1, po]);
        let r_h = mk_app_many(tp.arena_mut(), r_rel, &[ps1, pes, ps2, pos]);
        let a_sth = tp.assume(st_h);
        let a_rh = tp.assume(r_h);
        let br_rh = tp.beta_n(r_rel, &[ps1, pes, ps2, pos]);
        let ih = tp.eq_mp(br_rh, a_rh);

        let h_tail = mk_spec_trace(tp.arena_mut(), ts, te, to, vstep, ps2, ktr2, ks2, kouts2);
        let a_htail = tp.assume(h_tail);
        let ih_i = tp.forall_elim_many(&l, ih, &[ks2, ktr2, kouts2]);
        let tr_rest = tp.mp(&l, ih_i, a_htail);

        let app_es = mk_append(tp.arena_mut(), te, pes, ktr2);
        let app_os_t = mk_append(tp.arena_mut(), to, pos, kouts2);
        let cons_r = tp.ref_thm_concl(sh.spec_trace_cons, cons_schema);
        let cons_i = tp.inst_term(
            cons_r,
            vec![
                (1, ts, ps),
                (2, ts, ps1),
                (3, ts, ks2),
                (4, te, pe),
                (5, to, po),
                (6, le, app_es),
                (7, lo, app_os_t),
            ],
        );
        let tr_cons = tp.mp_many(&l, cons_i, &[a_sth, tr_rest]);
        let ac_e = append_cons_step(&mut tp, &nl, te, pe, pes, ktr2);
        let ac_o = append_cons_step(&mut tp, &nl, to, po, pos, kouts2);
        let r_ps = tp.refl(ps);
        let ac_e_s = tp.sym(ac_e);
        let ac_o_s = tp.sym(ac_o);
        let eq_c = tp.app_many_eq(st_step_c, &[r_ps, ac_e_s, r_ks2, ac_o_s]);
        let tr_goal = tp.eq_mp(eq_c, tr_cons);
        let d_st = tp.disch(&l, h_tail, tr_goal);
        let st_inner = tp.forall_intro_many(&l, &[(14, ts), (15, le), (16, lo)], d_st);
        let pc_e = mk_cons(tp.arena_mut(), te, pe, pes);
        let pc_o = mk_cons(tp.arena_mut(), to, po, pos);
        let br_st = tp.beta_n(r_rel, &[ps, pc_e, ps2, pc_o]);
        let r_st_g = tp.eq_mp_rev(br_st, st_inner);
        let st_imp = tp.disch_many(&l, &[st_h, r_h], r_st_g);
        let step_all = tp.forall_intro_many(
            &l,
            &[(21, ts), (22, ts), (23, ts), (24, te), (25, to), (26, le), (27, lo)],
            st_imp,
        );

        let r_fin = tp.mp_many(&l, inst_r, &[base_all, step_all]);
        let br_fin = tp.beta_n(r_rel, &[vs0, vtr1, vs1, vouts1]);
        let fin_all = tp.eq_mp(br_fin, r_fin);
        let f_i = tp.forall_elim_many(&l, fin_all, &[vs2, vtr2, vouts2]);
        let res = tp.mp(&l, f_i, a_h2);
        let _ = tp.disch_many(&l, &[hyp1, hyp2], res);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    sh.spec_trace_preserves_inv = {
        let mut a = TheoryArena::new();
        register_simulation_sigs(&mut a);
        let ts = a.ty_var(0);
        let te = a.ty_var(1);
        let to = a.ty_var(2);
        let b = a.ty_bool();
        let le = ty_list(&mut a, te);
        let lo = ty_list(&mut a, to);
        let st_ty = ty_spec_step(&mut a, ts, te, to);
        let inv_ty = a.ty_fun(ts, b);

        let vstep = a.mk_fvar(0, st_ty);
        let vinv = a.mk_fvar(1, inv_ty);
        let vs0 = a.mk_fvar(2, ts);
        let vsend = a.mk_fvar(3, ts);
        let vtr = a.mk_fvar(4, le);
        let vouts = a.mk_fvar(5, lo);

        let ks = a.mk_fvar(10, ts);
        let ke = a.mk_fvar(11, te);
        let ks1 = a.mk_fvar(12, ts);
        let ko = a.mk_fvar(13, to);
        let inv_ks = a.mk_app(vinv, ks);
        let st_ks = mk_app_many(&mut a, vstep, &[ks, ke, ks1, ko]);
        let inv_ks1 = a.mk_app(vinv, ks1);
        let i2 = mk_c_imp(&mut a, st_ks, inv_ks1);
        let i1 = mk_c_imp(&mut a, inv_ks, i2);
        let h_inv_step = mk_forall_many(&mut a, &[(10, ts), (11, te), (12, ts), (13, to)], i1);
        let h_tr = mk_spec_trace(&mut a, ts, te, to, vstep, vs0, vtr, vsend, vouts);
        let h_init = a.mk_app(vinv, vs0);

        let ra0 = a.mk_fvar(20, ts);
        let rae = a.mk_fvar(22, ts);
        let inv_ra0 = a.mk_app(vinv, ra0);
        let inv_rae = a.mk_app(vinv, rae);
        let r_body = mk_c_imp(&mut a, inv_ra0, inv_rae);
        let r_rel = mk_lam_many(&mut a, &[(20, ts), (21, le), (22, ts), (23, lo)], r_body);
        let unf_schema = mk_spec_trace_unf_schema(&mut a);

        let mut tp = TheoryProof::new(&mut a);
        let a_step_inv = tp.assume(h_inv_step);
        let a_tr = tp.assume(h_tr);
        let a_init = tp.assume(h_init);

        let unf_r = tp.ref_thm_concl(sh.spec_trace_unfold, unf_schema);
        let unf = tp.inst_term(
            unf_r,
            vec![(0, st_ty, vstep), (1, ts, vs0), (2, le, vtr), (3, ts, vsend), (4, lo, vouts)],
        );
        let all_r_tr = tp.eq_mp(unf, a_tr);
        let inst_r = tp.forall_elim(&l, all_r_tr, r_rel);

        let js = tp.arena_mut().mk_fvar(30, ts);
        let nil_e = mk_nil(tp.arena_mut(), te);
        let nil_o = mk_nil(tp.arena_mut(), to);
        let inv_js = tp.arena_mut().mk_app(vinv, js);
        let a_inv_js = tp.assume(inv_js);
        let base_imp = tp.disch(&l, inv_js, a_inv_js);
        let br_b = tp.beta_n(r_rel, &[js, nil_e, js, nil_o]);
        let r_base = tp.eq_mp_rev(br_b, base_imp);
        let base_all = tp.forall_intro(&l, 30, ts, r_base);

        let ps = tp.arena_mut().mk_fvar(31, ts);
        let ps1 = tp.arena_mut().mk_fvar(32, ts);
        let ps2 = tp.arena_mut().mk_fvar(33, ts);
        let pe = tp.arena_mut().mk_fvar(34, te);
        let po = tp.arena_mut().mk_fvar(35, to);
        let pes = tp.arena_mut().mk_fvar(36, le);
        let pos = tp.arena_mut().mk_fvar(37, lo);
        let st_h = mk_app_many(tp.arena_mut(), vstep, &[ps, pe, ps1, po]);
        let r_h = mk_app_many(tp.arena_mut(), r_rel, &[ps1, pes, ps2, pos]);
        let a_sth = tp.assume(st_h);
        let a_rh = tp.assume(r_h);
        let br_rh = tp.beta_n(r_rel, &[ps1, pes, ps2, pos]);
        let ih = tp.eq_mp(br_rh, a_rh);
        let inv_ps = tp.arena_mut().mk_app(vinv, ps);
        let a_inv_ps = tp.assume(inv_ps);
        let si = tp.forall_elim_many(&l, a_step_inv, &[ps, pe, ps1, po]);
        let inv_ps1 = tp.mp_many(&l, si, &[a_inv_ps, a_sth]);
        let inv_ps2 = tp.mp(&l, ih, inv_ps1);
        let pc_e = mk_cons(tp.arena_mut(), te, pe, pes);
        let pc_o = mk_cons(tp.arena_mut(), to, po, pos);
        let d_inv = tp.disch(&l, inv_ps, inv_ps2);
        let br_st = tp.beta_n(r_rel, &[ps, pc_e, ps2, pc_o]);
        let r_st = tp.eq_mp_rev(br_st, d_inv);
        let st_imp = tp.disch_many(&l, &[st_h, r_h], r_st);
        let step_all = tp.forall_intro_many(
            &l,
            &[(31, ts), (32, ts), (33, ts), (34, te), (35, to), (36, le), (37, lo)],
            st_imp,
        );

        let r_fin = tp.mp_many(&l, inst_r, &[base_all, step_all]);
        let br_fin = tp.beta_n(r_rel, &[vs0, vtr, vsend, vouts]);
        let imp_fin = tp.eq_mp(br_fin, r_fin);
        let inv_end = tp.mp(&l, imp_fin, a_init);
        let _ = tp.disch_many(&l, &[h_inv_step, h_tr, h_init], inv_end);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // ---- 3. IMPL_RUN_FROM equations & append ----
    sh.impl_run_from_nil = {
        let mut a = TheoryArena::new();
        register_simulation_sigs(&mut a);
        let tr = a.ty_var(0);
        let te = a.ty_var(1);
        let to = a.ty_var(2);
        let le = ty_list(&mut a, te);
        let lo = ty_list(&mut a, to);
        let res_ty = ty_pair(&mut a, tr, lo);
        let imp_ty = ty_impl_step(&mut a, tr, te, to);
        let vstep = a.mk_fvar(0, imp_ty);
        let vr = a.mk_fvar(1, tr);
        let vtr = a.mk_fvar(2, le);
        let nil_e = mk_nil(&mut a, te);
        let (acc_ty, base_fn, step_fn) = mk_impl_run_from_fold_parts(&mut a, tr, te, to, vstep);
        let lhs = mk_impl_run_from(&mut a, tr, te, to, vstep, vr, vtr);
        let folded = mk_list_fold(&mut a, te, acc_ty, base_fn, step_fn, vtr);
        let rhs = a.mk_app(folded, vr);
        let unf_schema = a.mk_eq_typed(res_ty, lhs, rhs);

        let mut tp = TheoryProof::new(&mut a);
        let unf_r = tp.ref_thm_concl(sh.impl_run_from_unfold, unf_schema);
        let unf = tp.inst_term(unf_r, vec![(2, le, nil_e)]);
        let fnil = list_fold_nil_step(&mut tp, &nl, te, acc_ty, base_fn, step_fn);
        let r_vr = tp.refl(vr);
        let fnil_r = tp.mk_comb(fnil, r_vr);
        let b_base = tp.beta(base_fn, vr);
        let _ = tp.trans_chain(&[unf, fnil_r, b_base]);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    sh.impl_run_from_cons = {
        let mut a = TheoryArena::new();
        register_simulation_sigs(&mut a);
        let tr = a.ty_var(0);
        let te = a.ty_var(1);
        let to = a.ty_var(2);
        let le = ty_list(&mut a, te);
        let lo = ty_list(&mut a, to);
        let res_ty = ty_pair(&mut a, tr, lo);
        let imp_ty = ty_impl_step(&mut a, tr, te, to);
        let vstep = a.mk_fvar(0, imp_ty);
        let vr = a.mk_fvar(1, tr);
        let ve = a.mk_fvar(2, te);
        let ves = a.mk_fvar(3, le);
        let c_e = mk_cons(&mut a, te, ve, ves);
        let (acc_ty, base_fn, step_fn) = mk_impl_run_from_fold_parts(&mut a, tr, te, to, vstep);
        let unf_schema = {
            let tr2 = a.mk_fvar(2, le);
            let lhs = mk_impl_run_from(&mut a, tr, te, to, vstep, vr, tr2);
            let folded = mk_list_fold(&mut a, te, acc_ty, base_fn, step_fn, tr2);
            let rhs = a.mk_app(folded, vr);
            a.mk_eq_typed(res_ty, lhs, rhs)
        };

        let mut tp = TheoryProof::new(&mut a);
        let unf_r = tp.ref_thm_concl(sh.impl_run_from_unfold, unf_schema);
        let unf_c = tp.inst_term(unf_r, vec![(2, le, c_e)]);
        let fcons = list_fold_cons_step(&mut tp, &nl, te, acc_ty, base_fn, step_fn, ve, ves);
        let r_vr = tp.refl(vr);
        let fcons_r = tp.mk_comb(fcons, r_vr);

        let rec_fn = mk_list_fold(tp.arena_mut(), te, acc_ty, base_fn, step_fn, ves);
        let b_step = tp.beta_n(step_fn, &[ve, rec_fn, vr]);
        let t2 = tp.trans_chain(&[unf_c, fcons_r, b_step]);

        let step_re = mk_app2(tp.arena_mut(), vstep, vr, ve);
        let next_r = mk_fst(tp.arena_mut(), tr, to, step_re);
        let out_o = mk_snd(tp.arena_mut(), tr, to, step_re);
        let unf_rec = tp.inst_term(unf_r, vec![(1, tr, next_r), (2, le, ves)]);
        let fold_rec = tp.sym(unf_rec);

        let fst_c = tp.arena_mut().mk_const(C_FST, vec![tr, lo]);
        let snd_c = tp.arena_mut().mk_const(C_SND, vec![tr, lo]);
        let pair_c = tp.arena_mut().mk_const(C_PAIR, vec![tr, lo]);
        let cons_o = tp.arena_mut().mk_const(C_CONS, vec![to]);
        let cons_out = tp.arena_mut().mk_app(cons_o, out_o);
        let eq_fst = tp.app_eq(fst_c, fold_rec);
        let eq_snd = tp.app_eq(snd_c, fold_rec);
        let eq_cons = tp.app_eq(cons_out, eq_snd);
        let eq_pair = tp.app2_eq(pair_c, eq_fst, eq_cons);
        let _ = tp.trans(t2, eq_pair);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    sh.impl_run_from_append = {
        let mut a = TheoryArena::new();
        register_simulation_sigs(&mut a);
        let tr = a.ty_var(0);
        let te = a.ty_var(1);
        let to = a.ty_var(2);
        let le = ty_list(&mut a, te);
        let lo = ty_list(&mut a, to);
        let imp_ty = ty_impl_step(&mut a, tr, te, to);
        let vstep = a.mk_fvar(0, imp_ty);
        let vtr1 = a.mk_fvar(1, le);
        let vtr2 = a.mk_fvar(2, le);
        let vr = a.mk_fvar(3, tr);
        let ve = a.mk_fvar(4, te);
        let ves = a.mk_fvar(5, le);

        let app_t = mk_append(&mut a, te, vtr1, vtr2);
        let run_all = mk_impl_run_from(&mut a, tr, te, to, vstep, vr, app_t);
        let lhs_g = mk_snd(&mut a, tr, lo, run_all);
        let run1 = mk_impl_run_from(&mut a, tr, te, to, vstep, vr, vtr1);
        let r_mid = mk_fst(&mut a, tr, lo, run1);
        let os1 = mk_snd(&mut a, tr, lo, run1);
        let run2 = mk_impl_run_from(&mut a, tr, te, to, vstep, r_mid, vtr2);
        let os2 = mk_snd(&mut a, tr, lo, run2);
        let rhs_g = mk_append(&mut a, to, os1, os2);
        let eq_g = a.mk_eq_typed(lo, lhs_g, rhs_g);
        let p_body = mk_c_forall(&mut a, 3, tr, eq_g);
        let pred = mk_lam(&mut a, 1, le, p_body);
        let nil_e = mk_nil(&mut a, te);
        let nil_o = mk_nil(&mut a, to);

        let mut tp = TheoryProof::new(&mut a);
        let fst_c = tp.arena_mut().mk_const(C_FST, vec![tr, lo]);
        let snd_c = tp.arena_mut().mk_const(C_SND, vec![tr, lo]);
        let app_o_c = tp.arena_mut().mk_const(C_APPEND, vec![to]);
        let cons_o_c = tp.arena_mut().mk_const(C_CONS, vec![to]);
        let irf_c = tp.arena_mut().mk_const(C_IMPL_RUN_FROM, vec![tr, te, to]);
        let irf_step = tp.arena_mut().mk_app(irf_c, vstep);

        // Base: NIL
        let an_e = append_nil_step(&mut tp, &nl, te, vtr2);
        let irf_sr = tp.arena_mut().mk_app(irf_step, vr);
        let irf_an = tp.app_eq(irf_sr, an_e);
        let lhs_red = tp.app_eq(snd_c, irf_an);

        let rfn_vr = impl_run_from_nil_step(&mut tp, &sh, tr, te, to, vstep, vr);
        let f1 = tp.app_eq(fst_c, rfn_vr);
        let f2 = tp.fst_pair_step(&l, tr, lo, vr, nil_o);
        let fst_rfn = tp.trans(f1, f2);
        let s1 = tp.app_eq(snd_c, rfn_vr);
        let s2 = tp.snd_pair_step(&l, tr, lo, vr, nil_o);
        let snd_rfn = tp.trans(s1, s2);
        let r_tr2 = tp.refl(vtr2);
        let run2_in = tp.app_many_eq(irf_step, &[fst_rfn, r_tr2]);
        let run2_eq = tp.app_eq(snd_c, run2_in);
        let rf_vr_t2 = mk_impl_run_from(tp.arena_mut(), tr, te, to, vstep, vr, vtr2);
        let run2_vr = mk_snd(tp.arena_mut(), tr, lo, rf_vr_t2);
        let rhs_1 = tp.app2_eq(app_o_c, snd_rfn, run2_eq);
        let an_o = append_nil_step(&mut tp, &nl, to, run2_vr);
        let rhs_red = tp.trans(rhs_1, an_o);
        let rhs_red_s = tp.sym(rhs_red);
        let base_eq = tp.trans(lhs_red, rhs_red_s);
        let base_all = tp.forall_intro(&l, 3, tr, base_eq);
        let b_pnil = tp.beta(pred, nil_e);
        let p_nil = tp.eq_mp_rev(b_pnil, base_all);

        // Step: CONS ve ves
        let pt_app = tp.arena_mut().mk_app(pred, ves);
        let a_pt = tp.assume(pt_app);
        let b_pt = tp.beta(pred, ves);
        let ih = tp.eq_mp(b_pt, a_pt);

        let sr = mk_app2(tp.arena_mut(), vstep, vr, ve);
        let nr = mk_fst(tp.arena_mut(), tr, to, sr);
        let oo = mk_snd(tp.arena_mut(), tr, to, sr);
        let c_e = mk_cons(tp.arena_mut(), te, ve, ves);

        let ac_e = append_cons_step(&mut tp, &nl, te, ve, ves, vtr2);
        let app_es_t2 = mk_append(tp.arena_mut(), te, ves, vtr2);
        let l1_in = tp.app_eq(irf_sr, ac_e);
        let l1 = tp.app_eq(snd_c, l1_in);
        let rfc_all = impl_run_from_cons_step(&mut tp, &sh, tr, te, to, vstep, vr, ve, app_es_t2);
        let l2 = tp.app_eq(snd_c, rfc_all);
        let rr_all = mk_impl_run_from(tp.arena_mut(), tr, te, to, vstep, nr, app_es_t2);
        let rr_all_f = mk_fst(tp.arena_mut(), tr, lo, rr_all);
        let rr_all_s = mk_snd(tp.arena_mut(), tr, lo, rr_all);
        let rr_all_c = mk_cons(tp.arena_mut(), to, oo, rr_all_s);
        let l3 = tp.snd_pair_step(&l, tr, lo, rr_all_f, rr_all_c);
        let ih_nr = tp.forall_elim(&l, ih, nr);
        let cons_oo = tp.arena_mut().mk_app(cons_o_c, oo);
        let l4 = tp.app_eq(cons_oo, ih_nr);
        let lhs_fin = tp.trans_chain(&[l1, l2, l3, l4]);

        let rfc_es = impl_run_from_cons_step(&mut tp, &sh, tr, te, to, vstep, vr, ve, ves);
        let rr_es = mk_impl_run_from(tp.arena_mut(), tr, te, to, vstep, nr, ves);
        let fr_es = mk_fst(tp.arena_mut(), tr, lo, rr_es);
        let ros_es = mk_snd(tp.arena_mut(), tr, lo, rr_es);
        let aos_es = mk_cons(tp.arena_mut(), to, oo, ros_es);
        let rf1 = tp.app_eq(fst_c, rfc_es);
        let rf2 = tp.fst_pair_step(&l, tr, lo, fr_es, aos_es);
        let fst_rfc = tp.trans(rf1, rf2);
        let rs1 = tp.app_eq(snd_c, rfc_es);
        let rs2 = tp.snd_pair_step(&l, tr, lo, fr_es, aos_es);
        let snd_rfc = tp.trans(rs1, rs2);
        let r2_in = tp.app_many_eq(irf_step, &[fst_rfc, r_tr2]);
        let r2_eq = tp.app_eq(snd_c, r2_in);
        let rf_fr_t2 = mk_impl_run_from(tp.arena_mut(), tr, te, to, vstep, fr_es, vtr2);
        let r_mid_os = mk_snd(tp.arena_mut(), tr, lo, rf_fr_t2);
        let r1 = tp.app2_eq(app_o_c, snd_rfc, r2_eq);
        let ac_o = append_cons_step(&mut tp, &nl, to, oo, ros_es, r_mid_os);
        let rhs_fin = tp.trans(r1, ac_o);

        let rhs_fin_s = tp.sym(rhs_fin);
        let step_eq = tp.trans(lhs_fin, rhs_fin_s);
        let step_all_r = tp.forall_intro(&l, 3, tr, step_eq);
        let b_pcet = tp.beta(pred, c_e);
        let p_cet = tp.eq_mp_rev(b_pcet, step_all_r);
        let d_pt = tp.disch(&l, pt_app, p_cet);
        let all_step = tp.forall_intro_many(&l, &[(4, te), (5, le)], d_pt);

        let all_tr1 = list_induction_step(&mut tp, &nl, te, pred, p_nil, all_step);
        let _ = tp.forall_intro(&l, 2, le, all_tr1);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // ---- 4. Forward Simulation & Live Migration Theorems ----
    sh.forward_simulation_run_from = {
        let mut a = TheoryArena::new();
        register_simulation_sigs(&mut a);
        let ts = a.ty_var(0);
        let tr = a.ty_var(1);
        let te = a.ty_var(2);
        let to = a.ty_var(3);
        let le = ty_list(&mut a, te);
        let lo = ty_list(&mut a, to);
        let s_ty = ty_spec_step(&mut a, ts, te, to);
        let i_ty = ty_impl_step(&mut a, tr, te, to);
        let abs_ty = a.ty_fun(tr, ts);

        let vsi = a.mk_fvar(0, ts);
        let vss = a.mk_fvar(1, s_ty);
        let vii = a.mk_fvar(2, tr);
        let vis = a.mk_fvar(3, i_ty);
        let vabs = a.mk_fvar(4, abs_ty);
        let vtr = a.mk_fvar(5, le);
        let vr = a.mk_fvar(6, tr);
        let ve = a.mk_fvar(7, te);
        let ves = a.mk_fvar(8, le);

        let hyp = mk_forward_sim(&mut a, ts, tr, te, to, vsi, vss, vii, vis, vabs);
        let run_tr = mk_impl_run_from(&mut a, tr, te, to, vis, vr, vtr);
        let abs_vr = a.mk_app(vabs, vr);
        let fin_r = mk_fst(&mut a, tr, lo, run_tr);
        let abs_fin = a.mk_app(vabs, fin_r);
        let outs_tr = mk_snd(&mut a, tr, lo, run_tr);
        let g_tr = mk_spec_trace(&mut a, ts, te, to, vss, abs_vr, vtr, abs_fin, outs_tr);
        let all_r = mk_c_forall(&mut a, 6, tr, g_tr);
        let pred = mk_lam(&mut a, 5, le, all_r);

        let nil_e = mk_nil(&mut a, te);
        let nil_o = mk_nil(&mut a, to);

        let mut tp = TheoryProof::new(&mut a);
        let a_h = tp.assume(hyp);
        let fsim_unf = forward_sim_unfold_step(&mut tp, &sh, ts, tr, te, to, vsi, vss, vii, vis, vabs);
        let fsim_body = tp.eq_mp(fsim_unf, a_h);
        let step_sim = tp.conj_r(&l, fsim_body);

        let st_c = tp.arena_mut().mk_const(C_SPEC_TRACE, vec![ts, te, to]);
        let st_vss = tp.arena_mut().mk_app(st_c, vss);
        let fst_c = tp.arena_mut().mk_const(C_FST, vec![tr, lo]);
        let snd_c = tp.arena_mut().mk_const(C_SND, vec![tr, lo]);

        // Base: NIL
        let st_nil_schema = {
            let a = tp.arena_mut();
            let s0 = a.ty_var(0);
            let e1 = a.ty_var(1);
            let o2 = a.ty_var(2);
            let st_0 = ty_spec_step(a, s0, e1, o2);
            let v0 = a.mk_fvar(0, st_0);
            let v1 = a.mk_fvar(1, s0);
            let ne = mk_nil(a, e1);
            let no = mk_nil(a, o2);
            mk_spec_trace(a, s0, e1, o2, v0, v1, ne, v1, no)
        };
        let st_nil_raw = tp.ref_thm_concl(sh.spec_trace_nil, st_nil_schema);
        let st_nil_t = tp.inst_type(st_nil_raw, vec![(0, ts), (1, te), (2, to)]);
        let th_nil_abs = tp.inst_term(st_nil_t, vec![(0, s_ty, vss), (1, ts, abs_vr)]);

        let rfn_vr = impl_run_from_nil_step(&mut tp, &sh, tr, te, to, vis, vr);
        let fn1 = tp.app_eq(fst_c, rfn_vr);
        let fn2 = tp.fst_pair_step(&l, tr, lo, vr, nil_o);
        let fst_nil = tp.trans(fn1, fn2);
        let sn1 = tp.app_eq(snd_c, rfn_vr);
        let sn2 = tp.snd_pair_step(&l, tr, lo, vr, nil_o);
        let snd_nil = tp.trans(sn1, sn2);
        let abs_fst_nil = tp.app_eq(vabs, fst_nil);
        let r_abs_r = tp.refl(abs_vr);
        let r_nil_e = tp.refl(nil_e);
        let abs_fst_s = tp.sym(abs_fst_nil);
        let snd_nil_s = tp.sym(snd_nil);
        let eq_b = tp.app_many_eq(st_vss, &[r_abs_r, r_nil_e, abs_fst_s, snd_nil_s]);
        let base_r = tp.eq_mp(eq_b, th_nil_abs);
        let base_all = tp.forall_intro(&l, 6, tr, base_r);
        let b_pnil = tp.beta(pred, nil_e);
        let p_nil = tp.eq_mp_rev(b_pnil, base_all);

        // Step: CONS ve ves
        let pt_app = tp.arena_mut().mk_app(pred, ves);
        let a_pt = tp.assume(pt_app);
        let b_pt = tp.beta(pred, ves);
        let ih = tp.eq_mp(b_pt, a_pt);

        let sr = mk_app2(tp.arena_mut(), vis, vr, ve);
        let nr = mk_fst(tp.arena_mut(), tr, to, sr);
        let oo = mk_snd(tp.arena_mut(), tr, to, sr);
        let h_step_re = tp.forall_elim_many(&l, step_sim, &[vr, ve]);
        let h_rest = tp.forall_elim(&l, ih, nr);

        let st_cons_schema = mk_spec_trace_cons_schema(tp.arena_mut());
        let st_cons_raw = tp.ref_thm_concl(sh.spec_trace_cons, st_cons_schema);
        let st_cons_t = tp.inst_type(st_cons_raw, vec![(0, ts), (1, te), (2, to)]);
        let rr = mk_impl_run_from(tp.arena_mut(), tr, te, to, vis, nr, ves);
        let fr = mk_fst(tp.arena_mut(), tr, lo, rr);
        let abs_fr = tp.arena_mut().mk_app(vabs, fr);
        let abs_nr = tp.arena_mut().mk_app(vabs, nr);
        let ros = mk_snd(tp.arena_mut(), tr, lo, rr);
        let cons_i = tp.inst_term(
            st_cons_t,
            vec![
                (0, s_ty, vss),
                (1, ts, abs_vr),
                (2, ts, abs_nr),
                (3, ts, abs_fr),
                (4, te, ve),
                (5, to, oo),
                (6, le, ves),
                (7, lo, ros),
            ],
        );
        let tr_cons = tp.mp_many(&l, cons_i, &[h_step_re, h_rest]);

        let rfc_i = impl_run_from_cons_step(&mut tp, &sh, tr, te, to, vis, vr, ve, ves);
        let aos = mk_cons(tp.arena_mut(), to, oo, ros);
        let fc1 = tp.app_eq(fst_c, rfc_i);
        let fc2 = tp.fst_pair_step(&l, tr, lo, fr, aos);
        let fst_c_eq = tp.trans(fc1, fc2);
        let sc1 = tp.app_eq(snd_c, rfc_i);
        let sc2 = tp.snd_pair_step(&l, tr, lo, fr, aos);
        let snd_c_eq = tp.trans(sc1, sc2);
        let abs_fst_c = tp.app_eq(vabs, fst_c_eq);
        let c_e = mk_cons(tp.arena_mut(), te, ve, ves);
        let r_ce = tp.refl(c_e);
        let abs_fst_cs = tp.sym(abs_fst_c);
        let snd_c_s = tp.sym(snd_c_eq);
        let eq_s = tp.app_many_eq(st_vss, &[r_abs_r, r_ce, abs_fst_cs, snd_c_s]);
        let step_r = tp.eq_mp(eq_s, tr_cons);
        let step_all_r = tp.forall_intro(&l, 6, tr, step_r);
        let b_pcet = tp.beta(pred, c_e);
        let p_cet = tp.eq_mp_rev(b_pcet, step_all_r);
        let d_pt = tp.disch(&l, pt_app, p_cet);
        let all_step = tp.forall_intro_many(&l, &[(7, te), (8, le)], d_pt);

        let all_tr = list_induction_step(&mut tp, &nl, te, pred, p_nil, all_step);
        let _ = tp.disch(&l, hyp, all_tr);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    sh.forward_simulation_trace_refines_state = {
        let mut a = TheoryArena::new();
        register_simulation_sigs(&mut a);
        let ts = a.ty_var(0);
        let tr = a.ty_var(1);
        let te = a.ty_var(2);
        let to = a.ty_var(3);
        let le = ty_list(&mut a, te);
        let lo = ty_list(&mut a, to);
        let s_ty = ty_spec_step(&mut a, ts, te, to);
        let i_ty = ty_impl_step(&mut a, tr, te, to);
        let abs_ty = a.ty_fun(tr, ts);

        let vsi = a.mk_fvar(0, ts);
        let vss = a.mk_fvar(1, s_ty);
        let vii = a.mk_fvar(2, tr);
        let vis = a.mk_fvar(3, i_ty);
        let vabs = a.mk_fvar(4, abs_ty);
        let vtr = a.mk_fvar(5, le);
        let vr = a.mk_fvar(6, tr);

        let hyp = mk_forward_sim(&mut a, ts, tr, te, to, vsi, vss, vii, vis, vabs);
        let rf_schema = {
            let run = mk_impl_run_from(&mut a, tr, te, to, vis, vr, vtr);
            let ar = a.mk_app(vabs, vr);
            let fr = mk_fst(&mut a, tr, lo, run);
            let afr = a.mk_app(vabs, fr);
            let os = mk_snd(&mut a, tr, lo, run);
            let body = mk_spec_trace(&mut a, ts, te, to, vss, ar, vtr, afr, os);
            let all_tr_r = mk_forall_many(&mut a, &[(5, le), (6, tr)], body);
            mk_c_imp(&mut a, hyp, all_tr_r)
        };

        let mut tp = TheoryProof::new(&mut a);
        let a_h = tp.assume(hyp);
        let fsim_unf = forward_sim_unfold_step(&mut tp, &sh, ts, tr, te, to, vsi, vss, vii, vis, vabs);
        let fsim_body = tp.eq_mp(fsim_unf, a_h);
        let init_eq = tp.conj_l(&l, fsim_body);
        let rf_r = tp.ref_thm_concl(sh.forward_simulation_run_from, rf_schema);
        let rf_all = tp.mp(&l, rf_r, a_h);
        let rf_tr = tp.forall_elim_many(&l, rf_all, &[vtr, vii]);

        let run_unf = impl_run_unfold_step(&mut tp, &sh, tr, te, to, vii, vis, vtr);
        let run_fold = tp.sym(run_unf);
        let fst_c = tp.arena_mut().mk_const(C_FST, vec![tr, lo]);
        let snd_c = tp.arena_mut().mk_const(C_SND, vec![tr, lo]);
        let fst_fold = tp.app_eq(fst_c, run_fold);
        let abs_fst = tp.app_eq(vabs, fst_fold);
        let snd_eq = tp.app_eq(snd_c, run_fold);
        let st_c = tp.arena_mut().mk_const(C_SPEC_TRACE, vec![ts, te, to]);
        let st_vss = tp.arena_mut().mk_app(st_c, vss);
        let r_vtr = tp.refl(vtr);
        let eq_st = tp.app_many_eq(st_vss, &[init_eq, r_vtr, abs_fst, snd_eq]);
        let goal_tr = tp.eq_mp(eq_st, rf_tr);
        let all_tr = tp.forall_intro(&l, 5, le, goal_tr);
        let _ = tp.disch(&l, hyp, all_tr);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    sh.forward_simulation_trace_refines = {
        let mut a = TheoryArena::new();
        register_simulation_sigs(&mut a);
        let ts = a.ty_var(0);
        let tr = a.ty_var(1);
        let te = a.ty_var(2);
        let to = a.ty_var(3);
        let le = ty_list(&mut a, te);
        let lo = ty_list(&mut a, to);
        let s_ty = ty_spec_step(&mut a, ts, te, to);
        let i_ty = ty_impl_step(&mut a, tr, te, to);
        let abs_ty = a.ty_fun(tr, ts);

        let vsi = a.mk_fvar(0, ts);
        let vss = a.mk_fvar(1, s_ty);
        let vii = a.mk_fvar(2, tr);
        let vis = a.mk_fvar(3, i_ty);
        let vabs = a.mk_fvar(4, abs_ty);
        let vtr = a.mk_fvar(5, le);

        let hyp = mk_forward_sim(&mut a, ts, tr, te, to, vsi, vss, vii, vis, vabs);
        let state_schema = {
            let run = mk_impl_run(&mut a, tr, te, to, vii, vis, vtr);
            let fr = mk_fst(&mut a, tr, lo, run);
            let afr = a.mk_app(vabs, fr);
            let os = mk_snd(&mut a, tr, lo, run);
            let body = mk_spec_trace(&mut a, ts, te, to, vss, vsi, vtr, afr, os);
            let all_tr = mk_c_forall(&mut a, 5, le, body);
            mk_c_imp(&mut a, hyp, all_tr)
        };

        let mut tp = TheoryProof::new(&mut a);
        let a_h = tp.assume(hyp);
        let st_r = tp.ref_thm_concl(sh.forward_simulation_trace_refines_state, state_schema);
        let st_all = tp.mp(&l, st_r, a_h);
        let st_tr = tp.forall_elim(&l, st_all, vtr);

        let run = mk_impl_run(tp.arena_mut(), tr, te, to, vii, vis, vtr);
        let fr = mk_fst(tp.arena_mut(), tr, lo, run);
        let afr = tp.arena_mut().mk_app(vabs, fr);
        let os = mk_snd(tp.arena_mut(), tr, lo, run);
        let ks_end = tp.arena_mut().mk_fvar(10, ts);
        let ex_body = mk_spec_trace(tp.arena_mut(), ts, te, to, vss, vsi, vtr, ks_end, os);
        let ex_pred = mk_lam(tp.arena_mut(), 10, ts, ex_body);
        let ex_th = tp.exists_intro(&l, ts, ex_pred, afr, st_tr);
        let allow_unf = allowed_trace_unfold_step(&mut tp, &sh, ts, te, to, vsi, vss, vtr, os);
        let allow_th = tp.eq_mp_rev(allow_unf, ex_th);
        let all_tr = tp.forall_intro(&l, 5, le, allow_th);
        let _ = tp.disch(&l, hyp, all_tr);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    sh.live_migration_trace_refines_state = {
        let mut a = TheoryArena::new();
        register_simulation_sigs(&mut a);
        let ts = a.ty_var(0);
        let tr1 = a.ty_var(1);
        let tr2 = a.ty_var(2);
        let te = a.ty_var(3);
        let to = a.ty_var(4);
        let le = ty_list(&mut a, te);
        let lo = ty_list(&mut a, to);
        let s_ty = ty_spec_step(&mut a, ts, te, to);
        let i1_ty = ty_impl_step(&mut a, tr1, te, to);
        let i2_ty = ty_impl_step(&mut a, tr2, te, to);
        let abs1_ty = a.ty_fun(tr1, ts);
        let abs2_ty = a.ty_fun(tr2, ts);
        let mig_ty = a.ty_fun(tr1, tr2);

        let vsi = a.mk_fvar(0, ts);
        let vss = a.mk_fvar(1, s_ty);
        let vi1 = a.mk_fvar(2, tr1);
        let vs1 = a.mk_fvar(3, i1_ty);
        let vi2 = a.mk_fvar(4, tr2);
        let vs2 = a.mk_fvar(5, i2_ty);
        let vabs1 = a.mk_fvar(6, abs1_ty);
        let vabs2 = a.mk_fvar(7, abs2_ty);
        let vmig = a.mk_fvar(8, mig_ty);
        let vtr1 = a.mk_fvar(9, le);
        let vtr2 = a.mk_fvar(10, le);

        let h_sim1 = mk_forward_sim(&mut a, ts, tr1, te, to, vsi, vss, vi1, vs1, vabs1);
        let h_sim2 = mk_forward_sim(&mut a, ts, tr2, te, to, vsi, vss, vi2, vs2, vabs2);
        let h_mig = {
            let kr = a.mk_fvar(11, tr1);
            let mr = a.mk_app(vmig, kr);
            let a2m = a.mk_app(vabs2, mr);
            let a1r = a.mk_app(vabs1, kr);
            let eq = a.mk_eq_typed(ts, a2m, a1r);
            mk_c_forall(&mut a, 11, tr1, eq)
        };

        let mut tp = TheoryProof::new(&mut a);
        let a_sim1 = tp.assume(h_sim1);
        let a_sim2 = tp.assume(h_sim2);
        let a_mig = tp.assume(h_mig);

        // hPrefix
        let st1_schema = {
            let a = tp.arena_mut();
            let p_s = a.ty_var(0);
            let p_r = a.ty_var(1);
            let p_e = a.ty_var(2);
            let p_o = a.ty_var(3);
            let p_le = ty_list(a, p_e);
            let p_lo = ty_list(a, p_o);
            let p_st = ty_spec_step(a, p_s, p_e, p_o);
            let p_it = ty_impl_step(a, p_r, p_e, p_o);
            let p_at = a.ty_fun(p_r, p_s);
            let x0 = a.mk_fvar(0, p_s);
            let x1 = a.mk_fvar(1, p_st);
            let x2 = a.mk_fvar(2, p_r);
            let x3 = a.mk_fvar(3, p_it);
            let x4 = a.mk_fvar(4, p_at);
            let x5 = a.mk_fvar(5, p_le);
            let h = mk_forward_sim(a, p_s, p_r, p_e, p_o, x0, x1, x2, x3, x4);
            let run = mk_impl_run(a, p_r, p_e, p_o, x2, x3, x5);
            let fr = mk_fst(a, p_r, p_lo, run);
            let afr = a.mk_app(x4, fr);
            let os = mk_snd(a, p_r, p_lo, run);
            let body = mk_spec_trace(a, p_s, p_e, p_o, x1, x0, x5, afr, os);
            let all_x5 = mk_c_forall(a, 5, p_le, body);
            mk_c_imp(a, h, all_x5)
        };
        let st1_raw = tp.ref_thm_concl(sh.forward_simulation_trace_refines_state, st1_schema);
        let st1_t = tp.inst_type(st1_raw, vec![(0, ts), (1, tr1), (2, te), (3, to)]);
        let st1_i = tp.inst_term(
            st1_t,
            vec![(0, ts, vsi), (1, s_ty, vss), (2, tr1, vi1), (3, i1_ty, vs1), (4, abs1_ty, vabs1)],
        );
        let h_pref_all = tp.mp(&l, st1_i, a_sim1);
        let h_prefix = tp.forall_elim(&l, h_pref_all, vtr1);

        // hSuffix
        let rf2_schema = {
            let a = tp.arena_mut();
            let p_s = a.ty_var(0);
            let p_r = a.ty_var(1);
            let p_e = a.ty_var(2);
            let p_o = a.ty_var(3);
            let p_le = ty_list(a, p_e);
            let p_lo = ty_list(a, p_o);
            let p_st = ty_spec_step(a, p_s, p_e, p_o);
            let p_it = ty_impl_step(a, p_r, p_e, p_o);
            let p_at = a.ty_fun(p_r, p_s);
            let x0 = a.mk_fvar(0, p_s);
            let x1 = a.mk_fvar(1, p_st);
            let x2 = a.mk_fvar(2, p_r);
            let x3 = a.mk_fvar(3, p_it);
            let x4 = a.mk_fvar(4, p_at);
            let x5 = a.mk_fvar(5, p_le);
            let x6 = a.mk_fvar(6, p_r);
            let h = mk_forward_sim(a, p_s, p_r, p_e, p_o, x0, x1, x2, x3, x4);
            let run = mk_impl_run_from(a, p_r, p_e, p_o, x3, x6, x5);
            let ax6 = a.mk_app(x4, x6);
            let fr = mk_fst(a, p_r, p_lo, run);
            let afr = a.mk_app(x4, fr);
            let os = mk_snd(a, p_r, p_lo, run);
            let body = mk_spec_trace(a, p_s, p_e, p_o, x1, ax6, x5, afr, os);
            let all_56 = mk_forall_many(a, &[(5, p_le), (6, p_r)], body);
            mk_c_imp(a, h, all_56)
        };
        let rf2_raw = tp.ref_thm_concl(sh.forward_simulation_run_from, rf2_schema);
        let rf2_t = tp.inst_type(rf2_raw, vec![(0, ts), (1, tr2), (2, te), (3, to)]);
        let rf2_i = tp.inst_term(
            rf2_t,
            vec![(0, ts, vsi), (1, s_ty, vss), (2, tr2, vi2), (3, i2_ty, vs2), (4, abs2_ty, vabs2)],
        );
        let mid = mk_impl_run(tp.arena_mut(), tr1, te, to, vi1, vs1, vtr1);
        let mid_r = mk_fst(tp.arena_mut(), tr1, lo, mid);
        let mid_os = mk_snd(tp.arena_mut(), tr1, lo, mid);
        let mig_r = tp.arena_mut().mk_app(vmig, mid_r);
        let rf2_all = tp.mp(&l, rf2_i, a_sim2);
        let h_suffix_raw = tp.forall_elim_many(&l, rf2_all, &[vtr2, mig_r]);

        let mig_eq = tp.forall_elim(&l, a_mig, mid_r);
        let tail = mk_impl_run_from(tp.arena_mut(), tr2, te, to, vs2, mig_r, vtr2);
        let tail_r = mk_fst(tp.arena_mut(), tr2, lo, tail);
        let tail_os = mk_snd(tp.arena_mut(), tr2, lo, tail);
        let abs2_tail = tp.arena_mut().mk_app(vabs2, tail_r);
        let st_c = tp.arena_mut().mk_const(C_SPEC_TRACE, vec![ts, te, to]);
        let st_vss = tp.arena_mut().mk_app(st_c, vss);
        let r_tr2 = tp.refl(vtr2);
        let r_a2t = tp.refl(abs2_tail);
        let r_tos = tp.refl(tail_os);
        let sfx_eq = tp.app_many_eq(st_vss, &[mig_eq, r_tr2, r_a2t, r_tos]);
        let h_suffix = tp.eq_mp(sfx_eq, h_suffix_raw);

        let app_schema = {
            let a = tp.arena_mut();
            let p_s = a.ty_var(0);
            let p_e = a.ty_var(1);
            let p_o = a.ty_var(2);
            let p_le = ty_list(a, p_e);
            let p_lo = ty_list(a, p_o);
            let p_st = ty_spec_step(a, p_s, p_e, p_o);
            let x0 = a.mk_fvar(0, p_st);
            let x1 = a.mk_fvar(1, p_s);
            let x2 = a.mk_fvar(2, p_s);
            let x3 = a.mk_fvar(3, p_s);
            let x4 = a.mk_fvar(4, p_le);
            let x5 = a.mk_fvar(5, p_le);
            let x6 = a.mk_fvar(6, p_lo);
            let x7 = a.mk_fvar(7, p_lo);
            let h1 = mk_spec_trace(a, p_s, p_e, p_o, x0, x1, x4, x2, x6);
            let h2 = mk_spec_trace(a, p_s, p_e, p_o, x0, x2, x5, x3, x7);
            let at = mk_append(a, p_e, x4, x5);
            let ao = mk_append(a, p_o, x6, x7);
            let g = mk_spec_trace(a, p_s, p_e, p_o, x0, x1, at, x3, ao);
            let i2 = mk_c_imp(a, h2, g);
            mk_c_imp(a, h1, i2)
        };
        let app_raw = tp.ref_thm_concl(sh.spec_trace_append, app_schema);
        let app_t = tp.inst_type(app_raw, vec![(0, ts), (1, te), (2, to)]);
        let abs1_mid = tp.arena_mut().mk_app(vabs1, mid_r);
        let app_i = tp.inst_term(
            app_t,
            vec![
                (0, s_ty, vss),
                (1, ts, vsi),
                (2, ts, abs1_mid),
                (3, ts, abs2_tail),
                (4, le, vtr1),
                (5, le, vtr2),
                (6, lo, mid_os),
                (7, lo, tail_os),
            ],
        );
        let combined = tp.mp_many(&l, app_i, &[h_prefix, h_suffix]);

        let rwm_unf = run_with_migration_unfold_step(
            &mut tp, &sh, tr1, tr2, te, to, vi1, vs1, vs2, vmig, vtr1, vtr2,
        );
        let outs_all = mk_append(tp.arena_mut(), to, mid_os, tail_os);
        let fst_c2 = tp.arena_mut().mk_const(C_FST, vec![tr2, lo]);
        let snd_c2 = tp.arena_mut().mk_const(C_SND, vec![tr2, lo]);
        let fr1 = tp.app_eq(fst_c2, rwm_unf);
        let fr2 = tp.fst_pair_step(&l, tr2, lo, tail_r, outs_all);
        let fst_rwm = tp.trans(fr1, fr2);
        let sr1 = tp.app_eq(snd_c2, rwm_unf);
        let sr2 = tp.snd_pair_step(&l, tr2, lo, tail_r, outs_all);
        let snd_rwm = tp.trans(sr1, sr2);
        let abs2_fst = tp.app_eq(vabs2, fst_rwm);
        let app_tr = mk_append(tp.arena_mut(), te, vtr1, vtr2);
        let r_vsi = tp.refl(vsi);
        let r_apptr = tp.refl(app_tr);
        let abs2_fst_s = tp.sym(abs2_fst);
        let snd_rwm_s = tp.sym(snd_rwm);
        let eq_fin = tp.app_many_eq(st_vss, &[r_vsi, r_apptr, abs2_fst_s, snd_rwm_s]);
        let goal_th = tp.eq_mp(eq_fin, combined);

        let all_t12 = tp.forall_intro_many(&l, &[(9, le), (10, le)], goal_th);
        let _ = tp.disch_many(&l, &[h_sim1, h_sim2, h_mig], all_t12);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    sh.live_migration_trace_refines = {
        let mut a = TheoryArena::new();
        register_simulation_sigs(&mut a);
        let ts = a.ty_var(0);
        let tr1 = a.ty_var(1);
        let tr2 = a.ty_var(2);
        let te = a.ty_var(3);
        let to = a.ty_var(4);
        let le = ty_list(&mut a, te);
        let lo = ty_list(&mut a, to);
        let s_ty = ty_spec_step(&mut a, ts, te, to);
        let i1_ty = ty_impl_step(&mut a, tr1, te, to);
        let i2_ty = ty_impl_step(&mut a, tr2, te, to);
        let abs1_ty = a.ty_fun(tr1, ts);
        let abs2_ty = a.ty_fun(tr2, ts);
        let mig_ty = a.ty_fun(tr1, tr2);

        let vsi = a.mk_fvar(0, ts);
        let vss = a.mk_fvar(1, s_ty);
        let vi1 = a.mk_fvar(2, tr1);
        let vs1 = a.mk_fvar(3, i1_ty);
        let vi2 = a.mk_fvar(4, tr2);
        let vs2 = a.mk_fvar(5, i2_ty);
        let vabs1 = a.mk_fvar(6, abs1_ty);
        let vabs2 = a.mk_fvar(7, abs2_ty);
        let vmig = a.mk_fvar(8, mig_ty);
        let vtr1 = a.mk_fvar(9, le);
        let vtr2 = a.mk_fvar(10, le);

        let h_sim1 = mk_forward_sim(&mut a, ts, tr1, te, to, vsi, vss, vi1, vs1, vabs1);
        let h_sim2 = mk_forward_sim(&mut a, ts, tr2, te, to, vsi, vss, vi2, vs2, vabs2);
        let h_mig = {
            let kr = a.mk_fvar(11, tr1);
            let mr = a.mk_app(vmig, kr);
            let a2m = a.mk_app(vabs2, mr);
            let a1r = a.mk_app(vabs1, kr);
            let eq = a.mk_eq_typed(ts, a2m, a1r);
            mk_c_forall(&mut a, 11, tr1, eq)
        };
        let state_schema = {
            let rwm = mk_run_with_migration(&mut a, tr1, tr2, te, to, vi1, vs1, vs2, vmig, vtr1, vtr2);
            let fr = mk_fst(&mut a, tr2, lo, rwm);
            let afr = a.mk_app(vabs2, fr);
            let os = mk_snd(&mut a, tr2, lo, rwm);
            let app_tr = mk_append(&mut a, te, vtr1, vtr2);
            let body = mk_spec_trace(&mut a, ts, te, to, vss, vsi, app_tr, afr, os);
            let all_12 = mk_forall_many(&mut a, &[(9, le), (10, le)], body);
            let i3 = mk_c_imp(&mut a, h_mig, all_12);
            let i2 = mk_c_imp(&mut a, h_sim2, i3);
            mk_c_imp(&mut a, h_sim1, i2)
        };

        let mut tp = TheoryProof::new(&mut a);
        let a_s1 = tp.assume(h_sim1);
        let a_s2 = tp.assume(h_sim2);
        let a_mg = tp.assume(h_mig);
        let st_s = tp.ref_thm_concl(sh.live_migration_trace_refines_state, state_schema);
        let st_all = tp.mp_many(&l, st_s, &[a_s1, a_s2, a_mg]);
        let st_th = tp.forall_elim_many(&l, st_all, &[vtr1, vtr2]);

        let rwm = mk_run_with_migration(tp.arena_mut(), tr1, tr2, te, to, vi1, vs1, vs2, vmig, vtr1, vtr2);
        let fr = mk_fst(tp.arena_mut(), tr2, lo, rwm);
        let afr = tp.arena_mut().mk_app(vabs2, fr);
        let os = mk_snd(tp.arena_mut(), tr2, lo, rwm);
        let app_tr = mk_append(tp.arena_mut(), te, vtr1, vtr2);
        let ks_end = tp.arena_mut().mk_fvar(20, ts);
        let ex_body = mk_spec_trace(tp.arena_mut(), ts, te, to, vss, vsi, app_tr, ks_end, os);
        let ex_pred = mk_lam(tp.arena_mut(), 20, ts, ex_body);
        let ex_th = tp.exists_intro(&l, ts, ex_pred, afr, st_th);

        let allow_unf = allowed_trace_unfold_step(&mut tp, &sh, ts, te, to, vsi, vss, app_tr, os);
        let allow_th = tp.eq_mp_rev(allow_unf, ex_th);
        let all_12 = tp.forall_intro_many(&l, &[(9, le), (10, le)], allow_th);
        let _ = tp.disch_many(&l, &[h_sim1, h_sim2, h_mig], all_12);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // ---- 5. Deterministic Relational Forward Simulation & Live Migration Observation Equality ----
    sh.rel_forward_sim_run_from_obs_eq = {
        let mut a = TheoryArena::new();
        register_simulation_sigs(&mut a);
        let ta = a.ty_var(0);
        let tc = a.ty_var(1);
        let te = a.ty_var(2);
        let to = a.ty_var(3);
        let b = a.ty_bool();
        let le = ty_list(&mut a, te);
        let lo = ty_list(&mut a, to);
        let sa_ty = ty_impl_step(&mut a, ta, te, to);
        let sc_ty = ty_impl_step(&mut a, tc, te, to);
        let rel_ty = {
            let cb = a.ty_fun(tc, b);
            a.ty_fun(ta, cb)
        };

        let vsa = a.mk_fvar(0, sa_ty);
        let vsc = a.mk_fvar(1, sc_ty);
        let vrel = a.mk_fvar(2, rel_ty);
        let vtr = a.mk_fvar(3, le);
        let va = a.mk_fvar(4, ta);
        let vc = a.mk_fvar(5, tc);
        let ve = a.mk_fvar(6, te);
        let ves = a.mk_fvar(7, le);

        let ka = a.mk_fvar(10, ta);
        let kc = a.mk_fvar(11, tc);
        let ke = a.mk_fvar(12, te);
        let r_kc = mk_app2(&mut a, vrel, ka, kc);
        let s_a = mk_app2(&mut a, vsa, ka, ke);
        let s_c = mk_app2(&mut a, vsc, kc, ke);
        let na_k = mk_fst(&mut a, ta, to, s_a);
        let nc_k = mk_fst(&mut a, tc, to, s_c);
        let oa_k = mk_snd(&mut a, ta, to, s_a);
        let oc_k = mk_snd(&mut a, tc, to, s_c);
        let r_next_k = mk_app2(&mut a, vrel, na_k, nc_k);
        let o_eq_k = a.mk_eq_typed(to, oa_k, oc_k);
        let post_k = mk_c_and(&mut a, r_next_k, o_eq_k);
        let imp_k = mk_c_imp(&mut a, r_kc, post_k);
        let h_step = mk_forall_many(&mut a, &[(10, ta), (11, tc), (12, te)], imp_k);

        let r_ac = mk_app2(&mut a, vrel, va, vc);
        let rf_a_tr = mk_impl_run_from(&mut a, ta, te, to, vsa, va, vtr);
        let rf_c_tr = mk_impl_run_from(&mut a, tc, te, to, vsc, vc, vtr);
        let os_a_tr = mk_snd(&mut a, ta, lo, rf_a_tr);
        let os_c_tr = mk_snd(&mut a, tc, lo, rf_c_tr);
        let eq_tr = a.mk_eq_typed(lo, os_a_tr, os_c_tr);
        let imp_tr = mk_c_imp(&mut a, r_ac, eq_tr);
        let p_body = mk_forall_many(&mut a, &[(4, ta), (5, tc)], imp_tr);
        let pred = mk_lam(&mut a, 3, le, p_body);

        let mut tp = TheoryProof::new(&mut a);
        let a_h = tp.assume(h_step);

        let nil_e = mk_nil(tp.arena_mut(), te);
        let nil_o = mk_nil(tp.arena_mut(), to);
        let snd_a = tp.arena_mut().mk_const(C_SND, vec![ta, lo]);
        let snd_c = tp.arena_mut().mk_const(C_SND, vec![tc, lo]);

        // Base: NIL
        let rfn_a = impl_run_from_nil_step(&mut tp, &sh, ta, te, to, vsa, va);
        let sa1 = tp.app_eq(snd_a, rfn_a);
        let sa2 = tp.snd_pair_step(&l, ta, lo, va, nil_o);
        let sn_a = tp.trans(sa1, sa2);
        let rfn_c = impl_run_from_nil_step(&mut tp, &sh, tc, te, to, vsc, vc);
        let sc1 = tp.app_eq(snd_c, rfn_c);
        let sc2 = tp.snd_pair_step(&l, tc, lo, vc, nil_o);
        let sn_c = tp.trans(sc1, sc2);
        let sn_c_s = tp.sym(sn_c);
        let eq_nil = tp.trans(sn_a, sn_c_s);
        let d_nil = tp.disch(&l, r_ac, eq_nil);
        let base_body = tp.forall_intro_many(&l, &[(4, ta), (5, tc)], d_nil);
        let b_pnil = tp.beta(pred, nil_e);
        let p_nil = tp.eq_mp_rev(b_pnil, base_body);

        // Step: CONS ve ves
        let pt_app = tp.arena_mut().mk_app(pred, ves);
        let a_pt = tp.assume(pt_app);
        let b_pt = tp.beta(pred, ves);
        let ih = tp.eq_mp(b_pt, a_pt);
        let a_rac = tp.assume(r_ac);

        let st_i = tp.forall_elim_many(&l, a_h, &[va, vc, ve]);
        let post = tp.mp(&l, st_i, a_rac);
        let r_next = tp.conj_l(&l, post);
        let obs_eq = tp.conj_r(&l, post);

        let sa_ae = mk_app2(tp.arena_mut(), vsa, va, ve);
        let sc_ce = mk_app2(tp.arena_mut(), vsc, vc, ve);
        let na = mk_fst(tp.arena_mut(), ta, to, sa_ae);
        let nc = mk_fst(tp.arena_mut(), tc, to, sc_ce);
        let oa = mk_snd(tp.arena_mut(), ta, to, sa_ae);
        let oc = mk_snd(tp.arena_mut(), tc, to, sc_ce);
        let ih_i = tp.forall_elim_many(&l, ih, &[na, nc]);
        let tail_eq = tp.mp(&l, ih_i, r_next);

        let cons_o = tp.arena_mut().mk_const(C_CONS, vec![to]);
        let cons_eq = tp.app2_eq(cons_o, obs_eq, tail_eq);

        let rr_a = mk_impl_run_from(tp.arena_mut(), ta, te, to, vsa, na, ves);
        let rr_af = mk_fst(tp.arena_mut(), ta, lo, rr_a);
        let rr_as = mk_snd(tp.arena_mut(), ta, lo, rr_a);
        let rr_ac = mk_cons(tp.arena_mut(), to, oa, rr_as);
        let rfc_a = impl_run_from_cons_step(&mut tp, &sh, ta, te, to, vsa, va, ve, ves);
        let sca1 = tp.app_eq(snd_a, rfc_a);
        let sca2 = tp.snd_pair_step(&l, ta, lo, rr_af, rr_ac);
        let sc_a = tp.trans(sca1, sca2);

        let rr_c = mk_impl_run_from(tp.arena_mut(), tc, te, to, vsc, nc, ves);
        let rr_cf = mk_fst(tp.arena_mut(), tc, lo, rr_c);
        let rr_cs = mk_snd(tp.arena_mut(), tc, lo, rr_c);
        let rr_cc = mk_cons(tp.arena_mut(), to, oc, rr_cs);
        let rfc_c = impl_run_from_cons_step(&mut tp, &sh, tc, te, to, vsc, vc, ve, ves);
        let scc1 = tp.app_eq(snd_c, rfc_c);
        let scc2 = tp.snd_pair_step(&l, tc, lo, rr_cf, rr_cc);
        let sc_c = tp.trans(scc1, scc2);
        let sc_c_s = tp.sym(sc_c);

        let step_eq = tp.trans_chain(&[sc_a, cons_eq, sc_c_s]);
        let d_st = tp.disch(&l, r_ac, step_eq);
        let step_body = tp.forall_intro_many(&l, &[(4, ta), (5, tc)], d_st);
        let c_e = mk_cons(tp.arena_mut(), te, ve, ves);
        let b_pcet = tp.beta(pred, c_e);
        let p_cet = tp.eq_mp_rev(b_pcet, step_body);
        let d_pt = tp.disch(&l, pt_app, p_cet);
        let all_step = tp.forall_intro_many(&l, &[(6, te), (7, le)], d_pt);

        let all_tr = list_induction_step(&mut tp, &nl, te, pred, p_nil, all_step);
        let _ = tp.disch(&l, h_step, all_tr);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    sh.rel_forward_sim_obs_eq = {
        let mut a = TheoryArena::new();
        register_simulation_sigs(&mut a);
        let ta = a.ty_var(0);
        let tc = a.ty_var(1);
        let te = a.ty_var(2);
        let to = a.ty_var(3);
        let b = a.ty_bool();
        let le = ty_list(&mut a, te);
        let lo = ty_list(&mut a, to);
        let sa_ty = ty_impl_step(&mut a, ta, te, to);
        let sc_ty = ty_impl_step(&mut a, tc, te, to);
        let rel_ty = {
            let cb = a.ty_fun(tc, b);
            a.ty_fun(ta, cb)
        };

        let via = a.mk_fvar(0, ta);
        let vsa = a.mk_fvar(1, sa_ty);
        let vic = a.mk_fvar(2, tc);
        let vsc = a.mk_fvar(3, sc_ty);
        let vrel = a.mk_fvar(4, rel_ty);
        let vtr = a.mk_fvar(5, le);

        let hyp = mk_rel_forward_sim(&mut a, ta, tc, te, to, via, vsa, vic, vsc, vrel);
        let rf_unf_schema = {
            let r_init = mk_app2(&mut a, vrel, via, vic);
            let va = a.mk_fvar(5, ta);
            let vc = a.mk_fvar(6, tc);
            let ve = a.mk_fvar(7, te);
            let r_ac = mk_app2(&mut a, vrel, va, vc);
            let s_a = mk_app2(&mut a, vsa, va, ve);
            let s_c = mk_app2(&mut a, vsc, vc, ve);
            let na = mk_fst(&mut a, ta, to, s_a);
            let nc = mk_fst(&mut a, tc, to, s_c);
            let oa = mk_snd(&mut a, ta, to, s_a);
            let oc = mk_snd(&mut a, tc, to, s_c);
            let r_next = mk_app2(&mut a, vrel, na, nc);
            let o_eq = a.mk_eq_typed(to, oa, oc);
            let post = mk_c_and(&mut a, r_next, o_eq);
            let imp = mk_c_imp(&mut a, r_ac, post);
            let all_st = mk_forall_many(&mut a, &[(5, ta), (6, tc), (7, te)], imp);
            let rhs = mk_c_and(&mut a, r_init, all_st);
            a.mk_eq_typed(b, hyp, rhs)
        };
        let rf_obs_schema = mk_rel_obs_run_from_schema(&mut a);

        let mut tp = TheoryProof::new(&mut a);
        let a_h = tp.assume(hyp);
        let unf_s = tp.ref_thm_concl(sh.rel_forward_sim_unfold, rf_unf_schema);
        let unf = tp.eq_mp(unf_s, a_h);
        let h_init = tp.conj_l(&l, unf);
        let h_step = tp.conj_r(&l, unf);

        let rf_obs_raw = tp.ref_thm_concl(sh.rel_forward_sim_run_from_obs_eq, rf_obs_schema);
        let rf_obs_i = tp.inst_term(rf_obs_raw, vec![(0, sa_ty, vsa), (1, sc_ty, vsc), (2, rel_ty, vrel)]);
        let obs_all = tp.mp(&l, rf_obs_i, h_step);
        let obs_imp = tp.forall_elim_many(&l, obs_all, &[vtr, via, vic]);
        let obs_rf = tp.mp(&l, obs_imp, h_init);

        let snd_a = tp.arena_mut().mk_const(C_SND, vec![ta, lo]);
        let snd_c = tp.arena_mut().mk_const(C_SND, vec![tc, lo]);
        let ua_in = impl_run_unfold_step(&mut tp, &sh, ta, te, to, via, vsa, vtr);
        let uc_in = impl_run_unfold_step(&mut tp, &sh, tc, te, to, vic, vsc, vtr);
        let ua = tp.app_eq(snd_a, ua_in);
        let uc = tp.app_eq(snd_c, uc_in);
        let uc_s = tp.sym(uc);
        let obs_eq = tp.trans_chain(&[ua, obs_rf, uc_s]);
        let all_tr = tp.forall_intro(&l, 5, le, obs_eq);
        let _ = tp.disch(&l, hyp, all_tr);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    sh.det_live_migration_obs_eq = {
        let mut a = TheoryArena::new();
        register_simulation_sigs(&mut a);
        let tr1 = a.ty_var(0);
        let tr2 = a.ty_var(1);
        let te = a.ty_var(2);
        let to = a.ty_var(3);
        let b = a.ty_bool();
        let le = ty_list(&mut a, te);
        let lo = ty_list(&mut a, to);
        let s1_ty = ty_impl_step(&mut a, tr1, te, to);
        let s2_ty = ty_impl_step(&mut a, tr2, te, to);
        let mig_ty = a.ty_fun(tr1, tr2);
        let rel_ty = {
            let cb = a.ty_fun(tr2, b);
            a.ty_fun(tr1, cb)
        };

        let vi1 = a.mk_fvar(0, tr1);
        let vs1 = a.mk_fvar(1, s1_ty);
        let vs2 = a.mk_fvar(2, s2_ty);
        let vmig = a.mk_fvar(3, mig_ty);
        let vrel = a.mk_fvar(4, rel_ty);
        let vtr1 = a.mk_fvar(5, le);
        let vtr2 = a.mk_fvar(6, le);

        let h_step = {
            let ka = a.mk_fvar(10, tr1);
            let kc = a.mk_fvar(11, tr2);
            let ke = a.mk_fvar(12, te);
            let r_ac = mk_app2(&mut a, vrel, ka, kc);
            let s_a = mk_app2(&mut a, vs1, ka, ke);
            let s_c = mk_app2(&mut a, vs2, kc, ke);
            let na = mk_fst(&mut a, tr1, to, s_a);
            let nc = mk_fst(&mut a, tr2, to, s_c);
            let oa = mk_snd(&mut a, tr1, to, s_a);
            let oc = mk_snd(&mut a, tr2, to, s_c);
            let r_n = mk_app2(&mut a, vrel, na, nc);
            let oe = a.mk_eq_typed(to, oa, oc);
            let post = mk_c_and(&mut a, r_n, oe);
            let imp = mk_c_imp(&mut a, r_ac, post);
            mk_forall_many(&mut a, &[(10, tr1), (11, tr2), (12, te)], imp)
        };
        let h_mig = {
            let kr = a.mk_fvar(13, tr1);
            let mr = a.mk_app(vmig, kr);
            let r_km = mk_app2(&mut a, vrel, kr, mr);
            mk_c_forall(&mut a, 13, tr1, r_km)
        };
        let rf_obs_schema = mk_rel_obs_run_from_schema(&mut a);

        let mut tp = TheoryProof::new(&mut a);
        let a_st = tp.assume(h_step);
        let a_mg = tp.assume(h_mig);

        let mid = mk_impl_run(tp.arena_mut(), tr1, te, to, vi1, vs1, vtr1);
        let mid_r = mk_fst(tp.arena_mut(), tr1, lo, mid);
        let mid_os = mk_snd(tp.arena_mut(), tr1, lo, mid);
        let mig_r = tp.arena_mut().mk_app(vmig, mid_r);
        let tail2 = mk_impl_run_from(tp.arena_mut(), tr2, te, to, vs2, mig_r, vtr2);
        let tail2_r = mk_fst(tp.arena_mut(), tr2, lo, tail2);
        let tail2_os = mk_snd(tp.arena_mut(), tr2, lo, tail2);
        let rwm_unf = run_with_migration_unfold_step(
            &mut tp, &sh, tr1, tr2, te, to, vi1, vs1, vs2, vmig, vtr1, vtr2,
        );
        let snd_2 = tp.arena_mut().mk_const(C_SND, vec![tr2, lo]);
        let outs_lhs = mk_append(tp.arena_mut(), to, mid_os, tail2_os);
        let l1 = tp.app_eq(snd_2, rwm_unf);
        let l2 = tp.snd_pair_step(&l, tr2, lo, tail2_r, outs_lhs);
        let lhs_red = tp.trans(l1, l2);

        let rf_obs_raw = tp.ref_thm_concl(sh.rel_forward_sim_run_from_obs_eq, rf_obs_schema);
        let rf_obs_i = tp.inst_term(rf_obs_raw, vec![(0, s1_ty, vs1), (1, s2_ty, vs2), (2, rel_ty, vrel)]);
        let obs_all = tp.mp(&l, rf_obs_i, a_st);
        let obs_imp = tp.forall_elim_many(&l, obs_all, &[vtr2, mid_r, mig_r]);
        let r_mid_mig = tp.forall_elim(&l, a_mg, mid_r);
        let tail1_eq_tail2 = tp.mp(&l, obs_imp, r_mid_mig);

        let run_u1 = impl_run_unfold_step(&mut tp, &sh, tr1, te, to, vi1, vs1, vtr1);
        let app_tr = mk_append(tp.arena_mut(), te, vtr1, vtr2);
        let run_u_all = impl_run_unfold_step(&mut tp, &sh, tr1, te, to, vi1, vs1, app_tr);

        let fst_1 = tp.arena_mut().mk_const(C_FST, vec![tr1, lo]);
        let snd_1 = tp.arena_mut().mk_const(C_SND, vec![tr1, lo]);
        let irf_1 = tp.arena_mut().mk_const(C_IMPL_RUN_FROM, vec![tr1, te, to]);
        let irf_s1 = tp.arena_mut().mk_app(irf_1, vs1);
        let app_o = tp.arena_mut().mk_const(C_APPEND, vec![to]);

        let mid_os_eq = tp.app_eq(snd_1, run_u1);
        let mid_r_eq = tp.app_eq(fst_1, run_u1);
        let r_tr2 = tp.refl(vtr2);
        let tail1_in = tp.app_many_eq(irf_s1, &[mid_r_eq, r_tr2]);
        let tail1_unf_eq = tp.app_eq(snd_1, tail1_in);
        let tail2_eq_1 = tp.sym(tail1_eq_tail2);
        let tail2_eq_rf = tp.trans(tail2_eq_1, tail1_unf_eq);
        let app_eq = tp.app2_eq(app_o, mid_os_eq, tail2_eq_rf);
        let lhs_to_rf = tp.trans(lhs_red, app_eq);

        let irfa_schema = {
            let a = tp.arena_mut();
            let r0 = a.ty_var(0);
            let e1 = a.ty_var(1);
            let o2 = a.ty_var(2);
            let imp0 = ty_impl_step(a, r0, e1, o2);
            let le1 = ty_list(a, e1);
            let lo2 = ty_list(a, o2);
            let x0 = a.mk_fvar(0, imp0);
            let x1 = a.mk_fvar(1, le1);
            let x2 = a.mk_fvar(2, le1);
            let x3 = a.mk_fvar(3, r0);
            let at = mk_append(a, e1, x1, x2);
            let rf_at = mk_impl_run_from(a, r0, e1, o2, x0, x3, at);
            let lhs = mk_snd(a, r0, lo2, rf_at);
            let r1 = mk_impl_run_from(a, r0, e1, o2, x0, x3, x1);
            let os1 = mk_snd(a, r0, lo2, r1);
            let f_r1 = mk_fst(a, r0, lo2, r1);
            let r2 = mk_impl_run_from(a, r0, e1, o2, x0, f_r1, x2);
            let os2 = mk_snd(a, r0, lo2, r2);
            let rhs = mk_append(a, o2, os1, os2);
            let body = a.mk_eq_typed(lo2, lhs, rhs);
            mk_forall_many(a, &[(2, le1), (1, le1), (3, r0)], body)
        };
        let irfa_raw = tp.ref_thm_concl(sh.impl_run_from_append, irfa_schema);
        let irfa_t = tp.inst_type(irfa_raw, vec![(0, tr1), (1, te), (2, to)]);
        let irfa_i = tp.inst_term(irfa_t, vec![(0, s1_ty, vs1)]);
        let app_eq_rf = tp.forall_elim_many(&l, irfa_i, &[vtr2, vtr1, vi1]);
        let app_eq_rf_s = tp.sym(app_eq_rf);
        let snd_u_all = tp.app_eq(snd_1, run_u_all);
        let snd_u_all_s = tp.sym(snd_u_all);
        let eq_final = tp.trans_chain(&[lhs_to_rf, app_eq_rf_s, snd_u_all_s]);
        let all_t12 = tp.forall_intro_many(&l, &[(5, le), (6, le)], eq_final);
        let _ = tp.disch_many(&l, &[h_step, h_mig], all_t12);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // ---- 6. Section 2: Underspecification (`choose`) Illustration ----
    let mk_choose_rhs = |a: &mut HolArena| {
        let u = ty_unit(a);
        let b = a.ty_bool();
        let ct = mk_c_true(a);
        let l4 = a.mk_abs(b, ct);
        let l3 = a.mk_abs(u, l4);
        let l2 = a.mk_abs(u, l3);
        a.mk_abs(u, l2)
    };
    sh.choose_bool_step_def = admit_or_reuse_def_const(
        core,
        C_CHOOSE_BOOL_STEP,
        0,
        register_simulation_sigs,
        mk_choose_rhs,
    )?;
    sh.choose_bool_step_unfold = admit_unfold_eq(
        core,
        C_CHOOSE_BOOL_STEP,
        0,
        sh.choose_bool_step_def,
        |a| {
            let u = ty_unit(a);
            vec![u, u, u, a.ty_bool()]
        },
        register_simulation_sigs,
        mk_choose_rhs,
    )?;

    sh.always_false_step_def = admit_or_reuse_def_const(
        core,
        C_ALWAYS_FALSE_STEP,
        0,
        register_simulation_sigs,
        |a| {
            let u = ty_unit(a);
            let b = a.ty_bool();
            let uv = mk_unit_val(a);
            let cf = mk_c_false(a);
            let pr = mk_pair(a, u, b, uv, cf);
            let l2 = a.mk_abs(u, pr);
            a.mk_abs(u, l2)
        },
    )?;

    sh.always_true_step_def = admit_or_reuse_def_const(
        core,
        C_ALWAYS_TRUE_STEP,
        0,
        register_simulation_sigs,
        |a| {
            let u = ty_unit(a);
            let b = a.ty_bool();
            let uv = mk_unit_val(a);
            let ct = mk_c_true(a);
            let pr = mk_pair(a, u, b, uv, ct);
            let l2 = a.mk_abs(u, pr);
            a.mk_abs(u, l2)
        },
    )?;

    sh.underspec_choose_allows_distinct_refinements = {
        let mut a = TheoryArena::new();
        register_simulation_sigs(&mut a);
        let u = ty_unit(&mut a);
        let b = a.ty_bool();
        let lu = ty_list(&mut a, u);
        let uv = mk_unit_val(&mut a);
        let x0 = a.mk_fvar(0, u);
        let id_u = mk_lam(&mut a, 0, u, x0);
        let choose_c = a.mk_const0(C_CHOOSE_BOOL_STEP);
        let af_c = a.mk_const0(C_ALWAYS_FALSE_STEP);
        let at_c = a.mk_const0(C_ALWAYS_TRUE_STEP);
        let vtr = a.mk_fvar(1, lu);

        let choose_unf_schema = {
            let s0 = a.mk_fvar(0, u);
            let e1 = a.mk_fvar(1, u);
            let s2 = a.mk_fvar(2, u);
            let o3 = a.mk_fvar(3, b);
            let lhs = mk_app_many(&mut a, choose_c, &[s0, e1, s2, o3]);
            let ct = mk_c_true(&mut a);
            a.mk_eq_typed(b, lhs, ct)
        };

        let mut tp = TheoryProof::new(&mut a);
        let tr_th = tp.truth(&l);
        let ch_unf_r = tp.ref_thm_concl(sh.choose_bool_step_unfold, choose_unf_schema);

        let prove_arm = |tp: &mut TheoryProof<'_>, impl_step: TermId| -> Step {
            let init_eq = tp.beta(id_u, uv);
            let vr = tp.arena_mut().mk_fvar(5, u);
            let ve = tp.arena_mut().mk_fvar(6, u);
            let ar = tp.arena_mut().mk_app(id_u, vr);
            let sr = mk_app2(tp.arena_mut(), impl_step, vr, ve);
            let nr = mk_fst(tp.arena_mut(), u, b, sr);
            let anr = tp.arena_mut().mk_app(id_u, nr);
            let oo = mk_snd(tp.arena_mut(), u, b, sr);
            let ch_eq = tp.inst_term(ch_unf_r, vec![(0, u, ar), (1, u, ve), (2, u, anr), (3, b, oo)]);
            let st_ok = tp.eq_mp_rev(ch_eq, tr_th);
            let step_sim = tp.forall_intro_many(&l, &[(5, u), (6, u)], st_ok);
            let both = tp.conj(&l, init_eq, step_sim);
            let fsim_unf = forward_sim_unfold_step(tp, &sh, u, u, u, b, uv, choose_c, uv, impl_step, id_u);
            let fsim = tp.eq_mp_rev(fsim_unf, both);
            let all_ref = forward_sim_trace_refines_step(tp, &sh, u, u, u, b, uv, choose_c, uv, impl_step, id_u, fsim);
            tp.forall_elim(&l, all_ref, vtr)
        };

        let arm_f = prove_arm(&mut tp, af_c);
        let arm_t = prove_arm(&mut tp, at_c);
        let both = tp.conj(&l, arm_f, arm_t);
        let _ = tp.forall_intro(&l, 1, lu, both);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    Ok(sh)
}

#[cfg(test)]
mod tests {
    use std::fs;
    use std::sync::atomic::{AtomicU64, Ordering};

    use holw_core::core::Core;
    use holw_core::relation::ALLOWED_FOUNDATIONAL_AXIOMS;

    use super::admit_simulation;

    static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

    #[test]
    fn generic_simulation_and_live_migration_admit_and_replay_from_genesis() {
        let n = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "archive_theories_sim_{}_{n}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);

        let mut core = Core::open(&dir).expect("open cas");
        let h1 = admit_simulation(&mut core).expect("admit simulation");
        let h2 = admit_simulation(&mut core).expect("idempotent simulation");
        assert_eq!(h1, h2);

        for entry in core.entries() {
            assert_eq!(entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS, 0);
        }

        let replayed = Core::replay(&dir).expect("replay simulation from genesis");
        assert_eq!(replayed.entries().len(), core.entries().len());
        let _ = fs::remove_dir_all(&dir);
    }
}
