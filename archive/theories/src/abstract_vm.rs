//! Pure `0x07` generic fuel-bounded stepping machine (`step_n`, `is_halted`,
//! `run_halted`, functional step composition) with proved zero-fuel identity,
//! determinism, fuel composition, halted stability, fuel monotonicity, and
//! inductive invariant preservation (`archive/theories/src/abstract_vm.rs`,
//! ID block `0x3017_xxxx`).
//!
//! Every definition is conservative (`DefConst`), polymorphic in the state
//! type `'0`, and every theorem replays with `used_axioms <= 0x07` and zero
//! panicking constructs in non-test code.

use holw_core::core::Core;
use holw_core::hol::{ConstSig, HolArena, TermId, TypeId};
use holw_core::sha256::Hash;
use holw_sdk::mk_c_imp;

use crate::godel_switch::{mk_nat_add, mk_nat_le, mk_nat_rec};
use crate::logic::{
    mk_app2, mk_app3, mk_app_many, mk_c_cond, mk_c_forall, mk_lam, mk_lam_many, TheoryArena, C_COND,
};
use crate::nat_list::{mk_nat_suc, mk_nat_zero, ty_nat};
use crate::proof_combinators::{
    admit_def_const_safe, admit_factored_thm, admit_proof_combinators, admit_unfold_safe,
    register_proof_combinator_sigs, ty_fun_many, CombError, ProofCombinatorHashes,
};

// ============================================================================
// Dedicated Constant ID Block (`0x3017_0000..=0x3017_FFFF`)
// ============================================================================

pub const C_VM_STEP_N: u32 = 0x3017_0001;
pub const C_VM_IS_HALTED: u32 = 0x3017_0002;
pub const C_VM_STEP_HALTED: u32 = 0x3017_0003;
pub const C_VM_RUN_HALTED: u32 = 0x3017_0004;
pub const C_VM_STEP_COMPOSE: u32 = 0x3017_0005;
pub const C_VM_STEP_N_FN: u32 = 0x3017_0006;

// ============================================================================
// Admitted Hash Catalog
// ============================================================================

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct AbstractVmHashes {
    pub pc: ProofCombinatorHashes,

    pub step_n_def: Hash,
    pub step_n_unfold: Hash,
    pub is_halted_def: Hash,
    pub is_halted_unfold: Hash,
    pub step_halted_def: Hash,
    pub step_halted_unfold: Hash,
    pub run_halted_def: Hash,
    pub run_halted_unfold: Hash,
    pub step_compose_def: Hash,
    pub step_compose_unfold: Hash,
    pub step_n_fn_def: Hash,
    pub step_n_fn_unfold: Hash,

    // Core fuel-bounded stepping theorems
    pub step_n_zero: Hash,
    pub step_n_suc: Hash,
    pub step_n_one: Hash,
    pub step_n_suc_inner: Hash,
    pub step_n_det: Hash,
    pub step_n_compose: Hash,
    pub step_n_fn_compose: Hash,
    pub step_n_halted_stable: Hash,
    pub step_n_fuel_mono: Hash,
    pub step_halted_is_halted: Hash,
    pub run_halted_zero: Hash,
    pub run_halted_compose: Hash,
    pub run_halted_stable: Hash,
    pub run_halted_fuel_mono: Hash,
    pub step_n_inv: Hash,
}

// ============================================================================
// Term Constructors & Signature Registration
// ============================================================================

pub fn mk_vm_step_n(a: &mut HolArena, st_ty: TypeId, f: TermId, s: TermId, fuel: TermId) -> TermId {
    let c = a.mk_const(C_VM_STEP_N, vec![st_ty]);
    mk_app3(a, c, f, s, fuel)
}

pub fn mk_vm_is_halted(a: &mut HolArena, st_ty: TypeId, f: TermId, s: TermId) -> TermId {
    let c = a.mk_const(C_VM_IS_HALTED, vec![st_ty]);
    mk_app2(a, c, f, s)
}

pub fn mk_vm_step_halted(
    a: &mut HolArena,
    st_ty: TypeId,
    halted: TermId,
    f: TermId,
    s: TermId,
) -> TermId {
    let c = a.mk_const(C_VM_STEP_HALTED, vec![st_ty]);
    mk_app3(a, c, halted, f, s)
}

pub fn mk_vm_run_halted(
    a: &mut HolArena,
    st_ty: TypeId,
    halted: TermId,
    f: TermId,
    s: TermId,
    fuel: TermId,
) -> TermId {
    let c = a.mk_const(C_VM_RUN_HALTED, vec![st_ty]);
    mk_app_many(a, c, &[halted, f, s, fuel])
}

pub fn mk_vm_step_compose(
    a: &mut HolArena,
    st_ty: TypeId,
    g: TermId,
    f: TermId,
    s: TermId,
) -> TermId {
    let c = a.mk_const(C_VM_STEP_COMPOSE, vec![st_ty]);
    mk_app3(a, c, g, f, s)
}

pub fn mk_vm_step_n_fn(a: &mut HolArena, st_ty: TypeId, f: TermId, fuel: TermId) -> TermId {
    let c = a.mk_const(C_VM_STEP_N_FN, vec![st_ty]);
    mk_app2(a, c, f, fuel)
}

pub fn register_abstract_vm_sigs(a: &mut TheoryArena) {
    register_proof_combinator_sigs(a);
    let b = a.ty_bool();
    let nat = ty_nat(a);
    let tv0 = a.ty_var(0);
    let f_ty = a.ty_fun(tv0, tv0);
    let h_ty = a.ty_fun(tv0, b);

    let step_n_ty = ty_fun_many(a, &[f_ty, tv0, nat], tv0);
    let is_halted_ty = ty_fun_many(a, &[f_ty, tv0], b);
    let step_halted_ty = ty_fun_many(a, &[h_ty, f_ty, tv0], tv0);
    let run_halted_ty = ty_fun_many(a, &[h_ty, f_ty, tv0, nat], tv0);
    let step_compose_ty = ty_fun_many(a, &[f_ty, f_ty, tv0], tv0);
    let step_n_fn_ty = ty_fun_many(a, &[f_ty, nat, tv0], tv0);

    a.consts
        .entry(C_VM_STEP_N)
        .or_insert(ConstSig { ty_arity: 1, ty: step_n_ty });
    a.consts
        .entry(C_VM_IS_HALTED)
        .or_insert(ConstSig { ty_arity: 1, ty: is_halted_ty });
    a.consts
        .entry(C_VM_STEP_HALTED)
        .or_insert(ConstSig { ty_arity: 1, ty: step_halted_ty });
    a.consts
        .entry(C_VM_RUN_HALTED)
        .or_insert(ConstSig { ty_arity: 1, ty: run_halted_ty });
    a.consts
        .entry(C_VM_STEP_COMPOSE)
        .or_insert(ConstSig { ty_arity: 1, ty: step_compose_ty });
    a.consts
        .entry(C_VM_STEP_N_FN)
        .or_insert(ConstSig { ty_arity: 1, ty: step_n_fn_ty });
}

// ============================================================================
// Main Admission Entry Point
// ============================================================================

/// Admits the generic pure `0x07` fuel-bounded abstract stepping machine
/// theory and all stepping/determinism/composition/halted-stability theorems.
pub fn admit_abstract_vm_theory(core: &mut Core) -> Result<AbstractVmHashes, CombError> {
    let pc = admit_proof_combinators(core)?;
    admit_abstract_vm_theory_with_pc(core, pc)
}

pub fn admit_abstract_vm_theory_with_pc(
    core: &mut Core,
    pc: ProofCombinatorHashes,
) -> Result<AbstractVmHashes, CombError> {
    let na = pc.na;
    let l = na.nl.logic;

    // 1. Conservative Definitions
    let mk_step_n_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let tv0 = a.ty_var(0);
        let f_ty = a.ty_fun(tv0, tv0);
        let vf = a.mk_fvar(0, f_ty);
        let vs = a.mk_fvar(1, tv0);
        let vn = a.mk_fvar(2, nat);
        let vcur = a.mk_fvar(4, tv0);
        let __h1 = a.mk_app(vf, vcur);
        let step_lam = mk_lam_many(a, &[(3, nat), (4, tv0)], __h1);
        let body = mk_nat_rec(a, tv0, vs, step_lam, vn);
        Ok(mk_lam_many(a, &[(0, f_ty), (1, tv0), (2, nat)], body))
    };
    let step_n_def = admit_def_const_safe(core, C_VM_STEP_N, 1, register_abstract_vm_sigs, mk_step_n_rhs)?;
    let step_n_unfold = admit_unfold_safe(
        core,
        C_VM_STEP_N,
        1,
        step_n_def,
        |a| {
            let tv0 = a.ty_var(0);
            vec![a.ty_fun(tv0, tv0), tv0, ty_nat(a)]
        },
        register_abstract_vm_sigs,
        mk_step_n_rhs,
    )?;

    let mk_is_halted_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let tv0 = a.ty_var(0);
        let f_ty = a.ty_fun(tv0, tv0);
        let vf = a.mk_fvar(0, f_ty);
        let vs = a.mk_fvar(1, tv0);
        let __h2 = a.mk_app(vf, vs);
        let body = a.mk_eq_typed(tv0, __h2, vs);
        Ok(mk_lam_many(a, &[(0, f_ty), (1, tv0)], body))
    };
    let is_halted_def =
        admit_def_const_safe(core, C_VM_IS_HALTED, 1, register_abstract_vm_sigs, mk_is_halted_rhs)?;
    let is_halted_unfold = admit_unfold_safe(
        core,
        C_VM_IS_HALTED,
        1,
        is_halted_def,
        |a| {
            let tv0 = a.ty_var(0);
            vec![a.ty_fun(tv0, tv0), tv0]
        },
        register_abstract_vm_sigs,
        mk_is_halted_rhs,
    )?;

    let mk_step_halted_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let b = a.ty_bool();
        let tv0 = a.ty_var(0);
        let h_ty = a.ty_fun(tv0, b);
        let f_ty = a.ty_fun(tv0, tv0);
        let vh = a.mk_fvar(0, h_ty);
        let vf = a.mk_fvar(1, f_ty);
        let vs = a.mk_fvar(2, tv0);
        let __h3 = a.mk_app(vh, vs);
        let __h4 = a.mk_app(vf, vs);
        let body = mk_c_cond(a, tv0, __h3, vs, __h4);
        Ok(mk_lam_many(a, &[(0, h_ty), (1, f_ty), (2, tv0)], body))
    };
    let step_halted_def = admit_def_const_safe(
        core,
        C_VM_STEP_HALTED,
        1,
        register_abstract_vm_sigs,
        mk_step_halted_rhs,
    )?;
    let step_halted_unfold = admit_unfold_safe(
        core,
        C_VM_STEP_HALTED,
        1,
        step_halted_def,
        |a| {
            let b = a.ty_bool();
            let tv0 = a.ty_var(0);
            vec![a.ty_fun(tv0, b), a.ty_fun(tv0, tv0), tv0]
        },
        register_abstract_vm_sigs,
        mk_step_halted_rhs,
    )?;

    let mk_run_halted_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let b = a.ty_bool();
        let nat = ty_nat(a);
        let tv0 = a.ty_var(0);
        let h_ty = a.ty_fun(tv0, b);
        let f_ty = a.ty_fun(tv0, tv0);
        let vh = a.mk_fvar(0, h_ty);
        let vf = a.mk_fvar(1, f_ty);
        let vs = a.mk_fvar(2, tv0);
        let vn = a.mk_fvar(3, nat);
        let sh_c = a.mk_const(C_VM_STEP_HALTED, vec![tv0]);
        let sh_hf = mk_app2(a, sh_c, vh, vf);
        let body = mk_vm_step_n(a, tv0, sh_hf, vs, vn);
        Ok(mk_lam_many(a, &[(0, h_ty), (1, f_ty), (2, tv0), (3, nat)], body))
    };
    let run_halted_def = admit_def_const_safe(
        core,
        C_VM_RUN_HALTED,
        1,
        register_abstract_vm_sigs,
        mk_run_halted_rhs,
    )?;
    let run_halted_unfold = admit_unfold_safe(
        core,
        C_VM_RUN_HALTED,
        1,
        run_halted_def,
        |a| {
            let b = a.ty_bool();
            let tv0 = a.ty_var(0);
            vec![a.ty_fun(tv0, b), a.ty_fun(tv0, tv0), tv0, ty_nat(a)]
        },
        register_abstract_vm_sigs,
        mk_run_halted_rhs,
    )?;

    let mk_step_compose_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let tv0 = a.ty_var(0);
        let f_ty = a.ty_fun(tv0, tv0);
        let vg = a.mk_fvar(0, f_ty);
        let vf = a.mk_fvar(1, f_ty);
        let vs = a.mk_fvar(2, tv0);
        let __h5 = a.mk_app(vf, vs);
        let body = a.mk_app(vg, __h5);
        Ok(mk_lam_many(a, &[(0, f_ty), (1, f_ty), (2, tv0)], body))
    };
    let step_compose_def = admit_def_const_safe(
        core,
        C_VM_STEP_COMPOSE,
        1,
        register_abstract_vm_sigs,
        mk_step_compose_rhs,
    )?;
    let step_compose_unfold = admit_unfold_safe(
        core,
        C_VM_STEP_COMPOSE,
        1,
        step_compose_def,
        |a| {
            let tv0 = a.ty_var(0);
            vec![a.ty_fun(tv0, tv0), a.ty_fun(tv0, tv0), tv0]
        },
        register_abstract_vm_sigs,
        mk_step_compose_rhs,
    )?;

    let mk_step_n_fn_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let tv0 = a.ty_var(0);
        let f_ty = a.ty_fun(tv0, tv0);
        let vf = a.mk_fvar(0, f_ty);
        let vn = a.mk_fvar(1, nat);
        let vs = a.mk_fvar(2, tv0);
        let body = mk_vm_step_n(a, tv0, vf, vs, vn);
        Ok(mk_lam_many(a, &[(0, f_ty), (1, nat), (2, tv0)], body))
    };
    let step_n_fn_def =
        admit_def_const_safe(core, C_VM_STEP_N_FN, 1, register_abstract_vm_sigs, mk_step_n_fn_rhs)?;
    let step_n_fn_unfold = admit_unfold_safe(
        core,
        C_VM_STEP_N_FN,
        1,
        step_n_fn_def,
        |a| {
            let tv0 = a.ty_var(0);
            vec![a.ty_fun(tv0, tv0), ty_nat(a), tv0]
        },
        register_abstract_vm_sigs,
        mk_step_n_fn_rhs,
    )?;

    // Helper schema builders
    let build_step_n_unfold_s = |a: &mut HolArena| -> TermId {
        let nat = ty_nat(a);
        let tv0 = a.ty_var(0);
        let f_ty = a.ty_fun(tv0, tv0);
        let vf = a.mk_fvar(0, f_ty);
        let vs = a.mk_fvar(1, tv0);
        let vn = a.mk_fvar(2, nat);
        let vcur = a.mk_fvar(4, tv0);
        let __h6 = a.mk_app(vf, vcur);
        let step_lam = mk_lam_many(a, &[(3, nat), (4, tv0)], __h6);
        let rhs = mk_nat_rec(a, tv0, vs, step_lam, vn);
        let __h7 = mk_vm_step_n(a, tv0, vf, vs, vn);
        a.mk_eq_typed(tv0, __h7, rhs)
    };

    // 2. `step_n_zero`: `VM_STEP_N f s 0 = s`
    let step_n_zero = admit_factored_thm(core, register_abstract_vm_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let tv0 = cp.arena_mut().ty_var(0);
        let f_ty = cp.arena_mut().ty_fun(tv0, tv0);
        let vf = cp.arena_mut().mk_fvar(0, f_ty);
        let vs = cp.arena_mut().mk_fvar(1, tv0);
        let nz = mk_nat_zero(cp.arena_mut());
        let vcur = cp.arena_mut().mk_fvar(4, tv0);
        let __h8 = cp.arena_mut().mk_app(vf, vcur);
        let step_lam = mk_lam_many(cp.arena_mut(), &[(3, nat), (4, tv0)], __h8);
        let u_s = build_step_n_unfold_s(cp.arena_mut());
        let u = cp.use_lemma(step_n_unfold, u_s, vec![], vec![(0, f_ty, vf), (1, tv0, vs), (2, nat, nz)])?;
        let r0 = cp.nat_rec_zero(&na, tv0, vs, step_lam)?;
        cp.trans(u, r0)
    })?;

    // 3. `step_n_suc`: `VM_STEP_N f s (S n) = f (VM_STEP_N f s n)`
    let step_n_suc = admit_factored_thm(core, register_abstract_vm_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let tv0 = cp.arena_mut().ty_var(0);
        let f_ty = cp.arena_mut().ty_fun(tv0, tv0);
        let vf = cp.arena_mut().mk_fvar(0, f_ty);
        let vs = cp.arena_mut().mk_fvar(1, tv0);
        let vn = cp.arena_mut().mk_fvar(2, nat);
        let sn = mk_nat_suc(cp.arena_mut(), vn);
        let vcur = cp.arena_mut().mk_fvar(4, tv0);
        let __h9 = cp.arena_mut().mk_app(vf, vcur);
        let step_lam = mk_lam_many(cp.arena_mut(), &[(3, nat), (4, tv0)], __h9);
        let rec_n = mk_nat_rec(cp.arena_mut(), tv0, vs, step_lam, vn);
        let u_s = build_step_n_unfold_s(cp.arena_mut());
        let u_sn = cp.use_lemma(step_n_unfold, u_s, vec![], vec![(0, f_ty, vf), (1, tv0, vs), (2, nat, sn)])?;
        let rs = cp.nat_rec_suc(&na, tv0, vs, step_lam, vn)?;
        let b = cp.beta_reduce_n(step_lam, &[vn, rec_n])?;
        let u_n = cp.ref_thm(step_n_unfold, u_s);
        let __h10 = cp.sym(u_n)?;
        let f_un = cp.app_eq(vf, __h10)?;
        cp.trans_chain(&[u_sn, rs, b, f_un])
    })?;

    // 4. `step_n_one`: `VM_STEP_N f s (S 0) = f s`
    let step_n_one = admit_factored_thm(core, register_abstract_vm_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let tv0 = cp.arena_mut().ty_var(0);
        let f_ty = cp.arena_mut().ty_fun(tv0, tv0);
        let vf = cp.arena_mut().mk_fvar(0, f_ty);
        let vs = cp.arena_mut().mk_fvar(1, tv0);
        let nz = mk_nat_zero(cp.arena_mut());
        let suc_s = {
            let vn = cp.arena_mut().mk_fvar(2, nat);
            let __h11 = mk_nat_suc(cp.arena_mut(), vn);
            let __h12 = mk_vm_step_n(cp.arena_mut(), tv0, vf, vs, vn);
            let __h13 = mk_vm_step_n(cp.arena_mut(), tv0, vf, vs, __h11);
            let __h14 = cp.arena_mut().mk_app(vf, __h12);
            cp.arena_mut().mk_eq_typed(
                tv0,
                __h13,
                __h14,
            )
        };
        let __h15 = mk_vm_step_n(cp.arena_mut(), tv0, vf, vs, nz);
        let z_s = cp.arena_mut().mk_eq_typed(tv0, __h15, vs);
        let s1 = cp.use_lemma(step_n_suc, suc_s, vec![], vec![(2, nat, nz)])?;
        let __h16 = cp.ref_thm(step_n_zero, z_s);
        let s2 = cp.app_eq(vf, __h16)?;
        cp.trans(s1, s2)
    })?;

    // 5. `step_n_det`: `(f1 = f2) ==> (s1 = s2) ==> (n1 = n2) ==> VM_STEP_N f1 s1 n1 = VM_STEP_N f2 s2 n2`
    let step_n_det = admit_factored_thm(core, register_abstract_vm_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let tv0 = cp.arena_mut().ty_var(0);
        let f_ty = cp.arena_mut().ty_fun(tv0, tv0);
        let f1 = cp.arena_mut().mk_fvar(0, f_ty);
        let f2 = cp.arena_mut().mk_fvar(1, f_ty);
        let s1 = cp.arena_mut().mk_fvar(2, tv0);
        let s2 = cp.arena_mut().mk_fvar(3, tv0);
        let n1 = cp.arena_mut().mk_fvar(4, nat);
        let n2 = cp.arena_mut().mk_fvar(5, nat);
        let hf = cp.arena_mut().mk_eq_typed(f_ty, f1, f2);
        let hs = cp.arena_mut().mk_eq_typed(tv0, s1, s2);
        let hn = cp.arena_mut().mk_eq_typed(nat, n1, n2);
        let af = cp.assume(hf);
        let as_ = cp.assume(hs);
        let an = cp.assume(hn);
        let c = cp.arena_mut().mk_const(C_VM_STEP_N, vec![tv0]);
        let eq = cp.app_many_eq(c, &[af, as_, an])?;
        cp.disch_many(&l, &[hf, hs, hn], eq)
    })?;

    // 6. `step_n_compose`: `VM_STEP_N f s (a + b) = VM_STEP_N f (VM_STEP_N f s a) b`
    let step_n_compose = admit_factored_thm(core, register_abstract_vm_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let tv0 = cp.arena_mut().ty_var(0);
        let f_ty = cp.arena_mut().ty_fun(tv0, tv0);
        let vf = cp.arena_mut().mk_fvar(0, f_ty);
        let vs = cp.arena_mut().mk_fvar(1, tv0);
        let va = cp.arena_mut().mk_fvar(2, nat);
        let vb = cp.arena_mut().mk_fvar(3, nat);
        let nz = mk_nat_zero(cp.arena_mut());
        let sa = mk_vm_step_n(cp.arena_mut(), tv0, vf, vs, va);
        let step_c = {
            let c = cp.arena_mut().mk_const(C_VM_STEP_N, vec![tv0]);
            mk_app2(cp.arena_mut(), c, vf, vs)
        };

        let z_s = {
            let x = cp.arena_mut().mk_fvar(1, tv0);
            let __h17 = mk_vm_step_n(cp.arena_mut(), tv0, vf, x, nz);
            cp.arena_mut().mk_eq_typed(tv0, __h17, x)
        };
        let suc_s = {
            let x = cp.arena_mut().mk_fvar(1, tv0);
            let k = cp.arena_mut().mk_fvar(2, nat);
            let __h18 = mk_nat_suc(cp.arena_mut(), k);
            let __h19 = mk_vm_step_n(cp.arena_mut(), tv0, vf, x, k);
            let __h20 = mk_vm_step_n(cp.arena_mut(), tv0, vf, x, __h18);
            let __h21 = cp.arena_mut().mk_app(vf, __h19);
            cp.arena_mut().mk_eq_typed(
                tv0,
                __h20,
                __h21,
            )
        };

        let __h22 = mk_nat_add(cp.arena_mut(), va, vb);
        let __h23 = mk_vm_step_n(cp.arena_mut(), tv0, vf, vs, __h22);
        let __h24 = mk_vm_step_n(cp.arena_mut(), tv0, vf, sa, vb);
        let __h25 = cp.arena_mut().mk_eq_typed(
                tv0,
                __h23,
                __h24,
            );
        let pred = mk_lam(
            cp.arena_mut(),
            3,
            nat,
            __h25,
        );

        let base = {
            let __h26 = cp.nat_add_zero_r(&na, va);
            let s1 = cp.app_eq(step_c, __h26)?;
            let __h27 = cp.use_lemma(step_n_zero, z_s, vec![], vec![(1, tv0, sa)])?;
            let s2 = cp.sym(__h27)?;
            cp.trans(s1, s2)?
        };

        let vk = cp.arena_mut().mk_fvar(10, nat);
        let sk = mk_nat_suc(cp.arena_mut(), vk);
        let pk_app = cp.arena_mut().mk_app(pred, vk);
        let a_pk = cp.assume(pk_app);
        let __h28 = cp.beta(pred, vk)?;
        let ih = cp.eq_mp(__h28, a_pk)?;
        let ak = mk_nat_add(cp.arena_mut(), va, vk);
        let __h29 = cp.nat_add_suc_r(&na, va, vk);
        let __h30 = cp.use_lemma(step_n_suc, suc_s, vec![], vec![(1, tv0, sa), (2, nat, vk)])?;
        let __h31 = cp.app_eq(step_c, __h29)?;
        let __h32 = cp.use_lemma(step_n_suc, suc_s, vec![], vec![(1, tv0, vs), (2, nat, ak)])?;
        let __h33 = cp.app_eq(vf, ih)?;
        let __h34 = cp.sym(__h30)?;
        let res = cp.trans_chain(&[
            __h31,
            __h32,
            __h33,
            __h34,
        ])?;
        let __h35 = cp.beta(pred, sk)?;
        let psk = cp.eq_mp_rev(__h35, res)?;
        let __h36 = cp.disch(&l, pk_app, psk)?;
        let step = cp.forall_intro(&l, 10, nat, __h36)?;
        let all_b = cp.nat_ind(&na.nl, pred, base, step)?;
        cp.forall_elim(&l, all_b, vb)
    })?;

    // 7. `step_n_suc_inner`: `VM_STEP_N f s (S n) = VM_STEP_N f (f s) n`
    let step_n_suc_inner = admit_factored_thm(core, register_abstract_vm_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let tv0 = cp.arena_mut().ty_var(0);
        let f_ty = cp.arena_mut().ty_fun(tv0, tv0);
        let vf = cp.arena_mut().mk_fvar(0, f_ty);
        let vs = cp.arena_mut().mk_fvar(1, tv0);
        let vn = cp.arena_mut().mk_fvar(2, nat);
        let nz = mk_nat_zero(cp.arena_mut());
        let one = mk_nat_suc(cp.arena_mut(), nz);
        let sn = mk_nat_suc(cp.arena_mut(), vn);
        let step_c = {
            let c = cp.arena_mut().mk_const(C_VM_STEP_N, vec![tv0]);
            mk_app2(cp.arena_mut(), c, vf, vs)
        };
        let suc_c = cp.arena_mut().mk_const0(crate::nat_list::C_NAT_SUC);
        let __h37 = cp.nat_add_zero_l(&na, vn);
        let __h38 = cp.nat_add_suc_l(&na, nz, vn);
        let __h39 = cp.app_eq(suc_c, __h37)?;
        let one_add_n = cp.trans(
            __h38,
            __h39,
        )?;
        let comp_s = {
            let xa = cp.arena_mut().mk_fvar(2, nat);
            let xb = cp.arena_mut().mk_fvar(3, nat);
            let __h40 = mk_nat_add(cp.arena_mut(), xa, xb);
            let __h41 = mk_vm_step_n(cp.arena_mut(), tv0, vf, vs, xa);
            let __h42 = mk_vm_step_n(cp.arena_mut(), tv0, vf, vs, __h40);
            let __h43 = mk_vm_step_n(cp.arena_mut(), tv0, vf, __h41, xb);
            cp.arena_mut().mk_eq_typed(
                tv0,
                __h42,
                __h43,
            )
        };
        let __h44 = mk_vm_step_n(cp.arena_mut(), tv0, vf, vs, one);
        let __h45 = cp.arena_mut().mk_app(vf, vs);
        let one_s = cp.arena_mut().mk_eq_typed(
            tv0,
            __h44,
            __h45,
        );
        let c_sn = cp.arena_mut().mk_const(C_VM_STEP_N, vec![tv0]);
        let _ = sn;
        let __h46 = cp.sym(one_add_n)?;
        let __h47 = cp.refl(vf)?;
        let __h48 = cp.ref_thm(step_n_one, one_s);
        let __h49 = cp.refl(vn)?;
        let __h50 = cp.app_eq(step_c, __h46)?;
        let __h51 = cp.use_lemma(step_n_compose, comp_s, vec![], vec![(2, nat, one), (3, nat, vn)])?;
        let __h52 = cp.app_many_eq(c_sn, &[__h47, __h48, __h49])?;
        cp.trans_chain(&[
            __h50,
            __h51,
            __h52,
        ])
    })?;

    // 8. `step_n_fn_compose`: `VM_STEP_COMPOSE (VM_STEP_N_FN f b) (VM_STEP_N_FN f a) = VM_STEP_N_FN f (a + b)`
    let step_n_fn_compose = admit_factored_thm(core, register_abstract_vm_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let tv0 = cp.arena_mut().ty_var(0);
        let f_ty = cp.arena_mut().ty_fun(tv0, tv0);
        let vf = cp.arena_mut().mk_fvar(0, f_ty);
        let va = cp.arena_mut().mk_fvar(1, nat);
        let vb = cp.arena_mut().mk_fvar(2, nat);
        let vs = cp.arena_mut().mk_fvar(3, tv0);

        let fn_a = mk_vm_step_n_fn(cp.arena_mut(), tv0, vf, va);
        let fn_b = mk_vm_step_n_fn(cp.arena_mut(), tv0, vf, vb);
        let __h53 = mk_nat_add(cp.arena_mut(), va, vb);
        let fn_ab = mk_vm_step_n_fn(cp.arena_mut(), tv0, vf, __h53);
        let comp_c = cp.arena_mut().mk_const(C_VM_STEP_COMPOSE, vec![tv0]);
        let lhs_fn = mk_app2(cp.arena_mut(), comp_c, fn_b, fn_a);

        let sc_u_s = {
            let xg = cp.arena_mut().mk_fvar(0, f_ty);
            let xf = cp.arena_mut().mk_fvar(1, f_ty);
            let xs = cp.arena_mut().mk_fvar(2, tv0);
            let __h54 = cp.arena_mut().mk_app(xf, xs);
            let __h55 = mk_vm_step_compose(cp.arena_mut(), tv0, xg, xf, xs);
            let __h56 = cp.arena_mut().mk_app(xg, __h54);
            cp.arena_mut().mk_eq_typed(
                tv0,
                __h55,
                __h56,
            )
        };
        let fn_u_s = {
            let xf = cp.arena_mut().mk_fvar(0, f_ty);
            let xn = cp.arena_mut().mk_fvar(1, nat);
            let xs = cp.arena_mut().mk_fvar(2, tv0);
            let __h57 = mk_vm_step_n_fn(cp.arena_mut(), tv0, xf, xn);
            let __h58 = cp.arena_mut().mk_app(__h57, xs);
            let __h59 = mk_vm_step_n(cp.arena_mut(), tv0, xf, xs, xn);
            cp.arena_mut().mk_eq_typed(
                tv0,
                __h58,
                __h59,
            )
        };
        let comp_s = {
            let xf = cp.arena_mut().mk_fvar(0, f_ty);
            let xs = cp.arena_mut().mk_fvar(1, tv0);
            let xa = cp.arena_mut().mk_fvar(2, nat);
            let xb = cp.arena_mut().mk_fvar(3, nat);
            let __h60 = mk_nat_add(cp.arena_mut(), xa, xb);
            let __h61 = mk_vm_step_n(cp.arena_mut(), tv0, xf, xs, xa);
            let __h62 = mk_vm_step_n(cp.arena_mut(), tv0, xf, xs, __h60);
            let __h63 = mk_vm_step_n(cp.arena_mut(), tv0, xf, __h61, xb);
            cp.arena_mut().mk_eq_typed(
                tv0,
                __h62,
                __h63,
            )
        };

        let sa = mk_vm_step_n(cp.arena_mut(), tv0, vf, vs, va);
        let __h64 = cp.use_lemma(step_n_fn_unfold, fn_u_s, vec![], vec![(0, f_ty, vf), (1, nat, va), (2, tv0, vs)])?;
        let __h65 = cp.use_lemma(step_n_compose, comp_s, vec![], vec![(0, f_ty, vf), (1, tv0, vs), (2, nat, va), (3, nat, vb)])?;
        let __h66 = vec![(0, f_ty, vf), (1, nat, mk_nat_add(cp.arena_mut(), va, vb)), (2, tv0, vs)];
        let __h67 = cp.use_lemma(step_n_fn_unfold, fn_u_s, vec![], __h66)?;
        let __h68 = cp.use_lemma(step_compose_unfold, sc_u_s, vec![], vec![(0, f_ty, fn_b), (1, f_ty, fn_a), (2, tv0, vs)])?;
        let __h69 = cp.app_eq(fn_b, __h64)?;
        let __h70 = cp.use_lemma(step_n_fn_unfold, fn_u_s, vec![], vec![(0, f_ty, vf), (1, nat, vb), (2, tv0, sa)])?;
        let __h71 = cp.sym(__h65)?;
        let __h72 = cp.sym(__h67)?;
        let pw = cp.trans_chain(&[
            __h68,
            __h69,
            __h70,
            __h71,
            __h72,
        ])?;
        cp.fun_ext_from_pointwise(tv0, tv0, 3, lhs_fn, fn_ab, pw)
    })?;

    // 9. `step_n_halted_stable`: `VM_IS_HALTED f s ==> VM_STEP_N f s n = s`
    let step_n_halted_stable = admit_factored_thm(core, register_abstract_vm_sigs, |cp| {
        let b = cp.arena().ty_bool();
        let nat = ty_nat(cp.arena_mut());
        let tv0 = cp.arena_mut().ty_var(0);
        let f_ty = cp.arena_mut().ty_fun(tv0, tv0);
        let vf = cp.arena_mut().mk_fvar(0, f_ty);
        let vs = cp.arena_mut().mk_fvar(1, tv0);
        let vn = cp.arena_mut().mk_fvar(2, nat);
        let nz = mk_nat_zero(cp.arena_mut());

        let hyp = mk_vm_is_halted(cp.arena_mut(), tv0, vf, vs);
        let a_hyp = cp.assume(hyp);
        let __h73 = cp.arena_mut().mk_app(vf, vs);
        let __h74 = cp.arena_mut().mk_eq_typed(tv0, __h73, vs);
        let __h75 = cp.arena_mut().mk_eq_typed(b, hyp, __h74);
        let ih_u = cp.ref_thm(
            is_halted_unfold,
            __h75,
        );
        let fs_eq_s = cp.eq_mp(ih_u, a_hyp)?;

        let __h76 = mk_vm_step_n(cp.arena_mut(), tv0, vf, vs, vn);
        let __h77 = cp.arena_mut().mk_eq_typed(tv0, __h76, vs);
        let pred = mk_lam(
            cp.arena_mut(),
            2,
            nat,
            __h77,
        );
        let __h78 = mk_vm_step_n(cp.arena_mut(), tv0, vf, vs, nz);
        let __h79 = cp.arena_mut().mk_eq_typed(tv0, __h78, vs);
        let base = cp.ref_thm(
            step_n_zero,
            __h79,
        );
        let suc_s = {
            let k = cp.arena_mut().mk_fvar(2, nat);
            let __h80 = mk_nat_suc(cp.arena_mut(), k);
            let __h81 = mk_vm_step_n(cp.arena_mut(), tv0, vf, vs, k);
            let __h82 = mk_vm_step_n(cp.arena_mut(), tv0, vf, vs, __h80);
            let __h83 = cp.arena_mut().mk_app(vf, __h81);
            cp.arena_mut().mk_eq_typed(
                tv0,
                __h82,
                __h83,
            )
        };
        let vk = cp.arena_mut().mk_fvar(10, nat);
        let sk = mk_nat_suc(cp.arena_mut(), vk);
        let pk_app = cp.arena_mut().mk_app(pred, vk);
        let a_pk = cp.assume(pk_app);
        let __h84 = cp.beta(pred, vk)?;
        let ih = cp.eq_mp(__h84, a_pk)?;
        let __h85 = cp.use_lemma(step_n_suc, suc_s, vec![], vec![(2, nat, vk)])?;
        let __h86 = cp.app_eq(vf, ih)?;
        let res = cp.trans_chain(&[
            __h85,
            __h86,
            fs_eq_s,
        ])?;
        let __h87 = cp.beta(pred, sk)?;
        let psk = cp.eq_mp_rev(__h87, res)?;
        let __h88 = cp.disch(&l, pk_app, psk)?;
        let step = cp.forall_intro(&l, 10, nat, __h88)?;
        let all_n = cp.nat_ind(&na.nl, pred, base, step)?;
        let eq = cp.forall_elim(&l, all_n, vn)?;
        cp.disch(&l, hyp, eq)
    })?;

    // 10. `step_n_fuel_mono`:
    // `VM_IS_HALTED f (VM_STEP_N f s a) ==> (a <= b) ==> VM_STEP_N f s b = VM_STEP_N f s a`
    let step_n_fuel_mono = admit_factored_thm(core, register_abstract_vm_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let tv0 = cp.arena_mut().ty_var(0);
        let f_ty = cp.arena_mut().ty_fun(tv0, tv0);
        let vf = cp.arena_mut().mk_fvar(0, f_ty);
        let vs = cp.arena_mut().mk_fvar(1, tv0);
        let va = cp.arena_mut().mk_fvar(2, nat);
        let vb = cp.arena_mut().mk_fvar(3, nat);
        let vd = cp.arena_mut().mk_fvar(10, nat);
        let sa = mk_vm_step_n(cp.arena_mut(), tv0, vf, vs, va);

        let h_halt = mk_vm_is_halted(cp.arena_mut(), tv0, vf, sa);
        let h_le = mk_nat_le(cp.arena_mut(), va, vb);
        let a_halt = cp.assume(h_halt);
        let a_le = cp.assume(h_le);

        let __h89 = cp.nat_le_unfold(&na, va, vb);
        let ex_d = cp.eq_mp(__h89, a_le)?;
        let __h90 = mk_nat_add(cp.arena_mut(), va, vd);
        let eq_ad_b_tm = cp.arena_mut().mk_eq_typed(nat, __h90, vb);
        let a_ad = cp.assume(eq_ad_b_tm);

        let step_c = {
            let c = cp.arena_mut().mk_const(C_VM_STEP_N, vec![tv0]);
            mk_app2(cp.arena_mut(), c, vf, vs)
        };
        let comp_s = {
            let xa = cp.arena_mut().mk_fvar(2, nat);
            let xb = cp.arena_mut().mk_fvar(3, nat);
            let __h91 = mk_nat_add(cp.arena_mut(), xa, xb);
            let __h92 = mk_vm_step_n(cp.arena_mut(), tv0, vf, vs, xa);
            let __h93 = mk_vm_step_n(cp.arena_mut(), tv0, vf, vs, __h91);
            let __h94 = mk_vm_step_n(cp.arena_mut(), tv0, vf, __h92, xb);
            cp.arena_mut().mk_eq_typed(
                tv0,
                __h93,
                __h94,
            )
        };
        let stab_s = {
            let xs = cp.arena_mut().mk_fvar(1, tv0);
            let xn = cp.arena_mut().mk_fvar(2, nat);
            let __h95 = mk_vm_step_n(cp.arena_mut(), tv0, vf, xs, xn);
            let __h96 = mk_vm_is_halted(cp.arena_mut(), tv0, vf, xs);
            let __h97 = cp.arena_mut().mk_eq_typed(tv0, __h95, xs);
            mk_c_imp(
                cp.arena_mut(),
                __h96,
                __h97,
            )
        };
        let __h98 = cp.sym(a_ad)?;
        let __h99 = cp.use_lemma(step_n_halted_stable, stab_s, vec![], vec![(1, tv0, sa), (2, nat, vd)])?;
        let __h100 = cp.app_eq(step_c, __h98)?;
        let __h101 = cp.use_lemma(step_n_compose, comp_s, vec![], vec![(2, nat, va), (3, nat, vd)])?;
        let __h102 = cp.mp(&l, __h99, a_halt)?;
        let eq_b_a = cp.trans_chain(&[
            __h100,
            __h101,
            __h102,
        ])?;
        let res = cp.exists_elim(&l, ex_d, 10, nat, eq_b_a)?;
        cp.disch_many(&l, &[h_halt, h_le], res)
    })?;

    // 11. Halted-predicate machine wrappers (`run_halted`)
    // `step_halted_is_halted`: `halted s ==> VM_IS_HALTED (VM_STEP_HALTED halted f) s`
    let step_halted_is_halted = admit_factored_thm(core, register_abstract_vm_sigs, |cp| {
        let b = cp.arena().ty_bool();
        let tv0 = cp.arena_mut().ty_var(0);
        let h_ty = cp.arena_mut().ty_fun(tv0, b);
        let f_ty = cp.arena_mut().ty_fun(tv0, tv0);
        let vh = cp.arena_mut().mk_fvar(0, h_ty);
        let vf = cp.arena_mut().mk_fvar(1, f_ty);
        let vs = cp.arena_mut().mk_fvar(2, tv0);

        let hyp = cp.arena_mut().mk_app(vh, vs);
        let a_hyp = cp.assume(hyp);
        let sh_c = cp.arena_mut().mk_const(C_VM_STEP_HALTED, vec![tv0]);
        let sh_hf = mk_app2(cp.arena_mut(), sh_c, vh, vf);
        let __h103 = cp.arena_mut().mk_app(vf, vs);
        let __h104 = mk_vm_step_halted(cp.arena_mut(), tv0, vh, vf, vs);
        let __h105 = mk_c_cond(cp.arena_mut(), tv0, hyp, vs, __h103);
        let __h106 = cp.arena_mut().mk_eq_typed(
                tv0,
                __h104,
                __h105,
            );
        let sh_u = cp.ref_thm(
            step_halted_unfold,
            __h106,
        );
        let cond_c = cp.arena_mut().mk_const(C_COND, vec![tv0]);
        let __h107 = cp.arena_mut().mk_app(vf, vs);
        let __h108 = cp.eq_to_true(&l, a_hyp);
        let __h109 = cp.refl(vs)?;
        let __h110 = cp.refl(__h107)?;
        let __h111 = cp.arena_mut().mk_app(vf, vs);
        let __h112 = cp.app_many_eq(cond_c, &[__h108, __h109, __h110])?;
        let __h113 = cp.cond_true(&l, tv0, vs, __h111)?;
        let eq_s = cp.trans_chain(&[
            sh_u,
            __h112,
            __h113,
        ])?;
        let ih_s = {
            let xf = cp.arena_mut().mk_fvar(0, f_ty);
            let xs = cp.arena_mut().mk_fvar(1, tv0);
            let __h114 = cp.arena_mut().mk_app(xf, xs);
            let __h115 = mk_vm_is_halted(cp.arena_mut(), tv0, xf, xs);
            let __h116 = cp.arena_mut().mk_eq_typed(tv0, __h114, xs);
            cp.arena_mut().mk_eq_typed(
                b,
                __h115,
                __h116,
            )
        };
        let ih_u = cp.use_lemma(is_halted_unfold, ih_s, vec![], vec![(0, f_ty, sh_hf), (1, tv0, vs)])?;
        let res = cp.eq_mp_rev(ih_u, eq_s)?;
        cp.disch(&l, hyp, res)
    })?;

    let build_run_halted_u_s = |a: &mut HolArena| -> TermId {
        let b = a.ty_bool();
        let nat = ty_nat(a);
        let tv0 = a.ty_var(0);
        let h_ty = a.ty_fun(tv0, b);
        let f_ty = a.ty_fun(tv0, tv0);
        let vh = a.mk_fvar(0, h_ty);
        let vf = a.mk_fvar(1, f_ty);
        let vs = a.mk_fvar(2, tv0);
        let vn = a.mk_fvar(3, nat);
        let sh_c = a.mk_const(C_VM_STEP_HALTED, vec![tv0]);
        let sh_hf = mk_app2(a, sh_c, vh, vf);
        let __h117 = mk_vm_run_halted(a, tv0, vh, vf, vs, vn);
        let __h118 = mk_vm_step_n(a, tv0, sh_hf, vs, vn);
        a.mk_eq_typed(
            tv0,
            __h117,
            __h118,
        )
    };

    // `run_halted_zero`: `VM_RUN_HALTED halted f s 0 = s`
    let run_halted_zero = admit_factored_thm(core, register_abstract_vm_sigs, |cp| {
        let b = cp.arena().ty_bool();
        let nat = ty_nat(cp.arena_mut());
        let tv0 = cp.arena_mut().ty_var(0);
        let h_ty = cp.arena_mut().ty_fun(tv0, b);
        let f_ty = cp.arena_mut().ty_fun(tv0, tv0);
        let vh = cp.arena_mut().mk_fvar(0, h_ty);
        let vf = cp.arena_mut().mk_fvar(1, f_ty);
        let vs = cp.arena_mut().mk_fvar(2, tv0);
        let nz = mk_nat_zero(cp.arena_mut());
        let sh_c = cp.arena_mut().mk_const(C_VM_STEP_HALTED, vec![tv0]);
        let sh_hf = mk_app2(cp.arena_mut(), sh_c, vh, vf);
        let rh_s = build_run_halted_u_s(cp.arena_mut());
        let z_s = {
            let xf = cp.arena_mut().mk_fvar(0, f_ty);
            let xs = cp.arena_mut().mk_fvar(1, tv0);
            let __h119 = mk_vm_step_n(cp.arena_mut(), tv0, xf, xs, nz);
            cp.arena_mut().mk_eq_typed(tv0, __h119, xs)
        };
        let __h120 = cp.use_lemma(run_halted_unfold, rh_s, vec![], vec![(0, h_ty, vh), (1, f_ty, vf), (2, tv0, vs), (3, nat, nz)])?;
        let __h121 = cp.use_lemma(step_n_zero, z_s, vec![], vec![(0, f_ty, sh_hf), (1, tv0, vs)])?;
        cp.trans(
            __h120,
            __h121,
        )
    })?;

    // `run_halted_compose`: `VM_RUN_HALTED halted f s (a + b) = VM_RUN_HALTED halted f (VM_RUN_HALTED halted f s a) b`
    let run_halted_compose = admit_factored_thm(core, register_abstract_vm_sigs, |cp| {
        let b = cp.arena().ty_bool();
        let nat = ty_nat(cp.arena_mut());
        let tv0 = cp.arena_mut().ty_var(0);
        let h_ty = cp.arena_mut().ty_fun(tv0, b);
        let f_ty = cp.arena_mut().ty_fun(tv0, tv0);
        let vh = cp.arena_mut().mk_fvar(0, h_ty);
        let vf = cp.arena_mut().mk_fvar(1, f_ty);
        let vs = cp.arena_mut().mk_fvar(2, tv0);
        let va = cp.arena_mut().mk_fvar(3, nat);
        let vb = cp.arena_mut().mk_fvar(4, nat);
        let sh_c = cp.arena_mut().mk_const(C_VM_STEP_HALTED, vec![tv0]);
        let sh_hf = mk_app2(cp.arena_mut(), sh_c, vh, vf);
        let rh_s = build_run_halted_u_s(cp.arena_mut());
        let comp_s = {
            let xf = cp.arena_mut().mk_fvar(0, f_ty);
            let xs = cp.arena_mut().mk_fvar(1, tv0);
            let xa = cp.arena_mut().mk_fvar(2, nat);
            let xb = cp.arena_mut().mk_fvar(3, nat);
            let __h122 = mk_nat_add(cp.arena_mut(), xa, xb);
            let __h123 = mk_vm_step_n(cp.arena_mut(), tv0, xf, xs, xa);
            let __h124 = mk_vm_step_n(cp.arena_mut(), tv0, xf, xs, __h122);
            let __h125 = mk_vm_step_n(cp.arena_mut(), tv0, xf, __h123, xb);
            cp.arena_mut().mk_eq_typed(
                tv0,
                __h124,
                __h125,
            )
        };
        let sa = mk_vm_run_halted(cp.arena_mut(), tv0, vh, vf, vs, va);
        let u_sa = cp.use_lemma(run_halted_unfold, rh_s, vec![], vec![(0, h_ty, vh), (1, f_ty, vf), (2, tv0, vs), (3, nat, va)])?;
        let sn_c = cp.arena_mut().mk_const(C_VM_STEP_N, vec![tv0]);
        let __h126 = vec![(0, h_ty, vh), (1, f_ty, vf), (2, tv0, vs), (3, nat, mk_nat_add(cp.arena_mut(), va, vb))];
        let __h127 = cp.refl(sh_hf)?;
        let __h128 = cp.sym(u_sa)?;
        let __h129 = cp.refl(vb)?;
        let __h130 = cp.use_lemma(run_halted_unfold, rh_s, vec![], vec![(0, h_ty, vh), (1, f_ty, vf), (2, tv0, sa), (3, nat, vb)])?;
        let __h131 = cp.use_lemma(run_halted_unfold, rh_s, vec![], __h126)?;
        let __h132 = cp.use_lemma(step_n_compose, comp_s, vec![], vec![(0, f_ty, sh_hf), (1, tv0, vs), (2, nat, va), (3, nat, vb)])?;
        let __h133 = cp.app_many_eq(sn_c, &[__h127, __h128, __h129])?;
        let __h134 = cp.sym(__h130)?;
        cp.trans_chain(&[
            __h131,
            __h132,
            __h133,
            __h134,
        ])
    })?;

    // `run_halted_stable`: `halted s ==> VM_RUN_HALTED halted f s n = s`
    let run_halted_stable = admit_factored_thm(core, register_abstract_vm_sigs, |cp| {
        let b = cp.arena().ty_bool();
        let nat = ty_nat(cp.arena_mut());
        let tv0 = cp.arena_mut().ty_var(0);
        let h_ty = cp.arena_mut().ty_fun(tv0, b);
        let f_ty = cp.arena_mut().ty_fun(tv0, tv0);
        let vh = cp.arena_mut().mk_fvar(0, h_ty);
        let vf = cp.arena_mut().mk_fvar(1, f_ty);
        let vs = cp.arena_mut().mk_fvar(2, tv0);
        let vn = cp.arena_mut().mk_fvar(3, nat);
        let hyp = cp.arena_mut().mk_app(vh, vs);
        let a_hyp = cp.assume(hyp);
        let sh_c = cp.arena_mut().mk_const(C_VM_STEP_HALTED, vec![tv0]);
        let sh_hf = mk_app2(cp.arena_mut(), sh_c, vh, vf);

        let __h135 = mk_vm_is_halted(cp.arena_mut(), tv0, sh_hf, vs);
        let sh_ih_s = mk_c_imp(cp.arena_mut(), hyp, __h135);
        let __h136 = cp.ref_thm(step_halted_is_halted, sh_ih_s);
        let is_h = cp.mp(&l, __h136, a_hyp)?;
        let rh_s = build_run_halted_u_s(cp.arena_mut());
        let stab_s = {
            let xf = cp.arena_mut().mk_fvar(0, f_ty);
            let xs = cp.arena_mut().mk_fvar(1, tv0);
            let xn = cp.arena_mut().mk_fvar(2, nat);
            let __h137 = mk_vm_step_n(cp.arena_mut(), tv0, xf, xs, xn);
            let __h138 = mk_vm_is_halted(cp.arena_mut(), tv0, xf, xs);
            let __h139 = cp.arena_mut().mk_eq_typed(tv0, __h137, xs);
            mk_c_imp(
                cp.arena_mut(),
                __h138,
                __h139,
            )
        };
        let __h140 = cp.use_lemma(step_n_halted_stable, stab_s, vec![], vec![(0, f_ty, sh_hf), (1, tv0, vs), (2, nat, vn)])?;
        let __h141 = cp.ref_thm(run_halted_unfold, rh_s);
        let __h142 = cp.mp(&l, __h140, is_h)?;
        let eq = cp.trans(
            __h141,
            __h142,
        )?;
        cp.disch(&l, hyp, eq)
    })?;

    // `run_halted_fuel_mono`:
    // `halted (VM_RUN_HALTED halted f s a) ==> (a <= b) ==> VM_RUN_HALTED halted f s b = VM_RUN_HALTED halted f s a`
    let run_halted_fuel_mono = admit_factored_thm(core, register_abstract_vm_sigs, |cp| {
        let b = cp.arena().ty_bool();
        let nat = ty_nat(cp.arena_mut());
        let tv0 = cp.arena_mut().ty_var(0);
        let h_ty = cp.arena_mut().ty_fun(tv0, b);
        let f_ty = cp.arena_mut().ty_fun(tv0, tv0);
        let vh = cp.arena_mut().mk_fvar(0, h_ty);
        let vf = cp.arena_mut().mk_fvar(1, f_ty);
        let vs = cp.arena_mut().mk_fvar(2, tv0);
        let va = cp.arena_mut().mk_fvar(3, nat);
        let vb = cp.arena_mut().mk_fvar(4, nat);
        let sh_c = cp.arena_mut().mk_const(C_VM_STEP_HALTED, vec![tv0]);
        let sh_hf = mk_app2(cp.arena_mut(), sh_c, vh, vf);
        let ra = mk_vm_run_halted(cp.arena_mut(), tv0, vh, vf, vs, va);
        let sa = mk_vm_step_n(cp.arena_mut(), tv0, sh_hf, vs, va);
        let h_halt = cp.arena_mut().mk_app(vh, ra);
        let h_le = mk_nat_le(cp.arena_mut(), va, vb);
        let a_halt = cp.assume(h_halt);
        let a_le = cp.assume(h_le);

        let rh_s = build_run_halted_u_s(cp.arena_mut());
        let u_a = cp.use_lemma(run_halted_unfold, rh_s, vec![], vec![(0, h_ty, vh), (1, f_ty, vf), (2, tv0, vs), (3, nat, va)])?;
        let u_b = cp.use_lemma(run_halted_unfold, rh_s, vec![], vec![(0, h_ty, vh), (1, f_ty, vf), (2, tv0, vs), (3, nat, vb)])?;
        let __h143 = cp.app_eq(vh, u_a)?;
        let h_sa = cp.eq_mp(__h143, a_halt)?;
        let sh_ih_s = {
            let xs = cp.arena_mut().mk_fvar(2, tv0);
            let __h144 = cp.arena_mut().mk_app(vh, xs);
            let __h145 = mk_vm_is_halted(cp.arena_mut(), tv0, sh_hf, xs);
            mk_c_imp(cp.arena_mut(), __h144, __h145)
        };
        let __h146 = cp.use_lemma(step_halted_is_halted, sh_ih_s, vec![], vec![(2, tv0, sa)])?;
        let is_h_sa = cp.mp(&l, __h146, h_sa)?;
        let mono_s = {
            let xf = cp.arena_mut().mk_fvar(0, f_ty);
            let xs = cp.arena_mut().mk_fvar(1, tv0);
            let xa = cp.arena_mut().mk_fvar(2, nat);
            let xb = cp.arena_mut().mk_fvar(3, nat);
            let __h147 = mk_vm_step_n(cp.arena_mut(), tv0, xf, xs, xa);
            let __h148 = mk_vm_step_n(cp.arena_mut(), tv0, xf, xs, xb);
            let __h149 = mk_vm_step_n(cp.arena_mut(), tv0, xf, xs, xa);
            let __h150 = mk_nat_le(cp.arena_mut(), xa, xb);
            let __h151 = cp.arena_mut().mk_eq_typed(
                        tv0,
                        __h148,
                        __h149,
                    );
            let __h152 = mk_vm_is_halted(cp.arena_mut(), tv0, xf, __h147);
            let __h153 = mk_c_imp(
                    cp.arena_mut(),
                    __h150,
                    __h151,
                );
            mk_c_imp(
                cp.arena_mut(),
                __h152,
                __h153,
            )
        };
        let __h154 = cp.use_lemma(step_n_fuel_mono, mono_s, vec![], vec![(0, f_ty, sh_hf), (1, tv0, vs), (2, nat, va), (3, nat, vb)])?;
        let sn_eq = cp.mp_many(
            &l,
            __h154,
            &[is_h_sa, a_le],
        )?;
        let __h155 = cp.sym(u_a)?;
        let eq = cp.trans_chain(&[u_b, sn_eq, __h155])?;
        cp.disch_many(&l, &[h_halt, h_le], eq)
    })?;

    // 12. `step_n_inv`: `(∀x. inv x ==> inv (f x)) ==> inv s ==> inv (VM_STEP_N f s n)`
    let step_n_inv = admit_factored_thm(core, register_abstract_vm_sigs, |cp| {
        let b = cp.arena().ty_bool();
        let nat = ty_nat(cp.arena_mut());
        let tv0 = cp.arena_mut().ty_var(0);
        let f_ty = cp.arena_mut().ty_fun(tv0, tv0);
        let p_ty = cp.arena_mut().ty_fun(tv0, b);
        let vf = cp.arena_mut().mk_fvar(0, f_ty);
        let vinv = cp.arena_mut().mk_fvar(1, p_ty);
        let vs = cp.arena_mut().mk_fvar(2, tv0);
        let vn = cp.arena_mut().mk_fvar(3, nat);
        let vx = cp.arena_mut().mk_fvar(4, tv0);
        let nz = mk_nat_zero(cp.arena_mut());

        let __h156 = cp.arena_mut().mk_app(vf, vx);
        let __h157 = cp.arena_mut().mk_app(vinv, vx);
        let __h158 = cp.arena_mut().mk_app(vinv, __h156);
        let __h159 = mk_c_imp(
                cp.arena_mut(),
                __h157,
                __h158,
            );
        let h_step = mk_c_forall(
            cp.arena_mut(),
            4,
            tv0,
            __h159,
        );
        let h_base = cp.arena_mut().mk_app(vinv, vs);
        let a_step = cp.assume(h_step);
        let a_base = cp.assume(h_base);

        let __h160 = mk_vm_step_n(cp.arena_mut(), tv0, vf, vs, vn);
        let __h161 = cp.arena_mut().mk_app(vinv, __h160);
        let pred = mk_lam(
            cp.arena_mut(),
            3,
            nat,
            __h161,
        );
        let z_s = {
            let xs = cp.arena_mut().mk_fvar(1, tv0);
            let __h162 = mk_vm_step_n(cp.arena_mut(), tv0, vf, xs, nz);
            cp.arena_mut().mk_eq_typed(tv0, __h162, xs)
        };
        let z_eq = cp.use_lemma(step_n_zero, z_s, vec![], vec![(1, tv0, vs)])?;
        let __h163 = cp.app_eq(vinv, z_eq)?;
        let base = cp.eq_mp_rev(__h163, a_base)?;

        let suc_s = {
            let xs = cp.arena_mut().mk_fvar(1, tv0);
            let xk = cp.arena_mut().mk_fvar(2, nat);
            let __h164 = mk_nat_suc(cp.arena_mut(), xk);
            let __h165 = mk_vm_step_n(cp.arena_mut(), tv0, vf, xs, xk);
            let __h166 = mk_vm_step_n(cp.arena_mut(), tv0, vf, xs, __h164);
            let __h167 = cp.arena_mut().mk_app(vf, __h165);
            cp.arena_mut().mk_eq_typed(
                tv0,
                __h166,
                __h167,
            )
        };
        let vk = cp.arena_mut().mk_fvar(10, nat);
        let sk = mk_nat_suc(cp.arena_mut(), vk);
        let pk_app = cp.arena_mut().mk_app(pred, vk);
        let a_pk = cp.assume(pk_app);
        let __h168 = cp.beta(pred, vk)?;
        let ih = cp.eq_mp(__h168, a_pk)?;
        let cur_k = mk_vm_step_n(cp.arena_mut(), tv0, vf, vs, vk);
        let __h169 = cp.forall_elim(&l, a_step, cur_k)?;
        let inv_f_k = cp.mp(&l, __h169, ih)?;
        let suc_eq = cp.use_lemma(step_n_suc, suc_s, vec![], vec![(1, tv0, vs), (2, nat, vk)])?;
        let __h170 = cp.app_eq(vinv, suc_eq)?;
        let inv_sk = cp.eq_mp_rev(__h170, inv_f_k)?;
        let __h171 = cp.beta(pred, sk)?;
        let psk = cp.eq_mp_rev(__h171, inv_sk)?;
        let __h172 = cp.disch(&l, pk_app, psk)?;
        let step = cp.forall_intro(&l, 10, nat, __h172)?;
        let all_n = cp.nat_ind(&na.nl, pred, base, step)?;
        let res = cp.forall_elim(&l, all_n, vn)?;
        cp.disch_many(&l, &[h_step, h_base], res)
    })?;

    Ok(AbstractVmHashes {
        pc,
        step_n_def,
        step_n_unfold,
        is_halted_def,
        is_halted_unfold,
        step_halted_def,
        step_halted_unfold,
        run_halted_def,
        run_halted_unfold,
        step_compose_def,
        step_compose_unfold,
        step_n_fn_def,
        step_n_fn_unfold,
        step_n_zero,
        step_n_suc,
        step_n_one,
        step_n_suc_inner,
        step_n_det,
        step_n_compose,
        step_n_fn_compose,
        step_n_halted_stable,
        step_n_fuel_mono,
        step_halted_is_halted,
        run_halted_zero,
        run_halted_compose,
        run_halted_stable,
        run_halted_fuel_mono,
        step_n_inv,
    })
}
