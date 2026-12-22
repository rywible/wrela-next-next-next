//! Stage 4 PR-49 Shard A2: Proved `ChkISA` Checkers `K_1` (Ring-Only `Poly34`)
//! and `K_2` (Horner `Poly34`) via `CheckerForge`.
//!
//! Dedicated `ext_id` block: `0x301D_0000..=0x301D_FFFF`.
//! Zero `unsafe`, zero `unwrap`/`expect`/`panic!` in production code.

#[cfg(test)]
use archive_theories::chkvm::{exec_chkisa_ref, pack_chk_env_bytes, VmStatus};
use archive_theories::logic::{
    mk_app2, mk_app3, mk_c_exists, mk_c_forall, mk_lam, mk_lam_many, Step, TheoryArena,
    TheoryProof, C_COND,
};
use archive_theories::nat_list::{
    mk_nat_pred, mk_nat_suc, mk_nat_zero, ty_nat, C_NAT_SUC, C_NAT_ZERO,
};
use archive_theories::prov_holw_v2::{
    mk_nat_add, mk_nat_div, mk_nat_le, mk_nat_lit, mk_nat_lt, mk_nat_mod, mk_nat_mul, mk_nat_rec,
    mk_nat_sub, C_NAT_ADD, C_NAT_LE, C_NAT_LT, C_NAT_MOD, C_NAT_MUL, C_NAT_SUB, C_POW2_32,
};
use holw_core::core::Core;
use holw_core::hol::{ConstSig, HolArena, TermId};
use holw_core::sha256::Hash;
use holw_sdk::{mk_c_and, mk_c_imp};

use crate::hoare::CheckerForgeBundle;
use crate::ir::{BinOpKind, CheckIR, IrBuilder, LoopInvHol, MemWidth, ReturnCode, VarId};
use crate::lower::{lower_check_ir, CompiledChecker};
use crate::num_lemmas::{
    admit_unfold_kernel_const, lookup_thm_concl, mk_cf_num, prove_cf_div_mod, prove_cf_mul,
    prove_cf_neq, prove_cf_unary_eq_num, C_CF_BIT0, C_CF_BIT1,
};
use crate::pkg_reader::{
    emit_check_bytes_eq, emit_load_header, emit_read_u32, emit_skip_pkg_sig, emit_verify_ctx_exact,
    PkgHeaderVars, SCRATCH_REGION_0, SCRATCH_REGION_1, SCRATCH_REGION_2, SCRATCH_REGION_3,
};
use crate::proof_helpers::{
    admit_def, admit_tp, admit_unfold, cond_if_false, cond_if_true, nat_induction_step,
    nat_pred_suc_step, nat_suc_neq_zero_step,
};
use crate::vm_lemmas::register_cf_vm_sigs;

// ============================================================================
// Dedicated `0x301D_xxxx` Constant IDs
// ============================================================================

/// `C_P34_MOD32 : Nat -> Nat` (`a mod 2^32`).
pub const C_P34_MOD32: u32 = 0x301D_0001;
/// `C_P34_ADD32 : Nat -> Nat -> Nat` (`(a + b) mod 2^32`).
pub const C_P34_ADD32: u32 = 0x301D_0002;
/// `C_P34_NEG32 : Nat -> Nat` (`(2^32 - (a mod 2^32)) mod 2^32`).
pub const C_P34_NEG32: u32 = 0x301D_0003;
/// `C_P34_SUB32 : Nat -> Nat -> Nat` (`(a + neg32 b) mod 2^32`).
pub const C_P34_SUB32: u32 = 0x301D_0004;
/// `C_P34_MUL32 : Nat -> Nat -> Nat` (`(a * b) mod 2^32`).
pub const C_P34_MUL32: u32 = 0x301D_0005;
/// `C_P34_FACT : Nat -> Nat` (`n!`).
pub const C_P34_FACT: u32 = 0x301D_0006;
/// `C_P34_BINOM : Nat -> Nat -> Nat` (`C(n, k)`).
pub const C_P34_BINOM: u32 = 0x301D_0007;
/// `C_P34_DIFF1 : (Nat -> Nat) -> Nat -> Nat` (`(f (SUC x) - f x) mod 2^32`).
pub const C_P34_DIFF1: u32 = 0x301D_0008;
/// `C_P34_DIFFN : Nat -> (Nat -> Nat) -> Nat -> Nat` (`Δ^k f x`).
pub const C_P34_DIFFN: u32 = 0x301D_0009;
/// `C_P34_SUM : Nat -> (Nat -> Nat) -> Nat` (`sum_{i=0}^{n-1} g i mod 2^32`).
pub const C_P34_SUM: u32 = 0x301D_000A;
/// `C_P34_GOOD : (Nat -> Nat) -> Bool` (`∀k x. ∃q. mod32 (Δ^k f x) = mul32 (fact k) q`).
pub const C_P34_GOOD: u32 = 0x301D_000B;
/// `C_P34_IS_RING_FN : (Nat -> Nat) -> Bool` (impredicative closure of `{Var, Lit, Add, Sub, Mul}`).
pub const C_P34_IS_RING_FN: u32 = 0x301D_000C;

/// Ring polynomial expression constructors (shallow-embedded `Nat -> Nat` ring functions).
pub const C_P34_VAR: u32 = 0x301D_0010;
pub const C_P34_LIT: u32 = 0x301D_0011;
pub const C_P34_ADD: u32 = 0x301D_0012;
pub const C_P34_SUB: u32 = 0x301D_0013;
pub const C_P34_MUL: u32 = 0x301D_0014;
/// `C_P34_EQUIV : (Nat -> Nat) -> (Nat -> Nat) -> Bool` (`∀x. mod32 (p x) = mod32 (q x)`).
pub const C_P34_EQUIV: u32 = 0x301D_0015;
/// `C_P34_AGREES34 : (Nat -> Nat) -> (Nat -> Nat) -> Bool` (`∀k < 34. mod32 (p k) = mod32 (q k)`).
pub const C_P34_AGREES34: u32 = 0x301D_0016;
/// `C_P34_AGREES_UP_TO : Nat -> (Nat -> Nat) -> (Nat -> Nat) -> Bool` (`∀k < n. mod32 (p k) = mod32 (q k)`).
pub const C_P34_AGREES_UP_TO: u32 = 0x301D_0017;
/// Non-ring bitwise impostor `λx. x mod 64` (equivalent to `x & 63`; agrees on `0..33`, fails at `64`).
pub const C_P34_AND63: u32 = 0x301D_001F;

/// Registers all `CheckerForge` + `Poly34` constant signatures into `a`.
pub fn register_p34_sigs(a: &mut TheoryArena) {
    archive_theories::logic::register_prelude_sigs(a);
    register_cf_vm_sigs(a);
    let b = a.ty_bool();
    let b_to_b = a.ty_fun(b, b);
    let b_b_to_b = a.ty_fun(b, b_to_b);
    a.consts
        .entry(0x0000_0066)
        .or_insert(ConstSig {
            ty_arity: 0,
            ty: b_b_to_b,
        });
    let nat = ty_nat(a);
    let n_to_n = a.ty_fun(nat, nat);
    let n_n_to_n = a.ty_fun(nat, n_to_n);
    let fn_to_fn = a.ty_fun(n_to_n, n_to_n);
    let n_fn_to_fn = a.ty_fun(nat, fn_to_fn);
    let fn_to_n = a.ty_fun(n_to_n, nat);
    let n_fn_to_n = a.ty_fun(nat, fn_to_n);
    let fn_to_b = a.ty_fun(n_to_n, b);
    let fn_fn_to_fn = a.ty_fun(n_to_n, fn_to_fn);
    let fn_fn_to_b = a.ty_fun(n_to_n, fn_to_b);
    let n_fn_fn_to_b = a.ty_fun(nat, fn_fn_to_b);

    let sigs = [
        (C_P34_MOD32, n_to_n),
        (C_P34_ADD32, n_n_to_n),
        (C_P34_NEG32, n_to_n),
        (C_P34_SUB32, n_n_to_n),
        (C_P34_MUL32, n_n_to_n),
        (C_P34_FACT, n_to_n),
        (C_P34_BINOM, n_n_to_n),
        (C_P34_DIFF1, fn_to_fn),
        (C_P34_DIFFN, n_fn_to_fn),
        (C_P34_SUM, n_fn_to_n),
        (C_P34_GOOD, fn_to_b),
        (C_P34_IS_RING_FN, fn_to_b),
        (C_P34_VAR, n_to_n),
        (C_P34_LIT, n_n_to_n),
        (C_P34_ADD, fn_fn_to_fn),
        (C_P34_SUB, fn_fn_to_fn),
        (C_P34_MUL, fn_fn_to_fn),
        (C_P34_EQUIV, fn_fn_to_b),
        (C_P34_AGREES34, fn_fn_to_b),
        (C_P34_AGREES_UP_TO, n_fn_fn_to_b),
        (C_P34_AND63, n_to_n),
    ];
    for (id, ty) in sigs {
        a.consts.entry(id).or_insert(ConstSig { ty_arity: 0, ty });
    }
}

pub fn mk_p34_mod32(a: &mut HolArena, x: TermId) -> TermId {
    let c = a.mk_const0(C_P34_MOD32);
    a.mk_app(c, x)
}

pub fn mk_p34_add32(a: &mut HolArena, x: TermId, y: TermId) -> TermId {
    let c = a.mk_const0(C_P34_ADD32);
    mk_app2(a, c, x, y)
}

pub fn mk_p34_neg32(a: &mut HolArena, x: TermId) -> TermId {
    let c = a.mk_const0(C_P34_NEG32);
    a.mk_app(c, x)
}

pub fn mk_p34_sub32(a: &mut HolArena, x: TermId, y: TermId) -> TermId {
    let c = a.mk_const0(C_P34_SUB32);
    mk_app2(a, c, x, y)
}

pub fn mk_p34_mul32(a: &mut HolArena, x: TermId, y: TermId) -> TermId {
    let c = a.mk_const0(C_P34_MUL32);
    mk_app2(a, c, x, y)
}

pub fn mk_p34_fact(a: &mut HolArena, n: TermId) -> TermId {
    let c = a.mk_const0(C_P34_FACT);
    a.mk_app(c, n)
}

pub fn mk_p34_binom(a: &mut HolArena, n: TermId, k: TermId) -> TermId {
    let c = a.mk_const0(C_P34_BINOM);
    mk_app2(a, c, n, k)
}

pub fn mk_p34_diff1(a: &mut HolArena, f: TermId, x: TermId) -> TermId {
    let c = a.mk_const0(C_P34_DIFF1);
    mk_app2(a, c, f, x)
}

pub fn mk_p34_diffn(a: &mut HolArena, k: TermId, f: TermId, x: TermId) -> TermId {
    let c = a.mk_const0(C_P34_DIFFN);
    mk_app3(a, c, k, f, x)
}

pub fn mk_p34_sum(a: &mut HolArena, n: TermId, g: TermId) -> TermId {
    let c = a.mk_const0(C_P34_SUM);
    mk_app2(a, c, n, g)
}

pub fn mk_p34_good(a: &mut HolArena, f: TermId) -> TermId {
    let c = a.mk_const0(C_P34_GOOD);
    a.mk_app(c, f)
}

pub fn mk_p34_is_ring_fn(a: &mut HolArena, f: TermId) -> TermId {
    let c = a.mk_const0(C_P34_IS_RING_FN);
    a.mk_app(c, f)
}

pub fn mk_p34_equiv(a: &mut HolArena, p: TermId, q: TermId) -> TermId {
    let c = a.mk_const0(C_P34_EQUIV);
    mk_app2(a, c, p, q)
}

pub fn mk_p34_agrees34(a: &mut HolArena, p: TermId, q: TermId) -> TermId {
    let c = a.mk_const0(C_P34_AGREES34);
    mk_app2(a, c, p, q)
}

fn ref_core(core: &Core, tp: &mut TheoryProof<'_>, h: Hash) -> Result<Step, String> {
    let concl = lookup_thm_concl(core, h, tp.arena_mut())?;
    Ok(tp.ref_thm_concl(h, concl))
}

/// Core definitions for the `Poly34` theory in `0x301D_xxxx`.
#[derive(Debug, Clone)]
pub struct Poly34Defs {
    pub mod32_unf: Hash,
    pub add32_unf: Hash,
    pub neg32_unf: Hash,
    pub sub32_unf: Hash,
    pub mul32_unf: Hash,
    pub fact_zero: Hash,
    pub fact_suc: Hash,
    pub binom_zero: Hash,
    pub binom_suc: Hash,
    pub diff1_unf: Hash,
    pub diffn_zero: Hash,
    pub diffn_suc: Hash,
    pub sum_zero: Hash,
    pub sum_suc: Hash,
    pub good_unf: Hash,
    pub is_ring_fn_unf: Hash,
    pub var_unf: Hash,
    pub lit_unf: Hash,
    pub add_unf: Hash,
    pub sub_unf: Hash,
    pub mul_unf: Hash,
    pub equiv_unf: Hash,
    pub agrees34_unf: Hash,
    pub and63_unf: Hash,
}

/// Modular `Z / 2^32 Z` arithmetic lemmas in `0x07` HOL-W.
#[derive(Debug, Clone)]
pub struct Poly34Mod32Lemmas {
    pub p32_ne_0: Hash,
    /// `⊢ a = C_POW2_32 * (a / C_POW2_32) + C_P34_MOD32 a /\ C_P34_MOD32 a < C_POW2_32`.
    pub mod32_div_mod: Hash,
    /// `⊢ C_P34_MOD32 a < C_POW2_32`.
    pub mod32_lt: Hash,
    /// `⊢ a < C_POW2_32 ==> C_P34_MOD32 a = a`.
    pub mod32_id: Hash,
    /// `⊢ C_P34_MOD32 (C_P34_MOD32 a) = C_P34_MOD32 a`.
    pub mod32_mod32: Hash,
    /// `⊢ r < C_POW2_32 ==> a = C_POW2_32 * q + r ==> C_P34_MOD32 a = r`.
    pub mod32_unique: Hash,
    /// `⊢ C_P34_MOD32 (C_POW2_32 * k + a) = C_P34_MOD32 a`.
    pub mod32_add_mul_m: Hash,
    /// `⊢ C_P34_MOD32 (C_P34_MOD32 a + b) = C_P34_MOD32 (a + b)`.
    pub mod32_add_l: Hash,
    /// `⊢ C_P34_MOD32 (a + C_P34_MOD32 b) = C_P34_MOD32 (a + b)`.
    pub mod32_add_r: Hash,
    /// `⊢ C_P34_MOD32 (a * C_P34_MOD32 b) = C_P34_MOD32 (a * b)`.
    pub mod32_mul_r: Hash,
    /// `⊢ C_P34_MOD32 (C_P34_MOD32 a * b) = C_P34_MOD32 (a * b)`.
    pub mod32_mul_l: Hash,
    /// `⊢ C_P34_MOD32 (C_P34_FACT 34) = 0` (`v2(34!) = 32`).
    pub fact34_mod32_zero: Hash,
}

fn mk_ring_closure_hyp(a: &mut HolArena, vp: TermId) -> TermId {
    let nat = ty_nat(a);
    let n_to_n = a.ty_fun(nat, nat);
    let c_var = a.mk_const0(C_P34_VAR);
    let c_lit = a.mk_const0(C_P34_LIT);
    let c_add = a.mk_const0(C_P34_ADD);
    let c_sub = a.mk_const0(C_P34_SUB);
    let c_mul = a.mk_const0(C_P34_MUL);

    let vc = a.mk_fvar(10, nat);
    let vf = a.mk_fvar(11, n_to_n);
    let vg = a.mk_fvar(12, n_to_n);

    let h_var = a.mk_app(vp, c_var);
    let lit_c = a.mk_app(c_lit, vc);
    let p_lit_c = a.mk_app(vp, lit_c);
    let h_lit = mk_c_forall(a, 10, nat, p_lit_c);

    let pf = a.mk_app(vp, vf);
    let pg = a.mk_app(vp, vg);

    let add_fg = mk_app2(a, c_add, vf, vg);
    let p_add = a.mk_app(vp, add_fg);
    let i_add1 = mk_c_imp(a, pg, p_add);
    let i_add = mk_c_imp(a, pf, i_add1);
    let f_add1 = mk_c_forall(a, 12, n_to_n, i_add);
    let h_add = mk_c_forall(a, 11, n_to_n, f_add1);

    let sub_fg = mk_app2(a, c_sub, vf, vg);
    let p_sub = a.mk_app(vp, sub_fg);
    let i_sub1 = mk_c_imp(a, pg, p_sub);
    let i_sub = mk_c_imp(a, pf, i_sub1);
    let f_sub1 = mk_c_forall(a, 12, n_to_n, i_sub);
    let h_sub = mk_c_forall(a, 11, n_to_n, f_sub1);

    let mul_fg = mk_app2(a, c_mul, vf, vg);
    let p_mul = a.mk_app(vp, mul_fg);
    let i_mul1 = mk_c_imp(a, pg, p_mul);
    let i_mul = mk_c_imp(a, pf, i_mul1);
    let f_mul1 = mk_c_forall(a, 12, n_to_n, i_mul);
    let h_mul = mk_c_forall(a, 11, n_to_n, f_mul1);

    let c4 = mk_c_and(a, h_sub, h_mul);
    let c3 = mk_c_and(a, h_add, c4);
    let c2 = mk_c_and(a, h_lit, c3);
    mk_c_and(a, h_var, c2)
}

/// Admits the foundational `0x07` `Poly34` definitions in `0x301D_xxxx`.
pub fn admit_p34_defs(core: &mut Core, bundle: &CheckerForgeBundle) -> Result<Poly34Defs, String> {
    let prov = &bundle.chkvm.prov_holw;

    // 1. C_P34_MOD32
    let mod32_rhs = |a: &mut HolArena| {
        let nat = ty_nat(a);
        let vx = a.mk_fvar(0, nat);
        let p32 = a.mk_const0(C_POW2_32);
        let body = mk_nat_mod(a, vx, p32);
        mk_lam(a, 0, nat, body)
    };
    let mod32_def = admit_def(core, C_P34_MOD32, 0, register_p34_sigs, mod32_rhs)?;
    let mod32_unf = admit_unfold(
        core,
        C_P34_MOD32,
        0,
        mod32_def,
        |a| vec![ty_nat(a)],
        register_p34_sigs,
        mod32_rhs,
    )?;

    // 2. C_P34_ADD32
    let add32_rhs = |a: &mut HolArena| {
        let nat = ty_nat(a);
        let vx = a.mk_fvar(0, nat);
        let vy = a.mk_fvar(1, nat);
        let s = mk_nat_add(a, vx, vy);
        let body = mk_p34_mod32(a, s);
        mk_lam_many(a, &[(0, nat), (1, nat)], body)
    };
    let add32_def = admit_def(core, C_P34_ADD32, 0, register_p34_sigs, add32_rhs)?;
    let add32_unf = admit_unfold(
        core,
        C_P34_ADD32,
        0,
        add32_def,
        |a| vec![ty_nat(a), ty_nat(a)],
        register_p34_sigs,
        add32_rhs,
    )?;

    // 3. C_P34_NEG32
    let neg32_rhs = |a: &mut HolArena| {
        let nat = ty_nat(a);
        let vx = a.mk_fvar(0, nat);
        let p32 = a.mk_const0(C_POW2_32);
        let mx = mk_p34_mod32(a, vx);
        let diff = mk_nat_sub(a, p32, mx);
        let body = mk_p34_mod32(a, diff);
        mk_lam(a, 0, nat, body)
    };
    let neg32_def = admit_def(core, C_P34_NEG32, 0, register_p34_sigs, neg32_rhs)?;
    let neg32_unf = admit_unfold(
        core,
        C_P34_NEG32,
        0,
        neg32_def,
        |a| vec![ty_nat(a)],
        register_p34_sigs,
        neg32_rhs,
    )?;

    // 4. C_P34_SUB32
    let sub32_rhs = |a: &mut HolArena| {
        let nat = ty_nat(a);
        let vx = a.mk_fvar(0, nat);
        let vy = a.mk_fvar(1, nat);
        let ny = mk_p34_neg32(a, vy);
        let body = mk_p34_add32(a, vx, ny);
        mk_lam_many(a, &[(0, nat), (1, nat)], body)
    };
    let sub32_def = admit_def(core, C_P34_SUB32, 0, register_p34_sigs, sub32_rhs)?;
    let sub32_unf = admit_unfold(
        core,
        C_P34_SUB32,
        0,
        sub32_def,
        |a| vec![ty_nat(a), ty_nat(a)],
        register_p34_sigs,
        sub32_rhs,
    )?;

    // 5. C_P34_MUL32
    let mul32_rhs = |a: &mut HolArena| {
        let nat = ty_nat(a);
        let vx = a.mk_fvar(0, nat);
        let vy = a.mk_fvar(1, nat);
        let m = mk_nat_mul(a, vx, vy);
        let body = mk_p34_mod32(a, m);
        mk_lam_many(a, &[(0, nat), (1, nat)], body)
    };
    let mul32_def = admit_def(core, C_P34_MUL32, 0, register_p34_sigs, mul32_rhs)?;
    let mul32_unf = admit_unfold(
        core,
        C_P34_MUL32,
        0,
        mul32_def,
        |a| vec![ty_nat(a), ty_nat(a)],
        register_p34_sigs,
        mul32_rhs,
    )?;

    // 6. C_P34_FACT
    let fact_rhs = |a: &mut HolArena| {
        let nat = ty_nat(a);
        let n1 = mk_nat_lit(a, 1);
        let vn = a.mk_fvar(0, nat);
        let vr = a.mk_fvar(1, nat);
        let sn = mk_nat_suc(a, vn);
        let prod = mk_nat_mul(a, sn, vr);
        let step = mk_lam_many(a, &[(0, nat), (1, nat)], prod);
        let vx = a.mk_fvar(2, nat);
        let rec = mk_nat_rec(a, nat, n1, step, vx);
        mk_lam(a, 2, nat, rec)
    };
    let fact_def = admit_def(core, C_P34_FACT, 0, register_p34_sigs, fact_rhs)?;
    let fact_unf = admit_unfold(
        core,
        C_P34_FACT,
        0,
        fact_def,
        |a| vec![ty_nat(a)],
        register_p34_sigs,
        fact_rhs,
    )?;

    let (fact_zero, fact_suc) = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let n_to_n = a.ty_fun(nat, nat);
        let st_ty = a.ty_fun(nat, n_to_n);
        let nz = mk_nat_zero(&mut a);
        let n1 = mk_nat_lit(&mut a, 1);
        let vn = a.mk_fvar(0, nat);
        let vr = a.mk_fvar(1, nat);
        let sn = mk_nat_suc(&mut a, vn);
        let prod = mk_nat_mul(&mut a, sn, vr);
        let step = mk_lam_many(&mut a, &[(0, nat), (1, nat)], prod);

        let fz = {
            let mut tp = TheoryProof::new(&mut a);
            let u = ref_core(core, &mut tp, fact_unf)?;
            let u0 = tp.inst_term(u, vec![(0, nat, nz)]);
            let rz = ref_core(core, &mut tp, prov.nat_rec_zero)?;
            let rz_t = tp.inst_type(rz, vec![(0, nat)]);
            let rz_i = tp.inst_term(rz_t, vec![(0, nat, n1), (1, st_ty, step)]);
            let _ = tp.trans(u0, rz_i);
            admit_tp(core, &tp, "p34_fact_zero")?
        };
        let fs = {
            let mut tp = TheoryProof::new(&mut a);
            let u = ref_core(core, &mut tp, fact_unf)?;
            let us = tp.inst_term(u, vec![(0, nat, sn)]);
            let rs = ref_core(core, &mut tp, prov.nat_rec_suc)?;
            let rs_t = tp.inst_type(rs, vec![(0, nat)]);
            let rs_i = tp.inst_term(rs_t, vec![(0, nat, n1), (1, st_ty, step), (2, nat, vn)]);
            let s1 = tp.trans(us, rs_i);
            let rec_n = mk_nat_rec(tp.arena_mut(), nat, n1, step, vn);
            let b1 = tp.beta(step, vn);
            let r_rec = tp.refl(rec_n);
            let b1_app = tp.mk_comb(b1, r_rec);
            let prod_n = mk_nat_mul(tp.arena_mut(), sn, vr);
            let inner_lam = mk_lam(tp.arena_mut(), 1, nat, prod_n);
            let b2 = tp.beta(inner_lam, rec_n);
            let s2 = tp.trans(b1_app, b2);
            let s3 = tp.trans(s1, s2);
            let u_n = tp.inst_term(u, vec![(0, nat, vn)]);
            let u_n_sym = tp.sym(u_n);
            let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
            let r_sn = tp.refl(sn);
            let rw = tp.app2_eq(mul_c, r_sn, u_n_sym);
            let _ = tp.trans(s3, rw);
            admit_tp(core, &tp, "p34_fact_suc")?
        };
        (fz, fs)
    };

    // 7. C_P34_BINOM
    let binom_rhs = |a: &mut HolArena| {
        let nat = ty_nat(a);
        let n_to_n = a.ty_fun(nat, nat);
        let nz = mk_nat_zero(a);
        let n1 = mk_nat_lit(a, 1);
        let vk = a.mk_fvar(2, nat);
        let cond_c = a.mk_const(C_COND, vec![nat]);
        let k_eq_0 = a.mk_eq_typed(nat, vk, nz);
        let base_body = mk_app3(a, cond_c, k_eq_0, n1, nz);
        let base = mk_lam(a, 2, nat, base_body);

        let vrow = a.mk_fvar(1, n_to_n);
        let pk = mk_nat_pred(a, vk);
        let r_pk = a.mk_app(vrow, pk);
        let r_k = a.mk_app(vrow, vk);
        let sum_r = mk_nat_add(a, r_pk, r_k);
        let step_body = mk_app3(a, cond_c, k_eq_0, n1, sum_r);
        let step = mk_lam_many(a, &[(0, nat), (1, n_to_n), (2, nat)], step_body);

        let vx = a.mk_fvar(3, nat);
        let vy = a.mk_fvar(4, nat);
        let rec = mk_nat_rec(a, n_to_n, base, step, vx);
        let app_y = a.mk_app(rec, vy);
        mk_lam_many(a, &[(3, nat), (4, nat)], app_y)
    };
    let binom_def = admit_def(core, C_P34_BINOM, 0, register_p34_sigs, binom_rhs)?;
    let binom_unf = admit_unfold(
        core,
        C_P34_BINOM,
        0,
        binom_def,
        |a| vec![ty_nat(a), ty_nat(a)],
        register_p34_sigs,
        binom_rhs,
    )?;

    let (binom_zero, binom_suc) = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let n_to_n = a.ty_fun(nat, nat);
        let fn_to_fn = a.ty_fun(n_to_n, n_to_n);
        let st_ty = a.ty_fun(nat, fn_to_fn);
        let nz = mk_nat_zero(&mut a);
        let n1 = mk_nat_lit(&mut a, 1);
        let vk = a.mk_fvar(2, nat);
        let cond_c = a.mk_const(C_COND, vec![nat]);
        let k_eq_0 = a.mk_eq_typed(nat, vk, nz);
        let base_body = mk_app3(&mut a, cond_c, k_eq_0, n1, nz);
        let base = mk_lam(&mut a, 2, nat, base_body);
        let vrow = a.mk_fvar(1, n_to_n);
        let pk = mk_nat_pred(&mut a, vk);
        let r_pk = a.mk_app(vrow, pk);
        let r_k = a.mk_app(vrow, vk);
        let sum_r = mk_nat_add(&mut a, r_pk, r_k);
        let step_body = mk_app3(&mut a, cond_c, k_eq_0, n1, sum_r);
        let step = mk_lam_many(&mut a, &[(0, nat), (1, n_to_n), (2, nat)], step_body);
        let vn = a.mk_fvar(0, nat);
        let sn = mk_nat_suc(&mut a, vn);
        let vy = a.mk_fvar(4, nat);

        let bz = {
            let vy0 = a.mk_fvar(0, nat);
            let mut tp = TheoryProof::new(&mut a);
            let u = ref_core(core, &mut tp, binom_unf)?;
            let u0 = tp.inst_term(u, vec![(0, nat, nz), (1, nat, vy0)]);
            let rz = ref_core(core, &mut tp, prov.nat_rec_zero)?;
            let rz_t = tp.inst_type(rz, vec![(0, n_to_n)]);
            let rz_i = tp.inst_term(rz_t, vec![(0, n_to_n, base), (1, st_ty, step)]);
            let ry = tp.refl(vy0);
            let s1 = tp.mk_comb(rz_i, ry);
            let s2 = tp.beta(base, vy0);
            let _ = tp.trans_chain(&[u0, s1, s2]);
            admit_tp(core, &tp, "p34_binom_zero")?
        };
        let bs = {
            let vy1 = a.mk_fvar(1, nat);
            let mut tp = TheoryProof::new(&mut a);
            let u = ref_core(core, &mut tp, binom_unf)?;
            let us = tp.inst_term(u, vec![(0, nat, sn), (1, nat, vy1)]);
            let rs = ref_core(core, &mut tp, prov.nat_rec_suc)?;
            let rs_t = tp.inst_type(rs, vec![(0, n_to_n)]);
            let rs_i = tp.inst_term(
                rs_t,
                vec![(0, n_to_n, base), (1, st_ty, step), (2, nat, vn)],
            );
            let ry = tp.refl(vy1);
            let s1 = tp.mk_comb(rs_i, ry);
            let rec_n = mk_nat_rec(tp.arena_mut(), n_to_n, base, step, vn);
            let b1 = tp.beta(step, vn);
            let r_rec = tp.refl(rec_n);
            let b1a = tp.mk_comb(b1, r_rec);
            let lam2 = mk_lam_many(tp.arena_mut(), &[(1, n_to_n), (2, nat)], step_body);
            let b2 = tp.beta(lam2, rec_n);
            let b12 = tp.trans(b1a, b2);
            let b12y = tp.mk_comb(b12, ry);
            let r_pk_rec = tp.arena_mut().mk_app(rec_n, pk);
            let r_k_rec = tp.arena_mut().mk_app(rec_n, vk);
            let sum_rec = mk_nat_add(tp.arena_mut(), r_pk_rec, r_k_rec);
            let cond_rec = mk_app3(tp.arena_mut(), cond_c, k_eq_0, n1, sum_rec);
            let lam3 = mk_lam(tp.arena_mut(), 2, nat, cond_rec);
            let b3 = tp.beta(lam3, vy1);
            let s2 = tp.trans_chain(&[us, s1, b12y, b3]);
            let py = mk_nat_pred(tp.arena_mut(), vy1);
            let u_py_raw = tp.inst_term(u, vec![(0, nat, vn), (1, nat, py)]);
            let u_py = tp.sym(u_py_raw);
            let u_y_raw = tp.inst_term(u, vec![(0, nat, vn), (1, nat, vy1)]);
            let u_y = tp.sym(u_y_raw);
            let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
            let add_rw = tp.app2_eq(add_c, u_py, u_y);
            let y_eq_0 = tp.arena_mut().mk_eq_typed(nat, vy1, nz);
            let r_y0 = tp.refl(y_eq_0);
            let r_n1 = tp.refl(n1);
            let c_rw = tp.app_many_eq(cond_c, &[r_y0, r_n1, add_rw]);
            let _ = tp.trans(s2, c_rw);
            let _ = vy;
            admit_tp(core, &tp, "p34_binom_suc")?
        };
        (bz, bs)
    };

    // 8. C_P34_DIFF1
    let diff1_rhs = |a: &mut HolArena| {
        let nat = ty_nat(a);
        let n_to_n = a.ty_fun(nat, nat);
        let vf = a.mk_fvar(0, n_to_n);
        let vx = a.mk_fvar(1, nat);
        let sx = mk_nat_suc(a, vx);
        let fsx = a.mk_app(vf, sx);
        let fx = a.mk_app(vf, vx);
        let body = mk_p34_sub32(a, fsx, fx);
        mk_lam_many(a, &[(0, n_to_n), (1, nat)], body)
    };
    let diff1_def = admit_def(core, C_P34_DIFF1, 0, register_p34_sigs, diff1_rhs)?;
    let diff1_unf = admit_unfold(
        core,
        C_P34_DIFF1,
        0,
        diff1_def,
        |a| {
            let nat = ty_nat(a);
            vec![a.ty_fun(nat, nat), nat]
        },
        register_p34_sigs,
        diff1_rhs,
    )?;

    // 9. C_P34_DIFFN
    let diffn_rhs = |a: &mut HolArena| {
        let nat = ty_nat(a);
        let n_to_n = a.ty_fun(nat, nat);
        let vk = a.mk_fvar(0, nat);
        let vf = a.mk_fvar(1, n_to_n);
        let vr = a.mk_fvar(2, n_to_n);
        let c_d1 = a.mk_const0(C_P34_DIFF1);
        let d1r = a.mk_app(c_d1, vr);
        let step = mk_lam_many(a, &[(3, nat), (2, n_to_n)], d1r);
        let rec = mk_nat_rec(a, n_to_n, vf, step, vk);
        mk_lam_many(a, &[(0, nat), (1, n_to_n)], rec)
    };
    let diffn_def = admit_def(core, C_P34_DIFFN, 0, register_p34_sigs, diffn_rhs)?;
    let diffn_unf = admit_unfold(
        core,
        C_P34_DIFFN,
        0,
        diffn_def,
        |a| {
            let nat = ty_nat(a);
            vec![nat, a.ty_fun(nat, nat)]
        },
        register_p34_sigs,
        diffn_rhs,
    )?;

    let (diffn_zero, diffn_suc) = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let n_to_n = a.ty_fun(nat, nat);
        let fn_to_fn = a.ty_fun(n_to_n, n_to_n);
        let st_ty = a.ty_fun(nat, fn_to_fn);
        let nz = mk_nat_zero(&mut a);
        let vk = a.mk_fvar(0, nat);
        let vf = a.mk_fvar(1, n_to_n);
        let vr = a.mk_fvar(2, n_to_n);
        let c_d1 = a.mk_const0(C_P34_DIFF1);
        let d1r = a.mk_app(c_d1, vr);
        let step = mk_lam_many(&mut a, &[(3, nat), (2, n_to_n)], d1r);
        let sk = mk_nat_suc(&mut a, vk);

        let dz = {
            let vf0 = a.mk_fvar(0, n_to_n);
            let mut tp = TheoryProof::new(&mut a);
            let u = ref_core(core, &mut tp, diffn_unf)?;
            let u0 = tp.inst_term(u, vec![(0, nat, nz), (1, n_to_n, vf0)]);
            let rz = ref_core(core, &mut tp, prov.nat_rec_zero)?;
            let rz_t = tp.inst_type(rz, vec![(0, n_to_n)]);
            let rz_i = tp.inst_term(rz_t, vec![(0, n_to_n, vf0), (1, st_ty, step)]);
            let _ = tp.trans(u0, rz_i);
            admit_tp(core, &tp, "p34_diffn_zero")?
        };
        let ds = {
            let mut tp = TheoryProof::new(&mut a);
            let u = ref_core(core, &mut tp, diffn_unf)?;
            let us = tp.inst_term(u, vec![(0, nat, sk), (1, n_to_n, vf)]);
            let rs = ref_core(core, &mut tp, prov.nat_rec_suc)?;
            let rs_t = tp.inst_type(rs, vec![(0, n_to_n)]);
            let rs_i = tp.inst_term(
                rs_t,
                vec![(0, n_to_n, vf), (1, st_ty, step), (2, nat, vk)],
            );
            let s1 = tp.trans(us, rs_i);
            let rec_k = mk_nat_rec(tp.arena_mut(), n_to_n, vf, step, vk);
            let b1 = tp.beta(step, vk);
            let r_rec = tp.refl(rec_k);
            let b1a = tp.mk_comb(b1, r_rec);
            let lam2 = mk_lam(tp.arena_mut(), 2, n_to_n, d1r);
            let b2 = tp.beta(lam2, rec_k);
            let s2 = tp.trans_chain(&[s1, b1a, b2]);
            let uk_raw = tp.inst_term(u, vec![(0, nat, vk), (1, n_to_n, vf)]);
            let uk = tp.sym(uk_raw);
            let rw = tp.app_eq(c_d1, uk);
            let _ = tp.trans(s2, rw);
            admit_tp(core, &tp, "p34_diffn_suc")?
        };
        (dz, ds)
    };

    // 10. C_P34_SUM
    let sum_rhs = |a: &mut HolArena| {
        let nat = ty_nat(a);
        let n_to_n = a.ty_fun(nat, nat);
        let nz = mk_nat_zero(a);
        let vn = a.mk_fvar(0, nat);
        let vg = a.mk_fvar(1, n_to_n);
        let vi = a.mk_fvar(2, nat);
        let vacc = a.mk_fvar(3, nat);
        let gi = a.mk_app(vg, vi);
        let step_b = mk_p34_add32(a, vacc, gi);
        let step = mk_lam_many(a, &[(2, nat), (3, nat)], step_b);
        let rec = mk_nat_rec(a, nat, nz, step, vn);
        mk_lam_many(a, &[(0, nat), (1, n_to_n)], rec)
    };
    let sum_def = admit_def(core, C_P34_SUM, 0, register_p34_sigs, sum_rhs)?;
    let sum_unf = admit_unfold(
        core,
        C_P34_SUM,
        0,
        sum_def,
        |a| {
            let nat = ty_nat(a);
            vec![nat, a.ty_fun(nat, nat)]
        },
        register_p34_sigs,
        sum_rhs,
    )?;

    let (sum_zero, sum_suc) = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let n_to_n = a.ty_fun(nat, nat);
        let st_ty = a.ty_fun(nat, n_to_n);
        let nz = mk_nat_zero(&mut a);
        let vn = a.mk_fvar(0, nat);
        let vg = a.mk_fvar(1, n_to_n);
        let vi = a.mk_fvar(2, nat);
        let vacc = a.mk_fvar(3, nat);
        let gi = a.mk_app(vg, vi);
        let step_b = mk_p34_add32(&mut a, vacc, gi);
        let step = mk_lam_many(&mut a, &[(2, nat), (3, nat)], step_b);
        let sn = mk_nat_suc(&mut a, vn);

        let sz = {
            let vg0 = a.mk_fvar(0, n_to_n);
            let gi0 = a.mk_app(vg0, vi);
            let step_b0 = mk_p34_add32(&mut a, vacc, gi0);
            let step0 = mk_lam_many(&mut a, &[(2, nat), (3, nat)], step_b0);
            let mut tp = TheoryProof::new(&mut a);
            let u = ref_core(core, &mut tp, sum_unf)?;
            let u0 = tp.inst_term(u, vec![(0, nat, nz), (1, n_to_n, vg0)]);
            let rz = ref_core(core, &mut tp, prov.nat_rec_zero)?;
            let rz_t = tp.inst_type(rz, vec![(0, nat)]);
            let rz_i = tp.inst_term(rz_t, vec![(0, nat, nz), (1, st_ty, step0)]);
            let _ = tp.trans(u0, rz_i);
            admit_tp(core, &tp, "p34_sum_zero")?
        };
        let ss = {
            let mut tp = TheoryProof::new(&mut a);
            let u = ref_core(core, &mut tp, sum_unf)?;
            let us = tp.inst_term(u, vec![(0, nat, sn), (1, n_to_n, vg)]);
            let rs = ref_core(core, &mut tp, prov.nat_rec_suc)?;
            let rs_t = tp.inst_type(rs, vec![(0, nat)]);
            let rs_i = tp.inst_term(rs_t, vec![(0, nat, nz), (1, st_ty, step), (2, nat, vn)]);
            let s1 = tp.trans(us, rs_i);
            let rec_n = mk_nat_rec(tp.arena_mut(), nat, nz, step, vn);
            let b1 = tp.beta(step, vn);
            let r_rec = tp.refl(rec_n);
            let b1a = tp.mk_comb(b1, r_rec);
            let gn = tp.arena_mut().mk_app(vg, vn);
            let add_acc_gn = mk_p34_add32(tp.arena_mut(), vacc, gn);
            let lam2 = mk_lam(tp.arena_mut(), 3, nat, add_acc_gn);
            let b2 = tp.beta(lam2, rec_n);
            let s2 = tp.trans_chain(&[s1, b1a, b2]);
            let un_raw = tp.inst_term(u, vec![(0, nat, vn), (1, n_to_n, vg)]);
            let un = tp.sym(un_raw);
            let add32_c = tp.arena_mut().mk_const0(C_P34_ADD32);
            let r_gn = tp.refl(gn);
            let rw = tp.app2_eq(add32_c, un, r_gn);
            let _ = tp.trans(s2, rw);
            admit_tp(core, &tp, "p34_sum_suc")?
        };
        (sz, ss)
    };

    // 11. Ring expression constructors: VAR, LIT, ADD, SUB, MUL, AND63
    let var_rhs = |a: &mut HolArena| {
        let nat = ty_nat(a);
        let vx = a.mk_fvar(0, nat);
        let body = mk_p34_mod32(a, vx);
        mk_lam(a, 0, nat, body)
    };
    let var_def = admit_def(core, C_P34_VAR, 0, register_p34_sigs, var_rhs)?;
    let var_unf = admit_unfold(
        core,
        C_P34_VAR,
        0,
        var_def,
        |a| vec![ty_nat(a)],
        register_p34_sigs,
        var_rhs,
    )?;

    let lit_rhs = |a: &mut HolArena| {
        let nat = ty_nat(a);
        let vc = a.mk_fvar(0, nat);
        let body = mk_p34_mod32(a, vc);
        mk_lam_many(a, &[(0, nat), (1, nat)], body)
    };
    let lit_def = admit_def(core, C_P34_LIT, 0, register_p34_sigs, lit_rhs)?;
    let lit_unf = admit_unfold(
        core,
        C_P34_LIT,
        0,
        lit_def,
        |a| vec![ty_nat(a), ty_nat(a)],
        register_p34_sigs,
        lit_rhs,
    )?;

    let add_rhs = |a: &mut HolArena| {
        let nat = ty_nat(a);
        let n_to_n = a.ty_fun(nat, nat);
        let vp = a.mk_fvar(0, n_to_n);
        let vq = a.mk_fvar(1, n_to_n);
        let vx = a.mk_fvar(2, nat);
        let px = a.mk_app(vp, vx);
        let qx = a.mk_app(vq, vx);
        let body = mk_p34_add32(a, px, qx);
        mk_lam_many(a, &[(0, n_to_n), (1, n_to_n), (2, nat)], body)
    };
    let add_def = admit_def(core, C_P34_ADD, 0, register_p34_sigs, add_rhs)?;
    let add_unf = admit_unfold(
        core,
        C_P34_ADD,
        0,
        add_def,
        |a| {
            let nat = ty_nat(a);
            let f = a.ty_fun(nat, nat);
            vec![f, f, nat]
        },
        register_p34_sigs,
        add_rhs,
    )?;

    let sub_rhs = |a: &mut HolArena| {
        let nat = ty_nat(a);
        let n_to_n = a.ty_fun(nat, nat);
        let vp = a.mk_fvar(0, n_to_n);
        let vq = a.mk_fvar(1, n_to_n);
        let vx = a.mk_fvar(2, nat);
        let px = a.mk_app(vp, vx);
        let qx = a.mk_app(vq, vx);
        let body = mk_p34_sub32(a, px, qx);
        mk_lam_many(a, &[(0, n_to_n), (1, n_to_n), (2, nat)], body)
    };
    let sub_def = admit_def(core, C_P34_SUB, 0, register_p34_sigs, sub_rhs)?;
    let sub_unf = admit_unfold(
        core,
        C_P34_SUB,
        0,
        sub_def,
        |a| {
            let nat = ty_nat(a);
            let f = a.ty_fun(nat, nat);
            vec![f, f, nat]
        },
        register_p34_sigs,
        sub_rhs,
    )?;

    let mul_rhs = |a: &mut HolArena| {
        let nat = ty_nat(a);
        let n_to_n = a.ty_fun(nat, nat);
        let vp = a.mk_fvar(0, n_to_n);
        let vq = a.mk_fvar(1, n_to_n);
        let vx = a.mk_fvar(2, nat);
        let px = a.mk_app(vp, vx);
        let qx = a.mk_app(vq, vx);
        let body = mk_p34_mul32(a, px, qx);
        mk_lam_many(a, &[(0, n_to_n), (1, n_to_n), (2, nat)], body)
    };
    let mul_def = admit_def(core, C_P34_MUL, 0, register_p34_sigs, mul_rhs)?;
    let mul_unf = admit_unfold(
        core,
        C_P34_MUL,
        0,
        mul_def,
        |a| {
            let nat = ty_nat(a);
            let f = a.ty_fun(nat, nat);
            vec![f, f, nat]
        },
        register_p34_sigs,
        mul_rhs,
    )?;

    let and63_rhs = |a: &mut HolArena| {
        let nat = ty_nat(a);
        let vx = a.mk_fvar(0, nat);
        let n64 = mk_nat_lit(a, 64);
        let body = mk_nat_mod(a, vx, n64);
        mk_lam(a, 0, nat, body)
    };
    let and63_def = admit_def(core, C_P34_AND63, 0, register_p34_sigs, and63_rhs)?;
    let and63_unf = admit_unfold(
        core,
        C_P34_AND63,
        0,
        and63_def,
        |a| vec![ty_nat(a)],
        register_p34_sigs,
        and63_rhs,
    )?;

    // 12. C_P34_GOOD, C_P34_IS_RING_FN, C_P34_EQUIV, C_P34_AGREES34
    let good_rhs = |a: &mut HolArena| {
        let nat = ty_nat(a);
        let n_to_n = a.ty_fun(nat, nat);
        let vf = a.mk_fvar(0, n_to_n);
        let vk = a.mk_fvar(1, nat);
        let vx = a.mk_fvar(2, nat);
        let vq = a.mk_fvar(3, nat);
        let dk = mk_p34_diffn(a, vk, vf, vx);
        let lhs = mk_p34_mod32(a, dk);
        let fk = mk_p34_fact(a, vk);
        let rhs = mk_p34_mul32(a, fk, vq);
        let eq = a.mk_eq_typed(nat, lhs, rhs);
        let ex_q = mk_c_exists(a, 3, nat, eq);
        let all_x = mk_c_forall(a, 2, nat, ex_q);
        let body = mk_c_forall(a, 1, nat, all_x);
        mk_lam(a, 0, n_to_n, body)
    };
    let good_def = admit_def(core, C_P34_GOOD, 0, register_p34_sigs, good_rhs)?;
    let good_unf = admit_unfold(
        core,
        C_P34_GOOD,
        0,
        good_def,
        |a| {
            let nat = ty_nat(a);
            vec![a.ty_fun(nat, nat)]
        },
        register_p34_sigs,
        good_rhs,
    )?;

    let is_ring_rhs = |a: &mut HolArena| {
        let b = a.ty_bool();
        let nat = ty_nat(a);
        let n_to_n = a.ty_fun(nat, nat);
        let pred_ty = a.ty_fun(n_to_n, b);
        let vf = a.mk_fvar(0, n_to_n);
        let vp = a.mk_fvar(1, pred_ty);
        let hyp = mk_ring_closure_hyp(a, vp);
        let pf = a.mk_app(vp, vf);
        let imp = mk_c_imp(a, hyp, pf);
        let body = mk_c_forall(a, 1, pred_ty, imp);
        mk_lam(a, 0, n_to_n, body)
    };
    let is_ring_def = admit_def(core, C_P34_IS_RING_FN, 0, register_p34_sigs, is_ring_rhs)?;
    let is_ring_fn_unf = admit_unfold(
        core,
        C_P34_IS_RING_FN,
        0,
        is_ring_def,
        |a| {
            let nat = ty_nat(a);
            vec![a.ty_fun(nat, nat)]
        },
        register_p34_sigs,
        is_ring_rhs,
    )?;

    let equiv_rhs = |a: &mut HolArena| {
        let nat = ty_nat(a);
        let n_to_n = a.ty_fun(nat, nat);
        let vp = a.mk_fvar(0, n_to_n);
        let vq = a.mk_fvar(1, n_to_n);
        let vx = a.mk_fvar(2, nat);
        let px = a.mk_app(vp, vx);
        let qx = a.mk_app(vq, vx);
        let lhs = mk_p34_mod32(a, px);
        let rhs = mk_p34_mod32(a, qx);
        let eq = a.mk_eq_typed(nat, lhs, rhs);
        let body = mk_c_forall(a, 2, nat, eq);
        mk_lam_many(a, &[(0, n_to_n), (1, n_to_n)], body)
    };
    let equiv_def = admit_def(core, C_P34_EQUIV, 0, register_p34_sigs, equiv_rhs)?;
    let equiv_unf = admit_unfold(
        core,
        C_P34_EQUIV,
        0,
        equiv_def,
        |a| {
            let nat = ty_nat(a);
            let f = a.ty_fun(nat, nat);
            vec![f, f]
        },
        register_p34_sigs,
        equiv_rhs,
    )?;

    let agrees34_rhs = |a: &mut HolArena| {
        let nat = ty_nat(a);
        let n_to_n = a.ty_fun(nat, nat);
        let vp = a.mk_fvar(0, n_to_n);
        let vq = a.mk_fvar(1, n_to_n);
        let vk = a.mk_fvar(2, nat);
        let n34 = mk_nat_lit(a, 34);
        let k_lt_34 = mk_nat_lt(a, vk, n34);
        let pk = a.mk_app(vp, vk);
        let qk = a.mk_app(vq, vk);
        let lhs = mk_p34_mod32(a, pk);
        let rhs = mk_p34_mod32(a, qk);
        let eq = a.mk_eq_typed(nat, lhs, rhs);
        let imp = mk_c_imp(a, k_lt_34, eq);
        let body = mk_c_forall(a, 2, nat, imp);
        mk_lam_many(a, &[(0, n_to_n), (1, n_to_n)], body)
    };
    let agrees34_def = admit_def(core, C_P34_AGREES34, 0, register_p34_sigs, agrees34_rhs)?;
    let agrees34_unf = admit_unfold(
        core,
        C_P34_AGREES34,
        0,
        agrees34_def,
        |a| {
            let nat = ty_nat(a);
            let f = a.ty_fun(nat, nat);
            vec![f, f]
        },
        register_p34_sigs,
        agrees34_rhs,
    )?;

    Ok(Poly34Defs {
        mod32_unf,
        add32_unf,
        neg32_unf,
        sub32_unf,
        mul32_unf,
        fact_zero,
        fact_suc,
        binom_zero,
        binom_suc,
        diff1_unf,
        diffn_zero,
        diffn_suc,
        sum_zero,
        sum_suc,
        good_unf,
        is_ring_fn_unf,
        var_unf,
        lit_unf,
        add_unf,
        sub_unf,
        mul_unf,
        equiv_unf,
        agrees34_unf,
        and63_unf,
    })
}

/// Admits foundational `mod 2^32` lemmas and `⊢ C_P34_MOD32 (C_P34_FACT 34) = 0`.
pub fn admit_p34_mod32_lemmas(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    defs: &Poly34Defs,
) -> Result<Poly34Mod32Lemmas, String> {
    let prov = &bundle.chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let num = &bundle.num;

    // 1. p32_ne_0: `⊢ ~(C_POW2_32 = 0)`
    let p32_ne_0 = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let p32 = a.mk_const0(C_POW2_32);
        let nz = mk_nat_zero(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let p32_eq = ref_core(core, &mut tp, num.pow2_32_eq_num)?;
        let neq = prove_cf_neq(&mut tp, prov, num, 1u64 << 32, 0)?;
        let eq_c = tp.arena_mut().mk_eq_const(nat);
        let r_nz = tp.refl(nz);
        let rw = tp.app2_eq(eq_c, p32_eq, r_nz);
        let h_eq = tp.arena_mut().mk_eq_typed(nat, p32, nz);
        let a_eq = tp.assume(h_eq);
        let num_eq = tp.eq_mp(rw, a_eq);
        let fls = tp.not_elim(l, neq, num_eq);
        let _ = tp.not_intro(l, h_eq, fls);
        admit_tp(core, &tp, "p34_p32_ne_0")?
    };

    // 2. mod32_div_mod: `⊢ a = C_POW2_32 * (a / C_POW2_32) + C_P34_MOD32 a /\ C_P34_MOD32 a < C_POW2_32`
    let mod32_div_mod = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let va = a.mk_fvar(0, nat);
        let p32 = a.mk_const0(C_POW2_32);
        let mut tp = TheoryProof::new(&mut a);
        let dm = ref_core(core, &mut tp, prov.nat_div_mod)?;
        let pne = ref_core(core, &mut tp, p32_ne_0)?;
        let u = ref_core(core, &mut tp, defs.mod32_unf)?;
        let dm_i = tp.inst_term(dm, vec![(0, nat, va), (1, nat, p32)]);
        let dm_p = tp.mp(l, dm_i, pne);
        let eq_p_raw = tp.conj_l(l, dm_p);
        let eq_p = tp.sym(eq_p_raw);
        let lt_p = tp.conj_r(l, dm_p);
        let u_a = tp.inst_term(u, vec![(0, nat, va)]);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let eq_c = tp.arena_mut().mk_eq_const(nat);
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let div_a = mk_nat_div(tp.arena_mut(), va, p32);
        let q_term = mk_nat_mul(tp.arena_mut(), p32, div_a);
        let r_q = tp.refl(q_term);
        let sum_rw = tp.app2_eq(add_c, r_q, u_a);
        let r_va = tp.refl(va);
        let eq_rw = tp.app2_eq(eq_c, r_va, sum_rw);
        let eq_fin = tp.eq_mp_rev(eq_rw, eq_p);
        let r_p32 = tp.refl(p32);
        let lt_rw = tp.app2_eq(lt_c, u_a, r_p32);
        let lt_fin = tp.eq_mp_rev(lt_rw, lt_p);
        let _ = tp.conj(l, eq_fin, lt_fin);
        admit_tp(core, &tp, "p34_mod32_div_mod")?
    };

    // 3. mod32_lt
    let mod32_lt = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let dm = ref_core(core, &mut tp, mod32_div_mod)?;
        let _ = tp.conj_r(l, dm);
        admit_tp(core, &tp, "p34_mod32_lt")?
    };

    // 4. mod32_id: `⊢ a < C_POW2_32 ==> C_P34_MOD32 a = a`
    let mod32_id = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let va = a.mk_fvar(0, nat);
        let p32 = a.mk_const0(C_POW2_32);
        let h = mk_nat_lt(&mut a, va, p32);
        let mut tp = TheoryProof::new(&mut a);
        let mid = ref_core(core, &mut tp, prov.nat_mod_id)?;
        let u = ref_core(core, &mut tp, defs.mod32_unf)?;
        let a_h = tp.assume(h);
        let mid_i = tp.inst_term(mid, vec![(0, nat, va), (1, nat, p32)]);
        let eq1 = tp.mp(l, mid_i, a_h);
        let u_a = tp.inst_term(u, vec![(0, nat, va)]);
        let eq2 = tp.trans(u_a, eq1);
        let _ = tp.disch(l, h, eq2);
        admit_tp(core, &tp, "p34_mod32_id")?
    };

    // 5. mod32_mod32: `⊢ C_P34_MOD32 (C_P34_MOD32 a) = C_P34_MOD32 a`
    let mod32_mod32 = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let va = a.mk_fvar(0, nat);
        let ma = mk_p34_mod32(&mut a, va);
        let mut tp = TheoryProof::new(&mut a);
        let mlt = ref_core(core, &mut tp, mod32_lt)?;
        let mid = ref_core(core, &mut tp, mod32_id)?;
        let mid_i = tp.inst_term(mid, vec![(0, nat, ma)]);
        let _ = tp.mp(l, mid_i, mlt);
        admit_tp(core, &tp, "p34_mod32_mod32")?
    };

    // 6. mod32_unique: `⊢ r < C_POW2_32 ==> a = C_POW2_32 * q + r ==> C_P34_MOD32 a = r`
    let mod32_unique = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let va = a.mk_fvar(0, nat);
        let vq = a.mk_fvar(1, nat);
        let vr = a.mk_fvar(2, nat);
        let p32 = a.mk_const0(C_POW2_32);
        let h_r = mk_nat_lt(&mut a, vr, p32);
        let pq = mk_nat_mul(&mut a, p32, vq);
        let pqr = mk_nat_add(&mut a, pq, vr);
        let h_eq = a.mk_eq_typed(nat, va, pqr);
        let mut tp = TheoryProof::new(&mut a);
        let dm = ref_core(core, &mut tp, mod32_div_mod)?;
        let uq = ref_core(core, &mut tp, prov.nat_div_mod_unique)?;
        let pne = ref_core(core, &mut tp, p32_ne_0)?;
        let a_hr = tp.assume(h_r);
        let a_heq = tp.assume(h_eq);
        let dm_eq = tp.conj_l(l, dm);
        let dm_lt = tp.conj_r(l, dm);
        let dm_eq_s = tp.sym(dm_eq);
        let eq_both = tp.trans(dm_eq_s, a_heq);
        let div_a = mk_nat_div(tp.arena_mut(), va, p32);
        let mod_a = mk_p34_mod32(tp.arena_mut(), va);
        let uq_i = tp.inst_term(
            uq,
            vec![
                (0, nat, p32),
                (1, nat, div_a),
                (2, nat, mod_a),
                (3, nat, vq),
                (4, nat, vr),
            ],
        );
        let pair_eq = tp.mp_many(l, uq_i, &[pne, dm_lt, a_hr, eq_both]);
        let r_eq = tp.conj_r(l, pair_eq);
        let _ = tp.disch_many(l, &[h_r, h_eq], r_eq);
        admit_tp(core, &tp, "p34_mod32_unique")?
    };

    // 7. mod32_add_mul_m: `⊢ C_P34_MOD32 (C_POW2_32 * k + a) = C_P34_MOD32 a`
    let mod32_add_mul_m = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let vk = a.mk_fvar(0, nat);
        let va = a.mk_fvar(1, nat);
        let p32 = a.mk_const0(C_POW2_32);
        let mut tp = TheoryProof::new(&mut a);
        let dm = ref_core(core, &mut tp, mod32_div_mod)?;
        let uq = ref_core(core, &mut tp, mod32_unique)?;
        let aa = ref_core(core, &mut tp, prov.nat_add_assoc)?;
        let md = ref_core(core, &mut tp, num.mul_distrib_r)?;
        let mc = ref_core(core, &mut tp, num.mul_comm)?;
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);

        let dm_i = tp.inst_term(dm, vec![(0, nat, va)]);
        let dm_eq = tp.conj_l(l, dm_i);
        let dm_lt = tp.conj_r(l, dm_i);
        let div_a = mk_nat_div(tp.arena_mut(), va, p32);
        let mod_a = mk_p34_mod32(tp.arena_mut(), va);
        let pk = mk_nat_mul(tp.arena_mut(), p32, vk);
        let pda = mk_nat_mul(tp.arena_mut(), p32, div_a);

        // p32 * k + a = p32 * k + (p32 * (a / p32) + mod32 a)
        let r_pk = tp.refl(pk);
        let s1 = tp.app2_eq(add_c, r_pk, dm_eq);
        // = (p32 * k + p32 * (a / p32)) + mod32 a
        let aa_i = tp.inst_term(aa, vec![(0, nat, pk), (1, nat, pda), (2, nat, mod_a)]);
        let s2 = tp.sym(aa_i);
        // p32 * k + p32 * (a / p32) = p32 * (k + a / p32)
        let c1 = tp.inst_term(mc, vec![(0, nat, p32), (1, nat, vk)]);
        let c2 = tp.inst_term(mc, vec![(0, nat, p32), (1, nat, div_a)]);
        let c12 = tp.app2_eq(add_c, c1, c2);
        let md_i = tp.inst_term(md, vec![(0, nat, vk), (1, nat, div_a), (2, nat, p32)]);
        let md_s = tp.sym(md_i);
        let k_plus_da = mk_nat_add(tp.arena_mut(), vk, div_a);
        let c3 = tp.inst_term(mc, vec![(0, nat, k_plus_da), (1, nat, p32)]);
        let fac = tp.trans_chain(&[c12, md_s, c3]);
        let r_ma = tp.refl(mod_a);
        let s3 = tp.app2_eq(add_c, fac, r_ma);
        let eq_fin = tp.trans_chain(&[s1, s2, s3]);
        let lhs_t = mk_nat_add(tp.arena_mut(), pk, va);
        let uq_i = tp.inst_term(
            uq,
            vec![(0, nat, lhs_t), (1, nat, k_plus_da), (2, nat, mod_a)],
        );
        let _ = tp.mp_many(l, uq_i, &[dm_lt, eq_fin]);
        admit_tp(core, &tp, "p34_mod32_add_mul_m")?
    };

    // 8. mod32_add_l: `⊢ C_P34_MOD32 (C_P34_MOD32 a + b) = C_P34_MOD32 (a + b)`
    let mod32_add_l = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let va = a.mk_fvar(0, nat);
        let vb = a.mk_fvar(1, nat);
        let p32 = a.mk_const0(C_POW2_32);
        let mut tp = TheoryProof::new(&mut a);
        let dm = ref_core(core, &mut tp, mod32_div_mod)?;
        let amm = ref_core(core, &mut tp, mod32_add_mul_m)?;
        let aa = ref_core(core, &mut tp, prov.nat_add_assoc)?;
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let mod32_c = tp.arena_mut().mk_const0(C_P34_MOD32);

        let dm_i = tp.inst_term(dm, vec![(0, nat, va)]);
        let dm_eq = tp.conj_l(l, dm_i);
        let div_a = mk_nat_div(tp.arena_mut(), va, p32);
        let mod_a = mk_p34_mod32(tp.arena_mut(), va);
        let pda = mk_nat_mul(tp.arena_mut(), p32, div_a);
        // a + b = (p32 * div_a + mod_a) + b = p32 * div_a + (mod_a + b)
        let r_vb = tp.refl(vb);
        let s1 = tp.app2_eq(add_c, dm_eq, r_vb);
        let aa_i = tp.inst_term(aa, vec![(0, nat, pda), (1, nat, mod_a), (2, nat, vb)]);
        let eq_sum = tp.trans(s1, aa_i);
        let m_eq = tp.app_eq(mod32_c, eq_sum);
        let ma_b = mk_nat_add(tp.arena_mut(), mod_a, vb);
        let amm_i = tp.inst_term(amm, vec![(0, nat, div_a), (1, nat, ma_b)]);
        let fin = tp.trans(m_eq, amm_i);
        let _ = tp.sym(fin);
        admit_tp(core, &tp, "p34_mod32_add_l")?
    };

    // 9. mod32_add_r: `⊢ C_P34_MOD32 (a + C_P34_MOD32 b) = C_P34_MOD32 (a + b)`
    let mod32_add_r = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let va = a.mk_fvar(0, nat);
        let vb = a.mk_fvar(1, nat);
        let mut tp = TheoryProof::new(&mut a);
        let al = ref_core(core, &mut tp, mod32_add_l)?;
        let ac = ref_core(core, &mut tp, prov.nat_add_comm)?;
        let mod32_c = tp.arena_mut().mk_const0(C_P34_MOD32);
        let mb = mk_p34_mod32(tp.arena_mut(), vb);
        let c1 = tp.inst_term(ac, vec![(0, nat, va), (1, nat, mb)]);
        let s1 = tp.app_eq(mod32_c, c1);
        let al_i = tp.inst_term(al, vec![(0, nat, vb), (1, nat, va)]);
        let c2 = tp.inst_term(ac, vec![(0, nat, vb), (1, nat, va)]);
        let s3 = tp.app_eq(mod32_c, c2);
        let _ = tp.trans_chain(&[s1, al_i, s3]);
        admit_tp(core, &tp, "p34_mod32_add_r")?
    };

    // 10. mod32_mul_r: `⊢ C_P34_MOD32 (a * C_P34_MOD32 b) = C_P34_MOD32 (a * b)`
    let mod32_mul_r = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let va = a.mk_fvar(0, nat);
        let vb = a.mk_fvar(1, nat);
        let p32 = a.mk_const0(C_POW2_32);
        let mut tp = TheoryProof::new(&mut a);
        let dm = ref_core(core, &mut tp, mod32_div_mod)?;
        let amm = ref_core(core, &mut tp, mod32_add_mul_m)?;
        let md = ref_core(core, &mut tp, num.mul_distrib_r)?;
        let mc = ref_core(core, &mut tp, num.mul_comm)?;
        let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let mod32_c = tp.arena_mut().mk_const0(C_P34_MOD32);

        // Need mul_assoc for (p32 * db) * a = p32 * (db * a); prove inline via induction?
        // Easier: prove mul_assoc once right here!
        let mul_assoc_h = admit_nat_mul_assoc(core, bundle)?;
        let ma = ref_core(core, &mut tp, mul_assoc_h)?;

        let dm_i = tp.inst_term(dm, vec![(0, nat, vb)]);
        let dm_eq = tp.conj_l(l, dm_i);
        let div_b = mk_nat_div(tp.arena_mut(), vb, p32);
        let mod_b = mk_p34_mod32(tp.arena_mut(), vb);
        let pdb = mk_nat_mul(tp.arena_mut(), p32, div_b);
        // a * b = b * a = (p32 * div_b + mod_b) * a = (p32 * div_b) * a + mod_b * a
        //       = p32 * (div_b * a) + a * mod_b
        let s0 = tp.inst_term(mc, vec![(0, nat, va), (1, nat, vb)]);
        let r_va = tp.refl(va);
        let s1 = tp.app2_eq(mul_c, dm_eq, r_va);
        let md_i = tp.inst_term(md, vec![(0, nat, pdb), (1, nat, mod_b), (2, nat, va)]);
        let ma_i = tp.inst_term(ma, vec![(0, nat, p32), (1, nat, div_b), (2, nat, va)]);
        let mc_mb = tp.inst_term(mc, vec![(0, nat, mod_b), (1, nat, va)]);
        let s2 = tp.app2_eq(add_c, ma_i, mc_mb);
        let eq_prod = tp.trans_chain(&[s0, s1, md_i, s2]);
        let m_eq = tp.app_eq(mod32_c, eq_prod);
        let db_a = mk_nat_mul(tp.arena_mut(), div_b, va);
        let a_mb = mk_nat_mul(tp.arena_mut(), va, mod_b);
        let amm_i = tp.inst_term(amm, vec![(0, nat, db_a), (1, nat, a_mb)]);
        let fin = tp.trans(m_eq, amm_i);
        let _ = tp.sym(fin);
        admit_tp(core, &tp, "p34_mod32_mul_r")?
    };

    // 11. mod32_mul_l: `⊢ C_P34_MOD32 (C_P34_MOD32 a * b) = C_P34_MOD32 (a * b)`
    let mod32_mul_l = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let va = a.mk_fvar(0, nat);
        let vb = a.mk_fvar(1, nat);
        let mut tp = TheoryProof::new(&mut a);
        let mr = ref_core(core, &mut tp, mod32_mul_r)?;
        let mc = ref_core(core, &mut tp, num.mul_comm)?;
        let mod32_c = tp.arena_mut().mk_const0(C_P34_MOD32);
        let ma = mk_p34_mod32(tp.arena_mut(), va);
        let c1 = tp.inst_term(mc, vec![(0, nat, ma), (1, nat, vb)]);
        let s1 = tp.app_eq(mod32_c, c1);
        let mr_i = tp.inst_term(mr, vec![(0, nat, vb), (1, nat, va)]);
        let c2 = tp.inst_term(mc, vec![(0, nat, vb), (1, nat, va)]);
        let s3 = tp.app_eq(mod32_c, c2);
        let _ = tp.trans_chain(&[s1, mr_i, s3]);
        admit_tp(core, &tp, "p34_mod32_mul_l")?
    };

    // 12. fact34_mod32_zero: `⊢ C_P34_MOD32 (C_P34_FACT 34) = 0` (`v2(34!) = 32`)
    let fact34_mod32_zero = prove_fact34_mod32_zero(
        core,
        bundle,
        defs.mod32_unf,
        defs.fact_zero,
        defs.fact_suc,
        mod32_mul_r,
    )?;

    Ok(Poly34Mod32Lemmas {
        p32_ne_0,
        mod32_div_mod,
        mod32_lt,
        mod32_id,
        mod32_mod32,
        mod32_unique,
        mod32_add_mul_m,
        mod32_add_l,
        mod32_add_r,
        mod32_mul_r,
        mod32_mul_l,
        fact34_mod32_zero,
    })
}

/// Admits `⊢ (a * b) * c = a * (b * c)` in `0x07` HOL-W.
fn admit_nat_mul_assoc(core: &mut Core, bundle: &CheckerForgeBundle) -> Result<Hash, String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;
    let num = &bundle.num;
    let mut a = TheoryArena::new();
    register_p34_sigs(&mut a);
    let nat = ty_nat(&mut a);
    let va = a.mk_fvar(0, nat);
    let vb = a.mk_fvar(1, nat);
    let vc = a.mk_fvar(2, nat);
    let nz = mk_nat_zero(&mut a);
    let ab = mk_nat_mul(&mut a, va, vb);
    let lhs0 = mk_nat_mul(&mut a, ab, vc);
    let bc = mk_nat_mul(&mut a, vb, vc);
    let rhs0 = mk_nat_mul(&mut a, va, bc);
    let eq0 = a.mk_eq_typed(nat, lhs0, rhs0);
    let pred = mk_lam(&mut a, 0, nat, eq0);

    let mut tp = TheoryProof::new(&mut a);
    let mz = ref_core(core, &mut tp, prov.nat_mul_zero)?;
    let ms = ref_core(core, &mut tp, prov.nat_mul_suc)?;
    let md = ref_core(core, &mut tp, num.mul_distrib_r)?;
    let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
    let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);

    let p0 = {
        let mz_b = tp.inst_term(mz, vec![(0, nat, vb)]);
        let r_vc = tp.refl(vc);
        let s1 = tp.app2_eq(mul_c, mz_b, r_vc);
        let mz_c = tp.inst_term(mz, vec![(0, nat, vc)]);
        let mz_bc = tp.inst_term(mz, vec![(0, nat, bc)]);
        let mz_bc_s = tp.sym(mz_bc);
        let eq_z = tp.trans_chain(&[s1, mz_c, mz_bc_s]);
        let bz = tp.beta(pred, nz);
        tp.eq_mp_rev(bz, eq_z)
    };
    let ps = {
        let pa = tp.arena_mut().mk_app(pred, va);
        let apa = tp.assume(pa);
        let bva = tp.beta(pred, va);
        let ih = tp.eq_mp(bva, apa);
        let sa = mk_nat_suc(tp.arena_mut(), va);
        let ms_ab = tp.inst_term(ms, vec![(0, nat, va), (1, nat, vb)]);
        let r_vc = tp.refl(vc);
        let s1 = tp.app2_eq(mul_c, ms_ab, r_vc);
        let md_i = tp.inst_term(md, vec![(0, nat, vb), (1, nat, ab), (2, nat, vc)]);
        let r_bc = tp.refl(bc);
        let s2 = tp.app2_eq(add_c, r_bc, ih);
        let ms_abc = tp.inst_term(ms, vec![(0, nat, va), (1, nat, bc)]);
        let ms_s = tp.sym(ms_abc);
        let eq_s = tp.trans_chain(&[s1, md_i, s2, ms_s]);
        let bsa = tp.beta(pred, sa);
        let psa = tp.eq_mp_rev(bsa, eq_s);
        let dp = tp.disch(l, pa, psa);
        tp.forall_intro(l, 0, nat, dp)
    };
    let all_a = crate::proof_helpers::nat_induction_step(&mut tp, nl, pred, p0, ps);
    let _ = tp.forall_elim(l, all_a, va);
    admit_tp(core, &tp, "p34_nat_mul_assoc")
}

/// Proves `⊢ C_P34_MOD32 (C_P34_FACT 34) = 0` (`v2(34!) = 32`) in `0x07` HOL-W!
pub fn prove_fact34_mod32_zero(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    mod32_unf: Hash,
    fact_zero: Hash,
    fact_suc: Hash,
    mod32_mul_r_h: Hash,
) -> Result<Hash, String> {
    let prov = &bundle.chkvm.prov_holw;
    let num = &bundle.num;
    let mut a = TheoryArena::new();
    register_p34_sigs(&mut a);
    let nat = ty_nat(&mut a);
    let mut tp = TheoryProof::new(&mut a);

    let mod32_u = ref_core(core, &mut tp, mod32_unf)?;
    let fz = ref_core(core, &mut tp, fact_zero)?;
    let fs = ref_core(core, &mut tp, fact_suc)?;
    let mul_r = ref_core(core, &mut tp, mod32_mul_r_h)?;
    let p32_eq = ref_core(core, &mut tp, num.pow2_32_eq_num)?;
    let mod32_c = tp.arena_mut().mk_const0(C_P34_MOD32);
    let mod_c = tp.arena_mut().mk_const0(C_NAT_MOD);
    let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);

    let mut acc_val: u64 = 1;
    let mut cur_eq = {
        let s1 = tp.app_eq(mod32_c, fz);
        let n1_u = mk_nat_lit(tp.arena_mut(), 1);
        let u1 = tp.inst_term(mod32_u, vec![(0, nat, n1_u)]);
        let n1_eq = prove_cf_unary_eq_num(&mut tp, prov, num, 1);
        let m1 = tp.app2_eq(mod_c, n1_eq, p32_eq);
        let (_, r1) = prove_cf_div_mod(&mut tp, prov, num, 1, 1u64 << 32)?;
        tp.trans_chain(&[s1, u1, m1, r1])
    };

    for k in 1u64..=34 {
        let km1_u = mk_nat_lit(tp.arena_mut(), (k - 1) as u32);
        let k_u = mk_nat_lit(tp.arena_mut(), k as u32);
        let fs_i = tp.inst_term(fs, vec![(0, nat, km1_u)]);
        let s1 = tp.app_eq(mod32_c, fs_i);
        let fact_km1 = mk_p34_fact(tp.arena_mut(), km1_u);
        let mr_i = tp.inst_term(mul_r, vec![(0, nat, k_u), (1, nat, fact_km1)]);
        let s2 = tp.sym(mr_i);
        let k_num_eq = prove_cf_unary_eq_num(&mut tp, prov, num, k as u32);
        let mul_rw = tp.app2_eq(mul_c, k_num_eq, cur_eq);
        let prod_eq = prove_cf_mul(&mut tp, prov, num, k, acc_val);
        let prod_v = k * acc_val;
        let mul_tot = tp.trans(mul_rw, prod_eq);
        let s3 = tp.app_eq(mod32_c, mul_tot);
        let prod_tm = mk_cf_num(tp.arena_mut(), prod_v);
        let u_p = tp.inst_term(mod32_u, vec![(0, nat, prod_tm)]);
        let r_prod = tp.refl(prod_tm);
        let m_p = tp.app2_eq(mod_c, r_prod, p32_eq);
        let (_, r_p) = prove_cf_div_mod(&mut tp, prov, num, prod_v, 1u64 << 32)?;
        acc_val = prod_v % (1u64 << 32);
        cur_eq = tp.trans_chain(&[s1, s2, s3, u_p, m_p, r_p]);
    }
    if acc_val != 0 {
        return Err(format!("expected 34! mod 2^32 == 0, got {acc_val}"));
    }
    let _ = cur_eq;
    admit_tp(core, &tp, "p34_fact34_mod32_zero")
}

/// Admits `⊢ a <= b ==> a + (b - a) = b` in `0x07`.
fn admit_p34_nat_add_sub_of_le(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
) -> Result<Hash, String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;
    let ltu_h = admit_unfold_kernel_const(
        core,
        C_NAT_LT,
        |a| vec![ty_nat(a), ty_nat(a)],
        register_p34_sigs,
        "p34_nat_lt_unf",
    )?;
    let mut a = TheoryArena::new();
    register_p34_sigs(&mut a);
    let b_ty = a.ty_bool();
    let nat = ty_nat(&mut a);
    let va = a.mk_fvar(0, nat);
    let vb = a.mk_fvar(1, nat);
    let vm = a.mk_fvar(2, nat);
    let nz = mk_nat_zero(&mut a);

    let h0 = mk_nat_le(&mut a, va, vb);
    let diff0 = mk_nat_sub(&mut a, vb, va);
    let sum0 = mk_nat_add(&mut a, va, diff0);
    let eq0 = a.mk_eq_typed(nat, sum0, vb);
    let imp0 = mk_c_imp(&mut a, h0, eq0);
    let all_b0 = mk_c_forall(&mut a, 1, nat, imp0);
    let pred = mk_lam(&mut a, 0, nat, all_b0);

    let mut tp = TheoryProof::new(&mut a);
    let nc = ref_core(core, &mut tp, bundle.vm.nat_cases)?;
    let az = ref_core(core, &mut tp, prov.nat_add_zero)?;
    let as_r = ref_core(core, &mut tp, prov.nat_add_suc)?;
    let sz = ref_core(core, &mut tp, prov.nat_sub_zero)?;
    let sac = ref_core(core, &mut tp, prov.nat_sub_add_cancel)?;
    let nlt0 = ref_core(core, &mut tp, prov.nat_not_lt_zero)?;
    let lsi = ref_core(core, &mut tp, prov.nat_lt_suc_iff)?;
    let ltu = ref_core(core, &mut tp, ltu_h)?;
    let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
    let sub_c = tp.arena_mut().mk_const0(C_NAT_SUB);
    let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
    let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);

    let p_zero = {
        let h = mk_nat_le(tp.arena_mut(), nz, vb);
        let bmz = mk_nat_sub(tp.arena_mut(), vb, nz);
        let s1 = tp.inst_term(az, vec![(0, nat, bmz)]);
        let s2 = tp.inst_term(sz, vec![(0, nat, vb)]);
        let eq_b = tp.trans(s1, s2);
        let d = tp.disch(l, h, eq_b);
        let all_b = tp.forall_intro(l, 1, nat, d);
        let bz = tp.beta(pred, nz);
        tp.eq_mp_rev(bz, all_b)
    };
    let p_step = {
        let pa_app = tp.arena_mut().mk_app(pred, va);
        let a_pa = tp.assume(pa_app);
        let bva = tp.beta(pred, va);
        let ih = tp.eq_mp(bva, a_pa);
        let sa = mk_nat_suc(tp.arena_mut(), va);
        let h = mk_nat_le(tp.arena_mut(), sa, vb);
        let b_sa = mk_nat_sub(tp.arena_mut(), vb, sa);
        let sa_bsa = mk_nat_add(tp.arena_mut(), sa, b_sa);
        let goal = tp.arena_mut().mk_eq_typed(nat, sa_bsa, vb);
        let a_h = tp.assume(h);
        let b_eq0 = tp.arena_mut().mk_eq_typed(nat, vb, nz);
        let br0 = {
            let a0 = tp.assume(b_eq0);
            let rsa = tp.refl(sa);
            let rw = tp.app2_eq(le_c, rsa, a0);
            let sa_le_0 = tp.eq_mp(rw, a_h);
            let ltu_i = tp.inst_term(ltu, vec![(0, nat, va), (1, nat, nz)]);
            let a_lt_0 = tp.eq_mp_rev(ltu_i, sa_le_0);
            let nlt_i = tp.inst_term(nlt0, vec![(0, nat, va)]);
            let fls = tp.not_elim(l, nlt_i, a_lt_0);
            let g = tp.false_elim(l, fls, goal);
            tp.disch(l, b_eq0, g)
        };
        let sm = mk_nat_suc(tp.arena_mut(), vm);
        let b_eq_sm = tp.arena_mut().mk_eq_typed(nat, vb, sm);
        let brs = {
            let asm = tp.assume(b_eq_sm);
            let rsa = tp.refl(sa);
            let rw = tp.app2_eq(le_c, rsa, asm);
            let sa_le_sm = tp.eq_mp(rw, a_h);
            let ltu_i = tp.inst_term(ltu, vec![(0, nat, va), (1, nat, sm)]);
            let a_lt_sm = tp.eq_mp_rev(ltu_i, sa_le_sm);
            let lsi_i = tp.inst_term(lsi, vec![(0, nat, va), (1, nat, vm)]);
            let a_le_m = tp.eq_mp(lsi_i, a_lt_sm);
            let ih_f = tp.forall_elim(l, ih, vm);
            let ih_m = tp.mp(l, ih_f, a_le_m);
            let ma = mk_nat_sub(tp.arena_mut(), vm, va);
            let ih_s = tp.sym(ih_m);
            let s_ih = tp.app_eq(suc_c, ih_s);
            let as_i = tp.inst_term(as_r, vec![(0, nat, va), (1, nat, ma)]);
            let as_s = tp.sym(as_i);
            let sm_eq = tp.trans(s_ih, as_s);
            let b_eq_sum = tp.trans(asm, sm_eq);
            let d1 = tp.app2_eq(sub_c, b_eq_sum, rsa);
            let sac_i = tp.inst_term(sac, vec![(0, nat, sa), (1, nat, ma)]);
            let sub_eq = tp.trans(d1, sac_i);
            let r1 = tp.app2_eq(add_c, rsa, sub_eq);
            let r3 = tp.app_eq(suc_c, ih_m);
            let asm_s = tp.sym(asm);
            let res = tp.trans_chain(&[r1, as_i, r3, asm_s]);
            let d = tp.disch(l, b_eq_sm, res);
            tp.forall_intro(l, 2, nat, d)
        };
        let nc_i = tp.inst_term(nc, vec![(0, nat, vb), (1, b_ty, goal)]);
        let done = tp.mp_many(l, nc_i, &[br0, brs]);
        let dh = tp.disch(l, h, done);
        let all_b = tp.forall_intro(l, 1, nat, dh);
        let bsa = tp.beta(pred, sa);
        let psa = tp.eq_mp_rev(bsa, all_b);
        let dp = tp.disch(l, pa_app, psa);
        tp.forall_intro(l, 0, nat, dp)
    };
    let all_a = nat_induction_step(&mut tp, nl, pred, p_zero, p_step);
    let pa = tp.forall_elim(l, all_a, va);
    let _ = tp.forall_elim(l, pa, vb);
    admit_tp(core, &tp, "p34_nat_add_sub_of_le")
}

/// Complete `Z / 2^32 Z` ring laws for `C_P34_ADD32`, `C_P34_NEG32`, `C_P34_SUB32`, `C_P34_MUL32`.
#[derive(Debug, Clone)]
pub struct Poly34RingLemmas {
    pub nat_lt_unf: Hash,
    pub nat_add_sub_of_le: Hash,
    pub nat_mul_assoc: Hash,
    pub mod32_zero: Hash,
    pub mod32_p32: Hash,
    pub add32_comm: Hash,
    pub add32_assoc: Hash,
    pub add32_zero_r: Hash,
    pub add32_zero_l: Hash,
    pub add32_mod_l: Hash,
    pub add32_mod_r: Hash,
    pub add32_neg32_cancel: Hash,
    pub sub32_self: Hash,
    pub sub32_add32_cancel: Hash,
    pub sub32_eq_zero_imp: Hash,
    pub sub32_eq_zero_of_eq: Hash,
    pub sub32_mod_l: Hash,
    pub sub32_mod_r: Hash,
    pub sub32_add32: Hash,
    pub sub32_sub32: Hash,
    pub mul32_comm: Hash,
    pub mul32_assoc: Hash,
    pub mul32_zero_l: Hash,
    pub mul32_zero_r: Hash,
    pub mul32_one_l: Hash,
    pub mul32_mod_l: Hash,
    pub mul32_mod_r: Hash,
    pub mul32_distrib_r: Hash,
    pub mul32_distrib_l: Hash,
    pub mul32_neg32_r: Hash,
    pub mul32_sub32_r: Hash,
    pub mul32_sub32_l: Hash,
    pub sub32_mul_leibniz: Hash,
}

pub fn admit_p34_ring_lemmas(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    defs: &Poly34Defs,
    m: &Poly34Mod32Lemmas,
) -> Result<Poly34RingLemmas, String> {
    let prov = &bundle.chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let num = &bundle.num;

    let nat_lt_unf = admit_unfold_kernel_const(
        core,
        C_NAT_LT,
        |a| vec![ty_nat(a), ty_nat(a)],
        register_p34_sigs,
        "p34_nat_lt_unf",
    )?;
    let nat_add_sub_of_le = admit_p34_nat_add_sub_of_le(core, bundle)?;
    let nat_mul_assoc = admit_nat_mul_assoc(core, bundle)?;

    // mod32_zero: `⊢ C_P34_MOD32 0 = 0`
    let mod32_zero = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let nz = mk_nat_zero(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let u = ref_core(core, &mut tp, defs.mod32_unf)?;
        let p32_eq = ref_core(core, &mut tp, num.pow2_32_eq_num)?;
        let mod_c = tp.arena_mut().mk_const0(C_NAT_MOD);
        let u0 = tp.inst_term(u, vec![(0, nat, nz)]);
        let r_nz = tp.refl(nz);
        let rw = tp.app2_eq(mod_c, r_nz, p32_eq);
        let (_, r0) = prove_cf_div_mod(&mut tp, prov, num, 0, 1u64 << 32)?;
        let _ = tp.trans_chain(&[u0, rw, r0]);
        admit_tp(core, &tp, "p34_mod32_zero")?
    };

    // mod32_p32: `⊢ C_P34_MOD32 C_POW2_32 = 0`
    let mod32_p32 = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let p32 = a.mk_const0(C_POW2_32);
        let mut tp = TheoryProof::new(&mut a);
        let u = ref_core(core, &mut tp, defs.mod32_unf)?;
        let p32_eq = ref_core(core, &mut tp, num.pow2_32_eq_num)?;
        let mod_c = tp.arena_mut().mk_const0(C_NAT_MOD);
        let up = tp.inst_term(u, vec![(0, nat, p32)]);
        let rw = tp.app2_eq(mod_c, p32_eq, p32_eq);
        let (_, r0) = prove_cf_div_mod(&mut tp, prov, num, 1u64 << 32, 1u64 << 32)?;
        let _ = tp.trans_chain(&[up, rw, r0]);
        admit_tp(core, &tp, "p34_mod32_p32")?
    };

    // add32_comm: `⊢ C_P34_ADD32 a b = C_P34_ADD32 b a`
    let add32_comm = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let va = a.mk_fvar(0, nat);
        let vb = a.mk_fvar(1, nat);
        let mut tp = TheoryProof::new(&mut a);
        let u = ref_core(core, &mut tp, defs.add32_unf)?;
        let ac = ref_core(core, &mut tp, prov.nat_add_comm)?;
        let mod32_c = tp.arena_mut().mk_const0(C_P34_MOD32);
        let u1 = tp.inst_term(u, vec![(0, nat, va), (1, nat, vb)]);
        let ac_i = tp.inst_term(ac, vec![(0, nat, va), (1, nat, vb)]);
        let s2 = tp.app_eq(mod32_c, ac_i);
        let u2_raw = tp.inst_term(u, vec![(0, nat, vb), (1, nat, va)]);
        let u2 = tp.sym(u2_raw);
        let _ = tp.trans_chain(&[u1, s2, u2]);
        admit_tp(core, &tp, "p34_add32_comm")?
    };

    // add32_mod_l: `⊢ C_P34_ADD32 (C_P34_MOD32 a) b = C_P34_ADD32 a b`
    let add32_mod_l = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let va = a.mk_fvar(0, nat);
        let vb = a.mk_fvar(1, nat);
        let ma = mk_p34_mod32(&mut a, va);
        let mut tp = TheoryProof::new(&mut a);
        let u = ref_core(core, &mut tp, defs.add32_unf)?;
        let al = ref_core(core, &mut tp, m.mod32_add_l)?;
        let u1 = tp.inst_term(u, vec![(0, nat, ma), (1, nat, vb)]);
        let al_i = tp.inst_term(al, vec![(0, nat, va), (1, nat, vb)]);
        let u2_raw = tp.inst_term(u, vec![(0, nat, va), (1, nat, vb)]);
        let u2 = tp.sym(u2_raw);
        let _ = tp.trans_chain(&[u1, al_i, u2]);
        admit_tp(core, &tp, "p34_add32_mod_l")?
    };

    // add32_mod_r: `⊢ C_P34_ADD32 a (C_P34_MOD32 b) = C_P34_ADD32 a b`
    let add32_mod_r = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let va = a.mk_fvar(0, nat);
        let vb = a.mk_fvar(1, nat);
        let mb = mk_p34_mod32(&mut a, vb);
        let mut tp = TheoryProof::new(&mut a);
        let u = ref_core(core, &mut tp, defs.add32_unf)?;
        let ar = ref_core(core, &mut tp, m.mod32_add_r)?;
        let u1 = tp.inst_term(u, vec![(0, nat, va), (1, nat, mb)]);
        let ar_i = tp.inst_term(ar, vec![(0, nat, va), (1, nat, vb)]);
        let u2_raw = tp.inst_term(u, vec![(0, nat, va), (1, nat, vb)]);
        let u2 = tp.sym(u2_raw);
        let _ = tp.trans_chain(&[u1, ar_i, u2]);
        admit_tp(core, &tp, "p34_add32_mod_r")?
    };

    // add32_assoc: `⊢ C_P34_ADD32 (C_P34_ADD32 a b) c = C_P34_ADD32 a (C_P34_ADD32 b c)`
    let add32_assoc = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let va = a.mk_fvar(0, nat);
        let vb = a.mk_fvar(1, nat);
        let vc = a.mk_fvar(2, nat);
        let ab = mk_nat_add(&mut a, va, vb);
        let bc = mk_nat_add(&mut a, vb, vc);
        let a32_ab = mk_p34_add32(&mut a, va, vb);
        let a32_bc = mk_p34_add32(&mut a, vb, vc);
        let mut tp = TheoryProof::new(&mut a);
        let u = ref_core(core, &mut tp, defs.add32_unf)?;
        let al = ref_core(core, &mut tp, m.mod32_add_l)?;
        let ar = ref_core(core, &mut tp, m.mod32_add_r)?;
        let aa = ref_core(core, &mut tp, prov.nat_add_assoc)?;
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let mod32_c = tp.arena_mut().mk_const0(C_P34_MOD32);
        let u_lhs = tp.inst_term(u, vec![(0, nat, a32_ab), (1, nat, vc)]);
        let u_ab = tp.inst_term(u, vec![(0, nat, va), (1, nat, vb)]);
        let r_vc = tp.refl(vc);
        let a1 = tp.app2_eq(add_c, u_ab, r_vc);
        let rw1 = tp.app_eq(mod32_c, a1);
        let al_i = tp.inst_term(al, vec![(0, nat, ab), (1, nat, vc)]);
        let aa_i = tp.inst_term(aa, vec![(0, nat, va), (1, nat, vb), (2, nat, vc)]);
        let s_aa = tp.app_eq(mod32_c, aa_i);
        let ar_i = tp.inst_term(ar, vec![(0, nat, va), (1, nat, bc)]);
        let ar_s = tp.sym(ar_i);
        let u_bc_raw = tp.inst_term(u, vec![(0, nat, vb), (1, nat, vc)]);
        let u_bc_s = tp.sym(u_bc_raw);
        let r_va = tp.refl(va);
        let a2 = tp.app2_eq(add_c, r_va, u_bc_s);
        let rw2 = tp.app_eq(mod32_c, a2);
        let u_rhs_raw = tp.inst_term(u, vec![(0, nat, va), (1, nat, a32_bc)]);
        let u_rhs_s = tp.sym(u_rhs_raw);
        let _ = tp.trans_chain(&[u_lhs, rw1, al_i, s_aa, ar_s, rw2, u_rhs_s]);
        admit_tp(core, &tp, "p34_add32_assoc")?
    };

    // add32_zero_r: `⊢ C_P34_ADD32 a 0 = C_P34_MOD32 a`
    let add32_zero_r = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let va = a.mk_fvar(0, nat);
        let nz = mk_nat_zero(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let u = ref_core(core, &mut tp, defs.add32_unf)?;
        let azr = ref_core(core, &mut tp, prov.nat_add_zero_r)?;
        let mod32_c = tp.arena_mut().mk_const0(C_P34_MOD32);
        let u1 = tp.inst_term(u, vec![(0, nat, va), (1, nat, nz)]);
        let azr_i = tp.inst_term(azr, vec![(0, nat, va)]);
        let s2 = tp.app_eq(mod32_c, azr_i);
        let _ = tp.trans(u1, s2);
        admit_tp(core, &tp, "p34_add32_zero_r")?
    };

    // add32_zero_l: `⊢ C_P34_ADD32 0 a = C_P34_MOD32 a`
    let add32_zero_l = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let va = a.mk_fvar(0, nat);
        let nz = mk_nat_zero(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let ac = ref_core(core, &mut tp, add32_comm)?;
        let azr = ref_core(core, &mut tp, add32_zero_r)?;
        let c1 = tp.inst_term(ac, vec![(0, nat, nz), (1, nat, va)]);
        let s2 = tp.inst_term(azr, vec![(0, nat, va)]);
        let _ = tp.trans(c1, s2);
        admit_tp(core, &tp, "p34_add32_zero_l")?
    };

    // add32_neg32_cancel: `⊢ C_P34_ADD32 a (C_P34_NEG32 a) = 0`
    let add32_neg32_cancel = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let va = a.mk_fvar(0, nat);
        let p32 = a.mk_const0(C_POW2_32);
        let ma = mk_p34_mod32(&mut a, va);
        let na = mk_p34_neg32(&mut a, va);
        let diff = mk_nat_sub(&mut a, p32, ma);
        let mut tp = TheoryProof::new(&mut a);
        let u_add = ref_core(core, &mut tp, defs.add32_unf)?;
        let u_neg = ref_core(core, &mut tp, defs.neg32_unf)?;
        let mlt = ref_core(core, &mut tp, m.mod32_lt)?;
        let al = ref_core(core, &mut tp, m.mod32_add_l)?;
        let ar = ref_core(core, &mut tp, m.mod32_add_r)?;
        let mp32 = ref_core(core, &mut tp, mod32_p32)?;
        let ltu = ref_core(core, &mut tp, nat_lt_unf)?;
        let as_le = ref_core(core, &mut tp, nat_add_sub_of_le)?;
        let lsr = ref_core(core, &mut tp, prov.nat_le_suc_r)?;
        let le_tr = ref_core(core, &mut tp, prov.nat_le_trans)?;
        let le_refl = ref_core(core, &mut tp, prov.nat_le_refl)?;
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let mod32_c = tp.arena_mut().mk_const0(C_P34_MOD32);

        // mod32 a <= p32
        let mlt_a = tp.inst_term(mlt, vec![(0, nat, va)]);
        let ltu_i = tp.inst_term(ltu, vec![(0, nat, ma), (1, nat, p32)]);
        let sma_le_p32 = tp.eq_mp(ltu_i, mlt_a);
        let ma_le_ma = tp.inst_term(le_refl, vec![(0, nat, ma)]);
        let lsr_i = tp.inst_term(lsr, vec![(0, nat, ma), (1, nat, ma)]);
        let ma_le_sma = tp.mp(l, lsr_i, ma_le_ma);
        let sma = mk_nat_suc(tp.arena_mut(), ma);
        let tr_i = tp.inst_term(le_tr, vec![(0, nat, ma), (1, nat, sma), (2, nat, p32)]);
        let ma_le_p32 = tp.mp_many(l, tr_i, &[ma_le_sma, sma_le_p32]);
        let as_i = tp.inst_term(as_le, vec![(0, nat, ma), (1, nat, p32)]);
        let sum_eq_p32 = tp.mp(l, as_i, ma_le_p32);

        let u1 = tp.inst_term(u_add, vec![(0, nat, va), (1, nat, na)]);
        let un = tp.inst_term(u_neg, vec![(0, nat, va)]);
        let r_va = tp.refl(va);
        let a1 = tp.app2_eq(add_c, r_va, un);
        let rw1 = tp.app_eq(mod32_c, a1);
        let ar_i = tp.inst_term(ar, vec![(0, nat, va), (1, nat, diff)]);
        let al_i = tp.inst_term(al, vec![(0, nat, va), (1, nat, diff)]);
        let al_s = tp.sym(al_i);
        let rw2 = tp.app_eq(mod32_c, sum_eq_p32);
        let _ = tp.trans_chain(&[u1, rw1, ar_i, al_s, rw2, mp32]);
        admit_tp(core, &tp, "p34_add32_neg32_cancel")?
    };

    // sub32_self: `⊢ C_P34_SUB32 a a = 0`
    let sub32_self = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let va = a.mk_fvar(0, nat);
        let mut tp = TheoryProof::new(&mut a);
        let u = ref_core(core, &mut tp, defs.sub32_unf)?;
        let canc = ref_core(core, &mut tp, add32_neg32_cancel)?;
        let u1 = tp.inst_term(u, vec![(0, nat, va), (1, nat, va)]);
        let c1 = tp.inst_term(canc, vec![(0, nat, va)]);
        let _ = tp.trans(u1, c1);
        admit_tp(core, &tp, "p34_sub32_self")?
    };

    // sub32_add32_cancel: `⊢ C_P34_ADD32 (C_P34_SUB32 a b) b = C_P34_MOD32 a`
    let sub32_add32_cancel = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let va = a.mk_fvar(0, nat);
        let vb = a.mk_fvar(1, nat);
        let nb = mk_p34_neg32(&mut a, vb);
        let mut tp = TheoryProof::new(&mut a);
        let u_sub = ref_core(core, &mut tp, defs.sub32_unf)?;
        let aa = ref_core(core, &mut tp, add32_assoc)?;
        let ac = ref_core(core, &mut tp, add32_comm)?;
        let canc = ref_core(core, &mut tp, add32_neg32_cancel)?;
        let azr = ref_core(core, &mut tp, add32_zero_r)?;
        let add32_c = tp.arena_mut().mk_const0(C_P34_ADD32);
        let u1 = tp.inst_term(u_sub, vec![(0, nat, va), (1, nat, vb)]);
        let r_vb = tp.refl(vb);
        let s1 = tp.app2_eq(add32_c, u1, r_vb);
        let aa_i = tp.inst_term(aa, vec![(0, nat, va), (1, nat, nb), (2, nat, vb)]);
        let ac_i = tp.inst_term(ac, vec![(0, nat, nb), (1, nat, vb)]);
        let canc_b = tp.inst_term(canc, vec![(0, nat, vb)]);
        let nb_b = tp.trans(ac_i, canc_b);
        let r_va = tp.refl(va);
        let s2 = tp.app2_eq(add32_c, r_va, nb_b);
        let azr_a = tp.inst_term(azr, vec![(0, nat, va)]);
        let _ = tp.trans_chain(&[s1, aa_i, s2, azr_a]);
        admit_tp(core, &tp, "p34_sub32_add32_cancel")?
    };

    // sub32_eq_zero_imp: `⊢ C_P34_SUB32 a b = 0 ==> C_P34_MOD32 a = C_P34_MOD32 b`
    let sub32_eq_zero_imp = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let va = a.mk_fvar(0, nat);
        let vb = a.mk_fvar(1, nat);
        let nz = mk_nat_zero(&mut a);
        let sab = mk_p34_sub32(&mut a, va, vb);
        let h = a.mk_eq_typed(nat, sab, nz);
        let mut tp = TheoryProof::new(&mut a);
        let sac = ref_core(core, &mut tp, sub32_add32_cancel)?;
        let azl = ref_core(core, &mut tp, add32_zero_l)?;
        let add32_c = tp.arena_mut().mk_const0(C_P34_ADD32);
        let ah = tp.assume(h);
        let sac_i = tp.inst_term(sac, vec![(0, nat, va), (1, nat, vb)]);
        let sac_s = tp.sym(sac_i);
        let r_vb = tp.refl(vb);
        let s1 = tp.app2_eq(add32_c, ah, r_vb);
        let azl_b = tp.inst_term(azl, vec![(0, nat, vb)]);
        let eq = tp.trans_chain(&[sac_s, s1, azl_b]);
        let _ = tp.disch(l, h, eq);
        admit_tp(core, &tp, "p34_sub32_eq_zero_imp")?
    };

    // sub32_mod_l & sub32_mod_r
    let sub32_mod_l = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let va = a.mk_fvar(0, nat);
        let vb = a.mk_fvar(1, nat);
        let ma = mk_p34_mod32(&mut a, va);
        let nb = mk_p34_neg32(&mut a, vb);
        let mut tp = TheoryProof::new(&mut a);
        let u = ref_core(core, &mut tp, defs.sub32_unf)?;
        let aml = ref_core(core, &mut tp, add32_mod_l)?;
        let u1 = tp.inst_term(u, vec![(0, nat, ma), (1, nat, vb)]);
        let aml_i = tp.inst_term(aml, vec![(0, nat, va), (1, nat, nb)]);
        let u2_raw = tp.inst_term(u, vec![(0, nat, va), (1, nat, vb)]);
        let u2 = tp.sym(u2_raw);
        let _ = tp.trans_chain(&[u1, aml_i, u2]);
        admit_tp(core, &tp, "p34_sub32_mod_l")?
    };

    let sub32_mod_r = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let va = a.mk_fvar(0, nat);
        let vb = a.mk_fvar(1, nat);
        let mb = mk_p34_mod32(&mut a, vb);
        let p32 = a.mk_const0(C_POW2_32);
        let mut tp = TheoryProof::new(&mut a);
        let u_sub = ref_core(core, &mut tp, defs.sub32_unf)?;
        let u_neg = ref_core(core, &mut tp, defs.neg32_unf)?;
        let mm = ref_core(core, &mut tp, m.mod32_mod32)?;
        let add32_c = tp.arena_mut().mk_const0(C_P34_ADD32);
        let mod32_c = tp.arena_mut().mk_const0(C_P34_MOD32);
        let sub_c = tp.arena_mut().mk_const0(C_NAT_SUB);
        let u1 = tp.inst_term(u_sub, vec![(0, nat, va), (1, nat, mb)]);
        let un1 = tp.inst_term(u_neg, vec![(0, nat, mb)]);
        let mm_b = tp.inst_term(mm, vec![(0, nat, vb)]);
        let r_p32 = tp.refl(p32);
        let diff_rw = tp.app2_eq(sub_c, r_p32, mm_b);
        let m_diff = tp.app_eq(mod32_c, diff_rw);
        let neg_eq1 = tp.trans(un1, m_diff);
        let un2_raw = tp.inst_term(u_neg, vec![(0, nat, vb)]);
        let un2 = tp.sym(un2_raw);
        let neg_eq = tp.trans(neg_eq1, un2);
        let r_va = tp.refl(va);
        let s2 = tp.app2_eq(add32_c, r_va, neg_eq);
        let u2_raw = tp.inst_term(u_sub, vec![(0, nat, va), (1, nat, vb)]);
        let u2 = tp.sym(u2_raw);
        let _ = tp.trans_chain(&[u1, s2, u2]);
        admit_tp(core, &tp, "p34_sub32_mod_r")?
    };

    // sub32_eq_zero_of_eq: `⊢ C_P34_MOD32 a = C_P34_MOD32 b ==> C_P34_SUB32 a b = 0`
    let sub32_eq_zero_of_eq = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let va = a.mk_fvar(0, nat);
        let vb = a.mk_fvar(1, nat);
        let ma = mk_p34_mod32(&mut a, va);
        let mb = mk_p34_mod32(&mut a, vb);
        let h = a.mk_eq_typed(nat, ma, mb);
        let mut tp = TheoryProof::new(&mut a);
        let sml = ref_core(core, &mut tp, sub32_mod_l)?;
        let smr = ref_core(core, &mut tp, sub32_mod_r)?;
        let ss = ref_core(core, &mut tp, sub32_self)?;
        let sub32_c = tp.arena_mut().mk_const0(C_P34_SUB32);
        let ah = tp.assume(h);
        let sml_i = tp.inst_term(sml, vec![(0, nat, va), (1, nat, vb)]);
        let sml_s = tp.sym(sml_i);
        let r_vb = tp.refl(vb);
        let s1 = tp.app2_eq(sub32_c, ah, r_vb);
        let sml_b = tp.inst_term(sml, vec![(0, nat, vb), (1, nat, vb)]);
        let ss_b = tp.inst_term(ss, vec![(0, nat, vb)]);
        let eq = tp.trans_chain(&[sml_s, s1, sml_b, ss_b]);
        let _ = smr;
        let _ = tp.disch(l, h, eq);
        admit_tp(core, &tp, "p34_sub32_eq_zero_of_eq")?
    };

    // Helper: add32_cancel_r: `add32 x b = add32 y b ==> mod32 x = mod32 y`
    let add32_cancel_r = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let vx = a.mk_fvar(0, nat);
        let vy = a.mk_fvar(1, nat);
        let vb = a.mk_fvar(2, nat);
        let xb = mk_p34_add32(&mut a, vx, vb);
        let yb = mk_p34_add32(&mut a, vy, vb);
        let h = a.mk_eq_typed(nat, xb, yb);
        let nb = mk_p34_neg32(&mut a, vb);
        let mut tp = TheoryProof::new(&mut a);
        let aa = ref_core(core, &mut tp, add32_assoc)?;
        let canc = ref_core(core, &mut tp, add32_neg32_cancel)?;
        let azr = ref_core(core, &mut tp, add32_zero_r)?;
        let add32_c = tp.arena_mut().mk_const0(C_P34_ADD32);
        let ah = tp.assume(h);
        let r_nb = tp.refl(nb);
        let s_eq = tp.app2_eq(add32_c, ah, r_nb);
        let simplify = |tp: &mut TheoryProof<'_>, v: TermId| {
            let aa_i = tp.inst_term(aa, vec![(0, nat, v), (1, nat, vb), (2, nat, nb)]);
            let cb = tp.inst_term(canc, vec![(0, nat, vb)]);
            let rv = tp.refl(v);
            let s1 = tp.app2_eq(add32_c, rv, cb);
            let z = tp.inst_term(azr, vec![(0, nat, v)]);
            tp.trans_chain(&[aa_i, s1, z])
        };
        let sx = simplify(&mut tp, vx);
        let sx_s = tp.sym(sx);
        let sy = simplify(&mut tp, vy);
        let eq = tp.trans_chain(&[sx_s, s_eq, sy]);
        let _ = tp.disch(l, h, eq);
        admit_tp(core, &tp, "p34_add32_cancel_r")?
    };

    // sub32_add32: `⊢ C_P34_SUB32 (C_P34_ADD32 a b) (C_P34_ADD32 c d) = C_P34_ADD32 (C_P34_SUB32 a c) (C_P34_SUB32 b d)`
    let sub32_add32 = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let va = a.mk_fvar(0, nat);
        let vb = a.mk_fvar(1, nat);
        let vc = a.mk_fvar(2, nat);
        let vd = a.mk_fvar(3, nat);
        let ab = mk_p34_add32(&mut a, va, vb);
        let cd = mk_p34_add32(&mut a, vc, vd);
        let sac = mk_p34_sub32(&mut a, va, vc);
        let sbd = mk_p34_sub32(&mut a, vb, vd);
        let lhs = mk_p34_sub32(&mut a, ab, cd);
        let rhs = mk_p34_add32(&mut a, sac, sbd);
        let mut tp = TheoryProof::new(&mut a);
        let aa = ref_core(core, &mut tp, add32_assoc)?;
        let ac = ref_core(core, &mut tp, add32_comm)?;
        let canc = ref_core(core, &mut tp, sub32_add32_cancel)?;
        let cr = ref_core(core, &mut tp, add32_cancel_r)?;
        let aml = ref_core(core, &mut tp, add32_mod_l)?;
        let amr = ref_core(core, &mut tp, add32_mod_r)?;
        let u_add = ref_core(core, &mut tp, defs.add32_unf)?;
        let u_sub = ref_core(core, &mut tp, defs.sub32_unf)?;
        let mm = ref_core(core, &mut tp, m.mod32_mod32)?;
        let add32_c = tp.arena_mut().mk_const0(C_P34_ADD32);
        let mod32_c = tp.arena_mut().mk_const0(C_P34_MOD32);

        // Show add32 lhs cd = add32 rhs cd:
        // LHS + cd = mod32 ab
        let l1 = tp.inst_term(canc, vec![(0, nat, ab), (1, nat, cd)]);
        let u_ab = tp.inst_term(u_add, vec![(0, nat, va), (1, nat, vb)]);
        let l2 = tp.app_eq(mod32_c, u_ab);
        let ab_sum = mk_nat_add(tp.arena_mut(), va, vb);
        let mm_ab = tp.inst_term(mm, vec![(0, nat, ab_sum)]);
        let u_ab_s = tp.sym(u_ab);
        let lhs_eq_ab = tp.trans_chain(&[l1, l2, mm_ab, u_ab_s]);

        // RHS + cd = ((sac + sbd) + (c + d)) = (sac + c) + (sbd + d) = mod32 a + mod32 b = ab
        let sbd_c = mk_p34_add32(tp.arena_mut(), sbd, vc);
        let c_sbd = mk_p34_add32(tp.arena_mut(), vc, sbd);
        let sac_c = mk_p34_add32(tp.arena_mut(), sac, vc);
        let sbd_d = mk_p34_add32(tp.arena_mut(), sbd, vd);
        let r1_raw = tp.inst_term(aa, vec![(0, nat, rhs), (1, nat, vc), (2, nat, vd)]);
        let r1 = tp.sym(r1_raw);
        let r2_in = tp.inst_term(aa, vec![(0, nat, sac), (1, nat, sbd), (2, nat, vc)]);
        let r_sac = tp.refl(sac);
        let ac_sbd = tp.inst_term(ac, vec![(0, nat, sbd), (1, nat, vc)]);
        let r3_in = tp.app2_eq(add32_c, r_sac, ac_sbd);
        let r4_raw = tp.inst_term(aa, vec![(0, nat, sac), (1, nat, vc), (2, nat, sbd)]);
        let r4_in = tp.sym(r4_raw);
        let _ = (sbd_c, c_sbd);
        let r_mid = tp.trans_chain(&[r2_in, r3_in, r4_in]);
        let r_vd = tp.refl(vd);
        let r2 = tp.app2_eq(add32_c, r_mid, r_vd);
        let r3 = tp.inst_term(aa, vec![(0, nat, sac_c), (1, nat, sbd), (2, nat, vd)]);
        let c_ac = tp.inst_term(canc, vec![(0, nat, va), (1, nat, vc)]);
        let c_bd = tp.inst_term(canc, vec![(0, nat, vb), (1, nat, vd)]);
        let r4 = tp.app2_eq(add32_c, c_ac, c_bd);
        let ma = mk_p34_mod32(tp.arena_mut(), va);
        let mb = mk_p34_mod32(tp.arena_mut(), vb);
        let r5 = tp.inst_term(aml, vec![(0, nat, va), (1, nat, mb)]);
        let r6 = tp.inst_term(amr, vec![(0, nat, va), (1, nat, vb)]);
        let _ = (ma, sbd_d);
        let rhs_eq_ab = tp.trans_chain(&[r1, r2, r3, r4, r5, r6]);
        let rhs_eq_s = tp.sym(rhs_eq_ab);
        let both = tp.trans(lhs_eq_ab, rhs_eq_s);

        let cr_i = tp.inst_term(cr, vec![(0, nat, lhs), (1, nat, rhs), (2, nat, cd)]);
        let mod_eq = tp.mp(l, cr_i, both);
        // Since lhs and rhs are already mod32, strip outer mod32!
        let strip_add32 = |tp: &mut TheoryProof<'_>, x: TermId, y: TermId| {
            let ux = tp.inst_term(u_add, vec![(0, nat, x), (1, nat, y)]);
            let s1 = tp.app_eq(mod32_c, ux);
            let xy = mk_nat_add(tp.arena_mut(), x, y);
            let mm_xy = tp.inst_term(mm, vec![(0, nat, xy)]);
            let ux_s = tp.sym(ux);
            tp.trans_chain(&[s1, mm_xy, ux_s])
        };
        let u_lhs = tp.inst_term(u_sub, vec![(0, nat, ab), (1, nat, cd)]);
        let n_cd = mk_p34_neg32(tp.arena_mut(), cd);
        let ml_u = tp.app_eq(mod32_c, u_lhs);
        let ml_s = strip_add32(&mut tp, ab, n_cd);
        let ul_s = tp.sym(u_lhs);
        let sl = tp.trans_chain(&[ml_u, ml_s, ul_s]);
        let sr = strip_add32(&mut tp, sac, sbd);
        let sl_s = tp.sym(sl);
        let _ = tp.trans_chain(&[sl_s, mod_eq, sr]);
        admit_tp(core, &tp, "p34_sub32_add32")?
    };

    // sub32_sub32: `⊢ C_P34_SUB32 (C_P34_SUB32 a b) (C_P34_SUB32 c d) = C_P34_SUB32 (C_P34_SUB32 a c) (C_P34_SUB32 b d)`
    let sub32_sub32 = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let va = a.mk_fvar(0, nat);
        let vb = a.mk_fvar(1, nat);
        let vc = a.mk_fvar(2, nat);
        let vd = a.mk_fvar(3, nat);
        let sab = mk_p34_sub32(&mut a, va, vb);
        let scd = mk_p34_sub32(&mut a, vc, vd);
        let sac = mk_p34_sub32(&mut a, va, vc);
        let sbd = mk_p34_sub32(&mut a, vb, vd);
        let lhs = mk_p34_sub32(&mut a, sab, scd);
        let rhs = mk_p34_sub32(&mut a, sac, sbd);
        let mut tp = TheoryProof::new(&mut a);
        let aa = ref_core(core, &mut tp, add32_assoc)?;
        let ac = ref_core(core, &mut tp, add32_comm)?;
        let canc = ref_core(core, &mut tp, sub32_add32_cancel)?;
        let cr = ref_core(core, &mut tp, add32_cancel_r)?;
        let aml = ref_core(core, &mut tp, add32_mod_l)?;
        let amr = ref_core(core, &mut tp, add32_mod_r)?;
        let u_add = ref_core(core, &mut tp, defs.add32_unf)?;
        let u_sub = ref_core(core, &mut tp, defs.sub32_unf)?;
        let mm = ref_core(core, &mut tp, m.mod32_mod32)?;
        let add32_c = tp.arena_mut().mk_const0(C_P34_ADD32);
        let mod32_c = tp.arena_mut().mk_const0(C_P34_MOD32);

        let strip_sub32 = |tp: &mut TheoryProof<'_>, x: TermId, y: TermId| {
            let us = tp.inst_term(u_sub, vec![(0, nat, x), (1, nat, y)]);
            let ny = mk_p34_neg32(tp.arena_mut(), y);
            let ua = tp.inst_term(u_add, vec![(0, nat, x), (1, nat, ny)]);
            let xny = mk_nat_add(tp.arena_mut(), x, ny);
            let mm_x = tp.inst_term(mm, vec![(0, nat, xny)]);
            let s1 = tp.app_eq(mod32_c, us);
            let s2 = tp.app_eq(mod32_c, ua);
            let ua_s = tp.sym(ua);
            let us_s = tp.sym(us);
            tp.trans_chain(&[s1, s2, mm_x, ua_s, us_s])
        };

        // Add (b + c) to both sides! Wait: even simpler, add (scd + (b + d))?
        // Actually add (scd + d + b) -> no, add (b + scd + d) = (b + c):
        // (lhs + scd) + b = sab + b = mod32 a!
        // Wait: ((rhs + sbd) + c) = sac + c = mod32 a!
        // And scd + b = (c - d) + b, while sbd + c = (b - d) + c!
        // First show (scd + b) + d = (sbd + c) + d = mod32 (b + c):
        let scd_b = mk_p34_add32(tp.arena_mut(), scd, vb);
        let sbd_c = mk_p34_add32(tp.arena_mut(), sbd, vc);
        let bc_eq = {
            // (scd + b) + d = (scd + d) + b = mod32 c + b = mod32 (b + c)
            let p1 = tp.inst_term(aa, vec![(0, nat, scd), (1, nat, vb), (2, nat, vd)]);
            let c_bd = tp.inst_term(ac, vec![(0, nat, vb), (1, nat, vd)]);
            let r_scd = tp.refl(scd);
            let p2 = tp.app2_eq(add32_c, r_scd, c_bd);
            let p3_raw = tp.inst_term(aa, vec![(0, nat, scd), (1, nat, vd), (2, nat, vb)]);
            let p3 = tp.sym(p3_raw);
            let c_cd = tp.inst_term(canc, vec![(0, nat, vc), (1, nat, vd)]);
            let r_vb = tp.refl(vb);
            let p4 = tp.app2_eq(add32_c, c_cd, r_vb);
            let p5 = tp.inst_term(aml, vec![(0, nat, vc), (1, nat, vb)]);
            let p6 = tp.inst_term(ac, vec![(0, nat, vc), (1, nat, vb)]);
            let l_bc = tp.trans_chain(&[p1, p2, p3, p4, p5, p6]);

            let q1 = tp.inst_term(aa, vec![(0, nat, sbd), (1, nat, vc), (2, nat, vd)]);
            let c_cd2 = tp.inst_term(ac, vec![(0, nat, vc), (1, nat, vd)]);
            let r_sbd = tp.refl(sbd);
            let q2 = tp.app2_eq(add32_c, r_sbd, c_cd2);
            let q3_raw = tp.inst_term(aa, vec![(0, nat, sbd), (1, nat, vd), (2, nat, vc)]);
            let q3 = tp.sym(q3_raw);
            let c_bd2 = tp.inst_term(canc, vec![(0, nat, vb), (1, nat, vd)]);
            let r_vc = tp.refl(vc);
            let q4 = tp.app2_eq(add32_c, c_bd2, r_vc);
            let q5 = tp.inst_term(aml, vec![(0, nat, vb), (1, nat, vc)]);
            let r_bc = tp.trans_chain(&[q1, q2, q3, q4, q5]);
            let r_bc_s = tp.sym(r_bc);
            let both_d = tp.trans(l_bc, r_bc_s);
            let cr_i = tp.inst_term(cr, vec![(0, nat, scd_b), (1, nat, sbd_c), (2, nat, vd)]);
            let meq = tp.mp(l, cr_i, both_d);
            let u1 = tp.inst_term(u_add, vec![(0, nat, scd), (1, nat, vb)]);
            let m_u1 = tp.app_eq(mod32_c, u1);
            let sum_1 = mk_nat_add(tp.arena_mut(), scd, vb);
            let mm_1 = tp.inst_term(mm, vec![(0, nat, sum_1)]);
            let u1_s = tp.sym(u1);
            let s1 = tp.trans_chain(&[m_u1, mm_1, u1_s]);
            let u2 = tp.inst_term(u_add, vec![(0, nat, sbd), (1, nat, vc)]);
            let m_u2 = tp.app_eq(mod32_c, u2);
            let sum_2 = mk_nat_add(tp.arena_mut(), sbd, vc);
            let mm_2 = tp.inst_term(mm, vec![(0, nat, sum_2)]);
            let u2_s = tp.sym(u2);
            let s2 = tp.trans_chain(&[m_u2, mm_2, u2_s]);
            let s1_s = tp.sym(s1);
            tp.trans_chain(&[s1_s, meq, s2])
        };

        let l1_raw = tp.inst_term(aa, vec![(0, nat, lhs), (1, nat, scd), (2, nat, vb)]);
        let l1 = tp.sym(l1_raw);
        let c_sab = tp.inst_term(canc, vec![(0, nat, sab), (1, nat, scd)]);
        let r_vb = tp.refl(vb);
        let l2 = tp.app2_eq(add32_c, c_sab, r_vb);
        let l3 = tp.inst_term(aml, vec![(0, nat, sab), (1, nat, vb)]);
        let l4 = tp.inst_term(canc, vec![(0, nat, va), (1, nat, vb)]);
        let lhs_a = tp.trans_chain(&[l1, l2, l3, l4]);

        let r_rhs = tp.refl(rhs);
        let r0 = tp.app2_eq(add32_c, r_rhs, bc_eq);
        let r1_raw = tp.inst_term(aa, vec![(0, nat, rhs), (1, nat, sbd), (2, nat, vc)]);
        let r1 = tp.sym(r1_raw);
        let c_sac = tp.inst_term(canc, vec![(0, nat, sac), (1, nat, sbd)]);
        let r_vc = tp.refl(vc);
        let r2 = tp.app2_eq(add32_c, c_sac, r_vc);
        let r3 = tp.inst_term(aml, vec![(0, nat, sac), (1, nat, vc)]);
        let r4 = tp.inst_term(canc, vec![(0, nat, va), (1, nat, vc)]);
        let rhs_a = tp.trans_chain(&[r0, r1, r2, r3, r4]);

        let rhs_a_s = tp.sym(rhs_a);
        let both = tp.trans(lhs_a, rhs_a_s);
        let cr_i = tp.inst_term(cr, vec![(0, nat, lhs), (1, nat, rhs), (2, nat, scd_b)]);
        let meq = tp.mp(l, cr_i, both);
        let sl = strip_sub32(&mut tp, sab, scd);
        let sr = strip_sub32(&mut tp, sac, sbd);
        let sl_s = tp.sym(sl);
        let _ = amr;
        let _ = tp.trans_chain(&[sl_s, meq, sr]);
        admit_tp(core, &tp, "p34_sub32_sub32")?
    };

    // mul32_comm, mul32_mod_l, mul32_mod_r, mul32_assoc, mul32_zero_l, mul32_zero_r, mul32_one_l
    let mul32_comm = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let va = a.mk_fvar(0, nat);
        let vb = a.mk_fvar(1, nat);
        let mut tp = TheoryProof::new(&mut a);
        let u = ref_core(core, &mut tp, defs.mul32_unf)?;
        let mc = ref_core(core, &mut tp, num.mul_comm)?;
        let mod32_c = tp.arena_mut().mk_const0(C_P34_MOD32);
        let u1 = tp.inst_term(u, vec![(0, nat, va), (1, nat, vb)]);
        let mc_i = tp.inst_term(mc, vec![(0, nat, va), (1, nat, vb)]);
        let s2 = tp.app_eq(mod32_c, mc_i);
        let u2_raw = tp.inst_term(u, vec![(0, nat, vb), (1, nat, va)]);
        let u2 = tp.sym(u2_raw);
        let _ = tp.trans_chain(&[u1, s2, u2]);
        admit_tp(core, &tp, "p34_mul32_comm")?
    };

    let mul32_mod_l = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let va = a.mk_fvar(0, nat);
        let vb = a.mk_fvar(1, nat);
        let ma = mk_p34_mod32(&mut a, va);
        let mut tp = TheoryProof::new(&mut a);
        let u = ref_core(core, &mut tp, defs.mul32_unf)?;
        let ml = ref_core(core, &mut tp, m.mod32_mul_l)?;
        let u1 = tp.inst_term(u, vec![(0, nat, ma), (1, nat, vb)]);
        let ml_i = tp.inst_term(ml, vec![(0, nat, va), (1, nat, vb)]);
        let u2_raw = tp.inst_term(u, vec![(0, nat, va), (1, nat, vb)]);
        let u2 = tp.sym(u2_raw);
        let _ = tp.trans_chain(&[u1, ml_i, u2]);
        admit_tp(core, &tp, "p34_mul32_mod_l")?
    };

    let mul32_mod_r = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let va = a.mk_fvar(0, nat);
        let vb = a.mk_fvar(1, nat);
        let mb = mk_p34_mod32(&mut a, vb);
        let mut tp = TheoryProof::new(&mut a);
        let u = ref_core(core, &mut tp, defs.mul32_unf)?;
        let mr = ref_core(core, &mut tp, m.mod32_mul_r)?;
        let u1 = tp.inst_term(u, vec![(0, nat, va), (1, nat, mb)]);
        let mr_i = tp.inst_term(mr, vec![(0, nat, va), (1, nat, vb)]);
        let u2_raw = tp.inst_term(u, vec![(0, nat, va), (1, nat, vb)]);
        let u2 = tp.sym(u2_raw);
        let _ = tp.trans_chain(&[u1, mr_i, u2]);
        admit_tp(core, &tp, "p34_mul32_mod_r")?
    };

    let mul32_assoc = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let va = a.mk_fvar(0, nat);
        let vb = a.mk_fvar(1, nat);
        let vc = a.mk_fvar(2, nat);
        let ab = mk_nat_mul(&mut a, va, vb);
        let bc = mk_nat_mul(&mut a, vb, vc);
        let m32_ab = mk_p34_mul32(&mut a, va, vb);
        let m32_bc = mk_p34_mul32(&mut a, vb, vc);
        let mut tp = TheoryProof::new(&mut a);
        let u = ref_core(core, &mut tp, defs.mul32_unf)?;
        let ml = ref_core(core, &mut tp, m.mod32_mul_l)?;
        let mr = ref_core(core, &mut tp, m.mod32_mul_r)?;
        let ma = ref_core(core, &mut tp, nat_mul_assoc)?;
        let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
        let mod32_c = tp.arena_mut().mk_const0(C_P34_MOD32);
        let u_lhs = tp.inst_term(u, vec![(0, nat, m32_ab), (1, nat, vc)]);
        let u_ab = tp.inst_term(u, vec![(0, nat, va), (1, nat, vb)]);
        let r_vc = tp.refl(vc);
        let m1 = tp.app2_eq(mul_c, u_ab, r_vc);
        let rw1 = tp.app_eq(mod32_c, m1);
        let ml_i = tp.inst_term(ml, vec![(0, nat, ab), (1, nat, vc)]);
        let ma_i = tp.inst_term(ma, vec![(0, nat, va), (1, nat, vb), (2, nat, vc)]);
        let s_ma = tp.app_eq(mod32_c, ma_i);
        let mr_i = tp.inst_term(mr, vec![(0, nat, va), (1, nat, bc)]);
        let mr_s = tp.sym(mr_i);
        let u_bc_raw = tp.inst_term(u, vec![(0, nat, vb), (1, nat, vc)]);
        let u_bc_s = tp.sym(u_bc_raw);
        let r_va = tp.refl(va);
        let m2 = tp.app2_eq(mul_c, r_va, u_bc_s);
        let rw2 = tp.app_eq(mod32_c, m2);
        let u_rhs_raw = tp.inst_term(u, vec![(0, nat, va), (1, nat, m32_bc)]);
        let u_rhs_s = tp.sym(u_rhs_raw);
        let _ = tp.trans_chain(&[u_lhs, rw1, ml_i, s_ma, mr_s, rw2, u_rhs_s]);
        admit_tp(core, &tp, "p34_mul32_assoc")?
    };

    let mul32_zero_l = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let va = a.mk_fvar(0, nat);
        let nz = mk_nat_zero(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let u = ref_core(core, &mut tp, defs.mul32_unf)?;
        let mz = ref_core(core, &mut tp, prov.nat_mul_zero)?;
        let m0 = ref_core(core, &mut tp, mod32_zero)?;
        let mod32_c = tp.arena_mut().mk_const0(C_P34_MOD32);
        let u1 = tp.inst_term(u, vec![(0, nat, nz), (1, nat, va)]);
        let mz_i = tp.inst_term(mz, vec![(0, nat, va)]);
        let s2 = tp.app_eq(mod32_c, mz_i);
        let _ = tp.trans_chain(&[u1, s2, m0]);
        admit_tp(core, &tp, "p34_mul32_zero_l")?
    };

    let mul32_zero_r = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let va = a.mk_fvar(0, nat);
        let nz = mk_nat_zero(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let mc = ref_core(core, &mut tp, mul32_comm)?;
        let mzl = ref_core(core, &mut tp, mul32_zero_l)?;
        let c1 = tp.inst_term(mc, vec![(0, nat, va), (1, nat, nz)]);
        let s2 = tp.inst_term(mzl, vec![(0, nat, va)]);
        let _ = tp.trans(c1, s2);
        admit_tp(core, &tp, "p34_mul32_zero_r")?
    };

    let mul32_one_l = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let va = a.mk_fvar(0, nat);
        let nz = mk_nat_zero(&mut a);
        let n1 = mk_nat_lit(&mut a, 1);
        let mut tp = TheoryProof::new(&mut a);
        let u = ref_core(core, &mut tp, defs.mul32_unf)?;
        let ms = ref_core(core, &mut tp, prov.nat_mul_suc)?;
        let mz = ref_core(core, &mut tp, prov.nat_mul_zero)?;
        let azr = ref_core(core, &mut tp, prov.nat_add_zero_r)?;
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let mod32_c = tp.arena_mut().mk_const0(C_P34_MOD32);
        let u1 = tp.inst_term(u, vec![(0, nat, n1), (1, nat, va)]);
        let ms_i = tp.inst_term(ms, vec![(0, nat, nz), (1, nat, va)]);
        let mz_i = tp.inst_term(mz, vec![(0, nat, va)]);
        let r_va = tp.refl(va);
        let s2 = tp.app2_eq(add_c, r_va, mz_i);
        let azr_i = tp.inst_term(azr, vec![(0, nat, va)]);
        let eq_a = tp.trans_chain(&[ms_i, s2, azr_i]);
        let m_eq_a = tp.app_eq(mod32_c, eq_a);
        let _ = tp.trans(u1, m_eq_a);
        admit_tp(core, &tp, "p34_mul32_one_l")?
    };

    // mul32_distrib_r: `⊢ C_P34_MUL32 (C_P34_ADD32 a b) c = C_P34_ADD32 (C_P34_MUL32 a c) (C_P34_MUL32 b c)`
    let mul32_distrib_r = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let va = a.mk_fvar(0, nat);
        let vb = a.mk_fvar(1, nat);
        let vc = a.mk_fvar(2, nat);
        let ab_n = mk_nat_add(&mut a, va, vb);
        let a32_ab = mk_p34_add32(&mut a, va, vb);
        let ac_n = mk_nat_mul(&mut a, va, vc);
        let bc_n = mk_nat_mul(&mut a, vb, vc);
        let m_ac = mk_p34_mul32(&mut a, va, vc);
        let m_bc = mk_p34_mul32(&mut a, vb, vc);
        let mut tp = TheoryProof::new(&mut a);
        let u_add = ref_core(core, &mut tp, defs.add32_unf)?;
        let u_mul = ref_core(core, &mut tp, defs.mul32_unf)?;
        let al = ref_core(core, &mut tp, m.mod32_add_l)?;
        let ar = ref_core(core, &mut tp, m.mod32_add_r)?;
        let ml = ref_core(core, &mut tp, m.mod32_mul_l)?;
        let md = ref_core(core, &mut tp, num.mul_distrib_r)?;
        let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let mod32_c = tp.arena_mut().mk_const0(C_P34_MOD32);

        let u1 = tp.inst_term(u_mul, vec![(0, nat, a32_ab), (1, nat, vc)]);
        let u_ab = tp.inst_term(u_add, vec![(0, nat, va), (1, nat, vb)]);
        let r_vc = tp.refl(vc);
        let m1 = tp.app2_eq(mul_c, u_ab, r_vc);
        let rw1 = tp.app_eq(mod32_c, m1);
        let ml_i = tp.inst_term(ml, vec![(0, nat, ab_n), (1, nat, vc)]);
        let md_i = tp.inst_term(md, vec![(0, nat, va), (1, nat, vb), (2, nat, vc)]);
        let s_md = tp.app_eq(mod32_c, md_i);
        let al_i = tp.inst_term(al, vec![(0, nat, ac_n), (1, nat, bc_n)]);
        let al_s = tp.sym(al_i);
        let m_ac_tm = mk_p34_mod32(tp.arena_mut(), ac_n);
        let ar_i = tp.inst_term(ar, vec![(0, nat, m_ac_tm), (1, nat, bc_n)]);
        let ar_s = tp.sym(ar_i);
        let u_ac_raw = tp.inst_term(u_mul, vec![(0, nat, va), (1, nat, vc)]);
        let u_ac_s = tp.sym(u_ac_raw);
        let u_bc_raw = tp.inst_term(u_mul, vec![(0, nat, vb), (1, nat, vc)]);
        let u_bc_s = tp.sym(u_bc_raw);
        let a2 = tp.app2_eq(add_c, u_ac_s, u_bc_s);
        let rw2 = tp.app_eq(mod32_c, a2);
        let u_rhs_raw = tp.inst_term(u_add, vec![(0, nat, m_ac), (1, nat, m_bc)]);
        let u_rhs_s = tp.sym(u_rhs_raw);
        let _ = tp.trans_chain(&[u1, rw1, ml_i, s_md, al_s, ar_s, rw2, u_rhs_s]);
        admit_tp(core, &tp, "p34_mul32_distrib_r")?
    };

    // mul32_distrib_l: `⊢ C_P34_MUL32 a (C_P34_ADD32 b c) = C_P34_ADD32 (C_P34_MUL32 a b) (C_P34_MUL32 a c)`
    let mul32_distrib_l = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let va = a.mk_fvar(0, nat);
        let vb = a.mk_fvar(1, nat);
        let vc = a.mk_fvar(2, nat);
        let bc = mk_p34_add32(&mut a, vb, vc);
        let mut tp = TheoryProof::new(&mut a);
        let mc = ref_core(core, &mut tp, mul32_comm)?;
        let dr = ref_core(core, &mut tp, mul32_distrib_r)?;
        let add32_c = tp.arena_mut().mk_const0(C_P34_ADD32);
        let s1 = tp.inst_term(mc, vec![(0, nat, va), (1, nat, bc)]);
        let s2 = tp.inst_term(dr, vec![(0, nat, vb), (1, nat, vc), (2, nat, va)]);
        let c1 = tp.inst_term(mc, vec![(0, nat, vb), (1, nat, va)]);
        let c2 = tp.inst_term(mc, vec![(0, nat, vc), (1, nat, va)]);
        let s3 = tp.app2_eq(add32_c, c1, c2);
        let _ = tp.trans_chain(&[s1, s2, s3]);
        admit_tp(core, &tp, "p34_mul32_distrib_l")?
    };

    // mul32_neg32_r: `⊢ C_P34_MUL32 a (C_P34_NEG32 b) = C_P34_NEG32 (C_P34_MUL32 a b)`
    let mul32_neg32_r = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let va = a.mk_fvar(0, nat);
        let vb = a.mk_fvar(1, nat);
        let nb = mk_p34_neg32(&mut a, vb);
        let mab = mk_p34_mul32(&mut a, va, vb);
        let lhs = mk_p34_mul32(&mut a, va, nb);
        let rhs = mk_p34_neg32(&mut a, mab);
        let mut tp = TheoryProof::new(&mut a);
        let dl = ref_core(core, &mut tp, mul32_distrib_l)?;
        let canc = ref_core(core, &mut tp, add32_neg32_cancel)?;
        let mzr = ref_core(core, &mut tp, mul32_zero_r)?;
        let ac = ref_core(core, &mut tp, add32_comm)?;
        let cr = ref_core(core, &mut tp, add32_cancel_r)?;
        let u_mul = ref_core(core, &mut tp, defs.mul32_unf)?;
        let u_neg = ref_core(core, &mut tp, defs.neg32_unf)?;
        let mm = ref_core(core, &mut tp, m.mod32_mod32)?;
        let mod32_c = tp.arena_mut().mk_const0(C_P34_MOD32);
        let mul32_c = tp.arena_mut().mk_const0(C_P34_MUL32);

        // lhs + mab = a*(nb + b) = a*0 = 0 = rhs + mab
        let s1_raw = tp.inst_term(dl, vec![(0, nat, va), (1, nat, nb), (2, nat, vb)]);
        let s1 = tp.sym(s1_raw);
        let c_nb = tp.inst_term(ac, vec![(0, nat, nb), (1, nat, vb)]);
        let cb = tp.inst_term(canc, vec![(0, nat, vb)]);
        let r_va = tp.refl(va);
        let nb_b_0 = tp.trans(c_nb, cb);
        let s2 = tp.app2_eq(mul32_c, r_va, nb_b_0);
        let s3 = tp.inst_term(mzr, vec![(0, nat, va)]);
        let lhs_0 = tp.trans_chain(&[s1, s2, s3]);

        let r1 = tp.inst_term(ac, vec![(0, nat, rhs), (1, nat, mab)]);
        let r2 = tp.inst_term(canc, vec![(0, nat, mab)]);
        let rhs_0 = tp.trans(r1, r2);

        let rhs_0_s = tp.sym(rhs_0);
        let both = tp.trans(lhs_0, rhs_0_s);
        let cr_i = tp.inst_term(cr, vec![(0, nat, lhs), (1, nat, rhs), (2, nat, mab)]);
        let meq = tp.mp(l, cr_i, both);

        let ul = tp.inst_term(u_mul, vec![(0, nat, va), (1, nat, nb)]);
        let m_ul = tp.app_eq(mod32_c, ul);
        let vanb = mk_nat_mul(tp.arena_mut(), va, nb);
        let mm_vanb = tp.inst_term(mm, vec![(0, nat, vanb)]);
        let ul_s = tp.sym(ul);
        let sl = tp.trans_chain(&[m_ul, mm_vanb, ul_s]);
        let ur = tp.inst_term(u_neg, vec![(0, nat, mab)]);
        let p32 = tp.arena_mut().mk_const0(C_POW2_32);
        let mod_mab = mk_p34_mod32(tp.arena_mut(), mab);
        let diff_m = mk_nat_sub(tp.arena_mut(), p32, mod_mab);
        let m_ur = tp.app_eq(mod32_c, ur);
        let mm_dm = tp.inst_term(mm, vec![(0, nat, diff_m)]);
        let ur_s = tp.sym(ur);
        let sr = tp.trans_chain(&[m_ur, mm_dm, ur_s]);
        let sl_s = tp.sym(sl);
        let _ = tp.trans_chain(&[sl_s, meq, sr]);
        admit_tp(core, &tp, "p34_mul32_neg32_r")?
    };

    // mul32_sub32_r: `⊢ C_P34_MUL32 a (C_P34_SUB32 b c) = C_P34_SUB32 (C_P34_MUL32 a b) (C_P34_MUL32 a c)`
    let mul32_sub32_r = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let va = a.mk_fvar(0, nat);
        let vb = a.mk_fvar(1, nat);
        let vc = a.mk_fvar(2, nat);
        let nc = mk_p34_neg32(&mut a, vc);
        let mab = mk_p34_mul32(&mut a, va, vb);
        let mac = mk_p34_mul32(&mut a, va, vc);
        let mut tp = TheoryProof::new(&mut a);
        let u_sub = ref_core(core, &mut tp, defs.sub32_unf)?;
        let dl = ref_core(core, &mut tp, mul32_distrib_l)?;
        let mnr = ref_core(core, &mut tp, mul32_neg32_r)?;
        let mul32_c = tp.arena_mut().mk_const0(C_P34_MUL32);
        let add32_c = tp.arena_mut().mk_const0(C_P34_ADD32);
        let u1 = tp.inst_term(u_sub, vec![(0, nat, vb), (1, nat, vc)]);
        let r_va = tp.refl(va);
        let s1 = tp.app2_eq(mul32_c, r_va, u1);
        let s2 = tp.inst_term(dl, vec![(0, nat, va), (1, nat, vb), (2, nat, nc)]);
        let mnr_i = tp.inst_term(mnr, vec![(0, nat, va), (1, nat, vc)]);
        let r_mab = tp.refl(mab);
        let s3 = tp.app2_eq(add32_c, r_mab, mnr_i);
        let u2_raw = tp.inst_term(u_sub, vec![(0, nat, mab), (1, nat, mac)]);
        let u2_s = tp.sym(u2_raw);
        let _ = tp.trans_chain(&[s1, s2, s3, u2_s]);
        admit_tp(core, &tp, "p34_mul32_sub32_r")?
    };

    // mul32_sub32_l: `⊢ C_P34_MUL32 (C_P34_SUB32 a b) c = C_P34_SUB32 (C_P34_MUL32 a c) (C_P34_MUL32 b c)`
    let mul32_sub32_l = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let va = a.mk_fvar(0, nat);
        let vb = a.mk_fvar(1, nat);
        let vc = a.mk_fvar(2, nat);
        let sab = mk_p34_sub32(&mut a, va, vb);
        let mut tp = TheoryProof::new(&mut a);
        let mc = ref_core(core, &mut tp, mul32_comm)?;
        let sr = ref_core(core, &mut tp, mul32_sub32_r)?;
        let sub32_c = tp.arena_mut().mk_const0(C_P34_SUB32);
        let s1 = tp.inst_term(mc, vec![(0, nat, sab), (1, nat, vc)]);
        let s2 = tp.inst_term(sr, vec![(0, nat, vc), (1, nat, va), (2, nat, vb)]);
        let c1 = tp.inst_term(mc, vec![(0, nat, vc), (1, nat, va)]);
        let c2 = tp.inst_term(mc, vec![(0, nat, vc), (1, nat, vb)]);
        let s3 = tp.app2_eq(sub32_c, c1, c2);
        let _ = tp.trans_chain(&[s1, s2, s3]);
        admit_tp(core, &tp, "p34_mul32_sub32_l")?
    };

    // sub32_mul_leibniz:
    // `⊢ C_P34_SUB32 (C_P34_MUL32 a1 b1) (C_P34_MUL32 a0 b0)
    //     = C_P34_ADD32 (C_P34_MUL32 a1 (C_P34_SUB32 b1 b0)) (C_P34_MUL32 (C_P34_SUB32 a1 a0) b0)`
    let sub32_mul_leibniz = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let va1 = a.mk_fvar(0, nat);
        let vb1 = a.mk_fvar(1, nat);
        let va0 = a.mk_fvar(2, nat);
        let vb0 = a.mk_fvar(3, nat);
        let m11 = mk_p34_mul32(&mut a, va1, vb1);
        let m10 = mk_p34_mul32(&mut a, va1, vb0);
        let m00 = mk_p34_mul32(&mut a, va0, vb0);
        let sb = mk_p34_sub32(&mut a, vb1, vb0);
        let sa = mk_p34_sub32(&mut a, va1, va0);
        let t1 = mk_p34_mul32(&mut a, va1, sb);
        let t2 = mk_p34_mul32(&mut a, sa, vb0);
        let lhs = mk_p34_sub32(&mut a, m11, m00);
        let rhs = mk_p34_add32(&mut a, t1, t2);
        let mut tp = TheoryProof::new(&mut a);
        let msr = ref_core(core, &mut tp, mul32_sub32_r)?;
        let msl = ref_core(core, &mut tp, mul32_sub32_l)?;
        let aa = ref_core(core, &mut tp, add32_assoc)?;
        let canc = ref_core(core, &mut tp, sub32_add32_cancel)?;
        let cr = ref_core(core, &mut tp, add32_cancel_r)?;
        let aml = ref_core(core, &mut tp, add32_mod_l)?;
        let amr = ref_core(core, &mut tp, add32_mod_r)?;
        let u_add = ref_core(core, &mut tp, defs.add32_unf)?;
        let u_sub = ref_core(core, &mut tp, defs.sub32_unf)?;
        let mm = ref_core(core, &mut tp, m.mod32_mod32)?;
        let add32_c = tp.arena_mut().mk_const0(C_P34_ADD32);
        let mod32_c = tp.arena_mut().mk_const0(C_P34_MOD32);

        // Add m00 to both sides:
        // lhs + m00 = mod32 m11
        let l1 = tp.inst_term(canc, vec![(0, nat, m11), (1, nat, m00)]);
        // rhs + m00 = (sub32 m11 m10 + sub32 m10 m00) + m00
        //           = sub32 m11 m10 + (sub32 m10 m00 + m00)
        //           = sub32 m11 m10 + mod32 m10 = sub32 m11 m10 + m10 = mod32 m11!
        let d1 = tp.inst_term(msr, vec![(0, nat, va1), (1, nat, vb1), (2, nat, vb0)]);
        let d2 = tp.inst_term(msl, vec![(0, nat, va1), (1, nat, va0), (2, nat, vb0)]);
        let s11_10 = mk_p34_sub32(tp.arena_mut(), m11, m10);
        let s10_00 = mk_p34_sub32(tp.arena_mut(), m10, m00);
        let d12 = tp.app2_eq(add32_c, d1, d2);
        let r_m00 = tp.refl(m00);
        let r1 = tp.app2_eq(add32_c, d12, r_m00);
        let r2 = tp.inst_term(aa, vec![(0, nat, s11_10), (1, nat, s10_00), (2, nat, m00)]);
        let c10 = tp.inst_term(canc, vec![(0, nat, m10), (1, nat, m00)]);
        let r_s11 = tp.refl(s11_10);
        let r3 = tp.app2_eq(add32_c, r_s11, c10);
        let r4 = tp.inst_term(amr, vec![(0, nat, s11_10), (1, nat, m10)]);
        let r5 = tp.inst_term(canc, vec![(0, nat, m11), (1, nat, m10)]);
        let rhs_m11 = tp.trans_chain(&[r1, r2, r3, r4, r5]);

        let rhs_m11_s = tp.sym(rhs_m11);
        let both = tp.trans(l1, rhs_m11_s);
        let cr_i = tp.inst_term(cr, vec![(0, nat, lhs), (1, nat, rhs), (2, nat, m00)]);
        let meq = tp.mp(l, cr_i, both);

        let ul = tp.inst_term(u_sub, vec![(0, nat, m11), (1, nat, m00)]);
        let nm00 = mk_p34_neg32(tp.arena_mut(), m00);
        let ula = tp.inst_term(u_add, vec![(0, nat, m11), (1, nat, nm00)]);
        let m_ul = tp.app_eq(mod32_c, ul);
        let m_ula = tp.app_eq(mod32_c, ula);
        let sum_m = mk_nat_add(tp.arena_mut(), m11, nm00);
        let mm_m = tp.inst_term(mm, vec![(0, nat, sum_m)]);
        let ula_s = tp.sym(ula);
        let ul_s = tp.sym(ul);
        let sl = tp.trans_chain(&[m_ul, m_ula, mm_m, ula_s, ul_s]);
        let ur = tp.inst_term(u_add, vec![(0, nat, t1), (1, nat, t2)]);
        let m_ur = tp.app_eq(mod32_c, ur);
        let sum_t = mk_nat_add(tp.arena_mut(), t1, t2);
        let mm_t = tp.inst_term(mm, vec![(0, nat, sum_t)]);
        let ur_s = tp.sym(ur);
        let sr = tp.trans_chain(&[m_ur, mm_t, ur_s]);
        let sl_s = tp.sym(sl);
        let _ = aml;
        let _ = tp.trans_chain(&[sl_s, meq, sr]);
        admit_tp(core, &tp, "p34_sub32_mul_leibniz")?
    };

    Ok(Poly34RingLemmas {
        nat_lt_unf,
        nat_add_sub_of_le,
        nat_mul_assoc,
        mod32_zero,
        mod32_p32,
        add32_comm,
        add32_assoc,
        add32_zero_r,
        add32_zero_l,
        add32_mod_l,
        add32_mod_r,
        add32_neg32_cancel,
        sub32_self,
        sub32_add32_cancel,
        sub32_eq_zero_imp,
        sub32_eq_zero_of_eq,
        sub32_mod_l,
        sub32_mod_r,
        sub32_add32,
        sub32_sub32,
        mul32_comm,
        mul32_assoc,
        mul32_zero_l,
        mul32_zero_r,
        mul32_one_l,
        mul32_mod_l,
        mul32_mod_r,
        mul32_distrib_r,
        mul32_distrib_l,
        mul32_neg32_r,
        mul32_sub32_r,
        mul32_sub32_l,
        sub32_mul_leibniz,
    })
}

/// Complete admitted `0x07` `Poly34` theory including `H_bv32_poly34_sep` (`ctx[0]`).
#[derive(Debug, Clone)]
pub struct Poly34Theory {
    pub defs: Poly34Defs,
    pub mod32: Poly34Mod32Lemmas,
    pub ring: Poly34RingLemmas,
    /// `⊢ k <= n ==> C_P34_BINOM n k * (C_P34_FACT k * C_P34_FACT (n - k)) = C_P34_FACT n`.
    pub fact_binom_id: Hash,
    /// `⊢ C_P34_IS_RING_FN f ==> C_P34_GOOD f`.
    pub ring_fn_imp_good: Hash,
    /// `⊢ C_P34_IS_RING_FN C_P34_VAR`.
    pub ring_var: Hash,
    /// `⊢ ∀c. C_P34_IS_RING_FN (C_P34_LIT c)`.
    pub ring_lit: Hash,
    /// `⊢ ∀p q. C_P34_IS_RING_FN p ==> C_P34_IS_RING_FN q ==> C_P34_IS_RING_FN (C_P34_ADD p q)`.
    pub ring_add: Hash,
    /// `⊢ ∀p q. C_P34_IS_RING_FN p ==> C_P34_IS_RING_FN q ==> C_P34_IS_RING_FN (C_P34_SUB p q)`.
    pub ring_sub: Hash,
    /// `⊢ ∀p q. C_P34_IS_RING_FN p ==> C_P34_IS_RING_FN q ==> C_P34_IS_RING_FN (C_P34_MUL p q)`.
    pub ring_mul: Hash,
    /// Foundational Rule 5.4 `ctx[0]` theorem `H_bv32_poly34_sep`:
    /// `⊢ ∀p q. C_P34_IS_RING_FN p ==> C_P34_IS_RING_FN q ==> C_P34_AGREES34 p q ==> C_P34_EQUIV p q`.
    pub h_bv32_poly34_sep: Hash,
}

/// Admits the complete `0x07` `Poly34` theory and genuinely proves `H_bv32_poly34_sep`
/// for all ring polynomials over `{Var, Lit, Add, Sub, Mul}` of ANY degree (`v2(34!) = 32`).
pub fn admit_poly34_theory(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
) -> Result<Poly34Theory, String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;
    let num = &bundle.num;

    let defs = admit_p34_defs(core, bundle)?;
    let mod32 = admit_p34_mod32_lemmas(core, bundle, &defs)?;
    let ring = admit_p34_ring_lemmas(core, bundle, &defs, &mod32)?;

    // Helper: `⊢ a - a = 0`
    let nat_sub_self = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let va = a.mk_fvar(0, nat);
        let nz = mk_nat_zero(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let sac = ref_core(core, &mut tp, prov.nat_sub_add_cancel)?;
        let azr = ref_core(core, &mut tp, prov.nat_add_zero_r)?;
        let sub_c = tp.arena_mut().mk_const0(C_NAT_SUB);
        let azr_a = tp.inst_term(azr, vec![(0, nat, va)]);
        let azr_s = tp.sym(azr_a);
        let r_va = tp.refl(va);
        let s1 = tp.app2_eq(sub_c, azr_s, r_va);
        let sac_i = tp.inst_term(sac, vec![(0, nat, va), (1, nat, nz)]);
        let _ = tp.trans(s1, sac_i);
        admit_tp(core, &tp, "p34_nat_sub_self")?
    };

    // Helper: `⊢ SUC a - SUC b = a - b`
    let nat_sub_suc_suc = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let va = a.mk_fvar(0, nat);
        let vb = a.mk_fvar(1, nat);
        let nz = mk_nat_zero(&mut a);
        let sa = mk_nat_suc(&mut a, va);
        let sb = mk_nat_suc(&mut a, vb);
        let lhs0 = mk_nat_sub(&mut a, sa, sb);
        let rhs0 = mk_nat_sub(&mut a, va, vb);
        let eq0 = a.mk_eq_typed(nat, lhs0, rhs0);
        let pred = mk_lam(&mut a, 1, nat, eq0);
        let mut tp = TheoryProof::new(&mut a);
        let sz = ref_core(core, &mut tp, prov.nat_sub_zero)?;
        let ss = ref_core(core, &mut tp, prov.nat_sub_suc)?;
        let pred_c = tp.arena_mut().mk_const0(archive_theories::nat_list::C_NAT_PRED);
        let p0 = {
            let s1 = tp.inst_term(ss, vec![(0, nat, sa), (1, nat, nz)]);
            let sz_sa = tp.inst_term(sz, vec![(0, nat, sa)]);
            let s2 = tp.app_eq(pred_c, sz_sa);
            let ps_a = nat_pred_suc_step(&mut tp, nl, va);
            let sz_a = tp.inst_term(sz, vec![(0, nat, va)]);
            let sz_a_s = tp.sym(sz_a);
            let eq = tp.trans_chain(&[s1, s2, ps_a, sz_a_s]);
            let bz = tp.beta(pred, nz);
            tp.eq_mp_rev(bz, eq)
        };
        let ps = {
            let pb = tp.arena_mut().mk_app(pred, vb);
            let apb = tp.assume(pb);
            let bvb = tp.beta(pred, vb);
            let ih = tp.eq_mp(bvb, apb);
            let ssb = mk_nat_suc(tp.arena_mut(), sb);
            let s1 = tp.inst_term(ss, vec![(0, nat, sa), (1, nat, sb)]);
            let s2 = tp.app_eq(pred_c, ih);
            let ss_ab = tp.inst_term(ss, vec![(0, nat, va), (1, nat, vb)]);
            let ss_ab_s = tp.sym(ss_ab);
            let eq = tp.trans_chain(&[s1, s2, ss_ab_s]);
            let bsb = tp.beta(pred, sb);
            let psb = tp.eq_mp_rev(bsb, eq);
            let dp = tp.disch(l, pb, psb);
            let _ = ssb;
            tp.forall_intro(l, 1, nat, dp)
        };
        let all_b = nat_induction_step(&mut tp, nl, pred, p0, ps);
        let _ = tp.forall_elim(l, all_b, vb);
        admit_tp(core, &tp, "p34_nat_sub_suc_suc")?
    };

    // Helper: `⊢ k < n ==> n - k = SUC (n - SUC k)`
    let nat_sub_eq_suc_sub = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let vk = a.mk_fvar(0, nat);
        let vn = a.mk_fvar(1, nat);
        let sk = mk_nat_suc(&mut a, vk);
        let h = mk_nat_lt(&mut a, vk, vn);
        let mut tp = TheoryProof::new(&mut a);
        let ltu = ref_core(core, &mut tp, ring.nat_lt_unf)?;
        let as_le = ref_core(core, &mut tp, ring.nat_add_sub_of_le)?;
        let sac = ref_core(core, &mut tp, prov.nat_sub_add_cancel)?;
        let as_r = ref_core(core, &mut tp, prov.nat_add_suc)?;
        let asr_r = ref_core(core, &mut tp, prov.nat_add_suc_r)?;
        let sub_c = tp.arena_mut().mk_const0(C_NAT_SUB);
        let ah = tp.assume(h);
        let ltu_i = tp.inst_term(ltu, vec![(0, nat, vk), (1, nat, vn)]);
        let sk_le_n = tp.eq_mp(ltu_i, ah);
        let as_i = tp.inst_term(as_le, vec![(0, nat, sk), (1, nat, vn)]);
        let eq_n = tp.mp(l, as_i, sk_le_n);
        let d = mk_nat_sub(tp.arena_mut(), vn, sk);
        // sk + d = SUC (k + d) = k + SUC d
        let s1 = tp.inst_term(as_r, vec![(0, nat, vk), (1, nat, d)]);
        let s2_raw = tp.inst_term(asr_r, vec![(0, nat, vk), (1, nat, d)]);
        let s2 = tp.sym(s2_raw);
        let eq_n_s = tp.sym(eq_n);
        let n_eq_ksd = tp.trans_chain(&[eq_n_s, s1, s2]);
        let r_vk = tp.refl(vk);
        let sub_rw = tp.app2_eq(sub_c, n_eq_ksd, r_vk);
        let sd = mk_nat_suc(tp.arena_mut(), d);
        let sac_i = tp.inst_term(sac, vec![(0, nat, vk), (1, nat, sd)]);
        let eq = tp.trans(sub_rw, sac_i);
        let _ = tp.disch(l, h, eq);
        admit_tp(core, &tp, "p34_nat_sub_eq_suc_sub")?
    };

    // Binomial helpers: binom_zero_r, binom_suc_suc, binom_gt, binom_self
    let binom_zero_r = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let b_ty = a.ty_bool();
        let nat = ty_nat(&mut a);
        let vn = a.mk_fvar(0, nat);
        let vm = a.mk_fvar(1, nat);
        let nz = mk_nat_zero(&mut a);
        let n1 = mk_nat_lit(&mut a, 1);
        let bn0 = mk_p34_binom(&mut a, vn, nz);
        let goal = a.mk_eq_typed(nat, bn0, n1);
        let mut tp = TheoryProof::new(&mut a);
        let nc = ref_core(core, &mut tp, bundle.vm.nat_cases)?;
        let bz = ref_core(core, &mut tp, defs.binom_zero)?;
        let bs = ref_core(core, &mut tp, defs.binom_suc)?;
        let binom_c = tp.arena_mut().mk_const0(C_P34_BINOM);
        let n_eq_0 = tp.arena_mut().mk_eq_typed(nat, vn, nz);
        let br0 = {
            let a0 = tp.assume(n_eq_0);
            let r0 = tp.refl(nz);
            let rw = tp.app2_eq(binom_c, a0, r0);
            let bz0 = tp.inst_term(bz, vec![(0, nat, nz)]);
            let eq0 = tp.refl(nz);
            let z_eq_0 = tp.arena_mut().mk_eq_typed(nat, nz, nz);
            let ct = cond_if_true(&mut tp, l, nat, z_eq_0, n1, nz, eq0);
            let eq = tp.trans_chain(&[rw, bz0, ct]);
            tp.disch(l, n_eq_0, eq)
        };
        let sm = mk_nat_suc(tp.arena_mut(), vm);
        let n_eq_sm = tp.arena_mut().mk_eq_typed(nat, vn, sm);
        let brs = {
            let asm = tp.assume(n_eq_sm);
            let r0 = tp.refl(nz);
            let rw = tp.app2_eq(binom_c, asm, r0);
            let bs_i = tp.inst_term(bs, vec![(0, nat, vm), (1, nat, nz)]);
            let p0 = mk_nat_pred(tp.arena_mut(), nz);
            let b_mp0 = mk_p34_binom(tp.arena_mut(), vm, p0);
            let b_m0 = mk_p34_binom(tp.arena_mut(), vm, nz);
            let sum_e = mk_nat_add(tp.arena_mut(), b_mp0, b_m0);
            let eq0 = tp.refl(nz);
            let z_eq_0 = tp.arena_mut().mk_eq_typed(nat, nz, nz);
            let ct = cond_if_true(&mut tp, l, nat, z_eq_0, n1, sum_e, eq0);
            let eq = tp.trans_chain(&[rw, bs_i, ct]);
            let d = tp.disch(l, n_eq_sm, eq);
            tp.forall_intro(l, 1, nat, d)
        };
        let nc_i = tp.inst_term(nc, vec![(0, nat, vn), (1, b_ty, goal)]);
        let _ = tp.mp_many(l, nc_i, &[br0, brs]);
        admit_tp(core, &tp, "p34_binom_zero_r")?
    };

    let binom_suc_suc = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let vn = a.mk_fvar(0, nat);
        let vk = a.mk_fvar(1, nat);
        let nz = mk_nat_zero(&mut a);
        let n1 = mk_nat_lit(&mut a, 1);
        let sk = mk_nat_suc(&mut a, vk);
        let mut tp = TheoryProof::new(&mut a);
        let bs = ref_core(core, &mut tp, defs.binom_suc)?;
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let binom_c = tp.arena_mut().mk_const0(C_P34_BINOM);
        let bs_i = tp.inst_term(bs, vec![(0, nat, vn), (1, nat, sk)]);
        let psk = mk_nat_pred(tp.arena_mut(), sk);
        let b1 = mk_p34_binom(tp.arena_mut(), vn, psk);
        let b2 = mk_p34_binom(tp.arena_mut(), vn, sk);
        let sum_e = mk_nat_add(tp.arena_mut(), b1, b2);
        let sk_eq_0 = tp.arena_mut().mk_eq_typed(nat, sk, nz);
        let neq0 = nat_suc_neq_zero_step(&mut tp, nl, vk);
        let cf = cond_if_false(&mut tp, l, nat, sk_eq_0, n1, sum_e, neq0);
        let ps_k = nat_pred_suc_step(&mut tp, nl, vk);
        let r_vn = tp.refl(vn);
        let b1_rw = tp.app2_eq(binom_c, r_vn, ps_k);
        let r_b2 = tp.refl(b2);
        let sum_rw = tp.app2_eq(add_c, b1_rw, r_b2);
        let _ = tp.trans_chain(&[bs_i, cf, sum_rw]);
        admit_tp(core, &tp, "p34_binom_suc_suc")?
    };

    let binom_gt = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let b_ty = a.ty_bool();
        let nat = ty_nat(&mut a);
        let vn = a.mk_fvar(0, nat);
        let vk = a.mk_fvar(1, nat);
        let vm = a.mk_fvar(2, nat);
        let nz = mk_nat_zero(&mut a);
        let n1 = mk_nat_lit(&mut a, 1);
        let h0 = mk_nat_lt(&mut a, vn, vk);
        let bnk = mk_p34_binom(&mut a, vn, vk);
        let g0 = a.mk_eq_typed(nat, bnk, nz);
        let imp0 = mk_c_imp(&mut a, h0, g0);
        let all_k0 = mk_c_forall(&mut a, 1, nat, imp0);
        let pred = mk_lam(&mut a, 0, nat, all_k0);

        let mut tp = TheoryProof::new(&mut a);
        let nc = ref_core(core, &mut tp, bundle.vm.nat_cases)?;
        let bz = ref_core(core, &mut tp, defs.binom_zero)?;
        let bss = ref_core(core, &mut tp, binom_suc_suc)?;
        let nlt0 = ref_core(core, &mut tp, prov.nat_not_lt_zero)?;
        let lsi = ref_core(core, &mut tp, prov.nat_lt_suc_iff)?;
        let ltu = ref_core(core, &mut tp, ring.nat_lt_unf)?;
        let lsr = ref_core(core, &mut tp, prov.nat_le_suc_r)?;
        let lt_le = ref_core(core, &mut tp, prov.nat_lt_le_trans)?;
        let le_refl = ref_core(core, &mut tp, prov.nat_le_refl)?;
        let az = ref_core(core, &mut tp, prov.nat_add_zero)?;
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let binom_c = tp.arena_mut().mk_const0(C_P34_BINOM);
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);

        let p0 = {
            let h = mk_nat_lt(tp.arena_mut(), nz, vk);
            let ah = tp.assume(h);
            let bz_k = tp.inst_term(bz, vec![(0, nat, vk)]);
            let k_eq_0 = tp.arena_mut().mk_eq_typed(nat, vk, nz);
            let k_ne_0 = {
                let ak0 = tp.assume(k_eq_0);
                let r0 = tp.refl(nz);
                let rw = tp.app2_eq(lt_c, r0, ak0);
                let z_lt_0 = tp.eq_mp(rw, ah);
                let nlt_0 = tp.inst_term(nlt0, vec![(0, nat, nz)]);
                let fls = tp.not_elim(l, nlt_0, z_lt_0);
                tp.not_intro(l, k_eq_0, fls)
            };
            let cf = cond_if_false(&mut tp, l, nat, k_eq_0, n1, nz, k_ne_0);
            let eq = tp.trans(bz_k, cf);
            let d = tp.disch(l, h, eq);
            let all_k = tp.forall_intro(l, 1, nat, d);
            let bz_p = tp.beta(pred, nz);
            tp.eq_mp_rev(bz_p, all_k)
        };
        let ps = {
            let pn = tp.arena_mut().mk_app(pred, vn);
            let apn = tp.assume(pn);
            let bvn = tp.beta(pred, vn);
            let ih = tp.eq_mp(bvn, apn);
            let sn = mk_nat_suc(tp.arena_mut(), vn);
            let h = mk_nat_lt(tp.arena_mut(), sn, vk);
            let b_snk = mk_p34_binom(tp.arena_mut(), sn, vk);
            let goal = tp.arena_mut().mk_eq_typed(nat, b_snk, nz);
            let ah = tp.assume(h);
            let k_eq_0 = tp.arena_mut().mk_eq_typed(nat, vk, nz);
            let br0 = {
                let a0 = tp.assume(k_eq_0);
                let rsn = tp.refl(sn);
                let rw = tp.app2_eq(lt_c, rsn, a0);
                let sn_lt_0 = tp.eq_mp(rw, ah);
                let nlt_sn = tp.inst_term(nlt0, vec![(0, nat, sn)]);
                let fls = tp.not_elim(l, nlt_sn, sn_lt_0);
                let g = tp.false_elim(l, fls, goal);
                tp.disch(l, k_eq_0, g)
            };
            let sm = mk_nat_suc(tp.arena_mut(), vm);
            let k_eq_sm = tp.arena_mut().mk_eq_typed(nat, vk, sm);
            let brs = {
                let asm = tp.assume(k_eq_sm);
                let rsn = tp.refl(sn);
                let rw = tp.app2_eq(lt_c, rsn, asm);
                let sn_lt_sm = tp.eq_mp(rw, ah);
                let lsi_i = tp.inst_term(lsi, vec![(0, nat, sn), (1, nat, vm)]);
                let sn_le_m = tp.eq_mp(lsi_i, sn_lt_sm);
                let ltu_i = tp.inst_term(ltu, vec![(0, nat, vn), (1, nat, vm)]);
                let n_lt_m = tp.eq_mp_rev(ltu_i, sn_le_m);
                let m_le_m = tp.inst_term(le_refl, vec![(0, nat, vm)]);
                let lsr_i = tp.inst_term(lsr, vec![(0, nat, vm), (1, nat, vm)]);
                let m_le_sm = tp.mp(l, lsr_i, m_le_m);
                let ltl_i = tp.inst_term(lt_le, vec![(0, nat, vn), (1, nat, vm), (2, nat, sm)]);
                let n_lt_sm = tp.mp_many(l, ltl_i, &[n_lt_m, m_le_sm]);

                let ih_m_imp = tp.forall_elim(l, ih, vm);
                let bm0 = tp.mp(l, ih_m_imp, n_lt_m);
                let ih_sm_imp = tp.forall_elim(l, ih, sm);
                let bsm0 = tp.mp(l, ih_sm_imp, n_lt_sm);

                let brw = tp.app2_eq(binom_c, rsn, asm);
                let bss_i = tp.inst_term(bss, vec![(0, nat, vn), (1, nat, vm)]);
                let s1 = tp.app2_eq(add_c, bm0, bsm0);
                let az0 = tp.inst_term(az, vec![(0, nat, nz)]);
                let eq = tp.trans_chain(&[brw, bss_i, s1, az0]);
                let d = tp.disch(l, k_eq_sm, eq);
                tp.forall_intro(l, 2, nat, d)
            };
            let nc_i = tp.inst_term(nc, vec![(0, nat, vk), (1, b_ty, goal)]);
            let done = tp.mp_many(l, nc_i, &[br0, brs]);
            let dh = tp.disch(l, h, done);
            let all_k = tp.forall_intro(l, 1, nat, dh);
            let bsn = tp.beta(pred, sn);
            let psn = tp.eq_mp_rev(bsn, all_k);
            let dp = tp.disch(l, pn, psn);
            tp.forall_intro(l, 0, nat, dp)
        };
        let all_n = nat_induction_step(&mut tp, nl, pred, p0, ps);
        let pn = tp.forall_elim(l, all_n, vn);
        let _ = tp.forall_elim(l, pn, vk);
        admit_tp(core, &tp, "p34_binom_gt")?
    };

    let binom_self = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let vn = a.mk_fvar(0, nat);
        let nz = mk_nat_zero(&mut a);
        let n1 = mk_nat_lit(&mut a, 1);
        let bnn = mk_p34_binom(&mut a, vn, vn);
        let eq0 = a.mk_eq_typed(nat, bnn, n1);
        let pred = mk_lam(&mut a, 0, nat, eq0);
        let mut tp = TheoryProof::new(&mut a);
        let bzr = ref_core(core, &mut tp, binom_zero_r)?;
        let bss = ref_core(core, &mut tp, binom_suc_suc)?;
        let bgt = ref_core(core, &mut tp, binom_gt)?;
        let lsi = ref_core(core, &mut tp, prov.nat_lt_suc_iff)?;
        let lr = ref_core(core, &mut tp, prov.nat_le_refl)?;
        let azr = ref_core(core, &mut tp, prov.nat_add_zero_r)?;
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);

        let p0 = {
            let b0 = tp.inst_term(bzr, vec![(0, nat, nz)]);
            let bz = tp.beta(pred, nz);
            tp.eq_mp_rev(bz, b0)
        };
        let ps = {
            let pn = tp.arena_mut().mk_app(pred, vn);
            let apn = tp.assume(pn);
            let bvn = tp.beta(pred, vn);
            let ih = tp.eq_mp(bvn, apn);
            let sn = mk_nat_suc(tp.arena_mut(), vn);
            let bss_i = tp.inst_term(bss, vec![(0, nat, vn), (1, nat, vn)]);
            let lr_n = tp.inst_term(lr, vec![(0, nat, vn)]);
            let lsi_i = tp.inst_term(lsi, vec![(0, nat, vn), (1, nat, vn)]);
            let n_lt_sn = tp.eq_mp_rev(lsi_i, lr_n);
            let bgt_i = tp.inst_term(bgt, vec![(0, nat, vn), (1, nat, sn)]);
            let b_nsn_0 = tp.mp(l, bgt_i, n_lt_sn);
            let s1 = tp.app2_eq(add_c, ih, b_nsn_0);
            let azr_1 = tp.inst_term(azr, vec![(0, nat, n1)]);
            let eq = tp.trans_chain(&[bss_i, s1, azr_1]);
            let bsn = tp.beta(pred, sn);
            let psn = tp.eq_mp_rev(bsn, eq);
            let dp = tp.disch(l, pn, psn);
            tp.forall_intro(l, 0, nat, dp)
        };
        let all_n = nat_induction_step(&mut tp, nl, pred, p0, ps);
        let _ = tp.forall_elim(l, all_n, vn);
        admit_tp(core, &tp, "p34_binom_self")?
    };

    // Helper: `⊢ 1 * a = a` and `⊢ a * 1 = a`
    let nat_mul_one_l = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let va = a.mk_fvar(0, nat);
        let nz = mk_nat_zero(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let ms = ref_core(core, &mut tp, prov.nat_mul_suc)?;
        let mz = ref_core(core, &mut tp, prov.nat_mul_zero)?;
        let azr = ref_core(core, &mut tp, prov.nat_add_zero_r)?;
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let ms_i = tp.inst_term(ms, vec![(0, nat, nz), (1, nat, va)]);
        let mz_i = tp.inst_term(mz, vec![(0, nat, va)]);
        let r_va = tp.refl(va);
        let s1 = tp.app2_eq(add_c, r_va, mz_i);
        let azr_i = tp.inst_term(azr, vec![(0, nat, va)]);
        let _ = tp.trans_chain(&[ms_i, s1, azr_i]);
        admit_tp(core, &tp, "p34_nat_mul_one_l")?
    };
    let nat_mul_one_r = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let va = a.mk_fvar(0, nat);
        let n1 = mk_nat_lit(&mut a, 1);
        let mut tp = TheoryProof::new(&mut a);
        let mc = ref_core(core, &mut tp, num.mul_comm)?;
        let m1l = ref_core(core, &mut tp, nat_mul_one_l)?;
        let c1 = tp.inst_term(mc, vec![(0, nat, va), (1, nat, n1)]);
        let s2 = tp.inst_term(m1l, vec![(0, nat, va)]);
        let _ = tp.trans(c1, s2);
        admit_tp(core, &tp, "p34_nat_mul_one_r")?
    };

    // fact_binom_id: `⊢ k <= n ==> C_P34_BINOM n k * (C_P34_FACT k * C_P34_FACT (n - k)) = C_P34_FACT n`
    let fact_binom_id = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let b_ty = a.ty_bool();
        let nat = ty_nat(&mut a);
        let vn = a.mk_fvar(0, nat);
        let vk = a.mk_fvar(1, nat);
        let vm = a.mk_fvar(2, nat);
        let nz = mk_nat_zero(&mut a);
        let mk_goal = |a: &mut HolArena, n: TermId, k: TermId| {
            let bnk = mk_p34_binom(a, n, k);
            let fk = mk_p34_fact(a, k);
            let nmk = mk_nat_sub(a, n, k);
            let fnmk = mk_p34_fact(a, nmk);
            let fprod = mk_nat_mul(a, fk, fnmk);
            let lhs = mk_nat_mul(a, bnk, fprod);
            let rhs = mk_p34_fact(a, n);
            a.mk_eq_typed(nat, lhs, rhs)
        };
        let h0 = mk_nat_le(&mut a, vk, vn);
        let g0 = mk_goal(&mut a, vn, vk);
        let imp0 = mk_c_imp(&mut a, h0, g0);
        let all_k0 = mk_c_forall(&mut a, 1, nat, imp0);
        let pred = mk_lam(&mut a, 0, nat, all_k0);

        let mut tp = TheoryProof::new(&mut a);
        let nc = ref_core(core, &mut tp, bundle.vm.nat_cases)?;
        let fz = ref_core(core, &mut tp, defs.fact_zero)?;
        let fs = ref_core(core, &mut tp, defs.fact_suc)?;
        let bzr = ref_core(core, &mut tp, binom_zero_r)?;
        let bss = ref_core(core, &mut tp, binom_suc_suc)?;
        let bself = ref_core(core, &mut tp, binom_self)?;
        let sz = ref_core(core, &mut tp, prov.nat_sub_zero)?;
        let sself = ref_core(core, &mut tp, nat_sub_self)?;
        let ssuc = ref_core(core, &mut tp, nat_sub_suc_suc)?;
        let sub_eq_suc = ref_core(core, &mut tp, nat_sub_eq_suc_sub)?;
        let m1l = ref_core(core, &mut tp, nat_mul_one_l)?;
        let m1r = ref_core(core, &mut tp, nat_mul_one_r)?;
        let mc = ref_core(core, &mut tp, num.mul_comm)?;
        let ma = ref_core(core, &mut tp, ring.nat_mul_assoc)?;
        let md = ref_core(core, &mut tp, num.mul_distrib_r)?;
        let as_le = ref_core(core, &mut tp, ring.nat_add_sub_of_le)?;
        let as_r = ref_core(core, &mut tp, prov.nat_add_suc)?;
        let nlt0 = ref_core(core, &mut tp, prov.nat_not_lt_zero)?;
        let lsi = ref_core(core, &mut tp, prov.nat_lt_suc_iff)?;
        let ltu = ref_core(core, &mut tp, ring.nat_lt_unf)?;
        let lol = ref_core(core, &mut tp, prov.nat_le_or_lt)?;
        let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let fact_c = tp.arena_mut().mk_const0(C_P34_FACT);
        let binom_c = tp.arena_mut().mk_const0(C_P34_BINOM);
        let sub_c = tp.arena_mut().mk_const0(C_NAT_SUB);
        let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
        let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);

        // Helper: rewrite goal for k = 0 at any n
        let prove_k0 = |tp: &mut TheoryProof<'_>, n: TermId| {
            let b0 = tp.inst_term(bzr, vec![(0, nat, n)]);
            let sz_n = tp.inst_term(sz, vec![(0, nat, n)]);
            let f_sz = tp.app_eq(fact_c, sz_n);
            let fprod_rw = tp.app2_eq(mul_c, fz, f_sz);
            let fn_tm = mk_p34_fact(tp.arena_mut(), n);
            let m1_fn = tp.inst_term(m1l, vec![(0, nat, fn_tm)]);
            let fprod_eq = tp.trans(fprod_rw, m1_fn);
            let s1 = tp.app2_eq(mul_c, b0, fprod_eq);
            tp.trans(s1, m1_fn)
        };

        let p0 = {
            let h = mk_nat_le(tp.arena_mut(), vk, nz);
            let g = mk_goal(tp.arena_mut(), nz, vk);
            let ah = tp.assume(h);
            let k_eq_0 = tp.arena_mut().mk_eq_typed(nat, vk, nz);
            let br0 = {
                let a0 = tp.assume(k_eq_0);
                let r0 = tp.refl(nz);
                let rw_b = tp.app2_eq(binom_c, r0, a0);
                let rw_f = tp.app_eq(fact_c, a0);
                let rw_sub = tp.app2_eq(sub_c, r0, a0);
                let rw_fs = tp.app_eq(fact_c, rw_sub);
                let rw_p = tp.app2_eq(mul_c, rw_f, rw_fs);
                let rw_l = tp.app2_eq(mul_c, rw_b, rw_p);
                let base0 = prove_k0(&mut tp, nz);
                let eq = tp.trans(rw_l, base0);
                tp.disch(l, k_eq_0, eq)
            };
            let sm = mk_nat_suc(tp.arena_mut(), vm);
            let k_eq_sm = tp.arena_mut().mk_eq_typed(nat, vk, sm);
            let brs = {
                let asm = tp.assume(k_eq_sm);
                let r0 = tp.refl(nz);
                let rw = tp.app2_eq(le_c, asm, r0);
                let sm_le_0 = tp.eq_mp(rw, ah);
                let ltu_i = tp.inst_term(ltu, vec![(0, nat, vm), (1, nat, nz)]);
                let m_lt_0 = tp.eq_mp_rev(ltu_i, sm_le_0);
                let nlt_m = tp.inst_term(nlt0, vec![(0, nat, vm)]);
                let fls = tp.not_elim(l, nlt_m, m_lt_0);
                let gg = tp.false_elim(l, fls, g);
                let d = tp.disch(l, k_eq_sm, gg);
                tp.forall_intro(l, 2, nat, d)
            };
            let nc_i = tp.inst_term(nc, vec![(0, nat, vk), (1, b_ty, g)]);
            let done = tp.mp_many(l, nc_i, &[br0, brs]);
            let dh = tp.disch(l, h, done);
            let all_k = tp.forall_intro(l, 1, nat, dh);
            let bz_p = tp.beta(pred, nz);
            tp.eq_mp_rev(bz_p, all_k)
        };

        let ps = {
            let pn = tp.arena_mut().mk_app(pred, vn);
            let apn = tp.assume(pn);
            let bvn = tp.beta(pred, vn);
            let ih = tp.eq_mp(bvn, apn);
            let sn = mk_nat_suc(tp.arena_mut(), vn);
            let h = mk_nat_le(tp.arena_mut(), vk, sn);
            let g = mk_goal(tp.arena_mut(), sn, vk);
            let ah = tp.assume(h);
            let k_eq_0 = tp.arena_mut().mk_eq_typed(nat, vk, nz);
            let br0 = {
                let a0 = tp.assume(k_eq_0);
                let rsn = tp.refl(sn);
                let rw_b = tp.app2_eq(binom_c, rsn, a0);
                let rw_f = tp.app_eq(fact_c, a0);
                let rw_sub = tp.app2_eq(sub_c, rsn, a0);
                let rw_fs = tp.app_eq(fact_c, rw_sub);
                let rw_p = tp.app2_eq(mul_c, rw_f, rw_fs);
                let rw_l = tp.app2_eq(mul_c, rw_b, rw_p);
                let base0 = prove_k0(&mut tp, sn);
                let eq = tp.trans(rw_l, base0);
                tp.disch(l, k_eq_0, eq)
            };
            let sm = mk_nat_suc(tp.arena_mut(), vm);
            let k_eq_sm = tp.arena_mut().mk_eq_typed(nat, vk, sm);
            let brs = {
                let asm = tp.assume(k_eq_sm);
                let rsn = tp.refl(sn);
                let rw_le = tp.app2_eq(le_c, asm, rsn);
                let sm_le_sn = tp.eq_mp(rw_le, ah);
                let ltu_i = tp.inst_term(ltu, vec![(0, nat, vm), (1, nat, sn)]);
                let m_lt_sn = tp.eq_mp_rev(ltu_i, sm_le_sn);
                let lsi_i = tp.inst_term(lsi, vec![(0, nat, vm), (1, nat, vn)]);
                let m_le_n = tp.eq_mp(lsi_i, m_lt_sn);

                // First rewrite vk -> sm in lhs of goal
                let rw_b = tp.app2_eq(binom_c, rsn, asm);
                let rw_f = tp.app_eq(fact_c, asm);
                let rw_sub = tp.app2_eq(sub_c, rsn, asm);
                let rw_fs = tp.app_eq(fact_c, rw_sub);
                let rw_p = tp.app2_eq(mul_c, rw_f, rw_fs);
                let rw_l = tp.app2_eq(mul_c, rw_b, rw_p);
                let g_sm = mk_goal(tp.arena_mut(), sn, sm);

                // Case split: n <= m (so m = n, sm = sn) vs m < n (so sm <= n)!
                let or_nm = tp.inst_term(lol, vec![(0, nat, vn), (1, nat, vm)]);
                let n_le_m = mk_nat_le(tp.arena_mut(), vn, vm);
                let m_lt_n = mk_nat_lt(tp.arena_mut(), vm, vn);

                let br_eq = {
                    let anle = tp.assume(n_le_m);
                    // Wait: we need m = n -> use le_antisym? Let's get it from m <= n and n <= m via `a <= b ==> b <= a ==> a = b`!
                    // Even simpler: prove `m = n` using `nat_add_sub_of_le`? No, check `m_le_n` and `n_le_m`!
                    // Wait: `n - m = 0` when `n <= m`? Easier: split on `sm <= n` vs `n < sm` -> wait, `n < sm` and `m <= n` means `m = n`!
                    // Actually `prov.nat_le_antisym`? Let's check: we can derive `m = n` directly from `nat_add_sub_of_le` or `m < n \/ m = n`!
                    // Wait: let's prove `n <= m ==> m <= n ==> m = n`? No, `prov.nat_add_cancel_l`:
                    // `m + (n - m) = n` and `n + (m - n) = m`, so `m + ((n - m) + (m - n)) = m + 0`, so `(n - m) + (m - n) = 0`, so `n - m = 0`, so `m + 0 = n`, so `m = n`!
                    let as1 = tp.inst_term(as_le, vec![(0, nat, vm), (1, nat, vn)]);
                    let eq1 = tp.mp(l, as1, m_le_n);
                    let as2 = tp.inst_term(as_le, vec![(0, nat, vn), (1, nat, vm)]);
                    let eq2 = tp.mp(l, as2, anle);
                    let nmm = mk_nat_sub(tp.arena_mut(), vn, vm);
                    let mmn = mk_nat_sub(tp.arena_mut(), vm, vn);
                    let aa_r = ref_core(core, &mut tp, prov.nat_add_assoc)?;
                    let acl_r = ref_core(core, &mut tp, prov.nat_add_cancel_l)?;
                    let azr_r = ref_core(core, &mut tp, prov.nat_add_zero_r)?;
                    let az_r = ref_core(core, &mut tp, prov.nat_add_zero)?;
                    let r_mmn = tp.refl(mmn);
                    let s1 = tp.app2_eq(add_c, eq1, r_mmn);
                    let s2 = tp.trans(s1, eq2);
                    let aa_i = tp.inst_term(aa_r, vec![(0, nat, vm), (1, nat, nmm), (2, nat, mmn)]);
                    let aa_s = tp.sym(aa_i);
                    let azr_m = tp.inst_term(azr_r, vec![(0, nat, vm)]);
                    let azr_m_s = tp.sym(azr_m);
                    let eq_m0 = tp.trans_chain(&[aa_s, s2, azr_m_s]);
                    let dsum = mk_nat_add(tp.arena_mut(), nmm, mmn);
                    let acl_i = tp.inst_term(acl_r, vec![(0, nat, vm), (1, nat, dsum), (2, nat, nz)]);
                    let dsum_0 = tp.mp(l, acl_i, eq_m0);
                    // From nmm + mmn = 0, deduce nmm = 0 via nat_cases on nmm!
                    let nmm_eq_0 = {
                        let g0_z = tp.arena_mut().mk_eq_typed(nat, nmm, nz);
                        let vd = tp.arena_mut().mk_fvar(30, nat);
                        let b0_a = tp.assume(g0_z);
                        let b0 = tp.disch(l, g0_z, b0_a);
                        let sd = mk_nat_suc(tp.arena_mut(), vd);
                        let nmm_sd = tp.arena_mut().mk_eq_typed(nat, nmm, sd);
                        let bs_d = {
                            let asd = tp.assume(nmm_sd);
                            let rw_s = tp.app2_eq(add_c, asd, r_mmn);
                            let as_d = tp.inst_term(as_r, vec![(0, nat, vd), (1, nat, mmn)]);
                            let as_d_s = tp.sym(as_d);
                            let rw_s_s = tp.sym(rw_s);
                            let sd_0 = tp.trans_chain(&[as_d_s, rw_s_s, dsum_0]);
                            let d_mmn = mk_nat_add(tp.arena_mut(), vd, mmn);
                            let neq = nat_suc_neq_zero_step(&mut tp, nl, d_mmn);
                            let fls = tp.not_elim(l, neq, sd_0);
                            let gg = tp.false_elim(l, fls, g0_z);
                            let dd = tp.disch(l, nmm_sd, gg);
                            tp.forall_intro(l, 30, nat, dd)
                        };
                        let nci = tp.inst_term(nc, vec![(0, nat, nmm), (1, b_ty, g0_z)]);
                        tp.mp_many(l, nci, &[b0, bs_d])
                    };
                    let r_vm = tp.refl(vm);
                    let azr_m_s2 = tp.sym(azr_m);
                    let nmm_0_s = tp.sym(nmm_eq_0);
                    let a_nmm = tp.app2_eq(add_c, r_vm, nmm_0_s);
                    let m_eq_n = tp.trans_chain(&[azr_m_s2, a_nmm, eq1]);
                    let sm_eq_sn = tp.app_eq(suc_c, m_eq_n);
                    let _ = az_r;

                    let b_rw = tp.app2_eq(binom_c, rsn, sm_eq_sn);
                    let bself_sn = tp.inst_term(bself, vec![(0, nat, sn)]);
                    let b_1 = tp.trans(b_rw, bself_sn);
                    let f_rw = tp.app_eq(fact_c, sm_eq_sn);
                    let sub_rw = tp.app2_eq(sub_c, rsn, sm_eq_sn);
                    let sself_sn = tp.inst_term(sself, vec![(0, nat, sn)]);
                    let sub_0 = tp.trans(sub_rw, sself_sn);
                    let f_sub0 = tp.app_eq(fact_c, sub_0);
                    let f_sub = tp.trans(f_sub0, fz);
                    let fsn = mk_p34_fact(tp.arena_mut(), sn);
                    let p_rw = tp.app2_eq(mul_c, f_rw, f_sub);
                    let m1r_fsn = tp.inst_term(m1r, vec![(0, nat, fsn)]);
                    let p_fsn = tp.trans(p_rw, m1r_fsn);
                    let l_rw = tp.app2_eq(mul_c, b_1, p_fsn);
                    let m1l_fsn = tp.inst_term(m1l, vec![(0, nat, fsn)]);
                    let fin = tp.trans(l_rw, m1l_fsn);
                    tp.disch(l, n_le_m, fin)
                };

                let br_lt = {
                    let amlt = tp.assume(m_lt_n);
                    let ltu_mn = tp.inst_term(ltu, vec![(0, nat, vm), (1, nat, vn)]);
                    let sm_le_n = tp.eq_mp(ltu_mn, amlt);
                    let ih_m_imp = tp.forall_elim(l, ih, vm);
                    let ih_m = tp.mp(l, ih_m_imp, m_le_n);
                    let ih_sm_imp = tp.forall_elim(l, ih, sm);
                    let ih_sm = tp.mp(l, ih_sm_imp, sm_le_n);

                    // LHS = C(SUC n, SUC m) * (fact (SUC m) * fact (SUC n - SUC m))
                    let bss_i = tp.inst_term(bss, vec![(0, nat, vn), (1, nat, vm)]);
                    let ssuc_i = tp.inst_term(ssuc, vec![(0, nat, vn), (1, nat, vm)]);
                    let f_ssuc = tp.app_eq(fact_c, ssuc_i);
                    let f_sm = mk_p34_fact(tp.arena_mut(), sm);
                    let r_fsm = tp.refl(f_sm);
                    let fp_rw = tp.app2_eq(mul_c, r_fsm, f_ssuc);
                    let s1 = tp.app2_eq(mul_c, bss_i, fp_rw);

                    let b_nm = mk_p34_binom(tp.arena_mut(), vn, vm);
                    let b_nsm = mk_p34_binom(tp.arena_mut(), vn, sm);
                    let nmm = mk_nat_sub(tp.arena_mut(), vn, vm);
                    let nmsm = mk_nat_sub(tp.arena_mut(), vn, sm);
                    let f_m = mk_p34_fact(tp.arena_mut(), vm);
                    let f_nmm = mk_p34_fact(tp.arena_mut(), nmm);
                    let f_nmsm = mk_p34_fact(tp.arena_mut(), nmsm);
                    let f_n = mk_p34_fact(tp.arena_mut(), vn);
                    let fp = mk_nat_mul(tp.arena_mut(), f_sm, f_nmm);

                    let s2 = tp.inst_term(md, vec![(0, nat, b_nm), (1, nat, b_nsm), (2, nat, fp)]);

                    // Term 1: b_nm * (fact(SUC m) * fact(n - m)) = SUC m * fact n
                    let term1 = {
                        let fs_m = tp.inst_term(fs, vec![(0, nat, vm)]);
                        let r_fnmm = tp.refl(f_nmm);
                        let p1 = tp.app2_eq(mul_c, fs_m, r_fnmm);
                        let ma1 = tp.inst_term(ma, vec![(0, nat, sm), (1, nat, f_m), (2, nat, f_nmm)]);
                        let p_eq = tp.trans(p1, ma1);
                        let r_bnm = tp.refl(b_nm);
                        let t1 = tp.app2_eq(mul_c, r_bnm, p_eq);
                        let fm_fnmm = mk_nat_mul(tp.arena_mut(), f_m, f_nmm);
                        let ma2_raw = tp.inst_term(ma, vec![(0, nat, b_nm), (1, nat, sm), (2, nat, fm_fnmm)]);
                        let ma2 = tp.sym(ma2_raw);
                        let mc1 = tp.inst_term(mc, vec![(0, nat, b_nm), (1, nat, sm)]);
                        let r_ff = tp.refl(fm_fnmm);
                        let t2 = tp.app2_eq(mul_c, mc1, r_ff);
                        let ma3 = tp.inst_term(ma, vec![(0, nat, sm), (1, nat, b_nm), (2, nat, fm_fnmm)]);
                        let r_sm = tp.refl(sm);
                        let t3 = tp.app2_eq(mul_c, r_sm, ih_m);
                        tp.trans_chain(&[t1, ma2, t2, ma3, t3])
                    };

                    // Term 2: b_nsm * (fact(SUC m) * fact(n - m)) = (n - m) * fact n
                    let term2 = {
                        let sub_s = tp.inst_term(sub_eq_suc, vec![(0, nat, vm), (1, nat, vn)]);
                        let nmm_eq = tp.mp(l, sub_s, amlt);
                        let f_nmm_1 = tp.app_eq(fact_c, nmm_eq);
                        let fs_d = tp.inst_term(fs, vec![(0, nat, nmsm)]);
                        let snmsm = mk_nat_suc(tp.arena_mut(), nmsm);
                        let nmm_sym = tp.sym(nmm_eq);
                        let r_fnmsm = tp.refl(f_nmsm);
                        let f_nmm_2 = tp.app2_eq(mul_c, nmm_sym, r_fnmsm);
                        let f_nmm_eq = tp.trans_chain(&[f_nmm_1, fs_d, f_nmm_2]);
                        let _ = snmsm;
                        let p1 = tp.app2_eq(mul_c, r_fsm, f_nmm_eq);
                        let ma1_raw = tp.inst_term(ma, vec![(0, nat, f_sm), (1, nat, nmm), (2, nat, f_nmsm)]);
                        let ma1 = tp.sym(ma1_raw);
                        let mc1 = tp.inst_term(mc, vec![(0, nat, f_sm), (1, nat, nmm)]);
                        let p2 = tp.app2_eq(mul_c, mc1, r_fnmsm);
                        let ma2 = tp.inst_term(ma, vec![(0, nat, nmm), (1, nat, f_sm), (2, nat, f_nmsm)]);
                        let p_eq = tp.trans_chain(&[p1, ma1, p2, ma2]);

                        let r_bnsm = tp.refl(b_nsm);
                        let t1 = tp.app2_eq(mul_c, r_bnsm, p_eq);
                        let fsm_fnmsm = mk_nat_mul(tp.arena_mut(), f_sm, f_nmsm);
                        let ma3_raw = tp.inst_term(ma, vec![(0, nat, b_nsm), (1, nat, nmm), (2, nat, fsm_fnmsm)]);
                        let ma3 = tp.sym(ma3_raw);
                        let mc2 = tp.inst_term(mc, vec![(0, nat, b_nsm), (1, nat, nmm)]);
                        let r_ff = tp.refl(fsm_fnmsm);
                        let t2 = tp.app2_eq(mul_c, mc2, r_ff);
                        let ma4 = tp.inst_term(ma, vec![(0, nat, nmm), (1, nat, b_nsm), (2, nat, fsm_fnmsm)]);
                        let r_nmm = tp.refl(nmm);
                        let t3 = tp.app2_eq(mul_c, r_nmm, ih_sm);
                        tp.trans_chain(&[t1, ma3, t2, ma4, t3])
                    };

                    // Combine: SUC m * fact n + (n - m) * fact n = (SUC m + (n - m)) * fact n = SUC n * fact n = fact (SUC n)
                    let s3 = tp.app2_eq(add_c, term1, term2);
                    let md_rev_raw = tp.inst_term(md, vec![(0, nat, sm), (1, nat, nmm), (2, nat, f_n)]);
                    let md_rev = tp.sym(md_rev_raw);
                    let as_sm = tp.inst_term(as_r, vec![(0, nat, vm), (1, nat, nmm)]);
                    let as_i = tp.inst_term(as_le, vec![(0, nat, vm), (1, nat, vn)]);
                    let m_nmm_eq_n = tp.mp(l, as_i, m_le_n);
                    let s_eq_sn = tp.app_eq(suc_c, m_nmm_eq_n);
                    let sum_eq_sn = tp.trans(as_sm, s_eq_sn);
                    let r_fn = tp.refl(f_n);
                    let s4 = tp.app2_eq(mul_c, sum_eq_sn, r_fn);
                    let fs_n_raw = tp.inst_term(fs, vec![(0, nat, vn)]);
                    let fs_n_s = tp.sym(fs_n_raw);
                    let fin = tp.trans_chain(&[s1, s2, s3, md_rev, s4, fs_n_s]);
                    tp.disch(l, m_lt_n, fin)
                };

                let _ = g_sm;
                let res_sm = tp.or_elim(l, or_nm, br_eq, br_lt);
                let eq = tp.trans(rw_l, res_sm);
                let d = tp.disch(l, k_eq_sm, eq);
                tp.forall_intro(l, 2, nat, d)
            };
            let nc_i = tp.inst_term(nc, vec![(0, nat, vk), (1, b_ty, g)]);
            let done = tp.mp_many(l, nc_i, &[br0, brs]);
            let dh = tp.disch(l, h, done);
            let all_k = tp.forall_intro(l, 1, nat, dh);
            let bsn = tp.beta(pred, sn);
            let psn = tp.eq_mp_rev(bsn, all_k);
            let dp = tp.disch(l, pn, psn);
            tp.forall_intro(l, 0, nat, dp)
        };
        let all_n = nat_induction_step(&mut tp, nl, pred, p0, ps);
        let pn = tp.forall_elim(l, all_n, vn);
        let _ = tp.forall_elim(l, pn, vk);
        admit_tp(core, &tp, "p34_fact_binom_id")?
    };

    // Ring closure introduction theorems: ring_var, ring_lit, ring_add, ring_sub, ring_mul
    let admit_ring_intro = |core: &mut Core, idx: usize, label: &str| -> Result<Hash, String> {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let n_to_n = a.ty_fun(nat, nat);
        let pred_ty = a.ty_fun(n_to_n, b);
        let vp = a.mk_fvar(1, pred_ty);
        let vc = a.mk_fvar(10, nat);
        let vf = a.mk_fvar(11, n_to_n);
        let vg = a.mk_fvar(12, n_to_n);
        let hyp = mk_ring_closure_hyp(&mut a, vp);
        let c_var = a.mk_const0(C_P34_VAR);
        let c_lit = a.mk_const0(C_P34_LIT);
        let c_add = a.mk_const0(C_P34_ADD);
        let c_sub = a.mk_const0(C_P34_SUB);
        let c_mul = a.mk_const0(C_P34_MUL);
        let mut tp = TheoryProof::new(&mut a);
        let u = ref_core(core, &mut tp, defs.is_ring_fn_unf)?;
        let a_hyp = tp.assume(hyp);
        let c_var_h = tp.conj_l(l, a_hyp);
        let r1 = tp.conj_r(l, a_hyp);
        let c_lit_h = tp.conj_l(l, r1);
        let r2 = tp.conj_r(l, r1);
        let c_add_h = tp.conj_l(l, r2);
        let r3 = tp.conj_r(l, r2);
        let c_sub_h = tp.conj_l(l, r3);
        let c_mul_h = tp.conj_r(l, r3);
        match idx {
            0 => {
                let d = tp.disch(l, hyp, c_var_h);
                let all_p = tp.forall_intro(l, 1, pred_ty, d);
                let u_i = tp.inst_term(u, vec![(0, n_to_n, c_var)]);
                let _ = tp.eq_mp_rev(u_i, all_p);
            }
            1 => {
                let lit_c = tp.arena_mut().mk_app(c_lit, vc);
                let fe = tp.forall_elim(l, c_lit_h, vc);
                let d = tp.disch(l, hyp, fe);
                let all_p = tp.forall_intro(l, 1, pred_ty, d);
                let u_i = tp.inst_term(u, vec![(0, n_to_n, lit_c)]);
                let res = tp.eq_mp_rev(u_i, all_p);
                let _ = tp.forall_intro(l, 10, nat, res);
            }
            2..=4 => {
                let (c_op, op_h) = match idx {
                    2 => (c_add, c_add_h),
                    3 => (c_sub, c_sub_h),
                    _ => (c_mul, c_mul_h),
                };
                let op_fg = mk_app2(tp.arena_mut(), c_op, vf, vg);
                let h_rf = mk_p34_is_ring_fn(tp.arena_mut(), vf);
                let h_rg = mk_p34_is_ring_fn(tp.arena_mut(), vg);
                let u_f = tp.inst_term(u, vec![(0, n_to_n, vf)]);
                let u_g = tp.inst_term(u, vec![(0, n_to_n, vg)]);
                let a_rf = tp.assume(h_rf);
                let a_rg = tp.assume(h_rg);
                let pf_all = tp.eq_mp(u_f, a_rf);
                let pg_all = tp.eq_mp(u_g, a_rg);
                let pf_imp = tp.forall_elim(l, pf_all, vp);
                let pg_imp = tp.forall_elim(l, pg_all, vp);
                let pf = tp.mp(l, pf_imp, a_hyp);
                let pg = tp.mp(l, pg_imp, a_hyp);
                let fe1 = tp.forall_elim(l, op_h, vf);
                let fe2 = tp.forall_elim(l, fe1, vg);
                let pop = tp.mp_many(l, fe2, &[pf, pg]);
                let d = tp.disch(l, hyp, pop);
                let all_p = tp.forall_intro(l, 1, pred_ty, d);
                let u_op = tp.inst_term(u, vec![(0, n_to_n, op_fg)]);
                let r_op = tp.eq_mp_rev(u_op, all_p);
                let dm = tp.disch_many(l, &[h_rf, h_rg], r_op);
                let fg1 = tp.forall_intro(l, 12, n_to_n, dm);
                let _ = tp.forall_intro(l, 11, n_to_n, fg1);
            }
            _ => {}
        }
        admit_tp(core, &tp, label)
    };
    let ring_var = admit_ring_intro(core, 0, "p34_ring_var")?;
    let ring_lit = admit_ring_intro(core, 1, "p34_ring_lit")?;
    let ring_add = admit_ring_intro(core, 2, "p34_ring_add")?;
    let ring_sub = admit_ring_intro(core, 3, "p34_ring_sub")?;
    let ring_mul = admit_ring_intro(core, 4, "p34_ring_mul")?;

    // Finite-difference & sum helpers for `good_*` and `H_bv32_poly34_sep`
    let (ring_fn_imp_good, h_bv32_poly34_sep) = admit_p34_diff_and_sep(
        core,
        bundle,
        &defs,
        &mod32,
        &ring,
        fact_binom_id,
        nat_sub_self,
        nat_sub_suc_suc,
        nat_sub_eq_suc_sub,
        binom_zero_r,
        binom_suc_suc,
        binom_self,
        nat_mul_one_l,
        ring_sub,
    )?;

    Ok(Poly34Theory {
        defs,
        mod32,
        ring,
        fact_binom_id,
        ring_fn_imp_good,
        ring_var,
        ring_lit,
        ring_add,
        ring_sub,
        ring_mul,
        h_bv32_poly34_sep,
    })
}

/// Proves `diffn` linearity, discrete Leibniz, `good_*`, `ring_fn_imp_good`,
/// `zero_of_diffn_zero_and_probes`, and `H_bv32_poly34_sep` in `0x07` HOL-W!
#[allow(clippy::too_many_arguments)]
fn admit_p34_diff_and_sep(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    defs: &Poly34Defs,
    m: &Poly34Mod32Lemmas,
    r: &Poly34RingLemmas,
    fact_binom_id: Hash,
    nat_sub_self: Hash,
    nat_sub_suc_suc: Hash,
    nat_sub_eq_suc_sub: Hash,
    binom_zero_r: Hash,
    binom_suc_suc: Hash,
    binom_self: Hash,
    nat_mul_one_l: Hash,
    ring_sub: Hash,
) -> Result<(Hash, Hash), String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;

    // 1. diffn_shift: `⊢ C_P34_DIFFN (SUC k) f x = C_P34_DIFFN k (C_P34_DIFF1 f) x`
    let diffn_shift = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let n_to_n = a.ty_fun(nat, nat);
        let vk = a.mk_fvar(0, nat);
        let vf = a.mk_fvar(1, n_to_n);
        let vx = a.mk_fvar(2, nat);
        let nz = mk_nat_zero(&mut a);
        let c_d1 = a.mk_const0(C_P34_DIFF1);
        let d1f = a.mk_app(c_d1, vf);
        let sk = mk_nat_suc(&mut a, vk);
        let lhs0 = mk_p34_diffn(&mut a, sk, vf, vx);
        let rhs0 = mk_p34_diffn(&mut a, vk, d1f, vx);
        let eq0 = a.mk_eq_typed(nat, lhs0, rhs0);
        let all_x0 = mk_c_forall(&mut a, 2, nat, eq0);
        let pred = mk_lam(&mut a, 0, nat, all_x0);

        let mut tp = TheoryProof::new(&mut a);
        let dz = ref_core(core, &mut tp, defs.diffn_zero)?;
        let ds = ref_core(core, &mut tp, defs.diffn_suc)?;
        let d1u = ref_core(core, &mut tp, defs.diff1_unf)?;
        let sub32_c = tp.arena_mut().mk_const0(C_P34_SUB32);

        let p0 = {
            let ds0 = tp.inst_term(ds, vec![(0, nat, nz), (1, n_to_n, vf)]);
            let rx = tp.refl(vx);
            let s1 = tp.mk_comb(ds0, rx);
            let dzf = tp.inst_term(dz, vec![(0, n_to_n, vf)]);
            let d1_dzf = tp.app_eq(c_d1, dzf);
            let s2 = tp.mk_comb(d1_dzf, rx);
            let dz_d1 = tp.inst_term(dz, vec![(0, n_to_n, d1f)]);
            let s3_raw = tp.mk_comb(dz_d1, rx);
            let s3 = tp.sym(s3_raw);
            let eq = tp.trans_chain(&[s1, s2, s3]);
            let all_x = tp.forall_intro(l, 2, nat, eq);
            let bz = tp.beta(pred, nz);
            tp.eq_mp_rev(bz, all_x)
        };
        let ps = {
            let pk = tp.arena_mut().mk_app(pred, vk);
            let apk = tp.assume(pk);
            let bvk = tp.beta(pred, vk);
            let ih = tp.eq_mp(bvk, apk);
            let ssk = mk_nat_suc(tp.arena_mut(), sk);
            let rx = tp.refl(vx);
            let sx = mk_nat_suc(tp.arena_mut(), vx);
            let ds_l = tp.inst_term(ds, vec![(0, nat, sk), (1, n_to_n, vf)]);
            let s1 = tp.mk_comb(ds_l, rx);
            let c_dn = tp.arena_mut().mk_const0(C_P34_DIFFN);
            let dn_sk_f = mk_app2(tp.arena_mut(), c_dn, sk, vf);
            let u_l = tp.inst_term(d1u, vec![(0, n_to_n, dn_sk_f), (1, nat, vx)]);
            let ih_sx = tp.forall_elim(l, ih, sx);
            let ih_x = tp.forall_elim(l, ih, vx);
            let s2 = tp.app2_eq(sub32_c, ih_sx, ih_x);
            let dn_k_d1f = mk_app2(tp.arena_mut(), c_dn, vk, d1f);
            let u_r_raw = tp.inst_term(d1u, vec![(0, n_to_n, dn_k_d1f), (1, nat, vx)]);
            let u_r = tp.sym(u_r_raw);
            let ds_r_raw = tp.inst_term(ds, vec![(0, nat, vk), (1, n_to_n, d1f)]);
            let ds_r_c = tp.mk_comb(ds_r_raw, rx);
            let ds_r = tp.sym(ds_r_c);
            let eq = tp.trans_chain(&[s1, u_l, s2, u_r, ds_r]);
            let _ = ssk;
            let all_x = tp.forall_intro(l, 2, nat, eq);
            let bsk = tp.beta(pred, sk);
            let psk = tp.eq_mp_rev(bsk, all_x);
            let dp = tp.disch(l, pk, psk);
            tp.forall_intro(l, 0, nat, dp)
        };
        let all_k = nat_induction_step(&mut tp, nl, pred, p0, ps);
        let pk = tp.forall_elim(l, all_k, vk);
        let _ = tp.forall_elim(l, pk, vx);
        admit_tp(core, &tp, "p34_diffn_shift")?
    };

    // 2. diffn_mod32_strip: `⊢ C_P34_MOD32 (C_P34_DIFFN (SUC k) f x) = C_P34_DIFFN (SUC k) f x`
    let diffn_suc_mod32 = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let n_to_n = a.ty_fun(nat, nat);
        let vk = a.mk_fvar(0, nat);
        let vf = a.mk_fvar(1, n_to_n);
        let vx = a.mk_fvar(2, nat);
        let mut tp = TheoryProof::new(&mut a);
        let ds = ref_core(core, &mut tp, defs.diffn_suc)?;
        let d1u = ref_core(core, &mut tp, defs.diff1_unf)?;
        let u_sub = ref_core(core, &mut tp, defs.sub32_unf)?;
        let u_add = ref_core(core, &mut tp, defs.add32_unf)?;
        let mm = ref_core(core, &mut tp, m.mod32_mod32)?;
        let mod32_c = tp.arena_mut().mk_const0(C_P34_MOD32);
        let c_dn = tp.arena_mut().mk_const0(C_P34_DIFFN);
        let dn_k = mk_app2(tp.arena_mut(), c_dn, vk, vf);
        let ds_i = tp.inst_term(ds, vec![(0, nat, vk), (1, n_to_n, vf)]);
        let rx = tp.refl(vx);
        let s1 = tp.mk_comb(ds_i, rx);
        let u1 = tp.inst_term(d1u, vec![(0, n_to_n, dn_k), (1, nat, vx)]);
        let d_eq = tp.trans(s1, u1);
        let sx = mk_nat_suc(tp.arena_mut(), vx);
        let a_tm = tp.arena_mut().mk_app(dn_k, sx);
        let b_tm = tp.arena_mut().mk_app(dn_k, vx);
        let us = tp.inst_term(u_sub, vec![(0, nat, a_tm), (1, nat, b_tm)]);
        let nb = mk_p34_neg32(tp.arena_mut(), b_tm);
        let ua = tp.inst_term(u_add, vec![(0, nat, a_tm), (1, nat, nb)]);
        let sum_t = mk_nat_add(tp.arena_mut(), a_tm, nb);
        let mm_i = tp.inst_term(mm, vec![(0, nat, sum_t)]);
        let m1 = tp.app_eq(mod32_c, d_eq);
        let m2 = tp.app_eq(mod32_c, us);
        let m3 = tp.app_eq(mod32_c, ua);
        let ua_s = tp.sym(ua);
        let us_s = tp.sym(us);
        let d_eq_s = tp.sym(d_eq);
        let _ = tp.trans_chain(&[m1, m2, m3, mm_i, ua_s, us_s, d_eq_s]);
        admit_tp(core, &tp, "p34_diffn_suc_mod32")?
    };

    // 3. zero_of_diffn_zero_and_probes:
    // `⊢ (∀x. C_P34_MOD32 (C_P34_DIFFN m f x) = 0) ==> (∀k. k < m ==> C_P34_MOD32 (f k) = 0) ==> ∀x. C_P34_MOD32 (f x) = 0`
    let zero_of_diffn_zero_and_probes = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let n_to_n = a.ty_fun(nat, nat);
        let vm = a.mk_fvar(0, nat);
        let vf = a.mk_fvar(1, n_to_n);
        let vx = a.mk_fvar(2, nat);
        let vk = a.mk_fvar(3, nat);
        let nz = mk_nat_zero(&mut a);
        let mk_stmt = |a: &mut HolArena, mm_tm: TermId| {
            let dm = mk_p34_diffn(a, mm_tm, vf, vx);
            let m_dm = mk_p34_mod32(a, dm);
            let eq_dm = a.mk_eq_typed(nat, m_dm, nz);
            let h1 = mk_c_forall(a, 2, nat, eq_dm);
            let k_lt = mk_nat_lt(a, vk, mm_tm);
            let fk = a.mk_app(vf, vk);
            let m_fk = mk_p34_mod32(a, fk);
            let eq_fk = a.mk_eq_typed(nat, m_fk, nz);
            let imp_k = mk_c_imp(a, k_lt, eq_fk);
            let h2 = mk_c_forall(a, 3, nat, imp_k);
            let fx = a.mk_app(vf, vx);
            let m_fx = mk_p34_mod32(a, fx);
            let eq_fx = a.mk_eq_typed(nat, m_fx, nz);
            let concl = mk_c_forall(a, 2, nat, eq_fx);
            let i2 = mk_c_imp(a, h2, concl);
            let i1 = mk_c_imp(a, h1, i2);
            mk_c_forall(a, 1, n_to_n, i1)
        };
        let s0 = mk_stmt(&mut a, vm);
        let pred = mk_lam(&mut a, 0, nat, s0);

        let mut tp = TheoryProof::new(&mut a);
        let dz = ref_core(core, &mut tp, defs.diffn_zero)?;
        let dsh = ref_core(core, &mut tp, diffn_shift)?;
        let d1u = ref_core(core, &mut tp, defs.diff1_unf)?;
        let sub_imp = ref_core(core, &mut tp, r.sub32_eq_zero_imp)?;
        let sub_of = ref_core(core, &mut tp, r.sub32_eq_zero_of_eq)?;
        let m0 = ref_core(core, &mut tp, r.mod32_zero)?;
        let lsi = ref_core(core, &mut tp, prov.nat_lt_suc_iff)?;
        let ltu = ref_core(core, &mut tp, r.nat_lt_unf)?;
        let lz = ref_core(core, &mut tp, prov.nat_le_zero)?;
        let lsr = ref_core(core, &mut tp, prov.nat_le_suc_r)?;
        let lt_le = ref_core(core, &mut tp, prov.nat_lt_le_trans)?;
        let le_refl = ref_core(core, &mut tp, prov.nat_le_refl)?;
        let mod32_c = tp.arena_mut().mk_const0(C_P34_MOD32);
        let c_d1 = tp.arena_mut().mk_const0(C_P34_DIFF1);

        let p0 = {
            let dm = mk_p34_diffn(tp.arena_mut(), nz, vf, vx);
            let m_dm = mk_p34_mod32(tp.arena_mut(), dm);
            let eq_dm = tp.arena_mut().mk_eq_typed(nat, m_dm, nz);
            let h1 = mk_c_forall(tp.arena_mut(), 2, nat, eq_dm);
            let k_lt = mk_nat_lt(tp.arena_mut(), vk, nz);
            let fk = tp.arena_mut().mk_app(vf, vk);
            let m_fk = mk_p34_mod32(tp.arena_mut(), fk);
            let eq_fk = tp.arena_mut().mk_eq_typed(nat, m_fk, nz);
            let imp_k = mk_c_imp(tp.arena_mut(), k_lt, eq_fk);
            let h2 = mk_c_forall(tp.arena_mut(), 3, nat, imp_k);
            let a1 = tp.assume(h1);
            let e_x = tp.forall_elim(l, a1, vx);
            let dz_f = tp.inst_term(dz, vec![(0, n_to_n, vf)]);
            let rx = tp.refl(vx);
            let dz_fx = tp.mk_comb(dz_f, rx);
            let rw = tp.app_eq(mod32_c, dz_fx);
            let rw_s = tp.sym(rw);
            let eq = tp.trans(rw_s, e_x);
            let all_x = tp.forall_intro(l, 2, nat, eq);
            let d = tp.disch_many(l, &[h1, h2], all_x);
            let all_f = tp.forall_intro(l, 1, n_to_n, d);
            let bz = tp.beta(pred, nz);
            tp.eq_mp_rev(bz, all_f)
        };
        let ps = {
            let pm = tp.arena_mut().mk_app(pred, vm);
            let apm = tp.assume(pm);
            let bvm = tp.beta(pred, vm);
            let ih = tp.eq_mp(bvm, apm);
            let sm = mk_nat_suc(tp.arena_mut(), vm);
            let dm = mk_p34_diffn(tp.arena_mut(), sm, vf, vx);
            let m_dm = mk_p34_mod32(tp.arena_mut(), dm);
            let eq_dm = tp.arena_mut().mk_eq_typed(nat, m_dm, nz);
            let h1 = mk_c_forall(tp.arena_mut(), 2, nat, eq_dm);
            let k_lt = mk_nat_lt(tp.arena_mut(), vk, sm);
            let fk = tp.arena_mut().mk_app(vf, vk);
            let m_fk = mk_p34_mod32(tp.arena_mut(), fk);
            let eq_fk = tp.arena_mut().mk_eq_typed(nat, m_fk, nz);
            let imp_k = mk_c_imp(tp.arena_mut(), k_lt, eq_fk);
            let h2 = mk_c_forall(tp.arena_mut(), 3, nat, imp_k);
            let a1 = tp.assume(h1);
            let a2 = tp.assume(h2);

            let d1f = tp.arena_mut().mk_app(c_d1, vf);
            // 1. ∀x. mod32 (diffn m (diff1 f) x) = 0
            let h1_d1 = {
                let e_x = tp.forall_elim(l, a1, vx);
                let sh_i = tp.inst_term(dsh, vec![(0, nat, vm), (1, n_to_n, vf), (2, nat, vx)]);
                let rw = tp.app_eq(mod32_c, sh_i);
                let rw_s = tp.sym(rw);
                let eq = tp.trans(rw_s, e_x);
                tp.forall_intro(l, 2, nat, eq)
            };
            // 2. ∀k < m. mod32 (diff1 f k) = 0
            let h2_d1 = {
                let h_km = mk_nat_lt(tp.arena_mut(), vk, vm);
                let a_km = tp.assume(h_km);
                let m_le_m = tp.inst_term(le_refl, vec![(0, nat, vm)]);
                let lsr_i = tp.inst_term(lsr, vec![(0, nat, vm), (1, nat, vm)]);
                let m_le_sm = tp.mp(l, lsr_i, m_le_m);
                let ltl_i = tp.inst_term(lt_le, vec![(0, nat, vk), (1, nat, vm), (2, nat, sm)]);
                let k_lt_sm = tp.mp_many(l, ltl_i, &[a_km, m_le_sm]);
                let ltu_i = tp.inst_term(ltu, vec![(0, nat, vk), (1, nat, vm)]);
                let sk_le_m = tp.eq_mp(ltu_i, a_km);
                let sk = mk_nat_suc(tp.arena_mut(), vk);
                let lsi_i = tp.inst_term(lsi, vec![(0, nat, sk), (1, nat, vm)]);
                let sk_lt_sm = tp.eq_mp_rev(lsi_i, sk_le_m);

                let fk0_imp = tp.forall_elim(l, a2, vk);
                let fk0 = tp.mp(l, fk0_imp, k_lt_sm);
                let fsk0_imp = tp.forall_elim(l, a2, sk);
                let fsk0 = tp.mp(l, fsk0_imp, sk_lt_sm);
                let fk0_s = tp.sym(fk0);
                let eq_f = tp.trans(fsk0, fk0_s);
                let fsk = tp.arena_mut().mk_app(vf, sk);
                let sub_of_i = tp.inst_term(sub_of, vec![(0, nat, fsk), (1, nat, fk)]);
                let sub0 = tp.mp(l, sub_of_i, eq_f);
                let u_d1 = tp.inst_term(d1u, vec![(0, n_to_n, vf), (1, nat, vk)]);
                let d1_0 = tp.trans(u_d1, sub0);
                let m_d1 = tp.app_eq(mod32_c, d1_0);
                let eq = tp.trans(m_d1, m0);
                let d = tp.disch(l, h_km, eq);
                tp.forall_intro(l, 3, nat, d)
            };
            // 3. By IH on d1f: ∀x. mod32 (diff1 f x) = 0
            let ih_f = tp.forall_elim(l, ih, d1f);
            let all_d1_0 = tp.mp_many(l, ih_f, &[h1_d1, h2_d1]);

            // 4. Induction on x: mod32 (f x) = 0!
            let fx = tp.arena_mut().mk_app(vf, vx);
            let m_fx = mk_p34_mod32(tp.arena_mut(), fx);
            let eq_fx = tp.arena_mut().mk_eq_typed(nat, m_fx, nz);
            let pred_x = mk_lam(tp.arena_mut(), 2, nat, eq_fx);
            let px0 = {
                let lz_m = tp.inst_term(lz, vec![(0, nat, vm)]);
                let lsi_0 = tp.inst_term(lsi, vec![(0, nat, nz), (1, nat, vm)]);
                let z_lt_sm = tp.eq_mp_rev(lsi_0, lz_m);
                let f0_imp = tp.forall_elim(l, a2, nz);
                let f0 = tp.mp(l, f0_imp, z_lt_sm);
                let bz = tp.beta(pred_x, nz);
                tp.eq_mp_rev(bz, f0)
            };
            let pxs = {
                let px_app = tp.arena_mut().mk_app(pred_x, vx);
                let apx = tp.assume(px_app);
                let bvx = tp.beta(pred_x, vx);
                let ih_x = tp.eq_mp(bvx, apx);
                let sx = mk_nat_suc(tp.arena_mut(), vx);
                let d1_x = tp.forall_elim(l, all_d1_0, vx);
                // mod32 (diff1 f x) = diff1 f x = sub32 (f (SUC x)) (f x)
                let u_d1 = tp.inst_term(d1u, vec![(0, n_to_n, vf), (1, nat, vx)]);
                let fsx = tp.arena_mut().mk_app(vf, sx);
                let u_sub = ref_core(core, &mut tp, defs.sub32_unf)?;
                let u_add = ref_core(core, &mut tp, defs.add32_unf)?;
                let mm_r = ref_core(core, &mut tp, m.mod32_mod32)?;
                let us = tp.inst_term(u_sub, vec![(0, nat, fsx), (1, nat, fx)]);
                let nfx = mk_p34_neg32(tp.arena_mut(), fx);
                let ua = tp.inst_term(u_add, vec![(0, nat, fsx), (1, nat, nfx)]);
                let sum_t = mk_nat_add(tp.arena_mut(), fsx, nfx);
                let mm_i = tp.inst_term(mm_r, vec![(0, nat, sum_t)]);
                let m1 = tp.app_eq(mod32_c, u_d1);
                let m2 = tp.app_eq(mod32_c, us);
                let m3 = tp.app_eq(mod32_c, ua);
                let ua_s = tp.sym(ua);
                let us_s = tp.sym(us);
                let strip = tp.trans_chain(&[m1, m2, m3, mm_i, ua_s, us_s]);
                let strip_s = tp.sym(strip);
                let sub0 = tp.trans(strip_s, d1_x);
                let si = tp.inst_term(sub_imp, vec![(0, nat, fsx), (1, nat, fx)]);
                let fsx_eq_fx = tp.mp(l, si, sub0);
                let fsx_0 = tp.trans(fsx_eq_fx, ih_x);
                let bsx = tp.beta(pred_x, sx);
                let psx = tp.eq_mp_rev(bsx, fsx_0);
                let dpx = tp.disch(l, px_app, psx);
                tp.forall_intro(l, 2, nat, dpx)
            };
            let all_x = nat_induction_step(&mut tp, nl, pred_x, px0, pxs);
            let dm_s = tp.disch_many(l, &[h1, h2], all_x);
            let all_f = tp.forall_intro(l, 1, n_to_n, dm_s);
            let bsm = tp.beta(pred, sm);
            let psm = tp.eq_mp_rev(bsm, all_f);
            let dp = tp.disch(l, pm, psm);
            tp.forall_intro(l, 0, nat, dp)
        };
        let all_m = nat_induction_step(&mut tp, nl, pred, p0, ps);
        let pm = tp.forall_elim(l, all_m, vm);
        let _ = tp.forall_elim(l, pm, vf);
        admit_tp(core, &tp, "p34_zero_of_diffn_zero_and_probes")?
    };

    // 4. diffn_add, diffn_sub, and good_var / good_lit / good_add / good_sub / good_mul
    // Helper: `diffn_const_zero`: `⊢ (∀x. C_P34_MOD32 (f (SUC x)) = C_P34_MOD32 (f x)) ==> C_P34_MOD32 (C_P34_DIFFN (SUC k) f x) = 0`
    let diffn_const_zero = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let n_to_n = a.ty_fun(nat, nat);
        let vk = a.mk_fvar(0, nat);
        let vf = a.mk_fvar(1, n_to_n);
        let vx = a.mk_fvar(2, nat);
        let nz = mk_nat_zero(&mut a);
        let sx = mk_nat_suc(&mut a, vx);
        let fsx_0 = a.mk_app(vf, sx);
        let m_fsx = mk_p34_mod32(&mut a, fsx_0);
        let fx_0 = a.mk_app(vf, vx);
        let m_fx = mk_p34_mod32(&mut a, fx_0);
        let eq_c0 = a.mk_eq_typed(nat, m_fsx, m_fx);
        let h_const = mk_c_forall(&mut a, 2, nat, eq_c0);
        let sk = mk_nat_suc(&mut a, vk);
        let d_sk0 = mk_p34_diffn(&mut a, sk, vf, vx);
        let md_sk0 = mk_p34_mod32(&mut a, d_sk0);
        let g0 = a.mk_eq_typed(nat, md_sk0, nz);
        let all_g0 = mk_c_forall(&mut a, 2, nat, g0);
        let pred = mk_lam(&mut a, 0, nat, all_g0);

        let mut tp = TheoryProof::new(&mut a);
        let dz = ref_core(core, &mut tp, defs.diffn_zero)?;
        let ds = ref_core(core, &mut tp, defs.diffn_suc)?;
        let d1u = ref_core(core, &mut tp, defs.diff1_unf)?;
        let sub_of = ref_core(core, &mut tp, r.sub32_eq_zero_of_eq)?;
        let m0 = ref_core(core, &mut tp, r.mod32_zero)?;
        let mod32_c = tp.arena_mut().mk_const0(C_P34_MOD32);
        let c_d1 = tp.arena_mut().mk_const0(C_P34_DIFF1);
        let c_dn = tp.arena_mut().mk_const0(C_P34_DIFFN);
        let ah = tp.assume(h_const);

        let p0 = {
            let rx = tp.refl(vx);
            let ds0 = tp.inst_term(ds, vec![(0, nat, nz), (1, n_to_n, vf)]);
            let s1 = tp.mk_comb(ds0, rx);
            let dzf = tp.inst_term(dz, vec![(0, n_to_n, vf)]);
            let d1_dzf = tp.app_eq(c_d1, dzf);
            let s2 = tp.mk_comb(d1_dzf, rx);
            let u1 = tp.inst_term(d1u, vec![(0, n_to_n, vf), (1, nat, vx)]);
            let hx = tp.forall_elim(l, ah, vx);
            let fsx = tp.arena_mut().mk_app(vf, sx);
            let fx = tp.arena_mut().mk_app(vf, vx);
            let so = tp.inst_term(sub_of, vec![(0, nat, fsx), (1, nat, fx)]);
            let sub0 = tp.mp(l, so, hx);
            let d0 = tp.trans_chain(&[s1, s2, u1, sub0]);
            let m_d0 = tp.app_eq(mod32_c, d0);
            let eq = tp.trans(m_d0, m0);
            let all_x = tp.forall_intro(l, 2, nat, eq);
            let bz = tp.beta(pred, nz);
            tp.eq_mp_rev(bz, all_x)
        };
        let ps = {
            let pk = tp.arena_mut().mk_app(pred, vk);
            let apk = tp.assume(pk);
            let bvk = tp.beta(pred, vk);
            let ih = tp.eq_mp(bvk, apk);
            let rx = tp.refl(vx);
            let ds_i = tp.inst_term(ds, vec![(0, nat, sk), (1, n_to_n, vf)]);
            let s1 = tp.mk_comb(ds_i, rx);
            let dn_sk = mk_app2(tp.arena_mut(), c_dn, sk, vf);
            let u1 = tp.inst_term(d1u, vec![(0, n_to_n, dn_sk), (1, nat, vx)]);
            let ih_sx = tp.forall_elim(l, ih, sx);
            let ih_x = tp.forall_elim(l, ih, vx);
            let ih_x_s = tp.sym(ih_x);
            let eq_m = tp.trans(ih_sx, ih_x_s);
            let a_t = tp.arena_mut().mk_app(dn_sk, sx);
            let b_t = tp.arena_mut().mk_app(dn_sk, vx);
            let so = tp.inst_term(sub_of, vec![(0, nat, a_t), (1, nat, b_t)]);
            let sub0 = tp.mp(l, so, eq_m);
            let d0 = tp.trans_chain(&[s1, u1, sub0]);
            let m_d0 = tp.app_eq(mod32_c, d0);
            let eq = tp.trans(m_d0, m0);
            let all_x = tp.forall_intro(l, 2, nat, eq);
            let bsk = tp.beta(pred, sk);
            let psk = tp.eq_mp_rev(bsk, all_x);
            let dp = tp.disch(l, pk, psk);
            tp.forall_intro(l, 0, nat, dp)
        };
        let all_k = nat_induction_step(&mut tp, nl, pred, p0, ps);
        let pk = tp.forall_elim(l, all_k, vk);
        let px = tp.forall_elim(l, pk, vx);
        let _ = tp.disch(l, h_const, px);
        admit_tp(core, &tp, "p34_diffn_const_zero")?
    };

    // good_lit: `⊢ ∀c. C_P34_GOOD (C_P34_LIT c)`
    let good_lit = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let b_ty = a.ty_bool();
        let nat = ty_nat(&mut a);
        let n_to_n = a.ty_fun(nat, nat);
        let vc = a.mk_fvar(10, nat);
        let vk = a.mk_fvar(1, nat);
        let vx = a.mk_fvar(2, nat);
        let vq = a.mk_fvar(3, nat);
        let vm = a.mk_fvar(4, nat);
        let nz = mk_nat_zero(&mut a);
        let c_lit = a.mk_const0(C_P34_LIT);
        let lit_c = a.mk_app(c_lit, vc);
        let mut tp = TheoryProof::new(&mut a);
        let nc = ref_core(core, &mut tp, bundle.vm.nat_cases)?;
        let gu = ref_core(core, &mut tp, defs.good_unf)?;
        let lu = ref_core(core, &mut tp, defs.lit_unf)?;
        let dz = ref_core(core, &mut tp, defs.diffn_zero)?;
        let fz = ref_core(core, &mut tp, defs.fact_zero)?;
        let m1l = ref_core(core, &mut tp, r.mul32_one_l)?;
        let mzr = ref_core(core, &mut tp, r.mul32_zero_r)?;
        let dcz = ref_core(core, &mut tp, diffn_const_zero)?;
        let mod32_c = tp.arena_mut().mk_const0(C_P34_MOD32);
        let mul32_c = tp.arena_mut().mk_const0(C_P34_MUL32);
        let eq_c = tp.arena_mut().mk_eq_const(nat);
        let c_dn = tp.arena_mut().mk_const0(C_P34_DIFFN);
        let c_fact = tp.arena_mut().mk_const0(C_P34_FACT);

        let dk = mk_p34_diffn(tp.arena_mut(), vk, lit_c, vx);
        let lhs = mk_p34_mod32(tp.arena_mut(), dk);
        let fk = mk_p34_fact(tp.arena_mut(), vk);
        let rhs_q = mk_p34_mul32(tp.arena_mut(), fk, vq);
        let eq_q = tp.arena_mut().mk_eq_typed(nat, lhs, rhs_q);
        let ex_q = mk_c_exists(tp.arena_mut(), 3, nat, eq_q);
        let lam_q = mk_lam(tp.arena_mut(), 3, nat, eq_q);

        // Case k = 0: witness q = lit_c x
        let k_eq_0 = tp.arena_mut().mk_eq_typed(nat, vk, nz);
        let br0 = {
            let a0 = tp.assume(k_eq_0);
            let r_f = tp.refl(lit_c);
            let rx = tp.refl(vx);
            let dn_rw = tp.app2_eq(c_dn, a0, r_f);
            let dn_c = tp.mk_comb(dn_rw, rx);
            let rw_l = tp.app_eq(mod32_c, dn_c);
            let dz_l = tp.inst_term(dz, vec![(0, n_to_n, lit_c)]);
            let dz_c = tp.mk_comb(dz_l, rx);
            let dz_i = tp.app_eq(mod32_c, dz_c);
            let lx = tp.arena_mut().mk_app(lit_c, vx);
            let rw_f = tp.app_eq(c_fact, a0);
            let fk0 = tp.trans(rw_f, fz);
            let r_lx = tp.refl(lx);
            let rw_r = tp.app2_eq(mul32_c, fk0, r_lx);
            let m1_i = tp.inst_term(m1l, vec![(0, nat, lx)]);
            let rhs_eq = tp.trans(rw_r, m1_i);
            let rhs_eq_s = tp.sym(rhs_eq);
            let eq_fin = tp.trans_chain(&[rw_l, dz_i, rhs_eq_s]);
            let ex = tp.exists_intro(l, nat, lam_q, lx, eq_fin);
            tp.disch(l, k_eq_0, ex)
        };
        // Case k = SUC m: witness q = 0
        let sm = mk_nat_suc(tp.arena_mut(), vm);
        let k_eq_sm = tp.arena_mut().mk_eq_typed(nat, vk, sm);
        let brs = {
            let asm = tp.assume(k_eq_sm);
            let sx = mk_nat_suc(tp.arena_mut(), vx);
            let lu1 = tp.inst_term(lu, vec![(0, nat, vc), (1, nat, sx)]);
            let lu2 = tp.inst_term(lu, vec![(0, nat, vc), (1, nat, vx)]);
            let lu2_s = tp.sym(lu2);
            let lu12 = tp.trans(lu1, lu2_s);
            let h_c_x = tp.app_eq(mod32_c, lu12);
            let h_c = tp.forall_intro(l, 2, nat, h_c_x);
            let dcz_i = tp.inst_term(dcz, vec![(0, nat, vm), (1, n_to_n, lit_c), (2, nat, vx)]);
            let d0 = tp.mp(l, dcz_i, h_c);
            let r_f = tp.refl(lit_c);
            let rx = tp.refl(vx);
            let dn_rw = tp.app2_eq(c_dn, asm, r_f);
            let dn_c = tp.mk_comb(dn_rw, rx);
            let rw_l = tp.app_eq(mod32_c, dn_c);
            let lhs0 = tp.trans(rw_l, d0);
            let mzr_i = tp.inst_term(mzr, vec![(0, nat, fk)]);
            let mzr_s = tp.sym(mzr_i);
            let eq_fin = tp.trans(lhs0, mzr_s);
            let ex = tp.exists_intro(l, nat, lam_q, nz, eq_fin);
            let d = tp.disch(l, k_eq_sm, ex);
            tp.forall_intro(l, 4, nat, d)
        };
        let _ = eq_c;
        let nc_i = tp.inst_term(nc, vec![(0, nat, vk), (1, b_ty, ex_q)]);
        let done = tp.mp_many(l, nc_i, &[br0, brs]);
        let all_x = tp.forall_intro(l, 2, nat, done);
        let all_k = tp.forall_intro(l, 1, nat, all_x);
        let gu_i = tp.inst_term(gu, vec![(0, n_to_n, lit_c)]);
        let res = tp.eq_mp_rev(gu_i, all_k);
        let _ = tp.forall_intro(l, 10, nat, res);
        admit_tp(core, &tp, "p34_good_lit")?
    };

    // good_var: `⊢ C_P34_GOOD C_P34_VAR`
    let good_var = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let b_ty = a.ty_bool();
        let nat = ty_nat(&mut a);
        let n_to_n = a.ty_fun(nat, nat);
        let vk = a.mk_fvar(1, nat);
        let vx = a.mk_fvar(2, nat);
        let vq = a.mk_fvar(3, nat);
        let vm = a.mk_fvar(4, nat);
        let vm2 = a.mk_fvar(5, nat);
        let nz = mk_nat_zero(&mut a);
        let n1 = mk_nat_lit(&mut a, 1);
        let c_var = a.mk_const0(C_P34_VAR);
        let mut tp = TheoryProof::new(&mut a);
        let nc = ref_core(core, &mut tp, bundle.vm.nat_cases)?;
        let gu = ref_core(core, &mut tp, defs.good_unf)?;
        let vu = ref_core(core, &mut tp, defs.var_unf)?;
        let dz = ref_core(core, &mut tp, defs.diffn_zero)?;
        let ds = ref_core(core, &mut tp, defs.diffn_suc)?;
        let dsh = ref_core(core, &mut tp, diffn_shift)?;
        let d1u = ref_core(core, &mut tp, defs.diff1_unf)?;
        let fz = ref_core(core, &mut tp, defs.fact_zero)?;
        let fs = ref_core(core, &mut tp, defs.fact_suc)?;
        let m1l = ref_core(core, &mut tp, r.mul32_one_l)?;
        let mzr = ref_core(core, &mut tp, r.mul32_zero_r)?;
        let dcz = ref_core(core, &mut tp, diffn_const_zero)?;
        let sml = ref_core(core, &mut tp, r.sub32_mod_l)?;
        let smr = ref_core(core, &mut tp, r.sub32_mod_r)?;
        let aml = ref_core(core, &mut tp, r.add32_mod_l)?;
        let az = ref_core(core, &mut tp, prov.nat_add_zero)?;
        let as_r = ref_core(core, &mut tp, prov.nat_add_suc)?;
        let asr_r = ref_core(core, &mut tp, prov.nat_add_suc_r)?;
        let ac = ref_core(core, &mut tp, prov.nat_add_comm)?;
        let aa = ref_core(core, &mut tp, r.add32_assoc)?;
        let canc = ref_core(core, &mut tp, r.add32_neg32_cancel)?;
        let azr = ref_core(core, &mut tp, r.add32_zero_r)?;
        let u_sub = ref_core(core, &mut tp, defs.sub32_unf)?;
        let u_add = ref_core(core, &mut tp, defs.add32_unf)?;
        let m1_nat = ref_core(core, &mut tp, nat_mul_one_l)?;
        let mm = ref_core(core, &mut tp, m.mod32_mod32)?;
        let mod32_c = tp.arena_mut().mk_const0(C_P34_MOD32);
        let mul32_c = tp.arena_mut().mk_const0(C_P34_MUL32);
        let sub32_c = tp.arena_mut().mk_const0(C_P34_SUB32);
        let add32_c = tp.arena_mut().mk_const0(C_P34_ADD32);
        let c_dn = tp.arena_mut().mk_const0(C_P34_DIFFN);
        let c_d1 = tp.arena_mut().mk_const0(C_P34_DIFF1);
        let c_fact = tp.arena_mut().mk_const0(C_P34_FACT);

        // First prove `diff1 C_P34_VAR x = mod32 1`:
        // diff1 VAR x = sub32 (mod32 (SUC x)) (mod32 x) = sub32 (1 + x) x = add32 (1 + x) (neg32 x)
        //             = add32 1 (add32 x (neg32 x)) = add32 1 0 = mod32 1!
        let d1_var_eq = {
            let sx = mk_nat_suc(tp.arena_mut(), vx);
            let u1 = tp.inst_term(d1u, vec![(0, n_to_n, c_var), (1, nat, vx)]);
            let v1 = tp.inst_term(vu, vec![(0, nat, sx)]);
            let v2 = tp.inst_term(vu, vec![(0, nat, vx)]);
            let s1 = tp.app2_eq(sub32_c, v1, v2);
            let mvx = mk_p34_mod32(tp.arena_mut(), vx);
            let ml = tp.inst_term(sml, vec![(0, nat, sx), (1, nat, mvx)]);
            let mr = tp.inst_term(smr, vec![(0, nat, sx), (1, nat, vx)]);
            let us = tp.inst_term(u_sub, vec![(0, nat, sx), (1, nat, vx)]);
            let as1 = tp.inst_term(as_r, vec![(0, nat, nz), (1, nat, vx)]);
            let az_x = tp.inst_term(az, vec![(0, nat, vx)]);
            let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
            let s_az = tp.app_eq(suc_c, az_x);
            let as1_s = tp.trans(as1, s_az);
            let sx_eq_1x = tp.sym(as1_s);
            let nx = mk_p34_neg32(tp.arena_mut(), vx);
            let r_nx = tp.refl(nx);
            let s2 = tp.app2_eq(add32_c, sx_eq_1x, r_nx);
            let n1_vx = mk_nat_add(tp.arena_mut(), n1, vx);
            let aml_i = tp.inst_term(aml, vec![(0, nat, n1_vx), (1, nat, nx)]);
            let aml_s = tp.sym(aml_i);
            let u_a1x = tp.inst_term(u_add, vec![(0, nat, n1), (1, nat, vx)]);
            let u_a1x_s = tp.sym(u_a1x);
            let s3 = tp.app2_eq(add32_c, u_a1x_s, r_nx);
            let aa_i = tp.inst_term(aa, vec![(0, nat, n1), (1, nat, vx), (2, nat, nx)]);
            let cx = tp.inst_term(canc, vec![(0, nat, vx)]);
            let r_n1 = tp.refl(n1);
            let s4 = tp.app2_eq(add32_c, r_n1, cx);
            let z1 = tp.inst_term(azr, vec![(0, nat, n1)]);
            let _ = (asr_r, ac);
            tp.trans_chain(&[u1, s1, ml, mr, us, s2, aml_s, s3, aa_i, s4, z1])
        };

        let dk = mk_p34_diffn(tp.arena_mut(), vk, c_var, vx);
        let lhs = mk_p34_mod32(tp.arena_mut(), dk);
        let fk = mk_p34_fact(tp.arena_mut(), vk);
        let rhs_q = mk_p34_mul32(tp.arena_mut(), fk, vq);
        let eq_q = tp.arena_mut().mk_eq_typed(nat, lhs, rhs_q);
        let ex_q = mk_c_exists(tp.arena_mut(), 3, nat, eq_q);
        let lam_q = mk_lam(tp.arena_mut(), 3, nat, eq_q);

        // k = 0
        let k_eq_0 = tp.arena_mut().mk_eq_typed(nat, vk, nz);
        let br0 = {
            let a0 = tp.assume(k_eq_0);
            let r_f = tp.refl(c_var);
            let rx = tp.refl(vx);
            let dn_rw = tp.app2_eq(c_dn, a0, r_f);
            let dn_c = tp.mk_comb(dn_rw, rx);
            let rw_l = tp.app_eq(mod32_c, dn_c);
            let dz_v = tp.inst_term(dz, vec![(0, n_to_n, c_var)]);
            let dz_c = tp.mk_comb(dz_v, rx);
            let dz_i = tp.app_eq(mod32_c, dz_c);
            let var_x = tp.arena_mut().mk_app(c_var, vx);
            let f_a0 = tp.app_eq(c_fact, a0);
            let fk0 = tp.trans(f_a0, fz);
            let r_vx = tp.refl(var_x);
            let rw_r = tp.app2_eq(mul32_c, fk0, r_vx);
            let m1_i = tp.inst_term(m1l, vec![(0, nat, var_x)]);
            let rm1 = tp.trans(rw_r, m1_i);
            let rm1_s = tp.sym(rm1);
            let eq_fin = tp.trans_chain(&[rw_l, dz_i, rm1_s]);
            let ex = tp.exists_intro(l, nat, lam_q, var_x, eq_fin);
            tp.disch(l, k_eq_0, ex)
        };
        // k = SUC m
        let sm = mk_nat_suc(tp.arena_mut(), vm);
        let k_eq_sm = tp.arena_mut().mk_eq_typed(nat, vk, sm);
        let brs = {
            let asm = tp.assume(k_eq_sm);
            let m_eq_0 = tp.arena_mut().mk_eq_typed(nat, vm, nz);
            let brm0 = {
                let am0 = tp.assume(m_eq_0);
                let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
                let s_am0 = tp.app_eq(suc_c, am0);
                let k_eq_1 = tp.trans(asm, s_am0);
                let r_f = tp.refl(c_var);
                let rx = tp.refl(vx);
                let dn_rw = tp.app2_eq(c_dn, k_eq_1, r_f);
                let dn_c = tp.mk_comb(dn_rw, rx);
                let rw_l = tp.app_eq(mod32_c, dn_c);
                let ds_i = tp.inst_term(ds, vec![(0, nat, nz), (1, n_to_n, c_var)]);
                let ds0 = tp.mk_comb(ds_i, rx);
                let dz_i = tp.inst_term(dz, vec![(0, n_to_n, c_var)]);
                let d1_dz = tp.app_eq(c_d1, dz_i);
                let dzv = tp.mk_comb(d1_dz, rx);
                let d_tot = tp.trans_chain(&[ds0, dzv, d1_var_eq]);
                let m_dtot = tp.app_eq(mod32_c, d_tot);
                let mm1 = tp.inst_term(mm, vec![(0, nat, n1)]);
                let l_eq = tp.trans_chain(&[rw_l, m_dtot, mm1]);
                let f_k1 = tp.app_eq(c_fact, k_eq_1);
                let fs0 = tp.inst_term(fs, vec![(0, nat, nz)]);
                let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
                let r_n1 = tp.refl(n1);
                let m_fz = tp.app2_eq(mul_c, r_n1, fz);
                let m1n = tp.inst_term(m1_nat, vec![(0, nat, n1)]);
                let f1 = tp.trans_chain(&[f_k1, fs0, m_fz, m1n]);
                let m_f1 = tp.app2_eq(mul32_c, f1, r_n1);
                let m1_1 = tp.inst_term(m1l, vec![(0, nat, n1)]);
                let r_eq = tp.trans(m_f1, m1_1);
                let r_eq_s = tp.sym(r_eq);
                let eq_fin = tp.trans(l_eq, r_eq_s);
                let ex = tp.exists_intro(l, nat, lam_q, n1, eq_fin);
                tp.disch(l, m_eq_0, ex)
            };
            let sm2 = mk_nat_suc(tp.arena_mut(), vm2);
            let m_eq_sm2 = tp.arena_mut().mk_eq_typed(nat, vm, sm2);
            let brms = {
                let ams = tp.assume(m_eq_sm2);
                let ssm2 = mk_nat_suc(tp.arena_mut(), sm2);
                let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
                let s_ams = tp.app_eq(suc_c, ams);
                let k_eq_ssm2 = tp.trans(asm, s_ams);
                let r_f = tp.refl(c_var);
                let rx = tp.refl(vx);
                let dn_rw = tp.app2_eq(c_dn, k_eq_ssm2, r_f);
                let dn_c = tp.mk_comb(dn_rw, rx);
                let rw_l = tp.app_eq(mod32_c, dn_c);
                let sh = tp.inst_term(dsh, vec![(0, nat, sm2), (1, n_to_n, c_var), (2, nat, vx)]);
                let d1_var = tp.arena_mut().mk_app(c_d1, c_var);
                let sx = mk_nat_suc(tp.arena_mut(), vx);
                let e_sx = tp.inst_term(d1_var_eq, vec![(2, nat, sx)]);
                let d1_s = tp.sym(d1_var_eq);
                let e_eq = tp.trans(e_sx, d1_s);
                let h_c_x = tp.app_eq(mod32_c, e_eq);
                let h_c = tp.forall_intro(l, 2, nat, h_c_x);
                let dcz_i = tp.inst_term(dcz, vec![(0, nat, vm2), (1, n_to_n, d1_var), (2, nat, vx)]);
                let d0 = tp.mp(l, dcz_i, h_c);
                let m_sh = tp.app_eq(mod32_c, sh);
                let lhs0 = tp.trans_chain(&[rw_l, m_sh, d0]);
                let mzr_i = tp.inst_term(mzr, vec![(0, nat, fk)]);
                let mzr_s = tp.sym(mzr_i);
                let eq_fin = tp.trans(lhs0, mzr_s);
                let _ = ssm2;
                let ex = tp.exists_intro(l, nat, lam_q, nz, eq_fin);
                let d = tp.disch(l, m_eq_sm2, ex);
                tp.forall_intro(l, 5, nat, d)
            };
            let ncm = tp.inst_term(nc, vec![(0, nat, vm), (1, b_ty, ex_q)]);
            let done_m = tp.mp_many(l, ncm, &[brm0, brms]);
            let d = tp.disch(l, k_eq_sm, done_m);
            tp.forall_intro(l, 4, nat, d)
        };
        let nc_i = tp.inst_term(nc, vec![(0, nat, vk), (1, b_ty, ex_q)]);
        let done = tp.mp_many(l, nc_i, &[br0, brs]);
        let all_x = tp.forall_intro(l, 2, nat, done);
        let all_k = tp.forall_intro(l, 1, nat, all_x);
        let gu_i = tp.inst_term(gu, vec![(0, n_to_n, c_var)]);
        let _ = tp.eq_mp_rev(gu_i, all_k);
        admit_tp(core, &tp, "p34_good_var")?
    };

    // 5. diffn_add & diffn_sub -> good_add & good_sub
    let admit_diffn_lin = |core: &mut Core, is_sub: bool, label: &str| -> Result<Hash, String> {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let n_to_n = a.ty_fun(nat, nat);
        let vk = a.mk_fvar(0, nat);
        let vf = a.mk_fvar(1, n_to_n);
        let vg = a.mk_fvar(2, n_to_n);
        let vx = a.mk_fvar(3, nat);
        let nz = mk_nat_zero(&mut a);
        let c_op = a.mk_const0(if is_sub { C_P34_SUB } else { C_P34_ADD });
        let op_fg = mk_app2(&mut a, c_op, vf, vg);
        let op32_c = a.mk_const0(if is_sub { C_P34_SUB32 } else { C_P34_ADD32 });
        let dn_0 = mk_p34_diffn(&mut a, vk, op_fg, vx);
        let lhs0 = mk_p34_mod32(&mut a, dn_0);
        let df = mk_p34_diffn(&mut a, vk, vf, vx);
        let dg = mk_p34_diffn(&mut a, vk, vg, vx);
        let rhs0 = mk_app2(&mut a, op32_c, df, dg);
        let eq0 = a.mk_eq_typed(nat, lhs0, rhs0);
        let all_x0 = mk_c_forall(&mut a, 3, nat, eq0);
        let pred = mk_lam(&mut a, 0, nat, all_x0);

        let mut tp = TheoryProof::new(&mut a);
        let dz = ref_core(core, &mut tp, defs.diffn_zero)?;
        let ds = ref_core(core, &mut tp, defs.diffn_suc)?;
        let d1u = ref_core(core, &mut tp, defs.diff1_unf)?;
        let op_u = ref_core(core, &mut tp, if is_sub { defs.sub_unf } else { defs.add_unf })?;
        let dsm = ref_core(core, &mut tp, diffn_suc_mod32)?;
        let sub_op = ref_core(core, &mut tp, if is_sub { r.sub32_sub32 } else { r.sub32_add32 })?;
        let sml = ref_core(core, &mut tp, r.sub32_mod_l)?;
        let smr = ref_core(core, &mut tp, r.sub32_mod_r)?;
        let u_sub = ref_core(core, &mut tp, defs.sub32_unf)?;
        let u_add = ref_core(core, &mut tp, defs.add32_unf)?;
        let mm = ref_core(core, &mut tp, m.mod32_mod32)?;
        let mod32_c = tp.arena_mut().mk_const0(C_P34_MOD32);
        let sub32_c = tp.arena_mut().mk_const0(C_P34_SUB32);
        let c_dn = tp.arena_mut().mk_const0(C_P34_DIFFN);

        let p0 = {
            let rx = tp.refl(vx);
            let dz_op = tp.inst_term(dz, vec![(0, n_to_n, op_fg)]);
            let dz_opx = tp.mk_comb(dz_op, rx);
            let s1 = tp.app_eq(mod32_c, dz_opx);
            let op_u_i = tp.inst_term(op_u, vec![(0, n_to_n, vf), (1, n_to_n, vg), (2, nat, vx)]);
            let s2 = tp.app_eq(mod32_c, op_u_i);
            let fx = tp.arena_mut().mk_app(vf, vx);
            let gx = tp.arena_mut().mk_app(vg, vx);
            let strip = if is_sub {
                let us = tp.inst_term(u_sub, vec![(0, nat, fx), (1, nat, gx)]);
                let ngx = mk_p34_neg32(tp.arena_mut(), gx);
                let ua = tp.inst_term(u_add, vec![(0, nat, fx), (1, nat, ngx)]);
                let fx_ngx = mk_nat_add(tp.arena_mut(), fx, ngx);
                let mm_i = tp.inst_term(mm, vec![(0, nat, fx_ngx)]);
                let m_us = tp.app_eq(mod32_c, us);
                let m_ua = tp.app_eq(mod32_c, ua);
                let ua_s = tp.sym(ua);
                let us_s = tp.sym(us);
                tp.trans_chain(&[m_us, m_ua, mm_i, ua_s, us_s])
            } else {
                let ua = tp.inst_term(u_add, vec![(0, nat, fx), (1, nat, gx)]);
                let fx_gx = mk_nat_add(tp.arena_mut(), fx, gx);
                let mm_i = tp.inst_term(mm, vec![(0, nat, fx_gx)]);
                let m_ua = tp.app_eq(mod32_c, ua);
                let ua_s = tp.sym(ua);
                tp.trans_chain(&[m_ua, mm_i, ua_s])
            };
            let dzf_raw = tp.inst_term(dz, vec![(0, n_to_n, vf)]);
            let dzf_c = tp.mk_comb(dzf_raw, rx);
            let dzf = tp.sym(dzf_c);
            let dzg_raw = tp.inst_term(dz, vec![(0, n_to_n, vg)]);
            let dzg_c = tp.mk_comb(dzg_raw, rx);
            let dzg = tp.sym(dzg_c);
            let s3 = tp.app2_eq(op32_c, dzf, dzg);
            let eq = tp.trans_chain(&[s1, s2, strip, s3]);
            let all_x = tp.forall_intro(l, 3, nat, eq);
            let bz = tp.beta(pred, nz);
            tp.eq_mp_rev(bz, all_x)
        };
        let ps = {
            let pk = tp.arena_mut().mk_app(pred, vk);
            let apk = tp.assume(pk);
            let bvk = tp.beta(pred, vk);
            let ih = tp.eq_mp(bvk, apk);
            let sk = mk_nat_suc(tp.arena_mut(), vk);
            let sx = mk_nat_suc(tp.arena_mut(), vx);
            let rx = tp.refl(vx);
            let s0 = tp.inst_term(dsm, vec![(0, nat, vk), (1, n_to_n, op_fg), (2, nat, vx)]);
            let ds_op = tp.inst_term(ds, vec![(0, nat, vk), (1, n_to_n, op_fg)]);
            let s1 = tp.mk_comb(ds_op, rx);
            let dn_op = mk_app2(tp.arena_mut(), c_dn, vk, op_fg);
            let s2 = tp.inst_term(d1u, vec![(0, n_to_n, dn_op), (1, nat, vx)]);
            let a_t = tp.arena_mut().mk_app(dn_op, sx);
            let b_t = tp.arena_mut().mk_app(dn_op, vx);
            let sml_i = tp.inst_term(sml, vec![(0, nat, a_t), (1, nat, b_t)]);
            let ml_s = tp.sym(sml_i);
            let m_at = mk_p34_mod32(tp.arena_mut(), a_t);
            let smr_i = tp.inst_term(smr, vec![(0, nat, m_at), (1, nat, b_t)]);
            let mr_s = tp.sym(smr_i);
            let ih_sx = tp.forall_elim(l, ih, sx);
            let ih_x = tp.forall_elim(l, ih, vx);
            let s3 = tp.app2_eq(sub32_c, ih_sx, ih_x);
            let df_sx = mk_p34_diffn(tp.arena_mut(), vk, vf, sx);
            let dg_sx = mk_p34_diffn(tp.arena_mut(), vk, vg, sx);
            let df_x = mk_p34_diffn(tp.arena_mut(), vk, vf, vx);
            let dg_x = mk_p34_diffn(tp.arena_mut(), vk, vg, vx);
            let s4 = tp.inst_term(
                sub_op,
                vec![(0, nat, df_sx), (1, nat, dg_sx), (2, nat, df_x), (3, nat, dg_x)],
            );
            let dn_f = mk_app2(tp.arena_mut(), c_dn, vk, vf);
            let dn_g = mk_app2(tp.arena_mut(), c_dn, vk, vg);
            let d1f_u = tp.inst_term(d1u, vec![(0, n_to_n, dn_f), (1, nat, vx)]);
            let d1f_s = tp.sym(d1f_u);
            let dsf_i = tp.inst_term(ds, vec![(0, nat, vk), (1, n_to_n, vf)]);
            let dsf_c = tp.mk_comb(dsf_i, rx);
            let dsf_s = tp.sym(dsf_c);
            let f_back = tp.trans(d1f_s, dsf_s);
            let d1g_u = tp.inst_term(d1u, vec![(0, n_to_n, dn_g), (1, nat, vx)]);
            let d1g_s = tp.sym(d1g_u);
            let dsg_i = tp.inst_term(ds, vec![(0, nat, vk), (1, n_to_n, vg)]);
            let dsg_c = tp.mk_comb(dsg_i, rx);
            let dsg_s = tp.sym(dsg_c);
            let g_back = tp.trans(d1g_s, dsg_s);
            let s5 = tp.app2_eq(op32_c, f_back, g_back);
            let eq = tp.trans_chain(&[s0, s1, s2, ml_s, mr_s, s3, s4, s5]);
            let all_x = tp.forall_intro(l, 3, nat, eq);
            let bsk = tp.beta(pred, sk);
            let psk = tp.eq_mp_rev(bsk, all_x);
            let dp = tp.disch(l, pk, psk);
            tp.forall_intro(l, 0, nat, dp)
        };
        let all_k = nat_induction_step(&mut tp, nl, pred, p0, ps);
        let pk = tp.forall_elim(l, all_k, vk);
        let _ = tp.forall_elim(l, pk, vx);
        admit_tp(core, &tp, label)
    };
    let diffn_add = admit_diffn_lin(core, false, "p34_diffn_add")?;
    let diffn_sub = admit_diffn_lin(core, true, "p34_diffn_sub")?;

    let admit_good_lin = |core: &mut Core, is_sub: bool, d_h: Hash, label: &str| -> Result<Hash, String> {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let n_to_n = a.ty_fun(nat, nat);
        let vf = a.mk_fvar(11, n_to_n);
        let vg = a.mk_fvar(12, n_to_n);
        let vk = a.mk_fvar(1, nat);
        let vx = a.mk_fvar(2, nat);
        let vq = a.mk_fvar(3, nat);
        let vq1 = a.mk_fvar(4, nat);
        let vq2 = a.mk_fvar(5, nat);
        let c_op = a.mk_const0(if is_sub { C_P34_SUB } else { C_P34_ADD });
        let op_fg = mk_app2(&mut a, c_op, vf, vg);
        let op32_c = a.mk_const0(if is_sub { C_P34_SUB32 } else { C_P34_ADD32 });
        let h_gf = mk_p34_good(&mut a, vf);
        let h_gg = mk_p34_good(&mut a, vg);
        let mut tp = TheoryProof::new(&mut a);
        let gu = ref_core(core, &mut tp, defs.good_unf)?;
        let dl = ref_core(core, &mut tp, d_h)?;
        let dist = ref_core(core, &mut tp, if is_sub { r.mul32_sub32_r } else { r.mul32_distrib_l })?;
        let op_ml = ref_core(core, &mut tp, if is_sub { r.sub32_mod_l } else { r.add32_mod_l })?;
        let op_mr = ref_core(core, &mut tp, if is_sub { r.sub32_mod_r } else { r.add32_mod_r })?;

        let af = tp.assume(h_gf);
        let ag = tp.assume(h_gg);
        let gu_f = tp.inst_term(gu, vec![(0, n_to_n, vf)]);
        let gu_g = tp.inst_term(gu, vec![(0, n_to_n, vg)]);
        let uf = tp.eq_mp(gu_f, af);
        let ug = tp.eq_mp(gu_g, ag);
        let uf_k = tp.forall_elim(l, uf, vk);
        let ex1 = tp.forall_elim(l, uf_k, vx);
        let ug_k = tp.forall_elim(l, ug, vk);
        let ex2 = tp.forall_elim(l, ug_k, vx);

        let fk = mk_p34_fact(tp.arena_mut(), vk);
        let df = mk_p34_diffn(tp.arena_mut(), vk, vf, vx);
        let dg = mk_p34_diffn(tp.arena_mut(), vk, vg, vx);
        let m_df = mk_p34_mod32(tp.arena_mut(), df);
        let fk_q1 = mk_p34_mul32(tp.arena_mut(), fk, vq1);
        let eq1_tm = tp.arena_mut().mk_eq_typed(nat, m_df, fk_q1);
        let m_dg = mk_p34_mod32(tp.arena_mut(), dg);
        let fk_q2 = mk_p34_mul32(tp.arena_mut(), fk, vq2);
        let eq2_tm = tp.arena_mut().mk_eq_typed(nat, m_dg, fk_q2);
        let a1 = tp.assume(eq1_tm);
        let a2 = tp.assume(eq2_tm);

        let dl_i = tp.inst_term(dl, vec![(0, nat, vk), (1, n_to_n, vf), (2, n_to_n, vg), (3, nat, vx)]);
        let ml_i = tp.inst_term(op_ml, vec![(0, nat, df), (1, nat, dg)]);
        let ml_s = tp.sym(ml_i);
        let mr_i = tp.inst_term(op_mr, vec![(0, nat, m_df), (1, nat, dg)]);
        let mr_s = tp.sym(mr_i);
        let rw = tp.app2_eq(op32_c, a1, a2);
        let dist_i = tp.inst_term(dist, vec![(0, nat, fk), (1, nat, vq1), (2, nat, vq2)]);
        let dist_s = tp.sym(dist_i);
        let eq_fin = tp.trans_chain(&[dl_i, ml_s, mr_s, rw, dist_s]);
        let q_wit = mk_app2(tp.arena_mut(), op32_c, vq1, vq2);
        let dn_op = mk_p34_diffn(tp.arena_mut(), vk, op_fg, vx);
        let lhs_g = mk_p34_mod32(tp.arena_mut(), dn_op);
        let fk_q = mk_p34_mul32(tp.arena_mut(), fk, vq);
        let eq_g = tp.arena_mut().mk_eq_typed(nat, lhs_g, fk_q);
        let lam_q = mk_lam(tp.arena_mut(), 3, nat, eq_g);
        let ex_out = tp.exists_intro(l, nat, lam_q, q_wit, eq_fin);
        let e2 = tp.exists_elim(l, ex2, 5, nat, ex_out);
        let e1 = tp.exists_elim(l, ex1, 4, nat, e2);
        let all_x = tp.forall_intro(l, 2, nat, e1);
        let all_k = tp.forall_intro(l, 1, nat, all_x);
        let gu_op = tp.inst_term(gu, vec![(0, n_to_n, op_fg)]);
        let res = tp.eq_mp_rev(gu_op, all_k);
        let dm = tp.disch_many(l, &[h_gf, h_gg], res);
        let f2 = tp.forall_intro(l, 12, n_to_n, dm);
        let _ = tp.forall_intro(l, 11, n_to_n, f2);
        admit_tp(core, &tp, label)
    };
    let good_add = admit_good_lin(core, false, diffn_add, "p34_good_add")?;
    let good_sub = admit_good_lin(core, true, diffn_sub, "p34_good_sub")?;

    // 6. SUM helpers + discrete Leibniz `diffn_mul_leibniz` -> `good_mul`
    // sum_ext: `(∀i. i < n ==> g1 i = g2 i) ==> C_P34_SUM n g1 = C_P34_SUM n g2`
    let sum_ext = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let n_to_n = a.ty_fun(nat, nat);
        let vn = a.mk_fvar(0, nat);
        let vg1 = a.mk_fvar(1, n_to_n);
        let vg2 = a.mk_fvar(2, n_to_n);
        let vi = a.mk_fvar(3, nat);
        let nz = mk_nat_zero(&mut a);
        let mk_h = |a: &mut HolArena, n: TermId| {
            let lt = mk_nat_lt(a, vi, n);
            let g1i = a.mk_app(vg1, vi);
            let g2i = a.mk_app(vg2, vi);
            let eq = a.mk_eq_typed(nat, g1i, g2i);
            let imp = mk_c_imp(a, lt, eq);
            mk_c_forall(a, 3, nat, imp)
        };
        let h_vn = mk_h(&mut a, vn);
        let s1_vn = mk_p34_sum(&mut a, vn, vg1);
        let s2_vn = mk_p34_sum(&mut a, vn, vg2);
        let eq_vn = a.mk_eq_typed(nat, s1_vn, s2_vn);
        let imp_vn = mk_c_imp(&mut a, h_vn, eq_vn);
        let pred = mk_lam(&mut a, 0, nat, imp_vn);
        let mut tp = TheoryProof::new(&mut a);
        let sz = ref_core(core, &mut tp, defs.sum_zero)?;
        let ss = ref_core(core, &mut tp, defs.sum_suc)?;
        let lsi = ref_core(core, &mut tp, prov.nat_lt_suc_iff)?;
        let lr = ref_core(core, &mut tp, prov.nat_le_refl)?;
        let lsr = ref_core(core, &mut tp, prov.nat_le_suc_r)?;
        let ltl = ref_core(core, &mut tp, prov.nat_lt_le_trans)?;
        let add32_c = tp.arena_mut().mk_const0(C_P34_ADD32);

        let p0 = {
            let h = mk_h(tp.arena_mut(), nz);
            let s1 = tp.inst_term(sz, vec![(0, n_to_n, vg1)]);
            let s2_raw = tp.inst_term(sz, vec![(0, n_to_n, vg2)]);
            let s2 = tp.sym(s2_raw);
            let eq = tp.trans(s1, s2);
            let d = tp.disch(l, h, eq);
            let bz = tp.beta(pred, nz);
            tp.eq_mp_rev(bz, d)
        };
        let ps = {
            let pn = tp.arena_mut().mk_app(pred, vn);
            let apn = tp.assume(pn);
            let bvn = tp.beta(pred, vn);
            let ih = tp.eq_mp(bvn, apn);
            let sn = mk_nat_suc(tp.arena_mut(), vn);
            let h = mk_h(tp.arena_mut(), sn);
            let ah = tp.assume(h);
            let h_n = {
                let h_in = mk_nat_lt(tp.arena_mut(), vi, vn);
                let a_in = tp.assume(h_in);
                let lr_n = tp.inst_term(lr, vec![(0, nat, vn)]);
                let lsr_n = tp.inst_term(lsr, vec![(0, nat, vn), (1, nat, vn)]);
                let n_le_sn = tp.mp(l, lsr_n, lr_n);
                let ltl_i = tp.inst_term(ltl, vec![(0, nat, vi), (1, nat, vn), (2, nat, sn)]);
                let i_lt_sn = tp.mp_many(l, ltl_i, &[a_in, n_le_sn]);
                let ah_i = tp.forall_elim(l, ah, vi);
                let eq = tp.mp(l, ah_i, i_lt_sn);
                let d_in = tp.disch(l, h_in, eq);
                tp.forall_intro(l, 3, nat, d_in)
            };
            let ih_eq = tp.mp(l, ih, h_n);
            let lsi_n = tp.inst_term(lsi, vec![(0, nat, vn), (1, nat, vn)]);
            let lr_n = tp.inst_term(lr, vec![(0, nat, vn)]);
            let n_lt_sn = tp.eq_mp_rev(lsi_n, lr_n);
            let ah_n = tp.forall_elim(l, ah, vn);
            let g_eq = tp.mp(l, ah_n, n_lt_sn);
            let s1 = tp.inst_term(ss, vec![(0, nat, vn), (1, n_to_n, vg1)]);
            let s2 = tp.app2_eq(add32_c, ih_eq, g_eq);
            let s3_raw = tp.inst_term(ss, vec![(0, nat, vn), (1, n_to_n, vg2)]);
            let s3 = tp.sym(s3_raw);
            let eq = tp.trans_chain(&[s1, s2, s3]);
            let d = tp.disch(l, h, eq);
            let bsn = tp.beta(pred, sn);
            let psn = tp.eq_mp_rev(bsn, d);
            let dp = tp.disch(l, pn, psn);
            tp.forall_intro(l, 0, nat, dp)
        };
        let all_n = nat_induction_step(&mut tp, nl, pred, p0, ps);
        let _ = tp.forall_elim(l, all_n, vn);
        admit_tp(core, &tp, "p34_sum_ext")?
    };

    // sum_add: `⊢ C_P34_ADD32 (C_P34_SUM n g1) (C_P34_SUM n g2) = C_P34_SUM n (\i. C_P34_ADD32 (g1 i) (g2 i))`
    let sum_add = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let n_to_n = a.ty_fun(nat, nat);
        let vn = a.mk_fvar(0, nat);
        let vg1 = a.mk_fvar(1, n_to_n);
        let vg2 = a.mk_fvar(2, n_to_n);
        let vi = a.mk_fvar(3, nat);
        let nz = mk_nat_zero(&mut a);
        let g1i = a.mk_app(vg1, vi);
        let g2i = a.mk_app(vg2, vi);
        let a12i = mk_p34_add32(&mut a, g1i, g2i);
        let g12 = mk_lam(&mut a, 3, nat, a12i);
        let s1_vn = mk_p34_sum(&mut a, vn, vg1);
        let s2_vn = mk_p34_sum(&mut a, vn, vg2);
        let lhs0 = mk_p34_add32(&mut a, s1_vn, s2_vn);
        let rhs0 = mk_p34_sum(&mut a, vn, g12);
        let eq0 = a.mk_eq_typed(nat, lhs0, rhs0);
        let pred = mk_lam(&mut a, 0, nat, eq0);
        let mut tp = TheoryProof::new(&mut a);
        let sz = ref_core(core, &mut tp, defs.sum_zero)?;
        let ss = ref_core(core, &mut tp, defs.sum_suc)?;
        let aa = ref_core(core, &mut tp, r.add32_assoc)?;
        let ac = ref_core(core, &mut tp, r.add32_comm)?;
        let azr = ref_core(core, &mut tp, r.add32_zero_r)?;
        let m0 = ref_core(core, &mut tp, r.mod32_zero)?;
        let add32_c = tp.arena_mut().mk_const0(C_P34_ADD32);

        let p0 = {
            let sz1 = tp.inst_term(sz, vec![(0, n_to_n, vg1)]);
            let sz2 = tp.inst_term(sz, vec![(0, n_to_n, vg2)]);
            let s1 = tp.app2_eq(add32_c, sz1, sz2);
            let azr0 = tp.inst_term(azr, vec![(0, nat, nz)]);
            let s2 = tp.trans(azr0, m0);
            let sz12 = tp.inst_term(sz, vec![(0, n_to_n, g12)]);
            let s3 = tp.sym(sz12);
            let eq = tp.trans_chain(&[s1, s2, s3]);
            let bz = tp.beta(pred, nz);
            tp.eq_mp_rev(bz, eq)
        };
        let ps = {
            let pn = tp.arena_mut().mk_app(pred, vn);
            let apn = tp.assume(pn);
            let bvn = tp.beta(pred, vn);
            let ih = tp.eq_mp(bvn, apn);
            let sn = mk_nat_suc(tp.arena_mut(), vn);
            let s_1 = mk_p34_sum(tp.arena_mut(), vn, vg1);
            let s_2 = mk_p34_sum(tp.arena_mut(), vn, vg2);
            let a1 = tp.arena_mut().mk_app(vg1, vn);
            let a2 = tp.arena_mut().mk_app(vg2, vn);
            let u1 = tp.inst_term(ss, vec![(0, nat, vn), (1, n_to_n, vg1)]);
            let u2 = tp.inst_term(ss, vec![(0, nat, vn), (1, n_to_n, vg2)]);
            let t0 = tp.app2_eq(add32_c, u1, u2);
            let s1_a1 = mk_p34_add32(tp.arena_mut(), s_1, a1);
            let aa1 = tp.inst_term(aa, vec![(0, nat, s1_a1), (1, nat, s_2), (2, nat, a2)]);
            let t1 = tp.sym(aa1);
            let t2_a = tp.inst_term(aa, vec![(0, nat, s_1), (1, nat, a1), (2, nat, s_2)]);
            let r_s1 = tp.refl(s_1);
            let ac_a1 = tp.inst_term(ac, vec![(0, nat, a1), (1, nat, s_2)]);
            let t2_b = tp.app2_eq(add32_c, r_s1, ac_a1);
            let aa2 = tp.inst_term(aa, vec![(0, nat, s_1), (1, nat, s_2), (2, nat, a1)]);
            let t2_c = tp.sym(aa2);
            let t2_m = tp.trans_chain(&[t2_a, t2_b, t2_c]);
            let r_a2 = tp.refl(a2);
            let t2 = tp.app2_eq(add32_c, t2_m, r_a2);
            let s1_s2 = mk_p34_add32(tp.arena_mut(), s_1, s_2);
            let t3 = tp.inst_term(aa, vec![(0, nat, s1_s2), (1, nat, a1), (2, nat, a2)]);
            let b_g12_raw = tp.beta(g12, vn);
            let b_g12 = tp.sym(b_g12_raw);
            let t4 = tp.app2_eq(add32_c, ih, b_g12);
            let ss12 = tp.inst_term(ss, vec![(0, nat, vn), (1, n_to_n, g12)]);
            let t5 = tp.sym(ss12);
            let eq = tp.trans_chain(&[t0, t1, t2, t3, t4, t5]);
            let bsn = tp.beta(pred, sn);
            let psn = tp.eq_mp_rev(bsn, eq);
            let dp = tp.disch(l, pn, psn);
            tp.forall_intro(l, 0, nat, dp)
        };
        let all_n = nat_induction_step(&mut tp, nl, pred, p0, ps);
        let _ = tp.forall_elim(l, all_n, vn);
        admit_tp(core, &tp, "p34_sum_add")?
    };

    // sum_sub: `⊢ C_P34_SUB32 (C_P34_SUM n g1) (C_P34_SUM n g2) = C_P34_SUM n (\i. C_P34_SUB32 (g1 i) (g2 i))`
    let sum_sub = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let n_to_n = a.ty_fun(nat, nat);
        let vn = a.mk_fvar(0, nat);
        let vg1 = a.mk_fvar(1, n_to_n);
        let vg2 = a.mk_fvar(2, n_to_n);
        let vi = a.mk_fvar(3, nat);
        let nz = mk_nat_zero(&mut a);
        let g1i = a.mk_app(vg1, vi);
        let g2i = a.mk_app(vg2, vi);
        let s12i = mk_p34_sub32(&mut a, g1i, g2i);
        let g12 = mk_lam(&mut a, 3, nat, s12i);
        let s1_vn = mk_p34_sum(&mut a, vn, vg1);
        let s2_vn = mk_p34_sum(&mut a, vn, vg2);
        let lhs0 = mk_p34_sub32(&mut a, s1_vn, s2_vn);
        let rhs0 = mk_p34_sum(&mut a, vn, g12);
        let eq0 = a.mk_eq_typed(nat, lhs0, rhs0);
        let pred = mk_lam(&mut a, 0, nat, eq0);
        let mut tp = TheoryProof::new(&mut a);
        let sz = ref_core(core, &mut tp, defs.sum_zero)?;
        let ss = ref_core(core, &mut tp, defs.sum_suc)?;
        let sub_a = ref_core(core, &mut tp, r.sub32_add32)?;
        let sub_s = ref_core(core, &mut tp, r.sub32_self)?;
        let sub32_c = tp.arena_mut().mk_const0(C_P34_SUB32);
        let add32_c = tp.arena_mut().mk_const0(C_P34_ADD32);

        let p0 = {
            let sz1 = tp.inst_term(sz, vec![(0, n_to_n, vg1)]);
            let sz2 = tp.inst_term(sz, vec![(0, n_to_n, vg2)]);
            let s1 = tp.app2_eq(sub32_c, sz1, sz2);
            let s2 = tp.inst_term(sub_s, vec![(0, nat, nz)]);
            let sz12 = tp.inst_term(sz, vec![(0, n_to_n, g12)]);
            let s3 = tp.sym(sz12);
            let eq = tp.trans_chain(&[s1, s2, s3]);
            let bz = tp.beta(pred, nz);
            tp.eq_mp_rev(bz, eq)
        };
        let ps = {
            let pn = tp.arena_mut().mk_app(pred, vn);
            let apn = tp.assume(pn);
            let bvn = tp.beta(pred, vn);
            let ih = tp.eq_mp(bvn, apn);
            let sn = mk_nat_suc(tp.arena_mut(), vn);
            let s_1 = mk_p34_sum(tp.arena_mut(), vn, vg1);
            let s_2 = mk_p34_sum(tp.arena_mut(), vn, vg2);
            let a1 = tp.arena_mut().mk_app(vg1, vn);
            let a2 = tp.arena_mut().mk_app(vg2, vn);
            let u1 = tp.inst_term(ss, vec![(0, nat, vn), (1, n_to_n, vg1)]);
            let u2 = tp.inst_term(ss, vec![(0, nat, vn), (1, n_to_n, vg2)]);
            let t0 = tp.app2_eq(sub32_c, u1, u2);
            let t1 = tp.inst_term(sub_a, vec![(0, nat, s_1), (1, nat, a1), (2, nat, s_2), (3, nat, a2)]);
            let b_g12_raw = tp.beta(g12, vn);
            let b_g12 = tp.sym(b_g12_raw);
            let t2 = tp.app2_eq(add32_c, ih, b_g12);
            let ss12 = tp.inst_term(ss, vec![(0, nat, vn), (1, n_to_n, g12)]);
            let t3 = tp.sym(ss12);
            let eq = tp.trans_chain(&[t0, t1, t2, t3]);
            let bsn = tp.beta(pred, sn);
            let psn = tp.eq_mp_rev(bsn, eq);
            let dp = tp.disch(l, pn, psn);
            tp.forall_intro(l, 0, nat, dp)
        };
        let all_n = nat_induction_step(&mut tp, nl, pred, p0, ps);
        let _ = tp.forall_elim(l, all_n, vn);
        admit_tp(core, &tp, "p34_sum_sub")?
    };

    // sum_suc_front: `⊢ C_P34_SUM (SUC n) g = C_P34_ADD32 (g 0) (C_P34_SUM n (\i. g (SUC i)))`
    let sum_suc_front = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let n_to_n = a.ty_fun(nat, nat);
        let vn = a.mk_fvar(0, nat);
        let vg = a.mk_fvar(1, n_to_n);
        let vi = a.mk_fvar(2, nat);
        let nz = mk_nat_zero(&mut a);
        let si = mk_nat_suc(&mut a, vi);
        let gsi = a.mk_app(vg, si);
        let g_sh = mk_lam(&mut a, 2, nat, gsi);
        let sn = mk_nat_suc(&mut a, vn);
        let lhs0 = mk_p34_sum(&mut a, sn, vg);
        let g0_0 = a.mk_app(vg, nz);
        let s_sh0 = mk_p34_sum(&mut a, vn, g_sh);
        let rhs0 = mk_p34_add32(&mut a, g0_0, s_sh0);
        let eq0 = a.mk_eq_typed(nat, lhs0, rhs0);
        let pred = mk_lam(&mut a, 0, nat, eq0);
        let mut tp = TheoryProof::new(&mut a);
        let sz = ref_core(core, &mut tp, defs.sum_zero)?;
        let ss = ref_core(core, &mut tp, defs.sum_suc)?;
        let aa = ref_core(core, &mut tp, r.add32_assoc)?;
        let azl = ref_core(core, &mut tp, r.add32_zero_l)?;
        let azr = ref_core(core, &mut tp, r.add32_zero_r)?;
        let add32_c = tp.arena_mut().mk_const0(C_P34_ADD32);

        let p0 = {
            let g0 = tp.arena_mut().mk_app(vg, nz);
            let s1 = tp.inst_term(ss, vec![(0, nat, nz), (1, n_to_n, vg)]);
            let sz_g = tp.inst_term(sz, vec![(0, n_to_n, vg)]);
            let r_g0 = tp.refl(g0);
            let s2 = tp.app2_eq(add32_c, sz_g, r_g0);
            let s3 = tp.inst_term(azl, vec![(0, nat, g0)]);
            let azr_g0 = tp.inst_term(azr, vec![(0, nat, g0)]);
            let s4 = tp.sym(azr_g0);
            let sz_sh = tp.inst_term(sz, vec![(0, n_to_n, g_sh)]);
            let sz_sh_s = tp.sym(sz_sh);
            let s5 = tp.app2_eq(add32_c, r_g0, sz_sh_s);
            let eq = tp.trans_chain(&[s1, s2, s3, s4, s5]);
            let bz = tp.beta(pred, nz);
            tp.eq_mp_rev(bz, eq)
        };
        let ps = {
            let pn = tp.arena_mut().mk_app(pred, vn);
            let apn = tp.assume(pn);
            let bvn = tp.beta(pred, vn);
            let ih = tp.eq_mp(bvn, apn);
            let sn = mk_nat_suc(tp.arena_mut(), vn);
            let g0 = tp.arena_mut().mk_app(vg, nz);
            let gsn = tp.arena_mut().mk_app(vg, sn);
            let s1 = tp.inst_term(ss, vec![(0, nat, sn), (1, n_to_n, vg)]);
            let r_gsn = tp.refl(gsn);
            let s2 = tp.app2_eq(add32_c, ih, r_gsn);
            let sh_n = mk_p34_sum(tp.arena_mut(), vn, g_sh);
            let s3 = tp.inst_term(aa, vec![(0, nat, g0), (1, nat, sh_n), (2, nat, gsn)]);
            let b_sh_raw = tp.beta(g_sh, vn);
            let b_sh = tp.sym(b_sh_raw);
            let r_shn = tp.refl(sh_n);
            let a_sh = tp.app2_eq(add32_c, r_shn, b_sh);
            let ss_sh = tp.inst_term(ss, vec![(0, nat, vn), (1, n_to_n, g_sh)]);
            let ss_sh_s = tp.sym(ss_sh);
            let t_sh = tp.trans(a_sh, ss_sh_s);
            let r_g0 = tp.refl(g0);
            let s4 = tp.app2_eq(add32_c, r_g0, t_sh);
            let eq = tp.trans_chain(&[s1, s2, s3, s4]);
            let bsn = tp.beta(pred, sn);
            let psn = tp.eq_mp_rev(bsn, eq);
            let dp = tp.disch(l, pn, psn);
            tp.forall_intro(l, 0, nat, dp)
        };
        let all_n = nat_induction_step(&mut tp, nl, pred, p0, ps);
        let _ = tp.forall_elim(l, all_n, vn);
        admit_tp(core, &tp, "p34_sum_suc_front")?
    };

    // sum_div_by: `⊢ (∀i. i < n ==> ∃q. C_P34_MOD32 (g i) = C_P34_MUL32 d q) ==> ∃q. C_P34_MOD32 (C_P34_SUM n g) = C_P34_MUL32 d q`
    let sum_div_by = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let n_to_n = a.ty_fun(nat, nat);
        let vn = a.mk_fvar(0, nat);
        let vg = a.mk_fvar(1, n_to_n);
        let vd = a.mk_fvar(2, nat);
        let vi = a.mk_fvar(3, nat);
        let vq = a.mk_fvar(4, nat);
        let vq1 = a.mk_fvar(5, nat);
        let vq2 = a.mk_fvar(6, nat);
        let nz = mk_nat_zero(&mut a);
        let mk_h = |a: &mut HolArena, n: TermId| {
            let lt = mk_nat_lt(a, vi, n);
            let gi = a.mk_app(vg, vi);
            let mgi = mk_p34_mod32(a, gi);
            let dq = mk_p34_mul32(a, vd, vq);
            let eq = a.mk_eq_typed(nat, mgi, dq);
            let ex = mk_c_exists(a, 4, nat, eq);
            let imp = mk_c_imp(a, lt, ex);
            mk_c_forall(a, 3, nat, imp)
        };
        let mk_c = |a: &mut HolArena, n: TermId| {
            let s = mk_p34_sum(a, n, vg);
            let ms = mk_p34_mod32(a, s);
            let dq = mk_p34_mul32(a, vd, vq);
            let eq = a.mk_eq_typed(nat, ms, dq);
            mk_c_exists(a, 4, nat, eq)
        };
        let h_vn = mk_h(&mut a, vn);
        let c_vn = mk_c(&mut a, vn);
        let imp_vn = mk_c_imp(&mut a, h_vn, c_vn);
        let pred = mk_lam(&mut a, 0, nat, imp_vn);
        let mut tp = TheoryProof::new(&mut a);
        let sz = ref_core(core, &mut tp, defs.sum_zero)?;
        let ss = ref_core(core, &mut tp, defs.sum_suc)?;
        let m0 = ref_core(core, &mut tp, r.mod32_zero)?;
        let mzr = ref_core(core, &mut tp, r.mul32_zero_r)?;
        let aml = ref_core(core, &mut tp, r.add32_mod_l)?;
        let amr = ref_core(core, &mut tp, r.add32_mod_r)?;
        let dl = ref_core(core, &mut tp, r.mul32_distrib_l)?;
        let u_add = ref_core(core, &mut tp, defs.add32_unf)?;
        let mm = ref_core(core, &mut tp, m.mod32_mod32)?;
        let lsi = ref_core(core, &mut tp, prov.nat_lt_suc_iff)?;
        let lr = ref_core(core, &mut tp, prov.nat_le_refl)?;
        let lsr = ref_core(core, &mut tp, prov.nat_le_suc_r)?;
        let ltl = ref_core(core, &mut tp, prov.nat_lt_le_trans)?;
        let mod32_c = tp.arena_mut().mk_const0(C_P34_MOD32);
        let add32_c = tp.arena_mut().mk_const0(C_P34_ADD32);

        let p0 = {
            let h = mk_h(tp.arena_mut(), nz);
            let sz_g = tp.inst_term(sz, vec![(0, n_to_n, vg)]);
            let m_sz = tp.app_eq(mod32_c, sz_g);
            let s1 = tp.trans(m_sz, m0);
            let mzr_d = tp.inst_term(mzr, vec![(0, nat, vd)]);
            let s2 = tp.sym(mzr_d);
            let eq = tp.trans(s1, s2);
            let sum0 = mk_p34_sum(tp.arena_mut(), nz, vg);
            let ms0 = mk_p34_mod32(tp.arena_mut(), sum0);
            let dq = mk_p34_mul32(tp.arena_mut(), vd, vq);
            let eq_q = tp.arena_mut().mk_eq_typed(nat, ms0, dq);
            let lam_q = mk_lam(tp.arena_mut(), 4, nat, eq_q);
            let ex = tp.exists_intro(l, nat, lam_q, nz, eq);
            let d = tp.disch(l, h, ex);
            let bz = tp.beta(pred, nz);
            tp.eq_mp_rev(bz, d)
        };
        let ps = {
            let pn = tp.arena_mut().mk_app(pred, vn);
            let apn = tp.assume(pn);
            let bvn = tp.beta(pred, vn);
            let ih = tp.eq_mp(bvn, apn);
            let sn = mk_nat_suc(tp.arena_mut(), vn);
            let h = mk_h(tp.arena_mut(), sn);
            let ah = tp.assume(h);
            let h_n = {
                let h_in = mk_nat_lt(tp.arena_mut(), vi, vn);
                let a_in = tp.assume(h_in);
                let lr_n = tp.inst_term(lr, vec![(0, nat, vn)]);
                let lsr_n = tp.inst_term(lsr, vec![(0, nat, vn), (1, nat, vn)]);
                let n_le_sn = tp.mp(l, lsr_n, lr_n);
                let ltl_i = tp.inst_term(ltl, vec![(0, nat, vi), (1, nat, vn), (2, nat, sn)]);
                let i_lt_sn = tp.mp_many(l, ltl_i, &[a_in, n_le_sn]);
                let ah_i = tp.forall_elim(l, ah, vi);
                let ex_i = tp.mp(l, ah_i, i_lt_sn);
                let d_in = tp.disch(l, h_in, ex_i);
                tp.forall_intro(l, 3, nat, d_in)
            };
            let ex1 = tp.mp(l, ih, h_n);
            let lsi_n = tp.inst_term(lsi, vec![(0, nat, vn), (1, nat, vn)]);
            let lr_n = tp.inst_term(lr, vec![(0, nat, vn)]);
            let n_lt_sn = tp.eq_mp_rev(lsi_n, lr_n);
            let ah_n = tp.forall_elim(l, ah, vn);
            let ex2 = tp.mp(l, ah_n, n_lt_sn);

            let sn_t = mk_p34_sum(tp.arena_mut(), vn, vg);
            let gn_t = tp.arena_mut().mk_app(vg, vn);
            let m_sn = mk_p34_mod32(tp.arena_mut(), sn_t);
            let dq1 = mk_p34_mul32(tp.arena_mut(), vd, vq1);
            let eq1_tm = tp.arena_mut().mk_eq_typed(nat, m_sn, dq1);
            let m_gn = mk_p34_mod32(tp.arena_mut(), gn_t);
            let dq2 = mk_p34_mul32(tp.arena_mut(), vd, vq2);
            let eq2_tm = tp.arena_mut().mk_eq_typed(nat, m_gn, dq2);
            let a1 = tp.assume(eq1_tm);
            let a2 = tp.assume(eq2_tm);

            let ss_n = tp.inst_term(ss, vec![(0, nat, vn), (1, n_to_n, vg)]);
            let ss_i = tp.app_eq(mod32_c, ss_n);
            let ua = tp.inst_term(u_add, vec![(0, nat, sn_t), (1, nat, gn_t)]);
            let m_ua = tp.app_eq(mod32_c, ua);
            let sum_sg = mk_nat_add(tp.arena_mut(), sn_t, gn_t);
            let mm_sg = tp.inst_term(mm, vec![(0, nat, sum_sg)]);
            let ua_s = tp.sym(ua);
            let strip = tp.trans_chain(&[m_ua, mm_sg, ua_s]);
            let aml_i = tp.inst_term(aml, vec![(0, nat, sn_t), (1, nat, gn_t)]);
            let ml_s = tp.sym(aml_i);
            let amr_i = tp.inst_term(amr, vec![(0, nat, m_sn), (1, nat, gn_t)]);
            let mr_s = tp.sym(amr_i);
            let rw = tp.app2_eq(add32_c, a1, a2);
            let dl_i = tp.inst_term(dl, vec![(0, nat, vd), (1, nat, vq1), (2, nat, vq2)]);
            let dl_s = tp.sym(dl_i);
            let eq_fin = tp.trans_chain(&[ss_i, strip, ml_s, mr_s, rw, dl_s]);
            let q_wit = mk_p34_add32(tp.arena_mut(), vq1, vq2);
            let sum_sn = mk_p34_sum(tp.arena_mut(), sn, vg);
            let ms_sn = mk_p34_mod32(tp.arena_mut(), sum_sn);
            let dq = mk_p34_mul32(tp.arena_mut(), vd, vq);
            let eq_q = tp.arena_mut().mk_eq_typed(nat, ms_sn, dq);
            let lam_q = mk_lam(tp.arena_mut(), 4, nat, eq_q);
            let ex_out = tp.exists_intro(l, nat, lam_q, q_wit, eq_fin);
            let e2 = tp.exists_elim(l, ex2, 6, nat, ex_out);
            let e1 = tp.exists_elim(l, ex1, 5, nat, e2);
            let dh = tp.disch(l, h, e1);
            let bsn = tp.beta(pred, sn);
            let psn = tp.eq_mp_rev(bsn, dh);
            let dp = tp.disch(l, pn, psn);
            tp.forall_intro(l, 0, nat, dp)
        };
        let all_n = nat_induction_step(&mut tp, nl, pred, p0, ps);
        let _ = tp.forall_elim(l, all_n, vn);
        admit_tp(core, &tp, "p34_sum_div_by")?
    };

    // diffn_mul_leibniz:
    // `⊢ C_P34_MOD32 (C_P34_DIFFN k (C_P34_MUL f g) x)
    //     = C_P34_SUM (SUC k) (\i. C_P34_MUL32 (C_P34_BINOM k i) (C_P34_MUL32 (C_P34_DIFFN i f (x + (k - i))) (C_P34_DIFFN (k - i) g x)))`
    let diffn_mul_leibniz = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let n_to_n = a.ty_fun(nat, nat);
        let vk = a.mk_fvar(0, nat);
        let vf = a.mk_fvar(1, n_to_n);
        let vg = a.mk_fvar(2, n_to_n);
        let vx = a.mk_fvar(3, nat);
        let vi = a.mk_fvar(4, nat);
        let nz = mk_nat_zero(&mut a);
        let c_mul = a.mk_const0(C_P34_MUL);
        let mul_fg = mk_app2(&mut a, c_mul, vf, vg);

        let mk_term = |a: &mut HolArena, k: TermId, x: TermId, i: TermId| {
            let bki = mk_p34_binom(a, k, i);
            let kmi = mk_nat_sub(a, k, i);
            let x_kmi = mk_nat_add(a, x, kmi);
            let df = mk_p34_diffn(a, i, vf, x_kmi);
            let dg = mk_p34_diffn(a, kmi, vg, x);
            let prod = mk_p34_mul32(a, df, dg);
            mk_p34_mul32(a, bki, prod)
        };
        let mk_rhs = |a: &mut HolArena, k: TermId, x: TermId| {
            let body = mk_term(a, k, x, vi);
            let lam = mk_lam(a, 4, nat, body);
            let sk = mk_nat_suc(a, k);
            mk_p34_sum(a, sk, lam)
        };
        let dn0 = mk_p34_diffn(&mut a, vk, mul_fg, vx);
        let lhs0 = mk_p34_mod32(&mut a, dn0);
        let rhs0 = mk_rhs(&mut a, vk, vx);
        let eq0 = a.mk_eq_typed(nat, lhs0, rhs0);
        let all_x0 = mk_c_forall(&mut a, 3, nat, eq0);
        let pred = mk_lam(&mut a, 0, nat, all_x0);

        let mut tp = TheoryProof::new(&mut a);
        let dz = ref_core(core, &mut tp, defs.diffn_zero)?;
        let ds = ref_core(core, &mut tp, defs.diffn_suc)?;
        let d1u = ref_core(core, &mut tp, defs.diff1_unf)?;
        let mu = ref_core(core, &mut tp, defs.mul_unf)?;
        let dsm = ref_core(core, &mut tp, diffn_suc_mod32)?;
        let sz_s = ref_core(core, &mut tp, defs.sum_zero)?;
        let ss_s = ref_core(core, &mut tp, defs.sum_suc)?;
        let s_ext = ref_core(core, &mut tp, sum_ext)?;
        let s_add = ref_core(core, &mut tp, sum_add)?;
        let s_sub = ref_core(core, &mut tp, sum_sub)?;
        let s_front = ref_core(core, &mut tp, sum_suc_front)?;
        let leib = ref_core(core, &mut tp, r.sub32_mul_leibniz)?;
        let msr = ref_core(core, &mut tp, r.mul32_sub32_r)?;
        let mdr = ref_core(core, &mut tp, r.mul32_distrib_r)?;
        let mdl = ref_core(core, &mut tp, r.mul32_distrib_l)?;
        let m1l = ref_core(core, &mut tp, r.mul32_one_l)?;
        let aml = ref_core(core, &mut tp, r.add32_mod_l)?;
        let amr = ref_core(core, &mut tp, r.add32_mod_r)?;
        let aa = ref_core(core, &mut tp, r.add32_assoc)?;
        let azl = ref_core(core, &mut tp, r.add32_zero_l)?;
        let sml = ref_core(core, &mut tp, r.sub32_mod_l)?;
        let smr = ref_core(core, &mut tp, r.sub32_mod_r)?;
        let u_mul = ref_core(core, &mut tp, defs.mul32_unf)?;
        let u_add = ref_core(core, &mut tp, defs.add32_unf)?;
        let mm = ref_core(core, &mut tp, m.mod32_mod32)?;
        let bzr = ref_core(core, &mut tp, binom_zero_r)?;
        let bss = ref_core(core, &mut tp, binom_suc_suc)?;
        let bself = ref_core(core, &mut tp, binom_self)?;
        let n_sz = ref_core(core, &mut tp, prov.nat_sub_zero)?;
        let n_sself = ref_core(core, &mut tp, nat_sub_self)?;
        let n_ssuc = ref_core(core, &mut tp, nat_sub_suc_suc)?;
        let n_sub_eq = ref_core(core, &mut tp, nat_sub_eq_suc_sub)?;
        let n_azr = ref_core(core, &mut tp, prov.nat_add_zero_r)?;
        let n_as = ref_core(core, &mut tp, prov.nat_add_suc)?;
        let n_asr = ref_core(core, &mut tp, prov.nat_add_suc_r)?;
        let lsi = ref_core(core, &mut tp, prov.nat_lt_suc_iff)?;
        let ltu = ref_core(core, &mut tp, r.nat_lt_unf)?;
        let mod32_c = tp.arena_mut().mk_const0(C_P34_MOD32);
        let mul32_c = tp.arena_mut().mk_const0(C_P34_MUL32);
        let add32_c = tp.arena_mut().mk_const0(C_P34_ADD32);
        let sub32_c = tp.arena_mut().mk_const0(C_P34_SUB32);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let c_dn = tp.arena_mut().mk_const0(C_P34_DIFFN);
        let _ = (aml, amr, mdr);

        let p0 = {
            let rx = tp.refl(vx);
            let dz_m = tp.inst_term(dz, vec![(0, n_to_n, mul_fg)]);
            let dz_mx = tp.mk_comb(dz_m, rx);
            let s1 = tp.app_eq(mod32_c, dz_mx);
            let mu_i = tp.inst_term(mu, vec![(0, n_to_n, vf), (1, n_to_n, vg), (2, nat, vx)]);
            let s2 = tp.app_eq(mod32_c, mu_i);
            let fx = tp.arena_mut().mk_app(vf, vx);
            let gx = tp.arena_mut().mk_app(vg, vx);
            let um = tp.inst_term(u_mul, vec![(0, nat, fx), (1, nat, gx)]);
            let m_um = tp.app_eq(mod32_c, um);
            let fx_gx = mk_nat_mul(tp.arena_mut(), fx, gx);
            let mm_fg = tp.inst_term(mm, vec![(0, nat, fx_gx)]);
            let um_s = tp.sym(um);
            let strip = tp.trans_chain(&[m_um, mm_fg, um_s]);
            let lhs_fg = tp.trans_chain(&[s1, s2, strip]);

            let t0_body = mk_term(tp.arena_mut(), nz, vx, vi);
            let lam0 = mk_lam(tp.arena_mut(), 4, nat, t0_body);
            let r1 = tp.inst_term(ss_s, vec![(0, nat, nz), (1, n_to_n, lam0)]);
            let sz0 = tp.inst_term(sz_s, vec![(0, n_to_n, lam0)]);
            let b0 = tp.beta(lam0, nz);
            let r2 = tp.app2_eq(add32_c, sz0, b0);
            let t0_tm = mk_term(tp.arena_mut(), nz, vx, nz);
            let r3 = tp.inst_term(azl, vec![(0, nat, t0_tm)]);
            let b00 = tp.inst_term(bzr, vec![(0, nat, nz)]);
            let sub00 = tp.inst_term(n_sz, vec![(0, nat, nz)]);
            let ax0 = tp.app2_eq(add_c, rx, sub00);
            let azr_x = tp.inst_term(n_azr, vec![(0, nat, vx)]);
            let x0_eq = tp.trans(ax0, azr_x);
            let dzf = tp.inst_term(dz, vec![(0, n_to_n, vf)]);
            let df0 = tp.mk_comb(dzf, x0_eq);
            let r_vg = tp.refl(vg);
            let dn_rw = tp.app2_eq(c_dn, sub00, r_vg);
            let dg0_a = tp.mk_comb(dn_rw, rx);
            let dzg = tp.inst_term(dz, vec![(0, n_to_n, vg)]);
            let dg0_b = tp.mk_comb(dzg, rx);
            let dg0 = tp.trans(dg0_a, dg0_b);
            let p_rw = tp.app2_eq(mul32_c, df0, dg0);
            let b_prw = tp.app2_eq(mul32_c, b00, p_rw);
            let mfg = mk_p34_mul32(tp.arena_mut(), fx, gx);
            let m1_fg = tp.inst_term(m1l, vec![(0, nat, mfg)]);
            let m1_rw = tp.trans(b_prw, m1_fg);
            let m_m1 = tp.app_eq(mod32_c, m1_rw);
            let m_st = tp.app_eq(mod32_c, strip);
            let r4_b = tp.trans(m_st, strip);
            let r4 = tp.trans(m_m1, r4_b);
            let rhs_fg = tp.trans_chain(&[r1, r2, r3, r4]);
            let rhs_s = tp.sym(rhs_fg);
            let eq = tp.trans(lhs_fg, rhs_s);
            let all_x = tp.forall_intro(l, 3, nat, eq);
            let bz = tp.beta(pred, nz);
            tp.eq_mp_rev(bz, all_x)
        };

        let ps = {
            let pk = tp.arena_mut().mk_app(pred, vk);
            let apk = tp.assume(pk);
            let bvk = tp.beta(pred, vk);
            let ih = tp.eq_mp(bvk, apk);
            let sk = mk_nat_suc(tp.arena_mut(), vk);
            let sx = mk_nat_suc(tp.arena_mut(), vx);
            let rx = tp.refl(vx);

            let l0 = tp.inst_term(dsm, vec![(0, nat, vk), (1, n_to_n, mul_fg), (2, nat, vx)]);
            let ds_m = tp.inst_term(ds, vec![(0, nat, vk), (1, n_to_n, mul_fg)]);
            let l1 = tp.mk_comb(ds_m, rx);
            let dn_m = mk_app2(tp.arena_mut(), c_dn, vk, mul_fg);
            let l2 = tp.inst_term(d1u, vec![(0, n_to_n, dn_m), (1, nat, vx)]);
            let a_t = tp.arena_mut().mk_app(dn_m, sx);
            let b_t = tp.arena_mut().mk_app(dn_m, vx);
            let sml_i = tp.inst_term(sml, vec![(0, nat, a_t), (1, nat, b_t)]);
            let ml_s = tp.sym(sml_i);
            let m_at = mk_p34_mod32(tp.arena_mut(), a_t);
            let smr_i = tp.inst_term(smr, vec![(0, nat, m_at), (1, nat, b_t)]);
            let mr_s = tp.sym(smr_i);
            let ih_sx = tp.forall_elim(l, ih, sx);
            let ih_x = tp.forall_elim(l, ih, vx);
            let l3 = tp.app2_eq(sub32_c, ih_sx, ih_x);
            let t_sx = mk_term(tp.arena_mut(), vk, sx, vi);
            let lam_sx = mk_lam(tp.arena_mut(), 4, nat, t_sx);
            let t_x = mk_term(tp.arena_mut(), vk, vx, vi);
            let lam_x = mk_lam(tp.arena_mut(), 4, nat, t_x);
            let l4 = tp.inst_term(s_sub, vec![(0, nat, sk), (1, n_to_n, lam_sx), (2, n_to_n, lam_x)]);

            let lam_a = {
                let bki = mk_p34_binom(tp.arena_mut(), vk, vi);
                let kmi = mk_nat_sub(tp.arena_mut(), vk, vi);
                let sk_mi = mk_nat_suc(tp.arena_mut(), kmi);
                let x_skmi = mk_nat_add(tp.arena_mut(), vx, sk_mi);
                let df = mk_p34_diffn(tp.arena_mut(), vi, vf, x_skmi);
                let dg = mk_p34_diffn(tp.arena_mut(), sk_mi, vg, vx);
                let pd = mk_p34_mul32(tp.arena_mut(), df, dg);
                let bt = mk_p34_mul32(tp.arena_mut(), bki, pd);
                mk_lam(tp.arena_mut(), 4, nat, bt)
            };
            let lam_b = {
                let bki = mk_p34_binom(tp.arena_mut(), vk, vi);
                let kmi = mk_nat_sub(tp.arena_mut(), vk, vi);
                let x_kmi = mk_nat_add(tp.arena_mut(), vx, kmi);
                let si = mk_nat_suc(tp.arena_mut(), vi);
                let df = mk_p34_diffn(tp.arena_mut(), si, vf, x_kmi);
                let dg = mk_p34_diffn(tp.arena_mut(), kmi, vg, vx);
                let pd = mk_p34_mul32(tp.arena_mut(), df, dg);
                let bt = mk_p34_mul32(tp.arena_mut(), bki, pd);
                mk_lam(tp.arena_mut(), 4, nat, bt)
            };
            let la_i = tp.arena_mut().mk_app(lam_a, vi);
            let lb_i = tp.arena_mut().mk_app(lam_b, vi);
            let ab_i = mk_p34_add32(tp.arena_mut(), la_i, lb_i);
            let lam_ab = mk_lam(tp.arena_mut(), 4, nat, ab_i);
            let lsx_i = tp.arena_mut().mk_app(lam_sx, vi);
            let lx_i = tp.arena_mut().mk_app(lam_x, vi);
            let sub_i = mk_p34_sub32(tp.arena_mut(), lsx_i, lx_i);
            let lam_sub = mk_lam(tp.arena_mut(), 4, nat, sub_i);

            let ext_ab = {
                let h_lt = mk_nat_lt(tp.arena_mut(), vi, sk);
                let b_sub = tp.beta(lam_sub, vi);
                let b_sx = tp.beta(lam_sx, vi);
                let b_x = tp.beta(lam_x, vi);
                let s_e1 = tp.app2_eq(sub32_c, b_sx, b_x);
                let bki = mk_p34_binom(tp.arena_mut(), vk, vi);
                let kmi = mk_nat_sub(tp.arena_mut(), vk, vi);
                let sx_kmi = mk_nat_add(tp.arena_mut(), sx, kmi);
                let x_kmi = mk_nat_add(tp.arena_mut(), vx, kmi);
                let df1 = mk_p34_diffn(tp.arena_mut(), vi, vf, sx_kmi);
                let dg1 = mk_p34_diffn(tp.arena_mut(), kmi, vg, sx);
                let df0 = mk_p34_diffn(tp.arena_mut(), vi, vf, x_kmi);
                let dg0 = mk_p34_diffn(tp.arena_mut(), kmi, vg, vx);
                let m1 = mk_p34_mul32(tp.arena_mut(), df1, dg1);
                let m0 = mk_p34_mul32(tp.arena_mut(), df0, dg0);
                let msr_i = tp.inst_term(msr, vec![(0, nat, bki), (1, nat, m1), (2, nat, m0)]);
                let msr_s = tp.sym(msr_i);
                let lb = tp.inst_term(leib, vec![(0, nat, df1), (1, nat, dg1), (2, nat, df0), (3, nat, dg0)]);
                let as1 = tp.inst_term(n_as, vec![(0, nat, vx), (1, nat, kmi)]);
                let as2_raw = tp.inst_term(n_asr, vec![(0, nat, vx), (1, nat, kmi)]);
                let as2 = tp.sym(as2_raw);
                let sx_eq_xs = tp.trans(as1, as2);
                let dn_if = mk_app2(tp.arena_mut(), c_dn, vi, vf);
                let dn_kg = mk_app2(tp.arena_mut(), c_dn, kmi, vg);
                let r_dnif = tp.refl(dn_if);
                let df1_to_xs = tp.mk_comb(r_dnif, sx_eq_xs);
                let df1_to_suc = tp.mk_comb(r_dnif, as1);
                let d1g_u = tp.inst_term(d1u, vec![(0, n_to_n, dn_kg), (1, nat, vx)]);
                let d1g_s = tp.sym(d1g_u);
                let dsg_i = tp.inst_term(ds, vec![(0, nat, kmi), (1, n_to_n, vg)]);
                let dsg_c = tp.mk_comb(dsg_i, rx);
                let dsg_s = tp.sym(dsg_c);
                let dg_sub = tp.trans(d1g_s, dsg_s);
                let r_df0 = tp.refl(df0);
                let df_s1 = tp.app2_eq(sub32_c, df1_to_suc, r_df0);
                let d1f_u = tp.inst_term(d1u, vec![(0, n_to_n, dn_if), (1, nat, x_kmi)]);
                let d1f_s = tp.sym(d1f_u);
                let dsf_i = tp.inst_term(ds, vec![(0, nat, vi), (1, n_to_n, vf)]);
                let r_xkmi = tp.refl(x_kmi);
                let dsf_c = tp.mk_comb(dsf_i, r_xkmi);
                let dsf_s = tp.sym(dsf_c);
                let df_sub = tp.trans_chain(&[df_s1, d1f_s, dsf_s]);
                let p_a = tp.app2_eq(mul32_c, df1_to_xs, dg_sub);
                let r_dg0 = tp.refl(dg0);
                let p_b = tp.app2_eq(mul32_c, df_sub, r_dg0);
                let pab = tp.app2_eq(add32_c, p_a, p_b);
                let inner_rw = tp.trans(lb, pab);
                let r_bki = tp.refl(bki);
                let s_e2 = tp.app2_eq(mul32_c, r_bki, inner_rw);
                let sk_mi = mk_nat_suc(tp.arena_mut(), kmi);
                let x_skmi = mk_nat_add(tp.arena_mut(), vx, sk_mi);
                let df_a = mk_p34_diffn(tp.arena_mut(), vi, vf, x_skmi);
                let dg_a = mk_p34_diffn(tp.arena_mut(), sk_mi, vg, vx);
                let pa_tm = mk_p34_mul32(tp.arena_mut(), df_a, dg_a);
                let si = mk_nat_suc(tp.arena_mut(), vi);
                let df_b = mk_p34_diffn(tp.arena_mut(), si, vf, x_kmi);
                let pb_tm = mk_p34_mul32(tp.arena_mut(), df_b, dg0);
                let dist_i = tp.inst_term(mdl, vec![(0, nat, bki), (1, nat, pa_tm), (2, nat, pb_tm)]);
                let ba_raw = tp.beta(lam_a, vi);
                let ba_s = tp.sym(ba_raw);
                let bb_raw = tp.beta(lam_b, vi);
                let bb_s = tp.sym(bb_raw);
                let a_bb = tp.app2_eq(add32_c, ba_s, bb_s);
                let bab_raw = tp.beta(lam_ab, vi);
                let bab_s = tp.sym(bab_raw);
                let back_ab = tp.trans(a_bb, bab_s);
                let eq_i = tp.trans_chain(&[b_sub, s_e1, msr_s, s_e2, dist_i, back_ab]);
                let d_lt = tp.disch(l, h_lt, eq_i);
                let all_i = tp.forall_intro(l, 4, nat, d_lt);
                let sext_i = tp.inst_term(s_ext, vec![(0, nat, sk), (1, n_to_n, lam_sub), (2, n_to_n, lam_ab)]);
                tp.mp(l, sext_i, all_i)
            };
            let sadd_i = tp.inst_term(s_add, vec![(0, nat, sk), (1, n_to_n, lam_a), (2, n_to_n, lam_b)]);
            let split_ab = tp.sym(sadd_i);

            let sa_front = tp.inst_term(s_front, vec![(0, nat, vk), (1, n_to_n, lam_a)]);
            let sb_back = tp.inst_term(ss_s, vec![(0, nat, vk), (1, n_to_n, lam_b)]);
            let r_split = tp.app2_eq(add32_c, sa_front, sb_back);

            let si_v = mk_nat_suc(tp.arena_mut(), vi);
            let la_si = tp.arena_mut().mk_app(lam_a, si_v);
            let lam_a_sh = mk_lam(tp.arena_mut(), 4, nat, la_si);
            let a0_tm = tp.arena_mut().mk_app(lam_a, nz);
            let bk_tm = tp.arena_mut().mk_app(lam_b, vk);
            let sum_ash = mk_p34_sum(tp.arena_mut(), vk, lam_a_sh);
            let sum_bk = mk_p34_sum(tp.arena_mut(), vk, lam_b);

            let a0_sash = mk_p34_add32(tp.arena_mut(), a0_tm, sum_ash);
            let aa1 = tp.inst_term(aa, vec![(0, nat, a0_sash), (1, nat, sum_bk), (2, nat, bk_tm)]);
            let re1 = tp.sym(aa1);
            let aa2 = tp.inst_term(aa, vec![(0, nat, a0_tm), (1, nat, sum_ash), (2, nat, sum_bk)]);
            let r_bk = tp.refl(bk_tm);
            let re2 = tp.app2_eq(add32_c, aa2, r_bk);
            let comb_mid = tp.inst_term(s_add, vec![(0, nat, vk), (1, n_to_n, lam_a_sh), (2, n_to_n, lam_b)]);

            let t_sk = mk_term(tp.arena_mut(), sk, vx, vi);
            let lam_sk = mk_lam(tp.arena_mut(), 4, nat, t_sk);
            let lsk_si = tp.arena_mut().mk_app(lam_sk, si_v);
            let lam_sk_sh = mk_lam(tp.arena_mut(), 4, nat, lsk_si);

            let eq_a0 = {
                let ba0 = tp.beta(lam_a, nz);
                let bz_k = tp.inst_term(bzr, vec![(0, nat, vk)]);
                let bz_sk = tp.inst_term(bzr, vec![(0, nat, sk)]);
                let bz_sk_s = tp.sym(bz_sk);
                let b0_eq = tp.trans(bz_k, bz_sk_s);
                let sz_k = tp.inst_term(n_sz, vec![(0, nat, vk)]);
                let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
                let s_szk = tp.app_eq(suc_c, sz_k);
                let sz_sk = tp.inst_term(n_sz, vec![(0, nat, sk)]);
                let sz_sk_s = tp.sym(sz_sk);
                let sub_eq = tp.trans(s_szk, sz_sk_s);
                let dn0f = mk_app2(tp.arena_mut(), c_dn, nz, vf);
                let r_dn0f = tp.refl(dn0f);
                let ax_sub = tp.app2_eq(add_c, rx, sub_eq);
                let df_rw = tp.mk_comb(r_dn0f, ax_sub);
                let r_vg = tp.refl(vg);
                let dn_sub = tp.app2_eq(c_dn, sub_eq, r_vg);
                let dg_rw = tp.mk_comb(dn_sub, rx);
                let p_rw = tp.app2_eq(mul32_c, df_rw, dg_rw);
                let t_eq = tp.app2_eq(mul32_c, b0_eq, p_rw);
                let bsk0 = tp.beta(lam_sk, nz);
                let bsk0_s = tp.sym(bsk0);
                tp.trans_chain(&[ba0, t_eq, bsk0_s])
            };
            let eq_bk = {
                let bbk = tp.beta(lam_b, vk);
                let bs_k = tp.inst_term(bself, vec![(0, nat, vk)]);
                let bs_sk = tp.inst_term(bself, vec![(0, nat, sk)]);
                let bs_sk_s = tp.sym(bs_sk);
                let b_eq = tp.trans(bs_k, bs_sk_s);
                let ss_k = tp.inst_term(n_sself, vec![(0, nat, vk)]);
                let ss_sk = tp.inst_term(n_sself, vec![(0, nat, sk)]);
                let ss_sk_s = tp.sym(ss_sk);
                let sub_eq = tp.trans(ss_k, ss_sk_s);
                let dnskf = mk_app2(tp.arena_mut(), c_dn, sk, vf);
                let r_dnskf = tp.refl(dnskf);
                let ax_sub = tp.app2_eq(add_c, rx, sub_eq);
                let df_rw = tp.mk_comb(r_dnskf, ax_sub);
                let r_vg = tp.refl(vg);
                let dn_sub = tp.app2_eq(c_dn, sub_eq, r_vg);
                let dg_rw = tp.mk_comb(dn_sub, rx);
                let p_rw = tp.app2_eq(mul32_c, df_rw, dg_rw);
                let t_eq = tp.app2_eq(mul32_c, b_eq, p_rw);
                let bskk = tp.beta(lam_sk, sk);
                let bskk_s = tp.sym(bskk);
                tp.trans_chain(&[bbk, t_eq, bskk_s])
            };
            let lash_i = tp.arena_mut().mk_app(lam_a_sh, vi);
            let lb_i2 = tp.arena_mut().mk_app(lam_b, vi);
            let mid_body = mk_p34_add32(tp.arena_mut(), lash_i, lb_i2);
            let lam_mid = mk_lam(tp.arena_mut(), 4, nat, mid_body);
            let eq_mid = {
                let h_lt = mk_nat_lt(tp.arena_mut(), vi, vk);
                let a_lt = tp.assume(h_lt);
                let si = mk_nat_suc(tp.arena_mut(), vi);
                let b1 = tp.beta(lam_mid, vi);
                let bash_i = tp.beta(lam_a_sh, vi);
                let ba_si = tp.beta(lam_a, si);
                let ba_i = tp.trans(bash_i, ba_si);
                let bb_i = tp.beta(lam_b, vi);
                let sub_eq_i = tp.inst_term(n_sub_eq, vec![(0, nat, vi), (1, nat, vk)]);
                let eq_kmi = tp.mp(l, sub_eq_i, a_lt);
                let eq_sk_si = tp.inst_term(n_ssuc, vec![(0, nat, vk), (1, nat, vi)]);
                let sk_m_si = mk_nat_sub(tp.arena_mut(), sk, si);
                let eq_kmi_s = tp.sym(eq_kmi);
                let eq_sk_si_s = tp.sym(eq_sk_si);
                let to_sk_si_a = tp.trans(eq_kmi_s, eq_sk_si_s);
                let to_sk_si_b = eq_sk_si_s;
                let dn_sif = mk_app2(tp.arena_mut(), c_dn, si, vf);
                let r_dnsif = tp.refl(dn_sif);
                let r_vg = tp.refl(vg);
                let ax_a = tp.app2_eq(add_c, rx, to_sk_si_a);
                let dfa_rw = tp.mk_comb(r_dnsif, ax_a);
                let dga_c = tp.app2_eq(c_dn, to_sk_si_a, r_vg);
                let dga_rw = tp.mk_comb(dga_c, rx);
                let p_a_rw = tp.app2_eq(mul32_c, dfa_rw, dga_rw);
                let ax_b = tp.app2_eq(add_c, rx, to_sk_si_b);
                let dfb_rw = tp.mk_comb(r_dnsif, ax_b);
                let dgb_c = tp.app2_eq(c_dn, to_sk_si_b, r_vg);
                let dgb_rw = tp.mk_comb(dgb_c, rx);
                let p_b_rw = tp.app2_eq(mul32_c, dfb_rw, dgb_rw);
                let b_ksi = mk_p34_binom(tp.arena_mut(), vk, si);
                let b_ki = mk_p34_binom(tp.arena_mut(), vk, vi);
                let r_bksi = tp.refl(b_ksi);
                let r_bki = tp.refl(b_ki);
                let ma_rw = tp.app2_eq(mul32_c, r_bksi, p_a_rw);
                let ta_rw = tp.trans(ba_i, ma_rw);
                let mb_rw = tp.app2_eq(mul32_c, r_bki, p_b_rw);
                let tb_rw = tp.trans(bb_i, mb_rw);
                let x_sksi = mk_nat_add(tp.arena_mut(), vx, sk_m_si);
                let df_c = mk_p34_diffn(tp.arena_mut(), si, vf, x_sksi);
                let dg_c = mk_p34_diffn(tp.arena_mut(), sk_m_si, vg, vx);
                let common_p = mk_p34_mul32(tp.arena_mut(), df_c, dg_c);
                let ac_m = ref_core(core, &mut tp, r.add32_comm)?;
                let mdr_r = ref_core(core, &mut tp, r.mul32_distrib_r)?;
                let mml_r = ref_core(core, &mut tp, r.mul32_mod_l)?;
                let u_a = tp.inst_term(u_add, vec![(0, nat, b_ki), (1, nat, b_ksi)]);
                let s_ab = tp.app2_eq(add32_c, ta_rw, tb_rw);
                let m_ksi = mk_p34_mul32(tp.arena_mut(), b_ksi, common_p);
                let m_ki = mk_p34_mul32(tp.arena_mut(), b_ki, common_p);
                let s_comm = tp.inst_term(ac_m, vec![(0, nat, m_ksi), (1, nat, m_ki)]);
                let mdr_i = tp.inst_term(mdr_r, vec![(0, nat, b_ki), (1, nat, b_ksi), (2, nat, common_p)]);
                let mdr_s = tp.sym(mdr_i);
                let r_cp = tp.refl(common_p);
                let s_ua = tp.app2_eq(mul32_c, u_a, r_cp);
                let sum_b = mk_nat_add(tp.arena_mut(), b_ki, b_ksi);
                let s_mml = tp.inst_term(mml_r, vec![(0, nat, sum_b), (1, nat, common_p)]);
                let bss_i = tp.inst_term(bss, vec![(0, nat, vk), (1, nat, vi)]);
                let bss_s = tp.sym(bss_i);
                let s_bss = tp.app2_eq(mul32_c, bss_s, r_cp);
                let bsk_si = tp.beta(lam_sk, si);
                let bsk_si_s = tp.sym(bsk_si);
                let bsksh_i = tp.beta(lam_sk_sh, vi);
                let bsksh_s = tp.sym(bsksh_i);
                let s_sum = tp.trans_chain(&[b1, s_ab, s_comm, mdr_s, s_ua, s_mml, s_bss, bsk_si_s, bsksh_s]);
                let d_lt = tp.disch(l, h_lt, s_sum);
                let all_i = tp.forall_intro(l, 4, nat, d_lt);
                let sext_i = tp.inst_term(s_ext, vec![(0, nat, vk), (1, n_to_n, lam_mid), (2, n_to_n, lam_sk_sh)]);
                tp.mp(l, sext_i, all_i)
            };

            let mid_tot = tp.trans(comb_mid, eq_mid);
            let fc_a = tp.app2_eq(add32_c, eq_a0, mid_tot);
            let sf_sk = tp.inst_term(s_front, vec![(0, nat, vk), (1, n_to_n, lam_sk)]);
            let sf_sk_s = tp.sym(sf_sk);
            let front_comb = tp.trans(fc_a, sf_sk_s);
            let fc_bk = tp.app2_eq(add32_c, front_comb, eq_bk);
            let ss_sk = tp.inst_term(ss_s, vec![(0, nat, sk), (1, n_to_n, lam_sk)]);
            let ss_sk_s = tp.sym(ss_sk);
            let eq = tp.trans_chain(&[l0, l1, l2, ml_s, mr_s, l3, l4, ext_ab, split_ab, r_split, re1, re2, fc_bk, ss_sk_s]);
            let _ = (lsi, ltu);
            let all_x = tp.forall_intro(l, 3, nat, eq);
            let bsk = tp.beta(pred, sk);
            let psn = tp.eq_mp_rev(bsk, all_x);
            let dp = tp.disch(l, pk, psn);
            tp.forall_intro(l, 0, nat, dp)
        };
        let all_k = nat_induction_step(&mut tp, nl, pred, p0, ps);
        let pk = tp.forall_elim(l, all_k, vk);
        let _ = tp.forall_elim(l, pk, vx);
        admit_tp(core, &tp, "p34_diffn_mul_leibniz")?
    };

    // good_mul: `⊢ ∀f g. C_P34_GOOD f ==> C_P34_GOOD g ==> C_P34_GOOD (C_P34_MUL f g)`
    let good_mul = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let n_to_n = a.ty_fun(nat, nat);
        let vf = a.mk_fvar(11, n_to_n);
        let vg = a.mk_fvar(12, n_to_n);
        let vk = a.mk_fvar(1, nat);
        let vx = a.mk_fvar(2, nat);
        let vi = a.mk_fvar(4, nat);
        let vq = a.mk_fvar(3, nat);
        let vq1 = a.mk_fvar(5, nat);
        let vq2 = a.mk_fvar(6, nat);
        let c_mul = a.mk_const0(C_P34_MUL);
        let mul_fg = mk_app2(&mut a, c_mul, vf, vg);
        let h_gf = mk_p34_good(&mut a, vf);
        let h_gg = mk_p34_good(&mut a, vg);
        let mut tp = TheoryProof::new(&mut a);
        let gu = ref_core(core, &mut tp, defs.good_unf)?;
        let dml = ref_core(core, &mut tp, diffn_mul_leibniz)?;
        let sdb = ref_core(core, &mut tp, sum_div_by)?;
        let fbi = ref_core(core, &mut tp, fact_binom_id)?;
        let mml = ref_core(core, &mut tp, r.mul32_mod_l)?;
        let mmr = ref_core(core, &mut tp, r.mul32_mod_r)?;
        let ma = ref_core(core, &mut tp, r.mul32_assoc)?;
        let mc = ref_core(core, &mut tp, r.mul32_comm)?;
        let u_mul = ref_core(core, &mut tp, defs.mul32_unf)?;
        let mm = ref_core(core, &mut tp, m.mod32_mod32)?;
        let lsi = ref_core(core, &mut tp, prov.nat_lt_suc_iff)?;
        let mod32_c = tp.arena_mut().mk_const0(C_P34_MOD32);
        let mul32_c = tp.arena_mut().mk_const0(C_P34_MUL32);

        let af = tp.assume(h_gf);
        let ag = tp.assume(h_gg);
        let gu_f = tp.inst_term(gu, vec![(0, n_to_n, vf)]);
        let gu_g = tp.inst_term(gu, vec![(0, n_to_n, vg)]);
        let uf = tp.eq_mp(gu_f, af);
        let ug = tp.eq_mp(gu_g, ag);

        let kmi = mk_nat_sub(tp.arena_mut(), vk, vi);
        let x_kmi = mk_nat_add(tp.arena_mut(), vx, kmi);
        let bki = mk_p34_binom(tp.arena_mut(), vk, vi);
        let df = mk_p34_diffn(tp.arena_mut(), vi, vf, x_kmi);
        let dg = mk_p34_diffn(tp.arena_mut(), kmi, vg, vx);
        let prod_dfdg = mk_p34_mul32(tp.arena_mut(), df, dg);
        let term_i = mk_p34_mul32(tp.arena_mut(), bki, prod_dfdg);
        let lam_t = mk_lam(tp.arena_mut(), 4, nat, term_i);
        let sk = mk_nat_suc(tp.arena_mut(), vk);
        let fk = mk_p34_fact(tp.arena_mut(), vk);
        let fi = mk_p34_fact(tp.arena_mut(), vi);
        let fkmi = mk_p34_fact(tp.arena_mut(), kmi);

        let h_each = {
            let h_lt = mk_nat_lt(tp.arena_mut(), vi, sk);
            let a_lt = tp.assume(h_lt);
            let lsi_i = tp.inst_term(lsi, vec![(0, nat, vi), (1, nat, vk)]);
            let i_le_k = tp.eq_mp(lsi_i, a_lt);
            let fbi_t = tp.inst_term(fbi, vec![(0, nat, vk), (1, nat, vi)]);
            let fbi_i = tp.mp(l, fbi_t, i_le_k);

            let uf_i = tp.forall_elim(l, uf, vi);
            let ex1 = tp.forall_elim(l, uf_i, x_kmi);
            let ug_k = tp.forall_elim(l, ug, kmi);
            let ex2 = tp.forall_elim(l, ug_k, vx);
            let m_df = mk_p34_mod32(tp.arena_mut(), df);
            let fi_q1_t = mk_p34_mul32(tp.arena_mut(), fi, vq1);
            let eq1_tm = tp.arena_mut().mk_eq_typed(nat, m_df, fi_q1_t);
            let m_dg = mk_p34_mod32(tp.arena_mut(), dg);
            let fkmi_q2_t = mk_p34_mul32(tp.arena_mut(), fkmi, vq2);
            let eq2_tm = tp.arena_mut().mk_eq_typed(nat, m_dg, fkmi_q2_t);
            let a1 = tp.assume(eq1_tm);
            let a2 = tp.assume(eq2_tm);

            let bt = tp.beta(lam_t, vi);
            let prod_d = mk_p34_mul32(tp.arena_mut(), df, dg);
            let um_t = tp.inst_term(u_mul, vec![(0, nat, bki), (1, nat, prod_d)]);
            let m_umt = tp.app_eq(mod32_c, um_t);
            let b_pd = mk_nat_mul(tp.arena_mut(), bki, prod_d);
            let mm_bpd = tp.inst_term(mm, vec![(0, nat, b_pd)]);
            let umt_s = tp.sym(um_t);
            let strip_t = tp.trans_chain(&[m_umt, mm_bpd, umt_s]);
            let mml_d = tp.inst_term(mml, vec![(0, nat, df), (1, nat, dg)]);
            let mml_ds = tp.sym(mml_d);
            let mmr_d = tp.inst_term(mmr, vec![(0, nat, m_df), (1, nat, dg)]);
            let mmr_ds = tp.sym(mmr_d);
            let rw_d = tp.app2_eq(mul32_c, a1, a2);
            let m_df_dg = tp.trans_chain(&[mml_ds, mmr_ds, rw_d]);
            let fi_q1 = mk_p34_mul32(tp.arena_mut(), fi, vq1);
            let fi_fkmi = mk_p34_mul32(tp.arena_mut(), fi, fkmi);
            let q1_q2 = mk_p34_mul32(tp.arena_mut(), vq1, vq2);
            let ma1 = tp.inst_term(ma, vec![(0, nat, fi_q1), (1, nat, fkmi), (2, nat, vq2)]);
            let ma1_s = tp.sym(ma1);
            let ma2 = tp.inst_term(ma, vec![(0, nat, fi), (1, nat, vq1), (2, nat, fkmi)]);
            let r_fi = tp.refl(fi);
            let mc_q = tp.inst_term(mc, vec![(0, nat, vq1), (1, nat, fkmi)]);
            let s_mc = tp.app2_eq(mul32_c, r_fi, mc_q);
            let ma3 = tp.inst_term(ma, vec![(0, nat, fi), (1, nat, fkmi), (2, nat, vq1)]);
            let ma3_s = tp.sym(ma3);
            let r_mid = tp.trans_chain(&[ma2, s_mc, ma3_s]);
            let r_vq2 = tp.refl(vq2);
            let s_rmid = tp.app2_eq(mul32_c, r_mid, r_vq2);
            let ma4 = tp.inst_term(ma, vec![(0, nat, fi_fkmi), (1, nat, vq1), (2, nat, vq2)]);
            let rear1 = tp.trans_chain(&[ma1_s, s_rmid, ma4]);
            let r_bki = tp.refl(bki);
            let d_r1 = tp.trans(m_df_dg, rear1);
            let b_dr1 = tp.app2_eq(mul32_c, r_bki, d_r1);
            let ma5 = tp.inst_term(ma, vec![(0, nat, bki), (1, nat, fi_fkmi), (2, nat, q1_q2)]);
            let ma5_s = tp.sym(ma5);
            let rear2 = tp.trans(b_dr1, ma5_s);
            let um_ff = tp.inst_term(u_mul, vec![(0, nat, fi), (1, nat, fkmi)]);
            let b_umff = tp.app2_eq(mul32_c, r_bki, um_ff);
            let fi_fkmi_n = mk_nat_mul(tp.arena_mut(), fi, fkmi);
            let mmr_ff = tp.inst_term(mmr, vec![(0, nat, bki), (1, nat, fi_fkmi_n)]);
            let um_bff = tp.inst_term(u_mul, vec![(0, nat, bki), (1, nat, fi_fkmi_n)]);
            let m_fbi = tp.app_eq(mod32_c, fbi_i);
            let bff_eq = tp.trans_chain(&[b_umff, mmr_ff, um_bff, m_fbi]);
            let m_bt = tp.app_eq(mod32_c, bt);
            let r_qq = tp.refl(q1_q2);
            let bff_qq = tp.app2_eq(mul32_c, bff_eq, r_qq);
            let mml_fk = tp.inst_term(mml, vec![(0, nat, fk), (1, nat, q1_q2)]);
            let fin_i = tp.trans_chain(&[m_bt, strip_t, rear2, bff_qq, mml_fk]);
            let lt_i = tp.arena_mut().mk_app(lam_t, vi);
            let m_lti = mk_p34_mod32(tp.arena_mut(), lt_i);
            let fk_q = mk_p34_mul32(tp.arena_mut(), fk, vq);
            let eq_q3 = tp.arena_mut().mk_eq_typed(nat, m_lti, fk_q);
            let lam_q3 = mk_lam(tp.arena_mut(), 3, nat, eq_q3);
            let ex_i = tp.exists_intro(l, nat, lam_q3, q1_q2, fin_i);
            let e2 = tp.exists_elim(l, ex2, 6, nat, ex_i);
            let e1 = tp.exists_elim(l, ex1, 5, nat, e2);
            let d_lt = tp.disch(l, h_lt, e1);
            tp.forall_intro(l, 4, nat, d_lt)
        };

        let sdb_i = tp.inst_term(sdb, vec![(0, nat, sk), (1, n_to_n, lam_t), (2, nat, fk)]);
        let ex_sum = tp.mp(l, sdb_i, h_each);
        let dml_i = tp.inst_term(dml, vec![(0, nat, vk), (1, n_to_n, vf), (2, n_to_n, vg), (3, nat, vx)]);
        let dk_m = mk_p34_diffn(tp.arena_mut(), vk, mul_fg, vx);
        let sum_tm = mk_p34_sum(tp.arena_mut(), sk, lam_t);
        let m_sum = mk_p34_mod32(tp.arena_mut(), sum_tm);
        let fk_q1 = mk_p34_mul32(tp.arena_mut(), fk, vq1);
        let eq_sum_tm = tp.arena_mut().mk_eq_typed(nat, m_sum, fk_q1);
        let a_sum = tp.assume(eq_sum_tm);
        let mm_dk = tp.inst_term(mm, vec![(0, nat, dk_m)]);
        let mm_dks = tp.sym(mm_dk);
        let m_dml = tp.app_eq(mod32_c, dml_i);
        let eq_fin = tp.trans_chain(&[mm_dks, m_dml, a_sum]);
        let m_dkm = mk_p34_mod32(tp.arena_mut(), dk_m);
        let fk_q = mk_p34_mul32(tp.arena_mut(), fk, vq);
        let eq_out = tp.arena_mut().mk_eq_typed(nat, m_dkm, fk_q);
        let lam_q_out = mk_lam(tp.arena_mut(), 3, nat, eq_out);
        let ex_out = tp.exists_intro(l, nat, lam_q_out, vq1, eq_fin);
        let done = tp.exists_elim(l, ex_sum, 5, nat, ex_out);
        let all_x = tp.forall_intro(l, 2, nat, done);
        let all_k = tp.forall_intro(l, 1, nat, all_x);
        let gu_m = tp.inst_term(gu, vec![(0, n_to_n, mul_fg)]);
        let res = tp.eq_mp_rev(gu_m, all_k);
        let dm = tp.disch_many(l, &[h_gf, h_gg], res);
        let f2 = tp.forall_intro(l, 12, n_to_n, dm);
        let _ = tp.forall_intro(l, 11, n_to_n, f2);
        admit_tp(core, &tp, "p34_good_mul")?
    };

    // 7. ring_fn_imp_good: `⊢ C_P34_IS_RING_FN f ==> C_P34_GOOD f`
    let ring_fn_imp_good = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let n_to_n = a.ty_fun(nat, nat);
        let vf = a.mk_fvar(0, n_to_n);
        let c_good = a.mk_const0(C_P34_GOOD);
        let h = mk_p34_is_ring_fn(&mut a, vf);
        let mut tp = TheoryProof::new(&mut a);
        let u = ref_core(core, &mut tp, defs.is_ring_fn_unf)?;
        let gv = ref_core(core, &mut tp, good_var)?;
        let gl = ref_core(core, &mut tp, good_lit)?;
        let ga = ref_core(core, &mut tp, good_add)?;
        let gs = ref_core(core, &mut tp, good_sub)?;
        let gm = ref_core(core, &mut tp, good_mul)?;
        let ah = tp.assume(h);
        let u_f = tp.inst_term(u, vec![(0, n_to_n, vf)]);
        let all_p = tp.eq_mp(u_f, ah);
        let imp_g = tp.forall_elim(l, all_p, c_good);
        let c4 = tp.conj(l, gs, gm);
        let c3 = tp.conj(l, ga, c4);
        let c2 = tp.conj(l, gl, c3);
        let closed = tp.conj(l, gv, c2);
        let gf = tp.mp(l, imp_g, closed);
        let _ = tp.disch(l, h, gf);
        admit_tp(core, &tp, "p34_ring_fn_imp_good")?
    };

    // 8. H_bv32_poly34_sep:
    // `⊢ ∀p q. C_P34_IS_RING_FN p ==> C_P34_IS_RING_FN q ==> C_P34_AGREES34 p q ==> C_P34_EQUIV p q`
    let h_bv32_poly34_sep = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let n_to_n = a.ty_fun(nat, nat);
        let vp = a.mk_fvar(0, n_to_n);
        let vq = a.mk_fvar(1, n_to_n);
        let vx = a.mk_fvar(2, nat);
        let vk = a.mk_fvar(3, nat);
        let vq_w = a.mk_fvar(4, nat);
        let n34 = mk_nat_lit(&mut a, 34);
        let c_sub = a.mk_const0(C_P34_SUB);
        let d_pq = mk_app2(&mut a, c_sub, vp, vq);
        let h_rp = mk_p34_is_ring_fn(&mut a, vp);
        let h_rq = mk_p34_is_ring_fn(&mut a, vq);
        let h_ag = mk_p34_agrees34(&mut a, vp, vq);

        let mut tp = TheoryProof::new(&mut a);
        let r_sub = ref_core(core, &mut tp, ring_sub)?;
        let r_good = ref_core(core, &mut tp, ring_fn_imp_good)?;
        let gu = ref_core(core, &mut tp, defs.good_unf)?;
        let f34 = ref_core(core, &mut tp, m.fact34_mod32_zero)?;
        let mml = ref_core(core, &mut tp, r.mul32_mod_l)?;
        let mzl = ref_core(core, &mut tp, r.mul32_zero_l)?;
        let zdp = ref_core(core, &mut tp, zero_of_diffn_zero_and_probes)?;
        let agu = ref_core(core, &mut tp, defs.agrees34_unf)?;
        let equ = ref_core(core, &mut tp, defs.equiv_unf)?;
        let subu = ref_core(core, &mut tp, defs.sub_unf)?;
        let sub_of = ref_core(core, &mut tp, r.sub32_eq_zero_of_eq)?;
        let sub_imp = ref_core(core, &mut tp, r.sub32_eq_zero_imp)?;
        let m0 = ref_core(core, &mut tp, r.mod32_zero)?;
        let u_sub = ref_core(core, &mut tp, defs.sub32_unf)?;
        let u_add = ref_core(core, &mut tp, defs.add32_unf)?;
        let mm = ref_core(core, &mut tp, m.mod32_mod32)?;
        let mod32_c = tp.arena_mut().mk_const0(C_P34_MOD32);
        let mul32_c = tp.arena_mut().mk_const0(C_P34_MUL32);

        let arp = tp.assume(h_rp);
        let arq = tp.assume(h_rq);
        let aag = tp.assume(h_ag);

        let r_sub_p = tp.forall_elim(l, r_sub, vp);
        let r_sub_pq = tp.forall_elim(l, r_sub_p, vq);
        let r_d = tp.mp_many(l, r_sub_pq, &[arp, arq]);
        let r_good_d = tp.inst_term(r_good, vec![(0, n_to_n, d_pq)]);
        let g_d = tp.mp(l, r_good_d, r_d);
        let gu_d = tp.inst_term(gu, vec![(0, n_to_n, d_pq)]);
        let g_d_u = tp.eq_mp(gu_d, g_d);

        let h_d34 = {
            let g_d_34 = tp.forall_elim(l, g_d_u, n34);
            let ex = tp.forall_elim(l, g_d_34, vx);
            let f34_tm = mk_p34_fact(tp.arena_mut(), n34);
            let d34_tm = mk_p34_diffn(tp.arena_mut(), n34, d_pq, vx);
            let m_d34 = mk_p34_mod32(tp.arena_mut(), d34_tm);
            let f34_q = mk_p34_mul32(tp.arena_mut(), f34_tm, vq_w);
            let eq_w = tp.arena_mut().mk_eq_typed(nat, m_d34, f34_q);
            let aw = tp.assume(eq_w);
            let mml_i = tp.inst_term(mml, vec![(0, nat, f34_tm), (1, nat, vq_w)]);
            let ml_s = tp.sym(mml_i);
            let r_vqw = tp.refl(vq_w);
            let rw = tp.app2_eq(mul32_c, f34, r_vqw);
            let mz = tp.inst_term(mzl, vec![(0, nat, vq_w)]);
            let eq0 = tp.trans_chain(&[aw, ml_s, rw, mz]);
            let elim = tp.exists_elim(l, ex, 4, nat, eq0);
            tp.forall_intro(l, 2, nat, elim)
        };

        let h_probes = {
            let agu_pq = tp.inst_term(agu, vec![(0, n_to_n, vp), (1, n_to_n, vq)]);
            let ag_u = tp.eq_mp(agu_pq, aag);
            let h_lt = mk_nat_lt(tp.arena_mut(), vk, n34);
            let a_lt = tp.assume(h_lt);
            let ag_k = tp.forall_elim(l, ag_u, vk);
            let eq_pq = tp.mp(l, ag_k, a_lt);
            let pk = tp.arena_mut().mk_app(vp, vk);
            let qk = tp.arena_mut().mk_app(vq, vk);
            let sof_i = tp.inst_term(sub_of, vec![(0, nat, pk), (1, nat, qk)]);
            let s0 = tp.mp(l, sof_i, eq_pq);
            let su = tp.inst_term(subu, vec![(0, n_to_n, vp), (1, n_to_n, vq), (2, nat, vk)]);
            let su_0 = tp.trans(su, s0);
            let m_su0 = tp.app_eq(mod32_c, su_0);
            let eq = tp.trans(m_su0, m0);
            let d_lt = tp.disch(l, h_lt, eq);
            tp.forall_intro(l, 3, nat, d_lt)
        };

        let zdp_i = tp.inst_term(zdp, vec![(0, nat, n34), (1, n_to_n, d_pq)]);
        let all_d0 = tp.mp_many(l, zdp_i, &[h_d34, h_probes]);

        let all_eq = {
            let d0_x = tp.forall_elim(l, all_d0, vx);
            let px = tp.arena_mut().mk_app(vp, vx);
            let qx = tp.arena_mut().mk_app(vq, vx);
            let su = tp.inst_term(subu, vec![(0, n_to_n, vp), (1, n_to_n, vq), (2, nat, vx)]);
            let us = tp.inst_term(u_sub, vec![(0, nat, px), (1, nat, qx)]);
            let nqx = mk_p34_neg32(tp.arena_mut(), qx);
            let ua = tp.inst_term(u_add, vec![(0, nat, px), (1, nat, nqx)]);
            let m_su = tp.app_eq(mod32_c, su);
            let m_us = tp.app_eq(mod32_c, us);
            let m_ua = tp.app_eq(mod32_c, ua);
            let px_nqx = mk_nat_add(tp.arena_mut(), px, nqx);
            let mm_p = tp.inst_term(mm, vec![(0, nat, px_nqx)]);
            let ua_s = tp.sym(ua);
            let us_s = tp.sym(us);
            let strip = tp.trans_chain(&[m_su, m_us, m_ua, mm_p, ua_s, us_s]);
            let strip_s = tp.sym(strip);
            let sub0 = tp.trans(strip_s, d0_x);
            let simp_i = tp.inst_term(sub_imp, vec![(0, nat, px), (1, nat, qx)]);
            let eq_x = tp.mp(l, simp_i, sub0);
            tp.forall_intro(l, 2, nat, eq_x)
        };
        let equ_pq = tp.inst_term(equ, vec![(0, n_to_n, vp), (1, n_to_n, vq)]);
        let eq_res = tp.eq_mp_rev(equ_pq, all_eq);
        let dm = tp.disch_many(l, &[h_rp, h_rq, h_ag], eq_res);
        let fq = tp.forall_intro(l, 1, n_to_n, dm);
        let _ = tp.forall_intro(l, 0, n_to_n, fq);
        admit_tp(core, &tp, "H_bv32_poly34_sep")?
    };

    Ok((ring_fn_imp_good, h_bv32_poly34_sep))
}

// ============================================================================
// Part B: Ring Polynomial AST, 30-Claim Corpus, and `CheckIR -> ChkISA`
//         Checkers `K_1` (Ring-Only `Poly34`) & `K_2` (Horner `Poly34`)
// ============================================================================

/// Magic header for `K_1` 34-probe certificates (`b"P34\x01"`).
pub const K1_CERT_MAGIC: u32 = u32::from_le_bytes(*b"P34\x01");
/// Exact byte length of a `K_1` 34-probe certificate (`4 + 34 * 4 = 140`).
pub const K1_CERT_LEN: usize = 4 + 34 * 4;
/// Magic header for `K_2` Horner coefficient certificates (`b"P34H"`).
pub const K2_CERT_MAGIC: u32 = u32::from_le_bytes(*b"P34H");

/// Ring polynomial AST (plus `And63` non-ring impostor for negative controls).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PolyExpr {
    Var,
    Lit(u32),
    Add(Box<PolyExpr>, Box<PolyExpr>),
    Sub(Box<PolyExpr>, Box<PolyExpr>),
    Mul(Box<PolyExpr>, Box<PolyExpr>),
    /// Non-ring bitwise impostor `x & 63` (agrees with `Var` on `0..33`, fails at `x = 64`).
    And63,
}

impl PolyExpr {
    #[allow(clippy::should_implement_trait)]
    pub fn add(a: Self, b: Self) -> Self {
        Self::Add(Box::new(a), Box::new(b))
    }

    #[allow(clippy::should_implement_trait)]
    pub fn sub(a: Self, b: Self) -> Self {
        Self::Sub(Box::new(a), Box::new(b))
    }

    #[allow(clippy::should_implement_trait)]
    pub fn mul(a: Self, b: Self) -> Self {
        Self::Mul(Box::new(a), Box::new(b))
    }

    /// Evaluates the expression modulo `2^32`.
    pub fn eval_u32(&self, x: u32) -> u32 {
        match self {
            Self::Var => x,
            Self::Lit(c) => *c,
            Self::Add(a, b) => a.eval_u32(x).wrapping_add(b.eval_u32(x)),
            Self::Sub(a, b) => a.eval_u32(x).wrapping_sub(b.eval_u32(x)),
            Self::Mul(a, b) => a.eval_u32(x).wrapping_mul(b.eval_u32(x)),
            Self::And63 => x & 63,
        }
    }

    /// Computes all 34 probe values `[eval(0), eval(1), ..., eval(33)]` mod `2^32`.
    pub fn probes34(&self) -> [u32; 34] {
        let mut out = [0u32; 34];
        for (i, slot) in out.iter_mut().enumerate() {
            *slot = self.eval_u32(i as u32);
        }
        out
    }

    /// Builds a Horner-form `PolyExpr` from coefficients `[c_d, c_{d-1}, ..., c_0]`
    /// (highest degree first): `(...((c_d * x + c_{d-1}) * x + ...) * x + c_0)`.
    pub fn from_horner_desc(coeffs_desc: &[u32]) -> Self {
        let mut iter = coeffs_desc.iter();
        let Some(&first) = iter.next() else {
            return Self::Lit(0);
        };
        let mut acc = Self::Lit(first);
        for &c in iter {
            acc = Self::add(Self::mul(acc, Self::Var), Self::Lit(c));
        }
        acc
    }

    /// Builds a split-Horner (even/odd) `PolyExpr` from descending coefficients `[c_d, ..., c_0]`:
    /// `P_even(x * x) + x * P_odd(x * x)` (structurally distinct from standard Horner!).
    pub fn from_split_horner_desc(coeffs_desc: &[u32]) -> Self {
        // Convert to ascending [c_0, c_1, ..., c_d]
        let asc: Vec<u32> = coeffs_desc.iter().copied().rev().collect();
        let mut even_asc = Vec::new();
        let mut odd_asc = Vec::new();
        for (i, &c) in asc.iter().enumerate() {
            if i % 2 == 0 {
                even_asc.push(c);
            } else {
                odd_asc.push(c);
            }
        }
        let x2 = Self::mul(Self::Var, Self::Var);
        let eval_at_x2 = |cs_asc: &[u32]| -> Self {
            let mut it = cs_asc.iter().rev();
            let Some(&first) = it.next() else {
                return Self::Lit(0);
            };
            let mut acc = Self::Lit(first);
            for &c in it {
                acc = Self::add(Self::mul(acc, x2.clone()), Self::Lit(c));
            }
            acc
        };
        let pe = eval_at_x2(&even_asc);
        if odd_asc.is_empty() {
            pe
        } else {
            let po = eval_at_x2(&odd_asc);
            Self::add(pe, Self::mul(Self::Var, po))
        }
    }

    /// Builds a factored-difference `PolyExpr`: `(Horner(c + k) - Horner(k))` for a non-zero shift.
    pub fn from_shifted_diff_desc(coeffs_desc: &[u32], shift: u32) -> Self {
        let shifted: Vec<u32> = coeffs_desc
            .iter()
            .enumerate()
            .map(|(i, &c)| c.wrapping_add(shift.wrapping_mul((i as u32) + 1)))
            .collect();
        let bias: Vec<u32> = (0..coeffs_desc.len())
            .map(|i| shift.wrapping_mul((i as u32) + 1))
            .collect();
        Self::sub(
            Self::from_horner_desc(&shifted),
            Self::from_horner_desc(&bias),
        )
    }

    /// Lowers this `PolyExpr` into a HOL-W `TermId` over `{C_P34_VAR, C_P34_LIT, C_P34_ADD, C_P34_SUB, C_P34_MUL}`.
    pub fn to_hol_term(&self, a: &mut HolArena) -> TermId {
        match self {
            Self::Var => a.mk_const0(C_P34_VAR),
            Self::Lit(c) => {
                let c_tm = mk_cf_num(a, u64::from(*c));
                let lit_c = a.mk_const0(C_P34_LIT);
                a.mk_app(lit_c, c_tm)
            }
            Self::Add(l, r) => {
                let lt = l.to_hol_term(a);
                let rt = r.to_hol_term(a);
                let c = a.mk_const0(C_P34_ADD);
                mk_app2(a, c, lt, rt)
            }
            Self::Sub(l, r) => {
                let lt = l.to_hol_term(a);
                let rt = r.to_hol_term(a);
                let c = a.mk_const0(C_P34_SUB);
                mk_app2(a, c, lt, rt)
            }
            Self::Mul(l, r) => {
                let lt = l.to_hol_term(a);
                let rt = r.to_hol_term(a);
                let c = a.mk_const0(C_P34_MUL);
                mk_app2(a, c, lt, rt)
            }
            Self::And63 => a.mk_const0(C_P34_AND63),
        }
    }
}

/// Encodes a 140-byte `K_1` certificate: `le32(K1_CERT_MAGIC) || 34 * le32(probe_i)`.
pub fn encode_k1_cert(probes: &[u32; 34]) -> Vec<u8> {
    let mut out = Vec::with_capacity(K1_CERT_LEN);
    out.extend_from_slice(&K1_CERT_MAGIC.to_le_bytes());
    for &v in probes {
        out.extend_from_slice(&v.to_le_bytes());
    }
    out
}

/// Encodes a `K_2` Horner certificate: `le32(K2_CERT_MAGIC) || le32(n_coeffs) || n_coeffs * le32(c_i)`
/// (descending order `[c_d, c_{d-1}, ..., c_0]`).
pub fn encode_k2_horner_cert(coeffs_desc: &[u32]) -> Vec<u8> {
    let mut out = Vec::with_capacity(8 + coeffs_desc.len() * 4);
    out.extend_from_slice(&K2_CERT_MAGIC.to_le_bytes());
    out.extend_from_slice(&(coeffs_desc.len() as u32).to_le_bytes());
    for &c in coeffs_desc {
        out.extend_from_slice(&c.to_le_bytes());
    }
    out
}

/// One benchmark item in the 30-claim `Poly34` equivalence corpus.
#[derive(Debug, Clone)]
pub struct Poly34CorpusClaim {
    pub name: String,
    pub lhs: PolyExpr,
    pub rhs: PolyExpr,
    pub coeffs_desc: Vec<u32>,
    pub probes: [u32; 34],
}

/// Builds a diverse 30-claim `Poly34` equivalence corpus (varied degrees 2..=11,
/// Horner vs split-Horner and Horner vs shifted-difference forms mod `2^32`).
pub fn build_poly34_30_claim_corpus() -> Vec<Poly34CorpusClaim> {
    let mut out = Vec::with_capacity(30);
    for idx in 0u32..30 {
        let deg = 2 + (idx % 10); // degrees 2..=11
        let mut coeffs_desc = Vec::with_capacity((deg + 1) as usize);
        let mut seed = 0x9E37_79B9u32.wrapping_mul(idx + 1).wrapping_add(17);
        for _ in 0..=deg {
            seed = seed.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
            // Keep coeffs varied across full u32 range (including > 2^16)
            coeffs_desc.push(seed & 0x00FF_FFFF);
        }
        let lhs = PolyExpr::from_horner_desc(&coeffs_desc);
        let rhs = if idx % 2 == 0 {
            PolyExpr::from_split_horner_desc(&coeffs_desc)
        } else {
            PolyExpr::from_shifted_diff_desc(&coeffs_desc, (idx + 3) * 7)
        };
        let probes = lhs.probes34();
        out.push(Poly34CorpusClaim {
            name: format!("poly34_deg{deg}_{idx:02}"),
            lhs,
            rhs,
            coeffs_desc,
            probes,
        });
    }
    out
}

/// Canonical 9-byte outer head of `canon_term(C_P34_EQUIV p q)`:
/// `0x13 (TAG_TM_APP) || 0x13 (TAG_TM_APP) || 0x12 (TAG_TM_CONST) || le32(C_P34_EQUIV) || le16(0)`.
pub fn p34_equiv_head_bytes() -> [u8; 9] {
    let mut out = [0u8; 9];
    out[0] = 0x13;
    out[1] = 0x13;
    out[2] = 0x12;
    let id = C_P34_EQUIV.to_le_bytes();
    out[3] = id[0];
    out[4] = id[1];
    out[5] = id[2];
    out[6] = id[3];
    out[7] = 0x00;
    out[8] = 0x00;
    out
}

// RPN op tags stored in SCRATCH_REGION_0 / SCRATCH_REGION_1 (16 bytes per entry: [tag: u64, imm: u64]).
const RPN_ADD: u64 = 1;
const RPN_SUB: u64 = 2;
const RPN_MUL: u64 = 3;
const RPN_VAR: u64 = 4;
const RPN_LIT: u64 = 5;

/// Emits `CheckIR` parsing one canonical ring-only `PolyExpr` at `cur` into an RPN
/// buffer at `rpn_base` (`16 bytes/entry`), writing its op count into `rpn_len`.
///
/// Strictly accepts ONLY `{C_P34_VAR, C_P34_LIT, C_P34_ADD, C_P34_SUB, C_P34_MUL}`
/// (and binary `Nat` literals `{C_NAT_ZERO, C_CF_BIT0, C_CF_BIT1}` inside `C_P34_LIT`).
/// Any non-ring / impostor op (e.g., `C_P34_AND63` for `x & 63`) halts with `ReturnCode::Reject`!
#[allow(clippy::too_many_arguments)]
fn emit_parse_ring_ast_to_rpn(
    b: &mut IrBuilder,
    cur: VarId,
    pkg_end: VarId,
    rpn_base: u64,
    rpn_len: VarId,
    sp: VarId,
    out_ptr: VarId,
    task: VarId,
    t1: VarId,
    t2: VarId,
    t3: VarId,
    t4: VarId,
    loop_label: &str,
) {
    // Task stack in SCRATCH_REGION_2 (8 bytes per entry):
    // 0 = parse subexpr at cur; 1 = emit RPN_ADD; 2 = emit RPN_SUB; 3 = emit RPN_MUL.
    b.let_const(rpn_len, 0);
    b.let_const(out_ptr, rpn_base);
    b.let_const(sp, SCRATCH_REGION_2);
    b.store(0u64, MemWidth::U64, sp, 0);
    b.binop(sp, BinOpKind::Add, sp, 8u64);
    b.binop(t1, BinOpKind::Sub, sp, SCRATCH_REGION_2);

    let mut body = IrBuilder::new();
    // Pop task
    body.binop(sp, BinOpKind::Sub, sp, 8u64);
    body.load(task, MemWidth::U64, sp, 0);

    // If task == 0: parse next ring expression node
    let mut parse_br = IrBuilder::new();
    parse_br.binop(t1, BinOpKind::LtU, cur, pkg_end);
    parse_br.guard_reject(t1);
    parse_br.load(t1, MemWidth::U8, cur, 0);

    // Check if tag == 0x12 (TAG_TM_CONST -> must be C_P34_VAR, 7 bytes)
    parse_br.binop(t2, BinOpKind::Eq, t1, 0x12u64);
    let mut var_br = IrBuilder::new();
    var_br.binop(t3, BinOpKind::Add, cur, 7u64);
    var_br.binop(t4, BinOpKind::Add, pkg_end, 1u64);
    var_br.binop(t4, BinOpKind::LtU, t3, t4);
    var_br.guard_reject(t4);
    var_br.load(t3, MemWidth::U32, cur, 1);
    var_br.binop(t4, BinOpKind::Eq, t3, u64::from(C_P34_VAR));
    var_br.guard_reject(t4);
    // Check ty_arity == 0 (bytes 5, 6 == 0)
    var_br.load(t3, MemWidth::U8, cur, 5);
    var_br.binop(t4, BinOpKind::Eq, t3, 0u64);
    var_br.guard_reject(t4);
    var_br.load(t3, MemWidth::U8, cur, 6);
    var_br.binop(t4, BinOpKind::Eq, t3, 0u64);
    var_br.guard_reject(t4);
    var_br.binop(cur, BinOpKind::Add, cur, 7u64);
    var_br.store(RPN_VAR, MemWidth::U64, out_ptr, 0);
    var_br.store(0u64, MemWidth::U64, out_ptr, 8);
    var_br.binop(out_ptr, BinOpKind::Add, out_ptr, 16u64);
    var_br.binop(rpn_len, BinOpKind::Add, rpn_len, 1u64);

    // Else must be tag == 0x13 (TAG_TM_APP)
    let mut app_br = IrBuilder::new();
    app_br.binop(t3, BinOpKind::Eq, t1, 0x13u64);
    app_br.guard_reject(t3);
    app_br.binop(t3, BinOpKind::Add, cur, 1u64);
    app_br.binop(t4, BinOpKind::LtU, t3, pkg_end);
    app_br.guard_reject(t4);
    app_br.load(t1, MemWidth::U8, cur, 1);

    // Subcase A: tag2 == 0x12 -> App(C_P34_LIT, num_term)
    app_br.binop(t2, BinOpKind::Eq, t1, 0x12u64);
    let mut lit_br = IrBuilder::new();
    lit_br.binop(t3, BinOpKind::Add, cur, 8u64);
    lit_br.binop(t4, BinOpKind::Add, pkg_end, 1u64);
    lit_br.binop(t4, BinOpKind::LtU, t3, t4);
    lit_br.guard_reject(t4);
    lit_br.load(t3, MemWidth::U32, cur, 2);
    lit_br.binop(t4, BinOpKind::Eq, t3, u64::from(C_P34_LIT));
    lit_br.guard_reject(t4);
    lit_br.load(t3, MemWidth::U8, cur, 6);
    lit_br.binop(t4, BinOpKind::Eq, t3, 0u64);
    lit_br.guard_reject(t4);
    lit_br.load(t3, MemWidth::U8, cur, 7);
    lit_br.binop(t4, BinOpKind::Eq, t3, 0u64);
    lit_br.guard_reject(t4);
    lit_br.binop(cur, BinOpKind::Add, cur, 8u64);
    // Parse LSB-first binary numeral (`C_CF_BIT0`, `C_CF_BIT1`, terminated by `C_NAT_ZERO`)
    // t3 = acc, t4 = bit_mask, task = loop_cond (1 while continuing)
    lit_br.let_const(t3, 0);
    lit_br.let_const(t4, 1);
    lit_br.let_const(task, 1);
    let mut num_body = IrBuilder::new();
    num_body.binop(t1, BinOpKind::LtU, cur, pkg_end);
    num_body.guard_reject(t1);
    num_body.load(t1, MemWidth::U8, cur, 0);
    // tag == 0x12 -> C_NAT_ZERO (7 bytes) -> stop!
    num_body.binop(t2, BinOpKind::Eq, t1, 0x12u64);
    let mut num_zero_br = IrBuilder::new();
    num_zero_br.binop(t1, BinOpKind::Add, cur, 7u64);
    num_zero_br.binop(t2, BinOpKind::Add, pkg_end, 1u64);
    num_zero_br.binop(t2, BinOpKind::LtU, t1, t2);
    num_zero_br.guard_reject(t2);
    num_zero_br.load(t1, MemWidth::U32, cur, 1);
    num_zero_br.binop(t2, BinOpKind::Eq, t1, u64::from(C_NAT_ZERO));
    num_zero_br.guard_reject(t2);
    num_zero_br.binop(cur, BinOpKind::Add, cur, 7u64);
    num_zero_br.let_const(task, 0);

    // else tag == 0x13 -> App(C_CF_BIT0 | C_CF_BIT1, rest) (8 bytes)
    let mut num_bit_br = IrBuilder::new();
    num_bit_br.binop(t2, BinOpKind::Eq, t1, 0x13u64);
    num_bit_br.guard_reject(t2);
    num_bit_br.binop(t1, BinOpKind::Add, cur, 8u64);
    num_bit_br.binop(t2, BinOpKind::Add, pkg_end, 1u64);
    num_bit_br.binop(t2, BinOpKind::LtU, t1, t2);
    num_bit_br.guard_reject(t2);
    num_bit_br.load(t1, MemWidth::U8, cur, 1);
    num_bit_br.binop(t2, BinOpKind::Eq, t1, 0x12u64);
    num_bit_br.guard_reject(t2);
    num_bit_br.load(t1, MemWidth::U32, cur, 2);
    // Check BIT0 vs BIT1
    num_bit_br.binop(t2, BinOpKind::Eq, t1, u64::from(C_CF_BIT0));
    let mut bit1_br = IrBuilder::new();
    bit1_br.binop(t2, BinOpKind::Eq, t1, u64::from(C_CF_BIT1));
    bit1_br.guard_reject(t2);
    bit1_br.binop(t3, BinOpKind::Or, t3, t4);
    num_bit_br.if_zero(t2, bit1_br.build(), CheckIR::Seq(Vec::new()));
    num_bit_br.binop(t4, BinOpKind::Shl, t4, 1u64);
    num_bit_br.binop(cur, BinOpKind::Add, cur, 8u64);

    num_body.if_zero(t2, num_bit_br.build(), num_zero_br.build());
    lit_br.while_nz(task, LoopInvHol::named("parse_cf_num"), num_body.build());
    lit_br.binop(t3, BinOpKind::And, t3, 0xFFFF_FFFFu64);
    lit_br.store(RPN_LIT, MemWidth::U64, out_ptr, 0);
    lit_br.store(t3, MemWidth::U64, out_ptr, 8);
    lit_br.binop(out_ptr, BinOpKind::Add, out_ptr, 16u64);
    lit_br.binop(rpn_len, BinOpKind::Add, rpn_len, 1u64);

    // Subcase B: tag2 == 0x13 -> App(App(C_P34_{ADD|SUB|MUL}, a), b) (9 bytes)
    let mut bin_br = IrBuilder::new();
    bin_br.binop(t3, BinOpKind::Eq, t1, 0x13u64);
    bin_br.guard_reject(t3);
    bin_br.binop(t3, BinOpKind::Add, cur, 9u64);
    bin_br.binop(t4, BinOpKind::Add, pkg_end, 1u64);
    bin_br.binop(t4, BinOpKind::LtU, t3, t4);
    bin_br.guard_reject(t4);
    bin_br.load(t3, MemWidth::U8, cur, 2);
    bin_br.binop(t4, BinOpKind::Eq, t3, 0x12u64);
    bin_br.guard_reject(t4);
    bin_br.load(t3, MemWidth::U8, cur, 7);
    bin_br.binop(t4, BinOpKind::Eq, t3, 0u64);
    bin_br.guard_reject(t4);
    bin_br.load(t3, MemWidth::U8, cur, 8);
    bin_br.binop(t4, BinOpKind::Eq, t3, 0u64);
    bin_br.guard_reject(t4);
    bin_br.load(t3, MemWidth::U32, cur, 3);
    bin_br.binop(cur, BinOpKind::Add, cur, 9u64);

    // Map ext_id -> task (RPN_ADD / RPN_SUB / RPN_MUL), else Reject!
    bin_br.binop(t4, BinOpKind::Eq, t3, u64::from(C_P34_ADD));
    let mut not_add = IrBuilder::new();
    not_add.binop(t4, BinOpKind::Eq, t3, u64::from(C_P34_SUB));
    let mut not_sub = IrBuilder::new();
    not_sub.binop(t4, BinOpKind::Eq, t3, u64::from(C_P34_MUL));
    not_sub.guard_reject(t4);
    not_sub.let_const(task, RPN_MUL);
    let mut is_sub = IrBuilder::new();
    is_sub.let_const(task, RPN_SUB);
    not_add.if_zero(t4, not_sub.build(), is_sub.build());
    let mut is_add = IrBuilder::new();
    is_add.let_const(task, RPN_ADD);
    bin_br.if_zero(t4, not_add.build(), is_add.build());

    // Push [task, 0, 0] onto task stack
    bin_br.store(task, MemWidth::U64, sp, 0);
    bin_br.store(0u64, MemWidth::U64, sp, 8);
    bin_br.store(0u64, MemWidth::U64, sp, 16);
    bin_br.binop(sp, BinOpKind::Add, sp, 24u64);

    app_br.if_zero(t2, bin_br.build(), lit_br.build());
    parse_br.if_zero(t2, app_br.build(), var_br.build());

    // Else (task != 0): emit RPN op `task` to out_ptr
    let mut emit_br = IrBuilder::new();
    emit_br.store(task, MemWidth::U64, out_ptr, 0);
    emit_br.store(0u64, MemWidth::U64, out_ptr, 8);
    emit_br.binop(out_ptr, BinOpKind::Add, out_ptr, 16u64);
    emit_br.binop(rpn_len, BinOpKind::Add, rpn_len, 1u64);

    body.if_zero(task, parse_br.build(), emit_br.build());
    body.binop(t1, BinOpKind::Sub, sp, SCRATCH_REGION_2);
    b.while_nz(t1, LoopInvHol::named(loop_label), body.build());
}

/// Emits `CheckIR` evaluating an RPN buffer at `rpn_base` (length `rpn_len`) at probe `x`
/// modulo `2^32` (`& 0xFFFFFFFF`), storing the result in `res_out`!
#[allow(clippy::too_many_arguments)]
fn emit_eval_rpn_at_x(
    b: &mut IrBuilder,
    rpn_base: u64,
    rpn_len: VarId,
    x: VarId,
    res_out: VarId,
    ptr: VarId,
    vsp: VarId,
    rem: VarId,
    t1: VarId,
    t2: VarId,
    t3: VarId,
    loop_label: &str,
) {
    b.let_const(ptr, rpn_base);
    b.let_const(vsp, SCRATCH_REGION_3);
    b.let_var(rem, rpn_len);

    let mut body = IrBuilder::new();
    body.load(t1, MemWidth::U64, ptr, 0); // op tag
    body.load(t2, MemWidth::U64, ptr, 8); // imm
    body.binop(ptr, BinOpKind::Add, ptr, 16u64);

    // tag == RPN_VAR (4) -> push x
    body.binop(t3, BinOpKind::Eq, t1, RPN_VAR);
    let mut is_var = IrBuilder::new();
    is_var.store(x, MemWidth::U64, vsp, 0);
    is_var.binop(vsp, BinOpKind::Add, vsp, 8u64);

    let mut not_var = IrBuilder::new();
    not_var.binop(t3, BinOpKind::Eq, t1, RPN_LIT);
    let mut is_lit = IrBuilder::new();
    is_lit.store(t2, MemWidth::U64, vsp, 0);
    is_lit.binop(vsp, BinOpKind::Add, vsp, 8u64);

    // Binary op: pop b (top), pop a (second), compute (a op b) & 0xFFFFFFFF, push
    let mut is_bin = IrBuilder::new();
    is_bin.binop(vsp, BinOpKind::Sub, vsp, 16u64);
    is_bin.load(t2, MemWidth::U64, vsp, 0); // a
    is_bin.load(t3, MemWidth::U64, vsp, 8); // b
    // Dispatch ADD (1) / SUB (2) / MUL (3)
    is_bin.binop(res_out, BinOpKind::Eq, t1, RPN_ADD);
    let mut do_add = IrBuilder::new();
    do_add.binop(t2, BinOpKind::Add, t2, t3);
    let mut not_add = IrBuilder::new();
    not_add.binop(res_out, BinOpKind::Eq, t1, RPN_SUB);
    let mut do_sub = IrBuilder::new();
    do_sub.binop(t2, BinOpKind::Sub, t2, t3);
    let mut do_mul = IrBuilder::new();
    do_mul.binop(t2, BinOpKind::Mul, t2, t3);
    not_add.if_zero(res_out, do_mul.build(), do_sub.build());
    is_bin.if_zero(res_out, not_add.build(), do_add.build());
    is_bin.binop(t2, BinOpKind::And, t2, 0xFFFF_FFFFu64);
    is_bin.store(t2, MemWidth::U64, vsp, 0);
    is_bin.binop(vsp, BinOpKind::Add, vsp, 8u64);

    not_var.if_zero(t3, is_bin.build(), is_lit.build());
    body.if_zero(t3, not_var.build(), is_var.build());
    body.binop(rem, BinOpKind::Sub, rem, 1u64);

    b.while_nz(rem, LoopInvHol::named(loop_label), body.build());
    // Must leave exactly 1 value on stack
    b.binop(t1, BinOpKind::Eq, vsp, SCRATCH_REGION_3 + 8);
    b.guard_reject(t1);
    b.binop(vsp, BinOpKind::Sub, vsp, 8u64);
    b.load(res_out, MemWidth::U64, vsp, 0);
}

/// Compiles **`K_1`** (Ring-Only `Poly34` Checker) from `CheckIR` into 23-opcode `ChkISA`
/// via `lower_check_ir`:
/// - `pkg_reader::emit_load_header`
/// - `emit_check_bytes_eq` on `sig_bytes`
/// - Lock 1 Rule 5.4 `emit_verify_ctx_exact` verifying `ctx[0]` == `canon_term(H_bv32_poly34_sep)`
/// - `C_P34_EQUIV` head check (`ReturnCode::Fallback` on non-Poly34 claims!)
/// - Strict ring-only AST parser over `{C_P34_VAR, C_P34_LIT, C_P34_ADD, C_P34_SUB, C_P34_MUL}`
///   (rejecting `C_P34_AND63` / `x & 63` impostors with `ReturnCode::Reject`!)
/// - 34-probe `While` loop (`x = 0..33`) evaluating both `p(x)` and `q(x)` mod `2^32`
///   (`& 0xFFFFFFFF`) and verifying both match `cert`'s 34 probe values!
pub fn build_k1_poly34_checker(expected_ctx: &[&[u8]]) -> Result<CompiledChecker, String> {
    let cur = VarId(0);
    let pkg_end = VarId(1);
    let cert_end = VarId(2);
    let t1 = VarId(3);
    let t2 = VarId(4);
    let t3 = VarId(5);
    let t4 = VarId(6);
    let rpn_p_len = VarId(7);
    let rpn_q_len = VarId(8);
    let sp = VarId(9);
    let out_ptr = VarId(10);
    let task = VarId(11);
    let probe_x = VarId(12);
    let res_val = VarId(13);

    let mut b = IrBuilder::new();
    emit_load_header(
        &mut b,
        PkgHeaderVars {
            cur,
            pkg_end,
            cert_end,
            tmp: t1,
        },
    );
    // 1. Skip canonical package signature (`tycs` + `consts`)
    emit_skip_pkg_sig(&mut b, cur, pkg_end, t3, t4, t1, t2, ReturnCode::Reject);
    // 2. Verify ctx[0] == canon_term(H_bv32_poly34_sep) (Rule 5.4!)
    emit_verify_ctx_exact(
        &mut b,
        cur,
        pkg_end,
        expected_ctx,
        t1,
        t2,
        ReturnCode::Reject,
    );
    // 3. Verify claim head == C_P34_EQUIV (else HALT 2 Fallback for non-Poly34!)
    let eq_head = p34_equiv_head_bytes();
    emit_check_bytes_eq(
        &mut b,
        cur,
        pkg_end,
        &eq_head,
        t1,
        t2,
        ReturnCode::Fallback,
    );
    // 4. Verify K_1 cert length (140 bytes) & magic ("P34\x01")
    b.binop(t1, BinOpKind::Sub, cert_end, pkg_end);
    b.binop(t2, BinOpKind::Eq, t1, K1_CERT_LEN as u64);
    b.guard_reject(t2);
    b.load(t1, MemWidth::U32, pkg_end, 0);
    b.binop(t2, BinOpKind::Eq, t1, u64::from(K1_CERT_MAGIC));
    b.guard_reject(t2);

    // 5. Parse p into SCRATCH_REGION_0 and q into SCRATCH_REGION_1, require exact pkg_end
    emit_parse_ring_ast_to_rpn(
        &mut b,
        cur,
        pkg_end,
        SCRATCH_REGION_0,
        rpn_p_len,
        sp,
        out_ptr,
        task,
        t1,
        t2,
        t3,
        t4,
        "k1_parse_p",
    );
    emit_parse_ring_ast_to_rpn(
        &mut b,
        cur,
        pkg_end,
        SCRATCH_REGION_1,
        rpn_q_len,
        sp,
        out_ptr,
        task,
        t1,
        t2,
        t3,
        t4,
        "k1_parse_q",
    );
    b.binop(t1, BinOpKind::Eq, cur, pkg_end);
    b.guard_reject(t1);

    // 6. 34-probe While loop (x = 0..33): evaluate p(x) and q(x) mod 2^32, compare to cert[x]
    b.let_const(probe_x, 0);
    b.binop(cur, BinOpKind::Add, pkg_end, 4u64); // cur now walks cert probe u32s
    b.binop(t4, BinOpKind::LtU, probe_x, 34u64);

    let mut probe_body = IrBuilder::new();
    emit_eval_rpn_at_x(
        &mut probe_body,
        SCRATCH_REGION_0,
        rpn_p_len,
        probe_x,
        res_val,
        out_ptr,
        sp,
        task,
        t1,
        t2,
        t3,
        "k1_eval_p",
    );
    probe_body.load(t1, MemWidth::U32, cur, 0);
    probe_body.binop(t2, BinOpKind::Eq, res_val, t1);
    probe_body.guard_reject(t2);

    emit_eval_rpn_at_x(
        &mut probe_body,
        SCRATCH_REGION_1,
        rpn_q_len,
        probe_x,
        res_val,
        out_ptr,
        sp,
        task,
        t1,
        t2,
        t3,
        "k1_eval_q",
    );
    probe_body.load(t1, MemWidth::U32, cur, 0);
    probe_body.binop(t2, BinOpKind::Eq, res_val, t1);
    probe_body.guard_reject(t2);

    probe_body.binop(cur, BinOpKind::Add, cur, 4u64);
    probe_body.binop(probe_x, BinOpKind::Add, probe_x, 1u64);
    probe_body.binop(t4, BinOpKind::LtU, probe_x, 34u64);
    b.while_nz(t4, LoopInvHol::named("k1_poly34_probes"), probe_body.build());

    b.ret(ReturnCode::Accept);
    lower_check_ir(&b.build()).map_err(|e| format!("lower K_1: {e}"))
}

/// Compiles **`K_2`** (Horner `Poly34` Checker) from `CheckIR` into 23-opcode `ChkISA`
/// via `lower_check_ir`:
/// - `pkg_reader::emit_load_header`, `sig` check, Rule 5.4 `emit_verify_ctx_exact` (`ctx[0]` = `H_bv32_poly34_sep`)
/// - `C_P34_EQUIV` head check (`ReturnCode::Fallback` on non-Poly34 claims!)
/// - Reads Horner coefficients `[c_d, ..., c_0]` from `cert` (`magic = "P34H"`)
/// - Verifies `lhs` matches the exact Horner form of `cert`'s coefficients (ZERO stack!)
///   and strictly parses `rhs` over ring-only `{Var, Lit, Add, Sub, Mul}` (rejecting `x & 63`!)
/// - Executes a compact **`While` Horner loop** (`acc = ((acc * x) + c_j) & 0xFFFFFFFF`)
///   across all 34 probes `x = 0..33` matching `rhs(x)`!
pub fn build_k2_horner_checker(expected_ctx: &[&[u8]]) -> Result<CompiledChecker, String> {
    let cur = VarId(0);
    let pkg_end = VarId(1);
    let cert_end = VarId(2);
    let t1 = VarId(3);
    let t2 = VarId(4);
    let t3 = VarId(5);
    let t4 = VarId(6);
    let n_coeffs = VarId(7);
    let rpn_q_len = VarId(8);
    let sp = VarId(9);
    let out_ptr = VarId(10);
    let task = VarId(11);
    let probe_x = VarId(12);
    let acc_h = VarId(13);

    let mut b = IrBuilder::new();
    emit_load_header(
        &mut b,
        PkgHeaderVars {
            cur,
            pkg_end,
            cert_end,
            tmp: t1,
        },
    );
    emit_skip_pkg_sig(&mut b, cur, pkg_end, t3, t4, t1, t2, ReturnCode::Reject);
    emit_verify_ctx_exact(
        &mut b,
        cur,
        pkg_end,
        expected_ctx,
        t1,
        t2,
        ReturnCode::Reject,
    );
    let eq_head = p34_equiv_head_bytes();
    emit_check_bytes_eq(
        &mut b,
        cur,
        pkg_end,
        &eq_head,
        t1,
        t2,
        ReturnCode::Fallback,
    );

    // Read K_2 Horner cert header: magic ("P34H"), n_coeffs (>= 1), exact cert_len = 8 + 4 * n_coeffs
    b.let_var(out_ptr, pkg_end);
    emit_read_u32(&mut b, out_ptr, cert_end, t1, t2, ReturnCode::Reject);
    b.binop(t2, BinOpKind::Eq, t1, u64::from(K2_CERT_MAGIC));
    b.guard_reject(t2);
    emit_read_u32(&mut b, out_ptr, cert_end, n_coeffs, t2, ReturnCode::Reject);
    b.binop(t2, BinOpKind::LtU, 0u64, n_coeffs);
    b.guard_reject(t2);
    b.binop(t1, BinOpKind::Mul, n_coeffs, 4u64);
    b.binop(t1, BinOpKind::Add, t1, out_ptr);
    b.binop(t2, BinOpKind::Eq, t1, cert_end);
    b.guard_reject(t2);

    // Strictly parse lhs (into SCRATCH_REGION_0) and rhs (into SCRATCH_REGION_1), require cur == pkg_end
    // (Rejects x & 63 or any non-ring op in either lhs or rhs!)
    emit_parse_ring_ast_to_rpn(
        &mut b,
        cur,
        pkg_end,
        SCRATCH_REGION_0,
        acc_h, // temporarily holds rpn_p_len
        sp,
        out_ptr,
        task,
        t1,
        t2,
        t3,
        t4,
        "k2_parse_p",
    );
    // Save rpn_p_len at SCRATCH_REGION_2 + 0x10000 (strictly disjoint from parse stack at SCRATCH_REGION_2)
    b.let_const(t1, SCRATCH_REGION_2 + 0x10000);
    b.store(acc_h, MemWidth::U64, t1, 0);
    emit_parse_ring_ast_to_rpn(
        &mut b,
        cur,
        pkg_end,
        SCRATCH_REGION_1,
        rpn_q_len,
        sp,
        out_ptr,
        task,
        t1,
        t2,
        t3,
        t4,
        "k2_parse_q",
    );
    b.binop(t1, BinOpKind::Eq, cur, pkg_end);
    b.guard_reject(t1);

    // Verify lhs matches Horner(coeffs) directly via compact Horner While loop across all 34 probes
    // AND equals rhs(x) across all 34 probes x = 0..33!
    b.let_const(probe_x, 0);
    b.binop(t4, BinOpKind::LtU, probe_x, 34u64);

    let mut probe_body = IrBuilder::new();
    // 1. Compact Horner While loop over cert coeffs: acc_h = ((acc_h * x) + c_j) & 0xFFFFFFFF
    probe_body.let_const(acc_h, 0);
    probe_body.binop(out_ptr, BinOpKind::Add, pkg_end, 8u64);
    probe_body.let_var(task, n_coeffs);
    let mut horner_body = IrBuilder::new();
    horner_body.binop(acc_h, BinOpKind::Mul, acc_h, probe_x);
    horner_body.load(t1, MemWidth::U32, out_ptr, 0);
    horner_body.binop(acc_h, BinOpKind::Add, acc_h, t1);
    horner_body.binop(acc_h, BinOpKind::And, acc_h, 0xFFFF_FFFFu64);
    horner_body.binop(out_ptr, BinOpKind::Add, out_ptr, 4u64);
    horner_body.binop(task, BinOpKind::Sub, task, 1u64);
    probe_body.while_nz(task, LoopInvHol::named("k2_horner_eval"), horner_body.build());

    // 2. Check lhs(x) == acc_h
    probe_body.let_const(t1, SCRATCH_REGION_2 + 0x10000);
    probe_body.load(cur, MemWidth::U64, t1, 0); // cur = rpn_p_len
    probe_body.store(acc_h, MemWidth::U64, t1, 8);
    emit_eval_rpn_at_x(
        &mut probe_body,
        SCRATCH_REGION_0,
        cur,
        probe_x,
        acc_h,
        out_ptr,
        sp,
        task,
        t1,
        t2,
        t3,
        "k2_check_lhs",
    );
    probe_body.let_const(t1, SCRATCH_REGION_2 + 0x10000);
    probe_body.load(t2, MemWidth::U64, t1, 8);
    probe_body.binop(t3, BinOpKind::Eq, acc_h, t2);
    probe_body.guard_reject(t3);

    // 3. Check rhs(x) == acc_h
    emit_eval_rpn_at_x(
        &mut probe_body,
        SCRATCH_REGION_1,
        rpn_q_len,
        probe_x,
        acc_h,
        out_ptr,
        sp,
        task,
        t1,
        t2,
        t3,
        "k2_check_rhs",
    );
    probe_body.let_const(t1, SCRATCH_REGION_2 + 0x10000);
    probe_body.load(t2, MemWidth::U64, t1, 8);
    probe_body.binop(t3, BinOpKind::Eq, acc_h, t2);
    probe_body.guard_reject(t3);

    probe_body.binop(probe_x, BinOpKind::Add, probe_x, 1u64);
    probe_body.binop(t4, BinOpKind::LtU, probe_x, 34u64);
    b.while_nz(t4, LoopInvHol::named("k2_poly34_probes"), probe_body.build());

    b.ret(ReturnCode::Accept);
    lower_check_ir(&b.build()).map_err(|e| format!("lower K_2: {e}"))
}

/// Encodes a Lock 1 §3.2 `encode_pkg(sig, ctx, claim)` byte buffer for offline
/// `exec_chkisa_ref` testing from pre-canonicalized `ctx` and `claim` byte slices.
pub fn encode_pkg_bytes_with_sig(sig_bytes: &[u8], ctx_canons: &[&[u8]], claim_canon: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(sig_bytes.len() + 4 + claim_canon.len() + 256);
    out.extend_from_slice(sig_bytes);
    out.extend_from_slice(&(ctx_canons.len() as u32).to_le_bytes());
    for c in ctx_canons {
        out.extend_from_slice(c);
    }
    out.extend_from_slice(claim_canon);
    out
}

pub fn mk_p34_agrees_up_to(a: &mut HolArena, n: TermId, p: TermId, q: TermId) -> TermId {
    let c = a.mk_const0(C_P34_AGREES_UP_TO);
    mk_app3(a, c, n, p, q)
}

// ============================================================================
// Part C.1: `0x07` Evaluation / `AgreesUpTo` Lemmas & Direct `K_0` Prover
// ============================================================================

/// Admitted `0x07` evaluation & `AGREES_UP_TO` lemmas used by `K_0` direct `.holb` proofs
/// and by the reflected `HOL_DERIVABLE` bridge for `K_1` / `K_2`.
#[derive(Debug, Clone)]
pub struct Poly34EvalLemmas {
    pub agrees_up_to_def: Hash,
    pub agrees_up_to_unf: Hash,
    pub agrees_up_to_zero: Hash,
    pub agrees_up_to_suc: Hash,
    pub agrees34_of_up_to: Hash,
    pub eval_var: Hash,
    pub eval_lit: Hash,
    pub eval_add: Hash,
    pub eval_sub: Hash,
    pub eval_mul: Hash,
}

pub fn admit_p34_eval_lemmas(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    p34: &Poly34Theory,
) -> Result<Poly34EvalLemmas, String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;
    let num = &bundle.num;

    // `C_P34_AGREES_UP_TO := λn p q. ∀k. k < n ==> C_P34_MOD32 (p k) = C_P34_MOD32 (q k)`
    let agrees_up_to_def = admit_def(core, C_P34_AGREES_UP_TO, 0, register_p34_sigs, |a| {
        let nat = ty_nat(a);
        let n_to_n = a.ty_fun(nat, nat);
        let vn = a.mk_fvar(0, nat);
        let vp = a.mk_fvar(1, n_to_n);
        let vq = a.mk_fvar(2, n_to_n);
        let vk = a.mk_fvar(3, nat);
        let lt = mk_nat_lt(a, vk, vn);
        let pk = a.mk_app(vp, vk);
        let qk = a.mk_app(vq, vk);
        let mpk = mk_p34_mod32(a, pk);
        let mqk = mk_p34_mod32(a, qk);
        let eq = a.mk_eq_typed(nat, mpk, mqk);
        let imp = mk_c_imp(a, lt, eq);
        let body = mk_c_forall(a, 3, nat, imp);
        mk_lam_many(a, &[(0, nat), (1, n_to_n), (2, n_to_n)], body)
    })?;

    let agrees_up_to_unf = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let n_to_n = a.ty_fun(nat, nat);
        let vn = a.mk_fvar(0, nat);
        let vp = a.mk_fvar(1, n_to_n);
        let vq = a.mk_fvar(2, n_to_n);
        let mut tp = TheoryProof::new(&mut a);
        let d = ref_core(core, &mut tp, agrees_up_to_def)?;
        let _ = tp.unfold_const_app(d, &[vn, vp, vq]);
        admit_tp(core, &tp, "p34_agrees_up_to_unf")?
    };

    // `⊢ ∀p q. C_P34_AGREES_UP_TO 0 p q`
    let agrees_up_to_zero = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let n_to_n = a.ty_fun(nat, nat);
        let nz = mk_nat_zero(&mut a);
        let vp = a.mk_fvar(0, n_to_n);
        let vq = a.mk_fvar(1, n_to_n);
        let vk = a.mk_fvar(2, nat);
        let mut tp = TheoryProof::new(&mut a);
        let u = ref_core(core, &mut tp, agrees_up_to_unf)?;
        let nlt0 = ref_core(core, &mut tp, prov.nat_not_lt_zero)?;
        let lt = mk_nat_lt(tp.arena_mut(), vk, nz);
        let pk = tp.arena_mut().mk_app(vp, vk);
        let qk = tp.arena_mut().mk_app(vq, vk);
        let mpk = mk_p34_mod32(tp.arena_mut(), pk);
        let mqk = mk_p34_mod32(tp.arena_mut(), qk);
        let eq = tp.arena_mut().mk_eq_typed(nat, mpk, mqk);
        let alt = tp.assume(lt);
        let nlt = tp.inst_term(nlt0, vec![(0, nat, vk)]);
        let fls = tp.not_elim(l, nlt, alt);
        let g = tp.false_elim(l, fls, eq);
        let d = tp.disch(l, lt, g);
        let allk = tp.forall_intro(l, 2, nat, d);
        let ui = tp.inst_term(u, vec![(0, nat, nz), (1, n_to_n, vp), (2, n_to_n, vq)]);
        let res = tp.eq_mp_rev(ui, allk);
        let fq = tp.forall_intro(l, 1, n_to_n, res);
        let _ = tp.forall_intro(l, 0, n_to_n, fq);
        admit_tp(core, &tp, "p34_agrees_up_to_zero")?
    };

    // `⊢ ∀n p q. C_P34_AGREES_UP_TO n p q ==> C_P34_MOD32 (p n) = C_P34_MOD32 (q n) ==> C_P34_AGREES_UP_TO (SUC n) p q`
    let agrees_up_to_suc = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let n_to_n = a.ty_fun(nat, nat);
        let vn = a.mk_fvar(0, nat);
        let vp = a.mk_fvar(1, n_to_n);
        let vq = a.mk_fvar(2, n_to_n);
        let vk = a.mk_fvar(3, nat);
        let sn = mk_nat_suc(&mut a, vn);
        let h_ag = mk_p34_agrees_up_to(&mut a, vn, vp, vq);
        let pn = a.mk_app(vp, vn);
        let qn = a.mk_app(vq, vn);
        let mpn = mk_p34_mod32(&mut a, pn);
        let mqn = mk_p34_mod32(&mut a, qn);
        let h_at = a.mk_eq_typed(nat, mpn, mqn);
        let mut tp = TheoryProof::new(&mut a);
        let u = ref_core(core, &mut tp, agrees_up_to_unf)?;
        let lsi = ref_core(core, &mut tp, prov.nat_lt_suc_iff)?;
        let lol = ref_core(core, &mut tp, prov.nat_le_or_lt)?;
        let as_le = ref_core(core, &mut tp, p34.ring.nat_add_sub_of_le)?;
        let aa_r = ref_core(core, &mut tp, prov.nat_add_assoc)?;
        let acl_r = ref_core(core, &mut tp, prov.nat_add_cancel_l)?;
        let azr_r = ref_core(core, &mut tp, prov.nat_add_zero_r)?;
        let asuc_r = ref_core(core, &mut tp, prov.nat_add_suc)?;
        let nc_r = ref_core(core, &mut tp, bundle.vm.nat_cases)?;
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let nz = mk_nat_zero(tp.arena_mut());
        let a_ag = tp.assume(h_ag);
        let a_at = tp.assume(h_at);
        let un = tp.inst_term(u, vec![(0, nat, vn), (1, n_to_n, vp), (2, n_to_n, vq)]);
        let ag_u = tp.eq_mp(un, a_ag);
        let lt_sn = mk_nat_lt(tp.arena_mut(), vk, sn);
        let a_lt = tp.assume(lt_sn);
        let lsi_i = tp.inst_term(lsi, vec![(0, nat, vk), (1, nat, vn)]);
        let k_le_n = tp.eq_mp(lsi_i, a_lt);
        let disj = tp.inst_term(lol, vec![(0, nat, vn), (1, nat, vk)]);
        let n_le_k = mk_nat_le(tp.arena_mut(), vn, vk);
        let k_lt_n = mk_nat_lt(tp.arena_mut(), vk, vn);
        let br_lt = {
            let alt = tp.assume(k_lt_n);
            let fe = tp.forall_elim(l, ag_u, vk);
            let g = tp.mp(l, fe, alt);
            tp.disch(l, k_lt_n, g)
        };
        let br_ge = {
            let age = tp.assume(n_le_k);
            let as1 = tp.inst_term(as_le, vec![(0, nat, vk), (1, nat, vn)]);
            let eq1 = tp.mp(l, as1, k_le_n);
            let as2 = tp.inst_term(as_le, vec![(0, nat, vn), (1, nat, vk)]);
            let eq2 = tp.mp(l, as2, age);
            let nmk = mk_nat_sub(tp.arena_mut(), vn, vk);
            let kmn = mk_nat_sub(tp.arena_mut(), vk, vn);
            let r_kmn = tp.refl(kmn);
            let s1 = tp.app2_eq(add_c, eq1, r_kmn);
            let s2 = tp.trans(s1, eq2);
            let aa_i = tp.inst_term(aa_r, vec![(0, nat, vk), (1, nat, nmk), (2, nat, kmn)]);
            let aa_s = tp.sym(aa_i);
            let azr_k = tp.inst_term(azr_r, vec![(0, nat, vk)]);
            let azr_k_s = tp.sym(azr_k);
            let eq_k0 = tp.trans_chain(&[aa_s, s2, azr_k_s]);
            let dsum = mk_nat_add(tp.arena_mut(), nmk, kmn);
            let acl_i = tp.inst_term(acl_r, vec![(0, nat, vk), (1, nat, dsum), (2, nat, nz)]);
            let dsum_0 = tp.mp(l, acl_i, eq_k0);
            let nmk_eq_0 = {
                let g0_z = tp.arena_mut().mk_eq_typed(nat, nmk, nz);
                let vd = tp.arena_mut().mk_fvar(30, nat);
                let sd = mk_nat_suc(tp.arena_mut(), vd);
                let h_sd = tp.arena_mut().mk_eq_typed(nat, nmk, sd);
                let b0 = {
                    let a0 = tp.assume(g0_z);
                    tp.disch(l, g0_z, a0)
                };
                let bs = {
                    let asd = tp.assume(h_sd);
                    let t1 = tp.app2_eq(add_c, asd, r_kmn);
                    let t1_s = tp.sym(t1);
                    let t2 = tp.trans(t1_s, dsum_0);
                    let t3 = tp.inst_term(asuc_r, vec![(0, nat, vd), (1, nat, kmn)]);
                    let t3_s = tp.sym(t3);
                    let sd_kmn_0 = tp.trans(t3_s, t2);
                    let d_kmn = mk_nat_add(tp.arena_mut(), vd, kmn);
                    let neq = nat_suc_neq_zero_step(&mut tp, nl, d_kmn);
                    let fls = tp.not_elim(l, neq, sd_kmn_0);
                    let g = tp.false_elim(l, fls, g0_z);
                    let d = tp.disch(l, h_sd, g);
                    tp.forall_intro(l, 30, nat, d)
                };
                let nc_i = tp.inst_term(nc_r, vec![(0, nat, nmk), (1, tp.arena().ty_bool(), g0_z)]);
                tp.mp_many(l, nc_i, &[b0, bs])
            };
            let rk = tp.refl(vk);
            let k_plus_0 = tp.app2_eq(add_c, rk, nmk_eq_0);
            let k_plus_0_s = tp.sym(k_plus_0);
            let aeq = tp.trans_chain(&[azr_k_s, k_plus_0_s, eq1]);
            let pk_eq = tp.app_eq(vp, aeq);
            let qk_eq = tp.app_eq(vq, aeq);
            let mod32_c = tp.arena_mut().mk_const0(C_P34_MOD32);
            let mpk_eq = tp.app_eq(mod32_c, pk_eq);
            let mqk_eq = tp.app_eq(mod32_c, qk_eq);
            let mqk_s = tp.sym(mqk_eq);
            let g = tp.trans_chain(&[mpk_eq, a_at, mqk_s]);
            tp.disch(l, n_le_k, g)
        };
        let eq_k = tp.or_elim(l, disj, br_ge, br_lt);
        let d_lt = tp.disch(l, lt_sn, eq_k);
        let allk = tp.forall_intro(l, 3, nat, d_lt);
        let usn = tp.inst_term(u, vec![(0, nat, sn), (1, n_to_n, vp), (2, n_to_n, vq)]);
        let res = tp.eq_mp_rev(usn, allk);
        let dm = tp.disch_many(l, &[h_ag, h_at], res);
        let fq = tp.forall_intro(l, 2, n_to_n, dm);
        let fp = tp.forall_intro(l, 1, n_to_n, fq);
        let _ = tp.forall_intro(l, 0, nat, fp);
        admit_tp(core, &tp, "p34_agrees_up_to_suc")?
    };

    // `⊢ ∀p q. C_P34_AGREES_UP_TO 34 p q ==> C_P34_AGREES34 p q`
    let agrees34_of_up_to = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let n_to_n = a.ty_fun(nat, nat);
        let vp = a.mk_fvar(0, n_to_n);
        let vq = a.mk_fvar(1, n_to_n);
        let n34 = mk_cf_num(&mut a, 34);
        let h_ag = mk_p34_agrees_up_to(&mut a, n34, vp, vq);
        let mut tp = TheoryProof::new(&mut a);
        let u_ut = ref_core(core, &mut tp, agrees_up_to_unf)?;
        let u_34 = ref_core(core, &mut tp, p34.defs.agrees34_unf)?;
        let a_ag = tp.assume(h_ag);
        let u1 = tp.inst_term(u_ut, vec![(0, nat, n34), (1, n_to_n, vp), (2, n_to_n, vq)]);
        let body_cf = tp.eq_mp(u1, a_ag);
        let u34_eq = prove_cf_unary_eq_num(&mut tp, prov, num, 34);
        let u34_s = tp.sym(u34_eq);
        let vk = tp.arena_mut().mk_fvar(3, nat);
        let n34_u = mk_nat_lit(tp.arena_mut(), 34);
        let lt_u = mk_nat_lt(tp.arena_mut(), vk, n34_u);
        let a_lt = tp.assume(lt_u);
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let rvk = tp.refl(vk);
        let rw_lt = tp.app2_eq(lt_c, rvk, u34_eq);
        let lt_cf = tp.eq_mp(rw_lt, a_lt);
        let fe = tp.forall_elim(l, body_cf, vk);
        let eq_k = tp.mp(l, fe, lt_cf);
        let d_lt = tp.disch(l, lt_u, eq_k);
        let body = tp.forall_intro(l, 3, nat, d_lt);
        let _ = u34_s;
        let u2 = tp.inst_term(u_34, vec![(0, n_to_n, vp), (1, n_to_n, vq)]);
        let res = tp.eq_mp_rev(u2, body);
        let d = tp.disch(l, h_ag, res);
        let fq = tp.forall_intro(l, 1, n_to_n, d);
        let _ = tp.forall_intro(l, 0, n_to_n, fq);
        admit_tp(core, &tp, "p34_agrees34_of_up_to")?
    };

    // `⊢ ∀x. C_P34_MOD32 (C_P34_VAR x) = C_P34_MOD32 x`
    let eval_var = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let vx = a.mk_fvar(0, nat);
        let mut tp = TheoryProof::new(&mut a);
        let vu = ref_core(core, &mut tp, p34.defs.var_unf)?;
        let mm = ref_core(core, &mut tp, p34.mod32.mod32_mod32)?;
        let mod32_c = tp.arena_mut().mk_const0(C_P34_MOD32);
        let vu_x = tp.inst_term(vu, vec![(0, nat, vx)]);
        let s1 = tp.app_eq(mod32_c, vu_x);
        let s2 = tp.inst_term(mm, vec![(0, nat, vx)]);
        let eq = tp.trans(s1, s2);
        let _ = tp.forall_intro(l, 0, nat, eq);
        admit_tp(core, &tp, "p34_eval_var")?
    };

    // `⊢ ∀c x. C_P34_MOD32 (C_P34_LIT c x) = C_P34_MOD32 c`
    let eval_lit = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let vc = a.mk_fvar(0, nat);
        let vx = a.mk_fvar(1, nat);
        let mut tp = TheoryProof::new(&mut a);
        let lu = ref_core(core, &mut tp, p34.defs.lit_unf)?;
        let mm = ref_core(core, &mut tp, p34.mod32.mod32_mod32)?;
        let mod32_c = tp.arena_mut().mk_const0(C_P34_MOD32);
        let lu_i = tp.inst_term(lu, vec![(0, nat, vc), (1, nat, vx)]);
        let s1 = tp.app_eq(mod32_c, lu_i);
        let s2 = tp.inst_term(mm, vec![(0, nat, vc)]);
        let eq = tp.trans(s1, s2);
        let fx = tp.forall_intro(l, 1, nat, eq);
        let _ = tp.forall_intro(l, 0, nat, fx);
        admit_tp(core, &tp, "p34_eval_lit")?
    };

    // `⊢ ∀p q x. C_P34_MOD32 (C_P34_ADD p q x) = C_P34_ADD32 (C_P34_MOD32 (p x)) (C_P34_MOD32 (q x))`
    let eval_add = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let n_to_n = a.ty_fun(nat, nat);
        let vp = a.mk_fvar(0, n_to_n);
        let vq = a.mk_fvar(1, n_to_n);
        let vx = a.mk_fvar(2, nat);
        let mut tp = TheoryProof::new(&mut a);
        let au = ref_core(core, &mut tp, p34.defs.add_unf)?;
        let u_add = ref_core(core, &mut tp, p34.defs.add32_unf)?;
        let mm = ref_core(core, &mut tp, p34.mod32.mod32_mod32)?;
        let aml = ref_core(core, &mut tp, p34.ring.add32_mod_l)?;
        let amr = ref_core(core, &mut tp, p34.ring.add32_mod_r)?;
        let mod32_c = tp.arena_mut().mk_const0(C_P34_MOD32);
        let px = tp.arena_mut().mk_app(vp, vx);
        let qx = tp.arena_mut().mk_app(vq, vx);
        let mpx = mk_p34_mod32(tp.arena_mut(), px);
        let au_i = tp.inst_term(au, vec![(0, n_to_n, vp), (1, n_to_n, vq), (2, nat, vx)]);
        let s1 = tp.app_eq(mod32_c, au_i);
        let ua_i = tp.inst_term(u_add, vec![(0, nat, px), (1, nat, qx)]);
        let s2 = tp.app_eq(mod32_c, ua_i);
        let px_qx = mk_nat_add(tp.arena_mut(), px, qx);
        let s3 = tp.inst_term(mm, vec![(0, nat, px_qx)]);
        let ua_s = tp.sym(ua_i);
        let aml_i = tp.inst_term(aml, vec![(0, nat, px), (1, nat, qx)]);
        let aml_s = tp.sym(aml_i);
        let amr_i = tp.inst_term(amr, vec![(0, nat, mpx), (1, nat, qx)]);
        let amr_s = tp.sym(amr_i);
        let eq = tp.trans_chain(&[s1, s2, s3, ua_s, aml_s, amr_s]);
        let fx = tp.forall_intro(l, 2, nat, eq);
        let fq = tp.forall_intro(l, 1, n_to_n, fx);
        let _ = tp.forall_intro(l, 0, n_to_n, fq);
        admit_tp(core, &tp, "p34_eval_add")?
    };

    // `⊢ ∀p q x. C_P34_MOD32 (C_P34_SUB p q x) = C_P34_SUB32 (C_P34_MOD32 (p x)) (C_P34_MOD32 (q x))`
    let eval_sub = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let n_to_n = a.ty_fun(nat, nat);
        let vp = a.mk_fvar(0, n_to_n);
        let vq = a.mk_fvar(1, n_to_n);
        let vx = a.mk_fvar(2, nat);
        let mut tp = TheoryProof::new(&mut a);
        let su = ref_core(core, &mut tp, p34.defs.sub_unf)?;
        let u_sub = ref_core(core, &mut tp, p34.defs.sub32_unf)?;
        let u_add = ref_core(core, &mut tp, p34.defs.add32_unf)?;
        let mm = ref_core(core, &mut tp, p34.mod32.mod32_mod32)?;
        let sml = ref_core(core, &mut tp, p34.ring.sub32_mod_l)?;
        let smr = ref_core(core, &mut tp, p34.ring.sub32_mod_r)?;
        let mod32_c = tp.arena_mut().mk_const0(C_P34_MOD32);
        let px = tp.arena_mut().mk_app(vp, vx);
        let qx = tp.arena_mut().mk_app(vq, vx);
        let nqx = mk_p34_neg32(tp.arena_mut(), qx);
        let mpx = mk_p34_mod32(tp.arena_mut(), px);
        let su_i = tp.inst_term(su, vec![(0, n_to_n, vp), (1, n_to_n, vq), (2, nat, vx)]);
        let s1 = tp.app_eq(mod32_c, su_i);
        let us_i = tp.inst_term(u_sub, vec![(0, nat, px), (1, nat, qx)]);
        let s2 = tp.app_eq(mod32_c, us_i);
        let ua_i = tp.inst_term(u_add, vec![(0, nat, px), (1, nat, nqx)]);
        let s3 = tp.app_eq(mod32_c, ua_i);
        let px_nqx = mk_nat_add(tp.arena_mut(), px, nqx);
        let s4 = tp.inst_term(mm, vec![(0, nat, px_nqx)]);
        let ua_s = tp.sym(ua_i);
        let us_s = tp.sym(us_i);
        let sml_i = tp.inst_term(sml, vec![(0, nat, px), (1, nat, qx)]);
        let sml_s = tp.sym(sml_i);
        let smr_i = tp.inst_term(smr, vec![(0, nat, mpx), (1, nat, qx)]);
        let smr_s = tp.sym(smr_i);
        let eq = tp.trans_chain(&[s1, s2, s3, s4, ua_s, us_s, sml_s, smr_s]);
        let fx = tp.forall_intro(l, 2, nat, eq);
        let fq = tp.forall_intro(l, 1, n_to_n, fx);
        let _ = tp.forall_intro(l, 0, n_to_n, fq);
        admit_tp(core, &tp, "p34_eval_sub")?
    };

    // `⊢ ∀p q x. C_P34_MOD32 (C_P34_MUL p q x) = C_P34_MUL32 (C_P34_MOD32 (p x)) (C_P34_MOD32 (q x))`
    let eval_mul = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let n_to_n = a.ty_fun(nat, nat);
        let vp = a.mk_fvar(0, n_to_n);
        let vq = a.mk_fvar(1, n_to_n);
        let vx = a.mk_fvar(2, nat);
        let mut tp = TheoryProof::new(&mut a);
        let mu = ref_core(core, &mut tp, p34.defs.mul_unf)?;
        let u_mul = ref_core(core, &mut tp, p34.defs.mul32_unf)?;
        let mm = ref_core(core, &mut tp, p34.mod32.mod32_mod32)?;
        let mml = ref_core(core, &mut tp, p34.ring.mul32_mod_l)?;
        let mmr = ref_core(core, &mut tp, p34.ring.mul32_mod_r)?;
        let mod32_c = tp.arena_mut().mk_const0(C_P34_MOD32);
        let px = tp.arena_mut().mk_app(vp, vx);
        let qx = tp.arena_mut().mk_app(vq, vx);
        let mpx = mk_p34_mod32(tp.arena_mut(), px);
        let mu_i = tp.inst_term(mu, vec![(0, n_to_n, vp), (1, n_to_n, vq), (2, nat, vx)]);
        let s1 = tp.app_eq(mod32_c, mu_i);
        let um_i = tp.inst_term(u_mul, vec![(0, nat, px), (1, nat, qx)]);
        let s2 = tp.app_eq(mod32_c, um_i);
        let px_qx = mk_nat_mul(tp.arena_mut(), px, qx);
        let s3 = tp.inst_term(mm, vec![(0, nat, px_qx)]);
        let um_s = tp.sym(um_i);
        let mml_i = tp.inst_term(mml, vec![(0, nat, px), (1, nat, qx)]);
        let mml_s = tp.sym(mml_i);
        let mmr_i = tp.inst_term(mmr, vec![(0, nat, mpx), (1, nat, qx)]);
        let mmr_s = tp.sym(mmr_i);
        let eq = tp.trans_chain(&[s1, s2, s3, um_s, mml_s, mmr_s]);
        let fx = tp.forall_intro(l, 2, nat, eq);
        let fq = tp.forall_intro(l, 1, n_to_n, fx);
        let _ = tp.forall_intro(l, 0, n_to_n, fq);
        admit_tp(core, &tp, "p34_eval_mul")?
    };

    let _ = num;
    Ok(Poly34EvalLemmas {
        agrees_up_to_def,
        agrees_up_to_unf,
        agrees_up_to_zero,
        agrees_up_to_suc,
        agrees34_of_up_to,
        eval_var,
        eval_lit,
        eval_add,
        eval_sub,
        eval_mul,
    })
}

/// Proves `⊢ C_P34_MOD32 (mk_cf_num v) = mk_cf_num (v % 2^32)` in `tp`.
fn prove_p34_mod32_num(
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    u_mod32: Step,
    p32_eq: Step,
    v: u64,
) -> Result<(u32, Step), String> {
    let prov = &bundle.chkvm.prov_holw;
    let num = &bundle.num;
    let nat = ty_nat(tp.arena_mut());
    let v_tm = mk_cf_num(tp.arena_mut(), v);
    let mod_c = tp.arena_mut().mk_const0(C_NAT_MOD);
    let u = tp.inst_term(u_mod32, vec![(0, nat, v_tm)]);
    let rv = tp.refl(v_tm);
    let rw_p32 = tp.app2_eq(mod_c, rv, p32_eq);
    let (_, m_eq) = prove_cf_div_mod(tp, prov, num, v, 1u64 << 32)?;
    Ok(((v & 0xFFFF_FFFF) as u32, tp.trans_chain(&[u, rw_p32, m_eq])))
}

/// Proves `⊢ C_P34_IS_RING_FN (expr.to_hol_term)` inside `tp`.
#[allow(clippy::too_many_arguments)]
fn prove_expr_is_ring(
    tp: &mut TheoryProof<'_>,
    l: &archive_theories::logic::LogicHashes,
    r_var: Step,
    r_lit: Step,
    r_add: Step,
    r_sub: Step,
    r_mul: Step,
    expr: &PolyExpr,
) -> Result<(TermId, Step), String> {
    match expr {
        PolyExpr::Var => {
            let t = tp.arena_mut().mk_const0(C_P34_VAR);
            Ok((t, r_var))
        }
        PolyExpr::Lit(c) => {
            let ct = mk_cf_num(tp.arena_mut(), u64::from(*c));
            let c_lit = tp.arena_mut().mk_const0(C_P34_LIT);
            let t = tp.arena_mut().mk_app(c_lit, ct);
            let st = tp.forall_elim(l, r_lit, ct);
            Ok((t, st))
        }
        PolyExpr::Add(a, b) => {
            let (ta, sa) = prove_expr_is_ring(tp, l, r_var, r_lit, r_add, r_sub, r_mul, a)?;
            let (tb, sb) = prove_expr_is_ring(tp, l, r_var, r_lit, r_add, r_sub, r_mul, b)?;
            let c_add = tp.arena_mut().mk_const0(C_P34_ADD);
            let t = mk_app2(tp.arena_mut(), c_add, ta, tb);
            let f1 = tp.forall_elim(l, r_add, ta);
            let f2 = tp.forall_elim(l, f1, tb);
            let st = tp.mp_many(l, f2, &[sa, sb]);
            Ok((t, st))
        }
        PolyExpr::Sub(a, b) => {
            let (ta, sa) = prove_expr_is_ring(tp, l, r_var, r_lit, r_add, r_sub, r_mul, a)?;
            let (tb, sb) = prove_expr_is_ring(tp, l, r_var, r_lit, r_add, r_sub, r_mul, b)?;
            let c_sub = tp.arena_mut().mk_const0(C_P34_SUB);
            let t = mk_app2(tp.arena_mut(), c_sub, ta, tb);
            let f1 = tp.forall_elim(l, r_sub, ta);
            let f2 = tp.forall_elim(l, f1, tb);
            let st = tp.mp_many(l, f2, &[sa, sb]);
            Ok((t, st))
        }
        PolyExpr::Mul(a, b) => {
            let (ta, sa) = prove_expr_is_ring(tp, l, r_var, r_lit, r_add, r_sub, r_mul, a)?;
            let (tb, sb) = prove_expr_is_ring(tp, l, r_var, r_lit, r_add, r_sub, r_mul, b)?;
            let c_mul = tp.arena_mut().mk_const0(C_P34_MUL);
            let t = mk_app2(tp.arena_mut(), c_mul, ta, tb);
            let f1 = tp.forall_elim(l, r_mul, ta);
            let f2 = tp.forall_elim(l, f1, tb);
            let st = tp.mp_many(l, f2, &[sa, sb]);
            Ok((t, st))
        }
        PolyExpr::And63 => Err("And63 is not a ring polynomial".into()),
    }
}

/// Proves `⊢ C_P34_MOD32 (expr(x)) = mk_cf_num (expr.eval_u32(x))` inside `tp`.
#[allow(clippy::too_many_arguments)]
fn prove_expr_eval_at_x(
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    ev_var: Step,
    ev_lit: Step,
    ev_add: Step,
    ev_sub: Step,
    ev_mul: Step,
    u_mod32: Step,
    u_add32: Step,
    u_neg32: Step,
    u_sub32: Step,
    u_mul32: Step,
    p32_eq: Step,
    expr: &PolyExpr,
    x: u32,
    x_tm: TermId,
) -> Result<(u32, Step), String> {
    let prov = &bundle.chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let num = &bundle.num;
    let nat = ty_nat(tp.arena_mut());
    match expr {
        PolyExpr::Var => {
            let s1 = tp.forall_elim(l, ev_var, x_tm);
            let (v, s2) = prove_p34_mod32_num(tp, bundle, u_mod32, p32_eq, u64::from(x))?;
            Ok((v, tp.trans(s1, s2)))
        }
        PolyExpr::Lit(c) => {
            let ct = mk_cf_num(tp.arena_mut(), u64::from(*c));
            let s0 = tp.forall_elim(l, ev_lit, ct);
            let s1 = tp.forall_elim(l, s0, x_tm);
            let (v, s2) = prove_p34_mod32_num(tp, bundle, u_mod32, p32_eq, u64::from(*c))?;
            Ok((v, tp.trans(s1, s2)))
        }
        PolyExpr::Add(a, b) => {
            let ta = a.to_hol_term(tp.arena_mut());
            let tb = b.to_hol_term(tp.arena_mut());
            let (va, sa) = prove_expr_eval_at_x(
                tp, bundle, ev_var, ev_lit, ev_add, ev_sub, ev_mul, u_mod32, u_add32, u_neg32,
                u_sub32, u_mul32, p32_eq, a, x, x_tm,
            )?;
            let (vb, sb) = prove_expr_eval_at_x(
                tp, bundle, ev_var, ev_lit, ev_add, ev_sub, ev_mul, u_mod32, u_add32, u_neg32,
                u_sub32, u_mul32, p32_eq, b, x, x_tm,
            )?;
            let s0 = tp.forall_elim(l, ev_add, ta);
            let s1 = tp.forall_elim(l, s0, tb);
            let s2 = tp.forall_elim(l, s1, x_tm);
            let add32_c = tp.arena_mut().mk_const0(C_P34_ADD32);
            let s3 = tp.app2_eq(add32_c, sa, sb);
            let va_tm = mk_cf_num(tp.arena_mut(), u64::from(va));
            let vb_tm = mk_cf_num(tp.arena_mut(), u64::from(vb));
            let ua = tp.inst_term(u_add32, vec![(0, nat, va_tm), (1, nat, vb_tm)]);
            let sum = u64::from(va) + u64::from(vb);
            let sum_eq = crate::num_lemmas::prove_cf_add(tp, prov, num, u64::from(va), u64::from(vb));
            let mod32_c = tp.arena_mut().mk_const0(C_P34_MOD32);
            let s4 = tp.app_eq(mod32_c, sum_eq);
            let (res, s5) = prove_p34_mod32_num(tp, bundle, u_mod32, p32_eq, sum)?;
            Ok((res, tp.trans_chain(&[s2, s3, ua, s4, s5])))
        }
        PolyExpr::Sub(a, b) => {
            let ta = a.to_hol_term(tp.arena_mut());
            let tb = b.to_hol_term(tp.arena_mut());
            let (va, sa) = prove_expr_eval_at_x(
                tp, bundle, ev_var, ev_lit, ev_add, ev_sub, ev_mul, u_mod32, u_add32, u_neg32,
                u_sub32, u_mul32, p32_eq, a, x, x_tm,
            )?;
            let (vb, sb) = prove_expr_eval_at_x(
                tp, bundle, ev_var, ev_lit, ev_add, ev_sub, ev_mul, u_mod32, u_add32, u_neg32,
                u_sub32, u_mul32, p32_eq, b, x, x_tm,
            )?;
            let s0 = tp.forall_elim(l, ev_sub, ta);
            let s1 = tp.forall_elim(l, s0, tb);
            let s2 = tp.forall_elim(l, s1, x_tm);
            let sub32_c = tp.arena_mut().mk_const0(C_P34_SUB32);
            let add32_c = tp.arena_mut().mk_const0(C_P34_ADD32);
            let mod32_c = tp.arena_mut().mk_const0(C_P34_MOD32);
            let sub_c = tp.arena_mut().mk_const0(C_NAT_SUB);
            let s3 = tp.app2_eq(sub32_c, sa, sb);
            let va_tm = mk_cf_num(tp.arena_mut(), u64::from(va));
            let vb_tm = mk_cf_num(tp.arena_mut(), u64::from(vb));
            let us = tp.inst_term(u_sub32, vec![(0, nat, va_tm), (1, nat, vb_tm)]);
            // Unfold neg32 vb_tm
            let un = tp.inst_term(u_neg32, vec![(0, nat, vb_tm)]);
            let (_, mb_eq) = prove_p34_mod32_num(tp, bundle, u_mod32, p32_eq, u64::from(vb))?;
            let sub_rw = tp.app2_eq(sub_c, p32_eq, mb_eq);
            let neg_raw = (1u64 << 32) - u64::from(vb);
            let sub_num = crate::num_lemmas::prove_cf_sub(tp, prov, num, 1u64 << 32, u64::from(vb))?;
            let sub_both = tp.trans(sub_rw, sub_num);
            let m_sub = tp.app_eq(mod32_c, sub_both);
            let (neg_v, m_neg) = prove_p34_mod32_num(tp, bundle, u_mod32, p32_eq, neg_raw)?;
            let neg_eq = tp.trans_chain(&[un, m_sub, m_neg]);
            let r_va = tp.refl(va_tm);
            let s4 = tp.app2_eq(add32_c, r_va, neg_eq);
            let neg_tm = mk_cf_num(tp.arena_mut(), u64::from(neg_v));
            let ua = tp.inst_term(u_add32, vec![(0, nat, va_tm), (1, nat, neg_tm)]);
            let sum = u64::from(va) + u64::from(neg_v);
            let sum_eq = crate::num_lemmas::prove_cf_add(tp, prov, num, u64::from(va), u64::from(neg_v));
            let s5 = tp.app_eq(mod32_c, sum_eq);
            let (res, s6) = prove_p34_mod32_num(tp, bundle, u_mod32, p32_eq, sum)?;
            Ok((res, tp.trans_chain(&[s2, s3, us, s4, ua, s5, s6])))
        }
        PolyExpr::Mul(a, b) => {
            let ta = a.to_hol_term(tp.arena_mut());
            let tb = b.to_hol_term(tp.arena_mut());
            let (va, sa) = prove_expr_eval_at_x(
                tp, bundle, ev_var, ev_lit, ev_add, ev_sub, ev_mul, u_mod32, u_add32, u_neg32,
                u_sub32, u_mul32, p32_eq, a, x, x_tm,
            )?;
            let (vb, sb) = prove_expr_eval_at_x(
                tp, bundle, ev_var, ev_lit, ev_add, ev_sub, ev_mul, u_mod32, u_add32, u_neg32,
                u_sub32, u_mul32, p32_eq, b, x, x_tm,
            )?;
            let s0 = tp.forall_elim(l, ev_mul, ta);
            let s1 = tp.forall_elim(l, s0, tb);
            let s2 = tp.forall_elim(l, s1, x_tm);
            let mul32_c = tp.arena_mut().mk_const0(C_P34_MUL32);
            let s3 = tp.app2_eq(mul32_c, sa, sb);
            let va_tm = mk_cf_num(tp.arena_mut(), u64::from(va));
            let vb_tm = mk_cf_num(tp.arena_mut(), u64::from(vb));
            let um = tp.inst_term(u_mul32, vec![(0, nat, va_tm), (1, nat, vb_tm)]);
            let prod = u64::from(va) * u64::from(vb);
            let prod_eq = prove_cf_mul(tp, prov, num, u64::from(va), u64::from(vb));
            let mod32_c = tp.arena_mut().mk_const0(C_P34_MOD32);
            let s4 = tp.app_eq(mod32_c, prod_eq);
            let (res, s5) = prove_p34_mod32_num(tp, bundle, u_mod32, p32_eq, prod)?;
            Ok((res, tp.trans_chain(&[s2, s3, um, s4, s5])))
        }
        PolyExpr::And63 => Err("And63 is not a ring polynomial".into()),
    }
}

/// Directly proves a `Poly34Claim` (`⊢ C_P34_EQUIV lhs rhs`) via `K_0` `.holb` proofs
/// (chunked per probe so every `.holb` stays well under `MAX_PROOF_OPS = 262,144`)
/// using `H_bv32_poly34_sep` and admits it into `core` (under `used_axioms <= 0x07`, `hyps = 0`).
/// Returns `(claim_thm_hash, all_emitted_hashes_in_order)`.
pub fn prove_poly34_claim_k0(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    p34: &Poly34Theory,
    eval: &Poly34EvalLemmas,
    claim: &Poly34CorpusClaim,
) -> Result<(Hash, Vec<Hash>), String> {
    let prov = &bundle.chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let num = &bundle.num;
    let mut emitted = Vec::with_capacity(35);

    // Prove each probe `x ∈ 0..34`: `⊢ C_P34_MOD32 (lhs x) = C_P34_MOD32 (rhs x)`
    let mut probe_hashes = Vec::with_capacity(34);
    for x in 0..34u32 {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let ev_var = ref_core(core, &mut tp, eval.eval_var)?;
        let ev_lit = ref_core(core, &mut tp, eval.eval_lit)?;
        let ev_add = ref_core(core, &mut tp, eval.eval_add)?;
        let ev_sub = ref_core(core, &mut tp, eval.eval_sub)?;
        let ev_mul = ref_core(core, &mut tp, eval.eval_mul)?;
        let u_mod32 = ref_core(core, &mut tp, p34.defs.mod32_unf)?;
        let u_add32 = ref_core(core, &mut tp, p34.defs.add32_unf)?;
        let u_neg32 = ref_core(core, &mut tp, p34.defs.neg32_unf)?;
        let u_sub32 = ref_core(core, &mut tp, p34.defs.sub32_unf)?;
        let u_mul32 = ref_core(core, &mut tp, p34.defs.mul32_unf)?;
        let p32_eq = ref_core(core, &mut tp, num.pow2_32_eq_num)?;
        let x_tm = mk_cf_num(tp.arena_mut(), u64::from(x));
        let (vl, sl) = prove_expr_eval_at_x(
            &mut tp, bundle, ev_var, ev_lit, ev_add, ev_sub, ev_mul, u_mod32, u_add32, u_neg32,
            u_sub32, u_mul32, p32_eq, &claim.lhs, x, x_tm,
        )?;
        let (vr, sr) = prove_expr_eval_at_x(
            &mut tp, bundle, ev_var, ev_lit, ev_add, ev_sub, ev_mul, u_mod32, u_add32, u_neg32,
            u_sub32, u_mul32, p32_eq, &claim.rhs, x, x_tm,
        )?;
        if vl != vr {
            return Err(format!(
                "K_0 probe mismatch on {} at x={x}: lhs={vl}, rhs={vr}",
                claim.name
            ));
        }
        let sr_s = tp.sym(sr);
        let _ = tp.trans(sl, sr_s);
        let ph = admit_tp(core, &tp, &format!("k0_{}_p{x}", claim.name))?;
        probe_hashes.push(ph);
        emitted.push(ph);
    }

    // Combine all 34 probes via `AGREES_UP_TO` + `H_bv32_poly34_sep`!
    let mut a = TheoryArena::new();
    register_p34_sigs(&mut a);
    let mut tp = TheoryProof::new(&mut a);
    let h_sep = ref_core(core, &mut tp, p34.h_bv32_poly34_sep)?;
    let r_var = ref_core(core, &mut tp, p34.ring_var)?;
    let r_lit = ref_core(core, &mut tp, p34.ring_lit)?;
    let r_add = ref_core(core, &mut tp, p34.ring_add)?;
    let r_sub = ref_core(core, &mut tp, p34.ring_sub)?;
    let r_mul = ref_core(core, &mut tp, p34.ring_mul)?;
    let ag0 = ref_core(core, &mut tp, eval.agrees_up_to_zero)?;
    let ags = ref_core(core, &mut tp, eval.agrees_up_to_suc)?;
    let ag34 = ref_core(core, &mut tp, eval.agrees34_of_up_to)?;

    let (lp, rp_step) = prove_expr_is_ring(
        &mut tp, l, r_var, r_lit, r_add, r_sub, r_mul, &claim.lhs,
    )?;
    let (rq, rq_step) = prove_expr_is_ring(
        &mut tp, l, r_var, r_lit, r_add, r_sub, r_mul, &claim.rhs,
    )?;

    let ag_c = tp.arena_mut().mk_const0(C_P34_AGREES_UP_TO);
    let ag_p = tp.forall_elim(l, ag0, lp);
    let mut cur_ag = tp.forall_elim(l, ag_p, rq);
    for (x, &ph) in probe_hashes.iter().enumerate() {
        let eq_x = ref_core(core, &mut tp, ph)?;
        let x_tm = mk_cf_num(tp.arena_mut(), x as u64);
        let s1 = tp.forall_elim(l, ags, x_tm);
        let s2 = tp.forall_elim(l, s1, lp);
        let s3 = tp.forall_elim(l, s2, rq);
        let next_suc = tp.mp_many(l, s3, &[cur_ag, eq_x]);
        let suc_eq = crate::num_lemmas::prove_cf_suc(&mut tp, prov, num, x as u64);
        let r_lp = tp.refl(lp);
        let r_rq = tp.refl(rq);
        let rw = tp.app_many_eq(ag_c, &[suc_eq, r_lp, r_rq]);
        cur_ag = tp.eq_mp(rw, next_suc);
    }

    let f_ag1 = tp.forall_elim(l, ag34, lp);
    let f_ag2 = tp.forall_elim(l, f_ag1, rq);
    let ag34_step = tp.mp(l, f_ag2, cur_ag);

    let f_sep1 = tp.forall_elim(l, h_sep, lp);
    let f_sep2 = tp.forall_elim(l, f_sep1, rq);
    let _ = tp.mp_many(l, f_sep2, &[rp_step, rq_step, ag34_step]);
    let final_h = admit_tp(core, &tp, &format!("k0_{}", claim.name))?;
    emitted.push(final_h);
    Ok((final_h, emitted))
}

// ============================================================================
// Part C.2: Reflected `poly34_sig` / `poly34_ctx` & `HOL_DERIVABLE` Bridge
// ============================================================================

/// Exact Rule 5.4 `ctx` bundle for `K_1` and `K_2`:
/// `ctx[0]` is ALWAYS `H_bv32_poly34_sep`, followed by the minimal fixed set of
/// `0x07`-proved logic, ring, evaluation, and arithmetic lemmas needed so that
/// `HOL_DERIVABLE poly34_sig poly34_ctx NIL (C_P34_EQUIV hp hq)` is genuinely
/// derivable for every ring polynomial pair `(hp, hq)` agreeing on `0..33`.
#[derive(Debug, Clone)]
pub struct Poly34ReflectedCtx {
    pub mod32_div_mod: Hash,
    pub lt_zero_suc: Hash,
    pub lt_suc_suc: Hash,
    /// Ordered `0x07` theorem hashes for `ctx` (`ctx[0] == p34.h_bv32_poly34_sep`).
    pub ctx_hashes: Vec<Hash>,
    /// Canonical `canon_term` bytes for each `ctx[j]`.
    pub ctx_canons: Vec<Vec<u8>>,
}

/// Admits the 3 small auxiliary `0x07` lemmas (`mod32_div_mod`, `lt_zero_suc`,
/// `lt_suc_suc`) and assembles the fixed `Poly34ReflectedCtx` (`ctx[0] = H_bv32_poly34_sep`).
pub fn admit_p34_reflected_ctx(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    p34: &Poly34Theory,
    eval: &Poly34EvalLemmas,
) -> Result<Poly34ReflectedCtx, String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;
    let num = &bundle.num;

    // 1. `⊢ r < C_POW2_32 ==> C_P34_MOD32 (r + C_POW2_32 * q) = r`
    let mod32_div_mod = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let vr = a.mk_fvar(0, nat);
        let vq = a.mk_fvar(1, nat);
        let p32 = a.mk_const0(C_POW2_32);
        let h_lt = mk_nat_lt(&mut a, vr, p32);
        let mut tp = TheoryProof::new(&mut a);
        let uq = ref_core(core, &mut tp, p34.mod32.mod32_unique)?;
        let ac = ref_core(core, &mut tp, prov.nat_add_comm)?;
        let a_lt = tp.assume(h_lt);
        let pq = mk_nat_mul(tp.arena_mut(), p32, vq);
        let r_pq = mk_nat_add(tp.arena_mut(), vr, pq);
        let ac_i = tp.inst_term(ac, vec![(0, nat, vr), (1, nat, pq)]);
        let uq_i = tp.inst_term(uq, vec![(0, nat, r_pq), (1, nat, vq), (2, nat, vr)]);
        let eq = tp.mp_many(l, uq_i, &[a_lt, ac_i]);
        let _ = tp.disch(l, h_lt, eq);
        admit_tp(core, &tp, "p34_mod32_div_mod")?
    };

    // 2. `⊢ 0 < SUC n`
    let lt_zero_suc = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let vn = a.mk_fvar(0, nat);
        let nz = mk_nat_zero(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let lsi = ref_core(core, &mut tp, prov.nat_lt_suc_iff)?;
        let lz = ref_core(core, &mut tp, prov.nat_le_zero)?;
        let lsi_i = tp.inst_term(lsi, vec![(0, nat, nz), (1, nat, vn)]);
        let lz_i = tp.inst_term(lz, vec![(0, nat, vn)]);
        let _ = tp.eq_mp_rev(lsi_i, lz_i);
        admit_tp(core, &tp, "p34_lt_zero_suc")?
    };

    // 3. `⊢ a < b ==> SUC a < SUC b`
    let lt_suc_suc = {
        let mut a = TheoryArena::new();
        register_p34_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let va = a.mk_fvar(0, nat);
        let vb = a.mk_fvar(1, nat);
        let h_lt = mk_nat_lt(&mut a, va, vb);
        let mut tp = TheoryProof::new(&mut a);
        let ltu = ref_core(core, &mut tp, p34.ring.nat_lt_unf)?;
        let lsi = ref_core(core, &mut tp, prov.nat_lt_suc_iff)?;
        let a_lt = tp.assume(h_lt);
        let u_ab = tp.inst_term(ltu, vec![(0, nat, va), (1, nat, vb)]);
        let sa_le_b = tp.eq_mp(u_ab, a_lt);
        let sa = mk_nat_suc(tp.arena_mut(), va);
        let lsi_i = tp.inst_term(lsi, vec![(0, nat, sa), (1, nat, vb)]);
        let sa_lt_sb = tp.eq_mp_rev(lsi_i, sa_le_b);
        let _ = tp.disch(l, h_lt, sa_lt_sb);
        admit_tp(core, &tp, "p34_lt_suc_suc")?
    };

    let ctx_hashes = vec![
        p34.h_bv32_poly34_sep, // ctx[0] (Rule 5.4!)
        l.prelude.refs.true_def,
        l.prelude.refs.and_def,
        l.prelude.refs.imp_def,
        l.forall_def,
        p34.ring_var,
        p34.ring_lit,
        p34.ring_add,
        p34.ring_sub,
        p34.ring_mul,
        eval.eval_var,
        eval.eval_lit,
        eval.eval_add,
        eval.eval_sub,
        eval.eval_mul,
        eval.agrees_up_to_zero,
        eval.agrees_up_to_suc,
        eval.agrees34_of_up_to,
        num.suc_zero,
        num.suc_b0,
        num.suc_b1,
        prov.nat_add_zero,
        prov.nat_add_suc,
        prov.nat_mul_zero,
        prov.nat_mul_suc,
        p34.defs.add32_unf,
        p34.defs.sub32_unf,
        p34.defs.neg32_unf,
        p34.defs.mul32_unf,
        p34.defs.mod32_unf,
        mod32_div_mod,
        lt_zero_suc,
        lt_suc_suc,
        num.pow2_32_eq_num,
    ];

    let mut ctx_canons = Vec::with_capacity(ctx_hashes.len());
    for &h in &ctx_hashes {
        let mut ha = TheoryArena::new();
        register_p34_sigs(&mut ha);
        let tm = lookup_thm_concl(core, h, &mut ha)?;
        let c = holw_sdk::v2::canon_term_from_legacy(&ha, tm)
            .map_err(|e| format!("canon ctx thm: {e}"))?;
        ctx_canons.push(c);
    }

    Ok(Poly34ReflectedCtx {
        mod32_div_mod,
        lt_zero_suc,
        lt_suc_suc,
        ctx_hashes,
        ctx_canons,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use archive_theories::chkvm::admit_chkvm_v2;
    use holw_sdk::v2::{canon_term_from_legacy, hash_v2_thm_from_legacy, ALLOWED_AXIOMS_V2};

    #[test]
    fn k_poly34_h_bv32_poly34_sep_and_checkers_ref_vm() -> Result<(), String> {
        let mut core = Core::in_memory();
        let chkvm = admit_chkvm_v2(&mut core).map_err(|e| format!("admit_chkvm_v2: {e}"))?;
        let bundle = CheckerForgeBundle::from_chkvm(&mut core, chkvm)?;
        let p34 = admit_poly34_theory(&mut core, &bundle)?;
        let eval = admit_p34_eval_lemmas(&mut core, &bundle, &p34)?;
        let rctx = admit_p34_reflected_ctx(&mut core, &bundle, &p34, &eval)?;
        let total_ctx_bytes: usize = rctx.ctx_canons.iter().map(|c| c.len()).sum();
        println!(
            "Poly34ReflectedCtx: {} theorems, total_ctx_bytes={} (ctx[0]={} bytes)",
            rctx.ctx_hashes.len(),
            total_ctx_bytes,
            rctx.ctx_canons[0].len()
        );
        let corpus = build_poly34_30_claim_corpus();
        assert_eq!(corpus.len(), 30);
        // Sanity check K_0 direct `.holb` proof on corpus[0]
        {
            let (h_k0, _) = prove_poly34_claim_k0(&mut core, &bundle, &p34, &eval, &corpus[0])?;
            let thm = core
                .kernel()
                .get_thm(&h_k0)
                .ok_or_else(|| "missing k0 thm".to_string())?;
            assert!(thm.hyps.is_empty());
            assert_eq!(thm.used_axioms.0 & !ALLOWED_AXIOMS_V2, 0);
        }
        for h in [
            p34.mod32.fact34_mod32_zero,
            p34.fact_binom_id,
            p34.ring_fn_imp_good,
            p34.h_bv32_poly34_sep,
        ] {
            let thm = core
                .kernel()
                .get_thm(&h)
                .ok_or_else(|| "missing poly34 thm".to_string())?;
            assert!(thm.hyps.is_empty());
            assert_eq!(thm.used_axioms.0 & !ALLOWED_AXIOMS_V2, 0);
        }

        // Build H_bv32_poly34_sep canonical bytes
        let mut ha = TheoryArena::new();
        register_p34_sigs(&mut ha);
        let h_sep_tm = lookup_thm_concl(&core, p34.h_bv32_poly34_sep, &mut ha)?;
        let canon_h_sep = canon_term_from_legacy(&ha, h_sep_tm)
            .map_err(|e| format!("canon h_sep: {e}"))?;

        let k1 = build_k1_poly34_checker(&[&canon_h_sep])?;
        let k2 = build_k2_horner_checker(&[&canon_h_sep])?;
        println!(
            "K_1 compiled: {} instrs ({} bytes), loops={}, canon_h_sep={} bytes",
            k1.n_instrs,
            k1.code.len(),
            k1.loops.len(),
            canon_h_sep.len()
        );
        println!(
            "K_2 compiled: {} instrs ({} bytes), loops={}",
            k2.n_instrs,
            k2.code.len(),
            k2.loops.len()
        );

        let sig0 = [0u8; 8];
        // Verify ALL 30 corpus claims ACCEPT on both K_1 and K_2!
        for item in &corpus {
            let mut ta = TheoryArena::new();
            register_p34_sigs(&mut ta);
            let lt = item.lhs.to_hol_term(&mut ta);
            let rt = item.rhs.to_hol_term(&mut ta);
            let cl = mk_p34_equiv(&mut ta, lt, rt);
            let canon_cl = canon_term_from_legacy(&ta, cl)
                .map_err(|e| format!("canon cl: {e}"))?;
            let pkg = encode_pkg_bytes_with_sig(&sig0, &[&canon_h_sep], &canon_cl);
            let ch = hash_v2_thm_from_legacy(&ta, cl).map_err(|e| format!("hash: {e}"))?;

            let cert1 = encode_k1_cert(&item.probes);
            let env1 = pack_chk_env_bytes(&ch, &pkg, &cert1)?;
            let out1 = exec_chkisa_ref(&k1.code, &env1, 500_000)?;
            assert_eq!(out1.status, VmStatus::Accept, "K_1 must accept {}", item.name);

            let cert2 = encode_k2_horner_cert(&item.coeffs_desc);
            let env2 = pack_chk_env_bytes(&ch, &pkg, &cert2)?;
            let out2 = exec_chkisa_ref(&k2.code, &env2, 500_000)?;
            assert_eq!(out2.status, VmStatus::Accept, "K_2 must accept {}", item.name);
        }

        // Negative control: x & 63 impostor MUST be REJECTED by both K_1 and K_2!
        {
            let mut ta = TheoryArena::new();
            register_p34_sigs(&mut ta);
            let lt = PolyExpr::Var.to_hol_term(&mut ta);
            let rt = PolyExpr::And63.to_hol_term(&mut ta);
            let cl = mk_p34_equiv(&mut ta, lt, rt);
            let canon_cl = canon_term_from_legacy(&ta, cl)
                .map_err(|e| format!("canon imp: {e}"))?;
            let pkg = encode_pkg_bytes_with_sig(&sig0, &[&canon_h_sep], &canon_cl);
            let ch = hash_v2_thm_from_legacy(&ta, cl).map_err(|e| format!("hash: {e}"))?;
            let cert1 = encode_k1_cert(&PolyExpr::Var.probes34());
            let env1 = pack_chk_env_bytes(&ch, &pkg, &cert1)?;
            assert_eq!(exec_chkisa_ref(&k1.code, &env1, 500_000)?.status, VmStatus::Reject);
            let cert2 = encode_k2_horner_cert(&[1, 0]);
            let env2 = pack_chk_env_bytes(&ch, &pkg, &cert2)?;
            assert_eq!(exec_chkisa_ref(&k2.code, &env2, 500_000)?.status, VmStatus::Reject);
        }

        // Negative control: non-Poly34 claim MUST return Fallback (2)!
        {
            let mut ta = TheoryArena::new();
            register_p34_sigs(&mut ta);
            let b_ty = ta.ty_bool();
            let x0 = ta.mk_fvar(0, b_ty);
            let cl = ta.mk_eq_typed(b_ty, x0, x0);
            let canon_cl = canon_term_from_legacy(&ta, cl)
                .map_err(|e| format!("canon fb: {e}"))?;
            let pkg = encode_pkg_bytes_with_sig(&sig0, &[&canon_h_sep], &canon_cl);
            let ch = hash_v2_thm_from_legacy(&ta, cl).map_err(|e| format!("hash: {e}"))?;
            let env1 = pack_chk_env_bytes(&ch, &pkg, &[])?;
            assert_eq!(exec_chkisa_ref(&k1.code, &env1, 500_000)?.status, VmStatus::Fallback);
            assert_eq!(exec_chkisa_ref(&k2.code, &env1, 500_000)?.status, VmStatus::Fallback);
        }
        Ok(())
    }
}
