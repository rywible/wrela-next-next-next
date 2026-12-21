//! Automated compositional `C_CF_SAFE` Hoare proof synthesizer (`ProofSynth`),
//! RAM `STORE64`/`LOAD64` scratch-slot & RO-frame helpers (`CfRamTheorems`),
//! automatic `RefThm` chunking (`<= 40` instrs per `.holb`), 1-call chunked
//! fixed byte-slice verifier (`emit_check_bytes_exact_chunked` +
//! `prove_bytes_eq_chunked`), and ergonomic `While` loop synthesizer
//! (`prove_while_safe`).
//!
//! Zero external crates, zero `unsafe`, zero panics in production code.

use std::collections::HashMap;

use archive_theories::chkvm::{
    mk_bv64_of_nat, mk_nat_of_bv64, ty_bv64, ty_prog, C_BV64_OF_NAT, C_MEM_LOAD64, C_MEM_LOAD8,
    C_REP_BV64, OP_CONST, OP_EQ, OP_JZ, OP_LOAD64, OP_LOAD8,
};
use archive_theories::logic::{
    mk_app3, mk_c_cond, mk_c_not, mk_lam, mk_lam_many, Step, TheoryArena, TheoryProof, C_NOT,
};
use archive_theories::nat_list::{mk_nat_suc, mk_nat_zero, ty_nat};
use archive_theories::prov_holw_v2::{
    mk_byte_lit, mk_nat_add, mk_nat_le, mk_nat_lt, mk_nat_mul, ty_byte, C_NAT_ADD,
    C_NAT_DIV, C_NAT_LE, C_NAT_LT, C_NAT_MOD, C_NAT_MUL, C_POW2_64,
};
use holw_core::core::Core;
use holw_core::hol::{HolArena, TermId, CONST_EQ};
use holw_core::sha256::Hash;
use holw_sdk::v2::VM_MEM_BYTES;
use holw_sdk::{mk_c_and, mk_c_imp, mk_c_true};

use crate::hoare::{
    prove_mem_load64_eq_lits, prove_mem_load8_eq_lit, prove_safe_nonaccept_sink,
    prove_safe_step_cont, prove_safe_while_ind, CheckerForgeBundle,
};
use crate::ir::{BinOpKind, IrBuilder, MemWidth, ReturnCode, VarId};
use crate::lower::CompiledChecker;
use crate::num_lemmas::{
    lookup_const_def_thm, lookup_thm_concl, mk_cf_num, prove_cf_add, prove_cf_div_mod, prove_cf_le,
    prove_cf_lt, prove_cf_mul, prove_cf_neq, prove_cf_suc, prove_cf_unary_eq_num, CfNumTheorems,
};
use crate::proof_helpers::{
    admit_tp, dest_app_res, dest_eq_res, nat_induction_step, rewrite_subterms,
};
use crate::step_synth::{prove_vm_step_at_pc_norm, ProgTreeNode};
use crate::vm_lemmas::{
    mk_cf_safe, mk_cf_safe_lt, mk_mem_load64, mk_mem_load8, register_cf_vm_sigs, ty_cf_inv,
};

/// Default maximum number of `ChkISA` instructions stepped inside a single `.holb`
/// proof chunk before admitting an intermediate `RefThm` checkpoint.
pub const DEFAULT_CHUNK_SIZE: usize = 32;
/// Hard upper bound on instructions per `.holb` chunk (guarantees safety margin
/// far below `MAX_PROOF_OPS = 262,144`).
pub const MAX_CHUNK_SIZE: usize = 40;

fn ref_core(core: &Core, tp: &mut TheoryProof<'_>, h: Hash) -> Result<Step, String> {
    let concl = lookup_thm_concl(core, h, tp.arena_mut())?;
    Ok(tp.ref_thm_concl(h, concl))
}

// ============================================================================
// 1. RAM `STORE{8,32,64}` / `LOAD64` Scratch-Slot & RO-Frame Helpers
// ============================================================================

/// Admitted `0x07` RAM scratch-slot & read-only prefix preservation theorems.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CfRamTheorems {
    /// `⊢ ro <= ea ==> i < ro ==> C_MEM_STORE8 m ea v i = m i`
    pub mem_store8_preserves_ro: Hash,
    /// `⊢ ro <= ea ==> i < ro ==> C_MEM_STORE32 m ea v i = m i`
    pub mem_store32_preserves_ro: Hash,
    /// `⊢ ro <= ea ==> i < ro ==> C_MEM_STORE64 m ea v i = m i`
    pub mem_store64_preserves_ro: Hash,
    /// `⊢ v < C_POW2_64 ==> C_MEM_LOAD64 (C_MEM_STORE64 m a v) a = v`
    pub mem_store64_load64_same: Hash,
    /// `⊢ (a2 + 8 <= a1 \/ a1 + 8 <= a2) ==> C_MEM_LOAD64 (C_MEM_STORE64 m a1 v) a2 = C_MEM_LOAD64 m a2`
    pub mem_store64_load64_nonoverlap: Hash,
    /// `⊢ C_MEM_LOAD64 m ea < C_POW2_64`
    pub mem_load64_lt_p64: Hash,
}

/// Admits the `0x07` RAM scratch-slot and RO-frame preservation theorems in `core`.
pub fn admit_cf_ram_theorems(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
) -> Result<CfRamTheorems, String> {
    let prov = &bundle.chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let vm = &bundle.vm;

    // 1. `mem_store8_preserves_ro`
    let mem_store8_preserves_ro = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let mem_ty = a.ty_fun(nat, byte);
        let vm_v = a.mk_fvar(0, mem_ty);
        let vea = a.mk_fvar(1, nat);
        let vv = a.mk_fvar(2, nat);
        let vi = a.mk_fvar(3, nat);
        let vro = a.mk_fvar(4, nat);
        let h1 = mk_nat_le(&mut a, vro, vea);
        let h2 = mk_nat_lt(&mut a, vi, vro);
        let mut tp = TheoryProof::new(&mut a);
        let a1 = tp.assume(h1);
        let a2 = tp.assume(h2);
        let llt = ref_core(core, &mut tp, prov.nat_lt_le_trans)?;
        let llt_i = tp.inst_term(llt, vec![(0, nat, vi), (1, nat, vro), (2, nat, vea)]);
        let i_lt_ea = tp.mp_many(l, llt_i, &[a2, a1]);
        let lneq = ref_core(core, &mut tp, prov.nat_lt_not_eq)?;
        let lneq_i = tp.inst_term(lneq, vec![(0, nat, vi), (1, nat, vea)]);
        let i_neq_ea = tp.mp(l, lneq_i, i_lt_ea);
        let s8 = ref_core(core, &mut tp, vm.mem_store8_neq)?;
        let s8_i = tp.inst_term(s8, vec![(0, mem_ty, vm_v), (1, nat, vea), (2, nat, vv), (3, nat, vi)]);
        let res = tp.mp(l, s8_i, i_neq_ea);
        let _ = tp.disch_many(l, &[h1, h2], res);
        admit_tp(core, &tp, "cf_mem_store8_preserves_ro")?
    };

    // 2. `mem_store32_preserves_ro`
    let mem_store32_preserves_ro = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let mem_ty = a.ty_fun(nat, byte);
        let vm_v = a.mk_fvar(0, mem_ty);
        let vea = a.mk_fvar(1, nat);
        let vv = a.mk_fvar(2, nat);
        let vi = a.mk_fvar(3, nat);
        let vro = a.mk_fvar(4, nat);
        let h1 = mk_nat_le(&mut a, vro, vea);
        let h2 = mk_nat_lt(&mut a, vi, vro);
        let mut tp = TheoryProof::new(&mut a);
        let a1 = tp.assume(h1);
        let a2 = tp.assume(h2);
        let llt = ref_core(core, &mut tp, prov.nat_lt_le_trans)?;
        let llt_i = tp.inst_term(llt, vec![(0, nat, vi), (1, nat, vro), (2, nat, vea)]);
        let i_lt_ea = tp.mp_many(l, llt_i, &[a2, a1]);
        let s32 = ref_core(core, &mut tp, vm.mem_store32_outside)?;
        let s32_i = tp.inst_term(s32, vec![(0, mem_ty, vm_v), (1, nat, vea), (2, nat, vv), (3, nat, vi)]);
        let (imp_f, _) = dest_app_res(&tp, s32_i.concl, "s32 imp")?;
        let (_, disj_tm) = dest_app_res(&tp, imp_f, "s32 disj")?;
        let (_, rhs_disj) = dest_app_res(&tp, disj_tm, "s32 rhs")?;
        let disj = tp.or_intro_l(l, i_lt_ea, rhs_disj);
        let res = tp.mp(l, s32_i, disj);
        let _ = tp.disch_many(l, &[h1, h2], res);
        admit_tp(core, &tp, "cf_mem_store32_preserves_ro")?
    };

    // 3. `mem_store64_preserves_ro`
    let mem_store64_preserves_ro = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let mem_ty = a.ty_fun(nat, byte);
        let vm_v = a.mk_fvar(0, mem_ty);
        let vea = a.mk_fvar(1, nat);
        let vv = a.mk_fvar(2, nat);
        let vi = a.mk_fvar(3, nat);
        let vro = a.mk_fvar(4, nat);
        let h1 = mk_nat_le(&mut a, vro, vea);
        let h2 = mk_nat_lt(&mut a, vi, vro);
        let mut tp = TheoryProof::new(&mut a);
        let a1 = tp.assume(h1);
        let a2 = tp.assume(h2);
        let llt = ref_core(core, &mut tp, prov.nat_lt_le_trans)?;
        let llt_i = tp.inst_term(llt, vec![(0, nat, vi), (1, nat, vro), (2, nat, vea)]);
        let i_lt_ea = tp.mp_many(l, llt_i, &[a2, a1]);
        let s64 = ref_core(core, &mut tp, vm.mem_store64_outside)?;
        let s64_i = tp.inst_term(s64, vec![(0, mem_ty, vm_v), (1, nat, vea), (2, nat, vv), (3, nat, vi)]);
        let (imp_f, _) = dest_app_res(&tp, s64_i.concl, "s64 imp")?;
        let (_, disj_tm) = dest_app_res(&tp, imp_f, "s64 disj")?;
        let (_, rhs_disj) = dest_app_res(&tp, disj_tm, "s64 rhs")?;
        let disj = tp.or_intro_l(l, i_lt_ea, rhs_disj);
        let res = tp.mp(l, s64_i, disj);
        let _ = tp.disch_many(l, &[h1, h2], res);
        admit_tp(core, &tp, "cf_mem_store64_preserves_ro")?
    };

    // 4. `mem_load64_lt_p64`: `⊢ C_MEM_LOAD64 m ea < C_POW2_64`
    let mem_load64_lt_p64 = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let mem_ty = a.ty_fun(nat, byte);
        let vm_v = a.mk_fvar(0, mem_ty);
        let vea = a.mk_fvar(1, nat);
        let mut tp = TheoryProof::new(&mut a);

        let u64 = ref_core(core, &mut tp, vm.mem_load64_unf)?;
        let u64_i = tp.inst_term(u64, vec![(0, mem_ty, vm_v), (1, nat, vea)]);
        let (_, _, rhs_64) = dest_eq_res(&tp, u64_i.concl, "l64 unf")?;
        let (add_lo, mul_hi) = dest_app_res(&tp, rhs_64, "l64 add")?;
        let (_, lo_tm) = dest_app_res(&tp, add_lo, "l64 lo")?;
        let (mul_hi_f, p32_tm) = dest_app_res(&tp, mul_hi, "l64 mul")?;
        let (_, hi_tm) = dest_app_res(&tp, mul_hi_f, "l64 hi")?;

        let l32_lt = ref_core(core, &mut tp, bundle.hoare.mem_load32_lt_p32)?;
        let (_, ea4_tm) = dest_app_res(&tp, hi_tm, "l64 ea4")?;
        let lo_lt = tp.inst_term(l32_lt, vec![(0, mem_ty, vm_v), (1, nat, vea)]);
        let hi_lt = tp.inst_term(l32_lt, vec![(0, mem_ty, vm_v), (1, nat, ea4_tm)]);

        let lta = ref_core(core, &mut tp, bundle.hoare.nat_lt_add_r)?;
        let lta_i = tp.inst_term(lta, vec![(0, nat, lo_tm), (1, nat, p32_tm), (2, nat, mul_hi)]);
        let step1 = tp.mp(l, lta_i, lo_lt);

        let ms = ref_core(core, &mut tp, prov.nat_mul_suc)?;
        let ms_i = tp.inst_term(ms, vec![(0, nat, hi_tm), (1, nat, p32_tm)]);
        let ms_sym = tp.sym(ms_i);
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let r_rhs = tp.refl(rhs_64);
        let rw_ms = tp.app2_eq(lt_c, r_rhs, ms_sym);
        let step2 = tp.eq_mp(rw_ms, step1);

        let shi = mk_nat_suc(tp.arena_mut(), hi_tm);
        let u_hi_lt = {
            let (dh, dc, _) = lookup_const_def_thm(core, C_NAT_LT, tp.arena_mut())?;
            let d = tp.ref_thm_concl(dh, dc);
            tp.unfold_const_app(d, &[hi_tm, p32_tm])
        };
        let shi_le_p32 = tp.eq_mp(u_hi_lt, hi_lt);

        let mul_le_l = {
            let vd = tp.arena_mut().mk_fvar(10, nat);
            let va = tp.arena_mut().mk_fvar(11, nat);
            let vc = tp.arena_mut().mk_fvar(12, nat);
            let body_d = {
                let lhs = mk_nat_mul(tp.arena_mut(), va, vc);
                let da = mk_nat_add(tp.arena_mut(), vd, va);
                let rhs = mk_nat_mul(tp.arena_mut(), da, vc);
                mk_nat_le(tp.arena_mut(), lhs, rhs)
            };
            let pred_d = mk_lam(tp.arena_mut(), 10, nat, body_d);
            let nz = mk_nat_zero(tp.arena_mut());
            let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
            let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
            let ac = mk_nat_mul(tp.arena_mut(), va, vc);

            let p0 = {
                let az_r = ref_core(core, &mut tp, prov.nat_add_zero)?;
                let az = tp.inst_term(az_r, vec![(0, nat, va)]);
                let r_vc = tp.refl(vc);
                let m_eq = tp.app2_eq(mul_c, az, r_vc);
                let lr_r = ref_core(core, &mut tp, prov.nat_le_refl)?;
                let le_r = tp.inst_term(lr_r, vec![(0, nat, ac)]);
                let r_ac = tp.refl(ac);
                let rw = tp.app2_eq(le_c, r_ac, m_eq);
                let res = tp.eq_mp_rev(rw, le_r);
                let bt = tp.beta(pred_d, nz);
                tp.eq_mp_rev(bt, res)
            };
            let ps = {
                let vk = tp.arena_mut().mk_fvar(13, nat);
                let sk = mk_nat_suc(tp.arena_mut(), vk);
                let ih_app = tp.arena_mut().mk_app(pred_d, vk);
                let ih_bt = tp.beta(pred_d, vk);
                let a_ih = tp.assume(ih_app);
                let ih_body = tp.eq_mp(ih_bt, a_ih);

                let as_r = ref_core(core, &mut tp, prov.nat_add_suc)?;
                let as_eq = tp.inst_term(as_r, vec![(0, nat, vk), (1, nat, va)]);
                let r_vc = tp.refl(vc);
                let m1 = tp.app2_eq(mul_c, as_eq, r_vc);
                let ka = mk_nat_add(tp.arena_mut(), vk, va);
                let m2 = tp.inst_term(ms, vec![(0, nat, ka), (1, nat, vc)]);
                let ka_c = mk_nat_mul(tp.arena_mut(), ka, vc);
                let comm_r = ref_core(core, &mut tp, prov.nat_add_comm)?;
                let m3 = tp.inst_term(comm_r, vec![(0, nat, vc), (1, nat, ka_c)]);
                let eq_rhs = tp.trans_chain(&[m1, m2, m3]);

                let lar_r = ref_core(core, &mut tp, prov.nat_le_add_r)?;
                let lar = tp.inst_term(lar_r, vec![(0, nat, ac), (1, nat, ka_c), (2, nat, vc)]);
                let step_le = tp.mp(l, lar, ih_body);
                let r_ac = tp.refl(ac);
                let rw = tp.app2_eq(le_c, r_ac, eq_rhs);
                let res = tp.eq_mp_rev(rw, step_le);
                let bt = tp.beta(pred_d, sk);
                let res_s = tp.eq_mp_rev(bt, res);
                let d_ih = tp.disch(l, ih_app, res_s);
                tp.forall_intro(l, 13, nat, d_ih)
            };
            let all_d = nat_induction_step(&mut tp, &prov.nat_list, pred_d, p0, ps);
            let (le_dh, le_dc, _) = lookup_const_def_thm(core, C_NAT_LE, tp.arena_mut())?;
            let le_d = tp.ref_thm_concl(le_dh, le_dc);
            let u_le = tp.unfold_const_app(le_d, &[shi, p32_tm]);
            let ex_d = tp.eq_mp(u_le, shi_le_p32);
            let vd2 = tp.arena_mut().mk_fvar(14, nat);
            let sum_sd = mk_nat_add(tp.arena_mut(), shi, vd2);
            let h_eq_d = tp.arena_mut().mk_eq_typed(nat, sum_sd, p32_tm);
            let a_eq_d = tp.assume(h_eq_d);
            let raw_le = tp.forall_elim(l, all_d, vd2);
            let inst_ac = tp.inst_term(raw_le, vec![(11, nat, shi), (12, nat, p32_tm)]);
            let comm_r = ref_core(core, &mut tp, prov.nat_add_comm)?;
            let comm_ds = tp.inst_term(comm_r, vec![(0, nat, vd2), (1, nat, shi)]);
            let sum_eq = tp.trans(comm_ds, a_eq_d);
            let r_p32 = tp.refl(p32_tm);
            let m_eq = tp.app2_eq(mul_c, sum_eq, r_p32);
            let lhs_m = mk_nat_mul(tp.arena_mut(), shi, p32_tm);
            let r_lhs = tp.refl(lhs_m);
            let rw = tp.app2_eq(le_c, r_lhs, m_eq);
            let p_d = tp.eq_mp(rw, inst_ac);
            tp.exists_elim(l, ex_d, 14, nat, p_d)
        };

        let llt = ref_core(core, &mut tp, prov.nat_lt_le_trans)?;
        let shi_p32 = mk_nat_mul(tp.arena_mut(), shi, p32_tm);
        let p32_sq = mk_nat_mul(tp.arena_mut(), p32_tm, p32_tm);
        let llt_i = tp.inst_term(llt, vec![(0, nat, rhs_64), (1, nat, shi_p32), (2, nat, p32_sq)]);
        let lt_sq = tp.mp_many(l, llt_i, &[step2, mul_le_l]);
        let p64_def = ref_core(core, &mut tp, prov.pow2_64_def)?;
        let p64_sym = tp.sym(p64_def);
        let r_rhs2 = tp.refl(rhs_64);
        let rw1 = tp.app2_eq(lt_c, r_rhs2, p64_sym);
        let lt_p64_rhs = tp.eq_mp(rw1, lt_sq);
        let p64_tm = tp.arena_mut().mk_const0(C_POW2_64);
        let r_p64 = tp.refl(p64_tm);
        let rw2 = tp.app2_eq(lt_c, u64_i, r_p64);
        let _ = tp.eq_mp_rev(rw2, lt_p64_rhs);
        admit_tp(core, &tp, "cf_mem_load64_lt_p64")?
    };

    Ok(CfRamTheorems {
        mem_store8_preserves_ro,
        mem_store32_preserves_ro,
        mem_store64_preserves_ro,
        mem_store64_load64_same: vm.mem_store64_load64_at,
        mem_store64_load64_nonoverlap: vm.mem_store64_load64_disjoint,
        mem_load64_lt_p64,
    })
}

/// Proves `⊢ C_MEM_STORE64 m ea v i = m i` from `h_ro_le_ea: ⊢ ro <= ea` and `h_i_lt_ro: ⊢ i < ro`.
#[allow(clippy::too_many_arguments)]
pub fn prove_mem_store64_preserves_ro(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    ram: &CfRamTheorems,
    mem: TermId,
    ea: TermId,
    val: TermId,
    idx: TermId,
    ro: TermId,
    h_ro_le_ea: Step,
    h_i_lt_ro: Step,
) -> Result<Step, String> {
    let l = &bundle.chkvm.prov_holw.nat_list.logic;
    let nat = ty_nat(tp.arena_mut());
    let byte = ty_byte(tp.arena_mut());
    let mem_ty = tp.arena_mut().ty_fun(nat, byte);
    let r = ref_core(core, tp, ram.mem_store64_preserves_ro)?;
    let inst = tp.inst_term(
        r,
        vec![
            (0, mem_ty, mem),
            (1, nat, ea),
            (2, nat, val),
            (3, nat, idx),
            (4, nat, ro),
        ],
    );
    Ok(tp.mp_many(l, inst, &[h_ro_le_ea, h_i_lt_ro]))
}

/// Proves `⊢ C_MEM_LOAD64 (C_MEM_STORE64 m a v) a = v` from `h_v_lt: ⊢ v < C_POW2_64`.
#[allow(clippy::too_many_arguments)]
pub fn prove_mem_store64_load64_same(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    ram: &CfRamTheorems,
    mem: TermId,
    addr: TermId,
    val: TermId,
    h_v_lt: Step,
) -> Result<Step, String> {
    let l = &bundle.chkvm.prov_holw.nat_list.logic;
    let nat = ty_nat(tp.arena_mut());
    let byte = ty_byte(tp.arena_mut());
    let mem_ty = tp.arena_mut().ty_fun(nat, byte);
    let r = ref_core(core, tp, ram.mem_store64_load64_same)?;
    let inst = tp.inst_term(r, vec![(0, mem_ty, mem), (1, nat, addr), (2, nat, val)]);
    Ok(tp.mp(l, inst, h_v_lt))
}

/// Proves `⊢ C_MEM_LOAD64 (C_MEM_STORE64 m a1 v) a2 = C_MEM_LOAD64 m a2` for concrete
/// non-overlapping 8-byte slots (`a1 + 8 <= a2` or `a2 + 8 <= a1`).
#[allow(clippy::too_many_arguments)]
pub fn prove_mem_store64_load64_nonoverlap(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    ram: &CfRamTheorems,
    mem: TermId,
    a1: u64,
    val: TermId,
    a2: u64,
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let num = &bundle.num;
    let nat = ty_nat(tp.arena_mut());
    let byte = ty_byte(tp.arena_mut());
    let mem_ty = tp.arena_mut().ty_fun(nat, byte);
    let a1_tm = mk_cf_num(tp.arena_mut(), a1);
    let a2_tm = mk_cf_num(tp.arena_mut(), a2);
    let r = ref_core(core, tp, ram.mem_store64_load64_nonoverlap)?;
    let inst = tp.inst_term(
        r,
        vec![
            (0, mem_ty, mem),
            (1, nat, a1_tm),
            (2, nat, val),
            (3, nat, a2_tm),
        ],
    );
    let (imp_f, _) = dest_app_res(tp, inst.concl, "nonoverlap imp")?;
    let (_, disj_tm) = dest_app_res(tp, imp_f, "nonoverlap disj")?;
    let (or_l, rhs_disj) = dest_app_res(tp, disj_tm, "nonoverlap or_r")?;
    let (_, lhs_disj) = dest_app_res(tp, or_l, "nonoverlap or_l")?;
    let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
    let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
    let u8_eq = prove_cf_unary_eq_num(tp, prov, num, 8);
    let n8_def = ref_core(core, tp, prov.n8_def)?;
    let (_, _, n8_rhs) = dest_eq_res(tp, n8_def.concl, "n8_def")?;
    let (_, u8_lhs, _) = dest_eq_res(tp, u8_eq.concl, "u8_eq")?;
    // Support either `C_N8` or unary `8` in `mem_store64_load64_disjoint`
    let eight_eq = {
        let (f_le, _) = dest_app_res(tp, lhs_disj, "nonoverlap lhs_le")?;
        let (_, sum_lhs) = dest_app_res(tp, f_le, "nonoverlap sum_lhs")?;
        let (_, eight_tm) = dest_app_res(tp, sum_lhs, "nonoverlap eight_tm")?;
        if eight_tm == u8_lhs {
            u8_eq
        } else if n8_rhs == u8_lhs {
            tp.trans(n8_def, u8_eq)
        } else {
            u8_eq
        }
    };
    let disj = if a2.saturating_add(8) <= a1 {
        let r_a2 = tp.refl(a2_tm);
        let s1 = tp.app2_eq(add_c, r_a2, eight_eq);
        let s2 = prove_cf_add(tp, prov, num, a2, 8);
        let sum_eq = tp.trans(s1, s2);
        let le_n = prove_cf_le(tp, prov, num, a2 + 8, a1)?;
        let r_a1 = tp.refl(a1_tm);
        let rw = tp.app2_eq(le_c, sum_eq, r_a1);
        let h_lhs = tp.eq_mp_rev(rw, le_n);
        tp.or_intro_l(l, h_lhs, rhs_disj)
    } else if a1.saturating_add(8) <= a2 {
        let r_a1 = tp.refl(a1_tm);
        let s1 = tp.app2_eq(add_c, r_a1, eight_eq);
        let s2 = prove_cf_add(tp, prov, num, a1, 8);
        let sum_eq = tp.trans(s1, s2);
        let le_n = prove_cf_le(tp, prov, num, a1 + 8, a2)?;
        let r_a2 = tp.refl(a2_tm);
        let rw = tp.app2_eq(le_c, sum_eq, r_a2);
        let h_rhs = tp.eq_mp_rev(rw, le_n);
        tp.or_intro_r(l, lhs_disj, h_rhs)
    } else {
        return Err(format!(
            "prove_mem_store64_load64_nonoverlap: slots {a1} and {a2} overlap"
        ));
    };
    Ok(tp.mp(l, inst, disj))
}

/// Proves `⊢ C_REP_BV64 (C_BV64_OF_NAT (num k)) = num k` for any `u64` constant `k`.
pub fn prove_bv64_of_num_id(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    k: u64,
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let num = &bundle.num;
    let nat = ty_nat(tp.arena_mut());
    let k_tm = mk_cf_num(tp.arena_mut(), k);
    let max_tm = mk_cf_num(tp.arena_mut(), u64::MAX);
    let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
    let p64_eq = ref_core(core, tp, num.pow2_64_eq_num)?;
    let le_max = prove_cf_le(tp, prov, num, k, u64::MAX)?;
    let lsi = ref_core(core, tp, prov.nat_lt_suc_iff)?;
    let lsi_i = tp.inst_term(lsi, vec![(0, nat, k_tm), (1, nat, max_tm)]);
    let lt_smax = tp.eq_mp_rev(lsi_i, le_max);
    let suc_max = prove_cf_suc(tp, prov, num, u64::MAX);
    let r_k1 = tp.refl(k_tm);
    let rw1 = tp.app2_eq(lt_c, r_k1, suc_max);
    let lt_p64_num = tp.eq_mp(rw1, lt_smax);
    let r_k2 = tp.refl(k_tm);
    let rw2 = tp.app2_eq(lt_c, r_k2, p64_eq);
    let lt_p64 = tp.eq_mp_rev(rw2, lt_p64_num);
    let br = ref_core(core, tp, bundle.vm.bv64_rep_of_nat_lt)?;
    let br_i = tp.inst_term(br, vec![(0, nat, k_tm)]);
    Ok(tp.mp(l, br_i, lt_p64))
}

// ============================================================================
// 2. 1-Call Fixed Byte-Slice Verifier (`emit_check_bytes_exact_chunked`)
// ============================================================================

/// Descriptor returned by [`emit_check_bytes_exact_chunked`] for automated
/// chunked `C_CF_SAFE` proof synthesis via [`ProofSynth::prove_bytes_eq_chunked`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckBytesSpec {
    pub base_off: u64,
    pub expected: Vec<u8>,
    pub base_var: VarId,
    pub tmp_val: VarId,
    pub tmp_cmp: VarId,
    pub on_fail: ReturnCode,
}

/// Emits compact `CheckIR` verifying `mem[base_off .. base_off + expected.len()] == expected`
/// using `LOAD64` + `MOVZ/MOVK` + `EQ` + `Guard(on_fail)` (and tail `LOAD8` for `len % 8`)
/// in 248-byte address windows.
pub fn emit_check_bytes_exact_chunked(
    b: &mut IrBuilder,
    base_var: VarId,
    base_off: u64,
    expected: &[u8],
    tmp_val: VarId,
    tmp_cmp: VarId,
    on_fail: ReturnCode,
) -> CheckBytesSpec {
    let mut pos = 0usize;
    while pos < expected.len() {
        let win_start = pos;
        let win_end = expected.len().min(win_start + 248);
        b.let_const(base_var, base_off + win_start as u64);
        while pos + 8 <= win_end {
            let off = (pos - win_start) as u8;
            let chunk = u64::from_le_bytes([
                expected[pos],
                expected[pos + 1],
                expected[pos + 2],
                expected[pos + 3],
                expected[pos + 4],
                expected[pos + 5],
                expected[pos + 6],
                expected[pos + 7],
            ]);
            b.load(tmp_val, MemWidth::U64, base_var, off);
            b.binop(tmp_cmp, BinOpKind::Eq, tmp_val, chunk);
            b.guard(tmp_cmp, on_fail);
            pos += 8;
        }
        while pos < win_end {
            let off = (pos - win_start) as u8;
            let byte_v = u64::from(expected[pos]);
            b.load(tmp_val, MemWidth::U8, base_var, off);
            b.binop(tmp_cmp, BinOpKind::Eq, tmp_val, byte_v);
            b.guard(tmp_cmp, on_fail);
            pos += 1;
        }
    }
    CheckBytesSpec {
        base_off,
        expected: expected.to_vec(),
        base_var,
        tmp_val,
        tmp_cmp,
        on_fail,
    }
}

/// Output of [`ProofSynth::prove_bytes_eq_chunked`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ChunkedBytesProof {
    /// Admitted `0x07` theorem hash for each `<= chunk_size`-instruction chunk.
    pub chunk_thms: Vec<Hash>,
    /// Combined `0x07` theorem hash:
    /// `⊢ (BytesEqAll(mem0) ==> C_CF_SAFE P end_pc (InvMemRo mem0 ro0) G)
    ///     ==> C_CF_SAFE P start_pc (InvMemRo mem0 ro0) G`
    /// where `mem0` is fvar 0, `ro0` is fvar 1, `G` is fvar 2.
    pub combined_thm: Hash,
    /// Number of byte equalities proved (`expected.len()`).
    pub byte_count: usize,
}

// ============================================================================
// 3. Automated Compositional `C_CF_SAFE` Synthesizer (`ProofSynth`)
// ============================================================================

/// Builds the canonical memory+ro pinning invariant:
/// `\regs mem ro. mem = mem0 /\ ro = ro0` (using fvars 30, 31, 32).
pub fn mk_inv_mem_ro(a: &mut HolArena, mem0: TermId, ro0: TermId) -> TermId {
    let nat = ty_nat(a);
    let bv = ty_bv64(a);
    let byte = ty_byte(a);
    let regs_ty = a.ty_fun(nat, bv);
    let mem_ty = a.ty_fun(nat, byte);
    let vmem = a.mk_fvar(31, mem_ty);
    let vro = a.mk_fvar(32, nat);
    let eq_m = a.mk_eq_typed(mem_ty, vmem, mem0);
    let eq_r = a.mk_eq_typed(nat, vro, ro0);
    let body = mk_c_and(a, eq_m, eq_r);
    mk_lam_many(a, &[(30, regs_ty), (31, mem_ty), (32, nat)], body)
}

/// Builds the right-associated conjunction of exact byte equalities:
/// `mem0 (num (base_off + 0)) = byte_lit(expected[0]) /\ ...`
pub fn mk_bytes_eq_conj(a: &mut HolArena, mem0: TermId, base_off: u64, expected: &[u8]) -> TermId {
    if expected.is_empty() {
        return mk_c_true(a);
    }
    let byte = ty_byte(a);
    let mut acc = {
        let last = expected.len() - 1;
        let idx = mk_cf_num(a, base_off + last as u64);
        let lhs = a.mk_app(mem0, idx);
        let rhs = mk_byte_lit(a, expected[last]);
        a.mk_eq_typed(byte, lhs, rhs)
    };
    for i in (0..expected.len() - 1).rev() {
        let idx = mk_cf_num(a, base_off + i as u64);
        let lhs = a.mk_app(mem0, idx);
        let rhs = mk_byte_lit(a, expected[i]);
        let eq_i = a.mk_eq_typed(byte, lhs, rhs);
        acc = mk_c_and(a, eq_i, acc);
    }
    acc
}

/// Automated compositional `C_CF_SAFE` Hoare proof synthesizer with automatic
/// `RefThm` chunking (`<= MAX_CHUNK_SIZE` instrs per `.holb`).
#[derive(Debug, Clone)]
pub struct ProofSynth {
    pub prog_code: Vec<u8>,
    pub chunk_size: usize,
    sink_cache: HashMap<(usize, bool), Hash>,
}

impl ProofSynth {
    /// Creates a new `ProofSynth` for `prog_code` with configurable chunk size
    /// (clamped to `1..=MAX_CHUNK_SIZE`, default [`DEFAULT_CHUNK_SIZE`]).
    pub fn new(prog_code: Vec<u8>, chunk_size: usize) -> Self {
        let cs = chunk_size.clamp(1, MAX_CHUNK_SIZE);
        Self {
            prog_code,
            chunk_size: cs,
            sink_cache: HashMap::new(),
        }
    }

    /// Creates a `ProofSynth` directly from a [`CompiledChecker`] with [`DEFAULT_CHUNK_SIZE`].
    pub fn from_compiled(compiled: &CompiledChecker) -> Self {
        Self::new(compiled.code.clone(), DEFAULT_CHUNK_SIZE)
    }

    /// Admits (or retrieves cached) polymorphic sink theorem:
    /// `⊢ C_CF_SAFE P pc_sink (\_ _ _. TRUE) vg` where `vg = fvar(2, bool)`.
    pub fn ensure_sink_safe(
        &mut self,
        core: &mut Core,
        bundle: &CheckerForgeBundle,
        pc_sink: usize,
        is_fallback: bool,
    ) -> Result<Hash, String> {
        if let Some(&h) = self.sink_cache.get(&(pc_sink, is_fallback)) {
            return Ok(h);
        }
        let label = format!(
            "cf_synth_sink_{}_{pc_sink}",
            if is_fallback { "fb" } else { "rej" }
        );
        let h = prove_safe_nonaccept_sink(
            core,
            &bundle.chkvm,
            &bundle.num,
            &bundle.vm,
            &bundle.steps,
            &self.prog_code,
            pc_sink,
            is_fallback,
            |a| {
                let b = a.ty_bool();
                a.mk_fvar(2, b)
            },
            &label,
        )?;
        self.sink_cache.insert((pc_sink, is_fallback), h);
        Ok(h)
    }

    /// Steps backward across a single `JZ` guard at `pc` where the zero branch jumps
    /// to `fail_pc` (`HALT 0` Reject or `HALT 2` Fallback), using `prove_safe_nonaccept_sink`
    /// + `prove_safe_step_jz`!
    #[allow(clippy::too_many_arguments)]
    pub fn step_guard_jz(
        &mut self,
        core: &mut Core,
        tp: &mut TheoryProof<'_>,
        bundle: &CheckerForgeBundle,
        prog: &ProgTreeNode,
        len_cache: &mut HashMap<TermId, Step>,
        pc: usize,
        fail_pc: usize,
        is_fallback: bool,
        inv_pre: TermId,
        inv_survive: TermId,
        goal_tm: TermId,
        h_survive_safe: Step,
        h_prove_survive: impl FnOnce(
            &mut TheoryProof<'_>,
            TermId,
            TermId,
            TermId,
            Step,
            Step,
        ) -> Result<Step, String>,
    ) -> Result<Step, String> {
        let prov = &bundle.chkvm.prov_holw;
        let l = &prov.nat_list.logic;
        let b = tp.arena().ty_bool();
        let nat = ty_nat(tp.arena_mut());
        let bv = ty_bv64(tp.arena_mut());
        let byte = ty_byte(tp.arena_mut());
        let regs_ty = tp.arena_mut().ty_fun(nat, bv);
        let mem_ty = tp.arena_mut().ty_fun(nat, byte);
        let vregs = tp.arena_mut().mk_fvar(30, regs_ty);
        let vmem = tp.arena_mut().mk_fvar(31, mem_ty);
        let vro = tp.arena_mut().mk_fvar(32, nat);

        let sink_h = self.ensure_sink_safe(core, bundle, fail_pc, is_fallback)?;
        let sink_raw = ref_core(core, tp, sink_h)?;
        let h_fail_safe = tp.inst_term(sink_raw, vec![(2, b, goal_tm)]);

        let step_eq = prove_vm_step_at_pc_norm(
            core,
            tp,
            &bundle.chkvm,
            &bundle.num,
            &bundle.steps,
            prog,
            len_cache,
            pc,
            vregs,
            vmem,
            vro,
            &[],
        )?;
        let off = pc * 4;
        let cond_reg = self
            .prog_code
            .get(off + 1)
            .copied()
            .ok_or_else(|| format!("step_guard_jz: pc {pc} out of bounds"))?;
        let nz = mk_nat_zero(tp.arena_mut());
        let rn = mk_cf_num(tp.arena_mut(), u64::from(cond_reg));
        let r_val = tp.arena_mut().mk_app(vregs, rn);
        let r_nat = mk_nat_of_bv64(tp.arena_mut(), r_val);
        let cond_body = tp.arena_mut().mk_eq_typed(nat, r_nat, nz);
        let cond_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], cond_body);
        let ct = mk_c_true(tp.arena_mut());
        let inv_true = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], ct);

        let inv_app = mk_app3(tp.arena_mut(), inv_pre, vregs, vmem, vro);
        let h_step = {
            let (_, _, srhs) = dest_eq_res(tp, step_eq.concl, "jz srhs")?;
            let bt_c = tp.beta_n(cond_tm, &[vregs, vmem, vro]);
            let c_sym = tp.sym(bt_c);
            let rw = rewrite_subterms(tp, srhs, &[(cond_body, c_sym)])?;
            let step_l = tp.trans(step_eq, rw);
            let imp = tp.disch(l, inv_app, step_l);
            tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], imp)
        };
        let cond_app = mk_app3(tp.arena_mut(), cond_tm, vregs, vmem, vro);
        let h_pt = {
            let tr = tp.truth(l);
            let bt = tp.beta_n(inv_true, &[vregs, vmem, vro]);
            let t_app = tp.eq_mp_rev(bt, tr);
            let i2 = tp.disch(l, cond_app, t_app);
            let i1 = tp.disch(l, inv_app, i2);
            tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], i1)
        };
        let not_cond_app = mk_c_not(tp.arena_mut(), cond_app);
        let h_pf = {
            let a_inv = tp.assume(inv_app);
            let a_nc = tp.assume(not_cond_app);
            let bt_c = tp.beta_n(cond_tm, &[vregs, vmem, vro]);
            let not_c = tp.arena_mut().mk_const0(C_NOT);
            let rw_nc = tp.app_eq(not_c, bt_c);
            let a_nz = tp.eq_mp(rw_nc, a_nc);
            let p_surv = h_prove_survive(tp, vregs, vmem, vro, a_inv, a_nz)?;
            let i2 = tp.disch(l, not_cond_app, p_surv);
            let i1 = tp.disch(l, inv_app, i2);
            tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], i1)
        };
        let pc_tm = mk_cf_num(tp.arena_mut(), pc as u64);
        let pct_tm = mk_cf_num(tp.arena_mut(), fail_pc as u64);
        let pcf_tm = mk_cf_num(tp.arena_mut(), (pc + 1) as u64);
        prove_safe_jz_step(
            core,
            tp,
            bundle,
            prog.term(),
            None,
            pc_tm,
            pct_tm,
            pcf_tm,
            inv_pre,
            inv_true,
            inv_survive,
            cond_tm,
            goal_tm,
            h_step,
            h_pt,
            h_pf,
            h_fail_safe,
            h_survive_safe,
        )
    }

    /// Steps backward across a straight-line range `[start_pc .. end_pc)` of non-branching
    /// `StepCont` instructions (`CONST`/`MOV`/`ALU`/`LOAD`/`STORE`/`JMP`), automatically
    /// chunking into intermediate `RefThm` theorems every `self.chunk_size` instructions
    /// so no single `.holb` ever approaches `MAX_PROOF_OPS = 262,144`!
    #[allow(clippy::too_many_arguments)]
    pub fn step_straight_line_block(
        &self,
        core: &mut Core,
        bundle: &CheckerForgeBundle,
        start_pc: usize,
        end_pc: usize,
        post_safe_thm: Hash,
        build_inv_at: impl Fn(&mut TheoryArena, usize) -> TermId,
        build_goal: impl Fn(&mut TheoryArena) -> TermId,
        prove_extra_hyps: impl Fn(
            &Core,
            &mut TheoryProof<'_>,
            usize,
            TermId,
            TermId,
            TermId,
            Step,
        ) -> Result<Vec<Step>, String>,
        prove_post_at: impl Fn(
            &Core,
            &mut TheoryProof<'_>,
            usize,
            TermId,
            TermId,
            TermId,
            TermId,
            TermId,
            Step,
        ) -> Result<Step, String>,
        label_prefix: &str,
    ) -> Result<(Hash, Vec<Hash>), String> {
        if start_pc >= end_pc {
            return Ok((post_safe_thm, Vec::new()));
        }
        let prov = &bundle.chkvm.prov_holw;
        let l = &prov.nat_list.logic;
        let mut cur_safe_h = post_safe_thm;
        let mut chunk_hashes = Vec::new();

        let mut chunk_end = end_pc;
        let mut chunk_idx = 0usize;
        while chunk_end > start_pc {
            let chunk_start = chunk_end.saturating_sub(self.chunk_size).max(start_pc);
            let mut a = TheoryArena::new();
            register_cf_vm_sigs(&mut a);
            let nat = ty_nat(&mut a);
            let bv = ty_bv64(&mut a);
            let byte = ty_byte(&mut a);
            let regs_ty = a.ty_fun(nat, bv);
            let mem_ty = a.ty_fun(nat, byte);
            let vregs = a.mk_fvar(30, regs_ty);
            let vmem = a.mk_fvar(31, mem_ty);
            let vro = a.mk_fvar(32, nat);
            let prog = ProgTreeNode::build(&mut a, &self.prog_code)?;
            let goal_tm = build_goal(&mut a);

            let mut invs: Vec<TermId> = Vec::with_capacity(chunk_end - chunk_start + 1);
            for pc in chunk_start..=chunk_end {
                invs.push(build_inv_at(&mut a, pc));
            }

            let mut tp = TheoryProof::new(&mut a);
            let mut len_cache = HashMap::new();
            let mut cur_safe = ref_core(core, &mut tp, cur_safe_h)?;

            for pc in (chunk_start..chunk_end).rev() {
                let inv_pre = invs[pc - chunk_start];
                let inv_post = invs[pc + 1 - chunk_start];
                let inv_pre_app = mk_app3(tp.arena_mut(), inv_pre, vregs, vmem, vro);
                let a_inv = tp.assume(inv_pre_app);
                let extra = prove_extra_hyps(core, &mut tp, pc, vregs, vmem, vro, a_inv)?;
                let step_eq = prove_vm_step_at_pc_norm(
                    core,
                    &mut tp,
                    &bundle.chkvm,
                    &bundle.num,
                    &bundle.steps,
                    &prog,
                    &mut len_cache,
                    pc,
                    vregs,
                    vmem,
                    vro,
                    &extra,
                )?;
                let (_, _, step_rhs) = dest_eq_res(&tp, step_eq.concl, "sl step_rhs")?;
                let (_, st_tm) = dest_app_res(&tp, step_rhs, "sl step_cont")?;
                let (nr_body, pc2_tm, nm_body, _) = dest_vm_state_fields(&tp, st_tm, "sl st")?;

                let nr_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nr_body);
                let nm_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nm_body);
                let nr_bt = tp.beta_n(nr_tm, &[vregs, vmem, vro]);
                let nm_bt = tp.beta_n(nm_tm, &[vregs, vmem, vro]);
                let nr_sym = tp.sym(nr_bt);
                let nm_sym = tp.sym(nm_bt);
                let step_rw = rewrite_subterms(&mut tp, step_rhs, &[(nr_body, nr_sym), (nm_body, nm_sym)])?;
                let step_eq_l = tp.trans(step_eq, step_rw);

                let h_step = {
                    let imp = tp.disch(l, inv_pre_app, step_eq_l);
                    tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], imp)
                };
                let p_post_raw = prove_post_at(
                    core,
                    &mut tp,
                    pc,
                    vregs,
                    vmem,
                    vro,
                    nr_body,
                    nm_body,
                    a_inv,
                )?;
                let post_rw = {
                    let s1 = tp.app_eq(inv_post, nr_sym);
                    let s2 = tp.mk_comb(s1, nm_sym);
                    let r_ro = tp.refl(vro);
                    tp.mk_comb(s2, r_ro)
                };
                let p_post = tp.eq_mp(post_rw, p_post_raw);
                let h_post = {
                    let imp = tp.disch(l, inv_pre_app, p_post);
                    tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], imp)
                };
                let pc_tm = mk_cf_num(tp.arena_mut(), pc as u64);
                cur_safe = prove_safe_step_cont(
                    core,
                    &mut tp,
                    bundle,
                    prog.term(),
                    None,
                    pc_tm,
                    pc2_tm,
                    inv_pre,
                    inv_post,
                    goal_tm,
                    nr_tm,
                    nm_tm,
                    h_step,
                    h_post,
                    cur_safe,
                )?;
            }

            let lbl = format!("{label_prefix}_chunk_{chunk_idx}");
            cur_safe_h = admit_tp(core, &tp, &lbl)?;
            chunk_hashes.push(cur_safe_h);
            chunk_end = chunk_start;
            chunk_idx += 1;
        }
        Ok((cur_safe_h, chunk_hashes))
    }

    /// Composes a chain of admitted chunk theorems of the form
    /// `⊢ (P_k ==> C_CF_SAFE P pc_{k+1} Inv G) ==> C_CF_SAFE P pc_k Inv G`
    /// into a single `0x07` theorem via `RefThm`.
    pub fn chunk_safe_chain(
        core: &mut Core,
        bundle: &CheckerForgeBundle,
        chunk_thms: &[Hash],
        label: &str,
    ) -> Result<Hash, String> {
        if chunk_thms.is_empty() {
            return Err("chunk_safe_chain: empty chunk list".to_string());
        }
        if chunk_thms.len() == 1 {
            return Ok(chunk_thms[0]);
        }
        let l = &bundle.chkvm.prov_holw.nat_list.logic;
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let mut tp = TheoryProof::new(&mut a);

        let mut refs: Vec<Step> = Vec::with_capacity(chunk_thms.len());
        let mut preds: Vec<TermId> = Vec::with_capacity(chunk_thms.len());
        let mut final_safe_tm = None;
        for (i, &h) in chunk_thms.iter().enumerate() {
            let st = ref_core(core, &mut tp, h)?;
            let (imp_f, _) = dest_app_res(&tp, st.concl, "chain outer imp")?;
            let (_, inner_imp) = dest_app_res(&tp, imp_f, "chain inner imp")?;
            let (in_f, safe_next) = dest_app_res(&tp, inner_imp, "chain next")?;
            let (_, pred_k) = dest_app_res(&tp, in_f, "chain pred")?;
            preds.push(pred_k);
            if i + 1 == chunk_thms.len() {
                final_safe_tm = Some(safe_next);
            }
            refs.push(st);
        }
        let Some(final_safe) = final_safe_tm else {
            return Err("chunk_safe_chain: missing final safe".to_string());
        };

        let mut all_conj = preds[preds.len() - 1];
        for &p in preds[..preds.len() - 1].iter().rev() {
            all_conj = mk_c_and(tp.arena_mut(), p, all_conj);
        }
        let hyp_final = mk_c_imp(tp.arena_mut(), all_conj, final_safe);

        let a_hyp = tp.assume(hyp_final);
        let a_preds: Vec<Step> = preds.iter().map(|&p| tp.assume(p)).collect();
        let mut conj_step = a_preds[a_preds.len() - 1];
        for &ap in a_preds[..a_preds.len() - 1].iter().rev() {
            conj_step = tp.conj(l, ap, conj_step);
        }
        let mut cur_safe = tp.mp(l, a_hyp, conj_step);
        for k in (0..refs.len()).rev() {
            let d = tp.disch(l, preds[k], cur_safe);
            cur_safe = tp.mp(l, refs[k], d);
        }
        let _ = tp.disch(l, hyp_final, cur_safe);
        admit_tp(core, &tp, label)
    }

    /// 1-call chunked `C_CF_SAFE` proof synthesizer for [`emit_check_bytes_exact_chunked`]!
    #[allow(clippy::too_many_arguments)]
    pub fn prove_bytes_eq_chunked(
        &mut self,
        core: &mut Core,
        bundle: &CheckerForgeBundle,
        ram: &CfRamTheorems,
        compiled: &CompiledChecker,
        spec: &CheckBytesSpec,
        start_pc: usize,
        label_prefix: &str,
    ) -> Result<(ChunkedBytesProof, usize), String> {
        let base_reg = compiled
            .reg_of(spec.base_var)
            .ok_or_else(|| "prove_bytes_eq_chunked: missing base_var reg".to_string())?;
        let tmp_val_reg = compiled
            .reg_of(spec.tmp_val)
            .ok_or_else(|| "prove_bytes_eq_chunked: missing tmp_val reg".to_string())?;
        let tmp_cmp_reg = compiled
            .reg_of(spec.tmp_cmp)
            .ok_or_else(|| "prove_bytes_eq_chunked: missing tmp_cmp reg".to_string())?;
        let is_fallback = spec.on_fail == ReturnCode::Fallback;
        let fail_pc = usize::from(
            if is_fallback {
                compiled.pc_fallback
            } else {
                compiled.pc_reject
            }
            .ok_or_else(|| "prove_bytes_eq_chunked: missing fail sink pc".to_string())?,
        );

        let sink_h = self.ensure_sink_safe(core, bundle, fail_pc, is_fallback)?;

        #[derive(Clone)]
        struct CheckItem {
            abs_off: u64,
            rel_off: u8,
            is_u64: bool,
            bytes: Vec<u8>,
            load_pc: usize,
            const_pcs: Vec<usize>,
            eq_pc: usize,
            jz_pc: usize,
            end_pc: usize,
        }
        #[derive(Clone)]
        struct WindowBlock {
            win_base: u64,
            base_const_pcs: Vec<usize>,
            items: Vec<CheckItem>,
        }

        let mut pc = start_pc;
        let mut windows = Vec::new();
        let mut pos = 0usize;
        while pos < spec.expected.len() {
            let win_start = pos;
            let win_end = spec.expected.len().min(win_start + 248);
            let win_base = spec.base_off + win_start as u64;
            let mut base_const_pcs = Vec::new();
            while let Some(w) = compiled.instr_at(pc) {
                if w[0] == OP_CONST && (w[1] & 0x0f) == base_reg {
                    base_const_pcs.push(pc);
                    pc += 1;
                } else {
                    break;
                }
            }
            if base_const_pcs.is_empty() {
                return Err(format!(
                    "prove_bytes_eq_chunked: expected CONST for base_reg at pc {pc}"
                ));
            }
            let mut items = Vec::new();
            while pos + 8 <= win_end {
                let rel_off = (pos - win_start) as u8;
                let load_pc = pc;
                let w_load = compiled
                    .instr_at(load_pc)
                    .ok_or_else(|| format!("missing LOAD64 at pc {load_pc}"))?;
                if w_load[0] != OP_LOAD64 || w_load[1] != tmp_val_reg || w_load[2] != base_reg || w_load[3] != rel_off {
                    return Err(format!("unexpected instr at pc {load_pc}: expected LOAD64"));
                }
                pc += 1;
                let mut const_pcs = Vec::new();
                while let Some(w) = compiled.instr_at(pc) {
                    if w[0] == OP_CONST {
                        const_pcs.push(pc);
                        pc += 1;
                    } else {
                        break;
                    }
                }
                let eq_pc = pc;
                let w_eq = compiled
                    .instr_at(eq_pc)
                    .ok_or_else(|| format!("missing EQ at pc {eq_pc}"))?;
                if w_eq[0] != OP_EQ || w_eq[1] != tmp_cmp_reg {
                    return Err(format!("unexpected instr at pc {eq_pc}: expected EQ"));
                }
                pc += 1;
                let jz_pc = pc;
                let w_jz = compiled
                    .instr_at(jz_pc)
                    .ok_or_else(|| format!("missing JZ at pc {jz_pc}"))?;
                if w_jz[0] != OP_JZ || w_jz[1] != tmp_cmp_reg {
                    return Err(format!("unexpected instr at pc {jz_pc}: expected JZ"));
                }
                pc += 1;
                items.push(CheckItem {
                    abs_off: spec.base_off + pos as u64,
                    rel_off,
                    is_u64: true,
                    bytes: spec.expected[pos..pos + 8].to_vec(),
                    load_pc,
                    const_pcs,
                    eq_pc,
                    jz_pc,
                    end_pc: pc,
                });
                pos += 8;
            }
            while pos < win_end {
                let rel_off = (pos - win_start) as u8;
                let load_pc = pc;
                let w_load = compiled
                    .instr_at(load_pc)
                    .ok_or_else(|| format!("missing LOAD8 at pc {load_pc}"))?;
                if w_load[0] != OP_LOAD8 || w_load[1] != tmp_val_reg || w_load[2] != base_reg || w_load[3] != rel_off {
                    return Err(format!("unexpected instr at pc {load_pc}: expected LOAD8"));
                }
                pc += 1;
                let mut const_pcs = Vec::new();
                while let Some(w) = compiled.instr_at(pc) {
                    if w[0] == OP_CONST {
                        const_pcs.push(pc);
                        pc += 1;
                    } else {
                        break;
                    }
                }
                let eq_pc = pc;
                let w_eq = compiled
                    .instr_at(eq_pc)
                    .ok_or_else(|| format!("missing EQ at pc {eq_pc}"))?;
                if w_eq[0] != OP_EQ || w_eq[1] != tmp_cmp_reg {
                    return Err(format!("unexpected instr at pc {eq_pc}: expected EQ"));
                }
                pc += 1;
                let jz_pc = pc;
                let w_jz = compiled
                    .instr_at(jz_pc)
                    .ok_or_else(|| format!("missing JZ at pc {jz_pc}"))?;
                if w_jz[0] != OP_JZ || w_jz[1] != tmp_cmp_reg {
                    return Err(format!("unexpected instr at pc {jz_pc}: expected JZ"));
                }
                pc += 1;
                items.push(CheckItem {
                    abs_off: spec.base_off + pos as u64,
                    rel_off,
                    is_u64: false,
                    bytes: vec![spec.expected[pos]],
                    load_pc,
                    const_pcs,
                    eq_pc,
                    jz_pc,
                    end_pc: pc,
                });
                pos += 1;
            }
            windows.push(WindowBlock {
                win_base,
                base_const_pcs,
                items,
            });
        }
        let final_end_pc = pc;

        let prov = &bundle.chkvm.prov_holw;
        let l = &prov.nat_list.logic;
        let vm = &bundle.vm;

        let mut all_chunk_thms: Vec<Hash> = Vec::new();
        let mut window_thms: Vec<Hash> = Vec::new();

        for (w_idx, win) in windows.iter().enumerate() {
            let mut groups: Vec<(usize, usize)> = Vec::new();
            let mut g_start = 0usize;
            while g_start < win.items.len() {
                let mut g_end = g_start + 1;
                let base_pc0 = win.items[g_start].load_pc;
                while g_end < win.items.len()
                    && (win.items[g_end].end_pc - base_pc0) <= self.chunk_size
                {
                    g_end += 1;
                }
                groups.push((g_start, g_end));
                g_start = g_end;
            }

            let mut group_thms: Vec<Hash> = Vec::with_capacity(groups.len());
            for (g_idx, &(gs, ge)) in groups.iter().enumerate() {
                let mut a = TheoryArena::new();
                register_cf_vm_sigs(&mut a);
                let b = a.ty_bool();
                let nat = ty_nat(&mut a);
                let bv = ty_bv64(&mut a);
                let byte = ty_byte(&mut a);
                let regs_ty = a.ty_fun(nat, bv);
                let mem_ty = a.ty_fun(nat, byte);
                let vmem0 = a.mk_fvar(0, mem_ty);
                let vro0 = a.mk_fvar(1, nat);
                let vg = a.mk_fvar(2, b);
                let vregs = a.mk_fvar(30, regs_ty);
                let vmem = a.mk_fvar(31, mem_ty);
                let vro = a.mk_fvar(32, nat);
                let prog = ProgTreeNode::build(&mut a, &self.prog_code)?;

                let rn_base = mk_cf_num(&mut a, u64::from(base_reg));
                let wb_tm = mk_cf_num(&mut a, win.win_base);
                let wb_bv = mk_bv64_of_nat(&mut a, wb_tm);
                let inv_base = {
                    let eq_m = a.mk_eq_typed(mem_ty, vmem, vmem0);
                    let eq_r = a.mk_eq_typed(nat, vro, vro0);
                    let rb = a.mk_app(vregs, rn_base);
                    let eq_b = a.mk_eq_typed(bv, rb, wb_bv);
                    let c2 = mk_c_and(&mut a, eq_r, eq_b);
                    let body = mk_c_and(&mut a, eq_m, c2);
                    mk_lam_many(&mut a, &[(30, regs_ty), (31, mem_ty), (32, nat)], body)
                };
                let inv_mem_ro = mk_inv_mem_ro(&mut a, vmem0, vro0);
                let is_last_group = g_idx + 1 == groups.len();
                let post_inv = if is_last_group { inv_mem_ro } else { inv_base };

                let mut group_bytes = Vec::new();
                for it in &win.items[gs..ge] {
                    group_bytes.extend_from_slice(&it.bytes);
                }
                let group_base_off = win.items[gs].abs_off;
                let group_conj = mk_bytes_eq_conj(&mut a, vmem0, group_base_off, &group_bytes);
                let g_end_pc = win.items[ge - 1].end_pc;
                let g_end_pc_tm = mk_cf_num(&mut a, g_end_pc as u64);
                let safe_end = mk_cf_safe(&mut a, prog.term(), g_end_pc_tm, post_inv, vg);
                let hyp_group = mk_c_imp(&mut a, group_conj, safe_end);

                let mut tp = TheoryProof::new(&mut a);
                let mut len_cache = HashMap::new();
                let sink_raw = ref_core(core, &mut tp, sink_h)?;
                let h_fail_safe = tp.inst_term(sink_raw, vec![(2, b, vg)]);
                let ct = mk_c_true(tp.arena_mut());
                let inv_true = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], ct);
                let wb_id = prove_bv64_of_num_id(core, &mut tp, bundle, win.win_base)?;

                let mut item_conjs: Vec<TermId> = Vec::with_capacity(ge - gs);
                for it in &win.items[gs..ge] {
                    item_conjs.push(mk_bytes_eq_conj(tp.arena_mut(), vmem0, it.abs_off, &it.bytes));
                }
                let mut all_byte_steps: Vec<Step> = Vec::new();
                for (k, &ic) in item_conjs.iter().enumerate() {
                    let a_ic = tp.assume(ic);
                    let n_b = win.items[gs + k].bytes.len();
                    let mut rem = a_ic;
                    for j in 0..n_b {
                        if j + 1 == n_b {
                            all_byte_steps.push(rem);
                        } else {
                            let bl = tp.conj_l(l, rem);
                            all_byte_steps.push(bl);
                            rem = tp.conj_r(l, rem);
                        }
                    }
                }
                let mut full_conj = all_byte_steps[all_byte_steps.len() - 1];
                for &bs in all_byte_steps[..all_byte_steps.len() - 1].iter().rev() {
                    full_conj = tp.conj(l, bs, full_conj);
                }
                let a_hg = tp.assume(hyp_group);
                let mut cur_safe = tp.mp(l, a_hg, full_conj);

                if is_last_group {
                    let sw = ref_core(core, &mut tp, vm.safe_weaken)?;
                    let prog_ty = ty_prog(tp.arena_mut());
                    let inv_ty = ty_cf_inv(tp.arena_mut());
                    let sw_i = tp.inst_term(
                        sw,
                        vec![
                            (0, prog_ty, prog.term()),
                            (1, nat, g_end_pc_tm),
                            (2, inv_ty, inv_base),
                            (3, inv_ty, inv_mem_ro),
                            (4, b, vg),
                        ],
                    );
                    let ib_app = mk_app3(tp.arena_mut(), inv_base, vregs, vmem, vro);
                    let a_ib = tp.assume(ib_app);
                    let bt_ib = tp.beta_n(inv_base, &[vregs, vmem, vro]);
                    let ib_b = tp.eq_mp(bt_ib, a_ib);
                    let em = tp.conj_l(l, ib_b);
                    let r_ib = tp.conj_r(l, ib_b);
                    let er = tp.conj_l(l, r_ib);
                    let mr = tp.conj(l, em, er);
                    let bt_mr = tp.beta_n(inv_mem_ro, &[vregs, vmem, vro]);
                    let mr_app = tp.eq_mp_rev(bt_mr, mr);
                    let d_ib = tp.disch(l, ib_app, mr_app);
                    let h_imp = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_ib);
                    cur_safe = tp.mp_many(l, sw_i, &[h_imp, cur_safe]);
                }

                for idx in (gs..ge).rev() {
                    let it = &win.items[idx];
                    let ic_tm = item_conjs[idx - gs];
                    let d_after = tp.disch(l, ic_tm, cur_safe);
                    cur_safe = prove_single_check_item(
                        core,
                        &mut tp,
                        bundle,
                        ram,
                        &prog,
                        &mut len_cache,
                        compiled,
                        vmem0,
                        vro0,
                        vg,
                        inv_base,
                        inv_true,
                        h_fail_safe,
                        fail_pc,
                        base_reg,
                        tmp_val_reg,
                        tmp_cmp_reg,
                        win.win_base,
                        wb_id,
                        it.abs_off,
                        it.rel_off,
                        it.is_u64,
                        &it.bytes,
                        it.load_pc,
                        &it.const_pcs,
                        it.eq_pc,
                        it.jz_pc,
                        it.end_pc,
                        d_after,
                    )?;
                }

                let _ = tp.disch(l, hyp_group, cur_safe);
                let g_h = admit_tp(core, &tp, &format!("{label_prefix}_w{w_idx}_g{g_idx}"))?;
                group_thms.push(g_h);
                all_chunk_thms.push(g_h);
            }

            let win_groups_h = Self::chunk_safe_chain(
                core,
                bundle,
                &group_thms,
                &format!("{label_prefix}_w{w_idx}_groups"),
            )?;

            let win_h = {
                let mut a = TheoryArena::new();
                register_cf_vm_sigs(&mut a);
                let b = a.ty_bool();
                let nat = ty_nat(&mut a);
                let byte = ty_byte(&mut a);
                let mem_ty = a.ty_fun(nat, byte);
                let vmem0 = a.mk_fvar(0, mem_ty);
                let vro0 = a.mk_fvar(1, nat);
                let vg = a.mk_fvar(2, b);
                let prog = ProgTreeNode::build(&mut a, &self.prog_code)?;
                let mut tp = TheoryProof::new(&mut a);
                let mut len_cache = HashMap::new();

                let wg_ref = ref_core(core, &mut tp, win_groups_h)?;
                let (imp_f, _) = dest_app_res(&tp, wg_ref.concl, "win wg")?;
                let (_, inner_imp) = dest_app_res(&tp, imp_f, "win inner")?;
                let a_inner = tp.assume(inner_imp);
                let cur_safe = tp.mp(l, wg_ref, a_inner);

                let inv_mem_ro = mk_inv_mem_ro(tp.arena_mut(), vmem0, vro0);
                let rn_base = mk_cf_num(tp.arena_mut(), u64::from(base_reg));
                let cur_safe = step_const_reg_backward(
                    core,
                    &mut tp,
                    bundle,
                    &prog,
                    &mut len_cache,
                    compiled,
                    vmem0,
                    vro0,
                    vg,
                    inv_mem_ro,
                    base_reg,
                    rn_base,
                    win.win_base,
                    &win.base_const_pcs,
                    cur_safe,
                )?;
                let _ = tp.disch(l, inner_imp, cur_safe);
                admit_tp(core, &tp, &format!("{label_prefix}_w{w_idx}"))?
            };
            window_thms.push(win_h);
        }

        let combined_thm = Self::chunk_safe_chain(
            core,
            bundle,
            &window_thms,
            &format!("{label_prefix}_combined"),
        )?;

        Ok((
            ChunkedBytesProof {
                chunk_thms: all_chunk_thms,
                combined_thm,
                byte_count: spec.expected.len(),
            },
            final_end_pc,
        ))
    }

    /// Ergonomic `CheckIR::While` loop synthesizer over `prove_safe_while_ind` +
    /// `safe_at_step_jz`.
    #[allow(clippy::too_many_arguments)]
    pub fn prove_while_safe(
        &self,
        core: &Core,
        tp: &mut TheoryProof<'_>,
        bundle: &CheckerForgeBundle,
        prog: &ProgTreeNode,
        len_cache: &mut HashMap<TermId, Step>,
        header_pc: usize,
        body_start_pc: usize,
        exit_pc: usize,
        cond_reg: u8,
        inv_loop: TermId,
        inv_body: TermId,
        inv_exit: TermId,
        goal_tm: TermId,
        h_exit_safe: Step,
        prove_exit: impl FnOnce(
            &mut TheoryProof<'_>,
            TermId,
            TermId,
            TermId,
            Step,
            Step,
        ) -> Result<Step, String>,
        prove_enter_body: impl FnOnce(
            &mut TheoryProof<'_>,
            TermId,
            TermId,
            TermId,
            Step,
            Step,
        ) -> Result<Step, String>,
        prove_body_safe_lt: impl FnOnce(
            &mut TheoryProof<'_>,
            &mut HashMap<TermId, Step>,
            TermId,
            Step,
        ) -> Result<Step, String>,
    ) -> Result<Step, String> {
        let prov = &bundle.chkvm.prov_holw;
        let l = &prov.nat_list.logic;
        let b = tp.arena().ty_bool();
        let nat = ty_nat(tp.arena_mut());
        let bv = ty_bv64(tp.arena_mut());
        let byte = ty_byte(tp.arena_mut());
        let prog_ty = ty_prog(tp.arena_mut());
        let inv_ty = ty_cf_inv(tp.arena_mut());
        let regs_ty = tp.arena_mut().ty_fun(nat, bv);
        let mem_ty = tp.arena_mut().ty_fun(nat, byte);
        let vf = tp.arena_mut().mk_fvar(29, nat);
        let vregs = tp.arena_mut().mk_fvar(30, regs_ty);
        let vmem = tp.arena_mut().mk_fvar(31, mem_ty);
        let vro = tp.arena_mut().mk_fvar(32, nat);

        let pc_hdr_tm = mk_cf_num(tp.arena_mut(), header_pc as u64);
        let pc_body_tm = mk_cf_num(tp.arena_mut(), body_start_pc as u64);
        let pc_exit_tm = mk_cf_num(tp.arena_mut(), exit_pc as u64);

        let ih_tm = mk_cf_safe_lt(tp.arena_mut(), prog.term(), vf, pc_hdr_tm, inv_loop, goal_tm);
        let a_ih = tp.assume(ih_tm);

        let h_exit_lt = {
            let slfs = ref_core(core, tp, bundle.vm.safe_lt_from_safe)?;
            let i = tp.inst_term(
                slfs,
                vec![
                    (0, prog_ty, prog.term()),
                    (1, nat, vf),
                    (2, nat, pc_exit_tm),
                    (3, inv_ty, inv_exit),
                    (4, b, goal_tm),
                ],
            );
            tp.mp(l, i, h_exit_safe)
        };

        let h_body_lt = prove_body_safe_lt(tp, len_cache, vf, a_ih)?;

        let step_eq = prove_vm_step_at_pc_norm(
            core,
            tp,
            &bundle.chkvm,
            &bundle.num,
            &bundle.steps,
            prog,
            len_cache,
            header_pc,
            vregs,
            vmem,
            vro,
            &[],
        )?;
        let nz = mk_nat_zero(tp.arena_mut());
        let rn = mk_cf_num(tp.arena_mut(), u64::from(cond_reg));
        let r_val = tp.arena_mut().mk_app(vregs, rn);
        let r_nat = mk_nat_of_bv64(tp.arena_mut(), r_val);
        let cond_body = tp.arena_mut().mk_eq_typed(nat, r_nat, nz);
        let cond_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], cond_body);
        let inv_app = mk_app3(tp.arena_mut(), inv_loop, vregs, vmem, vro);
        let h_step = {
            let (_, _, srhs) = dest_eq_res(tp, step_eq.concl, "while jz srhs")?;
            let bt_c = tp.beta_n(cond_tm, &[vregs, vmem, vro]);
            let c_sym = tp.sym(bt_c);
            let rw = rewrite_subterms(tp, srhs, &[(cond_body, c_sym)])?;
            let step_l = tp.trans(step_eq, rw);
            let imp = tp.disch(l, inv_app, step_l);
            tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], imp)
        };
        let cond_app = mk_app3(tp.arena_mut(), cond_tm, vregs, vmem, vro);
        let not_cond_app = mk_c_not(tp.arena_mut(), cond_app);
        let bt_c = tp.beta_n(cond_tm, &[vregs, vmem, vro]);
        let h_pt = {
            let a_inv = tp.assume(inv_app);
            let a_c = tp.assume(cond_app);
            let a_z = tp.eq_mp(bt_c, a_c);
            let p_ex = prove_exit(tp, vregs, vmem, vro, a_inv, a_z)?;
            let i2 = tp.disch(l, cond_app, p_ex);
            let i1 = tp.disch(l, inv_app, i2);
            tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], i1)
        };
        let h_pf = {
            let a_inv = tp.assume(inv_app);
            let a_nc = tp.assume(not_cond_app);
            let not_c = tp.arena_mut().mk_const0(C_NOT);
            let rw_nc = tp.app_eq(not_c, bt_c);
            let a_nz = tp.eq_mp(rw_nc, a_nc);
            let p_bd = prove_enter_body(tp, vregs, vmem, vro, a_inv, a_nz)?;
            let i2 = tp.disch(l, not_cond_app, p_bd);
            let i1 = tp.disch(l, inv_app, i2);
            tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], i1)
        };

        let saj = ref_core(core, tp, bundle.vm.safe_at_step_jz)?;
        let saj_i = tp.inst_term(
            saj,
            vec![
                (0, prog_ty, prog.term()),
                (1, nat, vf),
                (2, nat, pc_hdr_tm),
                (3, nat, pc_exit_tm),
                (4, nat, pc_body_tm),
                (5, inv_ty, inv_loop),
                (6, inv_ty, cond_tm),
                (7, inv_ty, inv_exit),
                (8, inv_ty, inv_body),
                (9, b, goal_tm),
            ],
        );
        let safe_at_hdr = tp.mp_many(l, saj_i, &[h_step, h_pt, h_pf, h_exit_lt, h_body_lt]);
        let d_ih = tp.disch(l, ih_tm, safe_at_hdr);
        let h_ind = tp.forall_intro(l, 29, nat, d_ih);
        prove_safe_while_ind(core, tp, bundle, prog.term(), pc_hdr_tm, inv_loop, goal_tm, h_ind)
    }
}

// ============================================================================
// Internal Helpers for `prove_bytes_eq_chunked`
// ============================================================================

#[allow(clippy::too_many_arguments)]
fn step_const_reg_backward(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    prog: &ProgTreeNode,
    len_cache: &mut HashMap<TermId, Step>,
    compiled: &CompiledChecker,
    _vmem0: TermId,
    _vro0: TermId,
    vg: TermId,
    inv_pre: TermId,
    target_reg: u8,
    rn_target: TermId,
    val: u64,
    const_pcs: &[usize],
    post_safe: Step,
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let num = &bundle.num;
    let vm = &bundle.vm;
    let nat = ty_nat(tp.arena_mut());
    let bv = ty_bv64(tp.arena_mut());
    let byte = ty_byte(tp.arena_mut());
    let regs_ty = tp.arena_mut().ty_fun(nat, bv);
    let mem_ty = tp.arena_mut().ty_fun(nat, byte);
    let vregs = tp.arena_mut().mk_fvar(30, regs_ty);
    let vmem = tp.arena_mut().mk_fvar(31, mem_ty);
    let vro = tp.arena_mut().mk_fvar(32, nat);

    let mut vals_after: Vec<u64> = Vec::with_capacity(const_pcs.len());
    let mut acc = 0u64;
    for &cpc in const_pcs {
        let w = compiled
            .instr_at(cpc)
            .ok_or_else(|| format!("step_const_reg_backward: missing pc {cpc}"))?;
        let lane = usize::from((w[1] >> 4) & 0x03);
        let keep = ((w[1] >> 6) & 1) != 0;
        let imm = u64::from(u16::from_le_bytes([w[2], w[3]]));
        let shift = lane * 16;
        if keep {
            acc = (acc & !(0xFFFFu64 << shift)) | (imm << shift);
        } else {
            acc = imm << shift;
        }
        vals_after.push(acc);
    }
    if acc != val {
        return Err(format!(
            "step_const_reg_backward: decoded const 0x{acc:016x} != expected 0x{val:016x}"
        ));
    }

    let mk_inv_with = |a: &mut HolArena, v: u64| -> TermId {
        let pre_app = mk_app3(a, inv_pre, vregs, vmem, vro);
        let vt = mk_cf_num(a, v);
        let vbv = mk_bv64_of_nat(a, vt);
        let rv = a.mk_app(vregs, rn_target);
        let eq = a.mk_eq_typed(bv, rv, vbv);
        let body = mk_c_and(a, pre_app, eq);
        mk_lam_many(a, &[(30, regs_ty), (31, mem_ty), (32, nat)], body)
    };

    let final_inv_with = mk_inv_with(tp.arena_mut(), val);
    let (f1, _) = dest_app_res(tp, post_safe.concl, "const post g2")?;
    let (f2, inv_actual) = dest_app_res(tp, f1, "const post inv2")?;
    let (_, pc_actual) = dest_app_res(tp, f2, "const post pc2")?;

    let mut cur_safe = if inv_actual == final_inv_with {
        post_safe
    } else {
        let b = tp.arena().ty_bool();
        let prog_ty = ty_prog(tp.arena_mut());
        let inv_ty = ty_cf_inv(tp.arena_mut());
        let sw = ref_core(core, tp, vm.safe_weaken)?;
        let sw_i = tp.inst_term(
            sw,
            vec![
                (0, prog_ty, prog.term()),
                (1, nat, pc_actual),
                (2, inv_ty, final_inv_with),
                (3, inv_ty, inv_actual),
                (4, b, vg),
            ],
        );
        let fi_app = mk_app3(tp.arena_mut(), final_inv_with, vregs, vmem, vro);
        let a_fi = tp.assume(fi_app);
        let bt_fi = tp.beta_n(final_inv_with, &[vregs, vmem, vro]);
        let fi_b = tp.eq_mp(bt_fi, a_fi);
        let pre_app = tp.conj_l(l, fi_b);
        let eq_r = tp.conj_r(l, fi_b);
        let bt_pre = tp.beta_n(inv_pre, &[vregs, vmem, vro]);
        let pre_b = tp.eq_mp(bt_pre, pre_app);
        let eq_m = tp.conj_l(l, pre_b);
        let eq_ro = tp.conj_r(l, pre_b);
        let cj2 = tp.conj(l, eq_ro, eq_r);
        let act_b = tp.conj(l, eq_m, cj2);
        let bt_act = tp.beta_n(inv_actual, &[vregs, vmem, vro]);
        let act_app = tp.eq_mp_rev(bt_act, act_b);
        let d_fi = tp.disch(l, fi_app, act_app);
        let h_imp = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_fi);
        tp.mp_many(l, sw_i, &[h_imp, post_safe])
    };

    let reg_set_eq = ref_core(core, tp, vm.reg_set_eq)?;
    let reg_set_neq = ref_core(core, tp, vm.reg_set_neq)?;
    let bv_c = tp.arena_mut().mk_const0(C_BV64_OF_NAT);
    let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
    let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
    let div_c = tp.arena_mut().mk_const0(C_NAT_DIV);
    let mod_c = tp.arena_mut().mk_const0(C_NAT_MOD);
    let rep_c = tp.arena_mut().mk_const0(C_REP_BV64);

    for i in (0..const_pcs.len()).rev() {
        let cpc = const_pcs[i];
        let w = compiled
            .instr_at(cpc)
            .ok_or_else(|| format!("missing const pc {cpc}"))?;
        let lane = usize::from((w[1] >> 4) & 0x03);
        let keep = ((w[1] >> 6) & 1) != 0;
        let imm = u64::from(u16::from_le_bytes([w[2], w[3]]));
        let prev_val = if i == 0 { 0 } else { vals_after[i - 1] };
        let next_val = vals_after[i];

        let inv_before = if i == 0 {
            inv_pre
        } else {
            mk_inv_with(tp.arena_mut(), prev_val)
        };
        let inv_after = mk_inv_with(tp.arena_mut(), next_val);

        let step_eq = prove_vm_step_at_pc_norm(
            core,
            tp,
            &bundle.chkvm,
            num,
            &bundle.steps,
            prog,
            len_cache,
            cpc,
            vregs,
            vmem,
            vro,
            &[],
        )?;
        let (_, _, step_rhs) = dest_eq_res(tp, step_eq.concl, "const step rhs")?;
        let (_, st_tm) = dest_app_res(tp, step_rhs, "const st")?;
        let (nr_body, pc2_tm, nm_body, _) = dest_vm_state_fields(tp, st_tm, "const st")?;
        let (_, new_bv_tm) = dest_app_res(tp, nr_body, "const new_bv")?;

        let nr_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nr_body);
        let nm_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nm_body);
        let nr_bt = tp.beta_n(nr_tm, &[vregs, vmem, vro]);
        let nm_bt = tp.beta_n(nm_tm, &[vregs, vmem, vro]);
        let nr_sym = tp.sym(nr_bt);
        let nm_sym = tp.sym(nm_bt);
        let step_rw = rewrite_subterms(tp, step_rhs, &[(nr_body, nr_sym), (nm_body, nm_sym)])?;
        let step_eq_l = tp.trans(step_eq, step_rw);

        let ib_app = mk_app3(tp.arena_mut(), inv_before, vregs, vmem, vro);
        let d_step = tp.disch(l, ib_app, step_eq_l);
        let h_step = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_step);

        let a_ib = tp.assume(ib_app);
        let (p_pre_old, opt_prev_eq) = if i == 0 {
            (a_ib, None)
        } else {
            let bt_ib = tp.beta_n(inv_before, &[vregs, vmem, vro]);
            let b_ib = tp.eq_mp(bt_ib, a_ib);
            let p1 = tp.conj_l(l, b_ib);
            let p2 = tp.conj_r(l, b_ib);
            (p1, Some(p2))
        };

        let p_pre_new = {
            let pre_old_bt = tp.beta_n(inv_pre, &[vregs, vmem, vro]);
            let pre_old_b = tp.eq_mp(pre_old_bt, p_pre_old);
            let pre_new_bt = tp.beta_n(inv_pre, &[nr_body, vmem, vro]);
            let (_, _, pre_old_rhs) = dest_eq_res(tp, pre_old_bt.concl, "pre_old")?;
            let (_, _, pre_new_rhs) = dest_eq_res(tp, pre_new_bt.concl, "pre_new")?;
            if pre_old_rhs == pre_new_rhs {
                tp.eq_mp_rev(pre_new_bt, pre_old_b)
            } else {
                // Handle both `inv_base` (`mem=mem0 /\ (ro=ro0 /\ regs[b]=...)`) and `inv_after_load` (`inv_base /\ regs[v]=...`)!
                let p_rw = preserve_inv_across_reg_set(
                    tp,
                    prov,
                    num,
                    reg_set_neq,
                    vregs,
                    vmem,
                    vro,
                    rn_target,
                    target_reg,
                    new_bv_tm,
                    inv_pre,
                    pre_old_b,
                )?;
                tp.eq_mp_rev(pre_new_bt, p_rw)
            }
        };

        let rse_i = tp.inst_term(
            reg_set_eq,
            vec![(0, regs_ty, vregs), (1, nat, rn_target), (2, bv, new_bv_tm)],
        );
        let new_bv_eq = if !keep {
            let m_cf = prove_cf_mul(tp, prov, num, imm, 1u64 << (16 * lane));
            tp.app_eq(bv_c, m_cf)
        } else {
            let prev_eq = opt_prev_eq
                .ok_or_else(|| format!("MOVK at pc {cpc} without prior MOVZ"))?;
            let prev_id = prove_bv64_of_num_id(core, tp, bundle, prev_val)?;
            let rep_ap = tp.app_eq(rep_c, prev_eq);
            let rep_prev_eq = tp.trans(rep_ap, prev_id);
            let (_, rep_tm, _) = dest_eq_res(tp, rep_prev_eq.concl, "movk rep")?;
            let (_, inner_nat) = dest_app_res(tp, new_bv_tm, "movk inner")?;
            let rw_prev = rewrite_subterms(tp, inner_nat, &[(rep_tm, rep_prev_eq)])?;
            let red_eq = reduce_movk_nat(
                core, tp, bundle, lane, prev_val, imm, add_c, mul_c, div_c, mod_c,
            )?;
            let inner_eq = tp.trans(rw_prev, red_eq);
            tp.app_eq(bv_c, inner_eq)
        };

        let eq_target = tp.trans(rse_i, new_bv_eq);
        let p_after_b = tp.conj(l, p_pre_new, eq_target);
        let bt_af = tp.beta_n(inv_after, &[nr_body, vmem, vro]);
        let p_after = tp.eq_mp_rev(bt_af, p_after_b);
        let post_rw = {
            let s1 = tp.app_eq(inv_after, nr_sym);
            let s2 = tp.mk_comb(s1, nm_sym);
            let r_ro = tp.refl(vro);
            tp.mk_comb(s2, r_ro)
        };
        let p_post = tp.eq_mp(post_rw, p_after);
        let d_post = tp.disch(l, ib_app, p_post);
        let h_post = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_post);
        let pc_tm = mk_cf_num(tp.arena_mut(), cpc as u64);
        cur_safe = prove_safe_step_cont(
            core,
            tp,
            bundle,
            prog.term(),
            None,
            pc_tm,
            pc2_tm,
            inv_before,
            inv_after,
            vg,
            nr_tm,
            nm_tm,
            h_step,
            h_post,
            cur_safe,
        )?;
    }
    Ok(cur_safe)
}

/// Preserves a conjunction of `mem/ro/regs[other]` facts across `REG_SET vregs rn_target new_bv_tm`!
#[allow(clippy::too_many_arguments)]
fn preserve_inv_across_reg_set(
    tp: &mut TheoryProof<'_>,
    prov: &archive_theories::prov_holw_v2::ProvHolwV2Theorems,
    num: &CfNumTheorems,
    reg_set_neq: Step,
    vregs: TermId,
    vmem: TermId,
    vro: TermId,
    rn_target: TermId,
    target_reg: u8,
    new_bv_tm: TermId,
    _inv_tm: TermId,
    fact: Step,
) -> Result<Step, String> {
    let l = &prov.nat_list.logic;
    let nat = ty_nat(tp.arena_mut());
    let bv = ty_bv64(tp.arena_mut());
    let regs_ty = tp.arena_mut().ty_fun(nat, bv);
    let mut rules: Vec<(TermId, Step)> = Vec::new();
    for cand in 0u8..16 {
        if cand == target_reg {
            continue;
        }
        let rn_c = mk_cf_num(tp.arena_mut(), u64::from(cand));
        let neq_r = prove_cf_neq(tp, prov, num, u64::from(cand), u64::from(target_reg))?;
        let rsn_i = tp.inst_term(
            reg_set_neq,
            vec![(0, regs_ty, vregs), (1, nat, rn_target), (2, bv, new_bv_tm), (3, nat, rn_c)],
        );
        let nr_eq = tp.mp(l, rsn_i, neq_r);
        let nr_eq_sym = tp.sym(nr_eq);
        let old_app = tp.arena_mut().mk_app(vregs, rn_c);
        rules.push((old_app, nr_eq_sym));
    }
    // Also handle any nested beta-unfolded `inv_base` inside `inv_after_load`:
    // `fact.concl` might be `inv_base vregs vmem vro /\ vregs rn_val = load_bv`!
    let (lhs_conj, rhs_conj) = {
        let (f, r) = dest_app_res(tp, fact.concl, "pres and r")?;
        let (_, l_t) = dest_app_res(tp, f, "pres and l")?;
        (l_t, r)
    };
    let _ = rhs_conj;
    // Check if `lhs_conj` is `inv_base vregs vmem vro` (3-arg app of a lambda)
    let is_nested_inv = match tp.arena().terms.get(lhs_conj) {
        Ok(holw_core::hol::TermKind::App(f2, a3)) if *a3 == vro => {
            matches!(tp.arena().terms.get(*f2), Ok(holw_core::hol::TermKind::App(_, a2)) if *a2 == vmem)
        }
        _ => false,
    };
    if is_nested_inv {
        let p_l = tp.conj_l(l, fact);
        let p_r = tp.conj_r(l, fact);
        let (f2, _) = dest_app_res(tp, lhs_conj, "pres n1")?;
        let (f1, _) = dest_app_res(tp, f2, "pres n2")?;
        let (inv_inner, _) = dest_app_res(tp, f1, "pres n3")?;
        let bt_old = tp.beta_n(inv_inner, &[vregs, vmem, vro]);
        let inner_b = tp.eq_mp(bt_old, p_l);
        let rw_in = rewrite_subterms(tp, inner_b.concl, &rules)?;
        let inner_new = tp.eq_mp(rw_in, inner_b);
        let nr_body = crate::vm_lemmas::mk_reg_set(tp.arena_mut(), vregs, rn_target, new_bv_tm);
        let bt_new = tp.beta_n(inv_inner, &[nr_body, vmem, vro]);
        let p_l_new = tp.eq_mp_rev(bt_new, inner_new);
        let rw_r = rewrite_subterms(tp, p_r.concl, &rules)?;
        let p_r_new = tp.eq_mp(rw_r, p_r);
        Ok(tp.conj(l, p_l_new, p_r_new))
    } else {
        let rw = rewrite_subterms(tp, fact.concl, &rules)?;
        Ok(tp.eq_mp(rw, fact))
    }
}

/// Reduces `(((prev / sp_hi) * sp_hi) + (imm * sp_num)) + (prev % sp_num) = next_val`
/// where `sp_num = num(2^(16*lane))` and `sp_hi = C_POW2_{16,32,48,64}`!
#[allow(clippy::too_many_arguments)]
fn reduce_movk_nat(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    lane: usize,
    prev: u64,
    imm: u64,
    add_c: TermId,
    mul_c: TermId,
    div_c: TermId,
    _mod_c: TermId,
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let num = &bundle.num;
    let nat = ty_nat(tp.arena_mut());
    let p_tm = mk_cf_num(tp.arena_mut(), prev);
    let r_p = tp.refl(p_tm);

    let sp_val = 1u64 << (16 * lane);
    let (_, lo_eq) = prove_cf_div_mod(tp, prov, num, prev, sp_val)?;
    let lo_val = prev % sp_val;
    let sh_eq = prove_cf_mul(tp, prov, num, imm, sp_val);
    let sh_val = imm << (16 * lane);

    let (hi_part_eq, hi_val) = if lane < 3 {
        let sp_hi_val = 1u64 << (16 * (lane + 1));
        let sp_hi_eq = match lane {
            0 => ref_core(core, tp, num.pow2_16_eq_num)?,
            1 => ref_core(core, tp, num.pow2_32_eq_num)?,
            _ => ref_core(core, tp, num.pow2_48_eq_num)?,
        };
        let (q_hi, _) = prove_cf_div_mod(tp, prov, num, prev, sp_hi_val)?;
        let hd0 = tp.app2_eq(div_c, r_p, sp_hi_eq);
        let hi_d = tp.trans(hd0, q_hi);
        let hm0 = tp.app2_eq(mul_c, hi_d, sp_hi_eq);
        let hi_q_val = prev / sp_hi_val;
        let hm_cf = prove_cf_mul(tp, prov, num, hi_q_val, sp_hi_val);
        (tp.trans(hm0, hm_cf), hi_q_val * sp_hi_val)
    } else {
        // `lane == 3`: `sp_hi = C_POW2_64`, `prev < C_POW2_64`, so `(prev / C_POW2_64) = 0`!
        let p64_tm = tp.arena_mut().mk_const0(C_POW2_64);
        let p64_eq = ref_core(core, tp, num.pow2_64_eq_num)?;
        let nz = mk_nat_zero(tp.arena_mut());
        let le_max = prove_cf_le(tp, prov, num, prev, u64::MAX)?;
        let max_tm = mk_cf_num(tp.arena_mut(), u64::MAX);
        let suc_max = crate::num_lemmas::prove_cf_suc(tp, prov, num, u64::MAX);
        let lsi = ref_core(core, tp, prov.nat_lt_suc_iff)?;
        let lsi_i = tp.inst_term(lsi, vec![(0, nat, p_tm), (1, nat, max_tm)]);
        let lt_smax = tp.eq_mp_rev(lsi_i, le_max);
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let rw1 = tp.app2_eq(lt_c, r_p, suc_max);
        let lt_p64_n = tp.eq_mp(rw1, lt_smax);
        let rw2 = tp.app2_eq(lt_c, r_p, p64_eq);
        let lt_p64 = tp.eq_mp_rev(rw2, lt_p64_n);
        let mz_r = ref_core(core, tp, prov.nat_mul_zero)?;
        let mz_i = tp.inst_term(mz_r, vec![(0, nat, p64_tm)]);
        let mzr_r = ref_core(core, tp, num.mul_zero_r)?;
        let p64_mul_z = tp.inst_term(mzr_r, vec![(0, nat, p64_tm)]);
        let az_r = ref_core(core, tp, prov.nat_add_zero)?;
        let az_i = tp.inst_term(az_r, vec![(0, nat, p_tm)]);
        let ap_add = tp.app2_eq(add_c, p64_mul_z, r_p);
        let rhs_eq = tp.trans(ap_add, az_i);

        // `~(C_POW2_64 = 0)` from `SUC max = p64_n = C_POW2_64` and `nat_suc_neq_zero`
        let p64_nz = {
            let eq0 = tp.arena_mut().mk_eq_typed(nat, p64_tm, nz);
            let a_eq0 = tp.assume(eq0);
            let p64_eq_s = tp.sym(p64_eq);
            let smax_eq_p64 = tp.trans(suc_max, p64_eq_s);
            let smax_eq_z = tp.trans(smax_eq_p64, a_eq0);
            let snz_r = ref_core(core, tp, prov.nat_list.nat_suc_neq_zero)?;
            let snz_i = tp.inst_term(snz_r, vec![(0, nat, max_tm)]);
            let fls = tp.not_elim(l, snz_i, smax_eq_z);
            tp.not_intro(l, eq0, fls)
        };
        let dm_r = ref_core(core, tp, prov.nat_div_mod)?;
        let dm_i = tp.inst_term(dm_r, vec![(0, nat, p_tm), (1, nat, p64_tm)]);
        let dm_cj = tp.mp(l, dm_i, p64_nz);
        let dm_eq = tp.conj_l(l, dm_cj);
        let dm_lt = tp.conj_r(l, dm_cj);
        let rhs_eq_s = tp.sym(rhs_eq);
        let eq_both = tp.trans(dm_eq, rhs_eq_s);

        let q1_tm = archive_theories::logic::mk_app2(tp.arena_mut(), div_c, p_tm, p64_tm);
        let r1_tm = archive_theories::logic::mk_app2(tp.arena_mut(), _mod_c, p_tm, p64_tm);
        let dmu_r = ref_core(core, tp, prov.nat_div_mod_unique)?;
        let dmu_i = tp.inst_term(
            dmu_r,
            vec![
                (0, nat, p64_tm),
                (1, nat, q1_tm),
                (2, nat, r1_tm),
                (3, nat, nz),
                (4, nat, p_tm),
            ],
        );
        let cj = tp.mp_many(l, dmu_i, &[p64_nz, dm_lt, lt_p64, eq_both]);
        let div_z = tp.conj_l(l, cj);
        let r_p64 = tp.refl(p64_tm);
        let mul_z_ap = tp.app2_eq(mul_c, div_z, r_p64);
        (tp.trans(mul_z_ap, mz_i), 0u64)
    };

    let mid_ap = tp.app2_eq(add_c, hi_part_eq, sh_eq);
    let mid_cf = prove_cf_add(tp, prov, num, hi_val, sh_val);
    let mid_eq = tp.trans(mid_ap, mid_cf);
    let mid_val = hi_val + sh_val;
    let tot_ap = tp.app2_eq(add_c, mid_eq, lo_eq);
    let tot_cf = prove_cf_add(tp, prov, num, mid_val, lo_val);
    Ok(tp.trans(tot_ap, tot_cf))
}

/// Destructures `mk_vm_state(regs, pc, mem, ro)` = `PAIR regs (PAIR pc (PAIR mem ro))`
/// into `(regs, pc, mem, ro)`.
pub fn dest_vm_state_fields(
    tp: &TheoryProof<'_>,
    st_tm: TermId,
    ctx: &str,
) -> Result<(TermId, TermId, TermId, TermId), String> {
    let (p_r, rest1) = dest_app_res(tp, st_tm, ctx)?;
    let (_, regs) = dest_app_res(tp, p_r, ctx)?;
    let (p_pc, rest2) = dest_app_res(tp, rest1, ctx)?;
    let (_, pc) = dest_app_res(tp, p_pc, ctx)?;
    let (p_m, ro) = dest_app_res(tp, rest2, ctx)?;
    let (_, mem) = dest_app_res(tp, p_m, ctx)?;
    Ok((regs, pc, mem, ro))
}

/// Applies `vm.safe_step_jz` / `vm.safe_lt_step_jz` with the exact fvar IDs
/// `(vinv, vcond, vinvt, vinvf, vg)` of `vm_lemmas.rs`.
#[allow(clippy::too_many_arguments)]
pub fn prove_safe_jz_step(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    prog_tm: TermId,
    fuel_opt: Option<TermId>,
    pc_tm: TermId,
    pct_tm: TermId,
    pcf_tm: TermId,
    inv_tm: TermId,
    invt_tm: TermId,
    invf_tm: TermId,
    cond_tm: TermId,
    goal_tm: TermId,
    h_step: Step,
    h_pt: Step,
    h_pf: Step,
    h_st: Step,
    h_sf: Step,
) -> Result<Step, String> {
    let l = &bundle.chkvm.prov_holw.nat_list.logic;
    let b = tp.arena().ty_bool();
    let nat = ty_nat(tp.arena_mut());
    let prog = ty_prog(tp.arena_mut());
    let inv_ty = ty_cf_inv(tp.arena_mut());
    if let Some(f_tm) = fuel_opt {
        let th = ref_core(core, tp, bundle.vm.safe_lt_step_jz)?;
        let inst = tp.inst_term(
            th,
            vec![
                (0, prog, prog_tm),
                (1, nat, f_tm),
                (2, nat, pc_tm),
                (3, nat, pct_tm),
                (4, nat, pcf_tm),
                (5, inv_ty, inv_tm),
                (6, inv_ty, cond_tm),
                (7, inv_ty, invt_tm),
                (8, inv_ty, invf_tm),
                (9, b, goal_tm),
            ],
        );
        Ok(tp.mp_many(l, inst, &[h_step, h_pt, h_pf, h_st, h_sf]))
    } else {
        let th = ref_core(core, tp, bundle.vm.safe_step_jz)?;
        let inst = tp.inst_term(
            th,
            vec![
                (0, prog, prog_tm),
                (1, nat, pc_tm),
                (2, nat, pct_tm),
                (3, nat, pcf_tm),
                (4, inv_ty, inv_tm),
                (5, inv_ty, cond_tm),
                (6, inv_ty, invt_tm),
                (7, inv_ty, invf_tm),
                (8, b, goal_tm),
            ],
        );
        Ok(tp.mp_many(l, inst, &[h_step, h_pt, h_pf, h_st, h_sf]))
    }
}

/// From `⊢ Q ==> C_CF_SAFE P pc inv_base G` and `⊢ ∀r m ro. inv_ext r m ro ==> inv_base r m ro /\ Q`,
/// derives `⊢ C_CF_SAFE P pc inv_ext G` in O(1) ops via `cases_on_prop` on `Q`.
#[allow(clippy::too_many_arguments)]
pub fn prove_safe_extract_prop(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    prog_tm: TermId,
    pc_tm: TermId,
    inv_ext: TermId,
    inv_base: TermId,
    prop_q: TermId,
    goal_tm: TermId,
    h_split: Step,
    h_branch: Step,
) -> Result<Step, String> {
    let l = &bundle.chkvm.prov_holw.nat_list.logic;
    let vm = &bundle.vm;
    let b = tp.arena().ty_bool();
    let nat = ty_nat(tp.arena_mut());
    let bv = ty_bv64(tp.arena_mut());
    let byte = ty_byte(tp.arena_mut());
    let regs_ty = tp.arena_mut().ty_fun(nat, bv);
    let mem_ty = tp.arena_mut().ty_fun(nat, byte);
    let prog_ty = ty_prog(tp.arena_mut());
    let inv_ty = ty_cf_inv(tp.arena_mut());
    let vregs = tp.arena_mut().mk_fvar(30, regs_ty);
    let vmem = tp.arena_mut().mk_fvar(31, mem_ty);
    let vro = tp.arena_mut().mk_fvar(32, nat);

    let br_t = {
        let a_q = tp.assume(prop_q);
        let safe_base = tp.mp(l, h_branch, a_q);
        let sw = ref_core(core, tp, vm.safe_weaken)?;
        let sw_i = tp.inst_term(
            sw,
            vec![
                (0, prog_ty, prog_tm),
                (1, nat, pc_tm),
                (2, inv_ty, inv_ext),
                (3, inv_ty, inv_base),
                (4, b, goal_tm),
            ],
        );
        let ext_app = mk_app3(tp.arena_mut(), inv_ext, vregs, vmem, vro);
        let a_ext = tp.assume(ext_app);
        let sp_i = tp.forall_elim_many(l, h_split, &[vregs, vmem, vro]);
        let cj = tp.mp(l, sp_i, a_ext);
        let p_base = tp.conj_l(l, cj);
        let d_imp = tp.disch(l, ext_app, p_base);
        let h_imp = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_imp);
        let safe_ext = tp.mp_many(l, sw_i, &[h_imp, safe_base]);
        tp.disch(l, prop_q, safe_ext)
    };
    let br_f = {
        let nq = mk_c_not(tp.arena_mut(), prop_q);
        let a_nq = tp.assume(nq);
        let ext_app = mk_app3(tp.arena_mut(), inv_ext, vregs, vmem, vro);
        let a_ext = tp.assume(ext_app);
        let sp_i = tp.forall_elim_many(l, h_split, &[vregs, vmem, vro]);
        let cj = tp.mp(l, sp_i, a_ext);
        let p_q = tp.conj_r(l, cj);
        let fls = tp.not_elim(l, a_nq, p_q);
        let p_g = tp.false_elim(l, fls, goal_tm);
        let d_g = tp.disch(l, ext_app, p_g);
        let h_g = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_g);
        let safe_ext = crate::hoare::prove_safe_goal_at(core, tp, bundle, prog_tm, pc_tm, inv_ext, goal_tm, h_g)?;
        tp.disch(l, nq, safe_ext)
    };
    Ok(crate::proof_helpers::cases_on_prop(tp, l, prop_q, br_t, br_f))
}

#[allow(clippy::too_many_arguments)]
fn prove_single_check_item(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    ram: &CfRamTheorems,
    prog: &ProgTreeNode,
    len_cache: &mut HashMap<TermId, Step>,
    compiled: &CompiledChecker,
    vmem0: TermId,
    vro0: TermId,
    vg: TermId,
    inv_base: TermId,
    inv_true: TermId,
    h_fail_safe: Step,
    fail_pc: usize,
    base_reg: u8,
    tmp_val_reg: u8,
    tmp_cmp_reg: u8,
    win_base: u64,
    wb_id: Step,
    abs_off: u64,
    rel_off: u8,
    is_u64: bool,
    bytes: &[u8],
    load_pc: usize,
    const_pcs: &[usize],
    eq_pc: usize,
    jz_pc: usize,
    end_pc: usize,
    h_after_imp: Step,
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let num = &bundle.num;
    let vm = &bundle.vm;
    let b = tp.arena().ty_bool();
    let nat = ty_nat(tp.arena_mut());
    let bv = ty_bv64(tp.arena_mut());
    let byte = ty_byte(tp.arena_mut());
    let regs_ty = tp.arena_mut().ty_fun(nat, bv);
    let mem_ty = tp.arena_mut().ty_fun(nat, byte);
    let vregs = tp.arena_mut().mk_fvar(30, regs_ty);
    let vmem = tp.arena_mut().mk_fvar(31, mem_ty);
    let vro = tp.arena_mut().mk_fvar(32, nat);

    let expected_val: u64 = if is_u64 {
        u64::from_le_bytes([
            bytes[0], bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7],
        ])
    } else {
        u64::from(bytes[0])
    };
    let w_eq = compiled
        .instr_at(eq_pc)
        .ok_or_else(|| format!("missing eq pc {eq_pc}"))?;
    let const_reg = w_eq[3];

    let rn_base = mk_cf_num(tp.arena_mut(), u64::from(base_reg));
    let rn_val = mk_cf_num(tp.arena_mut(), u64::from(tmp_val_reg));
    let rn_const = mk_cf_num(tp.arena_mut(), u64::from(const_reg));
    let rn_cmp = mk_cf_num(tp.arena_mut(), u64::from(tmp_cmp_reg));
    let abs_tm = mk_cf_num(tp.arena_mut(), abs_off);
    let exp_tm = mk_cf_num(tp.arena_mut(), expected_val);
    let exp_bv = mk_bv64_of_nat(tp.arena_mut(), exp_tm);
    let load_tm = if is_u64 {
        mk_mem_load64(tp.arena_mut(), vmem0, abs_tm)
    } else {
        mk_mem_load8(tp.arena_mut(), vmem0, abs_tm)
    };
    let load_bv = mk_bv64_of_nat(tp.arena_mut(), load_tm);
    let eq_load_exp = tp.arena_mut().mk_eq_typed(nat, load_tm, exp_tm);

    let inv_after_load = {
        let ib = mk_app3(tp.arena_mut(), inv_base, vregs, vmem, vro);
        let rv = tp.arena_mut().mk_app(vregs, rn_val);
        let eq = tp.arena_mut().mk_eq_typed(bv, rv, load_bv);
        let body = mk_c_and(tp.arena_mut(), ib, eq);
        mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], body)
    };
    let inv_after_const = {
        let ial = mk_app3(tp.arena_mut(), inv_after_load, vregs, vmem, vro);
        let rc = tp.arena_mut().mk_app(vregs, rn_const);
        let eq = tp.arena_mut().mk_eq_typed(bv, rc, exp_bv);
        let body = mk_c_and(tp.arena_mut(), ial, eq);
        mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], body)
    };
    let cond01_bv = {
        let nz = mk_nat_zero(tp.arena_mut());
        let n1 = mk_nat_suc(tp.arena_mut(), nz);
        let c = mk_c_cond(tp.arena_mut(), nat, eq_load_exp, n1, nz);
        mk_bv64_of_nat(tp.arena_mut(), c)
    };
    let inv_after_eq = {
        let ib = mk_app3(tp.arena_mut(), inv_base, vregs, vmem, vro);
        let rc = tp.arena_mut().mk_app(vregs, rn_cmp);
        let eq = tp.arena_mut().mk_eq_typed(bv, rc, cond01_bv);
        let body = mk_c_and(tp.arena_mut(), ib, eq);
        mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], body)
    };
    let inv_survive = {
        let ib = mk_app3(tp.arena_mut(), inv_base, vregs, vmem, vro);
        let body = mk_c_and(tp.arena_mut(), ib, eq_load_exp);
        mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], body)
    };

    // 1. Derive `C_CF_SAFE P end_pc inv_survive vg`
    let h_survive_safe = {
        let end_pc_tm = mk_cf_num(tp.arena_mut(), end_pc as u64);
        let is_app = mk_app3(tp.arena_mut(), inv_survive, vregs, vmem, vro);
        let a_is = tp.assume(is_app);
        let bt_is = tp.beta_n(inv_survive, &[vregs, vmem, vro]);
        let is_b = tp.eq_mp(bt_is, a_is);
        let d_is = tp.disch(l, is_app, is_b);
        let h_split = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_is);

        let a_eq = tp.assume(eq_load_exp);
        let bytes_conj = if is_u64 {
            let bs = prove_mem_load64_eq_lits(core, tp, bundle, vmem0, abs_off, expected_val, a_eq)?;
            let mut acc = bs[7];
            for k in (0..7).rev() {
                acc = tp.conj(l, bs[k], acc);
            }
            acc
        } else {
            prove_mem_load8_eq_lit(core, tp, bundle, vmem0, abs_tm, bytes[0], a_eq)?
        };
        let safe_end = tp.mp(l, h_after_imp, bytes_conj);
        let h_branch = tp.disch(l, eq_load_exp, safe_end);
        prove_safe_extract_prop(
            core,
            tp,
            bundle,
            prog.term(),
            end_pc_tm,
            inv_survive,
            inv_base,
            eq_load_exp,
            vg,
            h_split,
            h_branch,
        )?
    };

    // 2. Step backward across `jz_pc`
    let h_safe_jz = {
        let step_eq = prove_vm_step_at_pc_norm(
            core,
            tp,
            &bundle.chkvm,
            num,
            &bundle.steps,
            prog,
            len_cache,
            jz_pc,
            vregs,
            vmem,
            vro,
            &[],
        )?;
        let nz = mk_nat_zero(tp.arena_mut());
        let r_cmp = tp.arena_mut().mk_app(vregs, rn_cmp);
        let r_cmp_n = mk_nat_of_bv64(tp.arena_mut(), r_cmp);
        let cond_body = tp.arena_mut().mk_eq_typed(nat, r_cmp_n, nz);
        let cond_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], cond_body);
        let iae_app = mk_app3(tp.arena_mut(), inv_after_eq, vregs, vmem, vro);
        let (_, _, srhs) = dest_eq_res(tp, step_eq.concl, "item jz srhs")?;
        let bt_c_st = tp.beta_n(cond_tm, &[vregs, vmem, vro]);
        let c_sym = tp.sym(bt_c_st);
        let rw_st = rewrite_subterms(tp, srhs, &[(cond_body, c_sym)])?;
        let step_l = tp.trans(step_eq, rw_st);
        let d_st = tp.disch(l, iae_app, step_l);
        let h_step = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_st);
        let cond_app = mk_app3(tp.arena_mut(), cond_tm, vregs, vmem, vro);
        let not_cond_app = mk_c_not(tp.arena_mut(), cond_app);
        let h_pt = {
            let tr = tp.truth(l);
            let bt_t = tp.beta_n(inv_true, &[vregs, vmem, vro]);
            let t_app = tp.eq_mp_rev(bt_t, tr);
            let d2 = tp.disch(l, cond_app, t_app);
            let d1 = tp.disch(l, iae_app, d2);
            tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d1)
        };
        let h_pf = {
            let a_iae = tp.assume(iae_app);
            let a_nc = tp.assume(not_cond_app);
            let bt_iae = tp.beta_n(inv_after_eq, &[vregs, vmem, vro]);
            let iae_b = tp.eq_mp(bt_iae, a_iae);
            let p_ib = tp.conj_l(l, iae_b);
            let p_rc = tp.conj_r(l, iae_b);
            let bt_c = tp.beta_n(cond_tm, &[vregs, vmem, vro]);
            let not_c = tp.arena_mut().mk_const0(C_NOT);
            let rw_nc = tp.app_eq(not_c, bt_c);
            let nz_raw = tp.eq_mp(rw_nc, a_nc);
            let rep_c = tp.arena_mut().mk_const0(C_REP_BV64);
            let eq_c = tp.arena_mut().mk_const(CONST_EQ, vec![nat]);
            let rep_rc = tp.app_eq(rep_c, p_rc);
            let r_nz = tp.refl(nz);
            let eq_rw = tp.app2_eq(eq_c, rep_rc, r_nz);
            let rw_c = tp.app_eq(not_c, eq_rw);
            let nz_01 = tp.eq_mp(rw_c, nz_raw);
            let bnz = ref_core(core, tp, bundle.hoare.bv64_cond01_nz)?;
            let bnz_i = tp.inst_term(bnz, vec![(0, b, eq_load_exp)]);
            let p_eq = tp.mp(l, bnz_i, nz_01);
            let cj = tp.conj(l, p_ib, p_eq);
            let bt_s = tp.beta_n(inv_survive, &[vregs, vmem, vro]);
            let p_surv = tp.eq_mp_rev(bt_s, cj);
            let d2 = tp.disch(l, not_cond_app, p_surv);
            let d1 = tp.disch(l, iae_app, d2);
            tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d1)
        };
        let pc_jz = mk_cf_num(tp.arena_mut(), jz_pc as u64);
        let pc_fl = mk_cf_num(tp.arena_mut(), fail_pc as u64);
        let pc_en = mk_cf_num(tp.arena_mut(), end_pc as u64);
        prove_safe_jz_step(
            core,
            tp,
            bundle,
            prog.term(),
            None,
            pc_jz,
            pc_fl,
            pc_en,
            inv_after_eq,
            inv_true,
            inv_survive,
            cond_tm,
            vg,
            h_step,
            h_pt,
            h_pf,
            h_fail_safe,
            h_survive_safe,
        )?
    };

    // 3. Step backward across `eq_pc`
    let h_safe_eq = {
        let step_eq = prove_vm_step_at_pc_norm(
            core,
            tp,
            &bundle.chkvm,
            num,
            &bundle.steps,
            prog,
            len_cache,
            eq_pc,
            vregs,
            vmem,
            vro,
            &[],
        )?;
        let (_, _, step_rhs) = dest_eq_res(tp, step_eq.concl, "eq step rhs")?;
        let (_, st_tm) = dest_app_res(tp, step_rhs, "eq st")?;
        let (nr_body, pc2_tm, nm_body, _) = dest_vm_state_fields(tp, st_tm, "eq st")?;
        let (_, eq_bv_tm) = dest_app_res(tp, nr_body, "eq bv")?;

        let nr_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nr_body);
        let nm_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nm_body);
        let nr_bt = tp.beta_n(nr_tm, &[vregs, vmem, vro]);
        let nm_bt = tp.beta_n(nm_tm, &[vregs, vmem, vro]);
        let nr_sym = tp.sym(nr_bt);
        let nm_sym = tp.sym(nm_bt);
        let step_rw = rewrite_subterms(tp, step_rhs, &[(nr_body, nr_sym), (nm_body, nm_sym)])?;
        let step_eq_l = tp.trans(step_eq, step_rw);

        let iac_app = mk_app3(tp.arena_mut(), inv_after_const, vregs, vmem, vro);
        let d_st = tp.disch(l, iac_app, step_eq_l);
        let h_step = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_st);

        let a_iac = tp.assume(iac_app);
        let bt_iac = tp.beta_n(inv_after_const, &[vregs, vmem, vro]);
        let iac_b = tp.eq_mp(bt_iac, a_iac);
        let ial_app = tp.conj_l(l, iac_b);
        let eq_rc = tp.conj_r(l, iac_b);
        let bt_ial = tp.beta_n(inv_after_load, &[vregs, vmem, vro]);
        let ial_b = tp.eq_mp(bt_ial, ial_app);
        let ib_app = tp.conj_l(l, ial_b);
        let eq_rv = tp.conj_r(l, ial_b);
        let bt_ib = tp.beta_n(inv_base, &[vregs, vmem, vro]);
        let ib_b = tp.eq_mp(bt_ib, ib_app);
        let eq_m = tp.conj_l(l, ib_b);
        let r_ib = tp.conj_r(l, ib_b);
        let eq_ro = tp.conj_l(l, r_ib);
        let eq_rb = tp.conj_r(l, r_ib);

        let neq_bc = prove_cf_neq(tp, prov, num, u64::from(base_reg), u64::from(tmp_cmp_reg))?;
        let rsn = ref_core(core, tp, vm.reg_set_neq)?;
        let rsn_i = tp.inst_term(rsn, vec![(0, regs_ty, vregs), (1, nat, rn_cmp), (2, bv, eq_bv_tm), (3, nat, rn_base)]);
        let nr_b = tp.mp(l, rsn_i, neq_bc);
        let eq_rb_new = tp.trans(nr_b, eq_rb);
        let cj2 = tp.conj(l, eq_ro, eq_rb_new);
        let cj1 = tp.conj(l, eq_m, cj2);
        let bt_ib_n = tp.beta_n(inv_base, &[nr_body, vmem, vro]);
        let ib_new = tp.eq_mp_rev(bt_ib_n, cj1);

        let rse = ref_core(core, tp, vm.reg_set_eq)?;
        let nr_cmp = tp.inst_term(rse, vec![(0, regs_ty, vregs), (1, nat, rn_cmp), (2, bv, eq_bv_tm)]);
        let rep_c = tp.arena_mut().mk_const0(C_REP_BV64);
        let load_lt_p64 = if is_u64 {
            let r = ref_core(core, tp, ram.mem_load64_lt_p64)?;
            tp.inst_term(r, vec![(0, mem_ty, vmem0), (1, nat, abs_tm)])
        } else {
            let l8_r = ref_core(core, tp, bundle.hoare.mem_load8_lt256)?;
            let l8 = tp.inst_term(l8_r, vec![(0, mem_ty, vmem0), (1, nat, abs_tm)]);
            let p8_eq = ref_core(core, tp, num.pow2_8_eq_num)?;
            let p64_eq = ref_core(core, tp, num.pow2_64_eq_num)?;
            let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
            let r_ltm = tp.refl(load_tm);
            let rw_p8 = tp.app2_eq(lt_c, r_ltm, p8_eq);
            let l8_n = tp.eq_mp(rw_p8, l8);
            let p256_lt = prove_cf_lt(tp, prov, num, 256, 1u64 << 63)?;
            let le_63 = prove_cf_le(tp, prov, num, 1u64 << 63, u64::MAX)?;
            let lsi = ref_core(core, tp, prov.nat_lt_suc_iff)?;
            let max_tm = mk_cf_num(tp.arena_mut(), u64::MAX);
            let p63_tm = mk_cf_num(tp.arena_mut(), 1u64 << 63);
            let suc_max = prove_cf_suc(tp, prov, num, u64::MAX);
            let lsi_i = tp.inst_term(lsi, vec![(0, nat, p63_tm), (1, nat, max_tm)]);
            let s1 = tp.eq_mp_rev(lsi_i, le_63);
            let r_63 = tp.refl(p63_tm);
            let rw_sm = tp.app2_eq(lt_c, r_63, suc_max);
            let p63_lt_64 = tp.eq_mp(rw_sm, s1);
            let nlt = ref_core(core, tp, vm.nat_lt_trans)?;
            let p256 = mk_cf_num(tp.arena_mut(), 256);
            let (_, _, p64_n) = dest_eq_res(tp, p64_eq.concl, "p64n")?;
            let nlt1 = tp.inst_term(nlt, vec![(0, nat, load_tm), (1, nat, p256), (2, nat, p63_tm)]);
            let lt_63 = tp.mp_many(l, nlt1, &[l8_n, p256_lt]);
            let nlt2 = tp.inst_term(nlt, vec![(0, nat, load_tm), (1, nat, p63_tm), (2, nat, p64_n)]);
            let lt_64_n = tp.mp_many(l, nlt2, &[lt_63, p63_lt_64]);
            let r_ltm2 = tp.refl(load_tm);
            let rw_p64 = tp.app2_eq(lt_c, r_ltm2, p64_eq);
            tp.eq_mp_rev(rw_p64, lt_64_n)
        };
        let br = ref_core(core, tp, vm.bv64_rep_of_nat_lt)?;
        let br_i = tp.inst_term(br, vec![(0, nat, load_tm)]);
        let load_id = tp.mp(l, br_i, load_lt_p64);
        let rep_v_ap = tp.app_eq(rep_c, eq_rv);
        let rep_v_eq = tp.trans(rep_v_ap, load_id);
        let exp_id = prove_bv64_of_num_id(core, tp, bundle, expected_val)?;
        let rep_c_ap = tp.app_eq(rep_c, eq_rc);
        let rep_c_eq = tp.trans(rep_c_ap, exp_id);
        let (_, rep_v_tm, _) = dest_eq_res(tp, rep_v_eq.concl, "rep_v")?;
        let (_, rep_c_tm, _) = dest_eq_res(tp, rep_c_eq.concl, "rep_c")?;
        let bv_rw = rewrite_subterms(tp, eq_bv_tm, &[(rep_v_tm, rep_v_eq), (rep_c_tm, rep_c_eq)])?;
        let eq_cmp = tp.trans(nr_cmp, bv_rw);
        let cj_af = tp.conj(l, ib_new, eq_cmp);
        let bt_af = tp.beta_n(inv_after_eq, &[nr_body, vmem, vro]);
        let p_after = tp.eq_mp_rev(bt_af, cj_af);
        let post_rw = {
            let s1 = tp.app_eq(inv_after_eq, nr_sym);
            let s2 = tp.mk_comb(s1, nm_sym);
            let r_ro = tp.refl(vro);
            tp.mk_comb(s2, r_ro)
        };
        let p_post = tp.eq_mp(post_rw, p_after);
        let d_post = tp.disch(l, iac_app, p_post);
        let h_post = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_post);
        let pc_eq_tm = mk_cf_num(tp.arena_mut(), eq_pc as u64);
        prove_safe_step_cont(
            core,
            tp,
            bundle,
            prog.term(),
            None,
            pc_eq_tm,
            pc2_tm,
            inv_after_const,
            inv_after_eq,
            vg,
            nr_tm,
            nm_tm,
            h_step,
            h_post,
            h_safe_jz,
        )?
    };

    // 4. Step backward across `const_pcs`
    let h_safe_const = step_const_reg_backward(
        core,
        tp,
        bundle,
        prog,
        len_cache,
        compiled,
        vmem0,
        vro0,
        vg,
        inv_after_load,
        const_reg,
        rn_const,
        expected_val,
        const_pcs,
        h_safe_eq,
    )?;

    // 5. Step backward across `load_pc`
    let ib_app = mk_app3(tp.arena_mut(), inv_base, vregs, vmem, vro);
    let a_ib = tp.assume(ib_app);
    let bt_ib = tp.beta_n(inv_base, &[vregs, vmem, vro]);
    let ib_b = tp.eq_mp(bt_ib, a_ib);
    let eq_m = tp.conj_l(l, ib_b);
    let r_ib = tp.conj_r(l, ib_b);
    let eq_ro = tp.conj_l(l, r_ib);
    let eq_rb = tp.conj_r(l, r_ib);

    let rep_c = tp.arena_mut().mk_const0(C_REP_BV64);
    let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
    let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
    let rep_rb_ap = tp.app_eq(rep_c, eq_rb);
    let rep_rb = tp.trans(rep_rb_ap, wb_id);
    let off_tm = mk_cf_num(tp.arena_mut(), u64::from(rel_off));
    let r_off = tp.refl(off_tm);
    let ea_s1 = tp.app2_eq(add_c, rep_rb, r_off);
    let ea_s2 = prove_cf_add(tp, prov, num, win_base, u64::from(rel_off));
    let ea_eq = tp.trans(ea_s1, ea_s2);
    let width = if is_u64 { 8u64 } else { 1u64 };
    let w_tm = mk_cf_num(tp.arena_mut(), width);
    let r_w = tp.refl(w_tm);
    let end_s1 = tp.app2_eq(add_c, ea_eq, r_w);
    let end_s2 = prove_cf_add(tp, prov, num, abs_off, width);
    let end_eq = tp.trans(end_s1, end_s2);
    let cap_eq = ref_core(core, tp, num.vm_mem_bytes_eq_num)?;
    let inb_n = prove_cf_le(tp, prov, num, abs_off + width, VM_MEM_BYTES as u64)?;
    let inb_rw = tp.app2_eq(le_c, end_eq, cap_eq);
    let inb_hyp = tp.eq_mp_rev(inb_rw, inb_n);

    let step_eq = prove_vm_step_at_pc_norm(
        core,
        tp,
        &bundle.chkvm,
        num,
        &bundle.steps,
        prog,
        len_cache,
        load_pc,
        vregs,
        vmem,
        vro,
        &[inb_hyp],
    )?;
    let (_, _, step_rhs) = dest_eq_res(tp, step_eq.concl, "load step rhs")?;
    let (_, st_tm) = dest_app_res(tp, step_rhs, "load st")?;
    let (nr_body, pc2_tm, nm_body, _) = dest_vm_state_fields(tp, st_tm, "load st")?;
    let (_, load_bv_raw) = dest_app_res(tp, nr_body, "load bv")?;

    let nr_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nr_body);
    let nm_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nm_body);
    let nr_bt = tp.beta_n(nr_tm, &[vregs, vmem, vro]);
    let nm_bt = tp.beta_n(nm_tm, &[vregs, vmem, vro]);
    let nr_sym = tp.sym(nr_bt);
    let nm_sym = tp.sym(nm_bt);
    let step_rw = rewrite_subterms(tp, step_rhs, &[(nr_body, nr_sym), (nm_body, nm_sym)])?;
    let step_eq_l = tp.trans(step_eq, step_rw);
    let d_st = tp.disch(l, ib_app, step_eq_l);
    let h_step = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_st);

    let neq_bv = prove_cf_neq(tp, prov, num, u64::from(base_reg), u64::from(tmp_val_reg))?;
    let rsn = ref_core(core, tp, vm.reg_set_neq)?;
    let rsn_i = tp.inst_term(rsn, vec![(0, regs_ty, vregs), (1, nat, rn_val), (2, bv, load_bv_raw), (3, nat, rn_base)]);
    let nr_b = tp.mp(l, rsn_i, neq_bv);
    let eq_rb_new = tp.trans(nr_b, eq_rb);
    let cj2 = tp.conj(l, eq_ro, eq_rb_new);
    let cj1 = tp.conj(l, eq_m, cj2);
    let bt_ib_n = tp.beta_n(inv_base, &[nr_body, vmem, vro]);
    let ib_new = tp.eq_mp_rev(bt_ib_n, cj1);

    let rse = ref_core(core, tp, vm.reg_set_eq)?;
    let nr_v = tp.inst_term(rse, vec![(0, regs_ty, vregs), (1, nat, rn_val), (2, bv, load_bv_raw)]);
    let bv_c = tp.arena_mut().mk_const0(C_BV64_OF_NAT);
    let load_c = tp.arena_mut().mk_const0(if is_u64 { C_MEM_LOAD64 } else { C_MEM_LOAD8 });
    let ld_rw = tp.app2_eq(load_c, eq_m, ea_eq);
    let bv_rw = tp.app_eq(bv_c, ld_rw);
    let eq_val_new = tp.trans(nr_v, bv_rw);

    let cj_al = tp.conj(l, ib_new, eq_val_new);
    let bt_al = tp.beta_n(inv_after_load, &[nr_body, vmem, vro]);
    let p_after = tp.eq_mp_rev(bt_al, cj_al);
    let post_rw = {
        let s1 = tp.app_eq(inv_after_load, nr_sym);
        let s2 = tp.mk_comb(s1, nm_sym);
        let r_ro = tp.refl(vro);
        tp.mk_comb(s2, r_ro)
    };
    let p_post = tp.eq_mp(post_rw, p_after);
    let d_post = tp.disch(l, ib_app, p_post);
    let h_post = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_post);
    let pc_ld_tm = mk_cf_num(tp.arena_mut(), load_pc as u64);

    prove_safe_step_cont(
        core,
        tp,
        bundle,
        prog.term(),
        None,
        pc_ld_tm,
        pc2_tm,
        inv_base,
        inv_after_load,
        vg,
        nr_tm,
        nm_tm,
        h_step,
        h_post,
        h_safe_const,
    )
}
