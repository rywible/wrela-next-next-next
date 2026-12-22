//! Compositional `0x07` HOL-W soundness proof synthesizer for `K_x86_64_eval`,
//! closing `soundness_template(&code)` via `CheckerForge` (`ProofSynth::prove_bytes_eq_chunked`,
//! `prove_safe_goal_at`, `close_checker_soundness`, `verify_soundness_template_exact`).

use std::collections::HashMap;

use archive_theories::chkvm::{
    mk_bv64_of_nat, mk_nat_of_bv64, mk_pack_env, ty_bv64, ty_prog, ty_step_res, ty_vmres,
    C_BV64_OF_NAT, C_BYTES_LEN, C_MAX_CHK_ENV, C_MEM_LOAD32, C_N128, C_REP_BV64, C_VM_INIT_STATE,
    C_VM_MEM_BYTES, C_VM_STEP_NONSTORE_CTRL, C_VM_TRAP, OP_EQ, OP_HALT, OP_JMP, OP_JZ, OP_LOAD32,
    OP_LOAD64, OP_LOAD8,
};
use archive_theories::logic::{
    mk_app2, mk_app3, mk_c_cond, mk_c_forall, mk_c_not, mk_fst, mk_lam, mk_lam_many, mk_snd,
    ty_pair, Step, TheoryArena, TheoryProof, C_FST, C_NOT, C_SND,
};
use archive_theories::nat_list::{
    mk_cons, mk_nat_suc, mk_nat_zero, mk_nil, ty_nat, C_APPEND, C_CONS, C_NAT_SUC,
};
use archive_theories::prov_holw_v2::{
    mk_bcons, mk_bnil, mk_byte_lit, mk_list_len, mk_list_nth, mk_nat_add, mk_nat_le, mk_nat_lit,
    mk_nat_lt, mk_prov_holw_v2, ty_byte, ty_bytes_v2, ProvHolwV2Theorems, C_BCONS, C_BNIL,
    C_BYTE_TO_NAT, C_LIST_NTH, C_NAT_ADD, C_NAT_LE, C_NAT_LT, C_PROV_HOLW_V2,
};
use checker_forge::num_lemmas::{
    lookup_const_def_thm, lookup_thm_concl, prove_cf_unary_eq_num, prove_cf_word32_unpack,
    unpack_word32_byte_eqs,
};
use checker_forge::proof_helpers::{admit_tp, cond_if_false, dest_app_res, dest_eq_res, rewrite_subterms};
use checker_forge::synth::{dest_vm_state_fields, prove_safe_extract_prop};
use checker_forge::{
    close_checker_soundness, mk_bytes_eq_conj, mk_cf_num, mk_cf_safe, mk_inv_mem_ro, mk_vm_state,
    prove_bv64_of_num_id, prove_cf_add, prove_cf_byte_to_nat, prove_cf_le, prove_cf_lt,
    prove_cf_mul, prove_cf_neq, prove_cf_suc, prove_safe_goal_at, prove_safe_step_cont,
    prove_vm_step_at_pc_norm, register_cf_vm_sigs, ty_cf_inv,
    verify_soundness_template_exact, CfRamTheorems, CheckerForgeBundle, ProgTreeNode, ProofSynth,
    C_CF_SAFE, OFF_PKG_START,
};
use holw_core::core::Core;
use holw_core::hol::{HolArena, TermId, TermKind, CONST_EQ};
use holw_core::sha256::Hash;
use holw_sdk::{mk_c_and, mk_c_imp, mk_c_true};

use crate::checker_ir::{Kx64Compiled, V_B, V_C, V_D};
use crate::theory::{prove_append_bytes_lit, register_kx64_sigs, BytesTree, Kx64PkgBundle};

fn ref_core(core: &Core, tp: &mut TheoryProof<'_>, h: Hash) -> Result<Step, String> {
    let concl = lookup_thm_concl(core, h, tp.arena_mut())?;
    Ok(tp.ref_thm_concl(h, concl))
}

/// Applies `vm.safe_step_jz` with the exact fvar order `(5=cond, 6=invt, 7=invf)` matching `vm_lemmas`.
#[allow(clippy::too_many_arguments)]
fn kx_prove_safe_step_jz(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    prog_tm: TermId,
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

fn unfold_def_app(tp: &mut TheoryProof<'_>, d: Step, args: &[TermId]) -> Result<Step, String> {
    let (_, _, lam_rhs) = dest_eq_res(tp, d.concl, "unfold def")?;
    let mut cur = d;
    for &arg in args {
        let r = tp.refl(arg);
        cur = tp.mk_comb(cur, r);
    }
    let bt = tp.beta_n(lam_rhs, args);
    Ok(tp.trans(cur, bt))
}

fn unpack_and_leaves(
    tp: &mut TheoryProof<'_>,
    l: &archive_theories::logic::LogicHashes,
    s: Step,
    out: &mut Vec<Step>,
) {
    let is_and = matches!(
        tp.arena().terms.get(s.concl),
        Ok(TermKind::App(f, _))
            if matches!(
                tp.arena().terms.get(*f),
                Ok(TermKind::App(c, _))
                    if matches!(tp.arena().terms.get(*c), Ok(TermKind::Const(id, _)) if *id == holw_sdk::C_AND)
            )
    );
    if is_and {
        let sl = tp.conj_l(l, s);
        let sr = tp.conj_r(l, s);
        unpack_and_leaves(tp, l, sl, out);
        unpack_and_leaves(tp, l, sr, out);
    } else {
        out.push(s);
    }
}

fn extract_comb_pred(tp: &TheoryProof<'_>, comb_step: Step, ctx: &str) -> Result<TermId, String> {
    let (imp_f, _) = dest_app_res(tp, comb_step.concl, ctx)?;
    let (_, inner_imp) = dest_app_res(tp, imp_f, ctx)?;
    let (inner_f, _) = dest_app_res(tp, inner_imp, ctx)?;
    let (_, pred) = dest_app_res(tp, inner_f, ctx)?;
    Ok(pred)
}

#[allow(clippy::too_many_arguments)]
fn inst_sink_as_inv(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    prog_tm: TermId,
    sink_pc: usize,
    sink_h: Hash,
    inv: TermId,
    goal_tm: TermId,
) -> Result<Step, String> {
    let l = &bundle.chkvm.prov_holw.nat_list.logic;
    let b = tp.arena().ty_bool();
    let nat = ty_nat(tp.arena_mut());
    let bv = ty_bv64(tp.arena_mut());
    let byte = ty_byte(tp.arena_mut());
    let prog_ty = ty_prog(tp.arena_mut());
    let inv_ty = ty_cf_inv(tp.arena_mut());
    let regs_ty = tp.arena_mut().ty_fun(nat, bv);
    let mem_ty = tp.arena_mut().ty_fun(nat, byte);
    let vregs = tp.arena_mut().mk_fvar(30, regs_ty);
    let vmem = tp.arena_mut().mk_fvar(31, mem_ty);
    let vro = tp.arena_mut().mk_fvar(32, nat);
    let ct = mk_c_true(tp.arena_mut());
    let inv_true = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], ct);

    let sr = ref_core(core, tp, sink_h)?;
    let s_true = tp.inst_term(sr, vec![(2, b, goal_tm)]);
    let sw = ref_core(core, tp, bundle.vm.safe_weaken)?;
    let pc_tm = mk_cf_num(tp.arena_mut(), sink_pc as u64);
    let sw_i = tp.inst_term(
        sw,
        vec![
            (0, prog_ty, prog_tm),
            (1, nat, pc_tm),
            (2, inv_ty, inv),
            (3, inv_ty, inv_true),
            (4, b, goal_tm),
        ],
    );
    let inv_a = mk_app3(tp.arena_mut(), inv, vregs, vmem, vro);
    let tr = tp.truth(l);
    let bt_t = tp.beta_n(inv_true, &[vregs, vmem, vro]);
    let p_t = tp.eq_mp_rev(bt_t, tr);
    let d_t = tp.disch(l, inv_a, p_t);
    let h_imp = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_t);
    Ok(tp.mp_many(l, sw_i, &[h_imp, s_true]))
}

// ============================================================================
// O(N) Byte-Peeling Package Extensionality (`mem0` bytes -> `C_PROV_HOLW_V2 vp`)
// ============================================================================

fn admit_byte_peel_lemma(core: &mut Core, bundle: &CheckerForgeBundle) -> Result<Hash, String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;
    let mut a = TheoryArena::new();
    register_cf_vm_sigs(&mut a);
    let nat = ty_nat(&mut a);
    let byte = ty_byte(&mut a);
    let bytes = ty_bytes_v2(&mut a);
    let b = a.ty_bool();
    let vp = a.mk_fvar(0, bytes);
    let vk = a.mk_fvar(1, nat);
    let vm = a.mk_fvar(2, nat);
    let vbv = a.mk_fvar(3, byte);
    let vtll = a.mk_fvar(4, bytes);
    let vxs = a.mk_fvar(5, bytes);
    let vj = a.mk_fvar(8, nat);
    let vtl = a.mk_fvar(7, bytes);
    let vh = a.mk_fvar(9, byte);
    let vt = a.mk_fvar(10, bytes);

    let mk_all_nth = |a: &mut HolArena, xs: TermId, off: TermId| -> TermId {
        let nth_l = mk_list_nth(a, byte, xs, vj);
        let sum = mk_nat_add(a, off, vj);
        let nth_r = mk_list_nth(a, byte, vp, sum);
        let opt_b = ty_pair(a, b, byte);
        let eq = a.mk_eq_typed(opt_b, nth_l, nth_r);
        mk_c_forall(a, 8, nat, eq)
    };

    let len_xs = mk_list_len(&mut a, byte, vxs);
    let suc_vm = mk_nat_suc(&mut a, vm);
    let h_len_xs = a.mk_eq_typed(nat, len_xs, suc_vm);
    let h_snd_k = {
        let nth_k = mk_list_nth(&mut a, byte, vp, vk);
        let snd_k = mk_snd(&mut a, b, byte, nth_k);
        a.mk_eq_typed(byte, snd_k, vbv)
    };
    let h_all_xs = mk_all_nth(&mut a, vxs, vk);
    let h_cont = {
        let len_tl = mk_list_len(&mut a, byte, vtl);
        let c1 = a.mk_eq_typed(nat, len_tl, vm);
        let suc_vk = mk_nat_suc(&mut a, vk);
        let c2 = mk_all_nth(&mut a, vtl, suc_vk);
        let c3 = a.mk_eq_typed(bytes, vtl, vtll);
        let i2 = mk_c_imp(&mut a, c2, c3);
        let i1 = mk_c_imp(&mut a, c1, i2);
        mk_c_forall(&mut a, 7, bytes, i1)
    };

    let mut tp = TheoryProof::new(&mut a);
    let a_len = tp.assume(h_len_xs);
    let a_snd = tp.assume(h_snd_k);
    let a_all = tp.assume(h_all_xs);
    let a_cont = tp.assume(h_cont);

    let goal_body = {
        let bc = mk_bcons(tp.arena_mut(), vbv, vtll);
        let eq = tp.arena_mut().mk_eq_typed(bytes, vxs, bc);
        let i2 = mk_c_imp(tp.arena_mut(), h_all_xs, eq);
        mk_c_imp(tp.arena_mut(), h_len_xs, i2)
    };
    let p_lam = mk_lam(tp.arena_mut(), 5, bytes, goal_body);
    let p_ty = tp.arena_mut().ty_fun(bytes, b);

    let base_step = {
        let nil_b = mk_nil(tp.arena_mut(), byte);
        let bt = tp.beta(p_lam, nil_b);
        let (_, _, rhs) = dest_eq_res(&tp, bt.concl, "peel base")?;
        let (i1, r1) = dest_app_res(&tp, rhs, "peel b1")?;
        let (_, l_nil_eq) = dest_app_res(&tp, i1, "peel b2")?;
        let (i2, eq_nil_bc) = dest_app_res(&tp, r1, "peel b3")?;
        let (_, all_nil) = dest_app_res(&tp, i2, "peel b4")?;
        let a_ln = tp.assume(l_nil_eq);
        let ln_nil_r = ref_core(core, &mut tp, prov.list_len_nil)?;
        let ln_nil = tp.inst_type(ln_nil_r, vec![(0, byte)]);
        let ln_nil_s = tp.sym(ln_nil);
        let z_eq_suc = tp.trans(ln_nil_s, a_ln);
        let z_ne_s_r = ref_core(core, &mut tp, nl.nat_suc_neq_zero)?;
        let z_ne_s = tp.inst_term(z_ne_s_r, vec![(0, nat, vm)]);
        let suc_eq_z = tp.sym(z_eq_suc);
        let fls = tp.not_elim(l, z_ne_s, suc_eq_z);
        let eq_g = tp.false_elim(l, fls, eq_nil_bc);
        let d = tp.disch_many(l, &[l_nil_eq, all_nil], eq_g);
        tp.eq_mp_rev(bt, d)
    };

    let cons_step = {
        let cons_ht = mk_cons(tp.arena_mut(), byte, vh, vt);
        let bt = tp.beta(p_lam, cons_ht);
        let (_, _, rhs) = dest_eq_res(&tp, bt.concl, "peel cons")?;
        let (i1, r1) = dest_app_res(&tp, rhs, "peel c1")?;
        let (_, l_c_eq) = dest_app_res(&tp, i1, "peel c2")?;
        let (i2, _) = dest_app_res(&tp, r1, "peel c3")?;
        let (_, all_c) = dest_app_res(&tp, i2, "peel c4")?;
        let a_lc = tp.assume(l_c_eq);
        let a_ac = tp.assume(all_c);

        let ln_cons_r = ref_core(core, &mut tp, prov.list_len_cons)?;
        let ln_cons = tp.inst_type(ln_cons_r, vec![(0, byte)]);
        let lc_i = tp.inst_term(ln_cons, vec![(0, byte, vh), (1, bytes, vt)]);
        let lc_is = tp.sym(lc_i);
        let suc_eq = tp.trans(lc_is, a_lc);
        let inj_r = ref_core(core, &mut tp, nl.nat_suc_inj)?;
        let len_vt = mk_list_len(tp.arena_mut(), byte, vt);
        let inj_i = tp.inst_term(inj_r, vec![(0, nat, len_vt), (1, nat, vm)]);
        let h_len_vt = tp.mp(l, inj_i, suc_eq);

        let nz = mk_nat_zero(tp.arena_mut());
        let ac_0 = tp.forall_elim(l, a_ac, nz);
        let nth_z_r = ref_core(core, &mut tp, prov.list_nth_zero)?;
        let nth_z = tp.inst_type(nth_z_r, vec![(0, byte)]);
        let nz_i = tp.inst_term(nth_z, vec![(0, byte, vh), (1, bytes, vt)]);
        let add_z_r = ref_core(core, &mut tp, prov.nat_add_zero_r)?;
        let add_z = tp.inst_term(add_z_r, vec![(0, nat, vk)]);
        let nth_c = tp.arena_mut().mk_const(C_LIST_NTH, vec![byte]);
        let nth_p_c = tp.arena_mut().mk_app(nth_c, vp);
        let rw_p0 = tp.app_eq(nth_p_c, add_z);
        let nz_is = tp.sym(nz_i);
        let pair_eq = tp.trans_chain(&[nz_is, ac_0, rw_p0]);
        let snd_c = tp.arena_mut().mk_const(C_SND, vec![b, byte]);
        let tr_tm = mk_c_true(tp.arena_mut());
        let sp = tp.snd_pair_step(l, b, byte, tr_tm, vh);
        let sp_s = tp.sym(sp);
        let ap_snd = tp.app_eq(snd_c, pair_eq);
        let vh_eq_vbv = tp.trans_chain(&[sp_s, ap_snd, a_snd]);

        let suc_j = mk_nat_suc(tp.arena_mut(), vj);
        let ac_sj = tp.forall_elim(l, a_ac, suc_j);
        let nth_s_r = ref_core(core, &mut tp, prov.list_nth_suc)?;
        let nth_s = tp.inst_type(nth_s_r, vec![(0, byte)]);
        let ns_i = tp.inst_term(nth_s, vec![(0, byte, vh), (1, bytes, vt), (2, nat, vj)]);
        let as_r = ref_core(core, &mut tp, prov.nat_add_suc_r)?;
        let as_l = ref_core(core, &mut tp, prov.nat_add_suc)?;
        let e1 = tp.inst_term(as_r, vec![(0, nat, vk), (1, nat, vj)]);
        let e2 = tp.inst_term(as_l, vec![(0, nat, vk), (1, nat, vj)]);
        let e2_s = tp.sym(e2);
        let sum_eq = tp.trans(e1, e2_s);
        let rw_ps = tp.app_eq(nth_p_c, sum_eq);
        let ns_is = tp.sym(ns_i);
        let eq_j = tp.trans_chain(&[ns_is, ac_sj, rw_ps]);
        let h_all_vt = tp.forall_intro(l, 8, nat, eq_j);

        let cc_vt = tp.forall_elim(l, a_cont, vt);
        let h_vt_eq = tp.mp_many(l, cc_vt, &[h_len_vt, h_all_vt]);

        let cons_c = tp.arena_mut().mk_const(C_CONS, vec![byte]);
        let c_eq = tp.app2_eq(cons_c, vh_eq_vbv, h_vt_eq);
        let (h_bc, c_bc, _) = lookup_const_def_thm(core, C_BCONS, tp.arena_mut())?;
        let d_bc = tp.ref_thm_concl(h_bc, c_bc);
        let u_bc = unfold_def_app(&mut tp, d_bc, &[vbv, vtll])?;
        let u_bc_s = tp.sym(u_bc);
        let done_eq = tp.trans(c_eq, u_bc_s);
        let d = tp.disch_many(l, &[l_c_eq, all_c], done_eq);
        let p_c = tp.eq_mp_rev(bt, d);
        let p_t = tp.arena_mut().mk_app(p_lam, vt);
        let imp_ih = tp.disch(l, p_t, p_c);
        tp.forall_intro_many(l, &[(9, byte), (10, bytes)], imp_ih)
    };

    let ind_r = ref_core(core, &mut tp, nl.list_induction)?;
    let ind_t = tp.inst_type(ind_r, vec![(0, byte)]);
    let ind_i = tp.inst_term(ind_t, vec![(0, p_ty, p_lam)]);
    let both = tp.conj(l, base_step, cons_step);
    let all_p = tp.mp(l, ind_i, both);
    let imp_xs = tp.forall_elim(l, all_p, vxs);
    let final_eq = tp.mp_many(l, imp_xs, &[a_len, a_all]);
    let d_all = tp.disch_many(l, &[h_len_xs, h_snd_k, h_all_xs, h_cont], final_eq);
    let _ = tp.forall_intro_many(
        l,
        &[(0, bytes), (1, nat), (2, nat), (3, byte), (4, bytes), (5, bytes)],
        d_all,
    );
    admit_tp(core, &tp, "x64_byte_peel_lemma")
}

fn admit_peel_step_lemma(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    peel_h: Hash,
) -> Result<Hash, String> {
    let prov = &bundle.chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let vm = &bundle.vm;

    let mut a = TheoryArena::new();
    register_cf_vm_sigs(&mut a);
    let b = a.ty_bool();
    let nat = ty_nat(&mut a);
    let bv = ty_bv64(&mut a);
    let byte = ty_byte(&mut a);
    let bytes = ty_bytes_v2(&mut a);
    let regs_ty = a.ty_fun(nat, bv);
    let mem_ty = a.ty_fun(nat, byte);
    let mr_ty = ty_pair(&mut a, mem_ty, nat);
    let pmr_ty = ty_pair(&mut a, nat, mr_ty);

    let vh = a.mk_fvar(0, bytes);
    let vp = a.mk_fvar(1, bytes);
    let vc = a.mk_fvar(2, bytes);
    let vk = a.mk_fvar(3, nat);
    let vrem = a.mk_fvar(4, nat);
    let vtot = a.mk_fvar(5, nat);
    let vk1 = a.mk_fvar(6, nat);
    let vtl = a.mk_fvar(7, bytes);
    let vj = a.mk_fvar(8, nat);
    let voff = a.mk_fvar(9, nat);
    let vb = a.mk_fvar(10, byte);
    let vtail = a.mk_fvar(11, bytes);

    let env_tm = mk_pack_env(&mut a, vh, vp, vc);
    let c_st = a.mk_const0(C_VM_INIT_STATE);
    let st0 = a.mk_app(c_st, env_tm);
    let s1 = mk_snd(&mut a, regs_ty, pmr_ty, st0);
    let s2 = mk_snd(&mut a, nat, mr_ty, s1);
    let mem0_tm = mk_fst(&mut a, mem_ty, nat, s2);

    let bl_c = a.mk_const0(C_BYTES_LEN);
    let len_vh = a.mk_app(bl_c, vh);
    let n128_c = a.mk_const0(C_N128);
    let h_lh = a.mk_eq_typed(nat, len_vh, n128_c);
    let len_vp = a.mk_app(bl_c, vp);
    let h_lp = a.mk_eq_typed(nat, len_vp, vtot);
    let h_k_lt = mk_nat_lt(&mut a, vk, vtot);
    let n136 = mk_cf_num(&mut a, OFF_PKG_START);
    let sum136 = mk_nat_add(&mut a, n136, vk);
    let h_off = a.mk_eq_typed(nat, sum136, voff);
    let suc_k = mk_nat_suc(&mut a, vk);
    let h_k1 = a.mk_eq_typed(nat, suc_k, vk1);
    let m0_off = a.mk_app(mem0_tm, voff);
    let h_mb = a.mk_eq_typed(byte, m0_off, vb);

    let mk_all_nth = |a: &mut HolArena, xs: TermId, off: TermId| -> TermId {
        let nl_tm = mk_list_nth(a, byte, xs, vj);
        let sum = mk_nat_add(a, off, vj);
        let nr_tm = mk_list_nth(a, byte, vp, sum);
        let opt_b = ty_pair(a, b, byte);
        let eq = a.mk_eq_typed(opt_b, nl_tm, nr_tm);
        mk_c_forall(a, 8, nat, eq)
    };
    let h_cont = {
        let len_tl = mk_list_len(&mut a, byte, vtl);
        let c1 = a.mk_eq_typed(nat, len_tl, vrem);
        let c2 = mk_all_nth(&mut a, vtl, vk1);
        let eq_r = a.mk_eq_typed(bytes, vtl, vtail);
        let i1 = mk_c_imp(&mut a, c2, eq_r);
        let i2 = mk_c_imp(&mut a, c1, i1);
        mk_c_forall(&mut a, 7, bytes, i2)
    };

    let mut tp = TheoryProof::new(&mut a);
    let a_lh = tp.assume(h_lh);
    let a_lp = tp.assume(h_lp);
    let a_k_lt = tp.assume(h_k_lt);
    let a_off = tp.assume(h_off);
    let a_k1 = tp.assume(h_k1);
    let a_mb = tp.assume(h_mb);
    let a_cont = tp.assume(h_cont);

    let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
    let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
    let r_k = tp.refl(vk);
    let rw_lt = tp.app2_eq(lt_c, r_k, a_lp);
    let k_lt_p = tp.eq_mp_rev(rw_lt, a_k_lt);
    let pbt_r = ref_core(core, &mut tp, vm.pack_env_pkg_byte)?;
    let pbt_i = tp.inst_term(pbt_r, vec![(0, bytes, vh), (1, bytes, vp), (2, bytes, vc), (3, nat, vk)]);
    let mem_eq_p_raw = tp.mp_many(l, pbt_i, &[a_lh, k_lt_p]);
    let ap_off = tp.app_eq(mem0_tm, a_off);
    let ap_off_s = tp.sym(ap_off);
    let mem_eq_p = tp.trans(ap_off_s, mem_eq_p_raw);
    let mem_eq_p_s = tp.sym(mem_eq_p);
    let snd_p_eq_b = tp.trans(mem_eq_p_s, a_mb);

    let cont_suc = {
        let len_tl = mk_list_len(tp.arena_mut(), byte, vtl);
        let c1 = tp.arena_mut().mk_eq_typed(nat, len_tl, vrem);
        let c2_suc = mk_all_nth(tp.arena_mut(), vtl, suc_k);
        let a_c1 = tp.assume(c1);
        let a_c2_suc = tp.assume(c2_suc);
        let nth_j = tp.forall_elim(l, a_c2_suc, vj);
        let r_vj = tp.refl(vj);
        let add_rw = tp.app2_eq(add_c, a_k1, r_vj);
        let nth_c = tp.arena_mut().mk_const(C_LIST_NTH, vec![byte]);
        let nth_p_c = tp.arena_mut().mk_app(nth_c, vp);
        let ap_rw = tp.app_eq(nth_p_c, add_rw);
        let eq_j = tp.trans(nth_j, ap_rw);
        let p_c2_k1 = tp.forall_intro(l, 8, nat, eq_j);
        let cc_tl = tp.forall_elim(l, a_cont, vtl);
        let tl_eq = tp.mp_many(l, cc_tl, &[a_c1, p_c2_k1]);
        let d_tl = tp.disch_many(l, &[c1, c2_suc], tl_eq);
        tp.forall_intro(l, 7, bytes, d_tl)
    };

    let suc_rem = mk_nat_suc(tp.arena_mut(), vrem);
    let len_tl = mk_list_len(tp.arena_mut(), byte, vtl);
    let c1_cur = tp.arena_mut().mk_eq_typed(nat, len_tl, suc_rem);
    let c2_cur = mk_all_nth(tp.arena_mut(), vtl, vk);
    let a_c1_cur = tp.assume(c1_cur);
    let a_c2_cur = tp.assume(c2_cur);
    let peel_r = ref_core(core, &mut tp, peel_h)?;
    let peel_i = tp.forall_elim_many(l, peel_r, &[vp, vk, vrem, vb, vtail, vtl]);
    let eq_cur = tp.mp_many(l, peel_i, &[a_c1_cur, snd_p_eq_b, a_c2_cur, cont_suc]);
    let d_cur = tp.disch_many(l, &[c1_cur, c2_cur], eq_cur);
    let all_cur = tp.forall_intro(l, 7, bytes, d_cur);
    let _ = tp.disch_many(l, &[h_lh, h_lp, h_k_lt, h_off, h_k1, h_mb, h_cont], all_cur);
    admit_tp(core, &tp, "x64_peel_step_lemma")
}

#[allow(clippy::too_many_arguments)]
fn admit_pkg_prov_from_bytes(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    peel_step_h: Hash,
    leaf_cache: &mut HashMap<(usize, usize, Vec<u8>), Hash>,
    pkg_tree: &BytesTree,
    sig_comb_h: Hash,
    tail_comb_h: Hash,
    prov_lit_h: Hash,
    label: &str,
) -> Result<Hash, String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;
    let total_len = pkg_tree.len();

    let end_cont_h = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let vp = a.mk_fvar(1, bytes);
        let vtl = a.mk_fvar(7, bytes);
        let vj = a.mk_fvar(8, nat);
        let k_end = mk_cf_num(&mut a, total_len as u64);
        let len_tl = mk_list_len(&mut a, byte, vtl);
        let nz_tm = mk_cf_num(&mut a, 0);
        let c1 = a.mk_eq_typed(nat, len_tl, nz_tm);
        let c2 = {
            let nl_tm = mk_list_nth(&mut a, byte, vtl, vj);
            let sum = mk_nat_add(&mut a, k_end, vj);
            let nr_tm = mk_list_nth(&mut a, byte, vp, sum);
            let opt_b = ty_pair(&mut a, b, byte);
            let eq = a.mk_eq_typed(opt_b, nl_tm, nr_tm);
            mk_c_forall(&mut a, 8, nat, eq)
        };
        let bnil_tm = mk_bnil(&mut a);
        let c3 = a.mk_eq_typed(bytes, vtl, bnil_tm);
        let i2 = mk_c_imp(&mut a, c2, c3);
        let i1 = mk_c_imp(&mut a, c1, i2);
        let p_lam = mk_lam(&mut a, 7, bytes, i1);
        let p_ty = a.ty_fun(bytes, b);

        let mut tp = TheoryProof::new(&mut a);
        let (h_bn, c_bn, _) = lookup_const_def_thm(core, C_BNIL, tp.arena_mut())?;
        let d_bn = tp.ref_thm_concl(h_bn, c_bn);
        let base_s = {
            let nil_b = mk_nil(tp.arena_mut(), byte);
            let bt = tp.beta(p_lam, nil_b);
            let (_, _, rhs) = dest_eq_res(&tp, bt.concl, "end base")?;
            let (i1, r1) = dest_app_res(&tp, rhs, "end b1")?;
            let (_, h1) = dest_app_res(&tp, i1, "end b2")?;
            let (i2, _) = dest_app_res(&tp, r1, "end b3")?;
            let (_, h2) = dest_app_res(&tp, i2, "end b4")?;
            let d_bn_s = tp.sym(d_bn);
            let d = tp.disch_many(l, &[h1, h2], d_bn_s);
            tp.eq_mp_rev(bt, d)
        };
        let cons_s = {
            let vh_b = tp.arena_mut().mk_fvar(9, byte);
            let vt_b = tp.arena_mut().mk_fvar(10, bytes);
            let c_ht = mk_cons(tp.arena_mut(), byte, vh_b, vt_b);
            let bt = tp.beta(p_lam, c_ht);
            let (_, _, rhs) = dest_eq_res(&tp, bt.concl, "end cons")?;
            let (i1, r1) = dest_app_res(&tp, rhs, "end c1")?;
            let (_, h1) = dest_app_res(&tp, i1, "end c2")?;
            let (i2, eq_g) = dest_app_res(&tp, r1, "end c3")?;
            let (_, h2) = dest_app_res(&tp, i2, "end c4")?;
            let a_h1 = tp.assume(h1);
            let ln_c_r = ref_core(core, &mut tp, prov.list_len_cons)?;
            let ln_c = tp.inst_type(ln_c_r, vec![(0, byte)]);
            let lci = tp.inst_term(ln_c, vec![(0, byte, vh_b), (1, bytes, vt_b)]);
            let lci_s = tp.sym(lci);
            let u0_eq = prove_cf_unary_eq_num(&mut tp, prov, &bundle.num, 0);
            let u0_s = tp.sym(u0_eq);
            let suc_eq_z = tp.trans_chain(&[lci_s, a_h1, u0_s]);
            let z_ne_s_r = ref_core(core, &mut tp, nl.nat_suc_neq_zero)?;
            let lvt = mk_list_len(tp.arena_mut(), byte, vt_b);
            let z_ne_s = tp.inst_term(z_ne_s_r, vec![(0, nat, lvt)]);
            let fls = tp.not_elim(l, z_ne_s, suc_eq_z);
            let eq_s = tp.false_elim(l, fls, eq_g);
            let d = tp.disch_many(l, &[h1, h2], eq_s);
            let pc = tp.eq_mp_rev(bt, d);
            let pt = tp.arena_mut().mk_app(p_lam, vt_b);
            let d_ih = tp.disch(l, pt, pc);
            tp.forall_intro_many(l, &[(9, byte), (10, bytes)], d_ih)
        };
        let ind_r = ref_core(core, &mut tp, nl.list_induction)?;
        let ind_t = tp.inst_type(ind_r, vec![(0, byte)]);
        let ind_i = tp.inst_term(ind_t, vec![(0, p_ty, p_lam)]);
        let both = tp.conj(l, base_s, cons_s);
        let all_p = tp.mp(l, ind_i, both);
        let p_tl_b = tp.forall_elim(l, all_p, vtl);
        let _ = tp.forall_intro(l, 7, bytes, p_tl_b);
        admit_tp(core, &tp, &format!("{label}_end_cont"))?
    };

    fn mk_rest_tm(a: &mut HolArena, stack: &[&BytesTree]) -> TermId {
        let byte = ty_byte(a);
        let app_c = a.mk_const(C_APPEND, vec![byte]);
        let mut acc = mk_bnil(a);
        for tr in stack {
            let t = tr.to_term(a);
            acc = mk_app2(a, app_c, t, acc);
        }
        acc
    }

    #[allow(clippy::too_many_arguments)]
    fn admit_tree_leaves(
        core: &mut Core,
        bundle: &CheckerForgeBundle,
        peel_step_h: Hash,
        tree: &BytesTree,
        c_start: usize,
        leaf_cache: &mut HashMap<(usize, usize, Vec<u8>), Hash>,
        label: &str,
        counter: &mut usize,
    ) -> Result<(), String> {
        match tree {
            BytesTree::Append(t1, t2) => {
                let mid = c_start + t1.len();
                admit_tree_leaves(core, bundle, peel_step_h, t2, mid, leaf_cache, label, counter)?;
                admit_tree_leaves(
                    core, bundle, peel_step_h, t1, c_start, leaf_cache, label, counter,
                )?;
                Ok(())
            }
            BytesTree::Leaf(bs) => {
                let c_end = c_start + bs.len();
                let key = (c_start, c_end, bs.clone());
                if leaf_cache.contains_key(&key) {
                    return Ok(());
                }
                let prov = &bundle.chkvm.prov_holw;
                let nl = &prov.nat_list;
                let l = &nl.logic;
                let num = &bundle.num;

                let mut a = TheoryArena::new();
                register_cf_vm_sigs(&mut a);
                let b = a.ty_bool();
                let nat = ty_nat(&mut a);
                let byte = ty_byte(&mut a);
                let bytes = ty_bytes_v2(&mut a);
                let vh = a.mk_fvar(0, bytes);
                let vp = a.mk_fvar(1, bytes);
                let vc = a.mk_fvar(2, bytes);
                let vtl = a.mk_fvar(7, bytes);
                let vj = a.mk_fvar(8, nat);
                let vrest = a.mk_fvar(11, bytes);
                let vtot = a.mk_fvar(12, nat);
                let vrem = a.mk_fvar(13, nat);
                let vrem_start = a.mk_fvar(14, nat);

                let env_tm = mk_pack_env(&mut a, vh, vp, vc);
                let mem0_tm = {
                    let c_st = a.mk_const0(C_VM_INIT_STATE);
                    let st0 = a.mk_app(c_st, env_tm);
                    let bv_t = ty_bv64(&mut a);
                    let r_ty = a.ty_fun(nat, bv_t);
                    let m_ty = a.ty_fun(nat, byte);
                    let mr_ty = ty_pair(&mut a, m_ty, nat);
                    let pmr_ty = ty_pair(&mut a, nat, mr_ty);
                    let s1 = mk_snd(&mut a, r_ty, pmr_ty, st0);
                    let s2 = mk_snd(&mut a, nat, mr_ty, s1);
                    mk_fst(&mut a, m_ty, nat, s2)
                };
                let bl_c = a.mk_const0(C_BYTES_LEN);
                let len_vh = a.mk_app(bl_c, vh);
                let n128_c = a.mk_const0(C_N128);
                let len_h_128 = a.mk_eq_typed(nat, len_vh, n128_c);
                let len_vp = a.mk_app(bl_c, vp);
                let len_p_tot = a.mk_eq_typed(nat, len_vp, vtot);
                let c_end_tm = mk_cf_num(&mut a, c_end as u64);
                let h_cend_le = mk_nat_le(&mut a, c_end_tm, vtot);
                let bs_len_tm = mk_cf_num(&mut a, bs.len() as u64);
                let add_bs_rem = mk_nat_add(&mut a, bs_len_tm, vrem);
                let h_rem_eq = a.mk_eq_typed(nat, add_bs_rem, vrem_start);
                let h_eqs_tm = mk_bytes_eq_conj(&mut a, mem0_tm, OFF_PKG_START + c_start as u64, bs);

                let mk_all_nth = |a: &mut HolArena, xs: TermId, off: TermId| -> TermId {
                    let nl_tm = mk_list_nth(a, byte, xs, vj);
                    let sum = mk_nat_add(a, off, vj);
                    let nr_tm = mk_list_nth(a, byte, vp, sum);
                    let opt_b = ty_pair(a, b, byte);
                    let eq = a.mk_eq_typed(opt_b, nl_tm, nr_tm);
                    mk_c_forall(a, 8, nat, eq)
                };
                let next_cont_tm = {
                    let len_tl = mk_list_len(&mut a, byte, vtl);
                    let c1 = a.mk_eq_typed(nat, len_tl, vrem);
                    let c2 = mk_all_nth(&mut a, vtl, c_end_tm);
                    let eq_r = a.mk_eq_typed(bytes, vtl, vrest);
                    let i1 = mk_c_imp(&mut a, c2, eq_r);
                    let i2 = mk_c_imp(&mut a, c1, i1);
                    mk_c_forall(&mut a, 7, bytes, i2)
                };

                let mut tp = TheoryProof::new(&mut a);
                let a_lh = tp.assume(len_h_128);
                let a_lp = tp.assume(len_p_tot);
                let a_cle = tp.assume(h_cend_le);
                let a_req = tp.assume(h_rem_eq);
                let a_eqs = tp.assume(h_eqs_tm);
                let mut byte_eqs = Vec::with_capacity(bs.len());
                unpack_and_leaves(&mut tp, l, a_eqs, &mut byte_eqs);

                let ps_r = ref_core(core, &mut tp, peel_step_h)?;
                let ltle_r = ref_core(core, &mut tp, prov.nat_lt_le_trans)?;
                let mut cur_cont = tp.assume(next_cont_tm);
                let mut cur_rem = vrem;
                let mut cur_tail = vrest;

                for k in (c_start..c_end).rev() {
                    let k_tm = mk_cf_num(tp.arena_mut(), k as u64);
                    let k1_tm = mk_cf_num(tp.arena_mut(), (k + 1) as u64);
                    let off_tm = mk_cf_num(tp.arena_mut(), OFF_PKG_START + k as u64);
                    let bl_k = mk_byte_lit(tp.arena_mut(), bs[k - c_start]);

                    let k_lt_cend = prove_cf_lt(&mut tp, prov, num, k as u64, c_end as u64)?;
                    let ltle_i =
                        tp.inst_term(ltle_r, vec![(0, nat, k_tm), (1, nat, c_end_tm), (2, nat, vtot)]);
                    let k_lt_tot = tp.mp_many(l, ltle_i, &[k_lt_cend, a_cle]);
                    let off_eq = prove_cf_add(&mut tp, prov, num, OFF_PKG_START, k as u64);
                    let suc_k_eq = prove_cf_suc(&mut tp, prov, num, k as u64);

                    let ps_i = tp.inst_term(
                        ps_r,
                        vec![
                            (3, nat, k_tm),
                            (4, nat, cur_rem),
                            (5, nat, vtot),
                            (6, nat, k1_tm),
                            (9, nat, off_tm),
                            (10, byte, bl_k),
                            (11, bytes, cur_tail),
                        ],
                    );
                    cur_cont = tp.mp_many(
                        l,
                        ps_i,
                        &[a_lh, a_lp, k_lt_tot, off_eq, suc_k_eq, byte_eqs[k - c_start], cur_cont],
                    );
                    cur_rem = mk_nat_suc(tp.arena_mut(), cur_rem);
                    cur_tail = mk_bcons(tp.arena_mut(), bl_k, cur_tail);
                }

                {
                    let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
                    let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
                    let eq_nat_c = tp.arena_mut().mk_const(CONST_EQ, vec![nat]);
                    let az_r = ref_core(core, &mut tp, prov.nat_add_zero)?;
                    let as_r = ref_core(core, &mut tp, prov.nat_add_suc)?;
                    let mut u_n = mk_nat_zero(tp.arena_mut());
                    let mut add_u_eq = tp.inst_term(az_r, vec![(0, nat, vrem)]);
                    for _ in 0..bs.len() {
                        let as_i = tp.inst_term(as_r, vec![(0, nat, u_n), (1, nat, vrem)]);
                        let ap_s = tp.app_eq(suc_c, add_u_eq);
                        add_u_eq = tp.trans(as_i, ap_s);
                        u_n = mk_nat_suc(tp.arena_mut(), u_n);
                    }
                    let u_eq = prove_cf_unary_eq_num(&mut tp, prov, num, bs.len() as u32);
                    let r_vrem = tp.refl(vrem);
                    let ap_u = tp.app2_eq(add_c, u_eq, r_vrem);
                    let ap_u_s = tp.sym(ap_u);
                    let num_add_eq_suc = tp.trans(ap_u_s, add_u_eq);
                    let num_add_s = tp.sym(num_add_eq_suc);
                    let suc_eq_rem_start = tp.trans(num_add_s, a_req);

                    let k_start_tm = mk_cf_num(tp.arena_mut(), c_start as u64);
                    let len_tl_tm = mk_list_len(tp.arena_mut(), byte, vtl);
                    let c1_s = tp.arena_mut().mk_eq_typed(nat, len_tl_tm, vrem_start);
                    let c2_s = mk_all_nth(tp.arena_mut(), vtl, k_start_tm);
                    let a_c1 = tp.assume(c1_s);
                    let a_c2 = tp.assume(c2_s);
                    let r_ltl = tp.refl(len_tl_tm);
                    let rw_c1 = tp.app2_eq(eq_nat_c, r_ltl, suc_eq_rem_start);
                    let a_c1_suc = tp.eq_mp_rev(rw_c1, a_c1);
                    let cc_tl = tp.forall_elim(l, cur_cont, vtl);
                    let raw_eq = tp.mp_many(l, cc_tl, &[a_c1_suc, a_c2]);
                    let app_eq_raw = prove_append_bytes_lit(core, &mut tp, nl, bs, vrest)?;
                    let app_eq_s = tp.sym(app_eq_raw);
                    let chk_eq = tp.trans(raw_eq, app_eq_s);
                    let d_s = tp.disch_many(l, &[c1_s, c2_s], chk_eq);
                    cur_cont = tp.forall_intro(l, 7, bytes, d_s);
                }

                let _ = tp.disch_many(
                    l,
                    &[len_h_128, len_p_tot, h_cend_le, h_rem_eq, h_eqs_tm, next_cont_tm],
                    cur_cont,
                );
                let id = *counter;
                *counter += 1;
                let h = admit_tp(core, &tp, &format!("{label}_lf{id}"))?;
                leaf_cache.insert(key, h);
                Ok(())
            }
        }
    }

    let mut leaf_counter = 0usize;
    admit_tree_leaves(core, bundle, peel_step_h, pkg_tree, 0, leaf_cache, label, &mut leaf_counter)?;

    let mut a = TheoryArena::new();
    register_cf_vm_sigs(&mut a);
    let b = a.ty_bool();
    let nat = ty_nat(&mut a);
    let byte = ty_byte(&mut a);
    let bytes = ty_bytes_v2(&mut a);
    let mem_ty = a.ty_fun(nat, byte);
    let vh = a.mk_fvar(0, bytes);
    let vp = a.mk_fvar(1, bytes);
    let vc = a.mk_fvar(2, bytes);
    let vmem0 = a.mk_fvar(3, mem_ty);
    let vtl = a.mk_fvar(7, bytes);
    let vj = a.mk_fvar(8, nat);

    let env_tm = mk_pack_env(&mut a, vh, vp, vc);
    let (mem0_tm, ro0_tm) = {
        let c_st = a.mk_const0(C_VM_INIT_STATE);
        let st0 = a.mk_app(c_st, env_tm);
        let bv_t = ty_bv64(&mut a);
        let r_ty = a.ty_fun(nat, bv_t);
        let mr_ty = ty_pair(&mut a, mem_ty, nat);
        let pmr_ty = ty_pair(&mut a, nat, mr_ty);
        let s1 = mk_snd(&mut a, r_ty, pmr_ty, st0);
        let s2 = mk_snd(&mut a, nat, mr_ty, s1);
        (mk_fst(&mut a, mem_ty, nat, s2), mk_snd(&mut a, mem_ty, nat, s2))
    };
    let eq_m0_tm = a.mk_eq_typed(mem_ty, vmem0, mem0_tm);
    let goal_tm = mk_prov_holw_v2(&mut a, vp);
    let bl_c = a.mk_const0(C_BYTES_LEN);
    let len_vh = a.mk_app(bl_c, vh);
    let n128_c = a.mk_const0(C_N128);
    let len_h_128 = a.mk_eq_typed(nat, len_vh, n128_c);
    let len_vp = a.mk_app(bl_c, vp);
    let tot_tm = mk_cf_num(&mut a, total_len as u64);
    let len_p_tot = a.mk_eq_typed(nat, len_vp, tot_tm);

    let mut tp = TheoryProof::new(&mut a);
    let sig_c_r = ref_core(core, &mut tp, sig_comb_h)?;
    let sig_c_i = tp.inst_term(sig_c_r, vec![(0, mem_ty, vmem0), (1, nat, ro0_tm), (2, b, goal_tm)]);
    let h_pre_tm = extract_comb_pred(&tp, sig_c_i, "pfb pre")?;
    let tail_c_r = ref_core(core, &mut tp, tail_comb_h)?;
    let tail_c_i = tp.inst_term(tail_c_r, vec![(0, mem_ty, vmem0), (1, nat, ro0_tm), (2, b, goal_tm)]);
    let h_tail_tm = extract_comb_pred(&tp, tail_c_i, "pfb tail")?;

    let a_lh = tp.assume(len_h_128);
    let a_lp = tp.assume(len_p_tot);
    let a_eq_m0 = tp.assume(eq_m0_tm);
    let a_pre = tp.assume(h_pre_tm);
    let a_tail = tp.assume(h_tail_tm);

    let mut raw_byte_eqs = Vec::with_capacity(total_len);
    unpack_and_leaves(&mut tp, l, a_pre, &mut raw_byte_eqs);
    unpack_and_leaves(&mut tp, l, a_tail, &mut raw_byte_eqs);
    if raw_byte_eqs.len() != total_len {
        return Err(format!(
            "admit_pkg_prov_from_bytes({label}): unpacked {} leaves, expected {total_len}",
            raw_byte_eqs.len()
        ));
    }
    let eq_m0_s = tp.sym(a_eq_m0);
    let mut all_byte_eqs = Vec::with_capacity(total_len);
    for (idx, leaf) in raw_byte_eqs.into_iter().enumerate() {
        let off_tm = mk_cf_num(tp.arena_mut(), OFF_PKG_START + idx as u64);
        let r_off = tp.refl(off_tm);
        let at_eq = tp.mk_comb(eq_m0_s, r_off);
        all_byte_eqs.push(tp.trans(at_eq, leaf));
    }

    let assoc_r = ref_core(core, &mut tp, prov.append_assoc)?;
    let assoc_b = tp.inst_type(assoc_r, vec![(0, byte)]);

    #[allow(clippy::too_many_arguments)]
    fn combine_tree<'t>(
        core: &Core,
        bundle: &CheckerForgeBundle,
        tp: &mut TheoryProof<'_>,
        l: &archive_theories::logic::LogicHashes,
        assoc_b: Step,
        end_cont_h: Hash,
        leaf_cache: &HashMap<(usize, usize, Vec<u8>), Hash>,
        all_byte_eqs: &[Step],
        a_lh: Step,
        a_lp: Step,
        tot_tm: TermId,
        vp: TermId,
        vtl: TermId,
        vj: TermId,
        tree: &'t BytesTree,
        c_start: usize,
        total_len: usize,
        rest_stack: &mut Vec<&'t BytesTree>,
        next_cont: Option<Step>,
    ) -> Result<Step, String> {
        let prov = &bundle.chkvm.prov_holw;
        let num = &bundle.num;
        let b = tp.arena().ty_bool();
        let nat = ty_nat(tp.arena_mut());
        let byte = ty_byte(tp.arena_mut());
        let bytes = ty_bytes_v2(tp.arena_mut());
        match tree {
            BytesTree::Leaf(bs) => {
                let c_end = c_start + bs.len();
                let mut cj = all_byte_eqs[c_end - 1];
                for k in (c_start..c_end - 1).rev() {
                    cj = tp.conj(l, all_byte_eqs[k], cj);
                }
                let lh = *leaf_cache
                    .get(&(c_start, c_end, bs.clone()))
                    .ok_or_else(|| format!("missing leaf hash ({c_start}, {c_end})"))?;
                let lf_s = ref_core(core, tp, lh)?;
                let rest_tm = mk_rest_tm(tp.arena_mut(), rest_stack);
                let rem_end_tm = mk_cf_num(tp.arena_mut(), (total_len - c_end) as u64);
                let rem_start_tm = mk_cf_num(tp.arena_mut(), (total_len - c_start) as u64);
                let lf_i = tp.inst_term(
                    lf_s,
                    vec![
                        (11, bytes, rest_tm),
                        (12, nat, tot_tm),
                        (13, nat, rem_end_tm),
                        (14, nat, rem_start_tm),
                    ],
                );
                let c_end_le = prove_cf_le(tp, prov, num, c_end as u64, total_len as u64)?;
                let rem_eq = prove_cf_add(tp, prov, num, bs.len() as u64, (total_len - c_end) as u64);
                let nc = match next_cont {
                    Some(nc) => nc,
                    None => ref_core(core, tp, end_cont_h)?,
                };
                Ok(tp.mp_many(l, lf_i, &[a_lh, a_lp, c_end_le, rem_eq, cj, nc]))
            }
            BytesTree::Append(t1, t2) => {
                let mid = c_start + t1.len();
                let cont2 = combine_tree(
                    core, bundle, tp, l, assoc_b, end_cont_h, leaf_cache, all_byte_eqs, a_lh, a_lp,
                    tot_tm, vp, vtl, vj, t2, mid, total_len, rest_stack, next_cont,
                )?;
                rest_stack.push(t2);
                let cont1 = combine_tree(
                    core, bundle, tp, l, assoc_b, end_cont_h, leaf_cache, all_byte_eqs, a_lh, a_lp,
                    tot_tm, vp, vtl, vj, t1, c_start, total_len, rest_stack, Some(cont2),
                )?;
                rest_stack.pop();
                let rem_s = mk_cf_num(tp.arena_mut(), (total_len - c_start) as u64);
                let k_s = mk_cf_num(tp.arena_mut(), c_start as u64);
                let len_tl = mk_list_len(tp.arena_mut(), byte, vtl);
                let c1 = tp.arena_mut().mk_eq_typed(nat, len_tl, rem_s);
                let c2 = {
                    let nl_tm = mk_list_nth(tp.arena_mut(), byte, vtl, vj);
                    let sum = mk_nat_add(tp.arena_mut(), k_s, vj);
                    let nr_tm = mk_list_nth(tp.arena_mut(), byte, vp, sum);
                    let opt_b = ty_pair(tp.arena_mut(), b, byte);
                    let eq = tp.arena_mut().mk_eq_typed(opt_b, nl_tm, nr_tm);
                    mk_c_forall(tp.arena_mut(), 8, nat, eq)
                };
                let a_c1 = tp.assume(c1);
                let a_c2 = tp.assume(c2);
                let c1_tl = tp.forall_elim(l, cont1, vtl);
                let eq1 = tp.mp_many(l, c1_tl, &[a_c1, a_c2]);
                let t1_tm = t1.to_term(tp.arena_mut());
                let t2_tm = t2.to_term(tp.arena_mut());
                let rest_tm = mk_rest_tm(tp.arena_mut(), rest_stack);
                let assoc_i = tp.inst_term(
                    assoc_b,
                    vec![(0, bytes, t1_tm), (1, bytes, t2_tm), (2, bytes, rest_tm)],
                );
                let assoc_s = tp.sym(assoc_i);
                let eq2 = tp.trans(eq1, assoc_s);
                let d = tp.disch_many(l, &[c1, c2], eq2);
                Ok(tp.forall_intro(l, 7, bytes, d))
            }
        }
    }

    let mut comb_stack: Vec<&BytesTree> = Vec::new();
    let cont0 = combine_tree(
        core, bundle, &mut tp, l, assoc_b, end_cont_h, leaf_cache, &all_byte_eqs, a_lh, a_lp,
        tot_tm, vp, vtl, vj, pkg_tree, 0, total_len, &mut comb_stack, None,
    )?;

    let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
    let u0_eq = prove_cf_unary_eq_num(&mut tp, prov, &bundle.num, 0);
    let u0_s = tp.sym(u0_eq);
    let r_vj = tp.refl(vj);
    let add_0_n = tp.app2_eq(add_c, u0_s, r_vj);
    let add_0_r = ref_core(core, &mut tp, prov.nat_add_zero)?;
    let add_0_z = tp.inst_term(add_0_r, vec![(0, nat, vj)]);
    let add_0 = tp.trans(add_0_n, add_0_z);
    let nth_c = tp.arena_mut().mk_const(C_LIST_NTH, vec![byte]);
    let nth_p_c = tp.arena_mut().mk_app(nth_c, vp);
    let ap_nth = tp.app_eq(nth_p_c, add_0);
    let nth_j_eq = tp.sym(ap_nth);
    let all_nth_0 = tp.forall_intro(l, 8, nat, nth_j_eq);
    let (bl_h, bl_c_tm, _) = lookup_const_def_thm(core, C_BYTES_LEN, tp.arena_mut())?;
    let bl_d = tp.ref_thm_concl(bl_h, bl_c_tm);
    let r_vp = tp.refl(vp);
    let bl_vp = tp.mk_comb(bl_d, r_vp);
    let bl_vp_s = tp.sym(bl_vp);
    let a_lp_list = tp.trans(bl_vp_s, a_lp);
    let cont0_p = tp.forall_elim(l, cont0, vp);
    let vp_eq_app_bnil = tp.mp_many(l, cont0_p, &[a_lp_list, all_nth_0]);

    let root_tm = pkg_tree.to_term(tp.arena_mut());
    let app_c = tp.arena_mut().mk_const(C_APPEND, vec![byte]);
    let (h_bn, c_bn, _) = lookup_const_def_thm(core, C_BNIL, tp.arena_mut())?;
    let d_bn = tp.ref_thm_concl(h_bn, c_bn);
    let r_root = tp.refl(root_tm);
    let s_nil1 = tp.app2_eq(app_c, r_root, d_bn);
    let anr_r = ref_core(core, &mut tp, prov.append_nil_r)?;
    let anr = tp.inst_type(anr_r, vec![(0, byte)]);
    let s_nil2 = tp.inst_term(anr, vec![(0, bytes, root_tm)]);
    let vp_eq_lit = tp.trans_chain(&[vp_eq_app_bnil, s_nil1, s_nil2]);

    let prov_lit = ref_core(core, &mut tp, prov_lit_h)?;
    let prov_c = tp.arena_mut().mk_const0(C_PROV_HOLW_V2);
    let ap_prov = tp.app_eq(prov_c, vp_eq_lit);
    let prov_vp = tp.eq_mp_rev(ap_prov, prov_lit);
    let _ = tp.disch_many(l, &[len_h_128, len_p_tot, eq_m0_tm, h_pre_tm, h_tail_tm], prov_vp);
    admit_tp(core, &tp, &format!("{label}_prov_from_bytes"))
}

// ============================================================================
// Pure Read-Only CFG Backward Safety Under `InvMemRo`
// ============================================================================

fn reduce_nonstore_halt_trap(
    tp: &mut TheoryProof<'_>,
    prov: &ProvHolwV2Theorems,
    nonstore_unf_st: Step,
    ctrl_eq: Step,
) -> Result<Step, String> {
    let l = &prov.nat_list.logic;
    let b = tp.arena().ty_bool();
    let nat = ty_nat(tp.arena_mut());
    let bv = ty_bv64(tp.arena_mut());
    let byte = ty_byte(tp.arena_mut());
    let res = ty_vmres(tp.arena_mut());
    let sr = ty_step_res(tp.arena_mut());
    let regs_ty = tp.arena_mut().ty_fun(nat, bv);
    let mem_ty = tp.arena_mut().ty_fun(nat, byte);
    let mem_ro_ty = ty_pair(tp.arena_mut(), mem_ty, nat);
    let pc_rest_ty = ty_pair(tp.arena_mut(), nat, mem_ro_ty);
    let rp_ty = ty_pair(tp.arena_mut(), regs_ty, nat);
    let c_inn_ty = ty_pair(tp.arena_mut(), res, rp_ty);

    let (_, ns_lhs, ns_rhs) = dest_eq_res(tp, nonstore_unf_st.concl, "nsh lhs")?;
    let (ns_f, st_tm) = dest_app_res(tp, ns_lhs, "nsh st")?;
    let (_, w_tm) = dest_app_res(tp, ns_f, "nsh w")?;
    let (p1, pc_rest_tm) = dest_app_res(tp, st_tm, "nsh pr")?;
    let (_, regs_tm) = dest_app_res(tp, p1, "nsh regs")?;
    let (p2, mem_ro_tm) = dest_app_res(tp, pc_rest_tm, "nsh mr")?;
    let (_, pc_tm) = dest_app_res(tp, p2, "nsh pc")?;
    let (p3, ro_tm) = dest_app_res(tp, mem_ro_tm, "nsh ro")?;
    let (_, mem_tm) = dest_app_res(tp, p3, "nsh mem")?;

    let (_, _, ctrl_val) = dest_eq_res(tp, ctrl_eq.concl, "nsh ctrl")?;
    let (cv1, c_inn_tm) = dest_app_res(tp, ctrl_val, "nsh inn")?;
    let (_, flag_tm) = dest_app_res(tp, cv1, "nsh flag")?;
    let (ci1, rp_tm) = dest_app_res(tp, c_inn_tm, "nsh rp")?;
    let (_, r_val_tm) = dest_app_res(tp, ci1, "nsh res")?;

    let fst_pr = tp.arena_mut().mk_const(C_FST, vec![nat, mem_ro_ty]);
    let snd_pr = tp.arena_mut().mk_const(C_SND, vec![nat, mem_ro_ty]);
    let fst_mr = tp.arena_mut().mk_const(C_FST, vec![mem_ty, nat]);
    let fst_c = tp.arena_mut().mk_const(C_FST, vec![b, c_inn_ty]);
    let snd_c = tp.arena_mut().mk_const(C_SND, vec![b, c_inn_ty]);
    let fst_ci = tp.arena_mut().mk_const(C_FST, vec![res, rp_ty]);
    let ctrl_c = tp.arena_mut().mk_const0(C_VM_STEP_NONSTORE_CTRL);

    let regs_proj = tp.fst_pair_step(l, regs_ty, pc_rest_ty, regs_tm, pc_rest_tm);
    let pr_proj = tp.snd_pair_step(l, regs_ty, pc_rest_ty, regs_tm, pc_rest_tm);
    let pc_proj = {
        let s1 = tp.app_eq(fst_pr, pr_proj);
        let s2 = tp.fst_pair_step(l, nat, mem_ro_ty, pc_tm, mem_ro_tm);
        tp.trans(s1, s2)
    };
    let mr_proj = {
        let s1 = tp.app_eq(snd_pr, pr_proj);
        let s2 = tp.snd_pair_step(l, nat, mem_ro_ty, pc_tm, mem_ro_tm);
        tp.trans(s1, s2)
    };
    let mem_proj = {
        let s1 = tp.app_eq(fst_mr, mr_proj);
        let s2 = tp.fst_pair_step(l, mem_ty, nat, mem_tm, ro_tm);
        tp.trans(s1, s2)
    };
    let rw = tp.refl(w_tm);
    let ctrl_full = {
        let s1 = tp.app_many_eq(ctrl_c, &[rw, regs_proj, pc_proj, mem_proj]);
        tp.trans(s1, ctrl_eq)
    };
    let run_eq = {
        let s1 = tp.app_eq(fst_c, ctrl_full);
        let s2 = tp.fst_pair_step(l, b, c_inn_ty, flag_tm, c_inn_tm);
        tp.trans(s1, s2)
    };
    let inn_eq = {
        let s1 = tp.app_eq(snd_c, ctrl_full);
        let s2 = tp.snd_pair_step(l, b, c_inn_ty, flag_tm, c_inn_tm);
        tp.trans(s1, s2)
    };
    let (n1, el_sr) = dest_app_res(tp, ns_rhs, "nsh el")?;
    let (n2, th_sr) = dest_app_res(tp, n1, "nsh th")?;
    let (_, g_sr) = dest_app_res(tp, n2, "nsh g")?;
    let a_g = tp.assume(g_sr);
    let fls = tp.eq_mp(run_eq, a_g);
    let ng = tp.not_intro(l, g_sr, fls);
    let cf_sr = cond_if_false(tp, l, sr, g_sr, th_sr, el_sr, ng);
    let res_eq = {
        let s1 = tp.app_eq(fst_ci, inn_eq);
        let s2 = tp.fst_pair_step(l, res, rp_ty, r_val_tm, rp_tm);
        tp.trans(s1, s2)
    };
    let sh_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_STEP_HALT);
    let halt_eq = tp.app_eq(sh_c, res_eq);
    Ok(tp.trans_chain(&[nonstore_unf_st, cf_sr, halt_eq]))
}

#[allow(clippy::too_many_arguments)]
fn prove_load_oob_trap(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    prog: &ProgTreeNode,
    len_cache: &mut HashMap<TermId, Step>,
    pc: usize,
    op_code: u8,
    vregs: TermId,
    vmem: TermId,
    vro: TermId,
    p_ninb: Step,
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let num = &bundle.num;
    let steps = &bundle.steps;
    let nat = ty_nat(tp.arena_mut());
    let bv = ty_bv64(tp.arena_mut());
    let byte = ty_byte(tp.arena_mut());
    let w32 = archive_theories::chkvm::ty_word32(tp.arena_mut());
    let prog_ty = ty_prog(tp.arena_mut());
    let st_ty = archive_theories::chkvm::ty_vm_state(tp.arena_mut());
    let cr_ty = archive_theories::chkvm::ty_ctrl_res(tp.arena_mut());
    let regs_ty = tp.arena_mut().ty_fun(nat, bv);
    let mem_ty = tp.arena_mut().ty_fun(nat, byte);

    let pc_tm = mk_cf_num(tp.arena_mut(), pc as u64);
    let len_eq = prog.prove_len(core, tp, &bundle.chkvm, num, len_cache)?;
    let lt_len = prove_cf_lt(tp, prov, num, pc as u64, prog.len() as u64)?;
    let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
    let r_pc = tp.refl(pc_tm);
    let rw_pc = tp.app2_eq(lt_c, r_pc, len_eq);
    let h_pc = tp.eq_mp_rev(rw_pc, lt_len);
    let (word_bytes, h_ft) = prog.prove_fetch(core, tp, &bundle.chkvm, num, len_cache, pc)?;
    let (_, _, vw) = dest_eq_res(tp, h_ft.concl, "ld trap vw")?;

    let bb = ty_pair(tp.arena_mut(), byte, byte);
    let lo = mk_fst(tp.arena_mut(), bb, bb, vw);
    let b0 = mk_fst(tp.arena_mut(), byte, byte, lo);
    let btn = tp.arena_mut().mk_const0(C_BYTE_TO_NAT);
    let op_tm = tp.arena_mut().mk_app(btn, b0);

    let w_unp = prove_cf_word32_unpack(tp, num, word_bytes);
    let [e_b0, _e_b1, e_b2, e_b3] = unpack_word32_byte_eqs(tp, l, w_unp)?;
    let btn_op = prove_cf_byte_to_nat(tp, prov, num, op_code);
    let ap_op = tp.app_eq(btn, e_b0);
    let op_eq = tp.trans(ap_op, btn_op);

    let neq_k = |tp: &mut TheoryProof<'_>, k: u64| -> Result<Step, String> {
        let kn = mk_cf_num(tp.arena_mut(), k);
        let eq = tp.arena_mut().mk_eq_typed(nat, op_tm, kn);
        let a_eq = tp.assume(eq);
        let neq = prove_cf_neq(tp, prov, num, u64::from(op_code), k)?;
        let op_s = tp.sym(op_eq);
        let tr = tp.trans(op_s, a_eq);
        let fls = tp.not_elim(l, neq, tr);
        Ok(tp.not_intro(l, eq, fls))
    };
    let n17 = neq_k(tp, 17)?;
    let n18 = neq_k(tp, 18)?;
    let n19 = neq_k(tp, 19)?;
    let disp_r = ref_core(core, tp, steps.step_nonstore_dispatch)?;
    let disp_i = tp.inst_term(
        disp_r,
        vec![
            (0, prog_ty, prog.term()),
            (1, nat, pc_tm),
            (2, w32, vw),
            (3, regs_ty, vregs),
            (4, mem_ty, vmem),
            (5, nat, vro),
        ],
    );
    let s_disp = tp.mp_many(l, disp_i, &[h_pc, h_ft, n17, n18, n19]);

    let ctrl_r = ref_core(core, tp, steps.step_nonstore_ctrl_unf)?;
    let mut cur_eq = tp.inst_term(
        ctrl_r,
        vec![(0, w32, vw), (1, regs_ty, vregs), (2, nat, pc_tm), (3, mem_ty, vmem)],
    );
    const NONSTORE_OPS: [u32; 20] = [
        0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21, 22,
    ];
    let eq_nat_c = tp.arena_mut().mk_const(CONST_EQ, vec![nat]);
    let mut opk_tm = cur_eq.concl;
    for &code_k in &NONSTORE_OPS {
        let (_, _, cur_rhs) = dest_eq_res(tp, cur_eq.concl, "ctrl")?;
        let (p1, else_br) = dest_app_res(tp, cur_rhs, "ctrl e")?;
        let (p2, then_br) = dest_app_res(tp, p1, "ctrl t")?;
        let (_, guard_eq) = dest_app_res(tp, p2, "ctrl g")?;
        let k_eq_num = prove_cf_unary_eq_num(tp, prov, num, code_k);
        let guard_rw = tp.app2_eq(eq_nat_c, op_eq, k_eq_num);
        if code_k == u32::from(op_code) {
            let num_k = mk_cf_num(tp.arena_mut(), u64::from(code_k));
            let rk = tp.refl(num_k);
            let gh = tp.eq_mp_rev(guard_rw, rk);
            let ct = checker_forge::proof_helpers::cond_if_true(
                tp, l, cr_ty, guard_eq, then_br, else_br, gh,
            );
            cur_eq = tp.trans(cur_eq, ct);
            opk_tm = then_br;
            break;
        } else {
            let neq = prove_cf_neq(tp, prov, num, u64::from(op_code), u64::from(code_k))?;
            let a_g = tp.assume(guard_eq);
            let g_mp = tp.eq_mp(guard_rw, a_g);
            let fls = tp.not_elim(l, neq, g_mp);
            let ng = tp.not_intro(l, guard_eq, fls);
            let cf = cond_if_false(tp, l, cr_ty, guard_eq, then_br, else_br, ng);
            cur_eq = tp.trans(cur_eq, cf);
        }
    }

    let (p1, trap_tm) = dest_app_res(tp, opk_tm, "ldt trap")?;
    let (p2, cont_tm) = dest_app_res(tp, p1, "ldt cont")?;
    let (_, ok_tm) = dest_app_res(tp, p2, "ldt ok")?;

    let hi_t = mk_snd(tp.arena_mut(), bb, bb, vw);
    let b2_t = mk_fst(tp.arena_mut(), byte, byte, hi_t);
    let b3_t = mk_snd(tp.arena_mut(), byte, byte, hi_t);
    let fa_raw = tp.arena_mut().mk_app(btn, b2_t);
    let fb_raw = tp.arena_mut().mk_app(btn, b3_t);

    let fa_v = word_bytes[2];
    let fb_v = word_bytes[3];
    let btn_fa = prove_cf_byte_to_nat(tp, prov, num, fa_v);
    let ap_fa = tp.app_eq(btn, e_b2);
    let fa_eq = tp.trans(ap_fa, btn_fa);
    let btn_fb = prove_cf_byte_to_nat(tp, prov, num, fb_v);
    let ap_fb = tp.app_eq(btn, e_b3);
    let fb_eq = tp.trans(ap_fb, btn_fb);
    let w_u: u32 = match op_code {
        OP_LOAD8 => 1,
        OP_LOAD32 => 4,
        _ => 8,
    };
    let uw_eq = prove_cf_unary_eq_num(tp, prov, num, w_u);
    let u_w_tm = mk_nat_lit(tp.arena_mut(), w_u);

    let a_ok = tp.assume(ok_tm);
    let p_inb_raw = tp.conj_r(l, a_ok);
    let rw_inb = rewrite_subterms(tp, p_inb_raw.concl, &[(fa_raw, fa_eq), (fb_raw, fb_eq), (u_w_tm, uw_eq)])?;
    let p_inb_norm = tp.eq_mp(rw_inb, p_inb_raw);
    let fls = tp.not_elim(l, p_ninb, p_inb_norm);
    let nok = tp.not_intro(l, ok_tm, fls);
    let cf_ok = cond_if_false(tp, l, cr_ty, ok_tm, cont_tm, trap_tm, nok);
    let ctrl_fin = tp.trans(cur_eq, cf_ok);

    let st = mk_vm_state(tp.arena_mut(), vregs, pc_tm, vmem, vro);
    let ns_r = ref_core(core, tp, steps.step_nonstore_unf)?;
    let ns_i = tp.inst_term(ns_r, vec![(0, w32, vw), (1, st_ty, st)]);
    let ns_done = reduce_nonstore_halt_trap(tp, prov, ns_i, ctrl_fin)?;
    Ok(tp.trans(s_disp, ns_done))
}

#[allow(clippy::too_many_arguments)]
fn prove_ro_straight_or_branch(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    code: &[u8],
    start_pc: usize,
    target_pc: usize,
    reject_pc: usize,
    fallback_pc: usize,
    sink_reject_h: Hash,
    sink_fallback_h: Hash,
    memo: &mut HashMap<usize, Hash>,
    label_prefix: &str,
) -> Result<Hash, String> {
    if let Some(&h) = memo.get(&start_pc) {
        return Ok(h);
    }
    let prov = &bundle.chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let num = &bundle.num;
    let vm = &bundle.vm;

    if start_pc == target_pc {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let mem_ty = a.ty_fun(nat, byte);
        let vmem0 = a.mk_fvar(0, mem_ty);
        let vro0 = a.mk_fvar(1, nat);
        let vg = a.mk_fvar(2, b);
        let inv = mk_inv_mem_ro(&mut a, vmem0, vro0);
        let prog = ProgTreeNode::build(&mut a, code)?;
        let tgt_pc_tm = mk_cf_num(&mut a, target_pc as u64);
        let tgt_tm = mk_cf_safe(&mut a, prog.term(), tgt_pc_tm, inv, vg);
        let mut tp = TheoryProof::new(&mut a);
        let a_t = tp.assume(tgt_tm);
        let _ = tp.disch(l, tgt_tm, a_t);
        let h = admit_tp(core, &tp, &format!("{label_prefix}_tgt{target_pc}"))?;
        memo.insert(start_pc, h);
        return Ok(h);
    }

    if start_pc == reject_pc || start_pc == fallback_pc {
        let sink_h = if start_pc == reject_pc {
            sink_reject_h
        } else {
            sink_fallback_h
        };
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let mem_ty = a.ty_fun(nat, byte);
        let vmem0 = a.mk_fvar(0, mem_ty);
        let vro0 = a.mk_fvar(1, nat);
        let vg = a.mk_fvar(2, b);
        let inv = mk_inv_mem_ro(&mut a, vmem0, vro0);
        let prog = ProgTreeNode::build(&mut a, code)?;
        let tgt_pc_tm = mk_cf_num(&mut a, target_pc as u64);
        let tgt_tm = mk_cf_safe(&mut a, prog.term(), tgt_pc_tm, inv, vg);
        let mut tp = TheoryProof::new(&mut a);
        let si = inst_sink_as_inv(core, &mut tp, bundle, prog.term(), start_pc, sink_h, inv, vg)?;
        let _ = tp.disch(l, tgt_tm, si);
        let h = admit_tp(core, &tp, &format!("{label_prefix}_sink{start_pc}"))?;
        memo.insert(start_pc, h);
        return Ok(h);
    }

    let off = start_pc * 4;
    let op = code[off];
    let dst = code[off + 1];
    let fa = code[off + 2];
    let fb = code[off + 3];
    let imm16 = u16::from_le_bytes([fa, fb]);

    let succ_hs: Vec<Hash> = match op {
        OP_HALT => Vec::new(),
        OP_JMP => vec![prove_ro_straight_or_branch(
            core, bundle, code, usize::from(imm16), target_pc, reject_pc, fallback_pc,
            sink_reject_h, sink_fallback_h, memo, label_prefix,
        )?],
        OP_JZ => {
            let h_t = prove_ro_straight_or_branch(
                core, bundle, code, usize::from(imm16), target_pc, reject_pc, fallback_pc,
                sink_reject_h, sink_fallback_h, memo, label_prefix,
            )?;
            let h_f = prove_ro_straight_or_branch(
                core, bundle, code, start_pc + 1, target_pc, reject_pc, fallback_pc,
                sink_reject_h, sink_fallback_h, memo, label_prefix,
            )?;
            vec![h_t, h_f]
        }
        _ => vec![prove_ro_straight_or_branch(
            core, bundle, code, start_pc + 1, target_pc, reject_pc, fallback_pc,
            sink_reject_h, sink_fallback_h, memo, label_prefix,
        )?],
    };

    let mut a = TheoryArena::new();
    register_cf_vm_sigs(&mut a);
    let b = a.ty_bool();
    let nat = ty_nat(&mut a);
    let bv = ty_bv64(&mut a);
    let byte = ty_byte(&mut a);
    let prog_ty = ty_prog(&mut a);
    let inv_ty = ty_cf_inv(&mut a);
    let regs_ty = a.ty_fun(nat, bv);
    let mem_ty = a.ty_fun(nat, byte);
    let vmem0 = a.mk_fvar(0, mem_ty);
    let vro0 = a.mk_fvar(1, nat);
    let vg = a.mk_fvar(2, b);
    let vregs = a.mk_fvar(30, regs_ty);
    let vmem = a.mk_fvar(31, mem_ty);
    let vro = a.mk_fvar(32, nat);
    let inv = mk_inv_mem_ro(&mut a, vmem0, vro0);
    let prog = ProgTreeNode::build(&mut a, code)?;
    let tgt_pc_tm = mk_cf_num(&mut a, target_pc as u64);
    let tgt_tm = mk_cf_safe(&mut a, prog.term(), tgt_pc_tm, inv, vg);
    let pc_tm = mk_cf_num(&mut a, start_pc as u64);

    let mut tp = TheoryProof::new(&mut a);
    let mut len_cache = HashMap::new();
    let a_tgt = tp.assume(tgt_tm);
    let mut succ_steps = Vec::with_capacity(succ_hs.len());
    for sh in succ_hs {
        let imp = ref_core(core, &mut tp, sh)?;
        succ_steps.push(tp.mp(l, imp, a_tgt));
    }

    let inv_a = mk_app3(tp.arena_mut(), inv, vregs, vmem, vro);
    let res = match op {
        OP_JZ => {
            let pct_tm = mk_cf_num(tp.arena_mut(), u64::from(imm16));
            let pcf_tm = mk_cf_num(tp.arena_mut(), (start_pc + 1) as u64);
            let rn = mk_cf_num(tp.arena_mut(), u64::from(dst));
            let r_tm = tp.arena_mut().mk_app(vregs, rn);
            let rep_c = tp.arena_mut().mk_const0(C_REP_BV64);
            let rep = tp.arena_mut().mk_app(rep_c, r_tm);
            let nz = mk_nat_zero(tp.arena_mut());
            let cond_body = tp.arena_mut().mk_eq_typed(nat, rep, nz);
            let cond_lam =
                mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], cond_body);
            let cond_a = mk_app3(tp.arena_mut(), cond_lam, vregs, vmem, vro);
            let step_eq = prove_vm_step_at_pc_norm(
                core, &mut tp, &bundle.chkvm, num, &bundle.steps, &prog, &mut len_cache, start_pc,
                vregs, vmem, vro, &[],
            )?;
            let bt_c = tp.beta_n(cond_lam, &[vregs, vmem, vro]);
            let (_, _, srhs) = dest_eq_res(&tp, step_eq.concl, "ro jz")?;
            let bt_c_s = tp.sym(bt_c);
            let rw = rewrite_subterms(&mut tp, srhs, &[(cond_body, bt_c_s)])?;
            let step_rw = tp.trans(step_eq, rw);
            let d_step = tp.disch(l, inv_a, step_rw);
            let h_step = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_step);
            let a_inv_t = tp.assume(inv_a);
            let d_t = tp.disch_many(l, &[inv_a, cond_a], a_inv_t);
            let h_t = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_t);
            let nc = mk_c_not(tp.arena_mut(), cond_a);
            let a_inv_f = tp.assume(inv_a);
            let d_f = tp.disch_many(l, &[inv_a, nc], a_inv_f);
            let h_f = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_f);
            kx_prove_safe_step_jz(
                core, &mut tp, bundle, prog.term(), pc_tm, pct_tm, pcf_tm,
                inv, inv, inv, cond_lam, vg, h_step, h_t, h_f, succ_steps[0], succ_steps[1],
            )?
        }
        OP_LOAD8 | OP_LOAD32 | OP_LOAD64 => {
            let w: u64 = match op {
                OP_LOAD8 => 1,
                OP_LOAD32 => 4,
                _ => 8,
            };
            let pc2_tm = mk_cf_num(tp.arena_mut(), (start_pc + 1) as u64);
            let rep_c = tp.arena_mut().mk_const0(C_REP_BV64);
            let rn_fa = mk_cf_num(tp.arena_mut(), u64::from(fa));
            let r_fa = tp.arena_mut().mk_app(vregs, rn_fa);
            let ra = tp.arena_mut().mk_app(rep_c, r_fa);
            let fb_tm = mk_cf_num(tp.arena_mut(), u64::from(fb));
            let ea = mk_nat_add(tp.arena_mut(), ra, fb_tm);
            let w_tm = mk_cf_num(tp.arena_mut(), w);
            let end = mk_nat_add(tp.arena_mut(), ea, w_tm);
            let cap = tp.arena_mut().mk_const0(C_VM_MEM_BYTES);
            let cond_body = mk_nat_le(tp.arena_mut(), end, cap);
            let cond_lam =
                mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], cond_body);
            let cond_a = mk_app3(tp.arena_mut(), cond_lam, vregs, vmem, vro);
            let pos_body = mk_c_and(tp.arena_mut(), inv_a, cond_a);
            let pos_lam =
                mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], pos_body);
            let nc_a = mk_c_not(tp.arena_mut(), cond_a);
            let neg_body = mk_c_and(tp.arena_mut(), inv_a, nc_a);
            let neg_lam =
                mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], neg_body);

            let h_pos = {
                let pa = mk_app3(tp.arena_mut(), pos_lam, vregs, vmem, vro);
                let a_pa = tp.assume(pa);
                let bt_pos = tp.beta_n(pos_lam, &[vregs, vmem, vro]);
                let pair_p = tp.eq_mp(bt_pos, a_pa);
                let p_inv = tp.conj_l(l, pair_p);
                let p_cond_a = tp.conj_r(l, pair_p);
                let bt_c = tp.beta_n(cond_lam, &[vregs, vmem, vro]);
                let p_inb = tp.eq_mp(bt_c, p_cond_a);
                let step_eq = prove_vm_step_at_pc_norm(
                    core, &mut tp, &bundle.chkvm, num, &bundle.steps, &prog, &mut len_cache,
                    start_pc, vregs, vmem, vro, &[p_inb],
                )?;
                let (_, _, srhs) = dest_eq_res(&tp, step_eq.concl, "ld pos")?;
                let (_, st2) = dest_app_res(&tp, srhs, "ld st2")?;
                let (nr_e, _, _, _) = dest_vm_state_fields(&tp, st2, "ld st2")?;
                let nr_lam =
                    mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nr_e);
                let nm_lam =
                    mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], vmem);
                let bt_nr = tp.beta_n(nr_lam, &[vregs, vmem, vro]);
                let bt_nm = tp.beta_n(nm_lam, &[vregs, vmem, vro]);
                let bt_nr_s = tp.sym(bt_nr);
                let bt_nm_s = tp.sym(bt_nm);
                let rw = rewrite_subterms(&mut tp, srhs, &[(nr_e, bt_nr_s), (vmem, bt_nm_s)])?;
                let step_rw = tp.trans(step_eq, rw);
                let d_step = tp.disch(l, pa, step_rw);
                let h_step =
                    tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_step);
                let bt_inv0 = tp.beta_n(inv, &[vregs, vmem, vro]);
                let p_body = tp.eq_mp(bt_inv0, p_inv);
                let nr_a = mk_app3(tp.arena_mut(), nr_lam, vregs, vmem, vro);
                let bt_inv1 = tp.beta_n(inv, &[nr_a, vmem, vro]);
                let p_nv = tp.eq_mp_rev(bt_inv1, p_body);
                let inv_nr = tp.arena_mut().mk_app(inv, nr_a);
                let ap_nm = tp.app_eq(inv_nr, bt_nm_s);
                let r_vro = tp.refl(vro);
                let rw_out = tp.mk_comb(ap_nm, r_vro);
                let p_out = tp.eq_mp(rw_out, p_nv);
                let d_post = tp.disch(l, pa, p_out);
                let h_post =
                    tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_post);
                prove_safe_step_cont(
                    core, &mut tp, bundle, prog.term(), None, pc_tm, pc2_tm,
                    pos_lam, inv, vg, nr_lam, nm_lam, h_step, h_post, succ_steps[0],
                )?
            };
            let h_neg = {
                let na = mk_app3(tp.arena_mut(), neg_lam, vregs, vmem, vro);
                let a_na = tp.assume(na);
                let bt_neg = tp.beta_n(neg_lam, &[vregs, vmem, vro]);
                let pair_n = tp.eq_mp(bt_neg, a_na);
                let p_nc_a = tp.conj_r(l, pair_n);
                let not_c = tp.arena_mut().mk_const0(C_NOT);
                let bt_c = tp.beta_n(cond_lam, &[vregs, vmem, vro]);
                let rw_nc = tp.app_eq(not_c, bt_c);
                let p_ninb = tp.eq_mp(rw_nc, p_nc_a);
                let step_trap = prove_load_oob_trap(
                    core, &mut tp, bundle, &prog, &mut len_cache, start_pc, op, vregs, vmem, vro,
                    p_ninb,
                )?;
                let d_all = tp.disch(l, na, step_trap);
                let h_all =
                    tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_all);
                let shn = ref_core(core, &mut tp, vm.safe_halt_nonaccept)?;
                let trap_tm = tp.arena_mut().mk_const0(C_VM_TRAP);
                let res_ty = ty_vmres(tp.arena_mut());
                let neq_s = ref_core(core, &mut tp, bundle.chkvm.vm_trap_neq_accept)?;
                let shn_i = tp.inst_term(
                    shn,
                    vec![
                        (0, prog_ty, prog.term()),
                        (1, nat, pc_tm),
                        (2, inv_ty, neg_lam),
                        (3, b, vg),
                        (4, res_ty, trap_tm),
                    ],
                );
                tp.mp_many(l, shn_i, &[h_all, neq_s])
            };
            let sc_r = ref_core(core, &mut tp, vm.safe_cases)?;
            let sc_i = tp.inst_term(
                sc_r,
                vec![
                    (0, prog_ty, prog.term()),
                    (1, nat, pc_tm),
                    (2, inv_ty, inv),
                    (3, inv_ty, cond_lam),
                    (4, b, vg),
                ],
            );
            tp.mp_many(l, sc_i, &[h_pos, h_neg])
        }
        _ => {
            let next_pc = if op == OP_JMP {
                usize::from(imm16)
            } else {
                start_pc + 1
            };
            let pc2_tm = mk_cf_num(tp.arena_mut(), next_pc as u64);
            let step_eq = prove_vm_step_at_pc_norm(
                core, &mut tp, &bundle.chkvm, num, &bundle.steps, &prog, &mut len_cache, start_pc,
                vregs, vmem, vro, &[],
            )?;
            let (_, _, srhs) = dest_eq_res(&tp, step_eq.concl, "pure rhs")?;
            let (_, st2) = dest_app_res(&tp, srhs, "pure st2")?;
            let (nr_e, _, _, _) = dest_vm_state_fields(&tp, st2, "pure st2")?;
            let nr_lam =
                mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nr_e);
            let nm_lam =
                mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], vmem);
            let bt_nr = tp.beta_n(nr_lam, &[vregs, vmem, vro]);
            let bt_nm = tp.beta_n(nm_lam, &[vregs, vmem, vro]);
            let bt_nr_s = tp.sym(bt_nr);
            let bt_nm_s = tp.sym(bt_nm);
            let rw = rewrite_subterms(&mut tp, srhs, &[(nr_e, bt_nr_s), (vmem, bt_nm_s)])?;
            let step_rw = tp.trans(step_eq, rw);
            let d_step = tp.disch(l, inv_a, step_rw);
            let h_step = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_step);
            let a_inv = tp.assume(inv_a);
            let bt_inv0 = tp.beta_n(inv, &[vregs, vmem, vro]);
            let p_body = tp.eq_mp(bt_inv0, a_inv);
            let nr_a = mk_app3(tp.arena_mut(), nr_lam, vregs, vmem, vro);
            let bt_inv1 = tp.beta_n(inv, &[nr_a, vmem, vro]);
            let p_nv = tp.eq_mp_rev(bt_inv1, p_body);
            let inv_nr = tp.arena_mut().mk_app(inv, nr_a);
            let ap_nm = tp.app_eq(inv_nr, bt_nm_s);
            let r_vro = tp.refl(vro);
            let rw_out = tp.mk_comb(ap_nm, r_vro);
            let p_out = tp.eq_mp(rw_out, p_nv);
            let d_post = tp.disch(l, inv_a, p_out);
            let h_post = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_post);
            prove_safe_step_cont(
                core, &mut tp, bundle, prog.term(), None, pc_tm, pc2_tm,
                inv, inv, vg, nr_lam, nm_lam, h_step, h_post, succ_steps[0],
            )?
        }
    };

    let _ = tp.disch(l, tgt_tm, res);
    let h = admit_tp(core, &tp, &format!("{label_prefix}_pc{start_pc}"))?;
    memo.insert(start_pc, h);
    Ok(h)
}

// ============================================================================
// Top-Level `K_x86_64_eval` `soundness_template(&code)` Proof Synthesizer
// ============================================================================

/// Proves the complete `0x07` `soundness_template(&code)` theorem for `K_x86_64_eval`
/// and verifies it with `verify_soundness_template_exact`.
pub fn prove_kx86_64_soundness(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    ram: &CfRamTheorems,
    kx: &Kx64Compiled,
    pkgs: &Kx64PkgBundle,
) -> Result<Hash, String> {
    let prov = &bundle.chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let num = &bundle.num;
    let vm = &bundle.vm;
    let hoare = &bundle.hoare;
    let code = &kx.compiled.code;

    let mut synth = ProofSynth::new(kx.compiled.code.clone(), 4);
    let sink_reject_h = synth.ensure_sink_safe(core, bundle, kx.reject_pc, false)?;
    let sink_fallback_h = synth.ensure_sink_safe(core, bundle, kx.fallback_pc, true)?;

    let peel_h = admit_byte_peel_lemma(core, bundle)?;
    let peel_step_h = admit_peel_step_lemma(core, bundle, peel_h)?;
    let mut leaf_cache: HashMap<(usize, usize, Vec<u8>), Hash> = HashMap::new();

    // 1. Prove Rule 5.4 `sig + ctx[0..2]` check (`sig_ctx_start_pc .. sig_ctx_end_pc`)
    let (sig_ctx_proof, sig_end_pc_actual) = synth.prove_bytes_eq_chunked(
        core,
        bundle,
        ram,
        &kx.compiled,
        &kx.sig_ctx_spec,
        kx.sig_ctx_start_pc,
        "x64_sig_ctx",
    )?;
    if sig_end_pc_actual != kx.sig_ctx_end_pc {
        return Err(format!(
            "sig_ctx_end_pc mismatch: actual={sig_end_pc_actual} vs recorded={}",
            kx.sig_ctx_end_pc
        ));
    }

    // 2. For each of the 4 corpus cases, prove `tail_proof_i`, `pfb_h`, and `branch_safe_i`!
    let mut branch_safe_hs = Vec::with_capacity(kx.branches.len());
    for br in &kx.branches {
        let i = br.case_idx;
        let (tail_proof, goal_pc_i) = synth.prove_bytes_eq_chunked(
            core,
            bundle,
            ram,
            &kx.compiled,
            &br.tail_spec,
            br.tail_start_pc,
            &format!("x64_tail_{i}"),
        )?;

        let pfb_h = admit_pkg_prov_from_bytes(
            core,
            bundle,
            peel_step_h,
            &mut leaf_cache,
            &pkgs.full_pkg_trees[i],
            sig_ctx_proof.combined_thm,
            tail_proof.combined_thm,
            pkgs.prov_lit_thms[i],
            &format!("x64_pfb_{i}"),
        )?;

        let br_safe_h = {
            let mut a = TheoryArena::new();
            register_kx64_sigs(&mut a);
            let b = a.ty_bool();
            let nat = ty_nat(&mut a);
            let bv = ty_bv64(&mut a);
            let byte = ty_byte(&mut a);
            let bytes = ty_bytes_v2(&mut a);
            let regs_ty = a.ty_fun(nat, bv);
            let mem_ty = a.ty_fun(nat, byte);
            let vh = a.mk_fvar(0, bytes);
            let vp = a.mk_fvar(1, bytes);
            let vc = a.mk_fvar(2, bytes);
            let vregs = a.mk_fvar(30, regs_ty);
            let vmem = a.mk_fvar(31, mem_ty);
            let vro = a.mk_fvar(32, nat);

            let env_tm = mk_pack_env(&mut a, vh, vp, vc);
            let init_c = a.mk_const0(C_VM_INIT_STATE);
            let st0 = a.mk_app(init_c, env_tm);
            let mr_ty = ty_pair(&mut a, mem_ty, nat);
            let pmr_ty = ty_pair(&mut a, nat, mr_ty);
            let s1 = mk_snd(&mut a, regs_ty, pmr_ty, st0);
            let s2 = mk_snd(&mut a, nat, mr_ty, s1);
            let mem0_tm = mk_fst(&mut a, mem_ty, nat, s2);
            let ro0_tm = mk_snd(&mut a, mem_ty, nat, s2);
            let inv = mk_inv_mem_ro(&mut a, mem0_tm, ro0_tm);
            let goal_tm = mk_prov_holw_v2(&mut a, vp);

            let bl_c = a.mk_const0(C_BYTES_LEN);
            let len_vh = a.mk_app(bl_c, vh);
            let n128_c = a.mk_const0(C_N128);
            let h_lh = a.mk_eq_typed(nat, len_vh, n128_c);
            let len_env = a.mk_app(bl_c, env_tm);
            let max_env_c = a.mk_const0(C_MAX_CHK_ENV);
            let h_env_le = mk_nat_le(&mut a, len_env, max_env_c);
            let prog = ProgTreeNode::build(&mut a, code)?;

            let mut tp = TheoryProof::new(&mut a);
            let mut len_cache = HashMap::new();
            let sig_comb_r = ref_core(core, &mut tp, sig_ctx_proof.combined_thm)?;
            let sig_comb_i =
                tp.inst_term(sig_comb_r, vec![(0, mem_ty, mem0_tm), (1, nat, ro0_tm), (2, b, goal_tm)]);
            let h_pre_tm = extract_comb_pred(&tp, sig_comb_i, "br pre")?;
            let tail_comb_r = ref_core(core, &mut tp, tail_proof.combined_thm)?;
            let tail_comb_i =
                tp.inst_term(tail_comb_r, vec![(0, mem_ty, mem0_tm), (1, nat, ro0_tm), (2, b, goal_tm)]);
            let h_tail_tm = extract_comb_pred(&tp, tail_comb_i, "br tail")?;

            let a_lh = tp.assume(h_lh);
            let a_env_le = tp.assume(h_env_le);
            let a_pre = tp.assume(h_pre_tm);

            let n128_tm = mk_cf_num(tp.arena_mut(), 128);
            let n_full = mk_cf_num(tp.arena_mut(), br.full_claim_len);
            let l32_c = tp.arena_mut().mk_const0(C_MEM_LOAD32);
            let l32_128 = mk_app2(tp.arena_mut(), l32_c, mem0_tm, n128_tm);
            let eq_l32_full = tp.arena_mut().mk_eq_typed(nat, l32_128, n_full);
            let inv_a = mk_app3(tp.arena_mut(), inv, vregs, vmem, vro);

            let h_at_tail_start_imp = {
                let a_l32 = tp.assume(eq_l32_full);
                let pcl = ref_core(core, &mut tp, vm.pack_env_load32_claim_len)?;
                let pcl_i = tp.inst_term(pcl, vec![(0, bytes, vh), (1, bytes, vp), (2, bytes, vc)]);
                let pcl_mp = tp.mp_many(l, pcl_i, &[a_lh, a_env_le]);
                let pcl_s = tp.sym(pcl_mp);
                let lp_eq = tp.trans(pcl_s, a_l32);
                let a_tail = tp.assume(h_tail_tm);
                let pfb_r = ref_core(core, &mut tp, pfb_h)?;
                let pfb_i = tp.inst_term(pfb_r, vec![(3, mem_ty, mem0_tm)]);
                let r_m0 = tp.refl(mem0_tm);
                let h_goal_raw = tp.mp_many(l, pfb_i, &[a_lh, lp_eq, r_m0, a_pre, a_tail]);
                let d_goal = tp.disch(l, inv_a, h_goal_raw);
                let h_goal =
                    tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_goal);
                let goal_pc_tm = mk_cf_num(tp.arena_mut(), goal_pc_i as u64);
                let h_safe_goal = prove_safe_goal_at(
                    core, &mut tp, bundle, prog.term(), goal_pc_tm, inv, goal_tm, h_goal,
                )?;
                let d_tail = tp.disch(l, h_tail_tm, h_safe_goal);
                let h_at_ts = tp.mp(l, tail_comb_i, d_tail);
                tp.disch(l, eq_l32_full, h_at_ts)
            };

            let r_b = kx.compiled.reg_of(V_B).ok_or_else(|| "missing V_B".to_string())?;
            let r_c = kx.compiled.reg_of(V_C).ok_or_else(|| "missing V_C".to_string())?;
            let r_d = kx.compiled.reg_of(V_D).ok_or_else(|| "missing V_D".to_string())?;
            let eq_pc = br.len_guard_jz_pc - 1;
            let eq_w = kx.compiled.instr_at(eq_pc).ok_or_else(|| "missing eq_pc".to_string())?;
            if eq_w[0] != OP_EQ {
                return Err(format!("expected OP_EQ at pc {eq_pc}, got {}", eq_w[0]));
            }
            let r_imm = eq_w[3];
            let pc0 = br.branch_start_pc;
            let pc1 = pc0 + 1;

            let rnb = mk_cf_num(tp.arena_mut(), u64::from(r_b));
            let rnc = mk_cf_num(tp.arena_mut(), u64::from(r_c));
            let rnd = mk_cf_num(tp.arena_mut(), u64::from(r_d));
            let rni = mk_cf_num(tp.arena_mut(), u64::from(r_imm));
            let n0_tm = mk_cf_num(tp.arena_mut(), 0);
            let bv_zero = mk_bv64_of_nat(tp.arena_mut(), n0_tm);
            let bv_l32 = mk_bv64_of_nat(tp.arena_mut(), l32_128);
            let bv_full = mk_bv64_of_nat(tp.arena_mut(), n_full);
            let nz = mk_nat_zero(tp.arena_mut());
            let n1 = mk_nat_suc(tp.arena_mut(), nz);
            let cond_nat = mk_c_cond(tp.arena_mut(), nat, eq_l32_full, n1, nz);
            let cond01_bv = mk_bv64_of_nat(tp.arena_mut(), cond_nat);

            let inv_surv = {
                let body = mk_c_and(tp.arena_mut(), inv_a, eq_l32_full);
                mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], body)
            };
            let inv_eq = {
                let rd_tm = tp.arena_mut().mk_app(vregs, rnd);
                let eq_rd = tp.arena_mut().mk_eq_typed(bv, rd_tm, cond01_bv);
                let body = mk_c_and(tp.arena_mut(), inv_a, eq_rd);
                mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], body)
            };
            let inv_1 = {
                let rc_tm = tp.arena_mut().mk_app(vregs, rnc);
                let eq_rc = tp.arena_mut().mk_eq_typed(bv, rc_tm, bv_l32);
                let body = mk_c_and(tp.arena_mut(), inv_a, eq_rc);
                mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], body)
            };
            let inv_2 = {
                let i1_a = mk_app3(tp.arena_mut(), inv_1, vregs, vmem, vro);
                let ri_tm = tp.arena_mut().mk_app(vregs, rni);
                let eq_ri = tp.arena_mut().mk_eq_typed(bv, ri_tm, bv_full);
                let body = mk_c_and(tp.arena_mut(), i1_a, eq_ri);
                mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], body)
            };
            let inv_0 = {
                let rb_tm = tp.arena_mut().mk_app(vregs, rnb);
                let eq_rb = tp.arena_mut().mk_eq_typed(bv, rb_tm, bv_zero);
                let body = mk_c_and(tp.arena_mut(), inv_a, eq_rb);
                mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], body)
            };

            let h_surv_safe = {
                let ts_tm = mk_cf_num(tp.arena_mut(), br.tail_start_pc as u64);
                let sa = mk_app3(tp.arena_mut(), inv_surv, vregs, vmem, vro);
                let a_sa = tp.assume(sa);
                let bt_s = tp.beta_n(inv_surv, &[vregs, vmem, vro]);
                let p_s = tp.eq_mp(bt_s, a_sa);
                let d_s = tp.disch(l, sa, p_s);
                let h_split =
                    tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_s);
                prove_safe_extract_prop(
                    core, &mut tp, bundle, prog.term(), ts_tm, inv_surv, inv, eq_l32_full, goal_tm,
                    h_split, h_at_tail_start_imp,
                )?
            };

            let h_rej = inst_sink_as_inv(
                core, &mut tp, bundle, prog.term(), kx.reject_pc, sink_reject_h, inv, goal_tm,
            )?;

            let h_at_jz = {
                let rep_c = tp.arena_mut().mk_const0(C_REP_BV64);
                let rd_tm = tp.arena_mut().mk_app(vregs, rnd);
                let rep_rd = mk_nat_of_bv64(tp.arena_mut(), rd_tm);
                let c_body = tp.arena_mut().mk_eq_typed(nat, rep_rd, nz);
                let c_lam =
                    mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], c_body);
                let app = mk_app3(tp.arena_mut(), inv_eq, vregs, vmem, vro);
                let c_app = mk_app3(tp.arena_mut(), c_lam, vregs, vmem, vro);
                let nc_app = mk_c_not(tp.arena_mut(), c_app);
                let step_eq = prove_vm_step_at_pc_norm(
                    core, &mut tp, &bundle.chkvm, num, &bundle.steps, &prog, &mut len_cache,
                    br.len_guard_jz_pc, vregs, vmem, vro, &[],
                )?;
                let (_, _, srhs) = dest_eq_res(&tp, step_eq.concl, "lg jz")?;
                let bt_c = tp.beta_n(c_lam, &[vregs, vmem, vro]);
                let bt_c_s = tp.sym(bt_c);
                let rw = rewrite_subterms(&mut tp, srhs, &[(c_body, bt_c_s)])?;
                let step_rw = tp.trans(step_eq, rw);
                let d_step = tp.disch(l, app, step_rw);
                let h_step =
                    tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_step);
                let h_t = {
                    let a_app = tp.assume(app);
                    let bt_eq = tp.beta_n(inv_eq, &[vregs, vmem, vro]);
                    let b_app = tp.eq_mp(bt_eq, a_app);
                    let p_inv = tp.conj_l(l, b_app);
                    let d_t = tp.disch_many(l, &[app, c_app], p_inv);
                    tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_t)
                };
                let h_f = {
                    let a_app = tp.assume(app);
                    let a_nc = tp.assume(nc_app);
                    let bt_eq = tp.beta_n(inv_eq, &[vregs, vmem, vro]);
                    let b_app = tp.eq_mp(bt_eq, a_app);
                    let p_inv = tp.conj_l(l, b_app);
                    let p_rd = tp.conj_r(l, b_app);
                    let not_c = tp.arena_mut().mk_const0(C_NOT);
                    let eq_c = tp.arena_mut().mk_const(CONST_EQ, vec![nat]);
                    let rw_nc1 = tp.app_eq(not_c, bt_c);
                    let nz_raw = tp.eq_mp(rw_nc1, a_nc);
                    let ap_rep = tp.app_eq(rep_c, p_rd);
                    let r_nz = tp.refl(nz);
                    let eq_rw = tp.app2_eq(eq_c, ap_rep, r_nz);
                    let not_rw = tp.app_eq(not_c, eq_rw);
                    let nz_01 = tp.eq_mp(not_rw, nz_raw);
                    let bnz = ref_core(core, &mut tp, hoare.bv64_cond01_nz)?;
                    let bnz_i = tp.inst_term(bnz, vec![(0, b, eq_l32_full)]);
                    let p_eq = tp.mp(l, bnz_i, nz_01);
                    let cj = tp.conj(l, p_inv, p_eq);
                    let bt_sv = tp.beta_n(inv_surv, &[vregs, vmem, vro]);
                    let p_s = tp.eq_mp_rev(bt_sv, cj);
                    let d_f = tp.disch_many(l, &[app, nc_app], p_s);
                    tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_f)
                };
                let jz_pc_tm = mk_cf_num(tp.arena_mut(), br.len_guard_jz_pc as u64);
                let rej_pc_tm = mk_cf_num(tp.arena_mut(), kx.reject_pc as u64);
                let ts_pc_tm = mk_cf_num(tp.arena_mut(), br.tail_start_pc as u64);
                kx_prove_safe_step_jz(
                    core, &mut tp, bundle, prog.term(), jz_pc_tm, rej_pc_tm, ts_pc_tm,
                    inv_eq, inv, inv_surv, c_lam, goal_tm, h_step, h_t, h_f, h_rej, h_surv_safe,
                )?
            };

            let h_at_eq = {
                let step_eq = prove_vm_step_at_pc_norm(
                    core, &mut tp, &bundle.chkvm, num, &bundle.steps, &prog, &mut len_cache, eq_pc,
                    vregs, vmem, vro, &[],
                )?;
                let (_, _, srhs) = dest_eq_res(&tp, step_eq.concl, "lg eq")?;
                let (_, st2) = dest_app_res(&tp, srhs, "lg eq st")?;
                let (nr_e, pc2_tm, nm_e, _) = dest_vm_state_fields(&tp, st2, "lg eq f")?;
                let (_, eq_bv_tm) = dest_app_res(&tp, nr_e, "lg eq bv")?;
                let app = mk_app3(tp.arena_mut(), inv_2, vregs, vmem, vro);
                let a_app = tp.assume(app);
                let bt_i2 = tp.beta_n(inv_2, &[vregs, vmem, vro]);
                let b2 = tp.eq_mp(bt_i2, a_app);
                let p_ri = tp.conj_r(l, b2);
                let p_i1 = tp.conj_l(l, b2);
                let bt_i1 = tp.beta_n(inv_1, &[vregs, vmem, vro]);
                let b1 = tp.eq_mp(bt_i1, p_i1);
                let p_inv = tp.conj_l(l, b1);
                let p_rc = tp.conj_r(l, b1);

                let l32_r = ref_core(core, &mut tp, hoare.mem_load32_lt_p32)?;
                let l32_lt_p32 = tp.inst_term(l32_r, vec![(0, mem_ty, mem0_tm), (1, nat, n128_tm)]);
                let p32_eq = ref_core(core, &mut tp, num.pow2_32_eq_num)?;
                let p64_eq = ref_core(core, &mut tp, num.pow2_64_eq_num)?;
                let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
                let r_l32 = tp.refl(l32_128);
                let rw_p32 = tp.app2_eq(lt_c, r_l32, p32_eq);
                let l32_lt_n = tp.eq_mp(rw_p32, l32_lt_p32);
                let p32_lt_63 = prove_cf_lt(&mut tp, prov, num, 1u64 << 32, 1u64 << 63)?;
                let p63_lt_64 = {
                    let le = prove_cf_le(&mut tp, prov, num, 1u64 << 63, u64::MAX)?;
                    let lsi = ref_core(core, &mut tp, prov.nat_lt_suc_iff)?;
                    let p63_tm = mk_cf_num(tp.arena_mut(), 1u64 << 63);
                    let max_tm = mk_cf_num(tp.arena_mut(), u64::MAX);
                    let lsi_i = tp.inst_term(lsi, vec![(0, nat, p63_tm), (1, nat, max_tm)]);
                    let s1 = tp.eq_mp_rev(lsi_i, le);
                    let r_p63 = tp.refl(p63_tm);
                    let suc_max = prove_cf_suc(&mut tp, prov, num, u64::MAX);
                    let rw_64 = tp.app2_eq(lt_c, r_p63, suc_max);
                    tp.eq_mp(rw_64, s1)
                };
                let nlt = ref_core(core, &mut tp, vm.nat_lt_trans)?;
                let (_, _, p64_n) = dest_eq_res(&tp, p64_eq.concl, "p64n")?;
                let p32_tm = mk_cf_num(tp.arena_mut(), 1u64 << 32);
                let p63_tm = mk_cf_num(tp.arena_mut(), 1u64 << 63);
                let nlt_1 = tp.inst_term(nlt, vec![(0, nat, l32_128), (1, nat, p32_tm), (2, nat, p63_tm)]);
                let lt_63 = tp.mp_many(l, nlt_1, &[l32_lt_n, p32_lt_63]);
                let nlt_2 = tp.inst_term(nlt, vec![(0, nat, l32_128), (1, nat, p63_tm), (2, nat, p64_n)]);
                let lt_64_n = tp.mp_many(l, nlt_2, &[lt_63, p63_lt_64]);
                let rw_p64 = tp.app2_eq(lt_c, r_l32, p64_eq);
                let lt_64 = tp.eq_mp_rev(rw_p64, lt_64_n);
                let rep_c = tp.arena_mut().mk_const0(C_REP_BV64);
                let rep_id_r = ref_core(core, &mut tp, vm.bv64_rep_of_nat_lt)?;
                let rep_id_i = tp.inst_term(rep_id_r, vec![(0, nat, l32_128)]);
                let l32_id = tp.mp(l, rep_id_i, lt_64);
                let ap_rc = tp.app_eq(rep_c, p_rc);
                let rep_rc = tp.trans(ap_rc, l32_id);
                let id_full = prove_bv64_of_num_id(core, &mut tp, bundle, br.full_claim_len)?;
                let ap_ri = tp.app_eq(rep_c, p_ri);
                let rep_ri = tp.trans(ap_ri, id_full);
                let (_, r1_tm, _) = dest_eq_res(&tp, rep_rc.concl, "r1")?;
                let (_, ri_tm, _) = dest_eq_res(&tp, rep_ri.concl, "ri")?;
                let rse = ref_core(core, &mut tp, vm.reg_set_eq)?;
                let rse_i = tp.inst_term(rse, vec![(0, regs_ty, vregs), (1, nat, rnd), (2, bv, eq_bv_tm)]);
                let rw_bv = rewrite_subterms(&mut tp, eq_bv_tm, &[(r1_tm, rep_rc), (ri_tm, rep_ri)])?;
                let nr_d = tp.trans(rse_i, rw_bv);

                let bt_i0 = tp.beta_n(inv, &[vregs, vmem, vro]);
                let p_inv_b = tp.eq_mp(bt_i0, p_inv);
                let bt_in = tp.beta_n(inv, &[nr_e, vmem, vro]);
                let p_inv_n = tp.eq_mp_rev(bt_in, p_inv_b);
                let nr_lam =
                    mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nr_e);
                let nm_lam =
                    mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nm_e);
                let bt_nr = tp.beta_n(nr_lam, &[vregs, vmem, vro]);
                let bt_nm = tp.beta_n(nm_lam, &[vregs, vmem, vro]);
                let bt_nr_s = tp.sym(bt_nr);
                let bt_nm_s = tp.sym(bt_nm);
                let rw_s = rewrite_subterms(&mut tp, srhs, &[(nr_e, bt_nr_s), (nm_e, bt_nm_s)])?;
                let step_rw = tp.trans(step_eq, rw_s);
                let d_step = tp.disch(l, app, step_rw);
                let h_step =
                    tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_step);
                let cj_af = tp.conj(l, p_inv_n, nr_d);
                let bt_eq_n = tp.beta_n(inv_eq, &[nr_e, vmem, vro]);
                let p_af = tp.eq_mp_rev(bt_eq_n, cj_af);
                let rw_p1 = tp.app_eq(inv_eq, bt_nr_s);
                let rw_p2 = tp.mk_comb(rw_p1, bt_nm_s);
                let r_vro = tp.refl(vro);
                let rw_p3 = tp.mk_comb(rw_p2, r_vro);
                let p_post = tp.eq_mp(rw_p3, p_af);
                let d_post = tp.disch(l, app, p_post);
                let h_post =
                    tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_post);
                let eq_pc_tm = mk_cf_num(tp.arena_mut(), eq_pc as u64);
                prove_safe_step_cont(
                    core, &mut tp, bundle, prog.term(), None, eq_pc_tm, pc2_tm, inv_2, inv_eq,
                    goal_tm, nr_lam, nm_lam, h_step, h_post, h_at_jz,
                )?
            };

            if eq_pc != pc1 + 2 {
                return Err(format!(
                    "expected 1-instr CONST for full_claim_len={} (pc1={pc1}, eq_pc={eq_pc})",
                    br.full_claim_len
                ));
            }
            let pc2 = pc1 + 1;
            let rse = ref_core(core, &mut tp, vm.reg_set_eq)?;
            let rsn = ref_core(core, &mut tp, vm.reg_set_neq)?;
            let bv_c = tp.arena_mut().mk_const0(C_BV64_OF_NAT);
            let h_at_pc2 = {
                let step_eq = prove_vm_step_at_pc_norm(
                    core, &mut tp, &bundle.chkvm, num, &bundle.steps, &prog, &mut len_cache, pc2,
                    vregs, vmem, vro, &[],
                )?;
                let (_, _, srhs) = dest_eq_res(&tp, step_eq.concl, "lg p2")?;
                let (_, st2) = dest_app_res(&tp, srhs, "lg p2 st")?;
                let (nr_e, pc2_tm, nm_e, _) = dest_vm_state_fields(&tp, st2, "lg p2 f")?;
                let (_, c_bv_raw) = dest_app_res(&tp, nr_e, "lg p2 bv")?;
                let app = mk_app3(tp.arena_mut(), inv_1, vregs, vmem, vro);
                let a_app = tp.assume(app);
                let bt_i1 = tp.beta_n(inv_1, &[vregs, vmem, vro]);
                let b1 = tp.eq_mp(bt_i1, a_app);
                let p_inv = tp.conj_l(l, b1);
                let p_rc = tp.conj_r(l, b1);
                let neq_ci = prove_cf_neq(&mut tp, prov, num, u64::from(r_c), u64::from(r_imm))?;
                let rsn_i = tp.inst_term(
                    rsn,
                    vec![(0, regs_ty, vregs), (1, nat, rni), (2, bv, c_bv_raw), (3, nat, rnc)],
                );
                let rsn_mp = tp.mp(l, rsn_i, neq_ci);
                let nr_c = tp.trans(rsn_mp, p_rc);
                let bt_i0 = tp.beta_n(inv, &[vregs, vmem, vro]);
                let p_inv_b = tp.eq_mp(bt_i0, p_inv);
                let bt_in = tp.beta_n(inv, &[nr_e, vmem, vro]);
                let p_inv_n = tp.eq_mp_rev(bt_in, p_inv_b);
                let cj_i1 = tp.conj(l, p_inv_n, nr_c);
                let bt_i1n = tp.beta_n(inv_1, &[nr_e, vmem, vro]);
                let p_i1_n = tp.eq_mp_rev(bt_i1n, cj_i1);
                let rse_i = tp.inst_term(
                    rse,
                    vec![(0, regs_ty, vregs), (1, nat, rni), (2, bv, c_bv_raw)],
                );
                let mul1 = prove_cf_mul(&mut tp, prov, num, br.full_claim_len, 1);
                let ap_mul = tp.app_eq(bv_c, mul1);
                let nr_i = tp.trans(rse_i, ap_mul);
                let nr_lam =
                    mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nr_e);
                let nm_lam =
                    mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nm_e);
                let bt_nr = tp.beta_n(nr_lam, &[vregs, vmem, vro]);
                let bt_nm = tp.beta_n(nm_lam, &[vregs, vmem, vro]);
                let bt_nr_s = tp.sym(bt_nr);
                let bt_nm_s = tp.sym(bt_nm);
                let rw_s = rewrite_subterms(&mut tp, srhs, &[(nr_e, bt_nr_s), (nm_e, bt_nm_s)])?;
                let step_rw = tp.trans(step_eq, rw_s);
                let d_step = tp.disch(l, app, step_rw);
                let h_step =
                    tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_step);
                let cj_af = tp.conj(l, p_i1_n, nr_i);
                let bt_i2n = tp.beta_n(inv_2, &[nr_e, vmem, vro]);
                let p_af = tp.eq_mp_rev(bt_i2n, cj_af);
                let rw_p1 = tp.app_eq(inv_2, bt_nr_s);
                let rw_p2 = tp.mk_comb(rw_p1, bt_nm_s);
                let r_vro = tp.refl(vro);
                let rw_p3 = tp.mk_comb(rw_p2, r_vro);
                let p_post = tp.eq_mp(rw_p3, p_af);
                let d_post = tp.disch(l, app, p_post);
                let h_post =
                    tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_post);
                let pc2_n = mk_cf_num(tp.arena_mut(), pc2 as u64);
                prove_safe_step_cont(
                    core, &mut tp, bundle, prog.term(), None, pc2_n, pc2_tm, inv_1, inv_2, goal_tm,
                    nr_lam, nm_lam, h_step, h_post, h_at_eq,
                )?
            };

            let h_at_pc1 = {
                let app = mk_app3(tp.arena_mut(), inv_0, vregs, vmem, vro);
                let a_app = tp.assume(app);
                let bt_i0 = tp.beta_n(inv_0, &[vregs, vmem, vro]);
                let b0 = tp.eq_mp(bt_i0, a_app);
                let p_inv = tp.conj_l(l, b0);
                let p_rb = tp.conj_r(l, b0);
                let bt_iv = tp.beta_n(inv, &[vregs, vmem, vro]);
                let b_inv = tp.eq_mp(bt_iv, p_inv);
                let eq_m = tp.conj_l(l, b_inv);
                let eq_ro = tp.conj_r(l, b_inv);
                let rep_c = tp.arena_mut().mk_const0(C_REP_BV64);
                let id_0 = prove_bv64_of_num_id(core, &mut tp, bundle, 0)?;
                let ap_rb = tp.app_eq(rep_c, p_rb);
                let rep_rb = tp.trans(ap_rb, id_0);
                let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
                let r_128 = tp.refl(n128_tm);
                let ap_ea = tp.app2_eq(add_c, rep_rb, r_128);
                let add_0_128 = prove_cf_add(&mut tp, prov, num, 0, 128);
                let ea_eq = tp.trans(ap_ea, add_0_128);
                let n4_tm = mk_cf_num(tp.arena_mut(), 4);
                let r_4 = tp.refl(n4_tm);
                let ap_end = tp.app2_eq(add_c, ea_eq, r_4);
                let add_128_4 = prove_cf_add(&mut tp, prov, num, 128, 4);
                let end_eq = tp.trans(ap_end, add_128_4);
                let cap_eq = ref_core(core, &mut tp, num.vm_mem_bytes_eq_num)?;
                let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
                let le_132 = prove_cf_le(&mut tp, prov, num, 132, holw_sdk::v2::VM_MEM_BYTES as u64)?;
                let rw_inb = tp.app2_eq(le_c, end_eq, cap_eq);
                let inb = tp.eq_mp_rev(rw_inb, le_132);
                let step_eq = prove_vm_step_at_pc_norm(
                    core, &mut tp, &bundle.chkvm, num, &bundle.steps, &prog, &mut len_cache, pc1,
                    vregs, vmem, vro, &[inb],
                )?;
                let (_, _, srhs) = dest_eq_res(&tp, step_eq.concl, "lg p1")?;
                let (_, st2) = dest_app_res(&tp, srhs, "lg p1 st")?;
                let (nr_e, pc2_tm, nm_e, _) = dest_vm_state_fields(&tp, st2, "lg p1 f")?;
                let (_, ld_bv) = dest_app_res(&tp, nr_e, "lg p1 bv")?;
                let l32_rw = tp.app2_eq(l32_c, eq_m, ea_eq);
                let rse_i = tp.inst_term(
                    rse,
                    vec![(0, regs_ty, vregs), (1, nat, rnc), (2, bv, ld_bv)],
                );
                let ap_l32 = tp.app_eq(bv_c, l32_rw);
                let nr_c = tp.trans(rse_i, ap_l32);
                let cj_mr = tp.conj(l, eq_m, eq_ro);
                let bt_in = tp.beta_n(inv, &[nr_e, vmem, vro]);
                let p_inv_n = tp.eq_mp_rev(bt_in, cj_mr);
                let nr_lam =
                    mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nr_e);
                let nm_lam =
                    mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nm_e);
                let bt_nr = tp.beta_n(nr_lam, &[vregs, vmem, vro]);
                let bt_nm = tp.beta_n(nm_lam, &[vregs, vmem, vro]);
                let bt_nr_s = tp.sym(bt_nr);
                let bt_nm_s = tp.sym(bt_nm);
                let rw_s = rewrite_subterms(&mut tp, srhs, &[(nr_e, bt_nr_s), (nm_e, bt_nm_s)])?;
                let step_rw = tp.trans(step_eq, rw_s);
                let d_step = tp.disch(l, app, step_rw);
                let h_step =
                    tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_step);
                let cj_af = tp.conj(l, p_inv_n, nr_c);
                let bt_i1n = tp.beta_n(inv_1, &[nr_e, vmem, vro]);
                let p_af = tp.eq_mp_rev(bt_i1n, cj_af);
                let rw_p1 = tp.app_eq(inv_1, bt_nr_s);
                let rw_p2 = tp.mk_comb(rw_p1, bt_nm_s);
                let r_vro = tp.refl(vro);
                let rw_p3 = tp.mk_comb(rw_p2, r_vro);
                let p_post = tp.eq_mp(rw_p3, p_af);
                let d_post = tp.disch(l, app, p_post);
                let h_post =
                    tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_post);
                let pc1_n = mk_cf_num(tp.arena_mut(), pc1 as u64);
                prove_safe_step_cont(
                    core, &mut tp, bundle, prog.term(), None, pc1_n, pc2_tm, inv_0, inv_1, goal_tm,
                    nr_lam, nm_lam, h_step, h_post, h_at_pc2,
                )?
            };

            let h_at_pc0 = {
                let step_eq = prove_vm_step_at_pc_norm(
                    core, &mut tp, &bundle.chkvm, num, &bundle.steps, &prog, &mut len_cache, pc0,
                    vregs, vmem, vro, &[],
                )?;
                let (_, _, srhs) = dest_eq_res(&tp, step_eq.concl, "lg p0")?;
                let (_, st2) = dest_app_res(&tp, srhs, "lg p0 st")?;
                let (nr_e, pc2_tm, nm_e, _) = dest_vm_state_fields(&tp, st2, "lg p0 f")?;
                let (_, c_bv_raw) = dest_app_res(&tp, nr_e, "lg p0 bv")?;
                let a_inv = tp.assume(inv_a);
                let bt_iv = tp.beta_n(inv, &[vregs, vmem, vro]);
                let p_iv = tp.eq_mp(bt_iv, a_inv);
                let bt_in = tp.beta_n(inv, &[nr_e, vmem, vro]);
                let p_inv_n = tp.eq_mp_rev(bt_in, p_iv);
                let rse_i = tp.inst_term(
                    rse,
                    vec![(0, regs_ty, vregs), (1, nat, rnb), (2, bv, c_bv_raw)],
                );
                let mul0 = prove_cf_mul(&mut tp, prov, num, 0, 1);
                let ap_mul0 = tp.app_eq(bv_c, mul0);
                let nr_b = tp.trans(rse_i, ap_mul0);
                let nr_lam =
                    mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nr_e);
                let nm_lam =
                    mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nm_e);
                let bt_nr = tp.beta_n(nr_lam, &[vregs, vmem, vro]);
                let bt_nm = tp.beta_n(nm_lam, &[vregs, vmem, vro]);
                let bt_nr_s = tp.sym(bt_nr);
                let bt_nm_s = tp.sym(bt_nm);
                let rw_s = rewrite_subterms(&mut tp, srhs, &[(nr_e, bt_nr_s), (nm_e, bt_nm_s)])?;
                let step_rw = tp.trans(step_eq, rw_s);
                let d_step = tp.disch(l, inv_a, step_rw);
                let h_step =
                    tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_step);
                let cj_af = tp.conj(l, p_inv_n, nr_b);
                let bt_i0n = tp.beta_n(inv_0, &[nr_e, vmem, vro]);
                let p_af = tp.eq_mp_rev(bt_i0n, cj_af);
                let rw_p1 = tp.app_eq(inv_0, bt_nr_s);
                let rw_p2 = tp.mk_comb(rw_p1, bt_nm_s);
                let r_vro = tp.refl(vro);
                let rw_p3 = tp.mk_comb(rw_p2, r_vro);
                let p_post = tp.eq_mp(rw_p3, p_af);
                let d_post = tp.disch(l, inv_a, p_post);
                let h_post =
                    tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_post);
                let pc0_n = mk_cf_num(tp.arena_mut(), pc0 as u64);
                prove_safe_step_cont(
                    core, &mut tp, bundle, prog.term(), None, pc0_n, pc2_tm, inv, inv_0, goal_tm,
                    nr_lam, nm_lam, h_step, h_post, h_at_pc1,
                )?
            };

            let _ = tp.disch_many(l, &[h_lh, h_env_le, h_pre_tm], h_at_pc0);
            admit_tp(core, &tp, &format!("x64_branch_safe_{i}"))?
        };
        branch_safe_hs.push(br_safe_h);
    }

    // 3. Fold tag-dispatch chain backward from `reject_pc` to `dispatch_start_pc`
    let mut cur_disp_h = {
        let mut a = TheoryArena::new();
        register_kx64_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let bv = ty_bv64(&mut a);
        let byte = ty_byte(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let regs_ty = a.ty_fun(nat, bv);
        let mem_ty = a.ty_fun(nat, byte);
        let vh = a.mk_fvar(0, bytes);
        let vp = a.mk_fvar(1, bytes);
        let vc = a.mk_fvar(2, bytes);
        let env_tm = mk_pack_env(&mut a, vh, vp, vc);
        let init_c = a.mk_const0(C_VM_INIT_STATE);
        let st0 = a.mk_app(init_c, env_tm);
        let mr_ty = ty_pair(&mut a, mem_ty, nat);
        let pmr_ty = ty_pair(&mut a, nat, mr_ty);
        let s1 = mk_snd(&mut a, regs_ty, pmr_ty, st0);
        let s2 = mk_snd(&mut a, nat, mr_ty, s1);
        let mem0_tm = mk_fst(&mut a, mem_ty, nat, s2);
        let ro0_tm = mk_snd(&mut a, mem_ty, nat, s2);
        let inv = mk_inv_mem_ro(&mut a, mem0_tm, ro0_tm);
        let goal_tm = mk_prov_holw_v2(&mut a, vp);
        let bl_c = a.mk_const0(C_BYTES_LEN);
        let len_vh = a.mk_app(bl_c, vh);
        let n128_c = a.mk_const0(C_N128);
        let h_lh = a.mk_eq_typed(nat, len_vh, n128_c);
        let len_env = a.mk_app(bl_c, env_tm);
        let max_c = a.mk_const0(C_MAX_CHK_ENV);
        let h_env_le = mk_nat_le(&mut a, len_env, max_c);
        let prog = ProgTreeNode::build(&mut a, code)?;
        let mut tp = TheoryProof::new(&mut a);
        let sig_comb_r = ref_core(core, &mut tp, sig_ctx_proof.combined_thm)?;
        let sig_comb_i =
            tp.inst_term(sig_comb_r, vec![(0, mem_ty, mem0_tm), (1, nat, ro0_tm), (2, b, goal_tm)]);
        let h_pre_tm = extract_comb_pred(&tp, sig_comb_i, "disp end pre")?;
        let si = inst_sink_as_inv(
            core, &mut tp, bundle, prog.term(), kx.reject_pc, sink_reject_h, inv, goal_tm,
        )?;
        let _ = tp.disch_many(l, &[h_lh, h_env_le, h_pre_tm], si);
        admit_tp(core, &tp, "x64_disp_end_rej")?
    };

    for br in kx.branches.iter().rev() {
        let i = br.case_idx;
        let disp_jz_pc = br.branch_start_pc - 1;
        let disp_start = if i == 0 {
            kx.dispatch_start_pc
        } else {
            kx.branches[i - 1].next_branch_pc
        };

        let mut d_memo = HashMap::new();
        let h_tag_imp = prove_ro_straight_or_branch(
            core, bundle, code, disp_start, disp_jz_pc, kx.reject_pc, kx.fallback_pc,
            sink_reject_h, sink_fallback_h, &mut d_memo, &format!("x64_tag_{i}"),
        )?;

        cur_disp_h = {
            let mut a = TheoryArena::new();
            register_kx64_sigs(&mut a);
            let b = a.ty_bool();
            let nat = ty_nat(&mut a);
            let bv = ty_bv64(&mut a);
            let byte = ty_byte(&mut a);
            let bytes = ty_bytes_v2(&mut a);
            let regs_ty = a.ty_fun(nat, bv);
            let mem_ty = a.ty_fun(nat, byte);
            let vh = a.mk_fvar(0, bytes);
            let vp = a.mk_fvar(1, bytes);
            let vc = a.mk_fvar(2, bytes);
            let vregs = a.mk_fvar(30, regs_ty);
            let vmem = a.mk_fvar(31, mem_ty);
            let vro = a.mk_fvar(32, nat);
            let env_tm = mk_pack_env(&mut a, vh, vp, vc);
            let init_c = a.mk_const0(C_VM_INIT_STATE);
            let st0 = a.mk_app(init_c, env_tm);
            let mr_ty = ty_pair(&mut a, mem_ty, nat);
            let pmr_ty = ty_pair(&mut a, nat, mr_ty);
            let s1 = mk_snd(&mut a, regs_ty, pmr_ty, st0);
            let s2 = mk_snd(&mut a, nat, mr_ty, s1);
            let mem0_tm = mk_fst(&mut a, mem_ty, nat, s2);
            let ro0_tm = mk_snd(&mut a, mem_ty, nat, s2);
            let inv = mk_inv_mem_ro(&mut a, mem0_tm, ro0_tm);
            let goal_tm = mk_prov_holw_v2(&mut a, vp);
            let bl_c = a.mk_const0(C_BYTES_LEN);
            let len_vh = a.mk_app(bl_c, vh);
            let n128_c = a.mk_const0(C_N128);
            let h_lh = a.mk_eq_typed(nat, len_vh, n128_c);
            let len_env = a.mk_app(bl_c, env_tm);
            let max_c = a.mk_const0(C_MAX_CHK_ENV);
            let h_env_le = mk_nat_le(&mut a, len_env, max_c);
            let prog = ProgTreeNode::build(&mut a, code)?;

            let mut tp = TheoryProof::new(&mut a);
            let mut len_cache = HashMap::new();
            let sig_comb_r = ref_core(core, &mut tp, sig_ctx_proof.combined_thm)?;
            let sig_comb_i =
                tp.inst_term(sig_comb_r, vec![(0, mem_ty, mem0_tm), (1, nat, ro0_tm), (2, b, goal_tm)]);
            let h_pre_tm = extract_comb_pred(&tp, sig_comb_i, "disp pre")?;
            let a_lh = tp.assume(h_lh);
            let a_env_le = tp.assume(h_env_le);
            let a_pre = tp.assume(h_pre_tm);

            let taken_r = ref_core(core, &mut tp, cur_disp_h)?;
            let h_taken = tp.mp_many(l, taken_r, &[a_lh, a_env_le, a_pre]);
            let fall_r = ref_core(core, &mut tp, branch_safe_hs[i])?;
            let h_fall = tp.mp_many(l, fall_r, &[a_lh, a_env_le, a_pre]);
            let jz_w = kx.compiled.instr_at(disp_jz_pc).ok_or_else(|| "disp jz".to_string())?;
            let r_cond = jz_w[1];
            let rn = mk_cf_num(tp.arena_mut(), u64::from(r_cond));
            let nz = mk_nat_zero(tp.arena_mut());
            let r_cond_tm = tp.arena_mut().mk_app(vregs, rn);
            let rep_rc = mk_nat_of_bv64(tp.arena_mut(), r_cond_tm);
            let c_body = tp.arena_mut().mk_eq_typed(nat, rep_rc, nz);
            let c_lam =
                mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], c_body);
            let inv_a = mk_app3(tp.arena_mut(), inv, vregs, vmem, vro);
            let c_app = mk_app3(tp.arena_mut(), c_lam, vregs, vmem, vro);
            let nc_app = mk_c_not(tp.arena_mut(), c_app);
            let step_eq = prove_vm_step_at_pc_norm(
                core, &mut tp, &bundle.chkvm, num, &bundle.steps, &prog, &mut len_cache, disp_jz_pc,
                vregs, vmem, vro, &[],
            )?;
            let (_, _, srhs) = dest_eq_res(&tp, step_eq.concl, "disp jz")?;
            let bt_c = tp.beta_n(c_lam, &[vregs, vmem, vro]);
            let bt_c_s = tp.sym(bt_c);
            let rw = rewrite_subterms(&mut tp, srhs, &[(c_body, bt_c_s)])?;
            let step_rw = tp.trans(step_eq, rw);
            let d_step = tp.disch(l, inv_a, step_rw);
            let h_step = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_step);
            let a_inv_t = tp.assume(inv_a);
            let d_t = tp.disch_many(l, &[inv_a, c_app], a_inv_t);
            let h_t = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_t);
            let a_inv_f = tp.assume(inv_a);
            let d_f = tp.disch_many(l, &[inv_a, nc_app], a_inv_f);
            let h_f = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_f);
            let jz_pc_n = mk_cf_num(tp.arena_mut(), disp_jz_pc as u64);
            let next_pc_n = mk_cf_num(tp.arena_mut(), br.next_branch_pc as u64);
            let br_pc_n = mk_cf_num(tp.arena_mut(), br.branch_start_pc as u64);
            let h_at_jz = kx_prove_safe_step_jz(
                core, &mut tp, bundle, prog.term(), jz_pc_n, next_pc_n, br_pc_n,
                inv, inv, inv, c_lam, goal_tm, h_step, h_t, h_f, h_taken, h_fall,
            )?;
            let tag_r = ref_core(core, &mut tp, h_tag_imp)?;
            let tag_imp =
                tp.inst_term(tag_r, vec![(0, mem_ty, mem0_tm), (1, nat, ro0_tm), (2, b, goal_tm)]);
            let h_at_start = tp.mp(l, tag_imp, h_at_jz);
            let _ = tp.disch_many(l, &[h_lh, h_env_le, h_pre_tm], h_at_start);
            admit_tp(core, &tp, &format!("x64_disp_safe_{i}"))?
        };
    }

    // 4. Prove Phase 0.6 and Phase 0 under `InvMemRo`
    let mut p06_memo = HashMap::new();
    let h_p06_imp = prove_ro_straight_or_branch(
        core, bundle, code, kx.sig_ctx_end_pc, kx.dispatch_start_pc, kx.reject_pc, kx.fallback_pc,
        sink_reject_h, sink_fallback_h, &mut p06_memo, "x64_p06",
    )?;
    let mut p0_memo = HashMap::new();
    let h_p0_imp = prove_ro_straight_or_branch(
        core, bundle, code, 0, kx.sig_ctx_start_pc, kx.reject_pc, kx.fallback_pc,
        sink_reject_h, sink_fallback_h, &mut p0_memo, "x64_p0",
    )?;

    // 5. Stitch PC 0 safety (`h_safe_init`) + initial invariant (`h_init`) -> `close_checker_soundness`
    let soundness_thm = {
        let mut a = TheoryArena::new();
        register_kx64_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let bv = ty_bv64(&mut a);
        let byte = ty_byte(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let regs_ty = a.ty_fun(nat, bv);
        let mem_ty = a.ty_fun(nat, byte);
        let vh = a.mk_fvar(0, bytes);
        let vp = a.mk_fvar(1, bytes);
        let vc = a.mk_fvar(2, bytes);

        let env_tm = mk_pack_env(&mut a, vh, vp, vc);
        let init_c = a.mk_const0(C_VM_INIT_STATE);
        let st0 = a.mk_app(init_c, env_tm);
        let mr_ty = ty_pair(&mut a, mem_ty, nat);
        let pmr_ty = ty_pair(&mut a, nat, mr_ty);
        let regs0_tm = mk_fst(&mut a, regs_ty, pmr_ty, st0);
        let s1 = mk_snd(&mut a, regs_ty, pmr_ty, st0);
        let s2 = mk_snd(&mut a, nat, mr_ty, s1);
        let mem0_tm = mk_fst(&mut a, mem_ty, nat, s2);
        let ro0_tm = mk_snd(&mut a, mem_ty, nat, s2);
        let inv = mk_inv_mem_ro(&mut a, mem0_tm, ro0_tm);
        let init_inv_fn = mk_lam_many(&mut a, &[(0, bytes), (1, bytes), (2, bytes)], inv);
        let goal_tm = mk_prov_holw_v2(&mut a, vp);

        let bl_c = a.mk_const0(C_BYTES_LEN);
        let len_vh = a.mk_app(bl_c, vh);
        let n128_c = a.mk_const0(C_N128);
        let h_lh = a.mk_eq_typed(nat, len_vh, n128_c);
        let len_env = a.mk_app(bl_c, env_tm);
        let max_c = a.mk_const0(C_MAX_CHK_ENV);
        let h_env_le = mk_nat_le(&mut a, len_env, max_c);
        let prog = ProgTreeNode::build(&mut a, code)?;

        let mut tp = TheoryProof::new(&mut a);
        let sig_comb_r = ref_core(core, &mut tp, sig_ctx_proof.combined_thm)?;
        let sig_comb_i =
            tp.inst_term(sig_comb_r, vec![(0, mem_ty, mem0_tm), (1, nat, ro0_tm), (2, b, goal_tm)]);
        let h_pre_tm = extract_comb_pred(&tp, sig_comb_i, "fin pre")?;
        let a_lh = tp.assume(h_lh);
        let a_env_le = tp.assume(h_env_le);
        let a_pre = tp.assume(h_pre_tm);

        let disp_r = ref_core(core, &mut tp, cur_disp_h)?;
        let h_at_disp = tp.mp_many(l, disp_r, &[a_lh, a_env_le, a_pre]);
        let p06_r = ref_core(core, &mut tp, h_p06_imp)?;
        let p06_i = tp.inst_term(p06_r, vec![(0, mem_ty, mem0_tm), (1, nat, ro0_tm), (2, b, goal_tm)]);
        let h_at_sig_end = tp.mp(l, p06_i, h_at_disp);
        let d_pre = tp.disch(l, h_pre_tm, h_at_sig_end);
        let h_at_sig_start = tp.mp(l, sig_comb_i, d_pre);
        let p0_r = ref_core(core, &mut tp, h_p0_imp)?;
        let p0_i = tp.inst_term(p0_r, vec![(0, mem_ty, mem0_tm), (1, nat, ro0_tm), (2, b, goal_tm)]);
        let h_at_pc0 = tp.mp(l, p0_i, h_at_sig_start);

        let h_safe_init = {
            let fn_bt = tp.beta_n(init_inv_fn, &[vh, vp, vc]);
            let fn_bt_s = tp.sym(fn_bt);
            let sf_c = tp.arena_mut().mk_const0(C_CF_SAFE);
            let n0_tm = mk_cf_num(tp.arena_mut(), 0);
            let sf_p0 = mk_app2(tp.arena_mut(), sf_c, prog.term(), n0_tm);
            let rw1 = tp.app_eq(sf_p0, fn_bt_s);
            let r_goal = tp.refl(goal_tm);
            let rw2 = tp.mk_comb(rw1, r_goal);
            let s0_fn = tp.eq_mp(rw2, h_at_pc0);
            let d_s0 = tp.disch_many(l, &[h_lh, h_env_le], s0_fn);
            tp.forall_intro_many(l, &[(0, bytes), (1, bytes), (2, bytes)], d_s0)
        };

        let h_init = {
            let is_r = ref_core(core, &mut tp, vm.init_state_unf)?;
            let is_i = tp.inst_term(is_r, vec![(0, bytes, env_tm)]);
            let s1_c = tp.arena_mut().mk_const(C_SND, vec![regs_ty, pmr_ty]);
            let s2_c = tp.arena_mut().mk_const(C_SND, vec![nat, mr_ty]);
            let s3_c = tp.arena_mut().mk_const(C_SND, vec![mem_ty, nat]);
            let (_, _, is_rhs) = dest_eq_res(&tp, is_i.concl, "init is")?;
            let (p1, pmr_v) = dest_app_res(&tp, is_rhs, "init pmr")?;
            let (_, regs_v) = dest_app_res(&tp, p1, "init regs")?;
            let (p2, mr_v) = dest_app_res(&tp, pmr_v, "init mr")?;
            let (_, pc_v) = dest_app_res(&tp, p2, "init pc")?;
            let (p3, ro_v) = dest_app_res(&tp, mr_v, "init ro")?;
            let (_, mem_v) = dest_app_res(&tp, p3, "init mem")?;
            let ap_e1 = tp.app_eq(s1_c, is_i);
            let sp_e1 = tp.snd_pair_step(l, regs_ty, pmr_ty, regs_v, pmr_v);
            let e1 = tp.trans(ap_e1, sp_e1);
            let ap_e2 = tp.app_eq(s2_c, e1);
            let sp_e2 = tp.snd_pair_step(l, nat, mr_ty, pc_v, mr_v);
            let e2 = tp.trans(ap_e2, sp_e2);
            let ap_e3 = tp.app_eq(s3_c, e2);
            let sp_e3 = tp.snd_pair_step(l, mem_ty, nat, mem_v, ro_v);
            let ro0_eq_len_env = tp.trans(ap_e3, sp_e3);
            let r_m0 = tp.refl(mem0_tm);
            let ro_s = tp.sym(ro0_eq_len_env);
            let body_ok = tp.conj(l, r_m0, ro_s);
            let bt_inv = tp.beta_n(inv, &[regs0_tm, mem0_tm, len_env]);
            let p_inv = tp.eq_mp_rev(bt_inv, body_ok);
            let fn_bt = tp.beta_n(init_inv_fn, &[vh, vp, vc]);
            let fn_bt_s = tp.sym(fn_bt);
            let r_regs0 = tp.refl(regs0_tm);
            let r_len_env = tp.refl(len_env);
            let rw1 = tp.mk_comb(fn_bt_s, r_regs0);
            let rw2 = tp.mk_comb(rw1, r_m0);
            let rw3 = tp.mk_comb(rw2, r_len_env);
            let p_fn = tp.eq_mp(rw3, p_inv);
            let d_fn = tp.disch_many(l, &[h_lh, h_env_le], p_fn);
            tp.forall_intro_many(l, &[(0, bytes), (1, bytes), (2, bytes)], d_fn)
        };

        close_checker_soundness(
            core, &mut tp, bundle, code, prog.term(), init_inv_fn, h_safe_init, h_init,
            "kx86_64_eval_soundness_template",
        )?
    };

    verify_soundness_template_exact(core, soundness_thm, code)?;
    Ok(soundness_thm)
}
