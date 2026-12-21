//! PR-49 `CheckerForge` Reusable Proof Synthesizer (`synth.rs`) +
//! Reflected `HOL_DERIVABLE` Combinator Library (`reflected_hol.rs`) tests:
//!
//! 1. `reflected_hol_combinators_0x07_and_3ctx_derivation`:
//!    Verifies all `ReflectedHolTheorems` admit in `0x07` (`hyps = 0`) and proves
//!    a concrete multi-step reflected `C_PROV_HOLW_V2` derivation from a 3-theorem `ctx`.
//! 2. `pr49_synth_512b_chunked_ram_while_live_seed_e2e`:
//!    Live C99 `core/seed/` (`SeedCore::spawn()` + `sync_core_to_seed` +
//!    `defgraph == PIN_REFLECT_DEFGRAPH`) E2E test verifying:
//!    - 512-byte fixed `sig ++ ctx` prefix via `emit_check_bytes_exact_chunked` +
//!      `ProofSynth::prove_bytes_eq_chunked` (automatic `RefThm` chunking!),
//!    - RAM `STORE64` / `LOAD64` in scratch RAM (`>= MAX_CHK_ENV`) + `CfRamTheorems`,
//!    - `CheckIR::While` loop proved via `ProofSynth::prove_while_safe`,
//!    - `reflected_hol` closing `C_PROV_HOLW_V2` + `soundness_template(&code)`,
//!    - Live `SeedCore::register_checker`, `SeedCore::admit_chk`, negative controls
//!      (1-byte bytecode tamper `-10`, 1-byte `ctx` tamper `-12`), and cold
//!      `holw-seed replay --cas` + `holw-seed has-thm`!

use std::collections::HashMap;
use std::path::PathBuf;
use std::process::Command;
use std::time::{Instant, SystemTime, UNIX_EPOCH};

use archive_theories::chkvm::{
    compute_pin_reflect_defgraph, exec_chkisa_ref, mk_bv64_of_nat, mk_nat_of_bv64, mk_pack_env,
    pack_chk_env_bytes, ty_bv64, ty_prog, VmStatus, C_BYTES_LEN, C_MAX_CHK_ENV, C_N128,
    C_REP_BV64, C_VM_INIT_STATE, OP_JZ,
};
use archive_theories::logic::{
    mk_app2, mk_app3, mk_c_cond, mk_c_not, mk_lam, mk_lam_many, mk_snd, ty_pair, Step,
    TheoryArena, TheoryProof, C_NOT,
};
use archive_theories::nat_list::{
    append_cons_step, append_nil_step, mk_cons, mk_nat_suc, mk_nat_zero, mk_nil, ty_list, ty_nat,
    C_APPEND,
};
use archive_theories::prov_holw_v2::{
    mk_byte_lit, mk_htm_app, mk_htm_const, mk_htm_fvar, mk_list_len, mk_list_nth, mk_nat_add,
    mk_nat_le, mk_nat_lit, mk_prov_holw_v2, ty_byte, ty_bytes_v2, ty_htm, ty_hty,
    ty_sig, C_CANON_TERM, C_ENC_LE16, C_ENC_LE32, C_ENCODE_PKG, C_HTM_EQ, C_HTY_BOOL, C_NAT_ADD,
    C_NAT_LE, C_NAT_LT, C_PKG_WF, C_POW2_16, C_POW2_32, C_PROV_HOLW_V2, C_TM_IN_RANGE,
    C_TY_IN_RANGE,
};
use checker_forge::num_lemmas::{
    lookup_const_def_thm, lookup_thm_concl, mk_cf_num, prove_cf_add, prove_cf_div_mod, prove_cf_le,
    prove_cf_lt, prove_cf_neq, prove_cf_unary_eq_num,
};
use checker_forge::proof_helpers::{admit_tp, dest_app_res, dest_eq_res, rewrite_subterms};
use checker_forge::{
    admit_cf_ram_theorems, admit_reflected_hol_theorems, build_v2_chk_blob, build_v2_reg_blob,
    close_checker_soundness, emit_check_bytes_exact_chunked, lower_check_ir, mk_bytes_lit,
    mk_htm_eq, mk_htm_forall, mk_htm_imp, mk_htm_list, mk_hty_bool, mk_inv_mem_ro, mk_mem_load32,
    mk_sig0, mk_tm_has_ty, prove_bv64_of_num_id, prove_bytes_lit_len,
    prove_mem_store64_load64_nonoverlap, prove_mem_store64_load64_same,
    prove_mem_store64_preserves_ro, prove_safe_goal_at, prove_safe_step_cont,
    prove_vm_step_at_pc_norm, register_cf_vm_sigs, rh_and_elim1, rh_and_elim2,
    rh_and_intro, rh_close_prov_holw, rh_ctx_nth, rh_eqt_intro, rh_forall_elim, rh_mp, rh_sym,
    rh_trans, sync_core_to_seed, ty_cf_inv, verify_soundness_template_exact, write_v2_cas_ledger,
    BinOpKind, CheckBytesSpec, CheckerForgeBundle, CompiledChecker, IrBuilder, LoopInvHol,
    MemWidth, ProgTreeNode, ProofSynth, ReflectedHolTheorems, ReturnCode, VarId, OFF_CERT_LEN,
    OFF_CLAIM_LEN, OFF_PKG_START, SCRATCH_REGION_0,
};
use holw_core::core::Core;
use holw_core::hol::{HolArena, ProofOp, TermId, CONST_EQ};
use holw_core::seed::{SeedCore, SeedError};
use holw_core::sha256::Hash;
use holw_sdk::v2::{
    encode_holb_v2_from_legacy, encode_pkg_from_arena, hash_v2_thm_from_legacy, Digest128,
    ALLOWED_AXIOMS_V2, VM_MEM_BYTES,
};
use holw_sdk::{mk_c_and, mk_c_true};

fn make_temp_dir(tag: &str) -> PathBuf {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let p = std::env::temp_dir().join(format!(
        "wrela_pr49_synth_{tag}_{}_{nanos}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&p);
    std::fs::create_dir_all(&p).expect("create temp dir");
    p
}

fn ref_core(core: &Core, tp: &mut TheoryProof<'_>, h: Hash) -> Result<Step, String> {
    let concl = lookup_thm_concl(core, h, tp.arena_mut())?;
    Ok(tp.ref_thm_concl(h, concl))
}

fn unfold_const_app(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    cid: u32,
    ty_inst: &[(u16, holw_core::hol::TypeId)],
    args: &[TermId],
) -> Result<Step, String> {
    let (dh, dc, _) = lookup_const_def_thm(core, cid, tp.arena_mut())?;
    let mut d = tp.ref_thm_concl(dh, dc);
    if !ty_inst.is_empty() {
        d = tp.inst_type(d, ty_inst.to_vec());
    }
    Ok(tp.unfold_const_app(d, args))
}

fn hex128(d: &[u8; 128]) -> String {
    let mut s = String::with_capacity(256);
    for b in d {
        s.push_str(&format!("{b:02x}"));
    }
    s
}

fn build_refl_fvar_holb_v2(fvar_id: u32) -> Vec<u8> {
    let mut a = HolArena::new();
    let b = a.ty_bool();
    let x = a.mk_fvar(fvar_id, b);
    let ops = [ProofOp::Refl(x)];
    encode_holb_v2_from_legacy(&a, &ops, |_| {
        Err(holw_sdk::v2::V2Error::InvalidArg("unexpected ref".into()))
    })
    .expect("encode refl fvar holb v2")
}

/// Proves `⊢ C_TY_IN_RANGE HTY_BOOL` and `⊢ C_TM_IN_RANGE (HTM_FVAR (nat k) HTY_BOOL)` and
/// `⊢ C_TM_IN_RANGE (HTM_EQ HTY_BOOL a b)` for small concrete `k`.
fn prove_small_nat_lt_pow(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    k: u32,
    pow_eq_h: Hash,
    pow_val: u64,
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let num = &bundle.num;
    let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
    let uk = prove_cf_unary_eq_num(tp, prov, num, k);
    let pe = ref_core(core, tp, pow_eq_h)?;
    let lt_n = prove_cf_lt(tp, prov, num, u64::from(k), pow_val)?;
    let rw = tp.app2_eq(lt_c, uk, pe);
    Ok(tp.eq_mp_rev(rw, lt_n))
}

/// Proves `⊢ C_TY_IN_RANGE ty` for `HTY_BOOL` and nested `C_HTY_FUN a b`.
fn prove_ty_in_range(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    ty: TermId,
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;
    let b = tp.arena().ty_bool();
    let nat = ty_nat(tp.arena_mut());
    let hty = ty_hty(tp.arena_mut());
    let lhty = ty_list(tp.arena_mut(), hty);
    let lb = ty_list(tp.arena_mut(), b);
    let hbool = mk_hty_bool(tp.arena_mut());
    let c_hfun = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_HTY_FUN);
    let nil_ty = mk_nil(tp.arena_mut(), hty);

    if ty == hbool {
        let nz = mk_nat_zero(tp.arena_mut());
        let u_tr = unfold_const_app(core, tp, C_TY_IN_RANGE, &[], &[hbool])?;
        let u_hb = unfold_const_app(core, tp, C_HTY_BOOL, &[], &[])?;
        let (_, _, ur) = dest_eq_res(tp, u_tr.concl, "tyr bool u")?;
        let (rec_fn, _) = dest_app_res(tp, ur, "tyr bool rec")?;
        let rw_hb = tp.app_eq(rec_fn, u_hb);
        let (r1, fa_tm) = dest_app_res(tp, rec_fn, "tyr bool fa")?;
        let (_, fv_tm) = dest_app_res(tp, r1, "tyr bool fv")?;
        let fv_ty = tp.arena_mut().ty_fun(nat, b);
        let fa_ty = {
            let t1 = tp.arena_mut().ty_fun(lb, b);
            let t2 = tp.arena_mut().ty_fun(lhty, t1);
            tp.arena_mut().ty_fun(nat, t2)
        };
        let hra = {
            let r = ref_core(core, tp, prov.hty_rec_app)?;
            tp.inst_type(r, vec![(0, b)])
        };
        let hra_i = tp.inst_term(hra, vec![(0, fv_ty, fv_tm), (1, fa_ty, fa_tm), (2, nat, nz), (3, lhty, nil_ty)]);
        let eq1 = tp.trans_chain(&[u_tr, rw_hb, hra_i]);
        let (_, _, fa_app) = dest_eq_res(tp, eq1.concl, "tyr eq1")?;
        let (_, map_nil) = dest_app_res(tp, fa_app, "tyr map_nil")?;
        let bt = tp.beta_n(fa_tm, &[nz, nil_ty, map_nil]);
        let eq2 = tp.trans(eq1, bt);
        let (_, _, rhs) = dest_eq_res(tp, eq2.concl, "tyr rhs")?;
        let (_, r1_and) = dest_app_res(tp, rhs, "tyr a1")?;
        let (_, la_tm) = dest_app_res(tp, r1_and, "tyr a2")?;
        let (la_fn, map_tm) = dest_app_res(tp, la_tm, "tyr la")?;
        let (_, la_pred) = dest_app_res(tp, la_fn, "tyr lap")?;
        let (map_f, _) = dest_app_res(tp, map_tm, "tyr mf")?;
        let (_, map_fn) = dest_app_res(tp, map_f, "tyr mfn")?;

        let h_c = prove_small_nat_lt_pow(core, tp, bundle, 0, bundle.num.pow2_32_eq_num, 1u64 << 32)?;
        let h_len = {
            let ln_r = ref_core(core, tp, prov.list_len_nil)?;
            let ln = tp.inst_type(ln_r, vec![(0, hty)]);
            let z_lt = prove_small_nat_lt_pow(core, tp, bundle, 0, bundle.num.pow2_16_eq_num, 1u64 << 16)?;
            let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
            let p16 = tp.arena_mut().mk_const0(C_POW2_16);
            let r_p16 = tp.refl(p16);
            let rw = tp.app2_eq(lt_c, ln, r_p16);
            tp.eq_mp_rev(rw, z_lt)
        };
        let h_all = {
            let u_map = unfold_const_app(
                core,
                tp,
                archive_theories::prov_holw_v2::C_LIST_MAP,
                &[(0, hty), (1, b)],
                &[map_fn, nil_ty],
            )?;
            let (_, _, um_r) = dest_eq_res(tp, u_map.concl, "tyr um")?;
            let (uf1, _) = dest_app_res(tp, um_r, "tyr uf1")?;
            let (uf2, ustep) = dest_app_res(tp, uf1, "tyr uf2")?;
            let (_, ubase) = dest_app_res(tp, uf2, "tyr uf3")?;
            let fnil = {
                let r = ref_core(core, tp, nl.list_fold_nil)?;
                tp.inst_type(r, vec![(0, hty), (1, lb)])
            };
            let fn_ty = {
                let ll = tp.arena_mut().ty_fun(lb, lb);
                tp.arena_mut().ty_fun(hty, ll)
            };
            let fi = tp.inst_term(fnil, vec![(0, lb, ubase), (1, fn_ty, ustep)]);
            let m_eq = tp.trans(u_map, fi);
            let an = {
                let r = ref_core(core, tp, prov.list_all_nil)?;
                let rt = tp.inst_type(r, vec![(0, b)]);
                let bb = tp.arena_mut().ty_fun(b, b);
                tp.inst_term(rt, vec![(0, bb, la_pred)])
            };
            let ap_la = tp.app_eq(la_fn, m_eq);
            let eq_t = tp.trans(ap_la, an);
            let tr = tp.truth(l);
            tp.eq_mp_rev(eq_t, tr)
        };
        let cj1 = tp.conj(l, h_len, h_all);
        let cj = tp.conj(l, h_c, cj1);
        return Ok(tp.eq_mp_rev(eq2, cj));
    }

    // `C_HTY_FUN d c` -> `HTY_APP 1 [d, c]`
    let (f1, cod_ty) = dest_app_res(tp, ty, "tyr fun2")?;
    let (hd, dom_ty) = dest_app_res(tp, f1, "tyr fun1")?;
    if hd != c_hfun {
        return Err("prove_ty_in_range: unsupported HTy".to_string());
    }
    let p_dom = prove_ty_in_range(core, tp, bundle, dom_ty)?;
    let p_cod = prove_ty_in_range(core, tp, bundle, cod_ty)?;
    let u_dom = unfold_const_app(core, tp, C_TY_IN_RANGE, &[], &[dom_ty])?;
    let u_cod = unfold_const_app(core, tp, C_TY_IN_RANGE, &[], &[cod_ty])?;
    let p_dom_r = tp.eq_mp(u_dom, p_dom);
    let p_cod_r = tp.eq_mp(u_cod, p_cod);

    let n1 = mk_nat_lit(tp.arena_mut(), 1);
    let args1 = mk_cons(tp.arena_mut(), hty, cod_ty, nil_ty);
    let args2 = mk_cons(tp.arena_mut(), hty, dom_ty, args1);
    let u_tr = unfold_const_app(core, tp, C_TY_IN_RANGE, &[], &[ty])?;
    let u_hf = unfold_const_app(core, tp, archive_theories::prov_holw_v2::C_HTY_FUN, &[], &[dom_ty, cod_ty])?;
    let (_, _, ur) = dest_eq_res(tp, u_tr.concl, "tyr fun u")?;
    let (rec_fn, _) = dest_app_res(tp, ur, "tyr fun rec")?;
    let rw_hf = tp.app_eq(rec_fn, u_hf);
    let (r1, fa_tm) = dest_app_res(tp, rec_fn, "tyr fun fa")?;
    let (_, fv_tm) = dest_app_res(tp, r1, "tyr fun fv")?;
    let fv_ty = tp.arena_mut().ty_fun(nat, b);
    let fa_ty = {
        let t1 = tp.arena_mut().ty_fun(lb, b);
        let t2 = tp.arena_mut().ty_fun(lhty, t1);
        tp.arena_mut().ty_fun(nat, t2)
    };
    let hra = {
        let r = ref_core(core, tp, prov.hty_rec_app)?;
        tp.inst_type(r, vec![(0, b)])
    };
    let hra_i = tp.inst_term(hra, vec![(0, fv_ty, fv_tm), (1, fa_ty, fa_tm), (2, nat, n1), (3, lhty, args2)]);
    let eq1 = tp.trans_chain(&[u_tr, rw_hf, hra_i]);
    let (_, _, fa_app) = dest_eq_res(tp, eq1.concl, "tyr fun eq1")?;
    let (_, map_args) = dest_app_res(tp, fa_app, "tyr fun map")?;
    let bt = tp.beta_n(fa_tm, &[n1, args2, map_args]);
    let eq2 = tp.trans(eq1, bt);
    let (_, _, rhs) = dest_eq_res(tp, eq2.concl, "tyr fun rhs")?;
    let (_, r1_and) = dest_app_res(tp, rhs, "tyr fun a1")?;
    let (_, la_tm) = dest_app_res(tp, r1_and, "tyr fun a2")?;
    let (la_fn, map_tm) = dest_app_res(tp, la_tm, "tyr fun la")?;
    let (_, la_pred) = dest_app_res(tp, la_fn, "tyr fun lap")?;
    let (map_f, _) = dest_app_res(tp, map_tm, "tyr fun mf")?;
    let (_, map_fn) = dest_app_res(tp, map_f, "tyr fun mfn")?;

    let h_c = prove_small_nat_lt_pow(core, tp, bundle, 1, bundle.num.pow2_32_eq_num, 1u64 << 32)?;
    let h_len = {
        let ln_nil_r = ref_core(core, tp, prov.list_len_nil)?;
        let ln_nil = tp.inst_type(ln_nil_r, vec![(0, hty)]);
        let ln_cons_r = ref_core(core, tp, prov.list_len_cons)?;
        let ln_cons = tp.inst_type(ln_cons_r, vec![(0, hty)]);
        let suc_c = tp.arena_mut().mk_const0(archive_theories::nat_list::C_NAT_SUC);
        let l1a = tp.inst_term(ln_cons, vec![(0, hty, cod_ty), (1, lhty, nil_ty)]);
        let l1b = tp.app_eq(suc_c, ln_nil);
        let l1 = tp.trans(l1a, l1b);
        let l2a = tp.inst_term(ln_cons, vec![(0, hty, dom_ty), (1, lhty, args1)]);
        let l2b = tp.app_eq(suc_c, l1);
        let l2 = tp.trans(l2a, l2b);
        let lt2 = prove_small_nat_lt_pow(core, tp, bundle, 2, bundle.num.pow2_16_eq_num, 1u64 << 16)?;
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let p16 = tp.arena_mut().mk_const0(C_POW2_16);
        let r_p16 = tp.refl(p16);
        let rw = tp.app2_eq(lt_c, l2, r_p16);
        tp.eq_mp_rev(rw, lt2)
    };
    let h_all = {
        let u_map = unfold_const_app(
            core,
            tp,
            archive_theories::prov_holw_v2::C_LIST_MAP,
            &[(0, hty), (1, b)],
            &[map_fn, args2],
        )?;
        let (_, _, um_r) = dest_eq_res(tp, u_map.concl, "tyr fun um")?;
        let (uf1, _) = dest_app_res(tp, um_r, "tyr fun uf1")?;
        let (uf2, ustep) = dest_app_res(tp, uf1, "tyr fun uf2")?;
        let (_, ubase) = dest_app_res(tp, uf2, "tyr fun uf3")?;
        let fn_ty = {
            let ll = tp.arena_mut().ty_fun(lb, lb);
            tp.arena_mut().ty_fun(hty, ll)
        };
        let fnil = {
            let r = ref_core(core, tp, nl.list_fold_nil)?;
            let rt = tp.inst_type(r, vec![(0, hty), (1, lb)]);
            tp.inst_term(rt, vec![(0, lb, ubase), (1, fn_ty, ustep)])
        };
        let fcons = {
            let r = ref_core(core, tp, nl.list_fold_cons)?;
            tp.inst_type(r, vec![(0, hty), (1, lb)])
        };
        let fc1 = tp.inst_term(fcons, vec![(0, lb, ubase), (1, fn_ty, ustep), (2, hty, cod_ty), (3, lhty, nil_ty)]);
        let (_, _, fc1_rhs) = dest_eq_res(tp, fc1.concl, "fc1 rhs")?;
        let (ustep_c, _) = dest_app_res(tp, fc1_rhs, "fc1 app")?;
        let ap1 = tp.app_eq(ustep_c, fnil);
        let nil_b = mk_nil(tp.arena_mut(), b);
        let bt1 = tp.beta_n(ustep, &[cod_ty, nil_b]);
        let fold1 = tp.trans_chain(&[fc1, ap1, bt1]);
        let (_, _, fold1_rhs) = dest_eq_res(tp, fold1.concl, "fold1 rhs")?;

        let fc2 = tp.inst_term(fcons, vec![(0, lb, ubase), (1, fn_ty, ustep), (2, hty, dom_ty), (3, lhty, args1)]);
        let (_, _, fc2_rhs) = dest_eq_res(tp, fc2.concl, "fc2 rhs")?;
        let (ustep_d, _) = dest_app_res(tp, fc2_rhs, "fc2 app")?;
        let ap2 = tp.app_eq(ustep_d, fold1);
        let bt2 = tp.beta_n(ustep, &[dom_ty, fold1_rhs]);
        let m_eq = tp.trans_chain(&[u_map, fc2, ap2, bt2]);

        let (_, _, m_rhs) = dest_eq_res(tp, m_eq.concl, "m_rhs")?;
        let (c_d_f, m_tail1) = dest_app_res(tp, m_rhs, "m_d")?;
        let (_, rec_d) = dest_app_res(tp, c_d_f, "m_rd")?;
        let (c_c_f, _) = dest_app_res(tp, m_tail1, "m_c")?;
        let (_, rec_c) = dest_app_res(tp, c_c_f, "m_rc")?;

        let bb = tp.arena_mut().ty_fun(b, b);
        let an = {
            let r = ref_core(core, tp, prov.list_all_nil)?;
            let rt = tp.inst_type(r, vec![(0, b)]);
            tp.inst_term(rt, vec![(0, bb, la_pred)])
        };
        let ac = {
            let r = ref_core(core, tp, prov.list_all_cons)?;
            tp.inst_type(r, vec![(0, b)])
        };
        let tr = tp.truth(l);
        let p_nil = tp.eq_mp_rev(an, tr);
        let bt_c = tp.beta(la_pred, rec_c);
        let p_rc = tp.eq_mp_rev(bt_c, p_cod_r);
        let cj_c = tp.conj(l, p_rc, p_nil);
        let ac_c = tp.inst_term(ac, vec![(0, bb, la_pred), (1, b, rec_c), (2, lb, nil_b)]);
        let p_l1 = tp.eq_mp_rev(ac_c, cj_c);
        let bt_d = tp.beta(la_pred, rec_d);
        let p_rd = tp.eq_mp_rev(bt_d, p_dom_r);
        let cj_d = tp.conj(l, p_rd, p_l1);
        let ac_d = tp.inst_term(ac, vec![(0, bb, la_pred), (1, b, rec_d), (2, lb, m_tail1)]);
        let p_l2 = tp.eq_mp_rev(ac_d, cj_d);
        let ap_la = tp.app_eq(la_fn, m_eq);
        tp.eq_mp_rev(ap_la, p_l2)
    };
    let cj1 = tp.conj(l, h_len, h_all);
    let cj = tp.conj(l, h_c, cj1);
    Ok(tp.eq_mp_rev(eq2, cj))
}

/// Proves `⊢ C_TY_IN_RANGE HTY_BOOL`.
fn prove_ty_in_range_bool(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
) -> Result<Step, String> {
    let hbool = mk_hty_bool(tp.arena_mut());
    prove_ty_in_range(core, tp, bundle, hbool)
}

/// Proves `⊢ C_TM_IN_RANGE tm` for `BVAR`, `FVAR`, `CONST(0, [ty])`, `APP(f, x)`, `ABS(ty, body)`,
/// `HTM_EQ`, `HTM_AND`, `HTM_IMP`, `HTM_TRUE`.
fn prove_tm_in_range_simple(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    tm: TermId,
    tyr_bool: Step,
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;
    let b = tp.arena().ty_bool();
    let nat = ty_nat(tp.arena_mut());
    let hty = ty_hty(tp.arena_mut());
    let lhty = ty_list(tp.arena_mut(), hty);
    let htm = ty_htm(tp.arena_mut());
    let hbool = mk_hty_bool(tp.arena_mut());

    // Extract HTM_REC handlers from C_TM_IN_RANGE
    let u0 = unfold_const_app(core, tp, C_TM_IN_RANGE, &[], &[tm])?;
    let (_, _, ur0) = dest_eq_res(tp, u0.concl, "tmr u0")?;
    let (r5, _) = dest_app_res(tp, ur0, "tmr r5")?;
    let (r4, fl) = dest_app_res(tp, r5, "tmr fl")?;
    let (r3, fa) = dest_app_res(tp, r4, "tmr fa")?;
    let (r2, fc) = dest_app_res(tp, r3, "tmr fc")?;
    let (r1, ff) = dest_app_res(tp, r2, "tmr ff")?;
    let (_, fb) = dest_app_res(tp, r1, "tmr fb")?;

    let fb_ty = {
        let t1 = tp.arena_mut().ty_fun(hty, b);
        tp.arena_mut().ty_fun(nat, t1)
    };
    let ff_ty = fb_ty;
    let fc_ty = {
        let t1 = tp.arena_mut().ty_fun(lhty, b);
        tp.arena_mut().ty_fun(nat, t1)
    };
    let fa_ty = {
        let t1 = tp.arena_mut().ty_fun(b, b);
        let t2 = tp.arena_mut().ty_fun(b, t1);
        let t3 = tp.arena_mut().ty_fun(htm, t2);
        tp.arena_mut().ty_fun(htm, t3)
    };
    let fl_ty = {
        let t1 = tp.arena_mut().ty_fun(b, b);
        let t2 = tp.arena_mut().ty_fun(htm, t1);
        tp.arena_mut().ty_fun(hty, t2)
    };
    let rec_bvar_r = ref_core(core, tp, prov.htm_rec_bvar)?;
    let rec_bvar = tp.inst_type(rec_bvar_r, vec![(0, b)]);
    let rec_fvar_r = ref_core(core, tp, prov.htm_rec_fvar)?;
    let rec_fvar = tp.inst_type(rec_fvar_r, vec![(0, b)]);
    let rec_const_r = ref_core(core, tp, prov.htm_rec_const)?;
    let rec_const = tp.inst_type(rec_const_r, vec![(0, b)]);
    let rec_app_r = ref_core(core, tp, prov.htm_rec_app)?;
    let rec_app = tp.inst_type(rec_app_r, vec![(0, b)]);
    let rec_abs_r = ref_core(core, tp, prov.htm_rec_abs)?;
    let rec_abs = tp.inst_type(rec_abs_r, vec![(0, b)]);

    let c_bvar = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_HTM_BVAR);
    let c_fvar = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_HTM_FVAR);
    let c_const = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_HTM_CONST);
    let c_app = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_HTM_APP);
    let c_abs = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_HTM_ABS);
    let c_eq = tp.arena_mut().mk_const0(C_HTM_EQ);
    let c_imp = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_HTM_IMP);
    let c_and = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_HTM_AND);
    let c_true = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_HTM_TRUE);

    // Check if `tm` is `C_HTM_TRUE`
    if tm == c_true {
        let u_t = unfold_const_app(core, tp, archive_theories::prov_holw_v2::C_HTM_TRUE, &[], &[])?;
        let (_, _, t_rhs) = dest_eq_res(tp, u_t.concl, "tmr true_rhs")?;
        let p_rhs = prove_tm_in_range_simple(core, tp, bundle, t_rhs, tyr_bool)?;
        let tmr_c = tp.arena_mut().mk_const0(C_TM_IN_RANGE);
        let rw = tp.app_eq(tmr_c, u_t);
        return Ok(tp.eq_mp_rev(rw, p_rhs));
    }

    // Check if `tm` is `C_HTM_IMP p q` or `C_HTM_AND p q`
    if let Ok((f1, rhs)) = dest_app_res(tp, tm, "tmr bin2") {
        if let Ok((hd, lhs)) = dest_app_res(tp, f1, "tmr bin1") {
            if hd == c_imp || hd == c_and {
                let cid = if hd == c_imp {
                    archive_theories::prov_holw_v2::C_HTM_IMP
                } else {
                    archive_theories::prov_holw_v2::C_HTM_AND
                };
                let u_bin = unfold_const_app(core, tp, cid, &[], &[lhs, rhs])?;
                let (_, _, bin_rhs) = dest_eq_res(tp, u_bin.concl, "tmr bin_rhs")?;
                let p_rhs = prove_tm_in_range_simple(core, tp, bundle, bin_rhs, tyr_bool)?;
                let tmr_c = tp.arena_mut().mk_const0(C_TM_IN_RANGE);
                let rw = tp.app_eq(tmr_c, u_bin);
                return Ok(tp.eq_mp_rev(rw, p_rhs));
            }
        }
    }

    // Check if `tm` is `C_HTM_EQ ty lhs rhs`
    if let Ok((f2, rhs)) = dest_app_res(tp, tm, "tmr eq2") {
        if let Ok((f1, lhs)) = dest_app_res(tp, f2, "tmr eq1") {
            if let Ok((hd, ty_arg)) = dest_app_res(tp, f1, "tmr eq0") {
                if hd == c_eq {
                    let u_eq = unfold_const_app(core, tp, C_HTM_EQ, &[], &[ty_arg, lhs, rhs])?;
                    let (_, _, eq_rhs) = dest_eq_res(tp, u_eq.concl, "tmr eq_rhs")?;
                    let p_rhs = prove_tm_in_range_simple(core, tp, bundle, eq_rhs, tyr_bool)?;
                    let tmr_c = tp.arena_mut().mk_const0(C_TM_IN_RANGE);
                    let rw = tp.app_eq(tmr_c, u_eq);
                    return Ok(tp.eq_mp_rev(rw, p_rhs));
                }
            }
        }
    }

    let (f1, a2) = dest_app_res(tp, tm, "tmr d1")?;
    let (hd, a1) = dest_app_res(tp, f1, "tmr d2")?;
    if hd == c_bvar || hd == c_fvar {
        let mut k_val = None;
        for cand in 0u32..32 {
            if mk_nat_lit(tp.arena_mut(), cand) == a1 {
                k_val = Some(cand);
                break;
            }
        }
        let k = k_val.ok_or_else(|| "prove_tm_in_range_simple: var id >= 32".to_string())?;
        let (rec_h, handler) = if hd == c_bvar {
            (rec_bvar, fb)
        } else {
            (rec_fvar, ff)
        };
        let r_i = tp.inst_term(
            rec_h,
            vec![
                (0, fb_ty, fb), (1, ff_ty, ff), (2, fc_ty, fc), (3, fa_ty, fa), (4, fl_ty, fl),
                (8, nat, a1), (9, hty, a2),
            ],
        );
        let bt = tp.beta_n(handler, &[a1, a2]);
        let eq_all = tp.trans_chain(&[u0, r_i, bt]);
        let h_lt = prove_small_nat_lt_pow(core, tp, bundle, k, bundle.num.pow2_32_eq_num, 1u64 << 32)?;
        let p_ty = if a2 == hbool {
            tyr_bool
        } else {
            prove_ty_in_range(core, tp, bundle, a2)?
        };
        let cj = tp.conj(l, h_lt, p_ty);
        Ok(tp.eq_mp_rev(eq_all, cj))
    } else if hd == c_const {
        // CONST 0 [ty0]
        let (c_f, nil_tail) = dest_app_res(tp, a2, "tmr const cons")?;
        let (_, ty0) = dest_app_res(tp, c_f, "tmr const ty0")?;
        let p_ty0 = if ty0 == hbool {
            tyr_bool
        } else {
            prove_ty_in_range(core, tp, bundle, ty0)?
        };
        let r_i = tp.inst_term(
            rec_const,
            vec![
                (0, fb_ty, fb), (1, ff_ty, ff), (2, fc_ty, fc), (3, fa_ty, fa), (4, fl_ty, fl),
                (8, nat, a1), (10, lhty, a2),
            ],
        );
        let bt = tp.beta_n(fc, &[a1, a2]);
        let eq_all = tp.trans_chain(&[u0, r_i, bt]);
        let h_ext = prove_small_nat_lt_pow(core, tp, bundle, 0, bundle.num.pow2_32_eq_num, 1u64 << 32)?;
        let h_len = {
            let ln_nil_r = ref_core(core, tp, prov.list_len_nil)?;
            let ln_nil = tp.inst_type(ln_nil_r, vec![(0, hty)]);
            let ln_cons_r = ref_core(core, tp, prov.list_len_cons)?;
            let ln_cons = tp.inst_type(ln_cons_r, vec![(0, hty)]);
            let suc_c = tp.arena_mut().mk_const0(archive_theories::nat_list::C_NAT_SUC);
            let lc_i = tp.inst_term(ln_cons, vec![(0, hty, ty0), (1, lhty, nil_tail)]);
            let ap_s = tp.app_eq(suc_c, ln_nil);
            let l1 = tp.trans(lc_i, ap_s);
            let lt1 = prove_small_nat_lt_pow(core, tp, bundle, 1, bundle.num.pow2_16_eq_num, 1u64 << 16)?;
            let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
            let p16 = tp.arena_mut().mk_const0(C_POW2_16);
            let r_p16 = tp.refl(p16);
            let rw = tp.app2_eq(lt_c, l1, r_p16);
            tp.eq_mp_rev(rw, lt1)
        };
        let h_all = {
            let tyr_c = tp.arena_mut().mk_const0(C_TY_IN_RANGE);
            let pty = tp.arena_mut().ty_fun(hty, b);
            let an_r = ref_core(core, tp, prov.list_all_nil)?;
            let an = tp.inst_type(an_r, vec![(0, hty)]);
            let ac_r = ref_core(core, tp, prov.list_all_cons)?;
            let ac = tp.inst_type(ac_r, vec![(0, hty)]);
            let tr = tp.truth(l);
            let an_i = tp.inst_term(an, vec![(0, pty, tyr_c)]);
            let p_nil = tp.eq_mp_rev(an_i, tr);
            let cj = tp.conj(l, p_ty0, p_nil);
            let ac_i = tp.inst_term(ac, vec![(0, pty, tyr_c), (1, hty, ty0), (2, lhty, nil_tail)]);
            tp.eq_mp_rev(ac_i, cj)
        };
        let cj1 = tp.conj(l, h_len, h_all);
        let cj = tp.conj(l, h_ext, cj1);
        Ok(tp.eq_mp_rev(eq_all, cj))
    } else if hd == c_app {
        let p1 = prove_tm_in_range_simple(core, tp, bundle, a1, tyr_bool)?;
        let p2 = prove_tm_in_range_simple(core, tp, bundle, a2, tyr_bool)?;
        let u1 = unfold_const_app(core, tp, C_TM_IN_RANGE, &[], &[a1])?;
        let u2 = unfold_const_app(core, tp, C_TM_IN_RANGE, &[], &[a2])?;
        let p1_r = tp.eq_mp(u1, p1);
        let p2_r = tp.eq_mp(u2, p2);
        let r_i = tp.inst_term(
            rec_app,
            vec![
                (0, fb_ty, fb), (1, ff_ty, ff), (2, fc_ty, fc), (3, fa_ty, fa), (4, fl_ty, fl),
                (11, htm, a1), (12, htm, a2),
            ],
        );
        let rf_rec = archive_theories::prov_holw_v2::mk_htm_rec(tp.arena_mut(), b, fb, ff, fc, fa, fl, a1);
        let rx_rec = archive_theories::prov_holw_v2::mk_htm_rec(tp.arena_mut(), b, fb, ff, fc, fa, fl, a2);
        let bt = tp.beta_n(fa, &[a1, a2, rf_rec, rx_rec]);
        let eq_all = tp.trans_chain(&[u0, r_i, bt]);
        let cj = tp.conj(l, p1_r, p2_r);
        Ok(tp.eq_mp_rev(eq_all, cj))
    } else if hd == c_abs {
        let p_ty = if a1 == hbool {
            tyr_bool
        } else {
            prove_ty_in_range(core, tp, bundle, a1)?
        };
        let p_bd = prove_tm_in_range_simple(core, tp, bundle, a2, tyr_bool)?;
        let u_bd = unfold_const_app(core, tp, C_TM_IN_RANGE, &[], &[a2])?;
        let p_bd_r = tp.eq_mp(u_bd, p_bd);
        let r_i = tp.inst_term(
            rec_abs,
            vec![
                (0, fb_ty, fb), (1, ff_ty, ff), (2, fc_ty, fc), (3, fa_ty, fa), (4, fl_ty, fl),
                (9, hty, a1), (11, htm, a2),
            ],
        );
        let rb_rec = archive_theories::prov_holw_v2::mk_htm_rec(tp.arena_mut(), b, fb, ff, fc, fa, fl, a2);
        let bt = tp.beta_n(fl, &[a1, a2, rb_rec]);
        let eq_all = tp.trans_chain(&[u0, r_i, bt]);
        let cj = tp.conj(l, p_ty, p_bd_r);
        Ok(tp.eq_mp_rev(eq_all, cj))
    } else {
        Err("prove_tm_in_range_simple: unsupported term head".to_string())
    }
}

// ============================================================================
// TEST 1: Unit test for `reflected_hol.rs` (`0x07` combinators + 3-thm `ctx`)
// ============================================================================

#[test]
fn reflected_hol_combinators_0x07_and_3ctx_derivation() {
    let mut core = Core::in_memory();
    let chkvm = archive_theories::chkvm::admit_chkvm_v2(&mut core).expect("admit_chkvm_v2");
    let bundle = CheckerForgeBundle::from_chkvm(&mut core, chkvm).expect("CheckerForgeBundle");
    let prov = &bundle.chkvm.prov_holw;
    let rhol = admit_reflected_hol_theorems(&mut core, prov).expect("admit_reflected_hol_theorems");

    // 1. Verify every admitted reflected_hol theorem is `0x07` with `hyps = 0`
    let all_rhol = [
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
        rhol.rh_refl,
        rhol.rh_ref_ctx,
        rhol.rh_trans,
        rhol.rh_mk_comb,
        rhol.rh_abs,
        rhol.rh_beta,
        rhol.rh_assume,
        rhol.rh_eq_mp,
        rhol.rh_deduct_antisym,
        rhol.rh_inst_type,
        rhol.rh_inst_term,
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
    ];
    for h in all_rhol {
        let thm = core.kernel().get_thm(&h).expect("rhol thm exists");
        assert!(thm.hyps.is_empty(), "expected empty hyps");
        assert_eq!(thm.used_axioms.0 & !ALLOWED_AXIOMS_V2, 0, "axioms <= 0x07");
    }

    // 2. Concrete multi-step reflected `HOL_DERIVABLE` + `C_PROV_HOLW_V2` derivation from
    //    a 3-theorem `ctx = [x0 = x1, x2 = x1, (x0 = x2) ==> (x0 = x0)]`!
    let mut a = TheoryArena::new();
    register_cf_vm_sigs(&mut a);
    let nat = ty_nat(&mut a);
    let hty = ty_hty(&mut a);
    let lhty = ty_list(&mut a, hty);
    let htm = ty_htm(&mut a);
    let lhtm = ty_list(&mut a, htm);
    let sig_ty = ty_sig(&mut a);
    let sig0 = mk_sig0(&mut a);
    let hbool = mk_hty_bool(&mut a);
    let nil_ty = mk_nil(&mut a, hty);

    let n0 = mk_nat_zero(&mut a);
    let n1 = mk_nat_lit(&mut a, 1);
    let n2 = mk_nat_lit(&mut a, 2);
    let x0 = mk_htm_fvar(&mut a, n0, hbool);
    let x1 = mk_htm_fvar(&mut a, n1, hbool);
    let x2 = mk_htm_fvar(&mut a, n2, hbool);

    let eq_01 = mk_htm_eq(&mut a, hbool, x0, x1);
    let eq_21 = mk_htm_eq(&mut a, hbool, x2, x1);
    let eq_02 = mk_htm_eq(&mut a, hbool, x0, x2);
    let eq_00 = mk_htm_eq(&mut a, hbool, x0, x0);
    let imp_02_00 = mk_htm_imp(&mut a, eq_02, eq_00);
    let ctx_elems = [eq_01, eq_21, imp_02_00];
    let ctx = mk_htm_list(&mut a, &ctx_elems);
    // Final claim: `x0 = x2` (derived via ctx[0], sym(ctx[1]), trans, mp(ctx[2]), and_intro, and_elim1, and_elim2!)
    let claim = eq_02;

    let mut tp = TheoryProof::new(&mut a);
    let l = &prov.nat_list.logic;

    let wf_b = {
        let r = ref_core(&core, &mut tp, rhol.ty_wf_bool).expect("ty_wf_bool");
        tp.inst_term(r, vec![(0, sig_ty, sig0)])
    };
    let h_fv = ref_core(&core, &mut tp, rhol.tm_has_ty_fvar).expect("tm_has_ty_fvar");
    let h_eq_ty = ref_core(&core, &mut tp, rhol.tm_has_ty_eq).expect("tm_has_ty_eq");
    let h_imp_ty = ref_core(&core, &mut tp, rhol.tm_has_ty_imp).expect("tm_has_ty_imp");

    let ty_x = |tp: &mut TheoryProof<'_>, n_tm: TermId| -> Step {
        let i = tp.inst_term(h_fv, vec![(0, sig_ty, sig0), (1, lhty, nil_ty), (2, nat, n_tm), (3, hty, hbool)]);
        tp.mp(l, i, wf_b)
    };
    let ty_x0 = ty_x(&mut tp, n0);
    let ty_x1 = ty_x(&mut tp, n1);
    let ty_x2 = ty_x(&mut tp, n2);

    let ty_eq = |tp: &mut TheoryProof<'_>, t1: TermId, t2: TermId, p1: Step, p2: Step| -> Step {
        let i = tp.inst_term(h_eq_ty, vec![(0, sig_ty, sig0), (1, lhty, nil_ty), (2, hty, hbool), (3, htm, t1), (4, htm, t2)]);
        tp.mp_many(l, i, &[wf_b, p1, p2])
    };
    let ty_01 = ty_eq(&mut tp, x0, x1, ty_x0, ty_x1);
    let ty_21 = ty_eq(&mut tp, x2, x1, ty_x2, ty_x1);
    let ty_02 = ty_eq(&mut tp, x0, x2, ty_x0, ty_x2);
    let ty_00 = ty_eq(&mut tp, x0, x0, ty_x0, ty_x0);
    let ty_imp = {
        let i = tp.inst_term(h_imp_ty, vec![(0, sig_ty, sig0), (1, htm, eq_02), (2, htm, eq_00)]);
        tp.mp_many(l, i, &[ty_02, ty_00])
    };

    // Multi-step reflected HOL_DERIVABLE proof using ctx[0], ctx[1], ctx[2]:
    let d_01 = rh_ctx_nth(&core, &mut tp, prov, &rhol, sig0, &ctx_elems, 0, ty_01).expect("ctx 0");
    let d_21 = rh_ctx_nth(&core, &mut tp, prov, &rhol, sig0, &ctx_elems, 1, ty_21).expect("ctx 1");
    let d_12 = rh_sym(&core, &mut tp, prov, &rhol, sig0, ctx, hbool, x2, x1, wf_b, ty_x2, d_21).expect("sym");
    let d_02 = rh_trans(&core, &mut tp, prov, &rhol, sig0, ctx, hbool, x0, x1, x2, d_01, d_12).expect("trans");
    let d_imp = rh_ctx_nth(&core, &mut tp, prov, &rhol, sig0, &ctx_elems, 2, ty_imp).expect("ctx 2");
    let d_00 = rh_mp(&core, &mut tp, prov, &rhol, sig0, ctx, eq_02, eq_00, ty_02, ty_00, d_imp, d_02).expect("mp");
    let d_and = rh_and_intro(&core, &mut tp, prov, &rhol, sig0, ctx, eq_02, eq_00, ty_02, ty_00, d_02, d_00).expect("and_intro");
    let d_00_again = rh_and_elim2(&core, &mut tp, prov, &rhol, sig0, ctx, eq_02, eq_00, ty_02, ty_00, d_and).expect("and_elim2");
    let d_02_again = rh_and_elim1(&core, &mut tp, prov, &rhol, sig0, ctx, eq_02, eq_00, ty_02, ty_00, d_and).expect("and_elim1");
    let d_and2 = rh_and_intro(&core, &mut tp, prov, &rhol, sig0, ctx, eq_02, eq_00, ty_02, ty_00, d_02_again, d_00_again).expect("and_intro2");
    let d_claim = rh_and_elim1(&core, &mut tp, prov, &rhol, sig0, ctx, eq_02, eq_00, ty_02, ty_00, d_and2).expect("and_elim1_final");

    // Also exercise `rh_forall_elim` on `∀(x0 : bool). x0` instantiated at `x1`!
    {
        let b = tp.arena().ty_bool();
        let fa_body = x0;
        let fa_tm = mk_htm_forall(tp.arena_mut(), n0, hbool, fa_body);
        let fa_ctx_elems = [fa_tm];
        let fa_ctx = mk_htm_list(tp.arena_mut(), &fa_ctx_elems);
        let env1 = mk_cons(tp.arena_mut(), hty, hbool, nil_ty);
        let bvar0 = archive_theories::prov_holw_v2::mk_htm_bvar(tp.arena_mut(), n0, hbool);
        let abs_b = {
            let c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_TM_ABSTRACT);
            let a1 = mk_app3(tp.arena_mut(), c, n0, hbool, n0);
            tp.arena_mut().mk_app(a1, fa_body)
        };
        // Prove `TM_ABSTRACT 0 hbool 0 (FVAR 0 hbool) = BVAR 0` via `htm_rec_fvar`!
        let abs_eq_bvar0 = {
            let u = unfold_const_app(
                &core,
                &mut tp,
                archive_theories::prov_holw_v2::C_TM_ABSTRACT,
                &[],
                &[n0, hbool, n0, fa_body],
            )
            .expect("u_abs");
            let (_, _, ur_all) = dest_eq_res(&tp, u.concl, "abs ur").expect("ur");
            let (ur, _) = dest_app_res(&tp, ur_all, "abs strip d").expect("strip d");
            let (r5, _) = dest_app_res(&tp, ur, "r5").expect("r5");
            let (r4, fl) = dest_app_res(&tp, r5, "fl").expect("fl");
            let (r3, fa) = dest_app_res(&tp, r4, "fa").expect("fa");
            let (r2, fc) = dest_app_res(&tp, r3, "fc").expect("fc");
            let (r1, ff) = dest_app_res(&tp, r2, "ff").expect("ff");
            let (_, fb) = dest_app_res(&tp, r1, "fb").expect("fb");
            let res_ty = tp.arena_mut().ty_fun(nat, htm);
            let fb_ty = {
                let t1 = tp.arena_mut().ty_fun(hty, res_ty);
                tp.arena_mut().ty_fun(nat, t1)
            };
            let ff_ty = fb_ty;
            let fc_ty = {
                let t1 = tp.arena_mut().ty_fun(lhty, res_ty);
                tp.arena_mut().ty_fun(nat, t1)
            };
            let fa_ty = {
                let t1 = tp.arena_mut().ty_fun(res_ty, res_ty);
                let t2 = tp.arena_mut().ty_fun(res_ty, t1);
                let t3 = tp.arena_mut().ty_fun(htm, t2);
                tp.arena_mut().ty_fun(htm, t3)
            };
            let fl_ty = {
                let t1 = tp.arena_mut().ty_fun(res_ty, res_ty);
                let t2 = tp.arena_mut().ty_fun(htm, t1);
                tp.arena_mut().ty_fun(hty, t2)
            };
            let rf_r = ref_core(&core, &mut tp, prov.htm_rec_fvar).expect("rf");
            let rf_t = tp.inst_type(rf_r, vec![(0, res_ty)]);
            let rf_i = tp.inst_term(
                rf_t,
                vec![
                    (0, fb_ty, fb),
                    (1, ff_ty, ff),
                    (2, fc_ty, fc),
                    (3, fa_ty, fa),
                    (4, fl_ty, fl),
                    (8, nat, n0),
                    (9, hty, hbool),
                ],
            );
            let r_n0 = tp.refl(n0);
            let step1 = tp.mk_comb(rf_i, r_n0);
            let bt = tp.beta_n(ff, &[n0, hbool, n0]);
            let eq1 = tp.trans_chain(&[u, step1, bt]);
            let (_, _, cond_tm) = dest_eq_res(&tp, eq1.concl, "cond").expect("cond");
            let (c1, _) = dest_app_res(&tp, cond_tm, "c1").expect("c1");
            let (c2, _) = dest_app_res(&tp, c1, "c2").expect("c2");
            let (_, cond_p) = dest_app_res(&tp, c2, "cp").expect("cp");
            let r_hb = tp.refl(hbool);
            let cj = tp.conj(l, r_n0, r_hb);
            let _ = cond_p;
            let ct_step = checker_forge::proof_helpers::cond_if_true(&mut tp, l, htm, cj.concl, bvar0, x0, cj);
            tp.trans(eq1, ct_step)
        };
        // `TM_HAS_TY sig0 [hbool] (BVAR 0) hbool` via `rhol.tm_has_ty_bvar`!
        let ty_bvar0 = {
            let r = ref_core(&core, &mut tp, rhol.tm_has_ty_bvar).expect("bvar");
            let i = tp.inst_term(
                r,
                vec![(0, sig_ty, sig0), (1, lhty, env1), (2, nat, n0), (3, hty, hbool)],
            );
            let ln_r = ref_core(&core, &mut tp, prov.list_nth_zero).expect("nz");
            let ln_t = tp.inst_type(ln_r, vec![(0, hty)]);
            let ln_i = tp.inst_term(ln_t, vec![(0, hty, hbool), (1, lhty, nil_ty)]);
            tp.mp_many(l, i, &[wf_b, ln_i])
        };
        let ht_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_TM_HAS_TY);
        let ht_se = mk_app2(tp.arena_mut(), ht_c, sig0, env1);
        let rw_a1 = tp.app_eq(ht_se, abs_eq_bvar0);
        let r_hb = tp.refl(hbool);
        let rw_a2 = tp.mk_comb(rw_a1, r_hb);
        let ty_abs_b = tp.eq_mp_rev(rw_a2, ty_bvar0);

        let h_fa_ty = ref_core(&core, &mut tp, rhol.tm_has_ty_forall).expect("tm_has_ty_forall");
        let fa_ty_i = tp.inst_term(
            h_fa_ty,
            vec![
                (0, sig_ty, sig0),
                (1, lhty, nil_ty),
                (2, nat, n0),
                (3, hty, hbool),
                (4, htm, fa_body),
            ],
        );
        let ty_fa = tp.mp_many(l, fa_ty_i, &[wf_b, ty_abs_b]);
        let d_fa = rh_ctx_nth(&core, &mut tp, prov, &rhol, sig0, &fa_ctx_elems, 0, ty_fa)
            .expect("fa ctx 0");

        // Prove `TM_INST_BVAR 0 x1 abs_b = x1` via `abs_eq_bvar0` + `htm_rec_bvar`!
        let inst_eq_x1 = {
            let ib_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_TM_INST_BVAR);
            let ib_f = mk_app2(tp.arena_mut(), ib_c, n0, x1);
            let rw_ab = tp.app_eq(ib_f, abs_eq_bvar0);
            let u = unfold_const_app(
                &core,
                &mut tp,
                archive_theories::prov_holw_v2::C_TM_INST_BVAR,
                &[],
                &[n0, x1, bvar0],
            )
            .expect("u_ib");
            let (_, _, ur_all) = dest_eq_res(&tp, u.concl, "ib ur").expect("ur");
            let (ur, _) = dest_app_res(&tp, ur_all, "ib strip d").expect("strip d");
            let (r5, _) = dest_app_res(&tp, ur, "r5").expect("r5");
            let (r4, fl) = dest_app_res(&tp, r5, "fl").expect("fl");
            let (r3, fa) = dest_app_res(&tp, r4, "fa").expect("fa");
            let (r2, fc) = dest_app_res(&tp, r3, "fc").expect("fc");
            let (r1, ff) = dest_app_res(&tp, r2, "ff").expect("ff");
            let (_, fb) = dest_app_res(&tp, r1, "fb").expect("fb");
            let res_ty = tp.arena_mut().ty_fun(nat, htm);
            let fb_ty = {
                let t1 = tp.arena_mut().ty_fun(hty, res_ty);
                tp.arena_mut().ty_fun(nat, t1)
            };
            let ff_ty = fb_ty;
            let fc_ty = {
                let t1 = tp.arena_mut().ty_fun(lhty, res_ty);
                tp.arena_mut().ty_fun(nat, t1)
            };
            let fa_ty = {
                let t1 = tp.arena_mut().ty_fun(res_ty, res_ty);
                let t2 = tp.arena_mut().ty_fun(res_ty, t1);
                let t3 = tp.arena_mut().ty_fun(htm, t2);
                tp.arena_mut().ty_fun(htm, t3)
            };
            let fl_ty = {
                let t1 = tp.arena_mut().ty_fun(res_ty, res_ty);
                let t2 = tp.arena_mut().ty_fun(htm, t1);
                tp.arena_mut().ty_fun(hty, t2)
            };
            let rb_r = ref_core(&core, &mut tp, prov.htm_rec_bvar).expect("rb");
            let rb_t = tp.inst_type(rb_r, vec![(0, res_ty)]);
            let rb_i = tp.inst_term(
                rb_t,
                vec![
                    (0, fb_ty, fb),
                    (1, ff_ty, ff),
                    (2, fc_ty, fc),
                    (3, fa_ty, fa),
                    (4, fl_ty, fl),
                    (8, nat, n0),
                    (9, hty, hbool),
                ],
            );
            let r_n0 = tp.refl(n0);
            let step1 = tp.mk_comb(rb_i, r_n0);
            let bt = tp.beta_n(fb, &[n0, hbool, n0]);
            let eq1 = tp.trans_chain(&[rw_ab, u, step1, bt]);
            let (_, _, cond_tm) = dest_eq_res(&tp, eq1.concl, "ib cond").expect("cond");
            let (_, el_br) = dest_app_res(&tp, cond_tm, "ib el").expect("el");
            let ct_step = checker_forge::proof_helpers::cond_if_true(&mut tp, l, htm, r_n0.concl, x1, el_br, r_n0);
            tp.trans(eq1, ct_step)
        };
        let ht_sn = mk_app2(tp.arena_mut(), ht_c, sig0, nil_ty);
        let rw1 = tp.app_eq(ht_sn, inst_eq_x1);
        let rw2 = tp.mk_comb(rw1, r_hb);
        let ty_inst = tp.eq_mp_rev(rw2, ty_x1);
        let _d_fa_elim = rh_forall_elim(
            &core, &mut tp, prov, &rhol, sig0, fa_ctx, n0, hbool, fa_body, x1, wf_b, ty_abs_b,
            ty_x1, d_fa, ty_inst,
        )
        .expect("rh_forall_elim");
        let _ = (b, abs_b);
    }

    // Wire `d_claim` directly into `rh_close_prov_holw` so the single admitted
    // `C_PROV_HOLW_V2` theorem directly exercises `rh_ctx_nth`, `rh_sym`, `rh_trans`,
    // `rh_mp`, `rh_and_intro`, `rh_and_elim1/2`, and `rh_close_prov_holw`!
    let b = tp.arena().ty_bool();
    let va = tp.arena_mut().mk_fvar(5, htm);
    let pred_body = mk_tm_has_ty(tp.arena_mut(), sig0, nil_ty, va, hbool);
    let pred_ty = mk_lam(tp.arena_mut(), 5, htm, pred_body);
    let pty = tp.arena_mut().ty_fun(htm, b);
    let an_r = ref_core(&core, &mut tp, prov.list_all_nil).expect("an");
    let an = tp.inst_type(an_r, vec![(0, htm)]);
    let ac_r = ref_core(&core, &mut tp, prov.list_all_cons).expect("ac");
    let ac = tp.inst_type(ac_r, vec![(0, htm)]);
    let tr = tp.truth(l);
    let an_p = tp.inst_term(an, vec![(0, pty, pred_ty)]);
    let mut h_ctx_ty = tp.eq_mp_rev(an_p, tr);
    let mut cur_t = mk_nil(tp.arena_mut(), htm);
    for (ek, tyk) in [(imp_02_00, ty_imp), (eq_21, ty_21), (eq_01, ty_01)] {
        let bt = tp.beta(pred_ty, ek);
        let p_app = tp.eq_mp_rev(bt, tyk);
        let cj = tp.conj(l, p_app, h_ctx_ty);
        let ac_i = tp.inst_term(ac, vec![(0, pty, pred_ty), (1, htm, ek), (2, lhtm, cur_t)]);
        h_ctx_ty = tp.eq_mp_rev(ac_i, cj);
        cur_t = mk_cons(tp.arena_mut(), htm, ek, cur_t);
    }
    let p_swf = ref_core(&core, &mut tp, rhol.sig0_wf).expect("sig0_wf");
    let p_len_lt = {
        let ln_nil_r = ref_core(&core, &mut tp, prov.list_len_nil).expect("ln_nil");
        let ln_nil = tp.inst_type(ln_nil_r, vec![(0, htm)]);
        let ln_cons_r = ref_core(&core, &mut tp, prov.list_len_cons).expect("ln_cons");
        let ln_cons = tp.inst_type(ln_cons_r, vec![(0, htm)]);
        let suc_c = tp.arena_mut().mk_const0(archive_theories::nat_list::C_NAT_SUC);
        let mut cur_l = mk_nil(tp.arena_mut(), htm);
        let mut cur_eq = ln_nil;
        for ek in [imp_02_00, eq_21, eq_01] {
            let s1 = tp.inst_term(ln_cons, vec![(0, htm, ek), (1, lhtm, cur_l)]);
            let s2 = tp.app_eq(suc_c, cur_eq);
            cur_eq = tp.trans(s1, s2);
            cur_l = mk_cons(tp.arena_mut(), htm, ek, cur_l);
        }
        let lt3 = prove_small_nat_lt_pow(&core, &mut tp, &bundle, 3, bundle.num.pow2_32_eq_num, 1u64 << 32)
            .expect("3 < P32");
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let p32 = tp.arena_mut().mk_const0(C_POW2_32);
        let r_p32 = tp.refl(p32);
        let rw = tp.app2_eq(lt_c, cur_eq, r_p32);
        tp.eq_mp_rev(rw, lt3)
    };
    let tyr_bool = prove_ty_in_range_bool(&core, &mut tp, &bundle).expect("tyr_bool");
    let c_tmr = tp.arena_mut().mk_const0(C_TM_IN_RANGE);
    let an_tmr = tp.inst_term(an, vec![(0, pty, c_tmr)]);
    let mut h_ctx_tmr = tp.eq_mp_rev(an_tmr, tr);
    let mut cur_t2 = mk_nil(tp.arena_mut(), htm);
    for ek in [imp_02_00, eq_21, eq_01] {
        let p_ek = prove_tm_in_range_simple(&core, &mut tp, &bundle, ek, tyr_bool).expect("tmr");
        let cj = tp.conj(l, p_ek, h_ctx_tmr);
        let ac_i = tp.inst_term(ac, vec![(0, pty, c_tmr), (1, htm, ek), (2, lhtm, cur_t2)]);
        h_ctx_tmr = tp.eq_mp_rev(ac_i, cj);
        cur_t2 = mk_cons(tp.arena_mut(), htm, ek, cur_t2);
    }
    let p_dst_tmr = prove_tm_in_range_simple(&core, &mut tp, &bundle, claim, tyr_bool).expect("tmr dst");
    let u_pwf = unfold_const_app(&core, &mut tp, C_PKG_WF, &[], &[sig0, ctx, claim]).expect("u_pwf");
    let cj_a = tp.conj(l, h_ctx_tmr, p_dst_tmr);
    let cj_b = tp.conj(l, p_len_lt, cj_a);
    let cj_pwf = tp.conj(l, p_swf, cj_b);
    let h_pkg_wf = tp.eq_mp_rev(u_pwf, cj_pwf);
    let _p_prov = rh_close_prov_holw(
        &core, &mut tp, prov, &rhol, sig0, ctx, claim, h_pkg_wf, h_ctx_ty, ty_02, d_claim,
    )
    .expect("rh_close_prov_holw");

    let thm_deriv = admit_tp(&mut core, &tp, "test_3ctx_reflected_derivation").expect("admit 3ctx deriv");
    let thm_obj = core.kernel().get_thm(&thm_deriv).expect("thm in kernel");
    assert!(thm_obj.hyps.is_empty());
    assert_eq!(thm_obj.used_axioms.0 & !ALLOWED_AXIOMS_V2, 0);
    println!(
        "Test 1 PASS: all {} ReflectedHolTheorems + 3-ctx C_PROV_HOLW_V2 derivation admitted in 0x07 (used_axioms=0x{:02x})",
        all_rhol.len(),
        thm_obj.used_axioms.0
    );
}

// ============================================================================
// TEST 2: Live C99 `SeedCore` E2E Test with 512-byte Chunked Prefix + RAM + While
// ============================================================================

/// Proves `⊢ C_ENCODE_PKG sig0 ctx_13 cl_dst = mk_bytes_lit(expected_pkg)` AND
/// `⊢ C_PROV_HOLW_V2 (mk_bytes_lit expected_pkg)` via `reflected_hol::rh_close_prov_holw`!
fn admit_prov_holw_512b_pkg(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    rhol: &ReflectedHolTheorems,
    expected_pkg: &[u8],
    n_ctx: usize,
) -> Result<Hash, String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;
    let num = &bundle.num;

    // First prove `⊢ C_PROV_HOLW_V2 (C_ENCODE_PKG sig0 ctx_13 cl_dst)` using `reflected_hol`!
    let prov_enc_h = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let hty = ty_hty(&mut a);
        let lhty = ty_list(&mut a, hty);
        let htm = ty_htm(&mut a);
        let lhtm = ty_list(&mut a, htm);
        let sig_ty = ty_sig(&mut a);
        let sig0 = mk_sig0(&mut a);
        let hbool = mk_hty_bool(&mut a);
        let nil_ty = mk_nil(&mut a, hty);

        let mut ctx_elems = Vec::with_capacity(n_ctx);
        for k in 0..n_ctx {
            let nk = mk_nat_lit(&mut a, k as u32);
            let xk = mk_htm_fvar(&mut a, nk, hbool);
            ctx_elems.push(mk_htm_eq(&mut a, hbool, xk, xk));
        }
        let cl_src = ctx_elems[0];
        let cl_dst = mk_htm_eq(&mut a, hbool, cl_src, cl_src);
        let ctx = mk_htm_list(&mut a, &ctx_elems);

        let mut tp = TheoryProof::new(&mut a);
        let wf_b = {
            let r = ref_core(core, &mut tp, rhol.ty_wf_bool)?;
            tp.inst_term(r, vec![(0, sig_ty, sig0)])
        };
        let h_fv = ref_core(core, &mut tp, rhol.tm_has_ty_fvar)?;
        let h_eq_ty = ref_core(core, &mut tp, rhol.tm_has_ty_eq)?;

        let mut ctx_ty_steps = Vec::with_capacity(n_ctx);
        for k in 0..n_ctx {
            let nk = mk_nat_lit(tp.arena_mut(), k as u32);
            let xk = mk_htm_fvar(tp.arena_mut(), nk, hbool);
            let fv_i = tp.inst_term(
                h_fv,
                vec![(0, sig_ty, sig0), (1, lhty, nil_ty), (2, nat, nk), (3, hty, hbool)],
            );
            let txk = tp.mp(l, fv_i, wf_b);
            let eq_i = tp.inst_term(
                h_eq_ty,
                vec![(0, sig_ty, sig0), (1, lhty, nil_ty), (2, hty, hbool), (3, htm, xk), (4, htm, xk)],
            );
            let teq = tp.mp_many(l, eq_i, &[wf_b, txk, txk]);
            ctx_ty_steps.push(teq);
        }
        let eq_dst_i = tp.inst_term(
            h_eq_ty,
            vec![(0, sig_ty, sig0), (1, lhty, nil_ty), (2, hty, hbool), (3, htm, cl_src), (4, htm, cl_src)],
        );
        let ty_cl_dst = tp.mp_many(l, eq_dst_i, &[wf_b, ctx_ty_steps[0], ctx_ty_steps[0]]);

        // Genuinely derive `HOL_DERIVABLE sig0 ctx NIL cl_dst` from `ctx[0]` via
        // `rh_ctx_nth` -> `rh_eqt_intro` -> `rh_sym` -> `rh_trans` -> `rh_close_prov_holw`!
        let htm_true = checker_forge::mk_htm_true(tp.arena_mut());
        let d_ctx0 = rh_ctx_nth(core, &mut tp, prov, rhol, sig0, &ctx_elems, 0, ctx_ty_steps[0])?;
        let d_eqt = rh_eqt_intro(core, &mut tp, prov, rhol, sig0, ctx, cl_src, d_ctx0)?;
        let d_eqt_sym = rh_sym(
            core,
            &mut tp,
            prov,
            rhol,
            sig0,
            ctx,
            hbool,
            cl_src,
            htm_true,
            wf_b,
            ctx_ty_steps[0],
            d_eqt,
        )?;
        let d_dst = rh_trans(
            core,
            &mut tp,
            prov,
            rhol,
            sig0,
            ctx,
            hbool,
            cl_src,
            htm_true,
            cl_src,
            d_eqt,
            d_eqt_sym,
        )?;

        // Prove `LIST_ALL (\a. TM_HAS_TY sig0 NIL a HTY_BOOL) ctx`
        let va = tp.arena_mut().mk_fvar(5, htm);
        let pred_body = mk_tm_has_ty(tp.arena_mut(), sig0, nil_ty, va, hbool);
        let pred_ty = mk_lam(tp.arena_mut(), 5, htm, pred_body);
        let pty = tp.arena_mut().ty_fun(htm, b);
        let an_r = ref_core(core, &mut tp, prov.list_all_nil)?;
        let an = tp.inst_type(an_r, vec![(0, htm)]);
        let ac_r = ref_core(core, &mut tp, prov.list_all_cons)?;
        let ac = tp.inst_type(ac_r, vec![(0, htm)]);
        let tr = tp.truth(l);
        let an_p = tp.inst_term(an, vec![(0, pty, pred_ty)]);
        let mut h_ctx_ty = tp.eq_mp_rev(an_p, tr);
        let mut cur_tail = mk_nil(tp.arena_mut(), htm);
        for k in (0..n_ctx).rev() {
            let ek = ctx_elems[k];
            let bt = tp.beta(pred_ty, ek);
            let p_app = tp.eq_mp_rev(bt, ctx_ty_steps[k]);
            let cj = tp.conj(l, p_app, h_ctx_ty);
            let ac_i = tp.inst_term(ac, vec![(0, pty, pred_ty), (1, htm, ek), (2, lhtm, cur_tail)]);
            h_ctx_ty = tp.eq_mp_rev(ac_i, cj);
            cur_tail = mk_cons(tp.arena_mut(), htm, ek, cur_tail);
        }

        // Prove `PKG_WF sig0 ctx cl_dst`
        let p_swf = ref_core(core, &mut tp, rhol.sig0_wf)?;
        let p_len_lt = {
            let ln_nil_r = ref_core(core, &mut tp, prov.list_len_nil)?;
            let ln_nil = tp.inst_type(ln_nil_r, vec![(0, htm)]);
            let ln_cons_r = ref_core(core, &mut tp, prov.list_len_cons)?;
            let ln_cons = tp.inst_type(ln_cons_r, vec![(0, htm)]);
            let suc_c = tp.arena_mut().mk_const0(archive_theories::nat_list::C_NAT_SUC);
            let mut cur_l = mk_nil(tp.arena_mut(), htm);
            let mut cur_eq = ln_nil;
            for k in (0..n_ctx).rev() {
                let ek = ctx_elems[k];
                let s1 = tp.inst_term(ln_cons, vec![(0, htm, ek), (1, lhtm, cur_l)]);
                let s2 = tp.app_eq(suc_c, cur_eq);
                cur_eq = tp.trans(s1, s2);
                cur_l = mk_cons(tp.arena_mut(), htm, ek, cur_l);
            }
            let lt_k = prove_small_nat_lt_pow(core, &mut tp, bundle, n_ctx as u32, num.pow2_32_eq_num, 1u64 << 32)?;
            let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
            let p32 = tp.arena_mut().mk_const0(C_POW2_32);
            let r_p32 = tp.refl(p32);
            let rw = tp.app2_eq(lt_c, cur_eq, r_p32);
            tp.eq_mp_rev(rw, lt_k)
        };
        let tyr_bool = prove_ty_in_range_bool(core, &mut tp, bundle)?;
        let c_tmr = tp.arena_mut().mk_const0(C_TM_IN_RANGE);
        let an_tmr = tp.inst_term(an, vec![(0, pty, c_tmr)]);
        let mut h_ctx_tmr = tp.eq_mp_rev(an_tmr, tr);
        let mut cur_t = mk_nil(tp.arena_mut(), htm);
        for k in (0..n_ctx).rev() {
            let ek = ctx_elems[k];
            let p_ek = prove_tm_in_range_simple(core, &mut tp, bundle, ek, tyr_bool)?;
            let cj = tp.conj(l, p_ek, h_ctx_tmr);
            let ac_i = tp.inst_term(ac, vec![(0, pty, c_tmr), (1, htm, ek), (2, lhtm, cur_t)]);
            h_ctx_tmr = tp.eq_mp_rev(ac_i, cj);
            cur_t = mk_cons(tp.arena_mut(), htm, ek, cur_t);
        }
        let p_dst_tmr = prove_tm_in_range_simple(core, &mut tp, bundle, cl_dst, tyr_bool)?;
        let u_pwf = unfold_const_app(core, &mut tp, C_PKG_WF, &[], &[sig0, ctx, cl_dst])?;
        let cj1 = tp.conj(l, h_ctx_tmr, p_dst_tmr);
        let cj2 = tp.conj(l, p_len_lt, cj1);
        let cj_pwf = tp.conj(l, p_swf, cj2);
        let h_pkg_wf = tp.eq_mp_rev(u_pwf, cj_pwf);

        let _ = rh_close_prov_holw(
            core,
            &mut tp,
            prov,
            rhol,
            sig0,
            ctx,
            cl_dst,
            h_pkg_wf,
            h_ctx_ty,
            ty_cl_dst,
            d_dst,
        )?;
        admit_tp(core, &tp, "e2e_512b_prov_enc_pkg")?
    };

    // Now prove `⊢ C_ENCODE_PKG sig0 ctx_13 cl_dst = mk_bytes_lit(expected_pkg)` by evaluating
    // each `C_CANON_TERM` piece in its own tiny `RefThm` helper, then rewriting `prov_enc_h`!
    let prove_nat_to_byte_lit = |core_ref: &Core, tp: &mut TheoryProof<'_>, val: u8| -> Result<Step, String> {
        let nat = ty_nat(tp.arena_mut());
        let byte = ty_byte(tp.arena_mut());
        let vu = mk_nat_lit(tp.arena_mut(), u32::from(val));
        let u_b = checker_forge::num_lemmas::prove_cf_unary_eq_num(tp, prov, num, u32::from(val));
        let p8_eq = ref_core(core_ref, tp, num.pow2_8_eq_num)?;
        let (_, m_eq) = prove_cf_div_mod(tp, prov, num, u64::from(val), 256)?;
        let mod_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_NAT_MOD);
        let mod_rw = tp.app2_eq(mod_c, u_b, p8_eq);
        let bton_r = ref_core(core_ref, tp, prov.byte_to_nat_of_nat)?;
        let bton_i = tp.inst_term(bton_r, vec![(0, nat, vu)]);
        let btn = checker_forge::num_lemmas::prove_cf_byte_to_nat(tp, prov, num, val);
        let btn_s = tp.sym(btn);
        let eq_btn = tp.trans_chain(&[bton_i, mod_rw, m_eq, btn_s]);
        let inj_r = ref_core(core_ref, tp, bundle.hoare.byte_to_nat_inj)?;
        let ntb_vu = archive_theories::prov_holw_v2::mk_nat_to_byte(tp.arena_mut(), vu);
        let bl = mk_byte_lit(tp.arena_mut(), val);
        let inj_i = tp.inst_term(inj_r, vec![(0, byte, ntb_vu), (1, byte, bl)]);
        Ok(tp.mp(l, inj_i, eq_btn))
    };
    let prove_enc_le16_small = |core_ref: &Core, tp: &mut TheoryProof<'_>, v: u16| -> Result<Step, String> {
        assert!(v < 256);
        let byte = ty_byte(tp.arena_mut());
        let v_u = mk_nat_lit(tp.arena_mut(), u32::from(v));
        let u_e = unfold_const_app(core_ref, tp, C_ENC_LE16, &[], &[v_u])?;
        let u_v = prove_cf_unary_eq_num(tp, prov, num, u32::from(v));
        let p8 = ref_core(core_ref, tp, num.pow2_8_eq_num)?;
        let div_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_NAT_DIV);
        let ntb_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_NAT_TO_BYTE);
        let (q, _) = prove_cf_div_mod(tp, prov, num, u64::from(v), 256)?;
        let b0 = (v & 0xFF) as u8;
        let b1 = (v >> 8) as u8;
        let nb0 = prove_nat_to_byte_lit(core_ref, tp, b0)?;
        let q_ap = tp.app2_eq(div_c, u_v, p8);
        let ub1 = prove_cf_unary_eq_num(tp, prov, num, u32::from(b1));
        let ub1_s = tp.sym(ub1);
        let q_eq = tp.trans_chain(&[q_ap, q, ub1_s]);
        let ap_q = tp.app_eq(ntb_c, q_eq);
        let bl1 = prove_nat_to_byte_lit(core_ref, tp, b1)?;
        let nb1 = tp.trans(ap_q, bl1);
        let bcons_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_BCONS);
        let bnil_eq = unfold_const_app(core_ref, tp, archive_theories::prov_holw_v2::C_BNIL, &[], &[])?;
        let (_, _, nil_b) = dest_eq_res(tp, bnil_eq.concl, "bnil")?;
        let c1_raw = tp.app2_eq(bcons_c, nb1, bnil_eq);
        let (_, _, b1_lit) = dest_eq_res(tp, nb1.concl, "b1l")?;
        let u_bc1 = unfold_const_app(core_ref, tp, archive_theories::prov_holw_v2::C_BCONS, &[], &[b1_lit, nil_b])?;
        let c1 = tp.trans(c1_raw, u_bc1);
        let (_, _, t1_lit) = dest_eq_res(tp, c1.concl, "t1l")?;
        let c0_raw = tp.app2_eq(bcons_c, nb0, c1);
        let (_, _, b0_lit) = dest_eq_res(tp, nb0.concl, "b0l")?;
        let u_bc0 = unfold_const_app(core_ref, tp, archive_theories::prov_holw_v2::C_BCONS, &[], &[b0_lit, t1_lit])?;
        let c0 = tp.trans(c0_raw, u_bc0);
        let _ = byte;
        Ok(tp.trans(u_e, c0))
    };
    let prove_enc_le32_small = |core_ref: &Core, tp: &mut TheoryProof<'_>, v: u32| -> Result<Step, String> {
        assert!(v < 256);
        let byte = ty_byte(tp.arena_mut());
        let v_u = mk_nat_lit(tp.arena_mut(), v);
        let u_e = unfold_const_app(core_ref, tp, C_ENC_LE32, &[], &[v_u])?;
        let u_v = prove_cf_unary_eq_num(tp, prov, num, v);
        let p8 = ref_core(core_ref, tp, num.pow2_8_eq_num)?;
        let div_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_NAT_DIV);
        let ntb_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_NAT_TO_BYTE);
        let bs = v.to_le_bytes();
        let (q1, _) = prove_cf_div_mod(tp, prov, num, u64::from(v), 256)?;
        let (q2, _) = prove_cf_div_mod(tp, prov, num, u64::from(v >> 8), 256)?;
        let (q3, _) = prove_cf_div_mod(tp, prov, num, u64::from(v >> 16), 256)?;

        let e0 = prove_nat_to_byte_lit(core_ref, tp, bs[0])?;

        let d1_ap = tp.app2_eq(div_c, u_v, p8);
        let d1 = tp.trans(d1_ap, q1);
        let ub1 = prove_cf_unary_eq_num(tp, prov, num, u32::from(bs[1]));
        let ub1_s = tp.sym(ub1);
        let d1_u = tp.trans(d1, ub1_s);
        let ap1 = tp.app_eq(ntb_c, d1_u);
        let bl1 = prove_nat_to_byte_lit(core_ref, tp, bs[1])?;
        let e1 = tp.trans(ap1, bl1);

        let d2_ap = tp.app2_eq(div_c, d1, p8);
        let d2 = tp.trans(d2_ap, q2);
        let ub2 = prove_cf_unary_eq_num(tp, prov, num, u32::from(bs[2]));
        let ub2_s = tp.sym(ub2);
        let d2_u = tp.trans(d2, ub2_s);
        let ap2 = tp.app_eq(ntb_c, d2_u);
        let bl2 = prove_nat_to_byte_lit(core_ref, tp, bs[2])?;
        let e2 = tp.trans(ap2, bl2);

        let d3_ap = tp.app2_eq(div_c, d2, p8);
        let ub3 = prove_cf_unary_eq_num(tp, prov, num, u32::from(bs[3]));
        let ub3_s = tp.sym(ub3);
        let d3_u = tp.trans_chain(&[d3_ap, q3, ub3_s]);
        let ap3 = tp.app_eq(ntb_c, d3_u);
        let bl3 = prove_nat_to_byte_lit(core_ref, tp, bs[3])?;
        let e3 = tp.trans(ap3, bl3);

        let bcons_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_BCONS);
        let mut cur = unfold_const_app(core_ref, tp, archive_theories::prov_holw_v2::C_BNIL, &[], &[])?;
        for ek in [e3, e2, e1, e0] {
            let (_, _, b_lit) = dest_eq_res(tp, ek.concl, "ek")?;
            let (_, _, t_lit) = dest_eq_res(tp, cur.concl, "tl")?;
            let raw = tp.app2_eq(bcons_c, ek, cur);
            let u_bc = unfold_const_app(core_ref, tp, archive_theories::prov_holw_v2::C_BCONS, &[], &[b_lit, t_lit])?;
            cur = tp.trans(raw, u_bc);
        }
        let _ = byte;
        Ok(tp.trans(u_e, cur))
    };
    let prove_append_lit = |tp: &mut TheoryProof<'_>, bs: &[u8], ys: TermId| -> Step {
        let byte = ty_byte(tp.arena_mut());
        let cons_b = tp.arena_mut().mk_const(archive_theories::nat_list::C_CONS, vec![byte]);
        let mut cur_xs = mk_nil(tp.arena_mut(), byte);
        let mut cur_eq = append_nil_step(tp, nl, byte, ys);
        for &bv in bs.iter().rev() {
            let bl = mk_byte_lit(tp.arena_mut(), bv);
            let s1 = append_cons_step(tp, nl, byte, bl, cur_xs, ys);
            let r_bl = tp.refl(bl);
            let s2 = tp.app2_eq(cons_b, r_bl, cur_eq);
            cur_eq = tp.trans(s1, s2);
            cur_xs = mk_cons(tp.arena_mut(), byte, bl, cur_xs);
        }
        cur_eq
    };

    let prove_bcons_eq = |core_ref: &Core, tp: &mut TheoryProof<'_>, tag: u8, tail_eq: Step| -> Result<Step, String> {
        let bcons_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_BCONS);
        let bt = mk_byte_lit(tp.arena_mut(), tag);
        let r_bt = tp.refl(bt);
        let raw = tp.app2_eq(bcons_c, r_bt, tail_eq);
        let (_, _, t_rhs) = dest_eq_res(tp, tail_eq.concl, "bc_tl")?;
        let u_bc = unfold_const_app(core_ref, tp, archive_theories::prov_holw_v2::C_BCONS, &[], &[bt, t_rhs])?;
        Ok(tp.trans(raw, u_bc))
    };

    // Admit `canon_type(HTY_BOOL)` and `canon_term(CONST 0 [HTY_BOOL])` once!
    let (canon_bool_h, canon_eqc_h) = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let hty = ty_hty(&mut a);
        let lhty = ty_list(&mut a, hty);
        let nz = mk_nat_zero(&mut a);
        let nil_ty = mk_nil(&mut a, hty);
        let mut tp = TheoryProof::new(&mut a);
        let u_hb = unfold_const_app(core, &mut tp, C_HTY_BOOL, &[], &[])?;
        let ct_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_CANON_TYPE);
        let cta = ref_core(core, &mut tp, prov.canon_type_app)?;
        let cta_i = tp.inst_term(cta, vec![(0, nat, nz), (1, lhty, nil_ty)]);
        let fm_nil = {
            let r = ref_core(core, &mut tp, prov.list_flatmap_nil)?;
            let rt = tp.inst_type(r, vec![(0, hty), (1, byte)]);
            let bs_ty = ty_bytes_v2(tp.arena_mut());
            let fty = tp.arena_mut().ty_fun(hty, bs_ty);
            tp.inst_term(rt, vec![(0, fty, ct_c)])
        };
        let ln_nil_r = ref_core(core, &mut tp, prov.list_len_nil)?;
        let ln_nil = tp.inst_type(ln_nil_r, vec![(0, hty)]);
        let e32_0 = prove_enc_le32_small(core, &mut tp, 0)?;
        let e16_0 = prove_enc_le16_small(core, &mut tp, 0)?;
        let enc16_c = tp.arena_mut().mk_const0(C_ENC_LE16);
        let ap_e16 = tp.app_eq(enc16_c, ln_nil);
        let e16_len = tp.trans(ap_e16, e16_0);
        let app_c = tp.arena_mut().mk_const(C_APPEND, vec![byte]);
        let nil_b = mk_nil(tp.arena_mut(), byte);
        let a2_ap = tp.app2_eq(app_c, e16_len, fm_nil);
        let a2_lit = prove_append_lit(&mut tp, &[0, 0], nil_b);
        let a2 = tp.trans(a2_ap, a2_lit);
        let z2_lit = mk_bytes_lit(tp.arena_mut(), &[0, 0]);
        let a1_ap = tp.app2_eq(app_c, e32_0, a2);
        let a1_lit = prove_append_lit(&mut tp, &[0, 0, 0, 0], z2_lit);
        let a1 = tp.trans(a1_ap, a1_lit);
        let ct_hb = tp.app_eq(ct_c, u_hb);
        let c_b1 = prove_bcons_eq(core, &mut tp, 1, a1)?;
        let _ = tp.trans_chain(&[ct_hb, cta_i, c_b1]);
        let h_cb = admit_tp(core, &tp, "e2e_canon_bool")?;

        // `canon_term(CONST 0 [HTY_BOOL]) = [2, 0,0,0,0, 1,0, 1, 0,0,0,0, 0,0]` (14 bytes)
        let mut a2 = TheoryArena::new();
        register_cf_vm_sigs(&mut a2);
        let nat = ty_nat(&mut a2);
        let byte = ty_byte(&mut a2);
        let hty = ty_hty(&mut a2);
        let lhty = ty_list(&mut a2, hty);
        let nz = mk_nat_zero(&mut a2);
        let hbool = mk_hty_bool(&mut a2);
        let nil_ty = mk_nil(&mut a2, hty);
        let tys1 = mk_cons(&mut a2, hty, hbool, nil_ty);
        let mut tp2 = TheoryProof::new(&mut a2);
        let ctc = ref_core(core, &mut tp2, prov.canon_term_const)?;
        let ctc_i = tp2.inst_term(ctc, vec![(0, nat, nz), (1, lhty, tys1)]);
        let ct_c = tp2.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_CANON_TYPE);
        let bs_ty = ty_bytes_v2(tp2.arena_mut());
        let fty = tp2.arena_mut().ty_fun(hty, bs_ty);
        let fm_nil_r = ref_core(core, &mut tp2, prov.list_flatmap_nil)?;
        let fm_nil_t = tp2.inst_type(fm_nil_r, vec![(0, hty), (1, byte)]);
        let fm_nil = tp2.inst_term(fm_nil_t, vec![(0, fty, ct_c)]);
        let fm_cons_r = ref_core(core, &mut tp2, prov.list_flatmap_cons)?;
        let fm_cons_t = tp2.inst_type(fm_cons_r, vec![(0, hty), (1, byte)]);
        let fm_cons = tp2.inst_term(fm_cons_t, vec![(0, fty, ct_c), (1, hty, hbool), (2, lhty, nil_ty)]);
        let cb_eq = ref_core(core, &mut tp2, h_cb)?;
        let app_c = tp2.arena_mut().mk_const(C_APPEND, vec![byte]);
        let nil_b = mk_nil(tp2.arena_mut(), byte);
        let bool_bs = [1u8, 0, 0, 0, 0, 0, 0];
        let fm_ap = tp2.app2_eq(app_c, cb_eq, fm_nil);
        let fm_lit = prove_append_lit(&mut tp2, &bool_bs, nil_b);
        let fm_eq = tp2.trans_chain(&[fm_cons, fm_ap, fm_lit]);
        let ln_nil_r = ref_core(core, &mut tp2, prov.list_len_nil)?;
        let ln_nil = tp2.inst_type(ln_nil_r, vec![(0, hty)]);
        let ln_cons_r = ref_core(core, &mut tp2, prov.list_len_cons)?;
        let ln_cons = tp2.inst_type(ln_cons_r, vec![(0, hty)]);
        let suc_c = tp2.arena_mut().mk_const0(archive_theories::nat_list::C_NAT_SUC);
        let lc_i = tp2.inst_term(ln_cons, vec![(0, hty, hbool), (1, lhty, nil_ty)]);
        let ap_s = tp2.app_eq(suc_c, ln_nil);
        let len1 = tp2.trans(lc_i, ap_s);
        let enc16_c = tp2.arena_mut().mk_const0(C_ENC_LE16);
        let ap_e16 = tp2.app_eq(enc16_c, len1);
        let e16_1_v = prove_enc_le16_small(core, &mut tp2, 1)?;
        let e16_1 = tp2.trans(ap_e16, e16_1_v);
        let e32_0 = prove_enc_le32_small(core, &mut tp2, 0)?;
        let bool_lit = mk_bytes_lit(tp2.arena_mut(), &bool_bs);
        let tail9 = mk_bytes_lit(tp2.arena_mut(), &[1, 0, 1, 0, 0, 0, 0, 0, 0]);
        let a2_ap = tp2.app2_eq(app_c, e16_1, fm_eq);
        let a2_lit = prove_append_lit(&mut tp2, &[1, 0], bool_lit);
        let a2_eq = tp2.trans(a2_ap, a2_lit);
        let a1_ap = tp2.app2_eq(app_c, e32_0, a2_eq);
        let a1_lit = prove_append_lit(&mut tp2, &[0, 0, 0, 0], tail9);
        let a1_eq = tp2.trans(a1_ap, a1_lit);
        let c_b2 = prove_bcons_eq(core, &mut tp2, 0x12, a1_eq)?;
        let _ = tp2.trans(ctc_i, c_b2);
        let h_ce = admit_tp(core, &tp2, "e2e_canon_eq_const")?;
        (h_cb, h_ce)
    };

    // Admit `canon_term(x_k = x_k)` for each `k = 0..n_ctx` in its own tiny `RefThm`!
    let mut canon_ctx_hs = Vec::with_capacity(n_ctx);
    let mut canon_ctx_bs = Vec::with_capacity(n_ctx);
    for k in 0..n_ctx {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let hty = ty_hty(&mut a);
        let htm = ty_htm(&mut a);
        let hbool = mk_hty_bool(&mut a);
        let nk = mk_nat_lit(&mut a, k as u32);
        let xk = mk_htm_fvar(&mut a, nk, hbool);
        let nz = mk_nat_zero(&mut a);
        let nil_ty = mk_nil(&mut a, hty);
        let tys1 = mk_cons(&mut a, hty, hbool, nil_ty);
        let eq_c = mk_htm_const(&mut a, nz, tys1);
        let app1_tm = mk_htm_app(&mut a, eq_c, xk);
        let mut tp = TheoryProof::new(&mut a);

        let ctf = ref_core(core, &mut tp, prov.canon_term_fvar)?;
        let cta = ref_core(core, &mut tp, prov.canon_term_app)?;
        let cb = ref_core(core, &mut tp, canon_bool_h)?;
        let ce = ref_core(core, &mut tp, canon_eqc_h)?;
        let app_c = tp.arena_mut().mk_const(C_APPEND, vec![byte]);

        let e32_k = prove_enc_le32_small(core, &mut tp, k as u32)?;
        let bool_bs = [1u8, 0, 0, 0, 0, 0, 0];
        let mut fvar_bs = vec![0x11u8];
        fvar_bs.extend_from_slice(&(k as u32).to_le_bytes());
        fvar_bs.extend_from_slice(&bool_bs);
        let bool_lit = mk_bytes_lit(tp.arena_mut(), &bool_bs);
        let fv_ap = tp.app2_eq(app_c, e32_k, cb);
        let fv_lit = prove_append_lit(&mut tp, &(k as u32).to_le_bytes(), bool_lit);
        let fvar_tail = tp.trans(fv_ap, fv_lit);
        let ctf_i = tp.inst_term(ctf, vec![(0, nat, nk), (1, hty, hbool)]);
        let c_b1 = prove_bcons_eq(core, &mut tp, 0x11, fvar_tail)?;
        let c_xk = tp.trans(ctf_i, c_b1);

        let eqc_bs = [0x12u8, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0];
        let mut app1_bs = vec![0x13u8];
        app1_bs.extend_from_slice(&eqc_bs);
        app1_bs.extend_from_slice(&fvar_bs);
        let fvar_lit = mk_bytes_lit(tp.arena_mut(), &fvar_bs);
        let a1_ap = tp.app2_eq(app_c, ce, c_xk);
        let a1_lit = prove_append_lit(&mut tp, &eqc_bs, fvar_lit);
        let a1_tail = tp.trans(a1_ap, a1_lit);
        let cta1 = tp.inst_term(cta, vec![(0, htm, eq_c), (1, htm, xk)]);
        let c_b3 = prove_bcons_eq(core, &mut tp, 0x13, a1_tail)?;
        let c_app1 = tp.trans(cta1, c_b3);

        let mut full_bs = vec![0x13u8];
        full_bs.extend_from_slice(&app1_bs);
        full_bs.extend_from_slice(&fvar_bs);
        let a2_ap = tp.app2_eq(app_c, c_app1, c_xk);
        let a2_lit = prove_append_lit(&mut tp, &app1_bs, fvar_lit);
        let a2_tail = tp.trans(a2_ap, a2_lit);
        let cta2 = tp.inst_term(cta, vec![(0, htm, app1_tm), (1, htm, xk)]);
        let c_b3_2 = prove_bcons_eq(core, &mut tp, 0x13, a2_tail)?;
        let c_app2 = tp.trans(cta2, c_b3_2);

        let u_eq = unfold_const_app(core, &mut tp, C_HTM_EQ, &[], &[hbool, xk, xk])?;
        let ct_tm_c = tp.arena_mut().mk_const0(C_CANON_TERM);
        let ap_ct = tp.app_eq(ct_tm_c, u_eq);
        let _ = tp.trans(ap_ct, c_app2);
        canon_ctx_hs.push(admit_tp(core, &tp, &format!("e2e_canon_ctx_{k}"))?);
        canon_ctx_bs.push(full_bs);
    }

    // Admit `canon_term(cl_dst)` = `canon_term((x0=x0) = (x0=x0))`
    let (canon_dst_h, canon_dst_bs) = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let byte = ty_byte(&mut a);
        let hty = ty_hty(&mut a);
        let htm = ty_htm(&mut a);
        let hbool = mk_hty_bool(&mut a);
        let nz = mk_nat_zero(&mut a);
        let x0 = mk_htm_fvar(&mut a, nz, hbool);
        let cl_src = mk_htm_eq(&mut a, hbool, x0, x0);
        let nil_ty = mk_nil(&mut a, hty);
        let tys1 = mk_cons(&mut a, hty, hbool, nil_ty);
        let eq_c = mk_htm_const(&mut a, nz, tys1);
        let app1_tm = mk_htm_app(&mut a, eq_c, cl_src);
        let mut tp = TheoryProof::new(&mut a);
        let cta = ref_core(core, &mut tp, prov.canon_term_app)?;
        let ce = ref_core(core, &mut tp, canon_eqc_h)?;
        let c0 = ref_core(core, &mut tp, canon_ctx_hs[0])?;
        let app_c = tp.arena_mut().mk_const(C_APPEND, vec![byte]);
        let eqc_bs = [0x12u8, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0];
        let src_bs = &canon_ctx_bs[0];
        let src_lit = mk_bytes_lit(tp.arena_mut(), src_bs);
        let mut app1_bs = vec![0x13u8];
        app1_bs.extend_from_slice(&eqc_bs);
        app1_bs.extend_from_slice(src_bs);
        let a1_ap = tp.app2_eq(app_c, ce, c0);
        let a1_lit = prove_append_lit(&mut tp, &eqc_bs, src_lit);
        let a1_tail = tp.trans(a1_ap, a1_lit);
        let cta1 = tp.inst_term(cta, vec![(0, htm, eq_c), (1, htm, cl_src)]);
        let c_b3 = prove_bcons_eq(core, &mut tp, 0x13, a1_tail)?;
        let c_app1 = tp.trans(cta1, c_b3);
        let mut full_bs = vec![0x13u8];
        full_bs.extend_from_slice(&app1_bs);
        full_bs.extend_from_slice(src_bs);
        let a2_ap = tp.app2_eq(app_c, c_app1, c0);
        let a2_lit = prove_append_lit(&mut tp, &app1_bs, src_lit);
        let a2_tail = tp.trans(a2_ap, a2_lit);
        let cta2 = tp.inst_term(cta, vec![(0, htm, app1_tm), (1, htm, cl_src)]);
        let c_b3_2 = prove_bcons_eq(core, &mut tp, 0x13, a2_tail)?;
        let c_app2 = tp.trans(cta2, c_b3_2);
        let u_eq = unfold_const_app(core, &mut tp, C_HTM_EQ, &[], &[hbool, cl_src, cl_src])?;
        let ct_tm_c = tp.arena_mut().mk_const0(C_CANON_TERM);
        let ap_ct = tp.app_eq(ct_tm_c, u_eq);
        let _ = tp.trans(ap_ct, c_app2);
        (admit_tp(core, &tp, "e2e_canon_dst")?, full_bs)
    };

    // Finally prove `⊢ C_PROV_HOLW_V2 (mk_bytes_lit expected_pkg)`!
    let mut a = TheoryArena::new();
    register_cf_vm_sigs(&mut a);
    let nat = ty_nat(&mut a);
    let byte = ty_byte(&mut a);
    let hty = ty_hty(&mut a);
    let htm = ty_htm(&mut a);
    let lhtm = ty_list(&mut a, htm);
    let tyc_e = ty_pair(&mut a, nat, nat);
    let ltyc = ty_list(&mut a, tyc_e);
    let ar_ty = ty_pair(&mut a, nat, hty);
    let const_e = ty_pair(&mut a, nat, ar_ty);
    let lconst = ty_list(&mut a, const_e);
    let sig0 = mk_sig0(&mut a);
    let hbool = mk_hty_bool(&mut a);
    let mut ctx_elems = Vec::with_capacity(n_ctx);
    for k in 0..n_ctx {
        let nk = mk_nat_lit(&mut a, k as u32);
        let xk = mk_htm_fvar(&mut a, nk, hbool);
        ctx_elems.push(mk_htm_eq(&mut a, hbool, xk, xk));
    }
    let cl_dst = mk_htm_eq(&mut a, hbool, ctx_elems[0], ctx_elems[0]);
    let ctx = mk_htm_list(&mut a, &ctx_elems);
    let mut tp = TheoryProof::new(&mut a);

    let u_enc = unfold_const_app(core, &mut tp, C_ENCODE_PKG, &[], &[sig0, ctx, cl_dst])?;
    let nil_tyc = mk_nil(tp.arena_mut(), tyc_e);
    let nil_const = mk_nil(tp.arena_mut(), const_e);
    let fst_eq = tp.fst_pair_step(l, ltyc, lconst, nil_tyc, nil_const);
    let snd_eq = tp.snd_pair_step(l, ltyc, lconst, nil_tyc, nil_const);
    let (_, fst_tm, _) = dest_eq_res(&tp, fst_eq.concl, "enc fst")?;
    let (_, snd_tm, _) = dest_eq_res(&tp, snd_eq.concl, "enc snd")?;
    let (_, _, u_rhs) = dest_eq_res(&tp, u_enc.concl, "enc u")?;
    let rw_p = rewrite_subterms(&mut tp, u_rhs, &[(fst_tm, fst_eq), (snd_tm, snd_eq)])?;
    let u2 = tp.trans(u_enc, rw_p);

    // Evaluate each sub-piece of `u2`:
    let e32_0 = prove_enc_le32_small(core, &mut tp, 0)?;
    let enc32_c = tp.arena_mut().mk_const0(C_ENC_LE32);
    let ln_tyc_r = ref_core(core, &mut tp, prov.list_len_nil)?;
    let ln_tyc_t = tp.inst_type(ln_tyc_r, vec![(0, tyc_e)]);
    let ln_tyc_ap = tp.app_eq(enc32_c, ln_tyc_t);
    let ln_tyc = tp.trans(ln_tyc_ap, e32_0);
    let ln_con_t = tp.inst_type(ln_tyc_r, vec![(0, const_e)]);
    let ln_con_ap = tp.app_eq(enc32_c, ln_con_t);
    let ln_con = tp.trans(ln_con_ap, e32_0);

    let bs_ty = ty_bytes_v2(tp.arena_mut());
    let fm_tyc = {
        let r = ref_core(core, &mut tp, prov.list_flatmap_nil)?;
        let rt = tp.inst_type(r, vec![(0, tyc_e), (1, byte)]);
        let fty = tp.arena_mut().ty_fun(tyc_e, bs_ty);
        let f_tm = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_ENC_TYC_ENTRY);
        tp.inst_term(rt, vec![(0, fty, f_tm)])
    };
    let fm_con = {
        let r = ref_core(core, &mut tp, prov.list_flatmap_nil)?;
        let rt = tp.inst_type(r, vec![(0, const_e), (1, byte)]);
        let fty = tp.arena_mut().ty_fun(const_e, bs_ty);
        let f_tm = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_ENC_CONST_ENTRY);
        tp.inst_term(rt, vec![(0, fty, f_tm)])
    };

    // `ENC_LE32 (LIST_LEN ctx) = (n_ctx as u32).to_le_bytes()`
    let ln_ctx = {
        let ln_nil = tp.inst_type(ln_tyc_r, vec![(0, htm)]);
        let ln_cons_r = ref_core(core, &mut tp, prov.list_len_cons)?;
        let ln_cons = tp.inst_type(ln_cons_r, vec![(0, htm)]);
        let suc_c = tp.arena_mut().mk_const0(archive_theories::nat_list::C_NAT_SUC);
        let mut cur_l = mk_nil(tp.arena_mut(), htm);
        let mut cur_eq = ln_nil;
        for k in (0..n_ctx).rev() {
            let ek = ctx_elems[k];
            let s1 = tp.inst_term(ln_cons, vec![(0, htm, ek), (1, lhtm, cur_l)]);
            let s2 = tp.app_eq(suc_c, cur_eq);
            cur_eq = tp.trans(s1, s2);
            cur_l = mk_cons(tp.arena_mut(), htm, ek, cur_l);
        }
        let ap_e = tp.app_eq(enc32_c, cur_eq);
        let e32_n = prove_enc_le32_small(core, &mut tp, n_ctx as u32)?;
        tp.trans(ap_e, e32_n)
    };

    // `FLATMAP C_CANON_TERM ctx = all ctx bytes`
    let ct_tm_c = tp.arena_mut().mk_const0(C_CANON_TERM);
    let fty_tm = tp.arena_mut().ty_fun(htm, bs_ty);
    let fm_nil_r = ref_core(core, &mut tp, prov.list_flatmap_nil)?;
    let fm_nil_t = tp.inst_type(fm_nil_r, vec![(0, htm), (1, byte)]);
    let fm_nil_tm = tp.inst_term(fm_nil_t, vec![(0, fty_tm, ct_tm_c)]);
    let fm_cons_r = ref_core(core, &mut tp, prov.list_flatmap_cons)?;
    let fm_cons_tm = tp.inst_type(fm_cons_r, vec![(0, htm), (1, byte)]);
    let app_c = tp.arena_mut().mk_const(C_APPEND, vec![byte]);
    let mut cur_tail_tm = mk_nil(tp.arena_mut(), htm);
    let mut cur_fm_eq = fm_nil_tm;
    let mut cur_fm_bs: Vec<u8> = Vec::new();
    for k in (0..n_ctx).rev() {
        let ek = ctx_elems[k];
        let s1 = tp.inst_term(fm_cons_tm, vec![(0, fty_tm, ct_tm_c), (1, htm, ek), (2, lhtm, cur_tail_tm)]);
        let ck_eq = ref_core(core, &mut tp, canon_ctx_hs[k])?;
        let tail_lit = mk_bytes_lit(tp.arena_mut(), &cur_fm_bs);
        let s2 = tp.app2_eq(app_c, ck_eq, cur_fm_eq);
        let s3 = prove_append_lit(&mut tp, &canon_ctx_bs[k], tail_lit);
        cur_fm_eq = tp.trans_chain(&[s1, s2, s3]);
        cur_tail_tm = mk_cons(tp.arena_mut(), htm, ek, cur_tail_tm);
        let mut next_bs = canon_ctx_bs[k].clone();
        next_bs.extend_from_slice(&cur_fm_bs);
        cur_fm_bs = next_bs;
    }

    let c_dst_eq = ref_core(core, &mut tp, canon_dst_h)?;
    let (_, _, rhs2) = dest_eq_res(&tp, u2.concl, "enc u2")?;
    let (_, t_ln_tyc, _) = dest_eq_res(&tp, ln_tyc.concl, "r1")?;
    let (_, t_fm_tyc, _) = dest_eq_res(&tp, fm_tyc.concl, "r2")?;
    let (_, t_ln_con, _) = dest_eq_res(&tp, ln_con.concl, "r3")?;
    let (_, t_fm_con, _) = dest_eq_res(&tp, fm_con.concl, "r4")?;
    let (_, t_ln_ctx, _) = dest_eq_res(&tp, ln_ctx.concl, "r5")?;
    let (_, t_fm_ctx, _) = dest_eq_res(&tp, cur_fm_eq.concl, "r6")?;
    let (_, t_c_dst, _) = dest_eq_res(&tp, c_dst_eq.concl, "r7")?;
    let rw_all = rewrite_subterms(
        &mut tp,
        rhs2,
        &[
            (t_ln_tyc, ln_tyc),
            (t_fm_tyc, fm_tyc),
            (t_ln_con, ln_con),
            (t_fm_con, fm_con),
            (t_ln_ctx, ln_ctx),
            (t_fm_ctx, cur_fm_eq),
            (t_c_dst, c_dst_eq),
        ],
    )?;
    let u3 = tp.trans(u2, rw_all);

    // Flatten `APPEND (APPEND z4 NIL) (APPEND (APPEND z4 NIL) (APPEND (APPEND nctx fm) dst))`!
    let nil_b = mk_nil(tp.arena_mut(), byte);
    let fm_lit = mk_bytes_lit(tp.arena_mut(), &cur_fm_bs);
    let dst_lit = mk_bytes_lit(tp.arena_mut(), &canon_dst_bs);
    let r_dst = tp.refl(dst_lit);
    let nctx_bs = (n_ctx as u32).to_le_bytes();
    let eq_ptyc = prove_append_lit(&mut tp, &[0, 0, 0, 0], nil_b);
    let eq_pconst = prove_append_lit(&mut tp, &[0, 0, 0, 0], nil_b);
    let eq_pctx = prove_append_lit(&mut tp, &nctx_bs, fm_lit);
    let mut b_pctx = nctx_bs.to_vec();
    b_pctx.extend_from_slice(&cur_fm_bs);
    let a2_ap = tp.app2_eq(app_c, eq_pctx, r_dst);
    let a2_lit = prove_append_lit(&mut tp, &b_pctx, dst_lit);
    let a2 = tp.trans(a2_ap, a2_lit);
    let mut b_2 = b_pctx.clone();
    b_2.extend_from_slice(&canon_dst_bs);
    let b2_lit = mk_bytes_lit(tp.arena_mut(), &b_2);
    let a1_ap = tp.app2_eq(app_c, eq_pconst, a2);
    let a1_lit = prove_append_lit(&mut tp, &[0, 0, 0, 0], b2_lit);
    let a1 = tp.trans(a1_ap, a1_lit);
    let mut b_1 = vec![0u8; 4];
    b_1.extend_from_slice(&b_2);
    let b1_lit = mk_bytes_lit(tp.arena_mut(), &b_1);
    let a0_ap = tp.app2_eq(app_c, eq_ptyc, a1);
    let a0_lit = prove_append_lit(&mut tp, &[0, 0, 0, 0], b1_lit);
    let a0 = tp.trans(a0_ap, a0_lit);
    let mut b_0 = vec![0u8; 4];
    b_0.extend_from_slice(&b_1);
    assert_eq!(b_0.as_slice(), expected_pkg, "encoded pkg bytes must match");
    let enc_eq_lit = tp.trans(u3, a0);

    let p_enc = ref_core(core, &mut tp, prov_enc_h)?;
    let prov_c = tp.arena_mut().mk_const0(C_PROV_HOLW_V2);
    let ap_prov = tp.app_eq(prov_c, enc_eq_lit);
    let _ = tp.eq_mp(ap_prov, p_enc);
    admit_tp(core, &tp, "e2e_512b_prov_holw_lit")
}

/// Builds the live E2E checker `K_synth_512`:
/// 1. Checks `claim_len == expected_pkg.len()` (else `Reject`) and `cert_len == 0` (else `Fallback`).
/// 2. Verifies the 512-byte `sig ++ ctx` prefix via `emit_check_bytes_exact_chunked`.
/// 3. Verifies the remaining bytes of `expected_pkg` via `emit_check_bytes_exact_chunked`.
/// 4. Exercises `STORE64`/`LOAD64` in scratch RAM (`SCRATCH_REGION_0 >= MAX_CHK_ENV`) +
///    a `CheckIR::While` countdown loop (`3 -> 0`), then `Return(Accept)`.
fn build_synth_512_checker(expected_pkg: &[u8]) -> (CompiledChecker, CheckBytesSpec, CheckBytesSpec) {
    let v_zero = VarId(0);
    let v_tmp1 = VarId(1);
    let v_tmp2 = VarId(2);
    let v_base = VarId(3);
    let v_ram = VarId(4);
    let v_cnt = VarId(5);

    let mut b = IrBuilder::new();
    // 1. Header checks: claim_len == expected_pkg.len(), cert_len == 0
    b.let_const(v_zero, 0);
    b.load(v_tmp1, MemWidth::U32, v_zero, OFF_CLAIM_LEN);
    b.binop(v_tmp2, BinOpKind::Eq, v_tmp1, expected_pkg.len() as u64);
    b.guard_reject(v_tmp2);
    b.load(v_tmp1, MemWidth::U32, v_zero, OFF_CERT_LEN);
    b.binop(v_tmp2, BinOpKind::Eq, v_tmp1, 0u64);
    b.guard_fallback(v_tmp2);

    // 2. 512-byte fixed `sig ++ ctx` prefix verification (exercises automatic RefThm chunking!)
    let spec_512 = emit_check_bytes_exact_chunked(
        &mut b,
        v_base,
        OFF_PKG_START,
        &expected_pkg[..512],
        v_tmp1,
        v_tmp2,
        ReturnCode::Reject,
    );
    // 3. Remaining bytes of `expected_pkg`
    let spec_tail = emit_check_bytes_exact_chunked(
        &mut b,
        v_base,
        OFF_PKG_START + 512,
        &expected_pkg[512..],
        v_tmp1,
        v_tmp2,
        ReturnCode::Reject,
    );

    // 4. Scratch RAM `STORE64` / `LOAD64` (`SCRATCH_REGION_0 = 0x400000 >= MAX_CHK_ENV`) + `While` loop!
    b.let_const(v_ram, SCRATCH_REGION_0);
    b.let_const(v_cnt, 3);
    b.store(v_cnt, MemWidth::U64, v_ram, 0);
    b.load(v_cnt, MemWidth::U64, v_ram, 0);
    let mut loop_body = IrBuilder::new();
    loop_body.binop(v_cnt, BinOpKind::Sub, v_cnt, 1u64);
    b.while_nz(v_cnt, LoopInvHol::named("scratch_countdown"), loop_body.build());
    b.ret(ReturnCode::Accept);

    let compiled = lower_check_ir(&b.build()).expect("lower K_synth_512");
    (compiled, spec_512, spec_tail)
}

#[test]
fn pr49_synth_512b_chunked_ram_while_live_seed_e2e() {
    let t_start = Instant::now();
    let legacy_cas = make_temp_dir("legacy_cas");
    let v2_cas = make_temp_dir("v2_cas");

    // 1. Build 13-ctx package (`sig ++ ctx` = 8 + 4 + 13*40 = 532 bytes >= 512 bytes!)
    const N_CTX: usize = 13;
    let mut term_arena = HolArena::new();
    let ty_b = term_arena.ty_bool();
    let mut ctx_tms = Vec::with_capacity(N_CTX);
    for k in 0..N_CTX {
        let xk = term_arena.mk_fvar(k as u32, ty_b);
        ctx_tms.push(term_arena.mk_eq_typed(ty_b, xk, xk));
    }
    let cl_dst = term_arena.mk_eq_typed(ty_b, ctx_tms[0], ctx_tms[0]);
    let x_other = term_arena.mk_fvar(99, ty_b);
    let cl_other = term_arena.mk_eq_typed(ty_b, x_other, x_other);

    let expected_pkg = encode_pkg_from_arena(&term_arena, &ctx_tms, cl_dst).expect("encode_pkg");
    assert_eq!(expected_pkg.len(), 628, "expected 532B sig+ctx + 96B claim = 628B");

    // 2. Compile `K_synth_512`
    let (compiled, spec_512, spec_tail) = build_synth_512_checker(&expected_pkg);
    assert_eq!(compiled.loops.len(), 1);
    println!(
        "K_synth_512 compiled: {} instrs ({} bytes), hash={}...",
        compiled.n_instrs,
        compiled.code.len(),
        &compiled.checker_hash.to_hex()[..16]
    );

    // Quick reference VM sanity check
    {
        let claim_hash = hash_v2_thm_from_legacy(&term_arena, cl_dst).expect("hash cl_dst");
        let env_ok = pack_chk_env_bytes(&claim_hash, &expected_pkg, &[]).expect("pack ok");
        let out_ok = exec_chkisa_ref(&compiled.code, &env_ok, 10_000).expect("exec ok");
        assert_eq!(out_ok.status, VmStatus::Accept);
    }

    // 3. Admit reflection theories + `CheckerForgeBundle` + `CfRamTheorems` + `ReflectedHolTheorems`
    let mut core = Core::open(&legacy_cas).expect("open legacy CAS");
    let chkvm = archive_theories::chkvm::admit_chkvm_v2(&mut core).expect("admit_chkvm_v2");
    let pin_digest_rust =
        compute_pin_reflect_defgraph(&core).expect("compute PIN_REFLECT_DEFGRAPH");
    let bundle = CheckerForgeBundle::from_chkvm(&mut core, chkvm).expect("CheckerForgeBundle");
    let ram = admit_cf_ram_theorems(&mut core, &bundle).expect("admit_cf_ram_theorems");
    let rhol = admit_reflected_hol_theorems(&mut core, &bundle.chkvm.prov_holw)
        .expect("admit_reflected_hol_theorems");
    let prov_lit_h = admit_prov_holw_512b_pkg(&mut core, &bundle, &rhol, &expected_pkg, N_CTX)
        .expect("admit_prov_holw_512b_pkg");

    // Verify `CfRamTheorems` scratch-slot helpers directly in `0x07`!
    {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let mem_ty = a.ty_fun(nat, byte);
        let vmem = a.mk_fvar(0, mem_ty);
        let val3 = mk_cf_num(&mut a, 3);
        let mut tp = TheoryProof::new(&mut a);
        let _no = prove_mem_store64_load64_nonoverlap(
            &core,
            &mut tp,
            &bundle,
            &ram,
            vmem,
            SCRATCH_REGION_0,
            val3,
            SCRATCH_REGION_0 + 8,
        )
        .expect("nonoverlap");
        let _h_no = admit_tp(&mut core, &tp, "test_ram_nonoverlap_0x07").expect("admit nonoverlap");
    }

    // 4. Synthesize the complete `0x07` soundness proof using `ProofSynth`!
    let mut synth = ProofSynth::from_compiled(&compiled);
    let entries_before_synth = core.entries().len();

    // Locate PC boundaries:
    // Header: pc 0..10 (CONST 0, LOAD32 128, CONST 628, EQ, JZ rej, LOAD32 132, CONST 0, EQ, JZ fb)
    let mut header_end_pc = 0usize;
    let mut jz_seen = 0usize;
    while jz_seen < 2 {
        if compiled.instr_at(header_end_pc).expect("hdr pc")[0] == OP_JZ {
            jz_seen += 1;
        }
        header_end_pc += 1;
    }

    // 4a. 1-call chunked synthesis for the 512-byte prefix + 116-byte tail!
    let (proof_512, pc_after_512) = synth
        .prove_bytes_eq_chunked(&mut core, &bundle, &ram, &compiled, &spec_512, header_end_pc, "k512_pre")
        .expect("prove_bytes_eq_chunked 512B");
    let (proof_tail, pc_after_tail) = synth
        .prove_bytes_eq_chunked(&mut core, &bundle, &ram, &compiled, &spec_tail, pc_after_512, "k512_tail")
        .expect("prove_bytes_eq_chunked tail");
    assert!(
        proof_512.chunk_thms.len() >= 10,
        "512-byte prefix must be chunked into >= 10 RefThm chunks, got {}",
        proof_512.chunk_thms.len()
    );
    println!(
        "Chunked byte-slice proofs admitted: 512B -> {} chunks, tail ({}B) -> {} chunks",
        proof_512.chunk_thms.len(),
        proof_tail.byte_count,
        proof_tail.chunk_thms.len()
    );

    // 4b. Genuinely chain backward from `HALT 1` (`exit_pc`) -> `While` (`prove_while_safe`
    //     with non-trivial `inv_ro_eq` + genuine `a_ih` body stepping) -> `LOAD64` -> `STORE64`
    //     (`prove_mem_store64_preserves_ro` + `prove_mem_store64_load64_same`) -> `CONST 3` ->
    //     `CONST SCRATCH_REGION_0` -> `pc_after_tail`!
    //     Statement: `⊢ vro0 <= C_MAX_CHK_ENV ==> (∀regs mem ro. inv_ro_eq regs mem ro ==> vg)`
    //                `  ==> C_CF_SAFE P pc_after_tail (InvMemRo vmem0 vro0) vg`
    let post_ram_while_h = {
        let lp = &compiled.loops[0];
        let hdr_pc = usize::from(lp.header_pc);
        let body_pc = usize::from(lp.body_start_pc);
        let exit_pc = usize::from(lp.exit_pc);
        let cond_reg = lp.cond_reg;
        let r_ram = compiled.reg_of(VarId(4)).expect("r_ram");
        let r_cnt = compiled.reg_of(VarId(5)).expect("r_cnt");
        assert_eq!(hdr_pc, pc_after_tail + 4, "expected CONST_RAM, CONST_CNT, STORE64, LOAD64 before While");
        let pc_const_ram = pc_after_tail;
        let pc_const_cnt = pc_after_tail + 1;
        let pc_store = pc_after_tail + 2;
        let pc_load = pc_after_tail + 3;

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
        let vi = a.mk_fvar(33, nat);
        let prog = ProgTreeNode::build(&mut a, &compiled.code).expect("prog");

        let rn_ram = mk_cf_num(&mut a, u64::from(r_ram));
        let rn_cnt = mk_cf_num(&mut a, u64::from(r_cnt));
        let n_ram = mk_cf_num(&mut a, SCRATCH_REGION_0);
        let n3 = mk_cf_num(&mut a, 3);
        let bv_ram = mk_bv64_of_nat(&mut a, n_ram);
        let bv3 = mk_bv64_of_nat(&mut a, n3);

        // Non-trivial RO-frame invariant preserved across `STORE64`, `LOAD64`, and `While`:
        // `inv_ro_eq = \regs mem ro. (∀i. i < vro0 ==> mem i = vmem0 i) /\ ro = vro0`
        let inv_ro_eq = {
            let i_lt = archive_theories::prov_holw_v2::mk_nat_lt(&mut a, vi, vro0);
            let mi = a.mk_app(vmem, vi);
            let m0i = a.mk_app(vmem0, vi);
            let eq_mi = a.mk_eq_typed(byte, mi, m0i);
            let imp_i = holw_sdk::mk_c_imp(&mut a, i_lt, eq_mi);
            let all_ro = archive_theories::logic::mk_c_forall(&mut a, 33, nat, imp_i);
            let eq_ro = a.mk_eq_typed(nat, vro, vro0);
            let body = mk_c_and(&mut a, all_ro, eq_ro);
            mk_lam_many(&mut a, &[(30, regs_ty), (31, mem_ty), (32, nat)], body)
        };
        let inv_mem_ro = mk_inv_mem_ro(&mut a, vmem0, vro0);
        let inv_after_load = {
            let iro = mk_app3(&mut a, inv_ro_eq, vregs, vmem, vro);
            let r_c = a.mk_app(vregs, rn_cnt);
            let eq_c = a.mk_eq_typed(bv, r_c, bv3);
            let body = mk_c_and(&mut a, iro, eq_c);
            mk_lam_many(&mut a, &[(30, regs_ty), (31, mem_ty), (32, nat)], body)
        };
        let inv_after_store = {
            let iro = mk_app3(&mut a, inv_ro_eq, vregs, vmem, vro);
            let r_r = a.mk_app(vregs, rn_ram);
            let eq_r = a.mk_eq_typed(bv, r_r, bv_ram);
            let l64 = checker_forge::mk_mem_load64(&mut a, vmem, n_ram);
            let eq_l64 = a.mk_eq_typed(nat, l64, n3);
            let rhs = mk_c_and(&mut a, eq_r, eq_l64);
            let body = mk_c_and(&mut a, iro, rhs);
            mk_lam_many(&mut a, &[(30, regs_ty), (31, mem_ty), (32, nat)], body)
        };
        let inv_before_store = {
            let imr = mk_app3(&mut a, inv_mem_ro, vregs, vmem, vro);
            let r_r = a.mk_app(vregs, rn_ram);
            let eq_r = a.mk_eq_typed(bv, r_r, bv_ram);
            let r_c = a.mk_app(vregs, rn_cnt);
            let eq_c = a.mk_eq_typed(bv, r_c, bv3);
            let rhs = mk_c_and(&mut a, eq_r, eq_c);
            let body = mk_c_and(&mut a, imr, rhs);
            mk_lam_many(&mut a, &[(30, regs_ty), (31, mem_ty), (32, nat)], body)
        };
        let inv_after_const_ram = {
            let imr = mk_app3(&mut a, inv_mem_ro, vregs, vmem, vro);
            let r_r = a.mk_app(vregs, rn_ram);
            let eq_r = a.mk_eq_typed(bv, r_r, bv_ram);
            let body = mk_c_and(&mut a, imr, eq_r);
            mk_lam_many(&mut a, &[(30, regs_ty), (31, mem_ty), (32, nat)], body)
        };
        let h_ro_le_tm = {
            let mce = a.mk_const0(C_MAX_CHK_ENV);
            mk_nat_le(&mut a, vro0, mce)
        };
        let h_accept_goal_tm = {
            let i_app = mk_app3(&mut a, inv_ro_eq, vregs, vmem, vro);
            let imp = holw_sdk::mk_c_imp(&mut a, i_app, vg);
            archive_theories::logic::mk_forall_many(
                &mut a,
                &[(30, regs_ty), (31, mem_ty), (32, nat)],
                imp,
            )
        };

        let mut tp = TheoryProof::new(&mut a);
        let prov = &bundle.chkvm.prov_holw;
        let l = &prov.nat_list.logic;
        let num = &bundle.num;
        let vm = &bundle.vm;
        let mut len_cache = HashMap::new();
        let a_ro_le = tp.assume(h_ro_le_tm);
        let a_accept_goal = tp.assume(h_accept_goal_tm);

        // 1. At `exit_pc` (`HALT 1`): `vg` is derived ONLY here from `inv_ro_eq`!
        let exit_pc_tm = mk_cf_num(tp.arena_mut(), exit_pc as u64);
        let h_exit_safe = prove_safe_goal_at(
            &core,
            &mut tp,
            &bundle,
            prog.term(),
            exit_pc_tm,
            inv_ro_eq,
            vg,
            a_accept_goal,
        )
        .expect("safe_goal_at exit");

        // 2. Across the `While` loop (`hdr_pc .. exit_pc`): genuine induction hypothesis `a_ih`
        //    stepping every body instruction (`CONST r15, 1`, `SUB r_cnt, r_cnt, r15`, `JMP hdr_pc`)
        //    backward into `a_ih` with non-trivial `inv_ro_eq`!
        let h_loop_safe = synth
            .prove_while_safe(
                &core,
                &mut tp,
                &bundle,
                &prog,
                &mut len_cache,
                hdr_pc,
                body_pc,
                exit_pc,
                cond_reg,
                inv_ro_eq,
                inv_ro_eq,
                inv_ro_eq,
                vg,
                h_exit_safe,
                |_tp, _vr, _vm, _vo, a_inv, _a_z| Ok(a_inv),
                |_tp, _vr, _vm, _vo, a_inv, _a_nz| Ok(a_inv),
                |tp, lc, vf, a_ih| {
                    let mut cur_lt = a_ih;
                    for pc in (body_pc..exit_pc).rev() {
                        let step_eq = prove_vm_step_at_pc_norm(
                            &core,
                            tp,
                            &bundle.chkvm,
                            num,
                            &bundle.steps,
                            &prog,
                            lc,
                            pc,
                            vregs,
                            vmem,
                            vro,
                            &[],
                        )?;
                        let (_, _, srhs) = dest_eq_res(tp, step_eq.concl, "body srhs")?;
                        let (_, st_tm) = dest_app_res(tp, srhs, "body st")?;
                        let (nr_body, pc2_tm, nm_body, _) =
                            checker_forge::synth::dest_vm_state_fields(tp, st_tm, "body st")?;
                        let app = mk_app3(tp.arena_mut(), inv_ro_eq, vregs, vmem, vro);
                        let a_app = tp.assume(app);
                        let bt1 = tp.beta_n(inv_ro_eq, &[vregs, vmem, vro]);
                        let body_p = tp.eq_mp(bt1, a_app);
                        let bt2 = tp.beta_n(inv_ro_eq, &[nr_body, vmem, vro]);
                        let p_af = tp.eq_mp_rev(bt2, body_p);

                        let nr_tm = mk_lam_many(
                            tp.arena_mut(),
                            &[(30, regs_ty), (31, mem_ty), (32, nat)],
                            nr_body,
                        );
                        let nm_tm = mk_lam_many(
                            tp.arena_mut(),
                            &[(30, regs_ty), (31, mem_ty), (32, nat)],
                            nm_body,
                        );
                        let bt_nr = tp.beta_n(nr_tm, &[vregs, vmem, vro]);
                        let nr_sym = tp.sym(bt_nr);
                        let bt_nm = tp.beta_n(nm_tm, &[vregs, vmem, vro]);
                        let nm_sym = tp.sym(bt_nm);
                        let rw_s = rewrite_subterms(
                            tp,
                            srhs,
                            &[(nr_body, nr_sym), (nm_body, nm_sym)],
                        )?;
                        let step_l = tp.trans(step_eq, rw_s);
                        let d_st = tp.disch(l, app, step_l);
                        let h_step = tp.forall_intro_many(
                            l,
                            &[(30, regs_ty), (31, mem_ty), (32, nat)],
                            d_st,
                        );
                        let ap1 = tp.app_eq(inv_ro_eq, nr_sym);
                        let ap2 = tp.mk_comb(ap1, nm_sym);
                        let r_ro = tp.refl(vro);
                        let ap3 = tp.mk_comb(ap2, r_ro);
                        let p_post = tp.eq_mp(ap3, p_af);
                        let d_po = tp.disch(l, app, p_post);
                        let h_post = tp.forall_intro_many(
                            l,
                            &[(30, regs_ty), (31, mem_ty), (32, nat)],
                            d_po,
                        );
                        let pc_tm = mk_cf_num(tp.arena_mut(), pc as u64);
                        cur_lt = prove_safe_step_cont(
                            &core,
                            tp,
                            &bundle,
                            prog.term(),
                            Some(vf),
                            pc_tm,
                            pc2_tm,
                            inv_ro_eq,
                            inv_ro_eq,
                            vg,
                            nr_tm,
                            nm_tm,
                            h_step,
                            h_post,
                            cur_lt,
                        )?;
                    }
                    Ok(cur_lt)
                },
            )
            .expect("prove_while_safe");

        // 3. Weaken `inv_after_load` -> `inv_ro_eq` at `hdr_pc`
        let mut cur_s = {
            let sw = ref_core(&core, &mut tp, vm.safe_weaken).expect("safe_weaken");
            let hdr_pc_tm = mk_cf_num(tp.arena_mut(), hdr_pc as u64);
            let sw_i = tp.inst_term(
                sw,
                vec![
                    (0, prog_ty, prog.term()),
                    (1, nat, hdr_pc_tm),
                    (2, inv_ty, inv_after_load),
                    (3, inv_ty, inv_ro_eq),
                    (4, b, vg),
                ],
            );
            let app = mk_app3(tp.arena_mut(), inv_after_load, vregs, vmem, vro);
            let a_app = tp.assume(app);
            let bt = tp.beta_n(inv_after_load, &[vregs, vmem, vro]);
            let b_app = tp.eq_mp(bt, a_app);
            let p_iro = tp.conj_l(l, b_app);
            let d_imp = tp.disch(l, app, p_iro);
            let h_imp = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_imp);
            tp.mp_many(l, sw_i, &[h_imp, h_loop_safe])
        };

        let rep_c = tp.arena_mut().mk_const0(C_REP_BV64);
        let bv_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_BV64_OF_NAT);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
        let l64_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_MEM_LOAD64);
        let s64_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_MEM_STORE64);
        let rse = ref_core(&core, &mut tp, vm.reg_set_eq).expect("rse");
        let rsn = ref_core(&core, &mut tp, vm.reg_set_neq).expect("rsn");
        let cap_eq = ref_core(&core, &mut tp, num.vm_mem_bytes_eq_num).expect("cap_eq");
        let mce_eq = ref_core(&core, &mut tp, num.max_chk_env_eq_num).expect("mce_eq");
        let id_ram = prove_bv64_of_num_id(&core, &mut tp, &bundle, SCRATCH_REGION_0).expect("id_ram");
        let id_3 = prove_bv64_of_num_id(&core, &mut tp, &bundle, 3).expect("id_3");
        let n0_tm = mk_cf_num(tp.arena_mut(), 0);
        let n8_tm = mk_cf_num(tp.arena_mut(), 8);

        // 4. Step backward across `LOAD64 r_cnt, [r_ram + 0]` at `pc_load`
        cur_s = {
            let app = mk_app3(tp.arena_mut(), inv_after_store, vregs, vmem, vro);
            let a_app = tp.assume(app);
            let bt_as = tp.beta_n(inv_after_store, &[vregs, vmem, vro]);
            let b_as = tp.eq_mp(bt_as, a_app);
            let p_iro = tp.conj_l(l, b_as);
            let p_rhs = tp.conj_r(l, b_as);
            let p_ram = tp.conj_l(l, p_rhs);
            let p_l64 = tp.conj_r(l, p_rhs);

            let ap_ram = tp.app_eq(rep_c, p_ram);
            let rep_ram = tp.trans(ap_ram, id_ram);
            let r_0 = tp.refl(n0_tm);
            let ea_ap = tp.app2_eq(add_c, rep_ram, r_0);
            let ea_add = prove_cf_add(&mut tp, prov, num, SCRATCH_REGION_0, 0);
            let ea_eq = tp.trans(ea_ap, ea_add);
            let r_8 = tp.refl(n8_tm);
            let end_ap = tp.app2_eq(add_c, ea_eq, r_8);
            let end_add = prove_cf_add(&mut tp, prov, num, SCRATCH_REGION_0, 8);
            let end_eq = tp.trans(end_ap, end_add);
            let inb_n = prove_cf_le(&mut tp, prov, num, SCRATCH_REGION_0 + 8, VM_MEM_BYTES as u64)
                .expect("inb load64");
            let rw_le = tp.app2_eq(le_c, end_eq, cap_eq);
            let inb = tp.eq_mp_rev(rw_le, inb_n);

            let step_eq = prove_vm_step_at_pc_norm(
                &core,
                &mut tp,
                &bundle.chkvm,
                num,
                &bundle.steps,
                &prog,
                &mut len_cache,
                pc_load,
                vregs,
                vmem,
                vro,
                &[inb],
            )
            .expect("step load64");
            let (_, _, srhs) = dest_eq_res(&tp, step_eq.concl, "load64 srhs").expect("srhs");
            let (_, st_tm) = dest_app_res(&tp, srhs, "load64 st").expect("st");
            let (nr_body, pc2_tm, nm_body, _) =
                checker_forge::synth::dest_vm_state_fields(&tp, st_tm, "load64 st").expect("fields");
            let (_, load_bv_raw) = dest_app_res(&tp, nr_body, "load64 bv").expect("bv");

            let bt_iro1 = tp.beta_n(inv_ro_eq, &[vregs, vmem, vro]);
            let p_iro_b = tp.eq_mp(bt_iro1, p_iro);
            let bt_iro2 = tp.beta_n(inv_ro_eq, &[nr_body, vmem, vro]);
            let p_iro_new = tp.eq_mp_rev(bt_iro2, p_iro_b);

            let rse_cnt = tp.inst_term(
                rse,
                vec![(0, regs_ty, vregs), (1, nat, rn_cnt), (2, bv, load_bv_raw)],
            );
            let r_vm = tp.refl(vmem);
            let l64_ea_eq = tp.app2_eq(l64_c, r_vm, ea_eq);
            let l64_eq_3 = tp.trans(l64_ea_eq, p_l64);
            let bv_eq_3 = tp.app_eq(bv_c, l64_eq_3);
            let p_cnt_new = tp.trans(rse_cnt, bv_eq_3);

            let cj_al = tp.conj(l, p_iro_new, p_cnt_new);
            let bt_al = tp.beta_n(inv_after_load, &[nr_body, vmem, vro]);
            let p_af = tp.eq_mp_rev(bt_al, cj_al);

            let nr_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nr_body);
            let nm_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nm_body);
            let bt_nr = tp.beta_n(nr_tm, &[vregs, vmem, vro]);
            let nr_sym = tp.sym(bt_nr);
            let bt_nm = tp.beta_n(nm_tm, &[vregs, vmem, vro]);
            let nm_sym = tp.sym(bt_nm);
            let rw_s = rewrite_subterms(&mut tp, srhs, &[(nr_body, nr_sym), (nm_body, nm_sym)])
                .expect("rw load64");
            let step_l = tp.trans(step_eq, rw_s);
            let d_st = tp.disch(l, app, step_l);
            let h_step = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_st);
            let ap1 = tp.app_eq(inv_after_load, nr_sym);
            let ap2 = tp.mk_comb(ap1, nm_sym);
            let r_ro = tp.refl(vro);
            let ap3 = tp.mk_comb(ap2, r_ro);
            let p_post = tp.eq_mp(ap3, p_af);
            let d_po = tp.disch(l, app, p_post);
            let h_post = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_po);
            let pc_tm = mk_cf_num(tp.arena_mut(), pc_load as u64);
            prove_safe_step_cont(
                &core,
                &mut tp,
                &bundle,
                prog.term(),
                None,
                pc_tm,
                pc2_tm,
                inv_after_store,
                inv_after_load,
                vg,
                nr_tm,
                nm_tm,
                h_step,
                h_post,
                cur_s,
            )
            .expect("safe_step load64")
        };

        // 5. Step backward across `STORE64 [r_ram + 0], r_cnt` at `pc_store`
        //    using `CfRamTheorems` (`prove_mem_store64_preserves_ro` + `prove_mem_store64_load64_same`)!
        cur_s = {
            let app = mk_app3(tp.arena_mut(), inv_before_store, vregs, vmem, vro);
            let a_app = tp.assume(app);
            let bt_bs = tp.beta_n(inv_before_store, &[vregs, vmem, vro]);
            let b_bs = tp.eq_mp(bt_bs, a_app);
            let p_imr = tp.conj_l(l, b_bs);
            let p_rhs = tp.conj_r(l, b_bs);
            let p_ram = tp.conj_l(l, p_rhs);
            let p_cnt = tp.conj_r(l, p_rhs);
            let bt_imr = tp.beta_n(inv_mem_ro, &[vregs, vmem, vro]);
            let b_imr = tp.eq_mp(bt_imr, p_imr);
            let eq_mem = tp.conj_l(l, b_imr);
            let eq_ro = tp.conj_r(l, b_imr);

            let ap_ram = tp.app_eq(rep_c, p_ram);
            let rep_ram = tp.trans(ap_ram, id_ram);
            let r_0 = tp.refl(n0_tm);
            let ea_ap = tp.app2_eq(add_c, rep_ram, r_0);
            let ea_add = prove_cf_add(&mut tp, prov, num, SCRATCH_REGION_0, 0);
            let ea_eq = tp.trans(ea_ap, ea_add);
            let (_, ea_tm, _) = dest_eq_res(&tp, ea_eq.concl, "store64 ea").expect("ea");
            let r_8 = tp.refl(n8_tm);
            let end_ap = tp.app2_eq(add_c, ea_eq, r_8);
            let end_add = prove_cf_add(&mut tp, prov, num, SCRATCH_REGION_0, 8);
            let end_eq = tp.trans(end_ap, end_add);
            let inb_n = prove_cf_le(&mut tp, prov, num, SCRATCH_REGION_0 + 8, VM_MEM_BYTES as u64)
                .expect("inb store64");
            let rw_le = tp.app2_eq(le_c, end_eq, cap_eq);
            let inb = tp.eq_mp_rev(rw_le, inb_n);

            // `nro: ~(ea_tm < vro)` and `h_ro0_le_ea: vro0 <= ea_tm` from `vro0 <= C_MAX_CHK_ENV = 0x400000 = ea_tm`
            let ea_eq_s = tp.sym(ea_eq);
            let mce_to_ea = tp.trans(mce_eq, ea_eq_s);
            let r_vro0 = tp.refl(vro0);
            let rw_ro0_ea = tp.app2_eq(le_c, r_vro0, mce_to_ea);
            let h_ro0_le_ea = tp.eq_mp(rw_ro0_ea, a_ro_le);
            let r_ea = tp.refl(ea_tm);
            let rw_ro_ea = tp.app2_eq(le_c, eq_ro, r_ea);
            let h_ro_le_ea = tp.eq_mp_rev(rw_ro_ea, h_ro0_le_ea);
            let nro_not_lt = {
                let lt_tm = archive_theories::prov_holw_v2::mk_nat_lt(tp.arena_mut(), ea_tm, vro);
                let a_lt = tp.assume(lt_tm);
                let llt = ref_core(&core, &mut tp, prov.nat_lt_le_trans).expect("llt");
                let llt_i = tp.inst_term(llt, vec![(0, nat, ea_tm), (1, nat, vro), (2, nat, ea_tm)]);
                let ea_lt_ea = tp.mp_many(l, llt_i, &[a_lt, h_ro_le_ea]);
                let lneq = ref_core(&core, &mut tp, prov.nat_lt_not_eq).expect("lneq");
                let lneq_i = tp.inst_term(lneq, vec![(0, nat, ea_tm), (1, nat, ea_tm)]);
                let neq_ee = tp.mp(l, lneq_i, ea_lt_ea);
                let fls = tp.not_elim(l, neq_ee, r_ea);
                tp.not_intro(l, lt_tm, fls)
            };

            let step_eq = {
                let btn_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_BYTE_TO_NAT);
                let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
                let not_c = tp.arena_mut().mk_const0(C_NOT);
                let (word, _) = prog
                    .prove_fetch(&core, &mut tp, &bundle.chkvm, num, &mut len_cache, pc_store)
                    .expect("fetch store64");
                let [_, dst, fa, fb] = word;
                let w_unp = checker_forge::num_lemmas::prove_cf_word32_unpack(&mut tp, num, word);
                let [_, eb1, eb2, eb3] =
                    checker_forge::num_lemmas::unpack_word32_byte_eqs(&mut tp, l, w_unp)
                        .expect("unpack store64");
                let dst_eq = {
                    let s1 = tp.app_eq(btn_c, eb1);
                    let s2 = checker_forge::num_lemmas::prove_cf_byte_to_nat(&mut tp, prov, num, dst);
                    tp.trans(s1, s2)
                };
                let fa_eq = {
                    let s1 = tp.app_eq(btn_c, eb2);
                    let s2 = checker_forge::num_lemmas::prove_cf_byte_to_nat(&mut tp, prov, num, fa);
                    tp.trans(s1, s2)
                };
                let fb_eq = {
                    let s1 = tp.app_eq(btn_c, eb3);
                    let s2 = checker_forge::num_lemmas::prove_cf_byte_to_nat(&mut tp, prov, num, fb);
                    tp.trans(s1, s2)
                };
                let r_regs = tp.refl(vregs);
                let reg_fa_eq = tp.mk_comb(r_regs, fa_eq);
                let ra_eq = tp.app_eq(rep_c, reg_fa_eq);
                let raw_ea_eq = tp.app2_eq(add_c, ra_eq, fb_eq);
                let w8_eq = prove_cf_unary_eq_num(&mut tp, prov, num, 8);
                let raw_end_eq = tp.app2_eq(add_c, raw_ea_eq, w8_eq);
                let cap_tm = tp.arena_mut().mk_const0(archive_theories::chkvm::C_VM_MEM_BYTES);
                let r_cap = tp.refl(cap_tm);
                let inb_rw = tp.app2_eq(le_c, raw_end_eq, r_cap);
                let raw_inb = tp.eq_mp_rev(inb_rw, inb);
                let r_ro = tp.refl(vro);
                let lt_rw = tp.app2_eq(lt_c, raw_ea_eq, r_ro);
                let not_rw = tp.app_eq(not_c, lt_rw);
                let raw_nro = tp.eq_mp_rev(not_rw, nro_not_lt);

                let raw = checker_forge::prove_vm_step_at_pc(
                    &core,
                    &mut tp,
                    &bundle.chkvm,
                    num,
                    &bundle.steps,
                    &prog,
                    &mut len_cache,
                    pc_store,
                    vregs,
                    vmem,
                    vro,
                    &[raw_inb, raw_nro],
                )
                .expect("step store64");
                let (_, _, raw_rhs) = dest_eq_res(&tp, raw.concl, "store64 raw_rhs").expect("raw_rhs");
                let (_, dst_tm, _) = dest_eq_res(&tp, dst_eq.concl, "store64 dst").expect("dst");
                let (_, fa_tm, _) = dest_eq_res(&tp, fa_eq.concl, "store64 fa").expect("fa");
                let (_, fb_tm, _) = dest_eq_res(&tp, fb_eq.concl, "store64 fb").expect("fb");
                let suc_pc_eq = checker_forge::num_lemmas::prove_cf_suc(&mut tp, prov, num, pc_store as u64);
                let (_, suc_pc_tm, _) = dest_eq_res(&tp, suc_pc_eq.concl, "store64 spc").expect("spc");
                let norm_rhs = rewrite_subterms(
                    &mut tp,
                    raw_rhs,
                    &[
                        (dst_tm, dst_eq),
                        (fa_tm, fa_eq),
                        (fb_tm, fb_eq),
                        (suc_pc_tm, suc_pc_eq),
                    ],
                )
                .expect("norm store64");
                tp.trans(raw, norm_rhs)
            };
            let (_, _, srhs) = dest_eq_res(&tp, step_eq.concl, "store64 srhs").expect("srhs");
            let (_, st_tm) = dest_app_res(&tp, srhs, "store64 st").expect("st");
            let (nr_body, pc2_tm, nm_body, _) =
                checker_forge::synth::dest_vm_state_fields(&tp, st_tm, "store64 st").expect("fields");
            let (_, val_tm) = dest_app_res(&tp, nm_body, "store64 val").expect("val");

            // 5a. Prove `inv_ro_eq vregs nm_body vro` using `prove_mem_store64_preserves_ro`!
            let p_iro_new = {
                let i_lt = archive_theories::prov_holw_v2::mk_nat_lt(tp.arena_mut(), vi, vro0);
                let a_i_lt = tp.assume(i_lt);
                let p_pres = prove_mem_store64_preserves_ro(
                    &core,
                    &mut tp,
                    &bundle,
                    &ram,
                    vmem,
                    ea_tm,
                    val_tm,
                    vi,
                    vro0,
                    h_ro0_le_ea,
                    a_i_lt,
                )
                .expect("mem_store64_preserves_ro");
                let r_vi = tp.refl(vi);
                let p_m0 = tp.mk_comb(eq_mem, r_vi);
                let p_nm_m0 = tp.trans(p_pres, p_m0);
                let d_i = tp.disch(l, i_lt, p_nm_m0);
                let all_ro = tp.forall_intro(l, 33, nat, d_i);
                let cj_ro = tp.conj(l, all_ro, eq_ro);
                let bt_iro = tp.beta_n(inv_ro_eq, &[nr_body, nm_body, vro]);
                tp.eq_mp_rev(bt_iro, cj_ro)
            };

            // 5b. Prove `C_MEM_LOAD64 nm_body n_ram = n3` using `prove_mem_store64_load64_same`!
            let p_l64_new = {
                let ap_cnt = tp.app_eq(rep_c, p_cnt);
                let val_eq_3 = tp.trans(ap_cnt, id_3);
                let bv_lt_r = ref_core(&core, &mut tp, vm.bv64_rep_lt).expect("bv64_rep_lt");
                let r_cnt_tm = tp.arena_mut().mk_app(vregs, rn_cnt);
                let val_lt_p64 = tp.inst_term(bv_lt_r, vec![(0, bv, r_cnt_tm)]);
                let s64_ea_to_nram = {
                    let s64_m = tp.arena_mut().mk_app(s64_c, vmem);
                    let s1 = tp.app_eq(s64_m, ea_eq);
                    let r_val = tp.refl(val_tm);
                    tp.mk_comb(s1, r_val)
                };
                let r_nram = tp.refl(n_ram);
                let l64_rw = tp.app2_eq(l64_c, s64_ea_to_nram, r_nram);
                let same_eq = prove_mem_store64_load64_same(
                    &core, &mut tp, &bundle, &ram, vmem, n_ram, val_tm, val_lt_p64,
                )
                .expect("mem_store64_load64_same");
                tp.trans_chain(&[l64_rw, same_eq, val_eq_3])
            };

            let cj_rhs = tp.conj(l, p_ram, p_l64_new);
            let cj_as = tp.conj(l, p_iro_new, cj_rhs);
            let bt_as = tp.beta_n(inv_after_store, &[nr_body, nm_body, vro]);
            let p_af = tp.eq_mp_rev(bt_as, cj_as);

            let nr_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nr_body);
            let nm_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nm_body);
            let bt_nr = tp.beta_n(nr_tm, &[vregs, vmem, vro]);
            let nr_sym = tp.sym(bt_nr);
            let bt_nm = tp.beta_n(nm_tm, &[vregs, vmem, vro]);
            let nm_sym = tp.sym(bt_nm);
            let rw_s = rewrite_subterms(&mut tp, srhs, &[(nr_body, nr_sym), (nm_body, nm_sym)])
                .expect("rw store64");
            let step_l = tp.trans(step_eq, rw_s);
            let d_st = tp.disch(l, app, step_l);
            let h_step = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_st);
            let ap1 = tp.app_eq(inv_after_store, nr_sym);
            let ap2 = tp.mk_comb(ap1, nm_sym);
            let r_ro = tp.refl(vro);
            let ap3 = tp.mk_comb(ap2, r_ro);
            let p_post = tp.eq_mp(ap3, p_af);
            let d_po = tp.disch(l, app, p_post);
            let h_post = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_po);
            let pc_tm = mk_cf_num(tp.arena_mut(), pc_store as u64);
            prove_safe_step_cont(
                &core,
                &mut tp,
                &bundle,
                prog.term(),
                None,
                pc_tm,
                pc2_tm,
                inv_before_store,
                inv_after_store,
                vg,
                nr_tm,
                nm_tm,
                h_step,
                h_post,
                cur_s,
            )
            .expect("safe_step store64")
        };

        // 6. Step backward across `CONST r_cnt, 3` at `pc_const_cnt`
        cur_s = {
            let step_eq = prove_vm_step_at_pc_norm(
                &core,
                &mut tp,
                &bundle.chkvm,
                num,
                &bundle.steps,
                &prog,
                &mut len_cache,
                pc_const_cnt,
                vregs,
                vmem,
                vro,
                &[],
            )
            .expect("step const cnt");
            let (_, _, srhs) = dest_eq_res(&tp, step_eq.concl, "ccnt srhs").expect("srhs");
            let (_, st_tm) = dest_app_res(&tp, srhs, "ccnt st").expect("st");
            let (nr_body, pc2_tm, nm_body, _) =
                checker_forge::synth::dest_vm_state_fields(&tp, st_tm, "ccnt st").expect("fields");
            let (_, c3_bv_raw) = dest_app_res(&tp, nr_body, "ccnt bv").expect("bv");

            let app = mk_app3(tp.arena_mut(), inv_after_const_ram, vregs, vmem, vro);
            let a_app = tp.assume(app);
            let bt_cr = tp.beta_n(inv_after_const_ram, &[vregs, vmem, vro]);
            let b_cr = tp.eq_mp(bt_cr, a_app);
            let p_imr = tp.conj_l(l, b_cr);
            let p_ram = tp.conj_r(l, b_cr);

            let bt_i1 = tp.beta_n(inv_mem_ro, &[vregs, vmem, vro]);
            let p_imr_b = tp.eq_mp(bt_i1, p_imr);
            let bt_i2 = tp.beta_n(inv_mem_ro, &[nr_body, vmem, vro]);
            let p_imr_new = tp.eq_mp_rev(bt_i2, p_imr_b);

            let neq_rc = prove_cf_neq(&mut tp, prov, num, u64::from(r_ram), u64::from(r_cnt))
                .expect("r_ram != r_cnt");
            let rsn_ram = tp.inst_term(
                rsn,
                vec![(0, regs_ty, vregs), (1, nat, rn_cnt), (2, bv, c3_bv_raw), (3, nat, rn_ram)],
            );
            let nr_ram = tp.mp(l, rsn_ram, neq_rc);
            let p_ram_new = tp.trans(nr_ram, p_ram);

            let rse_cnt = tp.inst_term(
                rse,
                vec![(0, regs_ty, vregs), (1, nat, rn_cnt), (2, bv, c3_bv_raw)],
            );
            let m3 = checker_forge::prove_cf_mul(&mut tp, prov, num, 3, 1);
            let bv3_eq = tp.app_eq(bv_c, m3);
            let p_cnt_new = tp.trans(rse_cnt, bv3_eq);

            let cj_rhs = tp.conj(l, p_ram_new, p_cnt_new);
            let cj_bs = tp.conj(l, p_imr_new, cj_rhs);
            let bt_bs = tp.beta_n(inv_before_store, &[nr_body, vmem, vro]);
            let p_af = tp.eq_mp_rev(bt_bs, cj_bs);

            let nr_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nr_body);
            let nm_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nm_body);
            let bt_nr = tp.beta_n(nr_tm, &[vregs, vmem, vro]);
            let nr_sym = tp.sym(bt_nr);
            let bt_nm = tp.beta_n(nm_tm, &[vregs, vmem, vro]);
            let nm_sym = tp.sym(bt_nm);
            let rw_s = rewrite_subterms(&mut tp, srhs, &[(nr_body, nr_sym), (nm_body, nm_sym)])
                .expect("rw ccnt");
            let step_l = tp.trans(step_eq, rw_s);
            let d_st = tp.disch(l, app, step_l);
            let h_step = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_st);
            let ap1 = tp.app_eq(inv_before_store, nr_sym);
            let ap2 = tp.mk_comb(ap1, nm_sym);
            let r_ro = tp.refl(vro);
            let ap3 = tp.mk_comb(ap2, r_ro);
            let p_post = tp.eq_mp(ap3, p_af);
            let d_po = tp.disch(l, app, p_post);
            let h_post = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_po);
            let pc_tm = mk_cf_num(tp.arena_mut(), pc_const_cnt as u64);
            prove_safe_step_cont(
                &core,
                &mut tp,
                &bundle,
                prog.term(),
                None,
                pc_tm,
                pc2_tm,
                inv_after_const_ram,
                inv_before_store,
                vg,
                nr_tm,
                nm_tm,
                h_step,
                h_post,
                cur_s,
            )
            .expect("safe_step const cnt")
        };

        // 7. Step backward across `CONST r_ram, SCRATCH_REGION_0` at `pc_const_ram = pc_after_tail`
        cur_s = {
            let step_eq = prove_vm_step_at_pc_norm(
                &core,
                &mut tp,
                &bundle.chkvm,
                num,
                &bundle.steps,
                &prog,
                &mut len_cache,
                pc_const_ram,
                vregs,
                vmem,
                vro,
                &[],
            )
            .expect("step const ram");
            let (_, _, srhs) = dest_eq_res(&tp, step_eq.concl, "cram srhs").expect("srhs");
            let (_, st_tm) = dest_app_res(&tp, srhs, "cram st").expect("st");
            let (nr_body, pc2_tm, nm_body, _) =
                checker_forge::synth::dest_vm_state_fields(&tp, st_tm, "cram st").expect("fields");
            let (_, cram_bv_raw) = dest_app_res(&tp, nr_body, "cram bv").expect("bv");

            let app = mk_app3(tp.arena_mut(), inv_mem_ro, vregs, vmem, vro);
            let a_app = tp.assume(app);
            let bt_i1 = tp.beta_n(inv_mem_ro, &[vregs, vmem, vro]);
            let p_imr_b = tp.eq_mp(bt_i1, a_app);
            let bt_i2 = tp.beta_n(inv_mem_ro, &[nr_body, vmem, vro]);
            let p_imr_new = tp.eq_mp_rev(bt_i2, p_imr_b);

            let rse_ram = tp.inst_term(
                rse,
                vec![(0, regs_ty, vregs), (1, nat, rn_ram), (2, bv, cram_bv_raw)],
            );
            let m_ram = checker_forge::prove_cf_mul(&mut tp, prov, num, 64, 65536);
            let bv_ram_eq = tp.app_eq(bv_c, m_ram);
            let p_ram_new = tp.trans(rse_ram, bv_ram_eq);

            let cj_cr = tp.conj(l, p_imr_new, p_ram_new);
            let bt_cr = tp.beta_n(inv_after_const_ram, &[nr_body, vmem, vro]);
            let p_af = tp.eq_mp_rev(bt_cr, cj_cr);

            let nr_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nr_body);
            let nm_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nm_body);
            let bt_nr = tp.beta_n(nr_tm, &[vregs, vmem, vro]);
            let nr_sym = tp.sym(bt_nr);
            let bt_nm = tp.beta_n(nm_tm, &[vregs, vmem, vro]);
            let nm_sym = tp.sym(bt_nm);
            let rw_s = rewrite_subterms(&mut tp, srhs, &[(nr_body, nr_sym), (nm_body, nm_sym)])
                .expect("rw cram");
            let step_l = tp.trans(step_eq, rw_s);
            let d_st = tp.disch(l, app, step_l);
            let h_step = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_st);
            let ap1 = tp.app_eq(inv_after_const_ram, nr_sym);
            let ap2 = tp.mk_comb(ap1, nm_sym);
            let r_ro = tp.refl(vro);
            let ap3 = tp.mk_comb(ap2, r_ro);
            let p_post = tp.eq_mp(ap3, p_af);
            let d_po = tp.disch(l, app, p_post);
            let h_post = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_po);
            let pc_tm = mk_cf_num(tp.arena_mut(), pc_const_ram as u64);
            prove_safe_step_cont(
                &core,
                &mut tp,
                &bundle,
                prog.term(),
                None,
                pc_tm,
                pc2_tm,
                inv_mem_ro,
                inv_after_const_ram,
                vg,
                nr_tm,
                nm_tm,
                h_step,
                h_post,
                cur_s,
            )
            .expect("safe_step const ram")
        };

        let _ = tp.disch_many(l, &[h_ro_le_tm, h_accept_goal_tm], cur_s);
        admit_tp(&mut core, &tp, "k512_post_ram_while").expect("admit post_ram_while")
    };

    // 4c. Compose `proof_512` + `proof_tail` + `post_ram_while_h` + `prov_lit_h` + header checks -> `soundness_template`!
    let sound_thm_legacy = synthesize_k512_soundness(
        &mut core,
        &bundle,
        &compiled,
        &mut synth,
        &expected_pkg,
        header_end_pc,
        proof_512.combined_thm,
        proof_tail.combined_thm,
        post_ram_while_h,
        prov_lit_h,
    )
    .expect("synthesize_k512_soundness");

    verify_soundness_template_exact(&core, sound_thm_legacy, &compiled.code)
        .expect("verify_soundness_template_exact");
    let sound_obj = core.kernel().get_thm(&sound_thm_legacy).expect("sound thm");
    assert!(sound_obj.hyps.is_empty());
    assert_eq!(sound_obj.used_axioms.0 & !ALLOWED_AXIOMS_V2, 0);
    let synth_thms_added = core.entries().len() - entries_before_synth;
    println!(
        "K_synth_512 soundness synthesized: used_axioms=0x{:02x}, hyps=0, synth_thms={synth_thms_added}, total_legacy_entries={}",
        sound_obj.used_axioms.0,
        core.entries().len()
    );

    // 5. LIVE `SeedCore` (`core/seed/build/holw-seed`) TEST!
    let mut seed = SeedCore::spawn().expect("spawn live holw-seed");
    let sync = sync_core_to_seed(&core, &legacy_cas, &mut seed).expect("sync_core_to_seed");
    assert_eq!(sync.max_axioms & !ALLOWED_AXIOMS_V2, 0);
    let seed_dg = seed.defgraph().expect("SeedCore defgraph");
    assert_eq!(
        seed_dg, pin_digest_rust.0,
        "SeedCore defgraph() must match PIN_REFLECT_DEFGRAPH"
    );

    let sound_thm_v2 = *sync.legacy_to_v2.get(&sound_thm_legacy).expect("sound v2");
    assert!(seed.has_thm(&sound_thm_v2.0).expect("has_thm sound"));

    let mut all_records = sync.records;
    let mut ctx_digests = Vec::with_capacity(N_CTX);
    for k in 0..N_CTX {
        let holb = build_refl_fvar_holb_v2(k as u32);
        let (d, rec) = seed.admit_holb(&holb).expect("admit ctx thm");
        all_records.push((rec, holb));
        ctx_digests.push(Digest128(d));
    }
    let holb_other = build_refl_fvar_holb_v2(99);
    let (d_other, rec_other) = seed.admit_holb(&holb_other).expect("admit other");
    all_records.push((rec_other, holb_other));

    // Negative control 1: 1-byte bytecode tamper MUST be rejected by `SeedCore::register_checker` (-10)!
    {
        let mut bad_code = compiled.code.clone();
        bad_code[0] ^= 0x01;
        let bad_reg = build_v2_reg_blob(
            &bad_code,
            sound_thm_v2,
            10_000,
            &ctx_digests,
            &term_arena,
            cl_dst,
            &[],
        )
        .expect("bad_reg");
        let err = seed.register_checker(&bad_reg).expect_err("1-byte bytecode tamper must fail");
        assert!(matches!(err, SeedError::Kernel(_)), "expected kernel error, got {err:?}");
        println!("Negative control 1 PASS (1-byte bytecode tamper rejected): {err}");
    }

    // Positive registration!
    let reg_blob = build_v2_reg_blob(
        &compiled.code,
        sound_thm_v2,
        10_000,
        &ctx_digests,
        &term_arena,
        cl_dst,
        &[],
    )
    .expect("build_v2_reg_blob");
    let (reg_hash, reg_rec) = seed.register_checker(&reg_blob).expect("register_checker");
    assert_eq!(reg_hash, compiled.checker_hash.0);
    all_records.push((reg_rec, reg_blob));

    // Negative control 2: 1-byte `ctx` tamper MUST be rejected by `SeedCore::admit_chk` (-12)!
    {
        let mut bad_ctx = ctx_digests.clone();
        bad_ctx[5] = Digest128(d_other);
        let bad_chk = build_v2_chk_blob(
            compiled.checker_hash,
            10_000,
            &bad_ctx,
            &term_arena,
            cl_dst,
            &[],
        )
        .expect("bad_chk");
        let err = seed.admit_chk(&bad_chk).expect_err("tampered ctx must fail");
        assert!(matches!(err, SeedError::Kernel(_)), "expected kernel error, got {err:?}");
        let vm_out = seed.last_vm().expect("last_vm");
        assert_eq!(vm_out.status, 0, "tampered ctx must VM_REJECT (0)");
        println!("Negative control 2 PASS (1-byte ctx tamper rejected): {err}, vm_status={}", vm_out.status);
    }

    // Positive live `.chk` admission!
    let chk_blob = build_v2_chk_blob(
        compiled.checker_hash,
        10_000,
        &ctx_digests,
        &term_arena,
        cl_dst,
        &[],
    )
    .expect("build_v2_chk_blob");
    let (d_admitted, chk_rec) = seed.admit_chk(&chk_blob).expect("admit_chk");
    let d_expected = hash_v2_thm_from_legacy(&term_arena, cl_dst).expect("hash cl_dst");
    assert_eq!(d_admitted, d_expected.0);
    all_records.push((chk_rec, chk_blob));
    let (live_tip, live_entries) = seed.tip().expect("live tip");
    seed.close().expect("close SeedCore");

    // 6. Cold `holw-seed replay --cas` + `holw-seed has-thm`!
    write_v2_cas_ledger(&v2_cas, &all_records).expect("write_v2_cas_ledger");
    let seed_bin = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../../core/seed/build/holw-seed");
    let replay_out = Command::new(&seed_bin)
        .args(["replay", "--cas"])
        .arg(&v2_cas)
        .output()
        .expect("holw-seed replay");
    assert!(
        replay_out.status.success(),
        "replay failed: {}",
        String::from_utf8_lossy(&replay_out.stderr)
    );
    let replay_stdout = String::from_utf8_lossy(&replay_out.stdout).trim().to_string();
    assert_eq!(
        replay_stdout,
        format!("tip {} entries {}", hex128(&live_tip), live_entries)
    );
    let has_thm_out = Command::new(&seed_bin)
        .args(["has-thm", "--cas"])
        .arg(&v2_cas)
        .arg(hex128(&d_admitted))
        .output()
        .expect("holw-seed has-thm");
    assert!(has_thm_out.status.success());
    println!(
        "Live cold `holw-seed replay --cas` + `has-thm` PASS: {replay_stdout} (wall={:.2}s)",
        t_start.elapsed().as_secs_f64()
    );

    let _ = std::fs::remove_dir_all(&legacy_cas);
    let _ = std::fs::remove_dir_all(&v2_cas);
    let _ = cl_other;
}

/// Admits two tiny generic `0x07` byte-list peeling lemmas:
/// 1. `bytes_len_zero_nil`: `⊢ C_LIST_LEN xs = ZERO ==> xs = NIL`
/// 2. `bytes_peel_cons_cont`:
///    `⊢ C_LIST_LEN xs = C_NAT_SUC n ==> (∀j. C_LIST_NTH xs j = C_LIST_NTH p (C_NAT_ADD k j))`
///    `  ==> SND (C_LIST_NTH p k) = b`
///    `  ==> (∀tl. C_LIST_LEN tl = n ==> (∀j. C_LIST_NTH tl j = C_LIST_NTH p (C_NAT_ADD (C_NAT_SUC k) j)) ==> tl = tail_lit)`
///    `  ==> xs = C_CONS b tail_lit`
fn admit_bytes_peel_lemmas(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
) -> Result<(Hash, Hash), String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;

    // 1. `bytes_len_zero_nil`: by `list_ind` on `xs`!
    let len_zero_h = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let nz = mk_nat_zero(&mut a);
        let nil_b = mk_nil(&mut a, byte);
        let vxs = a.mk_fvar(0, bytes);
        let vhd = a.mk_fvar(1, byte);
        let vtl = a.mk_fvar(2, bytes);
        let len_xs = mk_list_len(&mut a, byte, vxs);
        let h_lz = a.mk_eq_typed(nat, len_xs, nz);
        let c_nil = a.mk_eq_typed(bytes, vxs, nil_b);
        let prop_body = holw_sdk::mk_c_imp(&mut a, h_lz, c_nil);
        let prop = mk_lam(&mut a, 0, bytes, prop_body);

        let mut tp = TheoryProof::new(&mut a);
        let p_nil = {
            let len_nil_z = {
                let ln = mk_list_len(tp.arena_mut(), byte, nil_b);
                tp.arena_mut().mk_eq_typed(nat, ln, nz)
            };
            let r_nil = tp.refl(nil_b);
            let d = tp.disch(l, len_nil_z, r_nil);
            let bt = tp.beta(prop, nil_b);
            tp.eq_mp_rev(bt, d)
        };
        let p_cons = {
            let cons_tm = mk_cons(tp.arena_mut(), byte, vhd, vtl);
            let len_c = mk_list_len(tp.arena_mut(), byte, cons_tm);
            let h_c = tp.arena_mut().mk_eq_typed(nat, len_c, nz);
            let c_c = tp.arena_mut().mk_eq_typed(bytes, cons_tm, nil_b);
            let a_c = tp.assume(h_c);
            let lc_r = ref_core(core, &mut tp, prov.list_len_cons)?;
            let lc_t = tp.inst_type(lc_r, vec![(0, byte)]);
            let lc_i = tp.inst_term(lc_t, vec![(0, byte, vhd), (1, bytes, vtl)]);
            let lc_s = tp.sym(lc_i);
            let suc_eq_z = tp.trans(lc_s, a_c);
            let sz_r = ref_core(core, &mut tp, nl.nat_suc_neq_zero)?;
            let len_tl = mk_list_len(tp.arena_mut(), byte, vtl);
            let sz_i = tp.inst_term(sz_r, vec![(0, nat, len_tl)]);
            let fls = tp.not_elim(l, sz_i, suc_eq_z);
            let res = tp.false_elim(l, fls, c_c);
            let d1 = tp.disch(l, h_c, res);
            let bt_c = tp.beta(prop, cons_tm);
            let p_c = tp.eq_mp_rev(bt_c, d1);
            let ih_tm = tp.arena_mut().mk_app(prop, vtl);
            let d_ih = tp.disch(l, ih_tm, p_c);
            tp.forall_intro_many(l, &[(1, byte), (2, bytes)], d_ih)
        };
        let ind_r = ref_core(core, &mut tp, nl.list_induction)?;
        let ind_t = tp.inst_type(ind_r, vec![(0, byte)]);
        let pty = tp.arena_mut().ty_fun(bytes, b);
        let ind_i = tp.inst_term(ind_t, vec![(0, pty, prop)]);
        let cj_ind = tp.conj(l, p_nil, p_cons);
        let all_p = tp.mp(l, ind_i, cj_ind);
        let _ = tp.forall_elim(l, all_p, vxs);
        admit_tp(core, &tp, "pr49_bytes_len_zero_nil")?
    };

    // 2. `bytes_peel_cons_cont`: by `list_ind` on `xs`!
    let peel_h = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let nz = mk_nat_zero(&mut a);
        let nil_b = mk_nil(&mut a, byte);
        let vp = a.mk_fvar(0, bytes);
        let vxs = a.mk_fvar(1, bytes);
        let vk = a.mk_fvar(2, nat);
        let vn = a.mk_fvar(3, nat);
        let vb = a.mk_fvar(4, byte);
        let vtail = a.mk_fvar(5, bytes);
        let vhd = a.mk_fvar(6, byte);
        let vtl = a.mk_fvar(7, bytes);
        let vj = a.mk_fvar(8, nat);

        let suc_n = mk_nat_suc(&mut a, vn);
        let suc_k = mk_nat_suc(&mut a, vk);
        let mk_all_nth = |a: &mut HolArena, xs_t: TermId, base_k: TermId| -> TermId {
            let n1 = mk_list_nth(a, byte, xs_t, vj);
            let kp = mk_nat_add(a, base_k, vj);
            let n2 = mk_list_nth(a, byte, vp, kp);
            let pb = ty_pair(a, b, byte);
            let eq = a.mk_eq_typed(pb, n1, n2);
            archive_theories::logic::mk_c_forall(a, 8, nat, eq)
        };
        let mk_goal_for = |a: &mut HolArena, xs_t: TermId| -> TermId {
            let len_xs = mk_list_len(a, byte, xs_t);
            let h1 = a.mk_eq_typed(nat, len_xs, suc_n);
            let h2 = mk_all_nth(a, xs_t, vk);
            let nth_pk = mk_list_nth(a, byte, vp, vk);
            let snd_pk = mk_snd(a, b, byte, nth_pk);
            let h3 = a.mk_eq_typed(byte, snd_pk, vb);
            let len_tl = mk_list_len(a, byte, vtl);
            let c1 = a.mk_eq_typed(nat, len_tl, vn);
            let c2 = mk_all_nth(a, vtl, suc_k);
            let c3 = a.mk_eq_typed(bytes, vtl, vtail);
            let i1 = holw_sdk::mk_c_imp(a, c2, c3);
            let i2 = holw_sdk::mk_c_imp(a, c1, i1);
            let h4 = archive_theories::logic::mk_c_forall(a, 7, bytes, i2);
            let cons_bt = mk_cons(a, byte, vb, vtail);
            let concl = a.mk_eq_typed(bytes, xs_t, cons_bt);
            let g4 = holw_sdk::mk_c_imp(a, h4, concl);
            let g3 = holw_sdk::mk_c_imp(a, h3, g4);
            let g2 = holw_sdk::mk_c_imp(a, h2, g3);
            holw_sdk::mk_c_imp(a, h1, g2)
        };
        let prop_body = mk_goal_for(&mut a, vxs);
        let prop = mk_lam(&mut a, 1, bytes, prop_body);

        let mut tp = TheoryProof::new(&mut a);
        // Base `xs = NIL`: `LIST_LEN NIL = SUC n` -> contradiction (`0 = SUC n`)!
        let p_nil = {
            let len_nil = mk_list_len(tp.arena_mut(), byte, nil_b);
            let h1 = tp.arena_mut().mk_eq_typed(nat, len_nil, suc_n);
            let g_nil = mk_goal_for(tp.arena_mut(), nil_b);
            let (_, g2) = dest_app_res(&tp, g_nil, "pn g2")?;
            let a_h1 = tp.assume(h1);
            let ln_r = ref_core(core, &mut tp, prov.list_len_nil)?;
            let ln_t = tp.inst_type(ln_r, vec![(0, byte)]);
            let ln_s = tp.sym(ln_t);
            let z_eq_sn = tp.trans(ln_s, a_h1);
            let sn_eq_z = tp.sym(z_eq_sn);
            let sz_r = ref_core(core, &mut tp, nl.nat_suc_neq_zero)?;
            let sz_i = tp.inst_term(sz_r, vec![(0, nat, vn)]);
            let fls = tp.not_elim(l, sz_i, sn_eq_z);
            let res = tp.false_elim(l, fls, g2);
            let d1 = tp.disch(l, h1, res);
            let bt = tp.beta(prop, nil_b);
            tp.eq_mp_rev(bt, d1)
        };
        // Step `xs = CONS vhd vtl`:
        let p_cons = {
            let cons_tm = mk_cons(tp.arena_mut(), byte, vhd, vtl);
            let len_c = mk_list_len(tp.arena_mut(), byte, cons_tm);
            let h1 = tp.arena_mut().mk_eq_typed(nat, len_c, suc_n);
            let h2 = mk_all_nth(tp.arena_mut(), cons_tm, vk);
            let nth_pk = mk_list_nth(tp.arena_mut(), byte, vp, vk);
            let snd_pk = mk_snd(tp.arena_mut(), b, byte, nth_pk);
            let h3 = tp.arena_mut().mk_eq_typed(byte, snd_pk, vb);
            let len_tl = mk_list_len(tp.arena_mut(), byte, vtl);
            let c1 = tp.arena_mut().mk_eq_typed(nat, len_tl, vn);
            let c2 = mk_all_nth(tp.arena_mut(), vtl, suc_k);
            let c3 = tp.arena_mut().mk_eq_typed(bytes, vtl, vtail);
            let i1 = holw_sdk::mk_c_imp(tp.arena_mut(), c2, c3);
            let i2 = holw_sdk::mk_c_imp(tp.arena_mut(), c1, i1);
            let h4 = archive_theories::logic::mk_c_forall(tp.arena_mut(), 7, bytes, i2);

            let a_h1 = tp.assume(h1);
            let a_h2 = tp.assume(h2);
            let a_h3 = tp.assume(h3);
            let a_h4 = tp.assume(h4);

            // 1. `LIST_LEN vtl = vn` from `SUC (LIST_LEN vtl) = SUC vn`
            let lc_r = ref_core(core, &mut tp, prov.list_len_cons)?;
            let lc_t = tp.inst_type(lc_r, vec![(0, byte)]);
            let lc_i = tp.inst_term(lc_t, vec![(0, byte, vhd), (1, bytes, vtl)]);
            let lc_s = tp.sym(lc_i);
            let suc_eq = tp.trans(lc_s, a_h1);
            let inj_r = ref_core(core, &mut tp, nl.nat_suc_inj)?;
            let inj_i = tp.inst_term(inj_r, vec![(0, nat, len_tl), (1, nat, vn)]);
            let p_c1 = tp.mp(l, inj_i, suc_eq);

            // 2. `vhd = vb`: instantiate `a_h2` at `ZERO`!
            let h2_z = tp.forall_elim(l, a_h2, nz);
            let nz_r = ref_core(core, &mut tp, prov.list_nth_zero)?;
            let nz_t = tp.inst_type(nz_r, vec![(0, byte)]);
            let nz_i = tp.inst_term(nz_t, vec![(0, byte, vhd), (1, bytes, vtl)]);
            let nz_s = tp.sym(nz_i);
            let pair_eq_pkz = tp.trans(nz_s, h2_z);
            // `k + 0 = k`
            let az_r = ref_core(core, &mut tp, prov.nat_add_zero)?;
            let ac_r = ref_core(core, &mut tp, prov.nat_add_comm)?;
            let ac_kz = tp.inst_term(ac_r, vec![(0, nat, vk), (1, nat, nz)]);
            let az_k = tp.inst_term(az_r, vec![(0, nat, vk)]);
            let k_add_z = tp.trans(ac_kz, az_k);
            let nth_p_c = {
                let c = tp.arena_mut().mk_const(archive_theories::prov_holw_v2::C_LIST_NTH, vec![byte]);
                tp.arena_mut().mk_app(c, vp)
            };
            let nth_kz_eq = tp.app_eq(nth_p_c, k_add_z);
            let pair_eq_pk = tp.trans(pair_eq_pkz, nth_kz_eq);
            let snd_c = tp.arena_mut().mk_const(archive_theories::logic::C_SND, vec![b, byte]);
            let snd_pair_eq = tp.app_eq(snd_c, pair_eq_pk);
            let ct = mk_c_true(tp.arena_mut());
            let snd_eval = tp.snd_pair_step(l, b, byte, ct, vhd);
            let snd_eval_s = tp.sym(snd_eval);
            let vhd_eq_vb = tp.trans_chain(&[snd_eval_s, snd_pair_eq, a_h3]);

            // 3. `∀j. LIST_NTH vtl j = LIST_NTH vp (SUC k + j)`
            let p_c2 = {
                let suc_j = mk_nat_suc(tp.arena_mut(), vj);
                let h2_sj = tp.forall_elim(l, a_h2, suc_j);
                let ns_r = ref_core(core, &mut tp, prov.list_nth_suc)?;
                let ns_t = tp.inst_type(ns_r, vec![(0, byte)]);
                let ns_i = tp.inst_term(ns_t, vec![(0, byte, vhd), (1, bytes, vtl), (2, nat, vj)]);
                let ns_s = tp.sym(ns_i);
                let tl_eq_ksj = tp.trans(ns_s, h2_sj);
                // `k + SUC j = SUC k + j`
                let as_r = ref_core(core, &mut tp, prov.nat_add_suc)?;
                let ac1 = tp.inst_term(ac_r, vec![(0, nat, vk), (1, nat, suc_j)]);
                let as1 = tp.inst_term(as_r, vec![(0, nat, vj), (1, nat, vk)]);
                let ac2 = tp.inst_term(ac_r, vec![(0, nat, vj), (1, nat, vk)]);
                let suc_c = tp.arena_mut().mk_const0(archive_theories::nat_list::C_NAT_SUC);
                let ap_ac2 = tp.app_eq(suc_c, ac2);
                let as2 = tp.inst_term(as_r, vec![(0, nat, vk), (1, nat, vj)]);
                let as2_s = tp.sym(as2);
                let ksj_eq_skj = tp.trans_chain(&[ac1, as1, ap_ac2, as2_s]);
                let nth_rw = tp.app_eq(nth_p_c, ksj_eq_skj);
                let eq_j = tp.trans(tl_eq_ksj, nth_rw);
                tp.forall_intro(l, 8, nat, eq_j)
            };

            // 4. `vtl = vtail` from `a_h4`!
            let h4_tl = tp.forall_elim(l, a_h4, vtl);
            let tl_eq_tail = tp.mp_many(l, h4_tl, &[p_c1, p_c2]);
            let cons_c = tp.arena_mut().mk_const(archive_theories::nat_list::C_CONS, vec![byte]);
            let concl_eq = tp.app2_eq(cons_c, vhd_eq_vb, tl_eq_tail);
            let d = tp.disch_many(l, &[h1, h2, h3, h4], concl_eq);
            let bt_c = tp.beta(prop, cons_tm);
            let p_c = tp.eq_mp_rev(bt_c, d);
            let ih_tm = tp.arena_mut().mk_app(prop, vtl);
            let d_ih = tp.disch(l, ih_tm, p_c);
            tp.forall_intro_many(l, &[(6, byte), (7, bytes)], d_ih)
        };
        let ind_r = ref_core(core, &mut tp, nl.list_induction)?;
        let ind_t = tp.inst_type(ind_r, vec![(0, byte)]);
        let pty = tp.arena_mut().ty_fun(bytes, b);
        let ind_i = tp.inst_term(ind_t, vec![(0, pty, prop)]);
        let cj_ind = tp.conj(l, p_nil, p_cons);
        let all_p = tp.mp(l, ind_i, cj_ind);
        let _ = tp.forall_elim(l, all_p, vxs);
        admit_tp(core, &tp, "pr49_bytes_peel_cons_cont")?
    };

    Ok((len_zero_h, peel_h))
}

#[allow(clippy::too_many_arguments)]
fn synthesize_k512_soundness(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    compiled: &CompiledChecker,
    synth: &mut ProofSynth,
    expected_pkg: &[u8],
    header_end_pc: usize,
    pre_512_h: Hash,
    tail_h: Hash,
    post_ram_while_h: Hash,
    prov_lit_h: Hash,
) -> Result<Hash, String> {
    let prov = &bundle.chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let num = &bundle.num;
    let vm = &bundle.vm;
    let hoare = &bundle.hoare;

    let pc_reject = usize::from(compiled.pc_reject.ok_or("missing pc_reject")?);
    let pc_fallback = usize::from(compiled.pc_fallback.ok_or("missing pc_fallback")?);
    let sink_rej_h = synth.ensure_sink_safe(core, bundle, pc_reject, false)?;
    let sink_fb_h = synth.ensure_sink_safe(core, bundle, pc_fallback, true)?;
    let (len_zero_h, peel_h) = admit_bytes_peel_lemmas(core, bundle)?;

    // Admit chunked `bytes_peel` theorems (`64` bytes per `RefThm` chunk) proving
    // `p = mk_bytes_lit(expected_pkg)` from `len h = N128`, `len p = 628`, and the 628 byte equalities!
    // Each chunk takes `(h_pre_bytes, h_tail_bytes)`? Even cleaner: each chunk `c` covers
    // `start..end` and takes `mem0 (136 + k) = b_k` for `k in start..end` as a flat conjunction!
    // Actually, we can peel 64 bytes per `RefThm` directly inside `p_eq_lit_h`!
    // Let's admit `p_eq_lit_chunk_c` for `c = 0..10` (`start..end` of size <= 64):
    //   `⊢ C_BYTES_LEN vh = C_N128 ==> C_BYTES_LEN vp = num 628`
    //   `  ==> C_LIST_LEN vxs = num(628 - start)`
    //   `  ==> (∀j. C_LIST_NTH vxs j = C_LIST_NTH vp (num(start) + j))`
    //   `  ==> ChunkMemEqs(start..end)`
    //   `  ==> (∀tl. C_LIST_LEN tl = num(628 - end) ==> (∀j. C_LIST_NTH tl j = C_LIST_NTH vp (num(end) + j)) ==> tl = lit[end..])`
    //   `  ==> vxs = lit[start..]`
    const PEEL_CHUNK: usize = 64;
    let mut peel_chunk_hs: Vec<(usize, usize, Hash)> = Vec::new();
    let total_len = expected_pkg.len();
    let mut c_start = 0usize;
    let mut c_idx = 0usize;
    while c_start < total_len {
        let c_end = (c_start + PEEL_CHUNK).min(total_len);
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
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
        let vxs = a.mk_fvar(3, bytes);
        let vtl = a.mk_fvar(7, bytes);
        let vj = a.mk_fvar(8, nat);

        let env_tm = mk_pack_env(&mut a, vh, vp, vc);
        let st0 = {
            let c = a.mk_const0(C_VM_INIT_STATE);
            a.mk_app(c, env_tm)
        };
        let mem0_tm = {
            let p_mn = ty_pair(&mut a, mem_ty, nat);
            let p_nmn = ty_pair(&mut a, nat, p_mn);
            let s3 = mk_snd(&mut a, regs_ty, p_nmn, st0);
            let s2 = mk_snd(&mut a, nat, p_mn, s3);
            archive_theories::logic::mk_fst(&mut a, mem_ty, nat, s2)
        };
        let len_h_128 = {
            let bl = a.mk_const0(C_BYTES_LEN);
            let lh = a.mk_app(bl, vh);
            let n128 = a.mk_const0(C_N128);
            a.mk_eq_typed(nat, lh, n128)
        };
        let len_p_tot = {
            let bl = a.mk_const0(C_BYTES_LEN);
            let lp = a.mk_app(bl, vp);
            let nt = mk_cf_num(&mut a, total_len as u64);
            a.mk_eq_typed(nat, lp, nt)
        };
        let mk_all_nth = |a: &mut HolArena, xs_t: TermId, base_k: TermId| -> TermId {
            let n1 = mk_list_nth(a, byte, xs_t, vj);
            let kp = mk_nat_add(a, base_k, vj);
            let n2 = mk_list_nth(a, byte, vp, kp);
            let pb = ty_pair(a, b, byte);
            let eq = a.mk_eq_typed(pb, n1, n2);
            archive_theories::logic::mk_c_forall(a, 8, nat, eq)
        };
        let n_rem_start = mk_cf_num(&mut a, (total_len - c_start) as u64);
        let n_start = mk_cf_num(&mut a, c_start as u64);
        let len_xs_tm = mk_list_len(&mut a, byte, vxs);
        let h_lxs = a.mk_eq_typed(nat, len_xs_tm, n_rem_start);
        let h_nxs = mk_all_nth(&mut a, vxs, n_start);

        // Conjunction of `mem0_tm (num (136 + k)) = byte_lit(expected_pkg[k])` for `k in c_start..c_end`
        let mut eq_tms = Vec::with_capacity(c_end - c_start);
        for (k, &byte_val) in expected_pkg.iter().enumerate().take(c_end).skip(c_start) {
            let off_tm = mk_cf_num(&mut a, OFF_PKG_START + k as u64);
            let m_at = a.mk_app(mem0_tm, off_tm);
            let bl = mk_byte_lit(&mut a, byte_val);
            eq_tms.push(a.mk_eq_typed(byte, m_at, bl));
        }
        let mut h_eqs_tm = eq_tms[eq_tms.len() - 1];
        for &et in eq_tms[..eq_tms.len() - 1].iter().rev() {
            h_eqs_tm = mk_c_and(&mut a, et, h_eqs_tm);
        }

        let n_rem_end = mk_cf_num(&mut a, (total_len - c_end) as u64);
        let n_end = mk_cf_num(&mut a, c_end as u64);
        let lit_end = mk_bytes_lit(&mut a, &expected_pkg[c_end..]);
        let h_cont_tm = {
            let len_tl = mk_list_len(&mut a, byte, vtl);
            let c1 = a.mk_eq_typed(nat, len_tl, n_rem_end);
            let c2 = mk_all_nth(&mut a, vtl, n_end);
            let c3 = a.mk_eq_typed(bytes, vtl, lit_end);
            let i1 = holw_sdk::mk_c_imp(&mut a, c2, c3);
            let i2 = holw_sdk::mk_c_imp(&mut a, c1, i1);
            archive_theories::logic::mk_c_forall(&mut a, 7, bytes, i2)
        };

        let mut tp = TheoryProof::new(&mut a);
        let a_lh = tp.assume(len_h_128);
        let a_lp = tp.assume(len_p_tot);
        let a_eqs = tp.assume(h_eqs_tm);
        let a_cont = tp.assume(h_cont_tm);
        let mut byte_eq_steps = Vec::with_capacity(c_end - c_start);
        let mut cur_e = a_eqs;
        for idx in 0..(c_end - c_start) {
            if idx + 1 < c_end - c_start {
                let sl = tp.conj_l(l, cur_e);
                let sr = tp.conj_r(l, cur_e);
                byte_eq_steps.push(sl);
                cur_e = sr;
            } else {
                byte_eq_steps.push(cur_e);
            }
        }

        let peel_r = ref_core(core, &mut tp, peel_h)?;
        let pbt_r = ref_core(core, &mut tp, vm.pack_env_pkg_byte)?;
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let eq_nat_c = tp.arena_mut().mk_const(CONST_EQ, vec![nat]);

        // Fold backward from `k = c_end - 1` down to `c_start`!
        let mut cur_cont = a_cont;
        for k in (c_start..c_end).rev() {
            let rem_next = (total_len - (k + 1)) as u64;
            let k_tm = mk_cf_num(tp.arena_mut(), k as u64);
            let rem_tm = mk_cf_num(tp.arena_mut(), rem_next);
            let bl_k = mk_byte_lit(tp.arena_mut(), expected_pkg[k]);
            let tail_lit_k = mk_bytes_lit(tp.arena_mut(), &expected_pkg[k + 1..]);

            // Prove `SND (LIST_NTH vp k) = bl_k`
            let k_lt_tot = prove_cf_lt(&mut tp, prov, num, k as u64, total_len as u64)?;
            let r_k = tp.refl(k_tm);
            let rw_lt = tp.app2_eq(lt_c, r_k, a_lp);
            let k_lt_p = tp.eq_mp_rev(rw_lt, k_lt_tot);
            let pbt_i = tp.inst_term(
                pbt_r,
                vec![(0, bytes, vh), (1, bytes, vp), (2, bytes, vc), (3, nat, k_tm)],
            );
            let mem_eq_p_raw = tp.mp_many(l, pbt_i, &[a_lh, k_lt_p]);
            let sum_eq = prove_cf_add(&mut tp, prov, num, OFF_PKG_START, k as u64);
            let ap_sum = tp.app_eq(mem0_tm, sum_eq);
            let ap_sum_s = tp.sym(ap_sum);
            let mem_eq_p = tp.trans(ap_sum_s, mem_eq_p_raw);
            let mem_eq_p_s = tp.sym(mem_eq_p);
            let snd_p_eq_b = tp.trans(mem_eq_p_s, byte_eq_steps[k - c_start]);

            // Build `cur_cont_suc`: same as `cur_cont`, but with `C_NAT_SUC k_tm` instead of `num(k + 1)`!
            let suc_k_eq = checker_forge::num_lemmas::prove_cf_suc(&mut tp, prov, num, k as u64);
            let cur_cont_suc = {
                let len_tl = mk_list_len(tp.arena_mut(), byte, vtl);
                let c1 = tp.arena_mut().mk_eq_typed(nat, len_tl, rem_tm);
                let suc_k = mk_nat_suc(tp.arena_mut(), k_tm);
                let c2_suc = mk_all_nth(tp.arena_mut(), vtl, suc_k);
                let a_c1 = tp.assume(c1);
                let a_c2_suc = tp.assume(c2_suc);
                // Rewrite `SUC k` -> `num(k+1)` inside `a_c2_suc`
                let nth_j = tp.forall_elim(l, a_c2_suc, vj);
                let r_vj = tp.refl(vj);
                let add_rw = tp.app2_eq(add_c, suc_k_eq, r_vj);
                let nth_p_c = {
                    let c = tp.arena_mut().mk_const(archive_theories::prov_holw_v2::C_LIST_NTH, vec![byte]);
                    tp.arena_mut().mk_app(c, vp)
                };
                let nth_rw = tp.app_eq(nth_p_c, add_rw);
                let eq_j = tp.trans(nth_j, nth_rw);
                let p_c2_num = tp.forall_intro(l, 8, nat, eq_j);
                let cc_tl = tp.forall_elim(l, cur_cont, vtl);
                let tl_eq = tp.mp_many(l, cc_tl, &[a_c1, p_c2_num]);
                let d = tp.disch_many(l, &[c1, c2_suc], tl_eq);
                tp.forall_intro(l, 7, bytes, d)
            };

            // Instantiate `peel_r` at `(vp, vtl, k_tm, rem_tm, bl_k, tail_lit_k)`!
            let suc_rem_eq = checker_forge::num_lemmas::prove_cf_suc(&mut tp, prov, num, rem_next);
            let rem_cur_tm = mk_cf_num(tp.arena_mut(), rem_next + 1);
            let len_tl_tm = mk_list_len(tp.arena_mut(), byte, vtl);
            let h_ltl_num = tp.arena_mut().mk_eq_typed(nat, len_tl_tm, rem_cur_tm);
            let h_ntl_k = mk_all_nth(tp.arena_mut(), vtl, k_tm);
            let a_ltl = tp.assume(h_ltl_num);
            let a_ntl = tp.assume(h_ntl_k);
            let r_ltl = tp.refl(len_tl_tm);
            let rw_rem = tp.app2_eq(eq_nat_c, r_ltl, suc_rem_eq);
            let h_ltl_suc = tp.eq_mp_rev(rw_rem, a_ltl);
            let peel_i = tp.inst_term(
                peel_r,
                vec![
                    (0, bytes, vp),
                    (1, bytes, vtl),
                    (2, nat, k_tm),
                    (3, nat, rem_tm),
                    (4, byte, bl_k),
                    (5, bytes, tail_lit_k),
                ],
            );
            let vtl_eq = tp.mp_many(l, peel_i, &[h_ltl_suc, a_ntl, snd_p_eq_b, cur_cont_suc]);
            let d = tp.disch_many(l, &[h_ltl_num, h_ntl_k], vtl_eq);
            cur_cont = tp.forall_intro(l, 7, bytes, d);
        }

        let a_lxs = tp.assume(h_lxs);
        let a_nxs = tp.assume(h_nxs);
        let cc_xs = tp.forall_elim(l, cur_cont, vxs);
        let xs_eq = tp.mp_many(l, cc_xs, &[a_lxs, a_nxs]);
        let _ = tp.disch_many(l, &[len_h_128, len_p_tot, h_lxs, h_nxs, h_eqs_tm, h_cont_tm], xs_eq);
        let ch_h = admit_tp(core, &tp, &format!("k512_peel_chunk_{c_idx}"))?;
        peel_chunk_hs.push((c_start, c_end, ch_h));
        c_start = c_end;
        c_idx += 1;
    }

    // Build `C_CF_SAFE P 0 (InitInv h p c) (C_PROV_HOLW_V2 p)` in one clean proof!
    let mut a = TheoryArena::new();
    register_cf_vm_sigs(&mut a);
    let b = a.ty_bool();
    let nat = ty_nat(&mut a);
    let bv = ty_bv64(&mut a);
    let byte = ty_byte(&mut a);
    let bytes = ty_bytes_v2(&mut a);
    let regs_ty = a.ty_fun(nat, bv);
    let mem_ty = a.ty_fun(nat, byte);
    let prog_ty = ty_prog(&mut a);
    let inv_ty = ty_cf_inv(&mut a);

    let vh = a.mk_fvar(0, bytes);
    let vp = a.mk_fvar(1, bytes);
    let vc = a.mk_fvar(2, bytes);
    let vtl = a.mk_fvar(7, bytes);
    let vj = a.mk_fvar(8, nat);
    let vregs = a.mk_fvar(30, regs_ty);
    let vmem = a.mk_fvar(31, mem_ty);
    let vro = a.mk_fvar(32, nat);
    let prog = ProgTreeNode::build(&mut a, &compiled.code)?;

    let env_tm = mk_pack_env(&mut a, vh, vp, vc);
    let st0 = {
        let c = a.mk_const0(C_VM_INIT_STATE);
        a.mk_app(c, env_tm)
    };
    let p_mn = ty_pair(&mut a, mem_ty, nat);
    let p_nmn = ty_pair(&mut a, nat, p_mn);
    let regs0_tm = archive_theories::logic::mk_fst(&mut a, regs_ty, p_nmn, st0);
    let mem0_tm = {
        let s3 = mk_snd(&mut a, regs_ty, p_nmn, st0);
        let s2 = mk_snd(&mut a, nat, p_mn, s3);
        archive_theories::logic::mk_fst(&mut a, mem_ty, nat, s2)
    };
    let ro0_tm = {
        let bl = a.mk_const0(C_BYTES_LEN);
        a.mk_app(bl, env_tm)
    };
    let goal_tm = mk_prov_holw_v2(&mut a, vp);
    let len_h_128 = {
        let bl = a.mk_const0(C_BYTES_LEN);
        let lh = a.mk_app(bl, vh);
        let n128 = a.mk_const0(C_N128);
        a.mk_eq_typed(nat, lh, n128)
    };
    let len_env_le = {
        let max_env = a.mk_const0(C_MAX_CHK_ENV);
        mk_nat_le(&mut a, ro0_tm, max_env)
    };
    let len_p_628 = {
        let bl = a.mk_const0(C_BYTES_LEN);
        let lp = a.mk_app(bl, vp);
        let n628 = mk_cf_num(&mut a, expected_pkg.len() as u64);
        a.mk_eq_typed(nat, lp, n628)
    };
    let inv_mem_ro = mk_inv_mem_ro(&mut a, mem0_tm, ro0_tm);
    let init_inv_fn = mk_lam_many(&mut a, &[(0, bytes), (1, bytes), (2, bytes)], inv_mem_ro);
    let inv_true = {
        let ct = mk_c_true(&mut a);
        mk_lam_many(&mut a, &[(30, regs_ty), (31, mem_ty), (32, nat)], ct)
    };

    let mut tp = TheoryProof::new(&mut a);
    let mut len_cache = HashMap::new();

    let a_lh = tp.assume(len_h_128);
    let a_env_le = tp.assume(len_env_le);
    let a_lp = tp.assume(len_p_628);

    let post_ref = {
        let r = ref_core(core, &mut tp, post_ram_while_h)?;
        tp.inst_term(r, vec![(0, mem_ty, mem0_tm), (1, nat, ro0_tm), (2, b, goal_tm)])
    };
    let tail_ref = {
        let r = ref_core(core, &mut tp, tail_h)?;
        tp.inst_term(r, vec![(0, mem_ty, mem0_tm), (1, nat, ro0_tm), (2, b, goal_tm)])
    };
    let pre_ref = {
        let r = ref_core(core, &mut tp, pre_512_h)?;
        tp.inst_term(r, vec![(0, mem_ty, mem0_tm), (1, nat, ro0_tm), (2, b, goal_tm)])
    };

    let pre_bytes_tm = {
        let (f, _) = dest_app_res(&tp, pre_ref.concl, "pre f")?;
        let (_, inn) = dest_app_res(&tp, f, "pre inn")?;
        let (f2, _) = dest_app_res(&tp, inn, "pre f2")?;
        let (_, bc) = dest_app_res(&tp, f2, "pre bc")?;
        bc
    };
    let tail_bytes_tm = {
        let (f, _) = dest_app_res(&tp, tail_ref.concl, "tail f")?;
        let (_, inn) = dest_app_res(&tp, f, "tail inn")?;
        let (f2, _) = dest_app_res(&tp, inn, "tail f2")?;
        let (_, bc) = dest_app_res(&tp, f2, "tail bc")?;
        bc
    };

    let mut mem_byte_eqs: Vec<Step> = Vec::with_capacity(expected_pkg.len());
    fn flatten_conj(tp: &mut TheoryProof<'_>, l: &archive_theories::logic::LogicHashes, s: Step, out: &mut Vec<Step>) {
        if let Ok((f, _)) = dest_app_res(tp, s.concl, "fc") {
            if let Ok((hd, _)) = dest_app_res(tp, f, "fc2") {
                let c_and = tp.arena_mut().mk_const0(holw_sdk::C_AND);
                if hd == c_and {
                    let sl = tp.conj_l(l, s);
                    let sr = tp.conj_r(l, s);
                    flatten_conj(tp, l, sl, out);
                    flatten_conj(tp, l, sr, out);
                    return;
                }
            }
        }
        out.push(s);
    }
    let a_pre_b = tp.assume(pre_bytes_tm);
    let a_tail_b = tp.assume(tail_bytes_tm);
    flatten_conj(&mut tp, l, a_pre_b, &mut mem_byte_eqs);
    flatten_conj(&mut tp, l, a_tail_b, &mut mem_byte_eqs);
    assert_eq!(mem_byte_eqs.len(), expected_pkg.len());

    // Compose the 10 `peel_chunk_hs` in O(10) steps to get `⊢ vp = mk_bytes_lit(expected_pkg)`!
    let p_eq_lit = {
        let mk_all_nth = |a: &mut HolArena, xs_t: TermId, base_k: TermId| -> TermId {
            let n1 = mk_list_nth(a, byte, xs_t, vj);
            let kp = mk_nat_add(a, base_k, vj);
            let n2 = mk_list_nth(a, byte, vp, kp);
            let pb = ty_pair(a, b, byte);
            let eq = a.mk_eq_typed(pb, n1, n2);
            archive_theories::logic::mk_c_forall(a, 8, nat, eq)
        };
        // Base continuation at `total_len`: `∀tl. LIST_LEN tl = 0 ==> ... ==> tl = NIL`
        let lz_r = ref_core(core, &mut tp, len_zero_h)?;
        let n_tot_tm = mk_cf_num(tp.arena_mut(), total_len as u64);
        let len_tl = mk_list_len(tp.arena_mut(), byte, vtl);
        let nz = mk_nat_zero(tp.arena_mut());
        let h_lz = tp.arena_mut().mk_eq_typed(nat, len_tl, nz);
        let h_nt = mk_all_nth(tp.arena_mut(), vtl, n_tot_tm);
        let a_lz = tp.assume(h_lz);
        let lz_i = tp.inst_term(lz_r, vec![(0, bytes, vtl)]);
        let tl_nil = tp.mp(l, lz_i, a_lz);
        let d_base = tp.disch_many(l, &[h_lz, h_nt], tl_nil);
        let mut cur_cont = tp.forall_intro(l, 7, bytes, d_base);

        for &(c_start, c_end, ch_h) in peel_chunk_hs.iter().rev() {
            let mut ch_eqs = mem_byte_eqs[c_end - 1];
            for k in (c_start..c_end - 1).rev() {
                ch_eqs = tp.conj(l, mem_byte_eqs[k], ch_eqs);
            }
            let ch_r = ref_core(core, &mut tp, ch_h)?;
            let ch_i = tp.inst_term(
                ch_r,
                vec![(0, bytes, vh), (1, bytes, vp), (2, bytes, vc), (3, bytes, vtl)],
            );
            let n_rem = mk_cf_num(tp.arena_mut(), (total_len - c_start) as u64);
            let n_st = mk_cf_num(tp.arena_mut(), c_start as u64);
            let h_l = tp.arena_mut().mk_eq_typed(nat, len_tl, n_rem);
            let h_n = mk_all_nth(tp.arena_mut(), vtl, n_st);
            let a_l = tp.assume(h_l);
            let a_n = tp.assume(h_n);
            let eq_tl = tp.mp_many(l, ch_i, &[a_lh, a_lp, a_l, a_n, ch_eqs, cur_cont]);
            let d = tp.disch_many(l, &[h_l, h_n], eq_tl);
            cur_cont = tp.forall_intro(l, 7, bytes, d);
        }

        // Instantiate `cur_cont` at `vp`: need `LIST_LEN vp = 628` and `∀j. LIST_NTH vp j = LIST_NTH vp (0 + j)`!
        let bl_d0 = unfold_const_app(core, &mut tp, C_BYTES_LEN, &[], &[])?;
        let r_vp = tp.refl(vp);
        let bl_d = tp.mk_comb(bl_d0, r_vp);
        let bl_d_s = tp.sym(bl_d);
        let len_p_list = tp.trans(bl_d_s, a_lp);
        let az_r = ref_core(core, &mut tp, prov.nat_add_zero)?;
        let az_j = tp.inst_term(az_r, vec![(0, nat, vj)]);
        let az_j_s = tp.sym(az_j);
        let nth_p_c = {
            let c = tp.arena_mut().mk_const(archive_theories::prov_holw_v2::C_LIST_NTH, vec![byte]);
            tp.arena_mut().mk_app(c, vp)
        };
        let nth_0j = tp.app_eq(nth_p_c, az_j_s);
        let all_0j = tp.forall_intro(l, 8, nat, nth_0j);
        let cc_p = tp.forall_elim(l, cur_cont, vp);
        tp.mp_many(l, cc_p, &[len_p_list, all_0j])
    };

    // Derive `C_PROV_HOLW_V2 p` ONLY at `HALT 1` (`inv_ro_eq ==> C_PROV_HOLW_V2 p`)
    // and feed `post_ram_while_h` (`HALT 1` <- `While` <- `LOAD64` <- `STORE64` <- `CONST`s)!
    let p_prov_lit = ref_core(core, &mut tp, prov_lit_h)?;
    let prov_c = tp.arena_mut().mk_const0(C_PROV_HOLW_V2);
    let ap_prov = tp.app_eq(prov_c, p_eq_lit);
    let p_goal = tp.eq_mp_rev(ap_prov, p_prov_lit);
    let inv_ro_eq = {
        let vi = tp.arena_mut().mk_fvar(33, nat);
        let i_lt = archive_theories::prov_holw_v2::mk_nat_lt(tp.arena_mut(), vi, ro0_tm);
        let mi = tp.arena_mut().mk_app(vmem, vi);
        let m0i = tp.arena_mut().mk_app(mem0_tm, vi);
        let eq_mi = tp.arena_mut().mk_eq_typed(byte, mi, m0i);
        let imp_i = holw_sdk::mk_c_imp(tp.arena_mut(), i_lt, eq_mi);
        let all_ro = archive_theories::logic::mk_c_forall(tp.arena_mut(), 33, nat, imp_i);
        let eq_ro = tp.arena_mut().mk_eq_typed(nat, vro, ro0_tm);
        let body = mk_c_and(tp.arena_mut(), all_ro, eq_ro);
        mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], body)
    };
    let h_accept_goal = {
        let i_app = mk_app3(tp.arena_mut(), inv_ro_eq, vregs, vmem, vro);
        let d = tp.disch(l, i_app, p_goal);
        tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d)
    };
    let safe_after_tail = tp.mp_many(l, post_ref, &[a_env_le, h_accept_goal]);
    let d_tail = tp.disch(l, tail_bytes_tm, safe_after_tail);
    let safe_after_512 = tp.mp(l, tail_ref, d_tail);
    let d_pre = tp.disch(l, pre_bytes_tm, safe_after_512);
    let safe_after_hdr = tp.mp(l, pre_ref, d_pre);

    // Step 2: Step backward across the header checks (pc 0 .. header_end_pc):
    let r0 = compiled.reg_of(VarId(0)).ok_or("r0")?;
    let r1 = compiled.reg_of(VarId(1)).ok_or("r1")?;
    let r2 = compiled.reg_of(VarId(2)).ok_or("r2")?;
    let rn0 = mk_cf_num(tp.arena_mut(), u64::from(r0));
    let rn1 = mk_cf_num(tp.arena_mut(), u64::from(r1));
    let rn2 = mk_cf_num(tp.arena_mut(), u64::from(r2));
    let rn15 = mk_cf_num(tp.arena_mut(), 15);
    let n0_tm = mk_cf_num(tp.arena_mut(), 0);
    let n128_tm = mk_cf_num(tp.arena_mut(), 128);
    let n132_tm = mk_cf_num(tp.arena_mut(), 132);
    let n628_tm = mk_cf_num(tp.arena_mut(), expected_pkg.len() as u64);
    let bv0 = mk_bv64_of_nat(tp.arena_mut(), n0_tm);
    let bv628 = mk_bv64_of_nat(tp.arena_mut(), n628_tm);
    let l32_128 = mk_mem_load32(tp.arena_mut(), mem0_tm, n128_tm);
    let l32_128_bv = mk_bv64_of_nat(tp.arena_mut(), l32_128);
    let eq_l32_628 = tp.arena_mut().mk_eq_typed(nat, l32_128, n628_tm);
    let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
    let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
    let _ = prove_bytes_lit_len;

    let inv_mr_r0 = {
        let imr = mk_app3(tp.arena_mut(), inv_mem_ro, vregs, vmem, vro);
        let vr0 = tp.arena_mut().mk_app(vregs, rn0);
        let r_eq = tp.arena_mut().mk_eq_typed(bv, vr0, bv0);
        let body = mk_c_and(tp.arena_mut(), imr, r_eq);
        mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], body)
    };

    let mut cur_s = {
        let sw = ref_core(core, &mut tp, vm.safe_weaken)?;
        let hdr_pc_tm = mk_cf_num(tp.arena_mut(), header_end_pc as u64);
        let sw_i = tp.inst_term(sw, vec![
            (0, prog_ty, prog.term()), (1, nat, hdr_pc_tm),
            (2, inv_ty, inv_mr_r0), (3, inv_ty, inv_mem_ro), (4, b, goal_tm),
        ]);
        let app = mk_app3(tp.arena_mut(), inv_mr_r0, vregs, vmem, vro);
        let a_app = tp.assume(app);
        let bt = tp.beta_n(inv_mr_r0, &[vregs, vmem, vro]);
        let b_app = tp.eq_mp(bt, a_app);
        let p_imr = tp.conj_l(l, b_app);
        let d_imp = tp.disch(l, app, p_imr);
        let h_imp = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_imp);
        tp.mp_many(l, sw_i, &[h_imp, safe_after_hdr])
    };

    let fb_r = ref_core(core, &mut tp, sink_fb_h)?;
    let fb_safe = tp.inst_term(fb_r, vec![(2, b, goal_tm)]);
    let rej_r = ref_core(core, &mut tp, sink_rej_h)?;
    let rej_safe = tp.inst_term(rej_r, vec![(2, b, goal_tm)]);

    // pc 8: JZ r2, pc_fallback
    cur_s = {
        let step_eq = prove_vm_step_at_pc_norm(core, &mut tp, &bundle.chkvm, num, &bundle.steps, &prog, &mut len_cache, 8, vregs, vmem, vro, &[])?;
        let nz = mk_nat_zero(tp.arena_mut());
        let vr2 = tp.arena_mut().mk_app(vregs, rn2);
        let nr2 = mk_nat_of_bv64(tp.arena_mut(), vr2);
        let c_body = tp.arena_mut().mk_eq_typed(nat, nr2, nz);
        let cond_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], c_body);
        let app = mk_app3(tp.arena_mut(), inv_mr_r0, vregs, vmem, vro);
        let c_app = mk_app3(tp.arena_mut(), cond_tm, vregs, vmem, vro);
        let nc_app = mk_c_not(tp.arena_mut(), c_app);
        let (_, _, srhs) = dest_eq_res(&tp, step_eq.concl, "p8 jz srhs")?;
        let bt_c8 = tp.beta_n(cond_tm, &[vregs, vmem, vro]);
        let c8_sym = tp.sym(bt_c8);
        let rw8 = rewrite_subterms(&mut tp, srhs, &[(c_body, c8_sym)])?;
        let step_l = tp.trans(step_eq, rw8);
        let d_st = tp.disch(l, app, step_l);
        let h_step = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_st);
        let bt_t = tp.beta_n(inv_true, &[vregs, vmem, vro]);
        let tr = tp.truth(l);
        let p_t = tp.eq_mp_rev(bt_t, tr);
        let d_t1 = tp.disch(l, c_app, p_t);
        let d_t2 = tp.disch(l, app, d_t1);
        let h_pt = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_t2);
        let a_app = tp.assume(app);
        let d_f1 = tp.disch(l, nc_app, a_app);
        let d_f2 = tp.disch(l, app, d_f1);
        let h_pf = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_f2);
        let pc8_tm = mk_cf_num(tp.arena_mut(), 8);
        let pcfb_tm = mk_cf_num(tp.arena_mut(), pc_fallback as u64);
        let pc9_tm = mk_cf_num(tp.arena_mut(), 9);
        checker_forge::synth::prove_safe_jz_step(core, &mut tp, bundle, prog.term(), None, pc8_tm, pcfb_tm, pc9_tm, inv_mr_r0, inv_true, inv_mr_r0, cond_tm, goal_tm, h_step, h_pt, h_pf, fb_safe, cur_s)?
    };

    let rsn = ref_core(core, &mut tp, vm.reg_set_neq)?;
    let rse = ref_core(core, &mut tp, vm.reg_set_eq)?;
    let id0 = prove_bv64_of_num_id(core, &mut tp, bundle, 0)?;
    let rep_c = tp.arena_mut().mk_const0(C_REP_BV64);
    let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
    let cap_eq = ref_core(core, &mut tp, num.vm_mem_bytes_eq_num)?;

    for pc_triv in [7usize, 6, 5] {
        let app = mk_app3(tp.arena_mut(), inv_mr_r0, vregs, vmem, vro);
        let a_app = tp.assume(app);
        let bt_mr = tp.beta_n(inv_mr_r0, &[vregs, vmem, vro]);
        let b_app = tp.eq_mp(bt_mr, a_app);
        let p_imr = tp.conj_l(l, b_app);
        let p_r0 = tp.conj_r(l, b_app);
        let extra = if pc_triv == 5 {
            let ap_r0 = tp.app_eq(rep_c, p_r0);
            let rep_r0 = tp.trans(ap_r0, id0);
            let r_132 = tp.refl(n132_tm);
            let ea_ap = tp.app2_eq(add_c, rep_r0, r_132);
            let ea_add = prove_cf_add(&mut tp, prov, num, 0, 132);
            let ea_eq = tp.trans(ea_ap, ea_add);
            let n4 = mk_cf_num(tp.arena_mut(), 4);
            let r_4 = tp.refl(n4);
            let end_ap = tp.app2_eq(add_c, ea_eq, r_4);
            let end_add = prove_cf_add(&mut tp, prov, num, 132, 4);
            let end_eq = tp.trans(end_ap, end_add);
            let inb_n = prove_cf_le(&mut tp, prov, num, 136, VM_MEM_BYTES as u64)?;
            let rw_le = tp.app2_eq(le_c, end_eq, cap_eq);
            vec![tp.eq_mp_rev(rw_le, inb_n)]
        } else {
            vec![]
        };
        let step_eq = prove_vm_step_at_pc_norm(core, &mut tp, &bundle.chkvm, num, &bundle.steps, &prog, &mut len_cache, pc_triv, vregs, vmem, vro, &extra)?;
        let (_, _, srhs) = dest_eq_res(&tp, step_eq.concl, "triv srhs")?;
        let (_, st_tm) = dest_app_res(&tp, srhs, "triv st")?;
        let (nr_body, pc2_tm, nm_body, _) = checker_forge::synth::dest_vm_state_fields(&tp, st_tm, "triv st")?;
        let (nr_f, new_bv) = dest_app_res(&tp, nr_body, "triv bv")?;
        let (_, dst_rn) = dest_app_res(&tp, nr_f, "triv rn")?;
        let dst_r = compiled.instr_at(pc_triv).ok_or("pc_triv")?[1] & 0x0f;
        let neq_0 = prove_cf_neq(&mut tp, prov, num, u64::from(r0), u64::from(dst_r))?;
        let rsn_i = tp.inst_term(rsn, vec![(0, regs_ty, vregs), (1, nat, dst_rn), (2, bv, new_bv), (3, nat, rn0)]);
        let nr0 = tp.mp(l, rsn_i, neq_0);
        let p_r0_new = tp.trans(nr0, p_r0);
        let bt_i1 = tp.beta_n(inv_mem_ro, &[vregs, vmem, vro]);
        let p_imr_body = tp.eq_mp(bt_i1, p_imr);
        let bt_i2 = tp.beta_n(inv_mem_ro, &[nr_body, vmem, vro]);
        let p_imr_new = tp.eq_mp_rev(bt_i2, p_imr_body);
        let cj_af = tp.conj(l, p_imr_new, p_r0_new);
        let bt_mr2 = tp.beta_n(inv_mr_r0, &[nr_body, vmem, vro]);
        let p_af = tp.eq_mp_rev(bt_mr2, cj_af);

        let nr_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nr_body);
        let nm_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nm_body);
        let bt_nr = tp.beta_n(nr_tm, &[vregs, vmem, vro]);
        let nr_sym = tp.sym(bt_nr);
        let bt_nm = tp.beta_n(nm_tm, &[vregs, vmem, vro]);
        let nm_sym = tp.sym(bt_nm);
        let rw_s = rewrite_subterms(&mut tp, srhs, &[(nr_body, nr_sym), (nm_body, nm_sym)])?;
        let step_l = tp.trans(step_eq, rw_s);
        let d_st = tp.disch(l, app, step_l);
        let h_step = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_st);
        let ap1 = tp.app_eq(inv_mr_r0, nr_sym);
        let ap2 = tp.mk_comb(ap1, nm_sym);
        let r_ro = tp.refl(vro);
        let ap3 = tp.mk_comb(ap2, r_ro);
        let p_post = tp.eq_mp(ap3, p_af);
        let d_po = tp.disch(l, app, p_post);
        let h_post = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_po);
        let pct_tm = mk_cf_num(tp.arena_mut(), pc_triv as u64);
        cur_s = prove_safe_step_cont(core, &mut tp, bundle, prog.term(), None, pct_tm, pc2_tm, inv_mr_r0, inv_mr_r0, goal_tm, nr_tm, nm_tm, h_step, h_post, cur_s)?;
    }

    // Discharge `len p = 628` via `vm.pack_env_load32_claim_len` + `prove_safe_extract_prop` at pc 5!
    let inv_after_hdr_eq_surv = {
        let imr = mk_app3(tp.arena_mut(), inv_mr_r0, vregs, vmem, vro);
        let body = mk_c_and(tp.arena_mut(), imr, eq_l32_628);
        mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], body)
    };
    cur_s = {
        let d_lp = tp.disch(l, len_p_628, cur_s);
        let pc5_tm = mk_cf_num(tp.arena_mut(), 5);
        let app = mk_app3(tp.arena_mut(), inv_after_hdr_eq_surv, vregs, vmem, vro);
        let a_app = tp.assume(app);
        let bt_s = tp.beta_n(inv_after_hdr_eq_surv, &[vregs, vmem, vro]);
        let p_sp = tp.eq_mp(bt_s, a_app);
        let d_sp = tp.disch(l, app, p_sp);
        let h_split = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_sp);

        let a_eq = tp.assume(eq_l32_628);
        let pcl = ref_core(core, &mut tp, vm.pack_env_load32_claim_len)?;
        let pcl_i = tp.inst_term(pcl, vec![(0, bytes, vh), (1, bytes, vp), (2, bytes, vc)]);
        let eq_len_p = tp.mp_many(l, pcl_i, &[a_lh, a_env_le]);
        let eq_l32_lp_s = tp.sym(eq_len_p);
        let p_lp = tp.trans(eq_l32_lp_s, a_eq);
        let s_br = tp.mp(l, d_lp, p_lp);
        let h_br = tp.disch(l, eq_l32_628, s_br);
        checker_forge::synth::prove_safe_extract_prop(
            core,
            &mut tp,
            bundle,
            prog.term(),
            pc5_tm,
            inv_after_hdr_eq_surv,
            inv_mr_r0,
            eq_l32_628,
            goal_tm,
            h_split,
            h_br,
        )?
    };

    let cond01_bv = {
        let nz = mk_nat_zero(tp.arena_mut());
        let n1 = mk_nat_suc(tp.arena_mut(), nz);
        let c = mk_c_cond(tp.arena_mut(), nat, eq_l32_628, n1, nz);
        mk_bv64_of_nat(tp.arena_mut(), c)
    };
    let inv_after_3 = {
        let imr = mk_app3(tp.arena_mut(), inv_mr_r0, vregs, vmem, vro);
        let vr2 = tp.arena_mut().mk_app(vregs, rn2);
        let eq = tp.arena_mut().mk_eq_typed(bv, vr2, cond01_bv);
        let body = mk_c_and(tp.arena_mut(), imr, eq);
        mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], body)
    };
    let inv_after_1 = {
        let imr = mk_app3(tp.arena_mut(), inv_mr_r0, vregs, vmem, vro);
        let vr1 = tp.arena_mut().mk_app(vregs, rn1);
        let eq = tp.arena_mut().mk_eq_typed(bv, vr1, l32_128_bv);
        let body = mk_c_and(tp.arena_mut(), imr, eq);
        mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], body)
    };
    let inv_after_2 = {
        let i1 = mk_app3(tp.arena_mut(), inv_after_1, vregs, vmem, vro);
        let vr15 = tp.arena_mut().mk_app(vregs, rn15);
        let eq = tp.arena_mut().mk_eq_typed(bv, vr15, bv628);
        let body = mk_c_and(tp.arena_mut(), i1, eq);
        mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], body)
    };

    // pc 4: JZ r2, pc_reject
    cur_s = {
        let step_eq = prove_vm_step_at_pc_norm(core, &mut tp, &bundle.chkvm, num, &bundle.steps, &prog, &mut len_cache, 4, vregs, vmem, vro, &[])?;
        let nz = mk_nat_zero(tp.arena_mut());
        let vr2 = tp.arena_mut().mk_app(vregs, rn2);
        let nr2 = mk_nat_of_bv64(tp.arena_mut(), vr2);
        let c_body = tp.arena_mut().mk_eq_typed(nat, nr2, nz);
        let cond_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], c_body);
        let app = mk_app3(tp.arena_mut(), inv_after_3, vregs, vmem, vro);
        let c_app = mk_app3(tp.arena_mut(), cond_tm, vregs, vmem, vro);
        let nc_app = mk_c_not(tp.arena_mut(), c_app);
        let (_, _, srhs) = dest_eq_res(&tp, step_eq.concl, "p4 jz srhs")?;
        let bt_c4 = tp.beta_n(cond_tm, &[vregs, vmem, vro]);
        let c4_sym = tp.sym(bt_c4);
        let rw4 = rewrite_subterms(&mut tp, srhs, &[(c_body, c4_sym)])?;
        let step_l = tp.trans(step_eq, rw4);
        let d_st = tp.disch(l, app, step_l);
        let h_step = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_st);
        let bt_t = tp.beta_n(inv_true, &[vregs, vmem, vro]);
        let tr = tp.truth(l);
        let p_t = tp.eq_mp_rev(bt_t, tr);
        let d_t1 = tp.disch(l, c_app, p_t);
        let d_t2 = tp.disch(l, app, d_t1);
        let h_pt = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_t2);
        let h_pf = {
            let a_app = tp.assume(app);
            let a_nc = tp.assume(nc_app);
            let bt3 = tp.beta_n(inv_after_3, &[vregs, vmem, vro]);
            let b_app = tp.eq_mp(bt3, a_app);
            let p_imr = tp.conj_l(l, b_app);
            let p_r2 = tp.conj_r(l, b_app);
            let not_c = tp.arena_mut().mk_const0(C_NOT);
            let bt_c = tp.beta_n(cond_tm, &[vregs, vmem, vro]);
            let ap_nc = tp.app_eq(not_c, bt_c);
            let nz_raw = tp.eq_mp(ap_nc, a_nc);
            let eq_c = tp.arena_mut().mk_const(CONST_EQ, vec![nat]);
            let ap_r2 = tp.app_eq(rep_c, p_r2);
            let r_nz = tp.refl(nz);
            let eq_rw = tp.app2_eq(eq_c, ap_r2, r_nz);
            let ap_not = tp.app_eq(not_c, eq_rw);
            let nz_01 = tp.eq_mp(ap_not, nz_raw);
            let bnz = ref_core(core, &mut tp, hoare.bv64_cond01_nz)?;
            let bnz_i = tp.inst_term(bnz, vec![(0, b, eq_l32_628)]);
            let p_eq = tp.mp(l, bnz_i, nz_01);
            let cj = tp.conj(l, p_imr, p_eq);
            let bt_s = tp.beta_n(inv_after_hdr_eq_surv, &[vregs, vmem, vro]);
            let p_surv = tp.eq_mp_rev(bt_s, cj);
            let d1 = tp.disch(l, nc_app, p_surv);
            let d2 = tp.disch(l, app, d1);
            tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d2)
        };
        let pc4_tm = mk_cf_num(tp.arena_mut(), 4);
        let pcr_tm = mk_cf_num(tp.arena_mut(), pc_reject as u64);
        let pc5_tm = mk_cf_num(tp.arena_mut(), 5);
        checker_forge::synth::prove_safe_jz_step(core, &mut tp, bundle, prog.term(), None, pc4_tm, pcr_tm, pc5_tm, inv_after_3, inv_true, inv_after_hdr_eq_surv, cond_tm, goal_tm, h_step, h_pt, h_pf, rej_safe, cur_s)?
    };

    // pc 3: EQ r2, r1, r15
    cur_s = {
        let step_eq = prove_vm_step_at_pc_norm(core, &mut tp, &bundle.chkvm, num, &bundle.steps, &prog, &mut len_cache, 3, vregs, vmem, vro, &[])?;
        let (_, _, srhs) = dest_eq_res(&tp, step_eq.concl, "p3 srhs")?;
        let (_, st_tm) = dest_app_res(&tp, srhs, "p3 st")?;
        let (nr_body, pc2_tm, nm_body, _) = checker_forge::synth::dest_vm_state_fields(&tp, st_tm, "p3 st")?;
        let (_, eq_bv_tm) = dest_app_res(&tp, nr_body, "p3 bv")?;
        let app = mk_app3(tp.arena_mut(), inv_after_2, vregs, vmem, vro);
        let a_app = tp.assume(app);
        let bt2 = tp.beta_n(inv_after_2, &[vregs, vmem, vro]);
        let b2 = tp.eq_mp(bt2, a_app);
        let i1_app = tp.conj_l(l, b2);
        let p_r15 = tp.conj_r(l, b2);
        let bt1 = tp.beta_n(inv_after_1, &[vregs, vmem, vro]);
        let b1 = tp.eq_mp(bt1, i1_app);
        let imr_app = tp.conj_l(l, b1);
        let p_r1 = tp.conj_r(l, b1);
        let bt_mr = tp.beta_n(inv_mr_r0, &[vregs, vmem, vro]);
        let b_imr = tp.eq_mp(bt_mr, imr_app);
        let p_imr_base = tp.conj_l(l, b_imr);
        let p_r0 = tp.conj_r(l, b_imr);
        let neq_02 = prove_cf_neq(&mut tp, prov, num, u64::from(r0), u64::from(r2))?;
        let rsn_i = tp.inst_term(rsn, vec![(0, regs_ty, vregs), (1, nat, rn2), (2, bv, eq_bv_tm), (3, nat, rn0)]);
        let nr0 = tp.mp(l, rsn_i, neq_02);
        let p_r0_new = tp.trans(nr0, p_r0);
        let bt_i1 = tp.beta_n(inv_mem_ro, &[vregs, vmem, vro]);
        let p_imr_b = tp.eq_mp(bt_i1, p_imr_base);
        let bt_i2 = tp.beta_n(inv_mem_ro, &[nr_body, vmem, vro]);
        let p_imr_i = tp.eq_mp_rev(bt_i2, p_imr_b);
        let cj_mr = tp.conj(l, p_imr_i, p_r0_new);
        let bt_mr2 = tp.beta_n(inv_mr_r0, &[nr_body, vmem, vro]);
        let p_imr_new = tp.eq_mp_rev(bt_mr2, cj_mr);

        let l32_r = ref_core(core, &mut tp, hoare.mem_load32_lt_p32)?;
        let l32_lt_p32 = tp.inst_term(l32_r, vec![(0, mem_ty, mem0_tm), (1, nat, n128_tm)]);
        let p32_eq = ref_core(core, &mut tp, num.pow2_32_eq_num)?;
        let p64_eq = ref_core(core, &mut tp, num.pow2_64_eq_num)?;
        let r_l32 = tp.refl(l32_128);
        let rw_p32 = tp.app2_eq(lt_c, r_l32, p32_eq);
        let l32_lt_n = tp.eq_mp(rw_p32, l32_lt_p32);
        let p32_lt_63 = prove_cf_lt(&mut tp, prov, num, 1u64 << 32, 1u64 << 63)?;
        let p63_lt_64 = {
            let le = prove_cf_le(&mut tp, prov, num, 1u64 << 63, u64::MAX)?;
            let lsi = ref_core(core, &mut tp, prov.nat_lt_suc_iff)?;
            let max_tm = mk_cf_num(tp.arena_mut(), u64::MAX);
            let p63_tm = mk_cf_num(tp.arena_mut(), 1u64 << 63);
            let suc_max = checker_forge::num_lemmas::prove_cf_suc(&mut tp, prov, num, u64::MAX);
            let lsi_i = tp.inst_term(lsi, vec![(0, nat, p63_tm), (1, nat, max_tm)]);
            let s1 = tp.eq_mp_rev(lsi_i, le);
            let r_63 = tp.refl(p63_tm);
            let rw = tp.app2_eq(lt_c, r_63, suc_max);
            tp.eq_mp(rw, s1)
        };
        let nlt = ref_core(core, &mut tp, vm.nat_lt_trans)?;
        let (_, _, p64_n) = dest_eq_res(&tp, p64_eq.concl, "p64n")?;
        let p32_tm = mk_cf_num(tp.arena_mut(), 1u64 << 32);
        let p63_tm = mk_cf_num(tp.arena_mut(), 1u64 << 63);
        let nlt1 = tp.inst_term(nlt, vec![(0, nat, l32_128), (1, nat, p32_tm), (2, nat, p63_tm)]);
        let lt_63 = tp.mp_many(l, nlt1, &[l32_lt_n, p32_lt_63]);
        let nlt2 = tp.inst_term(nlt, vec![(0, nat, l32_128), (1, nat, p63_tm), (2, nat, p64_n)]);
        let lt_64_n = tp.mp_many(l, nlt2, &[lt_63, p63_lt_64]);
        let rw_p64 = tp.app2_eq(lt_c, r_l32, p64_eq);
        let lt_64 = tp.eq_mp_rev(rw_p64, lt_64_n);
        let bv_lt_r = ref_core(core, &mut tp, vm.bv64_rep_of_nat_lt)?;
        let bv_lt_i = tp.inst_term(bv_lt_r, vec![(0, nat, l32_128)]);
        let l32_id = tp.mp(l, bv_lt_i, lt_64);
        let ap_r1 = tp.app_eq(rep_c, p_r1);
        let rep_r1 = tp.trans(ap_r1, l32_id);
        let id628 = prove_bv64_of_num_id(core, &mut tp, bundle, expected_pkg.len() as u64)?;
        let ap_r15 = tp.app_eq(rep_c, p_r15);
        let rep_r15 = tp.trans(ap_r15, id628);
        let (_, rep1_tm, _) = dest_eq_res(&tp, rep_r1.concl, "rep1")?;
        let (_, rep15_tm, _) = dest_eq_res(&tp, rep_r15.concl, "rep15")?;
        let rse_i = tp.inst_term(rse, vec![(0, regs_ty, vregs), (1, nat, rn2), (2, bv, eq_bv_tm)]);
        let rw_eq_bv = rewrite_subterms(&mut tp, eq_bv_tm, &[(rep1_tm, rep_r1), (rep15_tm, rep_r15)])?;
        let nr_r2 = tp.trans(rse_i, rw_eq_bv);

        let nr_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nr_body);
        let nm_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nm_body);
        let bt_nr = tp.beta_n(nr_tm, &[vregs, vmem, vro]);
        let nr_sym = tp.sym(bt_nr);
        let bt_nm = tp.beta_n(nm_tm, &[vregs, vmem, vro]);
        let nm_sym = tp.sym(bt_nm);
        let rw_s = rewrite_subterms(&mut tp, srhs, &[(nr_body, nr_sym), (nm_body, nm_sym)])?;
        let step_l = tp.trans(step_eq, rw_s);
        let d_st = tp.disch(l, app, step_l);
        let h_step = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_st);
        let cj_af = tp.conj(l, p_imr_new, nr_r2);
        let bt3 = tp.beta_n(inv_after_3, &[nr_body, vmem, vro]);
        let p_af = tp.eq_mp_rev(bt3, cj_af);
        let ap1 = tp.app_eq(inv_after_3, nr_sym);
        let ap2 = tp.mk_comb(ap1, nm_sym);
        let r_ro = tp.refl(vro);
        let ap3 = tp.mk_comb(ap2, r_ro);
        let p_post = tp.eq_mp(ap3, p_af);
        let d_po = tp.disch(l, app, p_post);
        let h_post = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_po);
        let pc3_tm = mk_cf_num(tp.arena_mut(), 3);
        prove_safe_step_cont(core, &mut tp, bundle, prog.term(), None, pc3_tm, pc2_tm, inv_after_2, inv_after_3, goal_tm, nr_tm, nm_tm, h_step, h_post, cur_s)?
    };

    // pc 2: CONST r15, 628
    cur_s = {
        let step_eq = prove_vm_step_at_pc_norm(core, &mut tp, &bundle.chkvm, num, &bundle.steps, &prog, &mut len_cache, 2, vregs, vmem, vro, &[])?;
        let (_, _, srhs) = dest_eq_res(&tp, step_eq.concl, "p2 srhs")?;
        let (_, st_tm) = dest_app_res(&tp, srhs, "p2 st")?;
        let (nr_body, pc2_tm, nm_body, _) = checker_forge::synth::dest_vm_state_fields(&tp, st_tm, "p2 st")?;
        let (_, c628_bv_raw) = dest_app_res(&tp, nr_body, "p2 bv")?;
        let app = mk_app3(tp.arena_mut(), inv_after_1, vregs, vmem, vro);
        let a_app = tp.assume(app);
        let bt1 = tp.beta_n(inv_after_1, &[vregs, vmem, vro]);
        let b1 = tp.eq_mp(bt1, a_app);
        let imr_app = tp.conj_l(l, b1);
        let p_r1 = tp.conj_r(l, b1);
        let bt_mr = tp.beta_n(inv_mr_r0, &[vregs, vmem, vro]);
        let b_imr = tp.eq_mp(bt_mr, imr_app);
        let p_imr_base = tp.conj_l(l, b_imr);
        let p_r0 = tp.conj_r(l, b_imr);
        let neq_0_15 = prove_cf_neq(&mut tp, prov, num, u64::from(r0), 15)?;
        let neq_1_15 = prove_cf_neq(&mut tp, prov, num, u64::from(r1), 15)?;
        let rsn0 = tp.inst_term(rsn, vec![(0, regs_ty, vregs), (1, nat, rn15), (2, bv, c628_bv_raw), (3, nat, rn0)]);
        let nr0 = tp.mp(l, rsn0, neq_0_15);
        let p_r0_new = tp.trans(nr0, p_r0);
        let rsn1 = tp.inst_term(rsn, vec![(0, regs_ty, vregs), (1, nat, rn15), (2, bv, c628_bv_raw), (3, nat, rn1)]);
        let nr1 = tp.mp(l, rsn1, neq_1_15);
        let p_r1_new = tp.trans(nr1, p_r1);
        let bt_i1 = tp.beta_n(inv_mem_ro, &[vregs, vmem, vro]);
        let p_imr_b = tp.eq_mp(bt_i1, p_imr_base);
        let bt_i2 = tp.beta_n(inv_mem_ro, &[nr_body, vmem, vro]);
        let p_imr_i = tp.eq_mp_rev(bt_i2, p_imr_b);
        let cj_mr = tp.conj(l, p_imr_i, p_r0_new);
        let bt_mr2 = tp.beta_n(inv_mr_r0, &[nr_body, vmem, vro]);
        let p_imr_new = tp.eq_mp_rev(bt_mr2, cj_mr);
        let cj_i1 = tp.conj(l, p_imr_new, p_r1_new);
        let bt_12 = tp.beta_n(inv_after_1, &[nr_body, vmem, vro]);
        let p_i1_new = tp.eq_mp_rev(bt_12, cj_i1);
        let rse_15 = tp.inst_term(rse, vec![(0, regs_ty, vregs), (1, nat, rn15), (2, bv, c628_bv_raw)]);
        let bv_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_BV64_OF_NAT);
        let m_628 = checker_forge::prove_cf_mul(&mut tp, prov, num, expected_pkg.len() as u64, 1);
        let bv_628_eq = tp.app_eq(bv_c, m_628);
        let p_r15_new = tp.trans(rse_15, bv_628_eq);
        let _ = bv628;

        let nr_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nr_body);
        let nm_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nm_body);
        let bt_nr = tp.beta_n(nr_tm, &[vregs, vmem, vro]);
        let nr_sym = tp.sym(bt_nr);
        let bt_nm = tp.beta_n(nm_tm, &[vregs, vmem, vro]);
        let nm_sym = tp.sym(bt_nm);
        let rw_s = rewrite_subterms(&mut tp, srhs, &[(nr_body, nr_sym), (nm_body, nm_sym)])?;
        let step_l = tp.trans(step_eq, rw_s);
        let d_st = tp.disch(l, app, step_l);
        let h_step = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_st);
        let cj_af = tp.conj(l, p_i1_new, p_r15_new);
        let bt2 = tp.beta_n(inv_after_2, &[nr_body, vmem, vro]);
        let p_af = tp.eq_mp_rev(bt2, cj_af);
        let ap1 = tp.app_eq(inv_after_2, nr_sym);
        let ap2 = tp.mk_comb(ap1, nm_sym);
        let r_ro = tp.refl(vro);
        let ap3 = tp.mk_comb(ap2, r_ro);
        let p_post = tp.eq_mp(ap3, p_af);
        let d_po = tp.disch(l, app, p_post);
        let h_post = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_po);
        let pc2_c = mk_cf_num(tp.arena_mut(), 2);
        prove_safe_step_cont(core, &mut tp, bundle, prog.term(), None, pc2_c, pc2_tm, inv_after_1, inv_after_2, goal_tm, nr_tm, nm_tm, h_step, h_post, cur_s)?
    };

    // pc 1: LOAD32 r1, [r0 + 128]
    cur_s = {
        let app = mk_app3(tp.arena_mut(), inv_mr_r0, vregs, vmem, vro);
        let a_app = tp.assume(app);
        let bt_mr = tp.beta_n(inv_mr_r0, &[vregs, vmem, vro]);
        let b_imr = tp.eq_mp(bt_mr, a_app);
        let p_imr_base = tp.conj_l(l, b_imr);
        let p_r0 = tp.conj_r(l, b_imr);
        let bt_i1 = tp.beta_n(inv_mem_ro, &[vregs, vmem, vro]);
        let p_imr_b = tp.eq_mp(bt_i1, p_imr_base);
        let eq_m = tp.conj_l(l, p_imr_b);
        let ap_r0 = tp.app_eq(rep_c, p_r0);
        let rep_r0 = tp.trans(ap_r0, id0);
        let r_128 = tp.refl(n128_tm);
        let ea_ap = tp.app2_eq(add_c, rep_r0, r_128);
        let ea_add = prove_cf_add(&mut tp, prov, num, 0, 128);
        let ea_eq = tp.trans(ea_ap, ea_add);
        let n4 = mk_cf_num(tp.arena_mut(), 4);
        let r_4 = tp.refl(n4);
        let end_ap = tp.app2_eq(add_c, ea_eq, r_4);
        let end_add = prove_cf_add(&mut tp, prov, num, 128, 4);
        let end_eq = tp.trans(end_ap, end_add);
        let inb_n = prove_cf_le(&mut tp, prov, num, 132, VM_MEM_BYTES as u64)?;
        let rw_le = tp.app2_eq(le_c, end_eq, cap_eq);
        let inb = tp.eq_mp_rev(rw_le, inb_n);
        let step_eq = prove_vm_step_at_pc_norm(core, &mut tp, &bundle.chkvm, num, &bundle.steps, &prog, &mut len_cache, 1, vregs, vmem, vro, &[inb])?;
        let (_, _, srhs) = dest_eq_res(&tp, step_eq.concl, "p1 srhs")?;
        let (_, st_tm) = dest_app_res(&tp, srhs, "p1 st")?;
        let (nr_body, pc2_tm, nm_body, _) = checker_forge::synth::dest_vm_state_fields(&tp, st_tm, "p1 st")?;
        let (_, load_bv_raw) = dest_app_res(&tp, nr_body, "p1 bv")?;
        let neq_01 = prove_cf_neq(&mut tp, prov, num, u64::from(r0), u64::from(r1))?;
        let rsn_i = tp.inst_term(rsn, vec![(0, regs_ty, vregs), (1, nat, rn1), (2, bv, load_bv_raw), (3, nat, rn0)]);
        let nr0 = tp.mp(l, rsn_i, neq_01);
        let p_r0_new = tp.trans(nr0, p_r0);
        let bt_i2 = tp.beta_n(inv_mem_ro, &[nr_body, vmem, vro]);
        let p_imr_i = tp.eq_mp_rev(bt_i2, p_imr_b);
        let cj_mr = tp.conj(l, p_imr_i, p_r0_new);
        let bt_mr2 = tp.beta_n(inv_mr_r0, &[nr_body, vmem, vro]);
        let p_imr_new = tp.eq_mp_rev(bt_mr2, cj_mr);
        let bv_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_BV64_OF_NAT);
        let l32_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_MEM_LOAD32);
        let rse_i = tp.inst_term(rse, vec![(0, regs_ty, vregs), (1, nat, rn1), (2, bv, load_bv_raw)]);
        let l32_rw = tp.app2_eq(l32_c, eq_m, ea_eq);
        let bv_rw = tp.app_eq(bv_c, l32_rw);
        let p_r1_new = tp.trans(rse_i, bv_rw);

        let nr_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nr_body);
        let nm_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nm_body);
        let bt_nr = tp.beta_n(nr_tm, &[vregs, vmem, vro]);
        let nr_sym = tp.sym(bt_nr);
        let bt_nm = tp.beta_n(nm_tm, &[vregs, vmem, vro]);
        let nm_sym = tp.sym(bt_nm);
        let rw_s = rewrite_subterms(&mut tp, srhs, &[(nr_body, nr_sym), (nm_body, nm_sym)])?;
        let step_l = tp.trans(step_eq, rw_s);
        let d_st = tp.disch(l, app, step_l);
        let h_step = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_st);
        let cj_af = tp.conj(l, p_imr_new, p_r1_new);
        let bt1 = tp.beta_n(inv_after_1, &[nr_body, vmem, vro]);
        let p_af = tp.eq_mp_rev(bt1, cj_af);
        let ap1 = tp.app_eq(inv_after_1, nr_sym);
        let ap2 = tp.mk_comb(ap1, nm_sym);
        let r_ro = tp.refl(vro);
        let ap3 = tp.mk_comb(ap2, r_ro);
        let p_post = tp.eq_mp(ap3, p_af);
        let d_po = tp.disch(l, app, p_post);
        let h_post = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_po);
        let pc1_c = mk_cf_num(tp.arena_mut(), 1);
        prove_safe_step_cont(core, &mut tp, bundle, prog.term(), None, pc1_c, pc2_tm, inv_mr_r0, inv_after_1, goal_tm, nr_tm, nm_tm, h_step, h_post, cur_s)?
    };

    // pc 0: CONST r0, 0 (transitions `inv_mem_ro` -> `inv_mr_r0`)
    cur_s = {
        let step_eq = prove_vm_step_at_pc_norm(core, &mut tp, &bundle.chkvm, num, &bundle.steps, &prog, &mut len_cache, 0, vregs, vmem, vro, &[])?;
        let (_, _, srhs) = dest_eq_res(&tp, step_eq.concl, "p0 srhs")?;
        let (_, st_tm) = dest_app_res(&tp, srhs, "p0 st")?;
        let (nr_body, pc2_tm, nm_body, _) = checker_forge::synth::dest_vm_state_fields(&tp, st_tm, "p0 st")?;
        let (_, c0_bv_raw) = dest_app_res(&tp, nr_body, "p0 bv")?;
        let app = mk_app3(tp.arena_mut(), inv_mem_ro, vregs, vmem, vro);
        let a_app = tp.assume(app);
        let bt_i1 = tp.beta_n(inv_mem_ro, &[vregs, vmem, vro]);
        let p_imr_b = tp.eq_mp(bt_i1, a_app);
        let bt_i2 = tp.beta_n(inv_mem_ro, &[nr_body, vmem, vro]);
        let p_imr_new = tp.eq_mp_rev(bt_i2, p_imr_b);
        let rse_0 = tp.inst_term(rse, vec![(0, regs_ty, vregs), (1, nat, rn0), (2, bv, c0_bv_raw)]);
        let bv_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_BV64_OF_NAT);
        let m_0 = checker_forge::prove_cf_mul(&mut tp, prov, num, 0, 1);
        let bv_0_eq = tp.app_eq(bv_c, m_0);
        let p_r0_new = tp.trans(rse_0, bv_0_eq);
        let _ = bv0;
        let nr_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nr_body);
        let nm_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nm_body);
        let bt_nr = tp.beta_n(nr_tm, &[vregs, vmem, vro]);
        let nr_sym = tp.sym(bt_nr);
        let bt_nm = tp.beta_n(nm_tm, &[vregs, vmem, vro]);
        let nm_sym = tp.sym(bt_nm);
        let rw_s = rewrite_subterms(&mut tp, srhs, &[(nr_body, nr_sym), (nm_body, nm_sym)])?;
        let step_l = tp.trans(step_eq, rw_s);
        let d_st = tp.disch(l, app, step_l);
        let h_step = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_st);
        let cj_af = tp.conj(l, p_imr_new, p_r0_new);
        let bt_mr = tp.beta_n(inv_mr_r0, &[nr_body, vmem, vro]);
        let p_af = tp.eq_mp_rev(bt_mr, cj_af);
        let ap1 = tp.app_eq(inv_mr_r0, nr_sym);
        let ap2 = tp.mk_comb(ap1, nm_sym);
        let r_ro = tp.refl(vro);
        let ap3 = tp.mk_comb(ap2, r_ro);
        let p_post = tp.eq_mp(ap3, p_af);
        let d_po = tp.disch(l, app, p_post);
        let h_post = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_po);
        prove_safe_step_cont(core, &mut tp, bundle, prog.term(), None, n0_tm, pc2_tm, inv_mem_ro, inv_mr_r0, goal_tm, nr_tm, nm_tm, h_step, h_post, cur_s)?
    };

    // Discharge `len_h_128` and `len_env_le` into `h_safe_init`!
    let h_safe_init = {
        let fn_bt = tp.beta_n(init_inv_fn, &[vh, vp, vc]);
        let fn_bt_s = tp.sym(fn_bt);
        let sf_c = tp.arena_mut().mk_const0(checker_forge::C_CF_SAFE);
        let sf_p0 = mk_app2(tp.arena_mut(), sf_c, prog.term(), n0_tm);
        let ap1 = tp.app_eq(sf_p0, fn_bt_s);
        let r_g = tp.refl(goal_tm);
        let rw = tp.mk_comb(ap1, r_g);
        let s0_fn = tp.eq_mp(rw, cur_s);
        let d = tp.disch_many(l, &[len_h_128, len_env_le], s0_fn);
        tp.forall_intro_many(l, &[(0, bytes), (1, bytes), (2, bytes)], d)
    };

    // Prove `h_init`: `∀h p c. len h = N128 ==> len(pack_env h p c) <= MAX_CHK_ENV ==> init_inv_fn h p c regs0 mem0 ro0`
    let h_init = {
        let r_m = tp.refl(mem0_tm);
        let r_ro = tp.refl(ro0_tm);
        let body_ok = tp.conj(l, r_m, r_ro);
        let bt_i = tp.beta_n(inv_mem_ro, &[regs0_tm, mem0_tm, ro0_tm]);
        let p_inv = tp.eq_mp_rev(bt_i, body_ok);
        let fn_bt = tp.beta_n(init_inv_fn, &[vh, vp, vc]);
        let fn_bt_s = tp.sym(fn_bt);
        let r_r0 = tp.refl(regs0_tm);
        let c1 = tp.mk_comb(fn_bt_s, r_r0);
        let c2 = tp.mk_comb(c1, r_m);
        let rw = tp.mk_comb(c2, r_ro);
        let p_fn = tp.eq_mp(rw, p_inv);
        let d = tp.disch_many(l, &[len_h_128, len_env_le], p_fn);
        tp.forall_intro_many(l, &[(0, bytes), (1, bytes), (2, bytes)], d)
    };

    close_checker_soundness(
        core,
        &mut tp,
        bundle,
        &compiled.code,
        prog.term(),
        init_inv_fn,
        h_safe_init,
        h_init,
        "k512_soundness_template",
    )
}
