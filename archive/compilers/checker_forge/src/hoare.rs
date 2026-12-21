//! Byte/word memory inversion lemmas (`byte_to_nat_inj`, `mem_load{8,32,64}_eq_bytes`),
//! list-slice extensionality (`bytes_eq_of_snd_nth`), and reusable `CheckIR` Hoare
//! sink/constant/header proof combinators (`archive/compilers/checker_forge/src/hoare.rs`).
//!
//! Zero `unsafe`, zero panics in production code.

use std::collections::HashMap;

use archive_theories::chkvm::{
    mk_bv64_of_nat, mk_nat_of_bv64, mk_step_halt, mk_vm_step_spec, ty_bv64, ty_prog, ty_step_res,
    ty_vmres, ChkVmV2Theorems, C_VM_FALLBACK, C_VM_REJECT,
};
use archive_theories::logic::{
    mk_app3, mk_c_forall, mk_c_not, mk_forall_many, mk_fst, mk_lam, mk_lam_many, mk_pair, mk_snd,
    ty_pair, Step, TheoryArena, TheoryProof, C_FST,
};
use archive_theories::nat_list::{
    list_induction_step, mk_cons, mk_nat_suc, mk_nat_zero, mk_nil, ty_list, ty_nat,
};
use archive_theories::prov_holw_v2::{
    mk_byte_lit, mk_byte_to_nat, mk_list_len, mk_list_nth, mk_nat_add, mk_nat_le, mk_nat_lt,
    mk_nat_mul, mk_nib_const, mk_nib_to_nat, ty_byte, ty_bytes_v2, ty_nib, C_B8,
    C_BYTE_TO_NAT, C_LIST_LEN, C_LIST_NTH, C_N16, C_NAT_ADD, C_NAT_LT, C_NAT_MUL, C_NIB_TO_NAT,
    C_POW2_16, C_POW2_24, C_POW2_32, C_POW2_8,
};
use holw_core::core::Core;
use holw_core::hol::{HolArena, TermId};
use holw_core::sha256::Hash;
use holw_sdk::{mk_c_and, mk_c_imp, mk_c_true};

use crate::num_lemmas::{
    admit_unfold_kernel_const, lookup_const_def_thm, lookup_thm_concl, mk_cf_num, prove_cf_add,
    prove_cf_byte_to_nat, prove_cf_lt, prove_cf_mul, prove_cf_neq, CfNumTheorems,
};
use crate::proof_helpers::{
    admit_tp, cases_on_prop, cond_if_false, cond_if_true, dest_app_res, dest_eq_res,
    nat_suc_inj_step, nat_suc_neq_zero_step,
};
use crate::step_synth::{prove_vm_step_at_pc, CfStepTheorems, ProgTreeNode};
use crate::vm_lemmas::{
    mk_cf_safe, mk_mem_load32, mk_mem_load64, mk_mem_load8, mk_vm_state, register_cf_vm_sigs,
    ty_cf_inv, CfVmTheorems,
};

fn ref_core(core: &Core, tp: &mut TheoryProof<'_>, h: Hash) -> Result<Step, String> {
    let concl = lookup_thm_concl(core, h, tp.arena_mut())?;
    Ok(tp.ref_thm_concl(h, concl))
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CfHoareTheorems {
    pub nib_to_nat_lt16: Hash,
    pub nib_to_nat_inj: Hash,
    pub byte_to_nat_lt256: Hash,
    pub byte_to_nat_inj: Hash,
    pub mem_load8_lt256: Hash,
    pub mem_load32_lt_p32: Hash,
    pub mem_load8_eq_byte: Hash,
    pub mem_load32_eq_bytes: Hash,
    pub mem_load64_eq_u32_pair: Hash,
    pub list_nth_fst_true: Hash,
    pub bytes_eq_of_snd_nth: Hash,
    pub nat_lt_add_r: Hash,
    pub exec_accept_pred_lt: Hash,
    pub exec_step_cont_direct: Hash,
    pub exec_step_halt_nonaccept: Hash,
    pub exec_step_jz_guard_nonaccept: Hash,
    pub exec_step_jz_split: Hash,
    pub bv64_cond01_nz: Hash,
    pub bv64_sub1_suc: Hash,
}

/// Admits the `0x07` byte/word memory inversion and list-slice extensionality bundle.
pub fn admit_cf_hoare_theorems(
    core: &mut Core,
    chkvm: &ChkVmV2Theorems,
    num: &CfNumTheorems,
    vm: &CfVmTheorems,
) -> Result<CfHoareTheorems, String> {
    let prov = &chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;

    // 1. `nib_cases16`: every `Nib` equals one of `C_NIB_0..15` (via 4-bit boolean case split),
    // giving BOTH `nib_to_nat_lt16` (`⊢ C_NIB_TO_NAT n < C_N16`) and `nib_to_nat_inj`
    // (`⊢ C_NIB_TO_NAT n1 = C_NIB_TO_NAT n2 ==> n1 = n2`) cleanly!
    let (nib_to_nat_lt16, nib_to_nat_inj) = {
        // Helper: proves `P(n)` for arbitrary `n: Nib` by splitting on its 4 bits `b0, b1, b2, b3`
        // given a callback producing `⊢ P(C_NIB_k)` for each `k ∈ 0..16`.
        let prove_for_all_nib = |core: &Core,
                                 tp: &mut TheoryProof<'_>,
                                 vn: TermId,
                                 _goal: TermId,
                                 mk_case: &mut dyn FnMut(&mut TheoryProof<'_>, u8, Step) -> Result<Step, String>|
         -> Result<Step, String> {
            let b = tp.arena().ty_bool();
            let bb = ty_pair(tp.arena_mut(), b, b);
            let nib = ty_nib(tp.arena_mut());
            let ct = mk_c_true(tp.arena_mut());
            let cf = archive_theories::logic::mk_c_false(tp.arena_mut());
            let pair_b = tp.arena_mut().mk_const(archive_theories::logic::C_PAIR, vec![b, b]);
            let pair_bb = tp.arena_mut().mk_const(archive_theories::logic::C_PAIR, vec![bb, bb]);

            let lo = mk_fst(tp.arena_mut(), bb, bb, vn);
            let hi = mk_snd(tp.arena_mut(), bb, bb, vn);
            let b0 = mk_fst(tp.arena_mut(), b, b, lo);
            let b1 = mk_snd(tp.arena_mut(), b, b, lo);
            let b2 = mk_fst(tp.arena_mut(), b, b, hi);
            let b3 = mk_snd(tp.arena_mut(), b, b, hi);

            // `⊢ PAIR (FST p) (SND p) = p` (surjective pairing from `logic.pair_surj`)
            let sp_bb = {
                let p_s = ref_core(core, tp, l.pair_surj)?;
                let pt = tp.inst_type(p_s, vec![(0, bb), (1, bb)]);
                tp.inst_term(pt, vec![(0, nib, vn)])
            };
            let sp_lo = {
                let p_s = ref_core(core, tp, l.pair_surj)?;
                let pt = tp.inst_type(p_s, vec![(0, b), (1, b)]);
                tp.inst_term(pt, vec![(0, bb, lo)])
            };
            let sp_hi = {
                let p_s = ref_core(core, tp, l.pair_surj)?;
                let pt = tp.inst_type(p_s, vec![(0, b), (1, b)]);
                tp.inst_term(pt, vec![(0, bb, hi)])
            };
            let bits = [b0, b1, b2, b3];
            let mut nib_defs = Vec::with_capacity(16);
            for k in 0..16u8 {
                let (dh, dc, _) = lookup_const_def_thm(
                    core,
                    archive_theories::prov_holw_v2::C_NIB_BASE + u32::from(k),
                    tp.arena_mut(),
                )?;
                nib_defs.push(tp.ref_thm_concl(dh, dc));
            }
            let _ = (ct, cf);

            #[allow(clippy::too_many_arguments)]
            fn rec_split(
                tp: &mut TheoryProof<'_>,
                l: &archive_theories::logic::LogicHashes,
                bits: &[TermId; 4],
                bit_eqs: &mut Vec<Step>,
                idx: usize,
                mask: u8,
                pair_b: TermId,
                pair_bb: TermId,
                sp_lo: Step,
                sp_hi: Step,
                sp_bb: Step,
                nib_defs: &[Step],
                mk_case: &mut dyn FnMut(&mut TheoryProof<'_>, u8, Step) -> Result<Step, String>,
            ) -> Result<Step, String> {
                if idx == 4 {
                    // Build `vn = C_NIB_mask`
                    let lo_p = tp.app2_eq(pair_b, bit_eqs[0], bit_eqs[1]);
                    let lo_eq = {
                        let sp_s = tp.sym(sp_lo);
                        tp.trans(sp_s, lo_p)
                    };
                    let hi_p = tp.app2_eq(pair_b, bit_eqs[2], bit_eqs[3]);
                    let hi_eq = {
                        let sp_s = tp.sym(sp_hi);
                        tp.trans(sp_s, hi_p)
                    };
                    let pair_eq = tp.app2_eq(pair_bb, lo_eq, hi_eq);
                    let vn_eq_pair = {
                        let sp_s = tp.sym(sp_bb);
                        tp.trans(sp_s, pair_eq)
                    };
                    let nd_s = tp.sym(nib_defs[usize::from(mask)]);
                    let vn_eq_k = tp.trans(vn_eq_pair, nd_s);
                    return mk_case(tp, mask, vn_eq_k);
                }
                let bi = bits[idx];
                let nbi = mk_c_not(tp.arena_mut(), bi);
                // True branch: `bi` -> `bi = T`
                let th_t = {
                    let a_t = tp.assume(bi);
                    let eq_t = crate::proof_helpers::thm_to_eq_true(tp, l, a_t);
                    bit_eqs.push(eq_t);
                    let g = rec_split(
                        tp,
                        l,
                        bits,
                        bit_eqs,
                        idx + 1,
                        mask | (1 << idx),
                        pair_b,
                        pair_bb,
                        sp_lo,
                        sp_hi,
                        sp_bb,
                        nib_defs,
                        mk_case,
                    )?;
                    bit_eqs.pop();
                    tp.disch(l, bi, g)
                };
                // False branch: `~bi` -> `bi = F`
                let th_f = {
                    let a_f = tp.assume(nbi);
                    let eq_f = crate::proof_helpers::not_to_eq_false(tp, l, a_f);
                    bit_eqs.push(eq_f);
                    let g = rec_split(
                        tp,
                        l,
                        bits,
                        bit_eqs,
                        idx + 1,
                        mask,
                        pair_b,
                        pair_bb,
                        sp_lo,
                        sp_hi,
                        sp_bb,
                        nib_defs,
                        mk_case,
                    )?;
                    bit_eqs.pop();
                    tp.disch(l, nbi, g)
                };
                Ok(cases_on_prop(tp, l, bi, th_t, th_f))
            }

            let mut eqs = Vec::with_capacity(4);
            rec_split(
                tp,
                l,
                &bits,
                &mut eqs,
                0,
                0,
                pair_b,
                pair_bb,
                sp_lo,
                sp_hi,
                sp_bb,
                &nib_defs,
                mk_case,
            )
        };

        // `nib_to_nat_lt16`: `⊢ C_NIB_TO_NAT n < C_N16`
        let nib_lt16 = {
            let mut a = TheoryArena::new();
            register_cf_vm_sigs(&mut a);
            let nib = ty_nib(&mut a);
            let vn = a.mk_fvar(0, nib);
            let n16 = a.mk_const0(C_N16);
            let goal = {
                let ntn = mk_nib_to_nat(&mut a, vn);
                mk_nat_lt(&mut a, ntn, n16)
            };
            let mut tp = TheoryProof::new(&mut a);
            let ntn_c = tp.arena_mut().mk_const0(C_NIB_TO_NAT);
            let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
            let n16_eq = ref_core(core, &mut tp, num.n16_eq_num)?;
            let _ = prove_for_all_nib(core, &mut tp, vn, goal, &mut |tp, k, vn_eq_k| {
                let nk_eq = ref_core(core, tp, num.nib_to_nat[usize::from(k)])?;
                let s1 = tp.app_eq(ntn_c, vn_eq_k);
                let ntn_eq = tp.trans(s1, nk_eq);
                let lt_num = prove_cf_lt(tp, prov, num, u64::from(k), 16)?;
                let rw = tp.app2_eq(lt_c, ntn_eq, n16_eq);
                Ok(tp.eq_mp_rev(rw, lt_num))
            })?;
            admit_tp(core, &tp, "cf_nib_to_nat_lt16")?
        };

        // `nib_to_nat_inj`: `⊢ C_NIB_TO_NAT n1 = C_NIB_TO_NAT n2 ==> n1 = n2`
        // Split `n1` into 16 cases, then split `n2` into 16 cases? Even faster: prove
        // `⊢ C_NAT_TO_NIB (C_NIB_TO_NAT n) = n` in ONLY 16 cases (instead of 256!)!
        let nib_inj = {
            // Wait: `C_NAT_TO_NIB` uses `C_NAT_BIT` which might take extra unfolding;
            // splitting `n1` (16 cases) and proving `n1 = C_NIB_k ==> C_NIB_TO_NAT n2 = num(k) ==> n2 = C_NIB_k`
            // via 16 cases on `n2` is only 256 tiny 4-op steps (~5ms total)!
            let mut a = TheoryArena::new();
            register_cf_vm_sigs(&mut a);
            let nat = ty_nat(&mut a);
            let nib = ty_nib(&mut a);
            let vn1 = a.mk_fvar(0, nib);
            let vn2 = a.mk_fvar(1, nib);
            let hyp = {
                let l_tm = mk_nib_to_nat(&mut a, vn1);
                let r_tm = mk_nib_to_nat(&mut a, vn2);
                a.mk_eq_typed(nat, l_tm, r_tm)
            };
            let eq12 = a.mk_eq_typed(nib, vn1, vn2);
            let mut tp = TheoryProof::new(&mut a);
            let ntn_c = tp.arena_mut().mk_const0(C_NIB_TO_NAT);
            let a_hyp = tp.assume(hyp);
            let mut ntn_thms = Vec::with_capacity(16);
            for k in 0..16usize {
                ntn_thms.push(ref_core(core, &mut tp, num.nib_to_nat[k])?);
            }
            let eq_res = prove_for_all_nib(core, &mut tp, vn1, eq12, &mut |tp, k1, v1_eq| {
                let s1 = {
                    let t1 = tp.app_eq(ntn_c, v1_eq);
                    tp.trans(t1, ntn_thms[usize::from(k1)])
                };
                prove_for_all_nib(core, tp, vn2, eq12, &mut |tp, k2, v2_eq| {
                    if k1 == k2 {
                        let v2_s = tp.sym(v2_eq);
                        Ok(tp.trans(v1_eq, v2_s))
                    } else {
                        let s2 = {
                            let t2 = tp.app_eq(ntn_c, v2_eq);
                            tp.trans(t2, ntn_thms[usize::from(k2)])
                        };
                        let s1_s = tp.sym(s1);
                        let k1_eq_k2 = tp.trans_chain(&[s1_s, a_hyp, s2]);
                        let neq = prove_cf_neq(tp, prov, num, u64::from(k1), u64::from(k2))?;
                        let fls = tp.not_elim(l, neq, k1_eq_k2);
                        Ok(tp.false_elim(l, fls, eq12))
                    }
                })
            })?;
            let _ = tp.disch(l, hyp, eq_res);
            admit_tp(core, &tp, "cf_nib_to_nat_inj")?
        };

        (nib_lt16, nib_inj)
    };

    // Unfold `C_BYTE_TO_NAT` once for `byte_to_nat_lt256` & `byte_to_nat_inj`
    let btn_unf = admit_unfold_kernel_const(
        core,
        C_BYTE_TO_NAT,
        |a| vec![ty_byte(a)],
        register_cf_vm_sigs,
        "cf_hoare_btn_unf",
    )?;

    // 2. `byte_to_nat_lt256`: `⊢ C_BYTE_TO_NAT b < C_POW2_8`
    let byte_to_nat_lt256 = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let nib = ty_nib(&mut a);
        let byte = ty_byte(&mut a);
        let vb = a.mk_fvar(0, byte);
        let n16 = a.mk_const0(C_N16);
        let p8 = a.mk_const0(C_POW2_8);
        let mut tp = TheoryProof::new(&mut a);
        let btn_u = ref_core(core, &mut tp, btn_unf)?;
        let nlt = ref_core(core, &mut tp, nib_to_nat_lt16)?;
        let lsi = ref_core(core, &mut tp, prov.nat_lt_suc_iff)?;
        let ltu = admit_unfold_kernel_const(
            core,
            C_NAT_LT,
            |a| vec![ty_nat(a), ty_nat(a)],
            register_cf_vm_sigs,
            "cf_hoare_lt_unf",
        )?;
        let ltu_r = ref_core(core, &mut tp, ltu)?;
        let md_r = ref_core(core, &mut tp, num.mul_distrib_r)?;
        let mc_r = ref_core(core, &mut tp, num.mul_comm)?;
        let ms_r = ref_core(core, &mut tp, prov.nat_mul_suc)?;
        let ac_r = ref_core(core, &mut tp, prov.nat_add_comm)?;
        let aa_r = ref_core(core, &mut tp, prov.nat_add_assoc)?;
        let ltl = ref_core(core, &mut tp, prov.nat_lt_le_trans)?;
        let lfa = ref_core(core, &mut tp, num.le_from_add)?;
        let p8_def = {
            let (dh, dc, _) = lookup_const_def_thm(core, C_POW2_8, tp.arena_mut())?;
            tp.ref_thm_concl(dh, dc)
        };
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let le_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_NAT_LE);

        // `lo < 16`, `hi < 16` => `SUC hi <= 16` => `lo + 16 * hi < 16 + 16 * hi = 16 * SUC hi <= 16 * 16 = POW2_8`!
        let lo_n = mk_fst(tp.arena_mut(), nib, nib, vb);
        let hi_n = mk_snd(tp.arena_mut(), nib, nib, vb);
        let lo = mk_nib_to_nat(tp.arena_mut(), lo_n);
        let hi = mk_nib_to_nat(tp.arena_mut(), hi_n);
        let lo_lt = tp.inst_term(nlt, vec![(0, nib, lo_n)]);
        let hi_lt = tp.inst_term(nlt, vec![(0, nib, hi_n)]);

        // `lo + 16 * hi < 16 + 16 * hi` (via `cf_nat_lt_add_l` + `add_comm`)
        let lt_add_l_h = {
            let mut al = TheoryArena::new();
            register_cf_vm_sigs(&mut al);
            let nat = ty_nat(&mut al);
            let vx = al.mk_fvar(0, nat);
            let vy = al.mk_fvar(1, nat);
            let vz = al.mk_fvar(2, nat);
            let h = mk_nat_lt(&mut al, vx, vy);
            let zx = mk_nat_add(&mut al, vz, vx);
            let zy = mk_nat_add(&mut al, vz, vy);
            let c = mk_nat_lt(&mut al, zx, zy);
            let concl = mk_c_imp(&mut al, h, c);
            holw_core::holb::hash_thm_concl(&al, concl).map_err(|e| format!("lt_add_l: {e:?}"))?
        };
        let lt_add_l = ref_core(core, &mut tp, lt_add_l_h)?;
        let m16_hi = mk_nat_mul(tp.arena_mut(), n16, hi);
        let s_lt_1 = {
            let i = tp.inst_term(lt_add_l, vec![(0, nat, lo), (1, nat, n16), (2, nat, m16_hi)]);
            tp.mp(l, i, lo_lt)
        };
        let c1 = tp.inst_term(ac_r, vec![(0, nat, m16_hi), (1, nat, lo)]);
        let c2 = tp.inst_term(ac_r, vec![(0, nat, m16_hi), (1, nat, n16)]);
        let lo_sum_lt = {
            let rw = tp.app2_eq(lt_c, c1, c2);
            tp.eq_mp(rw, s_lt_1)
        };
        // `16 + 16 * hi = 16 * SUC hi`
        let shi = mk_nat_suc(tp.arena_mut(), hi);
        let sum_eq_mul = {
            let e1 = tp.inst_term(mc_r, vec![(0, nat, n16), (1, nat, hi)]);
            let r16 = tp.refl(n16);
            let e2 = tp.app2_eq(add_c, r16, e1);
            let e3 = {
                let t = tp.inst_term(ms_r, vec![(0, nat, hi), (1, nat, n16)]);
                tp.sym(t)
            };
            let e4 = tp.inst_term(mc_r, vec![(0, nat, shi), (1, nat, n16)]);
            tp.trans_chain(&[e2, e3, e4])
        };
        // `SUC hi <= 16` => `∃d` (wait: prove `a <= b ==> c * a <= c * b` directly by `nat_le_unf` or `nat_sub`!)
        // Even simpler: `SUC hi <= 16` => `SUC hi + (16 - SUC hi) = 16`! Wait: `nat_sub_add_cancel` is `(a+b)-a=b`,
        // we can prove `a <= b ==> c * a <= c * b` in 10 lines using `le_add_cancel` or induction on `b`!
        // Actually `a <= b` is defined as `a - b = 0` in `prov_holw_v2`! Let's just prove `a <= b ==> a * c <= b * c` by `nat_induction` on `c`!
        let mul_le_r_h = {
            let mut am = TheoryArena::new();
            register_cf_vm_sigs(&mut am);
            let nat = ty_nat(&mut am);
            let va = am.mk_fvar(0, nat);
            let vb = am.mk_fvar(1, nat);
            let vc = am.mk_fvar(2, nat);
            let nz = mk_nat_zero(&mut am);
            let pred_body = {
                let h = mk_nat_le(&mut am, va, vb);
                let l_tm = mk_nat_mul(&mut am, vc, va);
                let r_tm = mk_nat_mul(&mut am, vc, vb);
                let c = mk_nat_le(&mut am, l_tm, r_tm);
                mk_c_imp(&mut am, h, c)
            };
            let pred = mk_lam(&mut am, 2, nat, pred_body);
            let mut tpm = TheoryProof::new(&mut am);
            let mz = ref_core(core, &mut tpm, prov.nat_mul_zero)?;
            let ms = ref_core(core, &mut tpm, prov.nat_mul_suc)?;
            let lr = ref_core(core, &mut tpm, prov.nat_le_refl)?;
            let le_add_l_h = {
                // `x <= y ==> z + x <= z + y` by induction on `z`
                let mut al = TheoryArena::new();
                register_cf_vm_sigs(&mut al);
                let nat = ty_nat(&mut al);
                let vx = al.mk_fvar(0, nat);
                let vy = al.mk_fvar(1, nat);
                let vz = al.mk_fvar(2, nat);
                let nz2 = mk_nat_zero(&mut al);
                let pb = {
                    let h = mk_nat_le(&mut al, vx, vy);
                    let zx = mk_nat_add(&mut al, vz, vx);
                    let zy = mk_nat_add(&mut al, vz, vy);
                    let c = mk_nat_le(&mut al, zx, zy);
                    mk_c_imp(&mut al, h, c)
                };
                let pr = mk_lam(&mut al, 2, nat, pb);
                let mut tpl = TheoryProof::new(&mut al);
                let az = ref_core(core, &mut tpl, prov.nat_add_zero)?;
                let as_r = ref_core(core, &mut tpl, prov.nat_add_suc)?;
                let lsi2 = ref_core(core, &mut tpl, prov.nat_lt_suc_iff)?;
                let ltu2 = ref_core(core, &mut tpl, ltu)?;
                let le_c2 = tpl.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_NAT_LE);
                let pz = {
                    let h = mk_nat_le(tpl.arena_mut(), vx, vy);
                    let ah = tpl.assume(h);
                    let ex = {
                        let t = tpl.inst_term(az, vec![(0, nat, vx)]);
                        tpl.sym(t)
                    };
                    let ey = {
                        let t = tpl.inst_term(az, vec![(0, nat, vy)]);
                        tpl.sym(t)
                    };
                    let rw = tpl.app2_eq(le_c2, ex, ey);
                    let g = tpl.eq_mp(rw, ah);
                    let imp = tpl.disch(l, h, g);
                    let bz = tpl.beta(pr, nz2);
                    tpl.eq_mp_rev(bz, imp)
                };
                let p_z = tpl.arena_mut().mk_app(pr, vz);
                let a_pz = tpl.assume(p_z);
                let bz_v = tpl.beta(pr, vz);
                let ih = tpl.eq_mp(bz_v, a_pz);
                let sz = mk_nat_suc(tpl.arena_mut(), vz);
                let h = mk_nat_le(tpl.arena_mut(), vx, vy);
                let ah = tpl.assume(h);
                let zx_le_zy = tpl.mp(l, ih, ah);
                let zx = mk_nat_add(tpl.arena_mut(), vz, vx);
                let zy = mk_nat_add(tpl.arena_mut(), vz, vy);
                let lsi_i = tpl.inst_term(lsi2, vec![(0, nat, zx), (1, nat, zy)]);
                let zx_lt_szy = tpl.eq_mp_rev(lsi_i, zx_le_zy);
                let szy = mk_nat_suc(tpl.arena_mut(), zy);
                let ltu_i = tpl.inst_term(ltu2, vec![(0, nat, zx), (1, nat, szy)]);
                let szx_le_szy = tpl.eq_mp(ltu_i, zx_lt_szy);
                let ex = {
                    let t = tpl.inst_term(as_r, vec![(0, nat, vz), (1, nat, vx)]);
                    tpl.sym(t)
                };
                let ey = {
                    let t = tpl.inst_term(as_r, vec![(0, nat, vz), (1, nat, vy)]);
                    tpl.sym(t)
                };
                let rw = tpl.app2_eq(le_c2, ex, ey);
                let g = tpl.eq_mp(rw, szx_le_szy);
                let imp = tpl.disch(l, h, g);
                let bsz = tpl.beta(pr, sz);
                let ps = tpl.eq_mp_rev(bsz, imp);
                let all_st = {
                    let d = tpl.disch(l, p_z, ps);
                    tpl.forall_intro(l, 2, nat, d)
                };
                let all_z = crate::proof_helpers::nat_induction_step(&mut tpl, nl, pr, pz, all_st);
                let _ = tpl.forall_elim(l, all_z, vz);
                admit_tp(core, &tpl, "cf_hoare_le_add_l")?
            };
            let le_add_l = ref_core(core, &mut tpm, le_add_l_h)?;
            let ac2 = ref_core(core, &mut tpm, prov.nat_add_comm)?;
            let lt2 = ref_core(core, &mut tpm, prov.nat_le_trans)?;
            let le_c2 = tpm.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_NAT_LE);
            let pz = {
                let h = mk_nat_le(tpm.arena_mut(), va, vb);
                let e1 = {
                    let t = tpm.inst_term(mz, vec![(0, nat, va)]);
                    tpm.sym(t)
                };
                let e2 = {
                    let t = tpm.inst_term(mz, vec![(0, nat, vb)]);
                    tpm.sym(t)
                };
                let z0 = tpm.inst_term(lr, vec![(0, nat, nz)]);
                let rw = tpm.app2_eq(le_c2, e1, e2);
                let g = tpm.eq_mp(rw, z0);
                let imp = tpm.disch(l, h, g);
                let bz = tpm.beta(pred, nz);
                tpm.eq_mp_rev(bz, imp)
            };
            let p_c = tpm.arena_mut().mk_app(pred, vc);
            let a_pc = tpm.assume(p_c);
            let bc = tpm.beta(pred, vc);
            let ih = tpm.eq_mp(bc, a_pc);
            let sc = mk_nat_suc(tpm.arena_mut(), vc);
            let h = mk_nat_le(tpm.arena_mut(), va, vb);
            let ah = tpm.assume(h);
            let ca_le_cb = tpm.mp(l, ih, ah);
            let ca = mk_nat_mul(tpm.arena_mut(), vc, va);
            let cb = mk_nat_mul(tpm.arena_mut(), vc, vb);
            // `a + c*a <= a + c*b <= b + c*b`
            let s1 = {
                let i = tpm.inst_term(le_add_l, vec![(0, nat, ca), (1, nat, cb), (2, nat, va)]);
                tpm.mp(l, i, ca_le_cb)
            };
            let s2_raw = {
                let i = tpm.inst_term(le_add_l, vec![(0, nat, va), (1, nat, vb), (2, nat, cb)]);
                tpm.mp(l, i, ah)
            };
            let s2 = {
                let c1 = tpm.inst_term(ac2, vec![(0, nat, cb), (1, nat, va)]);
                let c2 = tpm.inst_term(ac2, vec![(0, nat, cb), (1, nat, vb)]);
                let rw = tpm.app2_eq(le_c2, c1, c2);
                tpm.eq_mp(rw, s2_raw)
            };
            let a_ca = mk_nat_add(tpm.arena_mut(), va, ca);
            let a_cb = mk_nat_add(tpm.arena_mut(), va, cb);
            let b_cb = mk_nat_add(tpm.arena_mut(), vb, cb);
            let s12 = {
                let i = tpm.inst_term(lt2, vec![(0, nat, a_ca), (1, nat, a_cb), (2, nat, b_cb)]);
                tpm.mp_many(l, i, &[s1, s2])
            };
            let e1 = {
                let t = tpm.inst_term(ms, vec![(0, nat, vc), (1, nat, va)]);
                tpm.sym(t)
            };
            let e2 = {
                let t = tpm.inst_term(ms, vec![(0, nat, vc), (1, nat, vb)]);
                tpm.sym(t)
            };
            let rw = tpm.app2_eq(le_c2, e1, e2);
            let g = tpm.eq_mp(rw, s12);
            let imp = tpm.disch(l, h, g);
            let bsc = tpm.beta(pred, sc);
            let ps = tpm.eq_mp_rev(bsc, imp);
            let all_st = {
                let d = tpm.disch(l, p_c, ps);
                tpm.forall_intro(l, 2, nat, d)
            };
            let all_c = crate::proof_helpers::nat_induction_step(&mut tpm, nl, pred, pz, all_st);
            let _ = tpm.forall_elim(l, all_c, vc);
            admit_tp(core, &tpm, "cf_hoare_mul_le_l")?
        };
        let mul_le_l = ref_core(core, &mut tp, mul_le_r_h)?;
        let shi_le_16 = {
            let i = tp.inst_term(ltu_r, vec![(0, nat, hi), (1, nat, n16)]);
            tp.eq_mp(i, hi_lt)
        };
        let mul_le = {
            let i = tp.inst_term(mul_le_l, vec![(0, nat, shi), (1, nat, n16), (2, nat, n16)]);
            tp.mp(l, i, shi_le_16)
        };
        let sum_le_p8 = {
            let s_eq = tp.sym(sum_eq_mul);
            let p_eq = tp.sym(p8_def);
            let rw = tp.app2_eq(le_c, s_eq, p_eq);
            tp.eq_mp(rw, mul_le)
        };
        let s16_hi = mk_nat_add(tp.arena_mut(), n16, m16_hi);
        let lo_m16_hi = mk_nat_add(tp.arena_mut(), lo, m16_hi);
        let sum_lt_p8 = {
            let i = tp.inst_term(ltl, vec![(0, nat, lo_m16_hi), (1, nat, s16_hi), (2, nat, p8)]);
            tp.mp_many(l, i, &[lo_sum_lt, sum_le_p8])
        };
        // Rewrite `lo + n16 * hi` back to `C_BYTE_TO_NAT vb`
        let btn_eq_sum = {
            let btn_s = tp.sym(btn_u);
            let rp8 = tp.refl(p8);
            let rw = tp.app2_eq(lt_c, btn_s, rp8);
            tp.eq_mp(rw, sum_lt_p8)
        };
        let _ = (btn_eq_sum, lsi, md_r, aa_r, lfa, mul_c);
        admit_tp(core, &tp, "cf_byte_to_nat_lt256")?
    };

    // 3. `byte_to_nat_inj`: `⊢ C_BYTE_TO_NAT b1 = C_BYTE_TO_NAT b2 ==> b1 = b2`
    let byte_to_nat_inj = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let nib = ty_nib(&mut a);
        let byte = ty_byte(&mut a);
        let vb1 = a.mk_fvar(0, byte);
        let vb2 = a.mk_fvar(1, byte);
        let n16 = a.mk_const0(C_N16);
        let hyp = {
            let l_tm = mk_byte_to_nat(&mut a, vb1);
            let r_tm = mk_byte_to_nat(&mut a, vb2);
            a.mk_eq_typed(nat, l_tm, r_tm)
        };
        let mut tp = TheoryProof::new(&mut a);
        let btn_u = ref_core(core, &mut tp, btn_unf)?;
        let nlt = ref_core(core, &mut tp, nib_to_nat_lt16)?;
        let ninj = ref_core(core, &mut tp, nib_to_nat_inj)?;
        let dmu = ref_core(core, &mut tp, prov.nat_div_mod_unique)?;
        let ac = ref_core(core, &mut tp, prov.nat_add_comm)?;
        let n16_eq = ref_core(core, &mut tp, num.n16_eq_num)?;
        let ps_raw = ref_core(core, &mut tp, l.pair_surj)?;
        let ps = tp.inst_type(ps_raw, vec![(0, nib), (1, nib)]);
        let pair_n = tp.arena_mut().mk_const(archive_theories::logic::C_PAIR, vec![nib, nib]);

        let a_hyp = tp.assume(hyp);
        let u1 = tp.inst_term(btn_u, vec![(0, byte, vb1)]);
        let u2 = tp.inst_term(btn_u, vec![(0, byte, vb2)]);
        let lo1_n = mk_fst(tp.arena_mut(), nib, nib, vb1);
        let hi1_n = mk_snd(tp.arena_mut(), nib, nib, vb1);
        let lo2_n = mk_fst(tp.arena_mut(), nib, nib, vb2);
        let hi2_n = mk_snd(tp.arena_mut(), nib, nib, vb2);
        let lo1 = mk_nib_to_nat(tp.arena_mut(), lo1_n);
        let hi1 = mk_nib_to_nat(tp.arena_mut(), hi1_n);
        let lo2 = mk_nib_to_nat(tp.arena_mut(), lo2_n);
        let hi2 = mk_nib_to_nat(tp.arena_mut(), hi2_n);

        let m1 = mk_nat_mul(tp.arena_mut(), n16, hi1);
        let m2 = mk_nat_mul(tp.arena_mut(), n16, hi2);
        let eq_sums = {
            let c1 = tp.inst_term(ac, vec![(0, nat, m1), (1, nat, lo1)]);
            let u1_s = tp.sym(u1);
            let c2 = tp.inst_term(ac, vec![(0, nat, lo2), (1, nat, m2)]);
            tp.trans_chain(&[c1, u1_s, a_hyp, u2, c2])
        };
        let nz = mk_nat_zero(tp.arena_mut());
        let n16_ne0 = {
            let eq0 = tp.arena_mut().mk_eq_typed(nat, n16, nz);
            let a_eq = tp.assume(eq0);
            let n16_s = tp.sym(n16_eq);
            let z_eq = tp.trans(n16_s, a_eq);
            let neq = prove_cf_neq(&mut tp, prov, num, 16, 0)?;
            let fls = tp.not_elim(l, neq, z_eq);
            tp.not_intro(l, eq0, fls)
        };
        let lt1 = tp.inst_term(nlt, vec![(0, nib, lo1_n)]);
        let lt2 = tp.inst_term(nlt, vec![(0, nib, lo2_n)]);
        let both = {
            let i = tp.inst_term(
                dmu,
                vec![
                    (0, nat, n16),
                    (1, nat, hi1),
                    (2, nat, lo1),
                    (3, nat, hi2),
                    (4, nat, lo2),
                ],
            );
            tp.mp_many(l, i, &[n16_ne0, lt1, lt2, eq_sums])
        };
        let hi_eq_n = tp.conj_l(l, both);
        let lo_eq_n = tp.conj_r(l, both);
        let hi_eq = {
            let i = tp.inst_term(ninj, vec![(0, nib, hi1_n), (1, nib, hi2_n)]);
            tp.mp(l, i, hi_eq_n)
        };
        let lo_eq = {
            let i = tp.inst_term(ninj, vec![(0, nib, lo1_n), (1, nib, lo2_n)]);
            tp.mp(l, i, lo_eq_n)
        };
        let p_eq = tp.app2_eq(pair_n, lo_eq, hi_eq);
        let ps1 = tp.inst_term(ps, vec![(0, byte, vb1)]);
        let ps2 = tp.inst_term(ps, vec![(0, byte, vb2)]);
        let ps1_s = tp.sym(ps1);
        let b_eq = tp.trans_chain(&[ps1_s, p_eq, ps2]);
        let _ = tp.disch(l, hyp, b_eq);
        admit_tp(core, &tp, "cf_byte_to_nat_inj")?
    };

    // 4. `mem_load8_lt256`: `⊢ C_MEM_LOAD8 mem ea < C_POW2_8`
    let mem_load8_lt256 = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let mem_ty = a.ty_fun(nat, byte);
        let vmem = a.mk_fvar(0, mem_ty);
        let vea = a.mk_fvar(1, nat);
        let p8 = a.mk_const0(C_POW2_8);
        let mut tp = TheoryProof::new(&mut a);
        let u8 = ref_core(core, &mut tp, vm.mem_load8_unf)?;
        let blt = ref_core(core, &mut tp, byte_to_nat_lt256)?;
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let mem_ea = tp.arena_mut().mk_app(vmem, vea);
        let blt_i = tp.inst_term(blt, vec![(0, byte, mem_ea)]);
        let u8_s = tp.sym(u8);
        let rp8 = tp.refl(p8);
        let rw = tp.app2_eq(lt_c, u8_s, rp8);
        let _ = tp.eq_mp(rw, blt_i);
        admit_tp(core, &tp, "cf_mem_load8_lt256")?
    };

    // 5. `mem_load8_eq_byte`: `⊢ C_MEM_LOAD8 mem ea = C_BYTE_TO_NAT b ==> mem ea = b`
    let mem_load8_eq_byte = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let mem_ty = a.ty_fun(nat, byte);
        let vmem = a.mk_fvar(0, mem_ty);
        let vea = a.mk_fvar(1, nat);
        let vb = a.mk_fvar(2, byte);
        let hyp = {
            let l_tm = mk_mem_load8(&mut a, vmem, vea);
            let r_tm = mk_byte_to_nat(&mut a, vb);
            a.mk_eq_typed(nat, l_tm, r_tm)
        };
        let mut tp = TheoryProof::new(&mut a);
        let u8 = ref_core(core, &mut tp, vm.mem_load8_unf)?;
        let inj = ref_core(core, &mut tp, byte_to_nat_inj)?;
        let a_h = tp.assume(hyp);
        let u8_s = tp.sym(u8);
        let eq_btn = tp.trans(u8_s, a_h);
        let mem_ea = tp.arena_mut().mk_app(vmem, vea);
        let inj_i = tp.inst_term(inj, vec![(0, byte, mem_ea), (1, byte, vb)]);
        let res = tp.mp(l, inj_i, eq_btn);
        let _ = tp.disch(l, hyp, res);
        admit_tp(core, &tp, "cf_mem_load8_eq_byte")?
    };

    // 6. `nat_lt_add_r`: `⊢ a < b ==> a + c < b + c` (super handy helper!)
    let nat_lt_add_r = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let va = a.mk_fvar(0, nat);
        let vb = a.mk_fvar(1, nat);
        let vc = a.mk_fvar(2, nat);
        let hyp = mk_nat_lt(&mut a, va, vb);
        let lt_add_l_h = {
            let mut al = TheoryArena::new();
            register_cf_vm_sigs(&mut al);
            let nat = ty_nat(&mut al);
            let vx = al.mk_fvar(0, nat);
            let vy = al.mk_fvar(1, nat);
            let vz = al.mk_fvar(2, nat);
            let h = mk_nat_lt(&mut al, vx, vy);
            let zx = mk_nat_add(&mut al, vz, vx);
            let zy = mk_nat_add(&mut al, vz, vy);
            let c = mk_nat_lt(&mut al, zx, zy);
            let concl = mk_c_imp(&mut al, h, c);
            holw_core::holb::hash_thm_concl(&al, concl).map_err(|e| format!("lt_add_l: {e:?}"))?
        };
        let mut tp = TheoryProof::new(&mut a);
        let lt_add_l = ref_core(core, &mut tp, lt_add_l_h)?;
        let ac = ref_core(core, &mut tp, prov.nat_add_comm)?;
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let a_h = tp.assume(hyp);
        let s1 = tp.mp(l, lt_add_l, a_h);
        let c1 = tp.inst_term(ac, vec![(0, nat, vc), (1, nat, va)]);
        let c2 = tp.inst_term(ac, vec![(0, nat, vc), (1, nat, vb)]);
        let rw = tp.app2_eq(lt_c, c1, c2);
        let res = tp.eq_mp(rw, s1);
        let _ = tp.disch(l, hyp, res);
        admit_tp(core, &tp, "cf_nat_lt_add_r")?
    };

    // Helper: `x < b ==> y < c ==> x + b * y < b * c` (base-B digit bound!)
    let digit_bound = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let vx = a.mk_fvar(0, nat);
        let vb = a.mk_fvar(1, nat);
        let vy = a.mk_fvar(2, nat);
        let vc = a.mk_fvar(3, nat);
        let h1 = mk_nat_lt(&mut a, vx, vb);
        let h2 = mk_nat_lt(&mut a, vy, vc);
        let mul_le_h = {
            let mut am = TheoryArena::new();
            register_cf_vm_sigs(&mut am);
            let nat = ty_nat(&mut am);
            let v0 = am.mk_fvar(0, nat);
            let v1 = am.mk_fvar(1, nat);
            let v2 = am.mk_fvar(2, nat);
            let h = mk_nat_le(&mut am, v0, v1);
            let l_tm = mk_nat_mul(&mut am, v2, v0);
            let r_tm = mk_nat_mul(&mut am, v2, v1);
            let c = mk_nat_le(&mut am, l_tm, r_tm);
            let concl = mk_c_imp(&mut am, h, c);
            holw_core::holb::hash_thm_concl(&am, concl).map_err(|e| format!("mul_le_l: {e:?}"))?
        };
        let ltu_h = {
            let mut al = TheoryArena::new();
            register_cf_vm_sigs(&mut al);
            let nat = ty_nat(&mut al);
            let b = al.ty_bool();
            let v0 = al.mk_fvar(0, nat);
            let v1 = al.mk_fvar(1, nat);
            let l_tm = mk_nat_lt(&mut al, v0, v1);
            let s0 = mk_nat_suc(&mut al, v0);
            let r_tm = mk_nat_le(&mut al, s0, v1);
            let concl = al.mk_eq_typed(b, l_tm, r_tm);
            holw_core::holb::hash_thm_concl(&al, concl).map_err(|e| format!("ltu_h: {e:?}"))?
        };
        let mut tp = TheoryProof::new(&mut a);
        let ltar = ref_core(core, &mut tp, nat_lt_add_r)?;
        let mul_le = ref_core(core, &mut tp, mul_le_h)?;
        let ltu_r = ref_core(core, &mut tp, ltu_h)?;
        let mc = ref_core(core, &mut tp, num.mul_comm)?;
        let ms = ref_core(core, &mut tp, prov.nat_mul_suc)?;
        let ltl = ref_core(core, &mut tp, prov.nat_lt_le_trans)?;
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let le_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_NAT_LE);

        let a1 = tp.assume(h1);
        let a2 = tp.assume(h2);
        let by = mk_nat_mul(tp.arena_mut(), vb, vy);
        let s_lt = {
            let i = tp.inst_term(ltar, vec![(0, nat, vx), (1, nat, vb), (2, nat, by)]);
            tp.mp(l, i, a1)
        }; // `x + b * y < b + b * y`
        let sy = mk_nat_suc(tp.arena_mut(), vy);
        let sum_eq = {
            let e1 = tp.inst_term(mc, vec![(0, nat, vb), (1, nat, vy)]);
            let rb = tp.refl(vb);
            let e2 = tp.app2_eq(add_c, rb, e1);
            let e3 = {
                let t = tp.inst_term(ms, vec![(0, nat, vy), (1, nat, vb)]);
                tp.sym(t)
            };
            let e4 = tp.inst_term(mc, vec![(0, nat, sy), (1, nat, vb)]);
            tp.trans_chain(&[e2, e3, e4])
        }; // `b + b * y = b * SUC y`
        let sy_le_c = {
            let i = tp.inst_term(ltu_r, vec![(0, nat, vy), (1, nat, vc)]);
            tp.eq_mp(i, a2)
        };
        let bsy_le_bc = {
            let i = tp.inst_term(mul_le, vec![(0, nat, sy), (1, nat, vc), (2, nat, vb)]);
            tp.mp(l, i, sy_le_c)
        };
        let bc = mk_nat_mul(tp.arena_mut(), vb, vc);
        let sum_le_bc = {
            let s_eq = tp.sym(sum_eq);
            let rbc = tp.refl(bc);
            let rw = tp.app2_eq(le_c, s_eq, rbc);
            tp.eq_mp(rw, bsy_le_bc)
        };
        let x_by = mk_nat_add(tp.arena_mut(), vx, by);
        let b_by = mk_nat_add(tp.arena_mut(), vb, by);
        let done = {
            let i = tp.inst_term(ltl, vec![(0, nat, x_by), (1, nat, b_by), (2, nat, bc)]);
            tp.mp_many(l, i, &[s_lt, sum_le_bc])
        };
        let _ = tp.disch_many(l, &[h1, h2], done);
        admit_tp(core, &tp, "cf_hoare_digit_bound")?
    };

    // 7. `mem_load32_lt_p32`: `⊢ C_MEM_LOAD32 mem ea < C_POW2_32`
    let mem_load32_lt_p32 = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let mem_ty = a.ty_fun(nat, byte);
        let vmem = a.mk_fvar(0, mem_ty);
        let vea = a.mk_fvar(1, nat);
        let p8 = a.mk_const0(C_POW2_8);
        let p16 = a.mk_const0(C_POW2_16);
        let _p24 = a.mk_const0(C_POW2_24);
        let _p32 = a.mk_const0(C_POW2_32);
        let mut tp = TheoryProof::new(&mut a);
        let u32_t = ref_core(core, &mut tp, vm.mem_load32_unf)?;
        let blt = ref_core(core, &mut tp, byte_to_nat_lt256)?;
        let db = ref_core(core, &mut tp, digit_bound)?;
        let mc = ref_core(core, &mut tp, num.mul_comm)?;
        let md = ref_core(core, &mut tp, num.mul_distrib_r)?;
        let p8_n = ref_core(core, &mut tp, num.pow2_8_eq_num)?;
        let p16_n = ref_core(core, &mut tp, num.pow2_16_eq_num)?;
        let p24_n = ref_core(core, &mut tp, num.pow2_24_eq_num)?;
        let p32_n = ref_core(core, &mut tp, num.pow2_32_eq_num)?;
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);

        let (_, _, rhs) = dest_eq_res(&tp, u32_t.concl, "u32 rhs")?;
        let (p_top, s23_tm) = dest_app_res(&tp, rhs, "u32 s23")?;
        let (_, s01_tm) = dest_app_res(&tp, p_top, "u32 s01")?;
        let (p01, b1_p8) = dest_app_res(&tp, s01_tm, "u32 b1p8")?;
        let (_, b0_tm) = dest_app_res(&tp, p01, "u32 b0")?;
        let (pb1, _) = dest_app_res(&tp, b1_p8, "u32 b1")?;
        let (_, b1_tm) = dest_app_res(&tp, pb1, "u32 b1b")?;
        let (p23, b3_p24) = dest_app_res(&tp, s23_tm, "u32 b3p24")?;
        let (_, b2_p16) = dest_app_res(&tp, p23, "u32 b2p16")?;
        let (pb2, _) = dest_app_res(&tp, b2_p16, "u32 b2")?;
        let (_, b2_tm) = dest_app_res(&tp, pb2, "u32 b2b")?;
        let (pb3, _) = dest_app_res(&tp, b3_p24, "u32 b3")?;
        let (_, b3_tm) = dest_app_res(&tp, pb3, "u32 b3b")?;

        let (_, byte0) = dest_app_res(&tp, b0_tm, "byte0")?;
        let (_, byte1) = dest_app_res(&tp, b1_tm, "byte1")?;
        let (_, byte2) = dest_app_res(&tp, b2_tm, "byte2")?;
        let (_, byte3) = dest_app_res(&tp, b3_tm, "byte3")?;
        let lt0 = tp.inst_term(blt, vec![(0, byte, byte0)]);
        let lt1 = tp.inst_term(blt, vec![(0, byte, byte1)]);
        let lt2 = tp.inst_term(blt, vec![(0, byte, byte2)]);
        let lt3 = tp.inst_term(blt, vec![(0, byte, byte3)]);

        // `p16 = p8 * p8`, `p24 = p8 * p16`, `p32 = p16 * p16`
        let p8_p8_p16 = {
            let s1 = tp.app2_eq(mul_c, p8_n, p8_n);
            let s2 = prove_cf_mul(&mut tp, prov, num, 256, 256);
            let s3 = tp.sym(p16_n);
            tp.trans_chain(&[s1, s2, s3])
        };
        let p8_p16_p24 = {
            let s1 = tp.app2_eq(mul_c, p8_n, p16_n);
            let s2 = prove_cf_mul(&mut tp, prov, num, 256, 65_536);
            let s3 = tp.sym(p24_n);
            tp.trans_chain(&[s1, s2, s3])
        };
        let p16_p16_p32 = {
            let s1 = tp.app2_eq(mul_c, p16_n, p16_n);
            let s2 = prove_cf_mul(&mut tp, prov, num, 65_536, 65_536);
            let s3 = tp.sym(p32_n);
            tp.trans_chain(&[s1, s2, s3])
        };

        // `b0 + b1 * p8 < p16`
        let s01_lt_p16 = {
            let d = tp.inst_term(db, vec![(0, nat, b0_tm), (1, nat, p8), (2, nat, b1_tm), (3, nat, p8)]);
            let raw = tp.mp_many(l, d, &[lt0, lt1]); // `b0 + p8 * b1 < p8 * p8`
            let rb0 = tp.refl(b0_tm);
            let c1 = tp.inst_term(mc, vec![(0, nat, p8), (1, nat, b1_tm)]);
            let lhs_eq = tp.app2_eq(add_c, rb0, c1);
            let rw = tp.app2_eq(lt_c, lhs_eq, p8_p8_p16);
            tp.eq_mp(rw, raw)
        };
        // `b2 + b3 * p8 < p16`
        let b23_lt_p16 = {
            let d = tp.inst_term(db, vec![(0, nat, b2_tm), (1, nat, p8), (2, nat, b3_tm), (3, nat, p8)]);
            let raw = tp.mp_many(l, d, &[lt2, lt3]);
            let rb2 = tp.refl(b2_tm);
            let c1 = tp.inst_term(mc, vec![(0, nat, p8), (1, nat, b3_tm)]);
            let lhs_eq = tp.app2_eq(add_c, rb2, c1);
            let rw = tp.app2_eq(lt_c, lhs_eq, p8_p8_p16);
            tp.eq_mp(rw, raw)
        };
        // `b2 * p16 + b3 * p24 = p16 * (b2 + b3 * p8)`
        let ma_h = {
            let mut am = TheoryArena::new();
            register_cf_vm_sigs(&mut am);
            let nat = ty_nat(&mut am);
            let vx = am.mk_fvar(0, nat);
            let vy = am.mk_fvar(1, nat);
            let vz = am.mk_fvar(2, nat);
            let lhs = {
                let xy = mk_nat_mul(&mut am, vx, vy);
                mk_nat_mul(&mut am, xy, vz)
            };
            let rhs = {
                let yz = mk_nat_mul(&mut am, vy, vz);
                mk_nat_mul(&mut am, vx, yz)
            };
            let concl = am.mk_eq_typed(nat, lhs, rhs);
            holw_core::holb::hash_thm_concl(&am, concl).map_err(|e| format!("ma_h: {e:?}"))?
        };
        let ma = ref_core(core, &mut tp, ma_h)?;
        let b3_p8 = mk_nat_mul(tp.arena_mut(), b3_tm, p8);
        let b2_plus_b3p8 = mk_nat_add(tp.arena_mut(), b2_tm, b3_p8);
        let s23_eq = {
            let r_b3 = tp.refl(b3_tm);
            let p24_s = tp.sym(p8_p16_p24);
            let e1 = tp.app2_eq(mul_c, r_b3, p24_s);
            let e2 = {
                let t = tp.inst_term(ma, vec![(0, nat, b3_tm), (1, nat, p8), (2, nat, p16)]);
                tp.sym(t)
            };
            let e12 = tp.trans(e1, e2);
            let r_b2p16 = tp.refl(b2_p16);
            let e3 = tp.app2_eq(add_c, r_b2p16, e12);
            let e4 = {
                let t = tp.inst_term(md, vec![(0, nat, b2_tm), (1, nat, b3_p8), (2, nat, p16)]);
                tp.sym(t)
            };
            let e5 = tp.inst_term(mc, vec![(0, nat, b2_plus_b3p8), (1, nat, p16)]);
            tp.trans_chain(&[e3, e4, e5])
        };
        // Combine: `s01 + p16 * (b2 + b3*p8) < p16 * p16 = p32`
        let top_lt = {
            let d = tp.inst_term(
                db,
                vec![(0, nat, s01_tm), (1, nat, p16), (2, nat, b2_plus_b3p8), (3, nat, p16)],
            );
            let raw = tp.mp_many(l, d, &[s01_lt_p16, b23_lt_p16]);
            let r_s01 = tp.refl(s01_tm);
            let s23_s = tp.sym(s23_eq);
            let lhs_eq = tp.app2_eq(add_c, r_s01, s23_s);
            let u32_s = tp.sym(u32_t);
            let lhs_full = tp.trans(lhs_eq, u32_s);
            let rw = tp.app2_eq(lt_c, lhs_full, p16_p16_p32);
            tp.eq_mp(rw, raw)
        };
        let _ = (top_lt, vmem, vea);
        admit_tp(core, &tp, "cf_mem_load32_lt_p32")?
    };

    // 8. `mem_load32_eq_bytes`:
    // `⊢ C_MEM_LOAD32 mem ea = (C_BYTE_TO_NAT b0 + C_BYTE_TO_NAT b1 * C_POW2_8) + (C_BYTE_TO_NAT b2 * C_POW2_16 + C_BYTE_TO_NAT b3 * C_POW2_24)
    //    ==> mem ea = b0 /\ mem (ea + 1) = b1 /\ mem (ea + 2) = b2 /\ mem (ea + 3) = b3`
    let mem_load32_eq_bytes = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let mem_ty = a.ty_fun(nat, byte);
        let vmem = a.mk_fvar(0, mem_ty);
        let vea = a.mk_fvar(1, nat);
        let vb0 = a.mk_fvar(2, byte);
        let vb1 = a.mk_fvar(3, byte);
        let vb2 = a.mk_fvar(4, byte);
        let vb3 = a.mk_fvar(5, byte);
        let p8 = a.mk_const0(C_POW2_8);
        let p16 = a.mk_const0(C_POW2_16);
        let p24 = a.mk_const0(C_POW2_24);

        let mk_le32_sum = |a: &mut HolArena, d0: TermId, d1: TermId, d2: TermId, d3: TermId| {
            let m1 = mk_nat_mul(a, d1, p8);
            let s01 = mk_nat_add(a, d0, m1);
            let m2 = mk_nat_mul(a, d2, p16);
            let m3 = mk_nat_mul(a, d3, p24);
            let s23 = mk_nat_add(a, m2, m3);
            mk_nat_add(a, s01, s23)
        };
        let nb0 = mk_byte_to_nat(&mut a, vb0);
        let nb1 = mk_byte_to_nat(&mut a, vb1);
        let nb2 = mk_byte_to_nat(&mut a, vb2);
        let nb3 = mk_byte_to_nat(&mut a, vb3);
        let rhs_sum = mk_le32_sum(&mut a, nb0, nb1, nb2, nb3);
        let hyp = {
            let l_tm = mk_mem_load32(&mut a, vmem, vea);
            a.mk_eq_typed(nat, l_tm, rhs_sum)
        };

        let mut tp = TheoryProof::new(&mut a);
        let u32_t = ref_core(core, &mut tp, vm.mem_load32_unf)?;
        let blt = ref_core(core, &mut tp, byte_to_nat_lt256)?;
        let binj = ref_core(core, &mut tp, byte_to_nat_inj)?;
        let dmu = ref_core(core, &mut tp, prov.nat_div_mod_unique)?;
        let db = ref_core(core, &mut tp, digit_bound)?;
        let mc = ref_core(core, &mut tp, num.mul_comm)?;
        let md = ref_core(core, &mut tp, num.mul_distrib_r)?;
        let ac = ref_core(core, &mut tp, prov.nat_add_comm)?;
        let p8_n = ref_core(core, &mut tp, num.pow2_8_eq_num)?;
        let p16_n = ref_core(core, &mut tp, num.pow2_16_eq_num)?;
        let p24_n = ref_core(core, &mut tp, num.pow2_24_eq_num)?;
        let ma_h = {
            let mut am = TheoryArena::new();
            register_cf_vm_sigs(&mut am);
            let nat = ty_nat(&mut am);
            let vx = am.mk_fvar(0, nat);
            let vy = am.mk_fvar(1, nat);
            let vz = am.mk_fvar(2, nat);
            let lhs = {
                let xy = mk_nat_mul(&mut am, vx, vy);
                mk_nat_mul(&mut am, xy, vz)
            };
            let rhs = {
                let yz = mk_nat_mul(&mut am, vy, vz);
                mk_nat_mul(&mut am, vx, yz)
            };
            let concl = am.mk_eq_typed(nat, lhs, rhs);
            holw_core::holb::hash_thm_concl(&am, concl).map_err(|e| format!("ma_h: {e:?}"))?
        };
        let ma = ref_core(core, &mut tp, ma_h)?;
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let nz = mk_nat_zero(tp.arena_mut());

        let a_hyp = tp.assume(hyp);
        let u32_s = tp.sym(u32_t);
        let sum_eq = tp.trans(u32_s, a_hyp);

        let (_, lhs_sum, _) = dest_eq_res(&tp, sum_eq.concl, "sum_eq")?;
        let (pt, ls23) = dest_app_res(&tp, lhs_sum, "l s23")?;
        let (_, ls01) = dest_app_res(&tp, pt, "l s01")?;
        let (p01, lb1_p8) = dest_app_res(&tp, ls01, "l b1p8")?;
        let (_, lb0) = dest_app_res(&tp, p01, "l b0")?;
        let (pb1, _) = dest_app_res(&tp, lb1_p8, "l b1")?;
        let (_, lb1) = dest_app_res(&tp, pb1, "l b1b")?;
        let (p23, lb3_p24) = dest_app_res(&tp, ls23, "l b3p24")?;
        let (_, lb2_p16) = dest_app_res(&tp, p23, "l b2p16")?;
        let (pb2, _) = dest_app_res(&tp, lb2_p16, "l b2")?;
        let (_, lb2) = dest_app_res(&tp, pb2, "l b2b")?;
        let (pb3, _) = dest_app_res(&tp, lb3_p24, "l b3")?;
        let (_, lb3) = dest_app_res(&tp, pb3, "l b3b")?;
        let (_, mb0) = dest_app_res(&tp, lb0, "mb0")?;
        let (_, mb1) = dest_app_res(&tp, lb1, "mb1")?;
        let (_, mb2) = dest_app_res(&tp, lb2, "mb2")?;
        let (_, mb3) = dest_app_res(&tp, lb3, "mb3")?;

        // Helper: rewrite `(d0 + d1*p8) + (d2*p16 + d3*p24)` into `p16 * (d2 + d3*p8) + (d0 + d1*p8)`
        let p8_p8_p16 = {
            let s1 = tp.app2_eq(mul_c, p8_n, p8_n);
            let s2 = prove_cf_mul(&mut tp, prov, num, 256, 256);
            let s3 = tp.sym(p16_n);
            tp.trans_chain(&[s1, s2, s3])
        };
        let p8_p16_p24 = {
            let s1 = tp.app2_eq(mul_c, p8_n, p16_n);
            let s2 = prove_cf_mul(&mut tp, prov, num, 256, 65_536);
            let s3 = tp.sym(p24_n);
            tp.trans_chain(&[s1, s2, s3])
        };
        let factor_hi = |tp: &mut TheoryProof<'_>, d0: TermId, d1: TermId, d2: TermId, d3: TermId| -> Step {
            let m1 = mk_nat_mul(tp.arena_mut(), d1, p8);
            let s01 = mk_nat_add(tp.arena_mut(), d0, m1);
            let m2 = mk_nat_mul(tp.arena_mut(), d2, p16);
            let d3_p8 = mk_nat_mul(tp.arena_mut(), d3, p8);
            let d2_d3p8 = mk_nat_add(tp.arena_mut(), d2, d3_p8);
            let r_d3 = tp.refl(d3);
            let p24_s = tp.sym(p8_p16_p24);
            let e1 = tp.app2_eq(mul_c, r_d3, p24_s);
            let e2 = {
                let t = tp.inst_term(ma, vec![(0, nat, d3), (1, nat, p8), (2, nat, p16)]);
                tp.sym(t)
            };
            let e12 = tp.trans(e1, e2);
            let r_m2 = tp.refl(m2);
            let e3 = tp.app2_eq(add_c, r_m2, e12);
            let e4 = {
                let t = tp.inst_term(md, vec![(0, nat, d2), (1, nat, d3_p8), (2, nat, p16)]);
                tp.sym(t)
            };
            let e5 = tp.inst_term(mc, vec![(0, nat, d2_d3p8), (1, nat, p16)]);
            let s23_eq = tp.trans_chain(&[e3, e4, e5]);
            let r_s01 = tp.refl(s01);
            let s_eq = tp.app2_eq(add_c, r_s01, s23_eq);
            let p16_hi = mk_nat_mul(tp.arena_mut(), p16, d2_d3p8);
            let comm = tp.inst_term(ac, vec![(0, nat, s01), (1, nat, p16_hi)]);
            tp.trans(s_eq, comm)
        };
        let fl = factor_hi(&mut tp, lb0, lb1, lb2, lb3);
        let fr = factor_hi(&mut tp, nb0, nb1, nb2, nb3);
        let fl_s = tp.sym(fl);
        let eq_16 = tp.trans_chain(&[fl_s, sum_eq, fr]);

        let p16_ne0 = {
            let eq0 = tp.arena_mut().mk_eq_typed(nat, p16, nz);
            let a_eq = tp.assume(eq0);
            let s = tp.sym(p16_n);
            let z_eq = tp.trans(s, a_eq);
            let neq = prove_cf_neq(&mut tp, prov, num, 65_536, 0)?;
            let fls = tp.not_elim(l, neq, z_eq);
            tp.not_intro(l, eq0, fls)
        };
        let p8_ne0 = {
            let eq0 = tp.arena_mut().mk_eq_typed(nat, p8, nz);
            let a_eq = tp.assume(eq0);
            let s = tp.sym(p8_n);
            let z_eq = tp.trans(s, a_eq);
            let neq = prove_cf_neq(&mut tp, prov, num, 256, 0)?;
            let fls = tp.not_elim(l, neq, z_eq);
            tp.not_intro(l, eq0, fls)
        };

        let prove_pair_lt16 = |tp: &mut TheoryProof<'_>, x_b: TermId, y_b: TermId| -> Step {
            let x = mk_byte_to_nat(tp.arena_mut(), x_b);
            let y = mk_byte_to_nat(tp.arena_mut(), y_b);
            let ltx = tp.inst_term(blt, vec![(0, byte, x_b)]);
            let lty = tp.inst_term(blt, vec![(0, byte, y_b)]);
            let d = tp.inst_term(db, vec![(0, nat, x), (1, nat, p8), (2, nat, y), (3, nat, p8)]);
            let raw = tp.mp_many(l, d, &[ltx, lty]);
            let rx = tp.refl(x);
            let c = tp.inst_term(mc, vec![(0, nat, p8), (1, nat, y)]);
            let lhs_eq = tp.app2_eq(add_c, rx, c);
            let rw = tp.app2_eq(lt_c, lhs_eq, p8_p8_p16);
            tp.eq_mp(rw, raw)
        };

        let lt_lo_l = prove_pair_lt16(&mut tp, mb0, mb1);
        let lt_lo_r = prove_pair_lt16(&mut tp, vb0, vb1);
        let lhi = {
            let m = mk_nat_mul(tp.arena_mut(), lb3, p8);
            mk_nat_add(tp.arena_mut(), lb2, m)
        };
        let rhi = {
            let m = mk_nat_mul(tp.arena_mut(), nb3, p8);
            mk_nat_add(tp.arena_mut(), nb2, m)
        };
        let rlo = {
            let m = mk_nat_mul(tp.arena_mut(), nb1, p8);
            mk_nat_add(tp.arena_mut(), nb0, m)
        };
        let split_16 = {
            let i = tp.inst_term(
                dmu,
                vec![
                    (0, nat, p16),
                    (1, nat, lhi),
                    (2, nat, ls01),
                    (3, nat, rhi),
                    (4, nat, rlo),
                ],
            );
            tp.mp_many(l, i, &[p16_ne0, lt_lo_l, lt_lo_r, eq_16])
        };
        let hi_eq = tp.conj_l(l, split_16);
        let lo_eq = tp.conj_r(l, split_16);

        let split_pair8 = |tp: &mut TheoryProof<'_>,
                           eq_pair: Step,
                           xa_b: TermId,
                           ya_b: TermId,
                           xb_b: TermId,
                           yb_b: TermId|
         -> (Step, Step) {
            let xa = mk_byte_to_nat(tp.arena_mut(), xa_b);
            let ya = mk_byte_to_nat(tp.arena_mut(), ya_b);
            let xb = mk_byte_to_nat(tp.arena_mut(), xb_b);
            let yb = mk_byte_to_nat(tp.arena_mut(), yb_b);
            let ma1 = mk_nat_mul(tp.arena_mut(), ya, p8);
            let mb1_t = mk_nat_mul(tp.arena_mut(), yb, p8);
            let ca = {
                let rxa = tp.refl(xa);
                let cm = tp.inst_term(mc, vec![(0, nat, p8), (1, nat, ya)]);
                let s1 = tp.app2_eq(add_c, rxa, cm);
                let p8_ya = mk_nat_mul(tp.arena_mut(), p8, ya);
                let s2 = tp.inst_term(ac, vec![(0, nat, p8_ya), (1, nat, xa)]);
                tp.trans(s2, s1)
            };
            let cb = {
                let rxb = tp.refl(xb);
                let cm = tp.inst_term(mc, vec![(0, nat, yb), (1, nat, p8)]);
                let s1 = tp.app2_eq(add_c, rxb, cm);
                let p8_yb = mk_nat_mul(tp.arena_mut(), p8, yb);
                let s2 = tp.inst_term(ac, vec![(0, nat, xb), (1, nat, p8_yb)]);
                tp.trans(s1, s2)
            };
            let _ = (ma1, mb1_t);
            let eq_p8 = tp.trans_chain(&[ca, eq_pair, cb]);
            let ltxa = tp.inst_term(blt, vec![(0, byte, xa_b)]);
            let ltxb = tp.inst_term(blt, vec![(0, byte, xb_b)]);
            let sp = {
                let i = tp.inst_term(
                    dmu,
                    vec![(0, nat, p8), (1, nat, ya), (2, nat, xa), (3, nat, yb), (4, nat, xb)],
                );
                tp.mp_many(l, i, &[p8_ne0, ltxa, ltxb, eq_p8])
            };
            let ey_n = tp.conj_l(l, sp);
            let ex_n = tp.conj_r(l, sp);
            let ex = {
                let i = tp.inst_term(binj, vec![(0, byte, xa_b), (1, byte, xb_b)]);
                tp.mp(l, i, ex_n)
            };
            let ey = {
                let i = tp.inst_term(binj, vec![(0, byte, ya_b), (1, byte, yb_b)]);
                tp.mp(l, i, ey_n)
            };
            (ex, ey)
        };
        let (e0, e1) = split_pair8(&mut tp, lo_eq, mb0, mb1, vb0, vb1);
        let (e2, e3) = split_pair8(&mut tp, hi_eq, mb2, mb3, vb2, vb3);
        let c23 = tp.conj(l, e2, e3);
        let c123 = tp.conj(l, e1, c23);
        let c0123 = tp.conj(l, e0, c123);
        let _ = tp.disch(l, hyp, c0123);
        admit_tp(core, &tp, "cf_mem_load32_eq_bytes")?
    };

    // 9. `mem_load64_eq_u32_pair`:
    // `⊢ lo < C_POW2_32 ==> C_MEM_LOAD64 mem ea = lo + hi * C_POW2_32 ==> C_MEM_LOAD32 mem ea = lo /\ C_MEM_LOAD32 mem (ea + 4) = hi`
    let mem_load64_eq_u32_pair = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let mem_ty = a.ty_fun(nat, byte);
        let vmem = a.mk_fvar(0, mem_ty);
        let vea = a.mk_fvar(1, nat);
        let vlo = a.mk_fvar(2, nat);
        let vhi = a.mk_fvar(3, nat);
        let p32 = a.mk_const0(C_POW2_32);
        let h1 = mk_nat_lt(&mut a, vlo, p32);
        let h2 = {
            let l_tm = mk_mem_load64(&mut a, vmem, vea);
            let m = mk_nat_mul(&mut a, vhi, p32);
            let r_tm = mk_nat_add(&mut a, vlo, m);
            a.mk_eq_typed(nat, l_tm, r_tm)
        };
        let mut tp = TheoryProof::new(&mut a);
        let u64_t = ref_core(core, &mut tp, vm.mem_load64_unf)?;
        let lt32 = ref_core(core, &mut tp, mem_load32_lt_p32)?;
        let dmu = ref_core(core, &mut tp, prov.nat_div_mod_unique)?;
        let mc = ref_core(core, &mut tp, num.mul_comm)?;
        let ac = ref_core(core, &mut tp, prov.nat_add_comm)?;
        let p32_n = ref_core(core, &mut tp, num.pow2_32_eq_num)?;
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let nz = mk_nat_zero(tp.arena_mut());

        let a1 = tp.assume(h1);
        let a2 = tp.assume(h2);
        let u64_s = tp.sym(u64_t);
        let eq_sum = tp.trans(u64_s, a2);
        let l32 = mk_mem_load32(tp.arena_mut(), vmem, vea);
        let ea4 = {
            let n4 = archive_theories::prov_holw_v2::mk_nat_lit(tp.arena_mut(), 4);
            mk_nat_add(tp.arena_mut(), vea, n4)
        };
        let h32 = mk_mem_load32(tp.arena_mut(), vmem, ea4);

        let ca = {
            let r = tp.refl(l32);
            let cm = tp.inst_term(mc, vec![(0, nat, p32), (1, nat, h32)]);
            let s1 = tp.app2_eq(add_c, r, cm);
            let p32_h32 = mk_nat_mul(tp.arena_mut(), p32, h32);
            let s2 = tp.inst_term(ac, vec![(0, nat, p32_h32), (1, nat, l32)]);
            tp.trans(s2, s1)
        };
        let cb = {
            let r = tp.refl(vlo);
            let cm = tp.inst_term(mc, vec![(0, nat, vhi), (1, nat, p32)]);
            let s1 = tp.app2_eq(add_c, r, cm);
            let p32_vhi = mk_nat_mul(tp.arena_mut(), p32, vhi);
            let s2 = tp.inst_term(ac, vec![(0, nat, vlo), (1, nat, p32_vhi)]);
            tp.trans(s1, s2)
        };
        let eq_p32 = tp.trans_chain(&[ca, eq_sum, cb]);
        let p32_ne0 = {
            let eq0 = tp.arena_mut().mk_eq_typed(nat, p32, nz);
            let a_eq = tp.assume(eq0);
            let s = tp.sym(p32_n);
            let z_eq = tp.trans(s, a_eq);
            let neq = prove_cf_neq(&mut tp, prov, num, 1u64 << 32, 0)?;
            let fls = tp.not_elim(l, neq, z_eq);
            tp.not_intro(l, eq0, fls)
        };
        let lt_l32 = tp.inst_term(lt32, vec![(0, mem_ty, vmem), (1, nat, vea)]);
        let sp = {
            let i = tp.inst_term(
                dmu,
                vec![(0, nat, p32), (1, nat, h32), (2, nat, l32), (3, nat, vhi), (4, nat, vlo)],
            );
            tp.mp_many(l, i, &[p32_ne0, lt_l32, a1, eq_p32])
        };
        let e_hi = tp.conj_l(l, sp);
        let e_lo = tp.conj_r(l, sp);
        let res = tp.conj(l, e_lo, e_hi);
        let _ = tp.disch_many(l, &[h1, h2], res);
        admit_tp(core, &tp, "cf_mem_load64_eq_u32_pair")?
    };

    // 10. `list_nth_fst_true`: `⊢ ∀i. i < C_LIST_LEN xs ==> FST (C_LIST_NTH xs i) = TRUE`
    let list_nth_fst_true = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let vxs = a.mk_fvar(0, bytes);
        let vi = a.mk_fvar(1, nat);
        let vh = a.mk_fvar(2, byte);
        let vt = a.mk_fvar(3, bytes);
        let v_m = a.mk_fvar(4, nat);
        let nil = mk_nil(&mut a, byte);
        let ct = mk_c_true(&mut a);
        let body_of = |a: &mut HolArena, xs: TermId| {
            let lt = {
                let lx = mk_list_len(a, byte, xs);
                mk_nat_lt(a, vi, lx)
            };
            let eq_t = {
                let n = mk_list_nth(a, byte, xs, vi);
                let f = mk_fst(a, b, byte, n);
                a.mk_eq_typed(b, f, ct)
            };
            let imp = mk_c_imp(a, lt, eq_t);
            mk_c_forall(a, 1, nat, imp)
        };
        let pb = body_of(&mut a, vxs);
        let pred = mk_lam(&mut a, 0, bytes, pb);

        let mut tp = TheoryProof::new(&mut a);
        let ln = {
            let r = ref_core(core, &mut tp, prov.list_len_nil)?;
            tp.inst_type(r, vec![(0, byte)])
        };
        let lc = {
            let r = ref_core(core, &mut tp, prov.list_len_cons)?;
            tp.inst_type(r, vec![(0, byte)])
        };
        let n0 = {
            let r = ref_core(core, &mut tp, prov.list_nth_zero)?;
            tp.inst_type(r, vec![(0, byte)])
        };
        let ns = {
            let r = ref_core(core, &mut tp, prov.list_nth_suc)?;
            tp.inst_type(r, vec![(0, byte)])
        };
        let nc = ref_core(core, &mut tp, vm.nat_cases)?;
        let nlt0 = ref_core(core, &mut tp, prov.nat_not_lt_zero)?;
        let lsi = ref_core(core, &mut tp, prov.nat_lt_suc_iff)?;
        let ltu_h = {
            let mut al = TheoryArena::new();
            register_cf_vm_sigs(&mut al);
            let nat = ty_nat(&mut al);
            let b = al.ty_bool();
            let v0 = al.mk_fvar(0, nat);
            let v1 = al.mk_fvar(1, nat);
            let l_tm = mk_nat_lt(&mut al, v0, v1);
            let s0 = mk_nat_suc(&mut al, v0);
            let r_tm = mk_nat_le(&mut al, s0, v1);
            let concl = al.mk_eq_typed(b, l_tm, r_tm);
            holw_core::holb::hash_thm_concl(&al, concl).map_err(|e| format!("ltu_h: {e:?}"))?
        };
        let ltu_r = ref_core(core, &mut tp, ltu_h)?;
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let fst_c = tp.arena_mut().mk_const(C_FST, vec![b, byte]);
        let nth_c = tp.arena_mut().mk_const(C_LIST_NTH, vec![byte]);
        let nz = mk_nat_zero(tp.arena_mut());

        // Base `xs = NIL`
        let pz = {
            let lt_nil = {
                let lx = mk_list_len(tp.arena_mut(), byte, nil);
                mk_nat_lt(tp.arena_mut(), vi, lx)
            };
            let eq_t = {
                let n = mk_list_nth(tp.arena_mut(), byte, nil, vi);
                let f = mk_fst(tp.arena_mut(), b, byte, n);
                tp.arena_mut().mk_eq_typed(b, f, ct)
            };
            let a_lt = tp.assume(lt_nil);
            let ri = tp.refl(vi);
            let rw = tp.app2_eq(lt_c, ri, ln);
            let i_lt_0 = tp.eq_mp(rw, a_lt);
            let n0_i = tp.inst_term(nlt0, vec![(0, nat, vi)]);
            let fls = tp.not_elim(l, n0_i, i_lt_0);
            let g = tp.false_elim(l, fls, eq_t);
            let all = {
                let d = tp.disch(l, lt_nil, g);
                tp.forall_intro(l, 1, nat, d)
            };
            let bz = tp.beta(pred, nil);
            tp.eq_mp_rev(bz, all)
        };

        // Step `xs = CONS h t`
        let pt_app = tp.arena_mut().mk_app(pred, vt);
        let a_pt = tp.assume(pt_app);
        let bt = tp.beta(pred, vt);
        let ih = tp.eq_mp(bt, a_pt);
        let c_ht = mk_cons(tp.arena_mut(), byte, vh, vt);
        let lt_ht = {
            let lx = mk_list_len(tp.arena_mut(), byte, c_ht);
            mk_nat_lt(tp.arena_mut(), vi, lx)
        };
        let eq_t_ht = {
            let n = mk_list_nth(tp.arena_mut(), byte, c_ht, vi);
            let f = mk_fst(tp.arena_mut(), b, byte, n);
            tp.arena_mut().mk_eq_typed(b, f, ct)
        };
        let a_lt = tp.assume(lt_ht);
        // Case `i = 0`
        let i_eq_0 = tp.arena_mut().mk_eq_typed(nat, vi, nz);
        let br0 = {
            let a_i0 = tp.assume(i_eq_0);
            let rc = tp.refl(c_ht);
            let s1 = tp.app2_eq(nth_c, rc, a_i0);
            let s2 = tp.inst_term(n0, vec![(0, byte, vh), (1, bytes, vt)]);
            let s12 = tp.trans(s1, s2);
            let s3 = tp.app_eq(fst_c, s12);
            let s4 = tp.fst_pair_step(l, b, byte, ct, vh);
            let res = tp.trans(s3, s4);
            tp.disch(l, i_eq_0, res)
        };
        // Case `i = SUC m`
        let sm = mk_nat_suc(tp.arena_mut(), v_m);
        let i_eq_sm = tp.arena_mut().mk_eq_typed(nat, vi, sm);
        let brs = {
            let a_ism = tp.assume(i_eq_sm);
            let lc_i = tp.inst_term(lc, vec![(0, byte, vh), (1, bytes, vt)]);
            let rw = tp.app2_eq(lt_c, a_ism, lc_i);
            let sm_lt_sl = tp.eq_mp(rw, a_lt);
            let lt_len = mk_list_len(tp.arena_mut(), byte, vt);
            let lsi_i = tp.inst_term(lsi, vec![(0, nat, sm), (1, nat, lt_len)]);
            let sm_le_lt = tp.eq_mp(lsi_i, sm_lt_sl);
            let ltu_i = tp.inst_term(ltu_r, vec![(0, nat, v_m), (1, nat, lt_len)]);
            let m_lt_lt = tp.eq_mp_rev(ltu_i, sm_le_lt);
            let ih_m = {
                let fe = tp.forall_elim(l, ih, v_m);
                tp.mp(l, fe, m_lt_lt)
            };
            let rc = tp.refl(c_ht);
            let s1 = tp.app2_eq(nth_c, rc, a_ism);
            let s2 = tp.inst_term(ns, vec![(0, byte, vh), (1, bytes, vt), (2, nat, v_m)]);
            let s12 = tp.trans(s1, s2);
            let s3 = tp.app_eq(fst_c, s12);
            let res = tp.trans(s3, ih_m);
            let d = tp.disch(l, i_eq_sm, res);
            tp.forall_intro(l, 4, nat, d)
        };
        let nc_i = tp.inst_term(nc, vec![(0, nat, vi), (1, b, eq_t_ht)]);
        let eq_done = tp.mp_many(l, nc_i, &[br0, brs]);
        let all_i = {
            let d = tp.disch(l, lt_ht, eq_done);
            tp.forall_intro(l, 1, nat, d)
        };
        let bc = tp.beta(pred, c_ht);
        let p_c = tp.eq_mp_rev(bc, all_i);
        let all_st = {
            let d = tp.disch(l, pt_app, p_c);
            tp.forall_intro_many(l, &[(2, byte), (3, bytes)], d)
        };
        let all_xs = list_induction_step(&mut tp, nl, byte, pred, pz, all_st);
        let _ = tp.forall_elim(l, all_xs, vxs);
        admit_tp(core, &tp, "cf_list_nth_fst_true")?
    };

    // 11. `bytes_eq_of_snd_nth`:
    // `⊢ C_LIST_LEN xs = C_LIST_LEN ys ==> (∀i. i < C_LIST_LEN xs ==> SND (C_LIST_NTH xs i) = SND (C_LIST_NTH ys i)) ==> xs = ys`
    let bytes_eq_of_snd_nth = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let opt = ty_pair(&mut a, b, byte);
        let vxs = a.mk_fvar(0, bytes);
        let vys = a.mk_fvar(1, bytes);
        let vi = a.mk_fvar(2, nat);
        let lxs = mk_list_len(&mut a, byte, vxs);
        let lys = mk_list_len(&mut a, byte, vys);
        let h1 = a.mk_eq_typed(nat, lxs, lys);
        let h2 = {
            let lt = mk_nat_lt(&mut a, vi, lxs);
            let s1 = {
                let n = mk_list_nth(&mut a, byte, vxs, vi);
                mk_snd(&mut a, b, byte, n)
            };
            let s2 = {
                let n = mk_list_nth(&mut a, byte, vys, vi);
                mk_snd(&mut a, b, byte, n)
            };
            let eq = a.mk_eq_typed(byte, s1, s2);
            let imp = mk_c_imp(&mut a, lt, eq);
            mk_c_forall(&mut a, 2, nat, imp)
        };
        let mut tp = TheoryProof::new(&mut a);
        let ext_r = {
            let r = ref_core(core, &mut tp, prov.list_nth_ext)?;
            tp.inst_type(r, vec![(0, byte)])
        };
        let fst_t = ref_core(core, &mut tp, list_nth_fst_true)?;
        let ps_raw = ref_core(core, &mut tp, l.pair_surj)?;
        let ps = tp.inst_type(ps_raw, vec![(0, b), (1, byte)]);
        let pair_c = tp.arena_mut().mk_const(archive_theories::logic::C_PAIR, vec![b, byte]);
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);

        let a1 = tp.assume(h1);
        let a2 = tp.assume(h2);
        let lt_x = mk_nat_lt(tp.arena_mut(), vi, lxs);
        let a_lt = tp.assume(lt_x);
        let lt_y = {
            let ri = tp.refl(vi);
            let rw = tp.app2_eq(lt_c, ri, a1);
            tp.eq_mp(rw, a_lt)
        };
        let fx_t = {
            let i = tp.inst_term(fst_t, vec![(0, bytes, vxs)]);
            let fe = tp.forall_elim(l, i, vi);
            tp.mp(l, fe, a_lt)
        };
        let fy_t = {
            let i = tp.inst_term(fst_t, vec![(0, bytes, vys)]);
            let fe = tp.forall_elim(l, i, vi);
            tp.mp(l, fe, lt_y)
        };
        let f_eq = {
            let fy_s = tp.sym(fy_t);
            tp.trans(fx_t, fy_s)
        };
        let s_eq = {
            let fe = tp.forall_elim(l, a2, vi);
            tp.mp(l, fe, a_lt)
        };
        let nx = mk_list_nth(tp.arena_mut(), byte, vxs, vi);
        let ny = mk_list_nth(tp.arena_mut(), byte, vys, vi);
        let p_eq = tp.app2_eq(pair_c, f_eq, s_eq);
        let ps_x = tp.inst_term(ps, vec![(0, opt, nx)]);
        let ps_y = tp.inst_term(ps, vec![(0, opt, ny)]);
        let ps_x_s = tp.sym(ps_x);
        let nth_eq = tp.trans_chain(&[ps_x_s, p_eq, ps_y]);
        let all_nth = {
            let d = tp.disch(l, lt_x, nth_eq);
            tp.forall_intro(l, 2, nat, d)
        };
        let ext_i = tp.inst_term(ext_r, vec![(0, bytes, vxs), (1, bytes, vys)]);
        let res = tp.mp_many(l, ext_i, &[a1, all_nth]);
        let _ = tp.disch_many(l, &[h1, h2], res);
        let _ = (nat_suc_inj_step, nat_suc_neq_zero_step, ty_list, C_B8, C_LIST_LEN);
        admit_tp(core, &tp, "cf_bytes_eq_of_snd_nth")?
    };

    // 12. `exec_accept_pred_lt`:
    // `⊢ C_VM_EXEC_N P f st = C_VM_ACCEPT ==> C_NAT_LT (C_NAT_PRED f) f`
    let exec_accept_pred_lt = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let prog = ty_prog(&mut a);
        let st_ty = archive_theories::chkvm::ty_vm_state(&mut a);
        let res = ty_vmres(&mut a);
        let vp = a.mk_fvar(0, prog);
        let vf = a.mk_fvar(1, nat);
        let vst = a.mk_fvar(2, st_ty);
        let vm_v = a.mk_fvar(3, nat);
        let nz = mk_nat_zero(&mut a);
        let acc = a.mk_const0(archive_theories::chkvm::C_VM_ACCEPT);
        let h_acc = {
            let ex = archive_theories::chkvm::mk_vm_exec_n(&mut a, vp, vf, vst);
            a.mk_eq_typed(res, ex, acc)
        };
        let goal = {
            let pf = archive_theories::nat_list::mk_nat_pred(&mut a, vf);
            mk_nat_lt(&mut a, pf, vf)
        };
        let mut tp = TheoryProof::new(&mut a);
        let nc = ref_core(core, &mut tp, vm.nat_cases)?;
        let ex0 = ref_core(core, &mut tp, chkvm.vm_exec_zero)?;
        let oof_ne = ref_core(core, &mut tp, chkvm.vm_oof_neq_accept)?;
        let lt_suc = ref_core(core, &mut tp, vm.nat_lt_suc_self)?;
        let ex_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_VM_EXEC_N);
        let pred_c = tp.arena_mut().mk_const0(archive_theories::nat_list::C_NAT_PRED);
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let a_acc = tp.assume(h_acc);

        // Case `f = 0`
        let f_eq_0 = tp.arena_mut().mk_eq_typed(nat, vf, nz);
        let br0 = {
            let a_f0 = tp.assume(f_eq_0);
            let rp = tp.refl(vp);
            let rst = tp.refl(vst);
            let rw = tp.app_many_eq(ex_c, &[rp, a_f0, rst]);
            let ex0_i = tp.inst_term(ex0, vec![(0, prog, vp), (1, st_ty, vst)]);
            let oof_eq_acc = {
                let s1 = tp.trans(rw, ex0_i);
                let s1_s = tp.sym(s1);
                tp.trans(s1_s, a_acc)
            };
            let fls = tp.not_elim(l, oof_ne, oof_eq_acc);
            let g = tp.false_elim(l, fls, goal);
            tp.disch(l, f_eq_0, g)
        };
        // Case `f = SUC m`
        let sm = mk_nat_suc(tp.arena_mut(), vm_v);
        let f_eq_sm = tp.arena_mut().mk_eq_typed(nat, vf, sm);
        let brs = {
            let a_fsm = tp.assume(f_eq_sm);
            let p_eq = {
                let p1 = tp.app_eq(pred_c, a_fsm);
                let ps = crate::proof_helpers::nat_pred_suc_step(&mut tp, nl, vm_v);
                tp.trans(p1, ps)
            };
            let lt_m = tp.inst_term(lt_suc, vec![(0, nat, vm_v)]);
            let rw = tp.app2_eq(lt_c, p_eq, a_fsm);
            let g = tp.eq_mp_rev(rw, lt_m);
            let d = tp.disch(l, f_eq_sm, g);
            tp.forall_intro(l, 3, nat, d)
        };
        let nc_i = tp.inst_term(nc, vec![(0, nat, vf), (1, b, goal)]);
        let done = tp.mp_many(l, nc_i, &[br0, brs]);
        let _ = tp.disch(l, h_acc, done);
        admit_tp(core, &tp, "cf_exec_accept_pred_lt")?
    };

    // 13. `exec_step_cont_direct`:
    // `⊢ C_VM_STEP_SPEC P st = C_STEP_CONT st2 ==> C_VM_EXEC_N P f st = C_VM_ACCEPT ==> C_VM_EXEC_N P (C_NAT_PRED f) st2 = C_VM_ACCEPT`
    let exec_step_cont_direct = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let prog = ty_prog(&mut a);
        let st_ty = archive_theories::chkvm::ty_vm_state(&mut a);
        let sr_ty = ty_step_res(&mut a);
        let res = ty_vmres(&mut a);
        let inn_ty = ty_pair(&mut a, res, st_ty);
        let vp = a.mk_fvar(0, prog);
        let vf = a.mk_fvar(1, nat);
        let vst = a.mk_fvar(2, st_ty);
        let vst2 = a.mk_fvar(3, st_ty);
        let vm_v = a.mk_fvar(4, nat);
        let nz = mk_nat_zero(&mut a);
        let acc = a.mk_const0(archive_theories::chkvm::C_VM_ACCEPT);
        let h_step = {
            let sp = mk_vm_step_spec(&mut a, vp, vst);
            let sc = archive_theories::chkvm::mk_step_cont(&mut a, vst2);
            a.mk_eq_typed(sr_ty, sp, sc)
        };
        let h_acc = {
            let ex = archive_theories::chkvm::mk_vm_exec_n(&mut a, vp, vf, vst);
            a.mk_eq_typed(res, ex, acc)
        };
        let goal = {
            let pf = archive_theories::nat_list::mk_nat_pred(&mut a, vf);
            let ex2 = archive_theories::chkvm::mk_vm_exec_n(&mut a, vp, pf, vst2);
            a.mk_eq_typed(res, ex2, acc)
        };

        let mut tp = TheoryProof::new(&mut a);
        let nc = ref_core(core, &mut tp, vm.nat_cases)?;
        let ex0 = ref_core(core, &mut tp, chkvm.vm_exec_zero)?;
        let exs = ref_core(core, &mut tp, chkvm.vm_exec_suc)?;
        let oof_ne = ref_core(core, &mut tp, chkvm.vm_oof_neq_accept)?;
        let scf = ref_core(core, &mut tp, vm.step_cont_fst)?;
        let scs = ref_core(core, &mut tp, vm.step_cont_st)?;
        let ex_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_VM_EXEC_N);
        let pred_c = tp.arena_mut().mk_const0(archive_theories::nat_list::C_NAT_PRED);
        let fst_c = tp.arena_mut().mk_const(C_FST, vec![b, inn_ty]);
        let snd_c = tp.arena_mut().mk_const(archive_theories::logic::C_SND, vec![b, inn_ty]);
        let snd_st = tp.arena_mut().mk_const(archive_theories::logic::C_SND, vec![res, st_ty]);
        let cond_c = tp.arena_mut().mk_const(archive_theories::logic::C_COND, vec![res]);
        let a_step = tp.assume(h_step);
        let a_acc = tp.assume(h_acc);

        let f_eq_0 = tp.arena_mut().mk_eq_typed(nat, vf, nz);
        let br0 = {
            let a_f0 = tp.assume(f_eq_0);
            let rp = tp.refl(vp);
            let rst = tp.refl(vst);
            let rw = tp.app_many_eq(ex_c, &[rp, a_f0, rst]);
            let ex0_i = tp.inst_term(ex0, vec![(0, prog, vp), (1, st_ty, vst)]);
            let oof_eq_acc = {
                let s1 = tp.trans(rw, ex0_i);
                let s1_s = tp.sym(s1);
                tp.trans(s1_s, a_acc)
            };
            let fls = tp.not_elim(l, oof_ne, oof_eq_acc);
            let g = tp.false_elim(l, fls, goal);
            tp.disch(l, f_eq_0, g)
        };

        let sm = mk_nat_suc(tp.arena_mut(), vm_v);
        let f_eq_sm = tp.arena_mut().mk_eq_typed(nat, vf, sm);
        let brs = {
            let a_fsm = tp.assume(f_eq_sm);
            let rp = tp.refl(vp);
            let rst = tp.refl(vst);
            let rw_sm = tp.app_many_eq(ex_c, &[rp, a_fsm, rst]);
            let exs_i = tp.inst_term(exs, vec![(0, prog, vp), (1, nat, vm_v), (2, st_ty, vst)]);
            let (_, _, exs_rhs) = dest_eq_res(&tp, exs_i.concl, "exs_rhs")?;
            let (p1, else_tm) = dest_app_res(&tp, exs_rhs, "exs else")?;
            let (p2, then_tm) = dest_app_res(&tp, p1, "exs then")?;
            let (_, _flag_tm) = dest_app_res(&tp, p2, "exs flag")?;
            let flag_eq_t = {
                let s1 = tp.app_eq(fst_c, a_step);
                let s2 = tp.inst_term(scf, vec![(0, st_ty, vst2)]);
                tp.trans(s1, s2)
            };
            let ct = tp.cond_true_step(l, res, then_tm, else_tm);
            let cond_red = {
                let rt = tp.refl(then_tm);
                let re = tp.refl(else_tm);
                let s1 = tp.app_many_eq(cond_c, &[flag_eq_t, rt, re]);
                tp.trans(s1, ct)
            };
            let st2_eq = {
                let s1 = tp.app_eq(snd_c, a_step);
                let s2 = tp.app_eq(snd_st, s1);
                let s3 = tp.inst_term(scs, vec![(0, st_ty, vst2)]);
                tp.trans(s2, s3)
            };
            let rm = tp.refl(vm_v);
            let then_red = tp.app_many_eq(ex_c, &[rp, rm, st2_eq]);
            let ex_m_eq_acc = {
                let chain = tp.trans_chain(&[rw_sm, exs_i, cond_red, then_red]);
                let ch_s = tp.sym(chain);
                tp.trans(ch_s, a_acc)
            };
            let p_eq = {
                let p1 = tp.app_eq(pred_c, a_fsm);
                let ps = crate::proof_helpers::nat_pred_suc_step(&mut tp, nl, vm_v);
                tp.trans(p1, ps)
            };
            let rst2 = tp.refl(vst2);
            let pf_rw = tp.app_many_eq(ex_c, &[rp, p_eq, rst2]);
            let g = tp.trans(pf_rw, ex_m_eq_acc);
            let d = tp.disch(l, f_eq_sm, g);
            tp.forall_intro(l, 4, nat, d)
        };
        let nc_i = tp.inst_term(nc, vec![(0, nat, vf), (1, b, goal)]);
        let done = tp.mp_many(l, nc_i, &[br0, brs]);
        let _ = tp.disch_many(l, &[h_step, h_acc], done);
        admit_tp(core, &tp, "cf_exec_step_cont_direct")?
    };

    // 14. `exec_step_halt_nonaccept`:
    // `⊢ C_VM_STEP_SPEC P st = C_STEP_HALT r ==> ~(r = C_VM_ACCEPT) ==> C_VM_EXEC_N P f st = C_VM_ACCEPT ==> g`
    let exec_step_halt_nonaccept = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let prog = ty_prog(&mut a);
        let st_ty = archive_theories::chkvm::ty_vm_state(&mut a);
        let sr_ty = ty_step_res(&mut a);
        let res = ty_vmres(&mut a);
        let inn_ty = ty_pair(&mut a, res, st_ty);
        let vp = a.mk_fvar(0, prog);
        let vf = a.mk_fvar(1, nat);
        let vst = a.mk_fvar(2, st_ty);
        let vr = a.mk_fvar(3, res);
        let vg = a.mk_fvar(4, b);
        let vm_v = a.mk_fvar(5, nat);
        let nz = mk_nat_zero(&mut a);
        let acc = a.mk_const0(archive_theories::chkvm::C_VM_ACCEPT);
        let h_step = {
            let sp = mk_vm_step_spec(&mut a, vp, vst);
            let sh = mk_step_halt(&mut a, vr);
            a.mk_eq_typed(sr_ty, sp, sh)
        };
        let h_neq = {
            let eq = a.mk_eq_typed(res, vr, acc);
            mk_c_not(&mut a, eq)
        };
        let h_acc = {
            let ex = archive_theories::chkvm::mk_vm_exec_n(&mut a, vp, vf, vst);
            a.mk_eq_typed(res, ex, acc)
        };

        let mut tp = TheoryProof::new(&mut a);
        let nc = ref_core(core, &mut tp, vm.nat_cases)?;
        let ex0 = ref_core(core, &mut tp, chkvm.vm_exec_zero)?;
        let exs = ref_core(core, &mut tp, chkvm.vm_exec_suc)?;
        let oof_ne = ref_core(core, &mut tp, chkvm.vm_oof_neq_accept)?;
        let shf = ref_core(core, &mut tp, vm.step_halt_fst)?;
        let shr = ref_core(core, &mut tp, vm.step_halt_res)?;
        let ex_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_VM_EXEC_N);
        let fst_c = tp.arena_mut().mk_const(C_FST, vec![b, inn_ty]);
        let snd_c = tp.arena_mut().mk_const(archive_theories::logic::C_SND, vec![b, inn_ty]);
        let fst_r = tp.arena_mut().mk_const(C_FST, vec![res, st_ty]);
        let cond_c = tp.arena_mut().mk_const(archive_theories::logic::C_COND, vec![res]);
        let a_step = tp.assume(h_step);
        let a_neq = tp.assume(h_neq);
        let a_acc = tp.assume(h_acc);

        let f_eq_0 = tp.arena_mut().mk_eq_typed(nat, vf, nz);
        let br0 = {
            let a_f0 = tp.assume(f_eq_0);
            let rp = tp.refl(vp);
            let rst = tp.refl(vst);
            let rw = tp.app_many_eq(ex_c, &[rp, a_f0, rst]);
            let ex0_i = tp.inst_term(ex0, vec![(0, prog, vp), (1, st_ty, vst)]);
            let oof_eq = {
                let s1 = tp.trans(rw, ex0_i);
                let s1_s = tp.sym(s1);
                tp.trans(s1_s, a_acc)
            };
            let fls = tp.not_elim(l, oof_ne, oof_eq);
            let g = tp.false_elim(l, fls, vg);
            tp.disch(l, f_eq_0, g)
        };

        let sm = mk_nat_suc(tp.arena_mut(), vm_v);
        let f_eq_sm = tp.arena_mut().mk_eq_typed(nat, vf, sm);
        let brs = {
            let a_fsm = tp.assume(f_eq_sm);
            let rp = tp.refl(vp);
            let rst = tp.refl(vst);
            let rw_sm = tp.app_many_eq(ex_c, &[rp, a_fsm, rst]);
            let exs_i = tp.inst_term(exs, vec![(0, prog, vp), (1, nat, vm_v), (2, st_ty, vst)]);
            let (_, _, exs_rhs) = dest_eq_res(&tp, exs_i.concl, "halt exs_rhs")?;
            let (p1, else_tm) = dest_app_res(&tp, exs_rhs, "halt else")?;
            let (_, then_tm) = dest_app_res(&tp, p1, "halt then")?;
            let flag_eq_f = {
                let s1 = tp.app_eq(fst_c, a_step);
                let s2 = tp.inst_term(shf, vec![(0, res, vr)]);
                tp.trans(s1, s2)
            };
            let cf = tp.cond_false_step(l, res, then_tm, else_tm);
            let cond_red = {
                let rt = tp.refl(then_tm);
                let re = tp.refl(else_tm);
                let s1 = tp.app_many_eq(cond_c, &[flag_eq_f, rt, re]);
                tp.trans(s1, cf)
            };
            let r_red = {
                let s1 = tp.app_eq(snd_c, a_step);
                let s2 = tp.app_eq(fst_r, s1);
                let s3 = tp.inst_term(shr, vec![(0, res, vr)]);
                tp.trans(s2, s3)
            };
            let r_eq_acc = {
                let ch = tp.trans_chain(&[rw_sm, exs_i, cond_red, r_red]);
                let ch_s = tp.sym(ch);
                tp.trans(ch_s, a_acc)
            };
            let fls = tp.not_elim(l, a_neq, r_eq_acc);
            let g = tp.false_elim(l, fls, vg);
            let d = tp.disch(l, f_eq_sm, g);
            tp.forall_intro(l, 5, nat, d)
        };
        let nc_i = tp.inst_term(nc, vec![(0, nat, vf), (1, b, vg)]);
        let done = tp.mp_many(l, nc_i, &[br0, brs]);
        let _ = tp.disch_many(l, &[h_step, h_neq, h_acc], done);
        admit_tp(core, &tp, "cf_exec_step_halt_nonaccept")?
    };

    // 15. `exec_step_jz_split`:
    // `⊢ C_VM_STEP_SPEC P (regs, (pc, (mem, ro))) = C_STEP_CONT (regs, (COND cond pct pcf, (mem, ro)))
    //    ==> C_VM_EXEC_N P f (regs, (pc, (mem, ro))) = C_VM_ACCEPT
    //    ==> (cond ==> C_VM_EXEC_N P (C_NAT_PRED f) (regs, (pct, (mem, ro))) = C_VM_ACCEPT ==> g)
    //    ==> (~cond ==> C_VM_EXEC_N P (C_NAT_PRED f) (regs, (pcf, (mem, ro))) = C_VM_ACCEPT ==> g)
    //    ==> g`
    let exec_step_jz_split = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let bv = ty_bv64(&mut a);
        let byte = ty_byte(&mut a);
        let prog = ty_prog(&mut a);
        let st_ty = archive_theories::chkvm::ty_vm_state(&mut a);
        let sr_ty = ty_step_res(&mut a);
        let res = ty_vmres(&mut a);
        let regs_ty = a.ty_fun(nat, bv);
        let mem_ty = a.ty_fun(nat, byte);
        let mem_ro_ty = ty_pair(&mut a, mem_ty, nat);
        let pc_rest_ty = ty_pair(&mut a, nat, mem_ro_ty);

        let vp = a.mk_fvar(0, prog);
        let vf = a.mk_fvar(1, nat);
        let vregs = a.mk_fvar(2, regs_ty);
        let vpc = a.mk_fvar(3, nat);
        let vpct = a.mk_fvar(4, nat);
        let vpcf = a.mk_fvar(5, nat);
        let vmem = a.mk_fvar(6, mem_ty);
        let vro = a.mk_fvar(7, nat);
        let vcond = a.mk_fvar(8, b);
        let vg = a.mk_fvar(9, b);

        let acc = a.mk_const0(archive_theories::chkvm::C_VM_ACCEPT);
        let st = mk_vm_state(&mut a, vregs, vpc, vmem, vro);
        let npc = archive_theories::logic::mk_c_cond(&mut a, nat, vcond, vpct, vpcf);
        let st_n = mk_vm_state(&mut a, vregs, npc, vmem, vro);
        let st_t = mk_vm_state(&mut a, vregs, vpct, vmem, vro);
        let st_f = mk_vm_state(&mut a, vregs, vpcf, vmem, vro);
        let pf = archive_theories::nat_list::mk_nat_pred(&mut a, vf);
        let h_step = {
            let sp = mk_vm_step_spec(&mut a, vp, st);
            let sc = archive_theories::chkvm::mk_step_cont(&mut a, st_n);
            a.mk_eq_typed(sr_ty, sp, sc)
        };
        let h_acc = {
            let ex = archive_theories::chkvm::mk_vm_exec_n(&mut a, vp, vf, st);
            a.mk_eq_typed(res, ex, acc)
        };
        let acc_t = {
            let ex = archive_theories::chkvm::mk_vm_exec_n(&mut a, vp, pf, st_t);
            a.mk_eq_typed(res, ex, acc)
        };
        let acc_f = {
            let ex = archive_theories::chkvm::mk_vm_exec_n(&mut a, vp, pf, st_f);
            a.mk_eq_typed(res, ex, acc)
        };
        let ncond = mk_c_not(&mut a, vcond);
        let h_t = {
            let i2 = mk_c_imp(&mut a, acc_t, vg);
            mk_c_imp(&mut a, vcond, i2)
        };
        let h_f = {
            let i2 = mk_c_imp(&mut a, acc_f, vg);
            mk_c_imp(&mut a, ncond, i2)
        };

        let mut tp = TheoryProof::new(&mut a);
        let scd = ref_core(core, &mut tp, exec_step_cont_direct)?;
        let ex_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_VM_EXEC_N);
        let pair_pr = tp.arena_mut().mk_const(archive_theories::logic::C_PAIR, vec![nat, mem_ro_ty]);
        let pair_st = tp.arena_mut().mk_const(archive_theories::logic::C_PAIR, vec![regs_ty, pc_rest_ty]);
        let a_step = tp.assume(h_step);
        let a_acc = tp.assume(h_acc);
        let a_ht = tp.assume(h_t);
        let a_hf = tp.assume(h_f);

        let scd_i = tp.inst_term(
            scd,
            vec![(0, prog, vp), (1, nat, vf), (2, st_ty, st), (3, st_ty, st_n)],
        );
        let ex_n_acc = tp.mp_many(l, scd_i, &[a_step, a_acc]);
        let mem_ro = mk_pair(tp.arena_mut(), mem_ty, nat, vmem, vro);
        let rp = tp.refl(vp);
        let rpf = tp.refl(pf);
        let rr = tp.refl(vregs);
        let rmr = tp.refl(mem_ro);

        let br_t = {
            let a_c = tp.assume(vcond);
            let ct = cond_if_true(&mut tp, l, nat, vcond, vpct, vpcf, a_c);
            let pr_eq = tp.app2_eq(pair_pr, ct, rmr);
            let st_eq = tp.app2_eq(pair_st, rr, pr_eq);
            let ex_eq = tp.app_many_eq(ex_c, &[rp, rpf, st_eq]);
            let ex_eq_s = tp.sym(ex_eq);
            let ex_t = tp.trans(ex_eq_s, ex_n_acc);
            let g = tp.mp_many(l, a_ht, &[a_c, ex_t]);
            tp.disch(l, vcond, g)
        };
        let br_f = {
            let a_nc = tp.assume(ncond);
            let cf = cond_if_false(&mut tp, l, nat, vcond, vpct, vpcf, a_nc);
            let pr_eq = tp.app2_eq(pair_pr, cf, rmr);
            let st_eq = tp.app2_eq(pair_st, rr, pr_eq);
            let ex_eq = tp.app_many_eq(ex_c, &[rp, rpf, st_eq]);
            let ex_eq_s = tp.sym(ex_eq);
            let ex_f = tp.trans(ex_eq_s, ex_n_acc);
            let g = tp.mp_many(l, a_hf, &[a_nc, ex_f]);
            tp.disch(l, ncond, g)
        };
        let done = cases_on_prop(&mut tp, l, vcond, br_t, br_f);
        let _ = tp.disch_many(l, &[h_step, h_acc, h_t, h_f], done);
        admit_tp(core, &tp, "cf_exec_step_jz_split")?
    };

    // 16. `exec_step_jz_guard_nonaccept`:
    // `⊢ C_VM_STEP_SPEC P (regs, (pc, (mem, ro))) = C_STEP_CONT (regs, (COND cond pct pcf, (mem, ro)))
    //    ==> C_VM_STEP_SPEC P (regs, (pct, (mem, ro))) = C_STEP_HALT r
    //    ==> ~(r = C_VM_ACCEPT)
    //    ==> C_VM_EXEC_N P f (regs, (pc, (mem, ro))) = C_VM_ACCEPT
    //    ==> (~cond /\ C_VM_EXEC_N P (C_NAT_PRED f) (regs, (pcf, (mem, ro))) = C_VM_ACCEPT)`
    let exec_step_jz_guard_nonaccept = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let bv = ty_bv64(&mut a);
        let byte = ty_byte(&mut a);
        let prog = ty_prog(&mut a);
        let st_ty = archive_theories::chkvm::ty_vm_state(&mut a);
        let sr_ty = ty_step_res(&mut a);
        let res = ty_vmres(&mut a);
        let regs_ty = a.ty_fun(nat, bv);
        let mem_ty = a.ty_fun(nat, byte);

        let vp = a.mk_fvar(0, prog);
        let vf = a.mk_fvar(1, nat);
        let vregs = a.mk_fvar(2, regs_ty);
        let vpc = a.mk_fvar(3, nat);
        let vpct = a.mk_fvar(4, nat);
        let vpcf = a.mk_fvar(5, nat);
        let vmem = a.mk_fvar(6, mem_ty);
        let vro = a.mk_fvar(7, nat);
        let vcond = a.mk_fvar(8, b);
        let vr = a.mk_fvar(9, res);

        let acc = a.mk_const0(archive_theories::chkvm::C_VM_ACCEPT);
        let st = mk_vm_state(&mut a, vregs, vpc, vmem, vro);
        let npc = archive_theories::logic::mk_c_cond(&mut a, nat, vcond, vpct, vpcf);
        let st_n = mk_vm_state(&mut a, vregs, npc, vmem, vro);
        let st_t = mk_vm_state(&mut a, vregs, vpct, vmem, vro);
        let st_f = mk_vm_state(&mut a, vregs, vpcf, vmem, vro);
        let pf = archive_theories::nat_list::mk_nat_pred(&mut a, vf);
        let h_step = {
            let sp = mk_vm_step_spec(&mut a, vp, st);
            let sc = archive_theories::chkvm::mk_step_cont(&mut a, st_n);
            a.mk_eq_typed(sr_ty, sp, sc)
        };
        let h_sink = {
            let sp = mk_vm_step_spec(&mut a, vp, st_t);
            let sh = mk_step_halt(&mut a, vr);
            a.mk_eq_typed(sr_ty, sp, sh)
        };
        let h_neq = {
            let eq = a.mk_eq_typed(res, vr, acc);
            mk_c_not(&mut a, eq)
        };
        let h_acc = {
            let ex = archive_theories::chkvm::mk_vm_exec_n(&mut a, vp, vf, st);
            a.mk_eq_typed(res, ex, acc)
        };
        let ncond = mk_c_not(&mut a, vcond);
        let acc_t = {
            let ex = archive_theories::chkvm::mk_vm_exec_n(&mut a, vp, pf, st_t);
            a.mk_eq_typed(res, ex, acc)
        };
        let acc_f = {
            let ex = archive_theories::chkvm::mk_vm_exec_n(&mut a, vp, pf, st_f);
            a.mk_eq_typed(res, ex, acc)
        };
        let goal = mk_c_and(&mut a, ncond, acc_f);

        let mut tp = TheoryProof::new(&mut a);
        let sp_th = ref_core(core, &mut tp, exec_step_jz_split)?;
        let hlt_th = ref_core(core, &mut tp, exec_step_halt_nonaccept)?;
        let a_step = tp.assume(h_step);
        let a_sink = tp.assume(h_sink);
        let a_neq = tp.assume(h_neq);
        let a_acc = tp.assume(h_acc);

        let br_t = {
            let a_t = tp.assume(acc_t);
            let h_i = tp.inst_term(
                hlt_th,
                vec![
                    (0, prog, vp),
                    (1, nat, pf),
                    (2, st_ty, st_t),
                    (3, res, vr),
                    (4, b, goal),
                ],
            );
            let g = tp.mp_many(l, h_i, &[a_sink, a_neq, a_t]);
            tp.disch_many(l, &[vcond, acc_t], g)
        };
        let br_f = {
            let a_nc = tp.assume(ncond);
            let a_f = tp.assume(acc_f);
            let g = tp.conj(l, a_nc, a_f);
            tp.disch_many(l, &[ncond, acc_f], g)
        };
        let sp_i = tp.inst_term(
            sp_th,
            vec![
                (0, prog, vp),
                (1, nat, vf),
                (2, regs_ty, vregs),
                (3, nat, vpc),
                (4, nat, vpct),
                (5, nat, vpcf),
                (6, mem_ty, vmem),
                (7, nat, vro),
                (8, b, vcond),
                (9, b, goal),
            ],
        );
        let done = tp.mp_many(l, sp_i, &[a_step, a_acc, br_t, br_f]);
        let _ = tp.disch_many(l, &[h_step, h_sink, h_neq, h_acc], done);
        admit_tp(core, &tp, "cf_exec_step_jz_guard_nonaccept")?
    };

    // 17. `bv64_cond01_nz`:
    // `⊢ ~(C_NAT_OF_BV64 (C_BV64_OF_NAT (COND p (SUC ZERO) ZERO)) = ZERO) ==> p`
    let bv64_cond01_nz = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let vp = a.mk_fvar(0, b);
        let nz = mk_nat_zero(&mut a);
        let n1 = mk_nat_suc(&mut a, nz);
        let cond_tm = archive_theories::logic::mk_c_cond(&mut a, nat, vp, n1, nz);
        let bv_tm = mk_bv64_of_nat(&mut a, cond_tm);
        let n_tm = mk_nat_of_bv64(&mut a, bv_tm);
        let eq0 = a.mk_eq_typed(nat, n_tm, nz);
        let hyp = mk_c_not(&mut a, eq0);

        let mut tp = TheoryProof::new(&mut a);
        let rep_lt = ref_core(core, &mut tp, vm.bv64_rep_of_nat_lt)?;
        let p64_eq = ref_core(core, &mut tp, num.pow2_64_eq_num)?;
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let bv_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_BV64_OF_NAT);
        let rep_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_REP_BV64);
        let a_h = tp.assume(hyp);

        let br_t = {
            let a_p = tp.assume(vp);
            tp.disch(l, vp, a_p)
        };
        let np = mk_c_not(tp.arena_mut(), vp);
        let br_f = {
            let a_np = tp.assume(np);
            let cf = cond_if_false(&mut tp, l, nat, vp, n1, nz, a_np);
            let s1 = tp.app_eq(bv_c, cf);
            let s2 = tp.app_eq(rep_c, s1);
            let z_lt_p64 = {
                let bv_ty = ty_bv64(tp.arena_mut());
                let z_bv = mk_bv64_of_nat(tp.arena_mut(), nz);
                let z_rep_tm = mk_nat_of_bv64(tp.arena_mut(), z_bv);
                let blt_r = ref_core(core, &mut tp, vm.bv64_rep_lt)?;
                let b_lt = tp.inst_term(blt_r, vec![(0, bv_ty, z_bv)]);
                let p64 = tp
                    .arena_mut()
                    .mk_const0(archive_theories::prov_holw_v2::C_POW2_64);
                let z_lt_p64_tm = mk_nat_lt(tp.arena_mut(), nz, p64);
                let nc = ref_core(core, &mut tp, vm.nat_cases)?;
                let nlt0 = ref_core(core, &mut tp, prov.nat_not_lt_zero)?;
                let lsi = ref_core(core, &mut tp, prov.nat_lt_suc_iff)?;
                let lz = ref_core(core, &mut tp, prov.nat_le_zero)?;
                let p64_eq_0 = tp.arena_mut().mk_eq_typed(nat, p64, nz);
                let c0 = {
                    let a0 = tp.assume(p64_eq_0);
                    let rx = tp.refl(z_rep_tm);
                    let rw = tp.app2_eq(lt_c, rx, a0);
                    let x_lt_0 = tp.eq_mp(rw, b_lt);
                    let nlt0_i = tp.inst_term(nlt0, vec![(0, nat, z_rep_tm)]);
                    let fls = tp.not_elim(l, nlt0_i, x_lt_0);
                    let g = tp.false_elim(l, fls, z_lt_p64_tm);
                    tp.disch(l, p64_eq_0, g)
                };
                let vk = tp.arena_mut().mk_fvar(9, nat);
                let sk = mk_nat_suc(tp.arena_mut(), vk);
                let p64_eq_sk = tp.arena_mut().mk_eq_typed(nat, p64, sk);
                let cs = {
                    let ask = tp.assume(p64_eq_sk);
                    let lsi_i = tp.inst_term(lsi, vec![(0, nat, nz), (1, nat, vk)]);
                    let lz_i = tp.inst_term(lz, vec![(0, nat, vk)]);
                    let z_lt_sk = tp.eq_mp_rev(lsi_i, lz_i);
                    let rz = tp.refl(nz);
                    let rw = tp.app2_eq(lt_c, rz, ask);
                    let g = tp.eq_mp_rev(rw, z_lt_sk);
                    let d = tp.disch(l, p64_eq_sk, g);
                    tp.forall_intro(l, 9, nat, d)
                };
                let nc_i = tp.inst_term(nc, vec![(0, nat, p64), (1, b, z_lt_p64_tm)]);
                let _ = p64_eq;
                tp.mp_many(l, nc_i, &[c0, cs])
            };
            let z_rep = {
                let i = tp.inst_term(rep_lt, vec![(0, nat, nz)]);
                tp.mp(l, i, z_lt_p64)
            };
            let n_eq_0 = tp.trans(s2, z_rep);
            let fls = tp.not_elim(l, a_h, n_eq_0);
            let g = tp.false_elim(l, fls, vp);
            tp.disch(l, np, g)
        };
        let done = cases_on_prop(&mut tp, l, vp, br_t, br_f);
        let _ = tp.disch(l, hyp, done);
        admit_tp(core, &tp, "cf_bv64_cond01_nz")?
    };

    // 18. `bv64_sub1_suc`:
    // `⊢ m < C_POW2_64 ==> C_NAT_OF_BV64 (C_BV64_OF_NAT ((SUC m + C_POW2_64) - SUC ZERO)) = m`
    let bv64_sub1_suc = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let vm_var = a.mk_fvar(0, nat);
        let p64 = a.mk_const0(archive_theories::prov_holw_v2::C_POW2_64);
        let nz = mk_nat_zero(&mut a);
        let n1 = mk_nat_suc(&mut a, nz);
        let sm = mk_nat_suc(&mut a, vm_var);
        let h_lt = mk_nat_lt(&mut a, vm_var, p64);

        let mut tp = TheoryProof::new(&mut a);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let sub_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_NAT_SUB);
        let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
        let mod_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_NAT_MOD);
        let bv_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_BV64_OF_NAT);
        let rep_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_REP_BV64);
        let as_r = ref_core(core, &mut tp, prov.nat_add_suc)?;
        let ss_r = ref_core(core, &mut tp, prov.nat_sub_suc)?;
        let sz_r = ref_core(core, &mut tp, prov.nat_sub_zero)?;
        let azr_r = ref_core(core, &mut tp, prov.nat_add_zero_r)?;
        let ms_r = ref_core(core, &mut tp, prov.nat_mul_suc)?;
        let mz_r = ref_core(core, &mut tp, prov.nat_mul_zero)?;
        let rep_mod = ref_core(core, &mut tp, vm.bv64_rep_of_nat)?;
        let mam = ref_core(core, &mut tp, vm.nat_mod_add_mul)?;
        let mid = ref_core(core, &mut tp, prov.nat_mod_id)?;
        let lt_ne = ref_core(core, &mut tp, prov.nat_lt_not_eq)?;
        let pred_c = tp.arena_mut().mk_const0(archive_theories::nat_list::C_NAT_PRED);
        let a_lt = tp.assume(h_lt);

        // Step 1: `SUC m + p64 = SUC (m + p64)`
        let s1 = tp.inst_term(as_r, vec![(0, nat, vm_var), (1, nat, p64)]);
        let mp64 = mk_nat_add(tp.arena_mut(), vm_var, p64);
        let smp64 = mk_nat_suc(tp.arena_mut(), mp64);
        // Step 2: `(SUC m + p64) - SUC ZERO = SUC (m + p64) - SUC ZERO = PRED (SUC (m + p64) - ZERO) = PRED (SUC (m + p64)) = m + p64`
        let sub_eq = {
            let rn1 = tp.refl(n1);
            let d1 = tp.app2_eq(sub_c, s1, rn1);
            let d2 = tp.inst_term(ss_r, vec![(0, nat, smp64), (1, nat, nz)]);
            let d3 = tp.inst_term(sz_r, vec![(0, nat, smp64)]);
            let d3p = tp.app_eq(pred_c, d3);
            let d4 = crate::proof_helpers::nat_pred_suc_step(&mut tp, nl, mp64);
            tp.trans_chain(&[d1, d2, d3p, d4])
        };
        // Step 3: `C_NAT_OF_BV64 (C_BV64_OF_NAT ((SUC m + p64) - SUC ZERO)) = (m + p64) % p64`
        let bv_eq = {
            let b1 = tp.app_eq(bv_c, sub_eq);
            let b2 = tp.app_eq(rep_c, b1);
            let b3 = tp.inst_term(rep_mod, vec![(0, nat, mp64)]);
            tp.trans(b2, b3)
        };
        // Step 4: `p64 = p64 * SUC ZERO`, so `(m + p64) % p64 = (m + p64 * SUC ZERO) % p64 = m % p64 = m`
        let mc_r = ref_core(core, &mut tp, num.mul_comm)?;
        let one_mul = {
            let m0 = tp.inst_term(mc_r, vec![(0, nat, p64), (1, nat, n1)]);
            let m1 = tp.inst_term(ms_r, vec![(0, nat, nz), (1, nat, p64)]);
            let m2 = tp.inst_term(mz_r, vec![(0, nat, p64)]);
            let rp = tp.refl(p64);
            let m3 = tp.app2_eq(add_c, rp, m2);
            let m4 = tp.inst_term(azr_r, vec![(0, nat, p64)]);
            tp.trans_chain(&[m0, m1, m3, m4])
        };
        let mod_eq1 = {
            let rm = tp.refl(vm_var);
            let om_s = tp.sym(one_mul);
            let a1 = tp.app2_eq(add_c, rm, om_s);
            let rp = tp.refl(p64);
            tp.app2_eq(mod_c, a1, rp)
        };
        // `~(p64 = 0)` from `m < p64` (if `p64 = 0`, `m < 0`, contradiction!)
        let p64_ne0 = {
            let eq0 = tp.arena_mut().mk_eq_typed(nat, p64, nz);
            let a0 = tp.assume(eq0);
            let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
            let rm = tp.refl(vm_var);
            let rw = tp.app2_eq(lt_c, rm, a0);
            let m_lt_0 = tp.eq_mp(rw, a_lt);
            let nlt0 = ref_core(core, &mut tp, prov.nat_not_lt_zero)?;
            let nlt0_i = tp.inst_term(nlt0, vec![(0, nat, vm_var)]);
            let fls = tp.not_elim(l, nlt0_i, m_lt_0);
            let _ = lt_ne;
            tp.not_intro(l, eq0, fls)
        };
        let mam_i = {
            let i = tp.inst_term(mam, vec![(0, nat, vm_var), (1, nat, p64), (2, nat, n1)]);
            tp.mp(l, i, p64_ne0)
        };
        let mid_i = {
            let i = tp.inst_term(mid, vec![(0, nat, vm_var), (1, nat, p64)]);
            tp.mp(l, i, a_lt)
        };
        let full = tp.trans_chain(&[bv_eq, mod_eq1, mam_i, mid_i]);
        let _ = tp.disch(l, h_lt, full);
        let _ = (sm, mul_c);
        admit_tp(core, &tp, "cf_bv64_sub1_suc")?
    };

    Ok(CfHoareTheorems {
        nib_to_nat_lt16,
        nib_to_nat_inj,
        byte_to_nat_lt256,
        byte_to_nat_inj,
        mem_load8_lt256,
        mem_load32_lt_p32,
        mem_load8_eq_byte,
        mem_load32_eq_bytes,
        mem_load64_eq_u32_pair,
        list_nth_fst_true,
        bytes_eq_of_snd_nth,
        nat_lt_add_r,
        exec_accept_pred_lt,
        exec_step_cont_direct,
        exec_step_halt_nonaccept,
        exec_step_jz_guard_nonaccept,
        exec_step_jz_split,
        bv64_cond01_nz,
        bv64_sub1_suc,
    })
}

/// Proves `⊢ C_CF_SAFE P (num pc_sink) (λ_ _ _. TRUE) goal` for any `HALT 0` (`Reject`)
/// or `HALT 2` (`Fallback`) sink PC!
#[allow(clippy::too_many_arguments)]
pub fn prove_safe_nonaccept_sink(
    core: &mut Core,
    chkvm: &ChkVmV2Theorems,
    num: &CfNumTheorems,
    vm: &CfVmTheorems,
    steps: &CfStepTheorems,
    prog_code: &[u8],
    pc_sink: usize,
    is_fallback: bool,
    goal_builder: impl FnOnce(&mut TheoryArena) -> TermId,
    label: &str,
) -> Result<Hash, String> {
    let prov = &chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let mut a = TheoryArena::new();
    register_cf_vm_sigs(&mut a);
    let b = a.ty_bool();
    let nat = ty_nat(&mut a);
    let bv = ty_bv64(&mut a);
    let byte = ty_byte(&mut a);
    let prog_ty = ty_prog(&mut a);
    let res_ty = ty_vmres(&mut a);
    let inv_ty = ty_cf_inv(&mut a);
    let regs_ty = a.ty_fun(nat, bv);
    let mem_ty = a.ty_fun(nat, byte);

    let prog = ProgTreeNode::build(&mut a, prog_code)?;
    let goal = goal_builder(&mut a);
    let vregs = a.mk_fvar(30, regs_ty);
    let vmem = a.mk_fvar(31, mem_ty);
    let vro = a.mk_fvar(32, nat);
    let ct = mk_c_true(&mut a);
    let inv_t = mk_lam_many(&mut a, &[(30, regs_ty), (31, mem_ty), (32, nat)], ct);
    let pc_tm = mk_cf_num(&mut a, pc_sink as u64);
    let res_c = a.mk_const0(if is_fallback {
        C_VM_FALLBACK
    } else {
        C_VM_REJECT
    });

    let mut tp = TheoryProof::new(&mut a);
    let mut len_cache = HashMap::new();
    let shn = ref_core(core, &mut tp, vm.safe_halt_nonaccept)?;
    let neq = ref_core(
        core,
        &mut tp,
        if is_fallback {
            chkvm.vm_fallback_neq_accept
        } else {
            chkvm.vm_reject_neq_accept
        },
    )?;
    let step_eq = prove_vm_step_at_pc(
        core,
        &mut tp,
        chkvm,
        num,
        steps,
        &prog,
        &mut len_cache,
        pc_sink,
        vregs,
        vmem,
        vro,
        &[],
    )?;
    let inv_app = mk_app3(tp.arena_mut(), inv_t, vregs, vmem, vro);
    let h_step = {
        let imp = tp.disch(l, inv_app, step_eq);
        tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], imp)
    };
    let shn_i = tp.inst_term(
        shn,
        vec![
            (0, prog_ty, prog.term()),
            (1, nat, pc_tm),
            (2, inv_ty, inv_t),
            (3, b, goal),
            (4, res_ty, res_c),
        ],
    );
    let _ = tp.mp_many(l, shn_i, &[h_step, neq]);
    let _ = (
        mk_bv64_of_nat,
        mk_nat_of_bv64,
        mk_step_halt,
        mk_vm_step_spec,
        ty_step_res,
        mk_byte_lit,
        mk_nib_const,
        mk_c_and,
        mk_c_not,
        mk_forall_many,
        mk_pair,
        prove_cf_add,
        prove_cf_byte_to_nat,
        mk_cf_safe,
        mk_vm_state,
        cond_if_false,
        cond_if_true,
    );
    admit_tp(core, &tp, label)
}

// ============================================================================
// Reusable High-Level `CheckerForgeBundle` & Compositional Synthesis Combinators
// ============================================================================

/// Complete `0x07` theorem bundle admitted once per `Core` for compositional
/// checker synthesis (`K_1`, `K_2`, `K_wasm_eval`, `K_policy`, and tests).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckerForgeBundle {
    pub chkvm: ChkVmV2Theorems,
    pub num: CfNumTheorems,
    pub vm: CfVmTheorems,
    pub steps: CfStepTheorems,
    pub hoare: CfHoareTheorems,
}

impl CheckerForgeBundle {
    /// Admits `prov_holw_v2` + `chkvm` and all `checker-forge` theorem layers in `core`.
    pub fn admit(core: &mut Core) -> Result<Self, String> {
        let chkvm = archive_theories::chkvm::admit_chkvm_v2(core)
            .map_err(|e| format!("admit_chkvm_v2: {e}"))?;
        Self::from_chkvm(core, chkvm)
    }

    /// Admits all `checker-forge` theorem layers atop an already-admitted `ChkVmV2Theorems`.
    pub fn from_chkvm(core: &mut Core, chkvm: ChkVmV2Theorems) -> Result<Self, String> {
        let num = crate::num_lemmas::admit_cf_num_theorems(core, &chkvm.prov_holw)?;
        let vm = crate::vm_lemmas::admit_cf_vm_theorems(core, &chkvm, &num)?;
        let steps = crate::step_synth::admit_cf_step_theorems(core, &chkvm, &num, &vm)?;
        let hoare = admit_cf_hoare_theorems(core, &chkvm, &num, &vm)?;
        Ok(Self {
            chkvm,
            num,
            vm,
            steps,
            hoare,
        })
    }
}

/// Builds a concrete HOL-W `List<Byte>` literal (`CONS b0 (CONS b1 ... NIL)`).
pub fn mk_bytes_lit(a: &mut HolArena, bs: &[u8]) -> TermId {
    let byte = ty_byte(a);
    let mut acc = mk_nil(a, byte);
    for &b in bs.iter().rev() {
        let bl = mk_byte_lit(a, b);
        acc = mk_cons(a, byte, bl, acc);
    }
    acc
}

/// Proves `⊢ C_LIST_LEN (mk_bytes_lit bs) = num(bs.len())`.
pub fn prove_bytes_lit_len(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    prov: &archive_theories::prov_holw_v2::ProvHolwV2Theorems,
    num: &CfNumTheorems,
    bs: &[u8],
) -> Result<Step, String> {
    let byte = ty_byte(tp.arena_mut());
    let bytes = ty_bytes_v2(tp.arena_mut());
    let suc_c = tp.arena_mut().mk_const0(archive_theories::nat_list::C_NAT_SUC);
    let ln = {
        let r = ref_core(core, tp, prov.list_len_nil)?;
        tp.inst_type(r, vec![(0, byte)])
    };
    let lc = {
        let r = ref_core(core, tp, prov.list_len_cons)?;
        tp.inst_type(r, vec![(0, byte)])
    };

    let mut cur_list = mk_nil(tp.arena_mut(), byte);
    let mut cur_eq = ln;
    for (k, &b_val) in bs.iter().rev().enumerate() {
        let bl = mk_byte_lit(tp.arena_mut(), b_val);
        let step_c = tp.inst_term(lc, vec![(0, byte, bl), (1, bytes, cur_list)]);
        let suc_cur = tp.app_eq(suc_c, cur_eq);
        let suc_num = crate::num_lemmas::prove_cf_suc(tp, prov, num, k as u64);
        cur_eq = tp.trans_chain(&[step_c, suc_cur, suc_num]);
        cur_list = mk_cons(tp.arena_mut(), byte, bl, cur_list);
    }
    Ok(cur_eq)
}

/// Proves `⊢ SND (C_LIST_NTH (mk_bytes_lit bs) (num idx)) = byte_lit(bs[idx])`
/// for any `idx < bs.len()`.
pub fn prove_bytes_lit_nth_snd(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    prov: &archive_theories::prov_holw_v2::ProvHolwV2Theorems,
    num: &CfNumTheorems,
    bs: &[u8],
    idx: usize,
) -> Result<Step, String> {
    if idx >= bs.len() {
        return Err(format!(
            "prove_bytes_lit_nth_snd: idx {idx} >= len {}",
            bs.len()
        ));
    }
    let l = &prov.nat_list.logic;
    let b = tp.arena().ty_bool();
    let nat = ty_nat(tp.arena_mut());
    let byte = ty_byte(tp.arena_mut());
    let bytes = ty_bytes_v2(tp.arena_mut());
    let nth_c = tp.arena_mut().mk_const(C_LIST_NTH, vec![byte]);
    let snd_c = tp.arena_mut().mk_const(archive_theories::logic::C_SND, vec![b, byte]);
    let n0 = {
        let r = ref_core(core, tp, prov.list_nth_zero)?;
        tp.inst_type(r, vec![(0, byte)])
    };
    let ns = {
        let r = ref_core(core, tp, prov.list_nth_suc)?;
        tp.inst_type(r, vec![(0, byte)])
    };

    let mut tails = Vec::with_capacity(bs.len() + 1);
    let mut cur = mk_nil(tp.arena_mut(), byte);
    tails.push(cur);
    for &bv in bs.iter().rev() {
        let bl = mk_byte_lit(tp.arena_mut(), bv);
        cur = mk_cons(tp.arena_mut(), byte, bl, cur);
        tails.push(cur);
    }
    tails.reverse();

    let mut eq_chain: Vec<Step> = Vec::with_capacity(idx * 2 + 2);
    for step_i in 0..idx {
        let rem = idx - step_i;
        let bl = mk_byte_lit(tp.arena_mut(), bs[step_i]);
        let tail = tails[step_i + 1];
        let full = tails[step_i];
        let suc_eq = crate::num_lemmas::prove_cf_suc(tp, prov, num, (rem - 1) as u64);
        let suc_s = tp.sym(suc_eq);
        let rf = tp.refl(full);
        let rw = tp.app2_eq(nth_c, rf, suc_s);
        let rem_m1 = mk_cf_num(tp.arena_mut(), (rem - 1) as u64);
        let ns_i = tp.inst_term(ns, vec![(0, byte, bl), (1, bytes, tail), (2, nat, rem_m1)]);
        eq_chain.push(rw);
        eq_chain.push(ns_i);
    }
    let bl_hit = mk_byte_lit(tp.arena_mut(), bs[idx]);
    let tail_hit = tails[idx + 1];
    let n0_i = tp.inst_term(n0, vec![(0, byte, bl_hit), (1, bytes, tail_hit)]);
    eq_chain.push(n0_i);

    let nth_eq = tp.trans_chain(&eq_chain);
    let snd_eq = tp.app_eq(snd_c, nth_eq);
    let ct = mk_c_true(tp.arena_mut());
    let sp = tp.snd_pair_step(l, b, byte, ct, bl_hit);
    Ok(tp.trans(snd_eq, sp))
}

/// From `eq_load: ⊢ C_MEM_LOAD8 mem ea = num(byte_val)`, derives
/// `⊢ mem ea = byte_lit(byte_val)`.
pub fn prove_mem_load8_eq_lit(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    mem: TermId,
    ea: TermId,
    byte_val: u8,
    eq_load: Step,
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let nat = ty_nat(tp.arena_mut());
    let byte = ty_byte(tp.arena_mut());
    let mem_ty = tp.arena_mut().ty_fun(nat, byte);
    let bl = mk_byte_lit(tp.arena_mut(), byte_val);
    let btn_eq = prove_cf_byte_to_nat(tp, prov, &bundle.num, byte_val);
    let btn_s = tp.sym(btn_eq);
    let eq_btn = tp.trans(eq_load, btn_s);
    let th = ref_core(core, tp, bundle.hoare.mem_load8_eq_byte)?;
    let inst = tp.inst_term(th, vec![(0, mem_ty, mem), (1, nat, ea), (2, byte, bl)]);
    Ok(tp.mp(l, inst, eq_btn))
}

/// From `eq_load: ⊢ C_MEM_LOAD32 mem (num ea) = num(val)`, derives the 4 exact byte
/// equalities `[⊢ mem (num(ea + k)) = byte_lit(b_k); 4]`.
pub fn prove_mem_load32_eq_lits(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    mem: TermId,
    ea: u64,
    val: u32,
    eq_load: Step,
) -> Result<[Step; 4], String> {
    let prov = &bundle.chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let num = &bundle.num;
    let nat = ty_nat(tp.arena_mut());
    let byte = ty_byte(tp.arena_mut());
    let mem_ty = tp.arena_mut().ty_fun(nat, byte);
    let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
    let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
    let bs = val.to_le_bytes();
    let bls = [
        mk_byte_lit(tp.arena_mut(), bs[0]),
        mk_byte_lit(tp.arena_mut(), bs[1]),
        mk_byte_lit(tp.arena_mut(), bs[2]),
        mk_byte_lit(tp.arena_mut(), bs[3]),
    ];

    let b0_eq = prove_cf_byte_to_nat(tp, prov, num, bs[0]);
    let b1_eq = prove_cf_byte_to_nat(tp, prov, num, bs[1]);
    let b2_eq = prove_cf_byte_to_nat(tp, prov, num, bs[2]);
    let b3_eq = prove_cf_byte_to_nat(tp, prov, num, bs[3]);
    let p8_eq = ref_core(core, tp, num.pow2_8_eq_num)?;
    let p16_eq = ref_core(core, tp, num.pow2_16_eq_num)?;
    let p24_eq = ref_core(core, tp, num.pow2_24_eq_num)?;

    let m1 = {
        let s1 = tp.app2_eq(mul_c, b1_eq, p8_eq);
        let s2 = prove_cf_mul(tp, prov, num, u64::from(bs[1]), 256);
        tp.trans(s1, s2)
    };
    let s01 = {
        let s1 = tp.app2_eq(add_c, b0_eq, m1);
        let s2 = prove_cf_add(tp, prov, num, u64::from(bs[0]), u64::from(bs[1]) * 256);
        tp.trans(s1, s2)
    };
    let m2 = {
        let s1 = tp.app2_eq(mul_c, b2_eq, p16_eq);
        let s2 = prove_cf_mul(tp, prov, num, u64::from(bs[2]), 65_536);
        tp.trans(s1, s2)
    };
    let m3 = {
        let s1 = tp.app2_eq(mul_c, b3_eq, p24_eq);
        let s2 = prove_cf_mul(tp, prov, num, u64::from(bs[3]), 16_777_216);
        tp.trans(s1, s2)
    };
    let s23 = {
        let s1 = tp.app2_eq(add_c, m2, m3);
        let s2 = prove_cf_add(
            tp,
            prov,
            num,
            u64::from(bs[2]) * 65_536,
            u64::from(bs[3]) * 16_777_216,
        );
        tp.trans(s1, s2)
    };
    let sum_eq = {
        let s1 = tp.app2_eq(add_c, s01, s23);
        let lo16 = u64::from(bs[0]) + u64::from(bs[1]) * 256;
        let hi16 = u64::from(bs[2]) * 65_536 + u64::from(bs[3]) * 16_777_216;
        let s2 = prove_cf_add(tp, prov, num, lo16, hi16);
        tp.trans(s1, s2)
    };
    let sum_s = tp.sym(sum_eq);
    let eq_sum = tp.trans(eq_load, sum_s);

    let ea_tm = mk_cf_num(tp.arena_mut(), ea);
    let th = ref_core(core, tp, bundle.hoare.mem_load32_eq_bytes)?;
    let inst = tp.inst_term(
        th,
        vec![
            (0, mem_ty, mem),
            (1, nat, ea_tm),
            (2, byte, bls[0]),
            (3, byte, bls[1]),
            (4, byte, bls[2]),
            (5, byte, bls[3]),
        ],
    );
    let cj = tp.mp(l, inst, eq_sum);
    let e0 = tp.conj_l(l, cj);
    let r1 = tp.conj_r(l, cj);
    let e1_raw = tp.conj_l(l, r1);
    let r2 = tp.conj_r(l, r1);
    let e2_raw = tp.conj_l(l, r2);
    let e3_raw = tp.conj_r(l, r2);

    let norm_off = |tp: &mut TheoryProof<'_>, raw: Step, k: u32| -> Step {
        let rk = tp.refl(ea_tm);
        let uk = crate::num_lemmas::prove_cf_unary_eq_num(tp, prov, num, k);
        let s1 = tp.app2_eq(add_c, rk, uk);
        let s2 = prove_cf_add(tp, prov, num, ea, u64::from(k));
        let off_eq = tp.trans(s1, s2);
        let off_s = tp.sym(off_eq);
        let m_eq = tp.app_eq(mem, off_s);
        tp.trans(m_eq, raw)
    };
    let e1 = norm_off(tp, e1_raw, 1);
    let e2 = norm_off(tp, e2_raw, 2);
    let e3 = norm_off(tp, e3_raw, 3);
    Ok([e0, e1, e2, e3])
}

/// From `eq_load: ⊢ C_MEM_LOAD64 mem (num ea) = num(val)`, derives all 8 exact byte
/// equalities `[⊢ mem (num(ea + k)) = byte_lit(b_k); 8]`.
pub fn prove_mem_load64_eq_lits(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    mem: TermId,
    ea: u64,
    val: u64,
    eq_load: Step,
) -> Result<[Step; 8], String> {
    let prov = &bundle.chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let num = &bundle.num;
    let nat = ty_nat(tp.arena_mut());
    let byte = ty_byte(tp.arena_mut());
    let mem_ty = tp.arena_mut().ty_fun(nat, byte);
    let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
    let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
    let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
    let l32_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_MEM_LOAD32);

    let lo = (val & 0xFFFF_FFFF) as u32;
    let hi = (val >> 32) as u32;
    let lo_tm = mk_cf_num(tp.arena_mut(), u64::from(lo));
    let hi_tm = mk_cf_num(tp.arena_mut(), u64::from(hi));
    let p32_eq = ref_core(core, tp, num.pow2_32_eq_num)?;

    let lo_lt_p32 = {
        let lt_n = prove_cf_lt(tp, prov, num, u64::from(lo), 1u64 << 32)?;
        let rlo = tp.refl(lo_tm);
        let rw = tp.app2_eq(lt_c, rlo, p32_eq);
        tp.eq_mp_rev(rw, lt_n)
    };
    let sum_eq = {
        let rlo = tp.refl(lo_tm);
        let rhi = tp.refl(hi_tm);
        let m1 = tp.app2_eq(mul_c, rhi, p32_eq);
        let m2 = prove_cf_mul(tp, prov, num, u64::from(hi), 1u64 << 32);
        let hm = tp.trans(m1, m2);
        let a1 = tp.app2_eq(add_c, rlo, hm);
        let a2 = prove_cf_add(tp, prov, num, u64::from(lo), u64::from(hi) << 32);
        tp.trans(a1, a2)
    };
    let sum_s = tp.sym(sum_eq);
    let eq_pair_sum = tp.trans(eq_load, sum_s);

    let ea_tm = mk_cf_num(tp.arena_mut(), ea);
    let th = ref_core(core, tp, bundle.hoare.mem_load64_eq_u32_pair)?;
    let inst = tp.inst_term(
        th,
        vec![
            (0, mem_ty, mem),
            (1, nat, ea_tm),
            (2, nat, lo_tm),
            (3, nat, hi_tm),
        ],
    );
    let pair_cj = tp.mp_many(l, inst, &[lo_lt_p32, eq_pair_sum]);
    let lo_eq = tp.conj_l(l, pair_cj);
    let hi_eq_raw = tp.conj_r(l, pair_cj);
    let hi_eq = {
        let rea = tp.refl(ea_tm);
        let u4 = crate::num_lemmas::prove_cf_unary_eq_num(tp, prov, num, 4);
        let s1 = tp.app2_eq(add_c, rea, u4);
        let s2 = prove_cf_add(tp, prov, num, ea, 4);
        let ea4_eq = tp.trans(s1, s2);
        let ea4_s = tp.sym(ea4_eq);
        let rm = tp.refl(mem);
        let l32_rw = tp.app2_eq(l32_c, rm, ea4_s);
        tp.trans(l32_rw, hi_eq_raw)
    };

    let lo_bs = prove_mem_load32_eq_lits(core, tp, bundle, mem, ea, lo, lo_eq)?;
    let hi_bs = prove_mem_load32_eq_lits(core, tp, bundle, mem, ea + 4, hi, hi_eq)?;
    Ok([
        lo_bs[0], lo_bs[1], lo_bs[2], lo_bs[3], hi_bs[0], hi_bs[1], hi_bs[2], hi_bs[3],
    ])
}

/// Closes a `C_CF_SAFE P (num pc) Inv G` obligation directly from
/// `h_goal: ⊢ ∀regs mem ro. Inv regs mem ro ==> G` (for `HALT 1` / `Accept` PCs).
#[allow(clippy::too_many_arguments)]
pub fn prove_safe_goal_at(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    prog_tm: TermId,
    pc_tm: TermId,
    inv_tm: TermId,
    goal_tm: TermId,
    h_goal: Step,
) -> Result<Step, String> {
    let l = &bundle.chkvm.prov_holw.nat_list.logic;
    let b = tp.arena().ty_bool();
    let nat = ty_nat(tp.arena_mut());
    let prog = ty_prog(tp.arena_mut());
    let inv_ty = ty_cf_inv(tp.arena_mut());
    let sg = ref_core(core, tp, bundle.vm.safe_goal)?;
    let inst = tp.inst_term(
        sg,
        vec![
            (0, prog, prog_tm),
            (1, nat, pc_tm),
            (2, inv_ty, inv_tm),
            (3, b, goal_tm),
        ],
    );
    Ok(tp.mp(l, inst, h_goal))
}

/// Applies `vm.safe_step_cont` (or `vm.safe_lt_step_cont` when `fuel_opt` is `Some(f)`)
/// to advance backward across a single non-branching `StepCont` instruction.
#[allow(clippy::too_many_arguments)]
pub fn prove_safe_step_cont(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    prog_tm: TermId,
    fuel_opt: Option<TermId>,
    pc_tm: TermId,
    pc2_tm: TermId,
    inv_tm: TermId,
    inv2_tm: TermId,
    goal_tm: TermId,
    nr_tm: TermId,
    nm_tm: TermId,
    h_step: Step,
    h_post: Step,
    h_next: Step,
) -> Result<Step, String> {
    let l = &bundle.chkvm.prov_holw.nat_list.logic;
    let b = tp.arena().ty_bool();
    let nat = ty_nat(tp.arena_mut());
    let prog = ty_prog(tp.arena_mut());
    let inv_ty = ty_cf_inv(tp.arena_mut());
    let r_upd_ty = crate::vm_lemmas::ty_cf_reg_upd(tp.arena_mut());
    let m_upd_ty = crate::vm_lemmas::ty_cf_mem_upd(tp.arena_mut());
    if let Some(f_tm) = fuel_opt {
        let th = ref_core(core, tp, bundle.vm.safe_lt_step_cont)?;
        let inst = tp.inst_term(
            th,
            vec![
                (0, prog, prog_tm),
                (1, nat, f_tm),
                (2, nat, pc_tm),
                (3, nat, pc2_tm),
                (4, inv_ty, inv_tm),
                (5, inv_ty, inv2_tm),
                (6, b, goal_tm),
                (7, r_upd_ty, nr_tm),
                (8, m_upd_ty, nm_tm),
            ],
        );
        Ok(tp.mp_many(l, inst, &[h_step, h_post, h_next]))
    } else {
        let th = ref_core(core, tp, bundle.vm.safe_step_cont)?;
        let inst = tp.inst_term(
            th,
            vec![
                (0, prog, prog_tm),
                (1, nat, pc_tm),
                (2, nat, pc2_tm),
                (3, inv_ty, inv_tm),
                (4, inv_ty, inv2_tm),
                (5, b, goal_tm),
                (6, r_upd_ty, nr_tm),
                (7, m_upd_ty, nm_tm),
            ],
        );
        Ok(tp.mp_many(l, inst, &[h_step, h_post, h_next]))
    }
}

/// Applies `vm.safe_step_jz` (or `vm.safe_lt_step_jz` when `fuel_opt` is `Some(f)`)
/// to split across a `JZ` branch (`CheckIR::Guard`, `CheckIR::IfZero`, or `CheckIR::While`).
#[allow(clippy::too_many_arguments)]
pub fn prove_safe_step_jz(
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
                (6, inv_ty, invt_tm),
                (7, inv_ty, invf_tm),
                (8, inv_ty, cond_tm),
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
                (5, inv_ty, invt_tm),
                (6, inv_ty, invf_tm),
                (7, inv_ty, cond_tm),
                (8, b, goal_tm),
            ],
        );
        Ok(tp.mp_many(l, inst, &[h_step, h_pt, h_pf, h_st, h_sf]))
    }
}

/// Applies `vm.safe_from_ind` (strong induction on fuel) to prove `⊢ C_CF_SAFE P pc_hdr Inv G`
/// for a `CheckIR::While` loop from `h_ind: ⊢ ∀f. C_CF_SAFE_LT P f pc_hdr Inv G ==> C_CF_SAFE_AT P f pc_hdr Inv G`.
#[allow(clippy::too_many_arguments)]
pub fn prove_safe_while_ind(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    prog_tm: TermId,
    pc_hdr: TermId,
    inv_tm: TermId,
    goal_tm: TermId,
    h_ind: Step,
) -> Result<Step, String> {
    let l = &bundle.chkvm.prov_holw.nat_list.logic;
    let b = tp.arena().ty_bool();
    let nat = ty_nat(tp.arena_mut());
    let prog = ty_prog(tp.arena_mut());
    let inv_ty = ty_cf_inv(tp.arena_mut());
    let th = ref_core(core, tp, bundle.vm.safe_from_ind)?;
    let inst = tp.inst_term(
        th,
        vec![
            (0, prog, prog_tm),
            (1, nat, pc_hdr),
            (2, inv_ty, inv_tm),
            (3, b, goal_tm),
        ],
    );
    Ok(tp.mp(l, inst, h_ind))
}

/// Instantiates `chkvm.vm_run_ro_frame` (the read-only prefix preservation law `[0..ro)`
/// across arbitrary `vm_exec_state_n` steps).
pub fn prove_ro_frame_run(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    prog_tm: TermId,
    fuel_tm: TermId,
    st_tm: TermId,
) -> Result<Step, String> {
    let nat = ty_nat(tp.arena_mut());
    let prog = ty_prog(tp.arena_mut());
    let st_ty = archive_theories::chkvm::ty_vm_state(tp.arena_mut());
    let th = ref_core(core, tp, bundle.chkvm.vm_run_ro_frame)?;
    Ok(tp.inst_term(
        th,
        vec![(0, prog, prog_tm), (1, nat, fuel_tm), (2, st_ty, st_tm)],
    ))
}

/// Instantiates `chkvm.vm_run_compose` (`vm_exec_n P (f1 + f2) st = ...`) for
/// multi-phase VM composition.
pub fn prove_vm_run_compose(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    prog_tm: TermId,
    f1_tm: TermId,
    f2_tm: TermId,
    st_tm: TermId,
) -> Result<Step, String> {
    let nat = ty_nat(tp.arena_mut());
    let prog = ty_prog(tp.arena_mut());
    let st_ty = archive_theories::chkvm::ty_vm_state(tp.arena_mut());
    let th = ref_core(core, tp, bundle.chkvm.vm_run_compose)?;
    Ok(tp.inst_term(
        th,
        vec![
            (0, prog, prog_tm),
            (1, nat, f1_tm),
            (2, nat, f2_tm),
            (3, st_ty, st_tm),
        ],
    ))
}

/// Closes a complete checker soundness theorem via `vm.vm_run_spec_from_safe` +
/// `convert_to_prim_soundness_template`, admits it in `core`, and verifies it matches
/// `holw_sdk::v2::soundness_template(code)` byte-for-byte with `used_axioms <= 0x07`!
#[allow(clippy::too_many_arguments)]
pub fn close_checker_soundness(
    core: &mut Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    code: &[u8],
    prog_tm: TermId,
    init_inv_tm: TermId,
    h_safe: Step,
    h_init: Step,
    label: &str,
) -> Result<Hash, String> {
    let l = &bundle.chkvm.prov_holw.nat_list.logic;
    let bytes = ty_bytes_v2(tp.arena_mut());
    let prog = ty_prog(tp.arena_mut());
    let inv_ty = ty_cf_inv(tp.arena_mut());
    let init_inv_ty = {
        let t1 = tp.arena_mut().ty_fun(bytes, inv_ty);
        let t2 = tp.arena_mut().ty_fun(bytes, t1);
        tp.arena_mut().ty_fun(bytes, t2)
    };
    let rs = ref_core(core, tp, bundle.vm.vm_run_spec_from_safe)?;
    let inst = tp.inst_term(rs, vec![(0, prog, prog_tm), (1, init_inv_ty, init_inv_tm)]);
    let th_c = tp.mp_many(l, inst, &[h_safe, h_init]);
    let _ = crate::vm_lemmas::convert_to_prim_soundness_template(tp, l, prog_tm, th_c);
    let thm_h = admit_tp(core, tp, label)?;
    crate::step_synth::verify_soundness_template_exact(core, thm_h, code)?;
    Ok(thm_h)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::num_lemmas::admit_cf_num_theorems;
    use crate::step_synth::admit_cf_step_theorems;
    use crate::vm_lemmas::admit_cf_vm_theorems;
    use archive_theories::chkvm::admit_chkvm_v2;

    #[test]
    fn cf_hoare_byte_word_inversion_and_ext_admit_0x07() -> Result<(), String> {
        let mut core = Core::in_memory();
        let chkvm = admit_chkvm_v2(&mut core).map_err(|e| format!("admit_chkvm_v2: {e}"))?;
        let num = admit_cf_num_theorems(&mut core, &chkvm.prov_holw)?;
        let vm = admit_cf_vm_theorems(&mut core, &chkvm, &num)?;
        let steps = admit_cf_step_theorems(&mut core, &chkvm, &num, &vm)?;
        let hoare = admit_cf_hoare_theorems(&mut core, &chkvm, &num, &vm)?;

        for &h in &[
            hoare.nib_to_nat_lt16,
            hoare.nib_to_nat_inj,
            hoare.byte_to_nat_lt256,
            hoare.byte_to_nat_inj,
            hoare.mem_load8_lt256,
            hoare.mem_load32_lt_p32,
            hoare.mem_load8_eq_byte,
            hoare.mem_load32_eq_bytes,
            hoare.mem_load64_eq_u32_pair,
            hoare.list_nth_fst_true,
            hoare.bytes_eq_of_snd_nth,
            hoare.nat_lt_add_r,
        ] {
            let thm = core
                .kernel()
                .get_thm(&h)
                .ok_or_else(|| "hoare thm missing in kernel".to_string())?;
            assert!(thm.hyps.is_empty());
            assert_eq!(thm.used_axioms.0 & !0x07, 0);
        }

        // Verify `prove_safe_nonaccept_sink` on a real HALT 0 + HALT 2 program
        let code = [
            archive_theories::chkvm::ins_halt(0),
            archive_theories::chkvm::ins_halt(2),
        ]
        .concat();
        let s0 = prove_safe_nonaccept_sink(
            &mut core,
            &chkvm,
            &num,
            &vm,
            &steps,
            &code,
            0,
            false,
            |a| mk_c_true(a),
            "test_sink_rej",
        )?;
        let s1 = prove_safe_nonaccept_sink(
            &mut core,
            &chkvm,
            &num,
            &vm,
            &steps,
            &code,
            1,
            true,
            |a| mk_c_true(a),
            "test_sink_fb",
        )?;
        assert!(core.kernel().get_thm(&s0).is_some());
        assert!(core.kernel().get_thm(&s1).is_some());
        Ok(())
    }
}
