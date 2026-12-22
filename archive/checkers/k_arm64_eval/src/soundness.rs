#![forbid(unsafe_code)]

//! Automated `0x07` `CheckerForge` soundness proof synthesizer for `K_arm64_eval`
//! (`archive/checkers/k_arm64_eval/src/soundness.rs`).
//!
//! Proves the exact `soundness_template(&code)` theorem strictly under
//! `used_axioms <= 0x07`, `hyps == 0`, `conditional_bridges == 0`, verified live
//! via `verify_soundness_template_exact` and registered into C99 `core/seed/build/holw-seed`:
//! - Phase 1 Rule 5.4 `sig + ctx[0..2]` check proved via `ProofSynth::prove_bytes_eq_chunked`
//! - Phase 2 (`WK6C` + ELF64 + 4-Phdr loop + full-image digest loop + 58-op ARM64 / `x18` /
//!   `UDIV`/`SDIV` / `PosixDisk` / `ct_taint` loop + `block_map` loop) proved genuinely backward
//!   preserving `inv_ro_eq` across every instruction and `While` loop via `ProofSynth::prove_while_safe`
//! - Phase 3 verified corpus claim-tail checks proved via `ProofSynth::prove_bytes_eq_chunked`
//!   discharging `C_PROV_HOLW_V2 pkg` strictly at the post-verification `HALT 1` accept PCs!
//!
//! Zero `unsafe`, zero `.unwrap()`, zero `.expect()`, zero `panic!`.

use std::collections::HashMap;

use archive_theories::chkvm::{
    mk_bv64_of_nat, mk_nat_of_bv64, mk_pack_env, mk_prog_fetch, mk_prog_len,
    ty_bv64, ty_ctrl_res, ty_prog, ty_step_res, ty_vm_state, ty_vmres, ty_word32, C_BYTES_LEN,
    C_MAX_CHK_ENV, C_MEM_LOAD32, C_N128, C_REP_BV64, C_VM_INIT_STATE, C_VM_MEM_BYTES, C_VM_TRAP,
    OP_CONST, OP_HALT, OP_JMP, OP_JZ, OP_LOAD32, OP_LOAD64, OP_LOAD8, OP_STORE64,
};
use archive_theories::logic::{
    mk_app2, mk_app3, mk_c_cond, mk_c_forall, mk_c_not, mk_fst, mk_lam_many, mk_snd, ty_pair,
    Step, TheoryArena, TheoryProof, C_FST, C_NOT, C_SND,
};
use archive_theories::nat_list::{mk_nat_suc, mk_nat_zero, ty_nat};
use archive_theories::prov_holw_v2::{
    mk_byte_to_nat, mk_list_len, mk_list_nth, mk_nat_add, mk_nat_le, mk_nat_lit, mk_nat_lt,
    mk_prov_holw_v2, ty_byte, ty_bytes_v2, C_LIST_NTH, C_NAT_ADD, C_NAT_LE, C_NAT_LT,
    C_PROV_HOLW_V2,
};
use checker_forge::num_lemmas::{
    lookup_const_def_thm, lookup_thm_concl, mk_cf_num, prove_cf_add, prove_cf_byte_to_nat,
    prove_cf_le, prove_cf_lt, prove_cf_mul, prove_cf_neq, prove_cf_suc, prove_cf_unary_eq_num,
    prove_cf_word32_unpack, unpack_word32_byte_eqs,
};
use checker_forge::proof_helpers::{
    admit_tp, cond_if_false, dest_app_res, dest_eq_res, rewrite_subterms,
};
use checker_forge::{
    close_checker_soundness, mk_bytes_lit, mk_inv_mem_ro, mk_vm_state, prove_bv64_of_num_id,
    prove_bytes_lit_len, prove_bytes_lit_nth_snd, prove_safe_goal_at, prove_safe_step_cont,
    prove_safe_step_jz, prove_vm_step_at_pc_norm, register_cf_vm_sigs, ty_cf_inv,
    verify_soundness_template_exact, CfRamTheorems, CheckerForgeBundle, CompiledChecker,
    ProgTreeNode, ProofSynth, ReflectedHolTheorems, C_CF_SAFE, OFF_CLAIM_LEN, OFF_PKG_START,
};
use holw_core::core::Core;
use holw_core::hol::{HolArena, TermId};
use holw_core::sha256::Hash;
use holw_sdk::{mk_c_and, mk_c_imp};
use target_linux_arm64::LinuxArm64Spec;

use crate::checker_ir::{build_karm64_eval_checker, Karm64CompiledChecker};
use crate::theory::{
    admit_karm64_prov_holw_pkgs, admit_karm64_theory, build_arm64_corpus, Arm64CorpusCase,
    Karm64PkgBundle, Karm64TheoryHashes,
};

/// Chunk size for Phase-2 backward DAG verification (keeps every `.holb` `<< MAX_PROOF_OPS`).
const DAG_CHUNK_SIZE: usize = 16;

/// Complete forged `K_arm64_eval` checker ready for live `SeedCore::register_checker` + `admit_chk`!
#[derive(Debug, Clone)]
pub struct Karm64ForgedChecker {
    pub checker_hash: holw_sdk::v2::Digest128,
    pub soundness_thm: Hash,
    pub compiled: Karm64CompiledChecker,
    pub pkg_bundle: Karm64PkgBundle,
    pub theory: Karm64TheoryHashes,
    pub corpus: Vec<Arm64CorpusCase>,
}

fn ref_core(core: &Core, tp: &mut TheoryProof<'_>, h: Hash) -> Result<Step, String> {
    let concl = lookup_thm_concl(core, h, tp.arena_mut())?;
    Ok(tp.ref_thm_concl(h, concl))
}

fn unfold_def_app(tp: &mut TheoryProof<'_>, def_eq: Step, args: &[TermId]) -> Result<Step, String> {
    let mut cur = def_eq;
    for &arg in args {
        let r = tp.refl(arg);
        cur = tp.mk_comb(cur, r);
        let (_, _, rhs) = dest_eq_res(tp, cur.concl, "unfold rhs")?;
        if let Ok((lam, a)) = dest_app_res(tp, rhs, "unfold app") {
            let bt = tp.beta(lam, a);
            cur = tp.trans(cur, bt);
        }
    }
    Ok(cur)
}

/// Builds `inv_ro_eq(vmem0, vro0) = \regs mem ro. (∀i. i < vro0 ==> mem i = vmem0 i) /\ ro = vro0`.
pub fn mk_inv_ro_eq(a: &mut HolArena, vmem0: TermId, vro0: TermId) -> TermId {
    let nat = ty_nat(a);
    let bv = ty_bv64(a);
    let byte = ty_byte(a);
    let regs_ty = a.ty_fun(nat, bv);
    let mem_ty = a.ty_fun(nat, byte);
    let vmem = a.mk_fvar(31, mem_ty);
    let vro = a.mk_fvar(32, nat);
    let vi = a.mk_fvar(33, nat);
    let i_lt = mk_nat_lt(a, vi, vro0);
    let mi = a.mk_app(vmem, vi);
    let m0i = a.mk_app(vmem0, vi);
    let eq_m = a.mk_eq_typed(byte, mi, m0i);
    let imp_m = mk_c_imp(a, i_lt, eq_m);
    let all_ro = mk_c_forall(a, 33, nat, imp_m);
    let eq_ro = a.mk_eq_typed(nat, vro, vro0);
    let body = mk_c_and(a, all_ro, eq_ro);
    mk_lam_many(a, &[(30, regs_ty), (31, mem_ty), (32, nat)], body)
}

fn mk_word_fields(a: &mut HolArena, w: TermId) -> (TermId, TermId, TermId, TermId) {
    let byte = ty_byte(a);
    let bb = ty_pair(a, byte, byte);
    let lo = mk_fst(a, bb, bb, w);
    let hi = mk_snd(a, bb, bb, w);
    let b0 = mk_fst(a, byte, byte, lo);
    let b1 = mk_snd(a, byte, byte, lo);
    let b2 = mk_fst(a, byte, byte, hi);
    let b3 = mk_snd(a, byte, byte, hi);
    (
        mk_byte_to_nat(a, b0),
        mk_byte_to_nat(a, b1),
        mk_byte_to_nat(a, b2),
        mk_byte_to_nat(a, b3),
    )
}

const NONSTORE_OPS: [u32; 20] = [
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21, 22,
];

fn reduce_ctrl_to_op(
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    ctrl_unf: Step,
    op_eq_num: Step,
    target_op: u32,
) -> Result<(TermId, Step), String> {
    let prov = &bundle.chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let num = &bundle.num;
    let nat = ty_nat(tp.arena_mut());
    let cr = ty_ctrl_res(tp.arena_mut());
    let eq_nat_c = tp.arena_mut().mk_const(holw_core::hol::CONST_EQ, vec![nat]);

    let mut cur_eq = ctrl_unf;
    for &code in &NONSTORE_OPS {
        let (_, _, cur_rhs) = dest_eq_res(tp, cur_eq.concl, "ctrl cond")?;
        let (p1, else_br) = dest_app_res(tp, cur_rhs, "ctrl else")?;
        let (p2, then_br) = dest_app_res(tp, p1, "ctrl then")?;
        let (_, guard_eq) = dest_app_res(tp, p2, "ctrl guard")?;
        let k_eq_num = prove_cf_unary_eq_num(tp, prov, num, code);
        let guard_rw = tp.app2_eq(eq_nat_c, op_eq_num, k_eq_num);
        if code == target_op {
            let num_k = mk_cf_num(tp.arena_mut(), u64::from(code));
            let r_k = tp.refl(num_k);
            let guard_holds = tp.eq_mp_rev(guard_rw, r_k);
            let ct = checker_forge::proof_helpers::cond_if_true(
                tp, l, cr, guard_eq, then_br, else_br, guard_holds,
            );
            return Ok((then_br, tp.trans(cur_eq, ct)));
        } else {
            let neq_num = prove_cf_neq(tp, prov, num, u64::from(target_op), u64::from(code))?;
            let not_guard = {
                let a_g = tp.assume(guard_eq);
                let g_n = tp.eq_mp(guard_rw, a_g);
                let fls = tp.not_elim(l, neq_num, g_n);
                tp.not_intro(l, guard_eq, fls)
            };
            let cf = cond_if_false(tp, l, cr, guard_eq, then_br, else_br, not_guard);
            cur_eq = tp.trans(cur_eq, cf);
        }
    }
    Err(format!("unknown nonstore op {target_op}"))
}

fn reduce_nonstore_halt_trap(
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    nonstore_unf_st: Step,
    ctrl_eq: Step,
) -> Result<Step, String> {
    let l = &bundle.chkvm.prov_holw.nat_list.logic;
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

    let (_, ns_lhs, ns_rhs) = dest_eq_res(tp, nonstore_unf_st.concl, "ns lhs")?;
    let (ns_f, st_tm) = dest_app_res(tp, ns_lhs, "ns st")?;
    let (_, w_tm) = dest_app_res(tp, ns_f, "ns w")?;
    let (p1, pc_rest_tm) = dest_app_res(tp, st_tm, "ns pr")?;
    let (_, regs_tm) = dest_app_res(tp, p1, "ns regs")?;
    let (p2, mem_ro_tm) = dest_app_res(tp, pc_rest_tm, "ns mr")?;
    let (_, pc_tm) = dest_app_res(tp, p2, "ns pc")?;
    let (p3, ro_tm) = dest_app_res(tp, mem_ro_tm, "ns ro")?;
    let (_, mem_tm) = dest_app_res(tp, p3, "ns mem")?;

    let (_, _, ctrl_val) = dest_eq_res(tp, ctrl_eq.concl, "ns ctrl")?;
    let (cv1, c_inn_tm) = dest_app_res(tp, ctrl_val, "ns inn")?;
    let (_, flag_tm) = dest_app_res(tp, cv1, "ns flag")?;
    let (ci1, rp_tm) = dest_app_res(tp, c_inn_tm, "ns rp")?;
    let (_, r_val_tm) = dest_app_res(tp, ci1, "ns res")?;

    let fst_pr = tp.arena_mut().mk_const(C_FST, vec![nat, mem_ro_ty]);
    let snd_pr = tp.arena_mut().mk_const(C_SND, vec![nat, mem_ro_ty]);
    let fst_mr = tp.arena_mut().mk_const(C_FST, vec![mem_ty, nat]);
    let fst_c = tp.arena_mut().mk_const(C_FST, vec![b, c_inn_ty]);
    let snd_c = tp.arena_mut().mk_const(C_SND, vec![b, c_inn_ty]);
    let fst_ci = tp.arena_mut().mk_const(C_FST, vec![res, rp_ty]);
    let ctrl_c = tp
        .arena_mut()
        .mk_const0(archive_theories::chkvm::C_VM_STEP_NONSTORE_CTRL);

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
    let (n1, el_sr) = dest_app_res(tp, ns_rhs, "ns el")?;
    let (n2, th_sr) = dest_app_res(tp, n1, "ns th")?;
    let (_, g_sr) = dest_app_res(tp, n2, "ns g")?;
    let a_g = tp.assume(g_sr);
    let fls = tp.eq_mp(run_eq, a_g);
    let ng = tp.not_intro(l, g_sr, fls);
    let cf_sr = cond_if_false(tp, l, sr, g_sr, th_sr, el_sr, ng);
    let res_eq = {
        let s1 = tp.app_eq(fst_ci, inn_eq);
        let s2 = tp.fst_pair_step(l, res, rp_ty, r_val_tm, rp_tm);
        tp.trans(s1, s2)
    };
    let sh_c = tp
        .arena_mut()
        .mk_const0(archive_theories::chkvm::C_STEP_HALT);
    let ap_sh = tp.app_eq(sh_c, res_eq);
    Ok(tp.trans_chain(&[nonstore_unf_st, cf_sr, ap_sh]))
}

/// Reusable `0x07` trap, RO-invariant, and O(N) byte-peeling helper theorems
/// admitted ONCE per `K_arm64_eval` forge.
struct Karm64ProofHelpers {
    step_load_trap: [Hash; 3], // LOAD8, LOAD32, LOAD64 OOB -> StepHalt VM_TRAP
    step_store64_trap: Hash,   // STORE64 ~(inb /\ ro <= ea) -> StepHalt VM_TRAP
    ro_from_mem_ro: Hash,
    peel_nil: Hash,
    peel_head: Hash,
    shift_step: Hash,
    head_byte: Hash,
    ro_rw_byte: Hash,
}

fn admit_karm64_proof_helpers(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
) -> Result<Karm64ProofHelpers, String> {
    let chkvm = &bundle.chkvm;
    let prov = &chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let num = &bundle.num;
    let steps = &bundle.steps;
    let vm = &bundle.vm;

    // 1. `step_load_trap[0..3]` for LOAD8/32/64 OOB -> StepHalt VM_TRAP
    let mut step_load_trap = [Hash::default(); 3];
    for (idx, &(op_code, width, name)) in [
        (OP_LOAD8, 1u32, "karm64_step_load8_trap"),
        (OP_LOAD32, 4u32, "karm64_step_load32_trap"),
        (OP_LOAD64, 8u32, "karm64_step_load64_trap"),
    ]
    .iter()
    .enumerate()
    {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let bv = ty_bv64(&mut a);
        let byte = ty_byte(&mut a);
        let w32 = ty_word32(&mut a);
        let prog_ty = ty_prog(&mut a);
        let st_ty = ty_vm_state(&mut a);
        let cr_ty = ty_ctrl_res(&mut a);
        let regs_ty = a.ty_fun(nat, bv);
        let mem_ty = a.ty_fun(nat, byte);
        let vp = a.mk_fvar(0, prog_ty);
        let vpc = a.mk_fvar(1, nat);
        let vw = a.mk_fvar(2, w32);
        let vregs = a.mk_fvar(3, regs_ty);
        let vmem = a.mk_fvar(4, mem_ty);
        let vro = a.mk_fvar(5, nat);
        let st = mk_vm_state(&mut a, vregs, vpc, vmem, vro);
        let (op_tm, _dst_tm, fa_tm, fb_tm) = mk_word_fields(&mut a, vw);
        let h_pc = { let _h392 = mk_prog_len(&mut a, vp); mk_nat_lt(&mut a, vpc, _h392) };
        let h_ft = { let _h393 = mk_prog_fetch(&mut a, vp, vpc); a.mk_eq_typed(w32, _h393, vw) };
        let h_op = { let _h394 = mk_cf_num(&mut a, u64::from(op_code)); a.mk_eq_typed(nat, op_tm, _h394) };
        let ea_tm = { let _h396 = { let _h395 = a.mk_app(vregs, fa_tm); mk_nat_of_bv64(&mut a, _h395) }; mk_nat_add(&mut a, _h396, fb_tm) };
        let end_tm = { let _h397 = mk_nat_lit(&mut a, width); mk_nat_add(&mut a, ea_tm, _h397) };
        let not_inb = { let _h399 = { let _h398 = a.mk_const0(C_VM_MEM_BYTES); mk_nat_le(&mut a, end_tm, _h398) }; mk_c_not(&mut a, _h399) };

        let mut tp = TheoryProof::new(&mut a);
        let a_pc = tp.assume(h_pc);
        let a_ft = tp.assume(h_ft);
        let a_op = tp.assume(h_op);
        let a_ninb = tp.assume(not_inb);

        let neq_k = |tp: &mut TheoryProof<'_>, k: u64| -> Result<Step, String> {
            let kn = mk_cf_num(tp.arena_mut(), k);
            let eq = tp.arena_mut().mk_eq_typed(nat, op_tm, kn);
            let a_eq = tp.assume(eq);
            let neq = prove_cf_neq(tp, prov, num, u64::from(op_code), k)?;
            let fls = { let _h2 = { let _h1 = tp.sym(a_op); tp.trans(_h1, a_eq) }; tp.not_elim(l, neq, _h2) };
            Ok(tp.not_intro(l, eq, fls))
        };
        let n17 = neq_k(&mut tp, 17)?;
        let n18 = neq_k(&mut tp, 18)?;
        let n19 = neq_k(&mut tp, 19)?;
        let disp_i = { let _h3 = ref_core(core, &mut tp, steps.step_nonstore_dispatch)?; tp.inst_term(_h3, vec![(0, prog_ty, vp), (1, nat, vpc), (2, w32, vw), (3, regs_ty, vregs), (4, mem_ty, vmem), (5, nat, vro)]) };
        let s_disp = tp.mp_many(l, disp_i, &[a_pc, a_ft, n17, n18, n19]);
        let ctrl_i = { let _h4 = ref_core(core, &mut tp, steps.step_nonstore_ctrl_unf)?; tp.inst_term(_h4, vec![(0, w32, vw), (1, regs_ty, vregs), (2, nat, vpc), (3, mem_ty, vmem)]) };
        let (opk_tm, ctrl_opk) = reduce_ctrl_to_op(&mut tp, bundle, ctrl_i, a_op, u32::from(op_code))?;
        let (p1, trap_tm) = dest_app_res(&tp, opk_tm, "ldt trap")?;
        let (p2, cont_tm) = dest_app_res(&tp, p1, "ldt cont")?;
        let (_, ok_tm) = dest_app_res(&tp, p2, "ldt ok")?;
        let a_ok = tp.assume(ok_tm);
        let nok = { let _h6 = { let _h5 = tp.conj_r(l, a_ok); tp.not_elim(l, a_ninb, _h5) }; tp.not_intro(l, ok_tm, _h6) };
        let ctrl_final = { let _h7 = cond_if_false(&mut tp, l, cr_ty, ok_tm, cont_tm, trap_tm, nok); tp.trans(ctrl_opk, _h7) };
        let ns_i = { let _h8 = ref_core(core, &mut tp, steps.step_nonstore_unf)?; tp.inst_term(_h8, vec![(0, w32, vw), (1, st_ty, st)]) };
        let ns_done = reduce_nonstore_halt_trap(&mut tp, bundle, ns_i, ctrl_final)?;
        let _ = { let _h9 = tp.trans(s_disp, ns_done); tp.disch_many(l, &[h_pc, h_ft, h_op, not_inb], _h9) };
        step_load_trap[idx] = admit_tp(core, &tp, name)?;
    }

    // 2. `step_store64_trap`: `~(inb /\ ro <= ea) ==> VM_STEP_SPEC ... = STEP_HALT VM_TRAP`
    let step_store64_trap = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let bv = ty_bv64(&mut a);
        let byte = ty_byte(&mut a);
        let w32 = ty_word32(&mut a);
        let prog_ty = ty_prog(&mut a);
        let st_ty = ty_vm_state(&mut a);
        let sr_ty = ty_step_res(&mut a);
        let regs_ty = a.ty_fun(nat, bv);
        let mem_ty = a.ty_fun(nat, byte);
        let mem_ro_ty = ty_pair(&mut a, mem_ty, nat);
        let pc_rest_ty = ty_pair(&mut a, nat, mem_ro_ty);
        let vp = a.mk_fvar(0, prog_ty);
        let vpc = a.mk_fvar(1, nat);
        let vw = a.mk_fvar(2, w32);
        let vregs = a.mk_fvar(3, regs_ty);
        let vmem = a.mk_fvar(4, mem_ty);
        let vro = a.mk_fvar(5, nat);
        let st = mk_vm_state(&mut a, vregs, vpc, vmem, vro);
        let (op_tm, _dst_tm, fa_tm, fb_tm) = mk_word_fields(&mut a, vw);
        let h_pc = { let _h400 = mk_prog_len(&mut a, vp); mk_nat_lt(&mut a, vpc, _h400) };
        let h_ft = { let _h401 = mk_prog_fetch(&mut a, vp, vpc); a.mk_eq_typed(w32, _h401, vw) };
        let h_op = { let _h402 = mk_cf_num(&mut a, u64::from(OP_STORE64)); a.mk_eq_typed(nat, op_tm, _h402) };
        let ea_tm = { let _h404 = { let _h403 = a.mk_app(vregs, fa_tm); mk_nat_of_bv64(&mut a, _h403) }; mk_nat_add(&mut a, _h404, fb_tm) };
        let mem_cap = a.mk_const0(C_VM_MEM_BYTES);
        let inb_tm = { let _h406 = { let _h405 = mk_nat_lit(&mut a, 8); mk_nat_add(&mut a, ea_tm, _h405) }; mk_nat_le(&mut a, _h406, mem_cap) };
        let nro_tm = mk_nat_le(&mut a, vro, ea_tm);
        let not_ok = { let _h408 = mk_c_and(&mut a, inb_tm, nro_tm); mk_c_not(&mut a, _h408) };

        let mut tp = TheoryProof::new(&mut a);
        let a_pc = tp.assume(h_pc);
        let a_ft = tp.assume(h_ft);
        let a_op = tp.assume(h_op);
        let a_nok = tp.assume(not_ok);

        let eq_nat_c = tp.arena_mut().mk_const(holw_core::hol::CONST_EQ, vec![nat]);
        let n17 = mk_cf_num(tp.arena_mut(), 17);
        let n18 = mk_cf_num(tp.arena_mut(), 18);
        let d17 = tp.arena_mut().mk_eq_typed(nat, op_tm, n17);
        let d18 = tp.arena_mut().mk_eq_typed(nat, op_tm, n18);
        let disj = { let _h12 = tp.or_intro_r(l, d18, a_op); tp.or_intro_r(l, d17, _h12) };
        let disp_i = { let _h10 = ref_core(core, &mut tp, steps.step_store_dispatch)?; tp.inst_term(_h10, vec![(0, prog_ty, vp), (1, nat, vpc), (2, w32, vw), (3, regs_ty, vregs), (4, mem_ty, vmem), (5, nat, vro)]) };
        let s_disp = tp.mp_many(l, disp_i, &[a_pc, a_ft, disj]);

        let st_i = { let _h13 = ref_core(core, &mut tp, steps.step_store_unf)?; tp.inst_term(_h13, vec![(0, w32, vw), (1, st_ty, st)]) };
        let (_, _, stu_rhs) = dest_eq_res(&tp, st_i.concl, "st64 rhs")?;
        let (p1, trap_tm) = dest_app_res(&tp, stu_rhs, "st64 trap")?;
        let (p2, cont_tm) = dest_app_res(&tp, p1, "st64 cont")?;
        let (_, ok_tm) = dest_app_res(&tp, p2, "st64 ok")?;

        let pc_rest_tm = dest_app_res(&tp, st, "st64 pr")?.1;
        let mem_ro_tm = dest_app_res(&tp, pc_rest_tm, "st64 mr")?.1;
        let regs_p = tp.fst_pair_step(l, regs_ty, pc_rest_ty, vregs, pc_rest_tm);
        let pr_p = tp.snd_pair_step(l, regs_ty, pc_rest_ty, vregs, pc_rest_tm);
        let snd_pr = tp.arena_mut().mk_const(C_SND, vec![nat, mem_ro_ty]);
        let mr_p = {
            let s1 = tp.app_eq(snd_pr, pr_p);
            let s2 = tp.snd_pair_step(l, nat, mem_ro_ty, vpc, mem_ro_tm);
            tp.trans(s1, s2)
        };
        let snd_mr = tp.arena_mut().mk_const(C_SND, vec![mem_ty, nat]);
        let ro_p = {
            let s1 = tp.app_eq(snd_mr, mr_p);
            let s2 = tp.snd_pair_step(l, mem_ty, nat, vmem, vro);
            tp.trans(s1, s2)
        };

        let n17_u = mk_nat_lit(tp.arena_mut(), 17);
        let n18_u = mk_nat_lit(tp.arena_mut(), 18);
        let op17_tm = tp.arena_mut().mk_eq_typed(nat, op_tm, n17_u);
        let op18_tm = tp.arena_mut().mk_eq_typed(nat, op_tm, n18_u);
        let u17 = prove_cf_unary_eq_num(&mut tp, prov, num, 17);
        let u18 = prove_cf_unary_eq_num(&mut tp, prov, num, 18);
        let rw17 = tp.app2_eq(eq_nat_c, a_op, u17);
        let rw18 = tp.app2_eq(eq_nat_c, a_op, u18);
        let n1_u = mk_nat_lit(tp.arena_mut(), 1);
        let n4_u = mk_nat_lit(tp.arena_mut(), 4);
        let n8_u = mk_nat_lit(tp.arena_mut(), 8);
        let w48_tm = mk_c_cond(tp.arena_mut(), nat, op18_tm, n4_u, n8_u);
        let width_eq = {
            let neq7 = prove_cf_neq(&mut tp, prov, num, 19, 17)?;
            let ag7 = tp.assume(op17_tm);
            let e17 = tp.eq_mp(rw17, ag7);
            let fls7 = tp.not_elim(l, neq7, e17);
            let f17 = tp.not_intro(l, op17_tm, fls7);
            let neq8 = prove_cf_neq(&mut tp, prov, num, 19, 18)?;
            let ag8 = tp.assume(op18_tm);
            let e18 = tp.eq_mp(rw18, ag8);
            let fls8 = tp.not_elim(l, neq8, e18);
            let f18 = tp.not_intro(l, op18_tm, fls8);
            let s1 = cond_if_false(&mut tp, l, nat, op17_tm, n1_u, w48_tm, f17);
            let s2 = cond_if_false(&mut tp, l, nat, op18_tm, n4_u, n8_u, f18);
            tp.trans(s1, s2)
        };

        let rep_c = tp.arena_mut().mk_const0(C_REP_BV64);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let not_c = tp.arena_mut().mk_const0(C_NOT);
        let r_fa = tp.refl(fa_tm);
        let reg_fa_p = tp.mk_comb(regs_p, r_fa);
        let base_eq = tp.app_eq(rep_c, reg_fa_p);
        let r_fb = tp.refl(fb_tm);
        let ea_eq = tp.app2_eq(add_c, base_eq, r_fb);
        let end_eq = tp.app2_eq(add_c, ea_eq, width_eq);

        let a_ok = tp.assume(ok_tm);
        let c2 = tp.conj_r(l, a_ok);
        let c3 = tp.conj_r(l, c2);
        let p_inb_raw = tp.conj_l(l, c3);
        let p_nlt_raw = tp.conj_r(l, c3);
        let r_cap = tp.refl(mem_cap);
        let rw_inb = tp.app2_eq(le_c, end_eq, r_cap);
        let p_inb = tp.eq_mp(rw_inb, p_inb_raw);
        let rw_lt = tp.app2_eq(lt_c, ea_eq, ro_p);
        let rw_nlt = tp.app_eq(not_c, rw_lt);
        let p_nlt = tp.eq_mp(rw_nlt, p_nlt_raw);
        let or_i = { let _h14 = ref_core(core, &mut tp, prov.nat_le_or_lt)?; tp.inst_term(_h14, vec![(0, nat, vro), (1, nat, ea_tm)]) };
        let imp_le = { let _h15 = tp.assume(nro_tm); tp.disch(l, nro_tm, _h15) };
        let lt_tm = mk_nat_lt(tp.arena_mut(), ea_tm, vro);
        let imp_lt = { let _h16 = tp.assume(lt_tm); let _h17 = tp.not_elim(l, p_nlt, _h16); let _h18 = tp.false_elim(l, _h17, nro_tm); tp.disch(l, lt_tm, _h18) };
        let p_nro = tp.or_elim(l, or_i, imp_le, imp_lt);
        let p_g = tp.conj(l, p_inb, p_nro);
        let nok_all = { let _h19 = tp.not_elim(l, a_nok, p_g); tp.not_intro(l, ok_tm, _h19) };
        let cf_ok = cond_if_false(&mut tp, l, sr_ty, ok_tm, cont_tm, trap_tm, nok_all);
        let full = tp.trans_chain(&[s_disp, st_i, cf_ok]);
        let _ = tp.disch_many(l, &[h_pc, h_ft, h_op, not_ok], full);
        admit_tp(core, &tp, "karm64_step_store64_trap")?
    };

    // 3. `ro_from_mem_ro`: `⊢ ∀regs mem ro. InvMemRo mem0 ro0 regs mem ro ==> inv_ro_eq mem0 ro0 regs mem ro`
    let ro_from_mem_ro = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let bv = ty_bv64(&mut a);
        let byte = ty_byte(&mut a);
        let regs_ty = a.ty_fun(nat, bv);
        let mem_ty = a.ty_fun(nat, byte);
        let vmem0 = a.mk_fvar(0, mem_ty);
        let vro0 = a.mk_fvar(1, nat);
        let vregs = a.mk_fvar(30, regs_ty);
        let vmem = a.mk_fvar(31, mem_ty);
        let vro = a.mk_fvar(32, nat);
        let vi = a.mk_fvar(33, nat);
        let imr = mk_inv_mem_ro(&mut a, vmem0, vro0);
        let iro = mk_inv_ro_eq(&mut a, vmem0, vro0);
        let h_pre = mk_app3(&mut a, imr, vregs, vmem, vro);
        let i_lt = mk_nat_lt(&mut a, vi, vro0);

        let mut tp = TheoryProof::new(&mut a);
        let a_pre = tp.assume(h_pre);
        let bt_pre = tp.beta_n(imr, &[vregs, vmem, vro]);
        let cj_pre = tp.eq_mp(bt_pre, a_pre);
        let eq_m = tp.conj_l(l, cj_pre);
        let eq_r = tp.conj_r(l, cj_pre);
        let eq_mi = { let _h18 = tp.refl(vi); tp.mk_comb(eq_m, _h18) };
        let all_ro = { let _h19 = tp.disch(l, i_lt, eq_mi); tp.forall_intro(l, 33, nat, _h19) };
        let bt_post = tp.beta_n(iro, &[vregs, vmem, vro]);
        let h_post = { let _h20 = tp.conj(l, all_ro, eq_r); tp.eq_mp_rev(bt_post, _h20) };
        let _ = { let _h21 = tp.disch(l, h_pre, h_post); tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], _h21) };
        admit_tp(core, &tp, "karm64_ro_from_mem_ro")?
    };

    // 4. `peel_nil`: `⊢ C_LIST_LEN xs = 0 ==> xs = NIL`
    let peel_nil = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let vxs = a.mk_fvar(0, bytes);
        let vh = a.mk_fvar(1, byte);
        let vt = a.mk_fvar(2, bytes);
        let nz = mk_nat_zero(&mut a);
        let nil_tm = archive_theories::nat_list::mk_nil(&mut a, byte);
        let pred = {
            let h = { let _h409 = mk_list_len(&mut a, byte, vxs); a.mk_eq_typed(nat, _h409, nz) };
            let g = a.mk_eq_typed(bytes, vxs, nil_tm);
            { let _h410 = mk_c_imp(&mut a, h, g); archive_theories::logic::mk_lam(&mut a, 0, bytes, _h410) }
        };
        let mut tp = TheoryProof::new(&mut a);
        let nl = &prov.nat_list;
        let lc = { let _h22 = ref_core(core, &mut tp, prov.list_len_cons)?; tp.inst_type(_h22, vec![(0, byte)]) };
        let len_nil = mk_list_len(tp.arena_mut(), byte, nil_tm);
        let h_nil_eq = tp.arena_mut().mk_eq_typed(nat, len_nil, nz);
        let pz = { let _h23 = tp.beta(pred, nil_tm); let _h25 = { let _h24 = tp.refl(nil_tm); tp.disch(l, h_nil_eq, _h24) }; tp.eq_mp_rev(_h23, _h25) };
        let c_ht = archive_theories::nat_list::mk_cons(tp.arena_mut(), byte, vh, vt);
        let len_cht = mk_list_len(tp.arena_mut(), byte, c_ht);
        let h_cons_eq = tp.arena_mut().mk_eq_typed(nat, len_cht, nz);
        let a_ceq = tp.assume(h_cons_eq);
        let lc_i = tp.inst_term(lc, vec![(0, byte, vh), (1, bytes, vt)]);
        let suc_eq_0 = { let _h26 = tp.sym(lc_i); tp.trans(_h26, a_ceq) };
        let snz = { let _h27 = mk_list_len(tp.arena_mut(), byte, vt); checker_forge::proof_helpers::nat_suc_neq_zero_step(&mut tp, nl, _h27) };
        let fls = tp.not_elim(l, snz, suc_eq_0);
        let g_c = tp.arena_mut().mk_eq_typed(bytes, c_ht, nil_tm);
        let pt_app = tp.arena_mut().mk_app(pred, vt);
        let p_c = { let _h28 = tp.beta(pred, c_ht); let _h30 = { let _h29 = tp.false_elim(l, fls, g_c); tp.disch(l, h_cons_eq, _h29) }; tp.eq_mp_rev(_h28, _h30) };
        let all_st = { let _h31 = tp.disch(l, pt_app, p_c); tp.forall_intro_many(l, &[(1, byte), (2, bytes)], _h31) };
        let all_xs = archive_theories::nat_list::list_induction_step(&mut tp, nl, byte, pred, pz, all_st);
        let _ = tp.forall_elim(l, all_xs, vxs);
        admit_tp(core, &tp, "karm64_peel_nil")?
    };

    // 5. `peel_head`:
    // `⊢ C_LIST_LEN xs = SUC n ==> SND (C_LIST_NTH xs 0) = b0
    //    ==> (∀t. C_LIST_LEN t = n ==> (∀j. SND (C_LIST_NTH t j) = SND (C_LIST_NTH xs (SUC j))) ==> t = ys)
    //    ==> xs = CONS b0 ys`
    let peel_head = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let vxs = a.mk_fvar(0, bytes);
        let vn = a.mk_fvar(1, nat);
        let vb0 = a.mk_fvar(2, byte);
        let vys = a.mk_fvar(3, bytes);
        let vh = a.mk_fvar(10, byte);
        let vt = a.mk_fvar(11, bytes);
        let vt_q = a.mk_fvar(12, bytes);
        let vj = a.mk_fvar(13, nat);
        let nz = mk_nat_zero(&mut a);
        let nil_tm = archive_theories::nat_list::mk_nil(&mut a, byte);
        let mk_body = |a: &mut HolArena, xs_tm: TermId| -> TermId {
            let h1 = { let _h411 = mk_list_len(a, byte, xs_tm); let _h412 = mk_nat_suc(a, vn); a.mk_eq_typed(nat, _h411, _h412) };
            let h2 = { let _h414 = { let _h413 = mk_list_nth(a, byte, xs_tm, nz); mk_snd(a, b, byte, _h413) }; a.mk_eq_typed(byte, _h414, vb0) };
            let t_len = { let _h415 = mk_list_len(a, byte, vt_q); a.mk_eq_typed(nat, _h415, vn) };
            let t_nth = { let _h421 = { let _h417 = { let _h416 = mk_list_nth(a, byte, vt_q, vj); mk_snd(a, b, byte, _h416) }; let _h420 = { let _h419 = { let _h418 = mk_nat_suc(a, vj); mk_list_nth(a, byte, xs_tm, _h418) }; mk_snd(a, b, byte, _h419) }; a.mk_eq_typed(byte, _h417, _h420) }; mk_c_forall(a, 13, nat, _h421) };
            let h3 = { let _h424 = { let _h423 = { let _h422 = a.mk_eq_typed(bytes, vt_q, vys); mk_c_imp(a, t_nth, _h422) }; mk_c_imp(a, t_len, _h423) }; mk_c_forall(a, 12, bytes, _h424) };
            let g = { let _h425 = archive_theories::nat_list::mk_cons(a, byte, vb0, vys); a.mk_eq_typed(bytes, xs_tm, _h425) };
            { let _h427 = { let _h426 = mk_c_imp(a, h3, g); mk_c_imp(a, h2, _h426) }; mk_c_imp(a, h1, _h427) }
        };
        let body_xs = mk_body(&mut a, vxs);
        let pred = archive_theories::logic::mk_lam(&mut a, 0, bytes, body_xs);

        let mut tp = TheoryProof::new(&mut a);
        let nl = &prov.nat_list;
        let ln = { let _h34 = ref_core(core, &mut tp, prov.list_len_nil)?; tp.inst_type(_h34, vec![(0, byte)]) };
        let lc = { let _h35 = ref_core(core, &mut tp, prov.list_len_cons)?; tp.inst_type(_h35, vec![(0, byte)]) };
        let n0 = { let _h36 = ref_core(core, &mut tp, prov.list_nth_zero)?; tp.inst_type(_h36, vec![(0, byte)]) };
        let ns = { let _h37 = ref_core(core, &mut tp, prov.list_nth_suc)?; tp.inst_type(_h37, vec![(0, byte)]) };
        let snd_c = tp.arena_mut().mk_const(C_SND, vec![b, byte]);
        let cons_c = tp.arena_mut().mk_const(archive_theories::nat_list::C_CONS, vec![byte]);

        // Base `xs = NIL`: `0 = SUC n` contradiction!
        let pz = {
            let len_nil = mk_list_len(tp.arena_mut(), byte, nil_tm);
            let suc_vn = mk_nat_suc(tp.arena_mut(), vn);
            let h1 = tp.arena_mut().mk_eq_typed(nat, len_nil, suc_vn);
            let a1 = tp.assume(h1);
            let z_eq_suc = { let _h38 = tp.sym(ln); tp.trans(_h38, a1) };
            let snz = checker_forge::proof_helpers::nat_suc_neq_zero_step(&mut tp, nl, vn);
            let fls = { let _h39 = tp.sym(z_eq_suc); tp.not_elim(l, snz, _h39) };
            let body_n = mk_body(tp.arena_mut(), nil_tm);
            let (_, rest1) = dest_app_res(&tp, body_n, "ph rest1")?;
            let p_n = { let _h40 = tp.false_elim(l, fls, rest1); tp.disch(l, h1, _h40) };
            { let _h41 = tp.beta(pred, nil_tm); tp.eq_mp_rev(_h41, p_n) }
        };
        // Step `xs = CONS vh vt`:
        let p_step = {
            let c_ht = archive_theories::nat_list::mk_cons(tp.arena_mut(), byte, vh, vt);
            let len_cht = mk_list_len(tp.arena_mut(), byte, c_ht);
            let suc_vn = mk_nat_suc(tp.arena_mut(), vn);
            let h1 = tp.arena_mut().mk_eq_typed(nat, len_cht, suc_vn);
            let nth_cht_0 = mk_list_nth(tp.arena_mut(), byte, c_ht, nz);
            let snd_cht_0 = mk_snd(tp.arena_mut(), b, byte, nth_cht_0);
            let h2 = tp.arena_mut().mk_eq_typed(byte, snd_cht_0, vb0);
            let len_vtq = mk_list_len(tp.arena_mut(), byte, vt_q);
            let t_len_q = tp.arena_mut().mk_eq_typed(nat, len_vtq, vn);
            let nth_vtq = mk_list_nth(tp.arena_mut(), byte, vt_q, vj);
            let snd_vtq = mk_snd(tp.arena_mut(), b, byte, nth_vtq);
            let suc_vj = mk_nat_suc(tp.arena_mut(), vj);
            let nth_chts = mk_list_nth(tp.arena_mut(), byte, c_ht, suc_vj);
            let snd_chts = mk_snd(tp.arena_mut(), b, byte, nth_chts);
            let eq_nth_q = tp.arena_mut().mk_eq_typed(byte, snd_vtq, snd_chts);
            let t_nth_q = mk_c_forall(tp.arena_mut(), 13, nat, eq_nth_q);
            let eq_vtq_ys = tp.arena_mut().mk_eq_typed(bytes, vt_q, vys);
            let imp2 = mk_c_imp(tp.arena_mut(), t_nth_q, eq_vtq_ys);
            let imp1 = mk_c_imp(tp.arena_mut(), t_len_q, imp2);
            let h3 = mk_c_forall(tp.arena_mut(), 12, bytes, imp1);
            let a1 = tp.assume(h1);
            let a2 = tp.assume(h2);
            let a3 = tp.assume(h3);

            // `C_LIST_LEN vt = vn`
            let lc_i = tp.inst_term(lc, vec![(0, byte, vh), (1, bytes, vt)]);
            let lc_sym = tp.sym(lc_i);
            let suc_eq = tp.trans(lc_sym, a1);
            let len_t_eq = checker_forge::proof_helpers::nat_suc_inj_step(&mut tp, nl, suc_eq)?;
            // `vh = vb0`
            let n0_i = tp.inst_term(n0, vec![(0, byte, vh), (1, bytes, vt)]);
            let ap_n0 = tp.app_eq(snd_c, n0_i);
            let tr_tm = holw_sdk::mk_c_true(tp.arena_mut());
            let sp_n0 = tp.snd_pair_step(l, b, byte, tr_tm, vh);
            let snd_0 = tp.trans(ap_n0, sp_n0);
            let snd_0_s = tp.sym(snd_0);
            let vh_eq_b0 = tp.trans(snd_0_s, a2);
            // `∀j. SND (NTH vt j) = SND (NTH (CONS vh vt) (SUC j))`
            let ns_i = tp.inst_term(ns, vec![(0, byte, vh), (1, bytes, vt), (2, nat, vj)]);
            let ap_ns = tp.app_eq(snd_c, ns_i);
            let sym_ns = tp.sym(ap_ns);
            let all_nth_t = tp.forall_intro(l, 13, nat, sym_ns);
            let a3_vt = tp.forall_elim(l, a3, vt);
            let vt_eq_ys = tp.mp_many(l, a3_vt, &[len_t_eq, all_nth_t]);
            let cons_eq = tp.app2_eq(cons_c, vh_eq_b0, vt_eq_ys);
            let p_c = { let _h50 = tp.beta(pred, c_ht); let _h51 = tp.disch_many(l, &[h1, h2, h3], cons_eq); tp.eq_mp_rev(_h50, _h51) };
            let pt_app = tp.arena_mut().mk_app(pred, vt);
            { let _h52 = tp.disch(l, pt_app, p_c); tp.forall_intro_many(l, &[(10, byte), (11, bytes)], _h52) }
        };
        let all_xs = archive_theories::nat_list::list_induction_step(&mut tp, nl, byte, pred, pz, p_step);
        let _ = tp.forall_elim(l, all_xs, vxs);
        admit_tp(core, &tp, "karm64_peel_head")?
    };

    // 6. `shift_step`:
    // `⊢ (∀j. SND (NTH t j) = SND (NTH s (SUC j)))
    //    ==> (∀j. SND (NTH s j) = SND (NTH vp (k + j)))
    //    ==> SUC k = k1
    //    ==> (∀j. SND (NTH t j) = SND (NTH vp (k1 + j)))`
    let shift_step = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let vt = a.mk_fvar(0, bytes);
        let vs = a.mk_fvar(1, bytes);
        let vp = a.mk_fvar(2, bytes);
        let vk = a.mk_fvar(3, nat);
        let vk1 = a.mk_fvar(4, nat);
        let vj = a.mk_fvar(13, nat);
        let h1 = { let _h433 = { let _h429 = { let _h428 = mk_list_nth(&mut a, byte, vt, vj); mk_snd(&mut a, b, byte, _h428) }; let _h432 = { let _h431 = { let _h430 = mk_nat_suc(&mut a, vj); mk_list_nth(&mut a, byte, vs, _h430) }; mk_snd(&mut a, b, byte, _h431) }; a.mk_eq_typed(byte, _h429, _h432) }; mk_c_forall(&mut a, 13, nat, _h433) };
        let h2 = { let _h439 = { let _h435 = { let _h434 = mk_list_nth(&mut a, byte, vs, vj); mk_snd(&mut a, b, byte, _h434) }; let _h438 = { let _h437 = { let _h436 = mk_nat_add(&mut a, vk, vj); mk_list_nth(&mut a, byte, vp, _h436) }; mk_snd(&mut a, b, byte, _h437) }; a.mk_eq_typed(byte, _h435, _h438) }; mk_c_forall(&mut a, 13, nat, _h439) };
        let h3 = { let _h440 = mk_nat_suc(&mut a, vk); a.mk_eq_typed(nat, _h440, vk1) };

        let mut tp = TheoryProof::new(&mut a);
        let a1 = tp.assume(h1);
        let a2 = tp.assume(h2);
        let a3 = tp.assume(h3);
        let asr = ref_core(core, &mut tp, prov.nat_add_suc_r)?;
        let asl = ref_core(core, &mut tp, prov.nat_add_suc)?;
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let nth_c = tp.arena_mut().mk_const(C_LIST_NTH, vec![byte]);
        let snd_c = tp.arena_mut().mk_const(C_SND, vec![b, byte]);

        let s1 = tp.forall_elim(l, a1, vj);
        let s2 = { let _h55 = mk_nat_suc(tp.arena_mut(), vj); tp.forall_elim(l, a2, _h55) };
        let idx_eq = { let _h56 = tp.inst_term(asr, vec![(0, nat, vk), (1, nat, vj)]); let _h58 = { let _h57 = tp.inst_term(asl, vec![(0, nat, vk), (1, nat, vj)]); tp.sym(_h57) }; let _h60 = { let _h59 = tp.refl(vj); tp.app2_eq(add_c, a3, _h59) }; tp.trans_chain(&[_h56, _h58, _h60]) };
        let s3 = { let _h62 = { let _h61 = tp.refl(vp); tp.app2_eq(nth_c, _h61, idx_eq) }; tp.app_eq(snd_c, _h62) };
        let res = { let _h63 = tp.trans_chain(&[s1, s2, s3]); tp.forall_intro(l, 13, nat, _h63) };
        let _ = tp.disch_many(l, &[h1, h2, h3], res);
        admit_tp(core, &tp, "karm64_shift_step")?
    };

    // 7. `head_byte`:
    // `⊢ (∀j. SND (NTH s j) = SND (NTH vp (k + j))) ==> SND (NTH vp k) = b0 ==> SND (NTH s 0) = b0`
    let head_byte = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let vs = a.mk_fvar(0, bytes);
        let vp = a.mk_fvar(1, bytes);
        let vk = a.mk_fvar(2, nat);
        let vb0 = a.mk_fvar(3, byte);
        let vj = a.mk_fvar(13, nat);
        let h1 = { let _h446 = { let _h442 = { let _h441 = mk_list_nth(&mut a, byte, vs, vj); mk_snd(&mut a, b, byte, _h441) }; let _h445 = { let _h444 = { let _h443 = mk_nat_add(&mut a, vk, vj); mk_list_nth(&mut a, byte, vp, _h443) }; mk_snd(&mut a, b, byte, _h444) }; a.mk_eq_typed(byte, _h442, _h445) }; mk_c_forall(&mut a, 13, nat, _h446) };
        let h2 = { let _h448 = { let _h447 = mk_list_nth(&mut a, byte, vp, vk); mk_snd(&mut a, b, byte, _h447) }; a.mk_eq_typed(byte, _h448, vb0) };

        let mut tp = TheoryProof::new(&mut a);
        let a1 = tp.assume(h1);
        let a2 = tp.assume(h2);
        let nz = mk_nat_zero(tp.arena_mut());
        let azr = ref_core(core, &mut tp, prov.nat_add_zero_r)?;
        let nth_c = tp.arena_mut().mk_const(C_LIST_NTH, vec![byte]);
        let snd_c = tp.arena_mut().mk_const(C_SND, vec![b, byte]);
        let s1 = tp.forall_elim(l, a1, nz);
        let k0_eq_k = tp.inst_term(azr, vec![(0, nat, vk)]);
        let s2 = { let _h65 = { let _h64 = tp.refl(vp); tp.app2_eq(nth_c, _h64, k0_eq_k) }; tp.app_eq(snd_c, _h65) };
        let _ = { let _h66 = tp.trans_chain(&[s1, s2, a2]); tp.disch_many(l, &[h1, h2], _h66) };
        admit_tp(core, &tp, "karm64_head_byte")?
    };

    // 8. `ro_rw_byte`:
    // `⊢ (∀i. i < ro0 ==> m i = mem0 i) ==> end <= ro0 ==> off < end ==> m off = b ==> mem0 off = b`
    let ro_rw_byte = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let mem_ty = a.ty_fun(nat, byte);
        let vmem0 = a.mk_fvar(0, mem_ty);
        let vro0 = a.mk_fvar(1, nat);
        let vm_v = a.mk_fvar(2, mem_ty);
        let vend = a.mk_fvar(3, nat);
        let voff = a.mk_fvar(4, nat);
        let vb = a.mk_fvar(5, byte);
        let vi = a.mk_fvar(33, nat);
        let all_ro = { let _h453 = { let _h449 = mk_nat_lt(&mut a, vi, vro0); let _h452 = { let _h450 = a.mk_app(vm_v, vi); let _h451 = a.mk_app(vmem0, vi); a.mk_eq_typed(byte, _h450, _h451) }; mk_c_imp(&mut a, _h449, _h452) }; mk_c_forall(&mut a, 33, nat, _h453) };
        let h_le = mk_nat_le(&mut a, vend, vro0);
        let h_lt = mk_nat_lt(&mut a, voff, vend);
        let h_eq = { let _h454 = a.mk_app(vm_v, voff); a.mk_eq_typed(byte, _h454, vb) };
        let mut tp = TheoryProof::new(&mut a);
        let a_all = tp.assume(all_ro);
        let a_le = tp.assume(h_le);
        let a_lt = tp.assume(h_lt);
        let a_eq = tp.assume(h_eq);
        let ltl = ref_core(core, &mut tp, prov.nat_lt_le_trans)?;
        let lt_ro = { let _h67 = tp.inst_term(ltl, vec![(0, nat, voff), (1, nat, vend), (2, nat, vro0)]); tp.mp_many(l, _h67, &[a_lt, a_le]) };
        let vm_eq_m0 = { let _h68 = tp.forall_elim(l, a_all, voff); tp.mp(l, _h68, lt_ro) };
        let _ = { let _h70 = { let _h69 = tp.sym(vm_eq_m0); tp.trans(_h69, a_eq) }; tp.disch_many(l, &[all_ro, h_le, h_lt, h_eq], _h70) };
        admit_tp(core, &tp, "karm64_ro_rw_byte")?
    };

    let _ = vm;
    Ok(Karm64ProofHelpers {
        step_load_trap,
        step_store64_trap,
        ro_from_mem_ro,
        peel_nil,
        peel_head,
        shift_step,
        head_byte,
        ro_rw_byte,
    })
}

/// Proves `C_CF_SAFE[_LT] P [vf] pc inv_tm vg` for ONE `ChkISA` instruction at `pc`,
/// preserving `inv_tm` (`inv_ro_eq` or `InvMemRo`), given `succ_safe` for its successors!
#[allow(clippy::too_many_arguments)]
fn prove_single_pc_inv(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    ram: &CfRamTheorems,
    helpers: &Karm64ProofHelpers,
    prog: &ProgTreeNode,
    len_cache: &mut HashMap<TermId, Step>,
    code: &[u8],
    pc: usize,
    fuel_opt: Option<TermId>,
    inv_tm: TermId,
    _vmem0: TermId,
    vro0: TermId,
    vg: TermId,
    use_inv_ro_eq: bool,
    succ_safe: &[Step],
) -> Result<Step, String> {
    let chkvm = &bundle.chkvm;
    let prov = &chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let num = &bundle.num;
    let vm = &bundle.vm;
    let b = tp.arena().ty_bool();
    let nat = ty_nat(tp.arena_mut());
    let bv = ty_bv64(tp.arena_mut());
    let byte = ty_byte(tp.arena_mut());
    let w32 = ty_word32(tp.arena_mut());
    let prog_ty = ty_prog(tp.arena_mut());
    let inv_ty = ty_cf_inv(tp.arena_mut());
    let regs_ty = tp.arena_mut().ty_fun(nat, bv);
    let mem_ty = tp.arena_mut().ty_fun(nat, byte);
    let vregs = tp.arena_mut().mk_fvar(30, regs_ty);
    let vmem = tp.arena_mut().mk_fvar(31, mem_ty);
    let vro = tp.arena_mut().mk_fvar(32, nat);
    let vi = tp.arena_mut().mk_fvar(33, nat);

    let off = pc * 4;
    let op = code[off];
    let dst = code[off + 1];
    let fa = code[off + 2];
    let fb = code[off + 3];
    let imm16 = u16::from_le_bytes([fa, fb]);
    let pc_tm = mk_cf_num(tp.arena_mut(), pc as u64);

    let mk_halt_nonaccept = |tp: &mut TheoryProof<'_>,
                             inv_sub: TermId,
                             res_tm: TermId,
                             neq_h: Hash,
                             h_step_all: Step|
     -> Result<Step, String> {
        let res_ty = ty_vmres(tp.arena_mut());
        let neq_s = ref_core(core, tp, neq_h)?;
        if let Some(vf) = fuel_opt {
            let i = { let _h71 = ref_core(core, tp, vm.safe_lt_halt_nonaccept)?; tp.inst_term(_h71, vec![(0, prog_ty, prog.term()), (1, nat, vf), (2, nat, pc_tm), (3, inv_ty, inv_sub), (4, b, vg), (5, res_ty, res_tm)]) };
            Ok(tp.mp_many(l, i, &[h_step_all, neq_s]))
        } else {
            let i = { let _h72 = ref_core(core, tp, vm.safe_halt_nonaccept)?; tp.inst_term(_h72, vec![(0, prog_ty, prog.term()), (1, nat, pc_tm), (2, inv_ty, inv_sub), (3, b, vg), (4, res_ty, res_tm)]) };
            Ok(tp.mp_many(l, i, &[h_step_all, neq_s]))
        }
    };

    let mk_cases = |tp: &mut TheoryProof<'_>, cond_lam: TermId, h_pos: Step, h_neg: Step| -> Result<Step, String> {
        if let Some(vf) = fuel_opt {
            let i = { let _h73 = ref_core(core, tp, vm.safe_lt_cases)?; tp.inst_term(_h73, vec![(0, prog_ty, prog.term()), (1, nat, vf), (2, nat, pc_tm), (3, inv_ty, inv_tm), (4, inv_ty, cond_lam), (5, b, vg)]) };
            Ok(tp.mp_many(l, i, &[h_pos, h_neg]))
        } else {
            let i = { let _h74 = ref_core(core, tp, vm.safe_cases)?; tp.inst_term(_h74, vec![(0, prog_ty, prog.term()), (1, nat, pc_tm), (2, inv_ty, inv_tm), (3, inv_ty, cond_lam), (4, b, vg)]) };
            Ok(tp.mp_many(l, i, &[h_pos, h_neg]))
        }
    };

    let mk_step_cont = |tp: &mut TheoryProof<'_>,
                        inv_pre: TermId,
                        next_pc_tm: TermId,
                        h_next_safe: Step,
                        h_step_all: Step,
                        h_pres: Step|
     -> Result<Step, String> {
        let (_, _, step_body) = { let _h75 = tp.forall_elim_many(l, h_step_all, &[vregs, vmem, vro]).concl; dest_eq_res(tp, _h75, "sc") }
            .or_else(|_| {
                // `h_step_all` is `∀regs mem ro. inv_pre regs mem ro ==> VM_STEP_SPEC ... = STEP_CONT ...`
                let imp_s = tp.forall_elim_many(l, h_step_all, &[vregs, vmem, vro]);
                let (_, eq_tm) = dest_app_res(tp, imp_s.concl, "sc imp")?;
                dest_eq_res(tp, eq_tm, "sc eq")
            })?;
        // Extract `(nr_tm, (_, (nm_tm, _)))` from `STEP_CONT (nr, (npc, (nm, ro)))`
        let (_, st_rhs) = dest_app_res(tp, step_body, "sc st")?;
        let (sp1, pc_rest) = dest_app_res(tp, st_rhs, "sc sp1")?;
        let (_, nr_tm) = dest_app_res(tp, sp1, "sc nr")?;
        let (_, mem_ro) = dest_app_res(tp, pc_rest, "sc mr")?;
        let (sp3, _) = dest_app_res(tp, mem_ro, "sc sp3")?;
        let (_, nm_tm) = dest_app_res(tp, sp3, "sc nm")?;
        let f_reg = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nr_tm);
        let f_mem = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nm_tm);
        let f_reg_ty = checker_forge::ty_cf_reg_upd(tp.arena_mut());
        let f_mem_ty = checker_forge::ty_cf_mem_upd(tp.arena_mut());
        let inv_pre_a = mk_app3(tp.arena_mut(), inv_pre, vregs, vmem, vro);
        let bt_r = tp.beta_n(f_reg, &[vregs, vmem, vro]);
        let bt_m = tp.beta_n(f_mem, &[vregs, vmem, vro]);

        // Rewrite `nr_tm` -> `f_reg regs mem ro` and `nm_tm` -> `f_mem regs mem ro` in `h_step_all` & `h_pres`
        let st_step = { let _h76 = tp.forall_elim_many(l, h_step_all, &[vregs, vmem, vro]); let _h77 = tp.assume(inv_pre_a); tp.mp(l, _h76, _h77) };
        let (_, _, srhs) = dest_eq_res(tp, st_step.concl, "sc srhs")?;
        let rw_s = { let _h78 = (nr_tm, tp.sym(bt_r)); let _h79 = (nm_tm, tp.sym(bt_m)); rewrite_subterms(tp, srhs, &[_h78, _h79]) }?;
        let h_step_norm = { let _h81 = { let _h80 = tp.trans(st_step, rw_s); tp.disch(l, inv_pre_a, _h80) }; tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], _h81) };
        let pres_step = { let _h82 = tp.forall_elim_many(l, h_pres, &[vregs, vmem, vro]); let _h83 = tp.assume(inv_pre_a); tp.mp(l, _h82, _h83) };
        let rw_p = { let _h84 = (nr_tm, tp.sym(bt_r)); let _h85 = (nm_tm, tp.sym(bt_m)); rewrite_subterms(tp, pres_step.concl, &[_h84, _h85]) }?;
        let h_pres_norm = { let _h87 = { let _h86 = tp.eq_mp(rw_p, pres_step); tp.disch(l, inv_pre_a, _h86) }; tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], _h87) };

        if let Some(vf) = fuel_opt {
            let i = { let _h88 = ref_core(core, tp, vm.safe_lt_step_cont)?; tp.inst_term(_h88, vec![
                    (0, prog_ty, prog.term()),
                    (1, nat, vf),
                    (2, nat, pc_tm),
                    (3, nat, next_pc_tm),
                    (4, inv_ty, inv_pre),
                    (5, inv_ty, inv_tm),
                    (6, b, vg),
                    (7, f_reg_ty, f_reg),
                    (8, f_mem_ty, f_mem),
                ]) };
            Ok(tp.mp_many(l, i, &[h_step_norm, h_pres_norm, h_next_safe]))
        } else {
            let i = { let _h89 = ref_core(core, tp, vm.safe_step_cont)?; tp.inst_term(_h89, vec![
                    (0, prog_ty, prog.term()),
                    (1, nat, pc_tm),
                    (2, nat, next_pc_tm),
                    (3, inv_ty, inv_pre),
                    (4, inv_ty, inv_tm),
                    (5, b, vg),
                    (6, f_reg_ty, f_reg),
                    (7, f_mem_ty, f_mem),
                ]) };
            Ok(tp.mp_many(l, i, &[h_step_norm, h_pres_norm, h_next_safe]))
        }
    };

    match op {
        OP_HALT => {
            if dst == 1 {
                return Err(format!("prove_single_pc_inv: unexpected HALT 1 at pc {pc}"));
            }
            let (res_cid, neq_h) = if dst == 0 {
                (archive_theories::chkvm::C_VM_REJECT, chkvm.vm_reject_neq_accept)
            } else {
                (archive_theories::chkvm::C_VM_FALLBACK, chkvm.vm_fallback_neq_accept)
            };
            let inv_a = mk_app3(tp.arena_mut(), inv_tm, vregs, vmem, vro);
            let step_eq = prove_vm_step_at_pc_norm(
                core, tp, chkvm, num, &bundle.steps, prog, len_cache, pc, vregs, vmem, vro, &[],
            )?;
            let h_all = { let _h90 = tp.disch(l, inv_a, step_eq); tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], _h90) };
            let res_tm = tp.arena_mut().mk_const0(res_cid);
            mk_halt_nonaccept(tp, inv_tm, res_tm, neq_h, h_all)
        }
        OP_JZ => {
            let target_pc = usize::from(imm16);
            let fall_pc = pc + 1;
            let h_taken = succ_safe[0];
            let h_fall = succ_safe[1];
            let pct_tm = mk_cf_num(tp.arena_mut(), target_pc as u64);
            let pcf_tm = mk_cf_num(tp.arena_mut(), fall_pc as u64);
            let rn = mk_cf_num(tp.arena_mut(), u64::from(dst));
            let r_nat = { let _h91 = tp.arena_mut().mk_app(vregs, rn); mk_nat_of_bv64(tp.arena_mut(), _h91) };
            let nz = mk_nat_zero(tp.arena_mut());
            let cond_body = tp.arena_mut().mk_eq_typed(nat, r_nat, nz);
            let cond_lam = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], cond_body);
            let inv_a = mk_app3(tp.arena_mut(), inv_tm, vregs, vmem, vro);
            let cond_a = mk_app3(tp.arena_mut(), cond_lam, vregs, vmem, vro);
            let step_eq = prove_vm_step_at_pc_norm(
                core, tp, chkvm, num, &bundle.steps, prog, len_cache, pc, vregs, vmem, vro, &[],
            )?;
            let bt_c = tp.beta_n(cond_lam, &[vregs, vmem, vro]);
            let (_, _, srhs) = dest_eq_res(tp, step_eq.concl, "jz srhs")?;
            let step_rw = { let _h93 = { let _h92 = (cond_body, tp.sym(bt_c)); rewrite_subterms(tp, srhs, &[_h92]) }?; tp.trans(step_eq, _h93) };
            let h_step = { let _h94 = tp.disch(l, inv_a, step_rw); tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], _h94) };
            let h_t = { let _h97 = { let _h96 = { let _h95 = tp.assume(inv_a); tp.disch(l, cond_a, _h95) }; tp.disch(l, inv_a, _h96) }; tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], _h97) };
            let h_f = { let _h101 = { let _h100 = { let _h98 = mk_c_not(tp.arena_mut(), cond_a); let _h99 = tp.assume(inv_a); tp.disch(l, _h98, _h99) }; tp.disch(l, inv_a, _h100) }; tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], _h101) };
            if let Some(vf) = fuel_opt {
                let i = { let _h102 = ref_core(core, tp, vm.safe_lt_step_jz)?; tp.inst_term(_h102, vec![
                        (0, prog_ty, prog.term()), (1, nat, vf), (2, nat, pc_tm), (3, nat, pct_tm),
                        (4, nat, pcf_tm), (5, inv_ty, inv_tm), (6, inv_ty, cond_lam),
                        (7, inv_ty, inv_tm), (8, inv_ty, inv_tm), (9, b, vg),
                    ]) };
                Ok(tp.mp_many(l, i, &[h_step, h_t, h_f, h_taken, h_fall]))
            } else {
                let i = { let _h103 = ref_core(core, tp, vm.safe_step_jz)?; tp.inst_term(_h103, vec![
                        (0, prog_ty, prog.term()), (1, nat, pc_tm), (2, nat, pct_tm),
                        (3, nat, pcf_tm), (4, inv_ty, inv_tm), (5, inv_ty, cond_lam),
                        (6, inv_ty, inv_tm), (7, inv_ty, inv_tm), (8, b, vg),
                    ]) };
                Ok(tp.mp_many(l, i, &[h_step, h_t, h_f, h_taken, h_fall]))
            }
        }
        OP_LOAD8 | OP_LOAD32 | OP_LOAD64 => {
            let (l_idx, width) = match op {
                OP_LOAD8 => (0usize, 1u32),
                OP_LOAD32 => (1, 4),
                _ => (2, 8),
            };
            let next_pc_tm = mk_cf_num(tp.arena_mut(), (pc + 1) as u64);
            let fa_num = mk_cf_num(tp.arena_mut(), u64::from(fa));
            let r_fa = tp.arena_mut().mk_app(vregs, fa_num);
            let ea_tm = { let _h104 = mk_nat_of_bv64(tp.arena_mut(), r_fa); let _h105 = mk_cf_num(tp.arena_mut(), u64::from(fb)); mk_nat_add(tp.arena_mut(), _h104, _h105) };
            let inb_num = { let _h107 = { let _h106 = mk_cf_num(tp.arena_mut(), u64::from(width)); mk_nat_add(tp.arena_mut(), ea_tm, _h106) }; let _h108 = tp.arena_mut().mk_const0(C_VM_MEM_BYTES); mk_nat_le(tp.arena_mut(), _h107, _h108) };
            let cond_lam = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], inb_num);
            let inv_a = mk_app3(tp.arena_mut(), inv_tm, vregs, vmem, vro);
            let cond_a = mk_app3(tp.arena_mut(), cond_lam, vregs, vmem, vro);
            let inv_pos = { let _h109 = mk_c_and(tp.arena_mut(), inv_a, cond_a); mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], _h109) };
            let inv_neg = { let _h111 = { let _h110 = mk_c_not(tp.arena_mut(), cond_a); mk_c_and(tp.arena_mut(), inv_a, _h110) }; mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], _h111) };
            let inv_pos_a = mk_app3(tp.arena_mut(), inv_pos, vregs, vmem, vro);
            let inv_neg_a = mk_app3(tp.arena_mut(), inv_neg, vregs, vmem, vro);

            // Pos branch (in-bounds -> StepCont preserving mem, ro!)
            let h_pos = {
                let a_pos = tp.assume(inv_pos_a);
                let cj = { let _h112 = tp.beta_n(inv_pos, &[vregs, vmem, vro]); tp.eq_mp(_h112, a_pos) };
                let h_inv = tp.conj_l(l, cj);
                let h_inb = { let _h113 = tp.beta_n(cond_lam, &[vregs, vmem, vro]); let _h114 = tp.conj_r(l, cj); tp.eq_mp(_h113, _h114) };
                let step_eq = prove_vm_step_at_pc_norm(
                    core, tp, chkvm, num, &bundle.steps, prog, len_cache, pc, vregs, vmem, vro, &[h_inb],
                )?;
                let (_, _, srhs) = dest_eq_res(tp, step_eq.concl, "ld srhs")?;
                let (_, st_r) = dest_app_res(tp, srhs, "ld st")?;
                let (sp1, _) = dest_app_res(tp, st_r, "ld sp1")?;
                let (_, nr_tm) = dest_app_res(tp, sp1, "ld nr")?;
                let h_step_all = { let _h115 = tp.disch(l, inv_pos_a, step_eq); tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], _h115) };
                // `inv_tm` does not depend on `regs`!
                let bt_in = tp.beta_n(inv_tm, &[vregs, vmem, vro]);
                let bt_out = tp.beta_n(inv_tm, &[nr_tm, vmem, vro]);
                let h_inv_nr = { let _h116 = tp.eq_mp(bt_in, h_inv); tp.eq_mp_rev(bt_out, _h116) };
                let h_pres = { let _h117 = tp.disch(l, inv_pos_a, h_inv_nr); tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], _h117) };
                mk_step_cont(tp, inv_pos, next_pc_tm, succ_safe[0], h_step_all, h_pres)?
            };

            // Neg branch (OOB -> StepHalt VM_TRAP!)
            let h_neg = {
                let a_neg = tp.assume(inv_neg_a);
                let cj = { let _h118 = tp.beta_n(inv_neg, &[vregs, vmem, vro]); tp.eq_mp(_h118, a_neg) };
                let h_ncond = tp.conj_r(l, cj);
                let bt_c = tp.beta_n(cond_lam, &[vregs, vmem, vro]);
                let h_ninb_num = {
                    let a_i = tp.assume(inb_num);
                    { let _h120 = { let _h119 = tp.eq_mp_rev(bt_c, a_i); tp.not_elim(l, h_ncond, _h119) }; tp.not_intro(l, inb_num, _h120) }
                };
                let (word_bytes, fetch_w32) = prog.prove_fetch(core, tp, chkvm, num, len_cache, pc)?;
                let plen_eq = prog.prove_len(core, tp, chkvm, num, len_cache)?;
                let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
                let pc_lt_n = prove_cf_lt(tp, prov, num, pc as u64, (code.len() / 4) as u64)?;
                let r_pc = tp.refl(pc_tm);
                let pc_lt_plen = { let _h121 = tp.app2_eq(lt_c, r_pc, plen_eq); tp.eq_mp_rev(_h121, pc_lt_n) };
                let (_, _, w_tm) = dest_eq_res(tp, fetch_w32.concl, "ld fetch")?;
                let w_pair = prove_cf_word32_unpack(tp, num, word_bytes);
                let [eb0, _eb1, eb2, eb3] = unpack_word32_byte_eqs(tp, l, w_pair)?;
                let btn_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_BYTE_TO_NAT);
                let op_b = tp.app_eq(btn_c, eb0);
                let op_n = prove_cf_byte_to_nat(tp, prov, num, op);
                let op_eq = tp.trans(op_b, op_n);
                let fa_b = tp.app_eq(btn_c, eb2);
                let fa_n = prove_cf_byte_to_nat(tp, prov, num, fa);
                let fa_eq = tp.trans(fa_b, fa_n);
                let fb_b = tp.app_eq(btn_c, eb3);
                let fb_n = prove_cf_byte_to_nat(tp, prov, num, fb);
                let fb_eq = tp.trans(fb_b, fb_n);
                // Rewrite raw word fields -> num to match `h_ninb_num`
                let rep_c = tp.arena_mut().mk_const0(C_REP_BV64);
                let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
                let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
                let r_vr = tp.refl(vregs);
                let ra_eq = { let _h122 = tp.mk_comb(r_vr, fa_eq); tp.app_eq(rep_c, _h122) };
                let ea_eq = tp.app2_eq(add_c, ra_eq, fb_eq);
                let w_eq = prove_cf_unary_eq_num(tp, prov, num, width);
                let end_eq = tp.app2_eq(add_c, ea_eq, w_eq);
                let cap_tm = tp.arena_mut().mk_const0(C_VM_MEM_BYTES);
                let r_cap = tp.refl(cap_tm);
                let inb_rw = tp.app2_eq(le_c, end_eq, r_cap);
                let (_, inb_raw, _) = dest_eq_res(tp, inb_rw.concl, "ld inb_raw")?;
                let h_ninb_raw = {
                    let a_r = tp.assume(inb_raw);
                    { let _h124 = { let _h123 = tp.eq_mp(inb_rw, a_r); tp.not_elim(l, h_ninb_num, _h123) }; tp.not_intro(l, inb_raw, _h124) }
                };
                let tr_i = { let _h125 = ref_core(core, tp, helpers.step_load_trap[l_idx])?; tp.inst_term(_h125, vec![(0, prog_ty, prog.term()), (1, nat, pc_tm), (2, w32, w_tm), (3, regs_ty, vregs), (4, mem_ty, vmem), (5, nat, vro)]) };
                let st_trap = tp.mp_many(l, tr_i, &[pc_lt_plen, fetch_w32, op_eq, h_ninb_raw]);
                let h_all = { let _h126 = tp.disch(l, inv_neg_a, st_trap); tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], _h126) };
                let trap_tm = tp.arena_mut().mk_const0(C_VM_TRAP);
                mk_halt_nonaccept(tp, inv_neg, trap_tm, chkvm.vm_trap_neq_accept, h_all)?
            };

            mk_cases(tp, cond_lam, h_pos, h_neg)
        }
        OP_STORE64 => {
            if !use_inv_ro_eq {
                return Err(format!("unexpected STORE64 at pc {pc} under InvMemRo"));
            }
            let next_pc_tm = mk_cf_num(tp.arena_mut(), (pc + 1) as u64);
            let fa_num = mk_cf_num(tp.arena_mut(), u64::from(fa));
            let r_fa = tp.arena_mut().mk_app(vregs, fa_num);
            let ea_tm = { let _h127 = mk_nat_of_bv64(tp.arena_mut(), r_fa); let _h128 = mk_cf_num(tp.arena_mut(), u64::from(fb)); mk_nat_add(tp.arena_mut(), _h127, _h128) };
            let inb_num = { let _h130 = { let _h129 = mk_cf_num(tp.arena_mut(), 8); mk_nat_add(tp.arena_mut(), ea_tm, _h129) }; let _h131 = tp.arena_mut().mk_const0(C_VM_MEM_BYTES); mk_nat_le(tp.arena_mut(), _h130, _h131) };
            let nro_num = mk_nat_le(tp.arena_mut(), vro, ea_tm);
            let ok_num = mk_c_and(tp.arena_mut(), inb_num, nro_num);
            let cond_lam = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], ok_num);
            let inv_a = mk_app3(tp.arena_mut(), inv_tm, vregs, vmem, vro);
            let cond_a = mk_app3(tp.arena_mut(), cond_lam, vregs, vmem, vro);
            let inv_pos = { let _h132 = mk_c_and(tp.arena_mut(), inv_a, cond_a); mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], _h132) };
            let inv_neg = { let _h134 = { let _h133 = mk_c_not(tp.arena_mut(), cond_a); mk_c_and(tp.arena_mut(), inv_a, _h133) }; mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], _h134) };
            let inv_pos_a = mk_app3(tp.arena_mut(), inv_pos, vregs, vmem, vro);
            let inv_neg_a = mk_app3(tp.arena_mut(), inv_neg, vregs, vmem, vro);

            // Pos branch (inb /\ ro <= ea -> STORE64 preserves inv_ro_eq via `ram.mem_store64_preserves_ro`!)
            let h_pos = {
                let a_pos = tp.assume(inv_pos_a);
                let cj = { let _h135 = tp.beta_n(inv_pos, &[vregs, vmem, vro]); tp.eq_mp(_h135, a_pos) };
                let h_inv = tp.conj_l(l, cj);
                let h_ok = { let _h136 = tp.beta_n(cond_lam, &[vregs, vmem, vro]); let _h137 = tp.conj_r(l, cj); tp.eq_mp(_h136, _h137) };
                let h_inb = tp.conj_l(l, h_ok);
                let h_nro = tp.conj_r(l, h_ok);
                let step_eq = prove_vm_step_at_pc_norm(
                    core, tp, chkvm, num, &bundle.steps, prog, len_cache, pc, vregs, vmem, vro, &[h_inb, h_nro],
                )?;
                let (_, _, srhs) = dest_eq_res(tp, step_eq.concl, "st64 srhs")?;
                let (_, st_r) = dest_app_res(tp, srhs, "st64 st")?;
                let (_, pc_r) = dest_app_res(tp, st_r, "st64 pcr")?;
                let (_, mr_r) = dest_app_res(tp, pc_r, "st64 mr")?;
                let (sp3, _) = dest_app_res(tp, mr_r, "st64 sp3")?;
                let (_, nm_tm) = dest_app_res(tp, sp3, "st64 nm")?;
                let (_, val_tm) = dest_app_res(tp, nm_tm, "st64 val")?;
                let h_step_all = { let _h138 = tp.disch(l, inv_pos_a, step_eq); tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], _h138) };

                let cj_inv = { let _h139 = tp.beta_n(inv_tm, &[vregs, vmem, vro]); tp.eq_mp(_h139, h_inv) };
                let h_all_ro = tp.conj_l(l, cj_inv);
                let h_ro_eq = tp.conj_r(l, cj_inv); // vro = vro0
                // Rewrite `vro <= ea_tm` -> `vro0 <= ea_tm`
                let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
                let h_ro0_le_ea = { let _h141 = { let _h140 = tp.refl(ea_tm); tp.app2_eq(le_c, h_ro_eq, _h140) }; tp.eq_mp(_h141, h_nro) };
                let i_lt_ro0 = mk_nat_lt(tp.arena_mut(), vi, vro0);
                let a_ilt = tp.assume(i_lt_ro0);
                let s64_r = ref_core(core, tp, ram.mem_store64_preserves_ro)?;
                let s64_i = tp.inst_term(
                    s64_r,
                    vec![(0, mem_ty, vmem), (1, nat, ea_tm), (2, nat, val_tm), (3, nat, vi), (4, nat, vro0)],
                );
                let nm_i_eq_m_i = tp.mp_many(l, s64_i, &[h_ro0_le_ea, a_ilt]);
                let m_i_eq_m0_i = { let _h142 = tp.forall_elim(l, h_all_ro, vi); tp.mp(l, _h142, a_ilt) };
                let new_all_ro = { let _h144 = { let _h143 = tp.trans(nm_i_eq_m_i, m_i_eq_m0_i); tp.disch(l, i_lt_ro0, _h143) }; tp.forall_intro(l, 33, nat, _h144) };
                let h_new_inv = { let _h145 = tp.beta_n(inv_tm, &[vregs, nm_tm, vro]); let _h146 = tp.conj(l, new_all_ro, h_ro_eq); tp.eq_mp_rev(_h145, _h146) };
                let h_pres = { let _h147 = tp.disch(l, inv_pos_a, h_new_inv); tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], _h147) };
                mk_step_cont(tp, inv_pos, next_pc_tm, succ_safe[0], h_step_all, h_pres)?
            };

            // Neg branch (~(inb /\ ro <= ea) -> StepHalt VM_TRAP!)
            let h_neg = {
                let a_neg = tp.assume(inv_neg_a);
                let cj = { let _h148 = tp.beta_n(inv_neg, &[vregs, vmem, vro]); tp.eq_mp(_h148, a_neg) };
                let h_ncond = tp.conj_r(l, cj);
                let bt_c = tp.beta_n(cond_lam, &[vregs, vmem, vro]);
                let h_nok_num = {
                    let a_o = tp.assume(ok_num);
                    { let _h150 = { let _h149 = tp.eq_mp_rev(bt_c, a_o); tp.not_elim(l, h_ncond, _h149) }; tp.not_intro(l, ok_num, _h150) }
                };
                let (word_bytes, fetch_w32) = prog.prove_fetch(core, tp, chkvm, num, len_cache, pc)?;
                let plen_eq = prog.prove_len(core, tp, chkvm, num, len_cache)?;
                let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
                let pc_lt_n = prove_cf_lt(tp, prov, num, pc as u64, (code.len() / 4) as u64)?;
                let r_pc = tp.refl(pc_tm);
                let pc_lt_plen = { let _h151 = tp.app2_eq(lt_c, r_pc, plen_eq); tp.eq_mp_rev(_h151, pc_lt_n) };
                let (_, _, w_tm) = dest_eq_res(tp, fetch_w32.concl, "st64 fetch")?;
                let w_pair = prove_cf_word32_unpack(tp, num, word_bytes);
                let [eb0, _eb1, eb2, eb3] = unpack_word32_byte_eqs(tp, l, w_pair)?;
                let btn_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_BYTE_TO_NAT);
                let op_b = tp.app_eq(btn_c, eb0);
                let op_n = prove_cf_byte_to_nat(tp, prov, num, op);
                let op_eq = tp.trans(op_b, op_n);
                let fa_b = tp.app_eq(btn_c, eb2);
                let fa_n = prove_cf_byte_to_nat(tp, prov, num, fa);
                let fa_eq = tp.trans(fa_b, fa_n);
                let fb_b = tp.app_eq(btn_c, eb3);
                let fb_n = prove_cf_byte_to_nat(tp, prov, num, fb);
                let fb_eq = tp.trans(fb_b, fb_n);
                let rep_c = tp.arena_mut().mk_const0(C_REP_BV64);
                let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
                let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
                let and_c = tp.arena_mut().mk_const0(holw_sdk::C_AND);
                let r_vr = tp.refl(vregs);
                let ra_eq = { let _h152 = tp.mk_comb(r_vr, fa_eq); tp.app_eq(rep_c, _h152) };
                let ea_eq = tp.app2_eq(add_c, ra_eq, fb_eq);
                let w_eq = prove_cf_unary_eq_num(tp, prov, num, 8);
                let end_eq = tp.app2_eq(add_c, ea_eq, w_eq);
                let cap_tm = tp.arena_mut().mk_const0(C_VM_MEM_BYTES);
                let r_cap = tp.refl(cap_tm);
                let inb_rw = tp.app2_eq(le_c, end_eq, r_cap);
                let r_vro = tp.refl(vro);
                let nro_rw = tp.app2_eq(le_c, r_vro, ea_eq);
                let ok_rw = tp.app2_eq(and_c, inb_rw, nro_rw);
                let (_, ok_raw, _) = dest_eq_res(tp, ok_rw.concl, "st64 ok_raw")?;
                let h_nok_raw = {
                    let a_r = tp.assume(ok_raw);
                    { let _h154 = { let _h153 = tp.eq_mp(ok_rw, a_r); tp.not_elim(l, h_nok_num, _h153) }; tp.not_intro(l, ok_raw, _h154) }
                };
                let tr_i = { let _h155 = ref_core(core, tp, helpers.step_store64_trap)?; tp.inst_term(_h155, vec![(0, prog_ty, prog.term()), (1, nat, pc_tm), (2, w32, w_tm), (3, regs_ty, vregs), (4, mem_ty, vmem), (5, nat, vro)]) };
                let st_trap = tp.mp_many(l, tr_i, &[pc_lt_plen, fetch_w32, op_eq, h_nok_raw]);
                let h_all = { let _h156 = tp.disch(l, inv_neg_a, st_trap); tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], _h156) };
                let trap_tm = tp.arena_mut().mk_const0(C_VM_TRAP);
                mk_halt_nonaccept(tp, inv_neg, trap_tm, chkvm.vm_trap_neq_accept, h_all)?
            };

            mk_cases(tp, cond_lam, h_pos, h_neg)
        }
        // All other non-trapping ops (`CONST`, `MOV`, `ADD`, `SUB`, `MUL`, `AND`, `OR`, `XOR`, `SHL`, `SHRU`, `EQ`, `LTU`, `JMP`):
        _ => {
            let next_pc = if op == OP_JMP { usize::from(imm16) } else { pc + 1 };
            let next_pc_tm = mk_cf_num(tp.arena_mut(), next_pc as u64);
            let inv_a = mk_app3(tp.arena_mut(), inv_tm, vregs, vmem, vro);
            let step_eq = prove_vm_step_at_pc_norm(
                core, tp, chkvm, num, &bundle.steps, prog, len_cache, pc, vregs, vmem, vro, &[],
            )?;
            let (_, _, srhs) = dest_eq_res(tp, step_eq.concl, "pure srhs")?;
            let (_, st_r) = dest_app_res(tp, srhs, "pure st")?;
            let (sp1, _) = dest_app_res(tp, st_r, "pure sp1")?;
            let (_, nr_tm) = dest_app_res(tp, sp1, "pure nr")?;
            let h_step_all = { let _h157 = tp.disch(l, inv_a, step_eq); tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], _h157) };
            let a_inv = tp.assume(inv_a);
            let bt_in = tp.beta_n(inv_tm, &[vregs, vmem, vro]);
            let bt_out = tp.beta_n(inv_tm, &[nr_tm, vmem, vro]);
            let h_inv_nr = { let _h158 = tp.eq_mp(bt_in, a_inv); tp.eq_mp_rev(bt_out, _h158) };
            let h_pres = { let _h159 = tp.disch(l, inv_a, h_inv_nr); tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], _h159) };
            mk_step_cont(tp, inv_tm, next_pc_tm, succ_safe[0], h_step_all, h_pres)
        }
    }
}

/// Proves `C_CF_SAFE[_LT]` backward across ANY forward DAG `[start_pc .. end_pc)`
/// (automatically chunking every `<= DAG_CHUNK_SIZE` instructions into closed `0x07`
/// `RefThm` lemmas so every `.holb` stays tiny and fast!).
///
/// Precondition: every branch target from `[start_pc .. end_pc)` either lands inside
/// `(pc .. end_pc)`, OR lands at an external PC already present in `ext_safe_pcs`.
#[allow(clippy::too_many_arguments)]
fn prove_dag_range_chunked(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    ram: &CfRamTheorems,
    helpers: &Karm64ProofHelpers,
    compiled: &CompiledChecker,
    start_pc: usize,
    end_pc: usize,
    is_lt: bool,
    use_inv_ro_eq: bool,
    sink_rej_h: Hash,
    sink_fb_h: Option<Hash>,
    ext_targets: &HashMap<usize, Hash>,
    label_prefix: &str,
) -> Result<(Hash, Vec<usize>), String> {
    // Notice: when `is_lt == false`, `ext_targets` maps `pc -> closed theorem Hash` of shape
    // `⊢ C_CF_SAFE P pc inv vg` (with fvars 0=mem0, 1=ro0, 2=vg) OR we pass external targets
    // uniformly as hypotheses of each chunk!
    // Even simpler & 100% uniform for BOTH `is_lt == false` AND `is_lt == true` (loop body!):
    // Each chunk `[c_start .. c_end)` admits a closed theorem:
    //   `⊢ safe(t_1) ==> ... ==> safe(t_k) ==> safe(c_start)`
    // where `{t_1, ..., t_k}` are the unique PCs `>= c_end` (or `== loop_hdr`) jumped to from
    // inside `[c_start .. c_end)` (excluding `pc_reject`/`pc_fallback`, which use `sink_rej_h`!).
    // Wait: a `While` loop body may jump to `t` that is inside `[c_end .. end_pc)`, so we keep
    // a map `proved_chunk_hyps` and chain chunks in a single lightweight final glue theorem!
    //
    // Let's do it EVEN CLEANER: sweep `pc` in chunks `[c_start .. c_end)` backward from `end_pc`
    // down to `start_pc`. For EVERY PC `p` in `[start_pc .. end_pc)` that is referenced as a
    // jump target from an earlier chunk, admit `chunk_thm[c_start]`!
    // Better yet: if we only need `safe(start_pc)` from `{safe(t) | t in ext_pcs}`, we simply
    // compute the set of chunk boundaries (every `DAG_CHUNK_SIZE` PCs, plus any PC targeted by
    // a jump from `< pc`? No — if a jump inside chunk `A` targets `t` inside chunk `B > A`,
    // then `t` MUST be exported from chunk `B`!).
    // So if we admit one theorem per chunk `c` proving `CONJ_{p in needed_from_c} safe(p)`
    // from `{safe(t) | t in deps_of_c}`, EVERY cross-chunk forward jump is handled seamlessly!

    let code = &compiled.code;
    let pc_rej = compiled.pc_reject.map(usize::from);
    let pc_fb = compiled.pc_fallback.map(usize::from);

    // Build chunk boundaries covering `[start_pc .. end_pc)`.
    let mut bounds = Vec::new();
    let mut cur = start_pc;
    while cur < end_pc {
        bounds.push(cur);
        cur = (cur + DAG_CHUNK_SIZE).min(end_pc);
    }
    bounds.push(end_pc);
    let n_chunks = bounds.len() - 1;

    let chunk_of = |pc: usize| -> Option<usize> {
        if pc < start_pc || pc >= end_pc {
            return None;
        }
        Some((pc - start_pc) / DAG_CHUNK_SIZE)
    };

    // Determine successors of each PC inside `[start_pc .. end_pc)`.
    let succs_of = |pc: usize| -> Vec<usize> {
        let off = pc * 4;
        let op = code[off];
        let imm = usize::from(u16::from_le_bytes([code[off + 2], code[off + 3]]));
        match op {
            OP_HALT => Vec::new(),
            OP_JMP => vec![imm],
            OP_JZ => vec![imm, pc + 1],
            _ => vec![pc + 1],
        }
    };

    // Determine which PCs inside each chunk are needed by earlier chunks (plus `start_pc` in chunk 0).
    let mut exports: Vec<Vec<usize>> = vec![Vec::new(); n_chunks];
    exports[0].push(start_pc);
    for c in 0..n_chunks {
        let cs = bounds[c];
        let ce = bounds[c + 1];
        for pc in cs..ce {
            for s in succs_of(pc) {
                if Some(s) == pc_rej || Some(s) == pc_fb {
                    continue;
                }
                if let Some(sc) = chunk_of(s) {
                    if sc != c && !exports[sc].contains(&s) {
                        exports[sc].push(s);
                    }
                }
            }
        }
    }
    for ex in &mut exports {
        ex.sort_unstable();
    }

    // Admit each chunk theorem `[cs .. ce)` independently (`hyps = 0`, tiny `.holb`!)
    // Returns `(chunk_thm_hash, dep_pcs, exported_pcs)`.
    let mut chunk_records: Vec<(Hash, Vec<usize>, Vec<usize>)> = Vec::with_capacity(n_chunks);
    for c in 0..n_chunks {
        let cs = bounds[c];
        let ce = bounds[c + 1];
        let mut deps = Vec::new();
        for pc in cs..ce {
            for s in succs_of(pc) {
                if Some(s) == pc_rej || Some(s) == pc_fb {
                    continue;
                }
                if s < cs || s >= ce {
                    if !deps.contains(&s) {
                        deps.push(s);
                    }
                }
            }
        }
        deps.sort_unstable();

        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let mem_ty = a.ty_fun(nat, byte);
        let vmem0 = a.mk_fvar(0, mem_ty);
        let vro0 = a.mk_fvar(1, nat);
        let vg = a.mk_fvar(2, b);
        let vf = a.mk_fvar(29, nat);
        let fuel_opt = if is_lt { Some(vf) } else { None };
        let inv_tm = if use_inv_ro_eq {
            mk_inv_ro_eq(&mut a, vmem0, vro0)
        } else {
            mk_inv_mem_ro(&mut a, vmem0, vro0)
        };
        let prog = ProgTreeNode::build(&mut a, code)?;

        let mk_safe_pc = |a: &mut HolArena, p: usize| -> TermId {
            let p_tm = mk_cf_num(a, p as u64);
            if is_lt {
                checker_forge::mk_cf_safe_lt(a, prog.term(), vf, p_tm, inv_tm, vg)
            } else {
                checker_forge::mk_cf_safe(a, prog.term(), p_tm, inv_tm, vg)
            }
        };

        let dep_tms: Vec<TermId> = deps.iter().map(|&p| mk_safe_pc(&mut a, p)).collect();

        let mut tp = TheoryProof::new(&mut a);
        let l = &bundle.chkvm.prov_holw.nat_list.logic;
        let prog_ty = ty_prog(tp.arena_mut());
        let inv_ty = ty_cf_inv(tp.arena_mut());
        let mut len_cache = HashMap::new();
        let mut safe_map: HashMap<usize, Step> = HashMap::new();

        // Populate sink PCs (`pc_reject`, `pc_fallback`)
        if let Some(pr) = pc_rej {
            let s_raw = ref_core(core, &mut tp, sink_rej_h)?;
            let s_fin = if is_lt {
                let pr_tm = mk_cf_num(tp.arena_mut(), pr as u64);
                let slfs = ref_core(core, &mut tp, bundle.vm.safe_lt_from_safe)?;
                let i = tp.inst_term(
                    slfs,
                    vec![(0, prog_ty, prog.term()), (1, nat, vf), (2, nat, pr_tm), (3, inv_ty, inv_tm), (4, b, vg)],
                );
                tp.mp(l, i, s_raw)
            } else {
                s_raw
            };
            safe_map.insert(pr, s_fin);
        }
        if let (Some(pf), Some(fb_h)) = (pc_fb, sink_fb_h) {
            let s_raw = ref_core(core, &mut tp, fb_h)?;
            let s_fin = if is_lt {
                let pf_tm = mk_cf_num(tp.arena_mut(), pf as u64);
                let slfs = ref_core(core, &mut tp, bundle.vm.safe_lt_from_safe)?;
                let i = tp.inst_term(
                    slfs,
                    vec![(0, prog_ty, prog.term()), (1, nat, vf), (2, nat, pf_tm), (3, inv_ty, inv_tm), (4, b, vg)],
                );
                tp.mp(l, i, s_raw)
            } else {
                s_raw
            };
            safe_map.insert(pf, s_fin);
        }
        for (&dp, &dtm) in deps.iter().zip(dep_tms.iter()) {
            safe_map.insert(dp, tp.assume(dtm));
        }

        // Sweep backward across `[cs .. ce)`!
        for pc in (cs..ce).rev() {
            let succs = succs_of(pc);
            let mut s_steps = Vec::with_capacity(succs.len());
            for s in succs {
                let st = *safe_map
                    .get(&s)
                    .ok_or_else(|| format!("{label_prefix} chunk {c}: missing succ {s} for pc {pc}"))?;
                s_steps.push(st);
            }
            let cur_s = prove_single_pc_inv(
                core,
                &mut tp,
                bundle,
                ram,
                helpers,
                &prog,
                &mut len_cache,
                code,
                pc,
                fuel_opt,
                inv_tm,
                vmem0,
                vro0,
                vg,
                use_inv_ro_eq,
                &s_steps,
            )?;
            safe_map.insert(pc, cur_s);
        }

        // Build conjunction of `exports[c]`
        let ex_pcs = &exports[c];
        let mut concl_s = *safe_map
            .get(&ex_pcs[ex_pcs.len() - 1])
            .ok_or("missing last export")?;
        for &ep in ex_pcs[..ex_pcs.len() - 1].iter().rev() {
            let es = *safe_map.get(&ep).ok_or("missing export")?;
            concl_s = tp.conj(l, es, concl_s);
        }
        let _ = tp.disch_many(l, &dep_tms, concl_s);
        let ch_h = admit_tp(core, &tp, &format!("{label_prefix}_c{c}_{cs}_{ce}"))?;
        chunk_records.push((ch_h, deps, ex_pcs.clone()));
    }

    // Glue all chunks together in ONE tiny theorem:
    // `⊢ (ext_deps...) ==> C_CF_SAFE[_LT] P start_pc inv_tm vg`!
    let mut ext_deps = Vec::new();
    for (_, deps, _) in &chunk_records {
        for &d in deps {
            if chunk_of(d).is_none() && !ext_targets.contains_key(&d) && !ext_deps.contains(&d) {
                ext_deps.push(d);
            }
        }
    }
    ext_deps.sort_unstable();

    let mut a = TheoryArena::new();
    register_cf_vm_sigs(&mut a);
    let b = a.ty_bool();
    let nat = ty_nat(&mut a);
    let byte = ty_byte(&mut a);
    let mem_ty = a.ty_fun(nat, byte);
    let vmem0 = a.mk_fvar(0, mem_ty);
    let vro0 = a.mk_fvar(1, nat);
    let vg = a.mk_fvar(2, b);
    let vf = a.mk_fvar(29, nat);
    let inv_tm = if use_inv_ro_eq {
        mk_inv_ro_eq(&mut a, vmem0, vro0)
    } else {
        mk_inv_mem_ro(&mut a, vmem0, vro0)
    };
    let prog = ProgTreeNode::build(&mut a, code)?;
    let mk_safe_pc = |a: &mut HolArena, p: usize| -> TermId {
        let p_tm = mk_cf_num(a, p as u64);
        if is_lt {
            checker_forge::mk_cf_safe_lt(a, prog.term(), vf, p_tm, inv_tm, vg)
        } else {
            checker_forge::mk_cf_safe(a, prog.term(), p_tm, inv_tm, vg)
        }
    };
    let ext_dep_tms: Vec<TermId> = ext_deps.iter().map(|&p| mk_safe_pc(&mut a, p)).collect();

    let mut tp = TheoryProof::new(&mut a);
    let l = &bundle.chkvm.prov_holw.nat_list.logic;
    let mut resolved: HashMap<usize, Step> = HashMap::new();
    for (&ep, &eh) in ext_targets {
        resolved.insert(ep, ref_core(core, &mut tp, eh)?);
    }
    for (&ep, &etm) in ext_deps.iter().zip(ext_dep_tms.iter()) {
        resolved.insert(ep, tp.assume(etm));
    }
    for (ch_h, deps, ex_pcs) in chunk_records.iter().rev() {
        let ch_s = ref_core(core, &mut tp, *ch_h)?;
        let mut args = Vec::with_capacity(deps.len());
        for &d in deps {
            args.push(*resolved.get(&d).ok_or_else(|| format!("glue missing dep {d}"))?);
        }
        let mut conj_out = tp.mp_many(l, ch_s, &args);
        for (i, &ep) in ex_pcs.iter().enumerate() {
            if i + 1 == ex_pcs.len() {
                resolved.insert(ep, conj_out);
            } else {
                resolved.insert(ep, tp.conj_l(l, conj_out));
                conj_out = tp.conj_r(l, conj_out);
            }
        }
    }
    let _res = *resolved.get(&start_pc).ok_or("glue missing start_pc")?;
    let _ = tp.disch_many(l, &ext_dep_tms, _res);
    let h = admit_tp(core, &tp, &format!("{label_prefix}_glued"))?;
    Ok((h, ext_deps))
}

/// Admits the closed sink theorem `⊢ C_CF_SAFE P sink_pc inv_tm vg` (with fvars 0=mem0, 1=ro0, 2=vg).
#[allow(clippy::too_many_arguments)]
fn admit_inv_sink(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    ram: &CfRamTheorems,
    helpers: &Karm64ProofHelpers,
    code: &[u8],
    sink_pc: usize,
    use_inv_ro_eq: bool,
    label: &str,
) -> Result<Hash, String> {
    let mut a = TheoryArena::new();
    register_cf_vm_sigs(&mut a);
    let b = a.ty_bool();
    let nat = ty_nat(&mut a);
    let byte = ty_byte(&mut a);
    let mem_ty = a.ty_fun(nat, byte);
    let vmem0 = a.mk_fvar(0, mem_ty);
    let vro0 = a.mk_fvar(1, nat);
    let vg = a.mk_fvar(2, b);
    let inv_tm = if use_inv_ro_eq {
        mk_inv_ro_eq(&mut a, vmem0, vro0)
    } else {
        mk_inv_mem_ro(&mut a, vmem0, vro0)
    };
    let prog = ProgTreeNode::build(&mut a, code)?;
    let mut tp = TheoryProof::new(&mut a);
    let mut len_cache = HashMap::new();
    let _ = prove_single_pc_inv(
        core, &mut tp, bundle, ram, helpers, &prog, &mut len_cache, code, sink_pc, None, inv_tm,
        vmem0, vro0, vg, use_inv_ro_eq, &[],
    )?;
    admit_tp(core, &tp, label)
}

/// Forges the complete, genuine, non-vacuous `K_arm64_eval` `ChkISA` checker:
/// 1. Builds the 5-case ARM64 corpus (`Seats`, `Store`, `DurableStore`, `GuardedDiv`, `CtArx`).
/// 2. Admits `0x303C_xxxx` theory + Rule 5.4 `ctx[0..2]` + mandatory `0x07` non-vacuity disproof.
/// 3. Admits all 5 reflected `C_PROV_HOLW_V2` packages (`ReflectedHolTheorems`).
/// 4. Compiles `K_arm64_eval` (`CheckIR -> ChkISA`) via `CheckerForge`.
/// 5. Synthesizes exact `0x07` `soundness_template(&code)` (`hyps == 0`, `used_axioms <= 0x07`)
///    stepping genuinely backward through Phase 3, all 4 Phase-2 `While` loops, and Phase 1!
pub fn forge_karm64_eval_checker(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    rhol: &ReflectedHolTheorems,
    ram: &CfRamTheorems,
    spec: &LinuxArm64Spec,
) -> Result<Karm64ForgedChecker, String> {
    let chkvm = &bundle.chkvm;
    let prov = &chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let num = &bundle.num;
    let vm = &bundle.vm;
    let hoare = &bundle.hoare;

    // 1. Build 5-case ARM64 corpus + admit 0x303C theory + Rule 5.4 ctx[0..2] + non-vacuity disproof
    let corpus = build_arm64_corpus(spec)?;
    let theory = admit_karm64_theory(core, bundle, spec, &corpus)?;
    let pkg_bundle = admit_karm64_prov_holw_pkgs(core, bundle, rhol, &theory, &corpus)?;

    // 2. Compile `K_arm64_eval` `ChkISA` bytecode
    let ka_compiled = build_karm64_eval_checker(
        &pkg_bundle.shared_sig_ctx_prefix,
        &corpus,
        &pkg_bundle.pkg_bytes,
    )?;
    let compiled = &ka_compiled.compiled;
    let code = &compiled.code;
    let pc_rej = usize::from(compiled.pc_reject.ok_or("missing pc_reject")?);
    let pc_fb = compiled.pc_fallback.map(usize::from);

    // 3. Admit reusable `0x07` trap & RO-invariant helpers + sinks
    let helpers = admit_karm64_proof_helpers(core, bundle)?;
    let sink_rej_ro = admit_inv_sink(core, bundle, ram, &helpers, code, pc_rej, true, "karm64_sink_rej_ro")?;
    let sink_fb_ro = match pc_fb {
        Some(pf) => Some(admit_inv_sink(core, bundle, ram, &helpers, code, pf, true, "karm64_sink_fb_ro")?),
        None => None,
    };
    let sink_rej_mr = admit_inv_sink(core, bundle, ram, &helpers, code, pc_rej, false, "karm64_sink_rej_mr")?;
    let sink_fb_mr = match pc_fb {
        Some(pf) => Some(admit_inv_sink(core, bundle, ram, &helpers, code, pf, false, "karm64_sink_fb_mr")?),
        None => None,
    };

    let mut synth = ProofSynth::new(compiled.code.clone(), 4);

    // 4. Phase 1 Rule 5.4 `sig_ctx_spec` chunked byte proof (`sig_ctx_start_pc .. sig_ctx_end_pc`)
    let (sig_ctx_proof, sig_ctx_end_pc) = synth.prove_bytes_eq_chunked(
        core,
        bundle,
        ram,
        compiled,
        &ka_compiled.sig_ctx_spec,
        ka_compiled.sig_ctx_start_pc,
        "karm64_sig_ctx",
    )?;

    // 5. Phase 3: Locate and prove all 5 verified corpus `match_br` branches!
    // Each `match_br` has the exact pattern:
    //   `br_start`:   CONST V_T1, 0
    //   `br_start+1`: LOAD32 V_T1, [V_T1 + 128]
    //   `br_start+2`: CONST r_tmp, full_len
    //   `br_start+3`: EQ V_T3, V_T1, r_tmp
    //   `br_start+4`: JZ V_T3, pc_reject
    //   `br_start+5`: <tail_specs[i] via emit_check_bytes_exact_chunked>
    //   `halt1_pc`:   HALT 1
    let last_loop_exit = usize::from(
        compiled
            .loops
            .last()
            .ok_or("expected 4 While loops in K_arm64_eval")?
            .exit_pc,
    );

    // Helper: extracts `P` from `⊢ (P ==> C_CF_SAFE ...) ==> C_CF_SAFE ...`.
    let extract_comb_pred = |tp: &TheoryProof<'_>, comb_step: Step, lbl: &str| -> Result<TermId, String> {
        let (imp1, _) = dest_app_res(tp, comb_step.concl, lbl)?;
        let (_, inner_imp) = dest_app_res(tp, imp1, lbl)?;
        let (imp2, _) = dest_app_res(tp, inner_imp, lbl)?;
        let (_, pred_tm) = dest_app_res(tp, imp2, lbl)?;
        Ok(pred_tm)
    };

    // Helper: unpacks any binary `C_AND` tree into leaves in left-to-right order.
    fn unpack_and_leaves(
        tp: &mut TheoryProof<'_>,
        l: &archive_theories::logic::LogicHashes,
        s: Step,
        out: &mut Vec<Step>,
    ) {
        if let Ok((f1, _rhs)) = dest_app_res(tp, s.concl, "uand1") {
            if let Ok((and_c, _lhs)) = dest_app_res(tp, f1, "uand2") {
                let exp_and = tp.arena_mut().mk_const0(holw_sdk::C_AND);
                if and_c == exp_and {
                    let left = tp.conj_l(l, s);
                    let right = tp.conj_r(l, s);
                    unpack_and_leaves(tp, l, left, out);
                    unpack_and_leaves(tp, l, right, out);
                    return;
                }
            }
        }
        out.push(s);
    }

    // Helper: derives `ro0_tm = (num 136 + C_BYTES_LEN vp) + C_BYTES_LEN vc` from `init_state_unf` + `pack_env_len`.
    let prove_ro0_eq_pack_len = |core: &Core,
                                 tp: &mut TheoryProof<'_>,
                                 vh: TermId,
                                 vp: TermId,
                                 vc: TermId,
                                 env_tm: TermId,
                                 a_lh: Step|
     -> Result<Step, String> {
        let nat = ty_nat(tp.arena_mut());
        let bv = ty_bv64(tp.arena_mut());
        let byte = ty_byte(tp.arena_mut());
        let bytes = ty_bytes_v2(tp.arena_mut());
        let regs_ty = tp.arena_mut().ty_fun(nat, bv);
        let mem_ty = tp.arena_mut().ty_fun(nat, byte);
        let mr_ty = ty_pair(tp.arena_mut(), mem_ty, nat);
        let pmr_ty = ty_pair(tp.arena_mut(), nat, mr_ty);
        let pel_r = ref_core(core, tp, vm.pack_env_len)?;
        let pel_i = tp.inst_term(pel_r, vec![(0, bytes, vh), (1, bytes, vp), (2, bytes, vc)]);
        let is_unf = ref_core(core, tp, vm.init_state_unf)?;
        let is_i = tp.inst_term(is_unf, vec![(0, bytes, env_tm)]);
        let s1_c = tp.arena_mut().mk_const(C_SND, vec![regs_ty, pmr_ty]);
        let s2_c = tp.arena_mut().mk_const(C_SND, vec![nat, mr_ty]);
        let s3_c = tp.arena_mut().mk_const(C_SND, vec![mem_ty, nat]);
        let (_, _, is_rhs) = dest_eq_res(tp, is_i.concl, "is rhs")?;
        let (p1, pmr_v) = dest_app_res(tp, is_rhs, "is pmr")?;
        let (_, regs_v) = dest_app_res(tp, p1, "is regs")?;
        let (p2, mr_v) = dest_app_res(tp, pmr_v, "is mr")?;
        let (_, pc_v) = dest_app_res(tp, p2, "is pc")?;
        let (p3, ro_v) = dest_app_res(tp, mr_v, "is ro")?;
        let (_, mem_v) = dest_app_res(tp, p3, "is mem")?;
        let e1 = { let _h160 = tp.app_eq(s1_c, is_i); let _h161 = tp.snd_pair_step(l, regs_ty, pmr_ty, regs_v, pmr_v); tp.trans(_h160, _h161) };
        let e2 = { let _h162 = tp.app_eq(s2_c, e1); let _h163 = tp.snd_pair_step(l, nat, mr_ty, pc_v, mr_v); tp.trans(_h162, _h163) };
        let e3 = { let _h164 = tp.app_eq(s3_c, e2); let _h165 = tp.snd_pair_step(l, mem_ty, nat, mem_v, ro_v); tp.trans(_h164, _h165) };
        let pel_s = tp.mp(l, pel_i, a_lh);
        Ok(tp.trans(e3, pel_s))
    };

    // Find all 5 `br_start` PCs after `last_loop_exit` (`CONST r_t1, 0; LOAD32 r_t1, [r_t1+128]`).
    struct Phase3Branch {
        case_idx: usize,
        full_len: u64,
        dispatch_start: usize,
        br_start: usize,
        tail_start: usize,
        halt1_pc: usize,
        tail_proof: checker_forge::ChunkedBytesProof,
    }
    let mut phase3_branches = Vec::with_capacity(corpus.len());
    let mut dispatch_start = last_loop_exit;
    for &(case_idx, full_len, ref tail_spec) in &ka_compiled.tail_specs {
        let br_start = (dispatch_start..compiled.n_instrs.saturating_sub(5))
            .find(|&pc| {
                let op0 = code[pc * 4];
                let dst0 = code[pc * 4 + 1];
                let imm0 = u16::from_le_bytes([code[pc * 4 + 2], code[pc * 4 + 3]]);
                let op1 = code[(pc + 1) * 4];
                let dst1 = code[(pc + 1) * 4 + 1];
                let fa1 = code[(pc + 1) * 4 + 2];
                let fb1 = code[(pc + 1) * 4 + 3];
                op0 == OP_CONST
                    && imm0 == 0
                    && op1 == OP_LOAD32
                    && dst1 == dst0
                    && fa1 == dst0
                    && fb1 == OFF_CLAIM_LEN
            })
            .ok_or_else(|| format!("could not locate Phase-3 match_br for case {case_idx}"))?;
        let tail_start = br_start + 5;
        let (tail_proof, halt1_pc) = synth.prove_bytes_eq_chunked(
            core,
            bundle,
            ram,
            compiled,
            tail_spec,
            tail_start,
            &format!("karm64_tail_{case_idx}"),
        )?;
        if code[halt1_pc * 4] != OP_HALT || code[halt1_pc * 4 + 1] != 1 {
            return Err(format!(
                "case {case_idx}: expected HALT 1 at {halt1_pc}, got ({}, {})",
                code[halt1_pc * 4],
                code[halt1_pc * 4 + 1]
            ));
        }
        phase3_branches.push(Phase3Branch {
            case_idx,
            full_len,
            dispatch_start,
            br_start,
            tail_start,
            halt1_pc,
            tail_proof,
        });
        dispatch_start = halt1_pc + 1;
    }
    let final_reject_pc = dispatch_start;
    if code[final_reject_pc * 4] != OP_HALT || code[final_reject_pc * 4 + 1] != 0 {
        return Err(format!(
            "expected final HALT 0 at {final_reject_pc}, got ({}, {})",
            code[final_reject_pc * 4],
            code[final_reject_pc * 4 + 1]
        ));
    }

    // 5a. For each corpus case `i`, prove TWO compact `0x07` theorems:
    //   (i) `prov_from_bytes[i]` (O(L) peeling via `peel_head`/`shift_step`/`head_byte`/`peel_nil`):
    //       `⊢ len_h_128 ==> C_BYTES_LEN vp = num(full_len) ==> PreBytes(mem0) ==> TailBytes(mem0) ==> C_PROV_HOLW_V2 vp`
    //   (ii) `branch_safe[i]` at `br_start`:
    //       `⊢ len_h_128 ==> len_env_le ==> PreBytes(mem0) ==> C_CF_SAFE P br_start (inv_ro_eq mem0 ro0) (C_PROV_HOLW_V2 vp)`
    let prefix = &pkg_bundle.shared_sig_ctx_prefix;
    let prefix_len = prefix.len() as u64;
    let mut branch_safe_thms: Vec<Hash> = Vec::with_capacity(phase3_branches.len());

    for br in &phase3_branches {
        let case_idx = br.case_idx;
        let full_pkg = &pkg_bundle.pkg_bytes[case_idx];
        let full_len = br.full_len;
        let tail_bytes = &full_pkg[prefix.len()..];
        let prov_h = pkg_bundle.prov_holw_thms[case_idx];

        // (i) Admit `karm64_prov_from_bytes_{case_idx}` (NO `ProgTreeNode` in this `.holb`!)
        let prov_from_bytes_h = {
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
            let env_tm = mk_pack_env(&mut a, vh, vp, vc);
            let st0 = { let _h455 = a.mk_const0(C_VM_INIT_STATE); a.mk_app(_h455, env_tm) };
            let s1 = mk_snd(&mut a, regs_ty, pmr_ty, st0);
            let s2 = mk_snd(&mut a, nat, mr_ty, s1);
            let mem0_tm = mk_fst(&mut a, mem_ty, nat, s2);
            let ro0_tm = mk_snd(&mut a, mem_ty, nat, s2);
            let goal_tm = mk_prov_holw_v2(&mut a, vp);
            let bl_c = a.mk_const0(C_BYTES_LEN);
            let len_h_128 = { let _h456 = a.mk_app(bl_c, vh); let _h457 = a.mk_const0(C_N128); a.mk_eq_typed(nat, _h456, _h457) };
            let len_p_eq = { let _h458 = a.mk_app(bl_c, vp); let _h459 = mk_cf_num(&mut a, full_len); a.mk_eq_typed(nat, _h458, _h459) };

            let mut tp = TheoryProof::new(&mut a);
            let sig_c_r = ref_core(core, &mut tp, sig_ctx_proof.combined_thm)?;
            let sig_c_i = tp.inst_term(sig_c_r, vec![(0, mem_ty, mem0_tm), (1, nat, ro0_tm), (2, b, goal_tm)]);
            let h_pre_tm = extract_comb_pred(&tp, sig_c_i, "pfb pre")?;
            let tail_c_r = ref_core(core, &mut tp, br.tail_proof.combined_thm)?;
            let tail_c_i = tp.inst_term(tail_c_r, vec![(0, mem_ty, mem0_tm), (1, nat, ro0_tm), (2, b, goal_tm)]);
            let h_tail_m0_tm = extract_comb_pred(&tp, tail_c_i, "pfb tail")?;

            let a_lh = tp.assume(len_h_128);
            let a_lp = tp.assume(len_p_eq);
            let a_pre = tp.assume(h_pre_tm);
            let a_tail = tp.assume(h_tail_m0_tm);

            let mut m0_eqs = Vec::with_capacity(full_pkg.len());
            unpack_and_leaves(&mut tp, l, a_pre, &mut m0_eqs);
            unpack_and_leaves(&mut tp, l, a_tail, &mut m0_eqs);
            if m0_eqs.len() != full_pkg.len() {
                return Err(format!(
                    "case {case_idx}: unpacked {} byte eqs, expected {}",
                    m0_eqs.len(),
                    full_pkg.len()
                ));
            }

            // Convert each `mem0 (num (136+k)) = byte_lit(b_k)` into `SND (C_LIST_NTH vp (num k)) = byte_lit(b_k)`!
            let pe_pkg = ref_core(core, &mut tp, vm.pack_env_pkg_byte)?;
            let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
            let mut nth_eqs = Vec::with_capacity(full_pkg.len());
            for (k, &m0_eq_b) in m0_eqs.iter().enumerate() {
                let nk = mk_cf_num(tp.arena_mut(), k as u64);
                let k_lt_full = prove_cf_lt(&mut tp, prov, num, k as u64, full_len)?;
                let k_lt_vp = { let _h167 = { let _h166 = tp.refl(nk); tp.app2_eq(lt_c, _h166, a_lp) }; tp.eq_mp_rev(_h167, k_lt_full) };
                let pe_i = tp.inst_term(pe_pkg, vec![(0, bytes, vh), (1, bytes, vp), (2, bytes, vc), (3, nat, nk)]);
                let m0_add_eq_nth = tp.mp_many(l, pe_i, &[a_lh, k_lt_vp]);
                let sum_k = prove_cf_add(&mut tp, prov, num, OFF_PKG_START, k as u64);
                let m0_num_eq_nth = { let _h169 = { let _h168 = tp.app_eq(mem0_tm, sum_k); tp.sym(_h168) }; tp.trans(_h169, m0_add_eq_nth) };
                nth_eqs.push({ let _h170 = tp.sym(m0_num_eq_nth); tp.trans(_h170, m0_eq_b) });
            }

            // Convert `C_BYTES_LEN vp = num(full_len)` -> `C_LIST_LEN vp = num(full_len)` via `C_BYTES_LEN` def!
            let (bl_h, bl_c_concl, _) = lookup_const_def_thm(core, C_BYTES_LEN, tp.arena_mut())?;
            let bl_def = tp.ref_thm_concl(bl_h, bl_c_concl);
            let list_len_vp_eq = { let _h173 = { let _h172 = { let _h171 = tp.refl(vp); tp.mk_comb(bl_def, _h171) }; tp.sym(_h172) }; tp.trans(_h173, a_lp) };

            // Precompute concrete suffix literals `suffixes[k] = mk_bytes_lit(&full_pkg[k..])`
            let mut suffixes = vec![archive_theories::nat_list::mk_nil(tp.arena_mut(), byte); full_pkg.len() + 1];
            for k in (0..full_pkg.len()).rev() {
                let bl = archive_theories::prov_holw_v2::mk_byte_lit(tp.arena_mut(), full_pkg[k]);
                suffixes[k] = archive_theories::nat_list::mk_cons(tp.arena_mut(), byte, bl, suffixes[k + 1]);
            }

            // O(L) byte peeling: derive `vp = suffixes[0]`!
            let peel_nil_r = ref_core(core, &mut tp, helpers.peel_nil)?;
            let peel_head_r = ref_core(core, &mut tp, helpers.peel_head)?;
            let shift_r = ref_core(core, &mut tp, helpers.shift_step)?;
            let head_b_r = ref_core(core, &mut tp, helpers.head_byte)?;
            let az_l = ref_core(core, &mut tp, prov.nat_add_zero)?;
            let nth_c = tp.arena_mut().mk_const(C_LIST_NTH, vec![byte]);
            let snd_c = tp.arena_mut().mk_const(C_SND, vec![b, byte]);
            let vj = tp.arena_mut().mk_fvar(13, nat);
            let u0 = prove_cf_unary_eq_num(&mut tp, prov, num, 0);
            let n0_num = mk_cf_num(tp.arena_mut(), 0);
            let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);

            // Initial shift: `∀j. SND (NTH vp j) = SND (NTH vp (num 0 + j))`
            let h_shift_0 = {
                let zero_add_j = { let _h176 = { let _h174 = tp.sym(u0); let _h175 = tp.refl(vj); tp.app2_eq(add_c, _h174, _h175) }; let _h177 = tp.inst_term(az_l, vec![(0, nat, vj)]); tp.trans(_h176, _h177) };
                let eq_j = { let _h180 = { let _h178 = tp.refl(vp); let _h179 = tp.sym(zero_add_j); tp.app2_eq(nth_c, _h178, _h179) }; tp.app_eq(snd_c, _h180) };
                tp.forall_intro(l, 13, nat, eq_j)
            };

            // Recursive peeling helper (uses distinct fvar ID `100 + k` for each suffix `t_k` so no capture!)
            #[allow(clippy::too_many_arguments)]
            fn peel_rec(
                tp: &mut TheoryProof<'_>,
                prov: &archive_theories::prov_holw_v2::ProvHolwV2Theorems,
                num: &checker_forge::CfNumTheorems,
                peel_nil_r: Step,
                peel_head_r: Step,
                shift_r: Step,
                head_b_r: Step,
                vp: TermId,
                full_pkg: &[u8],
                suffixes: &[TermId],
                nth_eqs: &[Step],
                k: usize,
                cur_s: TermId,
                h_len_cur: Step,   // `C_LIST_LEN cur_s = num(rem)`
                h_shift_cur: Step, // `∀j. SND (NTH cur_s j) = SND (NTH vp (num k + j))`
            ) -> Result<Step, String> {
                let l = &prov.nat_list.logic;
                let b = tp.arena().ty_bool();
                let nat = ty_nat(tp.arena_mut());
                let byte = ty_byte(tp.arena_mut());
                let bytes = ty_bytes_v2(tp.arena_mut());
                let rem = full_pkg.len() - k;
                if rem == 0 {
                    let u0 = prove_cf_unary_eq_num(tp, prov, num, 0);
                    let u0_s = tp.sym(u0);
                    let len_eq_z = tp.trans(h_len_cur, u0_s);
                    let pn_i = tp.inst_term(peel_nil_r, vec![(0, bytes, cur_s)]);
                    return Ok(tp.mp(l, pn_i, len_eq_z));
                }
                let rem_m1 = (rem - 1) as u64;
                let n_rem_m1 = mk_cf_num(tp.arena_mut(), rem_m1);
                let suc_rem = prove_cf_suc(tp, prov, num, rem_m1);
                let suc_rem_s = tp.sym(suc_rem);
                let h_len_suc = tp.trans(h_len_cur, suc_rem_s);

                let nk = mk_cf_num(tp.arena_mut(), k as u64);
                let nk1 = mk_cf_num(tp.arena_mut(), (k + 1) as u64);
                let b0_tm = archive_theories::prov_holw_v2::mk_byte_lit(tp.arena_mut(), full_pkg[k]);
                let hb_i = tp.inst_term(
                    head_b_r,
                    vec![(0, bytes, cur_s), (1, bytes, vp), (2, nat, nk), (3, byte, b0_tm)],
                );
                let h_hd_eq = tp.mp_many(l, hb_i, &[h_shift_cur, nth_eqs[k]]);

                let vt_id = 100 + (k as u32);
                let vt = tp.arena_mut().mk_fvar(vt_id, bytes);
                let vj = tp.arena_mut().mk_fvar(13, nat);
                let len_vt = mk_list_len(tp.arena_mut(), byte, vt);
                let h_t_len_tm = tp.arena_mut().mk_eq_typed(nat, len_vt, n_rem_m1);
                let nth_vt = mk_list_nth(tp.arena_mut(), byte, vt, vj);
                let snd_vt = mk_snd(tp.arena_mut(), b, byte, nth_vt);
                let suc_vj = mk_nat_suc(tp.arena_mut(), vj);
                let nth_cs = mk_list_nth(tp.arena_mut(), byte, cur_s, suc_vj);
                let snd_cs = mk_snd(tp.arena_mut(), b, byte, nth_cs);
                let eq_nth = tp.arena_mut().mk_eq_typed(byte, snd_vt, snd_cs);
                let h_t_nth_tm = mk_c_forall(tp.arena_mut(), 13, nat, eq_nth);
                let a_t_len = tp.assume(h_t_len_tm);
                let a_t_nth = tp.assume(h_t_nth_tm);
                let suc_k = prove_cf_suc(tp, prov, num, k as u64);
                let sh_i = tp.inst_term(
                    shift_r,
                    vec![(0, bytes, vt), (1, bytes, cur_s), (2, bytes, vp), (3, nat, nk), (4, nat, nk1)],
                );
                let h_shift_next = tp.mp_many(l, sh_i, &[a_t_nth, h_shift_cur, suc_k]);
                let t_eq_suf = peel_rec(
                    tp, prov, num, peel_nil_r, peel_head_r, shift_r, head_b_r,
                    vp, full_pkg, suffixes, nth_eqs, k + 1, vt, a_t_len, h_shift_next,
                )?;
                let d_suf = tp.disch_many(l, &[h_t_len_tm, h_t_nth_tm], t_eq_suf);
                let h_cont = tp.forall_intro(l, vt_id, bytes, d_suf);
                let ph_i = tp.inst_term(
                    peel_head_r,
                    vec![(0, bytes, cur_s), (1, nat, n_rem_m1), (2, byte, b0_tm), (3, bytes, suffixes[k + 1])],
                );
                Ok(tp.mp_many(l, ph_i, &[h_len_suc, h_hd_eq, h_cont]))
            }

            let vp_eq_lit = peel_rec(
                &mut tp, prov, num, peel_nil_r, peel_head_r, shift_r, head_b_r,
                vp, full_pkg, &suffixes, &nth_eqs, 0, vp, list_len_vp_eq, h_shift_0,
            )?;
            let _ = (n0_num, prove_bytes_lit_len, prove_bytes_lit_nth_snd, mk_bytes_lit);
            let h_prov_lit = ref_core(core, &mut tp, prov_h)?;
            let pv_c = tp.arena_mut().mk_const0(C_PROV_HOLW_V2);
            let ap_pv = tp.app_eq(pv_c, vp_eq_lit);
            let h_prov_vp = tp.eq_mp_rev(ap_pv, h_prov_lit);
            let _ = tp.disch_many(l, &[len_h_128, len_p_eq, h_pre_tm, h_tail_m0_tm], h_prov_vp);
            admit_tp(core, &tp, &format!("karm64_prov_from_bytes_{case_idx}"))?
        };

        // (ii) Admit `karm64_tail_start_{case_idx}` at `br.tail_start` under `inv_ro_l32`!
        let tail_start_safe_h = {
            let mut a = TheoryArena::new();
            register_cf_vm_sigs(&mut a);
            let b = a.ty_bool();
            let nat = ty_nat(&mut a);
            let bv = ty_bv64(&mut a);
            let byte = ty_byte(&mut a);
            let bytes = ty_bytes_v2(&mut a);
            let prog_ty = ty_prog(&mut a);
            let inv_ty = ty_cf_inv(&mut a);
            let regs_ty = a.ty_fun(nat, bv);
            let mem_ty = a.ty_fun(nat, byte);
            let mr_ty = ty_pair(&mut a, mem_ty, nat);
            let pmr_ty = ty_pair(&mut a, nat, mr_ty);
            let vh = a.mk_fvar(0, bytes);
            let vp = a.mk_fvar(1, bytes);
            let vc = a.mk_fvar(2, bytes);
            let vregs = a.mk_fvar(30, regs_ty);
            let vmem = a.mk_fvar(31, mem_ty);
            let vro = a.mk_fvar(32, nat);
            let vf = a.mk_fvar(40, nat);
            let env_tm = mk_pack_env(&mut a, vh, vp, vc);
            let st0 = { let _h460 = a.mk_const0(C_VM_INIT_STATE); a.mk_app(_h460, env_tm) };
            let s1 = mk_snd(&mut a, regs_ty, pmr_ty, st0);
            let s2 = mk_snd(&mut a, nat, mr_ty, s1);
            let mem0_tm = mk_fst(&mut a, mem_ty, nat, s2);
            let ro0_tm = mk_snd(&mut a, mem_ty, nat, s2);
            let inv_ro = mk_inv_ro_eq(&mut a, mem0_tm, ro0_tm);
            let goal_tm = mk_prov_holw_v2(&mut a, vp);
            let bl_c = a.mk_const0(C_BYTES_LEN);
            let len_h_128 = { let _h461 = a.mk_app(bl_c, vh); let _h462 = a.mk_const0(C_N128); a.mk_eq_typed(nat, _h461, _h462) };
            let len_env_le = { let _h463 = a.mk_app(bl_c, env_tm); let _h464 = a.mk_const0(C_MAX_CHK_ENV); mk_nat_le(&mut a, _h463, _h464) };
            let n128_tm = mk_cf_num(&mut a, 128);
            let n_full = mk_cf_num(&mut a, full_len);
            let l32_128 = { let _h465 = a.mk_const0(C_MEM_LOAD32); mk_app2(&mut a, _h465, mem0_tm, n128_tm) };
            let eq_l32_full = a.mk_eq_typed(nat, l32_128, n_full);
            let inv_ro_l32 = {
                let iro_a = mk_app3(&mut a, inv_ro, vregs, vmem, vro);
                { let _h466 = mk_c_and(&mut a, iro_a, eq_l32_full); mk_lam_many(&mut a, &[(30, regs_ty), (31, mem_ty), (32, nat)], _h466) }
            };
            let prog = ProgTreeNode::build(&mut a, code)?;

            let mut tp = TheoryProof::new(&mut a);
            let sig_c_r = ref_core(core, &mut tp, sig_ctx_proof.combined_thm)?;
            let sig_c_i = tp.inst_term(sig_c_r, vec![(0, mem_ty, mem0_tm), (1, nat, ro0_tm), (2, b, goal_tm)]);
            let h_pre_tm = extract_comb_pred(&tp, sig_c_i, "ts pre")?;
            let a_lh = tp.assume(len_h_128);
            let a_env_le = tp.assume(len_env_le);
            let a_pre = tp.assume(h_pre_tm);
            let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
            let le_c = tp.arena_mut().mk_const0(C_NAT_LE);

            let ro0_eq_len = prove_ro0_eq_pack_len(core, &mut tp, vh, vp, vc, env_tm, a_lh)?;

            let iro_l32_a = mk_app3(tp.arena_mut(), inv_ro_l32, vregs, vmem, vro);
            let a_il = tp.assume(iro_l32_a);
            let p_il = { let _h181 = tp.beta_n(inv_ro_l32, &[vregs, vmem, vro]); tp.eq_mp(_h181, a_il) };
            let p_iro = tp.conj_l(l, p_il);
            let p_eq_l32 = tp.conj_r(l, p_il);
            let p_iro_b = { let _h182 = tp.beta_n(inv_ro, &[vregs, vmem, vro]); tp.eq_mp(_h182, p_iro) };
            let p_all_ro = tp.conj_l(l, p_iro_b);
            let p_eq_ro = tp.conj_r(l, p_iro_b);

            let pcl = ref_core(core, &mut tp, vm.pack_env_load32_claim_len)?;
            let pcl_i = tp.inst_term(pcl, vec![(0, bytes, vh), (1, bytes, vp), (2, bytes, vc)]);
            let p_lp = { let _h184 = { let _h183 = tp.mp_many(l, pcl_i, &[a_lh, a_env_le]); tp.sym(_h183) }; tp.trans(_h184, p_eq_l32) };

            // `136 + full_len <= ro0_tm`
            let end_val = OFF_PKG_START + full_len;
            let end_tm = mk_cf_num(tp.arena_mut(), end_val);
            let end_le_ro0 = {
                let le_add_r = ref_core(core, &mut tp, prov.nat_le_add_r)?;
                let le_refl_r = ref_core(core, &mut tp, prov.nat_le_refl)?;
                let len_p_tm = tp.arena_mut().mk_app(bl_c, vp);
                let len_c_tm = tp.arena_mut().mk_app(bl_c, vc);
                let n136_tm = mk_cf_num(tp.arena_mut(), OFF_PKG_START);
                let pkg_end_tm = mk_nat_add(tp.arena_mut(), n136_tm, len_p_tm);
                let pkg_le_ro_raw = { let _h185 = tp.inst_term(le_add_r, vec![(0, nat, pkg_end_tm), (1, nat, pkg_end_tm), (2, nat, len_c_tm)]); let _h186 = tp.inst_term(le_refl_r, vec![(0, nat, pkg_end_tm)]); tp.mp(l, _h185, _h186) };
                let pkg_end_eq = { let _h188 = { let _h187 = tp.refl(n136_tm); tp.app2_eq(add_c, _h187, p_lp) }; let _h189 = prove_cf_add(&mut tp, prov, num, OFF_PKG_START, full_len); tp.trans(_h188, _h189) };
                { let _h191 = { let _h190 = tp.sym(ro0_eq_len); tp.app2_eq(le_c, pkg_end_eq, _h190) }; tp.eq_mp(_h191, pkg_le_ro_raw) }
            };

            // Rewrite `h_tail_vmem` (`vmem`) -> `h_tail_m0` (`mem0_tm`) preserving exact `C_AND` tree shape!
            let tail_comb_r = ref_core(core, &mut tp, br.tail_proof.combined_thm)?;
            let tail_comb_i = tp.inst_term(tail_comb_r, vec![(0, mem_ty, vmem), (1, nat, ro0_tm), (2, b, goal_tm)]);
            let h_tail_vmem_tm = extract_comb_pred(&tp, tail_comb_i, "ts tail vmem")?;
            let a_tail_vmem = tp.assume(h_tail_vmem_tm);
            let ro_rw_r = ref_core(core, &mut tp, helpers.ro_rw_byte)?;

            // Recursively rewrite every leaf of `a_tail_vmem` (`vmem (num off) = b` -> `mem0_tm (num off) = b`)
            // preserving the exact binary `C_AND` tree structure so it matches `prov_from_bytes_h` identically!
            #[allow(clippy::too_many_arguments)]
            fn rw_tail_tree(
                tp: &mut TheoryProof<'_>,
                prov: &archive_theories::prov_holw_v2::ProvHolwV2Theorems,
                num: &checker_forge::CfNumTheorems,
                ro_rw_r: Step,
                mem0_tm: TermId,
                ro0_tm: TermId,
                vmem: TermId,
                end_tm: TermId,
                end_val: u64,
                p_all_ro: Step,
                end_le_ro0: Step,
                tail_bytes: &[u8],
                base_off: u64,
                cursor: &mut usize,
                s: Step,
            ) -> Result<Step, String> {
                let l = &prov.nat_list.logic;
                if let Ok((f1, _)) = dest_app_res(tp, s.concl, "rwt1") {
                    if let Ok((and_c, _)) = dest_app_res(tp, f1, "rwt2") {
                        let exp_and = tp.arena_mut().mk_const0(holw_sdk::C_AND);
                        if and_c == exp_and {
                            let l_s = tp.conj_l(l, s);
                            let r_s = tp.conj_r(l, s);
                            let l_rw = rw_tail_tree(
                                tp, prov, num, ro_rw_r, mem0_tm, ro0_tm, vmem, end_tm, end_val,
                                p_all_ro, end_le_ro0, tail_bytes, base_off, cursor, l_s,
                            )?;
                            let r_rw = rw_tail_tree(
                                tp, prov, num, ro_rw_r, mem0_tm, ro0_tm, vmem, end_tm, end_val,
                                p_all_ro, end_le_ro0, tail_bytes, base_off, cursor, r_s,
                            )?;
                            return Ok(tp.conj(l, l_rw, r_rw));
                        }
                    }
                }
                let nat = ty_nat(tp.arena_mut());
                let byte = ty_byte(tp.arena_mut());
                let mem_ty = tp.arena_mut().ty_fun(nat, byte);
                let idx = *cursor;
                *cursor += 1;
                let off_val = base_off + (idx as u64);
                let off_tm = mk_cf_num(tp.arena_mut(), off_val);
                let b_tm = archive_theories::prov_holw_v2::mk_byte_lit(tp.arena_mut(), tail_bytes[idx]);
                let lt_end = prove_cf_lt(tp, prov, num, off_val, end_val)?;
                let rw_i = tp.inst_term(
                    ro_rw_r,
                    vec![
                        (0, mem_ty, mem0_tm), (1, nat, ro0_tm), (2, mem_ty, vmem),
                        (3, nat, end_tm), (4, nat, off_tm), (5, byte, b_tm),
                    ],
                );
                Ok(tp.mp_many(l, rw_i, &[p_all_ro, end_le_ro0, lt_end, s]))
            }

            let mut cur_idx = 0usize;
            let h_tail_m0 = rw_tail_tree(
                &mut tp, prov, num, ro_rw_r, mem0_tm, ro0_tm, vmem, end_tm, end_val,
                p_all_ro, end_le_ro0, tail_bytes, OFF_PKG_START + prefix_len, &mut cur_idx, a_tail_vmem,
            )?;

            let pfb_r = ref_core(core, &mut tp, prov_from_bytes_h)?;
            let h_goal_p = tp.mp_many(l, pfb_r, &[a_lh, p_lp, a_pre, h_tail_m0]);

            // Close `HALT 1` (`br.halt1_pc`) under `inv_mem_cur = \r m ro. m = vmem /\ ro = ro0_tm`!
            let inv_mem_cur = {
                let m51 = tp.arena_mut().mk_fvar(51, mem_ty);
                let ro52 = tp.arena_mut().mk_fvar(52, nat);
                let body = { let _h192 = tp.arena_mut().mk_eq_typed(mem_ty, m51, vmem); let _h193 = tp.arena_mut().mk_eq_typed(nat, ro52, ro0_tm); mk_c_and(tp.arena_mut(), _h192, _h193) };
                mk_lam_many(tp.arena_mut(), &[(50, regs_ty), (51, mem_ty), (52, nat)], body)
            };
            let vr2 = tp.arena_mut().mk_fvar(50, regs_ty);
            let vm2 = tp.arena_mut().mk_fvar(51, mem_ty);
            let vro2 = tp.arena_mut().mk_fvar(52, nat);
            let h_goal_all = { let _h195 = { let _h194 = mk_app3(tp.arena_mut(), inv_mem_cur, vr2, vm2, vro2); tp.disch(l, _h194, h_goal_p) }; tp.forall_intro_many(l, &[(50, regs_ty), (51, mem_ty), (52, nat)], _h195) };
            let h_safe_end = { let _h196 = mk_cf_num(tp.arena_mut(), br.halt1_pc as u64); prove_safe_goal_at(core, &mut tp, bundle, prog.term(), _h196, inv_mem_cur, goal_tm, h_goal_all) }?;
            let h_safe_cur = { let _h197 = tp.disch(l, h_tail_vmem_tm, h_safe_end); tp.mp(l, tail_comb_i, _h197) };

            // Pack back into `C_CF_SAFE P br.tail_start inv_ro_l32 goal_tm`!
            let ts_tm = mk_cf_num(tp.arena_mut(), br.tail_start as u64);
            let s_unf = ref_core(core, &mut tp, vm.safe_unf)?;
            let sat_unf = ref_core(core, &mut tp, vm.safe_at_unf)?;
            let su_cur = tp.inst_term(s_unf, vec![(0, prog_ty, prog.term()), (1, nat, ts_tm), (2, inv_ty, inv_mem_cur), (3, b, goal_tm)]);
            let sat_cur = { let _h198 = tp.eq_mp(su_cur, h_safe_cur); tp.forall_elim(l, _h198, vf) };
            let satu_cur = tp.inst_term(sat_unf, vec![(0, prog_ty, prog.term()), (1, nat, vf), (2, nat, ts_tm), (3, inv_ty, inv_mem_cur), (4, b, goal_tm)]);
            let imp_cur = { let _h199 = tp.eq_mp(satu_cur, sat_cur); tp.forall_elim_many(l, _h199, &[vregs, vmem, vro]) };
            let inv_mem_holds = { let _h200 = tp.beta_n(inv_mem_cur, &[vregs, vmem, vro]); let _h202 = { let _h201 = tp.refl(vmem); tp.conj(l, _h201, p_eq_ro) }; tp.eq_mp_rev(_h200, _h202) };
            let run_ok = tp.mp(l, imp_cur, inv_mem_holds);
            let all_st = { let _h203 = tp.disch(l, iro_l32_a, run_ok); tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], _h203) };
            let satu_tgt = tp.inst_term(sat_unf, vec![(0, prog_ty, prog.term()), (1, nat, vf), (2, nat, ts_tm), (3, inv_ty, inv_ro_l32), (4, b, goal_tm)]);
            let su_tgt = tp.inst_term(s_unf, vec![(0, prog_ty, prog.term()), (1, nat, ts_tm), (2, inv_ty, inv_ro_l32), (3, b, goal_tm)]);
            let s_ts = { let _h205 = { let _h204 = tp.eq_mp_rev(satu_tgt, all_st); tp.forall_intro(l, 40, nat, _h204) }; tp.eq_mp_rev(su_tgt, _h205) };
            let _ = tp.disch_many(l, &[len_h_128, len_env_le, h_pre_tm], s_ts);
            admit_tp(core, &tp, &format!("karm64_tail_start_{case_idx}"))?
        };

        // (iii) Step backward through the 5 `claim_len == full_len` check instructions at `br.br_start .. br.tail_start`!
        let br_safe_h = {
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
            let vregs = a.mk_fvar(30, regs_ty);
            let vmem = a.mk_fvar(31, mem_ty);
            let vro = a.mk_fvar(32, nat);
            let env_tm = mk_pack_env(&mut a, vh, vp, vc);
            let st0 = { let _h467 = a.mk_const0(C_VM_INIT_STATE); a.mk_app(_h467, env_tm) };
            let s1 = mk_snd(&mut a, regs_ty, pmr_ty, st0);
            let s2 = mk_snd(&mut a, nat, mr_ty, s1);
            let mem0_tm = mk_fst(&mut a, mem_ty, nat, s2);
            let ro0_tm = mk_snd(&mut a, mem_ty, nat, s2);
            let inv_ro = mk_inv_ro_eq(&mut a, mem0_tm, ro0_tm);
            let goal_tm = mk_prov_holw_v2(&mut a, vp);
            let bl_c = a.mk_const0(C_BYTES_LEN);
            let len_h_128 = { let _h468 = a.mk_app(bl_c, vh); let _h469 = a.mk_const0(C_N128); a.mk_eq_typed(nat, _h468, _h469) };
            let len_env_le = { let _h470 = a.mk_app(bl_c, env_tm); let _h471 = a.mk_const0(C_MAX_CHK_ENV); mk_nat_le(&mut a, _h470, _h471) };
            let n128_tm = mk_cf_num(&mut a, 128);
            let n_full = mk_cf_num(&mut a, full_len);
            let l32_128 = { let _h472 = a.mk_const0(C_MEM_LOAD32); mk_app2(&mut a, _h472, mem0_tm, n128_tm) };
            let eq_l32_full = a.mk_eq_typed(nat, l32_128, n_full);
            let iro_a = mk_app3(&mut a, inv_ro, vregs, vmem, vro);
            let inv_ro_l32 = { let _h473 = mk_c_and(&mut a, iro_a, eq_l32_full); mk_lam_many(&mut a, &[(30, regs_ty), (31, mem_ty), (32, nat)], _h473) };
            let prog = ProgTreeNode::build(&mut a, code)?;

            let r_t1 = code[br.br_start * 4 + 1];
            let r_imm = code[(br.br_start + 2) * 4 + 1];
            let r_t3 = code[(br.br_start + 3) * 4 + 1];
            let rn1 = mk_cf_num(&mut a, u64::from(r_t1));
            let rni = mk_cf_num(&mut a, u64::from(r_imm));
            let rn3 = mk_cf_num(&mut a, u64::from(r_t3));
            let nz = mk_nat_zero(&mut a);
            let n1 = mk_nat_suc(&mut a, nz);
            let cond01_bv = { let _h474 = mk_c_cond(&mut a, nat, eq_l32_full, n1, nz); mk_bv64_of_nat(&mut a, _h474) };
            let l32_128_bv = mk_bv64_of_nat(&mut a, l32_128);
            let bv_full = mk_bv64_of_nat(&mut a, n_full);
            let bv_zero = mk_bv64_of_nat(&mut a, nz);

            let inv_after_0 = {
                let eq = { let _h475 = a.mk_app(vregs, rn1); a.mk_eq_typed(bv, _h475, bv_zero) };
                { let _h476 = mk_c_and(&mut a, iro_a, eq); mk_lam_many(&mut a, &[(30, regs_ty), (31, mem_ty), (32, nat)], _h476) }
            };
            let inv_after_1 = {
                let eq = { let _h477 = a.mk_app(vregs, rn1); a.mk_eq_typed(bv, _h477, l32_128_bv) };
                { let _h478 = mk_c_and(&mut a, iro_a, eq); mk_lam_many(&mut a, &[(30, regs_ty), (31, mem_ty), (32, nat)], _h478) }
            };
            let inv_after_2 = {
                let i1_a = mk_app3(&mut a, inv_after_1, vregs, vmem, vro);
                let eq = { let _h479 = a.mk_app(vregs, rni); a.mk_eq_typed(bv, _h479, bv_full) };
                { let _h480 = mk_c_and(&mut a, i1_a, eq); mk_lam_many(&mut a, &[(30, regs_ty), (31, mem_ty), (32, nat)], _h480) }
            };
            let inv_after_3 = {
                let eq = { let _h481 = a.mk_app(vregs, rn3); a.mk_eq_typed(bv, _h481, cond01_bv) };
                { let _h482 = mk_c_and(&mut a, iro_a, eq); mk_lam_many(&mut a, &[(30, regs_ty), (31, mem_ty), (32, nat)], _h482) }
            };

            let mut tp = TheoryProof::new(&mut a);
            let mut len_cache = HashMap::new();
            let sig_c_r = ref_core(core, &mut tp, sig_ctx_proof.combined_thm)?;
            let sig_c_i = tp.inst_term(sig_c_r, vec![(0, mem_ty, mem0_tm), (1, nat, ro0_tm), (2, b, goal_tm)]);
            let h_pre_tm = extract_comb_pred(&tp, sig_c_i, "br pre")?;
            let a_lh = tp.assume(len_h_128);
            let a_env_le = tp.assume(len_env_le);
            let a_pre = tp.assume(h_pre_tm);
            let rep_c = tp.arena_mut().mk_const0(C_REP_BV64);
            let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
            let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
            let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
            let bv_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_BV64_OF_NAT);
            let l32_c = tp.arena_mut().mk_const0(C_MEM_LOAD32);
            let rse = ref_core(core, &mut tp, vm.reg_set_eq)?;
            let rsn = ref_core(core, &mut tp, vm.reg_set_neq)?;

            let ro0_eq_len = prove_ro0_eq_pack_len(core, &mut tp, vh, vp, vc, env_tm, a_lh)?;
            let h_tail_start = { let _h206 = ref_core(core, &mut tp, tail_start_safe_h)?; tp.mp_many(l, _h206, &[a_lh, a_env_le, a_pre]) };
            let h_rej = { let _h207 = ref_core(core, &mut tp, sink_rej_ro)?; tp.inst_term(_h207, vec![(0, mem_ty, mem0_tm), (1, nat, ro0_tm), (2, b, goal_tm)]) };

            // Step `pc4 = br.br_start + 4`: `JZ r_t3 -> pc_rej`
            let cur_s = {
                let pc4 = br.br_start + 4;
                let nr3 = { let _h208 = tp.arena_mut().mk_app(vregs, rn3); mk_nat_of_bv64(tp.arena_mut(), _h208) };
                let c_body = tp.arena_mut().mk_eq_typed(nat, nr3, nz);
                let cond_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], c_body);
                let app = mk_app3(tp.arena_mut(), inv_after_3, vregs, vmem, vro);
                let c_app = mk_app3(tp.arena_mut(), cond_tm, vregs, vmem, vro);
                let nc_app = mk_c_not(tp.arena_mut(), c_app);
                let step_eq = prove_vm_step_at_pc_norm(
                    core, &mut tp, chkvm, num, &bundle.steps, &prog, &mut len_cache, pc4, vregs, vmem, vro, &[],
                )?;
                let (_, _, srhs) = dest_eq_res(&tp, step_eq.concl, "br p4 srhs")?;
                let bt_c = tp.beta_n(cond_tm, &[vregs, vmem, vro]);
                let step_l = { let _h210 = { let _h209 = (c_body, tp.sym(bt_c)); rewrite_subterms(&mut tp, srhs, &[_h209]) }?; tp.trans(step_eq, _h210) };
                let h_step = { let _h211 = tp.disch(l, app, step_l); tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], _h211) };
                let h_t = {
                    let p_iro = { let _h214 = { let _h212 = tp.beta_n(inv_after_3, &[vregs, vmem, vro]); let _h213 = tp.assume(app); tp.eq_mp(_h212, _h213) }; tp.conj_l(l, _h214) };
                    { let _h215 = tp.disch_many(l, &[app, c_app], p_iro); tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], _h215) }
                };
                let h_f = {
                    let b_app = { let _h216 = tp.beta_n(inv_after_3, &[vregs, vmem, vro]); let _h217 = tp.assume(app); tp.eq_mp(_h216, _h217) };
                    let p_iro = tp.conj_l(l, b_app);
                    let p_r3 = tp.conj_r(l, b_app);
                    let not_c = tp.arena_mut().mk_const0(C_NOT);
                    let eq_c = tp.arena_mut().mk_const(holw_core::hol::CONST_EQ, vec![nat]);
                    let nz_raw = { let _h218 = tp.app_eq(not_c, bt_c); let _h219 = tp.assume(nc_app); tp.eq_mp(_h218, _h219) };
                    let nz_01 = { let _h223 = { let _h222 = { let _h220 = tp.app_eq(rep_c, p_r3); let _h221 = tp.refl(nz); tp.app2_eq(eq_c, _h220, _h221) }; tp.app_eq(not_c, _h222) }; tp.eq_mp(_h223, nz_raw) };
                    let bnz_i = { let _h224 = ref_core(core, &mut tp, hoare.bv64_cond01_nz)?; tp.inst_term(_h224, vec![(0, b, eq_l32_full)]) };
                    let p_eq = tp.mp(l, bnz_i, nz_01);
                    let p_surv = { let _h225 = tp.beta_n(inv_ro_l32, &[vregs, vmem, vro]); let _h226 = tp.conj(l, p_iro, p_eq); tp.eq_mp_rev(_h225, _h226) };
                    { let _h227 = tp.disch_many(l, &[app, nc_app], p_surv); tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], _h227) }
                };
                { let _h228 = mk_cf_num(tp.arena_mut(), pc4 as u64); let _h229 = mk_cf_num(tp.arena_mut(), pc_rej as u64); let _h230 = mk_cf_num(tp.arena_mut(), br.tail_start as u64); prove_safe_step_jz(core, &mut tp, bundle, prog.term(), None, _h228, _h229, _h230, inv_after_3, inv_ro, inv_ro_l32, cond_tm, goal_tm, h_step, h_t, h_f, h_rej, h_tail_start) }?
            };

            // Step `pc3 = br.br_start + 3`: `EQ r_t3, r_t1, r_imm`
            let cur_s = {
                let pc3 = br.br_start + 3;
                let step_eq = prove_vm_step_at_pc_norm(
                    core, &mut tp, chkvm, num, &bundle.steps, &prog, &mut len_cache, pc3, vregs, vmem, vro, &[],
                )?;
                let (_, _, srhs) = dest_eq_res(&tp, step_eq.concl, "br p3 srhs")?;
                let (_, st_tm) = dest_app_res(&tp, srhs, "br p3 st")?;
                let (nr_body, pc_nxt, nm_body, _) = checker_forge::synth::dest_vm_state_fields(&tp, st_tm, "br p3")?;
                let (_, eq_bv_tm) = dest_app_res(&tp, nr_body, "br p3 bv")?;
                let app = mk_app3(tp.arena_mut(), inv_after_2, vregs, vmem, vro);
                let b2 = { let _h231 = tp.beta_n(inv_after_2, &[vregs, vmem, vro]); let _h232 = tp.assume(app); tp.eq_mp(_h231, _h232) };
                let b1 = { let _h233 = tp.beta_n(inv_after_1, &[vregs, vmem, vro]); let _h234 = tp.conj_l(l, b2); tp.eq_mp(_h233, _h234) };
                let p_iro = tp.conj_l(l, b1);
                let p_r1 = tp.conj_r(l, b1);
                let p_ri = tp.conj_r(l, b2);
                let p_iro_new = { let _h235 = tp.beta_n(inv_ro, &[nr_body, vmem, vro]); let _h237 = { let _h236 = tp.beta_n(inv_ro, &[vregs, vmem, vro]); tp.eq_mp(_h236, p_iro) }; tp.eq_mp_rev(_h235, _h237) };

                let l32_lt_p32 = { let _h238 = ref_core(core, &mut tp, hoare.mem_load32_lt_p32)?; tp.inst_term(_h238, vec![(0, mem_ty, mem0_tm), (1, nat, n128_tm)]) };
                let p32_eq = ref_core(core, &mut tp, num.pow2_32_eq_num)?;
                let p64_eq = ref_core(core, &mut tp, num.pow2_64_eq_num)?;
                let l32_lt_n = { let _h240 = { let _h239 = tp.refl(l32_128); tp.app2_eq(lt_c, _h239, p32_eq) }; tp.eq_mp(_h240, l32_lt_p32) };
                let p32_lt_63 = prove_cf_lt(&mut tp, prov, num, 1u64 << 32, 1u64 << 63)?;
                let p63_lt_64 = {
                    let le = prove_cf_le(&mut tp, prov, num, 1u64 << 63, u64::MAX)?;
                    let lsi = ref_core(core, &mut tp, prov.nat_lt_suc_iff)?;
                    let max_tm = mk_cf_num(tp.arena_mut(), u64::MAX);
                    let p63_tm = mk_cf_num(tp.arena_mut(), 1u64 << 63);
                    let s1 = { let _h241 = tp.inst_term(lsi, vec![(0, nat, p63_tm), (1, nat, max_tm)]); tp.eq_mp_rev(_h241, le) };
                    { let _h244 = { let _h242 = tp.refl(p63_tm); let _h243 = prove_cf_suc(&mut tp, prov, num, u64::MAX); tp.app2_eq(lt_c, _h242, _h243) }; tp.eq_mp(_h244, s1) }
                };
                let nlt = ref_core(core, &mut tp, vm.nat_lt_trans)?;
                let (_, _, p64_n) = dest_eq_res(&tp, p64_eq.concl, "p64n")?;
                let p32_tm = mk_cf_num(tp.arena_mut(), 1u64 << 32);
                let p63_tm = mk_cf_num(tp.arena_mut(), 1u64 << 63);
                let lt_63 = { let _h245 = tp.inst_term(nlt, vec![(0, nat, l32_128), (1, nat, p32_tm), (2, nat, p63_tm)]); tp.mp_many(l, _h245, &[l32_lt_n, p32_lt_63]) };
                let lt_64_n = { let _h246 = tp.inst_term(nlt, vec![(0, nat, l32_128), (1, nat, p63_tm), (2, nat, p64_n)]); tp.mp_many(l, _h246, &[lt_63, p63_lt_64]) };
                let lt_64 = { let _h248 = { let _h247 = tp.refl(l32_128); tp.app2_eq(lt_c, _h247, p64_eq) }; tp.eq_mp_rev(_h248, lt_64_n) };
                let l32_id = { let _h250 = { let _h249 = ref_core(core, &mut tp, vm.bv64_rep_of_nat_lt)?; tp.inst_term(_h249, vec![(0, nat, l32_128)]) }; tp.mp(l, _h250, lt_64) };
                let rep_r1 = { let _h251 = tp.app_eq(rep_c, p_r1); tp.trans(_h251, l32_id) };
                let rep_ri = { let _h252 = tp.app_eq(rep_c, p_ri); let _h253 = prove_bv64_of_num_id(core, &mut tp, bundle, full_len)?; tp.trans(_h252, _h253) };
                let (_, rep1_tm, _) = dest_eq_res(&tp, rep_r1.concl, "rep1")?;
                let (_, repi_tm, _) = dest_eq_res(&tp, rep_ri.concl, "repi")?;
                let rse_i = tp.inst_term(rse, vec![(0, regs_ty, vregs), (1, nat, rn3), (2, bv, eq_bv_tm)]);
                let nr_r3 = { let _h254 = rewrite_subterms(&mut tp, eq_bv_tm, &[(rep1_tm, rep_r1), (repi_tm, rep_ri)])?; tp.trans(rse_i, _h254) };

                let nr_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nr_body);
                let nm_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nm_body);
                let nr_sym = { let _h255 = tp.beta_n(nr_tm, &[vregs, vmem, vro]); tp.sym(_h255) };
                let nm_sym = { let _h256 = tp.beta_n(nm_tm, &[vregs, vmem, vro]); tp.sym(_h256) };
                let step_l = { let _h257 = rewrite_subterms(&mut tp, srhs, &[(nr_body, nr_sym), (nm_body, nm_sym)])?; tp.trans(step_eq, _h257) };
                let h_step = { let _h258 = tp.disch(l, app, step_l); tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], _h258) };
                let p_af = { let _h259 = tp.beta_n(inv_after_3, &[nr_body, vmem, vro]); let _h260 = tp.conj(l, p_iro_new, nr_r3); tp.eq_mp_rev(_h259, _h260) };
                let p_post = { let _h264 = { let _h262 = { let _h261 = tp.app_eq(inv_after_3, nr_sym); tp.mk_comb(_h261, nm_sym) }; let _h263 = tp.refl(vro); tp.mk_comb(_h262, _h263) }; tp.eq_mp(_h264, p_af) };
                let h_post = { let _h265 = tp.disch(l, app, p_post); tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], _h265) };
                { let _h266 = mk_cf_num(tp.arena_mut(), pc3 as u64); prove_safe_step_cont(core, &mut tp, bundle, prog.term(), None, _h266, pc_nxt, inv_after_2, inv_after_3, goal_tm, nr_tm, nm_tm, h_step, h_post, cur_s) }?
            };

            // Step `pc2 = br.br_start + 2`: `CONST r_imm, full_len`
            let cur_s = {
                let pc2 = br.br_start + 2;
                let step_eq = prove_vm_step_at_pc_norm(
                    core, &mut tp, chkvm, num, &bundle.steps, &prog, &mut len_cache, pc2, vregs, vmem, vro, &[],
                )?;
                let (_, _, srhs) = dest_eq_res(&tp, step_eq.concl, "br p2 srhs")?;
                let (_, st_tm) = dest_app_res(&tp, srhs, "br p2 st")?;
                let (nr_body, pc_nxt, nm_body, _) = checker_forge::synth::dest_vm_state_fields(&tp, st_tm, "br p2")?;
                let (_, c_bv_raw) = dest_app_res(&tp, nr_body, "br p2 bv")?;
                let app = mk_app3(tp.arena_mut(), inv_after_1, vregs, vmem, vro);
                let b1 = { let _h267 = tp.beta_n(inv_after_1, &[vregs, vmem, vro]); let _h268 = tp.assume(app); tp.eq_mp(_h267, _h268) };
                let p_iro = tp.conj_l(l, b1);
                let p_r1 = tp.conj_r(l, b1);
                let neq_1_i = prove_cf_neq(&mut tp, prov, num, u64::from(r_t1), u64::from(r_imm))?;
                let nr1 = { let _h269 = tp.inst_term(rsn, vec![(0, regs_ty, vregs), (1, nat, rni), (2, bv, c_bv_raw), (3, nat, rn1)]); tp.mp(l, _h269, neq_1_i) };
                let p_iro_new = { let _h270 = tp.beta_n(inv_ro, &[nr_body, vmem, vro]); let _h272 = { let _h271 = tp.beta_n(inv_ro, &[vregs, vmem, vro]); tp.eq_mp(_h271, p_iro) }; tp.eq_mp_rev(_h270, _h272) };
                let p_i1_new = { let _h273 = tp.beta_n(inv_after_1, &[nr_body, vmem, vro]); let _h275 = { let _h274 = tp.trans(nr1, p_r1); tp.conj(l, p_iro_new, _h274) }; tp.eq_mp_rev(_h273, _h275) };
                let p_ri_new = { let _h276 = tp.inst_term(rse, vec![(0, regs_ty, vregs), (1, nat, rni), (2, bv, c_bv_raw)]); let _h278 = { let _h277 = prove_cf_mul(&mut tp, prov, num, full_len, 1); tp.app_eq(bv_c, _h277) }; tp.trans(_h276, _h278) };
                let nr_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nr_body);
                let nm_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nm_body);
                let nr_sym = { let _h279 = tp.beta_n(nr_tm, &[vregs, vmem, vro]); tp.sym(_h279) };
                let nm_sym = { let _h280 = tp.beta_n(nm_tm, &[vregs, vmem, vro]); tp.sym(_h280) };
                let step_l = { let _h281 = rewrite_subterms(&mut tp, srhs, &[(nr_body, nr_sym), (nm_body, nm_sym)])?; tp.trans(step_eq, _h281) };
                let h_step = { let _h282 = tp.disch(l, app, step_l); tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], _h282) };
                let p_af = { let _h283 = tp.beta_n(inv_after_2, &[nr_body, vmem, vro]); let _h284 = tp.conj(l, p_i1_new, p_ri_new); tp.eq_mp_rev(_h283, _h284) };
                let p_post = { let _h288 = { let _h286 = { let _h285 = tp.app_eq(inv_after_2, nr_sym); tp.mk_comb(_h285, nm_sym) }; let _h287 = tp.refl(vro); tp.mk_comb(_h286, _h287) }; tp.eq_mp(_h288, p_af) };
                let h_post = { let _h289 = tp.disch(l, app, p_post); tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], _h289) };
                { let _h290 = mk_cf_num(tp.arena_mut(), pc2 as u64); prove_safe_step_cont(core, &mut tp, bundle, prog.term(), None, _h290, pc_nxt, inv_after_1, inv_after_2, goal_tm, nr_tm, nm_tm, h_step, h_post, cur_s) }?
            };

            // Step `pc1 = br.br_start + 1`: `LOAD32 r_t1, [r_t1 + 128]`
            let cur_s = {
                let pc1 = br.br_start + 1;
                let app = mk_app3(tp.arena_mut(), inv_after_0, vregs, vmem, vro);
                let b0 = { let _h291 = tp.beta_n(inv_after_0, &[vregs, vmem, vro]); let _h292 = tp.assume(app); tp.eq_mp(_h291, _h292) };
                let p_iro = tp.conj_l(l, b0);
                let p_r1 = tp.conj_r(l, b0);
                let p_iro_b = { let _h293 = tp.beta_n(inv_ro, &[vregs, vmem, vro]); tp.eq_mp(_h293, p_iro) };
                let p_all_ro = tp.conj_l(l, p_iro_b);

                let rep_r1 = { let _h294 = tp.app_eq(rep_c, p_r1); let _h295 = prove_bv64_of_num_id(core, &mut tp, bundle, 0)?; tp.trans(_h294, _h295) };
                let ea_eq = { let _h297 = { let _h296 = tp.refl(n128_tm); tp.app2_eq(add_c, rep_r1, _h296) }; let _h298 = prove_cf_add(&mut tp, prov, num, 0, 128); tp.trans(_h297, _h298) };
                let n4 = mk_cf_num(tp.arena_mut(), 4);
                let end_eq = { let _h300 = { let _h299 = tp.refl(n4); tp.app2_eq(add_c, ea_eq, _h299) }; let _h301 = prove_cf_add(&mut tp, prov, num, 128, 4); tp.trans(_h300, _h301) };
                let cap_eq = ref_core(core, &mut tp, num.vm_mem_bytes_eq_num)?;
                let inb = { let _h302 = tp.app2_eq(le_c, end_eq, cap_eq); let _h303 = prove_cf_le(&mut tp, prov, num, 132, holw_sdk::v2::VM_MEM_BYTES as u64)?; tp.eq_mp_rev(_h302, _h303) };
                let step_eq = prove_vm_step_at_pc_norm(
                    core, &mut tp, chkvm, num, &bundle.steps, &prog, &mut len_cache, pc1, vregs, vmem, vro, &[inb],
                )?;
                let (_, _, srhs) = dest_eq_res(&tp, step_eq.concl, "br p1 srhs")?;
                let (_, st_tm) = dest_app_res(&tp, srhs, "br p1 st")?;
                let (nr_body, pc_nxt, nm_body, _) = checker_forge::synth::dest_vm_state_fields(&tp, st_tm, "br p1")?;
                let (_, load_bv_raw) = dest_app_res(&tp, nr_body, "br p1 bv")?;

                // Show `C_MEM_LOAD32 vmem 128 = C_MEM_LOAD32 mem0_tm 128` via `p_all_ro` + `136 <= ro0_tm`!
                let l32_vmem_eq_mem0 = {
                    let le_add_r = ref_core(core, &mut tp, prov.nat_le_add_r)?;
                    let le_refl_r = ref_core(core, &mut tp, prov.nat_le_refl)?;
                    let le_tr = ref_core(core, &mut tp, prov.nat_le_trans)?;
                    let len_p_tm = tp.arena_mut().mk_app(bl_c, vp);
                    let len_c_tm = tp.arena_mut().mk_app(bl_c, vc);
                    let n136_tm = mk_cf_num(tp.arena_mut(), OFF_PKG_START);
                    let pkg_end_tm = mk_nat_add(tp.arena_mut(), n136_tm, len_p_tm);
                    let sum_tm = mk_nat_add(tp.arena_mut(), pkg_end_tm, len_c_tm);
                    let s1_le = { let _h304 = tp.inst_term(le_add_r, vec![(0, nat, n136_tm), (1, nat, n136_tm), (2, nat, len_p_tm)]); let _h305 = tp.inst_term(le_refl_r, vec![(0, nat, n136_tm)]); tp.mp(l, _h304, _h305) };
                    let s2_le = { let _h306 = tp.inst_term(le_add_r, vec![(0, nat, pkg_end_tm), (1, nat, pkg_end_tm), (2, nat, len_c_tm)]); let _h307 = tp.inst_term(le_refl_r, vec![(0, nat, pkg_end_tm)]); tp.mp(l, _h306, _h307) };
                    let n136_le_sum = { let _h308 = tp.inst_term(le_tr, vec![(0, nat, n136_tm), (1, nat, pkg_end_tm), (2, nat, sum_tm)]); tp.mp_many(l, _h308, &[s1_le, s2_le]) };
                    let n136_le_ro0 = { let _h311 = { let _h309 = tp.refl(n136_tm); let _h310 = tp.sym(ro0_eq_len); tp.app2_eq(le_c, _h309, _h310) }; tp.eq_mp(_h311, n136_le_sum) };
                    let lt_le_r = ref_core(core, &mut tp, prov.nat_lt_le_trans)?;
                    let (h_l32, c_l32, _) = lookup_const_def_thm(core, C_MEM_LOAD32, tp.arena_mut())?;
                    let d_l32 = tp.ref_thm_concl(h_l32, c_l32);
                    let u_v = unfold_def_app(&mut tp, d_l32, &[vmem, n128_tm])?;
                    let u_m = unfold_def_app(&mut tp, d_l32, &[mem0_tm, n128_tm])?;
                    let (_, _, u_v_rhs) = dest_eq_res(&tp, u_v.concl, "l32 uv")?;
                    let mut rw_pairs = Vec::with_capacity(4);
                    for k in 0u32..4 {
                        let addr_val = 128u64 + u64::from(k);
                        let addr_num = mk_cf_num(tp.arena_mut(), addr_val);
                        let lt_ro0 = { let _h312 = tp.inst_term(lt_le_r, vec![(0, nat, addr_num), (1, nat, n136_tm), (2, nat, ro0_tm)]); let _h313 = prove_cf_lt(&mut tp, prov, num, addr_val, OFF_PKG_START)?; tp.mp_many(l, _h312, &[_h313, n136_le_ro0]) };
                        let b_eq_num = { let _h314 = tp.forall_elim(l, p_all_ro, addr_num); tp.mp(l, _h314, lt_ro0) };
                        if k == 0 {
                            rw_pairs.push((tp.arena_mut().mk_app(vmem, n128_tm), b_eq_num));
                        } else {
                            let ku = mk_nat_lit(tp.arena_mut(), k);
                            let addr_raw = mk_nat_add(tp.arena_mut(), n128_tm, ku);
                            let sum_eq = { let _h317 = { let _h315 = tp.refl(n128_tm); let _h316 = prove_cf_unary_eq_num(&mut tp, prov, num, k); tp.app2_eq(add_c, _h315, _h316) }; let _h318 = prove_cf_add(&mut tp, prov, num, 128, u64::from(k)); tp.trans(_h317, _h318) };
                            let b_eq_raw = { let _h319 = tp.app_eq(vmem, sum_eq); let _h321 = { let _h320 = tp.app_eq(mem0_tm, sum_eq); tp.sym(_h320) }; tp.trans_chain(&[_h319, b_eq_num, _h321]) };
                            rw_pairs.push((tp.arena_mut().mk_app(vmem, addr_raw), b_eq_raw));
                        }
                    }
                    { let _h322 = rewrite_subterms(&mut tp, u_v_rhs, &rw_pairs)?; let _h323 = tp.sym(u_m); tp.trans_chain(&[u_v, _h322, _h323]) }
                };

                let p_iro_new = { let _h324 = tp.beta_n(inv_ro, &[nr_body, vmem, vro]); tp.eq_mp_rev(_h324, p_iro_b) };
                let p_r1_new = { let _h325 = tp.inst_term(rse, vec![(0, regs_ty, vregs), (1, nat, rn1), (2, bv, load_bv_raw)]); let _h329 = { let _h328 = { let _h327 = { let _h326 = tp.refl(vmem); tp.app2_eq(l32_c, _h326, ea_eq) }; tp.trans(_h327, l32_vmem_eq_mem0) }; tp.app_eq(bv_c, _h328) }; tp.trans(_h325, _h329) };
                let nr_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nr_body);
                let nm_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nm_body);
                let nr_sym = { let _h330 = tp.beta_n(nr_tm, &[vregs, vmem, vro]); tp.sym(_h330) };
                let nm_sym = { let _h331 = tp.beta_n(nm_tm, &[vregs, vmem, vro]); tp.sym(_h331) };
                let step_l = { let _h332 = rewrite_subterms(&mut tp, srhs, &[(nr_body, nr_sym), (nm_body, nm_sym)])?; tp.trans(step_eq, _h332) };
                let h_step = { let _h333 = tp.disch(l, app, step_l); tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], _h333) };
                let p_af = { let _h334 = tp.beta_n(inv_after_1, &[nr_body, vmem, vro]); let _h335 = tp.conj(l, p_iro_new, p_r1_new); tp.eq_mp_rev(_h334, _h335) };
                let p_post = { let _h339 = { let _h337 = { let _h336 = tp.app_eq(inv_after_1, nr_sym); tp.mk_comb(_h336, nm_sym) }; let _h338 = tp.refl(vro); tp.mk_comb(_h337, _h338) }; tp.eq_mp(_h339, p_af) };
                let h_post = { let _h340 = tp.disch(l, app, p_post); tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], _h340) };
                { let _h341 = mk_cf_num(tp.arena_mut(), pc1 as u64); prove_safe_step_cont(core, &mut tp, bundle, prog.term(), None, _h341, pc_nxt, inv_after_0, inv_after_1, goal_tm, nr_tm, nm_tm, h_step, h_post, cur_s) }?
            };

            // Step `pc0 = br.br_start`: `CONST r_t1, 0`
            let h_at_br = {
                let pc0 = br.br_start;
                let step_eq = prove_vm_step_at_pc_norm(
                    core, &mut tp, chkvm, num, &bundle.steps, &prog, &mut len_cache, pc0, vregs, vmem, vro, &[],
                )?;
                let (_, _, srhs) = dest_eq_res(&tp, step_eq.concl, "br p0 srhs")?;
                let (_, st_tm) = dest_app_res(&tp, srhs, "br p0 st")?;
                let (nr_body, pc_nxt, nm_body, _) = checker_forge::synth::dest_vm_state_fields(&tp, st_tm, "br p0")?;
                let (_, c0_bv_raw) = dest_app_res(&tp, nr_body, "br p0 bv")?;
                let p_iro_new = { let _h342 = tp.beta_n(inv_ro, &[nr_body, vmem, vro]); let _h345 = { let _h343 = tp.beta_n(inv_ro, &[vregs, vmem, vro]); let _h344 = tp.assume(iro_a); tp.eq_mp(_h343, _h344) }; tp.eq_mp_rev(_h342, _h345) };
                let p_r1_new = { let _h346 = tp.inst_term(rse, vec![(0, regs_ty, vregs), (1, nat, rn1), (2, bv, c0_bv_raw)]); let _h348 = { let _h347 = prove_cf_mul(&mut tp, prov, num, 0, 1); tp.app_eq(bv_c, _h347) }; tp.trans(_h346, _h348) };
                let nr_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nr_body);
                let nm_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nm_body);
                let nr_sym = { let _h349 = tp.beta_n(nr_tm, &[vregs, vmem, vro]); tp.sym(_h349) };
                let nm_sym = { let _h350 = tp.beta_n(nm_tm, &[vregs, vmem, vro]); tp.sym(_h350) };
                let step_l = { let _h351 = rewrite_subterms(&mut tp, srhs, &[(nr_body, nr_sym), (nm_body, nm_sym)])?; tp.trans(step_eq, _h351) };
                let h_step = { let _h352 = tp.disch(l, iro_a, step_l); tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], _h352) };
                let p_af = { let _h353 = tp.beta_n(inv_after_0, &[nr_body, vmem, vro]); let _h354 = tp.conj(l, p_iro_new, p_r1_new); tp.eq_mp_rev(_h353, _h354) };
                let p_post = { let _h358 = { let _h356 = { let _h355 = tp.app_eq(inv_after_0, nr_sym); tp.mk_comb(_h355, nm_sym) }; let _h357 = tp.refl(vro); tp.mk_comb(_h356, _h357) }; tp.eq_mp(_h358, p_af) };
                let h_post = { let _h359 = tp.disch(l, iro_a, p_post); tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], _h359) };
                { let _h360 = mk_cf_num(tp.arena_mut(), pc0 as u64); prove_safe_step_cont(core, &mut tp, bundle, prog.term(), None, _h360, pc_nxt, inv_ro, inv_after_0, goal_tm, nr_tm, nm_tm, h_step, h_post, cur_s) }?
            };
            let _ = tp.disch_many(l, &[len_h_128, len_env_le, h_pre_tm], h_at_br);
            admit_tp(core, &tp, &format!("karm64_branch_safe_{case_idx}"))?
        };
        branch_safe_thms.push(br_safe_h);
    }

    // 5b. Prove the 5 Phase-3 dispatch blocks `[dispatch_start .. br_start)` + final `HALT 0` sink!
    let empty_ext = HashMap::new();
    let final_rej_sink_h = admit_inv_sink(core, bundle, ram, &helpers, code, final_reject_pc, true, "karm64_final_rej_sink")?;
    let mut dispatch_imps: Vec<(Hash, Vec<usize>)> = Vec::with_capacity(phase3_branches.len());
    for (idx, br) in phase3_branches.iter().enumerate() {
        let (h, deps) = prove_dag_range_chunked(
            core, bundle, ram, &helpers, compiled,
            br.dispatch_start, br.br_start, false, true,
            sink_rej_ro, sink_fb_ro, &empty_ext, &format!("karm64_p3_disp_{idx}"),
        )?;
        dispatch_imps.push((h, deps));
    }

    // 6. Phase 2: Prove ALL 4 `While` loops (`compiled.loops[3]` down to `compiled.loops[0]`)
    //    and all inter-loop straight-line segments under `inv_ro_eq`, arriving at `sig_ctx_end_pc`!
    // Each segment theorem has shape `⊢ C_CF_SAFE P next_pc (inv_ro_eq mem0 ro0) vg ==> C_CF_SAFE P start_pc (inv_ro_eq mem0 ro0) vg`!
    let mut phase2_steps: Vec<(usize, usize, Hash)> = Vec::new(); // (start_pc, end_pc, imp_hash)
    let mut cur_target = last_loop_exit;
    for (loop_idx, lp) in compiled.loops.iter().enumerate().rev() {
        let lp_hdr = usize::from(lp.header_pc);
        let lp_body = usize::from(lp.body_start_pc);
        let lp_exit = usize::from(lp.exit_pc);

        // Straight-line segment after this loop `[lp_exit .. cur_target)`
        if lp_exit < cur_target {
            let (seg_h, seg_deps) = prove_dag_range_chunked(
                core, bundle, ram, &helpers, compiled,
                lp_exit, cur_target, false, true,
                sink_rej_ro, sink_fb_ro, &empty_ext, &format!("karm64_p2_post_l{loop_idx}"),
            )?;
            if seg_deps != vec![cur_target] {
                return Err(format!("p2 post loop {loop_idx}: unexpected ext_deps {seg_deps:?}, expected [{cur_target}]"));
            }
            phase2_steps.push((lp_exit, cur_target, seg_h));
        }

        // Loop body `[lp_body .. lp_exit)` under `C_CF_SAFE_LT`!
        let (body_lt_h, body_deps) = prove_dag_range_chunked(
            core, bundle, ram, &helpers, compiled,
            lp_body, lp_exit, true, true,
            sink_rej_ro, sink_fb_ro, &empty_ext, &format!("karm64_p2_loop{loop_idx}_body"),
        )?;
        if body_deps != vec![lp_hdr] {
            return Err(format!("p2 loop {loop_idx} body: unexpected ext_deps {body_deps:?}, expected [{lp_hdr}]"));
        }

        // Close loop via `ProofSynth::prove_while_safe`:
        // `⊢ C_CF_SAFE P lp_exit (inv_ro_eq mem0 ro0) vg ==> C_CF_SAFE P lp_hdr (inv_ro_eq mem0 ro0) vg`!
        let loop_h = {
            let mut a = TheoryArena::new();
            register_cf_vm_sigs(&mut a);
            let b = a.ty_bool();
            let nat = ty_nat(&mut a);
            let byte = ty_byte(&mut a);
            let mem_ty = a.ty_fun(nat, byte);
            let vmem0 = a.mk_fvar(0, mem_ty);
            let vro0 = a.mk_fvar(1, nat);
            let vg = a.mk_fvar(2, b);
            let inv_ro = mk_inv_ro_eq(&mut a, vmem0, vro0);
            let prog = ProgTreeNode::build(&mut a, code)?;
            let exit_safe_tm = { let _h483 = mk_cf_num(&mut a, lp_exit as u64); checker_forge::mk_cf_safe(&mut a, prog.term(), _h483, inv_ro, vg) };

            let mut tp = TheoryProof::new(&mut a);
            let mut len_cache = HashMap::new();
            let a_exit = tp.assume(exit_safe_tm);
            let h_hdr = synth.prove_while_safe(
                core,
                &mut tp,
                bundle,
                &prog,
                &mut len_cache,
                lp_hdr,
                lp_body,
                lp_exit,
                lp.cond_reg,
                inv_ro,
                inv_ro,
                inv_ro,
                vg,
                a_exit,
                |_tp, _vr, _vm, _vo, a_inv, _a_z| Ok(a_inv),
                |_tp, _vr, _vm, _vo, a_inv, _a_nz| Ok(a_inv),
                |tp, _lc, _vf, a_ih| {
                    let br = ref_core(core, tp, body_lt_h)?;
                    Ok(tp.mp(l, br, a_ih))
                },
            )?;
            let _ = tp.disch(l, exit_safe_tm, h_hdr);
            admit_tp(core, &tp, &format!("karm64_p2_loop{loop_idx}_closed"))?
        };
        phase2_steps.push((lp_hdr, lp_exit, loop_h));
        cur_target = lp_hdr;
    }

    // Leading straight-line segment `[sig_ctx_end_pc .. cur_target)`
    if sig_ctx_end_pc < cur_target {
        let (seg_h, seg_deps) = prove_dag_range_chunked(
            core, bundle, ram, &helpers, compiled,
            sig_ctx_end_pc, cur_target, false, true,
            sink_rej_ro, sink_fb_ro, &empty_ext, "karm64_p2_pre_l0",
        )?;
        if seg_deps != vec![cur_target] {
            return Err(format!("p2 pre loop 0: unexpected ext_deps {seg_deps:?}, expected [{cur_target}]"));
        }
        phase2_steps.push((sig_ctx_end_pc, cur_target, seg_h));
    }

    // 7. Phase 1 header `[0 .. sig_ctx_start_pc)` under `InvMemRo`!
    let (hdr_imp_h, hdr_deps) = prove_dag_range_chunked(
        core, bundle, ram, &helpers, compiled,
        0, ka_compiled.sig_ctx_start_pc, false, false,
        sink_rej_mr, sink_fb_mr, &empty_ext, "karm64_p1_hdr",
    )?;
    if hdr_deps != vec![ka_compiled.sig_ctx_start_pc] {
        return Err(format!("p1 hdr: unexpected ext_deps {hdr_deps:?}"));
    }

    // 8. Final glue & exact `soundness_template(&code)` closure!
    let soundness_thm = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let bv = ty_bv64(&mut a);
        let byte = ty_byte(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let prog_ty = ty_prog(&mut a);
        let inv_ty = ty_cf_inv(&mut a);
        let regs_ty = a.ty_fun(nat, bv);
        let mem_ty = a.ty_fun(nat, byte);
        let mr_ty = ty_pair(&mut a, mem_ty, nat);
        let pmr_ty = ty_pair(&mut a, nat, mr_ty);
        let vh = a.mk_fvar(0, bytes);
        let vp = a.mk_fvar(1, bytes);
        let vc = a.mk_fvar(2, bytes);
        let env_tm = mk_pack_env(&mut a, vh, vp, vc);
        let st0 = { let _h484 = a.mk_const0(C_VM_INIT_STATE); a.mk_app(_h484, env_tm) };
        let regs0_tm = mk_fst(&mut a, regs_ty, pmr_ty, st0);
        let s1 = mk_snd(&mut a, regs_ty, pmr_ty, st0);
        let s2 = mk_snd(&mut a, nat, mr_ty, s1);
        let mem0_tm = mk_fst(&mut a, mem_ty, nat, s2);
        let ro0_tm = mk_snd(&mut a, mem_ty, nat, s2);
        let inv_ro = mk_inv_ro_eq(&mut a, mem0_tm, ro0_tm);
        let inv_mem_ro = mk_inv_mem_ro(&mut a, mem0_tm, ro0_tm);
        let init_inv_fn = mk_lam_many(&mut a, &[(0, bytes), (1, bytes), (2, bytes)], inv_mem_ro);
        let goal_tm = mk_prov_holw_v2(&mut a, vp);
        let bl_c = a.mk_const0(C_BYTES_LEN);
        let len_h_128 = { let _h485 = a.mk_app(bl_c, vh); let _h486 = a.mk_const0(C_N128); a.mk_eq_typed(nat, _h485, _h486) };
        let len_env = a.mk_app(bl_c, env_tm);
        let len_env_le = { let _h487 = a.mk_const0(C_MAX_CHK_ENV); mk_nat_le(&mut a, len_env, _h487) };
        let prog = ProgTreeNode::build(&mut a, code)?;

        let mut tp = TheoryProof::new(&mut a);
        let sig_c_r = ref_core(core, &mut tp, sig_ctx_proof.combined_thm)?;
        let sig_c_i = tp.inst_term(sig_c_r, vec![(0, mem_ty, mem0_tm), (1, nat, ro0_tm), (2, b, goal_tm)]);
        let h_pre_tm = extract_comb_pred(&tp, sig_c_i, "final pre")?;
        let a_lh = tp.assume(len_h_128);
        let a_env_le = tp.assume(len_env_le);
        let a_pre = tp.assume(h_pre_tm);

        // (a) Fold Phase 3 backward from `final_reject_pc` -> `last_loop_exit` under `inv_ro`!
        let mut safe_at_pc: HashMap<usize, Step> = HashMap::new();
        let h_final_rej = { let _h362 = ref_core(core, &mut tp, final_rej_sink_h)?; tp.inst_term(_h362, vec![(0, mem_ty, mem0_tm), (1, nat, ro0_tm), (2, b, goal_tm)]) };
        safe_at_pc.insert(final_reject_pc, h_final_rej);
        for (idx, br) in phase3_branches.iter().enumerate().rev() {
            let h_br = { let _h363 = ref_core(core, &mut tp, branch_safe_thms[idx])?; tp.mp_many(l, _h363, &[a_lh, a_env_le, a_pre]) };
            safe_at_pc.insert(br.br_start, h_br);
            let (disp_h, ref deps) = dispatch_imps[idx];
            let disp_i = { let _h364 = ref_core(core, &mut tp, disp_h)?; tp.inst_term(_h364, vec![(0, mem_ty, mem0_tm), (1, nat, ro0_tm), (2, b, goal_tm)]) };
            let mut args = Vec::with_capacity(deps.len());
            for &dp in deps {
                args.push(*safe_at_pc.get(&dp).ok_or_else(|| format!("final glue missing Phase-3 pc {dp}"))?);
            }
            safe_at_pc.insert(br.dispatch_start, tp.mp_many(l, disp_i, &args));
        }
        let mut cur_safe = *safe_at_pc.get(&last_loop_exit).ok_or("missing last_loop_exit")?;

        // (b) Fold Phase 2 backward from `last_loop_exit` -> `sig_ctx_end_pc` under `inv_ro`!
        for &(_sp, _ep, step_h) in &phase2_steps {
            let st_i = { let _h365 = ref_core(core, &mut tp, step_h)?; tp.inst_term(_h365, vec![(0, mem_ty, mem0_tm), (1, nat, ro0_tm), (2, b, goal_tm)]) };
            cur_safe = tp.mp(l, st_i, cur_safe);
        }

        // (c) Weaken `InvMemRo mem0 ro0 ==> inv_ro_eq mem0 ro0` at `sig_ctx_end_pc`!
        let h_at_sig_end_mem = {
            let sw = ref_core(core, &mut tp, vm.safe_weaken)?;
            let sig_end_tm = mk_cf_num(tp.arena_mut(), sig_ctx_end_pc as u64);
            let sw_i = tp.inst_term(
                sw,
                vec![(0, prog_ty, prog.term()), (1, nat, sig_end_tm), (2, inv_ty, inv_mem_ro), (3, inv_ty, inv_ro), (4, b, goal_tm)],
            );
            let rfmr = { let _h366 = ref_core(core, &mut tp, helpers.ro_from_mem_ro)?; tp.inst_term(_h366, vec![(0, mem_ty, mem0_tm), (1, nat, ro0_tm)]) };
            tp.mp_many(l, sw_i, &[rfmr, cur_safe])
        };

        // (d) `sig_ctx_end_pc` -> `sig_ctx_start_pc` via `sig_ctx_proof.combined_thm`!
        let h_at_sig_start = { let _h367 = tp.disch(l, h_pre_tm, h_at_sig_end_mem); tp.mp(l, sig_c_i, _h367) };

        // (e) `sig_ctx_start_pc` -> PC 0 via `hdr_imp_h`!
        let hdr_i = { let _h368 = ref_core(core, &mut tp, hdr_imp_h)?; tp.inst_term(_h368, vec![(0, mem_ty, mem0_tm), (1, nat, ro0_tm), (2, b, goal_tm)]) };
        let h_at_pc0 = tp.mp(l, hdr_i, h_at_sig_start);

        // (f) Lift into `init_inv_fn` and close via `close_checker_soundness`!
        let h_safe_init = {
            let fn_bt_s = { let _h369 = tp.beta_n(init_inv_fn, &[vh, vp, vc]); tp.sym(_h369) };
            let sf_p0 = { let _h370 = tp.arena_mut().mk_const0(C_CF_SAFE); let _h371 = mk_cf_num(tp.arena_mut(), 0); mk_app2(tp.arena_mut(), _h370, prog.term(), _h371) };
            let s0_fn = { let _h374 = { let _h372 = tp.app_eq(sf_p0, fn_bt_s); let _h373 = tp.refl(goal_tm); tp.mk_comb(_h372, _h373) }; tp.eq_mp(_h374, h_at_pc0) };
            { let _h375 = tp.disch_many(l, &[len_h_128, len_env_le], s0_fn); tp.forall_intro_many(l, &[(0, bytes), (1, bytes), (2, bytes)], _h375) }
        };
        let h_init = {
            let is_unf = ref_core(core, &mut tp, vm.init_state_unf)?;
            let is_i = tp.inst_term(is_unf, vec![(0, bytes, env_tm)]);
            let s1_c = tp.arena_mut().mk_const(C_SND, vec![regs_ty, pmr_ty]);
            let s2_c = tp.arena_mut().mk_const(C_SND, vec![nat, mr_ty]);
            let s3_c = tp.arena_mut().mk_const(C_SND, vec![mem_ty, nat]);
            let (_, _, is_rhs) = dest_eq_res(&tp, is_i.concl, "init is rhs")?;
            let (p1, pmr_v) = dest_app_res(&tp, is_rhs, "init is pmr")?;
            let (_, regs_v) = dest_app_res(&tp, p1, "init is regs")?;
            let (p2, mr_v) = dest_app_res(&tp, pmr_v, "init is mr")?;
            let (_, pc_v) = dest_app_res(&tp, p2, "init is pc")?;
            let (p3, ro_v) = dest_app_res(&tp, mr_v, "init is ro")?;
            let (_, mem_v) = dest_app_res(&tp, p3, "init is mem")?;
            let e1 = { let _h376 = tp.app_eq(s1_c, is_i); let _h377 = tp.snd_pair_step(l, regs_ty, pmr_ty, regs_v, pmr_v); tp.trans(_h376, _h377) };
            let e2 = { let _h378 = tp.app_eq(s2_c, e1); let _h379 = tp.snd_pair_step(l, nat, mr_ty, pc_v, mr_v); tp.trans(_h378, _h379) };
            let ro0_eq_len_env = { let _h380 = tp.app_eq(s3_c, e2); let _h381 = tp.snd_pair_step(l, mem_ty, nat, mem_v, ro_v); tp.trans(_h380, _h381) };
            let body_ok = { let _h382 = tp.refl(mem0_tm); let _h383 = tp.sym(ro0_eq_len_env); tp.conj(l, _h382, _h383) };
            let p_inv = { let _h384 = tp.beta_n(inv_mem_ro, &[regs0_tm, mem0_tm, len_env]); tp.eq_mp_rev(_h384, body_ok) };
            let fn_bt_s = { let _h385 = tp.beta_n(init_inv_fn, &[vh, vp, vc]); tp.sym(_h385) };
            let rw = { let _h389 = { let _h387 = { let _h386 = tp.refl(regs0_tm); tp.mk_comb(fn_bt_s, _h386) }; let _h388 = tp.refl(mem0_tm); tp.mk_comb(_h387, _h388) }; let _h390 = tp.refl(len_env); tp.mk_comb(_h389, _h390) };
            let p_fn = tp.eq_mp(rw, p_inv);
            { let _h391 = tp.disch_many(l, &[len_h_128, len_env_le], p_fn); tp.forall_intro_many(l, &[(0, bytes), (1, bytes), (2, bytes)], _h391) }
        };

        close_checker_soundness(
            core,
            &mut tp,
            bundle,
            code,
            prog.term(),
            init_inv_fn,
            h_safe_init,
            h_init,
            "karm64_eval_soundness_template",
        )?
    };

    verify_soundness_template_exact(core, soundness_thm, code)?;
    let checker_hash = ka_compiled.compiled.checker_hash;

    Ok(Karm64ForgedChecker {
        checker_hash,
        soundness_thm,
        compiled: ka_compiled,
        pkg_bundle,
        theory,
        corpus,
    })
}
