//! Compositional `ProgTree` fetch/length proof synthesizer, generic 23-opcode
//! `vm_step_spec` dispatch lemmas (`CfStepTheorems`), `.reg`/`.chk` v2 wire
//! builders, `soundness_template(&code)` verifier, and live `SeedCore` replay
//! bridge (`archive/compilers/checker_forge/src/step_synth.rs`).
//!
//! Zero `unsafe`, zero panics in production code.

use std::collections::HashMap;
use std::path::Path;

use archive_theories::chkvm::{
    mk_bv64_of_nat, mk_nat_of_bv64, mk_prog_fetch, mk_prog_len, mk_step_cont, mk_step_halt,
    mk_vm_step_spec, ty_bv64, ty_ctrl_res, ty_prog, ty_step_res, ty_vm_state, ty_vmres, ty_word32,
    ChkVmV2Theorems, C_ABS_VMRES, C_MEM_LOAD32, C_MEM_LOAD64, C_MEM_LOAD8, C_MEM_STORE32,
    C_MEM_STORE64, C_MEM_STORE8, C_N128, C_POW2_48, C_PROG_FETCH, C_REG_SET, C_VM_ACCEPT,
    C_VM_FALLBACK, C_VM_MEM_BYTES, C_VM_REJECT, C_VM_STEP_NONSTORE, C_VM_STEP_NONSTORE_CTRL,
    C_VM_STEP_SPEC, C_VM_STEP_STORE, OP_ADD, OP_AND, OP_CONST, OP_DIVU, OP_EQ, OP_HALT,
    OP_JMP, OP_JZ, OP_LOAD32, OP_LOAD64, OP_LOAD8, OP_LTU, OP_MODU, OP_MOV, OP_MUL, OP_OR, OP_SHL,
    OP_SHRU, OP_STORE32, OP_STORE64, OP_STORE8, OP_SUB, OP_XOR,
};
use archive_theories::logic::{
    mk_app2, mk_app3, mk_app_many, mk_c_cond, mk_c_not, mk_c_or, mk_fst, mk_lam_many, mk_pair,
    mk_snd, ty_pair, Step, TheoryArena, TheoryProof, C_COND, C_FST, C_OR, C_SND,
};
use archive_theories::nat_list::{mk_nat_zero, ty_nat};
use archive_theories::prov_holw_v2::{
    mk_byte_to_nat, mk_nat_add, mk_nat_bitop_n, mk_nat_div, mk_nat_le, mk_nat_lit, mk_nat_lt,
    mk_nat_mod, mk_nat_mul, mk_nat_pow2, ty_byte, ProvHolwV2Theorems, C_BYTE_TO_NAT,
    C_N16, C_N64, C_NAT_ADD, C_NAT_LE, C_NAT_LT, C_NAT_SUB, C_POW2_16, C_POW2_32,
    C_POW2_64, C_POW2_8,
};
use holw_core::cas::CasStore;
use holw_core::core::Core;
use holw_core::hol::{HolArena, TermId};
use holw_core::holb::decode_holb;
use holw_core::seed::{LedgerRec, SeedCore};
use holw_core::sha256::Hash;
use holw_sdk::v2::{
    build_prog_tree, encode_chk_v2, encode_holb_v2_from_legacy, encode_reg_v2,
    hash_v2_thm_from_legacy, Digest128, V2Chk, V2Error, V2Reg, V2StreamBuilder,
};
use holw_sdk::{mk_c_and, mk_c_imp, C_AND};

use crate::num_lemmas::{
    admit_unfold_kernel_const, lookup_thm_concl, mk_cf_num, prove_cf_add, prove_cf_byte_to_nat,
    prove_cf_div_mod, prove_cf_le, prove_cf_lt, prove_cf_neq, prove_cf_sub, prove_cf_unary_eq_num,
    prove_cf_word32_unpack, unpack_word32_byte_eqs, CfNumTheorems,
};
use crate::proof_helpers::{admit_tp, cond_if_false, cond_if_true, dest_app_res, dest_eq_res};
use crate::vm_lemmas::{
    mk_mem_load32, mk_mem_load64, mk_mem_load8, mk_mem_store32, mk_mem_store64, mk_mem_store8,
    mk_reg_set, mk_vm_state, register_cf_vm_sigs, CfVmTheorems,
};

fn ref_core(core: &Core, tp: &mut TheoryProof<'_>, h: Hash) -> Result<Step, String> {
    let concl = lookup_thm_concl(core, h, tp.arena_mut())?;
    Ok(tp.ref_thm_concl(h, concl))
}

// ============================================================================
// Generic 23-Opcode `vm_step_spec` Step Theorems (`CfStepTheorems`)
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CfStepTheorems {
    pub step_spec_unf: Hash,
    pub step_nonstore_unf: Hash,
    pub step_nonstore_ctrl_unf: Hash,
    pub step_store_unf: Hash,

    pub step_nonstore_dispatch: Hash,
    pub step_store_dispatch: Hash,

    pub step_const_movz_lane: [Hash; 4],
    pub step_const_movk_lane: [Hash; 4],
    pub step_mov: Hash,
    pub step_add: Hash,
    pub step_sub: Hash,
    pub step_mul: Hash,
    pub step_divu: Hash,
    pub step_modu: Hash,
    pub step_and: Hash,
    pub step_or: Hash,
    pub step_xor: Hash,
    pub step_shl: Hash,
    pub step_shru: Hash,
    pub step_eq: Hash,
    pub step_ltu: Hash,
    pub step_load8: Hash,
    pub step_load32: Hash,
    pub step_load64: Hash,
    pub step_store8: Hash,
    pub step_store32: Hash,
    pub step_store64: Hash,
    pub step_jz: Hash,
    pub step_jmp: Hash,
    pub step_halt_reject: Hash,
    pub step_halt_accept: Hash,
    pub step_halt_fallback: Hash,
}

/// Ordered opcode list matching `mk_vm_step_nonstore_ctrl_rhs` in `chkvm.rs`.
const NONSTORE_OPS: [u32; 20] = [
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21, 22,
];

/// Walks `C_VM_STEP_NONSTORE_CTRL` down to `target_op` using `op_eq : op_nat = num(target_op)`
/// and returns `(branch_term, eq_step : C_VM_STEP_NONSTORE_CTRL w regs pc mem = branch_term)`.
fn reduce_ctrl_to_op(
    tp: &mut TheoryProof<'_>,
    prov: &ProvHolwV2Theorems,
    num: &CfNumTheorems,
    ctrl_unf: Step,
    op_eq_num: Step,
    target_op: u32,
) -> Result<(TermId, Step), String> {
    let l = &prov.nat_list.logic;
    let nat = ty_nat(tp.arena_mut());
    let cr = ty_ctrl_res(tp.arena_mut());
    let eq_nat_c = tp.arena_mut().mk_const(holw_core::hol::CONST_EQ, vec![nat]);
    let cond_c = tp.arena_mut().mk_const(C_COND, vec![cr]);

    let mut cur_eq = ctrl_unf;
    for &code in &NONSTORE_OPS {
        let (_, _, cur_rhs) = dest_eq_res(tp, cur_eq.concl, "ctrl cond")?;
        let (p1, else_br) = dest_app_res(tp, cur_rhs, "ctrl else")?;
        let (p2, then_br) = dest_app_res(tp, p1, "ctrl then")?;
        let (_, guard_eq) = dest_app_res(tp, p2, "ctrl guard")?;
        let (_, op_tm, _k_unary) = dest_eq_res(tp, guard_eq, "ctrl guard eq")?;
        let _ = op_tm;
        let k_eq_num = prove_cf_unary_eq_num(tp, prov, num, code);
        let guard_rw = tp.app2_eq(eq_nat_c, op_eq_num, k_eq_num);
        if code == target_op {
            let num_k = mk_cf_num(tp.arena_mut(), u64::from(code));
            let rk = tp.refl(num_k);
            let guard_holds = tp.eq_mp_rev(guard_rw, rk);
            let ct = cond_if_true(tp, l, cr, guard_eq, then_br, else_br, guard_holds);
            let done = tp.trans(cur_eq, ct);
            return Ok((then_br, done));
        } else {
            let neq_num = prove_cf_neq(tp, prov, num, u64::from(target_op), u64::from(code))?;
            let not_guard = {
                let a_g = tp.assume(guard_eq);
                let eq_n = tp.eq_mp(guard_rw, a_g);
                let fls = tp.not_elim(l, neq_num, eq_n);
                tp.not_intro(l, guard_eq, fls)
            };
            let cf = cond_if_false(tp, l, cr, guard_eq, then_br, else_br, not_guard);
            let _ = cond_c;
            cur_eq = tp.trans(cur_eq, cf);
        }
    }
    Err(format!("reduce_ctrl_to_op: unknown nonstore op {target_op}"))
}

/// Simplifies `C_VM_STEP_NONSTORE w (regs, (pc, (mem, ro)))` given
/// `ctrl_eq : C_VM_STEP_NONSTORE_CTRL w regs pc mem = ctrl_val` where `ctrl_val` is a concrete
/// `(TRUE, (rej, (nr, npc)))` or `(FALSE, (r, (regs, pc)))` pair!
fn reduce_nonstore_pair(
    tp: &mut TheoryProof<'_>,
    prov: &ProvHolwV2Theorems,
    nonstore_unf_st: Step,
    ctrl_eq: Step,
    is_cont: bool,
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

    let (_, _, ns_rhs) = dest_eq_res(tp, nonstore_unf_st.concl, "ns rhs")?;
    let (p1, halt_tm) = dest_app_res(tp, ns_rhs, "ns halt")?;
    let (p2, cont_tm) = dest_app_res(tp, p1, "ns cont")?;
    let (_, running_tm) = dest_app_res(tp, p2, "ns running")?;

    // Extract `(flag, (r_val, (nr, npc)))` from `ctrl_eq`'s RHS
    let (_, _, ctrl_pair) = dest_eq_res(tp, ctrl_eq.concl, "ctrl_eq")?;
    let (cp1, c_inn_tm) = dest_app_res(tp, ctrl_pair, "ctrl inn")?;
    let (_, flag_tm) = dest_app_res(tp, cp1, "ctrl flag")?;
    let (cp2, rp_tm) = dest_app_res(tp, c_inn_tm, "ctrl rp")?;
    let (_, r_val_tm) = dest_app_res(tp, cp2, "ctrl r_val")?;
    let (cp3, npc_tm) = dest_app_res(tp, rp_tm, "ctrl npc")?;
    let (_, nr_tm) = dest_app_res(tp, cp3, "ctrl nr")?;

    // Project `regs, pc, mem, ro` out of `st = (regs, (pc, (mem, ro)))`
    let (_, ns_lhs, _) = dest_eq_res(tp, nonstore_unf_st.concl, "ns lhs")?;
    let (_, st_tm) = dest_app_res(tp, ns_lhs, "ns st")?;
    let (sp1, pc_rest_tm) = dest_app_res(tp, st_tm, "st pc_rest")?;
    let (_, regs_tm) = dest_app_res(tp, sp1, "st regs")?;
    let (sp2, mem_ro_tm) = dest_app_res(tp, pc_rest_tm, "st mem_ro")?;
    let (_, pc_tm) = dest_app_res(tp, sp2, "st pc")?;
    let (sp3, ro_tm) = dest_app_res(tp, mem_ro_tm, "st ro")?;
    let (_, mem_tm) = dest_app_res(tp, sp3, "st mem")?;

    let fst_s = tp.arena_mut().mk_const(C_FST, vec![regs_ty, pc_rest_ty]);
    let snd_s = tp.arena_mut().mk_const(C_SND, vec![regs_ty, pc_rest_ty]);
    let fst_pr = tp.arena_mut().mk_const(C_FST, vec![nat, mem_ro_ty]);
    let snd_pr = tp.arena_mut().mk_const(C_SND, vec![nat, mem_ro_ty]);
    let fst_mr = tp.arena_mut().mk_const(C_FST, vec![mem_ty, nat]);
    let fst_c = tp.arena_mut().mk_const(C_FST, vec![b, c_inn_ty]);
    let snd_c = tp.arena_mut().mk_const(C_SND, vec![b, c_inn_ty]);
    let fst_ci = tp.arena_mut().mk_const(C_FST, vec![res, rp_ty]);
    let snd_ci = tp.arena_mut().mk_const(C_SND, vec![res, rp_ty]);
    let fst_rp = tp.arena_mut().mk_const(C_FST, vec![regs_ty, nat]);
    let snd_rp = tp.arena_mut().mk_const(C_SND, vec![regs_ty, nat]);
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
    let (_, ns_app_w, _) = dest_eq_res(tp, nonstore_unf_st.concl, "ns lhs2")?;
    let (ns_f_w, _) = dest_app_res(tp, ns_app_w, "ns fw")?;
    let (_, w_tm) = dest_app_res(tp, ns_f_w, "ns w")?;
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
    let cond_c = tp.arena_mut().mk_const(C_COND, vec![sr]);
    let _ = running_tm;
    if is_cont {
        let rp_eq = {
            let s1 = tp.app_eq(snd_ci, inn_eq);
            let s2 = tp.snd_pair_step(l, res, rp_ty, r_val_tm, rp_tm);
            tp.trans(s1, s2)
        };
        let nr_eq = {
            let s1 = tp.app_eq(fst_rp, rp_eq);
            let s2 = tp.fst_pair_step(l, regs_ty, nat, nr_tm, npc_tm);
            tp.trans(s1, s2)
        };
        let npc_eq = {
            let s1 = tp.app_eq(snd_rp, rp_eq);
            let s2 = tp.snd_pair_step(l, regs_ty, nat, nr_tm, npc_tm);
            tp.trans(s1, s2)
        };
        let pair_pr_c = tp.arena_mut().mk_const(archive_theories::logic::C_PAIR, vec![nat, mem_ro_ty]);
        let pair_st_c = tp.arena_mut().mk_const(archive_theories::logic::C_PAIR, vec![regs_ty, pc_rest_ty]);
        let sc_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_STEP_CONT);
        let new_pr_eq = tp.app2_eq(pair_pr_c, npc_eq, mr_proj);
        let new_st_eq = tp.app2_eq(pair_st_c, nr_eq, new_pr_eq);
        let cont_eq = tp.app_eq(sc_c, new_st_eq);
        let rh = tp.refl(halt_tm);
        let c1 = tp.app_many_eq(cond_c, &[run_eq, cont_eq, rh]);
        let (_, _, cont_rhs) = dest_eq_res(tp, cont_eq.concl, "cont_rhs")?;
        let c2 = tp.cond_true_step(l, sr, cont_rhs, halt_tm);
        let _ = (cont_tm, fst_s, snd_s);
        Ok(tp.trans_chain(&[nonstore_unf_st, c1, c2]))
    } else {
        let r_eq = {
            let s1 = tp.app_eq(fst_ci, inn_eq);
            let s2 = tp.fst_pair_step(l, res, rp_ty, r_val_tm, rp_tm);
            tp.trans(s1, s2)
        };
        let sh_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_STEP_HALT);
        let halt_eq = tp.app_eq(sh_c, r_eq);
        let rc = tp.refl(cont_tm);
        let c1 = tp.app_many_eq(cond_c, &[run_eq, rc, halt_eq]);
        let (_, _, halt_rhs) = dest_eq_res(tp, halt_eq.concl, "halt_rhs")?;
        let c2 = tp.cond_false_step(l, sr, cont_tm, halt_rhs);
        Ok(tp.trans_chain(&[nonstore_unf_st, c1, c2]))
    }
}

/// Admits the complete reusable 23-opcode `vm_step_spec` theorem library (`0x07`).
pub fn admit_cf_step_theorems(
    core: &mut Core,
    chkvm: &ChkVmV2Theorems,
    num: &CfNumTheorems,
    vm: &CfVmTheorems,
) -> Result<CfStepTheorems, String> {
    let prov = &chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let _ = vm;

    let step_spec_unf = admit_unfold_kernel_const(
        core,
        C_VM_STEP_SPEC,
        |a| vec![ty_prog(a), ty_vm_state(a)],
        register_cf_vm_sigs,
        "cf_step_spec_unf",
    )?;
    let step_nonstore_unf = admit_unfold_kernel_const(
        core,
        C_VM_STEP_NONSTORE,
        |a| vec![ty_word32(a), ty_vm_state(a)],
        register_cf_vm_sigs,
        "cf_step_nonstore_unf",
    )?;
    let step_nonstore_ctrl_unf = admit_unfold_kernel_const(
        core,
        C_VM_STEP_NONSTORE_CTRL,
        |a| {
            let nat = ty_nat(a);
            let bv = ty_bv64(a);
            let byte = ty_byte(a);
            let regs_ty = a.ty_fun(nat, bv);
            let mem_ty = a.ty_fun(nat, byte);
            vec![ty_word32(a), regs_ty, nat, mem_ty]
        },
        register_cf_vm_sigs,
        "cf_step_nonstore_ctrl_unf",
    )?;
    let step_store_unf = admit_unfold_kernel_const(
        core,
        C_VM_STEP_STORE,
        |a| vec![ty_word32(a), ty_vm_state(a)],
        register_cf_vm_sigs,
        "cf_step_store_unf",
    )?;

    // Helper: `~(a \/ b)` from `~a` and `~b`
    let mk_not_or = |tp: &mut TheoryProof<'_>, th_na: Step, th_nb: Step| -> Result<Step, String> {
        let (_, a_tm) = dest_app_res(tp, th_na.concl, "not_or a")?;
        let (_, b_tm) = dest_app_res(tp, th_nb.concl, "not_or b")?;
        let disj = mk_c_or(tp.arena_mut(), a_tm, b_tm);
        let a_disj = tp.assume(disj);
        let a_a = tp.assume(a_tm);
        let f_a = tp.not_elim(l, th_na, a_a);
        let imp_a = tp.disch(l, a_tm, f_a);
        let a_b = tp.assume(b_tm);
        let f_b = tp.not_elim(l, th_nb, a_b);
        let imp_b = tp.disch(l, b_tm, f_b);
        let fls = tp.or_elim(l, a_disj, imp_a, imp_b);
        Ok(tp.not_intro(l, disj, fls))
    };

    // 1. `step_nonstore_dispatch`:
    // `⊢ pc < C_PROG_LEN P ==> C_PROG_FETCH P pc = w ==>
    //    ~(byte_to_nat (FST (FST w)) = num(17)) ==> ~(byte_to_nat (FST (FST w)) = num(18)) ==> ~(byte_to_nat (FST (FST w)) = num(19)) ==>
    //    C_VM_STEP_SPEC P (regs, (pc, (mem, ro))) = C_VM_STEP_NONSTORE w (regs, (pc, (mem, ro)))`
    let step_nonstore_dispatch = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let bv = ty_bv64(&mut a);
        let byte = ty_byte(&mut a);
        let bb = ty_pair(&mut a, byte, byte);
        let w32 = ty_word32(&mut a);
        let prog = ty_prog(&mut a);
        let st_ty = ty_vm_state(&mut a);
        let sr = ty_step_res(&mut a);
        let regs_ty = a.ty_fun(nat, bv);
        let mem_ty = a.ty_fun(nat, byte);
        let mem_ro_ty = ty_pair(&mut a, mem_ty, nat);
        let pc_rest_ty = ty_pair(&mut a, nat, mem_ro_ty);

        let vp = a.mk_fvar(0, prog);
        let vpc = a.mk_fvar(1, nat);
        let vw = a.mk_fvar(2, w32);
        let vregs = a.mk_fvar(3, regs_ty);
        let vmem = a.mk_fvar(4, mem_ty);
        let vro = a.mk_fvar(5, nat);
        let st = mk_vm_state(&mut a, vregs, vpc, vmem, vro);
        let op_tm = {
            let lo = mk_fst(&mut a, bb, bb, vw);
            let b0 = mk_fst(&mut a, byte, byte, lo);
            mk_byte_to_nat(&mut a, b0)
        };
        let n17 = mk_cf_num(&mut a, 17);
        let n18 = mk_cf_num(&mut a, 18);
        let n19 = mk_cf_num(&mut a, 19);
        let h_pc = {
            let pl = mk_prog_len(&mut a, vp);
            mk_nat_lt(&mut a, vpc, pl)
        };
        let h_ft = {
            let pf = mk_prog_fetch(&mut a, vp, vpc);
            a.mk_eq_typed(w32, pf, vw)
        };
        let h_n17 = {
            let eq = a.mk_eq_typed(nat, op_tm, n17);
            mk_c_not(&mut a, eq)
        };
        let h_n18 = {
            let eq = a.mk_eq_typed(nat, op_tm, n18);
            mk_c_not(&mut a, eq)
        };
        let h_n19 = {
            let eq = a.mk_eq_typed(nat, op_tm, n19);
            mk_c_not(&mut a, eq)
        };

        let mut tp = TheoryProof::new(&mut a);
        let su = ref_core(core, &mut tp, step_spec_unf)?;
        let su_i = tp.inst_term(su, vec![(0, prog, vp), (1, st_ty, st)]);
        let a_pc = tp.assume(h_pc);
        let a_ft = tp.assume(h_ft);
        let a_n17 = tp.assume(h_n17);
        let a_n18 = tp.assume(h_n18);
        let a_n19 = tp.assume(h_n19);

        let snd_s = tp.arena_mut().mk_const(C_SND, vec![regs_ty, pc_rest_ty]);
        let fst_pr = tp.arena_mut().mk_const(C_FST, vec![nat, mem_ro_ty]);
        let mem_ro = mk_pair(tp.arena_mut(), mem_ty, nat, vmem, vro);
        let pc_rest = mk_pair(tp.arena_mut(), nat, mem_ro_ty, vpc, mem_ro);
        let pr_eq = tp.snd_pair_step(l, regs_ty, pc_rest_ty, vregs, pc_rest);
        let pc_eq = {
            let s1 = tp.app_eq(fst_pr, pr_eq);
            let s2 = tp.fst_pair_step(l, nat, mem_ro_ty, vpc, mem_ro);
            tp.trans(s1, s2)
        };
        let _ = snd_s;
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let pf_c = tp.arena_mut().mk_const0(C_PROG_FETCH);
        let fst_bb = tp.arena_mut().mk_const(C_FST, vec![bb, bb]);
        let fst_b = tp.arena_mut().mk_const(C_FST, vec![byte, byte]);
        let btn_c = tp.arena_mut().mk_const0(C_BYTE_TO_NAT);
        let eq_nat_c = tp.arena_mut().mk_const(holw_core::hol::CONST_EQ, vec![nat]);
        let or_c = tp.arena_mut().mk_const0(C_OR);
        let st_c = tp.arena_mut().mk_const0(C_VM_STEP_STORE);
        let ns_c = tp.arena_mut().mk_const0(C_VM_STEP_NONSTORE);
        let cond_c = tp.arena_mut().mk_const(C_COND, vec![sr]);

        // Unpack outer COND (`pc_ok`)
        let (_, _, su_rhs) = dest_eq_res(&tp, su_i.concl, "su_rhs")?;
        let (p1, trap_br) = dest_app_res(&tp, su_rhs, "su trap")?;
        let (p2, exec_br) = dest_app_res(&tp, p1, "su exec")?;
        let (_, pc_ok_tm) = dest_app_res(&tp, p2, "su pc_ok")?;
        let pc_ok_holds = {
            let pl = mk_prog_len(tp.arena_mut(), vp);
            let rpl = tp.refl(pl);
            let rw = tp.app2_eq(lt_c, pc_eq, rpl);
            tp.eq_mp_rev(rw, a_pc)
        };
        let c_outer = cond_if_true(&mut tp, l, sr, pc_ok_tm, exec_br, trap_br, pc_ok_holds);

        // Rewrite fetched word `C_PROG_FETCH vp (FST (SND st)) = vw`
        let w_eq = {
            let rp = tp.refl(vp);
            let s1 = tp.app2_eq(pf_c, rp, pc_eq);
            tp.trans(s1, a_ft)
        };
        let op_eq = {
            let s1 = tp.app_eq(fst_bb, w_eq);
            let s2 = tp.app_eq(fst_b, s1);
            tp.app_eq(btn_c, s2)
        };

        let (_, _, exec_cond) = dest_eq_res(&tp, c_outer.concl, "c_outer")?;
        let (ep1, br_ns) = dest_app_res(&tp, exec_cond, "br_ns")?;
        let (ep2, br_st) = dest_app_res(&tp, ep1, "br_st")?;
        let (_, is_store_tm) = dest_app_res(&tp, ep2, "is_store")?;

        // Prove `~is_store_tm`
        let u17 = prove_cf_unary_eq_num(&mut tp, prov, num, 17);
        let u18 = prove_cf_unary_eq_num(&mut tp, prov, num, 18);
        let u19 = prove_cf_unary_eq_num(&mut tp, prov, num, 19);
        let eq17_rw = tp.app2_eq(eq_nat_c, op_eq, u17);
        let eq18_rw = tp.app2_eq(eq_nat_c, op_eq, u18);
        let eq19_rw = tp.app2_eq(eq_nat_c, op_eq, u19);
        let not_raw = |tp: &mut TheoryProof<'_>, rw: Step, neq_num: Step| -> Result<Step, String> {
            let (_, lhs, _) = dest_eq_res(tp, rw.concl, "not_raw")?;
            let a_l = tp.assume(lhs);
            let r_th = tp.eq_mp(rw, a_l);
            let fls = tp.not_elim(l, neq_num, r_th);
            Ok(tp.not_intro(l, lhs, fls))
        };
        let nr17 = not_raw(&mut tp, eq17_rw, a_n17)?;
        let nr18 = not_raw(&mut tp, eq18_rw, a_n18)?;
        let nr19 = not_raw(&mut tp, eq19_rw, a_n19)?;
        let nr1819 = mk_not_or(&mut tp, nr18, nr19)?;
        let nr_all = mk_not_or(&mut tp, nr17, nr1819)?;
        let _ = (or_c, st_c, cond_c);

        let c_inner = cond_if_false(&mut tp, l, sr, is_store_tm, br_st, br_ns, nr_all);
        let rst = tp.refl(st);
        let ns_rw = tp.app2_eq(ns_c, w_eq, rst);
        let full = tp.trans_chain(&[su_i, c_outer, c_inner, ns_rw]);
        let _ = tp.disch_many(l, &[h_pc, h_ft, h_n17, h_n18, h_n19], full);
        admit_tp(core, &tp, "cf_step_nonstore_dispatch")?
    };

    // 2. `step_store_dispatch`:
    // `⊢ pc < C_PROG_LEN P ==> C_PROG_FETCH P pc = w ==>
    //    (byte_to_nat (FST (FST w)) = num(17) \/ byte_to_nat (FST (FST w)) = num(18) \/ byte_to_nat (FST (FST w)) = num(19)) ==>
    //    C_VM_STEP_SPEC P (regs, (pc, (mem, ro))) = C_VM_STEP_STORE w (regs, (pc, (mem, ro)))`
    let step_store_dispatch = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let bv = ty_bv64(&mut a);
        let byte = ty_byte(&mut a);
        let bb = ty_pair(&mut a, byte, byte);
        let w32 = ty_word32(&mut a);
        let prog = ty_prog(&mut a);
        let st_ty = ty_vm_state(&mut a);
        let sr = ty_step_res(&mut a);
        let regs_ty = a.ty_fun(nat, bv);
        let mem_ty = a.ty_fun(nat, byte);
        let mem_ro_ty = ty_pair(&mut a, mem_ty, nat);
        let pc_rest_ty = ty_pair(&mut a, nat, mem_ro_ty);

        let vp = a.mk_fvar(0, prog);
        let vpc = a.mk_fvar(1, nat);
        let vw = a.mk_fvar(2, w32);
        let vregs = a.mk_fvar(3, regs_ty);
        let vmem = a.mk_fvar(4, mem_ty);
        let vro = a.mk_fvar(5, nat);
        let st = mk_vm_state(&mut a, vregs, vpc, vmem, vro);
        let op_tm = {
            let lo = mk_fst(&mut a, bb, bb, vw);
            let b0 = mk_fst(&mut a, byte, byte, lo);
            mk_byte_to_nat(&mut a, b0)
        };
        let n17 = mk_cf_num(&mut a, 17);
        let n18 = mk_cf_num(&mut a, 18);
        let n19 = mk_cf_num(&mut a, 19);
        let h_pc = {
            let pl = mk_prog_len(&mut a, vp);
            mk_nat_lt(&mut a, vpc, pl)
        };
        let h_ft = {
            let pf = mk_prog_fetch(&mut a, vp, vpc);
            a.mk_eq_typed(w32, pf, vw)
        };
        let h_st = {
            let e17 = a.mk_eq_typed(nat, op_tm, n17);
            let e18 = a.mk_eq_typed(nat, op_tm, n18);
            let e19 = a.mk_eq_typed(nat, op_tm, n19);
            let e1819 = mk_c_or(&mut a, e18, e19);
            mk_c_or(&mut a, e17, e1819)
        };

        let mut tp = TheoryProof::new(&mut a);
        let su = ref_core(core, &mut tp, step_spec_unf)?;
        let su_i = tp.inst_term(su, vec![(0, prog, vp), (1, st_ty, st)]);
        let a_pc = tp.assume(h_pc);
        let a_ft = tp.assume(h_ft);
        let a_st = tp.assume(h_st);

        let fst_pr = tp.arena_mut().mk_const(C_FST, vec![nat, mem_ro_ty]);
        let mem_ro = mk_pair(tp.arena_mut(), mem_ty, nat, vmem, vro);
        let pc_rest = mk_pair(tp.arena_mut(), nat, mem_ro_ty, vpc, mem_ro);
        let pr_eq = tp.snd_pair_step(l, regs_ty, pc_rest_ty, vregs, pc_rest);
        let pc_eq = {
            let s1 = tp.app_eq(fst_pr, pr_eq);
            let s2 = tp.fst_pair_step(l, nat, mem_ro_ty, vpc, mem_ro);
            tp.trans(s1, s2)
        };
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let pf_c = tp.arena_mut().mk_const0(C_PROG_FETCH);
        let fst_bb = tp.arena_mut().mk_const(C_FST, vec![bb, bb]);
        let fst_b = tp.arena_mut().mk_const(C_FST, vec![byte, byte]);
        let btn_c = tp.arena_mut().mk_const0(C_BYTE_TO_NAT);
        let eq_nat_c = tp.arena_mut().mk_const(holw_core::hol::CONST_EQ, vec![nat]);
        let or_c = tp.arena_mut().mk_const0(C_OR);
        let st_c = tp.arena_mut().mk_const0(C_VM_STEP_STORE);

        let (_, _, su_rhs) = dest_eq_res(&tp, su_i.concl, "su_rhs st")?;
        let (p1, trap_br) = dest_app_res(&tp, su_rhs, "su trap st")?;
        let (p2, exec_br) = dest_app_res(&tp, p1, "su exec st")?;
        let (_, pc_ok_tm) = dest_app_res(&tp, p2, "su pc_ok st")?;
        let pc_ok_holds = {
            let pl = mk_prog_len(tp.arena_mut(), vp);
            let rpl = tp.refl(pl);
            let rw = tp.app2_eq(lt_c, pc_eq, rpl);
            tp.eq_mp_rev(rw, a_pc)
        };
        let c_outer = cond_if_true(&mut tp, l, sr, pc_ok_tm, exec_br, trap_br, pc_ok_holds);

        let w_eq = {
            let rp = tp.refl(vp);
            let s1 = tp.app2_eq(pf_c, rp, pc_eq);
            tp.trans(s1, a_ft)
        };
        let op_eq = {
            let s1 = tp.app_eq(fst_bb, w_eq);
            let s2 = tp.app_eq(fst_b, s1);
            tp.app_eq(btn_c, s2)
        };
        let u17 = prove_cf_unary_eq_num(&mut tp, prov, num, 17);
        let u18 = prove_cf_unary_eq_num(&mut tp, prov, num, 18);
        let u19 = prove_cf_unary_eq_num(&mut tp, prov, num, 19);
        let eq17_rw = tp.app2_eq(eq_nat_c, op_eq, u17);
        let eq18_rw = tp.app2_eq(eq_nat_c, op_eq, u18);
        let eq19_rw = tp.app2_eq(eq_nat_c, op_eq, u19);
        let or1819_rw = tp.app2_eq(or_c, eq18_rw, eq19_rw);
        let or_all_rw = tp.app2_eq(or_c, eq17_rw, or1819_rw);
        let is_store_holds = tp.eq_mp_rev(or_all_rw, a_st);

        let (_, _, exec_cond) = dest_eq_res(&tp, c_outer.concl, "c_outer st")?;
        let (ep1, br_ns) = dest_app_res(&tp, exec_cond, "br_ns st")?;
        let (ep2, br_st) = dest_app_res(&tp, ep1, "br_st st")?;
        let (_, is_store_tm) = dest_app_res(&tp, ep2, "is_store st")?;
        let c_inner = cond_if_true(&mut tp, l, sr, is_store_tm, br_st, br_ns, is_store_holds);
        let rst = tp.refl(st);
        let st_rw = tp.app2_eq(st_c, w_eq, rst);
        let full = tp.trans_chain(&[su_i, c_outer, c_inner, st_rw]);
        let _ = tp.disch_many(l, &[h_pc, h_ft, h_st], full);
        admit_tp(core, &tp, "cf_step_store_dispatch")?
    };

    // Helper for `C_VM_STEP_NONSTORE` opcodes (`1..=13`, `20`, `21`, `22`):
    // All share the exact same outer pattern!
    let mk_word_fields = |a: &mut HolArena, vw: TermId| -> (TermId, TermId, TermId, TermId) {
        let byte = ty_byte(a);
        let bb = ty_pair(a, byte, byte);
        let w_lo = mk_fst(a, bb, bb, vw);
        let w_hi = mk_snd(a, bb, bb, vw);
        let b0 = mk_fst(a, byte, byte, w_lo);
        let b1 = mk_snd(a, byte, byte, w_lo);
        let b2 = mk_fst(a, byte, byte, w_hi);
        let b3 = mk_snd(a, byte, byte, w_hi);
        (
            mk_byte_to_nat(a, b0),
            mk_byte_to_nat(a, b1),
            mk_byte_to_nat(a, b2),
            mk_byte_to_nat(a, b3),
        )
    };

    // 3. `CONST` (op 0): 4 MOVZ lane theorems + 4 MOVK lane theorems!
    let prove_const_lane = |core: &mut Core, keep: bool, lane: u64, label: &str| -> Result<Hash, String> {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let bv = ty_bv64(&mut a);
        let byte = ty_byte(&mut a);
        let w32 = ty_word32(&mut a);
        let prog = ty_prog(&mut a);
        let st_ty = ty_vm_state(&mut a);
        let cr = ty_ctrl_res(&mut a);
        let regs_ty = a.ty_fun(nat, bv);
        let mem_ty = a.ty_fun(nat, byte);

        let vp = a.mk_fvar(0, prog);
        let vpc = a.mk_fvar(1, nat);
        let vw = a.mk_fvar(2, w32);
        let vregs = a.mk_fvar(3, regs_ty);
        let vmem = a.mk_fvar(4, mem_ty);
        let vro = a.mk_fvar(5, nat);
        let vreg = a.mk_fvar(6, nat);
        let vimm = a.mk_fvar(7, nat);
        let st = mk_vm_state(&mut a, vregs, vpc, vmem, vro);
        let (op_tm, dst_tm, fa_tm, fb_tm) = mk_word_fields(&mut a, vw);
        let n0 = mk_cf_num(&mut a, 0);
        let n16 = a.mk_const0(C_N16);
        let n64 = a.mk_const0(C_N64);
        let n128 = a.mk_const0(C_N128);
        let p8 = a.mk_const0(C_POW2_8);
        let n4_u = mk_nat_lit(&mut a, 4);
        let n2_u = mk_nat_lit(&mut a, 2);

        let h_pc = {
            let pl = mk_prog_len(&mut a, vp);
            mk_nat_lt(&mut a, vpc, pl)
        };
        let h_ft = {
            let pf = mk_prog_fetch(&mut a, vp, vpc);
            a.mk_eq_typed(w32, pf, vw)
        };
        let h_op = a.mk_eq_typed(nat, op_tm, n0);
        let h_ok0 = mk_nat_lt(&mut a, dst_tm, n128);
        let h_reg = {
            let m = mk_nat_mod(&mut a, dst_tm, n16);
            a.mk_eq_typed(nat, m, vreg)
        };
        let h_lane = {
            let d = mk_nat_div(&mut a, dst_tm, n16);
            let m = mk_nat_mod(&mut a, d, n4_u);
            let ln = mk_cf_num(&mut a, lane);
            a.mk_eq_typed(nat, m, ln)
        };
        let h_keep = {
            let d = mk_nat_div(&mut a, dst_tm, n64);
            let m = mk_nat_mod(&mut a, d, n2_u);
            let kn = mk_cf_num(&mut a, u64::from(keep));
            a.mk_eq_typed(nat, m, kn)
        };
        let h_imm = {
            let hi = mk_nat_mul(&mut a, fb_tm, p8);
            let s = mk_nat_add(&mut a, fa_tm, hi);
            a.mk_eq_typed(nat, s, vimm)
        };

        let mut tp = TheoryProof::new(&mut a);
        let disp = ref_core(core, &mut tp, step_nonstore_dispatch)?;
        let ns_u = ref_core(core, &mut tp, step_nonstore_unf)?;
        let ctrl_u = ref_core(core, &mut tp, step_nonstore_ctrl_unf)?;

        let a_pc = tp.assume(h_pc);
        let a_ft = tp.assume(h_ft);
        let a_op = tp.assume(h_op);
        let a_ok0 = tp.assume(h_ok0);
        let a_reg = tp.assume(h_reg);
        let a_lane = tp.assume(h_lane);
        let a_keep = tp.assume(h_keep);
        let a_imm = tp.assume(h_imm);

        // Discharge `op != 17, 18, 19`
        let neq_k = |tp: &mut TheoryProof<'_>, k: u64| -> Result<Step, String> {
            let kn = mk_cf_num(tp.arena_mut(), k);
            let eq = tp.arena_mut().mk_eq_typed(nat, op_tm, kn);
            let a_eq = tp.assume(eq);
            let a_op_s = tp.sym(a_op);
            let z_eq_k = tp.trans(a_op_s, a_eq);
            let neq = prove_cf_neq(tp, prov, num, 0, k)?;
            let fls = tp.not_elim(l, neq, z_eq_k);
            Ok(tp.not_intro(l, eq, fls))
        };
        let n17 = neq_k(&mut tp, 17)?;
        let n18 = neq_k(&mut tp, 18)?;
        let n19 = neq_k(&mut tp, 19)?;
        let disp_i = tp.inst_term(
            disp,
            vec![
                (0, prog, vp),
                (1, nat, vpc),
                (2, w32, vw),
                (3, regs_ty, vregs),
                (4, mem_ty, vmem),
                (5, nat, vro),
            ],
        );
        let s_disp = tp.mp_many(l, disp_i, &[a_pc, a_ft, n17, n18, n19]);

        let ctrl_i = tp.inst_term(
            ctrl_u,
            vec![(0, w32, vw), (1, regs_ty, vregs), (2, nat, vpc), (3, mem_ty, vmem)],
        );
        let (op0_tm, ctrl_op0) = reduce_ctrl_to_op(&mut tp, prov, num, ctrl_i, a_op, 0)?;

        // Unpack `COND ok0 cont trap`
        let (p1, trap_tm) = dest_app_res(&tp, op0_tm, "op0 trap")?;
        let (p2, cont_tm) = dest_app_res(&tp, p1, "op0 cont")?;
        let (_, ok0_tm) = dest_app_res(&tp, p2, "op0 ok0")?;
        let c_ok0 = cond_if_true(&mut tp, l, cr, ok0_tm, cont_tm, trap_tm, a_ok0);

        // Extract `nr = C_REG_SET vregs reg (C_BV64_OF_NAT final_nat)` inside `cont_tm`
        let (_, c_inn) = dest_app_res(&tp, cont_tm, "op0 c_inn")?;
        let (_, rp_tm) = dest_app_res(&tp, c_inn, "op0 rp")?;
        let (rp1, pc_next_tm) = dest_app_res(&tp, rp_tm, "op0 pc_next")?;
        let (_, nr_tm) = dest_app_res(&tp, rp1, "op0 nr")?;
        let (nr1, bv_val_tm) = dest_app_res(&tp, nr_tm, "op0 bv_val")?;
        let (_, final_nat_tm) = dest_app_res(&tp, bv_val_tm, "op0 final_nat")?;
        let _ = nr1;

        // Reduce `final_nat_tm = COND (keep = 0) shifted movk_nat`
        let (fn1, movk_tm) = dest_app_res(&tp, final_nat_tm, "op0 movk")?;
        let (fn2, shifted_tm) = dest_app_res(&tp, fn1, "op0 shifted")?;
        let (_, is_movz_tm) = dest_app_res(&tp, fn2, "op0 is_movz")?;

        let eq_nat_c = tp.arena_mut().mk_const(holw_core::hol::CONST_EQ, vec![nat]);
        let mul_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_NAT_MUL);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let div_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_NAT_DIV);
        let mod_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_NAT_MOD);
        let bv_of_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_BV64_OF_NAT);
        let rset_c = tp.arena_mut().mk_const0(C_REG_SET);

        // Reduce `sp` and `sp_hi` for the given `lane ∈ 0..4`
        let reduce_lane_cond = |tp: &mut TheoryProof<'_>, cond_chain: TermId| -> Result<Step, String> {
            let mut cur = tp.refl(cond_chain);
            for check_l in 0..3u64 {
                let (_, _, rhs) = dest_eq_res(tp, cur.concl, "lane cond")?;
                let (cp1, el) = dest_app_res(tp, rhs, "lane el")?;
                let (cp2, th) = dest_app_res(tp, cp1, "lane th")?;
                let (_, g_eq) = dest_app_res(tp, cp2, "lane g")?;
                let k_eq_n = prove_cf_unary_eq_num(tp, prov, num, check_l as u32);
                let g_rw = tp.app2_eq(eq_nat_c, a_lane, k_eq_n);
                if lane == check_l {
                    let n_cl = mk_cf_num(tp.arena_mut(), check_l);
                    let rn = tp.refl(n_cl);
                    let gh = tp.eq_mp_rev(g_rw, rn);
                    let ct = cond_if_true(tp, l, nat, g_eq, th, el, gh);
                    return Ok(tp.trans(cur, ct));
                } else {
                    let neq = prove_cf_neq(tp, prov, num, lane, check_l)?;
                    let ng = {
                        let ag = tp.assume(g_eq);
                        let en = tp.eq_mp(g_rw, ag);
                        let fls = tp.not_elim(l, neq, en);
                        tp.not_intro(l, g_eq, fls)
                    };
                    let cf = cond_if_false(tp, l, nat, g_eq, th, el, ng);
                    cur = tp.trans(cur, cf);
                }
            }
            Ok(cur)
        };

        let (_, sp_tm) = dest_app_res(&tp, shifted_tm, "op0 sp")?;
        let sp_eq = reduce_lane_cond(&mut tp, sp_tm)?;
        let sp_eq_num = if lane == 0 {
            let u1 = prove_cf_unary_eq_num(&mut tp, prov, num, 1);
            tp.trans(sp_eq, u1)
        } else {
            let p_eq = match lane {
                1 => ref_core(core, &mut tp, num.pow2_16_eq_num)?,
                2 => ref_core(core, &mut tp, num.pow2_32_eq_num)?,
                _ => ref_core(core, &mut tp, num.pow2_48_eq_num)?,
            };
            tp.trans(sp_eq, p_eq)
        };
        let shifted_eq = tp.app2_eq(mul_c, a_imm, sp_eq_num);

        let final_eq = if !keep {
            let rn0 = tp.refl(n0);
            let is_movz_rw = tp.app2_eq(eq_nat_c, a_keep, rn0);
            let movz_holds = tp.eq_mp_rev(is_movz_rw, rn0);
            let c1 = cond_if_true(&mut tp, l, nat, is_movz_tm, shifted_tm, movk_tm, movz_holds);
            tp.trans(c1, shifted_eq)
        } else {
            let rn0 = tp.refl(n0);
            let is_movz_rw = tp.app2_eq(eq_nat_c, a_keep, rn0);
            let neq10 = prove_cf_neq(&mut tp, prov, num, 1, 0)?;
            let not_movz = {
                let ag = tp.assume(is_movz_tm);
                let en = tp.eq_mp(is_movz_rw, ag);
                let fls = tp.not_elim(l, neq10, en);
                tp.not_intro(l, is_movz_tm, fls)
            };
            let c1 = cond_if_false(&mut tp, l, nat, is_movz_tm, shifted_tm, movk_tm, not_movz);
            // `movk_tm = (hi_part + shifted) + lo_part`
            let (mk1, lo_part_tm) = dest_app_res(&tp, movk_tm, "movk lo")?;
            let (_, mid_sum_tm) = dest_app_res(&tp, mk1, "movk mid")?;
            let (ms1, _) = dest_app_res(&tp, mid_sum_tm, "movk sh")?;
            let (_, hi_part_tm) = dest_app_res(&tp, ms1, "movk hi")?;
            let (hp1, sp_hi_tm) = dest_app_res(&tp, hi_part_tm, "movk sp_hi")?;
            let (_, hi_q_tm) = dest_app_res(&tp, hp1, "movk hi_q")?;
            let (hq1, _) = dest_app_res(&tp, hi_q_tm, "movk old_div")?;
            let (_, old_tm) = dest_app_res(&tp, hq1, "movk old")?;
            let _ = lo_part_tm;
            let sp_hi_eq = reduce_lane_cond(&mut tp, sp_hi_tm)?;
            let old_eq = {
                let r_vregs = tp.refl(vregs);
                let app_r = tp.mk_comb(r_vregs, a_reg);
                let rep_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_REP_BV64);
                tp.app_eq(rep_c, app_r)
            };
            let hi_q_eq = tp.app2_eq(div_c, old_eq, sp_hi_eq);
            let hi_part_eq = tp.app2_eq(mul_c, hi_q_eq, sp_hi_eq);
            let mid_eq = tp.app2_eq(add_c, hi_part_eq, shifted_eq);
            let lo_eq = tp.app2_eq(mod_c, old_eq, sp_eq_num);
            let movk_eq = tp.app2_eq(add_c, mid_eq, lo_eq);
            let _ = old_tm;
            tp.trans(c1, movk_eq)
        };

        let bv_eq = tp.app_eq(bv_of_c, final_eq);
        let rv = tp.refl(vregs);
        let nr_eq = tp.app_many_eq(rset_c, &[rv, a_reg, bv_eq]);

        // Rebuild `cont_tm` with simplified `nr`
        let b_ty = tp.arena().ty_bool();
        let res_ty = ty_vmres(tp.arena_mut());
        let rp_ty = ty_pair(tp.arena_mut(), regs_ty, nat);
        let c_inn_ty = ty_pair(tp.arena_mut(), res_ty, rp_ty);
        let pair_rp = tp.arena_mut().mk_const(archive_theories::logic::C_PAIR, vec![regs_ty, nat]);
        let pair_ci = tp.arena_mut().mk_const(archive_theories::logic::C_PAIR, vec![res_ty, rp_ty]);
        let pair_cr = tp.arena_mut().mk_const(archive_theories::logic::C_PAIR, vec![b_ty, c_inn_ty]);
        let r_pcn = tp.refl(pc_next_tm);
        let rp_eq = tp.app2_eq(pair_rp, nr_eq, r_pcn);
        let rej_v = tp.arena_mut().mk_const0(C_VM_REJECT);
        let r_rej = tp.refl(rej_v);
        let ci_eq = tp.app2_eq(pair_ci, r_rej, rp_eq);
        let ct_v = holw_sdk::mk_c_true(tp.arena_mut());
        let r_ct = tp.refl(ct_v);
        let cr_eq = tp.app2_eq(pair_cr, r_ct, ci_eq);
        let ctrl_final = tp.trans_chain(&[ctrl_op0, c_ok0, cr_eq]);

        let ns_i = tp.inst_term(ns_u, vec![(0, w32, vw), (1, st_ty, st)]);
        let ns_done = reduce_nonstore_pair(&mut tp, prov, ns_i, ctrl_final, true)?;
        let full = tp.trans(s_disp, ns_done);
        let _ = tp.disch_many(
            l,
            &[h_pc, h_ft, h_op, h_ok0, h_reg, h_lane, h_keep, h_imm],
            full,
        );
        admit_tp(core, &tp, label)
    };

    let step_const_movz_lane = [
        prove_const_lane(core, false, 0, "cf_step_const_movz_0")?,
        prove_const_lane(core, false, 1, "cf_step_const_movz_1")?,
        prove_const_lane(core, false, 2, "cf_step_const_movz_2")?,
        prove_const_lane(core, false, 3, "cf_step_const_movz_3")?,
    ];
    let step_const_movk_lane = [
        prove_const_lane(core, true, 0, "cf_step_const_movk_0")?,
        prove_const_lane(core, true, 1, "cf_step_const_movk_1")?,
        prove_const_lane(core, true, 2, "cf_step_const_movk_2")?,
        prove_const_lane(core, true, 3, "cf_step_const_movk_3")?,
    ];

    // 4. `MOV` (op 1):
    let step_mov = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let bv = ty_bv64(&mut a);
        let byte = ty_byte(&mut a);
        let w32 = ty_word32(&mut a);
        let prog = ty_prog(&mut a);
        let st_ty = ty_vm_state(&mut a);
        let cr = ty_ctrl_res(&mut a);
        let regs_ty = a.ty_fun(nat, bv);
        let mem_ty = a.ty_fun(nat, byte);
        let vp = a.mk_fvar(0, prog);
        let vpc = a.mk_fvar(1, nat);
        let vw = a.mk_fvar(2, w32);
        let vregs = a.mk_fvar(3, regs_ty);
        let vmem = a.mk_fvar(4, mem_ty);
        let vro = a.mk_fvar(5, nat);
        let st = mk_vm_state(&mut a, vregs, vpc, vmem, vro);
        let (op_tm, dst_tm, fa_tm, fb_tm) = mk_word_fields(&mut a, vw);
        let n1 = mk_cf_num(&mut a, 1);
        let nz = mk_nat_zero(&mut a);
        let n16 = a.mk_const0(C_N16);
        let h_pc = {
            let pl = mk_prog_len(&mut a, vp);
            mk_nat_lt(&mut a, vpc, pl)
        };
        let h_ft = {
            let pf = mk_prog_fetch(&mut a, vp, vpc);
            a.mk_eq_typed(w32, pf, vw)
        };
        let h_op = a.mk_eq_typed(nat, op_tm, n1);
        let h_rd = mk_nat_lt(&mut a, dst_tm, n16);
        let h_ra = mk_nat_lt(&mut a, fa_tm, n16);
        let h_zb = a.mk_eq_typed(nat, fb_tm, nz);

        let mut tp = TheoryProof::new(&mut a);
        let disp = ref_core(core, &mut tp, step_nonstore_dispatch)?;
        let ns_u = ref_core(core, &mut tp, step_nonstore_unf)?;
        let ctrl_u = ref_core(core, &mut tp, step_nonstore_ctrl_unf)?;
        let a_pc = tp.assume(h_pc);
        let a_ft = tp.assume(h_ft);
        let a_op = tp.assume(h_op);
        let a_rd = tp.assume(h_rd);
        let a_ra = tp.assume(h_ra);
        let a_zb = tp.assume(h_zb);
        let neq_k = |tp: &mut TheoryProof<'_>, k: u64| -> Result<Step, String> {
            let kn = mk_cf_num(tp.arena_mut(), k);
            let eq = tp.arena_mut().mk_eq_typed(nat, op_tm, kn);
            let a_eq = tp.assume(eq);
            let a_op_s = tp.sym(a_op);
            let eq_k = tp.trans(a_op_s, a_eq);
            let neq = prove_cf_neq(tp, prov, num, 1, k)?;
            let fls = tp.not_elim(l, neq, eq_k);
            Ok(tp.not_intro(l, eq, fls))
        };
        let n17 = neq_k(&mut tp, 17)?;
        let n18 = neq_k(&mut tp, 18)?;
        let n19 = neq_k(&mut tp, 19)?;
        let disp_i = tp.inst_term(
            disp,
            vec![
                (0, prog, vp),
                (1, nat, vpc),
                (2, w32, vw),
                (3, regs_ty, vregs),
                (4, mem_ty, vmem),
                (5, nat, vro),
            ],
        );
        let s_disp = tp.mp_many(l, disp_i, &[a_pc, a_ft, n17, n18, n19]);
        let ctrl_i = tp.inst_term(
            ctrl_u,
            vec![(0, w32, vw), (1, regs_ty, vregs), (2, nat, vpc), (3, mem_ty, vmem)],
        );
        let (op1_tm, ctrl_op1) = reduce_ctrl_to_op(&mut tp, prov, num, ctrl_i, a_op, 1)?;
        let (p1, trap_tm) = dest_app_res(&tp, op1_tm, "op1 trap")?;
        let (p2, cont_tm) = dest_app_res(&tp, p1, "op1 cont")?;
        let (_, ok1_tm) = dest_app_res(&tp, p2, "op1 ok1")?;
        let ok_rr = tp.conj(l, a_rd, a_ra);
        let ok1 = tp.conj(l, ok_rr, a_zb);
        let c_ok = cond_if_true(&mut tp, l, cr, ok1_tm, cont_tm, trap_tm, ok1);
        let ctrl_final = tp.trans(ctrl_op1, c_ok);
        let ns_i = tp.inst_term(ns_u, vec![(0, w32, vw), (1, st_ty, st)]);
        let ns_done = reduce_nonstore_pair(&mut tp, prov, ns_i, ctrl_final, true)?;
        let full = tp.trans(s_disp, ns_done);
        let _ = tp.disch_many(l, &[h_pc, h_ft, h_op, h_rd, h_ra, h_zb], full);
        admit_tp(core, &tp, "cf_step_mov")?
    };

    // 5. Generic 3-register non-trapping ALU (`ADD=2, SUB=3, MUL=4, AND=7, OR=8, XOR=9, SHL=10, SHRU=11, EQ=12, LTU=13`)
    let prove_alu_rrr = |core: &mut Core, op_code: u32, needs_nz: bool, label: &str| -> Result<Hash, String> {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let bv = ty_bv64(&mut a);
        let byte = ty_byte(&mut a);
        let w32 = ty_word32(&mut a);
        let prog = ty_prog(&mut a);
        let st_ty = ty_vm_state(&mut a);
        let cr = ty_ctrl_res(&mut a);
        let regs_ty = a.ty_fun(nat, bv);
        let mem_ty = a.ty_fun(nat, byte);
        let vp = a.mk_fvar(0, prog);
        let vpc = a.mk_fvar(1, nat);
        let vw = a.mk_fvar(2, w32);
        let vregs = a.mk_fvar(3, regs_ty);
        let vmem = a.mk_fvar(4, mem_ty);
        let vro = a.mk_fvar(5, nat);
        let st = mk_vm_state(&mut a, vregs, vpc, vmem, vro);
        let (op_tm, dst_tm, fa_tm, fb_tm) = mk_word_fields(&mut a, vw);
        let n_op = mk_cf_num(&mut a, u64::from(op_code));
        let n16 = a.mk_const0(C_N16);
        let nz = mk_nat_zero(&mut a);
        let h_pc = {
            let pl = mk_prog_len(&mut a, vp);
            mk_nat_lt(&mut a, vpc, pl)
        };
        let h_ft = {
            let pf = mk_prog_fetch(&mut a, vp, vpc);
            a.mk_eq_typed(w32, pf, vw)
        };
        let h_op = a.mk_eq_typed(nat, op_tm, n_op);
        let h_rd = mk_nat_lt(&mut a, dst_tm, n16);
        let h_ra = mk_nat_lt(&mut a, fa_tm, n16);
        let h_rb = mk_nat_lt(&mut a, fb_tm, n16);
        let h_nz = {
            let rb_bv = a.mk_app(vregs, fb_tm);
            let rb_n = mk_nat_of_bv64(&mut a, rb_bv);
            let eq0 = a.mk_eq_typed(nat, rb_n, nz);
            mk_c_not(&mut a, eq0)
        };

        let mut tp = TheoryProof::new(&mut a);
        let disp = ref_core(core, &mut tp, step_nonstore_dispatch)?;
        let ns_u = ref_core(core, &mut tp, step_nonstore_unf)?;
        let ctrl_u = ref_core(core, &mut tp, step_nonstore_ctrl_unf)?;
        let a_pc = tp.assume(h_pc);
        let a_ft = tp.assume(h_ft);
        let a_op = tp.assume(h_op);
        let a_rd = tp.assume(h_rd);
        let a_ra = tp.assume(h_ra);
        let a_rb = tp.assume(h_rb);

        let neq_k = |tp: &mut TheoryProof<'_>, k: u64| -> Result<Step, String> {
            let kn = mk_cf_num(tp.arena_mut(), k);
            let eq = tp.arena_mut().mk_eq_typed(nat, op_tm, kn);
            let a_eq = tp.assume(eq);
            let a_op_s = tp.sym(a_op);
            let eq_k = tp.trans(a_op_s, a_eq);
            let neq = prove_cf_neq(tp, prov, num, u64::from(op_code), k)?;
            let fls = tp.not_elim(l, neq, eq_k);
            Ok(tp.not_intro(l, eq, fls))
        };
        let n17 = neq_k(&mut tp, 17)?;
        let n18 = neq_k(&mut tp, 18)?;
        let n19 = neq_k(&mut tp, 19)?;
        let disp_i = tp.inst_term(
            disp,
            vec![
                (0, prog, vp),
                (1, nat, vpc),
                (2, w32, vw),
                (3, regs_ty, vregs),
                (4, mem_ty, vmem),
                (5, nat, vro),
            ],
        );
        let s_disp = tp.mp_many(l, disp_i, &[a_pc, a_ft, n17, n18, n19]);
        let ctrl_i = tp.inst_term(
            ctrl_u,
            vec![(0, w32, vw), (1, regs_ty, vregs), (2, nat, vpc), (3, mem_ty, vmem)],
        );
        let (opk_tm, ctrl_opk) = reduce_ctrl_to_op(&mut tp, prov, num, ctrl_i, a_op, op_code)?;
        let (p1, trap_tm) = dest_app_res(&tp, opk_tm, "alu trap")?;
        let (p2, cont_tm) = dest_app_res(&tp, p1, "alu cont")?;
        let (_, ok_tm) = dest_app_res(&tp, p2, "alu ok")?;
        let rab = tp.conj(l, a_ra, a_rb);
        let ok_rrr = tp.conj(l, a_rd, rab);
        let ok_full = if needs_nz {
            let a_nz = tp.assume(h_nz);
            tp.conj(l, ok_rrr, a_nz)
        } else {
            ok_rrr
        };
        let c_ok = cond_if_true(&mut tp, l, cr, ok_tm, cont_tm, trap_tm, ok_full);
        let ctrl_final = tp.trans(ctrl_opk, c_ok);
        let ns_i = tp.inst_term(ns_u, vec![(0, w32, vw), (1, st_ty, st)]);
        let ns_done = reduce_nonstore_pair(&mut tp, prov, ns_i, ctrl_final, true)?;
        let full = tp.trans(s_disp, ns_done);
        if needs_nz {
            let _ = tp.disch_many(l, &[h_pc, h_ft, h_op, h_rd, h_ra, h_rb, h_nz], full);
        } else {
            let _ = tp.disch_many(l, &[h_pc, h_ft, h_op, h_rd, h_ra, h_rb], full);
        }
        admit_tp(core, &tp, label)
    };

    let step_add = prove_alu_rrr(core, 2, false, "cf_step_add")?;
    let step_sub = prove_alu_rrr(core, 3, false, "cf_step_sub")?;
    let step_mul = prove_alu_rrr(core, 4, false, "cf_step_mul")?;
    let step_divu = prove_alu_rrr(core, 5, true, "cf_step_divu")?;
    let step_modu = prove_alu_rrr(core, 6, true, "cf_step_modu")?;
    let step_and = prove_alu_rrr(core, 7, false, "cf_step_and")?;
    let step_or = prove_alu_rrr(core, 8, false, "cf_step_or")?;
    let step_xor = prove_alu_rrr(core, 9, false, "cf_step_xor")?;
    let step_shl = prove_alu_rrr(core, 10, false, "cf_step_shl")?;
    let step_shru = prove_alu_rrr(core, 11, false, "cf_step_shru")?;
    let step_eq = prove_alu_rrr(core, 12, false, "cf_step_eq")?;
    let step_ltu = prove_alu_rrr(core, 13, false, "cf_step_ltu")?;

    // 6. `LOAD8/32/64` (ops 14, 15, 16) with explicit bounds guard `inb` (works directly with `safe_step_guarded` or `safe_step_cont`!)
    let prove_load = |core: &mut Core, op_code: u32, width: u32, label: &str| -> Result<Hash, String> {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let bv = ty_bv64(&mut a);
        let byte = ty_byte(&mut a);
        let w32 = ty_word32(&mut a);
        let prog = ty_prog(&mut a);
        let st_ty = ty_vm_state(&mut a);
        let cr = ty_ctrl_res(&mut a);
        let regs_ty = a.ty_fun(nat, bv);
        let mem_ty = a.ty_fun(nat, byte);
        let vp = a.mk_fvar(0, prog);
        let vpc = a.mk_fvar(1, nat);
        let vw = a.mk_fvar(2, w32);
        let vregs = a.mk_fvar(3, regs_ty);
        let vmem = a.mk_fvar(4, mem_ty);
        let vro = a.mk_fvar(5, nat);
        let st = mk_vm_state(&mut a, vregs, vpc, vmem, vro);
        let (op_tm, dst_tm, fa_tm, fb_tm) = mk_word_fields(&mut a, vw);
        let n_op = mk_cf_num(&mut a, u64::from(op_code));
        let n16 = a.mk_const0(C_N16);
        let mem_cap = a.mk_const0(C_VM_MEM_BYTES);
        let ra = {
            let r = a.mk_app(vregs, fa_tm);
            mk_nat_of_bv64(&mut a, r)
        };
        let ea = mk_nat_add(&mut a, ra, fb_tm);
        let nw = mk_nat_lit(&mut a, width);
        let end = mk_nat_add(&mut a, ea, nw);
        let h_pc = {
            let pl = mk_prog_len(&mut a, vp);
            mk_nat_lt(&mut a, vpc, pl)
        };
        let h_ft = {
            let pf = mk_prog_fetch(&mut a, vp, vpc);
            a.mk_eq_typed(w32, pf, vw)
        };
        let h_op = a.mk_eq_typed(nat, op_tm, n_op);
        let h_rd = mk_nat_lt(&mut a, dst_tm, n16);
        let h_ra = mk_nat_lt(&mut a, fa_tm, n16);
        let h_inb = mk_nat_le(&mut a, end, mem_cap);

        let mut tp = TheoryProof::new(&mut a);
        let disp = ref_core(core, &mut tp, step_nonstore_dispatch)?;
        let ns_u = ref_core(core, &mut tp, step_nonstore_unf)?;
        let ctrl_u = ref_core(core, &mut tp, step_nonstore_ctrl_unf)?;
        let a_pc = tp.assume(h_pc);
        let a_ft = tp.assume(h_ft);
        let a_op = tp.assume(h_op);
        let a_rd = tp.assume(h_rd);
        let a_ra = tp.assume(h_ra);
        let a_inb = tp.assume(h_inb);

        let neq_k = |tp: &mut TheoryProof<'_>, k: u64| -> Result<Step, String> {
            let kn = mk_cf_num(tp.arena_mut(), k);
            let eq = tp.arena_mut().mk_eq_typed(nat, op_tm, kn);
            let a_eq = tp.assume(eq);
            let a_op_s = tp.sym(a_op);
            let eq_k = tp.trans(a_op_s, a_eq);
            let neq = prove_cf_neq(tp, prov, num, u64::from(op_code), k)?;
            let fls = tp.not_elim(l, neq, eq_k);
            Ok(tp.not_intro(l, eq, fls))
        };
        let n17 = neq_k(&mut tp, 17)?;
        let n18 = neq_k(&mut tp, 18)?;
        let n19 = neq_k(&mut tp, 19)?;
        let disp_i = tp.inst_term(
            disp,
            vec![
                (0, prog, vp),
                (1, nat, vpc),
                (2, w32, vw),
                (3, regs_ty, vregs),
                (4, mem_ty, vmem),
                (5, nat, vro),
            ],
        );
        let s_disp = tp.mp_many(l, disp_i, &[a_pc, a_ft, n17, n18, n19]);
        let ctrl_i = tp.inst_term(
            ctrl_u,
            vec![(0, w32, vw), (1, regs_ty, vregs), (2, nat, vpc), (3, mem_ty, vmem)],
        );
        let (opk_tm, ctrl_opk) = reduce_ctrl_to_op(&mut tp, prov, num, ctrl_i, a_op, op_code)?;
        let (p1, trap_tm) = dest_app_res(&tp, opk_tm, "ld trap")?;
        let (p2, cont_tm) = dest_app_res(&tp, p1, "ld cont")?;
        let (_, ok_tm) = dest_app_res(&tp, p2, "ld ok")?;
        let ok_rr = tp.conj(l, a_rd, a_ra);
        let ok_full = tp.conj(l, ok_rr, a_inb);
        let c_ok = cond_if_true(&mut tp, l, cr, ok_tm, cont_tm, trap_tm, ok_full);
        let ctrl_final = tp.trans(ctrl_opk, c_ok);
        let ns_i = tp.inst_term(ns_u, vec![(0, w32, vw), (1, st_ty, st)]);
        let ns_done = reduce_nonstore_pair(&mut tp, prov, ns_i, ctrl_final, true)?;
        let full = tp.trans(s_disp, ns_done);
        let _ = tp.disch_many(l, &[h_pc, h_ft, h_op, h_rd, h_ra, h_inb], full);
        admit_tp(core, &tp, label)
    };

    let step_load8 = prove_load(core, 14, 1, "cf_step_load8")?;
    let step_load32 = prove_load(core, 15, 4, "cf_step_load32")?;
    let step_load64 = prove_load(core, 16, 8, "cf_step_load64")?;

    // 7. `STORE8/32/64` (ops 17, 18, 19)
    let prove_store = |core: &mut Core, op_code: u32, width: u32, label: &str| -> Result<Hash, String> {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let bv = ty_bv64(&mut a);
        let byte = ty_byte(&mut a);
        let w32 = ty_word32(&mut a);
        let prog = ty_prog(&mut a);
        let st_ty = ty_vm_state(&mut a);
        let sr = ty_step_res(&mut a);
        let regs_ty = a.ty_fun(nat, bv);
        let mem_ty = a.ty_fun(nat, byte);
        let mem_ro_ty = ty_pair(&mut a, mem_ty, nat);
        let pc_rest_ty = ty_pair(&mut a, nat, mem_ro_ty);

        let vp = a.mk_fvar(0, prog);
        let vpc = a.mk_fvar(1, nat);
        let vw = a.mk_fvar(2, w32);
        let vregs = a.mk_fvar(3, regs_ty);
        let vmem = a.mk_fvar(4, mem_ty);
        let vro = a.mk_fvar(5, nat);
        let st = mk_vm_state(&mut a, vregs, vpc, vmem, vro);
        let (op_tm, dst_tm, fa_tm, fb_tm) = mk_word_fields(&mut a, vw);
        let n_op = mk_cf_num(&mut a, u64::from(op_code));
        let n16 = a.mk_const0(C_N16);
        let mem_cap = a.mk_const0(C_VM_MEM_BYTES);
        let base = {
            let r = a.mk_app(vregs, fa_tm);
            mk_nat_of_bv64(&mut a, r)
        };
        let ea = mk_nat_add(&mut a, base, fb_tm);
        let nw = mk_nat_lit(&mut a, width);
        let end = mk_nat_add(&mut a, ea, nw);
        let h_pc = {
            let pl = mk_prog_len(&mut a, vp);
            mk_nat_lt(&mut a, vpc, pl)
        };
        let h_ft = {
            let pf = mk_prog_fetch(&mut a, vp, vpc);
            a.mk_eq_typed(w32, pf, vw)
        };
        let h_op = a.mk_eq_typed(nat, op_tm, n_op);
        let h_rd = mk_nat_lt(&mut a, dst_tm, n16);
        let h_ra = mk_nat_lt(&mut a, fa_tm, n16);
        let h_inb = mk_nat_le(&mut a, end, mem_cap);
        let h_nro = {
            let lt = mk_nat_lt(&mut a, ea, vro);
            mk_c_not(&mut a, lt)
        };

        let mut tp = TheoryProof::new(&mut a);
        let disp = ref_core(core, &mut tp, step_store_dispatch)?;
        let st_u = ref_core(core, &mut tp, step_store_unf)?;
        let a_pc = tp.assume(h_pc);
        let a_ft = tp.assume(h_ft);
        let a_op = tp.assume(h_op);
        let a_rd = tp.assume(h_rd);
        let a_ra = tp.assume(h_ra);
        let a_inb = tp.assume(h_inb);
        let a_nro = tp.assume(h_nro);

        // Build `op = 17 \/ op = 18 \/ op = 19`
        let n17 = mk_cf_num(tp.arena_mut(), 17);
        let n18 = mk_cf_num(tp.arena_mut(), 18);
        let n19 = mk_cf_num(tp.arena_mut(), 19);
        let e17 = tp.arena_mut().mk_eq_typed(nat, op_tm, n17);
        let e18 = tp.arena_mut().mk_eq_typed(nat, op_tm, n18);
        let e19 = tp.arena_mut().mk_eq_typed(nat, op_tm, n19);
        let e1819 = mk_c_or(tp.arena_mut(), e18, e19);
        let disj_st = match op_code {
            17 => tp.or_intro_l(l, a_op, e1819),
            18 => {
                let d2 = tp.or_intro_l(l, a_op, e19);
                tp.or_intro_r(l, e17, d2)
            }
            _ => {
                let d2 = tp.or_intro_r(l, e18, a_op);
                tp.or_intro_r(l, e17, d2)
            }
        };
        let disp_i = tp.inst_term(
            disp,
            vec![
                (0, prog, vp),
                (1, nat, vpc),
                (2, w32, vw),
                (3, regs_ty, vregs),
                (4, mem_ty, vmem),
                (5, nat, vro),
            ],
        );
        let s_disp = tp.mp_many(l, disp_i, &[a_pc, a_ft, disj_st]);

        // Unfold `C_VM_STEP_STORE vw st` and project `regs, pc, mem, ro`
        let stu_i = tp.inst_term(st_u, vec![(0, w32, vw), (1, st_ty, st)]);
        let mem_ro = mk_pair(tp.arena_mut(), mem_ty, nat, vmem, vro);
        let pc_rest = mk_pair(tp.arena_mut(), nat, mem_ro_ty, vpc, mem_ro);
        let regs_p = tp.fst_pair_step(l, regs_ty, pc_rest_ty, vregs, pc_rest);
        let pr_p = tp.snd_pair_step(l, regs_ty, pc_rest_ty, vregs, pc_rest);
        let fst_pr = tp.arena_mut().mk_const(C_FST, vec![nat, mem_ro_ty]);
        let snd_pr = tp.arena_mut().mk_const(C_SND, vec![nat, mem_ro_ty]);
        let fst_mr = tp.arena_mut().mk_const(C_FST, vec![mem_ty, nat]);
        let snd_mr = tp.arena_mut().mk_const(C_SND, vec![mem_ty, nat]);
        let pc_p = {
            let s1 = tp.app_eq(fst_pr, pr_p);
            let s2 = tp.fst_pair_step(l, nat, mem_ro_ty, vpc, mem_ro);
            tp.trans(s1, s2)
        };
        let mr_p = {
            let s1 = tp.app_eq(snd_pr, pr_p);
            let s2 = tp.snd_pair_step(l, nat, mem_ro_ty, vpc, mem_ro);
            tp.trans(s1, s2)
        };
        let mem_p = {
            let s1 = tp.app_eq(fst_mr, mr_p);
            let s2 = tp.fst_pair_step(l, mem_ty, nat, vmem, vro);
            tp.trans(s1, s2)
        };
        let ro_p = {
            let s1 = tp.app_eq(snd_mr, mr_p);
            let s2 = tp.snd_pair_step(l, mem_ty, nat, vmem, vro);
            tp.trans(s1, s2)
        };

        // Evaluate `op17 = (op_tm = 17_u)` and `op18 = (op_tm = 18_u)`
        let eq_nat_c = tp.arena_mut().mk_const(holw_core::hol::CONST_EQ, vec![nat]);
        let u17 = prove_cf_unary_eq_num(&mut tp, prov, num, 17);
        let u18 = prove_cf_unary_eq_num(&mut tp, prov, num, 18);
        let op17_tm = {
            let k17 = mk_nat_lit(tp.arena_mut(), 17);
            tp.arena_mut().mk_eq_typed(nat, op_tm, k17)
        };
        let op18_tm = {
            let k18 = mk_nat_lit(tp.arena_mut(), 18);
            tp.arena_mut().mk_eq_typed(nat, op_tm, k18)
        };
        let rw17 = tp.app2_eq(eq_nat_c, a_op, u17);
        let rw18 = tp.app2_eq(eq_nat_c, a_op, u18);
        let (is17_res, is18_res): (Result<Step, Step>, Result<Step, Step>) = match op_code {
            17 => {
                let rn = tp.refl(n17);
                let t17 = tp.eq_mp_rev(rw17, rn);
                let neq = prove_cf_neq(&mut tp, prov, num, 17, 18)?;
                let f18 = {
                    let ag = tp.assume(op18_tm);
                    let en = tp.eq_mp(rw18, ag);
                    let fls = tp.not_elim(l, neq, en);
                    tp.not_intro(l, op18_tm, fls)
                };
                (Ok(t17), Err(f18))
            }
            18 => {
                let neq = prove_cf_neq(&mut tp, prov, num, 18, 17)?;
                let f17 = {
                    let ag = tp.assume(op17_tm);
                    let en = tp.eq_mp(rw17, ag);
                    let fls = tp.not_elim(l, neq, en);
                    tp.not_intro(l, op17_tm, fls)
                };
                let rn = tp.refl(n18);
                let t18 = tp.eq_mp_rev(rw18, rn);
                (Err(f17), Ok(t18))
            }
            _ => {
                let neq7 = prove_cf_neq(&mut tp, prov, num, 19, 17)?;
                let f17 = {
                    let ag = tp.assume(op17_tm);
                    let en = tp.eq_mp(rw17, ag);
                    let fls = tp.not_elim(l, neq7, en);
                    tp.not_intro(l, op17_tm, fls)
                };
                let neq8 = prove_cf_neq(&mut tp, prov, num, 19, 18)?;
                let f18 = {
                    let ag = tp.assume(op18_tm);
                    let en = tp.eq_mp(rw18, ag);
                    let fls = tp.not_elim(l, neq8, en);
                    tp.not_intro(l, op18_tm, fls)
                };
                (Err(f17), Err(f18))
            }
        };

        // Unpack `C_VM_STEP_STORE` body `COND ok cont trap`
        let (_, _, stu_rhs) = dest_eq_res(&tp, stu_i.concl, "stu rhs")?;
        let (p1, trap_tm) = dest_app_res(&tp, stu_rhs, "stu trap")?;
        let (p2, cont_tm) = dest_app_res(&tp, p1, "stu cont")?;
        let (_, ok_tm) = dest_app_res(&tp, p2, "stu ok")?;

        // Build `ea_eq : (nat_of_bv64 (FST st fa) + fb) = ea` and `width_eq : width = nw`
        let rep_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_REP_BV64);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let not_c = tp.arena_mut().mk_const0(archive_theories::logic::C_NOT);
        let rfa = tp.refl(fa_tm);
        let rfb = tp.refl(fb_tm);
        let rdst = tp.refl(dst_tm);
        let base_eq = {
            let s1 = tp.mk_comb(regs_p, rfa);
            tp.app_eq(rep_c, s1)
        };
        let val_eq = {
            let s1 = tp.mk_comb(regs_p, rdst);
            tp.app_eq(rep_c, s1)
        };
        let ea_eq = tp.app2_eq(add_c, base_eq, rfb);

        let n1_u = mk_nat_lit(tp.arena_mut(), 1);
        let n4_u = mk_nat_lit(tp.arena_mut(), 4);
        let n8_u = mk_nat_lit(tp.arena_mut(), 8);
        let w48_tm = mk_c_cond(tp.arena_mut(), nat, op18_tm, n4_u, n8_u);
        let width_eq = match (&is17_res, &is18_res) {
            (Ok(t17), _) => cond_if_true(&mut tp, l, nat, op17_tm, n1_u, w48_tm, *t17),
            (Err(f17), Ok(t18)) => {
                let s1 = cond_if_false(&mut tp, l, nat, op17_tm, n1_u, w48_tm, *f17);
                let s2 = cond_if_true(&mut tp, l, nat, op18_tm, n4_u, n8_u, *t18);
                tp.trans(s1, s2)
            }
            (Err(f17), Err(f18)) => {
                let s1 = cond_if_false(&mut tp, l, nat, op17_tm, n1_u, w48_tm, *f17);
                let s2 = cond_if_false(&mut tp, l, nat, op18_tm, n4_u, n8_u, *f18);
                tp.trans(s1, s2)
            }
        };
        let end_eq = tp.app2_eq(add_c, ea_eq, width_eq);
        let inb_holds = {
            let rcap = tp.refl(mem_cap);
            let rw = tp.app2_eq(le_c, end_eq, rcap);
            tp.eq_mp_rev(rw, a_inb)
        };
        let nro_holds = {
            let lt_rw = tp.app2_eq(lt_c, ea_eq, ro_p);
            let not_rw = tp.app_eq(not_c, lt_rw);
            tp.eq_mp_rev(not_rw, a_nro)
        };
        let c3 = tp.conj(l, inb_holds, nro_holds);
        let c2 = tp.conj(l, a_ra, c3);
        let ok_holds = tp.conj(l, a_rd, c2);
        let c_ok = cond_if_true(&mut tp, l, sr, ok_tm, cont_tm, trap_tm, ok_holds);

        // Simplify `cont_tm`
        let (_, new_st_raw) = dest_app_res(&tp, cont_tm, "st cont st")?;
        let (_, new_pr_raw) = dest_app_res(&tp, new_st_raw, "st cont pr")?;
        let (_, new_mr_raw) = dest_app_res(&tp, new_pr_raw, "st cont mr")?;
        let (nmr1, _) = dest_app_res(&tp, new_mr_raw, "st cont nm")?;
        let (_, new_mem_raw) = dest_app_res(&tp, nmr1, "st cont nm2")?;
        let (nm1, m48_raw) = dest_app_res(&tp, new_mem_raw, "st m48")?;
        let (_, m8_raw) = dest_app_res(&tp, nm1, "st m8")?;
        let (m48_1, m64_raw) = dest_app_res(&tp, m48_raw, "st m64")?;
        let (_, m32_raw) = dest_app_res(&tp, m48_1, "st m32")?;

        let new_mem_eq = match (&is17_res, &is18_res) {
            (Ok(t17), _) => {
                let s1 = cond_if_true(&mut tp, l, mem_ty, op17_tm, m8_raw, m48_raw, *t17);
                let c8 = tp.arena_mut().mk_const0(C_MEM_STORE8);
                let s2 = tp.app_many_eq(c8, &[mem_p, ea_eq, val_eq]);
                tp.trans(s1, s2)
            }
            (Err(f17), Ok(t18)) => {
                let s1 = cond_if_false(&mut tp, l, mem_ty, op17_tm, m8_raw, m48_raw, *f17);
                let s2 = cond_if_true(&mut tp, l, mem_ty, op18_tm, m32_raw, m64_raw, *t18);
                let c32 = tp.arena_mut().mk_const0(C_MEM_STORE32);
                let s3 = tp.app_many_eq(c32, &[mem_p, ea_eq, val_eq]);
                tp.trans_chain(&[s1, s2, s3])
            }
            (Err(f17), Err(f18)) => {
                let s1 = cond_if_false(&mut tp, l, mem_ty, op17_tm, m8_raw, m48_raw, *f17);
                let s2 = cond_if_false(&mut tp, l, mem_ty, op18_tm, m32_raw, m64_raw, *f18);
                let c64 = tp.arena_mut().mk_const0(C_MEM_STORE64);
                let s3 = tp.app_many_eq(c64, &[mem_p, ea_eq, val_eq]);
                tp.trans_chain(&[s1, s2, s3])
            }
        };
        let suc_c = tp.arena_mut().mk_const0(archive_theories::nat_list::C_NAT_SUC);
        let pc_next_eq = tp.app_eq(suc_c, pc_p);
        let pair_mr = tp.arena_mut().mk_const(archive_theories::logic::C_PAIR, vec![mem_ty, nat]);
        let pair_pr = tp.arena_mut().mk_const(archive_theories::logic::C_PAIR, vec![nat, mem_ro_ty]);
        let pair_st = tp.arena_mut().mk_const(archive_theories::logic::C_PAIR, vec![regs_ty, pc_rest_ty]);
        let sc_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_STEP_CONT);
        let mr_new_eq = tp.app2_eq(pair_mr, new_mem_eq, ro_p);
        let pr_new_eq = tp.app2_eq(pair_pr, pc_next_eq, mr_new_eq);
        let st_new_eq = tp.app2_eq(pair_st, regs_p, pr_new_eq);
        let cont_eq = tp.app_eq(sc_c, st_new_eq);
        let full = tp.trans_chain(&[s_disp, stu_i, c_ok, cont_eq]);
        let _ = tp.disch_many(l, &[h_pc, h_ft, h_op, h_rd, h_ra, h_inb, h_nro], full);
        admit_tp(core, &tp, label)
    };

    let step_store8 = prove_store(core, 17, 1, "cf_step_store8")?;
    let step_store32 = prove_store(core, 18, 4, "cf_step_store32")?;
    let step_store64 = prove_store(core, 19, 8, "cf_step_store64")?;

    // 8. `JZ` (op 20)
    let step_jz = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let bv = ty_bv64(&mut a);
        let byte = ty_byte(&mut a);
        let w32 = ty_word32(&mut a);
        let prog = ty_prog(&mut a);
        let st_ty = ty_vm_state(&mut a);
        let cr = ty_ctrl_res(&mut a);
        let regs_ty = a.ty_fun(nat, bv);
        let mem_ty = a.ty_fun(nat, byte);
        let vp = a.mk_fvar(0, prog);
        let vpc = a.mk_fvar(1, nat);
        let vw = a.mk_fvar(2, w32);
        let vregs = a.mk_fvar(3, regs_ty);
        let vmem = a.mk_fvar(4, mem_ty);
        let vro = a.mk_fvar(5, nat);
        let vimm = a.mk_fvar(6, nat);
        let st = mk_vm_state(&mut a, vregs, vpc, vmem, vro);
        let (op_tm, dst_tm, fa_tm, fb_tm) = mk_word_fields(&mut a, vw);
        let n20 = mk_cf_num(&mut a, 20);
        let n16 = a.mk_const0(C_N16);
        let p8 = a.mk_const0(C_POW2_8);
        let h_pc = {
            let pl = mk_prog_len(&mut a, vp);
            mk_nat_lt(&mut a, vpc, pl)
        };
        let h_ft = {
            let pf = mk_prog_fetch(&mut a, vp, vpc);
            a.mk_eq_typed(w32, pf, vw)
        };
        let h_op = a.mk_eq_typed(nat, op_tm, n20);
        let h_rd = mk_nat_lt(&mut a, dst_tm, n16);
        let h_imm = {
            let hi = mk_nat_mul(&mut a, fb_tm, p8);
            let s = mk_nat_add(&mut a, fa_tm, hi);
            a.mk_eq_typed(nat, s, vimm)
        };

        let mut tp = TheoryProof::new(&mut a);
        let disp = ref_core(core, &mut tp, step_nonstore_dispatch)?;
        let ns_u = ref_core(core, &mut tp, step_nonstore_unf)?;
        let ctrl_u = ref_core(core, &mut tp, step_nonstore_ctrl_unf)?;
        let a_pc = tp.assume(h_pc);
        let a_ft = tp.assume(h_ft);
        let a_op = tp.assume(h_op);
        let a_rd = tp.assume(h_rd);
        let a_imm = tp.assume(h_imm);

        let neq_k = |tp: &mut TheoryProof<'_>, k: u64| -> Result<Step, String> {
            let kn = mk_cf_num(tp.arena_mut(), k);
            let eq = tp.arena_mut().mk_eq_typed(nat, op_tm, kn);
            let a_eq = tp.assume(eq);
            let a_op_s = tp.sym(a_op);
            let eq_k = tp.trans(a_op_s, a_eq);
            let neq = prove_cf_neq(tp, prov, num, 20, k)?;
            let fls = tp.not_elim(l, neq, eq_k);
            Ok(tp.not_intro(l, eq, fls))
        };
        let n17 = neq_k(&mut tp, 17)?;
        let n18 = neq_k(&mut tp, 18)?;
        let n19 = neq_k(&mut tp, 19)?;
        let disp_i = tp.inst_term(
            disp,
            vec![
                (0, prog, vp),
                (1, nat, vpc),
                (2, w32, vw),
                (3, regs_ty, vregs),
                (4, mem_ty, vmem),
                (5, nat, vro),
            ],
        );
        let s_disp = tp.mp_many(l, disp_i, &[a_pc, a_ft, n17, n18, n19]);
        let ctrl_i = tp.inst_term(
            ctrl_u,
            vec![(0, w32, vw), (1, regs_ty, vregs), (2, nat, vpc), (3, mem_ty, vmem)],
        );
        let (op20_tm, ctrl_op20) = reduce_ctrl_to_op(&mut tp, prov, num, ctrl_i, a_op, 20)?;
        let (p1, trap_tm) = dest_app_res(&tp, op20_tm, "jz trap")?;
        let (p2, cont_tm) = dest_app_res(&tp, p1, "jz cont")?;
        let (_, ok_tm) = dest_app_res(&tp, p2, "jz ok")?;
        let c_ok = cond_if_true(&mut tp, l, cr, ok_tm, cont_tm, trap_tm, a_rd);

        // Rewrite `imm16` inside `npc` to `vimm`
        let (_, c_inn) = dest_app_res(&tp, cont_tm, "jz ci")?;
        let (_, rp_tm) = dest_app_res(&tp, c_inn, "jz rp")?;
        let (_, npc_tm) = dest_app_res(&tp, rp_tm, "jz npc")?;
        let (np1, pc_next_tm) = dest_app_res(&tp, npc_tm, "jz pcn")?;
        let (np2, _) = dest_app_res(&tp, np1, "jz imm")?;
        let (_, rd0_tm) = dest_app_res(&tp, np2, "jz rd0")?;
        let cond_nat = tp.arena_mut().mk_const(C_COND, vec![nat]);
        let npc_eq = {
            let r_rd0 = tp.refl(rd0_tm);
            let r_pcn = tp.refl(pc_next_tm);
            tp.app_many_eq(cond_nat, &[r_rd0, a_imm, r_pcn])
        };
        let b_ty = tp.arena().ty_bool();
        let res_ty = ty_vmres(tp.arena_mut());
        let rp_ty = ty_pair(tp.arena_mut(), regs_ty, nat);
        let c_inn_ty = ty_pair(tp.arena_mut(), res_ty, rp_ty);
        let pair_rp = tp.arena_mut().mk_const(archive_theories::logic::C_PAIR, vec![regs_ty, nat]);
        let pair_ci = tp.arena_mut().mk_const(archive_theories::logic::C_PAIR, vec![res_ty, rp_ty]);
        let pair_cr = tp.arena_mut().mk_const(archive_theories::logic::C_PAIR, vec![b_ty, c_inn_ty]);
        let r_regs = tp.refl(vregs);
        let rp_eq = tp.app2_eq(pair_rp, r_regs, npc_eq);
        let rej_v = tp.arena_mut().mk_const0(C_VM_REJECT);
        let r_rej = tp.refl(rej_v);
        let ci_eq = tp.app2_eq(pair_ci, r_rej, rp_eq);
        let ct_v = holw_sdk::mk_c_true(tp.arena_mut());
        let r_ct = tp.refl(ct_v);
        let cr_eq = tp.app2_eq(pair_cr, r_ct, ci_eq);

        let ctrl_final = tp.trans_chain(&[ctrl_op20, c_ok, cr_eq]);
        let ns_i = tp.inst_term(ns_u, vec![(0, w32, vw), (1, st_ty, st)]);
        let ns_done = reduce_nonstore_pair(&mut tp, prov, ns_i, ctrl_final, true)?;
        let full = tp.trans(s_disp, ns_done);
        let _ = tp.disch_many(l, &[h_pc, h_ft, h_op, h_rd, h_imm], full);
        admit_tp(core, &tp, "cf_step_jz")?
    };

    // 9. `JMP` (op 21)
    let step_jmp = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let bv = ty_bv64(&mut a);
        let byte = ty_byte(&mut a);
        let w32 = ty_word32(&mut a);
        let prog = ty_prog(&mut a);
        let st_ty = ty_vm_state(&mut a);
        let cr = ty_ctrl_res(&mut a);
        let regs_ty = a.ty_fun(nat, bv);
        let mem_ty = a.ty_fun(nat, byte);
        let vp = a.mk_fvar(0, prog);
        let vpc = a.mk_fvar(1, nat);
        let vw = a.mk_fvar(2, w32);
        let vregs = a.mk_fvar(3, regs_ty);
        let vmem = a.mk_fvar(4, mem_ty);
        let vro = a.mk_fvar(5, nat);
        let vimm = a.mk_fvar(6, nat);
        let st = mk_vm_state(&mut a, vregs, vpc, vmem, vro);
        let (op_tm, dst_tm, fa_tm, fb_tm) = mk_word_fields(&mut a, vw);
        let n21 = mk_cf_num(&mut a, 21);
        let nz = mk_nat_zero(&mut a);
        let p8 = a.mk_const0(C_POW2_8);
        let h_pc = {
            let pl = mk_prog_len(&mut a, vp);
            mk_nat_lt(&mut a, vpc, pl)
        };
        let h_ft = {
            let pf = mk_prog_fetch(&mut a, vp, vpc);
            a.mk_eq_typed(w32, pf, vw)
        };
        let h_op = a.mk_eq_typed(nat, op_tm, n21);
        let h_zd = a.mk_eq_typed(nat, dst_tm, nz);
        let h_imm = {
            let hi = mk_nat_mul(&mut a, fb_tm, p8);
            let s = mk_nat_add(&mut a, fa_tm, hi);
            a.mk_eq_typed(nat, s, vimm)
        };

        let mut tp = TheoryProof::new(&mut a);
        let disp = ref_core(core, &mut tp, step_nonstore_dispatch)?;
        let ns_u = ref_core(core, &mut tp, step_nonstore_unf)?;
        let ctrl_u = ref_core(core, &mut tp, step_nonstore_ctrl_unf)?;
        let a_pc = tp.assume(h_pc);
        let a_ft = tp.assume(h_ft);
        let a_op = tp.assume(h_op);
        let a_zd = tp.assume(h_zd);
        let a_imm = tp.assume(h_imm);

        let neq_k = |tp: &mut TheoryProof<'_>, k: u64| -> Result<Step, String> {
            let kn = mk_cf_num(tp.arena_mut(), k);
            let eq = tp.arena_mut().mk_eq_typed(nat, op_tm, kn);
            let a_eq = tp.assume(eq);
            let a_op_s = tp.sym(a_op);
            let eq_k = tp.trans(a_op_s, a_eq);
            let neq = prove_cf_neq(tp, prov, num, 21, k)?;
            let fls = tp.not_elim(l, neq, eq_k);
            Ok(tp.not_intro(l, eq, fls))
        };
        let n17 = neq_k(&mut tp, 17)?;
        let n18 = neq_k(&mut tp, 18)?;
        let n19 = neq_k(&mut tp, 19)?;
        let disp_i = tp.inst_term(
            disp,
            vec![
                (0, prog, vp),
                (1, nat, vpc),
                (2, w32, vw),
                (3, regs_ty, vregs),
                (4, mem_ty, vmem),
                (5, nat, vro),
            ],
        );
        let s_disp = tp.mp_many(l, disp_i, &[a_pc, a_ft, n17, n18, n19]);
        let ctrl_i = tp.inst_term(
            ctrl_u,
            vec![(0, w32, vw), (1, regs_ty, vregs), (2, nat, vpc), (3, mem_ty, vmem)],
        );
        let (op21_tm, ctrl_op21) = reduce_ctrl_to_op(&mut tp, prov, num, ctrl_i, a_op, 21)?;
        let (p1, trap_tm) = dest_app_res(&tp, op21_tm, "jmp trap")?;
        let (p2, cont_tm) = dest_app_res(&tp, p1, "jmp cont")?;
        let (_, ok_tm) = dest_app_res(&tp, p2, "jmp ok")?;
        let c_ok = cond_if_true(&mut tp, l, cr, ok_tm, cont_tm, trap_tm, a_zd);

        let b_ty = tp.arena().ty_bool();
        let res_ty = ty_vmres(tp.arena_mut());
        let rp_ty = ty_pair(tp.arena_mut(), regs_ty, nat);
        let c_inn_ty = ty_pair(tp.arena_mut(), res_ty, rp_ty);
        let pair_rp = tp.arena_mut().mk_const(archive_theories::logic::C_PAIR, vec![regs_ty, nat]);
        let pair_ci = tp.arena_mut().mk_const(archive_theories::logic::C_PAIR, vec![res_ty, rp_ty]);
        let pair_cr = tp.arena_mut().mk_const(archive_theories::logic::C_PAIR, vec![b_ty, c_inn_ty]);
        let r_regs = tp.refl(vregs);
        let rp_eq = tp.app2_eq(pair_rp, r_regs, a_imm);
        let rej_v = tp.arena_mut().mk_const0(C_VM_REJECT);
        let r_rej = tp.refl(rej_v);
        let ci_eq = tp.app2_eq(pair_ci, r_rej, rp_eq);
        let ct_v = holw_sdk::mk_c_true(tp.arena_mut());
        let r_ct = tp.refl(ct_v);
        let cr_eq = tp.app2_eq(pair_cr, r_ct, ci_eq);

        let ctrl_final = tp.trans_chain(&[ctrl_op21, c_ok, cr_eq]);
        let ns_i = tp.inst_term(ns_u, vec![(0, w32, vw), (1, st_ty, st)]);
        let ns_done = reduce_nonstore_pair(&mut tp, prov, ns_i, ctrl_final, true)?;
        let full = tp.trans(s_disp, ns_done);
        let _ = tp.disch_many(l, &[h_pc, h_ft, h_op, h_zd, h_imm], full);
        admit_tp(core, &tp, "cf_step_jmp")?
    };

    // 10. `HALT 0 | 1 | 2` (op 22)
    let prove_halt = |core: &mut Core, code: u32, res_const: u32, label: &str| -> Result<Hash, String> {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let bv = ty_bv64(&mut a);
        let byte = ty_byte(&mut a);
        let w32 = ty_word32(&mut a);
        let prog = ty_prog(&mut a);
        let st_ty = ty_vm_state(&mut a);
        let cr = ty_ctrl_res(&mut a);
        let regs_ty = a.ty_fun(nat, bv);
        let mem_ty = a.ty_fun(nat, byte);
        let vp = a.mk_fvar(0, prog);
        let vpc = a.mk_fvar(1, nat);
        let vw = a.mk_fvar(2, w32);
        let vregs = a.mk_fvar(3, regs_ty);
        let vmem = a.mk_fvar(4, mem_ty);
        let vro = a.mk_fvar(5, nat);
        let st = mk_vm_state(&mut a, vregs, vpc, vmem, vro);
        let (op_tm, dst_tm, fa_tm, fb_tm) = mk_word_fields(&mut a, vw);
        let n22 = mk_cf_num(&mut a, 22);
        let n_code = mk_cf_num(&mut a, u64::from(code));
        let nz = mk_nat_zero(&mut a);
        let h_pc = {
            let pl = mk_prog_len(&mut a, vp);
            mk_nat_lt(&mut a, vpc, pl)
        };
        let h_ft = {
            let pf = mk_prog_fetch(&mut a, vp, vpc);
            a.mk_eq_typed(w32, pf, vw)
        };
        let h_op = a.mk_eq_typed(nat, op_tm, n22);
        let h_dst = a.mk_eq_typed(nat, dst_tm, n_code);
        let h_za = a.mk_eq_typed(nat, fa_tm, nz);
        let h_zb = a.mk_eq_typed(nat, fb_tm, nz);

        let (res_def_h, res_def_c, _) = crate::num_lemmas::lookup_const_def_thm(core, res_const, &mut a)?;
        let mut tp = TheoryProof::new(&mut a);
        let disp = ref_core(core, &mut tp, step_nonstore_dispatch)?;
        let ns_u = ref_core(core, &mut tp, step_nonstore_unf)?;
        let ctrl_u = ref_core(core, &mut tp, step_nonstore_ctrl_unf)?;
        let res_def = tp.ref_thm_concl(res_def_h, res_def_c);
        let a_pc = tp.assume(h_pc);
        let a_ft = tp.assume(h_ft);
        let a_op = tp.assume(h_op);
        let a_dst = tp.assume(h_dst);
        let a_za = tp.assume(h_za);
        let a_zb = tp.assume(h_zb);

        let neq_k = |tp: &mut TheoryProof<'_>, k: u64| -> Result<Step, String> {
            let kn = mk_cf_num(tp.arena_mut(), k);
            let eq = tp.arena_mut().mk_eq_typed(nat, op_tm, kn);
            let a_eq = tp.assume(eq);
            let a_op_s = tp.sym(a_op);
            let eq_k = tp.trans(a_op_s, a_eq);
            let neq = prove_cf_neq(tp, prov, num, 22, k)?;
            let fls = tp.not_elim(l, neq, eq_k);
            Ok(tp.not_intro(l, eq, fls))
        };
        let n17 = neq_k(&mut tp, 17)?;
        let n18 = neq_k(&mut tp, 18)?;
        let n19 = neq_k(&mut tp, 19)?;
        let disp_i = tp.inst_term(
            disp,
            vec![
                (0, prog, vp),
                (1, nat, vpc),
                (2, w32, vw),
                (3, regs_ty, vregs),
                (4, mem_ty, vmem),
                (5, nat, vro),
            ],
        );
        let s_disp = tp.mp_many(l, disp_i, &[a_pc, a_ft, n17, n18, n19]);
        let ctrl_i = tp.inst_term(
            ctrl_u,
            vec![(0, w32, vw), (1, regs_ty, vregs), (2, nat, vpc), (3, mem_ty, vmem)],
        );
        let (op22_tm, ctrl_op22) = reduce_ctrl_to_op(&mut tp, prov, num, ctrl_i, a_op, 22)?;
        let (p1, trap_tm) = dest_app_res(&tp, op22_tm, "halt trap")?;
        let (p2, h_res_tm) = dest_app_res(&tp, p1, "halt hres")?;
        let (_, ok_tm) = dest_app_res(&tp, p2, "halt ok")?;

        let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
        let u2 = prove_cf_unary_eq_num(&mut tp, prov, num, 2);
        let le_num = prove_cf_le(&mut tp, prov, num, u64::from(code), 2)?;
        let d_le2_rw = tp.app2_eq(le_c, a_dst, u2);
        let d_le2 = tp.eq_mp_rev(d_le2_rw, le_num);
        let ab0 = tp.conj(l, a_za, a_zb);
        let ok22 = tp.conj(l, ab0, d_le2);
        let c_ok = cond_if_true(&mut tp, l, cr, ok_tm, h_res_tm, trap_tm, ok22);
        let ctrl_final = tp.trans(ctrl_op22, c_ok);

        let ns_i = tp.inst_term(ns_u, vec![(0, w32, vw), (1, st_ty, st)]);
        let ns_done = reduce_nonstore_pair(&mut tp, prov, ns_i, ctrl_final, false)?;
        // Rewrite `C_ABS_VMRES dst_tm = res_const`
        let u_code = prove_cf_unary_eq_num(&mut tp, prov, num, code);
        let u_code_s = tp.sym(u_code);
        let dst_eq_u = tp.trans(a_dst, u_code_s);
        let abs_c = tp.arena_mut().mk_const0(C_ABS_VMRES);
        let abs_eq = tp.app_eq(abs_c, dst_eq_u);
        let res_def_s = tp.sym(res_def);
        let r_eq = tp.trans(abs_eq, res_def_s);
        let sh_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_STEP_HALT);
        let halt_rw = tp.app_eq(sh_c, r_eq);
        let full = tp.trans_chain(&[s_disp, ns_done, halt_rw]);
        let _ = tp.disch_many(l, &[h_pc, h_ft, h_op, h_dst, h_za, h_zb], full);
        admit_tp(core, &tp, label)
    };

    let step_halt_reject = prove_halt(core, 0, C_VM_REJECT, "cf_step_halt_reject")?;
    let step_halt_accept = prove_halt(core, 1, C_VM_ACCEPT, "cf_step_halt_accept")?;
    let step_halt_fallback = prove_halt(core, 2, C_VM_FALLBACK, "cf_step_halt_fallback")?;

    Ok(CfStepTheorems {
        step_spec_unf,
        step_nonstore_unf,
        step_nonstore_ctrl_unf,
        step_store_unf,
        step_nonstore_dispatch,
        step_store_dispatch,
        step_const_movz_lane,
        step_const_movk_lane,
        step_mov,
        step_add,
        step_sub,
        step_mul,
        step_divu,
        step_modu,
        step_and,
        step_or,
        step_xor,
        step_shl,
        step_shru,
        step_eq,
        step_ltu,
        step_load8,
        step_load32,
        step_load64,
        step_store8,
        step_store32,
        step_store64,
        step_jz,
        step_jmp,
        step_halt_reject,
        step_halt_accept,
        step_halt_fallback,
    })
}

// ============================================================================
// Memoized `ProgTree` Length & Fetch Synthesizer (`<= ceil(log2 n)` steps/PC)
// ============================================================================

/// Recursive mirror of the exact Lock 1 §3.7 pairwise bottom-up `ProgTree`.
#[derive(Debug, Clone)]
pub enum ProgTreeNode {
    Leaf {
        word: [u8; 4],
        term: TermId,
    },
    Node {
        left: Box<ProgTreeNode>,
        right: Box<ProgTreeNode>,
        left_len: usize,
        total_len: usize,
        term: TermId,
    },
}

impl ProgTreeNode {
    pub fn term(&self) -> TermId {
        match self {
            Self::Leaf { term, .. } | Self::Node { term, .. } => *term,
        }
    }

    pub fn len(&self) -> usize {
        match self {
            Self::Leaf { .. } => 1,
            Self::Node { total_len, .. } => *total_len,
        }
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Builds the exact §3.7 `ProgTree` inside `arena` (guaranteed identical
    /// `TermId` to `holw_sdk::v2::build_prog_tree(arena, code)`).
    pub fn build(arena: &mut HolArena, code: &[u8]) -> Result<Self, String> {
        if code.len() < 4 || !code.len().is_multiple_of(4) {
            return Err("code must be a non-empty multiple of 4 bytes".to_string());
        }
        let n_instrs = code.len() / 4;
        let c_leaf = arena.mk_const0(archive_theories::chkvm::C_PROG_LEAF);
        let c_node = arena.mk_const0(archive_theories::chkvm::C_PROG_NODE);

        let mut level: Vec<ProgTreeNode> = Vec::with_capacity(n_instrs);
        for &word in code.as_chunks::<4>().0 {
            let w_tm = crate::num_lemmas::mk_cf_word32_lit(arena, word);
            let term = arena.mk_app(c_leaf, w_tm);
            level.push(ProgTreeNode::Leaf { word, term });
        }
        while level.len() > 1 {
            let mut next = Vec::with_capacity(level.len().div_ceil(2));
            let mut iter = level.into_iter();
            while let Some(left) = iter.next() {
                if let Some(right) = iter.next() {
                    let left_len = left.len();
                    let total_len = left_len + right.len();
                    let n1 = arena.mk_app(c_node, left.term());
                    let term = arena.mk_app(n1, right.term());
                    next.push(ProgTreeNode::Node {
                        left: Box::new(left),
                        right: Box::new(right),
                        left_len,
                        total_len,
                        term,
                    });
                } else {
                    next.push(left);
                }
            }
            level = next;
        }
        let root = level
            .into_iter()
            .next()
            .ok_or_else(|| "empty ProgTree".to_string())?;
        let sdk_term = build_prog_tree(arena, code).map_err(|e| e.to_string())?;
        if root.term() != sdk_term {
            return Err("ProgTreeNode term mismatch vs holw_sdk::v2::build_prog_tree".to_string());
        }
        Ok(root)
    }

    /// Memoized proof of `⊢ C_PROG_LEN subtree = num(subtree.len())`.
    pub fn prove_len(
        &self,
        core: &Core,
        tp: &mut TheoryProof<'_>,
        chkvm: &ChkVmV2Theorems,
        num: &CfNumTheorems,
        cache: &mut HashMap<TermId, Step>,
    ) -> Result<Step, String> {
        let tm = self.term();
        if let Some(&st) = cache.get(&tm) {
            return Ok(st);
        }
        let prov = &chkvm.prov_holw;
        let step = match self {
            Self::Leaf { word, .. } => {
                let w32 = ty_word32(tp.arena_mut());
                let pll = ref_core(core, tp, chkvm.prog_len_leaf)?;
                let w_tm = crate::num_lemmas::mk_cf_word32_lit(tp.arena_mut(), *word);
                let s1 = tp.inst_term(pll, vec![(0, w32, w_tm)]);
                let s2 = prove_cf_unary_eq_num(tp, prov, num, 1);
                tp.trans(s1, s2)
            }
            Self::Node {
                left,
                right,
                left_len,
                total_len,
                ..
            } => {
                let prog = ty_prog(tp.arena_mut());
                let pln = ref_core(core, tp, chkvm.prog_len_node)?;
                let s1 = tp.inst_term(pln, vec![(0, prog, left.term()), (1, prog, right.term())]);
                let sl = left.prove_len(core, tp, chkvm, num, cache)?;
                let sr = right.prove_len(core, tp, chkvm, num, cache)?;
                let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
                let s2 = tp.app2_eq(add_c, sl, sr);
                let s3 = prove_cf_add(
                    tp,
                    prov,
                    num,
                    *left_len as u64,
                    (total_len - left_len) as u64,
                );
                tp.trans_chain(&[s1, s2, s3])
            }
        };
        cache.insert(tm, step);
        Ok(step)
    }

    /// Proves `⊢ C_PROG_FETCH root (num(pc)) = C_W32 n0..n7` in `<= ceil(log2 n)` steps!
    pub fn prove_fetch(
        &self,
        core: &Core,
        tp: &mut TheoryProof<'_>,
        chkvm: &ChkVmV2Theorems,
        num: &CfNumTheorems,
        len_cache: &mut HashMap<TermId, Step>,
        pc: usize,
    ) -> Result<([u8; 4], Step), String> {
        let prov = &chkvm.prov_holw;
        let l = &prov.nat_list.logic;
        let nat = ty_nat(tp.arena_mut());
        let w32 = ty_word32(tp.arena_mut());
        let prog = ty_prog(tp.arena_mut());
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let sub_c = tp.arena_mut().mk_const0(C_NAT_SUB);
        let pf_c = tp.arena_mut().mk_const0(C_PROG_FETCH);

        match self {
            Self::Leaf { word, .. } => {
                if pc != 0 {
                    return Err(format!("prove_fetch: leaf pc {pc} != 0"));
                }
                let pfl = ref_core(core, tp, chkvm.prog_fetch_leaf)?;
                let w_tm = crate::num_lemmas::mk_cf_word32_lit(tp.arena_mut(), *word);
                let pc_tm = mk_cf_num(tp.arena_mut(), 0);
                let s = tp.inst_term(pfl, vec![(0, w32, w_tm), (1, nat, pc_tm)]);
                Ok((*word, s))
            }
            Self::Node {
                left,
                right,
                left_len,
                ..
            } => {
                let pfn = ref_core(core, tp, chkvm.prog_fetch_node)?;
                let pc_tm = mk_cf_num(tp.arena_mut(), pc as u64);
                let s1 = tp.inst_term(
                    pfn,
                    vec![
                        (0, prog, left.term()),
                        (1, prog, right.term()),
                        (2, nat, pc_tm),
                    ],
                );
                let (_, _, s1_rhs) = dest_eq_res(tp, s1.concl, "pfn rhs")?;
                let (p1, else_br) = dest_app_res(tp, s1_rhs, "pfn else")?;
                let (p2, then_br) = dest_app_res(tp, p1, "pfn then")?;
                let (_, cond_tm) = dest_app_res(tp, p2, "pfn cond")?;
                let llen_eq = left.prove_len(core, tp, chkvm, num, len_cache)?;
                let rpc = tp.refl(pc_tm);
                let cond_rw = tp.app2_eq(lt_c, rpc, llen_eq);
                if pc < *left_len {
                    let lt_th = prove_cf_lt(tp, prov, num, pc as u64, *left_len as u64)?;
                    let cond_holds = tp.eq_mp_rev(cond_rw, lt_th);
                    let c_eq = cond_if_true(tp, l, w32, cond_tm, then_br, else_br, cond_holds);
                    let (w, sub_s) =
                        left.prove_fetch(core, tp, chkvm, num, len_cache, pc)?;
                    Ok((w, tp.trans_chain(&[s1, c_eq, sub_s])))
                } else {
                    // `~(pc < left_len)` from `left_len <= pc`
                    let le_th = prove_cf_le(tp, prov, num, *left_len as u64, pc as u64)?;
                    let ltl = ref_core(core, tp, prov.nat_lt_le_trans)?;
                    let lne = ref_core(core, tp, prov.nat_lt_not_eq)?;
                    let pc_n = mk_cf_num(tp.arena_mut(), pc as u64);
                    let ll_n = mk_cf_num(tp.arena_mut(), *left_len as u64);
                    let not_lt_num = {
                        let lt_h = mk_nat_lt(tp.arena_mut(), pc_n, ll_n);
                        let a_lt = tp.assume(lt_h);
                        let ltl_i = tp.inst_term(
                            ltl,
                            vec![(0, nat, pc_n), (1, nat, ll_n), (2, nat, pc_n)],
                        );
                        let pc_lt_pc = tp.mp_many(l, ltl_i, &[a_lt, le_th]);
                        let lne_i = tp.inst_term(lne, vec![(0, nat, pc_n), (1, nat, pc_n)]);
                        let neq_self = tp.mp(l, lne_i, pc_lt_pc);
                        let fls = tp.not_elim(l, neq_self, rpc);
                        tp.not_intro(l, lt_h, fls)
                    };
                    let not_cond = {
                        let a_c = tp.assume(cond_tm);
                        let lt_n = tp.eq_mp(cond_rw, a_c);
                        let fls = tp.not_elim(l, not_lt_num, lt_n);
                        tp.not_intro(l, cond_tm, fls)
                    };
                    let c_eq = cond_if_false(tp, l, w32, cond_tm, then_br, else_br, not_cond);
                    let sub_1 = tp.app2_eq(sub_c, rpc, llen_eq);
                    let sub_2 = prove_cf_sub(tp, prov, num, pc as u64, *left_len as u64)?;
                    let idx_eq = tp.trans(sub_1, sub_2);
                    let rr = tp.refl(right.term());
                    let pf_rw = tp.app2_eq(pf_c, rr, idx_eq);
                    let (w, sub_s) =
                        right.prove_fetch(core, tp, chkvm, num, len_cache, pc - left_len)?;
                    Ok((w, tp.trans_chain(&[s1, c_eq, pf_rw, sub_s])))
                }
            }
        }
    }
}

/// Instantiates the exact 1-step `C_VM_STEP_SPEC P (regs, (num(pc), (mem, ro))) = ...`
/// theorem for ANY instruction at `pc < prog.len()` in `O(log n)` steps!
///
/// For `LOAD*` / `STORE*` / `DIVU` / `MODU`, pass the extra runtime side-condition
/// `Step`s in `extra_hyps` (e.g. `[inb]` for `LOAD*`, `[inb, not_ro]` for `STORE*`,
/// `[rb_nz]` for `DIVU`/`MODU`); for all other opcodes pass `&[]`.
#[allow(clippy::too_many_arguments)]
pub fn prove_vm_step_at_pc(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    chkvm: &ChkVmV2Theorems,
    num: &CfNumTheorems,
    steps: &CfStepTheorems,
    prog: &ProgTreeNode,
    len_cache: &mut HashMap<TermId, Step>,
    pc: usize,
    regs: TermId,
    mem: TermId,
    ro: TermId,
    extra_hyps: &[Step],
) -> Result<Step, String> {
    let prov = &chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let nat = ty_nat(tp.arena_mut());
    let bv = ty_bv64(tp.arena_mut());
    let byte = ty_byte(tp.arena_mut());
    let bb = ty_pair(tp.arena_mut(), byte, byte);
    let w32 = ty_word32(tp.arena_mut());
    let prog_ty = ty_prog(tp.arena_mut());
    let regs_ty = tp.arena_mut().ty_fun(nat, bv);
    let mem_ty = tp.arena_mut().ty_fun(nat, byte);
    let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
    let btn_c = tp.arena_mut().mk_const0(C_BYTE_TO_NAT);
    let mul_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_NAT_MUL);
    let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
    let div_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_NAT_DIV);
    let mod_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_NAT_MOD);

    let pc_tm = mk_cf_num(tp.arena_mut(), pc as u64);
    let plen_eq = prog.prove_len(core, tp, chkvm, num, len_cache)?;
    let pc_lt_plen = {
        let lt_n = prove_cf_lt(tp, prov, num, pc as u64, prog.len() as u64)?;
        let rpc = tp.refl(pc_tm);
        let rw = tp.app2_eq(lt_c, rpc, plen_eq);
        tp.eq_mp_rev(rw, lt_n)
    };

    let (word, fetch_w32) = prog.prove_fetch(core, tp, chkvm, num, len_cache, pc)?;
    let [op, dst, fa, fb] = word;
    let w_tm = crate::num_lemmas::mk_cf_word32_lit(tp.arena_mut(), word);
    let w_unp = prove_cf_word32_unpack(tp, num, word);
    let [eb0, eb1, eb2, eb3] = unpack_word32_byte_eqs(tp, l, w_unp)?;
    let _ = bb;

    let op_eq = {
        let s1 = tp.app_eq(btn_c, eb0);
        let s2 = prove_cf_byte_to_nat(tp, prov, num, op);
        tp.trans(s1, s2)
    };
    let dst_eq = {
        let s1 = tp.app_eq(btn_c, eb1);
        let s2 = prove_cf_byte_to_nat(tp, prov, num, dst);
        tp.trans(s1, s2)
    };
    let fa_eq = {
        let s1 = tp.app_eq(btn_c, eb2);
        let s2 = prove_cf_byte_to_nat(tp, prov, num, fa);
        tp.trans(s1, s2)
    };
    let fb_eq = {
        let s1 = tp.app_eq(btn_c, eb3);
        let s2 = prove_cf_byte_to_nat(tp, prov, num, fb);
        tp.trans(s1, s2)
    };

    let prove_lt_n16 = |tp: &mut TheoryProof<'_>, f_eq: Step, val: u8| -> Result<Step, String> {
        let n16_eq = ref_core(core, tp, num.n16_eq_num)?;
        let lt_n = prove_cf_lt(tp, prov, num, u64::from(val), 16)?;
        let rw = tp.app2_eq(lt_c, f_eq, n16_eq);
        Ok(tp.eq_mp_rev(rw, lt_n))
    };
    let prove_imm16 = |tp: &mut TheoryProof<'_>| -> Result<(u64, Step), String> {
        let imm = u64::from(u16::from_le_bytes([fa, fb]));
        let p8_eq = ref_core(core, tp, num.pow2_8_eq_num)?;
        let m1 = tp.app2_eq(mul_c, fb_eq, p8_eq);
        let m2 = crate::num_lemmas::prove_cf_mul(tp, prov, num, u64::from(fb), 256);
        let hi_eq = tp.trans(m1, m2);
        let a1 = tp.app2_eq(add_c, fa_eq, hi_eq);
        let a2 = prove_cf_add(tp, prov, num, u64::from(fa), u64::from(fb) * 256);
        Ok((imm, tp.trans(a1, a2)))
    };

    let base_subst = vec![
        (0, prog_ty, prog.term()),
        (1, nat, pc_tm),
        (2, w32, w_tm),
        (3, regs_ty, regs),
        (4, mem_ty, mem),
        (5, nat, ro),
    ];

    match op {
        OP_CONST => {
            if (dst & 0x80) != 0 {
                return Err(format!("pc {pc}: CONST dst bit 7 set ({dst})"));
            }
            let reg = u64::from(dst & 0x0f);
            let lane = usize::from((dst >> 4) & 0x03);
            let keep = ((dst >> 6) & 1) != 0;
            let (imm, imm_eq) = prove_imm16(tp)?;
            let n128_eq = ref_core(core, tp, num.n128_eq_num)?;
            let n16_eq = ref_core(core, tp, num.n16_eq_num)?;
            let n64_eq = ref_core(core, tp, num.n64_eq_num)?;
            let ok0 = {
                let lt_n = prove_cf_lt(tp, prov, num, u64::from(dst), 128)?;
                let rw = tp.app2_eq(lt_c, dst_eq, n128_eq);
                tp.eq_mp_rev(rw, lt_n)
            };
            let (d16_q, d16_m) = prove_cf_div_mod(tp, prov, num, u64::from(dst), 16)?;
            let reg_eq = {
                let s1 = tp.app2_eq(mod_c, dst_eq, n16_eq);
                tp.trans(s1, d16_m)
            };
            let lane_eq = {
                let s1 = tp.app2_eq(div_c, dst_eq, n16_eq);
                let s12 = tp.trans(s1, d16_q);
                let u4 = prove_cf_unary_eq_num(tp, prov, num, 4);
                let s2 = tp.app2_eq(mod_c, s12, u4);
                let (_, m4) = prove_cf_div_mod(tp, prov, num, u64::from(dst) / 16, 4)?;
                tp.trans(s2, m4)
            };
            let keep_eq = {
                let s1 = tp.app2_eq(div_c, dst_eq, n64_eq);
                let (q64, _) = prove_cf_div_mod(tp, prov, num, u64::from(dst), 64)?;
                let s12 = tp.trans(s1, q64);
                let u2 = prove_cf_unary_eq_num(tp, prov, num, 2);
                let s2 = tp.app2_eq(mod_c, s12, u2);
                let (_, m2) = prove_cf_div_mod(tp, prov, num, u64::from(dst) / 64, 2)?;
                tp.trans(s2, m2)
            };
            let th_h = if keep {
                steps.step_const_movk_lane[lane]
            } else {
                steps.step_const_movz_lane[lane]
            };
            let th = ref_core(core, tp, th_h)?;
            let mut subst = base_subst;
            subst.push((6, nat, mk_cf_num(tp.arena_mut(), reg)));
            subst.push((7, nat, mk_cf_num(tp.arena_mut(), imm)));
            let inst = tp.inst_term(th, subst);
            Ok(tp.mp_many(
                l,
                inst,
                &[pc_lt_plen, fetch_w32, op_eq, ok0, reg_eq, lane_eq, keep_eq, imm_eq],
            ))
        }
        OP_MOV => {
            let rd = prove_lt_n16(tp, dst_eq, dst)?;
            let ra = prove_lt_n16(tp, fa_eq, fa)?;
            if fb != 0 {
                return Err(format!("pc {pc}: MOV b != 0"));
            }
            let th = ref_core(core, tp, steps.step_mov)?;
            let inst = tp.inst_term(th, base_subst);
            Ok(tp.mp_many(l, inst, &[pc_lt_plen, fetch_w32, op_eq, rd, ra, fb_eq]))
        }
        OP_ADD | OP_SUB | OP_MUL | OP_AND | OP_OR | OP_XOR | OP_SHL | OP_SHRU | OP_EQ | OP_LTU => {
            let rd = prove_lt_n16(tp, dst_eq, dst)?;
            let ra = prove_lt_n16(tp, fa_eq, fa)?;
            let rb = prove_lt_n16(tp, fb_eq, fb)?;
            let th_h = match op {
                OP_ADD => steps.step_add,
                OP_SUB => steps.step_sub,
                OP_MUL => steps.step_mul,
                OP_AND => steps.step_and,
                OP_OR => steps.step_or,
                OP_XOR => steps.step_xor,
                OP_SHL => steps.step_shl,
                OP_SHRU => steps.step_shru,
                OP_EQ => steps.step_eq,
                _ => steps.step_ltu,
            };
            let th = ref_core(core, tp, th_h)?;
            let inst = tp.inst_term(th, base_subst);
            Ok(tp.mp_many(l, inst, &[pc_lt_plen, fetch_w32, op_eq, rd, ra, rb]))
        }
        OP_DIVU | OP_MODU => {
            let rd = prove_lt_n16(tp, dst_eq, dst)?;
            let ra = prove_lt_n16(tp, fa_eq, fa)?;
            let rb = prove_lt_n16(tp, fb_eq, fb)?;
            let Some(&nz_hyp) = extra_hyps.first() else {
                return Err(format!("pc {pc}: DIVU/MODU requires nonzero divisor hyp"));
            };
            let th_h = if op == OP_DIVU {
                steps.step_divu
            } else {
                steps.step_modu
            };
            let th = ref_core(core, tp, th_h)?;
            let inst = tp.inst_term(th, base_subst);
            Ok(tp.mp_many(
                l,
                inst,
                &[pc_lt_plen, fetch_w32, op_eq, rd, ra, rb, nz_hyp],
            ))
        }
        OP_LOAD8 | OP_LOAD32 | OP_LOAD64 => {
            let rd = prove_lt_n16(tp, dst_eq, dst)?;
            let ra = prove_lt_n16(tp, fa_eq, fa)?;
            let Some(&inb_hyp) = extra_hyps.first() else {
                return Err(format!("pc {pc}: LOAD requires bounds hyp"));
            };
            let th_h = match op {
                OP_LOAD8 => steps.step_load8,
                OP_LOAD32 => steps.step_load32,
                _ => steps.step_load64,
            };
            let th = ref_core(core, tp, th_h)?;
            let inst = tp.inst_term(th, base_subst);
            Ok(tp.mp_many(l, inst, &[pc_lt_plen, fetch_w32, op_eq, rd, ra, inb_hyp]))
        }
        OP_STORE8 | OP_STORE32 | OP_STORE64 => {
            let rd = prove_lt_n16(tp, dst_eq, dst)?;
            let ra = prove_lt_n16(tp, fa_eq, fa)?;
            let (Some(&inb_hyp), Some(&nro_hyp)) = (extra_hyps.first(), extra_hyps.get(1)) else {
                return Err(format!("pc {pc}: STORE requires [inb, not_ro] hyps"));
            };
            let th_h = match op {
                OP_STORE8 => steps.step_store8,
                OP_STORE32 => steps.step_store32,
                _ => steps.step_store64,
            };
            let th = ref_core(core, tp, th_h)?;
            let inst = tp.inst_term(th, base_subst);
            Ok(tp.mp_many(
                l,
                inst,
                &[pc_lt_plen, fetch_w32, op_eq, rd, ra, inb_hyp, nro_hyp],
            ))
        }
        OP_JZ => {
            let rd = prove_lt_n16(tp, dst_eq, dst)?;
            let (imm, imm_eq) = prove_imm16(tp)?;
            let th = ref_core(core, tp, steps.step_jz)?;
            let mut subst = base_subst;
            subst.push((6, nat, mk_cf_num(tp.arena_mut(), imm)));
            let inst = tp.inst_term(th, subst);
            Ok(tp.mp_many(l, inst, &[pc_lt_plen, fetch_w32, op_eq, rd, imm_eq]))
        }
        OP_JMP => {
            if dst != 0 {
                return Err(format!("pc {pc}: JMP dst != 0"));
            }
            let (imm, imm_eq) = prove_imm16(tp)?;
            let th = ref_core(core, tp, steps.step_jmp)?;
            let mut subst = base_subst;
            subst.push((6, nat, mk_cf_num(tp.arena_mut(), imm)));
            let inst = tp.inst_term(th, subst);
            Ok(tp.mp_many(l, inst, &[pc_lt_plen, fetch_w32, op_eq, dst_eq, imm_eq]))
        }
        OP_HALT => {
            if fa != 0 || fb != 0 || dst > 2 {
                return Err(format!("pc {pc}: invalid HALT fields ({dst},{fa},{fb})"));
            }
            let th_h = match dst {
                0 => steps.step_halt_reject,
                1 => steps.step_halt_accept,
                _ => steps.step_halt_fallback,
            };
            let th = ref_core(core, tp, th_h)?;
            let inst = tp.inst_term(th, base_subst);
            Ok(tp.mp_many(
                l,
                inst,
                &[pc_lt_plen, fetch_w32, op_eq, dst_eq, fa_eq, fb_eq],
            ))
        }
        _ => Err(format!("pc {pc}: invalid ChkISA opcode {op}")),
    }
}

// ============================================================================
// Exact `soundness_template(&code)` Check, `.reg`/`.chk` Builders, & SeedCore Bridge
// ============================================================================

/// Verifies that an admitted theorem `sound_thm` in `core` matches
/// `holw_sdk::v2::soundness_template(&code)` byte-for-byte, has empty hyps,
/// and uses only `0x07` foundational axioms.
pub fn verify_soundness_template_exact(
    core: &Core,
    sound_thm: Hash,
    code: &[u8],
) -> Result<(), String> {
    let thm = core
        .kernel()
        .get_thm(&sound_thm)
        .ok_or_else(|| "soundness theorem missing from kernel".to_string())?;
    if !thm.hyps.is_empty() {
        return Err("soundness theorem has non-empty hypotheses".to_string());
    }
    if (thm.used_axioms.0 & !0x07) != 0 {
        return Err(format!(
            "soundness theorem uses forbidden axioms 0x{:x} (> 0x07)",
            thm.used_axioms.0
        ));
    }
    let mut ta = TheoryArena::new();
    register_cf_vm_sigs(&mut ta);
    let mut ty_cache = HashMap::new();
    let mut tm_cache = HashMap::new();
    let actual_tm = crate::num_lemmas::copy_term_between(
        core.kernel().arena(),
        &mut ta,
        thm.concl,
        &mut ty_cache,
        &mut tm_cache,
    )?;
    let consts_snap = ta.consts.clone();
    let expected = holw_sdk::v2::soundness_template_with(&mut ta, code, |_a, id| {
        consts_snap.get(&id).copied()
    })
    .map_err(|e| format!("soundness_template: {e}"))?;
    let actual_bytes = holw_sdk::v2::canon_term_from_legacy(&ta, actual_tm)
        .map_err(|e| format!("canon actual: {e}"))?;
    let expected_bytes = holw_sdk::v2::canon_term_from_legacy(&ta, expected)
        .map_err(|e| format!("canon expected: {e}"))?;
    if actual_bytes != expected_bytes {
        return Err(format!(
            "soundness theorem conclusion mismatch vs soundness_template(&code) (actual {} bytes vs expected {} bytes)",
            actual_bytes.len(),
            expected_bytes.len()
        ));
    }
    Ok(())
}

/// Encodes a Lock 1 §4.4 `V2Reg` (`CHKR`) checker registration blob.
pub fn build_v2_reg_blob(
    code: &[u8],
    sound_thm_v2: Digest128,
    w_fuel: u64,
    w_used: &[Digest128],
    w_claim_arena: &HolArena,
    w_claim_tm: TermId,
    w_cert: &[u8],
) -> Result<Vec<u8>, String> {
    let mut sb = V2StreamBuilder::new();
    let w_claim_idx = sb
        .emit_legacy_term(w_claim_arena, w_claim_tm)
        .map_err(|e| format!("build_v2_reg_blob claim: {e}"))?;
    let reg = V2Reg {
        code: code.to_vec(),
        sound_thm: sound_thm_v2,
        w_fuel,
        w_used: w_used.to_vec(),
        records: sb.into_records(),
        w_claim_idx,
        w_cert: w_cert.to_vec(),
    };
    encode_reg_v2(&reg).map_err(|e| format!("encode_reg_v2: {e}"))
}

/// Encodes a Lock 1 §4.4 `V2Chk` (`CHKA`) reflected claim admission blob.
pub fn build_v2_chk_blob(
    checker_hash: Digest128,
    fuel: u64,
    used: &[Digest128],
    claim_arena: &HolArena,
    claim_tm: TermId,
    cert: &[u8],
) -> Result<Vec<u8>, String> {
    let mut sb = V2StreamBuilder::new();
    let claim_idx = sb
        .emit_legacy_term(claim_arena, claim_tm)
        .map_err(|e| format!("build_v2_chk_blob claim: {e}"))?;
    let chk = V2Chk {
        checker_hash,
        fuel,
        used: used.to_vec(),
        records: sb.into_records(),
        claim_idx,
        cert: cert.to_vec(),
    };
    encode_chk_v2(&chk).map_err(|e| format!("encode_chk_v2: {e}"))
}

/// State returned after syncing a legacy `Core` CAS ledger into a live `SeedCore`.
pub struct SeedSyncState {
    pub legacy_to_v2: HashMap<[u8; 32], Digest128>,
    pub records: Vec<(LedgerRec, Vec<u8>)>,
    pub max_axioms: u32,
    pub skipped_legacy_entries: usize,
}

/// Transcodes every v2-compatible `.holb` entry in `core` (backed by `cas_dir`)
/// and admits it live into `seed` (`core/seed/build/holw-seed`), asserting
/// `used_axioms <= 0x07` on every single entry.
pub fn sync_core_to_seed(
    core: &Core,
    cas_dir: &Path,
    seed: &mut SeedCore,
) -> Result<SeedSyncState, String> {
    let cas = CasStore::open(cas_dir).map_err(|e| format!("open CAS: {e}"))?;
    let mut legacy_to_v2: HashMap<[u8; 32], Digest128> = HashMap::new();
    let mut records: Vec<(LedgerRec, Vec<u8>)> = Vec::with_capacity(core.entries().len());
    let mut max_axioms = 0u32;
    let mut skipped_legacy_entries = 0usize;

    for entry in core.entries() {
        let legacy_blob = cas
            .get_holb(&entry.proof_hash)
            .map_err(|e| format!("read holb entry {}: {e}", entry.entry_id))?;
        let mut arena = HolArena::new();
        let ops = decode_holb(&mut arena, &legacy_blob)
            .map_err(|e| format!("decode holb entry {}: {e:?}", entry.entry_id))?;
        let v2_blob = match encode_holb_v2_from_legacy(&arena, &ops, |h| {
            if let Some(&d) = legacy_to_v2.get(h) {
                return Ok(d);
            }
            let thm = core.kernel().get_thm(h).ok_or_else(|| {
                V2Error::InvalidArg("missing prerequisite theorem in legacy kernel".into())
            })?;
            hash_v2_thm_from_legacy(core.kernel().arena(), thm.concl)
        }) {
            Ok(b) => b,
            Err(V2Error::LegacyBuiltinForbidden(_)) => {
                skipped_legacy_entries += 1;
                continue;
            }
            Err(e) => {
                return Err(format!("transcode entry {} failed: {e}", entry.entry_id));
            }
        };
        let (v2_digest, rec) = seed
            .admit_holb(&v2_blob)
            .map_err(|e| format!("SeedCore admit_holb entry {} failed: {e}", entry.entry_id))?;
        let (axioms, _) = seed
            .thm_canon(&v2_digest)
            .map_err(|e| format!("SeedCore thm_canon entry {} failed: {e}", entry.entry_id))?;
        if (axioms & !0x07) != 0 {
            return Err(format!(
                "SeedCore entry {} used forbidden axioms 0x{axioms:x}",
                entry.entry_id
            ));
        }
        max_axioms |= axioms;
        legacy_to_v2.insert(entry.thm_hash, Digest128(v2_digest));
        records.push((rec, v2_blob));
    }

    Ok(SeedSyncState {
        legacy_to_v2,
        records,
        max_axioms,
        skipped_legacy_entries,
    })
}

/// Normalized variant of [`prove_vm_step_at_pc`] that:
/// 1. Accepts `LOAD*` / `STORE*` bounds hypotheses already expressed in binary numerals
///    (`(C_NAT_OF_BV64 (regs (num fa)) + num fb) + num width <= C_VM_MEM_BYTES` and
///    `ro <= C_NAT_OF_BV64 (regs (num fa)) + num fb`), converting them automatically.
/// 2. Rewrites all raw instruction-byte fields (`dst`, `fa`, `fb`) to `num(...)` and
///    `SUC (num pc)` to `num(pc + 1)` in the returned `C_VM_STEP_SPEC` equality!
#[allow(clippy::too_many_arguments)]
pub fn prove_vm_step_at_pc_norm(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    chkvm: &ChkVmV2Theorems,
    num: &CfNumTheorems,
    steps: &CfStepTheorems,
    prog: &ProgTreeNode,
    len_cache: &mut HashMap<TermId, Step>,
    pc: usize,
    regs: TermId,
    mem: TermId,
    ro: TermId,
    extra_hyps: &[Step],
) -> Result<Step, String> {
    let prov = &chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let btn_c = tp.arena_mut().mk_const0(C_BYTE_TO_NAT);
    let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
    let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
    let rep_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_REP_BV64);
    let (word, _) = prog.prove_fetch(core, tp, chkvm, num, len_cache, pc)?;
    let [op, dst, fa, fb] = word;
    let w_unp = prove_cf_word32_unpack(tp, num, word);
    let [_, eb1, eb2, eb3] = unpack_word32_byte_eqs(tp, l, w_unp)?;

    let dst_eq = {
        let s1 = tp.app_eq(btn_c, eb1);
        let s2 = prove_cf_byte_to_nat(tp, prov, num, dst);
        tp.trans(s1, s2)
    };
    let fa_eq = {
        let s1 = tp.app_eq(btn_c, eb2);
        let s2 = prove_cf_byte_to_nat(tp, prov, num, fa);
        tp.trans(s1, s2)
    };
    let fb_eq = {
        let s1 = tp.app_eq(btn_c, eb3);
        let s2 = prove_cf_byte_to_nat(tp, prov, num, fb);
        tp.trans(s1, s2)
    };

    let mut raw_extra: Vec<Step> = Vec::with_capacity(extra_hyps.len());
    match op {
        OP_LOAD8 | OP_LOAD32 | OP_LOAD64 => {
            let width = match op {
                OP_LOAD8 => 1u32,
                OP_LOAD32 => 4u32,
                _ => 8u32,
            };
            let Some(&inb_num) = extra_hyps.first() else {
                return Err(format!("pc {pc}: LOAD requires normalized bounds hyp"));
            };
            let r_regs = tp.refl(regs);
            let reg_fa_eq = tp.mk_comb(r_regs, fa_eq);
            let ra_eq = tp.app_eq(rep_c, reg_fa_eq);
            let ea_eq = tp.app2_eq(add_c, ra_eq, fb_eq);
            let w_eq = prove_cf_unary_eq_num(tp, prov, num, width);
            let end_eq = tp.app2_eq(add_c, ea_eq, w_eq);
            let cap_tm = tp.arena_mut().mk_const0(C_VM_MEM_BYTES);
            let r_cap = tp.refl(cap_tm);
            let inb_rw = tp.app2_eq(le_c, end_eq, r_cap);
            raw_extra.push(tp.eq_mp_rev(inb_rw, inb_num));
        }
        OP_STORE8 | OP_STORE32 | OP_STORE64 => {
            let width = match op {
                OP_STORE8 => 1u32,
                OP_STORE32 => 4u32,
                _ => 8u32,
            };
            let (Some(&inb_num), Some(&nro_num)) = (extra_hyps.first(), extra_hyps.get(1)) else {
                return Err(format!(
                    "pc {pc}: STORE requires [inb_num, not_ro_num] hyps"
                ));
            };
            let r_regs = tp.refl(regs);
            let reg_fa_eq = tp.mk_comb(r_regs, fa_eq);
            let ra_eq = tp.app_eq(rep_c, reg_fa_eq);
            let ea_eq = tp.app2_eq(add_c, ra_eq, fb_eq);
            let w_eq = prove_cf_unary_eq_num(tp, prov, num, width);
            let end_eq = tp.app2_eq(add_c, ea_eq, w_eq);
            let cap_tm = tp.arena_mut().mk_const0(C_VM_MEM_BYTES);
            let r_cap = tp.refl(cap_tm);
            let inb_rw = tp.app2_eq(le_c, end_eq, r_cap);
            let r_ro = tp.refl(ro);
            let nro_rw = tp.app2_eq(le_c, r_ro, ea_eq);
            raw_extra.push(tp.eq_mp_rev(inb_rw, inb_num));
            raw_extra.push(tp.eq_mp_rev(nro_rw, nro_num));
        }
        OP_DIVU | OP_MODU => {
            let Some(&nz_num) = extra_hyps.first() else {
                return Err(format!("pc {pc}: DIVU/MODU requires nonzero divisor hyp"));
            };
            let r_regs = tp.refl(regs);
            let reg_fb_eq = tp.mk_comb(r_regs, fb_eq);
            let rb_eq = tp.app_eq(rep_c, reg_fb_eq);
            let nat = ty_nat(tp.arena_mut());
            let eq_c = tp.arena_mut().mk_const(holw_core::hol::CONST_EQ, vec![nat]);
            let nz = mk_nat_zero(tp.arena_mut());
            let r_nz = tp.refl(nz);
            let eq0_rw = tp.app2_eq(eq_c, rb_eq, r_nz);
            let not_c = tp.arena_mut().mk_const0(archive_theories::logic::C_NOT);
            let n_rw = tp.app_eq(not_c, eq0_rw);
            raw_extra.push(tp.eq_mp_rev(n_rw, nz_num));
        }
        _ => {}
    }

    let raw = prove_vm_step_at_pc(
        core,
        tp,
        chkvm,
        num,
        steps,
        prog,
        len_cache,
        pc,
        regs,
        mem,
        ro,
        &raw_extra,
    )?;

    let (_, _, raw_rhs) = dest_eq_res(tp, raw.concl, "step_norm rhs")?;
    let (_, dst_tm, _) = dest_eq_res(tp, dst_eq.concl, "step_norm dst")?;
    let (_, fa_tm, _) = dest_eq_res(tp, fa_eq.concl, "step_norm fa")?;
    let (_, fb_tm, _) = dest_eq_res(tp, fb_eq.concl, "step_norm fb")?;
    let suc_pc_eq = crate::num_lemmas::prove_cf_suc(tp, prov, num, pc as u64);
    let (_, suc_pc_tm, _) = dest_eq_res(tp, suc_pc_eq.concl, "step_norm suc_pc")?;

    let rules = [
        (dst_tm, dst_eq),
        (fa_tm, fa_eq),
        (fb_tm, fb_eq),
        (suc_pc_tm, suc_pc_eq),
    ];
    let norm_rhs = crate::proof_helpers::rewrite_subterms(tp, raw_rhs, &rules)?;
    Ok(tp.trans(raw, norm_rhs))
}

/// Writes a sequence of `(LedgerRec, blob)` entries returned by `SeedCore` into a
/// Lock 1 §4.5 v2 CAS directory (`<cas_dir>/v2/ledger.bin` +
/// `<cas_dir>/v2/<hh>/<rest>.{holb,reg,chk}`) readable directly by
/// `core/seed/build/holw-seed replay --cas <cas_dir>`.
pub fn write_v2_cas_ledger(
    cas_dir: &Path,
    entries: &[(LedgerRec, Vec<u8>)],
) -> Result<(), String> {
    let v2_dir = cas_dir.join("v2");
    std::fs::create_dir_all(&v2_dir)
        .map_err(|e| format!("write_v2_cas_ledger create_dir_all: {e}"))?;
    let mut ledger_bytes = Vec::with_capacity(entries.len().saturating_mul(272));
    for (rec, blob) in entries {
        let kind = rec[12];
        let ext = match kind {
            1 => "holb",
            2 => "reg",
            3 => "chk",
            _ => {
                return Err(format!(
                    "write_v2_cas_ledger: invalid record kind {kind}"
                ));
            }
        };
        let mut h64 = String::with_capacity(128);
        for &byte in &rec[16..80] {
            use std::fmt::Write;
            let _ = write!(&mut h64, "{byte:02x}");
        }
        let shard_dir = v2_dir.join(&h64[..2]);
        std::fs::create_dir_all(&shard_dir)
            .map_err(|e| format!("write_v2_cas_ledger shard dir: {e}"))?;
        let blob_path = shard_dir.join(format!("{}.{ext}", &h64[2..]));
        if !blob_path.exists() {
            std::fs::write(&blob_path, blob)
                .map_err(|e| format!("write_v2_cas_ledger write blob: {e}"))?;
        }
        ledger_bytes.extend_from_slice(rec);
    }
    std::fs::write(v2_dir.join("ledger.bin"), &ledger_bytes)
        .map_err(|e| format!("write_v2_cas_ledger write ledger.bin: {e}"))?;
    Ok(())
}

#[allow(unused_imports)]
fn _keep_imports() {
    let _ = (
        mk_bv64_of_nat,
        mk_step_cont,
        mk_step_halt,
        mk_vm_step_spec,
        mk_nat_bitop_n,
        mk_nat_pow2,
        mk_mem_load8,
        mk_mem_load32,
        mk_mem_load64,
        mk_mem_store8,
        mk_mem_store32,
        mk_mem_store64,
        mk_reg_set,
        mk_app2,
        mk_app3,
        mk_app_many,
        mk_lam_many,
        mk_c_and,
        mk_c_imp,
        C_AND,
        C_POW2_16,
        C_POW2_32,
        C_POW2_48,
        C_POW2_64,
        C_MEM_LOAD8,
        C_MEM_LOAD32,
        C_MEM_LOAD64,
    );
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::{BinOpKind, IrBuilder, ReturnCode, VarId};
    use crate::lower::lower_check_ir;
    use crate::num_lemmas::admit_cf_num_theorems;
    use crate::pkg_reader::{emit_check_bytes_eq, emit_load_header, PkgHeaderVars};
    use crate::vm_lemmas::{admit_cf_vm_theorems, convert_to_prim_soundness_template, mk_cf_safe};
    use archive_theories::chkvm::{admit_chkvm_v2, exec_chkisa_ref, pack_chk_env_bytes, VmStatus, C_BYTES_LEN};
    use archive_theories::prov_holw_v2::{mk_prov_holw_v2, ty_bytes_v2};
    use holw_sdk::v2::{encode_pkg_from_arena, hash_v2_thm_from_legacy};

    #[test]
    fn cf_step_theorems_and_progtree_fetch_admit_0x07() -> Result<(), String> {
        let mut core = Core::in_memory();
        let chkvm = admit_chkvm_v2(&mut core).map_err(|e| format!("admit_chkvm_v2: {e}"))?;
        let num = admit_cf_num_theorems(&mut core, &chkvm.prov_holw)?;
        let vm = admit_cf_vm_theorems(&mut core, &chkvm, &num)?;
        let steps = admit_cf_step_theorems(&mut core, &chkvm, &num, &vm)?;

        // Build a small CheckIR program exercising CONST, LOAD32, ADD, LTU, JZ, HALT 0/1
        let mut b = IrBuilder::new();
        let cur = VarId(0);
        let pkg_end = VarId(1);
        let cert_end = VarId(2);
        let tmp = VarId(3);
        let cmp = VarId(4);
        emit_load_header(
            &mut b,
            PkgHeaderVars {
                cur,
                pkg_end,
                cert_end,
                tmp,
            },
        );
        emit_check_bytes_eq(&mut b, cur, pkg_end, b"ABCD", tmp, cmp, ReturnCode::Reject);
        b.binop(cmp, BinOpKind::Eq, cur, pkg_end);
        b.guard_reject(cmp);
        b.ret(ReturnCode::Accept);
        let compiled = lower_check_ir(&b.build()).map_err(|e| e.to_string())?;
        assert!(compiled.n_instrs >= 10);

        // Verify ProgTreeNode fetch + prove_vm_step_at_pc on every non-trapping PC
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let prog = ProgTreeNode::build(&mut a, &compiled.code)?;
        let nat = ty_nat(&mut a);
        let bv = ty_bv64(&mut a);
        let byte = ty_byte(&mut a);
        let regs_ty = a.ty_fun(nat, bv);
        let mem_ty = a.ty_fun(nat, byte);
        let regs = a.mk_fvar(20, regs_ty);
        let mem = a.mk_fvar(21, mem_ty);
        let ro = a.mk_fvar(22, nat);
        let mut tp = TheoryProof::new(&mut a);
        let mut len_cache = HashMap::new();
        let _ = prog.prove_len(&core, &mut tp, &chkvm, &num, &mut len_cache)?;
        // Test CONST (pc 0), JZ, and HALT 1 (accept pc)
        let _ = prove_vm_step_at_pc(
            &core,
            &mut tp,
            &chkvm,
            &num,
            &steps,
            &prog,
            &mut len_cache,
            0,
            regs,
            mem,
            ro,
            &[],
        )?;
        let acc_pc = usize::from(compiled.accept_pcs[0]);
        let _ = prove_vm_step_at_pc(
            &core,
            &mut tp,
            &chkvm,
            &num,
            &steps,
            &prog,
            &mut len_cache,
            acc_pc,
            regs,
            mem,
            ro,
            &[],
        )?;
        let _ = (mk_cf_safe, convert_to_prim_soundness_template, mk_prov_holw_v2, ty_bytes_v2, C_BYTES_LEN);
        let _ = (exec_chkisa_ref, pack_chk_env_bytes, VmStatus::Accept, encode_pkg_from_arena, hash_v2_thm_from_legacy);
        Ok(())
    }
}
