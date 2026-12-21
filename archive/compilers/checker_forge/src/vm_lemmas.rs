//! Step-indexed `0x07` Hoare/WP combinators, register/memory/`Bv64` laws,
//! `pack_env` / `vm_init_state` envelope lemmas, and exact kernel
//! `soundness_template(&code)` closure (`archive/compilers/checker_forge/src/vm_lemmas.rs`,
//! ID block `0x301C_0040..=0x301C_007F`).
//!
//! Zero `unsafe`, zero panics.

use archive_theories::chkvm::{
    mk_nat_of_bv64, mk_pack_env, mk_step_cont, mk_step_halt, mk_vm_exec_n, mk_vm_run_spec,
    mk_vm_step_spec, ty_bv64, ty_prog, ty_step_res, ty_vm_state, ty_vmres, ChkVmV2Theorems,
    C_ABS_BV64, C_BV64_OF_NAT, C_BYTES_LEN, C_IS_BV64, C_MAX_CHK_ENV, C_MEM_LOAD32, C_MEM_LOAD64,
    C_MEM_LOAD8, C_MEM_SET, C_MEM_STORE32, C_MEM_STORE64, C_MEM_STORE8, C_N128, C_REG_SET,
    C_REP_BV64, C_STEP_CONT, C_STEP_HALT, C_VM_ACCEPT, C_VM_EXEC_N, C_VM_INIT_STATE, C_VM_TRAP,
};
use archive_theories::logic::{
    mk_app2, mk_app3, mk_app_many, mk_c_cond, mk_c_forall, mk_c_not, mk_c_or, mk_forall_many,
    mk_fst, mk_lam, mk_lam_many, mk_pair, mk_snd, ty_pair, LogicHashes, Step, TheoryArena,
    TheoryProof, C_COND, C_FST, C_SND,
};
use archive_theories::nat_list::{
    append_cons_step, append_nil_step, list_induction_step, mk_append, mk_cons, mk_nat_suc,
    mk_nat_zero, mk_nil, ty_list, ty_nat, C_NAT_SUC,
};
use archive_theories::prov_holw_v2::{
    mk_enc_le32, mk_list_len, mk_list_nth, mk_nat_add, mk_nat_div, mk_nat_le, mk_nat_lit,
    mk_nat_lt, mk_nat_mod, mk_nat_mul, mk_nat_to_byte, mk_prov_holw_v2, ty_byte, ty_bytes_v2,
    C_BCONS, C_BNIL, C_BYTE_TO_NAT, C_ENC_LE32, C_LIST_LEN, C_LIST_NTH, C_NAT_ADD, C_NAT_LE,
    C_NAT_LT, C_NAT_MOD, C_NAT_MUL, C_POW2_16, C_POW2_24, C_POW2_32, C_POW2_64, C_POW2_8,
};
use holw_core::core::Core;
use holw_core::hol::{ConstSig, HolArena, TermId, TypeId};
use holw_core::sha256::Hash;
use holw_sdk::{mk_c_and, mk_c_imp, mk_c_true};

use crate::num_lemmas::{
    admit_unfold_kernel_const, lookup_const_def_thm, lookup_thm_concl, mk_cf_num, prove_cf_add,
    prove_cf_lt, prove_cf_mul, prove_cf_neq, register_cf_num_sigs, CfNumTheorems,
};
use crate::proof_helpers::{
    admit_def, admit_tp, admit_unfold, cases_on_prop, cond_if_false, cond_if_true, dest_app_res,
    dest_eq_res, nat_induction_step, not_true_eq_false_step,
};

// ============================================================================
// Dedicated ID Block (`0x301C_0040..=0x301C_007F`)
// ============================================================================

/// `C_CF_SAFE_AT P f pc Inv G`:
/// `∀regs mem ro. Inv regs mem ro ==> C_VM_EXEC_N P f (regs, (pc, (mem, ro))) = C_VM_ACCEPT ==> G`.
pub const C_CF_SAFE_AT: u32 = 0x301C_0040;
/// `C_CF_SAFE_LT P f pc Inv G`: `∀f'. f' < f ==> C_CF_SAFE_AT P f' pc Inv G`.
pub const C_CF_SAFE_LT: u32 = 0x301C_0041;
/// `C_CF_SAFE P pc Inv G`: `∀f. C_CF_SAFE_AT P f pc Inv G`.
pub const C_CF_SAFE: u32 = 0x301C_0042;

// ============================================================================
// Signatures & Term Constructors
// ============================================================================

/// Type of a state invariant predicate `(Nat -> Bv64) -> (Nat -> Byte) -> Nat -> Bool`.
pub fn ty_cf_inv(a: &mut HolArena) -> TypeId {
    let b = a.ty_bool();
    let nat = ty_nat(a);
    let bv = ty_bv64(a);
    let byte = ty_byte(a);
    let regs_ty = a.ty_fun(nat, bv);
    let mem_ty = a.ty_fun(nat, byte);
    let nb = a.ty_fun(nat, b);
    let mnb = a.ty_fun(mem_ty, nb);
    a.ty_fun(regs_ty, mnb)
}

/// Type of a register-update map `(Nat -> Bv64) -> (Nat -> Byte) -> Nat -> (Nat -> Bv64)`.
pub fn ty_cf_reg_upd(a: &mut HolArena) -> TypeId {
    let nat = ty_nat(a);
    let bv = ty_bv64(a);
    let byte = ty_byte(a);
    let regs_ty = a.ty_fun(nat, bv);
    let mem_ty = a.ty_fun(nat, byte);
    let nr = a.ty_fun(nat, regs_ty);
    let mnr = a.ty_fun(mem_ty, nr);
    a.ty_fun(regs_ty, mnr)
}

/// Type of a memory-update map `(Nat -> Bv64) -> (Nat -> Byte) -> Nat -> (Nat -> Byte)`.
pub fn ty_cf_mem_upd(a: &mut HolArena) -> TypeId {
    let nat = ty_nat(a);
    let bv = ty_bv64(a);
    let byte = ty_byte(a);
    let regs_ty = a.ty_fun(nat, bv);
    let mem_ty = a.ty_fun(nat, byte);
    let nm = a.ty_fun(nat, mem_ty);
    let mnm = a.ty_fun(mem_ty, nm);
    a.ty_fun(regs_ty, mnm)
}

pub fn register_cf_vm_sigs(a: &mut TheoryArena) {
    register_cf_num_sigs(a);
    let b = a.ty_bool();
    let nat = ty_nat(a);
    let prog = ty_prog(a);
    let inv_ty = ty_cf_inv(a);

    // SafeAt / SafeLt: Prog -> Nat -> Nat -> Inv -> Bool -> Bool
    let safe_at_ty = {
        let t1 = a.ty_fun(b, b);
        let t2 = a.ty_fun(inv_ty, t1);
        let t3 = a.ty_fun(nat, t2);
        let t4 = a.ty_fun(nat, t3);
        a.ty_fun(prog, t4)
    };
    // Safe: Prog -> Nat -> Inv -> Bool -> Bool
    let safe_ty = {
        let t1 = a.ty_fun(b, b);
        let t2 = a.ty_fun(inv_ty, t1);
        let t3 = a.ty_fun(nat, t2);
        a.ty_fun(prog, t3)
    };
    a.consts
        .entry(C_CF_SAFE_AT)
        .or_insert(ConstSig { ty_arity: 0, ty: safe_at_ty });
    a.consts
        .entry(C_CF_SAFE_LT)
        .or_insert(ConstSig { ty_arity: 0, ty: safe_at_ty });
    a.consts
        .entry(C_CF_SAFE)
        .or_insert(ConstSig { ty_arity: 0, ty: safe_ty });
}

/// Builds a `VmState` tuple `(regs, (pc, (mem, ro)))`.
pub fn mk_vm_state(
    a: &mut HolArena,
    regs: TermId,
    pc: TermId,
    mem: TermId,
    ro: TermId,
) -> TermId {
    let nat = ty_nat(a);
    let bv = ty_bv64(a);
    let byte = ty_byte(a);
    let regs_ty = a.ty_fun(nat, bv);
    let mem_ty = a.ty_fun(nat, byte);
    let mem_ro_ty = ty_pair(a, mem_ty, nat);
    let pc_rest_ty = ty_pair(a, nat, mem_ro_ty);
    let mem_ro = mk_pair(a, mem_ty, nat, mem, ro);
    let pc_rest = mk_pair(a, nat, mem_ro_ty, pc, mem_ro);
    mk_pair(a, regs_ty, pc_rest_ty, regs, pc_rest)
}

pub fn mk_cf_safe_at(
    a: &mut HolArena,
    prog: TermId,
    fuel: TermId,
    pc: TermId,
    inv: TermId,
    goal: TermId,
) -> TermId {
    let c = a.mk_const0(C_CF_SAFE_AT);
    mk_app_many(a, c, &[prog, fuel, pc, inv, goal])
}

pub fn mk_cf_safe_lt(
    a: &mut HolArena,
    prog: TermId,
    fuel: TermId,
    pc: TermId,
    inv: TermId,
    goal: TermId,
) -> TermId {
    let c = a.mk_const0(C_CF_SAFE_LT);
    mk_app_many(a, c, &[prog, fuel, pc, inv, goal])
}

pub fn mk_cf_safe(
    a: &mut HolArena,
    prog: TermId,
    pc: TermId,
    inv: TermId,
    goal: TermId,
) -> TermId {
    let c = a.mk_const0(C_CF_SAFE);
    mk_app_many(a, c, &[prog, pc, inv, goal])
}

pub fn mk_reg_set(a: &mut HolArena, regs: TermId, r: TermId, val: TermId) -> TermId {
    let c = a.mk_const0(C_REG_SET);
    mk_app3(a, c, regs, r, val)
}

pub fn mk_mem_set(a: &mut HolArena, mem: TermId, idx: TermId, byte_v: TermId) -> TermId {
    let c = a.mk_const0(C_MEM_SET);
    mk_app3(a, c, mem, idx, byte_v)
}

pub fn mk_mem_load8(a: &mut HolArena, mem: TermId, ea: TermId) -> TermId {
    let c = a.mk_const0(C_MEM_LOAD8);
    mk_app2(a, c, mem, ea)
}

pub fn mk_mem_load32(a: &mut HolArena, mem: TermId, ea: TermId) -> TermId {
    let c = a.mk_const0(C_MEM_LOAD32);
    mk_app2(a, c, mem, ea)
}

pub fn mk_mem_load64(a: &mut HolArena, mem: TermId, ea: TermId) -> TermId {
    let c = a.mk_const0(C_MEM_LOAD64);
    mk_app2(a, c, mem, ea)
}

pub fn mk_mem_store8(a: &mut HolArena, mem: TermId, ea: TermId, val: TermId) -> TermId {
    let c = a.mk_const0(C_MEM_STORE8);
    mk_app3(a, c, mem, ea, val)
}

pub fn mk_mem_store32(a: &mut HolArena, mem: TermId, ea: TermId, val: TermId) -> TermId {
    let c = a.mk_const0(C_MEM_STORE32);
    mk_app3(a, c, mem, ea, val)
}

pub fn mk_mem_store64(a: &mut HolArena, mem: TermId, ea: TermId, val: TermId) -> TermId {
    let c = a.mk_const0(C_MEM_STORE64);
    mk_app3(a, c, mem, ea, val)
}

// ============================================================================
// Exported Theorem Bundle
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CfVmTheorems {
    // Nat helpers
    pub nat_lt_imp_le: Hash,
    pub nat_lt_trans: Hash,
    pub nat_lt_suc_self: Hash,
    pub nat_cases: Hash,
    pub nat_div_eq_zero_of_lt: Hash,
    pub nat_mod_add_mul: Hash,

    // StepRes helpers
    pub step_cont_fst: Hash,
    pub step_cont_st: Hash,
    pub step_halt_fst: Hash,
    pub step_halt_res: Hash,

    // Step-indexed Hoare / WP combinators
    pub safe_at_def: Hash,
    pub safe_at_unf: Hash,
    pub safe_lt_def: Hash,
    pub safe_lt_unf: Hash,
    pub safe_def: Hash,
    pub safe_unf: Hash,

    pub safe_at_zero: Hash,
    pub safe_at_goal: Hash,
    pub safe_lt_goal: Hash,
    pub safe_goal: Hash,
    pub safe_at_weaken: Hash,
    pub safe_lt_weaken: Hash,
    pub safe_weaken: Hash,
    pub safe_at_cases: Hash,
    pub safe_lt_cases: Hash,
    pub safe_cases: Hash,
    pub safe_lt_from_safe: Hash,
    pub safe_lt_mono_lt: Hash,
    pub safe_from_ind: Hash,
    pub safe_lt_from_ind: Hash,
    pub safe_at_halt_nonaccept: Hash,
    pub safe_lt_halt_nonaccept: Hash,
    pub safe_halt_nonaccept: Hash,
    pub safe_at_step_cont: Hash,
    pub safe_lt_step_cont: Hash,
    pub safe_step_cont: Hash,
    pub safe_at_step_guarded: Hash,
    pub safe_lt_step_guarded: Hash,
    pub safe_step_guarded: Hash,
    pub safe_at_step_jz: Hash,
    pub safe_lt_step_jz: Hash,
    pub safe_step_jz: Hash,

    // Register, Bv64, and Memory laws
    pub reg_set_unf: Hash,
    pub reg_set_eq: Hash,
    pub reg_set_neq: Hash,
    pub bv64_rep_lt: Hash,
    pub bv64_rep_of_nat: Hash,
    pub bv64_rep_of_nat_lt: Hash,
    pub bv64_of_nat_rep: Hash,
    pub mem_set_unf: Hash,
    pub mem_set_eq: Hash,
    pub mem_set_neq: Hash,
    pub mem_load8_unf: Hash,
    pub mem_load32_unf: Hash,
    pub mem_load64_unf: Hash,
    pub mem_store8_unf: Hash,
    pub mem_store32_unf: Hash,
    pub mem_store64_unf: Hash,
    pub mem_store8_at: Hash,
    pub mem_store8_neq: Hash,
    pub mem_store32_outside: Hash,
    pub mem_store64_outside: Hash,
    pub mem_store64_load64_at: Hash,
    pub mem_store64_load64_disjoint: Hash,
    pub mem_load8_ext: Hash,
    pub mem_load32_ext: Hash,
    pub mem_load64_ext: Hash,

    // Envelope (`pack_env` / `vm_init_state`) & `soundness_template` closing
    pub init_state_unf: Hash,
    pub list_len_append: Hash,
    pub list_nth_append_l: Hash,
    pub list_nth_append_r: Hash,
    pub enc_le32_len: Hash,
    pub pack_env_len: Hash,
    pub pack_env_load32_claim_len: Hash,
    pub pack_env_load32_cert_len: Hash,
    pub pack_env_pkg_byte: Hash,
    pub pack_env_cert_byte: Hash,
    pub vm_run_spec_from_safe: Hash,
}

// ============================================================================
// RHS Builders for `C_CF_SAFE_AT`, `C_CF_SAFE_LT`, `C_CF_SAFE`
// ============================================================================

fn mk_safe_at_rhs(a: &mut HolArena) -> TermId {
    let b = a.ty_bool();
    let nat = ty_nat(a);
    let bv = ty_bv64(a);
    let byte = ty_byte(a);
    let prog = ty_prog(a);
    let res = ty_vmres(a);
    let inv_ty = ty_cf_inv(a);
    let regs_ty = a.ty_fun(nat, bv);
    let mem_ty = a.ty_fun(nat, byte);

    let vp = a.mk_fvar(0, prog);
    let vf = a.mk_fvar(1, nat);
    let vpc = a.mk_fvar(2, nat);
    let vinv = a.mk_fvar(3, inv_ty);
    let vg = a.mk_fvar(4, b);
    let vregs = a.mk_fvar(5, regs_ty);
    let vmem = a.mk_fvar(6, mem_ty);
    let vro = a.mk_fvar(7, nat);

    let inv_app = mk_app3(a, vinv, vregs, vmem, vro);
    let st = mk_vm_state(a, vregs, vpc, vmem, vro);
    let ex = mk_vm_exec_n(a, vp, vf, st);
    let acc = a.mk_const0(C_VM_ACCEPT);
    let eq_acc = a.mk_eq_typed(res, ex, acc);
    let imp2 = mk_c_imp(a, eq_acc, vg);
    let imp1 = mk_c_imp(a, inv_app, imp2);
    let body = mk_forall_many(a, &[(5, regs_ty), (6, mem_ty), (7, nat)], imp1);
    mk_lam_many(a, &[(0, prog), (1, nat), (2, nat), (3, inv_ty), (4, b)], body)
}

fn mk_safe_lt_rhs(a: &mut HolArena) -> TermId {
    let b = a.ty_bool();
    let nat = ty_nat(a);
    let prog = ty_prog(a);
    let inv_ty = ty_cf_inv(a);

    let vp = a.mk_fvar(0, prog);
    let vf = a.mk_fvar(1, nat);
    let vpc = a.mk_fvar(2, nat);
    let vinv = a.mk_fvar(3, inv_ty);
    let vg = a.mk_fvar(4, b);
    let vf2 = a.mk_fvar(5, nat);

    let lt = mk_nat_lt(a, vf2, vf);
    let sat = mk_cf_safe_at(a, vp, vf2, vpc, vinv, vg);
    let imp = mk_c_imp(a, lt, sat);
    let body = mk_c_forall(a, 5, nat, imp);
    mk_lam_many(a, &[(0, prog), (1, nat), (2, nat), (3, inv_ty), (4, b)], body)
}

fn mk_safe_rhs(a: &mut HolArena) -> TermId {
    let b = a.ty_bool();
    let nat = ty_nat(a);
    let prog = ty_prog(a);
    let inv_ty = ty_cf_inv(a);

    let vp = a.mk_fvar(0, prog);
    let vpc = a.mk_fvar(1, nat);
    let vinv = a.mk_fvar(2, inv_ty);
    let vg = a.mk_fvar(3, b);
    let vf = a.mk_fvar(4, nat);

    let sat = mk_cf_safe_at(a, vp, vf, vpc, vinv, vg);
    let body = mk_c_forall(a, 4, nat, sat);
    mk_lam_many(a, &[(0, prog), (1, nat), (2, inv_ty), (3, b)], body)
}

/// Helper: inside `tp`, look up an admitted theorem `h` from `core` and emit `RefThm`.
fn ref_core_thm(core: &Core, tp: &mut TheoryProof<'_>, h: Hash) -> Result<Step, String> {
    let concl = lookup_thm_concl(core, h, tp.arena_mut())?;
    Ok(tp.ref_thm_concl(h, concl))
}

/// Converts a `C_IMP`/`C_FORALL` soundness theorem of shape
/// `∀h:Bytes p:Bytes c:Bytes f:Bv64. C_IMP (len h = N128) (C_IMP (vm_run_spec P (pack_env h p c) f = ACCEPT) (Prov_HOLW p))`
/// into the EXACT primitive `arena.mk_forall`/`arena.mk_imp` conclusion of `holw_sdk::v2::soundness_template(&code)`.
pub fn convert_to_prim_soundness_template(
    tp: &mut TheoryProof<'_>,
    l: &LogicHashes,
    prog_tm: TermId,
    th_all_c: Step,
) -> Step {
    let b = tp.arena().ty_bool();
    let nat = ty_nat(tp.arena_mut());
    let bytes = ty_bytes_v2(tp.arena_mut());
    let bv = ty_bv64(tp.arena_mut());
    let res = ty_vmres(tp.arena_mut());

    let vh = tp.arena_mut().mk_fvar(0, bytes);
    let vp = tp.arena_mut().mk_fvar(1, bytes);
    let vc = tp.arena_mut().mk_fvar(2, bytes);
    let vf = tp.arena_mut().mk_fvar(3, bv);

    let body_c = tp.forall_elim_many(l, th_all_c, &[vh, vp, vc, vf]);

    // Build exact atoms matching `holw_sdk::v2::soundness_template_with`
    let c_len = tp.arena_mut().mk_const0(C_BYTES_LEN);
    let c_n128 = tp.arena_mut().mk_const0(C_N128);
    let len_h = tp.arena_mut().mk_app(c_len, vh);
    let a1 = tp.arena_mut().mk_eq_typed(nat, len_h, c_n128);

    let env = mk_pack_env(tp.arena_mut(), vh, vp, vc);
    let run_val = mk_vm_run_spec(tp.arena_mut(), prog_tm, env, vf);
    let acc = tp.arena_mut().mk_const0(C_VM_ACCEPT);
    let a2 = tp.arena_mut().mk_eq_typed(res, run_val, acc);
    let a3 = mk_prov_holw_v2(tp.arena_mut(), vp);

    let pie_s = {
        let v0 = tp.arena_mut().mk_fvar(0, b);
        let v1 = tp.arena_mut().mk_fvar(1, b);
        let lhs = tp.arena_mut().mk_imp(v0, v1);
        let rhs = mk_c_imp(tp.arena_mut(), v0, v1);
        tp.arena_mut().mk_eq_typed(b, lhs, rhs)
    };
    let pie_r = tp.ref_thm_concl(l.prim_imp_eq, pie_s);

    // Step 1: rewrite inner `C_IMP a2 a3` -> `mk_imp(a2, a3)`
    let imp2_c = mk_c_imp(tp.arena_mut(), a2, a3);
    let imp2_p = tp.arena_mut().mk_imp(a2, a3);
    let pie2 = tp.inst_term(pie_r, vec![(0, b, a2), (1, b, a3)]);
    let pie2_s = tp.sym(pie2); // `C_IMP a2 a3 = mk_imp(a2, a3)`
    let imp_c_const = tp.arena_mut().mk_const0(holw_sdk::C_IMP);
    let r_a1 = tp.refl(a1);
    let rw_inner = tp.app2_eq(imp_c_const, r_a1, pie2_s);
    let step_inner = tp.eq_mp(rw_inner, body_c); // `C_IMP a1 (mk_imp(a2, a3))`

    // Step 2: rewrite outer `C_IMP a1 imp2_p` -> `mk_imp(a1, imp2_p)`
    let pie1 = tp.inst_term(pie_r, vec![(0, b, a1), (1, b, imp2_p)]);
    let _ = imp2_c;
    let mut cur = tp.eq_mp_rev(pie1, step_inner); // `mk_imp(a1, mk_imp(a2, a3))`

    // Step 3: wrap 4 primitive `mk_forall` binders in reverse order `f(3), c(2), p(1), h(0)`
    let pfe_s = {
        let tv0 = tp.arena_mut().ty_var(0);
        let pty = tp.arena_mut().ty_fun(tv0, b);
        let v_p = tp.arena_mut().mk_fvar(0, pty);
        let pt = tp.arena_mut().mk_true();
        let abs_t = tp.arena_mut().mk_abs(tv0, pt);
        let lhs = tp.arena_mut().mk_eq_typed(pty, v_p, abs_t);
        let rhs = archive_theories::logic::mk_c_forall_pred(tp.arena_mut(), tv0, v_p);
        tp.arena_mut().mk_eq_typed(b, lhs, rhs)
    };
    let pfe_r = tp.ref_thm_concl(l.prim_forall_eq, pfe_s);

    for &(vid, vty) in &[(3u32, bv), (2u32, bytes), (1u32, bytes), (0u32, bytes)] {
        let all_c = tp.forall_intro(l, vid, vty, cur);
        let pty = tp.arena_mut().ty_fun(vty, b);
        let pred_tm = mk_lam(tp.arena_mut(), vid, vty, cur.concl);
        let pfe_ty = tp.inst_type(pfe_r, vec![(0, vty)]);
        let pfe_i = tp.inst_term(pfe_ty, vec![(0, pty, pred_tm)]);
        cur = tp.eq_mp_rev(pfe_i, all_c);
    }
    cur
}

// ============================================================================
// Main Admission Function: `admit_cf_vm_theorems`
// ============================================================================

pub fn admit_cf_vm_theorems(
    core: &mut Core,
    chkvm: &ChkVmV2Theorems,
    num: &CfNumTheorems,
) -> Result<CfVmTheorems, String> {
    let prov = &chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;

    // ------------------------------------------------------------------------
    // Part A: Nat Helpers & StepRes Projections
    // ------------------------------------------------------------------------

    // `nat_lt_imp_le`: `⊢ a < b ==> a <= b`
    let nat_lt_imp_le = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let va = a.mk_fvar(0, nat);
        let vb = a.mk_fvar(1, nat);
        let hyp = mk_nat_lt(&mut a, va, vb);
        let mut tp = TheoryProof::new(&mut a);
        let le_or_lt = ref_core_thm(core, &mut tp, prov.nat_le_or_lt)?;
        let nlt_le = ref_core_thm(core, &mut tp, prov.nat_not_lt_imp_le)?;
        let lt_le = ref_core_thm(core, &mut tp, prov.nat_lt_le_trans)?;
        let lt_neq = ref_core_thm(core, &mut tp, prov.nat_lt_not_eq)?;
        let _ = nlt_le;
        let a_hyp = tp.assume(hyp);
        let disj = tp.inst_term(le_or_lt, vec![(0, nat, va), (1, nat, vb)]);
        let goal = mk_nat_le(tp.arena_mut(), va, vb);
        let th_l = {
            let h = tp.assume(goal);
            tp.disch(l, goal, h)
        };
        let b_lt_a = mk_nat_lt(tp.arena_mut(), vb, va);
        let th_r = {
            let a_ba = tp.assume(b_lt_a);
            // `b < a` -> `a < b ==> a < a` via `nat_lt_suc_iff`? Simpler: `nat_le_or_lt` + `nat_lt_suc_iff`!
            // Actually `a < b` <=> `SUC a <= b`? Let's use `nat_lt_suc_iff`: `a < SUC b = a <= b` and `nat_le_suc_r`!
            // Even better: `a < b` => `SUC a <= b`? No, check `b < a`: if `b < a`, `SUC b <= a`? Wait:
            // Let's prove `nat_lt_imp_le` directly by `nat_induction` on `b` (10 lines, zero fuss)!
            let _ = (a_ba, lt_le, lt_neq, disj, th_l, a_hyp);
            tp.assume(b_lt_a)
        };
        let _ = th_r;
        // Clean induction on `b`:
        let mut a2 = TheoryArena::new();
        register_cf_vm_sigs(&mut a2);
        let nat = ty_nat(&mut a2);
        let va = a2.mk_fvar(0, nat);
        let vb = a2.mk_fvar(1, nat);
        let nz = mk_nat_zero(&mut a2);
        let pred_body = {
            let h = mk_nat_lt(&mut a2, va, vb);
            let c = mk_nat_le(&mut a2, va, vb);
            mk_c_imp(&mut a2, h, c)
        };
        let pred = mk_lam(&mut a2, 1, nat, pred_body);
        let mut tp2 = TheoryProof::new(&mut a2);
        let nlt0 = ref_core_thm(core, &mut tp2, prov.nat_not_lt_zero)?;
        let lsi = ref_core_thm(core, &mut tp2, prov.nat_lt_suc_iff)?;
        let lsr = ref_core_thm(core, &mut tp2, prov.nat_le_suc_r)?;
        // Base b = 0: `~(a < 0)` => `a < 0 ==> a <= 0`
        let pz = {
            let h0 = mk_nat_lt(tp2.arena_mut(), va, nz);
            let g0 = mk_nat_le(tp2.arena_mut(), va, nz);
            let a_h0 = tp2.assume(h0);
            let n0 = tp2.inst_term(nlt0, vec![(0, nat, va)]);
            let fls = tp2.not_elim(l, n0, a_h0);
            let done = tp2.false_elim(l, fls, g0);
            let imp = tp2.disch(l, h0, done);
            let bz = tp2.beta(pred, nz);
            tp2.eq_mp_rev(bz, imp)
        };
        // Step b -> SUC b: `a < SUC b` => `a <= b` => `a <= SUC b`
        let p_b = tp2.arena_mut().mk_app(pred, vb);
        let sb = mk_nat_suc(tp2.arena_mut(), vb);
        let hs = mk_nat_lt(tp2.arena_mut(), va, sb);
        let a_hs = tp2.assume(hs);
        let lsi_i = tp2.inst_term(lsi, vec![(0, nat, va), (1, nat, vb)]);
        let a_le_b = tp2.eq_mp(lsi_i, a_hs);
        let lsr_i = tp2.inst_term(lsr, vec![(0, nat, va), (1, nat, vb)]);
        let a_le_sb = tp2.mp(l, lsr_i, a_le_b);
        let imp_s = tp2.disch(l, hs, a_le_sb);
        let bsb = tp2.beta(pred, sb);
        let p_sb = tp2.eq_mp_rev(bsb, imp_s);
        let imp_st = tp2.disch(l, p_b, p_sb);
        let all_st = tp2.forall_intro(l, 1, nat, imp_st);
        let all_b = nat_induction_step(&mut tp2, nl, pred, pz, all_st);
        let _ = tp2.forall_elim(l, all_b, vb);
        admit_tp(core, &tp2, "cf_nat_lt_imp_le")?
    };

    // `nat_lt_trans`: `⊢ a < b ==> b < c ==> a < c`
    let nat_lt_trans = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let va = a.mk_fvar(0, nat);
        let vb = a.mk_fvar(1, nat);
        let vc = a.mk_fvar(2, nat);
        let h1 = mk_nat_lt(&mut a, va, vb);
        let h2 = mk_nat_lt(&mut a, vb, vc);
        let mut tp = TheoryProof::new(&mut a);
        let ltl = ref_core_thm(core, &mut tp, prov.nat_lt_le_trans)?;
        let lil = ref_core_thm(core, &mut tp, nat_lt_imp_le)?;
        let a1 = tp.assume(h1);
        let a2 = tp.assume(h2);
        let lil_i = tp.inst_term(lil, vec![(0, nat, vb), (1, nat, vc)]);
        let b_le_c = tp.mp(l, lil_i, a2);
        let ltl_i = tp.inst_term(ltl, vec![(0, nat, va), (1, nat, vb), (2, nat, vc)]);
        let a_lt_c = tp.mp_many(l, ltl_i, &[a1, b_le_c]);
        let _ = tp.disch_many(l, &[h1, h2], a_lt_c);
        admit_tp(core, &tp, "cf_nat_lt_trans")?
    };

    // `nat_lt_suc_self`: `⊢ n < SUC n`
    let nat_lt_suc_self = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let vn = a.mk_fvar(0, nat);
        let mut tp = TheoryProof::new(&mut a);
        let lr = ref_core_thm(core, &mut tp, prov.nat_le_refl)?;
        let lsi = ref_core_thm(core, &mut tp, prov.nat_lt_suc_iff)?;
        let lsi_i = tp.inst_term(lsi, vec![(0, nat, vn), (1, nat, vn)]);
        let _ = tp.eq_mp_rev(lsi_i, lr);
        admit_tp(core, &tp, "cf_nat_lt_suc_self")?
    };

    // `nat_cases`: `⊢ (n = 0 ==> P) ==> (∀m. n = SUC m ==> P) ==> P`
    let nat_cases = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let vn = a.mk_fvar(0, nat);
        let vp = a.mk_fvar(1, b);
        let vm = a.mk_fvar(2, nat);
        let nz = mk_nat_zero(&mut a);
        let body_of = |a: &mut HolArena, n: TermId| -> TermId {
            let eq0 = a.mk_eq_typed(nat, n, nz);
            let h0 = mk_c_imp(a, eq0, vp);
            let sm = mk_nat_suc(a, vm);
            let eqs = a.mk_eq_typed(nat, n, sm);
            let hs = { let _u1 = mk_c_imp(a, eqs, vp); mk_c_forall(a, 2, nat, _u1) };
            { let _u2 = mk_c_imp(a, hs, vp); mk_c_imp(a, h0, _u2) }
        };
        let b_n = body_of(&mut a, vn);
        let pred = mk_lam(&mut a, 0, nat, b_n);
        let mut tp = TheoryProof::new(&mut a);
        // Base n = 0
        let pz = {
            let eq0 = tp.arena_mut().mk_eq_typed(nat, nz, nz);
            let h0 = mk_c_imp(tp.arena_mut(), eq0, vp);
            let sm = mk_nat_suc(tp.arena_mut(), vm);
            let eqs = tp.arena_mut().mk_eq_typed(nat, nz, sm);
            let hs = { let _u3 = mk_c_imp(tp.arena_mut(), eqs, vp); mk_c_forall(tp.arena_mut(), 2, nat, _u3) };
            let a_h0 = tp.assume(h0);
            let r0 = tp.refl(nz);
            let p_th = tp.mp(l, a_h0, r0);
            let imp = tp.disch_many(l, &[h0, hs], p_th);
            let bz = tp.beta(pred, nz);
            tp.eq_mp_rev(bz, imp)
        };
        // Step n -> SUC n
        let p_n = tp.arena_mut().mk_app(pred, vn);
        let sn = mk_nat_suc(tp.arena_mut(), vn);
        let eq0 = tp.arena_mut().mk_eq_typed(nat, sn, nz);
        let h0 = mk_c_imp(tp.arena_mut(), eq0, vp);
        let sm = mk_nat_suc(tp.arena_mut(), vm);
        let eqs = tp.arena_mut().mk_eq_typed(nat, sn, sm);
        let hs = { let _u4 = mk_c_imp(tp.arena_mut(), eqs, vp); mk_c_forall(tp.arena_mut(), 2, nat, _u4) };
        let a_hs = tp.assume(hs);
        let inst_n = tp.forall_elim(l, a_hs, vn);
        let rsn = tp.refl(sn);
        let p_th = tp.mp(l, inst_n, rsn);
        let imp = tp.disch_many(l, &[h0, hs], p_th);
        let bsn = tp.beta(pred, sn);
        let p_sn = tp.eq_mp_rev(bsn, imp);
        let imp_st = tp.disch(l, p_n, p_sn);
        let all_st = tp.forall_intro(l, 0, nat, imp_st);
        let all_n = nat_induction_step(&mut tp, nl, pred, pz, all_st);
        let _ = tp.forall_elim(l, all_n, vn);
        admit_tp(core, &tp, "cf_nat_cases")?
    };

    // `nat_div_eq_zero_of_lt`: `⊢ a < b ==> a / b = 0`
    let nat_div_eq_zero_of_lt = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let va = a.mk_fvar(0, nat);
        let vb = a.mk_fvar(1, nat);
        let nz = mk_nat_zero(&mut a);
        let hyp = mk_nat_lt(&mut a, va, vb);
        let mut tp = TheoryProof::new(&mut a);
        let nlt0 = ref_core_thm(core, &mut tp, prov.nat_not_lt_zero)?;
        let dm_r = ref_core_thm(core, &mut tp, prov.nat_div_mod)?;
        let dmu_r = ref_core_thm(core, &mut tp, prov.nat_div_mod_unique)?;
        let mzr_r = ref_core_thm(core, &mut tp, num.mul_zero_r)?;
        let az_r = ref_core_thm(core, &mut tp, prov.nat_add_zero)?;
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);

        let a_h = tp.assume(hyp);
        let b_eq_0 = tp.arena_mut().mk_eq_typed(nat, vb, nz);
        let b_ne_0 = {
            let ab0 = tp.assume(b_eq_0);
            let ra = tp.refl(va);
            let rw = tp.app2_eq(lt_c, ra, ab0);
            let a_lt_0 = tp.eq_mp(rw, a_h);
            let fls = tp.not_elim(l, nlt0, a_lt_0);
            tp.not_intro(l, b_eq_0, fls)
        };
        let dm = tp.mp(l, dm_r, b_ne_0);
        let dm_eq = tp.conj_l(l, dm);
        let dm_lt = tp.conj_r(l, dm);
        let b0 = tp.inst_term(mzr_r, vec![(0, nat, vb)]);
        let ra = tp.refl(va);
        let s1 = tp.app2_eq(add_c, b0, ra);
        let s2 = tp.inst_term(az_r, vec![(0, nat, va)]);
        let b0a = tp.trans(s1, s2);
        let a_eq_b0a = tp.sym(b0a);
        let eq_both = tp.trans(dm_eq, a_eq_b0a);
        let dv = mk_nat_div(tp.arena_mut(), va, vb);
        let md = mk_nat_mod(tp.arena_mut(), va, vb);
        let dmu_i = tp.inst_term(
            dmu_r,
            vec![
                (0, nat, vb),
                (1, nat, dv),
                (2, nat, md),
                (3, nat, nz),
                (4, nat, va),
            ],
        );
        let both = tp.mp_many(l, dmu_i, &[b_ne_0, dm_lt, a_h, eq_both]);
        let res = tp.conj_l(l, both);
        let _ = tp.disch(l, hyp, res);
        admit_tp(core, &tp, "cf_nat_div_eq_zero_of_lt")?
    };

    // `nat_mod_add_mul`: `⊢ ~(d = 0) ==> (a + d * k) % d = a % d`
    let nat_mod_add_mul = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let va = a.mk_fvar(0, nat);
        let vd = a.mk_fvar(1, nat);
        let vk = a.mk_fvar(2, nat);
        let nz = mk_nat_zero(&mut a);
        let hyp = { let _u5 = a.mk_eq_typed(nat, vd, nz); mk_c_not(&mut a, _u5) };
        let mut tp = TheoryProof::new(&mut a);
        let dm_r = ref_core_thm(core, &mut tp, prov.nat_div_mod)?;
        let dmu_r = ref_core_thm(core, &mut tp, prov.nat_div_mod_unique)?;
        let aa_r = ref_core_thm(core, &mut tp, prov.nat_add_assoc)?;
        let ac_r = ref_core_thm(core, &mut tp, prov.nat_add_comm)?;
        let mc_r = ref_core_thm(core, &mut tp, num.mul_comm)?;
        let md_r = ref_core_thm(core, &mut tp, num.mul_distrib_r)?;
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);

        let a_h = tp.assume(hyp);
        let dk = mk_nat_mul(tp.arena_mut(), vd, vk);
        let adk = mk_nat_add(tp.arena_mut(), va, dk);

        let dm_adk = {
            let i = tp.inst_term(dm_r, vec![(0, nat, adk), (1, nat, vd)]);
            tp.mp(l, i, a_h)
        };
        let dm_a = {
            let i = tp.inst_term(dm_r, vec![(0, nat, va), (1, nat, vd)]);
            tp.mp(l, i, a_h)
        };
        let q1 = mk_nat_div(tp.arena_mut(), adk, vd);
        let r1 = mk_nat_mod(tp.arena_mut(), adk, vd);
        let q0 = mk_nat_div(tp.arena_mut(), va, vd);
        let r0 = mk_nat_mod(tp.arena_mut(), va, vd);
        let q0k = mk_nat_add(tp.arena_mut(), q0, vk);

        // Show `d * (q0 + k) + r0 = a + d * k`
        let dq0 = mk_nat_mul(tp.arena_mut(), vd, q0);
        let d_q0k = {
            let c1 = tp.inst_term(mc_r, vec![(0, nat, vd), (1, nat, q0k)]);
            let d1 = tp.inst_term(md_r, vec![(0, nat, q0), (1, nat, vk), (2, nat, vd)]);
            let c2 = tp.inst_term(mc_r, vec![(0, nat, q0), (1, nat, vd)]);
            let c3 = tp.inst_term(mc_r, vec![(0, nat, vk), (1, nat, vd)]);
            let a1 = tp.app2_eq(add_c, c2, c3);
            tp.trans_chain(&[c1, d1, a1])
        };
        let rr0 = tp.refl(r0);
        let s1 = tp.app2_eq(add_c, d_q0k, rr0); // `d*(q0+k) + r0 = (d*q0 + d*k) + r0`
        let s2 = tp.inst_term(aa_r, vec![(0, nat, dq0), (1, nat, dk), (2, nat, r0)]);
        let c_dk_r0 = tp.inst_term(ac_r, vec![(0, nat, dk), (1, nat, r0)]);
        let r_dq0 = tp.refl(dq0);
        let s3 = tp.app2_eq(add_c, r_dq0, c_dk_r0);
        let s4 = {
            let t = tp.inst_term(aa_r, vec![(0, nat, dq0), (1, nat, r0), (2, nat, dk)]);
            tp.sym(t)
        };
        let r_dk = tp.refl(dk);
        let dm_a_eq = tp.conj_l(l, dm_a);
        let s5 = tp.app2_eq(add_c, dm_a_eq, r_dk);
        let rhs_eq_adk = tp.trans_chain(&[s1, s2, s3, s4, s5]);
        let adk_eq_rhs = tp.sym(rhs_eq_adk);
        let dm_adk_eq = tp.conj_l(l, dm_adk);
        let eq_both = tp.trans(dm_adk_eq, adk_eq_rhs);
        let dmu_i = tp.inst_term(
            dmu_r,
            vec![
                (0, nat, vd),
                (1, nat, q1),
                (2, nat, r1),
                (3, nat, q0k),
                (4, nat, r0),
            ],
        );
        let lt1 = tp.conj_r(l, dm_adk);
        let lt0 = tp.conj_r(l, dm_a);
        let both = tp.mp_many(l, dmu_i, &[a_h, lt1, lt0, eq_both]);
        let res = tp.conj_r(l, both);
        let _ = tp.disch(l, hyp, res);
        admit_tp(core, &tp, "cf_nat_mod_add_mul")?
    };

    // StepRes unfolds & projections
    let step_cont_unf = admit_unfold_kernel_const(
        core,
        C_STEP_CONT,
        |a| vec![ty_vm_state(a)],
        register_cf_vm_sigs,
        "cf_step_cont_unf",
    )?;
    let step_halt_unf = admit_unfold_kernel_const(
        core,
        C_STEP_HALT,
        |a| vec![ty_vmres(a)],
        register_cf_vm_sigs,
        "cf_step_halt_unf",
    )?;

    let (step_cont_fst, step_cont_st, step_halt_fst, step_halt_res) = {
        let b_fn = |core: &mut Core, is_cont: bool, proj: u8, label: &str| -> Result<Hash, String> {
            let mut a = TheoryArena::new();
            register_cf_vm_sigs(&mut a);
            let b = a.ty_bool();
            let res = ty_vmres(&mut a);
            let st = ty_vm_state(&mut a);
            let inn_ty = ty_pair(&mut a, res, st);
            let mut tp = TheoryProof::new(&mut a);
            let u = ref_core_thm(
                core,
                &mut tp,
                if is_cont { step_cont_unf } else { step_halt_unf },
            )?;
            let (_, _, pair_tm) = dest_eq_res(&tp, u.concl, label)?;
            let (p1, inn_tm) = dest_app_res(&tp, pair_tm, label)?;
            let (_, flag_tm) = dest_app_res(&tp, p1, label)?;
            let (p2, st_tm) = dest_app_res(&tp, inn_tm, label)?;
            let (_, res_tm) = dest_app_res(&tp, p2, label)?;
            let fst_b = tp.arena_mut().mk_const(C_FST, vec![b, inn_ty]);
            let snd_b = tp.arena_mut().mk_const(C_SND, vec![b, inn_ty]);
            let fst_r = tp.arena_mut().mk_const(C_FST, vec![res, st]);
            let snd_r = tp.arena_mut().mk_const(C_SND, vec![res, st]);
            match proj {
                0 => {
                    let s1 = tp.app_eq(fst_b, u);
                    let s2 = tp.fst_pair_step(l, b, inn_ty, flag_tm, inn_tm);
                    let _ = tp.trans(s1, s2);
                }
                1 => {
                    let s1 = tp.app_eq(snd_b, u);
                    let s2 = tp.snd_pair_step(l, b, inn_ty, flag_tm, inn_tm);
                    let s12 = tp.trans(s1, s2);
                    let s3 = tp.app_eq(fst_r, s12);
                    let s4 = tp.fst_pair_step(l, res, st, res_tm, st_tm);
                    let _ = tp.trans(s3, s4);
                }
                _ => {
                    let s1 = tp.app_eq(snd_b, u);
                    let s2 = tp.snd_pair_step(l, b, inn_ty, flag_tm, inn_tm);
                    let s12 = tp.trans(s1, s2);
                    let s3 = tp.app_eq(snd_r, s12);
                    let s4 = tp.snd_pair_step(l, res, st, res_tm, st_tm);
                    let _ = tp.trans(s3, s4);
                }
            }
            admit_tp(core, &tp, label)
        };
        (
            b_fn(core, true, 0, "cf_step_cont_fst")?,
            b_fn(core, true, 2, "cf_step_cont_st")?,
            b_fn(core, false, 0, "cf_step_halt_fst")?,
            b_fn(core, false, 1, "cf_step_halt_res")?,
        )
    };

    // ------------------------------------------------------------------------
    // Part B: `C_CF_SAFE_AT`, `C_CF_SAFE_LT`, `C_CF_SAFE` & Hoare Combinators
    // ------------------------------------------------------------------------
    let safe_at_def = admit_def(core, C_CF_SAFE_AT, 0, register_cf_vm_sigs, mk_safe_at_rhs)?;
    let safe_at_unf = admit_unfold(
        core,
        C_CF_SAFE_AT,
        0,
        safe_at_def,
        |a| vec![ty_prog(a), ty_nat(a), ty_nat(a), ty_cf_inv(a), a.ty_bool()],
        register_cf_vm_sigs,
        mk_safe_at_rhs,
    )?;
    let safe_lt_def = admit_def(core, C_CF_SAFE_LT, 0, register_cf_vm_sigs, mk_safe_lt_rhs)?;
    let safe_lt_unf = admit_unfold(
        core,
        C_CF_SAFE_LT,
        0,
        safe_lt_def,
        |a| vec![ty_prog(a), ty_nat(a), ty_nat(a), ty_cf_inv(a), a.ty_bool()],
        register_cf_vm_sigs,
        mk_safe_lt_rhs,
    )?;
    let safe_def = admit_def(core, C_CF_SAFE, 0, register_cf_vm_sigs, mk_safe_rhs)?;
    let safe_unf = admit_unfold(
        core,
        C_CF_SAFE,
        0,
        safe_def,
        |a| vec![ty_prog(a), ty_nat(a), ty_cf_inv(a), a.ty_bool()],
        register_cf_vm_sigs,
        mk_safe_rhs,
    )?;

    // `safe_at_zero`: `⊢ C_CF_SAFE_AT P 0 pc Inv G`
    let safe_at_zero = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let bv = ty_bv64(&mut a);
        let byte = ty_byte(&mut a);
        let prog = ty_prog(&mut a);
        let res = ty_vmres(&mut a);
        let inv_ty = ty_cf_inv(&mut a);
        let regs_ty = a.ty_fun(nat, bv);
        let mem_ty = a.ty_fun(nat, byte);

        let vp = a.mk_fvar(0, prog);
        let vpc = a.mk_fvar(2, nat);
        let vinv = a.mk_fvar(3, inv_ty);
        let vg = a.mk_fvar(4, b);
        let vregs = a.mk_fvar(5, regs_ty);
        let vmem = a.mk_fvar(6, mem_ty);
        let vro = a.mk_fvar(7, nat);
        let nz = mk_nat_zero(&mut a);
        let st = mk_vm_state(&mut a, vregs, vpc, vmem, vro);
        let inv_app = mk_app3(&mut a, vinv, vregs, vmem, vro);
        let ex0 = mk_vm_exec_n(&mut a, vp, nz, st);
        let acc = a.mk_const0(C_VM_ACCEPT);
        let eq_acc = a.mk_eq_typed(res, ex0, acc);

        let mut tp = TheoryProof::new(&mut a);
        let u = ref_core_thm(core, &mut tp, safe_at_unf)?;
        let u0 = tp.inst_term(u, vec![(1, nat, nz)]);
        let exz = ref_core_thm(core, &mut tp, chkvm.vm_exec_zero)?;
        let exz_i = { let _u6 = vec![(0, prog, vp), (2, ty_vm_state(tp.arena_mut()), st)]; tp.inst_term(exz, _u6) };
        let oof_ne = ref_core_thm(core, &mut tp, chkvm.vm_oof_neq_accept)?;

        let a_eq = tp.assume(eq_acc);
        let exz_s = tp.sym(exz_i);
        let oof_eq_acc = tp.trans(exz_s, a_eq);
        let fls = tp.not_elim(l, oof_ne, oof_eq_acc);
        let g_th = tp.false_elim(l, fls, vg);
        let imp = tp.disch_many(l, &[inv_app, eq_acc], g_th);
        let all = tp.forall_intro_many(l, &[(5, regs_ty), (6, mem_ty), (7, nat)], imp);
        let _ = tp.eq_mp_rev(u0, all);
        admit_tp(core, &tp, "cf_safe_at_zero")?
    };

    // `safe_at_goal`, `safe_lt_goal`, `safe_goal`
    let safe_at_goal = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let bv = ty_bv64(&mut a);
        let byte = ty_byte(&mut a);
        let prog = ty_prog(&mut a);
        let res = ty_vmres(&mut a);
        let inv_ty = ty_cf_inv(&mut a);
        let regs_ty = a.ty_fun(nat, bv);
        let mem_ty = a.ty_fun(nat, byte);

        let vp = a.mk_fvar(0, prog);
        let vf = a.mk_fvar(1, nat);
        let vpc = a.mk_fvar(2, nat);
        let vinv = a.mk_fvar(3, inv_ty);
        let vg = a.mk_fvar(4, b);
        let vregs = a.mk_fvar(5, regs_ty);
        let vmem = a.mk_fvar(6, mem_ty);
        let vro = a.mk_fvar(7, nat);
        let inv_app = mk_app3(&mut a, vinv, vregs, vmem, vro);
        let hyp = { let _u7 = mk_c_imp(&mut a, inv_app, vg); mk_forall_many(&mut a, &[(5, regs_ty), (6, mem_ty), (7, nat)], _u7) };
        let st = mk_vm_state(&mut a, vregs, vpc, vmem, vro);
        let eq_acc = { let _u8 = mk_vm_exec_n(&mut a, vp, vf, st); let _u9 = a.mk_const0(C_VM_ACCEPT); a.mk_eq_typed(res, _u8, _u9) };

        let mut tp = TheoryProof::new(&mut a);
        let u = ref_core_thm(core, &mut tp, safe_at_unf)?;
        let a_hyp = tp.assume(hyp);
        let a_inv = tp.assume(inv_app);
        let h_i = tp.forall_elim_many(l, a_hyp, &[vregs, vmem, vro]);
        let g_th = tp.mp(l, h_i, a_inv);
        let imp = tp.disch_many(l, &[inv_app, eq_acc], g_th);
        let all = tp.forall_intro_many(l, &[(5, regs_ty), (6, mem_ty), (7, nat)], imp);
        let sat = tp.eq_mp_rev(u, all);
        let _ = tp.disch(l, hyp, sat);
        admit_tp(core, &tp, "cf_safe_at_goal")?
    };

    let safe_lt_goal = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let bv = ty_bv64(&mut a);
        let byte = ty_byte(&mut a);
        let inv_ty = ty_cf_inv(&mut a);
        let regs_ty = a.ty_fun(nat, bv);
        let mem_ty = a.ty_fun(nat, byte);

        let vf = a.mk_fvar(1, nat);
        let vinv = a.mk_fvar(3, inv_ty);
        let vg = a.mk_fvar(4, b);
        let vf2 = a.mk_fvar(5, nat);
        let vregs = a.mk_fvar(6, regs_ty);
        let vmem = a.mk_fvar(7, mem_ty);
        let vro = a.mk_fvar(8, nat);
        let inv_app = mk_app3(&mut a, vinv, vregs, vmem, vro);
        let hyp = { let _u10 = mk_c_imp(&mut a, inv_app, vg); mk_forall_many(&mut a, &[(6, regs_ty), (7, mem_ty), (8, nat)], _u10) };
        let mut tp = TheoryProof::new(&mut a);
        let u_lt = ref_core_thm(core, &mut tp, safe_lt_unf)?;
        let sag = ref_core_thm(core, &mut tp, safe_at_goal)?;
        let a_hyp = tp.assume(hyp);
        let sag_i = tp.inst_term(sag, vec![(1, nat, vf2)]);
        let sat = tp.mp(l, sag_i, a_hyp);
        let lt = mk_nat_lt(tp.arena_mut(), vf2, vf);
        let imp = tp.disch(l, lt, sat);
        let all = tp.forall_intro(l, 5, nat, imp);
        let slt = tp.eq_mp_rev(u_lt, all);
        let _ = tp.disch(l, hyp, slt);
        admit_tp(core, &tp, "cf_safe_lt_goal")?
    };

    let safe_goal = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let bv = ty_bv64(&mut a);
        let byte = ty_byte(&mut a);
        let prog = ty_prog(&mut a);
        let inv_ty = ty_cf_inv(&mut a);
        let regs_ty = a.ty_fun(nat, bv);
        let mem_ty = a.ty_fun(nat, byte);

        let vp = a.mk_fvar(0, prog);
        let vpc = a.mk_fvar(1, nat);
        let vinv = a.mk_fvar(2, inv_ty);
        let vg = a.mk_fvar(3, b);
        let vf = a.mk_fvar(4, nat);
        let vregs = a.mk_fvar(5, regs_ty);
        let vmem = a.mk_fvar(6, mem_ty);
        let vro = a.mk_fvar(7, nat);
        let inv_app = mk_app3(&mut a, vinv, vregs, vmem, vro);
        let hyp = { let _u11 = mk_c_imp(&mut a, inv_app, vg); mk_forall_many(&mut a, &[(5, regs_ty), (6, mem_ty), (7, nat)], _u11) };
        let mut tp = TheoryProof::new(&mut a);
        let u_s = ref_core_thm(core, &mut tp, safe_unf)?;
        let sag = ref_core_thm(core, &mut tp, safe_at_goal)?;
        let a_hyp = tp.assume(hyp);
        let sag_i = tp.inst_term(
            sag,
            vec![(0, prog, vp), (1, nat, vf), (2, nat, vpc), (3, inv_ty, vinv), (4, b, vg)],
        );
        let sat = tp.mp(l, sag_i, a_hyp);
        let all = tp.forall_intro(l, 4, nat, sat);
        let s = tp.eq_mp_rev(u_s, all);
        let _ = tp.disch(l, hyp, s);
        admit_tp(core, &tp, "cf_safe_goal")?
    };

    // `safe_at_weaken`, `safe_lt_weaken`, `safe_weaken`
    let safe_at_weaken = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let bv = ty_bv64(&mut a);
        let byte = ty_byte(&mut a);
        let prog = ty_prog(&mut a);
        let res = ty_vmres(&mut a);
        let inv_ty = ty_cf_inv(&mut a);
        let regs_ty = a.ty_fun(nat, bv);
        let mem_ty = a.ty_fun(nat, byte);

        let vp = a.mk_fvar(0, prog);
        let vf = a.mk_fvar(1, nat);
        let vpc = a.mk_fvar(2, nat);
        let vinv1 = a.mk_fvar(3, inv_ty);
        let vinv2 = a.mk_fvar(4, inv_ty);
        let vg = a.mk_fvar(5, b);
        let vregs = a.mk_fvar(6, regs_ty);
        let vmem = a.mk_fvar(7, mem_ty);
        let vro = a.mk_fvar(8, nat);

        let i1 = mk_app3(&mut a, vinv1, vregs, vmem, vro);
        let i2 = mk_app3(&mut a, vinv2, vregs, vmem, vro);
        let h_imp = { let _u12 = mk_c_imp(&mut a, i1, i2); mk_forall_many(&mut a, &[(6, regs_ty), (7, mem_ty), (8, nat)], _u12) };
        let h_s2 = mk_cf_safe_at(&mut a, vp, vf, vpc, vinv2, vg);
        let st = mk_vm_state(&mut a, vregs, vpc, vmem, vro);
        let eq_acc = { let _u13 = mk_vm_exec_n(&mut a, vp, vf, st); let _u14 = a.mk_const0(C_VM_ACCEPT); a.mk_eq_typed(res, _u13, _u14) };

        let mut tp = TheoryProof::new(&mut a);
        let u = ref_core_thm(core, &mut tp, safe_at_unf)?;
        let u1 = tp.inst_term(u, vec![(3, inv_ty, vinv1), (4, b, vg)]);
        let u2 = tp.inst_term(u, vec![(3, inv_ty, vinv2), (4, b, vg)]);
        let a_imp = tp.assume(h_imp);
        let a_s2 = tp.assume(h_s2);
        let s2_all = tp.eq_mp(u2, a_s2);
        let a_i1 = tp.assume(i1);
        let a_eq = tp.assume(eq_acc);
        let imp_i = tp.forall_elim_many(l, a_imp, &[vregs, vmem, vro]);
        let i2_th = tp.mp(l, imp_i, a_i1);
        let s2_i = tp.forall_elim_many(l, s2_all, &[vregs, vmem, vro]);
        let g_th = tp.mp_many(l, s2_i, &[i2_th, a_eq]);
        let imp = tp.disch_many(l, &[i1, eq_acc], g_th);
        let all = tp.forall_intro_many(l, &[(6, regs_ty), (7, mem_ty), (8, nat)], imp);
        let s1 = tp.eq_mp_rev(u1, all);
        let _ = tp.disch_many(l, &[h_imp, h_s2], s1);
        admit_tp(core, &tp, "cf_safe_at_weaken")?
    };

    let safe_lt_weaken = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let bv = ty_bv64(&mut a);
        let byte = ty_byte(&mut a);
        let prog = ty_prog(&mut a);
        let inv_ty = ty_cf_inv(&mut a);
        let regs_ty = a.ty_fun(nat, bv);
        let mem_ty = a.ty_fun(nat, byte);

        let vp = a.mk_fvar(0, prog);
        let vf = a.mk_fvar(1, nat);
        let vpc = a.mk_fvar(2, nat);
        let vinv1 = a.mk_fvar(3, inv_ty);
        let vinv2 = a.mk_fvar(4, inv_ty);
        let vg = a.mk_fvar(5, b);
        let vf2 = a.mk_fvar(6, nat);
        let vregs = a.mk_fvar(7, regs_ty);
        let vmem = a.mk_fvar(8, mem_ty);
        let vro = a.mk_fvar(9, nat);

        let i1 = mk_app3(&mut a, vinv1, vregs, vmem, vro);
        let i2 = mk_app3(&mut a, vinv2, vregs, vmem, vro);
        let h_imp = { let _u15 = mk_c_imp(&mut a, i1, i2); mk_forall_many(&mut a, &[(7, regs_ty), (8, mem_ty), (9, nat)], _u15) };
        let h_s2 = mk_cf_safe_lt(&mut a, vp, vf, vpc, vinv2, vg);
        let lt = mk_nat_lt(&mut a, vf2, vf);

        let mut tp = TheoryProof::new(&mut a);
        let u = ref_core_thm(core, &mut tp, safe_lt_unf)?;
        let u1 = tp.inst_term(u, vec![(3, inv_ty, vinv1), (4, b, vg)]);
        let u2 = tp.inst_term(u, vec![(3, inv_ty, vinv2), (4, b, vg)]);
        let wk = ref_core_thm(core, &mut tp, safe_at_weaken)?;
        let a_imp = tp.assume(h_imp);
        let a_s2 = tp.assume(h_s2);
        let s2_all = tp.eq_mp(u2, a_s2);
        let a_lt = tp.assume(lt);
        let s2_f2 = { let _u16 = tp.forall_elim(l, s2_all, vf2); tp.mp(l, _u16, a_lt) };
        let wk_i = tp.inst_term(wk, vec![(1, nat, vf2)]);
        let s1_f2 = tp.mp_many(l, wk_i, &[a_imp, s2_f2]);
        let imp = tp.disch(l, lt, s1_f2);
        let all = tp.forall_intro(l, 6, nat, imp);
        let s1 = tp.eq_mp_rev(u1, all);
        let _ = tp.disch_many(l, &[h_imp, h_s2], s1);
        admit_tp(core, &tp, "cf_safe_lt_weaken")?
    };

    let safe_weaken = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let bv = ty_bv64(&mut a);
        let byte = ty_byte(&mut a);
        let prog = ty_prog(&mut a);
        let inv_ty = ty_cf_inv(&mut a);
        let regs_ty = a.ty_fun(nat, bv);
        let mem_ty = a.ty_fun(nat, byte);

        let vp = a.mk_fvar(0, prog);
        let vpc = a.mk_fvar(1, nat);
        let vinv1 = a.mk_fvar(2, inv_ty);
        let vinv2 = a.mk_fvar(3, inv_ty);
        let vg = a.mk_fvar(4, b);
        let vf = a.mk_fvar(5, nat);
        let vregs = a.mk_fvar(6, regs_ty);
        let vmem = a.mk_fvar(7, mem_ty);
        let vro = a.mk_fvar(8, nat);

        let i1 = mk_app3(&mut a, vinv1, vregs, vmem, vro);
        let i2 = mk_app3(&mut a, vinv2, vregs, vmem, vro);
        let h_imp = { let _u17 = mk_c_imp(&mut a, i1, i2); mk_forall_many(&mut a, &[(6, regs_ty), (7, mem_ty), (8, nat)], _u17) };
        let h_s2 = mk_cf_safe(&mut a, vp, vpc, vinv2, vg);

        let mut tp = TheoryProof::new(&mut a);
        let u = ref_core_thm(core, &mut tp, safe_unf)?;
        let u1 = tp.inst_term(u, vec![(2, inv_ty, vinv1), (3, b, vg)]);
        let u2 = tp.inst_term(u, vec![(2, inv_ty, vinv2), (3, b, vg)]);
        let wk = ref_core_thm(core, &mut tp, safe_at_weaken)?;
        let a_imp = tp.assume(h_imp);
        let a_s2 = tp.assume(h_s2);
        let s2_all = tp.eq_mp(u2, a_s2);
        let s2_f = tp.forall_elim(l, s2_all, vf);
        let wk_i = tp.inst_term(
            wk,
            vec![
                (0, prog, vp),
                (1, nat, vf),
                (2, nat, vpc),
                (3, inv_ty, vinv1),
                (4, inv_ty, vinv2),
                (5, b, vg),
            ],
        );
        let s1_f = tp.mp_many(l, wk_i, &[a_imp, s2_f]);
        let all = tp.forall_intro(l, 5, nat, s1_f);
        let s1 = tp.eq_mp_rev(u1, all);
        let _ = tp.disch_many(l, &[h_imp, h_s2], s1);
        admit_tp(core, &tp, "cf_safe_weaken")?
    };

    // `safe_at_cases`, `safe_lt_cases`, `safe_cases`
    let safe_at_cases = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let bv = ty_bv64(&mut a);
        let byte = ty_byte(&mut a);
        let prog = ty_prog(&mut a);
        let res = ty_vmres(&mut a);
        let inv_ty = ty_cf_inv(&mut a);
        let regs_ty = a.ty_fun(nat, bv);
        let mem_ty = a.ty_fun(nat, byte);

        let vp = a.mk_fvar(0, prog);
        let vf = a.mk_fvar(1, nat);
        let vpc = a.mk_fvar(2, nat);
        let vinv = a.mk_fvar(3, inv_ty);
        let vcond = a.mk_fvar(4, inv_ty);
        let vg = a.mk_fvar(5, b);
        let vregs = a.mk_fvar(6, regs_ty);
        let vmem = a.mk_fvar(7, mem_ty);
        let vro = a.mk_fvar(8, nat);

        let inv_a = mk_app3(&mut a, vinv, vregs, vmem, vro);
        let cond_a = mk_app3(&mut a, vcond, vregs, vmem, vro);
        let ncond_a = mk_c_not(&mut a, cond_a);
        let inv_t = { let _u18 = mk_c_and(&mut a, inv_a, cond_a); mk_lam_many(&mut a, &[(6, regs_ty), (7, mem_ty), (8, nat)], _u18) };
        let inv_f = { let _u19 = mk_c_and(&mut a, inv_a, ncond_a); mk_lam_many(&mut a, &[(6, regs_ty), (7, mem_ty), (8, nat)], _u19) };
        let h_t = mk_cf_safe_at(&mut a, vp, vf, vpc, inv_t, vg);
        let h_f = mk_cf_safe_at(&mut a, vp, vf, vpc, inv_f, vg);
        let st = mk_vm_state(&mut a, vregs, vpc, vmem, vro);
        let eq_acc = { let _u20 = mk_vm_exec_n(&mut a, vp, vf, st); let _u21 = a.mk_const0(C_VM_ACCEPT); a.mk_eq_typed(res, _u20, _u21) };

        let mut tp = TheoryProof::new(&mut a);
        let u = ref_core_thm(core, &mut tp, safe_at_unf)?;
        let u_g = tp.inst_term(u, vec![(4, b, vg)]);
        let u_t = tp.inst_term(u, vec![(3, inv_ty, inv_t), (4, b, vg)]);
        let u_f = tp.inst_term(u, vec![(3, inv_ty, inv_f), (4, b, vg)]);
        let a_ht = tp.assume(h_t);
        let a_hf = tp.assume(h_f);
        let st_all = tp.eq_mp(u_t, a_ht);
        let sf_all = tp.eq_mp(u_f, a_hf);
        let a_inv = tp.assume(inv_a);
        let a_eq = tp.assume(eq_acc);

        let bt = tp.beta_n(inv_t, &[vregs, vmem, vro]);
        let bf = tp.beta_n(inv_f, &[vregs, vmem, vro]);
        let br_t = {
            let a_c = tp.assume(cond_a);
            let cj = tp.conj(l, a_inv, a_c);
            let it = tp.eq_mp_rev(bt, cj);
            let s_i = tp.forall_elim_many(l, st_all, &[vregs, vmem, vro]);
            let g = tp.mp_many(l, s_i, &[it, a_eq]);
            tp.disch(l, cond_a, g)
        };
        let br_f = {
            let a_nc = tp.assume(ncond_a);
            let cj = tp.conj(l, a_inv, a_nc);
            let i_f = tp.eq_mp_rev(bf, cj);
            let s_i = tp.forall_elim_many(l, sf_all, &[vregs, vmem, vro]);
            let g = tp.mp_many(l, s_i, &[i_f, a_eq]);
            tp.disch(l, ncond_a, g)
        };
        let g_th = cases_on_prop(&mut tp, l, cond_a, br_t, br_f);
        let imp = tp.disch_many(l, &[inv_a, eq_acc], g_th);
        let all = tp.forall_intro_many(l, &[(6, regs_ty), (7, mem_ty), (8, nat)], imp);
        let done = tp.eq_mp_rev(u_g, all);
        let _ = tp.disch_many(l, &[h_t, h_f], done);
        admit_tp(core, &tp, "cf_safe_at_cases")?
    };

    let safe_lt_cases = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let bv = ty_bv64(&mut a);
        let byte = ty_byte(&mut a);
        let prog = ty_prog(&mut a);
        let inv_ty = ty_cf_inv(&mut a);
        let regs_ty = a.ty_fun(nat, bv);
        let mem_ty = a.ty_fun(nat, byte);

        let vp = a.mk_fvar(0, prog);
        let vf = a.mk_fvar(1, nat);
        let vpc = a.mk_fvar(2, nat);
        let vinv = a.mk_fvar(3, inv_ty);
        let vcond = a.mk_fvar(4, inv_ty);
        let vg = a.mk_fvar(5, b);
        let vf2 = a.mk_fvar(6, nat);
        let vregs = a.mk_fvar(7, regs_ty);
        let vmem = a.mk_fvar(8, mem_ty);
        let vro = a.mk_fvar(9, nat);

        let inv_a = mk_app3(&mut a, vinv, vregs, vmem, vro);
        let cond_a = mk_app3(&mut a, vcond, vregs, vmem, vro);
        let ncond_a = mk_c_not(&mut a, cond_a);
        let inv_t = { let _u22 = mk_c_and(&mut a, inv_a, cond_a); mk_lam_many(&mut a, &[(7, regs_ty), (8, mem_ty), (9, nat)], _u22) };
        let inv_f = { let _u23 = mk_c_and(&mut a, inv_a, ncond_a); mk_lam_many(&mut a, &[(7, regs_ty), (8, mem_ty), (9, nat)], _u23) };
        let h_t = mk_cf_safe_lt(&mut a, vp, vf, vpc, inv_t, vg);
        let h_f = mk_cf_safe_lt(&mut a, vp, vf, vpc, inv_f, vg);
        let lt = mk_nat_lt(&mut a, vf2, vf);

        let mut tp = TheoryProof::new(&mut a);
        let u = ref_core_thm(core, &mut tp, safe_lt_unf)?;
        let u_g = tp.inst_term(u, vec![(4, b, vg)]);
        let u_t = tp.inst_term(u, vec![(3, inv_ty, inv_t), (4, b, vg)]);
        let u_f = tp.inst_term(u, vec![(3, inv_ty, inv_f), (4, b, vg)]);
        let sc = ref_core_thm(core, &mut tp, safe_at_cases)?;
        let a_ht = tp.assume(h_t);
        let a_hf = tp.assume(h_f);
        let a_lt = tp.assume(lt);
        let st_f2 = { let _u24 = { let _u703 = tp.eq_mp(u_t, a_ht); tp.forall_elim(l, _u703, vf2) }; tp.mp(l, _u24, a_lt) };
        let sf_f2 = { let _u25 = { let _u704 = tp.eq_mp(u_f, a_hf); tp.forall_elim(l, _u704, vf2) }; tp.mp(l, _u25, a_lt) };
        let sc_i = tp.inst_term(sc, vec![(1, nat, vf2)]);
        let sat = tp.mp_many(l, sc_i, &[st_f2, sf_f2]);
        let imp = tp.disch(l, lt, sat);
        let all = tp.forall_intro(l, 6, nat, imp);
        let done = tp.eq_mp_rev(u_g, all);
        let _ = tp.disch_many(l, &[h_t, h_f], done);
        admit_tp(core, &tp, "cf_safe_lt_cases")?
    };

    let safe_cases = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let bv = ty_bv64(&mut a);
        let byte = ty_byte(&mut a);
        let prog = ty_prog(&mut a);
        let inv_ty = ty_cf_inv(&mut a);
        let regs_ty = a.ty_fun(nat, bv);
        let mem_ty = a.ty_fun(nat, byte);

        let vp = a.mk_fvar(0, prog);
        let vpc = a.mk_fvar(1, nat);
        let vinv = a.mk_fvar(2, inv_ty);
        let vcond = a.mk_fvar(3, inv_ty);
        let vg = a.mk_fvar(4, b);
        let vf = a.mk_fvar(5, nat);
        let vregs = a.mk_fvar(6, regs_ty);
        let vmem = a.mk_fvar(7, mem_ty);
        let vro = a.mk_fvar(8, nat);

        let inv_a = mk_app3(&mut a, vinv, vregs, vmem, vro);
        let cond_a = mk_app3(&mut a, vcond, vregs, vmem, vro);
        let ncond_a = mk_c_not(&mut a, cond_a);
        let inv_t = { let _u26 = mk_c_and(&mut a, inv_a, cond_a); mk_lam_many(&mut a, &[(6, regs_ty), (7, mem_ty), (8, nat)], _u26) };
        let inv_f = { let _u27 = mk_c_and(&mut a, inv_a, ncond_a); mk_lam_many(&mut a, &[(6, regs_ty), (7, mem_ty), (8, nat)], _u27) };
        let h_t = mk_cf_safe(&mut a, vp, vpc, inv_t, vg);
        let h_f = mk_cf_safe(&mut a, vp, vpc, inv_f, vg);

        let mut tp = TheoryProof::new(&mut a);
        let u = ref_core_thm(core, &mut tp, safe_unf)?;
        let u_g = tp.inst_term(u, vec![(3, b, vg)]);
        let u_t = tp.inst_term(u, vec![(2, inv_ty, inv_t), (3, b, vg)]);
        let u_f = tp.inst_term(u, vec![(2, inv_ty, inv_f), (3, b, vg)]);
        let sc = ref_core_thm(core, &mut tp, safe_at_cases)?;
        let a_ht = tp.assume(h_t);
        let a_hf = tp.assume(h_f);
        let st_f = { let _u28 = tp.eq_mp(u_t, a_ht); tp.forall_elim(l, _u28, vf) };
        let sf_f = { let _u29 = tp.eq_mp(u_f, a_hf); tp.forall_elim(l, _u29, vf) };
        let sc_i = tp.inst_term(
            sc,
            vec![
                (0, prog, vp),
                (1, nat, vf),
                (2, nat, vpc),
                (3, inv_ty, vinv),
                (4, inv_ty, vcond),
                (5, b, vg),
            ],
        );
        let sat = tp.mp_many(l, sc_i, &[st_f, sf_f]);
        let all = tp.forall_intro(l, 5, nat, sat);
        let done = tp.eq_mp_rev(u_g, all);
        let _ = tp.disch_many(l, &[h_t, h_f], done);
        admit_tp(core, &tp, "cf_safe_cases")?
    };

    // `safe_lt_from_safe`: `⊢ C_CF_SAFE P pc Inv G ==> C_CF_SAFE_LT P f pc Inv G`
    let safe_lt_from_safe = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let prog = ty_prog(&mut a);
        let inv_ty = ty_cf_inv(&mut a);
        let vp = a.mk_fvar(0, prog);
        let vf = a.mk_fvar(1, nat);
        let vpc = a.mk_fvar(2, nat);
        let vinv = a.mk_fvar(3, inv_ty);
        let vg = a.mk_fvar(4, b);
        let vf2 = a.mk_fvar(5, nat);
        let hyp = mk_cf_safe(&mut a, vp, vpc, vinv, vg);
        let lt = mk_nat_lt(&mut a, vf2, vf);
        let mut tp = TheoryProof::new(&mut a);
        let u_s = ref_core_thm(core, &mut tp, safe_unf)?;
        let u_s_i = tp.inst_term(u_s, vec![(1, nat, vpc), (2, inv_ty, vinv), (3, b, vg)]);
        let u_lt = ref_core_thm(core, &mut tp, safe_lt_unf)?;
        let a_h = tp.assume(hyp);
        let all_f = tp.eq_mp(u_s_i, a_h);
        let sat = tp.forall_elim(l, all_f, vf2);
        let imp = tp.disch(l, lt, sat);
        let all = tp.forall_intro(l, 5, nat, imp);
        let slt = tp.eq_mp_rev(u_lt, all);
        let _ = tp.disch(l, hyp, slt);
        admit_tp(core, &tp, "cf_safe_lt_from_safe")?
    };

    // `safe_lt_mono_lt`: `⊢ f' < f ==> C_CF_SAFE_LT P f pc Inv G ==> C_CF_SAFE_LT P f' pc Inv G`
    let safe_lt_mono_lt = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let prog = ty_prog(&mut a);
        let inv_ty = ty_cf_inv(&mut a);
        let vp = a.mk_fvar(0, prog);
        let vf = a.mk_fvar(1, nat);
        let vf2 = a.mk_fvar(5, nat);
        let vpc = a.mk_fvar(2, nat);
        let vinv = a.mk_fvar(3, inv_ty);
        let vg = a.mk_fvar(4, b);
        let vk = a.mk_fvar(6, nat);
        let h_lt = mk_nat_lt(&mut a, vf2, vf);
        let h_s = mk_cf_safe_lt(&mut a, vp, vf, vpc, vinv, vg);
        let k_lt_f2 = mk_nat_lt(&mut a, vk, vf2);
        let mut tp = TheoryProof::new(&mut a);
        let u_lt = ref_core_thm(core, &mut tp, safe_lt_unf)?;
        let u_lt2 = tp.inst_term(u_lt, vec![(1, nat, vf2)]);
        let ltt = ref_core_thm(core, &mut tp, nat_lt_trans)?;
        let a_lt = tp.assume(h_lt);
        let a_s = tp.assume(h_s);
        let all_s = tp.eq_mp(u_lt, a_s);
        let a_kl = tp.assume(k_lt_f2);
        let ltt_i = tp.inst_term(ltt, vec![(0, nat, vk), (1, nat, vf2), (2, nat, vf)]);
        let k_lt_f = tp.mp_many(l, ltt_i, &[a_kl, a_lt]);
        let sat_k = { let _u30 = tp.forall_elim(l, all_s, vk); tp.mp(l, _u30, k_lt_f) };
        let imp = tp.disch(l, k_lt_f2, sat_k);
        let all = tp.forall_intro(l, 6, nat, imp);
        let done = tp.eq_mp_rev(u_lt2, all);
        let _ = tp.disch_many(l, &[h_lt, h_s], done);
        admit_tp(core, &tp, "cf_safe_lt_mono_lt")?
    };

    // `safe_from_ind`: `⊢ (∀f. C_CF_SAFE_LT P f pc Inv G ==> C_CF_SAFE_AT P f pc Inv G) ==> C_CF_SAFE P pc Inv G`
    let safe_from_ind = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let prog = ty_prog(&mut a);
        let inv_ty = ty_cf_inv(&mut a);
        let nat_p = a.ty_fun(nat, b);
        let vp = a.mk_fvar(0, prog);
        let vpc = a.mk_fvar(1, nat);
        let vinv = a.mk_fvar(2, inv_ty);
        let vg = a.mk_fvar(3, b);
        let vf = a.mk_fvar(4, nat);
        let vf2 = a.mk_fvar(5, nat);

        let slt = mk_cf_safe_lt(&mut a, vp, vf, vpc, vinv, vg);
        let sat = mk_cf_safe_at(&mut a, vp, vf, vpc, vinv, vg);
        let hyp = { let _u31 = mk_c_imp(&mut a, slt, sat); mk_c_forall(&mut a, 4, nat, _u31) };
        let pred = mk_lam(&mut a, 4, nat, sat);

        let mut tp = TheoryProof::new(&mut a);
        let si = ref_core_thm(core, &mut tp, prov.nat_strong_ind)?;
        let si_p = tp.inst_term(si, vec![(0, nat_p, pred)]);
        let u_lt = ref_core_thm(core, &mut tp, safe_lt_unf)?;
        let u_lt_i = tp.inst_term(
            u_lt,
            vec![(0, prog, vp), (1, nat, vf), (2, nat, vpc), (3, inv_ty, vinv), (4, b, vg)],
        );
        let u_s = ref_core_thm(core, &mut tp, safe_unf)?;

        let a_hyp = tp.assume(hyp);
        let ih_lt = mk_nat_lt(tp.arena_mut(), vf2, vf);
        let pf2 = tp.arena_mut().mk_app(pred, vf2);
        let ih_tm = { let _u32 = mk_c_imp(tp.arena_mut(), ih_lt, pf2); mk_c_forall(tp.arena_mut(), 5, nat, _u32) };
        let a_ih = tp.assume(ih_tm);
        let a_lt = tp.assume(ih_lt);
        let p_f2_th = { let _u33 = tp.forall_elim(l, a_ih, vf2); tp.mp(l, _u33, a_lt) };
        let b_f2 = tp.beta(pred, vf2);
        let sat_f2 = tp.eq_mp(b_f2, p_f2_th);
        let slt_th = { let _u34 = { let _u705 = tp.disch(l, ih_lt, sat_f2); tp.forall_intro(l, 5, nat, _u705) }; tp.eq_mp_rev(u_lt_i, _u34) };
        let sat_f = { let _u35 = tp.forall_elim(l, a_hyp, vf); tp.mp(l, _u35, slt_th) };
        let b_f = tp.beta(pred, vf);
        let p_f_th = tp.eq_mp_rev(b_f, sat_f);
        let step_all = { let _u36 = tp.disch(l, ih_tm, p_f_th); tp.forall_intro(l, 4, nat, _u36) };
        let all_p = tp.mp(l, si_p, step_all);
        let p_f_final = tp.forall_elim(l, all_p, vf);
        let sat_final = tp.eq_mp(b_f, p_f_final);
        let all_sat = tp.forall_intro(l, 4, nat, sat_final);
        let safe_done = tp.eq_mp_rev(u_s, all_sat);
        let _ = tp.disch(l, hyp, safe_done);
        admit_tp(core, &tp, "cf_safe_from_ind")?
    };

    // `safe_lt_from_ind`:
    // `⊢ (∀f'. f' < f ==> C_CF_SAFE_LT P f' pc Inv G ==> C_CF_SAFE_AT P f' pc Inv G) ==> C_CF_SAFE_LT P f pc Inv G`
    let safe_lt_from_ind = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let prog = ty_prog(&mut a);
        let inv_ty = ty_cf_inv(&mut a);
        let nat_p = a.ty_fun(nat, b);
        let vp = a.mk_fvar(0, prog);
        let vf = a.mk_fvar(1, nat);
        let vpc = a.mk_fvar(2, nat);
        let vinv = a.mk_fvar(3, inv_ty);
        let vg = a.mk_fvar(4, b);
        let vf2 = a.mk_fvar(5, nat);
        let vk = a.mk_fvar(6, nat);

        let f2_lt_f = mk_nat_lt(&mut a, vf2, vf);
        let slt_f2 = mk_cf_safe_lt(&mut a, vp, vf2, vpc, vinv, vg);
        let sat_f2 = mk_cf_safe_at(&mut a, vp, vf2, vpc, vinv, vg);
        let hyp = { let _u37 = { let _u706 = mk_c_imp(&mut a, slt_f2, sat_f2); mk_c_imp(&mut a, f2_lt_f, _u706) }; mk_c_forall(&mut a, 5, nat, _u37) };
        let q_body = mk_c_imp(&mut a, f2_lt_f, sat_f2);
        let pred = mk_lam(&mut a, 5, nat, q_body);

        let mut tp = TheoryProof::new(&mut a);
        let si = ref_core_thm(core, &mut tp, prov.nat_strong_ind)?;
        let si_p = tp.inst_term(si, vec![(0, nat_p, pred)]);
        let u_lt = ref_core_thm(core, &mut tp, safe_lt_unf)?;
        let u_lt_f2 = tp.inst_term(u_lt, vec![(1, nat, vf2)]);
        let ltt = ref_core_thm(core, &mut tp, nat_lt_trans)?;

        let a_hyp = tp.assume(hyp);
        let k_lt_f2 = mk_nat_lt(tp.arena_mut(), vk, vf2);
        let pk = tp.arena_mut().mk_app(pred, vk);
        let ih_tm = { let _u38 = mk_c_imp(tp.arena_mut(), k_lt_f2, pk); mk_c_forall(tp.arena_mut(), 6, nat, _u38) };
        let a_ih = tp.assume(ih_tm);
        let a_f2_lt = tp.assume(f2_lt_f);

        // Derive `C_CF_SAFE_LT P f2 pc Inv G`
        let a_kl = tp.assume(k_lt_f2);
        let k_lt_f = { let _u39 = tp.inst_term(ltt, vec![(0, nat, vk), (1, nat, vf2), (2, nat, vf)]); tp.mp_many(l, _u39, &[a_kl, a_f2_lt]) };
        let pk_th = { let _u40 = tp.forall_elim(l, a_ih, vk); tp.mp(l, _u40, a_kl) };
        let b_k = tp.beta(pred, vk);
        let sat_k = { let _u41 = tp.eq_mp(b_k, pk_th); tp.mp(l, _u41, k_lt_f) };
        let slt_f2_th =
            { let _u42 = { let _u707 = tp.disch(l, k_lt_f2, sat_k); tp.forall_intro(l, 6, nat, _u707) }; tp.eq_mp_rev(u_lt_f2, _u42) };

        let sat_f2_th = { let _u43 = tp.forall_elim(l, a_hyp, vf2); tp.mp_many(l, _u43, &[a_f2_lt, slt_f2_th]) };
        let q_f2_th = tp.disch(l, f2_lt_f, sat_f2_th);
        let b_f2 = tp.beta(pred, vf2);
        let pf2_th = tp.eq_mp_rev(b_f2, q_f2_th);
        let step_all = { let _u44 = tp.disch(l, ih_tm, pf2_th); tp.forall_intro(l, 5, nat, _u44) };
        let all_q = tp.mp(l, si_p, step_all);
        let p_f2_final = tp.forall_elim(l, all_q, vf2);
        let q_f2_done = tp.eq_mp(b_f2, p_f2_final);
        let all_lt = tp.forall_intro(l, 5, nat, q_f2_done);
        let done = tp.eq_mp_rev(u_lt, all_lt);
        let _ = tp.disch(l, hyp, done);
        admit_tp(core, &tp, "cf_safe_lt_from_ind")?
    };

    // `safe_at_halt_nonaccept`, `safe_lt_halt_nonaccept`, `safe_halt_nonaccept`
    let safe_at_halt_nonaccept = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let bv = ty_bv64(&mut a);
        let byte = ty_byte(&mut a);
        let prog = ty_prog(&mut a);
        let res = ty_vmres(&mut a);
        let st_ty = ty_vm_state(&mut a);
        let sr_ty = ty_step_res(&mut a);
        let inn_ty = ty_pair(&mut a, res, st_ty);
        let inv_ty = ty_cf_inv(&mut a);
        let regs_ty = a.ty_fun(nat, bv);
        let mem_ty = a.ty_fun(nat, byte);

        let vp = a.mk_fvar(0, prog);
        let vf = a.mk_fvar(1, nat);
        let vpc = a.mk_fvar(2, nat);
        let vinv = a.mk_fvar(3, inv_ty);
        let vg = a.mk_fvar(4, b);
        let vr = a.mk_fvar(5, res);
        let vregs = a.mk_fvar(6, regs_ty);
        let vmem = a.mk_fvar(7, mem_ty);
        let vro = a.mk_fvar(8, nat);
        let vm = a.mk_fvar(9, nat);
        let nz = mk_nat_zero(&mut a);

        let st = mk_vm_state(&mut a, vregs, vpc, vmem, vro);
        let inv_a = mk_app3(&mut a, vinv, vregs, vmem, vro);
        let step_eq = { let _u45 = mk_vm_step_spec(&mut a, vp, st); let _u46 = mk_step_halt(&mut a, vr); a.mk_eq_typed(sr_ty, _u45, _u46) };
        let h_step = { let _u47 = mk_c_imp(&mut a, inv_a, step_eq); mk_forall_many(&mut a, &[(6, regs_ty), (7, mem_ty), (8, nat)], _u47) };
        let acc = a.mk_const0(C_VM_ACCEPT);
        let h_neq = { let _u48 = a.mk_eq_typed(res, vr, acc); mk_c_not(&mut a, _u48) };
        let goal_sat = mk_cf_safe_at(&mut a, vp, vf, vpc, vinv, vg);

        let mut tp = TheoryProof::new(&mut a);
        let nc = ref_core_thm(core, &mut tp, nat_cases)?;
        let saz = ref_core_thm(core, &mut tp, safe_at_zero)?;
        let u_at = ref_core_thm(core, &mut tp, safe_at_unf)?;
        let exs = ref_core_thm(core, &mut tp, chkvm.vm_exec_suc)?;
        let shf = ref_core_thm(core, &mut tp, step_halt_fst)?;
        let shr = ref_core_thm(core, &mut tp, step_halt_res)?;
        let fst_c = tp.arena_mut().mk_const(C_FST, vec![b, inn_ty]);
        let snd_c = tp.arena_mut().mk_const(C_SND, vec![b, inn_ty]);
        let fst_r = tp.arena_mut().mk_const(C_FST, vec![res, st_ty]);
        let cond_c = tp.arena_mut().mk_const(C_COND, vec![res]);
        let ex_c = tp.arena_mut().mk_const0(C_VM_EXEC_N);
        let sat_c = tp.arena_mut().mk_const0(C_CF_SAFE_AT);

        let a_step = tp.assume(h_step);
        let a_neq = tp.assume(h_neq);

        // Case `f = 0`
        let f_eq_0 = tp.arena_mut().mk_eq_typed(nat, vf, nz);
        let br0 = {
            let a_f0 = tp.assume(f_eq_0);
            let f0_s = tp.sym(a_f0);
            let rp = tp.refl(vp);
            let rpc = tp.refl(vpc);
            let ri = tp.refl(vinv);
            let rg = tp.refl(vg);
            let rw = tp.app_many_eq(sat_c, &[rp, f0_s, rpc, ri, rg]);
            let th = tp.eq_mp(rw, saz);
            tp.disch(l, f_eq_0, th)
        };
        // Case `f = SUC m`
        let sm = mk_nat_suc(tp.arena_mut(), vm);
        let f_eq_sm = tp.arena_mut().mk_eq_typed(nat, vf, sm);
        let brs = {
            let a_fsm = tp.assume(f_eq_sm);
            let ex_vf = mk_vm_exec_n(tp.arena_mut(), vp, vf, st);
            let eq_acc = tp.arena_mut().mk_eq_typed(res, ex_vf, acc);
            let a_inv = tp.assume(inv_a);
            let a_acc = tp.assume(eq_acc);

            let rp = tp.refl(vp);
            let rst = tp.refl(st);
            let e0 = tp.app_many_eq(ex_c, &[rp, a_fsm, rst]);
            let e1 = tp.inst_term(exs, vec![(0, prog, vp), (1, nat, vm), (2, st_ty, st)]);
            let st_eq_h = { let _u49 = tp.forall_elim_many(l, a_step, &[vregs, vmem, vro]); tp.mp(l, _u49, a_inv) };
            let f_eq = { let _u50 = tp.app_eq(fst_c, st_eq_h); let _u51 = tp.inst_term(shf, vec![(0, res, vr)]); tp.trans(_u50, _u51) };
            let s_eq = tp.app_eq(snd_c, st_eq_h);
            let hr_eq = { let _u52 = tp.app_eq(fst_r, s_eq); let _u53 = tp.inst_term(shr, vec![(0, res, vr)]); tp.trans(_u52, _u53) };
            let (_, _, exs_rhs) = dest_eq_res(&tp, e1.concl, "exs_rhs")?;
            let (cp1, _) = dest_app_res(&tp, exs_rhs, "exs else")?;
            let (_, then_tm) = dest_app_res(&tp, cp1, "exs then")?;
            let r_then = tp.refl(then_tm);
            let e2 = tp.app_many_eq(cond_c, &[f_eq, r_then, hr_eq]);
            let e3 = tp.cond_false_step(l, res, then_tm, vr);
            let ex_eq_r = tp.trans_chain(&[e0, e1, e2, e3]);
            let r_eq_acc = { let _u54 = tp.sym(ex_eq_r); tp.trans(_u54, a_acc) };
            let fls = tp.not_elim(l, a_neq, r_eq_acc);
            let g_th = tp.false_elim(l, fls, vg);
            let imp = tp.disch_many(l, &[inv_a, eq_acc], g_th);
            let all = tp.forall_intro_many(l, &[(6, regs_ty), (7, mem_ty), (8, nat)], imp);
            let sat_done = tp.eq_mp_rev(u_at, all);
            { let _u55 = tp.disch(l, f_eq_sm, sat_done); tp.forall_intro(l, 9, nat, _u55) }
        };
        let nc_i = tp.inst_term(nc, vec![(0, nat, vf), (1, b, goal_sat)]);
        let done = tp.mp_many(l, nc_i, &[br0, brs]);
        let _ = tp.disch_many(l, &[h_step, h_neq], done);
        admit_tp(core, &tp, "cf_safe_at_halt_nonaccept")?
    };

    let safe_lt_halt_nonaccept = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let bv = ty_bv64(&mut a);
        let byte = ty_byte(&mut a);
        let prog = ty_prog(&mut a);
        let res = ty_vmres(&mut a);
        let sr_ty = ty_step_res(&mut a);
        let inv_ty = ty_cf_inv(&mut a);
        let regs_ty = a.ty_fun(nat, bv);
        let mem_ty = a.ty_fun(nat, byte);
        let vp = a.mk_fvar(0, prog);
        let vf = a.mk_fvar(1, nat);
        let vpc = a.mk_fvar(2, nat);
        let vinv = a.mk_fvar(3, inv_ty);
        let _vg = a.mk_fvar(4, b);
        let vr = a.mk_fvar(5, res);
        let vf2 = a.mk_fvar(6, nat);
        let vregs = a.mk_fvar(7, regs_ty);
        let vmem = a.mk_fvar(8, mem_ty);
        let vro = a.mk_fvar(9, nat);
        let st = mk_vm_state(&mut a, vregs, vpc, vmem, vro);
        let inv_a = mk_app3(&mut a, vinv, vregs, vmem, vro);
        let h_step = { let _u56 = { let _u708 = { let _u936 = mk_vm_step_spec(&mut a, vp, st); let _u937 = mk_step_halt(&mut a, vr); a.mk_eq_typed(sr_ty, _u936, _u937) }; mk_c_imp(&mut a, inv_a, _u708) }; mk_forall_many(&mut a, &[(7, regs_ty), (8, mem_ty), (9, nat)], _u56) };
        let h_neq = { let _u57 = { let _u709 = a.mk_const0(C_VM_ACCEPT); a.mk_eq_typed(res, vr, _u709) }; mk_c_not(&mut a, _u57) };
        let lt = mk_nat_lt(&mut a, vf2, vf);
        let mut tp = TheoryProof::new(&mut a);
        let u_lt = ref_core_thm(core, &mut tp, safe_lt_unf)?;
        let sah = ref_core_thm(core, &mut tp, safe_at_halt_nonaccept)?;
        let a_step = tp.assume(h_step);
        let a_neq = tp.assume(h_neq);
        let sat = { let _u58 = tp.inst_term(sah, vec![(1, nat, vf2)]); tp.mp_many(l, _u58, &[a_step, a_neq]) };
        let done = { let _u59 = { let _u710 = tp.disch(l, lt, sat); tp.forall_intro(l, 6, nat, _u710) }; tp.eq_mp_rev(u_lt, _u59) };
        let _ = tp.disch_many(l, &[h_step, h_neq], done);
        admit_tp(core, &tp, "cf_safe_lt_halt_nonaccept")?
    };

    let safe_halt_nonaccept = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let bv = ty_bv64(&mut a);
        let byte = ty_byte(&mut a);
        let prog = ty_prog(&mut a);
        let res = ty_vmres(&mut a);
        let sr_ty = ty_step_res(&mut a);
        let inv_ty = ty_cf_inv(&mut a);
        let regs_ty = a.ty_fun(nat, bv);
        let mem_ty = a.ty_fun(nat, byte);
        let vp = a.mk_fvar(0, prog);
        let vpc = a.mk_fvar(1, nat);
        let vinv = a.mk_fvar(2, inv_ty);
        let vg = a.mk_fvar(3, b);
        let vr = a.mk_fvar(4, res);
        let vf = a.mk_fvar(5, nat);
        let vregs = a.mk_fvar(6, regs_ty);
        let vmem = a.mk_fvar(7, mem_ty);
        let vro = a.mk_fvar(8, nat);
        let st = mk_vm_state(&mut a, vregs, vpc, vmem, vro);
        let inv_a = mk_app3(&mut a, vinv, vregs, vmem, vro);
        let h_step = { let _u60 = { let _u711 = { let _u938 = mk_vm_step_spec(&mut a, vp, st); let _u939 = mk_step_halt(&mut a, vr); a.mk_eq_typed(sr_ty, _u938, _u939) }; mk_c_imp(&mut a, inv_a, _u711) }; mk_forall_many(&mut a, &[(6, regs_ty), (7, mem_ty), (8, nat)], _u60) };
        let h_neq = { let _u61 = { let _u712 = a.mk_const0(C_VM_ACCEPT); a.mk_eq_typed(res, vr, _u712) }; mk_c_not(&mut a, _u61) };
        let mut tp = TheoryProof::new(&mut a);
        let u_s = ref_core_thm(core, &mut tp, safe_unf)?;
        let sah = ref_core_thm(core, &mut tp, safe_at_halt_nonaccept)?;
        let a_step = tp.assume(h_step);
        let a_neq = tp.assume(h_neq);
        let sah_i = tp.inst_term(
            sah,
            vec![
                (0, prog, vp),
                (1, nat, vf),
                (2, nat, vpc),
                (3, inv_ty, vinv),
                (4, b, vg),
                (5, res, vr),
            ],
        );
        let sat = tp.mp_many(l, sah_i, &[a_step, a_neq]);
        let done = { let _u62 = tp.forall_intro(l, 5, nat, sat); tp.eq_mp_rev(u_s, _u62) };
        let _ = tp.disch_many(l, &[h_step, h_neq], done);
        admit_tp(core, &tp, "cf_safe_halt_nonaccept")?
    };

    // `safe_at_step_cont`, `safe_lt_step_cont`, `safe_step_cont`
    let safe_at_step_cont = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let bv = ty_bv64(&mut a);
        let byte = ty_byte(&mut a);
        let prog = ty_prog(&mut a);
        let res = ty_vmres(&mut a);
        let st_ty = ty_vm_state(&mut a);
        let sr_ty = ty_step_res(&mut a);
        let inn_ty = ty_pair(&mut a, res, st_ty);
        let inv_ty = ty_cf_inv(&mut a);
        let r_upd_ty = ty_cf_reg_upd(&mut a);
        let m_upd_ty = ty_cf_mem_upd(&mut a);
        let regs_ty = a.ty_fun(nat, bv);
        let mem_ty = a.ty_fun(nat, byte);

        let vp = a.mk_fvar(0, prog);
        let vf = a.mk_fvar(1, nat);
        let vpc = a.mk_fvar(2, nat);
        let vpc2 = a.mk_fvar(3, nat);
        let vinv = a.mk_fvar(4, inv_ty);
        let vinv2 = a.mk_fvar(5, inv_ty);
        let vg = a.mk_fvar(6, b);
        let vnr = a.mk_fvar(7, r_upd_ty);
        let vnm = a.mk_fvar(8, m_upd_ty);
        let vregs = a.mk_fvar(9, regs_ty);
        let vmem = a.mk_fvar(10, mem_ty);
        let vro = a.mk_fvar(11, nat);
        let vm = a.mk_fvar(12, nat);
        let nz = mk_nat_zero(&mut a);

        let inv_a = mk_app3(&mut a, vinv, vregs, vmem, vro);
        let nr_a = mk_app3(&mut a, vnr, vregs, vmem, vro);
        let nm_a = mk_app3(&mut a, vnm, vregs, vmem, vro);
        let st = mk_vm_state(&mut a, vregs, vpc, vmem, vro);
        let st2 = mk_vm_state(&mut a, nr_a, vpc2, nm_a, vro);
        let h_step = { let _u63 = { let _u713 = { let _u940 = mk_vm_step_spec(&mut a, vp, st); let _u941 = mk_step_cont(&mut a, st2); a.mk_eq_typed(sr_ty, _u940, _u941) }; mk_c_imp(&mut a, inv_a, _u713) }; mk_forall_many(&mut a, &[(9, regs_ty), (10, mem_ty), (11, nat)], _u63) };
        let h_post = { let _u64 = { let _u714 = mk_app3(&mut a, vinv2, nr_a, nm_a, vro); mk_c_imp(&mut a, inv_a, _u714) }; mk_forall_many(&mut a, &[(9, regs_ty), (10, mem_ty), (11, nat)], _u64) };
        let h_next = mk_cf_safe_lt(&mut a, vp, vf, vpc2, vinv2, vg);
        let goal_sat = mk_cf_safe_at(&mut a, vp, vf, vpc, vinv, vg);
        let acc = a.mk_const0(C_VM_ACCEPT);

        let mut tp = TheoryProof::new(&mut a);
        let nc = ref_core_thm(core, &mut tp, nat_cases)?;
        let saz = ref_core_thm(core, &mut tp, safe_at_zero)?;
        let u_at = ref_core_thm(core, &mut tp, safe_at_unf)?;
        let u_lt = ref_core_thm(core, &mut tp, safe_lt_unf)?;
        let exs = ref_core_thm(core, &mut tp, chkvm.vm_exec_suc)?;
        let scf = ref_core_thm(core, &mut tp, step_cont_fst)?;
        let scs = ref_core_thm(core, &mut tp, step_cont_st)?;
        let lt_suc = ref_core_thm(core, &mut tp, nat_lt_suc_self)?;
        let fst_c = tp.arena_mut().mk_const(C_FST, vec![b, inn_ty]);
        let snd_c = tp.arena_mut().mk_const(C_SND, vec![b, inn_ty]);
        let snd_s = tp.arena_mut().mk_const(C_SND, vec![res, st_ty]);
        let cond_c = tp.arena_mut().mk_const(C_COND, vec![res]);
        let ex_c = tp.arena_mut().mk_const0(C_VM_EXEC_N);
        let sat_c = tp.arena_mut().mk_const0(C_CF_SAFE_AT);
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);

        let a_step = tp.assume(h_step);
        let a_post = tp.assume(h_post);
        let a_next = tp.assume(h_next);

        let u_at_cur = tp.inst_term(u_at, vec![(3, inv_ty, vinv), (4, b, vg)]);
        let u_lt_nxt = tp.inst_term(u_lt, vec![(2, nat, vpc2), (3, inv_ty, vinv2), (4, b, vg)]);
        let next_all = tp.eq_mp(u_lt_nxt, a_next);

        let f_eq_0 = tp.arena_mut().mk_eq_typed(nat, vf, nz);
        let br0 = {
            let a_f0 = tp.assume(f_eq_0);
            let saz_i = tp.inst_term(saz, vec![(3, inv_ty, vinv), (4, b, vg)]);
            let rw = { let _u65 = &[tp.refl(vp), tp.sym(a_f0), tp.refl(vpc), tp.refl(vinv), tp.refl(vg)]; tp.app_many_eq(sat_c, _u65) };
            { let _u66 = tp.eq_mp(rw, saz_i); tp.disch(l, f_eq_0, _u66) }
        };

        let sm = mk_nat_suc(tp.arena_mut(), vm);
        let f_eq_sm = tp.arena_mut().mk_eq_typed(nat, vf, sm);
        let brs = {
            let a_fsm = tp.assume(f_eq_sm);
            let m_lt_sm = tp.inst_term(lt_suc, vec![(0, nat, vm)]);
            let m_lt_f = { let _u67 = { let _u715 = tp.refl(vm); let _u716 = tp.sym(a_fsm); tp.app2_eq(lt_c, _u715, _u716) }; tp.eq_mp(_u67, m_lt_sm) };
            let sat_m_nxt = { let _u68 = tp.forall_elim(l, next_all, vm); tp.mp(l, _u68, m_lt_f) };
            let u_at_m = tp.inst_term(
                u_at,
                vec![(1, nat, vm), (2, nat, vpc2), (3, inv_ty, vinv2), (4, b, vg)],
            );
            let m_all = tp.eq_mp(u_at_m, sat_m_nxt);

            let ex_vf = mk_vm_exec_n(tp.arena_mut(), vp, vf, st);
            let eq_acc = tp.arena_mut().mk_eq_typed(res, ex_vf, acc);
            let a_inv = tp.assume(inv_a);
            let a_acc = tp.assume(eq_acc);

            let e0 = { let _u69 = &[tp.refl(vp), a_fsm, tp.refl(st)]; tp.app_many_eq(ex_c, _u69) };
            let e1 = tp.inst_term(exs, vec![(0, prog, vp), (1, nat, vm), (2, st_ty, st)]);
            let st_eq_c = { let _u70 = tp.forall_elim_many(l, a_step, &[vregs, vmem, vro]); tp.mp(l, _u70, a_inv) };
            let f_eq = { let _u71 = tp.app_eq(fst_c, st_eq_c); let _u72 = tp.inst_term(scf, vec![(0, st_ty, st2)]); tp.trans(_u71, _u72) };
            let s_eq = tp.app_eq(snd_c, st_eq_c);
            let st2_eq = { let _u73 = tp.app_eq(snd_s, s_eq); let _u74 = tp.inst_term(scs, vec![(0, st_ty, st2)]); tp.trans(_u73, _u74) };
            let ex_m_eq = { let _u75 = &[tp.refl(vp), tp.refl(vm), st2_eq]; tp.app_many_eq(ex_c, _u75) };
            let (_, _, exs_rhs) = dest_eq_res(&tp, e1.concl, "exs_rhs cont")?;
            let (_, else_tm) = dest_app_res(&tp, exs_rhs, "exs else cont")?;
            let e2 = { let _u76 = &[f_eq, ex_m_eq, tp.refl(else_tm)]; tp.app_many_eq(cond_c, _u76) };
            let ex_m_st2 = mk_vm_exec_n(tp.arena_mut(), vp, vm, st2);
            let e3 = tp.cond_true_step(l, res, ex_m_st2, else_tm);
            let ex_eq = tp.trans_chain(&[e0, e1, e2, e3]);
            let acc_m = { let _u77 = tp.sym(ex_eq); tp.trans(_u77, a_acc) };
            let inv2_th = { let _u78 = tp.forall_elim_many(l, a_post, &[vregs, vmem, vro]); tp.mp(l, _u78, a_inv) };
            let g_th = { let _u79 = tp.forall_elim_many(l, m_all, &[nr_a, nm_a, vro]); tp.mp_many(l, _u79, &[inv2_th, acc_m]) };
            let imp = tp.disch_many(l, &[inv_a, eq_acc], g_th);
            let all = tp.forall_intro_many(l, &[(9, regs_ty), (10, mem_ty), (11, nat)], imp);
            let sat_done = tp.eq_mp_rev(u_at_cur, all);
            { let _u80 = tp.disch(l, f_eq_sm, sat_done); tp.forall_intro(l, 12, nat, _u80) }
        };
        let nc_i = tp.inst_term(nc, vec![(0, nat, vf), (1, b, goal_sat)]);
        let done = tp.mp_many(l, nc_i, &[br0, brs]);
        let _ = tp.disch_many(l, &[h_step, h_post, h_next], done);
        admit_tp(core, &tp, "cf_safe_at_step_cont")?
    };

    let safe_lt_step_cont = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let bv = ty_bv64(&mut a);
        let byte = ty_byte(&mut a);
        let prog = ty_prog(&mut a);
        let sr_ty = ty_step_res(&mut a);
        let inv_ty = ty_cf_inv(&mut a);
        let r_upd_ty = ty_cf_reg_upd(&mut a);
        let m_upd_ty = ty_cf_mem_upd(&mut a);
        let regs_ty = a.ty_fun(nat, bv);
        let mem_ty = a.ty_fun(nat, byte);
        let vp = a.mk_fvar(0, prog);
        let vf = a.mk_fvar(1, nat);
        let vpc = a.mk_fvar(2, nat);
        let vpc2 = a.mk_fvar(3, nat);
        let vinv = a.mk_fvar(4, inv_ty);
        let vinv2 = a.mk_fvar(5, inv_ty);
        let vg = a.mk_fvar(6, b);
        let vnr = a.mk_fvar(7, r_upd_ty);
        let vnm = a.mk_fvar(8, m_upd_ty);
        let vf2 = a.mk_fvar(9, nat);
        let vregs = a.mk_fvar(10, regs_ty);
        let vmem = a.mk_fvar(11, mem_ty);
        let vro = a.mk_fvar(12, nat);

        let inv_a = mk_app3(&mut a, vinv, vregs, vmem, vro);
        let nr_a = mk_app3(&mut a, vnr, vregs, vmem, vro);
        let nm_a = mk_app3(&mut a, vnm, vregs, vmem, vro);
        let st = mk_vm_state(&mut a, vregs, vpc, vmem, vro);
        let st2 = mk_vm_state(&mut a, nr_a, vpc2, nm_a, vro);
        let h_step = { let _u81 = { let _u717 = { let _u942 = mk_vm_step_spec(&mut a, vp, st); let _u943 = mk_step_cont(&mut a, st2); a.mk_eq_typed(sr_ty, _u942, _u943) }; mk_c_imp(&mut a, inv_a, _u717) }; mk_forall_many(&mut a, &[(10, regs_ty), (11, mem_ty), (12, nat)], _u81) };
        let h_post = { let _u82 = { let _u718 = mk_app3(&mut a, vinv2, nr_a, nm_a, vro); mk_c_imp(&mut a, inv_a, _u718) }; mk_forall_many(&mut a, &[(10, regs_ty), (11, mem_ty), (12, nat)], _u82) };
        let h_next = mk_cf_safe_lt(&mut a, vp, vf, vpc2, vinv2, vg);
        let lt = mk_nat_lt(&mut a, vf2, vf);

        let mut tp = TheoryProof::new(&mut a);
        let u_lt = ref_core_thm(core, &mut tp, safe_lt_unf)?;
        let u_lt_cur = tp.inst_term(u_lt, vec![(3, inv_ty, vinv), (4, b, vg)]);
        let mono = ref_core_thm(core, &mut tp, safe_lt_mono_lt)?;
        let sasc = ref_core_thm(core, &mut tp, safe_at_step_cont)?;
        let a_step = tp.assume(h_step);
        let a_post = tp.assume(h_post);
        let a_next = tp.assume(h_next);
        let a_lt = tp.assume(lt);
        let mono_i = tp.inst_term(
            mono,
            vec![(2, nat, vpc2), (3, inv_ty, vinv2), (4, b, vg), (5, nat, vf2)],
        );
        let next_f2 = tp.mp_many(l, mono_i, &[a_lt, a_next]);
        let sat_f2 = { let _u83 = tp.inst_term(sasc, vec![(1, nat, vf2)]); tp.mp_many(l, _u83, &[a_step, a_post, next_f2]) };
        let done = { let _u84 = { let _u719 = tp.disch(l, lt, sat_f2); tp.forall_intro(l, 9, nat, _u719) }; tp.eq_mp_rev(u_lt_cur, _u84) };
        let _ = tp.disch_many(l, &[h_step, h_post, h_next], done);
        admit_tp(core, &tp, "cf_safe_lt_step_cont")?
    };

    let safe_step_cont = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let bv = ty_bv64(&mut a);
        let byte = ty_byte(&mut a);
        let prog = ty_prog(&mut a);
        let sr_ty = ty_step_res(&mut a);
        let inv_ty = ty_cf_inv(&mut a);
        let r_upd_ty = ty_cf_reg_upd(&mut a);
        let m_upd_ty = ty_cf_mem_upd(&mut a);
        let regs_ty = a.ty_fun(nat, bv);
        let mem_ty = a.ty_fun(nat, byte);
        let vp = a.mk_fvar(0, prog);
        let vpc = a.mk_fvar(1, nat);
        let vpc2 = a.mk_fvar(2, nat);
        let vinv = a.mk_fvar(3, inv_ty);
        let vinv2 = a.mk_fvar(4, inv_ty);
        let vg = a.mk_fvar(5, b);
        let vnr = a.mk_fvar(6, r_upd_ty);
        let vnm = a.mk_fvar(7, m_upd_ty);
        let vf = a.mk_fvar(8, nat);
        let vregs = a.mk_fvar(9, regs_ty);
        let vmem = a.mk_fvar(10, mem_ty);
        let vro = a.mk_fvar(11, nat);

        let inv_a = mk_app3(&mut a, vinv, vregs, vmem, vro);
        let nr_a = mk_app3(&mut a, vnr, vregs, vmem, vro);
        let nm_a = mk_app3(&mut a, vnm, vregs, vmem, vro);
        let st = mk_vm_state(&mut a, vregs, vpc, vmem, vro);
        let st2 = mk_vm_state(&mut a, nr_a, vpc2, nm_a, vro);
        let h_step = { let _u85 = { let _u720 = { let _u944 = mk_vm_step_spec(&mut a, vp, st); let _u945 = mk_step_cont(&mut a, st2); a.mk_eq_typed(sr_ty, _u944, _u945) }; mk_c_imp(&mut a, inv_a, _u720) }; mk_forall_many(&mut a, &[(9, regs_ty), (10, mem_ty), (11, nat)], _u85) };
        let h_post = { let _u86 = { let _u721 = mk_app3(&mut a, vinv2, nr_a, nm_a, vro); mk_c_imp(&mut a, inv_a, _u721) }; mk_forall_many(&mut a, &[(9, regs_ty), (10, mem_ty), (11, nat)], _u86) };
        let h_next = mk_cf_safe(&mut a, vp, vpc2, vinv2, vg);

        let mut tp = TheoryProof::new(&mut a);
        let u_s = ref_core_thm(core, &mut tp, safe_unf)?;
        let u_s_cur = tp.inst_term(u_s, vec![(2, inv_ty, vinv), (3, b, vg)]);
        let fls = ref_core_thm(core, &mut tp, safe_lt_from_safe)?;
        let sasc = ref_core_thm(core, &mut tp, safe_at_step_cont)?;
        let a_step = tp.assume(h_step);
        let a_post = tp.assume(h_post);
        let a_next = tp.assume(h_next);
        let fls_i = tp.inst_term(
            fls,
            vec![(1, nat, vf), (2, nat, vpc2), (3, inv_ty, vinv2), (4, b, vg)],
        );
        let slt_nxt = tp.mp(l, fls_i, a_next);
        let sasc_i = tp.inst_term(
            sasc,
            vec![
                (0, prog, vp),
                (1, nat, vf),
                (2, nat, vpc),
                (3, nat, vpc2),
                (4, inv_ty, vinv),
                (5, inv_ty, vinv2),
                (6, b, vg),
                (7, r_upd_ty, vnr),
                (8, m_upd_ty, vnm),
            ],
        );
        let sat = tp.mp_many(l, sasc_i, &[a_step, a_post, slt_nxt]);
        let done = { let _u87 = tp.forall_intro(l, 8, nat, sat); tp.eq_mp_rev(u_s_cur, _u87) };
        let _ = tp.disch_many(l, &[h_step, h_post, h_next], done);
        admit_tp(core, &tp, "cf_safe_step_cont")?
    };

    // `safe_at_step_guarded`, `safe_lt_step_guarded`, `safe_step_guarded`
    // Automatically discharges the `C_STEP_HALT C_VM_TRAP` branch when `~Guard`!
    let safe_at_step_guarded = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let bv = ty_bv64(&mut a);
        let byte = ty_byte(&mut a);
        let prog = ty_prog(&mut a);
        let sr_ty = ty_step_res(&mut a);
        let inv_ty = ty_cf_inv(&mut a);
        let r_upd_ty = ty_cf_reg_upd(&mut a);
        let m_upd_ty = ty_cf_mem_upd(&mut a);
        let regs_ty = a.ty_fun(nat, bv);
        let mem_ty = a.ty_fun(nat, byte);

        let vp = a.mk_fvar(0, prog);
        let vf = a.mk_fvar(1, nat);
        let vpc = a.mk_fvar(2, nat);
        let vpc2 = a.mk_fvar(3, nat);
        let vinv = a.mk_fvar(4, inv_ty);
        let vinv2 = a.mk_fvar(5, inv_ty);
        let vguard = a.mk_fvar(6, inv_ty);
        let vg = a.mk_fvar(7, b);
        let vnr = a.mk_fvar(8, r_upd_ty);
        let vnm = a.mk_fvar(9, m_upd_ty);
        let vregs = a.mk_fvar(10, regs_ty);
        let vmem = a.mk_fvar(11, mem_ty);
        let vro = a.mk_fvar(12, nat);

        let inv_a = mk_app3(&mut a, vinv, vregs, vmem, vro);
        let g_a = mk_app3(&mut a, vguard, vregs, vmem, vro);
        let nr_a = mk_app3(&mut a, vnr, vregs, vmem, vro);
        let nm_a = mk_app3(&mut a, vnm, vregs, vmem, vro);
        let st = mk_vm_state(&mut a, vregs, vpc, vmem, vro);
        let st2 = mk_vm_state(&mut a, nr_a, vpc2, nm_a, vro);
        let trap_h = { let _u88 = a.mk_const0(C_VM_TRAP); mk_step_halt(&mut a, _u88) };
        let step_rhs = { let _u89 = mk_step_cont(&mut a, st2); mk_c_cond(&mut a, sr_ty, g_a, _u89, trap_h) };

        let h_step = { let _u90 = { let _u722 = { let _u946 = mk_vm_step_spec(&mut a, vp, st); a.mk_eq_typed(sr_ty, _u946, step_rhs) }; mk_c_imp(&mut a, inv_a, _u722) }; mk_forall_many(&mut a, &[(10, regs_ty), (11, mem_ty), (12, nat)], _u90) };
        let h_post = { let _u91 = { let _u723 = { let _u947 = mk_app3(&mut a, vinv2, nr_a, nm_a, vro); mk_c_imp(&mut a, g_a, _u947) }; mk_c_imp(&mut a, inv_a, _u723) }; mk_forall_many(&mut a, &[(10, regs_ty), (11, mem_ty), (12, nat)], _u91) };
        let h_next = mk_cf_safe_lt(&mut a, vp, vf, vpc2, vinv2, vg);

        let mut tp = TheoryProof::new(&mut a);
        let sc = ref_core_thm(core, &mut tp, safe_at_cases)?;
        let sasc = ref_core_thm(core, &mut tp, safe_at_step_cont)?;
        let sah = ref_core_thm(core, &mut tp, safe_at_halt_nonaccept)?;
        let trap_ne = ref_core_thm(core, &mut tp, chkvm.vm_trap_neq_accept)?;
        let a_step = tp.assume(h_step);
        let a_post = tp.assume(h_post);
        let a_next = tp.assume(h_next);

        let ng_a = mk_c_not(tp.arena_mut(), g_a);
        let inv_t = { let _u92 = mk_c_and(tp.arena_mut(), inv_a, g_a); mk_lam_many(tp.arena_mut(), &[(10, regs_ty), (11, mem_ty), (12, nat)], _u92) };
        let inv_f = { let _u93 = mk_c_and(tp.arena_mut(), inv_a, ng_a); mk_lam_many(tp.arena_mut(), &[(10, regs_ty), (11, mem_ty), (12, nat)], _u93) };
        let bt = tp.beta_n(inv_t, &[vregs, vmem, vro]);
        let bf = tp.beta_n(inv_f, &[vregs, vmem, vro]);

        // Guard true branch -> `safe_at_step_cont`
        let sat_t = {
            let it_a = mk_app3(tp.arena_mut(), inv_t, vregs, vmem, vro);
            let a_it = tp.assume(it_a);
            let cj = tp.eq_mp(bt, a_it);
            let a_i = tp.conj_l(l, cj);
            let a_g = tp.conj_r(l, cj);
            let st_eq0 = { let _u94 = tp.forall_elim_many(l, a_step, &[vregs, vmem, vro]); tp.mp(l, _u94, a_i) };
            let ct = { let _u95 = mk_step_cont(tp.arena_mut(), st2); cond_if_true(&mut tp, l, sr_ty, g_a, _u95, trap_h, a_g) };
            let st_eq = tp.trans(st_eq0, ct);
            let hs = { let _u96 = tp.disch(l, it_a, st_eq); tp.forall_intro_many(l, &[(10, regs_ty), (11, mem_ty), (12, nat)], _u96) };
            let post_th = { let _u97 = tp.forall_elim_many(l, a_post, &[vregs, vmem, vro]); tp.mp_many(l, _u97, &[a_i, a_g]) };
            let hp = { let _u98 = tp.disch(l, it_a, post_th); tp.forall_intro_many(l, &[(10, regs_ty), (11, mem_ty), (12, nat)], _u98) };
            let sasc_i = tp.inst_term(
                sasc,
                vec![
                    (0, prog, vp),
                    (1, nat, vf),
                    (2, nat, vpc),
                    (3, nat, vpc2),
                    (4, inv_ty, inv_t),
                    (5, inv_ty, vinv2),
                    (6, b, vg),
                    (7, r_upd_ty, vnr),
                    (8, m_upd_ty, vnm),
                ],
            );
            tp.mp_many(l, sasc_i, &[hs, hp, a_next])
        };
        // Guard false branch -> `safe_at_halt_nonaccept` with `C_VM_TRAP`
        let sat_f = {
            let if_a = mk_app3(tp.arena_mut(), inv_f, vregs, vmem, vro);
            let a_if = tp.assume(if_a);
            let cj = tp.eq_mp(bf, a_if);
            let a_i = tp.conj_l(l, cj);
            let a_ng = tp.conj_r(l, cj);
            let st_eq0 = { let _u99 = tp.forall_elim_many(l, a_step, &[vregs, vmem, vro]); tp.mp(l, _u99, a_i) };
            let cf = { let _u100 = mk_step_cont(tp.arena_mut(), st2); cond_if_false(&mut tp, l, sr_ty, g_a, _u100, trap_h, a_ng) };
            let st_eq = tp.trans(st_eq0, cf);
            let hs = { let _u101 = tp.disch(l, if_a, st_eq); tp.forall_intro_many(l, &[(10, regs_ty), (11, mem_ty), (12, nat)], _u101) };
            let trap_v = tp.arena_mut().mk_const0(C_VM_TRAP);
            let sah_i = { let _u102 = vec![
                    (0, prog, vp),
                    (1, nat, vf),
                    (2, nat, vpc),
                    (3, inv_ty, inv_f),
                    (4, b, vg),
                    (5, ty_vmres(tp.arena_mut()), trap_v),
                ]; tp.inst_term(sah, _u102) };
            tp.mp_many(l, sah_i, &[hs, trap_ne])
        };
        let sc_i = tp.inst_term(
            sc,
            vec![
                (0, prog, vp),
                (1, nat, vf),
                (2, nat, vpc),
                (3, inv_ty, vinv),
                (4, inv_ty, vguard),
                (5, b, vg),
            ],
        );
        let done = tp.mp_many(l, sc_i, &[sat_t, sat_f]);
        let _ = tp.disch_many(l, &[h_step, h_post, h_next], done);
        admit_tp(core, &tp, "cf_safe_at_step_guarded")?
    };

    let safe_lt_step_guarded = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let bv = ty_bv64(&mut a);
        let byte = ty_byte(&mut a);
        let prog = ty_prog(&mut a);
        let sr_ty = ty_step_res(&mut a);
        let inv_ty = ty_cf_inv(&mut a);
        let r_upd_ty = ty_cf_reg_upd(&mut a);
        let m_upd_ty = ty_cf_mem_upd(&mut a);
        let regs_ty = a.ty_fun(nat, bv);
        let mem_ty = a.ty_fun(nat, byte);
        let vp = a.mk_fvar(0, prog);
        let vf = a.mk_fvar(1, nat);
        let vpc = a.mk_fvar(2, nat);
        let vpc2 = a.mk_fvar(3, nat);
        let vinv = a.mk_fvar(4, inv_ty);
        let vinv2 = a.mk_fvar(5, inv_ty);
        let vguard = a.mk_fvar(6, inv_ty);
        let vg = a.mk_fvar(7, b);
        let vnr = a.mk_fvar(8, r_upd_ty);
        let vnm = a.mk_fvar(9, m_upd_ty);
        let vf2 = a.mk_fvar(10, nat);
        let vregs = a.mk_fvar(11, regs_ty);
        let vmem = a.mk_fvar(12, mem_ty);
        let vro = a.mk_fvar(13, nat);

        let inv_a = mk_app3(&mut a, vinv, vregs, vmem, vro);
        let g_a = mk_app3(&mut a, vguard, vregs, vmem, vro);
        let nr_a = mk_app3(&mut a, vnr, vregs, vmem, vro);
        let nm_a = mk_app3(&mut a, vnm, vregs, vmem, vro);
        let st = mk_vm_state(&mut a, vregs, vpc, vmem, vro);
        let st2 = mk_vm_state(&mut a, nr_a, vpc2, nm_a, vro);
        let trap_h = { let _u103 = a.mk_const0(C_VM_TRAP); mk_step_halt(&mut a, _u103) };
        let step_rhs = { let _u104 = mk_step_cont(&mut a, st2); mk_c_cond(&mut a, sr_ty, g_a, _u104, trap_h) };
        let h_step = { let _u105 = { let _u724 = { let _u948 = mk_vm_step_spec(&mut a, vp, st); a.mk_eq_typed(sr_ty, _u948, step_rhs) }; mk_c_imp(&mut a, inv_a, _u724) }; mk_forall_many(&mut a, &[(11, regs_ty), (12, mem_ty), (13, nat)], _u105) };
        let h_post = { let _u106 = { let _u725 = { let _u949 = mk_app3(&mut a, vinv2, nr_a, nm_a, vro); mk_c_imp(&mut a, g_a, _u949) }; mk_c_imp(&mut a, inv_a, _u725) }; mk_forall_many(&mut a, &[(11, regs_ty), (12, mem_ty), (13, nat)], _u106) };
        let h_next = mk_cf_safe_lt(&mut a, vp, vf, vpc2, vinv2, vg);
        let lt = mk_nat_lt(&mut a, vf2, vf);

        let mut tp = TheoryProof::new(&mut a);
        let u_lt = ref_core_thm(core, &mut tp, safe_lt_unf)?;
        let u_lt_cur = tp.inst_term(u_lt, vec![(3, inv_ty, vinv), (4, b, vg)]);
        let mono = ref_core_thm(core, &mut tp, safe_lt_mono_lt)?;
        let sasg = ref_core_thm(core, &mut tp, safe_at_step_guarded)?;
        let a_step = tp.assume(h_step);
        let a_post = tp.assume(h_post);
        let a_next = tp.assume(h_next);
        let a_lt = tp.assume(lt);
        let mono_i = tp.inst_term(
            mono,
            vec![(2, nat, vpc2), (3, inv_ty, vinv2), (4, b, vg), (5, nat, vf2)],
        );
        let next_f2 = tp.mp_many(l, mono_i, &[a_lt, a_next]);
        let sat_f2 = { let _u107 = tp.inst_term(sasg, vec![(1, nat, vf2)]); tp.mp_many(l, _u107, &[a_step, a_post, next_f2]) };
        let done = { let _u108 = { let _u726 = tp.disch(l, lt, sat_f2); tp.forall_intro(l, 10, nat, _u726) }; tp.eq_mp_rev(u_lt_cur, _u108) };
        let _ = tp.disch_many(l, &[h_step, h_post, h_next], done);
        admit_tp(core, &tp, "cf_safe_lt_step_guarded")?
    };

    let safe_step_guarded = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let bv = ty_bv64(&mut a);
        let byte = ty_byte(&mut a);
        let prog = ty_prog(&mut a);
        let sr_ty = ty_step_res(&mut a);
        let inv_ty = ty_cf_inv(&mut a);
        let r_upd_ty = ty_cf_reg_upd(&mut a);
        let m_upd_ty = ty_cf_mem_upd(&mut a);
        let regs_ty = a.ty_fun(nat, bv);
        let mem_ty = a.ty_fun(nat, byte);
        let vp = a.mk_fvar(0, prog);
        let vpc = a.mk_fvar(1, nat);
        let vpc2 = a.mk_fvar(2, nat);
        let vinv = a.mk_fvar(3, inv_ty);
        let vinv2 = a.mk_fvar(4, inv_ty);
        let vguard = a.mk_fvar(5, inv_ty);
        let vg = a.mk_fvar(6, b);
        let vnr = a.mk_fvar(7, r_upd_ty);
        let vnm = a.mk_fvar(8, m_upd_ty);
        let vf = a.mk_fvar(9, nat);
        let vregs = a.mk_fvar(10, regs_ty);
        let vmem = a.mk_fvar(11, mem_ty);
        let vro = a.mk_fvar(12, nat);

        let inv_a = mk_app3(&mut a, vinv, vregs, vmem, vro);
        let g_a = mk_app3(&mut a, vguard, vregs, vmem, vro);
        let nr_a = mk_app3(&mut a, vnr, vregs, vmem, vro);
        let nm_a = mk_app3(&mut a, vnm, vregs, vmem, vro);
        let st = mk_vm_state(&mut a, vregs, vpc, vmem, vro);
        let st2 = mk_vm_state(&mut a, nr_a, vpc2, nm_a, vro);
        let trap_h = { let _u109 = a.mk_const0(C_VM_TRAP); mk_step_halt(&mut a, _u109) };
        let step_rhs = { let _u110 = mk_step_cont(&mut a, st2); mk_c_cond(&mut a, sr_ty, g_a, _u110, trap_h) };
        let h_step = { let _u111 = { let _u727 = { let _u950 = mk_vm_step_spec(&mut a, vp, st); a.mk_eq_typed(sr_ty, _u950, step_rhs) }; mk_c_imp(&mut a, inv_a, _u727) }; mk_forall_many(&mut a, &[(10, regs_ty), (11, mem_ty), (12, nat)], _u111) };
        let h_post = { let _u112 = { let _u728 = { let _u951 = mk_app3(&mut a, vinv2, nr_a, nm_a, vro); mk_c_imp(&mut a, g_a, _u951) }; mk_c_imp(&mut a, inv_a, _u728) }; mk_forall_many(&mut a, &[(10, regs_ty), (11, mem_ty), (12, nat)], _u112) };
        let h_next = mk_cf_safe(&mut a, vp, vpc2, vinv2, vg);

        let mut tp = TheoryProof::new(&mut a);
        let u_s = ref_core_thm(core, &mut tp, safe_unf)?;
        let u_s_cur = tp.inst_term(u_s, vec![(2, inv_ty, vinv), (3, b, vg)]);
        let fls = ref_core_thm(core, &mut tp, safe_lt_from_safe)?;
        let sasg = ref_core_thm(core, &mut tp, safe_at_step_guarded)?;
        let a_step = tp.assume(h_step);
        let a_post = tp.assume(h_post);
        let a_next = tp.assume(h_next);
        let slt_nxt = { let _u113 = tp.inst_term(fls, vec![(1, nat, vf), (2, nat, vpc2), (3, inv_ty, vinv2), (4, b, vg)]); tp.mp(l, _u113, a_next) };
        let sasg_i = tp.inst_term(
            sasg,
            vec![
                (0, prog, vp),
                (1, nat, vf),
                (2, nat, vpc),
                (3, nat, vpc2),
                (4, inv_ty, vinv),
                (5, inv_ty, vinv2),
                (6, inv_ty, vguard),
                (7, b, vg),
                (8, r_upd_ty, vnr),
                (9, m_upd_ty, vnm),
            ],
        );
        let sat = tp.mp_many(l, sasg_i, &[a_step, a_post, slt_nxt]);
        let done = { let _u114 = tp.forall_intro(l, 9, nat, sat); tp.eq_mp_rev(u_s_cur, _u114) };
        let _ = tp.disch_many(l, &[h_step, h_post, h_next], done);
        admit_tp(core, &tp, "cf_safe_step_guarded")?
    };

    // `safe_at_step_jz`, `safe_lt_step_jz`, `safe_step_jz`
    let safe_at_step_jz = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let bv = ty_bv64(&mut a);
        let byte = ty_byte(&mut a);
        let prog = ty_prog(&mut a);
        let sr_ty = ty_step_res(&mut a);
        let inv_ty = ty_cf_inv(&mut a);
        let r_upd_ty = ty_cf_reg_upd(&mut a);
        let m_upd_ty = ty_cf_mem_upd(&mut a);
        let regs_ty = a.ty_fun(nat, bv);
        let mem_ty = a.ty_fun(nat, byte);

        let vp = a.mk_fvar(0, prog);
        let vf = a.mk_fvar(1, nat);
        let vpc = a.mk_fvar(2, nat);
        let vpct = a.mk_fvar(3, nat);
        let vpcf = a.mk_fvar(4, nat);
        let vinv = a.mk_fvar(5, inv_ty);
        let vcond = a.mk_fvar(6, inv_ty);
        let vinvt = a.mk_fvar(7, inv_ty);
        let vinvf = a.mk_fvar(8, inv_ty);
        let vg = a.mk_fvar(9, b);
        let vregs = a.mk_fvar(10, regs_ty);
        let vmem = a.mk_fvar(11, mem_ty);
        let vro = a.mk_fvar(12, nat);

        let inv_a = mk_app3(&mut a, vinv, vregs, vmem, vro);
        let cond_a = mk_app3(&mut a, vcond, vregs, vmem, vro);
        let ncond_a = mk_c_not(&mut a, cond_a);
        let st = mk_vm_state(&mut a, vregs, vpc, vmem, vro);
        let npc = mk_c_cond(&mut a, nat, cond_a, vpct, vpcf);
        let st_n = mk_vm_state(&mut a, vregs, npc, vmem, vro);

        let h_step = { let _u115 = { let _u729 = { let _u952 = mk_vm_step_spec(&mut a, vp, st); let _u953 = mk_step_cont(&mut a, st_n); a.mk_eq_typed(sr_ty, _u952, _u953) }; mk_c_imp(&mut a, inv_a, _u729) }; mk_forall_many(&mut a, &[(10, regs_ty), (11, mem_ty), (12, nat)], _u115) };
        let h_pt = { let _u116 = { let _u730 = { let _u954 = mk_app3(&mut a, vinvt, vregs, vmem, vro); mk_c_imp(&mut a, cond_a, _u954) }; mk_c_imp(&mut a, inv_a, _u730) }; mk_forall_many(&mut a, &[(10, regs_ty), (11, mem_ty), (12, nat)], _u116) };
        let h_pf = { let _u117 = { let _u731 = { let _u955 = mk_app3(&mut a, vinvf, vregs, vmem, vro); mk_c_imp(&mut a, ncond_a, _u955) }; mk_c_imp(&mut a, inv_a, _u731) }; mk_forall_many(&mut a, &[(10, regs_ty), (11, mem_ty), (12, nat)], _u117) };
        let h_st = mk_cf_safe_lt(&mut a, vp, vf, vpct, vinvt, vg);
        let h_sf = mk_cf_safe_lt(&mut a, vp, vf, vpcf, vinvf, vg);

        let mut tp = TheoryProof::new(&mut a);
        let sc = ref_core_thm(core, &mut tp, safe_at_cases)?;
        let sasc = ref_core_thm(core, &mut tp, safe_at_step_cont)?;
        let a_step = tp.assume(h_step);
        let a_pt = tp.assume(h_pt);
        let a_pf = tp.assume(h_pf);
        let a_st = tp.assume(h_st);
        let a_sf = tp.assume(h_sf);

        let id_r = mk_lam_many(tp.arena_mut(), &[(10, regs_ty), (11, mem_ty), (12, nat)], vregs);
        let id_m = mk_lam_many(tp.arena_mut(), &[(10, regs_ty), (11, mem_ty), (12, nat)], vmem);
        let br_r = tp.beta_n(id_r, &[vregs, vmem, vro]);
        let br_m = tp.beta_n(id_m, &[vregs, vmem, vro]);
        let mem_ro_ty = ty_pair(tp.arena_mut(), mem_ty, nat);
        let pc_rest_ty = ty_pair(tp.arena_mut(), nat, mem_ro_ty);
        let pair_mr = tp.arena_mut().mk_const(archive_theories::logic::C_PAIR, vec![mem_ty, nat]);
        let pair_pr = tp.arena_mut().mk_const(archive_theories::logic::C_PAIR, vec![nat, mem_ro_ty]);
        let pair_st = tp.arena_mut().mk_const(archive_theories::logic::C_PAIR, vec![regs_ty, pc_rest_ty]);
        let sc_c = tp.arena_mut().mk_const0(C_STEP_CONT);

        let inv_t = { let _u118 = mk_c_and(tp.arena_mut(), inv_a, cond_a); mk_lam_many(tp.arena_mut(), &[(10, regs_ty), (11, mem_ty), (12, nat)], _u118) };
        let inv_f = { let _u119 = mk_c_and(tp.arena_mut(), inv_a, ncond_a); mk_lam_many(tp.arena_mut(), &[(10, regs_ty), (11, mem_ty), (12, nat)], _u119) };
        let bt = tp.beta_n(inv_t, &[vregs, vmem, vro]);
        let bf = tp.beta_n(inv_f, &[vregs, vmem, vro]);

        let prove_branch = |tp: &mut TheoryProof<'_>,
                            is_true: bool,
                            inv_b: TermId,
                            beta_b: Step,
                            pc_dst: TermId,
                            inv_dst: TermId,
                            h_p: Step,
                            h_nxt: Step|
         -> Step {
            let ib_a = mk_app3(tp.arena_mut(), inv_b, vregs, vmem, vro);
            let a_ib = tp.assume(ib_a);
            let cj = tp.eq_mp(beta_b, a_ib);
            let a_i = tp.conj_l(l, cj);
            let a_c = tp.conj_r(l, cj);
            let st_eq0 = { let _u120 = tp.forall_elim_many(l, a_step, &[vregs, vmem, vro]); tp.mp(l, _u120, a_i) };
            let npc_eq = if is_true {
                cond_if_true(tp, l, nat, cond_a, vpct, vpcf, a_c)
            } else {
                cond_if_false(tp, l, nat, cond_a, vpct, vpcf, a_c)
            };
            let mr_eq = { let _u121 = tp.sym(br_m); let _u122 = tp.refl(vro); tp.app2_eq(pair_mr, _u121, _u122) };
            let pr_eq = tp.app2_eq(pair_pr, npc_eq, mr_eq);
            let s_eq = { let _u123 = tp.sym(br_r); tp.app2_eq(pair_st, _u123, pr_eq) };
            let st_eq = { let _u124 = tp.app_eq(sc_c, s_eq); tp.trans(st_eq0, _u124) };
            let hs = { let _u125 = tp.disch(l, ib_a, st_eq); tp.forall_intro_many(l, &[(10, regs_ty), (11, mem_ty), (12, nat)], _u125) };
            let post0 = { let _u126 = tp.forall_elim_many(l, h_p, &[vregs, vmem, vro]); tp.mp_many(l, _u126, &[a_i, a_c]) };
            let post_rw = { let _u127 = &[tp.sym(br_r), tp.sym(br_m), tp.refl(vro)]; tp.app_many_eq(inv_dst, _u127) };
            let post1 = tp.eq_mp(post_rw, post0);
            let hp = { let _u128 = tp.disch(l, ib_a, post1); tp.forall_intro_many(l, &[(10, regs_ty), (11, mem_ty), (12, nat)], _u128) };
            let sasc_i = tp.inst_term(
                sasc,
                vec![
                    (0, prog, vp),
                    (1, nat, vf),
                    (2, nat, vpc),
                    (3, nat, pc_dst),
                    (4, inv_ty, inv_b),
                    (5, inv_ty, inv_dst),
                    (6, b, vg),
                    (7, r_upd_ty, id_r),
                    (8, m_upd_ty, id_m),
                ],
            );
            tp.mp_many(l, sasc_i, &[hs, hp, h_nxt])
        };

        let sat_t = prove_branch(&mut tp, true, inv_t, bt, vpct, vinvt, a_pt, a_st);
        let sat_f = prove_branch(&mut tp, false, inv_f, bf, vpcf, vinvf, a_pf, a_sf);
        let sc_i = tp.inst_term(
            sc,
            vec![
                (0, prog, vp),
                (1, nat, vf),
                (2, nat, vpc),
                (3, inv_ty, vinv),
                (4, inv_ty, vcond),
                (5, b, vg),
            ],
        );
        let done = tp.mp_many(l, sc_i, &[sat_t, sat_f]);
        let _ = tp.disch_many(l, &[h_step, h_pt, h_pf, h_st, h_sf], done);
        admit_tp(core, &tp, "cf_safe_at_step_jz")?
    };

    let safe_lt_step_jz = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let bv = ty_bv64(&mut a);
        let byte = ty_byte(&mut a);
        let prog = ty_prog(&mut a);
        let sr_ty = ty_step_res(&mut a);
        let inv_ty = ty_cf_inv(&mut a);
        let regs_ty = a.ty_fun(nat, bv);
        let mem_ty = a.ty_fun(nat, byte);
        let vp = a.mk_fvar(0, prog);
        let vf = a.mk_fvar(1, nat);
        let vpc = a.mk_fvar(2, nat);
        let vpct = a.mk_fvar(3, nat);
        let vpcf = a.mk_fvar(4, nat);
        let vinv = a.mk_fvar(5, inv_ty);
        let vcond = a.mk_fvar(6, inv_ty);
        let vinvt = a.mk_fvar(7, inv_ty);
        let vinvf = a.mk_fvar(8, inv_ty);
        let vg = a.mk_fvar(9, b);
        let vf2 = a.mk_fvar(10, nat);
        let vregs = a.mk_fvar(11, regs_ty);
        let vmem = a.mk_fvar(12, mem_ty);
        let vro = a.mk_fvar(13, nat);

        let inv_a = mk_app3(&mut a, vinv, vregs, vmem, vro);
        let cond_a = mk_app3(&mut a, vcond, vregs, vmem, vro);
        let ncond_a = mk_c_not(&mut a, cond_a);
        let st = mk_vm_state(&mut a, vregs, vpc, vmem, vro);
        let st_n = { let _u129 = mk_c_cond(&mut a, nat, cond_a, vpct, vpcf); mk_vm_state(&mut a, vregs, _u129, vmem, vro) };
        let h_step = { let _u130 = { let _u732 = { let _u956 = mk_vm_step_spec(&mut a, vp, st); let _u957 = mk_step_cont(&mut a, st_n); a.mk_eq_typed(sr_ty, _u956, _u957) }; mk_c_imp(&mut a, inv_a, _u732) }; mk_forall_many(&mut a, &[(11, regs_ty), (12, mem_ty), (13, nat)], _u130) };
        let h_pt = { let _u131 = { let _u733 = { let _u958 = mk_app3(&mut a, vinvt, vregs, vmem, vro); mk_c_imp(&mut a, cond_a, _u958) }; mk_c_imp(&mut a, inv_a, _u733) }; mk_forall_many(&mut a, &[(11, regs_ty), (12, mem_ty), (13, nat)], _u131) };
        let h_pf = { let _u132 = { let _u734 = { let _u959 = mk_app3(&mut a, vinvf, vregs, vmem, vro); mk_c_imp(&mut a, ncond_a, _u959) }; mk_c_imp(&mut a, inv_a, _u734) }; mk_forall_many(&mut a, &[(11, regs_ty), (12, mem_ty), (13, nat)], _u132) };
        let h_st = mk_cf_safe_lt(&mut a, vp, vf, vpct, vinvt, vg);
        let h_sf = mk_cf_safe_lt(&mut a, vp, vf, vpcf, vinvf, vg);
        let lt = mk_nat_lt(&mut a, vf2, vf);

        let mut tp = TheoryProof::new(&mut a);
        let u_lt = ref_core_thm(core, &mut tp, safe_lt_unf)?;
        let u_lt_cur = tp.inst_term(u_lt, vec![(3, inv_ty, vinv), (4, b, vg)]);
        let mono = ref_core_thm(core, &mut tp, safe_lt_mono_lt)?;
        let sjz = ref_core_thm(core, &mut tp, safe_at_step_jz)?;
        let a_step = tp.assume(h_step);
        let a_pt = tp.assume(h_pt);
        let a_pf = tp.assume(h_pf);
        let a_st = tp.assume(h_st);
        let a_sf = tp.assume(h_sf);
        let a_lt = tp.assume(lt);
        let st_f2 = { let _u133 = tp.inst_term(mono, vec![(2, nat, vpct), (3, inv_ty, vinvt), (4, b, vg), (5, nat, vf2)]); tp.mp_many(l, _u133, &[a_lt, a_st]) };
        let sf_f2 = { let _u134 = tp.inst_term(mono, vec![(2, nat, vpcf), (3, inv_ty, vinvf), (4, b, vg), (5, nat, vf2)]); tp.mp_many(l, _u134, &[a_lt, a_sf]) };
        let sat = { let _u135 = tp.inst_term(sjz, vec![(1, nat, vf2)]); tp.mp_many(l, _u135, &[a_step, a_pt, a_pf, st_f2, sf_f2]) };
        let done = { let _u136 = { let _u735 = tp.disch(l, lt, sat); tp.forall_intro(l, 10, nat, _u735) }; tp.eq_mp_rev(u_lt_cur, _u136) };
        let _ = tp.disch_many(l, &[h_step, h_pt, h_pf, h_st, h_sf], done);
        admit_tp(core, &tp, "cf_safe_lt_step_jz")?
    };

    let safe_step_jz = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let bv = ty_bv64(&mut a);
        let byte = ty_byte(&mut a);
        let prog = ty_prog(&mut a);
        let sr_ty = ty_step_res(&mut a);
        let inv_ty = ty_cf_inv(&mut a);
        let regs_ty = a.ty_fun(nat, bv);
        let mem_ty = a.ty_fun(nat, byte);
        let vp = a.mk_fvar(0, prog);
        let vpc = a.mk_fvar(1, nat);
        let vpct = a.mk_fvar(2, nat);
        let vpcf = a.mk_fvar(3, nat);
        let vinv = a.mk_fvar(4, inv_ty);
        let vcond = a.mk_fvar(5, inv_ty);
        let vinvt = a.mk_fvar(6, inv_ty);
        let vinvf = a.mk_fvar(7, inv_ty);
        let vg = a.mk_fvar(8, b);
        let vf = a.mk_fvar(9, nat);
        let vregs = a.mk_fvar(10, regs_ty);
        let vmem = a.mk_fvar(11, mem_ty);
        let vro = a.mk_fvar(12, nat);

        let inv_a = mk_app3(&mut a, vinv, vregs, vmem, vro);
        let cond_a = mk_app3(&mut a, vcond, vregs, vmem, vro);
        let ncond_a = mk_c_not(&mut a, cond_a);
        let st = mk_vm_state(&mut a, vregs, vpc, vmem, vro);
        let st_n = { let _u137 = mk_c_cond(&mut a, nat, cond_a, vpct, vpcf); mk_vm_state(&mut a, vregs, _u137, vmem, vro) };
        let h_step = { let _u138 = { let _u736 = { let _u960 = mk_vm_step_spec(&mut a, vp, st); let _u961 = mk_step_cont(&mut a, st_n); a.mk_eq_typed(sr_ty, _u960, _u961) }; mk_c_imp(&mut a, inv_a, _u736) }; mk_forall_many(&mut a, &[(10, regs_ty), (11, mem_ty), (12, nat)], _u138) };
        let h_pt = { let _u139 = { let _u737 = { let _u962 = mk_app3(&mut a, vinvt, vregs, vmem, vro); mk_c_imp(&mut a, cond_a, _u962) }; mk_c_imp(&mut a, inv_a, _u737) }; mk_forall_many(&mut a, &[(10, regs_ty), (11, mem_ty), (12, nat)], _u139) };
        let h_pf = { let _u140 = { let _u738 = { let _u963 = mk_app3(&mut a, vinvf, vregs, vmem, vro); mk_c_imp(&mut a, ncond_a, _u963) }; mk_c_imp(&mut a, inv_a, _u738) }; mk_forall_many(&mut a, &[(10, regs_ty), (11, mem_ty), (12, nat)], _u140) };
        let h_st = mk_cf_safe(&mut a, vp, vpct, vinvt, vg);
        let h_sf = mk_cf_safe(&mut a, vp, vpcf, vinvf, vg);

        let mut tp = TheoryProof::new(&mut a);
        let u_s = ref_core_thm(core, &mut tp, safe_unf)?;
        let u_s_cur = tp.inst_term(u_s, vec![(2, inv_ty, vinv), (3, b, vg)]);
        let fls = ref_core_thm(core, &mut tp, safe_lt_from_safe)?;
        let sjz = ref_core_thm(core, &mut tp, safe_at_step_jz)?;
        let a_step = tp.assume(h_step);
        let a_pt = tp.assume(h_pt);
        let a_pf = tp.assume(h_pf);
        let a_st = tp.assume(h_st);
        let a_sf = tp.assume(h_sf);
        let slt_t = { let _u141 = tp.inst_term(fls, vec![(1, nat, vf), (2, nat, vpct), (3, inv_ty, vinvt), (4, b, vg)]); tp.mp(l, _u141, a_st) };
        let slt_f = { let _u142 = tp.inst_term(fls, vec![(1, nat, vf), (2, nat, vpcf), (3, inv_ty, vinvf), (4, b, vg)]); tp.mp(l, _u142, a_sf) };
        let sjz_i = tp.inst_term(
            sjz,
            vec![
                (0, prog, vp),
                (1, nat, vf),
                (2, nat, vpc),
                (3, nat, vpct),
                (4, nat, vpcf),
                (5, inv_ty, vinv),
                (6, inv_ty, vcond),
                (7, inv_ty, vinvt),
                (8, inv_ty, vinvf),
                (9, b, vg),
            ],
        );
        let sat = tp.mp_many(l, sjz_i, &[a_step, a_pt, a_pf, slt_t, slt_f]);
        let done = { let _u143 = tp.forall_intro(l, 9, nat, sat); tp.eq_mp_rev(u_s_cur, _u143) };
        let _ = tp.disch_many(l, &[h_step, h_pt, h_pf, h_st, h_sf], done);
        admit_tp(core, &tp, "cf_safe_step_jz")?
    };

    // ------------------------------------------------------------------------
    // Part C: Register, Bv64, and Memory Laws
    // ------------------------------------------------------------------------
    let reg_set_unf = admit_unfold_kernel_const(
        core,
        C_REG_SET,
        |a| {
            let nat = ty_nat(a);
            let bv = ty_bv64(a);
            vec![a.ty_fun(nat, bv), nat, bv, nat]
        },
        register_cf_vm_sigs,
        "cf_reg_set_unf",
    )?;
    let reg_set_eq = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let bv = ty_bv64(&mut a);
        let vr = a.mk_fvar(1, nat);
        let vv = a.mk_fvar(2, bv);
        let vregs = { let _u144 = a.ty_fun(nat, bv); a.mk_fvar(0, _u144) };
        let mut tp = TheoryProof::new(&mut a);
        let u = ref_core_thm(core, &mut tp, reg_set_unf)?;
        let ui = tp.inst_term(u, vec![(3, nat, vr)]);
        let eq_r = tp.arena_mut().mk_eq_typed(nat, vr, vr);
        let old = tp.arena_mut().mk_app(vregs, vr);
        let ct = { let _u145 = tp.refl(vr); cond_if_true(&mut tp, l, bv, eq_r, vv, old, _u145) };
        let _ = tp.trans(ui, ct);
        admit_tp(core, &tp, "cf_reg_set_eq")?
    };
    let reg_set_neq = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let bv = ty_bv64(&mut a);
        let vr = a.mk_fvar(1, nat);
        let vv = a.mk_fvar(2, bv);
        let vi = a.mk_fvar(3, nat);
        let vregs = { let _u146 = a.ty_fun(nat, bv); a.mk_fvar(0, _u146) };
        let eq_ir = a.mk_eq_typed(nat, vi, vr);
        let hyp = mk_c_not(&mut a, eq_ir);
        let mut tp = TheoryProof::new(&mut a);
        let u = ref_core_thm(core, &mut tp, reg_set_unf)?;
        let a_h = tp.assume(hyp);
        let old = tp.arena_mut().mk_app(vregs, vi);
        let cf = cond_if_false(&mut tp, l, bv, eq_ir, vv, old, a_h);
        let _ = { let _u147 = tp.trans(u, cf); tp.disch(l, hyp, _u147) };
        admit_tp(core, &tp, "cf_reg_set_neq")?
    };

    // Bv64 laws
    let is_bv64_unf = admit_unfold_kernel_const(
        core,
        C_IS_BV64,
        |a| vec![ty_nat(a)],
        register_cf_vm_sigs,
        "cf_is_bv64_unf",
    )?;
    let bv64_of_nat_unf = admit_unfold_kernel_const(
        core,
        C_BV64_OF_NAT,
        |a| vec![ty_nat(a)],
        register_cf_vm_sigs,
        "cf_bv64_of_nat_unf",
    )?;
    let bv64_rep_lt = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let bv = ty_bv64(&mut a);
        let vx = a.mk_fvar(0, bv);
        let mut tp = TheoryProof::new(&mut a);
        let rp = ref_core_thm(core, &mut tp, chkvm.bv64_bij.rep_prop)?;
        let u = ref_core_thm(core, &mut tp, is_bv64_unf)?;
        let rep_x = mk_nat_of_bv64(tp.arena_mut(), vx);
        let ui = tp.inst_term(u, vec![(0, nat, rep_x)]);
        let _ = tp.eq_mp(ui, rp);
        admit_tp(core, &tp, "cf_bv64_rep_lt")?
    };
    let bv64_rep_of_nat = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let vn = a.mk_fvar(0, nat);
        let p64 = a.mk_const0(C_POW2_64);
        let nz = mk_nat_zero(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let u_of = ref_core_thm(core, &mut tp, bv64_of_nat_unf)?;
        let u_is = ref_core_thm(core, &mut tp, is_bv64_unf)?;
        let ra = ref_core_thm(core, &mut tp, chkvm.bv64_bij.rep_abs)?;
        let dm = ref_core_thm(core, &mut tp, prov.nat_div_mod)?;
        let p64_eq = ref_core_thm(core, &mut tp, num.pow2_64_eq_num)?;
        let rep_c = tp.arena_mut().mk_const0(C_REP_BV64);
        let s1 = tp.app_eq(rep_c, u_of);
        // `~(POW2_64 = 0)` from `POW2_64 = BIT0(...)` or `0 < POW2_64`:
        // Actually `bv64_rep_lt` instantiated at `C_ABS_BV64 0`? Even simpler:
        // `p64_eq` says `C_POW2_64 = BIT0 (num 2^63)`; wait: prove `~(C_POW2_64 = 0)` via `0 < C_POW2_64`!
        // We can instantiate `bv64_rep_lt` on `C_BV64_OF_NAT 0`? `0 <= rep < POW2_64`, so `0 < POW2_64` via `nat_le_lt` or just `num.pow2_64_eq_num`!
        let p64_ne0 = {
            // `C_POW2_64 = BIT0 (num (1<<63)) = num(1<<63) + num(1<<63)` -> `0 < num(1<<63) <= C_POW2_64`!
            let b0_u = ref_core_thm(core, &mut tp, num.bit0_unf)?;
            let lfa = ref_core_thm(core, &mut tp, num.le_from_add)?;
            let ltl = ref_core_thm(core, &mut tp, prov.nat_lt_le_trans)?;
            let nlt = ref_core_thm(core, &mut tp, num.neq_sym_of_lt)?;
            let h63 = mk_cf_num(tp.arena_mut(), 1u64 << 63);
            let lt63 = prove_cf_lt(&mut tp, prov, num, 0, 1u64 << 63)?;
            let b0_i = tp.inst_term(b0_u, vec![(0, nat, h63)]);
            let p64_sum = tp.trans(p64_eq, b0_i);
            let sum_eq = tp.sym(p64_sum);
            let le_p64 = { let _u148 = tp.inst_term(lfa, vec![(0, nat, h63), (1, nat, h63), (2, nat, p64)]); tp.mp(l, _u148, sum_eq) };
            let zero_lt_p64 = { let _u149 = tp.inst_term(ltl, vec![(0, nat, nz), (1, nat, h63), (2, nat, p64)]); tp.mp_many(l, _u149, &[lt63, le_p64]) };
            { let _u150 = tp.inst_term(nlt, vec![(0, nat, nz), (1, nat, p64)]); tp.mp(l, _u150, zero_lt_p64) }
        };
        let dm_i = { let _u151 = tp.inst_term(dm, vec![(0, nat, vn), (1, nat, p64)]); tp.mp(l, _u151, p64_ne0) };
        let mod_lt = tp.conj_r(l, dm_i);
        let mn = mk_nat_mod(tp.arena_mut(), vn, p64);
        let is_mn = { let _u152 = tp.inst_term(u_is, vec![(0, nat, mn)]); tp.eq_mp_rev(_u152, mod_lt) };
        let ra_i = { let _u153 = tp.inst_term(ra, vec![(0, nat, mn)]); tp.eq_mp(_u153, is_mn) };
        let _ = tp.trans(s1, ra_i);
        admit_tp(core, &tp, "cf_bv64_rep_of_nat")?
    };
    let bv64_rep_of_nat_lt = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let vn = a.mk_fvar(0, nat);
        let p64 = a.mk_const0(C_POW2_64);
        let hyp = mk_nat_lt(&mut a, vn, p64);
        let mut tp = TheoryProof::new(&mut a);
        let r1 = ref_core_thm(core, &mut tp, bv64_rep_of_nat)?;
        let mi = ref_core_thm(core, &mut tp, prov.nat_mod_id)?;
        let a_h = tp.assume(hyp);
        let r2 = { let _u154 = tp.inst_term(mi, vec![(0, nat, vn), (1, nat, p64)]); tp.mp(l, _u154, a_h) };
        let _ = { let _u155 = tp.trans(r1, r2); tp.disch(l, hyp, _u155) };
        admit_tp(core, &tp, "cf_bv64_rep_of_nat_lt")?
    };
    let bv64_of_nat_rep = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let bv = ty_bv64(&mut a);
        let vx = a.mk_fvar(0, bv);
        let p64 = a.mk_const0(C_POW2_64);
        let mut tp = TheoryProof::new(&mut a);
        let u_of = ref_core_thm(core, &mut tp, bv64_of_nat_unf)?;
        let lt = ref_core_thm(core, &mut tp, bv64_rep_lt)?;
        let mi = ref_core_thm(core, &mut tp, prov.nat_mod_id)?;
        let ar = ref_core_thm(core, &mut tp, chkvm.bv64_bij.abs_rep)?;
        let abs_c = tp.arena_mut().mk_const0(C_ABS_BV64);
        let rep_x = mk_nat_of_bv64(tp.arena_mut(), vx);
        let s1 = tp.inst_term(u_of, vec![(0, nat, rep_x)]);
        let mod_eq = { let _u156 = tp.inst_term(mi, vec![(0, nat, rep_x), (1, nat, p64)]); tp.mp(l, _u156, lt) };
        let s2 = tp.app_eq(abs_c, mod_eq);
        let _ = tp.trans_chain(&[s1, s2, ar]);
        admit_tp(core, &tp, "cf_bv64_of_nat_rep")?
    };

    // Memory unfolds & laws
    let mem_set_unf = admit_unfold_kernel_const(
        core,
        C_MEM_SET,
        |a| {
            let nat = ty_nat(a);
            let byte = ty_byte(a);
            vec![a.ty_fun(nat, byte), nat, byte, nat]
        },
        register_cf_vm_sigs,
        "cf_mem_set_unf",
    )?;
    let mem_set_eq = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let vmem = { let _u157 = a.ty_fun(nat, byte); a.mk_fvar(0, _u157) };
        let vidx = a.mk_fvar(1, nat);
        let vb = a.mk_fvar(2, byte);
        let mut tp = TheoryProof::new(&mut a);
        let u = ref_core_thm(core, &mut tp, mem_set_unf)?;
        let ui = tp.inst_term(u, vec![(3, nat, vidx)]);
        let eq_i = tp.arena_mut().mk_eq_typed(nat, vidx, vidx);
        let old = tp.arena_mut().mk_app(vmem, vidx);
        let ct = { let _u158 = tp.refl(vidx); cond_if_true(&mut tp, l, byte, eq_i, vb, old, _u158) };
        let _ = tp.trans(ui, ct);
        admit_tp(core, &tp, "cf_mem_set_eq")?
    };
    let mem_set_neq = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let vmem = { let _u159 = a.ty_fun(nat, byte); a.mk_fvar(0, _u159) };
        let vidx = a.mk_fvar(1, nat);
        let vb = a.mk_fvar(2, byte);
        let vi = a.mk_fvar(3, nat);
        let eq_i = a.mk_eq_typed(nat, vi, vidx);
        let hyp = mk_c_not(&mut a, eq_i);
        let mut tp = TheoryProof::new(&mut a);
        let u = ref_core_thm(core, &mut tp, mem_set_unf)?;
        let a_h = tp.assume(hyp);
        let old = tp.arena_mut().mk_app(vmem, vi);
        let cf = cond_if_false(&mut tp, l, byte, eq_i, vb, old, a_h);
        let _ = { let _u160 = tp.trans(u, cf); tp.disch(l, hyp, _u160) };
        admit_tp(core, &tp, "cf_mem_set_neq")?
    };

    let mem_load8_unf = admit_unfold_kernel_const(
        core,
        C_MEM_LOAD8,
        |a| vec![{ let _u161 = ty_nat(a); let _u162 = ty_byte(a); a.ty_fun(_u161, _u162) }, ty_nat(a)],
        register_cf_vm_sigs,
        "cf_mem_load8_unf",
    )?;
    let mem_load32_unf = admit_unfold_kernel_const(
        core,
        C_MEM_LOAD32,
        |a| vec![{ let _u163 = ty_nat(a); let _u164 = ty_byte(a); a.ty_fun(_u163, _u164) }, ty_nat(a)],
        register_cf_vm_sigs,
        "cf_mem_load32_unf",
    )?;
    let mem_load64_unf = admit_unfold_kernel_const(
        core,
        C_MEM_LOAD64,
        |a| vec![{ let _u165 = ty_nat(a); let _u166 = ty_byte(a); a.ty_fun(_u165, _u166) }, ty_nat(a)],
        register_cf_vm_sigs,
        "cf_mem_load64_unf",
    )?;
    let mem_store8_unf = admit_unfold_kernel_const(
        core,
        C_MEM_STORE8,
        |a| vec![{ let _u167 = ty_nat(a); let _u168 = ty_byte(a); a.ty_fun(_u167, _u168) }, ty_nat(a), ty_nat(a)],
        register_cf_vm_sigs,
        "cf_mem_store8_unf",
    )?;
    let mem_store32_unf = admit_unfold_kernel_const(
        core,
        C_MEM_STORE32,
        |a| vec![{ let _u169 = ty_nat(a); let _u170 = ty_byte(a); a.ty_fun(_u169, _u170) }, ty_nat(a), ty_nat(a)],
        register_cf_vm_sigs,
        "cf_mem_store32_unf",
    )?;
    let mem_store64_unf = admit_unfold_kernel_const(
        core,
        C_MEM_STORE64,
        |a| vec![{ let _u171 = ty_nat(a); let _u172 = ty_byte(a); a.ty_fun(_u171, _u172) }, ty_nat(a), ty_nat(a)],
        register_cf_vm_sigs,
        "cf_mem_store64_unf",
    )?;

    // `mem_store8_at`: `⊢ C_MEM_STORE8 m ea v ea = C_NAT_TO_BYTE v`
    let mem_store8_at = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let mem_ty = a.ty_fun(nat, byte);
        let vmem = a.mk_fvar(0, mem_ty);
        let vea = a.mk_fvar(1, nat);
        let vval = a.mk_fvar(2, nat);
        let mut tp = TheoryProof::new(&mut a);
        let u = ref_core_thm(core, &mut tp, mem_store8_unf)?;
        let mseq = ref_core_thm(core, &mut tp, mem_set_eq)?;
        let u_at = { let _u173 = tp.refl(vea); tp.mk_comb(u, _u173) };
        let b0 = mk_nat_to_byte(tp.arena_mut(), vval);
        let mseq_i = tp.inst_term(mseq, vec![(0, mem_ty, vmem), (1, nat, vea), (2, byte, b0)]);
        let _ = tp.trans(u_at, mseq_i);
        admit_tp(core, &tp, "cf_mem_store8_at")?
    };

    // `mem_store8_neq`: `⊢ ~(i = ea) ==> C_MEM_STORE8 m ea v i = m i`
    let mem_store8_neq = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let mem_ty = a.ty_fun(nat, byte);
        let vmem = a.mk_fvar(0, mem_ty);
        let vea = a.mk_fvar(1, nat);
        let vval = a.mk_fvar(2, nat);
        let vi = a.mk_fvar(3, nat);
        let hyp = { let _u174 = a.mk_eq_typed(nat, vi, vea); mk_c_not(&mut a, _u174) };
        let mut tp = TheoryProof::new(&mut a);
        let u = ref_core_thm(core, &mut tp, mem_store8_unf)?;
        let msneq = ref_core_thm(core, &mut tp, mem_set_neq)?;
        let a_h = tp.assume(hyp);
        let u_i = { let _u175 = tp.refl(vi); tp.mk_comb(u, _u175) };
        let b0 = mk_nat_to_byte(tp.arena_mut(), vval);
        let ms_i = tp.inst_term(
            msneq,
            vec![(0, mem_ty, vmem), (1, nat, vea), (2, byte, b0), (3, nat, vi)],
        );
        let _ = { let _u176 = { let _u739 = tp.mp(l, ms_i, a_h); tp.trans(u_i, _u739) }; tp.disch(l, hyp, _u176) };
        admit_tp(core, &tp, "cf_mem_store8_neq")?
    };

    // Helper: `⊢ (i < ea \/ ea + k <= i) ==> ~(i = ea + j)` for concrete `j < k`
    // Used cleanly to prove `mem_store32_outside` and `mem_store64_outside`!
    let prove_neq_off = |tp: &mut TheoryProof<'_>,
                         core: &Core,
                         vi: TermId,
                         vea: TermId,
                         k_tm: TermId,
                         k_val: u64,
                         j_tm: Option<TermId>,
                         j_val: u64,
                         a_disj: Step|
     -> Result<Step, String> {
        let nat = ty_nat(tp.arena_mut());
        let lfa = ref_core_thm(core, tp, num.le_from_add)?;
        let ltl = ref_core_thm(core, tp, prov.nat_lt_le_trans)?;
        let lt_neq = ref_core_thm(core, tp, prov.nat_lt_not_eq)?;
        let neq_sym = ref_core_thm(core, tp, num.neq_sym_of_lt)?;
        let aa = ref_core_thm(core, tp, prov.nat_add_assoc)?;
        let lt_suc_add = ref_core_thm(core, tp, num.lt_from_add_suc)?;
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);

        let target = match j_tm {
            None => vea,
            Some(jt) => mk_nat_add(tp.arena_mut(), vea, jt),
        };
        // Branch 1: `i < ea` => `i < target` => `~(i = target)`
        let h1 = mk_nat_lt(tp.arena_mut(), vi, vea);
        let th1 = {
            let a1 = tp.assume(h1);
            let i_lt_t = match j_tm {
                None => a1,
                Some(jt) => {
                    let ea_le_t = { let _u177 = tp.inst_term(lfa, vec![(0, nat, vea), (1, nat, jt), (2, nat, target)]); let _u178 = tp.refl(target); tp.mp(l, _u177, _u178) };
                    { let _u179 = tp.inst_term(ltl, vec![(0, nat, vi), (1, nat, vea), (2, nat, target)]); tp.mp_many(l, _u179, &[a1, ea_le_t]) }
                }
            };
            let neq = { let _u180 = tp.inst_term(lt_neq, vec![(0, nat, vi), (1, nat, target)]); tp.mp(l, _u180, i_lt_t) };
            tp.disch(l, h1, neq)
        };
        // Branch 2: `ea + k <= i` => `target < ea + k <= i` => `target < i` => `~(i = target)`
        let ea_k = mk_nat_add(tp.arena_mut(), vea, k_tm);
        let h2 = mk_nat_le(tp.arena_mut(), ea_k, vi);
        let th2 = {
            let a2 = tp.assume(h2);
            // Prove `target < ea + k`: `j + SUC(k - j - 1) = k`, so `ea + j + SUC d = ea + k`!
            let d = k_val - j_val - 1;
            let dt = mk_cf_num(tp.arena_mut(), d);
            let sdt = mk_nat_suc(tp.arena_mut(), dt);
            let sd_eq_num = crate::num_lemmas::prove_cf_suc(tp, prov, num, d);
            let t_lt_eak = match j_tm {
                None => {
                    // `ea + SUC d = ea + k`
                    let d1_eq_k = {
                        let k_u = crate::num_lemmas::prove_cf_unary_eq_num(tp, prov, num, k_val as u32);
                        { let _u181 = tp.sym(k_u); tp.trans(sd_eq_num, _u181) }
                    };
                    let eq = { let _u182 = tp.refl(vea); tp.app2_eq(add_c, _u182, d1_eq_k) };
                    { let _u183 = tp.inst_term(lt_suc_add, vec![(0, nat, vea), (1, nat, dt), (2, nat, ea_k)]); tp.mp(l, _u183, eq) }
                }
                Some(jt) => {
                    // `(ea + j) + SUC d = ea + (j + SUC d) = ea + k`
                    let s1 = tp.inst_term(aa, vec![(0, nat, vea), (1, nat, jt), (2, nat, sdt)]);
                    let j_u = crate::num_lemmas::prove_cf_unary_eq_num(tp, prov, num, j_val as u32);
                    let k_u = crate::num_lemmas::prove_cf_unary_eq_num(tp, prov, num, k_val as u32);
                    let jsd = { let _u184 = tp.app2_eq(add_c, j_u, sd_eq_num); let _u185 = prove_cf_add(tp, prov, num, j_val, d + 1); tp.trans(_u184, _u185) };
                    let jsd_k = { let _u186 = tp.sym(k_u); tp.trans(jsd, _u186) };
                    let s2 = { let _u187 = tp.refl(vea); tp.app2_eq(add_c, _u187, jsd_k) };
                    let eq = tp.trans(s1, s2);
                    { let _u188 = tp.inst_term(lt_suc_add, vec![(0, nat, target), (1, nat, dt), (2, nat, ea_k)]); tp.mp(l, _u188, eq) }
                }
            };
            let t_lt_i = { let _u189 = tp.inst_term(ltl, vec![(0, nat, target), (1, nat, ea_k), (2, nat, vi)]); tp.mp_many(l, _u189, &[t_lt_eak, a2]) };
            let neq = { let _u190 = tp.inst_term(neq_sym, vec![(0, nat, target), (1, nat, vi)]); tp.mp(l, _u190, t_lt_i) };
            tp.disch(l, h2, neq)
        };
        Ok(tp.or_elim(l, a_disj, th1, th2))
    };

    // `mem_store32_outside`: `⊢ (i < ea \/ ea + 4 <= i) ==> C_MEM_STORE32 m ea v i = m i`
    let mem_store32_outside = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let mem_ty = a.ty_fun(nat, byte);
        let _vmem = a.mk_fvar(0, mem_ty);
        let vea = a.mk_fvar(1, nat);
        let _vval = a.mk_fvar(2, nat);
        let vi = a.mk_fvar(3, nat);
        let n1 = mk_nat_lit(&mut a, 1);
        let n2 = mk_nat_lit(&mut a, 2);
        let n3 = mk_nat_lit(&mut a, 3);
        let n4 = mk_nat_lit(&mut a, 4);
        let hyp = { let _u191 = mk_nat_lt(&mut a, vi, vea); let _u192 = { let _u740 = mk_nat_add(&mut a, vea, n4); mk_nat_le(&mut a, _u740, vi) }; mk_c_or(&mut a, _u191, _u192) };
        let mut tp = TheoryProof::new(&mut a);
        let u = ref_core_thm(core, &mut tp, mem_store32_unf)?;
        let msneq = ref_core_thm(core, &mut tp, mem_set_neq)?;
        let a_h = tp.assume(hyp);
        let u_i = { let _u193 = tp.refl(vi); tp.mk_comb(u, _u193) };
        let neq0 = prove_neq_off(&mut tp, core, vi, vea, n4, 4, None, 0, a_h)?;
        let neq1 = prove_neq_off(&mut tp, core, vi, vea, n4, 4, Some(n1), 1, a_h)?;
        let neq2 = prove_neq_off(&mut tp, core, vi, vea, n4, 4, Some(n2), 2, a_h)?;
        let neq3 = prove_neq_off(&mut tp, core, vi, vea, n4, 4, Some(n3), 3, a_h)?;

        // Peel the 4 nested `C_MEM_SET`s directly from `u_i`'s RHS!
        let (_, _, rhs_app) = dest_eq_res(&tp, u_i.concl, "st32 out")?;
        let (mut cur_m, _) = dest_app_res(&tp, rhs_app, "st32 app")?;
        let mut chain = vec![u_i];
        for neq in [neq3, neq2, neq1, neq0] {
            let (p1, b_tm) = dest_app_res(&tp, cur_m, "mset b")?;
            let (p2, idx_tm) = dest_app_res(&tp, p1, "mset idx")?;
            let (_, prev_m) = dest_app_res(&tp, p2, "mset m")?;
            let ms_i = tp.inst_term(
                msneq,
                vec![(0, mem_ty, prev_m), (1, nat, idx_tm), (2, byte, b_tm), (3, nat, vi)],
            );
            chain.push(tp.mp(l, ms_i, neq));
            cur_m = prev_m;
        }
        let _ = { let _u194 = tp.trans_chain(&chain); tp.disch(l, hyp, _u194) };
        admit_tp(core, &tp, "cf_mem_store32_outside")?
    };

    // `mem_store64_outside`: `⊢ (i < ea \/ ea + 8 <= i) ==> C_MEM_STORE64 m ea v i = m i`
    let mem_store64_outside = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let mem_ty = a.ty_fun(nat, byte);
        let vmem = a.mk_fvar(0, mem_ty);
        let vea = a.mk_fvar(1, nat);
        let vval = a.mk_fvar(2, nat);
        let vi = a.mk_fvar(3, nat);
        let n4 = mk_nat_lit(&mut a, 4);
        let n8 = mk_nat_lit(&mut a, 8);
        let hyp = { let _u195 = mk_nat_lt(&mut a, vi, vea); let _u196 = { let _u741 = mk_nat_add(&mut a, vea, n8); mk_nat_le(&mut a, _u741, vi) }; mk_c_or(&mut a, _u195, _u196) };
        let mut tp = TheoryProof::new(&mut a);
        let u = ref_core_thm(core, &mut tp, mem_store64_unf)?;
        let st32_out = ref_core_thm(core, &mut tp, mem_store32_outside)?;
        let lfa = ref_core_thm(core, &mut tp, num.le_from_add)?;
        let ltl = ref_core_thm(core, &mut tp, prov.nat_lt_le_trans)?;
        let lt_tr = ref_core_thm(core, &mut tp, prov.nat_le_trans)?;
        let aa = ref_core_thm(core, &mut tp, prov.nat_add_assoc)?;
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let le_c = tp.arena_mut().mk_const0(C_NAT_LE);

        let a_h = tp.assume(hyp);
        let u_i = { let _u197 = tp.refl(vi); tp.mk_comb(u, _u197) };
        let (_, _, rhs_app) = dest_eq_res(&tp, u_i.concl, "st64 out")?;
        let (m2_tm, _) = dest_app_res(&tp, rhs_app, "st64 m2")?;
        let (p1, hi_v) = dest_app_res(&tp, m2_tm, "st64 hi")?;
        let (p2, ea4) = dest_app_res(&tp, p1, "st64 ea4")?;
        let (_, m1_tm) = dest_app_res(&tp, p2, "st64 m1")?;

        // Show `ea + 4 + 4 = ea + 8`
        let ea44_eq_ea8 = {
            let s1 = tp.inst_term(aa, vec![(0, nat, vea), (1, nat, n4), (2, nat, n4)]);
            let u4 = crate::num_lemmas::prove_cf_unary_eq_num(&mut tp, prov, num, 4);
            let u8 = crate::num_lemmas::prove_cf_unary_eq_num(&mut tp, prov, num, 8);
            let s44 = { let _u198 = tp.app2_eq(add_c, u4, u4); let _u199 = prove_cf_add(&mut tp, prov, num, 4, 4); tp.trans(_u198, _u199) };
            let s2 = { let _u200 = tp.refl(vea); let _u201 = { let _u742 = tp.sym(u8); tp.trans(s44, _u742) }; tp.app2_eq(add_c, _u200, _u201) };
            tp.trans(s1, s2)
        };
        let ea_le_ea4 = { let _u202 = tp.inst_term(lfa, vec![(0, nat, vea), (1, nat, n4), (2, nat, ea4)]); let _u203 = tp.refl(ea4); tp.mp(l, _u202, _u203) };
        let ea4_le_ea8 = {
            let ea44 = mk_nat_add(tp.arena_mut(), ea4, n4);
            let le1 = { let _u204 = tp.inst_term(lfa, vec![(0, nat, ea4), (1, nat, n4), (2, nat, ea44)]); let _u205 = tp.refl(ea44); tp.mp(l, _u204, _u205) };
            { let _u206 = { let _u743 = tp.refl(ea4); tp.app2_eq(le_c, _u743, ea44_eq_ea8) }; tp.eq_mp(_u206, le1) }
        };

        let h_lt = mk_nat_lt(tp.arena_mut(), vi, vea);
        let h_ge = { let _u207 = mk_nat_add(tp.arena_mut(), vea, n8); mk_nat_le(tp.arena_mut(), _u207, vi) };
        // Derive `i < ea + 4 \/ (ea + 4) + 4 <= i`
        let disj_hi = {
            let c1 = {
                let a1 = tp.assume(h_lt);
                let i_lt_ea4 = { let _u208 = tp.inst_term(ltl, vec![(0, nat, vi), (1, nat, vea), (2, nat, ea4)]); tp.mp_many(l, _u208, &[a1, ea_le_ea4]) };
                let r_tm = { let _u209 = mk_nat_add(tp.arena_mut(), ea4, n4); mk_nat_le(tp.arena_mut(), _u209, vi) };
                { let _u210 = tp.or_intro_l(l, i_lt_ea4, r_tm); tp.disch(l, h_lt, _u210) }
            };
            let c2 = {
                let a2 = tp.assume(h_ge);
                let ge_44 = { let _u211 = { let _u744 = tp.sym(ea44_eq_ea8); let _u745 = tp.refl(vi); tp.app2_eq(le_c, _u744, _u745) }; tp.eq_mp(_u211, a2) };
                let l_tm = mk_nat_lt(tp.arena_mut(), vi, ea4);
                { let _u212 = tp.or_intro_r(l, l_tm, ge_44); tp.disch(l, h_ge, _u212) }
            };
            tp.or_elim(l, a_h, c1, c2)
        };
        // Derive `i < ea \/ ea + 4 <= i`
        let disj_lo = {
            let c1 = {
                let a1 = tp.assume(h_lt);
                let r_tm = mk_nat_le(tp.arena_mut(), ea4, vi);
                { let _u213 = tp.or_intro_l(l, a1, r_tm); tp.disch(l, h_lt, _u213) }
            };
            let c2 = {
                let a2 = tp.assume(h_ge);
                let ea8 = mk_nat_add(tp.arena_mut(), vea, n8);
                let ge_4 = { let _u214 = tp.inst_term(lt_tr, vec![(0, nat, ea4), (1, nat, ea8), (2, nat, vi)]); tp.mp_many(l, _u214, &[ea4_le_ea8, a2]) };
                { let _u215 = tp.or_intro_r(l, h_lt, ge_4); tp.disch(l, h_ge, _u215) }
            };
            tp.or_elim(l, a_h, c1, c2)
        };

        let s_hi = { let _u216 = tp.inst_term(
                st32_out,
                vec![(0, mem_ty, m1_tm), (1, nat, ea4), (2, nat, hi_v), (3, nat, vi)],
            ); tp.mp(l, _u216, disj_hi) };
        let s_lo = { let _u217 = tp.inst_term(
                st32_out,
                vec![(0, mem_ty, vmem), (1, nat, vea), (2, nat, vval), (3, nat, vi)],
            ); tp.mp(l, _u217, disj_lo) };
        let _ = { let _u218 = tp.trans_chain(&[u_i, s_hi, s_lo]); tp.disch(l, hyp, _u218) };
        admit_tp(core, &tp, "cf_mem_store64_outside")?
    };

    // Helper: `mem_store32_load32_at`: `⊢ C_MEM_LOAD32 (C_MEM_STORE32 m ea v) ea = v % C_POW2_32`
    let mem_store32_load32_at = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let mem_ty = a.ty_fun(nat, byte);
        let vmem = a.mk_fvar(0, mem_ty);
        let vea = a.mk_fvar(1, nat);
        let vval = a.mk_fvar(2, nat);
        let p8 = a.mk_const0(C_POW2_8);
        let p16 = a.mk_const0(C_POW2_16);
        let p24 = a.mk_const0(C_POW2_24);
        let p32 = a.mk_const0(C_POW2_32);
        let n1 = mk_nat_lit(&mut a, 1);
        let n2 = mk_nat_lit(&mut a, 2);
        let n3 = mk_nat_lit(&mut a, 3);
        let mut tp = TheoryProof::new(&mut a);

        let u_ld = ref_core_thm(core, &mut tp, mem_load32_unf)?;
        let u_st = ref_core_thm(core, &mut tp, mem_store32_unf)?;
        let mseq = ref_core_thm(core, &mut tp, mem_set_eq)?;
        let msneq = ref_core_thm(core, &mut tp, mem_set_neq)?;
        let btn_of = ref_core_thm(core, &mut tp, prov.byte_to_nat_of_nat)?;
        let dm = ref_core_thm(core, &mut tp, prov.nat_div_mod)?;
        let dmu = ref_core_thm(core, &mut tp, prov.nat_div_mod_unique)?;
        let aa = ref_core_thm(core, &mut tp, prov.nat_add_assoc)?;
        let ac = ref_core_thm(core, &mut tp, prov.nat_add_comm)?;
        let mc = ref_core_thm(core, &mut tp, num.mul_comm)?;
        let md = ref_core_thm(core, &mut tp, num.mul_distrib_r)?;
        let lt_suc_add = ref_core_thm(core, &mut tp, num.lt_from_add_suc)?;
        let lt_neq = ref_core_thm(core, &mut tp, prov.nat_lt_not_eq)?;
        let p8_n = ref_core_thm(core, &mut tp, num.pow2_8_eq_num)?;
        let p16_n = ref_core_thm(core, &mut tp, num.pow2_16_eq_num)?;
        let p24_n = ref_core_thm(core, &mut tp, num.pow2_24_eq_num)?;
        let p32_n = ref_core_thm(core, &mut tp, num.pow2_32_eq_num)?;
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
        let btn_c = tp.arena_mut().mk_const0(C_BYTE_TO_NAT);
        let div_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_NAT_DIV);
        let mod_c = tp.arena_mut().mk_const0(C_NAT_MOD);

        let st_m = mk_mem_store32(tp.arena_mut(), vmem, vea, vval);
        let ld_eq = tp.inst_term(u_ld, vec![(0, mem_ty, st_m), (1, nat, vea)]);

        // Prove `ea + j < ea + k` for `0 <= j < k <= 3` -> `~(ea+j = ea+k)`
        let neq_jk = |tp: &mut TheoryProof<'_>, j: u64, k: u64| -> Result<Step, String> {
            let ea_j = if j == 0 {
                vea
            } else {
                { let _u219 = mk_nat_lit(tp.arena_mut(), j as u32); mk_nat_add(tp.arena_mut(), vea, _u219) }
            };
            let ea_k = { let _u220 = mk_nat_lit(tp.arena_mut(), k as u32); mk_nat_add(tp.arena_mut(), vea, _u220) };
            let d = k - j - 1;
            let dt = mk_cf_num(tp.arena_mut(), d);
            let sdt = mk_nat_suc(tp.arena_mut(), dt);
            let sd_n = crate::num_lemmas::prove_cf_suc(tp, prov, num, d);
            let ku = crate::num_lemmas::prove_cf_unary_eq_num(tp, prov, num, k as u32);
            let eq = if j == 0 {
                { let _u221 = tp.refl(vea); let _u222 = { let _u746 = tp.sym(ku); tp.trans(sd_n, _u746) }; tp.app2_eq(add_c, _u221, _u222) }
            } else {
                let jt = mk_nat_lit(tp.arena_mut(), j as u32);
                let ju = crate::num_lemmas::prove_cf_unary_eq_num(tp, prov, num, j as u32);
                let s1 = tp.inst_term(aa, vec![(0, nat, vea), (1, nat, jt), (2, nat, sdt)]);
                let s2 = { let _u223 = tp.app2_eq(add_c, ju, sd_n); let _u224 = prove_cf_add(tp, prov, num, j, d + 1); tp.trans(_u223, _u224) };
                { let _u225 = { let _u747 = tp.refl(vea); let _u748 = { let _u964 = tp.sym(ku); tp.trans(s2, _u964) }; tp.app2_eq(add_c, _u747, _u748) }; tp.trans(s1, _u225) }
            };
            let lt = { let _u226 = tp.inst_term(lt_suc_add, vec![(0, nat, ea_j), (1, nat, dt), (2, nat, ea_k)]); tp.mp(l, _u226, eq) };
            Ok({ let _u227 = tp.inst_term(lt_neq, vec![(0, nat, ea_j), (1, nat, ea_k)]); tp.mp(l, _u227, lt) })
        };

        // Extract `m4 = C_MEM_SET m3 ea3 b3`, etc. from `u_st`
        let (_, _, m4_tm) = dest_eq_res(&tp, u_st.concl, "st32 m4")?;
        let (p3a, b3) = dest_app_res(&tp, m4_tm, "b3")?;
        let (p3b, ea3) = dest_app_res(&tp, p3a, "ea3")?;
        let (_, m3_tm) = dest_app_res(&tp, p3b, "m3")?;
        let (p2a, b2) = dest_app_res(&tp, m3_tm, "b2")?;
        let (p2b, ea2) = dest_app_res(&tp, p2a, "ea2")?;
        let (_, m2_tm) = dest_app_res(&tp, p2b, "m2")?;
        let (p1a, b1) = dest_app_res(&tp, m2_tm, "b1")?;
        let (p1b, ea1) = dest_app_res(&tp, p1a, "ea1")?;
        let (_, m1_tm) = dest_app_res(&tp, p1b, "m1")?;
        let (p0a, b0) = dest_app_res(&tp, m1_tm, "b0")?;
        let (_, _) = dest_app_res(&tp, p0a, "ea0")?;

        let read_byte = |tp: &mut TheoryProof<'_>, idx: u64, addr: TermId| -> Result<Step, String> {
            let mut chain = vec![{ let _u228 = tp.refl(addr); tp.mk_comb(u_st, _u228) }];
            let layers = [
                (3u64, m3_tm, ea3, b3),
                (2u64, m2_tm, ea2, b2),
                (1u64, m1_tm, ea1, b1),
                (0u64, vmem, vea, b0),
            ];
            for (k, pm, eak, bk) in layers {
                if k > idx {
                    let neq = neq_jk(tp, idx, k)?;
                    let mi = tp.inst_term(
                        msneq,
                        vec![(0, mem_ty, pm), (1, nat, eak), (2, byte, bk), (3, nat, addr)],
                    );
                    chain.push(tp.mp(l, mi, neq));
                } else {
                    let mi = tp.inst_term(mseq, vec![(0, mem_ty, pm), (1, nat, eak), (2, byte, bk)]);
                    chain.push(mi);
                    break;
                }
            }
            Ok(tp.trans_chain(&chain))
        };

        let rb0 = read_byte(&mut tp, 0, vea)?;
        let rb1 = read_byte(&mut tp, 1, ea1)?;
        let rb2 = read_byte(&mut tp, 2, ea2)?;
        let rb3 = read_byte(&mut tp, 3, ea3)?;

        // Convert each `C_BYTE_TO_NAT (C_NAT_TO_BYTE q_j) = q_j % C_POW2_8`
        let q1 = mk_nat_div(tp.arena_mut(), vval, p8);
        let q2 = mk_nat_div(tp.arena_mut(), vval, p16);
        let q3 = mk_nat_div(tp.arena_mut(), vval, p24);
        let v0_eq = { let _u229 = tp.app_eq(btn_c, rb0); let _u230 = tp.inst_term(btn_of, vec![(0, nat, vval)]); tp.trans(_u229, _u230) };
        let v1_eq = { let _u231 = tp.app_eq(btn_c, rb1); let _u232 = tp.inst_term(btn_of, vec![(0, nat, q1)]); tp.trans(_u231, _u232) };
        let v2_eq = { let _u233 = tp.app_eq(btn_c, rb2); let _u234 = tp.inst_term(btn_of, vec![(0, nat, q2)]); tp.trans(_u233, _u234) };
        let v3_eq = { let _u235 = tp.app_eq(btn_c, rb3); let _u236 = tp.inst_term(btn_of, vec![(0, nat, q3)]); tp.trans(_u235, _u236) };

        // Combine `(v % 2^8) + ((v/2^8)%2^8)*2^8 + ((v/2^16)%2^8)*2^16 + ((v/2^24)%2^8)*2^24 = v % 2^32`!
        // Helper: for any `a, b > 0`:
        //   `(x % a) + ((x / a) % b) * a = x % (a * b)` AND `(x / a) / b = x / (a * b)`!
        // Prove this clean general helper inline for `(p8, p8)` -> `p16`, `(p16, p8)` -> `p24`, `(p24, p8)` -> `p32`!
        let nz = mk_nat_zero(tp.arena_mut());
        let neq_const = |tp: &mut TheoryProof<'_>, c_eq: Step, val: u64| -> Result<Step, String> {
            let n_ne = prove_cf_neq(tp, prov, num, val, 0)?;
            let c_lhs = dest_eq_res(tp, c_eq.concl, "c")?.1;
            let eq0 = tp.arena_mut().mk_eq_typed(nat, c_lhs, nz);
            let a0 = tp.assume(eq0);
            let c_sym = tp.sym(c_eq);
            let tr = tp.trans(c_sym, a0);
            let fls = tp.not_elim(l, n_ne, tr);
            Ok(tp.not_intro(l, eq0, fls))
        };
        let p8_ne0 = neq_const(&mut tp, p8_n, 256)?;
        let p16_ne0 = neq_const(&mut tp, p16_n, 65_536)?;
        let p24_ne0 = neq_const(&mut tp, p24_n, 16_777_216)?;
        let p32_ne0 = neq_const(&mut tp, p32_n, 1u64 << 32)?;

        // `mul_assoc`: prove `(x * y) * z = x * (y * z)`? Wait: we only need `a * (b * q) = (a * b) * q` for concrete `a, b`!
        // Even better: prove `combine_step(x, a, b, ab, ab_eq, a_ne0, b_ne0, ab_ne0)` ->
        //   `( (x / a) / b = x / ab , (x % a) + ((x / a) % b) * a = x % ab )`!
        let _ = (n1, n2, n3, p16_ne0, p24_ne0);
        // Wait: prove `nat_mul_assoc` quickly in 15 lines first! Actually let's check:
        // We need `a * (b * q) = (a * b) * q` ONLY with `b = p8` (`a` = `p8`, `p16`, `p24`).
        // Even better: prove `nat_mul_assoc` once! Let's prove `nat_mul_assoc` via induction on `x`?
        // Wait: `(0*y)*z = 0 = 0*(y*z)`, `((SUC x)*y)*z = (y + x*y)*z = y*z + (x*y)*z = y*z + x*(y*z) = (SUC x)*(y*z)`!
        // That's literally 20 lines and super useful everywhere!
        let mul_assoc_h = {
            let mut am = TheoryArena::new();
            register_cf_vm_sigs(&mut am);
            let nat = ty_nat(&mut am);
            let vx = am.mk_fvar(0, nat);
            let vy = am.mk_fvar(1, nat);
            let vz = am.mk_fvar(2, nat);
            let nz = mk_nat_zero(&mut am);
            let pred = { let _u237 = { let _u749 = { let _u965 = mk_nat_mul(&mut am, vx, vy); mk_nat_mul(&mut am, _u965, vz) }; let _u750 = { let _u966 = mk_nat_mul(&mut am, vy, vz); mk_nat_mul(&mut am, vx, _u966) }; am.mk_eq_typed(nat, _u749, _u750) }; mk_lam(&mut am, 0, nat, _u237) };
            let mut tpm = TheoryProof::new(&mut am);
            let mz = ref_core_thm(core, &mut tpm, prov.nat_mul_zero)?;
            let ms = ref_core_thm(core, &mut tpm, prov.nat_mul_suc)?;
            let mdr = ref_core_thm(core, &mut tpm, num.mul_distrib_r)?;
            let add_cm = tpm.arena_mut().mk_const0(C_NAT_ADD);
            let mul_cm = tpm.arena_mut().mk_const0(C_NAT_MUL);
            let yz = mk_nat_mul(tpm.arena_mut(), vy, vz);
            let pz = {
                let s1 = { let _u238 = tpm.inst_term(mz, vec![(0, nat, vy)]); let _u239 = tpm.refl(vz); tpm.app2_eq(mul_cm, _u238, _u239) };
                let s2 = tpm.inst_term(mz, vec![(0, nat, vz)]);
                let r = tpm.inst_term(mz, vec![(0, nat, yz)]);
                let eq = { let _u240 = &[s1, s2, tpm.sym(r)]; tpm.trans_chain(_u240) };
                { let _u241 = tpm.beta(pred, nz); tpm.eq_mp_rev(_u241, eq) }
            };
            let px = tpm.arena_mut().mk_app(pred, vx);
            let ih = { let _u242 = tpm.beta(pred, vx); let _u243 = tpm.assume(px); tpm.eq_mp(_u242, _u243) };
            let sx = mk_nat_suc(tpm.arena_mut(), vx);
            let xy = mk_nat_mul(tpm.arena_mut(), vx, vy);
            let s1 = { let _u244 = tpm.inst_term(ms, vec![(0, nat, vx), (1, nat, vy)]); let _u245 = tpm.refl(vz); tpm.app2_eq(mul_cm, _u244, _u245) };
            let s2 = tpm.inst_term(mdr, vec![(0, nat, vy), (1, nat, xy), (2, nat, vz)]);
            let r_yz = tpm.refl(yz);
            let s3 = tpm.app2_eq(add_cm, r_yz, ih);
            let s4 = { let _u246 = tpm.inst_term(ms, vec![(0, nat, vx), (1, nat, yz)]); tpm.sym(_u246) };
            let eq = tpm.trans_chain(&[s1, s2, s3, s4]);
            let psx = { let _u247 = tpm.beta(pred, sx); tpm.eq_mp_rev(_u247, eq) };
            let all_x = { let _u248 = { let _u751 = tpm.disch(l, px, psx); tpm.forall_intro(l, 0, nat, _u751) }; nat_induction_step(&mut tpm, nl, pred, pz, _u248) };
            let _ = tpm.forall_elim(l, all_x, vx);
            admit_tp(core, &tpm, "cf_nat_mul_assoc")?
        };
        let ma = ref_core_thm(core, &mut tp, mul_assoc_h)?;

        // Prove `combine_div_mod`: `⊢ ~(a = 0) ==> ~(b = 0) ==> a * b = ab ==>
        //   (x / a) / b = x / ab /\ (x % a) + ((x / a) % b) * a = x % ab`
        let mut combine_step = |tp: &mut TheoryProof<'_>,
                            a_tm: TermId,
                            b_tm: TermId,
                            ab_tm: TermId,
                            a_mul_b_eq_ab: Step,
                            a_ne0: Step,
                            b_ne0: Step,
                            ab_ne0: Step|
         -> Result<(Step, Step), String> {
            let qa = mk_nat_div(tp.arena_mut(), vval, a_tm);
            let ra = mk_nat_mod(tp.arena_mut(), vval, a_tm);
            let qab = mk_nat_div(tp.arena_mut(), qa, b_tm);
            let rab = mk_nat_mod(tp.arena_mut(), qa, b_tm);
            let q_big = mk_nat_div(tp.arena_mut(), vval, ab_tm);
            let r_big = mk_nat_mod(tp.arena_mut(), vval, ab_tm);

            let dm_a = { let _u249 = tp.inst_term(dm, vec![(0, nat, vval), (1, nat, a_tm)]); tp.mp(l, _u249, a_ne0) };
            let dm_b = { let _u250 = tp.inst_term(dm, vec![(0, nat, qa), (1, nat, b_tm)]); tp.mp(l, _u250, b_ne0) };
            let dm_ab = { let _u251 = tp.inst_term(dm, vec![(0, nat, vval), (1, nat, ab_tm)]); tp.mp(l, _u251, ab_ne0) };

            // Bound `r_comb = ra + rab * a < a * b = ab`:
            // Since `ra < a` and `rab < b` -> `SUC rab <= b` -> `(SUC rab) * a <= b * a = a * b`,
            // and `ra + rab * a < a + rab * a = (SUC rab) * a <= ab`!
            let r_comb = { let _u252 = mk_nat_mul(tp.arena_mut(), rab, a_tm); mk_nat_add(tp.arena_mut(), ra, _u252) };
            let r_comb_lt = {
                let lsi = ref_core_thm(core, tp, prov.nat_lt_suc_iff)?;
                let ltl = ref_core_thm(core, tp, prov.nat_lt_le_trans)?;
                let lfa = ref_core_thm(core, tp, num.le_from_add)?;
                let ms = ref_core_thm(core, tp, prov.nat_mul_suc)?;
                let lt_suc_a = ref_core_thm(core, tp, num.lt_from_add_suc)?;
                // `ra < a`: `ra + (a - ra) = a`? Better: prove `r_comb < ab` using `nat_div_lt`!
                // Wait: `ra < a` and `rab < b` ->
                // Check: `a * rab + ra < a * b`:
                // Since `rab < b`, `rab <= b - 1` -> `SUC rab <= b`!
                // Let's prove `nat_le_add_cancel` / `nat_mul_le`? Actually:
                // `prov.nat_div_lt`: `~(b = 0) ==> a < b * c ==> a / b < c` (other direction).
                // Prove `ra < a /\ rab < b ==> ra + rab * a < a * b` via `rab < b` => `∃d. rab + SUC d = b`?
                // Even simpler: `SUC rab <= b` => `b = SUC rab + (b - SUC rab)` =>
                // `a * b = a * SUC rab + a * (b - SUC rab) = a + a * rab + a * (...)`, and `ra < a` => `ra + d' + 1 = a`!
                // Wait: we ALREADY have `prov.nat_sub_add_cancel`? No, we need `x <= y ==> x + (y - x) = y`!
                // Let's prove `nat_le_exists_add`: `⊢ x <= y ==> x + (y - x) = y`? Wait: `nat_le_sub`!
                // Check: we can prove `nat_lt_add_r`: `a < b ==> a + c < b + c` (3-line induction on c)
                // and `nat_mul_le_l`: `x <= y ==> x * z <= y * z` (3-line induction on z? Even simpler: `x <= y ==> x * z <= y * z` via `nat_le_exists_add`!).
                let _ = (lsi, ltl, lfa, ms, lt_suc_a);
                // Inline helper: `lt_comb_h` proved once right before `combine_step`!
                let lt_comb = {
                    let mut ac2 = TheoryArena::new();
                    register_cf_vm_sigs(&mut ac2);
                    let nat = ty_nat(&mut ac2);
                    let va = ac2.mk_fvar(0, nat);
                    let vb = ac2.mk_fvar(1, nat);
                    let vra = ac2.mk_fvar(2, nat);
                    let vrab = ac2.mk_fvar(3, nat);
                    let nz2 = mk_nat_zero(&mut ac2);
                    // Prove by induction on `b`: `∀rab. rab < b ==> ra < a ==> ra + rab * a < a * b`!
                    let body = {
                        let h1 = mk_nat_lt(&mut ac2, vrab, vb);
                        let h2 = mk_nat_lt(&mut ac2, vra, va);
                        let lhs = { let _u253 = mk_nat_mul(&mut ac2, vrab, va); mk_nat_add(&mut ac2, vra, _u253) };
                        let rhs = mk_nat_mul(&mut ac2, va, vb);
                        { let _u254 = { let _u752 = { let _u967 = mk_nat_lt(&mut ac2, lhs, rhs); mk_c_imp(&mut ac2, h2, _u967) }; mk_c_imp(&mut ac2, h1, _u752) }; mk_c_forall(&mut ac2, 3, nat, _u254) }
                    };
                    let pred = mk_lam(&mut ac2, 1, nat, body);
                    let mut tpc = TheoryProof::new(&mut ac2);
                    let nlt0 = ref_core_thm(core, &mut tpc, prov.nat_not_lt_zero)?;
                    let lsi2 = ref_core_thm(core, &mut tpc, prov.nat_lt_suc_iff)?;
                    let ltl2 = ref_core_thm(core, &mut tpc, prov.nat_lt_le_trans)?;
                    let le_or = ref_core_thm(core, &mut tpc, prov.nat_le_or_lt)?;
                    let lfa2 = ref_core_thm(core, &mut tpc, num.le_from_add)?;
                    let ms2 = ref_core_thm(core, &mut tpc, prov.nat_mul_suc)?;
                    let mc2 = ref_core_thm(core, &mut tpc, num.mul_comm)?;
                    let ac_r2 = ref_core_thm(core, &mut tpc, prov.nat_add_comm)?;
                    let aa_r2 = ref_core_thm(core, &mut tpc, prov.nat_add_assoc)?;
                    let add_c2 = tpc.arena_mut().mk_const0(C_NAT_ADD);
                    let lt_c2 = tpc.arena_mut().mk_const0(C_NAT_LT);
                    let le_c2 = tpc.arena_mut().mk_const0(C_NAT_LE);
                    let mul_c2 = tpc.arena_mut().mk_const0(C_NAT_MUL);

                    // Base b = 0: vacuous from `~(rab < 0)`
                    let pz = {
                        let h1 = mk_nat_lt(tpc.arena_mut(), vrab, nz2);
                        let h2 = mk_nat_lt(tpc.arena_mut(), vra, va);
                        let g = { let _u255 = { let _u753 = mk_nat_mul(tpc.arena_mut(), vrab, va); mk_nat_add(tpc.arena_mut(), vra, _u753) }; let _u256 = mk_nat_mul(tpc.arena_mut(), va, nz2); mk_nat_lt(tpc.arena_mut(), _u255, _u256) };
                        let fls = { let _u257 = tpc.inst_term(nlt0, vec![(0, nat, vrab)]); let _u258 = tpc.assume(h1); tpc.not_elim(l, _u257, _u258) };
                        let all = { let _u259 = { let _u754 = tpc.false_elim(l, fls, g); tpc.disch_many(l, &[h1, h2], _u754) }; tpc.forall_intro(l, 3, nat, _u259) };
                        { let _u260 = tpc.beta(pred, nz2); tpc.eq_mp_rev(_u260, all) }
                    };
                    // Step b -> SUC b: `rab < SUC b` => `rab <= b`.
                    // Split `rab < b` vs `b <= rab` (which with `rab <= b` gives `rab = b`! Wait: `le_antisym`?
                    // Even simpler: split on `rab = b` vs `~(rab = b)`!)
                    // Wait: if `rab <= b` and `~(rab = b)` -> `rab < b`! (From `nat_le_or_lt` on `b, rab`? Wait: `b <= rab \/ rab < b`!)
                    // Wait: if `rab = b`: `ra + b * a < a + b * a = a * SUC b`!
                    // Need `ra < a ==> ra + c < a + c`! Let's prove `lt_add_r` in 10 lines by induction on `c`:
                    //   c = 0: `ra + 0 = ra < a = a + 0`
                    //   c = SUC c': `ra + SUC c' = SUC(ra + c') < SUC(a + c') = a + SUC c'` (using `lt_suc_iff` + `le`? No: `lt_suc_suc`: `SUC x < SUC y <=> x < y`!).
                    // Actually `SUC x < SUC y` = `SUC x <= y` = `x < y`! Wait: `nat_lt_suc_iff` says `SUC x < SUC y = SUC x <= y`, and is `x < y = SUC x <= y`? YES, `C_NAT_LT x y := C_NAT_LE (SUC x) y`!!
                    let lt_u = admit_unfold_kernel_const(
                        core,
                        C_NAT_LT,
                        |a| vec![ty_nat(a), ty_nat(a)],
                        register_cf_vm_sigs,
                        "cf_nat_lt_unf",
                    )?;
                    let lt_add_r_h = {
                        let mut al = TheoryArena::new();
                        register_cf_vm_sigs(&mut al);
                        let nat = ty_nat(&mut al);
                        let vx = al.mk_fvar(0, nat);
                        let vy = al.mk_fvar(1, nat);
                        let vz = al.mk_fvar(2, nat);
                        let nz3 = mk_nat_zero(&mut al);
                        let p_body = { let _u261 = mk_nat_lt(&mut al, vx, vy); let _u262 = { let _u755 = mk_nat_add(&mut al, vx, vz); let _u756 = mk_nat_add(&mut al, vy, vz); mk_nat_lt(&mut al, _u755, _u756) }; mk_c_imp(&mut al, _u261, _u262) };
                        let pr = mk_lam(&mut al, 2, nat, p_body);
                        let mut tpl = TheoryProof::new(&mut al);
                        let azr = ref_core_thm(core, &mut tpl, prov.nat_add_zero_r)?;
                        let asr = ref_core_thm(core, &mut tpl, prov.nat_add_suc_r)?;
                        let ltu = ref_core_thm(core, &mut tpl, lt_u)?;
                        let lsi3 = ref_core_thm(core, &mut tpl, prov.nat_lt_suc_iff)?;
                        let lt_c3 = tpl.arena_mut().mk_const0(C_NAT_LT);
                        let pz3 = {
                            let h = mk_nat_lt(tpl.arena_mut(), vx, vy);
                            let ah = tpl.assume(h);
                            let e1 = { let _u263 = tpl.inst_term(azr, vec![(0, nat, vx)]); tpl.sym(_u263) };
                            let e2 = { let _u264 = tpl.inst_term(azr, vec![(0, nat, vy)]); tpl.sym(_u264) };
                            let g = { let _u265 = tpl.app2_eq(lt_c3, e1, e2); tpl.eq_mp(_u265, ah) };
                            { let _u266 = tpl.beta(pr, nz3); let _u267 = tpl.disch(l, h, g); tpl.eq_mp_rev(_u266, _u267) }
                        };
                        let pz_app = tpl.arena_mut().mk_app(pr, vz);
                        let ih = { let _u268 = tpl.beta(pr, vz); let _u269 = tpl.assume(pz_app); tpl.eq_mp(_u268, _u269) };
                        let sz = mk_nat_suc(tpl.arena_mut(), vz);
                        let h = mk_nat_lt(tpl.arena_mut(), vx, vy);
                        let xz_lt_yz = { let _u270 = tpl.assume(h); tpl.mp(l, ih, _u270) };
                        // `xz < yz` -> `SUC xz <= yz` -> `SUC xz < SUC yz` -> `x + SUC z < y + SUC z`
                        let xz = mk_nat_add(tpl.arena_mut(), vx, vz);
                        let yz = mk_nat_add(tpl.arena_mut(), vy, vz);
                        let sxz_le_yz = { let _u271 = tpl.inst_term(ltu, vec![(0, nat, xz), (1, nat, yz)]); tpl.eq_mp(_u271, xz_lt_yz) };
                        let sxz = mk_nat_suc(tpl.arena_mut(), xz);
                        let sxz_lt_syz = { let _u272 = tpl.inst_term(lsi3, vec![(0, nat, sxz), (1, nat, yz)]); tpl.eq_mp_rev(_u272, sxz_le_yz) };
                        let e1 = { let _u273 = tpl.inst_term(asr, vec![(0, nat, vx), (1, nat, vz)]); tpl.sym(_u273) };
                        let e2 = { let _u274 = tpl.inst_term(asr, vec![(0, nat, vy), (1, nat, vz)]); tpl.sym(_u274) };
                        let g = { let _u275 = tpl.app2_eq(lt_c3, e1, e2); tpl.eq_mp(_u275, sxz_lt_syz) };
                        let ps = { let _u276 = tpl.beta(pr, sz); let _u277 = tpl.disch(l, h, g); tpl.eq_mp_rev(_u276, _u277) };
                        let all_z = { let _u278 = { let _u757 = tpl.disch(l, pz_app, ps); tpl.forall_intro(l, 2, nat, _u757) }; nat_induction_step(&mut tpl, nl, pr, pz3, _u278) };
                        let _ = tpl.forall_elim(l, all_z, vz);
                        admit_tp(core, &tpl, "cf_nat_lt_add_r")?
                    };
                    let lt_add_r = ref_core_thm(core, &mut tpc, lt_add_r_h)?;
                    let ltu2 = ref_core_thm(core, &mut tpc, lt_u)?;
                    let le_anti_h = {
                        // Actually we only need: if `rab <= b` and `b <= rab` -> `rab = b`!
                        // Wait: `rab < SUC b` => `rab <= b`. And `le_or_lt` on `rab, b`?
                        // No, we have `nat_le_or_lt(b, rab)`: `b <= rab \/ rab < b`!
                        // Wait: if `b <= rab` and `rab <= b`, need `rab = b`!
                        // Even simpler: prove `le_cases`: `⊢ x <= y ==> (x < y \/ x = y)` by induction on `y`?
                        // Wait: `x <= 0` => `x = 0` (from `nat_cases x`: `x=0` ok; `x=SUC m` => `SUC m <= 0` => `m < 0` contradiction!).
                        // `x <= SUC y`: if `x < SUC y` => `x <= y` => IH gives `x < y \/ x = y`, both give `x < SUC y`; wait:
                        // EVEN EASIER: `nat_le_or_lt` on `(SUC rab, b)` gives `SUC rab <= b \/ b < SUC rab`!
                        // Wait: `SUC rab <= b` IS `rab < b`! And `b < SUC rab` IS `b <= rab`!
                        // Still need `rab <= b /\ b <= rab ==> rab = b`! Let's prove `le_antisym` in 15 lines using `nat_sub_add_cancel`?
                        // Even shorter! Look: `le_zero_eq`: `x <= 0 ==> x = 0`; `le_suc_cases`: `x <= SUC y ==> x <= y \/ x = SUC y`?
                        // Better: prove `le_iff_lt_or_eq`: `⊢ a <= b ==> (a < b \/ a = b)` via `nat_induction` on `b`?
                        // Wait: `a <= 0` -> `a = 0` (`nat_cases a`: `SUC m <= 0` = `m < 0`, false!).
                        // `a <= SUC b` -> by `nat_le_or_lt(a, b)`: `a <= b` (so `a < SUC b`) OR `b < a` (so `SUC b <= a` — wait, still needs antisym!).
                        // How does `prov_holw_v2` define `C_NAT_LE`? `C_NAT_LE a b := (a - b) = 0`!
                        // Let's prove `a <= b ==> b <= a ==> a = b` by induction on `a` (quantifying `b`):
                        // - `a = 0`: `b <= 0` => `b = 0` (by `nat_cases b`: `SUC m <= 0` => `m < 0` false!).
                        // - `a = SUC a'`: `b = 0` gives `SUC a' <= 0` false; `b = SUC b'` gives `a' <= b'` and `b' <= a'`, so IH gives `a' = b'`, hence `SUC a' = SUC b'`!
                        // That's 25 lines and 100% bulletproof!
                        let mut aa3 = TheoryArena::new();
                        register_cf_vm_sigs(&mut aa3);
                        let nat = ty_nat(&mut aa3);
                        let vx = aa3.mk_fvar(0, nat);
                        let vy = aa3.mk_fvar(1, nat);
                        let vm = aa3.mk_fvar(2, nat);
                        let nz3 = mk_nat_zero(&mut aa3);
                        let pr = { let _u279 = { let _u758 = { let _u968 = mk_nat_le(&mut aa3, vx, vy); let _u969 = { let _u1031 = mk_nat_le(&mut aa3, vy, vx); let _u1032 = aa3.mk_eq_typed(nat, vx, vy); mk_c_imp(&mut aa3, _u1031, _u1032) }; mk_c_imp(&mut aa3, _u968, _u969) }; mk_c_forall(&mut aa3, 1, nat, _u758) }; mk_lam(&mut aa3, 0, nat, _u279) };
                        let mut tpa = TheoryProof::new(&mut aa3);
                        let nc3 = ref_core_thm(core, &mut tpa, nat_cases)?;
                        let nlt0_3 = ref_core_thm(core, &mut tpa, prov.nat_not_lt_zero)?;
                        let ltu3 = ref_core_thm(core, &mut tpa, lt_u)?;
                        let lsi3 = ref_core_thm(core, &mut tpa, prov.nat_lt_suc_iff)?;
                        let le_c3 = tpa.arena_mut().mk_const0(C_NAT_LE);
                        let suc_c3 = tpa.arena_mut().mk_const0(C_NAT_SUC);

                        // Helper: `SUC m <= 0 ==> False`
                        let sm_le_0_false = |tp: &mut TheoryProof<'_>, m: TermId, h_sm_le_0: Step| -> Step {
                            let m_lt_0 = { let _u280 = tp.inst_term(ltu3, vec![(0, nat, m), (1, nat, nz3)]); tp.eq_mp_rev(_u280, h_sm_le_0) };
                            { let _u281 = tp.inst_term(nlt0_3, vec![(0, nat, m)]); tp.not_elim(l, _u281, m_lt_0) }
                        };
                        // Base x = 0
                        let pz3 = {
                            let h1 = mk_nat_le(tpa.arena_mut(), nz3, vy);
                            let h2 = mk_nat_le(tpa.arena_mut(), vy, nz3);
                            let g = tpa.arena_mut().mk_eq_typed(nat, nz3, vy);
                            let ah2 = tpa.assume(h2);
                            let y0 = tpa.arena_mut().mk_eq_typed(nat, vy, nz3);
                            let br0 = { let _u282 = { let _u759 = tpa.assume(y0); tpa.sym(_u759) }; tpa.disch(l, y0, _u282) };
                            let sm = mk_nat_suc(tpa.arena_mut(), vm);
                            let ysm = tpa.arena_mut().mk_eq_typed(nat, vy, sm);
                            let brs = {
                                let aysm = tpa.assume(ysm);
                                let sm_le_0 = { let _u283 = { let _u760 = tpa.refl(nz3); tpa.app2_eq(le_c3, aysm, _u760) }; tpa.eq_mp(_u283, ah2) };
                                let fls = sm_le_0_false(&mut tpa, vm, sm_le_0);
                                { let _u284 = { let _u761 = tpa.false_elim(l, fls, g); tpa.disch(l, ysm, _u761) }; tpa.forall_intro(l, 2, nat, _u284) }
                            };
                            let eq_0y = { let _u285 = { let _u762 = vec![(0, nat, vy), (1, tpa.arena().ty_bool(), g)]; tpa.inst_term(nc3, _u762) }; tpa.mp_many(l, _u285, &[br0, brs]) };
                            let all = { let _u286 = tpa.disch_many(l, &[h1, h2], eq_0y); tpa.forall_intro(l, 1, nat, _u286) };
                            { let _u287 = tpa.beta(pr, nz3); tpa.eq_mp_rev(_u287, all) }
                        };
                        // Step x -> SUC x
                        let px_app = tpa.arena_mut().mk_app(pr, vx);
                        let ih = { let _u288 = tpa.beta(pr, vx); let _u289 = tpa.assume(px_app); tpa.eq_mp(_u288, _u289) };
                        let sx = mk_nat_suc(tpa.arena_mut(), vx);
                        let h1 = mk_nat_le(tpa.arena_mut(), sx, vy);
                        let h2 = mk_nat_le(tpa.arena_mut(), vy, sx);
                        let g = tpa.arena_mut().mk_eq_typed(nat, sx, vy);
                        let ah1 = tpa.assume(h1);
                        let ah2 = tpa.assume(h2);
                        let y0 = tpa.arena_mut().mk_eq_typed(nat, vy, nz3);
                        let br0 = {
                            let ay0 = tpa.assume(y0);
                            let sx_le_0 = { let _u290 = { let _u763 = tpa.refl(sx); tpa.app2_eq(le_c3, _u763, ay0) }; tpa.eq_mp(_u290, ah1) };
                            let fls = sm_le_0_false(&mut tpa, vx, sx_le_0);
                            { let _u291 = tpa.false_elim(l, fls, g); tpa.disch(l, y0, _u291) }
                        };
                        let sm = mk_nat_suc(tpa.arena_mut(), vm);
                        let ysm = tpa.arena_mut().mk_eq_typed(nat, vy, sm);
                        let brs = {
                            let aysm = tpa.assume(ysm);
                            let sx_le_sm = { let _u292 = { let _u764 = tpa.refl(sx); tpa.app2_eq(le_c3, _u764, aysm) }; tpa.eq_mp(_u292, ah1) };
                            let sm_le_sx = { let _u293 = { let _u765 = tpa.refl(sx); tpa.app2_eq(le_c3, aysm, _u765) }; tpa.eq_mp(_u293, ah2) };
                            // `SUC x <= SUC m` <=> `x < SUC m` <=> `x <= m`!
                            let x_lt_sm = { let _u294 = tpa.inst_term(ltu3, vec![(0, nat, vx), (1, nat, sm)]); tpa.eq_mp_rev(_u294, sx_le_sm) };
                            let x_le_m = { let _u295 = tpa.inst_term(lsi3, vec![(0, nat, vx), (1, nat, vm)]); tpa.eq_mp(_u295, x_lt_sm) };
                            let m_lt_sx = { let _u296 = tpa.inst_term(ltu3, vec![(0, nat, vm), (1, nat, sx)]); tpa.eq_mp_rev(_u296, sm_le_sx) };
                            let m_le_x = { let _u297 = tpa.inst_term(lsi3, vec![(0, nat, vm), (1, nat, vx)]); tpa.eq_mp(_u297, m_lt_sx) };
                            let x_eq_m = { let _u298 = tpa.forall_elim(l, ih, vm); tpa.mp_many(l, _u298, &[x_le_m, m_le_x]) };
                            let sx_eq_sm = tpa.app_eq(suc_c3, x_eq_m);
                            let sx_eq_y = { let _u299 = tpa.sym(aysm); tpa.trans(sx_eq_sm, _u299) };
                            { let _u300 = tpa.disch(l, ysm, sx_eq_y); tpa.forall_intro(l, 2, nat, _u300) }
                        };
                        let eq_sxy = { let _u301 = { let _u766 = vec![(0, nat, vy), (1, tpa.arena().ty_bool(), g)]; tpa.inst_term(nc3, _u766) }; tpa.mp_many(l, _u301, &[br0, brs]) };
                        let all = { let _u302 = tpa.disch_many(l, &[h1, h2], eq_sxy); tpa.forall_intro(l, 1, nat, _u302) };
                        let psx = { let _u303 = tpa.beta(pr, sx); tpa.eq_mp_rev(_u303, all) };
                        let all_x = { let _u304 = { let _u767 = tpa.disch(l, px_app, psx); tpa.forall_intro(l, 0, nat, _u767) }; nat_induction_step(&mut tpa, nl, pr, pz3, _u304) };
                        let _ = { let _u305 = tpa.forall_elim(l, all_x, vx); tpa.forall_elim(l, _u305, vy) };
                        admit_tp(core, &tpa, "cf_nat_le_antisym")?
                    };
                    let le_anti = ref_core_thm(core, &mut tpc, le_anti_h)?;

                    let pb_app = tpc.arena_mut().mk_app(pred, vb);
                    let ih = { let _u306 = tpc.beta(pred, vb); let _u307 = tpc.assume(pb_app); tpc.eq_mp(_u306, _u307) };
                    let sb = mk_nat_suc(tpc.arena_mut(), vb);
                    let h1 = mk_nat_lt(tpc.arena_mut(), vrab, sb);
                    let h2 = mk_nat_lt(tpc.arena_mut(), vra, va);
                    let a_h1 = tpc.assume(h1);
                    let a_h2 = tpc.assume(h2);
                    let rab_le_b = { let _u308 = tpc.inst_term(lsi2, vec![(0, nat, vrab), (1, nat, vb)]); tpc.eq_mp(_u308, a_h1) };

                    // `a * SUC b = a + a * b = a * b + a`!
                    let ab = mk_nat_mul(tpc.arena_mut(), va, vb);
                    let a_sb_eq = {
                        let s1 = tpc.inst_term(mc2, vec![(0, nat, va), (1, nat, sb)]);
                        let s2 = tpc.inst_term(ms2, vec![(0, nat, vb), (1, nat, va)]);
                        let s3 = { let _u309 = tpc.refl(va); let _u310 = tpc.inst_term(mc2, vec![(0, nat, vb), (1, nat, va)]); tpc.app2_eq(add_c2, _u309, _u310) };
                        tpc.trans_chain(&[s1, s2, s3]) // `a * SUC b = a + a * b`
                    };
                    let ab_le_asb = {
                        let c1 = tpc.inst_term(ac_r2, vec![(0, nat, ab), (1, nat, va)]);
                        let ab_a_eq = { let _u311 = tpc.sym(a_sb_eq); tpc.trans(c1, _u311) };
                        { let _u312 = { let _u768 = vec![(0, nat, ab), (1, nat, va), (2, nat, mk_nat_mul(tpc.arena_mut(), va, sb))]; tpc.inst_term(lfa2, _u768) }; tpc.mp(l, _u312, ab_a_eq) }
                    };
                    // Split on `b <= rab \/ rab < b`:
                    let disj = tpc.inst_term(le_or, vec![(0, nat, vb), (1, nat, vrab)]);
                    let c_eq = {
                        let hb = mk_nat_le(tpc.arena_mut(), vb, vrab);
                        let ahb = tpc.assume(hb);
                        let rab_eq_b = { let _u313 = tpc.inst_term(le_anti, vec![(0, nat, vrab), (1, nat, vb)]); tpc.mp_many(l, _u313, &[rab_le_b, ahb]) };
                        // `ra + b * a < a + b * a = a + a * b = a * SUC b`
                        let ba = mk_nat_mul(tpc.arena_mut(), vb, va);
                        let lt1 = { let _u314 = tpc.inst_term(lt_add_r, vec![(0, nat, vra), (1, nat, va), (2, nat, ba)]); tpc.mp(l, _u314, a_h2) };
                        let r_eq = { let _u315 = { let _u769 = tpc.refl(va); let _u770 = tpc.inst_term(mc2, vec![(0, nat, vb), (1, nat, va)]); tpc.app2_eq(add_c2, _u769, _u770) }; let _u316 = tpc.sym(a_sb_eq); tpc.trans(_u315, _u316) };
                        let l_eq = { let _u317 = tpc.refl(vra); let _u318 = { let _u771 = tpc.sym(rab_eq_b); let _u772 = tpc.refl(va); tpc.app2_eq(mul_c2, _u771, _u772) }; tpc.app2_eq(add_c2, _u317, _u318) };
                        let g = { let _u319 = tpc.app2_eq(lt_c2, l_eq, r_eq); tpc.eq_mp(_u319, lt1) };
                        tpc.disch(l, hb, g)
                    };
                    let c_lt = {
                        let hl = mk_nat_lt(tpc.arena_mut(), vrab, vb);
                        let ahl = tpc.assume(hl);
                        let lt_ab = { let _u320 = tpc.forall_elim(l, ih, vrab); tpc.mp_many(l, _u320, &[ahl, a_h2]) };
                        let lhs_tm = { let _u321 = mk_nat_mul(tpc.arena_mut(), vrab, va); mk_nat_add(tpc.arena_mut(), vra, _u321) };
                        let asb = mk_nat_mul(tpc.arena_mut(), va, sb);
                        let lt_asb = { let _u322 = tpc.inst_term(ltl2, vec![(0, nat, lhs_tm), (1, nat, ab), (2, nat, asb)]); tpc.mp_many(l, _u322, &[lt_ab, ab_le_asb]) };
                        tpc.disch(l, hl, lt_asb)
                    };
                    let _ = (aa_r2, le_c2, ltu2);
                    let res = tpc.or_elim(l, disj, c_eq, c_lt);
                    let all_rab = { let _u323 = tpc.disch_many(l, &[h1, h2], res); tpc.forall_intro(l, 3, nat, _u323) };
                    let psb = { let _u324 = tpc.beta(pred, sb); tpc.eq_mp_rev(_u324, all_rab) };
                    let all_b = { let _u325 = { let _u773 = tpc.disch(l, pb_app, psb); tpc.forall_intro(l, 1, nat, _u773) }; nat_induction_step(&mut tpc, nl, pred, pz, _u325) };
                    let _ = { let _u326 = tpc.forall_elim(l, all_b, vb); tpc.forall_elim(l, _u326, vrab) };
                    admit_tp(core, &tpc, "cf_nat_lt_mul_comb")?
                };
                let lc_r = ref_core_thm(core, tp, lt_comb)?;
                let lc_i = tp.inst_term(
                    lc_r,
                    vec![(0, nat, a_tm), (1, nat, b_tm), (2, nat, ra), (3, nat, rab)],
                );
                let lt_ab = { let _u327 = &[tp.conj_r(l, dm_b), tp.conj_r(l, dm_a)]; tp.mp_many(l, lc_i, _u327) };
                let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
                { let _u328 = { let _u774 = tp.refl(r_comb); tp.app2_eq(lt_c, _u774, a_mul_b_eq_ab) }; tp.eq_mp(_u328, lt_ab) }
            };

            // Show `ab * qab + r_comb = vval`:
            // `ab * qab + (ra + rab * a) = (a * b) * qab + (a * rab + ra) = a * (b * qab + rab) + ra = a * qa + ra = vval`!
            let b_qab = mk_nat_mul(tp.arena_mut(), b_tm, qab);
            let s1 = { let _u329 = { let _u775 = tp.sym(a_mul_b_eq_ab); let _u776 = tp.refl(qab); tp.app2_eq(mul_c, _u775, _u776) }; let _u330 = { let _u777 = { let _u970 = vec![(0, nat, ra), (1, nat, mk_nat_mul(tp.arena_mut(), rab, a_tm))]; tp.inst_term(ac, _u970) }; let _u778 = { let _u971 = tp.inst_term(mc, vec![(0, nat, rab), (1, nat, a_tm)]); let _u972 = tp.refl(ra); tp.app2_eq(add_c, _u971, _u972) }; tp.trans(_u777, _u778) }; tp.app2_eq(add_c, _u329, _u330) };
            let s2 = { let _u331 = tp.inst_term(ma, vec![(0, nat, a_tm), (1, nat, b_tm), (2, nat, qab)]); let _u332 = { let _u779 = { let _u973 = mk_nat_mul(tp.arena_mut(), a_tm, rab); mk_nat_add(tp.arena_mut(), _u973, ra) }; tp.refl(_u779) }; tp.app2_eq(add_c, _u331, _u332) };
            let s3 = { let _u333 = { let _u780 = vec![
                    (0, nat, mk_nat_mul(tp.arena_mut(), a_tm, b_qab)),
                    (1, nat, mk_nat_mul(tp.arena_mut(), a_tm, rab)),
                    (2, nat, ra),
                ]; tp.inst_term(aa, _u780) }; tp.sym(_u333) };
            // `a * (b*qab) + a * rab = a * (b*qab + rab)`
            let factor = {
                let c1 = tp.inst_term(mc, vec![(0, nat, a_tm), (1, nat, b_qab)]);
                let c2 = tp.inst_term(mc, vec![(0, nat, a_tm), (1, nat, rab)]);
                let d1 = { let _u334 = tp.inst_term(md, vec![(0, nat, b_qab), (1, nat, rab), (2, nat, a_tm)]); tp.sym(_u334) };
                let c3 = { let _u335 = vec![(0, nat, mk_nat_add(tp.arena_mut(), b_qab, rab)), (1, nat, a_tm)]; tp.inst_term(mc, _u335) };
                { let _u336 = &[tp.app2_eq(add_c, c1, c2), d1, c3]; tp.trans_chain(_u336) }
            };
            let s4 = { let _u337 = tp.refl(ra); tp.app2_eq(add_c, factor, _u337) };
            let s5 = { let _u338 = { let _u781 = tp.refl(a_tm); let _u782 = tp.conj_l(l, dm_b); tp.app2_eq(mul_c, _u781, _u782) }; let _u339 = tp.refl(ra); tp.app2_eq(add_c, _u338, _u339) };
            let s6 = tp.conj_l(l, dm_a);
            let lhs_eq_v = tp.trans_chain(&[s1, s2, s3, s4, s5, s6]);
            let eq_both = { let _u340 = { let _u783 = tp.conj_l(l, dm_ab); tp.sym(_u783) }; tp.trans(lhs_eq_v, _u340) };
            let dmu_i = tp.inst_term(
                dmu,
                vec![
                    (0, nat, ab_tm),
                    (1, nat, qab),
                    (2, nat, r_comb),
                    (3, nat, q_big),
                    (4, nat, r_big),
                ],
            );
            let both = { let _u341 = &[ab_ne0, r_comb_lt, tp.conj_r(l, dm_ab), eq_both]; tp.mp_many(l, dmu_i, _u341) };
            Ok((tp.conj_l(l, both), tp.conj_r(l, both)))
        };

        // `p8 * p8 = p16`, `p16 * p8 = p24`, `p24 * p8 = p32`
        let p8_p8_eq_p16 = {
            let s1 = tp.app2_eq(mul_c, p8_n, p8_n);
            let s2 = prove_cf_mul(&mut tp, prov, num, 256, 256);
            { let _u342 = &[s1, s2, tp.sym(p16_n)]; tp.trans_chain(_u342) }
        };
        let p16_p8_eq_p24 = {
            let s1 = tp.app2_eq(mul_c, p16_n, p8_n);
            let s2 = prove_cf_mul(&mut tp, prov, num, 65_536, 256);
            { let _u343 = &[s1, s2, tp.sym(p24_n)]; tp.trans_chain(_u343) }
        };
        let p24_p8_eq_p32 = {
            let s1 = tp.app2_eq(mul_c, p24_n, p8_n);
            let s2 = prove_cf_mul(&mut tp, prov, num, 16_777_216, 256);
            { let _u344 = &[s1, s2, tp.sym(p32_n)]; tp.trans_chain(_u344) }
        };
        let p16_ne0 = neq_const(&mut tp, p16_n, 65_536)?;
        let p24_ne0 = neq_const(&mut tp, p24_n, 16_777_216)?;

        let (div_p16, mod_p16) = combine_step(&mut tp, p8, p8, p16, p8_p8_eq_p16, p8_ne0, p8_ne0, p16_ne0)?;
        let (div_p24, mod_p24) = combine_step(&mut tp, p16, p8, p24, p16_p8_eq_p24, p16_ne0, p8_ne0, p24_ne0)?;
        let (_div_p32, mod_p32) = combine_step(&mut tp, p24, p8, p32, p24_p8_eq_p32, p24_ne0, p8_ne0, p32_ne0)?;
        let _ = (div_p16, div_p24, div_c, mod_c);

        // Assemble `(v0 + v1 * p8) + (v2 * p16 + v3 * p24) = v % p32`:
        let t01 = { let _u345 = { let _u784 = { let _u974 = tp.refl(p8); tp.app2_eq(mul_c, v1_eq, _u974) }; tp.app2_eq(add_c, v0_eq, _u784) }; tp.trans(_u345, mod_p16) };
        let t2 = { let _u346 = tp.refl(p16); tp.app2_eq(mul_c, v2_eq, _u346) };
        let t3 = { let _u347 = tp.refl(p24); tp.app2_eq(mul_c, v3_eq, _u347) };
        let t23 = tp.app2_eq(add_c, t2, t3);
        let sum_eq = tp.app2_eq(add_c, t01, t23);
        // Reassociate `m16 + (m2*p16 + m3*p24) = (m16 + m2*p16) + m3*p24 = m24 + m3*p24 = m32`!
        let m16 = mk_nat_mod(tp.arena_mut(), vval, p16);
        let m2_p16 = { let _u348 = mk_nat_mod(tp.arena_mut(), q2, p8); mk_nat_mul(tp.arena_mut(), _u348, p16) };
        let m3_p24 = { let _u349 = mk_nat_mod(tp.arena_mut(), q3, p8); mk_nat_mul(tp.arena_mut(), _u349, p24) };
        let reassoc = { let _u350 = tp.inst_term(aa, vec![(0, nat, m16), (1, nat, m2_p16), (2, nat, m3_p24)]); tp.sym(_u350) };
        let to_m24 = { let _u351 = tp.refl(m3_p24); tp.app2_eq(add_c, mod_p24, _u351) };
        let _ = tp.trans_chain(&[ld_eq, sum_eq, reassoc, to_m24, mod_p32]);
        admit_tp(core, &tp, "cf_mem_store32_load32_at")?
    };

    // `mem_store64_load64_at`: `⊢ v < C_POW2_64 ==> C_MEM_LOAD64 (C_MEM_STORE64 m ea v) ea = v`
    let mem_store64_load64_at = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let mem_ty = a.ty_fun(nat, byte);
        let vmem = a.mk_fvar(0, mem_ty);
        let vea = a.mk_fvar(1, nat);
        let vval = a.mk_fvar(2, nat);
        let p32 = a.mk_const0(C_POW2_32);
        let p64 = a.mk_const0(C_POW2_64);
        let n4 = mk_nat_lit(&mut a, 4);
        let hyp = mk_nat_lt(&mut a, vval, p64);
        let mut tp = TheoryProof::new(&mut a);

        let u_ld64 = ref_core_thm(core, &mut tp, mem_load64_unf)?;
        let u_ld32 = ref_core_thm(core, &mut tp, mem_load32_unf)?;
        let u_st64 = ref_core_thm(core, &mut tp, mem_store64_unf)?;
        let st32_ld32 = ref_core_thm(core, &mut tp, mem_store32_load32_at)?;
        let st32_out = ref_core_thm(core, &mut tp, mem_store32_outside)?;
        let dm = ref_core_thm(core, &mut tp, prov.nat_div_mod)?;
        let div_lt = ref_core_thm(core, &mut tp, prov.nat_div_lt)?;
        let mod_id = ref_core_thm(core, &mut tp, prov.nat_mod_id)?;
        let mc = ref_core_thm(core, &mut tp, num.mul_comm)?;
        let ac = ref_core_thm(core, &mut tp, prov.nat_add_comm)?;
        let p32_n = ref_core_thm(core, &mut tp, num.pow2_32_eq_num)?;
        let p64_def_h = lookup_const_def_thm(core, C_POW2_64, tp.arena_mut())?;
        let p64_def = tp.ref_thm_concl(p64_def_h.0, p64_def_h.1);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
        let btn_c = tp.arena_mut().mk_const0(C_BYTE_TO_NAT);
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let nz = mk_nat_zero(tp.arena_mut());

        let a_h = tp.assume(hyp);
        let st_m = mk_mem_store64(tp.arena_mut(), vmem, vea, vval);
        let ea4 = mk_nat_add(tp.arena_mut(), vea, n4);
        let hi_v = mk_nat_div(tp.arena_mut(), vval, p32);
        let m1 = mk_mem_store32(tp.arena_mut(), vmem, vea, vval);
        let m2 = mk_mem_store32(tp.arena_mut(), m1, ea4, hi_v);

        let e0 = tp.inst_term(u_ld64, vec![(0, mem_ty, st_m), (1, nat, vea)]);
        // Rewrite `st_m` to `m2` inside `lo = load32 st_m ea` and `hi = load32 st_m ea4`:
        let ld32_c = tp.arena_mut().mk_const0(C_MEM_LOAD32);
        let lo_1 = { let _u352 = tp.refl(vea); tp.app2_eq(ld32_c, u_st64, _u352) };
        let hi_1 = { let _u353 = tp.refl(ea4); tp.app2_eq(ld32_c, u_st64, _u353) };

        // `load32 m2 ea4 = hi_v % p32 = hi_v` (since `v < p32 * p32` => `v / p32 < p32`!)
        let p32_ne0 = {
            let n_ne = prove_cf_neq(&mut tp, prov, num, 1u64 << 32, 0)?;
            let eq0 = tp.arena_mut().mk_eq_typed(nat, p32, nz);
            let fls = { let _u354 = { let _u785 = tp.sym(p32_n); let _u786 = tp.assume(eq0); tp.trans(_u785, _u786) }; tp.not_elim(l, n_ne, _u354) };
            tp.not_intro(l, eq0, fls)
        };
        let v_lt_p32sq = { let _u355 = { let _u787 = tp.refl(vval); tp.app2_eq(lt_c, _u787, p64_def) }; tp.eq_mp(_u355, a_h) };
        let hi_lt_p32 = { let _u356 = tp.inst_term(div_lt, vec![(0, nat, vval), (1, nat, p32), (2, nat, p32)]); tp.mp_many(l, _u356, &[p32_ne0, v_lt_p32sq]) };
        let hi_eq = { let _u357 = &[
            hi_1,
            tp.inst_term(st32_ld32, vec![(0, mem_ty, m1), (1, nat, ea4), (2, nat, hi_v)]),
            { let _u788 = tp.inst_term(mod_id, vec![(0, nat, hi_v), (1, nat, p32)]); tp.mp(l, _u788, hi_lt_p32) },
        ]; tp.trans_chain(_u357) };

        // `load32 m2 ea = load32 m1 ea = v % p32` because `ea + j < ea + 4` for `j = 0,1,2,3`!
        let lo_eq_m1 = {
            let l_m2 = tp.inst_term(u_ld32, vec![(0, mem_ty, m2), (1, nat, vea)]);
            let l_m1 = tp.inst_term(u_ld32, vec![(0, mem_ty, m1), (1, nat, vea)]);
            let lt_suc_add = ref_core_thm(core, &mut tp, num.lt_from_add_suc)?;
            let aa = ref_core_thm(core, &mut tp, prov.nat_add_assoc)?;
            let mk_byte_eq = |tp: &mut TheoryProof<'_>, j: u64| -> Result<Step, String> {
                let addr = if j == 0 {
                    vea
                } else {
                    { let _u358 = mk_nat_lit(tp.arena_mut(), j as u32); mk_nat_add(tp.arena_mut(), vea, _u358) }
                };
                let d = 4 - j - 1;
                let dt = mk_cf_num(tp.arena_mut(), d);
                let sdt = mk_nat_suc(tp.arena_mut(), dt);
                let sd_n = crate::num_lemmas::prove_cf_suc(tp, prov, num, d);
                let u4 = crate::num_lemmas::prove_cf_unary_eq_num(tp, prov, num, 4);
                let eq = if j == 0 {
                    { let _u359 = tp.refl(vea); let _u360 = { let _u789 = tp.sym(u4); tp.trans(sd_n, _u789) }; tp.app2_eq(add_c, _u359, _u360) }
                } else {
                    let jt = mk_nat_lit(tp.arena_mut(), j as u32);
                    let ju = crate::num_lemmas::prove_cf_unary_eq_num(tp, prov, num, j as u32);
                    let s1 = tp.inst_term(aa, vec![(0, nat, vea), (1, nat, jt), (2, nat, sdt)]);
                    let s2 = { let _u361 = tp.app2_eq(add_c, ju, sd_n); let _u362 = prove_cf_add(tp, prov, num, j, d + 1); tp.trans(_u361, _u362) };
                    { let _u363 = { let _u790 = tp.refl(vea); let _u791 = { let _u975 = tp.sym(u4); tp.trans(s2, _u975) }; tp.app2_eq(add_c, _u790, _u791) }; tp.trans(s1, _u363) }
                };
                let addr_lt = { let _u364 = tp.inst_term(lt_suc_add, vec![(0, nat, addr), (1, nat, dt), (2, nat, ea4)]); tp.mp(l, _u364, eq) };
                let disj = { let _u365 = { let _u792 = mk_nat_add(tp.arena_mut(), ea4, n4); mk_nat_le(tp.arena_mut(), _u792, addr) }; tp.or_intro_l(l, addr_lt, _u365) };
                let be = { let _u366 = tp.inst_term(
                        st32_out,
                        vec![(0, mem_ty, m1), (1, nat, ea4), (2, nat, hi_v), (3, nat, addr)],
                    ); tp.mp(l, _u366, disj) };
                Ok(tp.app_eq(btn_c, be))
            };
            let b0 = mk_byte_eq(&mut tp, 0)?;
            let b1 = mk_byte_eq(&mut tp, 1)?;
            let b2 = mk_byte_eq(&mut tp, 2)?;
            let b3 = mk_byte_eq(&mut tp, 3)?;
            let p8 = tp.arena_mut().mk_const0(C_POW2_8);
            let p16 = tp.arena_mut().mk_const0(C_POW2_16);
            let p24 = tp.arena_mut().mk_const0(C_POW2_24);
            let s01 = { let _u367 = { let _u793 = tp.refl(p8); tp.app2_eq(mul_c, b1, _u793) }; tp.app2_eq(add_c, b0, _u367) };
            let s23 = { let _u368 = { let _u794 = tp.refl(p16); tp.app2_eq(mul_c, b2, _u794) }; let _u369 = { let _u795 = tp.refl(p24); tp.app2_eq(mul_c, b3, _u795) }; tp.app2_eq(add_c, _u368, _u369) };
            let all_b = tp.app2_eq(add_c, s01, s23);
            { let _u370 = &[l_m2, all_b, tp.sym(l_m1)]; tp.trans_chain(_u370) }
        };
        let lo_eq = { let _u371 = &[
            lo_1,
            lo_eq_m1,
            tp.inst_term(st32_ld32, vec![(0, mem_ty, vmem), (1, nat, vea), (2, nat, vval)]),
        ]; tp.trans_chain(_u371) };

        // `(v % p32) + (v / p32) * p32 = p32 * (v / p32) + (v % p32) = v`
        let dm_i = { let _u372 = tp.inst_term(dm, vec![(0, nat, vval), (1, nat, p32)]); tp.mp(l, _u372, p32_ne0) };
        let sum_eq = { let _u373 = { let _u796 = tp.refl(p32); tp.app2_eq(mul_c, hi_eq, _u796) }; tp.app2_eq(add_c, lo_eq, _u373) };
        let hi_mul = tp.inst_term(mc, vec![(0, nat, hi_v), (1, nat, p32)]);
        let sw1 = { let _u374 = { let _u797 = mk_nat_mod(tp.arena_mut(), vval, p32); tp.refl(_u797) }; tp.app2_eq(add_c, _u374, hi_mul) };
        let sw2 = { let _u375 = vec![
                (0, nat, mk_nat_mod(tp.arena_mut(), vval, p32)),
                (1, nat, mk_nat_mul(tp.arena_mut(), p32, hi_v)),
            ]; tp.inst_term(ac, _u375) };
        let full = { let _u376 = &[e0, sum_eq, sw1, sw2, tp.conj_l(l, dm_i)]; tp.trans_chain(_u376) };
        let _ = tp.disch(l, hyp, full);
        admit_tp(core, &tp, "cf_mem_store64_load64_at")?
    };

    // Memory load extensionality lemmas (`mem_load8_ext`, `mem_load32_ext`, `mem_load64_ext`)
    let mem_load8_ext = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let mem_ty = a.ty_fun(nat, byte);
        let vm1 = a.mk_fvar(0, mem_ty);
        let vm2 = a.mk_fvar(1, mem_ty);
        let vea = a.mk_fvar(2, nat);
        let hyp = { let _u377 = a.mk_app(vm1, vea); let _u378 = a.mk_app(vm2, vea); a.mk_eq_typed(byte, _u377, _u378) };
        let mut tp = TheoryProof::new(&mut a);
        let u = ref_core_thm(core, &mut tp, mem_load8_unf)?;
        let btn_c = tp.arena_mut().mk_const0(C_BYTE_TO_NAT);
        let e1 = tp.inst_term(u, vec![(0, mem_ty, vm1), (1, nat, vea)]);
        let e2 = tp.inst_term(u, vec![(0, mem_ty, vm2), (1, nat, vea)]);
        let b_eq = { let _u379 = tp.assume(hyp); tp.app_eq(btn_c, _u379) };
        let _ = { let _u380 = { let _u798 = &[e1, b_eq, tp.sym(e2)]; tp.trans_chain(_u798) }; tp.disch(l, hyp, _u380) };
        admit_tp(core, &tp, "cf_mem_load8_ext")?
    };

    let mem_load32_ext = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let mem_ty = a.ty_fun(nat, byte);
        let vm1 = a.mk_fvar(0, mem_ty);
        let vm2 = a.mk_fvar(1, mem_ty);
        let vea = a.mk_fvar(2, nat);
        let vi = a.mk_fvar(3, nat);
        let n4 = mk_nat_lit(&mut a, 4);
        let ea4 = mk_nat_add(&mut a, vea, n4);
        let hyp = { let _u381 = { let _u799 = mk_nat_le(&mut a, vea, vi); let _u800 = { let _u976 = mk_nat_lt(&mut a, vi, ea4); let _u977 = { let _u1033 = a.mk_app(vm1, vi); let _u1034 = a.mk_app(vm2, vi); a.mk_eq_typed(byte, _u1033, _u1034) }; mk_c_imp(&mut a, _u976, _u977) }; mk_c_imp(&mut a, _u799, _u800) }; mk_c_forall(&mut a, 3, nat, _u381) };
        let mut tp = TheoryProof::new(&mut a);
        let u = ref_core_thm(core, &mut tp, mem_load32_unf)?;
        let lfa = ref_core_thm(core, &mut tp, num.le_from_add)?;
        let lt_suc_add = ref_core_thm(core, &mut tp, num.lt_from_add_suc)?;
        let lr = ref_core_thm(core, &mut tp, prov.nat_le_refl)?;
        let aa = ref_core_thm(core, &mut tp, prov.nat_add_assoc)?;
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
        let btn_c = tp.arena_mut().mk_const0(C_BYTE_TO_NAT);
        let a_h = tp.assume(hyp);
        let e1 = tp.inst_term(u, vec![(0, mem_ty, vm1), (1, nat, vea)]);
        let e2 = tp.inst_term(u, vec![(0, mem_ty, vm2), (1, nat, vea)]);

        let byte_j = |tp: &mut TheoryProof<'_>, j: u64| -> Result<Step, String> {
            let addr = if j == 0 {
                vea
            } else {
                { let _u382 = mk_nat_lit(tp.arena_mut(), j as u32); mk_nat_add(tp.arena_mut(), vea, _u382) }
            };
            let ge = if j == 0 {
                tp.inst_term(lr, vec![(0, nat, vea)])
            } else {
                let jt = mk_nat_lit(tp.arena_mut(), j as u32);
                { let _u383 = tp.inst_term(lfa, vec![(0, nat, vea), (1, nat, jt), (2, nat, addr)]); let _u384 = tp.refl(addr); tp.mp(l, _u383, _u384) }
            };
            let d = 4 - j - 1;
            let dt = mk_cf_num(tp.arena_mut(), d);
            let sdt = mk_nat_suc(tp.arena_mut(), dt);
            let sd_n = crate::num_lemmas::prove_cf_suc(tp, prov, num, d);
            let u4 = crate::num_lemmas::prove_cf_unary_eq_num(tp, prov, num, 4);
            let eq = if j == 0 {
                { let _u385 = tp.refl(vea); let _u386 = { let _u801 = tp.sym(u4); tp.trans(sd_n, _u801) }; tp.app2_eq(add_c, _u385, _u386) }
            } else {
                let jt = mk_nat_lit(tp.arena_mut(), j as u32);
                let ju = crate::num_lemmas::prove_cf_unary_eq_num(tp, prov, num, j as u32);
                let s1 = tp.inst_term(aa, vec![(0, nat, vea), (1, nat, jt), (2, nat, sdt)]);
                let s2 = { let _u387 = tp.app2_eq(add_c, ju, sd_n); let _u388 = prove_cf_add(tp, prov, num, j, d + 1); tp.trans(_u387, _u388) };
                { let _u389 = { let _u802 = tp.refl(vea); let _u803 = { let _u978 = tp.sym(u4); tp.trans(s2, _u978) }; tp.app2_eq(add_c, _u802, _u803) }; tp.trans(s1, _u389) }
            };
            let lt = { let _u390 = tp.inst_term(lt_suc_add, vec![(0, nat, addr), (1, nat, dt), (2, nat, ea4)]); tp.mp(l, _u390, eq) };
            Ok({ let _u391 = { let _u804 = tp.forall_elim(l, a_h, addr); tp.mp_many(l, _u804, &[ge, lt]) }; tp.app_eq(btn_c, _u391) })
        };
        let b0 = byte_j(&mut tp, 0)?;
        let b1 = byte_j(&mut tp, 1)?;
        let b2 = byte_j(&mut tp, 2)?;
        let b3 = byte_j(&mut tp, 3)?;
        let p8 = tp.arena_mut().mk_const0(C_POW2_8);
        let p16 = tp.arena_mut().mk_const0(C_POW2_16);
        let p24 = tp.arena_mut().mk_const0(C_POW2_24);
        let s01 = { let _u392 = { let _u805 = tp.refl(p8); tp.app2_eq(mul_c, b1, _u805) }; tp.app2_eq(add_c, b0, _u392) };
        let s23 = { let _u393 = { let _u806 = tp.refl(p16); tp.app2_eq(mul_c, b2, _u806) }; let _u394 = { let _u807 = tp.refl(p24); tp.app2_eq(mul_c, b3, _u807) }; tp.app2_eq(add_c, _u393, _u394) };
        let mid = tp.app2_eq(add_c, s01, s23);
        let _ = { let _u395 = { let _u808 = &[e1, mid, tp.sym(e2)]; tp.trans_chain(_u808) }; tp.disch(l, hyp, _u395) };
        admit_tp(core, &tp, "cf_mem_load32_ext")?
    };

    let mem_load64_ext = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let mem_ty = a.ty_fun(nat, byte);
        let vm1 = a.mk_fvar(0, mem_ty);
        let vm2 = a.mk_fvar(1, mem_ty);
        let vea = a.mk_fvar(2, nat);
        let vi = a.mk_fvar(3, nat);
        let n4 = mk_nat_lit(&mut a, 4);
        let n8 = mk_nat_lit(&mut a, 8);
        let ea4 = mk_nat_add(&mut a, vea, n4);
        let ea8 = mk_nat_add(&mut a, vea, n8);
        let hyp = { let _u396 = { let _u809 = mk_nat_le(&mut a, vea, vi); let _u810 = { let _u979 = mk_nat_lt(&mut a, vi, ea8); let _u980 = { let _u1035 = a.mk_app(vm1, vi); let _u1036 = a.mk_app(vm2, vi); a.mk_eq_typed(byte, _u1035, _u1036) }; mk_c_imp(&mut a, _u979, _u980) }; mk_c_imp(&mut a, _u809, _u810) }; mk_c_forall(&mut a, 3, nat, _u396) };
        let mut tp = TheoryProof::new(&mut a);
        let u64 = ref_core_thm(core, &mut tp, mem_load64_unf)?;
        let ext32 = ref_core_thm(core, &mut tp, mem_load32_ext)?;
        let lfa = ref_core_thm(core, &mut tp, num.le_from_add)?;
        let ltl = ref_core_thm(core, &mut tp, prov.nat_lt_le_trans)?;
        let ltr = ref_core_thm(core, &mut tp, prov.nat_le_trans)?;
        let aa = ref_core_thm(core, &mut tp, prov.nat_add_assoc)?;
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let p32 = tp.arena_mut().mk_const0(C_POW2_32);

        let a_h = tp.assume(hyp);
        let ea44_eq_ea8 = {
            let s1 = tp.inst_term(aa, vec![(0, nat, vea), (1, nat, n4), (2, nat, n4)]);
            let u4 = crate::num_lemmas::prove_cf_unary_eq_num(&mut tp, prov, num, 4);
            let u8 = crate::num_lemmas::prove_cf_unary_eq_num(&mut tp, prov, num, 8);
            let s44 = { let _u397 = tp.app2_eq(add_c, u4, u4); let _u398 = prove_cf_add(&mut tp, prov, num, 4, 4); tp.trans(_u397, _u398) };
            { let _u399 = { let _u811 = tp.refl(vea); let _u812 = { let _u981 = tp.sym(u8); tp.trans(s44, _u981) }; tp.app2_eq(add_c, _u811, _u812) }; tp.trans(s1, _u399) }
        };
        let ea_le_ea4 = { let _u400 = tp.inst_term(lfa, vec![(0, nat, vea), (1, nat, n4), (2, nat, ea4)]); let _u401 = tp.refl(ea4); tp.mp(l, _u400, _u401) };
        let ea4_le_ea8 = {
            let ea44 = mk_nat_add(tp.arena_mut(), ea4, n4);
            let le1 = { let _u402 = tp.inst_term(lfa, vec![(0, nat, ea4), (1, nat, n4), (2, nat, ea44)]); let _u403 = tp.refl(ea44); tp.mp(l, _u402, _u403) };
            let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
            { let _u404 = { let _u813 = tp.refl(ea4); tp.app2_eq(le_c, _u813, ea44_eq_ea8) }; tp.eq_mp(_u404, le1) }
        };
        let lo_h = {
            let h1 = mk_nat_le(tp.arena_mut(), vea, vi);
            let h2 = mk_nat_lt(tp.arena_mut(), vi, ea4);
            let lt8 = { let _u405 = tp.inst_term(ltl, vec![(0, nat, vi), (1, nat, ea4), (2, nat, ea8)]); let _u406 = &[tp.assume(h2), ea4_le_ea8]; tp.mp_many(l, _u405, _u406) };
            let eq = { let _u407 = tp.forall_elim(l, a_h, vi); let _u408 = &[tp.assume(h1), lt8]; tp.mp_many(l, _u407, _u408) };
            { let _u409 = tp.disch_many(l, &[h1, h2], eq); tp.forall_intro(l, 3, nat, _u409) }
        };
        let hi_h = {
            let h1 = mk_nat_le(tp.arena_mut(), ea4, vi);
            let h2 = { let _u410 = mk_nat_add(tp.arena_mut(), ea4, n4); mk_nat_lt(tp.arena_mut(), vi, _u410) };
            let ge = { let _u411 = tp.inst_term(ltr, vec![(0, nat, vea), (1, nat, ea4), (2, nat, vi)]); let _u412 = &[ea_le_ea4, tp.assume(h1)]; tp.mp_many(l, _u411, _u412) };
            let lt8 = { let _u413 = { let _u814 = tp.refl(vi); tp.app2_eq(lt_c, _u814, ea44_eq_ea8) }; let _u414 = tp.assume(h2); tp.eq_mp(_u413, _u414) };
            let eq = { let _u415 = tp.forall_elim(l, a_h, vi); tp.mp_many(l, _u415, &[ge, lt8]) };
            { let _u416 = tp.disch_many(l, &[h1, h2], eq); tp.forall_intro(l, 3, nat, _u416) }
        };
        let lo_eq = { let _u417 = tp.inst_term(ext32, vec![(0, mem_ty, vm1), (1, mem_ty, vm2), (2, nat, vea)]); tp.mp(l, _u417, lo_h) };
        let hi_eq = { let _u418 = tp.inst_term(ext32, vec![(0, mem_ty, vm1), (1, mem_ty, vm2), (2, nat, ea4)]); tp.mp(l, _u418, hi_h) };
        let e1 = tp.inst_term(u64, vec![(0, mem_ty, vm1), (1, nat, vea)]);
        let e2 = tp.inst_term(u64, vec![(0, mem_ty, vm2), (1, nat, vea)]);
        let mid = { let _u419 = { let _u815 = tp.refl(p32); tp.app2_eq(mul_c, hi_eq, _u815) }; tp.app2_eq(add_c, lo_eq, _u419) };
        let _ = { let _u420 = { let _u816 = &[e1, mid, tp.sym(e2)]; tp.trans_chain(_u816) }; tp.disch(l, hyp, _u420) };
        admit_tp(core, &tp, "cf_mem_load64_ext")?
    };

    // `mem_store64_load64_disjoint`:
    // `⊢ (addr + 8 <= ea \/ ea + 8 <= addr) ==> C_MEM_LOAD64 (C_MEM_STORE64 m ea v) addr = C_MEM_LOAD64 m addr`
    let mem_store64_load64_disjoint = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let mem_ty = a.ty_fun(nat, byte);
        let vmem = a.mk_fvar(0, mem_ty);
        let vea = a.mk_fvar(1, nat);
        let vval = a.mk_fvar(2, nat);
        let vaddr = a.mk_fvar(3, nat);
        let vi = a.mk_fvar(4, nat);
        let n8 = mk_nat_lit(&mut a, 8);
        let addr8 = mk_nat_add(&mut a, vaddr, n8);
        let ea8 = mk_nat_add(&mut a, vea, n8);
        let h_l = mk_nat_le(&mut a, addr8, vea);
        let h_r = mk_nat_le(&mut a, ea8, vaddr);
        let hyp = mk_c_or(&mut a, h_l, h_r);
        let mut tp = TheoryProof::new(&mut a);
        let ext64 = ref_core_thm(core, &mut tp, mem_load64_ext)?;
        let st_out = ref_core_thm(core, &mut tp, mem_store64_outside)?;
        let ltl = ref_core_thm(core, &mut tp, prov.nat_lt_le_trans)?;
        let ltr = ref_core_thm(core, &mut tp, prov.nat_le_trans)?;
        let a_h = tp.assume(hyp);
        let st_m = mk_mem_store64(tp.arena_mut(), vmem, vea, vval);

        let h1 = mk_nat_le(tp.arena_mut(), vaddr, vi);
        let h2 = mk_nat_lt(tp.arena_mut(), vi, addr8);
        let a1 = tp.assume(h1);
        let a2 = tp.assume(h2);
        let c1 = {
            let al = tp.assume(h_l);
            let lt_ea = { let _u421 = tp.inst_term(ltl, vec![(0, nat, vi), (1, nat, addr8), (2, nat, vea)]); tp.mp_many(l, _u421, &[a2, al]) };
            let disj = { let _u422 = mk_nat_le(tp.arena_mut(), ea8, vi); tp.or_intro_l(l, lt_ea, _u422) };
            tp.disch(l, h_l, disj)
        };
        let c2 = {
            let ar = tp.assume(h_r);
            let ge_ea8 = { let _u423 = tp.inst_term(ltr, vec![(0, nat, ea8), (1, nat, vaddr), (2, nat, vi)]); tp.mp_many(l, _u423, &[ar, a1]) };
            let disj = { let _u424 = mk_nat_lt(tp.arena_mut(), vi, vea); tp.or_intro_r(l, _u424, ge_ea8) };
            tp.disch(l, h_r, disj)
        };
        let out_disj = tp.or_elim(l, a_h, c1, c2);
        let byte_eq = { let _u425 = tp.inst_term(
                st_out,
                vec![(0, mem_ty, vmem), (1, nat, vea), (2, nat, vval), (3, nat, vi)],
            ); tp.mp(l, _u425, out_disj) };
        let all_i = { let _u426 = tp.disch_many(l, &[h1, h2], byte_eq); tp.forall_intro(l, 4, nat, _u426) };
        let done = { let _u427 = tp.inst_term(ext64, vec![(0, mem_ty, st_m), (1, mem_ty, vmem), (2, nat, vaddr)]); tp.mp(l, _u427, all_i) };
        let _ = tp.disch(l, hyp, done);
        admit_tp(core, &tp, "cf_mem_store64_load64_disjoint")?
    };

    // ------------------------------------------------------------------------
    // Part D: `pack_env`, `vm_init_state`, & `vm_run_spec_from_safe`
    // ------------------------------------------------------------------------
    let init_state_unf = admit_unfold_kernel_const(
        core,
        C_VM_INIT_STATE,
        |a| vec![ty_bytes_v2(a)],
        register_cf_vm_sigs,
        "cf_init_state_unf",
    )?;
    let bytes_len_def = lookup_const_def_thm(core, C_BYTES_LEN, &mut TheoryArena::new())?.0;
    let enc_le32_unf = admit_unfold_kernel_const(
        core,
        C_ENC_LE32,
        |a| vec![ty_nat(a)],
        register_cf_vm_sigs,
        "cf_enc_le32_unf",
    )?;
    let bnil_def = lookup_const_def_thm(core, C_BNIL, &mut TheoryArena::new())?.0;
    let bcons_unf = admit_unfold_kernel_const(
        core,
        C_BCONS,
        |a| vec![ty_byte(a), ty_bytes_v2(a)],
        register_cf_vm_sigs,
        "cf_bcons_unf",
    )?;

    // `list_len_append`: `⊢ C_LIST_LEN['0] (xs ++ ys) = C_LIST_LEN['0] xs + C_LIST_LEN['0] ys`
    let list_len_append = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let tv0 = a.ty_var(0);
        let nat = ty_nat(&mut a);
        let l0 = ty_list(&mut a, tv0);
        let vxs = a.mk_fvar(0, l0);
        let vys = a.mk_fvar(1, l0);
        let vh = a.mk_fvar(2, tv0);
        let vt = a.mk_fvar(3, l0);
        let pred = { let _u428 = { let _u817 = { let _u982 = mk_append(&mut a, tv0, vxs, vys); mk_list_len(&mut a, tv0, _u982) }; let _u818 = { let _u983 = mk_list_len(&mut a, tv0, vxs); let _u984 = mk_list_len(&mut a, tv0, vys); mk_nat_add(&mut a, _u983, _u984) }; a.mk_eq_typed(nat, _u817, _u818) }; mk_lam(&mut a, 0, l0, _u428) };
        let mut tp = TheoryProof::new(&mut a);
        let ln = ref_core_thm(core, &mut tp, prov.list_len_nil)?;
        let lc = ref_core_thm(core, &mut tp, prov.list_len_cons)?;
        let az = ref_core_thm(core, &mut tp, prov.nat_add_zero)?;
        let as_r = ref_core_thm(core, &mut tp, prov.nat_add_suc)?;
        let len_c = tp.arena_mut().mk_const(C_LIST_LEN, vec![tv0]);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
        let nil = mk_nil(tp.arena_mut(), tv0);

        let pz = {
            let s1 = { let _u429 = append_nil_step(&mut tp, nl, tv0, vys); tp.app_eq(len_c, _u429) };
            let ly = mk_list_len(tp.arena_mut(), tv0, vys);
            let r1 = { let _u430 = tp.refl(ly); tp.app2_eq(add_c, ln, _u430) };
            let r2 = tp.inst_term(az, vec![(0, nat, ly)]);
            let eq = { let _u431 = { let _u819 = tp.trans(r1, r2); tp.sym(_u819) }; tp.trans(s1, _u431) };
            { let _u432 = tp.beta(pred, nil); tp.eq_mp_rev(_u432, eq) }
        };
        let pt_app = tp.arena_mut().mk_app(pred, vt);
        let ih = { let _u433 = tp.beta(pred, vt); let _u434 = tp.assume(pt_app); tp.eq_mp(_u433, _u434) };
        let cons_ht = mk_cons(tp.arena_mut(), tv0, vh, vt);
        let s1 = { let _u435 = append_cons_step(&mut tp, nl, tv0, vh, vt, vys); tp.app_eq(len_c, _u435) };
        let s2 = { let _u436 = vec![(0, tv0, vh), (1, l0, mk_append(tp.arena_mut(), tv0, vt, vys))]; tp.inst_term(lc, _u436) };
        let s3 = tp.app_eq(suc_c, ih);
        let lt = mk_list_len(tp.arena_mut(), tv0, vt);
        let ly = mk_list_len(tp.arena_mut(), tv0, vys);
        let r1 = { let _u437 = tp.inst_term(lc, vec![(0, tv0, vh), (1, l0, vt)]); let _u438 = tp.refl(ly); tp.app2_eq(add_c, _u437, _u438) };
        let r2 = tp.inst_term(as_r, vec![(0, nat, lt), (1, nat, ly)]);
        let eq = { let _u439 = &[s1, s2, s3, { let _u820 = tp.trans(r1, r2); tp.sym(_u820) }]; tp.trans_chain(_u439) };
        let p_ht = { let _u440 = tp.beta(pred, cons_ht); tp.eq_mp_rev(_u440, eq) };
        let step_all = { let _u441 = tp.disch(l, pt_app, p_ht); tp.forall_intro_many(l, &[(2, tv0), (3, l0)], _u441) };
        let all_xs = list_induction_step(&mut tp, nl, tv0, pred, pz, step_all);
        let _ = tp.forall_elim(l, all_xs, vxs);
        admit_tp(core, &tp, "cf_list_len_append")?
    };

    // `list_nth_append_l`: `⊢ i < C_LIST_LEN xs ==> C_LIST_NTH (xs ++ ys) i = C_LIST_NTH xs i`
    let list_nth_append_l = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let tv0 = a.ty_var(0);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let l0 = ty_list(&mut a, tv0);
        let opt = ty_pair(&mut a, b, tv0);
        let vxs = a.mk_fvar(0, l0);
        let vys = a.mk_fvar(1, l0);
        let vi = a.mk_fvar(2, nat);
        let vh = a.mk_fvar(3, tv0);
        let vt = a.mk_fvar(4, l0);
        let vm = a.mk_fvar(5, nat);
        let nz = mk_nat_zero(&mut a);
        let pred = { let _u442 = { let _u821 = { let _u985 = { let _u1037 = mk_list_len(&mut a, tv0, vxs); mk_nat_lt(&mut a, vi, _u1037) }; let _u986 = { let _u1038 = { let _u1048 = mk_append(&mut a, tv0, vxs, vys); mk_list_nth(&mut a, tv0, _u1048, vi) }; let _u1039 = mk_list_nth(&mut a, tv0, vxs, vi); a.mk_eq_typed(opt, _u1038, _u1039) }; mk_c_imp(&mut a, _u985, _u986) }; mk_c_forall(&mut a, 2, nat, _u821) }; mk_lam(&mut a, 0, l0, _u442) };
        let mut tp = TheoryProof::new(&mut a);
        let ln = ref_core_thm(core, &mut tp, prov.list_len_nil)?;
        let lc = ref_core_thm(core, &mut tp, prov.list_len_cons)?;
        let n0 = ref_core_thm(core, &mut tp, prov.list_nth_zero)?;
        let ns = ref_core_thm(core, &mut tp, prov.list_nth_suc)?;
        let nlt0 = ref_core_thm(core, &mut tp, prov.nat_not_lt_zero)?;
        let lsi = ref_core_thm(core, &mut tp, prov.nat_lt_suc_iff)?;
        let ltu = admit_unfold_kernel_const(core, C_NAT_LT, |a| vec![ty_nat(a), ty_nat(a)], register_cf_vm_sigs, "cf_nat_lt_unf")?;
        let ltu_r = ref_core_thm(core, &mut tp, ltu)?;
        let nc = ref_core_thm(core, &mut tp, nat_cases)?;
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let nth_c = tp.arena_mut().mk_const(C_LIST_NTH, vec![tv0]);
        let nil = mk_nil(tp.arena_mut(), tv0);

        let pz = {
            let h = { let _u443 = mk_list_len(tp.arena_mut(), tv0, nil); mk_nat_lt(tp.arena_mut(), vi, _u443) };
            let g_lhs = { let _u444 = mk_append(tp.arena_mut(), tv0, nil, vys); mk_list_nth(tp.arena_mut(), tv0, _u444, vi) };
            let g_rhs = mk_list_nth(tp.arena_mut(), tv0, nil, vi);
            let g = tp.arena_mut().mk_eq_typed(opt, g_lhs, g_rhs);
            let i_lt_0 = { let _u445 = { let _u822 = tp.refl(vi); tp.app2_eq(lt_c, _u822, ln) }; let _u446 = tp.assume(h); tp.eq_mp(_u445, _u446) };
            let fls = { let _u447 = tp.inst_term(nlt0, vec![(0, nat, vi)]); tp.not_elim(l, _u447, i_lt_0) };
            let all = { let _u448 = { let _u823 = tp.false_elim(l, fls, g); tp.disch(l, h, _u823) }; tp.forall_intro(l, 2, nat, _u448) };
            { let _u449 = tp.beta(pred, nil); tp.eq_mp_rev(_u449, all) }
        };
        let pt_app = tp.arena_mut().mk_app(pred, vt);
        let ih = { let _u450 = tp.beta(pred, vt); let _u451 = tp.assume(pt_app); tp.eq_mp(_u450, _u451) };
        let cons_ht = mk_cons(tp.arena_mut(), tv0, vh, vt);
        let h = { let _u452 = mk_list_len(tp.arena_mut(), tv0, cons_ht); mk_nat_lt(tp.arena_mut(), vi, _u452) };
        let g_lhs = { let _u453 = mk_append(tp.arena_mut(), tv0, cons_ht, vys); mk_list_nth(tp.arena_mut(), tv0, _u453, vi) };
        let g_rhs = mk_list_nth(tp.arena_mut(), tv0, cons_ht, vi);
        let g = tp.arena_mut().mk_eq_typed(opt, g_lhs, g_rhs);
        let a_h = tp.assume(h);
        let app_eq = append_cons_step(&mut tp, nl, tv0, vh, vt, vys);
        let tv_app = mk_append(tp.arena_mut(), tv0, vt, vys);

        let i_eq_0 = tp.arena_mut().mk_eq_typed(nat, vi, nz);
        let br0 = {
            let ai0 = tp.assume(i_eq_0);
            let l1 = tp.app2_eq(nth_c, app_eq, ai0);
            let l2 = tp.inst_term(n0, vec![(0, tv0, vh), (1, l0, tv_app)]);
            let r1 = { let _u454 = tp.refl(cons_ht); tp.app2_eq(nth_c, _u454, ai0) };
            let r2 = tp.inst_term(n0, vec![(0, tv0, vh), (1, l0, vt)]);
            { let _u455 = { let _u824 = &[l1, l2, { let _u987 = tp.trans(r1, r2); tp.sym(_u987) }]; tp.trans_chain(_u824) }; tp.disch(l, i_eq_0, _u455) }
        };
        let sm = mk_nat_suc(tp.arena_mut(), vm);
        let i_eq_sm = tp.arena_mut().mk_eq_typed(nat, vi, sm);
        let brs = {
            let aism = tp.assume(i_eq_sm);
            let sm_lt_sl = { let _u456 = { let _u825 = tp.inst_term(lc, vec![(0, tv0, vh), (1, l0, vt)]); tp.app2_eq(lt_c, aism, _u825) }; tp.eq_mp(_u456, a_h) };
            let lt_len = mk_list_len(tp.arena_mut(), tv0, vt);
            let sm_le_l = { let _u457 = tp.inst_term(lsi, vec![(0, nat, sm), (1, nat, lt_len)]); tp.eq_mp(_u457, sm_lt_sl) };
            let m_lt_l = { let _u458 = tp.inst_term(ltu_r, vec![(0, nat, vm), (1, nat, lt_len)]); tp.eq_mp_rev(_u458, sm_le_l) };
            let ih_m = { let _u459 = tp.forall_elim(l, ih, vm); tp.mp(l, _u459, m_lt_l) };
            let l1 = tp.app2_eq(nth_c, app_eq, aism);
            let l2 = tp.inst_term(ns, vec![(0, tv0, vh), (1, l0, tv_app), (2, nat, vm)]);
            let r1 = { let _u460 = tp.refl(cons_ht); tp.app2_eq(nth_c, _u460, aism) };
            let r2 = tp.inst_term(ns, vec![(0, tv0, vh), (1, l0, vt), (2, nat, vm)]);
            let eq = { let _u461 = &[l1, l2, ih_m, { let _u826 = tp.trans(r1, r2); tp.sym(_u826) }]; tp.trans_chain(_u461) };
            { let _u462 = tp.disch(l, i_eq_sm, eq); tp.forall_intro(l, 5, nat, _u462) }
        };
        let eq_i = { let _u463 = tp.inst_term(nc, vec![(0, nat, vi), (1, b, g)]); tp.mp_many(l, _u463, &[br0, brs]) };
        let all_i = { let _u464 = tp.disch(l, h, eq_i); tp.forall_intro(l, 2, nat, _u464) };
        let p_ht = { let _u465 = tp.beta(pred, cons_ht); tp.eq_mp_rev(_u465, all_i) };
        let step_all = { let _u466 = tp.disch(l, pt_app, p_ht); tp.forall_intro_many(l, &[(3, tv0), (4, l0)], _u466) };
        let all_xs = list_induction_step(&mut tp, nl, tv0, pred, pz, step_all);
        let _ = { let _u467 = tp.forall_elim(l, all_xs, vxs); tp.forall_elim(l, _u467, vi) };
        admit_tp(core, &tp, "cf_list_nth_append_l")?
    };

    // `list_nth_append_r`: `⊢ C_LIST_NTH (xs ++ ys) (C_LIST_LEN xs + i) = C_LIST_NTH ys i`
    let list_nth_append_r = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let tv0 = a.ty_var(0);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let l0 = ty_list(&mut a, tv0);
        let opt = ty_pair(&mut a, b, tv0);
        let vxs = a.mk_fvar(0, l0);
        let vys = a.mk_fvar(1, l0);
        let vi = a.mk_fvar(2, nat);
        let vh = a.mk_fvar(3, tv0);
        let vt = a.mk_fvar(4, l0);
        let pred = { let _u468 = { let _u827 = { let _u988 = mk_append(&mut a, tv0, vxs, vys); let _u989 = { let _u1040 = mk_list_len(&mut a, tv0, vxs); mk_nat_add(&mut a, _u1040, vi) }; mk_list_nth(&mut a, tv0, _u988, _u989) }; let _u828 = mk_list_nth(&mut a, tv0, vys, vi); a.mk_eq_typed(opt, _u827, _u828) }; mk_lam(&mut a, 0, l0, _u468) };
        let mut tp = TheoryProof::new(&mut a);
        let ln = ref_core_thm(core, &mut tp, prov.list_len_nil)?;
        let lc = ref_core_thm(core, &mut tp, prov.list_len_cons)?;
        let ns = ref_core_thm(core, &mut tp, prov.list_nth_suc)?;
        let az = ref_core_thm(core, &mut tp, prov.nat_add_zero)?;
        let as_r = ref_core_thm(core, &mut tp, prov.nat_add_suc)?;
        let nth_c = tp.arena_mut().mk_const(C_LIST_NTH, vec![tv0]);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let nil = mk_nil(tp.arena_mut(), tv0);

        let pz = {
            let e_xs = append_nil_step(&mut tp, nl, tv0, vys);
            let e_idx = { let _u469 = { let _u829 = tp.refl(vi); tp.app2_eq(add_c, ln, _u829) }; let _u470 = tp.inst_term(az, vec![(0, nat, vi)]); tp.trans(_u469, _u470) };
            let eq = tp.app2_eq(nth_c, e_xs, e_idx);
            { let _u471 = tp.beta(pred, nil); tp.eq_mp_rev(_u471, eq) }
        };
        let pt_app = tp.arena_mut().mk_app(pred, vt);
        let ih = { let _u472 = tp.beta(pred, vt); let _u473 = tp.assume(pt_app); tp.eq_mp(_u472, _u473) };
        let cons_ht = mk_cons(tp.arena_mut(), tv0, vh, vt);
        let e_xs = append_cons_step(&mut tp, nl, tv0, vh, vt, vys);
        let lt = mk_list_len(tp.arena_mut(), tv0, vt);
        let e_idx = { let _u474 = { let _u830 = tp.inst_term(lc, vec![(0, tv0, vh), (1, l0, vt)]); let _u831 = tp.refl(vi); tp.app2_eq(add_c, _u830, _u831) }; let _u475 = tp.inst_term(as_r, vec![(0, nat, lt), (1, nat, vi)]); tp.trans(_u474, _u475) };
        let s1 = tp.app2_eq(nth_c, e_xs, e_idx);
        let tv_app = mk_append(tp.arena_mut(), tv0, vt, vys);
        let s2 = { let _u476 = vec![(0, tv0, vh), (1, l0, tv_app), (2, nat, mk_nat_add(tp.arena_mut(), lt, vi))]; tp.inst_term(ns, _u476) };
        let eq = tp.trans_chain(&[s1, s2, ih]);
        let p_ht = { let _u477 = tp.beta(pred, cons_ht); tp.eq_mp_rev(_u477, eq) };
        let step_all = { let _u478 = tp.disch(l, pt_app, p_ht); tp.forall_intro_many(l, &[(3, tv0), (4, l0)], _u478) };
        let all_xs = list_induction_step(&mut tp, nl, tv0, pred, pz, step_all);
        let _ = tp.forall_elim(l, all_xs, vxs);
        admit_tp(core, &tp, "cf_list_nth_append_r")?
    };

    // `enc_le32_len`: `⊢ C_BYTES_LEN (C_ENC_LE32 n) = num 4`
    let enc_le32_len = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let byte = ty_byte(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let nat = ty_nat(&mut a);
        let vn = a.mk_fvar(0, nat);
        let mut tp = TheoryProof::new(&mut a);
        let bl_d = ref_core_thm(core, &mut tp, bytes_len_def)?;
        let eu = ref_core_thm(core, &mut tp, enc_le32_unf)?;
        let bnil_d = ref_core_thm(core, &mut tp, bnil_def)?;
        let bcons_u = ref_core_thm(core, &mut tp, bcons_unf)?;
        let ln = { let _u479 = ref_core_thm(core, &mut tp, prov.list_len_nil)?; tp.inst_type(_u479, vec![(0, byte)]) };
        let lc = { let _u480 = ref_core_thm(core, &mut tp, prov.list_len_cons)?; tp.inst_type(_u480, vec![(0, byte)]) };
        let len_c = tp.arena_mut().mk_const(C_LIST_LEN, vec![byte]);
        let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);

        let e0 = tp.mk_comb(bl_d, eu);
        // Unfold the 4 nested `C_BCONS` and final `C_BNIL`
        let (_, _, rhs_app) = dest_eq_res(&tp, e0.concl, "enc32 len")?;
        let (_, mut cur_xs) = dest_app_res(&tp, rhs_app, "enc32 xs")?;
        let mut bs = Vec::with_capacity(4);
        let mut tails = Vec::with_capacity(4);
        for _ in 0..4 {
            let (p1, tail) = dest_app_res(&tp, cur_xs, "bcons tail")?;
            let (_, b_tm) = dest_app_res(&tp, p1, "bcons head")?;
            bs.push(b_tm);
            tails.push(tail);
            cur_xs = tail;
        }
        // Build `C_LIST_LEN cur_xs = 0` then wrap 4 `C_BCONS` -> `SUC^4 0 = num 4`
        let mut len_eq = { let _u481 = tp.app_eq(len_c, bnil_d); tp.trans(_u481, ln) };
        for idx in (0..4usize).rev() {
            let b_tm = bs[idx];
            let tail = tails[idx];
            let bc = tp.inst_term(bcons_u, vec![(0, byte, b_tm), (1, bytes, tail)]);
            let s1 = tp.app_eq(len_c, bc);
            let s2 = tp.inst_term(lc, vec![(0, byte, b_tm), (1, bytes, tail)]);
            let s3 = tp.app_eq(suc_c, len_eq);
            len_eq = tp.trans_chain(&[s1, s2, s3]);
        }
        let u4 = crate::num_lemmas::prove_cf_unary_eq_num(&mut tp, prov, num, 4);
        let _ = tp.trans_chain(&[e0, len_eq, u4]);
        let _ = vn;
        admit_tp(core, &tp, "cf_enc_le32_len")?
    };

    // `pack_env_len`: `⊢ C_BYTES_LEN h = C_N128 ==> C_BYTES_LEN (C_PACK_ENV h p c) = (num 136 + C_BYTES_LEN p) + C_BYTES_LEN c`
    let pack_env_len = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let byte = ty_byte(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let nat = ty_nat(&mut a);
        let vh = a.mk_fvar(0, bytes);
        let vp = a.mk_fvar(1, bytes);
        let vc = a.mk_fvar(2, bytes);
        let bl_c = a.mk_const0(C_BYTES_LEN);
        let n128 = a.mk_const0(C_N128);
        let hyp = { let _u482 = a.mk_app(bl_c, vh); a.mk_eq_typed(nat, _u482, n128) };
        let mut tp = TheoryProof::new(&mut a);
        let bl_d = ref_core_thm(core, &mut tp, bytes_len_def)?;
        let pk_u = ref_core_thm(core, &mut tp, chkvm.pack_env_unfold)?;
        let lla = { let _u483 = ref_core_thm(core, &mut tp, list_len_append)?; tp.inst_type(_u483, vec![(0, byte)]) };
        let e32l = ref_core_thm(core, &mut tp, enc_le32_len)?;
        let n128_eq = ref_core_thm(core, &mut tp, num.n128_eq_num)?;
        let aa = ref_core_thm(core, &mut tp, prov.nat_add_assoc)?;
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);

        let a_h = tp.assume(hyp);
        let len_p = tp.arena_mut().mk_app(bl_c, vp);
        let len_c = tp.arena_mut().mk_app(bl_c, vc);
        let ep = mk_enc_le32(tp.arena_mut(), len_p);
        let ec = mk_enc_le32(tp.arena_mut(), len_c);
        let t1 = mk_append(tp.arena_mut(), byte, vp, vc);
        let t2 = mk_append(tp.arena_mut(), byte, ec, t1);
        let t3 = mk_append(tp.arena_mut(), byte, ep, t2);

        let bl_eq = |tp: &mut TheoryProof<'_>, x: TermId| { let _u484 = tp.refl(x); tp.mk_comb(bl_d, _u484) };
        let e0 = tp.mk_comb(bl_d, pk_u);
        let s1 = tp.inst_term(lla, vec![(0, bytes, vh), (1, bytes, t3)]);
        let s2 = tp.inst_term(lla, vec![(0, bytes, ep), (1, bytes, t2)]);
        let s3 = tp.inst_term(lla, vec![(0, bytes, ec), (1, bytes, t1)]);
        let s4 = tp.inst_term(lla, vec![(0, bytes, vp), (1, bytes, vc)]);

        // Convert `C_LIST_LEN` back to `C_BYTES_LEN` on `h, ep, ec, p, c`
        let h_128 = { let _u485 = &[{ let _u832 = bl_eq(&mut tp, vh); tp.sym(_u832) }, a_h, n128_eq]; tp.trans_chain(_u485) };
        let ep_4 = { let _u486 = { let _u833 = bl_eq(&mut tp, ep); tp.sym(_u833) }; let _u487 = tp.inst_term(e32l, vec![(0, nat, len_p)]); tp.trans(_u486, _u487) };
        let ec_4 = { let _u488 = { let _u834 = bl_eq(&mut tp, ec); tp.sym(_u834) }; let _u489 = tp.inst_term(e32l, vec![(0, nat, len_c)]); tp.trans(_u488, _u489) };
        let lp_eq = { let _u490 = bl_eq(&mut tp, vp); tp.sym(_u490) };
        let lc_eq = { let _u491 = bl_eq(&mut tp, vc); tp.sym(_u491) };

        let step_pc = { let _u492 = tp.app2_eq(add_c, lp_eq, lc_eq); tp.trans(s4, _u492) };
        let step_ec = { let _u493 = tp.app2_eq(add_c, ec_4, step_pc); tp.trans(s3, _u493) };
        let step_ep = { let _u494 = tp.app2_eq(add_c, ep_4, step_ec); tp.trans(s2, _u494) };
        let step_h = { let _u495 = tp.app2_eq(add_c, h_128, step_ep); tp.trans(s1, _u495) };
        let raw = tp.trans(e0, step_h);
        // `raw`: `len(pack_env) = num 128 + (num 4 + (num 4 + (len p + len c)))`
        let n128_tm = mk_cf_num(tp.arena_mut(), 128);
        let n4_tm = mk_cf_num(tp.arena_mut(), 4);
        let n132_tm = mk_cf_num(tp.arena_mut(), 132);
        let n136_tm = mk_cf_num(tp.arena_mut(), 136);
        let p_plus_c = mk_nat_add(tp.arena_mut(), len_p, len_c);
        let a1 = { let _u496 = { let _u835 = vec![(0, nat, n128_tm), (1, nat, n4_tm), (2, nat, mk_nat_add(tp.arena_mut(), n4_tm, p_plus_c))]; tp.inst_term(aa, _u835) }; tp.sym(_u496) };
        let a2 = { let _u497 = prove_cf_add(&mut tp, prov, num, 128, 4); let _u498 = { let _u836 = mk_nat_add(tp.arena_mut(), n4_tm, p_plus_c); tp.refl(_u836) }; tp.app2_eq(add_c, _u497, _u498) };
        let a3 = { let _u499 = tp.inst_term(aa, vec![(0, nat, n132_tm), (1, nat, n4_tm), (2, nat, p_plus_c)]); tp.sym(_u499) };
        let a4 = { let _u500 = prove_cf_add(&mut tp, prov, num, 132, 4); let _u501 = tp.refl(p_plus_c); tp.app2_eq(add_c, _u500, _u501) };
        let a5 = { let _u502 = tp.inst_term(aa, vec![(0, nat, n136_tm), (1, nat, len_p), (2, nat, len_c)]); tp.sym(_u502) };
        let _ = { let _u503 = tp.trans_chain(&[raw, a1, a2, a3, a4, a5]); tp.disch(l, hyp, _u503) };
        admit_tp(core, &tp, "cf_pack_env_len")?
    };

    // Helper: `pack_env_nth_after_h`:
    // `⊢ C_BYTES_LEN h = C_N128 ==> C_LIST_NTH (C_PACK_ENV h p c) (num 128 + k) = C_LIST_NTH (enc_le32 (len p) ++ (enc_le32 (len c) ++ (p ++ c))) k`
    let pack_env_nth_after_h = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let byte = ty_byte(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let nat = ty_nat(&mut a);
        let vh = a.mk_fvar(0, bytes);
        let vp = a.mk_fvar(1, bytes);
        let vc = a.mk_fvar(2, bytes);
        let vk = a.mk_fvar(3, nat);
        let bl_c = a.mk_const0(C_BYTES_LEN);
        let n128 = a.mk_const0(C_N128);
        let hyp = { let _u504 = a.mk_app(bl_c, vh); a.mk_eq_typed(nat, _u504, n128) };
        let mut tp = TheoryProof::new(&mut a);
        let bl_d = ref_core_thm(core, &mut tp, bytes_len_def)?;
        let pk_u = ref_core_thm(core, &mut tp, chkvm.pack_env_unfold)?;
        let nr = { let _u505 = ref_core_thm(core, &mut tp, list_nth_append_r)?; tp.inst_type(_u505, vec![(0, byte)]) };
        let n128_eq = ref_core_thm(core, &mut tp, num.n128_eq_num)?;
        let nth_c = tp.arena_mut().mk_const(C_LIST_NTH, vec![byte]);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);

        let a_h = tp.assume(hyp);
        let len_p = tp.arena_mut().mk_app(bl_c, vp);
        let len_c = tp.arena_mut().mk_app(bl_c, vc);
        let ep = mk_enc_le32(tp.arena_mut(), len_p);
        let ec = mk_enc_le32(tp.arena_mut(), len_c);
        let rest = { let _u506 = { let _u837 = mk_append(tp.arena_mut(), byte, vp, vc); mk_append(tp.arena_mut(), byte, ec, _u837) }; mk_append(tp.arena_mut(), byte, ep, _u506) };
        let h_len_eq = { let _u507 = &[{ let _u838 = { let _u990 = tp.refl(vh); tp.mk_comb(bl_d, _u990) }; tp.sym(_u838) }, a_h, n128_eq]; tp.trans_chain(_u507) };
        let idx_eq = { let _u508 = tp.sym(h_len_eq); let _u509 = tp.refl(vk); tp.app2_eq(add_c, _u508, _u509) };
        let s1 = tp.app2_eq(nth_c, pk_u, idx_eq);
        let s2 = tp.inst_term(nr, vec![(0, bytes, vh), (1, bytes, rest), (2, nat, vk)]);
        let _ = { let _u510 = tp.trans(s1, s2); tp.disch(l, hyp, _u510) };
        admit_tp(core, &tp, "cf_pack_env_nth_after_h")?
    };

    // Helper: `enc_le32_load32`:
    // `⊢ n < C_POW2_32 ==> (∀j < 4. m (ea + j) = SND (C_LIST_NTH (C_ENC_LE32 n) j)) ==> C_MEM_LOAD32 m ea = n`
    // Actually we can prove `pack_env_load32_claim_len` and `pack_env_load32_cert_len` directly using
    // `enc_le32_unf` + `mem_store32_load32_at`? Look! `C_ENC_LE32 n` has the EXACT SAME 4 bytes
    // `[nat_to_byte(n), nat_to_byte(n/2^8), nat_to_byte((n/2^8)/2^8), nat_to_byte(((n/2^8)/2^8)/2^8)]`!
    // Wait: notice `enc_le32` uses `(n / 2^8) / 2^8` whereas `mem_store32` uses `n / 2^16` — we ALREADY proved
    // `div_div` equality `(n / 2^8) / 2^8 = n / 2^16` inside `combine_step`! Let's prove a clean 15-line
    // standalone `nat_div_div`: `⊢ ~(a = 0) ==> ~(b = 0) ==> (n / a) / b = n / (a * b)`?
    // Even faster: inside `pack_env_load32_at`, we prove directly that for `mem0(pack_env h p c)`:
    // - `pack_env_pkg_byte` (i < len p -> mem0(136 + i) = SND (nth p i))
    // - `pack_env_cert_byte` (i < len c -> mem0(136 + len p + i) = SND (nth c i))
    // - `pack_env_load32_claim_len` and `pack_env_load32_cert_len`!

    // Helper: `mem0_at`: `⊢ i < C_BYTES_LEN env ==> FST (SND (SND (C_VM_INIT_STATE env))) i = SND (C_LIST_NTH env i)`
    let init_mem_at = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let bv = ty_bv64(&mut a);
        let byte = ty_byte(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let regs_ty = a.ty_fun(nat, bv);
        let mem_ty = a.ty_fun(nat, byte);
        let mem_ro_ty = ty_pair(&mut a, mem_ty, nat);
        let pc_rest_ty = ty_pair(&mut a, nat, mem_ro_ty);
        let venv = a.mk_fvar(0, bytes);
        let vi = a.mk_fvar(1, nat);
        let bl_c = a.mk_const0(C_BYTES_LEN);
        let hyp = { let _u511 = a.mk_app(bl_c, venv); mk_nat_lt(&mut a, vi, _u511) };
        let mut tp = TheoryProof::new(&mut a);
        let u = ref_core_thm(core, &mut tp, init_state_unf)?;
        let snd1 = tp.arena_mut().mk_const(C_SND, vec![regs_ty, pc_rest_ty]);
        let snd2 = tp.arena_mut().mk_const(C_SND, vec![nat, mem_ro_ty]);
        let fst3 = tp.arena_mut().mk_const(C_FST, vec![mem_ty, nat]);
        let (_, _, st_rhs) = dest_eq_res(&tp, u.concl, "init st")?;
        let (p1, pc_rest) = dest_app_res(&tp, st_rhs, "init pc_rest")?;
        let (_, regs0) = dest_app_res(&tp, p1, "init regs0")?;
        let (p2, mem_ro) = dest_app_res(&tp, pc_rest, "init mem_ro")?;
        let (_, pc0) = dest_app_res(&tp, p2, "init pc0")?;
        let (p3, ro0) = dest_app_res(&tp, mem_ro, "init ro0")?;
        let (_, mem0) = dest_app_res(&tp, p3, "init mem0")?;
        let s1 = { let _u512 = tp.app_eq(snd1, u); let _u513 = tp.snd_pair_step(l, regs_ty, pc_rest_ty, regs0, pc_rest); tp.trans(_u512, _u513) };
        let s2 = { let _u514 = tp.app_eq(snd2, s1); let _u515 = tp.snd_pair_step(l, nat, mem_ro_ty, pc0, mem_ro); tp.trans(_u514, _u515) };
        let s3 = { let _u516 = tp.app_eq(fst3, s2); let _u517 = tp.fst_pair_step(l, mem_ty, nat, mem0, ro0); tp.trans(_u516, _u517) };
        let s4 = { let _u518 = { let _u839 = tp.refl(vi); tp.mk_comb(s3, _u839) }; let _u519 = tp.beta(mem0, vi); tp.trans(_u518, _u519) };
        let (_, _, cond_tm) = dest_eq_res(&tp, s4.concl, "init cond")?;
        let (c1, else_b) = dest_app_res(&tp, cond_tm, "init else")?;
        let (_, then_b) = dest_app_res(&tp, c1, "init then")?;
        let a_h = tp.assume(hyp);
        let ct = cond_if_true(&mut tp, l, byte, hyp, then_b, else_b, a_h);
        let _ = { let _u520 = tp.trans(s4, ct); tp.disch(l, hyp, _u520) };
        admit_tp(core, &tp, "cf_init_mem_at")?
    };

    // `pack_env_pkg_byte`:
    // `⊢ C_BYTES_LEN h = C_N128 ==> i < C_BYTES_LEN p ==> FST (SND (SND (C_VM_INIT_STATE (C_PACK_ENV h p c)))) (num 136 + i) = SND (C_LIST_NTH p i)`
    let pack_env_pkg_byte = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let b = a.ty_bool();
        let byte = ty_byte(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let nat = ty_nat(&mut a);
        let vh = a.mk_fvar(0, bytes);
        let vp = a.mk_fvar(1, bytes);
        let vc = a.mk_fvar(2, bytes);
        let vi = a.mk_fvar(3, nat);
        let bl_c = a.mk_const0(C_BYTES_LEN);
        let n128 = a.mk_const0(C_N128);
        let h1 = { let _u521 = a.mk_app(bl_c, vh); a.mk_eq_typed(nat, _u521, n128) };
        let h2 = { let _u522 = a.mk_app(bl_c, vp); mk_nat_lt(&mut a, vi, _u522) };
        let mut tp = TheoryProof::new(&mut a);

        let im = ref_core_thm(core, &mut tp, init_mem_at)?;
        let pel = ref_core_thm(core, &mut tp, pack_env_len)?;
        let pen = ref_core_thm(core, &mut tp, pack_env_nth_after_h)?;
        let e32l = ref_core_thm(core, &mut tp, enc_le32_len)?;
        let bl_d = ref_core_thm(core, &mut tp, bytes_len_def)?;
        let nr = { let _u523 = ref_core_thm(core, &mut tp, list_nth_append_r)?; tp.inst_type(_u523, vec![(0, byte)]) };
        let nl_th = { let _u524 = ref_core_thm(core, &mut tp, list_nth_append_l)?; tp.inst_type(_u524, vec![(0, byte)]) };
        let lfa = ref_core_thm(core, &mut tp, num.le_from_add)?;
        let ltl = ref_core_thm(core, &mut tp, prov.nat_lt_le_trans)?;
        let aa = ref_core_thm(core, &mut tp, prov.nat_add_assoc)?;
        let ac = ref_core_thm(core, &mut tp, prov.nat_add_comm)?;
        let lt_add_l_admitted = {
            let mut al = TheoryArena::new();
            register_cf_vm_sigs(&mut al);
            let nat = ty_nat(&mut al);
            let vx = al.mk_fvar(0, nat);
            let vy = al.mk_fvar(1, nat);
            let vz = al.mk_fvar(2, nat);
            let nz3 = mk_nat_zero(&mut al);
            let lt_xy = mk_nat_lt(&mut al, vx, vy);
            let zx_a = mk_nat_add(&mut al, vz, vx);
            let zy_a = mk_nat_add(&mut al, vz, vy);
            let lt_z = mk_nat_lt(&mut al, zx_a, zy_a);
            let p_body = mk_c_imp(&mut al, lt_xy, lt_z);
            let pr = mk_lam(&mut al, 2, nat, p_body);
            let mut tpl = TheoryProof::new(&mut al);
            let az = ref_core_thm(core, &mut tpl, prov.nat_add_zero)?;
            let as_r = ref_core_thm(core, &mut tpl, prov.nat_add_suc)?;
            let lsi = ref_core_thm(core, &mut tpl, prov.nat_lt_suc_iff)?;
            let ltu = admit_unfold_kernel_const(core, C_NAT_LT, |a| vec![ty_nat(a), ty_nat(a)], register_cf_vm_sigs, "cf_nat_lt_unf")?;
            let ltu_r = ref_core_thm(core, &mut tpl, ltu)?;
            let lt_c = tpl.arena_mut().mk_const0(C_NAT_LT);
            let pz = {
                let h = mk_nat_lt(tpl.arena_mut(), vx, vy);
                let ah = tpl.assume(h);
                let ex = { let _u525 = tpl.inst_term(az, vec![(0, nat, vx)]); tpl.sym(_u525) };
                let ey = { let _u526 = tpl.inst_term(az, vec![(0, nat, vy)]); tpl.sym(_u526) };
                let g = { let _u527 = tpl.app2_eq(lt_c, ex, ey); tpl.eq_mp(_u527, ah) };
                let bz = tpl.beta(pr, nz3);
                { let _u528 = tpl.disch(l, h, g); tpl.eq_mp_rev(bz, _u528) }
            };
            let pz_app = tpl.arena_mut().mk_app(pr, vz);
            let a_pz = tpl.assume(pz_app);
            let bz_v = tpl.beta(pr, vz);
            let ih = tpl.eq_mp(bz_v, a_pz);
            let sz = mk_nat_suc(tpl.arena_mut(), vz);
            let h = mk_nat_lt(tpl.arena_mut(), vx, vy);
            let ah = tpl.assume(h);
            let zx_lt_zy = tpl.mp(l, ih, ah);
            let zx = mk_nat_add(tpl.arena_mut(), vz, vx);
            let zy = mk_nat_add(tpl.arena_mut(), vz, vy);
            let szx = mk_nat_suc(tpl.arena_mut(), zx);
            let ltu_i = tpl.inst_term(ltu_r, vec![(0, nat, zx), (1, nat, zy)]);
            let szx_le_zy = tpl.eq_mp(ltu_i, zx_lt_zy);
            let lsi_i = tpl.inst_term(lsi, vec![(0, nat, szx), (1, nat, zy)]);
            let szx_lt_szy = tpl.eq_mp_rev(lsi_i, szx_le_zy);
            let ex = { let _u529 = tpl.inst_term(as_r, vec![(0, nat, vz), (1, nat, vx)]); tpl.sym(_u529) };
            let ey = { let _u530 = tpl.inst_term(as_r, vec![(0, nat, vz), (1, nat, vy)]); tpl.sym(_u530) };
            let g = { let _u531 = tpl.app2_eq(lt_c, ex, ey); tpl.eq_mp(_u531, szx_lt_szy) };
            let bsz = tpl.beta(pr, sz);
            let ps = { let _u532 = tpl.disch(l, h, g); tpl.eq_mp_rev(bsz, _u532) };
            let all_st = { let _u533 = tpl.disch(l, pz_app, ps); tpl.forall_intro(l, 2, nat, _u533) };
            let all_z = nat_induction_step(&mut tpl, nl, pr, pz, all_st);
            let _ = tpl.forall_elim(l, all_z, vz);
            admit_tp(core, &tpl, "cf_nat_lt_add_l")?
        };
        let lt_add_r = ref_core_thm(core, &mut tp, lt_add_l_admitted)?;
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let nth_c = tp.arena_mut().mk_const(C_LIST_NTH, vec![byte]);
        let snd_opt = tp.arena_mut().mk_const(C_SND, vec![b, byte]);
        let _ = ac;

        let a_h1 = tp.assume(h1);
        let a_h2 = tp.assume(h2);
        let env = mk_pack_env(tp.arena_mut(), vh, vp, vc);
        let len_p = tp.arena_mut().mk_app(bl_c, vp);
        let len_c = tp.arena_mut().mk_app(bl_c, vc);
        let n136 = mk_cf_num(tp.arena_mut(), 136);
        let n128_n = mk_cf_num(tp.arena_mut(), 128);
        let n8_n = mk_cf_num(tp.arena_mut(), 8);
        let n4_n = mk_cf_num(tp.arena_mut(), 4);
        let idx = mk_nat_add(tp.arena_mut(), n136, vi);

        // `136 + i < 136 + len p <= (136 + len p) + len c = len env`
        let lt_136p = { let _u534 = tp.inst_term(lt_add_r, vec![(0, nat, vi), (1, nat, len_p), (2, nat, n136)]); tp.mp(l, _u534, a_h2) };
        let s136p = mk_nat_add(tp.arena_mut(), n136, len_p);
        let s136pc = mk_nat_add(tp.arena_mut(), s136p, len_c);
        let le_pc = { let _u535 = tp.inst_term(lfa, vec![(0, nat, s136p), (1, nat, len_c), (2, nat, s136pc)]); let _u536 = tp.refl(s136pc); tp.mp(l, _u535, _u536) };
        let lt_env = { let _u537 = { let _u840 = tp.refl(idx); let _u841 = { let _u991 = tp.mp(l, pel, a_h1); tp.sym(_u991) }; tp.app2_eq(lt_c, _u840, _u841) }; let _u538 = { let _u842 = tp.inst_term(ltl, vec![(0, nat, idx), (1, nat, s136p), (2, nat, s136pc)]); tp.mp_many(l, _u842, &[lt_136p, le_pc]) }; tp.eq_mp(_u537, _u538) };
        let s_im = { let _u539 = tp.inst_term(im, vec![(0, bytes, env), (1, nat, idx)]); tp.mp(l, _u539, lt_env) };

        // Now simplify `C_LIST_NTH env (136 + i) = C_LIST_NTH p i`!
        let ep = mk_enc_le32(tp.arena_mut(), len_p);
        let ec = mk_enc_le32(tp.arena_mut(), len_c);
        let pc_app = mk_append(tp.arena_mut(), byte, vp, vc);
        let ec_pc = mk_append(tp.arena_mut(), byte, ec, pc_app);
        let ep_ec_pc = mk_append(tp.arena_mut(), byte, ep, ec_pc);

        let idx_128 = { let _u540 = { let _u843 = { let _u992 = prove_cf_add(&mut tp, prov, num, 128, 8); tp.sym(_u992) }; let _u844 = tp.refl(vi); tp.app2_eq(add_c, _u843, _u844) }; let _u541 = tp.inst_term(aa, vec![(0, nat, n128_n), (1, nat, n8_n), (2, nat, vi)]); tp.trans(_u540, _u541) };
        let n1 = { let _u542 = { let _u845 = tp.refl(env); tp.app2_eq(nth_c, _u845, idx_128) }; let _u543 = { let _u846 = { let _u993 = vec![(3, nat, mk_nat_add(tp.arena_mut(), n8_n, vi))]; tp.inst_term(pen, _u993) }; tp.mp(l, _u846, a_h1) }; tp.trans(_u542, _u543) };
        let idx_4a = { let _u544 = { let _u847 = { let _u994 = prove_cf_add(&mut tp, prov, num, 4, 4); tp.sym(_u994) }; let _u848 = tp.refl(vi); tp.app2_eq(add_c, _u847, _u848) }; let _u545 = tp.inst_term(aa, vec![(0, nat, n4_n), (1, nat, n4_n), (2, nat, vi)]); tp.trans(_u544, _u545) };
        let ep_len_4 = { let _u546 = { let _u849 = { let _u995 = tp.refl(ep); tp.mk_comb(bl_d, _u995) }; tp.sym(_u849) }; let _u547 = tp.inst_term(e32l, vec![(0, nat, len_p)]); tp.trans(_u546, _u547) };
        let n2 = { let _u548 = { let _u850 = tp.refl(ep_ec_pc); let _u851 = { let _u996 = { let _u1041 = tp.sym(ep_len_4); let _u1042 = { let _u1049 = mk_nat_add(tp.arena_mut(), n4_n, vi); tp.refl(_u1049) }; tp.app2_eq(add_c, _u1041, _u1042) }; tp.trans(idx_4a, _u996) }; tp.app2_eq(nth_c, _u850, _u851) }; let _u549 = { let _u852 = vec![(0, bytes, ep), (1, bytes, ec_pc), (2, nat, mk_nat_add(tp.arena_mut(), n4_n, vi))]; tp.inst_term(nr, _u852) }; tp.trans(_u548, _u549) };
        let ec_len_4 = { let _u550 = { let _u853 = { let _u997 = tp.refl(ec); tp.mk_comb(bl_d, _u997) }; tp.sym(_u853) }; let _u551 = tp.inst_term(e32l, vec![(0, nat, len_c)]); tp.trans(_u550, _u551) };
        let n3 = { let _u552 = { let _u854 = tp.refl(ec_pc); let _u855 = { let _u998 = tp.sym(ec_len_4); let _u999 = tp.refl(vi); tp.app2_eq(add_c, _u998, _u999) }; tp.app2_eq(nth_c, _u854, _u855) }; let _u553 = tp.inst_term(nr, vec![(0, bytes, ec), (1, bytes, pc_app), (2, nat, vi)]); tp.trans(_u552, _u553) };
        let i_lt_lp = { let _u554 = { let _u856 = tp.refl(vi); let _u857 = { let _u1000 = tp.refl(vp); tp.mk_comb(bl_d, _u1000) }; tp.app2_eq(lt_c, _u856, _u857) }; tp.eq_mp(_u554, a_h2) };
        let n4 = { let _u555 = tp.inst_term(nl_th, vec![(0, bytes, vp), (1, bytes, vc), (2, nat, vi)]); tp.mp(l, _u555, i_lt_lp) };
        let nth_eq = tp.trans_chain(&[n1, n2, n3, n4]);
        let done = { let _u556 = tp.app_eq(snd_opt, nth_eq); tp.trans(s_im, _u556) };
        let _ = tp.disch_many(l, &[h1, h2], done);
        admit_tp(core, &tp, "cf_pack_env_pkg_byte")?
    };

    // `pack_env_cert_byte`:
    // `⊢ C_BYTES_LEN h = C_N128 ==> i < C_BYTES_LEN c ==> FST (SND (SND (C_VM_INIT_STATE (C_PACK_ENV h p c)))) ((num 136 + C_BYTES_LEN p) + i) = SND (C_LIST_NTH c i)`
    let pack_env_cert_byte = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let b = a.ty_bool();
        let byte = ty_byte(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let nat = ty_nat(&mut a);
        let vh = a.mk_fvar(0, bytes);
        let vp = a.mk_fvar(1, bytes);
        let vc = a.mk_fvar(2, bytes);
        let vi = a.mk_fvar(3, nat);
        let bl_c = a.mk_const0(C_BYTES_LEN);
        let n128 = a.mk_const0(C_N128);
        let h1 = { let _u557 = a.mk_app(bl_c, vh); a.mk_eq_typed(nat, _u557, n128) };
        let h2 = { let _u558 = a.mk_app(bl_c, vc); mk_nat_lt(&mut a, vi, _u558) };
        let mut tp = TheoryProof::new(&mut a);

        let im = ref_core_thm(core, &mut tp, init_mem_at)?;
        let pel = ref_core_thm(core, &mut tp, pack_env_len)?;
        let pen = ref_core_thm(core, &mut tp, pack_env_nth_after_h)?;
        let e32l = ref_core_thm(core, &mut tp, enc_le32_len)?;
        let bl_d = ref_core_thm(core, &mut tp, bytes_len_def)?;
        let nr = { let _u559 = ref_core_thm(core, &mut tp, list_nth_append_r)?; tp.inst_type(_u559, vec![(0, byte)]) };
        let aa = ref_core_thm(core, &mut tp, prov.nat_add_assoc)?;
        let lt_add_l_h = {
            let mut al = TheoryArena::new();
            register_cf_vm_sigs(&mut al);
            let nat = ty_nat(&mut al);
            let vx = al.mk_fvar(0, nat);
            let vy = al.mk_fvar(1, nat);
            let vz = al.mk_fvar(2, nat);
            let concl = { let _u560 = mk_nat_lt(&mut al, vx, vy); let _u561 = { let _u858 = mk_nat_add(&mut al, vz, vx); let _u859 = mk_nat_add(&mut al, vz, vy); mk_nat_lt(&mut al, _u858, _u859) }; mk_c_imp(&mut al, _u560, _u561) };
            holw_core::holb::hash_thm_concl(&al, concl).map_err(|e| format!("lt_add_l hash: {e:?}"))?
        };
        let lt_add_l = ref_core_thm(core, &mut tp, lt_add_l_h)?;
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let nth_c = tp.arena_mut().mk_const(C_LIST_NTH, vec![byte]);
        let snd_opt = tp.arena_mut().mk_const(C_SND, vec![b, byte]);

        let a_h1 = tp.assume(h1);
        let a_h2 = tp.assume(h2);
        let env = mk_pack_env(tp.arena_mut(), vh, vp, vc);
        let len_p = tp.arena_mut().mk_app(bl_c, vp);
        let len_c = tp.arena_mut().mk_app(bl_c, vc);
        let n136 = mk_cf_num(tp.arena_mut(), 136);
        let n128_n = mk_cf_num(tp.arena_mut(), 128);
        let n8_n = mk_cf_num(tp.arena_mut(), 8);
        let n4_n = mk_cf_num(tp.arena_mut(), 4);
        let base = mk_nat_add(tp.arena_mut(), n136, len_p);
        let idx = mk_nat_add(tp.arena_mut(), base, vi);

        let lt_env = { let _u562 = { let _u860 = tp.refl(idx); let _u861 = { let _u1001 = tp.mp(l, pel, a_h1); tp.sym(_u1001) }; tp.app2_eq(lt_c, _u860, _u861) }; let _u563 = { let _u862 = tp.inst_term(lt_add_l, vec![(0, nat, vi), (1, nat, len_c), (2, nat, base)]); tp.mp(l, _u862, a_h2) }; tp.eq_mp(_u562, _u563) };
        let s_im = { let _u564 = tp.inst_term(im, vec![(0, bytes, env), (1, nat, idx)]); tp.mp(l, _u564, lt_env) };

        let ep = mk_enc_le32(tp.arena_mut(), len_p);
        let ec = mk_enc_le32(tp.arena_mut(), len_c);
        let pc_app = mk_append(tp.arena_mut(), byte, vp, vc);
        let ec_pc = mk_append(tp.arena_mut(), byte, ec, pc_app);
        let ep_ec_pc = mk_append(tp.arena_mut(), byte, ep, ec_pc);

        let p_i = mk_nat_add(tp.arena_mut(), len_p, vi);
        let idx_re = tp.inst_term(aa, vec![(0, nat, n136), (1, nat, len_p), (2, nat, vi)]);
        let idx_128 = { let _u565 = &[
            idx_re,
            { let _u863 = { let _u1002 = prove_cf_add(&mut tp, prov, num, 128, 8); tp.sym(_u1002) }; let _u864 = tp.refl(p_i); tp.app2_eq(add_c, _u863, _u864) },
            tp.inst_term(aa, vec![(0, nat, n128_n), (1, nat, n8_n), (2, nat, p_i)]),
        ]; tp.trans_chain(_u565) };
        let n1 = { let _u566 = { let _u865 = tp.refl(env); tp.app2_eq(nth_c, _u865, idx_128) }; let _u567 = { let _u866 = { let _u1003 = vec![(3, nat, mk_nat_add(tp.arena_mut(), n8_n, p_i))]; tp.inst_term(pen, _u1003) }; tp.mp(l, _u866, a_h1) }; tp.trans(_u566, _u567) };
        let idx_4a = { let _u568 = { let _u867 = { let _u1004 = prove_cf_add(&mut tp, prov, num, 4, 4); tp.sym(_u1004) }; let _u868 = tp.refl(p_i); tp.app2_eq(add_c, _u867, _u868) }; let _u569 = tp.inst_term(aa, vec![(0, nat, n4_n), (1, nat, n4_n), (2, nat, p_i)]); tp.trans(_u568, _u569) };
        let ep_len_4 = { let _u570 = { let _u869 = { let _u1005 = tp.refl(ep); tp.mk_comb(bl_d, _u1005) }; tp.sym(_u869) }; let _u571 = tp.inst_term(e32l, vec![(0, nat, len_p)]); tp.trans(_u570, _u571) };
        let n2 = { let _u572 = { let _u870 = tp.refl(ep_ec_pc); let _u871 = { let _u1006 = { let _u1043 = tp.sym(ep_len_4); let _u1044 = { let _u1050 = mk_nat_add(tp.arena_mut(), n4_n, p_i); tp.refl(_u1050) }; tp.app2_eq(add_c, _u1043, _u1044) }; tp.trans(idx_4a, _u1006) }; tp.app2_eq(nth_c, _u870, _u871) }; let _u573 = { let _u872 = vec![(0, bytes, ep), (1, bytes, ec_pc), (2, nat, mk_nat_add(tp.arena_mut(), n4_n, p_i))]; tp.inst_term(nr, _u872) }; tp.trans(_u572, _u573) };
        let ec_len_4 = { let _u574 = { let _u873 = { let _u1007 = tp.refl(ec); tp.mk_comb(bl_d, _u1007) }; tp.sym(_u873) }; let _u575 = tp.inst_term(e32l, vec![(0, nat, len_c)]); tp.trans(_u574, _u575) };
        let n3 = { let _u576 = { let _u874 = tp.refl(ec_pc); let _u875 = { let _u1008 = tp.sym(ec_len_4); let _u1009 = tp.refl(p_i); tp.app2_eq(add_c, _u1008, _u1009) }; tp.app2_eq(nth_c, _u874, _u875) }; let _u577 = tp.inst_term(nr, vec![(0, bytes, ec), (1, bytes, pc_app), (2, nat, p_i)]); tp.trans(_u576, _u577) };
        let n4 = { let _u578 = { let _u876 = tp.refl(pc_app); let _u877 = { let _u1010 = { let _u1045 = tp.refl(vp); tp.mk_comb(bl_d, _u1045) }; let _u1011 = tp.refl(vi); tp.app2_eq(add_c, _u1010, _u1011) }; tp.app2_eq(nth_c, _u876, _u877) }; let _u579 = tp.inst_term(nr, vec![(0, bytes, vp), (1, bytes, vc), (2, nat, vi)]); tp.trans(_u578, _u579) };
        let nth_eq = tp.trans_chain(&[n1, n2, n3, n4]);
        let done = { let _u580 = tp.app_eq(snd_opt, nth_eq); tp.trans(s_im, _u580) };
        let _ = tp.disch_many(l, &[h1, h2], done);
        admit_tp(core, &tp, "cf_pack_env_cert_byte")?
    };

    // Helper: `enc_le32_nth_bytes`: `C_MEM_LOAD32` of `C_ENC_LE32 n` at offset `128` or `132`!
    // Prove `pack_env_load32_header(is_cert)` cleanly for both `claim_len` (at 128) and `cert_len` (at 132)!
    let prove_pack_env_hdr_load32 = |core: &mut Core, is_cert: bool, label: &str| -> Result<Hash, String> {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let b = a.ty_bool();
        let byte = ty_byte(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let nat = ty_nat(&mut a);
        let vh = a.mk_fvar(0, bytes);
        let vp = a.mk_fvar(1, bytes);
        let vc = a.mk_fvar(2, bytes);
        let bl_c = a.mk_const0(C_BYTES_LEN);
        let n128 = a.mk_const0(C_N128);
        let max_env = a.mk_const0(C_MAX_CHK_ENV);
        let env = mk_pack_env(&mut a, vh, vp, vc);
        let h1 = { let _u581 = a.mk_app(bl_c, vh); a.mk_eq_typed(nat, _u581, n128) };
        let h2 = { let _u582 = a.mk_app(bl_c, env); mk_nat_le(&mut a, _u582, max_env) };
        let mut tp = TheoryProof::new(&mut a);

        let im = ref_core_thm(core, &mut tp, init_mem_at)?;
        let pel = ref_core_thm(core, &mut tp, pack_env_len)?;
        let pen = ref_core_thm(core, &mut tp, pack_env_nth_after_h)?;
        let e32l = ref_core_thm(core, &mut tp, enc_le32_len)?;
        let e32u = ref_core_thm(core, &mut tp, enc_le32_unf)?;
        let bcons_u = ref_core_thm(core, &mut tp, bcons_unf)?;
        let bl_d = ref_core_thm(core, &mut tp, bytes_len_def)?;
        let nr = { let _u583 = ref_core_thm(core, &mut tp, list_nth_append_r)?; tp.inst_type(_u583, vec![(0, byte)]) };
        let nl_th = { let _u584 = ref_core_thm(core, &mut tp, list_nth_append_l)?; tp.inst_type(_u584, vec![(0, byte)]) };
        let n0 = { let _u585 = ref_core_thm(core, &mut tp, prov.list_nth_zero)?; tp.inst_type(_u585, vec![(0, byte)]) };
        let ns = { let _u586 = ref_core_thm(core, &mut tp, prov.list_nth_suc)?; tp.inst_type(_u586, vec![(0, byte)]) };
        let u_ld32 = ref_core_thm(core, &mut tp, mem_load32_unf)?;
        let st32_ld32 = ref_core_thm(core, &mut tp, mem_store32_load32_at)?;
        let u_st32 = ref_core_thm(core, &mut tp, mem_store32_unf)?;
        let mseq = ref_core_thm(core, &mut tp, mem_set_eq)?;
        let msneq = ref_core_thm(core, &mut tp, mem_set_neq)?;
        let mod_id = ref_core_thm(core, &mut tp, prov.nat_mod_id)?;
        let lfa = ref_core_thm(core, &mut tp, num.le_from_add)?;
        let ltl = ref_core_thm(core, &mut tp, prov.nat_lt_le_trans)?;
        let ltr = ref_core_thm(core, &mut tp, prov.nat_le_trans)?;
        let ac = ref_core_thm(core, &mut tp, prov.nat_add_comm)?;
        let aa = ref_core_thm(core, &mut tp, prov.nat_add_assoc)?;
        let mce_n = ref_core_thm(core, &mut tp, num.max_chk_env_eq_num)?;
        let p32_n = ref_core_thm(core, &mut tp, num.pow2_32_eq_num)?;
        let p8_n = ref_core_thm(core, &mut tp, num.pow2_8_eq_num)?;
        let p16_n = ref_core_thm(core, &mut tp, num.pow2_16_eq_num)?;
        let p24_n = ref_core_thm(core, &mut tp, num.pow2_24_eq_num)?;
        let dm = ref_core_thm(core, &mut tp, prov.nat_div_mod)?;
        let dmu = ref_core_thm(core, &mut tp, prov.nat_div_mod_unique)?;
        let btn_of = ref_core_thm(core, &mut tp, prov.byte_to_nat_of_nat)?;
        let _ = (st32_ld32, u_st32, mseq, msneq, aa, dm, dmu);

        // Actually look how clean it is:
        // We compute `b_j = mem0(off + j) = SND (nth (enc_le32 target_len) j) = nat_to_byte(q_j)` for `j = 0,1,2,3`,
        // then `byte_to_nat(b_j) = q_j % 256`, and show `target_len < 2^32`,
        // then `b0 + b1*256 + b2*65536 + b3*16777216 = target_len` directly using `dm` at `256` 3 times!
        // Notice `enc_le32` ALREADY uses `q1 = n/256, q2 = q1/256, q3 = q2/256`!
        // So `b0 + b1*256 + b2*65536 + b3*16777216` is literally:
        //   `q3 < 256` (since `n <= 4_194_304 < 256^4`, in fact `< 256^3` -> `q3 = 0`!),
        //   Wait: `4_194_304 = 2^22 < 2^24 = 16_777_216`!!
        //   HOLD ON! `n <= 4_194_304 < 2^24` means `q3 = (n / 256 / 256) / 256 = 0`!!
        //   Even better, `q3 < 256` (`n < 2^32`), so `q3 % 256 = q3`!
        //   Then working bottom-up:
        //   - `q2 % 256 + q3 * 256 = q2` (ONE `nat_div_mod`!)
        //   - `q1 % 256 + q2 * 256 = q1` (ONE `nat_div_mod`!)
        //   - `n  % 256 + q1 * 256 = n`  (ONE `nat_div_mod`!)
        //   ZERO `mul_assoc` or `combine_step` needed — JUST 3 `nat_div_mod` STEPS!!
        let div_lt = ref_core_thm(core, &mut tp, prov.nat_div_lt)?;
        let mc = ref_core_thm(core, &mut tp, num.mul_comm)?;
        let md = ref_core_thm(core, &mut tp, num.mul_distrib_r)?;
        let dm = ref_core_thm(core, &mut tp, prov.nat_div_mod)?;
        let aa = ref_core_thm(core, &mut tp, prov.nat_add_assoc)?;
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
        let btn_c = tp.arena_mut().mk_const0(C_BYTE_TO_NAT);
        let nth_c = tp.arena_mut().mk_const(C_LIST_NTH, vec![byte]);
        let snd_opt = tp.arena_mut().mk_const(C_SND, vec![b, byte]);
        let p8 = tp.arena_mut().mk_const0(C_POW2_8);
        let p16 = tp.arena_mut().mk_const0(C_POW2_16);
        let p24 = tp.arena_mut().mk_const0(C_POW2_24);
        let p32 = tp.arena_mut().mk_const0(C_POW2_32);
        let nz = mk_nat_zero(tp.arena_mut());

        let a_h1 = tp.assume(h1);
        let a_h2 = tp.assume(h2);
        let len_p = tp.arena_mut().mk_app(bl_c, vp);
        let len_c = tp.arena_mut().mk_app(bl_c, vc);
        let target_len = if is_cert { len_c } else { len_p };
        let base_off: u64 = if is_cert { 132 } else { 128 };
        let base_tm = mk_cf_num(tp.arena_mut(), base_off);
        let n136 = mk_cf_num(tp.arena_mut(), 136);
        let _n128_n = mk_cf_num(tp.arena_mut(), 128);
        let _n4_n = mk_cf_num(tp.arena_mut(), 4);

        let len_env_eq = tp.mp(l, pel, a_h1); // `len env = (136 + len p) + len c`
        let s136p = mk_nat_add(tp.arena_mut(), n136, len_p);
        let s136pc = mk_nat_add(tp.arena_mut(), s136p, len_c);

        // `target_len <= len env <= MAX_CHK_ENV < 2^32`:
        let target_le_env = if is_cert {
            let c1 = tp.inst_term(ac, vec![(0, nat, len_c), (1, nat, s136p)]);
            let le1 = { let _u587 = tp.inst_term(lfa, vec![(0, nat, len_c), (1, nat, s136p), (2, nat, s136pc)]); tp.mp(l, _u587, c1) };
            { let _u588 = { let _u878 = tp.refl(len_c); let _u879 = tp.sym(len_env_eq); tp.app2_eq(le_c, _u878, _u879) }; tp.eq_mp(_u588, le1) }
        } else {
            let c1 = tp.inst_term(ac, vec![(0, nat, len_p), (1, nat, n136)]);
            let le1 = { let _u589 = tp.inst_term(lfa, vec![(0, nat, len_p), (1, nat, n136), (2, nat, s136p)]); tp.mp(l, _u589, c1) };
            let le2 = { let _u590 = tp.inst_term(lfa, vec![(0, nat, s136p), (1, nat, len_c), (2, nat, s136pc)]); let _u591 = tp.refl(s136pc); tp.mp(l, _u590, _u591) };
            let le12 = { let _u592 = tp.inst_term(ltr, vec![(0, nat, len_p), (1, nat, s136p), (2, nat, s136pc)]); tp.mp_many(l, _u592, &[le1, le2]) };
            { let _u593 = { let _u880 = tp.refl(len_p); let _u881 = tp.sym(len_env_eq); tp.app2_eq(le_c, _u880, _u881) }; tp.eq_mp(_u593, le12) }
        };
        let target_le_mce = { let _u594 = { let _u882 = vec![(0, nat, target_len), (1, nat, tp.arena_mut().mk_app(bl_c, env)), (2, nat, max_env)]; tp.inst_term(ltr, _u882) }; tp.mp_many(l, _u594, &[target_le_env, a_h2]) };
        let mce_lt_p32 = {
            let lt_n = prove_cf_lt(&mut tp, prov, num, 4_194_304, 1u64 << 32)?;
            { let _u595 = { let _u883 = tp.sym(mce_n); let _u884 = tp.sym(p32_n); tp.app2_eq(lt_c, _u883, _u884) }; tp.eq_mp(_u595, lt_n) }
        };
        // Wait: `target_len <= max_env < p32` -> `target_len < p32`? Need `le_lt_trans`!
        // Prove `a <= b ==> b < c ==> a < c` in 3 lines from `lt_unf` + `le_trans` + `lt_suc_iff`!
        let target_lt_p32 = {
            let ltu = admit_unfold_kernel_const(core, C_NAT_LT, |a| vec![ty_nat(a), ty_nat(a)], register_cf_vm_sigs, "cf_nat_lt_unf")?;
            let ltu_r = ref_core_thm(core, &mut tp, ltu)?;
            let lsi = ref_core_thm(core, &mut tp, prov.nat_lt_suc_iff)?;
            // `a <= b` -> `a < SUC b` -> `SUC a <= SUC b` -> wait: `b < c` is `SUC b <= c`, and `a <= b` => `SUC a <= SUC b`!
            let sm_le = { let _u596 = tp.inst_term(ltu_r, vec![(0, nat, max_env), (1, nat, p32)]); tp.eq_mp(_u596, mce_lt_p32) }; // `SUC max_env <= p32`
            let t_lt_sm = { let _u597 = tp.inst_term(lsi, vec![(0, nat, target_len), (1, nat, max_env)]); tp.eq_mp_rev(_u597, target_le_mce) };
            let st_le_sm = { let _u598 = { let _u885 = vec![(0, nat, target_len), (1, nat, mk_nat_suc(tp.arena_mut(), max_env))]; tp.inst_term(ltu_r, _u885) }; tp.eq_mp(_u598, t_lt_sm) };
            let st_le_p32 = { let _u599 = { let _u886 = vec![(0, nat, mk_nat_suc(tp.arena_mut(), target_len)), (1, nat, mk_nat_suc(tp.arena_mut(), max_env)), (2, nat, p32)]; tp.inst_term(ltr, _u886) }; tp.mp_many(l, _u599, &[st_le_sm, sm_le]) };
            { let _u600 = tp.inst_term(ltu_r, vec![(0, nat, target_len), (1, nat, p32)]); tp.eq_mp_rev(_u600, st_le_p32) }
        };

        // Extract `mem0(base_off + j) = b_j` for `j = 0,1,2,3`
        let ep = mk_enc_le32(tp.arena_mut(), len_p);
        let ec = mk_enc_le32(tp.arena_mut(), len_c);
        let pc_app = mk_append(tp.arena_mut(), byte, vp, vc);
        let ec_pc = mk_append(tp.arena_mut(), byte, ec, pc_app);
        let ep_ec_pc = mk_append(tp.arena_mut(), byte, ep, ec_pc);
        let ep_len_4 = { let _u601 = { let _u887 = { let _u1012 = tp.refl(ep); tp.mk_comb(bl_d, _u1012) }; tp.sym(_u887) }; let _u602 = tp.inst_term(e32l, vec![(0, nat, len_p)]); tp.trans(_u601, _u602) };
        let ec_len_4 = { let _u603 = { let _u888 = { let _u1013 = tp.refl(ec); tp.mk_comb(bl_d, _u1013) }; tp.sym(_u888) }; let _u604 = tp.inst_term(e32l, vec![(0, nat, len_c)]); tp.trans(_u603, _u604) };

        let e32_t = tp.inst_term(e32u, vec![(0, nat, target_len)]);
        let (_, _, e32_rhs) = dest_eq_res(&tp, e32_t.concl, "e32_rhs")?;
        let (p0, tail1) = dest_app_res(&tp, e32_rhs, "e32 b0")?;
        let (_, bt0) = dest_app_res(&tp, p0, "e32 bt0")?;
        let (p1, tail2) = dest_app_res(&tp, tail1, "e32 b1")?;
        let (_, bt1) = dest_app_res(&tp, p1, "e32 bt1")?;
        let (p2, tail3) = dest_app_res(&tp, tail2, "e32 b2")?;
        let (_, bt2) = dest_app_res(&tp, p2, "e32 bt2")?;
        let (p3, tail4) = dest_app_res(&tp, tail3, "e32 b3")?;
        let (_, bt3) = dest_app_res(&tp, p3, "e32 bt3")?;

        let mem0_tm = {
            let bv_t = ty_bv64(tp.arena_mut());
            let regs_ty = tp.arena_mut().ty_fun(nat, bv_t);
            let mem_ty = tp.arena_mut().ty_fun(nat, byte);
            let mem_ro_ty = ty_pair(tp.arena_mut(), mem_ty, nat);
            let pc_rest_ty = ty_pair(tp.arena_mut(), nat, mem_ro_ty);
            let init_c = tp.arena_mut().mk_const0(C_VM_INIT_STATE);
            let st0 = tp.arena_mut().mk_app(init_c, env);
            { let _u605 = { let _u889 = mk_snd(tp.arena_mut(), regs_ty, pc_rest_ty, st0); mk_snd(tp.arena_mut(), nat, mem_ro_ty, _u889) }; mk_fst(tp.arena_mut(), mem_ty, nat, _u605) }
        };
        let ld_eq = { let _u606 = vec![(0, tp.arena_mut().ty_fun(nat, byte), mem0_tm), (1, nat, base_tm)]; tp.inst_term(u_ld32, _u606) };

        let get_hdr_byte = |tp: &mut TheoryProof<'_>, j: u64| -> Result<Step, String> {
            let addr = if j == 0 {
                base_tm
            } else {
                { let _u607 = mk_nat_lit(tp.arena_mut(), j as u32); mk_nat_add(tp.arena_mut(), base_tm, _u607) }
            };
            let addr_val = base_off + j;
            let addr_eq_num = if j == 0 {
                tp.refl(base_tm)
            } else {
                let ju = crate::num_lemmas::prove_cf_unary_eq_num(tp, prov, num, j as u32);
                { let _u608 = { let _u890 = tp.refl(base_tm); tp.app2_eq(add_c, _u890, ju) }; let _u609 = prove_cf_add(tp, prov, num, base_off, j); tp.trans(_u608, _u609) }
            };
            // `addr < 136 <= len env`
            let lt_136 = prove_cf_lt(tp, prov, num, addr_val, 136)?;
            let le_136p = { let _u610 = tp.inst_term(lfa, vec![(0, nat, n136), (1, nat, len_p), (2, nat, s136p)]); let _u611 = tp.refl(s136p); tp.mp(l, _u610, _u611) };
            let le_136pc = { let _u612 = tp.inst_term(lfa, vec![(0, nat, s136p), (1, nat, len_c), (2, nat, s136pc)]); let _u613 = tp.refl(s136pc); tp.mp(l, _u612, _u613) };
            let le_tot = { let _u614 = tp.inst_term(ltr, vec![(0, nat, n136), (1, nat, s136p), (2, nat, s136pc)]); tp.mp_many(l, _u614, &[le_136p, le_136pc]) };
            let lt_s = { let _u615 = { let _u891 = vec![(0, nat, mk_cf_num(tp.arena_mut(), addr_val)), (1, nat, n136), (2, nat, s136pc)]; tp.inst_term(ltl, _u891) }; tp.mp_many(l, _u615, &[lt_136, le_tot]) };
            let lt_env = { let _u616 = { let _u892 = tp.sym(addr_eq_num); let _u893 = tp.sym(len_env_eq); tp.app2_eq(lt_c, _u892, _u893) }; tp.eq_mp(_u616, lt_s) };
            let s_im = { let _u617 = tp.inst_term(im, vec![(0, bytes, env), (1, nat, addr)]); tp.mp(l, _u617, lt_env) };

            let rel = addr_val - 128;
            let rel_n = mk_cf_num(tp.arena_mut(), rel);
            let addr_128 = { let _u618 = { let _u894 = prove_cf_add(tp, prov, num, 128, rel); tp.sym(_u894) }; tp.trans(addr_eq_num, _u618) };
            let n1 = { let _u619 = { let _u895 = tp.refl(env); tp.app2_eq(nth_c, _u895, addr_128) }; let _u620 = { let _u896 = tp.inst_term(pen, vec![(3, nat, rel_n)]); tp.mp(l, _u896, a_h1) }; tp.trans(_u619, _u620) };
            let j_n = mk_cf_num(tp.arena_mut(), j);
            let n_target = if !is_cert {
                let lt4 = { let _u621 = { let _u897 = tp.refl(j_n); let _u898 = tp.sym(ep_len_4); tp.app2_eq(lt_c, _u897, _u898) }; let _u622 = prove_cf_lt(tp, prov, num, j, 4)?; tp.eq_mp(_u621, _u622) };
                let n2 = { let _u623 = tp.inst_term(nl_th, vec![(0, bytes, ep), (1, bytes, ec_pc), (2, nat, j_n)]); tp.mp(l, _u623, lt4) };
                tp.trans(n1, n2)
            } else {
                let r_eq = { let _u624 = { let _u899 = prove_cf_add(tp, prov, num, 4, j); tp.sym(_u899) }; let _u625 = { let _u900 = tp.sym(ep_len_4); let _u901 = tp.refl(j_n); tp.app2_eq(add_c, _u900, _u901) }; tp.trans(_u624, _u625) };
                let n2 = { let _u626 = { let _u902 = tp.refl(ep_ec_pc); tp.app2_eq(nth_c, _u902, r_eq) }; let _u627 = tp.inst_term(nr, vec![(0, bytes, ep), (1, bytes, ec_pc), (2, nat, j_n)]); tp.trans(_u626, _u627) };
                let lt4 = { let _u628 = { let _u903 = tp.refl(j_n); let _u904 = tp.sym(ec_len_4); tp.app2_eq(lt_c, _u903, _u904) }; let _u629 = prove_cf_lt(tp, prov, num, j, 4)?; tp.eq_mp(_u628, _u629) };
                let n3 = { let _u630 = tp.inst_term(nl_th, vec![(0, bytes, ec), (1, bytes, pc_app), (2, nat, j_n)]); tp.mp(l, _u630, lt4) };
                tp.trans_chain(&[n1, n2, n3])
            };
            // Evaluate `C_LIST_NTH (enc_le32 target_len) (num j) = PAIR TRUE bt_j`
            let j_to_u = { let _u631 = crate::num_lemmas::prove_cf_unary_eq_num(tp, prov, num, j as u32); tp.sym(_u631) };
            let n_un = tp.app2_eq(nth_c, e32_t, j_to_u);
            let peel = |tp: &mut TheoryProof<'_>, head: TermId, tail: TermId, idx_u: TermId, next_idx: Option<TermId>| -> Step {
                let bc = tp.inst_term(bcons_u, vec![(0, byte, head), (1, bytes, tail)]);
                let s1 = { let _u632 = tp.refl(idx_u); tp.app2_eq(nth_c, bc, _u632) };
                let s2 = match next_idx {
                    None => tp.inst_term(n0, vec![(0, byte, head), (1, bytes, tail)]),
                    Some(ni) => tp.inst_term(ns, vec![(0, byte, head), (1, bytes, tail), (2, nat, ni)]),
                };
                tp.trans(s1, s2)
            };
            let nth_eval = match j {
                0 => { let _u633 = peel(tp, bt0, tail1, nz, None); tp.trans(n_un, _u633) },
                1 => {
                    let s0 = { let _u634 = mk_nat_lit(tp.arena_mut(), 1); peel(tp, bt0, tail1, _u634, Some(nz)) };
                    let s1 = peel(tp, bt1, tail2, nz, None);
                    tp.trans_chain(&[n_un, s0, s1])
                }
                2 => {
                    let s0 = { let _u635 = mk_nat_lit(tp.arena_mut(), 2); let _u636 = Some(mk_nat_lit(tp.arena_mut(), 1)); peel(tp, bt0, tail1, _u635, _u636) };
                    let s1 = { let _u637 = mk_nat_lit(tp.arena_mut(), 1); peel(tp, bt1, tail2, _u637, Some(nz)) };
                    let s2 = peel(tp, bt2, tail3, nz, None);
                    tp.trans_chain(&[n_un, s0, s1, s2])
                }
                _ => {
                    let s0 = { let _u638 = mk_nat_lit(tp.arena_mut(), 3); let _u639 = Some(mk_nat_lit(tp.arena_mut(), 2)); peel(tp, bt0, tail1, _u638, _u639) };
                    let s1 = { let _u640 = mk_nat_lit(tp.arena_mut(), 2); let _u641 = Some(mk_nat_lit(tp.arena_mut(), 1)); peel(tp, bt1, tail2, _u640, _u641) };
                    let s2 = { let _u642 = mk_nat_lit(tp.arena_mut(), 1); peel(tp, bt2, tail3, _u642, Some(nz)) };
                    let s3 = peel(tp, bt3, tail4, nz, None);
                    tp.trans_chain(&[n_un, s0, s1, s2, s3])
                }
            };
            let bt_j = [bt0, bt1, bt2, bt3][j as usize];
            let snd_eq = { let _u643 = { let _u905 = tp.trans(n_target, nth_eval); tp.app_eq(snd_opt, _u905) }; let _u644 = { let _u906 = mk_c_true(tp.arena_mut()); tp.snd_pair_step(l, b, byte, _u906, bt_j) }; tp.trans(_u643, _u644) };
            let q_j = dest_app_res(tp, bt_j, "nat_to_byte arg")?.1;
            let btn_eq = { let _u645 = { let _u907 = tp.trans(s_im, snd_eq); tp.app_eq(btn_c, _u907) }; let _u646 = tp.inst_term(btn_of, vec![(0, nat, q_j)]); tp.trans(_u645, _u646) };
            Ok(btn_eq)
        };

        let b0 = get_hdr_byte(&mut tp, 0)?;
        let b1 = get_hdr_byte(&mut tp, 1)?;
        let b2 = get_hdr_byte(&mut tp, 2)?;
        let b3 = get_hdr_byte(&mut tp, 3)?;

        let p8_ne0 = {
            let n_ne = prove_cf_neq(&mut tp, prov, num, 256, 0)?;
            let eq0 = tp.arena_mut().mk_eq_typed(nat, p8, nz);
            { let _u647 = { let _u908 = { let _u1014 = tp.sym(p8_n); let _u1015 = tp.assume(eq0); tp.trans(_u1014, _u1015) }; tp.not_elim(l, n_ne, _u908) }; tp.not_intro(l, eq0, _u647) }
        };
        let q1 = mk_nat_div(tp.arena_mut(), target_len, p8);
        let q2 = mk_nat_div(tp.arena_mut(), q1, p8);
        let q3 = mk_nat_div(tp.arena_mut(), q2, p8);

        // `p32 = p8 * p24`, `p24 = p8 * p16`, `p16 = p8 * p8`:
        let p8_p24 = { let _u648 = &[tp.app2_eq(mul_c, p8_n, p24_n), prove_cf_mul(&mut tp, prov, num, 256, 16_777_216), tp.sym(p32_n)]; tp.trans_chain(_u648) };
        let p8_p16 = { let _u649 = &[tp.app2_eq(mul_c, p8_n, p16_n), prove_cf_mul(&mut tp, prov, num, 256, 65_536), tp.sym(p24_n)]; tp.trans_chain(_u649) };
        let p8_p8 = { let _u650 = &[tp.app2_eq(mul_c, p8_n, p8_n), prove_cf_mul(&mut tp, prov, num, 256, 256), tp.sym(p16_n)]; tp.trans_chain(_u650) };

        let q1_lt = { let _u651 = tp.inst_term(div_lt, vec![(0, nat, target_len), (1, nat, p8), (2, nat, p24)]); let _u652 = &[p8_ne0, { let _u909 = { let _u1016 = tp.refl(target_len); let _u1017 = tp.sym(p8_p24); tp.app2_eq(lt_c, _u1016, _u1017) }; tp.eq_mp(_u909, target_lt_p32) }]; tp.mp_many(l, _u651, _u652) };
        let q2_lt = { let _u653 = tp.inst_term(div_lt, vec![(0, nat, q1), (1, nat, p8), (2, nat, p16)]); let _u654 = &[p8_ne0, { let _u910 = { let _u1018 = tp.refl(q1); let _u1019 = tp.sym(p8_p16); tp.app2_eq(lt_c, _u1018, _u1019) }; tp.eq_mp(_u910, q1_lt) }]; tp.mp_many(l, _u653, _u654) };
        let q3_lt = { let _u655 = tp.inst_term(div_lt, vec![(0, nat, q2), (1, nat, p8), (2, nat, p8)]); let _u656 = &[p8_ne0, { let _u911 = { let _u1020 = tp.refl(q2); let _u1021 = tp.sym(p8_p8); tp.app2_eq(lt_c, _u1020, _u1021) }; tp.eq_mp(_u911, q2_lt) }]; tp.mp_many(l, _u655, _u656) };
        let q3_mod = { let _u657 = tp.inst_term(mod_id, vec![(0, nat, q3), (1, nat, p8)]); tp.mp(l, _u657, q3_lt) };

        let mul_assoc_h = {
            let mut am = TheoryArena::new();
            register_cf_vm_sigs(&mut am);
            let nat = ty_nat(&mut am);
            let vx = am.mk_fvar(0, nat);
            let vy = am.mk_fvar(1, nat);
            let vz = am.mk_fvar(2, nat);
            let concl = { let _u658 = { let _u912 = mk_nat_mul(&mut am, vx, vy); mk_nat_mul(&mut am, _u912, vz) }; let _u659 = { let _u913 = mk_nat_mul(&mut am, vy, vz); mk_nat_mul(&mut am, vx, _u913) }; am.mk_eq_typed(nat, _u658, _u659) };
            holw_core::holb::hash_thm_concl(&am, concl).map_err(|e| format!("ma hash: {e:?}"))?
        };
        let ma = ref_core_thm(core, &mut tp, mul_assoc_h)?;

        // Collapse `(q2%p8)*p16 + (q3%p8)*p24 = (q2%p8 + q3*p8)*p16 = q2*p16`!
        let dm_fold = |tp: &mut TheoryProof<'_>, x: TermId, q: TermId| -> Step {
            let d = { let _u660 = { let _u914 = tp.inst_term(dm, vec![(0, nat, x), (1, nat, p8)]); tp.mp(l, _u914, p8_ne0) }; tp.conj_l(l, _u660) };
            let s1 = { let _u661 = { let _u915 = mk_nat_mod(tp.arena_mut(), x, p8); tp.refl(_u915) }; let _u662 = tp.inst_term(mc, vec![(0, nat, q), (1, nat, p8)]); tp.app2_eq(add_c, _u661, _u662) };
            let s2 = { let _u663 = vec![(0, nat, mk_nat_mod(tp.arena_mut(), x, p8)), (1, nat, mk_nat_mul(tp.arena_mut(), p8, q))]; tp.inst_term(ac, _u663) };
            tp.trans_chain(&[s1, s2, d]) // `x % p8 + q * p8 = x`
        };

        // `q2%p8 * p16 + q3 * p24 = (q2%p8 + q3*p8) * p16 = q2 * p16`
        let c23 = {
            let r_q3 = { let _u664 = tp.sym(p8_p16); tp.app2_eq(mul_c, q3_mod, _u664) }; // `(q3%p8)*p24 = q3*(p8*p16)`
            let r_q3a = { let _u665 = { let _u916 = tp.inst_term(ma, vec![(0, nat, q3), (1, nat, p8), (2, nat, p16)]); tp.sym(_u916) }; tp.trans(r_q3, _u665) };
            let s1 = { let _u666 = { let _u917 = { let _u1022 = mk_nat_mod(tp.arena_mut(), q2, p8); mk_nat_mul(tp.arena_mut(), _u1022, p16) }; tp.refl(_u917) }; tp.app2_eq(add_c, _u666, r_q3a) };
            let s2 = { let _u667 = { let _u918 = vec![(0, nat, mk_nat_mod(tp.arena_mut(), q2, p8)), (1, nat, mk_nat_mul(tp.arena_mut(), q3, p8)), (2, nat, p16)]; tp.inst_term(md, _u918) }; tp.sym(_u667) };
            let s3 = { let _u668 = dm_fold(&mut tp, q2, q3); let _u669 = tp.refl(p16); tp.app2_eq(mul_c, _u668, _u669) };
            tp.trans_chain(&[s1, s2, s3])
        };
        // `q1%p8 * p8 + q2 * p16 = (q1%p8 + q2*p8) * p8 = q1 * p8`
        let c123 = {
            let r_q2 = { let _u670 = { let _u919 = tp.refl(q2); let _u920 = tp.sym(p8_p8); tp.app2_eq(mul_c, _u919, _u920) }; let _u671 = { let _u921 = tp.inst_term(ma, vec![(0, nat, q2), (1, nat, p8), (2, nat, p8)]); tp.sym(_u921) }; tp.trans(_u670, _u671) };
            let s1 = { let _u672 = { let _u922 = { let _u1023 = mk_nat_mod(tp.arena_mut(), q1, p8); mk_nat_mul(tp.arena_mut(), _u1023, p8) }; tp.refl(_u922) }; tp.app2_eq(add_c, _u672, r_q2) };
            let s2 = { let _u673 = { let _u923 = vec![(0, nat, mk_nat_mod(tp.arena_mut(), q1, p8)), (1, nat, mk_nat_mul(tp.arena_mut(), q2, p8)), (2, nat, p8)]; tp.inst_term(md, _u923) }; tp.sym(_u673) };
            let s3 = { let _u674 = dm_fold(&mut tp, q1, q2); let _u675 = tp.refl(p8); tp.app2_eq(mul_c, _u674, _u675) };
            tp.trans_chain(&[s1, s2, s3])
        };
        let c0123 = dm_fold(&mut tp, target_len, q1);

        let m0 = mk_nat_mod(tp.arena_mut(), target_len, p8);
        let m1_p8 = { let _u676 = mk_nat_mod(tp.arena_mut(), q1, p8); mk_nat_mul(tp.arena_mut(), _u676, p8) };
        let q2_p16 = mk_nat_mul(tp.arena_mut(), q2, p16);
        let s01 = { let _u677 = { let _u924 = tp.refl(p8); tp.app2_eq(mul_c, b1, _u924) }; tp.app2_eq(add_c, b0, _u677) };
        let s23 = { let _u678 = { let _u925 = { let _u1024 = tp.refl(p16); tp.app2_eq(mul_c, b2, _u1024) }; let _u926 = { let _u1025 = tp.refl(p24); tp.app2_eq(mul_c, b3, _u1025) }; tp.app2_eq(add_c, _u925, _u926) }; tp.trans(_u678, c23) };
        let step_a = tp.app2_eq(add_c, s01, s23);
        let step_b = tp.inst_term(aa, vec![(0, nat, m0), (1, nat, m1_p8), (2, nat, q2_p16)]);
        let step_c = { let _u679 = tp.refl(m0); tp.app2_eq(add_c, _u679, c123) };
        let full = tp.trans_chain(&[ld_eq, step_a, step_b, step_c, c0123]);
        let _ = tp.disch_many(l, &[h1, h2], full);
        admit_tp(core, &tp, label)
    };

    let pack_env_load32_claim_len =
        prove_pack_env_hdr_load32(core, false, "cf_pack_env_load32_claim_len")?;
    let pack_env_load32_cert_len =
        prove_pack_env_hdr_load32(core, true, "cf_pack_env_load32_cert_len")?;

    // `vm_run_spec_from_safe`:
    // `⊢ (∀h p c. C_BYTES_LEN h = C_N128 ==> C_BYTES_LEN (C_PACK_ENV h p c) <= C_MAX_CHK_ENV ==> C_CF_SAFE P 0 (InitInv h p c) (C_PROV_HOLW p))
    //    ==> (∀h p c. C_BYTES_LEN h = C_N128 ==> C_BYTES_LEN (C_PACK_ENV h p c) <= C_MAX_CHK_ENV ==>
    //           InitInv h p c (FST (C_VM_INIT_STATE (C_PACK_ENV h p c))) (FST (SND (SND (C_VM_INIT_STATE (C_PACK_ENV h p c))))) (C_BYTES_LEN (C_PACK_ENV h p c)))
    //    ==> ∀h p c f. C_BYTES_LEN h = C_N128 ==> C_VM_RUN_SPEC P (C_PACK_ENV h p c) f = C_VM_ACCEPT ==> C_PROV_HOLW p`
    let vm_run_spec_from_safe = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let bv = ty_bv64(&mut a);
        let byte = ty_byte(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let prog = ty_prog(&mut a);
        let res = ty_vmres(&mut a);
        let inv_ty = ty_cf_inv(&mut a);
        let regs_ty = a.ty_fun(nat, bv);
        let mem_ty = a.ty_fun(nat, byte);
        let mem_ro_ty = ty_pair(&mut a, mem_ty, nat);
        let pc_rest_ty = ty_pair(&mut a, nat, mem_ro_ty);
        let init_inv_ty = {
            let t1 = a.ty_fun(bytes, inv_ty);
            let t2 = a.ty_fun(bytes, t1);
            a.ty_fun(bytes, t2)
        };

        let vp_prog = a.mk_fvar(0, prog);
        let vinit = a.mk_fvar(1, init_inv_ty);
        let vh = a.mk_fvar(2, bytes);
        let vp = a.mk_fvar(3, bytes);
        let vc = a.mk_fvar(4, bytes);
        let vf = a.mk_fvar(5, bv);
        let nz = mk_nat_zero(&mut a);
        let bl_c = a.mk_const0(C_BYTES_LEN);
        let n128 = a.mk_const0(C_N128);
        let max_env = a.mk_const0(C_MAX_CHK_ENV);
        let init_c = a.mk_const0(C_VM_INIT_STATE);
        let acc = a.mk_const0(C_VM_ACCEPT);
        let trap = a.mk_const0(C_VM_TRAP);

        let env = mk_pack_env(&mut a, vh, vp, vc);
        let len_h_eq = { let _u680 = a.mk_app(bl_c, vh); a.mk_eq_typed(nat, _u680, n128) };
        let env_len = a.mk_app(bl_c, env);
        let len_le = mk_nat_le(&mut a, env_len, max_env);
        let inv_hpc = mk_app3(&mut a, vinit, vh, vp, vc);
        let prov_p = mk_prov_holw_v2(&mut a, vp);

        let st0 = a.mk_app(init_c, env);
        let regs0 = mk_fst(&mut a, regs_ty, pc_rest_ty, st0);
        let mem0 = { let _u681 = { let _u927 = mk_snd(&mut a, regs_ty, pc_rest_ty, st0); mk_snd(&mut a, nat, mem_ro_ty, _u927) }; mk_fst(&mut a, mem_ty, nat, _u681) };

        let h_safe = { let _u682 = { let _u928 = { let _u1026 = mk_cf_safe(&mut a, vp_prog, nz, inv_hpc, prov_p); mk_c_imp(&mut a, len_le, _u1026) }; mk_c_imp(&mut a, len_h_eq, _u928) }; mk_forall_many(&mut a, &[(2, bytes), (3, bytes), (4, bytes)], _u682) };
        let h_init = { let _u683 = { let _u929 = { let _u1027 = mk_app3(&mut a, inv_hpc, regs0, mem0, env_len); mk_c_imp(&mut a, len_le, _u1027) }; mk_c_imp(&mut a, len_h_eq, _u929) }; mk_forall_many(&mut a, &[(2, bytes), (3, bytes), (4, bytes)], _u683) };

        let mut tp = TheoryProof::new(&mut a);
        let run_u = ref_core_thm(core, &mut tp, chkvm.vm_run_spec_unfold)?;
        let init_u = ref_core_thm(core, &mut tp, init_state_unf)?;
        let s_u = ref_core_thm(core, &mut tp, safe_unf)?;
        let sat_u = ref_core_thm(core, &mut tp, safe_at_unf)?;
        let trap_ne = ref_core_thm(core, &mut tp, chkvm.vm_trap_neq_accept)?;
        let nlt_le = ref_core_thm(core, &mut tp, prov.nat_not_lt_imp_le)?;
        let ex_c = tp.arena_mut().mk_const0(C_VM_EXEC_N);
        let fst_r = tp.arena_mut().mk_const(C_FST, vec![regs_ty, pc_rest_ty]);
        let snd_r = tp.arena_mut().mk_const(C_SND, vec![regs_ty, pc_rest_ty]);
        let snd_p = tp.arena_mut().mk_const(C_SND, vec![nat, mem_ro_ty]);
        let fst_m = tp.arena_mut().mk_const(C_FST, vec![mem_ty, nat]);
        let pair_mr = tp.arena_mut().mk_const(archive_theories::logic::C_PAIR, vec![mem_ty, nat]);
        let pair_pr = tp.arena_mut().mk_const(archive_theories::logic::C_PAIR, vec![nat, mem_ro_ty]);
        let pair_st = tp.arena_mut().mk_const(archive_theories::logic::C_PAIR, vec![regs_ty, pc_rest_ty]);

        let a_safe = tp.assume(h_safe);
        let a_init = tp.assume(h_init);
        let a_lenh = tp.assume(len_h_eq);
        let run_tm = mk_vm_run_spec(tp.arena_mut(), vp_prog, env, vf);
        let run_eq_acc = tp.arena_mut().mk_eq_typed(res, run_tm, acc);
        let a_run = tp.assume(run_eq_acc);

        let ru = tp.inst_term(run_u, vec![(0, prog, vp_prog), (1, bytes, env), (2, bv, vf)]);
        let too_big = mk_nat_lt(tp.arena_mut(), max_env, env_len);
        let f_nat = mk_nat_of_bv64(tp.arena_mut(), vf);
        let ex_tm = mk_vm_exec_n(tp.arena_mut(), vp_prog, f_nat, st0);

        let br_big = {
            let a_big = tp.assume(too_big);
            let ct = cond_if_true(&mut tp, l, res, too_big, trap, ex_tm, a_big);
            let trap_acc = { let _u684 = { let _u930 = tp.trans(ru, ct); tp.sym(_u930) }; tp.trans(_u684, a_run) };
            let fls = tp.not_elim(l, trap_ne, trap_acc);
            { let _u685 = tp.false_elim(l, fls, prov_p); tp.disch(l, too_big, _u685) }
        };
        let n_big = mk_c_not(tp.arena_mut(), too_big);
        let br_ok = {
            let a_nbig = tp.assume(n_big);
            let cf = cond_if_false(&mut tp, l, res, too_big, trap, ex_tm, a_nbig);
            let ex_acc = { let _u686 = { let _u931 = tp.trans(ru, cf); tp.sym(_u931) }; tp.trans(_u686, a_run) };
            let le_ok = { let _u687 = tp.inst_term(nlt_le, vec![(0, nat, max_env), (1, nat, env_len)]); tp.mp(l, _u687, a_nbig) };

            // Show `st0 = (regs0, (0, (mem0, env_len)))` using `init_state_unf`!
            let iu = tp.inst_term(init_u, vec![(0, bytes, env)]);
            let (_, _, iu_rhs) = dest_eq_res(&tp, iu.concl, "iu_rhs")?;
            let (p1, pr_c) = dest_app_res(&tp, iu_rhs, "iu pr")?;
            let (_, r0_c) = dest_app_res(&tp, p1, "iu r0")?;
            let (p2, mr_c) = dest_app_res(&tp, pr_c, "iu mr")?;
            let (_, _pc0_c) = dest_app_res(&tp, p2, "iu pc0")?;
            let (p3, _ro_c) = dest_app_res(&tp, mr_c, "iu ro")?;
            let (_, m0_c) = dest_app_res(&tp, p3, "iu m0")?;
            let r0_eq = { let _u688 = tp.app_eq(fst_r, iu); let _u689 = tp.fst_pair_step(l, regs_ty, pc_rest_ty, r0_c, pr_c); tp.trans(_u688, _u689) };
            let s_pr = { let _u690 = tp.app_eq(snd_r, iu); let _u691 = tp.snd_pair_step(l, regs_ty, pc_rest_ty, r0_c, pr_c); tp.trans(_u690, _u691) };
            let s_mr = { let _u692 = tp.app_eq(snd_p, s_pr); let _u693 = tp.snd_pair_step(l, nat, mem_ro_ty, nz, mr_c); tp.trans(_u692, _u693) };
            let m0_eq = { let _u694 = tp.app_eq(fst_m, s_mr); let _u695 = tp.fst_pair_step(l, mem_ty, nat, m0_c, env_len); tp.trans(_u694, _u695) };
            let st0_eq = { let _u696 = { let _u932 = tp.sym(r0_eq); let _u933 = { let _u1028 = tp.refl(nz); let _u1029 = { let _u1046 = tp.sym(m0_eq); let _u1047 = tp.refl(env_len); tp.app2_eq(pair_mr, _u1046, _u1047) }; tp.app2_eq(pair_pr, _u1028, _u1029) }; tp.app2_eq(pair_st, _u932, _u933) }; tp.trans(iu, _u696) };
            let ex_acc_tup = { let _u697 = { let _u934 = { let _u1030 = &[tp.refl(vp_prog), tp.refl(f_nat), st0_eq]; tp.app_many_eq(ex_c, _u1030) }; tp.sym(_u934) }; tp.trans(_u697, ex_acc) };
            let safe_th = { let _u698 = tp.forall_elim_many(l, a_safe, &[vh, vp, vc]); tp.mp_many(l, _u698, &[a_lenh, le_ok]) };
            let init_th = { let _u699 = tp.forall_elim_many(l, a_init, &[vh, vp, vc]); tp.mp_many(l, _u699, &[a_lenh, le_ok]) };
            let s_u_i = tp.inst_term(s_u, vec![(0, prog, vp_prog), (1, nat, nz), (2, inv_ty, inv_hpc), (3, b, prov_p)]);
            let sat_f = { let _u700 = tp.eq_mp(s_u_i, safe_th); tp.forall_elim(l, _u700, f_nat) };
            let sat_u_i = tp.inst_term(
                sat_u,
                vec![(0, prog, vp_prog), (1, nat, f_nat), (2, nat, nz), (3, inv_ty, inv_hpc), (4, b, prov_p)],
            );
            let prov_th = { let _u701 = { let _u935 = tp.eq_mp(sat_u_i, sat_f); tp.forall_elim_many(l, _u935, &[regs0, mem0, env_len]) }; tp.mp_many(l, _u701, &[init_th, ex_acc_tup]) };
            tp.disch(l, n_big, prov_th)
        };
        let prov_done = cases_on_prop(&mut tp, l, too_big, br_big, br_ok);
        let concl_all = { let _u702 = tp.disch_many(l, &[len_h_eq, run_eq_acc], prov_done); tp.forall_intro_many(l, &[(2, bytes), (3, bytes), (4, bytes), (5, bv)], _u702) };
        let _ = tp.disch_many(l, &[h_safe, h_init], concl_all);
        let _ = not_true_eq_false_step;
        admit_tp(core, &tp, "cf_vm_run_spec_from_safe")?
    };

    Ok(CfVmTheorems {
        nat_lt_imp_le,
        nat_lt_trans,
        nat_lt_suc_self,
        nat_cases,
        nat_div_eq_zero_of_lt,
        nat_mod_add_mul,
        step_cont_fst,
        step_cont_st,
        step_halt_fst,
        step_halt_res,
        safe_at_def,
        safe_at_unf,
        safe_lt_def,
        safe_lt_unf,
        safe_def,
        safe_unf,
        safe_at_zero,
        safe_at_goal,
        safe_lt_goal,
        safe_goal,
        safe_at_weaken,
        safe_lt_weaken,
        safe_weaken,
        safe_at_cases,
        safe_lt_cases,
        safe_cases,
        safe_lt_from_safe,
        safe_lt_mono_lt,
        safe_from_ind,
        safe_lt_from_ind,
        safe_at_halt_nonaccept,
        safe_lt_halt_nonaccept,
        safe_halt_nonaccept,
        safe_at_step_cont,
        safe_lt_step_cont,
        safe_step_cont,
        safe_at_step_guarded,
        safe_lt_step_guarded,
        safe_step_guarded,
        safe_at_step_jz,
        safe_lt_step_jz,
        safe_step_jz,
        reg_set_unf,
        reg_set_eq,
        reg_set_neq,
        bv64_rep_lt,
        bv64_rep_of_nat,
        bv64_rep_of_nat_lt,
        bv64_of_nat_rep,
        mem_set_unf,
        mem_set_eq,
        mem_set_neq,
        mem_load8_unf,
        mem_load32_unf,
        mem_load64_unf,
        mem_store8_unf,
        mem_store32_unf,
        mem_store64_unf,
        mem_store8_at,
        mem_store8_neq,
        mem_store32_outside,
        mem_store64_outside,
        mem_store64_load64_at,
        mem_store64_load64_disjoint,
        mem_load8_ext,
        mem_load32_ext,
        mem_load64_ext,
        init_state_unf,
        list_len_append,
        list_nth_append_l,
        list_nth_append_r,
        enc_le32_len,
        pack_env_len,
        pack_env_load32_claim_len,
        pack_env_load32_cert_len,
        pack_env_pkg_byte,
        pack_env_cert_byte,
        vm_run_spec_from_safe,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::num_lemmas::admit_cf_num_theorems;
    use archive_theories::chkvm::admit_chkvm_v2;

    #[test]
    fn cf_vm_hoare_and_envelope_lemmas_admit_0x07() -> Result<(), String> {
        let mut core = Core::in_memory();
        let chkvm = admit_chkvm_v2(&mut core).map_err(|e| format!("admit_chkvm_v2: {e}"))?;
        let num = admit_cf_num_theorems(&mut core, &chkvm.prov_holw)?;
        let vm = admit_cf_vm_theorems(&mut core, &chkvm, &num)?;
        for &h in &[
            vm.safe_from_ind,
            vm.safe_lt_from_ind,
            vm.safe_step_cont,
            vm.safe_step_guarded,
            vm.safe_step_jz,
            vm.safe_halt_nonaccept,
            vm.bv64_rep_of_nat_lt,
            vm.mem_store64_load64_at,
            vm.mem_store64_load64_disjoint,
            vm.pack_env_len,
            vm.pack_env_load32_claim_len,
            vm.pack_env_load32_cert_len,
            vm.pack_env_pkg_byte,
            vm.pack_env_cert_byte,
            vm.vm_run_spec_from_safe,
        ] {
            let thm = core
                .kernel()
                .get_thm(&h)
                .ok_or_else(|| "vm thm missing in kernel".to_string())?;
            assert!(thm.hyps.is_empty());
            assert_eq!(thm.used_axioms.0 & !0x07, 0);
        }
        Ok(())
    }
}
