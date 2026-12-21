//! Exact 23-opcode 64-bit `ChkISA` VM specification in `0x07`, balanced `ProgTree`
//! (`C_PROG_LEAF`, `C_PROG_NODE`, `C_PROG_LEN`, `C_PROG_FETCH`), 136-byte RO input
//! envelope (`C_PACK_ENV`, `C_BYTES_LEN`, `C_N128`, `C_VM_ACCEPT`, `C_VM_RUN_SPEC`),
//! compositional `0x07` lemmas (`vm_run_compose`, `vm_run_loop_ind`, `vm_run_ro_frame`),
//! `PIN_REFLECT_DEFGRAPH` digest computation, and bit-exact Rust reference executor
//! (`exec_chkisa_ref`) matching `.audit/m2_locked_abi_spec.md` §2, §3.5, §3.7, §5.2.
//!
//! Uses ONLY foundational axioms `0x07` (`HOL_ETA`, `HOL_CHOICE`, `HOL_INFINITY`),
//! ID block `0x3011_xxxx` (zero collisions with legacy `0x3000..0x300C` or reserved
//! `0x3013..0x301B`), and zero `unwrap()`, `expect()`, `panic!()`, `todo!()`,
//! `unimplemented!()`, `unreachable!()`, or `unsafe` in production code.

use holw_core::core::Core;
use holw_core::hol::{ConstSig, HolArena, TermId, TypeId, CONST_CHOICE};
use holw_core::sha256::Hash;
use holw_sdk::v2::{
    compute_defgraph_digest_from_kernel, Digest128, MAX_CHK_ENV, MAX_CHK_FUEL, MAX_CHK_INSTRS,
    REFLECT_PIN_ROOTS, VM_MEM_BYTES,
};
use holw_sdk::{mk_c_and, mk_c_imp, mk_c_true};

use crate::logic::{
    admit_type_with_bijection, mk_app2, mk_app3, mk_app_many, mk_c_cond, mk_c_false, mk_c_forall,
    mk_c_not, mk_c_or, mk_forall_many, mk_fst, mk_lam, mk_lam_many, mk_pair, mk_snd, ty_pair,
    TheoryArena, TheoryProof, TypeBijectionHashes,
};
use crate::nat_list::{mk_append, mk_nat_suc, mk_nat_zero, ty_nat};
use crate::prov_holw_v2::{
    admit_def, admit_prov_holw_v2, admit_tp, admit_unfold, cases_on_prop, cond_if_false,
    cond_if_true, dest_app_res, dest_eq_res, mk_b8_const_app, mk_byte_to_nat, mk_enc_le32,
    mk_list_nth, mk_nat_add, mk_nat_bitop_n, mk_nat_div, mk_nat_le, mk_nat_lit, mk_nat_lt,
    mk_nat_mod, mk_nat_mul, mk_nat_pow2, mk_nat_rec, mk_nat_sub, mk_nat_to_byte, mk_nib_const,
    nat_induction_step, not_true_eq_false_step, prove_nat_lit_neq, register_prov_holw_v2_sigs,
    ty_byte, ty_bytes_v2, ty_nib, ProvHolwV2Theorems, C_LIST_LEN, C_N16, C_N64, C_POW2_16,
    C_POW2_24, C_POW2_32, C_POW2_64, C_POW2_8,
};

// ============================================================================
// Locked Kernel-Template Root IDs (`0x3011_xxxx`, §3.5)
// ============================================================================

pub const C_VM_RUN_SPEC: u32 = 0x3011_0000;
pub const C_PACK_ENV: u32 = 0x3011_0001;
pub const C_VM_ACCEPT: u32 = 0x3011_0002;
pub const C_BYTES_LEN: u32 = 0x3011_0003;
pub const C_N128: u32 = 0x3011_0004;
pub const C_PROG_LEAF: u32 = 0x3011_0011;
pub const C_PROG_NODE: u32 = 0x3011_0012;
pub const C_W32: u32 = 0x3011_0013;

// Internal `ChkISA` types & definitions (`0x3011_0030..0x3011_008F`)
pub const TY_BV64: u32 = 0x3011_0030;
pub const C_ABS_BV64: u32 = 0x3011_0031;
pub const C_REP_BV64: u32 = 0x3011_0032;
pub const C_IS_BV64: u32 = 0x3011_0033;
pub const C_BV64_OF_NAT: u32 = 0x3011_0034;

pub const TY_VMRES: u32 = 0x3011_0035;
pub const C_ABS_VMRES: u32 = 0x3011_0036;
pub const C_REP_VMRES: u32 = 0x3011_0037;
pub const C_IS_VMRES: u32 = 0x3011_0038;
pub const C_VM_REJECT: u32 = 0x3011_0039;
pub const C_VM_FALLBACK: u32 = 0x3011_003A;
pub const C_VM_TRAP: u32 = 0x3011_003B;
pub const C_VM_OOF: u32 = 0x3011_003C;

pub const TY_PROG: u32 = 0x3011_0040;
pub const C_ABS_PROG: u32 = 0x3011_0041;
pub const C_REP_PROG: u32 = 0x3011_0042;
pub const C_PROG_LEAF_REP: u32 = 0x3011_0043;
pub const C_PROG_NODE_REP: u32 = 0x3011_0044;
pub const C_IS_PROG_REP: u32 = 0x3011_0045;
pub const C_PROG_LEN: u32 = 0x3011_0046;
pub const C_PROG_FETCH: u32 = 0x3011_0047;

pub const C_VM_MEM_BYTES: u32 = 0x3011_0050;
pub const C_MAX_CHK_ENV: u32 = 0x3011_0051;
pub const C_POW2_40: u32 = 0x3011_0052;
pub const C_POW2_48: u32 = 0x3011_0053;
pub const C_POW2_56: u32 = 0x3011_0054;

pub const C_STEP_HALT: u32 = 0x3011_0060;
pub const C_STEP_CONT: u32 = 0x3011_0061;
pub const C_REG_SET: u32 = 0x3011_0062;
pub const C_MEM_SET: u32 = 0x3011_0063;
pub const C_MEM_LOAD8: u32 = 0x3011_0064;
pub const C_MEM_LOAD32: u32 = 0x3011_0065;
pub const C_MEM_LOAD64: u32 = 0x3011_0066;
pub const C_MEM_STORE8: u32 = 0x3011_0067;
pub const C_MEM_STORE32: u32 = 0x3011_0068;
pub const C_MEM_STORE64: u32 = 0x3011_0069;

pub const C_VM_INIT_STATE: u32 = 0x3011_0070;
pub const C_VM_STEP_NONSTORE_CTRL: u32 = 0x3011_0071;
pub const C_VM_STEP_NONSTORE: u32 = 0x3011_0072;
pub const C_VM_STEP_STORE: u32 = 0x3011_0073;
pub const C_VM_STEP_SPEC: u32 = 0x3011_0074;
pub const C_VM_EXEC_STATE_N: u32 = 0x3011_0075;
pub const C_VM_EXEC_N: u32 = 0x3011_0076;

// ============================================================================
// Exported Theorem Inventory
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ChkVmV2Theorems {
    pub prov_holw: ProvHolwV2Theorems,

    // Witnessed types & bijections
    pub bv64_bij: TypeBijectionHashes,
    pub vmres_bij: TypeBijectionHashes,
    pub prog_bij: TypeBijectionHashes,

    // VmRes distinctness (used for vacuous postcondition discharge)
    pub vm_reject_neq_accept: Hash,
    pub vm_fallback_neq_accept: Hash,
    pub vm_trap_neq_accept: Hash,
    pub vm_oof_neq_accept: Hash,

    // ProgTree equations
    pub prog_len_leaf: Hash,
    pub prog_len_node: Hash,
    pub prog_fetch_leaf: Hash,
    pub prog_fetch_node: Hash,

    // Step & exec equations
    pub vm_exec_state_zero: Hash,
    pub vm_exec_state_suc: Hash,
    pub vm_exec_zero: Hash,
    pub vm_exec_suc: Hash,
    pub vm_run_spec_def: Hash,
    pub vm_run_spec_unfold: Hash,
    pub pack_env_def: Hash,
    pub pack_env_unfold: Hash,

    // Required compositional 0x07 lemmas (§5.2)
    pub vm_exec_state_compose: Hash,
    pub vm_run_compose: Hash,
    pub vm_run_compose_cont: Hash,
    pub vm_run_compose_halt: Hash,
    pub vm_run_loop_ind: Hash,
    pub vm_run_loop_ind_accept: Hash,
    pub vm_step_ro_frame: Hash,
    pub vm_run_ro_frame: Hash,
}

// ============================================================================
// Type & Term Constructors
// ============================================================================

/// `Word32 = Pair<Pair<Byte, Byte>, Pair<Byte, Byte>>` = `((op, dst), (a, b))`.
pub fn ty_word32(a: &mut HolArena) -> TypeId {
    let byte = ty_byte(a);
    let bb = ty_pair(a, byte, byte);
    ty_pair(a, bb, bb)
}

pub fn ty_bv64(a: &mut HolArena) -> TypeId {
    a.ty_app(TY_BV64, Vec::new())
}

pub fn ty_vmres(a: &mut HolArena) -> TypeId {
    a.ty_app(TY_VMRES, Vec::new())
}

pub fn ty_prog(a: &mut HolArena) -> TypeId {
    a.ty_app(TY_PROG, Vec::new())
}

/// `ProgRep = Pair<Nat, Nat -> Word32>` = `(len, fetch_fn)`.
pub fn ty_prog_rep(a: &mut HolArena) -> TypeId {
    let nat = ty_nat(a);
    let w32 = ty_word32(a);
    let fn_ty = a.ty_fun(nat, w32);
    ty_pair(a, nat, fn_ty)
}

/// `VmState = Pair<Nat -> Bv64, Pair<Nat, Pair<Nat -> Byte, Nat>>>` = `(regs, (pc, (mem, ro_end)))`.
pub fn ty_vm_state(a: &mut HolArena) -> TypeId {
    let nat = ty_nat(a);
    let bv = ty_bv64(a);
    let byte = ty_byte(a);
    let regs = a.ty_fun(nat, bv);
    let mem = a.ty_fun(nat, byte);
    let mem_ro = ty_pair(a, mem, nat);
    let pc_rest = ty_pair(a, nat, mem_ro);
    ty_pair(a, regs, pc_rest)
}

/// `StepRes = Pair<Bool, Pair<VmRes, VmState>>` (`FST=FALSE` => halted, `FST=TRUE` => running).
pub fn ty_step_res(a: &mut HolArena) -> TypeId {
    let b = a.ty_bool();
    let res = ty_vmres(a);
    let st = ty_vm_state(a);
    let inner = ty_pair(a, res, st);
    ty_pair(a, b, inner)
}

/// `CtrlRes = Pair<Bool, Pair<VmRes, Pair<Nat -> Bv64, Nat>>>`.
pub fn ty_ctrl_res(a: &mut HolArena) -> TypeId {
    let b = a.ty_bool();
    let nat = ty_nat(a);
    let bv = ty_bv64(a);
    let res = ty_vmres(a);
    let regs = a.ty_fun(nat, bv);
    let rp = ty_pair(a, regs, nat);
    let inner = ty_pair(a, res, rp);
    ty_pair(a, b, inner)
}

pub fn mk_bv64_of_nat(a: &mut HolArena, n: TermId) -> TermId {
    let c = a.mk_const0(C_BV64_OF_NAT);
    a.mk_app(c, n)
}

pub fn mk_nat_of_bv64(a: &mut HolArena, x: TermId) -> TermId {
    let c = a.mk_const0(C_REP_BV64);
    a.mk_app(c, x)
}

pub fn mk_prog_leaf(a: &mut HolArena, w: TermId) -> TermId {
    let c = a.mk_const0(C_PROG_LEAF);
    a.mk_app(c, w)
}

pub fn mk_prog_node(a: &mut HolArena, l: TermId, r: TermId) -> TermId {
    let c = a.mk_const0(C_PROG_NODE);
    mk_app2(a, c, l, r)
}

pub fn mk_prog_len(a: &mut HolArena, p: TermId) -> TermId {
    let c = a.mk_const0(C_PROG_LEN);
    a.mk_app(c, p)
}

pub fn mk_prog_fetch(a: &mut HolArena, p: TermId, pc: TermId) -> TermId {
    let c = a.mk_const0(C_PROG_FETCH);
    mk_app2(a, c, p, pc)
}

pub fn mk_step_halt(a: &mut HolArena, r: TermId) -> TermId {
    let c = a.mk_const0(C_STEP_HALT);
    a.mk_app(c, r)
}

pub fn mk_step_cont(a: &mut HolArena, s: TermId) -> TermId {
    let c = a.mk_const0(C_STEP_CONT);
    a.mk_app(c, s)
}

pub fn mk_vm_step_spec(a: &mut HolArena, p: TermId, s: TermId) -> TermId {
    let c = a.mk_const0(C_VM_STEP_SPEC);
    mk_app2(a, c, p, s)
}

pub fn mk_vm_exec_state_n(a: &mut HolArena, p: TermId, n: TermId, s: TermId) -> TermId {
    let c = a.mk_const0(C_VM_EXEC_STATE_N);
    mk_app3(a, c, p, n, s)
}

pub fn mk_vm_exec_n(a: &mut HolArena, p: TermId, n: TermId, s: TermId) -> TermId {
    let c = a.mk_const0(C_VM_EXEC_N);
    mk_app3(a, c, p, n, s)
}

pub fn mk_vm_run_spec(a: &mut HolArena, p: TermId, env: TermId, fuel: TermId) -> TermId {
    let c = a.mk_const0(C_VM_RUN_SPEC);
    mk_app3(a, c, p, env, fuel)
}

pub fn mk_pack_env(a: &mut HolArena, h: TermId, p: TermId, cert: TermId) -> TermId {
    let c = a.mk_const0(C_PACK_ENV);
    mk_app3(a, c, h, p, cert)
}

// ============================================================================
// Signature Registration
// ============================================================================

pub fn register_chkvm_v2_sigs(arena: &mut TheoryArena) {
    register_prov_holw_v2_sigs(arena);

    let b = arena.ty_bool();
    let nat = ty_nat(arena);
    let nib = ty_nib(arena);
    let byte = ty_byte(arena);
    let bytes = ty_bytes_v2(arena);
    let w32 = ty_word32(arena);

    arena.type_arities.entry(TY_BV64).or_insert(0);
    arena.type_arities.entry(TY_VMRES).or_insert(0);
    arena.type_arities.entry(TY_PROG).or_insert(0);

    let bv = ty_bv64(arena);
    let res = ty_vmres(arena);
    let prog = ty_prog(arena);
    let prep = ty_prog_rep(arena);
    let st = ty_vm_state(arena);
    let sr = ty_step_res(arena);
    let cr = ty_ctrl_res(arena);
    let regs_ty = arena.ty_fun(nat, bv);
    let mem_ty = arena.ty_fun(nat, byte);

    // W32: Nib^8 -> Word32
    let mut w32_ty = w32;
    for _ in 0..8 {
        w32_ty = arena.ty_fun(nib, w32_ty);
    }
    arena
        .consts
        .entry(C_W32)
        .or_insert(ConstSig { ty_arity: 0, ty: w32_ty });

    // Bv64
    let n_bv = arena.ty_fun(nat, bv);
    let bv_n = arena.ty_fun(bv, nat);
    let n_b = arena.ty_fun(nat, b);
    arena
        .consts
        .entry(C_ABS_BV64)
        .or_insert(ConstSig { ty_arity: 0, ty: n_bv });
    arena
        .consts
        .entry(C_REP_BV64)
        .or_insert(ConstSig { ty_arity: 0, ty: bv_n });
    arena
        .consts
        .entry(C_IS_BV64)
        .or_insert(ConstSig { ty_arity: 0, ty: n_b });
    arena
        .consts
        .entry(C_BV64_OF_NAT)
        .or_insert(ConstSig { ty_arity: 0, ty: n_bv });

    // VmRes
    let n_res = arena.ty_fun(nat, res);
    let res_n = arena.ty_fun(res, nat);
    arena
        .consts
        .entry(C_ABS_VMRES)
        .or_insert(ConstSig { ty_arity: 0, ty: n_res });
    arena
        .consts
        .entry(C_REP_VMRES)
        .or_insert(ConstSig { ty_arity: 0, ty: res_n });
    arena
        .consts
        .entry(C_IS_VMRES)
        .or_insert(ConstSig { ty_arity: 0, ty: n_b });
    for &cid in &[C_VM_REJECT, C_VM_ACCEPT, C_VM_FALLBACK, C_VM_TRAP, C_VM_OOF] {
        arena
            .consts
            .entry(cid)
            .or_insert(ConstSig { ty_arity: 0, ty: res });
    }

    // Prog
    let pr_p = arena.ty_fun(prep, prog);
    let p_pr = arena.ty_fun(prog, prep);
    let w_pr = arena.ty_fun(w32, prep);
    let pr_pr_pr = {
        let t1 = arena.ty_fun(prep, prep);
        arena.ty_fun(prep, t1)
    };
    let pr_b = arena.ty_fun(prep, b);
    let w_p = arena.ty_fun(w32, prog);
    let p_p_p = {
        let t1 = arena.ty_fun(prog, prog);
        arena.ty_fun(prog, t1)
    };
    let p_n = arena.ty_fun(prog, nat);
    let p_n_w = {
        let nw = arena.ty_fun(nat, w32);
        arena.ty_fun(prog, nw)
    };
    arena
        .consts
        .entry(C_ABS_PROG)
        .or_insert(ConstSig { ty_arity: 0, ty: pr_p });
    arena
        .consts
        .entry(C_REP_PROG)
        .or_insert(ConstSig { ty_arity: 0, ty: p_pr });
    arena
        .consts
        .entry(C_PROG_LEAF_REP)
        .or_insert(ConstSig { ty_arity: 0, ty: w_pr });
    arena
        .consts
        .entry(C_PROG_NODE_REP)
        .or_insert(ConstSig { ty_arity: 0, ty: pr_pr_pr });
    arena
        .consts
        .entry(C_IS_PROG_REP)
        .or_insert(ConstSig { ty_arity: 0, ty: pr_b });
    arena
        .consts
        .entry(C_PROG_LEAF)
        .or_insert(ConstSig { ty_arity: 0, ty: w_p });
    arena
        .consts
        .entry(C_PROG_NODE)
        .or_insert(ConstSig { ty_arity: 0, ty: p_p_p });
    arena
        .consts
        .entry(C_PROG_LEN)
        .or_insert(ConstSig { ty_arity: 0, ty: p_n });
    arena
        .consts
        .entry(C_PROG_FETCH)
        .or_insert(ConstSig { ty_arity: 0, ty: p_n_w });

    // Envelope & numeric roots
    let bytes_n = arena.ty_fun(bytes, nat);
    let pack_ty = {
        let t1 = arena.ty_fun(bytes, bytes);
        let t2 = arena.ty_fun(bytes, t1);
        arena.ty_fun(bytes, t2)
    };
    arena
        .consts
        .entry(C_BYTES_LEN)
        .or_insert(ConstSig { ty_arity: 0, ty: bytes_n });
    arena
        .consts
        .entry(C_N128)
        .or_insert(ConstSig { ty_arity: 0, ty: nat });
    arena
        .consts
        .entry(C_PACK_ENV)
        .or_insert(ConstSig { ty_arity: 0, ty: pack_ty });
    for &cid in &[C_VM_MEM_BYTES, C_MAX_CHK_ENV, C_POW2_40, C_POW2_48, C_POW2_56] {
        arena
            .consts
            .entry(cid)
            .or_insert(ConstSig { ty_arity: 0, ty: nat });
    }

    // Step / Memory / VM functions
    let r_sr = arena.ty_fun(res, sr);
    let st_sr = arena.ty_fun(st, sr);
    let reg_set_ty = {
        let t1 = arena.ty_fun(bv, regs_ty);
        let t2 = arena.ty_fun(nat, t1);
        arena.ty_fun(regs_ty, t2)
    };
    let mem_set_ty = {
        let t1 = arena.ty_fun(byte, mem_ty);
        let t2 = arena.ty_fun(nat, t1);
        arena.ty_fun(mem_ty, t2)
    };
    let mem_ld_ty = {
        let nn = arena.ty_fun(nat, nat);
        arena.ty_fun(mem_ty, nn)
    };
    let mem_st_ty = {
        let nm = arena.ty_fun(nat, mem_ty);
        let nnm = arena.ty_fun(nat, nm);
        arena.ty_fun(mem_ty, nnm)
    };
    let init_ty = arena.ty_fun(bytes, st);
    let ctrl_ty = {
        let t1 = arena.ty_fun(mem_ty, cr);
        let t2 = arena.ty_fun(nat, t1);
        let t3 = arena.ty_fun(regs_ty, t2);
        arena.ty_fun(w32, t3)
    };
    let w_st_sr = arena.ty_fun(w32, st_sr);
    let p_st_sr = arena.ty_fun(prog, st_sr);
    let exec_st_ty = {
        let n_st_sr = arena.ty_fun(nat, st_sr);
        arena.ty_fun(prog, n_st_sr)
    };
    let exec_n_ty = {
        let st_r = arena.ty_fun(st, res);
        let n_st_r = arena.ty_fun(nat, st_r);
        arena.ty_fun(prog, n_st_r)
    };
    let run_ty = {
        let bv_r = arena.ty_fun(bv, res);
        let by_bv_r = arena.ty_fun(bytes, bv_r);
        arena.ty_fun(prog, by_bv_r)
    };

    arena
        .consts
        .entry(C_STEP_HALT)
        .or_insert(ConstSig { ty_arity: 0, ty: r_sr });
    arena
        .consts
        .entry(C_STEP_CONT)
        .or_insert(ConstSig { ty_arity: 0, ty: st_sr });
    arena
        .consts
        .entry(C_REG_SET)
        .or_insert(ConstSig { ty_arity: 0, ty: reg_set_ty });
    arena
        .consts
        .entry(C_MEM_SET)
        .or_insert(ConstSig { ty_arity: 0, ty: mem_set_ty });
    for &cid in &[C_MEM_LOAD8, C_MEM_LOAD32, C_MEM_LOAD64] {
        arena
            .consts
            .entry(cid)
            .or_insert(ConstSig { ty_arity: 0, ty: mem_ld_ty });
    }
    for &cid in &[C_MEM_STORE8, C_MEM_STORE32, C_MEM_STORE64] {
        arena
            .consts
            .entry(cid)
            .or_insert(ConstSig { ty_arity: 0, ty: mem_st_ty });
    }
    arena
        .consts
        .entry(C_VM_INIT_STATE)
        .or_insert(ConstSig { ty_arity: 0, ty: init_ty });
    arena
        .consts
        .entry(C_VM_STEP_NONSTORE_CTRL)
        .or_insert(ConstSig { ty_arity: 0, ty: ctrl_ty });
    arena
        .consts
        .entry(C_VM_STEP_NONSTORE)
        .or_insert(ConstSig { ty_arity: 0, ty: w_st_sr });
    arena
        .consts
        .entry(C_VM_STEP_STORE)
        .or_insert(ConstSig { ty_arity: 0, ty: w_st_sr });
    arena
        .consts
        .entry(C_VM_STEP_SPEC)
        .or_insert(ConstSig { ty_arity: 0, ty: p_st_sr });
    arena
        .consts
        .entry(C_VM_EXEC_STATE_N)
        .or_insert(ConstSig { ty_arity: 0, ty: exec_st_ty });
    arena
        .consts
        .entry(C_VM_EXEC_N)
        .or_insert(ConstSig { ty_arity: 0, ty: exec_n_ty });
    arena
        .consts
        .entry(C_VM_RUN_SPEC)
        .or_insert(ConstSig { ty_arity: 0, ty: run_ty });
}

// ============================================================================
// RHS Builders (Zero Nested `&mut a` Calls!)
// ============================================================================

fn mk_w32_rhs(a: &mut HolArena) -> TermId {
    let nib = ty_nib(a);
    let byte = ty_byte(a);
    let bb = ty_pair(a, byte, byte);
    let n0 = a.mk_fvar(0, nib);
    let n1 = a.mk_fvar(1, nib);
    let n2 = a.mk_fvar(2, nib);
    let n3 = a.mk_fvar(3, nib);
    let n4 = a.mk_fvar(4, nib);
    let n5 = a.mk_fvar(5, nib);
    let n6 = a.mk_fvar(6, nib);
    let n7 = a.mk_fvar(7, nib);
    let b0 = mk_b8_const_app(a, n0, n1);
    let b1 = mk_b8_const_app(a, n2, n3);
    let b2 = mk_b8_const_app(a, n4, n5);
    let b3 = mk_b8_const_app(a, n6, n7);
    let lo = mk_pair(a, byte, byte, b0, b1);
    let hi = mk_pair(a, byte, byte, b2, b3);
    let body = mk_pair(a, bb, bb, lo, hi);
    mk_lam_many(
        a,
        &[
            (0, nib),
            (1, nib),
            (2, nib),
            (3, nib),
            (4, nib),
            (5, nib),
            (6, nib),
            (7, nib),
        ],
        body,
    )
}

fn mk_is_bv64_rhs(a: &mut HolArena) -> TermId {
    let nat = ty_nat(a);
    let vn = a.mk_fvar(0, nat);
    let p64 = a.mk_const0(C_POW2_64);
    let body = mk_nat_lt(a, vn, p64);
    mk_lam(a, 0, nat, body)
}

fn mk_bv64_of_nat_rhs(a: &mut HolArena) -> TermId {
    let nat = ty_nat(a);
    let vn = a.mk_fvar(0, nat);
    let p64 = a.mk_const0(C_POW2_64);
    let m = mk_nat_mod(a, vn, p64);
    let abs = a.mk_const0(C_ABS_BV64);
    let body = a.mk_app(abs, m);
    mk_lam(a, 0, nat, body)
}

fn mk_is_vmres_rhs(a: &mut HolArena) -> TermId {
    let nat = ty_nat(a);
    let vn = a.mk_fvar(0, nat);
    let n5 = mk_nat_lit(a, 5);
    let body = mk_nat_lt(a, vn, n5);
    mk_lam(a, 0, nat, body)
}

fn mk_prog_leaf_rep_rhs(a: &mut HolArena) -> TermId {
    let nat = ty_nat(a);
    let w32 = ty_word32(a);
    let fn_ty = a.ty_fun(nat, w32);
    let vw = a.mk_fvar(0, w32);
    let n1 = mk_nat_lit(a, 1);
    let f = mk_lam(a, 1, nat, vw);
    let body = mk_pair(a, nat, fn_ty, n1, f);
    mk_lam(a, 0, w32, body)
}

fn mk_prog_node_rep_rhs(a: &mut HolArena) -> TermId {
    let nat = ty_nat(a);
    let w32 = ty_word32(a);
    let fn_ty = a.ty_fun(nat, w32);
    let prep = ty_prog_rep(a);
    let vl = a.mk_fvar(0, prep);
    let vr = a.mk_fvar(1, prep);
    let vi = a.mk_fvar(2, nat);
    let len_l = mk_fst(a, nat, fn_ty, vl);
    let len_r = mk_fst(a, nat, fn_ty, vr);
    let fn_l = mk_snd(a, nat, fn_ty, vl);
    let fn_r = mk_snd(a, nat, fn_ty, vr);
    let sum_len = mk_nat_add(a, len_l, len_r);
    let i_lt = mk_nat_lt(a, vi, len_l);
    let li = a.mk_app(fn_l, vi);
    let diff = mk_nat_sub(a, vi, len_l);
    let ri = a.mk_app(fn_r, diff);
    let lookup_body = mk_c_cond(a, w32, i_lt, li, ri);
    let lookup_fn = mk_lam(a, 2, nat, lookup_body);
    let body = mk_pair(a, nat, fn_ty, sum_len, lookup_fn);
    mk_lam_many(a, &[(0, prep), (1, prep)], body)
}

fn mk_is_prog_rep_closed_body(a: &mut HolArena, vp: TermId) -> TermId {
    let w32 = ty_word32(a);
    let prep = ty_prog_rep(a);
    let vw = a.mk_fvar(2, w32);
    let vl = a.mk_fvar(3, prep);
    let vr = a.mk_fvar(4, prep);
    let cl = a.mk_const0(C_PROG_LEAF_REP);
    let cn = a.mk_const0(C_PROG_NODE_REP);
    let lr = a.mk_app(cl, vw);
    let p_lr = a.mk_app(vp, lr);
    let c1 = mk_c_forall(a, 2, w32, p_lr);
    let pl = a.mk_app(vp, vl);
    let pr = a.mk_app(vp, vr);
    let pl_pr = mk_c_and(a, pl, pr);
    let nr = mk_app2(a, cn, vl, vr);
    let p_nr = a.mk_app(vp, nr);
    let imp = mk_c_imp(a, pl_pr, p_nr);
    let c2 = mk_forall_many(a, &[(3, prep), (4, prep)], imp);
    mk_c_and(a, c1, c2)
}

fn mk_is_prog_rep_rhs(a: &mut HolArena) -> TermId {
    let b = a.ty_bool();
    let prep = ty_prog_rep(a);
    let pty = a.ty_fun(prep, b);
    let vx = a.mk_fvar(0, prep);
    let vp = a.mk_fvar(1, pty);
    let closed = mk_is_prog_rep_closed_body(a, vp);
    let px = a.mk_app(vp, vx);
    let imp = mk_c_imp(a, closed, px);
    let body = mk_c_forall(a, 1, pty, imp);
    mk_lam(a, 0, prep, body)
}

fn mk_is_prog_rep_unf_schema(a: &mut HolArena) -> TermId {
    let b = a.ty_bool();
    let prep = ty_prog_rep(a);
    let pty = a.ty_fun(prep, b);
    let vx = a.mk_fvar(0, prep);
    let vp = a.mk_fvar(1, pty);
    let is_c = a.mk_const0(C_IS_PROG_REP);
    let lhs = a.mk_app(is_c, vx);
    let closed = mk_is_prog_rep_closed_body(a, vp);
    let px = a.mk_app(vp, vx);
    let imp = mk_c_imp(a, closed, px);
    let rhs = mk_c_forall(a, 1, pty, imp);
    a.mk_eq_typed(b, lhs, rhs)
}

fn mk_prog_leaf_rhs(a: &mut HolArena) -> TermId {
    let w32 = ty_word32(a);
    let vw = a.mk_fvar(0, w32);
    let abs = a.mk_const0(C_ABS_PROG);
    let lr = a.mk_const0(C_PROG_LEAF_REP);
    let lrw = a.mk_app(lr, vw);
    let body = a.mk_app(abs, lrw);
    mk_lam(a, 0, w32, body)
}

fn mk_prog_node_rhs(a: &mut HolArena) -> TermId {
    let prog = ty_prog(a);
    let vl = a.mk_fvar(0, prog);
    let vr = a.mk_fvar(1, prog);
    let abs = a.mk_const0(C_ABS_PROG);
    let rep = a.mk_const0(C_REP_PROG);
    let nr = a.mk_const0(C_PROG_NODE_REP);
    let rl = a.mk_app(rep, vl);
    let rr = a.mk_app(rep, vr);
    let combined = mk_app2(a, nr, rl, rr);
    let body = a.mk_app(abs, combined);
    mk_lam_many(a, &[(0, prog), (1, prog)], body)
}

fn mk_prog_len_rhs(a: &mut HolArena) -> TermId {
    let nat = ty_nat(a);
    let w32 = ty_word32(a);
    let fn_ty = a.ty_fun(nat, w32);
    let prog = ty_prog(a);
    let vp = a.mk_fvar(0, prog);
    let rep = a.mk_const0(C_REP_PROG);
    let rp = a.mk_app(rep, vp);
    let body = mk_fst(a, nat, fn_ty, rp);
    mk_lam(a, 0, prog, body)
}

fn mk_prog_fetch_rhs(a: &mut HolArena) -> TermId {
    let nat = ty_nat(a);
    let w32 = ty_word32(a);
    let fn_ty = a.ty_fun(nat, w32);
    let prog = ty_prog(a);
    let vp = a.mk_fvar(0, prog);
    let vpc = a.mk_fvar(1, nat);
    let rep = a.mk_const0(C_REP_PROG);
    let rp = a.mk_app(rep, vp);
    let f = mk_snd(a, nat, fn_ty, rp);
    let body = a.mk_app(f, vpc);
    mk_lam_many(a, &[(0, prog), (1, nat)], body)
}

fn mk_bytes_len_rhs(a: &mut HolArena) -> TermId {
    let byte = ty_byte(a);
    a.mk_const(C_LIST_LEN, vec![byte])
}

fn mk_n128_rhs(a: &mut HolArena) -> TermId {
    let n64 = a.mk_const0(C_N64);
    mk_nat_add(a, n64, n64)
}

fn mk_pack_env_rhs(a: &mut HolArena) -> TermId {
    let byte = ty_byte(a);
    let bytes = ty_bytes_v2(a);
    let vh = a.mk_fvar(0, bytes);
    let vp = a.mk_fvar(1, bytes);
    let vc = a.mk_fvar(2, bytes);
    let len_c = a.mk_const0(C_BYTES_LEN);
    let lp = a.mk_app(len_c, vp);
    let lc = a.mk_app(len_c, vc);
    let ep = mk_enc_le32(a, lp);
    let ec = mk_enc_le32(a, lc);
    let t1 = mk_append(a, byte, vp, vc);
    let t2 = mk_append(a, byte, ec, t1);
    let t3 = mk_append(a, byte, ep, t2);
    let body = mk_append(a, byte, vh, t3);
    mk_lam_many(a, &[(0, bytes), (1, bytes), (2, bytes)], body)
}

fn mk_step_halt_rhs(a: &mut HolArena) -> TermId {
    let b = a.ty_bool();
    let res = ty_vmres(a);
    let st = ty_vm_state(a);
    let inner_ty = ty_pair(a, res, st);
    let vr = a.mk_fvar(0, res);
    let ch = a.mk_const(CONST_CHOICE, vec![st]);
    let ct = mk_c_true(a);
    let pred = mk_lam(a, 1, st, ct);
    let arb_st = a.mk_app(ch, pred);
    let cf = mk_c_false(a);
    let inner = mk_pair(a, res, st, vr, arb_st);
    let body = mk_pair(a, b, inner_ty, cf, inner);
    mk_lam(a, 0, res, body)
}

fn mk_step_cont_rhs(a: &mut HolArena) -> TermId {
    let b = a.ty_bool();
    let res = ty_vmres(a);
    let st = ty_vm_state(a);
    let inner_ty = ty_pair(a, res, st);
    let vs = a.mk_fvar(0, st);
    let ct = mk_c_true(a);
    let rej = a.mk_const0(C_VM_REJECT);
    let inner = mk_pair(a, res, st, rej, vs);
    let body = mk_pair(a, b, inner_ty, ct, inner);
    mk_lam(a, 0, st, body)
}

fn mk_reg_set_rhs(a: &mut HolArena) -> TermId {
    let nat = ty_nat(a);
    let bv = ty_bv64(a);
    let regs_ty = a.ty_fun(nat, bv);
    let vregs = a.mk_fvar(0, regs_ty);
    let vr = a.mk_fvar(1, nat);
    let vv = a.mk_fvar(2, bv);
    let vi = a.mk_fvar(3, nat);
    let eq = a.mk_eq_typed(nat, vi, vr);
    let old = a.mk_app(vregs, vi);
    let body = mk_c_cond(a, bv, eq, vv, old);
    mk_lam_many(a, &[(0, regs_ty), (1, nat), (2, bv), (3, nat)], body)
}

fn mk_mem_set_rhs(a: &mut HolArena) -> TermId {
    let nat = ty_nat(a);
    let byte = ty_byte(a);
    let mem_ty = a.ty_fun(nat, byte);
    let vmem = a.mk_fvar(0, mem_ty);
    let vidx = a.mk_fvar(1, nat);
    let vb = a.mk_fvar(2, byte);
    let vi = a.mk_fvar(3, nat);
    let eq = a.mk_eq_typed(nat, vi, vidx);
    let old = a.mk_app(vmem, vi);
    let body = mk_c_cond(a, byte, eq, vb, old);
    mk_lam_many(a, &[(0, mem_ty), (1, nat), (2, byte), (3, nat)], body)
}

fn mk_mem_load8_rhs(a: &mut HolArena) -> TermId {
    let nat = ty_nat(a);
    let byte = ty_byte(a);
    let mem_ty = a.ty_fun(nat, byte);
    let vmem = a.mk_fvar(0, mem_ty);
    let vea = a.mk_fvar(1, nat);
    let b0 = a.mk_app(vmem, vea);
    let body = mk_byte_to_nat(a, b0);
    mk_lam_many(a, &[(0, mem_ty), (1, nat)], body)
}

fn mk_mem_load32_rhs(a: &mut HolArena) -> TermId {
    let nat = ty_nat(a);
    let byte = ty_byte(a);
    let mem_ty = a.ty_fun(nat, byte);
    let vmem = a.mk_fvar(0, mem_ty);
    let vea = a.mk_fvar(1, nat);
    let n1 = mk_nat_lit(a, 1);
    let n2 = mk_nat_lit(a, 2);
    let n3 = mk_nat_lit(a, 3);
    let ea1 = mk_nat_add(a, vea, n1);
    let ea2 = mk_nat_add(a, vea, n2);
    let ea3 = mk_nat_add(a, vea, n3);
    let b0 = { let _m57 = a.mk_app(vmem, vea); mk_byte_to_nat(a, _m57) };
    let b1 = { let _m56 = a.mk_app(vmem, ea1); mk_byte_to_nat(a, _m56) };
    let b2 = { let _m55 = a.mk_app(vmem, ea2); mk_byte_to_nat(a, _m55) };
    let b3 = { let _m54 = a.mk_app(vmem, ea3); mk_byte_to_nat(a, _m54) };
    let p8 = a.mk_const0(C_POW2_8);
    let p16 = a.mk_const0(C_POW2_16);
    let p24 = a.mk_const0(C_POW2_24);
    let t1 = mk_nat_mul(a, b1, p8);
    let t2 = mk_nat_mul(a, b2, p16);
    let t3 = mk_nat_mul(a, b3, p24);
    let s01 = mk_nat_add(a, b0, t1);
    let s23 = mk_nat_add(a, t2, t3);
    let body = mk_nat_add(a, s01, s23);
    mk_lam_many(a, &[(0, mem_ty), (1, nat)], body)
}

fn mk_mem_load64_rhs(a: &mut HolArena) -> TermId {
    let nat = ty_nat(a);
    let byte = ty_byte(a);
    let mem_ty = a.ty_fun(nat, byte);
    let vmem = a.mk_fvar(0, mem_ty);
    let vea = a.mk_fvar(1, nat);
    let ld32 = a.mk_const0(C_MEM_LOAD32);
    let lo = mk_app2(a, ld32, vmem, vea);
    let n4 = mk_nat_lit(a, 4);
    let ea4 = mk_nat_add(a, vea, n4);
    let hi = mk_app2(a, ld32, vmem, ea4);
    let p32 = a.mk_const0(C_POW2_32);
    let hi_s = mk_nat_mul(a, hi, p32);
    let body = mk_nat_add(a, lo, hi_s);
    mk_lam_many(a, &[(0, mem_ty), (1, nat)], body)
}

fn mk_mem_store8_rhs(a: &mut HolArena) -> TermId {
    let nat = ty_nat(a);
    let byte = ty_byte(a);
    let mem_ty = a.ty_fun(nat, byte);
    let vmem = a.mk_fvar(0, mem_ty);
    let vea = a.mk_fvar(1, nat);
    let vval = a.mk_fvar(2, nat);
    let mset = a.mk_const0(C_MEM_SET);
    let b0 = mk_nat_to_byte(a, vval);
    let body = mk_app3(a, mset, vmem, vea, b0);
    mk_lam_many(a, &[(0, mem_ty), (1, nat), (2, nat)], body)
}

fn mk_mem_store32_rhs(a: &mut HolArena) -> TermId {
    let nat = ty_nat(a);
    let byte = ty_byte(a);
    let mem_ty = a.ty_fun(nat, byte);
    let vmem = a.mk_fvar(0, mem_ty);
    let vea = a.mk_fvar(1, nat);
    let vval = a.mk_fvar(2, nat);
    let mset = a.mk_const0(C_MEM_SET);
    let p8 = a.mk_const0(C_POW2_8);
    let p16 = a.mk_const0(C_POW2_16);
    let p24 = a.mk_const0(C_POW2_24);
    let n1 = mk_nat_lit(a, 1);
    let n2 = mk_nat_lit(a, 2);
    let n3 = mk_nat_lit(a, 3);
    let ea1 = mk_nat_add(a, vea, n1);
    let ea2 = mk_nat_add(a, vea, n2);
    let ea3 = mk_nat_add(a, vea, n3);
    let b0 = mk_nat_to_byte(a, vval);
    let q1 = mk_nat_div(a, vval, p8);
    let b1 = mk_nat_to_byte(a, q1);
    let q2 = mk_nat_div(a, vval, p16);
    let b2 = mk_nat_to_byte(a, q2);
    let q3 = mk_nat_div(a, vval, p24);
    let b3 = mk_nat_to_byte(a, q3);
    let m1 = mk_app3(a, mset, vmem, vea, b0);
    let m2 = mk_app3(a, mset, m1, ea1, b1);
    let m3 = mk_app3(a, mset, m2, ea2, b2);
    let m4 = mk_app3(a, mset, m3, ea3, b3);
    mk_lam_many(a, &[(0, mem_ty), (1, nat), (2, nat)], m4)
}

fn mk_mem_store64_rhs(a: &mut HolArena) -> TermId {
    let nat = ty_nat(a);
    let byte = ty_byte(a);
    let mem_ty = a.ty_fun(nat, byte);
    let vmem = a.mk_fvar(0, mem_ty);
    let vea = a.mk_fvar(1, nat);
    let vval = a.mk_fvar(2, nat);
    let st32 = a.mk_const0(C_MEM_STORE32);
    let p32 = a.mk_const0(C_POW2_32);
    let n4 = mk_nat_lit(a, 4);
    let ea4 = mk_nat_add(a, vea, n4);
    let hi = mk_nat_div(a, vval, p32);
    let m1 = mk_app3(a, st32, vmem, vea, vval);
    let m2 = mk_app3(a, st32, m1, ea4, hi);
    mk_lam_many(a, &[(0, mem_ty), (1, nat), (2, nat)], m2)
}

fn mk_vm_init_state_rhs(a: &mut HolArena) -> TermId {
    let b = a.ty_bool();
    let nat = ty_nat(a);
    let bv = ty_bv64(a);
    let byte = ty_byte(a);
    let bytes = ty_bytes_v2(a);
    let regs_ty = a.ty_fun(nat, bv);
    let mem_ty = a.ty_fun(nat, byte);
    let mem_ro_ty = ty_pair(a, mem_ty, nat);
    let pc_rest_ty = ty_pair(a, nat, mem_ro_ty);

    let venv = a.mk_fvar(0, bytes);
    let vi = a.mk_fvar(1, nat);
    let nz = mk_nat_zero(a);
    let bv0 = mk_bv64_of_nat(a, nz);
    let regs0 = mk_lam(a, 1, nat, bv0);
    let blen_c = a.mk_const0(C_BYTES_LEN);
    let env_len = a.mk_app(blen_c, venv);
    let i_lt = mk_nat_lt(a, vi, env_len);
    let nth_i = mk_list_nth(a, byte, venv, vi);
    let env_i = mk_snd(a, b, byte, nth_i);
    let nib0 = mk_nib_const(a, 0);
    let zero_byte = mk_b8_const_app(a, nib0, nib0);
    let mem_body = mk_c_cond(a, byte, i_lt, env_i, zero_byte);
    let mem0 = mk_lam(a, 1, nat, mem_body);
    let mem_ro = mk_pair(a, mem_ty, nat, mem0, env_len);
    let pc_rest = mk_pair(a, nat, mem_ro_ty, nz, mem_ro);
    let body = mk_pair(a, regs_ty, pc_rest_ty, regs0, pc_rest);
    mk_lam(a, 0, bytes, body)
}

/// Exact 20 non-store opcodes (`0..16`, `20..22`) + `op >= 23` trap returning `CtrlRes`
/// (`(running, (res, (regs', pc')))`) so memory and `ro_end` are untouched by construction!
fn mk_vm_step_nonstore_ctrl_rhs(a: &mut HolArena) -> TermId {
    let b = a.ty_bool();
    let nat = ty_nat(a);
    let bv = ty_bv64(a);
    let byte = ty_byte(a);
    let bb = ty_pair(a, byte, byte);
    let w32 = ty_word32(a);
    let res = ty_vmres(a);
    let regs_ty = a.ty_fun(nat, bv);
    let mem_ty = a.ty_fun(nat, byte);
    let rp_ty = ty_pair(a, regs_ty, nat);
    let inner_ty = ty_pair(a, res, rp_ty);
    let cr = ty_ctrl_res(a);

    let vw = a.mk_fvar(0, w32);
    let vregs = a.mk_fvar(1, regs_ty);
    let vpc = a.mk_fvar(2, nat);
    let vmem = a.mk_fvar(3, mem_ty);

    let ct = mk_c_true(a);
    let cf = mk_c_false(a);
    let nz = mk_nat_zero(a);
    let n1 = mk_nat_lit(a, 1);
    let n2 = mk_nat_lit(a, 2);
    let n3 = mk_nat_lit(a, 3);
    let n4 = mk_nat_lit(a, 4);
    let n8 = mk_nat_lit(a, 8);
    let n16 = a.mk_const0(C_N16);
    let n64 = a.mk_const0(C_N64);
    let n128 = a.mk_const0(C_N128);
    let p8 = a.mk_const0(C_POW2_8);
    let p16 = a.mk_const0(C_POW2_16);
    let p32 = a.mk_const0(C_POW2_32);
    let p48 = a.mk_const0(C_POW2_48);
    let p64 = a.mk_const0(C_POW2_64);
    let mem_cap = a.mk_const0(C_VM_MEM_BYTES);
    let rej = a.mk_const0(C_VM_REJECT);
    let trap_v = a.mk_const0(C_VM_TRAP);
    let rset_c = a.mk_const0(C_REG_SET);
    let pc_next = mk_nat_suc(a, vpc);

    let mk_ctrl_halt = |a: &mut HolArena, r: TermId| -> TermId {
        let rp = mk_pair(a, regs_ty, nat, vregs, vpc);
        let inn = mk_pair(a, res, rp_ty, r, rp);
        mk_pair(a, b, inner_ty, cf, inn)
    };
    let mk_ctrl_cont = |a: &mut HolArena, nr: TermId, npc: TermId| -> TermId {
        let rp = mk_pair(a, regs_ty, nat, nr, npc);
        let inn = mk_pair(a, res, rp_ty, rej, rp);
        mk_pair(a, b, inner_ty, ct, inn)
    };
    let trap = mk_ctrl_halt(a, trap_v);

    // Decode bytes `(op, dst, a, b)` from `Word32 = ((op, dst), (a, b))`
    let w_lo = mk_fst(a, bb, bb, vw);
    let w_hi = mk_snd(a, bb, bb, vw);
    let op_b = mk_fst(a, byte, byte, w_lo);
    let dst_b = mk_snd(a, byte, byte, w_lo);
    let a_b = mk_fst(a, byte, byte, w_hi);
    let b_b = mk_snd(a, byte, byte, w_hi);
    let op = mk_byte_to_nat(a, op_b);
    let dst = mk_byte_to_nat(a, dst_b);
    let fa = mk_byte_to_nat(a, a_b);
    let fb = mk_byte_to_nat(a, b_b);

    let r_dst = mk_nat_lt(a, dst, n16);
    let r_a = mk_nat_lt(a, fa, n16);
    let r_b = mk_nat_lt(a, fb, n16);
    let z_dst = a.mk_eq_typed(nat, dst, nz);
    let z_a = a.mk_eq_typed(nat, fa, nz);
    let z_b = a.mk_eq_typed(nat, fb, nz);
    let ok_rrr = { let _m53 = mk_c_and(a, r_a, r_b); mk_c_and(a, r_dst, _m53) };
    let ok_rr = mk_c_and(a, r_dst, r_a);

    let reg_d_bv = a.mk_app(vregs, dst);
    let reg_a_bv = a.mk_app(vregs, fa);
    let reg_b_bv = a.mk_app(vregs, fb);
    let rd = mk_nat_of_bv64(a, reg_d_bv);
    let ra = mk_nat_of_bv64(a, reg_a_bv);
    let rb = mk_nat_of_bv64(a, reg_b_bv);
    let imm16 = {
        let hi = mk_nat_mul(a, fb, p8);
        mk_nat_add(a, fa, hi)
    };

    // Helper: write `bv64_of_nat val` to `regs[dst]` and advance `pc+1` under guard `ok`
    let mk_alu = |a: &mut HolArena, ok: TermId, val_nat: TermId| -> TermId {
        let bv_v = mk_bv64_of_nat(a, val_nat);
        let nr = mk_app3(a, rset_c, vregs, dst, bv_v);
        let cont = mk_ctrl_cont(a, nr, pc_next);
        mk_c_cond(a, cr, ok, cont, trap)
    };

    // op 0: CONST (MOVZ / MOVK lanes, dst bit 7 == 0 <=> dst < 128)
    let op0 = {
        let ok0 = mk_nat_lt(a, dst, n128);
        let reg = mk_nat_mod(a, dst, n16);
        let d16 = mk_nat_div(a, dst, n16);
        let lane = mk_nat_mod(a, d16, n4);
        let d64 = mk_nat_div(a, dst, n64);
        let keep = mk_nat_mod(a, d64, n2);
        let l_is_0 = a.mk_eq_typed(nat, lane, nz);
        let l_is_1 = a.mk_eq_typed(nat, lane, n1);
        let l_is_2 = a.mk_eq_typed(nat, lane, n2);
        let sp2 = mk_c_cond(a, nat, l_is_2, p32, p48);
        let sp1 = mk_c_cond(a, nat, l_is_1, p16, sp2);
        let sp = mk_c_cond(a, nat, l_is_0, n1, sp1);
        let sh2 = mk_c_cond(a, nat, l_is_2, p48, p64);
        let sh1 = mk_c_cond(a, nat, l_is_1, p32, sh2);
        let sp_hi = mk_c_cond(a, nat, l_is_0, p16, sh1);
        let shifted = mk_nat_mul(a, imm16, sp);
        let old_bv = a.mk_app(vregs, reg);
        let old = mk_nat_of_bv64(a, old_bv);
        let hi_q = mk_nat_div(a, old, sp_hi);
        let hi_part = mk_nat_mul(a, hi_q, sp_hi);
        let lo_part = mk_nat_mod(a, old, sp);
        let mid_sum = mk_nat_add(a, hi_part, shifted);
        let movk_nat = mk_nat_add(a, mid_sum, lo_part);
        let is_movz = a.mk_eq_typed(nat, keep, nz);
        let final_nat = mk_c_cond(a, nat, is_movz, shifted, movk_nat);
        let bv_v = mk_bv64_of_nat(a, final_nat);
        let nr = mk_app3(a, rset_c, vregs, reg, bv_v);
        let cont = mk_ctrl_cont(a, nr, pc_next);
        mk_c_cond(a, cr, ok0, cont, trap)
    };

    // op 1: MOV
    let op1 = {
        let ok1 = mk_c_and(a, ok_rr, z_b);
        let nr = mk_app3(a, rset_c, vregs, dst, reg_a_bv);
        let cont = mk_ctrl_cont(a, nr, pc_next);
        mk_c_cond(a, cr, ok1, cont, trap)
    };

    // op 2..4: ADD, SUB, MUL
    let op2 = {
        let sum = mk_nat_add(a, ra, rb);
        mk_alu(a, ok_rrr, sum)
    };
    let op3 = {
        let ra_p = mk_nat_add(a, ra, p64);
        let diff = mk_nat_sub(a, ra_p, rb);
        mk_alu(a, ok_rrr, diff)
    };
    let op4 = {
        let prod = mk_nat_mul(a, ra, rb);
        mk_alu(a, ok_rrr, prod)
    };

    // op 5..6: DIVU, MODU (zero divisor traps!)
    let rb_nz = {
        let rb0 = a.mk_eq_typed(nat, rb, nz);
        mk_c_not(a, rb0)
    };
    let ok_div = mk_c_and(a, ok_rrr, rb_nz);
    let op5 = {
        let q = mk_nat_div(a, ra, rb);
        mk_alu(a, ok_div, q)
    };
    let op6 = {
        let m = mk_nat_mod(a, ra, rb);
        mk_alu(a, ok_div, m)
    };

    // op 7..9: AND, OR, XOR
    let op7 = {
        let and_c = a.mk_const0(holw_sdk::C_AND);
        let v = mk_nat_bitop_n(a, and_c, ra, rb, n64);
        mk_alu(a, ok_rrr, v)
    };
    let op8 = {
        let or_c = a.mk_const0(crate::logic::C_OR);
        let v = mk_nat_bitop_n(a, or_c, ra, rb, n64);
        mk_alu(a, ok_rrr, v)
    };
    let op9 = {
        let vx = a.mk_fvar(10, b);
        let vy = a.mk_fvar(11, b);
        let eq = a.mk_eq_typed(b, vx, vy);
        let neq = mk_c_not(a, eq);
        let xor_fn = mk_lam_many(a, &[(10, b), (11, b)], neq);
        let v = mk_nat_bitop_n(a, xor_fn, ra, rb, n64);
        mk_alu(a, ok_rrr, v)
    };

    // op 10..11: SHL, SHRU (`rb & 63`)
    let sh_amt = mk_nat_mod(a, rb, n64);
    let sh_pow = mk_nat_pow2(a, sh_amt);
    let op10 = {
        let v = mk_nat_mul(a, ra, sh_pow);
        mk_alu(a, ok_rrr, v)
    };
    let op11 = {
        let v = mk_nat_div(a, ra, sh_pow);
        mk_alu(a, ok_rrr, v)
    };

    // op 12..13: EQ, LTU
    let op12 = {
        let eq = a.mk_eq_typed(nat, ra, rb);
        let v = mk_c_cond(a, nat, eq, n1, nz);
        mk_alu(a, ok_rrr, v)
    };
    let op13 = {
        let lt = mk_nat_lt(a, ra, rb);
        let v = mk_c_cond(a, nat, lt, n1, nz);
        mk_alu(a, ok_rrr, v)
    };

    // op 14..16: LOAD8, LOAD32, LOAD64 (`ea = regs[a] + imm8`)
    let ea = mk_nat_add(a, ra, fb);
    let op14 = {
        let end = mk_nat_add(a, ea, n1);
        let inb = mk_nat_le(a, end, mem_cap);
        let ok = mk_c_and(a, ok_rr, inb);
        let ld = a.mk_const0(C_MEM_LOAD8);
        let v = mk_app2(a, ld, vmem, ea);
        mk_alu(a, ok, v)
    };
    let op15 = {
        let end = mk_nat_add(a, ea, n4);
        let inb = mk_nat_le(a, end, mem_cap);
        let ok = mk_c_and(a, ok_rr, inb);
        let ld = a.mk_const0(C_MEM_LOAD32);
        let v = mk_app2(a, ld, vmem, ea);
        mk_alu(a, ok, v)
    };
    let op16 = {
        let end = mk_nat_add(a, ea, n8);
        let inb = mk_nat_le(a, end, mem_cap);
        let ok = mk_c_and(a, ok_rr, inb);
        let ld = a.mk_const0(C_MEM_LOAD64);
        let v = mk_app2(a, ld, vmem, ea);
        mk_alu(a, ok, v)
    };

    // op 20: JZ
    let op20 = {
        let rd0 = a.mk_eq_typed(nat, rd, nz);
        let npc = mk_c_cond(a, nat, rd0, imm16, pc_next);
        let cont = mk_ctrl_cont(a, vregs, npc);
        mk_c_cond(a, cr, r_dst, cont, trap)
    };

    // op 21: JMP (`dst == 0`)
    let op21 = {
        let cont = mk_ctrl_cont(a, vregs, imm16);
        mk_c_cond(a, cr, z_dst, cont, trap)
    };

    // op 22: HALT (`a == 0 /\ b == 0 /\ dst <= 2`)
    let op22 = {
        let d_le2 = mk_nat_le(a, dst, n2);
        let ab0 = mk_c_and(a, z_a, z_b);
        let ok22 = mk_c_and(a, ab0, d_le2);
        let abs_r = a.mk_const0(C_ABS_VMRES);
        let r_val = a.mk_app(abs_r, dst);
        let h_res = mk_ctrl_halt(a, r_val);
        mk_c_cond(a, cr, ok22, h_res, trap)
    };

    // Dispatch table over `op` (`0..16`, `20..22`, else `trap`)
    let cases: [(u32, TermId); 20] = [
        (0, op0),
        (1, op1),
        (2, op2),
        (3, op3),
        (4, op4),
        (5, op5),
        (6, op6),
        (7, op7),
        (8, op8),
        (9, op9),
        (10, op10),
        (11, op11),
        (12, op12),
        (13, op13),
        (14, op14),
        (15, op15),
        (16, op16),
        (20, op20),
        (21, op21),
        (22, op22),
    ];
    let _ = n3;
    let mut acc = trap;
    for &(code, branch) in cases.iter().rev() {
        let k = mk_nat_lit(a, code);
        let eq = a.mk_eq_typed(nat, op, k);
        acc = mk_c_cond(a, cr, eq, branch, acc);
    }
    mk_lam_many(a, &[(0, w32), (1, regs_ty), (2, nat), (3, mem_ty)], acc)
}

fn mk_vm_step_nonstore_rhs(a: &mut HolArena) -> TermId {
    let b = a.ty_bool();
    let nat = ty_nat(a);
    let bv = ty_bv64(a);
    let byte = ty_byte(a);
    let w32 = ty_word32(a);
    let res = ty_vmres(a);
    let regs_ty = a.ty_fun(nat, bv);
    let mem_ty = a.ty_fun(nat, byte);
    let mem_ro_ty = ty_pair(a, mem_ty, nat);
    let pc_rest_ty = ty_pair(a, nat, mem_ro_ty);
    let st = ty_vm_state(a);
    let sr = ty_step_res(a);
    let rp_ty = ty_pair(a, regs_ty, nat);
    let c_inn_ty = ty_pair(a, res, rp_ty);

    let vw = a.mk_fvar(0, w32);
    let vs = a.mk_fvar(1, st);
    let regs = mk_fst(a, regs_ty, pc_rest_ty, vs);
    let pc_rest = mk_snd(a, regs_ty, pc_rest_ty, vs);
    let pc = mk_fst(a, nat, mem_ro_ty, pc_rest);
    let mem_ro = mk_snd(a, nat, mem_ro_ty, pc_rest);
    let mem = mk_fst(a, mem_ty, nat, mem_ro);

    let ctrl_c = a.mk_const0(C_VM_STEP_NONSTORE_CTRL);
    let ctrl = mk_app_many(a, ctrl_c, &[vw, regs, pc, mem]);
    let running = mk_fst(a, b, c_inn_ty, ctrl);
    let c_inn = mk_snd(a, b, c_inn_ty, ctrl);
    let r_val = mk_fst(a, res, rp_ty, c_inn);
    let rp = mk_snd(a, res, rp_ty, c_inn);
    let new_regs = mk_fst(a, regs_ty, nat, rp);
    let new_pc = mk_snd(a, regs_ty, nat, rp);
    let new_pc_rest = mk_pair(a, nat, mem_ro_ty, new_pc, mem_ro);
    let new_st = mk_pair(a, regs_ty, pc_rest_ty, new_regs, new_pc_rest);
    let cont = mk_step_cont(a, new_st);
    let halt = mk_step_halt(a, r_val);
    let body = mk_c_cond(a, sr, running, cont, halt);
    mk_lam_many(a, &[(0, w32), (1, st)], body)
}

/// Exact store opcodes (`17 = STORE8`, `18 = STORE32`, `19 = STORE64`) with RO-prefix guard!
fn mk_vm_step_store_rhs(a: &mut HolArena) -> TermId {
    let nat = ty_nat(a);
    let bv = ty_bv64(a);
    let byte = ty_byte(a);
    let bb = ty_pair(a, byte, byte);
    let w32 = ty_word32(a);
    let regs_ty = a.ty_fun(nat, bv);
    let mem_ty = a.ty_fun(nat, byte);
    let mem_ro_ty = ty_pair(a, mem_ty, nat);
    let pc_rest_ty = ty_pair(a, nat, mem_ro_ty);
    let st = ty_vm_state(a);
    let sr = ty_step_res(a);

    let vw = a.mk_fvar(0, w32);
    let vs = a.mk_fvar(1, st);
    let regs = mk_fst(a, regs_ty, pc_rest_ty, vs);
    let pc_rest = mk_snd(a, regs_ty, pc_rest_ty, vs);
    let pc = mk_fst(a, nat, mem_ro_ty, pc_rest);
    let mem_ro = mk_snd(a, nat, mem_ro_ty, pc_rest);
    let mem = mk_fst(a, mem_ty, nat, mem_ro);
    let ro_end = mk_snd(a, mem_ty, nat, mem_ro);

    let w_lo = mk_fst(a, bb, bb, vw);
    let w_hi = mk_snd(a, bb, bb, vw);
    let op_b = mk_fst(a, byte, byte, w_lo);
    let dst_b = mk_snd(a, byte, byte, w_lo);
    let a_b = mk_fst(a, byte, byte, w_hi);
    let b_b = mk_snd(a, byte, byte, w_hi);
    let op = mk_byte_to_nat(a, op_b);
    let dst = mk_byte_to_nat(a, dst_b);
    let fa = mk_byte_to_nat(a, a_b);
    let fb = mk_byte_to_nat(a, b_b);

    let n1 = mk_nat_lit(a, 1);
    let n4 = mk_nat_lit(a, 4);
    let n8 = mk_nat_lit(a, 8);
    let n16 = a.mk_const0(C_N16);
    let n17 = mk_nat_lit(a, 17);
    let n18 = mk_nat_lit(a, 18);
    let mem_cap = a.mk_const0(C_VM_MEM_BYTES);

    let op17 = a.mk_eq_typed(nat, op, n17);
    let op18 = a.mk_eq_typed(nat, op, n18);
    let w48 = mk_c_cond(a, nat, op18, n4, n8);
    let width = mk_c_cond(a, nat, op17, n1, w48);

    let reg_d_bv = a.mk_app(regs, dst);
    let reg_a_bv = a.mk_app(regs, fa);
    let val = mk_nat_of_bv64(a, reg_d_bv);
    let base = mk_nat_of_bv64(a, reg_a_bv);
    let ea = mk_nat_add(a, base, fb);
    let end = mk_nat_add(a, ea, width);

    let r_dst = mk_nat_lt(a, dst, n16);
    let r_a = mk_nat_lt(a, fa, n16);
    let inb = mk_nat_le(a, end, mem_cap);
    let lt_ro = mk_nat_lt(a, ea, ro_end);
    let not_ro = mk_c_not(a, lt_ro);
    let c3 = mk_c_and(a, inb, not_ro);
    let c2 = mk_c_and(a, r_a, c3);
    let ok = mk_c_and(a, r_dst, c2);

    let st8 = a.mk_const0(C_MEM_STORE8);
    let st32 = a.mk_const0(C_MEM_STORE32);
    let st64 = a.mk_const0(C_MEM_STORE64);
    let m8 = mk_app3(a, st8, mem, ea, val);
    let m32 = mk_app3(a, st32, mem, ea, val);
    let m64 = mk_app3(a, st64, mem, ea, val);
    let m48 = mk_c_cond(a, mem_ty, op18, m32, m64);
    let new_mem = mk_c_cond(a, mem_ty, op17, m8, m48);

    let pc_next = mk_nat_suc(a, pc);
    let new_mem_ro = mk_pair(a, mem_ty, nat, new_mem, ro_end);
    let new_pc_rest = mk_pair(a, nat, mem_ro_ty, pc_next, new_mem_ro);
    let new_st = mk_pair(a, regs_ty, pc_rest_ty, regs, new_pc_rest);
    let cont = mk_step_cont(a, new_st);
    let trap_v = a.mk_const0(C_VM_TRAP);
    let trap = mk_step_halt(a, trap_v);
    let body = mk_c_cond(a, sr, ok, cont, trap);
    mk_lam_many(a, &[(0, w32), (1, st)], body)
}

fn mk_vm_step_spec_rhs(a: &mut HolArena) -> TermId {
    let nat = ty_nat(a);
    let bv = ty_bv64(a);
    let byte = ty_byte(a);
    let bb = ty_pair(a, byte, byte);
    let prog = ty_prog(a);
    let regs_ty = a.ty_fun(nat, bv);
    let mem_ty = a.ty_fun(nat, byte);
    let mem_ro_ty = ty_pair(a, mem_ty, nat);
    let pc_rest_ty = ty_pair(a, nat, mem_ro_ty);
    let st = ty_vm_state(a);
    let sr = ty_step_res(a);

    let vp = a.mk_fvar(0, prog);
    let vs = a.mk_fvar(1, st);
    let pc_rest = mk_snd(a, regs_ty, pc_rest_ty, vs);
    let pc = mk_fst(a, nat, mem_ro_ty, pc_rest);
    let plen = mk_prog_len(a, vp);
    let pc_ok = mk_nat_lt(a, pc, plen);

    let w = mk_prog_fetch(a, vp, pc);
    let w_lo = mk_fst(a, bb, bb, w);
    let op_b = mk_fst(a, byte, byte, w_lo);
    let op = mk_byte_to_nat(a, op_b);
    let n17 = mk_nat_lit(a, 17);
    let n18 = mk_nat_lit(a, 18);
    let n19 = mk_nat_lit(a, 19);
    let e17 = a.mk_eq_typed(nat, op, n17);
    let e18 = a.mk_eq_typed(nat, op, n18);
    let e19 = a.mk_eq_typed(nat, op, n19);
    let e1819 = mk_c_or(a, e18, e19);
    let is_store = mk_c_or(a, e17, e1819);

    let st_c = a.mk_const0(C_VM_STEP_STORE);
    let ns_c = a.mk_const0(C_VM_STEP_NONSTORE);
    let br_store = mk_app2(a, st_c, w, vs);
    let br_nonstore = mk_app2(a, ns_c, w, vs);
    let exec_br = mk_c_cond(a, sr, is_store, br_store, br_nonstore);

    let trap_v = a.mk_const0(C_VM_TRAP);
    let trap = mk_step_halt(a, trap_v);
    let body = mk_c_cond(a, sr, pc_ok, exec_br, trap);
    mk_lam_many(a, &[(0, prog), (1, st)], body)
}

fn mk_vm_exec_state_n_rhs(a: &mut HolArena) -> TermId {
    let b = a.ty_bool();
    let nat = ty_nat(a);
    let prog = ty_prog(a);
    let res = ty_vmres(a);
    let st = ty_vm_state(a);
    let sr = ty_step_res(a);
    let inn_ty = ty_pair(a, res, st);
    let fn_ty = a.ty_fun(st, sr);

    let vp = a.mk_fvar(0, prog);
    let vn = a.mk_fvar(1, nat);
    let vs = a.mk_fvar(2, st);
    let vrec = a.mk_fvar(4, fn_ty);
    let vs2 = a.mk_fvar(5, st);

    let base_body = mk_step_cont(a, vs2);
    let base = mk_lam(a, 5, st, base_body);
    let sr1 = mk_vm_step_spec(a, vp, vs2);
    let is_cont = mk_fst(a, b, inn_ty, sr1);
    let inn = mk_snd(a, b, inn_ty, sr1);
    let next_st = mk_snd(a, res, st, inn);
    let rec_next = a.mk_app(vrec, next_st);
    let step_body = mk_c_cond(a, sr, is_cont, rec_next, sr1);
    let step = mk_lam_many(a, &[(3, nat), (4, fn_ty), (5, st)], step_body);
    let rec_fn = mk_nat_rec(a, fn_ty, base, step, vn);
    let body = a.mk_app(rec_fn, vs);
    mk_lam_many(a, &[(0, prog), (1, nat), (2, st)], body)
}

fn mk_vm_exec_n_rhs(a: &mut HolArena) -> TermId {
    let b = a.ty_bool();
    let nat = ty_nat(a);
    let prog = ty_prog(a);
    let res = ty_vmres(a);
    let st = ty_vm_state(a);
    let inn_ty = ty_pair(a, res, st);

    let vp = a.mk_fvar(0, prog);
    let vn = a.mk_fvar(1, nat);
    let vs = a.mk_fvar(2, st);
    let sr = mk_vm_exec_state_n(a, vp, vn, vs);
    let is_cont = mk_fst(a, b, inn_ty, sr);
    let inn = mk_snd(a, b, inn_ty, sr);
    let halt_res = mk_fst(a, res, st, inn);
    let oof = a.mk_const0(C_VM_OOF);
    let body = mk_c_cond(a, res, is_cont, oof, halt_res);
    mk_lam_many(a, &[(0, prog), (1, nat), (2, st)], body)
}

fn mk_vm_run_spec_rhs(a: &mut HolArena) -> TermId {
    let bytes = ty_bytes_v2(a);
    let bv = ty_bv64(a);
    let prog = ty_prog(a);
    let res = ty_vmres(a);

    let vp = a.mk_fvar(0, prog);
    let venv = a.mk_fvar(1, bytes);
    let vf = a.mk_fvar(2, bv);

    let blen_c = a.mk_const0(C_BYTES_LEN);
    let env_len = a.mk_app(blen_c, venv);
    let max_env = a.mk_const0(C_MAX_CHK_ENV);
    let too_big = mk_nat_lt(a, max_env, env_len);
    let trap = a.mk_const0(C_VM_TRAP);
    let fuel_nat = mk_nat_of_bv64(a, vf);
    let init_c = a.mk_const0(C_VM_INIT_STATE);
    let st0 = a.mk_app(init_c, venv);
    let exec_res = mk_vm_exec_n(a, vp, fuel_nat, st0);
    let body = mk_c_cond(a, res, too_big, trap, exec_res);
    mk_lam_many(a, &[(0, prog), (1, bytes), (2, bv)], body)
}

// ============================================================================
// Main Admission Function: `admit_chkvm_v2`
// ============================================================================

/// Admits the complete `0x07` `ChkISA` VM theory into `core` (first ensuring
/// `prov_holw_v2` is admitted) and proves all compositional lemmas (`vm_run_compose`,
/// `vm_run_loop_ind`, `vm_run_ro_frame`).
pub fn admit_chkvm_v2(core: &mut Core) -> Result<ChkVmV2Theorems, String> {
    let prov_holw = admit_prov_holw_v2(core)?;
    let nl = &prov_holw.nat_list;
    let l = &nl.logic;

    // ------------------------------------------------------------------------
    // 1. Word32, Bv64, VmRes, Prog, Numeric & Envelope Roots
    // ------------------------------------------------------------------------
    let _w32_def = admit_def(core, C_W32, 0, register_chkvm_v2_sigs, mk_w32_rhs)?;
    let is_bv64_def = admit_def(core, C_IS_BV64, 0, register_chkvm_v2_sigs, mk_is_bv64_rhs)?;
    let is_bv64_unf = admit_unfold(
        core,
        C_IS_BV64,
        0,
        is_bv64_def,
        |a| vec![ty_nat(a)],
        register_chkvm_v2_sigs,
        mk_is_bv64_rhs,
    )?;

    // Witness `0 < C_POW2_64`: prove `0 < POW2_64` from `POW2_64 = POW2_32 * POW2_32` and `0 < POW2_32`
    let zero_lt_pow2_64 = prove_zero_lt_pow2_64(core, &prov_holw)?;
    let bv64_bij = admit_type_with_bijection(
        core,
        l,
        TY_BV64,
        0,
        C_ABS_BV64,
        C_REP_BV64,
        register_chkvm_v2_sigs,
        |a| (a.mk_const0(C_IS_BV64), ty_nat(a)),
        |tp| {
            let nat = ty_nat(tp.arena_mut());
            let b = tp.arena().ty_bool();
            let nz = mk_nat_zero(tp.arena_mut());
            let vn = tp.arena_mut().mk_fvar(0, nat);
            let p64 = tp.arena_mut().mk_const0(C_POW2_64);
            let is_c = tp.arena_mut().mk_const0(C_IS_BV64);
            let is_n = tp.arena_mut().mk_app(is_c, vn);
            let lt_n = mk_nat_lt(tp.arena_mut(), vn, p64);
            let unf_s = tp.arena_mut().mk_eq_typed(b, is_n, lt_n);
            let u = tp.ref_thm_concl(is_bv64_unf, unf_s);
            let u0 = tp.inst_term(u, vec![(0, nat, nz)]);
            let lt0_s = mk_nat_lt(tp.arena_mut(), nz, p64);
            let lt0 = tp.ref_thm_concl(zero_lt_pow2_64, lt0_s);
            tp.eq_mp_rev(u0, lt0)
        },
    )
    .map_err(|e| format!("admit TY_BV64: {e}"))?;

    let _bv64_of_nat_def = admit_def(
        core,
        C_BV64_OF_NAT,
        0,
        register_chkvm_v2_sigs,
        mk_bv64_of_nat_rhs,
    )?;

    let is_vmres_def = admit_def(core, C_IS_VMRES, 0, register_chkvm_v2_sigs, mk_is_vmres_rhs)?;
    let is_vmres_unf = admit_unfold(
        core,
        C_IS_VMRES,
        0,
        is_vmres_def,
        |a| vec![ty_nat(a)],
        register_chkvm_v2_sigs,
        mk_is_vmres_rhs,
    )?;

    let vmres_bij = admit_type_with_bijection(
        core,
        l,
        TY_VMRES,
        0,
        C_ABS_VMRES,
        C_REP_VMRES,
        register_chkvm_v2_sigs,
        |a| (a.mk_const0(C_IS_VMRES), ty_nat(a)),
        |tp| {
            let nat = ty_nat(tp.arena_mut());
            let b = tp.arena().ty_bool();
            let nz = mk_nat_zero(tp.arena_mut());
            let n4 = mk_nat_lit(tp.arena_mut(), 4);
            let n5 = mk_nat_lit(tp.arena_mut(), 5);
            let vn = tp.arena_mut().mk_fvar(0, nat);
            let vn1 = tp.arena_mut().mk_fvar(1, nat);
            let is_c = tp.arena_mut().mk_const0(C_IS_VMRES);
            let is_n = tp.arena_mut().mk_app(is_c, vn);
            let lt_n = mk_nat_lt(tp.arena_mut(), vn, n5);
            let unf_s = tp.arena_mut().mk_eq_typed(b, is_n, lt_n);
            let u = tp.ref_thm_concl(is_vmres_unf, unf_s);
            let u0 = tp.inst_term(u, vec![(0, nat, nz)]);

            let sn1 = mk_nat_suc(tp.arena_mut(), vn1);
            let lsi_l = mk_nat_lt(tp.arena_mut(), vn, sn1);
            let lsi_r = mk_nat_le(tp.arena_mut(), vn, vn1);
            let lsi_s = tp.arena_mut().mk_eq_typed(b, lsi_l, lsi_r);
            let lsi = tp.ref_thm_concl(prov_holw.nat_lt_suc_iff, lsi_s);
            let lsi_04 = tp.inst_term(lsi, vec![(0, nat, nz), (1, nat, n4)]);

            let lz_s = mk_nat_le(tp.arena_mut(), nz, vn);
            let lz = tp.ref_thm_concl(prov_holw.nat_le_zero, lz_s);
            let lz4 = tp.inst_term(lz, vec![(0, nat, n4)]);
            let lt05 = tp.eq_mp_rev(lsi_04, lz4);
            tp.eq_mp_rev(u0, lt05)
        },
    )
    .map_err(|e| format!("admit TY_VMRES: {e}"))?;

    let vm_reject_def = admit_def(core, C_VM_REJECT, 0, register_chkvm_v2_sigs, |a| {
        let abs = a.mk_const0(C_ABS_VMRES);
        let z = mk_nat_lit(a, 0);
        a.mk_app(abs, z)
    })?;
    let vm_accept_def = admit_def(core, C_VM_ACCEPT, 0, register_chkvm_v2_sigs, |a| {
        let abs = a.mk_const0(C_ABS_VMRES);
        let n1 = mk_nat_lit(a, 1);
        a.mk_app(abs, n1)
    })?;
    let vm_fallback_def = admit_def(core, C_VM_FALLBACK, 0, register_chkvm_v2_sigs, |a| {
        let abs = a.mk_const0(C_ABS_VMRES);
        let n2 = mk_nat_lit(a, 2);
        a.mk_app(abs, n2)
    })?;
    let vm_trap_def = admit_def(core, C_VM_TRAP, 0, register_chkvm_v2_sigs, |a| {
        let abs = a.mk_const0(C_ABS_VMRES);
        let n3 = mk_nat_lit(a, 3);
        a.mk_app(abs, n3)
    })?;
    let vm_oof_def = admit_def(core, C_VM_OOF, 0, register_chkvm_v2_sigs, |a| {
        let abs = a.mk_const0(C_ABS_VMRES);
        let n4 = mk_nat_lit(a, 4);
        a.mk_app(abs, n4)
    })?;

    let vm_reject_neq_accept = prove_vmres_neq(
        core,
        &prov_holw,
        &vmres_bij,
        is_vmres_unf,
        C_VM_REJECT,
        vm_reject_def,
        0,
        C_VM_ACCEPT,
        vm_accept_def,
        1,
        "vm_reject_neq_accept",
    )?;
    let vm_fallback_neq_accept = prove_vmres_neq(
        core,
        &prov_holw,
        &vmres_bij,
        is_vmres_unf,
        C_VM_FALLBACK,
        vm_fallback_def,
        2,
        C_VM_ACCEPT,
        vm_accept_def,
        1,
        "vm_fallback_neq_accept",
    )?;
    let vm_trap_neq_accept = prove_vmres_neq(
        core,
        &prov_holw,
        &vmres_bij,
        is_vmres_unf,
        C_VM_TRAP,
        vm_trap_def,
        3,
        C_VM_ACCEPT,
        vm_accept_def,
        1,
        "vm_trap_neq_accept",
    )?;
    let vm_oof_neq_accept = prove_vmres_neq(
        core,
        &prov_holw,
        &vmres_bij,
        is_vmres_unf,
        C_VM_OOF,
        vm_oof_def,
        4,
        C_VM_ACCEPT,
        vm_accept_def,
        1,
        "vm_oof_neq_accept",
    )?;

    // ProgTree (`TY_PROG`)
    let prog_leaf_rep_def = admit_def(
        core,
        C_PROG_LEAF_REP,
        0,
        register_chkvm_v2_sigs,
        mk_prog_leaf_rep_rhs,
    )?;
    let prog_leaf_rep_unf = admit_unfold(
        core,
        C_PROG_LEAF_REP,
        0,
        prog_leaf_rep_def,
        |a| vec![ty_word32(a)],
        register_chkvm_v2_sigs,
        mk_prog_leaf_rep_rhs,
    )?;
    let prog_node_rep_def = admit_def(
        core,
        C_PROG_NODE_REP,
        0,
        register_chkvm_v2_sigs,
        mk_prog_node_rep_rhs,
    )?;
    let prog_node_rep_unf = admit_unfold(
        core,
        C_PROG_NODE_REP,
        0,
        prog_node_rep_def,
        |a| {
            let pr = ty_prog_rep(a);
            vec![pr, pr]
        },
        register_chkvm_v2_sigs,
        mk_prog_node_rep_rhs,
    )?;
    let is_prog_rep_def = admit_def(
        core,
        C_IS_PROG_REP,
        0,
        register_chkvm_v2_sigs,
        mk_is_prog_rep_rhs,
    )?;
    let is_prog_rep_unf = admit_unfold(
        core,
        C_IS_PROG_REP,
        0,
        is_prog_rep_def,
        |a| vec![ty_prog_rep(a)],
        register_chkvm_v2_sigs,
        mk_is_prog_rep_rhs,
    )?;

    let prog_bij = admit_type_with_bijection(
        core,
        l,
        TY_PROG,
        0,
        C_ABS_PROG,
        C_REP_PROG,
        register_chkvm_v2_sigs,
        |a| (a.mk_const0(C_IS_PROG_REP), ty_prog_rep(a)),
        |tp| {
            let b = tp.arena().ty_bool();
            let prep = ty_prog_rep(tp.arena_mut());
            let pty = tp.arena_mut().ty_fun(prep, b);
            let w32_c = tp.arena_mut().mk_const0(C_W32);
            let n0 = mk_nib_const(tp.arena_mut(), 0);
            let w0 = mk_app_many(tp.arena_mut(), w32_c, &[n0, n0, n0, n0, n0, n0, n0, n0]);
            let lr_c = tp.arena_mut().mk_const0(C_PROG_LEAF_REP);
            let wit = tp.arena_mut().mk_app(lr_c, w0);
            let unf_s = mk_is_prog_rep_unf_schema(tp.arena_mut());
            let u = tp.ref_thm_concl(is_prog_rep_unf, unf_s);
            let uw = tp.inst_term(u, vec![(0, prep, wit)]);
            let vp = tp.arena_mut().mk_fvar(1, pty);
            let closed = mk_is_prog_rep_closed_body(tp.arena_mut(), vp);
            let a_cl = tp.assume(closed);
            let c1 = tp.conj_l(l, a_cl);
            let pw = tp.forall_elim(l, c1, w0);
            let imp = tp.disch(l, closed, pw);
            let all_p = tp.forall_intro(l, 1, pty, imp);
            tp.eq_mp_rev(uw, all_p)
        },
    )
    .map_err(|e| format!("admit TY_PROG: {e}"))?;

    let prog_leaf_def = admit_def(
        core,
        C_PROG_LEAF,
        0,
        register_chkvm_v2_sigs,
        mk_prog_leaf_rhs,
    )?;
    let prog_leaf_unf = admit_unfold(
        core,
        C_PROG_LEAF,
        0,
        prog_leaf_def,
        |a| vec![ty_word32(a)],
        register_chkvm_v2_sigs,
        mk_prog_leaf_rhs,
    )?;
    let prog_node_def = admit_def(
        core,
        C_PROG_NODE,
        0,
        register_chkvm_v2_sigs,
        mk_prog_node_rhs,
    )?;
    let prog_node_unf = admit_unfold(
        core,
        C_PROG_NODE,
        0,
        prog_node_def,
        |a| {
            let p = ty_prog(a);
            vec![p, p]
        },
        register_chkvm_v2_sigs,
        mk_prog_node_rhs,
    )?;
    let prog_len_def = admit_def(
        core,
        C_PROG_LEN,
        0,
        register_chkvm_v2_sigs,
        mk_prog_len_rhs,
    )?;
    let prog_len_unf = admit_unfold(
        core,
        C_PROG_LEN,
        0,
        prog_len_def,
        |a| vec![ty_prog(a)],
        register_chkvm_v2_sigs,
        mk_prog_len_rhs,
    )?;
    let prog_fetch_def = admit_def(
        core,
        C_PROG_FETCH,
        0,
        register_chkvm_v2_sigs,
        mk_prog_fetch_rhs,
    )?;
    let prog_fetch_unf = admit_unfold(
        core,
        C_PROG_FETCH,
        0,
        prog_fetch_def,
        |a| vec![ty_prog(a), ty_nat(a)],
        register_chkvm_v2_sigs,
        mk_prog_fetch_rhs,
    )?;

    let (prog_len_leaf, prog_len_node, prog_fetch_leaf, prog_fetch_node) = prove_prog_equations(
        core,
        nl,
        &prog_bij,
        prog_leaf_rep_unf,
        prog_node_rep_unf,
        is_prog_rep_unf,
        prog_leaf_unf,
        prog_node_unf,
        prog_len_unf,
        prog_fetch_unf,
    )?;

    // Envelope & numeric constants
    let _bytes_len_def = admit_def(
        core,
        C_BYTES_LEN,
        0,
        register_chkvm_v2_sigs,
        mk_bytes_len_rhs,
    )?;
    let _n128_def = admit_def(core, C_N128, 0, register_chkvm_v2_sigs, mk_n128_rhs)?;
    let pack_env_def = admit_def(core, C_PACK_ENV, 0, register_chkvm_v2_sigs, mk_pack_env_rhs)?;
    let pack_env_unfold = admit_unfold(
        core,
        C_PACK_ENV,
        0,
        pack_env_def,
        |a| {
            let b = ty_bytes_v2(a);
            vec![b, b, b]
        },
        register_chkvm_v2_sigs,
        mk_pack_env_rhs,
    )?;
    let _vm_mem_bytes_def = admit_def(core, C_VM_MEM_BYTES, 0, register_chkvm_v2_sigs, |a| {
        let n128 = a.mk_const0(C_N128);
        let p16 = a.mk_const0(C_POW2_16);
        mk_nat_mul(a, n128, p16)
    })?;
    let _max_chk_env_def = admit_def(core, C_MAX_CHK_ENV, 0, register_chkvm_v2_sigs, |a| {
        let n64 = a.mk_const0(C_N64);
        let p16 = a.mk_const0(C_POW2_16);
        mk_nat_mul(a, n64, p16)
    })?;
    let _pow2_40_def = admit_def(core, C_POW2_40, 0, register_chkvm_v2_sigs, |a| {
        let p8 = a.mk_const0(C_POW2_8);
        let p32 = a.mk_const0(C_POW2_32);
        mk_nat_mul(a, p8, p32)
    })?;
    let _pow2_48_def = admit_def(core, C_POW2_48, 0, register_chkvm_v2_sigs, |a| {
        let p16 = a.mk_const0(C_POW2_16);
        let p32 = a.mk_const0(C_POW2_32);
        mk_nat_mul(a, p16, p32)
    })?;
    let _pow2_56_def = admit_def(core, C_POW2_56, 0, register_chkvm_v2_sigs, |a| {
        let p24 = a.mk_const0(C_POW2_24);
        let p32 = a.mk_const0(C_POW2_32);
        mk_nat_mul(a, p24, p32)
    })?;

    // ------------------------------------------------------------------------
    // 2. StepRes, Memory, 23-Opcode `vm_step_spec`, `vm_exec_n`, `vm_run_spec`
    // ------------------------------------------------------------------------
    let step_halt_def = admit_def(core, C_STEP_HALT, 0, register_chkvm_v2_sigs, mk_step_halt_rhs)?;
    let step_halt_unf = admit_unfold(
        core,
        C_STEP_HALT,
        0,
        step_halt_def,
        |a| vec![ty_vmres(a)],
        register_chkvm_v2_sigs,
        mk_step_halt_rhs,
    )?;
    let step_cont_def = admit_def(core, C_STEP_CONT, 0, register_chkvm_v2_sigs, mk_step_cont_rhs)?;
    let step_cont_unf = admit_unfold(
        core,
        C_STEP_CONT,
        0,
        step_cont_def,
        |a| vec![ty_vm_state(a)],
        register_chkvm_v2_sigs,
        mk_step_cont_rhs,
    )?;
    let _reg_set_def = admit_def(core, C_REG_SET, 0, register_chkvm_v2_sigs, mk_reg_set_rhs)?;
    let mem_set_def = admit_def(core, C_MEM_SET, 0, register_chkvm_v2_sigs, mk_mem_set_rhs)?;
    let mem_set_unf = admit_unfold(
        core,
        C_MEM_SET,
        0,
        mem_set_def,
        |a| {
            let nat = ty_nat(a);
            let byte = ty_byte(a);
            let mem_ty = a.ty_fun(nat, byte);
            vec![mem_ty, nat, byte, nat]
        },
        register_chkvm_v2_sigs,
        mk_mem_set_rhs,
    )?;
    let _ld8 = admit_def(core, C_MEM_LOAD8, 0, register_chkvm_v2_sigs, mk_mem_load8_rhs)?;
    let _ld32 = admit_def(core, C_MEM_LOAD32, 0, register_chkvm_v2_sigs, mk_mem_load32_rhs)?;
    let _ld64 = admit_def(core, C_MEM_LOAD64, 0, register_chkvm_v2_sigs, mk_mem_load64_rhs)?;
    let st8_def = admit_def(core, C_MEM_STORE8, 0, register_chkvm_v2_sigs, mk_mem_store8_rhs)?;
    let st8_unf = admit_unfold(
        core,
        C_MEM_STORE8,
        0,
        st8_def,
        |a| {
            let nat = ty_nat(a);
            let byte = ty_byte(a);
            vec![a.ty_fun(nat, byte), nat, nat]
        },
        register_chkvm_v2_sigs,
        mk_mem_store8_rhs,
    )?;
    let st32_def = admit_def(core, C_MEM_STORE32, 0, register_chkvm_v2_sigs, mk_mem_store32_rhs)?;
    let st32_unf = admit_unfold(
        core,
        C_MEM_STORE32,
        0,
        st32_def,
        |a| {
            let nat = ty_nat(a);
            let byte = ty_byte(a);
            vec![a.ty_fun(nat, byte), nat, nat]
        },
        register_chkvm_v2_sigs,
        mk_mem_store32_rhs,
    )?;
    let st64_def = admit_def(core, C_MEM_STORE64, 0, register_chkvm_v2_sigs, mk_mem_store64_rhs)?;
    let st64_unf = admit_unfold(
        core,
        C_MEM_STORE64,
        0,
        st64_def,
        |a| {
            let nat = ty_nat(a);
            let byte = ty_byte(a);
            vec![a.ty_fun(nat, byte), nat, nat]
        },
        register_chkvm_v2_sigs,
        mk_mem_store64_rhs,
    )?;

    let _init_def = admit_def(
        core,
        C_VM_INIT_STATE,
        0,
        register_chkvm_v2_sigs,
        mk_vm_init_state_rhs,
    )?;
    let _ctrl_def = admit_def(
        core,
        C_VM_STEP_NONSTORE_CTRL,
        0,
        register_chkvm_v2_sigs,
        mk_vm_step_nonstore_ctrl_rhs,
    )?;
    let nonstore_def = admit_def(
        core,
        C_VM_STEP_NONSTORE,
        0,
        register_chkvm_v2_sigs,
        mk_vm_step_nonstore_rhs,
    )?;
    let nonstore_unf = admit_unfold(
        core,
        C_VM_STEP_NONSTORE,
        0,
        nonstore_def,
        |a| vec![ty_word32(a), ty_vm_state(a)],
        register_chkvm_v2_sigs,
        mk_vm_step_nonstore_rhs,
    )?;
    let store_def = admit_def(
        core,
        C_VM_STEP_STORE,
        0,
        register_chkvm_v2_sigs,
        mk_vm_step_store_rhs,
    )?;
    let store_unf = admit_unfold(
        core,
        C_VM_STEP_STORE,
        0,
        store_def,
        |a| vec![ty_word32(a), ty_vm_state(a)],
        register_chkvm_v2_sigs,
        mk_vm_step_store_rhs,
    )?;
    let step_spec_def = admit_def(
        core,
        C_VM_STEP_SPEC,
        0,
        register_chkvm_v2_sigs,
        mk_vm_step_spec_rhs,
    )?;
    let step_spec_unf = admit_unfold(
        core,
        C_VM_STEP_SPEC,
        0,
        step_spec_def,
        |a| vec![ty_prog(a), ty_vm_state(a)],
        register_chkvm_v2_sigs,
        mk_vm_step_spec_rhs,
    )?;
    let exec_state_def = admit_def(
        core,
        C_VM_EXEC_STATE_N,
        0,
        register_chkvm_v2_sigs,
        mk_vm_exec_state_n_rhs,
    )?;
    let exec_state_unf = admit_unfold(
        core,
        C_VM_EXEC_STATE_N,
        0,
        exec_state_def,
        |a| vec![ty_prog(a), ty_nat(a), ty_vm_state(a)],
        register_chkvm_v2_sigs,
        mk_vm_exec_state_n_rhs,
    )?;
    let exec_n_def = admit_def(core, C_VM_EXEC_N, 0, register_chkvm_v2_sigs, mk_vm_exec_n_rhs)?;
    let exec_n_unf = admit_unfold(
        core,
        C_VM_EXEC_N,
        0,
        exec_n_def,
        |a| vec![ty_prog(a), ty_nat(a), ty_vm_state(a)],
        register_chkvm_v2_sigs,
        mk_vm_exec_n_rhs,
    )?;
    let vm_run_spec_def = admit_def(
        core,
        C_VM_RUN_SPEC,
        0,
        register_chkvm_v2_sigs,
        mk_vm_run_spec_rhs,
    )?;
    let vm_run_spec_unfold = admit_unfold(
        core,
        C_VM_RUN_SPEC,
        0,
        vm_run_spec_def,
        |a| vec![ty_prog(a), ty_bytes_v2(a), ty_bv64(a)],
        register_chkvm_v2_sigs,
        mk_vm_run_spec_rhs,
    )?;

    // ------------------------------------------------------------------------
    // 3. Prove ALL Compositional Lemmas in `0x07` (§5.2)
    // ------------------------------------------------------------------------
    let (
        vm_exec_state_zero,
        vm_exec_state_suc,
        vm_exec_zero,
        vm_exec_suc,
        vm_exec_state_compose,
        vm_run_compose,
        vm_run_compose_cont,
        vm_run_compose_halt,
        vm_run_loop_ind,
        vm_run_loop_ind_accept,
        vm_step_ro_frame,
        vm_run_ro_frame,
    ) = prove_chkvm_compositional_lemmas(
        core,
        &prov_holw,
        step_halt_unf,
        step_cont_unf,
        mem_set_unf,
        st8_unf,
        st32_unf,
        st64_unf,
        nonstore_def,
        nonstore_unf,
        store_def,
        store_unf,
        step_spec_def,
        step_spec_unf,
        exec_state_unf,
        exec_n_unf,
    )?;

    Ok(ChkVmV2Theorems {
        prov_holw,
        bv64_bij,
        vmres_bij,
        prog_bij,
        vm_reject_neq_accept,
        vm_fallback_neq_accept,
        vm_trap_neq_accept,
        vm_oof_neq_accept,
        prog_len_leaf,
        prog_len_node,
        prog_fetch_leaf,
        prog_fetch_node,
        vm_exec_state_zero,
        vm_exec_state_suc,
        vm_exec_zero,
        vm_exec_suc,
        vm_run_spec_def,
        vm_run_spec_unfold,
        pack_env_def,
        pack_env_unfold,
        vm_exec_state_compose,
        vm_run_compose,
        vm_run_compose_cont,
        vm_run_compose_halt,
        vm_run_loop_ind,
        vm_run_loop_ind_accept,
        vm_step_ro_frame,
        vm_run_ro_frame,
    })
}

/// Compute the exact §3.5 / §3.6 `PIN_REFLECT_DEFGRAPH` dual-family digest
/// (`v2:sha512+sha3_512`) over ALL 25 pinned reflection roots in `core`.
pub fn compute_pin_reflect_defgraph(core: &Core) -> Result<Digest128, String> {
    let (digest, _n_consts, _n_ctors) =
        compute_defgraph_digest_from_kernel(core.kernel(), &REFLECT_PIN_ROOTS)
            .map_err(|e| format!("compute_pin_reflect_defgraph: {e}"))?;
    Ok(digest)
}

/// Compute `PIN_REFLECT_DEFGRAPH` along with `(n_consts, n_ctors)` in the closure.
pub fn compute_pin_reflect_defgraph_with_counts(
    core: &Core,
) -> Result<(Digest128, usize, usize), String> {
    compute_defgraph_digest_from_kernel(core.kernel(), &REFLECT_PIN_ROOTS)
        .map_err(|e| format!("compute_pin_reflect_defgraph: {e}"))
}

// ============================================================================
// Proof Section A: Witness `0 < POW2_64`, `VmRes` Distinctness & `ProgTree`
// ============================================================================

fn prove_zero_lt_pow2_64(core: &mut Core, prov: &ProvHolwV2Theorems) -> Result<Hash, String> {
    let nl = &prov.nat_list;
    let l = &nl.logic;
    let mut a = TheoryArena::new();
    register_chkvm_v2_sigs(&mut a);
    let nat = ty_nat(&mut a);
    let b = a.ty_bool();
    let nz = mk_nat_zero(&mut a);
    let vn0 = a.mk_fvar(0, nat);
    let vn1 = a.mk_fvar(1, nat);

    let p8 = a.mk_const0(C_POW2_8);
    let p16 = a.mk_const0(C_POW2_16);
    let p32 = a.mk_const0(C_POW2_32);
    let p64 = a.mk_const0(C_POW2_64);
    let n8 = a.mk_const0(crate::prov_holw_v2::C_N8);
    let n16 = a.mk_const0(C_N16);

    let n8_lit = mk_nat_lit(&mut a, 8);
    let n8_s = a.mk_eq_typed(nat, n8, n8_lit);
    let n8_n8 = mk_nat_add(&mut a, n8, n8);
    let n16_s = a.mk_eq_typed(nat, n16, n8_n8);
    let m16 = mk_nat_mul(&mut a, n16, n16);
    let p8_s = a.mk_eq_typed(nat, p8, m16);
    let m8 = mk_nat_mul(&mut a, p8, p8);
    let p16_s = a.mk_eq_typed(nat, p16, m8);
    let m16p = mk_nat_mul(&mut a, p16, p16);
    let p32_s = a.mk_eq_typed(nat, p32, m16p);
    let m32p = mk_nat_mul(&mut a, p32, p32);
    let p64_s = a.mk_eq_typed(nat, p64, m32p);

    let n8_def = prov.n8_def;
    let n16_def = prov.n16_def;
    let p8_def = prov.pow2_8_def;
    let p16_def = prov.pow2_16_def;
    let p32_def = prov.pow2_32_def;
    let p64_def = prov.pow2_64_def;

    let sn0 = mk_nat_suc(&mut a, vn0);
    let as_lhs = mk_nat_add(&mut a, sn0, vn1);
    let a01 = mk_nat_add(&mut a, vn0, vn1);
    let as_rhs = mk_nat_suc(&mut a, a01);
    let as_s = a.mk_eq_typed(nat, as_lhs, as_rhs);

    let ms_lhs = mk_nat_mul(&mut a, sn0, vn1);
    let m01 = mk_nat_mul(&mut a, vn0, vn1);
    let ms_rhs = mk_nat_add(&mut a, vn1, m01);
    let ms_s = a.mk_eq_typed(nat, ms_lhs, ms_rhs);

    let sn1 = mk_nat_suc(&mut a, vn1);
    let lsi_l = mk_nat_lt(&mut a, vn0, sn1);
    let lsi_r = mk_nat_le(&mut a, vn0, vn1);
    let lsi_s = a.mk_eq_typed(b, lsi_l, lsi_r);
    let lz_s = mk_nat_le(&mut a, nz, vn0);

    let mut tp = TheoryProof::new(&mut a);
    let add_c = tp.arena_mut().mk_const0(crate::prov_holw_v2::C_NAT_ADD);
    let mul_c = tp.arena_mut().mk_const0(crate::prov_holw_v2::C_NAT_MUL);
    let lt_c = tp.arena_mut().mk_const0(crate::prov_holw_v2::C_NAT_LT);
    let as_r = tp.ref_thm_concl(prov.nat_add_suc, as_s);
    let ms_r = tp.ref_thm_concl(prov.nat_mul_suc, ms_s);
    let lsi_r_th = tp.ref_thm_concl(prov.nat_lt_suc_iff, lsi_s);
    let lz_r = tp.ref_thm_concl(prov.nat_le_zero, lz_s);

    // n16 = SUC (7 + n8)
    let n8_eq = tp.ref_thm_concl(n8_def, n8_s);
    let n16_eq = tp.ref_thm_concl(n16_def, n16_s);
    let r_n8 = tp.refl(n8);
    let s1 = tp.app2_eq(add_c, n8_eq, r_n8);
    let n7 = mk_nat_lit(tp.arena_mut(), 7);
    let s2 = tp.inst_term(as_r, vec![(0, nat, n7), (1, nat, n8)]);
    let n16_suc = tp.trans_chain(&[n16_eq, s1, s2]);

    let lift_sq_suc = |tp: &mut TheoryProof<'_>, c_def: crate::logic::Step, x_suc: crate::logic::Step| -> Result<crate::logic::Step, String> {
        let (_, x_tm, suc_tm) = dest_eq_res(tp, x_suc.concl, "lift_sq_suc")?;
        let (_, k_tm) = dest_app_res(tp, suc_tm, "lift_sq_suc k")?;
        let r_x = tp.refl(x_tm);
        let m1 = tp.app2_eq(mul_c, x_suc, r_x);
        let m2 = tp.inst_term(ms_r, vec![(0, nat, k_tm), (1, nat, x_tm)]);
        let kx = mk_nat_mul(tp.arena_mut(), k_tm, x_tm);
        let r_kx = tp.refl(kx);
        let m3 = tp.app2_eq(add_c, x_suc, r_kx);
        let m4 = tp.inst_term(as_r, vec![(0, nat, k_tm), (1, nat, kx)]);
        Ok(tp.trans_chain(&[c_def, m1, m2, m3, m4]))
    };

    let p8_d = tp.ref_thm_concl(p8_def, p8_s);
    let p8_suc = lift_sq_suc(&mut tp, p8_d, n16_suc)?;
    let p16_d = tp.ref_thm_concl(p16_def, p16_s);
    let p16_suc = lift_sq_suc(&mut tp, p16_d, p8_suc)?;
    let p32_d = tp.ref_thm_concl(p32_def, p32_s);
    let p32_suc = lift_sq_suc(&mut tp, p32_d, p16_suc)?;
    let p64_d = tp.ref_thm_concl(p64_def, p64_s);
    let p64_suc = lift_sq_suc(&mut tp, p64_d, p32_suc)?;

    let (_, _, suc64) = dest_eq_res(&tp, p64_suc.concl, "p64_suc")?;
    let (_, k64) = dest_app_res(&tp, suc64, "k64")?;
    let lsi_i = tp.inst_term(lsi_r_th, vec![(0, nat, nz), (1, nat, k64)]);
    let lz_i = tp.inst_term(lz_r, vec![(0, nat, k64)]);
    let z_lt_s = tp.eq_mp_rev(lsi_i, lz_i);
    let r_z = tp.refl(nz);
    let lt_eq = tp.app2_eq(lt_c, r_z, p64_suc);
    let _ = tp.eq_mp_rev(lt_eq, z_lt_s);
    let _ = l;
    admit_tp(core, &tp, "zero_lt_pow2_64")
}

#[allow(clippy::too_many_arguments)]
fn prove_vmres_neq(
    core: &mut Core,
    prov: &ProvHolwV2Theorems,
    vmres_bij: &TypeBijectionHashes,
    is_vmres_unf: Hash,
    c1: u32,
    def1: Hash,
    v1: u32,
    c2: u32,
    def2: Hash,
    v2: u32,
    label: &str,
) -> Result<Hash, String> {
    let nl = &prov.nat_list;
    let l = &nl.logic;
    let mut a = TheoryArena::new();
    register_chkvm_v2_sigs(&mut a);
    let nat = ty_nat(&mut a);
    let b = a.ty_bool();
    let res = ty_vmres(&mut a);
    let nz = mk_nat_zero(&mut a);
    let n5 = mk_nat_lit(&mut a, 5);
    let vn0 = a.mk_fvar(0, nat);
    let vn1 = a.mk_fvar(1, nat);

    let t1 = a.mk_const0(c1);
    let t2 = a.mk_const0(c2);
    let abs_c = a.mk_const0(C_ABS_VMRES);
    let rep_c = a.mk_const0(C_REP_VMRES);
    let is_c = a.mk_const0(C_IS_VMRES);
    let lit1 = mk_nat_lit(&mut a, v1);
    let lit2 = mk_nat_lit(&mut a, v2);
    let abs1 = a.mk_app(abs_c, lit1);
    let abs2 = a.mk_app(abs_c, lit2);
    let d1_s = a.mk_eq_typed(res, t1, abs1);
    let d2_s = a.mk_eq_typed(res, t2, abs2);

    let is_n = a.mk_app(is_c, vn0);
    let abs_n = a.mk_app(abs_c, vn0);
    let rep_abs_n = a.mk_app(rep_c, abs_n);
    let ra_rhs = a.mk_eq_typed(nat, rep_abs_n, vn0);
    let ra_s = a.mk_eq_typed(b, is_n, ra_rhs);
    let lt_n5 = mk_nat_lt(&mut a, vn0, n5);
    let is_u_s = a.mk_eq_typed(b, is_n, lt_n5);

    let sn1 = mk_nat_suc(&mut a, vn1);
    let lsi_l = mk_nat_lt(&mut a, vn0, sn1);
    let lsi_r = mk_nat_le(&mut a, vn0, vn1);
    let lsi_s = a.mk_eq_typed(b, lsi_l, lsi_r);
    let ltu_l = mk_nat_lt(&mut a, vn0, vn1);
    let sn0 = mk_nat_suc(&mut a, vn0);
    let ltu_r = mk_nat_le(&mut a, sn0, vn1);
    let ltu_s = a.mk_eq_typed(b, ltu_l, ltu_r);
    let lz_s = mk_nat_le(&mut a, nz, vn0);
    let hyp = a.mk_eq_typed(res, t1, t2);

    let mut tp = TheoryProof::new(&mut a);
    let d1_r = tp.ref_thm_concl(def1, d1_s);
    let d2_r = tp.ref_thm_concl(def2, d2_s);
    let ra_r = tp.ref_thm_concl(vmres_bij.rep_abs, ra_s);
    let is_u = tp.ref_thm_concl(is_vmres_unf, is_u_s);
    let lsi_r_th = tp.ref_thm_concl(prov.nat_lt_suc_iff, lsi_s);
    let ltu_r_th = tp.ref_thm_concl(prov.nat_lt_suc_iff, lsi_s);
    let _ = ltu_r_th;
    let lz_r = tp.ref_thm_concl(prov.nat_le_zero, lz_s);
    let _ = ltu_s;

    // Prove `k < 5` for any `k < 5` via `nat_le_zero` + `nat_lt_suc_iff` + `nat_le_suc_r`!
    // Actually: `k < 5` <=> `SUC k <= 5` <=> `∃d. SUC k + d = 5` — even simpler:
    // `(k < 5) = (k <= 4)`, and `k <= 4` follows from `0 <= 4` -> `0 < 5`, or by `k + (4 - k) = 4`!
    // Wait: we have `nat_add_zero` and `nat_add_suc` and `nat_le_refl` and `nat_le_suc_r`!
    // `k <= k` (`le_refl`), then apply `le_suc_r` `(4 - k)` times -> `k <= 4`, then `lt_suc_iff` -> `k < 5`!!
    let lrefl_s = mk_nat_le(tp.arena_mut(), vn0, vn0);
    let lsr_l = mk_nat_le(tp.arena_mut(), vn0, vn1);
    let lsr_r = mk_nat_le(tp.arena_mut(), vn0, sn1);
    let lsr_s = mk_c_imp(tp.arena_mut(), lsr_l, lsr_r);
    let lrefl = tp.ref_thm_concl(prov.nat_le_refl, lrefl_s);
    let lsr = tp.ref_thm_concl(prov.nat_le_suc_r, lsr_s);
    let _ = lz_r;

    let prove_lt_5 = |tp: &mut TheoryProof<'_>, k: u32| -> crate::logic::Step {
        let lk = mk_nat_lit(tp.arena_mut(), k);
        let mut cur = tp.inst_term(lrefl, vec![(0, nat, lk)]);
        for m in k..4 {
            let lm = mk_nat_lit(tp.arena_mut(), m);
            let step = tp.inst_term(lsr, vec![(0, nat, lk), (1, nat, lm)]);
            cur = tp.mp(l, step, cur);
        }
        let n4 = mk_nat_lit(tp.arena_mut(), 4);
        let lsi_i = tp.inst_term(lsi_r_th, vec![(0, nat, lk), (1, nat, n4)]);
        let lt_k5 = tp.eq_mp_rev(lsi_i, cur);
        let u_k = tp.inst_term(is_u, vec![(0, nat, lk)]);
        tp.eq_mp_rev(u_k, lt_k5)
    };

    let is1 = prove_lt_5(&mut tp, v1);
    let is2 = prove_lt_5(&mut tp, v2);
    let ra1_i = tp.inst_term(ra_r, vec![(0, nat, lit1)]);
    let ra1 = tp.eq_mp(ra1_i, is1);
    let ra2_i = tp.inst_term(ra_r, vec![(0, nat, lit2)]);
    let ra2 = tp.eq_mp(ra2_i, is2);

    let a_hyp = tp.assume(hyp);
    let d1_s_step = tp.sym(d1_r);
    let abs_eq = tp.trans_chain(&[d1_s_step, a_hyp, d2_r]);
    let rep_eq = tp.app_eq(rep_c, abs_eq);
    let ra1_sym = tp.sym(ra1);
    let lit_eq = tp.trans_chain(&[ra1_sym, rep_eq, ra2]);
    let neq = prove_nat_lit_neq(&mut tp, nl, v1, v2)?;
    let fls = tp.not_elim(l, neq, lit_eq);
    let _ = tp.not_intro(l, hyp, fls);
    admit_tp(core, &tp, label)
}

#[allow(clippy::too_many_arguments)]
fn prove_prog_equations(
    core: &mut Core,
    nl: &crate::nat_list::NatListHashes,
    prog_bij: &TypeBijectionHashes,
    prog_leaf_rep_unf: Hash,
    prog_node_rep_unf: Hash,
    is_prog_rep_unf: Hash,
    prog_leaf_unf: Hash,
    prog_node_unf: Hash,
    prog_len_unf: Hash,
    prog_fetch_unf: Hash,
) -> Result<(Hash, Hash, Hash, Hash), String> {
    let l = &nl.logic;

    // 1. is_prog_rep_leaf & is_prog_rep_node
    let is_leaf = {
        let mut a = TheoryArena::new();
        register_chkvm_v2_sigs(&mut a);
        let b = a.ty_bool();
        let w32 = ty_word32(&mut a);
        let prep = ty_prog_rep(&mut a);
        let pty = a.ty_fun(prep, b);
        let vw = a.mk_fvar(0, w32);
        let vp = a.mk_fvar(1, pty);
        let lr_c = a.mk_const0(C_PROG_LEAF_REP);
        let lrw = a.mk_app(lr_c, vw);
        let unf_s = mk_is_prog_rep_unf_schema(&mut a);
        let closed = mk_is_prog_rep_closed_body(&mut a, vp);
        let mut tp = TheoryProof::new(&mut a);
        let u_r = tp.ref_thm_concl(is_prog_rep_unf, unf_s);
        let u = tp.inst_term(u_r, vec![(0, prep, lrw)]);
        let a_cl = tp.assume(closed);
        let c1 = tp.conj_l(l, a_cl);
        let pw = tp.forall_elim(l, c1, vw);
        let imp = tp.disch(l, closed, pw);
        let all_p = tp.forall_intro(l, 1, pty, imp);
        let _ = tp.eq_mp_rev(u, all_p);
        admit_tp(core, &tp, "is_prog_rep_leaf")?
    };

    let is_node = {
        let mut a = TheoryArena::new();
        register_chkvm_v2_sigs(&mut a);
        let b = a.ty_bool();
        let prep = ty_prog_rep(&mut a);
        let pty = a.ty_fun(prep, b);
        let vl = a.mk_fvar(0, prep);
        let vr = a.mk_fvar(1, prep);
        let vp = a.mk_fvar(5, pty);
        let is_c = a.mk_const0(C_IS_PROG_REP);
        let nr_c = a.mk_const0(C_PROG_NODE_REP);
        let h1 = a.mk_app(is_c, vl);
        let h2 = a.mk_app(is_c, vr);
        let nlr = mk_app2(&mut a, nr_c, vl, vr);
        let unf_s = mk_is_prog_rep_unf_schema(&mut a);
        let closed = mk_is_prog_rep_closed_body(&mut a, vp);
        let mut tp = TheoryProof::new(&mut a);
        let u_r = tp.ref_thm_concl(is_prog_rep_unf, unf_s);
        let ul = tp.inst_term(u_r, vec![(0, prep, vl)]);
        let ur = tp.inst_term(u_r, vec![(0, prep, vr)]);
        let un = tp.inst_term(u_r, vec![(0, prep, nlr)]);
        let a_cl = tp.assume(closed);
        let a_h1 = tp.assume(h1);
        let a_h2 = tp.assume(h2);
        let all_l = tp.eq_mp(ul, a_h1);
        let imp_l = tp.forall_elim(l, all_l, vp);
        let pl = tp.mp(l, imp_l, a_cl);
        let all_r = tp.eq_mp(ur, a_h2);
        let imp_r = tp.forall_elim(l, all_r, vp);
        let pr = tp.mp(l, imp_r, a_cl);
        let c2 = tp.conj_r(l, a_cl);
        let c2_i = tp.forall_elim_many(l, c2, &[vl, vr]);
        let both = tp.conj(l, pl, pr);
        let p_n = tp.mp(l, c2_i, both);
        let imp = tp.disch(l, closed, p_n);
        let all_p = tp.forall_intro(l, 5, pty, imp);
        let res = tp.eq_mp_rev(un, all_p);
        let _ = tp.disch_many(l, &[h1, h2], res);
        admit_tp(core, &tp, "is_prog_rep_node")?
    };

    // 2. rep_prog_leaf & rep_prog_node
    let rep_leaf = {
        let mut a = TheoryArena::new();
        register_chkvm_v2_sigs(&mut a);
        let b = a.ty_bool();
        let w32 = ty_word32(&mut a);
        let prog = ty_prog(&mut a);
        let prep = ty_prog_rep(&mut a);
        let vw = a.mk_fvar(0, w32);
        let abs_c = a.mk_const0(C_ABS_PROG);
        let rep_c = a.mk_const0(C_REP_PROG);
        let is_c = a.mk_const0(C_IS_PROG_REP);
        let lr_c = a.mk_const0(C_PROG_LEAF_REP);
        let lrw = a.mk_app(lr_c, vw);
        let pl = mk_prog_leaf(&mut a, vw);
        let alrw = a.mk_app(abs_c, lrw);
        let lu_s = a.mk_eq_typed(prog, pl, alrw);
        let vx = a.mk_fvar(0, prep);
        let is_x = a.mk_app(is_c, vx);
        let ax = a.mk_app(abs_c, vx);
        let rax = a.mk_app(rep_c, ax);
        let ra_rhs = a.mk_eq_typed(prep, rax, vx);
        let ra_s = a.mk_eq_typed(b, is_x, ra_rhs);
        let isl_s = a.mk_app(is_c, lrw);
        let mut tp = TheoryProof::new(&mut a);
        let lu = tp.ref_thm_concl(prog_leaf_unf, lu_s);
        let r_lu = tp.app_eq(rep_c, lu);
        let ra_r = tp.ref_thm_concl(prog_bij.rep_abs, ra_s);
        let ra_i = tp.inst_term(ra_r, vec![(0, prep, lrw)]);
        let isl = tp.ref_thm_concl(is_leaf, isl_s);
        let eq2 = tp.eq_mp(ra_i, isl);
        let _ = tp.trans(r_lu, eq2);
        admit_tp(core, &tp, "rep_prog_leaf")?
    };

    let rep_node = {
        let mut a = TheoryArena::new();
        register_chkvm_v2_sigs(&mut a);
        let b = a.ty_bool();
        let prog = ty_prog(&mut a);
        let prep = ty_prog_rep(&mut a);
        let vl = a.mk_fvar(0, prog);
        let vr = a.mk_fvar(1, prog);
        let abs_c = a.mk_const0(C_ABS_PROG);
        let rep_c = a.mk_const0(C_REP_PROG);
        let is_c = a.mk_const0(C_IS_PROG_REP);
        let nr_c = a.mk_const0(C_PROG_NODE_REP);
        let rl = a.mk_app(rep_c, vl);
        let rr = a.mk_app(rep_c, vr);
        let nlr = mk_app2(&mut a, nr_c, rl, rr);
        let pn = mk_prog_node(&mut a, vl, vr);
        let anlr = a.mk_app(abs_c, nlr);
        let nu_s = a.mk_eq_typed(prog, pn, anlr);
        let vx = a.mk_fvar(0, prep);
        let vy = a.mk_fvar(1, prep);
        let is_x = a.mk_app(is_c, vx);
        let is_y = a.mk_app(is_c, vy);
        let ax = a.mk_app(abs_c, vx);
        let rax = a.mk_app(rep_c, ax);
        let ra_rhs = a.mk_eq_typed(prep, rax, vx);
        let ra_s = a.mk_eq_typed(b, is_x, ra_rhs);
        let vp = a.mk_fvar(0, prog);
        let rp_p = a.mk_app(rep_c, vp);
        let rp_s = a.mk_app(is_c, rp_p);
        let nxy = mk_app2(&mut a, nr_c, vx, vy);
        let is_nxy = a.mk_app(is_c, nxy);
        let imp2 = mk_c_imp(&mut a, is_y, is_nxy);
        let isn_s = mk_c_imp(&mut a, is_x, imp2);

        let mut tp = TheoryProof::new(&mut a);
        let nu = tp.ref_thm_concl(prog_node_unf, nu_s);
        let r_nu = tp.app_eq(rep_c, nu);
        let rp_r = tp.ref_thm_concl(prog_bij.rep_prop, rp_s);
        let is_rl = tp.inst_term(rp_r, vec![(0, prog, vl)]);
        let is_rr = tp.inst_term(rp_r, vec![(0, prog, vr)]);
        let isn_r = tp.ref_thm_concl(is_node, isn_s);
        let isn_i = tp.inst_term(isn_r, vec![(0, prep, rl), (1, prep, rr)]);
        let is_nlr = tp.mp_many(l, isn_i, &[is_rl, is_rr]);
        let ra_r = tp.ref_thm_concl(prog_bij.rep_abs, ra_s);
        let ra_i = tp.inst_term(ra_r, vec![(0, prep, nlr)]);
        let eq2 = tp.eq_mp(ra_i, is_nlr);
        let _ = tp.trans(r_nu, eq2);
        admit_tp(core, &tp, "rep_prog_node")?
    };

    // 3. `prog_len_leaf`, `prog_len_node`, `prog_fetch_leaf`, `prog_fetch_node`
    let prog_len_leaf = {
        let mut a = TheoryArena::new();
        register_chkvm_v2_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let w32 = ty_word32(&mut a);
        let fn_ty = a.ty_fun(nat, w32);
        let prog = ty_prog(&mut a);
        let prep = ty_prog_rep(&mut a);
        let vw = a.mk_fvar(0, w32);
        let vp = a.mk_fvar(0, prog);
        let rep_c = a.mk_const0(C_REP_PROG);
        let lr_c = a.mk_const0(C_PROG_LEAF_REP);
        let pl = mk_prog_leaf(&mut a, vw);
        let rep_p = a.mk_app(rep_c, vp);
        let len_p = mk_prog_len(&mut a, vp);
        let fst_rp = mk_fst(&mut a, nat, fn_ty, rep_p);
        let len_u_s = a.mk_eq_typed(nat, len_p, fst_rp);
        let rep_pl = a.mk_app(rep_c, pl);
        let lrw = a.mk_app(lr_c, vw);
        let rl_s = a.mk_eq_typed(prep, rep_pl, lrw);
        let n1 = mk_nat_lit(&mut a, 1);
        let lam_w = mk_lam(&mut a, 1, nat, vw);
        let pr_w = mk_pair(&mut a, nat, fn_ty, n1, lam_w);
        let lru_s = a.mk_eq_typed(prep, lrw, pr_w);

        let mut tp = TheoryProof::new(&mut a);
        let fst_c = tp.arena_mut().mk_const(crate::logic::C_FST, vec![nat, fn_ty]);
        let u_r = tp.ref_thm_concl(prog_len_unf, len_u_s);
        let u = tp.inst_term(u_r, vec![(0, prog, pl)]);
        let rl = tp.ref_thm_concl(rep_leaf, rl_s);
        let lru = tp.ref_thm_concl(prog_leaf_rep_unf, lru_s);
        let eq_rep = tp.trans(rl, lru);
        let f_eq = tp.app_eq(fst_c, eq_rep);
        let fp = tp.fst_pair_step(l, nat, fn_ty, n1, lam_w);
        let _ = tp.trans_chain(&[u, f_eq, fp]);
        admit_tp(core, &tp, "prog_len_leaf")?
    };

    let prog_len_node = {
        let mut a = TheoryArena::new();
        register_chkvm_v2_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let w32 = ty_word32(&mut a);
        let fn_ty = a.ty_fun(nat, w32);
        let prog = ty_prog(&mut a);
        let prep = ty_prog_rep(&mut a);
        let vl = a.mk_fvar(0, prog);
        let vr = a.mk_fvar(1, prog);
        let vp = a.mk_fvar(0, prog);
        let rep_c = a.mk_const0(C_REP_PROG);
        let nr_c = a.mk_const0(C_PROG_NODE_REP);
        let pn = mk_prog_node(&mut a, vl, vr);
        let rep_p = a.mk_app(rep_c, vp);
        let len_p = mk_prog_len(&mut a, vp);
        let fst_rp = mk_fst(&mut a, nat, fn_ty, rep_p);
        let len_u_s = a.mk_eq_typed(nat, len_p, fst_rp);
        let rl = a.mk_app(rep_c, vl);
        let rr = a.mk_app(rep_c, vr);
        let rep_pn = a.mk_app(rep_c, pn);
        let nlr = mk_app2(&mut a, nr_c, rl, rr);
        let rn_s = a.mk_eq_typed(prep, rep_pn, nlr);

        let vxl = a.mk_fvar(0, prep);
        let vxr = a.mk_fvar(1, prep);
        let vi = a.mk_fvar(2, nat);
        let xl_len = mk_fst(&mut a, nat, fn_ty, vxl);
        let xr_len = mk_fst(&mut a, nat, fn_ty, vxr);
        let xl_fn = mk_snd(&mut a, nat, fn_ty, vxl);
        let xr_fn = mk_snd(&mut a, nat, fn_ty, vxr);
        let sum_x = mk_nat_add(&mut a, xl_len, xr_len);
        let i_lt = mk_nat_lt(&mut a, vi, xl_len);
        let xli = a.mk_app(xl_fn, vi);
        let diff = mk_nat_sub(&mut a, vi, xl_len);
        let xri = a.mk_app(xr_fn, diff);
        let lbody = mk_c_cond(&mut a, w32, i_lt, xli, xri);
        let lfn = mk_lam(&mut a, 2, nat, lbody);
        let nru_lhs = mk_app2(&mut a, nr_c, vxl, vxr);
        let nru_rhs = mk_pair(&mut a, nat, fn_ty, sum_x, lfn);
        let nru_s = a.mk_eq_typed(prep, nru_lhs, nru_rhs);

        let mut tp = TheoryProof::new(&mut a);
        let fst_c = tp.arena_mut().mk_const(crate::logic::C_FST, vec![nat, fn_ty]);
        let add_c = tp.arena_mut().mk_const0(crate::prov_holw_v2::C_NAT_ADD);
        let u_r = tp.ref_thm_concl(prog_len_unf, len_u_s);
        let u_pn = tp.inst_term(u_r, vec![(0, prog, pn)]);
        let u_l = tp.inst_term(u_r, vec![(0, prog, vl)]);
        let u_r_step = tp.inst_term(u_r, vec![(0, prog, vr)]);
        let rn = tp.ref_thm_concl(rep_node, rn_s);
        let nru_r = tp.ref_thm_concl(prog_node_rep_unf, nru_s);
        let nru_i = tp.inst_term(nru_r, vec![(0, prep, rl), (1, prep, rr)]);
        let eq_rep = tp.trans(rn, nru_i);
        let f_eq = tp.app_eq(fst_c, eq_rep);
        let (_, _, pair_rhs) = dest_eq_res(&tp, nru_i.concl, "nru_i")?;
        let (p1, lookup_fn_i) = dest_app_res(&tp, pair_rhs, "nru_i snd")?;
        let (_, sum_len_i) = dest_app_res(&tp, p1, "nru_i fst")?;
        let fp = tp.fst_pair_step(l, nat, fn_ty, sum_len_i, lookup_fn_i);
        let ul_s = tp.sym(u_l);
        let ur_s = tp.sym(u_r_step);
        let back = tp.app2_eq(add_c, ul_s, ur_s);
        let _ = tp.trans_chain(&[u_pn, f_eq, fp, back]);
        admit_tp(core, &tp, "prog_len_node")?
    };

    let prog_fetch_leaf = {
        let mut a = TheoryArena::new();
        register_chkvm_v2_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let w32 = ty_word32(&mut a);
        let fn_ty = a.ty_fun(nat, w32);
        let prog = ty_prog(&mut a);
        let prep = ty_prog_rep(&mut a);
        let vw = a.mk_fvar(0, w32);
        let vpc = a.mk_fvar(1, nat);
        let vp = a.mk_fvar(0, prog);
        let rep_c = a.mk_const0(C_REP_PROG);
        let lr_c = a.mk_const0(C_PROG_LEAF_REP);
        let pl = mk_prog_leaf(&mut a, vw);
        let rep_p = a.mk_app(rep_c, vp);
        let pf_p = mk_prog_fetch(&mut a, vp, vpc);
        let snd_rp = mk_snd(&mut a, nat, fn_ty, rep_p);
        let snd_pc = a.mk_app(snd_rp, vpc);
        let fu_s = a.mk_eq_typed(w32, pf_p, snd_pc);
        let rep_pl = a.mk_app(rep_c, pl);
        let lrw = a.mk_app(lr_c, vw);
        let rl_s = a.mk_eq_typed(prep, rep_pl, lrw);
        let n1 = mk_nat_lit(&mut a, 1);
        let lam_w = mk_lam(&mut a, 2, nat, vw);
        let pr_w = mk_pair(&mut a, nat, fn_ty, n1, lam_w);
        let lru_s = a.mk_eq_typed(prep, lrw, pr_w);

        let mut tp = TheoryProof::new(&mut a);
        let snd_c = tp.arena_mut().mk_const(crate::logic::C_SND, vec![nat, fn_ty]);
        let u_r = tp.ref_thm_concl(prog_fetch_unf, fu_s);
        let u = tp.inst_term(u_r, vec![(0, prog, pl)]);
        let rl = tp.ref_thm_concl(rep_leaf, rl_s);
        let lru = tp.ref_thm_concl(prog_leaf_rep_unf, lru_s);
        let eq_rep = tp.trans(rl, lru);
        let s_eq = tp.app_eq(snd_c, eq_rep);
        let sp = tp.snd_pair_step(l, nat, fn_ty, n1, lam_w);
        let fn_eq = tp.trans(s_eq, sp);
        let r_pc = tp.refl(vpc);
        let app_eq = tp.mk_comb(fn_eq, r_pc);
        let b_w = tp.beta(lam_w, vpc);
        let _ = tp.trans_chain(&[u, app_eq, b_w]);
        admit_tp(core, &tp, "prog_fetch_leaf")?
    };

    let prog_fetch_node = {
        let mut a = TheoryArena::new();
        register_chkvm_v2_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let w32 = ty_word32(&mut a);
        let fn_ty = a.ty_fun(nat, w32);
        let prog = ty_prog(&mut a);
        let prep = ty_prog_rep(&mut a);
        let vl = a.mk_fvar(0, prog);
        let vr = a.mk_fvar(1, prog);
        let vpc = a.mk_fvar(2, nat);
        let vp = a.mk_fvar(0, prog);
        let vi_f = a.mk_fvar(1, nat);
        let rep_c = a.mk_const0(C_REP_PROG);
        let nr_c = a.mk_const0(C_PROG_NODE_REP);
        let pn = mk_prog_node(&mut a, vl, vr);
        let rep_p = a.mk_app(rep_c, vp);
        let len_p = mk_prog_len(&mut a, vp);
        let fst_rp = mk_fst(&mut a, nat, fn_ty, rep_p);
        let len_u_s = a.mk_eq_typed(nat, len_p, fst_rp);
        let pf_p = mk_prog_fetch(&mut a, vp, vi_f);
        let snd_rp = mk_snd(&mut a, nat, fn_ty, rep_p);
        let snd_i = a.mk_app(snd_rp, vi_f);
        let fu_s = a.mk_eq_typed(w32, pf_p, snd_i);
        let rl = a.mk_app(rep_c, vl);
        let rr = a.mk_app(rep_c, vr);
        let rep_pn = a.mk_app(rep_c, pn);
        let nlr = mk_app2(&mut a, nr_c, rl, rr);
        let rn_s = a.mk_eq_typed(prep, rep_pn, nlr);

        let vxl = a.mk_fvar(0, prep);
        let vxr = a.mk_fvar(1, prep);
        let vi = a.mk_fvar(3, nat);
        let xl_len = mk_fst(&mut a, nat, fn_ty, vxl);
        let xr_len = mk_fst(&mut a, nat, fn_ty, vxr);
        let xl_fn = mk_snd(&mut a, nat, fn_ty, vxl);
        let xr_fn = mk_snd(&mut a, nat, fn_ty, vxr);
        let sum_x = mk_nat_add(&mut a, xl_len, xr_len);
        let i_lt = mk_nat_lt(&mut a, vi, xl_len);
        let xli = a.mk_app(xl_fn, vi);
        let diff = mk_nat_sub(&mut a, vi, xl_len);
        let xri = a.mk_app(xr_fn, diff);
        let lbody = mk_c_cond(&mut a, w32, i_lt, xli, xri);
        let lfn = mk_lam(&mut a, 3, nat, lbody);
        let nru_lhs = mk_app2(&mut a, nr_c, vxl, vxr);
        let nru_rhs = mk_pair(&mut a, nat, fn_ty, sum_x, lfn);
        let nru_s = a.mk_eq_typed(prep, nru_lhs, nru_rhs);

        let mut tp = TheoryProof::new(&mut a);
        let snd_c = tp.arena_mut().mk_const(crate::logic::C_SND, vec![nat, fn_ty]);
        let cond_c = tp.arena_mut().mk_const(crate::logic::C_COND, vec![w32]);
        let lt_c = tp.arena_mut().mk_const0(crate::prov_holw_v2::C_NAT_LT);
        let sub_c = tp.arena_mut().mk_const0(crate::prov_holw_v2::C_NAT_SUB);
        let len_u = tp.ref_thm_concl(prog_len_unf, len_u_s);
        let fu_r = tp.ref_thm_concl(prog_fetch_unf, fu_s);
        let u_pn = tp.inst_term(fu_r, vec![(0, prog, pn), (1, nat, vpc)]);
        let u_len_l = tp.inst_term(len_u, vec![(0, prog, vl)]);
        let u_len_l_s = tp.sym(u_len_l);
        let u_fl = tp.inst_term(fu_r, vec![(0, prog, vl), (1, nat, vpc)]);
        let u_fl_s = tp.sym(u_fl);
        let diff_l = { let _m52 = mk_prog_len(tp.arena_mut(), vl); mk_nat_sub(tp.arena_mut(), vpc, _m52) };
        let u_fr = tp.inst_term(fu_r, vec![(0, prog, vr), (1, nat, diff_l)]);
        let u_fr_s = tp.sym(u_fr);

        let rn = tp.ref_thm_concl(rep_node, rn_s);
        let nru_r = tp.ref_thm_concl(prog_node_rep_unf, nru_s);
        let nru_i = tp.inst_term(nru_r, vec![(0, prep, rl), (1, prep, rr)]);
        let eq_rep = tp.trans(rn, nru_i);
        let s_eq = tp.app_eq(snd_c, eq_rep);
        let (_, _, pair_rhs) = dest_eq_res(&tp, nru_i.concl, "pfn nru")?;
        let (p1, lookup_fn_i) = dest_app_res(&tp, pair_rhs, "pfn snd")?;
        let (_, sum_len_i) = dest_app_res(&tp, p1, "pfn fst")?;
        let sp = tp.snd_pair_step(l, nat, fn_ty, sum_len_i, lookup_fn_i);
        let fn_eq = tp.trans(s_eq, sp);
        let r_pc = tp.refl(vpc);
        let app_eq = tp.mk_comb(fn_eq, r_pc);
        let b_eq = tp.beta(lookup_fn_i, vpc);

        let cond_eq = tp.app2_eq(lt_c, r_pc, u_len_l_s);
        let diff_eq = tp.app2_eq(sub_c, r_pc, u_len_l_s);
        let snd_rr = mk_snd(tp.arena_mut(), nat, fn_ty, rr);
        let fr_rw1 = tp.app_eq(snd_rr, diff_eq);
        let fr_rw = tp.trans(fr_rw1, u_fr_s);
        let back = tp.app_many_eq(cond_c, &[cond_eq, u_fl_s, fr_rw]);
        let _ = tp.trans_chain(&[u_pn, app_eq, b_eq, back]);
        admit_tp(core, &tp, "prog_fetch_node")?
    };

    Ok((prog_len_leaf, prog_len_node, prog_fetch_leaf, prog_fetch_node))
}

// ============================================================================
// Proof Section B: `vm_run_compose`, `vm_run_loop_ind`, `vm_run_ro_frame`
// ============================================================================

#[allow(clippy::too_many_arguments, clippy::type_complexity)]
fn prove_chkvm_compositional_lemmas(
    core: &mut Core,
    prov: &ProvHolwV2Theorems,
    step_halt_unf: Hash,
    step_cont_unf: Hash,
    mem_set_unf: Hash,
    st8_unf: Hash,
    st32_unf: Hash,
    st64_unf: Hash,
    nonstore_def: Hash,
    nonstore_unf: Hash,
    store_def: Hash,
    store_unf: Hash,
    step_spec_def: Hash,
    step_spec_unf: Hash,
    exec_state_unf: Hash,
    exec_n_unf: Hash,
) -> Result<
    (
        Hash,
        Hash,
        Hash,
        Hash,
        Hash,
        Hash,
        Hash,
        Hash,
        Hash,
        Hash,
        Hash,
        Hash,
    ),
    String,
> {
    let nl = &prov.nat_list;
    let l = &nl.logic;

    // ------------------------------------------------------------------------
    // B1. `vm_exec_state_zero`, `vm_exec_state_suc`, `vm_exec_zero`, `vm_exec_suc`
    // ------------------------------------------------------------------------
    let mk_exec_state_unf_parts = |a: &mut HolArena, vp: TermId| -> (TermId, TermId) {
        let b = a.ty_bool();
        let nat = ty_nat(a);
        let res = ty_vmres(a);
        let st = ty_vm_state(a);
        let sr = ty_step_res(a);
        let inn_ty = ty_pair(a, res, st);
        let fn_ty = a.ty_fun(st, sr);
        let vrec = a.mk_fvar(4, fn_ty);
        let vs2 = a.mk_fvar(5, st);
        let base_body = mk_step_cont(a, vs2);
        let base = mk_lam(a, 5, st, base_body);
        let sr1 = mk_vm_step_spec(a, vp, vs2);
        let is_cont = mk_fst(a, b, inn_ty, sr1);
        let inn = mk_snd(a, b, inn_ty, sr1);
        let next_st = mk_snd(a, res, st, inn);
        let rec_next = a.mk_app(vrec, next_st);
        let step_body = mk_c_cond(a, sr, is_cont, rec_next, sr1);
        let step = mk_lam_many(a, &[(3, nat), (4, fn_ty), (5, st)], step_body);
        (base, step)
    };

    let vm_exec_state_zero = {
        let mut a = TheoryArena::new();
        register_chkvm_v2_sigs(&mut a);
        let tv0 = a.ty_var(0);
        let nat = ty_nat(&mut a);
        let prog = ty_prog(&mut a);
        let st = ty_vm_state(&mut a);
        let sr = ty_step_res(&mut a);
        let fn_ty = a.ty_fun(st, sr);
        let vp = a.mk_fvar(0, prog);
        let vn = a.mk_fvar(1, nat);
        let vs = a.mk_fvar(2, st);
        let nz = mk_nat_zero(&mut a);
        let (base, step) = mk_exec_state_unf_parts(&mut a, vp);
        let rec_p = mk_nat_rec(&mut a, fn_ty, base, step, vn);
        let rhs_u = a.mk_app(rec_p, vs);
        let lhs_u = mk_vm_exec_state_n(&mut a, vp, vn, vs);
        let u_s = a.mk_eq_typed(sr, lhs_u, rhs_u);

        let st_t0 = {
            let aa = a.ty_fun(tv0, tv0);
            a.ty_fun(nat, aa)
        };
        let vz = a.mk_fvar(0, tv0);
        let vst = a.mk_fvar(1, st_t0);
        let rz_lhs = mk_nat_rec(&mut a, tv0, vz, vst, nz);
        let rz_s = a.mk_eq_typed(tv0, rz_lhs, vz);

        let mut tp = TheoryProof::new(&mut a);
        let u_r = tp.ref_thm_concl(exec_state_unf, u_s);
        let u0 = tp.inst_term(u_r, vec![(1, nat, nz)]);
        let rz_r = tp.ref_thm_concl(prov.nat_rec_zero, rz_s);
        let rz_t = tp.inst_type(rz_r, vec![(0, fn_ty)]);
        let st_fn_ty = {
            let ff = tp.arena_mut().ty_fun(fn_ty, fn_ty);
            tp.arena_mut().ty_fun(nat, ff)
        };
        let rz_i = tp.inst_term(rz_t, vec![(0, fn_ty, base), (1, st_fn_ty, step)]);
        let r_vs = tp.refl(vs);
        let app_eq = tp.mk_comb(rz_i, r_vs);
        let b_eq = tp.beta(base, vs);
        let _ = tp.trans_chain(&[u0, app_eq, b_eq]);
        admit_tp(core, &tp, "vm_exec_state_zero")?
    };

    let vm_exec_state_suc = {
        let mut a = TheoryArena::new();
        register_chkvm_v2_sigs(&mut a);
        let tv0 = a.ty_var(0);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let prog = ty_prog(&mut a);
        let res = ty_vmres(&mut a);
        let st = ty_vm_state(&mut a);
        let sr = ty_step_res(&mut a);
        let inn_ty = ty_pair(&mut a, res, st);
        let fn_ty = a.ty_fun(st, sr);
        let vp = a.mk_fvar(0, prog);
        let vn = a.mk_fvar(1, nat);
        let vs = a.mk_fvar(2, st);
        let sn = mk_nat_suc(&mut a, vn);
        let (base, step) = mk_exec_state_unf_parts(&mut a, vp);
        let rec_n = mk_nat_rec(&mut a, fn_ty, base, step, vn);
        let rhs_u = a.mk_app(rec_n, vs);
        let lhs_u = mk_vm_exec_state_n(&mut a, vp, vn, vs);
        let u_s = a.mk_eq_typed(sr, lhs_u, rhs_u);

        let st_t0 = {
            let aa = a.ty_fun(tv0, tv0);
            a.ty_fun(nat, aa)
        };
        let vz = a.mk_fvar(0, tv0);
        let vst = a.mk_fvar(1, st_t0);
        let vk = a.mk_fvar(2, nat);
        let sk = mk_nat_suc(&mut a, vk);
        let rs_lhs = mk_nat_rec(&mut a, tv0, vz, vst, sk);
        let rn_k = mk_nat_rec(&mut a, tv0, vz, vst, vk);
        let rs_rhs = mk_app2(&mut a, vst, vk, rn_k);
        let rs_s = a.mk_eq_typed(tv0, rs_lhs, rs_rhs);

        let mut tp = TheoryProof::new(&mut a);
        let cond_c = tp.arena_mut().mk_const(crate::logic::C_COND, vec![sr]);
        let u_r = tp.ref_thm_concl(exec_state_unf, u_s);
        let us = tp.inst_term(u_r, vec![(1, nat, sn)]);
        let rs_r = tp.ref_thm_concl(prov.nat_rec_suc, rs_s);
        let rs_t = tp.inst_type(rs_r, vec![(0, fn_ty)]);
        let st_fn_ty = {
            let ff = tp.arena_mut().ty_fun(fn_ty, fn_ty);
            tp.arena_mut().ty_fun(nat, ff)
        };
        let rs_i = tp.inst_term(rs_t, vec![(0, fn_ty, base), (1, st_fn_ty, step), (2, nat, vn)]);
        let r_vs = tp.refl(vs);
        let app_eq = tp.mk_comb(rs_i, r_vs);
        let b_eq = tp.beta_n(step, &[vn, rec_n, vs]);

        let sr1 = mk_vm_step_spec(tp.arena_mut(), vp, vs);
        let is_cont = mk_fst(tp.arena_mut(), b, inn_ty, sr1);
        let inn = mk_snd(tp.arena_mut(), b, inn_ty, sr1);
        let next_st = mk_snd(tp.arena_mut(), res, st, inn);
        let un_next = tp.inst_term(u_r, vec![(2, st, next_st)]);
        let un_next_s = tp.sym(un_next);
        let r_ic = tp.refl(is_cont);
        let r_sr1 = tp.refl(sr1);
        let rw = tp.app_many_eq(cond_c, &[r_ic, un_next_s, r_sr1]);
        let _ = tp.trans_chain(&[us, app_eq, b_eq, rw]);
        admit_tp(core, &tp, "vm_exec_state_suc")?
    };

    // Helper: `⊢ FST (C_STEP_CONT s) = TRUE`, `SND (SND (C_STEP_CONT s)) = s`,
    // `FST (C_STEP_HALT r) = FALSE`, `FST (SND (C_STEP_HALT r)) = r`, `~(C_STEP_HALT r = C_STEP_CONT s)`,
    // `C_STEP_CONT s1 = C_STEP_CONT s2 ==> s1 = s2`
    let step_cont_fst = {
        let mut a = TheoryArena::new();
        register_chkvm_v2_sigs(&mut a);
        let b = a.ty_bool();
        let res = ty_vmres(&mut a);
        let st = ty_vm_state(&mut a);
        let sr = ty_step_res(&mut a);
        let inn_ty = ty_pair(&mut a, res, st);
        let vs = a.mk_fvar(0, st);
        let ct = mk_c_true(&mut a);
        let rej = a.mk_const0(C_VM_REJECT);
        let inn = mk_pair(&mut a, res, st, rej, vs);
        let rhs = mk_pair(&mut a, b, inn_ty, ct, inn);
        let lhs = mk_step_cont(&mut a, vs);
        let u_s = a.mk_eq_typed(sr, lhs, rhs);
        let mut tp = TheoryProof::new(&mut a);
        let fst_c = tp.arena_mut().mk_const(crate::logic::C_FST, vec![b, inn_ty]);
        let u = tp.ref_thm_concl(step_cont_unf, u_s);
        let f_u = tp.app_eq(fst_c, u);
        let fp = tp.fst_pair_step(l, b, inn_ty, ct, inn);
        let _ = tp.trans(f_u, fp);
        admit_tp(core, &tp, "step_cont_fst")?
    };

    let step_cont_st = {
        let mut a = TheoryArena::new();
        register_chkvm_v2_sigs(&mut a);
        let b = a.ty_bool();
        let res = ty_vmres(&mut a);
        let st = ty_vm_state(&mut a);
        let sr = ty_step_res(&mut a);
        let inn_ty = ty_pair(&mut a, res, st);
        let vs = a.mk_fvar(0, st);
        let ct = mk_c_true(&mut a);
        let rej = a.mk_const0(C_VM_REJECT);
        let inn = mk_pair(&mut a, res, st, rej, vs);
        let rhs = mk_pair(&mut a, b, inn_ty, ct, inn);
        let lhs = mk_step_cont(&mut a, vs);
        let u_s = a.mk_eq_typed(sr, lhs, rhs);
        let mut tp = TheoryProof::new(&mut a);
        let snd1_c = tp.arena_mut().mk_const(crate::logic::C_SND, vec![b, inn_ty]);
        let snd2_c = tp.arena_mut().mk_const(crate::logic::C_SND, vec![res, st]);
        let u = tp.ref_thm_concl(step_cont_unf, u_s);
        let s1 = tp.app_eq(snd1_c, u);
        let sp1 = tp.snd_pair_step(l, b, inn_ty, ct, inn);
        let s_inn = tp.trans(s1, sp1);
        let s2 = tp.app_eq(snd2_c, s_inn);
        let sp2 = tp.snd_pair_step(l, res, st, rej, vs);
        let _ = tp.trans(s2, sp2);
        admit_tp(core, &tp, "step_cont_st")?
    };

    let step_halt_fst = {
        let mut a = TheoryArena::new();
        register_chkvm_v2_sigs(&mut a);
        let b = a.ty_bool();
        let res = ty_vmres(&mut a);
        let st = ty_vm_state(&mut a);
        let sr = ty_step_res(&mut a);
        let inn_ty = ty_pair(&mut a, res, st);
        let vr = a.mk_fvar(0, res);
        let ch = a.mk_const(CONST_CHOICE, vec![st]);
        let ct = mk_c_true(&mut a);
        let pred = mk_lam(&mut a, 1, st, ct);
        let arb_st = a.mk_app(ch, pred);
        let cf = mk_c_false(&mut a);
        let inn = mk_pair(&mut a, res, st, vr, arb_st);
        let rhs = mk_pair(&mut a, b, inn_ty, cf, inn);
        let lhs = mk_step_halt(&mut a, vr);
        let u_s = a.mk_eq_typed(sr, lhs, rhs);
        let mut tp = TheoryProof::new(&mut a);
        let fst_c = tp.arena_mut().mk_const(crate::logic::C_FST, vec![b, inn_ty]);
        let u = tp.ref_thm_concl(step_halt_unf, u_s);
        let f_u = tp.app_eq(fst_c, u);
        let fp = tp.fst_pair_step(l, b, inn_ty, cf, inn);
        let _ = tp.trans(f_u, fp);
        admit_tp(core, &tp, "step_halt_fst")?
    };

    let step_halt_res = {
        let mut a = TheoryArena::new();
        register_chkvm_v2_sigs(&mut a);
        let b = a.ty_bool();
        let res = ty_vmres(&mut a);
        let st = ty_vm_state(&mut a);
        let sr = ty_step_res(&mut a);
        let inn_ty = ty_pair(&mut a, res, st);
        let vr = a.mk_fvar(0, res);
        let ch = a.mk_const(CONST_CHOICE, vec![st]);
        let ct = mk_c_true(&mut a);
        let pred = mk_lam(&mut a, 1, st, ct);
        let arb_st = a.mk_app(ch, pred);
        let cf = mk_c_false(&mut a);
        let inn = mk_pair(&mut a, res, st, vr, arb_st);
        let rhs = mk_pair(&mut a, b, inn_ty, cf, inn);
        let lhs = mk_step_halt(&mut a, vr);
        let u_s = a.mk_eq_typed(sr, lhs, rhs);
        let mut tp = TheoryProof::new(&mut a);
        let snd_c = tp.arena_mut().mk_const(crate::logic::C_SND, vec![b, inn_ty]);
        let fst_c = tp.arena_mut().mk_const(crate::logic::C_FST, vec![res, st]);
        let u = tp.ref_thm_concl(step_halt_unf, u_s);
        let s1 = tp.app_eq(snd_c, u);
        let sp1 = tp.snd_pair_step(l, b, inn_ty, cf, inn);
        let s_inn = tp.trans(s1, sp1);
        let f2 = tp.app_eq(fst_c, s_inn);
        let fp2 = tp.fst_pair_step(l, res, st, vr, arb_st);
        let _ = tp.trans(f2, fp2);
        admit_tp(core, &tp, "step_halt_res")?
    };

    let step_halt_neq_cont = {
        let mut a = TheoryArena::new();
        register_chkvm_v2_sigs(&mut a);
        let b = a.ty_bool();
        let res = ty_vmres(&mut a);
        let st = ty_vm_state(&mut a);
        let sr = ty_step_res(&mut a);
        let inn_ty = ty_pair(&mut a, res, st);
        let vr = a.mk_fvar(0, res);
        let vs = a.mk_fvar(1, st);
        let sh = mk_step_halt(&mut a, vr);
        let sc = mk_step_cont(&mut a, vs);
        let hyp = a.mk_eq_typed(sr, sh, sc);
        let f_sh = mk_fst(&mut a, b, inn_ty, sh);
        let cf = mk_c_false(&mut a);
        let hf_s = a.mk_eq_typed(b, f_sh, cf);
        let vs0 = a.mk_fvar(0, st);
        let sc0 = mk_step_cont(&mut a, vs0);
        let f_sc0 = mk_fst(&mut a, b, inn_ty, sc0);
        let ct = mk_c_true(&mut a);
        let cf_s = a.mk_eq_typed(b, f_sc0, ct);

        let mut tp = TheoryProof::new(&mut a);
        let fst_c = tp.arena_mut().mk_const(crate::logic::C_FST, vec![b, inn_ty]);
        let a_hyp = tp.assume(hyp);
        let f_eq = tp.app_eq(fst_c, a_hyp);
        let hf = tp.ref_thm_concl(step_halt_fst, hf_s);
        let hf_sym = tp.sym(hf);
        let cf_r = tp.ref_thm_concl(step_cont_fst, cf_s);
        let cf_i = tp.inst_term(cf_r, vec![(0, st, vs)]);
        let f_eq_t = tp.trans_chain(&[hf_sym, f_eq, cf_i]);
        let t_eq_f = tp.sym(f_eq_t);
        let ntf = not_true_eq_false_step(&mut tp, l);
        let fls = tp.not_elim(l, ntf, t_eq_f);
        let _ = tp.not_intro(l, hyp, fls);
        admit_tp(core, &tp, "step_halt_neq_cont")?
    };

    let step_cont_inj = {
        let mut a = TheoryArena::new();
        register_chkvm_v2_sigs(&mut a);
        let b = a.ty_bool();
        let res = ty_vmres(&mut a);
        let st = ty_vm_state(&mut a);
        let sr = ty_step_res(&mut a);
        let inn_ty = ty_pair(&mut a, res, st);
        let s1 = a.mk_fvar(0, st);
        let s2 = a.mk_fvar(1, st);
        let sc1 = mk_step_cont(&mut a, s1);
        let sc2 = mk_step_cont(&mut a, s2);
        let hyp = a.mk_eq_typed(sr, sc1, sc2);
        let inn1 = mk_snd(&mut a, b, inn_ty, sc1);
        let st1 = mk_snd(&mut a, res, st, inn1);
        let cs_s = a.mk_eq_typed(st, st1, s1);

        let mut tp = TheoryProof::new(&mut a);
        let snd1_c = tp.arena_mut().mk_const(crate::logic::C_SND, vec![b, inn_ty]);
        let snd2_c = tp.arena_mut().mk_const(crate::logic::C_SND, vec![res, st]);
        let cs_r = tp.ref_thm_concl(step_cont_st, cs_s);
        let cs1 = tp.sym(cs_r);
        let cs2 = tp.inst_term(cs_r, vec![(0, st, s2)]);
        let a_hyp = tp.assume(hyp);
        let e1 = tp.app_eq(snd1_c, a_hyp);
        let e2 = tp.app_eq(snd2_c, e1);
        let eq = tp.trans_chain(&[cs1, e2, cs2]);
        let _ = tp.disch(l, hyp, eq);
        admit_tp(core, &tp, "step_cont_inj")?
    };

    // `vm_exec_zero`: `⊢ C_VM_EXEC_N P 0 s = C_VM_OOF`
    let vm_exec_zero = {
        let mut a = TheoryArena::new();
        register_chkvm_v2_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let prog = ty_prog(&mut a);
        let res = ty_vmres(&mut a);
        let st = ty_vm_state(&mut a);
        let sr = ty_step_res(&mut a);
        let inn_ty = ty_pair(&mut a, res, st);
        let vp = a.mk_fvar(0, prog);
        let vn = a.mk_fvar(1, nat);
        let vs = a.mk_fvar(2, st);
        let nz = mk_nat_zero(&mut a);
        let oof = a.mk_const0(C_VM_OOF);
        let ct = mk_c_true(&mut a);

        let es_n = mk_vm_exec_state_n(&mut a, vp, vn, vs);
        let ic_n = mk_fst(&mut a, b, inn_ty, es_n);
        let inn_n = mk_snd(&mut a, b, inn_ty, es_n);
        let hr_n = mk_fst(&mut a, res, st, inn_n);
        let ex_rhs = mk_c_cond(&mut a, res, ic_n, oof, hr_n);
        let ex_lhs = mk_vm_exec_n(&mut a, vp, vn, vs);
        let ex_u_s = a.mk_eq_typed(res, ex_lhs, ex_rhs);

        let es0_l = mk_vm_exec_state_n(&mut a, vp, nz, vs);
        let sc_s = mk_step_cont(&mut a, vs);
        let es0_s = a.mk_eq_typed(sr, es0_l, sc_s);

        let vs0 = a.mk_fvar(0, st);
        let sc0 = mk_step_cont(&mut a, vs0);
        let f_sc0 = mk_fst(&mut a, b, inn_ty, sc0);
        let scf_s = a.mk_eq_typed(b, f_sc0, ct);

        let mut tp = TheoryProof::new(&mut a);
        let cond_c = tp.arena_mut().mk_const(crate::logic::C_COND, vec![res]);
        let fst_c = tp.arena_mut().mk_const(crate::logic::C_FST, vec![b, inn_ty]);
        let snd_c = tp.arena_mut().mk_const(crate::logic::C_SND, vec![b, inn_ty]);
        let fst_r_c = tp.arena_mut().mk_const(crate::logic::C_FST, vec![res, st]);

        let u_r = tp.ref_thm_concl(exec_n_unf, ex_u_s);
        let u0 = tp.inst_term(u_r, vec![(1, nat, nz)]);
        let es0 = tp.ref_thm_concl(vm_exec_state_zero, es0_s);
        let f_es0 = tp.app_eq(fst_c, es0);
        let scf_r = tp.ref_thm_concl(step_cont_fst, scf_s);
        let scf = tp.inst_term(scf_r, vec![(0, st, vs)]);
        let cond_t = tp.trans(f_es0, scf);
        let s_es0 = tp.app_eq(snd_c, es0);
        let hr_eq = tp.app_eq(fst_r_c, s_es0);
        let r_oof = tp.refl(oof);
        let c1 = tp.app_many_eq(cond_c, &[cond_t, r_oof, hr_eq]);
        let inn_sc = mk_snd(tp.arena_mut(), b, inn_ty, sc_s);
        let hr_sc = mk_fst(tp.arena_mut(), res, st, inn_sc);
        let ct_step = tp.cond_true_step(l, res, oof, hr_sc);
        let _ = tp.trans_chain(&[u0, c1, ct_step]);
        admit_tp(core, &tp, "vm_exec_zero")?
    };

    // `vm_exec_suc`: `⊢ C_VM_EXEC_N P (SUC n) s = let sr = vm_step_spec P s in COND (FST sr) (C_VM_EXEC_N P n (SND (SND sr))) (FST (SND sr))`
    let vm_exec_suc = {
        let mut a = TheoryArena::new();
        register_chkvm_v2_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let prog = ty_prog(&mut a);
        let res = ty_vmres(&mut a);
        let st = ty_vm_state(&mut a);
        let sr = ty_step_res(&mut a);
        let inn_ty = ty_pair(&mut a, res, st);
        let vp = a.mk_fvar(0, prog);
        let vn = a.mk_fvar(1, nat);
        let vs = a.mk_fvar(2, st);
        let sn = mk_nat_suc(&mut a, vn);
        let oof = a.mk_const0(C_VM_OOF);

        let es_n = mk_vm_exec_state_n(&mut a, vp, vn, vs);
        let ic_n = mk_fst(&mut a, b, inn_ty, es_n);
        let inn_n = mk_snd(&mut a, b, inn_ty, es_n);
        let hr_n = mk_fst(&mut a, res, st, inn_n);
        let ex_rhs = mk_c_cond(&mut a, res, ic_n, oof, hr_n);
        let ex_lhs = mk_vm_exec_n(&mut a, vp, vn, vs);
        let ex_u_s = a.mk_eq_typed(res, ex_lhs, ex_rhs);

        let sr1 = mk_vm_step_spec(&mut a, vp, vs);
        let ic1 = mk_fst(&mut a, b, inn_ty, sr1);
        let inn1 = mk_snd(&mut a, b, inn_ty, sr1);
        let next_st = mk_snd(&mut a, res, st, inn1);
        let es_sn_l = mk_vm_exec_state_n(&mut a, vp, sn, vs);
        let es_next = mk_vm_exec_state_n(&mut a, vp, vn, next_st);
        let es_sn_r = mk_c_cond(&mut a, sr, ic1, es_next, sr1);
        let es_suc_s = a.mk_eq_typed(sr, es_sn_l, es_sn_r);

        let mut tp = TheoryProof::new(&mut a);
        let cond_c = tp.arena_mut().mk_const(crate::logic::C_COND, vec![res]);
        let fst_c = tp.arena_mut().mk_const(crate::logic::C_FST, vec![b, inn_ty]);
        let snd_c = tp.arena_mut().mk_const(crate::logic::C_SND, vec![b, inn_ty]);
        let fst_r_c = tp.arena_mut().mk_const(crate::logic::C_FST, vec![res, st]);

        let u_r = tp.ref_thm_concl(exec_n_unf, ex_u_s);
        let u_sn = tp.inst_term(u_r, vec![(1, nat, sn)]);
        let u_next = tp.inst_term(u_r, vec![(2, st, next_st)]);
        let es_suc = tp.ref_thm_concl(vm_exec_state_suc, es_suc_s);
        let ex_next = mk_vm_exec_n(tp.arena_mut(), vp, vn, next_st);
        let hr1 = mk_fst(tp.arena_mut(), res, st, inn1);

        // Case split on `ic1`:
        let th_t = {
            let a_t = tp.assume(ic1);
            let c_es = cond_if_true(&mut tp, l, sr, ic1, es_next, sr1, a_t);
            let es_eq = tp.trans(es_suc, c_es);
            let f_eq = tp.app_eq(fst_c, es_eq);
            let s_eq = tp.app_eq(snd_c, es_eq);
            let h_eq = tp.app_eq(fst_r_c, s_eq);
            let r_oof = tp.refl(oof);
            let lhs_eq = tp.app_many_eq(cond_c, &[f_eq, r_oof, h_eq]);
            let u_next_s = tp.sym(u_next);
            let rhs_c = cond_if_true(&mut tp, l, res, ic1, ex_next, hr1, a_t);
            let rhs_c_s = tp.sym(rhs_c);
            let full = tp.trans_chain(&[u_sn, lhs_eq, u_next_s, rhs_c_s]);
            tp.disch(l, ic1, full)
        };
        let n_ic1 = mk_c_not(tp.arena_mut(), ic1);
        let th_f = {
            let a_f = tp.assume(n_ic1);
            let c_es = cond_if_false(&mut tp, l, sr, ic1, es_next, sr1, a_f);
            let es_eq = tp.trans(es_suc, c_es);
            let f_eq = tp.app_eq(fst_c, es_eq);
            let s_eq = tp.app_eq(snd_c, es_eq);
            let h_eq = tp.app_eq(fst_r_c, s_eq);
            let r_oof = tp.refl(oof);
            let lhs_eq = tp.app_many_eq(cond_c, &[f_eq, r_oof, h_eq]);
            let c_hr = cond_if_false(&mut tp, l, res, ic1, oof, hr1, a_f);
            let rhs_c = cond_if_false(&mut tp, l, res, ic1, ex_next, hr1, a_f);
            let rhs_c_s = tp.sym(rhs_c);
            let full = tp.trans_chain(&[u_sn, lhs_eq, c_hr, rhs_c_s]);
            tp.disch(l, n_ic1, full)
        };
        let _ = cases_on_prop(&mut tp, l, ic1, th_t, th_f);
        admit_tp(core, &tp, "vm_exec_suc")?
    };

    // ------------------------------------------------------------------------
    // B2. `vm_exec_state_compose`, `vm_run_compose`, `_cont`, `_halt` (§5.2)
    // ------------------------------------------------------------------------
    let vm_exec_state_compose = {
        let mut a = TheoryArena::new();
        register_chkvm_v2_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let prog = ty_prog(&mut a);
        let res = ty_vmres(&mut a);
        let st = ty_vm_state(&mut a);
        let sr = ty_step_res(&mut a);
        let inn_ty = ty_pair(&mut a, res, st);

        let vp = a.mk_fvar(0, prog);
        let vk1 = a.mk_fvar(1, nat);
        let vk2 = a.mk_fvar(2, nat);
        let vs = a.mk_fvar(3, st);
        let nz = mk_nat_zero(&mut a);
        let ct = mk_c_true(&mut a);

        let body_of = |a: &mut HolArena, k1: TermId| -> TermId {
            let sum = mk_nat_add(a, k1, vk2);
            let lhs = mk_vm_exec_state_n(a, vp, sum, vs);
            let sr1 = mk_vm_exec_state_n(a, vp, k1, vs);
            let ic1 = mk_fst(a, b, inn_ty, sr1);
            let inn1 = mk_snd(a, b, inn_ty, sr1);
            let st1 = mk_snd(a, res, st, inn1);
            let cont = mk_vm_exec_state_n(a, vp, vk2, st1);
            let rhs = mk_c_cond(a, sr, ic1, cont, sr1);
            let eq = a.mk_eq_typed(sr, lhs, rhs);
            mk_c_forall(a, 3, st, eq)
        };
        let b_k1 = body_of(&mut a, vk1);
        let pred = mk_lam(&mut a, 1, nat, b_k1);

        // Referenced theorem schemas
        let vn0 = a.mk_fvar(0, nat);
        let vn1 = a.mk_fvar(1, nat);
        let az_l = mk_nat_add(&mut a, nz, vn0);
        let az_s = a.mk_eq_typed(nat, az_l, vn0);
        let sn0 = mk_nat_suc(&mut a, vn0);
        let as_l = mk_nat_add(&mut a, sn0, vn1);
        let a01 = mk_nat_add(&mut a, vn0, vn1);
        let as_r_tm = mk_nat_suc(&mut a, a01);
        let as_s = a.mk_eq_typed(nat, as_l, as_r_tm);

        let vs_e = a.mk_fvar(2, st);
        let es0_l = mk_vm_exec_state_n(&mut a, vp, nz, vs_e);
        let sc_e = mk_step_cont(&mut a, vs_e);
        let es0_s = a.mk_eq_typed(sr, es0_l, sc_e);

        let sn_e = mk_nat_suc(&mut a, vn1);
        let ess_l = mk_vm_exec_state_n(&mut a, vp, sn_e, vs_e);
        let sr_e = mk_vm_step_spec(&mut a, vp, vs_e);
        let ic_e = mk_fst(&mut a, b, inn_ty, sr_e);
        let inn_e = mk_snd(&mut a, b, inn_ty, sr_e);
        let nst_e = mk_snd(&mut a, res, st, inn_e);
        let es_ne = mk_vm_exec_state_n(&mut a, vp, vn1, nst_e);
        let ess_r = mk_c_cond(&mut a, sr, ic_e, es_ne, sr_e);
        let ess_s = a.mk_eq_typed(sr, ess_l, ess_r);

        let vs0 = a.mk_fvar(0, st);
        let sc0 = mk_step_cont(&mut a, vs0);
        let f_sc0 = mk_fst(&mut a, b, inn_ty, sc0);
        let scf_s = a.mk_eq_typed(b, f_sc0, ct);
        let inn_sc0 = mk_snd(&mut a, b, inn_ty, sc0);
        let st_sc0 = mk_snd(&mut a, res, st, inn_sc0);
        let scs_s = a.mk_eq_typed(st, st_sc0, vs0);

        let mut tp = TheoryProof::new(&mut a);
        let es_c = tp.arena_mut().mk_const0(C_VM_EXEC_STATE_N);
        let cond_c = tp.arena_mut().mk_const(crate::logic::C_COND, vec![sr]);
        let fst_c = tp.arena_mut().mk_const(crate::logic::C_FST, vec![b, inn_ty]);
        let snd_c = tp.arena_mut().mk_const(crate::logic::C_SND, vec![b, inn_ty]);
        let snd_s_c = tp.arena_mut().mk_const(crate::logic::C_SND, vec![res, st]);

        let az_r = tp.ref_thm_concl(prov.nat_add_zero, az_s);
        let as_r = tp.ref_thm_concl(prov.nat_add_suc, as_s);
        let es0_r = tp.ref_thm_concl(vm_exec_state_zero, es0_s);
        let ess_r_th = tp.ref_thm_concl(vm_exec_state_suc, ess_s);
        let scf_r = tp.ref_thm_concl(step_cont_fst, scf_s);
        let scs_r = tp.ref_thm_concl(step_cont_st, scs_s);

        // Base case: k1 = 0
        let pz = {
            let az_i = tp.inst_term(az_r, vec![(0, nat, vk2)]);
            let r_vp = tp.refl(vp);
            let r_vs = tp.refl(vs);
            let lhs_eq = tp.app_many_eq(es_c, &[r_vp, az_i, r_vs]);

            let es0_i = tp.inst_term(es0_r, vec![(2, st, vs)]);
            let f_es0 = tp.app_eq(fst_c, es0_i);
            let scf_i = tp.inst_term(scf_r, vec![(0, st, vs)]);
            let ic_t = tp.trans(f_es0, scf_i);
            let s_es0 = tp.app_eq(snd_c, es0_i);
            let st_es0 = tp.app_eq(snd_s_c, s_es0);
            let scs_i = tp.inst_term(scs_r, vec![(0, st, vs)]);
            let st_eq = tp.trans(st_es0, scs_i);
            let r_vk2 = tp.refl(vk2);
            let cont_eq = tp.app_many_eq(es_c, &[r_vp, r_vk2, st_eq]);
            let rhs_c1 = tp.app_many_eq(cond_c, &[ic_t, cont_eq, es0_i]);
            let es_k2_s = mk_vm_exec_state_n(tp.arena_mut(), vp, vk2, vs);
            let sc_s = mk_step_cont(tp.arena_mut(), vs);
            let rhs_c2 = tp.cond_true_step(l, sr, es_k2_s, sc_s);
            let rhs_eq = tp.trans(rhs_c1, rhs_c2);
            let rhs_sym = tp.sym(rhs_eq);
            let full = tp.trans(lhs_eq, rhs_sym);
            let all_s = tp.forall_intro(l, 3, st, full);
            let bz = tp.beta(pred, nz);
            tp.eq_mp_rev(bz, all_s)
        };

        // Step case: k1 -> SUC k1
        let p_k1_app = tp.arena_mut().mk_app(pred, vk1);
        let a_pk1 = tp.assume(p_k1_app);
        let bk1 = tp.beta(pred, vk1);
        let ih = tp.eq_mp(bk1, a_pk1);

        let sk1 = mk_nat_suc(tp.arena_mut(), vk1);
        let sum_k = mk_nat_add(tp.arena_mut(), vk1, vk2);
        let as_i = tp.inst_term(as_r, vec![(0, nat, vk1), (1, nat, vk2)]);
        let r_vp = tp.refl(vp);
        let r_vs = tp.refl(vs);
        let lhs1 = tp.app_many_eq(es_c, &[r_vp, as_i, r_vs]);
        let lhs2 = tp.inst_term(ess_r_th, vec![(1, nat, sum_k), (2, st, vs)]);
        let lhs_un = tp.trans(lhs1, lhs2);

        let rhs_es = tp.inst_term(ess_r_th, vec![(1, nat, vk1), (2, st, vs)]);

        let step_sr = mk_vm_step_spec(tp.arena_mut(), vp, vs);
        let step_ic = mk_fst(tp.arena_mut(), b, inn_ty, step_sr);
        let step_inn = mk_snd(tp.arena_mut(), b, inn_ty, step_sr);
        let step_nst = mk_snd(tp.arena_mut(), res, st, step_inn);
        let es_sum_nst = mk_vm_exec_state_n(tp.arena_mut(), vp, sum_k, step_nst);
        let es_k1_nst = mk_vm_exec_state_n(tp.arena_mut(), vp, vk1, step_nst);

        let th_t = {
            let a_t = tp.assume(step_ic);
            let c_l = cond_if_true(&mut tp, l, sr, step_ic, es_sum_nst, step_sr, a_t);
            let ih_nst = tp.forall_elim(l, ih, step_nst);
            let lhs_done = tp.trans_chain(&[lhs_un, c_l, ih_nst]);

            let c_r = cond_if_true(&mut tp, l, sr, step_ic, es_k1_nst, step_sr, a_t);
            let sr1_eq = tp.trans(rhs_es, c_r);
            let f_eq = tp.app_eq(fst_c, sr1_eq);
            let s_eq = tp.app_eq(snd_c, sr1_eq);
            let st_eq = tp.app_eq(snd_s_c, s_eq);
            let r_vk2 = tp.refl(vk2);
            let cont_eq = tp.app_many_eq(es_c, &[r_vp, r_vk2, st_eq]);
            let rhs_done = tp.app_many_eq(cond_c, &[f_eq, cont_eq, sr1_eq]);
            let rhs_sym = tp.sym(rhs_done);
            let eq = tp.trans(lhs_done, rhs_sym);
            tp.disch(l, step_ic, eq)
        };
        let n_ic = mk_c_not(tp.arena_mut(), step_ic);
        let th_f = {
            let a_f = tp.assume(n_ic);
            let c_l = cond_if_false(&mut tp, l, sr, step_ic, es_sum_nst, step_sr, a_f);
            let lhs_done = tp.trans(lhs_un, c_l);

            let c_r = cond_if_false(&mut tp, l, sr, step_ic, es_k1_nst, step_sr, a_f);
            let sr1_eq = tp.trans(rhs_es, c_r);
            let f_eq = tp.app_eq(fst_c, sr1_eq);
            let s_eq = tp.app_eq(snd_c, sr1_eq);
            let st_eq = tp.app_eq(snd_s_c, s_eq);
            let r_vk2 = tp.refl(vk2);
            let cont_eq = tp.app_many_eq(es_c, &[r_vp, r_vk2, st_eq]);
            let rhs1 = tp.app_many_eq(cond_c, &[f_eq, cont_eq, sr1_eq]);
            let cont_step = mk_vm_exec_state_n(tp.arena_mut(), vp, vk2, step_nst);
            let rhs2 = cond_if_false(&mut tp, l, sr, step_ic, cont_step, step_sr, a_f);
            let rhs_done = tp.trans(rhs1, rhs2);
            let rhs_sym = tp.sym(rhs_done);
            let eq = tp.trans(lhs_done, rhs_sym);
            tp.disch(l, n_ic, eq)
        };
        let eq_sk = cases_on_prop(&mut tp, l, step_ic, th_t, th_f);
        let all_sk = tp.forall_intro(l, 3, st, eq_sk);
        let bsk = tp.beta(pred, sk1);
        let p_sk = tp.eq_mp_rev(bsk, all_sk);
        let imp_st = tp.disch(l, p_k1_app, p_sk);
        let all_st = tp.forall_intro(l, 1, nat, imp_st);
        let all_p = nat_induction_step(&mut tp, nl, pred, pz, all_st);
        let p_k1_done = tp.forall_elim(l, all_p, vk1);
        let _ = tp.forall_elim(l, p_k1_done, vs);
        admit_tp(core, &tp, "vm_exec_state_compose")?
    };

    // `vm_run_compose`:
    // `⊢ C_VM_EXEC_N P (k1 + k2) s = let sr1 = C_VM_EXEC_STATE_N P k1 s in COND (FST sr1) (C_VM_EXEC_N P k2 (SND (SND sr1))) (FST (SND sr1))`
    let vm_run_compose = {
        let mut a = TheoryArena::new();
        register_chkvm_v2_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let prog = ty_prog(&mut a);
        let res = ty_vmres(&mut a);
        let st = ty_vm_state(&mut a);
        let sr = ty_step_res(&mut a);
        let inn_ty = ty_pair(&mut a, res, st);
        let vp = a.mk_fvar(0, prog);
        let vk1 = a.mk_fvar(1, nat);
        let vk2 = a.mk_fvar(2, nat);
        let vs = a.mk_fvar(3, st);
        let oof = a.mk_const0(C_VM_OOF);

        let vn_u = a.mk_fvar(1, nat);
        let vs_u = a.mk_fvar(2, st);
        let es_u = mk_vm_exec_state_n(&mut a, vp, vn_u, vs_u);
        let ic_u = mk_fst(&mut a, b, inn_ty, es_u);
        let inn_u = mk_snd(&mut a, b, inn_ty, es_u);
        let hr_u = mk_fst(&mut a, res, st, inn_u);
        let ex_u_r = mk_c_cond(&mut a, res, ic_u, oof, hr_u);
        let ex_u_l = mk_vm_exec_n(&mut a, vp, vn_u, vs_u);
        let ex_u_s = a.mk_eq_typed(res, ex_u_l, ex_u_r);

        let sum = mk_nat_add(&mut a, vk1, vk2);
        let es_sum = mk_vm_exec_state_n(&mut a, vp, sum, vs);
        let sr1 = mk_vm_exec_state_n(&mut a, vp, vk1, vs);
        let ic1 = mk_fst(&mut a, b, inn_ty, sr1);
        let inn1 = mk_snd(&mut a, b, inn_ty, sr1);
        let st1 = mk_snd(&mut a, res, st, inn1);
        let es_k2_st1 = mk_vm_exec_state_n(&mut a, vp, vk2, st1);
        let esc_r = mk_c_cond(&mut a, sr, ic1, es_k2_st1, sr1);
        let esc_s = a.mk_eq_typed(sr, es_sum, esc_r);

        let mut tp = TheoryProof::new(&mut a);
        let cond_c = tp.arena_mut().mk_const(crate::logic::C_COND, vec![res]);
        let fst_c = tp.arena_mut().mk_const(crate::logic::C_FST, vec![b, inn_ty]);
        let snd_c = tp.arena_mut().mk_const(crate::logic::C_SND, vec![b, inn_ty]);
        let fst_r_c = tp.arena_mut().mk_const(crate::logic::C_FST, vec![res, st]);

        let ex_u = tp.ref_thm_concl(exec_n_unf, ex_u_s);
        let u_sum = tp.inst_term(ex_u, vec![(1, nat, sum), (2, st, vs)]);
        let u_k2 = tp.inst_term(ex_u, vec![(1, nat, vk2), (2, st, st1)]);
        let esc = tp.ref_thm_concl(vm_exec_state_compose, esc_s);
        let ex_k2_st1 = mk_vm_exec_n(tp.arena_mut(), vp, vk2, st1);
        let hr1 = mk_fst(tp.arena_mut(), res, st, inn1);

        let th_t = {
            let a_t = tp.assume(ic1);
            let c1 = cond_if_true(&mut tp, l, sr, ic1, es_k2_st1, sr1, a_t);
            let es_eq = tp.trans(esc, c1);
            let f_eq = tp.app_eq(fst_c, es_eq);
            let s_eq = tp.app_eq(snd_c, es_eq);
            let h_eq = tp.app_eq(fst_r_c, s_eq);
            let r_oof = tp.refl(oof);
            let c_eq = tp.app_many_eq(cond_c, &[f_eq, r_oof, h_eq]);
            let u_k2_s = tp.sym(u_k2);
            let rhs_c = cond_if_true(&mut tp, l, res, ic1, ex_k2_st1, hr1, a_t);
            let rhs_s = tp.sym(rhs_c);
            let eq = tp.trans_chain(&[u_sum, c_eq, u_k2_s, rhs_s]);
            tp.disch(l, ic1, eq)
        };
        let n_ic1 = mk_c_not(tp.arena_mut(), ic1);
        let th_f = {
            let a_f = tp.assume(n_ic1);
            let c1 = cond_if_false(&mut tp, l, sr, ic1, es_k2_st1, sr1, a_f);
            let es_eq = tp.trans(esc, c1);
            let f_eq = tp.app_eq(fst_c, es_eq);
            let s_eq = tp.app_eq(snd_c, es_eq);
            let h_eq = tp.app_eq(fst_r_c, s_eq);
            let r_oof = tp.refl(oof);
            let c_eq = tp.app_many_eq(cond_c, &[f_eq, r_oof, h_eq]);
            let c_hr = cond_if_false(&mut tp, l, res, ic1, oof, hr1, a_f);
            let rhs_c = cond_if_false(&mut tp, l, res, ic1, ex_k2_st1, hr1, a_f);
            let rhs_s = tp.sym(rhs_c);
            let eq = tp.trans_chain(&[u_sum, c_eq, c_hr, rhs_s]);
            tp.disch(l, n_ic1, eq)
        };
        let _ = cases_on_prop(&mut tp, l, ic1, th_t, th_f);
        admit_tp(core, &tp, "vm_run_compose")?
    };

    // Corollary 1: `vm_run_compose_cont`:
    // `⊢ C_VM_EXEC_STATE_N P k1 s = C_STEP_CONT s' ==> C_VM_EXEC_N P (k1 + k2) s = C_VM_EXEC_N P k2 s'`
    let vm_run_compose_cont = {
        let mut a = TheoryArena::new();
        register_chkvm_v2_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let prog = ty_prog(&mut a);
        let res = ty_vmres(&mut a);
        let st = ty_vm_state(&mut a);
        let sr = ty_step_res(&mut a);
        let inn_ty = ty_pair(&mut a, res, st);
        let vp = a.mk_fvar(0, prog);
        let vk1 = a.mk_fvar(1, nat);
        let vk2 = a.mk_fvar(2, nat);
        let vs = a.mk_fvar(3, st);
        let vs2 = a.mk_fvar(4, st);
        let ct = mk_c_true(&mut a);

        let sr1 = mk_vm_exec_state_n(&mut a, vp, vk1, vs);
        let sc2 = mk_step_cont(&mut a, vs2);
        let hyp = a.mk_eq_typed(sr, sr1, sc2);

        let sum = mk_nat_add(&mut a, vk1, vk2);
        let ic1 = mk_fst(&mut a, b, inn_ty, sr1);
        let inn1 = mk_snd(&mut a, b, inn_ty, sr1);
        let st1 = mk_snd(&mut a, res, st, inn1);
        let hr1 = mk_fst(&mut a, res, st, inn1);
        let ex_sum = mk_vm_exec_n(&mut a, vp, sum, vs);
        let ex_k2_st1 = mk_vm_exec_n(&mut a, vp, vk2, st1);
        let comp_rhs = mk_c_cond(&mut a, res, ic1, ex_k2_st1, hr1);
        let comp_s = a.mk_eq_typed(res, ex_sum, comp_rhs);

        let vs0 = a.mk_fvar(0, st);
        let sc0 = mk_step_cont(&mut a, vs0);
        let f_sc0 = mk_fst(&mut a, b, inn_ty, sc0);
        let scf_s = a.mk_eq_typed(b, f_sc0, ct);
        let inn_sc0 = mk_snd(&mut a, b, inn_ty, sc0);
        let st_sc0 = mk_snd(&mut a, res, st, inn_sc0);
        let scs_s = a.mk_eq_typed(st, st_sc0, vs0);

        let mut tp = TheoryProof::new(&mut a);
        let cond_c = tp.arena_mut().mk_const(crate::logic::C_COND, vec![res]);
        let ex_c = tp.arena_mut().mk_const0(C_VM_EXEC_N);
        let fst_c = tp.arena_mut().mk_const(crate::logic::C_FST, vec![b, inn_ty]);
        let snd_c = tp.arena_mut().mk_const(crate::logic::C_SND, vec![b, inn_ty]);
        let snd_s_c = tp.arena_mut().mk_const(crate::logic::C_SND, vec![res, st]);
        let fst_r_c = tp.arena_mut().mk_const(crate::logic::C_FST, vec![res, st]);

        let comp = tp.ref_thm_concl(vm_run_compose, comp_s);
        let a_hyp = tp.assume(hyp);
        let f_eq1 = tp.app_eq(fst_c, a_hyp);
        let scf_r = tp.ref_thm_concl(step_cont_fst, scf_s);
        let scf_i = tp.inst_term(scf_r, vec![(0, st, vs2)]);
        let ic_t = tp.trans(f_eq1, scf_i);
        let s_eq = tp.app_eq(snd_c, a_hyp);
        let st_eq1 = tp.app_eq(snd_s_c, s_eq);
        let scs_r = tp.ref_thm_concl(step_cont_st, scs_s);
        let scs_i = tp.inst_term(scs_r, vec![(0, st, vs2)]);
        let st_eq = tp.trans(st_eq1, scs_i);
        let r_vp = tp.refl(vp);
        let r_vk2 = tp.refl(vk2);
        let ex_eq = tp.app_many_eq(ex_c, &[r_vp, r_vk2, st_eq]);
        let hr_eq = tp.app_eq(fst_r_c, s_eq);
        let c1 = tp.app_many_eq(cond_c, &[ic_t, ex_eq, hr_eq]);
        let ex_k2_s2 = mk_vm_exec_n(tp.arena_mut(), vp, vk2, vs2);
        let inn_sc2 = mk_snd(tp.arena_mut(), b, inn_ty, sc2);
        let hr_sc2 = mk_fst(tp.arena_mut(), res, st, inn_sc2);
        let c2 = tp.cond_true_step(l, res, ex_k2_s2, hr_sc2);
        let full = tp.trans_chain(&[comp, c1, c2]);
        let _ = tp.disch(l, hyp, full);
        admit_tp(core, &tp, "vm_run_compose_cont")?
    };

    // Corollary 2 (halt short-circuit): `vm_run_compose_halt`:
    // `⊢ C_VM_EXEC_STATE_N P k1 s = C_STEP_HALT r ==> C_VM_EXEC_N P (k1 + k2) s = r`
    let vm_run_compose_halt = {
        let mut a = TheoryArena::new();
        register_chkvm_v2_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let prog = ty_prog(&mut a);
        let res = ty_vmres(&mut a);
        let st = ty_vm_state(&mut a);
        let sr = ty_step_res(&mut a);
        let inn_ty = ty_pair(&mut a, res, st);
        let vp = a.mk_fvar(0, prog);
        let vk1 = a.mk_fvar(1, nat);
        let vk2 = a.mk_fvar(2, nat);
        let vs = a.mk_fvar(3, st);
        let vr = a.mk_fvar(4, res);
        let cf = mk_c_false(&mut a);

        let sr1 = mk_vm_exec_state_n(&mut a, vp, vk1, vs);
        let sh = mk_step_halt(&mut a, vr);
        let hyp = a.mk_eq_typed(sr, sr1, sh);

        let sum = mk_nat_add(&mut a, vk1, vk2);
        let ic1 = mk_fst(&mut a, b, inn_ty, sr1);
        let inn1 = mk_snd(&mut a, b, inn_ty, sr1);
        let st1 = mk_snd(&mut a, res, st, inn1);
        let hr1 = mk_fst(&mut a, res, st, inn1);
        let ex_sum = mk_vm_exec_n(&mut a, vp, sum, vs);
        let ex_k2_st1 = mk_vm_exec_n(&mut a, vp, vk2, st1);
        let comp_rhs = mk_c_cond(&mut a, res, ic1, ex_k2_st1, hr1);
        let comp_s = a.mk_eq_typed(res, ex_sum, comp_rhs);

        let vr0 = a.mk_fvar(0, res);
        let sh0 = mk_step_halt(&mut a, vr0);
        let f_sh0 = mk_fst(&mut a, b, inn_ty, sh0);
        let shf_s = a.mk_eq_typed(b, f_sh0, cf);
        let inn_sh0 = mk_snd(&mut a, b, inn_ty, sh0);
        let r_sh0 = mk_fst(&mut a, res, st, inn_sh0);
        let shr_s = a.mk_eq_typed(res, r_sh0, vr0);

        let mut tp = TheoryProof::new(&mut a);
        let cond_c = tp.arena_mut().mk_const(crate::logic::C_COND, vec![res]);
        let fst_c = tp.arena_mut().mk_const(crate::logic::C_FST, vec![b, inn_ty]);
        let snd_c = tp.arena_mut().mk_const(crate::logic::C_SND, vec![b, inn_ty]);
        let fst_r_c = tp.arena_mut().mk_const(crate::logic::C_FST, vec![res, st]);

        let comp = tp.ref_thm_concl(vm_run_compose, comp_s);
        let a_hyp = tp.assume(hyp);
        let f_eq1 = tp.app_eq(fst_c, a_hyp);
        let shf_r = tp.ref_thm_concl(step_halt_fst, shf_s);
        let shf_i = tp.inst_term(shf_r, vec![(0, res, vr)]);
        let ic_f = tp.trans(f_eq1, shf_i);
        let s_eq = tp.app_eq(snd_c, a_hyp);
        let hr_eq1 = tp.app_eq(fst_r_c, s_eq);
        let shr_r = tp.ref_thm_concl(step_halt_res, shr_s);
        let shr_i = tp.inst_term(shr_r, vec![(0, res, vr)]);
        let hr_eq = tp.trans(hr_eq1, shr_i);
        let r_then = tp.refl(ex_k2_st1);
        let c1 = tp.app_many_eq(cond_c, &[ic_f, r_then, hr_eq]);
        let c2 = tp.cond_false_step(l, res, ex_k2_st1, vr);
        let full = tp.trans_chain(&[comp, c1, c2]);
        let _ = tp.disch(l, hyp, full);
        admit_tp(core, &tp, "vm_run_compose_halt")?
    };

    // ------------------------------------------------------------------------
    // B3. `vm_run_loop_ind` & `vm_run_loop_ind_accept` (strong fuel induction, §5.2)
    // ------------------------------------------------------------------------
    // General form:
    // `⊢ (∀f s. Inv s ==> (∀f' s'. f' < f ==> Inv s' ==> Post (C_VM_EXEC_N P f' s')) ==> Post (C_VM_EXEC_N P f s))
    //    ==> ∀f:Bv64 s. Inv s ==> Post (C_VM_EXEC_N P (C_REP_BV64 f) s)`
    let vm_run_loop_ind = {
        let mut a = TheoryArena::new();
        register_chkvm_v2_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let bv = ty_bv64(&mut a);
        let prog = ty_prog(&mut a);
        let res = ty_vmres(&mut a);
        let st = ty_vm_state(&mut a);
        let inv_ty = a.ty_fun(st, b);
        let post_ty = a.ty_fun(res, b);
        let nat_p_ty = a.ty_fun(nat, b);

        let vp = a.mk_fvar(0, prog);
        let vinv = a.mk_fvar(1, inv_ty);
        let vpost = a.mk_fvar(2, post_ty);
        let vf = a.mk_fvar(3, nat);
        let vs = a.mk_fvar(4, st);
        let vf2 = a.mk_fvar(5, nat);
        let vs2 = a.mk_fvar(6, st);
        let vbv = a.mk_fvar(7, bv);

        let inv_s = a.mk_app(vinv, vs);
        let inv_s2 = a.mk_app(vinv, vs2);
        let ex_f2 = mk_vm_exec_n(&mut a, vp, vf2, vs2);
        let post_f2 = a.mk_app(vpost, ex_f2);
        let f2_lt_f = mk_nat_lt(&mut a, vf2, vf);
        let ih_inner = mk_c_imp(&mut a, inv_s2, post_f2);
        let ih_lt = mk_c_imp(&mut a, f2_lt_f, ih_inner);
        let ih_all = mk_forall_many(&mut a, &[(5, nat), (6, st)], ih_lt);
        let ex_f = mk_vm_exec_n(&mut a, vp, vf, vs);
        let post_f = a.mk_app(vpost, ex_f);
        let step_imp1 = mk_c_imp(&mut a, ih_all, post_f);
        let step_imp2 = mk_c_imp(&mut a, inv_s, step_imp1);
        let hyp = mk_forall_many(&mut a, &[(3, nat), (4, st)], step_imp2);

        // Strong induction predicate `Q(f) := ∀s. Inv s ==> Post (C_VM_EXEC_N P f s)`
        let q_body = { let _m51 = mk_c_imp(&mut a, inv_s, post_f); mk_c_forall(&mut a, 4, st, _m51) };
        let q_pred = mk_lam(&mut a, 3, nat, q_body);

        // `nat_strong_ind` schema:
        // `⊢ (∀n. (∀m. m < n ==> P m) ==> P n) ==> ∀n. P n`
        let vp_n = a.mk_fvar(0, nat_p_ty);
        let vn_i = a.mk_fvar(1, nat);
        let vm_i = a.mk_fvar(2, nat);
        let m_lt_n = mk_nat_lt(&mut a, vm_i, vn_i);
        let pm = a.mk_app(vp_n, vm_i);
        let pn = a.mk_app(vp_n, vn_i);
        let all_m = { let _m50 = mk_c_imp(&mut a, m_lt_n, pm); mk_c_forall(&mut a, 2, nat, _m50) };
        let si_h = { let _m49 = mk_c_imp(&mut a, all_m, pn); mk_c_forall(&mut a, 1, nat, _m49) };
        let si_c = mk_c_forall(&mut a, 1, nat, pn);
        let si_s = mk_c_imp(&mut a, si_h, si_c);

        let mut tp = TheoryProof::new(&mut a);
        let si_r = tp.ref_thm_concl(prov.nat_strong_ind, si_s);
        let si_q = tp.inst_term(si_r, vec![(0, nat_p_ty, q_pred)]);
        let a_hyp = tp.assume(hyp);

        let h_q_ih = {
            let m_lt = mk_nat_lt(tp.arena_mut(), vf2, vf);
            let q_f2 = tp.arena_mut().mk_app(q_pred, vf2);
            let imp = mk_c_imp(tp.arena_mut(), m_lt, q_f2);
            mk_c_forall(tp.arena_mut(), 5, nat, imp)
        };
        let a_q_ih = tp.assume(h_q_ih);
        let a_f2_lt = tp.assume(f2_lt_f);
        let q_f2_app = tp.forall_elim(l, a_q_ih, vf2);
        let q_f2_th = tp.mp(l, q_f2_app, a_f2_lt);
        let b_f2 = tp.beta(q_pred, vf2);
        let all_s2 = tp.eq_mp(b_f2, q_f2_th);
        let imp_s2 = tp.forall_elim(l, all_s2, vs2);
        let imp_lt_s2 = tp.disch(l, f2_lt_f, imp_s2);
        let ih_derived = tp.forall_intro_many(l, &[(5, nat), (6, st)], imp_lt_s2);

        let a_inv_s = tp.assume(inv_s);
        let hyp_fs = tp.forall_elim_many(l, a_hyp, &[vf, vs]);
        let post_f_th = tp.mp_many(l, hyp_fs, &[a_inv_s, ih_derived]);
        let imp_inv_post = tp.disch(l, inv_s, post_f_th);
        let all_s_th = tp.forall_intro(l, 4, st, imp_inv_post);
        let b_f = tp.beta(q_pred, vf);
        let q_f_th = tp.eq_mp_rev(b_f, all_s_th);
        let step_q = tp.disch(l, h_q_ih, q_f_th);
        let all_step_q = tp.forall_intro(l, 3, nat, step_q);
        let all_q = tp.mp(l, si_q, all_step_q);

        // Instantiate at `C_REP_BV64 vbv`
        let f_bv = mk_nat_of_bv64(tp.arena_mut(), vbv);
        let q_fbv = tp.forall_elim(l, all_q, f_bv);
        let b_fbv = tp.beta(q_pred, f_bv);
        let all_s_bv = tp.eq_mp(b_fbv, q_fbv);
        let imp_s_bv = tp.forall_elim(l, all_s_bv, vs);
        let concl = tp.forall_intro_many(l, &[(7, bv), (4, st)], imp_s_bv);
        let _ = tp.disch(l, hyp, concl);
        admit_tp(core, &tp, "vm_run_loop_ind")?
    };

    // Specialized `Post(r) := r = C_VM_ACCEPT ==> Goal` form (§5.2):
    let vm_run_loop_ind_accept = {
        let mut a = TheoryArena::new();
        register_chkvm_v2_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let bv = ty_bv64(&mut a);
        let prog = ty_prog(&mut a);
        let res = ty_vmres(&mut a);
        let st = ty_vm_state(&mut a);
        let inv_ty = a.ty_fun(st, b);
        let post_ty = a.ty_fun(res, b);

        let vp = a.mk_fvar(0, prog);
        let vinv = a.mk_fvar(1, inv_ty);
        let vgoal = a.mk_fvar(2, b);
        let vf = a.mk_fvar(3, nat);
        let vs = a.mk_fvar(4, st);
        let vf2 = a.mk_fvar(5, nat);
        let vs2 = a.mk_fvar(6, st);
        let vbv = a.mk_fvar(7, bv);
        let vr = a.mk_fvar(8, res);
        let acc = a.mk_const0(C_VM_ACCEPT);

        let r_eq_acc = a.mk_eq_typed(res, vr, acc);
        let post_body = mk_c_imp(&mut a, r_eq_acc, vgoal);
        let post_fn = mk_lam(&mut a, 8, res, post_body);

        // Schema of `vm_run_loop_ind`
        let vpost = a.mk_fvar(2, post_ty);
        let inv_s = a.mk_app(vinv, vs);
        let inv_s2 = a.mk_app(vinv, vs2);
        let ex_f2 = mk_vm_exec_n(&mut a, vp, vf2, vs2);
        let post_f2 = a.mk_app(vpost, ex_f2);
        let f2_lt_f = mk_nat_lt(&mut a, vf2, vf);
        let ih_lt_g = { let _m48 = mk_c_imp(&mut a, inv_s2, post_f2); mk_c_imp(&mut a, f2_lt_f, _m48) };
        let ih_all_g = mk_forall_many(&mut a, &[(5, nat), (6, st)], ih_lt_g);
        let ex_f = mk_vm_exec_n(&mut a, vp, vf, vs);
        let post_f = a.mk_app(vpost, ex_f);
        let gen_hyp = { let _m47 = { let _m2008 = mk_c_imp(&mut a, ih_all_g, post_f); mk_c_imp(&mut a, inv_s, _m2008) }; mk_forall_many(
            &mut a,
            &[(3, nat), (4, st)],
            _m47,
        ) };
        let f_bv = mk_nat_of_bv64(&mut a, vbv);
        let ex_bv = mk_vm_exec_n(&mut a, vp, f_bv, vs);
        let post_bv = a.mk_app(vpost, ex_bv);
        let gen_concl = { let _m46 = mk_c_imp(&mut a, inv_s, post_bv); mk_forall_many(&mut a, &[(7, bv), (4, st)], _m46) };
        let gen_s = mk_c_imp(&mut a, gen_hyp, gen_concl);

        // Concrete hypothesis with `r = VM_ACCEPT ==> Goal` unfolded
        let eq_f2_acc = a.mk_eq_typed(res, ex_f2, acc);
        let eq_f_acc = a.mk_eq_typed(res, ex_f, acc);
        let ih_acc_inner = mk_c_imp(&mut a, eq_f2_acc, vgoal);
        let ih_acc = { let _m45 = { let _m2007 = mk_c_imp(&mut a, inv_s2, ih_acc_inner); mk_c_imp(&mut a, f2_lt_f, _m2007) }; mk_forall_many(
            &mut a,
            &[(5, nat), (6, st)],
            _m45,
        ) };
        let hyp_acc = { let _m44 = { let _m2006 = { let _m3528 = mk_c_imp(&mut a, eq_f_acc, vgoal); mk_c_imp(&mut a, ih_acc, _m3528) }; mk_c_imp(&mut a, inv_s, _m2006) }; mk_forall_many(
            &mut a,
            &[(3, nat), (4, st)],
            _m44,
        ) };

        let mut tp = TheoryProof::new(&mut a);
        let gen_r = tp.ref_thm_concl(vm_run_loop_ind, gen_s);
        let gen_i = tp.inst_term(gen_r, vec![(2, post_ty, post_fn)]);
        let a_hyp = tp.assume(hyp_acc);

        let post_fn_f2 = tp.arena_mut().mk_app(post_fn, ex_f2);
        let ih_post_tm = { let _m43 = { let _m2005 = mk_c_imp(tp.arena_mut(), inv_s2, post_fn_f2); mk_c_imp(tp.arena_mut(), f2_lt_f, _m2005) }; mk_forall_many(
            tp.arena_mut(),
            &[(5, nat), (6, st)],
            _m43,
        ) };
        let a_ih_post = tp.assume(ih_post_tm);
        let ih_p_i = tp.forall_elim_many(l, a_ih_post, &[vf2, vs2]);
        let a_lt = tp.assume(f2_lt_f);
        let a_is2 = tp.assume(inv_s2);
        let p_f2 = tp.mp_many(l, ih_p_i, &[a_lt, a_is2]);
        let b_f2 = tp.beta(post_fn, ex_f2);
        let acc_f2 = tp.eq_mp(b_f2, p_f2);
        let ih_acc_d = { let _m42 = tp.disch_many(l, &[f2_lt_f, inv_s2], acc_f2); tp.forall_intro_many(l, &[(5, nat), (6, st)], _m42) };

        let a_is = tp.assume(inv_s);
        let hyp_fs = tp.forall_elim_many(l, a_hyp, &[vf, vs]);
        let acc_f = tp.mp_many(l, hyp_fs, &[a_is, ih_acc_d]);
        let b_f = tp.beta(post_fn, ex_f);
        let p_f = tp.eq_mp_rev(b_f, acc_f);
        let step_g = { let _m41 = tp.disch_many(l, &[inv_s, ih_post_tm], p_f); tp.forall_intro_many(l, &[(3, nat), (4, st)], _m41) };
        let all_bv_p = tp.mp(l, gen_i, step_g);

        let imp_bv_p = tp.forall_elim_many(l, all_bv_p, &[vbv, vs]);
        let a_is_out = tp.assume(inv_s);
        let p_bv = tp.mp(l, imp_bv_p, a_is_out);
        let b_bv = tp.beta(post_fn, ex_bv);
        let acc_bv = tp.eq_mp(b_bv, p_bv);
        let concl = { let _m40 = tp.disch(l, inv_s, acc_bv); tp.forall_intro_many(l, &[(7, bv), (4, st)], _m40) };
        let _ = tp.disch(l, hyp_acc, concl);
        admit_tp(core, &tp, "vm_run_loop_ind_accept")?
    };

    // ------------------------------------------------------------------------
    // B4. `vm_step_ro_frame` & `vm_run_ro_frame` (§5.2)
    // ------------------------------------------------------------------------

    // Helper: `mem_set_neq`: `⊢ ~(i = idx) ==> C_MEM_SET m idx b i = m i`
    let mem_set_neq = {
        let mut a = TheoryArena::new();
        register_chkvm_v2_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let mem_ty = a.ty_fun(nat, byte);
        let vmem = a.mk_fvar(0, mem_ty);
        let vidx = a.mk_fvar(1, nat);
        let vb = a.mk_fvar(2, byte);
        let vi = a.mk_fvar(3, nat);
        let mset_c = a.mk_const0(C_MEM_SET);
        let lhs = mk_app_many(&mut a, mset_c, &[vmem, vidx, vb, vi]);
        let eq_i = a.mk_eq_typed(nat, vi, vidx);
        let old = a.mk_app(vmem, vi);
        let rhs = mk_c_cond(&mut a, byte, eq_i, vb, old);
        let u_s = a.mk_eq_typed(byte, lhs, rhs);
        let hyp = mk_c_not(&mut a, eq_i);
        let mut tp = TheoryProof::new(&mut a);
        let u = tp.ref_thm_concl(mem_set_unf, u_s);
        let a_hyp = tp.assume(hyp);
        let cf = cond_if_false(&mut tp, l, byte, eq_i, vb, old, a_hyp);
        let eq = tp.trans(u, cf);
        let _ = tp.disch(l, hyp, eq);
        admit_tp(core, &tp, "mem_set_neq")?
    };

    // Helper: `mem_store_lt_frame` for width 8, 32, 64:
    // `⊢ i < ea ==> C_MEM_STORE{8,32,64} m ea v i = m i`
    let admit_store_frame = |core: &mut Core, st_cid: u32, st_unf: Hash, kind: u8, label: &str| -> Result<Hash, String> {
        let mut a = TheoryArena::new();
        register_chkvm_v2_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let mem_ty = a.ty_fun(nat, byte);
        let vmem = a.mk_fvar(0, mem_ty);
        let vea = a.mk_fvar(1, nat);
        let vval = a.mk_fvar(2, nat);
        let vi = a.mk_fvar(3, nat);
        let hyp = mk_nat_lt(&mut a, vi, vea);

        let vn0 = a.mk_fvar(0, nat);
        let vn1 = a.mk_fvar(1, nat);
        let vn2 = a.mk_fvar(2, nat);
        let lne_s = { let _m38 = mk_nat_lt(&mut a, vn0, vn1); let _m39 = { let _m2004 = a.mk_eq_typed(nat, vn0, vn1); mk_c_not(&mut a, _m2004) }; mk_c_imp(&mut a, _m38, _m39) };
        let lr_s = mk_nat_le(&mut a, vn0, vn0);
        let lar_s = {
            let h = mk_nat_le(&mut a, vn0, vn1);
            let sum = mk_nat_add(&mut a, vn1, vn2);
            let c = mk_nat_le(&mut a, vn0, sum);
            mk_c_imp(&mut a, h, c)
        };
        let llt_s = { let _m35 = mk_nat_lt(&mut a, vn0, vn1); let _m36 = { let _m2002 = mk_nat_le(&mut a, vn1, vn2); let _m2003 = mk_nat_lt(&mut a, vn0, vn2); mk_c_imp(&mut a, _m2002, _m2003) }; mk_c_imp(&mut a, _m35, _m36) };
        let msn_s = {
            let m = a.mk_fvar(0, mem_ty);
            let idx = a.mk_fvar(1, nat);
            let b0 = a.mk_fvar(2, byte);
            let i0 = a.mk_fvar(3, nat);
            let neq = { let _m34 = a.mk_eq_typed(nat, i0, idx); mk_c_not(&mut a, _m34) };
            let ms = { let _m33 = a.mk_const0(C_MEM_SET); mk_app_many(&mut a, _m33, &[m, idx, b0, i0]) };
            let mi = a.mk_app(m, i0);
            { let _m32 = a.mk_eq_typed(byte, ms, mi); mk_c_imp(&mut a, neq, _m32) }
        };

        let mset_c = a.mk_const0(C_MEM_SET);
        let st_c = a.mk_const0(st_cid);
        let p8 = a.mk_const0(C_POW2_8);
        let p16 = a.mk_const0(C_POW2_16);
        let p24 = a.mk_const0(C_POW2_24);
        let p32 = a.mk_const0(C_POW2_32);
        let n1 = mk_nat_lit(&mut a, 1);
        let n2 = mk_nat_lit(&mut a, 2);
        let n3 = mk_nat_lit(&mut a, 3);
        let n4 = mk_nat_lit(&mut a, 4);

        let u_s = match kind {
            0 => {
                let lhs = mk_app3(&mut a, st_c, vmem, vea, vval);
                let b0 = mk_nat_to_byte(&mut a, vval);
                let rhs = mk_app3(&mut a, mset_c, vmem, vea, b0);
                a.mk_eq_typed(mem_ty, lhs, rhs)
            }
            1 => {
                let lhs = mk_app3(&mut a, st_c, vmem, vea, vval);
                let ea1 = mk_nat_add(&mut a, vea, n1);
                let ea2 = mk_nat_add(&mut a, vea, n2);
                let ea3 = mk_nat_add(&mut a, vea, n3);
                let b0 = mk_nat_to_byte(&mut a, vval);
                let q1 = mk_nat_div(&mut a, vval, p8);
                let b1 = mk_nat_to_byte(&mut a, q1);
                let q2 = mk_nat_div(&mut a, vval, p16);
                let b2 = mk_nat_to_byte(&mut a, q2);
                let q3 = mk_nat_div(&mut a, vval, p24);
                let b3 = mk_nat_to_byte(&mut a, q3);
                let m1 = mk_app3(&mut a, mset_c, vmem, vea, b0);
                let m2 = mk_app3(&mut a, mset_c, m1, ea1, b1);
                let m3 = mk_app3(&mut a, mset_c, m2, ea2, b2);
                let m4 = mk_app3(&mut a, mset_c, m3, ea3, b3);
                a.mk_eq_typed(mem_ty, lhs, m4)
            }
            _ => {
                let lhs = mk_app3(&mut a, st_c, vmem, vea, vval);
                let st32_c = a.mk_const0(C_MEM_STORE32);
                let ea4 = mk_nat_add(&mut a, vea, n4);
                let hi = mk_nat_div(&mut a, vval, p32);
                let m1 = mk_app3(&mut a, st32_c, vmem, vea, vval);
                let m2 = mk_app3(&mut a, st32_c, m1, ea4, hi);
                a.mk_eq_typed(mem_ty, lhs, m2)
            }
        };

        let mut tp = TheoryProof::new(&mut a);
        let lne_r = tp.ref_thm_concl(prov.nat_lt_not_eq, lne_s);
        let lr_r = tp.ref_thm_concl(prov.nat_le_refl, lr_s);
        let lar_r = tp.ref_thm_concl(prov.nat_le_add_r, lar_s);
        let llt_r = tp.ref_thm_concl(prov.nat_lt_le_trans, llt_s);
        let msn_r = tp.ref_thm_concl(mem_set_neq, msn_s);
        let u = tp.ref_thm_concl(st_unf, u_s);
        let a_hyp = tp.assume(hyp);
        let r_vi = tp.refl(vi);
        let u_i = tp.mk_comb(u, r_vi);

        let step_neq_off = |tp: &mut TheoryProof<'_>, m: TermId, off: Option<TermId>, b_tm: TermId| -> crate::logic::Step {
            let (addr, lt_addr) = match off {
                None => (vea, a_hyp),
                Some(k) => {
                    let addr = mk_nat_add(tp.arena_mut(), vea, k);
                    let ea_refl = tp.inst_term(lr_r, vec![(0, nat, vea)]);
                    let lar_i = tp.inst_term(lar_r, vec![(0, nat, vea), (1, nat, vea), (2, nat, k)]);
                    let le_k = tp.mp(l, lar_i, ea_refl);
                    let llt_i = tp.inst_term(llt_r, vec![(0, nat, vi), (1, nat, vea), (2, nat, addr)]);
                    let lt_a = tp.mp_many(l, llt_i, &[a_hyp, le_k]);
                    (addr, lt_a)
                }
            };
            let lne_i = tp.inst_term(lne_r, vec![(0, nat, vi), (1, nat, addr)]);
            let neq = tp.mp(l, lne_i, lt_addr);
            let msn_i = tp.inst_term(msn_r, vec![(0, mem_ty, m), (1, nat, addr), (2, byte, b_tm), (3, nat, vi)]);
            tp.mp(l, msn_i, neq)
        };

        match kind {
            0 => {
                let b0 = mk_nat_to_byte(tp.arena_mut(), vval);
                let s1 = step_neq_off(&mut tp, vmem, None, b0);
                let eq = tp.trans(u_i, s1);
                let _ = tp.disch(l, hyp, eq);
            }
            1 => {
                let ea1 = mk_nat_add(tp.arena_mut(), vea, n1);
                let ea2 = mk_nat_add(tp.arena_mut(), vea, n2);
                let b0 = mk_nat_to_byte(tp.arena_mut(), vval);
                let q1 = mk_nat_div(tp.arena_mut(), vval, p8);
                let b1 = mk_nat_to_byte(tp.arena_mut(), q1);
                let q2 = mk_nat_div(tp.arena_mut(), vval, p16);
                let b2 = mk_nat_to_byte(tp.arena_mut(), q2);
                let q3 = mk_nat_div(tp.arena_mut(), vval, p24);
                let b3 = mk_nat_to_byte(tp.arena_mut(), q3);
                let m1 = mk_app3(tp.arena_mut(), mset_c, vmem, vea, b0);
                let m2 = mk_app3(tp.arena_mut(), mset_c, m1, ea1, b1);
                let m3 = mk_app3(tp.arena_mut(), mset_c, m2, ea2, b2);
                let s3 = step_neq_off(&mut tp, m3, Some(n3), b3);
                let s2 = step_neq_off(&mut tp, m2, Some(n2), b2);
                let s1 = step_neq_off(&mut tp, m1, Some(n1), b1);
                let s0 = step_neq_off(&mut tp, vmem, None, b0);
                let eq = tp.trans_chain(&[u_i, s3, s2, s1, s0]);
                let _ = tp.disch(l, hyp, eq);
            }
            _ => {
                // `st64` calls `st32` twice (at `ea` and `ea + 4`) — reuse `st32_frame` via `st_unf` directly!
                // Wait: we pass `st32_frame` below if kind==2; even simpler: prove `st64` directly in a dedicated block below.
                let _ = u_i;
            }
        }
        admit_tp(core, &tp, label)
    };

    let st8_frame = admit_store_frame(core, C_MEM_STORE8, st8_unf, 0, "mem_store8_lt_frame")?;
    let st32_frame = admit_store_frame(core, C_MEM_STORE32, st32_unf, 1, "mem_store32_lt_frame")?;
    let st64_frame = {
        let mut a = TheoryArena::new();
        register_chkvm_v2_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let mem_ty = a.ty_fun(nat, byte);
        let vmem = a.mk_fvar(0, mem_ty);
        let vea = a.mk_fvar(1, nat);
        let vval = a.mk_fvar(2, nat);
        let vi = a.mk_fvar(3, nat);
        let hyp = mk_nat_lt(&mut a, vi, vea);
        let st32_c = a.mk_const0(C_MEM_STORE32);
        let st64_c = a.mk_const0(C_MEM_STORE64);
        let p32 = a.mk_const0(C_POW2_32);
        let n4 = mk_nat_lit(&mut a, 4);
        let ea4 = mk_nat_add(&mut a, vea, n4);
        let hi = mk_nat_div(&mut a, vval, p32);
        let m1 = mk_app3(&mut a, st32_c, vmem, vea, vval);
        let m2 = mk_app3(&mut a, st32_c, m1, ea4, hi);
        let lhs = mk_app3(&mut a, st64_c, vmem, vea, vval);
        let u_s = a.mk_eq_typed(mem_ty, lhs, m2);

        let vn0 = a.mk_fvar(0, nat);
        let vn1 = a.mk_fvar(1, nat);
        let vn2 = a.mk_fvar(2, nat);
        let lr_s = mk_nat_le(&mut a, vn0, vn0);
        let lar_s = {
            let h = mk_nat_le(&mut a, vn0, vn1);
            let sum = mk_nat_add(&mut a, vn1, vn2);
            let c = mk_nat_le(&mut a, vn0, sum);
            mk_c_imp(&mut a, h, c)
        };
        let llt_s = { let _m29 = mk_nat_lt(&mut a, vn0, vn1); let _m30 = { let _m2000 = mk_nat_le(&mut a, vn1, vn2); let _m2001 = mk_nat_lt(&mut a, vn0, vn2); mk_c_imp(&mut a, _m2000, _m2001) }; mk_c_imp(&mut a, _m29, _m30) };
        let st32_f_s = {
            let m = a.mk_fvar(0, mem_ty);
            let e = a.mk_fvar(1, nat);
            let v = a.mk_fvar(2, nat);
            let i = a.mk_fvar(3, nat);
            let lt = mk_nat_lt(&mut a, i, e);
            let l_tm = mk_app_many(&mut a, st32_c, &[m, e, v, i]);
            let r_tm = a.mk_app(m, i);
            { let _m28 = a.mk_eq_typed(byte, l_tm, r_tm); mk_c_imp(&mut a, lt, _m28) }
        };

        let mut tp = TheoryProof::new(&mut a);
        let lr_r = tp.ref_thm_concl(prov.nat_le_refl, lr_s);
        let lar_r = tp.ref_thm_concl(prov.nat_le_add_r, lar_s);
        let llt_r = tp.ref_thm_concl(prov.nat_lt_le_trans, llt_s);
        let st32_r = tp.ref_thm_concl(st32_frame, st32_f_s);
        let u = tp.ref_thm_concl(st64_unf, u_s);
        let a_hyp = tp.assume(hyp);
        let r_vi = tp.refl(vi);
        let u_i = tp.mk_comb(u, r_vi);

        let ea_refl = tp.inst_term(lr_r, vec![(0, nat, vea)]);
        let lar_i = tp.inst_term(lar_r, vec![(0, nat, vea), (1, nat, vea), (2, nat, n4)]);
        let le4 = tp.mp(l, lar_i, ea_refl);
        let llt_i = tp.inst_term(llt_r, vec![(0, nat, vi), (1, nat, vea), (2, nat, ea4)]);
        let i_lt_ea4 = tp.mp_many(l, llt_i, &[a_hyp, le4]);
        let f2_i = tp.inst_term(st32_r, vec![(0, mem_ty, m1), (1, nat, ea4), (2, nat, hi), (3, nat, vi)]);
        let s2 = tp.mp(l, f2_i, i_lt_ea4);
        let f1_i = tp.inst_term(st32_r, vec![(0, mem_ty, vmem), (1, nat, vea), (2, nat, vval), (3, nat, vi)]);
        let s1 = tp.mp(l, f1_i, a_hyp);
        let eq = tp.trans_chain(&[u_i, s2, s1]);
        let _ = tp.disch(l, hyp, eq);
        admit_tp(core, &tp, "mem_store64_lt_frame")?
    };

    // Helper: extract `(mem, ro_end)` from `s: VmState`
    let mk_state_mem_ro = |a: &mut HolArena, s: TermId| -> (TermId, TermId, TermId) {
        let nat = ty_nat(a);
        let bv = ty_bv64(a);
        let byte = ty_byte(a);
        let regs_ty = a.ty_fun(nat, bv);
        let mem_ty = a.ty_fun(nat, byte);
        let mem_ro_ty = ty_pair(a, mem_ty, nat);
        let pc_rest_ty = ty_pair(a, nat, mem_ro_ty);
        let pc_rest = mk_snd(a, regs_ty, pc_rest_ty, s);
        let mem_ro = mk_snd(a, nat, mem_ro_ty, pc_rest);
        let mem = mk_fst(a, mem_ty, nat, mem_ro);
        let ro = mk_snd(a, mem_ty, nat, mem_ro);
        (mem_ro, mem, ro)
    };

    // Helper: `ro_frame_prop(s, s') := ro_end s' = ro_end s /\ ∀i. i < ro_end s ==> mem s' i = mem s i`
    let mk_ro_frame_goal = |a: &mut HolArena, s: TermId, s2: TermId, i_var: u32| -> TermId {
        let nat = ty_nat(a);
        let byte = ty_byte(a);
        let vi = a.mk_fvar(i_var, nat);
        let (_, mem1, ro1) = mk_state_mem_ro(a, s);
        let (_, mem2, ro2) = mk_state_mem_ro(a, s2);
        let ro_eq = a.mk_eq_typed(nat, ro2, ro1);
        let i_lt = mk_nat_lt(a, vi, ro1);
        let m2i = a.mk_app(mem2, vi);
        let m1i = a.mk_app(mem1, vi);
        let mi_eq = a.mk_eq_typed(byte, m2i, m1i);
        let imp = mk_c_imp(a, i_lt, mi_eq);
        let all_i = mk_c_forall(a, i_var, nat, imp);
        mk_c_and(a, ro_eq, all_i)
    };

    // B4a: `vm_step_nonstore_ro_frame`:
    // `⊢ C_VM_STEP_NONSTORE w s = C_STEP_CONT s' ==> ro_frame_prop(s, s')`
    let nonstore_ro_frame = {
        let mut a = TheoryArena::new();
        register_chkvm_v2_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let bv = ty_bv64(&mut a);
        let byte = ty_byte(&mut a);
        let w32 = ty_word32(&mut a);
        let res = ty_vmres(&mut a);
        let regs_ty = a.ty_fun(nat, bv);
        let mem_ty = a.ty_fun(nat, byte);
        let mem_ro_ty = ty_pair(&mut a, mem_ty, nat);
        let pc_rest_ty = ty_pair(&mut a, nat, mem_ro_ty);
        let st = ty_vm_state(&mut a);
        let sr = ty_step_res(&mut a);
        let rp_ty = ty_pair(&mut a, regs_ty, nat);
        let c_inn_ty = ty_pair(&mut a, res, rp_ty);

        let vw = a.mk_fvar(0, w32);
        let vs = a.mk_fvar(1, st);
        let vs2 = a.mk_fvar(2, st);
        let vi = a.mk_fvar(3, nat);
        let ns_c = a.mk_const0(C_VM_STEP_NONSTORE);
        let lhs = mk_app2(&mut a, ns_c, vw, vs);
        let sc2 = mk_step_cont(&mut a, vs2);
        let hyp = a.mk_eq_typed(sr, lhs, sc2);

        let regs = mk_fst(&mut a, regs_ty, pc_rest_ty, vs);
        let pc_rest = mk_snd(&mut a, regs_ty, pc_rest_ty, vs);
        let pc = mk_fst(&mut a, nat, mem_ro_ty, pc_rest);
        let mem_ro = mk_snd(&mut a, nat, mem_ro_ty, pc_rest);
        let mem = mk_fst(&mut a, mem_ty, nat, mem_ro);
        let ro_end = mk_snd(&mut a, mem_ty, nat, mem_ro);
        let ctrl_c = a.mk_const0(C_VM_STEP_NONSTORE_CTRL);
        let ctrl = mk_app_many(&mut a, ctrl_c, &[vw, regs, pc, mem]);
        let running = mk_fst(&mut a, b, c_inn_ty, ctrl);
        let c_inn = mk_snd(&mut a, b, c_inn_ty, ctrl);
        let r_val = mk_fst(&mut a, res, rp_ty, c_inn);
        let rp = mk_snd(&mut a, res, rp_ty, c_inn);
        let new_regs = mk_fst(&mut a, regs_ty, nat, rp);
        let new_pc = mk_snd(&mut a, regs_ty, nat, rp);
        let new_pc_rest = mk_pair(&mut a, nat, mem_ro_ty, new_pc, mem_ro);
        let new_st = mk_pair(&mut a, regs_ty, pc_rest_ty, new_regs, new_pc_rest);
        let cont = mk_step_cont(&mut a, new_st);
        let halt = mk_step_halt(&mut a, r_val);
        let u_rhs = mk_c_cond(&mut a, sr, running, cont, halt);
        let u_s = a.mk_eq_typed(sr, lhs, u_rhs);

        let vr0 = a.mk_fvar(0, res);
        let vst0 = a.mk_fvar(1, st);
        let sh0 = mk_step_halt(&mut a, vr0);
        let sc0 = mk_step_cont(&mut a, vst0);
        let hnc_s = { let _m27 = a.mk_eq_typed(sr, sh0, sc0); mk_c_not(&mut a, _m27) };
        let va0 = a.mk_fvar(0, st);
        let va1 = a.mk_fvar(1, st);
        let sca0 = mk_step_cont(&mut a, va0);
        let sca1 = mk_step_cont(&mut a, va1);
        let sci_s = { let _m25 = a.mk_eq_typed(sr, sca0, sca1); let _m26 = a.mk_eq_typed(st, va0, va1); mk_c_imp(&mut a, _m25, _m26) };
        let goal = mk_ro_frame_goal(&mut a, vs, vs2, 3);

        let mut tp = TheoryProof::new(&mut a);
        let u = tp.ref_thm_concl(nonstore_unf, u_s);
        let hnc_r = tp.ref_thm_concl(step_halt_neq_cont, hnc_s);
        let sci_r = tp.ref_thm_concl(step_cont_inj, sci_s);
        let a_hyp = tp.assume(hyp);
        let snd_st_c = tp.arena_mut().mk_const(crate::logic::C_SND, vec![regs_ty, pc_rest_ty]);
        let snd_pc_c = tp.arena_mut().mk_const(crate::logic::C_SND, vec![nat, mem_ro_ty]);
        let fst_mr_c = tp.arena_mut().mk_const(crate::logic::C_FST, vec![mem_ty, nat]);
        let snd_mr_c = tp.arena_mut().mk_const(crate::logic::C_SND, vec![mem_ty, nat]);

        // Case `running` TRUE
        let th_t = {
            let a_t = tp.assume(running);
            let ct_eq = cond_if_true(&mut tp, l, sr, running, cont, halt, a_t);
            let u_t = tp.trans(u, ct_eq);
            let u_t_s = tp.sym(u_t);
            let cont_eq = tp.trans(u_t_s, a_hyp);
            let sci_i = tp.inst_term(sci_r, vec![(0, st, new_st), (1, st, vs2)]);
            let st_eq = tp.mp(l, sci_i, cont_eq);
            let st_eq_s = tp.sym(st_eq);
            // Project `mem_ro` of `vs2` = `mem_ro` of `vs`!
            let e1 = tp.app_eq(snd_st_c, st_eq_s);
            let sp1 = tp.snd_pair_step(l, regs_ty, pc_rest_ty, new_regs, new_pc_rest);
            let pr_eq = tp.trans(e1, sp1);
            let e2 = tp.app_eq(snd_pc_c, pr_eq);
            let sp2 = tp.snd_pair_step(l, nat, mem_ro_ty, new_pc, mem_ro);
            let mr_eq = tp.trans(e2, sp2);
            let ro_eq = tp.app_eq(snd_mr_c, mr_eq);
            let mem_eq = tp.app_eq(fst_mr_c, mr_eq);
            let r_vi = tp.refl(vi);
            let mem_i_eq = tp.mk_comb(mem_eq, r_vi);
            let i_lt = mk_nat_lt(tp.arena_mut(), vi, ro_end);
            let imp_i = tp.disch(l, i_lt, mem_i_eq);
            let all_i = tp.forall_intro(l, 3, nat, imp_i);
            let done = tp.conj(l, ro_eq, all_i);
            tp.disch(l, running, done)
        };
        // Case `running` FALSE -> `C_STEP_HALT r_val = C_STEP_CONT vs2` contradiction!
        let n_run = mk_c_not(tp.arena_mut(), running);
        let th_f = {
            let a_f = tp.assume(n_run);
            let cf_eq = cond_if_false(&mut tp, l, sr, running, cont, halt, a_f);
            let u_f = tp.trans(u, cf_eq);
            let u_f_s = tp.sym(u_f);
            let h_eq_c = tp.trans(u_f_s, a_hyp);
            let hnc_i = tp.inst_term(hnc_r, vec![(0, res, r_val), (1, st, vs2)]);
            let fls = tp.not_elim(l, hnc_i, h_eq_c);
            let res_g = tp.false_elim(l, fls, goal);
            tp.disch(l, n_run, res_g)
        };
        let done = cases_on_prop(&mut tp, l, running, th_t, th_f);
        let _ = tp.disch(l, hyp, done);
        admit_tp(core, &tp, "vm_step_nonstore_ro_frame")?
    };

    // B4b: `vm_step_store_ro_frame`:
    // `⊢ C_VM_STEP_STORE w s = C_STEP_CONT s' ==> ro_frame_prop(s, s')`
    let store_ro_frame = {
        let mut a = TheoryArena::new();
        register_chkvm_v2_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let bv = ty_bv64(&mut a);
        let byte = ty_byte(&mut a);
        let bb = ty_pair(&mut a, byte, byte);
        let w32 = ty_word32(&mut a);
        let res = ty_vmres(&mut a);
        let regs_ty = a.ty_fun(nat, bv);
        let mem_ty = a.ty_fun(nat, byte);
        let mem_ro_ty = ty_pair(&mut a, mem_ty, nat);
        let pc_rest_ty = ty_pair(&mut a, nat, mem_ro_ty);
        let st = ty_vm_state(&mut a);
        let sr = ty_step_res(&mut a);

        let vw = a.mk_fvar(0, w32);
        let vs = a.mk_fvar(1, st);
        let vs2 = a.mk_fvar(2, st);
        let vi = a.mk_fvar(3, nat);
        let st_c = a.mk_const0(C_VM_STEP_STORE);
        let lhs = mk_app2(&mut a, st_c, vw, vs);
        let sc2 = mk_step_cont(&mut a, vs2);
        let hyp = a.mk_eq_typed(sr, lhs, sc2);

        // Rebuild exact `mk_vm_step_store_rhs` subterms on `(vw, vs)`
        let regs = mk_fst(&mut a, regs_ty, pc_rest_ty, vs);
        let pc_rest = mk_snd(&mut a, regs_ty, pc_rest_ty, vs);
        let pc = mk_fst(&mut a, nat, mem_ro_ty, pc_rest);
        let mem_ro = mk_snd(&mut a, nat, mem_ro_ty, pc_rest);
        let mem = mk_fst(&mut a, mem_ty, nat, mem_ro);
        let ro_end = mk_snd(&mut a, mem_ty, nat, mem_ro);
        let w_lo = mk_fst(&mut a, bb, bb, vw);
        let w_hi = mk_snd(&mut a, bb, bb, vw);
        let op_b = mk_fst(&mut a, byte, byte, w_lo);
        let dst_b = mk_snd(&mut a, byte, byte, w_lo);
        let a_b = mk_fst(&mut a, byte, byte, w_hi);
        let b_b = mk_snd(&mut a, byte, byte, w_hi);
        let op = mk_byte_to_nat(&mut a, op_b);
        let dst = mk_byte_to_nat(&mut a, dst_b);
        let fa = mk_byte_to_nat(&mut a, a_b);
        let fb = mk_byte_to_nat(&mut a, b_b);
        let n1 = mk_nat_lit(&mut a, 1);
        let n4 = mk_nat_lit(&mut a, 4);
        let n8 = mk_nat_lit(&mut a, 8);
        let n16 = a.mk_const0(C_N16);
        let n17 = mk_nat_lit(&mut a, 17);
        let n18 = mk_nat_lit(&mut a, 18);
        let mem_cap = a.mk_const0(C_VM_MEM_BYTES);
        let op17 = a.mk_eq_typed(nat, op, n17);
        let op18 = a.mk_eq_typed(nat, op, n18);
        let w48 = mk_c_cond(&mut a, nat, op18, n4, n8);
        let width = mk_c_cond(&mut a, nat, op17, n1, w48);
        let reg_d_bv = a.mk_app(regs, dst);
        let reg_a_bv = a.mk_app(regs, fa);
        let val = mk_nat_of_bv64(&mut a, reg_d_bv);
        let base = mk_nat_of_bv64(&mut a, reg_a_bv);
        let ea = mk_nat_add(&mut a, base, fb);
        let end = mk_nat_add(&mut a, ea, width);
        let r_dst = mk_nat_lt(&mut a, dst, n16);
        let r_a = mk_nat_lt(&mut a, fa, n16);
        let inb = mk_nat_le(&mut a, end, mem_cap);
        let lt_ro = mk_nat_lt(&mut a, ea, ro_end);
        let not_ro = mk_c_not(&mut a, lt_ro);
        let c3 = mk_c_and(&mut a, inb, not_ro);
        let c2 = mk_c_and(&mut a, r_a, c3);
        let ok = mk_c_and(&mut a, r_dst, c2);
        let st8 = a.mk_const0(C_MEM_STORE8);
        let st32 = a.mk_const0(C_MEM_STORE32);
        let st64 = a.mk_const0(C_MEM_STORE64);
        let m8 = mk_app3(&mut a, st8, mem, ea, val);
        let m32 = mk_app3(&mut a, st32, mem, ea, val);
        let m64 = mk_app3(&mut a, st64, mem, ea, val);
        let m48 = mk_c_cond(&mut a, mem_ty, op18, m32, m64);
        let new_mem = mk_c_cond(&mut a, mem_ty, op17, m8, m48);
        let pc_next = mk_nat_suc(&mut a, pc);
        let new_mem_ro = mk_pair(&mut a, mem_ty, nat, new_mem, ro_end);
        let new_pc_rest = mk_pair(&mut a, nat, mem_ro_ty, pc_next, new_mem_ro);
        let new_st = mk_pair(&mut a, regs_ty, pc_rest_ty, regs, new_pc_rest);
        let cont = mk_step_cont(&mut a, new_st);
        let trap_v = a.mk_const0(C_VM_TRAP);
        let trap = mk_step_halt(&mut a, trap_v);
        let u_rhs = mk_c_cond(&mut a, sr, ok, cont, trap);
        let u_s = a.mk_eq_typed(sr, lhs, u_rhs);

        let vn0 = a.mk_fvar(0, nat);
        let vn1 = a.mk_fvar(1, nat);
        let vn2 = a.mk_fvar(2, nat);
        let nli_s = { let _m23 = { let _m1999 = mk_nat_lt(&mut a, vn0, vn1); mk_c_not(&mut a, _m1999) }; let _m24 = mk_nat_le(&mut a, vn1, vn0); mk_c_imp(&mut a, _m23, _m24) };
        let llt_s = { let _m21 = mk_nat_lt(&mut a, vn0, vn1); let _m22 = { let _m1997 = mk_nat_le(&mut a, vn1, vn2); let _m1998 = mk_nat_lt(&mut a, vn0, vn2); mk_c_imp(&mut a, _m1997, _m1998) }; mk_c_imp(&mut a, _m21, _m22) };
        let mk_stf_s = |a: &mut HolArena, cid: u32| -> TermId {
            let m = a.mk_fvar(0, mem_ty);
            let e = a.mk_fvar(1, nat);
            let v = a.mk_fvar(2, nat);
            let i = a.mk_fvar(3, nat);
            let lt = mk_nat_lt(a, i, e);
            let c = a.mk_const0(cid);
            let l_tm = mk_app_many(a, c, &[m, e, v, i]);
            let r_tm = a.mk_app(m, i);
            { let _m20 = a.mk_eq_typed(byte, l_tm, r_tm); mk_c_imp(a, lt, _m20) }
        };
        let sf8_s = mk_stf_s(&mut a, C_MEM_STORE8);
        let sf32_s = mk_stf_s(&mut a, C_MEM_STORE32);
        let sf64_s = mk_stf_s(&mut a, C_MEM_STORE64);

        let vr0 = a.mk_fvar(0, res);
        let vst0 = a.mk_fvar(1, st);
        let sh0 = mk_step_halt(&mut a, vr0);
        let sc0 = mk_step_cont(&mut a, vst0);
        let hnc_s = { let _m19 = a.mk_eq_typed(sr, sh0, sc0); mk_c_not(&mut a, _m19) };
        let va0 = a.mk_fvar(0, st);
        let va1 = a.mk_fvar(1, st);
        let sca0 = mk_step_cont(&mut a, va0);
        let sca1 = mk_step_cont(&mut a, va1);
        let sci_s = { let _m17 = a.mk_eq_typed(sr, sca0, sca1); let _m18 = a.mk_eq_typed(st, va0, va1); mk_c_imp(&mut a, _m17, _m18) };
        let goal = mk_ro_frame_goal(&mut a, vs, vs2, 3);

        let mut tp = TheoryProof::new(&mut a);
        let u = tp.ref_thm_concl(store_unf, u_s);
        let nli_r = tp.ref_thm_concl(prov.nat_not_lt_imp_le, nli_s);
        let llt_r = tp.ref_thm_concl(prov.nat_lt_le_trans, llt_s);
        let sf8_r = tp.ref_thm_concl(st8_frame, sf8_s);
        let sf32_r = tp.ref_thm_concl(st32_frame, sf32_s);
        let sf64_r = tp.ref_thm_concl(st64_frame, sf64_s);
        let hnc_r = tp.ref_thm_concl(step_halt_neq_cont, hnc_s);
        let sci_r = tp.ref_thm_concl(step_cont_inj, sci_s);
        let a_hyp = tp.assume(hyp);
        let snd_st_c = tp.arena_mut().mk_const(crate::logic::C_SND, vec![regs_ty, pc_rest_ty]);
        let snd_pc_c = tp.arena_mut().mk_const(crate::logic::C_SND, vec![nat, mem_ro_ty]);
        let fst_mr_c = tp.arena_mut().mk_const(crate::logic::C_FST, vec![mem_ty, nat]);
        let snd_mr_c = tp.arena_mut().mk_const(crate::logic::C_SND, vec![mem_ty, nat]);

        // Case `ok` TRUE
        let th_t = {
            let a_ok = tp.assume(ok);
            let ct_eq = cond_if_true(&mut tp, l, sr, ok, cont, trap, a_ok);
            let u_t = tp.trans(u, ct_eq);
            let u_t_s = tp.sym(u_t);
            let cont_eq = tp.trans(u_t_s, a_hyp);
            let sci_i = tp.inst_term(sci_r, vec![(0, st, new_st), (1, st, vs2)]);
            let st_eq = tp.mp(l, sci_i, cont_eq);
            let st_eq_s = tp.sym(st_eq);
            let e1 = tp.app_eq(snd_st_c, st_eq_s);
            let sp1 = tp.snd_pair_step(l, regs_ty, pc_rest_ty, regs, new_pc_rest);
            let pr_eq = tp.trans(e1, sp1);
            let e2 = tp.app_eq(snd_pc_c, pr_eq);
            let sp2 = tp.snd_pair_step(l, nat, mem_ro_ty, pc_next, new_mem_ro);
            let mr_eq = tp.trans(e2, sp2);

            let ro_eq1 = tp.app_eq(snd_mr_c, mr_eq);
            let ro_sp = tp.snd_pair_step(l, mem_ty, nat, new_mem, ro_end);
            let ro_eq = tp.trans(ro_eq1, ro_sp);

            let mem_eq1 = tp.app_eq(fst_mr_c, mr_eq);
            let mem_sp = tp.fst_pair_step(l, mem_ty, nat, new_mem, ro_end);
            let mem_eq = tp.trans(mem_eq1, mem_sp);
            let r_vi = tp.refl(vi);
            let mem_i_eq = tp.mk_comb(mem_eq, r_vi);

            // Extract `~(ea < ro_end)` from `ok`, derive `i < ro_end ==> i < ea`
            let ok_r1 = tp.conj_r(l, a_ok);
            let ok_r2 = tp.conj_r(l, ok_r1);
            let not_ea_lt_ro = tp.conj_r(l, ok_r2);
            let nli_i = tp.inst_term(nli_r, vec![(0, nat, ea), (1, nat, ro_end)]);
            let ro_le_ea = tp.mp(l, nli_i, not_ea_lt_ro);
            let h_i_lt = mk_nat_lt(tp.arena_mut(), vi, ro_end);
            let a_i_lt = tp.assume(h_i_lt);
            let llt_i = tp.inst_term(llt_r, vec![(0, nat, vi), (1, nat, ro_end), (2, nat, ea)]);
            let i_lt_ea = tp.mp_many(l, llt_i, &[a_i_lt, ro_le_ea]);

            let f8_i = tp.inst_term(sf8_r, vec![(0, mem_ty, mem), (1, nat, ea), (2, nat, val), (3, nat, vi)]);
            let eq8 = tp.mp(l, f8_i, i_lt_ea);
            let f32_i = tp.inst_term(sf32_r, vec![(0, mem_ty, mem), (1, nat, ea), (2, nat, val), (3, nat, vi)]);
            let eq32 = tp.mp(l, f32_i, i_lt_ea);
            let f64_i = tp.inst_term(sf64_r, vec![(0, mem_ty, mem), (1, nat, ea), (2, nat, val), (3, nat, vi)]);
            let eq64 = tp.mp(l, f64_i, i_lt_ea);

            // Case split on `op17`, then `op18` to prove `new_mem i = mem i`
            let th_17 = {
                let a17 = tp.assume(op17);
                let c17 = cond_if_true(&mut tp, l, mem_ty, op17, m8, m48, a17);
                let c17_i = tp.mk_comb(c17, r_vi);
                let eq = tp.trans(c17_i, eq8);
                tp.disch(l, op17, eq)
            };
            let n_op17 = mk_c_not(tp.arena_mut(), op17);
            let th_not17 = {
                let a_n17 = tp.assume(n_op17);
                let c_n17 = cond_if_false(&mut tp, l, mem_ty, op17, m8, m48, a_n17);
                let c_n17_i = tp.mk_comb(c_n17, r_vi);
                let th_18 = {
                    let a18 = tp.assume(op18);
                    let c18 = cond_if_true(&mut tp, l, mem_ty, op18, m32, m64, a18);
                    let c18_i = tp.mk_comb(c18, r_vi);
                    let eq = tp.trans_chain(&[c_n17_i, c18_i, eq32]);
                    tp.disch(l, op18, eq)
                };
                let n_op18 = mk_c_not(tp.arena_mut(), op18);
                let th_not18 = {
                    let a_n18 = tp.assume(n_op18);
                    let c_n18 = cond_if_false(&mut tp, l, mem_ty, op18, m32, m64, a_n18);
                    let c_n18_i = tp.mk_comb(c_n18, r_vi);
                    let eq = tp.trans_chain(&[c_n17_i, c_n18_i, eq64]);
                    tp.disch(l, n_op18, eq)
                };
                let inner = cases_on_prop(&mut tp, l, op18, th_18, th_not18);
                tp.disch(l, n_op17, inner)
            };
            let nm_eq = cases_on_prop(&mut tp, l, op17, th_17, th_not17);
            let full_mi = tp.trans(mem_i_eq, nm_eq);
            let imp_i = tp.disch(l, h_i_lt, full_mi);
            let all_i = tp.forall_intro(l, 3, nat, imp_i);
            let done = tp.conj(l, ro_eq, all_i);
            tp.disch(l, ok, done)
        };

        // Case `ok` FALSE -> trap contradiction!
        let n_ok = mk_c_not(tp.arena_mut(), ok);
        let th_f = {
            let a_f = tp.assume(n_ok);
            let cf_eq = cond_if_false(&mut tp, l, sr, ok, cont, trap, a_f);
            let u_f = tp.trans(u, cf_eq);
            let u_f_s = tp.sym(u_f);
            let h_eq_c = tp.trans(u_f_s, a_hyp);
            let hnc_i = tp.inst_term(hnc_r, vec![(0, res, trap_v), (1, st, vs2)]);
            let fls = tp.not_elim(l, hnc_i, h_eq_c);
            let res_g = tp.false_elim(l, fls, goal);
            tp.disch(l, n_ok, res_g)
        };
        let done = cases_on_prop(&mut tp, l, ok, th_t, th_f);
        let _ = tp.disch(l, hyp, done);
        admit_tp(core, &tp, "vm_step_store_ro_frame")?
    };

    // B4c: `vm_step_ro_frame`:
    // `⊢ C_VM_STEP_SPEC P s = C_STEP_CONT s' ==> ro_end s' = ro_end s /\ ∀i. i < ro_end s ==> mem s' i = mem s i`
    let vm_step_ro_frame = {
        let mut a = TheoryArena::new();
        register_chkvm_v2_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let bv = ty_bv64(&mut a);
        let byte = ty_byte(&mut a);
        let bb = ty_pair(&mut a, byte, byte);
        let w32 = ty_word32(&mut a);
        let prog = ty_prog(&mut a);
        let res = ty_vmres(&mut a);
        let regs_ty = a.ty_fun(nat, bv);
        let mem_ty = a.ty_fun(nat, byte);
        let mem_ro_ty = ty_pair(&mut a, mem_ty, nat);
        let pc_rest_ty = ty_pair(&mut a, nat, mem_ro_ty);
        let st = ty_vm_state(&mut a);
        let sr = ty_step_res(&mut a);

        let vp = a.mk_fvar(0, prog);
        let vs = a.mk_fvar(1, st);
        let vs2 = a.mk_fvar(2, st);
        let step_t = mk_vm_step_spec(&mut a, vp, vs);
        let sc2 = mk_step_cont(&mut a, vs2);
        let hyp = a.mk_eq_typed(sr, step_t, sc2);

        let pc_rest = mk_snd(&mut a, regs_ty, pc_rest_ty, vs);
        let pc = mk_fst(&mut a, nat, mem_ro_ty, pc_rest);
        let plen = mk_prog_len(&mut a, vp);
        let pc_ok = mk_nat_lt(&mut a, pc, plen);
        let w = mk_prog_fetch(&mut a, vp, pc);
        let w_lo = mk_fst(&mut a, bb, bb, w);
        let op_b = mk_fst(&mut a, byte, byte, w_lo);
        let op = mk_byte_to_nat(&mut a, op_b);
        let n17 = mk_nat_lit(&mut a, 17);
        let n18 = mk_nat_lit(&mut a, 18);
        let n19 = mk_nat_lit(&mut a, 19);
        let e17 = a.mk_eq_typed(nat, op, n17);
        let e18 = a.mk_eq_typed(nat, op, n18);
        let e19 = a.mk_eq_typed(nat, op, n19);
        let e1819 = mk_c_or(&mut a, e18, e19);
        let is_store = mk_c_or(&mut a, e17, e1819);
        let st_c = a.mk_const0(C_VM_STEP_STORE);
        let ns_c = a.mk_const0(C_VM_STEP_NONSTORE);
        let br_store = mk_app2(&mut a, st_c, w, vs);
        let br_nonstore = mk_app2(&mut a, ns_c, w, vs);
        let exec_br = mk_c_cond(&mut a, sr, is_store, br_store, br_nonstore);
        let trap_v = a.mk_const0(C_VM_TRAP);
        let trap = mk_step_halt(&mut a, trap_v);
        let u_rhs = mk_c_cond(&mut a, sr, pc_ok, exec_br, trap);
        let u_s = a.mk_eq_typed(sr, step_t, u_rhs);

        let vw0 = a.mk_fvar(0, w32);
        let ns_lhs = mk_app2(&mut a, ns_c, vw0, vs);
        let st_lhs = mk_app2(&mut a, st_c, vw0, vs);
        let goal = mk_ro_frame_goal(&mut a, vs, vs2, 3);
        let ns_rf_s = { let _m16 = a.mk_eq_typed(sr, ns_lhs, sc2); mk_c_imp(&mut a, _m16, goal) };
        let st_rf_s = { let _m15 = a.mk_eq_typed(sr, st_lhs, sc2); mk_c_imp(&mut a, _m15, goal) };

        let vr0 = a.mk_fvar(0, res);
        let vst0 = a.mk_fvar(1, st);
        let sh0 = mk_step_halt(&mut a, vr0);
        let sc0 = mk_step_cont(&mut a, vst0);
        let hnc_s = { let _m14 = a.mk_eq_typed(sr, sh0, sc0); mk_c_not(&mut a, _m14) };

        let mut tp = TheoryProof::new(&mut a);
        let u = tp.ref_thm_concl(step_spec_unf, u_s);
        let ns_rf = tp.ref_thm_concl(nonstore_ro_frame, ns_rf_s);
        let st_rf = tp.ref_thm_concl(store_ro_frame, st_rf_s);
        let hnc_r = tp.ref_thm_concl(step_halt_neq_cont, hnc_s);
        let a_hyp = tp.assume(hyp);

        let th_pc_ok = {
            let a_ok = tp.assume(pc_ok);
            let c1 = cond_if_true(&mut tp, l, sr, pc_ok, exec_br, trap, a_ok);
            let u1 = tp.trans(u, c1);
            let th_st = {
                let a_st = tp.assume(is_store);
                let c2 = cond_if_true(&mut tp, l, sr, is_store, br_store, br_nonstore, a_st);
                let u2 = tp.trans(u1, c2);
                let u2_s = tp.sym(u2);
                let eq_st = tp.trans(u2_s, a_hyp);
                let st_i = tp.inst_term(st_rf, vec![(0, w32, w)]);
                let g = tp.mp(l, st_i, eq_st);
                tp.disch(l, is_store, g)
            };
            let n_st = mk_c_not(tp.arena_mut(), is_store);
            let th_ns = {
                let a_ns = tp.assume(n_st);
                let c2 = cond_if_false(&mut tp, l, sr, is_store, br_store, br_nonstore, a_ns);
                let u2 = tp.trans(u1, c2);
                let u2_s = tp.sym(u2);
                let eq_ns = tp.trans(u2_s, a_hyp);
                let ns_i = tp.inst_term(ns_rf, vec![(0, w32, w)]);
                let g = tp.mp(l, ns_i, eq_ns);
                tp.disch(l, n_st, g)
            };
            let inner = cases_on_prop(&mut tp, l, is_store, th_st, th_ns);
            tp.disch(l, pc_ok, inner)
        };
        let n_pc = mk_c_not(tp.arena_mut(), pc_ok);
        let th_pc_bad = {
            let a_bad = tp.assume(n_pc);
            let c1 = cond_if_false(&mut tp, l, sr, pc_ok, exec_br, trap, a_bad);
            let u1 = tp.trans(u, c1);
            let u1_s = tp.sym(u1);
            let h_eq_c = tp.trans(u1_s, a_hyp);
            let hnc_i = tp.inst_term(hnc_r, vec![(0, res, trap_v), (1, st, vs2)]);
            let fls = tp.not_elim(l, hnc_i, h_eq_c);
            let g = tp.false_elim(l, fls, goal);
            tp.disch(l, n_pc, g)
        };
        let done = cases_on_prop(&mut tp, l, pc_ok, th_pc_ok, th_pc_bad);
        let _ = tp.disch(l, hyp, done);
        admit_tp(core, &tp, "vm_step_ro_frame")?
    };

    // B4c2: `step_is_cont_eq`:
    // `⊢ FST (C_VM_STEP_SPEC P s) ==> C_VM_STEP_SPEC P s = C_STEP_CONT (SND (SND (C_VM_STEP_SPEC P s)))`
    let prove_branch_is_cont = |core: &mut Core,
                                cid: u32,
                                def_hash: Hash,
                                rhs_builder: fn(&mut HolArena) -> TermId,
                                label: &str|
     -> Result<Hash, String> {
        let mut a = TheoryArena::new();
        register_chkvm_v2_sigs(&mut a);
        let b = a.ty_bool();
        let w32 = ty_word32(&mut a);
        let res = ty_vmres(&mut a);
        let st = ty_vm_state(&mut a);
        let sr = ty_step_res(&mut a);
        let inn_ty = ty_pair(&mut a, res, st);
        let fn_ty = {
            let s_sr = a.ty_fun(st, sr);
            a.ty_fun(w32, s_sr)
        };
        let vw = a.mk_fvar(0, w32);
        let vs = a.mk_fvar(1, st);
        let c_tm = a.mk_const0(cid);
        let rhs_lam = rhs_builder(&mut a);
        let def_s = a.mk_eq_typed(fn_ty, c_tm, rhs_lam);

        let sr_tm = mk_app2(&mut a, c_tm, vw, vs);
        let hyp = mk_fst(&mut a, b, inn_ty, sr_tm);
        let inn = mk_snd(&mut a, b, inn_ty, sr_tm);
        let nst = mk_snd(&mut a, res, st, inn);
        let goal = { let _m13 = mk_step_cont(&mut a, nst); a.mk_eq_typed(sr, sr_tm, _m13) };

        let vs0 = a.mk_fvar(0, st);
        let sc0 = mk_step_cont(&mut a, vs0);
        let inn_sc0 = mk_snd(&mut a, b, inn_ty, sc0);
        let st_sc0 = mk_snd(&mut a, res, st, inn_sc0);
        let scs_s = a.mk_eq_typed(st, st_sc0, vs0);

        let vr0 = a.mk_fvar(0, res);
        let sh0 = mk_step_halt(&mut a, vr0);
        let cf = mk_c_false(&mut a);
        let shf_s = { let _m12 = mk_fst(&mut a, b, inn_ty, sh0); a.mk_eq_typed(b, _m12, cf) };

        let mut tp = TheoryProof::new(&mut a);
        let fst_c = tp.arena_mut().mk_const(crate::logic::C_FST, vec![b, inn_ty]);
        let snd1_c = tp.arena_mut().mk_const(crate::logic::C_SND, vec![b, inn_ty]);
        let snd2_c = tp.arena_mut().mk_const(crate::logic::C_SND, vec![res, st]);
        let sc_c = tp.arena_mut().mk_const0(C_STEP_CONT);

        let def_th = tp.ref_thm_concl(def_hash, def_s);
        let r_w = tp.refl(vw);
        let r_s = tp.refl(vs);
        let app_d = { let _m11 = tp.mk_comb(def_th, r_w); tp.mk_comb(_m11, r_s) };
        let b_d = tp.beta_n(rhs_lam, &[vw, vs]);
        let eq_cond = tp.trans(app_d, b_d);

        let (_, _, cond_tm) = dest_eq_res(&tp, eq_cond.concl, label)?;
        let (c_p1, halt_tm) = dest_app_res(&tp, cond_tm, "cond halt")?;
        let (c_p2, cont_tm) = dest_app_res(&tp, c_p1, "cond cont")?;
        let (_, cond_p) = dest_app_res(&tp, c_p2, "cond guard")?;
        let (_, new_st) = dest_app_res(&tp, cont_tm, "cont arg")?;
        let (_, r_val) = dest_app_res(&tp, halt_tm, "halt arg")?;

        let scs_r = tp.ref_thm_concl(step_cont_st, scs_s);
        let shf_r = tp.ref_thm_concl(step_halt_fst, shf_s);
        let a_hyp = tp.assume(hyp);

        let th_t = {
            let a_t = tp.assume(cond_p);
            let ct_eq = cond_if_true(&mut tp, l, sr, cond_p, cont_tm, halt_tm, a_t);
            let eq_c = tp.trans(eq_cond, ct_eq);
            let s1 = tp.app_eq(snd1_c, eq_c);
            let s2 = tp.app_eq(snd2_c, s1);
            let scs_i = tp.inst_term(scs_r, vec![(0, st, new_st)]);
            let nst_eq = tp.trans(s2, scs_i);
            let nst_eq_s = tp.sym(nst_eq);
            let sc_eq = tp.app_eq(sc_c, nst_eq_s);
            let done = tp.trans(eq_c, sc_eq);
            tp.disch(l, cond_p, done)
        };
        let n_cond = mk_c_not(tp.arena_mut(), cond_p);
        let th_f = {
            let a_f = tp.assume(n_cond);
            let cf_eq = cond_if_false(&mut tp, l, sr, cond_p, cont_tm, halt_tm, a_f);
            let eq_h = tp.trans(eq_cond, cf_eq);
            let f1 = tp.app_eq(fst_c, eq_h);
            let shf_i = tp.inst_term(shf_r, vec![(0, res, r_val)]);
            let fst_f = tp.trans(f1, shf_i);
            let fls = tp.eq_mp(fst_f, a_hyp);
            let done = tp.false_elim(l, fls, goal);
            tp.disch(l, n_cond, done)
        };
        let done = cases_on_prop(&mut tp, l, cond_p, th_t, th_f);
        let _ = tp.disch(l, hyp, done);
        admit_tp(core, &tp, label)
    };

    let nonstore_is_cont = prove_branch_is_cont(
        core,
        C_VM_STEP_NONSTORE,
        nonstore_def,
        mk_vm_step_nonstore_rhs,
        "nonstore_is_cont",
    )?;
    let store_is_cont = prove_branch_is_cont(
        core,
        C_VM_STEP_STORE,
        store_def,
        mk_vm_step_store_rhs,
        "store_is_cont",
    )?;

    let step_is_cont_eq = {
        let mut a = TheoryArena::new();
        register_chkvm_v2_sigs(&mut a);
        let b = a.ty_bool();
        let w32 = ty_word32(&mut a);
        let prog = ty_prog(&mut a);
        let res = ty_vmres(&mut a);
        let st = ty_vm_state(&mut a);
        let sr = ty_step_res(&mut a);
        let inn_ty = ty_pair(&mut a, res, st);
        let fn_ty = {
            let s_sr = a.ty_fun(st, sr);
            a.ty_fun(prog, s_sr)
        };
        let vp = a.mk_fvar(0, prog);
        let vs = a.mk_fvar(1, st);
        let sp_c = a.mk_const0(C_VM_STEP_SPEC);
        let rhs_lam = mk_vm_step_spec_rhs(&mut a);
        let def_s = a.mk_eq_typed(fn_ty, sp_c, rhs_lam);

        let sr1 = mk_vm_step_spec(&mut a, vp, vs);
        let hyp = mk_fst(&mut a, b, inn_ty, sr1);
        let inn1 = mk_snd(&mut a, b, inn_ty, sr1);
        let nst1 = mk_snd(&mut a, res, st, inn1);
        let goal = { let _m10 = mk_step_cont(&mut a, nst1); a.mk_eq_typed(sr, sr1, _m10) };

        let vw0 = a.mk_fvar(0, w32);
        let mk_bic_s = |a: &mut HolArena, cid: u32| -> TermId {
            let c = a.mk_const0(cid);
            let t = mk_app2(a, c, vw0, vs);
            let f = mk_fst(a, b, inn_ty, t);
            let i = mk_snd(a, b, inn_ty, t);
            let s = mk_snd(a, res, st, i);
            let eq = { let _m9 = mk_step_cont(a, s); a.mk_eq_typed(sr, t, _m9) };
            mk_c_imp(a, f, eq)
        };
        let ns_ic_s = mk_bic_s(&mut a, C_VM_STEP_NONSTORE);
        let st_ic_s = mk_bic_s(&mut a, C_VM_STEP_STORE);

        let vr0 = a.mk_fvar(0, res);
        let sh0 = mk_step_halt(&mut a, vr0);
        let cf = mk_c_false(&mut a);
        let shf_s = { let _m8 = mk_fst(&mut a, b, inn_ty, sh0); a.mk_eq_typed(b, _m8, cf) };

        let mut tp = TheoryProof::new(&mut a);
        let fst_c = tp.arena_mut().mk_const(crate::logic::C_FST, vec![b, inn_ty]);
        let snd1_c = tp.arena_mut().mk_const(crate::logic::C_SND, vec![b, inn_ty]);
        let snd2_c = tp.arena_mut().mk_const(crate::logic::C_SND, vec![res, st]);
        let sc_c = tp.arena_mut().mk_const0(C_STEP_CONT);

        let def_th = tp.ref_thm_concl(step_spec_def, def_s);
        let r_p = tp.refl(vp);
        let r_s = tp.refl(vs);
        let app_d = { let _m7 = tp.mk_comb(def_th, r_p); tp.mk_comb(_m7, r_s) };
        let b_d = tp.beta_n(rhs_lam, &[vp, vs]);
        let eq_outer = tp.trans(app_d, b_d);

        let (_, _, outer_cond) = dest_eq_res(&tp, eq_outer.concl, "step_is_cont outer")?;
        let (o_p1, trap_tm) = dest_app_res(&tp, outer_cond, "outer trap")?;
        let (o_p2, exec_br) = dest_app_res(&tp, o_p1, "outer exec_br")?;
        let (_, pc_ok) = dest_app_res(&tp, o_p2, "outer pc_ok")?;
        let (_, trap_v) = dest_app_res(&tp, trap_tm, "trap_v")?;

        let (i_p1, br_nonstore) = dest_app_res(&tp, exec_br, "inner nonstore")?;
        let (i_p2, br_store) = dest_app_res(&tp, i_p1, "inner store")?;
        let (_, is_store) = dest_app_res(&tp, i_p2, "inner is_store")?;
        let (st_app_w, _) = dest_app_res(&tp, br_store, "br_store vs")?;
        let (_, w_tm) = dest_app_res(&tp, st_app_w, "br_store w")?;

        let ns_ic_r = tp.ref_thm_concl(nonstore_is_cont, ns_ic_s);
        let st_ic_r = tp.ref_thm_concl(store_is_cont, st_ic_s);
        let shf_r = tp.ref_thm_concl(step_halt_fst, shf_s);
        let a_hyp = tp.assume(hyp);

        let th_pc_ok = {
            let a_ok = tp.assume(pc_ok);
            let c1 = cond_if_true(&mut tp, l, sr, pc_ok, exec_br, trap_tm, a_ok);
            let u1 = tp.trans(eq_outer, c1);
            let th_st = {
                let a_st = tp.assume(is_store);
                let c2 = cond_if_true(&mut tp, l, sr, is_store, br_store, br_nonstore, a_st);
                let u2 = tp.trans(u1, c2);
                let f_eq = tp.app_eq(fst_c, u2);
                let a_br = tp.eq_mp(f_eq, a_hyp);
                let ic_i = tp.inst_term(st_ic_r, vec![(0, w32, w_tm)]);
                let br_eq = tp.mp(l, ic_i, a_br);
                let u2_s = tp.sym(u2);
                let s1 = tp.app_eq(snd1_c, u2_s);
                let s2 = tp.app_eq(snd2_c, s1);
                let sc_eq = tp.app_eq(sc_c, s2);
                let done = tp.trans_chain(&[u2, br_eq, sc_eq]);
                tp.disch(l, is_store, done)
            };
            let n_st = mk_c_not(tp.arena_mut(), is_store);
            let th_ns = {
                let a_ns = tp.assume(n_st);
                let c2 = cond_if_false(&mut tp, l, sr, is_store, br_store, br_nonstore, a_ns);
                let u2 = tp.trans(u1, c2);
                let f_eq = tp.app_eq(fst_c, u2);
                let a_br = tp.eq_mp(f_eq, a_hyp);
                let ic_i = tp.inst_term(ns_ic_r, vec![(0, w32, w_tm)]);
                let br_eq = tp.mp(l, ic_i, a_br);
                let u2_s = tp.sym(u2);
                let s1 = tp.app_eq(snd1_c, u2_s);
                let s2 = tp.app_eq(snd2_c, s1);
                let sc_eq = tp.app_eq(sc_c, s2);
                let done = tp.trans_chain(&[u2, br_eq, sc_eq]);
                tp.disch(l, n_st, done)
            };
            let inner = cases_on_prop(&mut tp, l, is_store, th_st, th_ns);
            tp.disch(l, pc_ok, inner)
        };
        let n_pc = mk_c_not(tp.arena_mut(), pc_ok);
        let th_pc_bad = {
            let a_bad = tp.assume(n_pc);
            let c1 = cond_if_false(&mut tp, l, sr, pc_ok, exec_br, trap_tm, a_bad);
            let u1 = tp.trans(eq_outer, c1);
            let f1 = tp.app_eq(fst_c, u1);
            let shf_i = tp.inst_term(shf_r, vec![(0, res, trap_v)]);
            let fst_f = tp.trans(f1, shf_i);
            let fls = tp.eq_mp(fst_f, a_hyp);
            let done = tp.false_elim(l, fls, goal);
            tp.disch(l, n_pc, done)
        };
        let done = cases_on_prop(&mut tp, l, pc_ok, th_pc_ok, th_pc_bad);
        let _ = tp.disch(l, hyp, done);
        admit_tp(core, &tp, "step_is_cont_eq")?
    };

    // B4d: `vm_run_ro_frame`:
    // `⊢ C_VM_EXEC_STATE_N P n s = C_STEP_CONT s' ==> ro_end s' = ro_end s /\ ∀i. i < ro_end s ==> mem s' i = mem s i`
    let vm_run_ro_frame = {
        let mut a = TheoryArena::new();
        register_chkvm_v2_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let prog = ty_prog(&mut a);
        let res = ty_vmres(&mut a);
        let st = ty_vm_state(&mut a);
        let sr = ty_step_res(&mut a);
        let inn_ty = ty_pair(&mut a, res, st);

        let vp = a.mk_fvar(0, prog);
        let vn = a.mk_fvar(1, nat);
        let vs = a.mk_fvar(2, st);
        let vs2 = a.mk_fvar(3, st);
        let vi = a.mk_fvar(4, nat);
        let nz = mk_nat_zero(&mut a);
        let ct = mk_c_true(&mut a);

        let body_of = |a: &mut HolArena, n: TermId| -> TermId {
            let es = mk_vm_exec_state_n(a, vp, n, vs);
            let sc2 = mk_step_cont(a, vs2);
            let hyp = a.mk_eq_typed(sr, es, sc2);
            let g = mk_ro_frame_goal(a, vs, vs2, 4);
            let imp = mk_c_imp(a, hyp, g);
            mk_forall_many(a, &[(2, st), (3, st)], imp)
        };
        let b_n = body_of(&mut a, vn);
        let pred = mk_lam(&mut a, 1, nat, b_n);

        // Schemas
        let es0_l = mk_vm_exec_state_n(&mut a, vp, nz, vs);
        let sc_s = mk_step_cont(&mut a, vs);
        let es0_s = a.mk_eq_typed(sr, es0_l, sc_s);

        let sn = mk_nat_suc(&mut a, vn);
        let ess_l = mk_vm_exec_state_n(&mut a, vp, sn, vs);
        let sr1 = mk_vm_step_spec(&mut a, vp, vs);
        let ic1 = mk_fst(&mut a, b, inn_ty, sr1);
        let inn1 = mk_snd(&mut a, b, inn_ty, sr1);
        let next_st = mk_snd(&mut a, res, st, inn1);
        let es_next = mk_vm_exec_state_n(&mut a, vp, vn, next_st);
        let ess_r = mk_c_cond(&mut a, sr, ic1, es_next, sr1);
        let ess_s = a.mk_eq_typed(sr, ess_l, ess_r);

        let vs_rf = a.mk_fvar(1, st);
        let vs2_rf = a.mk_fvar(2, st);
        let sr_rf = mk_vm_step_spec(&mut a, vp, vs_rf);
        let sc2_rf = mk_step_cont(&mut a, vs2_rf);
        let g_rf = mk_ro_frame_goal(&mut a, vs_rf, vs2_rf, 3);
        let srf_s = { let _m6 = a.mk_eq_typed(sr, sr_rf, sc2_rf); mk_c_imp(&mut a, _m6, g_rf) };

        let ic_rf = mk_fst(&mut a, b, inn_ty, sr_rf);
        let inn_rf = mk_snd(&mut a, b, inn_ty, sr_rf);
        let nst_rf = mk_snd(&mut a, res, st, inn_rf);
        let sice_s = { let _m5 = { let _m1996 = mk_step_cont(&mut a, nst_rf); a.mk_eq_typed(sr, sr_rf, _m1996) }; mk_c_imp(&mut a, ic_rf, _m5) };

        let va0 = a.mk_fvar(0, st);
        let va1 = a.mk_fvar(1, st);
        let sci_s = { let _m3 = { let _m1994 = mk_step_cont(&mut a, va0); let _m1995 = mk_step_cont(&mut a, va1); a.mk_eq_typed(sr, _m1994, _m1995) }; let _m4 = a.mk_eq_typed(st, va0, va1); mk_c_imp(
            &mut a,
            _m3,
            _m4,
        ) };

        let vs0 = a.mk_fvar(0, st);
        let sc0 = mk_step_cont(&mut a, vs0);
        let scf_s = { let _m2 = mk_fst(&mut a, b, inn_ty, sc0); a.mk_eq_typed(b, _m2, ct) };

        let mut tp = TheoryProof::new(&mut a);
        let es0_r = tp.ref_thm_concl(vm_exec_state_zero, es0_s);
        let ess_r_th = tp.ref_thm_concl(vm_exec_state_suc, ess_s);
        let srf_r = tp.ref_thm_concl(vm_step_ro_frame, srf_s);
        let sice_r = tp.ref_thm_concl(step_is_cont_eq, sice_s);
        let sci_r = tp.ref_thm_concl(step_cont_inj, sci_s);
        let scf_r = tp.ref_thm_concl(step_cont_fst, scf_s);
        let fst_c = tp.arena_mut().mk_const(crate::logic::C_FST, vec![b, inn_ty]);
        let lt_c = tp.arena_mut().mk_const0(crate::prov_holw_v2::C_NAT_LT);
        let (_, mem_s, ro_s) = mk_state_mem_ro(tp.arena_mut(), vs);
        let goal_s_s2 = mk_ro_frame_goal(tp.arena_mut(), vs, vs2, 4);

        // Base case n = 0: `es 0 s = C_STEP_CONT s`, so `s = s'` -> reflexivity!
        let pz = {
            let h0 = { let _m1 = mk_step_cont(tp.arena_mut(), vs2); tp.arena_mut().mk_eq_typed(sr, es0_l, _m1) };
            let a_h0 = tp.assume(h0);
            let es0_s_sym = tp.sym(es0_r);
            let sc_eq = tp.trans(es0_s_sym, a_h0);
            let sci_i = tp.inst_term(sci_r, vec![(0, st, vs), (1, st, vs2)]);
            let s_eq = tp.mp(l, sci_i, sc_eq);
            let g_refl = {
                let r_ro = tp.refl(ro_s);
                let m_si = tp.arena_mut().mk_app(mem_s, vi);
                let r_mi = tp.refl(m_si);
                let i_lt = mk_nat_lt(tp.arena_mut(), vi, ro_s);
                let imp_i = tp.disch(l, i_lt, r_mi);
                let all_i = tp.forall_intro(l, 4, nat, imp_i);
                tp.conj(l, r_ro, all_i)
            };
            let g_0 = tp.subst_thm(3, st, goal_s_s2, s_eq, g_refl);
            let imp0 = tp.disch(l, h0, g_0);
            let all0 = tp.forall_intro_many(l, &[(2, st), (3, st)], imp0);
            let bz = tp.beta(pred, nz);
            tp.eq_mp_rev(bz, all0)
        };

        // Step case n -> SUC n:
        let p_n_app = tp.arena_mut().mk_app(pred, vn);
        let a_ih = tp.assume(p_n_app);
        let bn_eq = tp.beta(pred, vn);
        let ih_all = tp.eq_mp(bn_eq, a_ih);
        let hs = { let _m0 = mk_step_cont(tp.arena_mut(), vs2); tp.arena_mut().mk_eq_typed(sr, ess_l, _m0) };
        let a_hs = tp.assume(hs);

        let th_t = {
            let a_t = tp.assume(ic1);
            let c_eq = cond_if_true(&mut tp, l, sr, ic1, es_next, sr1, a_t);
            let u_t = tp.trans(ess_r_th, c_eq);
            let u_t_s = tp.sym(u_t);
            let es_next_eq = tp.trans(u_t_s, a_hs);

            // Step 1 frame: `sr1 = C_STEP_CONT next_st` -> `ro_frame(s, next_st)`
            let sice_i = tp.inst_term(sice_r, vec![(1, st, vs)]);
            let sr1_cont = tp.mp(l, sice_i, a_t);
            let srf_i = tp.inst_term(srf_r, vec![(1, st, vs), (2, st, next_st)]);
            let rf_step = tp.mp(l, srf_i, sr1_cont);
            let ro_step_eq = tp.conj_l(l, rf_step); // `ro_next = ro_s`
            let mem_step_all = tp.conj_r(l, rf_step); // `∀i. i < ro_s ==> mem_next i = mem_s i`

            // Remaining n steps frame from IH: `ro_frame(next_st, s')`
            let ih_inst1 = tp.forall_elim(l, ih_all, next_st);
            let ih_inst2 = tp.forall_elim(l, ih_inst1, vs2);
            let rf_rest = tp.mp(l, ih_inst2, es_next_eq);
            let ro_rest_eq = tp.conj_l(l, rf_rest); // `ro_s2 = ro_next`
            let mem_rest_all = tp.conj_r(l, rf_rest); // `∀i. i < ro_next ==> mem_s2 i = mem_next i`

            // Compose `ro_s2 = ro_s` and `∀i. i < ro_s ==> mem_s2 i = mem_s i`
            let ro_total = tp.trans(ro_rest_eq, ro_step_eq);
            let h_ilt = mk_nat_lt(tp.arena_mut(), vi, ro_s);
            let a_ilt = tp.assume(h_ilt);
            let ro_step_sym = tp.sym(ro_step_eq); // `ro_s = ro_next`
            let r_vi = tp.refl(vi);
            let lt_rw = tp.app2_eq(lt_c, r_vi, ro_step_sym); // `(i < ro_s) = (i < ro_next)`
            let i_lt_next = tp.eq_mp(lt_rw, a_ilt);
            let rest_i = tp.forall_elim(l, mem_rest_all, vi);
            let m2_eq_mn = tp.mp(l, rest_i, i_lt_next);
            let step_i = tp.forall_elim(l, mem_step_all, vi);
            let mn_eq_m1 = tp.mp(l, step_i, a_ilt);
            let m2_eq_m1 = tp.trans(m2_eq_mn, mn_eq_m1);
            let imp_i = tp.disch(l, h_ilt, m2_eq_m1);
            let all_i = tp.forall_intro(l, 4, nat, imp_i);
            let done = tp.conj(l, ro_total, all_i);
            tp.disch(l, ic1, done)
        };
        let n_ic1 = mk_c_not(tp.arena_mut(), ic1);
        let th_f = {
            let a_f = tp.assume(n_ic1);
            let c_eq = cond_if_false(&mut tp, l, sr, ic1, es_next, sr1, a_f);
            let u_f = tp.trans(ess_r_th, c_eq);
            let u_f_s = tp.sym(u_f);
            let sr1_eq = tp.trans(u_f_s, a_hs);
            let f_eq = tp.app_eq(fst_c, sr1_eq);
            let scf_i = tp.inst_term(scf_r, vec![(0, st, vs2)]);
            let ic1_eq_t = tp.trans(f_eq, scf_i);
            let tr = tp.truth(l);
            let ic1_holds = tp.eq_mp_rev(ic1_eq_t, tr);
            let fls = tp.not_elim(l, a_f, ic1_holds);
            let done = tp.false_elim(l, fls, goal_s_s2);
            tp.disch(l, n_ic1, done)
        };
        let step_g = cases_on_prop(&mut tp, l, ic1, th_t, th_f);
        let imp_s = tp.disch(l, hs, step_g);
        let all_s = tp.forall_intro_many(l, &[(2, st), (3, st)], imp_s);
        let bsn = tp.beta(pred, sn);
        let p_sn = tp.eq_mp_rev(bsn, all_s);
        let imp_ih = tp.disch(l, p_n_app, p_sn);
        let all_step = tp.forall_intro(l, 1, nat, imp_ih);
        let all_n = nat_induction_step(&mut tp, nl, pred, pz, all_step);
        let p_n_done = tp.forall_elim(l, all_n, vn);
        let p_s_done = tp.forall_elim(l, p_n_done, vs);
        let _ = tp.forall_elim(l, p_s_done, vs2);
        admit_tp(core, &tp, "vm_run_ro_frame")?
    };

    Ok((
        vm_exec_state_zero,
        vm_exec_state_suc,
        vm_exec_zero,
        vm_exec_suc,
        vm_exec_state_compose,
        vm_run_compose,
        vm_run_compose_cont,
        vm_run_compose_halt,
        vm_run_loop_ind,
        vm_run_loop_ind_accept,
        vm_step_ro_frame,
        vm_run_ro_frame,
    ))
}

// ============================================================================
// Bit-Exact Rust Reference Executor (`exec_chkisa_ref`, §2)
// ============================================================================

pub const OP_CONST: u8 = 0;
pub const OP_MOV: u8 = 1;
pub const OP_ADD: u8 = 2;
pub const OP_SUB: u8 = 3;
pub const OP_MUL: u8 = 4;
pub const OP_DIVU: u8 = 5;
pub const OP_MODU: u8 = 6;
pub const OP_AND: u8 = 7;
pub const OP_OR: u8 = 8;
pub const OP_XOR: u8 = 9;
pub const OP_SHL: u8 = 10;
pub const OP_SHRU: u8 = 11;
pub const OP_EQ: u8 = 12;
pub const OP_LTU: u8 = 13;
pub const OP_LOAD8: u8 = 14;
pub const OP_LOAD32: u8 = 15;
pub const OP_LOAD64: u8 = 16;
pub const OP_STORE8: u8 = 17;
pub const OP_STORE32: u8 = 18;
pub const OP_STORE64: u8 = 19;
pub const OP_JZ: u8 = 20;
pub const OP_JMP: u8 = 21;
pub const OP_HALT: u8 = 22;

#[repr(u32)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum VmStatus {
    Reject = 0,
    Accept = 1,
    Fallback = 2,
    Trap = 3,
    Oof = 4,
}

#[repr(u32)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum VmTrap {
    None = 0,
    Pc = 1,
    BadOp = 2,
    BadField = 3,
    MemOob = 4,
    RoWrite = 5,
    DivZero = 6,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VmOut {
    pub status: VmStatus,
    pub trap: VmTrap,
    pub pc: u32,
    pub fuel_used: u64,
    pub regs: [u64; 16],
    pub mem_hi: usize,
}

/// Encode `CONST`: `reg ∈ 0..15`, `lane ∈ 0..3`, `keep` (`false` = MOVZ, `true` = MOVK), `imm16`.
#[inline]
pub fn ins_const(reg: u8, lane: u8, keep: bool, imm16: u16) -> [u8; 4] {
    let dst = (reg & 0x0f) | ((lane & 0x03) << 4) | (u8::from(keep) << 6);
    let [lo, hi] = imm16.to_le_bytes();
    [OP_CONST, dst, lo, hi]
}

/// Encode `MOV dst, a` (`b = 0`).
#[inline]
pub fn ins_mov(dst: u8, a: u8) -> [u8; 4] {
    [OP_MOV, dst, a, 0]
}

/// Encode 3-register ALU instruction (`ADD..LTU`).
#[inline]
pub fn ins_rrr(op: u8, dst: u8, a: u8, b: u8) -> [u8; 4] {
    [op, dst, a, b]
}

/// Encode memory load/store instruction (`LOAD8..STORE64`): `ea = regs[a] + imm8`.
#[inline]
pub fn ins_mem(op: u8, dst: u8, a: u8, imm8: u8) -> [u8; 4] {
    [op, dst, a, imm8]
}

/// Encode `JZ dst, target` (absolute 16-bit target).
#[inline]
pub fn ins_jz(dst: u8, target: u16) -> [u8; 4] {
    let [lo, hi] = target.to_le_bytes();
    [OP_JZ, dst, lo, hi]
}

/// Encode `JMP target` (`dst = 0`, absolute 16-bit target).
#[inline]
pub fn ins_jmp(target: u16) -> [u8; 4] {
    let [lo, hi] = target.to_le_bytes();
    [OP_JMP, 0, lo, hi]
}

/// Encode `HALT code` (`0` = reject, `1` = accept, `2` = fallback; `a = b = 0`).
#[inline]
pub fn ins_halt(code: u8) -> [u8; 4] {
    [OP_HALT, code, 0, 0]
}

/// Pack a §2.5 136-byte-header `ChkISA` v2 input envelope:
/// `claim_hash[0..128] || le32(claim_len) || le32(cert_len) || claim_bytes || cert_bytes`.
pub fn pack_chk_env_bytes(
    claim_hash: &Digest128,
    claim_bytes: &[u8],
    cert_bytes: &[u8],
) -> Result<Vec<u8>, String> {
    let claim_len = u32::try_from(claim_bytes.len())
        .map_err(|_| "claim_bytes length exceeds u32".to_string())?;
    let cert_len = u32::try_from(cert_bytes.len())
        .map_err(|_| "cert_bytes length exceeds u32".to_string())?;
    let total = 136usize
        .checked_add(claim_bytes.len())
        .and_then(|n| n.checked_add(cert_bytes.len()))
        .ok_or_else(|| "envelope size overflow".to_string())?;
    let mut out = Vec::with_capacity(total);
    out.extend_from_slice(&claim_hash.0);
    out.extend_from_slice(&claim_len.to_le_bytes());
    out.extend_from_slice(&cert_len.to_le_bytes());
    out.extend_from_slice(claim_bytes);
    out.extend_from_slice(cert_bytes);
    Ok(out)
}

/// Bit-exact Rust reference executor for the 23-opcode 64-bit `ChkISA` VM (§2.1–§2.5).
/// Zero panics, zero `unsafe`, exact §2.3 step check order.
pub fn exec_chkisa_ref(code: &[u8], env: &[u8], fuel: u64) -> Result<VmOut, String> {
    if !code.len().is_multiple_of(4) {
        return Err(format!("code byte length {} is not a multiple of 4", code.len()));
    }
    let n_instrs = code.len() / 4;
    if n_instrs == 0 || n_instrs > MAX_CHK_INSTRS {
        return Err(format!(
            "n_instrs {n_instrs} out of range 1..={MAX_CHK_INSTRS}"
        ));
    }
    if fuel > MAX_CHK_FUEL {
        return Err(format!("fuel {fuel} exceeds MAX_CHK_FUEL ({MAX_CHK_FUEL})"));
    }
    if env.len() > MAX_CHK_ENV {
        return Ok(VmOut {
            status: VmStatus::Trap,
            trap: VmTrap::MemOob,
            pc: 0,
            fuel_used: 0,
            regs: [0u64; 16],
            mem_hi: 0,
        });
    }

    let mut mem = vec![0u8; VM_MEM_BYTES];
    let ro_end = env.len();
    if let Some(dst_slice) = mem.get_mut(..ro_end) {
        dst_slice.copy_from_slice(env);
    }
    let mut mem_hi = ro_end;
    let mut regs = [0u64; 16];
    let mut pc: u32 = 0;
    let mut fuel_left = fuel;
    let mut fuel_used: u64 = 0;

    let mk_trap = |trap: VmTrap, pc: u32, fuel_used: u64, regs: [u64; 16], mem_hi: usize| VmOut {
        status: VmStatus::Trap,
        trap,
        pc,
        fuel_used,
        regs,
        mem_hi,
    };

    loop {
        if fuel_left == 0 {
            return Ok(VmOut {
                status: VmStatus::Oof,
                trap: VmTrap::None,
                pc,
                fuel_used,
                regs,
                mem_hi,
            });
        }
        if (pc as usize) >= n_instrs {
            return Ok(mk_trap(VmTrap::Pc, pc, fuel_used, regs, mem_hi));
        }
        fuel_left -= 1;
        fuel_used += 1;

        let off = (pc as usize) * 4;
        let (Some(&op), Some(&dst), Some(&a), Some(&b)) = (
            code.get(off),
            code.get(off + 1),
            code.get(off + 2),
            code.get(off + 3),
        ) else {
            return Ok(mk_trap(VmTrap::Pc, pc, fuel_used, regs, mem_hi));
        };
        if op >= 23 {
            return Ok(mk_trap(VmTrap::BadOp, pc, fuel_used, regs, mem_hi));
        }

        let imm16 = u64::from(u16::from_le_bytes([a, b]));
        let imm8 = usize::from(b);

        match op {
            OP_CONST => {
                if (dst & 0x80) != 0 {
                    return Ok(mk_trap(VmTrap::BadField, pc, fuel_used, regs, mem_hi));
                }
                let reg = usize::from(dst & 0x0f);
                let lane = u32::from((dst >> 4) & 0x03);
                let keep = (dst >> 6) & 0x01;
                let shift = 16 * lane;
                let v = imm16 << shift;
                if let Some(slot) = regs.get_mut(reg) {
                    if keep == 0 {
                        *slot = v;
                    } else {
                        *slot = (*slot & !(0xFFFFu64 << shift)) | v;
                    }
                }
                pc += 1;
            }
            OP_MOV => {
                if dst >= 16 || a >= 16 || b != 0 {
                    return Ok(mk_trap(VmTrap::BadField, pc, fuel_used, regs, mem_hi));
                }
                if let Some(&val) = regs.get(usize::from(a)) {
                    if let Some(slot) = regs.get_mut(usize::from(dst)) {
                        *slot = val;
                    }
                }
                pc += 1;
            }
            OP_ADD | OP_SUB | OP_MUL | OP_DIVU | OP_MODU | OP_AND | OP_OR | OP_XOR | OP_SHL
            | OP_SHRU | OP_EQ | OP_LTU => {
                if dst >= 16 || a >= 16 || b >= 16 {
                    return Ok(mk_trap(VmTrap::BadField, pc, fuel_used, regs, mem_hi));
                }
                let (Some(&ra), Some(&rb)) = (regs.get(usize::from(a)), regs.get(usize::from(b)))
                else {
                    return Ok(mk_trap(VmTrap::BadField, pc, fuel_used, regs, mem_hi));
                };
                let res_val = match op {
                    OP_ADD => ra.wrapping_add(rb),
                    OP_SUB => ra.wrapping_sub(rb),
                    OP_MUL => ra.wrapping_mul(rb),
                    OP_DIVU => {
                        if rb == 0 {
                            return Ok(mk_trap(VmTrap::DivZero, pc, fuel_used, regs, mem_hi));
                        }
                        ra / rb
                    }
                    OP_MODU => {
                        if rb == 0 {
                            return Ok(mk_trap(VmTrap::DivZero, pc, fuel_used, regs, mem_hi));
                        }
                        ra % rb
                    }
                    OP_AND => ra & rb,
                    OP_OR => ra | rb,
                    OP_XOR => ra ^ rb,
                    OP_SHL => ra.wrapping_shl((rb & 63) as u32),
                    OP_SHRU => ra.wrapping_shr((rb & 63) as u32),
                    OP_EQ => u64::from(ra == rb),
                    OP_LTU => u64::from(ra < rb),
                    _ => return Ok(mk_trap(VmTrap::BadOp, pc, fuel_used, regs, mem_hi)),
                };
                if let Some(slot) = regs.get_mut(usize::from(dst)) {
                    *slot = res_val;
                }
                pc += 1;
            }
            OP_LOAD8 | OP_LOAD32 | OP_LOAD64 => {
                if dst >= 16 || a >= 16 {
                    return Ok(mk_trap(VmTrap::BadField, pc, fuel_used, regs, mem_hi));
                }
                let w: usize = match op {
                    OP_LOAD8 => 1,
                    OP_LOAD32 => 4,
                    _ => 8,
                };
                let Some(&base) = regs.get(usize::from(a)) else {
                    return Ok(mk_trap(VmTrap::BadField, pc, fuel_used, regs, mem_hi));
                };
                let max_base = (VM_MEM_BYTES - w - imm8) as u64;
                if base > max_base {
                    return Ok(mk_trap(VmTrap::MemOob, pc, fuel_used, regs, mem_hi));
                }
                let ea = (base as usize) + imm8;
                let val = match op {
                    OP_LOAD8 => match mem.get(ea) {
                        Some(&x) => u64::from(x),
                        None => return Ok(mk_trap(VmTrap::MemOob, pc, fuel_used, regs, mem_hi)),
                    },
                    OP_LOAD32 => match mem.get(ea..ea + 4) {
                        Some(s) if s.len() == 4 => {
                            u64::from(u32::from_le_bytes([s[0], s[1], s[2], s[3]]))
                        }
                        _ => return Ok(mk_trap(VmTrap::MemOob, pc, fuel_used, regs, mem_hi)),
                    },
                    _ => match mem.get(ea..ea + 8) {
                        Some(s) if s.len() == 8 => u64::from_le_bytes([
                            s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7],
                        ]),
                        _ => return Ok(mk_trap(VmTrap::MemOob, pc, fuel_used, regs, mem_hi)),
                    },
                };
                if let Some(slot) = regs.get_mut(usize::from(dst)) {
                    *slot = val;
                }
                pc += 1;
            }
            OP_STORE8 | OP_STORE32 | OP_STORE64 => {
                if dst >= 16 || a >= 16 {
                    return Ok(mk_trap(VmTrap::BadField, pc, fuel_used, regs, mem_hi));
                }
                let w: usize = match op {
                    OP_STORE8 => 1,
                    OP_STORE32 => 4,
                    _ => 8,
                };
                let (Some(&val), Some(&base)) =
                    (regs.get(usize::from(dst)), regs.get(usize::from(a)))
                else {
                    return Ok(mk_trap(VmTrap::BadField, pc, fuel_used, regs, mem_hi));
                };
                let max_base = (VM_MEM_BYTES - w - imm8) as u64;
                if base > max_base {
                    return Ok(mk_trap(VmTrap::MemOob, pc, fuel_used, regs, mem_hi));
                }
                let ea = (base as usize) + imm8;
                if ea < ro_end {
                    return Ok(mk_trap(VmTrap::RoWrite, pc, fuel_used, regs, mem_hi));
                }
                let le8 = val.to_le_bytes();
                let Some(slice) = mem.get_mut(ea..ea + w) else {
                    return Ok(mk_trap(VmTrap::MemOob, pc, fuel_used, regs, mem_hi));
                };
                if let Some(src) = le8.get(..w) {
                    slice.copy_from_slice(src);
                }
                if ea + w > mem_hi {
                    mem_hi = ea + w;
                }
                pc += 1;
            }
            OP_JZ => {
                if dst >= 16 {
                    return Ok(mk_trap(VmTrap::BadField, pc, fuel_used, regs, mem_hi));
                }
                let Some(&rd) = regs.get(usize::from(dst)) else {
                    return Ok(mk_trap(VmTrap::BadField, pc, fuel_used, regs, mem_hi));
                };
                pc = if rd == 0 { imm16 as u32 } else { pc + 1 };
            }
            OP_JMP => {
                if dst != 0 {
                    return Ok(mk_trap(VmTrap::BadField, pc, fuel_used, regs, mem_hi));
                }
                pc = imm16 as u32;
            }
            OP_HALT => {
                if a != 0 || b != 0 || dst > 2 {
                    return Ok(mk_trap(VmTrap::BadField, pc, fuel_used, regs, mem_hi));
                }
                let status = match dst {
                    0 => VmStatus::Reject,
                    1 => VmStatus::Accept,
                    _ => VmStatus::Fallback,
                };
                return Ok(VmOut {
                    status,
                    trap: VmTrap::None,
                    pc,
                    fuel_used,
                    regs,
                    mem_hi,
                });
            }
            _ => return Ok(mk_trap(VmTrap::BadOp, pc, fuel_used, regs, mem_hi)),
        }
    }
}
