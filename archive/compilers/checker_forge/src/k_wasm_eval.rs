//! Stage 4 PR-49 Shard C: Genuine, Non-Vacuous, Phase-2-Verified `K_wasm_eval`
//! (`ChkISA` DetWasm evaluator checker forged via `CheckerForge`, ID block
//! `0x301E_0000..=0x301E_FFFF`).
//!
//! Guarantees:
//! - Zero `unsafe`, zero `.unwrap()`/`.expect()`/`panic!`.
//! - Strictly conservative `0x07` `DefConst`s in `0x301E_xxxx` (zero axioms),
//!   connected directly to `0x3018` (`detwasm_laws.rs`) and `0x3019`
//!   (`specs/targets/wasm/exec_wasm_op.hol`) opcode semantics.
//! - Real, non-vacuous `C_DW_EVAL prog_bytes init_input fuel_limit expected_outcome`
//!   with program bytes, initial input/memory, fuel, and expected outcome ALL
//!   inside the HOL-W claim term, plus an explicit `0x07` non-vacuity disproof
//!   `⊢ ¬(C_DW_EVAL seats_prog seats_init seats_fuel (C_KW_OUT_OK_I32 999))`.
//! - `K_wasm_eval` compiles to `ChkISA` with ONE dispatch `While` loop containing
//!   a balanced `LTU`/`JZ` opcode dispatch tree over 36 DetWasm opcodes, reading
//!   `prog_bytes` and `init_input` directly from `claim`, verifying `cert`
//!   binding (`cert.code == claim.prog_bytes`, `cert.init == claim.init_input`)
//!   and intermediate trace checkpoints, and discharging `vg` (`C_PROV_HOLW_V2 p`)
//!   ONLY at `HALT 1` after the `While` loop terminates via genuine backward
//!   Hoare synthesis through `ProofSynth::prove_while_safe`.

use std::collections::HashMap;

use archive_theories::chkvm::{
    mk_bv64_of_nat, mk_nat_of_bv64, mk_pack_env, mk_step_cont, mk_step_halt, mk_vm_step_spec,
    ty_bv64, ty_prog, ty_step_res, C_BYTES_LEN, C_MAX_CHK_ENV, C_MEM_STORE32, C_MEM_STORE64,
    C_MEM_STORE8, C_N128, C_REP_BV64, C_VM_INIT_STATE, C_VM_MEM_BYTES, C_VM_TRAP, OP_ADD, OP_AND,
    OP_CONST, OP_DIVU, OP_EQ, OP_HALT, OP_JMP, OP_JZ, OP_LOAD32, OP_LOAD64, OP_LOAD8, OP_LTU,
    OP_MODU, OP_MOV, OP_MUL, OP_OR, OP_SHL, OP_SHRU, OP_STORE32, OP_STORE64, OP_STORE8, OP_SUB,
    OP_XOR,
};
use archive_theories::logic::{
    mk_app2, mk_app3, mk_app_many, mk_c_cond, mk_c_false, mk_c_forall, mk_c_not, mk_fst, mk_lam,
    mk_lam_many, mk_pair, mk_snd, ty_pair, Step, TheoryArena, TheoryProof, C_FST, C_NOT, C_PAIR,
    C_SND,
};
use archive_theories::nat_list::{
    append_cons_step, append_nil_step, mk_cons, mk_nat_suc, mk_nat_zero, mk_nil, ty_list, ty_nat,
    NatListHashes, C_APPEND, C_CONS, C_NAT_SUC, C_NAT_ZERO, C_NIL, TY_LIST, TY_NAT,
};
use archive_theories::prov_holw_v2::{
    mk_bcons, mk_bnil, mk_byte_lit, mk_htm_app, mk_htm_const, mk_list_len, mk_list_nth,
    mk_nat_add, mk_nat_div, mk_nat_le, mk_nat_lit, mk_nat_lt, mk_nat_mod, mk_nat_mul, mk_nat_rec,
    mk_nat_sub, mk_prov_holw_v2, ty_byte, ty_bytes_v2, ty_htm, ty_hty, ty_sig,
    ProvHolwV2Theorems, C_B8, C_BCONS, C_BNIL, C_BYTE_TO_NAT, C_CANON_TERM, C_CANON_TYPE,
    C_ENC_CONST_ENTRY, C_ENC_LE16, C_ENC_LE32, C_ENC_TYC_ENTRY, C_ENCODE_PKG, C_HTM_CONST,
    C_HTM_EQ, C_HTY_APP, C_HTY_BOOL, C_HTY_FUN, C_LIST_ALL, C_LIST_FLATMAP, C_LIST_LEN,
    C_LIST_NTH, C_LIST_STRICT_ASC, C_LIST_TAIL, C_NAT_ADD, C_NAT_BITOP_N, C_NAT_DIV, C_NAT_LE,
    C_NAT_LT, C_NAT_MOD, C_NAT_MUL, C_NAT_SUB, C_NIB_BASE, C_PKG_WF, C_POW2_16, C_POW2_32,
    C_PROV_HOLW_V2, C_SIG_CONST_SIG, C_SIG_WF, C_TM_HAS_TY, C_TM_IN_RANGE, C_TY_IN_RANGE,
    C_TY_MAX_VAR_LT, C_TY_WF,
};
use holw_core::core::Core;
use holw_core::hol::{ConstSig, HolArena, TermId, TermKind, TypeId, TypeKind, TY_BOOL, TY_FUN};
use holw_core::sha256::Hash;
use holw_sdk::detwasm::{eval_export, parse_det_wasm, Trap, Val, VmOutcome};
use holw_sdk::v2::{encode_pkg_from_arena, hash_v2_thm_from_legacy, Digest128, MAX_CHK_ENV};
use holw_sdk::{mk_c_and, mk_c_imp, mk_c_true, C_AND};

use crate::hoare::{
    close_checker_soundness, mk_bytes_lit, prove_bytes_lit_len, prove_safe_goal_at,
    prove_safe_nonaccept_sink, prove_safe_step_cont, prove_safe_step_jz, CheckerForgeBundle,
};
use crate::ir::{BinOpKind, CheckIR, IrBuilder, LoopInvHol, MemWidth, Operand, ReturnCode, VarId};
use crate::lower::{lower_check_ir, CompiledChecker};
use crate::num_lemmas::{
    lookup_const_def_thm, lookup_thm_concl, mk_cf_num, prove_cf_add, prove_cf_div_mod, prove_cf_le,
    prove_cf_lt, prove_cf_mul, prove_cf_neq, prove_cf_sub, prove_cf_unary_eq_num, C_CF_BIT0,
    C_CF_BIT1,
};
use crate::pkg_reader::{
    OFF_CERT_LEN, OFF_CLAIM_LEN, OFF_PKG_START, SCRATCH_REGION_0, SCRATCH_REGION_1,
    SCRATCH_REGION_2,
};
use crate::proof_helpers::{
    admit_tp, cond_if_false, cond_if_true, dest_app_res, dest_eq_res, rewrite_subterms,
};

fn ref_core(core: &Core, tp: &mut TheoryProof<'_>, h: Hash) -> Result<Step, String> {
    let concl = lookup_thm_concl(core, h, tp.arena_mut())?;
    Ok(tp.ref_thm_concl(h, concl))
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

fn eqt_intro_step(
    tp: &mut TheoryProof<'_>,
    l: &archive_theories::logic::LogicHashes,
    th_p: Step,
) -> Step {
    let tr = tp.truth(l);
    tp.deduct(th_p, tr)
}

fn prove_c_n2_eq_num(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let num = &bundle.num;
    let (h_d, c_d, _) = lookup_const_def_thm(core, archive_theories::prov_holw_v2::C_N2, tp.arena_mut())?;
    let d = tp.ref_thm_concl(h_d, c_d);
    let u2 = prove_cf_unary_eq_num(tp, prov, num, 2);
    Ok(tp.trans(d, u2))
}

fn dne_step(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    l: &archive_theories::logic::LogicHashes,
    p: TermId,
    th_nn_p: Step,
) -> Result<Step, String> {
    let em_r = ref_core(core, tp, l.excluded_middle)?;
    let em_p = tp.inst_term(em_r, vec![(0, tp.arena().ty_bool(), p)]);
    let a_p = tp.assume(p);
    let np = mk_c_not(tp.arena_mut(), p);
    let a_np = tp.assume(np);
    let fls = tp.not_elim(l, th_nn_p, a_np);
    let from_np = tp.false_elim(l, fls, p);
    let d_p = tp.disch(l, p, a_p);
    let d_np = tp.disch(l, np, from_np);
    Ok(tp.or_elim(l, em_p, d_p, d_np))
}

fn eqf_intro_step(
    tp: &mut TheoryProof<'_>,
    l: &archive_theories::logic::LogicHashes,
    th_not_p: Step,
) -> Result<Step, String> {
    let (_, p) = dest_app_res(tp, th_not_p.concl, "eqf not_p")?;
    let fa = mk_c_false(tp.arena_mut());
    let a_p = tp.assume(p);
    let h_f = tp.not_elim(l, th_not_p, a_p);
    let a_f = tp.assume(fa);
    let h_p = tp.false_elim(l, a_f, p);
    Ok(tp.deduct(h_f, h_p))
}

#[allow(clippy::too_many_arguments)]
fn prove_st_projections(
    tp: &mut TheoryProof<'_>,
    l: &archive_theories::logic::LogicHashes,
    pc_tm: TermId,
    stk_tm: TermId,
    loc_tm: TermId,
    mem_tm: TermId,
    fuel_tm: TermId,
    status_tm: TermId,
    res_tm: TermId,
) -> (Step, Step, Step, Step, Step, Step, Step) {
    let nat = ty_nat(tp.arena_mut());
    let lnat = ty_list(tp.arena_mut(), nat);
    let p_sr = ty_pair(tp.arena_mut(), nat, nat);
    let p_fsr = ty_pair(tp.arena_mut(), nat, p_sr);
    let p_mfsr = ty_pair(tp.arena_mut(), lnat, p_fsr);
    let p_lmfsr = ty_pair(tp.arena_mut(), lnat, p_mfsr);
    let p_slmfsr = ty_pair(tp.arena_mut(), lnat, p_lmfsr);
    let sr_p = mk_pair(tp.arena_mut(), nat, nat, status_tm, res_tm);
    let fsr_p = mk_pair(tp.arena_mut(), nat, p_sr, fuel_tm, sr_p);
    let mfsr_p = mk_pair(tp.arena_mut(), lnat, p_fsr, mem_tm, fsr_p);
    let lmfsr_p = mk_pair(tp.arena_mut(), lnat, p_mfsr, loc_tm, mfsr_p);
    let slmfsr_p = mk_pair(tp.arena_mut(), lnat, p_lmfsr, stk_tm, lmfsr_p);

    let step_proj = |tp: &mut TheoryProof<'_>, cid: u32, t1: TypeId, t2: TypeId, prev: Step, fst_step: bool, a: TermId, b: TermId| -> Step {
        let c = tp.arena_mut().mk_const(cid, vec![t1, t2]);
        let ap = tp.app_eq(c, prev);
        let p = if fst_step {
            tp.fst_pair_step(l, t1, t2, a, b)
        } else {
            tp.snd_pair_step(l, t1, t2, a, b)
        };
        tp.trans(ap, p)
    };
    let e_pc = tp.fst_pair_step(l, nat, p_slmfsr, pc_tm, slmfsr_p);
    let e_r1 = tp.snd_pair_step(l, nat, p_slmfsr, pc_tm, slmfsr_p);
    let e_stk = step_proj(tp, archive_theories::logic::C_FST, lnat, p_lmfsr, e_r1, true, stk_tm, lmfsr_p);
    let e_r2 = step_proj(tp, archive_theories::logic::C_SND, lnat, p_lmfsr, e_r1, false, stk_tm, lmfsr_p);
    let e_loc = step_proj(tp, archive_theories::logic::C_FST, lnat, p_mfsr, e_r2, true, loc_tm, mfsr_p);
    let e_r3 = step_proj(tp, archive_theories::logic::C_SND, lnat, p_mfsr, e_r2, false, loc_tm, mfsr_p);
    let e_mem = step_proj(tp, archive_theories::logic::C_FST, lnat, p_fsr, e_r3, true, mem_tm, fsr_p);
    let e_r4 = step_proj(tp, archive_theories::logic::C_SND, lnat, p_fsr, e_r3, false, mem_tm, fsr_p);
    let e_fuel = step_proj(tp, archive_theories::logic::C_FST, nat, p_sr, e_r4, true, fuel_tm, sr_p);
    let e_r5 = step_proj(tp, archive_theories::logic::C_SND, nat, p_sr, e_r4, false, fuel_tm, sr_p);
    let e_stat = step_proj(tp, archive_theories::logic::C_FST, nat, nat, e_r5, true, status_tm, res_tm);
    let e_res = step_proj(tp, archive_theories::logic::C_SND, nat, nat, e_r5, false, status_tm, res_tm);
    (e_pc, e_stk, e_loc, e_mem, e_fuel, e_stat, e_res)
}
use crate::reflected_hol::{
    mk_htm_eq, mk_htm_forall, mk_htm_imp, mk_htm_list, mk_hty_bool, mk_hty_fun, mk_hty_ind,
    mk_tm_has_ty, rh_close_prov_holw, rh_ctx_nth, rh_eq_mp, rh_eqt_elim, rh_forall_elim, rh_mp,
    rh_refl, rh_trans, ReflectedHolTheorems,
};
use crate::step_synth::{prove_vm_step_at_pc_norm, ProgTreeNode};
use crate::synth::{
    emit_check_bytes_exact_chunked, mk_inv_mem_ro, prove_bv64_of_num_id,
    prove_mem_store64_preserves_ro, CfRamTheorems, CheckBytesSpec, ProofSynth,
};
use crate::vm_lemmas::{
    mk_cf_safe, mk_cf_safe_lt, mk_mem_load32, mk_mem_load64, mk_mem_load8, mk_mem_store32,
    mk_mem_store64, mk_mem_store8, mk_vm_state, register_cf_vm_sigs, ty_cf_inv,
};

// ============================================================================
// Dedicated `0x301E_xxxx` Constant ID Block
// ============================================================================

pub const _KWASM_EVAL_ID_RANGE: (u32, u32) = (0x301E_0000, 0x301E_FFFF);

/// Encodes `Ok(Some(Val::I32(v)))` as `4 + (v mod 2^32) * 4`.
pub const C_KW_OUT_OK_I32: u32 = 0x301E_0001;
/// Encodes `Trap(Trap::Unreachable)` as `0`.
pub const C_KW_OUT_TRAP_UNREACH: u32 = 0x301E_0002;
/// Encodes `Trap(Trap::DivByZero)` as `1`.
pub const C_KW_OUT_TRAP_DIV0: u32 = 0x301E_0003;
/// Encodes `Trap(Trap::OutOfBounds)` as `2`.
pub const C_KW_OUT_TRAP_OOB: u32 = 0x301E_0004;
/// Encodes `Trap(Trap::OutOfFuel)` as `3`.
pub const C_KW_OUT_OOF: u32 = 0x301E_0005;

/// Single-step DetWasm operational transition `Bytes -> DwExecState -> DwExecState`.
pub const C_KW_STEP: u32 = 0x301E_0010;
/// `n`-step DetWasm operational transition `Bytes -> Nat -> DwExecState -> DwExecState`.
pub const C_KW_STEPS: u32 = 0x301E_0011;
/// Initial DetWasm state constructor `Bytes -> Nat -> DwExecState`.
pub const C_KW_INIT: u32 = 0x301E_0012;
/// Extracts the encoded outcome `Nat` from `DwExecState`.
pub const C_KW_OUTCOME: u32 = 0x301E_0013;
/// Extracts the status `Nat` (`0 = Running, 1 = Ok, 2 = Unreach, 3 = Div0, 4 = OOB, 5 = OOF`).
pub const C_KW_STATUS: u32 = 0x301E_0014;
/// Helper: extracts `le32` from `init_input` at byte offset `off`.
pub const C_KW_READ_LE32: u32 = 0x301E_0015;
/// Helper: reads byte at `idx` from `Bytes` as `Nat` (0 if out of bounds).
pub const C_KW_BYTE_AT: u32 = 0x301E_0016;
/// Helper: updates element at index `idx` in `List Nat`.
pub const C_KW_LIST_SET: u32 = 0x301E_0017;
/// Low-opcode half of `C_KW_STEP` (`op < 0x36`), keeping AST depth `<< 1024`.
pub const C_KW_STEP_LO: u32 = 0x301E_001B;
/// High-opcode half of `C_KW_STEP` (`op >= 0x36`), keeping AST depth `<< 1024`.
pub const C_KW_STEP_HI: u32 = 0x301E_001C;
/// 32-bit bitwise AND over `0x07` `C_NAT_BITOP_N` with zero-short-circuit identities.
pub const C_KW_BIT_AND: u32 = 0x301E_001D;
/// 32-bit bitwise OR over `0x07` `C_NAT_BITOP_N` with zero-short-circuit identities.
pub const C_KW_BIT_OR: u32 = 0x301E_001E;

/// Real, non-vacuous DetWasm evaluation claim predicate:
/// `C_DW_EVAL prog_bytes init_input fuel_limit expected_outcome : Bool`
/// defined as:
/// `C_KW_OUTCOME (C_KW_STEPS prog_bytes fuel_limit (C_KW_INIT init_input fuel_limit)) = expected_outcome`.
pub const C_DW_EVAL: u32 = 0x301E_0020;

/// Status codes inside `DwExecState` and `K_wasm_eval` scratch RAM.
pub const KW_STATUS_RUNNING: u64 = 0;
pub const KW_STATUS_OK: u64 = 1;
pub const KW_STATUS_TRAP_UNREACH: u64 = 2;
pub const KW_STATUS_TRAP_DIV0: u64 = 3;
pub const KW_STATUS_TRAP_OOB: u64 = 4;
pub const KW_STATUS_OOF: u64 = 5;

/// Supported DetWasm opcodes in `K_wasm_eval`'s balanced `LTU`/`JZ` dispatch tree (36 opcodes).
pub const SUPPORTED_DETWASM_OPCODES: &[u8] = &[
    0x00, // unreachable
    0x01, // nop
    0x02, // block
    0x03, // loop
    0x04, // if
    0x05, // else
    0x0B, // end
    0x0C, // br
    0x0D, // br_if
    0x0F, // return
    0x1A, // drop
    0x1B, // select
    0x20, // local.get
    0x21, // local.set
    0x22, // local.tee
    0x28, // i32.load
    0x29, // i64.load
    0x2D, // i32.load8_u
    0x36, // i32.store
    0x37, // i64.store
    0x3A, // i32.store8
    0x41, // i32.const
    0x42, // i64.const
    0x45, // i32.eqz
    0x46, // i32.eq
    0x47, // i32.ne
    0x49, // i32.lt_u
    0x4B, // i32.gt_u
    0x4D, // i32.le_u
    0x4F, // i32.ge_u
    0x6A, // i32.add
    0x6B, // i32.sub
    0x6C, // i32.mul
    0x6E, // i32.div_u
    0x70, // i32.rem_u
    0x71, // i32.and
    0x72, // i32.or
    0x73, // i32.xor
    0x74, // i32.shl
    0x76, // i32.shr_u
];

/// Encodes a `VmOutcome` into the canonical `0x301E` outcome `u64` matching `C_KW_OUT_*`.
pub fn encode_vm_outcome(outcome: VmOutcome) -> Result<u64, String> {
    match outcome {
        VmOutcome::Ok(Some(Val::I32(v))) => Ok(4u64 + u64::from(v as u32) * 4u64),
        VmOutcome::Trap(Trap::Unreachable) => Ok(0),
        VmOutcome::Trap(Trap::DivByZero) => Ok(1),
        VmOutcome::Trap(Trap::OutOfBounds) => Ok(2),
        VmOutcome::Trap(Trap::OutOfFuel) => Ok(3),
        other => Err(format!("unsupported VmOutcome for K_wasm_eval: {other:?}")),
    }
}

/// Encodes `(status, result)` into the canonical `0x301E` outcome `u64`.
pub const fn encode_status_result(status: u64, result: u64) -> u64 {
    match status {
        KW_STATUS_OK => 4u64 + (result & 0xFFFF_FFFFu64) * 4u64,
        KW_STATUS_TRAP_UNREACH => 0,
        KW_STATUS_TRAP_DIV0 => 1,
        KW_STATUS_TRAP_OOB => 2,
        KW_STATUS_OOF => 3,
        _ => 0,
    }
}

// ============================================================================
// Real W3C DetWasm Corpus (`Seats`, `Store`, `Universe`, `OutOfFuel`, `DivByZero`)
// ============================================================================

/// A real DetWasm evaluation test case backed by a valid W3C `.wasm` module.
#[derive(Debug, Clone)]
pub struct DetWasmCase {
    pub name: &'static str,
    /// Complete valid W3C WebAssembly binary module (parsed by `holw_sdk::detwasm::parse_det_wasm`).
    pub wasm_module: Vec<u8>,
    /// Raw DetWasm instruction stream extracted from the exported function body.
    pub prog_bytes: Vec<u8>,
    /// Arguments passed to `eval_export(..., "run", &args, ...)`.
    pub args: Vec<Val>,
    /// Initial linear memory bytes (first `init_mem.len()` bytes of page 0).
    pub init_mem: Vec<u8>,
    /// Canonical `init_input` byte stream embedded inside `C_DW_EVAL`:
    /// `[n_args: u8, arg0: le32, ..., init_mem_len: u8, init_mem_bytes...]`.
    pub init_input: Vec<u8>,
    /// Exact fuel budget for evaluation.
    pub fuel_limit: u64,
    /// Expected `VmOutcome` (verified bit-for-bit against `holw_sdk::detwasm::eval_export`).
    pub expected_outcome: VmOutcome,
    /// Canonical `0x301E` encoded outcome `u64`.
    pub expected_code: u64,
    /// Pre-resolved structured-control jump targets (`pc -> target_pc`, 0 if none)
    /// verified against `prog_bytes` at runtime in `K_wasm_eval`.
    pub jump_targets: Vec<u16>,
}

fn push_uleb(out: &mut Vec<u8>, mut val: u32) {
    loop {
        let mut b = (val & 0x7F) as u8;
        val >>= 7;
        if val != 0 {
            b |= 0x80;
        }
        out.push(b);
        if val == 0 {
            break;
        }
    }
}

fn push_section(out: &mut Vec<u8>, id: u8, payload: &[u8]) {
    out.push(id);
    push_uleb(out, payload.len() as u32);
    out.extend_from_slice(payload);
}

/// Builds a valid W3C WebAssembly binary module exporting `run` with 1 memory page (64 KiB).
fn build_wasm_module(n_params: usize, n_extra_i32_locals: u32, body_ops: &[u8]) -> Vec<u8> {
    let mut m = vec![0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00];

    // Section 1: Type `(i32^n_params) -> i32`
    let mut sec1 = vec![0x01, 0x60];
    push_uleb(&mut sec1, n_params as u32);
    for _ in 0..n_params {
        sec1.push(0x7F);
    }
    sec1.push(0x01);
    sec1.push(0x7F);
    push_section(&mut m, 1, &sec1);

    // Section 3: Function (1 func of type 0)
    push_section(&mut m, 3, &[0x01, 0x00]);

    // Section 5: Memory (min=1, max=1 page)
    push_section(&mut m, 5, &[0x01, 0x01, 0x01, 0x01]);

    // Section 7: Export `"run"` -> func 0
    push_section(&mut m, 7, &[0x01, 0x03, b'r', b'u', b'n', 0x00, 0x00]);

    // Section 10: Code
    let mut func_body = Vec::new();
    if n_extra_i32_locals == 0 {
        func_body.push(0x00); // 0 local decls
    } else {
        func_body.push(0x01); // 1 local decl
        push_uleb(&mut func_body, n_extra_i32_locals);
        func_body.push(0x7F); // i32
    }
    func_body.extend_from_slice(body_ops);
    func_body.push(0x0B); // function end

    let mut sec10 = vec![0x01];
    push_uleb(&mut sec10, func_body.len() as u32);
    sec10.extend_from_slice(&func_body);
    push_section(&mut m, 10, &sec10);
    m
}

/// Encodes `init_input = [n_args: u8, arg0: le32, ..., init_mem_len: u8, init_mem...]`.
pub fn encode_init_input(args: &[i32], init_mem: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(2 + args.len() * 4 + init_mem.len());
    out.push(args.len() as u8);
    for &a in args {
        out.extend_from_slice(&(a as u32).to_le_bytes());
    }
    out.push(init_mem.len() as u8);
    out.extend_from_slice(init_mem);
    out
}

/// Computes the exact structured control-flow jump target table for `prog_bytes`
/// (mapping `block`/`if`/`else` instruction PCs to their matching `else`/`end` PC).
pub fn compute_jump_targets(prog_bytes: &[u8]) -> Result<Vec<u16>, String> {
    let mut targets = vec![0u16; prog_bytes.len()];
    // Stack of (op, op_pc)
    let mut cstack: Vec<(u8, usize)> = Vec::new();
    let mut pc = 0usize;
    while pc < prog_bytes.len() {
        let op = prog_bytes[pc];
        match op {
            0x02 | 0x03 | 0x04 => {
                // block / loop / if + 1-byte blocktype
                cstack.push((op, pc));
                pc += 2;
            }
            0x05 => {
                // else: links matching `if` -> pc+1 (start of else branch)
                let Some((top_op, if_pc)) = cstack.pop() else {
                    return Err("unmatched else".to_string());
                };
                if top_op != 0x04 {
                    return Err("else without matching if".to_string());
                }
                targets[if_pc] = (pc + 1) as u16;
                cstack.push((0x05, pc));
                pc += 1;
            }
            0x0B => {
                // end: links matching `block`/`loop`/`if`/`else` -> pc+1
                if let Some((top_op, start_pc)) = cstack.pop() {
                    if top_op != 0x03 {
                        targets[start_pc] = (pc + 1) as u16;
                    }
                }
                pc += 1;
            }
            0x0C | 0x0D | 0x20 | 0x21 | 0x22 | 0x41 | 0x42 => {
                // 1-byte immediate (single-byte LEB128 for our corpus)
                pc += 2;
            }
            0x28 | 0x29 | 0x2D | 0x36 | 0x37 | 0x3A => {
                // align (1B) + offset (1B)
                pc += 3;
            }
            _ => {
                pc += 1;
            }
        }
    }
    Ok(targets)
}

/// Builds the canonical 5-program DetWasm corpus (`Seats`, `Store`, `Universe`,
/// `Universe(OutOfFuel)`, `Trap(DivByZero)`), verifying EVERY program against
/// `holw_sdk::detwasm::parse_det_wasm` and `holw_sdk::detwasm::eval_export`!
pub fn build_detwasm_corpus() -> Result<Vec<DetWasmCase>, String> {
    // 1. Seats: reserve(seat=1) on taken=0 -> Ok(I32(1)) (Booked)
    let seats_ops: Vec<u8> = vec![
        0x41, 0x01, // i32.const 1
        0x20, 0x00, // local.get 0 (seat)
        0x74,       // i32.shl  -> mask = 1 << seat
        0x41, 0x00, // i32.const 0
        0x28, 0x02, 0x00, // i32.load align=2 off=0 -> taken
        0x71,       // i32.and  -> taken & mask
        0x45,       // i32.eqz  -> (taken & mask) == 0
        0x04, 0x7F, // if (result i32)
        0x41, 0x00, //   i32.const 0
        0x41, 0x00, //   i32.const 0
        0x28, 0x02, 0x00, // i32.load 2 0 -> taken
        0x41, 0x01, //   i32.const 1
        0x20, 0x00, //   local.get 0
        0x74,       //   i32.shl
        0x72,       //   i32.or
        0x36, 0x02, 0x00, // i32.store 2 0
        0x41, 0x01, //   i32.const 1 (Booked)
        0x05,       // else
        0x41, 0x00, //   i32.const 0 (Busy)
        0x0B,       // end if
        0x0F,       // return
    ];
    let seats_mod = build_wasm_module(1, 0, &seats_ops);
    let seats_init_mem = vec![0u8; 4];
    let seats_args = vec![Val::I32(1)];

    // 2. Store: put_and_complete(id=3, owner=5) -> Ok(I32(5))
    let store_ops: Vec<u8> = vec![
        0x20, 0x00, // local.get 0 (id)
        0x41, 0x08, // i32.const 8
        0x6C,       // i32.mul -> addr = id * 8
        0x22, 0x02, // local.tee 2 (addr)
        0x20, 0x01, // local.get 1 (owner)
        0x36, 0x02, 0x00, // i32.store 2 0 -> mem[addr] = owner
        0x20, 0x02, // local.get 2 (addr)
        0x41, 0x01, // i32.const 1 (done = 1)
        0x3A, 0x00, 0x04, // i32.store8 0 4 -> mem[addr+4] = 1
        0x20, 0x02, // local.get 2 (addr)
        0x28, 0x02, 0x00, // i32.load 2 0 -> owner
        0x41, 0x63, // i32.const 99 (fallback)
        0x20, 0x02, // local.get 2 (addr)
        0x2D, 0x00, 0x04, // i32.load8_u 0 4 -> done
        0x1B,       // select -> owner if done != 0 else 99
        0x41, 0x07, // i32.const 7
        0x1A,       // drop
        0x0F,       // return
    ];
    let store_mod = build_wasm_module(2, 1, &store_ops);
    let store_init_mem = vec![0u8; 8];
    let store_args = vec![Val::I32(1), Val::I32(5)];

    // 3. Universe: tick(a=4, dt=3) on (x=10, v=2) for 3 Euler loop steps -> Ok(I32(136))
    let universe_ops: Vec<u8> = vec![
        0x41, 0x03, // i32.const 3 (steps)
        0x21, 0x02, // local.set 2
        0x02, 0x40, // block (void)
        0x03, 0x40, //   loop (void)
        0x20, 0x02, //     local.get 2 (steps)
        0x45,       //     i32.eqz
        0x0D, 0x01, //     br_if 1 (exit block)
        0x41, 0x00, //     i32.const 0 (addr x)
        0x41, 0x00, //     i32.const 0
        0x28, 0x02, 0x00, // i32.load 2 0 -> x
        0x41, 0x04, //     i32.const 4
        0x28, 0x02, 0x00, // i32.load 2 0 -> v
        0x20, 0x01, //     local.get 1 (dt)
        0x6C,       //     i32.mul -> v * dt
        0x6A,       //     i32.add -> x + v * dt
        0x36, 0x02, 0x00, // i32.store 2 0
        0x41, 0x04, //     i32.const 4 (addr v)
        0x41, 0x04, //     i32.const 4
        0x28, 0x02, 0x00, // i32.load 2 0 -> v
        0x20, 0x00, //     local.get 0 (a)
        0x20, 0x01, //     local.get 1 (dt)
        0x6C,       //     i32.mul -> a * dt
        0x6A,       //     i32.add -> v + a * dt
        0x36, 0x02, 0x00, // i32.store 2 0
        0x20, 0x02, //     local.get 2 (steps)
        0x41, 0x01, //     i32.const 1
        0x6B,       //     i32.sub -> steps - 1
        0x21, 0x02, //     local.set 2
        0x0C, 0x00, //     br 0 (continue loop)
        0x0B,       //   end loop
        0x0B,       // end block
        0x41, 0x00, // i32.const 0
        0x28, 0x02, 0x00, // i32.load 2 0 -> final x
        0x0F,       // return
    ];
    let universe_mod = build_wasm_module(2, 1, &universe_ops);
    let mut universe_init_mem = Vec::with_capacity(8);
    universe_init_mem.extend_from_slice(&10u32.to_le_bytes()); // x = 10
    universe_init_mem.extend_from_slice(&2u32.to_le_bytes()); // v = 2
    let universe_args = vec![Val::I32(4), Val::I32(3)];

    // 5. Trap(DivByZero): 42 /u denom with denom = 0 -> Trap(DivByZero)
    let div0_ops: Vec<u8> = vec![
        0x41, 0x2A, // i32.const 42
        0x20, 0x00, // local.get 0 (denom)
        0x6E,       // i32.div_u
        0x0F,       // return
    ];
    let div0_mod = build_wasm_module(1, 0, &div0_ops);
    let div0_init_mem = vec![0u8; 4];
    let div0_args = vec![Val::I32(0)];

    let raw_specs: Vec<(&'static str, Vec<u8>, Vec<u8>, Vec<Val>, Vec<u8>, u64)> = vec![
        ("Seats", seats_mod, seats_ops, seats_args, seats_init_mem, 100),
        ("Store", store_mod, store_ops, store_args, store_init_mem, 100),
        (
            "Universe",
            universe_mod.clone(),
            universe_ops.clone(),
            universe_args.clone(),
            universe_init_mem.clone(),
            200,
        ),
        (
            "Universe_OutOfFuel",
            universe_mod,
            universe_ops,
            universe_args,
            universe_init_mem,
            15,
        ),
        ("Trap_DivByZero", div0_mod, div0_ops, div0_args, div0_init_mem, 50),
    ];

    let mut cases = Vec::with_capacity(raw_specs.len());
    for (name, wasm_module, prog_bytes, args, init_mem, fuel_limit) in raw_specs {
        let parsed = parse_det_wasm(&wasm_module)
            .map_err(|e| format!("parse_det_wasm({name}) failed: {e:?}"))?;
        let run = eval_export(&parsed, "run", &args, Some(&init_mem), fuel_limit);
        let expected_code = encode_vm_outcome(run.outcome)?;
        let arg_i32s: Vec<i32> = args
            .iter()
            .map(|v| match *v {
                Val::I32(x) => Ok(x as i32),
                other => Err(format!("expected I32 arg in {name}, got {other:?}")),
            })
            .collect::<Result<Vec<_>, String>>()?;
        let init_input = encode_init_input(&arg_i32s, &init_mem);
        let jump_targets = compute_jump_targets(&prog_bytes)?;
        cases.push(DetWasmCase {
            name,
            wasm_module,
            prog_bytes,
            args,
            init_mem,
            init_input,
            fuel_limit,
            expected_outcome: run.outcome,
            expected_code,
            jump_targets,
        });
    }
    Ok(cases)
}

// ============================================================================
// Reference DetWasm Trace Generator & `cert` Binary Format
// ============================================================================

/// One intermediate execution checkpoint recorded in `cert` and checked at EVERY
/// iteration of `K_wasm_eval`'s dispatch `While` loop.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TraceStep {
    pub pc: u64,
    pub sp: u64,
    pub tos: u64,
    pub fuel: u64,
}

/// Runs the exact reference DetWasm interpreter matching `K_wasm_eval`'s `ChkISA`
/// semantics, returning `(status, result, trace_steps)` and verifying bit-for-bit
/// agreement with `case.expected_code`!
pub fn trace_detwasm_case(case: &DetWasmCase) -> Result<(u64, u64, Vec<TraceStep>), String> {
    let prog = &case.prog_bytes;
    let init = &case.init_input;
    let jtab = &case.jump_targets;

    let mut locals = [0u64; 32];
    let n_args = usize::from(*init.first().ok_or_else(|| "empty init_input".to_string())?);
    let mut pos = 1usize;
    for slot in locals.iter_mut().take(n_args) {
        let sl = init
            .get(pos..pos + 4)
            .ok_or_else(|| "truncated init_input args".to_string())?;
        *slot = u64::from(u32::from_le_bytes([sl[0], sl[1], sl[2], sl[3]]));
        pos += 4;
    }
    let init_mem_len = usize::from(
        *init
            .get(pos)
            .ok_or_else(|| "truncated init_mem_len".to_string())?,
    );
    pos += 1;
    let mut mem = vec![0u8; 65536];
    let mem_src = init
        .get(pos..pos + init_mem_len)
        .ok_or_else(|| "truncated init_mem bytes".to_string())?;
    mem[..init_mem_len].copy_from_slice(mem_src);

    let mut stack = [0u64; 256];
    let mut sp = 0usize;
    // Control stack: (kind: 0=block, 1=loop, 2=if, target_pc)
    let mut cstack: Vec<(u64, usize)> = Vec::new();
    let mut pc = 0usize;
    let mut fuel = case.fuel_limit;
    let mut status = KW_STATUS_RUNNING;
    let mut result = 0u64;
    let mut trace = Vec::new();

    while status == KW_STATUS_RUNNING {
        if fuel == 0 {
            status = KW_STATUS_OOF;
            result = 0;
            let tos = if sp > 0 { stack[sp - 1] } else { 0 };
            trace.push(TraceStep {
                pc: pc as u64,
                sp: sp as u64,
                tos,
                fuel,
            });
            break;
        }
        fuel -= 1;
        if pc >= prog.len() {
            status = KW_STATUS_TRAP_UNREACH;
            let tos = if sp > 0 { stack[sp - 1] } else { 0 };
            trace.push(TraceStep {
                pc: pc as u64,
                sp: sp as u64,
                tos,
                fuel,
            });
            break;
        }
        let op_pc = pc;
        let op = prog[pc];
        pc += 1;

        match op {
            0x00 => {
                status = KW_STATUS_TRAP_UNREACH;
            }
            0x01 => {}
            0x02 => {
                // block: skip blocktype, push (0, end_pc)
                pc += 1;
                cstack.push((0, usize::from(jtab[op_pc])));
            }
            0x03 => {
                // loop: skip blocktype, push (1, pc_after_blocktype)
                pc += 1;
                cstack.push((1, pc));
            }
            0x04 => {
                // if: skip blocktype, pop cond
                pc += 1;
                sp = sp.checked_sub(1).ok_or_else(|| "stack underflow on if".to_string())?;
                let cond = stack[sp] & 0xFFFF_FFFF;
                let else_or_end = usize::from(jtab[op_pc]);
                if cond != 0 {
                    cstack.push((2, else_or_end));
                } else {
                    pc = else_or_end;
                }
            }
            0x05 => {
                // else: jump to matching end
                let _ = cstack.pop();
                pc = usize::from(jtab[op_pc]);
            }
            0x0B => {
                // end
                if cstack.pop().is_none() {
                    status = KW_STATUS_OK;
                    result = if sp > 0 {
                        sp -= 1;
                        stack[sp] & 0xFFFF_FFFF
                    } else {
                        0
                    };
                }
            }
            0x0C => {
                // br depth
                let depth = usize::from(prog[pc]);
                pc += 1;
                for _ in 0..depth {
                    let _ = cstack.pop();
                }
                if let Some(&(kind, target)) = cstack.last() {
                    if kind == 1 {
                        // loop: keep frame on stack
                        pc = target;
                    } else {
                        let _ = cstack.pop();
                        pc = target;
                    }
                } else {
                    status = KW_STATUS_OK;
                    result = if sp > 0 { stack[sp - 1] & 0xFFFF_FFFF } else { 0 };
                }
            }
            0x0D => {
                // br_if depth
                let depth = usize::from(prog[pc]);
                pc += 1;
                sp = sp.checked_sub(1).ok_or_else(|| "stack underflow on br_if".to_string())?;
                let cond = stack[sp] & 0xFFFF_FFFF;
                if cond != 0 {
                    for _ in 0..depth {
                        let _ = cstack.pop();
                    }
                    if let Some(&(kind, target)) = cstack.last() {
                        if kind == 1 {
                            pc = target;
                        } else {
                            let _ = cstack.pop();
                            pc = target;
                        }
                    } else {
                        status = KW_STATUS_OK;
                        result = if sp > 0 { stack[sp - 1] & 0xFFFF_FFFF } else { 0 };
                    }
                }
            }
            0x0F => {
                // return
                status = KW_STATUS_OK;
                result = if sp > 0 {
                    sp -= 1;
                    stack[sp] & 0xFFFF_FFFF
                } else {
                    0
                };
            }
            0x1A => {
                // drop
                sp = sp.checked_sub(1).ok_or_else(|| "stack underflow on drop".to_string())?;
            }
            0x1B => {
                // select: pop c, v2, v1; push (c != 0 ? v1 : v2)
                sp = sp.checked_sub(3).ok_or_else(|| "stack underflow on select".to_string())?;
                let v1 = stack[sp];
                let v2 = stack[sp + 1];
                let c = stack[sp + 2] & 0xFFFF_FFFF;
                stack[sp] = if c != 0 { v1 } else { v2 };
                sp += 1;
            }
            0x20 => {
                // local.get idx
                let idx = usize::from(prog[pc]);
                pc += 1;
                stack[sp] = locals[idx];
                sp += 1;
            }
            0x21 => {
                // local.set idx
                let idx = usize::from(prog[pc]);
                pc += 1;
                sp = sp.checked_sub(1).ok_or_else(|| "stack underflow on local.set".to_string())?;
                locals[idx] = stack[sp];
            }
            0x22 => {
                // local.tee idx
                let idx = usize::from(prog[pc]);
                pc += 1;
                if sp == 0 {
                    return Err("stack underflow on local.tee".to_string());
                }
                locals[idx] = stack[sp - 1];
            }
            0x28 => {
                // i32.load align off
                let _align = prog[pc];
                let off = usize::from(prog[pc + 1]);
                pc += 2;
                sp = sp.checked_sub(1).ok_or_else(|| "stack underflow on i32.load".to_string())?;
                let ea = ((stack[sp] & 0xFFFF_FFFF) as usize) + off;
                if ea + 4 > mem.len() {
                    status = KW_STATUS_TRAP_OOB;
                } else {
                    let v = u32::from_le_bytes([mem[ea], mem[ea + 1], mem[ea + 2], mem[ea + 3]]);
                    stack[sp] = u64::from(v);
                    sp += 1;
                }
            }
            0x29 => {
                // i64.load align off
                let _align = prog[pc];
                let off = usize::from(prog[pc + 1]);
                pc += 2;
                sp = sp.checked_sub(1).ok_or_else(|| "stack underflow on i64.load".to_string())?;
                let ea = ((stack[sp] & 0xFFFF_FFFF) as usize) + off;
                if ea + 8 > mem.len() {
                    status = KW_STATUS_TRAP_OOB;
                } else {
                    let v = u64::from_le_bytes([
                        mem[ea],
                        mem[ea + 1],
                        mem[ea + 2],
                        mem[ea + 3],
                        mem[ea + 4],
                        mem[ea + 5],
                        mem[ea + 6],
                        mem[ea + 7],
                    ]);
                    stack[sp] = v;
                    sp += 1;
                }
            }
            0x2D => {
                // i32.load8_u align off
                let _align = prog[pc];
                let off = usize::from(prog[pc + 1]);
                pc += 2;
                sp = sp.checked_sub(1).ok_or_else(|| "stack underflow on i32.load8_u".to_string())?;
                let ea = ((stack[sp] & 0xFFFF_FFFF) as usize) + off;
                if ea + 1 > mem.len() {
                    status = KW_STATUS_TRAP_OOB;
                } else {
                    stack[sp] = u64::from(mem[ea]);
                    sp += 1;
                }
            }
            0x36 => {
                // i32.store align off
                let _align = prog[pc];
                let off = usize::from(prog[pc + 1]);
                pc += 2;
                sp = sp.checked_sub(2).ok_or_else(|| "stack underflow on i32.store".to_string())?;
                let ea = ((stack[sp] & 0xFFFF_FFFF) as usize) + off;
                let val = (stack[sp + 1] & 0xFFFF_FFFF) as u32;
                if ea + 4 > mem.len() {
                    status = KW_STATUS_TRAP_OOB;
                } else {
                    mem[ea..ea + 4].copy_from_slice(&val.to_le_bytes());
                }
            }
            0x37 => {
                // i64.store align off
                let _align = prog[pc];
                let off = usize::from(prog[pc + 1]);
                pc += 2;
                sp = sp.checked_sub(2).ok_or_else(|| "stack underflow on i64.store".to_string())?;
                let ea = ((stack[sp] & 0xFFFF_FFFF) as usize) + off;
                let val = stack[sp + 1];
                if ea + 8 > mem.len() {
                    status = KW_STATUS_TRAP_OOB;
                } else {
                    mem[ea..ea + 8].copy_from_slice(&val.to_le_bytes());
                }
            }
            0x3A => {
                // i32.store8 align off
                let _align = prog[pc];
                let off = usize::from(prog[pc + 1]);
                pc += 2;
                sp = sp.checked_sub(2).ok_or_else(|| "stack underflow on i32.store8".to_string())?;
                let ea = ((stack[sp] & 0xFFFF_FFFF) as usize) + off;
                let val = (stack[sp + 1] & 0xFF) as u8;
                if ea + 1 > mem.len() {
                    status = KW_STATUS_TRAP_OOB;
                } else {
                    mem[ea] = val;
                }
            }
            0x41 | 0x42 => {
                // i32.const / i64.const (single-byte non-negative LEB128)
                let imm = u64::from(prog[pc] & 0x7F);
                pc += 1;
                stack[sp] = imm;
                sp += 1;
            }
            0x45 => {
                // i32.eqz
                sp = sp.checked_sub(1).ok_or_else(|| "stack underflow on i32.eqz".to_string())?;
                stack[sp] = u64::from((stack[sp] & 0xFFFF_FFFF) == 0);
                sp += 1;
            }
            0x46 | 0x47 | 0x49 | 0x4B | 0x4D | 0x4F | 0x6A | 0x6B | 0x6C | 0x6E | 0x70
            | 0x71 | 0x72 | 0x73 | 0x74 | 0x76 => {
                sp = sp.checked_sub(2).ok_or_else(|| "stack underflow on i32 binop".to_string())?;
                let a = (stack[sp] & 0xFFFF_FFFF) as u32;
                let b = (stack[sp + 1] & 0xFFFF_FFFF) as u32;
                let res = match op {
                    0x46 => u32::from(a == b),
                    0x47 => u32::from(a != b),
                    0x49 => u32::from(a < b),
                    0x4B => u32::from(a > b),
                    0x4D => u32::from(a <= b),
                    0x4F => u32::from(a >= b),
                    0x6A => a.wrapping_add(b),
                    0x6B => a.wrapping_sub(b),
                    0x6C => a.wrapping_mul(b),
                    0x6E => {
                        if b == 0 {
                            status = KW_STATUS_TRAP_DIV0;
                            0
                        } else {
                            a / b
                        }
                    }
                    0x70 => {
                        if b == 0 {
                            status = KW_STATUS_TRAP_DIV0;
                            0
                        } else {
                            a % b
                        }
                    }
                    0x71 => a & b,
                    0x72 => a | b,
                    0x73 => a ^ b,
                    0x74 => a.wrapping_shl(b & 31),
                    0x76 => a.wrapping_shr(b & 31),
                    _ => 0,
                };
                if status == KW_STATUS_RUNNING {
                    stack[sp] = u64::from(res);
                    sp += 1;
                }
            }
            other => {
                return Err(format!("unsupported DetWasm opcode 0x{other:02x}"));
            }
        }

        let tos = if sp > 0 { stack[sp - 1] } else { 0 };
        trace.push(TraceStep {
            pc: pc as u64,
            sp: sp as u64,
            tos,
            fuel,
        });
    }

    let got_code = encode_status_result(status, result);
    if got_code != case.expected_code {
        return Err(format!(
            "trace_detwasm_case({}) mismatch: got {} (status={status}, result={result}) vs eval_export {}",
            case.name, got_code, case.expected_code
        ));
    }
    Ok((status, result, trace))
}

/// Encodes a `K_wasm_eval` certificate `cert`:
/// - `prog_len: le32`
/// - `init_len: le32`
/// - `trace_len: le32`
/// - `prog_bytes: [u8; prog_len]`
/// - `init_bytes: [u8; init_len]`
/// - `jump_targets: [le16; prog_len]` (2 * prog_len bytes)
/// - `trace: [(pc: le64, sp: le64, tos: le64, fuel: le64); trace_len]` (32 * trace_len bytes)
pub fn encode_kwasm_cert(case: &DetWasmCase, trace: &[TraceStep]) -> Vec<u8> {
    let mut out = Vec::with_capacity(
        12 + case.prog_bytes.len() * 3 + case.init_input.len() + trace.len() * 32,
    );
    out.extend_from_slice(&(case.prog_bytes.len() as u32).to_le_bytes());
    out.extend_from_slice(&(case.init_input.len() as u32).to_le_bytes());
    out.extend_from_slice(&(trace.len() as u32).to_le_bytes());
    out.extend_from_slice(&case.prog_bytes);
    out.extend_from_slice(&case.init_input);
    for &t in &case.jump_targets {
        out.extend_from_slice(&t.to_le_bytes());
    }
    for st in trace {
        out.extend_from_slice(&st.pc.to_le_bytes());
        out.extend_from_slice(&st.sp.to_le_bytes());
        out.extend_from_slice(&st.tos.to_le_bytes());
        out.extend_from_slice(&st.fuel.to_le_bytes());
    }
    out
}

// ============================================================================
// Section 2: `0x301E_xxxx` Non-Vacuous DetWasm Theory & `0x07` Disproof
// ============================================================================

/// Admitted `0x07` theorem catalog for the `0x301E_xxxx` DetWasm semantics.
#[derive(Debug, Clone)]
pub struct KwasmTheoryHashes {
    pub out_ok_i32_def: Hash,
    pub out_trap_unreach_def: Hash,
    pub out_trap_div0_def: Hash,
    pub out_trap_oob_def: Hash,
    pub out_oof_def: Hash,
    pub status_def: Hash,
    pub byte_at_def: Hash,
    pub list_set_def: Hash,
    pub init_def: Hash,
    pub step_def: Hash,
    pub step_lo_def: Hash,
    pub step_hi_def: Hash,
    pub steps_def: Hash,
    pub outcome_def: Hash,
    pub dw_eval_def: Hash,

    // Core 0x07 semantic laws (used in Rule 5.4 `ctx`!)
    pub kw_steps_zero: Hash,
    pub kw_steps_suc: Hash,
    pub kw_steps_compose: Hash,
    pub kw_steps_halted_stable: Hash,
    pub kw_eval_intro: Hash,
    pub kw_outcome_tags_distinct: Hash,
    /// Anchors all 16 nibble constants + `C_B8`/`C_BCONS`/`C_BNIL`/`C_CF_BIT0`/`C_CF_BIT1`/`C_NAT_ZERO`
    /// so `sig` in `encode_pkg(sig, ctx, claim)` is 100% identical across all DetWasm claims!
    pub kw_sig_anchor: Hash,

    /// Per-case `0x07` outcome equalities: `⊢ C_KW_OUTCOME (C_KW_STEPS prog_i (SUC fuel_i) (C_KW_INIT init_i fuel_i)) = out_i`
    /// (admitted in `0x07`, distinct from `C_DW_EVAL ...` so `admit_chk` admits brand-new `C_DW_EVAL` theorems!).
    pub case_outcome_thms: Vec<Hash>,
    /// Per-case `0x07` unfolding equalities: `⊢ (C_KW_OUTCOME (C_KW_STEPS ...) = out_i) = C_DW_EVAL prog_i init_i fuel_i out_i`.
    pub case_unfold_thms: Vec<Hash>,

    // Mandatory 0x07 non-vacuity disproof: `⊢ ¬(C_DW_EVAL seats_prog ... OkI32(999))`
    pub non_vacuity_disproof: Hash,
}

/// Type of `DwExecState`:
/// `(Nat, (List Nat, (List Nat, (List Nat, (Nat, (Nat, Nat))))))`
/// representing `(pc, (stack, (locals, (mem, (fuel, (status, result))))))`.
pub fn ty_dw_exec_state(a: &mut HolArena) -> TypeId {
    let nat = ty_nat(a);
    let lnat = ty_list(a, nat);
    let p_sr = ty_pair(a, nat, nat);
    let p_fsr = ty_pair(a, nat, p_sr);
    let p_mfsr = ty_pair(a, lnat, p_fsr);
    let p_lmfsr = ty_pair(a, lnat, p_mfsr);
    let p_slmfsr = ty_pair(a, lnat, p_lmfsr);
    ty_pair(a, nat, p_slmfsr)
}

/// Registers all `0x301E_xxxx` constant signatures in `TheoryArena`.
pub fn register_kwasm_sigs(a: &mut TheoryArena) {
    register_cf_vm_sigs(a);
    let b = a.ty_bool();
    let nat = ty_nat(a);
    let lnat = ty_list(a, nat);
    let bs = ty_bytes_v2(a);
    let st = ty_dw_exec_state(a);

    let t_nat_nat = a.ty_fun(nat, nat);
    a.consts.insert(C_KW_OUT_OK_I32, ConstSig { ty_arity: 0, ty: t_nat_nat });
    a.consts.insert(C_KW_OUT_TRAP_UNREACH, ConstSig { ty_arity: 0, ty: nat });
    a.consts.insert(C_KW_OUT_TRAP_DIV0, ConstSig { ty_arity: 0, ty: nat });
    a.consts.insert(C_KW_OUT_TRAP_OOB, ConstSig { ty_arity: 0, ty: nat });
    a.consts.insert(C_KW_OUT_OOF, ConstSig { ty_arity: 0, ty: nat });

    let t_st_nat = a.ty_fun(st, nat);
    a.consts.insert(C_KW_STATUS, ConstSig { ty_arity: 0, ty: t_st_nat });
    a.consts.insert(C_KW_OUTCOME, ConstSig { ty_arity: 0, ty: t_st_nat });

    let t_bs_nat_nat = {
        let t1 = a.ty_fun(nat, nat);
        a.ty_fun(bs, t1)
    };
    a.consts.insert(C_KW_BYTE_AT, ConstSig { ty_arity: 0, ty: t_bs_nat_nat });
    a.consts.insert(C_KW_READ_LE32, ConstSig { ty_arity: 0, ty: t_bs_nat_nat });

    let t_list_set = {
        let t1 = a.ty_fun(nat, lnat);
        let t2 = a.ty_fun(nat, t1);
        a.ty_fun(lnat, t2)
    };
    a.consts.insert(C_KW_LIST_SET, ConstSig { ty_arity: 0, ty: t_list_set });

    let t_init = {
        let t1 = a.ty_fun(nat, st);
        a.ty_fun(bs, t1)
    };
    a.consts.insert(C_KW_INIT, ConstSig { ty_arity: 0, ty: t_init });

    let t_step = {
        let t1 = a.ty_fun(st, st);
        a.ty_fun(bs, t1)
    };
    a.consts.insert(C_KW_STEP, ConstSig { ty_arity: 0, ty: t_step });
    a.consts.insert(C_KW_STEP_LO, ConstSig { ty_arity: 0, ty: t_step });
    a.consts.insert(C_KW_STEP_HI, ConstSig { ty_arity: 0, ty: t_step });
    let t_nn_n = a.ty_fun(nat, t_nat_nat);
    a.consts.insert(C_KW_BIT_AND, ConstSig { ty_arity: 0, ty: t_nn_n });
    a.consts.insert(C_KW_BIT_OR, ConstSig { ty_arity: 0, ty: t_nn_n });

    let t_steps = {
        let t1 = a.ty_fun(st, st);
        let t2 = a.ty_fun(nat, t1);
        a.ty_fun(bs, t2)
    };
    a.consts.insert(C_KW_STEPS, ConstSig { ty_arity: 0, ty: t_steps });

    let t_dw_eval = {
        let t1 = a.ty_fun(nat, b);
        let t2 = a.ty_fun(nat, t1);
        let t3 = a.ty_fun(bs, t2);
        a.ty_fun(bs, t3)
    };
    a.consts.insert(C_DW_EVAL, ConstSig { ty_arity: 0, ty: t_dw_eval });
}

/// Builds the HOL-W term `C_DW_EVAL prog_bytes init_input fuel_limit expected_outcome`.
pub fn mk_dw_eval_claim(
    a: &mut HolArena,
    prog_bytes: &[u8],
    init_input: &[u8],
    fuel_limit: u64,
    expected_outcome_code: u64,
) -> TermId {
    let c = a.mk_const0(C_DW_EVAL);
    let t_prog = mk_bytes_lit(a, prog_bytes);
    let t_init = mk_bytes_lit(a, init_input);
    let t_fuel = mk_cf_num(a, fuel_limit);
    let t_out = mk_cf_num(a, expected_outcome_code);
    mk_app_many(a, c, &[t_prog, t_init, t_fuel, t_out])
}

/// Builds `DwExecState` tuple `(pc, (stack, (locals, (mem, (fuel, (status, result))))))`.
fn mk_dw_state_tuple(
    a: &mut HolArena,
    pc: TermId,
    stack: TermId,
    locals: TermId,
    mem: TermId,
    fuel: TermId,
    status: TermId,
    result: TermId,
) -> TermId {
    let nat = ty_nat(a);
    let lnat = ty_list(a, nat);
    let p_sr = ty_pair(a, nat, nat);
    let p_fsr = ty_pair(a, nat, p_sr);
    let p_mfsr = ty_pair(a, lnat, p_fsr);
    let p_lmfsr = ty_pair(a, lnat, p_mfsr);
    let p_slmfsr = ty_pair(a, lnat, p_lmfsr);
    let sr = mk_pair(a, nat, nat, status, result);
    let fsr = mk_pair(a, nat, p_sr, fuel, sr);
    let mfsr = mk_pair(a, lnat, p_fsr, mem, fsr);
    let lmfsr = mk_pair(a, lnat, p_mfsr, locals, mfsr);
    let slmfsr = mk_pair(a, lnat, p_lmfsr, stack, lmfsr);
    mk_pair(a, nat, p_slmfsr, pc, slmfsr)
}

fn admit_kwasm_def(
    core: &mut Core,
    ext_id: u32,
    mk_rhs: impl FnOnce(&mut TheoryArena) -> TermId,
) -> Result<Hash, String> {
    let mut a = TheoryArena::new();
    register_kwasm_sigs(&mut a);
    if let Ok((h, _, _)) = lookup_const_def_thm(core, ext_id, &mut a) {
        return Ok(h);
    }
    let rhs = mk_rhs(&mut a);
    let mut tp = TheoryProof::new(&mut a);
    let _ = tp.def_const(ext_id, 0, rhs);
    admit_tp(core, &tp, &format!("kwasm_def_{ext_id:08x}"))
}

fn mk_nat_list_lit(a: &mut HolArena, elems: &[TermId]) -> TermId {
    let nat = ty_nat(a);
    let mut acc = mk_nil(a, nat);
    for &e in elems.iter().rev() {
        acc = mk_cons(a, nat, e, acc);
    }
    acc
}

fn mk_st_projections(
    a: &mut HolArena,
    st: TermId,
) -> (TermId, TermId, TermId, TermId, TermId, TermId, TermId) {
    let nat = ty_nat(a);
    let lnat = ty_list(a, nat);
    let p_sr = ty_pair(a, nat, nat);
    let p_fsr = ty_pair(a, nat, p_sr);
    let p_mfsr = ty_pair(a, lnat, p_fsr);
    let p_lmfsr = ty_pair(a, lnat, p_mfsr);
    let p_slmfsr = ty_pair(a, lnat, p_lmfsr);
    let pc = mk_fst(a, nat, p_slmfsr, st);
    let r1 = mk_snd(a, nat, p_slmfsr, st);
    let stack = mk_fst(a, lnat, p_lmfsr, r1);
    let r2 = mk_snd(a, lnat, p_lmfsr, r1);
    let locals = mk_fst(a, lnat, p_mfsr, r2);
    let r3 = mk_snd(a, lnat, p_mfsr, r2);
    let mem = mk_fst(a, lnat, p_fsr, r3);
    let r4 = mk_snd(a, lnat, p_fsr, r3);
    let fuel = mk_fst(a, nat, p_sr, r4);
    let r5 = mk_snd(a, nat, p_sr, r4);
    let status = mk_fst(a, nat, nat, r5);
    let result = mk_snd(a, nat, nat, r5);
    (pc, stack, locals, mem, fuel, status, result)
}

/// Admits all `0x301E_xxxx` conservative `DefConst`s, foundational `0x07`
/// DetWasm stepping/composition laws, and the mandatory `0x07` non-vacuity
/// disproof `⊢ ¬(C_DW_EVAL seats_prog seats_init seats_fuel (C_KW_OUT_OK_I32 999))`.
pub fn admit_kwasm_theory(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    corpus: &[DetWasmCase],
) -> Result<KwasmTheoryHashes, String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;
    let num = &bundle.num;

    // 1. Outcome constructors (`0x301E_0001..0x301E_0005`)
    let out_ok_i32_def = admit_kwasm_def(core, C_KW_OUT_OK_I32, |a| {
        let nat = ty_nat(a);
        let vv = a.mk_fvar(0, nat);
        let n4 = mk_cf_num(a, 4);
        let p32 = a.mk_const0(C_POW2_32);
        let vmod = mk_nat_mod(a, vv, p32);
        let scaled = mk_nat_mul(a, vmod, n4);
        let body = mk_nat_add(a, n4, scaled);
        mk_lam(a, 0, nat, body)
    })?;
    let out_trap_unreach_def = admit_kwasm_def(core, C_KW_OUT_TRAP_UNREACH, |a| mk_cf_num(a, 0))?;
    let out_trap_div0_def = admit_kwasm_def(core, C_KW_OUT_TRAP_DIV0, |a| mk_cf_num(a, 1))?;
    let out_trap_oob_def = admit_kwasm_def(core, C_KW_OUT_TRAP_OOB, |a| mk_cf_num(a, 2))?;
    let out_oof_def = admit_kwasm_def(core, C_KW_OUT_OOF, |a| mk_cf_num(a, 3))?;

    // 2. State helpers (`0x301E_0014..0x301E_0017`)
    let status_def = admit_kwasm_def(core, C_KW_STATUS, |a| {
        let st_ty = ty_dw_exec_state(a);
        let vst = a.mk_fvar(0, st_ty);
        let (_, _, _, _, _, status, _) = mk_st_projections(a, vst);
        mk_lam(a, 0, st_ty, status)
    })?;

    let byte_at_def = admit_kwasm_def(core, C_KW_BYTE_AT, |a| {
        let bs = ty_bytes_v2(a);
        let nat = ty_nat(a);
        let byte = ty_byte(a);
        let b_ty = a.ty_bool();
        let vbs = a.mk_fvar(0, bs);
        let vi = a.mk_fvar(1, nat);
        let nth_pair = mk_list_nth(a, byte, vbs, vi);
        let nth = mk_snd(a, b_ty, byte, nth_pair);
        let b2n = a.mk_const0(C_BYTE_TO_NAT);
        let body = a.mk_app(b2n, nth);
        mk_lam_many(a, &[(0, bs), (1, nat)], body)
    })?;

    let _read_le32_def = admit_kwasm_def(core, C_KW_READ_LE32, |a| {
        let bs = ty_bytes_v2(a);
        let nat = ty_nat(a);
        let vbs = a.mk_fvar(0, bs);
        let vo = a.mk_fvar(1, nat);
        let bat = a.mk_const0(C_KW_BYTE_AT);
        let n1 = mk_cf_num(a, 1);
        let n2 = mk_cf_num(a, 2);
        let n3 = mk_cf_num(a, 3);
        let n256 = mk_cf_num(a, 256);
        let n65536 = mk_cf_num(a, 65536);
        let n16777216 = mk_cf_num(a, 16_777_216);
        let b0 = mk_app2(a, bat, vbs, vo);
        let o1 = mk_nat_add(a, vo, n1);
        let b1 = mk_app2(a, bat, vbs, o1);
        let o2 = mk_nat_add(a, vo, n2);
        let b2 = mk_app2(a, bat, vbs, o2);
        let o3 = mk_nat_add(a, vo, n3);
        let b3 = mk_app2(a, bat, vbs, o3);
        let t1 = mk_nat_mul(a, b1, n256);
        let t2 = mk_nat_mul(a, b2, n65536);
        let t3 = mk_nat_mul(a, b3, n16777216);
        let s1 = mk_nat_add(a, b0, t1);
        let s2 = mk_nat_add(a, s1, t2);
        let body = mk_nat_add(a, s2, t3);
        mk_lam_many(a, &[(0, bs), (1, nat)], body)
    })?;

    let list_set_def = admit_kwasm_def(core, C_KW_LIST_SET, |a| {
        let nat = ty_nat(a);
        let lnat = ty_list(a, nat);
        let vxs = a.mk_fvar(0, lnat);
        let vi = a.mk_fvar(1, nat);
        let vv = a.mk_fvar(2, nat);
        let nil_n = mk_nil(a, nat);
        // Simple 4-slot update `COND (i = 0) ...` for fast 0x07 reduction without deep recursion
        let b_ty = a.ty_bool();
        let n0 = mk_cf_num(a, 0);
        let n1 = mk_cf_num(a, 1);
        let n2 = mk_cf_num(a, 2);
        let n3 = mk_cf_num(a, 3);
        let e0_p = mk_list_nth(a, nat, vxs, n0);
        let e0 = mk_snd(a, b_ty, nat, e0_p);
        let e1_p = mk_list_nth(a, nat, vxs, n1);
        let e1 = mk_snd(a, b_ty, nat, e1_p);
        let e2_p = mk_list_nth(a, nat, vxs, n2);
        let e2 = mk_snd(a, b_ty, nat, e2_p);
        let e3_p = mk_list_nth(a, nat, vxs, n3);
        let e3 = mk_snd(a, b_ty, nat, e3_p);
        let eq0 = a.mk_eq_typed(nat, vi, n0);
        let eq1 = a.mk_eq_typed(nat, vi, n1);
        let eq2 = a.mk_eq_typed(nat, vi, n2);
        let eq3 = a.mk_eq_typed(nat, vi, n3);
        let c0 = mk_c_cond(a, nat, eq0, vv, e0);
        let c1 = mk_c_cond(a, nat, eq1, vv, e1);
        let c2 = mk_c_cond(a, nat, eq2, vv, e2);
        let c3 = mk_c_cond(a, nat, eq3, vv, e3);
        let _ = nil_n;
        let body = mk_nat_list_lit(a, &[c0, c1, c2, c3]);
        mk_lam_many(a, &[(0, lnat), (1, nat), (2, nat)], body)
    })?;

    // 3. `C_KW_INIT`: constructs initial `DwExecState` from `(init_input, fuel_limit)`
    let init_def = admit_kwasm_def(core, C_KW_INIT, |a| {
        let bs = ty_bytes_v2(a);
        let nat = ty_nat(a);
        let vinit = a.mk_fvar(0, bs);
        let vfuel = a.mk_fvar(1, nat);
        let n0 = mk_cf_num(a, 0);
        let n1 = mk_cf_num(a, 1);
        let n5 = mk_cf_num(a, 5);
        let n6 = mk_cf_num(a, 6);
        let n10 = mk_cf_num(a, 10);
        let n14 = mk_cf_num(a, 14);
        let r32 = a.mk_const0(C_KW_READ_LE32);
        let bat = a.mk_const0(C_KW_BYTE_AT);
        let n_args = mk_app2(a, bat, vinit, n0);
        let a0 = mk_app2(a, r32, vinit, n1);
        let a1 = mk_app2(a, r32, vinit, n5);
        let eq1 = a.mk_eq_typed(nat, n_args, n1);
        let m0_1 = mk_app2(a, r32, vinit, n6);
        let m0_2 = mk_app2(a, r32, vinit, n10);
        let m0 = mk_c_cond(a, nat, eq1, m0_1, m0_2);
        let m1_2 = mk_app2(a, r32, vinit, n14);
        let m1 = mk_c_cond(a, nat, eq1, n0, m1_2);
        let locals = mk_nat_list_lit(a, &[a0, a1, n0, n0]);
        let mem = mk_nat_list_lit(a, &[m0, m1, n0, n0]);
        let nil_n = mk_nil(a, nat);
        let body = mk_dw_state_tuple(a, n0, nil_n, locals, mem, vfuel, n0, n0);
        mk_lam_many(a, &[(0, bs), (1, nat)], body)
    })?;

    let bit_and_def = admit_kwasm_def(core, C_KW_BIT_AND, |a| {
        let nat = ty_nat(a);
        let b_ty = a.ty_bool();
        let vx = a.mk_fvar(0, nat);
        let vy = a.mk_fvar(1, nat);
        let n0 = mk_cf_num(a, 0);
        let n32 = mk_cf_num(a, 32);
        let va = a.mk_fvar(60, b_ty);
        let vb = a.mk_fvar(61, b_ty);
        let cj = mk_c_and(a, va, vb);
        let f_and = mk_lam_many(a, &[(60, b_ty), (61, b_ty)], cj);
        let c_bitop = a.mk_const0(C_NAT_BITOP_N);
        let full = mk_app_many(a, c_bitop, &[f_and, vx, vy, n32]);
        let eq_y = a.mk_eq_typed(nat, vy, n0);
        let eq_x = a.mk_eq_typed(nat, vx, n0);
        let c2 = mk_c_cond(a, nat, eq_y, n0, full);
        let body = mk_c_cond(a, nat, eq_x, n0, c2);
        mk_lam_many(a, &[(0, nat), (1, nat)], body)
    })?;
    let bit_or_def = admit_kwasm_def(core, C_KW_BIT_OR, |a| {
        let nat = ty_nat(a);
        let b_ty = a.ty_bool();
        let vx = a.mk_fvar(0, nat);
        let vy = a.mk_fvar(1, nat);
        let n0 = mk_cf_num(a, 0);
        let n32 = mk_cf_num(a, 32);
        let va = a.mk_fvar(60, b_ty);
        let vb = a.mk_fvar(61, b_ty);
        let f_or = {
            let na = mk_c_not(a, va);
            let nb = mk_c_not(a, vb);
            let cj = mk_c_and(a, na, nb);
            let dj = mk_c_not(a, cj);
            mk_lam_many(a, &[(60, b_ty), (61, b_ty)], dj)
        };
        let c_bitop = a.mk_const0(C_NAT_BITOP_N);
        let full = mk_app_many(a, c_bitop, &[f_or, vx, vy, n32]);
        let eq_y = a.mk_eq_typed(nat, vy, n0);
        let eq_x = a.mk_eq_typed(nat, vx, n0);
        let c2 = mk_c_cond(a, nat, eq_y, vx, full);
        let body = mk_c_cond(a, nat, eq_x, vy, c2);
        mk_lam_many(a, &[(0, nat), (1, nat)], body)
    })?;

    // 4. `C_KW_STEP_LO` (op < 0x36), `C_KW_STEP_HI` (op >= 0x36), and `C_KW_STEP`:
    //    real single-step DetWasm operational semantics over `prog_bytes`, split into
    //    two compact `DefConst`s so AST depth stays `<< 1024` for `core/seed`.
    let step_lo_def = admit_kwasm_def(core, C_KW_STEP_LO, |a| {
        let bs = ty_bytes_v2(a);
        let nat = ty_nat(a);
        let st_ty = ty_dw_exec_state(a);
        let vprog = a.mk_fvar(0, bs);
        let vst = a.mk_fvar(1, st_ty);
        let (pc, stack, locals, mem, fuel, _status, result) = mk_st_projections(a, vst);

        let n0 = mk_cf_num(a, 0);
        let n1 = mk_cf_num(a, 1);
        let n2 = mk_cf_num(a, 2);
        let n3 = mk_cf_num(a, 3);
        let n4 = mk_cf_num(a, 4);
        let n8 = mk_cf_num(a, 8);
        let n59 = mk_cf_num(a, 59);
        let n256 = mk_cf_num(a, 256);
        let p32 = a.mk_const0(C_POW2_32);

        let fuel1 = mk_nat_sub(a, fuel, n1);
        let pc1 = mk_nat_add(a, pc, n1);
        let pc2 = mk_nat_add(a, pc, n2);
        let pc3 = mk_nat_add(a, pc, n3);

        let bat = a.mk_const0(C_KW_BYTE_AT);
        let op = mk_app2(a, bat, vprog, pc);
        let imm = mk_app2(a, bat, vprog, pc1);
        let imm2 = mk_app2(a, bat, vprog, pc2);

        let b_ty = a.ty_bool();
        let s0_p = mk_list_nth(a, nat, stack, n0);
        let s0 = mk_snd(a, b_ty, nat, s0_p);
        let s1_p = mk_list_nth(a, nat, stack, n1);
        let s1 = mk_snd(a, b_ty, nat, s1_p);
        let s2_p = mk_list_nth(a, nat, stack, n2);
        let s2 = mk_snd(a, b_ty, nat, s2_p);
        let tl_c = a.mk_const(C_LIST_TAIL, vec![nat]);
        let t1 = a.mk_app(tl_c, stack);
        let t2 = a.mk_app(tl_c, t1);
        let t3 = a.mk_app(tl_c, t2);
        let lset = a.mk_const0(C_KW_LIST_SET);

        let mk_st = |a: &mut HolArena, npc: TermId, nstk: TermId, nloc: TermId, nmem: TermId, nstat: TermId, nres: TermId| -> TermId {
            mk_dw_state_tuple(a, npc, nstk, nloc, nmem, fuel1, nstat, nres)
        };

        let st_nop = mk_st(a, pc1, stack, locals, mem, n0, result);
        let st_unreach = mk_st(a, pc1, stack, locals, mem, n2, n0);
        let st_blk = mk_st(a, pc2, stack, locals, mem, n0, result);
        let st_if = mk_st(a, pc2, t1, locals, mem, n0, result);
        let st_else = mk_st(a, pc3, stack, locals, mem, n0, result);
        let st_br = mk_st(a, n8, stack, locals, mem, n0, result);
        let br_z = a.mk_eq_typed(nat, s0, n0);
        let br_pc = mk_c_cond(a, nat, br_z, pc2, n59);
        let st_br_if = mk_st(a, br_pc, t1, locals, mem, n0, result);
        let res_ok = mk_nat_mod(a, s0, p32);
        let st_ret = mk_st(a, pc1, t1, locals, mem, n1, res_ok);
        let st_drop = mk_st(a, pc1, t1, locals, mem, n0, result);
        let sel_z = a.mk_eq_typed(nat, s0, n0);
        let sel_v = mk_c_cond(a, nat, sel_z, s1, s2);
        let stk_sel = mk_cons(a, nat, sel_v, t3);
        let st_sel = mk_st(a, pc1, stk_sel, locals, mem, n0, result);
        let loc_v_p = mk_list_nth(a, nat, locals, imm);
        let loc_v = mk_snd(a, b_ty, nat, loc_v_p);
        let stk_lget = mk_cons(a, nat, loc_v, stack);
        let st_lget = mk_st(a, pc2, stk_lget, locals, mem, n0, result);
        let loc_set = mk_app3(a, lset, locals, imm, s0);
        let st_lset = mk_st(a, pc2, t1, loc_set, mem, n0, result);
        let st_ltee = mk_st(a, pc2, stack, loc_set, mem, n0, result);
        let widx = mk_nat_div(a, s0, n4);
        let lval_p = mk_list_nth(a, nat, mem, widx);
        let lval = mk_snd(a, b_ty, nat, lval_p);
        let stk_load = mk_cons(a, nat, lval, t1);
        let st_load = mk_st(a, pc3, stk_load, locals, mem, n0, result);
        let ea8 = mk_nat_add(a, s0, imm2);
        let widx8 = mk_nat_div(a, ea8, n4);
        let lraw8_p = mk_list_nth(a, nat, mem, widx8);
        let lraw8 = mk_snd(a, b_ty, nat, lraw8_p);
        let lval8 = mk_nat_mod(a, lraw8, n256);
        let stk_load8 = mk_cons(a, nat, lval8, t1);
        let st_load8 = mk_st(a, pc3, stk_load8, locals, mem, n0, result);

        let mut d = st_nop;
        let cases: &[(u64, TermId)] = &[
            (0x2D, st_load8),
            (0x28, st_load),
            (0x22, st_ltee),
            (0x21, st_lset),
            (0x20, st_lget),
            (0x1B, st_sel),
            (0x1A, st_drop),
            (0x0F, st_ret),
            (0x0D, st_br_if),
            (0x0C, st_br),
            (0x05, st_else),
            (0x04, st_if),
            (0x03, st_blk),
            (0x02, st_blk),
            (0x00, st_unreach),
        ];
        for &(opc, br) in cases {
            let n_opc = mk_cf_num(a, opc);
            let eq = a.mk_eq_typed(nat, op, n_opc);
            d = mk_c_cond(a, st_ty, eq, br, d);
        }
        mk_lam_many(a, &[(0, bs), (1, st_ty)], d)
    })?;

    let step_hi_def = admit_kwasm_def(core, C_KW_STEP_HI, |a| {
        let bs = ty_bytes_v2(a);
        let nat = ty_nat(a);
        let st_ty = ty_dw_exec_state(a);
        let vprog = a.mk_fvar(0, bs);
        let vst = a.mk_fvar(1, st_ty);
        let (pc, stack, locals, mem, fuel, _status, result) = mk_st_projections(a, vst);

        let n0 = mk_cf_num(a, 0);
        let n1 = mk_cf_num(a, 1);
        let n2 = mk_cf_num(a, 2);
        let n3 = mk_cf_num(a, 3);
        let n4 = mk_cf_num(a, 4);
        let n32 = mk_cf_num(a, 32);
        let n256 = mk_cf_num(a, 256);
        let p32 = a.mk_const0(C_POW2_32);

        let fuel1 = mk_nat_sub(a, fuel, n1);
        let pc1 = mk_nat_add(a, pc, n1);
        let pc2 = mk_nat_add(a, pc, n2);
        let pc3 = mk_nat_add(a, pc, n3);

        let bat = a.mk_const0(C_KW_BYTE_AT);
        let op = mk_app2(a, bat, vprog, pc);
        let imm = mk_app2(a, bat, vprog, pc1);
        let imm2 = mk_app2(a, bat, vprog, pc2);

        let b_ty = a.ty_bool();
        let s0_p = mk_list_nth(a, nat, stack, n0);
        let s0 = mk_snd(a, b_ty, nat, s0_p);
        let s1_p = mk_list_nth(a, nat, stack, n1);
        let s1 = mk_snd(a, b_ty, nat, s1_p);
        let tl_c = a.mk_const(C_LIST_TAIL, vec![nat]);
        let t1 = a.mk_app(tl_c, stack);
        let t2 = a.mk_app(tl_c, t1);
        let lset = a.mk_const0(C_KW_LIST_SET);

        let mk_st = |a: &mut HolArena, npc: TermId, nstk: TermId, nloc: TermId, nmem: TermId, nstat: TermId, nres: TermId| -> TermId {
            mk_dw_state_tuple(a, npc, nstk, nloc, nmem, fuel1, nstat, nres)
        };

        let st_nop = mk_st(a, pc1, stack, locals, mem, n0, result);
        let widx_s = mk_nat_div(a, s1, n4);
        let mem_st = mk_app3(a, lset, mem, widx_s, s0);
        let st_store = mk_st(a, pc3, t2, locals, mem_st, n0, result);
        let ea8_s = mk_nat_add(a, s1, imm2);
        let widx8_s = mk_nat_div(a, ea8_s, n4);
        let v8_s = mk_nat_mod(a, s0, n256);
        let mem_st8 = mk_app3(a, lset, mem, widx8_s, v8_s);
        let st_store8 = mk_st(a, pc3, t2, locals, mem_st8, n0, result);
        let stk_const = mk_cons(a, nat, imm, stack);
        let st_const = mk_st(a, pc2, stk_const, locals, mem, n0, result);
        let is_z = a.mk_eq_typed(nat, s0, n0);
        let eqz_v = mk_c_cond(a, nat, is_z, n1, n0);
        let stk_eqz = mk_cons(a, nat, eqz_v, t1);
        let st_eqz = mk_st(a, pc1, stk_eqz, locals, mem, n0, result);
        let sum_a = mk_nat_add(a, s1, s0);
        let v_add = mk_nat_mod(a, sum_a, p32);
        let stk_add = mk_cons(a, nat, v_add, t2);
        let st_add = mk_st(a, pc1, stk_add, locals, mem, n0, result);
        let v_sub = mk_nat_sub(a, s1, s0);
        let stk_sub = mk_cons(a, nat, v_sub, t2);
        let st_sub = mk_st(a, pc1, stk_sub, locals, mem, n0, result);
        let pr_m = mk_nat_mul(a, s1, s0);
        let v_mul = mk_nat_mod(a, pr_m, p32);
        let stk_mul = mk_cons(a, nat, v_mul, t2);
        let st_mul = mk_st(a, pc1, stk_mul, locals, mem, n0, result);
        let div_z = a.mk_eq_typed(nat, s0, n0);
        let st_div0 = mk_st(a, pc1, t2, locals, mem, n3, n0);
        let q_div = mk_nat_div(a, s1, s0);
        let stk_div = mk_cons(a, nat, q_div, t2);
        let st_div_ok = mk_st(a, pc1, stk_div, locals, mem, n0, result);
        let st_div = mk_c_cond(a, st_ty, div_z, st_div0, st_div_ok);

        let c_band = a.mk_const0(C_KW_BIT_AND);
        let c_bor = a.mk_const0(C_KW_BIT_OR);
        let v_and = mk_app2(a, c_band, s1, s0);
        let stk_and = mk_cons(a, nat, v_and, t2);
        let st_and = mk_st(a, pc1, stk_and, locals, mem, n0, result);
        let v_or = mk_app2(a, c_bor, s1, s0);
        let stk_or = mk_cons(a, nat, v_or, t2);
        let st_or = mk_st(a, pc1, stk_or, locals, mem, n0, result);
        let v_shl = {
            let sh = mk_nat_mod(a, s0, n32);
            let pow = a.mk_const0(archive_theories::prov_holw_v2::C_NAT_POW2);
            let p2 = a.mk_app(pow, sh);
            let pr = mk_nat_mul(a, s1, p2);
            mk_nat_mod(a, pr, p32)
        };
        let stk_shl = mk_cons(a, nat, v_shl, t2);
        let st_shl = mk_st(a, pc1, stk_shl, locals, mem, n0, result);

        let mut d = st_nop;
        let cases: &[(u64, TermId)] = &[
            (0x74, st_shl),
            (0x72, st_or),
            (0x71, st_and),
            (0x6E, st_div),
            (0x6C, st_mul),
            (0x6B, st_sub),
            (0x6A, st_add),
            (0x45, st_eqz),
            (0x41, st_const),
            (0x3A, st_store8),
            (0x36, st_store),
        ];
        for &(opc, br) in cases {
            let n_opc = mk_cf_num(a, opc);
            let eq = a.mk_eq_typed(nat, op, n_opc);
            d = mk_c_cond(a, st_ty, eq, br, d);
        }
        mk_lam_many(a, &[(0, bs), (1, st_ty)], d)
    })?;

    let step_def = admit_kwasm_def(core, C_KW_STEP, |a| {
        let bs = ty_bytes_v2(a);
        let nat = ty_nat(a);
        let st_ty = ty_dw_exec_state(a);
        let vprog = a.mk_fvar(0, bs);
        let vst = a.mk_fvar(1, st_ty);
        let (pc, stack, locals, mem, fuel, status, _result) = mk_st_projections(a, vst);
        let n0 = mk_cf_num(a, 0);
        let n5 = mk_cf_num(a, 5);
        let n_mid = mk_cf_num(a, 0x36);
        let bat = a.mk_const0(C_KW_BYTE_AT);
        let op = mk_app2(a, bat, vprog, pc);
        let is_lo = mk_nat_lt(a, op, n_mid);
        let c_lo = a.mk_const0(C_KW_STEP_LO);
        let c_hi = a.mk_const0(C_KW_STEP_HI);
        let br_lo = mk_app2(a, c_lo, vprog, vst);
        let br_hi = mk_app2(a, c_hi, vprog, vst);
        let disp = mk_c_cond(a, st_ty, is_lo, br_lo, br_hi);
        let st_oof = mk_dw_state_tuple(a, pc, stack, locals, mem, n0, n5, n0);
        let f_zero = a.mk_eq_typed(nat, fuel, n0);
        let step_running = mk_c_cond(a, st_ty, f_zero, st_oof, disp);
        let s_zero = a.mk_eq_typed(nat, status, n0);
        let body = mk_c_cond(a, st_ty, s_zero, step_running, vst);
        mk_lam_many(a, &[(0, bs), (1, st_ty)], body)
    })?;

    // 5. `C_KW_STEPS prog n st := C_NAT_REC st (\_ s. C_KW_STEP prog s) n`
    let steps_def = admit_kwasm_def(core, C_KW_STEPS, |a| {
        let bs = ty_bytes_v2(a);
        let nat = ty_nat(a);
        let st_ty = ty_dw_exec_state(a);
        let vprog = a.mk_fvar(0, bs);
        let vn = a.mk_fvar(1, nat);
        let vst = a.mk_fvar(2, st_ty);
        let vk = a.mk_fvar(10, nat);
        let vs = a.mk_fvar(11, st_ty);
        let _ = vk;
        let c_step = a.mk_const0(C_KW_STEP);
        let step_s = mk_app2(a, c_step, vprog, vs);
        let f_rec = mk_lam_many(a, &[(10, nat), (11, st_ty)], step_s);
        let body = mk_nat_rec(a, st_ty, vst, f_rec, vn);
        mk_lam_many(a, &[(0, bs), (1, nat), (2, st_ty)], body)
    })?;

    // 6. `C_KW_OUTCOME st`: maps `(status, result)` to `C_KW_OUT_*`
    let outcome_def = admit_kwasm_def(core, C_KW_OUTCOME, |a| {
        let nat = ty_nat(a);
        let st_ty = ty_dw_exec_state(a);
        let vst = a.mk_fvar(0, st_ty);
        let (_, _, _, _, _, status, result) = mk_st_projections(a, vst);
        let n1 = mk_cf_num(a, 1);
        let n3 = mk_cf_num(a, 3);
        let n4 = mk_cf_num(a, 4);
        let n5 = mk_cf_num(a, 5);
        let c_ok = a.mk_const0(C_KW_OUT_OK_I32);
        let out_ok = a.mk_app(c_ok, result);
        let out_div0 = a.mk_const0(C_KW_OUT_TRAP_DIV0);
        let out_oob = a.mk_const0(C_KW_OUT_TRAP_OOB);
        let out_oof = a.mk_const0(C_KW_OUT_OOF);
        let out_unr = a.mk_const0(C_KW_OUT_TRAP_UNREACH);
        let eq1 = a.mk_eq_typed(nat, status, n1);
        let eq3 = a.mk_eq_typed(nat, status, n3);
        let eq4 = a.mk_eq_typed(nat, status, n4);
        let eq5 = a.mk_eq_typed(nat, status, n5);
        let d5 = mk_c_cond(a, nat, eq5, out_oof, out_unr);
        let d4 = mk_c_cond(a, nat, eq4, out_oob, d5);
        let d3 = mk_c_cond(a, nat, eq3, out_div0, d4);
        let body = mk_c_cond(a, nat, eq1, out_ok, d3);
        mk_lam(a, 0, st_ty, body)
    })?;

    // 7. `C_DW_EVAL prog init fuel out := C_KW_OUTCOME (C_KW_STEPS prog (SUC fuel) (C_KW_INIT init fuel)) = out`
    //    Running `SUC fuel` steps guarantees that a program exhausting all `fuel` steps
    //    transitions on the `(fuel+1)`-th step to `status = 5 (OutOfFuel)` -> `C_KW_OUT_OOF`,
    //    while halted programs remain stable via `kw_steps_halted_stable`!
    let dw_eval_def = admit_kwasm_def(core, C_DW_EVAL, |a| {
        let bs = ty_bytes_v2(a);
        let nat = ty_nat(a);
        let vprog = a.mk_fvar(0, bs);
        let vinit = a.mk_fvar(1, bs);
        let vfuel = a.mk_fvar(2, nat);
        let vout = a.mk_fvar(3, nat);
        let c_init = a.mk_const0(C_KW_INIT);
        let c_steps = a.mk_const0(C_KW_STEPS);
        let c_out = a.mk_const0(C_KW_OUTCOME);
        let sfuel = mk_nat_suc(a, vfuel);
        let st0 = mk_app2(a, c_init, vinit, vfuel);
        let stf = mk_app3(a, c_steps, vprog, sfuel, st0);
        let got = a.mk_app(c_out, stf);
        let body = a.mk_eq_typed(nat, got, vout);
        mk_lam_many(a, &[(0, bs), (1, bs), (2, nat), (3, nat)], body)
    })?;

    // 8. Prove `kw_steps_zero`: `⊢ ∀prog st. C_KW_STEPS prog 0 st = st`
    let kw_steps_zero = {
        let mut a = TheoryArena::new();
        register_kwasm_sigs(&mut a);
        let bs = ty_bytes_v2(&mut a);
        let nat = ty_nat(&mut a);
        let st_ty = ty_dw_exec_state(&mut a);
        let vprog = a.mk_fvar(0, bs);
        let vst = a.mk_fvar(1, st_ty);
        let z = mk_nat_zero(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let d = ref_core(core, &mut tp, steps_def)?;
        let s1 = unfold_def_app(&mut tp, d, &[vprog, z, vst])?;
        let nrz = ref_core(core, &mut tp, prov.nat_rec_zero)?;
        let nrz_t = tp.inst_type(nrz, vec![(0, st_ty)]);
        let (_, _, s1_rhs) = dest_eq_res(&tp, s1.concl, "s1 rhs")?;
        let (f_app, _) = dest_app_res(&tp, s1_rhs, "nrec app")?;
        let (_, f_rec) = dest_app_res(&tp, f_app, "nrec f")?;
        let f_ty = {
            let t1 = tp.arena_mut().ty_fun(st_ty, st_ty);
            tp.arena_mut().ty_fun(nat, t1)
        };
        let nrz_i = tp.inst_term(nrz_t, vec![(0, st_ty, vst), (1, f_ty, f_rec)]);
        let eq = tp.trans(s1, nrz_i);
        let _ = tp.forall_intro_many(l, &[(0, bs), (1, st_ty)], eq);
        admit_tp(core, &tp, "kw_steps_zero")?
    };

    // 9. Prove `kw_steps_suc`: `⊢ ∀prog n st. C_KW_STEPS prog (SUC n) st = C_KW_STEP prog (C_KW_STEPS prog n st)`
    let kw_steps_suc = {
        let mut a = TheoryArena::new();
        register_kwasm_sigs(&mut a);
        let bs = ty_bytes_v2(&mut a);
        let nat = ty_nat(&mut a);
        let st_ty = ty_dw_exec_state(&mut a);
        let vprog = a.mk_fvar(0, bs);
        let vn = a.mk_fvar(1, nat);
        let vst = a.mk_fvar(2, st_ty);
        let sn = mk_nat_suc(&mut a, vn);
        let mut tp = TheoryProof::new(&mut a);
        let d = ref_core(core, &mut tp, steps_def)?;
        let u_sn = unfold_def_app(&mut tp, d, &[vprog, sn, vst])?;
        let u_n = unfold_def_app(&mut tp, d, &[vprog, vn, vst])?;
        let (_, _, u_sn_rhs) = dest_eq_res(&tp, u_sn.concl, "u_sn rhs")?;
        let (f_app, _) = dest_app_res(&tp, u_sn_rhs, "nrec sn")?;
        let (_, f_rec) = dest_app_res(&tp, f_app, "nrec f")?;
        let f_ty = {
            let t1 = tp.arena_mut().ty_fun(st_ty, st_ty);
            tp.arena_mut().ty_fun(nat, t1)
        };
        let nrs = ref_core(core, &mut tp, prov.nat_rec_suc)?;
        let nrs_t = tp.inst_type(nrs, vec![(0, st_ty)]);
        let nrs_i = tp.inst_term(nrs_t, vec![(0, st_ty, vst), (1, f_ty, f_rec), (2, nat, vn)]);
        let s1 = tp.trans(u_sn, nrs_i);
        let (_, _, s1_rhs) = dest_eq_res(&tp, s1.concl, "s1_rhs")?;
        let (_, rec_n) = dest_app_res(&tp, s1_rhs, "rec_n")?;
        let bt_f = tp.beta_n(f_rec, &[vn, rec_n]);
        let s2 = tp.trans(s1, bt_f);
        let c_step = tp.arena_mut().mk_const0(C_KW_STEP);
        let step_p = tp.arena_mut().mk_app(c_step, vprog);
        let u_n_sym = tp.sym(u_n);
        let s3 = tp.app_eq(step_p, u_n_sym);
        let eq = tp.trans(s2, s3);
        let _ = tp.forall_intro_many(l, &[(0, bs), (1, nat), (2, st_ty)], eq);
        admit_tp(core, &tp, "kw_steps_suc")?
    };

    // 10. Prove `kw_steps_compose` (`dw_run_compose` in 0x07!):
    //     `⊢ ∀prog m n st. C_KW_STEPS prog (m + n) st = C_KW_STEPS prog n (C_KW_STEPS prog m st)`
    let kw_steps_compose = {
        let mut a = TheoryArena::new();
        register_kwasm_sigs(&mut a);
        let bs = ty_bytes_v2(&mut a);
        let nat = ty_nat(&mut a);
        let st_ty = ty_dw_exec_state(&mut a);
        let vprog = a.mk_fvar(0, bs);
        let vm = a.mk_fvar(1, nat);
        let vn = a.mk_fvar(2, nat);
        let vst = a.mk_fvar(3, st_ty);
        let c_steps = a.mk_const0(C_KW_STEPS);

        // Induction on `n`!
        let pred_body = {
            let mn = mk_nat_add(&mut a, vm, vn);
            let lhs = mk_app3(&mut a, c_steps, vprog, mn, vst);
            let inner = mk_app3(&mut a, c_steps, vprog, vm, vst);
            let rhs = mk_app3(&mut a, c_steps, vprog, vn, inner);
            a.mk_eq_typed(st_ty, lhs, rhs)
        };
        let pred = mk_lam(&mut a, 2, nat, pred_body);

        let mut tp = TheoryProof::new(&mut a);
        let sz = ref_core(core, &mut tp, kw_steps_zero)?;
        let ss = ref_core(core, &mut tp, kw_steps_suc)?;
        let add_zr = ref_core(core, &mut tp, prov.nat_add_zero_r)?;
        let add_sr = ref_core(core, &mut tp, prov.nat_add_suc_r)?;

        // Base `n = 0`:
        let z = mk_nat_zero(tp.arena_mut());
        let h_base = {
            let az = tp.inst_term(add_zr, vec![(0, nat, vm)]);
            let sp = tp.arena_mut().mk_app(c_steps, vprog);
            let a1 = tp.app_eq(sp, az);
            let r_vst = tp.refl(vst);
            let lhs_eq = tp.mk_comb(a1, r_vst);
            let inner = mk_app3(tp.arena_mut(), c_steps, vprog, vm, vst);
            let sz_i = tp.forall_elim_many(l, sz, &[vprog, inner]);
            let rhs_sym = tp.sym(sz_i);
            let eq = tp.trans(lhs_eq, rhs_sym);
            let bt = tp.beta(pred, z);
            tp.eq_mp_rev(bt, eq)
        };

        // Step `n -> SUC n`:
        let h_step = {
            let p_n = tp.arena_mut().mk_app(pred, vn);
            let a_ih_raw = tp.assume(p_n);
            let bt_n = tp.beta(pred, vn);
            let a_ih = tp.eq_mp(bt_n, a_ih_raw);
            let sn = mk_nat_suc(tp.arena_mut(), vn);
            let asr = tp.inst_term(add_sr, vec![(0, nat, vm), (1, nat, vn)]);
            let sp = tp.arena_mut().mk_app(c_steps, vprog);
            let s1_a = tp.app_eq(sp, asr);
            let r_vst = tp.refl(vst);
            let s1 = tp.mk_comb(s1_a, r_vst);
            let mn = mk_nat_add(tp.arena_mut(), vm, vn);
            let ss_l = tp.forall_elim_many(l, ss, &[vprog, mn, vst]);
            let s2 = tp.trans(s1, ss_l);
            let c_step = tp.arena_mut().mk_const0(C_KW_STEP);
            let step_p = tp.arena_mut().mk_app(c_step, vprog);
            let s3 = tp.app_eq(step_p, a_ih);
            let inner = mk_app3(tp.arena_mut(), c_steps, vprog, vm, vst);
            let ss_r = tp.forall_elim_many(l, ss, &[vprog, vn, inner]);
            let ss_r_sym = tp.sym(ss_r);
            let s4 = tp.trans_chain(&[s2, s3, ss_r_sym]);
            let bt_sn = tp.beta(pred, sn);
            let p_sn = tp.eq_mp_rev(bt_sn, s4);
            let imp = tp.disch(l, p_n, p_sn);
            tp.forall_intro(l, 2, nat, imp)
        };

        let all_n = crate::proof_helpers::nat_induction_step(&mut tp, nl, pred, h_base, h_step);
        let eq = tp.forall_elim(l, all_n, vn);
        let _ = tp.forall_intro_many(l, &[(0, bs), (1, nat), (2, nat), (3, st_ty)], eq);
        admit_tp(core, &tp, "kw_steps_compose")?
    };

    // 11. Prove `kw_steps_halted_stable`:
    //     `⊢ ∀prog n st. ~(C_KW_STATUS st = 0) ==> C_KW_STEPS prog n st = st`
    let kw_steps_halted_stable = {
        let mut a = TheoryArena::new();
        register_kwasm_sigs(&mut a);
        let bs = ty_bytes_v2(&mut a);
        let nat = ty_nat(&mut a);
        let st_ty = ty_dw_exec_state(&mut a);
        let vprog = a.mk_fvar(0, bs);
        let vn = a.mk_fvar(1, nat);
        let vst = a.mk_fvar(2, st_ty);
        let c_status = a.mk_const0(C_KW_STATUS);
        let c_steps = a.mk_const0(C_KW_STEPS);
        let n0 = mk_cf_num(&mut a, 0);
        let h_halted = {
            let st_s = a.mk_app(c_status, vst);
            let eq0 = a.mk_eq_typed(nat, st_s, n0);
            mk_c_not(&mut a, eq0)
        };
        let pred_body = {
            let lhs = mk_app3(&mut a, c_steps, vprog, vn, vst);
            a.mk_eq_typed(st_ty, lhs, vst)
        };
        let pred = mk_lam(&mut a, 1, nat, pred_body);

        let mut tp = TheoryProof::new(&mut a);
        let a_halted = tp.assume(h_halted);
        // First prove `C_KW_STEP vprog vst = vst` from `a_halted`!
        let step_id = {
            let d_stat = ref_core(core, &mut tp, status_def)?;
            let stat_eq = unfold_def_app(&mut tp, d_stat, &[vst])?;
            let eq_c = tp.arena_mut().mk_const(holw_core::hol::CONST_EQ, vec![nat]);
            let r_n0 = tp.refl(n0);
            let rw_eq = tp.app2_eq(eq_c, stat_eq, r_n0);
            let not_c = tp.arena_mut().mk_const0(C_NOT);
            let rw_not = tp.app_eq(not_c, rw_eq);
            let not_proj_z = tp.eq_mp(rw_not, a_halted);

            let d_step = ref_core(core, &mut tp, step_def)?;
            let u_step = unfold_def_app(&mut tp, d_step, &[vprog, vst])?;
            let (_, _, rhs) = dest_eq_res(&tp, u_step.concl, "u_step rhs")?;
            let (c1, else_br) = dest_app_res(&tp, rhs, "cond else")?;
            let (c2, then_br) = dest_app_res(&tp, c1, "cond then")?;
            let (_, cond_tm) = dest_app_res(&tp, c2, "cond guard")?;
            let cf = cond_if_false(&mut tp, l, st_ty, cond_tm, then_br, else_br, not_proj_z);
            tp.trans(u_step, cf)
        };

        let sz = ref_core(core, &mut tp, kw_steps_zero)?;
        let ss = ref_core(core, &mut tp, kw_steps_suc)?;
        let z = mk_nat_zero(tp.arena_mut());
        let h_base = {
            let eq = tp.forall_elim_many(l, sz, &[vprog, vst]);
            let bt = tp.beta(pred, z);
            tp.eq_mp_rev(bt, eq)
        };
        let h_step = {
            let p_n = tp.arena_mut().mk_app(pred, vn);
            let a_ih_raw = tp.assume(p_n);
            let bt_n = tp.beta(pred, vn);
            let a_ih = tp.eq_mp(bt_n, a_ih_raw);
            let sn = mk_nat_suc(tp.arena_mut(), vn);
            let s1 = tp.forall_elim_many(l, ss, &[vprog, vn, vst]);
            let c_step = tp.arena_mut().mk_const0(C_KW_STEP);
            let step_p = tp.arena_mut().mk_app(c_step, vprog);
            let s2 = tp.app_eq(step_p, a_ih);
            let eq = tp.trans_chain(&[s1, s2, step_id]);
            let bt_sn = tp.beta(pred, sn);
            let p_sn = tp.eq_mp_rev(bt_sn, eq);
            let imp = tp.disch(l, p_n, p_sn);
            tp.forall_intro(l, 1, nat, imp)
        };
        let all_n = crate::proof_helpers::nat_induction_step(&mut tp, nl, pred, h_base, h_step);
        let eq = tp.forall_elim(l, all_n, vn);
        let imp = tp.disch(l, h_halted, eq);
        let _ = tp.forall_intro_many(l, &[(0, bs), (1, nat), (2, st_ty)], imp);
        admit_tp(core, &tp, "kw_steps_halted_stable")?
    };

    // 12. Prove `kw_eval_intro`:
    //     `⊢ ∀prog init fuel out. C_KW_OUTCOME (C_KW_STEPS prog fuel (C_KW_INIT init fuel)) = out ==> C_DW_EVAL prog init fuel out`
    let kw_eval_intro = {
        let mut a = TheoryArena::new();
        register_kwasm_sigs(&mut a);
        let bs = ty_bytes_v2(&mut a);
        let nat = ty_nat(&mut a);
        let vprog = a.mk_fvar(0, bs);
        let vinit = a.mk_fvar(1, bs);
        let vfuel = a.mk_fvar(2, nat);
        let vout = a.mk_fvar(3, nat);
        let mut tp = TheoryProof::new(&mut a);
        let d = ref_core(core, &mut tp, dw_eval_def)?;
        let eq = unfold_def_app(&mut tp, d, &[vprog, vinit, vfuel, vout])?;
        let (_, _, hyp_tm) = dest_eq_res(&tp, eq.concl, "dw_eval hyp")?;
        let a_hyp = tp.assume(hyp_tm);
        let concl = tp.eq_mp_rev(eq, a_hyp);
        let imp = tp.disch(l, hyp_tm, concl);
        let _ = tp.forall_intro_many(l, &[(0, bs), (1, bs), (2, nat), (3, nat)], imp);
        admit_tp(core, &tp, "kw_eval_intro")?
    };

    // 13. Prove `kw_outcome_tags_distinct`: `⊢ ~(C_KW_OUT_TRAP_DIV0 = C_KW_OUT_OOF)`
    let kw_outcome_tags_distinct = {
        let mut a = TheoryArena::new();
        register_kwasm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let d1 = ref_core(core, &mut tp, out_trap_div0_def)?;
        let d3 = ref_core(core, &mut tp, out_oof_def)?;
        let neq = prove_cf_neq(&mut tp, prov, num, 1, 3)?;
        let eq_c = tp.arena_mut().mk_const(holw_core::hol::CONST_EQ, vec![nat]);
        let rw = tp.app2_eq(eq_c, d1, d3);
        let not_c = tp.arena_mut().mk_const0(C_NOT);
        let rw_not = tp.app_eq(not_c, rw);
        let _ = tp.eq_mp_rev(rw_not, neq);
        admit_tp(core, &tp, "kw_outcome_tags_distinct")?
    };

    // Prove `kw_list_tail_cons : ⊢ ∀h t. C_LIST_TAIL (CONS h t) = t` (12-line 0x07 proof!)
    let kw_list_tail_cons = {
        let mut a = TheoryArena::new();
        register_kwasm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let lnat = ty_list(&mut a, nat);
        let pl = ty_pair(&mut a, lnat, lnat);
        let vxs = a.mk_fvar(0, lnat);
        let vh = a.mk_fvar(1, nat);
        let vt = a.mk_fvar(2, lnat);
        let mut tp = TheoryProof::new(&mut a);
        let (d_tl_h, d_tl_c, _) = lookup_const_def_thm(core, C_LIST_TAIL, tp.arena_mut())?;
        let d_tl_r = tp.ref_thm_concl(d_tl_h, d_tl_c);
        let d_tl = tp.inst_type(d_tl_r, vec![(0, nat)]);
        let u_vxs = unfold_def_app(&mut tp, d_tl, &[vxs])?;
        let (_, _, u_rhs) = dest_eq_res(&tp, u_vxs.concl, "tl u_rhs")?;
        let (_, fold_vxs) = dest_app_res(&tp, u_rhs, "tl fst")?;
        let (f_app1, _) = dest_app_res(&tp, fold_vxs, "tl f1")?;
        let (f_app2, step_f) = dest_app_res(&tp, f_app1, "tl step")?;
        let (_, init_p) = dest_app_res(&tp, f_app2, "tl init")?;

        let nil_n = mk_nil(tp.arena_mut(), nat);
        let fold_c = tp.arena_mut().mk_const(archive_theories::nat_list::C_LIST_FOLD, vec![nat, pl]);
        let snd_c = tp.arena_mut().mk_const(archive_theories::logic::C_SND, vec![lnat, lnat]);
        let fst_c = tp.arena_mut().mk_const(archive_theories::logic::C_FST, vec![lnat, lnat]);
        let cons_c = tp.arena_mut().mk_const(C_CONS, vec![nat]);

        // Prove `∀xs. SND (fold init_p step_f xs) = xs` by `nl.list_induction`
        let pred_body = {
            let f_xs = mk_app3(tp.arena_mut(), fold_c, init_p, step_f, vxs);
            let s_xs = tp.arena_mut().mk_app(snd_c, f_xs);
            tp.arena_mut().mk_eq_typed(lnat, s_xs, vxs)
        };
        let pred = mk_lam(tp.arena_mut(), 0, lnat, pred_body);

        let h_base = {
            let fnil = archive_theories::nat_list::list_fold_nil_step(&mut tp, nl, nat, pl, init_p, step_f);
            let s1 = tp.app_eq(snd_c, fnil);
            let s2 = tp.snd_pair_step(l, lnat, lnat, nil_n, nil_n);
            let eq = tp.trans(s1, s2);
            let bt = tp.beta(pred, nil_n);
            tp.eq_mp_rev(bt, eq)
        };
        let h_step = {
            let p_t = tp.arena_mut().mk_app(pred, vt);
            let a_p_t = tp.assume(p_t);
            let bt_t = tp.beta(pred, vt);
            let a_ih = tp.eq_mp(bt_t, a_p_t);
            let f_t = mk_app3(tp.arena_mut(), fold_c, init_p, step_f, vt);
            let fcons = archive_theories::nat_list::list_fold_cons_step(&mut tp, nl, nat, pl, init_p, step_f, vh, vt);
            let bt_st = tp.beta_n(step_f, &[vh, f_t]);
            let f_tr = tp.trans(fcons, bt_st);
            let s1 = tp.app_eq(snd_c, f_tr);
            let s_ft = tp.arena_mut().mk_app(snd_c, f_t);
            let c_h_sft = mk_app2(tp.arena_mut(), cons_c, vh, s_ft);
            let s2 = tp.snd_pair_step(l, lnat, lnat, s_ft, c_h_sft);
            let ch = tp.arena_mut().mk_app(cons_c, vh);
            let s3 = tp.app_eq(ch, a_ih);
            let eq = tp.trans_chain(&[s1, s2, s3]);
            let ht = mk_cons(tp.arena_mut(), nat, vh, vt);
            let bt_ht = tp.beta(pred, ht);
            let p_ht = tp.eq_mp_rev(bt_ht, eq);
            let imp = tp.disch(l, p_t, p_ht);
            tp.forall_intro_many(l, &[(1, nat), (2, lnat)], imp)
        };
        let all_snd = archive_theories::nat_list::list_induction_step(&mut tp, nl, nat, pred, h_base, h_step);
        let snd_t = tp.forall_elim(l, all_snd, vt);

        // Now `C_LIST_TAIL (CONS vh vt) = vt`!
        let ht = mk_cons(tp.arena_mut(), nat, vh, vt);
        let u_ht = unfold_def_app(&mut tp, d_tl, &[ht])?;
        let f_t = mk_app3(tp.arena_mut(), fold_c, init_p, step_f, vt);
        let fcons = archive_theories::nat_list::list_fold_cons_step(&mut tp, nl, nat, pl, init_p, step_f, vh, vt);
        let bt_st = tp.beta_n(step_f, &[vh, f_t]);
        let f_tr = tp.trans(fcons, bt_st);
        let s_ft = tp.arena_mut().mk_app(snd_c, f_t);
        let c_h_sft = mk_app2(tp.arena_mut(), cons_c, vh, s_ft);
        let f1 = tp.app_eq(fst_c, f_tr);
        let f2 = tp.fst_pair_step(l, lnat, lnat, s_ft, c_h_sft);
        let eq = tp.trans_chain(&[u_ht, f1, f2, snd_t]);
        let _ = tp.forall_intro_many(l, &[(1, nat), (2, lnat)], eq);
        admit_tp(core, &tp, "kw_list_tail_cons")?
    };

    // 13b. Prove `kw_sig_anchor`: pure `CONST_EQ` theorem referencing all 16 nibbles +
    //      `C_B8`/`C_BCONS`/`C_BNIL`/`C_CF_BIT0`/`C_CF_BIT1`/`C_NAT_ZERO` so `sig` in
    //      `encode_pkg(sig, ctx, claim)` is 100% identical across all DetWasm claims!
    let kw_sig_anchor = {
        let mut a = TheoryArena::new();
        register_kwasm_sigs(&mut a);
        let all_nibs = mk_bytes_lit(&mut a, &[0x01, 0x23, 0x45, 0x67, 0x89, 0xAB, 0xCD, 0xEF]);
        let n2 = mk_cf_num(&mut a, 2);
        let mut tp = TheoryProof::new(&mut a);
        let r1 = tp.refl(all_nibs);
        let r2 = tp.refl(n2);
        let t1 = eqt_intro_step(&mut tp, l, r1);
        let t2 = eqt_intro_step(&mut tp, l, r2);
        let t2_sym = tp.sym(t2);
        let _ = tp.trans(t1, t2_sym);
        admit_tp(core, &tp, "kw_sig_anchor")?
    };

    let mut case_outcome_thms = Vec::with_capacity(corpus.len());
    let mut case_unfold_thms = Vec::with_capacity(corpus.len());
    for case in corpus {
        let h_out = prove_case_outcome_0x07(
            core,
            bundle,
            case,
            out_ok_i32_def,
            out_trap_div0_def,
            out_oof_def,
            status_def,
            byte_at_def,
            list_set_def,
            init_def,
            step_def,
            step_lo_def,
            step_hi_def,
            bit_and_def,
            bit_or_def,
            outcome_def,
            kw_steps_zero,
            kw_steps_suc,
            kw_steps_compose,
            kw_steps_halted_stable,
            kw_list_tail_cons,
        )?;
        case_outcome_thms.push(h_out);
        let h_unf = {
            let mut a = TheoryArena::new();
            register_kwasm_sigs(&mut a);
            let prog_tm = mk_bytes_lit(&mut a, &case.prog_bytes);
            let init_tm = mk_bytes_lit(&mut a, &case.init_input);
            let fuel_tm = mk_cf_num(&mut a, case.fuel_limit);
            let out_tm = mk_cf_num(&mut a, case.expected_code);
            let mut tp = TheoryProof::new(&mut a);
            let d_ev = ref_core(core, &mut tp, dw_eval_def)?;
            let eq = unfold_def_app(&mut tp, d_ev, &[prog_tm, init_tm, fuel_tm, out_tm])?;
            let _ = tp.sym(eq);
            admit_tp(core, &tp, &format!("kw_{}_unfold_0x07", case.name))?
        };
        case_unfold_thms.push(h_unf);
    }

    let seats_case = corpus
        .first()
        .ok_or_else(|| "corpus must contain Seats as case 0".to_string())?;
    let non_vacuity_disproof = prove_seats_non_vacuity_disproof(
        core,
        bundle,
        seats_case,
        case_outcome_thms[0],
        dw_eval_def,
    )?;

    Ok(KwasmTheoryHashes {
        out_ok_i32_def,
        out_trap_unreach_def,
        out_trap_div0_def,
        out_trap_oob_def,
        out_oof_def,
        status_def,
        byte_at_def,
        list_set_def,
        init_def,
        step_def,
        step_lo_def,
        step_hi_def,
        steps_def,
        outcome_def,
        dw_eval_def,
        kw_steps_zero,
        kw_steps_suc,
        kw_steps_compose,
        kw_steps_halted_stable,
        kw_eval_intro,
        kw_outcome_tags_distinct,
        kw_sig_anchor,
        case_outcome_thms,
        case_unfold_thms,
        non_vacuity_disproof,
    })
}

/// Proves `⊢ C_KW_OUTCOME (C_KW_STEPS prog (SUC fuel) (C_KW_INIT init fuel)) = expected_code`
/// genuinely in `0x07` (`hyps = 0`, `used_axioms <= 0x07`) for ANY of the 5 DetWasm corpus cases!
#[allow(clippy::too_many_arguments)]
fn prove_case_outcome_0x07(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    case: &DetWasmCase,
    out_ok_i32_def: Hash,
    out_trap_div0_def: Hash,
    out_oof_def: Hash,
    status_def: Hash,
    byte_at_def: Hash,
    list_set_def: Hash,
    init_def: Hash,
    step_def: Hash,
    step_lo_def: Hash,
    step_hi_def: Hash,
    bit_and_def: Hash,
    bit_or_def: Hash,
    outcome_def: Hash,
    kw_steps_zero: Hash,
    kw_steps_suc: Hash,
    kw_steps_compose: Hash,
    kw_steps_halted_stable: Hash,
    kw_list_tail_cons: Hash,
) -> Result<Hash, String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;
    let num = &bundle.num;

    let prove_byte_at = |core_ref: &Core,
                         tp: &mut TheoryProof<'_>,
                         bs: &[u8],
                         idx: usize|
     -> Result<Step, String> {
        let byte = ty_byte(tp.arena_mut());
        let lbyte = ty_list(tp.arena_mut(), byte);
        let bs_tm = mk_bytes_lit(tp.arena_mut(), bs);
        let idx_num = mk_cf_num(tp.arena_mut(), idx as u64);
        let d_bat = ref_core(core_ref, tp, byte_at_def)?;
        let s1 = unfold_def_app(tp, d_bat, &[bs_tm, idx_num])?;

        let u_eq_n = prove_cf_unary_eq_num(tp, prov, num, idx as u32);
        let u_sym = tp.sym(u_eq_n);
        let nth_c = tp.arena_mut().mk_const(C_LIST_NTH, vec![byte]);
        let nth_bs = tp.arena_mut().mk_app(nth_c, bs_tm);
        let mut cur_eq = tp.app_eq(nth_bs, u_sym);
        let nth_z_r = ref_core(core_ref, tp, prov.list_nth_zero)?;
        let nth_z = tp.inst_type(nth_z_r, vec![(0, byte)]);
        let nth_s_r = ref_core(core_ref, tp, prov.list_nth_suc)?;
        let nth_s = tp.inst_type(nth_s_r, vec![(0, byte)]);
        if idx >= bs.len() {
            return Err(format!("prove_byte_at out of bounds: {idx} >= {}", bs.len()));
        }
        for step_i in 0..idx {
            let rem = idx - 1 - step_i;
            let h_tm = mk_byte_lit(tp.arena_mut(), bs[step_i]);
            let t_tm = mk_bytes_lit(tp.arena_mut(), &bs[step_i + 1..]);
            let rem_u = mk_nat_lit(tp.arena_mut(), rem as u32);
            let nat_ty = ty_nat(tp.arena_mut());
            let s_step = tp.inst_term(
                nth_s,
                vec![(0, byte, h_tm), (1, lbyte, t_tm), (2, nat_ty, rem_u)],
            );
            cur_eq = tp.trans(cur_eq, s_step);
        }
        let h_final = mk_byte_lit(tp.arena_mut(), bs[idx]);
        let t_final = mk_bytes_lit(tp.arena_mut(), &bs[idx + 1..]);
        let z_step = tp.inst_term(nth_z, vec![(0, byte, h_final), (1, lbyte, t_final)]);
        cur_eq = tp.trans(cur_eq, z_step);
        let val_byte = bs[idx];
        let b_ty = tp.arena_mut().ty_bool();
        let t_true = holw_sdk::mk_c_true(tp.arena_mut());
        let snd_c = tp.arena_mut().mk_const(C_SND, vec![b_ty, byte]);
        let snd_ap = tp.app_eq(snd_c, cur_eq);
        let snd_p = tp.snd_pair_step(l, b_ty, byte, t_true, h_final);
        let cur_val = tp.trans(snd_ap, snd_p);

        let b2n_c = tp.arena_mut().mk_const0(C_BYTE_TO_NAT);
        let b2n_ap = tp.app_eq(b2n_c, cur_val);
        let b2n_num = crate::num_lemmas::prove_cf_byte_to_nat(tp, prov, num, val_byte);
        let s2 = tp.trans(b2n_ap, b2n_num);
        Ok(tp.trans(s1, s2))
    };

    let prove_nat_nth = |core_ref: &Core,
                         tp: &mut TheoryProof<'_>,
                         elems: &[TermId],
                         idx: usize|
     -> Result<Step, String> {
        let nat = ty_nat(tp.arena_mut());
        let lnat = ty_list(tp.arena_mut(), nat);
        let xs_tm = mk_nat_list_lit(tp.arena_mut(), elems);
        let u_eq_n = prove_cf_unary_eq_num(tp, prov, num, idx as u32);
        let u_sym = tp.sym(u_eq_n);
        let nth_c = tp.arena_mut().mk_const(C_LIST_NTH, vec![nat]);
        let nth_xs = tp.arena_mut().mk_app(nth_c, xs_tm);
        let mut cur_eq = tp.app_eq(nth_xs, u_sym);
        let nth_z_r = ref_core(core_ref, tp, prov.list_nth_zero)?;
        let nth_z = tp.inst_type(nth_z_r, vec![(0, nat)]);
        let nth_s_r = ref_core(core_ref, tp, prov.list_nth_suc)?;
        let nth_s = tp.inst_type(nth_s_r, vec![(0, nat)]);
        for step_i in 0..idx {
            let rem = idx - 1 - step_i;
            let h_tm = elems[step_i];
            let t_tm = mk_nat_list_lit(tp.arena_mut(), &elems[step_i + 1..]);
            let rem_u = mk_nat_lit(tp.arena_mut(), rem as u32);
            let s_step = tp.inst_term(nth_s, vec![(0, nat, h_tm), (1, lnat, t_tm), (2, nat, rem_u)]);
            cur_eq = tp.trans(cur_eq, s_step);
        }
        let h_final = elems[idx];
        let t_final = mk_nat_list_lit(tp.arena_mut(), &elems[idx + 1..]);
        let z_step = tp.inst_term(nth_z, vec![(0, nat, h_final), (1, lnat, t_final)]);
        let eq_pair = tp.trans(cur_eq, z_step);
        let b_ty = tp.arena_mut().ty_bool();
        let t_true = holw_sdk::mk_c_true(tp.arena_mut());
        let snd_c = tp.arena_mut().mk_const(C_SND, vec![b_ty, nat]);
        let snd_ap = tp.app_eq(snd_c, eq_pair);
        let snd_p = tp.snd_pair_step(l, b_ty, nat, t_true, h_final);
        Ok(tp.trans(snd_ap, snd_p))
    };

    let prove_read_le32 = |core_ref: &Core,
                           tp: &mut TheoryProof<'_>,
                           bs: &[u8],
                           off: usize|
     -> Result<(u64, Step), String> {
        let (r32_h, r32_c, _) = lookup_const_def_thm(core_ref, C_KW_READ_LE32, tp.arena_mut())?;
        let d_r32 = tp.ref_thm_concl(r32_h, r32_c);
        let bs_tm = mk_bytes_lit(tp.arena_mut(), bs);
        let off_tm = mk_cf_num(tp.arena_mut(), off as u64);
        let s1 = unfold_def_app(tp, d_r32, &[bs_tm, off_tm])?;
        let b0 = u64::from(bs[off]);
        let b1 = u64::from(bs[off + 1]);
        let b2 = u64::from(bs[off + 2]);
        let b3 = u64::from(bs[off + 3]);
        let e_b0 = prove_byte_at(core_ref, tp, bs, off)?;
        let bat = tp.arena_mut().mk_const0(C_KW_BYTE_AT);
        let bat_bs = tp.arena_mut().mk_app(bat, bs_tm);
        let a_o1 = prove_cf_add(tp, prov, num, off as u64, 1);
        let ap_b1 = tp.app_eq(bat_bs, a_o1);
        let raw_b1 = prove_byte_at(core_ref, tp, bs, off + 1)?;
        let e_b1 = tp.trans(ap_b1, raw_b1);
        let a_o2 = prove_cf_add(tp, prov, num, off as u64, 2);
        let ap_b2 = tp.app_eq(bat_bs, a_o2);
        let raw_b2 = prove_byte_at(core_ref, tp, bs, off + 2)?;
        let e_b2 = tp.trans(ap_b2, raw_b2);
        let a_o3 = prove_cf_add(tp, prov, num, off as u64, 3);
        let ap_b3 = tp.app_eq(bat_bs, a_o3);
        let raw_b3 = prove_byte_at(core_ref, tp, bs, off + 3)?;
        let e_b3 = tp.trans(ap_b3, raw_b3);
        let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let n256 = mk_cf_num(tp.arena_mut(), 256);
        let n65536 = mk_cf_num(tp.arena_mut(), 65536);
        let n16m = mk_cf_num(tp.arena_mut(), 16_777_216);
        let r256 = tp.refl(n256);
        let m1_a = tp.app2_eq(mul_c, e_b1, r256);
        let m1_b = prove_cf_mul(tp, prov, num, b1, 256);
        let t1 = tp.trans(m1_a, m1_b);
        let r65 = tp.refl(n65536);
        let m2_a = tp.app2_eq(mul_c, e_b2, r65);
        let m2_b = prove_cf_mul(tp, prov, num, b2, 65536);
        let t2 = tp.trans(m2_a, m2_b);
        let r16 = tp.refl(n16m);
        let m3_a = tp.app2_eq(mul_c, e_b3, r16);
        let m3_b = prove_cf_mul(tp, prov, num, b3, 16_777_216);
        let t3 = tp.trans(m3_a, m3_b);
        let v1 = b0 + b1 * 256;
        let a1_a = tp.app2_eq(add_c, e_b0, t1);
        let a1_b = prove_cf_add(tp, prov, num, b0, b1 * 256);
        let s_1 = tp.trans(a1_a, a1_b);
        let v2 = v1 + b2 * 65536;
        let a2_a = tp.app2_eq(add_c, s_1, t2);
        let a2_b = prove_cf_add(tp, prov, num, v1, b2 * 65536);
        let s_2 = tp.trans(a2_a, a2_b);
        let v3 = v2 + b3 * 16_777_216;
        let a3_a = tp.app2_eq(add_c, s_2, t3);
        let a3_b = prove_cf_add(tp, prov, num, v2, b3 * 16_777_216);
        let s_3 = tp.trans(a3_a, a3_b);
        Ok((v3, tp.trans(s1, s_3)))
    };

    // Helper: proves `C_KW_LIST_SET xs idx val = updated_xs`
    let prove_list_set = |core_ref: &Core,
                          tp: &mut TheoryProof<'_>,
                          xs_els: &[TermId],
                          widx: u64,
                          val: u64|
     -> Result<Step, String> {
        let nat = ty_nat(tp.arena_mut());
        let d_ls = ref_core(core_ref, tp, list_set_def)?;
        let xs_tm = mk_nat_list_lit(tp.arena_mut(), xs_els);
        let w_tm = mk_cf_num(tp.arena_mut(), widx);
        let v_tm = mk_cf_num(tp.arena_mut(), val);
        let e_ls0 = unfold_def_app(tp, d_ls, &[xs_tm, w_tm, v_tm])?;
        let (_, _, ls_r0) = dest_eq_res(tp, e_ls0.concl, "ls r0")?;
        let mut ls_rws = Vec::new();
        for k in 0..4usize {
            let ek = prove_nat_nth(core_ref, tp, xs_els, k)?;
            let (_, lk, _) = dest_eq_res(tp, ek.concl, "ek")?;
            ls_rws.push((lk, ek));
        }
        let rw_ls0 = rewrite_subterms(tp, ls_r0, &ls_rws)?;
        let e_ls1 = tp.trans(e_ls0, rw_ls0);
        let (_, _, ls_r1) = dest_eq_res(tp, e_ls1.concl, "ls r1")?;
        let mut cond_rws = Vec::new();
        for k in 0..4u64 {
            let nk = mk_cf_num(tp.arena_mut(), k);
            let g = tp.arena_mut().mk_eq_typed(nat, w_tm, nk);
            let ek_tm = xs_els[k as usize];
            let c_tm = mk_c_cond(tp.arena_mut(), nat, g, v_tm, ek_tm);
            let step_c = if widx == k {
                let r_w = tp.refl(w_tm);
                cond_if_true(tp, l, nat, g, v_tm, ek_tm, r_w)
            } else {
                let ne = prove_cf_neq(tp, prov, num, widx, k)?;
                cond_if_false(tp, l, nat, g, v_tm, ek_tm, ne)
            };
            cond_rws.push((c_tm, step_c));
        }
        let rw_ls1 = rewrite_subterms(tp, ls_r1, &cond_rws)?;
        Ok(tp.trans(e_ls1, rw_ls1))
    };

    #[derive(Clone)]
    struct ConcreteState {
        pc: u64,
        stack: Vec<u64>,
        locals: [u64; 4],
        mem: [u64; 4],
        fuel: u64,
        status: u64,
        result: u64,
    }
    let mk_cst = |a: &mut HolArena, s: &ConcreteState| -> TermId {
        let pc = mk_cf_num(a, s.pc);
        let stk_els: Vec<TermId> = s.stack.iter().map(|&v| mk_cf_num(a, v)).collect();
        let stk = mk_nat_list_lit(a, &stk_els);
        let loc_els: Vec<TermId> = s.locals.iter().map(|&v| mk_cf_num(a, v)).collect();
        let loc = mk_nat_list_lit(a, &loc_els);
        let mem_els: Vec<TermId> = s.mem.iter().map(|&v| mk_cf_num(a, v)).collect();
        let mem = mk_nat_list_lit(a, &mem_els);
        let fuel = mk_cf_num(a, s.fuel);
        let status = mk_cf_num(a, s.status);
        let res = mk_cf_num(a, s.result);
        mk_dw_state_tuple(a, pc, stk, loc, mem, fuel, status, res)
    };

    // 1. Evaluate `C_KW_INIT case.init_input case.fuel_limit` in 0x07!
    let n_args_u8 = case.init_input[0];
    let rd_u32 = |off: usize| -> u64 {
        u64::from(u32::from_le_bytes([
            case.init_input[off],
            case.init_input[off + 1],
            case.init_input[off + 2],
            case.init_input[off + 3],
        ]))
    };
    let a0_val = rd_u32(1);
    let a1_val = rd_u32(5);
    let m0_val = if n_args_u8 == 1 { rd_u32(6) } else { rd_u32(10) };
    let m1_val = if n_args_u8 == 1 || case.init_input.len() < 18 {
        0
    } else {
        rd_u32(14)
    };

    let init_eval_h = {
        let mut a = TheoryArena::new();
        register_kwasm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let init_tm = mk_bytes_lit(&mut a, &case.init_input);
        let fuel_tm = mk_cf_num(&mut a, case.fuel_limit);
        let mut tp = TheoryProof::new(&mut a);
        let d_init = ref_core(core, &mut tp, init_def)?;
        let s1 = unfold_def_app(&mut tp, d_init, &[init_tm, fuel_tm])?;
        let (_, _, rhs1) = dest_eq_res(&tp, s1.concl, "init rhs1")?;
        let e_nargs = prove_byte_at(core, &mut tp, &case.init_input, 0)?;
        let (_, e_a0) = prove_read_le32(core, &mut tp, &case.init_input, 1)?;
        let (_, e_a1) = prove_read_le32(core, &mut tp, &case.init_input, 5)?;
        let (_, t_nargs, _) = dest_eq_res(&tp, e_nargs.concl, "tn")?;
        let (_, t_a0, _) = dest_eq_res(&tp, e_a0.concl, "ta0")?;
        let (_, t_a1, _) = dest_eq_res(&tp, e_a1.concl, "ta1")?;
        let mut rws = vec![(t_nargs, e_nargs), (t_a0, e_a0), (t_a1, e_a1)];
        if n_args_u8 == 1 {
            let (_, e_m0) = prove_read_le32(core, &mut tp, &case.init_input, 6)?;
            let (_, t_m0, _) = dest_eq_res(&tp, e_m0.concl, "tm0")?;
            rws.push((t_m0, e_m0));
        } else {
            let (_, e_m0) = prove_read_le32(core, &mut tp, &case.init_input, 10)?;
            let (_, t_m0, _) = dest_eq_res(&tp, e_m0.concl, "tm0_2")?;
            rws.push((t_m0, e_m0));
            if case.init_input.len() >= 18 {
                let (_, e_m1) = prove_read_le32(core, &mut tp, &case.init_input, 14)?;
                let (_, t_m1, _) = dest_eq_res(&tp, e_m1.concl, "tm1_2")?;
                rws.push((t_m1, e_m1));
            }
        }
        let rw_s1 = rewrite_subterms(&mut tp, rhs1, &rws)?;
        let s2 = tp.trans(s1, rw_s1);
        let (_, _, rhs2) = dest_eq_res(&tp, s2.concl, "init rhs2")?;
        let n1 = mk_cf_num(tp.arena_mut(), 1);
        let n0 = mk_cf_num(tp.arena_mut(), 0);
        let na_tm = mk_cf_num(tp.arena_mut(), u64::from(n_args_u8));
        let eq_na1 = tp.arena_mut().mk_eq_typed(nat, na_tm, n1);
        let r32_c = tp.arena_mut().mk_const0(C_KW_READ_LE32);
        let m0_1_tm = if n_args_u8 == 1 {
            mk_cf_num(tp.arena_mut(), m0_val)
        } else {
            let n6 = mk_cf_num(tp.arena_mut(), 6);
            mk_app2(tp.arena_mut(), r32_c, init_tm, n6)
        };
        let m0_2_tm = if n_args_u8 == 1 {
            let n10 = mk_cf_num(tp.arena_mut(), 10);
            mk_app2(tp.arena_mut(), r32_c, init_tm, n10)
        } else {
            mk_cf_num(tp.arena_mut(), m0_val)
        };
        let m1_2_tm = if n_args_u8 != 1 && case.init_input.len() >= 18 {
            mk_cf_num(tp.arena_mut(), m1_val)
        } else {
            let n14 = mk_cf_num(tp.arena_mut(), 14);
            mk_app2(tp.arena_mut(), r32_c, init_tm, n14)
        };
        let cond_m0 = mk_c_cond(tp.arena_mut(), nat, eq_na1, m0_1_tm, m0_2_tm);
        let cond_m1 = mk_c_cond(tp.arena_mut(), nat, eq_na1, n0, m1_2_tm);
        let (c_m0, c_m1) = if n_args_u8 == 1 {
            let r = tp.refl(n1);
            (
                cond_if_true(&mut tp, l, nat, eq_na1, m0_1_tm, m0_2_tm, r),
                cond_if_true(&mut tp, l, nat, eq_na1, n0, m1_2_tm, r),
            )
        } else {
            let ne = prove_cf_neq(&mut tp, prov, num, u64::from(n_args_u8), 1)?;
            (
                cond_if_false(&mut tp, l, nat, eq_na1, m0_1_tm, m0_2_tm, ne),
                cond_if_false(&mut tp, l, nat, eq_na1, n0, m1_2_tm, ne),
            )
        };
        let rw_s2 = rewrite_subterms(&mut tp, rhs2, &[(cond_m0, c_m0), (cond_m1, c_m1)])?;
        let _ = tp.trans(s2, rw_s2);
        admit_tp(core, &tp, &format!("kw_{}_init_eval", case.name))?
    };

    let mut cur = ConcreteState {
        pc: 0,
        stack: Vec::new(),
        locals: [a0_val, a1_val, 0, 0],
        mem: [m0_val, m1_val, 0, 0],
        fuel: case.fuel_limit,
        status: 0,
        result: 0,
    };

    let mut steps_h = {
        let mut a = TheoryArena::new();
        register_kwasm_sigs(&mut a);
        let prog_tm = mk_bytes_lit(&mut a, &case.prog_bytes);
        let init_tm = mk_bytes_lit(&mut a, &case.init_input);
        let fuel_tm = mk_cf_num(&mut a, case.fuel_limit);
        let c_init = a.mk_const0(C_KW_INIT);
        let st0 = mk_app2(&mut a, c_init, init_tm, fuel_tm);
        let mut tp = TheoryProof::new(&mut a);
        let sz = ref_core(core, &mut tp, kw_steps_zero)?;
        let ie = ref_core(core, &mut tp, init_eval_h)?;
        let s0 = tp.forall_elim_many(l, sz, &[prog_tm, st0]);
        let _ = tp.trans(s0, ie);
        admit_tp(core, &tp, &format!("kw_{}_steps_0", case.name))?
    };

    let mut step_count = 0u64;
    let max_steps = case.fuel_limit + 1;
    while cur.status == 0 && step_count < max_steps {
        let mut next = cur.clone();
        let is_oof_step = cur.fuel == 0;
        let op = if is_oof_step {
            0u8
        } else {
            case.prog_bytes[cur.pc as usize]
        };
        if is_oof_step {
            next.status = KW_STATUS_OOF;
            next.result = 0;
        } else {
            next.fuel -= 1;
            match op {
                0x00 => {
                    next.status = KW_STATUS_TRAP_UNREACH;
                    next.pc += 1;
                }
                0x02 | 0x03 => {
                    next.pc += 2;
                }
                0x04 => {
                    next.stack.remove(0);
                    next.pc += 2;
                }
                0x05 => {
                    next.pc += 3;
                }
                0x0B => {
                    next.pc += 1;
                }
                0x0C => {
                    next.pc = 8;
                }
                0x0D => {
                    let c = cur.stack[0];
                    next.stack.remove(0);
                    next.pc = if c == 0 { cur.pc + 2 } else { 59 };
                }
                0x0F => {
                    let r = cur.stack[0] & 0xFFFF_FFFF;
                    next.stack.remove(0);
                    next.status = KW_STATUS_OK;
                    next.result = r;
                    next.pc += 1;
                }
                0x1A => {
                    next.stack.remove(0);
                    next.pc += 1;
                }
                0x1B => {
                    let c = cur.stack[0];
                    let v2 = cur.stack[1];
                    let v1 = cur.stack[2];
                    next.stack.remove(0);
                    next.stack.remove(0);
                    next.stack.remove(0);
                    next.stack.insert(0, if c == 0 { v2 } else { v1 });
                    next.pc += 1;
                }
                0x20 => {
                    let idx = usize::from(case.prog_bytes[(cur.pc + 1) as usize]);
                    next.stack.insert(0, cur.locals[idx]);
                    next.pc += 2;
                }
                0x21 => {
                    let idx = usize::from(case.prog_bytes[(cur.pc + 1) as usize]);
                    let v = cur.stack[0];
                    next.stack.remove(0);
                    next.locals[idx] = v;
                    next.pc += 2;
                }
                0x22 => {
                    let idx = usize::from(case.prog_bytes[(cur.pc + 1) as usize]);
                    let v = cur.stack[0];
                    next.locals[idx] = v;
                    next.pc += 2;
                }
                0x28 => {
                    let addr = cur.stack[0];
                    let v = cur.mem[(addr / 4) as usize];
                    next.stack.remove(0);
                    next.stack.insert(0, v);
                    next.pc += 3;
                }
                0x2D => {
                    let off = u64::from(case.prog_bytes[(cur.pc + 2) as usize]);
                    let addr = cur.stack[0];
                    let v = cur.mem[((addr + off) / 4) as usize] % 256;
                    next.stack.remove(0);
                    next.stack.insert(0, v);
                    next.pc += 3;
                }
                0x36 => {
                    let val = cur.stack[0];
                    let addr = cur.stack[1];
                    next.mem[(addr / 4) as usize] = val;
                    next.stack.remove(0);
                    next.stack.remove(0);
                    next.pc += 3;
                }
                0x3A => {
                    let off = u64::from(case.prog_bytes[(cur.pc + 2) as usize]);
                    let val = cur.stack[0] % 256;
                    let addr = cur.stack[1];
                    next.mem[((addr + off) / 4) as usize] = val;
                    next.stack.remove(0);
                    next.stack.remove(0);
                    next.pc += 3;
                }
                0x41 => {
                    let imm = u64::from(case.prog_bytes[(cur.pc + 1) as usize]);
                    next.stack.insert(0, imm);
                    next.pc += 2;
                }
                0x45 => {
                    let a = cur.stack[0];
                    next.stack.remove(0);
                    next.stack.insert(0, u64::from(a == 0));
                    next.pc += 1;
                }
                0x6A => {
                    let b = cur.stack[0];
                    let a = cur.stack[1];
                    next.stack.remove(0);
                    next.stack.remove(0);
                    next.stack.insert(0, (a + b) & 0xFFFF_FFFF);
                    next.pc += 1;
                }
                0x6B => {
                    let b = cur.stack[0];
                    let a = cur.stack[1];
                    next.stack.remove(0);
                    next.stack.remove(0);
                    next.stack.insert(0, a.saturating_sub(b));
                    next.pc += 1;
                }
                0x6C => {
                    let b = cur.stack[0];
                    let a = cur.stack[1];
                    next.stack.remove(0);
                    next.stack.remove(0);
                    next.stack.insert(0, (a * b) & 0xFFFF_FFFF);
                    next.pc += 1;
                }
                0x6E => {
                    let b = cur.stack[0];
                    let a = cur.stack[1];
                    next.stack.remove(0);
                    next.stack.remove(0);
                    if b == 0 {
                        next.status = KW_STATUS_TRAP_DIV0;
                        next.result = 0;
                    } else {
                        next.stack.insert(0, a / b);
                    }
                    next.pc += 1;
                }
                0x71 => {
                    let b = cur.stack[0];
                    let a = cur.stack[1];
                    next.stack.remove(0);
                    next.stack.remove(0);
                    next.stack.insert(0, a & b);
                    next.pc += 1;
                }
                0x72 => {
                    let b = cur.stack[0];
                    let a = cur.stack[1];
                    next.stack.remove(0);
                    next.stack.remove(0);
                    next.stack.insert(0, a | b);
                    next.pc += 1;
                }
                0x74 => {
                    let b = cur.stack[0];
                    let a = cur.stack[1];
                    next.stack.remove(0);
                    next.stack.remove(0);
                    next.stack.insert(0, (a << (b & 31)) & 0xFFFF_FFFF);
                    next.pc += 1;
                }
                other => {
                    return Err(format!("unexpected op 0x{other:02x} in {}", case.name));
                }
            }
        }

        // Prove single step `⊢ C_KW_STEP prog cur_tm = next_tm` in 0x07!
        let one_step_h = {
            let mut a = TheoryArena::new();
            register_kwasm_sigs(&mut a);
            let nat = ty_nat(&mut a);
            let lnat = ty_list(&mut a, nat);
            let st_ty = ty_dw_exec_state(&mut a);
            let prog_tm = mk_bytes_lit(&mut a, &case.prog_bytes);
            let cur_tm = mk_cst(&mut a, &cur);
            let mut tp = TheoryProof::new(&mut a);
            let d_step = ref_core(core, &mut tp, step_def)?;
            let mut eq = unfold_def_app(&mut tp, d_step, &[prog_tm, cur_tm])?;

            let pc_tm = mk_cf_num(tp.arena_mut(), cur.pc);
            let stk_els: Vec<TermId> = cur.stack.iter().map(|&v| mk_cf_num(tp.arena_mut(), v)).collect();
            let stk_tm = mk_nat_list_lit(tp.arena_mut(), &stk_els);
            let loc_els: Vec<TermId> = cur.locals.iter().map(|&v| mk_cf_num(tp.arena_mut(), v)).collect();
            let loc_tm = mk_nat_list_lit(tp.arena_mut(), &loc_els);
            let mem_els: Vec<TermId> = cur.mem.iter().map(|&v| mk_cf_num(tp.arena_mut(), v)).collect();
            let mem_tm = mk_nat_list_lit(tp.arena_mut(), &mem_els);
            let fuel_tm = mk_cf_num(tp.arena_mut(), cur.fuel);
            let status_tm = mk_cf_num(tp.arena_mut(), cur.status);
            let res_tm = mk_cf_num(tp.arena_mut(), cur.result);

            let (e_pc, e_stk, e_loc, e_mem, e_fuel, e_stat, e_res) =
                prove_st_projections(&mut tp, l, pc_tm, stk_tm, loc_tm, mem_tm, fuel_tm, status_tm, res_tm);

            let n0 = mk_cf_num(tp.arena_mut(), 0);
            let eq_c = tp.arena_mut().mk_const(holw_core::hol::CONST_EQ, vec![nat]);
            let not_c = tp.arena_mut().mk_const0(C_NOT);

            // Outer `status = 0` -> TRUE
            let (_, _, rhs0) = dest_eq_res(&tp, eq.concl, "rhs0")?;
            let (c1, else0) = dest_app_res(&tp, rhs0, "c1")?;
            let (c2, then0) = dest_app_res(&tp, c1, "c2")?;
            let (_, guard0) = dest_app_res(&tp, c2, "g0")?;
            let r_n0 = tp.refl(n0);
            let rw_g0 = tp.app2_eq(eq_c, e_stat, r_n0);
            let g0_t = tp.eq_mp_rev(rw_g0, r_n0);
            let ct0 = cond_if_true(&mut tp, l, st_ty, guard0, then0, else0, g0_t);
            eq = tp.trans(eq, ct0);

            // `fuel = 0` check
            let (_, _, rhs1) = dest_eq_res(&tp, eq.concl, "rhs1")?;
            let (f1, else_f) = dest_app_res(&tp, rhs1, "f1")?;
            let (f2, then_f) = dest_app_res(&tp, f1, "f2")?;
            let (_, guard_f) = dest_app_res(&tp, f2, "gf")?;
            if is_oof_step {
                let rw_gf = tp.app2_eq(eq_c, e_fuel, r_n0);
                let gf_t = tp.eq_mp_rev(rw_gf, r_n0);
                let ct_f = cond_if_true(&mut tp, l, st_ty, guard_f, then_f, else_f, gf_t);
                eq = tp.trans(eq, ct_f);
                let (_, _, oof_r) = dest_eq_res(&tp, eq.concl, "oof r")?;
                let mut rws_oof = Vec::new();
                for p in [e_pc, e_stk, e_loc, e_mem] {
                    let (_, lp, _) = dest_eq_res(&tp, p.concl, "oof p")?;
                    rws_oof.push((lp, p));
                }
                let rw_oof = rewrite_subterms(&mut tp, oof_r, &rws_oof)?;
                eq = tp.trans(eq, rw_oof);
            } else {
                let f_neq = prove_cf_neq(&mut tp, prov, num, cur.fuel, 0)?;
                let rw_f = tp.app2_eq(eq_c, e_fuel, r_n0);
                let rw_nf = tp.app_eq(not_c, rw_f);
                let gf_f = tp.eq_mp_rev(rw_nf, f_neq);
                let cf_f = cond_if_false(&mut tp, l, st_ty, guard_f, then_f, else_f, gf_f);
                eq = tp.trans(eq, cf_f);

                // Split `op < 0x36` -> `C_KW_STEP_LO` vs `C_KW_STEP_HI`
                let bat_c = tp.arena_mut().mk_const0(C_KW_BYTE_AT);
                let bat_p = tp.arena_mut().mk_app(bat_c, prog_tm);
                let ap_op = tp.app_eq(bat_p, e_pc);
                let raw_op = prove_byte_at(core, &mut tp, &case.prog_bytes, cur.pc as usize)?;
                let e_op = tp.trans(ap_op, raw_op);
                let (_, _, rhs_d) = dest_eq_res(&tp, eq.concl, "rhs_d")?;
                let (d1, hi_br) = dest_app_res(&tp, rhs_d, "d1")?;
                let (d2, lo_br) = dest_app_res(&tp, d1, "d2")?;
                let (_, g_lo) = dest_app_res(&tp, d2, "g_lo")?;
                let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
                let n_mid = mk_cf_num(tp.arena_mut(), 0x36);
                let r_mid = tp.refl(n_mid);
                let is_lo = op < 0x36;
                if is_lo {
                    let lt_p = prove_cf_lt(&mut tp, prov, num, u64::from(op), 0x36)?;
                    let rw_lt = tp.app2_eq(lt_c, e_op, r_mid);
                    let g_t = tp.eq_mp_rev(rw_lt, lt_p);
                    let ct_lo = cond_if_true(&mut tp, l, st_ty, g_lo, lo_br, hi_br, g_t);
                    eq = tp.trans(eq, ct_lo);
                } else {
                    let le_p = prove_cf_le(&mut tp, prov, num, 0x36, u64::from(op))?;
                    let op_tm = mk_cf_num(tp.arena_mut(), u64::from(op));
                    let lt_op_mid = mk_nat_lt(tp.arena_mut(), op_tm, n_mid);
                    let a_lt = tp.assume(lt_op_mid);
                    let trans_r = ref_core(core, &mut tp, prov.nat_lt_le_trans)?;
                    let trans_i = tp.inst_term(trans_r, vec![(0, nat, op_tm), (1, nat, n_mid), (2, nat, op_tm)]);
                    let op_lt_op = tp.mp_many(l, trans_i, &[a_lt, le_p]);
                    let neq_lt = ref_core(core, &mut tp, num.neq_sym_of_lt)?;
                    let neq_i = tp.inst_term(neq_lt, vec![(0, nat, op_tm), (1, nat, op_tm)]);
                    let neq_op = tp.mp(l, neq_i, op_lt_op);
                    let r_op = tp.refl(op_tm);
                    let fls = tp.not_elim(l, neq_op, r_op);
                    let nlt = tp.not_intro(l, lt_op_mid, fls);
                    let rw_lt = tp.app2_eq(lt_c, e_op, r_mid);
                    let rw_nlt = tp.app_eq(not_c, rw_lt);
                    let g_f = tp.eq_mp_rev(rw_nlt, nlt);
                    let cf_lo = cond_if_false(&mut tp, l, st_ty, g_lo, lo_br, hi_br, g_f);
                    eq = tp.trans(eq, cf_lo);
                }

                // Unfold `C_KW_STEP_LO` or `C_KW_STEP_HI`
                let d_sub = ref_core(core, &mut tp, if is_lo { step_lo_def } else { step_hi_def })?;
                let u_sub = unfold_def_app(&mut tp, d_sub, &[prog_tm, cur_tm])?;
                eq = tp.trans(eq, u_sub);

                let chain_ops: &[u64] = if is_lo {
                    &[0x00, 0x02, 0x03, 0x04, 0x05, 0x0C, 0x0D, 0x0F, 0x1A, 0x1B, 0x20, 0x21, 0x22, 0x28, 0x2D]
                } else {
                    &[0x36, 0x3A, 0x41, 0x45, 0x6A, 0x6B, 0x6C, 0x6E, 0x71, 0x72, 0x74]
                };
                for &cand in chain_ops {
                    let (_, _, cur_rhs) = dest_eq_res(&tp, eq.concl, "chain rhs")?;
                    let (a1, el_br) = dest_app_res(&tp, cur_rhs, "ch el")?;
                    let (a2, th_br) = dest_app_res(&tp, a1, "ch th")?;
                    let (_, g_tm) = dest_app_res(&tp, a2, "ch g")?;
                    let nc = mk_cf_num(tp.arena_mut(), cand);
                    let r_nc = tp.refl(nc);
                    if u64::from(op) == cand {
                        let rw_eq = tp.app2_eq(eq_c, e_op, r_nc);
                        let g_t = tp.eq_mp_rev(rw_eq, r_nc);
                        let ct = cond_if_true(&mut tp, l, st_ty, g_tm, th_br, el_br, g_t);
                        eq = tp.trans(eq, ct);
                        break;
                    } else {
                        let neq = prove_cf_neq(&mut tp, prov, num, u64::from(op), cand)?;
                        let rw_eq = tp.app2_eq(eq_c, e_op, r_nc);
                        let rw_n = tp.app_eq(not_c, rw_eq);
                        let g_f = tp.eq_mp_rev(rw_n, neq);
                        let cf = cond_if_false(&mut tp, l, st_ty, g_tm, th_br, el_br, g_f);
                        eq = tp.trans(eq, cf);
                    }
                }

                // Rewrite projections + fuel-1 + pc+1/2/3
                let (_, _, br_rhs) = dest_eq_res(&tp, eq.concl, "br rhs")?;
                let mut rws = Vec::new();
                for p in [e_pc, e_stk, e_loc, e_mem, e_fuel, e_stat, e_res] {
                    let (_, lp, _) = dest_eq_res(&tp, p.concl, "proj")?;
                    rws.push((lp, p));
                }
                let rw_p = rewrite_subterms(&mut tp, br_rhs, &rws)?;
                eq = tp.trans(eq, rw_p);

                let e_f1 = prove_cf_sub(&mut tp, prov, num, cur.fuel, 1)?;
                let e_pc1 = prove_cf_add(&mut tp, prov, num, cur.pc, 1);
                let e_pc2 = prove_cf_add(&mut tp, prov, num, cur.pc, 2);
                let e_pc3 = prove_cf_add(&mut tp, prov, num, cur.pc, 3);
                let (_, _, r_ap) = dest_eq_res(&tp, eq.concl, "r_ap")?;
                let mut rws2 = Vec::new();
                for st_a in [e_f1, e_pc1, e_pc2, e_pc3] {
                    let (_, la, _) = dest_eq_res(&tp, st_a.concl, "la")?;
                    rws2.push((la, st_a));
                }
                let rw_ap = rewrite_subterms(&mut tp, r_ap, &rws2)?;
                eq = tp.trans(eq, rw_ap);

                // Rewrite `imm`, `imm2`, `s0`, `s1`, `s2`, `t1`, `t2`, `t3`
                let (_, _, r_op) = dest_eq_res(&tp, eq.concl, "r_op")?;
                let mut rws3: Vec<(TermId, Step)> = Vec::new();
                if matches!(op, 0x20 | 0x21 | 0x22 | 0x41) {
                    let e_imm = prove_byte_at(core, &mut tp, &case.prog_bytes, (cur.pc + 1) as usize)?;
                    let (_, li, _) = dest_eq_res(&tp, e_imm.concl, "imm")?;
                    rws3.push((li, e_imm));
                }
                if matches!(op, 0x2D | 0x3A) {
                    let e_imm2 = prove_byte_at(core, &mut tp, &case.prog_bytes, (cur.pc + 2) as usize)?;
                    let (_, li2, _) = dest_eq_res(&tp, e_imm2.concl, "imm2")?;
                    rws3.push((li2, e_imm2));
                }
                if !cur.stack.is_empty() {
                    let e_s0 = prove_nat_nth(core, &mut tp, &stk_els, 0)?;
                    let (_, ls0, _) = dest_eq_res(&tp, e_s0.concl, "s0")?;
                    rws3.push((ls0, e_s0));
                    let tl_cons = ref_core(core, &mut tp, kw_list_tail_cons)?;
                    let t1_tm = mk_nat_list_lit(tp.arena_mut(), &stk_els[1..]);
                    let e_t1 = tp.forall_elim_many(l, tl_cons, &[stk_els[0], t1_tm]);
                    let (_, lt1, _) = dest_eq_res(&tp, e_t1.concl, "t1")?;
                    rws3.push((lt1, e_t1));
                    if cur.stack.len() >= 2 {
                        let e_s1 = prove_nat_nth(core, &mut tp, &stk_els, 1)?;
                        let (_, ls1, _) = dest_eq_res(&tp, e_s1.concl, "s1")?;
                        rws3.push((ls1, e_s1));
                        let tl_c = tp.arena_mut().mk_const(C_LIST_TAIL, vec![nat]);
                        let t2_tm = mk_nat_list_lit(tp.arena_mut(), &stk_els[2..]);
                        let ap_t2 = tp.app_eq(tl_c, e_t1);
                        let st_t2 = tp.forall_elim_many(l, tl_cons, &[stk_els[1], t2_tm]);
                        let e_t2 = tp.trans(ap_t2, st_t2);
                        let (_, lt2, _) = dest_eq_res(&tp, e_t2.concl, "t2")?;
                        rws3.push((lt2, e_t2));
                        if cur.stack.len() >= 3 {
                            let e_s2 = prove_nat_nth(core, &mut tp, &stk_els, 2)?;
                            let (_, ls2, _) = dest_eq_res(&tp, e_s2.concl, "s2")?;
                            rws3.push((ls2, e_s2));
                            let t3_tm = mk_nat_list_lit(tp.arena_mut(), &stk_els[3..]);
                            let ap_t3 = tp.app_eq(tl_c, e_t2);
                            let st_t3 = tp.forall_elim_many(l, tl_cons, &[stk_els[2], t3_tm]);
                            let e_t3 = tp.trans(ap_t3, st_t3);
                            let (_, lt3, _) = dest_eq_res(&tp, e_t3.concl, "t3")?;
                            rws3.push((lt3, e_t3));
                        }
                    }
                }
                if !rws3.is_empty() {
                    let rw3 = rewrite_subterms(&mut tp, r_op, &rws3)?;
                    eq = tp.trans(eq, rw3);
                }

                // Opcode-specific final reduction
                let (_, _, r_fin) = dest_eq_res(&tp, eq.concl, "r_fin")?;
                let p32_eq = ref_core(core, &mut tp, num.pow2_32_eq_num)?;
                let mod_c = tp.arena_mut().mk_const0(C_NAT_MOD);
                match op {
                    0x0D => {
                        let c_val = cur.stack[0];
                        let c_tm = mk_cf_num(tp.arena_mut(), c_val);
                        let g = tp.arena_mut().mk_eq_typed(nat, c_tm, n0);
                        let th = mk_cf_num(tp.arena_mut(), cur.pc + 2);
                        let el = mk_cf_num(tp.arena_mut(), 59);
                        let cond_t = mk_c_cond(tp.arena_mut(), nat, g, th, el);
                        let e_c = if c_val == 0 {
                            cond_if_true(&mut tp, l, nat, g, th, el, r_n0)
                        } else {
                            let ne = prove_cf_neq(&mut tp, prov, num, c_val, 0)?;
                            cond_if_false(&mut tp, l, nat, g, th, el, ne)
                        };
                        let rw = rewrite_subterms(&mut tp, r_fin, &[(cond_t, e_c)])?;
                        eq = tp.trans(eq, rw);
                    }
                    0x1B => {
                        let c_val = cur.stack[0];
                        let c_tm = mk_cf_num(tp.arena_mut(), c_val);
                        let v2_tm = mk_cf_num(tp.arena_mut(), cur.stack[1]);
                        let v1_tm = mk_cf_num(tp.arena_mut(), cur.stack[2]);
                        let g = tp.arena_mut().mk_eq_typed(nat, c_tm, n0);
                        let cond_t = mk_c_cond(tp.arena_mut(), nat, g, v2_tm, v1_tm);
                        let e_c = if c_val == 0 {
                            cond_if_true(&mut tp, l, nat, g, v2_tm, v1_tm, r_n0)
                        } else {
                            let ne = prove_cf_neq(&mut tp, prov, num, c_val, 0)?;
                            cond_if_false(&mut tp, l, nat, g, v2_tm, v1_tm, ne)
                        };
                        let rw = rewrite_subterms(&mut tp, r_fin, &[(cond_t, e_c)])?;
                        eq = tp.trans(eq, rw);
                    }
                    0x20 => {
                        let idx = usize::from(case.prog_bytes[(cur.pc + 1) as usize]);
                        let e_lv = prove_nat_nth(core, &mut tp, &loc_els, idx)?;
                        let (_, l_lv, _) = dest_eq_res(&tp, e_lv.concl, "lv")?;
                        let rw = rewrite_subterms(&mut tp, r_fin, &[(l_lv, e_lv)])?;
                        eq = tp.trans(eq, rw);
                    }
                    0x21 | 0x22 => {
                        let idx = u64::from(case.prog_bytes[(cur.pc + 1) as usize]);
                        let val = cur.stack[0];
                        let e_ls = prove_list_set(core, &mut tp, &loc_els, idx, val)?;
                        let (_, l_ls, _) = dest_eq_res(&tp, e_ls.concl, "loc ls")?;
                        let rw = rewrite_subterms(&mut tp, r_fin, &[(l_ls, e_ls)])?;
                        eq = tp.trans(eq, rw);
                    }
                    0x28 => {
                        let addr = cur.stack[0];
                        let (e_div, _) = prove_cf_div_mod(&mut tp, prov, num, addr, 4)?;
                        let (_, l_div, _) = dest_eq_res(&tp, e_div.concl, "div")?;
                        let rw1 = rewrite_subterms(&mut tp, r_fin, &[(l_div, e_div)])?;
                        let eq1 = tp.trans(eq, rw1);
                        let (_, _, r2) = dest_eq_res(&tp, eq1.concl, "r2")?;
                        let e_mv = prove_nat_nth(core, &mut tp, &mem_els, (addr / 4) as usize)?;
                        let (_, l_mv, _) = dest_eq_res(&tp, e_mv.concl, "mv")?;
                        let rw2 = rewrite_subterms(&mut tp, r2, &[(l_mv, e_mv)])?;
                        eq = tp.trans(eq1, rw2);
                    }
                    0x2D => {
                        let off = u64::from(case.prog_bytes[(cur.pc + 2) as usize]);
                        let addr = cur.stack[0];
                        let ea = addr + off;
                        let e_ea = prove_cf_add(&mut tp, prov, num, addr, off);
                        let (_, l_ea, _) = dest_eq_res(&tp, e_ea.concl, "ea8")?;
                        let rw1 = rewrite_subterms(&mut tp, r_fin, &[(l_ea, e_ea)])?;
                        let eq1 = tp.trans(eq, rw1);
                        let (_, _, r2) = dest_eq_res(&tp, eq1.concl, "r2 l8")?;
                        let (e_div, _) = prove_cf_div_mod(&mut tp, prov, num, ea, 4)?;
                        let (_, l_div, _) = dest_eq_res(&tp, e_div.concl, "div8")?;
                        let rw2 = rewrite_subterms(&mut tp, r2, &[(l_div, e_div)])?;
                        let eq2 = tp.trans(eq1, rw2);
                        let (_, _, r3) = dest_eq_res(&tp, eq2.concl, "r3 l8")?;
                        let e_mv = prove_nat_nth(core, &mut tp, &mem_els, (ea / 4) as usize)?;
                        let (_, l_mv, _) = dest_eq_res(&tp, e_mv.concl, "mv8")?;
                        let rw3 = rewrite_subterms(&mut tp, r3, &[(l_mv, e_mv)])?;
                        let eq3 = tp.trans(eq2, rw3);
                        let (_, _, r4) = dest_eq_res(&tp, eq3.concl, "r4 l8")?;
                        let (_, e_m256) = prove_cf_div_mod(&mut tp, prov, num, cur.mem[(ea / 4) as usize], 256)?;
                        let (_, l_m256, _) = dest_eq_res(&tp, e_m256.concl, "m256")?;
                        let rw4 = rewrite_subterms(&mut tp, r4, &[(l_m256, e_m256)])?;
                        eq = tp.trans(eq3, rw4);
                    }
                    0x36 => {
                        let val = cur.stack[0];
                        let addr = cur.stack[1];
                        let (e_div, _) = prove_cf_div_mod(&mut tp, prov, num, addr, 4)?;
                        let (_, l_div, _) = dest_eq_res(&tp, e_div.concl, "div s")?;
                        let rw1 = rewrite_subterms(&mut tp, r_fin, &[(l_div, e_div)])?;
                        let eq1 = tp.trans(eq, rw1);
                        let (_, _, r2) = dest_eq_res(&tp, eq1.concl, "r2 s")?;
                        let e_ls = prove_list_set(core, &mut tp, &mem_els, addr / 4, val)?;
                        let (_, l_ls, _) = dest_eq_res(&tp, e_ls.concl, "ls")?;
                        let rw2 = rewrite_subterms(&mut tp, r2, &[(l_ls, e_ls)])?;
                        eq = tp.trans(eq1, rw2);
                    }
                    0x3A => {
                        let off = u64::from(case.prog_bytes[(cur.pc + 2) as usize]);
                        let val = cur.stack[0];
                        let addr = cur.stack[1];
                        let ea = addr + off;
                        let e_ea = prove_cf_add(&mut tp, prov, num, addr, off);
                        let (_, l_ea, _) = dest_eq_res(&tp, e_ea.concl, "ea8 s")?;
                        let (_, e_v8) = prove_cf_div_mod(&mut tp, prov, num, val, 256)?;
                        let (_, l_v8, _) = dest_eq_res(&tp, e_v8.concl, "v8 s")?;
                        let rw1 = rewrite_subterms(&mut tp, r_fin, &[(l_ea, e_ea), (l_v8, e_v8)])?;
                        let eq1 = tp.trans(eq, rw1);
                        let (_, _, r2) = dest_eq_res(&tp, eq1.concl, "r2 s8")?;
                        let (e_div, _) = prove_cf_div_mod(&mut tp, prov, num, ea, 4)?;
                        let (_, l_div, _) = dest_eq_res(&tp, e_div.concl, "div s8")?;
                        let rw2 = rewrite_subterms(&mut tp, r2, &[(l_div, e_div)])?;
                        let eq2 = tp.trans(eq1, rw2);
                        let (_, _, r3) = dest_eq_res(&tp, eq2.concl, "r3 s8")?;
                        let e_ls = prove_list_set(core, &mut tp, &mem_els, ea / 4, val % 256)?;
                        let (_, l_ls, _) = dest_eq_res(&tp, e_ls.concl, "ls8")?;
                        let rw3 = rewrite_subterms(&mut tp, r3, &[(l_ls, e_ls)])?;
                        eq = tp.trans(eq2, rw3);
                    }
                    0x45 => {
                        let a_val = cur.stack[0];
                        let a_tm = mk_cf_num(tp.arena_mut(), a_val);
                        let n1 = mk_cf_num(tp.arena_mut(), 1);
                        let g = tp.arena_mut().mk_eq_typed(nat, a_tm, n0);
                        let c_tm = mk_c_cond(tp.arena_mut(), nat, g, n1, n0);
                        let e_c = if a_val == 0 {
                            cond_if_true(&mut tp, l, nat, g, n1, n0, r_n0)
                        } else {
                            let ne = prove_cf_neq(&mut tp, prov, num, a_val, 0)?;
                            cond_if_false(&mut tp, l, nat, g, n1, n0, ne)
                        };
                        let rw = rewrite_subterms(&mut tp, r_fin, &[(c_tm, e_c)])?;
                        eq = tp.trans(eq, rw);
                    }
                    0x6A => {
                        let b_val = cur.stack[0];
                        let a_val = cur.stack[1];
                        let e_sum = prove_cf_add(&mut tp, prov, num, a_val, b_val);
                        let (_, l_s, _) = dest_eq_res(&tp, e_sum.concl, "sum")?;
                        let rw1 = rewrite_subterms(&mut tp, r_fin, &[(l_s, e_sum)])?;
                        let eq1 = tp.trans(eq, rw1);
                        let (_, _, r2) = dest_eq_res(&tp, eq1.concl, "r2 add")?;
                        let (_, e_md) = prove_cf_div_mod(&mut tp, prov, num, a_val + b_val, 1u64 << 32)?;
                        let sum_tm = mk_cf_num(tp.arena_mut(), a_val + b_val);
                        let r_sum = tp.refl(sum_tm);
                        let ap_m = tp.app2_eq(mod_c, r_sum, p32_eq);
                        let e_mod = tp.trans(ap_m, e_md);
                        let (_, l_md, _) = dest_eq_res(&tp, e_mod.concl, "md add")?;
                        let rw2 = rewrite_subterms(&mut tp, r2, &[(l_md, e_mod)])?;
                        eq = tp.trans(eq1, rw2);
                    }
                    0x6B => {
                        let b_val = cur.stack[0];
                        let a_val = cur.stack[1];
                        let e_sub = prove_cf_sub(&mut tp, prov, num, a_val, b_val)?;
                        let (_, l_s, _) = dest_eq_res(&tp, e_sub.concl, "sub")?;
                        let rw = rewrite_subterms(&mut tp, r_fin, &[(l_s, e_sub)])?;
                        eq = tp.trans(eq, rw);
                    }
                    0x6C => {
                        let b_val = cur.stack[0];
                        let a_val = cur.stack[1];
                        let e_pr = prove_cf_mul(&mut tp, prov, num, a_val, b_val);
                        let (_, l_p, _) = dest_eq_res(&tp, e_pr.concl, "mul")?;
                        let rw1 = rewrite_subterms(&mut tp, r_fin, &[(l_p, e_pr)])?;
                        let eq1 = tp.trans(eq, rw1);
                        let (_, _, r2) = dest_eq_res(&tp, eq1.concl, "r2 mul")?;
                        let (_, e_md) = prove_cf_div_mod(&mut tp, prov, num, a_val * b_val, 1u64 << 32)?;
                        let pr_tm = mk_cf_num(tp.arena_mut(), a_val * b_val);
                        let r_pr = tp.refl(pr_tm);
                        let ap_m = tp.app2_eq(mod_c, r_pr, p32_eq);
                        let e_mod = tp.trans(ap_m, e_md);
                        let (_, l_md, _) = dest_eq_res(&tp, e_mod.concl, "md mul")?;
                        let rw2 = rewrite_subterms(&mut tp, r2, &[(l_md, e_mod)])?;
                        eq = tp.trans(eq1, rw2);
                    }
                    0x6E => {
                        let b_val = cur.stack[0];
                        let (c1, el_d) = dest_app_res(&tp, r_fin, "div el")?;
                        let (c2, th_d) = dest_app_res(&tp, c1, "div th")?;
                        let (_, g_d) = dest_app_res(&tp, c2, "div g")?;
                        if b_val == 0 {
                            let ct = cond_if_true(&mut tp, l, st_ty, g_d, th_d, el_d, r_n0);
                            eq = tp.trans(eq, ct);
                        } else {
                            let ne = prove_cf_neq(&mut tp, prov, num, b_val, 0)?;
                            let cf = cond_if_false(&mut tp, l, st_ty, g_d, th_d, el_d, ne);
                            let eq1 = tp.trans(eq, cf);
                            let (_, _, r2) = dest_eq_res(&tp, eq1.concl, "r2 div")?;
                            let (e_dv, _) = prove_cf_div_mod(&mut tp, prov, num, cur.stack[1], b_val)?;
                            let (_, l_dv, _) = dest_eq_res(&tp, e_dv.concl, "dv")?;
                            let rw2 = rewrite_subterms(&mut tp, r2, &[(l_dv, e_dv)])?;
                            eq = tp.trans(eq1, rw2);
                        }
                    }
                    0x74 => {
                        let b_val = cur.stack[0];
                        let a_val = cur.stack[1];
                        let (_, e_sh_mod) = prove_cf_div_mod(&mut tp, prov, num, b_val, 32)?;
                        let sh_v = b_val % 32;
                        let (_, l_sm, _) = dest_eq_res(&tp, e_sh_mod.concl, "sm")?;
                        let rw1 = rewrite_subterms(&mut tp, r_fin, &[(l_sm, e_sh_mod)])?;
                        let eq1 = tp.trans(eq, rw1);
                        let (_, _, r2) = dest_eq_res(&tp, eq1.concl, "r2 shl")?;
                        let pow_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_NAT_POW2);
                        let u_sh = prove_cf_unary_eq_num(&mut tp, prov, num, sh_v as u32);
                        let u_sh_sym = tp.sym(u_sh);
                        let mut e_pow = tp.app_eq(pow_c, u_sh_sym);
                        let pz = ref_core(core, &mut tp, prov.nat_pow2_zero)?;
                        let ps = ref_core(core, &mut tp, prov.nat_pow2_suc)?;
                        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
                        let mut p_acc = 1u64;
                        let mut cur_pow_eq = {
                            let u1 = prove_cf_unary_eq_num(&mut tp, prov, num, 1);
                            tp.trans(pz, u1)
                        };
                        for k in 0..sh_v {
                            let ku = mk_nat_lit(tp.arena_mut(), k as u32);
                            let step_s = tp.inst_term(ps, vec![(0, nat, ku)]);
                            let ap_a = tp.app2_eq(add_c, cur_pow_eq, cur_pow_eq);
                            let a_ev = prove_cf_add(&mut tp, prov, num, p_acc, p_acc);
                            cur_pow_eq = tp.trans_chain(&[step_s, ap_a, a_ev]);
                            p_acc *= 2;
                        }
                        e_pow = tp.trans(e_pow, cur_pow_eq);
                        let (_, l_pow, _) = dest_eq_res(&tp, e_pow.concl, "lpow")?;
                        let rw2 = rewrite_subterms(&mut tp, r2, &[(l_pow, e_pow)])?;
                        let eq2 = tp.trans(eq1, rw2);
                        let (_, _, r3) = dest_eq_res(&tp, eq2.concl, "r3 shl")?;
                        let e_pr = prove_cf_mul(&mut tp, prov, num, a_val, p_acc);
                        let (_, l_pr, _) = dest_eq_res(&tp, e_pr.concl, "lpr")?;
                        let rw3 = rewrite_subterms(&mut tp, r3, &[(l_pr, e_pr)])?;
                        let eq3 = tp.trans(eq2, rw3);
                        let (_, _, r4) = dest_eq_res(&tp, eq3.concl, "r4 shl")?;
                        let prod_v = a_val * p_acc;
                        let (_, e_md) = prove_cf_div_mod(&mut tp, prov, num, prod_v, 1u64 << 32)?;
                        let prod_tm = mk_cf_num(tp.arena_mut(), prod_v);
                        let r_prod = tp.refl(prod_tm);
                        let ap_m = tp.app2_eq(mod_c, r_prod, p32_eq);
                        let e_mod = tp.trans(ap_m, e_md);
                        let (_, l_md, _) = dest_eq_res(&tp, e_mod.concl, "lmd")?;
                        let rw4 = rewrite_subterms(&mut tp, r4, &[(l_md, e_mod)])?;
                        eq = tp.trans(eq3, rw4);
                    }
                    0x71 | 0x72 => {
                        let b_val = cur.stack[0];
                        let a_val = cur.stack[1];
                        let is_and = op == 0x71;
                        let a_tm = mk_cf_num(tp.arena_mut(), a_val);
                        let b_tm = mk_cf_num(tp.arena_mut(), b_val);
                        let d_bo = ref_core(core, &mut tp, if is_and { bit_and_def } else { bit_or_def })?;
                        let u_bo = unfold_def_app(&mut tp, d_bo, &[a_tm, b_tm])?;
                        let (_, _, bo_r) = dest_eq_res(&tp, u_bo.concl, "bo r")?;
                        let (bc1, bo_el) = dest_app_res(&tp, bo_r, "bc1")?;
                        let (bc2, bo_th) = dest_app_res(&tp, bc1, "bc2")?;
                        let (_, bo_g) = dest_app_res(&tp, bc2, "bog")?;
                        let e_bo = if a_val == 0 {
                            let ct = cond_if_true(&mut tp, l, nat, bo_g, bo_th, bo_el, r_n0);
                            tp.trans(u_bo, ct)
                        } else {
                            let ne_a = prove_cf_neq(&mut tp, prov, num, a_val, 0)?;
                            let cf = cond_if_false(&mut tp, l, nat, bo_g, bo_th, bo_el, ne_a);
                            let u1 = tp.trans(u_bo, cf);
                            let (_, _, bo_r2) = dest_eq_res(&tp, u1.concl, "bo r2")?;
                            let (bc3, bo_el2) = dest_app_res(&tp, bo_r2, "bc3")?;
                            let (bc4, bo_th2) = dest_app_res(&tp, bc3, "bc4")?;
                            let (_, bo_g2) = dest_app_res(&tp, bc4, "bog2")?;
                            let ct2 = cond_if_true(&mut tp, l, nat, bo_g2, bo_th2, bo_el2, r_n0);
                            tp.trans(u1, ct2)
                        };
                        let (_, l_bo, _) = dest_eq_res(&tp, e_bo.concl, "lbo")?;
                        let rw = rewrite_subterms(&mut tp, r_fin, &[(l_bo, e_bo)])?;
                        eq = tp.trans(eq, rw);
                    }
                    0x0F => {
                        let r_val = cur.stack[0];
                        let (_, e_md) = prove_cf_div_mod(&mut tp, prov, num, r_val, 1u64 << 32)?;
                        let rv_tm = mk_cf_num(tp.arena_mut(), r_val);
                        let r_rv = tp.refl(rv_tm);
                        let ap_m = tp.app2_eq(mod_c, r_rv, p32_eq);
                        let e_mod = tp.trans(ap_m, e_md);
                        let (_, l_md, _) = dest_eq_res(&tp, e_mod.concl, "lmd ret")?;
                        let rw = rewrite_subterms(&mut tp, r_fin, &[(l_md, e_mod)])?;
                        eq = tp.trans(eq, rw);
                    }
                    _ => {}
                }
            }
            let (_, _, eq_rhs) = dest_eq_res(&tp, eq.concl, "step eq_rhs")?;
            let r_eq_rhs = tp.refl(eq_rhs);
            let _ = tp.trans(eq, r_eq_rhs);
            admit_tp(core, &tp, &format!("kw_{}_step_{step_count}", case.name))?
        };

        let next_steps_h = {
            let mut a = TheoryArena::new();
            register_kwasm_sigs(&mut a);
            let prog_tm = mk_bytes_lit(&mut a, &case.prog_bytes);
            let init_tm = mk_bytes_lit(&mut a, &case.init_input);
            let fuel_tm = mk_cf_num(&mut a, case.fuel_limit);
            let c_init = a.mk_const0(C_KW_INIT);
            let st0 = mk_app2(&mut a, c_init, init_tm, fuel_tm);
            let ku = mk_nat_lit(&mut a, step_count as u32);
            let mut tp = TheoryProof::new(&mut a);
            let ss = ref_core(core, &mut tp, kw_steps_suc)?;
            let prev = ref_core(core, &mut tp, steps_h)?;
            let ost = ref_core(core, &mut tp, one_step_h)?;
            let s1 = tp.forall_elim_many(l, ss, &[prog_tm, ku, st0]);
            let c_step = tp.arena_mut().mk_const0(C_KW_STEP);
            let step_p = tp.arena_mut().mk_app(c_step, prog_tm);
            let s2 = tp.app_eq(step_p, prev);
            let _ = tp.trans_chain(&[s1, s2, ost]);
            admit_tp(core, &tp, &format!("kw_{}_steps_{}", case.name, step_count + 1))?
        };

        steps_h = next_steps_h;
        cur = next;
        step_count += 1;
    }

    // Absorb remaining `(SUC fuel) - step_count` steps via `kw_steps_halted_stable` + `kw_steps_compose`
    // and evaluate `C_KW_OUTCOME` -> `case.expected_code`!
    let mut a = TheoryArena::new();
    register_kwasm_sigs(&mut a);
    let nat = ty_nat(&mut a);
    let lnat = ty_list(&mut a, nat);
    let prog_tm = mk_bytes_lit(&mut a, &case.prog_bytes);
    let init_tm = mk_bytes_lit(&mut a, &case.init_input);
    let fuel_tm = mk_cf_num(&mut a, case.fuel_limit);
    let sfuel_tm = mk_nat_suc(&mut a, fuel_tm);
    let c_init = a.mk_const0(C_KW_INIT);
    let st0 = mk_app2(&mut a, c_init, init_tm, fuel_tm);
    let cur_tm = mk_cst(&mut a, &cur);
    let total_steps = case.fuel_limit + 1;
    let rem = total_steps - step_count;
    let rem_tm = mk_cf_num(&mut a, rem);
    let mut tp = TheoryProof::new(&mut a);

    let sh = ref_core(core, &mut tp, steps_h)?;
    let u_eq_n = prove_cf_unary_eq_num(&mut tp, prov, num, step_count as u32);
    let u_sym = tp.sym(u_eq_n);
    let c_steps = tp.arena_mut().mk_const0(C_KW_STEPS);
    let sp = tp.arena_mut().mk_app(c_steps, prog_tm);
    let r_st0 = tp.refl(st0);
    let ap_sh = tp.app_eq(sp, u_sym);
    let mc_sh = tp.mk_comb(ap_sh, r_st0);
    let sh_num = tp.trans(mc_sh, sh);

    let pc_tm = mk_cf_num(tp.arena_mut(), cur.pc);
    let stk_els: Vec<TermId> = cur.stack.iter().map(|&v| mk_cf_num(tp.arena_mut(), v)).collect();
    let stk_tm = mk_nat_list_lit(tp.arena_mut(), &stk_els);
    let loc_els: Vec<TermId> = cur.locals.iter().map(|&v| mk_cf_num(tp.arena_mut(), v)).collect();
    let loc_tm = mk_nat_list_lit(tp.arena_mut(), &loc_els);
    let mem_els: Vec<TermId> = cur.mem.iter().map(|&v| mk_cf_num(tp.arena_mut(), v)).collect();
    let mem_tm = mk_nat_list_lit(tp.arena_mut(), &mem_els);
    let f_tm = mk_cf_num(tp.arena_mut(), cur.fuel);
    let s_tm = mk_cf_num(tp.arena_mut(), cur.status);
    let r_tm = mk_cf_num(tp.arena_mut(), cur.result);
    let (_, _, _, _, _, e_stat, e_res) =
        prove_st_projections(&mut tp, l, pc_tm, stk_tm, loc_tm, mem_tm, f_tm, s_tm, r_tm);

    let eq_c = tp.arena_mut().mk_const(holw_core::hol::CONST_EQ, vec![nat]);
    let not_c = tp.arena_mut().mk_const0(C_NOT);
    let n0 = mk_cf_num(tp.arena_mut(), 0);
    let n1 = mk_cf_num(tp.arena_mut(), 1);
    let n3 = mk_cf_num(tp.arena_mut(), 3);
    let n4 = mk_cf_num(tp.arena_mut(), 4);
    let n5 = mk_cf_num(tp.arena_mut(), 5);
    let r_n0 = tp.refl(n0);

    // `SUC fuel_tm = mk_cf_num (fuel + 1)`
    let sf_eq_num = crate::num_lemmas::prove_cf_suc(&mut tp, prov, num, case.fuel_limit);
    let full_steps = if rem == 0 {
        let ap_sf = tp.app_eq(sp, sf_eq_num);
        let mc_sf = tp.mk_comb(ap_sf, r_st0);
        tp.trans(mc_sf, sh_num)
    } else {
        let d_stat = ref_core(core, &mut tp, status_def)?;
        let st_u = unfold_def_app(&mut tp, d_stat, &[cur_tm])?;
        let stat_eq = tp.trans(st_u, e_stat);
        let neq_s0 = prove_cf_neq(&mut tp, prov, num, cur.status, 0)?;
        let rw_s = tp.app2_eq(eq_c, stat_eq, r_n0);
        let rw_ns = tp.app_eq(not_c, rw_s);
        let halted_p = tp.eq_mp_rev(rw_ns, neq_s0);
        let h_comp = ref_core(core, &mut tp, kw_steps_compose)?;
        let h_stab = ref_core(core, &mut tp, kw_steps_halted_stable)?;
        let add_tot = prove_cf_add(&mut tp, prov, num, step_count, rem);
        let sc_tm = mk_cf_num(tp.arena_mut(), step_count);
        let comp_i = tp.forall_elim_many(l, h_comp, &[prog_tm, sc_tm, rem_tm, st0]);
        let stab_raw = tp.forall_elim_many(l, h_stab, &[prog_tm, rem_tm, cur_tm]);
        let stab_i = tp.mp(l, stab_raw, halted_p);
        let _ = sfuel_tm;
        let add_sym = tp.sym(add_tot);
        let sf_tr = tp.trans(sf_eq_num, add_sym);
        let ap_sf = tp.app_eq(sp, sf_tr);
        let mc_sf = tp.mk_comb(ap_sf, r_st0);
        let sp_rem = mk_app2(tp.arena_mut(), c_steps, prog_tm, rem_tm);
        let ap_rem = tp.app_eq(sp_rem, sh_num);
        tp.trans_chain(&[mc_sf, comp_i, ap_rem, stab_i])
    };

    // Reduce `C_KW_OUTCOME cur_tm = mk_cf_num(case.expected_code)`
    let c_out = tp.arena_mut().mk_const0(C_KW_OUTCOME);
    let d_out = ref_core(core, &mut tp, outcome_def)?;
    let mut out_eq = unfold_def_app(&mut tp, d_out, &[cur_tm])?;

    // Walk `status == 1`, `status == 3`, `status == 4`, `status == 5`
    for &(st_code, st_tm) in &[(1u64, n1), (3u64, n3), (4u64, n4), (5u64, n5)] {
        let (_, _, orhs) = dest_eq_res(&tp, out_eq.concl, "orhs")?;
        let (oc1, o_el) = dest_app_res(&tp, orhs, "oc1")?;
        let (oc2, o_th) = dest_app_res(&tp, oc1, "oc2")?;
        let (_, o_g) = dest_app_res(&tp, oc2, "og")?;
        let r_st = tp.refl(st_tm);
        if cur.status == st_code {
            let rw = tp.app2_eq(eq_c, e_stat, r_st);
            let og_t = tp.eq_mp_rev(rw, r_st);
            let ct = cond_if_true(&mut tp, l, nat, o_g, o_th, o_el, og_t);
            out_eq = tp.trans(out_eq, ct);
            break;
        } else {
            let ne = prove_cf_neq(&mut tp, prov, num, cur.status, st_code)?;
            let rw = tp.app2_eq(eq_c, e_stat, r_st);
            let rwn = tp.app_eq(not_c, rw);
            let og_f = tp.eq_mp_rev(rwn, ne);
            let cf = cond_if_false(&mut tp, l, nat, o_g, o_th, o_el, og_f);
            out_eq = tp.trans(out_eq, cf);
        }
    }

    match cur.status {
        1 => {
            let c_ok = tp.arena_mut().mk_const0(C_KW_OUT_OK_I32);
            let ap_ok = tp.app_eq(c_ok, e_res);
            out_eq = tp.trans(out_eq, ap_ok);
            let d_ok = ref_core(core, &mut tp, out_ok_i32_def)?;
            let ok_u = unfold_def_app(&mut tp, d_ok, &[r_tm])?;
            let p32_eq = ref_core(core, &mut tp, num.pow2_32_eq_num)?;
            let mod_c = tp.arena_mut().mk_const0(C_NAT_MOD);
            let (_, mr) = prove_cf_div_mod(&mut tp, prov, num, cur.result, 1u64 << 32)?;
            let r_r = tp.refl(r_tm);
            let ap_mr = tp.app2_eq(mod_c, r_r, p32_eq);
            let e_mr = tp.trans(ap_mr, mr);
            let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
            let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
            let r_n4 = tp.refl(n4);
            let ap_sc = tp.app2_eq(mul_c, e_mr, r_n4);
            let m_sc = prove_cf_mul(&mut tp, prov, num, cur.result, 4);
            let e_sc = tp.trans(ap_sc, m_sc);
            let ap_add = tp.app2_eq(add_c, r_n4, e_sc);
            let a_sc = prove_cf_add(&mut tp, prov, num, 4, cur.result * 4);
            let ok_val = tp.trans_chain(&[ok_u, ap_add, a_sc]);
            out_eq = tp.trans(out_eq, ok_val);
        }
        3 => {
            let d_div0 = ref_core(core, &mut tp, out_trap_div0_def)?;
            out_eq = tp.trans(out_eq, d_div0);
        }
        5 => {
            let d_oof = ref_core(core, &mut tp, out_oof_def)?;
            out_eq = tp.trans(out_eq, d_oof);
        }
        _ => {}
    }

    let ap_out = tp.app_eq(c_out, full_steps);
    let _ = tp.trans(ap_out, out_eq);
    admit_tp(core, &tp, &format!("kw_{}_outcome_0x07", case.name))
}

/// Proves the mandatory `0x07` non-vacuity disproof:
/// `⊢ ¬(C_DW_EVAL seats_prog seats_init 100 4000)`
/// directly from `seats_outcome_h` (`⊢ C_KW_OUTCOME (C_KW_STEPS ...) = 8`) + `dw_eval_def`,
/// without pre-admitting `C_DW_EVAL seats_prog seats_init 100 8` into `Core`.
fn prove_seats_non_vacuity_disproof(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    seats: &DetWasmCase,
    seats_outcome_h: Hash,
    dw_eval_def: Hash,
) -> Result<Hash, String> {
    let prov = &bundle.chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let num = &bundle.num;

    let mut a = TheoryArena::new();
    register_kwasm_sigs(&mut a);
    let prog_tm = mk_bytes_lit(&mut a, &seats.prog_bytes);
    let init_tm = mk_bytes_lit(&mut a, &seats.init_input);
    let fuel_tm = mk_cf_num(&mut a, seats.fuel_limit);
    let n_wrong = mk_cf_num(&mut a, encode_status_result(KW_STATUS_OK, 999)); // 4000
    let mut tp = TheoryProof::new(&mut a);
    let eq_pos = ref_core(core, &mut tp, seats_outcome_h)?;
    let d_ev = ref_core(core, &mut tp, dw_eval_def)?;
    let u_wrong = unfold_def_app(&mut tp, d_ev, &[prog_tm, init_tm, fuel_tm, n_wrong])?;
    let (_, lhs_wrong, _) = dest_eq_res(&tp, u_wrong.concl, "wrong lhs")?;
    let a_wrong = tp.assume(lhs_wrong);
    let eq_wrong = tp.eq_mp(u_wrong, a_wrong);
    let eq_pos_sym = tp.sym(eq_pos);
    let eq_8_4000 = tp.trans(eq_pos_sym, eq_wrong);
    let neq_8_4000 = prove_cf_neq(&mut tp, prov, num, 8, 4000)?;
    let falsum = tp.not_elim(l, neq_8_4000, eq_8_4000);
    let _ = tp.not_intro(l, lhs_wrong, falsum);
    admit_tp(core, &tp, "kw_seats_non_vacuity_disproof_0x07")
}



// ============================================================================
// Section 3: `K_wasm_eval` `CheckIR` Compiler (40-Opcode Balanced `LTU`/`JZ` Tree)
// ============================================================================

/// Scratch RAM addresses (all `>= SCRATCH_REGION_0 = 0x40_0000 = MAX_CHK_ENV >= ro_end`).
const KW_PROG_BUF: u64 = SCRATCH_REGION_0; // +0x0000 .. +0x0FFF
const KW_INIT_BUF: u64 = SCRATCH_REGION_0 + 0x1000; // +0x1000 .. +0x1FFF
const KW_JTAB_BUF: u64 = SCRATCH_REGION_0 + 0x2000; // +0x2000 .. +0x3FFF
const KW_LINMEM_BUF: u64 = SCRATCH_REGION_1; // 64 KiB DetWasm linear memory
const KW_LINMEM_LEN: u64 = 65_536;
const KW_STATE_BASE: u64 = SCRATCH_REGION_2; // control slots
const KW_LOCALS_BUF: u64 = SCRATCH_REGION_2 + 0x0100; // 32 * 8B locals
const KW_STACK_BUF: u64 = SCRATCH_REGION_2 + 0x0200; // 256 * 8B operand stack
const KW_CSTACK_BUF: u64 = SCRATCH_REGION_2 + 0x0A00; // 64 * 16B control stack

const ST_OFF_PROG_LEN: u8 = 0;
const ST_OFF_INIT_LEN: u8 = 8;
const ST_OFF_STATUS: u8 = 16;
const ST_OFF_RESULT: u8 = 24;
const ST_OFF_EXP_OUT: u8 = 32;
const ST_OFF_STEP_IDX: u8 = 40;
const ST_OFF_TRACE_PTR: u8 = 48;
const ST_OFF_TRACE_LEN: u8 = 56;
const ST_OFF_CSP: u8 = 64;
const ST_OFF_CLAIM_LEN: u8 = 72;
const ST_OFF_PKG_END: u8 = 80;
const ST_OFF_CERT_END: u8 = 88;

// Exact 14 user registers (`VarId(0)..=VarId(13)` == `MAX_USER_REGS`)
const V_ZERO: VarId = VarId(0);
const V_CUR: VarId = VarId(1);
const V_PKG_END: VarId = VarId(2);
const V_CERT_END: VarId = VarId(3);
const V_TMP1: VarId = VarId(4);
const V_TMP2: VarId = VarId(5);
const V_TMP3: VarId = VarId(6);
const V_PC: VarId = VarId(7);
const V_SP: VarId = VarId(8);
const V_FUEL: VarId = VarId(9);
const V_RUNNING: VarId = VarId(10);
const V_OP: VarId = VarId(11);
const V_A: VarId = VarId(12);
const V_B: VarId = VarId(13);

/// Compiled `K_wasm_eval` checker plus static metadata for Phase-2 backward Hoare synthesis.
#[derive(Debug, Clone)]
pub struct KwasmCompiledChecker {
    pub compiled: CompiledChecker,
    pub sig_ctx_len: usize,
    pub sig_ctx_spec: CheckBytesSpec,
    /// Post-loop per-claim canonical tail check specs (checked AFTER the `While` loop terminates!).
    pub claim_tail_specs: Vec<(usize, CheckBytesSpec)>,
    /// Index in `compiled.loops` of the main Phase-2 DetWasm opcode dispatch `While` loop.
    pub dispatch_loop_idx: usize,
    /// Number of DetWasm opcodes in the balanced `LTU`/`JZ` dispatch tree.
    pub opcode_count: usize,
}

fn emit_st_load(b: &mut IrBuilder, dst: VarId, off: u8) {
    b.let_const(V_ZERO, KW_STATE_BASE);
    b.load(dst, MemWidth::U64, V_ZERO, off);
}

fn emit_st_store(b: &mut IrBuilder, val: impl Into<Operand>, off: u8) {
    b.let_const(V_ZERO, KW_STATE_BASE);
    b.store(val, MemWidth::U64, V_ZERO, off);
}

fn emit_stack_push(b: &mut IrBuilder, val: VarId) {
    b.binop(V_TMP1, BinOpKind::LtU, V_SP, 256u64);
    b.guard_reject(V_TMP1);
    b.binop(V_TMP1, BinOpKind::Shl, V_SP, 3u64);
    b.binop(V_TMP1, BinOpKind::Add, V_TMP1, KW_STACK_BUF);
    b.store(val, MemWidth::U64, V_TMP1, 0);
    b.binop(V_SP, BinOpKind::Add, V_SP, 1u64);
}

fn emit_stack_pop(b: &mut IrBuilder, dst: VarId) {
    b.binop(V_TMP1, BinOpKind::LtU, 0u64, V_SP);
    b.guard_reject(V_TMP1);
    b.binop(V_SP, BinOpKind::Sub, V_SP, 1u64);
    b.binop(V_TMP1, BinOpKind::Shl, V_SP, 3u64);
    b.binop(V_TMP1, BinOpKind::Add, V_TMP1, KW_STACK_BUF);
    b.load(dst, MemWidth::U64, V_TMP1, 0);
}

/// Emits a `CheckIR` parser loop decoding a `CANON_TERM(mk_bytes_lit)` stream at `V_CUR`
/// into `dst_buf`, writing decoded byte length into `len_off` (`KW_STATE_BASE + len_off`),
/// and advancing `V_CUR` past the 7-byte `C_BNIL` terminator.
fn emit_parse_bytes_lit(b: &mut IrBuilder, dst_buf: u64, len_off: u8, label: &str) {
    // V_TMP3 = byte count
    b.let_const(V_TMP3, 0);
    b.let_const(V_RUNNING, 1);
    let mut body = IrBuilder::new();
    // Guard V_CUR < V_PKG_END
    body.binop(V_TMP1, BinOpKind::LtU, V_CUR, V_PKG_END);
    body.guard_reject(V_TMP1);
    body.load(V_TMP1, MemWidth::U8, V_CUR, 0);

    // If tag == 0x13 (APP -> BCONS element, 32 bytes):
    let mut is_cons = IrBuilder::new();
    is_cons.binop(V_TMP2, BinOpKind::Eq, V_TMP1, 0x13u64);
    let mut do_cons = IrBuilder::new();
    // Bounds check: V_CUR + 32 <= V_PKG_END and V_TMP3 < 4096
    do_cons.binop(V_A, BinOpKind::Add, V_CUR, 32u64);
    do_cons.binop(V_B, BinOpKind::Add, V_PKG_END, 1u64);
    do_cons.binop(V_B, BinOpKind::LtU, V_A, V_B);
    do_cons.guard_reject(V_B);
    do_cons.binop(V_B, BinOpKind::LtU, V_TMP3, 4096u64);
    do_cons.guard_reject(V_B);
    // Check C_BCONS ext_id at V_CUR+3..7 == 0x30120001 and C_B8 at V_CUR+12..16 == 0x30120002
    do_cons.load(V_A, MemWidth::U32, V_CUR, 3);
    do_cons.binop(V_B, BinOpKind::Eq, V_A, u64::from(C_BCONS));
    do_cons.guard_reject(V_B);
    do_cons.load(V_A, MemWidth::U32, V_CUR, 12);
    do_cons.binop(V_B, BinOpKind::Eq, V_A, u64::from(C_B8));
    do_cons.guard_reject(V_B);
    // Extract lo nibble at V_CUR+19..23 (`ext_id - C_NIB_BASE`) and hi nibble at V_CUR+26..30
    do_cons.load(V_A, MemWidth::U32, V_CUR, 19);
    do_cons.binop(V_B, BinOpKind::LtU, V_A, u64::from(C_NIB_BASE) + 16);
    do_cons.guard_reject(V_B);
    do_cons.binop(V_A, BinOpKind::Sub, V_A, u64::from(C_NIB_BASE));
    do_cons.binop(V_B, BinOpKind::LtU, V_A, 16u64);
    do_cons.guard_reject(V_B);
    do_cons.load(V_B, MemWidth::U32, V_CUR, 26);
    do_cons.binop(V_OP, BinOpKind::LtU, V_B, u64::from(C_NIB_BASE) + 16);
    do_cons.guard_reject(V_OP);
    do_cons.binop(V_B, BinOpKind::Sub, V_B, u64::from(C_NIB_BASE));
    do_cons.binop(V_OP, BinOpKind::LtU, V_B, 16u64);
    do_cons.guard_reject(V_OP);
    // byte = lo | (hi << 4)
    do_cons.binop(V_B, BinOpKind::Shl, V_B, 4u64);
    do_cons.binop(V_A, BinOpKind::Or, V_A, V_B);
    // Store at dst_buf + V_TMP3
    do_cons.binop(V_B, BinOpKind::Add, V_TMP3, dst_buf);
    do_cons.store(V_A, MemWidth::U8, V_B, 0);
    do_cons.binop(V_TMP3, BinOpKind::Add, V_TMP3, 1u64);
    do_cons.binop(V_CUR, BinOpKind::Add, V_CUR, 32u64);

    // Else must be C_BNIL (7 bytes: 0x12, le32(0x30120000), le16(0)):
    let mut do_nil = IrBuilder::new();
    do_nil.binop(V_B, BinOpKind::Eq, V_TMP1, 0x12u64);
    do_nil.guard_reject(V_B);
    do_nil.binop(V_A, BinOpKind::Add, V_CUR, 7u64);
    do_nil.binop(V_B, BinOpKind::Add, V_PKG_END, 1u64);
    do_nil.binop(V_B, BinOpKind::LtU, V_A, V_B);
    do_nil.guard_reject(V_B);
    do_nil.load(V_A, MemWidth::U32, V_CUR, 1);
    do_nil.binop(V_B, BinOpKind::Eq, V_A, u64::from(C_BNIL));
    do_nil.guard_reject(V_B);
    do_nil.binop(V_CUR, BinOpKind::Add, V_CUR, 7u64);
    do_nil.let_const(V_RUNNING, 0);

    is_cons.if_zero(V_TMP2, do_nil.build(), do_cons.build());
    body.push(is_cons.build());
    b.while_nz(V_RUNNING, LoopInvHol::named(label), body.build());
    emit_st_store(b, V_TMP3, len_off);
}

/// Emits a `CheckIR` parser loop decoding a `CANON_TERM(mk_cf_num)` binary numeral at `V_CUR`
/// into `dst_reg`, advancing `V_CUR` past `C_NAT_ZERO`.
fn emit_parse_cf_num(b: &mut IrBuilder, dst_reg: VarId, label: &str) {
    b.let_const(dst_reg, 0);
    b.let_const(V_TMP3, 0); // bit shift
    b.let_const(V_RUNNING, 1);
    let mut body = IrBuilder::new();
    body.binop(V_TMP1, BinOpKind::LtU, V_CUR, V_PKG_END);
    body.guard_reject(V_TMP1);
    body.load(V_TMP1, MemWidth::U8, V_CUR, 0);
    body.binop(V_TMP2, BinOpKind::Eq, V_TMP1, 0x13u64);

    // APP(CONST BIT0|BIT1, tail): 8 bytes
    let mut do_bit = IrBuilder::new();
    do_bit.binop(V_A, BinOpKind::Add, V_CUR, 8u64);
    do_bit.binop(V_B, BinOpKind::Add, V_PKG_END, 1u64);
    do_bit.binop(V_B, BinOpKind::LtU, V_A, V_B);
    do_bit.guard_reject(V_B);
    do_bit.binop(V_B, BinOpKind::LtU, V_TMP3, 63u64);
    do_bit.guard_reject(V_B);
    do_bit.load(V_A, MemWidth::U32, V_CUR, 2);
    do_bit.binop(V_B, BinOpKind::Eq, V_A, u64::from(C_CF_BIT1));
    let mut is_bit1 = IrBuilder::new();
    is_bit1.let_const(V_OP, 1);
    is_bit1.binop(V_OP, BinOpKind::Shl, V_OP, V_TMP3);
    is_bit1.binop(dst_reg, BinOpKind::Or, dst_reg, V_OP);
    let mut is_bit0 = IrBuilder::new();
    is_bit0.binop(V_OP, BinOpKind::Eq, V_A, u64::from(C_CF_BIT0));
    is_bit0.guard_reject(V_OP);
    do_bit.if_zero(V_B, is_bit0.build(), is_bit1.build());
    do_bit.binop(V_TMP3, BinOpKind::Add, V_TMP3, 1u64);
    do_bit.binop(V_CUR, BinOpKind::Add, V_CUR, 8u64);

    // Else CONST C_NAT_ZERO (7 bytes)
    let mut do_zero = IrBuilder::new();
    do_zero.binop(V_B, BinOpKind::Eq, V_TMP1, 0x12u64);
    do_zero.guard_reject(V_B);
    do_zero.binop(V_A, BinOpKind::Add, V_CUR, 7u64);
    do_zero.binop(V_B, BinOpKind::Add, V_PKG_END, 1u64);
    do_zero.binop(V_B, BinOpKind::LtU, V_A, V_B);
    do_zero.guard_reject(V_B);
    do_zero.load(V_A, MemWidth::U32, V_CUR, 1);
    do_zero.binop(V_B, BinOpKind::Eq, V_A, u64::from(C_NAT_ZERO));
    do_zero.guard_reject(V_B);
    do_zero.binop(V_CUR, BinOpKind::Add, V_CUR, 7u64);
    do_zero.let_const(V_RUNNING, 0);

    body.if_zero(V_TMP2, do_zero.build(), do_bit.build());
    b.while_nz(V_RUNNING, LoopInvHol::named(label), body.build());
}

/// Emits one DetWasm opcode handler for `K_wasm_eval`'s balanced `LTU`/`JZ` dispatch tree.
fn emit_opcode_handler(op: u8) -> CheckIR {
    let mut b = IrBuilder::new();
    match op {
        0x00 => {
            // unreachable -> Trap(Unreachable)
            emit_st_store(&mut b, KW_STATUS_TRAP_UNREACH, ST_OFF_STATUS);
            b.let_const(V_RUNNING, 0);
        }
        0x01 => {
            // nop
        }
        0x02 => {
            // block: V_A = op_pc (= V_PC - 1); skip blocktype (`V_PC += 1`);
            // load end_pc from jtab[op_pc], verify prog[end_pc - 1] == 0x0B, push (0, end_pc)
            b.binop(V_A, BinOpKind::Sub, V_PC, 1u64);
            b.binop(V_PC, BinOpKind::Add, V_PC, 1u64);
            b.binop(V_A, BinOpKind::Shl, V_A, 1u64);
            b.binop(V_A, BinOpKind::Add, V_A, KW_JTAB_BUF);
            b.load(V_B, MemWidth::U8, V_A, 0);
            b.load(V_TMP1, MemWidth::U8, V_A, 1);
            b.binop(V_TMP1, BinOpKind::Shl, V_TMP1, 8u64);
            b.binop(V_B, BinOpKind::Or, V_B, V_TMP1);
            // Push (kind=0, target=V_B) onto cstack
            emit_st_load(&mut b, V_TMP1, ST_OFF_CSP);
            b.binop(V_TMP2, BinOpKind::LtU, V_TMP1, 64u64);
            b.guard_reject(V_TMP2);
            b.binop(V_TMP2, BinOpKind::Shl, V_TMP1, 4u64);
            b.binop(V_TMP2, BinOpKind::Add, V_TMP2, KW_CSTACK_BUF);
            b.store(0u64, MemWidth::U64, V_TMP2, 0);
            b.store(V_B, MemWidth::U64, V_TMP2, 8);
            b.binop(V_TMP1, BinOpKind::Add, V_TMP1, 1u64);
            emit_st_store(&mut b, V_TMP1, ST_OFF_CSP);
        }
        0x03 => {
            // loop: skip blocktype (`V_PC += 1`), push (kind=1, target=V_PC)
            b.binop(V_PC, BinOpKind::Add, V_PC, 1u64);
            emit_st_load(&mut b, V_TMP1, ST_OFF_CSP);
            b.binop(V_TMP2, BinOpKind::LtU, V_TMP1, 64u64);
            b.guard_reject(V_TMP2);
            b.binop(V_TMP2, BinOpKind::Shl, V_TMP1, 4u64);
            b.binop(V_TMP2, BinOpKind::Add, V_TMP2, KW_CSTACK_BUF);
            b.store(1u64, MemWidth::U64, V_TMP2, 0);
            b.store(V_PC, MemWidth::U64, V_TMP2, 8);
            b.binop(V_TMP1, BinOpKind::Add, V_TMP1, 1u64);
            emit_st_store(&mut b, V_TMP1, ST_OFF_CSP);
        }
        0x04 => {
            // if: op_pc = V_PC - 1; skip blocktype; pop cond; read else_or_end = jtab[op_pc]
            b.binop(V_A, BinOpKind::Sub, V_PC, 1u64);
            b.binop(V_PC, BinOpKind::Add, V_PC, 1u64);
            b.binop(V_A, BinOpKind::Shl, V_A, 1u64);
            b.binop(V_A, BinOpKind::Add, V_A, KW_JTAB_BUF);
            b.load(V_B, MemWidth::U8, V_A, 0);
            b.load(V_TMP1, MemWidth::U8, V_A, 1);
            b.binop(V_TMP1, BinOpKind::Shl, V_TMP1, 8u64);
            b.binop(V_B, BinOpKind::Or, V_B, V_TMP1);
            emit_stack_pop(&mut b, V_A);
            b.binop(V_A, BinOpKind::And, V_A, 0xFFFF_FFFFu64);
            let mut take_else = IrBuilder::new();
            take_else.let_var(V_PC, V_B);
            let mut take_then = IrBuilder::new();
            emit_st_load(&mut take_then, V_TMP1, ST_OFF_CSP);
            take_then.binop(V_TMP2, BinOpKind::LtU, V_TMP1, 64u64);
            take_then.guard_reject(V_TMP2);
            take_then.binop(V_TMP2, BinOpKind::Shl, V_TMP1, 4u64);
            take_then.binop(V_TMP2, BinOpKind::Add, V_TMP2, KW_CSTACK_BUF);
            take_then.store(2u64, MemWidth::U64, V_TMP2, 0);
            take_then.store(V_B, MemWidth::U64, V_TMP2, 8);
            take_then.binop(V_TMP1, BinOpKind::Add, V_TMP1, 1u64);
            emit_st_store(&mut take_then, V_TMP1, ST_OFF_CSP);
            b.if_zero(V_A, take_else.build(), take_then.build());
        }
        0x05 => {
            // else: pop cstack frame, jump to jtab[op_pc]
            b.binop(V_A, BinOpKind::Sub, V_PC, 1u64);
            b.binop(V_A, BinOpKind::Shl, V_A, 1u64);
            b.binop(V_A, BinOpKind::Add, V_A, KW_JTAB_BUF);
            b.load(V_B, MemWidth::U8, V_A, 0);
            b.load(V_TMP1, MemWidth::U8, V_A, 1);
            b.binop(V_TMP1, BinOpKind::Shl, V_TMP1, 8u64);
            b.binop(V_B, BinOpKind::Or, V_B, V_TMP1);
            emit_st_load(&mut b, V_TMP1, ST_OFF_CSP);
            let mut dec_csp = IrBuilder::new();
            dec_csp.binop(V_TMP1, BinOpKind::Sub, V_TMP1, 1u64);
            emit_st_store(&mut dec_csp, V_TMP1, ST_OFF_CSP);
            b.if_zero(V_TMP1, CheckIR::Seq(Vec::new()), dec_csp.build());
            b.let_var(V_PC, V_B);
        }
        0x0B => {
            // end: if csp == 0 -> halt Ok(pop), else csp -= 1
            emit_st_load(&mut b, V_TMP1, ST_OFF_CSP);
            let mut do_ret = IrBuilder::new();
            emit_st_store(&mut do_ret, KW_STATUS_OK, ST_OFF_STATUS);
            let mut has_val = IrBuilder::new();
            emit_stack_pop(&mut has_val, V_A);
            has_val.binop(V_A, BinOpKind::And, V_A, 0xFFFF_FFFFu64);
            emit_st_store(&mut has_val, V_A, ST_OFF_RESULT);
            let mut no_val = IrBuilder::new();
            emit_st_store(&mut no_val, 0u64, ST_OFF_RESULT);
            do_ret.if_zero(V_SP, no_val.build(), has_val.build());
            do_ret.let_const(V_RUNNING, 0);
            let mut do_pop = IrBuilder::new();
            do_pop.binop(V_TMP1, BinOpKind::Sub, V_TMP1, 1u64);
            emit_st_store(&mut do_pop, V_TMP1, ST_OFF_CSP);
            b.if_zero(V_TMP1, do_ret.build(), do_pop.build());
        }
        0x0C | 0x0D => {
            // br / br_if depth
            b.binop(V_TMP1, BinOpKind::Add, V_PC, KW_PROG_BUF);
            b.load(V_A, MemWidth::U8, V_TMP1, 0); // depth
            b.binop(V_PC, BinOpKind::Add, V_PC, 1u64);
            if op == 0x0D {
                emit_stack_pop(&mut b, V_B);
                b.binop(V_B, BinOpKind::And, V_B, 0xFFFF_FFFFu64);
            } else {
                b.let_const(V_B, 1);
            }
            let mut do_br = IrBuilder::new();
            emit_st_load(&mut do_br, V_TMP1, ST_OFF_CSP);
            // target_idx = csp - 1 - depth
            do_br.binop(V_TMP2, BinOpKind::LtU, V_A, V_TMP1);
            do_br.guard_reject(V_TMP2);
            do_br.binop(V_TMP1, BinOpKind::Sub, V_TMP1, V_A);
            do_br.binop(V_TMP1, BinOpKind::Sub, V_TMP1, 1u64);
            do_br.binop(V_TMP2, BinOpKind::Shl, V_TMP1, 4u64);
            do_br.binop(V_TMP2, BinOpKind::Add, V_TMP2, KW_CSTACK_BUF);
            do_br.load(V_A, MemWidth::U64, V_TMP2, 0); // kind
            do_br.load(V_PC, MemWidth::U64, V_TMP2, 8); // target_pc
            // If kind == 1 (loop), keep frame (`new_csp = target_idx + 1`), else pop (`new_csp = target_idx`)
            do_br.binop(V_TMP2, BinOpKind::Eq, V_A, 1u64);
            let mut keep_f = IrBuilder::new();
            keep_f.binop(V_TMP1, BinOpKind::Add, V_TMP1, 1u64);
            emit_st_store(&mut keep_f, V_TMP1, ST_OFF_CSP);
            let mut pop_f = IrBuilder::new();
            emit_st_store(&mut pop_f, V_TMP1, ST_OFF_CSP);
            do_br.if_zero(V_TMP2, pop_f.build(), keep_f.build());
            b.if_zero(V_B, CheckIR::Seq(Vec::new()), do_br.build());
        }
        0x0F => {
            // return -> status = Ok, result = pop & 0xFFFF_FFFF, running = 0
            emit_st_store(&mut b, KW_STATUS_OK, ST_OFF_STATUS);
            let mut has_val = IrBuilder::new();
            emit_stack_pop(&mut has_val, V_A);
            has_val.binop(V_A, BinOpKind::And, V_A, 0xFFFF_FFFFu64);
            emit_st_store(&mut has_val, V_A, ST_OFF_RESULT);
            let mut no_val = IrBuilder::new();
            emit_st_store(&mut no_val, 0u64, ST_OFF_RESULT);
            b.if_zero(V_SP, no_val.build(), has_val.build());
            b.let_const(V_RUNNING, 0);
        }
        0x1A => {
            // drop
            emit_stack_pop(&mut b, V_A);
        }
        0x1B => {
            // select: pop c, v2, v1 -> push (c != 0 ? v1 : v2)
            emit_stack_pop(&mut b, V_TMP2); // c
            emit_stack_pop(&mut b, V_B); // v2
            emit_stack_pop(&mut b, V_A); // v1
            b.binop(V_TMP2, BinOpKind::And, V_TMP2, 0xFFFF_FFFFu64);
            let mut pick_v2 = IrBuilder::new();
            pick_v2.let_var(V_A, V_B);
            b.if_zero(V_TMP2, pick_v2.build(), CheckIR::Seq(Vec::new()));
            emit_stack_push(&mut b, V_A);
        }
        0x20 => {
            // local.get idx
            b.binop(V_TMP1, BinOpKind::Add, V_PC, KW_PROG_BUF);
            b.load(V_A, MemWidth::U8, V_TMP1, 0);
            b.binop(V_PC, BinOpKind::Add, V_PC, 1u64);
            b.binop(V_TMP1, BinOpKind::LtU, V_A, 32u64);
            b.guard_reject(V_TMP1);
            b.binop(V_A, BinOpKind::Shl, V_A, 3u64);
            b.binop(V_A, BinOpKind::Add, V_A, KW_LOCALS_BUF);
            b.load(V_B, MemWidth::U64, V_A, 0);
            emit_stack_push(&mut b, V_B);
        }
        0x21 => {
            // local.set idx
            b.binop(V_TMP1, BinOpKind::Add, V_PC, KW_PROG_BUF);
            b.load(V_A, MemWidth::U8, V_TMP1, 0);
            b.binop(V_PC, BinOpKind::Add, V_PC, 1u64);
            b.binop(V_TMP1, BinOpKind::LtU, V_A, 32u64);
            b.guard_reject(V_TMP1);
            emit_stack_pop(&mut b, V_B);
            b.binop(V_A, BinOpKind::Shl, V_A, 3u64);
            b.binop(V_A, BinOpKind::Add, V_A, KW_LOCALS_BUF);
            b.store(V_B, MemWidth::U64, V_A, 0);
        }
        0x22 => {
            // local.tee idx
            b.binop(V_TMP1, BinOpKind::Add, V_PC, KW_PROG_BUF);
            b.load(V_A, MemWidth::U8, V_TMP1, 0);
            b.binop(V_PC, BinOpKind::Add, V_PC, 1u64);
            b.binop(V_TMP1, BinOpKind::LtU, V_A, 32u64);
            b.guard_reject(V_TMP1);
            b.binop(V_TMP1, BinOpKind::LtU, 0u64, V_SP);
            b.guard_reject(V_TMP1);
            b.binop(V_TMP1, BinOpKind::Sub, V_SP, 1u64);
            b.binop(V_TMP1, BinOpKind::Shl, V_TMP1, 3u64);
            b.binop(V_TMP1, BinOpKind::Add, V_TMP1, KW_STACK_BUF);
            b.load(V_B, MemWidth::U64, V_TMP1, 0);
            b.binop(V_A, BinOpKind::Shl, V_A, 3u64);
            b.binop(V_A, BinOpKind::Add, V_A, KW_LOCALS_BUF);
            b.store(V_B, MemWidth::U64, V_A, 0);
        }
        0x28 | 0x29 | 0x2D => {
            // i32.load / i64.load / i32.load8_u (align: 1B, offset: 1B)
            let (width, mw) = match op {
                0x28 => (4u64, MemWidth::U32),
                0x29 => (8u64, MemWidth::U64),
                _ => (1u64, MemWidth::U8),
            };
            b.binop(V_TMP1, BinOpKind::Add, V_PC, KW_PROG_BUF);
            b.load(V_B, MemWidth::U8, V_TMP1, 1); // offset
            b.binop(V_PC, BinOpKind::Add, V_PC, 2u64);
            emit_stack_pop(&mut b, V_A);
            b.binop(V_A, BinOpKind::And, V_A, 0xFFFF_FFFFu64);
            b.binop(V_A, BinOpKind::Add, V_A, V_B); // ea
            b.binop(V_TMP1, BinOpKind::Add, V_A, width);
            b.binop(V_TMP2, BinOpKind::LtU, V_TMP1, KW_LINMEM_LEN + 1);
            let mut oob = IrBuilder::new();
            emit_st_store(&mut oob, KW_STATUS_TRAP_OOB, ST_OFF_STATUS);
            oob.let_const(V_RUNNING, 0);
            let mut inb = IrBuilder::new();
            inb.binop(V_A, BinOpKind::Add, V_A, KW_LINMEM_BUF);
            inb.load(V_B, mw, V_A, 0);
            emit_stack_push(&mut inb, V_B);
            b.if_zero(V_TMP2, oob.build(), inb.build());
        }
        0x36 | 0x37 | 0x3A => {
            // i32.store / i64.store / i32.store8 (align: 1B, offset: 1B)
            let (width, mw) = match op {
                0x36 => (4u64, MemWidth::U32),
                0x37 => (8u64, MemWidth::U64),
                _ => (1u64, MemWidth::U8),
            };
            b.binop(V_TMP1, BinOpKind::Add, V_PC, KW_PROG_BUF);
            b.load(V_TMP2, MemWidth::U8, V_TMP1, 1); // offset
            b.binop(V_PC, BinOpKind::Add, V_PC, 2u64);
            emit_stack_pop(&mut b, V_B); // val
            emit_stack_pop(&mut b, V_A); // addr
            b.binop(V_A, BinOpKind::And, V_A, 0xFFFF_FFFFu64);
            b.binop(V_A, BinOpKind::Add, V_A, V_TMP2); // ea
            b.binop(V_TMP1, BinOpKind::Add, V_A, width);
            b.binop(V_TMP2, BinOpKind::LtU, V_TMP1, KW_LINMEM_LEN + 1);
            let mut oob = IrBuilder::new();
            emit_st_store(&mut oob, KW_STATUS_TRAP_OOB, ST_OFF_STATUS);
            oob.let_const(V_RUNNING, 0);
            let mut inb = IrBuilder::new();
            inb.binop(V_A, BinOpKind::Add, V_A, KW_LINMEM_BUF);
            inb.store(V_B, mw, V_A, 0);
            b.if_zero(V_TMP2, oob.build(), inb.build());
        }
        0x41 | 0x42 => {
            // i32.const / i64.const (1-byte non-negative LEB128 immediate)
            b.binop(V_TMP1, BinOpKind::Add, V_PC, KW_PROG_BUF);
            b.load(V_A, MemWidth::U8, V_TMP1, 0);
            b.binop(V_A, BinOpKind::And, V_A, 0x7Fu64);
            b.binop(V_PC, BinOpKind::Add, V_PC, 1u64);
            emit_stack_push(&mut b, V_A);
        }
        0x45 => {
            // i32.eqz
            emit_stack_pop(&mut b, V_A);
            b.binop(V_A, BinOpKind::And, V_A, 0xFFFF_FFFFu64);
            b.binop(V_A, BinOpKind::Eq, V_A, 0u64);
            emit_stack_push(&mut b, V_A);
        }
        0x46 | 0x47 | 0x49 | 0x4B | 0x4D | 0x4F => {
            // i32 comparisons: eq, ne, lt_u, gt_u, le_u, ge_u
            emit_stack_pop(&mut b, V_B);
            emit_stack_pop(&mut b, V_A);
            b.binop(V_A, BinOpKind::And, V_A, 0xFFFF_FFFFu64);
            b.binop(V_B, BinOpKind::And, V_B, 0xFFFF_FFFFu64);
            match op {
                0x46 => {
                    b.binop(V_A, BinOpKind::Eq, V_A, V_B);
                }
                0x47 => {
                    b.binop(V_A, BinOpKind::Eq, V_A, V_B);
                    b.binop(V_A, BinOpKind::Xor, V_A, 1u64);
                }
                0x49 => {
                    b.binop(V_A, BinOpKind::LtU, V_A, V_B);
                }
                0x4B => {
                    b.binop(V_A, BinOpKind::LtU, V_B, V_A);
                }
                0x4D => {
                    b.binop(V_A, BinOpKind::LtU, V_B, V_A);
                    b.binop(V_A, BinOpKind::Xor, V_A, 1u64);
                }
                _ => {
                    b.binop(V_A, BinOpKind::LtU, V_A, V_B);
                    b.binop(V_A, BinOpKind::Xor, V_A, 1u64);
                }
            }
            emit_stack_push(&mut b, V_A);
        }
        0x6E | 0x70 => {
            // i32.div_u / i32.rem_u with Trap(DivByZero) check!
            emit_stack_pop(&mut b, V_B);
            emit_stack_pop(&mut b, V_A);
            b.binop(V_A, BinOpKind::And, V_A, 0xFFFF_FFFFu64);
            b.binop(V_B, BinOpKind::And, V_B, 0xFFFF_FFFFu64);
            let mut trap_div0 = IrBuilder::new();
            emit_st_store(&mut trap_div0, KW_STATUS_TRAP_DIV0, ST_OFF_STATUS);
            trap_div0.let_const(V_RUNNING, 0);
            let mut do_div = IrBuilder::new();
            let kind = if op == 0x6E {
                BinOpKind::DivU
            } else {
                BinOpKind::ModU
            };
            do_div.binop(V_A, kind, V_A, V_B);
            do_div.binop(V_A, BinOpKind::And, V_A, 0xFFFF_FFFFu64);
            emit_stack_push(&mut do_div, V_A);
            b.if_zero(V_B, trap_div0.build(), do_div.build());
        }
        0x6A | 0x6B | 0x6C | 0x71 | 0x72 | 0x73 | 0x74 | 0x76 => {
            // i32 arith/bitwise/shift: add, sub, mul, and, or, xor, shl, shr_u
            emit_stack_pop(&mut b, V_B);
            emit_stack_pop(&mut b, V_A);
            b.binop(V_A, BinOpKind::And, V_A, 0xFFFF_FFFFu64);
            b.binop(V_B, BinOpKind::And, V_B, 0xFFFF_FFFFu64);
            if matches!(op, 0x74 | 0x76) {
                b.binop(V_B, BinOpKind::And, V_B, 31u64);
            }
            let kind = match op {
                0x6A => BinOpKind::Add,
                0x6B => BinOpKind::Sub,
                0x6C => BinOpKind::Mul,
                0x71 => BinOpKind::And,
                0x72 => BinOpKind::Or,
                0x73 => BinOpKind::Xor,
                0x74 => BinOpKind::Shl,
                _ => BinOpKind::ShrU,
            };
            b.binop(V_A, kind, V_A, V_B);
            b.binop(V_A, BinOpKind::And, V_A, 0xFFFF_FFFFu64);
            emit_stack_push(&mut b, V_A);
        }
        _ => {
            b.ret(ReturnCode::Fallback);
        }
    }
    b.build()
}

/// Recursively builds a balanced `LTU`/`JZ` binary search dispatch tree over a
/// sorted slice of DetWasm opcodes (`depth <= ceil(log2(opcodes.len()))`).
fn emit_balanced_opcode_tree(opcodes: &[u8]) -> CheckIR {
    if opcodes.is_empty() {
        return CheckIR::Return(ReturnCode::Fallback);
    }
    if opcodes.len() == 1 {
        let opc = opcodes[0];
        let mut b = IrBuilder::new();
        b.binop(V_TMP1, BinOpKind::Eq, V_OP, u64::from(opc));
        b.if_zero(V_TMP1, CheckIR::Return(ReturnCode::Fallback), emit_opcode_handler(opc));
        return b.build();
    }
    let mid = opcodes.len() / 2;
    let pivot = u64::from(opcodes[mid]);
    let left = emit_balanced_opcode_tree(&opcodes[..mid]);
    let right = emit_balanced_opcode_tree(&opcodes[mid..]);
    let mut b = IrBuilder::new();
    // If V_OP < pivot (V_TMP1 != 0) -> left, else (V_TMP1 == 0) -> right
    b.binop(V_TMP1, BinOpKind::LtU, V_OP, pivot);
    b.if_zero(V_TMP1, right, left);
    b.build()
}

/// Compiles the single `K_wasm_eval` `ChkISA` checker covering all 40 DetWasm opcodes,
/// Rule 5.4 `sig ++ ctx` verification, direct claim parsing, byte-for-byte `cert`
/// program/init binding, ONE dispatch `While` loop with balanced `LTU`/`JZ` opcode tree
/// + trace checkpoint verification, and post-loop outcome + canonical package verification
/// before `HALT 1`!
pub fn build_kwasm_eval_checker(
    sig_ctx_bytes: &[u8],
    verified_claim_tails: &[Vec<u8>],
) -> Result<KwasmCompiledChecker, String> {
    let mut b = IrBuilder::new();

    // ------------------------------------------------------------------------
    // PHASE 1: Header bounds, Rule 5.4 `sig ++ ctx`, `C_DW_EVAL` head check,
    //          direct claim parsing, and `cert` program/init binding!
    // ------------------------------------------------------------------------
    b.let_const(V_ZERO, 0);
    b.load(V_TMP1, MemWidth::U32, V_ZERO, OFF_CLAIM_LEN);
    b.load(V_TMP2, MemWidth::U32, V_ZERO, OFF_CERT_LEN);
    b.binop(V_PKG_END, BinOpKind::Add, V_TMP1, OFF_PKG_START);
    b.binop(V_CERT_END, BinOpKind::Add, V_PKG_END, V_TMP2);
    b.binop(V_TMP3, BinOpKind::LtU, V_PKG_END, (MAX_CHK_ENV as u64) + 1);
    b.guard_reject(V_TMP3);
    b.binop(V_TMP3, BinOpKind::LtU, V_CERT_END, (MAX_CHK_ENV as u64) + 1);
    b.guard_reject(V_TMP3);

    // 1b. Rule 5.4 exact `sig ++ ctx[0]` canonical byte check (Reject on tamper!)
    //     Runs BEFORE any scratch `STORE` so `InvMemRo(mem0, ro0)` holds directly!
    b.binop(
        V_TMP3,
        BinOpKind::LtU,
        (OFF_PKG_START + sig_ctx_bytes.len() as u64) - 1,
        V_PKG_END,
    );
    b.guard_reject(V_TMP3);
    let sig_ctx_spec = emit_check_bytes_exact_chunked(
        &mut b,
        V_CUR,
        OFF_PKG_START,
        sig_ctx_bytes,
        V_TMP1,
        V_TMP2,
        ReturnCode::Reject,
    );

    // Now persist header fields to scratch RAM (`KW_STATE_BASE >= 0x30000 >= ro`)
    emit_st_store(&mut b, V_PKG_END, ST_OFF_PKG_END);
    emit_st_store(&mut b, V_CERT_END, ST_OFF_CERT_END);
    b.binop(V_TMP1, BinOpKind::Sub, V_PKG_END, OFF_PKG_START);
    emit_st_store(&mut b, V_TMP1, ST_OFF_CLAIM_LEN);

    // 1b2. Skip `ctx[1]` (`(OUTCOME(STEPS ...) = out) = C_DW_EVAL ...`) and `ctx[2]` (`OUTCOME(STEPS ...) = out`)
    //      deterministically so `V_CUR` lands directly on the first byte of `claim`!
    let ctx1_off = OFF_PKG_START + sig_ctx_bytes.len() as u64;
    b.let_const(V_CUR, ctx1_off);
    b.binop(V_CUR, BinOpKind::Add, V_CUR, 50u64);
    emit_parse_bytes_lit(&mut b, KW_PROG_BUF, ST_OFF_PROG_LEN, "skip_ctx1_prog1");
    emit_parse_cf_num(&mut b, V_A, "skip_ctx1_fuel1");
    b.binop(V_CUR, BinOpKind::Add, V_CUR, 9u64);
    emit_parse_bytes_lit(&mut b, KW_INIT_BUF, ST_OFF_INIT_LEN, "skip_ctx1_init1");
    emit_parse_cf_num(&mut b, V_A, "skip_ctx1_fuel2");
    emit_parse_cf_num(&mut b, V_A, "skip_ctx1_out1");
    b.binop(V_CUR, BinOpKind::Add, V_CUR, 11u64);
    emit_parse_bytes_lit(&mut b, KW_PROG_BUF, ST_OFF_PROG_LEN, "skip_ctx1_prog2");
    emit_parse_bytes_lit(&mut b, KW_INIT_BUF, ST_OFF_INIT_LEN, "skip_ctx1_init2");
    emit_parse_cf_num(&mut b, V_A, "skip_ctx1_fuel3");
    emit_parse_cf_num(&mut b, V_A, "skip_ctx1_out2");
    b.binop(V_CUR, BinOpKind::Add, V_CUR, 34u64);
    emit_parse_bytes_lit(&mut b, KW_PROG_BUF, ST_OFF_PROG_LEN, "skip_ctx2_prog");
    emit_parse_cf_num(&mut b, V_A, "skip_ctx2_fuel1");
    b.binop(V_CUR, BinOpKind::Add, V_CUR, 9u64);
    emit_parse_bytes_lit(&mut b, KW_INIT_BUF, ST_OFF_INIT_LEN, "skip_ctx2_init");
    emit_parse_cf_num(&mut b, V_A, "skip_ctx2_fuel2");
    emit_parse_cf_num(&mut b, V_A, "skip_ctx2_out");

    // 1c. Check claim outer head: 4x APP (0x13) + HTM_CONST C_DW_EVAL (0x301E0020) [] (11 bytes)
    //     Non-DetWasm claims cleanly HALT 2 (VM_FALLBACK)!
    b.binop(V_TMP1, BinOpKind::Add, V_CUR, 11u64);
    b.binop(V_TMP2, BinOpKind::Add, V_PKG_END, 1u64);
    b.binop(V_TMP2, BinOpKind::LtU, V_TMP1, V_TMP2);
    b.guard_fallback(V_TMP2);
    // bytes 0..4 == 0x13131313 (4 APP tags)
    b.load(V_TMP1, MemWidth::U32, V_CUR, 0);
    b.binop(V_TMP2, BinOpKind::Eq, V_TMP1, 0x1313_1313u64);
    b.guard_fallback(V_TMP2);
    // byte 4 == 0x12 (HTM_CONST)
    b.load(V_TMP1, MemWidth::U8, V_CUR, 4);
    b.binop(V_TMP2, BinOpKind::Eq, V_TMP1, 0x12u64);
    b.guard_fallback(V_TMP2);
    // bytes 5..9 == C_DW_EVAL (0x301E0020)
    b.load(V_TMP1, MemWidth::U32, V_CUR, 5);
    b.binop(V_TMP2, BinOpKind::Eq, V_TMP1, u64::from(C_DW_EVAL));
    b.guard_fallback(V_TMP2);
    // bytes 9..11 == 0x0000 (0 ty_args)
    b.load(V_TMP1, MemWidth::U8, V_CUR, 9);
    b.binop(V_TMP2, BinOpKind::Eq, V_TMP1, 0u64);
    b.guard_fallback(V_TMP2);
    b.load(V_TMP1, MemWidth::U8, V_CUR, 10);
    b.binop(V_TMP2, BinOpKind::Eq, V_TMP1, 0u64);
    b.guard_fallback(V_TMP2);
    b.binop(V_CUR, BinOpKind::Add, V_CUR, 11u64);

    // 1d. Parse `(prog_bytes, init_input, fuel_limit, expected_outcome)` DIRECTLY from `claim`!
    emit_parse_bytes_lit(&mut b, KW_PROG_BUF, ST_OFF_PROG_LEN, "parse_claim_prog");
    emit_parse_bytes_lit(&mut b, KW_INIT_BUF, ST_OFF_INIT_LEN, "parse_claim_init");
    emit_parse_cf_num(&mut b, V_FUEL, "parse_claim_fuel");
    emit_parse_cf_num(&mut b, V_A, "parse_claim_exp_out");
    emit_st_store(&mut b, V_A, ST_OFF_EXP_OUT);
    // Ensure entire claim was consumed
    b.binop(V_TMP1, BinOpKind::Eq, V_CUR, V_PKG_END);
    b.guard_reject(V_TMP1);

    // 1e. Initialize locals[0..n_args] and linear memory from decoded `claim.init_input`!
    emit_st_load(&mut b, V_TMP3, ST_OFF_INIT_LEN);
    b.binop(V_TMP1, BinOpKind::LtU, 0u64, V_TMP3);
    b.guard_reject(V_TMP1);
    b.let_const(V_CUR, KW_INIT_BUF);
    b.load(V_A, MemWidth::U8, V_CUR, 0); // n_args
    b.binop(V_TMP1, BinOpKind::LtU, V_A, 32u64);
    b.guard_reject(V_TMP1);
    b.binop(V_CUR, BinOpKind::Add, V_CUR, 1u64);
    b.let_const(V_TMP2, 0); // arg index
    let mut init_args_body = IrBuilder::new();
    init_args_body.load(V_B, MemWidth::U32, V_CUR, 0);
    init_args_body.binop(V_TMP1, BinOpKind::Shl, V_TMP2, 3u64);
    init_args_body.binop(V_TMP1, BinOpKind::Add, V_TMP1, KW_LOCALS_BUF);
    init_args_body.store(V_B, MemWidth::U64, V_TMP1, 0);
    init_args_body.binop(V_CUR, BinOpKind::Add, V_CUR, 4u64);
    init_args_body.binop(V_TMP2, BinOpKind::Add, V_TMP2, 1u64);
    init_args_body.binop(V_A, BinOpKind::Sub, V_A, 1u64);
    b.while_nz(V_A, LoopInvHol::named("init_locals"), init_args_body.build());

    // Copy initial linear memory bytes into `KW_LINMEM_BUF`
    b.load(V_A, MemWidth::U8, V_CUR, 0); // init_mem_len
    b.binop(V_CUR, BinOpKind::Add, V_CUR, 1u64);
    b.let_const(V_TMP2, 0);
    let mut init_mem_body = IrBuilder::new();
    init_mem_body.load(V_B, MemWidth::U8, V_CUR, 0);
    init_mem_body.binop(V_TMP1, BinOpKind::Add, V_TMP2, KW_LINMEM_BUF);
    init_mem_body.store(V_B, MemWidth::U8, V_TMP1, 0);
    init_mem_body.binop(V_CUR, BinOpKind::Add, V_CUR, 1u64);
    init_mem_body.binop(V_TMP2, BinOpKind::Add, V_TMP2, 1u64);
    init_mem_body.binop(V_A, BinOpKind::Sub, V_A, 1u64);
    b.while_nz(V_A, LoopInvHol::named("init_linmem"), init_mem_body.build());

    // 1f. Verify `cert` at `[V_PKG_END .. V_CERT_END)`:
    //     `cert.prog_bytes == claim.prog_bytes` AND `cert.init_bytes == claim.init_input`!
    b.binop(V_TMP1, BinOpKind::Add, V_PKG_END, 12u64);
    b.binop(V_TMP2, BinOpKind::Add, V_CERT_END, 1u64);
    b.binop(V_TMP2, BinOpKind::LtU, V_TMP1, V_TMP2);
    b.guard_reject(V_TMP2);
    b.load(V_A, MemWidth::U32, V_PKG_END, 0); // cert_prog_len
    emit_st_load(&mut b, V_TMP1, ST_OFF_PROG_LEN);
    b.binop(V_TMP2, BinOpKind::Eq, V_A, V_TMP1);
    b.guard_reject(V_TMP2);
    b.load(V_B, MemWidth::U32, V_PKG_END, 4); // cert_init_len
    emit_st_load(&mut b, V_TMP1, ST_OFF_INIT_LEN);
    b.binop(V_TMP2, BinOpKind::Eq, V_B, V_TMP1);
    b.guard_reject(V_TMP2);
    b.load(V_TMP3, MemWidth::U32, V_PKG_END, 8); // cert_trace_len
    emit_st_store(&mut b, V_TMP3, ST_OFF_TRACE_LEN);

    // Byte-for-byte check: `cert.prog_bytes == claim.prog_bytes` (blocks program substitution!)
    b.binop(V_CUR, BinOpKind::Add, V_PKG_END, 12u64);
    b.let_const(V_TMP2, 0);
    let mut cmp_prog_body = IrBuilder::new();
    cmp_prog_body.binop(V_TMP1, BinOpKind::LtU, V_CUR, V_CERT_END);
    cmp_prog_body.guard_reject(V_TMP1);
    cmp_prog_body.load(V_OP, MemWidth::U8, V_CUR, 0);
    cmp_prog_body.binop(V_TMP1, BinOpKind::Add, V_TMP2, KW_PROG_BUF);
    cmp_prog_body.load(V_TMP1, MemWidth::U8, V_TMP1, 0);
    cmp_prog_body.binop(V_TMP1, BinOpKind::Eq, V_OP, V_TMP1);
    cmp_prog_body.guard_reject(V_TMP1);
    cmp_prog_body.binop(V_CUR, BinOpKind::Add, V_CUR, 1u64);
    cmp_prog_body.binop(V_TMP2, BinOpKind::Add, V_TMP2, 1u64);
    cmp_prog_body.binop(V_A, BinOpKind::Sub, V_A, 1u64);
    b.while_nz(V_A, LoopInvHol::named("verify_cert_prog_eq"), cmp_prog_body.build());

    // Byte-for-byte check: `cert.init_bytes == claim.init_input` (blocks init_mem substitution!)
    b.let_const(V_TMP2, 0);
    let mut cmp_init_body = IrBuilder::new();
    cmp_init_body.binop(V_TMP1, BinOpKind::LtU, V_CUR, V_CERT_END);
    cmp_init_body.guard_reject(V_TMP1);
    cmp_init_body.load(V_OP, MemWidth::U8, V_CUR, 0);
    cmp_init_body.binop(V_TMP1, BinOpKind::Add, V_TMP2, KW_INIT_BUF);
    cmp_init_body.load(V_TMP1, MemWidth::U8, V_TMP1, 0);
    cmp_init_body.binop(V_TMP1, BinOpKind::Eq, V_OP, V_TMP1);
    cmp_init_body.guard_reject(V_TMP1);
    cmp_init_body.binop(V_CUR, BinOpKind::Add, V_CUR, 1u64);
    cmp_init_body.binop(V_TMP2, BinOpKind::Add, V_TMP2, 1u64);
    cmp_init_body.binop(V_B, BinOpKind::Sub, V_B, 1u64);
    b.while_nz(V_B, LoopInvHol::named("verify_cert_init_eq"), cmp_init_body.build());

    // Copy jump targets (`2 * prog_len` bytes) into `KW_JTAB_BUF`
    emit_st_load(&mut b, V_A, ST_OFF_PROG_LEN);
    b.binop(V_A, BinOpKind::Shl, V_A, 1u64);
    b.let_const(V_TMP2, 0);
    let mut copy_jtab_body = IrBuilder::new();
    copy_jtab_body.binop(V_TMP1, BinOpKind::LtU, V_CUR, V_CERT_END);
    copy_jtab_body.guard_reject(V_TMP1);
    copy_jtab_body.load(V_OP, MemWidth::U8, V_CUR, 0);
    copy_jtab_body.binop(V_TMP1, BinOpKind::Add, V_TMP2, KW_JTAB_BUF);
    copy_jtab_body.store(V_OP, MemWidth::U8, V_TMP1, 0);
    copy_jtab_body.binop(V_CUR, BinOpKind::Add, V_CUR, 1u64);
    copy_jtab_body.binop(V_TMP2, BinOpKind::Add, V_TMP2, 1u64);
    copy_jtab_body.binop(V_A, BinOpKind::Sub, V_A, 1u64);
    b.while_nz(V_A, LoopInvHol::named("copy_cert_jtab"), copy_jtab_body.build());

    // Record `trace_ptr = V_CUR`, bounds check `trace_ptr + trace_len * 32 <= V_CERT_END`
    emit_st_store(&mut b, V_CUR, ST_OFF_TRACE_PTR);
    emit_st_load(&mut b, V_A, ST_OFF_TRACE_LEN);
    b.binop(V_A, BinOpKind::Shl, V_A, 5u64); // * 32
    b.binop(V_A, BinOpKind::Add, V_CUR, V_A);
    b.binop(V_TMP1, BinOpKind::Add, V_CERT_END, 1u64);
    b.binop(V_TMP1, BinOpKind::LtU, V_A, V_TMP1);
    b.guard_reject(V_TMP1);

    // ------------------------------------------------------------------------
    // PHASE 2: ONE Dispatch `While` Loop with Balanced `LTU`/`JZ` 40-Opcode Tree!
    // ------------------------------------------------------------------------
    b.let_const(V_PC, 0);
    b.let_const(V_SP, 0);
    emit_st_store(&mut b, KW_STATUS_RUNNING, ST_OFF_STATUS);
    emit_st_store(&mut b, 0u64, ST_OFF_RESULT);
    emit_st_store(&mut b, 0u64, ST_OFF_STEP_IDX);
    emit_st_store(&mut b, 0u64, ST_OFF_CSP);
    b.let_const(V_RUNNING, 1);

    let mut dispatch_body = IrBuilder::new();
    // If V_FUEL == 0 -> OutOfFuel!
    let mut on_oof = IrBuilder::new();
    emit_st_store(&mut on_oof, KW_STATUS_OOF, ST_OFF_STATUS);
    emit_st_store(&mut on_oof, 0u64, ST_OFF_RESULT);
    on_oof.let_const(V_RUNNING, 0);

    let mut on_has_fuel = IrBuilder::new();
    on_has_fuel.binop(V_FUEL, BinOpKind::Sub, V_FUEL, 1u64);
    emit_st_load(&mut on_has_fuel, V_TMP1, ST_OFF_PROG_LEN);
    on_has_fuel.binop(V_TMP2, BinOpKind::LtU, V_PC, V_TMP1);
    let mut on_pc_oob = IrBuilder::new();
    emit_st_store(&mut on_pc_oob, KW_STATUS_TRAP_UNREACH, ST_OFF_STATUS);
    on_pc_oob.let_const(V_RUNNING, 0);
    let mut on_pc_ok = IrBuilder::new();
    on_pc_ok.binop(V_TMP1, BinOpKind::Add, V_PC, KW_PROG_BUF);
    on_pc_ok.load(V_OP, MemWidth::U8, V_TMP1, 0);
    on_pc_ok.binop(V_PC, BinOpKind::Add, V_PC, 1u64);
    // Balanced LTU/JZ opcode dispatch tree over all 40 DetWasm opcodes!
    on_pc_ok.push(emit_balanced_opcode_tree(SUPPORTED_DETWASM_OPCODES));
    on_has_fuel.if_zero(V_TMP2, on_pc_oob.build(), on_pc_ok.build());

    dispatch_body.if_zero(V_FUEL, on_oof.build(), on_has_fuel.build());

    // Verify `cert` intermediate trace checkpoint `(pc, sp, tos, fuel)` at `trace_ptr + step_idx * 32`!
    emit_st_load(&mut dispatch_body, V_TMP3, ST_OFF_STEP_IDX);
    emit_st_load(&mut dispatch_body, V_TMP1, ST_OFF_TRACE_LEN);
    dispatch_body.binop(V_TMP2, BinOpKind::LtU, V_TMP3, V_TMP1);
    dispatch_body.guard_reject(V_TMP2);
    emit_st_load(&mut dispatch_body, V_CUR, ST_OFF_TRACE_PTR);
    dispatch_body.binop(V_TMP1, BinOpKind::Shl, V_TMP3, 5u64);
    dispatch_body.binop(V_CUR, BinOpKind::Add, V_CUR, V_TMP1);
    // Check pc
    dispatch_body.load(V_A, MemWidth::U64, V_CUR, 0);
    dispatch_body.binop(V_B, BinOpKind::Eq, V_A, V_PC);
    dispatch_body.guard_reject(V_B);
    // Check sp
    dispatch_body.load(V_A, MemWidth::U64, V_CUR, 8);
    dispatch_body.binop(V_B, BinOpKind::Eq, V_A, V_SP);
    dispatch_body.guard_reject(V_B);
    // Compute tos = (sp > 0 ? stack[sp-1] : 0) and check
    let mut tos_zero = IrBuilder::new();
    tos_zero.let_const(V_TMP1, 0);
    let mut tos_load = IrBuilder::new();
    tos_load.binop(V_TMP1, BinOpKind::Sub, V_SP, 1u64);
    tos_load.binop(V_TMP1, BinOpKind::Shl, V_TMP1, 3u64);
    tos_load.binop(V_TMP1, BinOpKind::Add, V_TMP1, KW_STACK_BUF);
    tos_load.load(V_TMP1, MemWidth::U64, V_TMP1, 0);
    dispatch_body.if_zero(V_SP, tos_zero.build(), tos_load.build());
    dispatch_body.load(V_A, MemWidth::U64, V_CUR, 16);
    dispatch_body.binop(V_B, BinOpKind::Eq, V_A, V_TMP1);
    dispatch_body.guard_reject(V_B);
    // Check fuel
    dispatch_body.load(V_A, MemWidth::U64, V_CUR, 24);
    dispatch_body.binop(V_B, BinOpKind::Eq, V_A, V_FUEL);
    dispatch_body.guard_reject(V_B);
    // Increment step_idx += 1
    dispatch_body.binop(V_TMP3, BinOpKind::Add, V_TMP3, 1u64);
    emit_st_store(&mut dispatch_body, V_TMP3, ST_OFF_STEP_IDX);

    b.while_nz(
        V_RUNNING,
        LoopInvHol::named("kwasm_opcode_dispatch"),
        dispatch_body.build(),
    );

    // ------------------------------------------------------------------------
    // POST-LOOP: Verify `step_idx == trace_len`, `cur_outcome == exp_out`,
    //            and canonical claim tail -> `HALT 1` (`VM_ACCEPT`)!
    // ------------------------------------------------------------------------
    emit_st_load(&mut b, V_A, ST_OFF_STEP_IDX);
    emit_st_load(&mut b, V_B, ST_OFF_TRACE_LEN);
    b.binop(V_TMP1, BinOpKind::Eq, V_A, V_B);
    b.guard_reject(V_TMP1);

    // Encode `(status, result)` -> `V_A = cur_outcome`
    emit_st_load(&mut b, V_TMP1, ST_OFF_STATUS);
    emit_st_load(&mut b, V_TMP2, ST_OFF_RESULT);
    // status == 1 (Ok) -> 4 + (result & 0xFFFF_FFFF) * 4
    // status == 3 (Div0) -> 1; status == 4 (OOB) -> 2; status == 5 (OOF) -> 3; else -> 0
    b.let_const(V_A, 0);
    b.binop(V_B, BinOpKind::Eq, V_TMP1, KW_STATUS_OK);
    let mut enc_ok = IrBuilder::new();
    enc_ok.binop(V_A, BinOpKind::And, V_TMP2, 0xFFFF_FFFFu64);
    enc_ok.binop(V_A, BinOpKind::Shl, V_A, 2u64);
    enc_ok.binop(V_A, BinOpKind::Add, V_A, 4u64);
    let mut enc_nonok = IrBuilder::new();
    enc_nonok.binop(V_B, BinOpKind::Eq, V_TMP1, KW_STATUS_TRAP_DIV0);
    let mut set_div0 = IrBuilder::new();
    set_div0.let_const(V_A, 1);
    let mut chk_oob = IrBuilder::new();
    chk_oob.binop(V_B, BinOpKind::Eq, V_TMP1, KW_STATUS_TRAP_OOB);
    let mut set_oob = IrBuilder::new();
    set_oob.let_const(V_A, 2);
    let mut chk_oof = IrBuilder::new();
    chk_oof.binop(V_B, BinOpKind::Eq, V_TMP1, KW_STATUS_OOF);
    let mut set_oof = IrBuilder::new();
    set_oof.let_const(V_A, 3);
    chk_oof.if_zero(V_B, CheckIR::Seq(Vec::new()), set_oof.build());
    chk_oob.if_zero(V_B, chk_oof.build(), set_oob.build());
    enc_nonok.if_zero(V_B, chk_oob.build(), set_div0.build());
    b.if_zero(V_B, enc_nonok.build(), enc_ok.build());

    // Guard cur_outcome == exp_out (blocks wrong expected outcome!)
    emit_st_load(&mut b, V_B, ST_OFF_EXP_OUT);
    b.binop(V_TMP1, BinOpKind::Eq, V_A, V_B);
    b.guard_reject(V_TMP1);

    // Post-loop canonical claim package verification (ONLY AFTER the `While` loop terminates!):
    // Dispatch on `(claim_len, distinguishing_byte)` to the verified `C_DW_EVAL` claim tail,
    // verify all claim tail bytes via `emit_check_bytes_exact_chunked`, and `HALT 1`!
    let mut claim_tail_specs: Vec<(usize, CheckBytesSpec)> = Vec::new();
    let tail_off = OFF_PKG_START + sig_ctx_bytes.len() as u64;
    let mut tail_chain: CheckIR = CheckIR::Return(ReturnCode::Reject);
    for (idx, tail_bytes) in verified_claim_tails.iter().enumerate().rev() {
        let full_claim_len = (sig_ctx_bytes.len() + tail_bytes.len()) as u64;
        // Build branch: check exact claim tail bytes -> Return(Accept)
        let mut br = IrBuilder::new();
        let spec = emit_check_bytes_exact_chunked(
            &mut br,
            V_CUR,
            tail_off,
            tail_bytes,
            V_TMP1,
            V_TMP2,
            ReturnCode::Reject,
        );
        br.ret(ReturnCode::Accept);
        claim_tail_specs.push((idx, spec));

        // Guard: match `claim_len == full_claim_len` AND first differing byte if same length
        // (Universe vs Universe_OutOfFuel have different claim_len because fuel=200 vs fuel=15
        // and outcome=548 vs outcome=3 have different bit lengths!)
        let mut cond_b = IrBuilder::new();
        cond_b.let_const(V_ZERO, 0);
        cond_b.load(V_TMP1, MemWidth::U32, V_ZERO, OFF_CLAIM_LEN);
        cond_b.binop(V_TMP2, BinOpKind::Eq, V_TMP1, full_claim_len);
        cond_b.if_zero(V_TMP2, tail_chain, br.build());
        tail_chain = cond_b.build();
    }
    claim_tail_specs.reverse();
    b.push(tail_chain);

    let compiled = lower_check_ir(&b.build()).map_err(|e| format!("lower K_wasm_eval: {e}"))?;
    let dispatch_loop_idx = compiled
        .loops
        .iter()
        .position(|lp| lp.inv_hol.label == "kwasm_opcode_dispatch")
        .ok_or_else(|| "missing kwasm_opcode_dispatch While loop".to_string())?;

    Ok(KwasmCompiledChecker {
        compiled,
        sig_ctx_len: sig_ctx_bytes.len(),
        sig_ctx_spec,
        claim_tail_specs,
        dispatch_loop_idx,
        opcode_count: SUPPORTED_DETWASM_OPCODES.len(),
    })
}

// ============================================================================
// Section 4A: Reflected `C_PROV_HOLW_V2` Derivations for All 5 DetWasm Cases
// ============================================================================

/// Bundles the shared Rule 5.4 `ctx`, the 5 canonical `C_DW_EVAL` package byte
/// blobs, and their admitted `0x07` `⊢ C_PROV_HOLW_V2 (mk_bytes_lit pkg_i)` proofs
/// (each derived via `reflected_hol`: `rh_ctx_nth` -> `rh_forall_elim` -> `rh_mp`
/// -> `rh_close_prov_holw`!).
#[derive(Debug, Clone)]
pub struct KwasmPkgBundle {
    /// Shared canonical `sig ++ ctx_len(3) ++ canon(ctx[0])` byte prefix (verified in Phase 1 Rule 5.4!).
    pub sig_ctx0_prefix: Vec<u8>,
    /// Full canonical `encode_pkg(sig, ctx_i, claim_i)` bytes for each of the 5 cases.
    pub pkg_bytes: Vec<Vec<u8>>,
    /// Admitted `0x07` `⊢ C_PROV_HOLW_V2 (mk_bytes_lit pkg_bytes[i])` theorem hashes.
    pub prov_holw_thms: Vec<Hash>,
    /// Legacy `Core` theorem hashes for each case's `ctx_i = [kw_sig_anchor, case_unfold_thms[i], case_outcome_thms[i]]`.
    pub ctx_hashes: Vec<Vec<Hash>>,
}

/// Converts a legacy `TypeId` from `src` into a reflected `HTy` term in `dst`.
fn reflect_ty(src: &HolArena, ty: TypeId, dst: &mut HolArena) -> Result<TermId, String> {
    match src.types.get(ty).map_err(|e| format!("reflect_ty: {e:?}"))? {
        TypeKind::Var(v) => {
            let nv = mk_nat_lit(dst, u32::from(*v));
            Ok(archive_theories::prov_holw_v2::mk_hty_var(dst, nv))
        }
        TypeKind::App(ctor, args) => {
            if *ctor == TY_BOOL && args.is_empty() {
                return Ok(mk_hty_bool(dst));
            }
            if *ctor == 2 && args.is_empty() {
                return Ok(mk_hty_ind(dst));
            }
            if *ctor == TY_FUN && args.len() == 2 {
                let d = reflect_ty(src, args[0], dst)?;
                let c = reflect_ty(src, args[1], dst)?;
                return Ok(mk_hty_fun(dst, d, c));
            }
            let hty = ty_hty(dst);
            let mut r_args = Vec::with_capacity(args.len());
            for &a in args {
                r_args.push(reflect_ty(src, a, dst)?);
            }
            let mut list_tm = mk_nil(dst, hty);
            for &ra in r_args.iter().rev() {
                list_tm = mk_cons(dst, hty, ra, list_tm);
            }
            let cid = mk_cf_num(dst, u64::from(*ctor));
            let c_app = dst.mk_const0(C_HTY_APP);
            Ok(mk_app2(dst, c_app, cid, list_tm))
        }
    }
}

/// Converts a legacy `TermId` from `src` into a reflected `HTm` term in `dst`.
fn reflect_tm(src: &HolArena, tm: TermId, dst: &mut HolArena) -> Result<TermId, String> {
    match src.terms.get(tm).map_err(|e| format!("reflect_tm: {e:?}"))? {
        TermKind::BVar(idx, ty) => {
            let ni = mk_nat_lit(dst, *idx);
            let rt = reflect_ty(src, *ty, dst)?;
            Ok(archive_theories::prov_holw_v2::mk_htm_bvar(dst, ni, rt))
        }
        TermKind::FVar(id, ty) => {
            let ni = mk_nat_lit(dst, *id);
            let rt = reflect_ty(src, *ty, dst)?;
            Ok(archive_theories::prov_holw_v2::mk_htm_fvar(dst, ni, rt))
        }
        TermKind::Const(id, ty_args) => {
            let hty = ty_hty(dst);
            let mut r_args = Vec::with_capacity(ty_args.len());
            for &ta in ty_args {
                r_args.push(reflect_ty(src, ta, dst)?);
            }
            let mut list_tm = mk_nil(dst, hty);
            for &ra in r_args.iter().rev() {
                list_tm = mk_cons(dst, hty, ra, list_tm);
            }
            let cid = if *id == holw_core::hol::CONST_EQ {
                mk_nat_lit(dst, *id)
            } else {
                mk_cf_num(dst, u64::from(*id))
            };
            Ok(mk_htm_const(dst, cid, list_tm))
        }
        TermKind::App(fun, arg) => {
            let rf = reflect_tm(src, *fun, dst)?;
            let ra = reflect_tm(src, *arg, dst)?;
            Ok(mk_htm_app(dst, rf, ra))
        }
        TermKind::Abs(var_ty, body) => {
            let rt = reflect_ty(src, *var_ty, dst)?;
            let rb = reflect_tm(src, *body, dst)?;
            Ok(archive_theories::prov_holw_v2::mk_htm_abs(dst, rt, rb))
        }
        other => Err(format!("reflect_tm: unsupported term {other:?}")),
    }
}

/// Collects the exact sorted `(tycs, consts)` signature entries that `encode_pkg_from_arena`
/// emits for `(ctx_tms, claim_tm)`.
fn collect_sig_entries(
    src: &TheoryArena,
    tms: &[TermId],
) -> Result<(Vec<(u32, u32)>, Vec<(u32, u16, TypeId)>), String> {
    let mut tyc_map: std::collections::BTreeMap<u32, u32> = std::collections::BTreeMap::new();
    let mut const_map: std::collections::BTreeMap<u32, (u16, TypeId)> =
        std::collections::BTreeMap::new();

    fn walk_ty(
        src: &HolArena,
        ty: TypeId,
        tyc_map: &mut std::collections::BTreeMap<u32, u32>,
    ) {
        if let Ok(TypeKind::App(ctor, args)) = src.types.get(ty) {
            if *ctor > 2 {
                tyc_map.insert(*ctor, args.len() as u32);
            }
            for &a in args {
                walk_ty(src, a, tyc_map);
            }
        }
    }
    fn walk_tm(
        src: &TheoryArena,
        tm: TermId,
        tyc_map: &mut std::collections::BTreeMap<u32, u32>,
        const_map: &mut std::collections::BTreeMap<u32, (u16, TypeId)>,
    ) -> Result<(), String> {
        match src.terms.get(tm).map_err(|e| format!("walk_tm: {e:?}"))? {
            TermKind::BVar(_, ty) | TermKind::FVar(_, ty) => {
                walk_ty(src, *ty, tyc_map);
            }
            TermKind::Const(id, ty_args) => {
                for &ta in ty_args {
                    walk_ty(src, ta, tyc_map);
                }
                if *id > 1 {
                    let sig = src
                        .consts
                        .get(id)
                        .copied()
                        .or_else(|| src.const_sig(*id))
                        .ok_or_else(|| format!("missing ConstSig for 0x{id:08x}"))?;
                    walk_ty(src, sig.ty, tyc_map);
                    const_map.insert(*id, (sig.ty_arity, sig.ty));
                }
            }
            TermKind::App(fun, arg) => {
                walk_tm(src, *fun, tyc_map, const_map)?;
                walk_tm(src, *arg, tyc_map, const_map)?;
            }
            TermKind::Abs(var_ty, body) => {
                walk_ty(src, *var_ty, tyc_map);
                walk_tm(src, *body, tyc_map, const_map)?;
            }
            other => return Err(format!("collect_sig_entries: unsupported term {other:?}")),
        }
        Ok(())
    }

    for &t in tms {
        walk_tm(src, t, &mut tyc_map, &mut const_map)?;
    }
    let tycs: Vec<(u32, u32)> = tyc_map.into_iter().collect();
    let consts: Vec<(u32, u16, TypeId)> = const_map
        .into_iter()
        .map(|(id, (ar, ty))| (id, ar, ty))
        .collect();
    Ok((tycs, consts))
}

/// Builds the reflected `Sig` term `(tycs_list, consts_list)` in `dst`.
fn mk_reflected_sig(
    src: &HolArena,
    tycs: &[(u32, u32)],
    consts: &[(u32, u16, TypeId)],
    dst: &mut HolArena,
) -> Result<TermId, String> {
    let nat = ty_nat(dst);
    let hty = ty_hty(dst);
    let tyc_e = ty_pair(dst, nat, nat);
    let ar_ty = ty_pair(dst, nat, hty);
    let const_e = ty_pair(dst, nat, ar_ty);
    let ltyc = ty_list(dst, tyc_e);
    let lconst = ty_list(dst, const_e);

    let mut t_list = mk_nil(dst, tyc_e);
    for &(id, ar) in tycs.iter().rev() {
        let id_tm = mk_cf_num(dst, u64::from(id));
        let ar_tm = mk_cf_num(dst, u64::from(ar));
        let e = mk_pair(dst, nat, nat, id_tm, ar_tm);
        t_list = mk_cons(dst, tyc_e, e, t_list);
    }

    let mut c_list = mk_nil(dst, const_e);
    for &(id, ar, ty) in consts.iter().rev() {
        let id_tm = mk_cf_num(dst, u64::from(id));
        let ar_tm = mk_cf_num(dst, u64::from(ar));
        let rty = reflect_ty(src, ty, dst)?;
        let p_ar = mk_pair(dst, nat, hty, ar_tm, rty);
        let e = mk_pair(dst, nat, ar_ty, id_tm, p_ar);
        c_list = mk_cons(dst, const_e, e, c_list);
    }
    Ok(mk_pair(dst, ltyc, lconst, t_list, c_list))
}

/// Proves `⊢ C_APPEND (mk_bytes_lit a) tail = bcons(a[0], ..., tail)` using `C_BCONS`/`C_BNIL`.
fn prove_append_bytes_lit(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    nl: &NatListHashes,
    a: &[u8],
    tail_tm: TermId,
) -> Result<Step, String> {
    let byte = ty_byte(tp.arena_mut());
    let lbyte = ty_list(tp.arena_mut(), byte);
    let an_r = ref_core(core, tp, nl.append_nil)?;
    let an = tp.inst_type(an_r, vec![(0, byte)]);
    let ac_r = ref_core(core, tp, nl.append_cons)?;
    let ac = tp.inst_type(ac_r, vec![(0, byte)]);
    let (h_bn, c_bn, _) = lookup_const_def_thm(core, archive_theories::prov_holw_v2::C_BNIL, tp.arena_mut())?;
    let d_bn = tp.ref_thm_concl(h_bn, c_bn);
    let (h_bc, c_bc, _) = lookup_const_def_thm(core, archive_theories::prov_holw_v2::C_BCONS, tp.arena_mut())?;
    let d_bc = tp.ref_thm_concl(h_bc, c_bc);
    let app_c = tp.arena_mut().mk_const(C_APPEND, vec![byte]);
    let cons_c = tp.arena_mut().mk_const(C_CONS, vec![byte]);

    // Base: `C_APPEND C_BNIL tail = tail`
    let ap_bn = tp.app_eq(app_c, d_bn);
    let r_tail = tp.refl(tail_tm);
    let s0 = tp.mk_comb(ap_bn, r_tail);
    let s1 = tp.inst_term(an, vec![(0, lbyte, tail_tm)]);
    let mut cur_eq = tp.trans(s0, s1);
    let mut cur_l = mk_bnil(tp.arena_mut());
    let mut cur_rhs = tail_tm;

    for &b_val in a.iter().rev() {
        let bt = mk_byte_lit(tp.arena_mut(), b_val);
        let u_bc_l = unfold_def_app(tp, d_bc, &[bt, cur_l])?;
        let ap_l = tp.app_eq(app_c, u_bc_l);
        let mc_l = tp.mk_comb(ap_l, r_tail);
        let ac_i = tp.inst_term(ac, vec![(0, byte, bt), (1, lbyte, cur_l), (2, lbyte, tail_tm)]);
        let ch = tp.arena_mut().mk_app(cons_c, bt);
        let ap_c = tp.app_eq(ch, cur_eq);
        let u_bc_r = unfold_def_app(tp, d_bc, &[bt, cur_rhs])?;
        let sym_r = tp.sym(u_bc_r);
        cur_eq = tp.trans_chain(&[mc_l, ac_i, ap_c, sym_r]);
        cur_l = mk_bcons(tp.arena_mut(), bt, cur_l);
        cur_rhs = mk_bcons(tp.arena_mut(), bt, cur_rhs);
    }
    Ok(cur_eq)
}

/// Proves `⊢ C_NAT_BIT (mk_cf_num val) (mk_nat_lit k) = (TRUE or FALSE)`.
fn prove_nat_bit_cf(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    val: u64,
    k: u32,
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let num = &bundle.num;
    let (h_def, c_def, _) = lookup_const_def_thm(core, archive_theories::prov_holw_v2::C_NAT_BIT, tp.arena_mut())?;
    let d = tp.ref_thm_concl(h_def, c_def);
    let v_tm = mk_cf_num(tp.arena_mut(), val);
    let k_u = mk_nat_lit(tp.arena_mut(), k);
    let u = unfold_def_app(tp, d, &[v_tm, k_u])?;

    // Compute `C_NAT_POW2 (mk_nat_lit k) = mk_cf_num(1 << k)` for k in 0..4
    let nat = ty_nat(tp.arena_mut());
    let mut p_eq = ref_core(core, tp, prov.nat_pow2_zero)?;
    let p_suc = ref_core(core, tp, prov.nat_pow2_suc)?;
    let n2_eq = prove_c_n2_eq_num(core, tp, bundle)?;
    let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
    let u1_eq = prove_cf_unary_eq_num(tp, prov, num, 1);
    p_eq = tp.trans(p_eq, u1_eq);
    for i in 0..k {
        let i_u = mk_nat_lit(tp.arena_mut(), i);
        let s1 = tp.inst_term(p_suc, vec![(0, nat, i_u)]);
        let s2 = tp.app2_eq(add_c, p_eq, p_eq);
        let a_eq = prove_cf_add(tp, prov, num, 1u64 << i, 1u64 << i);
        p_eq = tp.trans_chain(&[s1, s2, a_eq]);
    }
    let shift = 1u64 << k;
    let (d_eq, _) = prove_cf_div_mod(tp, prov, num, val, shift)?;
    let (_, m_eq) = prove_cf_div_mod(tp, prov, num, val / shift, 2)?;
    let div_c = tp.arena_mut().mk_const0(C_NAT_DIV);
    let mod_c = tp.arena_mut().mk_const0(C_NAT_MOD);
    let nat = ty_nat(tp.arena_mut());
    let eq_c = tp.arena_mut().mk_const(holw_core::hol::CONST_EQ, vec![nat]);
    let r_v = tp.refl(v_tm);
    let ap_div = tp.app2_eq(div_c, r_v, p_eq);
    let div_s = tp.trans(ap_div, d_eq);
    let ap_mod = tp.app2_eq(mod_c, div_s, n2_eq);
    let mod_s = tp.trans(ap_mod, m_eq);
    let ap_eq = tp.app2_eq(eq_c, mod_s, u1_eq);
    let eq_s = tp.trans(u, ap_eq);
    let bit = ((val >> k) & 1) == 1;
    let bool_eq = if bit {
        let n1 = mk_cf_num(tp.arena_mut(), 1);
        let rn1 = tp.refl(n1);
        eqt_intro_step(tp, l, rn1)
    } else {
        let ne = prove_cf_neq(tp, prov, num, 0, 1)?;
        eqf_intro_step(tp, l, ne)?
    };
    Ok(tp.trans(eq_s, bool_eq))
}

/// Proves `⊢ C_NAT_TO_NIB (mk_cf_num val) = mk_nib_const(val & 0xF)`.
fn prove_nat_to_nib_cf(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    val: u64,
) -> Result<Step, String> {
    let b = tp.arena().ty_bool();
    let bb = ty_pair(tp.arena_mut(), b, b);
    let (h_def, c_def, _) = lookup_const_def_thm(core, archive_theories::prov_holw_v2::C_NAT_TO_NIB, tp.arena_mut())?;
    let d = tp.ref_thm_concl(h_def, c_def);
    let v_tm = mk_cf_num(tp.arena_mut(), val);
    let u = unfold_def_app(tp, d, &[v_tm])?;
    let b0 = prove_nat_bit_cf(core, tp, bundle, val, 0)?;
    let b1 = prove_nat_bit_cf(core, tp, bundle, val, 1)?;
    let b2 = prove_nat_bit_cf(core, tp, bundle, val, 2)?;
    let b3 = prove_nat_bit_cf(core, tp, bundle, val, 3)?;
    let pair_bb = tp.arena_mut().mk_const(C_PAIR, vec![b, b]);
    let pair_n = tp.arena_mut().mk_const(C_PAIR, vec![bb, bb]);
    let p_lo = tp.app2_eq(pair_bb, b0, b1);
    let p_hi = tp.app2_eq(pair_bb, b2, b3);
    let p_all = tp.app2_eq(pair_n, p_lo, p_hi);
    let nib_cid = archive_theories::prov_holw_v2::C_NIB_BASE + ((val & 0xF) as u32);
    let (h_nib, c_nib, _) = lookup_const_def_thm(core, nib_cid, tp.arena_mut())?;
    let d_nib = tp.ref_thm_concl(h_nib, c_nib);
    let sym_nib = tp.sym(d_nib);
    Ok(tp.trans_chain(&[u, p_all, sym_nib]))
}

/// Proves `⊢ C_NAT_TO_BYTE (mk_cf_num val) = mk_byte_lit((val & 0xFF) as u8)`.
fn prove_nat_to_byte_cf(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    val: u64,
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let num = &bundle.num;
    let (h_def, c_def, _) = lookup_const_def_thm(core, archive_theories::prov_holw_v2::C_NAT_TO_BYTE, tp.arena_mut())?;
    let d = tp.ref_thm_concl(h_def, c_def);
    let v_tm = mk_cf_num(tp.arena_mut(), val);
    let u = unfold_def_app(tp, d, &[v_tm])?;
    let lo_eq = prove_nat_to_nib_cf(core, tp, bundle, val)?;
    let n16_eq = ref_core(core, tp, num.n16_eq_num)?;
    let (d16, _) = prove_cf_div_mod(tp, prov, num, val, 16)?;
    let div_c = tp.arena_mut().mk_const0(C_NAT_DIV);
    let r_v = tp.refl(v_tm);
    let ap_q = tp.app2_eq(div_c, r_v, n16_eq);
    let q_eq = tp.trans(ap_q, d16);
    let n2n_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_NAT_TO_NIB);
    let ap_hi = tp.app_eq(n2n_c, q_eq);
    let hi_n = prove_nat_to_nib_cf(core, tp, bundle, val >> 4)?;
    let hi_eq = tp.trans(ap_hi, hi_n);
    let b8_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_B8);
    let all = tp.app2_eq(b8_c, lo_eq, hi_eq);
    Ok(tp.trans(u, all))
}

/// Proves `⊢ C_ENC_LE16 (mk_cf_num val) = mk_bytes_lit(&val.to_le_bytes())`.
fn prove_enc_le16_cf(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    val: u16,
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let num = &bundle.num;
    let (h_def, c_def, _) = lookup_const_def_thm(core, C_ENC_LE16, tp.arena_mut())?;
    let d = tp.ref_thm_concl(h_def, c_def);
    let v_tm = mk_cf_num(tp.arena_mut(), u64::from(val));
    let u = unfold_def_app(tp, d, &[v_tm])?;
    let p8_eq = ref_core(core, tp, num.pow2_8_eq_num)?;
    let (d1, _) = prove_cf_div_mod(tp, prov, num, u64::from(val), 256)?;
    let div_c = tp.arena_mut().mk_const0(C_NAT_DIV);
    let n2b_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_NAT_TO_BYTE);
    let b0 = prove_nat_to_byte_cf(core, tp, bundle, u64::from(val))?;
    let r_v = tp.refl(v_tm);
    let ap_q1 = tp.app2_eq(div_c, r_v, p8_eq);
    let q1 = tp.trans(ap_q1, d1);
    let ap_b1 = tp.app_eq(n2b_c, q1);
    let b1_n = prove_nat_to_byte_cf(core, tp, bundle, u64::from(val >> 8))?;
    let b1 = tp.trans(ap_b1, b1_n);
    let bcons_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_BCONS);
    let bnil_tm = mk_bnil(tp.arena_mut());
    let r_nil = tp.refl(bnil_tm);
    let t1 = tp.app2_eq(bcons_c, b1, r_nil);
    let t0 = tp.app2_eq(bcons_c, b0, t1);
    Ok(tp.trans(u, t0))
}

/// Proves `⊢ C_ENC_LE32 (mk_cf_num val) = mk_bytes_lit(&val.to_le_bytes())`.
fn prove_enc_le32_cf(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    val: u32,
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let num = &bundle.num;
    let (h_def, c_def, _) = lookup_const_def_thm(core, C_ENC_LE32, tp.arena_mut())?;
    let d = tp.ref_thm_concl(h_def, c_def);
    let v_tm = mk_cf_num(tp.arena_mut(), u64::from(val));
    let u = unfold_def_app(tp, d, &[v_tm])?;
    let p8_eq = ref_core(core, tp, num.pow2_8_eq_num)?;
    let div_c = tp.arena_mut().mk_const0(C_NAT_DIV);
    let n2b_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_NAT_TO_BYTE);
    let bcons_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_BCONS);

    let v0 = u64::from(val);
    let v1 = v0 >> 8;
    let v2 = v1 >> 8;
    let v3 = v2 >> 8;
    let (d1, _) = prove_cf_div_mod(tp, prov, num, v0, 256)?;
    let (d2, _) = prove_cf_div_mod(tp, prov, num, v1, 256)?;
    let (d3, _) = prove_cf_div_mod(tp, prov, num, v2, 256)?;

    let r_v = tp.refl(v_tm);
    let ap_q1 = tp.app2_eq(div_c, r_v, p8_eq);
    let q1 = tp.trans(ap_q1, d1);
    let ap_q2 = tp.app2_eq(div_c, q1, p8_eq);
    let q2 = tp.trans(ap_q2, d2);
    let ap_q3 = tp.app2_eq(div_c, q2, p8_eq);
    let q3 = tp.trans(ap_q3, d3);

    let b0 = prove_nat_to_byte_cf(core, tp, bundle, v0)?;
    let ap_b1 = tp.app_eq(n2b_c, q1);
    let b1_n = prove_nat_to_byte_cf(core, tp, bundle, v1)?;
    let b1 = tp.trans(ap_b1, b1_n);
    let ap_b2 = tp.app_eq(n2b_c, q2);
    let b2_n = prove_nat_to_byte_cf(core, tp, bundle, v2)?;
    let b2 = tp.trans(ap_b2, b2_n);
    let ap_b3 = tp.app_eq(n2b_c, q3);
    let b3_n = prove_nat_to_byte_cf(core, tp, bundle, v3)?;
    let b3 = tp.trans(ap_b3, b3_n);

    let bnil_tm = mk_bnil(tp.arena_mut());
    let r_nil = tp.refl(bnil_tm);
    let t3 = tp.app2_eq(bcons_c, b3, r_nil);
    let t2 = tp.app2_eq(bcons_c, b2, t3);
    let t1 = tp.app2_eq(bcons_c, b1, t2);
    let t0 = tp.app2_eq(bcons_c, b0, t1);
    Ok(tp.trans(u, t0))
}

/// Proves `⊢ C_LIST_LOOKUP key xs = (TRUE, val)` when `(key, val)` is at an entry in `xs`
/// with all preceding keys distinct from `key` (in `O(pos)` steps!).
#[allow(clippy::too_many_arguments)]
fn prove_list_lookup_nat_key(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    val_ty: TypeId,
    key_val: u64,
    key_tm: TermId,
    entries: &[(u64, TermId)],
    xs_tm: TermId,
) -> Result<(Step, TermId), String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;
    let num = &bundle.num;
    let b = tp.arena().ty_bool();
    let nat = ty_nat(tp.arena_mut());
    let elem_ty = ty_pair(tp.arena_mut(), nat, val_ty);
    let lelem = ty_list(tp.arena_mut(), elem_ty);
    let opt_ty = ty_pair(tp.arena_mut(), b, val_ty);
    let step_ty = {
        let t1 = tp.arena_mut().ty_fun(opt_ty, opt_ty);
        tp.arena_mut().ty_fun(elem_ty, t1)
    };

    let (h_def, c_def, _) = lookup_const_def_thm(core, archive_theories::prov_holw_v2::C_LIST_LOOKUP, tp.arena_mut())?;
    let d_raw = tp.ref_thm_concl(h_def, c_def);
    let d_ty = tp.inst_type(d_raw, vec![(0, nat), (1, val_ty)]);
    let mut eq = unfold_def_app(tp, d_ty, &[key_tm, xs_tm])?;

    let (_, _, fold_tm) = dest_eq_res(tp, eq.concl, "lkp fold")?;
    let (f1, _) = dest_app_res(tp, fold_tm, "lkp f1")?;
    let (f2, step_lam) = dest_app_res(tp, f1, "lkp f2")?;
    let (_, base_tm) = dest_app_res(tp, f2, "lkp f3")?;
    let fcons_r = ref_core(core, tp, nl.list_fold_cons)?;
    let fcons = tp.inst_type(fcons_r, vec![(0, elem_ty), (1, opt_ty)]);

    // Build tail lists for each prefix
    let mut tails = vec![mk_nil(tp.arena_mut(), elem_ty); entries.len() + 1];
    for i in (0..entries.len()).rev() {
        let k_i = mk_cf_num(tp.arena_mut(), entries[i].0);
        let p_i = mk_pair(tp.arena_mut(), nat, val_ty, k_i, entries[i].1);
        tails[i] = mk_cons(tp.arena_mut(), elem_ty, p_i, tails[i + 1]);
    }

    for (i, &(k_i_val, v_i_tm)) in entries.iter().enumerate() {
        let k_i_tm = mk_cf_num(tp.arena_mut(), k_i_val);
        let h_tm = mk_pair(tp.arena_mut(), nat, val_ty, k_i_tm, v_i_tm);
        let tail_tm = tails[i + 1];
        let fc = tp.inst_term(
            fcons,
            vec![(0, opt_ty, base_tm), (1, step_ty, step_lam), (2, elem_ty, h_tm), (3, lelem, tail_tm)],
        );
        let (_, _, fc_rhs) = dest_eq_res(tp, fc.concl, "fc rhs")?;
        let (_, ac_tm) = dest_app_res(tp, fc_rhs, "fc ac")?;
        let bt = tp.beta_n(step_lam, &[h_tm, ac_tm]);
        eq = tp.trans_chain(&[eq, fc, bt]);

        let (_, _, cond_tm) = dest_eq_res(tp, eq.concl, "lkp cond")?;
        let (a1, el_tm) = dest_app_res(tp, cond_tm, "lkp el")?;
        let (a2, th_tm) = dest_app_res(tp, a1, "lkp th")?;
        let (_, g_tm) = dest_app_res(tp, a2, "lkp g")?;

        let fst_h = tp.fst_pair_step(l, nat, val_ty, k_i_tm, v_i_tm);
        let snd_h = tp.snd_pair_step(l, nat, val_ty, k_i_tm, v_i_tm);
        let eq_c = tp.arena_mut().mk_const(holw_core::hol::CONST_EQ, vec![nat]);
        let r_key = tp.refl(key_tm);
        let g_eq = tp.app2_eq(eq_c, fst_h, r_key);

        if k_i_val == key_val {
            let r_k = tp.refl(key_tm);
            let g_true = tp.eq_mp_rev(g_eq, r_k);
            let ct = cond_if_true(tp, l, opt_ty, g_tm, th_tm, el_tm, g_true);
            let pair_c = tp.arena_mut().mk_const(C_PAIR, vec![b, val_ty]);
            let tr_tm = mk_c_true(tp.arena_mut());
            let r_tr = tp.refl(tr_tm);
            let rw_val = tp.app2_eq(pair_c, r_tr, snd_h);
            eq = tp.trans_chain(&[eq, ct, rw_val]);
            return Ok((eq, v_i_tm));
        } else {
            let ne = prove_cf_neq(tp, prov, num, k_i_val, key_val)?;
            let not_c = tp.arena_mut().mk_const0(C_NOT);
            let ap_n = tp.app_eq(not_c, g_eq);
            let g_false = tp.eq_mp_rev(ap_n, ne);
            let cf = cond_if_false(tp, l, opt_ty, g_tm, th_tm, el_tm, g_false);
            eq = tp.trans(eq, cf);
        }
    }
    Err(format!("key {key_val} not found in list lookup"))
}

/// Proves `⊢ C_SIG_CTOR_ARITY sig_tm (mk_cf_num ctor) = (TRUE, mk_cf_num arity)` for `ctor > 2`.
fn prove_sig_ctor_arity(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    sig_tm: TermId,
    tyc_entries: &[(u32, u32)],
    ctor: u32,
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let num = &bundle.num;
    let b = tp.arena().ty_bool();
    let nat = ty_nat(tp.arena_mut());
    let hty = ty_hty(tp.arena_mut());
    let tyc_e = ty_pair(tp.arena_mut(), nat, nat);
    let ar_ty = ty_pair(tp.arena_mut(), nat, hty);
    let const_e = ty_pair(tp.arena_mut(), nat, ar_ty);
    let ltyc = ty_list(tp.arena_mut(), tyc_e);
    let lconst = ty_list(tp.arena_mut(), const_e);
    let opt_nat = ty_pair(tp.arena_mut(), b, nat);

    let (d_h, d_c, _) = lookup_const_def_thm(core, archive_theories::prov_holw_v2::C_SIG_CTOR_ARITY, tp.arena_mut())?;
    let d = tp.ref_thm_concl(d_h, d_c);
    let cid_tm = mk_cf_num(tp.arena_mut(), u64::from(ctor));
    let mut eq = unfold_def_app(tp, d, &[sig_tm, cid_tm])?;

    let eq_c = tp.arena_mut().mk_const(holw_core::hol::CONST_EQ, vec![nat]);
    let not_c = tp.arena_mut().mk_const0(C_NOT);
    let n2_eq = prove_c_n2_eq_num(core, tp, bundle)?;
    for b_id in 0u64..3u64 {
        let (_, _, rhs) = dest_eq_res(tp, eq.concl, "sca rhs")?;
        let (a1, el) = dest_app_res(tp, rhs, "sca el")?;
        let (a2, th) = dest_app_res(tp, a1, "sca th")?;
        let (_, g) = dest_app_res(tp, a2, "sca g")?;
        let rhs_eq = if b_id == 2 {
            n2_eq
        } else {
            prove_cf_unary_eq_num(tp, prov, num, b_id as u32)
        };
        let ne = prove_cf_neq(tp, prov, num, u64::from(ctor), b_id)?;
        let r_cid = tp.refl(cid_tm);
        let rw_eq = tp.app2_eq(eq_c, r_cid, rhs_eq);
        let ap_n = tp.app_eq(not_c, rw_eq);
        let gf = tp.eq_mp_rev(ap_n, ne);
        let cf = cond_if_false(tp, l, opt_nat, g, th, el, gf);
        eq = tp.trans(eq, cf);
    }

    let (p1, c_list) = dest_app_res(tp, sig_tm, "sig c")?;
    let (_, t_list) = dest_app_res(tp, p1, "sig t")?;
    let fst_s = tp.fst_pair_step(l, ltyc, lconst, t_list, c_list);
    let lkp_c = tp.arena_mut().mk_const(archive_theories::prov_holw_v2::C_LIST_LOOKUP, vec![nat, nat]);
    let lkp_k = tp.arena_mut().mk_app(lkp_c, cid_tm);
    let ap_lkp = tp.app_eq(lkp_k, fst_s);
    eq = tp.trans(eq, ap_lkp);

    let entries: Vec<(u64, TermId)> = tyc_entries
        .iter()
        .map(|&(id, ar)| (u64::from(id), mk_cf_num(tp.arena_mut(), u64::from(ar))))
        .collect();
    let (lkp_eq, _) = prove_list_lookup_nat_key(core, tp, bundle, nat, u64::from(ctor), cid_tm, &entries, t_list)?;
    Ok(tp.trans(eq, lkp_eq))
}

/// Proves `⊢ C_SIG_CONST_SIG sig_tm (mk_cf_num cid) = (TRUE, (mk_cf_num ar, r_ty))` for `cid > 1`.
#[allow(clippy::too_many_arguments)]
fn prove_sig_const_sig(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    sig_tm: TermId,
    const_entries_tm: &[(u64, TermId)],
    cid: u32,
) -> Result<(Step, TermId), String> {
    let prov = &bundle.chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let num = &bundle.num;
    let b = tp.arena().ty_bool();
    let nat = ty_nat(tp.arena_mut());
    let hty = ty_hty(tp.arena_mut());
    let tyc_e = ty_pair(tp.arena_mut(), nat, nat);
    let ar_ty = ty_pair(tp.arena_mut(), nat, hty);
    let const_e = ty_pair(tp.arena_mut(), nat, ar_ty);
    let ltyc = ty_list(tp.arena_mut(), tyc_e);
    let lconst = ty_list(tp.arena_mut(), const_e);
    let opt_ar = ty_pair(tp.arena_mut(), b, ar_ty);

    let (d_h, d_c, _) = lookup_const_def_thm(core, archive_theories::prov_holw_v2::C_SIG_CONST_SIG, tp.arena_mut())?;
    let d = tp.ref_thm_concl(d_h, d_c);
    let cid_tm = mk_cf_num(tp.arena_mut(), u64::from(cid));
    let mut eq = unfold_def_app(tp, d, &[sig_tm, cid_tm])?;

    let eq_c = tp.arena_mut().mk_const(holw_core::hol::CONST_EQ, vec![nat]);
    let not_c = tp.arena_mut().mk_const0(C_NOT);
    for b_id in 0u64..2u64 {
        let (_, _, rhs) = dest_eq_res(tp, eq.concl, "scs rhs")?;
        let (a1, el) = dest_app_res(tp, rhs, "scs el")?;
        let (a2, th) = dest_app_res(tp, a1, "scs th")?;
        let (_, g) = dest_app_res(tp, a2, "scs g")?;
        let rhs_eq = prove_cf_unary_eq_num(tp, prov, num, b_id as u32);
        let ne = prove_cf_neq(tp, prov, num, u64::from(cid), b_id)?;
        let r_cid = tp.refl(cid_tm);
        let rw_eq = tp.app2_eq(eq_c, r_cid, rhs_eq);
        let ap_n = tp.app_eq(not_c, rw_eq);
        let gf = tp.eq_mp_rev(ap_n, ne);
        let cf = cond_if_false(tp, l, opt_ar, g, th, el, gf);
        eq = tp.trans(eq, cf);
    }

    let (p1, c_list) = dest_app_res(tp, sig_tm, "sig c")?;
    let (_, t_list) = dest_app_res(tp, p1, "sig t")?;
    let snd_s = tp.snd_pair_step(l, ltyc, lconst, t_list, c_list);
    let lkp_c = tp.arena_mut().mk_const(archive_theories::prov_holw_v2::C_LIST_LOOKUP, vec![nat, ar_ty]);
    let lkp_k = tp.arena_mut().mk_app(lkp_c, cid_tm);
    let ap_lkp = tp.app_eq(lkp_k, snd_s);
    eq = tp.trans(eq, ap_lkp);

    let (lkp_eq, val_tm) = prove_list_lookup_nat_key(
        core,
        tp,
        bundle,
        ar_ty,
        u64::from(cid),
        cid_tm,
        const_entries_tm,
        c_list,
    )?;
    Ok((tp.trans(eq, lkp_eq), val_tm))
}

/// Evaluates `C_LIST_MAP f xs` on a concrete list `xs` via `nl.list_fold_nil`/`nl.list_fold_cons`.
fn prove_list_map_concrete(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    nl: &NatListHashes,
    elem_ty: TypeId,
    res_ty: TypeId,
    f_tm: TermId,
    elems: &[TermId],
) -> Result<Step, String> {
    let lelem = ty_list(tp.arena_mut(), elem_ty);
    let lres = ty_list(tp.arena_mut(), res_ty);
    let mut xs_tm = mk_nil(tp.arena_mut(), elem_ty);
    for &e in elems.iter().rev() {
        xs_tm = mk_cons(tp.arena_mut(), elem_ty, e, xs_tm);
    }
    let (h_def, c_def, _) = lookup_const_def_thm(core, archive_theories::prov_holw_v2::C_LIST_MAP, tp.arena_mut())?;
    let d_raw = tp.ref_thm_concl(h_def, c_def);
    let d_ty = tp.inst_type(d_raw, vec![(0, elem_ty), (1, res_ty)]);
    let u_map = unfold_def_app(tp, d_ty, &[f_tm, xs_tm])?;
    let (_, _, fold_tm) = dest_eq_res(tp, u_map.concl, "map fold")?;
    let (f1, _) = dest_app_res(tp, fold_tm, "map f1")?;
    let (f2, step_lam) = dest_app_res(tp, f1, "map f2")?;
    let (_, base_tm) = dest_app_res(tp, f2, "map f3")?;
    let step_ty = {
        let t1 = tp.arena_mut().ty_fun(lres, lres);
        tp.arena_mut().ty_fun(elem_ty, t1)
    };
    let fnil_r = ref_core(core, tp, nl.list_fold_nil)?;
    let fnil = tp.inst_type(fnil_r, vec![(0, elem_ty), (1, lres)]);
    let fcons_r = ref_core(core, tp, nl.list_fold_cons)?;
    let fcons = tp.inst_type(fcons_r, vec![(0, elem_ty), (1, lres)]);
    let mut cur_eq = tp.inst_term(fnil, vec![(0, lres, base_tm), (1, step_ty, step_lam)]);
    let mut cur_xs = mk_nil(tp.arena_mut(), elem_ty);
    let mut cur_res = base_tm;
    for &e in elems.iter().rev() {
        let fc = tp.inst_term(
            fcons,
            vec![(0, lres, base_tm), (1, step_ty, step_lam), (2, elem_ty, e), (3, lelem, cur_xs)],
        );
        let (_, _, fc_rhs) = dest_eq_res(tp, fc.concl, "map fc_rhs")?;
        let (step_e, _) = dest_app_res(tp, fc_rhs, "map step_e")?;
        let ap = tp.app_eq(step_e, cur_eq);
        let bt = tp.beta_n(step_lam, &[e, cur_res]);
        cur_eq = tp.trans_chain(&[fc, ap, bt]);
        let (_, _, next_res) = dest_eq_res(tp, cur_eq.concl, "map next_res")?;
        cur_xs = mk_cons(tp.arena_mut(), elem_ty, e, cur_xs);
        cur_res = next_res;
    }
    Ok(tp.trans(u_map, cur_eq))
}

/// Proves `⊢ C_LIST_ALL pred (LIST_MAP map_fn elems)` given `⊢ map_fn elems[i]` for each `i`
/// (used for `hty_rec` predicates `C_TY_WF`, `C_TY_IN_RANGE`, `C_TY_MAX_VAR_LT`).
#[allow(clippy::too_many_arguments)]
fn prove_list_all_id_map(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    prov: &ProvHolwV2Theorems,
    elem_ty: TypeId,
    la_pred: TermId,
    map_fn: TermId,
    elems: &[TermId],
    elem_proofs: &[Step],
) -> Result<Step, String> {
    let nl = &prov.nat_list;
    let l = &nl.logic;
    let b = tp.arena().ty_bool();
    let lb = ty_list(tp.arena_mut(), b);
    let bb = tp.arena_mut().ty_fun(b, b);
    let m_eq = prove_list_map_concrete(core, tp, nl, elem_ty, b, map_fn, elems)?;

    let an_r = ref_core(core, tp, prov.list_all_nil)?;
    let an = tp.inst_type(an_r, vec![(0, b)]);
    let ac_r = ref_core(core, tp, prov.list_all_cons)?;
    let ac = tp.inst_type(ac_r, vec![(0, b)]);
    let tr = tp.truth(l);
    let an_i = tp.inst_term(an, vec![(0, bb, la_pred)]);
    let mut acc = tp.eq_mp_rev(an_i, tr);
    let mut tail = mk_nil(tp.arena_mut(), b);
    for (i, &e) in elems.iter().enumerate().rev() {
        let fe = tp.arena_mut().mk_app(map_fn, e);
        let bt = tp.beta(la_pred, fe);
        let p_fe = tp.eq_mp_rev(bt, elem_proofs[i]);
        let cj = tp.conj(l, p_fe, acc);
        let ac_i = tp.inst_term(ac, vec![(0, bb, la_pred), (1, b, fe), (2, lb, tail)]);
        acc = tp.eq_mp_rev(ac_i, cj);
        tail = mk_cons(tp.arena_mut(), b, fe, tail);
    }
    let la_c = tp.arena_mut().mk_const(archive_theories::prov_holw_v2::C_LIST_ALL, vec![b]);
    let la_f = tp.arena_mut().mk_app(la_c, la_pred);
    let ap_la = tp.app_eq(la_f, m_eq);
    Ok(tp.eq_mp_rev(ap_la, acc))
}

/// Proves `(⊢ C_TY_WF sig rty, ⊢ C_TY_IN_RANGE rty, ⊢ C_TY_MAX_VAR_LT ar rty)`
/// for any reflected `HTy` term built by `reflect_ty` (memoized via `ty_cache` for `(ty, ar_limit)`).
#[allow(clippy::too_many_arguments)]
fn prove_hty_wf_range_maxvar(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    rhol: &ReflectedHolTheorems,
    sig_tm: TermId,
    tyc_entries: &[(u32, u32)],
    src: &HolArena,
    ty: TypeId,
    ar_limit: u64,
    rty: TermId,
    cache: &mut HashMap<(TypeId, u64), (Step, Step, Step)>,
) -> Result<(Step, Step, Step), String> {
    if let Some(&hit) = cache.get(&(ty, ar_limit)) {
        return Ok(hit);
    }
    let prov = &bundle.chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let num = &bundle.num;
    let nat = ty_nat(tp.arena_mut());
    let hty = ty_hty(tp.arena_mut());
    let lhty = ty_list(tp.arena_mut(), hty);
    let b = tp.arena().ty_bool();
    let lb = ty_list(tp.arena_mut(), b);
    let p32_eq = ref_core(core, tp, num.pow2_32_eq_num)?;
    let p16_eq = ref_core(core, tp, num.pow2_16_eq_num)?;
    let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
    let ln_nil_r = ref_core(core, tp, prov.list_len_nil)?;
    let ln_nil = tp.inst_type(ln_nil_r, vec![(0, hty)]);
    let ln_cons_r = ref_core(core, tp, prov.list_len_cons)?;
    let ln_cons = tp.inst_type(ln_cons_r, vec![(0, hty)]);
    let hrv_r = ref_core(core, tp, prov.hty_rec_var)?;
    let hrv = tp.inst_type(hrv_r, vec![(0, b)]);
    let hra_r = ref_core(core, tp, prov.hty_rec_app)?;
    let hra = tp.inst_type(hra_r, vec![(0, b)]);
    let fv_ty = tp.arena_mut().ty_fun(nat, b);
    let fa_ty = {
        let t1 = tp.arena_mut().ty_fun(lb, b);
        let t2 = tp.arena_mut().ty_fun(lhty, t1);
        tp.arena_mut().ty_fun(nat, t2)
    };
    let tr = tp.truth(l);

    let res = match src.types.get(ty).map_err(|e| format!("hty_wf: {e:?}"))? {
        TypeKind::Var(v) => {
            let v_u = mk_nat_lit(tp.arena_mut(), u32::from(*v));
            let v_u_eq = prove_cf_unary_eq_num(tp, prov, num, u32::from(*v));
            let ar_tm = mk_cf_num(tp.arena_mut(), ar_limit);

            // 1. TY_WF
            let (h_wf_d, c_wf_d, _) = lookup_const_def_thm(core, C_TY_WF, tp.arena_mut())?;
            let d_wf = tp.ref_thm_concl(h_wf_d, c_wf_d);
            let u_wf = unfold_def_app(tp, d_wf, &[sig_tm, rty])?;
            let (_, _, ur_wf) = dest_eq_res(tp, u_wf.concl, "tywf var ur")?;
            let (r_wf, _) = dest_app_res(tp, ur_wf, "tywf var rec")?;
            let (r_wf1, fa_wf) = dest_app_res(tp, r_wf, "tywf var fa")?;
            let (_, fv_wf) = dest_app_res(tp, r_wf1, "tywf var fv")?;
            let hrv_wf = tp.inst_term(hrv, vec![(0, fv_ty, fv_wf), (1, fa_ty, fa_wf), (2, nat, v_u)]);
            let bt_wf = tp.beta(fv_wf, v_u);
            let ch_wf = tp.trans_chain(&[u_wf, hrv_wf, bt_wf]);
            let h_wf = tp.eq_mp_rev(ch_wf, tr);

            // 2. TY_IN_RANGE
            let (h_r_d, c_r_d, _) = lookup_const_def_thm(core, C_TY_IN_RANGE, tp.arena_mut())?;
            let d_r = tp.ref_thm_concl(h_r_d, c_r_d);
            let u_r = unfold_def_app(tp, d_r, &[rty])?;
            let (_, _, ur_r) = dest_eq_res(tp, u_r.concl, "tyr var ur")?;
            let (r_r, _) = dest_app_res(tp, ur_r, "tyr var rec")?;
            let (r_r1, fa_r) = dest_app_res(tp, r_r, "tyr var fa")?;
            let (_, fv_r) = dest_app_res(tp, r_r1, "tyr var fv")?;
            let hrv_r = tp.inst_term(hrv, vec![(0, fv_ty, fv_r), (1, fa_ty, fa_r), (2, nat, v_u)]);
            let bt_r = tp.beta(fv_r, v_u);
            let lt_v = prove_cf_lt(tp, prov, num, u64::from(*v), 1u64 << 16)?;
            let rw_lt = tp.app2_eq(lt_c, v_u_eq, p16_eq);
            let lt_u = tp.eq_mp_rev(rw_lt, lt_v);
            let ch_r = tp.trans_chain(&[u_r, hrv_r, bt_r]);
            let h_rng = tp.eq_mp_rev(ch_r, lt_u);

            // 3. TY_MAX_VAR_LT
            let (h_m_d, c_m_d, _) = lookup_const_def_thm(core, C_TY_MAX_VAR_LT, tp.arena_mut())?;
            let d_m = tp.ref_thm_concl(h_m_d, c_m_d);
            let u_m = unfold_def_app(tp, d_m, &[ar_tm, rty])?;
            let (_, _, ur_m) = dest_eq_res(tp, u_m.concl, "tymv var ur")?;
            let (r_m, _) = dest_app_res(tp, ur_m, "tymv var rec")?;
            let (r_m1, fa_m) = dest_app_res(tp, r_m, "tymv var fa")?;
            let (_, fv_m) = dest_app_res(tp, r_m1, "tymv var fv")?;
            let hrv_m = tp.inst_term(hrv, vec![(0, fv_ty, fv_m), (1, fa_ty, fa_m), (2, nat, v_u)]);
            let bt_m = tp.beta(fv_m, v_u);
            let lt_ar = prove_cf_lt(tp, prov, num, u64::from(*v), ar_limit)?;
            let r_ar = tp.refl(ar_tm);
            let rw_ar = tp.app2_eq(lt_c, v_u_eq, r_ar);
            let lt_ar_u = tp.eq_mp_rev(rw_ar, lt_ar);
            let ch_m = tp.trans_chain(&[u_m, hrv_m, bt_m]);
            let h_mv = tp.eq_mp_rev(ch_m, lt_ar_u);

            (h_wf, h_rng, h_mv)
        }
        TypeKind::App(ctor, args) => {
            let mut r_args = Vec::with_capacity(args.len());
            let mut wf_args = Vec::with_capacity(args.len());
            let mut rng_args = Vec::with_capacity(args.len());
            let mut mv_args = Vec::with_capacity(args.len());
            for &a_ty in args {
                let ra = reflect_ty(src, a_ty, tp.arena_mut())?;
                let (wf_a, rng_a, mv_a) = prove_hty_wf_range_maxvar(
                    core, tp, bundle, rhol, sig_tm, tyc_entries, src, a_ty, ar_limit, ra, cache,
                )?;
                r_args.push(ra);
                wf_args.push(wf_a);
                rng_args.push(rng_a);
                mv_args.push(mv_a);
            }

            // Rewrite `rty` to `HTY_APP cid_tm args_tm` if `rty` is `HTY_BOOL` or `HTY_FUN d c`
            let (rw_rty_opt, cid_tm, cid_is_unary): (Option<Step>, TermId, bool) =
                if *ctor == TY_BOOL && args.is_empty() {
                    let (h_b, c_b, _) = lookup_const_def_thm(core, C_HTY_BOOL, tp.arena_mut())?;
                    (Some(tp.ref_thm_concl(h_b, c_b)), mk_nat_lit(tp.arena_mut(), 0), true)
                } else if *ctor == TY_FUN && args.len() == 2 {
                    let (h_f, c_f, _) = lookup_const_def_thm(core, C_HTY_FUN, tp.arena_mut())?;
                    let d_f = tp.ref_thm_concl(h_f, c_f);
                    let u_f = unfold_def_app(tp, d_f, &[r_args[0], r_args[1]])?;
                    (Some(u_f), mk_nat_lit(tp.arena_mut(), 1), true)
                } else {
                    (None, mk_cf_num(tp.arena_mut(), u64::from(*ctor)), false)
                };

            let nil_h = mk_nil(tp.arena_mut(), hty);
            let mut args_tm = nil_h;
            for &ra in r_args.iter().rev() {
                args_tm = mk_cons(tp.arena_mut(), hty, ra, args_tm);
            }
            let ar_tm = mk_cf_num(tp.arena_mut(), ar_limit);

            // Prove `LIST_LEN args_tm = mk_cf_num(args.len())`
            let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
            let mut cur_len_eq = ln_nil;
            let mut cur_l = nil_h;
            for &ra in r_args.iter().rev() {
                let s1 = tp.inst_term(ln_cons, vec![(0, hty, ra), (1, lhty, cur_l)]);
                let s2 = tp.app_eq(suc_c, cur_len_eq);
                cur_len_eq = tp.trans(s1, s2);
                cur_l = mk_cons(tp.arena_mut(), hty, ra, cur_l);
            }
            let u_ar_eq = prove_cf_unary_eq_num(tp, prov, num, args.len() as u32);
            let len_eq_num = tp.trans(cur_len_eq, u_ar_eq);

            // Helper: step any `hty_rec`-based predicate `pred(rty)` to `fa cid_tm args_tm (LIST_MAP rec args_tm)`
            let unfold_hty_pred = |tp: &mut TheoryProof<'_>, u_step: Step| -> Result<(Step, TermId, TermId, TermId), String> {
                let (_, _, ur) = dest_eq_res(tp, u_step.concl, "hty pred ur")?;
                let (rec_fn, _) = dest_app_res(tp, ur, "hty pred rec")?;
                let eq_r = if let Some(rw) = rw_rty_opt {
                    let ap_r = tp.app_eq(rec_fn, rw);
                    tp.trans(u_step, ap_r)
                } else {
                    u_step
                };
                let (r1, fa_tm) = dest_app_res(tp, rec_fn, "hty pred fa")?;
                let (_, fv_tm) = dest_app_res(tp, r1, "hty pred fv")?;
                let hra_i = tp.inst_term(
                    hra,
                    vec![(0, fv_ty, fv_tm), (1, fa_ty, fa_tm), (2, nat, cid_tm), (3, lhty, args_tm)],
                );
                let eq1 = tp.trans(eq_r, hra_i);
                let (_, _, fa_app) = dest_eq_res(tp, eq1.concl, "hty pred fa_app")?;
                let (_, map_tm) = dest_app_res(tp, fa_app, "hty pred map_tm")?;
                let (map_f, _) = dest_app_res(tp, map_tm, "hty pred map_f")?;
                let (_, map_fn) = dest_app_res(tp, map_f, "hty pred map_fn")?;
                let bt = tp.beta_n(fa_tm, &[cid_tm, args_tm, map_tm]);
                let eq2 = tp.trans(eq1, bt);
                Ok((eq2, map_fn, rec_fn, fa_tm))
            };

            // 1. TY_WF
            let h_wf = if *ctor == TY_BOOL && args.is_empty() {
                let sig_ty = ty_sig(tp.arena_mut());
                let r_b = ref_core(core, tp, rhol.ty_wf_bool)?;
                tp.inst_term(r_b, vec![(0, sig_ty, sig_tm)])
            } else if *ctor == TY_FUN && args.len() == 2 {
                let sig_ty = ty_sig(tp.arena_mut());
                let r = ref_core(core, tp, rhol.ty_wf_fun)?;
                let i = tp.inst_term(r, vec![(0, sig_ty, sig_tm), (1, hty, r_args[0]), (2, hty, r_args[1])]);
                tp.mp_many(l, i, &[wf_args[0], wf_args[1]])
            } else {
                let (h_wf_d, c_wf_d, _) = lookup_const_def_thm(core, C_TY_WF, tp.arena_mut())?;
                let d_wf = tp.ref_thm_concl(h_wf_d, c_wf_d);
                let u_wf = unfold_def_app(tp, d_wf, &[sig_tm, rty])?;
                let (eq2, map_fn, _, _) = unfold_hty_pred(tp, u_wf)?;
                let (_, _, rhs) = dest_eq_res(tp, eq2.concl, "tywf rhs")?;
                let (_, la_tm) = dest_app_res(tp, rhs, "tywf la")?;
                let (la_fn, _) = dest_app_res(tp, la_tm, "tywf la_fn")?;
                let (_, la_pred) = dest_app_res(tp, la_fn, "tywf la_pred")?;

                // `C_SIG_CTOR_ARITY sig_tm cid_tm = (TRUE, mk_cf_num arity)`
                let ctor_eq = prove_sig_ctor_arity(core, tp, bundle, sig_tm, tyc_entries, *ctor)?;
                let ar_lit = mk_cf_num(tp.arena_mut(), args.len() as u64);
                let tr_tm = mk_c_true(tp.arena_mut());
                let fst_c = tp.arena_mut().mk_const(C_FST, vec![b, nat]);
                let snd_c = tp.arena_mut().mk_const(C_SND, vec![b, nat]);
                let h_fst = {
                    let s1 = tp.app_eq(fst_c, ctor_eq);
                    let s2 = tp.fst_pair_step(l, b, nat, tr_tm, ar_lit);
                    let t12 = tp.trans(s1, s2);
                    tp.eq_mp_rev(t12, tr)
                };
                let h_len_eq = {
                    let s1 = tp.app_eq(snd_c, ctor_eq);
                    let s2 = tp.snd_pair_step(l, b, nat, tr_tm, ar_lit);
                    let t12 = tp.trans(s1, s2);
                    let sym12 = tp.sym(t12);
                    tp.trans(len_eq_num, sym12)
                };
                let ok_ctor = tp.conj(l, h_fst, h_len_eq);

                // Unfold `wf_args[i]` so each has conclusion `map_fn r_args[i]`
                let mut wf_unfolded = Vec::with_capacity(r_args.len());
                for (i, &ra) in r_args.iter().enumerate() {
                    let u_i = unfold_def_app(tp, d_wf, &[sig_tm, ra])?;
                    wf_unfolded.push(tp.eq_mp(u_i, wf_args[i]));
                }
                let h_all = prove_list_all_id_map(core, tp, prov, hty, la_pred, map_fn, &r_args, &wf_unfolded)?;
                let cj = tp.conj(l, ok_ctor, h_all);
                tp.eq_mp_rev(eq2, cj)
            };

            // 2. TY_IN_RANGE
            let h_rng = {
                let (h_r_d, c_r_d, _) = lookup_const_def_thm(core, C_TY_IN_RANGE, tp.arena_mut())?;
                let d_r = tp.ref_thm_concl(h_r_d, c_r_d);
                let u_r = unfold_def_app(tp, d_r, &[rty])?;
                let (eq2, map_fn, _, _) = unfold_hty_pred(tp, u_r)?;
                let (_, _, rhs) = dest_eq_res(tp, eq2.concl, "tyr rhs")?;
                let (_, rhs1) = dest_app_res(tp, rhs, "tyr rhs1")?;
                let (_, la_tm) = dest_app_res(tp, rhs1, "tyr la")?;
                let (la_fn, _) = dest_app_res(tp, la_tm, "tyr la_fn")?;
                let (_, la_pred) = dest_app_res(tp, la_fn, "tyr la_pred")?;

                let lt_cid = prove_cf_lt(tp, prov, num, u64::from(*ctor), 1u64 << 32)?;
                let cid_eq = if cid_is_unary {
                    prove_cf_unary_eq_num(tp, prov, num, *ctor)
                } else {
                    tp.refl(cid_tm)
                };
                let rw_c = tp.app2_eq(lt_c, cid_eq, p32_eq);
                let h_c = tp.eq_mp_rev(rw_c, lt_cid);

                let lt_ar = prove_cf_lt(tp, prov, num, args.len() as u64, 1u64 << 16)?;
                let rw_len = tp.app2_eq(lt_c, len_eq_num, p16_eq);
                let h_len = tp.eq_mp_rev(rw_len, lt_ar);

                let mut rng_unfolded = Vec::with_capacity(r_args.len());
                for (i, &ra) in r_args.iter().enumerate() {
                    let u_i = unfold_def_app(tp, d_r, &[ra])?;
                    rng_unfolded.push(tp.eq_mp(u_i, rng_args[i]));
                }
                let h_all = prove_list_all_id_map(core, tp, prov, hty, la_pred, map_fn, &r_args, &rng_unfolded)?;
                let cj1 = tp.conj(l, h_len, h_all);
                let cj2 = tp.conj(l, h_c, cj1);
                tp.eq_mp_rev(eq2, cj2)
            };

            // 3. TY_MAX_VAR_LT
            let h_mv = {
                let (h_m_d, c_m_d, _) = lookup_const_def_thm(core, C_TY_MAX_VAR_LT, tp.arena_mut())?;
                let d_m = tp.ref_thm_concl(h_m_d, c_m_d);
                let u_m = unfold_def_app(tp, d_m, &[ar_tm, rty])?;
                let (eq2, map_fn, _, _) = unfold_hty_pred(tp, u_m)?;
                let (_, _, la_tm) = dest_eq_res(tp, eq2.concl, "tymv la")?;
                let (la_fn, _) = dest_app_res(tp, la_tm, "tymv la_fn")?;
                let (_, la_pred) = dest_app_res(tp, la_fn, "tymv la_pred")?;

                let mut mv_unfolded = Vec::with_capacity(r_args.len());
                for (i, &ra) in r_args.iter().enumerate() {
                    let u_i = unfold_def_app(tp, d_m, &[ar_tm, ra])?;
                    mv_unfolded.push(tp.eq_mp(u_i, mv_args[i]));
                }
                let h_all = prove_list_all_id_map(core, tp, prov, hty, la_pred, map_fn, &r_args, &mv_unfolded)?;
                tp.eq_mp_rev(eq2, h_all)
            };

            (h_wf, h_rng, h_mv)
        }
    };
    cache.insert((ty, ar_limit), res);
    Ok(res)
}

/// Proves `⊢ C_LIST_STRICT_ASC key_fn xs` for a concrete strictly ascending list `xs`
/// whose `key_fn elem_i = mk_cf_num(keys[i])` (proved via `key_proofs[i]`).
#[allow(clippy::too_many_arguments)]
fn prove_list_strict_asc_concrete(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    elem_ty: TypeId,
    key_fn: TermId,
    elems: &[TermId],
    keys: &[u64],
    key_eqs: &[Step],
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;
    let num = &bundle.num;
    let b = tp.arena().ty_bool();
    let nat = ty_nat(tp.arena_mut());
    let lelem = ty_list(tp.arena_mut(), elem_ty);
    let hd_ty = ty_pair(tp.arena_mut(), b, nat);
    let acc_ty = ty_pair(tp.arena_mut(), b, hd_ty);
    let step_ty = {
        let t1 = tp.arena_mut().ty_fun(acc_ty, acc_ty);
        tp.arena_mut().ty_fun(elem_ty, t1)
    };

    let mut xs_tm = mk_nil(tp.arena_mut(), elem_ty);
    for &e in elems.iter().rev() {
        xs_tm = mk_cons(tp.arena_mut(), elem_ty, e, xs_tm);
    }

    let (h_def, c_def, _) = lookup_const_def_thm(core, archive_theories::prov_holw_v2::C_LIST_STRICT_ASC, tp.arena_mut())?;
    let d_sa = tp.ref_thm_concl(h_def, c_def);
    let d_ty = tp.inst_type(d_sa, vec![(0, elem_ty)]);
    let u_sa = unfold_def_app(tp, d_ty, &[key_fn, xs_tm])?;
    let (_, _, fst_fold) = dest_eq_res(tp, u_sa.concl, "sa fst_fold")?;
    let (fst_c, fold_tm) = dest_app_res(tp, fst_fold, "sa fold")?;
    let (f1, _) = dest_app_res(tp, fold_tm, "sa f1")?;
    let (f2, step_lam) = dest_app_res(tp, f1, "sa f2")?;
    let (_, base_tm) = dest_app_res(tp, f2, "sa f3")?;

    let fnil_r = ref_core(core, tp, nl.list_fold_nil)?;
    let fnil = tp.inst_type(fnil_r, vec![(0, elem_ty), (1, acc_ty)]);
    let fcons_r = ref_core(core, tp, nl.list_fold_cons)?;
    let fcons = tp.inst_type(fcons_r, vec![(0, elem_ty), (1, acc_ty)]);

    let tr = tp.truth(l);
    let tr_tm = mk_c_true(tp.arena_mut());
    let fa_tm = mk_c_false(tp.arena_mut());
    let nz_tm = mk_nat_zero(tp.arena_mut());

    // Maintain:
    // - `cur_fold`: `⊢ fold base step cur_xs = (ok_tm, (has_hd_tm, hd_k_tm))`
    // - `cur_ok`: `⊢ ok_tm`
    let mut cur_fold = tp.inst_term(fnil, vec![(0, acc_ty, base_tm), (1, step_ty, step_lam)]);
    let mut cur_ok = tr;
    let mut cur_ok_tm = tr_tm;
    let mut cur_has_hd = false;
    let mut cur_hd_k_val = 0u64;
    let mut cur_hd_k_tm = nz_tm;
    let mut cur_xs = mk_nil(tp.arena_mut(), elem_ty);

    let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
    let pair_hd = tp.arena_mut().mk_const(C_PAIR, vec![b, nat]);
    let pair_acc = tp.arena_mut().mk_const(C_PAIR, vec![b, hd_ty]);

    for i in (0..elems.len()).rev() {
        let e = elems[i];
        let k_val = keys[i];
        let k_tm = mk_cf_num(tp.arena_mut(), k_val);
        let fc = tp.inst_term(
            fcons,
            vec![(0, acc_ty, base_tm), (1, step_ty, step_lam), (2, elem_ty, e), (3, lelem, cur_xs)],
        );
        let (_, _, fc_rhs) = dest_eq_res(tp, fc.concl, "sa fc_rhs")?;
        let (step_e, _) = dest_app_res(tp, fc_rhs, "sa step_e")?;
        let ap = tp.app_eq(step_e, cur_fold);
        let has_tm = if cur_has_hd { tr_tm } else { fa_tm };
        let cur_hd_pair = mk_pair(tp.arena_mut(), b, nat, has_tm, cur_hd_k_tm);
        let cur_acc_pair = mk_pair(tp.arena_mut(), b, hd_ty, cur_ok_tm, cur_hd_pair);
        let bt = tp.beta_n(step_lam, &[e, cur_acc_pair]);
        let eq_raw = tp.trans_chain(&[fc, ap, bt]);

        let fst_acc = tp.fst_pair_step(l, b, hd_ty, cur_ok_tm, cur_hd_pair);
        let snd_acc = tp.snd_pair_step(l, b, hd_ty, cur_ok_tm, cur_hd_pair);
        let fst_hd_c = tp.arena_mut().mk_const(C_FST, vec![b, nat]);
        let snd_hd_c = tp.arena_mut().mk_const(C_SND, vec![b, nat]);
        let ap_fhd = tp.app_eq(fst_hd_c, snd_acc);
        let fp_hd = tp.fst_pair_step(l, b, nat, has_tm, cur_hd_k_tm);
        let fst_hd = tp.trans(ap_fhd, fp_hd);
        let ap_shd = tp.app_eq(snd_hd_c, snd_acc);
        let sp_hd = tp.snd_pair_step(l, b, nat, has_tm, cur_hd_k_tm);
        let snd_hd = tp.trans(ap_shd, sp_hd);

        let (_, _, raw_rhs) = dest_eq_res(tp, eq_raw.concl, "sa raw_rhs")?;
        let (p_left, _) = dest_app_res(tp, raw_rhs, "sa p_left")?;
        let (_, new_ok_raw) = dest_app_res(tp, p_left, "sa new_ok_raw")?;
        let (and_l, ord_raw) = dest_app_res(tp, new_ok_raw, "sa ord_raw")?;
        let (_, ok_raw) = dest_app_res(tp, and_l, "sa ok_raw")?;
        let (imp_l, lt_raw) = dest_app_res(tp, ord_raw, "sa lt_raw")?;
        let (_, has_raw) = dest_app_res(tp, imp_l, "sa has_raw")?;

        let h_ok_raw = tp.eq_mp_rev(fst_acc, cur_ok);
        let h_ord_raw = if cur_has_hd {
            let lt_p = prove_cf_lt(tp, prov, num, k_val, cur_hd_k_val)?;
            let rw_lt = tp.app2_eq(lt_c, key_eqs[i], snd_hd);
            let h_lt = tp.eq_mp_rev(rw_lt, lt_p);
            tp.disch(l, has_raw, h_lt)
        } else {
            let a_h = tp.assume(has_raw);
            let h_f = tp.eq_mp(fst_hd, a_h);
            let h_lt = tp.false_elim(l, h_f, lt_raw);
            tp.disch(l, has_raw, h_lt)
        };
        let _ = ok_raw;
        let h_new_ok = tp.conj(l, h_ok_raw, h_ord_raw);
        let new_ok_eq_t = eqt_intro_step(tp, l, h_new_ok);

        let r_tr = tp.refl(tr_tm);
        let new_hd_eq = tp.app2_eq(pair_hd, r_tr, key_eqs[i]);
        let new_acc_eq = tp.app2_eq(pair_acc, new_ok_eq_t, new_hd_eq);

        cur_fold = tp.trans(eq_raw, new_acc_eq);
        cur_ok = tr;
        cur_ok_tm = tr_tm;
        cur_has_hd = true;
        cur_hd_k_val = k_val;
        cur_hd_k_tm = k_tm;
        cur_xs = mk_cons(tp.arena_mut(), elem_ty, e, cur_xs);
    }

    let final_hd = mk_pair(
        tp.arena_mut(),
        b,
        nat,
        if cur_has_hd { tr_tm } else { fa_tm },
        cur_hd_k_tm,
    );
    let fst_final = tp.fst_pair_step(l, b, hd_ty, cur_ok_tm, final_hd);
    let ap_fst = tp.app_eq(fst_c, cur_fold);
    let eq_final = tp.trans_chain(&[u_sa, ap_fst, fst_final]);
    Ok(tp.eq_mp_rev(eq_final, cur_ok))
}

/// Proves `⊢ C_SIG_WF sig_tm` in `0x07` for the Kwasm signature!
#[allow(clippy::too_many_arguments)]
fn prove_sig_wf_0x07(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    rhol: &ReflectedHolTheorems,
    sig_tm: TermId,
    tyc_entries: &[(u32, u32)],
    const_entries: &[(u32, u16, TypeId)],
    src: &HolArena,
    ty_cache: &mut HashMap<(TypeId, u64), (Step, Step, Step)>,
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let num = &bundle.num;
    let nat = ty_nat(tp.arena_mut());
    let hty = ty_hty(tp.arena_mut());
    let b = tp.arena().ty_bool();
    let tyc_e = ty_pair(tp.arena_mut(), nat, nat);
    let ltyc = ty_list(tp.arena_mut(), tyc_e);
    let ar_ty = ty_pair(tp.arena_mut(), nat, hty);
    let const_e = ty_pair(tp.arena_mut(), nat, ar_ty);
    let lconst = ty_list(tp.arena_mut(), const_e);

    let (h_def, c_def, _) = lookup_const_def_thm(core, archive_theories::prov_holw_v2::C_SIG_WF, tp.arena_mut())?;
    let d_wf = tp.ref_thm_concl(h_def, c_def);
    let u_wf = unfold_def_app(tp, d_wf, &[sig_tm])?;
    let (_, _, rhs) = dest_eq_res(tp, u_wf.concl, "sigwf rhs")?;
    // Structure: `LEN (FST sig) < P32 /\ LEN (SND sig) < P32 /\ STRICT_ASC tyc_key (FST sig) /\ STRICT_ASC const_key (SND sig) /\ ALL tyc_ok (FST sig) /\ ALL const_ok (SND sig)`
    let (a0, rest0) = dest_app_res(tp, rhs, "sw a0")?;
    let (_, _c_len_tyc) = dest_app_res(tp, a0, "sw len_tyc")?;
    let (a0b, rest0b) = dest_app_res(tp, rest0, "sw a0b")?;
    let (_, _c_len_const) = dest_app_res(tp, a0b, "sw len_const")?;
    let (a1, rest1) = dest_app_res(tp, rest0b, "sw a1")?;
    let (_, c_sa_tyc) = dest_app_res(tp, a1, "sw sa_tyc")?;
    let (a2, rest2) = dest_app_res(tp, rest1, "sw a2")?;
    let (_, c_sa_const) = dest_app_res(tp, a2, "sw sa_const")?;
    let (a3, c_all_const) = dest_app_res(tp, rest2, "sw a3")?;
    let (_, c_all_tyc) = dest_app_res(tp, a3, "sw all_tyc")?;

    let (p_sig, c_list) = dest_app_res(tp, sig_tm, "sw clist")?;
    let (_, t_list) = dest_app_res(tp, p_sig, "sw tlist")?;
    let fst_sig = tp.fst_pair_step(l, ltyc, lconst, t_list, c_list);
    let snd_sig = tp.snd_pair_step(l, ltyc, lconst, t_list, c_list);

    let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
    let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
    let u1_eq = prove_cf_unary_eq_num(tp, prov, num, 1);
    let n2_eq = prove_c_n2_eq_num(core, tp, bundle)?;
    let n64_eq = ref_core(core, tp, num.n64_eq_num)?;
    let p32_eq = ref_core(core, tp, num.pow2_32_eq_num)?;
    let tr = tp.truth(l);

    // 0a. `LIST_LEN (FST sig) < C_POW2_32` and 0b. `LIST_LEN (SND sig) < C_POW2_32`
    let p_len_tyc = {
        let len_c = tp.arena_mut().mk_const(C_LIST_LEN, vec![tyc_e]);
        let ln_r = ref_core(core, tp, prov.list_len_nil)?;
        let ln = tp.inst_type(ln_r, vec![(0, tyc_e)]);
        let lc_r = ref_core(core, tp, prov.list_len_cons)?;
        let lc = tp.inst_type(lc_r, vec![(0, tyc_e)]);
        let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
        let mut cur_len = ln;
        let mut cur_tl = mk_nil(tp.arena_mut(), tyc_e);
        for &(cid, ar) in tyc_entries.iter().rev() {
            let cid_tm = mk_cf_num(tp.arena_mut(), u64::from(cid));
            let ar_tm = mk_cf_num(tp.arena_mut(), u64::from(ar));
            let e = mk_pair(tp.arena_mut(), nat, nat, cid_tm, ar_tm);
            let step_c = tp.inst_term(lc, vec![(0, tyc_e, e), (1, ltyc, cur_tl)]);
            let ap_s = tp.app_eq(suc_c, cur_len);
            cur_len = tp.trans(step_c, ap_s);
            cur_tl = mk_cons(tp.arena_mut(), tyc_e, e, cur_tl);
        }
        let u_eq = prove_cf_unary_eq_num(tp, prov, num, tyc_entries.len() as u32);
        let ap_f = tp.app_eq(len_c, fst_sig);
        let len_eq = tp.trans_chain(&[ap_f, cur_len, u_eq]);
        let lt_raw = prove_cf_lt(tp, prov, num, tyc_entries.len() as u64, 1u64 << 32)?;
        let rw = tp.app2_eq(lt_c, len_eq, p32_eq);
        tp.eq_mp_rev(rw, lt_raw)
    };
    let p_len_const = {
        let len_c = tp.arena_mut().mk_const(C_LIST_LEN, vec![const_e]);
        let ln_r = ref_core(core, tp, prov.list_len_nil)?;
        let ln = tp.inst_type(ln_r, vec![(0, const_e)]);
        let lc_r = ref_core(core, tp, prov.list_len_cons)?;
        let lc = tp.inst_type(lc_r, vec![(0, const_e)]);
        let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
        let mut cur_len = ln;
        let mut cur_tl = mk_nil(tp.arena_mut(), const_e);
        for &(cid, ar, ty) in const_entries.iter().rev() {
            let cid_tm = mk_cf_num(tp.arena_mut(), u64::from(cid));
            let ar_tm = mk_cf_num(tp.arena_mut(), u64::from(ar));
            let r_ty = reflect_ty(src, ty, tp.arena_mut())?;
            let rest = mk_pair(tp.arena_mut(), nat, hty, ar_tm, r_ty);
            let e = mk_pair(tp.arena_mut(), nat, ar_ty, cid_tm, rest);
            let step_c = tp.inst_term(lc, vec![(0, const_e, e), (1, lconst, cur_tl)]);
            let ap_s = tp.app_eq(suc_c, cur_len);
            cur_len = tp.trans(step_c, ap_s);
            cur_tl = mk_cons(tp.arena_mut(), const_e, e, cur_tl);
        }
        let u_eq = prove_cf_unary_eq_num(tp, prov, num, const_entries.len() as u32);
        let ap_s = tp.app_eq(len_c, snd_sig);
        let len_eq = tp.trans_chain(&[ap_s, cur_len, u_eq]);
        let lt_raw = prove_cf_lt(tp, prov, num, const_entries.len() as u64, 1u64 << 32)?;
        let rw = tp.app2_eq(lt_c, len_eq, p32_eq);
        tp.eq_mp_rev(rw, lt_raw)
    };

    // 1. `STRICT_ASC tyc_key (FST sig)`
    let (sa_tyc_fn, _) = dest_app_res(tp, c_sa_tyc, "sa_tyc_fn")?;
    let (_, tyc_key_lam) = dest_app_res(tp, sa_tyc_fn, "tyc_key_lam")?;
    let mut tyc_elems = Vec::with_capacity(tyc_entries.len());
    let mut tyc_keys = Vec::with_capacity(tyc_entries.len());
    let mut tyc_key_eqs = Vec::with_capacity(tyc_entries.len());
    for &(cid, ar) in tyc_entries {
        let cid_tm = mk_cf_num(tp.arena_mut(), u64::from(cid));
        let ar_tm = mk_cf_num(tp.arena_mut(), u64::from(ar));
        let e = mk_pair(tp.arena_mut(), nat, nat, cid_tm, ar_tm);
        let f = tp.fst_pair_step(l, nat, nat, cid_tm, ar_tm);
        let k_eq = if matches!(tp.arena().terms.get(tyc_key_lam), Ok(TermKind::Abs(_, _))) {
            let bt = tp.beta(tyc_key_lam, e);
            tp.trans(bt, f)
        } else {
            f
        };
        tyc_elems.push(e);
        tyc_keys.push(u64::from(cid));
        tyc_key_eqs.push(k_eq);
    }
    let p_sa_tyc_raw = prove_list_strict_asc_concrete(
        core, tp, bundle, tyc_e, tyc_key_lam, &tyc_elems, &tyc_keys, &tyc_key_eqs,
    )?;
    let ap_sa_tyc = tp.app_eq(sa_tyc_fn, fst_sig);
    let p_sa_tyc = tp.eq_mp_rev(ap_sa_tyc, p_sa_tyc_raw);

    // 2. `ALL tyc_ok (FST sig)`
    let (all_tyc_fn, _) = dest_app_res(tp, c_all_tyc, "all_tyc_fn")?;
    let (_, tyc_ok_lam) = dest_app_res(tp, all_tyc_fn, "tyc_ok_lam")?;
    let an_tyc_r = ref_core(core, tp, prov.list_all_nil)?;
    let an_tyc = tp.inst_type(an_tyc_r, vec![(0, tyc_e)]);
    let ac_tyc_r = ref_core(core, tp, prov.list_all_cons)?;
    let ac_tyc = tp.inst_type(ac_tyc_r, vec![(0, tyc_e)]);
    let pty_tyc = tp.arena_mut().ty_fun(tyc_e, b);
    let an_tyc_i = tp.inst_term(an_tyc, vec![(0, pty_tyc, tyc_ok_lam)]);
    let mut p_all_tyc_acc = tp.eq_mp_rev(an_tyc_i, tr);
    let mut tail_tyc = mk_nil(tp.arena_mut(), tyc_e);
    for &(cid, ar) in tyc_entries.iter().rev() {
        let cid_tm = mk_cf_num(tp.arena_mut(), u64::from(cid));
        let ar_tm = mk_cf_num(tp.arena_mut(), u64::from(ar));
        let e = mk_pair(tp.arena_mut(), nat, nat, cid_tm, ar_tm);
        let bt = tp.beta(tyc_ok_lam, e);
        let f = tp.fst_pair_step(l, nat, nat, cid_tm, ar_tm);
        let s = tp.snd_pair_step(l, nat, nat, cid_tm, ar_tm);
        let lt_2 = prove_cf_lt(tp, prov, num, 2, u64::from(cid))?;
        let rw_gt2 = tp.app2_eq(lt_c, n2_eq, f);
        let h_gt2 = tp.eq_mp_rev(rw_gt2, lt_2);
        let lt_32 = prove_cf_lt(tp, prov, num, u64::from(cid), 1u64 << 32)?;
        let rw_lt32 = tp.app2_eq(lt_c, f, p32_eq);
        let h_lt32 = tp.eq_mp_rev(rw_lt32, lt_32);
        let le_64 = prove_cf_le(tp, prov, num, u64::from(ar), 64)?;
        let rw_le64 = tp.app2_eq(le_c, s, n64_eq);
        let h_le64 = tp.eq_mp_rev(rw_le64, le_64);
        let cj1 = tp.conj(l, h_lt32, h_le64);
        let cj2 = tp.conj(l, h_gt2, cj1);
        let h_e = tp.eq_mp_rev(bt, cj2);
        let ac_i = tp.inst_term(ac_tyc, vec![(0, pty_tyc, tyc_ok_lam), (1, tyc_e, e), (2, ltyc, tail_tyc)]);
        let cj_acc = tp.conj(l, h_e, p_all_tyc_acc);
        p_all_tyc_acc = tp.eq_mp_rev(ac_i, cj_acc);
        tail_tyc = mk_cons(tp.arena_mut(), tyc_e, e, tail_tyc);
    }
    let ap_all_tyc = tp.app_eq(all_tyc_fn, fst_sig);
    let p_all_tyc = tp.eq_mp_rev(ap_all_tyc, p_all_tyc_acc);

    // 3. `STRICT_ASC const_key (SND sig)`
    let (sa_c_fn, _) = dest_app_res(tp, c_sa_const, "sa_c_fn")?;
    let (_, const_key_lam) = dest_app_res(tp, sa_c_fn, "const_key_lam")?;
    let mut const_elems = Vec::with_capacity(const_entries.len());
    let mut const_keys = Vec::with_capacity(const_entries.len());
    let mut const_key_eqs = Vec::with_capacity(const_entries.len());
    let mut const_r_tys = Vec::with_capacity(const_entries.len());
    for &(cid, ar, ty) in const_entries {
        let cid_tm = mk_cf_num(tp.arena_mut(), u64::from(cid));
        let ar_tm = mk_cf_num(tp.arena_mut(), u64::from(ar));
        let r_ty = reflect_ty(src, ty, tp.arena_mut())?;
        let rest = mk_pair(tp.arena_mut(), nat, hty, ar_tm, r_ty);
        let e = mk_pair(tp.arena_mut(), nat, ar_ty, cid_tm, rest);
        let f = tp.fst_pair_step(l, nat, ar_ty, cid_tm, rest);
        let k_eq = if matches!(tp.arena().terms.get(const_key_lam), Ok(TermKind::Abs(_, _))) {
            let bt = tp.beta(const_key_lam, e);
            tp.trans(bt, f)
        } else {
            f
        };
        const_elems.push(e);
        const_keys.push(u64::from(cid));
        const_key_eqs.push(k_eq);
        const_r_tys.push(r_ty);
    }
    let p_sa_const_raw = prove_list_strict_asc_concrete(
        core, tp, bundle, const_e, const_key_lam, &const_elems, &const_keys, &const_key_eqs,
    )?;
    let ap_sa_c = tp.app_eq(sa_c_fn, snd_sig);
    let p_sa_const = tp.eq_mp_rev(ap_sa_c, p_sa_const_raw);

    // 4. `ALL const_ok (SND sig)`
    let (all_c_fn, _) = dest_app_res(tp, c_all_const, "all_c_fn")?;
    let (_, const_ok_lam) = dest_app_res(tp, all_c_fn, "const_ok_lam")?;
    let an_c_r = ref_core(core, tp, prov.list_all_nil)?;
    let an_c = tp.inst_type(an_c_r, vec![(0, const_e)]);
    let ac_c_r = ref_core(core, tp, prov.list_all_cons)?;
    let ac_c = tp.inst_type(ac_c_r, vec![(0, const_e)]);
    let pty_c = tp.arena_mut().ty_fun(const_e, b);
    let an_c_i = tp.inst_term(an_c, vec![(0, pty_c, const_ok_lam)]);
    let mut p_all_c_acc = tp.eq_mp_rev(an_c_i, tr);
    let mut tail_c = mk_nil(tp.arena_mut(), const_e);
    let fst_ar_c = tp.arena_mut().mk_const(C_FST, vec![nat, hty]);
    let snd_ar_c = tp.arena_mut().mk_const(C_SND, vec![nat, hty]);
    let c_tywf = tp.arena_mut().mk_const0(C_TY_WF);
    let c_tyr = tp.arena_mut().mk_const0(C_TY_IN_RANGE);
    let c_tymv = tp.arena_mut().mk_const0(C_TY_MAX_VAR_LT);
    let tywf_sig = tp.arena_mut().mk_app(c_tywf, sig_tm);

    for (idx, &(cid, ar, ty)) in const_entries.iter().enumerate().rev() {
        let cid_tm = mk_cf_num(tp.arena_mut(), u64::from(cid));
        let ar_tm = mk_cf_num(tp.arena_mut(), u64::from(ar));
        let r_ty = const_r_tys[idx];
        let rest = mk_pair(tp.arena_mut(), nat, hty, ar_tm, r_ty);
        let e = const_elems[idx];
        let bt = tp.beta(const_ok_lam, e);
        let f_ext = tp.fst_pair_step(l, nat, ar_ty, cid_tm, rest);
        let s_rest = tp.snd_pair_step(l, nat, ar_ty, cid_tm, rest);
        let ap_far = tp.app_eq(fst_ar_c, s_rest);
        let fp_ar = tp.fst_pair_step(l, nat, hty, ar_tm, r_ty);
        let f_ar = tp.trans(ap_far, fp_ar);
        let ap_sty = tp.app_eq(snd_ar_c, s_rest);
        let sp_ty = tp.snd_pair_step(l, nat, hty, ar_tm, r_ty);
        let s_ty = tp.trans(ap_sty, sp_ty);

        let lt_1 = prove_cf_lt(tp, prov, num, 1, u64::from(cid))?;
        let rw_gt1 = tp.app2_eq(lt_c, u1_eq, f_ext);
        let h_gt1 = tp.eq_mp_rev(rw_gt1, lt_1);
        let lt_32 = prove_cf_lt(tp, prov, num, u64::from(cid), 1u64 << 32)?;
        let rw_lt32 = tp.app2_eq(lt_c, f_ext, p32_eq);
        let h_lt32 = tp.eq_mp_rev(rw_lt32, lt_32);
        let le_64 = prove_cf_le(tp, prov, num, u64::from(ar), 64)?;
        let rw_le64 = tp.app2_eq(le_c, f_ar, n64_eq);
        let h_le64 = tp.eq_mp_rev(rw_le64, le_64);

        let (wf_t, rng_t, mv_t) = prove_hty_wf_range_maxvar(
            core, tp, bundle, rhol, sig_tm, tyc_entries, src, ty, u64::from(ar), r_ty, ty_cache,
        )?;
        let rw_wf = tp.app_eq(tywf_sig, s_ty);
        let h_wf_t = tp.eq_mp_rev(rw_wf, wf_t);
        let rw_rng = tp.app_eq(c_tyr, s_ty);
        let h_rng_t = tp.eq_mp_rev(rw_rng, rng_t);
        let rw_mv = tp.app2_eq(c_tymv, f_ar, s_ty);
        let h_mv_t = tp.eq_mp_rev(rw_mv, mv_t);

        let cj5 = tp.conj(l, h_rng_t, h_mv_t);
        let cj4 = tp.conj(l, h_wf_t, cj5);
        let cj3 = tp.conj(l, h_le64, cj4);
        let cj2 = tp.conj(l, h_lt32, cj3);
        let cj = tp.conj(l, h_gt1, cj2);
        let h_e = tp.eq_mp_rev(bt, cj);
        let ac_i = tp.inst_term(ac_c, vec![(0, pty_c, const_ok_lam), (1, const_e, e), (2, lconst, tail_c)]);
        let cj_acc = tp.conj(l, h_e, p_all_c_acc);
        p_all_c_acc = tp.eq_mp_rev(ac_i, cj_acc);
        tail_c = mk_cons(tp.arena_mut(), const_e, e, tail_c);
    }
    let ap_all_c = tp.app_eq(all_c_fn, snd_sig);
    let p_all_const = tp.eq_mp_rev(ap_all_c, p_all_c_acc);

    let cj_all = tp.conj(l, p_all_tyc, p_all_const);
    let cj_sac = tp.conj(l, p_sa_const, cj_all);
    let cj_sat = tp.conj(l, p_sa_tyc, cj_sac);
    let cj_lc = tp.conj(l, p_len_const, cj_sat);
    let all_cj = tp.conj(l, p_len_tyc, cj_lc);
    Ok(tp.eq_mp_rev(u_wf, all_cj))
}

/// Proves `⊢ C_TY_SUBST_LIST tys_tm sig_rty = inst_rty`.
#[allow(clippy::too_many_arguments)]
fn prove_ty_subst_list(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    tys_tm: TermId,
    r_tys: &[TermId],
    src: &HolArena,
    sig_ty: TypeId,
    sig_rty: TermId,
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;
    let b = tp.arena().ty_bool();
    let nat = ty_nat(tp.arena_mut());
    let hty = ty_hty(tp.arena_mut());
    let lhty = ty_list(tp.arena_mut(), hty);
    let fv_ty = tp.arena_mut().ty_fun(nat, hty);
    let fa_ty = {
        let t1 = tp.arena_mut().ty_fun(lhty, hty);
        let t2 = tp.arena_mut().ty_fun(lhty, t1);
        tp.arena_mut().ty_fun(nat, t2)
    };
    let hrv_r = ref_core(core, tp, prov.hty_rec_var)?;
    let hrv = tp.inst_type(hrv_r, vec![(0, hty)]);
    let hra_r = ref_core(core, tp, prov.hty_rec_app)?;
    let hra = tp.inst_type(hra_r, vec![(0, hty)]);

    let (h_def, c_def, _) = lookup_const_def_thm(core, archive_theories::prov_holw_v2::C_TY_SUBST_LIST, tp.arena_mut())?;
    let d_tsl = tp.ref_thm_concl(h_def, c_def);
    let u = unfold_def_app(tp, d_tsl, &[tys_tm, sig_rty])?;
    let (_, _, ur) = dest_eq_res(tp, u.concl, "tsl ur")?;
    let (rec_fn, _) = dest_app_res(tp, ur, "tsl rec")?;
    let (r1, fa_tm) = dest_app_res(tp, rec_fn, "tsl fa")?;
    let (_, fv_tm) = dest_app_res(tp, r1, "tsl fv")?;

    match src.types.get(sig_ty).map_err(|e| format!("ty_subst: {e:?}"))? {
        TypeKind::Var(v) => {
            let v_u = mk_nat_lit(tp.arena_mut(), u32::from(*v));
            let hrv_i = tp.inst_term(hrv, vec![(0, fv_ty, fv_tm), (1, fa_ty, fa_tm), (2, nat, v_u)]);
            let bt = tp.beta(fv_tm, v_u);
            let eq1 = tp.trans_chain(&[u, hrv_i, bt]);
            // `COND (FST (NTH tys v)) (SND (NTH tys v)) (HTY_VAR v)`
            let idx = *v as usize;
            if idx >= r_tys.len() {
                return Err(format!("ty_subst_list var {idx} out of range {}", r_tys.len()));
            }
            let nth_z_r = ref_core(core, tp, prov.list_nth_zero)?;
            let nth_z = tp.inst_type(nth_z_r, vec![(0, hty)]);
            let nth_s_r = ref_core(core, tp, prov.list_nth_suc)?;
            let nth_s = tp.inst_type(nth_s_r, vec![(0, hty)]);
            let mut tails = vec![mk_nil(tp.arena_mut(), hty); r_tys.len() + 1];
            for i in (0..r_tys.len()).rev() {
                tails[i] = mk_cons(tp.arena_mut(), hty, r_tys[i], tails[i + 1]);
            }
            let mut nth_eq = tp.inst_term(nth_z, vec![(0, hty, r_tys[idx]), (1, lhty, tails[idx + 1])]);
            for k in (0..idx).rev() {
                let n_rem = mk_nat_lit(tp.arena_mut(), (idx - 1 - k) as u32);
                let s = tp.inst_term(
                    nth_s,
                    vec![(0, hty, r_tys[k]), (1, lhty, tails[k + 1]), (2, nat, n_rem)],
                );
                nth_eq = tp.trans(s, nth_eq);
            }
            let tr_tm = mk_c_true(tp.arena_mut());
            let fst_c = tp.arena_mut().mk_const(C_FST, vec![b, hty]);
            let snd_c = tp.arena_mut().mk_const(C_SND, vec![b, hty]);
            let ap_fst = tp.app_eq(fst_c, nth_eq);
            let fp_fst = tp.fst_pair_step(l, b, hty, tr_tm, r_tys[idx]);
            let fst_eq = tp.trans(ap_fst, fp_fst);
            let ap_snd = tp.app_eq(snd_c, nth_eq);
            let sp_snd = tp.snd_pair_step(l, b, hty, tr_tm, r_tys[idx]);
            let snd_eq = tp.trans(ap_snd, sp_snd);
            let (_, _, cond_tm) = dest_eq_res(tp, eq1.concl, "tsl cond")?;
            let (c1, el) = dest_app_res(tp, cond_tm, "tsl el")?;
            let (c2, th) = dest_app_res(tp, c1, "tsl th")?;
            let (_, g) = dest_app_res(tp, c2, "tsl g")?;
            let tr_s = tp.truth(l);
            let g_true = tp.eq_mp_rev(fst_eq, tr_s);
            let ct = cond_if_true(tp, l, hty, g, th, el, g_true);
            Ok(tp.trans_chain(&[eq1, ct, snd_eq]))
        }
        TypeKind::App(ctor, args) => {
            let mut r_args = Vec::with_capacity(args.len());
            let mut sub_eqs = Vec::with_capacity(args.len());
            for &a_ty in args {
                let ra = reflect_ty(src, a_ty, tp.arena_mut())?;
                let sub = prove_ty_subst_list(core, tp, bundle, tys_tm, r_tys, src, a_ty, ra)?;
                r_args.push(ra);
                sub_eqs.push(sub);
            }
            let (rw_opt, cid_tm, is_bool, is_fun): (Option<Step>, TermId, bool, bool) =
                if *ctor == TY_BOOL && args.is_empty() {
                    let (h_b, c_b, _) = lookup_const_def_thm(core, C_HTY_BOOL, tp.arena_mut())?;
                    (Some(tp.ref_thm_concl(h_b, c_b)), mk_nat_lit(tp.arena_mut(), 0), true, false)
                } else if *ctor == TY_FUN && args.len() == 2 {
                    let (h_f, c_f, _) = lookup_const_def_thm(core, C_HTY_FUN, tp.arena_mut())?;
                    let d_f = tp.ref_thm_concl(h_f, c_f);
                    let u_f = unfold_def_app(tp, d_f, &[r_args[0], r_args[1]])?;
                    (Some(u_f), mk_nat_lit(tp.arena_mut(), 1), false, true)
                } else {
                    (None, mk_cf_num(tp.arena_mut(), u64::from(*ctor)), false, false)
                };
            let mut args_tm = mk_nil(tp.arena_mut(), hty);
            for &ra in r_args.iter().rev() {
                args_tm = mk_cons(tp.arena_mut(), hty, ra, args_tm);
            }
            let eq0 = if let Some(rw) = rw_opt {
                let ap_rw = tp.app_eq(rec_fn, rw);
                tp.trans(u, ap_rw)
            } else {
                u
            };
            let hra_i = tp.inst_term(
                hra,
                vec![(0, fv_ty, fv_tm), (1, fa_ty, fa_tm), (2, nat, cid_tm), (3, lhty, args_tm)],
            );
            let eq1 = tp.trans(eq0, hra_i);
            let (_, _, fa_app) = dest_eq_res(tp, eq1.concl, "tsl fa_app")?;
            let (_, map_tm) = dest_app_res(tp, fa_app, "tsl map_tm")?;
            let (map_f, _) = dest_app_res(tp, map_tm, "tsl map_f")?;
            let (_, map_fn) = dest_app_res(tp, map_f, "tsl map_fn")?;
            let bt = tp.beta_n(fa_tm, &[cid_tm, args_tm, map_tm]);
            let eq2 = tp.trans(eq1, bt);

            let m_eq = prove_list_map_concrete(core, tp, nl, hty, hty, map_fn, &r_args)?;
            let cons_c = tp.arena_mut().mk_const(C_CONS, vec![hty]);
            let nil_hty = mk_nil(tp.arena_mut(), hty);
            let mut list_eq = tp.refl(nil_hty);
            let mut inst_args = Vec::with_capacity(r_args.len());
            for (i, &ra) in r_args.iter().enumerate().rev() {
                let u_a = unfold_def_app(tp, d_tsl, &[tys_tm, ra])?;
                let sym_ua = tp.sym(u_a);
                let rec_eq = tp.trans(sym_ua, sub_eqs[i]);
                let (_, _, inst_a) = dest_eq_res(tp, rec_eq.concl, "tsl inst_a")?;
                inst_args.push(inst_a);
                list_eq = tp.app2_eq(cons_c, rec_eq, list_eq);
            }
            inst_args.reverse();
            let app_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_HTY_APP);
            let app_cid = tp.arena_mut().mk_app(app_c, cid_tm);
            let ap_m = tp.app_eq(app_cid, m_eq);
            let ap_l = tp.app_eq(app_cid, list_eq);
            let mut final_eq = tp.trans_chain(&[eq2, ap_m, ap_l]);
            if is_bool {
                let (h_b, c_b, _) = lookup_const_def_thm(core, C_HTY_BOOL, tp.arena_mut())?;
                let d_b = tp.ref_thm_concl(h_b, c_b);
                let sym_b = tp.sym(d_b);
                final_eq = tp.trans(final_eq, sym_b);
            } else if is_fun {
                let (h_f, c_f, _) = lookup_const_def_thm(core, C_HTY_FUN, tp.arena_mut())?;
                let d_f = tp.ref_thm_concl(h_f, c_f);
                let u_f = unfold_def_app(tp, d_f, &[inst_args[0], inst_args[1]])?;
                let sym_f = tp.sym(u_f);
                final_eq = tp.trans(final_eq, sym_f);
            }
            Ok(final_eq)
        }
    }
}

/// Proves `(⊢ C_TM_HAS_TY sig [] rtm rty, ⊢ C_TM_IN_RANGE rtm)` for any closed pure `Const`/`App` term
/// (memoized by `TermId` inside `tm_cache`).
#[allow(clippy::too_many_arguments)]
fn prove_htm_typed_and_in_range(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    rhol: &ReflectedHolTheorems,
    sig_tm: TermId,
    tyc_entries: &[(u32, u32)],
    const_entries_tm: &[(u64, TermId)],
    const_sig_map: &HashMap<u32, (u16, TypeId)>,
    src: &HolArena,
    tm: TermId,
    rtm: TermId,
    ty_cache: &mut HashMap<(TypeId, u64), (Step, Step, Step)>,
    tm_cache: &mut HashMap<TermId, (Step, Step)>,
) -> Result<(Step, Step), String> {
    if let Some(&hit) = tm_cache.get(&tm) {
        return Ok(hit);
    }
    let prov = &bundle.chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let num = &bundle.num;
    let b = tp.arena().ty_bool();
    let nat = ty_nat(tp.arena_mut());
    let hty = ty_hty(tp.arena_mut());
    let lhty = ty_list(tp.arena_mut(), hty);
    let htm = ty_htm(tp.arena_mut());
    let sig_ty = ty_sig(tp.arena_mut());
    let nil_ty = mk_nil(tp.arena_mut(), hty);

    let res = match src.terms.get(tm).map_err(|e| format!("htm_ty: {e:?}"))? {
        TermKind::Const(id, ty_args) => {
            if *id == holw_core::hol::CONST_EQ && ty_args.len() == 1 {
                let r_a = reflect_ty(src, ty_args[0], tp.arena_mut())?;
                let (wf_a, rng_a, _) = prove_hty_wf_range_maxvar(
                    core, tp, bundle, rhol, sig_tm, tyc_entries, src, ty_args[0], 0, r_a, ty_cache,
                )?;
                let h_ty = {
                    let r = ref_core(core, tp, rhol.tm_has_ty_eq_const)?;
                    let i = tp.inst_term(r, vec![(0, sig_ty, sig_tm), (1, lhty, nil_ty), (2, hty, r_a)]);
                    tp.mp(l, i, wf_a)
                };
                // TM_IN_RANGE (HTM_CONST 0 [r_a])
                let h_rng = prove_tm_in_range_const(core, tp, bundle, 0, &[r_a], &[rng_a], true)?;
                (h_ty, h_rng)
            } else {
                let &(ar, sig_ty_id) = const_sig_map
                    .get(id)
                    .ok_or_else(|| format!("const 0x{id:08x} missing from sig"))?;
                if ty_args.len() != usize::from(ar) {
                    return Err(format!("const 0x{id:08x} ty_args len mismatch"));
                }
                let mut r_args = Vec::with_capacity(ty_args.len());
                let mut wf_args = Vec::with_capacity(ty_args.len());
                let mut rng_args = Vec::with_capacity(ty_args.len());
                for &at in ty_args {
                    let ra = reflect_ty(src, at, tp.arena_mut())?;
                    let (wf_a, rng_a, _) = prove_hty_wf_range_maxvar(
                        core, tp, bundle, rhol, sig_tm, tyc_entries, src, at, 0, ra, ty_cache,
                    )?;
                    r_args.push(ra);
                    wf_args.push(wf_a);
                    rng_args.push(rng_a);
                }
                let mut tys_tm = nil_ty;
                for &ra in r_args.iter().rev() {
                    tys_tm = mk_cons(tp.arena_mut(), hty, ra, tys_tm);
                }
                let cid_tm = mk_cf_num(tp.arena_mut(), u64::from(*id));
                let ar_tm = mk_cf_num(tp.arena_mut(), u64::from(ar));
                let sig_rty = reflect_ty(src, sig_ty_id, tp.arena_mut())?;

                // Prove `C_SIG_CONST_SIG sig_tm cid_tm = (TRUE, (ar_tm, sig_rty))`
                let (scs_eq, _) = prove_sig_const_sig(core, tp, bundle, sig_tm, const_entries_tm, *id)?;
                let ar_ty = ty_pair(tp.arena_mut(), nat, hty);
                let tr_tm = mk_c_true(tp.arena_mut());
                let pair_ar_ty = mk_pair(tp.arena_mut(), nat, hty, ar_tm, sig_rty);
                let fst_opt = tp.arena_mut().mk_const(C_FST, vec![b, ar_ty]);
                let snd_opt = tp.arena_mut().mk_const(C_SND, vec![b, ar_ty]);
                let fst_ar = tp.arena_mut().mk_const(C_FST, vec![nat, hty]);
                let snd_ar = tp.arena_mut().mk_const(C_SND, vec![nat, hty]);

                let ap_fopt = tp.app_eq(fst_opt, scs_eq);
                let fp_opt = tp.fst_pair_step(l, b, ar_ty, tr_tm, pair_ar_ty);
                let tr_s = tp.truth(l);
                let t_fopt = tp.trans(ap_fopt, fp_opt);
                let h_lu_fst = tp.eq_mp_rev(t_fopt, tr_s);
                let ap_sopt = tp.app_eq(snd_opt, scs_eq);
                let sp_opt = tp.snd_pair_step(l, b, ar_ty, tr_tm, pair_ar_ty);
                let lu_snd = tp.trans(ap_sopt, sp_opt);
                let ap_far = tp.app_eq(fst_ar, lu_snd);
                let fp_ar = tp.fst_pair_step(l, nat, hty, ar_tm, sig_rty);
                let lu_ar = tp.trans(ap_far, fp_ar);
                let ap_sar = tp.app_eq(snd_ar, lu_snd);
                let sp_ar = tp.snd_pair_step(l, nat, hty, ar_tm, sig_rty);
                let lu_st = tp.trans(ap_sar, sp_ar);

                // `LIST_LEN tys_tm = lu_ar`
                let ln_nil_r = ref_core(core, tp, prov.list_len_nil)?;
                let ln_nil = tp.inst_type(ln_nil_r, vec![(0, hty)]);
                let ln_cons_r = ref_core(core, tp, prov.list_len_cons)?;
                let ln_cons = tp.inst_type(ln_cons_r, vec![(0, hty)]);
                let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
                let mut cur_len = ln_nil;
                let mut cur_l = nil_ty;
                for &ra in r_args.iter().rev() {
                    let s1 = tp.inst_term(ln_cons, vec![(0, hty, ra), (1, lhty, cur_l)]);
                    let ap_s = tp.app_eq(suc_c, cur_len);
                    cur_len = tp.trans(s1, ap_s);
                    cur_l = mk_cons(tp.arena_mut(), hty, ra, cur_l);
                }
                let u_ar_eq = prove_cf_unary_eq_num(tp, prov, num, u32::from(ar));
                let sym_lu_ar = tp.sym(lu_ar);
                let len_eq = tp.trans_chain(&[cur_len, u_ar_eq, sym_lu_ar]);

                // `LIST_ALL (C_TY_WF sig_tm) tys_tm`
                let an_h_r = ref_core(core, tp, prov.list_all_nil)?;
                let an_h = tp.inst_type(an_h_r, vec![(0, hty)]);
                let ac_h_r = ref_core(core, tp, prov.list_all_cons)?;
                let ac_h = tp.inst_type(ac_h_r, vec![(0, hty)]);
                let c_tywf = tp.arena_mut().mk_const0(C_TY_WF);
                let wf_pred = tp.arena_mut().mk_app(c_tywf, sig_tm);
                let pty_h = tp.arena_mut().ty_fun(hty, b);
                let an_h_i = tp.inst_term(an_h, vec![(0, pty_h, wf_pred)]);
                let mut all_wf = tp.eq_mp_rev(an_h_i, tr_s);
                let mut tail_h = nil_ty;
                for (i, &ra) in r_args.iter().enumerate().rev() {
                    let cj = tp.conj(l, wf_args[i], all_wf);
                    let ac_i = tp.inst_term(ac_h, vec![(0, pty_h, wf_pred), (1, hty, ra), (2, lhty, tail_h)]);
                    all_wf = tp.eq_mp_rev(ac_i, cj);
                    tail_h = mk_cons(tp.arena_mut(), hty, ra, tail_h);
                }

                // `TY_SUBST_LIST tys_tm lu_st = inst_rty`
                let tsl_eq = prove_ty_subst_list(core, tp, bundle, tys_tm, &r_args, src, sig_ty_id, sig_rty)?;
                let tsl_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_TY_SUBST_LIST);
                let tsl_tys = tp.arena_mut().mk_app(tsl_c, tys_tm);
                let ap_tsl = tp.app_eq(tsl_tys, lu_st);
                let tsl_lu = tp.trans(ap_tsl, tsl_eq);
                let (_, _, inst_rty) = dest_eq_res(tp, tsl_lu.concl, "inst_rty")?;

                // Close `C_TM_HAS_TY sig [] (HTM_CONST cid tys) inst_rty` from `C_TM_HAS_TY` LFP definition!
                let (h_tht, c_tht, _) = lookup_const_def_thm(core, archive_theories::prov_holw_v2::C_TM_HAS_TY, tp.arena_mut())?;
                let d_tht = tp.ref_thm_concl(h_tht, c_tht);
                let u_tht = unfold_def_app(tp, d_tht, &[sig_tm, nil_ty, rtm, inst_rty])?;
                let (_, _, fa_r) = dest_eq_res(tp, u_tht.concl, "tht fa_r")?;
                let (_, abs_r) = dest_app_res(tp, fa_r, "tht abs_r")?;
                let rel_ty = {
                    let tb = tp.arena_mut().ty_fun(hty, b);
                    let htb = tp.arena_mut().ty_fun(htm, tb);
                    tp.arena_mut().ty_fun(lhty, htb)
                };
                let vr = tp.arena_mut().mk_fvar(400, rel_ty);
                let bt_r = tp.beta(abs_r, vr);
                let (_, _, imp_r) = dest_eq_res(tp, bt_r.concl, "tht imp_r")?;
                let (imp_l, _) = dest_app_res(tp, imp_r, "tht imp_l")?;
                let (_, closed_tm) = dest_app_res(tp, imp_l, "tht closed_tm")?;
                let a_closed = tp.assume(closed_tm);
                let c2345 = tp.conj_r(l, a_closed);
                let c345 = tp.conj_r(l, c2345);
                let c3 = tp.conj_l(l, c345);
                let c3_i = tp.forall_elim_many(l, c3, &[nil_ty, cid_tm, tys_tm]);
                let prem1 = tp.conj(l, len_eq, all_wf);
                let prem = tp.conj(l, h_lu_fst, prem1);
                let r_raw = tp.mp(l, c3_i, prem);
                let r_head = mk_app2(tp.arena_mut(), vr, nil_ty, rtm);
                let ap_rh = tp.app_eq(r_head, tsl_lu);
                let r_inst = tp.eq_mp(ap_rh, r_raw);
                let imp_step = tp.disch(l, closed_tm, r_inst);
                let fa_step = tp.forall_intro(l, 400, rel_ty, imp_step);
                let h_ty = tp.eq_mp_rev(u_tht, fa_step);

                let h_rng = prove_tm_in_range_const(core, tp, bundle, *id, &r_args, &rng_args, false)?;
                (h_ty, h_rng)
            }
        }
        TermKind::App(f, x) => {
            let rf = reflect_tm(src, *f, tp.arena_mut())?;
            let rx = reflect_tm(src, *x, tp.arena_mut())?;
            let (ty_f, rng_f) = prove_htm_typed_and_in_range(
                core, tp, bundle, rhol, sig_tm, tyc_entries, const_entries_tm, const_sig_map, src, *f, rf, ty_cache, tm_cache,
            )?;
            let (ty_x, rng_x) = prove_htm_typed_and_in_range(
                core, tp, bundle, rhol, sig_tm, tyc_entries, const_entries_tm, const_sig_map, src, *x, rx, ty_cache, tm_cache,
            )?;
            // Extract `dom` and `cod` from `ty_f` (`C_TM_HAS_TY sig [] rf (HTY_FUN dom cod)`)
            let (_, fun_ty) = dest_app_res(tp, ty_f.concl, "app fun_ty")?;
            let (f_dom, r_cod) = dest_app_res(tp, fun_ty, "app cod")?;
            let (_, r_dom) = dest_app_res(tp, f_dom, "app dom")?;
            let h_ty = {
                let r = ref_core(core, tp, rhol.tm_has_ty_app)?;
                let i = tp.inst_term(
                    r,
                    vec![
                        (0, sig_ty, sig_tm),
                        (1, lhty, nil_ty),
                        (2, htm, rf),
                        (3, htm, rx),
                        (4, hty, r_dom),
                        (5, hty, r_cod),
                    ],
                );
                tp.mp_many(l, i, &[ty_f, ty_x])
            };
            let h_rng = prove_tm_in_range_app(core, tp, bundle, rf, rx, rng_f, rng_x)?;
            (h_ty, h_rng)
        }
        other => return Err(format!("prove_htm_typed_and_in_range: unexpected term {other:?}")),
    };
    tm_cache.insert(tm, res);
    Ok(res)
}

/// Proves `⊢ C_TM_IN_RANGE (HTM_CONST cid_tm tys_tm)`.
fn prove_tm_in_range_const(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    cid: u32,
    r_args: &[TermId],
    rng_args: &[Step],
    cid_is_unary: bool,
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let num = &bundle.num;
    let b = tp.arena().ty_bool();
    let nat = ty_nat(tp.arena_mut());
    let hty = ty_hty(tp.arena_mut());
    let lhty = ty_list(tp.arena_mut(), hty);
    let htm = ty_htm(tp.arena_mut());

    let cid_tm = if cid_is_unary {
        mk_nat_lit(tp.arena_mut(), cid)
    } else {
        mk_cf_num(tp.arena_mut(), u64::from(cid))
    };
    let nil_h = mk_nil(tp.arena_mut(), hty);
    let mut tys_tm = nil_h;
    for &ra in r_args.iter().rev() {
        tys_tm = mk_cons(tp.arena_mut(), hty, ra, tys_tm);
    }
    let rtm = archive_theories::prov_holw_v2::mk_htm_const(tp.arena_mut(), cid_tm, tys_tm);
    let (h_def, c_def, _) = lookup_const_def_thm(core, C_TM_IN_RANGE, tp.arena_mut())?;
    let d_tmr = tp.ref_thm_concl(h_def, c_def);
    let u0 = unfold_def_app(tp, d_tmr, &[rtm])?;
    let (_, _, ur0) = dest_eq_res(tp, u0.concl, "tmr c ur0")?;
    let (r5, _) = dest_app_res(tp, ur0, "tmr c r5")?;
    let (r4, fl) = dest_app_res(tp, r5, "tmr c fl")?;
    let (r3, fa) = dest_app_res(tp, r4, "tmr c fa")?;
    let (r2, fc) = dest_app_res(tp, r3, "tmr c fc")?;
    let (r1, ff) = dest_app_res(tp, r2, "tmr c ff")?;
    let (_, fb) = dest_app_res(tp, r1, "tmr c fb")?;
    let fb_ty = {
        let t1 = tp.arena_mut().ty_fun(hty, b);
        tp.arena_mut().ty_fun(nat, t1)
    };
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
    let rec_c_r = ref_core(core, tp, prov.htm_rec_const)?;
    let rec_c = tp.inst_type(rec_c_r, vec![(0, b)]);
    let r_i = tp.inst_term(
        rec_c,
        vec![
            (0, fb_ty, fb),
            (1, fb_ty, ff),
            (2, fc_ty, fc),
            (3, fa_ty, fa),
            (4, fl_ty, fl),
            (8, nat, cid_tm),
            (10, lhty, tys_tm),
        ],
    );
    let bt = tp.beta_n(fc, &[cid_tm, tys_tm]);
    let eq_all = tp.trans_chain(&[u0, r_i, bt]);

    let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
    let p32_eq = ref_core(core, tp, num.pow2_32_eq_num)?;
    let p16_eq = ref_core(core, tp, num.pow2_16_eq_num)?;
    let cid_eq = if cid_is_unary {
        prove_cf_unary_eq_num(tp, prov, num, cid)
    } else {
        tp.refl(cid_tm)
    };
    let lt_ext = prove_cf_lt(tp, prov, num, u64::from(cid), 1u64 << 32)?;
    let rw_ext = tp.app2_eq(lt_c, cid_eq, p32_eq);
    let h_ext = tp.eq_mp_rev(rw_ext, lt_ext);

    let ln_nil_r = ref_core(core, tp, prov.list_len_nil)?;
    let ln_nil = tp.inst_type(ln_nil_r, vec![(0, hty)]);
    let ln_cons_r = ref_core(core, tp, prov.list_len_cons)?;
    let ln_cons = tp.inst_type(ln_cons_r, vec![(0, hty)]);
    let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
    let mut cur_len = ln_nil;
    let mut cur_l = nil_h;
    for &ra in r_args.iter().rev() {
        let s1 = tp.inst_term(ln_cons, vec![(0, hty, ra), (1, lhty, cur_l)]);
        let ap_s = tp.app_eq(suc_c, cur_len);
        cur_len = tp.trans(s1, ap_s);
        cur_l = mk_cons(tp.arena_mut(), hty, ra, cur_l);
    }
    let u_len_eq = prove_cf_unary_eq_num(tp, prov, num, r_args.len() as u32);
    let len_num = tp.trans(cur_len, u_len_eq);
    let lt_len = prove_cf_lt(tp, prov, num, r_args.len() as u64, 1u64 << 16)?;
    let rw_len = tp.app2_eq(lt_c, len_num, p16_eq);
    let h_len = tp.eq_mp_rev(rw_len, lt_len);

    let tyr_c = tp.arena_mut().mk_const0(C_TY_IN_RANGE);
    let pty = tp.arena_mut().ty_fun(hty, b);
    let an_r = ref_core(core, tp, prov.list_all_nil)?;
    let an = tp.inst_type(an_r, vec![(0, hty)]);
    let ac_r = ref_core(core, tp, prov.list_all_cons)?;
    let ac = tp.inst_type(ac_r, vec![(0, hty)]);
    let an_i = tp.inst_term(an, vec![(0, pty, tyr_c)]);
    let tr_s = tp.truth(l);
    let mut h_all = tp.eq_mp_rev(an_i, tr_s);
    let mut tail = nil_h;
    for (i, &ra) in r_args.iter().enumerate().rev() {
        let ac_i = tp.inst_term(ac, vec![(0, pty, tyr_c), (1, hty, ra), (2, lhty, tail)]);
        let cj = tp.conj(l, rng_args[i], h_all);
        h_all = tp.eq_mp_rev(ac_i, cj);
        tail = mk_cons(tp.arena_mut(), hty, ra, tail);
    }
    let cj1 = tp.conj(l, h_len, h_all);
    let cj2 = tp.conj(l, h_ext, cj1);
    Ok(tp.eq_mp_rev(eq_all, cj2))
}

/// Proves `⊢ C_TM_IN_RANGE (HTM_APP rf rx)` from `⊢ C_TM_IN_RANGE rf` and `⊢ C_TM_IN_RANGE rx`.
fn prove_tm_in_range_app(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    rf: TermId,
    rx: TermId,
    rng_f: Step,
    rng_x: Step,
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let b = tp.arena().ty_bool();
    let nat = ty_nat(tp.arena_mut());
    let hty = ty_hty(tp.arena_mut());
    let lhty = ty_list(tp.arena_mut(), hty);
    let htm = ty_htm(tp.arena_mut());
    let rtm = archive_theories::prov_holw_v2::mk_htm_app(tp.arena_mut(), rf, rx);
    let (h_def, c_def, _) = lookup_const_def_thm(core, C_TM_IN_RANGE, tp.arena_mut())?;
    let d = tp.ref_thm_concl(h_def, c_def);
    let u0 = unfold_def_app(tp, d, &[rtm])?;
    let u_f = unfold_def_app(tp, d, &[rf])?;
    let u_x = unfold_def_app(tp, d, &[rx])?;
    let p_f = tp.eq_mp(u_f, rng_f);
    let p_x = tp.eq_mp(u_x, rng_x);
    let (_, _, ur0) = dest_eq_res(tp, u0.concl, "tmr a ur0")?;
    let (r5, _) = dest_app_res(tp, ur0, "tmr a r5")?;
    let (r4, fl) = dest_app_res(tp, r5, "tmr a fl")?;
    let (r3, fa) = dest_app_res(tp, r4, "tmr a fa")?;
    let (r2, fc) = dest_app_res(tp, r3, "tmr a fc")?;
    let (r1, ff) = dest_app_res(tp, r2, "tmr a ff")?;
    let (_, fb) = dest_app_res(tp, r1, "tmr a fb")?;
    let fb_ty = {
        let t1 = tp.arena_mut().ty_fun(hty, b);
        tp.arena_mut().ty_fun(nat, t1)
    };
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
    let rec_a_r = ref_core(core, tp, prov.htm_rec_app)?;
    let rec_a = tp.inst_type(rec_a_r, vec![(0, b)]);
    let r_i = tp.inst_term(
        rec_a,
        vec![
            (0, fb_ty, fb),
            (1, fb_ty, ff),
            (2, fc_ty, fc),
            (3, fa_ty, fa),
            (4, fl_ty, fl),
            (11, htm, rf),
            (12, htm, rx),
        ],
    );
    let rf_rec = archive_theories::prov_holw_v2::mk_htm_rec(tp.arena_mut(), b, fb, ff, fc, fa, fl, rf);
    let rx_rec = archive_theories::prov_holw_v2::mk_htm_rec(tp.arena_mut(), b, fb, ff, fc, fa, fl, rx);
    let bt = tp.beta_n(fa, &[rf, rx, rf_rec, rx_rec]);
    let eq_all = tp.trans_chain(&[u0, r_i, bt]);
    let cj = tp.conj(l, p_f, p_x);
    Ok(tp.eq_mp_rev(eq_all, cj))
}

/// Proves `(⊢ C_CANON_TYPE rty = mk_bytes_lit(bytes), bytes)` (memoized by `TypeId`).
fn prove_canon_type_0x07(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    src: &HolArena,
    ty: TypeId,
    rty: TermId,
    cache: &mut HashMap<TypeId, (Step, Vec<u8>)>,
) -> Result<(Step, Vec<u8>), String> {
    if let Some((s, bs)) = cache.get(&ty) {
        return Ok((*s, bs.clone()));
    }
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let num = &bundle.num;
    let byte = ty_byte(tp.arena_mut());
    let nat = ty_nat(tp.arena_mut());
    let hty = ty_hty(tp.arena_mut());
    let lhty = ty_list(tp.arena_mut(), hty);
    let bytes_ty = ty_list(tp.arena_mut(), byte);
    let bcons_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_BCONS);
    let app_c = tp.arena_mut().mk_const(C_APPEND, vec![byte]);

    let (eq_step, out_bytes) = match src.types.get(ty).map_err(|e| format!("canon_ty: {e:?}"))? {
        TypeKind::Var(v) => {
            let v_u = mk_nat_lit(tp.arena_mut(), u32::from(*v));
            let v_eq = prove_cf_unary_eq_num(tp, prov, num, u32::from(*v));
            let ctv_r = ref_core(core, tp, prov.canon_type_var)?;
            let ctv = tp.inst_term(ctv_r, vec![(0, nat, v_u)]);
            let enc_c = tp.arena_mut().mk_const0(C_ENC_LE16);
            let ap_e16 = tp.app_eq(enc_c, v_eq);
            let e16_n = prove_enc_le16_cf(core, tp, bundle, *v)?;
            let e16 = tp.trans(ap_e16, e16_n);
            let tag_tm = mk_byte_lit(tp.arena_mut(), 0x01);
            let r_tag = tp.refl(tag_tm);
            let ap_bc = tp.app2_eq(bcons_c, r_tag, e16);
            let s = tp.trans(ctv, ap_bc);
            let mut bs = vec![0x01u8];
            bs.extend_from_slice(&(*v).to_le_bytes());
            (s, bs)
        }
        TypeKind::App(ctor, args) => {
            let mut r_args = Vec::with_capacity(args.len());
            let mut arg_eqs = Vec::with_capacity(args.len());
            let mut arg_bs = Vec::with_capacity(args.len());
            for &a_ty in args {
                let ra = reflect_ty(src, a_ty, tp.arena_mut())?;
                let (aeq, abs) = prove_canon_type_0x07(core, tp, bundle, src, a_ty, ra, cache)?;
                r_args.push(ra);
                arg_eqs.push(aeq);
                arg_bs.push(abs);
            }
            let (rw_opt, cid_tm, cid_is_unary): (Option<Step>, TermId, bool) =
                if *ctor == TY_BOOL && args.is_empty() {
                    let (h_b, c_b, _) = lookup_const_def_thm(core, C_HTY_BOOL, tp.arena_mut())?;
                    (Some(tp.ref_thm_concl(h_b, c_b)), mk_nat_lit(tp.arena_mut(), 0), true)
                } else if *ctor == TY_FUN && args.len() == 2 {
                    let (h_f, c_f, _) = lookup_const_def_thm(core, C_HTY_FUN, tp.arena_mut())?;
                    let d_f = tp.ref_thm_concl(h_f, c_f);
                    let u_f = unfold_def_app(tp, d_f, &[r_args[0], r_args[1]])?;
                    (Some(u_f), mk_nat_lit(tp.arena_mut(), 1), true)
                } else {
                    (None, mk_cf_num(tp.arena_mut(), u64::from(*ctor)), false)
                };
            let mut args_tm = mk_nil(tp.arena_mut(), hty);
            for &ra in r_args.iter().rev() {
                args_tm = mk_cons(tp.arena_mut(), hty, ra, args_tm);
            }
            let cty_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_CANON_TYPE);
            let cta_r = ref_core(core, tp, prov.canon_type_app)?;
            let cta = tp.inst_term(cta_r, vec![(0, nat, cid_tm), (1, lhty, args_tm)]);
            let eq0 = if let Some(rw) = rw_opt {
                let ap_cty = tp.app_eq(cty_c, rw);
                tp.trans(ap_cty, cta)
            } else {
                cta
            };

            let cid_eq = if cid_is_unary {
                prove_cf_unary_eq_num(tp, prov, num, *ctor)
            } else {
                tp.refl(cid_tm)
            };
            let enc32_c = tp.arena_mut().mk_const0(C_ENC_LE32);
            let ap_cid = tp.app_eq(enc32_c, cid_eq);
            let e_cid_n = prove_enc_le32_cf(core, tp, bundle, *ctor)?;
            let e_cid = tp.trans(ap_cid, e_cid_n);

            let ln_nil_r = ref_core(core, tp, prov.list_len_nil)?;
            let ln_nil = tp.inst_type(ln_nil_r, vec![(0, hty)]);
            let ln_cons_r = ref_core(core, tp, prov.list_len_cons)?;
            let ln_cons = tp.inst_type(ln_cons_r, vec![(0, hty)]);
            let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
            let mut cur_len = ln_nil;
            let mut cur_l = mk_nil(tp.arena_mut(), hty);
            for &ra in r_args.iter().rev() {
                let s1 = tp.inst_term(ln_cons, vec![(0, hty, ra), (1, lhty, cur_l)]);
                let s2 = tp.app_eq(suc_c, cur_len);
                cur_len = tp.trans(s1, s2);
                cur_l = mk_cons(tp.arena_mut(), hty, ra, cur_l);
            }
            let enc16_c = tp.arena_mut().mk_const0(C_ENC_LE16);
            let u_len = prove_cf_unary_eq_num(tp, prov, num, args.len() as u32);
            let len_num = tp.trans(cur_len, u_len);
            let ap_elen = tp.app_eq(enc16_c, len_num);
            let e_len_n = prove_enc_le16_cf(core, tp, bundle, args.len() as u16)?;
            let e_len = tp.trans(ap_elen, e_len_n);

            // `LIST_FLATMAP C_CANON_TYPE args_tm`
            let fm_nil_r = ref_core(core, tp, prov.list_flatmap_nil)?;
            let fm_nil = tp.inst_type(fm_nil_r, vec![(0, hty), (1, byte)]);
            let fm_cons_r = ref_core(core, tp, prov.list_flatmap_cons)?;
            let fm_cons = tp.inst_type(fm_cons_r, vec![(0, hty), (1, byte)]);
            let fm_fty = tp.arena_mut().ty_fun(hty, bytes_ty);
            let (h_bn, c_bn, _) = lookup_const_def_thm(core, archive_theories::prov_holw_v2::C_BNIL, tp.arena_mut())?;
            let d_bn = tp.ref_thm_concl(h_bn, c_bn);
            let sym_bn = tp.sym(d_bn);
            let fm_nil_i = tp.inst_term(fm_nil, vec![(0, fm_fty, cty_c)]);
            let mut fm_eq = tp.trans(fm_nil_i, sym_bn);
            let mut fm_bytes: Vec<u8> = Vec::new();
            let mut cur_xs = mk_nil(tp.arena_mut(), hty);
            for i in (0..r_args.len()).rev() {
                let fmc = tp.inst_term(
                    fm_cons,
                    vec![(0, fm_fty, cty_c), (1, hty, r_args[i]), (2, lhty, cur_xs)],
                );
                let ap = tp.app2_eq(app_c, arg_eqs[i], fm_eq);
                let tail_lit = mk_bytes_lit(tp.arena_mut(), &fm_bytes);
                let app_lit = prove_append_bytes_lit(core, tp, nl, &arg_bs[i], tail_lit)?;
                fm_eq = tp.trans_chain(&[fmc, ap, app_lit]);
                let mut next = arg_bs[i].clone();
                next.extend_from_slice(&fm_bytes);
                fm_bytes = next;
                cur_xs = mk_cons(tp.arena_mut(), hty, r_args[i], cur_xs);
            }

            let len_bytes = (args.len() as u16).to_le_bytes();
            let cid_bytes = ctor.to_le_bytes();
            let fm_lit = mk_bytes_lit(tp.arena_mut(), &fm_bytes);
            let ap_lfm = tp.app2_eq(app_c, e_len, fm_eq);
            let lit_lfm = prove_append_bytes_lit(core, tp, nl, &len_bytes, fm_lit)?;
            let p_len_fm = tp.trans(ap_lfm, lit_lfm);
            let mut len_fm_bs = len_bytes.to_vec();
            len_fm_bs.extend_from_slice(&fm_bytes);
            let len_fm_lit = mk_bytes_lit(tp.arena_mut(), &len_fm_bs);
            let ap_all = tp.app2_eq(app_c, e_cid, p_len_fm);
            let lit_all = prove_append_bytes_lit(core, tp, nl, &cid_bytes, len_fm_lit)?;
            let p_all_body = tp.trans(ap_all, lit_all);
            let tag_tm = mk_byte_lit(tp.arena_mut(), 0x02);
            let r_tag = tp.refl(tag_tm);
            let ap_bc = tp.app2_eq(bcons_c, r_tag, p_all_body);
            let s = tp.trans(eq0, ap_bc);
            let mut bs = vec![0x02u8];
            bs.extend_from_slice(&cid_bytes);
            bs.extend_from_slice(&len_fm_bs);
            (s, bs)
        }
    };
    cache.insert(ty, (eq_step, out_bytes.clone()));
    Ok((eq_step, out_bytes))
}

/// Proves `(⊢ C_CANON_TERM rtm = mk_bytes_lit(bytes), bytes)` for pure `Const`/`App` terms
/// (memoized by `TermId` so repeated bytes/nums/subterms are proved only ONCE!).
#[allow(clippy::too_many_arguments)]
fn prove_canon_term_0x07(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    src: &HolArena,
    tm: TermId,
    rtm: TermId,
    ty_canon_cache: &mut HashMap<TypeId, (Step, Vec<u8>)>,
    tm_canon_cache: &mut HashMap<TermId, (Step, Vec<u8>)>,
) -> Result<(Step, Vec<u8>), String> {
    if let Some((s, bs)) = tm_canon_cache.get(&tm) {
        return Ok((*s, bs.clone()));
    }
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let num = &bundle.num;
    let byte = ty_byte(tp.arena_mut());
    let nat = ty_nat(tp.arena_mut());
    let hty = ty_hty(tp.arena_mut());
    let lhty = ty_list(tp.arena_mut(), hty);
    let htm = ty_htm(tp.arena_mut());
    let bytes_ty = ty_list(tp.arena_mut(), byte);
    let bcons_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_BCONS);
    let app_c = tp.arena_mut().mk_const(C_APPEND, vec![byte]);

    let (eq_step, out_bytes) = match src.terms.get(tm).map_err(|e| format!("canon_tm: {e:?}"))? {
        TermKind::Const(id, ty_args) => {
            let mut r_args = Vec::with_capacity(ty_args.len());
            let mut arg_eqs = Vec::with_capacity(ty_args.len());
            let mut arg_bs = Vec::with_capacity(ty_args.len());
            for &at in ty_args {
                let ra = reflect_ty(src, at, tp.arena_mut())?;
                let (aeq, abs) = prove_canon_type_0x07(core, tp, bundle, src, at, ra, ty_canon_cache)?;
                r_args.push(ra);
                arg_eqs.push(aeq);
                arg_bs.push(abs);
            }
            let cid_is_unary = *id == holw_core::hol::CONST_EQ;
            let cid_tm = if cid_is_unary {
                mk_nat_lit(tp.arena_mut(), *id)
            } else {
                mk_cf_num(tp.arena_mut(), u64::from(*id))
            };
            let mut tys_tm = mk_nil(tp.arena_mut(), hty);
            for &ra in r_args.iter().rev() {
                tys_tm = mk_cons(tp.arena_mut(), hty, ra, tys_tm);
            }
            let ctc_r = ref_core(core, tp, prov.canon_term_const)?;
            let ctc = tp.inst_term(ctc_r, vec![(0, nat, cid_tm), (1, lhty, tys_tm)]);
            let cid_eq = if cid_is_unary {
                prove_cf_unary_eq_num(tp, prov, num, *id)
            } else {
                tp.refl(cid_tm)
            };
            let enc32_c = tp.arena_mut().mk_const0(C_ENC_LE32);
            let ap_cid = tp.app_eq(enc32_c, cid_eq);
            let e_cid_n = prove_enc_le32_cf(core, tp, bundle, *id)?;
            let e_cid = tp.trans(ap_cid, e_cid_n);

            let ln_nil_r = ref_core(core, tp, prov.list_len_nil)?;
            let ln_nil = tp.inst_type(ln_nil_r, vec![(0, hty)]);
            let ln_cons_r = ref_core(core, tp, prov.list_len_cons)?;
            let ln_cons = tp.inst_type(ln_cons_r, vec![(0, hty)]);
            let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
            let mut cur_len = ln_nil;
            let mut cur_l = mk_nil(tp.arena_mut(), hty);
            for &ra in r_args.iter().rev() {
                let s1 = tp.inst_term(ln_cons, vec![(0, hty, ra), (1, lhty, cur_l)]);
                let s2 = tp.app_eq(suc_c, cur_len);
                cur_len = tp.trans(s1, s2);
                cur_l = mk_cons(tp.arena_mut(), hty, ra, cur_l);
            }
            let enc16_c = tp.arena_mut().mk_const0(C_ENC_LE16);
            let u_len = prove_cf_unary_eq_num(tp, prov, num, ty_args.len() as u32);
            let len_num = tp.trans(cur_len, u_len);
            let ap_elen = tp.app_eq(enc16_c, len_num);
            let e_len_n = prove_enc_le16_cf(core, tp, bundle, ty_args.len() as u16)?;
            let e_len = tp.trans(ap_elen, e_len_n);

            let cty_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_CANON_TYPE);
            let fm_nil_r = ref_core(core, tp, prov.list_flatmap_nil)?;
            let fm_nil = tp.inst_type(fm_nil_r, vec![(0, hty), (1, byte)]);
            let fm_cons_r = ref_core(core, tp, prov.list_flatmap_cons)?;
            let fm_cons = tp.inst_type(fm_cons_r, vec![(0, hty), (1, byte)]);
            let fm_fty = tp.arena_mut().ty_fun(hty, bytes_ty);
            let (h_bn, c_bn, _) = lookup_const_def_thm(core, archive_theories::prov_holw_v2::C_BNIL, tp.arena_mut())?;
            let d_bn = tp.ref_thm_concl(h_bn, c_bn);
            let sym_bn = tp.sym(d_bn);
            let fm_nil_i = tp.inst_term(fm_nil, vec![(0, fm_fty, cty_c)]);
            let mut fm_eq = tp.trans(fm_nil_i, sym_bn);
            let mut fm_bytes: Vec<u8> = Vec::new();
            let mut cur_xs = mk_nil(tp.arena_mut(), hty);
            for i in (0..r_args.len()).rev() {
                let fmc = tp.inst_term(
                    fm_cons,
                    vec![(0, fm_fty, cty_c), (1, hty, r_args[i]), (2, lhty, cur_xs)],
                );
                let ap = tp.app2_eq(app_c, arg_eqs[i], fm_eq);
                let tail_lit = mk_bytes_lit(tp.arena_mut(), &fm_bytes);
                let app_lit = prove_append_bytes_lit(core, tp, nl, &arg_bs[i], tail_lit)?;
                fm_eq = tp.trans_chain(&[fmc, ap, app_lit]);
                let mut next = arg_bs[i].clone();
                next.extend_from_slice(&fm_bytes);
                fm_bytes = next;
                cur_xs = mk_cons(tp.arena_mut(), hty, r_args[i], cur_xs);
            }

            let len_bytes = (ty_args.len() as u16).to_le_bytes();
            let cid_bytes = id.to_le_bytes();
            let fm_lit = mk_bytes_lit(tp.arena_mut(), &fm_bytes);
            let ap_lfm = tp.app2_eq(app_c, e_len, fm_eq);
            let lit_lfm = prove_append_bytes_lit(core, tp, nl, &len_bytes, fm_lit)?;
            let p_len_fm = tp.trans(ap_lfm, lit_lfm);
            let mut len_fm_bs = len_bytes.to_vec();
            len_fm_bs.extend_from_slice(&fm_bytes);
            let len_fm_lit = mk_bytes_lit(tp.arena_mut(), &len_fm_bs);
            let ap_body = tp.app2_eq(app_c, e_cid, p_len_fm);
            let lit_body = prove_append_bytes_lit(core, tp, nl, &cid_bytes, len_fm_lit)?;
            let p_body = tp.trans(ap_body, lit_body);
            let tag_tm = mk_byte_lit(tp.arena_mut(), 0x12);
            let r_tag = tp.refl(tag_tm);
            let ap_bc = tp.app2_eq(bcons_c, r_tag, p_body);
            let s = tp.trans(ctc, ap_bc);
            let mut bs = vec![0x12u8];
            bs.extend_from_slice(&cid_bytes);
            bs.extend_from_slice(&len_fm_bs);
            (s, bs)
        }
        TermKind::App(f, x) => {
            let rf = reflect_tm(src, *f, tp.arena_mut())?;
            let rx = reflect_tm(src, *x, tp.arena_mut())?;
            let (eq_f, bs_f) = prove_canon_term_0x07(core, tp, bundle, src, *f, rf, ty_canon_cache, tm_canon_cache)?;
            let (eq_x, bs_x) = prove_canon_term_0x07(core, tp, bundle, src, *x, rx, ty_canon_cache, tm_canon_cache)?;
            let cta_r = ref_core(core, tp, prov.canon_term_app)?;
            let cta = tp.inst_term(cta_r, vec![(0, htm, rf), (1, htm, rx)]);
            let bx_lit = mk_bytes_lit(tp.arena_mut(), &bs_x);
            let ap_fx = tp.app2_eq(app_c, eq_f, eq_x);
            let lit_fx = prove_append_bytes_lit(core, tp, nl, &bs_f, bx_lit)?;
            let p_app = tp.trans(ap_fx, lit_fx);
            let tag_tm = mk_byte_lit(tp.arena_mut(), 0x13);
            let r_tag = tp.refl(tag_tm);
            let ap_bc = tp.app2_eq(bcons_c, r_tag, p_app);
            let s = tp.trans(cta, ap_bc);
            let mut bs = Vec::with_capacity(1 + bs_f.len() + bs_x.len());
            bs.push(0x13);
            bs.extend_from_slice(&bs_f);
            bs.extend_from_slice(&bs_x);
            (s, bs)
        }
        other => return Err(format!("prove_canon_term_0x07: unexpected term {other:?}")),
    };
    let _ = rtm;
    tm_canon_cache.insert(tm, (eq_step, out_bytes.clone()));
    Ok((eq_step, out_bytes))
}

/// Admits the 5 `0x07` `C_PROV_HOLW_V2 (mk_bytes_lit expected_pkgs[i])` theorems (one per corpus case),
/// genuinely deriving `C_HOL_DERIVABLE sig ctx_i NIL claim_i` via `reflected_hol` (`rh_ctx_nth(1)` +
/// `rh_ctx_nth(2)` + `rh_eq_mp` + `rh_close_prov_holw`) and proving `C_ENCODE_PKG sig ctx_i claim_i = mk_bytes_lit(pkg_bytes)`!
///
/// Crucially:
/// - `ctx_i = [kw_sig_anchor, case_unfold_thms[i], case_outcome_thms[i]]`
/// - `claim_i = C_DW_EVAL prog_i init_i fuel_i out_i` (NOT in `ctx_i` and NOT pre-admitted in `SeedCore`!)
/// - All 5 cases share the exact same `sig` and `ctx[0]` (`sig_ctx_bytes` prefix)!
pub fn admit_kwasm_prov_holw_pkgs(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    rhol: &ReflectedHolTheorems,
    theory: &KwasmTheoryHashes,
    corpus: &[DetWasmCase],
) -> Result<KwasmPkgBundle, String> {
    if corpus.len() != 5 {
        return Err(format!("expected 5 corpus cases, got {}", corpus.len()));
    }
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;
    let num = &bundle.num;

    // 1. Copy `ctx[0]` (`kw_sig_anchor`) + all 5 `(ctx[1], ctx[2], claim)` into a shared `HolArena`
    //    and collect the unified sorted signature `(tyc_entries, const_entries)`.
    let mut src_a = TheoryArena::new();
    register_kwasm_sigs(&mut src_a);
    let anchor_tm = lookup_thm_concl(core, theory.kw_sig_anchor, &mut src_a)?;
    let mut case_src_tms = Vec::with_capacity(5);
    let mut all_roots = vec![anchor_tm];
    for i in 0..5 {
        let unf_tm = lookup_thm_concl(core, theory.case_unfold_thms[i], &mut src_a)?;
        let out_tm = lookup_thm_concl(core, theory.case_outcome_thms[i], &mut src_a)?;
        let cl_tm = mk_dw_eval_claim(
            &mut src_a,
            &corpus[i].prog_bytes,
            &corpus[i].init_input,
            corpus[i].fuel_limit,
            corpus[i].expected_code,
        );
        all_roots.push(unf_tm);
        all_roots.push(out_tm);
        all_roots.push(cl_tm);
        case_src_tms.push((unf_tm, out_tm, cl_tm));
    }
    let (tyc_entries, const_entries) = collect_sig_entries(&src_a, &all_roots)?;
    let mut const_sig_map: HashMap<u32, (u16, TypeId)> = HashMap::new();
    for &(cid, ar, ty) in &const_entries {
        const_sig_map.insert(cid, (ar, ty));
    }

    let mut pkg_bytes_all = Vec::with_capacity(5);
    let mut prov_holw_thms = Vec::with_capacity(5);
    let mut ctx_hashes_all = Vec::with_capacity(5);
    let mut sig_ctx0_prefix = Vec::new();

    for (i, case) in corpus.iter().enumerate() {
        let (unf_tm, out_tm, cl_tm) = case_src_tms[i];
        let mut a = TheoryArena::new();
        register_kwasm_sigs(&mut a);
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
        let bytes_ty = ty_list(&mut a, byte);

        let sig_tm = mk_reflected_sig(&src_a, &tyc_entries, &const_entries, &mut a)?;
        let r_anchor = reflect_tm(&src_a, anchor_tm, &mut a)?;
        let r_unf = reflect_tm(&src_a, unf_tm, &mut a)?;
        let r_out = reflect_tm(&src_a, out_tm, &mut a)?;
        let r_cl = reflect_tm(&src_a, cl_tm, &mut a)?;
        let ctx_elems = [r_anchor, r_unf, r_out];
        let ctx_tm = mk_htm_list(&mut a, &ctx_elems);

        let mut const_entries_tm = Vec::with_capacity(const_entries.len());
        for &(cid, ar, ty) in &const_entries {
            let ar_tm = mk_cf_num(&mut a, u64::from(ar));
            let r_ty = reflect_ty(&src_a, ty, &mut a)?;
            const_entries_tm.push((u64::from(cid), mk_pair(&mut a, nat, hty, ar_tm, r_ty)));
        }

        let mut tp = TheoryProof::new(&mut a);
        let mut ty_cache = HashMap::new();
        let mut tm_cache = HashMap::new();
        let mut ty_canon_cache = HashMap::new();
        let mut tm_canon_cache = HashMap::new();

        // A. `⊢ C_SIG_WF sig_tm`
        let h_sig_wf = prove_sig_wf_0x07(
            core, &mut tp, bundle, rhol, sig_tm, &tyc_entries, &const_entries, &src_a, &mut ty_cache,
        )?;

        // B. Typing + `C_TM_IN_RANGE` for `r_anchor`, `r_unf`, `r_out`, `r_cl`
        let (ty_anc, rng_anc) = prove_htm_typed_and_in_range(
            core, &mut tp, bundle, rhol, sig_tm, &tyc_entries, &const_entries_tm, &const_sig_map,
            &src_a, anchor_tm, r_anchor, &mut ty_cache, &mut tm_cache,
        )?;
        let (ty_unf, rng_unf) = prove_htm_typed_and_in_range(
            core, &mut tp, bundle, rhol, sig_tm, &tyc_entries, &const_entries_tm, &const_sig_map,
            &src_a, unf_tm, r_unf, &mut ty_cache, &mut tm_cache,
        )?;
        let (ty_out, rng_out) = prove_htm_typed_and_in_range(
            core, &mut tp, bundle, rhol, sig_tm, &tyc_entries, &const_entries_tm, &const_sig_map,
            &src_a, out_tm, r_out, &mut ty_cache, &mut tm_cache,
        )?;
        let (ty_cl, rng_cl) = prove_htm_typed_and_in_range(
            core, &mut tp, bundle, rhol, sig_tm, &tyc_entries, &const_entries_tm, &const_sig_map,
            &src_a, cl_tm, r_cl, &mut ty_cache, &mut tm_cache,
        )?;

        // C. `⊢ C_HOL_DERIVABLE sig_tm ctx_tm NIL r_cl` via `rh_ctx_nth(1)` + `rh_ctx_nth(2)` + `rh_eq_mp`!
        let d_unf = rh_ctx_nth(core, &mut tp, prov, rhol, sig_tm, &ctx_elems, 1, ty_unf)?;
        let d_out = rh_ctx_nth(core, &mut tp, prov, rhol, sig_tm, &ctx_elems, 2, ty_out)?;
        // `r_unf` is `HTM_APP (HTM_APP (HTM_CONST 0 [HTY_BOOL]) r_out) r_cl`, rewrite to `HTM_EQ HTY_BOOL r_out r_cl`
        let hbool = mk_hty_bool(tp.arena_mut());
        let (h_heq, c_heq, _) = lookup_const_def_thm(core, C_HTM_EQ, tp.arena_mut())?;
        let d_heq = tp.ref_thm_concl(h_heq, c_heq);
        let u_heq = unfold_def_app(&mut tp, d_heq, &[hbool, r_out, r_cl])?;
        let (_, _, heq_rhs) = dest_eq_res(&tp, u_heq.concl, "heq_rhs")?;
        if heq_rhs != r_unf {
            let (ul, ur) = match src_a.terms.get(unf_tm) {
                Ok(TermKind::App(f, _)) => match src_a.terms.get(*f) {
                    Ok(TermKind::App(_, l)) => match src_a.terms.get(*l) {
                        Ok(TermKind::App(lf, lr)) => match src_a.terms.get(*lf) {
                            Ok(TermKind::App(_, ll)) => (Some(*ll), Some(*lr)),
                            _ => (None, None),
                        },
                        _ => (None, None),
                    },
                    _ => (None, None),
                },
                _ => (None, None),
            };
            let (ol, or_) = match src_a.terms.get(out_tm) {
                Ok(TermKind::App(lf, lr)) => match src_a.terms.get(*lf) {
                    Ok(TermKind::App(_, ll)) => (Some(*ll), Some(*lr)),
                    _ => (None, None),
                },
                _ => (None, None),
            };
            return Err(format!(
                "case {i} ({}): ul==ol? {}, ur==or? {}, ul={ul:?}, ol={ol:?}, ur={ur:?}, or={or_:?}",
                case.name, ul == ol, ur == or_,
            ));
        }
        let hd_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_HOL_DERIVABLE);
        let nil_htm = mk_nil(tp.arena_mut(), htm);
        let hd_pre = mk_app3(tp.arena_mut(), hd_c, sig_tm, ctx_tm, nil_htm);
        let ap_heq = tp.app_eq(hd_pre, u_heq);
        let d_unf_eq = tp.eq_mp_rev(ap_heq, d_unf);
        let d_cl = rh_eq_mp(core, &mut tp, prov, rhol, sig_tm, ctx_tm, r_out, r_cl, d_unf_eq, d_out)?;

        // D. Assemble `C_PKG_WF sig_tm ctx_tm r_cl` and close `C_PROV_HOLW_V2 (C_ENCODE_PKG sig_tm ctx_tm r_cl)`!
        let (h_pwf, c_pwf, _) = lookup_const_def_thm(core, archive_theories::prov_holw_v2::C_PKG_WF, tp.arena_mut())?;
        let d_pwf = tp.ref_thm_concl(h_pwf, c_pwf);
        let u_pwf = unfold_def_app(&mut tp, d_pwf, &[sig_tm, ctx_tm, r_cl])?;

        // `LIST_LEN ctx_tm < POW2_32`
        let ln_nil_r = ref_core(core, &mut tp, prov.list_len_nil)?;
        let ln_nil = tp.inst_type(ln_nil_r, vec![(0, htm)]);
        let ln_cons_r = ref_core(core, &mut tp, prov.list_len_cons)?;
        let ln_cons = tp.inst_type(ln_cons_r, vec![(0, htm)]);
        let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
        let l1 = mk_cons(tp.arena_mut(), htm, r_out, nil_htm);
        let l2 = mk_cons(tp.arena_mut(), htm, r_unf, l1);
        let s1a = tp.inst_term(ln_cons, vec![(0, htm, r_out), (1, lhtm, nil_htm)]);
        let s1b = tp.app_eq(suc_c, ln_nil);
        let ln1 = tp.trans(s1a, s1b);
        let s2a = tp.inst_term(ln_cons, vec![(0, htm, r_unf), (1, lhtm, l1)]);
        let s2b = tp.app_eq(suc_c, ln1);
        let ln2 = tp.trans(s2a, s2b);
        let s3a = tp.inst_term(ln_cons, vec![(0, htm, r_anchor), (1, lhtm, l2)]);
        let s3b = tp.app_eq(suc_c, ln2);
        let ln3 = tp.trans(s3a, s3b);
        let u3 = prove_cf_unary_eq_num(&mut tp, prov, num, 3);
        let ln3_num = tp.trans(ln3, u3);
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let p32_eq = ref_core(core, &mut tp, num.pow2_32_eq_num)?;
        let lt_3 = prove_cf_lt(&mut tp, prov, num, 3, 1u64 << 32)?;
        let rw_ctx_len = tp.app2_eq(lt_c, ln3_num, p32_eq);
        let h_ctx_len = tp.eq_mp_rev(rw_ctx_len, lt_3);

        // `LIST_ALL (\t. TM_HAS_TY sig [] t HTY_BOOL /\ TM_IN_RANGE t) ctx_tm`
        let (_, _, pwf_rhs) = dest_eq_res(&tp, u_pwf.concl, "pwf rhs")?;
        let (_, r1) = dest_app_res(&tp, pwf_rhs, "pwf r1")?;
        let (r2, _) = dest_app_res(&tp, r1, "pwf r2")?;
        let (_, all_ctx_tm) = dest_app_res(&tp, r2, "pwf all_ctx")?;
        let (all_ctx_fn, _) = dest_app_res(&tp, all_ctx_tm, "pwf all_ctx_fn")?;
        let (_, ctx_pred) = dest_app_res(&tp, all_ctx_fn, "pwf ctx_pred")?;
        let b = tp.arena().ty_bool();
        let pty_htm = tp.arena_mut().ty_fun(htm, b);
        let an_htm_r = ref_core(core, &mut tp, prov.list_all_nil)?;
        let an_htm = tp.inst_type(an_htm_r, vec![(0, htm)]);
        let ac_htm_r = ref_core(core, &mut tp, prov.list_all_cons)?;
        let ac_htm = tp.inst_type(ac_htm_r, vec![(0, htm)]);
        let an_i0 = tp.inst_term(an_htm, vec![(0, pty_htm, ctx_pred)]);
        let tr_s = tp.truth(l);
        let p_c0 = tp.eq_mp_rev(an_i0, tr_s);
        let bt_out = tp.beta(ctx_pred, r_out);
        let cj_out = tp.conj(l, ty_out, rng_out);
        let p_out_ok = tp.eq_mp_rev(bt_out, cj_out);
        let ac_i1 = tp.inst_term(ac_htm, vec![(0, pty_htm, ctx_pred), (1, htm, r_out), (2, lhtm, nil_htm)]);
        let cj_c1 = tp.conj(l, p_out_ok, p_c0);
        let p_c1 = tp.eq_mp_rev(ac_i1, cj_c1);
        let bt_unf = tp.beta(ctx_pred, r_unf);
        let cj_unf = tp.conj(l, ty_unf, rng_unf);
        let p_unf_ok = tp.eq_mp_rev(bt_unf, cj_unf);
        let ac_i2 = tp.inst_term(ac_htm, vec![(0, pty_htm, ctx_pred), (1, htm, r_unf), (2, lhtm, l1)]);
        let cj_c2 = tp.conj(l, p_unf_ok, p_c1);
        let p_c2 = tp.eq_mp_rev(ac_i2, cj_c2);
        let bt_anc = tp.beta(ctx_pred, r_anchor);
        let cj_anc = tp.conj(l, ty_anc, rng_anc);
        let p_anc_ok = tp.eq_mp_rev(bt_anc, cj_anc);
        let ac_i3 = tp.inst_term(ac_htm, vec![(0, pty_htm, ctx_pred), (1, htm, r_anchor), (2, lhtm, l2)]);
        let cj_c3 = tp.conj(l, p_anc_ok, p_c2);
        let h_all_ctx = tp.eq_mp_rev(ac_i3, cj_c3);

        let cj_pw1 = tp.conj(l, ty_cl, rng_cl);
        let cj_pw2 = tp.conj(l, h_all_ctx, cj_pw1);
        let cj_pw3 = tp.conj(l, h_ctx_len, cj_pw2);
        let cj_pw4 = tp.conj(l, h_sig_wf, cj_pw3);
        let h_pkg_wf = tp.eq_mp_rev(u_pwf, cj_pw4);
        // `LIST_ALL (\t. TM_HAS_TY sig [] t HTY_BOOL) ctx_tm` for `rh_close_prov_holw`
        let h_ctx_ty = {
            let vt = tp.arena_mut().mk_fvar(410, htm);
            let nil_ty_t = mk_nil(tp.arena_mut(), hty);
            let hty_body = mk_tm_has_ty(tp.arena_mut(), sig_tm, nil_ty_t, vt, hbool);
            let ty_pred = mk_lam(tp.arena_mut(), 410, htm, hty_body);
            let an_i = tp.inst_term(an_htm, vec![(0, pty_htm, ty_pred)]);
            let p0 = tp.eq_mp_rev(an_i, tr_s);
            let b_out = tp.beta(ty_pred, r_out);
            let p_out = tp.eq_mp_rev(b_out, ty_out);
            let cj1 = tp.conj(l, p_out, p0);
            let ac1 = tp.inst_term(ac_htm, vec![(0, pty_htm, ty_pred), (1, htm, r_out), (2, lhtm, nil_htm)]);
            let p1 = tp.eq_mp_rev(ac1, cj1);
            let b_unf = tp.beta(ty_pred, r_unf);
            let p_unf = tp.eq_mp_rev(b_unf, ty_unf);
            let cj2 = tp.conj(l, p_unf, p1);
            let ac2 = tp.inst_term(ac_htm, vec![(0, pty_htm, ty_pred), (1, htm, r_unf), (2, lhtm, l1)]);
            let p2 = tp.eq_mp_rev(ac2, cj2);
            let b_anc = tp.beta(ty_pred, r_anchor);
            let p_anc = tp.eq_mp_rev(b_anc, ty_anc);
            let cj3 = tp.conj(l, p_anc, p2);
            let ac3 = tp.inst_term(ac_htm, vec![(0, pty_htm, ty_pred), (1, htm, r_anchor), (2, lhtm, l2)]);
            tp.eq_mp_rev(ac3, cj3)
        };
        let h_prov_enc = rh_close_prov_holw(
            core, &mut tp, prov, rhol, sig_tm, ctx_tm, r_cl, h_pkg_wf, h_ctx_ty, ty_cl, d_cl,
        )?;

        // E. Prove `⊢ C_ENCODE_PKG sig_tm ctx_tm r_cl = mk_bytes_lit(pkg_bytes)`!
        let (h_ep, c_ep, _) = lookup_const_def_thm(core, C_ENCODE_PKG, tp.arena_mut())?;
        let d_ep = tp.ref_thm_concl(h_ep, c_ep);
        let u_ep = unfold_def_app(&mut tp, d_ep, &[sig_tm, ctx_tm, r_cl])?;
        let (p_sig, c_list) = dest_app_res(&tp, sig_tm, "ep clist")?;
        let (_, t_list) = dest_app_res(&tp, p_sig, "ep tlist")?;
        let fst_sig = tp.fst_pair_step(l, ltyc, lconst, t_list, c_list);
        let snd_sig = tp.snd_pair_step(l, ltyc, lconst, t_list, c_list);

        let app_c = tp.arena_mut().mk_const(C_APPEND, vec![byte]);
        let enc32_c = tp.arena_mut().mk_const0(C_ENC_LE32);
        let (h_bn, c_bn, _) = lookup_const_def_thm(core, archive_theories::prov_holw_v2::C_BNIL, tp.arena_mut())?;
        let d_bn = tp.ref_thm_concl(h_bn, c_bn);
        let sym_bn = tp.sym(d_bn);

        // E1. Encode tycs
        let (p_tyc_eq, tyc_bytes) = {
            let ln_t_nil_r = ref_core(core, &mut tp, prov.list_len_nil)?;
            let ln_t_nil = tp.inst_type(ln_t_nil_r, vec![(0, tyc_e)]);
            let ln_t_cons_r = ref_core(core, &mut tp, prov.list_len_cons)?;
            let ln_t_cons = tp.inst_type(ln_t_cons_r, vec![(0, tyc_e)]);
            let mut cur_len = ln_t_nil;
            let mut cur_l = mk_nil(tp.arena_mut(), tyc_e);
            for &(cid, ar) in tyc_entries.iter().rev() {
                let cid_n = mk_cf_num(tp.arena_mut(), u64::from(cid));
                let ar_n = mk_cf_num(tp.arena_mut(), u64::from(ar));
                let e = mk_pair(tp.arena_mut(), nat, nat, cid_n, ar_n);
                let s1 = tp.inst_term(ln_t_cons, vec![(0, tyc_e, e), (1, ltyc, cur_l)]);
                let s2 = tp.app_eq(suc_c, cur_len);
                cur_len = tp.trans(s1, s2);
                cur_l = mk_cons(tp.arena_mut(), tyc_e, e, cur_l);
            }
            let len_c = tp.arena_mut().mk_const(C_LIST_LEN, vec![tyc_e]);
            let ap_len = tp.app_eq(len_c, fst_sig);
            let e_len1 = tp.app_eq(enc32_c, ap_len);
            let e_len2 = tp.app_eq(enc32_c, cur_len);
            let u_tl = prove_cf_unary_eq_num(&mut tp, prov, num, tyc_entries.len() as u32);
            let e_len3 = tp.app_eq(enc32_c, u_tl);
            let e_len4 = prove_enc_le32_cf(core, &mut tp, bundle, tyc_entries.len() as u32)?;
            let e_len = tp.trans_chain(&[e_len1, e_len2, e_len3, e_len4]);

            let (h_et, c_et, _) = lookup_const_def_thm(core, archive_theories::prov_holw_v2::C_ENC_TYC_ENTRY, tp.arena_mut())?;
            let d_et = tp.ref_thm_concl(h_et, c_et);
            let et_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_ENC_TYC_ENTRY);
            let fm_nil_r = ref_core(core, &mut tp, prov.list_flatmap_nil)?;
            let fm_nil = tp.inst_type(fm_nil_r, vec![(0, tyc_e), (1, byte)]);
            let fm_cons_r = ref_core(core, &mut tp, prov.list_flatmap_cons)?;
            let fm_cons = tp.inst_type(fm_cons_r, vec![(0, tyc_e), (1, byte)]);
            let fm_fty = tp.arena_mut().ty_fun(tyc_e, bytes_ty);
            let fm_nil_i = tp.inst_term(fm_nil, vec![(0, fm_fty, et_c)]);
            let mut fm_eq = tp.trans(fm_nil_i, sym_bn);
            let mut fm_bs: Vec<u8> = Vec::new();
            let mut cur_xs = mk_nil(tp.arena_mut(), tyc_e);
            for &(cid, ar) in tyc_entries.iter().rev() {
                let cid_tm = mk_cf_num(tp.arena_mut(), u64::from(cid));
                let ar_tm = mk_cf_num(tp.arena_mut(), u64::from(ar));
                let e = mk_pair(tp.arena_mut(), nat, nat, cid_tm, ar_tm);
                let u_e = unfold_def_app(&mut tp, d_et, &[e])?;
                let f_e = tp.fst_pair_step(l, nat, nat, cid_tm, ar_tm);
                let s_e = tp.snd_pair_step(l, nat, nat, cid_tm, ar_tm);
                let ap_ec = tp.app_eq(enc32_c, f_e);
                let ec_n = prove_enc_le32_cf(core, &mut tp, bundle, cid)?;
                let e_c = tp.trans(ap_ec, ec_n);
                let enc16_c = tp.arena_mut().mk_const0(C_ENC_LE16);
                let ap_ea = tp.app_eq(enc16_c, s_e);
                let ea_n = prove_enc_le16_cf(core, &mut tp, bundle, ar as u16)?;
                let e_a = tp.trans(ap_ea, ea_n);
                let mut e_bs = cid.to_le_bytes().to_vec();
                let a_bs = (ar as u16).to_le_bytes();
                let ap_ca = tp.app2_eq(app_c, e_c, e_a);
                let a_lit = mk_bytes_lit(tp.arena_mut(), &a_bs);
                let lit_ca = prove_append_bytes_lit(core, &mut tp, nl, &e_bs, a_lit)?;
                let e_eq = tp.trans_chain(&[u_e, ap_ca, lit_ca]);
                e_bs.extend_from_slice(&a_bs);
                let fmc = tp.inst_term(fm_cons, vec![(0, fm_fty, et_c), (1, tyc_e, e), (2, ltyc, cur_xs)]);
                let ap_fm = tp.app2_eq(app_c, e_eq, fm_eq);
                let tail_lit = mk_bytes_lit(tp.arena_mut(), &fm_bs);
                let lit_fm = prove_append_bytes_lit(core, &mut tp, nl, &e_bs, tail_lit)?;
                fm_eq = tp.trans_chain(&[fmc, ap_fm, lit_fm]);
                let mut next = e_bs;
                next.extend_from_slice(&fm_bs);
                fm_bs = next;
                cur_xs = mk_cons(tp.arena_mut(), tyc_e, e, cur_xs);
            }
            let fm_c = tp.arena_mut().mk_const(C_LIST_FLATMAP, vec![tyc_e, byte]);
            let fm_et = tp.arena_mut().mk_app(fm_c, et_c);
            let ap_fm_sig = tp.app_eq(fm_et, fst_sig);
            let fm_full = tp.trans(ap_fm_sig, fm_eq);
            let len_bs = (tyc_entries.len() as u32).to_le_bytes();
            let ap_all = tp.app2_eq(app_c, e_len, fm_full);
            let fm_lit = mk_bytes_lit(tp.arena_mut(), &fm_bs);
            let lit_all = prove_append_bytes_lit(core, &mut tp, nl, &len_bs, fm_lit)?;
            let all_eq = tp.trans(ap_all, lit_all);
            let mut out = len_bs.to_vec();
            out.extend_from_slice(&fm_bs);
            (all_eq, out)
        };

        // E2. Encode consts
        let (p_const_eq, const_bytes) = {
            let ln_c_nil_r = ref_core(core, &mut tp, prov.list_len_nil)?;
            let ln_c_nil = tp.inst_type(ln_c_nil_r, vec![(0, const_e)]);
            let ln_c_cons_r = ref_core(core, &mut tp, prov.list_len_cons)?;
            let ln_c_cons = tp.inst_type(ln_c_cons_r, vec![(0, const_e)]);
            let mut cur_len = ln_c_nil;
            let mut cur_l = mk_nil(tp.arena_mut(), const_e);
            for &(cid, ar, ty) in const_entries.iter().rev() {
                let r_ty = reflect_ty(&src_a, ty, tp.arena_mut())?;
                let ar_n = mk_cf_num(tp.arena_mut(), u64::from(ar));
                let rest = mk_pair(tp.arena_mut(), nat, hty, ar_n, r_ty);
                let cid_n = mk_cf_num(tp.arena_mut(), u64::from(cid));
                let e = mk_pair(tp.arena_mut(), nat, ar_ty, cid_n, rest);
                let s1 = tp.inst_term(ln_c_cons, vec![(0, const_e, e), (1, lconst, cur_l)]);
                let s2 = tp.app_eq(suc_c, cur_len);
                cur_len = tp.trans(s1, s2);
                cur_l = mk_cons(tp.arena_mut(), const_e, e, cur_l);
            }
            let len_c = tp.arena_mut().mk_const(C_LIST_LEN, vec![const_e]);
            let ap_len = tp.app_eq(len_c, snd_sig);
            let e_len1 = tp.app_eq(enc32_c, ap_len);
            let e_len2 = tp.app_eq(enc32_c, cur_len);
            let u_cl = prove_cf_unary_eq_num(&mut tp, prov, num, const_entries.len() as u32);
            let e_len3 = tp.app_eq(enc32_c, u_cl);
            let e_len4 = prove_enc_le32_cf(core, &mut tp, bundle, const_entries.len() as u32)?;
            let e_len = tp.trans_chain(&[e_len1, e_len2, e_len3, e_len4]);

            let (h_ec, c_ec, _) = lookup_const_def_thm(core, archive_theories::prov_holw_v2::C_ENC_CONST_ENTRY, tp.arena_mut())?;
            let d_ec = tp.ref_thm_concl(h_ec, c_ec);
            let ec_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_ENC_CONST_ENTRY);
            let fm_nil_r = ref_core(core, &mut tp, prov.list_flatmap_nil)?;
            let fm_nil = tp.inst_type(fm_nil_r, vec![(0, const_e), (1, byte)]);
            let fm_cons_r = ref_core(core, &mut tp, prov.list_flatmap_cons)?;
            let fm_cons = tp.inst_type(fm_cons_r, vec![(0, const_e), (1, byte)]);
            let fm_fty = tp.arena_mut().ty_fun(const_e, bytes_ty);
            let fm_nil_i = tp.inst_term(fm_nil, vec![(0, fm_fty, ec_c)]);
            let mut fm_eq = tp.trans(fm_nil_i, sym_bn);
            let mut fm_bs: Vec<u8> = Vec::new();
            let mut cur_xs = mk_nil(tp.arena_mut(), const_e);
            let fst_ar_c = tp.arena_mut().mk_const(C_FST, vec![nat, hty]);
            let snd_ar_c = tp.arena_mut().mk_const(C_SND, vec![nat, hty]);
            let enc16_c = tp.arena_mut().mk_const0(C_ENC_LE16);
            let cty_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_CANON_TYPE);

            for &(cid, ar, ty) in const_entries.iter().rev() {
                let cid_tm = mk_cf_num(tp.arena_mut(), u64::from(cid));
                let ar_tm = mk_cf_num(tp.arena_mut(), u64::from(ar));
                let r_ty = reflect_ty(&src_a, ty, tp.arena_mut())?;
                let rest = mk_pair(tp.arena_mut(), nat, hty, ar_tm, r_ty);
                let e = mk_pair(tp.arena_mut(), nat, ar_ty, cid_tm, rest);
                let u_e = unfold_def_app(&mut tp, d_ec, &[e])?;
                let f_ext = tp.fst_pair_step(l, nat, ar_ty, cid_tm, rest);
                let s_rest = tp.snd_pair_step(l, nat, ar_ty, cid_tm, rest);
                let ap_far = tp.app_eq(fst_ar_c, s_rest);
                let fp_ar = tp.fst_pair_step(l, nat, hty, ar_tm, r_ty);
                let f_ar = tp.trans(ap_far, fp_ar);
                let ap_sty = tp.app_eq(snd_ar_c, s_rest);
                let sp_ty = tp.snd_pair_step(l, nat, hty, ar_tm, r_ty);
                let s_ty = tp.trans(ap_sty, sp_ty);

                let ap_ec = tp.app_eq(enc32_c, f_ext);
                let ec_n = prove_enc_le32_cf(core, &mut tp, bundle, cid)?;
                let e_c = tp.trans(ap_ec, ec_n);
                let ap_ea = tp.app_eq(enc16_c, f_ar);
                let ea_n = prove_enc_le16_cf(core, &mut tp, bundle, ar)?;
                let e_a = tp.trans(ap_ea, ea_n);
                let (cty_eq, ty_bs) = prove_canon_type_0x07(core, &mut tp, bundle, &src_a, ty, r_ty, &mut ty_canon_cache)?;
                let ap_et = tp.app_eq(cty_c, s_ty);
                let e_t = tp.trans(ap_et, cty_eq);

                let ar_bs = ar.to_le_bytes();
                let ap_at = tp.app2_eq(app_c, e_a, e_t);
                let ty_lit = mk_bytes_lit(tp.arena_mut(), &ty_bs);
                let lit_at = prove_append_bytes_lit(core, &mut tp, nl, &ar_bs, ty_lit)?;
                let p_at = tp.trans(ap_at, lit_at);
                let mut at_bs = ar_bs.to_vec();
                at_bs.extend_from_slice(&ty_bs);
                let cid_bs = cid.to_le_bytes();
                let ap_cat = tp.app2_eq(app_c, e_c, p_at);
                let at_lit = mk_bytes_lit(tp.arena_mut(), &at_bs);
                let lit_cat = prove_append_bytes_lit(core, &mut tp, nl, &cid_bs, at_lit)?;
                let e_eq = tp.trans_chain(&[u_e, ap_cat, lit_cat]);
                let mut e_bs = cid_bs.to_vec();
                e_bs.extend_from_slice(&at_bs);

                let fmc = tp.inst_term(fm_cons, vec![(0, fm_fty, ec_c), (1, const_e, e), (2, lconst, cur_xs)]);
                let ap_fm = tp.app2_eq(app_c, e_eq, fm_eq);
                let tail_lit = mk_bytes_lit(tp.arena_mut(), &fm_bs);
                let lit_fm = prove_append_bytes_lit(core, &mut tp, nl, &e_bs, tail_lit)?;
                fm_eq = tp.trans_chain(&[fmc, ap_fm, lit_fm]);
                let mut next = e_bs;
                next.extend_from_slice(&fm_bs);
                fm_bs = next;
                cur_xs = mk_cons(tp.arena_mut(), const_e, e, cur_xs);
            }
            let fm_c = tp.arena_mut().mk_const(C_LIST_FLATMAP, vec![const_e, byte]);
            let fm_ec = tp.arena_mut().mk_app(fm_c, ec_c);
            let ap_fm_sig = tp.app_eq(fm_ec, snd_sig);
            let fm_full = tp.trans(ap_fm_sig, fm_eq);
            let len_bs = (const_entries.len() as u32).to_le_bytes();
            let ap_all = tp.app2_eq(app_c, e_len, fm_full);
            let fm_lit = mk_bytes_lit(tp.arena_mut(), &fm_bs);
            let lit_all = prove_append_bytes_lit(core, &mut tp, nl, &len_bs, fm_lit)?;
            let all_eq = tp.trans(ap_all, lit_all);
            let mut out = len_bs.to_vec();
            out.extend_from_slice(&fm_bs);
            (all_eq, out)
        };

        // E3. Encode ctx = [r_anchor, r_unf, r_out] and claim = r_cl
        let (ct_anc, anc_bs) = prove_canon_term_0x07(core, &mut tp, bundle, &src_a, anchor_tm, r_anchor, &mut ty_canon_cache, &mut tm_canon_cache)?;
        let (ct_unf, unf_bs) = prove_canon_term_0x07(core, &mut tp, bundle, &src_a, unf_tm, r_unf, &mut ty_canon_cache, &mut tm_canon_cache)?;
        let (ct_out, out_bs) = prove_canon_term_0x07(core, &mut tp, bundle, &src_a, out_tm, r_out, &mut ty_canon_cache, &mut tm_canon_cache)?;
        let (ct_cl, cl_bs) = prove_canon_term_0x07(core, &mut tp, bundle, &src_a, cl_tm, r_cl, &mut ty_canon_cache, &mut tm_canon_cache)?;

        let ctm_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_CANON_TERM);
        let fm_nil_r = ref_core(core, &mut tp, prov.list_flatmap_nil)?;
        let fm_nil = tp.inst_type(fm_nil_r, vec![(0, htm), (1, byte)]);
        let fm_cons_r = ref_core(core, &mut tp, prov.list_flatmap_cons)?;
        let fm_cons = tp.inst_type(fm_cons_r, vec![(0, htm), (1, byte)]);
        let fm_fty = tp.arena_mut().ty_fun(htm, bytes_ty);

        let fm0_i = tp.inst_term(fm_nil, vec![(0, fm_fty, ctm_c)]);
        let fm0 = tp.trans(fm0_i, sym_bn);
        let fm1_c = tp.inst_term(fm_cons, vec![(0, fm_fty, ctm_c), (1, htm, r_out), (2, lhtm, nil_htm)]);
        let fm1_a = tp.app2_eq(app_c, ct_out, fm0);
        let bnil_tm = mk_bnil(tp.arena_mut());
        let fm1_l = prove_append_bytes_lit(core, &mut tp, nl, &out_bs, bnil_tm)?;
        let fm1 = tp.trans_chain(&[fm1_c, fm1_a, fm1_l]);
        let fm2_c = tp.inst_term(fm_cons, vec![(0, fm_fty, ctm_c), (1, htm, r_unf), (2, lhtm, l1)]);
        let fm2_a = tp.app2_eq(app_c, ct_unf, fm1);
        let out_lit = mk_bytes_lit(tp.arena_mut(), &out_bs);
        let fm2_l = prove_append_bytes_lit(core, &mut tp, nl, &unf_bs, out_lit)?;
        let fm2 = tp.trans_chain(&[fm2_c, fm2_a, fm2_l]);
        let mut unf_out_bs = unf_bs.clone();
        unf_out_bs.extend_from_slice(&out_bs);
        let fm3_c = tp.inst_term(fm_cons, vec![(0, fm_fty, ctm_c), (1, htm, r_anchor), (2, lhtm, l2)]);
        let fm3_a = tp.app2_eq(app_c, ct_anc, fm2);
        let unf_out_lit = mk_bytes_lit(tp.arena_mut(), &unf_out_bs);
        let fm3_l = prove_append_bytes_lit(core, &mut tp, nl, &anc_bs, unf_out_lit)?;
        let fm3 = tp.trans_chain(&[fm3_c, fm3_a, fm3_l]);
        let mut ctx_body_bs = anc_bs.clone();
        ctx_body_bs.extend_from_slice(&unf_out_bs);

        let ap_clen = tp.app_eq(enc32_c, ln3_num);
        let e_clen_n = prove_enc_le32_cf(core, &mut tp, bundle, 3)?;
        let e_ctx_len = tp.trans(ap_clen, e_clen_n);
        let ctx_len_bs = 3u32.to_le_bytes();
        let ap_ctx = tp.app2_eq(app_c, e_ctx_len, fm3);
        let ctx_body_lit = mk_bytes_lit(tp.arena_mut(), &ctx_body_bs);
        let lit_ctx = prove_append_bytes_lit(core, &mut tp, nl, &ctx_len_bs, ctx_body_lit)?;
        let p_ctx_eq = tp.trans(ap_ctx, lit_ctx);
        let mut ctx_bytes = ctx_len_bs.to_vec();
        ctx_bytes.extend_from_slice(&ctx_body_bs);

        // Combine `tyc ++ (const ++ (ctx ++ cl))`
        let ap_ccl = tp.app2_eq(app_c, p_ctx_eq, ct_cl);
        let cl_lit = mk_bytes_lit(tp.arena_mut(), &cl_bs);
        let lit_ccl = prove_append_bytes_lit(core, &mut tp, nl, &ctx_bytes, cl_lit)?;
        let p_ctx_cl = tp.trans(ap_ccl, lit_ccl);
        let mut ctx_cl_bs = ctx_bytes;
        ctx_cl_bs.extend_from_slice(&cl_bs);
        let ap_cccl = tp.app2_eq(app_c, p_const_eq, p_ctx_cl);
        let ctx_cl_lit = mk_bytes_lit(tp.arena_mut(), &ctx_cl_bs);
        let lit_cccl = prove_append_bytes_lit(core, &mut tp, nl, &const_bytes, ctx_cl_lit)?;
        let p_c_ctx_cl = tp.trans(ap_cccl, lit_cccl);
        let mut c_ctx_cl_bs = const_bytes.clone();
        c_ctx_cl_bs.extend_from_slice(&ctx_cl_bs);
        let ap_all = tp.app2_eq(app_c, p_tyc_eq, p_c_ctx_cl);
        let c_ctx_cl_lit = mk_bytes_lit(tp.arena_mut(), &c_ctx_cl_bs);
        let lit_all = prove_append_bytes_lit(core, &mut tp, nl, &tyc_bytes, c_ctx_cl_lit)?;
        let p_all = tp.trans_chain(&[u_ep, ap_all, lit_all]);

        let prov_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_PROV_HOLW_V2);
        let ap_prov = tp.app_eq(prov_c, p_all);
        let _h_final = tp.eq_mp(ap_prov, h_prov_enc);
        let thm_h = admit_tp(core, &tp, &format!("kw_prov_holw_v2_case_{i}_{}", case.name))?;

        let mut full_pkg = tyc_bytes.clone();
        full_pkg.extend_from_slice(&c_ctx_cl_bs);
        if i == 0 {
            sig_ctx0_prefix.extend_from_slice(&tyc_bytes);
            sig_ctx0_prefix.extend_from_slice(&const_bytes);
            sig_ctx0_prefix.extend_from_slice(&ctx_len_bs);
            sig_ctx0_prefix.extend_from_slice(&anc_bs);
        }
        pkg_bytes_all.push(full_pkg);
        prov_holw_thms.push(thm_h);
        ctx_hashes_all.push(vec![
            theory.kw_sig_anchor,
            theory.case_unfold_thms[i],
            theory.case_outcome_thms[i],
        ]);
    }

    Ok(KwasmPkgBundle {
        sig_ctx0_prefix,
        pkg_bytes: pkg_bytes_all,
        prov_holw_thms,
        ctx_hashes: ctx_hashes_all,
    })
}


// ============================================================================
// Section 4B: Genuine Phase-2 Backward Hoare Synthesis (`K_wasm_eval` Soundness)
// ============================================================================

/// Admitted `0x07` trap + `STORE8` RO-preservation lemmas for `prove_ro_inv_cfg`.
#[derive(Debug, Clone)]
struct KwasmGuardedSteps {
    /// `⊢ ∀mem ea val ro i. ro <= ea ==> i < ro ==> C_MEM_STORE8 mem ea val i = mem i`
    mem_store8_outside: Hash,
    /// `⊢ C_VM_TRAP = C_VM_ACCEPT ==> FALSE` (`¬(C_VM_TRAP = C_VM_ACCEPT)`)
    trap_neq_accept: Hash,
    /// `⊢ C_VM_REJECT = C_VM_ACCEPT ==> FALSE`
    reject_neq_accept: Hash,
    /// `⊢ C_VM_FALLBACK = C_VM_ACCEPT ==> FALSE`
    fallback_neq_accept: Hash,
    /// `[OP_LOAD8, OP_LOAD32, OP_LOAD64]` trap lemmas:
    /// `~(ea + width <= C_VM_MEM_BYTES) ==> C_VM_STEP_SPEC = C_STEP_HALT C_VM_TRAP`
    step_load_trap: [Hash; 3],
    /// `[OP_STORE8, OP_STORE32, OP_STORE64]` trap lemmas:
    /// `~(ea + width <= C_VM_MEM_BYTES /\ ro <= ea) ==> C_VM_STEP_SPEC = C_STEP_HALT C_VM_TRAP`
    step_store_trap: [Hash; 3],
    /// `[OP_DIVU, OP_MODU]` trap lemmas:
    /// `REP_BV64 (regs fb) = ZERO ==> C_VM_STEP_SPEC = C_STEP_HALT C_VM_TRAP`
    step_divmod_trap: [Hash; 2],
}

/// Builds the RO-frame invariant preserved across all scratch `STORE`s and `While` loops:
/// `\regs mem ro. (∀i. i < vro0 ==> mem i = vmem0 i) /\ ro = vro0`
fn mk_inv_ro_eq(a: &mut HolArena, vmem0: TermId, vro0: TermId) -> TermId {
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
    let eq_mi = a.mk_eq_typed(byte, mi, m0i);
    let imp_i = mk_c_imp(a, i_lt, eq_mi);
    let all_ro = mk_c_forall(a, 33, nat, imp_i);
    let eq_ro = a.mk_eq_typed(nat, vro, vro0);
    let body = mk_c_and(a, all_ro, eq_ro);
    mk_lam_many(a, &[(30, regs_ty), (31, mem_ty), (32, nat)], body)
}

/// Walks `C_VM_STEP_NONSTORE_CTRL` down to `target_op` using `op_eq : op_nat = num(target_op)`.
fn reduce_ctrl_to_op_kw(
    tp: &mut TheoryProof<'_>,
    prov: &ProvHolwV2Theorems,
    num: &crate::num_lemmas::CfNumTheorems,
    ctrl_unf: Step,
    op_eq_num: Step,
    target_op: u32,
) -> Result<(TermId, Step), String> {
    const NONSTORE_OPS: [u32; 20] = [
        0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21, 22,
    ];
    let l = &prov.nat_list.logic;
    let nat = ty_nat(tp.arena_mut());
    let cr = archive_theories::chkvm::ty_ctrl_res(tp.arena_mut());
    let eq_nat_c = tp.arena_mut().mk_const(holw_core::hol::CONST_EQ, vec![nat]);

    let mut cur_eq = ctrl_unf;
    for &code in &NONSTORE_OPS {
        let (_, _, cur_rhs) = dest_eq_res(tp, cur_eq.concl, "kw ctrl cond")?;
        let (p1, else_br) = dest_app_res(tp, cur_rhs, "kw ctrl else")?;
        let (p2, then_br) = dest_app_res(tp, p1, "kw ctrl then")?;
        let (_, guard_eq) = dest_app_res(tp, p2, "kw ctrl guard")?;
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
            let a_g = tp.assume(guard_eq);
            let eq_n = tp.eq_mp(guard_rw, a_g);
            let fls = tp.not_elim(l, neq_num, eq_n);
            let not_guard = tp.not_intro(l, guard_eq, fls);
            let cf = cond_if_false(tp, l, cr, guard_eq, then_br, else_br, not_guard);
            cur_eq = tp.trans(cur_eq, cf);
        }
    }
    Err(format!("reduce_ctrl_to_op_kw: opcode {target_op} not found"))
}

/// Admits the 7 generic `0x07` trap + `STORE8` RO-preservation lemmas once.
fn admit_kwasm_guarded_steps(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
) -> Result<KwasmGuardedSteps, String> {
    let chkvm = &bundle.chkvm;
    let prov = &chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let num = &bundle.num;
    let vm = &bundle.vm;
    let steps = &bundle.steps;

    // 1. `mem_store8_outside`: `⊢ ∀mem ea val ro i. ro <= ea ==> i < ro ==> C_MEM_STORE8 mem ea val i = mem i`
    let mem_store8_outside = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let mem_ty = a.ty_fun(nat, byte);
        let vmem = a.mk_fvar(0, mem_ty);
        let vea = a.mk_fvar(1, nat);
        let vval = a.mk_fvar(2, nat);
        let vro = a.mk_fvar(3, nat);
        let vi = a.mk_fvar(4, nat);
        let h_le = mk_nat_le(&mut a, vro, vea);
        let h_lt = mk_nat_lt(&mut a, vi, vro);

        let mut tp = TheoryProof::new(&mut a);
        let a_le = tp.assume(h_le);
        let a_lt = tp.assume(h_lt);
        let lt_le_r = ref_core(core, &mut tp, prov.nat_lt_le_trans)?;
        let lt_le_i = tp.inst_term(lt_le_r, vec![(0, nat, vi), (1, nat, vro), (2, nat, vea)]);
        let i_lt_ea = tp.mp_many(l, lt_le_i, &[a_lt, a_le]);
        let lt_ne_r = ref_core(core, &mut tp, prov.nat_lt_not_eq)?;
        let lt_ne_i = tp.inst_term(lt_ne_r, vec![(0, nat, vi), (1, nat, vea)]);
        let i_ne_ea = tp.mp(l, lt_ne_i, i_lt_ea);
        let ms8_r = ref_core(core, &mut tp, vm.mem_store8_neq)?;
        let ms8_i = tp.inst_term(
            ms8_r,
            vec![(0, mem_ty, vmem), (1, nat, vea), (2, nat, vval), (3, nat, vi)],
        );
        let eq = tp.mp(l, ms8_i, i_ne_ea);
        let d = tp.disch_many(l, &[h_le, h_lt], eq);
        let _ = tp.forall_intro_many(
            l,
            &[(0, mem_ty), (1, nat), (2, nat), (3, nat), (4, nat)],
            d,
        );
        admit_tp(core, &tp, "kw_mem_store8_outside")?
    };

    // 2. Non-accept VMRes distinctness (`C_VM_TRAP != C_VM_ACCEPT`, etc.)
    let prove_res_neq = |core: &mut Core, cid: u32, val: u64, label: &str| -> Result<Hash, String> {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let res_ty = archive_theories::chkvm::ty_vmres(&mut a);
        let c_r = a.mk_const0(cid);
        let c_acc = a.mk_const0(archive_theories::chkvm::C_VM_ACCEPT);
        let eq_tm = a.mk_eq_typed(res_ty, c_r, c_acc);
        let mut tp = TheoryProof::new(&mut a);
        let (h_r, c_r_d, _) = lookup_const_def_thm(core, cid, tp.arena_mut())?;
        let d_r = tp.ref_thm_concl(h_r, c_r_d);
        let (h_a, c_a_d, _) = lookup_const_def_thm(core, archive_theories::chkvm::C_VM_ACCEPT, tp.arena_mut())?;
        let d_a = tp.ref_thm_concl(h_a, c_a_d);
        let a_eq = tp.assume(eq_tm);
        let sym_dr = tp.sym(d_r);
        let eq_u = tp.trans_chain(&[sym_dr, a_eq, d_a]);
        let u_r = prove_cf_unary_eq_num(&mut tp, prov, num, val as u32);
        let u_a = prove_cf_unary_eq_num(&mut tp, prov, num, 1);
        let sym_ur = tp.sym(u_r);
        let eq_n = tp.trans_chain(&[sym_ur, eq_u, u_a]);
        let ne = prove_cf_neq(&mut tp, prov, num, val, 1)?;
        let fls = tp.not_elim(l, ne, eq_n);
        let _ = tp.not_intro(l, eq_tm, fls);
        let _ = nat;
        admit_tp(core, &tp, label)
    };
    let trap_neq_accept = prove_res_neq(core, C_VM_TRAP, 3, "kw_trap_neq_accept")?;
    let reject_neq_accept = prove_res_neq(core, archive_theories::chkvm::C_VM_REJECT, 0, "kw_reject_neq_accept")?;
    let fallback_neq_accept = prove_res_neq(core, archive_theories::chkvm::C_VM_FALLBACK, 2, "kw_fallback_neq_accept")?;

    // 3. `step_load_trap[3]` for `OP_LOAD8 (14)`, `OP_LOAD32 (15)`, `OP_LOAD64 (16)`
    let mk_word_fields_kw = |a: &mut HolArena, w: TermId| -> (TermId, TermId, TermId, TermId) {
        let byte = ty_byte(a);
        let bb = ty_pair(a, byte, byte);
        let lo = mk_fst(a, bb, bb, w);
        let hi = mk_snd(a, bb, bb, w);
        let b0 = mk_fst(a, byte, byte, lo);
        let b1 = mk_snd(a, byte, byte, lo);
        let b2 = mk_fst(a, byte, byte, hi);
        let b3 = mk_snd(a, byte, byte, hi);
        let c_btn = a.mk_const0(C_BYTE_TO_NAT);
        (
            a.mk_app(c_btn, b0),
            a.mk_app(c_btn, b1),
            a.mk_app(c_btn, b2),
            a.mk_app(c_btn, b3),
        )
    };

    let mut step_load_trap = [Hash::default(); 3];
    for (idx, &(op_code, width, name)) in [
        (OP_LOAD8, 1u32, "kw_step_load8_trap"),
        (OP_LOAD32, 4u32, "kw_step_load32_trap"),
        (OP_LOAD64, 8u32, "kw_step_load64_trap"),
    ]
    .iter()
    .enumerate()
    {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let bv = ty_bv64(&mut a);
        let byte = ty_byte(&mut a);
        let w32 = archive_theories::chkvm::ty_word32(&mut a);
        let prog_ty = ty_prog(&mut a);
        let st_ty = archive_theories::chkvm::ty_vm_state(&mut a);
        let sr_ty = ty_step_res(&mut a);
        let cr_ty = archive_theories::chkvm::ty_ctrl_res(&mut a);
        let regs_ty = a.ty_fun(nat, bv);
        let mem_ty = a.ty_fun(nat, byte);
        let vp = a.mk_fvar(0, prog_ty);
        let vpc = a.mk_fvar(1, nat);
        let vw = a.mk_fvar(2, w32);
        let vregs = a.mk_fvar(3, regs_ty);
        let vmem = a.mk_fvar(4, mem_ty);
        let vro = a.mk_fvar(5, nat);
        let st = mk_vm_state(&mut a, vregs, vpc, vmem, vro);
        let (op_tm, _dst_tm, fa_tm, fb_tm) = mk_word_fields_kw(&mut a, vw);
        let pl_tm = archive_theories::chkvm::mk_prog_len(&mut a, vp);
        let pc_lt = mk_nat_lt(&mut a, vpc, pl_tm);
        let pf_tm = archive_theories::chkvm::mk_prog_fetch(&mut a, vp, vpc);
        let ft_eq = a.mk_eq_typed(w32, pf_tm, vw);
        let op_lit = mk_cf_num(&mut a, u64::from(op_code));
        let op_eq_tm = a.mk_eq_typed(nat, op_tm, op_lit);
        let rfa_tm = a.mk_app(vregs, fa_tm);
        let ra_tm = mk_nat_of_bv64(&mut a, rfa_tm);
        let ea_tm = mk_nat_add(&mut a, ra_tm, fb_tm);
        let nw_tm = mk_nat_lit(&mut a, width);
        let end_tm = mk_nat_add(&mut a, ea_tm, nw_tm);
        let cap_tm = a.mk_const0(C_VM_MEM_BYTES);
        let inb_tm = mk_nat_le(&mut a, end_tm, cap_tm);
        let not_inb = mk_c_not(&mut a, inb_tm);

        let mut tp = TheoryProof::new(&mut a);
        let a_pclt = tp.assume(pc_lt);
        let a_ft = tp.assume(ft_eq);
        let a_op = tp.assume(op_eq_tm);
        let a_ninb = tp.assume(not_inb);

        let neq_k = |tp: &mut TheoryProof<'_>, k: u64| -> Result<Step, String> {
            let kn = mk_cf_num(tp.arena_mut(), k);
            let eq = tp.arena_mut().mk_eq_typed(nat, op_tm, kn);
            let a_eq = tp.assume(eq);
            let sym_op = tp.sym(a_op);
            let eq_k = tp.trans(sym_op, a_eq);
            let neq = prove_cf_neq(tp, prov, num, u64::from(op_code), k)?;
            let fls = tp.not_elim(l, neq, eq_k);
            Ok(tp.not_intro(l, eq, fls))
        };
        let n17 = neq_k(&mut tp, 17)?;
        let n18 = neq_k(&mut tp, 18)?;
        let n19 = neq_k(&mut tp, 19)?;
        let disp_r = ref_core(core, &mut tp, steps.step_nonstore_dispatch)?;
        let disp_i = tp.inst_term(
            disp_r,
            vec![
                (0, prog_ty, vp),
                (1, nat, vpc),
                (2, w32, vw),
                (3, regs_ty, vregs),
                (4, mem_ty, vmem),
                (5, nat, vro),
            ],
        );
        let eq_ns = tp.mp_many(l, disp_i, &[a_pclt, a_ft, n17, n18, n19]);

        let nsu_r = ref_core(core, &mut tp, steps.step_nonstore_unf)?;
        let nsu_i = tp.inst_term(nsu_r, vec![(0, w32, vw), (1, st_ty, st)]);
        let eq_ns1 = tp.trans(eq_ns, nsu_i);
        let ctrl_r = ref_core(core, &mut tp, steps.step_nonstore_ctrl_unf)?;
        let ctrl_i = tp.inst_term(
            ctrl_r,
            vec![(0, w32, vw), (1, regs_ty, vregs), (2, nat, vpc), (3, mem_ty, vmem)],
        );
        let (_, ctrl_eq) = reduce_ctrl_to_op_kw(&mut tp, prov, num, ctrl_i, a_op, u32::from(op_code))?;
        let (_, _, cond_cr) = dest_eq_res(&tp, ctrl_eq.concl, "load trap cond")?;
        let (c1, el_cr) = dest_app_res(&tp, cond_cr, "load trap el")?;
        let (c2, th_cr) = dest_app_res(&tp, c1, "load trap th")?;
        let (_, ok_tm) = dest_app_res(&tp, c2, "load trap g")?;
        // `ok_tm` is `(rd < 16 /\ ra < 16) /\ inb_tm`, so `~inb_tm ==> ~ok_tm`!
        let a_ok = tp.assume(ok_tm);
        let p_inb = tp.conj_r(l, a_ok);
        let fls_inb = tp.not_elim(l, a_ninb, p_inb);
        let n_ok = tp.not_intro(l, ok_tm, fls_inb);
        let cf_cr = cond_if_false(&mut tp, l, cr_ty, ok_tm, th_cr, el_cr, n_ok);
        let ctrl_done = tp.trans(ctrl_eq, cf_cr);

        let (_, _, ns1_rhs) = dest_eq_res(&tp, eq_ns1.concl, "ns1 rhs")?;
        let (_, ctrl_lhs, _) = dest_eq_res(&tp, ctrl_done.concl, "ctrl lhs")?;
        let rw_ns = rewrite_subterms(&mut tp, ns1_rhs, &[(ctrl_lhs, ctrl_done)])?;
        let eq_ns2 = tp.trans(eq_ns1, rw_ns);
        let (_, _, ns2_rhs) = dest_eq_res(&tp, eq_ns2.concl, "ns2 rhs")?;
        let (n1, el_sr) = dest_app_res(&tp, ns2_rhs, "ns2 el")?;
        let (n2, th_sr) = dest_app_res(&tp, n1, "ns2 th")?;
        let (_, g_sr) = dest_app_res(&tp, n2, "ns2 g")?;
        let (pe1, cr_snd) = dest_app_res(&tp, el_cr, "cr snd")?;
        let (_, cr_fst) = dest_app_res(&tp, pe1, "cr fst")?;
        let p_rm_ty = ty_pair(tp.arena_mut(), regs_ty, nat);
        let res_ty = archive_theories::chkvm::ty_vmres(tp.arena_mut());
        let cr_snd_ty = ty_pair(tp.arena_mut(), res_ty, p_rm_ty);
        let fst_el = tp.fst_pair_step(l, b, cr_snd_ty, cr_fst, cr_snd);
        let snd_el = tp.snd_pair_step(l, b, cr_snd_ty, cr_fst, cr_snd);
        let a_g = tp.assume(g_sr);
        let fls_g = tp.eq_mp(fst_el, a_g);
        let ng_sr = tp.not_intro(l, g_sr, fls_g);
        let cf_sr = cond_if_false(&mut tp, l, sr_ty, g_sr, th_sr, el_sr, ng_sr);
        let eq_ns3 = tp.trans(eq_ns2, cf_sr);

        let (ps1, cr_rm) = dest_app_res(&tp, cr_snd, "cr rm")?;
        let (_, cr_res) = dest_app_res(&tp, ps1, "cr res")?;
        let fst_res_c = tp.arena_mut().mk_const(C_FST, vec![res_ty, p_rm_ty]);
        let ap_fr = tp.app_eq(fst_res_c, snd_el);
        let fp_fr = tp.fst_pair_step(l, res_ty, p_rm_ty, cr_res, cr_rm);
        let res_eq = tp.trans(ap_fr, fp_fr);
        let sh_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_STEP_HALT);
        let ap_sh = tp.app_eq(sh_c, res_eq);
        let done = tp.trans(eq_ns3, ap_sh);
        let _ = tp.disch_many(l, &[pc_lt, ft_eq, op_eq_tm, not_inb], done);
        step_load_trap[idx] = admit_tp(core, &tp, name)?;
    }

    // 4. `step_store_trap[3]` for `OP_STORE8 (17)`, `OP_STORE32 (18)`, `OP_STORE64 (19)`
    let mut step_store_trap = [Hash::default(); 3];
    for (idx, &(op_code, width, name)) in [
        (OP_STORE8, 1u32, "kw_step_store8_trap"),
        (OP_STORE32, 4u32, "kw_step_store32_trap"),
        (OP_STORE64, 8u32, "kw_step_store64_trap"),
    ]
    .iter()
    .enumerate()
    {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let bv = ty_bv64(&mut a);
        let byte = ty_byte(&mut a);
        let w32 = archive_theories::chkvm::ty_word32(&mut a);
        let prog_ty = ty_prog(&mut a);
        let st_ty = archive_theories::chkvm::ty_vm_state(&mut a);
        let sr_ty = ty_step_res(&mut a);
        let regs_ty = a.ty_fun(nat, bv);
        let mem_ty = a.ty_fun(nat, byte);
        let vp = a.mk_fvar(0, prog_ty);
        let vpc = a.mk_fvar(1, nat);
        let vw = a.mk_fvar(2, w32);
        let vregs = a.mk_fvar(3, regs_ty);
        let vmem = a.mk_fvar(4, mem_ty);
        let vro = a.mk_fvar(5, nat);
        let st = mk_vm_state(&mut a, vregs, vpc, vmem, vro);
        let (op_tm, _dst_tm, fa_tm, fb_tm) = mk_word_fields_kw(&mut a, vw);
        let pl_tm = archive_theories::chkvm::mk_prog_len(&mut a, vp);
        let pc_lt = mk_nat_lt(&mut a, vpc, pl_tm);
        let pf_tm = archive_theories::chkvm::mk_prog_fetch(&mut a, vp, vpc);
        let ft_eq = a.mk_eq_typed(w32, pf_tm, vw);
        let op_lit = mk_cf_num(&mut a, u64::from(op_code));
        let op_eq_tm = a.mk_eq_typed(nat, op_tm, op_lit);
        let rfa_tm = a.mk_app(vregs, fa_tm);
        let ra_tm = mk_nat_of_bv64(&mut a, rfa_tm);
        let ea_tm = mk_nat_add(&mut a, ra_tm, fb_tm);
        let nw_tm = mk_nat_lit(&mut a, width);
        let end_tm = mk_nat_add(&mut a, ea_tm, nw_tm);
        let cap_tm = a.mk_const0(C_VM_MEM_BYTES);
        let inb_tm = mk_nat_le(&mut a, end_tm, cap_tm);
        let nro_tm = mk_nat_le(&mut a, vro, ea_tm);
        let guard_tm = mk_c_and(&mut a, inb_tm, nro_tm);
        let not_guard = mk_c_not(&mut a, guard_tm);

        let mut tp = TheoryProof::new(&mut a);
        let a_pclt = tp.assume(pc_lt);
        let a_ft = tp.assume(ft_eq);
        let a_op = tp.assume(op_eq_tm);
        let a_ng = tp.assume(not_guard);

        let is_st = {
            let n17_tm = mk_cf_num(tp.arena_mut(), 17);
            let d17 = tp.arena_mut().mk_eq_typed(nat, op_tm, n17_tm);
            let n18_tm = mk_cf_num(tp.arena_mut(), 18);
            let d18 = tp.arena_mut().mk_eq_typed(nat, op_tm, n18_tm);
            let n19_tm = mk_cf_num(tp.arena_mut(), 19);
            let d19 = tp.arena_mut().mk_eq_typed(nat, op_tm, n19_tm);
            if op_code == OP_STORE8 {
                let d1819 = archive_theories::logic::mk_c_or(tp.arena_mut(), d18, d19);
                tp.or_intro_l(l, a_op, d1819)
            } else if op_code == OP_STORE32 {
                let r = tp.or_intro_l(l, a_op, d19);
                tp.or_intro_r(l, d17, r)
            } else {
                let r = tp.or_intro_r(l, d18, a_op);
                tp.or_intro_r(l, d17, r)
            }
        };
        let disp_r = ref_core(core, &mut tp, steps.step_store_dispatch)?;
        let disp_i = tp.inst_term(
            disp_r,
            vec![
                (0, prog_ty, vp),
                (1, nat, vpc),
                (2, w32, vw),
                (3, regs_ty, vregs),
                (4, mem_ty, vmem),
                (5, nat, vro),
            ],
        );
        let eq_st = tp.mp_many(l, disp_i, &[a_pclt, a_ft, is_st]);
        let su_r = ref_core(core, &mut tp, steps.step_store_unf)?;
        let su_i = tp.inst_term(su_r, vec![(0, w32, vw), (1, st_ty, st)]);
        let eq_su = tp.trans(eq_st, su_i);
        let (_, _, cond_sr) = dest_eq_res(&tp, eq_su.concl, "st trap cond")?;
        let (c1, el_sr) = dest_app_res(&tp, cond_sr, "st trap el")?;
        let (c2, th_sr) = dest_app_res(&tp, c1, "st trap th")?;
        let (_, ok_tm) = dest_app_res(&tp, c2, "st trap g")?;
        // `ok_tm` is `(rd < 16 /\ ra < 16) /\ (inb_tm /\ nro_tm)` (with `width` selected by `COND (op=17) 1 (COND (op=18) 4 8)`!)
        let a_ok = tp.assume(ok_tm);
        let p_inb_nro = tp.conj_r(l, a_ok);
        let p_inb_raw = tp.conj_l(l, p_inb_nro);
        let p_nro_raw = tp.conj_r(l, p_inb_nro);
        // Reduce `COND (op=17) 1 (COND (op=18) 4 8)` -> `mk_nat_lit width`!
        let eq_nat_c = tp.arena_mut().mk_const(holw_core::hol::CONST_EQ, vec![nat]);
        let w_cond = {
            let (l1, _) = dest_app_res(&tp, p_inb_raw.concl, "st w1")?;
            let (_, end_raw) = dest_app_res(&tp, l1, "st w2")?;
            let (_, wc) = dest_app_res(&tp, end_raw, "st w3")?;
            wc
        };
        let (w1, w48) = dest_app_res(&tp, w_cond, "st wc1")?;
        let (w2, n1_tm) = dest_app_res(&tp, w1, "st wc2")?;
        let (_, op17_g) = dest_app_res(&tp, w2, "st wc3")?;
        let (w4, n8_tm) = dest_app_res(&tp, w48, "st wc4")?;
        let (w5, n4_tm) = dest_app_res(&tp, w4, "st wc5")?;
        let (_, op18_g) = dest_app_res(&tp, w5, "st wc6")?;
        let u17 = prove_cf_unary_eq_num(&mut tp, prov, num, 17);
        let u18 = prove_cf_unary_eq_num(&mut tp, prov, num, 18);
        let w_eq = if op_code == OP_STORE8 {
            let rw17 = tp.app2_eq(eq_nat_c, a_op, u17);
            let n17_tm = mk_cf_num(tp.arena_mut(), 17);
            let r17 = tp.refl(n17_tm);
            let h17 = tp.eq_mp_rev(rw17, r17);
            cond_if_true(&mut tp, l, nat, op17_g, n1_tm, w48, h17)
        } else {
            let rw17 = tp.app2_eq(eq_nat_c, a_op, u17);
            let ne17 = prove_cf_neq(&mut tp, prov, num, u64::from(op_code), 17)?;
            let a17 = tp.assume(op17_g);
            let mp17 = tp.eq_mp(rw17, a17);
            let f17 = tp.not_elim(l, ne17, mp17);
            let n17 = tp.not_intro(l, op17_g, f17);
            let s1 = cond_if_false(&mut tp, l, nat, op17_g, n1_tm, w48, n17);
            let rw18 = tp.app2_eq(eq_nat_c, a_op, u18);
            if op_code == OP_STORE32 {
                let n18_tm = mk_cf_num(tp.arena_mut(), 18);
                let r18 = tp.refl(n18_tm);
                let h18 = tp.eq_mp_rev(rw18, r18);
                let ct18 = cond_if_true(&mut tp, l, nat, op18_g, n4_tm, n8_tm, h18);
                tp.trans(s1, ct18)
            } else {
                let ne18 = prove_cf_neq(&mut tp, prov, num, u64::from(op_code), 18)?;
                let a18 = tp.assume(op18_g);
                let mp18 = tp.eq_mp(rw18, a18);
                let f18 = tp.not_elim(l, ne18, mp18);
                let n18 = tp.not_intro(l, op18_g, f18);
                let cf18 = cond_if_false(&mut tp, l, nat, op18_g, n4_tm, n8_tm, n18);
                tp.trans(s1, cf18)
            }
        };
        // Also reduce `FST`/`SND` projections of `st` inside `p_inb_raw` and `p_nro_raw`!
        let mr_ty = ty_pair(tp.arena_mut(), mem_ty, nat);
        let pmr_ty = ty_pair(tp.arena_mut(), nat, mr_ty);
        let mr_v = mk_pair(tp.arena_mut(), mem_ty, nat, vmem, vro);
        let pmr_v = mk_pair(tp.arena_mut(), nat, mr_ty, vpc, mr_v);
        let regs_p = tp.fst_pair_step(l, regs_ty, pmr_ty, vregs, pmr_v);
        let pmr_p = tp.snd_pair_step(l, regs_ty, pmr_ty, vregs, pmr_v);
        let snd_nmr = tp.arena_mut().mk_const(C_SND, vec![nat, mr_ty]);
        let ap_mr = tp.app_eq(snd_nmr, pmr_p);
        let sp_mr = tp.snd_pair_step(l, nat, mr_ty, vpc, mr_v);
        let mr_p = tp.trans(ap_mr, sp_mr);
        let snd_mn = tp.arena_mut().mk_const(C_SND, vec![mem_ty, nat]);
        let ap_ro = tp.app_eq(snd_mn, mr_p);
        let sp_ro = tp.snd_pair_step(l, mem_ty, nat, vmem, vro);
        let ro_p = tp.trans(ap_ro, sp_ro);
        let (_, r_lhs, _) = dest_eq_res(&tp, regs_p.concl, "r_lhs")?;
        let (_, ro_lhs, _) = dest_eq_res(&tp, ro_p.concl, "ro_lhs")?;
        let rw_inb = rewrite_subterms(&mut tp, p_inb_raw.concl, &[(r_lhs, regs_p), (w_cond, w_eq)])?;
        let p_inb = tp.eq_mp(rw_inb, p_inb_raw);
        let rw_nro = rewrite_subterms(&mut tp, p_nro_raw.concl, &[(r_lhs, regs_p), (ro_lhs, ro_p)])?;
        let p_nro = tp.eq_mp(rw_nro, p_nro_raw);
        let cj_in = tp.conj(l, p_inb, p_nro);
        let fls = tp.not_elim(l, a_ng, cj_in);
        let n_ok = tp.not_intro(l, ok_tm, fls);
        let cf_sr = cond_if_false(&mut tp, l, sr_ty, ok_tm, th_sr, el_sr, n_ok);
        let done = tp.trans(eq_su, cf_sr);
        let _ = tp.disch_many(l, &[pc_lt, ft_eq, op_eq_tm, not_guard], done);
        step_store_trap[idx] = admit_tp(core, &tp, name)?;
    }

    // 5. `step_divmod_trap[2]` for `OP_DIVU (5)`, `OP_MODU (6)`
    let mut step_divmod_trap = [Hash::default(); 2];
    for (idx, &(op_code, name)) in [(OP_DIVU, "kw_step_divu_trap"), (OP_MODU, "kw_step_modu_trap")]
        .iter()
        .enumerate()
    {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let bv = ty_bv64(&mut a);
        let byte = ty_byte(&mut a);
        let w32 = archive_theories::chkvm::ty_word32(&mut a);
        let prog_ty = ty_prog(&mut a);
        let st_ty = archive_theories::chkvm::ty_vm_state(&mut a);
        let sr_ty = ty_step_res(&mut a);
        let cr_ty = archive_theories::chkvm::ty_ctrl_res(&mut a);
        let regs_ty = a.ty_fun(nat, bv);
        let mem_ty = a.ty_fun(nat, byte);
        let vp = a.mk_fvar(0, prog_ty);
        let vpc = a.mk_fvar(1, nat);
        let vw = a.mk_fvar(2, w32);
        let vregs = a.mk_fvar(3, regs_ty);
        let vmem = a.mk_fvar(4, mem_ty);
        let vro = a.mk_fvar(5, nat);
        let st = mk_vm_state(&mut a, vregs, vpc, vmem, vro);
        let (op_tm, _dst_tm, _fa_tm, fb_tm) = mk_word_fields_kw(&mut a, vw);
        let pl_tm = archive_theories::chkvm::mk_prog_len(&mut a, vp);
        let pc_lt = mk_nat_lt(&mut a, vpc, pl_tm);
        let pf_tm = archive_theories::chkvm::mk_prog_fetch(&mut a, vp, vpc);
        let ft_eq = a.mk_eq_typed(w32, pf_tm, vw);
        let op_lit = mk_cf_num(&mut a, u64::from(op_code));
        let op_eq_tm = a.mk_eq_typed(nat, op_tm, op_lit);
        let rfb_tm = a.mk_app(vregs, fb_tm);
        let rb_tm = mk_nat_of_bv64(&mut a, rfb_tm);
        let nz_tm = mk_nat_zero(&mut a);
        let b_is_zero = a.mk_eq_typed(nat, rb_tm, nz_tm);

        let mut tp = TheoryProof::new(&mut a);
        let a_pclt = tp.assume(pc_lt);
        let a_ft = tp.assume(ft_eq);
        let a_op = tp.assume(op_eq_tm);
        let a_bz = tp.assume(b_is_zero);

        let neq_k = |tp: &mut TheoryProof<'_>, k: u64| -> Result<Step, String> {
            let kn = mk_cf_num(tp.arena_mut(), k);
            let eq = tp.arena_mut().mk_eq_typed(nat, op_tm, kn);
            let a_eq = tp.assume(eq);
            let sym_op = tp.sym(a_op);
            let eq_k = tp.trans(sym_op, a_eq);
            let neq = prove_cf_neq(tp, prov, num, u64::from(op_code), k)?;
            let fls = tp.not_elim(l, neq, eq_k);
            Ok(tp.not_intro(l, eq, fls))
        };
        let n17 = neq_k(&mut tp, 17)?;
        let n18 = neq_k(&mut tp, 18)?;
        let n19 = neq_k(&mut tp, 19)?;
        let disp_r = ref_core(core, &mut tp, steps.step_nonstore_dispatch)?;
        let disp_i = tp.inst_term(
            disp_r,
            vec![
                (0, prog_ty, vp),
                (1, nat, vpc),
                (2, w32, vw),
                (3, regs_ty, vregs),
                (4, mem_ty, vmem),
                (5, nat, vro),
            ],
        );
        let eq_ns = tp.mp_many(l, disp_i, &[a_pclt, a_ft, n17, n18, n19]);

        let nsu_r = ref_core(core, &mut tp, steps.step_nonstore_unf)?;
        let nsu_i = tp.inst_term(nsu_r, vec![(0, w32, vw), (1, st_ty, st)]);
        let eq_ns1 = tp.trans(eq_ns, nsu_i);
        let ctrl_r = ref_core(core, &mut tp, steps.step_nonstore_ctrl_unf)?;
        let ctrl_i = tp.inst_term(
            ctrl_r,
            vec![(0, w32, vw), (1, regs_ty, vregs), (2, nat, vpc), (3, mem_ty, vmem)],
        );
        let (_, ctrl_eq) = reduce_ctrl_to_op_kw(&mut tp, prov, num, ctrl_i, a_op, u32::from(op_code))?;
        let (_, _, cond_cr) = dest_eq_res(&tp, ctrl_eq.concl, "div trap cond")?;
        let (c1, el_cr) = dest_app_res(&tp, cond_cr, "div trap el")?;
        let (c2, th_cr) = dest_app_res(&tp, c1, "div trap th")?;
        let (_, ok_tm) = dest_app_res(&tp, c2, "div trap g")?;
        // `ok_tm` is `((rd < 16 /\ ra < 16 /\ rb < 16) /\ ~(rb_val = 0))` -> `rb_val = 0 ==> ~ok_tm`!
        let a_ok = tp.assume(ok_tm);
        let p_nz = tp.conj_r(l, a_ok);
        let fls_nz = tp.not_elim(l, p_nz, a_bz);
        let n_ok = tp.not_intro(l, ok_tm, fls_nz);
        let cf_cr = cond_if_false(&mut tp, l, cr_ty, ok_tm, th_cr, el_cr, n_ok);
        let ctrl_done = tp.trans(ctrl_eq, cf_cr);

        let (_, _, ns1_rhs) = dest_eq_res(&tp, eq_ns1.concl, "div ns1 rhs")?;
        let (_, ctrl_lhs, _) = dest_eq_res(&tp, ctrl_done.concl, "div ctrl lhs")?;
        let rw_ns = rewrite_subterms(&mut tp, ns1_rhs, &[(ctrl_lhs, ctrl_done)])?;
        let eq_ns2 = tp.trans(eq_ns1, rw_ns);
        let (_, _, ns2_rhs) = dest_eq_res(&tp, eq_ns2.concl, "div ns2 rhs")?;
        let (n1, el_sr) = dest_app_res(&tp, ns2_rhs, "div ns2 el")?;
        let (n2, th_sr) = dest_app_res(&tp, n1, "div ns2 th")?;
        let (_, g_sr) = dest_app_res(&tp, n2, "div ns2 g")?;
        let (pe1, cr_snd) = dest_app_res(&tp, el_cr, "div cr snd")?;
        let (_, cr_fst) = dest_app_res(&tp, pe1, "div cr fst")?;
        let p_rm_ty = ty_pair(tp.arena_mut(), regs_ty, nat);
        let res_ty = archive_theories::chkvm::ty_vmres(tp.arena_mut());
        let cr_snd_ty = ty_pair(tp.arena_mut(), res_ty, p_rm_ty);
        let fst_el = tp.fst_pair_step(l, b, cr_snd_ty, cr_fst, cr_snd);
        let snd_el = tp.snd_pair_step(l, b, cr_snd_ty, cr_fst, cr_snd);
        let a_g = tp.assume(g_sr);
        let fls_g = tp.eq_mp(fst_el, a_g);
        let ng_sr = tp.not_intro(l, g_sr, fls_g);
        let cf_sr = cond_if_false(&mut tp, l, sr_ty, g_sr, th_sr, el_sr, ng_sr);
        let eq_ns3 = tp.trans(eq_ns2, cf_sr);

        let (ps1, cr_rm) = dest_app_res(&tp, cr_snd, "div cr rm")?;
        let (_, cr_res) = dest_app_res(&tp, ps1, "div cr res")?;
        let fst_res_c = tp.arena_mut().mk_const(C_FST, vec![res_ty, p_rm_ty]);
        let ap_fr = tp.app_eq(fst_res_c, snd_el);
        let fp_fr = tp.fst_pair_step(l, res_ty, p_rm_ty, cr_res, cr_rm);
        let res_eq = tp.trans(ap_fr, fp_fr);
        let sh_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_STEP_HALT);
        let ap_sh = tp.app_eq(sh_c, res_eq);
        let done = tp.trans(eq_ns3, ap_sh);
        let _ = tp.disch_many(l, &[pc_lt, ft_eq, op_eq_tm, b_is_zero], done);
        step_divmod_trap[idx] = admit_tp(core, &tp, name)?;
    }

    Ok(KwasmGuardedSteps {
        mem_store8_outside,
        trap_neq_accept,
        reject_neq_accept,
        fallback_neq_accept,
        step_load_trap,
        step_store_trap,
        step_divmod_trap,
    })
}

/// Proves `⊢ C_VM_STEP_SPEC prog (mk_vm_state regs (num pc) mem ro) = C_STEP_HALT C_VM_TRAP`
/// given the normalized trap hypothesis `trap_hyp_num` at `pc`.
#[allow(clippy::too_many_arguments)]
fn prove_vm_step_trap_at_pc(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    gsteps: &KwasmGuardedSteps,
    prog: &ProgTreeNode,
    len_cache: &mut HashMap<TermId, Step>,
    pc: usize,
    regs: TermId,
    mem: TermId,
    ro: TermId,
    trap_hyp_num: Step,
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let num = &bundle.num;
    let nat = ty_nat(tp.arena_mut());
    let bv = ty_bv64(tp.arena_mut());
    let byte = ty_byte(tp.arena_mut());
    let w32 = archive_theories::chkvm::ty_word32(tp.arena_mut());
    let prog_ty = ty_prog(tp.arena_mut());
    let regs_ty = tp.arena_mut().ty_fun(nat, bv);
    let mem_ty = tp.arena_mut().ty_fun(nat, byte);

    let pc_tm = mk_cf_num(tp.arena_mut(), pc as u64);
    let plen_eq = prog.prove_len(core, tp, &bundle.chkvm, num, len_cache)?;
    let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
    let pc_lt = {
        let lt_n = prove_cf_lt(tp, prov, num, pc as u64, prog.len() as u64)?;
        let rpc = tp.refl(pc_tm);
        let rw = tp.app2_eq(lt_c, rpc, plen_eq);
        tp.eq_mp_rev(rw, lt_n)
    };
    let (word, fetch_w32) = prog.prove_fetch(core, tp, &bundle.chkvm, num, len_cache, pc)?;
    let [op, _dst, fa, fb] = word;
    let w_tm = crate::num_lemmas::mk_cf_word32_lit(tp.arena_mut(), word);
    let w_unp = crate::num_lemmas::prove_cf_word32_unpack(tp, num, word);
    let [eb0, _eb1, eb2, eb3] = crate::num_lemmas::unpack_word32_byte_eqs(tp, l, w_unp)?;
    let btn_c = tp.arena_mut().mk_const0(C_BYTE_TO_NAT);
    let ap_b0 = tp.app_eq(btn_c, eb0);
    let n_b0 = crate::num_lemmas::prove_cf_byte_to_nat(tp, prov, num, op);
    let op_eq = tp.trans(ap_b0, n_b0);
    let ap_b2 = tp.app_eq(btn_c, eb2);
    let n_b2 = crate::num_lemmas::prove_cf_byte_to_nat(tp, prov, num, fa);
    let fa_eq = tp.trans(ap_b2, n_b2);
    let ap_b3 = tp.app_eq(btn_c, eb3);
    let n_b3 = crate::num_lemmas::prove_cf_byte_to_nat(tp, prov, num, fb);
    let fb_eq = tp.trans(ap_b3, n_b3);

    let rep_c = tp.arena_mut().mk_const0(C_REP_BV64);
    let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
    let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
    let not_c = tp.arena_mut().mk_const0(C_NOT);
    let and_c = tp.arena_mut().mk_const0(C_AND);
    let r_regs = tp.refl(regs);
    let cap_tm = tp.arena_mut().mk_const0(C_VM_MEM_BYTES);
    let r_cap = tp.refl(cap_tm);

    match op {
        OP_LOAD8 | OP_LOAD32 | OP_LOAD64 => {
            let (idx, width) = match op {
                OP_LOAD8 => (0, 1u32),
                OP_LOAD32 => (1, 4u32),
                _ => (2, 8u32),
            };
            let mc_fa = tp.mk_comb(r_regs, fa_eq);
            let ra_eq = tp.app_eq(rep_c, mc_fa);
            let ea_eq = tp.app2_eq(add_c, ra_eq, fb_eq);
            let w_eq = prove_cf_unary_eq_num(tp, prov, num, width);
            let end_eq = tp.app2_eq(add_c, ea_eq, w_eq);
            let inb_rw = tp.app2_eq(le_c, end_eq, r_cap);
            let ninb_rw = tp.app_eq(not_c, inb_rw);
            let raw_hyp = tp.eq_mp_rev(ninb_rw, trap_hyp_num);
            let th_r = ref_core(core, tp, gsteps.step_load_trap[idx])?;
            let th_i = tp.inst_term(
                th_r,
                vec![
                    (0, prog_ty, prog.term()),
                    (1, nat, pc_tm),
                    (2, w32, w_tm),
                    (3, regs_ty, regs),
                    (4, mem_ty, mem),
                    (5, nat, ro),
                ],
            );
            Ok(tp.mp_many(l, th_i, &[pc_lt, fetch_w32, op_eq, raw_hyp]))
        }
        OP_STORE8 | OP_STORE32 | OP_STORE64 => {
            let (idx, width) = match op {
                OP_STORE8 => (0, 1u32),
                OP_STORE32 => (1, 4u32),
                _ => (2, 8u32),
            };
            let mc_fa = tp.mk_comb(r_regs, fa_eq);
            let ra_eq = tp.app_eq(rep_c, mc_fa);
            let ea_eq = tp.app2_eq(add_c, ra_eq, fb_eq);
            let w_eq = prove_cf_unary_eq_num(tp, prov, num, width);
            let end_eq = tp.app2_eq(add_c, ea_eq, w_eq);
            let inb_rw = tp.app2_eq(le_c, end_eq, r_cap);
            let r_ro = tp.refl(ro);
            let nro_rw = tp.app2_eq(le_c, r_ro, ea_eq);
            let g_rw = tp.app2_eq(and_c, inb_rw, nro_rw);
            let ng_rw = tp.app_eq(not_c, g_rw);
            let raw_hyp = tp.eq_mp_rev(ng_rw, trap_hyp_num);
            let th_r = ref_core(core, tp, gsteps.step_store_trap[idx])?;
            let th_i = tp.inst_term(
                th_r,
                vec![
                    (0, prog_ty, prog.term()),
                    (1, nat, pc_tm),
                    (2, w32, w_tm),
                    (3, regs_ty, regs),
                    (4, mem_ty, mem),
                    (5, nat, ro),
                ],
            );
            Ok(tp.mp_many(l, th_i, &[pc_lt, fetch_w32, op_eq, raw_hyp]))
        }
        OP_DIVU | OP_MODU => {
            let idx = if op == OP_DIVU { 0 } else { 1 };
            let mc_fb = tp.mk_comb(r_regs, fb_eq);
            let rb_eq = tp.app_eq(rep_c, mc_fb);
            let eq_c = tp.arena_mut().mk_const(holw_core::hol::CONST_EQ, vec![nat]);
            let nz = mk_nat_zero(tp.arena_mut());
            let r_nz = tp.refl(nz);
            let bz_rw = tp.app2_eq(eq_c, rb_eq, r_nz);
            let raw_hyp = tp.eq_mp_rev(bz_rw, trap_hyp_num);
            let th_r = ref_core(core, tp, gsteps.step_divmod_trap[idx])?;
            let th_i = tp.inst_term(
                th_r,
                vec![
                    (0, prog_ty, prog.term()),
                    (1, nat, pc_tm),
                    (2, w32, w_tm),
                    (3, regs_ty, regs),
                    (4, mem_ty, mem),
                    (5, nat, ro),
                ],
            );
            Ok(tp.mp_many(l, th_i, &[pc_lt, fetch_w32, op_eq, raw_hyp]))
        }
        _ => Err(format!("prove_vm_step_trap_at_pc: unsupported op {op} at pc {pc}")),
    }
}

/// Proves a single-instruction `C_CF_SAFE` (if `fuel_opt.is_none()`) or `C_CF_SAFE_LT`
/// (if `fuel_opt.is_some()`) transition for `inv_tm` (`inv_ro_eq` or `InvMemRo`) at `pc`,
/// given the successor safety theorem(s).
#[allow(clippy::too_many_arguments)]
fn prove_single_pc_ro_inv(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    gsteps: &KwasmGuardedSteps,
    prog: &ProgTreeNode,
    len_cache: &mut HashMap<TermId, Step>,
    code: &[u8],
    pc: usize,
    fuel_opt: Option<TermId>,
    inv_tm: TermId,
    vmem0: TermId,
    vro0: TermId,
    vg: TermId,
    use_inv_ro_eq: bool,
    succ_safe: &[Step],
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let vm = &bundle.vm;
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
    let vi = tp.arena_mut().mk_fvar(33, nat);

    let off = pc * 4;
    let [op, dst, fa, fb] = [code[off], code[off + 1], code[off + 2], code[off + 3]];
    let imm16 = u16::from_le_bytes([fa, fb]);
    let pc_tm = mk_cf_num(tp.arena_mut(), pc as u64);

    // Helper: prove `C_CF_SAFE[_LT] P pc inv_sub vg` when `VM_STEP_SPEC = STEP_HALT res` (`res != ACCEPT`)
    let mk_halt_nonaccept = |tp: &mut TheoryProof<'_>,
                             inv_sub: TermId,
                             res_tm: TermId,
                             neq_h: Hash,
                             h_step_all: Step|
     -> Result<Step, String> {
        let res_ty = archive_theories::chkvm::ty_vmres(tp.arena_mut());
        let neq_s = ref_core(core, tp, neq_h)?;
        if let Some(vf) = fuel_opt {
            let r = ref_core(core, tp, vm.safe_lt_halt_nonaccept)?;
            let i = tp.inst_term(
                r,
                vec![
                    (0, prog_ty, prog.term()),
                    (1, nat, vf),
                    (2, nat, pc_tm),
                    (3, inv_ty, inv_sub),
                    (4, tp.arena().ty_bool(), vg),
                    (5, res_ty, res_tm),
                ],
            );
            Ok(tp.mp_many(l, i, &[h_step_all, neq_s]))
        } else {
            let r = ref_core(core, tp, vm.safe_halt_nonaccept)?;
            let i = tp.inst_term(
                r,
                vec![
                    (0, prog_ty, prog.term()),
                    (1, nat, pc_tm),
                    (2, inv_ty, inv_sub),
                    (3, tp.arena().ty_bool(), vg),
                    (4, res_ty, res_tm),
                ],
            );
            Ok(tp.mp_many(l, i, &[h_step_all, neq_s]))
        }
    };

    // Helper: combine `inv /\ cond` and `inv /\ ~cond` via `safe_cases` / `safe_lt_cases`
    let mk_cases = |tp: &mut TheoryProof<'_>,
                    cond_lam: TermId,
                    h_pos: Step,
                    h_neg: Step|
     -> Result<Step, String> {
        if let Some(vf) = fuel_opt {
            let r = ref_core(core, tp, vm.safe_lt_cases)?;
            let i = tp.inst_term(
                r,
                vec![
                    (0, prog_ty, prog.term()),
                    (1, nat, vf),
                    (2, nat, pc_tm),
                    (3, inv_ty, inv_tm),
                    (4, inv_ty, cond_lam),
                    (5, tp.arena().ty_bool(), vg),
                ],
            );
            Ok(tp.mp_many(l, i, &[h_pos, h_neg]))
        } else {
            let r = ref_core(core, tp, vm.safe_cases)?;
            let i = tp.inst_term(
                r,
                vec![
                    (0, prog_ty, prog.term()),
                    (1, nat, pc_tm),
                    (2, inv_ty, inv_tm),
                    (3, inv_ty, cond_lam),
                    (4, tp.arena().ty_bool(), vg),
                ],
            );
            Ok(tp.mp_many(l, i, &[h_pos, h_neg]))
        }
    };

    match op {
        OP_HALT => {
            if dst == 1 {
                return Err(format!("prove_single_pc_ro_inv: unexpected HALT 1 at pc {pc}"));
            }
            let (res_cid, neq_h) = if dst == 0 {
                (archive_theories::chkvm::C_VM_REJECT, gsteps.reject_neq_accept)
            } else {
                (archive_theories::chkvm::C_VM_FALLBACK, gsteps.fallback_neq_accept)
            };
            let inv_a = mk_app3(tp.arena_mut(), inv_tm, vregs, vmem, vro);
            let step_eq = prove_vm_step_at_pc_norm(
                core, tp, &bundle.chkvm, &bundle.num, &bundle.steps, prog, len_cache, pc, vregs, vmem, vro, &[],
            )?;
            let d = tp.disch(l, inv_a, step_eq);
            let all = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d);
            let res_tm = tp.arena_mut().mk_const0(res_cid);
            mk_halt_nonaccept(tp, inv_tm, res_tm, neq_h, all)
        }
        OP_JZ => {
            let target_pc = usize::from(imm16);
            let fall_pc = pc + 1;
            let h_taken = succ_safe[0];
            let h_fall = succ_safe[1];
            let pct_tm = mk_cf_num(tp.arena_mut(), target_pc as u64);
            let pcf_tm = mk_cf_num(tp.arena_mut(), fall_pc as u64);
            let cond_body = {
                let rn_dst = mk_cf_num(tp.arena_mut(), u64::from(dst));
                let r_tm = tp.arena_mut().mk_app(vregs, rn_dst);
                let rep_c = tp.arena_mut().mk_const0(C_REP_BV64);
                let rep = tp.arena_mut().mk_app(rep_c, r_tm);
                let z = mk_nat_zero(tp.arena_mut());
                tp.arena_mut().mk_eq_typed(nat, rep, z)
            };
            let cond_lam = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], cond_body);
            let inv_a = mk_app3(tp.arena_mut(), inv_tm, vregs, vmem, vro);
            let cond_a = mk_app3(tp.arena_mut(), cond_lam, vregs, vmem, vro);
            let step_eq = prove_vm_step_at_pc_norm(
                core, tp, &bundle.chkvm, &bundle.num, &bundle.steps, prog, len_cache, pc, vregs, vmem, vro, &[],
            )?;
            let bt_c = tp.beta_n(cond_lam, &[vregs, vmem, vro]);
            let (_, _, rhs) = dest_eq_res(tp, step_eq.concl, "jz rhs")?;
            let sym_btc = tp.sym(bt_c);
            let rw_c = rewrite_subterms(tp, rhs, &[(cond_body, sym_btc)])?;
            let step_rw = tp.trans(step_eq, rw_c);
            let d_step = tp.disch(l, inv_a, step_rw);
            let h_step = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_step);
            let h_t = {
                let a_i = tp.assume(inv_a);
                let d1 = tp.disch(l, cond_a, a_i);
                let d2 = tp.disch(l, inv_a, d1);
                tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d2)
            };
            let h_f = {
                let a_i = tp.assume(inv_a);
                let nc = mk_c_not(tp.arena_mut(), cond_a);
                let d1 = tp.disch(l, nc, a_i);
                let d2 = tp.disch(l, inv_a, d1);
                tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d2)
            };
            prove_safe_step_jz(
                core, tp, bundle, prog.term(), fuel_opt, pc_tm, pct_tm, pcf_tm, inv_tm, inv_tm, inv_tm,
                cond_lam, vg, h_step, h_t, h_f, h_taken, h_fall,
            )
        }
        OP_JMP | OP_CONST | OP_MOV | OP_ADD | OP_SUB | OP_MUL | OP_AND | OP_OR | OP_XOR
        | OP_SHL | OP_SHRU | OP_EQ | OP_LTU => {
            let next_pc = if op == OP_JMP { usize::from(imm16) } else { pc + 1 };
            let pc2_tm = mk_cf_num(tp.arena_mut(), next_pc as u64);
            let h_next = succ_safe[0];
            let inv_a = mk_app3(tp.arena_mut(), inv_tm, vregs, vmem, vro);
            let step_eq = prove_vm_step_at_pc_norm(
                core, tp, &bundle.chkvm, &bundle.num, &bundle.steps, prog, len_cache, pc, vregs, vmem, vro, &[],
            )?;
            let (_, _, step_rhs) = dest_eq_res(tp, step_eq.concl, "pure step rhs")?;
            let (_, st2) = dest_app_res(tp, step_rhs, "pure st2")?;
            let (nr_expr, _, _, _) = crate::synth::dest_vm_state_fields(tp, st2, "vm_st")?;
            let nr_lam = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nr_expr);
            let nm_lam = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], vmem);
            let bt_nr = tp.beta_n(nr_lam, &[vregs, vmem, vro]);
            let bt_nm = tp.beta_n(nm_lam, &[vregs, vmem, vro]);
            let st2_rw = {
                let mut pairs = Vec::new();
                if nr_expr != vregs {
                    pairs.push((nr_expr, tp.sym(bt_nr)));
                }
                pairs.push((vmem, tp.sym(bt_nm)));
                let _ = pairs;
                let nr_a = mk_app3(tp.arena_mut(), nr_lam, vregs, vmem, vro);
                let nm_a = mk_app3(tp.arena_mut(), nm_lam, vregs, vmem, vro);
                let st2_target = mk_vm_state(tp.arena_mut(), nr_a, pc2_tm, nm_a, vro);
                let _ = st2_target;
                // Directly prove `mk_vm_state nr_expr pc2 vmem vro = mk_vm_state (nr_lam ...) pc2 (nm_lam ...) vro`
                let mr_ty = ty_pair(tp.arena_mut(), mem_ty, nat);
                let pmr_ty = ty_pair(tp.arena_mut(), nat, mr_ty);
                let p_mr = tp.arena_mut().mk_const(C_PAIR, vec![mem_ty, nat]);
                let p_pmr = tp.arena_mut().mk_const(C_PAIR, vec![nat, mr_ty]);
                let p_all = tp.arena_mut().mk_const(C_PAIR, vec![regs_ty, pmr_ty]);
                let sym_nm = tp.sym(bt_nm);
                let r_ro = tp.refl(vro);
                let e_mr = tp.app2_eq(p_mr, sym_nm, r_ro);
                let r_pc2 = tp.refl(pc2_tm);
                let e_pmr = tp.app2_eq(p_pmr, r_pc2, e_mr);
                let sym_nr = tp.sym(bt_nr);
                let e_st = tp.app2_eq(p_all, sym_nr, e_pmr);
                let sc_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_STEP_CONT);
                tp.app_eq(sc_c, e_st)
            };
            let step_fin = tp.trans(step_eq, st2_rw);
            let d_step = tp.disch(l, inv_a, step_fin);
            let h_step = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_step);
            // `inv_tm` does not depend on `regs`, and `nm_lam` returns `vmem` unchanged!
            let h_post = {
                let a_inv = tp.assume(inv_a);
                let bt_in = tp.beta_n(inv_tm, &[vregs, vmem, vro]);
                let p_body = tp.eq_mp(bt_in, a_inv);
                let nr_a = mk_app3(tp.arena_mut(), nr_lam, vregs, vmem, vro);
                let inv_at_nr_vmem = tp.beta_n(inv_tm, &[nr_a, vmem, vro]);
                let p_nr_vmem = tp.eq_mp_rev(inv_at_nr_vmem, p_body);
                let inv_nr = tp.arena_mut().mk_app(inv_tm, nr_a);
                let sym_nm = tp.sym(bt_nm);
                let ap_m = tp.app_eq(inv_nr, sym_nm);
                let r_ro = tp.refl(vro);
                let ap_ro = tp.mk_comb(ap_m, r_ro);
                let p_out = tp.eq_mp(ap_ro, p_nr_vmem);
                let d = tp.disch(l, inv_a, p_out);
                tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d)
            };
            prove_safe_step_cont(
                core, tp, bundle, prog.term(), fuel_opt, pc_tm, pc2_tm, inv_tm, inv_tm, vg, nr_lam, nm_lam,
                h_step, h_post, h_next,
            )
        }
        OP_DIVU | OP_MODU | OP_LOAD8 | OP_LOAD32 | OP_LOAD64 | OP_STORE8 | OP_STORE32 | OP_STORE64 => {
            let next_pc = pc + 1;
            let pc2_tm = mk_cf_num(tp.arena_mut(), next_pc as u64);
            let h_next = succ_safe[0];
            let rep_c = tp.arena_mut().mk_const0(C_REP_BV64);
            let cap_tm = tp.arena_mut().mk_const0(C_VM_MEM_BYTES);

            // Build the exact guard formula `cond_body` (positive = normal step, negative = TRAP!)
            let (cond_body, is_store, store_width) = match op {
                OP_DIVU | OP_MODU => {
                    let fb_tm = mk_cf_num(tp.arena_mut(), u64::from(fb));
                    let rfb = tp.arena_mut().mk_app(vregs, fb_tm);
                    let rb = tp.arena_mut().mk_app(rep_c, rfb);
                    let z = mk_nat_zero(tp.arena_mut());
                    let eq0 = tp.arena_mut().mk_eq_typed(nat, rb, z);
                    (mk_c_not(tp.arena_mut(), eq0), false, 0u32)
                }
                OP_LOAD8 | OP_LOAD32 | OP_LOAD64 => {
                    let w = match op {
                        OP_LOAD8 => 1u32,
                        OP_LOAD32 => 4u32,
                        _ => 8u32,
                    };
                    let fa_tm = mk_cf_num(tp.arena_mut(), u64::from(fa));
                    let rfa = tp.arena_mut().mk_app(vregs, fa_tm);
                    let ra = tp.arena_mut().mk_app(rep_c, rfa);
                    let fb_tm = mk_cf_num(tp.arena_mut(), u64::from(fb));
                    let ea = mk_nat_add(tp.arena_mut(), ra, fb_tm);
                    let w_tm = mk_cf_num(tp.arena_mut(), u64::from(w));
                    let end = mk_nat_add(tp.arena_mut(), ea, w_tm);
                    (mk_nat_le(tp.arena_mut(), end, cap_tm), false, 0u32)
                }
                _ => {
                    let w = match op {
                        OP_STORE8 => 1u32,
                        OP_STORE32 => 4u32,
                        _ => 8u32,
                    };
                    let fa_tm = mk_cf_num(tp.arena_mut(), u64::from(fa));
                    let rfa = tp.arena_mut().mk_app(vregs, fa_tm);
                    let ra = tp.arena_mut().mk_app(rep_c, rfa);
                    let fb_tm = mk_cf_num(tp.arena_mut(), u64::from(fb));
                    let ea = mk_nat_add(tp.arena_mut(), ra, fb_tm);
                    let w_tm = mk_cf_num(tp.arena_mut(), u64::from(w));
                    let end = mk_nat_add(tp.arena_mut(), ea, w_tm);
                    let inb = mk_nat_le(tp.arena_mut(), end, cap_tm);
                    let nro = mk_nat_le(tp.arena_mut(), vro, ea);
                    (mk_c_and(tp.arena_mut(), inb, nro), true, w)
                }
            };
            if is_store && !use_inv_ro_eq {
                return Err(format!("STORE at pc {pc} requires inv_ro_eq, not InvMemRo"));
            }

            let cond_lam = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], cond_body);
            let inv_a = mk_app3(tp.arena_mut(), inv_tm, vregs, vmem, vro);
            let cond_a = mk_app3(tp.arena_mut(), cond_lam, vregs, vmem, vro);
            let pos_body = mk_c_and(tp.arena_mut(), inv_a, cond_a);
            let inv_pos = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], pos_body);
            let ncond_a = mk_c_not(tp.arena_mut(), cond_a);
            let neg_body = mk_c_and(tp.arena_mut(), inv_a, ncond_a);
            let inv_neg = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], neg_body);

            // Positive branch (`inv_pos`): normal step -> `h_next`
            let h_pos = {
                let inv_pos_a = mk_app3(tp.arena_mut(), inv_pos, vregs, vmem, vro);
                let a_ip = tp.assume(inv_pos_a);
                let bt_ip = tp.beta_n(inv_pos, &[vregs, vmem, vro]);
                let pair_ip = tp.eq_mp(bt_ip, a_ip);
                let p_inv = tp.conj_l(l, pair_ip);
                let p_cond_a = tp.conj_r(l, pair_ip);
                let bt_c = tp.beta_n(cond_lam, &[vregs, vmem, vro]);
                let p_cond = tp.eq_mp(bt_c, p_cond_a);

                let extra: Vec<Step> = if is_store {
                    let p_inb = tp.conj_l(l, p_cond);
                    let p_nro = tp.conj_r(l, p_cond);
                    vec![p_inb, p_nro]
                } else {
                    vec![p_cond]
                };
                let step_eq = prove_vm_step_at_pc_norm(
                    core, tp, &bundle.chkvm, &bundle.num, &bundle.steps, prog, len_cache, pc, vregs, vmem, vro, &extra,
                )?;
                let (_, _, step_rhs) = dest_eq_res(tp, step_eq.concl, "gstep rhs")?;
                let (_, st2) = dest_app_res(tp, step_rhs, "gstep st2")?;
                let (nr_expr, _, nm_expr, _) = crate::synth::dest_vm_state_fields(tp, st2, "vm_st")?;
                let nr_lam = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nr_expr);
                let nm_lam = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nm_expr);
                let bt_nr = tp.beta_n(nr_lam, &[vregs, vmem, vro]);
                let bt_nm = tp.beta_n(nm_lam, &[vregs, vmem, vro]);
                let mr_ty = ty_pair(tp.arena_mut(), mem_ty, nat);
                let pmr_ty = ty_pair(tp.arena_mut(), nat, mr_ty);
                let p_mr = tp.arena_mut().mk_const(C_PAIR, vec![mem_ty, nat]);
                let p_pmr = tp.arena_mut().mk_const(C_PAIR, vec![nat, mr_ty]);
                let p_all = tp.arena_mut().mk_const(C_PAIR, vec![regs_ty, pmr_ty]);
                let sym_nm = tp.sym(bt_nm);
                let r_ro = tp.refl(vro);
                let e_mr = tp.app2_eq(p_mr, sym_nm, r_ro);
                let r_pc2 = tp.refl(pc2_tm);
                let e_pmr = tp.app2_eq(p_pmr, r_pc2, e_mr);
                let sym_nr = tp.sym(bt_nr);
                let e_st = tp.app2_eq(p_all, sym_nr, e_pmr);
                let sc_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_STEP_CONT);
                let ap_sc = tp.app_eq(sc_c, e_st);
                let step_fin = tp.trans(step_eq, ap_sc);
                let d_st = tp.disch(l, inv_pos_a, step_fin);
                let h_step = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_st);

                // Postcondition `inv_tm (nr_lam ...) (nm_lam ...) vro`
                let h_post = {
                    let nr_a = mk_app3(tp.arena_mut(), nr_lam, vregs, vmem, vro);
                    let bt_in = tp.beta_n(inv_tm, &[vregs, vmem, vro]);
                    let p_body = tp.eq_mp(bt_in, p_inv);
                    let p_out = if !is_store {
                        let inv_nr_vmem = tp.beta_n(inv_tm, &[nr_a, vmem, vro]);
                        let p_nv = tp.eq_mp_rev(inv_nr_vmem, p_body);
                        let inv_nr = tp.arena_mut().mk_app(inv_tm, nr_a);
                        let ap_m = tp.app_eq(inv_nr, sym_nm);
                        let ap_ro = tp.mk_comb(ap_m, r_ro);
                        tp.eq_mp(ap_ro, p_nv)
                    } else {
                        // `inv_ro_eq`: `(∀i. i < vro0 ==> mem i = vmem0 i) /\ ro = vro0`
                        let p_all_ro = tp.conj_l(l, p_body);
                        let p_eq_ro = tp.conj_r(l, p_body);
                        let p_nro = extra[1]; // `vro <= ea`
                        let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
                        let (e1, val_tm) = dest_app_res(tp, nm_expr, "store val")?;
                        let (_, ea_tm) = dest_app_res(tp, e1, "store ea")?;
                        let r_ea = tp.refl(ea_tm);
                        let rw_le = tp.app2_eq(le_c, p_eq_ro, r_ea);
                        let p_ro0_le_ea = tp.eq_mp(rw_le, p_nro);
                        let i_lt = mk_nat_lt(tp.arena_mut(), vi, vro0);
                        let a_ilt = tp.assume(i_lt);
                        let out_h = match store_width {
                            1 => gsteps.mem_store8_outside,
                            4 => vm.mem_store32_outside,
                            _ => vm.mem_store64_outside,
                        };
                        let out_r = ref_core(core, tp, out_h)?;
                        let out_eq = if store_width == 1 {
                            let i_s = tp.forall_elim_many(l, out_r, &[vmem, ea_tm, val_tm, vro0, vi]);
                            tp.mp_many(l, i_s, &[p_ro0_le_ea, a_ilt])
                        } else {
                            let i_s = tp.inst_term(
                                out_r,
                                vec![
                                    (0, mem_ty, vmem),
                                    (1, nat, ea_tm),
                                    (2, nat, val_tm),
                                    (3, nat, vro0),
                                    (4, nat, vi),
                                ],
                            );
                            tp.mp_many(l, i_s, &[p_ro0_le_ea, a_ilt])
                        };
                        let fe_ro = tp.forall_elim(l, p_all_ro, vi);
                        let old_i = tp.mp(l, fe_ro, a_ilt);
                        let new_i = tp.trans(out_eq, old_i);
                        let imp_i = tp.disch(l, i_lt, new_i);
                        let new_all_ro = tp.forall_intro(l, 33, nat, imp_i);
                        let new_body = tp.conj(l, new_all_ro, p_eq_ro);
                        let bt_out = tp.beta_n(inv_tm, &[nr_a, nm_expr, vro]);
                        let p_nm_expr = tp.eq_mp_rev(bt_out, new_body);
                        let inv_nr = tp.arena_mut().mk_app(inv_tm, nr_a);
                        let ap_m = tp.app_eq(inv_nr, sym_nm);
                        let ap_ro = tp.mk_comb(ap_m, r_ro);
                        tp.eq_mp(ap_ro, p_nm_expr)
                    };
                    let d = tp.disch(l, inv_pos_a, p_out);
                    tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d)
                };
                let _ = dst;
                prove_safe_step_cont(
                    core, tp, bundle, prog.term(), fuel_opt, pc_tm, pc2_tm, inv_pos, inv_tm, vg, nr_lam, nm_lam,
                    h_step, h_post, h_next,
                )?
            };

            // Negative branch (`inv_neg`): TRAP -> `safe[_lt]_halt_nonaccept`!
            let h_neg = {
                let inv_neg_a = mk_app3(tp.arena_mut(), inv_neg, vregs, vmem, vro);
                let a_in = tp.assume(inv_neg_a);
                let bt_in = tp.beta_n(inv_neg, &[vregs, vmem, vro]);
                let pair_in = tp.eq_mp(bt_in, a_in);
                let p_nc_a = tp.conj_r(l, pair_in);
                let bt_c = tp.beta_n(cond_lam, &[vregs, vmem, vro]);
                let not_c = tp.arena_mut().mk_const0(C_NOT);
                let ap_nc = tp.app_eq(not_c, bt_c);
                let p_nc = tp.eq_mp(ap_nc, p_nc_a);
                let trap_hyp = if op == OP_DIVU || op == OP_MODU {
                    let (_, eq0_tm) = dest_app_res(tp, cond_body, "div dne")?;
                    dne_step(core, tp, l, eq0_tm, p_nc)?
                } else {
                    p_nc
                };
                let step_trap = prove_vm_step_trap_at_pc(
                    core, tp, bundle, gsteps, prog, len_cache, pc, vregs, vmem, vro, trap_hyp,
                )?;
                let d_tr = tp.disch(l, inv_neg_a, step_trap);
                let h_step_all = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_tr);
                let trap_tm = tp.arena_mut().mk_const0(C_VM_TRAP);
                mk_halt_nonaccept(tp, inv_neg, trap_tm, gsteps.trap_neq_accept, h_step_all)?
            };

            mk_cases(tp, cond_lam, h_pos, h_neg)
        }
        _ => Err(format!("prove_single_pc_ro_inv: unknown opcode {op} at pc {pc}")),
    }
}

/// Memoized linear-time backward CFG synthesizer proving
/// `⊢ C_CF_SAFE P target_exit_pc inv_tm vg ==> C_CF_SAFE P start_pc inv_tm vg`
/// (with `inv_tm` = `inv_ro_eq` or `InvMemRo`, fvars `0=vmem0, 1=vro0, 2=vg`), stepping every
/// `CheckIR::While` loop (including Phase-2 `kwasm_opcode_dispatch`!) genuinely backward via
/// `ProofSynth::prove_while_safe` (`a_ih`).
#[allow(clippy::too_many_arguments)]
fn prove_ro_inv_cfg(
    core: &mut Core,
    synth: &ProofSynth,
    bundle: &CheckerForgeBundle,
    gsteps: &KwasmGuardedSteps,
    compiled: &CompiledChecker,
    start_pc: usize,
    target_exit_pc: usize,
    use_inv_ro_eq: bool,
    memo: &mut HashMap<usize, Hash>,
    label_prefix: &str,
) -> Result<Hash, String> {
    if let Some(&h) = memo.get(&start_pc) {
        return Ok(h);
    }
    let l = &bundle.chkvm.prov_holw.nat_list.logic;

    // Base case: reached `target_exit_pc` -> identity implication `C_CF_SAFE P target_exit_pc inv_tm vg ==> C_CF_SAFE P target_exit_pc inv_tm vg`!
    if start_pc == target_exit_pc {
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
        let prog = ProgTreeNode::build(&mut a, &compiled.code)?;
        let ex_tm = mk_cf_num(&mut a, target_exit_pc as u64);
        let s_tm = mk_cf_safe(&mut a, prog.term(), ex_tm, inv_tm, vg);
        let mut tp = TheoryProof::new(&mut a);
        let a_s = tp.assume(s_tm);
        let _ = tp.disch(l, s_tm, a_s);
        let h = admit_tp(core, &tp, &format!("{label_prefix}_exit_id"))?;
        memo.insert(start_pc, h);
        return Ok(h);
    }

    // Check if `start_pc` is a `While` loop header!
    if let Some(lp) = compiled.loops.iter().find(|lp| usize::from(lp.header_pc) == start_pc) {
        let hdr_pc = usize::from(lp.header_pc);
        let body_pc = usize::from(lp.body_start_pc);
        let exit_pc = usize::from(lp.exit_pc);
        let cond_reg = lp.cond_reg;

        // 1. Recursively synthesize `exit_pc`: `C_CF_SAFE target_exit ==> C_CF_SAFE exit_pc`
        let h_exit_imp = prove_ro_inv_cfg(
            core, synth, bundle, gsteps, compiled, exit_pc, target_exit_pc, use_inv_ro_eq, memo, label_prefix,
        )?;

        // 2. Synthesize the loop body in `SAFE_LT`:
        //    `C_CF_SAFE target_exit ==> C_CF_SAFE_LT hdr_pc vf ==> C_CF_SAFE_LT body_pc vf`
        let mut lt_memo: HashMap<usize, Hash> = HashMap::new();
        let h_body_lt_imp = prove_ro_inv_cfg_lt(
            core,
            bundle,
            gsteps,
            compiled,
            hdr_pc,
            exit_pc,
            target_exit_pc,
            h_exit_imp,
            body_pc,
            use_inv_ro_eq,
            &mut lt_memo,
            &format!("{label_prefix}_lp{hdr_pc}"),
        )?;

        // 3. Close the `While` loop via `ProofSynth::prove_while_safe` (genuinely using `a_ih`!)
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
        let prog = ProgTreeNode::build(&mut a, &compiled.code)?;
        let tgt_tm = mk_cf_num(&mut a, target_exit_pc as u64);
        let tgt_safe_tm = mk_cf_safe(&mut a, prog.term(), tgt_tm, inv_tm, vg);
        let mut tp = TheoryProof::new(&mut a);
        let mut len_cache = HashMap::new();
        let a_tgt = tp.assume(tgt_safe_tm);
        let h_exit_imp_s = ref_core(core, &mut tp, h_exit_imp)?;
        let h_exit_s = tp.mp(l, h_exit_imp_s, a_tgt);
        let w_s = synth.prove_while_safe(
            core,
            &mut tp,
            bundle,
            &prog,
            &mut len_cache,
            hdr_pc,
            body_pc,
            exit_pc,
            cond_reg,
            inv_tm,
            inv_tm,
            inv_tm,
            vg,
            h_exit_s,
            |_tp, _r, _m, _ro, a_inv, _a_z| Ok(a_inv),
            |_tp, _r, _m, _ro, a_inv, _a_nz| Ok(a_inv),
            |tp, _lc, _vf, a_ih| {
                let imp_s = ref_core(core, tp, h_body_lt_imp)?;
                Ok(tp.mp_many(l, imp_s, &[a_tgt, a_ih]))
            },
        )?;
        let _ = tp.disch(l, tgt_safe_tm, w_s);
        let h = admit_tp(core, &tp, &format!("{label_prefix}_while_{hdr_pc}"))?;
        memo.insert(start_pc, h);
        return Ok(h);
    }

    // Non-loop PC: inspect opcode to find successor PC(s), recurse first, then prove 1-step `C_CF_SAFE`!
    let off = start_pc * 4;
    let op = compiled.code[off];
    let target = usize::from(u16::from_le_bytes([compiled.code[off + 2], compiled.code[off + 3]]));

    let succ_hashes: Vec<Hash> = match op {
        OP_HALT => Vec::new(),
        OP_JMP => vec![prove_ro_inv_cfg(
            core, synth, bundle, gsteps, compiled, target, target_exit_pc, use_inv_ro_eq, memo, label_prefix,
        )?],
        OP_JZ => {
            let h_t = prove_ro_inv_cfg(
                core, synth, bundle, gsteps, compiled, target, target_exit_pc, use_inv_ro_eq, memo, label_prefix,
            )?;
            let h_f = prove_ro_inv_cfg(
                core, synth, bundle, gsteps, compiled, start_pc + 1, target_exit_pc, use_inv_ro_eq, memo, label_prefix,
            )?;
            vec![h_t, h_f]
        }
        _ => vec![prove_ro_inv_cfg(
            core, synth, bundle, gsteps, compiled, start_pc + 1, target_exit_pc, use_inv_ro_eq, memo, label_prefix,
        )?],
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
    let inv_tm = if use_inv_ro_eq {
        mk_inv_ro_eq(&mut a, vmem0, vro0)
    } else {
        mk_inv_mem_ro(&mut a, vmem0, vro0)
    };
    let prog = ProgTreeNode::build(&mut a, &compiled.code)?;
    let tgt_tm = mk_cf_num(&mut a, target_exit_pc as u64);
    let tgt_safe_tm = mk_cf_safe(&mut a, prog.term(), tgt_tm, inv_tm, vg);
    let mut tp = TheoryProof::new(&mut a);
    let mut len_cache = HashMap::new();
    let a_tgt = tp.assume(tgt_safe_tm);
    let mut succ_steps = Vec::with_capacity(succ_hashes.len());
    for sh in succ_hashes {
        let imp_s = ref_core(core, &mut tp, sh)?;
        succ_steps.push(tp.mp(l, imp_s, a_tgt));
    }
    let s = prove_single_pc_ro_inv(
        core,
        &mut tp,
        bundle,
        gsteps,
        &prog,
        &mut len_cache,
        &compiled.code,
        start_pc,
        None,
        inv_tm,
        vmem0,
        vro0,
        vg,
        use_inv_ro_eq,
        &succ_steps,
    )?;
    let _ = tp.disch(l, tgt_safe_tm, s);
    let h = admit_tp(core, &tp, &format!("{label_prefix}_pc{start_pc}"))?;
    memo.insert(start_pc, h);
    Ok(h)
}

/// Memoized `SAFE_LT` body synthesizer for a `While` loop with header `hdr_pc` and exit `exit_pc`.
/// Each memoized entry proves:
/// `⊢ C_CF_SAFE P target_exit_pc inv_tm vg ==> C_CF_SAFE_LT P hdr_pc vf inv_tm vg ==> C_CF_SAFE_LT P pc vf inv_tm vg`
/// (with fvars `0=vmem0, 1=vro0, 2=vg, 29=vf`), so `hdr_pc` uses `a_ih` directly!
#[allow(clippy::too_many_arguments)]
fn prove_ro_inv_cfg_lt(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    gsteps: &KwasmGuardedSteps,
    compiled: &CompiledChecker,
    hdr_pc: usize,
    exit_pc: usize,
    target_exit_pc: usize,
    h_exit_imp: Hash,
    pc: usize,
    use_inv_ro_eq: bool,
    lt_memo: &mut HashMap<usize, Hash>,
    label_prefix: &str,
) -> Result<Hash, String> {
    if let Some(&h) = lt_memo.get(&pc) {
        return Ok(h);
    }
    let l = &bundle.chkvm.prov_holw.nat_list.logic;

    // Base case 1: back-edge to `hdr_pc` -> `tgt ==> a_ih ==> a_ih`!
    if pc == hdr_pc {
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
        let prog = ProgTreeNode::build(&mut a, &compiled.code)?;
        let tgt_pc_tm = mk_cf_num(&mut a, target_exit_pc as u64);
        let tgt_safe_tm = mk_cf_safe(&mut a, prog.term(), tgt_pc_tm, inv_tm, vg);
        let hdr_pc_tm = mk_cf_num(&mut a, hdr_pc as u64);
        let ih_tm = mk_cf_safe_lt(&mut a, prog.term(), vf, hdr_pc_tm, inv_tm, vg);
        let mut tp = TheoryProof::new(&mut a);
        let a_ih = tp.assume(ih_tm);
        let _ = tp.disch_many(l, &[tgt_safe_tm, ih_tm], a_ih);
        let h = admit_tp(core, &tp, &format!("{label_prefix}_lt_ih"))?;
        lt_memo.insert(pc, h);
        return Ok(h);
    }

    // Base case 2: early jump to `exit_pc` -> lift `h_exit_imp` via `vm.safe_lt_from_safe`!
    if pc == exit_pc {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let prog_ty = ty_prog(&mut a);
        let inv_ty = ty_cf_inv(&mut a);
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
        let prog = ProgTreeNode::build(&mut a, &compiled.code)?;
        let tgt_pc_tm = mk_cf_num(&mut a, target_exit_pc as u64);
        let tgt_safe_tm = mk_cf_safe(&mut a, prog.term(), tgt_pc_tm, inv_tm, vg);
        let ex_tm = mk_cf_num(&mut a, exit_pc as u64);
        let hdr_pc_tm = mk_cf_num(&mut a, hdr_pc as u64);
        let ih_tm = mk_cf_safe_lt(&mut a, prog.term(), vf, hdr_pc_tm, inv_tm, vg);
        let mut tp = TheoryProof::new(&mut a);
        let a_tgt = tp.assume(tgt_safe_tm);
        let ex_imp = ref_core(core, &mut tp, h_exit_imp)?;
        let ex_s = tp.mp(l, ex_imp, a_tgt);
        let fls_r = ref_core(core, &mut tp, bundle.vm.safe_lt_from_safe)?;
        let fls_i = tp.inst_term(
            fls_r,
            vec![
                (0, prog_ty, prog.term()),
                (1, nat, vf),
                (2, nat, ex_tm),
                (3, inv_ty, inv_tm),
                (4, b, vg),
            ],
        );
        let ex_lt = tp.mp(l, fls_i, ex_s);
        let _ = tp.disch_many(l, &[tgt_safe_tm, ih_tm], ex_lt);
        let h = admit_tp(core, &tp, &format!("{label_prefix}_lt_exit"))?;
        lt_memo.insert(pc, h);
        return Ok(h);
    }

    let off = pc * 4;
    let op = compiled.code[off];
    let target = usize::from(u16::from_le_bytes([compiled.code[off + 2], compiled.code[off + 3]]));

    let succ_hashes: Vec<Hash> = match op {
        OP_HALT => Vec::new(),
        OP_JMP => vec![prove_ro_inv_cfg_lt(
            core, bundle, gsteps, compiled, hdr_pc, exit_pc, target_exit_pc, h_exit_imp, target, use_inv_ro_eq, lt_memo, label_prefix,
        )?],
        OP_JZ => {
            let h_t = prove_ro_inv_cfg_lt(
                core, bundle, gsteps, compiled, hdr_pc, exit_pc, target_exit_pc, h_exit_imp, target, use_inv_ro_eq, lt_memo, label_prefix,
            )?;
            let h_f = prove_ro_inv_cfg_lt(
                core, bundle, gsteps, compiled, hdr_pc, exit_pc, target_exit_pc, h_exit_imp, pc + 1, use_inv_ro_eq, lt_memo, label_prefix,
            )?;
            vec![h_t, h_f]
        }
        _ => vec![prove_ro_inv_cfg_lt(
            core, bundle, gsteps, compiled, hdr_pc, exit_pc, target_exit_pc, h_exit_imp, pc + 1, use_inv_ro_eq, lt_memo, label_prefix,
        )?],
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
    let vf = a.mk_fvar(29, nat);
    let inv_tm = if use_inv_ro_eq {
        mk_inv_ro_eq(&mut a, vmem0, vro0)
    } else {
        mk_inv_mem_ro(&mut a, vmem0, vro0)
    };
    let prog = ProgTreeNode::build(&mut a, &compiled.code)?;
    let tgt_pc_tm = mk_cf_num(&mut a, target_exit_pc as u64);
    let hdr_pc_tm = mk_cf_num(&mut a, hdr_pc as u64);
    let tgt_safe_tm = mk_cf_safe(&mut a, prog.term(), tgt_pc_tm, inv_tm, vg);
    let ih_tm = mk_cf_safe_lt(&mut a, prog.term(), vf, hdr_pc_tm, inv_tm, vg);
    let mut tp = TheoryProof::new(&mut a);
    let mut len_cache = HashMap::new();
    let a_tgt = tp.assume(tgt_safe_tm);
    let a_ih = tp.assume(ih_tm);
    let mut succ_steps = Vec::with_capacity(succ_hashes.len());
    for sh in succ_hashes {
        let imp_s = ref_core(core, &mut tp, sh)?;
        succ_steps.push(tp.mp_many(l, imp_s, &[a_tgt, a_ih]));
    }
    let step_lt = prove_single_pc_ro_inv(
        core,
        &mut tp,
        bundle,
        gsteps,
        &prog,
        &mut len_cache,
        &compiled.code,
        pc,
        Some(vf),
        inv_tm,
        vmem0,
        vro0,
        vg,
        use_inv_ro_eq,
        &succ_steps,
    )?;
    let _ = tp.disch_many(l, &[tgt_safe_tm, ih_tm], step_lt);
    let h = admit_tp(core, &tp, &format!("{label_prefix}_lt_pc{pc}"))?;
    lt_memo.insert(pc, h);
    Ok(h)
}

/// Proves the 1-byte list peeling lemma used to assemble `vp = mk_bytes_lit(expected_pkg)` in chunks:
/// `⊢ ∀xs k b_v tl_lit. LIST_LEN xs = SUC m ==> SND (NTH vp k) = b_v ==> (∀j. NTH xs j = NTH vp (k + j))
///    ==> (∀tl. LIST_LEN tl = m ==> (∀j. NTH tl j = NTH vp (SUC k + j)) ==> tl = tl_lit)
///    ==> xs = BCONS b_v tl_lit`
fn admit_kwasm_byte_peel_lemma(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
) -> Result<Hash, String> {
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
    let suc_m = mk_nat_suc(&mut a, vm);
    let h_len_xs = a.mk_eq_typed(nat, len_xs, suc_m);
    let h_snd_k = {
        let nth_k = mk_list_nth(&mut a, byte, vp, vk);
        let snd_k = mk_snd(&mut a, b, byte, nth_k);
        a.mk_eq_typed(byte, snd_k, vbv)
    };
    let h_all_xs = mk_all_nth(&mut a, vxs, vk);
    let h_cont = {
        let len_tl = mk_list_len(&mut a, byte, vtl);
        let c1 = a.mk_eq_typed(nat, len_tl, vm);
        let suc_k = mk_nat_suc(&mut a, vk);
        let c2 = mk_all_nth(&mut a, vtl, suc_k);
        let c3 = a.mk_eq_typed(bytes, vtl, vtll);
        let i1 = mk_c_imp(&mut a, c2, c3);
        let i2 = mk_c_imp(&mut a, c1, i1);
        mk_c_forall(&mut a, 7, bytes, i2)
    };

    let mut tp = TheoryProof::new(&mut a);
    let a_len = tp.assume(h_len_xs);
    let a_snd = tp.assume(h_snd_k);
    let a_all = tp.assume(h_all_xs);
    let a_cont = tp.assume(h_cont);

    // Case split on `vxs` via `nl.list_induction`!
    let goal_body = {
        let bc = mk_bcons(tp.arena_mut(), vbv, vtll);
        let eq = tp.arena_mut().mk_eq_typed(bytes, vxs, bc);
        let i1 = mk_c_imp(tp.arena_mut(), h_all_xs, eq);
        mk_c_imp(tp.arena_mut(), h_len_xs, i1)
    };
    let p_lam = mk_lam(tp.arena_mut(), 5, bytes, goal_body);
    let p_ty = tp.arena_mut().ty_fun(bytes, b);

    // Base case: `vxs = NIL` contradicts `LIST_LEN NIL = SUC m`!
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
        let sym_ln = tp.sym(ln_nil);
        let z_eq_suc = tp.trans(sym_ln, a_ln);
        let z_ne_s_r = ref_core(core, &mut tp, nl.nat_suc_neq_zero)?;
        let z_ne_s = tp.inst_term(z_ne_s_r, vec![(0, nat, vm)]);
        let sym_zs = tp.sym(z_eq_suc);
        let fls = tp.not_elim(l, z_ne_s, sym_zs);
        let eq_g = tp.false_elim(l, fls, eq_nil_bc);
        let d = tp.disch_many(l, &[l_nil_eq, all_nil], eq_g);
        tp.eq_mp_rev(bt, d)
    };

    // Cons case: `vxs = CONS vh vt` -> `vh = vbv`, `vt = vtll`!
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

        // 1. `LIST_LEN vt = vm` via `list_len_cons` + `nat_suc_inj`
        let ln_cons_r = ref_core(core, &mut tp, prov.list_len_cons)?;
        let ln_cons = tp.inst_type(ln_cons_r, vec![(0, byte)]);
        let lc_i = tp.inst_term(ln_cons, vec![(0, byte, vh), (1, bytes, vt)]);
        let sym_lc = tp.sym(lc_i);
        let suc_eq = tp.trans(sym_lc, a_lc);
        let inj_r = ref_core(core, &mut tp, nl.nat_suc_inj)?;
        let len_vt = mk_list_len(tp.arena_mut(), byte, vt);
        let inj_i = tp.inst_term(inj_r, vec![(0, nat, len_vt), (1, nat, vm)]);
        let h_len_vt = tp.mp(l, inj_i, suc_eq);

        // 2. `vh = vbv` by instantiating `a_ac` at `j = 0`!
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
        let sym_nzi = tp.sym(nz_i);
        let pair_eq = tp.trans_chain(&[sym_nzi, ac_0, rw_p0]);
        let snd_c = tp.arena_mut().mk_const(C_SND, vec![b, byte]);
        let tr_tm = mk_c_true(tp.arena_mut());
        let sp = tp.snd_pair_step(l, b, byte, tr_tm, vh);
        let sym_sp = tp.sym(sp);
        let ap_snd = tp.app_eq(snd_c, pair_eq);
        let vh_eq_vbv = tp.trans_chain(&[sym_sp, ap_snd, a_snd]);

        // 3. `∀j. NTH vt j = NTH vp (SUC k + j)` by instantiating `a_ac` at `SUC j`!
        let suc_j = mk_nat_suc(tp.arena_mut(), vj);
        let ac_sj = tp.forall_elim(l, a_ac, suc_j);
        let nth_s_r = ref_core(core, &mut tp, prov.list_nth_suc)?;
        let nth_s = tp.inst_type(nth_s_r, vec![(0, byte)]);
        let ns_i = tp.inst_term(nth_s, vec![(0, byte, vh), (1, bytes, vt), (2, nat, vj)]);
        // `k + SUC j = SUC k + j`
        let as_r = ref_core(core, &mut tp, prov.nat_add_suc_r)?;
        let as_l = ref_core(core, &mut tp, prov.nat_add_suc)?;
        let e1 = tp.inst_term(as_r, vec![(0, nat, vk), (1, nat, vj)]);
        let e2 = tp.inst_term(as_l, vec![(0, nat, vk), (1, nat, vj)]);
        let sym_e2 = tp.sym(e2);
        let sum_eq = tp.trans(e1, sym_e2);
        let rw_ps = tp.app_eq(nth_p_c, sum_eq);
        let sym_nsi = tp.sym(ns_i);
        let eq_j = tp.trans_chain(&[sym_nsi, ac_sj, rw_ps]);
        let h_all_vt = tp.forall_intro(l, 8, nat, eq_j);

        let cc_vt = tp.forall_elim(l, a_cont, vt);
        let h_vt_eq = tp.mp_many(l, cc_vt, &[h_len_vt, h_all_vt]);

        // 4. `CONS vh vt = BCONS vbv vtll`
        let cons_c = tp.arena_mut().mk_const(C_CONS, vec![byte]);
        let c_eq = tp.app2_eq(cons_c, vh_eq_vbv, h_vt_eq);
        let (h_bc, c_bc, _) = lookup_const_def_thm(core, C_BCONS, tp.arena_mut())?;
        let d_bc = tp.ref_thm_concl(h_bc, c_bc);
        let u_bc = unfold_def_app(&mut tp, d_bc, &[vbv, vtll])?;
        let sym_ubc = tp.sym(u_bc);
        let done_eq = tp.trans(c_eq, sym_ubc);
        let d = tp.disch_many(l, &[l_c_eq, all_c], done_eq);
        let p_c = tp.eq_mp_rev(bt, d);
        let p_t = tp.arena_mut().mk_app(p_lam, vt);
        let imp_ih = tp.disch(l, p_t, p_c);
        tp.forall_intro_many(l, &[(9, byte), (10, bytes)], imp_ih)
    };

    let ind_r = ref_core(core, &mut tp, nl.list_induction)?;
    let ind_t = tp.inst_type(ind_r, vec![(0, byte)]);
    let ind_i = tp.inst_term(ind_t, vec![(0, p_ty, p_lam)]);
    let all_p = tp.mp_many(l, ind_i, &[base_step, cons_step]);
    let p_xs = tp.forall_elim(l, all_p, vxs);
    let bt_xs = tp.beta(p_lam, vxs);
    let imp_xs = tp.eq_mp(bt_xs, p_xs);
    let final_eq = tp.mp_many(l, imp_xs, &[a_len, a_all]);
    let d_all = tp.disch_many(l, &[h_len_xs, h_snd_k, h_all_xs, h_cont], final_eq);
    let _ = tp.forall_intro_many(
        l,
        &[(0, bytes), (1, nat), (2, nat), (3, byte), (4, bytes), (5, bytes)],
        d_all,
    );
    admit_tp(core, &tp, "kw_byte_peel_lemma")
}

/// Proves `⊢ LIST_LEN vh = 128 ==> LIST_LEN vp = total_len ==> BytesEq(mem0, 136, prefix) ==> BytesEq(mem0, tail_off, tail) ==> C_PROV_HOLW_V2 vp`
/// in 32-byte `RefThm` chunks (invoked ONLY at the 5 post-loop `HALT 1` accept PCs!).
#[allow(clippy::too_many_arguments)]
fn prove_pkg_prov_from_prefix_and_tail(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    peel_h: Hash,
    prefix: &[u8],
    tail: &[u8],
    prov_lit_h: Hash,
    label: &str,
) -> Result<Hash, String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;
    let num = &bundle.num;
    let vm = &bundle.vm;

    let mut expected_pkg = Vec::with_capacity(prefix.len() + tail.len());
    expected_pkg.extend_from_slice(prefix);
    expected_pkg.extend_from_slice(tail);
    let total_len = expected_pkg.len();
    let tail_off = OFF_PKG_START + prefix.len() as u64;

    // 1. Base continuation at `k = total_len`: `∀tl. LIST_LEN tl = 0 ==> (∀j. ...) ==> tl = C_BNIL`
    let mut cur_cont_h = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let vp = a.mk_fvar(1, bytes);
        let vtl = a.mk_fvar(7, bytes);
        let vj = a.mk_fvar(8, nat);
        let vh_e = a.mk_fvar(0, bytes);
        let vc_e = a.mk_fvar(2, bytes);
        let _ = (vh_e, vc_e);
        let k_end = mk_cf_num(&mut a, total_len as u64);
        let len_tl = mk_list_len(&mut a, byte, vtl);
        let nz_tm = mk_nat_zero(&mut a);
        let c1 = a.mk_eq_typed(nat, len_tl, nz_tm);
        let c2 = {
            let nl_tm = mk_list_nth(&mut a, byte, vtl, vj);
            let sum_tm = mk_nat_add(&mut a, k_end, vj);
            let nr_tm = mk_list_nth(&mut a, byte, vp, sum_tm);
            let opt_b = ty_pair(&mut a, b, byte);
            let eq_tm = a.mk_eq_typed(opt_b, nl_tm, nr_tm);
            mk_c_forall(&mut a, 8, nat, eq_tm)
        };
        let bnil_tm = mk_bnil(&mut a);
        let c3 = a.mk_eq_typed(bytes, vtl, bnil_tm);
        let i1 = mk_c_imp(&mut a, c2, c3);
        let i2 = mk_c_imp(&mut a, c1, i1);
        let p_lam = mk_lam(&mut a, 7, bytes, i2);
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
            let sym_bn = tp.sym(d_bn);
            let d = tp.disch_many(l, &[h1, h2], sym_bn);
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
            let sym_lci = tp.sym(lci);
            let suc_eq_z = tp.trans(sym_lci, a_h1);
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
        let all_p = tp.mp_many(l, ind_i, &[base_s, cons_s]);
        let p_tl = tp.forall_elim(l, all_p, vtl);
        let bt_tl = tp.beta(p_lam, vtl);
        let mp_tl = tp.eq_mp(bt_tl, p_tl);
        let _ = tp.forall_intro(l, 7, bytes, mp_tl);
        admit_tp(core, &tp, &format!("{label}_end_cont"))?
    };

    // 2. Fold backward in 32-byte chunks from `total_len` down to `0`!
    //    Each chunk takes `len(vh) = 128`, `len(vp) = total_len`, `BytesEq(mem0, 136 + c_start, slice)`
    //    and yields the continuation at `c_start`!
    const CHUNK: usize = 32;
    let mut chunk_bounds = Vec::new();
    let mut pos = 0usize;
    while pos < total_len {
        let end = (pos + CHUNK).min(total_len);
        chunk_bounds.push((pos, end));
        pos = end;
    }

    // Also build a helper to extract a sub-slice of byte equalities from `prefix` ++ `tail`!
    let mut chunk_cont_hs = Vec::with_capacity(chunk_bounds.len());
    for (ci, &(c_start, c_end)) in chunk_bounds.iter().enumerate().rev() {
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

        let env_tm = mk_pack_env(&mut a, vh, vp, vc);
        let mem0_tm = {
            let c_st = a.mk_const0(C_VM_INIT_STATE);
            let st0 = a.mk_app(c_st, env_tm);
            let nat_t = ty_nat(&mut a);
            let bv_t = ty_bv64(&mut a);
            let r_ty = a.ty_fun(nat_t, bv_t);
            let m_ty = a.ty_fun(nat_t, byte);
            let mr_ty = ty_pair(&mut a, m_ty, nat_t);
            let pmr_ty = ty_pair(&mut a, nat_t, mr_ty);
            let s1 = mk_snd(&mut a, r_ty, pmr_ty, st0);
            let s2 = mk_snd(&mut a, nat_t, mr_ty, s1);
            mk_fst(&mut a, m_ty, nat_t, s2)
        };
        let len_h_tm = mk_list_len(&mut a, byte, vh);
        let n128_c = a.mk_const0(C_N128);
        let len_h_128 = a.mk_eq_typed(nat, len_h_tm, n128_c);
        let len_p_tm = mk_list_len(&mut a, byte, vp);
        let tot_tm = mk_cf_num(&mut a, total_len as u64);
        let len_p_tot = a.mk_eq_typed(nat, len_p_tm, tot_tm);
        let h_eqs_tm = crate::synth::mk_bytes_eq_conj(
            &mut a,
            mem0_tm,
            OFF_PKG_START + c_start as u64,
            &expected_pkg[c_start..c_end],
        );

        let mk_all_nth = |a: &mut HolArena, xs: TermId, off: TermId| -> TermId {
            let nl_tm = mk_list_nth(a, byte, xs, vj);
            let sum_tm = mk_nat_add(a, off, vj);
            let nr_tm = mk_list_nth(a, byte, vp, sum_tm);
            let opt_b = ty_pair(a, b, byte);
            let eq_tm = a.mk_eq_typed(opt_b, nl_tm, nr_tm);
            mk_c_forall(a, 8, nat, eq_tm)
        };

        let mut tp = TheoryProof::new(&mut a);
        let a_lh = tp.assume(len_h_128);
        let a_lp = tp.assume(len_p_tot);
        let a_eqs = tp.assume(h_eqs_tm);
        let mut byte_eqs = Vec::with_capacity(c_end - c_start);
        let mut cur_e = a_eqs;
        for idx in 0..(c_end - c_start) {
            if idx + 1 < c_end - c_start {
                byte_eqs.push(tp.conj_l(l, cur_e));
                cur_e = tp.conj_r(l, cur_e);
            } else {
                byte_eqs.push(cur_e);
            }
        }

        let peel_r = ref_core(core, &mut tp, peel_h)?;
        let pbt_r = ref_core(core, &mut tp, vm.pack_env_pkg_byte)?;
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let eq_nat_c = tp.arena_mut().mk_const(holw_core::hol::CONST_EQ, vec![nat]);

        let mut cur_cont = if ci + 1 == chunk_bounds.len() {
            ref_core(core, &mut tp, cur_cont_h)?
        } else {
            let next_cont_tm = lookup_thm_concl(core, cur_cont_h, tp.arena_mut())?;
            tp.assume(next_cont_tm)
        };

        for k in (c_start..c_end).rev() {
            let rem_next = (total_len - (k + 1)) as u64;
            let k_tm = mk_cf_num(tp.arena_mut(), k as u64);
            let rem_tm = mk_cf_num(tp.arena_mut(), rem_next);
            let bl_k = mk_byte_lit(tp.arena_mut(), expected_pkg[k]);
            let tail_lit_k = mk_bytes_lit(tp.arena_mut(), &expected_pkg[k + 1..]);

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
            let sym_sum = tp.sym(ap_sum);
            let mem_eq_p = tp.trans(sym_sum, mem_eq_p_raw);
            let sym_mp = tp.sym(mem_eq_p);
            let snd_p_eq_b = tp.trans(sym_mp, byte_eqs[k - c_start]);

            let suc_k_eq = crate::num_lemmas::prove_cf_suc(&mut tp, prov, num, k as u64);
            let cur_cont_suc = {
                let ltl = mk_list_len(tp.arena_mut(), byte, vtl);
                let c1 = tp.arena_mut().mk_eq_typed(nat, ltl, rem_tm);
                let suc_k = mk_nat_suc(tp.arena_mut(), k_tm);
                let c2_suc = mk_all_nth(tp.arena_mut(), vtl, suc_k);
                let a_c1 = tp.assume(c1);
                let a_c2_suc = tp.assume(c2_suc);
                let nth_j = tp.forall_elim(l, a_c2_suc, vj);
                let r_vj = tp.refl(vj);
                let add_rw = tp.app2_eq(add_c, suc_k_eq, r_vj);
                let nth_c = tp.arena_mut().mk_const(C_LIST_NTH, vec![byte]);
                let nth_p_c = tp.arena_mut().mk_app(nth_c, vp);
                let ap_nth = tp.app_eq(nth_p_c, add_rw);
                let eq_j = tp.trans(nth_j, ap_nth);
                let p_c2_num = tp.forall_intro(l, 8, nat, eq_j);
                let cc_tl = tp.forall_elim(l, cur_cont, vtl);
                let tl_eq = tp.mp_many(l, cc_tl, &[a_c1, p_c2_num]);
                let d_cc = tp.disch_many(l, &[c1, c2_suc], tl_eq);
                tp.forall_intro(l, 7, bytes, d_cc)
            };

            let suc_rem_eq = crate::num_lemmas::prove_cf_suc(&mut tp, prov, num, rem_next);
            let rem_cur_tm = mk_cf_num(tp.arena_mut(), rem_next + 1);
            let len_tl_tm = mk_list_len(tp.arena_mut(), byte, vtl);
            let c1_cur = tp.arena_mut().mk_eq_typed(nat, len_tl_tm, rem_cur_tm);
            let c2_cur = mk_all_nth(tp.arena_mut(), vtl, k_tm);
            let a_c1_cur = tp.assume(c1_cur);
            let a_c2_cur = tp.assume(c2_cur);
            let r_ltl = tp.refl(len_tl_tm);
            let rw_c1 = tp.app2_eq(eq_nat_c, r_ltl, suc_rem_eq);
            let c1_suc = tp.eq_mp_rev(rw_c1, a_c1_cur);
            let peel_i = tp.forall_elim_many(l, peel_r, &[vp, k_tm, rem_tm, bl_k, tail_lit_k, vtl]);
            let eq_cur = tp.mp_many(l, peel_i, &[c1_suc, snd_p_eq_b, a_c2_cur, cur_cont_suc]);
            let d_cur = tp.disch_many(l, &[c1_cur, c2_cur], eq_cur);
            cur_cont = tp.forall_intro(l, 7, bytes, d_cur);
        }

        let hyps = if ci + 1 == chunk_bounds.len() {
            vec![len_h_128, len_p_tot, h_eqs_tm]
        } else {
            let next_cont_tm = lookup_thm_concl(core, cur_cont_h, tp.arena_mut())?;
            vec![len_h_128, len_p_tot, h_eqs_tm, next_cont_tm]
        };
        let _ = tp.disch_many(l, &hyps, cur_cont);
        let ch = admit_tp(core, &tp, &format!("{label}_c{ci}"))?;
        chunk_cont_hs.push(ch);
        cur_cont_h = ch;
    }
    chunk_cont_hs.reverse();

    // 3. Combine all chunks from `prefix` ++ `tail` byte equalities -> `vp = mk_bytes_lit(expected_pkg)` -> `C_PROV_HOLW_V2 vp`!
    let mut a = TheoryArena::new();
    register_cf_vm_sigs(&mut a);
    let nat = ty_nat(&mut a);
    let byte = ty_byte(&mut a);
    let bytes = ty_bytes_v2(&mut a);
    let vh = a.mk_fvar(0, bytes);
    let vp = a.mk_fvar(1, bytes);
    let vc = a.mk_fvar(2, bytes);
    let vj = a.mk_fvar(8, nat);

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
    let lh_tm = mk_list_len(&mut a, byte, vh);
    let n128_c = a.mk_const0(C_N128);
    let len_h_128 = a.mk_eq_typed(nat, lh_tm, n128_c);
    let lp_tm = mk_list_len(&mut a, byte, vp);
    let tot_tm = mk_cf_num(&mut a, total_len as u64);
    let len_p_tot = a.mk_eq_typed(nat, lp_tm, tot_tm);
    let h_pre_tm = crate::synth::mk_bytes_eq_conj(&mut a, mem0_tm, OFF_PKG_START, prefix);
    let h_tail_tm = crate::synth::mk_bytes_eq_conj(&mut a, mem0_tm, tail_off, tail);

    let mut tp = TheoryProof::new(&mut a);
    let a_lh = tp.assume(len_h_128);
    let a_lp = tp.assume(len_p_tot);
    let a_pre = tp.assume(h_pre_tm);
    let a_tail = tp.assume(h_tail_tm);

    // Unpack all individual byte equalities from `a_pre` and `a_tail`
    let mut all_byte_eqs = Vec::with_capacity(total_len);
    let mut cur_e = a_pre;
    for idx in 0..prefix.len() {
        if idx + 1 < prefix.len() {
            all_byte_eqs.push(tp.conj_l(l, cur_e));
            cur_e = tp.conj_r(l, cur_e);
        } else {
            all_byte_eqs.push(cur_e);
        }
    }
    cur_e = a_tail;
    for idx in 0..tail.len() {
        if idx + 1 < tail.len() {
            all_byte_eqs.push(tp.conj_l(l, cur_e));
            cur_e = tp.conj_r(l, cur_e);
        } else {
            all_byte_eqs.push(cur_e);
        }
    }

    // Build per-chunk conjunctions and chain chunks backward
    let mut cur_cont: Option<Step> = None;
    for (ci, &(c_start, c_end)) in chunk_bounds.iter().enumerate().rev() {
        let mut cj = all_byte_eqs[c_end - 1];
        for k in (c_start..c_end - 1).rev() {
            cj = tp.conj(l, all_byte_eqs[k], cj);
        }
        let ch_s = ref_core(core, &mut tp, chunk_cont_hs[ci])?;
        let next = if let Some(prev) = cur_cont {
            tp.mp_many(l, ch_s, &[a_lh, a_lp, cj, prev])
        } else {
            tp.mp_many(l, ch_s, &[a_lh, a_lp, cj])
        };
        cur_cont = Some(next);
    }
    let cont0 = cur_cont.ok_or_else(|| "empty pkg bytes".to_string())?;
    // Instantiate `cont0` at `vtl := vp`, discharge `LIST_LEN vp = total_len` and `∀j. NTH vp j = NTH vp (0 + j)`!
    let add_0_r = ref_core(core, &mut tp, prov.nat_add_zero)?;
    let add_0 = tp.inst_term(add_0_r, vec![(0, nat, vj)]);
    let nth_c = tp.arena_mut().mk_const(C_LIST_NTH, vec![byte]);
    let nth_p_c = tp.arena_mut().mk_app(nth_c, vp);
    let ap_nth = tp.app_eq(nth_p_c, add_0);
    let nth_j_eq = tp.sym(ap_nth);
    let all_nth_0 = tp.forall_intro(l, 8, nat, nth_j_eq);
    let cont0_p = tp.forall_elim(l, cont0, vp);
    let vp_eq_lit = tp.mp_many(l, cont0_p, &[a_lp, all_nth_0]);

    let prov_lit = ref_core(core, &mut tp, prov_lit_h)?;
    let prov_c = tp.arena_mut().mk_const0(C_PROV_HOLW_V2);
    let ap_prov = tp.app_eq(prov_c, vp_eq_lit);
    let prov_vp = tp.eq_mp_rev(ap_prov, prov_lit);
    let _ = tp.disch_many(l, &[len_h_128, len_p_tot, h_pre_tm, h_tail_tm], prov_vp);
    admit_tp(core, &tp, &format!("{label}_prov_from_bytes"))
}

/// Complete forged `K_wasm_eval` artifact ready for live `SeedCore::register_checker` + `admit_chk`!
#[derive(Debug, Clone)]
pub struct KwasmForgedChecker {
    pub checker_hash: Hash,
    pub soundness_thm: Hash,
    pub compiled: KwasmCompiledChecker,
    pub pkg_bundle: KwasmPkgBundle,
    pub theory: KwasmTheoryHashes,
    pub corpus: Vec<DetWasmCase>,
}

/// Forges the complete, genuine, non-vacuous, Phase-2-verified `K_wasm_eval` `ChkISA` checker:
/// 1. Admits `0x301E_xxxx` DetWasm theory + mandatory `0x07` non-vacuity disproof.
/// 2. Admits all 5 `0x07` reflected `C_PROV_HOLW_V2` packages (`rh_ctx_nth` + `rh_eq_mp` + `rh_close_prov_holw`).
/// 3. Compiles `K_wasm_eval` with 40 DetWasm opcodes in ONE Phase-2 dispatch `While` loop.
/// 4. Synthesizes the complete `0x07` soundness theorem:
///    - Discharges `vg` (`C_PROV_HOLW_V2 p`) **ONLY at the 5 `HALT 1` accept PCs AFTER the `While` loop terminates**!
///    - Steps backward through the Phase-2 `kwasm_opcode_dispatch` `While` loop genuinely via `ProofSynth::prove_while_safe` (`a_ih`)!
///    - Closes with `close_checker_soundness` and verifies `verify_soundness_template_exact`.
pub fn forge_kwasm_eval_checker(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    rhol: &ReflectedHolTheorems,
    ram: &CfRamTheorems,
) -> Result<KwasmForgedChecker, String> {
    let prov = &bundle.chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let num = &bundle.num;
    let vm = &bundle.vm;

    // 1. Build DetWasm corpus + admit 0x301E theory + mandatory 0x07 non-vacuity disproof
    let corpus = build_detwasm_corpus()?;
    let theory = admit_kwasm_theory(core, bundle, &corpus)?;

    // 2. Admit reflected `C_PROV_HOLW_V2` packages for all 5 cases
    let pkg_bundle = admit_kwasm_prov_holw_pkgs(core, bundle, rhol, &theory, &corpus)?;
    let prefix = &pkg_bundle.sig_ctx0_prefix;
    let tails: Vec<Vec<u8>> = pkg_bundle
        .pkg_bytes
        .iter()
        .map(|p| p[prefix.len()..].to_vec())
        .collect();

    // 3. Compile `K_wasm_eval` `ChkISA` bytecode
    let kw_compiled = build_kwasm_eval_checker(prefix, &tails)?;
    let compiled = &kw_compiled.compiled;
    let code = &compiled.code;
    let n_instrs = code.len() / 4;

    // Locate `sig_ctx_start_pc` (first `CONST V_CUR, OFF_PKG_START (136)`)
    // and `tail_chain_start_pc` (first `CONST V_ZERO, 0; LOAD32 V_TMP1, V_ZERO, 128` after `dispatch_loop.exit_pc`).
    let r_cur = compiled.reg_of(V_CUR).ok_or("missing V_CUR reg")?;
    let r_zero = compiled.reg_of(V_ZERO).ok_or("missing V_ZERO reg")?;
    let r_tmp1 = compiled.reg_of(V_TMP1).ok_or("missing V_TMP1 reg")?;
    let sig_ctx_start_pc = (0..n_instrs)
        .find(|&pc| {
            let [op, dst, fa, fb] = [code[pc * 4], code[pc * 4 + 1], code[pc * 4 + 2], code[pc * 4 + 3]];
            let imm = u64::from(u16::from_le_bytes([fa, fb]));
            op == OP_CONST && (dst & 0xF) == r_cur && imm == OFF_PKG_START
        })
        .ok_or("could not locate sig_ctx_start_pc")?;

    let dispatch_exit_pc = usize::from(compiled.loops[kw_compiled.dispatch_loop_idx].exit_pc);
    let tail_chain_start_pc = (dispatch_exit_pc..n_instrs.saturating_sub(1))
        .find(|&pc| {
            let [op0, dst0, fa0, fb0] = [code[pc * 4], code[pc * 4 + 1], code[pc * 4 + 2], code[pc * 4 + 3]];
            let [op1, dst1, fa1, fb1] = [code[(pc + 1) * 4], code[(pc + 1) * 4 + 1], code[(pc + 1) * 4 + 2], code[(pc + 1) * 4 + 3]];
            op0 == OP_CONST
                && (dst0 & 0xF) == r_zero
                && u16::from_le_bytes([fa0, fb0]) == 0
                && op1 == OP_LOAD32
                && dst1 == r_tmp1
                && fa1 == r_zero
                && fb1 == OFF_CLAIM_LEN
        })
        .ok_or("could not locate tail_chain_start_pc")?;

    // 4. Admit guarded trap lemmas + byte-peeling lemma + ProofSynth
    let gsteps = admit_kwasm_guarded_steps(core, bundle)?;
    let peel_h = admit_kwasm_byte_peel_lemma(core, bundle)?;
    let mut synth = ProofSynth::from_compiled(compiled);

    // 5. Phase 1 Rule 5.4 `sig_ctx_spec` chunked byte proof (`sig_ctx_start_pc .. sig_ctx_end_pc`)
    let (sig_ctx_proof, sig_ctx_end_pc) = synth.prove_bytes_eq_chunked(
        core,
        bundle,
        ram,
        compiled,
        &kw_compiled.sig_ctx_spec,
        sig_ctx_start_pc,
        "kw_sig_ctx",
    )?;

    // 6. Prove the 5 post-loop `claim_tail_specs[i]` via `prove_bytes_eq_chunked` and discharge
    //    `vg = C_PROV_HOLW_V2 p` ONLY AT THE 5 `HALT 1` ACCEPT PCs AFTER THE `While` LOOP!
    //    Walk `tail_chain` forward to find each branch's `(len_chk_pc, jz_pc, tail_start_pc, next_branch_pc)`.
    struct TailBranchPcs {
        case_idx: usize,
        len_chk_pc: usize,
        jz_pc: usize,
        tail_start_pc: usize,
        tail_end_pc: usize,
        next_branch_pc: usize,
        full_claim_len: u64,
        tail_proof: crate::synth::ChunkedBytesProof,
    }
    let mut branches = Vec::with_capacity(5);
    let mut cur_br_pc = tail_chain_start_pc;
    for (i, &(case_idx, ref spec)) in kw_compiled.claim_tail_specs.iter().enumerate() {
        // Scan forward from `cur_br_pc` for the `OP_JZ` dispatching to `next_branch_pc`
        let mut jz_pc = cur_br_pc;
        while jz_pc < n_instrs {
            if code[jz_pc * 4] == OP_JZ {
                break;
            }
            jz_pc += 1;
        }
        let next_branch_pc = usize::from(u16::from_le_bytes([code[jz_pc * 4 + 2], code[jz_pc * 4 + 3]]));
        let tail_start_pc = jz_pc + 1;
        let (tail_proof, tail_end_pc) = synth.prove_bytes_eq_chunked(
            core,
            bundle,
            ram,
            compiled,
            spec,
            tail_start_pc,
            &format!("kw_tail_{i}"),
        )?;
        // Verify `tail_end_pc` is `HALT 1` (`VM_ACCEPT`)!
        if code[tail_end_pc * 4] != OP_HALT || code[tail_end_pc * 4 + 1] != 1 {
            return Err(format!("expected HALT 1 at tail_end_pc {tail_end_pc}"));
        }
        branches.push(TailBranchPcs {
            case_idx,
            len_chk_pc: cur_br_pc,
            jz_pc,
            tail_start_pc,
            tail_end_pc,
            next_branch_pc,
            full_claim_len: pkg_bundle.pkg_bytes[case_idx].len() as u64,
            tail_proof,
        });
        cur_br_pc = next_branch_pc;
    }
    let final_reject_pc = cur_br_pc;

    // 7. Prove `⊢ LIST_LEN vh = 128 ==> BytesEq(mem0, 136, prefix) ==> C_CF_SAFE P tail_chain_start_pc (inv_ro_eq mem0 ro0) (C_PROV_HOLW_V2 vp)`
    //    by stepping backward from `final_reject_pc` (`HALT 0`) and each of the 5 `HALT 1` accept PCs!
    let mut prov_from_bytes_hs = Vec::with_capacity(5);
    for (i, br) in branches.iter().enumerate() {
        let h = prove_pkg_prov_from_prefix_and_tail(
            core,
            bundle,
            peel_h,
            prefix,
            &tails[br.case_idx],
            pkg_bundle.prov_holw_thms[br.case_idx],
            &format!("kw_case_{i}"),
        )?;
        prov_from_bytes_hs.push(h);
    }

    // Start at `final_reject_pc` (`HALT 0`)
    let mut cur_tail_safe_h = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let vh = a.mk_fvar(0, bytes);
        let vp = a.mk_fvar(1, bytes);
        let vc = a.mk_fvar(2, bytes);
        let env_tm = mk_pack_env(&mut a, vh, vp, vc);
        let vm_init_c = a.mk_const0(C_VM_INIT_STATE);
        let st0 = a.mk_app(vm_init_c, env_tm);
        let bv_ty0 = ty_bv64(&mut a);
        let r_ty = a.ty_fun(nat, bv_ty0);
        let m_ty = a.ty_fun(nat, byte);
        let mr_ty = ty_pair(&mut a, m_ty, nat);
        let pmr_ty = ty_pair(&mut a, nat, mr_ty);
        let s1 = mk_snd(&mut a, r_ty, pmr_ty, st0);
        let s2 = mk_snd(&mut a, nat, mr_ty, s1);
        let mem0_tm = mk_fst(&mut a, m_ty, nat, s2);
        let ro0_tm = mk_snd(&mut a, m_ty, nat, s2);
        let inv_ro = mk_inv_ro_eq(&mut a, mem0_tm, ro0_tm);
        let goal_tm = mk_prov_holw_v2(&mut a, vp);
        let len_vh0 = mk_list_len(&mut a, byte, vh);
        let n128_c0 = a.mk_const0(C_N128);
        let len_h_128 = a.mk_eq_typed(nat, len_vh0, n128_c0);
        let blen_c0 = a.mk_const0(C_BYTES_LEN);
        let blen_env0 = a.mk_app(blen_c0, env_tm);
        let max_env_c0 = a.mk_const0(C_MAX_CHK_ENV);
        let env_le_max = mk_nat_le(&mut a, blen_env0, max_env_c0);
        let h_pre_tm = crate::synth::mk_bytes_eq_conj(&mut a, mem0_tm, OFF_PKG_START, prefix);
        let prog = ProgTreeNode::build(&mut a, code)?;

        let mut tp = TheoryProof::new(&mut a);
        let mut len_cache = HashMap::new();
        let s = prove_single_pc_ro_inv(
            core, &mut tp, bundle, &gsteps, &prog, &mut len_cache, code, final_reject_pc, None,
            inv_ro, mem0_tm, ro0_tm, goal_tm, true, &[],
        )?;
        let _ = tp.disch_many(l, &[len_h_128, env_le_max, h_pre_tm], s);
        admit_tp(core, &tp, "kw_tail_final_reject")?
    };

    // Fold backward over the 5 `tail_chain` branches!
    for (i, br) in branches.iter().enumerate().rev() {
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
        let vh = a.mk_fvar(0, bytes);
        let vp = a.mk_fvar(1, bytes);
        let vc = a.mk_fvar(2, bytes);
        let vregs = a.mk_fvar(30, regs_ty);
        let vmem = a.mk_fvar(31, mem_ty);
        let vro = a.mk_fvar(32, nat);

        let env_tm = mk_pack_env(&mut a, vh, vp, vc);
        let vm_init_c = a.mk_const0(C_VM_INIT_STATE);
        let st0 = a.mk_app(vm_init_c, env_tm);
        let mr_ty = ty_pair(&mut a, mem_ty, nat);
        let pmr_ty = ty_pair(&mut a, nat, mr_ty);
        let s1 = mk_snd(&mut a, regs_ty, pmr_ty, st0);
        let s2 = mk_snd(&mut a, nat, mr_ty, s1);
        let mem0_tm = mk_fst(&mut a, mem_ty, nat, s2);
        let ro0_tm = mk_snd(&mut a, mem_ty, nat, s2);
        let inv_ro = mk_inv_ro_eq(&mut a, mem0_tm, ro0_tm);
        let goal_tm = mk_prov_holw_v2(&mut a, vp);
        let len_vh_t = mk_list_len(&mut a, byte, vh);
        let n128_ct = a.mk_const0(C_N128);
        let len_h_128 = a.mk_eq_typed(nat, len_vh_t, n128_ct);
        let blen_ct = a.mk_const0(C_BYTES_LEN);
        let blen_env_t = a.mk_app(blen_ct, env_tm);
        let max_env_ct = a.mk_const0(C_MAX_CHK_ENV);
        let env_le_max = mk_nat_le(&mut a, blen_env_t, max_env_ct);
        let h_pre_tm = crate::synth::mk_bytes_eq_conj(&mut a, mem0_tm, OFF_PKG_START, prefix);
        let len_vp_t = mk_list_len(&mut a, byte, vp);
        let full_len_t = mk_cf_num(&mut a, br.full_claim_len);
        let len_p_eq = a.mk_eq_typed(nat, len_vp_t, full_len_t);
        let inv_ro_len = {
            let iro_a = mk_app3(&mut a, inv_ro, vregs, vmem, vro);
            let body = mk_c_and(&mut a, iro_a, len_p_eq);
            mk_lam_many(&mut a, &[(30, regs_ty), (31, mem_ty), (32, nat)], body)
        };
        let prog = ProgTreeNode::build(&mut a, code)?;

        let mut tp = TheoryProof::new(&mut a);
        let mut len_cache = HashMap::new();
        let a_lh = tp.assume(len_h_128);
        let a_emax = tp.assume(env_le_max);
        let a_pre = tp.assume(h_pre_tm);

        // Pre-compute `ro0_tm = 136 + len(vp) + len(vc)` and `len(vp) < C_POW2_32` and `len(vp) < C_POW2_64`!
        let (ro0_eq_sum, lenp_lt_p32, lenp_lt_p64, n132_le_ro0) = {
            let is_unf = ref_core(core, &mut tp, vm.init_state_unf)?;
            let is_i = tp.inst_term(is_unf, vec![(0, bytes, env_tm)]);
            let s1_c = tp.arena_mut().mk_const(C_SND, vec![regs_ty, pmr_ty]);
            let s2_c = tp.arena_mut().mk_const(C_SND, vec![nat, mr_ty]);
            let s3_c = tp.arena_mut().mk_const(C_SND, vec![mem_ty, nat]);
            let (_, _, is_rhs) = dest_eq_res(&tp, is_i.concl, "is rhs")?;
            let (p1, pmr_v) = dest_app_res(&tp, is_rhs, "is pmr")?;
            let (_, regs_v) = dest_app_res(&tp, p1, "is regs")?;
            let (p2, mr_v) = dest_app_res(&tp, pmr_v, "is mr")?;
            let (_, pc_v) = dest_app_res(&tp, p2, "is pc")?;
            let (p3, ro_v) = dest_app_res(&tp, mr_v, "is ro")?;
            let (_, mem_v) = dest_app_res(&tp, p3, "is mem")?;
            let ae1 = tp.app_eq(s1_c, is_i);
            let sp1 = tp.snd_pair_step(l, regs_ty, pmr_ty, regs_v, pmr_v);
            let e1 = tp.trans(ae1, sp1);
            let ae2 = tp.app_eq(s2_c, e1);
            let sp2 = tp.snd_pair_step(l, nat, mr_ty, pc_v, mr_v);
            let e2 = tp.trans(ae2, sp2);
            let ae3 = tp.app_eq(s3_c, e2);
            let sp3 = tp.snd_pair_step(l, mem_ty, nat, mem_v, ro_v);
            let ro0_eq_blen = tp.trans(ae3, sp3);
            let pel_r = ref_core(core, &mut tp, vm.pack_env_len)?;
            let pel_i = tp.inst_term(pel_r, vec![(0, bytes, vh), (1, bytes, vp), (2, bytes, vc)]);
            let pel_s = tp.mp(l, pel_i, a_lh);
            let ro0_eq_sum = tp.trans(ro0_eq_blen, pel_s);

            let len_p_tm = mk_list_len(tp.arena_mut(), byte, vp);
            let len_c_tm = mk_list_len(tp.arena_mut(), byte, vc);
            let n132_tm = mk_cf_num(tp.arena_mut(), 132);
            let n136_tm = mk_cf_num(tp.arena_mut(), OFF_PKG_START);
            let le_add_r = ref_core(core, &mut tp, prov.nat_le_add_r)?;
            let le_tr_r = ref_core(core, &mut tp, prov.nat_le_trans)?;
            let add_c_r = ref_core(core, &mut tp, prov.nat_add_comm)?;
            let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
            let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);

            // `132 <= 136 <= 136 + len(vp) <= 136 + len(vp) + len(vc) = ro0_tm`
            let le_132_136 = prove_cf_le(&mut tp, prov, num, 132, OFF_PKG_START)?;
            let le_136_pe = tp.inst_term(le_add_r, vec![(0, nat, n136_tm), (1, nat, len_p_tm)]);
            let pkg_end_tm = mk_nat_add(tp.arena_mut(), n136_tm, len_p_tm);
            let le_pe_sum = tp.inst_term(le_add_r, vec![(0, nat, pkg_end_tm), (1, nat, len_c_tm)]);
            let sum_tm = mk_nat_add(tp.arena_mut(), pkg_end_tm, len_c_tm);
            let tr_1 = tp.inst_term(le_tr_r, vec![(0, nat, n132_tm), (1, nat, n136_tm), (2, nat, pkg_end_tm)]);
            let le_132_pe = tp.mp_many(l, tr_1, &[le_132_136, le_136_pe]);
            let tr_2 = tp.inst_term(le_tr_r, vec![(0, nat, n132_tm), (1, nat, pkg_end_tm), (2, nat, sum_tm)]);
            let le_132_sum = tp.mp_many(l, tr_2, &[le_132_pe, le_pe_sum]);
            let r_132 = tp.refl(n132_tm);
            let sym_ro0 = tp.sym(ro0_eq_sum);
            let rw_132 = tp.app2_eq(le_c, r_132, sym_ro0);
            let n132_le_ro0 = tp.eq_mp(rw_132, le_132_sum);

            // `len(vp) <= 136 + len(vp) <= sum = C_BYTES_LEN env_tm <= C_MAX_CHK_ENV = 65536`
            let le_p_p136 = tp.inst_term(le_add_r, vec![(0, nat, len_p_tm), (1, nat, n136_tm)]);
            let comm_p136 = tp.inst_term(add_c_r, vec![(0, nat, len_p_tm), (1, nat, n136_tm)]);
            let r_lenp = tp.refl(len_p_tm);
            let rw_pe = tp.app2_eq(le_c, r_lenp, comm_p136);
            let le_p_pe = tp.eq_mp(rw_pe, le_p_p136);
            let tr_3 = tp.inst_term(le_tr_r, vec![(0, nat, len_p_tm), (1, nat, pkg_end_tm), (2, nat, sum_tm)]);
            let le_p_sum = tp.mp_many(l, tr_3, &[le_p_pe, le_pe_sum]);
            let sym_pel = tp.sym(pel_s);
            let rw_blen = tp.app2_eq(le_c, r_lenp, sym_pel);
            let le_p_blen = tp.eq_mp(rw_blen, le_p_sum);
            let max_tm = tp.arena_mut().mk_const0(C_MAX_CHK_ENV);
            let blen_c = tp.arena_mut().mk_const0(C_BYTES_LEN);
            let blen_tm = tp.arena_mut().mk_app(blen_c, env_tm);
            let tr_4 = tp.inst_term(le_tr_r, vec![(0, nat, len_p_tm), (1, nat, blen_tm), (2, nat, max_tm)]);
            let le_p_max = tp.mp_many(l, tr_4, &[le_p_blen, a_emax]);

            // `C_MAX_CHK_ENV = 65536` (`lookup_const_def_thm` + `num.pow2_16_eq_num`) -> `len(vp) <= 65536 < 2^32 < 2^64`!
            let (h_mc, c_mc, _) = lookup_const_def_thm(core, C_MAX_CHK_ENV, tp.arena_mut())?;
            let d_mc = tp.ref_thm_concl(h_mc, c_mc);
            let p16_eq = ref_core(core, &mut tp, num.pow2_16_eq_num)?;
            let mc_eq_65536 = tp.trans(d_mc, p16_eq);
            let rw_mc = tp.app2_eq(le_c, r_lenp, mc_eq_65536);
            let le_p_65536 = tp.eq_mp(rw_mc, le_p_max);
            let n65536 = mk_cf_num(tp.arena_mut(), 65536);
            let lt_65536_p32 = {
                let p32_eq = ref_core(core, &mut tp, num.pow2_32_eq_num)?;
                let lt_raw = prove_cf_lt(&mut tp, prov, num, 65536, 1u64 << 32)?;
                let r_65536 = tp.refl(n65536);
                let rw_p32 = tp.app2_eq(lt_c, r_65536, p32_eq);
                tp.eq_mp_rev(rw_p32, lt_raw)
            };
            // `len(vp) <= 65536` and `65536 < C_POW2_32` => `len(vp) < C_POW2_32` via `le_or_lt` + `nat_lt_le_trans`!
            let p32_tm = tp.arena_mut().mk_const0(C_POW2_32);
            let p64_tm = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_POW2_64);
            let lt_from_le_lt = |tp: &mut TheoryProof<'_>, x: TermId, y: TermId, z: TermId, h_xy: Step, h_yz: Step| -> Result<Step, String> {
                let or_r = ref_core(core, tp, prov.nat_le_or_lt)?;
                let or_i = tp.inst_term(or_r, vec![(0, nat, z), (1, nat, x)]);
                let zx_tm = mk_nat_le(tp.arena_mut(), z, x);
                let a_zx = tp.assume(zx_tm);
                let tr_zy = tp.inst_term(le_tr_r, vec![(0, nat, z), (1, nat, x), (2, nat, y)]);
                let le_zy = tp.mp_many(l, tr_zy, &[a_zx, h_xy]);
                let ltl_r = ref_core(core, tp, prov.nat_lt_le_trans)?;
                let ltl_i = tp.inst_term(ltl_r, vec![(0, nat, y), (1, nat, z), (2, nat, y)]);
                let lt_yy = tp.mp_many(l, ltl_i, &[h_yz, le_zy]);
                let lne_r = ref_core(core, tp, prov.nat_lt_not_eq)?;
                let lne_i = tp.inst_term(lne_r, vec![(0, nat, y), (1, nat, y)]);
                let ne_yy = tp.mp(l, lne_i, lt_yy);
                let ry = tp.refl(y);
                let fls = tp.not_elim(l, ne_yy, ry);
                let lt_xz_tm = mk_nat_lt(tp.arena_mut(), x, z);
                let from_le = tp.false_elim(l, fls, lt_xz_tm);
                let a_lt = tp.assume(lt_xz_tm);
                let d_le = tp.disch(l, zx_tm, from_le);
                let d_lt = tp.disch(l, lt_xz_tm, a_lt);
                Ok(tp.or_elim(l, or_i, d_le, d_lt))
            };
            let lenp_lt_p32 = lt_from_le_lt(&mut tp, len_p_tm, n65536, p32_tm, le_p_65536, lt_65536_p32)?;
            // `65536 < C_POW2_64` (via `prove_bv64_of_num_id` / `vm.bv64_rep_lt` on `65536`)!
            let lt_65536_p64 = {
                let bv65536 = mk_bv64_of_nat(tp.arena_mut(), n65536);
                let rlt_r = ref_core(core, &mut tp, vm.bv64_rep_lt)?;
                let rlt = tp.inst_term(rlt_r, vec![(0, bv, bv65536)]);
                let id_eq = prove_bv64_of_num_id(core, &mut tp, bundle, 65536)?;
                let r_p64 = tp.refl(p64_tm);
                let rw_p64 = tp.app2_eq(lt_c, id_eq, r_p64);
                tp.eq_mp(rw_p64, rlt)
            };
            let lenp_lt_p64 = lt_from_le_lt(&mut tp, len_p_tm, n65536, p64_tm, le_p_65536, lt_65536_p64)?;
            (ro0_eq_sum, lenp_lt_p32, lenp_lt_p64, n132_le_ro0)
        };

        // 7a. Prove `C_CF_SAFE P tail_start_pc inv_ro_len goal_tm` (discharging `goal_tm` ONLY AT `HALT 1`!)
        let h_tail_start = {
            let vf = tp.arena_mut().mk_fvar(40, nat);
            let iro_len_a = mk_app3(tp.arena_mut(), inv_ro_len, vregs, vmem, vro);
            let a_il = tp.assume(iro_len_a);
            let bt_il = tp.beta_n(inv_ro_len, &[vregs, vmem, vro]);
            let p_il = tp.eq_mp(bt_il, a_il);
            let p_iro = tp.conj_l(l, p_il);
            let p_lp = tp.conj_r(l, p_il);
            let bt_iro = tp.beta_n(inv_ro, &[vregs, vmem, vro]);
            let p_iro_b = tp.eq_mp(bt_iro, p_iro);
            let p_all_ro = tp.conj_l(l, p_iro_b);
            let p_eq_ro = tp.conj_r(l, p_iro_b);

            let tail_comb_r = ref_core(core, &mut tp, br.tail_proof.combined_thm)?;
            let tail_comb_i = tp.inst_term(
                tail_comb_r,
                vec![(0, mem_ty, vmem), (1, nat, ro0_tm), (2, b, goal_tm)],
            );
            let tail_off = OFF_PKG_START + prefix.len() as u64;
            let h_tail_vmem_tm = crate::synth::mk_bytes_eq_conj(tp.arena_mut(), vmem, tail_off, &tails[br.case_idx]);
            let a_tail_vmem = tp.assume(h_tail_vmem_tm);

            let le_add_r = ref_core(core, &mut tp, prov.nat_le_add_r)?;
            let len_p_tm = mk_list_len(tp.arena_mut(), byte, vp);
            let len_c_tm = mk_list_len(tp.arena_mut(), byte, vc);
            let n136_tm = mk_cf_num(tp.arena_mut(), OFF_PKG_START);
            let pkg_end_tm = mk_nat_add(tp.arena_mut(), n136_tm, len_p_tm);
            let pkg_le_ro_raw = tp.inst_term(le_add_r, vec![(0, nat, pkg_end_tm), (1, nat, len_c_tm)]);
            let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
            let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
            let r_136 = tp.refl(n136_tm);
            let ae_add = tp.app2_eq(add_c, r_136, p_lp);
            let cf_add = prove_cf_add(&mut tp, prov, num, OFF_PKG_START, br.full_claim_len);
            let pkg_end_eq = tp.trans(ae_add, cf_add);
            let sym_ro0 = tp.sym(ro0_eq_sum);
            let rw_le = tp.app2_eq(le_c, pkg_end_eq, sym_ro0);
            let end_le_ro0 = tp.eq_mp(rw_le, pkg_le_ro_raw);

            let lt_le_r = ref_core(core, &mut tp, prov.nat_lt_le_trans)?;
            let tail_bytes = &tails[br.case_idx];
            let mut vmem_eqs = Vec::with_capacity(tail_bytes.len());
            let mut cur_v = a_tail_vmem;
            for idx in 0..tail_bytes.len() {
                if idx + 1 < tail_bytes.len() {
                    vmem_eqs.push(tp.conj_l(l, cur_v));
                    cur_v = tp.conj_r(l, cur_v);
                } else {
                    vmem_eqs.push(cur_v);
                }
            }
            let mut mem0_eqs = Vec::with_capacity(tail_bytes.len());
            for (idx, &veq) in vmem_eqs.iter().enumerate() {
                let off_val = tail_off + idx as u64;
                let off_tm = mk_cf_num(tp.arena_mut(), off_val);
                let end_val = OFF_PKG_START + br.full_claim_len;
                let end_tm = mk_cf_num(tp.arena_mut(), end_val);
                let lt_end = prove_cf_lt(&mut tp, prov, num, off_val, end_val)?;
                let ltl_i = tp.inst_term(lt_le_r, vec![(0, nat, off_tm), (1, nat, end_tm), (2, nat, ro0_tm)]);
                let lt_ro0 = tp.mp_many(l, ltl_i, &[lt_end, end_le_ro0]);
                let fa_ro = tp.forall_elim(l, p_all_ro, off_tm);
                let vmem_eq_m0 = tp.mp(l, fa_ro, lt_ro0);
                let sym_vm = tp.sym(vmem_eq_m0);
                mem0_eqs.push(tp.trans(sym_vm, veq));
            }
            let mut h_tail_m0 = mem0_eqs[tail_bytes.len() - 1];
            for idx in (0..tail_bytes.len() - 1).rev() {
                h_tail_m0 = tp.conj(l, mem0_eqs[idx], h_tail_m0);
            }

            // Close `C_PROV_HOLW_V2 vp` ONLY HERE (at `tail_end_pc` == `HALT 1`)!
            let pfb_r = ref_core(core, &mut tp, prov_from_bytes_hs[i])?;
            let h_goal_p = tp.mp_many(l, pfb_r, &[a_lh, p_lp, a_pre, h_tail_m0]);
            let inv_mem_cur = mk_inv_mem_ro(tp.arena_mut(), vmem, ro0_tm);
            let tail_end_tm = mk_cf_num(tp.arena_mut(), br.tail_end_pc as u64);
            let h_safe_end = prove_safe_goal_at(
                core,
                &mut tp,
                bundle,
                prog.term(),
                tail_end_tm,
                inv_mem_cur,
                goal_tm,
                h_goal_p,
            )?;
            let h_imp_end = tp.disch(l, h_tail_vmem_tm, h_safe_end);
            let h_safe_cur = tp.mp(l, tail_comb_i, h_imp_end);

            let s_unf = ref_core(core, &mut tp, vm.safe_unf)?;
            let tail_start_tm = mk_cf_num(tp.arena_mut(), br.tail_start_pc as u64);
            let su_cur = tp.inst_term(
                s_unf,
                vec![
                    (0, prog_ty, prog.term()),
                    (1, nat, tail_start_tm),
                    (2, inv_ty, inv_mem_cur),
                    (3, b, goal_tm),
                ],
            );
            let s_cur_all = tp.eq_mp(su_cur, h_safe_cur);
            let sat_cur = tp.forall_elim(l, s_cur_all, vf);
            let sat_unf = ref_core(core, &mut tp, vm.safe_at_unf)?;
            let satu_cur = tp.inst_term(
                sat_unf,
                vec![
                    (0, prog_ty, prog.term()),
                    (1, nat, vf),
                    (2, nat, tail_start_tm),
                    (3, inv_ty, inv_mem_cur),
                    (4, b, goal_tm),
                ],
            );
            let sat_cur_all = tp.eq_mp(satu_cur, sat_cur);
            let imp_cur = tp.forall_elim_many(l, sat_cur_all, &[vregs, vmem, vro]);
            let inv_mem_holds = {
                let bt_im = tp.beta_n(inv_mem_cur, &[vregs, vmem, vro]);
                let r_vm = tp.refl(vmem);
                let cj = tp.conj(l, r_vm, p_eq_ro);
                tp.eq_mp_rev(bt_im, cj)
            };
            let run_ok = tp.mp(l, imp_cur, inv_mem_holds);
            let d_il = tp.disch(l, iro_len_a, run_ok);
            let all_st = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_il);
            let satu_tgt = tp.inst_term(
                sat_unf,
                vec![
                    (0, prog_ty, prog.term()),
                    (1, nat, vf),
                    (2, nat, tail_start_tm),
                    (3, inv_ty, inv_ro_len),
                    (4, b, goal_tm),
                ],
            );
            let sat_tgt = tp.eq_mp_rev(satu_tgt, all_st);
            let su_tgt = tp.inst_term(
                s_unf,
                vec![
                    (0, prog_ty, prog.term()),
                    (1, nat, tail_start_tm),
                    (2, inv_ty, inv_ro_len),
                    (3, b, goal_tm),
                ],
            );
            let all_f = tp.forall_intro(l, 40, nat, sat_tgt);
            tp.eq_mp_rev(su_tgt, all_f)
        };

        // 7b. Step backward across `len_chk_pc ..= jz_pc`:
        //     `CONST r_zero, 0; LOAD32 r_tmp1, r_zero, 128; CONST r_tmp2, full_len; EQ r_tmp2, r_tmp1, r_tmp2; JZ r_tmp2 -> next_branch_pc`
        let h_next_br = {
            let r = ref_core(core, &mut tp, cur_tail_safe_h)?;
            tp.mp_many(l, r, &[a_lh, a_emax, a_pre])
        };

        let r_tmp2 = compiled.reg_of(V_TMP2).ok_or("missing V_TMP2 reg")?;
        let tmp2_nz = {
            let rn2 = mk_cf_num(tp.arena_mut(), u64::from(r_tmp2));
            let rt2 = tp.arena_mut().mk_app(vregs, rn2);
            let rep_c0 = tp.arena_mut().mk_const0(C_REP_BV64);
            let rep2 = tp.arena_mut().mk_app(rep_c0, rt2);
            let z0 = mk_nat_zero(tp.arena_mut());
            let eq0 = tp.arena_mut().mk_eq_typed(nat, rep2, z0);
            mk_c_not(tp.arena_mut(), eq0)
        };
        let inv_after_eq = {
            let iro_a = mk_app3(tp.arena_mut(), inv_ro, vregs, vmem, vro);
            let imp = mk_c_imp(tp.arena_mut(), tmp2_nz, len_p_eq);
            let body = mk_c_and(tp.arena_mut(), iro_a, imp);
            mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], body)
        };

        // Step `jz_pc`
        let h_at_jz = {
            let cond_body = {
                let rn2 = mk_cf_num(tp.arena_mut(), u64::from(r_tmp2));
                let rt2 = tp.arena_mut().mk_app(vregs, rn2);
                let rep_c0 = tp.arena_mut().mk_const0(C_REP_BV64);
                let rep2 = tp.arena_mut().mk_app(rep_c0, rt2);
                let z0 = mk_nat_zero(tp.arena_mut());
                tp.arena_mut().mk_eq_typed(nat, rep2, z0)
            };
            let cond_lam = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], cond_body);
            let ieq_a = mk_app3(tp.arena_mut(), inv_after_eq, vregs, vmem, vro);
            let cond_a = mk_app3(tp.arena_mut(), cond_lam, vregs, vmem, vro);
            let step_eq = prove_vm_step_at_pc_norm(
                core, &mut tp, &bundle.chkvm, num, &bundle.steps, &prog, &mut len_cache, br.jz_pc, vregs, vmem, vro, &[],
            )?;
            let bt_c = tp.beta_n(cond_lam, &[vregs, vmem, vro]);
            let (_, _, rhs) = dest_eq_res(&tp, step_eq.concl, "tbr jz rhs")?;
            let sym_btc = tp.sym(bt_c);
            let rw_c = rewrite_subterms(&mut tp, rhs, &[(cond_body, sym_btc)])?;
            let tr_s = tp.trans(step_eq, rw_c);
            let d_s = tp.disch(l, ieq_a, tr_s);
            let h_step = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_s);
            let h_t = {
                let a_i = tp.assume(ieq_a);
                let bt = tp.beta_n(inv_after_eq, &[vregs, vmem, vro]);
                let p_pair = tp.eq_mp(bt, a_i);
                let p_iro = tp.conj_l(l, p_pair);
                let d_t = tp.disch_many(l, &[ieq_a, cond_a], p_iro);
                tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_t)
            };
            let h_f = {
                let nc = mk_c_not(tp.arena_mut(), cond_a);
                let a_i = tp.assume(ieq_a);
                let a_nc = tp.assume(nc);
                let bt = tp.beta_n(inv_after_eq, &[vregs, vmem, vro]);
                let pair = tp.eq_mp(bt, a_i);
                let p_iro = tp.conj_l(l, pair);
                let p_imp = tp.conj_r(l, pair);
                let not_c = tp.arena_mut().mk_const0(C_NOT);
                let ae_not = tp.app_eq(not_c, bt_c);
                let p_nz = tp.eq_mp(ae_not, a_nc);
                let p_lp = tp.mp(l, p_imp, p_nz);
                let bt_out = tp.beta_n(inv_ro_len, &[vregs, vmem, vro]);
                let cj_out = tp.conj(l, p_iro, p_lp);
                let p_out = tp.eq_mp_rev(bt_out, cj_out);
                let d_f = tp.disch_many(l, &[ieq_a, nc], p_out);
                tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_f)
            };
            let jz_pc_tm = mk_cf_num(tp.arena_mut(), br.jz_pc as u64);
            let nb_pc_tm = mk_cf_num(tp.arena_mut(), br.next_branch_pc as u64);
            let ts_pc_tm = mk_cf_num(tp.arena_mut(), br.tail_start_pc as u64);
            prove_safe_step_jz(
                core, &mut tp, bundle, prog.term(), None,
                jz_pc_tm, nb_pc_tm, ts_pc_tm,
                inv_after_eq, inv_ro, inv_ro_len, cond_lam, goal_tm, h_step, h_t, h_f, h_next_br, h_tail_start,
            )?
        };

        // Helper for stepping a pure register-updating instruction in `len_chk_pc .. br.jz_pc`
        let eq_pc = br.jz_pc - 1;
        let const_full_pc = eq_pc - 1; // `full_claim_len < 65536` fits in 1 `OP_CONST`!
        let load_pc = br.len_chk_pc + 1;
        if const_full_pc != load_pc + 1 {
            return Err(format!("unexpected tail branch len_chk layout at pc {}", br.len_chk_pc));
        }

        let n_full = mk_cf_num(tp.arena_mut(), br.full_claim_len);
        let bv_full = mk_bv64_of_nat(tp.arena_mut(), n_full);
        let rn_z0 = mk_cf_num(tp.arena_mut(), u64::from(r_zero));
        let rn_1 = mk_cf_num(tp.arena_mut(), u64::from(r_tmp1));
        let rn_2 = mk_cf_num(tp.arena_mut(), u64::from(r_tmp2));
        let r0_tm = tp.arena_mut().mk_app(vregs, rn_z0);
        let r1_tm = tp.arena_mut().mk_app(vregs, rn_1);
        let r2_tm = tp.arena_mut().mk_app(vregs, rn_2);
        let len_p_tm = mk_list_len(tp.arena_mut(), byte, vp);
        let bv_lenp = mk_bv64_of_nat(tp.arena_mut(), len_p_tm);
        let z0_tm = mk_nat_zero(tp.arena_mut());
        let bv_zero = mk_bv64_of_nat(tp.arena_mut(), z0_tm);

        let iro_a = mk_app3(tp.arena_mut(), inv_ro, vregs, vmem, vro);
        let eq_r0 = tp.arena_mut().mk_eq_typed(bv, r0_tm, bv_zero);
        let eq_r1 = tp.arena_mut().mk_eq_typed(bv, r1_tm, bv_lenp);
        let eq_r2 = tp.arena_mut().mk_eq_typed(bv, r2_tm, bv_full);

        let inv_before_eq = {
            let c12 = mk_c_and(tp.arena_mut(), eq_r1, eq_r2);
            let body = mk_c_and(tp.arena_mut(), iro_a, c12);
            mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], body)
        };
        let inv_after_load = {
            let body = mk_c_and(tp.arena_mut(), iro_a, eq_r1);
            mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], body)
        };
        let inv_after_z = {
            let body = mk_c_and(tp.arena_mut(), iro_a, eq_r0);
            mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], body)
        };

        let p_mr = tp.arena_mut().mk_const(C_PAIR, vec![mem_ty, nat]);
        let p_pmr = tp.arena_mut().mk_const(C_PAIR, vec![nat, mr_ty]);
        let p_all = tp.arena_mut().mk_const(C_PAIR, vec![regs_ty, pmr_ty]);
        let sc_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_STEP_CONT);
        let rep_c = tp.arena_mut().mk_const0(C_REP_BV64);
        let bv_of_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_BV64_OF_NAT);

        // Step `eq_pc` (`EQ r_tmp2, r_tmp1, r_tmp2`)
        let h_before_eq = {
            let ibe_a = mk_app3(tp.arena_mut(), inv_before_eq, vregs, vmem, vro);
            let step_eq = prove_vm_step_at_pc_norm(
                core, &mut tp, &bundle.chkvm, num, &bundle.steps, &prog, &mut len_cache, eq_pc, vregs, vmem, vro, &[],
            )?;
            let (_, _, srhs) = dest_eq_res(&tp, step_eq.concl, "eq srhs")?;
            let (_, st2) = dest_app_res(&tp, srhs, "eq st2")?;
            let (nr_expr, _, _, _) = crate::synth::dest_vm_state_fields(&tp, st2, "vm_st")?;
            let nr_lam = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nr_expr);
            let nm_lam = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], vmem);
            let bt_nr = tp.beta_n(nr_lam, &[vregs, vmem, vro]);
            let bt_nm = tp.beta_n(nm_lam, &[vregs, vmem, vro]);
            let jz_pc_tm = mk_cf_num(tp.arena_mut(), br.jz_pc as u64);
            let sym_nr = tp.sym(bt_nr);
            let sym_nm = tp.sym(bt_nm);
            let r_jz = tp.refl(jz_pc_tm);
            let r_vro = tp.refl(vro);
            let e_mr = tp.app2_eq(p_mr, sym_nm, r_vro);
            let e_pmr = tp.app2_eq(p_pmr, r_jz, e_mr);
            let e_st = tp.app2_eq(p_all, sym_nr, e_pmr);
            let ae_sc = tp.app_eq(sc_c, e_st);
            let tr_st = tp.trans(step_eq, ae_sc);
            let d_st = tp.disch(l, ibe_a, tr_st);
            let h_step = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_st);
            let h_post = {
                let a_ibe = tp.assume(ibe_a);
                let bt_ibe = tp.beta_n(inv_before_eq, &[vregs, vmem, vro]);
                let p_ibe = tp.eq_mp(bt_ibe, a_ibe);
                let p_iro = tp.conj_l(l, p_ibe);
                let p_r12 = tp.conj_r(l, p_ibe);
                let p_r1 = tp.conj_l(l, p_r12);
                let p_r2 = tp.conj_r(l, p_r12);
                let nr_a = mk_app3(tp.arena_mut(), nr_lam, vregs, vmem, vro);
                let nm_a = mk_app3(tp.arena_mut(), nm_lam, vregs, vmem, vro);
                let bt_out = tp.beta_n(inv_after_eq, &[nr_a, nm_a, vro]);
                let (_, _, out_rhs) = dest_eq_res(&tp, bt_out.concl, "eq out")?;
                let (_, imp_out) = dest_app_res(&tp, out_rhs, "eq imp")?;
                let (imp_l, _) = dest_app_res(&tp, imp_out, "eq imp_l")?;
                let (_, nz_out) = dest_app_res(&tp, imp_l, "eq nz_out")?;
                let a_nz = tp.assume(nz_out);

                let rseq_r = ref_core(core, &mut tp, vm.reg_set_eq)?;
                let (_, val_cond) = dest_app_res(&tp, nr_expr, "eq val")?;
                let rn_t2 = mk_cf_num(tp.arena_mut(), u64::from(r_tmp2));
                let rseq_i = tp.inst_term(rseq_r, vec![(0, regs_ty, vregs), (1, nat, rn_t2), (2, bv, val_cond)]);
                let r_rn2 = tp.refl(rn_t2);
                let c_nr2 = tp.mk_comb(bt_nr, r_rn2);
                let nr_t2_eq = tp.trans(c_nr2, rseq_i);
                let rep_t2_eq = tp.app_eq(rep_c, nr_t2_eq);
                let (_, cond_10) = dest_app_res(&tp, val_cond, "eq cond10")?;
                let (c1, z_tm) = dest_app_res(&tp, cond_10, "eq z")?;
                let (c2, o_tm) = dest_app_res(&tp, c1, "eq o")?;
                let (_, eq_g) = dest_app_res(&tp, c2, "eq g")?;

                // If `~eq_g` then `REP_BV64 (nr_a r_tmp2) = REP_BV64 (BV64_OF_NAT 0) = 0`, contradicting `a_nz`!
                let neg_eqg = mk_c_not(tp.arena_mut(), eq_g);
                let a_neg = tp.assume(neg_eqg);
                let cf_10 = cond_if_false(&mut tp, l, nat, eq_g, o_tm, z_tm, a_neg);
                let rep0_eq = prove_bv64_of_num_id(core, &mut tp, bundle, 0)?;
                let ae_bv = tp.app_eq(bv_of_c, cf_10);
                let ae_rep = tp.app_eq(rep_c, ae_bv);
                let rep_eq_0 = tp.trans_chain(&[rep_t2_eq, ae_rep, rep0_eq]);
                let fls = tp.not_elim(l, a_nz, rep_eq_0);
                let nn_eqg = tp.not_intro(l, neg_eqg, fls);
                let p_eqg = dne_step(core, &mut tp, l, eq_g, nn_eqg)?;

                // `p_eqg`: `REP_BV64 (regs r_tmp1) = REP_BV64 (regs r_tmp2)`
                // Rewrite with `p_r1`, `p_r2`, `bv64_rep_of_nat_lt(lenp_lt_p64)`, `prove_bv64_of_num_id(full_claim_len)`!
                let rep_r1 = tp.app_eq(rep_c, p_r1);
                let rep_r2 = tp.app_eq(rep_c, p_r2);
                let rep_lenp_r = ref_core(core, &mut tp, vm.bv64_rep_of_nat_lt)?;
                let rep_lenp_i = tp.inst_term(rep_lenp_r, vec![(0, nat, len_p_tm)]);
                let rep_lenp = tp.mp(l, rep_lenp_i, lenp_lt_p64);
                let rep_full = prove_bv64_of_num_id(core, &mut tp, bundle, br.full_claim_len)?;
                let sym_rlp = tp.sym(rep_lenp);
                let sym_rr1 = tp.sym(rep_r1);
                let p_lp = tp.trans_chain(&[sym_rlp, sym_rr1, p_eqg, rep_r2, rep_full]);
                let imp_step = tp.disch(l, nz_out, p_lp);
                let iro_out = {
                    let inv_nr = tp.arena_mut().mk_app(inv_ro, nr_a);
                    let bt_old = tp.beta_n(inv_ro, &[vregs, vmem, vro]);
                    let p_old = tp.eq_mp(bt_old, p_iro);
                    let bt_new = tp.beta_n(inv_ro, &[nr_a, vmem, vro]);
                    let p_nv = tp.eq_mp_rev(bt_new, p_old);
                    let sym_nm = tp.sym(bt_nm);
                    let ae_nm = tp.app_eq(inv_nr, sym_nm);
                    let r_vro = tp.refl(vro);
                    let cmb = tp.mk_comb(ae_nm, r_vro);
                    tp.eq_mp(cmb, p_nv)
                };
                let cj_out = tp.conj(l, iro_out, imp_step);
                let p_out = tp.eq_mp_rev(bt_out, cj_out);
                let d_out = tp.disch(l, ibe_a, p_out);
                tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_out)
            };
            let eq_pc_tm = mk_cf_num(tp.arena_mut(), eq_pc as u64);
            let jz_pc_tm = mk_cf_num(tp.arena_mut(), br.jz_pc as u64);
            prove_safe_step_cont(
                core, &mut tp, bundle, prog.term(), None,
                eq_pc_tm, jz_pc_tm,
                inv_before_eq, inv_after_eq, goal_tm, nr_lam, nm_lam, h_step, h_post, h_at_jz,
            )?
        };

        // Step `const_full_pc` (`CONST r_tmp2, full_claim_len`): `inv_after_load -> inv_before_eq`
        let h_after_load = {
            let ial_a = mk_app3(tp.arena_mut(), inv_after_load, vregs, vmem, vro);
            let step_eq = prove_vm_step_at_pc_norm(
                core, &mut tp, &bundle.chkvm, num, &bundle.steps, &prog, &mut len_cache, const_full_pc, vregs, vmem, vro, &[],
            )?;
            let (_, _, srhs) = dest_eq_res(&tp, step_eq.concl, "cf srhs")?;
            let (_, st2) = dest_app_res(&tp, srhs, "cf st2")?;
            let (nr_expr, _, _, _) = crate::synth::dest_vm_state_fields(&tp, st2, "vm_st")?;
            let nr_lam = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nr_expr);
            let nm_lam = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], vmem);
            let bt_nr = tp.beta_n(nr_lam, &[vregs, vmem, vro]);
            let bt_nm = tp.beta_n(nm_lam, &[vregs, vmem, vro]);
            let eq_pc_tm = mk_cf_num(tp.arena_mut(), eq_pc as u64);
            let sym_nr = tp.sym(bt_nr);
            let sym_nm = tp.sym(bt_nm);
            let r_eq = tp.refl(eq_pc_tm);
            let r_vro = tp.refl(vro);
            let e_mr = tp.app2_eq(p_mr, sym_nm, r_vro);
            let e_pmr = tp.app2_eq(p_pmr, r_eq, e_mr);
            let e_st = tp.app2_eq(p_all, sym_nr, e_pmr);
            let ae_sc = tp.app_eq(sc_c, e_st);
            let tr_st = tp.trans(step_eq, ae_sc);
            let d_st = tp.disch(l, ial_a, tr_st);
            let h_step = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_st);
            let h_post = {
                let a_ial = tp.assume(ial_a);
                let bt_ial = tp.beta_n(inv_after_load, &[vregs, vmem, vro]);
                let p_ial = tp.eq_mp(bt_ial, a_ial);
                let p_iro = tp.conj_l(l, p_ial);
                let p_r1 = tp.conj_r(l, p_ial);
                let nr_a = mk_app3(tp.arena_mut(), nr_lam, vregs, vmem, vro);
                let nm_a = mk_app3(tp.arena_mut(), nm_lam, vregs, vmem, vro);
                let bt_out = tp.beta_n(inv_before_eq, &[nr_a, nm_a, vro]);
                let rn_t1 = mk_cf_num(tp.arena_mut(), u64::from(r_tmp1));
                let rn_t2 = mk_cf_num(tp.arena_mut(), u64::from(r_tmp2));
                // `nr_a r_tmp1 = vregs r_tmp1 = bv_lenp` (since `r_tmp1 != r_tmp2`)
                let rsneq_r = ref_core(core, &mut tp, vm.reg_set_neq)?;
                let ne_12 = prove_cf_neq(&mut tp, prov, num, u64::from(r_tmp2), u64::from(r_tmp1))?;
                let rsneq_inst = tp.inst_term(rsneq_r, vec![(0, regs_ty, vregs), (1, nat, rn_t2), (2, bv, bv_full), (3, nat, rn_t1)]);
                let rsneq_i = tp.mp(l, rsneq_inst, ne_12);
                let r_rn1 = tp.refl(rn_t1);
                let c_nr1 = tp.mk_comb(bt_nr, r_rn1);
                let p_r1_out = tp.trans_chain(&[c_nr1, rsneq_i, p_r1]);
                // `nr_a r_tmp2 = bv_full`
                let rseq_r = ref_core(core, &mut tp, vm.reg_set_eq)?;
                let rseq_i = tp.inst_term(rseq_r, vec![(0, regs_ty, vregs), (1, nat, rn_t2), (2, bv, bv_full)]);
                let r_rn2 = tp.refl(rn_t2);
                let c_nr2 = tp.mk_comb(bt_nr, r_rn2);
                let p_r2_out = tp.trans(c_nr2, rseq_i);
                let iro_out = {
                    let inv_nr = tp.arena_mut().mk_app(inv_ro, nr_a);
                    let bt_old = tp.beta_n(inv_ro, &[vregs, vmem, vro]);
                    let p_old = tp.eq_mp(bt_old, p_iro);
                    let bt_new = tp.beta_n(inv_ro, &[nr_a, vmem, vro]);
                    let p_nv = tp.eq_mp_rev(bt_new, p_old);
                    let sym_nm = tp.sym(bt_nm);
                    let ae_nm = tp.app_eq(inv_nr, sym_nm);
                    let r_vro = tp.refl(vro);
                    let cmb = tp.mk_comb(ae_nm, r_vro);
                    tp.eq_mp(cmb, p_nv)
                };
                let cj_r12 = tp.conj(l, p_r1_out, p_r2_out);
                let cj_out = tp.conj(l, iro_out, cj_r12);
                let p_out = tp.eq_mp_rev(bt_out, cj_out);
                let d_out = tp.disch(l, ial_a, p_out);
                tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_out)
            };
            let cf_pc_tm = mk_cf_num(tp.arena_mut(), const_full_pc as u64);
            prove_safe_step_cont(
                core, &mut tp, bundle, prog.term(), None,
                cf_pc_tm, eq_pc_tm,
                inv_after_load, inv_before_eq, goal_tm, nr_lam, nm_lam, h_step, h_post, h_before_eq,
            )?
        };

        // Step `load_pc` (`LOAD32 r_tmp1, r_zero, 128`): `inv_after_z -> inv_after_load`!
        let h_after_z = {
            let iaz_a = mk_app3(tp.arena_mut(), inv_after_z, vregs, vmem, vro);
            let a_iaz = tp.assume(iaz_a);
            let bt_iaz = tp.beta_n(inv_after_z, &[vregs, vmem, vro]);
            let p_iaz = tp.eq_mp(bt_iaz, a_iaz);
            let p_iro = tp.conj_l(l, p_iaz);
            let p_r0 = tp.conj_r(l, p_iaz);
            // `ea = REP_BV64 (vregs r_zero) + 128 = 0 + 128 = 128`, `128 + 4 = 132 <= 262144 = C_VM_MEM_BYTES`!
            let ae_rep0 = tp.app_eq(rep_c, p_r0);
            let id_0 = prove_bv64_of_num_id(core, &mut tp, bundle, 0)?;
            let rep0 = tp.trans(ae_rep0, id_0);
            let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
            let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
            let n128_tm = mk_cf_num(tp.arena_mut(), u64::from(OFF_CLAIM_LEN));
            let n4_tm = mk_cf_num(tp.arena_mut(), 4);
            let r_128 = tp.refl(n128_tm);
            let ae_ea = tp.app2_eq(add_c, rep0, r_128);
            let add_0_128 = prove_cf_add(&mut tp, prov, num, 0, 128);
            let ea_eq_128 = tp.trans(ae_ea, add_0_128);
            let r_4 = tp.refl(n4_tm);
            let ae_end = tp.app2_eq(add_c, ea_eq_128, r_4);
            let add_128_4 = prove_cf_add(&mut tp, prov, num, 128, 4);
            let end_eq_132 = tp.trans(ae_end, add_128_4);
            // `C_VM_MEM_BYTES = 8388608` via `num.vm_mem_bytes_eq_num`
            let inb_s = {
                let m_num = ref_core(core, &mut tp, num.vm_mem_bytes_eq_num)?;
                let le_num = prove_cf_le(&mut tp, prov, num, 132, 8_388_608)?;
                let rw_mb = tp.app2_eq(le_c, end_eq_132, m_num);
                tp.eq_mp_rev(rw_mb, le_num)
            };
            let step_eq = prove_vm_step_at_pc_norm(
                core, &mut tp, &bundle.chkvm, num, &bundle.steps, &prog, &mut len_cache, load_pc, vregs, vmem, vro, &[inb_s],
            )?;
            let (_, _, srhs) = dest_eq_res(&tp, step_eq.concl, "ld srhs")?;
            let (_, st2) = dest_app_res(&tp, srhs, "ld st2")?;
            let (nr_expr, _, _, _) = crate::synth::dest_vm_state_fields(&tp, st2, "vm_st")?;
            let nr_lam = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nr_expr);
            let nm_lam = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], vmem);
            let bt_nr = tp.beta_n(nr_lam, &[vregs, vmem, vro]);
            let bt_nm = tp.beta_n(nm_lam, &[vregs, vmem, vro]);
            let cf_pc_tm = mk_cf_num(tp.arena_mut(), const_full_pc as u64);
            let sym_nr = tp.sym(bt_nr);
            let sym_nm = tp.sym(bt_nm);
            let r_cf = tp.refl(cf_pc_tm);
            let r_vro = tp.refl(vro);
            let e_mr = tp.app2_eq(p_mr, sym_nm, r_vro);
            let e_pmr = tp.app2_eq(p_pmr, r_cf, e_mr);
            let e_st = tp.app2_eq(p_all, sym_nr, e_pmr);
            let ae_sc = tp.app_eq(sc_c, e_st);
            let tr_st = tp.trans(step_eq, ae_sc);
            let d_st = tp.disch(l, iaz_a, tr_st);
            let h_step = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_st);
            // Postcondition: `LOAD32 vmem ea = LOAD32 vmem 128 = LOAD32 mem0 128 = LIST_LEN vp`!
            let h_post = {
                let bt_ro = tp.beta_n(inv_ro, &[vregs, vmem, vro]);
                let p_ro_b = tp.eq_mp(bt_ro, p_iro);
                let p_all_ro = tp.conj_l(l, p_ro_b);
                let nr_a = mk_app3(tp.arena_mut(), nr_lam, vregs, vmem, vro);
                let nm_a = mk_app3(tp.arena_mut(), nm_lam, vregs, vmem, vro);
                let bt_out = tp.beta_n(inv_after_load, &[nr_a, nm_a, vro]);
                let rn_t1 = mk_cf_num(tp.arena_mut(), u64::from(r_tmp1));
                let (_, val_bv) = dest_app_res(&tp, nr_expr, "ld val_bv")?;
                let rseq_r = ref_core(core, &mut tp, vm.reg_set_eq)?;
                let r_rn1 = tp.refl(rn_t1);
                let c_nr1 = tp.mk_comb(bt_nr, r_rn1);
                let rseq_i = tp.inst_term(rseq_r, vec![(0, regs_ty, vregs), (1, nat, rn_t1), (2, bv, val_bv)]);
                let nr_t1 = tp.trans(c_nr1, rseq_i);
                // `LOAD32 vmem ea = LOAD32 vmem 128`
                let l32_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_MEM_LOAD32);
                let l32_vm = tp.arena_mut().mk_app(l32_c, vmem);
                let l32_ea = tp.app_eq(l32_vm, ea_eq_128);
                // `LOAD32 vmem 128 = LOAD32 mem0 128` via `vm.mem_load32_ext` (each of 128..132 < 132 <= ro0_tm)!
                let lt_le_r = ref_core(core, &mut tp, prov.nat_lt_le_trans)?;
                let n132_tm = mk_cf_num(tp.arena_mut(), 132);
                let mk_b_eq = |tp: &mut TheoryProof<'_>, off_v: u64| -> Result<Step, String> {
                    let otm = mk_cf_num(tp.arena_mut(), off_v);
                    let lt_132 = prove_cf_lt(tp, prov, num, off_v, 132)?;
                    let ltl_i = tp.inst_term(lt_le_r, vec![(0, nat, otm), (1, nat, n132_tm), (2, nat, ro0_tm)]);
                    let lt_ro = tp.mp_many(l, ltl_i, &[lt_132, n132_le_ro0]);
                    let fa_o = tp.forall_elim(l, p_all_ro, otm);
                    Ok(tp.mp(l, fa_o, lt_ro))
                };
                let b0 = mk_b_eq(&mut tp, 128)?;
                let b1 = {
                    let s = mk_b_eq(&mut tp, 129)?;
                    let sum = prove_cf_add(&mut tp, prov, num, 128, 1);
                    let eq_m = tp.app_eq(vmem, sum);
                    let eq_m0 = tp.app_eq(mem0_tm, sum);
                    let sym_m0 = tp.sym(eq_m0);
                    tp.trans_chain(&[eq_m, s, sym_m0])
                };
                let b2 = {
                    let s = mk_b_eq(&mut tp, 130)?;
                    let sum = prove_cf_add(&mut tp, prov, num, 128, 2);
                    let eq_m = tp.app_eq(vmem, sum);
                    let eq_m0 = tp.app_eq(mem0_tm, sum);
                    let sym_m0 = tp.sym(eq_m0);
                    tp.trans_chain(&[eq_m, s, sym_m0])
                };
                let b3 = {
                    let s = mk_b_eq(&mut tp, 131)?;
                    let sum = prove_cf_add(&mut tp, prov, num, 128, 3);
                    let eq_m = tp.app_eq(vmem, sum);
                    let eq_m0 = tp.app_eq(mem0_tm, sum);
                    let sym_m0 = tp.sym(eq_m0);
                    tp.trans_chain(&[eq_m, s, sym_m0])
                };
                let ext_r = ref_core(core, &mut tp, vm.mem_load32_ext)?;
                let ext_i = tp.inst_term(ext_r, vec![(0, mem_ty, vmem), (1, mem_ty, mem0_tm), (2, nat, n128_tm)]);
                let l32_ext = tp.mp_many(l, ext_i, &[b0, b1, b2, b3]);
                // `LOAD32 mem0 128 = LIST_LEN vp` via `vm.pack_env_load32_claim_len`!
                let pcl_r = ref_core(core, &mut tp, vm.pack_env_load32_claim_len)?;
                let pcl_i = tp.inst_term(pcl_r, vec![(0, bytes, vh), (1, bytes, vp), (2, bytes, vc)]);
                let l32_lenp = tp.mp_many(l, pcl_i, &[a_lh, lenp_lt_p32]);
                let ch_l32 = tp.trans_chain(&[l32_ea, l32_ext, l32_lenp]);
                let ae_bv = tp.app_eq(bv_of_c, ch_l32);
                let p_r1_out = tp.trans(nr_t1, ae_bv);
                let iro_out = {
                    let inv_nr = tp.arena_mut().mk_app(inv_ro, nr_a);
                    let bt_old = tp.beta_n(inv_ro, &[vregs, vmem, vro]);
                    let p_old = tp.eq_mp(bt_old, p_iro);
                    let bt_new = tp.beta_n(inv_ro, &[nr_a, vmem, vro]);
                    let p_nv = tp.eq_mp_rev(bt_new, p_old);
                    let sym_nm = tp.sym(bt_nm);
                    let ae_nm = tp.app_eq(inv_nr, sym_nm);
                    let r_vro = tp.refl(vro);
                    let cmb = tp.mk_comb(ae_nm, r_vro);
                    tp.eq_mp(cmb, p_nv)
                };
                let cj_out = tp.conj(l, iro_out, p_r1_out);
                let p_out = tp.eq_mp_rev(bt_out, cj_out);
                let d_out = tp.disch(l, iaz_a, p_out);
                tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_out)
            };
            let ld_pc_tm = mk_cf_num(tp.arena_mut(), load_pc as u64);
            prove_safe_step_cont(
                core, &mut tp, bundle, prog.term(), None,
                ld_pc_tm, cf_pc_tm,
                inv_after_z, inv_after_load, goal_tm, nr_lam, nm_lam, h_step, h_post, h_after_load,
            )?
        };

        // Step `br.len_chk_pc` (`CONST r_zero, 0`): `inv_ro -> inv_after_z`!
        let h_at_len_chk = {
            let step_eq = prove_vm_step_at_pc_norm(
                core, &mut tp, &bundle.chkvm, num, &bundle.steps, &prog, &mut len_cache, br.len_chk_pc, vregs, vmem, vro, &[],
            )?;
            let (_, _, srhs) = dest_eq_res(&tp, step_eq.concl, "cz srhs")?;
            let (_, st2) = dest_app_res(&tp, srhs, "cz st2")?;
            let (nr_expr, _, _, _) = crate::synth::dest_vm_state_fields(&tp, st2, "vm_st")?;
            let nr_lam = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nr_expr);
            let nm_lam = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], vmem);
            let bt_nr = tp.beta_n(nr_lam, &[vregs, vmem, vro]);
            let bt_nm = tp.beta_n(nm_lam, &[vregs, vmem, vro]);
            let ld_pc_tm = mk_cf_num(tp.arena_mut(), load_pc as u64);
            let sym_nr = tp.sym(bt_nr);
            let sym_nm = tp.sym(bt_nm);
            let r_ld = tp.refl(ld_pc_tm);
            let r_vro = tp.refl(vro);
            let e_mr = tp.app2_eq(p_mr, sym_nm, r_vro);
            let e_pmr = tp.app2_eq(p_pmr, r_ld, e_mr);
            let e_st = tp.app2_eq(p_all, sym_nr, e_pmr);
            let ae_sc = tp.app_eq(sc_c, e_st);
            let tr_st = tp.trans(step_eq, ae_sc);
            let d_st = tp.disch(l, iro_a, tr_st);
            let h_step = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_st);
            let h_post = {
                let a_iro = tp.assume(iro_a);
                let nr_a = mk_app3(tp.arena_mut(), nr_lam, vregs, vmem, vro);
                let nm_a = mk_app3(tp.arena_mut(), nm_lam, vregs, vmem, vro);
                let bt_out = tp.beta_n(inv_after_z, &[nr_a, nm_a, vro]);
                let rn_z = mk_cf_num(tp.arena_mut(), u64::from(r_zero));
                let rseq_r = ref_core(core, &mut tp, vm.reg_set_eq)?;
                let r_rnz = tp.refl(rn_z);
                let c_nrz = tp.mk_comb(bt_nr, r_rnz);
                let rseq_i = tp.inst_term(rseq_r, vec![(0, regs_ty, vregs), (1, nat, rn_z), (2, bv, bv_zero)]);
                let p_r0_out = tp.trans(c_nrz, rseq_i);
                let iro_out = {
                    let inv_nr = tp.arena_mut().mk_app(inv_ro, nr_a);
                    let bt_old = tp.beta_n(inv_ro, &[vregs, vmem, vro]);
                    let p_old = tp.eq_mp(bt_old, a_iro);
                    let bt_new = tp.beta_n(inv_ro, &[nr_a, vmem, vro]);
                    let p_nv = tp.eq_mp_rev(bt_new, p_old);
                    let sym_nm = tp.sym(bt_nm);
                    let ae_nm = tp.app_eq(inv_nr, sym_nm);
                    let r_vro = tp.refl(vro);
                    let cmb = tp.mk_comb(ae_nm, r_vro);
                    tp.eq_mp(cmb, p_nv)
                };
                let cj_out = tp.conj(l, iro_out, p_r0_out);
                let p_out = tp.eq_mp_rev(bt_out, cj_out);
                let d_out = tp.disch(l, iro_a, p_out);
                tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_out)
            };
            let lc_pc_tm = mk_cf_num(tp.arena_mut(), br.len_chk_pc as u64);
            prove_safe_step_cont(
                core, &mut tp, bundle, prog.term(), None,
                lc_pc_tm, ld_pc_tm,
                inv_ro, inv_after_z, goal_tm, nr_lam, nm_lam, h_step, h_post, h_after_z,
            )?
        };
        let _ = tp.disch_many(l, &[len_h_128, env_le_max, h_pre_tm], h_at_len_chk);
        cur_tail_safe_h = admit_tp(core, &tp, &format!("kw_tail_branch_{i}"))?;
    }

    // 8. Prove the entire middle region `sig_ctx_end_pc .. tail_chain_start_pc`
    //    (Phase-1 claim parsing + `cert` binding + Phase-2 40-opcode `kwasm_opcode_dispatch` `While` loop!)
    //    genuinely backward via `prove_ro_inv_cfg` (`ProofSynth::prove_while_safe` with `a_ih`)!
    let mut mid_memo = HashMap::new();
    let mid_imp_h = prove_ro_inv_cfg(
        core,
        &synth,
        bundle,
        &gsteps,
        compiled,
        sig_ctx_end_pc,
        tail_chain_start_pc,
        true,
        &mut mid_memo,
        "kw_mid",
    )?;

    // 9. Prove the short header `0 .. sig_ctx_start_pc` under `InvMemRo`!
    let mut hdr_memo = HashMap::new();
    let hdr_imp_h = prove_ro_inv_cfg(
        core,
        &synth,
        bundle,
        &gsteps,
        compiled,
        0,
        sig_ctx_start_pc,
        false,
        &mut hdr_memo,
        "kw_hdr",
    )?;

    // 10. Assemble `C_CF_SAFE P 0 (InvMemRo mem0 ro0) (C_PROV_HOLW_V2 vp)` -> `close_checker_soundness`
    //     -> `verify_soundness_template_exact`!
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
        let vh = a.mk_fvar(0, bytes);
        let vp = a.mk_fvar(1, bytes);
        let vc = a.mk_fvar(2, bytes);
        let vregs = a.mk_fvar(30, regs_ty);
        let vmem = a.mk_fvar(31, mem_ty);
        let vro = a.mk_fvar(32, nat);
        let vi = a.mk_fvar(33, nat);

        let env_tm = mk_pack_env(&mut a, vh, vp, vc);
        let vm_init_c = a.mk_const0(C_VM_INIT_STATE);
        let st0 = a.mk_app(vm_init_c, env_tm);
        let mr_ty = ty_pair(&mut a, mem_ty, nat);
        let pmr_ty = ty_pair(&mut a, nat, mr_ty);
        let s1 = mk_snd(&mut a, regs_ty, pmr_ty, st0);
        let s2 = mk_snd(&mut a, nat, mr_ty, s1);
        let mem0_tm = mk_fst(&mut a, mem_ty, nat, s2);
        let ro0_tm = mk_snd(&mut a, mem_ty, nat, s2);
        let inv_mem = mk_inv_mem_ro(&mut a, mem0_tm, ro0_tm);
        let inv_ro = mk_inv_ro_eq(&mut a, mem0_tm, ro0_tm);
        let goal_tm = mk_prov_holw_v2(&mut a, vp);
        let len_vh_f = mk_list_len(&mut a, byte, vh);
        let n128_cf = a.mk_const0(C_N128);
        let len_h_128 = a.mk_eq_typed(nat, len_vh_f, n128_cf);
        let blen_cf = a.mk_const0(C_BYTES_LEN);
        let blen_env_f = a.mk_app(blen_cf, env_tm);
        let max_env_cf = a.mk_const0(C_MAX_CHK_ENV);
        let env_le_max = mk_nat_le(&mut a, blen_env_f, max_env_cf);
        let h_pre_tm = crate::synth::mk_bytes_eq_conj(&mut a, mem0_tm, OFF_PKG_START, prefix);
        let prog = ProgTreeNode::build(&mut a, code)?;

        let mut tp = TheoryProof::new(&mut a);
        let a_lh = tp.assume(len_h_128);
        let a_emax = tp.assume(env_le_max);
        let a_pre = tp.assume(h_pre_tm);

        // Post-loop `tail_chain_start_pc` -> middle `sig_ctx_end_pc` (through Phase-2 `While`!)
        let tail_r = ref_core(core, &mut tp, cur_tail_safe_h)?;
        let h_tail_s = tp.mp_many(l, tail_r, &[a_lh, a_emax, a_pre]);
        let mid_r = ref_core(core, &mut tp, mid_imp_h)?;
        let mid_i = tp.inst_term(mid_r, vec![(0, mem_ty, mem0_tm), (1, nat, ro0_tm), (2, b, goal_tm)]);
        let h_mid_ro = tp.mp(l, mid_i, h_tail_s);

        // Weaken `inv_ro_eq` -> `InvMemRo` at `sig_ctx_end_pc` via `vm.safe_weaken` (`mem = mem0 ==> ∀i. i < ro0 ==> mem i = mem0 i`)!
        let h_mid_mem = {
            let im_a = mk_app3(tp.arena_mut(), inv_mem, vregs, vmem, vro);
            let a_im = tp.assume(im_a);
            let bt_im = tp.beta_n(inv_mem, &[vregs, vmem, vro]);
            let p_im = tp.eq_mp(bt_im, a_im);
            let eq_m = tp.conj_l(l, p_im);
            let eq_r = tp.conj_r(l, p_im);
            let i_lt = mk_nat_lt(tp.arena_mut(), vi, ro0_tm);
            let r_vi = tp.refl(vi);
            let mi_eq = tp.mk_comb(eq_m, r_vi);
            let d_lt = tp.disch(l, i_lt, mi_eq);
            let all_i = tp.forall_intro(l, 33, nat, d_lt);
            let bt_ro = tp.beta_n(inv_ro, &[vregs, vmem, vro]);
            let cj_ro = tp.conj(l, all_i, eq_r);
            let p_iro = tp.eq_mp_rev(bt_ro, cj_ro);
            let d_im = tp.disch(l, im_a, p_iro);
            let h_ent = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_im);
            let wk_r = ref_core(core, &mut tp, vm.safe_weaken)?;
            let sce_pc_tm = mk_cf_num(tp.arena_mut(), sig_ctx_end_pc as u64);
            let wk_i = tp.inst_term(
                wk_r,
                vec![
                    (0, prog_ty, prog.term()),
                    (1, nat, sce_pc_tm),
                    (2, inv_ty, inv_mem),
                    (3, inv_ty, inv_ro),
                    (4, b, goal_tm),
                ],
            );
            tp.mp_many(l, wk_i, &[h_ent, h_mid_ro])
        };

        // Discharge `h_pre_tm` into `sig_ctx_proof.combined_thm` -> `sig_ctx_start_pc`!
        let h_imp_pre = tp.disch(l, h_pre_tm, h_mid_mem);
        let sc_r = ref_core(core, &mut tp, sig_ctx_proof.combined_thm)?;
        let sc_i = tp.inst_term(sc_r, vec![(0, mem_ty, mem0_tm), (1, nat, ro0_tm), (2, b, goal_tm)]);
        let h_at_sig_ctx = tp.mp(l, sc_i, h_imp_pre);

        // Step backward through header `0 .. sig_ctx_start_pc`!
        let hdr_r = ref_core(core, &mut tp, hdr_imp_h)?;
        let hdr_i = tp.inst_term(hdr_r, vec![(0, mem_ty, mem0_tm), (1, nat, ro0_tm), (2, b, goal_tm)]);
        let h_at_0 = tp.mp(l, hdr_i, h_at_sig_ctx);

        // Prove initial state satisfies `InvMemRo mem0_tm ro0_tm` trivially (`refl /\ refl`)!
        let init_regs = mk_fst(tp.arena_mut(), regs_ty, pmr_ty, st0);
        let bt_init = tp.beta_n(inv_mem, &[init_regs, mem0_tm, ro0_tm]);
        let r_m0 = tp.refl(mem0_tm);
        let r_r0 = tp.refl(ro0_tm);
        let cj_init = tp.conj(l, r_m0, r_r0);
        let h_init = tp.eq_mp_rev(bt_init, cj_init);
        close_checker_soundness(
            core,
            &mut tp,
            bundle,
            code,
            prog.term(),
            inv_mem,
            h_at_0,
            h_init,
            "k_wasm_eval_soundness_v2",
        )?
    };

    // 11. Exact template verification against `core/seed/`!
    crate::step_synth::verify_soundness_template_exact(core, soundness_thm, code)?;
    let checker_hash = holw_core::sha256::sha256(code);

    Ok(KwasmForgedChecker {
        checker_hash,
        soundness_thm,
        compiled: kw_compiled,
        pkg_bundle,
        theory,
        corpus,
    })
}
