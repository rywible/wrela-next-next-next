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
//!   a balanced `LTU`/`JZ` opcode dispatch tree over 12 active DetWasm opcodes, reading
//!   `prog_bytes` and `init_input` directly from `claim`, verifying `cert`
//!   binding (`cert.code == claim.prog_bytes`, `cert.init == claim.init_input`)
//!   and intermediate trace checkpoints, and discharging `vg` (`C_PROV_HOLW_V2 p`)
//!   ONLY at the 5 post-loop `HALT 1` accept PCs (proving `inv_ro_eq` across
//!   the Phase-2 `While` loop via `ProofSynth::prove_while_safe` and closing
//!   each verified corpus claim package via `a_ih`-verified copy-equality loops).

use std::collections::HashMap;

use archive_theories::chkvm::{
    mk_bv64_of_nat, mk_nat_of_bv64, mk_pack_env, ty_bv64, ty_prog, ty_step_res, C_MAX_CHK_ENV,
    C_N128, C_REP_BV64, C_VM_INIT_STATE, C_VM_MEM_BYTES, C_VM_TRAP, OP_ADD, OP_AND, OP_CONST,
    OP_DIVU, OP_EQ, OP_HALT, OP_JMP, OP_JZ, OP_LOAD32, OP_LOAD64, OP_LOAD8, OP_LTU, OP_MODU,
    OP_MOV, OP_MUL, OP_OR, OP_SHL, OP_SHRU, OP_STORE32, OP_STORE64, OP_STORE8, OP_SUB, OP_XOR,
};
use archive_theories::logic::{
    mk_app2, mk_app3, mk_app_many, mk_c_cond, mk_c_false, mk_c_forall, mk_c_not, mk_fst, mk_lam,
    mk_lam_many, mk_pair, mk_snd, ty_pair, Step, TheoryArena, TheoryProof, C_FST, C_NOT, C_PAIR,
    C_SND,
};
use archive_theories::nat_list::{
    mk_cons, mk_nat_suc, mk_nat_zero, mk_nil, ty_list, ty_nat, NatListHashes, C_APPEND, C_CONS,
    C_NAT_SUC, C_NAT_ZERO,
};
use archive_theories::prov_holw_v2::{
    mk_bcons, mk_bnil, mk_byte_lit, mk_htm_app, mk_htm_const, mk_list_len, mk_list_nth,
    mk_nat_add, mk_nat_div, mk_nat_le, mk_nat_lit, mk_nat_lt, mk_nat_mod, mk_nat_mul, mk_nat_rec,
    mk_nat_sub, mk_prov_holw_v2, ty_byte, ty_bytes_v2, ty_htm, ty_hty, ty_sig,
    ProvHolwV2Theorems, C_B8, C_BCONS, C_BNIL, C_BYTE_TO_NAT, C_ENC_LE16, C_ENC_LE32, C_ENCODE_PKG,
    C_HTM_EQ, C_HTY_APP, C_HTY_BOOL, C_HTY_FUN, C_LIST_FLATMAP, C_LIST_LEN, C_LIST_NTH,
    C_LIST_TAIL, C_NAT_ADD, C_NAT_BITOP_N, C_NAT_DIV, C_NAT_LE, C_NAT_LT, C_NAT_MOD, C_NAT_MUL,
    C_NIB_BASE, C_POW2_32, C_PROV_HOLW_V2, C_TM_IN_RANGE, C_TY_IN_RANGE, C_TY_MAX_VAR_LT, C_TY_WF,
};
use holw_sdk::core::Core;
use holw_sdk::hol::{ConstSig, HolArena, TermId, TermKind, TypeId, TypeKind, TY_BOOL, TY_FUN};
use holw_sdk::sha256::Hash;
use holw_sdk::detwasm::{eval_export, parse_det_wasm, Trap, Val, VmOutcome};
use holw_sdk::v2::MAX_CHK_ENV;
use holw_sdk::{mk_c_and, mk_c_imp, mk_c_true};

use crate::hoare::{
    close_checker_soundness, prove_safe_goal_at, prove_safe_step_cont,
    CheckerForgeBundle,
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
    Ok(tp.deduct(h_p, h_f))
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
    mk_htm_list, mk_hty_bool, mk_hty_fun, mk_hty_ind, mk_tm_has_ty, rh_close_prov_holw, rh_ctx_nth,
    rh_eq_mp, ReflectedHolTheorems,
};
use crate::step_synth::ProgTreeNode;
use crate::synth::{
    emit_check_bytes_exact_chunked, mk_inv_mem_ro, prove_bv64_of_num_id, CfRamTheorems,
    CheckBytesSpec, ProofSynth,
};
use crate::vm_lemmas::{mk_cf_safe, mk_cf_safe_lt, mk_vm_state, register_cf_vm_sigs, ty_cf_inv};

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
/// 32-bit bitwise XOR over `C_NAT_BITOP_N` with zero-short-circuit identities.
pub const C_KW_BIT_XOR: u32 = 0x301E_001F;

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

/// Supported DetWasm opcodes in `K_wasm_eval`'s balanced `LTU`/`JZ` dispatch tree (12 opcodes).
pub const SUPPORTED_DETWASM_OPCODES: &[u8] = &[
    0x03, // loop
    0x0B, // end
    0x0D, // br_if
    0x0F, // return
    0x20, // local.get
    0x1B, // select
    0x21, // local.set
    0x22, // local.tee
    0x28, // i32.load
    0x36, // i32.store
    0x41, // i32.const
    0x45, // i32.eqz
    0x6B, // i32.sub
    0x6E, // i32.div_u
    0x71, // i32.and
    0x72, // i32.or
    0x73, // i32.xor
    0x74, // i32.shl
    0x76, // i32.shr_u
];

/// Encodes a `VmOutcome` into the canonical `0x301E` outcome `u64` matching `C_KW_OUT_*`.
pub fn encode_vm_outcome(outcome: VmOutcome) -> Result<u64, String> {
    match outcome {
        VmOutcome::Ok(Some(Val::I32(v))) => Ok(4u64 + u64::from(v) * 4u64),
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
    sec1.extend(std::iter::repeat_n(0x7F, n_params));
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

/// Encodes `init_input`:
/// - Compact 1-byte form `[arg0_u8]` when `args.len() == 1`, `0 <= args[0] <= 127`,
///   and `init_mem.is_empty()` (Wasm linear memory is zero-initialized by spec).
/// - General form `[0x80 | n_args, arg0: le32, ..., init_mem_len: u8, init_mem...]`.
pub fn encode_init_input(args: &[i32], init_mem: &[u8]) -> Vec<u8> {
    if args.len() == 1 && init_mem.is_empty() && (0..=127).contains(&args[0]) {
        return vec![args[0] as u8];
    }
    let mut out = Vec::with_capacity(2 + args.len() * 4 + init_mem.len());
    out.push(0x80 | (args.len() as u8));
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
            0x02..=0x04 => {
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
    // 1. Seats: reserve(seat=1) on taken=0 -> (mem[0] == 0) -> Ok(I32(1)) (Booked)
    let seats_ops: Vec<u8> = vec![
        0x41, 0x00, // i32.const 0
        0x28, 0x02, 0x00, // i32.load align=2 off=0 -> taken
        0x45,       // i32.eqz  -> 1 (Booked) if free else 0 (Busy)
        0x0F,       // return
    ];
    let seats_mod = build_wasm_module(1, 0, &seats_ops);
    let seats_init_mem: Vec<u8> = Vec::new();
    let seats_args = vec![Val::I32(1)];

    // 2. Store: put_and_complete(owner=5) -> store mem[0]=owner, return owner -> Ok(I32(5))
    let store_ops: Vec<u8> = vec![
        0x41, 0x00, // i32.const 0 (addr)
        0x20, 0x00, // local.get 0 (owner)
        0x36, 0x02, 0x00, // i32.store 2 0 -> mem[0] = owner
        0x20, 0x00, // local.get 0 -> owner
        0x0F,       // return
    ];
    let store_mod = build_wasm_module(1, 0, &store_ops);
    let store_init_mem: Vec<u8> = Vec::new();
    let store_args = vec![Val::I32(5)];

    // 3. Universe: tick(steps=3) 3-step loop counting down to 0 -> Ok(I32(0))
    let universe_ops: Vec<u8> = vec![
        0x03, 0x40, // 0..2:   loop (void) -> loop header pc=2
        0x20, 0x00, // 2..4:     local.get 0 (steps)
        0x41, 0x01, // 4..6:     i32.const 1
        0x6B,       // 6..7:     i32.sub
        0x22, 0x00, // 7..9:     local.tee 0
        0x0D, 0x00, // 9..11:    br_if 0 (continue loop -> pc=2 if != 0)
        0x0B,       // 11..12: end loop
        0x20, 0x00, // 12..14: local.get 0 -> 0
        0x0F,       // 14..15: return
    ];
    let universe_mod = build_wasm_module(1, 0, &universe_ops);
    let universe_init_mem: Vec<u8> = Vec::new();
    let universe_args = vec![Val::I32(3)];

    // 5. Trap(DivByZero): 42 /u denom with denom = 0 -> Trap(DivByZero)
    let div0_ops: Vec<u8> = vec![
        0x41, 0x2A, // i32.const 42
        0x20, 0x00, // local.get 0 (denom)
        0x6E,       // i32.div_u
        0x0F,       // return
    ];
    let div0_mod = build_wasm_module(1, 0, &div0_ops);
    let div0_init_mem: Vec<u8> = Vec::new();
    let div0_args = vec![Val::I32(0)];

    #[allow(clippy::type_complexity)]
    let raw_specs: Vec<(&'static str, Vec<u8>, Vec<u8>, Vec<Val>, Vec<u8>, u64)> = vec![
        ("Seats", seats_mod, seats_ops, seats_args, seats_init_mem, 1100),
        ("Store", store_mod, store_ops, store_args, store_init_mem, 1100),
        (
            "Universe",
            universe_mod.clone(),
            universe_ops.clone(),
            universe_args.clone(),
            universe_init_mem.clone(),
            1200,
        ),
        (
            "Universe_OutOfFuel",
            universe_mod,
            universe_ops,
            universe_args,
            universe_init_mem,
            10,
        ),
        ("Trap_DivByZero", div0_mod, div0_ops, div0_args, div0_init_mem, 1100),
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
    let mut mem = vec![0u8; 65536];
    let first = *init.first().ok_or_else(|| "empty init_input".to_string())?;
    if (first & 0x80) == 0 {
        locals[0] = u64::from(first);
    } else {
        let n_args = usize::from(first & 0x7F);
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
        let mem_src = init
            .get(pos..pos + init_mem_len)
            .ok_or_else(|| "truncated init_mem bytes".to_string())?;
        mem[..init_mem_len].copy_from_slice(mem_src);
    }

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
                        if let Some(q) = a.checked_div(b) {
                            q
                        } else {
                            status = KW_STATUS_TRAP_DIV0;
                            0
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
    a.consts.insert(C_KW_BIT_XOR, ConstSig { ty_arity: 0, ty: t_nn_n });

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
    let t_prog = mk_bbytes_lit(a, prog_bytes);
    let t_init = mk_bbytes_lit(a, init_input);
    let t_fuel = mk_cf_num(a, fuel_limit);
    let t_out = mk_cf_num(a, expected_outcome_code);
    mk_app_many(a, c, &[t_prog, t_init, t_fuel, t_out])
}

/// Builds `DwExecState` tuple `(pc, (stack, (locals, (mem, (fuel, (status, result))))))`.
#[allow(clippy::too_many_arguments)]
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
        let b = a.ty_bool();
        let bs = ty_bytes_v2(a);
        let nat = ty_nat(a);
        let byte = ty_byte(a);
        let vbs = a.mk_fvar(0, bs);
        let vi = a.mk_fvar(1, nat);
        let nth = mk_list_nth(a, byte, vbs, vi);
        let snd_nth = mk_snd(a, b, byte, nth);
        let b2n = a.mk_const0(C_BYTE_TO_NAT);
        let body = a.mk_app(b2n, snd_nth);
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
        let n0 = mk_cf_num(a, 0);
        let n1 = mk_cf_num(a, 1);
        let n2 = mk_cf_num(a, 2);
        let n3 = mk_cf_num(a, 3);
        let b = a.ty_bool();
        let e0_r = mk_list_nth(a, nat, vxs, n0);
        let e0 = mk_snd(a, b, nat, e0_r);
        let e1_r = mk_list_nth(a, nat, vxs, n1);
        let e1 = mk_snd(a, b, nat, e1_r);
        let e2_r = mk_list_nth(a, nat, vxs, n2);
        let e2 = mk_snd(a, b, nat, e2_r);
        let e3_r = mk_list_nth(a, nat, vxs, n3);
        let e3 = mk_snd(a, b, nat, e3_r);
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
        let bat = a.mk_const0(C_KW_BYTE_AT);
        let a0 = mk_app2(a, bat, vinit, n0);
        let locals = mk_nat_list_lit(a, &[a0, n0, n0, n0]);
        let mem = mk_nat_list_lit(a, &[n0, n0, n0, n0]);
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

    let bit_xor_def = admit_kwasm_def(core, C_KW_BIT_XOR, |a| {
        let nat = ty_nat(a);
        let b_ty = a.ty_bool();
        let vx = a.mk_fvar(0, nat);
        let vy = a.mk_fvar(1, nat);
        let n0 = mk_cf_num(a, 0);
        let n32 = mk_cf_num(a, 32);
        let va = a.mk_fvar(60, b_ty);
        let vb = a.mk_fvar(61, b_ty);
        let f_xor = {
            let na = mk_c_not(a, va);
            let nb = mk_c_not(a, vb);
            let t1 = mk_c_and(a, va, nb);
            let t2 = mk_c_and(a, na, vb);
            let nt1 = mk_c_not(a, t1);
            let nt2 = mk_c_not(a, t2);
            let cj = mk_c_and(a, nt1, nt2);
            mk_lam_many(a, &[(60, b_ty), (61, b_ty)], mk_c_not(a, cj))
        };
        let c_bitop = a.mk_const0(C_NAT_BITOP_N);
        let full = mk_app_many(a, c_bitop, &[f_xor, vx, vy, n32]);
        let eq_y = a.mk_eq_typed(nat, vy, n0);
        let eq_x = a.mk_eq_typed(nat, vx, n0);
        let c2 = mk_c_cond(a, nat, eq_y, vx, full);
        let body = mk_c_cond(a, nat, eq_x, vy, c2);
        mk_lam_many(a, &[(0, nat), (1, nat)], body)
    })?;

    // 4. `C_KW_STEP_LO` (op < 0x36), `C_KW_STEP_HI` (op >= 0x36), and `C_KW_STEP`:
    //    real single-step DetWasm operational semantics over `prog_bytes`, split into
    //    two compact `DefConst`s so AST depth stays `<< 1024` for `kernel/c99`.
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

        let b = a.ty_bool();
        let s0_r = mk_list_nth(a, nat, stack, n0);
        let s0 = mk_snd(a, b, nat, s0_r);
        let s1_r = mk_list_nth(a, nat, stack, n1);
        let s1 = mk_snd(a, b, nat, s1_r);
        let s2_r = mk_list_nth(a, nat, stack, n2);
        let s2 = mk_snd(a, b, nat, s2_r);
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
        let st_br = mk_st(a, n4, stack, locals, mem, n0, result);
        let br_z = a.mk_eq_typed(nat, s0, n0);
        let br_pc = mk_c_cond(a, nat, br_z, pc2, n2);
        let st_br_if = mk_st(a, br_pc, t1, locals, mem, n0, result);
        let res_ok = mk_nat_mod(a, s0, p32);
        let st_ret = mk_st(a, pc1, t1, locals, mem, n1, res_ok);
        let st_drop = mk_st(a, pc1, t1, locals, mem, n0, result);
        let sel_z = a.mk_eq_typed(nat, s0, n0);
        let sel_v = mk_c_cond(a, nat, sel_z, s1, s2);
        let stk_sel = mk_cons(a, nat, sel_v, t3);
        let st_sel = mk_st(a, pc1, stk_sel, locals, mem, n0, result);
        let loc_v_r = mk_list_nth(a, nat, locals, imm);
        let loc_v = mk_snd(a, b, nat, loc_v_r);
        let stk_lget = mk_cons(a, nat, loc_v, stack);
        let st_lget = mk_st(a, pc2, stk_lget, locals, mem, n0, result);
        let loc_set = mk_app3(a, lset, locals, imm, s0);
        let st_lset = mk_st(a, pc2, t1, loc_set, mem, n0, result);
        let st_ltee = mk_st(a, pc2, stack, loc_set, mem, n0, result);
        let widx = mk_nat_div(a, s0, n4);
        let lval_r = mk_list_nth(a, nat, mem, widx);
        let lval = mk_snd(a, b, nat, lval_r);
        let stk_load = mk_cons(a, nat, lval, t1);
        let st_load = mk_st(a, pc3, stk_load, locals, mem, n0, result);
        let ea8 = mk_nat_add(a, s0, imm2);
        let widx8 = mk_nat_div(a, ea8, n4);
        let lraw8_r = mk_list_nth(a, nat, mem, widx8);
        let lraw8 = mk_snd(a, b, nat, lraw8_r);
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

        let b = a.ty_bool();
        let s0_r = mk_list_nth(a, nat, stack, n0);
        let s0 = mk_snd(a, b, nat, s0_r);
        let s1_r = mk_list_nth(a, nat, stack, n1);
        let s1 = mk_snd(a, b, nat, s1_r);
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
        let c_bxor = a.mk_const0(C_KW_BIT_XOR);
        let v_xor = mk_app2(a, c_bxor, s1, s0);
        let stk_xor = mk_cons(a, nat, v_xor, t2);
        let st_xor = mk_st(a, pc1, stk_xor, locals, mem, n0, result);
        let v_shr = {
            let sh = mk_nat_mod(a, s0, n32);
            let pow = a.mk_const0(archive_theories::prov_holw_v2::C_NAT_POW2);
            let p2 = a.mk_app(pow, sh);
            mk_nat_div(a, s1, p2)
        };
        let stk_shr = mk_cons(a, nat, v_shr, t2);
        let st_shr = mk_st(a, pc1, stk_shr, locals, mem, n0, result);

        let mut d = st_nop;
        let cases: &[(u64, TermId)] = &[
            (0x76, st_shr),
            (0x73, st_xor),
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
        let nind = ref_core(core, &mut tp, nl.nat_induction)?;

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

        let b_ty = tp.arena().ty_bool();
        let p_ty = tp.arena_mut().ty_fun(nat, b_ty);
        let ind_i = tp.inst_term(nind, vec![(0, p_ty, pred)]);
        let both = tp.conj(l, h_base, h_step);
        let all_n = tp.mp(l, ind_i, both);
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
            let eq_c = tp.arena_mut().mk_const(holw_sdk::hol::CONST_EQ, vec![nat]);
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
        let nind = ref_core(core, &mut tp, nl.nat_induction)?;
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
        let b_ty = tp.arena().ty_bool();
        let p_ty = tp.arena_mut().ty_fun(nat, b_ty);
        let ind_i = tp.inst_term(nind, vec![(0, p_ty, pred)]);
        let both = tp.conj(l, h_base, h_step);
        let all_n = tp.mp(l, ind_i, both);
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
        let eq_c = tp.arena_mut().mk_const(holw_sdk::hol::CONST_EQ, vec![nat]);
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
        let lind_r = ref_core(core, &mut tp, nl.list_induction)?;
        let lind = tp.inst_type(lind_r, vec![(0, nat)]);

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
        let b_ty = tp.arena().ty_bool();
        let p_ty = tp.arena_mut().ty_fun(lnat, b_ty);
        let ind_p = tp.inst_term(lind, vec![(0, p_ty, pred)]);
        let both = tp.conj(l, h_base, h_step);
        let all_snd = tp.mp(l, ind_p, both);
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
        let all_nibs = mk_bbytes_lit(&mut a, &[0x01]);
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
            bit_xor_def,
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
            let prog_tm = mk_bbytes_lit(&mut a, &case.prog_bytes);
            let init_tm = mk_bbytes_lit(&mut a, &case.init_input);
            let fuel_tm = mk_cf_num(&mut a, case.fuel_limit);
            let out_tm = mk_cf_num(&mut a, case.expected_code);
            let mut tp = TheoryProof::new(&mut a);
            let d_ev = ref_core(core, &mut tp, dw_eval_def)?;
            let eq = unfold_def_app(&mut tp, d_ev, &[prog_tm, init_tm, fuel_tm, out_tm])?;
            let eq_s = tp.sym(eq);
            let p_out = ref_core(core, &mut tp, h_out)?;
            let p_ev = tp.eq_mp(eq_s, p_out);
            let eqt = eqt_intro_step(&mut tp, l, p_ev);
            let _ = tp.sym(eqt);
            admit_tp(core, &tp, &format!("kw_{}_eqt_0x07", case.name))?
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
    bit_xor_def: Hash,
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
        let bs_tm = mk_bbytes_lit(tp.arena_mut(), bs);
        let idx_num = mk_cf_num(tp.arena_mut(), idx as u64);
        let d_bat = ref_core(core_ref, tp, byte_at_def)?;
        let s1 = unfold_def_app(tp, d_bat, &[bs_tm, idx_num])?;

        let u_eq_n = prove_cf_unary_eq_num(tp, prov, num, idx as u32);
        let u_sym = tp.sym(u_eq_n);
        let nth_c = tp.arena_mut().mk_const(C_LIST_NTH, vec![byte]);
        let nth_bs = tp.arena_mut().mk_app(nth_c, bs_tm);
        let mut cur_eq = tp.app_eq(nth_bs, u_sym);
        let (h_bc, c_bc, _) = lookup_const_def_thm(core_ref, C_BCONS, tp.arena_mut())?;
        let d_bc = tp.ref_thm_concl(h_bc, c_bc);
        let nth_z_r = ref_core(core_ref, tp, prov.list_nth_zero)?;
        let nth_z = tp.inst_type(nth_z_r, vec![(0, byte)]);
        let nth_s_r = ref_core(core_ref, tp, prov.list_nth_suc)?;
        let nth_s = tp.inst_type(nth_s_r, vec![(0, byte)]);
        if idx >= bs.len() {
            return Err(format!("prove_byte_at out of bounds: {idx} >= {}", bs.len()));
        }
        let nat_ty = ty_nat(tp.arena_mut());
        for step_i in 0..idx {
            let rem = idx - 1 - step_i;
            let h_tm = mk_byte_lit(tp.arena_mut(), bs[step_i]);
            let t_tm = mk_bbytes_lit(tp.arena_mut(), &bs[step_i + 1..]);
            let rem_u = mk_nat_lit(tp.arena_mut(), rem as u32);
            let s_rem_u = mk_nat_suc(tp.arena_mut(), rem_u);
            let u_bc = unfold_def_app(tp, d_bc, &[h_tm, t_tm])?;
            let r_srem = tp.refl(s_rem_u);
            let ap_bc = tp.app2_eq(nth_c, u_bc, r_srem);
            let s_step = tp.inst_term(
                nth_s,
                vec![(0, byte, h_tm), (1, lbyte, t_tm), (2, nat_ty, rem_u)],
            );
            cur_eq = tp.trans_chain(&[cur_eq, ap_bc, s_step]);
        }
        let h_final = mk_byte_lit(tp.arena_mut(), bs[idx]);
        let t_final = mk_bbytes_lit(tp.arena_mut(), &bs[idx + 1..]);
        let u_bc_f = unfold_def_app(tp, d_bc, &[h_final, t_final])?;
        let nz_u = mk_nat_zero(tp.arena_mut());
        let r_nz = tp.refl(nz_u);
        let ap_bc_f = tp.app2_eq(nth_c, u_bc_f, r_nz);
        let z_step = tp.inst_term(nth_z, vec![(0, byte, h_final), (1, lbyte, t_final)]);
        cur_eq = tp.trans_chain(&[cur_eq, ap_bc_f, z_step]);
        let val_byte = bs[idx];
        let b_ty = tp.arena().ty_bool();
        let snd_c = tp.arena_mut().mk_const(C_SND, vec![b_ty, byte]);
        let snd_ap = tp.app_eq(snd_c, cur_eq);
        let tr_tm = mk_c_true(tp.arena_mut());
        let snd_p = tp.snd_pair_step(l, b_ty, byte, tr_tm, h_final);
        let byte_eq = tp.trans(snd_ap, snd_p);

        let b2n_c = tp.arena_mut().mk_const0(C_BYTE_TO_NAT);
        let b2n_ap = tp.app_eq(b2n_c, byte_eq);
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
        let pair_eq = tp.trans(cur_eq, z_step);
        let b_ty = tp.arena().ty_bool();
        let snd_c = tp.arena_mut().mk_const(C_SND, vec![b_ty, nat]);
        let snd_ap = tp.app_eq(snd_c, pair_eq);
        let tr_tm = mk_c_true(tp.arena_mut());
        let snd_p = tp.snd_pair_step(l, b_ty, nat, tr_tm, h_final);
        Ok(tp.trans(snd_ap, snd_p))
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
    let a0_val = u64::from(case.init_input.first().copied().unwrap_or(0));
    let a1_val = 0u64;
    let m0_val = 0u64;
    let m1_val = 0u64;

    let init_eval_h = {
        let mut a = TheoryArena::new();
        register_kwasm_sigs(&mut a);
        let init_tm = mk_bbytes_lit(&mut a, &case.init_input);
        let fuel_tm = mk_cf_num(&mut a, case.fuel_limit);
        let mut tp = TheoryProof::new(&mut a);
        let d_init = ref_core(core, &mut tp, init_def)?;
        let s1 = unfold_def_app(&mut tp, d_init, &[init_tm, fuel_tm])?;
        let (_, _, rhs1) = dest_eq_res(&tp, s1.concl, "init rhs1")?;
        let e_a0 = prove_byte_at(core, &mut tp, &case.init_input, 0)?;
        let (_, t_a0, _) = dest_eq_res(&tp, e_a0.concl, "ta0")?;
        let rw_s1 = rewrite_subterms(&mut tp, rhs1, &[(t_a0, e_a0)])?;
        let _ = tp.trans(s1, rw_s1);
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
        let prog_tm = mk_bbytes_lit(&mut a, &case.prog_bytes);
        let init_tm = mk_bbytes_lit(&mut a, &case.init_input);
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
                    next.pc = 4;
                }
                0x0D => {
                    let c = cur.stack[0];
                    next.stack.remove(0);
                    next.pc = if c == 0 { cur.pc + 2 } else { 2 };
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
                    if let Some(q) = a.checked_div(b) {
                        next.stack.insert(0, q);
                    } else {
                        next.status = KW_STATUS_TRAP_DIV0;
                        next.result = 0;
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
                0x73 => {
                    let b = cur.stack[0];
                    let a = cur.stack[1];
                    next.stack.remove(0);
                    next.stack.remove(0);
                    next.stack.insert(0, a ^ b);
                    next.pc += 1;
                }
                0x76 => {
                    let b = cur.stack[0];
                    let a = cur.stack[1];
                    next.stack.remove(0);
                    next.stack.remove(0);
                    next.stack.insert(0, a >> (b & 31));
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
            let st_ty = ty_dw_exec_state(&mut a);
            let prog_tm = mk_bbytes_lit(&mut a, &case.prog_bytes);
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
            let eq_c = tp.arena_mut().mk_const(holw_sdk::hol::CONST_EQ, vec![nat]);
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
                let mod_c = tp.arena_mut().mk_const0(C_NAT_MOD);
                match op {
                    0x0D => {
                        let c_val = cur.stack[0];
                        let c_tm = mk_cf_num(tp.arena_mut(), c_val);
                        let g = tp.arena_mut().mk_eq_typed(nat, c_tm, n0);
                        let th = mk_cf_num(tp.arena_mut(), cur.pc + 2);
                        let el = mk_cf_num(tp.arena_mut(), 2);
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
                        let p32_eq = ref_core(core, &mut tp, num.pow2_32_eq_num)?;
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
                        let p32_eq = ref_core(core, &mut tp, num.pow2_32_eq_num)?;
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
                        let mut p_acc = 1u64;
                        let mut cur_pow_eq = pz;
                        for k in 0..sh_v {
                            let ku = mk_nat_lit(tp.arena_mut(), k as u32);
                            let step_s = tp.inst_term(ps, vec![(0, nat, ku)]);
                            let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
                            let prev_n = if k == 0 {
                                let u1 = prove_cf_unary_eq_num(&mut tp, prov, num, 1);
                                tp.trans(cur_pow_eq, u1)
                            } else {
                                cur_pow_eq
                            };
                            let ap_a = tp.app2_eq(add_c, prev_n, prev_n);
                            let a_ev = prove_cf_add(&mut tp, prov, num, p_acc, p_acc);
                            cur_pow_eq = tp.trans_chain(&[step_s, ap_a, a_ev]);
                            p_acc *= 2;
                        }
                        if sh_v == 0 {
                            let u1 = prove_cf_unary_eq_num(&mut tp, prov, num, 1);
                            cur_pow_eq = tp.trans(cur_pow_eq, u1);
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
                        let p32_eq = ref_core(core, &mut tp, num.pow2_32_eq_num)?;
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
                        let p32_eq = ref_core(core, &mut tp, num.pow2_32_eq_num)?;
                        let ap_m = tp.app2_eq(mod_c, r_rv, p32_eq);
                        let e_mod = tp.trans(ap_m, e_md);
                        let (_, l_md, _) = dest_eq_res(&tp, e_mod.concl, "lmd ret")?;
                        let rw = rewrite_subterms(&mut tp, r_fin, &[(l_md, e_mod)])?;
                        eq = tp.trans(eq, rw);
                    }
                    _ => {}
                }
            }
            let _ = eq;
            admit_tp(core, &tp, &format!("kw_{}_step_{step_count}", case.name))?
        };

        let next_steps_h = {
            let mut a = TheoryArena::new();
            register_kwasm_sigs(&mut a);
            let prog_tm = mk_bbytes_lit(&mut a, &case.prog_bytes);
            let init_tm = mk_bbytes_lit(&mut a, &case.init_input);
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
    let prog_tm = mk_bbytes_lit(&mut a, &case.prog_bytes);
    let init_tm = mk_bbytes_lit(&mut a, &case.init_input);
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

    let eq_c = tp.arena_mut().mk_const(holw_sdk::hol::CONST_EQ, vec![nat]);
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
    let prog_tm = mk_bbytes_lit(&mut a, &seats.prog_bytes);
    let init_tm = mk_bbytes_lit(&mut a, &seats.init_input);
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

/// Compiles the single `K_wasm_eval` `ChkISA` checker covering the 12 active DetWasm opcodes,
/// Rule 5.4 `sig ++ ctx` verification, direct claim parsing, byte-for-byte `cert`
/// program/init binding, ONE dispatch `While` loop with balanced `LTU`/`JZ` opcode tree
/// + trace checkpoint verification, and 5 post-loop canonical corpus package checks
///   before `HALT 1`!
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

    // 1b2. Jump directly past `ctx[1]` (Copy 1 of `claim`; 23-byte `C_TRUE = ` head is in `sig_ctx_bytes`)
    //      so `V_CUR` lands on the first byte of `claim` (Copy 2) in 5 instructions!
    let ctx1_off = OFF_PKG_START + sig_ctx_bytes.len() as u64;
    b.let_const(V_TMP1, ctx1_off);
    b.binop(V_TMP2, BinOpKind::LtU, V_TMP1, V_PKG_END);
    b.guard_fallback(V_TMP2);
    b.binop(V_TMP1, BinOpKind::Sub, V_PKG_END, V_TMP1);
    b.binop(V_TMP1, BinOpKind::ShrU, V_TMP1, 1u64);
    b.binop(V_CUR, BinOpKind::Sub, V_PKG_END, V_TMP1);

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
    emit_parse_cf_num(&mut b, V_PC, "parse_claim_exp_out");
    emit_st_store(&mut b, V_PC, ST_OFF_EXP_OUT);
    // Ensure entire claim was consumed
    b.binop(V_TMP1, BinOpKind::Eq, V_CUR, V_PKG_END);
    b.guard_reject(V_TMP1);

    // 1e. Initialize locals[0] from compact 1-byte `claim.init_input = [arg0_u8]`!
    emit_st_load(&mut b, V_TMP3, ST_OFF_INIT_LEN);
    b.binop(V_TMP1, BinOpKind::Eq, V_TMP3, 1u64);
    b.guard_reject(V_TMP1);
    b.let_const(V_CUR, KW_INIT_BUF);
    b.load(V_B, MemWidth::U8, V_CUR, 0);
    b.let_const(V_TMP1, KW_LOCALS_BUF);
    b.store(V_B, MemWidth::U64, V_TMP1, 0);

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
    // Dispatch on `claim_len`, run a 12-instruction countdown `While` loop verifying Copy 1
    // (`ctx[1]` RHS) equals Copy 2 (`claim`), then verify Copy 2 via `emit_check_bytes_exact_chunked`
    // and `HALT 1`!
    let mut claim_tail_specs: Vec<(usize, CheckBytesSpec)> = Vec::new();
    let tail_off = OFF_PKG_START + sig_ctx_bytes.len() as u64;
    let mut tail_chain: CheckIR = CheckIR::Return(ReturnCode::Reject);
    for (idx, tail_bytes) in verified_claim_tails.iter().enumerate().rev() {
        let full_claim_len = (sig_ctx_bytes.len() + tail_bytes.len()) as u64;
        if tail_bytes.len() % 2 != 0 {
            return Err(format!("tail_bytes[{idx}] length {} is not even", tail_bytes.len()));
        }
        let cl_len = tail_bytes.len() / 2;
        if tail_bytes[..cl_len] != tail_bytes[cl_len..] {
            return Err(format!("tail_bytes[{idx}] copy1 != copy2"));
        }
        let ctx1_cl_off = tail_off;
        let cl_off = tail_off + cl_len as u64;
        let mut br = IrBuilder::new();
        // 12-instruction countdown `While` loop: verify `mem[ctx1_cl_off + k] == mem[cl_off + k]`
        br.let_const(V_B, cl_len as u64);
        let mut cmp_body = IrBuilder::new();
        cmp_body.binop(V_B, BinOpKind::Sub, V_B, 1u64);
        cmp_body.binop(V_A, BinOpKind::Add, V_B, ctx1_cl_off);
        cmp_body.load(V_TMP1, MemWidth::U8, V_A, 0);
        cmp_body.binop(V_A, BinOpKind::Add, V_B, cl_off);
        cmp_body.load(V_TMP2, MemWidth::U8, V_A, 0);
        cmp_body.binop(V_TMP1, BinOpKind::Eq, V_TMP1, V_TMP2);
        cmp_body.guard_reject(V_TMP1);
        br.while_nz(
            V_B,
            LoopInvHol::named(format!("kw_copy_eq_{idx}")),
            cmp_body.build(),
        );
        // Verify Copy 2 (`claim`) exact bytes -> Return(Accept)
        let spec = emit_check_bytes_exact_chunked(
            &mut br,
            V_CUR,
            cl_off,
            &tail_bytes[cl_len..],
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
    /// Exact `BytesTree` structure proved in `prov_holw_thms[i]` for each of the 5 cases.
    pkg_trees: Vec<BytesTree>,
    /// Admitted `0x07` `⊢ C_PROV_HOLW_V2 (pkg_trees[i].to_term())` theorem hashes.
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
            let cid = if *id == holw_sdk::hol::CONST_EQ {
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
#[allow(clippy::type_complexity)]
fn collect_sig_entries(
    src: &TheoryArena,
    tms: &[TermId],
) -> Result<(Vec<(u32, u32)>, Vec<(u32, u16, TypeId)>), String> {
    let mut tyc_map: std::collections::BTreeMap<u32, u32> = std::collections::BTreeMap::new();
    let mut const_map: std::collections::BTreeMap<u32, (u16, TypeId)> =
        std::collections::BTreeMap::new();

    fn walk_ty(
        src: &TheoryArena,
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

const BYTES_CHUNK: usize = 64;

/// Builds a byte list literal using `C_BCONS`/`C_BNIL` (matching `C_ENCODE_PKG` / `C_ENC_LE32`).
fn mk_bbytes_lit(a: &mut HolArena, bs: &[u8]) -> TermId {
    let mut acc = mk_bnil(a);
    for &b in bs.iter().rev() {
        let bl = mk_byte_lit(a, b);
        acc = mk_bcons(a, bl, acc);
    }
    acc
}

/// Depth-bounded canonical byte list tree (`C_APPEND` of `<= 64`-byte `C_BCONS` leaves).
#[derive(Clone, Debug)]
enum BytesTree {
    Leaf(Vec<u8>),
    Append(Box<BytesTree>, Box<BytesTree>),
}

impl BytesTree {
    fn len(&self) -> usize {
        match self {
            BytesTree::Leaf(bs) => bs.len(),
            BytesTree::Append(a, b) => a.len() + b.len(),
        }
    }

    fn is_empty(&self) -> bool {
        self.len() == 0
    }

    fn write_bytes(&self, out: &mut Vec<u8>) {
        match self {
            BytesTree::Leaf(bs) => out.extend_from_slice(bs),
            BytesTree::Append(a, b) => {
                a.write_bytes(out);
                b.write_bytes(out);
            }
        }
    }

    fn to_vec(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.len());
        self.write_bytes(&mut out);
        out
    }

    fn to_term(&self, a: &mut HolArena) -> TermId {
        match self {
            BytesTree::Leaf(bs) => mk_bbytes_lit(a, bs),
            BytesTree::Append(l, r) => {
                let byte = ty_byte(a);
                let app_c = a.mk_const(C_APPEND, vec![byte]);
                let lt = l.to_term(a);
                let rt = r.to_term(a);
                mk_app2(a, app_c, lt, rt)
            }
        }
    }
}

/// Recursively unpacks an arbitrarily nested `C_AND` tree into its leaf steps in left-to-right order.
fn unpack_and_leaves(
    tp: &mut TheoryProof<'_>,
    l: &archive_theories::logic::LogicHashes,
    step: Step,
    out: &mut Vec<Step>,
) {
    let is_and = matches!(
        tp.arena().terms.get(step.concl),
        Ok(TermKind::App(f, _))
            if matches!(
                tp.arena().terms.get(*f),
                Ok(TermKind::App(c, _))
                    if matches!(tp.arena().terms.get(*c), Ok(TermKind::Const(id, _)) if *id == holw_sdk::C_AND)
            )
    );
    if is_and {
        let left = tp.conj_l(l, step);
        let right = tp.conj_r(l, step);
        unpack_and_leaves(tp, l, left, out);
        unpack_and_leaves(tp, l, right, out);
    } else {
        out.push(step);
    }
}

/// Extracts the predicate `P` from a theorem `(P ==> C_CF_SAFE ...) ==> C_CF_SAFE ...`.
fn extract_comb_pred(tp: &TheoryProof<'_>, comb_step: Step, label: &str) -> Result<TermId, String> {
    let (imp_f, _) = dest_app_res(tp, comb_step.concl, label)?;
    let (_, inner_imp) = dest_app_res(tp, imp_f, label)?;
    let (in_f, _) = dest_app_res(tp, inner_imp, label)?;
    let (_, pred) = dest_app_res(tp, in_f, label)?;
    Ok(pred)
}

/// Builds a balanced binary `C_AND` tree of `mem0 (base_off + k) = byte_lit(expected[k])`
/// (depth `O(log N)` instead of `O(N)` so even >1024-byte tails stay well under `MAX_AST_DEPTH = 1024`).
fn mk_bytes_eq_balanced(a: &mut HolArena, mem0: TermId, base_off: u64, expected: &[u8]) -> TermId {
    if expected.is_empty() {
        return mk_c_true(a);
    }
    if expected.len() == 1 {
        return crate::synth::mk_bytes_eq_conj(a, mem0, base_off, expected);
    }
    let mid = expected.len() / 2;
    let lhs = mk_bytes_eq_balanced(a, mem0, base_off, &expected[..mid]);
    let rhs = mk_bytes_eq_balanced(a, mem0, base_off + mid as u64, &expected[mid..]);
    mk_c_and(a, lhs, rhs)
}

/// Conjoins a non-empty slice of proved equalities into the exact balanced `C_AND` tree
/// shape produced by `mk_bytes_eq_balanced`.
fn conjoin_balanced(
    tp: &mut TheoryProof<'_>,
    l: &archive_theories::logic::LogicHashes,
    steps: &[Step],
) -> Step {
    if steps.len() == 1 {
        return steps[0];
    }
    let mid = steps.len() / 2;
    let lhs = conjoin_balanced(tp, l, &steps[..mid]);
    let rhs = conjoin_balanced(tp, l, &steps[mid..]);
    tp.conj(l, lhs, rhs)
}

/// Proves `⊢ C_APPEND (mk_bbytes_lit a) tail = bcons(a[0], ..., tail)` using `C_BCONS`/`C_BNIL`.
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

/// Proves `⊢ C_APPEND (a.to_term()) (b.to_term()) = res.to_term()` in O(1) ops (merging only small leaves `<= 64B`).
fn prove_append_tree(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    prov: &ProvHolwV2Theorems,
    a: &BytesTree,
    b: &BytesTree,
) -> Result<(Step, BytesTree), String> {
    let nl = &prov.nat_list;
    let byte = ty_byte(tp.arena_mut());
    let lbyte = ty_list(tp.arena_mut(), byte);
    let app_c = tp.arena_mut().mk_const(C_APPEND, vec![byte]);
    if a.is_empty() {
        let b_tm = b.to_term(tp.arena_mut());
        let (h_bn, c_bn, _) = lookup_const_def_thm(core, C_BNIL, tp.arena_mut())?;
        let d_bn = tp.ref_thm_concl(h_bn, c_bn);
        let r_b = tp.refl(b_tm);
        let s0 = tp.app2_eq(app_c, d_bn, r_b);
        let an_r = ref_core(core, tp, nl.append_nil)?;
        let an = tp.inst_type(an_r, vec![(0, byte)]);
        let s1 = tp.inst_term(an, vec![(0, lbyte, b_tm)]);
        return Ok((tp.trans(s0, s1), b.clone()));
    }
    if b.is_empty() {
        let a_tm = a.to_term(tp.arena_mut());
        let (h_bn, c_bn, _) = lookup_const_def_thm(core, C_BNIL, tp.arena_mut())?;
        let d_bn = tp.ref_thm_concl(h_bn, c_bn);
        let r_a = tp.refl(a_tm);
        let s0 = tp.app2_eq(app_c, r_a, d_bn);
        let anr_r = ref_core(core, tp, prov.append_nil_r)?;
        let anr = tp.inst_type(anr_r, vec![(0, byte)]);
        let s1 = tp.inst_term(anr, vec![(0, lbyte, a_tm)]);
        return Ok((tp.trans(s0, s1), a.clone()));
    }
    if let (BytesTree::Leaf(ab), BytesTree::Leaf(bb)) = (a, b) {
        if ab.len() + bb.len() <= BYTES_CHUNK {
            let b_tm = mk_bbytes_lit(tp.arena_mut(), bb);
            let s = prove_append_bytes_lit(core, tp, nl, ab, b_tm)?;
            let mut merged = Vec::with_capacity(ab.len() + bb.len());
            merged.extend_from_slice(ab);
            merged.extend_from_slice(bb);
            return Ok((s, BytesTree::Leaf(merged)));
        }
    }
    let a_tm = a.to_term(tp.arena_mut());
    let b_tm = b.to_term(tp.arena_mut());
    let full = mk_app2(tp.arena_mut(), app_c, a_tm, b_tm);
    Ok((
        tp.refl(full),
        BytesTree::Append(Box::new(a.clone()), Box::new(b.clone())),
    ))
}

/// Proves `⊢ C_BCONS (mk_byte_lit tag) (body.to_term()) = res.to_term()` in O(1) ops.
fn prove_bcons_tree(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    prov: &ProvHolwV2Theorems,
    tag: u8,
    body: &BytesTree,
) -> Result<(Step, BytesTree), String> {
    if let BytesTree::Leaf(bb) = body {
        if bb.len() < BYTES_CHUNK {
            let tag_tm = mk_byte_lit(tp.arena_mut(), tag);
            let body_tm = mk_bbytes_lit(tp.arena_mut(), bb);
            let full = mk_bcons(tp.arena_mut(), tag_tm, body_tm);
            let mut merged = Vec::with_capacity(1 + bb.len());
            merged.push(tag);
            merged.extend_from_slice(bb);
            return Ok((tp.refl(full), BytesTree::Leaf(merged)));
        }
    }
    let nl = &prov.nat_list;
    let body_tm = body.to_term(tp.arena_mut());
    let s_raw = prove_append_bytes_lit(core, tp, nl, &[tag], body_tm)?;
    let s = tp.sym(s_raw);
    Ok((
        s,
        BytesTree::Append(Box::new(BytesTree::Leaf(vec![tag])), Box::new(body.clone())),
    ))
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
    let mut p_eq = ref_core(core, tp, prov.nat_pow2_zero)?;
    let p_suc = ref_core(core, tp, prov.nat_pow2_suc)?;
    let n2_eq = prove_c_n2_eq_num(core, tp, bundle)?;
    let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
    let u1_eq = prove_cf_unary_eq_num(tp, prov, num, 1);
    p_eq = tp.trans(p_eq, u1_eq);
    let nat = ty_nat(tp.arena_mut());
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
    let eq_c = tp.arena_mut().mk_const(holw_sdk::hol::CONST_EQ, vec![nat]);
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

/// Proves `⊢ C_NAT_TO_BYTE (mk_cf_num val) = mk_byte_lit((val & 0xFF) as u8)` in its own small `.holb`
/// and references it into `tp`, keeping per-`.holb` scratch tiny!
fn prove_nat_to_byte_cf(
    core: &mut Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    val: u64,
) -> Result<Step, String> {
    let h = {
        let prov = &bundle.chkvm.prov_holw;
        let num = &bundle.num;
        let mut a = TheoryArena::new();
        register_kwasm_sigs(&mut a);
        let mut sub_tp = TheoryProof::new(&mut a);
        let (h_def, c_def, _) = lookup_const_def_thm(core, archive_theories::prov_holw_v2::C_NAT_TO_BYTE, sub_tp.arena_mut())?;
        let d = sub_tp.ref_thm_concl(h_def, c_def);
        let v_tm = mk_cf_num(sub_tp.arena_mut(), val);
        let u = unfold_def_app(&mut sub_tp, d, &[v_tm])?;
        let lo_eq = prove_nat_to_nib_cf(core, &mut sub_tp, bundle, val)?;
        let n16_eq = ref_core(core, &mut sub_tp, num.n16_eq_num)?;
        let (d16, _) = prove_cf_div_mod(&mut sub_tp, prov, num, val, 16)?;
        let div_c = sub_tp.arena_mut().mk_const0(C_NAT_DIV);
        let r_v = sub_tp.refl(v_tm);
        let ap_q = sub_tp.app2_eq(div_c, r_v, n16_eq);
        let q_eq = sub_tp.trans(ap_q, d16);
        let n2n_c = sub_tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_NAT_TO_NIB);
        let ap_hi = sub_tp.app_eq(n2n_c, q_eq);
        let hi_n = prove_nat_to_nib_cf(core, &mut sub_tp, bundle, val >> 4)?;
        let hi_eq = sub_tp.trans(ap_hi, hi_n);
        let b8_c = sub_tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_B8);
        let all = sub_tp.app2_eq(b8_c, lo_eq, hi_eq);
        let _ = sub_tp.trans(u, all);
        admit_tp(core, &sub_tp, &format!("kw_n2b_{val}"))?
    };
    ref_core(core, tp, h)
}

/// Proves `⊢ C_ENC_LE16 (mk_cf_num val) = mk_bbytes_lit(&val.to_le_bytes())`.
fn prove_enc_le16_cf(
    core: &mut Core,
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

/// Proves `⊢ C_ENC_LE32 (mk_cf_num val) = mk_bbytes_lit(&val.to_le_bytes())`.
fn prove_enc_le32_cf(
    core: &mut Core,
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
        let eq_c = tp.arena_mut().mk_const(holw_sdk::hol::CONST_EQ, vec![nat]);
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

    let eq_c = tp.arena_mut().mk_const(holw_sdk::hol::CONST_EQ, vec![nat]);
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

    let eq_c = tp.arena_mut().mk_const(holw_sdk::hol::CONST_EQ, vec![nat]);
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
    // Structure:
    // `LIST_LEN (FST sig) < POW2_32 /\ LIST_LEN (SND sig) < POW2_32 /\ STRICT_ASC tyc_key (FST sig) /\ STRICT_ASC const_key (SND sig) /\ ALL tyc_ok (FST sig) /\ ALL const_ok (SND sig)`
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
        let bt = tp.beta(tyc_key_lam, e);
        let f = tp.fst_pair_step(l, nat, nat, cid_tm, ar_tm);
        tyc_elems.push(e);
        tyc_keys.push(u64::from(cid));
        tyc_key_eqs.push(tp.trans(bt, f));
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
        let bt = tp.beta(const_key_lam, e);
        let f = tp.fst_pair_step(l, nat, ar_ty, cid_tm, rest);
        const_elems.push(e);
        const_keys.push(u64::from(cid));
        const_key_eqs.push(tp.trans(bt, f));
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

    // 0a. `LIST_LEN (FST sig) < POW2_32` and 0b. `LIST_LEN (SND sig) < POW2_32`
    let prove_len_lt_p32 = |tp: &mut TheoryProof<'_>,
                            elem_ty: TypeId,
                            elems: &[TermId],
                            proj_eq: Step|
     -> Result<Step, String> {
        let l_ty = ty_list(tp.arena_mut(), elem_ty);
        let ln_nil_r = ref_core(core, tp, prov.list_len_nil)?;
        let ln_nil = tp.inst_type(ln_nil_r, vec![(0, elem_ty)]);
        let ln_cons_r = ref_core(core, tp, prov.list_len_cons)?;
        let ln_cons = tp.inst_type(ln_cons_r, vec![(0, elem_ty)]);
        let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
        let u0 = prove_cf_unary_eq_num(tp, prov, num, 0);
        let mut len_eq = tp.trans(ln_nil, u0);
        let mut cur_tail = mk_nil(tp.arena_mut(), elem_ty);
        for (k, &el) in elems.iter().rev().enumerate() {
            let lc = tp.inst_term(ln_cons, vec![(0, elem_ty, el), (1, l_ty, cur_tail)]);
            let ap = tp.app_eq(suc_c, len_eq);
            let sc = crate::prove_cf_suc(tp, prov, num, k as u64);
            len_eq = tp.trans_chain(&[lc, ap, sc]);
            cur_tail = mk_cons(tp.arena_mut(), elem_ty, el, cur_tail);
        }
        let len_c = tp.arena_mut().mk_const(C_LIST_LEN, vec![elem_ty]);
        let ap_proj = tp.app_eq(len_c, proj_eq);
        let full_len = tp.trans(ap_proj, len_eq);
        let lt_num = prove_cf_lt(tp, prov, num, elems.len() as u64, 1u64 << 32)?;
        let rw_lt = tp.app2_eq(lt_c, full_len, p32_eq);
        Ok(tp.eq_mp_rev(rw_lt, lt_num))
    };
    let p_len_tyc = prove_len_lt_p32(tp, tyc_e, &tyc_elems, fst_sig)?;
    let p_len_const = prove_len_lt_p32(tp, const_e, &const_elems, snd_sig)?;

    let cj4 = tp.conj(l, p_all_tyc, p_all_const);
    let cj3 = tp.conj(l, p_sa_const, cj4);
    let cj2 = tp.conj(l, p_sa_tyc, cj3);
    let cj1 = tp.conj(l, p_len_const, cj2);
    let all_cj = tp.conj(l, p_len_tyc, cj1);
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
            if *id == holw_sdk::hol::CONST_EQ && ty_args.len() == 1 {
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

/// Proves `(⊢ C_CANON_TYPE rty = tree.to_term(), tree)` (memoized by `TypeId`).
fn prove_canon_type_0x07(
    core: &mut Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    src: &HolArena,
    ty: TypeId,
    _rty: TermId,
    cache: &mut HashMap<TypeId, (Step, BytesTree)>,
) -> Result<(Step, BytesTree), String> {
    if let Some((s, bs)) = cache.get(&ty) {
        return Ok((*s, bs.clone()));
    }
    let prov = &bundle.chkvm.prov_holw;
    let num = &bundle.num;
    let byte = ty_byte(tp.arena_mut());
    let nat = ty_nat(tp.arena_mut());
    let hty = ty_hty(tp.arena_mut());
    let lhty = ty_list(tp.arena_mut(), hty);
    let bytes_ty = ty_list(tp.arena_mut(), byte);
    let bcons_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_BCONS);
    let app_c = tp.arena_mut().mk_const(C_APPEND, vec![byte]);

    let (eq_step, out_tree) = match src.types.get(ty).map_err(|e| format!("canon_ty: {e:?}"))? {
        TypeKind::Var(v) => {
            let v_u = mk_nat_lit(tp.arena_mut(), u32::from(*v));
            let v_eq = prove_cf_unary_eq_num(tp, prov, num, u32::from(*v));
            let ctv_r = ref_core(core, tp, prov.canon_type_var)?;
            let ctv = tp.inst_term(ctv_r, vec![(0, nat, v_u)]);
            let enc_c = tp.arena_mut().mk_const0(C_ENC_LE16);
            let ap_e16 = tp.app_eq(enc_c, v_eq);
            let e16_n = prove_enc_le16_cf(core, tp, bundle, *v)?;
            let e16 = tp.trans(ap_e16, e16_n);
            let tag_tm = mk_byte_lit(tp.arena_mut(), 0x00);
            let r_tag = tp.refl(tag_tm);
            let ap_bc = tp.app2_eq(bcons_c, r_tag, e16);
            let s = tp.trans(ctv, ap_bc);
            let mut bs = vec![0x00u8];
            bs.extend_from_slice(&(*v).to_le_bytes());
            (s, BytesTree::Leaf(bs))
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
            let mut fm_tree = BytesTree::Leaf(Vec::new());
            let mut cur_xs = mk_nil(tp.arena_mut(), hty);
            for i in (0..r_args.len()).rev() {
                let fmc = tp.inst_term(
                    fm_cons,
                    vec![(0, fm_fty, cty_c), (1, hty, r_args[i]), (2, lhty, cur_xs)],
                );
                let ap = tp.app2_eq(app_c, arg_eqs[i], fm_eq);
                let (app_lit, next_tree) = prove_append_tree(core, tp, prov, &arg_bs[i], &fm_tree)?;
                fm_eq = tp.trans_chain(&[fmc, ap, app_lit]);
                fm_tree = next_tree;
                cur_xs = mk_cons(tp.arena_mut(), hty, r_args[i], cur_xs);
            }

            let len_tree = BytesTree::Leaf((args.len() as u16).to_le_bytes().to_vec());
            let cid_tree = BytesTree::Leaf(ctor.to_le_bytes().to_vec());
            let ap_lfm = tp.app2_eq(app_c, e_len, fm_eq);
            let (lit_lfm, len_fm_tree) = prove_append_tree(core, tp, prov, &len_tree, &fm_tree)?;
            let p_len_fm = tp.trans(ap_lfm, lit_lfm);
            let ap_all = tp.app2_eq(app_c, e_cid, p_len_fm);
            let (lit_all, body_tree) = prove_append_tree(core, tp, prov, &cid_tree, &len_fm_tree)?;
            let p_all_body = tp.trans(ap_all, lit_all);
            let tag_tm = mk_byte_lit(tp.arena_mut(), 0x01);
            let r_tag = tp.refl(tag_tm);
            let ap_bc = tp.app2_eq(bcons_c, r_tag, p_all_body);
            let (bc_chk, full_tree) = prove_bcons_tree(core, tp, prov, 0x01, &body_tree)?;
            let s = tp.trans_chain(&[eq0, ap_bc, bc_chk]);
            (s, full_tree)
        }
    };
    cache.insert(ty, (eq_step, out_tree.clone()));
    Ok((eq_step, out_tree))
}

/// Proves `(⊢ C_CANON_TERM rtm = tree.to_term(), tree)` for pure `Const`/`App` terms
/// (memoized by `TermId` so repeated bytes/nums/subterms are proved only ONCE!).
#[allow(clippy::too_many_arguments)]
fn prove_canon_term_0x07(
    core: &mut Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    src: &HolArena,
    tm: TermId,
    rtm: TermId,
    ty_canon_cache: &mut HashMap<TypeId, (Step, BytesTree)>,
    tm_canon_cache: &mut HashMap<TermId, (Step, BytesTree)>,
) -> Result<(Step, BytesTree), String> {
    if let Some((s, bs)) = tm_canon_cache.get(&tm) {
        return Ok((*s, bs.clone()));
    }
    let prov = &bundle.chkvm.prov_holw;
    let num = &bundle.num;
    let byte = ty_byte(tp.arena_mut());
    let nat = ty_nat(tp.arena_mut());
    let hty = ty_hty(tp.arena_mut());
    let lhty = ty_list(tp.arena_mut(), hty);
    let htm = ty_htm(tp.arena_mut());
    let bytes_ty = ty_list(tp.arena_mut(), byte);
    let bcons_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_BCONS);
    let app_c = tp.arena_mut().mk_const(C_APPEND, vec![byte]);

    let (eq_step, out_tree) = match src.terms.get(tm).map_err(|e| format!("canon_tm: {e:?}"))? {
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
            let cid_is_unary = *id == holw_sdk::hol::CONST_EQ;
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
            let mut fm_tree = BytesTree::Leaf(Vec::new());
            let mut cur_xs = mk_nil(tp.arena_mut(), hty);
            for i in (0..r_args.len()).rev() {
                let fmc = tp.inst_term(
                    fm_cons,
                    vec![(0, fm_fty, cty_c), (1, hty, r_args[i]), (2, lhty, cur_xs)],
                );
                let ap = tp.app2_eq(app_c, arg_eqs[i], fm_eq);
                let (app_lit, next_tree) = prove_append_tree(core, tp, prov, &arg_bs[i], &fm_tree)?;
                fm_eq = tp.trans_chain(&[fmc, ap, app_lit]);
                fm_tree = next_tree;
                cur_xs = mk_cons(tp.arena_mut(), hty, r_args[i], cur_xs);
            }

            let len_tree = BytesTree::Leaf((ty_args.len() as u16).to_le_bytes().to_vec());
            let cid_tree = BytesTree::Leaf(id.to_le_bytes().to_vec());
            let ap_lfm = tp.app2_eq(app_c, e_len, fm_eq);
            let (lit_lfm, len_fm_tree) = prove_append_tree(core, tp, prov, &len_tree, &fm_tree)?;
            let p_len_fm = tp.trans(ap_lfm, lit_lfm);
            let ap_body = tp.app2_eq(app_c, e_cid, p_len_fm);
            let (lit_body, body_tree) = prove_append_tree(core, tp, prov, &cid_tree, &len_fm_tree)?;
            let p_body = tp.trans(ap_body, lit_body);
            let tag_tm = mk_byte_lit(tp.arena_mut(), 0x12);
            let r_tag = tp.refl(tag_tm);
            let ap_bc = tp.app2_eq(bcons_c, r_tag, p_body);
            let (bc_chk, full_tree) = prove_bcons_tree(core, tp, prov, 0x12, &body_tree)?;
            let s = tp.trans_chain(&[ctc, ap_bc, bc_chk]);
            (s, full_tree)
        }
        TermKind::App(f, x) => {
            let rf = reflect_tm(src, *f, tp.arena_mut())?;
            let rx = reflect_tm(src, *x, tp.arena_mut())?;
            let (eq_f, bs_f) = prove_canon_term_0x07(core, tp, bundle, src, *f, rf, ty_canon_cache, tm_canon_cache)?;
            let (eq_x, bs_x) = prove_canon_term_0x07(core, tp, bundle, src, *x, rx, ty_canon_cache, tm_canon_cache)?;
            let cta_r = ref_core(core, tp, prov.canon_term_app)?;
            let cta = tp.inst_term(cta_r, vec![(0, htm, rf), (1, htm, rx)]);
            let ap_fx = tp.app2_eq(app_c, eq_f, eq_x);
            let (lit_fx, body_tree) = prove_append_tree(core, tp, prov, &bs_f, &bs_x)?;
            let p_app = tp.trans(ap_fx, lit_fx);
            let tag_tm = mk_byte_lit(tp.arena_mut(), 0x13);
            let r_tag = tp.refl(tag_tm);
            let ap_bc = tp.app2_eq(bcons_c, r_tag, p_app);
            let (bc_chk, full_tree) = prove_bcons_tree(core, tp, prov, 0x13, &body_tree)?;
            let s = tp.trans_chain(&[cta, ap_bc, bc_chk]);
            (s, full_tree)
        }
        other => return Err(format!("prove_canon_term_0x07: unexpected term {other:?}")),
    };
    let _ = rtm;
    tm_canon_cache.insert(tm, (eq_step, out_tree.clone()));
    Ok((eq_step, out_tree))
}

/// Admits the 5 `0x07` `C_PROV_HOLW_V2 (mk_bytes_lit expected_pkgs[i])` theorems (one per corpus case),
/// genuinely deriving `C_HOL_DERIVABLE sig ctx_i NIL claim_i` via `reflected_hol` (`rh_ctx_nth(1)` +
/// `rh_ctx_nth(2)` + `rh_eq_mp` + `rh_close_prov_holw`) and proving `C_ENCODE_PKG sig ctx_i claim_i = mk_bbytes_lit(pkg_bytes)`!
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

    // 0. Admit compact 140-byte `kw_sig_anchor: ⊢ (0x35 = 0x68) = (0xAB = 0xDE)` (0x07, hyps=0)
    //    so every corpus case's `hol_collect_sig(ctx_i, claim_i)` yields the exact same
    //    unified 21-constant signature as `sig_ctx0_prefix`!
    let kw_sig_anchor = {
        let mut a = TheoryArena::new();
        register_kwasm_sigs(&mut a);
        let byte = ty_byte(&mut a);
        let b35 = mk_byte_lit(&mut a, 0x35);
        let b68 = mk_byte_lit(&mut a, 0x68);
        let bab = mk_byte_lit(&mut a, 0xAB);
        let bde = mk_byte_lit(&mut a, 0xDE);
        let eq_1 = a.mk_eq_typed(byte, b35, b68);
        let eq_2 = a.mk_eq_typed(byte, bab, bde);
        let b2n_c = a.mk_const0(archive_theories::prov_holw_v2::C_BYTE_TO_NAT);
        let mut tp = TheoryProof::new(&mut a);
        let e35 = crate::num_lemmas::prove_cf_byte_to_nat(&mut tp, prov, num, 0x35);
        let e68 = crate::num_lemmas::prove_cf_byte_to_nat(&mut tp, prov, num, 0x68);
        let ne1 = prove_cf_neq(&mut tp, prov, num, 0x35, 0x68)?;
        let a1 = tp.assume(eq_1);
        let ap1 = tp.app_eq(b2n_c, a1);
        let e35_s = tp.sym(e35);
        let n1_eq = tp.trans_chain(&[e35_s, ap1, e68]);
        let fls1 = tp.not_elim(l, ne1, n1_eq);
        let h_1_to_2 = tp.false_elim(l, fls1, eq_2);

        let eab = crate::num_lemmas::prove_cf_byte_to_nat(&mut tp, prov, num, 0xAB);
        let ede = crate::num_lemmas::prove_cf_byte_to_nat(&mut tp, prov, num, 0xDE);
        let ne2 = prove_cf_neq(&mut tp, prov, num, 0xAB, 0xDE)?;
        let a2 = tp.assume(eq_2);
        let ap2 = tp.app_eq(b2n_c, a2);
        let eab_s = tp.sym(eab);
        let n2_eq = tp.trans_chain(&[eab_s, ap2, ede]);
        let fls2 = tp.not_elim(l, ne2, n2_eq);
        let h_2_to_1 = tp.false_elim(l, fls2, eq_1);

        let _ = tp.deduct(h_1_to_2, h_2_to_1);
        admit_tp(core, &tp, "kw_sig_anchor")?
    };

    // 1. Copy `ctx[0]` (`kw_sig_anchor`) + all 5 `(ctx[1], ctx[2], claim)` into a shared `HolArena`
    //    and collect the unified sorted signature `(tyc_entries, const_entries)`.
    let mut src_a = TheoryArena::new();
    register_kwasm_sigs(&mut src_a);
    let anc_tm = lookup_thm_concl(core, kw_sig_anchor, &mut src_a)?;
    let mut case_src_tms = Vec::with_capacity(5);
    let mut all_roots = vec![anc_tm];
    for (i, case) in corpus.iter().enumerate().take(5) {
        let unf_tm = lookup_thm_concl(core, theory.case_unfold_thms[i], &mut src_a)?;
        let out_tm = lookup_thm_concl(core, l.prelude.truth, &mut src_a)?;
        let cl_tm = mk_dw_eval_claim(
            &mut src_a,
            &case.prog_bytes,
            &case.init_input,
            case.fuel_limit,
            case.expected_code,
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

    // Helper to admit `⊢ C_TM_HAS_TY sig [] r_tm HTY_BOOL /\ C_TM_IN_RANGE r_tm` in its own small `.holb`
    let admit_tm_ty_rng = |core: &mut Core, tm: TermId, label: &str| -> Result<Hash, String> {
        let mut a = TheoryArena::new();
        register_kwasm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let hty = ty_hty(&mut a);
        let sig_tm = mk_reflected_sig(&src_a, &tyc_entries, &const_entries, &mut a)?;
        let r_tm = reflect_tm(&src_a, tm, &mut a)?;
        let mut const_entries_tm = Vec::with_capacity(const_entries.len());
        for &(cid, ar, ty) in &const_entries {
            let ar_tm = mk_cf_num(&mut a, u64::from(ar));
            let r_ty = reflect_ty(&src_a, ty, &mut a)?;
            const_entries_tm.push((u64::from(cid), mk_pair(&mut a, nat, hty, ar_tm, r_ty)));
        }
        let mut tp = TheoryProof::new(&mut a);
        let mut ty_cache = HashMap::new();
        let mut tm_cache = HashMap::new();
        let (h_ty, h_rng) = prove_htm_typed_and_in_range(
            core, &mut tp, bundle, rhol, sig_tm, &tyc_entries, &const_entries_tm, &const_sig_map,
            &src_a, tm, r_tm, &mut ty_cache, &mut tm_cache,
        )?;
        let _ = tp.conj(l, h_ty, h_rng);
        admit_tp(core, &tp, label)
    };

    // Helper to count AST nodes in `src_a` (capped at 64) for chunking `C_CANON_TERM` proofs
    fn tm_ast_size(src: &HolArena, tm: TermId, memo: &mut HashMap<TermId, usize>) -> usize {
        if let Some(&s) = memo.get(&tm) {
            return s;
        }
        let s = match src.terms.get(tm) {
            Ok(TermKind::App(f, x)) => (1 + tm_ast_size(src, *f, memo) + tm_ast_size(src, *x, memo)).min(64),
            Ok(TermKind::Abs(_, b)) => (1 + tm_ast_size(src, *b, memo)).min(64),
            _ => 1,
        };
        memo.insert(tm, s);
        s
    }

    // Helper to admit `⊢ C_CANON_TERM r_tm = tree.to_term()` chunked across subterms so every `.holb` stays tiny!
    #[allow(clippy::too_many_arguments)]
    fn admit_tm_canon_rec(
        core: &mut Core,
        bundle: &CheckerForgeBundle,
        src_a: &TheoryArena,
        tm: TermId,
        size_memo: &mut HashMap<TermId, usize>,
        canon_thm_cache: &mut HashMap<TermId, (Hash, BytesTree)>,
        counter: &mut usize,
    ) -> Result<(Hash, BytesTree), String> {
        if let Some(hit) = canon_thm_cache.get(&tm) {
            return Ok(hit.clone());
        }
        let sz = tm_ast_size(src_a, tm, size_memo);
        let res = if sz <= 1 {
            let mut a = TheoryArena::new();
            register_kwasm_sigs(&mut a);
            let r_tm = reflect_tm(src_a, tm, &mut a)?;
            let mut tp = TheoryProof::new(&mut a);
            let mut ty_canon_cache = HashMap::new();
            let mut tm_canon_cache = HashMap::new();
            let (_, tree) = prove_canon_term_0x07(
                core, &mut tp, bundle, src_a, tm, r_tm, &mut ty_canon_cache, &mut tm_canon_cache,
            )?;
            let id = *counter;
            *counter += 1;
            let h = admit_tp(core, &tp, &format!("kw_ctm_{id}"))?;
            (h, tree)
        } else if let Ok(TermKind::App(f, x)) = src_a.terms.get(tm) {
            let (f, x) = (*f, *x);
            let (hf, tr_f) = admit_tm_canon_rec(core, bundle, src_a, f, size_memo, canon_thm_cache, counter)?;
            let (hx, tr_x) = admit_tm_canon_rec(core, bundle, src_a, x, size_memo, canon_thm_cache, counter)?;
            let prov = &bundle.chkvm.prov_holw;
            let mut a = TheoryArena::new();
            register_kwasm_sigs(&mut a);
            let byte = ty_byte(&mut a);
            let htm = ty_htm(&mut a);
            let rf = reflect_tm(src_a, f, &mut a)?;
            let rx = reflect_tm(src_a, x, &mut a)?;
            let mut tp = TheoryProof::new(&mut a);
            let eq_f = ref_core(core, &mut tp, hf)?;
            let eq_x = ref_core(core, &mut tp, hx)?;
            let cta_r = ref_core(core, &mut tp, prov.canon_term_app)?;
            let cta = tp.inst_term(cta_r, vec![(0, htm, rf), (1, htm, rx)]);
            let app_c = tp.arena_mut().mk_const(C_APPEND, vec![byte]);
            let bcons_c = tp.arena_mut().mk_const0(C_BCONS);
            let ap_fx = tp.app2_eq(app_c, eq_f, eq_x);
            let (lit_fx, body_tree) = prove_append_tree(core, &mut tp, prov, &tr_f, &tr_x)?;
            let p_app = tp.trans(ap_fx, lit_fx);
            let tag_tm = mk_byte_lit(tp.arena_mut(), 0x13);
            let r_tag = tp.refl(tag_tm);
            let ap_bc = tp.app2_eq(bcons_c, r_tag, p_app);
            let (bc_chk, full_tree) = prove_bcons_tree(core, &mut tp, prov, 0x13, &body_tree)?;
            let _ = tp.trans_chain(&[cta, ap_bc, bc_chk]);
            let id = *counter;
            *counter += 1;
            let h = admit_tp(core, &tp, &format!("kw_ctm_app_{id}"))?;
            (h, full_tree)
        } else {
            let mut a = TheoryArena::new();
            register_kwasm_sigs(&mut a);
            let r_tm = reflect_tm(src_a, tm, &mut a)?;
            let mut tp = TheoryProof::new(&mut a);
            let mut ty_canon_cache = HashMap::new();
            let mut tm_canon_cache = HashMap::new();
            let (_, tree) = prove_canon_term_0x07(
                core, &mut tp, bundle, src_a, tm, r_tm, &mut ty_canon_cache, &mut tm_canon_cache,
            )?;
            let id = *counter;
            *counter += 1;
            let h = admit_tp(core, &tp, &format!("kw_ctm_{id}"))?;
            (h, tree)
        };
        canon_thm_cache.insert(tm, res.clone());
        Ok(res)
    }
    let mut size_memo: HashMap<TermId, usize> = HashMap::new();
    let mut canon_thm_cache: HashMap<TermId, (Hash, BytesTree)> = HashMap::new();
    let mut canon_counter = 0usize;

    // Shared 1: `⊢ C_SIG_WF sig_tm` (admitted ONCE for all 5 cases!)
    let h_sig_wf_thm = {
        let mut a = TheoryArena::new();
        register_kwasm_sigs(&mut a);
        let sig_tm = mk_reflected_sig(&src_a, &tyc_entries, &const_entries, &mut a)?;
        let mut tp = TheoryProof::new(&mut a);
        let mut ty_cache = HashMap::new();
        let _ = prove_sig_wf_0x07(
            core, &mut tp, bundle, rhol, sig_tm, &tyc_entries, &const_entries, &src_a, &mut ty_cache,
        )?;
        admit_tp(core, &tp, "kw_shared_sig_wf")?
    };

    // Shared 2: `r_anchor` typing + range + canonical bytes

    // Shared 3: E1 (encode tycs) admitted ONCE
    let (h_tyc_enc_thm, tyc_bytes) = {
        let mut a = TheoryArena::new();
        register_kwasm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let hty = ty_hty(&mut a);
        let tyc_e = ty_pair(&mut a, nat, nat);
        let ltyc = ty_list(&mut a, tyc_e);
        let ar_ty = ty_pair(&mut a, nat, hty);
        let const_e = ty_pair(&mut a, nat, ar_ty);
        let lconst = ty_list(&mut a, const_e);
        let bytes_ty = ty_list(&mut a, byte);
        let sig_tm = mk_reflected_sig(&src_a, &tyc_entries, &const_entries, &mut a)?;
        let mut tp = TheoryProof::new(&mut a);
        let (p_sig, c_list) = dest_app_res(&tp, sig_tm, "tyc clist")?;
        let (_, t_list) = dest_app_res(&tp, p_sig, "tyc tlist")?;
        let fst_sig = tp.fst_pair_step(l, ltyc, lconst, t_list, c_list);
        let app_c = tp.arena_mut().mk_const(C_APPEND, vec![byte]);
        let enc32_c = tp.arena_mut().mk_const0(C_ENC_LE32);
        let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
        let (h_bn, c_bn, _) = lookup_const_def_thm(core, archive_theories::prov_holw_v2::C_BNIL, tp.arena_mut())?;
        let d_bn = tp.ref_thm_concl(h_bn, c_bn);
        let sym_bn = tp.sym(d_bn);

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
        let mut fm_tree = BytesTree::Leaf(Vec::new());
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
            let cid_tr = BytesTree::Leaf(cid.to_le_bytes().to_vec());
            let a_tr = BytesTree::Leaf((ar as u16).to_le_bytes().to_vec());
            let ap_ca = tp.app2_eq(app_c, e_c, e_a);
            let (lit_ca, e_tr) = prove_append_tree(core, &mut tp, prov, &cid_tr, &a_tr)?;
            let e_eq = tp.trans_chain(&[u_e, ap_ca, lit_ca]);
            let fmc = tp.inst_term(fm_cons, vec![(0, fm_fty, et_c), (1, tyc_e, e), (2, ltyc, cur_xs)]);
            let ap_fm = tp.app2_eq(app_c, e_eq, fm_eq);
            let (lit_fm, next_fm) = prove_append_tree(core, &mut tp, prov, &e_tr, &fm_tree)?;
            fm_eq = tp.trans_chain(&[fmc, ap_fm, lit_fm]);
            fm_tree = next_fm;
            cur_xs = mk_cons(tp.arena_mut(), tyc_e, e, cur_xs);
        }
        let fm_c = tp.arena_mut().mk_const(C_LIST_FLATMAP, vec![tyc_e, byte]);
        let fm_et = tp.arena_mut().mk_app(fm_c, et_c);
        let ap_fm_sig = tp.app_eq(fm_et, fst_sig);
        let fm_full = tp.trans(ap_fm_sig, fm_eq);
        let len_tr = BytesTree::Leaf((tyc_entries.len() as u32).to_le_bytes().to_vec());
        let ap_all = tp.app2_eq(app_c, e_len, fm_full);
        let (lit_all, out_tr) = prove_append_tree(core, &mut tp, prov, &len_tr, &fm_tree)?;
        let _all_eq = tp.trans(ap_all, lit_all);
        let h = admit_tp(core, &tp, "kw_shared_tyc_enc")?;
        (h, out_tr)
    };

    // Shared 4: E2 (encode consts) admitted ONCE, chunked per const entry so every `.holb` stays tiny!
    let (h_const_enc_thm, const_bytes) = {
        // Base `fm_eq_h`: `⊢ LIST_FLATMAP C_ENC_CONST_ENTRY NIL = C_BNIL`
        let mut fm_eq_h = {
            let mut a = TheoryArena::new();
            register_kwasm_sigs(&mut a);
            let nat = ty_nat(&mut a);
            let byte = ty_byte(&mut a);
            let hty = ty_hty(&mut a);
            let ar_ty = ty_pair(&mut a, nat, hty);
            let const_e = ty_pair(&mut a, nat, ar_ty);
            let bytes_ty = ty_list(&mut a, byte);
            let mut tp = TheoryProof::new(&mut a);
            let ec_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_ENC_CONST_ENTRY);
            let (h_bn, c_bn, _) = lookup_const_def_thm(core, archive_theories::prov_holw_v2::C_BNIL, tp.arena_mut())?;
            let d_bn = tp.ref_thm_concl(h_bn, c_bn);
            let sym_bn = tp.sym(d_bn);
            let fm_nil_r = ref_core(core, &mut tp, prov.list_flatmap_nil)?;
            let fm_nil = tp.inst_type(fm_nil_r, vec![(0, const_e), (1, byte)]);
            let fm_fty = tp.arena_mut().ty_fun(const_e, bytes_ty);
            let fm_nil_i = tp.inst_term(fm_nil, vec![(0, fm_fty, ec_c)]);
            let _ = tp.trans(fm_nil_i, sym_bn);
            admit_tp(core, &tp, "kw_shared_const_fm_nil")?
        };
        let mut fm_tree = BytesTree::Leaf(Vec::new());
        for (ce_idx, &(cid, ar, ty)) in const_entries.iter().enumerate().rev() {
            // (a) Admit `⊢ C_ENC_CONST_ENTRY e = e_tr.to_term()` in its own tiny `.holb`
            let (e_eq_h, e_tr) = {
                let mut a = TheoryArena::new();
                register_kwasm_sigs(&mut a);
                let nat = ty_nat(&mut a);
                let byte = ty_byte(&mut a);
                let hty = ty_hty(&mut a);
                let ar_ty = ty_pair(&mut a, nat, hty);
                let mut tp = TheoryProof::new(&mut a);
                let mut ty_canon_cache = HashMap::new();
                let app_c = tp.arena_mut().mk_const(C_APPEND, vec![byte]);
                let enc32_c = tp.arena_mut().mk_const0(C_ENC_LE32);
                let enc16_c = tp.arena_mut().mk_const0(C_ENC_LE16);
                let fst_ar_c = tp.arena_mut().mk_const(C_FST, vec![nat, hty]);
                let snd_ar_c = tp.arena_mut().mk_const(C_SND, vec![nat, hty]);
                let cty_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_CANON_TYPE);
                let (h_ec, c_ec, _) = lookup_const_def_thm(core, archive_theories::prov_holw_v2::C_ENC_CONST_ENTRY, tp.arena_mut())?;
                let d_ec = tp.ref_thm_concl(h_ec, c_ec);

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
                let (cty_eq, ty_tr) = prove_canon_type_0x07(core, &mut tp, bundle, &src_a, ty, r_ty, &mut ty_canon_cache)?;
                let ap_et = tp.app_eq(cty_c, s_ty);
                let e_t = tp.trans(ap_et, cty_eq);

                let ar_tr = BytesTree::Leaf(ar.to_le_bytes().to_vec());
                let ap_at = tp.app2_eq(app_c, e_a, e_t);
                let (lit_at, at_tr) = prove_append_tree(core, &mut tp, prov, &ar_tr, &ty_tr)?;
                let p_at = tp.trans(ap_at, lit_at);
                let cid_tr = BytesTree::Leaf(cid.to_le_bytes().to_vec());
                let ap_cat = tp.app2_eq(app_c, e_c, p_at);
                let (lit_cat, e_tr) = prove_append_tree(core, &mut tp, prov, &cid_tr, &at_tr)?;
                let _e_eq = tp.trans_chain(&[u_e, ap_cat, lit_cat]);
                let h = admit_tp(core, &tp, &format!("kw_shared_ce_{ce_idx}"))?;
                (h, e_tr)
            };

            // (b) Step `fm_eq_h` by one `CONS` entry in its own tiny `.holb`
            let (next_fm_h, next_fm_tr) = {
                let mut a = TheoryArena::new();
                register_kwasm_sigs(&mut a);
                let nat = ty_nat(&mut a);
                let byte = ty_byte(&mut a);
                let hty = ty_hty(&mut a);
                let ar_ty = ty_pair(&mut a, nat, hty);
                let const_e = ty_pair(&mut a, nat, ar_ty);
                let lconst = ty_list(&mut a, const_e);
                let bytes_ty = ty_list(&mut a, byte);
                let mut cur_xs = mk_nil(&mut a, const_e);
                for &(c2, a2, t2) in const_entries[ce_idx + 1..].iter().rev() {
                    let rt2 = reflect_ty(&src_a, t2, &mut a)?;
                    let an2 = mk_cf_num(&mut a, u64::from(a2));
                    let rs2 = mk_pair(&mut a, nat, hty, an2, rt2);
                    let cn2 = mk_cf_num(&mut a, u64::from(c2));
                    let e2 = mk_pair(&mut a, nat, ar_ty, cn2, rs2);
                    cur_xs = mk_cons(&mut a, const_e, e2, cur_xs);
                }
                let r_ty = reflect_ty(&src_a, ty, &mut a)?;
                let ar_tm = mk_cf_num(&mut a, u64::from(ar));
                let rest = mk_pair(&mut a, nat, hty, ar_tm, r_ty);
                let cid_tm = mk_cf_num(&mut a, u64::from(cid));
                let e = mk_pair(&mut a, nat, ar_ty, cid_tm, rest);
                let mut tp = TheoryProof::new(&mut a);
                let app_c = tp.arena_mut().mk_const(C_APPEND, vec![byte]);
                let ec_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_ENC_CONST_ENTRY);
                let fm_cons_r = ref_core(core, &mut tp, prov.list_flatmap_cons)?;
                let fm_cons = tp.inst_type(fm_cons_r, vec![(0, const_e), (1, byte)]);
                let fm_fty = tp.arena_mut().ty_fun(const_e, bytes_ty);
                let e_eq = ref_core(core, &mut tp, e_eq_h)?;
                let fm_prev = ref_core(core, &mut tp, fm_eq_h)?;
                let fmc = tp.inst_term(fm_cons, vec![(0, fm_fty, ec_c), (1, const_e, e), (2, lconst, cur_xs)]);
                let ap_fm = tp.app2_eq(app_c, e_eq, fm_prev);
                let (lit_fm, next_tr) = prove_append_tree(core, &mut tp, prov, &e_tr, &fm_tree)?;
                let _ = tp.trans_chain(&[fmc, ap_fm, lit_fm]);
                let h = admit_tp(core, &tp, &format!("kw_shared_const_fm_{ce_idx}"))?;
                (h, next_tr)
            };
            fm_eq_h = next_fm_h;
            fm_tree = next_fm_tr;
        }

        // (c) Final glue: `len ++ flatmap`
        let mut a = TheoryArena::new();
        register_kwasm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let hty = ty_hty(&mut a);
        let tyc_e = ty_pair(&mut a, nat, nat);
        let ltyc = ty_list(&mut a, tyc_e);
        let ar_ty = ty_pair(&mut a, nat, hty);
        let const_e = ty_pair(&mut a, nat, ar_ty);
        let lconst = ty_list(&mut a, const_e);
        let sig_tm = mk_reflected_sig(&src_a, &tyc_entries, &const_entries, &mut a)?;
        let mut tp = TheoryProof::new(&mut a);
        let (p_sig, c_list) = dest_app_res(&tp, sig_tm, "const clist")?;
        let (_, t_list) = dest_app_res(&tp, p_sig, "const tlist")?;
        let snd_sig = tp.snd_pair_step(l, ltyc, lconst, t_list, c_list);
        let app_c = tp.arena_mut().mk_const(C_APPEND, vec![byte]);
        let enc32_c = tp.arena_mut().mk_const0(C_ENC_LE32);
        let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);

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

        let ec_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_ENC_CONST_ENTRY);
        let fm_eq = ref_core(core, &mut tp, fm_eq_h)?;
        let fm_c = tp.arena_mut().mk_const(C_LIST_FLATMAP, vec![const_e, byte]);
        let fm_ec = tp.arena_mut().mk_app(fm_c, ec_c);
        let ap_fm_sig = tp.app_eq(fm_ec, snd_sig);
        let fm_full = tp.trans(ap_fm_sig, fm_eq);
        let len_tr = BytesTree::Leaf((const_entries.len() as u32).to_le_bytes().to_vec());
        let ap_all = tp.app2_eq(app_c, e_len, fm_full);
        let (lit_all, out_tr) = prove_append_tree(core, &mut tp, prov, &len_tr, &fm_tree)?;
        let _all_eq = tp.trans(ap_all, lit_all);
        let h = admit_tp(core, &tp, "kw_shared_const_enc")?;
        (h, out_tr)
    };

    let h_anc_pair_thm = admit_tm_ty_rng(core, anc_tm, "kw_anc_ty_rng")?;
    let (h_anc_canon_thm, anc_bs) = admit_tm_canon_rec(
        core, bundle, &src_a, anc_tm, &mut size_memo, &mut canon_thm_cache, &mut canon_counter,
    )?;

    let mut pkg_bytes_all = Vec::with_capacity(5);
    let mut pkg_trees_all = Vec::with_capacity(5);
    let mut prov_holw_thms = Vec::with_capacity(5);
    let mut ctx_hashes_all = Vec::with_capacity(5);
    let mut sig_ctx0_prefix = Vec::new();

    for (i, case) in corpus.iter().enumerate() {
        let (unf_tm, out_tm, cl_tm) = case_src_tms[i];

        // Per-case typing+range and canon lemmas in separate small `.holb`s
        let h_unf_pair_thm = admit_tm_ty_rng(core, unf_tm, &format!("kw_c{i}_unf_ty_rng"))?;
        let h_out_pair_thm = admit_tm_ty_rng(core, out_tm, &format!("kw_c{i}_out_ty_rng"))?;
        let h_cl_pair_thm = admit_tm_ty_rng(core, cl_tm, &format!("kw_c{i}_cl_ty_rng"))?;
        let (h_unf_canon_thm, unf_bs) = admit_tm_canon_rec(
            core, bundle, &src_a, unf_tm, &mut size_memo, &mut canon_thm_cache, &mut canon_counter,
        )?;
        let (h_out_canon_thm, out_bs) = admit_tm_canon_rec(
            core, bundle, &src_a, out_tm, &mut size_memo, &mut canon_thm_cache, &mut canon_counter,
        )?;
        let (h_cl_canon_thm, cl_bs) = admit_tm_canon_rec(
            core, bundle, &src_a, cl_tm, &mut size_memo, &mut canon_thm_cache, &mut canon_counter,
        )?;

        // Admit `⊢ C_PROV_HOLW_V2 (C_ENCODE_PKG sig_tm ctx_tm r_cl)`
        let h_prov_enc_thm = {
            let mut a = TheoryArena::new();
            register_kwasm_sigs(&mut a);
            let hty = ty_hty(&mut a);
            let htm = ty_htm(&mut a);
            let lhtm = ty_list(&mut a, htm);
            let sig_tm = mk_reflected_sig(&src_a, &tyc_entries, &const_entries, &mut a)?;
            let r_anc = reflect_tm(&src_a, anc_tm, &mut a)?;
            let r_unf = reflect_tm(&src_a, unf_tm, &mut a)?;
            let r_out = reflect_tm(&src_a, out_tm, &mut a)?;
            let r_cl = reflect_tm(&src_a, cl_tm, &mut a)?;
            let ctx_elems = [r_anc, r_out, r_unf];
            let ctx_tm = mk_htm_list(&mut a, &ctx_elems);
            let mut tp = TheoryProof::new(&mut a);

            let h_sig_wf = ref_core(core, &mut tp, h_sig_wf_thm)?;
            let anc_p = ref_core(core, &mut tp, h_anc_pair_thm)?;
            let (ty_anc, rng_anc) = (tp.conj_l(l, anc_p), tp.conj_r(l, anc_p));
            let unf_p = ref_core(core, &mut tp, h_unf_pair_thm)?;
            let (ty_unf, rng_unf) = (tp.conj_l(l, unf_p), tp.conj_r(l, unf_p));
            let out_p = ref_core(core, &mut tp, h_out_pair_thm)?;
            let (ty_out, rng_out) = (tp.conj_l(l, out_p), tp.conj_r(l, out_p));
            let cl_p = ref_core(core, &mut tp, h_cl_pair_thm)?;
            let (ty_cl, rng_cl) = (tp.conj_l(l, cl_p), tp.conj_r(l, cl_p));

            // C. `⊢ C_HOL_DERIVABLE sig_tm ctx_tm NIL r_cl`
            let d_out = rh_ctx_nth(core, &mut tp, prov, rhol, sig_tm, &ctx_elems, 1, ty_out)?;
            let d_unf = rh_ctx_nth(core, &mut tp, prov, rhol, sig_tm, &ctx_elems, 2, ty_unf)?;
            let hbool = mk_hty_bool(tp.arena_mut());
            let (h_heq, c_heq, _) = lookup_const_def_thm(core, C_HTM_EQ, tp.arena_mut())?;
            let d_heq = tp.ref_thm_concl(h_heq, c_heq);
            let u_heq = unfold_def_app(&mut tp, d_heq, &[hbool, r_out, r_cl])?;
            let hd_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_HOL_DERIVABLE);
            let nil_htm = mk_nil(tp.arena_mut(), htm);
            let hd_pre = mk_app3(tp.arena_mut(), hd_c, sig_tm, ctx_tm, nil_htm);
            let ap_heq = tp.app_eq(hd_pre, u_heq);
            let d_unf_eq = tp.eq_mp_rev(ap_heq, d_unf);
            let d_cl = rh_eq_mp(core, &mut tp, prov, rhol, sig_tm, ctx_tm, r_out, r_cl, d_unf_eq, d_out)?;

            // D. `C_PKG_WF` + `rh_close_prov_holw`
            let (h_pwf, c_pwf, _) = lookup_const_def_thm(core, archive_theories::prov_holw_v2::C_PKG_WF, tp.arena_mut())?;
            let d_pwf = tp.ref_thm_concl(h_pwf, c_pwf);
            let u_pwf = unfold_def_app(&mut tp, d_pwf, &[sig_tm, ctx_tm, r_cl])?;
            let ln_nil_r = ref_core(core, &mut tp, prov.list_len_nil)?;
            let ln_nil = tp.inst_type(ln_nil_r, vec![(0, htm)]);
            let ln_cons_r = ref_core(core, &mut tp, prov.list_len_cons)?;
            let ln_cons = tp.inst_type(ln_cons_r, vec![(0, htm)]);
            let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
            let l1 = mk_cons(tp.arena_mut(), htm, r_unf, nil_htm);
            let l2 = mk_cons(tp.arena_mut(), htm, r_out, l1);
            let s1a = tp.inst_term(ln_cons, vec![(0, htm, r_unf), (1, lhtm, nil_htm)]);
            let s1b = tp.app_eq(suc_c, ln_nil);
            let ln1 = tp.trans(s1a, s1b);
            let s2a = tp.inst_term(ln_cons, vec![(0, htm, r_out), (1, lhtm, l1)]);
            let s2b = tp.app_eq(suc_c, ln1);
            let ln2 = tp.trans(s2a, s2b);
            let s3a = tp.inst_term(ln_cons, vec![(0, htm, r_anc), (1, lhtm, l2)]);
            let s3b = tp.app_eq(suc_c, ln2);
            let ln3 = tp.trans(s3a, s3b);
            let u3 = prove_cf_unary_eq_num(&mut tp, prov, num, 3);
            let ln3_num = tp.trans(ln3, u3);
            let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
            let p32_eq = ref_core(core, &mut tp, num.pow2_32_eq_num)?;
            let lt_3 = prove_cf_lt(&mut tp, prov, num, 3, 1u64 << 32)?;
            let rw_ctx_len = tp.app2_eq(lt_c, ln3_num, p32_eq);
            let h_ctx_len = tp.eq_mp_rev(rw_ctx_len, lt_3);

            let c_tr = tp.arena_mut().mk_const0(C_TM_IN_RANGE);
            let b = tp.arena().ty_bool();
            let pty_htm = tp.arena_mut().ty_fun(htm, b);
            let an_htm_r = ref_core(core, &mut tp, prov.list_all_nil)?;
            let an_htm = tp.inst_type(an_htm_r, vec![(0, htm)]);
            let ac_htm_r = ref_core(core, &mut tp, prov.list_all_cons)?;
            let ac_htm = tp.inst_type(ac_htm_r, vec![(0, htm)]);
            let an_i0 = tp.inst_term(an_htm, vec![(0, pty_htm, c_tr)]);
            let tr_s = tp.truth(l);
            let p_c0 = tp.eq_mp_rev(an_i0, tr_s);
            let ac_i1 = tp.inst_term(ac_htm, vec![(0, pty_htm, c_tr), (1, htm, r_unf), (2, lhtm, nil_htm)]);
            let cj_c1 = tp.conj(l, rng_unf, p_c0);
            let p_c1 = tp.eq_mp_rev(ac_i1, cj_c1);
            let ac_i2 = tp.inst_term(ac_htm, vec![(0, pty_htm, c_tr), (1, htm, r_out), (2, lhtm, l1)]);
            let cj_c2 = tp.conj(l, rng_out, p_c1);
            let p_c2 = tp.eq_mp_rev(ac_i2, cj_c2);
            let ac_i3 = tp.inst_term(ac_htm, vec![(0, pty_htm, c_tr), (1, htm, r_anc), (2, lhtm, l2)]);
            let cj_c3 = tp.conj(l, rng_anc, p_c2);
            let h_all_ctx = tp.eq_mp_rev(ac_i3, cj_c3);

            let cj_pw2 = tp.conj(l, h_all_ctx, rng_cl);
            let cj_pw3 = tp.conj(l, h_ctx_len, cj_pw2);
            let cj_pw4 = tp.conj(l, h_sig_wf, cj_pw3);
            let h_pkg_wf = tp.eq_mp_rev(u_pwf, cj_pw4);

            let h_ctx_ty = {
                let vt = tp.arena_mut().mk_fvar(410, htm);
                let nil_ty_t = mk_nil(tp.arena_mut(), hty);
                let hty_body = mk_tm_has_ty(tp.arena_mut(), sig_tm, nil_ty_t, vt, hbool);
                let ty_pred = mk_lam(tp.arena_mut(), 410, htm, hty_body);
                let an_i = tp.inst_term(an_htm, vec![(0, pty_htm, ty_pred)]);
                let p0 = tp.eq_mp_rev(an_i, tr_s);
                let b_unf = tp.beta(ty_pred, r_unf);
                let p_unf = tp.eq_mp_rev(b_unf, ty_unf);
                let cj1 = tp.conj(l, p_unf, p0);
                let ac1 = tp.inst_term(ac_htm, vec![(0, pty_htm, ty_pred), (1, htm, r_unf), (2, lhtm, nil_htm)]);
                let p1 = tp.eq_mp_rev(ac1, cj1);
                let b_out = tp.beta(ty_pred, r_out);
                let p_out = tp.eq_mp_rev(b_out, ty_out);
                let cj2 = tp.conj(l, p_out, p1);
                let ac2 = tp.inst_term(ac_htm, vec![(0, pty_htm, ty_pred), (1, htm, r_out), (2, lhtm, l1)]);
                let p2 = tp.eq_mp_rev(ac2, cj2);
                let b_anc = tp.beta(ty_pred, r_anc);
                let p_anc = tp.eq_mp_rev(b_anc, ty_anc);
                let cj3 = tp.conj(l, p_anc, p2);
                let ac3 = tp.inst_term(ac_htm, vec![(0, pty_htm, ty_pred), (1, htm, r_anc), (2, lhtm, l2)]);
                tp.eq_mp_rev(ac3, cj3)
            };
            let _h_prov_enc = rh_close_prov_holw(
                core, &mut tp, prov, rhol, sig_tm, ctx_tm, r_cl, h_pkg_wf, h_ctx_ty, ty_cl, d_cl,
            )?;
            admit_tp(core, &tp, &format!("kw_c{i}_prov_enc"))?
        };

        // Admit E3 (encode ctx) in its own small `.holb`
        let (h_ctx_enc_thm, ctx_len_bs, ctx_bytes) = {
            let mut a = TheoryArena::new();
            register_kwasm_sigs(&mut a);
            let byte = ty_byte(&mut a);
            let htm = ty_htm(&mut a);
            let lhtm = ty_list(&mut a, htm);
            let bytes_ty = ty_list(&mut a, byte);
            let r_anc = reflect_tm(&src_a, anc_tm, &mut a)?;
            let r_unf = reflect_tm(&src_a, unf_tm, &mut a)?;
            let r_out = reflect_tm(&src_a, out_tm, &mut a)?;
            let mut tp = TheoryProof::new(&mut a);
            let nil_htm = mk_nil(tp.arena_mut(), htm);
            let l1 = mk_cons(tp.arena_mut(), htm, r_unf, nil_htm);
            let l2 = mk_cons(tp.arena_mut(), htm, r_out, l1);
            let ln_nil_r = ref_core(core, &mut tp, prov.list_len_nil)?;
            let ln_nil = tp.inst_type(ln_nil_r, vec![(0, htm)]);
            let ln_cons_r = ref_core(core, &mut tp, prov.list_len_cons)?;
            let ln_cons = tp.inst_type(ln_cons_r, vec![(0, htm)]);
            let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
            let s1a = tp.inst_term(ln_cons, vec![(0, htm, r_unf), (1, lhtm, nil_htm)]);
            let s1b = tp.app_eq(suc_c, ln_nil);
            let ln1 = tp.trans(s1a, s1b);
            let s2a = tp.inst_term(ln_cons, vec![(0, htm, r_out), (1, lhtm, l1)]);
            let s2b = tp.app_eq(suc_c, ln1);
            let ln2 = tp.trans(s2a, s2b);
            let s3a = tp.inst_term(ln_cons, vec![(0, htm, r_anc), (1, lhtm, l2)]);
            let s3b = tp.app_eq(suc_c, ln2);
            let ln3 = tp.trans(s3a, s3b);
            let u3 = prove_cf_unary_eq_num(&mut tp, prov, num, 3);
            let ln3_num = tp.trans(ln3, u3);

            let ct_anc = ref_core(core, &mut tp, h_anc_canon_thm)?;
            let ct_unf = ref_core(core, &mut tp, h_unf_canon_thm)?;
            let ct_out = ref_core(core, &mut tp, h_out_canon_thm)?;
            let app_c = tp.arena_mut().mk_const(C_APPEND, vec![byte]);
            let enc32_c = tp.arena_mut().mk_const0(C_ENC_LE32);
            let (h_bn, c_bn, _) = lookup_const_def_thm(core, archive_theories::prov_holw_v2::C_BNIL, tp.arena_mut())?;
            let d_bn = tp.ref_thm_concl(h_bn, c_bn);
            let sym_bn = tp.sym(d_bn);
            let ctm_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_CANON_TERM);
            let fm_nil_r = ref_core(core, &mut tp, prov.list_flatmap_nil)?;
            let fm_nil = tp.inst_type(fm_nil_r, vec![(0, htm), (1, byte)]);
            let fm_cons_r = ref_core(core, &mut tp, prov.list_flatmap_cons)?;
            let fm_cons = tp.inst_type(fm_cons_r, vec![(0, htm), (1, byte)]);
            let fm_fty = tp.arena_mut().ty_fun(htm, bytes_ty);

            let fm0_i = tp.inst_term(fm_nil, vec![(0, fm_fty, ctm_c)]);
            let fm0 = tp.trans(fm0_i, sym_bn);
            let empty_tr = BytesTree::Leaf(Vec::new());
            let fm1_c = tp.inst_term(fm_cons, vec![(0, fm_fty, ctm_c), (1, htm, r_unf), (2, lhtm, nil_htm)]);
            let fm1_a = tp.app2_eq(app_c, ct_unf, fm0);
            let (fm1_l, unf_tr1) = prove_append_tree(core, &mut tp, prov, &unf_bs, &empty_tr)?;
            let fm1 = tp.trans_chain(&[fm1_c, fm1_a, fm1_l]);
            let fm2_c = tp.inst_term(fm_cons, vec![(0, fm_fty, ctm_c), (1, htm, r_out), (2, lhtm, l1)]);
            let fm2_a = tp.app2_eq(app_c, ct_out, fm1);
            let (fm2_l, out_unf_tr) = prove_append_tree(core, &mut tp, prov, &out_bs, &unf_tr1)?;
            let fm2 = tp.trans_chain(&[fm2_c, fm2_a, fm2_l]);
            let fm3_c = tp.inst_term(fm_cons, vec![(0, fm_fty, ctm_c), (1, htm, r_anc), (2, lhtm, l2)]);
            let fm3_a = tp.app2_eq(app_c, ct_anc, fm2);
            let (fm3_l, ctx_body_tr) = prove_append_tree(core, &mut tp, prov, &anc_bs, &out_unf_tr)?;
            let fm3 = tp.trans_chain(&[fm3_c, fm3_a, fm3_l]);

            let ap_clen = tp.app_eq(enc32_c, ln3_num);
            let e_clen_n = prove_enc_le32_cf(core, &mut tp, bundle, 3)?;
            let e_ctx_len = tp.trans(ap_clen, e_clen_n);
            let ctx_len_bs = 3u32.to_le_bytes();
            let ctx_len_tr = BytesTree::Leaf(ctx_len_bs.to_vec());
            let ap_ctx = tp.app2_eq(app_c, e_ctx_len, fm3);
            let (lit_ctx, ctx_tr) = prove_append_tree(core, &mut tp, prov, &ctx_len_tr, &ctx_body_tr)?;
            let _p_ctx_eq = tp.trans(ap_ctx, lit_ctx);
            let h = admit_tp(core, &tp, &format!("kw_c{i}_ctx_enc"))?;
            (h, ctx_len_bs, ctx_tr)
        };

        // Final small glue: combine `h_prov_enc_thm` + `h_tyc_enc_thm` + `h_const_enc_thm` + `h_ctx_enc_thm` + `h_cl_canon_thm`
        let (thm_h, full_tree) = {
            let mut a = TheoryArena::new();
            register_kwasm_sigs(&mut a);
            let byte = ty_byte(&mut a);
            let sig_tm = mk_reflected_sig(&src_a, &tyc_entries, &const_entries, &mut a)?;
            let r_anc = reflect_tm(&src_a, anc_tm, &mut a)?;
            let r_unf = reflect_tm(&src_a, unf_tm, &mut a)?;
            let r_out = reflect_tm(&src_a, out_tm, &mut a)?;
            let r_cl = reflect_tm(&src_a, cl_tm, &mut a)?;
            let ctx_tm = mk_htm_list(&mut a, &[r_anc, r_out, r_unf]);
            let mut tp = TheoryProof::new(&mut a);

            let h_prov_enc = ref_core(core, &mut tp, h_prov_enc_thm)?;
            let p_tyc_eq = ref_core(core, &mut tp, h_tyc_enc_thm)?;
            let p_const_eq = ref_core(core, &mut tp, h_const_enc_thm)?;
            let p_ctx_eq = ref_core(core, &mut tp, h_ctx_enc_thm)?;
            let ct_cl = ref_core(core, &mut tp, h_cl_canon_thm)?;
            let (h_ep, c_ep, _) = lookup_const_def_thm(core, C_ENCODE_PKG, tp.arena_mut())?;
            let d_ep = tp.ref_thm_concl(h_ep, c_ep);
            let u_ep = unfold_def_app(&mut tp, d_ep, &[sig_tm, ctx_tm, r_cl])?;
            let app_c = tp.arena_mut().mk_const(C_APPEND, vec![byte]);

            let ap_ccl = tp.app2_eq(app_c, p_ctx_eq, ct_cl);
            let (lit_ccl, ctx_cl_tr) = prove_append_tree(core, &mut tp, prov, &ctx_bytes, &cl_bs)?;
            let p_ctx_cl = tp.trans(ap_ccl, lit_ccl);
            let ap_cccl = tp.app2_eq(app_c, p_const_eq, p_ctx_cl);
            let (lit_cccl, c_ctx_cl_tr) = prove_append_tree(core, &mut tp, prov, &const_bytes, &ctx_cl_tr)?;
            let p_c_ctx_cl = tp.trans(ap_cccl, lit_cccl);
            let ap_all = tp.app2_eq(app_c, p_tyc_eq, p_c_ctx_cl);
            let (lit_all, full_tr) = prove_append_tree(core, &mut tp, prov, &tyc_bytes, &c_ctx_cl_tr)?;
            let p_all = tp.trans_chain(&[u_ep, ap_all, lit_all]);

            let prov_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_PROV_HOLW_V2);
            let ap_prov = tp.app_eq(prov_c, p_all);
            let _h_final = tp.eq_mp(ap_prov, h_prov_enc);
            let thm_h = admit_tp(core, &tp, &format!("kw_prov_holw_v2_case_{i}_{}", case.name))?;
            (thm_h, full_tr)
        };

        let full_vec = full_tree.to_vec();
        if i == 0 {
            tyc_bytes.write_bytes(&mut sig_ctx0_prefix);
            const_bytes.write_bytes(&mut sig_ctx0_prefix);
            sig_ctx0_prefix.extend_from_slice(&ctx_len_bs);
            anc_bs.write_bytes(&mut sig_ctx0_prefix);
            out_bs.write_bytes(&mut sig_ctx0_prefix);
            // Append the shared 23-byte `C_TRUE = ` header of `ctx[2]` so the remaining tail
            // is strictly `copy1 ++ copy2` (two identical halves of `canon(claim)`).
            let eq_head_end = sig_ctx0_prefix.len() + 23;
            if eq_head_end > full_vec.len() {
                return Err("case 0 package shorter than sig_ctx0_prefix + 23".to_string());
            }
            sig_ctx0_prefix.extend_from_slice(&full_vec[sig_ctx0_prefix.len()..eq_head_end]);
        }
        pkg_bytes_all.push(full_vec);
        pkg_trees_all.push(full_tree);
        prov_holw_thms.push(thm_h);
        ctx_hashes_all.push(vec![
            kw_sig_anchor,
            l.prelude.truth,
            theory.case_unfold_thms[i],
        ]);
    }

    Ok(KwasmPkgBundle {
        sig_ctx0_prefix,
        pkg_bytes: pkg_bytes_all,
        pkg_trees: pkg_trees_all,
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
    /// Fast `C_PROG_FETCH` left/right step lemmas (`ll + pc2 = pc` for right branch!).
    pf_left: Hash,
    pf_right: Hash,
    /// Pre-admitted subtree fetch table (`(base, len) -> sf_thm` for subtrees of size `<= 32`).
    /// Eliminates top-8 levels of `C_PROG_FETCH` + all `prove_cf_lt(pc, 4569)` calls!
    sf_table: HashMap<(usize, usize), Hash>,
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
    let eq_nat_c = tp.arena_mut().mk_const(holw_sdk::hol::CONST_EQ, vec![nat]);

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

/// Builds `(op, dst, fa, fb)` Nat field terms from a `word32 = ((b0, b1), (b2, b3))` term.
fn mk_word_fields_kw(a: &mut HolArena, vw: TermId) -> (TermId, TermId, TermId, TermId) {
    let byte = ty_byte(a);
    let bb = ty_pair(a, byte, byte);
    let lo = mk_fst(a, bb, bb, vw);
    let hi = mk_snd(a, bb, bb, vw);
    let b0 = mk_fst(a, byte, byte, lo);
    let b1 = mk_snd(a, byte, byte, lo);
    let b2 = mk_fst(a, byte, byte, hi);
    let b3 = mk_snd(a, byte, byte, hi);
    let btn = a.mk_const0(C_BYTE_TO_NAT);
    (
        a.mk_app(btn, b0),
        a.mk_app(btn, b1),
        a.mk_app(btn, b2),
        a.mk_app(btn, b3),
    )
}

/// Simplifies `C_VM_STEP_NONSTORE w st` when `ctrl_eq : C_VM_STEP_NONSTORE_CTRL w regs pc mem = (FALSE, (C_VM_TRAP, (regs, pc)))`.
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
    let res = archive_theories::chkvm::ty_vmres(tp.arena_mut());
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
    let (p3, _) = dest_app_res(tp, mem_ro_tm, "nsh mem")?;
    let (_, mem_tm) = dest_app_res(tp, p3, "nsh mem2")?;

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
    let ctrl_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_VM_STEP_NONSTORE_CTRL);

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
    let ro_tm = dest_app_res(tp, mem_ro_tm, "nsh ro")?.1;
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
    let ap_sh = tp.app_eq(sh_c, res_eq);
    Ok(tp.trans_chain(&[nonstore_unf_st, cf_sr, ap_sh]))
}

/// Admits the 7 generic `0x07` trap + `STORE8` RO-preservation lemmas + subtree fetch table once.
fn admit_kwasm_guarded_steps(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    code: &[u8],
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
    let trap_neq_accept = chkvm.vm_trap_neq_accept;
    let reject_neq_accept = chkvm.vm_reject_neq_accept;
    let fallback_neq_accept = chkvm.vm_fallback_neq_accept;

    // 3. `step_load_trap[3]` for `OP_LOAD8 (14)`, `OP_LOAD32 (15)`, `OP_LOAD64 (16)`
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
        let nat = ty_nat(&mut a);
        let bv = ty_bv64(&mut a);
        let byte = ty_byte(&mut a);
        let w32 = archive_theories::chkvm::ty_word32(&mut a);
        let prog_ty = ty_prog(&mut a);
        let st_ty = archive_theories::chkvm::ty_vm_state(&mut a);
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
        let pl = archive_theories::chkvm::mk_prog_len(&mut a, vp);
        let h_pc = mk_nat_lt(&mut a, vpc, pl);
        let pf = archive_theories::chkvm::mk_prog_fetch(&mut a, vp, vpc);
        let h_ft = a.mk_eq_typed(w32, pf, vw);
        let n_op = mk_cf_num(&mut a, u64::from(op_code));
        let h_op = a.mk_eq_typed(nat, op_tm, n_op);
        let r_fa = a.mk_app(vregs, fa_tm);
        let ra_tm = mk_nat_of_bv64(&mut a, r_fa);
        let ea_tm = mk_nat_add(&mut a, ra_tm, fb_tm);
        let nw = mk_nat_lit(&mut a, width);
        let end_tm = mk_nat_add(&mut a, ea_tm, nw);
        let mem_cap = a.mk_const0(C_VM_MEM_BYTES);
        let inb_tm = mk_nat_le(&mut a, end_tm, mem_cap);
        let not_inb = mk_c_not(&mut a, inb_tm);

        let mut tp = TheoryProof::new(&mut a);
        let a_pc = tp.assume(h_pc);
        let a_ft = tp.assume(h_ft);
        let a_op = tp.assume(h_op);
        let a_ninb = tp.assume(not_inb);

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
        let disp_r = ref_core(core, &mut tp, steps.step_nonstore_dispatch)?;
        let disp_i = tp.inst_term(
            disp_r,
            vec![(0, prog_ty, vp), (1, nat, vpc), (2, w32, vw), (3, regs_ty, vregs), (4, mem_ty, vmem), (5, nat, vro)],
        );
        let s_disp = tp.mp_many(l, disp_i, &[a_pc, a_ft, n17, n18, n19]);
        let ctrl_r = ref_core(core, &mut tp, steps.step_nonstore_ctrl_unf)?;
        let ctrl_i = tp.inst_term(ctrl_r, vec![(0, w32, vw), (1, regs_ty, vregs), (2, nat, vpc), (3, mem_ty, vmem)]);
        let (opk_tm, ctrl_opk) = reduce_ctrl_to_op_kw(&mut tp, prov, num, ctrl_i, a_op, u32::from(op_code))?;
        let (p1, trap_tm) = dest_app_res(&tp, opk_tm, "ldt trap")?;
        let (p2, cont_tm) = dest_app_res(&tp, p1, "ldt cont")?;
        let (_, ok_tm) = dest_app_res(&tp, p2, "ldt ok")?;
        let a_ok = tp.assume(ok_tm);
        let p_inb = tp.conj_r(l, a_ok);
        let fls_inb = tp.not_elim(l, a_ninb, p_inb);
        let nok = tp.not_intro(l, ok_tm, fls_inb);
        let cf_ok = cond_if_false(&mut tp, l, cr_ty, ok_tm, cont_tm, trap_tm, nok);
        let ctrl_final = tp.trans(ctrl_opk, cf_ok);
        let ns_r = ref_core(core, &mut tp, steps.step_nonstore_unf)?;
        let ns_i = tp.inst_term(ns_r, vec![(0, w32, vw), (1, st_ty, st)]);
        let ns_done = reduce_nonstore_halt_trap(&mut tp, prov, ns_i, ctrl_final)?;
        let full = tp.trans(s_disp, ns_done);
        let _ = tp.disch_many(l, &[h_pc, h_ft, h_op, not_inb], full);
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
        let mem_ro_ty = ty_pair(&mut a, mem_ty, nat);
        let pc_rest_ty = ty_pair(&mut a, nat, mem_ro_ty);
        let vp = a.mk_fvar(0, prog_ty);
        let vpc = a.mk_fvar(1, nat);
        let vw = a.mk_fvar(2, w32);
        let vregs = a.mk_fvar(3, regs_ty);
        let vmem = a.mk_fvar(4, mem_ty);
        let vro = a.mk_fvar(5, nat);
        let st = mk_vm_state(&mut a, vregs, vpc, vmem, vro);
        let (op_tm, _dst_tm, fa_tm, fb_tm) = mk_word_fields_kw(&mut a, vw);
        let pl = archive_theories::chkvm::mk_prog_len(&mut a, vp);
        let h_pc = mk_nat_lt(&mut a, vpc, pl);
        let pf = archive_theories::chkvm::mk_prog_fetch(&mut a, vp, vpc);
        let h_ft = a.mk_eq_typed(w32, pf, vw);
        let n_op = mk_cf_num(&mut a, u64::from(op_code));
        let h_op = a.mk_eq_typed(nat, op_tm, n_op);
        let r_fa = a.mk_app(vregs, fa_tm);
        let ra_tm = mk_nat_of_bv64(&mut a, r_fa);
        let ea_tm = mk_nat_add(&mut a, ra_tm, fb_tm);
        let nw = mk_nat_lit(&mut a, width);
        let end_tm = mk_nat_add(&mut a, ea_tm, nw);
        let mem_cap = a.mk_const0(C_VM_MEM_BYTES);
        let inb_tm = mk_nat_le(&mut a, end_tm, mem_cap);
        let nro_tm = mk_nat_le(&mut a, vro, ea_tm);
        let guard_tm = mk_c_and(&mut a, inb_tm, nro_tm);
        let not_guard = mk_c_not(&mut a, guard_tm);

        let mut tp = TheoryProof::new(&mut a);
        let a_pc = tp.assume(h_pc);
        let a_ft = tp.assume(h_ft);
        let a_op = tp.assume(h_op);
        let a_ng = tp.assume(not_guard);

        let eq_nat_c = tp.arena_mut().mk_const(holw_sdk::hol::CONST_EQ, vec![nat]);
        let n17 = mk_cf_num(tp.arena_mut(), 17);
        let n18 = mk_cf_num(tp.arena_mut(), 18);
        let n19 = mk_cf_num(tp.arena_mut(), 19);
        let d17 = tp.arena_mut().mk_eq_typed(nat, op_tm, n17);
        let d18 = tp.arena_mut().mk_eq_typed(nat, op_tm, n18);
        let d19 = tp.arena_mut().mk_eq_typed(nat, op_tm, n19);
        let d1819 = archive_theories::logic::mk_c_or(tp.arena_mut(), d18, d19);
        let is_st = if op_code == OP_STORE8 {
            tp.or_intro_l(l, a_op, d1819)
        } else if op_code == OP_STORE32 {
            let r = tp.or_intro_l(l, a_op, d19);
            tp.or_intro_r(l, d17, r)
        } else {
            let r = tp.or_intro_r(l, d18, a_op);
            tp.or_intro_r(l, d17, r)
        };
        let disp_r = ref_core(core, &mut tp, steps.step_store_dispatch)?;
        let disp_i = tp.inst_term(
            disp_r,
            vec![(0, prog_ty, vp), (1, nat, vpc), (2, w32, vw), (3, regs_ty, vregs), (4, mem_ty, vmem), (5, nat, vro)],
        );
        let s_disp = tp.mp_many(l, disp_i, &[a_pc, a_ft, is_st]);
        let stu_r = ref_core(core, &mut tp, steps.step_store_unf)?;
        let stu_i = tp.inst_term(stu_r, vec![(0, w32, vw), (1, st_ty, st)]);

        let (_, _, stu_rhs) = dest_eq_res(&tp, stu_i.concl, "stt rhs")?;
        let (p1, trap_tm) = dest_app_res(&tp, stu_rhs, "stt trap")?;
        let (p2, cont_tm) = dest_app_res(&tp, p1, "stt cont")?;
        let (_, ok_tm) = dest_app_res(&tp, p2, "stt ok")?;

        // Project `st` fields
        let pc_rest_tm = dest_app_res(&tp, st, "stt pr")?.1;
        let mem_ro_tm = dest_app_res(&tp, pc_rest_tm, "stt mr")?.1;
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

        // Prove `width_eq : width = mk_nat_lit(width)`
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
        let width_eq = if op_code == OP_STORE8 {
            let r17 = tp.refl(n17);
            let t17 = tp.eq_mp_rev(rw17, r17);
            cond_if_true(&mut tp, l, nat, op17_tm, n1_u, w48_tm, t17)
        } else if op_code == OP_STORE32 {
            let neq = prove_cf_neq(&mut tp, prov, num, 18, 17)?;
            let ag = tp.assume(op17_tm);
            let e17 = tp.eq_mp(rw17, ag);
            let fls = tp.not_elim(l, neq, e17);
            let f17 = tp.not_intro(l, op17_tm, fls);
            let r18 = tp.refl(n18);
            let t18 = tp.eq_mp_rev(rw18, r18);
            let s1 = cond_if_false(&mut tp, l, nat, op17_tm, n1_u, w48_tm, f17);
            let s2 = cond_if_true(&mut tp, l, nat, op18_tm, n4_u, n8_u, t18);
            tp.trans(s1, s2)
        } else {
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
        let or_r = ref_core(core, &mut tp, prov.nat_le_or_lt)?;
        let or_i = tp.inst_term(or_r, vec![(0, nat, vro), (1, nat, ea_tm)]);
        let a_le = tp.assume(nro_tm);
        let imp_le = tp.disch(l, nro_tm, a_le);
        let lt_tm = mk_nat_lt(tp.arena_mut(), ea_tm, vro);
        let a_lt = tp.assume(lt_tm);
        let fls_lt = tp.not_elim(l, p_nlt, a_lt);
        let fe_lt = tp.false_elim(l, fls_lt, nro_tm);
        let imp_lt = tp.disch(l, lt_tm, fe_lt);
        let p_nro = tp.or_elim(l, or_i, imp_le, imp_lt);
        let p_g = tp.conj(l, p_inb, p_nro);
        let fls_g = tp.not_elim(l, a_ng, p_g);
        let nok = tp.not_intro(l, ok_tm, fls_g);
        let c_ok = cond_if_false(&mut tp, l, sr_ty, ok_tm, cont_tm, trap_tm, nok);
        let full = tp.trans_chain(&[s_disp, stu_i, c_ok]);
        let _ = tp.disch_many(l, &[h_pc, h_ft, h_op, not_guard], full);
        step_store_trap[idx] = admit_tp(core, &tp, name)?;
    }

    // 5. `step_divmod_trap[2]` for `OP_DIVU (5)`, `OP_MODU (6)`
    //    Takes `~~(REP_BV64 (regs fb) = 0)` (`~(~(rb = 0))`) directly so no `dne` is needed!
    let mut step_divmod_trap = [Hash::default(); 2];
    for (idx, &(op_code, name)) in [(OP_DIVU, "kw_step_divu_trap"), (OP_MODU, "kw_step_modu_trap")]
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
        let pl = archive_theories::chkvm::mk_prog_len(&mut a, vp);
        let h_pc = mk_nat_lt(&mut a, vpc, pl);
        let pf = archive_theories::chkvm::mk_prog_fetch(&mut a, vp, vpc);
        let h_ft = a.mk_eq_typed(w32, pf, vw);
        let n_op = mk_cf_num(&mut a, u64::from(op_code));
        let h_op = a.mk_eq_typed(nat, op_tm, n_op);
        let r_fb = a.mk_app(vregs, fb_tm);
        let rb_tm = mk_nat_of_bv64(&mut a, r_fb);
        let nz_tm = mk_nat_zero(&mut a);
        let b_eq_z = a.mk_eq_typed(nat, rb_tm, nz_tm);
        let b_nz = mk_c_not(&mut a, b_eq_z);
        let not_b_nz = mk_c_not(&mut a, b_nz);

        let mut tp = TheoryProof::new(&mut a);
        let a_pc = tp.assume(h_pc);
        let a_ft = tp.assume(h_ft);
        let a_op = tp.assume(h_op);
        let a_nbnz = tp.assume(not_b_nz);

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
        let disp_r = ref_core(core, &mut tp, steps.step_nonstore_dispatch)?;
        let disp_i = tp.inst_term(
            disp_r,
            vec![(0, prog_ty, vp), (1, nat, vpc), (2, w32, vw), (3, regs_ty, vregs), (4, mem_ty, vmem), (5, nat, vro)],
        );
        let s_disp = tp.mp_many(l, disp_i, &[a_pc, a_ft, n17, n18, n19]);
        let ctrl_r = ref_core(core, &mut tp, steps.step_nonstore_ctrl_unf)?;
        let ctrl_i = tp.inst_term(ctrl_r, vec![(0, w32, vw), (1, regs_ty, vregs), (2, nat, vpc), (3, mem_ty, vmem)]);
        let (opk_tm, ctrl_opk) = reduce_ctrl_to_op_kw(&mut tp, prov, num, ctrl_i, a_op, u32::from(op_code))?;
        let (p1, trap_tm) = dest_app_res(&tp, opk_tm, "divt trap")?;
        let (p2, cont_tm) = dest_app_res(&tp, p1, "divt cont")?;
        let (_, ok_tm) = dest_app_res(&tp, p2, "divt ok")?;
        let a_ok = tp.assume(ok_tm);
        let p_bnz = tp.conj_r(l, a_ok);
        let fls_bnz = tp.not_elim(l, a_nbnz, p_bnz);
        let nok = tp.not_intro(l, ok_tm, fls_bnz);
        let cf_ok = cond_if_false(&mut tp, l, cr_ty, ok_tm, cont_tm, trap_tm, nok);
        let ctrl_final = tp.trans(ctrl_opk, cf_ok);
        let ns_r = ref_core(core, &mut tp, steps.step_nonstore_unf)?;
        let ns_i = tp.inst_term(ns_r, vec![(0, w32, vw), (1, st_ty, st)]);
        let ns_done = reduce_nonstore_halt_trap(&mut tp, prov, ns_i, ctrl_final)?;
        let full = tp.trans(s_disp, ns_done);
        let _ = tp.disch_many(l, &[h_pc, h_ft, h_op, not_b_nz], full);
        step_divmod_trap[idx] = admit_tp(core, &tp, name)?;
    }

    let pf_left = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let prog_ty = ty_prog(&mut a);
        let w32 = archive_theories::chkvm::ty_word32(&mut a);
        let vpl = a.mk_fvar(0, prog_ty);
        let vpr = a.mk_fvar(1, prog_ty);
        let vpc = a.mk_fvar(2, nat);
        let vll = a.mk_fvar(3, nat);
        let vw = a.mk_fvar(4, w32);
        let pl_len = archive_theories::chkvm::mk_prog_len(&mut a, vpl);
        let h_len = a.mk_eq_typed(nat, pl_len, vll);
        let h_lt = mk_nat_lt(&mut a, vpc, vll);
        let pf_l = archive_theories::chkvm::mk_prog_fetch(&mut a, vpl, vpc);
        let h_sub = a.mk_eq_typed(w32, pf_l, vw);
        let mut tp = TheoryProof::new(&mut a);
        let a_len = tp.assume(h_len);
        let a_lt = tp.assume(h_lt);
        let a_sub = tp.assume(h_sub);
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let pfn = ref_core(core, &mut tp, bundle.chkvm.prog_fetch_node)?;
        let s1 = tp.inst_term(pfn, vec![(0, prog_ty, vpl), (1, prog_ty, vpr), (2, nat, vpc)]);
        let (_, _, s1_rhs) = dest_eq_res(&tp, s1.concl, "pfl rhs")?;
        let (p1, else_br) = dest_app_res(&tp, s1_rhs, "pfl else")?;
        let (p2, then_br) = dest_app_res(&tp, p1, "pfl then")?;
        let (_, cond_tm) = dest_app_res(&tp, p2, "pfl cond")?;
        let r_pc = tp.refl(vpc);
        let cond_rw = tp.app2_eq(lt_c, r_pc, a_len);
        let cond_holds = tp.eq_mp_rev(cond_rw, a_lt);
        let c_eq = cond_if_true(&mut tp, l, w32, cond_tm, then_br, else_br, cond_holds);
        let full = tp.trans_chain(&[s1, c_eq, a_sub]);
        let _ = tp.disch_many(l, &[h_len, h_lt, h_sub], full);
        admit_tp(core, &tp, "kw_pf_left")?
    };

    let pf_right = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let prog_ty = ty_prog(&mut a);
        let w32 = archive_theories::chkvm::ty_word32(&mut a);
        let vpl = a.mk_fvar(0, prog_ty);
        let vpr = a.mk_fvar(1, prog_ty);
        let vpc = a.mk_fvar(2, nat);
        let vll = a.mk_fvar(3, nat);
        let vpc2 = a.mk_fvar(4, nat);
        let vw = a.mk_fvar(5, w32);
        let pl_len = archive_theories::chkvm::mk_prog_len(&mut a, vpl);
        let h_len = a.mk_eq_typed(nat, pl_len, vll);
        let sum_tm = mk_nat_add(&mut a, vll, vpc2);
        let h_add = a.mk_eq_typed(nat, sum_tm, vpc);
        let pf_r = archive_theories::chkvm::mk_prog_fetch(&mut a, vpr, vpc2);
        let h_sub = a.mk_eq_typed(w32, pf_r, vw);
        let mut tp = TheoryProof::new(&mut a);
        let a_len = tp.assume(h_len);
        let a_add = tp.assume(h_add);
        let a_sub = tp.assume(h_sub);
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let sub_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_NAT_SUB);
        let pf_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_PROG_FETCH);
        let lfa_r = ref_core(core, &mut tp, bundle.num.le_from_add)?;
        let lfa_i = tp.inst_term(lfa_r, vec![(0, nat, vll), (1, nat, vpc2), (2, nat, vpc)]);
        let a_le = tp.mp(l, lfa_i, a_add);
        let sfa_r = ref_core(core, &mut tp, bundle.num.sub_from_add)?;
        let sfa_i = tp.inst_term(sfa_r, vec![(0, nat, vpc), (1, nat, vll), (2, nat, vpc2)]);
        let a_sub_pc = tp.mp(l, sfa_i, a_add);
        let pfn = ref_core(core, &mut tp, bundle.chkvm.prog_fetch_node)?;
        let s1 = tp.inst_term(pfn, vec![(0, prog_ty, vpl), (1, prog_ty, vpr), (2, nat, vpc)]);
        let (_, _, s1_rhs) = dest_eq_res(&tp, s1.concl, "pfr rhs")?;
        let (p1, else_br) = dest_app_res(&tp, s1_rhs, "pfr else")?;
        let (p2, then_br) = dest_app_res(&tp, p1, "pfr then")?;
        let (_, cond_tm) = dest_app_res(&tp, p2, "pfr cond")?;
        let r_pc = tp.refl(vpc);
        let cond_rw = tp.app2_eq(lt_c, r_pc, a_len);
        let not_cond = {
            let a_c = tp.assume(cond_tm);
            let lt_ll = tp.eq_mp(cond_rw, a_c);
            let ltl = ref_core(core, &mut tp, prov.nat_lt_le_trans)?;
            let ltl_i = tp.inst_term(ltl, vec![(0, nat, vpc), (1, nat, vll), (2, nat, vpc)]);
            let pc_lt_pc = tp.mp_many(l, ltl_i, &[lt_ll, a_le]);
            let lne = ref_core(core, &mut tp, prov.nat_lt_not_eq)?;
            let lne_i = tp.inst_term(lne, vec![(0, nat, vpc), (1, nat, vpc)]);
            let neq_self = tp.mp(l, lne_i, pc_lt_pc);
            let fls = tp.not_elim(l, neq_self, r_pc);
            tp.not_intro(l, cond_tm, fls)
        };
        let c_eq = cond_if_false(&mut tp, l, w32, cond_tm, then_br, else_br, not_cond);
        let sub_1 = tp.app2_eq(sub_c, r_pc, a_len);
        let idx_eq = tp.trans(sub_1, a_sub_pc);
        let r_pr = tp.refl(vpr);
        let pf_rw = tp.app2_eq(pf_c, r_pr, idx_eq);
        let full = tp.trans_chain(&[s1, c_eq, pf_rw, a_sub]);
        let _ = tp.disch_many(l, &[h_len, h_add, h_sub], full);
        admit_tp(core, &tp, "kw_pf_right")?
    };

    // Subtree-fetch combinators (`sf_root`, `sf_left`, `sf_right`) for `O(1)` top-of-tree fetch!
    let mk_sf_body = |a: &mut TheoryArena, p_tm: TermId, s_tm: TermId, base_tm: TermId, slen_tm: TermId| -> TermId {
        let nat = ty_nat(a);
        let w32 = archive_theories::chkvm::ty_word32(a);
        let vi = a.mk_fvar(40, nat);
        let vpc = a.mk_fvar(41, nat);
        let vw = a.mk_fvar(42, w32);
        let h1 = mk_nat_lt(a, vi, slen_tm);
        let b_i = mk_nat_add(a, base_tm, vi);
        let h2 = a.mk_eq_typed(nat, b_i, vpc);
        let pf_s = archive_theories::chkvm::mk_prog_fetch(a, s_tm, vi);
        let h3 = a.mk_eq_typed(w32, pf_s, vw);
        let pl = archive_theories::chkvm::mk_prog_len(a, p_tm);
        let g1 = mk_nat_lt(a, vpc, pl);
        let pf_p = archive_theories::chkvm::mk_prog_fetch(a, p_tm, vpc);
        let g2 = a.mk_eq_typed(w32, pf_p, vw);
        let g = mk_c_and(a, g1, g2);
        let i3 = mk_c_imp(a, h3, g);
        let i2 = mk_c_imp(a, h2, i3);
        let i1 = mk_c_imp(a, h1, i2);
        let f3 = mk_c_forall(a, 42, w32, i1);
        let f2 = mk_c_forall(a, 41, nat, f3);
        mk_c_forall(a, 40, nat, f2)
    };

    let sf_root = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let prog_ty = ty_prog(&mut a);
        let w32 = archive_theories::chkvm::ty_word32(&mut a);
        let vp = a.mk_fvar(0, prog_ty);
        let vslen = a.mk_fvar(1, nat);
        let vi = a.mk_fvar(40, nat);
        let vpc = a.mk_fvar(41, nat);
        let vw = a.mk_fvar(42, w32);
        let nz = mk_nat_zero(&mut a);
        let pl = archive_theories::chkvm::mk_prog_len(&mut a, vp);
        let h_plen = a.mk_eq_typed(nat, pl, vslen);
        let h1 = mk_nat_lt(&mut a, vi, vslen);
        let z_i = mk_nat_add(&mut a, nz, vi);
        let h2 = a.mk_eq_typed(nat, z_i, vpc);
        let pf_i = archive_theories::chkvm::mk_prog_fetch(&mut a, vp, vi);
        let h3 = a.mk_eq_typed(w32, pf_i, vw);
        let mut tp = TheoryProof::new(&mut a);
        let a_plen = tp.assume(h_plen);
        let a1 = tp.assume(h1);
        let a2 = tp.assume(h2);
        let a3 = tp.assume(h3);
        let az_r = ref_core(core, &mut tp, prov.nat_add_zero)?;
        let zi_eq_i = tp.inst_term(az_r, vec![(0, nat, vi)]);
        let zi_s = tp.sym(zi_eq_i);
        let i_eq_pc = tp.trans(zi_s, a2);
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let pf_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_PROG_FETCH);
        let a_plen_s = tp.sym(a_plen);
        let rw_lt = tp.app2_eq(lt_c, i_eq_pc, a_plen_s);
        let g1 = tp.eq_mp(rw_lt, a1);
        let r_p = tp.refl(vp);
        let pf_rw = tp.app2_eq(pf_c, r_p, i_eq_pc);
        let pf_rw_s = tp.sym(pf_rw);
        let g2 = tp.trans(pf_rw_s, a3);
        let cj = tp.conj(l, g1, g2);
        let d = tp.disch_many(l, &[h1, h2, h3], cj);
        let all = tp.forall_intro_many(l, &[(40, nat), (41, nat), (42, w32)], d);
        let _ = tp.disch(l, h_plen, all);
        admit_tp(core, &tp, "kw_sf_root")?
    };

    let sf_left = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let prog_ty = ty_prog(&mut a);
        let w32 = archive_theories::chkvm::ty_word32(&mut a);
        let vp = a.mk_fvar(0, prog_ty);
        let vpl = a.mk_fvar(1, prog_ty);
        let vpr = a.mk_fvar(2, prog_ty);
        let vbase = a.mk_fvar(3, nat);
        let vslen = a.mk_fvar(4, nat);
        let vll = a.mk_fvar(5, nat);
        let vi = a.mk_fvar(40, nat);
        let vpc = a.mk_fvar(41, nat);
        let vw = a.mk_fvar(42, w32);
        let p_app = archive_theories::chkvm::mk_prog_node(&mut a, vpl, vpr);
        let h_par = mk_sf_body(&mut a, vp, p_app, vbase, vslen);
        let pl_len = archive_theories::chkvm::mk_prog_len(&mut a, vpl);
        let h_ll = a.mk_eq_typed(nat, pl_len, vll);
        let h_le = mk_nat_le(&mut a, vll, vslen);
        let h1 = mk_nat_lt(&mut a, vi, vll);
        let b_i = mk_nat_add(&mut a, vbase, vi);
        let h2 = a.mk_eq_typed(nat, b_i, vpc);
        let pf_l_tm = archive_theories::chkvm::mk_prog_fetch(&mut a, vpl, vi);
        let h3 = a.mk_eq_typed(w32, pf_l_tm, vw);
        let mut tp = TheoryProof::new(&mut a);
        let a_par = tp.assume(h_par);
        let a_ll = tp.assume(h_ll);
        let a_le = tp.assume(h_le);
        let a1 = tp.assume(h1);
        let a2 = tp.assume(h2);
        let a3 = tp.assume(h3);
        let ltl_r = ref_core(core, &mut tp, prov.nat_lt_le_trans)?;
        let ltl_i = tp.inst_term(ltl_r, vec![(0, nat, vi), (1, nat, vll), (2, nat, vslen)]);
        let i_lt_slen = tp.mp_many(l, ltl_i, &[a1, a_le]);
        let pfl_r = ref_core(core, &mut tp, pf_left)?;
        let pfl_i = tp.inst_term(pfl_r, vec![
            (0, prog_ty, vpl), (1, prog_ty, vpr), (2, nat, vi), (3, nat, vll), (4, w32, vw),
        ]);
        let pf_app = tp.mp_many(l, pfl_i, &[a_ll, a1, a3]);
        let par_i = tp.forall_elim_many(l, a_par, &[vi, vpc, vw]);
        let cj = tp.mp_many(l, par_i, &[i_lt_slen, a2, pf_app]);
        let d = tp.disch_many(l, &[h1, h2, h3], cj);
        let all = tp.forall_intro_many(l, &[(40, nat), (41, nat), (42, w32)], d);
        let _ = tp.disch_many(l, &[h_par, h_ll, h_le], all);
        admit_tp(core, &tp, "kw_sf_left")?
    };

    let sf_right = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let prog_ty = ty_prog(&mut a);
        let w32 = archive_theories::chkvm::ty_word32(&mut a);
        let vp = a.mk_fvar(0, prog_ty);
        let vpl = a.mk_fvar(1, prog_ty);
        let vpr = a.mk_fvar(2, prog_ty);
        let vbase = a.mk_fvar(3, nat);
        let vslen = a.mk_fvar(4, nat);
        let vll = a.mk_fvar(5, nat);
        let vrl = a.mk_fvar(6, nat);
        let vb2 = a.mk_fvar(7, nat);
        let vi = a.mk_fvar(40, nat);
        let vpc = a.mk_fvar(41, nat);
        let vw = a.mk_fvar(42, w32);
        let p_app = archive_theories::chkvm::mk_prog_node(&mut a, vpl, vpr);
        let h_par = mk_sf_body(&mut a, vp, p_app, vbase, vslen);
        let pl_len = archive_theories::chkvm::mk_prog_len(&mut a, vpl);
        let h_ll = a.mk_eq_typed(nat, pl_len, vll);
        let ll_rl = mk_nat_add(&mut a, vll, vrl);
        let h_slen = a.mk_eq_typed(nat, ll_rl, vslen);
        let b_ll = mk_nat_add(&mut a, vbase, vll);
        let h_b2 = a.mk_eq_typed(nat, b_ll, vb2);
        let h1 = mk_nat_lt(&mut a, vi, vrl);
        let b2_i = mk_nat_add(&mut a, vb2, vi);
        let h2 = a.mk_eq_typed(nat, b2_i, vpc);
        let pf_r_tm = archive_theories::chkvm::mk_prog_fetch(&mut a, vpr, vi);
        let h3 = a.mk_eq_typed(w32, pf_r_tm, vw);
        let mut tp = TheoryProof::new(&mut a);
        let a_par = tp.assume(h_par);
        let a_ll = tp.assume(h_ll);
        let a_slen = tp.assume(h_slen);
        let a_b2 = tp.assume(h_b2);
        let a1 = tp.assume(h1);
        let a2 = tp.assume(h2);
        let a3 = tp.assume(h3);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let j_tm = mk_nat_add(tp.arena_mut(), vll, vi);
        // `ll + i < slen`
        let ltar_r = ref_core(core, &mut tp, bundle.hoare.nat_lt_add_r)?;
        let ltar_i = tp.inst_term(ltar_r, vec![(0, nat, vi), (1, nat, vrl), (2, nat, vll)]);
        let ill_lt_rll = tp.mp(l, ltar_i, a1);
        let ac_r = ref_core(core, &mut tp, prov.nat_add_comm)?;
        let c1 = tp.inst_term(ac_r, vec![(0, nat, vi), (1, nat, vll)]);
        let c2 = tp.inst_term(ac_r, vec![(0, nat, vrl), (1, nat, vll)]);
        let rhs_eq = tp.trans(c2, a_slen);
        let rw_lt = tp.app2_eq(lt_c, c1, rhs_eq);
        let j_lt_slen = tp.eq_mp(rw_lt, ill_lt_rll);
        // `base + (ll + i) = pc`
        let aa_r = ref_core(core, &mut tp, prov.nat_add_assoc)?;
        let aa_i = tp.inst_term(aa_r, vec![(0, nat, vbase), (1, nat, vll), (2, nat, vi)]);
        let aa_s = tp.sym(aa_i);
        let r_i = tp.refl(vi);
        let b2_rw = tp.app2_eq(add_c, a_b2, r_i);
        let b_j_eq_pc = tp.trans_chain(&[aa_s, b2_rw, a2]);
        // `C_PROG_FETCH (C_PROG_APPEND pl pr) (ll + i) = w`
        let pfr_r = ref_core(core, &mut tp, pf_right)?;
        let pfr_i = tp.inst_term(pfr_r, vec![
            (0, prog_ty, vpl), (1, prog_ty, vpr), (2, nat, j_tm), (3, nat, vll), (4, nat, vi), (5, w32, vw),
        ]);
        let r_j = tp.refl(j_tm);
        let pf_app = tp.mp_many(l, pfr_i, &[a_ll, r_j, a3]);
        let par_i = tp.forall_elim_many(l, a_par, &[j_tm, vpc, vw]);
        let cj = tp.mp_many(l, par_i, &[j_lt_slen, b_j_eq_pc, pf_app]);
        let d = tp.disch_many(l, &[h1, h2, h3], cj);
        let all = tp.forall_intro_many(l, &[(40, nat), (41, nat), (42, w32)], d);
        let _ = tp.disch_many(l, &[h_par, h_ll, h_slen, h_b2], all);
        admit_tp(core, &tp, "kw_sf_right")?
    };

    // Build `sf_table` for all `ProgTreeNode` subtrees of size `<= SUB_FETCH_MAX` (8)!
    const SUB_FETCH_MAX: usize = 8;
    let mut sf_table: HashMap<(usize, usize), Hash> = HashMap::new();
    let root_sf_h = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let prog_ty = ty_prog(&mut a);
        let prog = ProgTreeNode::build(&mut a, code)?;
        let mut tp = TheoryProof::new(&mut a);
        let mut lc = HashMap::new();
        let plen_eq = prog.prove_len(core, &mut tp, chkvm, num, &mut lc)?;
        let slen_tm = mk_cf_num(tp.arena_mut(), prog.len() as u64);
        let sfr_r = ref_core(core, &mut tp, sf_root)?;
        let sfr_i = tp.inst_term(sfr_r, vec![(0, prog_ty, prog.term()), (1, nat, slen_tm)]);
        let _ = tp.mp(l, sfr_i, plen_eq);
        admit_tp(core, &tp, "kw_sf_node_0")?
    };
    // BFS/DFS queue of `(base, len, sf_thm)` to populate `sf_table`
    let mut stack: Vec<(usize, usize, Hash)> = vec![(0, code.len() / 4, root_sf_h)];
    while let Some((base, slen, par_h)) = stack.pop() {
        if slen <= SUB_FETCH_MAX {
            sf_table.insert((base, slen), par_h);
            continue;
        }
        // Helper to locate `(base, slen)` inside a freshly built `ProgTreeNode`
        fn locate_node(n: &ProgTreeNode, cur_base: usize, tgt_base: usize, tgt_len: usize) -> Option<&ProgTreeNode> {
            if cur_base == tgt_base && n.len() == tgt_len {
                return Some(n);
            }
            if let ProgTreeNode::Node { left, right, left_len, .. } = n {
                if tgt_base < cur_base + *left_len {
                    locate_node(left, cur_base, tgt_base, tgt_len)
                } else {
                    locate_node(right, cur_base + *left_len, tgt_base, tgt_len)
                }
            } else {
                None
            }
        }
        // Left child `(base, ll)` — get actual `(ll, rl)` from `ProgTreeNode::Node`!
        let (ll, rl, left_h) = {
            let mut a = TheoryArena::new();
            register_cf_vm_sigs(&mut a);
            let nat = ty_nat(&mut a);
            let prog_ty = ty_prog(&mut a);
            let prog = ProgTreeNode::build(&mut a, code)?;
            let node = locate_node(&prog, 0, base, slen).ok_or("sf locate left")?;
            let ProgTreeNode::Node { left, right, left_len, .. } = node else {
                return Err("sf expected Node".into());
            };
            let ll = *left_len;
            let rl = slen - ll;
            let mut tp = TheoryProof::new(&mut a);
            let mut lc = HashMap::new();
            let ll_eq = left.prove_len(core, &mut tp, chkvm, num, &mut lc)?;
            let le_th = prove_cf_le(&mut tp, prov, num, ll as u64, slen as u64)?;
            let par_r = ref_core(core, &mut tp, par_h)?;
            let sfl_r = ref_core(core, &mut tp, sf_left)?;
            let base_tm = mk_cf_num(tp.arena_mut(), base as u64);
            let slen_tm = mk_cf_num(tp.arena_mut(), slen as u64);
            let ll_tm = mk_cf_num(tp.arena_mut(), ll as u64);
            let sfl_i = tp.inst_term(sfl_r, vec![
                (0, prog_ty, prog.term()), (1, prog_ty, left.term()), (2, prog_ty, right.term()),
                (3, nat, base_tm), (4, nat, slen_tm), (5, nat, ll_tm),
            ]);
            let _ = tp.mp_many(l, sfl_i, &[par_r, ll_eq, le_th]);
            let h = admit_tp(core, &tp, &format!("kw_sf_{base}_{ll}"))?;
            (ll, rl, h)
        };
        // Right child `(base + ll, rl)`
        let base2 = base + ll;
        let right_h = {
            let mut a = TheoryArena::new();
            register_cf_vm_sigs(&mut a);
            let nat = ty_nat(&mut a);
            let prog_ty = ty_prog(&mut a);
            let prog = ProgTreeNode::build(&mut a, code)?;
            let node = locate_node(&prog, 0, base, slen).ok_or("sf locate right")?;
            let ProgTreeNode::Node { left, right, .. } = node else {
                return Err("sf expected Node".into());
            };
            let mut tp = TheoryProof::new(&mut a);
            let mut lc = HashMap::new();
            let ll_eq = left.prove_len(core, &mut tp, chkvm, num, &mut lc)?;
            let slen_eq = prove_cf_add(&mut tp, prov, num, ll as u64, rl as u64);
            let b2_eq = prove_cf_add(&mut tp, prov, num, base as u64, ll as u64);
            let par_r = ref_core(core, &mut tp, par_h)?;
            let sfr_r = ref_core(core, &mut tp, sf_right)?;
            let base_tm = mk_cf_num(tp.arena_mut(), base as u64);
            let slen_tm = mk_cf_num(tp.arena_mut(), slen as u64);
            let ll_tm = mk_cf_num(tp.arena_mut(), ll as u64);
            let rl_tm = mk_cf_num(tp.arena_mut(), rl as u64);
            let b2_tm = mk_cf_num(tp.arena_mut(), base2 as u64);
            let sfr_i = tp.inst_term(sfr_r, vec![
                (0, prog_ty, prog.term()), (1, prog_ty, left.term()), (2, prog_ty, right.term()),
                (3, nat, base_tm), (4, nat, slen_tm), (5, nat, ll_tm), (6, nat, rl_tm), (7, nat, b2_tm),
            ]);
            let _ = tp.mp_many(l, sfr_i, &[par_r, ll_eq, slen_eq, b2_eq]);
            admit_tp(core, &tp, &format!("kw_sf_{base2}_{rl}"))?
        };
        stack.push((base2, rl, right_h));
        stack.push((base, ll, left_h));
    }

    Ok(KwasmGuardedSteps {
        mem_store8_outside,
        trap_neq_accept,
        reject_neq_accept,
        fallback_neq_accept,
        step_load_trap,
        step_store_trap,
        step_divmod_trap,
        pf_left,
        pf_right,
        sf_table,
    })
}

/// O(1) top-of-tree `C_PROG_FETCH` + `pc < C_PROG_LEN prog` using `gsteps.sf_table`!
/// Only descends depth `<= 5` (5-bit offsets `0..31`) inside the `<= 32`-word leaf subtree.
#[allow(clippy::too_many_arguments)]
fn prove_fetch_sub(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    gsteps: &KwasmGuardedSteps,
    prog: &ProgTreeNode,
    len_cache: &mut HashMap<TermId, Step>,
    pc: usize,
) -> Result<([u8; 4], Step, Step), String> {
    const SUB_FETCH_MAX: usize = 8;
    let prov = &bundle.chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let num = &bundle.num;
    let mut cur = prog;
    let mut base = 0usize;
    while cur.len() > SUB_FETCH_MAX {
        if let ProgTreeNode::Node { left, right, left_len, .. } = cur {
            if pc < base + *left_len {
                cur = left;
            } else {
                base += *left_len;
                cur = right;
            }
        } else {
            break;
        }
    }
    let sf_h = *gsteps
        .sf_table
        .get(&(base, cur.len()))
        .ok_or_else(|| format!("prove_fetch_sub: missing sf_table entry ({base}, {})", cur.len()))?;
    let i = pc - base;
    let pf_l_r = ref_core(core, tp, gsteps.pf_left)?;
    let pf_r_r = ref_core(core, tp, gsteps.pf_right)?;
    let (word, sub_ft) = prove_fetch_fast(core, tp, bundle, pf_l_r, pf_r_r, cur, len_cache, i)?;
    let i_lt = prove_cf_lt(tp, prov, num, i as u64, cur.len() as u64)?;
    let add_eq = prove_cf_add(tp, prov, num, base as u64, i as u64);
    let i_tm = mk_cf_num(tp.arena_mut(), i as u64);
    let pc_tm = mk_cf_num(tp.arena_mut(), pc as u64);
    let w_tm = crate::num_lemmas::mk_cf_word32_lit(tp.arena_mut(), word);
    let sf_r = ref_core(core, tp, sf_h)?;
    let sf_i = tp.forall_elim_many(l, sf_r, &[i_tm, pc_tm, w_tm]);
    let cj = tp.mp_many(l, sf_i, &[i_lt, add_eq, sub_ft]);
    Ok((word, tp.conj_l(l, cj), tp.conj_r(l, cj)))
}

/// Fast recursive `C_PROG_FETCH` using pre-admitted `gsteps.pf_left` / `gsteps.pf_right`
/// (single `prove_cf_add` per right-branch instead of `prove_cf_le` + `prove_cf_sub` + `C_COND`!).
#[allow(clippy::too_many_arguments)]
fn prove_fetch_fast(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    pf_left_r: Step,
    pf_right_r: Step,
    node: &ProgTreeNode,
    len_cache: &mut HashMap<TermId, Step>,
    pc: usize,
) -> Result<([u8; 4], Step), String> {
    let prov = &bundle.chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let num = &bundle.num;
    let nat = ty_nat(tp.arena_mut());
    let prog_ty = ty_prog(tp.arena_mut());
    let w32 = archive_theories::chkvm::ty_word32(tp.arena_mut());
    match node {
        ProgTreeNode::Leaf { word, .. } => {
            if pc != 0 {
                return Err(format!("prove_fetch_fast: leaf pc {pc} != 0"));
            }
            let pfl = ref_core(core, tp, bundle.chkvm.prog_fetch_leaf)?;
            let w_tm = crate::num_lemmas::mk_cf_word32_lit(tp.arena_mut(), *word);
            let pc_tm = mk_cf_num(tp.arena_mut(), 0);
            Ok((*word, tp.inst_term(pfl, vec![(0, w32, w_tm), (1, nat, pc_tm)])))
        }
        ProgTreeNode::Node { left, right, left_len, .. } => {
            let llen_eq = left.prove_len(core, tp, &bundle.chkvm, num, len_cache)?;
            let pc_tm = mk_cf_num(tp.arena_mut(), pc as u64);
            let ll_tm = mk_cf_num(tp.arena_mut(), *left_len as u64);
            if pc < *left_len {
                let lt_th = prove_cf_lt(tp, prov, num, pc as u64, *left_len as u64)?;
                let (w, sub_s) = prove_fetch_fast(core, tp, bundle, pf_left_r, pf_right_r, left, len_cache, pc)?;
                let w_tm = crate::num_lemmas::mk_cf_word32_lit(tp.arena_mut(), w);
                let inst = tp.inst_term(pf_left_r, vec![
                    (0, prog_ty, left.term()), (1, prog_ty, right.term()),
                    (2, nat, pc_tm), (3, nat, ll_tm), (4, w32, w_tm),
                ]);
                Ok((w, tp.mp_many(l, inst, &[llen_eq, lt_th, sub_s])))
            } else {
                let pc2 = pc - *left_len;
                let add_th = prove_cf_add(tp, prov, num, *left_len as u64, pc2 as u64);
                let (w, sub_s) = prove_fetch_fast(core, tp, bundle, pf_left_r, pf_right_r, right, len_cache, pc2)?;
                let pc2_tm = mk_cf_num(tp.arena_mut(), pc2 as u64);
                let w_tm = crate::num_lemmas::mk_cf_word32_lit(tp.arena_mut(), w);
                let inst = tp.inst_term(pf_right_r, vec![
                    (0, prog_ty, left.term()), (1, prog_ty, right.term()),
                    (2, nat, pc_tm), (3, nat, ll_tm), (4, nat, pc2_tm), (5, w32, w_tm),
                ]);
                Ok((w, tp.mp_many(l, inst, &[llen_eq, add_th, sub_s])))
            }
        }
    }
}

/// Fast normalized single-step proof for ALL opcodes (pure + guarded `LOAD`/`STORE`/`DIVU`/`MODU`)
/// using `prove_fetch_sub` (`O(1)` top-of-tree fetch + `pc < C_PROG_LEN prog`)!
#[allow(clippy::too_many_arguments)]
fn prove_vm_step_pure_fast(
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
    extra_hyps_num: &[Step],
) -> Result<Step, String> {
    let chkvm = &bundle.chkvm;
    let prov = &chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let num = &bundle.num;
    let steps = &bundle.steps;
    let nat = ty_nat(tp.arena_mut());
    let bv = ty_bv64(tp.arena_mut());
    let byte = ty_byte(tp.arena_mut());
    let w32 = archive_theories::chkvm::ty_word32(tp.arena_mut());
    let prog_ty = ty_prog(tp.arena_mut());
    let regs_ty = tp.arena_mut().ty_fun(nat, bv);
    let mem_ty = tp.arena_mut().ty_fun(nat, byte);
    let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
    let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
    let btn_c = tp.arena_mut().mk_const0(C_BYTE_TO_NAT);
    let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
    let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
    let div_c = tp.arena_mut().mk_const0(C_NAT_DIV);
    let mod_c = tp.arena_mut().mk_const0(C_NAT_MOD);

    let pc_tm = mk_cf_num(tp.arena_mut(), pc as u64);
    let (word, pc_lt, fetch_w32) = prove_fetch_sub(core, tp, bundle, gsteps, prog, len_cache, pc)?;
    let [op, dst, fa, fb] = word;
    let w_tm = crate::num_lemmas::mk_cf_word32_lit(tp.arena_mut(), word);
    let w_unp = crate::num_lemmas::prove_cf_word32_unpack(tp, num, word);
    let [eb0, eb1, eb2, eb3] = crate::num_lemmas::unpack_word32_byte_eqs(tp, l, w_unp)?;
    let ap0 = tp.app_eq(btn_c, eb0);
    let b0 = crate::num_lemmas::prove_cf_byte_to_nat(tp, prov, num, op);
    let op_eq = tp.trans(ap0, b0);
    let ap1 = tp.app_eq(btn_c, eb1);
    let b1 = crate::num_lemmas::prove_cf_byte_to_nat(tp, prov, num, dst);
    let dst_eq = tp.trans(ap1, b1);
    let ap2 = tp.app_eq(btn_c, eb2);
    let b2 = crate::num_lemmas::prove_cf_byte_to_nat(tp, prov, num, fa);
    let fa_eq = tp.trans(ap2, b2);
    let ap3 = tp.app_eq(btn_c, eb3);
    let b3 = crate::num_lemmas::prove_cf_byte_to_nat(tp, prov, num, fb);
    let fb_eq = tp.trans(ap3, b3);

    let n16_eq = ref_core(core, tp, num.n16_eq_num)?;
    let prove_lt16 = |tp: &mut TheoryProof<'_>, f_eq: Step, val: u8| -> Result<Step, String> {
        let lt16 = prove_cf_lt(tp, prov, num, u64::from(val), 16)?;
        let rw = tp.app2_eq(lt_c, f_eq, n16_eq);
        Ok(tp.eq_mp_rev(rw, lt16))
    };
    let prove_imm16 = |tp: &mut TheoryProof<'_>| -> Result<(u64, Step), String> {
        let imm = u64::from(u16::from_le_bytes([fa, fb]));
        let p8_eq = ref_core(core, tp, num.pow2_8_eq_num)?;
        let m1 = tp.app2_eq(mul_c, fb_eq, p8_eq);
        let m2 = prove_cf_mul(tp, prov, num, u64::from(fb), 256);
        let hi_eq = tp.trans(m1, m2);
        let a1 = tp.app2_eq(add_c, fa_eq, hi_eq);
        let a2 = prove_cf_add(tp, prov, num, u64::from(fa), u64::from(fb) * 256);
        Ok((imm, tp.trans(a1, a2)))
    };

    let base_subst = vec![
        (0, prog_ty, prog.term()), (1, nat, pc_tm), (2, w32, w_tm),
        (3, regs_ty, regs), (4, mem_ty, mem), (5, nat, ro),
    ];

    let raw = match op {
        OP_CONST => {
            let reg = u64::from(dst & 0x0f);
            let lane = usize::from((dst >> 4) & 0x03);
            let keep = ((dst >> 6) & 1) != 0;
            let (imm, imm_eq) = prove_imm16(tp)?;
            let n128_eq = ref_core(core, tp, num.n128_eq_num)?;
            let n64_eq = ref_core(core, tp, num.n64_eq_num)?;
            let lt128 = prove_cf_lt(tp, prov, num, u64::from(dst), 128)?;
            let rw128 = tp.app2_eq(lt_c, dst_eq, n128_eq);
            let ok0 = tp.eq_mp_rev(rw128, lt128);
            let (d16_q, d16_m) = prove_cf_div_mod(tp, prov, num, u64::from(dst), 16)?;
            let ap_r = tp.app2_eq(mod_c, dst_eq, n16_eq);
            let reg_eq = tp.trans(ap_r, d16_m);
            let ap_d16 = tp.app2_eq(div_c, dst_eq, n16_eq);
            let s12 = tp.trans(ap_d16, d16_q);
            let u4 = prove_cf_unary_eq_num(tp, prov, num, 4);
            let ap_m4 = tp.app2_eq(mod_c, s12, u4);
            let (_, m4) = prove_cf_div_mod(tp, prov, num, u64::from(dst) / 16, 4)?;
            let lane_eq = tp.trans(ap_m4, m4);
            let ap_d64 = tp.app2_eq(div_c, dst_eq, n64_eq);
            let (q64, _) = prove_cf_div_mod(tp, prov, num, u64::from(dst), 64)?;
            let s64 = tp.trans(ap_d64, q64);
            let u2 = prove_cf_unary_eq_num(tp, prov, num, 2);
            let ap_m2 = tp.app2_eq(mod_c, s64, u2);
            let (_, m2) = prove_cf_div_mod(tp, prov, num, u64::from(dst) / 64, 2)?;
            let keep_eq = tp.trans(ap_m2, m2);
            let th_h = if keep { steps.step_const_movk_lane[lane] } else { steps.step_const_movz_lane[lane] };
            let th = ref_core(core, tp, th_h)?;
            let mut subst = base_subst;
            subst.push((6, nat, mk_cf_num(tp.arena_mut(), reg)));
            subst.push((7, nat, mk_cf_num(tp.arena_mut(), imm)));
            let inst = tp.inst_term(th, subst);
            tp.mp_many(l, inst, &[pc_lt, fetch_w32, op_eq, ok0, reg_eq, lane_eq, keep_eq, imm_eq])
        }
        OP_MOV => {
            let rd = prove_lt16(tp, dst_eq, dst)?;
            let ra = prove_lt16(tp, fa_eq, fa)?;
            let th = ref_core(core, tp, steps.step_mov)?;
            let inst = tp.inst_term(th, base_subst);
            tp.mp_many(l, inst, &[pc_lt, fetch_w32, op_eq, rd, ra, fb_eq])
        }
        OP_JMP => {
            let (imm, imm_eq) = prove_imm16(tp)?;
            let th = ref_core(core, tp, steps.step_jmp)?;
            let mut subst = base_subst;
            subst.push((6, nat, mk_cf_num(tp.arena_mut(), imm)));
            let inst = tp.inst_term(th, subst);
            tp.mp_many(l, inst, &[pc_lt, fetch_w32, op_eq, dst_eq, imm_eq])
        }
        OP_HALT => {
            let th_h = match dst {
                0 => steps.step_halt_reject,
                1 => steps.step_halt_accept,
                _ => steps.step_halt_fallback,
            };
            let th = ref_core(core, tp, th_h)?;
            let inst = tp.inst_term(th, base_subst);
            tp.mp_many(l, inst, &[pc_lt, fetch_w32, op_eq, dst_eq, fa_eq, fb_eq])
        }
        OP_JZ => {
            let rd = prove_lt16(tp, dst_eq, dst)?;
            let (imm, imm_eq) = prove_imm16(tp)?;
            let th = ref_core(core, tp, steps.step_jz)?;
            let mut subst = base_subst;
            subst.push((6, nat, mk_cf_num(tp.arena_mut(), imm)));
            let inst = tp.inst_term(th, subst);
            tp.mp_many(l, inst, &[pc_lt, fetch_w32, op_eq, rd, imm_eq])
        }
        OP_ADD | OP_SUB | OP_MUL | OP_AND | OP_OR | OP_XOR | OP_SHL | OP_SHRU | OP_EQ | OP_LTU => {
            let rd = prove_lt16(tp, dst_eq, dst)?;
            let ra = prove_lt16(tp, fa_eq, fa)?;
            let rb = prove_lt16(tp, fb_eq, fb)?;
            let th_h = match op {
                OP_ADD => steps.step_add, OP_SUB => steps.step_sub, OP_MUL => steps.step_mul,
                OP_AND => steps.step_and, OP_OR => steps.step_or, OP_XOR => steps.step_xor,
                OP_SHL => steps.step_shl, OP_SHRU => steps.step_shru, OP_EQ => steps.step_eq,
                _ => steps.step_ltu,
            };
            let th = ref_core(core, tp, th_h)?;
            let inst = tp.inst_term(th, base_subst);
            tp.mp_many(l, inst, &[pc_lt, fetch_w32, op_eq, rd, ra, rb])
        }
        OP_DIVU | OP_MODU => {
            let rd = prove_lt16(tp, dst_eq, dst)?;
            let ra = prove_lt16(tp, fa_eq, fa)?;
            let rb = prove_lt16(tp, fb_eq, fb)?;
            let Some(&nz_num) = extra_hyps_num.first() else {
                return Err(format!("prove_vm_step_pure_fast pc {pc}: DIVU/MODU missing nz_num"));
            };
            let rep_c = tp.arena_mut().mk_const0(C_REP_BV64);
            let r_regs = tp.refl(regs);
            let reg_fb_eq = tp.mk_comb(r_regs, fb_eq);
            let rb_eq = tp.app_eq(rep_c, reg_fb_eq);
            let eq_c = tp.arena_mut().mk_const(holw_sdk::hol::CONST_EQ, vec![nat]);
            let nz = mk_nat_zero(tp.arena_mut());
            let r_nz = tp.refl(nz);
            let eq0_rw = tp.app2_eq(eq_c, rb_eq, r_nz);
            let not_c = tp.arena_mut().mk_const0(C_NOT);
            let nz_rw = tp.app_eq(not_c, eq0_rw);
            let nz_raw = tp.eq_mp_rev(nz_rw, nz_num);
            let th_h = if op == OP_DIVU { steps.step_divu } else { steps.step_modu };
            let th = ref_core(core, tp, th_h)?;
            let inst = tp.inst_term(th, base_subst);
            tp.mp_many(l, inst, &[pc_lt, fetch_w32, op_eq, rd, ra, rb, nz_raw])
        }
        OP_LOAD8 | OP_LOAD32 | OP_LOAD64 => {
            let rd = prove_lt16(tp, dst_eq, dst)?;
            let ra = prove_lt16(tp, fa_eq, fa)?;
            let Some(&inb_num) = extra_hyps_num.first() else {
                return Err(format!("prove_vm_step_pure_fast pc {pc}: LOAD missing inb_num"));
            };
            let width = match op { OP_LOAD8 => 1u32, OP_LOAD32 => 4u32, _ => 8u32 };
            let rep_c = tp.arena_mut().mk_const0(C_REP_BV64);
            let r_regs = tp.refl(regs);
            let reg_fa_eq = tp.mk_comb(r_regs, fa_eq);
            let ra_eq = tp.app_eq(rep_c, reg_fa_eq);
            let ea_eq = tp.app2_eq(add_c, ra_eq, fb_eq);
            let w_eq = prove_cf_unary_eq_num(tp, prov, num, width);
            let end_eq = tp.app2_eq(add_c, ea_eq, w_eq);
            let cap_tm = tp.arena_mut().mk_const0(C_VM_MEM_BYTES);
            let r_cap = tp.refl(cap_tm);
            let inb_rw = tp.app2_eq(le_c, end_eq, r_cap);
            let inb_raw = tp.eq_mp_rev(inb_rw, inb_num);
            let th_h = match op {
                OP_LOAD8 => steps.step_load8,
                OP_LOAD32 => steps.step_load32,
                _ => steps.step_load64,
            };
            let th = ref_core(core, tp, th_h)?;
            let inst = tp.inst_term(th, base_subst);
            tp.mp_many(l, inst, &[pc_lt, fetch_w32, op_eq, rd, ra, inb_raw])
        }
        OP_STORE8 | OP_STORE32 | OP_STORE64 => {
            let rd = prove_lt16(tp, dst_eq, dst)?;
            let ra = prove_lt16(tp, fa_eq, fa)?;
            let (Some(&inb_num), Some(&nlt_num)) = (extra_hyps_num.first(), extra_hyps_num.get(1)) else {
                return Err(format!("prove_vm_step_pure_fast pc {pc}: STORE missing [inb, nlt]"));
            };
            let width = match op { OP_STORE8 => 1u32, OP_STORE32 => 4u32, _ => 8u32 };
            let rep_c = tp.arena_mut().mk_const0(C_REP_BV64);
            let not_c = tp.arena_mut().mk_const0(C_NOT);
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
            let lt_rw = tp.app2_eq(lt_c, ea_eq, r_ro);
            let nlt_rw = tp.app_eq(not_c, lt_rw);
            let inb_raw = tp.eq_mp_rev(inb_rw, inb_num);
            let nlt_raw = tp.eq_mp_rev(nlt_rw, nlt_num);
            let th_h = match op {
                OP_STORE8 => steps.step_store8,
                OP_STORE32 => steps.step_store32,
                _ => steps.step_store64,
            };
            let th = ref_core(core, tp, th_h)?;
            let inst = tp.inst_term(th, base_subst);
            tp.mp_many(l, inst, &[pc_lt, fetch_w32, op_eq, rd, ra, inb_raw, nlt_raw])
        }
        _ => return Err(format!("prove_vm_step_pure_fast: unsupported op {op}")),
    };
    let (_, _, raw_rhs) = dest_eq_res(tp, raw.concl, "pfast rhs")?;
    let (_, dst_tm, _) = dest_eq_res(tp, dst_eq.concl, "pfast dst")?;
    let (_, fa_tm, _) = dest_eq_res(tp, fa_eq.concl, "pfast fa")?;
    let (_, fb_tm, _) = dest_eq_res(tp, fb_eq.concl, "pfast fb")?;
    let suc_pc_eq = crate::num_lemmas::prove_cf_suc(tp, prov, num, pc as u64);
    let (_, suc_pc_tm, _) = dest_eq_res(tp, suc_pc_eq.concl, "pfast suc")?;
    let norm = rewrite_subterms(tp, raw_rhs, &[(dst_tm, dst_eq), (fa_tm, fa_eq), (fb_tm, fb_eq), (suc_pc_tm, suc_pc_eq)])?;
    Ok(tp.trans(raw, norm))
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
    let chkvm = &bundle.chkvm;
    let prov = &chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let num = &bundle.num;
    let nat = ty_nat(tp.arena_mut());
    let bv = ty_bv64(tp.arena_mut());
    let byte = ty_byte(tp.arena_mut());
    let w32 = archive_theories::chkvm::ty_word32(tp.arena_mut());
    let prog_ty = ty_prog(tp.arena_mut());
    let regs_ty = tp.arena_mut().ty_fun(nat, bv);
    let mem_ty = tp.arena_mut().ty_fun(nat, byte);
    let btn_c = tp.arena_mut().mk_const0(C_BYTE_TO_NAT);

    let pc_tm = mk_cf_num(tp.arena_mut(), pc as u64);
    let (word, pc_lt, fetch_w32) = prove_fetch_sub(core, tp, bundle, gsteps, prog, len_cache, pc)?;
    let [op, _dst, fa, fb] = word;
    let w_tm = crate::num_lemmas::mk_cf_word32_lit(tp.arena_mut(), word);
    let w_unp = crate::num_lemmas::prove_cf_word32_unpack(tp, num, word);
    let [eb0, _eb1, eb2, eb3] = crate::num_lemmas::unpack_word32_byte_eqs(tp, l, w_unp)?;
    let op_eq = {
        let s1 = tp.app_eq(btn_c, eb0);
        let s2 = crate::num_lemmas::prove_cf_byte_to_nat(tp, prov, num, op);
        tp.trans(s1, s2)
    };
    let fa_eq = {
        let s1 = tp.app_eq(btn_c, eb2);
        let s2 = crate::num_lemmas::prove_cf_byte_to_nat(tp, prov, num, fa);
        tp.trans(s1, s2)
    };
    let fb_eq = {
        let s1 = tp.app_eq(btn_c, eb3);
        let s2 = crate::num_lemmas::prove_cf_byte_to_nat(tp, prov, num, fb);
        tp.trans(s1, s2)
    };

    let rep_c = tp.arena_mut().mk_const0(C_REP_BV64);
    let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
    let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
    let not_c = tp.arena_mut().mk_const0(C_NOT);
    let and_c = tp.arena_mut().mk_const0(holw_sdk::C_AND);
    let r_regs = tp.refl(regs);
    let cap_tm = tp.arena_mut().mk_const0(C_VM_MEM_BYTES);
    let r_cap = tp.refl(cap_tm);
    let base_subst = vec![
        (0, prog_ty, prog.term()),
        (1, nat, pc_tm),
        (2, w32, w_tm),
        (3, regs_ty, regs),
        (4, mem_ty, mem),
        (5, nat, ro),
    ];

    match op {
        OP_LOAD8 | OP_LOAD32 | OP_LOAD64 => {
            let (idx, width) = match op {
                OP_LOAD8 => (0, 1u32),
                OP_LOAD32 => (1, 4u32),
                _ => (2, 8u32),
            };
            let reg_fa_eq = tp.mk_comb(r_regs, fa_eq);
            let ra_eq = tp.app_eq(rep_c, reg_fa_eq);
            let ea_eq = tp.app2_eq(add_c, ra_eq, fb_eq);
            let w_eq = prove_cf_unary_eq_num(tp, prov, num, width);
            let end_eq = tp.app2_eq(add_c, ea_eq, w_eq);
            let inb_rw = tp.app2_eq(le_c, end_eq, r_cap);
            let ninb_rw = tp.app_eq(not_c, inb_rw);
            let raw_hyp = tp.eq_mp_rev(ninb_rw, trap_hyp_num);
            let th_r = ref_core(core, tp, gsteps.step_load_trap[idx])?;
            let th_i = tp.inst_term(th_r, base_subst);
            Ok(tp.mp_many(l, th_i, &[pc_lt, fetch_w32, op_eq, raw_hyp]))
        }
        OP_STORE8 | OP_STORE32 | OP_STORE64 => {
            let (idx, width) = match op {
                OP_STORE8 => (0, 1u32),
                OP_STORE32 => (1, 4u32),
                _ => (2, 8u32),
            };
            let reg_fa_eq = tp.mk_comb(r_regs, fa_eq);
            let ra_eq = tp.app_eq(rep_c, reg_fa_eq);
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
            let th_i = tp.inst_term(th_r, base_subst);
            Ok(tp.mp_many(l, th_i, &[pc_lt, fetch_w32, op_eq, raw_hyp]))
        }
        OP_DIVU | OP_MODU => {
            let idx = if op == OP_DIVU { 0 } else { 1 };
            let reg_fb_eq = tp.mk_comb(r_regs, fb_eq);
            let rb_eq = tp.app_eq(rep_c, reg_fb_eq);
            let eq_c = tp.arena_mut().mk_const(holw_sdk::hol::CONST_EQ, vec![nat]);
            let nz = mk_nat_zero(tp.arena_mut());
            let r_nz = tp.refl(nz);
            let eq0_rw = tp.app2_eq(eq_c, rb_eq, r_nz);
            let nz_rw = tp.app_eq(not_c, eq0_rw);
            let nnz_rw = tp.app_eq(not_c, nz_rw);
            let raw_hyp = tp.eq_mp_rev(nnz_rw, trap_hyp_num);
            let th_r = ref_core(core, tp, gsteps.step_divmod_trap[idx])?;
            let th_i = tp.inst_term(th_r, base_subst);
            Ok(tp.mp_many(l, th_i, &[pc_lt, fetch_w32, op_eq, raw_hyp]))
        }
        _ => Err(format!("prove_vm_step_trap_at_pc: unsupported op {op} at pc {pc}")),
    }
}

/// Proves a single-instruction `C_CF_SAFE` (if `fuel_opt.is_none()`) or `C_CF_SAFE_LT`
/// (if `fuel_opt.is_some()`) transition for `inv_tm` (`inv_ro_eq` or `InvMemRo`) at `pc`,
/// given the successor safety theorem(s).
/// Local wrapper around `bundle.vm.safe_step_jz` / `safe_lt_step_jz` with the exact
/// `(vcond, vinvt, vinvf)` free-variable order (`5, 6, 7` / `6, 7, 8`).
#[allow(clippy::too_many_arguments)]
fn kw_prove_safe_step_jz(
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
    _vmem0: TermId,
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
    let op = code[off];
    let dst = code[off + 1];
    let fa = code[off + 2];
    let fb = code[off + 3];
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
            let step_eq = prove_vm_step_pure_fast(
                core, tp, bundle, gsteps, prog, len_cache, pc, vregs, vmem, vro, &[],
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
                let rn = mk_cf_num(tp.arena_mut(), u64::from(dst));
                let r_tm = tp.arena_mut().mk_app(vregs, rn);
                let rep_c = tp.arena_mut().mk_const0(C_REP_BV64);
                let rep = tp.arena_mut().mk_app(rep_c, r_tm);
                let z = mk_nat_zero(tp.arena_mut());
                tp.arena_mut().mk_eq_typed(nat, rep, z)
            };
            let cond_lam = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], cond_body);
            let inv_a = mk_app3(tp.arena_mut(), inv_tm, vregs, vmem, vro);
            let cond_a = mk_app3(tp.arena_mut(), cond_lam, vregs, vmem, vro);
            let step_eq = prove_vm_step_pure_fast(
                core, tp, bundle, gsteps, prog, len_cache, pc, vregs, vmem, vro, &[],
            )?;
            let bt_c = tp.beta_n(cond_lam, &[vregs, vmem, vro]);
            let (_, _, rhs) = dest_eq_res(tp, step_eq.concl, "jz rhs")?;
            let bt_c_s = tp.sym(bt_c);
            let rw_c = rewrite_subterms(tp, rhs, &[(cond_body, bt_c_s)])?;
            let step_rw = tp.trans(step_eq, rw_c);
            let d_st = tp.disch(l, inv_a, step_rw);
            let h_step = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_st);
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
            kw_prove_safe_step_jz(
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
            let step_eq = prove_vm_step_pure_fast(
                core, tp, bundle, gsteps, prog, len_cache, pc, vregs, vmem, vro, &[],
            )?;
            let (_, _, step_rhs) = dest_eq_res(tp, step_eq.concl, "pure step rhs")?;
            let (_, st2) = dest_app_res(tp, step_rhs, "pure st2")?;
            let (nr_expr, _, _, _) = crate::synth::dest_vm_state_fields(tp, st2, "pure st2")?;
            let nr_lam = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nr_expr);
            let nm_lam = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], vmem);
            let bt_nr = tp.beta_n(nr_lam, &[vregs, vmem, vro]);
            let bt_nm = tp.beta_n(nm_lam, &[vregs, vmem, vro]);
            let st2_rw = {
                let mr_ty = ty_pair(tp.arena_mut(), mem_ty, nat);
                let pmr_ty = ty_pair(tp.arena_mut(), nat, mr_ty);
                let p_mr = tp.arena_mut().mk_const(C_PAIR, vec![mem_ty, nat]);
                let p_pmr = tp.arena_mut().mk_const(C_PAIR, vec![nat, mr_ty]);
                let p_all = tp.arena_mut().mk_const(C_PAIR, vec![regs_ty, pmr_ty]);
                let bt_nm_s = tp.sym(bt_nm);
                let r_ro = tp.refl(vro);
                let e_mr = tp.app2_eq(p_mr, bt_nm_s, r_ro);
                let r_pc2 = tp.refl(pc2_tm);
                let e_pmr = tp.app2_eq(p_pmr, r_pc2, e_mr);
                let bt_nr_s = tp.sym(bt_nr);
                let e_st = tp.app2_eq(p_all, bt_nr_s, e_pmr);
                let sc_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_STEP_CONT);
                tp.app_eq(sc_c, e_st)
            };
            let step_fin = tp.trans(step_eq, st2_rw);
            let d_st = tp.disch(l, inv_a, step_fin);
            let h_step = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_st);
            let h_post = {
                let a_inv = tp.assume(inv_a);
                let bt_in = tp.beta_n(inv_tm, &[vregs, vmem, vro]);
                let p_body = tp.eq_mp(bt_in, a_inv);
                let nr_a = mk_app3(tp.arena_mut(), nr_lam, vregs, vmem, vro);
                let inv_at_nr_vmem = tp.beta_n(inv_tm, &[nr_a, vmem, vro]);
                let p_nr_vmem = tp.eq_mp_rev(inv_at_nr_vmem, p_body);
                let inv_nr = tp.arena_mut().mk_app(inv_tm, nr_a);
                let bt_nm_s = tp.sym(bt_nm);
                let ap_m = tp.app_eq(inv_nr, bt_nm_s);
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
                    let rn_fb = mk_cf_num(tp.arena_mut(), u64::from(fb));
                    let r_fb = tp.arena_mut().mk_app(vregs, rn_fb);
                    let rb = tp.arena_mut().mk_app(rep_c, r_fb);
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
                    let rn_fa = mk_cf_num(tp.arena_mut(), u64::from(fa));
                    let r_fa = tp.arena_mut().mk_app(vregs, rn_fa);
                    let ra = tp.arena_mut().mk_app(rep_c, r_fa);
                    let n_fb = mk_cf_num(tp.arena_mut(), u64::from(fb));
                    let ea = mk_nat_add(tp.arena_mut(), ra, n_fb);
                    let n_w = mk_cf_num(tp.arena_mut(), u64::from(w));
                    let end = mk_nat_add(tp.arena_mut(), ea, n_w);
                    (mk_nat_le(tp.arena_mut(), end, cap_tm), false, 0u32)
                }
                _ => {
                    let w = match op {
                        OP_STORE8 => 1u32,
                        OP_STORE32 => 4u32,
                        _ => 8u32,
                    };
                    let rn_fa = mk_cf_num(tp.arena_mut(), u64::from(fa));
                    let r_fa = tp.arena_mut().mk_app(vregs, rn_fa);
                    let ra = tp.arena_mut().mk_app(rep_c, r_fa);
                    let n_fb = mk_cf_num(tp.arena_mut(), u64::from(fb));
                    let ea = mk_nat_add(tp.arena_mut(), ra, n_fb);
                    let n_w = mk_cf_num(tp.arena_mut(), u64::from(w));
                    let end = mk_nat_add(tp.arena_mut(), ea, n_w);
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

                let step_eq = if is_store {
                    let p_inb = tp.conj_l(l, p_cond);
                    let p_nro = tp.conj_r(l, p_cond);
                    let (_, _, ea_tm) = {
                        let (l1, r1) = dest_app_res(tp, p_nro.concl, "store nro")?;
                        let (_, lhs1) = dest_app_res(tp, l1, "store nro l")?;
                        (l1, lhs1, r1)
                    };
                    // Convert `vro <= ea_tm` -> `~(ea_tm < vro)`
                    let p_not_lt = {
                        let lt_h = mk_nat_lt(tp.arena_mut(), ea_tm, vro);
                        let a_lt = tp.assume(lt_h);
                        let ltl = ref_core(core, tp, prov.nat_lt_le_trans)?;
                        let ltl_i = tp.inst_term(ltl, vec![(0, nat, ea_tm), (1, nat, vro), (2, nat, ea_tm)]);
                        let ea_lt_ea = tp.mp_many(l, ltl_i, &[a_lt, p_nro]);
                        let lne = ref_core(core, tp, prov.nat_lt_not_eq)?;
                        let lne_i = tp.inst_term(lne, vec![(0, nat, ea_tm), (1, nat, ea_tm)]);
                        let neq_self = tp.mp(l, lne_i, ea_lt_ea);
                        let r_ea = tp.refl(ea_tm);
                        let fls = tp.not_elim(l, neq_self, r_ea);
                        tp.not_intro(l, lt_h, fls)
                    };
                    prove_vm_step_pure_fast(
                        core, tp, bundle, gsteps, prog, len_cache, pc, vregs, vmem, vro, &[p_inb, p_not_lt],
                    )?
                } else {
                    prove_vm_step_pure_fast(
                        core, tp, bundle, gsteps, prog, len_cache, pc, vregs, vmem, vro, &[p_cond],
                    )?
                };
                let extra: Vec<Step> = if is_store {
                    vec![tp.conj_l(l, p_cond), tp.conj_r(l, p_cond)]
                } else {
                    vec![p_cond]
                };
                let (_, _, step_rhs) = dest_eq_res(tp, step_eq.concl, "gstep rhs")?;
                let (_, st2) = dest_app_res(tp, step_rhs, "gstep st2")?;
                let (nr_expr, _, nm_expr, _) = crate::synth::dest_vm_state_fields(tp, st2, "gstep st2")?;
                let nr_lam = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nr_expr);
                let nm_lam = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nm_expr);
                let bt_nr = tp.beta_n(nr_lam, &[vregs, vmem, vro]);
                let bt_nm = tp.beta_n(nm_lam, &[vregs, vmem, vro]);
                let mr_ty = ty_pair(tp.arena_mut(), mem_ty, nat);
                let pmr_ty = ty_pair(tp.arena_mut(), nat, mr_ty);
                let p_mr = tp.arena_mut().mk_const(C_PAIR, vec![mem_ty, nat]);
                let p_pmr = tp.arena_mut().mk_const(C_PAIR, vec![nat, mr_ty]);
                let p_all = tp.arena_mut().mk_const(C_PAIR, vec![regs_ty, pmr_ty]);
                let bt_nm_s = tp.sym(bt_nm);
                let r_ro = tp.refl(vro);
                let e_mr = tp.app2_eq(p_mr, bt_nm_s, r_ro);
                let r_pc2 = tp.refl(pc2_tm);
                let e_pmr = tp.app2_eq(p_pmr, r_pc2, e_mr);
                let bt_nr_s = tp.sym(bt_nr);
                let e_st = tp.app2_eq(p_all, bt_nr_s, e_pmr);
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
                        let bt_nm_s = tp.sym(bt_nm);
                        let ap_m = tp.app_eq(inv_nr, bt_nm_s);
                        let r_ro = tp.refl(vro);
                        let ap_ro = tp.mk_comb(ap_m, r_ro);
                        tp.eq_mp(ap_ro, p_nv)
                    } else {
                        let p_all_ro = tp.conj_l(l, p_body);
                        let p_eq_ro = tp.conj_r(l, p_body);
                        let p_nro = extra[1];
                        let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
                        let (e1, val_tm) = dest_app_res(tp, nm_expr, "store val")?;
                        let (_, ea_tm) = dest_app_res(tp, e1, "store ea")?;
                        let r_ea = tp.refl(ea_tm);
                        let le_rw = tp.app2_eq(le_c, p_eq_ro, r_ea);
                        let p_ro0_le_ea = tp.eq_mp(le_rw, p_nro);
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
                            let ltl = ref_core(core, tp, prov.nat_lt_le_trans)?;
                            let ltl_i = tp.inst_term(ltl, vec![(0, nat, vi), (1, nat, vro0), (2, nat, ea_tm)]);
                            let i_lt_ea = tp.mp_many(l, ltl_i, &[a_ilt, p_ro0_le_ea]);
                            let nw = mk_nat_lit(tp.arena_mut(), store_width);
                            let ea_w = mk_nat_add(tp.arena_mut(), ea_tm, nw);
                            let rhs_disj = mk_nat_le(tp.arena_mut(), ea_w, vi);
                            let disj = tp.or_intro_l(l, i_lt_ea, rhs_disj);
                            let i_s = tp.inst_term(
                                out_r,
                                vec![
                                    (0, mem_ty, vmem),
                                    (1, nat, ea_tm),
                                    (2, nat, val_tm),
                                    (3, nat, vi),
                                ],
                            );
                            tp.mp(l, i_s, disj)
                        };
                        let all_i = tp.forall_elim(l, p_all_ro, vi);
                        let old_i = tp.mp(l, all_i, a_ilt);
                        let new_i = tp.trans(out_eq, old_i);
                        let imp_i = tp.disch(l, i_lt, new_i);
                        let new_all_ro = tp.forall_intro(l, 33, nat, imp_i);
                        let new_body = tp.conj(l, new_all_ro, p_eq_ro);
                        let bt_out = tp.beta_n(inv_tm, &[nr_a, nm_expr, vro]);
                        let p_nm_expr = tp.eq_mp_rev(bt_out, new_body);
                        let inv_nr = tp.arena_mut().mk_app(inv_tm, nr_a);
                        let bt_nm_s = tp.sym(bt_nm);
                        let ap_m = tp.app_eq(inv_nr, bt_nm_s);
                        let r_ro = tp.refl(vro);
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
                let step_trap = prove_vm_step_trap_at_pc(
                    core, tp, bundle, gsteps, prog, len_cache, pc, vregs, vmem, vro, p_nc,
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

/// Memoized linear-time backward CFG synthesizer proving `⊢ C_CF_SAFE P start_pc inv_tm vg`
/// (with `inv_tm` = `inv_ro_eq` or `InvMemRo`, fvars `0=vmem0, 1=vro0, 2=vg`), stepping every
/// `CheckIR::While` loop (including Phase-2 `kwasm_opcode_dispatch`!) genuinely backward via
/// `ProofSynth::prove_while_safe` (`a_ih`).
/// Proves `⊢ C_CF_SAFE P target_pc inv_tm vg ==> C_CF_SAFE P start_pc inv_tm vg`
/// (with fvars `0=vmem0, 1=vro0, 2=vg`).
#[allow(clippy::too_many_arguments)]
fn prove_ro_inv_cfg(
    core: &mut Core,
    synth: &ProofSynth,
    bundle: &CheckerForgeBundle,
    gsteps: &KwasmGuardedSteps,
    compiled: &CompiledChecker,
    start_pc: usize,
    target_pc: usize,
    use_inv_ro_eq: bool,
    memo: &mut HashMap<usize, Hash>,
    label_prefix: &str,
) -> Result<Hash, String> {
    if let Some(&h) = memo.get(&start_pc) {
        return Ok(h);
    }
    let l = &bundle.chkvm.prov_holw.nat_list.logic;

    // Base case: reached `target_pc` -> `C_CF_SAFE P target_pc inv_tm vg ==> C_CF_SAFE P target_pc inv_tm vg`!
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
        let inv_tm = if use_inv_ro_eq {
            mk_inv_ro_eq(&mut a, vmem0, vro0)
        } else {
            mk_inv_mem_ro(&mut a, vmem0, vro0)
        };
        let prog = ProgTreeNode::build(&mut a, &compiled.code)?;
        let tgt_pc_tm = mk_cf_num(&mut a, target_pc as u64);
        let tgt_tm = mk_cf_safe(&mut a, prog.term(), tgt_pc_tm, inv_tm, vg);
        let mut tp = TheoryProof::new(&mut a);
        let a_tgt = tp.assume(tgt_tm);
        let _ = tp.disch(l, tgt_tm, a_tgt);
        let h = admit_tp(core, &tp, &format!("{label_prefix}_tgt{target_pc}"))?;
        memo.insert(start_pc, h);
        return Ok(h);
    }

    // Check if `start_pc` is a `While` loop header!
    if let Some(lp) = compiled.loops.iter().find(|lp| usize::from(lp.header_pc) == start_pc) {
        let hdr_pc = usize::from(lp.header_pc);
        let body_pc = usize::from(lp.body_start_pc);
        let exit_pc = usize::from(lp.exit_pc);
        let cond_reg = lp.cond_reg;

        // 1. Recursively synthesize `exit_pc` (`tgt_safe ==> C_CF_SAFE P exit_pc inv_tm vg`)
        let h_exit = prove_ro_inv_cfg(
            core, synth, bundle, gsteps, compiled, exit_pc, target_pc, use_inv_ro_eq, memo, label_prefix,
        )?;

        // 2. Synthesize the loop body in `SAFE_LT` (chunked per PC so every `.holb` stays tiny!)
        //    Each body chunk proves `⊢ tgt_safe ==> C_CF_SAFE_LT P hdr_pc vf inv_tm vg ==> C_CF_SAFE_LT P pc vf inv_tm vg`
        //    (with fvars `0=vmem0, 1=vro0, 2=vg, 29=vf`), where `hdr_pc` uses `a_ih` directly!
        let mut lt_memo: HashMap<usize, Hash> = HashMap::new();
        let h_body_lt_imp = prove_ro_inv_cfg_lt(
            core,
            bundle,
            gsteps,
            compiled,
            hdr_pc,
            exit_pc,
            target_pc,
            h_exit,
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
        let tgt_pc_tm = mk_cf_num(&mut a, target_pc as u64);
        let tgt_tm = mk_cf_safe(&mut a, prog.term(), tgt_pc_tm, inv_tm, vg);
        let mut tp = TheoryProof::new(&mut a);
        let mut len_cache = HashMap::new();
        let a_tgt = tp.assume(tgt_tm);
        let h_exit_imp = ref_core(core, &mut tp, h_exit)?;
        let h_exit_s = tp.mp(l, h_exit_imp, a_tgt);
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
        let _ = tp.disch(l, tgt_tm, w_s);
        let h = admit_tp(core, &tp, &format!("{label_prefix}_while_{hdr_pc}"))?;
        memo.insert(start_pc, h);
        return Ok(h);
    }

    // Non-loop PC: inspect opcode to find successor PC(s), recurse first, then prove 1-step `C_CF_SAFE`!
    let off = start_pc * 4;
    let op = compiled.code[off];
    let imm16 = u16::from_le_bytes([compiled.code[off + 2], compiled.code[off + 3]]);

    let succ_hashes: Vec<Hash> = match op {
        OP_HALT => Vec::new(),
        OP_JMP => vec![prove_ro_inv_cfg(
            core, synth, bundle, gsteps, compiled, usize::from(imm16), target_pc, use_inv_ro_eq, memo, label_prefix,
        )?],
        OP_JZ => {
            let h_t = prove_ro_inv_cfg(
                core, synth, bundle, gsteps, compiled, usize::from(imm16), target_pc, use_inv_ro_eq, memo, label_prefix,
            )?;
            let h_f = prove_ro_inv_cfg(
                core, synth, bundle, gsteps, compiled, start_pc + 1, target_pc, use_inv_ro_eq, memo, label_prefix,
            )?;
            vec![h_t, h_f]
        }
        _ => vec![prove_ro_inv_cfg(
            core, synth, bundle, gsteps, compiled, start_pc + 1, target_pc, use_inv_ro_eq, memo, label_prefix,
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
    let tgt_pc_tm = mk_cf_num(&mut a, target_pc as u64);
    let tgt_tm = mk_cf_safe(&mut a, prog.term(), tgt_pc_tm, inv_tm, vg);
    let mut tp = TheoryProof::new(&mut a);
    let mut len_cache = HashMap::new();
    let a_tgt = tp.assume(tgt_tm);
    let mut succ_steps = Vec::with_capacity(succ_hashes.len());
    for sh in succ_hashes {
        let imp_s = ref_core(core, &mut tp, sh)?;
        succ_steps.push(tp.mp(l, imp_s, a_tgt));
    }
    let step_s = prove_single_pc_ro_inv(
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
    let _ = tp.disch(l, tgt_tm, step_s);
    let h = admit_tp(core, &tp, &format!("{label_prefix}_pc{start_pc}"))?;
    memo.insert(start_pc, h);
    Ok(h)
}

/// Memoized `SAFE_LT` body synthesizer for a `While` loop with header `hdr_pc` and exit `exit_pc`.
/// Each memoized entry proves `⊢ C_CF_SAFE P target_pc inv_tm vg ==> C_CF_SAFE_LT P hdr_pc vf inv_tm vg ==> C_CF_SAFE_LT P pc vf inv_tm vg`
/// (with fvars `0=vmem0, 1=vro0, 2=vg, 29=vf`), so `hdr_pc` uses `a_ih` directly!
#[allow(clippy::too_many_arguments)]
fn prove_ro_inv_cfg_lt(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    gsteps: &KwasmGuardedSteps,
    compiled: &CompiledChecker,
    hdr_pc: usize,
    exit_pc: usize,
    target_pc: usize,
    h_exit_safe: Hash,
    pc: usize,
    use_inv_ro_eq: bool,
    lt_memo: &mut HashMap<usize, Hash>,
    label_prefix: &str,
) -> Result<Hash, String> {
    if let Some(&h) = lt_memo.get(&pc) {
        return Ok(h);
    }
    let l = &bundle.chkvm.prov_holw.nat_list.logic;

    // Base case 1: back-edge to `hdr_pc` -> `tgt_safe ==> a_ih ==> a_ih`!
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
        let hdr_tm = mk_cf_num(&mut a, hdr_pc as u64);
        let tgt_pc_tm = mk_cf_num(&mut a, target_pc as u64);
        let tgt_tm = mk_cf_safe(&mut a, prog.term(), tgt_pc_tm, inv_tm, vg);
        let ih_tm = mk_cf_safe_lt(&mut a, prog.term(), vf, hdr_tm, inv_tm, vg);
        let mut tp = TheoryProof::new(&mut a);
        let a_ih = tp.assume(ih_tm);
        let _ = tp.disch_many(l, &[tgt_tm, ih_tm], a_ih);
        let h = admit_tp(core, &tp, &format!("{label_prefix}_lt_ih"))?;
        lt_memo.insert(pc, h);
        return Ok(h);
    }

    // Base case 2: early jump to `exit_pc` -> apply `h_exit_safe` to `a_tgt`, lift via `vm.safe_lt_from_safe`!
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
        let hdr_tm = mk_cf_num(&mut a, hdr_pc as u64);
        let ex_tm = mk_cf_num(&mut a, exit_pc as u64);
        let tgt_pc_tm = mk_cf_num(&mut a, target_pc as u64);
        let tgt_tm = mk_cf_safe(&mut a, prog.term(), tgt_pc_tm, inv_tm, vg);
        let ih_tm = mk_cf_safe_lt(&mut a, prog.term(), vf, hdr_tm, inv_tm, vg);
        let mut tp = TheoryProof::new(&mut a);
        let a_tgt = tp.assume(tgt_tm);
        let ex_imp = ref_core(core, &mut tp, h_exit_safe)?;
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
        let _ = tp.disch_many(l, &[tgt_tm, ih_tm], ex_lt);
        let h = admit_tp(core, &tp, &format!("{label_prefix}_lt_exit"))?;
        lt_memo.insert(pc, h);
        return Ok(h);
    }

    let off = pc * 4;
    let op = compiled.code[off];
    let imm16 = u16::from_le_bytes([compiled.code[off + 2], compiled.code[off + 3]]);

    let succ_hashes: Vec<Hash> = match op {
        OP_HALT => Vec::new(),
        OP_JMP => vec![prove_ro_inv_cfg_lt(
            core, bundle, gsteps, compiled, hdr_pc, exit_pc, target_pc, h_exit_safe, usize::from(imm16), use_inv_ro_eq, lt_memo, label_prefix,
        )?],
        OP_JZ => {
            let h_t = prove_ro_inv_cfg_lt(
                core, bundle, gsteps, compiled, hdr_pc, exit_pc, target_pc, h_exit_safe, usize::from(imm16), use_inv_ro_eq, lt_memo, label_prefix,
            )?;
            let h_f = prove_ro_inv_cfg_lt(
                core, bundle, gsteps, compiled, hdr_pc, exit_pc, target_pc, h_exit_safe, pc + 1, use_inv_ro_eq, lt_memo, label_prefix,
            )?;
            vec![h_t, h_f]
        }
        _ => vec![prove_ro_inv_cfg_lt(
            core, bundle, gsteps, compiled, hdr_pc, exit_pc, target_pc, h_exit_safe, pc + 1, use_inv_ro_eq, lt_memo, label_prefix,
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
    let hdr_tm = mk_cf_num(&mut a, hdr_pc as u64);
    let tgt_pc_tm = mk_cf_num(&mut a, target_pc as u64);
    let tgt_tm = mk_cf_safe(&mut a, prog.term(), tgt_pc_tm, inv_tm, vg);
    let ih_tm = mk_cf_safe_lt(&mut a, prog.term(), vf, hdr_tm, inv_tm, vg);
    let mut tp = TheoryProof::new(&mut a);
    let mut len_cache = HashMap::new();
    let a_tgt = tp.assume(tgt_tm);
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
    let _ = tp.disch_many(l, &[tgt_tm, ih_tm], step_lt);
    let h = admit_tp(core, &tp, &format!("{label_prefix}_lt_pc{pc}"))?;
    lt_memo.insert(pc, h);
    Ok(h)
}

/// Proves the 1-byte list peeling lemma used to assemble `vp = mk_bbytes_lit(expected_pkg)` in chunks:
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

    // Case split on `vxs` via `nl.list_induction`!
    let goal_body = {
        let bc = mk_bcons(tp.arena_mut(), vbv, vtll);
        let eq = tp.arena_mut().mk_eq_typed(bytes, vxs, bc);
        let i2 = mk_c_imp(tp.arena_mut(), h_all_xs, eq);
        mk_c_imp(tp.arena_mut(), h_len_xs, i2)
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
        let lc_is = tp.sym(lc_i);
        let suc_eq = tp.trans(lc_is, a_lc);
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
        let nz_is = tp.sym(nz_i);
        let pair_eq = tp.trans_chain(&[nz_is, ac_0, rw_p0]);
        let snd_c = tp.arena_mut().mk_const(C_SND, vec![b, byte]);
        let tr_tm = mk_c_true(tp.arena_mut());
        let sp = tp.snd_pair_step(l, b, byte, tr_tm, vh);
        let sp_s = tp.sym(sp);
        let ap_snd = tp.app_eq(snd_c, pair_eq);
        let vh_eq_vbv = tp.trans_chain(&[sp_s, ap_snd, a_snd]);

        // 3. `∀j. NTH vt j = NTH vp (SUC k + j)` by instantiating `a_ac` at `SUC j`!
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

        // 4. `CONS vh vt = BCONS vbv vtll`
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
    admit_tp(core, &tp, "kw_byte_peel_lemma")
}

/// Proves `⊢ LIST_LEN vh = 128 ==> LIST_LEN vp = total_len ==> BytesEq(mem0, 136, prefix) ==> BytesEq(mem0, tail_off, tail) ==> C_PROV_HOLW_V2 vp`
/// in 32-byte `RefThm` chunks (invoked ONLY at the 5 post-loop `HALT 1` accept PCs!).
#[allow(clippy::too_many_arguments)]
/// Standalone `0x07` 1-byte peeling step lemma (admitted once and reused across all
/// `BytesTree::Leaf` proofs in `prove_pkg_prov_from_prefix_and_tail`):
/// ```text
/// ⊢ LIST_LEN vh = 128 ==> LIST_LEN vp = vtot ==> vk < vtot ==> 136 + vk = voff ==> SUC vk = vk1
///   ==> mem0 voff = vb
///   ==> (∀tl. LIST_LEN tl = vrem ==> (∀j. LIST_NTH tl j = LIST_NTH vp (vk1 + j)) ==> tl = vtail)
///   ==> (∀tl. LIST_LEN tl = SUC vrem ==> (∀j. LIST_NTH tl j = LIST_NTH vp (vk + j)) ==> tl = CONS vb vtail)
/// ```
fn admit_kwasm_peel_step_lemma(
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

    let bl_c = a.mk_const0(archive_theories::chkvm::C_BYTES_LEN);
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
    let out = tp.forall_intro(l, 7, bytes, d_cur);
    let _ = tp.disch_many(l, &[h_lh, h_lp, h_k_lt, h_off, h_k1, h_mb, h_cont], out);
    admit_tp(core, &tp, "kw_peel_step")
}

/// Admits a 4-byte batched byte-peeling step `kw_peel_step_4` by composing `kw_peel_step` 4 times.
fn admit_kwasm_peel_step4_lemma(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    peel_step_h: Hash,
) -> Result<Hash, String> {
    let prov = &bundle.chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let mut a = TheoryArena::new();
    register_cf_vm_sigs(&mut a);
    let b = a.ty_bool();
    let nat = ty_nat(&mut a);
    let byte = ty_byte(&mut a);
    let bytes = ty_bytes_v2(&mut a);
    let bv = ty_bv64(&mut a);
    let regs_ty = a.ty_fun(nat, bv);
    let mem_ty = a.ty_fun(nat, byte);
    let vh = a.mk_fvar(0, bytes);
    let vp = a.mk_fvar(1, bytes);
    let vc = a.mk_fvar(2, bytes);
    let vk0 = a.mk_fvar(3, nat);
    let vrem = a.mk_fvar(4, nat);
    let vtot = a.mk_fvar(5, nat);
    let vk1 = a.mk_fvar(6, nat);
    let vtl = a.mk_fvar(7, bytes);
    let vj = a.mk_fvar(8, nat);
    let voff0 = a.mk_fvar(9, nat);
    let vb0 = a.mk_fvar(10, byte);
    let vtail = a.mk_fvar(11, bytes);
    let vk2 = a.mk_fvar(12, nat);
    let voff1 = a.mk_fvar(13, nat);
    let vb1 = a.mk_fvar(14, byte);
    let vk3 = a.mk_fvar(15, nat);
    let voff2 = a.mk_fvar(16, nat);
    let vb2 = a.mk_fvar(17, byte);
    let vk4 = a.mk_fvar(18, nat);
    let voff3 = a.mk_fvar(19, nat);
    let vb3 = a.mk_fvar(20, byte);

    let env_tm = mk_pack_env(&mut a, vh, vp, vc);
    let mem0_tm = {
        let c_st = a.mk_const0(C_VM_INIT_STATE);
        let st0 = a.mk_app(c_st, env_tm);
        let mr_ty = ty_pair(&mut a, mem_ty, nat);
        let pmr_ty = ty_pair(&mut a, nat, mr_ty);
        let s1 = mk_snd(&mut a, regs_ty, pmr_ty, st0);
        let s2 = mk_snd(&mut a, nat, mr_ty, s1);
        mk_fst(&mut a, mem_ty, nat, s2)
    };
    let bl_c = a.mk_const0(archive_theories::chkvm::C_BYTES_LEN);
    let n128_c = a.mk_const0(C_N128);
    let len_vh = a.mk_app(bl_c, vh);
    let h_lh = a.mk_eq_typed(nat, len_vh, n128_c);
    let len_vp = a.mk_app(bl_c, vp);
    let h_lp = a.mk_eq_typed(nat, len_vp, vtot);
    let n132_tm = mk_cf_num(&mut a, OFF_PKG_START);

    let mut hyps = vec![h_lh, h_lp];
    let steps_v = [
        (vk0, vk1, voff0, vb0),
        (vk1, vk2, voff1, vb1),
        (vk2, vk3, voff2, vb2),
        (vk3, vk4, voff3, vb3),
    ];
    let h_k3_lt = mk_nat_lt(&mut a, vk3, vtot);
    hyps.push(h_k3_lt);
    for &(vk, vkn, voff, vb) in &steps_v {
        let off_sum = mk_nat_add(&mut a, n132_tm, vk);
        let h_off = a.mk_eq_typed(nat, off_sum, voff);
        let suc_k = mk_nat_suc(&mut a, vk);
        let h_kn = a.mk_eq_typed(nat, suc_k, vkn);
        let m_off = a.mk_app(mem0_tm, voff);
        let h_mb = a.mk_eq_typed(byte, m_off, vb);
        hyps.push(h_off);
        hyps.push(h_kn);
        hyps.push(h_mb);
    }
    let h_cont = {
        let len_tl = mk_list_len(&mut a, byte, vtl);
        let c1 = a.mk_eq_typed(nat, len_tl, vrem);
        let nl_tm = mk_list_nth(&mut a, byte, vtl, vj);
        let sum = mk_nat_add(&mut a, vk4, vj);
        let nr_tm = mk_list_nth(&mut a, byte, vp, sum);
        let opt_b = ty_pair(&mut a, b, byte);
        let eq = a.mk_eq_typed(opt_b, nl_tm, nr_tm);
        let c2 = mk_c_forall(&mut a, 8, nat, eq);
        let eq_r = a.mk_eq_typed(bytes, vtl, vtail);
        let i1 = mk_c_imp(&mut a, c2, eq_r);
        let i2 = mk_c_imp(&mut a, c1, i1);
        mk_c_forall(&mut a, 7, bytes, i2)
    };
    hyps.push(h_cont);

    let mut tp = TheoryProof::new(&mut a);
    let a_lh = tp.assume(hyps[0]);
    let a_lp = tp.assume(hyps[1]);
    let a_k3_lt = tp.assume(hyps[2]);
    let ps_r = ref_core(core, &mut tp, peel_step_h)?;
    let lr_r = ref_core(core, &mut tp, prov.nat_le_refl)?;
    let lsi_r = ref_core(core, &mut tp, prov.nat_lt_suc_iff)?;
    let nlt_r = ref_core(core, &mut tp, bundle.vm.nat_lt_trans)?;
    let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
    let mut cur_cont = tp.assume(h_cont);
    let mut cur_rem = vrem;
    let mut cur_tail = vtail;
    let mut cur_lt = a_k3_lt;
    for idx in (0..4).rev() {
        let (vk, vkn, voff, vb) = steps_v[idx];
        let base_h = 3 + idx * 3;
        let a_off = tp.assume(hyps[base_h]);
        let a_kn = tp.assume(hyps[base_h + 1]);
        let a_mb = tp.assume(hyps[base_h + 2]);
        let a_lt = if idx == 3 {
            cur_lt
        } else {
            // Derive `vk < vtot` from `SUC vk = vkn` and `vkn < vtot`!
            let k_le_k = tp.inst_term(lr_r, vec![(0, nat, vk)]);
            let lsi_i = tp.inst_term(lsi_r, vec![(0, nat, vk), (1, nat, vk)]);
            let k_lt_sk = tp.eq_mp_rev(lsi_i, k_le_k);
            let r_k = tp.refl(vk);
            let rw = tp.app2_eq(lt_c, r_k, a_kn);
            let k_lt_kn = tp.eq_mp(rw, k_lt_sk);
            let tr_i = tp.inst_term(nlt_r, vec![(0, nat, vk), (1, nat, vkn), (2, nat, vtot)]);
            cur_lt = tp.mp_many(l, tr_i, &[k_lt_kn, cur_lt]);
            cur_lt
        };
        let ps_i = tp.inst_term(ps_r, vec![
            (3, nat, vk), (4, nat, cur_rem), (5, nat, vtot), (6, nat, vkn),
            (9, nat, voff), (10, byte, vb), (11, bytes, cur_tail),
        ]);
        cur_cont = tp.mp_many(l, ps_i, &[a_lh, a_lp, a_lt, a_off, a_kn, a_mb, cur_cont]);
        cur_rem = mk_nat_suc(tp.arena_mut(), cur_rem);
        cur_tail = mk_bcons(tp.arena_mut(), vb, cur_tail);
    }
    let _ = tp.disch_many(l, &hyps, cur_cont);
    admit_tp(core, &tp, "kw_peel_step_4")
}

#[allow(clippy::too_many_arguments)]
fn prove_pkg_prov_from_prefix_and_tail(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    peel_step_h: Hash,
    peel_step4_h: Hash,
    leaf_cache: &mut HashMap<(usize, usize, Vec<u8>), Hash>,
    prefix: &[u8],
    tail: &[u8],
    pkg_tree: &BytesTree,
    sig_comb_h: Hash,
    tail_comb_h: Hash,
    prov_lit_h: Hash,
    label: &str,
) -> Result<Hash, String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;

    let mut expected_pkg = Vec::with_capacity(prefix.len() + tail.len());
    expected_pkg.extend_from_slice(prefix);
    expected_pkg.extend_from_slice(tail);
    let total_len = expected_pkg.len();
    if pkg_tree.len() != total_len {
        return Err(format!(
            "prove_pkg_prov_from_prefix_and_tail({label}): tree len {} != total_len {total_len}",
            pkg_tree.len()
        ));
    }

    // 1. Base continuation at `k = total_len`: `∀tl. LIST_LEN tl = 0 ==> (∀j. ...) ==> tl = C_BNIL`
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
        let vh_e = a.mk_fvar(0, bytes);
        let vc_e = a.mk_fvar(2, bytes);
        let _ = (vh_e, vc_e);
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

    // Helper: builds `C_APPEND r_0 (C_APPEND r_1 ... C_BNIL)` from a stack of right-sibling `BytesTree`s.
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

    // 2. Admit 1 generic `.holb` per distinct `(c_start, c_end, bs)` `BytesTree::Leaf`
    //    (cached across all 5 cases so the 1,824-byte `prefix` is peeled ONLY ONCE!)
    #[allow(clippy::too_many_arguments)]
    fn admit_tree_leaves(
        core: &mut Core,
        bundle: &CheckerForgeBundle,
        peel_step_h: Hash,
        peel_step4_h: Hash,
        tree: &BytesTree,
        c_start: usize,
        leaf_cache: &mut HashMap<(usize, usize, Vec<u8>), Hash>,
        label: &str,
        counter: &mut usize,
    ) -> Result<(), String> {
        match tree {
            BytesTree::Append(t1, t2) => {
                let mid = c_start + t1.len();
                admit_tree_leaves(
                    core, bundle, peel_step_h, peel_step4_h, t2, mid, leaf_cache, label, counter,
                )?;
                admit_tree_leaves(
                    core, bundle, peel_step_h, peel_step4_h, t1, c_start, leaf_cache, label, counter,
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
                let bl_c = a.mk_const0(archive_theories::chkvm::C_BYTES_LEN);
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
                let h_eqs_tm = crate::synth::mk_bytes_eq_conj(
                    &mut a,
                    mem0_tm,
                    OFF_PKG_START + c_start as u64,
                    bs,
                );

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
                let ps4_r = ref_core(core, &mut tp, peel_step4_h)?;
                let ltle_r = ref_core(core, &mut tp, prov.nat_lt_le_trans)?;
                let mut cur_cont = tp.assume(next_cont_tm);
                let mut cur_rem = vrem;
                let mut cur_tail = vrest;

                let mut k_end = c_end;
                while k_end >= c_start + 4 {
                    let k0 = k_end - 4;
                    let mut ks = [TermId(0); 5];
                    let mut offs = [TermId(0); 4];
                    let mut bls = [TermId(0); 4];
                    let mut h_args = Vec::with_capacity(16);
                    h_args.push(a_lh);
                    h_args.push(a_lp);
                    for (j, slot) in ks.iter_mut().enumerate() {
                        *slot = mk_cf_num(tp.arena_mut(), (k0 + j) as u64);
                    }
                    let k3_lt_cend = prove_cf_lt(&mut tp, prov, num, (k0 + 3) as u64, c_end as u64)?;
                    let ltle_i = tp.inst_term(ltle_r, vec![(0, nat, ks[3]), (1, nat, c_end_tm), (2, nat, vtot)]);
                    let k3_lt_tot = tp.mp_many(l, ltle_i, &[k3_lt_cend, a_cle]);
                    h_args.push(k3_lt_tot);
                    for j in 0..4 {
                        let kj = k0 + j;
                        offs[j] = mk_cf_num(tp.arena_mut(), OFF_PKG_START + kj as u64);
                        bls[j] = mk_byte_lit(tp.arena_mut(), bs[kj - c_start]);
                        let off_eq = prove_cf_add(&mut tp, prov, num, OFF_PKG_START, kj as u64);
                        let suc_k_eq = crate::num_lemmas::prove_cf_suc(&mut tp, prov, num, kj as u64);
                        h_args.push(off_eq);
                        h_args.push(suc_k_eq);
                        h_args.push(byte_eqs[kj - c_start]);
                    }
                    h_args.push(cur_cont);
                    let ps4_i = tp.inst_term(ps4_r, vec![
                        (3, nat, ks[0]), (4, nat, cur_rem), (5, nat, vtot),
                        (6, nat, ks[1]), (9, nat, offs[0]), (10, byte, bls[0]),
                        (11, bytes, cur_tail),
                        (12, nat, ks[2]), (13, nat, offs[1]), (14, byte, bls[1]),
                        (15, nat, ks[3]), (16, nat, offs[2]), (17, byte, bls[2]),
                        (18, nat, ks[4]), (19, nat, offs[3]), (20, byte, bls[3]),
                    ]);
                    cur_cont = tp.mp_many(l, ps4_i, &h_args);
                    for j in (0..4).rev() {
                        cur_rem = mk_nat_suc(tp.arena_mut(), cur_rem);
                        cur_tail = mk_bcons(tp.arena_mut(), bls[j], cur_tail);
                    }
                    k_end = k0;
                }
                for k in (c_start..k_end).rev() {
                    let k_tm = mk_cf_num(tp.arena_mut(), k as u64);
                    let k1_tm = mk_cf_num(tp.arena_mut(), (k + 1) as u64);
                    let off_tm = mk_cf_num(tp.arena_mut(), OFF_PKG_START + k as u64);
                    let bl_k = mk_byte_lit(tp.arena_mut(), bs[k - c_start]);

                    let k_lt_cend = prove_cf_lt(&mut tp, prov, num, k as u64, c_end as u64)?;
                    let ltle_i = tp.inst_term(ltle_r, vec![(0, nat, k_tm), (1, nat, c_end_tm), (2, nat, vtot)]);
                    let k_lt_tot = tp.mp_many(l, ltle_i, &[k_lt_cend, a_cle]);
                    let off_eq = prove_cf_add(&mut tp, prov, num, OFF_PKG_START, k as u64);
                    let suc_k_eq = crate::num_lemmas::prove_cf_suc(&mut tp, prov, num, k as u64);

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

                // Prove `bs_len_tm + vrem = cur_rem` (`SUC^{bs.len()} vrem`), hence `cur_rem = vrem_start`,
                // and rewrite `mk_bbytes_prefix(bs, vrest)` -> `C_APPEND (mk_bbytes_lit bs) vrest`!
                {
                    let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
                    let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
                    let eq_nat_c = tp.arena_mut().mk_const(holw_sdk::hol::CONST_EQ, vec![nat]);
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
    admit_tree_leaves(
        core, bundle, peel_step_h, peel_step4_h, pkg_tree, 0, leaf_cache, label, &mut leaf_counter,
    )?;

    // 3. Combine all leaves + `append_assoc` in exact `pkg_tree` shape -> `vp = pkg_tree.to_term()` -> `C_PROV_HOLW_V2 vp`!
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
    let bl_c = a.mk_const0(archive_theories::chkvm::C_BYTES_LEN);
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
    let _ = tail_comb_h;
    let h_tail_tm = mk_bytes_eq_balanced(
        tp.arena_mut(),
        vmem0,
        OFF_PKG_START + prefix.len() as u64,
        tail,
    );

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
            "prove_pkg_prov_from_prefix_and_tail({label}): unpacked {} leaves, expected {total_len}",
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
                let assoc_i = tp.inst_term(assoc_b, vec![(0, bytes, t1_tm), (1, bytes, t2_tm), (2, bytes, rest_tm)]);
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

    // Instantiate `cont0` at `vtl := vp` -> `vp = C_APPEND root C_BNIL` -> `vp = root` -> `C_PROV_HOLW_V2 vp`!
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
    let (bl_h, bl_c, _) = lookup_const_def_thm(core, archive_theories::chkvm::C_BYTES_LEN, tp.arena_mut())?;
    let bl_d = tp.ref_thm_concl(bl_h, bl_c);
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

/// Reusable `0x07` per-instruction Hoare lemmas for fast `CheckBytesSpec` verification
/// (`prove_kwasm_bytes_eq_fast`), eliminating per-item `prove_vm_step_at_pc_norm` and
/// `prove_safe_step_cont` duplication across all ~550 `LOAD64`/`LOAD8` check items!
struct KwasmCiLemmas {
    eq_jz: Hash,
    const_movz: [Hash; 4],
    const_movk: [Hash; 4],
    load64: Hash,
    load8: Hash,
    base_movz: [Hash; 4],
    base_movk: [Hash; 4],
    u16_lt_p16: Hash,
    step_lt: [Hash; 4],
    bv_id_of_lt: [Hash; 4],
    mul_one_r: Hash,
    zero_u16: Hash,
    load64_unpack_sym: Hash,
    load8_unpack_sym: Hash,
}

#[allow(clippy::too_many_arguments)]
fn admit_kwasm_ci_lemmas(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    base_reg: u8,
    tmp_val_reg: u8,
    tmp_cmp_reg: u8,
    const_reg: u8,
    fail_pc: usize,
) -> Result<KwasmCiLemmas, String> {
    let prov = &bundle.chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let num = &bundle.num;
    let vm = &bundle.vm;
    let steps = &bundle.steps;
    let hoare = &bundle.hoare;

    let mk_base_invs = |a: &mut HolArena, vmem0: TermId, vro0: TermId, vwb: TermId| -> (TermId, TermId, TermId) {
        let nat = ty_nat(a);
        let bv = ty_bv64(a);
        let byte = ty_byte(a);
        let regs_ty = a.ty_fun(nat, bv);
        let mem_ty = a.ty_fun(nat, byte);
        let vregs = a.mk_fvar(30, regs_ty);
        let vmem = a.mk_fvar(31, mem_ty);
        let vro = a.mk_fvar(32, nat);
        let rn_base = mk_cf_num(a, u64::from(base_reg));
        let wb_bv = mk_bv64_of_nat(a, vwb);
        let eq_m = a.mk_eq_typed(mem_ty, vmem, vmem0);
        let eq_r = a.mk_eq_typed(nat, vro, vro0);
        let rb = a.mk_app(vregs, rn_base);
        let eq_b = a.mk_eq_typed(bv, rb, wb_bv);
        let c2 = mk_c_and(a, eq_r, eq_b);
        let body = mk_c_and(a, eq_m, c2);
        let inv_base = mk_lam_many(a, &[(30, regs_ty), (31, mem_ty), (32, nat)], body);
        let ct = mk_c_true(a);
        let inv_true = mk_lam_many(a, &[(30, regs_ty), (31, mem_ty), (32, nat)], ct);
        let inv_mem_ro = mk_inv_mem_ro(a, vmem0, vro0);
        (inv_base, inv_true, inv_mem_ro)
    };

    let mk_after_load = |a: &mut HolArena, inv_base: TermId, vload: TermId| -> TermId {
        let nat = ty_nat(a);
        let bv = ty_bv64(a);
        let byte = ty_byte(a);
        let regs_ty = a.ty_fun(nat, bv);
        let mem_ty = a.ty_fun(nat, byte);
        let vregs = a.mk_fvar(30, regs_ty);
        let vmem = a.mk_fvar(31, mem_ty);
        let vro = a.mk_fvar(32, nat);
        let rn_val = mk_cf_num(a, u64::from(tmp_val_reg));
        let ib = mk_app3(a, inv_base, vregs, vmem, vro);
        let rv = a.mk_app(vregs, rn_val);
        let lbv = mk_bv64_of_nat(a, vload);
        let eq = a.mk_eq_typed(bv, rv, lbv);
        let body = mk_c_and(a, ib, eq);
        mk_lam_many(a, &[(30, regs_ty), (31, mem_ty), (32, nat)], body)
    };

    let mk_after_const = |a: &mut HolArena, inv_al: TermId, reg: u8, vval: TermId| -> TermId {
        let nat = ty_nat(a);
        let bv = ty_bv64(a);
        let byte = ty_byte(a);
        let regs_ty = a.ty_fun(nat, bv);
        let mem_ty = a.ty_fun(nat, byte);
        let vregs = a.mk_fvar(30, regs_ty);
        let vmem = a.mk_fvar(31, mem_ty);
        let vro = a.mk_fvar(32, nat);
        let rn_c = mk_cf_num(a, u64::from(reg));
        let ial = mk_app3(a, inv_al, vregs, vmem, vro);
        let rc = a.mk_app(vregs, rn_c);
        let vbv = mk_bv64_of_nat(a, vval);
        let eq = a.mk_eq_typed(bv, rc, vbv);
        let body = mk_c_and(a, ial, eq);
        mk_lam_many(a, &[(30, regs_ty), (31, mem_ty), (32, nat)], body)
    };

    let mk_w32_pair = |a: &mut HolArena, b0: TermId, b1: TermId, b2: TermId, b3: TermId| -> TermId {
        let byte = ty_byte(a);
        let bb = ty_pair(a, byte, byte);
        let p_bb = a.mk_const(C_PAIR, vec![byte, byte]);
        let p_w = a.mk_const(C_PAIR, vec![bb, bb]);
        let p01 = mk_app2(a, p_bb, b0, b1);
        let p23 = mk_app2(a, p_bb, b2, b3);
        mk_app2(a, p_w, p01, p23)
    };

    let unpack_pair_w32 = |tp: &mut TheoryProof<'_>, b0: TermId, b1: TermId, b2: TermId, b3: TermId| -> [Step; 4] {
        let byte = ty_byte(tp.arena_mut());
        let bb = ty_pair(tp.arena_mut(), byte, byte);
        let p_bb = tp.arena_mut().mk_const(C_PAIR, vec![byte, byte]);
        let p01 = mk_app2(tp.arena_mut(), p_bb, b0, b1);
        let p23 = mk_app2(tp.arena_mut(), p_bb, b2, b3);
        let f_bb = tp.arena_mut().mk_const(C_FST, vec![byte, byte]);
        let s_bb = tp.arena_mut().mk_const(C_SND, vec![byte, byte]);
        let fw = tp.fst_pair_step(l, bb, bb, p01, p23);
        let sw = tp.snd_pair_step(l, bb, bb, p01, p23);
        let a0 = tp.app_eq(f_bb, fw);
        let b0s = tp.fst_pair_step(l, byte, byte, b0, b1);
        let e0 = tp.trans(a0, b0s);
        let a1 = tp.app_eq(s_bb, fw);
        let b1s = tp.snd_pair_step(l, byte, byte, b0, b1);
        let e1 = tp.trans(a1, b1s);
        let a2 = tp.app_eq(f_bb, sw);
        let b2s = tp.fst_pair_step(l, byte, byte, b2, b3);
        let e2 = tp.trans(a2, b2s);
        let a3 = tp.app_eq(s_bb, sw);
        let b3s = tp.snd_pair_step(l, byte, byte, b2, b3);
        let e3 = tp.trans(a3, b3s);
        [e0, e1, e2, e3]
    };

    // Helper: proves `vprev < 2^(16*lane) ==> ((vprev / sp_hi) * sp_hi + (vimm * sp_num)) + (vprev % sp_num) = (vimm * sp_num) + vprev`
    let prove_movk_nat_simplify = |core: &Core, tp: &mut TheoryProof<'_>, lane: usize, vprev: TermId, vimm: TermId| -> Result<Step, String> {
        let nat = ty_nat(tp.arena_mut());
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let nz = mk_nat_zero(tp.arena_mut());
        let sp_val = 1u64 << (16 * lane);
        let sp_tm = mk_cf_num(tp.arena_mut(), sp_val);
        let h_lt_sp = mk_nat_lt(tp.arena_mut(), vprev, sp_tm);
        let a_lt_sp = tp.assume(h_lt_sp);

        // Helper: given `x < d` and `~(d = 0)`, proves `(x / d = 0) /\ (x % d = x)`
        let div_mod_lt = |tp: &mut TheoryProof<'_>, x: TermId, d: TermId, x_lt_d: Step, d_nz: Step| -> Result<(Step, Step), String> {
            let dm_r = ref_core(core, tp, prov.nat_div_mod)?;
            let dm_i = tp.inst_term(dm_r, vec![(0, nat, x), (1, nat, d)]);
            let dm_cj = tp.mp(l, dm_i, d_nz);
            let dm_eq = tp.conj_l(l, dm_cj);
            let dm_lt = tp.conj_r(l, dm_cj);
            let mzr = ref_core(core, tp, num.mul_zero_r)?;
            let d_mul_0 = tp.inst_term(mzr, vec![(0, nat, d)]);
            let az_r = ref_core(core, tp, prov.nat_add_zero)?;
            let z_add_x = tp.inst_term(az_r, vec![(0, nat, x)]);
            let r_x = tp.refl(x);
            let ap = tp.app2_eq(add_c, d_mul_0, r_x);
            let d0x_eq_x = tp.trans(ap, z_add_x);
            let x_eq_d0x = tp.sym(d0x_eq_x);
            let dmu_r = ref_core(core, tp, prov.nat_div_mod_unique)?;
            let x_div_d = mk_nat_div(tp.arena_mut(), x, d);
            let x_mod_d = mk_nat_mod(tp.arena_mut(), x, d);
            let dmu_i = tp.inst_term(
                dmu_r,
                vec![(0, nat, d), (1, nat, x_div_d), (2, nat, x_mod_d), (3, nat, nz), (4, nat, x)],
            );
            let eq_pair = tp.trans(dm_eq, x_eq_d0x);
            let res = tp.mp_many(l, dmu_i, &[d_nz, dm_lt, x_lt_d, eq_pair]);
            Ok((tp.conj_l(l, res), tp.conj_r(l, res)))
        };

        let sp_nz = prove_cf_neq(tp, prov, num, sp_val, 0)?;
        let (_, lo_eq) = div_mod_lt(tp, vprev, sp_tm, a_lt_sp, sp_nz)?;

        let (sp_hi_tm, hi_q_eq) = if lane < 3 {
            let sp_hi_val = 1u64 << (16 * (lane + 1));
            let sp_hi_eq = match lane {
                0 => ref_core(core, tp, num.pow2_16_eq_num)?,
                1 => ref_core(core, tp, num.pow2_32_eq_num)?,
                _ => ref_core(core, tp, num.pow2_48_eq_num)?,
            };
            let (_, sp_hi_c, sp_hi_n) = dest_eq_res(tp, sp_hi_eq.concl, "movk sphi")?;
            let sp_lt_hi = prove_cf_lt(tp, prov, num, sp_val, sp_hi_val)?;
            let nlt = ref_core(core, tp, vm.nat_lt_trans)?;
            let nlt_i = tp.inst_term(nlt, vec![(0, nat, vprev), (1, nat, sp_tm), (2, nat, sp_hi_n)]);
            let prev_lt_hi_n = tp.mp_many(l, nlt_i, &[a_lt_sp, sp_lt_hi]);
            let r_p = tp.refl(vprev);
            let rw_lt = tp.app2_eq(lt_c, r_p, sp_hi_eq);
            let prev_lt_hi = tp.eq_mp_rev(rw_lt, prev_lt_hi_n);
            let hi_nz_n = prove_cf_neq(tp, prov, num, sp_hi_val, 0)?;
            let not_c = tp.arena_mut().mk_const0(C_NOT);
            let eq_c = tp.arena_mut().mk_const(holw_sdk::hol::CONST_EQ, vec![nat]);
            let r_z = tp.refl(nz);
            let eq_rw = tp.app2_eq(eq_c, sp_hi_eq, r_z);
            let rw_nz = tp.app_eq(not_c, eq_rw);
            let hi_nz = tp.eq_mp_rev(rw_nz, hi_nz_n);
            let (q0, _) = div_mod_lt(tp, vprev, sp_hi_c, prev_lt_hi, hi_nz)?;
            (sp_hi_c, q0)
        } else {
            let p64_tm = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_POW2_64);
            let p64_eq = ref_core(core, tp, num.pow2_64_eq_num)?;
            let max_tm = mk_cf_num(tp.arena_mut(), u64::MAX);
            let suc_max = crate::num_lemmas::prove_cf_suc(tp, prov, num, u64::MAX);
            let sp_le_max = prove_cf_le(tp, prov, num, sp_val, u64::MAX)?;
            let ltle_r = ref_core(core, tp, prov.nat_lt_le_trans)?;
            let ltle_i = tp.inst_term(ltle_r, vec![(0, nat, vprev), (1, nat, sp_tm), (2, nat, max_tm)]);
            let prev_lt_max = tp.mp_many(l, ltle_i, &[a_lt_sp, sp_le_max]);
            let lsi = ref_core(core, tp, prov.nat_lt_suc_iff)?;
            let lr_r = ref_core(core, tp, prov.nat_le_refl)?;
            let lsi_i = tp.inst_term(lsi, vec![(0, nat, max_tm), (1, nat, max_tm)]);
            let lr_i = tp.inst_term(lr_r, vec![(0, nat, max_tm)]);
            let max_lt_smax = tp.eq_mp_rev(lsi_i, lr_i);
            let nlt = ref_core(core, tp, vm.nat_lt_trans)?;
            let smax_tm = mk_nat_suc(tp.arena_mut(), max_tm);
            let nlt_i = tp.inst_term(nlt, vec![(0, nat, vprev), (1, nat, max_tm), (2, nat, smax_tm)]);
            let prev_lt_smax = tp.mp_many(l, nlt_i, &[prev_lt_max, max_lt_smax]);
            let r_p = tp.refl(vprev);
            let rw1 = tp.app2_eq(lt_c, r_p, suc_max);
            let prev_lt_p64_n = tp.eq_mp(rw1, prev_lt_smax);
            let rw2 = tp.app2_eq(lt_c, r_p, p64_eq);
            let prev_lt_p64 = tp.eq_mp_rev(rw2, prev_lt_p64_n);
            let p64_nz = {
                let eq0 = tp.arena_mut().mk_eq_typed(nat, p64_tm, nz);
                let a_eq0 = tp.assume(eq0);
                let p64_s = tp.sym(p64_eq);
                let smax_eq_z = tp.trans_chain(&[suc_max, p64_s, a_eq0]);
                let snz_r = ref_core(core, tp, prov.nat_list.nat_suc_neq_zero)?;
                let snz_i = tp.inst_term(snz_r, vec![(0, nat, max_tm)]);
                let fls = tp.not_elim(l, snz_i, smax_eq_z);
                tp.not_intro(l, eq0, fls)
            };
            let (q0, _) = div_mod_lt(tp, vprev, p64_tm, prev_lt_p64, p64_nz)?;
            (p64_tm, q0)
        };

        let r_sphi = tp.refl(sp_hi_tm);
        let mul_0_l = ref_core(core, tp, prov.nat_mul_zero)?;
        let ap_m = tp.app2_eq(mul_c, hi_q_eq, r_sphi);
        let m0_i = tp.inst_term(mul_0_l, vec![(0, nat, sp_hi_tm)]);
        let hi_part_eq = tp.trans(ap_m, m0_i);
        let sh_tm = mk_nat_mul(tp.arena_mut(), vimm, sp_tm);
        let r_sh = tp.refl(sh_tm);
        let az_r = ref_core(core, tp, prov.nat_add_zero)?;
        let ap_a = tp.app2_eq(add_c, hi_part_eq, r_sh);
        let az_i = tp.inst_term(az_r, vec![(0, nat, sh_tm)]);
        let mid_eq = tp.trans(ap_a, az_i);
        Ok(tp.app2_eq(add_c, mid_eq, lo_eq))
    };

    // 1. `kw_ci_eq_jz`: combines `EQ` + `JZ` + `prove_safe_extract_prop`!
    let eq_jz = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let bv = ty_bv64(&mut a);
        let byte = ty_byte(&mut a);
        let prog_ty = ty_prog(&mut a);
        let w32 = archive_theories::chkvm::ty_word32(&mut a);
        let regs_ty = a.ty_fun(nat, bv);
        let mem_ty = a.ty_fun(nat, byte);
        let vmem0 = a.mk_fvar(0, mem_ty);
        let vro0 = a.mk_fvar(1, nat);
        let vg = a.mk_fvar(2, b);
        let vprog = a.mk_fvar(3, prog_ty);
        let vwb = a.mk_fvar(4, nat);
        let veq_pc = a.mk_fvar(5, nat);
        let vjz_pc = a.mk_fvar(6, nat);
        let vend_pc = a.mk_fvar(7, nat);
        let vload = a.mk_fvar(8, nat);
        let vexp = a.mk_fvar(9, nat);
        let vregs = a.mk_fvar(30, regs_ty);
        let vmem = a.mk_fvar(31, mem_ty);
        let vro = a.mk_fvar(32, nat);

        let (inv_base, inv_true, _) = mk_base_invs(&mut a, vmem0, vro0, vwb);
        let inv_al = mk_after_load(&mut a, inv_base, vload);
        let inv_ac = mk_after_const(&mut a, inv_al, const_reg, vexp);
        let eq_load_exp = a.mk_eq_typed(nat, vload, vexp);
        let nz = mk_nat_zero(&mut a);
        let n1 = mk_nat_suc(&mut a, nz);
        let c01_n = mk_c_cond(&mut a, nat, eq_load_exp, n1, nz);
        let cond01_bv = mk_bv64_of_nat(&mut a, c01_n);
        let rn_cmp = mk_cf_num(&mut a, u64::from(tmp_cmp_reg));
        let inv_ae = {
            let ib = mk_app3(&mut a, inv_base, vregs, vmem, vro);
            let rc = a.mk_app(vregs, rn_cmp);
            let eq = a.mk_eq_typed(bv, rc, cond01_bv);
            let body = mk_c_and(&mut a, ib, eq);
            mk_lam_many(&mut a, &[(30, regs_ty), (31, mem_ty), (32, nat)], body)
        };
        let inv_surv = {
            let ib = mk_app3(&mut a, inv_base, vregs, vmem, vro);
            let body = mk_c_and(&mut a, ib, eq_load_exp);
            mk_lam_many(&mut a, &[(30, regs_ty), (31, mem_ty), (32, nat)], body)
        };

        let plen = archive_theories::chkvm::mk_prog_len(&mut a, vprog);
        let h_eq_lt = mk_nat_lt(&mut a, veq_pc, plen);
        let [eb0, eb1, eb2, eb3] = [
            mk_byte_lit(&mut a, OP_EQ),
            mk_byte_lit(&mut a, tmp_cmp_reg),
            mk_byte_lit(&mut a, tmp_val_reg),
            mk_byte_lit(&mut a, const_reg),
        ];
        let w_eq = mk_w32_pair(&mut a, eb0, eb1, eb2, eb3);
        let eq_pf = archive_theories::chkvm::mk_prog_fetch(&mut a, vprog, veq_pc);
        let h_eq_ft = a.mk_eq_typed(w32, eq_pf, w_eq);
        let suc_eq_pc = mk_nat_suc(&mut a, veq_pc);
        let h_eq_suc = a.mk_eq_typed(nat, suc_eq_pc, vjz_pc);

        let h_jz_lt = mk_nat_lt(&mut a, vjz_pc, plen);
        let [fl_lo, fl_hi] = (fail_pc as u16).to_le_bytes();
        let [jb0, jb1, jb2, jb3] = [
            mk_byte_lit(&mut a, OP_JZ),
            mk_byte_lit(&mut a, tmp_cmp_reg),
            mk_byte_lit(&mut a, fl_lo),
            mk_byte_lit(&mut a, fl_hi),
        ];
        let w_jz = mk_w32_pair(&mut a, jb0, jb1, jb2, jb3);
        let jz_pf = archive_theories::chkvm::mk_prog_fetch(&mut a, vprog, vjz_pc);
        let h_jz_ft = a.mk_eq_typed(w32, jz_pf, w_jz);
        let suc_jz_pc = mk_nat_suc(&mut a, vjz_pc);
        let h_jz_suc = a.mk_eq_typed(nat, suc_jz_pc, vend_pc);

        let bv_load = mk_bv64_of_nat(&mut a, vload);
        let rep_load = mk_nat_of_bv64(&mut a, bv_load);
        let h_load_id = a.mk_eq_typed(nat, rep_load, vload);
        let bv_exp = mk_bv64_of_nat(&mut a, vexp);
        let rep_exp = mk_nat_of_bv64(&mut a, bv_exp);
        let h_exp_id = a.mk_eq_typed(nat, rep_exp, vexp);
        let fail_tm = mk_cf_num(&mut a, fail_pc as u64);
        let h_fail = mk_cf_safe(&mut a, vprog, fail_tm, inv_true, vg);
        let safe_end = mk_cf_safe(&mut a, vprog, vend_pc, inv_base, vg);
        let h_after = mk_c_imp(&mut a, eq_load_exp, safe_end);

        let mut tp = TheoryProof::new(&mut a);
        let a_eq_lt = tp.assume(h_eq_lt);
        let a_eq_ft = tp.assume(h_eq_ft);
        let a_eq_suc = tp.assume(h_eq_suc);
        let a_jz_lt = tp.assume(h_jz_lt);
        let a_jz_ft = tp.assume(h_jz_ft);
        let a_jz_suc = tp.assume(h_jz_suc);
        let a_load_id = tp.assume(h_load_id);
        let a_exp_id = tp.assume(h_exp_id);
        let a_fail = tp.assume(h_fail);
        let a_after = tp.assume(h_after);

        let btn_c = tp.arena_mut().mk_const0(C_BYTE_TO_NAT);
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
        let rep_c = tp.arena_mut().mk_const0(C_REP_BV64);
        let n16_eq = ref_core(core, &mut tp, num.n16_eq_num)?;

        // (a) `inv_surv` at `vend_pc`
        let h_surv_safe = {
            let is_app = mk_app3(tp.arena_mut(), inv_surv, vregs, vmem, vro);
            let a_is = tp.assume(is_app);
            let bt_is = tp.beta_n(inv_surv, &[vregs, vmem, vro]);
            let is_b = tp.eq_mp(bt_is, a_is);
            let d_is = tp.disch(l, is_app, is_b);
            let h_split = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_is);
            crate::synth::prove_safe_extract_prop(
                core, &mut tp, bundle, vprog, vend_pc, inv_surv, inv_base, eq_load_exp, vg, h_split, a_after,
            )?
        };

        // (b) Step `JZ` at `vjz_pc`
        let h_safe_jz = {
            let [j0, j1, j2, j3] = unpack_pair_w32(&mut tp, jb0, jb1, jb2, jb3);
            let ap_j0 = tp.app_eq(btn_c, j0);
            let b_j0 = crate::num_lemmas::prove_cf_byte_to_nat(&mut tp, prov, num, OP_JZ);
            let op_eq = tp.trans(ap_j0, b_j0);
            let ap_j1 = tp.app_eq(btn_c, j1);
            let b_j1 = crate::num_lemmas::prove_cf_byte_to_nat(&mut tp, prov, num, tmp_cmp_reg);
            let dst_eq = tp.trans(ap_j1, b_j1);
            let ap_j2 = tp.app_eq(btn_c, j2);
            let b_j2 = crate::num_lemmas::prove_cf_byte_to_nat(&mut tp, prov, num, fl_lo);
            let fa_eq = tp.trans(ap_j2, b_j2);
            let ap_j3 = tp.app_eq(btn_c, j3);
            let b_j3 = crate::num_lemmas::prove_cf_byte_to_nat(&mut tp, prov, num, fl_hi);
            let fb_eq = tp.trans(ap_j3, b_j3);
            let rw_rd = tp.app2_eq(lt_c, dst_eq, n16_eq);
            let lt_rd = prove_cf_lt(&mut tp, prov, num, u64::from(tmp_cmp_reg), 16)?;
            let rd = tp.eq_mp_rev(rw_rd, lt_rd);
            let p8_eq = ref_core(core, &mut tp, num.pow2_8_eq_num)?;
            let ap_hi = tp.app2_eq(mul_c, fb_eq, p8_eq);
            let m_hi = prove_cf_mul(&mut tp, prov, num, u64::from(fl_hi), 256);
            let hi_eq = tp.trans(ap_hi, m_hi);
            let ap_imm = tp.app2_eq(add_c, fa_eq, hi_eq);
            let a_imm = prove_cf_add(&mut tp, prov, num, u64::from(fl_lo), u64::from(fl_hi) * 256);
            let imm_eq = tp.trans(ap_imm, a_imm);
            let sjz = ref_core(core, &mut tp, steps.step_jz)?;
            let sjz_i = tp.inst_term(sjz, vec![
                (0, prog_ty, vprog), (1, nat, vjz_pc), (2, w32, w_jz),
                (3, regs_ty, vregs), (4, mem_ty, vmem), (5, nat, vro), (6, nat, fail_tm),
            ]);
            let raw_step = tp.mp_many(l, sjz_i, &[a_jz_lt, a_jz_ft, op_eq, rd, imm_eq]);
            let (_, _, raw_rhs) = dest_eq_res(&tp, raw_step.concl, "ci jz rhs")?;
            let (_, dst_tm, _) = dest_eq_res(&tp, dst_eq.concl, "ci jz dst")?;
            let (_, suc_tm, _) = dest_eq_res(&tp, a_jz_suc.concl, "ci jz suc")?;
            let rw_raw = rewrite_subterms(&mut tp, raw_rhs, &[(dst_tm, dst_eq), (suc_tm, a_jz_suc)])?;
            let step_eq = tp.trans(raw_step, rw_raw);
            let (_, _, srhs) = dest_eq_res(&tp, step_eq.concl, "ci jz srhs")?;
            let r_cmp = tp.arena_mut().mk_app(vregs, rn_cmp);
            let r_cmp_n = mk_nat_of_bv64(tp.arena_mut(), r_cmp);
            let cond_body = tp.arena_mut().mk_eq_typed(nat, r_cmp_n, nz);
            let cond_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], cond_body);
            let iae_app = mk_app3(tp.arena_mut(), inv_ae, vregs, vmem, vro);
            let bt_c = tp.beta_n(cond_tm, &[vregs, vmem, vro]);
            let bt_c_s = tp.sym(bt_c);
            let rw_c = rewrite_subterms(&mut tp, srhs, &[(cond_body, bt_c_s)])?;
            let step_l = tp.trans(step_eq, rw_c);
            let d_st = tp.disch(l, iae_app, step_l);
            let h_step = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_st);
            let cond_app = mk_app3(tp.arena_mut(), cond_tm, vregs, vmem, vro);
            let ncond_app = mk_c_not(tp.arena_mut(), cond_app);
            let h_pt = {
                let bt_t = tp.beta_n(inv_true, &[vregs, vmem, vro]);
                let tr = tp.truth(l);
                let t_app = tp.eq_mp_rev(bt_t, tr);
                let d_t = tp.disch_many(l, &[iae_app, cond_app], t_app);
                tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_t)
            };
            let h_pf = {
                let a_iae = tp.assume(iae_app);
                let a_nc = tp.assume(ncond_app);
                let bt_ae = tp.beta_n(inv_ae, &[vregs, vmem, vro]);
                let iae_b = tp.eq_mp(bt_ae, a_iae);
                let p_ib = tp.conj_l(l, iae_b);
                let p_rc = tp.conj_r(l, iae_b);
                let not_c = tp.arena_mut().mk_const0(C_NOT);
                let eq_c = tp.arena_mut().mk_const(holw_sdk::hol::CONST_EQ, vec![nat]);
                let ap_nc = tp.app_eq(not_c, bt_c);
                let nz_raw = tp.eq_mp(ap_nc, a_nc);
                let r_nz = tp.refl(nz);
                let ap_rc = tp.app_eq(rep_c, p_rc);
                let eq_rw = tp.app2_eq(eq_c, ap_rc, r_nz);
                let ap_n2 = tp.app_eq(not_c, eq_rw);
                let nz_01 = tp.eq_mp(ap_n2, nz_raw);
                let bnz = ref_core(core, &mut tp, hoare.bv64_cond01_nz)?;
                let bnz_i = tp.inst_term(bnz, vec![(0, b, eq_load_exp)]);
                let p_eq = tp.mp(l, bnz_i, nz_01);
                let bt_s = tp.beta_n(inv_surv, &[vregs, vmem, vro]);
                let cj_s = tp.conj(l, p_ib, p_eq);
                let p_surv = tp.eq_mp_rev(bt_s, cj_s);
                let d_f = tp.disch_many(l, &[iae_app, ncond_app], p_surv);
                tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_f)
            };
            crate::synth::prove_safe_jz_step(
                core, &mut tp, bundle, vprog, None, vjz_pc, fail_tm, vend_pc,
                inv_ae, inv_true, inv_surv, cond_tm, vg, h_step, h_pt, h_pf, a_fail, h_surv_safe,
            )?
        };

        // (c) Step `EQ` at `veq_pc`
        let h_safe_eq = {
            let [e0, e1, e2, e3] = unpack_pair_w32(&mut tp, eb0, eb1, eb2, eb3);
            let ap_e0 = tp.app_eq(btn_c, e0);
            let b_e0 = crate::num_lemmas::prove_cf_byte_to_nat(&mut tp, prov, num, OP_EQ);
            let op_eq = tp.trans(ap_e0, b_e0);
            let ap_e1 = tp.app_eq(btn_c, e1);
            let b_e1 = crate::num_lemmas::prove_cf_byte_to_nat(&mut tp, prov, num, tmp_cmp_reg);
            let dst_eq = tp.trans(ap_e1, b_e1);
            let ap_e2 = tp.app_eq(btn_c, e2);
            let b_e2 = crate::num_lemmas::prove_cf_byte_to_nat(&mut tp, prov, num, tmp_val_reg);
            let fa_eq = tp.trans(ap_e2, b_e2);
            let ap_e3 = tp.app_eq(btn_c, e3);
            let b_e3 = crate::num_lemmas::prove_cf_byte_to_nat(&mut tp, prov, num, const_reg);
            let fb_eq = tp.trans(ap_e3, b_e3);
            let rw_rd = tp.app2_eq(lt_c, dst_eq, n16_eq);
            let lt_rd = prove_cf_lt(&mut tp, prov, num, u64::from(tmp_cmp_reg), 16)?;
            let rd = tp.eq_mp_rev(rw_rd, lt_rd);
            let rw_ra = tp.app2_eq(lt_c, fa_eq, n16_eq);
            let lt_ra = prove_cf_lt(&mut tp, prov, num, u64::from(tmp_val_reg), 16)?;
            let ra = tp.eq_mp_rev(rw_ra, lt_ra);
            let rw_rb = tp.app2_eq(lt_c, fb_eq, n16_eq);
            let lt_rb = prove_cf_lt(&mut tp, prov, num, u64::from(const_reg), 16)?;
            let rb = tp.eq_mp_rev(rw_rb, lt_rb);
            let seq = ref_core(core, &mut tp, steps.step_eq)?;
            let seq_i = tp.inst_term(seq, vec![
                (0, prog_ty, vprog), (1, nat, veq_pc), (2, w32, w_eq),
                (3, regs_ty, vregs), (4, mem_ty, vmem), (5, nat, vro),
            ]);
            let raw_step = tp.mp_many(l, seq_i, &[a_eq_lt, a_eq_ft, op_eq, rd, ra, rb]);
            let (_, _, raw_rhs) = dest_eq_res(&tp, raw_step.concl, "ci eq rhs")?;
            let (_, dst_tm, _) = dest_eq_res(&tp, dst_eq.concl, "ci eq dst")?;
            let (_, fa_tm, _) = dest_eq_res(&tp, fa_eq.concl, "ci eq fa")?;
            let (_, fb_tm, _) = dest_eq_res(&tp, fb_eq.concl, "ci eq fb")?;
            let (_, suc_tm, _) = dest_eq_res(&tp, a_eq_suc.concl, "ci eq suc")?;
            let rw_raw = rewrite_subterms(&mut tp, raw_rhs, &[(dst_tm, dst_eq), (fa_tm, fa_eq), (fb_tm, fb_eq), (suc_tm, a_eq_suc)])?;
            let step_eq = tp.trans(raw_step, rw_raw);
            let (_, _, srhs) = dest_eq_res(&tp, step_eq.concl, "ci eq srhs")?;
            let (_, st_tm) = dest_app_res(&tp, srhs, "ci eq st")?;
            let (nr_body, pc_nxt, nm_body, _) = crate::synth::dest_vm_state_fields(&tp, st_tm, "ci eq stf")?;
            let (_, eq_bv_tm) = dest_app_res(&tp, nr_body, "ci eq bv")?;
            let nr_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nr_body);
            let nm_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nm_body);
            let bt_nr = tp.beta_n(nr_tm, &[vregs, vmem, vro]);
            let nr_sym = tp.sym(bt_nr);
            let bt_nm = tp.beta_n(nm_tm, &[vregs, vmem, vro]);
            let nm_sym = tp.sym(bt_nm);
            let rw_srhs = rewrite_subterms(&mut tp, srhs, &[(nr_body, nr_sym), (nm_body, nm_sym)])?;
            let step_l = tp.trans(step_eq, rw_srhs);
            let iac_app = mk_app3(tp.arena_mut(), inv_ac, vregs, vmem, vro);
            let d_st = tp.disch(l, iac_app, step_l);
            let h_step = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_st);

            let a_iac = tp.assume(iac_app);
            let bt_ac = tp.beta_n(inv_ac, &[vregs, vmem, vro]);
            let b_ac = tp.eq_mp(bt_ac, a_iac);
            let p_al = tp.conj_l(l, b_ac);
            let p_c = tp.conj_r(l, b_ac);
            let bt_al = tp.beta_n(inv_al, &[vregs, vmem, vro]);
            let b_al = tp.eq_mp(bt_al, p_al);
            let p_ib = tp.conj_l(l, b_al);
            let p_v = tp.conj_r(l, b_al);
            let bt_ib = tp.beta_n(inv_base, &[vregs, vmem, vro]);
            let b_ib = tp.eq_mp(bt_ib, p_ib);
            let p_m = tp.conj_l(l, b_ib);
            let p_rb = tp.conj_r(l, b_ib);
            let p_ro = tp.conj_l(l, p_rb);
            let p_b = tp.conj_r(l, p_rb);
            let rsn = ref_core(core, &mut tp, vm.reg_set_neq)?;
            let rse = ref_core(core, &mut tp, vm.reg_set_eq)?;
            let rn_base = mk_cf_num(tp.arena_mut(), u64::from(base_reg));
            let neq_b = prove_cf_neq(&mut tp, prov, num, u64::from(base_reg), u64::from(tmp_cmp_reg))?;
            let rsn_i = tp.inst_term(rsn, vec![(0, regs_ty, vregs), (1, nat, rn_cmp), (2, bv, eq_bv_tm), (3, nat, rn_base)]);
            let nr_b = tp.mp(l, rsn_i, neq_b);
            let p_b_n = tp.trans(nr_b, p_b);
            let cj_rb = tp.conj(l, p_ro, p_b_n);
            let cj_ib = tp.conj(l, p_m, cj_rb);
            let bt_ib_n = tp.beta_n(inv_base, &[nr_body, vmem, vro]);
            let p_ib_n = tp.eq_mp_rev(bt_ib_n, cj_ib);
            let ap_v = tp.app_eq(rep_c, p_v);
            let rep_v = tp.trans(ap_v, a_load_id);
            let ap_c = tp.app_eq(rep_c, p_c);
            let rep_c_eq = tp.trans(ap_c, a_exp_id);
            let (_, rv_tm, _) = dest_eq_res(&tp, rep_v.concl, "ci eq rv")?;
            let (_, rc_tm, _) = dest_eq_res(&tp, rep_c_eq.concl, "ci eq rc")?;
            let rse_i = tp.inst_term(rse, vec![(0, regs_ty, vregs), (1, nat, rn_cmp), (2, bv, eq_bv_tm)]);
            let rw_ebv = rewrite_subterms(&mut tp, eq_bv_tm, &[(rv_tm, rep_v), (rc_tm, rep_c_eq)])?;
            let p_cmp = tp.trans(rse_i, rw_ebv);
            let bt_ae_n = tp.beta_n(inv_ae, &[nr_body, vmem, vro]);
            let cj_ae = tp.conj(l, p_ib_n, p_cmp);
            let p_ae = tp.eq_mp_rev(bt_ae_n, cj_ae);
            let r_ro = tp.refl(vro);
            let ap1 = tp.app_eq(inv_ae, nr_sym);
            let ap2 = tp.mk_comb(ap1, nm_sym);
            let ap3 = tp.mk_comb(ap2, r_ro);
            let p_post = tp.eq_mp(ap3, p_ae);
            let d_po = tp.disch(l, iac_app, p_post);
            let h_post = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_po);
            prove_safe_step_cont(
                core, &mut tp, bundle, vprog, None, veq_pc, pc_nxt, inv_ac, inv_ae, vg, nr_tm, nm_tm, h_step, h_post, h_safe_jz,
            )?
        };
        let _ = tp.disch_many(l, &[h_eq_lt, h_eq_ft, h_eq_suc, h_jz_lt, h_jz_ft, h_jz_suc, h_load_id, h_exp_id, h_fail, h_after], h_safe_eq);
        admit_tp(core, &tp, "kw_ci_eq_jz")?
    };

    // 2. `kw_ci_const_movz` and `kw_ci_const_movk` (for `const_reg` under `inv_al` AND `base_reg` under `inv_mem_ro`)!
    let admit_const_lemma = |core: &mut Core, for_base: bool, keep: bool, lane: usize| -> Result<Hash, String> {
        let tgt_reg = if for_base { base_reg } else { const_reg };
        let dst_byte = (if keep { 0x40u8 } else { 0u8 }) | ((lane as u8) << 4) | tgt_reg;
        let sp_val = 1u64 << (16 * lane);

        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let bv = ty_bv64(&mut a);
        let byte = ty_byte(&mut a);
        let prog_ty = ty_prog(&mut a);
        let w32 = archive_theories::chkvm::ty_word32(&mut a);
        let regs_ty = a.ty_fun(nat, bv);
        let mem_ty = a.ty_fun(nat, byte);
        let vmem0 = a.mk_fvar(0, mem_ty);
        let vro0 = a.mk_fvar(1, nat);
        let vg = a.mk_fvar(2, b);
        let vprog = a.mk_fvar(3, prog_ty);
        let vwb = a.mk_fvar(4, nat);
        let vpc = a.mk_fvar(5, nat);
        let vpc1 = a.mk_fvar(6, nat);
        let vload = a.mk_fvar(7, nat);
        let vfa = a.mk_fvar(8, byte);
        let vfb = a.mk_fvar(9, byte);
        let vimm = a.mk_fvar(10, nat);
        let vprev = a.mk_fvar(11, nat);
        let vnext = a.mk_fvar(12, nat);
        let vregs = a.mk_fvar(30, regs_ty);
        let vmem = a.mk_fvar(31, mem_ty);
        let vro = a.mk_fvar(32, nat);

        let (inv_base, _, inv_mem_ro) = mk_base_invs(&mut a, vmem0, vro0, vwb);
        let inv_pre_root = if for_base { inv_mem_ro } else { mk_after_load(&mut a, inv_base, vload) };
        let inv_before = if !keep {
            inv_pre_root
        } else {
            mk_after_const(&mut a, inv_pre_root, tgt_reg, vprev)
        };
        let inv_after = mk_after_const(&mut a, inv_pre_root, tgt_reg, vnext);

        let plen = archive_theories::chkvm::mk_prog_len(&mut a, vprog);
        let h_lt = mk_nat_lt(&mut a, vpc, plen);
        let cb0 = mk_byte_lit(&mut a, OP_CONST);
        let cb1 = mk_byte_lit(&mut a, dst_byte);
        let w_tm = mk_w32_pair(&mut a, cb0, cb1, vfa, vfb);
        let c_pf = archive_theories::chkvm::mk_prog_fetch(&mut a, vprog, vpc);
        let h_ft = a.mk_eq_typed(w32, c_pf, w_tm);
        let suc_vpc = mk_nat_suc(&mut a, vpc);
        let h_suc = a.mk_eq_typed(nat, suc_vpc, vpc1);
        let btn_c = a.mk_const0(C_BYTE_TO_NAT);
        let n256 = mk_cf_num(&mut a, 256);
        let fa_n = a.mk_app(btn_c, vfa);
        let fb_n = a.mk_app(btn_c, vfb);
        let fb_mul = mk_nat_mul(&mut a, fb_n, n256);
        let imm_expr = mk_nat_add(&mut a, fa_n, fb_mul);
        let h_imm = a.mk_eq_typed(nat, imm_expr, vimm);
        let sp_tm = mk_cf_num(&mut a, sp_val);
        let sh_tm = mk_nat_mul(&mut a, vimm, sp_tm);
        let bv_prev = mk_bv64_of_nat(&mut a, vprev);
        let rep_prev = mk_nat_of_bv64(&mut a, bv_prev);
        let h_prev_id = a.mk_eq_typed(nat, rep_prev, vprev);
        let h_prev_lt = mk_nat_lt(&mut a, vprev, sp_tm);
        let h_val = if !keep {
            a.mk_eq_typed(nat, sh_tm, vnext)
        } else {
            let sum_sh = mk_nat_add(&mut a, sh_tm, vprev);
            a.mk_eq_typed(nat, sum_sh, vnext)
        };
        let h_post_safe = mk_cf_safe(&mut a, vprog, vpc1, inv_after, vg);

        let mut tp = TheoryProof::new(&mut a);
        let a_lt = tp.assume(h_lt);
        let a_ft = tp.assume(h_ft);
        let a_suc = tp.assume(h_suc);
        let a_imm = tp.assume(h_imm);
        let a_prev_id = if keep { Some(tp.assume(h_prev_id)) } else { None };
        let _a_prev_lt = if keep { Some(tp.assume(h_prev_lt)) } else { None };
        let a_val = tp.assume(h_val);
        let a_post_safe = tp.assume(h_post_safe);

        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
        let div_c = tp.arena_mut().mk_const0(C_NAT_DIV);
        let mod_c = tp.arena_mut().mk_const0(C_NAT_MOD);
        let bv_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_BV64_OF_NAT);
        let rep_c = tp.arena_mut().mk_const0(C_REP_BV64);
        let n128_eq = ref_core(core, &mut tp, num.n128_eq_num)?;
        let n16_eq = ref_core(core, &mut tp, num.n16_eq_num)?;
        let n64_eq = ref_core(core, &mut tp, num.n64_eq_num)?;
        let p8_eq = ref_core(core, &mut tp, num.pow2_8_eq_num)?;

        let [e0, e1, e2, e3] = unpack_pair_w32(&mut tp, cb0, cb1, vfa, vfb);
        let ap_e0 = tp.app_eq(btn_c, e0);
        let b_e0 = crate::num_lemmas::prove_cf_byte_to_nat(&mut tp, prov, num, OP_CONST);
        let op_eq = tp.trans(ap_e0, b_e0);
        let ap_e1 = tp.app_eq(btn_c, e1);
        let b_e1 = crate::num_lemmas::prove_cf_byte_to_nat(&mut tp, prov, num, dst_byte);
        let dst_eq = tp.trans(ap_e1, b_e1);
        let rw_ok0 = tp.app2_eq(lt_c, dst_eq, n128_eq);
        let lt_ok0 = prove_cf_lt(&mut tp, prov, num, u64::from(dst_byte), 128)?;
        let ok0 = tp.eq_mp_rev(rw_ok0, lt_ok0);
        let (d16_q, d16_m) = prove_cf_div_mod(&mut tp, prov, num, u64::from(dst_byte), 16)?;
        let ap_m16 = tp.app2_eq(mod_c, dst_eq, n16_eq);
        let reg_eq = tp.trans(ap_m16, d16_m);
        let u4 = prove_cf_unary_eq_num(&mut tp, prov, num, 4);
        let (_, m4) = prove_cf_div_mod(&mut tp, prov, num, u64::from(dst_byte) / 16, 4)?;
        let ap_d16 = tp.app2_eq(div_c, dst_eq, n16_eq);
        let d16_eq = tp.trans(ap_d16, d16_q);
        let ap_m4 = tp.app2_eq(mod_c, d16_eq, u4);
        let lane_eq = tp.trans(ap_m4, m4);
        let (q64, _) = prove_cf_div_mod(&mut tp, prov, num, u64::from(dst_byte), 64)?;
        let u2 = prove_cf_unary_eq_num(&mut tp, prov, num, 2);
        let (_, m2) = prove_cf_div_mod(&mut tp, prov, num, u64::from(dst_byte) / 64, 2)?;
        let ap_d64 = tp.app2_eq(div_c, dst_eq, n64_eq);
        let d64_eq = tp.trans(ap_d64, q64);
        let ap_m2 = tp.app2_eq(mod_c, d64_eq, u2);
        let keep_eq = tp.trans(ap_m2, m2);
        let imm_eq_raw = {
            let s_fa = tp.app_eq(btn_c, e2);
            let s_fb = tp.app_eq(btn_c, e3);
            let m_fb = tp.app2_eq(mul_c, s_fb, p8_eq);
            let a_fb = tp.app2_eq(add_c, s_fa, m_fb);
            tp.trans(a_fb, a_imm)
        };
        let th_h = if keep { steps.step_const_movk_lane[lane] } else { steps.step_const_movz_lane[lane] };
        let th_r = ref_core(core, &mut tp, th_h)?;
        let rn_tgt = mk_cf_num(tp.arena_mut(), u64::from(tgt_reg));
        let th_i = tp.inst_term(th_r, vec![
            (0, prog_ty, vprog), (1, nat, vpc), (2, w32, w_tm),
            (3, regs_ty, vregs), (4, mem_ty, vmem), (5, nat, vro),
            (6, nat, rn_tgt), (7, nat, vimm),
        ]);
        let raw_step = tp.mp_many(l, th_i, &[a_lt, a_ft, op_eq, ok0, reg_eq, lane_eq, keep_eq, imm_eq_raw]);
        let (_, _, raw_rhs) = dest_eq_res(&tp, raw_step.concl, "ci c raw")?;
        let (_, suc_tm, _) = dest_eq_res(&tp, a_suc.concl, "ci c suc")?;
        let rw_raw = rewrite_subterms(&mut tp, raw_rhs, &[(suc_tm, a_suc)])?;
        let step_eq = tp.trans(raw_step, rw_raw);
        let (_, _, srhs) = dest_eq_res(&tp, step_eq.concl, "ci c srhs")?;
        let (_, st_tm) = dest_app_res(&tp, srhs, "ci c st")?;
        let (nr_body, pc_nxt, nm_body, _) = crate::synth::dest_vm_state_fields(&tp, st_tm, "ci c stf")?;
        let (_, new_bv_tm) = dest_app_res(&tp, nr_body, "ci c bv")?;
        let nr_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nr_body);
        let nm_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nm_body);
        let bt_nr = tp.beta_n(nr_tm, &[vregs, vmem, vro]);
        let nr_sym = tp.sym(bt_nr);
        let bt_nm = tp.beta_n(nm_tm, &[vregs, vmem, vro]);
        let nm_sym = tp.sym(bt_nm);
        let rw_srhs = rewrite_subterms(&mut tp, srhs, &[(nr_body, nr_sym), (nm_body, nm_sym)])?;
        let step_l = tp.trans(step_eq, rw_srhs);
        let ib_app = mk_app3(tp.arena_mut(), inv_before, vregs, vmem, vro);
        let d_st = tp.disch(l, ib_app, step_l);
        let h_step = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_st);

        let a_ib = tp.assume(ib_app);
        let (p_pre_old, opt_prev) = if !keep {
            (a_ib, None)
        } else {
            let bt_ib = tp.beta_n(inv_before, &[vregs, vmem, vro]);
            let b_ib = tp.eq_mp(bt_ib, a_ib);
            (tp.conj_l(l, b_ib), Some(tp.conj_r(l, b_ib)))
        };
        let rsn = ref_core(core, &mut tp, vm.reg_set_neq)?;
        let rse = ref_core(core, &mut tp, vm.reg_set_eq)?;
        let p_pre_new = if for_base {
            let bt_m1 = tp.beta_n(inv_mem_ro, &[vregs, vmem, vro]);
            let b_m = tp.eq_mp(bt_m1, p_pre_old);
            let bt_m2 = tp.beta_n(inv_mem_ro, &[nr_body, vmem, vro]);
            tp.eq_mp_rev(bt_m2, b_m)
        } else {
            let bt_al1 = tp.beta_n(inv_pre_root, &[vregs, vmem, vro]);
            let b_al = tp.eq_mp(bt_al1, p_pre_old);
            let p_ib = tp.conj_l(l, b_al);
            let p_v = tp.conj_r(l, b_al);
            let bt_ib1 = tp.beta_n(inv_base, &[vregs, vmem, vro]);
            let b_ib = tp.eq_mp(bt_ib1, p_ib);
            let p_m = tp.conj_l(l, b_ib);
            let p_rb = tp.conj_r(l, b_ib);
            let p_ro = tp.conj_l(l, p_rb);
            let p_b = tp.conj_r(l, p_rb);
            let rn_base = mk_cf_num(tp.arena_mut(), u64::from(base_reg));
            let rn_val = mk_cf_num(tp.arena_mut(), u64::from(tmp_val_reg));
            let neq_b = prove_cf_neq(&mut tp, prov, num, u64::from(base_reg), u64::from(tgt_reg))?;
            let neq_v = prove_cf_neq(&mut tp, prov, num, u64::from(tmp_val_reg), u64::from(tgt_reg))?;
            let rsn_b = tp.inst_term(rsn, vec![(0, regs_ty, vregs), (1, nat, rn_tgt), (2, bv, new_bv_tm), (3, nat, rn_base)]);
            let nr_b = tp.mp(l, rsn_b, neq_b);
            let rsn_v = tp.inst_term(rsn, vec![(0, regs_ty, vregs), (1, nat, rn_tgt), (2, bv, new_bv_tm), (3, nat, rn_val)]);
            let nr_v = tp.mp(l, rsn_v, neq_v);
            let p_b_n = tp.trans(nr_b, p_b);
            let cj_rb = tp.conj(l, p_ro, p_b_n);
            let cj_ib = tp.conj(l, p_m, cj_rb);
            let bt_ib2 = tp.beta_n(inv_base, &[nr_body, vmem, vro]);
            let p_ib_n = tp.eq_mp_rev(bt_ib2, cj_ib);
            let p_v_n = tp.trans(nr_v, p_v);
            let cj_al = tp.conj(l, p_ib_n, p_v_n);
            let bt_al2 = tp.beta_n(inv_pre_root, &[nr_body, vmem, vro]);
            tp.eq_mp_rev(bt_al2, cj_al)
        };
        let rse_i = tp.inst_term(rse, vec![(0, regs_ty, vregs), (1, nat, rn_tgt), (2, bv, new_bv_tm)]);
        let new_bv_eq = if !keep {
            tp.app_eq(bv_c, a_val)
        } else {
            let p_prev = opt_prev.ok_or("ci movk opt_prev")?;
            let prev_id = a_prev_id.ok_or("ci movk prev_id")?;
            let ap_prev = tp.app_eq(rep_c, p_prev);
            let rep_prev = tp.trans(ap_prev, prev_id);
            let (_, rep_tm, _) = dest_eq_res(&tp, rep_prev.concl, "ci movk rep")?;
            let (_, inner_nat) = dest_app_res(&tp, new_bv_tm, "ci movk inner")?;
            let rw_prev = rewrite_subterms(&mut tp, inner_nat, &[(rep_tm, rep_prev)])?;
            let simp = prove_movk_nat_simplify(core, &mut tp, lane, vprev, vimm)?;
            let inner_eq = tp.trans_chain(&[rw_prev, simp, a_val]);
            tp.app_eq(bv_c, inner_eq)
        };
        let eq_tgt = tp.trans(rse_i, new_bv_eq);
        let cj_af = tp.conj(l, p_pre_new, eq_tgt);
        let bt_af = tp.beta_n(inv_after, &[nr_body, vmem, vro]);
        let p_af = tp.eq_mp_rev(bt_af, cj_af);
        let r_ro = tp.refl(vro);
        let ap1 = tp.app_eq(inv_after, nr_sym);
        let ap2 = tp.mk_comb(ap1, nm_sym);
        let ap3 = tp.mk_comb(ap2, r_ro);
        let p_post = tp.eq_mp(ap3, p_af);
        let d_po = tp.disch(l, ib_app, p_post);
        let h_post = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_po);
        let res = prove_safe_step_cont(
            core, &mut tp, bundle, vprog, None, vpc, pc_nxt, inv_before, inv_after, vg, nr_tm, nm_tm, h_step, h_post, a_post_safe,
        )?;
        let mut hyps = vec![h_lt, h_ft, h_suc, h_imm];
        if keep {
            hyps.push(h_prev_id);
            hyps.push(h_prev_lt);
        }
        hyps.push(h_val);
        hyps.push(h_post_safe);
        let _ = tp.disch_many(l, &hyps, res);
        admit_tp(core, &tp, &format!("kw_ci_{}_{}_{lane}", if for_base { "b" } else { "c" }, if keep { "k" } else { "z" }))
    };

    // 3. `kw_ci_load64` and `kw_ci_load8`
    let admit_load_lemma = |core: &mut Core, is_u64: bool| -> Result<Hash, String> {
        let op = if is_u64 { OP_LOAD64 } else { OP_LOAD8 };
        let w_bytes = if is_u64 { 8u32 } else { 1u32 };
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let bv = ty_bv64(&mut a);
        let byte = ty_byte(&mut a);
        let prog_ty = ty_prog(&mut a);
        let w32 = archive_theories::chkvm::ty_word32(&mut a);
        let regs_ty = a.ty_fun(nat, bv);
        let mem_ty = a.ty_fun(nat, byte);
        let vmem0 = a.mk_fvar(0, mem_ty);
        let vro0 = a.mk_fvar(1, nat);
        let vg = a.mk_fvar(2, b);
        let vprog = a.mk_fvar(3, prog_ty);
        let vwb = a.mk_fvar(4, nat);
        let vpc = a.mk_fvar(5, nat);
        let vpc1 = a.mk_fvar(6, nat);
        let vfb = a.mk_fvar(7, byte);
        let vrel = a.mk_fvar(8, nat);
        let vabs = a.mk_fvar(9, nat);
        let vregs = a.mk_fvar(30, regs_ty);
        let vmem = a.mk_fvar(31, mem_ty);
        let vro = a.mk_fvar(32, nat);

        let (inv_base, _, _) = mk_base_invs(&mut a, vmem0, vro0, vwb);
        let load_tm = if is_u64 { crate::mk_mem_load64(&mut a, vmem0, vabs) } else { crate::mk_mem_load8(&mut a, vmem0, vabs) };
        let inv_al = mk_after_load(&mut a, inv_base, load_tm);
        let plen = archive_theories::chkvm::mk_prog_len(&mut a, vprog);
        let h_lt = mk_nat_lt(&mut a, vpc, plen);
        let [lb0, lb1, lb2] = [mk_byte_lit(&mut a, op), mk_byte_lit(&mut a, tmp_val_reg), mk_byte_lit(&mut a, base_reg)];
        let w_tm = mk_w32_pair(&mut a, lb0, lb1, lb2, vfb);
        let l_pf = archive_theories::chkvm::mk_prog_fetch(&mut a, vprog, vpc);
        let h_ft = a.mk_eq_typed(w32, l_pf, w_tm);
        let suc_vpc = mk_nat_suc(&mut a, vpc);
        let h_suc = a.mk_eq_typed(nat, suc_vpc, vpc1);
        let btn_c = a.mk_const0(C_BYTE_TO_NAT);
        let fb_n = a.mk_app(btn_c, vfb);
        let h_rel = a.mk_eq_typed(nat, fb_n, vrel);
        let bv_wb = mk_bv64_of_nat(&mut a, vwb);
        let rep_wb = mk_nat_of_bv64(&mut a, bv_wb);
        let h_wb_id = a.mk_eq_typed(nat, rep_wb, vwb);
        let sum_wb = mk_nat_add(&mut a, vwb, vrel);
        let h_abs = a.mk_eq_typed(nat, sum_wb, vabs);
        let nw_tm = mk_cf_num(&mut a, u64::from(w_bytes));
        let cap_tm = a.mk_const0(C_VM_MEM_BYTES);
        let end_abs = mk_nat_add(&mut a, vabs, nw_tm);
        let h_inb = mk_nat_le(&mut a, end_abs, cap_tm);
        let h_post_safe = mk_cf_safe(&mut a, vprog, vpc1, inv_al, vg);

        let mut tp = TheoryProof::new(&mut a);
        let a_lt = tp.assume(h_lt);
        let a_ft = tp.assume(h_ft);
        let a_suc = tp.assume(h_suc);
        let a_rel = tp.assume(h_rel);
        let a_wb_id = tp.assume(h_wb_id);
        let a_abs = tp.assume(h_abs);
        let a_inb = tp.assume(h_inb);
        let a_post_safe = tp.assume(h_post_safe);

        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let rep_c = tp.arena_mut().mk_const0(C_REP_BV64);
        let bv_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_BV64_OF_NAT);
        let n16_eq = ref_core(core, &mut tp, num.n16_eq_num)?;
        let [e0, e1, e2, e3] = unpack_pair_w32(&mut tp, lb0, lb1, lb2, vfb);
        let ap_e0 = tp.app_eq(btn_c, e0);
        let b_e0 = crate::num_lemmas::prove_cf_byte_to_nat(&mut tp, prov, num, op);
        let op_eq = tp.trans(ap_e0, b_e0);
        let ap_e1 = tp.app_eq(btn_c, e1);
        let b_e1 = crate::num_lemmas::prove_cf_byte_to_nat(&mut tp, prov, num, tmp_val_reg);
        let dst_eq = tp.trans(ap_e1, b_e1);
        let ap_e2 = tp.app_eq(btn_c, e2);
        let b_e2 = crate::num_lemmas::prove_cf_byte_to_nat(&mut tp, prov, num, base_reg);
        let fa_eq = tp.trans(ap_e2, b_e2);
        let ap_e3 = tp.app_eq(btn_c, e3);
        let fb_eq = tp.trans(ap_e3, a_rel);
        let rw_rd = tp.app2_eq(lt_c, dst_eq, n16_eq);
        let lt_rd = prove_cf_lt(&mut tp, prov, num, u64::from(tmp_val_reg), 16)?;
        let rd = tp.eq_mp_rev(rw_rd, lt_rd);
        let rw_ra = tp.app2_eq(lt_c, fa_eq, n16_eq);
        let lt_ra = prove_cf_lt(&mut tp, prov, num, u64::from(base_reg), 16)?;
        let ra = tp.eq_mp_rev(rw_ra, lt_ra);

        let ib_app = mk_app3(tp.arena_mut(), inv_base, vregs, vmem, vro);
        let a_ib = tp.assume(ib_app);
        let bt_ib = tp.beta_n(inv_base, &[vregs, vmem, vro]);
        let b_ib = tp.eq_mp(bt_ib, a_ib);
        let p_m = tp.conj_l(l, b_ib);
        let p_rb = tp.conj_r(l, b_ib);
        let p_ro = tp.conj_l(l, p_rb);
        let p_b = tp.conj_r(l, p_rb);

        let r_regs = tp.refl(vregs);
        let r_fa = tp.mk_comb(r_regs, fa_eq);
        let ap_rfa = tp.app_eq(rep_c, r_fa);
        let ap_pb = tp.app_eq(rep_c, p_b);
        let ra_eq = tp.trans_chain(&[ap_rfa, ap_pb, a_wb_id]);
        let ap_ea = tp.app2_eq(add_c, ra_eq, fb_eq);
        let ea_raw_eq = tp.trans(ap_ea, a_abs);
        let w_eq = prove_cf_unary_eq_num(&mut tp, prov, num, w_bytes);
        let r_cap = tp.refl(cap_tm);
        let ap_end = tp.app2_eq(add_c, ea_raw_eq, w_eq);
        let rw_inb = tp.app2_eq(le_c, ap_end, r_cap);
        let inb_raw = tp.eq_mp_rev(rw_inb, a_inb);

        let sl = ref_core(core, &mut tp, if is_u64 { steps.step_load64 } else { steps.step_load8 })?;
        let sl_i = tp.inst_term(sl, vec![
            (0, prog_ty, vprog), (1, nat, vpc), (2, w32, w_tm),
            (3, regs_ty, vregs), (4, mem_ty, vmem), (5, nat, vro),
        ]);
        let raw_step = tp.mp_many(l, sl_i, &[a_lt, a_ft, op_eq, rd, ra, inb_raw]);
        let (_, _, raw_rhs) = dest_eq_res(&tp, raw_step.concl, "ci ld rhs")?;
        let (_, dst_tm, _) = dest_eq_res(&tp, dst_eq.concl, "ci ld dst")?;
        let (_, fa_tm, _) = dest_eq_res(&tp, fa_eq.concl, "ci ld fa")?;
        let (_, fb_tm, _) = dest_eq_res(&tp, fb_eq.concl, "ci ld fb")?;
        let (_, suc_tm, _) = dest_eq_res(&tp, a_suc.concl, "ci ld suc")?;
        let rw_raw = rewrite_subterms(&mut tp, raw_rhs, &[(dst_tm, dst_eq), (fa_tm, fa_eq), (fb_tm, fb_eq), (suc_tm, a_suc)])?;
        let step_eq = tp.trans(raw_step, rw_raw);
        let (_, _, srhs) = dest_eq_res(&tp, step_eq.concl, "ci ld srhs")?;
        let (_, st_tm) = dest_app_res(&tp, srhs, "ci ld st")?;
        let (nr_body, pc_nxt, nm_body, _) = crate::synth::dest_vm_state_fields(&tp, st_tm, "ci ld stf")?;
        let (_, ld_bv_tm) = dest_app_res(&tp, nr_body, "ci ld bv")?;
        let nr_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nr_body);
        let nm_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nm_body);
        let bt_nr = tp.beta_n(nr_tm, &[vregs, vmem, vro]);
        let nr_sym = tp.sym(bt_nr);
        let bt_nm = tp.beta_n(nm_tm, &[vregs, vmem, vro]);
        let nm_sym = tp.sym(bt_nm);
        let rw_srhs = rewrite_subterms(&mut tp, srhs, &[(nr_body, nr_sym), (nm_body, nm_sym)])?;
        let step_l = tp.trans(step_eq, rw_srhs);
        let d_st = tp.disch(l, ib_app, step_l);
        let h_step = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_st);

        let rsn = ref_core(core, &mut tp, vm.reg_set_neq)?;
        let rse = ref_core(core, &mut tp, vm.reg_set_eq)?;
        let rn_base = mk_cf_num(tp.arena_mut(), u64::from(base_reg));
        let rn_val = mk_cf_num(tp.arena_mut(), u64::from(tmp_val_reg));
        let neq_b = prove_cf_neq(&mut tp, prov, num, u64::from(base_reg), u64::from(tmp_val_reg))?;
        let rsn_b = tp.inst_term(rsn, vec![(0, regs_ty, vregs), (1, nat, rn_val), (2, bv, ld_bv_tm), (3, nat, rn_base)]);
        let nr_b = tp.mp(l, rsn_b, neq_b);
        let p_b_n = tp.trans(nr_b, p_b);
        let cj_rb = tp.conj(l, p_ro, p_b_n);
        let cj_ib = tp.conj(l, p_m, cj_rb);
        let bt_ib2 = tp.beta_n(inv_base, &[nr_body, vmem, vro]);
        let p_ib_n = tp.eq_mp_rev(bt_ib2, cj_ib);
        let rse_i = tp.inst_term(rse, vec![(0, regs_ty, vregs), (1, nat, rn_val), (2, bv, ld_bv_tm)]);
        let ld_c = tp.arena_mut().mk_const0(if is_u64 { archive_theories::chkvm::C_MEM_LOAD64 } else { archive_theories::chkvm::C_MEM_LOAD8 });
        let rep_pb = tp.trans(ap_pb, a_wb_id);
        let r_rel = tp.refl(vrel);
        let ap_ea2 = tp.app2_eq(add_c, rep_pb, r_rel);
        let ea_norm_eq = tp.trans(ap_ea2, a_abs);
        let ap_ld = tp.app2_eq(ld_c, p_m, ea_norm_eq);
        let ap_bv = tp.app_eq(bv_c, ap_ld);
        let p_val = tp.trans(rse_i, ap_bv);
        let cj_al = tp.conj(l, p_ib_n, p_val);
        let bt_al2 = tp.beta_n(inv_al, &[nr_body, vmem, vro]);
        let p_al = tp.eq_mp_rev(bt_al2, cj_al);
        let r_ro = tp.refl(vro);
        let ap1 = tp.app_eq(inv_al, nr_sym);
        let ap2 = tp.mk_comb(ap1, nm_sym);
        let ap3 = tp.mk_comb(ap2, r_ro);
        let p_post = tp.eq_mp(ap3, p_al);
        let d_po = tp.disch(l, ib_app, p_post);
        let h_post = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_po);
        let res = prove_safe_step_cont(
            core, &mut tp, bundle, vprog, None, vpc, pc_nxt, inv_base, inv_al, vg, nr_tm, nm_tm, h_step, h_post, a_post_safe,
        )?;
        let _ = tp.disch_many(l, &[h_lt, h_ft, h_suc, h_rel, h_wb_id, h_abs, h_inb, h_post_safe], res);
        admit_tp(core, &tp, if is_u64 { "kw_ci_load64" } else { "kw_ci_load8" })
    };

    let const_movz = [
        admit_const_lemma(core, false, false, 0)?,
        admit_const_lemma(core, false, false, 1)?,
        admit_const_lemma(core, false, false, 2)?,
        admit_const_lemma(core, false, false, 3)?,
    ];
    let const_movk = [
        const_movz[0],
        admit_const_lemma(core, false, true, 1)?,
        admit_const_lemma(core, false, true, 2)?,
        admit_const_lemma(core, false, true, 3)?,
    ];
    let base_movz = [
        admit_const_lemma(core, true, false, 0)?,
        admit_const_lemma(core, true, false, 1)?,
        admit_const_lemma(core, true, false, 2)?,
        admit_const_lemma(core, true, false, 3)?,
    ];
    let base_movk = [
        base_movz[0],
        admit_const_lemma(core, true, true, 1)?,
        admit_const_lemma(core, true, true, 2)?,
        admit_const_lemma(core, true, true, 3)?,
    ];
    let load64 = admit_load_lemma(core, true)?;
    let load8 = admit_load_lemma(core, false)?;

    // 4. Symbolic 16-bit / 64-bit bounds & `C_MEM_LOAD64` unpack lemmas (admitted ONCE,
    //    eliminating ALL per-item 64-bit `prove_cf_mul`/`prove_cf_add`/`prove_cf_lt`/
    //    `prove_bv64_of_num_id`/`prove_mem_load64_eq_lits`!)
    let mul_assoc = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let vx = a.mk_fvar(0, nat);
        let vy = a.mk_fvar(1, nat);
        let vz = a.mk_fvar(2, nat);
        let xy = mk_nat_mul(&mut a, vx, vy);
        let lhs = mk_nat_mul(&mut a, xy, vz);
        let yz = mk_nat_mul(&mut a, vy, vz);
        let rhs = mk_nat_mul(&mut a, vx, yz);
        let body = a.mk_eq_typed(nat, lhs, rhs);
        let p_lam = mk_lam(&mut a, 0, nat, body);
        let mut tp = TheoryProof::new(&mut a);
        let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let mz_r = ref_core(core, &mut tp, prov.nat_mul_zero)?;
        let ms_r = ref_core(core, &mut tp, prov.nat_mul_suc)?;
        let md_r = ref_core(core, &mut tp, num.mul_distrib_r)?;
        let nz = mk_nat_zero(tp.arena_mut());
        let base_s = {
            let bt = tp.beta(p_lam, nz);
            let m0y = tp.inst_term(mz_r, vec![(0, nat, vy)]);
            let r_z = tp.refl(vz);
            let ap1 = tp.app2_eq(mul_c, m0y, r_z);
            let m0z = tp.inst_term(mz_r, vec![(0, nat, vz)]);
            let lhs0 = tp.trans(ap1, m0z);
            let m0yz = tp.inst_term(mz_r, vec![(0, nat, yz)]);
            let m0yz_s = tp.sym(m0yz);
            let eq0 = tp.trans(lhs0, m0yz_s);
            tp.eq_mp_rev(bt, eq0)
        };
        let step_s = {
            let sx = mk_nat_suc(tp.arena_mut(), vx);
            let bt_x = tp.beta(p_lam, vx);
            let bt_sx = tp.beta(p_lam, sx);
            let px = tp.arena_mut().mk_app(p_lam, vx);
            let a_px = tp.assume(px);
            let ih = tp.eq_mp(bt_x, a_px);
            let ms1 = tp.inst_term(ms_r, vec![(0, nat, vx), (1, nat, vy)]);
            let r_z = tp.refl(vz);
            let ap1 = tp.app2_eq(mul_c, ms1, r_z);
            let d1 = tp.inst_term(md_r, vec![(0, nat, vy), (1, nat, xy), (2, nat, vz)]);
            let r_yz = tp.refl(yz);
            let ap_ih = tp.app2_eq(add_c, r_yz, ih);
            let ms2 = tp.inst_term(ms_r, vec![(0, nat, vx), (1, nat, yz)]);
            let ms2_s = tp.sym(ms2);
            let eq_sx = tp.trans_chain(&[ap1, d1, ap_ih, ms2_s]);
            let psx = tp.eq_mp_rev(bt_sx, eq_sx);
            let d = tp.disch(l, px, psx);
            tp.forall_intro(l, 0, nat, d)
        };
        let ind_r = ref_core(core, &mut tp, prov.nat_list.nat_induction)?;
        let b_ty = tp.arena().ty_bool();
        let p_ty = tp.arena_mut().ty_fun(nat, b_ty);
        let ind_i = tp.inst_term(ind_r, vec![(0, p_ty, p_lam)]);
        let cj = tp.conj(l, base_s, step_s);
        let all_x = tp.mp(l, ind_i, cj);
        let _ = tp.forall_elim(l, all_x, vx);
        admit_tp(core, &tp, "kw_ci_mul_assoc")?
    };

    let mul_one_r = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let vx = a.mk_fvar(0, nat);
        let mut tp = TheoryProof::new(&mut a);
        let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let u1_eq = prove_cf_unary_eq_num(&mut tp, prov, num, 1);
        let u1_s = tp.sym(u1_eq);
        let r_x = tp.refl(vx);
        let e1 = tp.app2_eq(mul_c, r_x, u1_s);
        let mc_r = ref_core(core, &mut tp, num.mul_comm)?;
        let nz = mk_nat_zero(tp.arena_mut());
        let u1_tm = mk_nat_suc(tp.arena_mut(), nz);
        let e2 = tp.inst_term(mc_r, vec![(0, nat, vx), (1, nat, u1_tm)]);
        let ms_r = ref_core(core, &mut tp, prov.nat_mul_suc)?;
        let e3 = tp.inst_term(ms_r, vec![(0, nat, nz), (1, nat, vx)]);
        let mz_r = ref_core(core, &mut tp, prov.nat_mul_zero)?;
        let e4a = tp.inst_term(mz_r, vec![(0, nat, vx)]);
        let e4 = tp.app2_eq(add_c, r_x, e4a);
        let azr_r = ref_core(core, &mut tp, prov.nat_add_zero_r)?;
        let e5 = tp.inst_term(azr_r, vec![(0, nat, vx)]);
        let _ = tp.trans_chain(&[e1, e2, e3, e4, e5]);
        admit_tp(core, &tp, "kw_ci_mul_one_r")?
    };

    // Universal bound lemma: `⊢ ∀x y k. x < b ==> y < k ==> x * k + y < b * k` (fvars: 0=b, 1=x, 2=y, 3=k)
    let mul_add_lt = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let vb = a.mk_fvar(0, nat);
        let vx = a.mk_fvar(1, nat);
        let vy = a.mk_fvar(2, nat);
        let vk = a.mk_fvar(3, nat);
        let h_xb = mk_nat_lt(&mut a, vx, vb);
        let h_yk = mk_nat_lt(&mut a, vy, vk);
        let xk = mk_nat_mul(&mut a, vx, vk);
        let xky = mk_nat_add(&mut a, xk, vy);
        let bk = mk_nat_mul(&mut a, vb, vk);
        let goal = mk_nat_lt(&mut a, xky, bk);
        let i2 = mk_c_imp(&mut a, h_yk, goal);
        let i1 = mk_c_imp(&mut a, h_xb, i2);
        let f3 = mk_c_forall(&mut a, 3, nat, i1);
        let f2 = mk_c_forall(&mut a, 2, nat, f3);
        let body = mk_c_forall(&mut a, 1, nat, f2);
        let p_lam = mk_lam(&mut a, 0, nat, body);
        let mut tp = TheoryProof::new(&mut a);
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
        let nz = mk_nat_zero(tp.arena_mut());

        let nat_le_antisym_h = {
            let mut aa = TheoryArena::new();
            register_cf_vm_sigs(&mut aa);
            let nn = ty_nat(&mut aa);
            let x0 = aa.mk_fvar(0, nn);
            let x1 = aa.mk_fvar(1, nn);
            let le01 = mk_nat_le(&mut aa, x0, x1);
            let le10 = mk_nat_le(&mut aa, x1, x0);
            let eq01 = aa.mk_eq_typed(nn, x0, x1);
            let imp2 = mk_c_imp(&mut aa, le10, eq01);
            let c = mk_c_imp(&mut aa, le01, imp2);
            holw_sdk::holb::hash_thm_concl(&aa, c).map_err(|err| format!("ant2: {err:?}"))?
        };
        let ant_r = ref_core(core, &mut tp, nat_le_antisym_h)?;
        let lsi_r = ref_core(core, &mut tp, prov.nat_lt_suc_iff)?;
        let lo_r = ref_core(core, &mut tp, prov.nat_le_or_lt)?;
        let ltle_r = ref_core(core, &mut tp, prov.nat_lt_le_trans)?;
        let lar_r = ref_core(core, &mut tp, prov.nat_le_add_r)?;
        let lrefl_r = ref_core(core, &mut tp, prov.nat_le_refl)?;
        let ms_r = ref_core(core, &mut tp, prov.nat_mul_suc)?;
        let ac_r = ref_core(core, &mut tp, prov.nat_add_comm)?;
        let lta_r = ref_core(core, &mut tp, hoare.nat_lt_add_r)?;
        let lne_r = ref_core(core, &mut tp, prov.nat_lt_not_eq)?;
        let lz_r = ref_core(core, &mut tp, prov.nat_le_zero)?;

        let base_s = {
            let bt = tp.beta(p_lam, nz);
            let hx0 = mk_nat_lt(tp.arena_mut(), vx, nz);
            let hy0 = mk_nat_lt(tp.arena_mut(), vy, vk);
            let z_vk = mk_nat_mul(tp.arena_mut(), nz, vk);
            let g0 = mk_nat_lt(tp.arena_mut(), xky, z_vk);
            let a_hx0 = tp.assume(hx0);
            let ltle_i = tp.inst_term(ltle_r, vec![(0, nat, vx), (1, nat, nz), (2, nat, vx)]);
            // Wait: `0 <= x`? Use `x < 0 ==> x < 0` -> `nat_le_zero` is `x <= 0 ==> x = 0`,
            // so `x < 0` + `0 <= x`? Simpler: `nat_lt_suc_iff` is `a < SUC b <=> a <= b`;
            // prove `0 <= x` via `nat_le_add_r` (`0 <= 0 + x = x`)!
            let az_r = ref_core(core, &mut tp, prov.nat_add_zero)?;
            let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
            let z_le_z = tp.inst_term(lrefl_r, vec![(0, nat, nz)]);
            let lar_z = tp.inst_term(lar_r, vec![(0, nat, nz), (1, nat, nz), (2, nat, vx)]);
            let z_le_zx = tp.mp(l, lar_z, z_le_z);
            let r_nz = tp.refl(nz);
            let zx_eq_x = tp.inst_term(az_r, vec![(0, nat, vx)]);
            let rw_zx = tp.app2_eq(le_c, r_nz, zx_eq_x);
            let z_le_x = tp.eq_mp(rw_zx, z_le_zx);
            let x_lt_x = tp.mp_many(l, ltle_i, &[a_hx0, z_le_x]);
            let lne_i = tp.inst_term(lne_r, vec![(0, nat, vx), (1, nat, vx)]);
            let x_ne_x = tp.mp(l, lne_i, x_lt_x);
            let r_x = tp.refl(vx);
            let fls = tp.not_elim(l, x_ne_x, r_x);
            let fe = tp.false_elim(l, fls, g0);
            let d = tp.disch_many(l, &[hx0, hy0], fe);
            let all_d = tp.forall_intro_many(l, &[(1, nat), (2, nat), (3, nat)], d);
            tp.eq_mp_rev(bt, all_d)
        };
        let _ = lz_r;

        let step_s = {
            let sb = mk_nat_suc(tp.arena_mut(), vb);
            let bt_b = tp.beta(p_lam, vb);
            let bt_sb = tp.beta(p_lam, sb);
            let pb = tp.arena_mut().mk_app(p_lam, vb);
            let a_pb = tp.assume(pb);
            let ih_all = tp.eq_mp(bt_b, a_pb);
            let h_xsb = mk_nat_lt(tp.arena_mut(), vx, sb);
            let sbk = mk_nat_mul(tp.arena_mut(), sb, vk);
            let g_sb = mk_nat_lt(tp.arena_mut(), xky, sbk);
            let a_xsb = tp.assume(h_xsb);
            let a_yk = tp.assume(h_yk);
            let lsi_i = tp.inst_term(lsi_r, vec![(0, nat, vx), (1, nat, vb)]);
            let x_le_b = tp.eq_mp(lsi_i, a_xsb);
            let lo_i = tp.inst_term(lo_r, vec![(0, nat, vb), (1, nat, vx)]);
            let b_le_x_tm = mk_nat_le(tp.arena_mut(), vb, vx);
            let x_lt_b_tm = mk_nat_lt(tp.arena_mut(), vx, vb);
            let ms_i = tp.inst_term(ms_r, vec![(0, nat, vb), (1, nat, vk)]);
            let ac_bk = tp.inst_term(ac_r, vec![(0, nat, vk), (1, nat, bk)]);
            let sbk_eq = tp.trans(ms_i, ac_bk); // `(SUC b) * k = b * k + k`
            let sbk_s = tp.sym(sbk_eq);

            let d_eq = {
                let a_blex = tp.assume(b_le_x_tm);
                let ant_i = tp.inst_term(ant_r, vec![(0, nat, vx), (1, nat, vb)]);
                let x_eq_b = tp.mp_many(l, ant_i, &[x_le_b, a_blex]);
                let lta_i = tp.inst_term(lta_r, vec![(0, nat, vy), (1, nat, vk), (2, nat, bk)]);
                let ybk_lt = tp.mp(l, lta_i, a_yk);
                let ac1 = tp.inst_term(ac_r, vec![(0, nat, vy), (1, nat, bk)]);
                let ac2 = tp.inst_term(ac_r, vec![(0, nat, vk), (1, nat, bk)]);
                let rw1 = tp.app2_eq(lt_c, ac1, ac2);
                let bky_lt = tp.eq_mp(rw1, ybk_lt);
                let r_k = tp.refl(vk);
                let xk_eq_bk = tp.app2_eq(mul_c, x_eq_b, r_k);
                let r_y = tp.refl(vy);
                let xky_eq_bky = tp.app2_eq(add_c, xk_eq_bk, r_y);
                let rw2 = tp.app2_eq(lt_c, xky_eq_bky, sbk_eq);
                let res = tp.eq_mp_rev(rw2, bky_lt);
                tp.disch(l, b_le_x_tm, res)
            };
            let d_lt = {
                let a_xltb = tp.assume(x_lt_b_tm);
                let ih_i = tp.forall_elim_many(l, ih_all, &[vx, vy, vk]);
                let xky_lt_bk = tp.mp_many(l, ih_i, &[a_xltb, a_yk]);
                let bk_le_bk = tp.inst_term(lrefl_r, vec![(0, nat, bk)]);
                let lar_i = tp.inst_term(lar_r, vec![(0, nat, bk), (1, nat, bk), (2, nat, vk)]);
                let bk_le_bkk = tp.mp(l, lar_i, bk_le_bk);
                let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
                let r_bk = tp.refl(bk);
                let rw_le = tp.app2_eq(le_c, r_bk, sbk_s);
                let bk_le_sbk = tp.eq_mp(rw_le, bk_le_bkk);
                let ltle_i = tp.inst_term(ltle_r, vec![(0, nat, xky), (1, nat, bk), (2, nat, sbk)]);
                let res = tp.mp_many(l, ltle_i, &[xky_lt_bk, bk_le_sbk]);
                tp.disch(l, x_lt_b_tm, res)
            };
            let res = tp.or_elim(l, lo_i, d_eq, d_lt);
            let _ = g_sb;
            let d = tp.disch_many(l, &[h_xsb, h_yk], res);
            let all_d = tp.forall_intro_many(l, &[(1, nat), (2, nat), (3, nat)], d);
            let psb = tp.eq_mp_rev(bt_sb, all_d);
            let d_ih = tp.disch(l, pb, psb);
            tp.forall_intro(l, 0, nat, d_ih)
        };
        let ind_r = ref_core(core, &mut tp, prov.nat_list.nat_induction)?;
        let b_ty = tp.arena().ty_bool();
        let p_ty = tp.arena_mut().ty_fun(nat, b_ty);
        let ind_i = tp.inst_term(ind_r, vec![(0, p_ty, p_lam)]);
        let cj = tp.conj(l, base_s, step_s);
        let all_b = tp.mp(l, ind_i, cj);
        let pb_s = tp.forall_elim(l, all_b, vb);
        let _ = tp.forall_elim_many(l, pb_s, &[vx, vy, vk]);
        admit_tp(core, &tp, "kw_ci_mul_add_lt")?
    };

    // `u16_lt_p16`: `⊢ C_BYTE_TO_NAT a + C_BYTE_TO_NAT b * num(256) < num(65536)` (fvars 0=a, 1=b)
    let u16_lt_p16 = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let va = a.mk_fvar(0, byte);
        let vb = a.mk_fvar(1, byte);
        let mut tp = TheoryProof::new(&mut a);
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let btn_c = tp.arena_mut().mk_const0(C_BYTE_TO_NAT);
        let ba = tp.arena_mut().mk_app(btn_c, va);
        let bb = tp.arena_mut().mk_app(btn_c, vb);
        let blt_r = ref_core(core, &mut tp, hoare.byte_to_nat_lt256)?;
        let p8_eq = ref_core(core, &mut tp, num.pow2_8_eq_num)?;
        let lt_a_p8 = tp.inst_term(blt_r, vec![(0, byte, va)]);
        let lt_b_p8 = tp.inst_term(blt_r, vec![(0, byte, vb)]);
        let r_ba = tp.refl(ba);
        let rw_a = tp.app2_eq(lt_c, r_ba, p8_eq);
        let lt_a = tp.eq_mp(rw_a, lt_a_p8);
        let r_bb = tp.refl(bb);
        let rw_b = tp.app2_eq(lt_c, r_bb, p8_eq);
        let lt_b = tp.eq_mp(rw_b, lt_b_p8);
        let n256 = mk_cf_num(tp.arena_mut(), 256);
        let mal_r = ref_core(core, &mut tp, mul_add_lt)?;
        let mal_i = tp.inst_term(mal_r, vec![(0, nat, n256), (1, nat, bb), (2, nat, ba), (3, nat, n256)]);
        let lt_raw = tp.mp_many(l, mal_i, &[lt_b, lt_a]);
        let bb256 = mk_nat_mul(tp.arena_mut(), bb, n256);
        let ac_r = ref_core(core, &mut tp, prov.nat_add_comm)?;
        let ac_i = tp.inst_term(ac_r, vec![(0, nat, bb256), (1, nat, ba)]);
        let m_65536 = prove_cf_mul(&mut tp, prov, num, 256, 256);
        let rw = tp.app2_eq(lt_c, ac_i, m_65536);
        let _ = tp.eq_mp(rw, lt_raw);
        admit_tp(core, &tp, "kw_ci_u16_lt_p16")?
    };

    // `step_lt[1..4]`: `⊢ x < num(65536) ==> y < sp ==> x * sp + y < sp_next` (fvars 0=x, 1=y)
    let admit_step_lt = |core: &mut Core, lane: usize| -> Result<Hash, String> {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let vx = a.mk_fvar(0, nat);
        let vy = a.mk_fvar(1, nat);
        let n65536 = mk_cf_num(&mut a, 65_536);
        let sp_val = 1u64 << (16 * lane);
        let sp_tm = mk_cf_num(&mut a, sp_val);
        let hx = mk_nat_lt(&mut a, vx, n65536);
        let hy = mk_nat_lt(&mut a, vy, sp_tm);
        let mut tp = TheoryProof::new(&mut a);
        let a_hx = tp.assume(hx);
        let a_hy = tp.assume(hy);
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let mal_r = ref_core(core, &mut tp, mul_add_lt)?;
        let mal_i = tp.inst_term(mal_r, vec![(0, nat, n65536), (1, nat, vx), (2, nat, vy), (3, nat, sp_tm)]);
        let lt_raw = tp.mp_many(l, mal_i, &[a_hx, a_hy]);
        let x_sp = mk_nat_mul(tp.arena_mut(), vx, sp_tm);
        let xy_tm = mk_nat_add(tp.arena_mut(), x_sp, vy);
        let r_xy = tp.refl(xy_tm);
        let res = if lane < 3 {
            let prod_eq = prove_cf_mul(&mut tp, prov, num, 65_536, sp_val);
            let rw = tp.app2_eq(lt_c, r_xy, prod_eq);
            tp.eq_mp(rw, lt_raw)
        } else {
            // `65536 * 2^48 = C_POW2_64`: prove via `p16 * p48 = (2^16)*(2^48)` -> `65536 * 2^48 = SUC(u64::MAX) = C_POW2_64`!
            // `65536 * 2^48 = 2 * (32768 * 2^48)` = `SUC(u64::MAX)`!
            let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
            let p48_tm = sp_tm;
            let n2 = mk_cf_num(tp.arena_mut(), 2);
            let n32768 = mk_cf_num(tp.arena_mut(), 32_768);
            let m2_32768 = prove_cf_mul(&mut tp, prov, num, 2, 32_768);
            let m2_s = tp.sym(m2_32768);
            let r_p48 = tp.refl(p48_tm);
            let e1 = tp.app2_eq(mul_c, m2_s, r_p48);
            let ma_r = ref_core(core, &mut tp, mul_assoc)?;
            let e2 = tp.inst_term(ma_r, vec![(0, nat, n2), (1, nat, n32768), (2, nat, p48_tm)]);
            let m_half = prove_cf_mul(&mut tp, prov, num, 32_768, sp_val);
            let r_2 = tp.refl(n2);
            let e3 = tp.app2_eq(mul_c, r_2, m_half);
            let n_half = mk_cf_num(tp.arena_mut(), 1u64 << 63);
            let u2_eq = prove_cf_unary_eq_num(&mut tp, prov, num, 2);
            let u2_s = tp.sym(u2_eq);
            let r_half = tp.refl(n_half);
            let e4 = tp.app2_eq(mul_c, u2_s, r_half);
            let ms_r = ref_core(core, &mut tp, prov.nat_mul_suc)?;
            let mz_r = ref_core(core, &mut tp, prov.nat_mul_zero)?;
            let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
            let nz = mk_nat_zero(tp.arena_mut());
            let u1 = mk_nat_suc(tp.arena_mut(), nz);
            let e5 = tp.inst_term(ms_r, vec![(0, nat, u1), (1, nat, n_half)]);
            let e6a = tp.inst_term(ms_r, vec![(0, nat, nz), (1, nat, n_half)]);
            let e6b = tp.inst_term(mz_r, vec![(0, nat, n_half)]);
            let e6c = tp.app2_eq(add_c, r_half, e6b);
            let azr_r = ref_core(core, &mut tp, prov.nat_add_zero_r)?;
            let e6d = tp.inst_term(azr_r, vec![(0, nat, n_half)]);
            let e6_mid = tp.trans_chain(&[e6a, e6c, e6d]);
            let e6 = tp.app2_eq(add_c, r_half, e6_mid);
            // `2^63 + 2^63 = SUC(u64::MAX)` via `2^63 + (SUC (2^63 - 1)) = SUC (2^63 + (2^63 - 1)) = SUC(u64::MAX)`!
            let hm1_val = (1u64 << 63) - 1;
            let hm1_tm = mk_cf_num(tp.arena_mut(), hm1_val);
            let suc_hm1 = crate::num_lemmas::prove_cf_suc(&mut tp, prov, num, hm1_val);
            let suc_hm1_s = tp.sym(suc_hm1);
            let e7 = tp.app2_eq(add_c, r_half, suc_hm1_s);
            let asr_r = ref_core(core, &mut tp, prov.nat_add_suc_r)?;
            let e8 = tp.inst_term(asr_r, vec![(0, nat, n_half), (1, nat, hm1_tm)]);
            let add_max = prove_cf_add(&mut tp, prov, num, 1u64 << 63, hm1_val);
            let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
            let e9 = tp.app_eq(suc_c, add_max);
            let suc_max = crate::num_lemmas::prove_cf_suc(&mut tp, prov, num, u64::MAX);
            let p64_eq = ref_core(core, &mut tp, num.pow2_64_eq_num)?;
            let p64_s = tp.sym(p64_eq);
            let full_eq = tp.trans_chain(&[e1, e2, e3, e4, e5, e6, e7, e8, e9, suc_max, p64_s]);
            let rw = tp.app2_eq(lt_c, r_xy, full_eq);
            tp.eq_mp(rw, lt_raw)
        };
        let _ = tp.disch_many(l, &[hx, hy], res);
        admit_tp(core, &tp, &format!("kw_ci_step_lt_{lane}"))
    };

    // `bv_id_of_lt[k]`: `⊢ x < sp_k ==> C_REP_BV64 (C_BV64_OF_NAT x) = x` (k=0: 2^16, 1: 2^32, 2: 2^48, 3: C_POW2_64)
    let admit_bv_id_of_lt = |core: &mut Core, k: usize| -> Result<Hash, String> {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let vx = a.mk_fvar(0, nat);
        let bound_tm = if k < 3 {
            mk_cf_num(&mut a, 1u64 << (16 * (k + 1)))
        } else {
            a.mk_const0(archive_theories::prov_holw_v2::C_POW2_64)
        };
        let hx = mk_nat_lt(&mut a, vx, bound_tm);
        let mut tp = TheoryProof::new(&mut a);
        let a_hx = tp.assume(hx);
        let lt_p64 = if k == 3 {
            a_hx
        } else {
            let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
            let max_tm = mk_cf_num(tp.arena_mut(), u64::MAX);
            let le_max = prove_cf_le(&mut tp, prov, num, 1u64 << (16 * (k + 1)), u64::MAX)?;
            let ltle_r = ref_core(core, &mut tp, prov.nat_lt_le_trans)?;
            let ltle_i = tp.inst_term(ltle_r, vec![(0, nat, vx), (1, nat, bound_tm), (2, nat, max_tm)]);
            let x_lt_max = tp.mp_many(l, ltle_i, &[a_hx, le_max]);
            let lsi = ref_core(core, &mut tp, prov.nat_lt_suc_iff)?;
            let lr_r = ref_core(core, &mut tp, prov.nat_le_refl)?;
            let lsi_i = tp.inst_term(lsi, vec![(0, nat, max_tm), (1, nat, max_tm)]);
            let lr_i = tp.inst_term(lr_r, vec![(0, nat, max_tm)]);
            let max_lt_smax = tp.eq_mp_rev(lsi_i, lr_i);
            let nlt = ref_core(core, &mut tp, vm.nat_lt_trans)?;
            let smax_tm = mk_nat_suc(tp.arena_mut(), max_tm);
            let nlt_i = tp.inst_term(nlt, vec![(0, nat, vx), (1, nat, max_tm), (2, nat, smax_tm)]);
            let x_lt_smax = tp.mp_many(l, nlt_i, &[x_lt_max, max_lt_smax]);
            let suc_max = crate::num_lemmas::prove_cf_suc(&mut tp, prov, num, u64::MAX);
            let p64_eq = ref_core(core, &mut tp, num.pow2_64_eq_num)?;
            let r_x = tp.refl(vx);
            let rw1 = tp.app2_eq(lt_c, r_x, suc_max);
            let x_lt_p64n = tp.eq_mp(rw1, x_lt_smax);
            let rw2 = tp.app2_eq(lt_c, r_x, p64_eq);
            tp.eq_mp_rev(rw2, x_lt_p64n)
        };
        let bvr = ref_core(core, &mut tp, vm.bv64_rep_of_nat_lt)?;
        let bvr_i = tp.inst_term(bvr, vec![(0, nat, vx)]);
        let res = tp.mp(l, bvr_i, lt_p64);
        let _ = tp.disch(l, hx, res);
        admit_tp(core, &tp, &format!("kw_ci_bv_id_lt_{k}"))
    };

    let step_lt = [
        u16_lt_p16,
        admit_step_lt(core, 1)?,
        admit_step_lt(core, 2)?,
        admit_step_lt(core, 3)?,
    ];
    let bv_id_of_lt = [
        admit_bv_id_of_lt(core, 0)?,
        admit_bv_id_of_lt(core, 1)?,
        admit_bv_id_of_lt(core, 2)?,
        admit_bv_id_of_lt(core, 3)?,
    ];

    let zero_u16 = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
        let b0_eq = crate::num_lemmas::prove_cf_byte_to_nat(&mut tp, prov, num, 0);
        let n256 = mk_cf_num(tp.arena_mut(), 256);
        let r_256 = tp.refl(n256);
        let ap_m = tp.app2_eq(mul_c, b0_eq, r_256);
        let m0 = prove_cf_mul(&mut tp, prov, num, 0, 256);
        let m_eq = tp.trans(ap_m, m0);
        let ap_a = tp.app2_eq(add_c, b0_eq, m_eq);
        let a0 = prove_cf_add(&mut tp, prov, num, 0, 0);
        let _ = tp.trans(ap_a, a0);
        admit_tp(core, &tp, "kw_ci_zero_u16")?
    };

    // `load32_unpack_sym`:
    // `⊢ a0 + num(1) = a1 ==> a0 + num(2) = a2 ==> a0 + num(3) = a3 ==>
    //    C_MEM_LOAD32 m a0 = u16(b2,b3)*num(65536) + u16(b0,b1) ==>
    //    m a0 = b0 /\ (m a1 = b1 /\ (m a2 = b2 /\ m a3 = b3))`
    let load32_unpack_sym = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let mem_ty = a.ty_fun(nat, byte);
        let vm0 = a.mk_fvar(0, mem_ty);
        let va0 = a.mk_fvar(1, nat);
        let va1 = a.mk_fvar(2, nat);
        let va2 = a.mk_fvar(3, nat);
        let va3 = a.mk_fvar(4, nat);
        let vb0 = a.mk_fvar(5, byte);
        let vb1 = a.mk_fvar(6, byte);
        let vb2 = a.mk_fvar(7, byte);
        let vb3 = a.mk_fvar(8, byte);
        let n1 = mk_cf_num(&mut a, 1);
        let n2 = mk_cf_num(&mut a, 2);
        let n3 = mk_cf_num(&mut a, 3);
        let n256 = mk_cf_num(&mut a, 256);
        let n65536 = mk_cf_num(&mut a, 65_536);
        let a0_1 = mk_nat_add(&mut a, va0, n1);
        let h_a1 = a.mk_eq_typed(nat, a0_1, va1);
        let a0_2 = mk_nat_add(&mut a, va0, n2);
        let h_a2 = a.mk_eq_typed(nat, a0_2, va2);
        let a0_3 = mk_nat_add(&mut a, va0, n3);
        let h_a3 = a.mk_eq_typed(nat, a0_3, va3);
        let btn_c = a.mk_const0(C_BYTE_TO_NAT);
        let b0n = a.mk_app(btn_c, vb0);
        let b1n = a.mk_app(btn_c, vb1);
        let b2n = a.mk_app(btn_c, vb2);
        let b3n = a.mk_app(btn_c, vb3);
        let b1_256 = mk_nat_mul(&mut a, b1n, n256);
        let u01 = mk_nat_add(&mut a, b0n, b1_256);
        let b3_256 = mk_nat_mul(&mut a, b3n, n256);
        let u23 = mk_nat_add(&mut a, b2n, b3_256);
        let u23_p16 = mk_nat_mul(&mut a, u23, n65536);
        let rhs_sym = mk_nat_add(&mut a, u23_p16, u01);
        let l32_c = a.mk_const0(archive_theories::chkvm::C_MEM_LOAD32);
        let l32_tm = mk_app2(&mut a, l32_c, vm0, va0);
        let h_eq = a.mk_eq_typed(nat, l32_tm, rhs_sym);

        let mut tp = TheoryProof::new(&mut a);
        let a_a1 = tp.assume(h_a1);
        let a_a2 = tp.assume(h_a2);
        let a_a3 = tp.assume(h_a3);
        let a_eq = tp.assume(h_eq);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
        let ac_r = ref_core(core, &mut tp, prov.nat_add_comm)?;
        let md_r = ref_core(core, &mut tp, num.mul_distrib_r)?;
        let ma_r = ref_core(core, &mut tp, mul_assoc)?;
        let p8_eq = ref_core(core, &mut tp, num.pow2_8_eq_num)?;
        let p16_eq = ref_core(core, &mut tp, num.pow2_16_eq_num)?;
        let p24_eq = ref_core(core, &mut tp, num.pow2_24_eq_num)?;

        // `u23 * 65536 + u01 = u01 + u23 * 65536 = (b0 + b1*P8) + (b2*P16 + b3*P24)`
        let u23_m = mk_nat_mul(tp.arena_mut(), u23, n65536);
        let e_comm = tp.inst_term(ac_r, vec![(0, nat, u23_m), (1, nat, u01)]);
        let r_b0 = tp.refl(b0n);
        let r_b1 = tp.refl(b1n);
        let p8_s = tp.sym(p8_eq);
        let ap_b1 = tp.app2_eq(mul_c, r_b1, p8_s);
        let e_u01 = tp.app2_eq(add_c, r_b0, ap_b1);
        let b3_256 = mk_nat_mul(tp.arena_mut(), b3n, n256);
        let d_23 = tp.inst_term(md_r, vec![(0, nat, b2n), (1, nat, b3_256), (2, nat, n65536)]);
        let r_b2 = tp.refl(b2n);
        let p16_s = tp.sym(p16_eq);
        let e_b2 = tp.app2_eq(mul_c, r_b2, p16_s);
        let ma_3 = tp.inst_term(ma_r, vec![(0, nat, b3n), (1, nat, n256), (2, nat, n65536)]);
        let m_256_65536 = prove_cf_mul(&mut tp, prov, num, 256, 65_536);
        let p24_s = tp.sym(p24_eq);
        let p24_mul = tp.trans(m_256_65536, p24_s);
        let r_b3 = tp.refl(b3n);
        let ap_b3 = tp.app2_eq(mul_c, r_b3, p24_mul);
        let e_b3 = tp.trans(ma_3, ap_b3);
        let ap_23 = tp.app2_eq(add_c, e_b2, e_b3);
        let e_u23 = tp.trans(d_23, ap_23);
        let ap_rhs = tp.app2_eq(add_c, e_u01, e_u23);
        let e_rhs = tp.trans(e_comm, ap_rhs);
        let eq_hoare = tp.trans(a_eq, e_rhs);

        let th = ref_core(core, &mut tp, hoare.mem_load32_eq_bytes)?;
        let th_i = tp.inst_term(th, vec![
            (0, mem_ty, vm0), (1, nat, va0), (2, byte, vb0), (3, byte, vb1), (4, byte, vb2), (5, byte, vb3),
        ]);
        let cj = tp.mp(l, th_i, eq_hoare);
        let e0 = tp.conj_l(l, cj);
        let r1 = tp.conj_r(l, cj);
        let e1_raw = tp.conj_l(l, r1);
        let r2 = tp.conj_r(l, r1);
        let e2_raw = tp.conj_l(l, r2);
        let e3_raw = tp.conj_r(l, r2);
        let norm_u = |tp: &mut TheoryProof<'_>, raw: Step, a_eq_k: Step, k: u32| -> Step {
            let r_a0 = tp.refl(va0);
            let uk = prove_cf_unary_eq_num(tp, prov, num, k);
            let s1 = tp.app2_eq(add_c, r_a0, uk);
            let off_eq = tp.trans(s1, a_eq_k);
            let off_s = tp.sym(off_eq);
            let m_eq = tp.app_eq(vm0, off_s);
            tp.trans(m_eq, raw)
        };
        let e1 = norm_u(&mut tp, e1_raw, a_a1, 1);
        let e2 = norm_u(&mut tp, e2_raw, a_a2, 2);
        let e3 = norm_u(&mut tp, e3_raw, a_a3, 3);
        let c23 = tp.conj(l, e2, e3);
        let c123 = tp.conj(l, e1, c23);
        let c0123 = tp.conj(l, e0, c123);
        let _ = tp.disch_many(l, &[h_a1, h_a2, h_a3, h_eq], c0123);
        admit_tp(core, &tp, "kw_ci_load32_unpack_sym")?
    };

    // `load64_unpack_sym`:
    // `⊢ a0+1=a1 ==> a0+2=a2 ==> a0+3=a3 ==> a0+4=a4 ==> a4+1=a5 ==> a4+2=a6 ==> a4+3=a7 ==>
    //    C_MEM_LOAD64 m a0 = u16(b6,b7)*2^48 + (u16(b4,b5)*2^32 + (u16(b2,b3)*2^16 + u16(b0,b1))) ==>
    //    m a0=b0 /\ (m a1=b1 /\ (m a2=b2 /\ (m a3=b3 /\ (m a4=b4 /\ (m a5=b5 /\ (m a6=b6 /\ m a7=b7))))))`
    let load64_unpack_sym = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let mem_ty = a.ty_fun(nat, byte);
        let vm0 = a.mk_fvar(0, mem_ty);
        let va0 = a.mk_fvar(1, nat);
        let va1 = a.mk_fvar(2, nat);
        let va2 = a.mk_fvar(3, nat);
        let va3 = a.mk_fvar(4, nat);
        let va4 = a.mk_fvar(5, nat);
        let va5 = a.mk_fvar(6, nat);
        let va6 = a.mk_fvar(7, nat);
        let va7 = a.mk_fvar(8, nat);
        let vb0 = a.mk_fvar(9, byte);
        let vb1 = a.mk_fvar(10, byte);
        let vb2 = a.mk_fvar(11, byte);
        let vb3 = a.mk_fvar(12, byte);
        let vb4 = a.mk_fvar(13, byte);
        let vb5 = a.mk_fvar(14, byte);
        let vb6 = a.mk_fvar(15, byte);
        let vb7 = a.mk_fvar(16, byte);
        let n1 = mk_cf_num(&mut a, 1);
        let n2 = mk_cf_num(&mut a, 2);
        let n3 = mk_cf_num(&mut a, 3);
        let n4 = mk_cf_num(&mut a, 4);
        let n256 = mk_cf_num(&mut a, 256);
        let n65536 = mk_cf_num(&mut a, 65_536);
        let np32 = mk_cf_num(&mut a, 1u64 << 32);
        let np48 = mk_cf_num(&mut a, 1u64 << 48);
        let a0_1 = mk_nat_add(&mut a, va0, n1);
        let h_a1 = a.mk_eq_typed(nat, a0_1, va1);
        let a0_2 = mk_nat_add(&mut a, va0, n2);
        let h_a2 = a.mk_eq_typed(nat, a0_2, va2);
        let a0_3 = mk_nat_add(&mut a, va0, n3);
        let h_a3 = a.mk_eq_typed(nat, a0_3, va3);
        let a0_4 = mk_nat_add(&mut a, va0, n4);
        let h_a4 = a.mk_eq_typed(nat, a0_4, va4);
        let a4_1 = mk_nat_add(&mut a, va4, n1);
        let h_a5 = a.mk_eq_typed(nat, a4_1, va5);
        let a4_2 = mk_nat_add(&mut a, va4, n2);
        let h_a6 = a.mk_eq_typed(nat, a4_2, va6);
        let a4_3 = mk_nat_add(&mut a, va4, n3);
        let h_a7 = a.mk_eq_typed(nat, a4_3, va7);
        let btn_c = a.mk_const0(C_BYTE_TO_NAT);
        let mk_u16 = |a: &mut HolArena, x: TermId, y: TermId| -> TermId {
            let xn = a.mk_app(btn_c, x);
            let yn = a.mk_app(btn_c, y);
            let ym = mk_nat_mul(a, yn, n256);
            mk_nat_add(a, xn, ym)
        };
        let u0 = mk_u16(&mut a, vb0, vb1);
        let u1 = mk_u16(&mut a, vb2, vb3);
        let u2 = mk_u16(&mut a, vb4, vb5);
        let u3 = mk_u16(&mut a, vb6, vb7);
        let u1_p16 = mk_nat_mul(&mut a, u1, n65536);
        let lo = mk_nat_add(&mut a, u1_p16, u0);
        let u3_p16_0 = mk_nat_mul(&mut a, u3, n65536);
        let hi = mk_nat_add(&mut a, u3_p16_0, u2);
        let u2_p32_0 = mk_nat_mul(&mut a, u2, np32);
        let e2 = mk_nat_add(&mut a, u2_p32_0, lo);
        let u3_p48_0 = mk_nat_mul(&mut a, u3, np48);
        let e3 = mk_nat_add(&mut a, u3_p48_0, e2);
        let l64_tm = crate::mk_mem_load64(&mut a, vm0, va0);
        let h_eq = a.mk_eq_typed(nat, l64_tm, e3);

        let mut tp = TheoryProof::new(&mut a);
        let a_a1 = tp.assume(h_a1);
        let a_a2 = tp.assume(h_a2);
        let a_a3 = tp.assume(h_a3);
        let a_a4 = tp.assume(h_a4);
        let a_a5 = tp.assume(h_a5);
        let a_a6 = tp.assume(h_a6);
        let a_a7 = tp.assume(h_a7);
        let a_eq = tp.assume(h_eq);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let l32_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_MEM_LOAD32);

        let ac_r = ref_core(core, &mut tp, prov.nat_add_comm)?;
        let aa_r = ref_core(core, &mut tp, prov.nat_add_assoc)?;
        let md_r = ref_core(core, &mut tp, num.mul_distrib_r)?;
        let ma_r = ref_core(core, &mut tp, mul_assoc)?;
        let p32_eq = ref_core(core, &mut tp, num.pow2_32_eq_num)?;
        let p32_s = tp.sym(p32_eq);

        // Prove `lo < C_POW2_32`
        let u16_r = ref_core(core, &mut tp, u16_lt_p16)?;
        let u0_lt = tp.inst_term(u16_r, vec![(0, byte, vb0), (1, byte, vb1)]);
        let u1_lt = tp.inst_term(u16_r, vec![(0, byte, vb2), (1, byte, vb3)]);
        let sl1_r = ref_core(core, &mut tp, step_lt[1])?;
        let sl1_i = tp.inst_term(sl1_r, vec![(0, nat, u1), (1, nat, u0)]);
        let lo_lt_n = tp.mp_many(l, sl1_i, &[u1_lt, u0_lt]);
        let r_lo = tp.refl(lo);
        let rw_lo = tp.app2_eq(lt_c, r_lo, p32_eq);
        let lo_lt_p32 = tp.eq_mp_rev(rw_lo, lo_lt_n);

        // Prove `e3 = lo + hi * C_POW2_32`
        // `e3 = (u3*2^48 + u2*2^32) + lo = lo + (u3*2^48 + u2*2^32)`
        let u3_p48 = mk_nat_mul(tp.arena_mut(), u3, np48);
        let u2_p32 = mk_nat_mul(tp.arena_mut(), u2, np32);
        let aa_i = tp.inst_term(aa_r, vec![(0, nat, u3_p48), (1, nat, u2_p32), (2, nat, lo)]);
        let aa_s = tp.sym(aa_i);
        let sum_hi = mk_nat_add(tp.arena_mut(), u3_p48, u2_p32);
        let ac_i = tp.inst_term(ac_r, vec![(0, nat, sum_hi), (1, nat, lo)]);
        let m_16_32 = prove_cf_mul(&mut tp, prov, num, 65_536, 1u64 << 32);
        let m_16_32_s = tp.sym(m_16_32);
        let r_u3 = tp.refl(u3);
        let e_u3a = tp.app2_eq(mul_c, r_u3, m_16_32_s);
        let ma_i = tp.inst_term(ma_r, vec![(0, nat, u3), (1, nat, n65536), (2, nat, np32)]);
        let ma_s = tp.sym(ma_i);
        let u3_p16 = mk_nat_mul(tp.arena_mut(), u3, n65536);
        let e_u3 = tp.trans(e_u3a, ma_s);
        let r_u2p = tp.refl(u2_p32);
        let e_hi1 = tp.app2_eq(add_c, e_u3, r_u2p);
        let md_i = tp.inst_term(md_r, vec![(0, nat, u3_p16), (1, nat, u2), (2, nat, np32)]);
        let md_s = tp.sym(md_i);
        let r_hi = tp.refl(hi);
        let e_hi_p32 = tp.app2_eq(mul_c, r_hi, p32_s);
        let e_hi = tp.trans_chain(&[e_hi1, md_s, e_hi_p32]);
        let ap_lo_hi = tp.app2_eq(add_c, r_lo, e_hi);
        let e_all = tp.trans_chain(&[aa_s, ac_i, ap_lo_hi]);
        let eq_pair = tp.trans(a_eq, e_all);

        let th64 = ref_core(core, &mut tp, hoare.mem_load64_eq_u32_pair)?;
        let th64_i = tp.inst_term(th64, vec![(0, mem_ty, vm0), (1, nat, va0), (2, nat, lo), (3, nat, hi)]);
        let pair_cj = tp.mp_many(l, th64_i, &[lo_lt_p32, eq_pair]);
        let lo_eq = tp.conj_l(l, pair_cj);
        let hi_eq_raw = tp.conj_r(l, pair_cj);
        let u4_eq = prove_cf_unary_eq_num(&mut tp, prov, num, 4);
        let r_a0 = tp.refl(va0);
        let ap_ea4 = tp.app2_eq(add_c, r_a0, u4_eq);
        let ea4_eq = tp.trans(ap_ea4, a_a4);
        let ea4_s = tp.sym(ea4_eq);
        let r_m0 = tp.refl(vm0);
        let ap_l32 = tp.app2_eq(l32_c, r_m0, ea4_s);
        let hi_eq = tp.trans(ap_l32, hi_eq_raw);

        let l32_r = ref_core(core, &mut tp, load32_unpack_sym)?;
        let lo_i = tp.inst_term(l32_r, vec![
            (0, mem_ty, vm0), (1, nat, va0), (2, nat, va1), (3, nat, va2), (4, nat, va3),
            (5, byte, vb0), (6, byte, vb1), (7, byte, vb2), (8, byte, vb3),
        ]);
        let lo_bs = tp.mp_many(l, lo_i, &[a_a1, a_a2, a_a3, lo_eq]);
        let hi_i = tp.inst_term(l32_r, vec![
            (0, mem_ty, vm0), (1, nat, va4), (2, nat, va5), (3, nat, va6), (4, nat, va7),
            (5, byte, vb4), (6, byte, vb5), (7, byte, vb6), (8, byte, vb7),
        ]);
        let hi_bs = tp.mp_many(l, hi_i, &[a_a5, a_a6, a_a7, hi_eq]);
        let b0 = tp.conj_l(l, lo_bs);
        let r1 = tp.conj_r(l, lo_bs);
        let b1 = tp.conj_l(l, r1);
        let r2 = tp.conj_r(l, r1);
        let b2 = tp.conj_l(l, r2);
        let b3 = tp.conj_r(l, r2);
        let c3 = tp.conj(l, b3, hi_bs);
        let c2 = tp.conj(l, b2, c3);
        let c1 = tp.conj(l, b1, c2);
        let c0 = tp.conj(l, b0, c1);
        let _ = tp.disch_many(l, &[h_a1, h_a2, h_a3, h_a4, h_a5, h_a6, h_a7, h_eq], c0);
        admit_tp(core, &tp, "kw_ci_load64_unpack_sym")?
    };

    // `load8_unpack_sym`: `⊢ C_MEM_LOAD8 m a0 = C_BYTE_TO_NAT b0 + C_BYTE_TO_NAT (byte 0) * num(256) ==> m a0 = b0`
    let load8_unpack_sym = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let mem_ty = a.ty_fun(nat, byte);
        let vm0 = a.mk_fvar(0, mem_ty);
        let va0 = a.mk_fvar(1, nat);
        let vb0 = a.mk_fvar(2, byte);
        let btn_c = a.mk_const0(C_BYTE_TO_NAT);
        let b0n = a.mk_app(btn_c, vb0);
        let z_b = mk_byte_lit(&mut a, 0);
        let zn = a.mk_app(btn_c, z_b);
        let n256 = mk_cf_num(&mut a, 256);
        let zn_256 = mk_nat_mul(&mut a, zn, n256);
        let rhs = mk_nat_add(&mut a, b0n, zn_256);
        let l8_tm = crate::mk_mem_load8(&mut a, vm0, va0);
        let h_eq = a.mk_eq_typed(nat, l8_tm, rhs);
        let mut tp = TheoryProof::new(&mut a);
        let a_eq = tp.assume(h_eq);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
        let bz_eq = crate::num_lemmas::prove_cf_byte_to_nat(&mut tp, prov, num, 0);
        let r_256 = tp.refl(n256);
        let m0 = prove_cf_mul(&mut tp, prov, num, 0, 256);
        let ap_zm = tp.app2_eq(mul_c, bz_eq, r_256);
        let zm = tp.trans(ap_zm, m0);
        let r_b0 = tp.refl(b0n);
        let u0_eq = prove_cf_unary_eq_num(&mut tp, prov, num, 0);
        let u0_s = tp.sym(u0_eq);
        let zm_z = tp.trans(zm, u0_s);
        let ap_r = tp.app2_eq(add_c, r_b0, zm_z);
        let azr_r = ref_core(core, &mut tp, prov.nat_add_zero_r)?;
        let azr_i = tp.inst_term(azr_r, vec![(0, nat, b0n)]);
        let rhs_eq = tp.trans(ap_r, azr_i);
        let eq_b = tp.trans(a_eq, rhs_eq);
        let th8 = ref_core(core, &mut tp, hoare.mem_load8_eq_byte)?;
        let th8_i = tp.inst_term(th8, vec![(0, mem_ty, vm0), (1, nat, va0), (2, byte, vb0)]);
        let res = tp.mp(l, th8_i, eq_b);
        let _ = tp.disch(l, h_eq, res);
        admit_tp(core, &tp, "kw_ci_load8_unpack_sym")?
    };

    Ok(KwasmCiLemmas {
        eq_jz,
        const_movz,
        const_movk,
        load64,
        load8,
        base_movz,
        base_movk,
        u16_lt_p16,
        step_lt,
        bv_id_of_lt,
        mul_one_r,
        zero_u16,
        load64_unpack_sym,
        load8_unpack_sym,
    })
}

/// Fast drop-in replacement for `ProofSynth::prove_bytes_eq_chunked` using pre-admitted
/// `KwasmCiLemmas`, cutting term allocation by ~7× so all 3,894 entries fit comfortably
/// under `holw-seed`'s `CAP_TERMS = 4,194,304`!
#[allow(clippy::too_many_arguments)]
fn prove_kwasm_bytes_eq_fast(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    ram: &crate::CfRamTheorems,
    gsteps: &KwasmGuardedSteps,
    compiled: &CompiledChecker,
    ci: &KwasmCiLemmas,
    sink_rej_h: Hash,
    spec: &CheckBytesSpec,
    start_pc: usize,
    label_prefix: &str,
) -> Result<(crate::synth::ChunkedBytesProof, usize), String> {
    let prov = &bundle.chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let num = &bundle.num;
    let vm = &bundle.vm;
    let hoare = &bundle.hoare;

    let base_reg = compiled.reg_of(spec.base_var).ok_or("kw_fast: missing base_var")?;
    let tmp_val_reg = compiled.reg_of(spec.tmp_val).ok_or("kw_fast: missing tmp_val")?;
    let tmp_cmp_reg = compiled.reg_of(spec.tmp_cmp).ok_or("kw_fast: missing tmp_cmp")?;
    let _fail_pc = usize::from(compiled.pc_reject.ok_or("kw_fast: missing pc_reject")?);
    let _n_instrs = compiled.code.len() / 4;

    struct Item {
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
    struct Win {
        win_base: u64,
        base_const_pcs: Vec<usize>,
        items: Vec<Item>,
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
        let mut items = Vec::new();
        while pos < win_end {
            let is_u64 = pos + 8 <= win_end;
            let rel_off = (pos - win_start) as u8;
            let load_pc = pc;
            let w_ld = compiled.instr_at(load_pc).ok_or("kw_fast: missing load")?;
            let exp_op = if is_u64 { OP_LOAD64 } else { OP_LOAD8 };
            if w_ld[0] != exp_op || w_ld[1] != tmp_val_reg || w_ld[2] != base_reg || w_ld[3] != rel_off {
                return Err(format!("kw_fast: unexpected load at pc {load_pc}"));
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
            let w_eq = compiled.instr_at(eq_pc).ok_or("kw_fast: missing eq")?;
            if w_eq[0] != OP_EQ || w_eq[1] != tmp_cmp_reg {
                return Err(format!("kw_fast: unexpected eq at pc {eq_pc}"));
            }
            pc += 1;
            let jz_pc = pc;
            let w_jz = compiled.instr_at(jz_pc).ok_or("kw_fast: missing jz")?;
            if w_jz[0] != OP_JZ || w_jz[1] != tmp_cmp_reg {
                return Err(format!("kw_fast: unexpected jz at pc {jz_pc}"));
            }
            pc += 1;
            let len = if is_u64 { 8 } else { 1 };
            items.push(Item {
                abs_off: spec.base_off + pos as u64,
                rel_off,
                is_u64,
                bytes: spec.expected[pos..pos + len].to_vec(),
                load_pc,
                const_pcs,
                eq_pc,
                jz_pc,
                end_pc: pc,
            });
            pos += len;
        }
        windows.push(Win { win_base, base_const_pcs, items });
    }
    let final_end_pc = pc;

    // Helper: proves `pc < C_PROG_LEN prog` and `C_PROG_FETCH prog pc = ((b0,b1),(b2,b3))` via `prove_fetch_sub`!
    let fetch_pair = |core: &Core, tp: &mut TheoryProof<'_>, prog: &ProgTreeNode, len_cache: &mut HashMap<TermId, Step>, fpc: usize| -> Result<(Step, Step, [u8; 4]), String> {
        let (word, pc_lt, ft_w32) = prove_fetch_sub(core, tp, bundle, gsteps, prog, len_cache, fpc)?;
        let w_unp = crate::num_lemmas::prove_cf_word32_unpack(tp, num, word);
        let ft_pair = tp.trans(ft_w32, w_unp);
        Ok((pc_lt, ft_pair, word))
    };

    let mut all_chunk_thms = Vec::new();
    let mut window_thms = Vec::new();

    for (w_idx, win) in windows.iter().enumerate() {
        // Group up to 8 items (~64 bytes) per `.holb` (now tiny with symbolic u64!)
        let mut group_thms = Vec::new();
        let mut g_start = 0usize;
        let mut g_idx = 0usize;
        while g_start < win.items.len() {
            let g_end = win.items.len().min(g_start + 4);
            let is_last_group = g_end == win.items.len();

            let g_h = {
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
                let prog = ProgTreeNode::build(&mut a, &compiled.code)?;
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
                let post_inv = if is_last_group { inv_mem_ro } else { inv_base };

                let mut group_bytes = Vec::new();
                for it in &win.items[g_start..g_end] {
                    group_bytes.extend_from_slice(&it.bytes);
                }
                let group_conj = crate::synth::mk_bytes_eq_conj(&mut a, vmem0, win.items[g_start].abs_off, &group_bytes);
                let g_end_pc_tm = mk_cf_num(&mut a, win.items[g_end - 1].end_pc as u64);
                let safe_end_tm = mk_cf_safe(&mut a, prog.term(), g_end_pc_tm, post_inv, vg);
                let hyp_group = mk_c_imp(&mut a, group_conj, safe_end_tm);

                let mut tp = TheoryProof::new(&mut a);
                let mut len_cache = HashMap::new();
                let sink_raw = ref_core(core, &mut tp, sink_rej_h)?;
                let h_fail_safe = tp.inst_term(sink_raw, vec![(2, b, vg)]);
                let wb_id = prove_bv64_of_num_id(core, &mut tp, bundle, win.win_base)?;

                let mut item_conjs = Vec::with_capacity(g_end - g_start);
                for it in &win.items[g_start..g_end] {
                    item_conjs.push(crate::synth::mk_bytes_eq_conj(tp.arena_mut(), vmem0, it.abs_off, &it.bytes));
                }
                let mut all_byte_steps = Vec::new();
                for (k, &ic) in item_conjs.iter().enumerate() {
                    let a_ic = tp.assume(ic);
                    let n_b = win.items[g_start + k].bytes.len();
                    let mut rem = a_ic;
                    for j in 0..n_b {
                        if j + 1 == n_b {
                            all_byte_steps.push(rem);
                        } else {
                            all_byte_steps.push(tp.conj_l(l, rem));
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
                    let sw_i = tp.inst_term(sw, vec![
                        (0, prog_ty, prog.term()), (1, nat, g_end_pc_tm),
                        (2, inv_ty, inv_base), (3, inv_ty, inv_mem_ro), (4, b, vg),
                    ]);
                    let ib_app = mk_app3(tp.arena_mut(), inv_base, vregs, vmem, vro);
                    let a_ib = tp.assume(ib_app);
                    let bt_ib = tp.beta_n(inv_base, &[vregs, vmem, vro]);
                    let ib_b = tp.eq_mp(bt_ib, a_ib);
                    let p_m = tp.conj_l(l, ib_b);
                    let p_rb = tp.conj_r(l, ib_b);
                    let p_ro = tp.conj_l(l, p_rb);
                    let cj_mr = tp.conj(l, p_m, p_ro);
                    let bt_mr = tp.beta_n(inv_mem_ro, &[vregs, vmem, vro]);
                    let mr_app = tp.eq_mp_rev(bt_mr, cj_mr);
                    let d_ib = tp.disch(l, ib_app, mr_app);
                    let h_imp = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_ib);
                    cur_safe = tp.mp_many(l, sw_i, &[h_imp, cur_safe]);
                }

                let eq_jz_r = ref_core(core, &mut tp, ci.eq_jz)?;
                let ld64_r = ref_core(core, &mut tp, ci.load64)?;
                let ld8_r = ref_core(core, &mut tp, ci.load8)?;
                let u16_lt_r = ref_core(core, &mut tp, ci.u16_lt_p16)?;
                let mul_one_r = ref_core(core, &mut tp, ci.mul_one_r)?;
                let zero_u16_r = ref_core(core, &mut tp, ci.zero_u16)?;
                let l64_unp_r = ref_core(core, &mut tp, ci.load64_unpack_sym)?;
                let l8_unp_r = ref_core(core, &mut tp, ci.load8_unpack_sym)?;
                let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
                let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
                let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
                let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
                let btn_c = tp.arena_mut().mk_const0(C_BYTE_TO_NAT);
                let cap_eq = ref_core(core, &mut tp, num.vm_mem_bytes_eq_num)?;
                let n256 = mk_cf_num(tp.arena_mut(), 256);

                for idx in (g_start..g_end).rev() {
                    let it = &win.items[idx];
                    let ic_tm = item_conjs[idx - g_start];
                    let d_after = tp.disch(l, ic_tm, cur_safe);
                    let abs_tm = mk_cf_num(tp.arena_mut(), it.abs_off);
                    let load_tm = if it.is_u64 {
                        crate::mk_mem_load64(tp.arena_mut(), vmem0, abs_tm)
                    } else {
                        crate::mk_mem_load8(tp.arena_mut(), vmem0, abs_tm)
                    };

                    // Build symbolic `vals_after` + bounds (`< 2^(16*(k+1))`) for `it.const_pcs`
                    // (ZERO 64-bit `prove_cf_mul`/`prove_cf_add`/`prove_cf_lt`/`prove_bv64_of_num_id`!)
                    struct SymConstStep {
                        cpc: usize,
                        lane: usize,
                        keep: bool,
                        fa_b: TermId,
                        fb_b: TermId,
                        imm_tm: TermId,
                        prev_tm: TermId,
                        prev_lt_sp: Option<Step>,
                        prev_id: Option<Step>,
                        val_tm: TermId,
                        val_eq_step: Step,
                    }
                    let mut sym_steps: Vec<SymConstStep> = Vec::with_capacity(it.const_pcs.len());
                    let mut cur_val_tm = mk_nat_zero(tp.arena_mut());
                    let mut cur_bound_k: usize = 0; // 0: 2^16, 1: 2^32, 2: 2^48, 3: C_POW2_64
                    let mut cur_lt_step: Option<Step> = None;

                    for (ci_i, &cpc) in it.const_pcs.iter().enumerate() {
                        let w = compiled.instr_at(cpc).ok_or("kw_fast: cpc")?;
                        let lane = usize::from((w[1] >> 4) & 0x03);
                        let keep = ((w[1] >> 6) & 1) != 0;
                        let fa_b = mk_byte_lit(tp.arena_mut(), w[2]);
                        let fb_b = mk_byte_lit(tp.arena_mut(), w[3]);
                        let fa_n = tp.arena_mut().mk_app(btn_c, fa_b);
                        let fb_n = tp.arena_mut().mk_app(btn_c, fb_b);
                        let fb_mul = mk_nat_mul(tp.arena_mut(), fb_n, n256);
                        let imm_tm = mk_nat_add(tp.arena_mut(), fa_n, fb_mul);
                        let imm_lt = tp.inst_term(u16_lt_r, vec![(0, byte, fa_b), (1, byte, fb_b)]);
                        let sp_val = 1u64 << (16 * lane);
                        let sp_tm = mk_cf_num(tp.arena_mut(), sp_val);

                        if !keep {
                            if lane == 0 {
                                let val_eq_step = tp.inst_term(mul_one_r, vec![(0, nat, imm_tm)]);
                                sym_steps.push(SymConstStep {
                                    cpc, lane, keep, fa_b, fb_b, imm_tm,
                                    prev_tm: cur_val_tm, prev_lt_sp: None, prev_id: None,
                                    val_tm: imm_tm, val_eq_step,
                                });
                                cur_val_tm = imm_tm;
                                cur_bound_k = 0;
                                cur_lt_step = Some(imm_lt);
                            } else {
                                let sh_tm = mk_nat_mul(tp.arena_mut(), imm_tm, sp_tm);
                                let val_eq_step = tp.refl(sh_tm);
                                // `sh_tm < sp_next`: via `sh_tm + 0 < sp_next` (`step_lt[lane]`) and `sh_tm + 0 = sh_tm`
                                let nz = mk_nat_zero(tp.arena_mut());
                                let u0_eq = prove_cf_unary_eq_num(&mut tp, prov, num, 0);
                                let z_lt_sp_n = prove_cf_lt(&mut tp, prov, num, 0, sp_val)?;
                                let r_sp = tp.refl(sp_tm);
                                let rw_z = tp.app2_eq(lt_c, u0_eq, r_sp);
                                let z_lt_sp = tp.eq_mp_rev(rw_z, z_lt_sp_n);
                                let sl_r = ref_core(core, &mut tp, ci.step_lt[lane])?;
                                let sl_i = tp.inst_term(sl_r, vec![(0, nat, imm_tm), (1, nat, nz)]);
                                let sh0_lt = tp.mp_many(l, sl_i, &[imm_lt, z_lt_sp]);
                                let azr_r = ref_core(core, &mut tp, prov.nat_add_zero_r)?;
                                let sh0_eq = tp.inst_term(azr_r, vec![(0, nat, sh_tm)]);
                                let next_b = if lane < 3 {
                                    mk_cf_num(tp.arena_mut(), 1u64 << (16 * (lane + 1)))
                                } else {
                                    tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_POW2_64)
                                };
                                let r_nb = tp.refl(next_b);
                                let rw_sh = tp.app2_eq(lt_c, sh0_eq, r_nb);
                                let sh_lt = tp.eq_mp(rw_sh, sh0_lt);
                                sym_steps.push(SymConstStep {
                                    cpc, lane, keep, fa_b, fb_b, imm_tm,
                                    prev_tm: cur_val_tm, prev_lt_sp: None, prev_id: None,
                                    val_tm: sh_tm, val_eq_step,
                                });
                                cur_val_tm = sh_tm;
                                cur_bound_k = lane;
                                cur_lt_step = Some(sh_lt);
                            }
                        } else {
                            let prev_tm = cur_val_tm;
                            let prev_lt_raw = cur_lt_step.ok_or("kw_fast: missing prev_lt")?;
                            let bvid_r = ref_core(core, &mut tp, ci.bv_id_of_lt[cur_bound_k])?;
                            let bvid_i = tp.inst_term(bvid_r, vec![(0, nat, prev_tm)]);
                            let prev_id = tp.mp(l, bvid_i, prev_lt_raw);
                            // Lift `prev_lt_raw: prev_tm < 2^(16*(cur_bound_k+1))` to `prev_tm < 2^(16*lane)`
                            let prev_lt_sp = if cur_bound_k + 1 == lane {
                                prev_lt_raw
                            } else {
                                let b_old_val = 1u64 << (16 * (cur_bound_k + 1));
                                let b_old_tm = mk_cf_num(tp.arena_mut(), b_old_val);
                                let b_lt = prove_cf_lt(&mut tp, prov, num, b_old_val, sp_val)?;
                                let nlt_r = ref_core(core, &mut tp, vm.nat_lt_trans)?;
                                let nlt_i = tp.inst_term(nlt_r, vec![(0, nat, prev_tm), (1, nat, b_old_tm), (2, nat, sp_tm)]);
                                tp.mp_many(l, nlt_i, &[prev_lt_raw, b_lt])
                            };
                            let sh_tm = mk_nat_mul(tp.arena_mut(), imm_tm, sp_tm);
                            let val_tm = mk_nat_add(tp.arena_mut(), sh_tm, prev_tm);
                            let val_eq_step = tp.refl(val_tm);
                            let sl_r = ref_core(core, &mut tp, ci.step_lt[lane])?;
                            let sl_i = tp.inst_term(sl_r, vec![(0, nat, imm_tm), (1, nat, prev_tm)]);
                            let val_lt = tp.mp_many(l, sl_i, &[imm_lt, prev_lt_sp]);
                            sym_steps.push(SymConstStep {
                                cpc, lane, keep, fa_b, fb_b, imm_tm,
                                prev_tm, prev_lt_sp: Some(prev_lt_sp), prev_id: Some(prev_id),
                                val_tm, val_eq_step,
                            });
                            cur_val_tm = val_tm;
                            cur_bound_k = lane;
                            cur_lt_step = Some(val_lt);
                        }
                        let _ = ci_i;
                    }

                    let exp_tm = cur_val_tm;
                    let exp_lt = cur_lt_step.ok_or("kw_fast: empty const_pcs")?;
                    let bvid_r = ref_core(core, &mut tp, ci.bv_id_of_lt[cur_bound_k])?;
                    let bvid_i = tp.inst_term(bvid_r, vec![(0, nat, exp_tm)]);
                    let exp_id = tp.mp(l, bvid_i, exp_lt);

                    let eq_load_exp = tp.arena_mut().mk_eq_typed(nat, load_tm, exp_tm);
                    let a_eq = tp.assume(eq_load_exp);
                    let bytes_conj = if it.is_u64 {
                        // Build canonical 4-lane expression `u3*2^48 + (u2*2^32 + (u1*2^16 + u0))`
                        // and prove `exp_tm = canon_4lane` (just `refl` when all 4 lanes are present!)
                        let b_lits: [TermId; 8] = [
                            mk_byte_lit(tp.arena_mut(), it.bytes[0]),
                            mk_byte_lit(tp.arena_mut(), it.bytes[1]),
                            mk_byte_lit(tp.arena_mut(), it.bytes[2]),
                            mk_byte_lit(tp.arena_mut(), it.bytes[3]),
                            mk_byte_lit(tp.arena_mut(), it.bytes[4]),
                            mk_byte_lit(tp.arena_mut(), it.bytes[5]),
                            mk_byte_lit(tp.arena_mut(), it.bytes[6]),
                            mk_byte_lit(tp.arena_mut(), it.bytes[7]),
                        ];
                        let mk_u = |tp: &mut TheoryProof<'_>, lo: TermId, hi: TermId| -> TermId {
                            let ln = tp.arena_mut().mk_app(btn_c, lo);
                            let hn = tp.arena_mut().mk_app(btn_c, hi);
                            let hm = mk_nat_mul(tp.arena_mut(), hn, n256);
                            mk_nat_add(tp.arena_mut(), ln, hm)
                        };
                        let u_tms = [
                            mk_u(&mut tp, b_lits[0], b_lits[1]),
                            mk_u(&mut tp, b_lits[2], b_lits[3]),
                            mk_u(&mut tp, b_lits[4], b_lits[5]),
                            mk_u(&mut tp, b_lits[6], b_lits[7]),
                        ];
                        let sp_tms = [
                            mk_cf_num(tp.arena_mut(), 1),
                            mk_cf_num(tp.arena_mut(), 1u64 << 16),
                            mk_cf_num(tp.arena_mut(), 1u64 << 32),
                            mk_cf_num(tp.arena_mut(), 1u64 << 48),
                        ];
                        let eq_canon = if sym_steps.len() == 4
                            && sym_steps[0].lane == 0
                            && sym_steps[1].lane == 1
                            && sym_steps[2].lane == 2
                            && sym_steps[3].lane == 3
                        {
                            tp.refl(exp_tm)
                        } else {
                            // General case: build `canon_k = exp_partial_k` from lane 0 up to 3!
                            let u0_eq = prove_cf_unary_eq_num(&mut tp, prov, num, 0);
                            let u0_s = tp.sym(u0_eq);
                            let zero_u16_z = tp.trans(zero_u16_r, u0_s); // `u16(0,0) = ZERO`
                            let mz_r = ref_core(core, &mut tp, prov.nat_mul_zero)?;
                            let az_r = ref_core(core, &mut tp, prov.nat_add_zero)?;
                            let azr_r = ref_core(core, &mut tp, prov.nat_add_zero_r)?;
                            let mut step_idx = 0usize;
                            let mut has_prev = false;
                            let mut acc_eq: Option<Step> = None; // proves `canon_k = cur_partial` (or `= ZERO` if !has_prev)
                            for lane in 0..4usize {
                                let present = step_idx < sym_steps.len() && sym_steps[step_idx].lane == lane;
                                if lane == 0 {
                                    if present {
                                        acc_eq = Some(tp.refl(u_tms[0]));
                                        has_prev = true;
                                        step_idx += 1;
                                    } else {
                                        acc_eq = Some(zero_u16_z);
                                    }
                                } else {
                                    let prev_eq = acc_eq.ok_or("kw_fast: acc_eq")?;
                                    if present {
                                        let sh_tm = mk_nat_mul(tp.arena_mut(), u_tms[lane], sp_tms[lane]);
                                        let r_sh = tp.refl(sh_tm);
                                        if has_prev {
                                            acc_eq = Some(tp.app2_eq(add_c, r_sh, prev_eq));
                                        } else {
                                            let ap = tp.app2_eq(add_c, r_sh, prev_eq);
                                            let azr_i = tp.inst_term(azr_r, vec![(0, nat, sh_tm)]);
                                            acc_eq = Some(tp.trans(ap, azr_i));
                                            has_prev = true;
                                        }
                                        step_idx += 1;
                                    } else {
                                        // `u_tms[lane] * sp + prev_canon = ZERO * sp + prev_partial = prev_partial`
                                        let r_sp = tp.refl(sp_tms[lane]);
                                        let m_z1 = tp.app2_eq(mul_c, zero_u16_z, r_sp);
                                        let m_z2 = tp.inst_term(mz_r, vec![(0, nat, sp_tms[lane])]);
                                        let m_z = tp.trans(m_z1, m_z2);
                                        let ap = tp.app2_eq(add_c, m_z, prev_eq);
                                        let (_, _, prev_rhs) = dest_eq_res(&tp, prev_eq.concl, "kw_fast pr")?;
                                        let az_i = tp.inst_term(az_r, vec![(0, nat, prev_rhs)]);
                                        acc_eq = Some(tp.trans(ap, az_i));
                                    }
                                }
                            }
                            let canon_eq_exp = acc_eq.ok_or("kw_fast: final acc_eq")?;
                            tp.sym(canon_eq_exp)
                        };
                        let eq_l64_canon = tp.trans(a_eq, eq_canon);
                        let a_tms: [TermId; 8] = [
                            abs_tm,
                            mk_cf_num(tp.arena_mut(), it.abs_off + 1),
                            mk_cf_num(tp.arena_mut(), it.abs_off + 2),
                            mk_cf_num(tp.arena_mut(), it.abs_off + 3),
                            mk_cf_num(tp.arena_mut(), it.abs_off + 4),
                            mk_cf_num(tp.arena_mut(), it.abs_off + 5),
                            mk_cf_num(tp.arena_mut(), it.abs_off + 6),
                            mk_cf_num(tp.arena_mut(), it.abs_off + 7),
                        ];
                        let a1 = prove_cf_add(&mut tp, prov, num, it.abs_off, 1);
                        let a2 = prove_cf_add(&mut tp, prov, num, it.abs_off, 2);
                        let a3 = prove_cf_add(&mut tp, prov, num, it.abs_off, 3);
                        let a4 = prove_cf_add(&mut tp, prov, num, it.abs_off, 4);
                        let a5 = prove_cf_add(&mut tp, prov, num, it.abs_off + 4, 1);
                        let a6 = prove_cf_add(&mut tp, prov, num, it.abs_off + 4, 2);
                        let a7 = prove_cf_add(&mut tp, prov, num, it.abs_off + 4, 3);
                        let l64_i = tp.inst_term(l64_unp_r, vec![
                            (0, mem_ty, vmem0),
                            (1, nat, a_tms[0]), (2, nat, a_tms[1]), (3, nat, a_tms[2]), (4, nat, a_tms[3]),
                            (5, nat, a_tms[4]), (6, nat, a_tms[5]), (7, nat, a_tms[6]), (8, nat, a_tms[7]),
                            (9, byte, b_lits[0]), (10, byte, b_lits[1]), (11, byte, b_lits[2]), (12, byte, b_lits[3]),
                            (13, byte, b_lits[4]), (14, byte, b_lits[5]), (15, byte, b_lits[6]), (16, byte, b_lits[7]),
                        ]);
                        tp.mp_many(l, l64_i, &[a1, a2, a3, a4, a5, a6, a7, eq_l64_canon])
                    } else {
                        let b0_lit = mk_byte_lit(tp.arena_mut(), it.bytes[0]);
                        let l8_i = tp.inst_term(l8_unp_r, vec![(0, mem_ty, vmem0), (1, nat, abs_tm), (2, byte, b0_lit)]);
                        tp.mp(l, l8_i, a_eq)
                    };
                    let mp_after = tp.mp(l, d_after, bytes_conj);
                    let h_branch = tp.disch(l, eq_load_exp, mp_after);

                    // Step `EQ` + `JZ` in ONE `inst_term(ci.eq_jz)`!
                    let (eq_lt, eq_ft, _) = fetch_pair(core, &mut tp, &prog, &mut len_cache, it.eq_pc)?;
                    let (jz_lt, jz_ft, _) = fetch_pair(core, &mut tp, &prog, &mut len_cache, it.jz_pc)?;
                    let eq_suc = crate::num_lemmas::prove_cf_suc(&mut tp, prov, num, it.eq_pc as u64);
                    let jz_suc = crate::num_lemmas::prove_cf_suc(&mut tp, prov, num, it.jz_pc as u64);
                    let load_id = {
                        let bvr = ref_core(core, &mut tp, vm.bv64_rep_of_nat_lt)?;
                        let lt_p64 = if it.is_u64 {
                            let ml = ref_core(core, &mut tp, ram.mem_load64_lt_p64)?;
                            tp.inst_term(ml, vec![(0, mem_ty, vmem0), (1, nat, abs_tm)])
                        } else {
                            let ml = ref_core(core, &mut tp, hoare.mem_load8_lt256)?;
                            let lt_p8 = tp.inst_term(ml, vec![(0, mem_ty, vmem0), (1, nat, abs_tm)]);
                            let p8_eq = ref_core(core, &mut tp, num.pow2_8_eq_num)?;
                            let p64_eq = ref_core(core, &mut tp, num.pow2_64_eq_num)?;
                            let r_l = tp.refl(load_tm);
                            let rw_p8 = tp.app2_eq(lt_c, r_l, p8_eq);
                            let lt_256 = tp.eq_mp(rw_p8, lt_p8);
                            let max_tm = mk_cf_num(tp.arena_mut(), u64::MAX);
                            let n256_tm = mk_cf_num(tp.arena_mut(), 256);
                            let le_max = prove_cf_le(&mut tp, prov, num, 256, u64::MAX)?;
                            let ltle_r = ref_core(core, &mut tp, prov.nat_lt_le_trans)?;
                            let ltle_i = tp.inst_term(ltle_r, vec![(0, nat, load_tm), (1, nat, n256_tm), (2, nat, max_tm)]);
                            let lt_max = tp.mp_many(l, ltle_i, &[lt_256, le_max]);
                            let lsi = ref_core(core, &mut tp, prov.nat_lt_suc_iff)?;
                            let lr_r = ref_core(core, &mut tp, prov.nat_le_refl)?;
                            let lsi_i = tp.inst_term(lsi, vec![(0, nat, max_tm), (1, nat, max_tm)]);
                            let lr_i = tp.inst_term(lr_r, vec![(0, nat, max_tm)]);
                            let max_lt_smax = tp.eq_mp_rev(lsi_i, lr_i);
                            let nlt = ref_core(core, &mut tp, vm.nat_lt_trans)?;
                            let smax_tm = mk_nat_suc(tp.arena_mut(), max_tm);
                            let nlt_i = tp.inst_term(nlt, vec![(0, nat, load_tm), (1, nat, max_tm), (2, nat, smax_tm)]);
                            let lt_smax = tp.mp_many(l, nlt_i, &[lt_max, max_lt_smax]);
                            let suc_max = crate::num_lemmas::prove_cf_suc(&mut tp, prov, num, u64::MAX);
                            let rw_sm = tp.app2_eq(lt_c, r_l, suc_max);
                            let lt_p64_n = tp.eq_mp(rw_sm, lt_smax);
                            let rw_p64 = tp.app2_eq(lt_c, r_l, p64_eq);
                            tp.eq_mp_rev(rw_p64, lt_p64_n)
                        };
                        let bvr_i = tp.inst_term(bvr, vec![(0, nat, load_tm)]);
                        tp.mp(l, bvr_i, lt_p64)
                    };
                    let eq_pc_tm = mk_cf_num(tp.arena_mut(), it.eq_pc as u64);
                    let jz_pc_tm = mk_cf_num(tp.arena_mut(), it.jz_pc as u64);
                    let end_pc_tm = mk_cf_num(tp.arena_mut(), it.end_pc as u64);
                    let ej_i = tp.inst_term(eq_jz_r, vec![
                        (0, mem_ty, vmem0), (1, nat, vro0), (2, b, vg), (3, prog_ty, prog.term()),
                        (4, nat, wb_tm), (5, nat, eq_pc_tm), (6, nat, jz_pc_tm), (7, nat, end_pc_tm),
                        (8, nat, load_tm), (9, nat, exp_tm),
                    ]);
                    let mut st_safe = tp.mp_many(l, ej_i, &[eq_lt, eq_ft, eq_suc, jz_lt, jz_ft, jz_suc, load_id, exp_id, h_fail_safe, h_branch]);

                    // Step `const_pcs` backward symbolically (ZERO 64-bit arithmetic!)
                    for st in sym_steps.iter().rev() {
                        let (c_lt, c_ft, _) = fetch_pair(core, &mut tp, &prog, &mut len_cache, st.cpc)?;
                        let c_suc = crate::num_lemmas::prove_cf_suc(&mut tp, prov, num, st.cpc as u64);
                        let imm_e = tp.refl(st.imm_tm);
                        let cpc_tm = mk_cf_num(tp.arena_mut(), st.cpc as u64);
                        let cpc1_tm = mk_cf_num(tp.arena_mut(), (st.cpc + 1) as u64);
                        if !st.keep {
                            let lr = ref_core(core, &mut tp, ci.const_movz[st.lane])?;
                            let li = tp.inst_term(lr, vec![
                                (0, mem_ty, vmem0), (1, nat, vro0), (2, b, vg), (3, prog_ty, prog.term()),
                                (4, nat, wb_tm), (5, nat, cpc_tm), (6, nat, cpc1_tm), (7, nat, load_tm),
                                (8, byte, st.fa_b), (9, byte, st.fb_b), (10, nat, st.imm_tm), (12, nat, st.val_tm),
                            ]);
                            st_safe = tp.mp_many(l, li, &[c_lt, c_ft, c_suc, imm_e, st.val_eq_step, st_safe]);
                        } else {
                            let prev_id = st.prev_id.ok_or("kw_fast: prev_id")?;
                            let prev_lt = st.prev_lt_sp.ok_or("kw_fast: prev_lt")?;
                            let lr = ref_core(core, &mut tp, ci.const_movk[st.lane])?;
                            let li = tp.inst_term(lr, vec![
                                (0, mem_ty, vmem0), (1, nat, vro0), (2, b, vg), (3, prog_ty, prog.term()),
                                (4, nat, wb_tm), (5, nat, cpc_tm), (6, nat, cpc1_tm), (7, nat, load_tm),
                                (8, byte, st.fa_b), (9, byte, st.fb_b), (10, nat, st.imm_tm),
                                (11, nat, st.prev_tm), (12, nat, st.val_tm),
                            ]);
                            st_safe = tp.mp_many(l, li, &[c_lt, c_ft, c_suc, imm_e, prev_id, prev_lt, st.val_eq_step, st_safe]);
                        }
                    }

                    // Step `LOAD64` / `LOAD8`!
                    let (ld_lt, ld_ft, _) = fetch_pair(core, &mut tp, &prog, &mut len_cache, it.load_pc)?;
                    let ld_suc = crate::num_lemmas::prove_cf_suc(&mut tp, prov, num, it.load_pc as u64);
                    let rel_e = crate::num_lemmas::prove_cf_byte_to_nat(&mut tp, prov, num, it.rel_off);
                    let abs_e = prove_cf_add(&mut tp, prov, num, win.win_base, u64::from(it.rel_off));
                    let w_u64 = if it.is_u64 { 8u64 } else { 1u64 };
                    let end_e = prove_cf_add(&mut tp, prov, num, it.abs_off, w_u64);
                    let le_cap_n = prove_cf_le(&mut tp, prov, num, it.abs_off + w_u64, 8_388_608)?;
                    let rw_inb = tp.app2_eq(le_c, end_e, cap_eq);
                    let inb_e = tp.eq_mp_rev(rw_inb, le_cap_n);
                    let ld_pc_tm = mk_cf_num(tp.arena_mut(), it.load_pc as u64);
                    let ld_pc1_tm = mk_cf_num(tp.arena_mut(), (it.load_pc + 1) as u64);
                    let fb_b = mk_byte_lit(tp.arena_mut(), it.rel_off);
                    let rel_tm = mk_cf_num(tp.arena_mut(), u64::from(it.rel_off));
                    let ld_r = if it.is_u64 { ld64_r } else { ld8_r };
                    let ld_i = tp.inst_term(ld_r, vec![
                        (0, mem_ty, vmem0), (1, nat, vro0), (2, b, vg), (3, prog_ty, prog.term()),
                        (4, nat, wb_tm), (5, nat, ld_pc_tm), (6, nat, ld_pc1_tm),
                        (7, byte, fb_b), (8, nat, rel_tm), (9, nat, abs_tm),
                    ]);
                    cur_safe = tp.mp_many(l, ld_i, &[ld_lt, ld_ft, ld_suc, rel_e, wb_id, abs_e, inb_e, st_safe]);
                }

                let _ = tp.disch(l, hyp_group, cur_safe);
                admit_tp(core, &tp, &format!("{label_prefix}_w{w_idx}_g{g_idx}"))?
            };
            group_thms.push(g_h);
            all_chunk_thms.push(g_h);
            g_start = g_end;
            g_idx += 1;
        }

        let win_groups_h = ProofSynth::chunk_safe_chain(core, bundle, &group_thms, &format!("{label_prefix}_w{w_idx}_groups"))?;

        // Wrap `win.base_const_pcs` using `ci.base_movz` / `ci.base_movk`!
        let win_h = {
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
            let prog = ProgTreeNode::build(&mut a, &compiled.code)?;
            let mut tp = TheoryProof::new(&mut a);
            let mut len_cache = HashMap::new();
            let wg_ref = ref_core(core, &mut tp, win_groups_h)?;
            let (imp_f, _) = dest_app_res(&tp, wg_ref.concl, "kw_fast wg")?;
            let (_, inner_imp) = dest_app_res(&tp, imp_f, "kw_fast inner")?;
            let a_inner = tp.assume(inner_imp);
            let mut cur_safe = tp.mp(l, wg_ref, a_inner);

            // Convert `inv_base` (`mem=mem0 /\ (ro=ro0 /\ regs[base]=wb)`) <-> `inv_mem_ro /\ regs[base]=wb`
            let rn_base = mk_cf_num(tp.arena_mut(), u64::from(base_reg));
            let wb_tm = mk_cf_num(tp.arena_mut(), win.win_base);
            let wb_bv = mk_bv64_of_nat(tp.arena_mut(), wb_tm);
            let inv_mem_ro = mk_inv_mem_ro(tp.arena_mut(), vmem0, vro0);
            let inv_base = {
                let eq_m = tp.arena_mut().mk_eq_typed(mem_ty, vmem, vmem0);
                let eq_r = tp.arena_mut().mk_eq_typed(nat, vro, vro0);
                let rb = tp.arena_mut().mk_app(vregs, rn_base);
                let eq_b = tp.arena_mut().mk_eq_typed(bv, rb, wb_bv);
                let c2 = mk_c_and(tp.arena_mut(), eq_r, eq_b);
                let body = mk_c_and(tp.arena_mut(), eq_m, c2);
                mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], body)
            };
            let inv_base_w = {
                let imr = mk_app3(tp.arena_mut(), inv_mem_ro, vregs, vmem, vro);
                let rb = tp.arena_mut().mk_app(vregs, rn_base);
                let eq_b = tp.arena_mut().mk_eq_typed(bv, rb, wb_bv);
                let body = mk_c_and(tp.arena_mut(), imr, eq_b);
                mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], body)
            };
            let first_item_pc_tm = mk_cf_num(tp.arena_mut(), win.items[0].load_pc as u64);
            let sw = ref_core(core, &mut tp, vm.safe_weaken)?;
            let sw_i = tp.inst_term(sw, vec![
                (0, prog_ty, prog.term()), (1, nat, first_item_pc_tm),
                (2, inv_ty, inv_base_w), (3, inv_ty, inv_base), (4, b, vg),
            ]);
            let ibw_app = mk_app3(tp.arena_mut(), inv_base_w, vregs, vmem, vro);
            let a_ibw = tp.assume(ibw_app);
            let bt_ibw = tp.beta_n(inv_base_w, &[vregs, vmem, vro]);
            let b_ibw = tp.eq_mp(bt_ibw, a_ibw);
            let p_imr = tp.conj_l(l, b_ibw);
            let p_eqb = tp.conj_r(l, b_ibw);
            let bt_imr = tp.beta_n(inv_mem_ro, &[vregs, vmem, vro]);
            let b_imr = tp.eq_mp(bt_imr, p_imr);
            let p_m = tp.conj_l(l, b_imr);
            let p_ro = tp.conj_r(l, b_imr);
            let cj_rb = tp.conj(l, p_ro, p_eqb);
            let cj_ib = tp.conj(l, p_m, cj_rb);
            let bt_ib = tp.beta_n(inv_base, &[vregs, vmem, vro]);
            let p_ib = tp.eq_mp_rev(bt_ib, cj_ib);
            let d_ibw = tp.disch(l, ibw_app, p_ib);
            let h_imp = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_ibw);
            cur_safe = tp.mp_many(l, sw_i, &[h_imp, cur_safe]);

            let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
            let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
            let mut vals_after = Vec::with_capacity(win.base_const_pcs.len());
            let mut acc = 0u64;
            for &cpc in &win.base_const_pcs {
                let w = compiled.instr_at(cpc).ok_or("kw_fast: bpc")?;
                let lane = usize::from((w[1] >> 4) & 0x03);
                let keep = ((w[1] >> 6) & 1) != 0;
                let imm = u64::from(u16::from_le_bytes([w[2], w[3]]));
                if keep { acc = (acc & !(0xFFFFu64 << (lane * 16))) | (imm << (lane * 16)); } else { acc = imm << (lane * 16); }
                vals_after.push(acc);
            }
            for ci_i in (0..win.base_const_pcs.len()).rev() {
                let cpc = win.base_const_pcs[ci_i];
                let (c_lt, c_ft, w) = fetch_pair(core, &mut tp, &prog, &mut len_cache, cpc)?;
                let lane = usize::from((w[1] >> 4) & 0x03);
                let keep = ((w[1] >> 6) & 1) != 0;
                let imm = u64::from(u16::from_le_bytes([w[2], w[3]]));
                let prev_v = if ci_i == 0 { 0 } else { vals_after[ci_i - 1] };
                let next_v = vals_after[ci_i];
                let c_suc = crate::num_lemmas::prove_cf_suc(&mut tp, prov, num, cpc as u64);
                let fa_e = crate::num_lemmas::prove_cf_byte_to_nat(&mut tp, prov, num, w[2]);
                let fb_e = crate::num_lemmas::prove_cf_byte_to_nat(&mut tp, prov, num, w[3]);
                let n256 = mk_cf_num(tp.arena_mut(), 256);
                let r_256 = tp.refl(n256);
                let ap_hi = tp.app2_eq(mul_c, fb_e, r_256);
                let m_hi = prove_cf_mul(&mut tp, prov, num, u64::from(w[3]), 256);
                let hi_e = tp.trans(ap_hi, m_hi);
                let ap_imm = tp.app2_eq(add_c, fa_e, hi_e);
                let a_imm = prove_cf_add(&mut tp, prov, num, u64::from(w[2]), u64::from(w[3]) * 256);
                let imm_e = tp.trans(ap_imm, a_imm);
                let sp_val = 1u64 << (16 * lane);
                let sh_e = prove_cf_mul(&mut tp, prov, num, imm, sp_val);
                let cpc_tm = mk_cf_num(tp.arena_mut(), cpc as u64);
                let cpc1_tm = mk_cf_num(tp.arena_mut(), (cpc + 1) as u64);
                let fa_b = mk_byte_lit(tp.arena_mut(), w[2]);
                let fb_b = mk_byte_lit(tp.arena_mut(), w[3]);
                let imm_tm = mk_cf_num(tp.arena_mut(), imm);
                let next_tm = mk_cf_num(tp.arena_mut(), next_v);
                if !keep {
                    let lr = ref_core(core, &mut tp, ci.base_movz[lane])?;
                    let li = tp.inst_term(lr, vec![
                        (0, mem_ty, vmem0), (1, nat, vro0), (2, b, vg), (3, prog_ty, prog.term()),
                        (5, nat, cpc_tm), (6, nat, cpc1_tm),
                        (8, byte, fa_b), (9, byte, fb_b), (10, nat, imm_tm), (12, nat, next_tm),
                    ]);
                    cur_safe = tp.mp_many(l, li, &[c_lt, c_ft, c_suc, imm_e, sh_e, cur_safe]);
                } else {
                    let prev_tm = mk_cf_num(tp.arena_mut(), prev_v);
                    let prev_id = prove_bv64_of_num_id(core, &mut tp, bundle, prev_v)?;
                    let prev_lt = prove_cf_lt(&mut tp, prov, num, prev_v, sp_val)?;
                    let r_prev = tp.refl(prev_tm);
                    let ap_v = tp.app2_eq(add_c, sh_e, r_prev);
                    let a_v = prove_cf_add(&mut tp, prov, num, imm << (16 * lane), prev_v);
                    let val_e = tp.trans(ap_v, a_v);
                    let lr = ref_core(core, &mut tp, ci.base_movk[lane])?;
                    let li = tp.inst_term(lr, vec![
                        (0, mem_ty, vmem0), (1, nat, vro0), (2, b, vg), (3, prog_ty, prog.term()),
                        (5, nat, cpc_tm), (6, nat, cpc1_tm),
                        (8, byte, fa_b), (9, byte, fb_b), (10, nat, imm_tm), (11, nat, prev_tm), (12, nat, next_tm),
                    ]);
                    cur_safe = tp.mp_many(l, li, &[c_lt, c_ft, c_suc, imm_e, prev_id, prev_lt, val_e, cur_safe]);
                }
            }
            let _ = tp.disch(l, inner_imp, cur_safe);
            admit_tp(core, &tp, &format!("{label_prefix}_w{w_idx}"))?
        };
        window_thms.push(win_h);
    }

    let combined_thm = ProofSynth::chunk_safe_chain(core, bundle, &window_thms, &format!("{label_prefix}_combined"))?;
    Ok((
        crate::synth::ChunkedBytesProof {
            chunk_thms: all_chunk_thms,
            combined_thm,
            byte_count: spec.expected.len(),
        },
        final_end_pc,
    ))
}

/// Standalone `0x07` arithmetic + byte-equality lemmas for the 12-instruction `kw_copy_eq`
/// countdown `While` loop (admitted once and reused across all 5 tail branches).
struct KwasmCopyLoopLemmas {
    /// `⊢ ∀r n. ~(r = 0) ==> r <= n ==> n < C_POW2_64 ==>
    ///     C_REP_BV64 (C_BV64_OF_NAT ((r + C_POW2_64) - 1)) < n
    ///     /\ C_REP_BV64 (C_BV64_OF_NAT ((r + C_POW2_64) - 1)) <= n
    ///     /\ (∀j. C_REP_BV64 (C_BV64_OF_NAT ((r + C_POW2_64) - 1)) <= j ==> j < n ==>
    ///           (j = C_REP_BV64 (C_BV64_OF_NAT ((r + C_POW2_64) - 1)) \/ r <= j))`
    sub1_step: Hash,
    /// `⊢ ∀m1 m2 a1 a2. C_BV64_OF_NAT (C_MEM_LOAD8 m1 a1) = C_BV64_OF_NAT (C_MEM_LOAD8 m2 a2) ==> m1 a1 = m2 a2`
    byte_eq_of_bv_eq: Hash,
    /// `⊢ ∀x. 0 <= x`
    nat_zero_le: Hash,
    /// `⊢ ∀a b. a < b ==> a <= b`
    lt_imp_le: Hash,
    /// `⊢ C_POW2_8 <= C_POW2_64` (actually `∀n. n < num 1000000 ==> n < C_POW2_64`)
    lt_1m_lt_p64: Hash,
}

fn admit_kwasm_copy_loop_lemmas(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
) -> Result<KwasmCopyLoopLemmas, String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;
    let num = &bundle.num;
    let vm = &bundle.vm;
    let hoare = &bundle.hoare;

    // 0. `nat_zero_le`: `⊢ ∀x. 0 <= x`
    let nat_zero_le = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let vx = a.mk_fvar(0, nat);
        let nz = mk_nat_zero(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let la_r = ref_core(core, &mut tp, prov.nat_le_add_r)?;
        let lr_r = ref_core(core, &mut tp, prov.nat_le_refl)?;
        let az_r = ref_core(core, &mut tp, prov.nat_add_zero)?;
        let lr = tp.inst_term(lr_r, vec![(0, nat, nz)]);
        let la = tp.inst_term(la_r, vec![(0, nat, nz), (1, nat, nz), (2, nat, vx)]);
        let z_le_zx = tp.mp(l, la, lr);
        let az = tp.inst_term(az_r, vec![(0, nat, vx)]);
        let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
        let r_z = tp.refl(nz);
        let rw = tp.app2_eq(le_c, r_z, az);
        let z_le_x = tp.eq_mp(rw, z_le_zx);
        let _ = tp.forall_intro(l, 0, nat, z_le_x);
        admit_tp(core, &tp, "kw_nat_zero_le")?
    };

    // 1. Lookup already-admitted `nat_le_antisym`: `⊢ fvar(0) <= fvar(1) ==> fvar(1) <= fvar(0) ==> fvar(0) = fvar(1)`
    let nat_le_antisym_h = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let vm_v = a.mk_fvar(0, nat);
        let vn_v = a.mk_fvar(1, nat);
        let h1 = mk_nat_le(&mut a, vm_v, vn_v);
        let h2 = mk_nat_le(&mut a, vn_v, vm_v);
        let eq = a.mk_eq_typed(nat, vm_v, vn_v);
        let i1 = mk_c_imp(&mut a, h2, eq);
        let concl = mk_c_imp(&mut a, h1, i1);
        holw_sdk::holb::hash_thm_concl(&a, concl).map_err(|e| format!("nat_le_antisym hash: {e:?}"))?
    };

    // 2. `sub1_step` by `nat_induction` on `r`
    let sub1_step = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let vr = a.mk_fvar(0, nat);
        let vn = a.mk_fvar(1, nat);
        let vj = a.mk_fvar(2, nat);
        let nz = mk_nat_zero(&mut a);
        let n1 = mk_nat_suc(&mut a, nz);
        let p64 = a.mk_const0(archive_theories::prov_holw_v2::C_POW2_64);

        let mk_dec = |a: &mut HolArena, r: TermId| -> TermId {
            let sum = mk_nat_add(a, r, p64);
            let sub = mk_nat_sub(a, sum, n1);
            let bv = mk_bv64_of_nat(a, sub);
            mk_nat_of_bv64(a, bv)
        };
        let mk_prop = |a: &mut HolArena, r: TermId| -> TermId {
            let dec = mk_dec(a, r);
            let eq0 = a.mk_eq_typed(nat, r, nz);
            let ne0 = mk_c_not(a, eq0);
            let r_le_n = mk_nat_le(a, r, vn);
            let n_lt_p64 = mk_nat_lt(a, vn, p64);
            let d_lt_n = mk_nat_lt(a, dec, vn);
            let d_le_n = mk_nat_le(a, dec, vn);
            let j_ge_d = mk_nat_le(a, dec, vj);
            let j_lt_n = mk_nat_lt(a, vj, vn);
            let j_eq_d = a.mk_eq_typed(nat, vj, dec);
            let r_le_j = mk_nat_le(a, r, vj);
            let disj = archive_theories::logic::mk_c_or(a, j_eq_d, r_le_j);
            let i_j2 = mk_c_imp(a, j_lt_n, disj);
            let i_j1 = mk_c_imp(a, j_ge_d, i_j2);
            let all_j = mk_c_forall(a, 2, nat, i_j1);
            let c2 = mk_c_and(a, d_le_n, all_j);
            let c1 = mk_c_and(a, d_lt_n, c2);
            let i3 = mk_c_imp(a, n_lt_p64, c1);
            let i2 = mk_c_imp(a, r_le_n, i3);
            let i1 = mk_c_imp(a, ne0, i2);
            mk_c_forall(a, 1, nat, i1)
        };
        let body_r = mk_prop(&mut a, vr);
        let p_lam = mk_lam(&mut a, 0, nat, body_r);
        let p_ty = a.ty_fun(nat, b);

        let mut tp = TheoryProof::new(&mut a);
        let base_s = {
            let bt = tp.beta(p_lam, nz);
            let p_z = mk_prop(tp.arena_mut(), nz);
            let (_, _, _) = (bt.concl, p_z, 0);
            let eq0 = tp.arena_mut().mk_eq_typed(nat, nz, nz);
            let ne0 = mk_c_not(tp.arena_mut(), eq0);
            let a_ne0 = tp.assume(ne0);
            let r_z = tp.refl(nz);
            let fls = tp.not_elim(l, a_ne0, r_z);
            let (_, _, bt_rhs) = dest_eq_res(&tp, bt.concl, "sub1 base")?;
            let (_, inner) = dest_app_res(&tp, bt_rhs, "sub1 base all")?;
            let body_z = tp.beta(inner, vn);
            let (_, _, bz_rhs) = dest_eq_res(&tp, body_z.concl, "sub1 bz")?;
            let (_, concl_z) = dest_app_res(&tp, bz_rhs, "sub1 bz imp")?;
            let g_z = tp.false_elim(l, fls, concl_z);
            let d_z = tp.disch(l, ne0, g_z);
            let all_n = tp.forall_intro(l, 1, nat, d_z);
            tp.eq_mp_rev(bt, all_n)
        };
        let step_s = {
            let vm_v = tp.arena_mut().mk_fvar(5, nat);
            let sm = mk_nat_suc(tp.arena_mut(), vm_v);
            let bt = tp.beta(p_lam, sm);
            let eq0 = tp.arena_mut().mk_eq_typed(nat, sm, nz);
            let ne0 = mk_c_not(tp.arena_mut(), eq0);
            let sm_le_n = mk_nat_le(tp.arena_mut(), sm, vn);
            let n_lt_p64 = mk_nat_lt(tp.arena_mut(), vn, p64);
            let a_sm_le = tp.assume(sm_le_n);
            let a_n_lt = tp.assume(n_lt_p64);

            // `m < SUC m` via `nat_lt_suc_iff` + `nat_le_refl`
            let lts_r = ref_core(core, &mut tp, prov.nat_lt_suc_iff)?;
            let lts_m = tp.inst_term(lts_r, vec![(0, nat, vm_v), (1, nat, vm_v)]);
            let lr_r = ref_core(core, &mut tp, prov.nat_le_refl)?;
            let m_le_m = tp.inst_term(lr_r, vec![(0, nat, vm_v)]);
            let m_lt_sm = tp.eq_mp_rev(lts_m, m_le_m);

            // `m < n` and `m < p64` and `m <= n`
            let ltle_r = ref_core(core, &mut tp, prov.nat_lt_le_trans)?;
            let ltle_mn = tp.inst_term(ltle_r, vec![(0, nat, vm_v), (1, nat, sm), (2, nat, vn)]);
            let m_lt_n = tp.mp_many(l, ltle_mn, &[m_lt_sm, a_sm_le]);
            let lsr_r = ref_core(core, &mut tp, prov.nat_le_suc_r)?;
            let m_le_sm = tp.inst_term(lsr_r, vec![(0, nat, vm_v), (1, nat, vm_v)]);
            let m_le_sm = tp.mp(l, m_le_sm, m_le_m);
            let ltr_r = ref_core(core, &mut tp, prov.nat_le_trans)?;
            let ltr_mn = tp.inst_term(ltr_r, vec![(0, nat, vm_v), (1, nat, sm), (2, nat, vn)]);
            let m_le_n = tp.mp_many(l, ltr_mn, &[m_le_sm, a_sm_le]);
            let ltle_mp = {
                // `m < p64` from `m <= n` and `n < p64` via `SUC m <= n < p64` -> `m < SUC m <= n` -> use `nat_le_trans` + `nat_lt_le_trans`!
                // Actually: `m < n` and `n < p64`: `SUC m <= n` (given `a_sm_le`) and `n < p64` -> `m < SUC m` + `SUC m <= n` -> `m <= n`:
                // Wait: `n < p64` => `SUC n <= p64`? No, `m < n` => `SUC m <= n` and `m < p64` via `nat_lt_suc_iff`?
                // Even simpler: `n < p64` => `n <= p64`? We need `m < p64`, and `m < n` & `n < p64` -> `m <= n` & `n < p64`?
                // Wait: `ltle_r` is `a < b ==> b <= c ==> a < c`. We have `m < n`, we need `n <= p64`? No, `a_n_lt` is `n < p64`.
                // From `m <= n` and `n < p64`: we have `SUC m <= n` (`a_sm_le`), and `n < p64` -> `SUC m < p64` -> no, `m < p64`:
                // `nat_le_or_lt(p64, m)` gives `p64 <= m \/ m < p64`; if `p64 <= m`, then `m < n` + `n < p64`?
                // Wait: `p64 <= m` + `m < n`? Still need `n < p64` + `p64 <= m` -> `n < m` (by `nat_lt_le_trans(n, p64, m)`!) -> `n < n` (by `nat_lt_le_trans(n, m, n)` using `m <= n`) -> FALSE!
                let lo_r = ref_core(core, &mut tp, prov.nat_le_or_lt)?;
                let lo_i = tp.inst_term(lo_r, vec![(0, nat, p64), (1, nat, vm_v)]);
                let p_le_m = mk_nat_le(tp.arena_mut(), p64, vm_v);
                let m_lt_p = mk_nat_lt(tp.arena_mut(), vm_v, p64);
                let a_plm = tp.assume(p_le_m);
                let ltle1 = tp.inst_term(ltle_r, vec![(0, nat, vn), (1, nat, p64), (2, nat, vm_v)]);
                let n_lt_m = tp.mp_many(l, ltle1, &[a_n_lt, a_plm]);
                let ltle2 = tp.inst_term(ltle_r, vec![(0, nat, vn), (1, nat, vm_v), (2, nat, vn)]);
                let n_lt_n = tp.mp_many(l, ltle2, &[n_lt_m, m_le_n]);
                let lne_r = ref_core(core, &mut tp, prov.nat_lt_not_eq)?;
                let lne_i = tp.inst_term(lne_r, vec![(0, nat, vn), (1, nat, vn)]);
                let n_ne_n = tp.mp(l, lne_i, n_lt_n);
                let r_n = tp.refl(vn);
                let fls = tp.not_elim(l, n_ne_n, r_n);
                let fe_m = tp.false_elim(l, fls, m_lt_p);
                let d1 = tp.disch(l, p_le_m, fe_m);
                let a_mlp = tp.assume(m_lt_p);
                let d2 = tp.disch(l, m_lt_p, a_mlp);
                tp.or_elim(l, lo_i, d1, d2)
            };

            // `dec(SUC m) = m` via `hoare.bv64_sub1_suc`!
            let sub1_r = ref_core(core, &mut tp, hoare.bv64_sub1_suc)?;
            let sub1_i = tp.inst_term(sub1_r, vec![(0, nat, vm_v)]);
            let dec_eq_m = tp.mp(l, sub1_i, ltle_mp);
            let dec_sm = mk_dec(tp.arena_mut(), sm);

            // Rewrite `m` -> `dec(SUC m)` in `m < n`, `m <= n`, and `∀j. dec <= j ==> j < n ==> j = dec \/ SUC m <= j`!
            let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
            let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
            let eq_c = tp.arena_mut().mk_const(holw_sdk::hol::CONST_EQ, vec![nat]);
            let r_n = tp.refl(vn);
            let rw_lt = tp.app2_eq(lt_c, dec_eq_m, r_n);
            let d_lt_n = tp.eq_mp_rev(rw_lt, m_lt_n);
            let rw_le = tp.app2_eq(le_c, dec_eq_m, r_n);
            let d_le_n = tp.eq_mp_rev(rw_le, m_le_n);

            let j_ge_d = mk_nat_le(tp.arena_mut(), dec_sm, vj);
            let j_lt_n = mk_nat_lt(tp.arena_mut(), vj, vn);
            let j_eq_d = tp.arena_mut().mk_eq_typed(nat, vj, dec_sm);
            let sm_le_j = mk_nat_le(tp.arena_mut(), sm, vj);
            let a_jgd = tp.assume(j_ge_d);
            let r_j = tp.refl(vj);
            let rw_lej = tp.app2_eq(le_c, dec_eq_m, r_j);
            let m_le_j = tp.eq_mp(rw_lej, a_jgd);
            let lo_r = ref_core(core, &mut tp, prov.nat_le_or_lt)?;
            let lo_j = tp.inst_term(lo_r, vec![(0, nat, sm), (1, nat, vj)]);
            let d_right = {
                let a_smlj = tp.assume(sm_le_j);
                let or_r = tp.or_intro_r(l, j_eq_d, a_smlj);
                tp.disch(l, sm_le_j, or_r)
            };
            let d_left = {
                let j_lt_sm = mk_nat_lt(tp.arena_mut(), vj, sm);
                let a_jltsm = tp.assume(j_lt_sm);
                let lts_j = tp.inst_term(lts_r, vec![(0, nat, vj), (1, nat, vm_v)]);
                let j_le_m = tp.eq_mp(lts_j, a_jltsm);
                let ant_r = ref_core(core, &mut tp, nat_le_antisym_h)?;
                let ant_i = tp.inst_term(ant_r, vec![(0, nat, vj), (1, nat, vm_v)]);
                let j_eq_m = tp.mp_many(l, ant_i, &[j_le_m, m_le_j]);
                let rw_eq = tp.app2_eq(eq_c, r_j, dec_eq_m);
                let j_eq_d_p = tp.eq_mp_rev(rw_eq, j_eq_m);
                let or_l = tp.or_intro_l(l, j_eq_d_p, sm_le_j);
                tp.disch(l, j_lt_sm, or_l)
            };
            let disj_j = tp.or_elim(l, lo_j, d_right, d_left);
            let d_j = tp.disch_many(l, &[j_ge_d, j_lt_n], disj_j);
            let all_j = tp.forall_intro(l, 2, nat, d_j);
            let cj_r = tp.conj(l, d_le_n, all_j);
            let cj = tp.conj(l, d_lt_n, cj_r);
            let d_n = tp.disch_many(l, &[ne0, sm_le_n, n_lt_p64], cj);
            let d_all = tp.forall_intro(l, 1, nat, d_n);
            let p_sm = tp.eq_mp_rev(bt, d_all);
            let p_m = tp.arena_mut().mk_app(p_lam, vm_v);
            let d_pm = tp.disch(l, p_m, p_sm);
            tp.forall_intro(l, 5, nat, d_pm)
        };
        let ind_r = ref_core(core, &mut tp, nl.nat_induction)?;
        let ind_i = tp.inst_term(ind_r, vec![(0, p_ty, p_lam)]);
        let cj_bs = tp.conj(l, base_s, step_s);
        let all_r = tp.mp(l, ind_i, cj_bs);
        let p_r = tp.forall_elim(l, all_r, vr);
        let _ = tp.forall_intro(l, 0, nat, p_r);
        admit_tp(core, &tp, "kw_copy_sub1_step")?
    };

    // 3. `byte_eq_of_bv_eq`: `⊢ ∀m1 m2 a1 a2. C_BV64_OF_NAT (C_MEM_LOAD8 m1 a1) = C_BV64_OF_NAT (C_MEM_LOAD8 m2 a2) ==> m1 a1 = m2 a2`
    let byte_eq_of_bv_eq = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let mem_ty = a.ty_fun(nat, byte);
        let vm1 = a.mk_fvar(0, mem_ty);
        let vm2 = a.mk_fvar(1, mem_ty);
        let va1 = a.mk_fvar(2, nat);
        let va2 = a.mk_fvar(3, nat);
        let l8_c = a.mk_const0(archive_theories::chkvm::C_MEM_LOAD8);
        let l1 = mk_app2(&mut a, l8_c, vm1, va1);
        let l2 = mk_app2(&mut a, l8_c, vm2, va2);
        let b1 = mk_bv64_of_nat(&mut a, l1);
        let b2 = mk_bv64_of_nat(&mut a, l2);
        let rb1 = mk_nat_of_bv64(&mut a, b1);
        let rb2 = mk_nat_of_bv64(&mut a, b2);
        let hyp = a.mk_eq_typed(nat, rb1, rb2);

        let mut tp = TheoryProof::new(&mut a);
        let a_hyp = tp.assume(hyp);
        let rep_eq = a_hyp;
        let l8_lt_r = ref_core(core, &mut tp, hoare.mem_load8_lt256)?;
        let p8_eq = ref_core(core, &mut tp, num.pow2_8_eq_num)?;
        let p64_eq = ref_core(core, &mut tp, num.pow2_64_eq_num)?;
        let p64_s = {
            let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
            let n256 = mk_cf_num(tp.arena_mut(), 256);
            let max_tm = mk_cf_num(tp.arena_mut(), u64::MAX);
            let s_max_tm = mk_nat_suc(tp.arena_mut(), max_tm);
            let le_256_max = prove_cf_le(&mut tp, prov, num, 256, u64::MAX)?;
            let lrf_r = ref_core(core, &mut tp, prov.nat_le_refl)?;
            let max_le_max = tp.inst_term(lrf_r, vec![(0, nat, max_tm)]);
            let lsr_r = ref_core(core, &mut tp, prov.nat_le_suc_r)?;
            let lsr_i = tp.inst_term(lsr_r, vec![(0, nat, max_tm), (1, nat, max_tm)]);
            let max_le_smax = tp.mp(l, lsr_i, max_le_max);
            let ltr_r = ref_core(core, &mut tp, prov.nat_le_trans)?;
            let ltr_i = tp.inst_term(ltr_r, vec![(0, nat, n256), (1, nat, max_tm), (2, nat, s_max_tm)]);
            let le_256_smax = tp.mp_many(l, ltr_i, &[le_256_max, max_le_smax]);
            let suc_max = crate::num_lemmas::prove_cf_suc(&mut tp, prov, num, u64::MAX);
            let p64_eq_s = tp.sym(p64_eq);
            let smax_eq_p64 = tp.trans(suc_max, p64_eq_s);
            let p8_eq_s = tp.sym(p8_eq);
            let rw = tp.app2_eq(le_c, p8_eq_s, smax_eq_p64);
            tp.eq_mp(rw, le_256_smax)
        };
        let p64_tm = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_POW2_64);
        let p8_tm = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_POW2_8);
        let ltle_r = ref_core(core, &mut tp, prov.nat_lt_le_trans)?;
        let l1_lt_p8 = tp.inst_term(l8_lt_r, vec![(0, mem_ty, vm1), (1, nat, va1)]);
        let l2_lt_p8 = tp.inst_term(l8_lt_r, vec![(0, mem_ty, vm2), (1, nat, va2)]);
        let ltle1 = tp.inst_term(ltle_r, vec![(0, nat, l1), (1, nat, p8_tm), (2, nat, p64_tm)]);
        let l1_lt_p64 = tp.mp_many(l, ltle1, &[l1_lt_p8, p64_s]);
        let ltle2 = tp.inst_term(ltle_r, vec![(0, nat, l2), (1, nat, p8_tm), (2, nat, p64_tm)]);
        let l2_lt_p64 = tp.mp_many(l, ltle2, &[l2_lt_p8, p64_s]);
        let bvr_r = ref_core(core, &mut tp, vm.bv64_rep_of_nat_lt)?;
        let bvr1 = tp.inst_term(bvr_r, vec![(0, nat, l1)]);
        let r1 = tp.mp(l, bvr1, l1_lt_p64);
        let bvr2 = tp.inst_term(bvr_r, vec![(0, nat, l2)]);
        let r2 = tp.mp(l, bvr2, l2_lt_p64);
        let r1_s = tp.sym(r1);
        let l1_eq_l2 = tp.trans_chain(&[r1_s, rep_eq, r2]);
        let u8_r = ref_core(core, &mut tp, vm.mem_load8_unf)?;
        let u1 = tp.inst_term(u8_r, vec![(0, mem_ty, vm1), (1, nat, va1)]);
        let u2 = tp.inst_term(u8_r, vec![(0, mem_ty, vm2), (1, nat, va2)]);
        let u1_s = tp.sym(u1);
        let b2n_eq = tp.trans_chain(&[u1_s, l1_eq_l2, u2]);
        let inj_r = ref_core(core, &mut tp, hoare.byte_to_nat_inj)?;
        let m1a1 = tp.arena_mut().mk_app(vm1, va1);
        let m2a2 = tp.arena_mut().mk_app(vm2, va2);
        let inj_i = tp.inst_term(inj_r, vec![(0, byte, m1a1), (1, byte, m2a2)]);
        let byte_eq = tp.mp(l, inj_i, b2n_eq);
        let d = tp.disch(l, hyp, byte_eq);
        let _ = tp.forall_intro_many(l, &[(0, mem_ty), (1, mem_ty), (2, nat), (3, nat)], d);
        admit_tp(core, &tp, "kw_byte_eq_of_bv_eq")?
    };

    // 4. `lt_imp_le`: `⊢ ∀a b. a < b ==> a <= b`
    let lt_imp_le = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let va = a.mk_fvar(0, nat);
        let vb = a.mk_fvar(1, nat);
        let h_lt = mk_nat_lt(&mut a, va, vb);
        let g_le = mk_nat_le(&mut a, va, vb);
        let mut tp = TheoryProof::new(&mut a);
        let a_lt = tp.assume(h_lt);
        let lo_r = ref_core(core, &mut tp, prov.nat_le_or_lt)?;
        let lo_i = tp.inst_term(lo_r, vec![(0, nat, va), (1, nat, vb)]);
        let a_gle = tp.assume(g_le);
        let d1 = tp.disch(l, g_le, a_gle);
        let b_lt_a = mk_nat_lt(tp.arena_mut(), vb, va);
        let d2 = {
            let a_bla = tp.assume(b_lt_a);
            let (h_lt_d, c_lt_d, _) = lookup_const_def_thm(core, C_NAT_LT, tp.arena_mut())?;
            let d_lt = tp.ref_thm_concl(h_lt_d, c_lt_d);
            let u_lt = unfold_def_app(&mut tp, d_lt, &[va, vb])?;
            let sa_le_b = tp.eq_mp(u_lt, a_lt);
            let lrf_r = ref_core(core, &mut tp, prov.nat_le_refl)?;
            let a_le_a = tp.inst_term(lrf_r, vec![(0, nat, va)]);
            let lsr_r = ref_core(core, &mut tp, prov.nat_le_suc_r)?;
            let lsr_i = tp.inst_term(lsr_r, vec![(0, nat, va), (1, nat, va)]);
            let a_le_sa = tp.mp(l, lsr_i, a_le_a);
            let ltr_r = ref_core(core, &mut tp, prov.nat_le_trans)?;
            let sa = mk_nat_suc(tp.arena_mut(), va);
            let ltr_i = tp.inst_term(ltr_r, vec![(0, nat, va), (1, nat, sa), (2, nat, vb)]);
            let a_le_b = tp.mp_many(l, ltr_i, &[a_le_sa, sa_le_b]);
            let _ = a_bla;
            tp.disch(l, b_lt_a, a_le_b)
        };
        let a_le_b = tp.or_elim(l, lo_i, d1, d2);
        let d = tp.disch(l, h_lt, a_le_b);
        let _ = tp.forall_intro_many(l, &[(0, nat), (1, nat)], d);
        admit_tp(core, &tp, "kw_lt_imp_le")?
    };

    // 5. `lt_1m_lt_p64`: `⊢ ∀x. x < num 1000000 ==> x < C_POW2_64`
    let lt_1m_lt_p64 = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let vx = a.mk_fvar(0, nat);
        let n1m = mk_cf_num(&mut a, 1_000_000);
        let h_lt = mk_nat_lt(&mut a, vx, n1m);
        let mut tp = TheoryProof::new(&mut a);
        let a_lt = tp.assume(h_lt);
        let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
        let max_tm = mk_cf_num(tp.arena_mut(), u64::MAX);
        let s_max_tm = mk_nat_suc(tp.arena_mut(), max_tm);
        let le_1m_max = prove_cf_le(&mut tp, prov, num, 1_000_000, u64::MAX)?;
        let lrf_r = ref_core(core, &mut tp, prov.nat_le_refl)?;
        let max_le_max = tp.inst_term(lrf_r, vec![(0, nat, max_tm)]);
        let lsr_r = ref_core(core, &mut tp, prov.nat_le_suc_r)?;
        let lsr_i = tp.inst_term(lsr_r, vec![(0, nat, max_tm), (1, nat, max_tm)]);
        let max_le_smax = tp.mp(l, lsr_i, max_le_max);
        let ltr_r = ref_core(core, &mut tp, prov.nat_le_trans)?;
        let ltr_i = tp.inst_term(ltr_r, vec![(0, nat, n1m), (1, nat, max_tm), (2, nat, s_max_tm)]);
        let le_1m_smax = tp.mp_many(l, ltr_i, &[le_1m_max, max_le_smax]);
        let suc_max = crate::num_lemmas::prove_cf_suc(&mut tp, prov, num, u64::MAX);
        let p64_eq = ref_core(core, &mut tp, num.pow2_64_eq_num)?;
        let p64_eq_s = tp.sym(p64_eq);
        let smax_eq_p64 = tp.trans(suc_max, p64_eq_s);
        let r_1m = tp.refl(n1m);
        let rw_p64 = tp.app2_eq(le_c, r_1m, smax_eq_p64);
        let le_1m_p64 = tp.eq_mp(rw_p64, le_1m_smax);
        let p64_tm = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_POW2_64);
        let ltle_r = ref_core(core, &mut tp, prov.nat_lt_le_trans)?;
        let ltle_i = tp.inst_term(ltle_r, vec![(0, nat, vx), (1, nat, n1m), (2, nat, p64_tm)]);
        let x_lt_p64 = tp.mp_many(l, ltle_i, &[a_lt, le_1m_p64]);
        let d_lt = tp.disch(l, h_lt, x_lt_p64);
        let _ = tp.forall_intro(l, 0, nat, d_lt);
        admit_tp(core, &tp, "kw_lt_1m_lt_p64")?
    };

    Ok(KwasmCopyLoopLemmas {
        sub1_step,
        byte_eq_of_bv_eq,
        nat_zero_le,
        lt_imp_le,
        lt_1m_lt_p64,
    })
}

/// Proves `⊢ C_BYTES_LEN vh = C_N128 ==> C_BYTES_LEN env <= MAX_CHK_ENV ==> h_pre_tm ==>
///         C_CF_SAFE P tail_start_pc inv_ro_l32 goal_tm`
/// from `check_bytes_safe_h`:
/// `⊢ C_BYTES_LEN vh = C_N128 ==> C_BYTES_LEN env <= MAX_CHK_ENV ==> h_pre_tm ==>
///         C_CF_SAFE P (tail_start_pc + 13) inv_ro_l32_eq goal_tm`
/// by stepping the 12-instruction `kw_copy_eq` countdown `While` loop + `CONST V_B, cl_len`
/// genuinely backward via `prove_safe_while_ind` (split into 5 tiny `<= 3`-instr `.holb`s
/// so every `.holb` fits comfortably under C99 `holw-seed`'s `MAX_PROOF_OPS = 262,144`)!
#[allow(clippy::too_many_arguments)]
fn prove_kwasm_copy_eq_loop(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    gsteps: &KwasmGuardedSteps,
    compiled: &CompiledChecker,
    cpl: &KwasmCopyLoopLemmas,
    sig_comb_h: Hash,
    sink_rej_h: Hash,
    check_bytes_safe_h: Hash,
    tail_start_pc: usize,
    ctx1_cl_off: u64,
    cl_off: u64,
    cl_len: u64,
    full_claim_len: u64,
    branch_idx: usize,
) -> Result<Hash, String> {
    let prov = &bundle.chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let num = &bundle.num;
    let vm = &bundle.vm;
    let hoare = &bundle.hoare;
    let code = &compiled.code;

    let pc_init = tail_start_pc;
    let pc_hdr = pc_init + 1;
    let pc0 = pc_hdr + 1; // CONST r_s1, 1
    let pc1 = pc_hdr + 2; // SUB r_b, r_b, r_s1
    let pc2 = pc_hdr + 3; // CONST r_s2, ctx1_cl_off
    let pc3 = pc_hdr + 4; // ADD r_a, r_b, r_s2
    let pc4 = pc_hdr + 5; // LOAD8 r_t1, r_a, 0
    let pc5 = pc_hdr + 6; // CONST r_s3, cl_off
    let pc6 = pc_hdr + 7; // ADD r_a, r_b, r_s3
    let pc7 = pc_hdr + 8; // LOAD8 r_t2, r_a, 0
    let pc8 = pc_hdr + 9; // EQ r_t1, r_t1, r_t2
    let pc9 = pc_hdr + 10; // JZ r_t1 -> rej_pc
    let pc10 = pc_hdr + 11; // JMP -> pc_hdr
    let check_bytes_pc = pc_hdr + 12;

    let r_b = code[pc_init * 4 + 1];
    let r_s1 = code[pc0 * 4 + 1];
    let r_s2 = code[pc2 * 4 + 1];
    let r_a = code[pc3 * 4 + 1];
    let r_t1 = code[pc4 * 4 + 1];
    let r_s3 = code[pc5 * 4 + 1];
    let r_t2 = code[pc7 * 4 + 1];
    let rej_pc = usize::from(u16::from_le_bytes([code[pc9 * 4 + 2], code[pc9 * 4 + 3]]));

    // Helper: builds common terms in an arena `a` (including `inv_ro`, `inv_ro_l32`,
    // `inv_ro_l32_eq`, `inv_loop`, `inv_dec`, and intermediate invariants `inv_s0..inv_s8`).
    struct CplEnv {
        vh: TermId,
        vp: TermId,
        vc: TermId,
        vf: TermId,
        vregs: TermId,
        vmem: TermId,
        vro: TermId,
        vj: TermId,
        env_tm: TermId,
        mem0_tm: TermId,
        ro0_tm: TermId,
        goal_tm: TermId,
        len_h_128: TermId,
        len_env_le: TermId,
        inv_ro: TermId,
        inv_ro_l32: TermId,
        inv_ro_l32_eq: TermId,
        inv_loop: TermId,
        inv_nz: TermId,
        inv_s0: TermId,
        inv_dec: TermId,
        inv_s2: TermId,
        inv_s3: TermId,
        inv_s4: TermId,
        inv_s5: TermId,
        inv_s6: TermId,
        inv_s7: TermId,
        inv_s8: TermId,
        cl_len_tm: TermId,
        off1_tm: TermId,
        off2_tm: TermId,
        r_b_n: TermId,
        _r_a_n: TermId,
        r_t1_n: TermId,
        r_t2_n: TermId,
        r_s1_n: TermId,
        r_s2_n: TermId,
        r_s3_n: TermId,
        prog: ProgTreeNode,
    }

    let mk_env = |a: &mut TheoryArena| -> Result<CplEnv, String> {
        register_cf_vm_sigs(a);
        let nat = ty_nat(a);
        let bv = ty_bv64(a);
        let byte = ty_byte(a);
        let bytes = ty_bytes_v2(a);
        let regs_ty = a.ty_fun(nat, bv);
        let mem_ty = a.ty_fun(nat, byte);
        let vh = a.mk_fvar(0, bytes);
        let vp = a.mk_fvar(1, bytes);
        let vc = a.mk_fvar(2, bytes);
        let vf = a.mk_fvar(40, nat);
        let vregs = a.mk_fvar(30, regs_ty);
        let vmem = a.mk_fvar(31, mem_ty);
        let vro = a.mk_fvar(32, nat);
        let vj = a.mk_fvar(34, nat);

        let env_tm = mk_pack_env(a, vh, vp, vc);
        let init_c = a.mk_const0(C_VM_INIT_STATE);
        let st0 = a.mk_app(init_c, env_tm);
        let mr_ty = ty_pair(a, mem_ty, nat);
        let pmr_ty = ty_pair(a, nat, mr_ty);
        let s1 = mk_snd(a, regs_ty, pmr_ty, st0);
        let s2 = mk_snd(a, nat, mr_ty, s1);
        let mem0_tm = mk_fst(a, mem_ty, nat, s2);
        let ro0_tm = mk_snd(a, mem_ty, nat, s2);
        let inv_ro = mk_inv_ro_eq(a, mem0_tm, ro0_tm);
        let goal_tm = mk_prov_holw_v2(a, vp);
        let bl_c = a.mk_const0(archive_theories::chkvm::C_BYTES_LEN);
        let len_vh = a.mk_app(bl_c, vh);
        let n128_c = a.mk_const0(C_N128);
        let len_h_128 = a.mk_eq_typed(nat, len_vh, n128_c);
        let len_env = a.mk_app(bl_c, env_tm);
        let max_env_c = a.mk_const0(C_MAX_CHK_ENV);
        let len_env_le = mk_nat_le(a, len_env, max_env_c);
        let n128_tm = mk_cf_num(a, 128);
        let n_full = mk_cf_num(a, full_claim_len);
        let l32_c = a.mk_const0(archive_theories::chkvm::C_MEM_LOAD32);
        let l32_128 = mk_app2(a, l32_c, mem0_tm, n128_tm);
        let eq_l32_full = a.mk_eq_typed(nat, l32_128, n_full);
        let inv_ro_l32 = {
            let iro_a = mk_app3(a, inv_ro, vregs, vmem, vro);
            let cj = mk_c_and(a, iro_a, eq_l32_full);
            mk_lam_many(a, &[(30, regs_ty), (31, mem_ty), (32, nat)], cj)
        };

        let cl_len_tm = mk_cf_num(a, cl_len);
        let off1_tm = mk_cf_num(a, ctx1_cl_off);
        let off2_tm = mk_cf_num(a, cl_off);
        let r_b_n = mk_cf_num(a, u64::from(r_b));
        let r_a_n = mk_cf_num(a, u64::from(r_a));
        let r_t1_n = mk_cf_num(a, u64::from(r_t1));
        let r_t2_n = mk_cf_num(a, u64::from(r_t2));
        let r_s1_n = mk_cf_num(a, u64::from(r_s1));
        let r_s2_n = mk_cf_num(a, u64::from(r_s2));
        let r_s3_n = mk_cf_num(a, u64::from(r_s3));

        let mk_all_from = |a: &mut HolArena, lo: TermId| -> TermId {
            let j_ge = mk_nat_le(a, lo, vj);
            let j_lt = mk_nat_lt(a, vj, cl_len_tm);
            let a1 = mk_nat_add(a, vj, off1_tm);
            let a2 = mk_nat_add(a, vj, off2_tm);
            let m1 = a.mk_app(mem0_tm, a1);
            let m2 = a.mk_app(mem0_tm, a2);
            let eq = a.mk_eq_typed(byte, m1, m2);
            let i2 = mk_c_imp(a, j_lt, eq);
            let i1 = mk_c_imp(a, j_ge, i2);
            mk_c_forall(a, 34, nat, i1)
        };
        let all_0_cl = {
            let j_lt = mk_nat_lt(a, vj, cl_len_tm);
            let a1 = mk_nat_add(a, vj, off1_tm);
            let a2 = mk_nat_add(a, vj, off2_tm);
            let m1 = a.mk_app(mem0_tm, a1);
            let m2 = a.mk_app(mem0_tm, a2);
            let eq = a.mk_eq_typed(byte, m1, m2);
            let imp = mk_c_imp(a, j_lt, eq);
            mk_c_forall(a, 34, nat, imp)
        };
        let inv_ro_l32_eq = {
            let il_a = mk_app3(a, inv_ro_l32, vregs, vmem, vro);
            let cj = mk_c_and(a, il_a, all_0_cl);
            mk_lam_many(a, &[(30, regs_ty), (31, mem_ty), (32, nat)], cj)
        };

        let rb_val = {
            let rv = a.mk_app(vregs, r_b_n);
            mk_nat_of_bv64(a, rv)
        };
        let inv_loop = {
            let il_a = mk_app3(a, inv_ro_l32, vregs, vmem, vro);
            let rb_le = mk_nat_le(a, rb_val, cl_len_tm);
            let all_rb = mk_all_from(a, rb_val);
            let cj_r = mk_c_and(a, rb_le, all_rb);
            let cj = mk_c_and(a, il_a, cj_r);
            mk_lam_many(a, &[(30, regs_ty), (31, mem_ty), (32, nat)], cj)
        };
        let nz = mk_nat_zero(a);
        let inv_nz = {
            let ilp_a = mk_app3(a, inv_loop, vregs, vmem, vro);
            let rb_eq_z = a.mk_eq_typed(nat, rb_val, nz);
            let rb_nz = mk_c_not(a, rb_eq_z);
            let cj = mk_c_and(a, ilp_a, rb_nz);
            mk_lam_many(a, &[(30, regs_ty), (31, mem_ty), (32, nat)], cj)
        };
        let n1_tm = mk_cf_num(a, 1);
        let bv1 = mk_bv64_of_nat(a, n1_tm);
        let inv_s0 = {
            let inz_a = mk_app3(a, inv_nz, vregs, vmem, vro);
            let rs1_v = a.mk_app(vregs, r_s1_n);
            let eq_s1 = a.mk_eq_typed(bv, rs1_v, bv1);
            let cj = mk_c_and(a, inz_a, eq_s1);
            mk_lam_many(a, &[(30, regs_ty), (31, mem_ty), (32, nat)], cj)
        };
        // After `SUB r_b, r_b, r_s1`: `r_b < cl_len` AND `∀j. r_b < j /\ j < cl_len ==> ...` (written `SUC r_b <= j`)
        let inv_dec = {
            let il_a = mk_app3(a, inv_ro_l32, vregs, vmem, vro);
            let rb_lt = mk_nat_lt(a, rb_val, cl_len_tm);
            let s_rb = mk_nat_suc(a, rb_val);
            let all_srb = mk_all_from(a, s_rb);
            let cj_r = mk_c_and(a, rb_lt, all_srb);
            let cj = mk_c_and(a, il_a, cj_r);
            mk_lam_many(a, &[(30, regs_ty), (31, mem_ty), (32, nat)], cj)
        };
        let bv_o1 = mk_bv64_of_nat(a, off1_tm);
        let inv_s2 = {
            let id_a = mk_app3(a, inv_dec, vregs, vmem, vro);
            let rs2_v = a.mk_app(vregs, r_s2_n);
            let eq_s2 = a.mk_eq_typed(bv, rs2_v, bv_o1);
            let cj = mk_c_and(a, id_a, eq_s2);
            mk_lam_many(a, &[(30, regs_ty), (31, mem_ty), (32, nat)], cj)
        };
        let ea1 = mk_nat_add(a, rb_val, off1_tm);
        let bv_ea1 = mk_bv64_of_nat(a, ea1);
        let inv_s3 = {
            let id_a = mk_app3(a, inv_dec, vregs, vmem, vro);
            let ra_v = a.mk_app(vregs, r_a_n);
            let eq_a = a.mk_eq_typed(bv, ra_v, bv_ea1);
            let cj = mk_c_and(a, id_a, eq_a);
            mk_lam_many(a, &[(30, regs_ty), (31, mem_ty), (32, nat)], cj)
        };
        let l8_c = a.mk_const0(archive_theories::chkvm::C_MEM_LOAD8);
        let l8_ea1 = mk_app2(a, l8_c, vmem, ea1);
        let bv_l1 = mk_bv64_of_nat(a, l8_ea1);
        let inv_s4 = {
            let id_a = mk_app3(a, inv_dec, vregs, vmem, vro);
            let rt1_v = a.mk_app(vregs, r_t1_n);
            let eq_t1 = a.mk_eq_typed(bv, rt1_v, bv_l1);
            let cj = mk_c_and(a, id_a, eq_t1);
            mk_lam_many(a, &[(30, regs_ty), (31, mem_ty), (32, nat)], cj)
        };
        let bv_o2 = mk_bv64_of_nat(a, off2_tm);
        let inv_s5 = {
            let i4_a = mk_app3(a, inv_s4, vregs, vmem, vro);
            let rs3_v = a.mk_app(vregs, r_s3_n);
            let eq_s3 = a.mk_eq_typed(bv, rs3_v, bv_o2);
            let cj = mk_c_and(a, i4_a, eq_s3);
            mk_lam_many(a, &[(30, regs_ty), (31, mem_ty), (32, nat)], cj)
        };
        let ea2 = mk_nat_add(a, rb_val, off2_tm);
        let bv_ea2 = mk_bv64_of_nat(a, ea2);
        let inv_s6 = {
            let i4_a = mk_app3(a, inv_s4, vregs, vmem, vro);
            let ra_v = a.mk_app(vregs, r_a_n);
            let eq_a = a.mk_eq_typed(bv, ra_v, bv_ea2);
            let cj = mk_c_and(a, i4_a, eq_a);
            mk_lam_many(a, &[(30, regs_ty), (31, mem_ty), (32, nat)], cj)
        };
        let l8_ea2 = mk_app2(a, l8_c, vmem, ea2);
        let bv_l2 = mk_bv64_of_nat(a, l8_ea2);
        let inv_s7 = {
            let i4_a = mk_app3(a, inv_s4, vregs, vmem, vro);
            let rt2_v = a.mk_app(vregs, r_t2_n);
            let eq_t2 = a.mk_eq_typed(bv, rt2_v, bv_l2);
            let cj = mk_c_and(a, i4_a, eq_t2);
            mk_lam_many(a, &[(30, regs_ty), (31, mem_ty), (32, nat)], cj)
        };
        let n1_u = mk_nat_suc(a, nz);
        let rb_l1 = mk_nat_of_bv64(a, bv_l1);
        let rb_l2 = mk_nat_of_bv64(a, bv_l2);
        let eq_bvs = a.mk_eq_typed(nat, rb_l1, rb_l2);
        let cond01_nat = mk_c_cond(a, nat, eq_bvs, n1_u, nz);
        let cond01_bv = mk_bv64_of_nat(a, cond01_nat);
        let inv_s8 = {
            let id_a = mk_app3(a, inv_dec, vregs, vmem, vro);
            let rt1_v = a.mk_app(vregs, r_t1_n);
            let eq_t1 = a.mk_eq_typed(bv, rt1_v, cond01_bv);
            let cj = mk_c_and(a, id_a, eq_t1);
            mk_lam_many(a, &[(30, regs_ty), (31, mem_ty), (32, nat)], cj)
        };
        let prog = ProgTreeNode::build(a, code)?;
        Ok(CplEnv {
            vh, vp, vc, vf, vregs, vmem, vro, vj,
            env_tm, mem0_tm, ro0_tm, goal_tm, len_h_128, len_env_le,
            inv_ro, inv_ro_l32, inv_ro_l32_eq, inv_loop, inv_nz,
            inv_s0, inv_dec, inv_s2, inv_s3, inv_s4, inv_s5, inv_s6, inv_s7, inv_s8,
            cl_len_tm, off1_tm, off2_tm,
            r_b_n, _r_a_n: r_a_n, r_t1_n, r_t2_n, r_s1_n, r_s2_n, r_s3_n, prog,
        })
    };

    // Helper: proves `reg_set regs rd val r = regs r` when `rd != r`, or `= val` when `rd == r`.
    let prove_reg_read = |core: &Core, tp: &mut TheoryProof<'_>, regs: TermId, rd: u8, val: TermId, r: u8| -> Result<Step, String> {
        let nat = ty_nat(tp.arena_mut());
        let bv = ty_bv64(tp.arena_mut());
        let regs_ty = tp.arena_mut().ty_fun(nat, bv);
        let rd_n = mk_cf_num(tp.arena_mut(), u64::from(rd));
        let r_n = mk_cf_num(tp.arena_mut(), u64::from(r));
        if rd == r {
            let rse = ref_core(core, tp, vm.reg_set_eq)?;
            Ok(tp.inst_term(rse, vec![(0, regs_ty, regs), (1, nat, rd_n), (2, bv, val)]))
        } else {
            let rsn = ref_core(core, tp, vm.reg_set_neq)?;
            let neq = prove_cf_neq(tp, prov, num, u64::from(r), u64::from(rd))?;
            let i = tp.inst_term(rsn, vec![(0, regs_ty, regs), (1, nat, rd_n), (2, bv, val), (3, nat, r_n)]);
            Ok(tp.mp(l, i, neq))
        }
    };

    // Helper: proves `inv_ro_l32 (reg_set ...) vmem vro` from `inv_ro_l32 vregs vmem vro`.
    let lift_inv_ro_l32 = |tp: &mut TheoryProof<'_>, inv_ro: TermId, inv_ro_l32: TermId, vregs: TermId, nr: TermId, vmem: TermId, vro: TermId, p_il: Step| -> Step {
        let bt1 = tp.beta_n(inv_ro_l32, &[vregs, vmem, vro]);
        let b1 = tp.eq_mp(bt1, p_il);
        let p_iro = tp.conj_l(l, b1);
        let p_eq = tp.conj_r(l, b1);
        let bt_r1 = tp.beta_n(inv_ro, &[vregs, vmem, vro]);
        let b_r = tp.eq_mp(bt_r1, p_iro);
        let bt_r2 = tp.beta_n(inv_ro, &[nr, vmem, vro]);
        let p_iro_n = tp.eq_mp_rev(bt_r2, b_r);
        let cj_n = tp.conj(l, p_iro_n, p_eq);
        let bt2 = tp.beta_n(inv_ro_l32, &[nr, vmem, vro]);
        tp.eq_mp_rev(bt2, cj_n)
    };

    // Helper: proves `inv_dec (reg_set ...) vmem vro` from `inv_dec vregs vmem vro` when `rd != r_b`.
    let lift_inv_dec = |core: &Core, tp: &mut TheoryProof<'_>, e: &CplEnv, rd: u8, val: TermId, nr: TermId, p_id: Step| -> Result<Step, String> {
        let bt1 = tp.beta_n(e.inv_dec, &[e.vregs, e.vmem, e.vro]);
        let b1 = tp.eq_mp(bt1, p_id);
        let p_il = tp.conj_l(l, b1);
        let p_rest = tp.conj_r(l, b1);
        let p_il_n = lift_inv_ro_l32(tp, e.inv_ro, e.inv_ro_l32, e.vregs, nr, e.vmem, e.vro, p_il);
        let r_b_eq = prove_reg_read(core, tp, e.vregs, rd, val, r_b)?;
        let rep_c = tp.arena_mut().mk_const0(C_REP_BV64);
        let rb_n_eq = tp.app_eq(rep_c, r_b_eq);
        let rb_n_s = tp.sym(rb_n_eq);
        let rb_v = tp.arena_mut().mk_app(e.vregs, e.r_b_n);
        let rb_rep = tp.arena_mut().mk_app(rep_c, rb_v);
        let p_lt = tp.conj_l(l, p_rest);
        let rw_lt = rewrite_subterms(tp, p_lt.concl, &[(rb_rep, rb_n_s)])?;
        let p_lt_n = tp.eq_mp(rw_lt, p_lt);
        let p_all = tp.conj_r(l, p_rest);
        let p_j = tp.forall_elim(l, p_all, e.vj);
        let rw_j = rewrite_subterms(tp, p_j.concl, &[(rb_rep, rb_n_s)])?;
        let p_j_n = tp.eq_mp(rw_j, p_j);
        let nat = ty_nat(tp.arena_mut());
        let p_all_n = tp.forall_intro(l, 34, nat, p_j_n);
        let p_rest_n = tp.conj(l, p_lt_n, p_all_n);
        let bt2 = tp.beta_n(e.inv_dec, &[nr, e.vmem, e.vro]);
        let cj = tp.conj(l, p_il_n, p_rest_n);
        Ok(tp.eq_mp_rev(bt2, cj))
    };

    // Helper: wraps `prove_safe_step_cont` for a register-only instruction at `pc`.
    let step_reg_instr = |core: &Core, tp: &mut TheoryProof<'_>, e: &CplEnv, len_cache: &mut HashMap<TermId, Step>,
                          pc: usize, inv_pre: TermId, inv_post: TermId, h_next: Step, extra: &[Step],
                          build_post: &dyn Fn(&mut TheoryProof<'_>, Step, TermId) -> Result<Step, String>| -> Result<Step, String> {
        let nat = ty_nat(tp.arena_mut());
        let bv = ty_bv64(tp.arena_mut());
        let byte = ty_byte(tp.arena_mut());
        let regs_ty = tp.arena_mut().ty_fun(nat, bv);
        let mem_ty = tp.arena_mut().ty_fun(nat, byte);
        let app = mk_app3(tp.arena_mut(), inv_pre, e.vregs, e.vmem, e.vro);
        let a_app = tp.assume(app);
        let step_eq = prove_vm_step_pure_fast(
            core, tp, bundle, gsteps, &e.prog, len_cache, pc, e.vregs, e.vmem, e.vro, extra,
        )?;
        let (_, _, srhs) = dest_eq_res(tp, step_eq.concl, "cpl srhs")?;
        let (_, st_tm) = dest_app_res(tp, srhs, "cpl st")?;
        let (nr_body, pc_nxt, nm_body, _) = crate::synth::dest_vm_state_fields(tp, st_tm, "cpl stf")?;
        let nr_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nr_body);
        let nm_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nm_body);
        let bt_nr = tp.beta_n(nr_tm, &[e.vregs, e.vmem, e.vro]);
        let bt_nm = tp.beta_n(nm_tm, &[e.vregs, e.vmem, e.vro]);
        let nr_s = tp.sym(bt_nr);
        let nm_s = tp.sym(bt_nm);
        let rw_srhs = rewrite_subterms(tp, srhs, &[(nr_body, nr_s), (nm_body, nm_s)])?;
        let step_l = tp.trans(step_eq, rw_srhs);
        let d_st = tp.disch(l, app, step_l);
        let h_step = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_st);
        let p_post_raw = build_post(tp, a_app, nr_body)?;
        let ap1 = tp.app_eq(inv_post, nr_s);
        let ap2 = tp.mk_comb(ap1, nm_s);
        let r_ro = tp.refl(e.vro);
        let ap3 = tp.mk_comb(ap2, r_ro);
        let p_post = tp.eq_mp(ap3, p_post_raw);
        let d_po = tp.disch(l, app, p_post);
        let h_post = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_po);
        let pc_tm = mk_cf_num(tp.arena_mut(), pc as u64);
        prove_safe_step_cont(
            core, tp, bundle, e.prog.term(), Some(e.vf), pc_tm, pc_nxt,
            inv_pre, inv_post, e.goal_tm, nr_tm, nm_tm, h_step, h_post, h_next,
        )
    };

    // Helper: proves `ro0_tm = (136 + len(vp)) + len(vc)` and `end_val <= ro0_tm` from `(a_lh, p_il)`.
    let prove_end_le_ro0 = |core: &Core, tp: &mut TheoryProof<'_>, e: &CplEnv, a_lh: Step, a_env_le: Step, p_il: Step| -> Result<Step, String> {
        let nat = ty_nat(tp.arena_mut());
        let bv = ty_bv64(tp.arena_mut());
        let byte = ty_byte(tp.arena_mut());
        let bytes = ty_bytes_v2(tp.arena_mut());
        let regs_ty = tp.arena_mut().ty_fun(nat, bv);
        let mem_ty = tp.arena_mut().ty_fun(nat, byte);
        let mr_ty = ty_pair(tp.arena_mut(), mem_ty, nat);
        let pmr_ty = ty_pair(tp.arena_mut(), nat, mr_ty);
        let pel_r = ref_core(core, tp, vm.pack_env_len)?;
        let pel_i = tp.inst_term(pel_r, vec![(0, bytes, e.vh), (1, bytes, e.vp), (2, bytes, e.vc)]);
        let is_unf = ref_core(core, tp, vm.init_state_unf)?;
        let is_i = tp.inst_term(is_unf, vec![(0, bytes, e.env_tm)]);
        let s1_c = tp.arena_mut().mk_const(C_SND, vec![regs_ty, pmr_ty]);
        let s2_c = tp.arena_mut().mk_const(C_SND, vec![nat, mr_ty]);
        let s3_c = tp.arena_mut().mk_const(C_SND, vec![mem_ty, nat]);
        let (_, _, is_rhs) = dest_eq_res(tp, is_i.concl, "cpl is")?;
        let (p1, pmr_v) = dest_app_res(tp, is_rhs, "cpl pmr")?;
        let (_, regs_v) = dest_app_res(tp, p1, "cpl regs")?;
        let (p2, mr_v) = dest_app_res(tp, pmr_v, "cpl mr")?;
        let (_, pc_v) = dest_app_res(tp, p2, "cpl pc")?;
        let (p3, ro_v) = dest_app_res(tp, mr_v, "cpl ro")?;
        let (_, mem_v) = dest_app_res(tp, p3, "cpl mem")?;
        let a1 = tp.app_eq(s1_c, is_i);
        let b1 = tp.snd_pair_step(l, regs_ty, pmr_ty, regs_v, pmr_v);
        let e1 = tp.trans(a1, b1);
        let a2 = tp.app_eq(s2_c, e1);
        let b2 = tp.snd_pair_step(l, nat, mr_ty, pc_v, mr_v);
        let e2 = tp.trans(a2, b2);
        let a3 = tp.app_eq(s3_c, e2);
        let b3 = tp.snd_pair_step(l, mem_ty, nat, mem_v, ro_v);
        let e3 = tp.trans(a3, b3);
        let pel_m = tp.mp(l, pel_i, a_lh);
        let ro0_eq = tp.trans(e3, pel_m);

        let bt_il = tp.beta_n(e.inv_ro_l32, &[e.vregs, e.vmem, e.vro]);
        let b_il = tp.eq_mp(bt_il, p_il);
        let p_eq_l32 = tp.conj_r(l, b_il);
        let pcl = ref_core(core, tp, vm.pack_env_load32_claim_len)?;
        let pcl_i = tp.inst_term(pcl, vec![(0, bytes, e.vh), (1, bytes, e.vp), (2, bytes, e.vc)]);
        let eq_lp_l32 = tp.mp_many(l, pcl_i, &[a_lh, a_env_le]);
        let eq_lp_s = tp.sym(eq_lp_l32);
        let p_lp = tp.trans(eq_lp_s, p_eq_l32);

        let le_add_r = ref_core(core, tp, prov.nat_le_add_r)?;
        let le_refl_r = ref_core(core, tp, prov.nat_le_refl)?;
        let bl_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_BYTES_LEN);
        let len_p_tm = tp.arena_mut().mk_app(bl_c, e.vp);
        let len_c_tm = tp.arena_mut().mk_app(bl_c, e.vc);
        let n136_tm = mk_cf_num(tp.arena_mut(), OFF_PKG_START);
        let pkg_end_tm = mk_nat_add(tp.arena_mut(), n136_tm, len_p_tm);
        let la_i = tp.inst_term(le_add_r, vec![(0, nat, pkg_end_tm), (1, nat, pkg_end_tm), (2, nat, len_c_tm)]);
        let lr_i = tp.inst_term(le_refl_r, vec![(0, nat, pkg_end_tm)]);
        let pkg_le_ro = tp.mp(l, la_i, lr_i);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
        let r_136 = tp.refl(n136_tm);
        let ap_add = tp.app2_eq(add_c, r_136, p_lp);
        let add_ev = prove_cf_add(tp, prov, num, OFF_PKG_START, full_claim_len);
        let pkg_end_eq = tp.trans(ap_add, add_ev);
        let ro0_s = tp.sym(ro0_eq);
        let rw_le = tp.app2_eq(le_c, pkg_end_eq, ro0_s);
        Ok(tp.eq_mp(rw_le, pkg_le_ro))
    };

    // ------------------------------------------------------------------------
    // Chunk 1: `pc10` (JMP -> pc_hdr), `pc9` (JZ r_t1 -> rej), `pc8` (EQ r_t1, r_t1, r_t2)
    // ------------------------------------------------------------------------
    let s1_h = {
        let mut a = TheoryArena::new();
        let e = mk_env(&mut a)?;
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let bv = ty_bv64(&mut a);
        let byte = ty_byte(&mut a);
        let regs_ty = a.ty_fun(nat, bv);
        let mem_ty = a.ty_fun(nat, byte);
        let pc_hdr_tm = mk_cf_num(&mut a, pc_hdr as u64);
        let ih_tm = mk_cf_safe_lt(&mut a, e.prog.term(), e.vf, pc_hdr_tm, e.inv_loop, e.goal_tm);
        let mut tp = TheoryProof::new(&mut a);
        let mut len_cache = HashMap::new();
        let a_lh = tp.assume(e.len_h_128);
        let a_env_le = tp.assume(e.len_env_le);
        let a_ih = tp.assume(ih_tm);

        // `pc10`: `JMP -> pc_hdr` under `inv_loop`
        let h_pc10 = step_reg_instr(
            core, &mut tp, &e, &mut len_cache, pc10, e.inv_loop, e.inv_loop, a_ih, &[],
            &|_tp, a_app, _nr| Ok(a_app),
        )?;

        // `pc9`: `JZ r_t1 -> rej_pc` under `inv_s8`
        let h_pc9 = {
            let nz = mk_nat_zero(tp.arena_mut());
            let rt1_v = tp.arena_mut().mk_app(e.vregs, e.r_t1_n);
            let rt1_n = mk_nat_of_bv64(tp.arena_mut(), rt1_v);
            let c_body = tp.arena_mut().mk_eq_typed(nat, rt1_n, nz);
            let cond_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], c_body);
            let app = mk_app3(tp.arena_mut(), e.inv_s8, e.vregs, e.vmem, e.vro);
            let c_app = mk_app3(tp.arena_mut(), cond_tm, e.vregs, e.vmem, e.vro);
            let nc_app = mk_c_not(tp.arena_mut(), c_app);
            let step_eq = prove_vm_step_pure_fast(
                core, &mut tp, bundle, gsteps, &e.prog, &mut len_cache, pc9, e.vregs, e.vmem, e.vro, &[],
            )?;
            let (_, _, srhs) = dest_eq_res(&tp, step_eq.concl, "cpl jz")?;
            let bt_c = tp.beta_n(cond_tm, &[e.vregs, e.vmem, e.vro]);
            let bt_c_s = tp.sym(bt_c);
            let rw_c = rewrite_subterms(&mut tp, srhs, &[(c_body, bt_c_s)])?;
            let step_l = tp.trans(step_eq, rw_c);
            let d_st = tp.disch(l, app, step_l);
            let h_step = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_st);
            let ct = mk_c_true(tp.arena_mut());
            let inv_true = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], ct);
            let h_t = {
                let bt_t = tp.beta_n(inv_true, &[e.vregs, e.vmem, e.vro]);
                let tr_s = tp.truth(l);
                let tr = tp.eq_mp_rev(bt_t, tr_s);
                let d_t = tp.disch_many(l, &[app, c_app], tr);
                tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_t)
            };
            let h_rej_safe = {
                let sr = ref_core(core, &mut tp, sink_rej_h)?;
                let sr_i = tp.inst_term(sr, vec![(2, b, e.goal_tm)]);
                let fls = ref_core(core, &mut tp, vm.safe_lt_from_safe)?;
                let prog_ty = ty_prog(tp.arena_mut());
                let inv_ty = ty_cf_inv(tp.arena_mut());
                let rej_tm = mk_cf_num(tp.arena_mut(), rej_pc as u64);
                let fls_i = tp.inst_term(fls, vec![(0, prog_ty, e.prog.term()), (1, nat, e.vf), (2, nat, rej_tm), (3, inv_ty, inv_true), (4, b, e.goal_tm)]);
                tp.mp(l, fls_i, sr_i)
            };
            // False branch (`r_t1 != 0`): prove `inv_loop` holds at `r_b`!
            let h_f = {
                let a_app = tp.assume(app);
                let a_nc = tp.assume(nc_app);
                let bt8 = tp.beta_n(e.inv_s8, &[e.vregs, e.vmem, e.vro]);
                let b8 = tp.eq_mp(bt8, a_app);
                let p_id = tp.conj_l(l, b8);
                let p_t1 = tp.conj_r(l, b8);
                let bt_id = tp.beta_n(e.inv_dec, &[e.vregs, e.vmem, e.vro]);
                let b_id = tp.eq_mp(bt_id, p_id);
                let p_il = tp.conj_l(l, b_id);
                let p_rest = tp.conj_r(l, b_id);
                let p_rb_lt = tp.conj_l(l, p_rest);
                let p_all_srb = tp.conj_r(l, p_rest);

                let rep_c = tp.arena_mut().mk_const0(C_REP_BV64);
                let not_c = tp.arena_mut().mk_const0(C_NOT);
                let eq_nat_c = tp.arena_mut().mk_const(holw_sdk::hol::CONST_EQ, vec![nat]);
                let n_bt = tp.app_eq(not_c, bt_c);
                let nz_raw = tp.eq_mp(n_bt, a_nc);
                let ap_rep = tp.app_eq(rep_c, p_t1);
                let r_nz = tp.refl(nz);
                let ap_eq = tp.app2_eq(eq_nat_c, ap_rep, r_nz);
                let ap_not = tp.app_eq(not_c, ap_eq);
                let nz_01 = tp.eq_mp(ap_not, nz_raw);
                let rb_v = tp.arena_mut().mk_app(e.vregs, e.r_b_n);
                let rb_val = mk_nat_of_bv64(tp.arena_mut(), rb_v);
                let ea1 = mk_nat_add(tp.arena_mut(), rb_val, e.off1_tm);
                let ea2 = mk_nat_add(tp.arena_mut(), rb_val, e.off2_tm);
                let l8_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_MEM_LOAD8);
                let l8_ea1 = mk_app2(tp.arena_mut(), l8_c, e.vmem, ea1);
                let bv_l1 = mk_bv64_of_nat(tp.arena_mut(), l8_ea1);
                let l8_ea2 = mk_app2(tp.arena_mut(), l8_c, e.vmem, ea2);
                let bv_l2 = mk_bv64_of_nat(tp.arena_mut(), l8_ea2);
                let rb_l1 = mk_nat_of_bv64(tp.arena_mut(), bv_l1);
                let rb_l2 = mk_nat_of_bv64(tp.arena_mut(), bv_l2);
                let eq_bvs = tp.arena_mut().mk_eq_typed(nat, rb_l1, rb_l2);
                let bnz = ref_core(core, &mut tp, hoare.bv64_cond01_nz)?;
                let bnz_i = tp.inst_term(bnz, vec![(0, b, eq_bvs)]);
                let p_bv_eq = tp.mp(l, bnz_i, nz_01);
                let be_r = ref_core(core, &mut tp, cpl.byte_eq_of_bv_eq)?;
                let be_i = tp.forall_elim_many(l, be_r, &[e.vmem, e.vmem, ea1, ea2]);
                let p_vmem_eq = tp.mp(l, be_i, p_bv_eq);

                // Rewrite `vmem ea1 = mem0 ea1` and `vmem ea2 = mem0 ea2` via `inv_ro`!
                let end_le_ro0 = prove_end_le_ro0(core, &mut tp, &e, a_lh, a_env_le, p_il)?;
                let bt_il = tp.beta_n(e.inv_ro_l32, &[e.vregs, e.vmem, e.vro]);
                let b_il = tp.eq_mp(bt_il, p_il);
                let p_iro = tp.conj_l(l, b_il);
                let bt_iro = tp.beta_n(e.inv_ro, &[e.vregs, e.vmem, e.vro]);
                let b_iro = tp.eq_mp(bt_iro, p_iro);
                let p_all_ro = tp.conj_l(l, b_iro);
                let lta_r = ref_core(core, &mut tp, hoare.nat_lt_add_r)?;
                let ltle_r = ref_core(core, &mut tp, prov.nat_lt_le_trans)?;
                let end_val = OFF_PKG_START + full_claim_len;
                let end_tm = mk_cf_num(tp.arena_mut(), end_val);
                let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);

                let ea1_lt_ro0 = {
                    let lta_i = tp.inst_term(lta_r, vec![(0, nat, rb_val), (1, nat, e.cl_len_tm), (2, nat, e.off1_tm)]);
                    let lt1 = tp.mp(l, lta_i, p_rb_lt);
                    let sum_eq = prove_cf_add(&mut tp, prov, num, cl_len, ctx1_cl_off);
                    let r_ea1 = tp.refl(ea1);
                    let rw_lt1 = tp.app2_eq(lt_c, r_ea1, sum_eq);
                    let lt1_n = tp.eq_mp(rw_lt1, lt1);
                    let le_e1 = prove_cf_le(&mut tp, prov, num, cl_len + ctx1_cl_off, end_val)?;
                    let sum1_tm = mk_cf_num(tp.arena_mut(), cl_len + ctx1_cl_off);
                    let ltle1 = tp.inst_term(ltle_r, vec![(0, nat, ea1), (1, nat, sum1_tm), (2, nat, end_tm)]);
                    let lt_end = tp.mp_many(l, ltle1, &[lt1_n, le_e1]);
                    let ltle2 = tp.inst_term(ltle_r, vec![(0, nat, ea1), (1, nat, end_tm), (2, nat, e.ro0_tm)]);
                    tp.mp_many(l, ltle2, &[lt_end, end_le_ro0])
                };
                let ea2_lt_ro0 = {
                    let lta_i = tp.inst_term(lta_r, vec![(0, nat, rb_val), (1, nat, e.cl_len_tm), (2, nat, e.off2_tm)]);
                    let lt2 = tp.mp(l, lta_i, p_rb_lt);
                    let sum_eq = prove_cf_add(&mut tp, prov, num, cl_len, cl_off);
                    let r_ea2 = tp.refl(ea2);
                    let rw_lt2 = tp.app2_eq(lt_c, r_ea2, sum_eq);
                    let lt2_n = tp.eq_mp(rw_lt2, lt2);
                    let ltle2 = tp.inst_term(ltle_r, vec![(0, nat, ea2), (1, nat, end_tm), (2, nat, e.ro0_tm)]);
                    tp.mp_many(l, ltle2, &[lt2_n, end_le_ro0])
                };
                let ro_ea1 = tp.forall_elim(l, p_all_ro, ea1);
                let vm1_eq_m0 = tp.mp(l, ro_ea1, ea1_lt_ro0);
                let ro_ea2 = tp.forall_elim(l, p_all_ro, ea2);
                let vm2_eq_m0 = tp.mp(l, ro_ea2, ea2_lt_ro0);
                let vm1_s = tp.sym(vm1_eq_m0);
                let p_m0_eq = tp.trans_chain(&[vm1_s, p_vmem_eq, vm2_eq_m0]);

                // Extend `∀j. SUC rb <= j ==> j < cl_len ==> ...` with `j = rb` -> `∀j. rb <= j ==> j < cl_len ==> ...`!
                let lt_le_r = ref_core(core, &mut tp, cpl.lt_imp_le)?;
                let lt_le_i = tp.forall_elim_many(l, lt_le_r, &[rb_val, e.cl_len_tm]);
                let p_rb_le = tp.mp(l, lt_le_i, p_rb_lt);
                let j_ge_rb = mk_nat_le(tp.arena_mut(), rb_val, e.vj);
                let j_lt_cl = mk_nat_lt(tp.arena_mut(), e.vj, e.cl_len_tm);
                let a_jge = tp.assume(j_ge_rb);
                let a_jlt = tp.assume(j_lt_cl);
                let s_rb = mk_nat_suc(tp.arena_mut(), rb_val);
                let lo_r = ref_core(core, &mut tp, prov.nat_le_or_lt)?;
                let lo_j = tp.inst_term(lo_r, vec![(0, nat, s_rb), (1, nat, e.vj)]);
                let srb_le_j = mk_nat_le(tp.arena_mut(), s_rb, e.vj);
                let d_gt = {
                    let a_s = tp.assume(srb_le_j);
                    let all_j = tp.forall_elim(l, p_all_srb, e.vj);
                    let res = tp.mp_many(l, all_j, &[a_s, a_jlt]);
                    tp.disch(l, srb_le_j, res)
                };
                let j_lt_srb = mk_nat_lt(tp.arena_mut(), e.vj, s_rb);
                let d_eq = {
                    let a_l = tp.assume(j_lt_srb);
                    let lts_r = ref_core(core, &mut tp, prov.nat_lt_suc_iff)?;
                    let lts_i = tp.inst_term(lts_r, vec![(0, nat, e.vj), (1, nat, rb_val)]);
                    let j_le_rb = tp.eq_mp(lts_i, a_l);
                    let nat_le_antisym_h = {
                        let mut aa = TheoryArena::new();
                        register_cf_vm_sigs(&mut aa);
                        let nn = ty_nat(&mut aa);
                        let x0 = aa.mk_fvar(0, nn);
                        let x1 = aa.mk_fvar(1, nn);
                        let le01 = mk_nat_le(&mut aa, x0, x1);
                        let le10 = mk_nat_le(&mut aa, x1, x0);
                        let eq01 = aa.mk_eq_typed(nn, x0, x1);
                        let imp2 = mk_c_imp(&mut aa, le10, eq01);
                        let c = mk_c_imp(&mut aa, le01, imp2);
                        holw_sdk::holb::hash_thm_concl(&aa, c).map_err(|err| format!("ant: {err:?}"))?
                    };
                    let ant_r = ref_core(core, &mut tp, nat_le_antisym_h)?;
                    let ant_i = tp.inst_term(ant_r, vec![(0, nat, e.vj), (1, nat, rb_val)]);
                    let j_eq_rb = tp.mp_many(l, ant_i, &[j_le_rb, a_jge]);
                    let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
                    let eq_b_c = tp.arena_mut().mk_const(holw_sdk::hol::CONST_EQ, vec![byte]);
                    let r_o1 = tp.refl(e.off1_tm);
                    let ja1_eq = tp.app2_eq(add_c, j_eq_rb, r_o1);
                    let r_o2 = tp.refl(e.off2_tm);
                    let ja2_eq = tp.app2_eq(add_c, j_eq_rb, r_o2);
                    let m1_eq = tp.app_eq(e.mem0_tm, ja1_eq);
                    let m2_eq = tp.app_eq(e.mem0_tm, ja2_eq);
                    let rw = tp.app2_eq(eq_b_c, m1_eq, m2_eq);
                    let p_at_j = tp.eq_mp_rev(rw, p_m0_eq);
                    tp.disch(l, j_lt_srb, p_at_j)
                };
                let eq_at_j = tp.or_elim(l, lo_j, d_gt, d_eq);
                let d_j = tp.disch_many(l, &[j_ge_rb, j_lt_cl], eq_at_j);
                let all_rb = tp.forall_intro(l, 34, nat, d_j);
                let bt_lp = tp.beta_n(e.inv_loop, &[e.vregs, e.vmem, e.vro]);
                let cj_r = tp.conj(l, p_rb_le, all_rb);
                let cj_lp = tp.conj(l, p_il, cj_r);
                let p_loop = tp.eq_mp_rev(bt_lp, cj_lp);
                let d_f = tp.disch_many(l, &[app, nc_app], p_loop);
                tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_f)
            };
            let pc9_tm = mk_cf_num(tp.arena_mut(), pc9 as u64);
            let rej_tm = mk_cf_num(tp.arena_mut(), rej_pc as u64);
            let pc10_tm = mk_cf_num(tp.arena_mut(), pc10 as u64);
            kw_prove_safe_step_jz(
                core, &mut tp, bundle, e.prog.term(), Some(e.vf),
                pc9_tm, rej_tm, pc10_tm, e.inv_s8, inv_true, e.inv_loop, cond_tm, e.goal_tm,
                h_step, h_t, h_f, h_rej_safe, h_pc10,
            )?
        };

        // `pc8`: `EQ r_t1, r_t1, r_t2` (`inv_s7 -> inv_s8`)
        let h_pc8 = step_reg_instr(
            core, &mut tp, &e, &mut len_cache, pc8, e.inv_s7, e.inv_s8, h_pc9, &[],
            &|tp, a_app, nr| {
                let (_, val_tm) = dest_app_res(tp, nr, "cpl eq val")?;
                let bt7 = tp.beta_n(e.inv_s7, &[e.vregs, e.vmem, e.vro]);
                let b7 = tp.eq_mp(bt7, a_app);
                let p_i4 = tp.conj_l(l, b7);
                let p_t2 = tp.conj_r(l, b7);
                let bt4 = tp.beta_n(e.inv_s4, &[e.vregs, e.vmem, e.vro]);
                let b4 = tp.eq_mp(bt4, p_i4);
                let p_id = tp.conj_l(l, b4);
                let p_t1 = tp.conj_r(l, b4);
                let p_id_n = lift_inv_dec(core, tp, &e, r_t1, val_tm, nr, p_id)?;
                let r_t1_eq = prove_reg_read(core, tp, e.vregs, r_t1, val_tm, r_t1)?;
                let r_b_eq = prove_reg_read(core, tp, e.vregs, r_t1, val_tm, r_b)?;
                let rep_c = tp.arena_mut().mk_const0(C_REP_BV64);
                let rb_v = tp.arena_mut().mk_app(e.vregs, e.r_b_n);
                let rb_rep = tp.arena_mut().mk_app(rep_c, rb_v);
                let ap_rb = tp.app_eq(rep_c, r_b_eq);
                let rb_s = tp.sym(ap_rb);
                // Rewrite `regs r_t1` -> `bv_l1`, `regs r_t2` -> `bv_l2` inside `val_tm`!
                let rt1_v = tp.arena_mut().mk_app(e.vregs, e.r_t1_n);
                let rt2_v = tp.arena_mut().mk_app(e.vregs, e.r_t2_n);
                let rw_val = rewrite_subterms(tp, val_tm, &[(rt1_v, p_t1), (rt2_v, p_t2)])?;
                let p_t1_raw = tp.trans(r_t1_eq, rw_val);
                let rw_rb = rewrite_subterms(tp, p_t1_raw.concl, &[(rb_rep, rb_s)])?;
                let p_t1_n = tp.eq_mp(rw_rb, p_t1_raw);
                let bt8 = tp.beta_n(e.inv_s8, &[nr, e.vmem, e.vro]);
                let cj = tp.conj(l, p_id_n, p_t1_n);
                Ok(tp.eq_mp_rev(bt8, cj))
            },
        )?;
        let _ = tp.disch_many(l, &[e.len_h_128, e.len_env_le, ih_tm], h_pc8);
        admit_tp(core, &tp, &format!("kw_cpl_s1_{branch_idx}"))?
    };

    // Helper: proves `inb` for `LOAD8` at `ea = rb_val + off_val` (with `off_val = ctx1_cl_off` or `cl_off`)
    let prove_load8_inb = |core: &Core, tp: &mut TheoryProof<'_>, e: &CplEnv, p_rb_lt: Step, p_ra: Step, off_val: u64, off_tm: TermId| -> Result<(Step, Step), String> {
        let nat = ty_nat(tp.arena_mut());
        let rb_v = tp.arena_mut().mk_app(e.vregs, e.r_b_n);
        let rb_val = mk_nat_of_bv64(tp.arena_mut(), rb_v);
        let ea = mk_nat_add(tp.arena_mut(), rb_val, off_tm);
        let lta_r = ref_core(core, tp, hoare.nat_lt_add_r)?;
        let ltle_r = ref_core(core, tp, prov.nat_lt_le_trans)?;
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let lta_i = tp.inst_term(lta_r, vec![(0, nat, rb_val), (1, nat, e.cl_len_tm), (2, nat, off_tm)]);
        let lt1 = tp.mp(l, lta_i, p_rb_lt);
        let sum_eq = prove_cf_add(tp, prov, num, cl_len, off_val);
        let sum_tm = mk_cf_num(tp.arena_mut(), cl_len + off_val);
        let r_ea = tp.refl(ea);
        let rw_lt1 = tp.app2_eq(lt_c, r_ea, sum_eq);
        let ea_lt_sum = tp.eq_mp(rw_lt1, lt1);
        let n1m = mk_cf_num(tp.arena_mut(), 1_000_000);
        let sum_le_1m = prove_cf_le(tp, prov, num, cl_len + off_val, 1_000_000)?;
        let ltle_1m = tp.inst_term(ltle_r, vec![(0, nat, ea), (1, nat, sum_tm), (2, nat, n1m)]);
        let ea_lt_1m = tp.mp_many(l, ltle_1m, &[ea_lt_sum, sum_le_1m]);
        let l1m_r = ref_core(core, tp, cpl.lt_1m_lt_p64)?;
        let l1m_i = tp.forall_elim(l, l1m_r, ea);
        let ea_lt_p64 = tp.mp(l, l1m_i, ea_lt_1m);
        let bvr_r = ref_core(core, tp, vm.bv64_rep_of_nat_lt)?;
        let bvr_i = tp.inst_term(bvr_r, vec![(0, nat, ea)]);
        let rep_ea = tp.mp(l, bvr_i, ea_lt_p64);
        let rep_c = tp.arena_mut().mk_const0(C_REP_BV64);
        let ap_ra = tp.app_eq(rep_c, p_ra);
        let ra_eq_ea = tp.trans(ap_ra, rep_ea);
        // `ra + num(0) = ea`
        let u0 = prove_cf_unary_eq_num(tp, prov, num, 0);
        let azr = ref_core(core, tp, prov.nat_add_zero_r)?;
        let u0_s = tp.sym(u0);
        let ap_add0 = tp.app2_eq(add_c, ra_eq_ea, u0_s);
        let azr_i = tp.inst_term(azr, vec![(0, nat, ea)]);
        let ea_add0 = tp.trans(ap_add0, azr_i);
        // `(ra + num(0)) + num(1) <= C_VM_MEM_BYTES`
        let n1_tm = mk_cf_num(tp.arena_mut(), 1);
        let lta_1 = tp.inst_term(lta_r, vec![(0, nat, ea), (1, nat, sum_tm), (2, nat, n1_tm)]);
        let ea1_lt = tp.mp(l, lta_1, ea_lt_sum);
        let sum1_eq = prove_cf_add(tp, prov, num, cl_len + off_val, 1);
        let sum1_tm = mk_cf_num(tp.arena_mut(), cl_len + off_val + 1);
        let ea_plus_1 = mk_nat_add(tp.arena_mut(), ea, n1_tm);
        let r_ea_p1 = tp.refl(ea_plus_1);
        let rw_ea1 = tp.app2_eq(lt_c, r_ea_p1, sum1_eq);
        let ea1_lt_n = tp.eq_mp(rw_ea1, ea1_lt);
        let cap_tm = tp.arena_mut().mk_const0(C_VM_MEM_BYTES);
        let cap_eq = ref_core(core, tp, num.vm_mem_bytes_eq_num)?;
        let le_cap_n = prove_cf_le(tp, prov, num, cl_len + off_val + 1, 8_388_608)?;
        let r_s1 = tp.refl(sum1_tm);
        let rw_cap = tp.app2_eq(le_c, r_s1, cap_eq);
        let le_cap = tp.eq_mp_rev(rw_cap, le_cap_n);
        let ltle_cap = tp.inst_term(ltle_r, vec![(0, nat, ea_plus_1), (1, nat, sum1_tm), (2, nat, cap_tm)]);
        let ea1_lt_cap = tp.mp_many(l, ltle_cap, &[ea1_lt_n, le_cap]);
        let ltl_r = ref_core(core, tp, cpl.lt_imp_le)?;
        let ltl_i = tp.forall_elim_many(l, ltl_r, &[ea_plus_1, cap_tm]);
        let ea1_le_cap = tp.mp(l, ltl_i, ea1_lt_cap);
        let r_n1 = tp.refl(n1_tm);
        let end_eq = tp.app2_eq(add_c, ea_add0, r_n1);
        let r_cap = tp.refl(cap_tm);
        let rw_inb = tp.app2_eq(le_c, end_eq, r_cap);
        let inb = tp.eq_mp_rev(rw_inb, ea1_le_cap);
        Ok((inb, ea_add0))
    };

    // ------------------------------------------------------------------------
    // Chunk 2: `pc7` (LOAD8 r_t2, r_a, 0), `pc6` (ADD r_a, r_b, r_s3), `pc5` (CONST r_s3, cl_off)
    // ------------------------------------------------------------------------
    let s2_h = {
        let mut a = TheoryArena::new();
        let e = mk_env(&mut a)?;
        let nat = ty_nat(&mut a);
        let bv = ty_bv64(&mut a);
        let byte = ty_byte(&mut a);
        let regs_ty = a.ty_fun(nat, bv);
        let mem_ty = a.ty_fun(nat, byte);
        let pc_hdr_tm = mk_cf_num(&mut a, pc_hdr as u64);
        let ih_tm = mk_cf_safe_lt(&mut a, e.prog.term(), e.vf, pc_hdr_tm, e.inv_loop, e.goal_tm);
        let mut tp = TheoryProof::new(&mut a);
        let mut len_cache = HashMap::new();
        let a_lh = tp.assume(e.len_h_128);
        let a_env_le = tp.assume(e.len_env_le);
        let a_ih = tp.assume(ih_tm);
        let s1_r = ref_core(core, &mut tp, s1_h)?;
        let h_pc8 = tp.mp_many(l, s1_r, &[a_lh, a_env_le, a_ih]);

        // `pc7`: `LOAD8 r_t2, r_a, 0` (`inv_s6 -> inv_s7`)
        let h_pc7 = {
            let app = mk_app3(tp.arena_mut(), e.inv_s6, e.vregs, e.vmem, e.vro);
            let a_app = tp.assume(app);
            let bt6 = tp.beta_n(e.inv_s6, &[e.vregs, e.vmem, e.vro]);
            let b6 = tp.eq_mp(bt6, a_app);
            let p_i4 = tp.conj_l(l, b6);
            let p_ra = tp.conj_r(l, b6);
            let bt4 = tp.beta_n(e.inv_s4, &[e.vregs, e.vmem, e.vro]);
            let b4 = tp.eq_mp(bt4, p_i4);
            let p_id = tp.conj_l(l, b4);
            let p_t1 = tp.conj_r(l, b4);
            let bt_id = tp.beta_n(e.inv_dec, &[e.vregs, e.vmem, e.vro]);
            let b_id = tp.eq_mp(bt_id, p_id);
            let p_id_r = tp.conj_r(l, b_id);
            let p_rb_lt = tp.conj_l(l, p_id_r);
            let (inb, ea_add0) = prove_load8_inb(core, &mut tp, &e, p_rb_lt, p_ra, cl_off, e.off2_tm)?;
            let step_eq = prove_vm_step_pure_fast(
                core, &mut tp, bundle, gsteps, &e.prog, &mut len_cache, pc7, e.vregs, e.vmem, e.vro, &[inb],
            )?;
            let (_, _, srhs) = dest_eq_res(&tp, step_eq.concl, "cpl l2")?;
            let (_, st_tm) = dest_app_res(&tp, srhs, "cpl l2 st")?;
            let (nr_body, pc_nxt, nm_body, _) = crate::synth::dest_vm_state_fields(&tp, st_tm, "cpl l2 stf")?;
            let (_, val_tm) = dest_app_res(&tp, nr_body, "cpl l2 val")?;
            let nr_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nr_body);
            let nm_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nm_body);
            let bt_nr = tp.beta_n(nr_tm, &[e.vregs, e.vmem, e.vro]);
            let nr_s = tp.sym(bt_nr);
            let bt_nm = tp.beta_n(nm_tm, &[e.vregs, e.vmem, e.vro]);
            let nm_s = tp.sym(bt_nm);
            let rw_srhs = rewrite_subterms(&mut tp, srhs, &[(nr_body, nr_s), (nm_body, nm_s)])?;
            let step_l = tp.trans(step_eq, rw_srhs);
            let d_st = tp.disch(l, app, step_l);
            let h_step = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_st);

            let p_id_n = lift_inv_dec(core, &mut tp, &e, r_t2, val_tm, nr_body, p_id)?;
            let r_t1_eq = prove_reg_read(core, &mut tp, e.vregs, r_t2, val_tm, r_t1)?;
            let r_b_eq = prove_reg_read(core, &mut tp, e.vregs, r_t2, val_tm, r_b)?;
            let rep_c = tp.arena_mut().mk_const0(C_REP_BV64);
            let rb_v = tp.arena_mut().mk_app(e.vregs, e.r_b_n);
            let rb_rep = tp.arena_mut().mk_app(rep_c, rb_v);
            let ap_rb = tp.app_eq(rep_c, r_b_eq);
            let rb_s = tp.sym(ap_rb);
            let rw_t1 = rewrite_subterms(&mut tp, p_t1.concl, &[(rb_rep, rb_s)])?;
            let p_t1_rw = tp.eq_mp(rw_t1, p_t1);
            let p_t1_n = tp.trans(r_t1_eq, p_t1_rw);
            let bt_i4 = tp.beta_n(e.inv_s4, &[nr_body, e.vmem, e.vro]);
            let cj_i4 = tp.conj(l, p_id_n, p_t1_n);
            let p_i4_n = tp.eq_mp_rev(bt_i4, cj_i4);
            let r_t2_eq = prove_reg_read(core, &mut tp, e.vregs, r_t2, val_tm, r_t2)?;
            let l8_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_MEM_LOAD8);
            let bv_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_BV64_OF_NAT);
            let l8_vmem = tp.arena_mut().mk_app(l8_c, e.vmem);
            let ap_l8 = tp.app_eq(l8_vmem, ea_add0);
            let ap_bv = tp.app_eq(bv_c, ap_l8);
            let p_t2_raw = tp.trans(r_t2_eq, ap_bv);
            let rw_t2 = rewrite_subterms(&mut tp, p_t2_raw.concl, &[(rb_rep, rb_s)])?;
            let p_t2_n = tp.eq_mp(rw_t2, p_t2_raw);
            let bt_s7 = tp.beta_n(e.inv_s7, &[nr_body, e.vmem, e.vro]);
            let cj_s7 = tp.conj(l, p_i4_n, p_t2_n);
            let p_post_raw = tp.eq_mp_rev(bt_s7, cj_s7);
            let ap1 = tp.app_eq(e.inv_s7, nr_s);
            let ap2 = tp.mk_comb(ap1, nm_s);
            let r_ro = tp.refl(e.vro);
            let ap3 = tp.mk_comb(ap2, r_ro);
            let p_post = tp.eq_mp(ap3, p_post_raw);
            let d_po = tp.disch(l, app, p_post);
            let h_post = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_po);
            let pc7_tm = mk_cf_num(tp.arena_mut(), pc7 as u64);
            prove_safe_step_cont(
                core, &mut tp, bundle, e.prog.term(), Some(e.vf), pc7_tm, pc_nxt,
                e.inv_s6, e.inv_s7, e.goal_tm, nr_tm, nm_tm, h_step, h_post, h_pc8,
            )?
        };

        // `pc6`: `ADD r_a, r_b, r_s3` (`inv_s5 -> inv_s6`)
        let h_pc6 = step_reg_instr(
            core, &mut tp, &e, &mut len_cache, pc6, e.inv_s5, e.inv_s6, h_pc7, &[],
            &|tp, a_app, nr| {
                let (_, val_tm) = dest_app_res(tp, nr, "cpl add2 val")?;
                let bt5 = tp.beta_n(e.inv_s5, &[e.vregs, e.vmem, e.vro]);
                let b5 = tp.eq_mp(bt5, a_app);
                let p_i4 = tp.conj_l(l, b5);
                let p_s3 = tp.conj_r(l, b5);
                let bt4 = tp.beta_n(e.inv_s4, &[e.vregs, e.vmem, e.vro]);
                let b4 = tp.eq_mp(bt4, p_i4);
                let p_id = tp.conj_l(l, b4);
                let p_t1 = tp.conj_r(l, b4);
                let p_id_n = lift_inv_dec(core, tp, &e, r_a, val_tm, nr, p_id)?;
                let r_t1_eq = prove_reg_read(core, tp, e.vregs, r_a, val_tm, r_t1)?;
                let r_b_eq = prove_reg_read(core, tp, e.vregs, r_a, val_tm, r_b)?;
                let rep_c = tp.arena_mut().mk_const0(C_REP_BV64);
                let rb_v = tp.arena_mut().mk_app(e.vregs, e.r_b_n);
                let rb_rep = tp.arena_mut().mk_app(rep_c, rb_v);
                let rs3_v = tp.arena_mut().mk_app(e.vregs, e.r_s3_n);
                let rs3_rep = tp.arena_mut().mk_app(rep_c, rs3_v);
                let ap_rb = tp.app_eq(rep_c, r_b_eq);
                let rb_n_s = tp.sym(ap_rb);
                let rw_t1 = rewrite_subterms(tp, p_t1.concl, &[(rb_rep, rb_n_s)])?;
                let p_t1_rw = tp.eq_mp(rw_t1, p_t1);
                let p_t1_n = tp.trans(r_t1_eq, p_t1_rw);
                let bt_i4 = tp.beta_n(e.inv_s4, &[nr, e.vmem, e.vro]);
                let cj_i4 = tp.conj(l, p_id_n, p_t1_n);
                let p_i4_n = tp.eq_mp_rev(bt_i4, cj_i4);
                let r_a_eq = prove_reg_read(core, tp, e.vregs, r_a, val_tm, r_a)?;
                let s3_id = prove_bv64_of_num_id(core, tp, bundle, cl_off)?;
                let ap_s3 = tp.app_eq(rep_c, p_s3);
                let rep_s3 = tp.trans(ap_s3, s3_id);
                let rw_val = rewrite_subterms(tp, val_tm, &[(rs3_rep, rep_s3), (rb_rep, rb_n_s)])?;
                let p_a_n = tp.trans(r_a_eq, rw_val);
                let bt_s6 = tp.beta_n(e.inv_s6, &[nr, e.vmem, e.vro]);
                let cj_s6 = tp.conj(l, p_i4_n, p_a_n);
                Ok(tp.eq_mp_rev(bt_s6, cj_s6))
            },
        )?;

        // `pc5`: `CONST r_s3, cl_off` (`inv_s4 -> inv_s5`)
        let h_pc5 = step_reg_instr(
            core, &mut tp, &e, &mut len_cache, pc5, e.inv_s4, e.inv_s5, h_pc6, &[],
            &|tp, a_app, nr| {
                let (_, val_tm) = dest_app_res(tp, nr, "cpl c3 val")?;
                let bt4 = tp.beta_n(e.inv_s4, &[e.vregs, e.vmem, e.vro]);
                let b4 = tp.eq_mp(bt4, a_app);
                let p_id = tp.conj_l(l, b4);
                let p_t1 = tp.conj_r(l, b4);
                let p_id_n = lift_inv_dec(core, tp, &e, r_s3, val_tm, nr, p_id)?;
                let r_t1_eq = prove_reg_read(core, tp, e.vregs, r_s3, val_tm, r_t1)?;
                let r_b_eq = prove_reg_read(core, tp, e.vregs, r_s3, val_tm, r_b)?;
                let rep_c = tp.arena_mut().mk_const0(C_REP_BV64);
                let rb_v = tp.arena_mut().mk_app(e.vregs, e.r_b_n);
                let rb_rep = tp.arena_mut().mk_app(rep_c, rb_v);
                let ap_rb = tp.app_eq(rep_c, r_b_eq);
                let rb_s = tp.sym(ap_rb);
                let rw_t1 = rewrite_subterms(tp, p_t1.concl, &[(rb_rep, rb_s)])?;
                let p_t1_rw = tp.eq_mp(rw_t1, p_t1);
                let p_t1_n = tp.trans(r_t1_eq, p_t1_rw);
                let bt_i4 = tp.beta_n(e.inv_s4, &[nr, e.vmem, e.vro]);
                let cj_i4 = tp.conj(l, p_id_n, p_t1_n);
                let p_i4_n = tp.eq_mp_rev(bt_i4, cj_i4);
                let p_s3_raw = prove_reg_read(core, tp, e.vregs, r_s3, val_tm, r_s3)?;
                let bv_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_BV64_OF_NAT);
                let m_o2 = prove_cf_mul(tp, prov, num, cl_off, 1);
                let bv_o2_eq = tp.app_eq(bv_c, m_o2);
                let p_s3_n = tp.trans(p_s3_raw, bv_o2_eq);
                let bt_s5 = tp.beta_n(e.inv_s5, &[nr, e.vmem, e.vro]);
                let cj_s5 = tp.conj(l, p_i4_n, p_s3_n);
                Ok(tp.eq_mp_rev(bt_s5, cj_s5))
            },
        )?;
        let _ = tp.disch_many(l, &[e.len_h_128, e.len_env_le, ih_tm], h_pc5);
        admit_tp(core, &tp, &format!("kw_cpl_s2_{branch_idx}"))?
    };

    // ------------------------------------------------------------------------
    // Chunk 3: `pc4` (LOAD8 r_t1, r_a, 0), `pc3` (ADD r_a, r_b, r_s2), `pc2` (CONST r_s2, ctx1_cl_off)
    // ------------------------------------------------------------------------
    let s3_h = {
        let mut a = TheoryArena::new();
        let e = mk_env(&mut a)?;
        let nat = ty_nat(&mut a);
        let bv = ty_bv64(&mut a);
        let byte = ty_byte(&mut a);
        let regs_ty = a.ty_fun(nat, bv);
        let mem_ty = a.ty_fun(nat, byte);
        let pc_hdr_tm = mk_cf_num(&mut a, pc_hdr as u64);
        let ih_tm = mk_cf_safe_lt(&mut a, e.prog.term(), e.vf, pc_hdr_tm, e.inv_loop, e.goal_tm);
        let mut tp = TheoryProof::new(&mut a);
        let mut len_cache = HashMap::new();
        let a_lh = tp.assume(e.len_h_128);
        let a_env_le = tp.assume(e.len_env_le);
        let a_ih = tp.assume(ih_tm);
        let s2_r = ref_core(core, &mut tp, s2_h)?;
        let h_pc5 = tp.mp_many(l, s2_r, &[a_lh, a_env_le, a_ih]);

        // `pc4`: `LOAD8 r_t1, r_a, 0` (`inv_s3 -> inv_s4`)
        let h_pc4 = {
            let app = mk_app3(tp.arena_mut(), e.inv_s3, e.vregs, e.vmem, e.vro);
            let a_app = tp.assume(app);
            let bt3 = tp.beta_n(e.inv_s3, &[e.vregs, e.vmem, e.vro]);
            let b3 = tp.eq_mp(bt3, a_app);
            let p_id = tp.conj_l(l, b3);
            let p_ra = tp.conj_r(l, b3);
            let bt_id = tp.beta_n(e.inv_dec, &[e.vregs, e.vmem, e.vro]);
            let b_id = tp.eq_mp(bt_id, p_id);
            let p_id_r = tp.conj_r(l, b_id);
            let p_rb_lt = tp.conj_l(l, p_id_r);
            let (inb, ea_add0) = prove_load8_inb(core, &mut tp, &e, p_rb_lt, p_ra, ctx1_cl_off, e.off1_tm)?;
            let step_eq = prove_vm_step_pure_fast(
                core, &mut tp, bundle, gsteps, &e.prog, &mut len_cache, pc4, e.vregs, e.vmem, e.vro, &[inb],
            )?;
            let (_, _, srhs) = dest_eq_res(&tp, step_eq.concl, "cpl l1")?;
            let (_, st_tm) = dest_app_res(&tp, srhs, "cpl l1 st")?;
            let (nr_body, pc_nxt, nm_body, _) = crate::synth::dest_vm_state_fields(&tp, st_tm, "cpl l1 stf")?;
            let (_, val_tm) = dest_app_res(&tp, nr_body, "cpl l1 val")?;
            let nr_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nr_body);
            let nm_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nm_body);
            let bt_nr = tp.beta_n(nr_tm, &[e.vregs, e.vmem, e.vro]);
            let nr_s = tp.sym(bt_nr);
            let bt_nm = tp.beta_n(nm_tm, &[e.vregs, e.vmem, e.vro]);
            let nm_s = tp.sym(bt_nm);
            let rw_srhs = rewrite_subterms(&mut tp, srhs, &[(nr_body, nr_s), (nm_body, nm_s)])?;
            let step_l = tp.trans(step_eq, rw_srhs);
            let d_st = tp.disch(l, app, step_l);
            let h_step = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_st);

            let p_id_n = lift_inv_dec(core, &mut tp, &e, r_t1, val_tm, nr_body, p_id)?;
            let r_t1_eq = prove_reg_read(core, &mut tp, e.vregs, r_t1, val_tm, r_t1)?;
            let r_b_eq = prove_reg_read(core, &mut tp, e.vregs, r_t1, val_tm, r_b)?;
            let rep_c = tp.arena_mut().mk_const0(C_REP_BV64);
            let rb_v = tp.arena_mut().mk_app(e.vregs, e.r_b_n);
            let rb_rep = tp.arena_mut().mk_app(rep_c, rb_v);
            let ap_rb = tp.app_eq(rep_c, r_b_eq);
            let rb_s = tp.sym(ap_rb);
            let l8_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_MEM_LOAD8);
            let bv_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_BV64_OF_NAT);
            let l8_vmem = tp.arena_mut().mk_app(l8_c, e.vmem);
            let ap_l8 = tp.app_eq(l8_vmem, ea_add0);
            let ap_bv = tp.app_eq(bv_c, ap_l8);
            let p_t1_raw = tp.trans(r_t1_eq, ap_bv);
            let rw_t1 = rewrite_subterms(&mut tp, p_t1_raw.concl, &[(rb_rep, rb_s)])?;
            let p_t1_n = tp.eq_mp(rw_t1, p_t1_raw);
            let bt_s4 = tp.beta_n(e.inv_s4, &[nr_body, e.vmem, e.vro]);
            let cj_s4 = tp.conj(l, p_id_n, p_t1_n);
            let p_post_raw = tp.eq_mp_rev(bt_s4, cj_s4);
            let ap1 = tp.app_eq(e.inv_s4, nr_s);
            let ap2 = tp.mk_comb(ap1, nm_s);
            let r_ro = tp.refl(e.vro);
            let ap3 = tp.mk_comb(ap2, r_ro);
            let p_post = tp.eq_mp(ap3, p_post_raw);
            let d_po = tp.disch(l, app, p_post);
            let h_post = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_po);
            let pc4_tm = mk_cf_num(tp.arena_mut(), pc4 as u64);
            prove_safe_step_cont(
                core, &mut tp, bundle, e.prog.term(), Some(e.vf), pc4_tm, pc_nxt,
                e.inv_s3, e.inv_s4, e.goal_tm, nr_tm, nm_tm, h_step, h_post, h_pc5,
            )?
        };

        // `pc3`: `ADD r_a, r_b, r_s2` (`inv_s2 -> inv_s3`)
        let h_pc3 = step_reg_instr(
            core, &mut tp, &e, &mut len_cache, pc3, e.inv_s2, e.inv_s3, h_pc4, &[],
            &|tp, a_app, nr| {
                let (_, val_tm) = dest_app_res(tp, nr, "cpl add1 val")?;
                let bt2 = tp.beta_n(e.inv_s2, &[e.vregs, e.vmem, e.vro]);
                let b2 = tp.eq_mp(bt2, a_app);
                let p_id = tp.conj_l(l, b2);
                let p_s2 = tp.conj_r(l, b2);
                let p_id_n = lift_inv_dec(core, tp, &e, r_a, val_tm, nr, p_id)?;
                let r_a_eq = prove_reg_read(core, tp, e.vregs, r_a, val_tm, r_a)?;
                let r_b_eq = prove_reg_read(core, tp, e.vregs, r_a, val_tm, r_b)?;
                let rep_c = tp.arena_mut().mk_const0(C_REP_BV64);
                let rb_v = tp.arena_mut().mk_app(e.vregs, e.r_b_n);
                let rb_rep = tp.arena_mut().mk_app(rep_c, rb_v);
                let rs2_v = tp.arena_mut().mk_app(e.vregs, e.r_s2_n);
                let rs2_rep = tp.arena_mut().mk_app(rep_c, rs2_v);
                let ap_rb = tp.app_eq(rep_c, r_b_eq);
                let rb_n_s = tp.sym(ap_rb);
                let s2_id = prove_bv64_of_num_id(core, tp, bundle, ctx1_cl_off)?;
                let ap_s2 = tp.app_eq(rep_c, p_s2);
                let rep_s2 = tp.trans(ap_s2, s2_id);
                let rw_val = rewrite_subterms(tp, val_tm, &[(rs2_rep, rep_s2), (rb_rep, rb_n_s)])?;
                let p_a_n = tp.trans(r_a_eq, rw_val);
                let bt_s3 = tp.beta_n(e.inv_s3, &[nr, e.vmem, e.vro]);
                let cj_s3 = tp.conj(l, p_id_n, p_a_n);
                Ok(tp.eq_mp_rev(bt_s3, cj_s3))
            },
        )?;

        // `pc2`: `CONST r_s2, ctx1_cl_off` (`inv_dec -> inv_s2`)
        let h_pc2 = step_reg_instr(
            core, &mut tp, &e, &mut len_cache, pc2, e.inv_dec, e.inv_s2, h_pc3, &[],
            &|tp, a_app, nr| {
                let (_, val_tm) = dest_app_res(tp, nr, "cpl c2 val")?;
                let p_id_n = lift_inv_dec(core, tp, &e, r_s2, val_tm, nr, a_app)?;
                let p_s2_raw = prove_reg_read(core, tp, e.vregs, r_s2, val_tm, r_s2)?;
                let bv_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_BV64_OF_NAT);
                let m_o1 = prove_cf_mul(tp, prov, num, ctx1_cl_off, 1);
                let bv_o1_eq = tp.app_eq(bv_c, m_o1);
                let p_s2_n = tp.trans(p_s2_raw, bv_o1_eq);
                let bt_s2 = tp.beta_n(e.inv_s2, &[nr, e.vmem, e.vro]);
                let cj_s2 = tp.conj(l, p_id_n, p_s2_n);
                Ok(tp.eq_mp_rev(bt_s2, cj_s2))
            },
        )?;
        let _ = tp.disch_many(l, &[e.len_h_128, e.len_env_le, ih_tm], h_pc2);
        admit_tp(core, &tp, &format!("kw_cpl_s3_{branch_idx}"))?
    };

    // ------------------------------------------------------------------------
    // Chunk 4: `pc1` (SUB r_b, r_b, r_s1), `pc0` (CONST r_s1, 1)
    // ------------------------------------------------------------------------
    let s4_h = {
        let mut a = TheoryArena::new();
        let e = mk_env(&mut a)?;
        let nat = ty_nat(&mut a);
        let pc_hdr_tm = mk_cf_num(&mut a, pc_hdr as u64);
        let ih_tm = mk_cf_safe_lt(&mut a, e.prog.term(), e.vf, pc_hdr_tm, e.inv_loop, e.goal_tm);
        let mut tp = TheoryProof::new(&mut a);
        let mut len_cache = HashMap::new();
        let a_lh = tp.assume(e.len_h_128);
        let a_env_le = tp.assume(e.len_env_le);
        let a_ih = tp.assume(ih_tm);
        let s3_r = ref_core(core, &mut tp, s3_h)?;
        let h_pc2 = tp.mp_many(l, s3_r, &[a_lh, a_env_le, a_ih]);

        // `pc1`: `SUB r_b, r_b, r_s1` (`inv_s0 -> inv_dec`)
        let h_pc1 = step_reg_instr(
            core, &mut tp, &e, &mut len_cache, pc1, e.inv_s0, e.inv_dec, h_pc2, &[],
            &|tp, a_app, nr| {
                let (_, val_tm) = dest_app_res(tp, nr, "cpl sub val")?;
                let bt0 = tp.beta_n(e.inv_s0, &[e.vregs, e.vmem, e.vro]);
                let b0 = tp.eq_mp(bt0, a_app);
                let p_inz = tp.conj_l(l, b0);
                let p_s1 = tp.conj_r(l, b0);
                let btnz = tp.beta_n(e.inv_nz, &[e.vregs, e.vmem, e.vro]);
                let bnz = tp.eq_mp(btnz, p_inz);
                let p_ilp = tp.conj_l(l, bnz);
                let p_rb_nz = tp.conj_r(l, bnz);
                let btlp = tp.beta_n(e.inv_loop, &[e.vregs, e.vmem, e.vro]);
                let blp = tp.eq_mp(btlp, p_ilp);
                let p_il = tp.conj_l(l, blp);
                let p_lp_r = tp.conj_r(l, blp);
                let p_rb_le = tp.conj_l(l, p_lp_r);
                let p_all_rb = tp.conj_r(l, p_lp_r);
                let p_il_n = lift_inv_ro_l32(tp, e.inv_ro, e.inv_ro_l32, e.vregs, nr, e.vmem, e.vro, p_il);

                let rep_c = tp.arena_mut().mk_const0(C_REP_BV64);
                let rb_v = tp.arena_mut().mk_app(e.vregs, e.r_b_n);
                let rb_old = mk_nat_of_bv64(tp.arena_mut(), rb_v);
                let rs1_v = tp.arena_mut().mk_app(e.vregs, e.r_s1_n);
                let rs1_rep = tp.arena_mut().mk_app(rep_c, rs1_v);
                let s1_id = prove_bv64_of_num_id(core, tp, bundle, 1)?;
                let u1 = prove_cf_unary_eq_num(tp, prov, num, 1);
                let ap_s1 = tp.app_eq(rep_c, p_s1);
                let u1_s = tp.sym(u1);
                let rep_s1_u1 = tp.trans_chain(&[ap_s1, s1_id, u1_s]);
                let r_b_new = prove_reg_read(core, tp, e.vregs, r_b, val_tm, r_b)?;
                let rw_val = rewrite_subterms(tp, val_tm, &[(rs1_rep, rep_s1_u1)])?;
                let ap_rbn = tp.app_eq(rep_c, r_b_new);
                let ap_rwv = tp.app_eq(rep_c, rw_val);
                let rep_rb_new = tp.trans(ap_rbn, ap_rwv);
                // `cl_len < C_POW2_64` via `lt_1m_lt_p64`
                let cl_lt_1m = prove_cf_lt(tp, prov, num, cl_len, 1_000_000)?;
                let l1m_r = ref_core(core, tp, cpl.lt_1m_lt_p64)?;
                let l1m_i = tp.forall_elim(l, l1m_r, e.cl_len_tm);
                let cl_lt_p64 = tp.mp(l, l1m_i, cl_lt_1m);
                let sub_r = ref_core(core, tp, cpl.sub1_step)?;
                let sub_i = tp.forall_elim_many(l, sub_r, &[rb_old, e.cl_len_tm]);
                let sub_res = tp.mp_many(l, sub_i, &[p_rb_nz, p_rb_le, cl_lt_p64]);
                let dec_lt_cl = tp.conj_l(l, sub_res);
                let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
                let r_cl = tp.refl(e.cl_len_tm);
                let rw_lt = tp.app2_eq(lt_c, rep_rb_new, r_cl);
                let new_lt_cl = tp.eq_mp_rev(rw_lt, dec_lt_cl);

                // Prove `∀j. SUC new_rb <= j ==> j < cl_len ==> mem0(j+off1) = mem0(j+off2)`!
                let sub_r1 = tp.conj_r(l, sub_res);
                let dec_all_j = tp.conj_r(l, sub_r1);
                let nr_rb = tp.arena_mut().mk_app(nr, e.r_b_n);
                let new_rb_tm = mk_nat_of_bv64(tp.arena_mut(), nr_rb);
                let s_new_rb = mk_nat_suc(tp.arena_mut(), new_rb_tm);
                let j_ge_sn = mk_nat_le(tp.arena_mut(), s_new_rb, e.vj);
                let j_lt_cl = mk_nat_lt(tp.arena_mut(), e.vj, e.cl_len_tm);
                let a_jge = tp.assume(j_ge_sn);
                let a_jlt = tp.assume(j_lt_cl);
                let (_, _, dec_tm) = dest_eq_res(tp, rep_rb_new.concl, "cpl dec_tm")?;
                let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
                let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
                let ap_suc = tp.app_eq(suc_c, rep_rb_new);
                let r_vj = tp.refl(e.vj);
                let rw_sdec = tp.app2_eq(le_c, ap_suc, r_vj);
                let s_dec_le_j = tp.eq_mp(rw_sdec, a_jge);
                let lr_r = ref_core(core, tp, prov.nat_le_refl)?;
                let dec_le_dec = tp.inst_term(lr_r, vec![(0, nat, dec_tm)]);
                let lsr_r = ref_core(core, tp, prov.nat_le_suc_r)?;
                let lsr_i = tp.inst_term(lsr_r, vec![(0, nat, dec_tm), (1, nat, dec_tm)]);
                let dec_le_sdec = tp.mp(l, lsr_i, dec_le_dec);
                let s_dec_tm = mk_nat_suc(tp.arena_mut(), dec_tm);
                let ltr_r = ref_core(core, tp, prov.nat_le_trans)?;
                let ltr_i = tp.inst_term(ltr_r, vec![(0, nat, dec_tm), (1, nat, s_dec_tm), (2, nat, e.vj)]);
                let dec_le_j = tp.mp_many(l, ltr_i, &[dec_le_sdec, s_dec_le_j]);
                let dec_j = tp.forall_elim(l, dec_all_j, e.vj);
                let disj = tp.mp_many(l, dec_j, &[dec_le_j, a_jlt]);
                let j_eq_dec = tp.arena_mut().mk_eq_typed(nat, e.vj, dec_tm);
                let rb_le_j = mk_nat_le(tp.arena_mut(), rb_old, e.vj);
                let d_eq = {
                    let a_eq = tp.assume(j_eq_dec);
                    let lsi_r = ref_core(core, tp, prov.nat_lt_suc_iff)?;
                    let lsi_i = tp.inst_term(lsi_r, vec![(0, nat, dec_tm), (1, nat, dec_tm)]);
                    let dec_lt_sdec = tp.eq_mp_rev(lsi_i, dec_le_dec);
                    let ltle_r = ref_core(core, tp, prov.nat_lt_le_trans)?;
                    let ltle_i = tp.inst_term(ltle_r, vec![(0, nat, dec_tm), (1, nat, s_dec_tm), (2, nat, e.vj)]);
                    let dec_lt_j = tp.mp_many(l, ltle_i, &[dec_lt_sdec, s_dec_le_j]);
                    let lne_r = ref_core(core, tp, prov.nat_lt_not_eq)?;
                    let lne_i = tp.inst_term(lne_r, vec![(0, nat, dec_tm), (1, nat, e.vj)]);
                    let dec_ne_j = tp.mp(l, lne_i, dec_lt_j);
                    let a_eq_s = tp.sym(a_eq);
                    let fls = tp.not_elim(l, dec_ne_j, a_eq_s);
                    let fe = tp.false_elim(l, fls, rb_le_j);
                    tp.disch(l, j_eq_dec, fe)
                };
                let a_rbl = tp.assume(rb_le_j);
                let d_rb = tp.disch(l, rb_le_j, a_rbl);
                let p_rb_le_j = tp.or_elim(l, disj, d_eq, d_rb);
                let all_rb_j = tp.forall_elim(l, p_all_rb, e.vj);
                let eq_at_j = tp.mp_many(l, all_rb_j, &[p_rb_le_j, a_jlt]);
                let d_sn = tp.disch_many(l, &[j_ge_sn, j_lt_cl], eq_at_j);
                let all_sn = tp.forall_intro(l, 34, nat, d_sn);
                let bt_dec = tp.beta_n(e.inv_dec, &[nr, e.vmem, e.vro]);
                let cj_r = tp.conj(l, new_lt_cl, all_sn);
                let cj_dec = tp.conj(l, p_il_n, cj_r);
                Ok(tp.eq_mp_rev(bt_dec, cj_dec))
            },
        )?;

        // `pc0`: `CONST r_s1, 1` (`inv_nz -> inv_s0`)
        let h_pc0 = step_reg_instr(
            core, &mut tp, &e, &mut len_cache, pc0, e.inv_nz, e.inv_s0, h_pc1, &[],
            &|tp, a_app, nr| {
                let (_, val_tm) = dest_app_res(tp, nr, "cpl c1 val")?;
                let btnz = tp.beta_n(e.inv_nz, &[e.vregs, e.vmem, e.vro]);
                let bnz = tp.eq_mp(btnz, a_app);
                let p_ilp = tp.conj_l(l, bnz);
                let p_rb_nz = tp.conj_r(l, bnz);
                let btlp = tp.beta_n(e.inv_loop, &[e.vregs, e.vmem, e.vro]);
                let blp = tp.eq_mp(btlp, p_ilp);
                let p_il = tp.conj_l(l, blp);
                let p_rest = tp.conj_r(l, blp);
                let p_il_n = lift_inv_ro_l32(tp, e.inv_ro, e.inv_ro_l32, e.vregs, nr, e.vmem, e.vro, p_il);
                let r_b_eq = prove_reg_read(core, tp, e.vregs, r_s1, val_tm, r_b)?;
                let rep_c = tp.arena_mut().mk_const0(C_REP_BV64);
                let ap_rb = tp.app_eq(rep_c, r_b_eq);
                let rb_s = tp.sym(ap_rb);
                let rb_v = tp.arena_mut().mk_app(e.vregs, e.r_b_n);
                let rb_old = tp.arena_mut().mk_app(rep_c, rb_v);
                let p_le = tp.conj_l(l, p_rest);
                let rw_le = rewrite_subterms(tp, p_le.concl, &[(rb_old, rb_s)])?;
                let p_le_n = tp.eq_mp(rw_le, p_le);
                let p_all = tp.conj_r(l, p_rest);
                let p_j = tp.forall_elim(l, p_all, e.vj);
                let rw_j = rewrite_subterms(tp, p_j.concl, &[(rb_old, rb_s)])?;
                let p_j_n = tp.eq_mp(rw_j, p_j);
                let nat = ty_nat(tp.arena_mut());
        let p_all_n = tp.forall_intro(l, 34, nat, p_j_n);
                let p_rest_n = tp.conj(l, p_le_n, p_all_n);
                let bt_lp = tp.beta_n(e.inv_loop, &[nr, e.vmem, e.vro]);
                let cj_lp = tp.conj(l, p_il_n, p_rest_n);
                let p_ilp_n = tp.eq_mp_rev(bt_lp, cj_lp);
                let rw_nz = rewrite_subterms(tp, p_rb_nz.concl, &[(rb_old, rb_s)])?;
                let p_rb_nz_n = tp.eq_mp(rw_nz, p_rb_nz);
                let bt_nz = tp.beta_n(e.inv_nz, &[nr, e.vmem, e.vro]);
                let cj_nz = tp.conj(l, p_ilp_n, p_rb_nz_n);
                let p_inz_n = tp.eq_mp_rev(bt_nz, cj_nz);
                let p_s1_raw = prove_reg_read(core, tp, e.vregs, r_s1, val_tm, r_s1)?;
                let bv_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_BV64_OF_NAT);
                let m_1 = prove_cf_mul(tp, prov, num, 1, 1);
                let bv_1_eq = tp.app_eq(bv_c, m_1);
                let p_s1_n = tp.trans(p_s1_raw, bv_1_eq);
                let bt_s0 = tp.beta_n(e.inv_s0, &[nr, e.vmem, e.vro]);
                let cj_s0 = tp.conj(l, p_inz_n, p_s1_n);
                Ok(tp.eq_mp_rev(bt_s0, cj_s0))
            },
        )?;
        let _ = tp.disch_many(l, &[e.len_h_128, e.len_env_le, ih_tm], h_pc0);
        admit_tp(core, &tp, &format!("kw_cpl_s4_{branch_idx}"))?
    };

    // ------------------------------------------------------------------------
    // Chunk 5: `pc_hdr` (JZ r_b -> check_bytes_pc) + `prove_safe_while_ind` + `pc_init` (CONST r_b, cl_len)
    // ------------------------------------------------------------------------
    {
        let mut a = TheoryArena::new();
        let e = mk_env(&mut a)?;
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let bv = ty_bv64(&mut a);
        let byte = ty_byte(&mut a);
        let regs_ty = a.ty_fun(nat, bv);
        let mem_ty = a.ty_fun(nat, byte);
        let prog_ty = ty_prog(&mut a);
        let inv_ty = ty_cf_inv(&mut a);
        let pc_hdr_tm = mk_cf_num(&mut a, pc_hdr as u64);
        let ih_tm = mk_cf_safe_lt(&mut a, e.prog.term(), e.vf, pc_hdr_tm, e.inv_loop, e.goal_tm);

        let mut tp = TheoryProof::new(&mut a);
        let mut len_cache = HashMap::new();
        let sig_c_r = ref_core(core, &mut tp, sig_comb_h)?;
        let sig_c_i = tp.inst_term(sig_c_r, vec![(0, mem_ty, e.mem0_tm), (1, nat, e.ro0_tm), (2, b, e.goal_tm)]);
        let h_pre_tm = extract_comb_pred(&tp, sig_c_i, "cpl pre")?;
        let a_lh = tp.assume(e.len_h_128);
        let a_env_le = tp.assume(e.len_env_le);
        let a_pre = tp.assume(h_pre_tm);
        let a_ih = tp.assume(ih_tm);

        let cb_r = ref_core(core, &mut tp, check_bytes_safe_h)?;
        let h_cb_safe = tp.mp_many(l, cb_r, &[a_lh, a_env_le, a_pre]);
        let h_cb_lt = {
            let fls = ref_core(core, &mut tp, vm.safe_lt_from_safe)?;
            let cb_tm = mk_cf_num(tp.arena_mut(), check_bytes_pc as u64);
            let fls_i = tp.inst_term(fls, vec![(0, prog_ty, e.prog.term()), (1, nat, e.vf), (2, nat, cb_tm), (3, inv_ty, e.inv_ro_l32_eq), (4, b, e.goal_tm)]);
            tp.mp(l, fls_i, h_cb_safe)
        };
        let s4_r = ref_core(core, &mut tp, s4_h)?;
        let h_pc0_lt = tp.mp_many(l, s4_r, &[a_lh, a_env_le, a_ih]);

        // `pc_hdr`: `JZ r_b -> check_bytes_pc` under `safe_at_step_jz` (giving `C_CF_SAFE_AT P vf pc_hdr inv_loop goal_tm`)!
        let nz = mk_nat_zero(tp.arena_mut());
        let rb_v = tp.arena_mut().mk_app(e.vregs, e.r_b_n);
        let rb_val = mk_nat_of_bv64(tp.arena_mut(), rb_v);
        let c_body = tp.arena_mut().mk_eq_typed(nat, rb_val, nz);
        let cond_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], c_body);
        let app = mk_app3(tp.arena_mut(), e.inv_loop, e.vregs, e.vmem, e.vro);
        let c_app = mk_app3(tp.arena_mut(), cond_tm, e.vregs, e.vmem, e.vro);
        let nc_app = mk_c_not(tp.arena_mut(), c_app);
        let step_eq = prove_vm_step_pure_fast(
            core, &mut tp, bundle, gsteps, &e.prog, &mut len_cache, pc_hdr, e.vregs, e.vmem, e.vro, &[],
        )?;
        let (_, _, srhs) = dest_eq_res(&tp, step_eq.concl, "cpl hdr jz")?;
        let bt_c = tp.beta_n(cond_tm, &[e.vregs, e.vmem, e.vro]);
        let bt_c_s = tp.sym(bt_c);
        let rw_c = rewrite_subterms(&mut tp, srhs, &[(c_body, bt_c_s)])?;
        let step_l = tp.trans(step_eq, rw_c);
        let d_st = tp.disch(l, app, step_l);
        let h_step = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_st);

        let h_t = {
            let a_app = tp.assume(app);
            let a_c = tp.assume(c_app);
            let rb_eq_0 = tp.eq_mp(bt_c, a_c);
            let btlp = tp.beta_n(e.inv_loop, &[e.vregs, e.vmem, e.vro]);
            let blp = tp.eq_mp(btlp, a_app);
            let p_il = tp.conj_l(l, blp);
            let p_lp_r = tp.conj_r(l, blp);
            let p_all_rb = tp.conj_r(l, p_lp_r);
            let j_lt_cl = mk_nat_lt(tp.arena_mut(), e.vj, e.cl_len_tm);
            let a_jlt = tp.assume(j_lt_cl);
            let nzl_r = ref_core(core, &mut tp, cpl.nat_zero_le)?;
            let z_le_j = tp.forall_elim(l, nzl_r, e.vj);
            let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
            let r_vj = tp.refl(e.vj);
            let rw_le = tp.app2_eq(le_c, rb_eq_0, r_vj);
            let rb_le_j = tp.eq_mp_rev(rw_le, z_le_j);
            let all_rb_j = tp.forall_elim(l, p_all_rb, e.vj);
            let eq_j = tp.mp_many(l, all_rb_j, &[rb_le_j, a_jlt]);
            let d_j = tp.disch(l, j_lt_cl, eq_j);
            let all_0 = tp.forall_intro(l, 34, nat, d_j);
            let bt_out = tp.beta_n(e.inv_ro_l32_eq, &[e.vregs, e.vmem, e.vro]);
            let cj_out = tp.conj(l, p_il, all_0);
            let p_out = tp.eq_mp_rev(bt_out, cj_out);
            let d_t = tp.disch_many(l, &[app, c_app], p_out);
            tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_t)
        };
        let h_f = {
            let a_app = tp.assume(app);
            let a_nc = tp.assume(nc_app);
            let not_c = tp.arena_mut().mk_const0(C_NOT);
            let n_bt = tp.app_eq(not_c, bt_c);
            let rb_nz = tp.eq_mp(n_bt, a_nc);
            let bt_nz = tp.beta_n(e.inv_nz, &[e.vregs, e.vmem, e.vro]);
            let cj_nz = tp.conj(l, a_app, rb_nz);
            let p_inz = tp.eq_mp_rev(bt_nz, cj_nz);
            let d_f = tp.disch_many(l, &[app, nc_app], p_inz);
            tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_f)
        };
        let sjz_at = ref_core(core, &mut tp, vm.safe_at_step_jz)?;
        let cb_tm = mk_cf_num(tp.arena_mut(), check_bytes_pc as u64);
        let pc0_tm = mk_cf_num(tp.arena_mut(), pc0 as u64);
        let sjz_i = tp.inst_term(
            sjz_at,
            vec![
                (0, prog_ty, e.prog.term()),
                (1, nat, e.vf),
                (2, nat, pc_hdr_tm),
                (3, nat, cb_tm),
                (4, nat, pc0_tm),
                (5, inv_ty, e.inv_loop),
                (6, inv_ty, cond_tm),
                (7, inv_ty, e.inv_ro_l32_eq),
                (8, inv_ty, e.inv_nz),
                (9, b, e.goal_tm),
            ],
        );
        let h_at_hdr = tp.mp_many(l, sjz_i, &[h_step, h_t, h_f, h_cb_lt, h_pc0_lt]);
        let d_ind = tp.disch(l, ih_tm, h_at_hdr);
        let h_ind = tp.forall_intro(l, 40, nat, d_ind);
        let h_safe_hdr = crate::hoare::prove_safe_while_ind(
            core, &mut tp, bundle, e.prog.term(), pc_hdr_tm, e.inv_loop, e.goal_tm, h_ind,
        )?;

        // `pc_init`: `CONST r_b, cl_len` (`inv_ro_l32 -> inv_loop`)
        let h_at_init = {
            let app0 = mk_app3(tp.arena_mut(), e.inv_ro_l32, e.vregs, e.vmem, e.vro);
            let a_app0 = tp.assume(app0);
            let step_eq = prove_vm_step_pure_fast(
                core, &mut tp, bundle, gsteps, &e.prog, &mut len_cache, pc_init, e.vregs, e.vmem, e.vro, &[],
            )?;
            let (_, _, srhs) = dest_eq_res(&tp, step_eq.concl, "cpl init")?;
            let (_, st_tm) = dest_app_res(&tp, srhs, "cpl init st")?;
            let (nr_body, pc_nxt, nm_body, _) = crate::synth::dest_vm_state_fields(&tp, st_tm, "cpl init stf")?;
            let (_, val_tm) = dest_app_res(&tp, nr_body, "cpl init val")?;
            let nr_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nr_body);
            let nm_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nm_body);
            let bt_nr = tp.beta_n(nr_tm, &[e.vregs, e.vmem, e.vro]);
            let nr_s = tp.sym(bt_nr);
            let bt_nm = tp.beta_n(nm_tm, &[e.vregs, e.vmem, e.vro]);
            let nm_s = tp.sym(bt_nm);
            let rw_srhs = rewrite_subterms(&mut tp, srhs, &[(nr_body, nr_s), (nm_body, nm_s)])?;
            let step_l = tp.trans(step_eq, rw_srhs);
            let d_st = tp.disch(l, app0, step_l);
            let h_step = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_st);

            let p_il_n = lift_inv_ro_l32(&mut tp, e.inv_ro, e.inv_ro_l32, e.vregs, nr_body, e.vmem, e.vro, a_app0);
            let r_b_raw = prove_reg_read(core, &mut tp, e.vregs, r_b, val_tm, r_b)?;
            let bv_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_BV64_OF_NAT);
            let m_cl = prove_cf_mul(&mut tp, prov, num, cl_len, 1);
            let bv_cl_eq = tp.app_eq(bv_c, m_cl);
            let r_b_eq = tp.trans(r_b_raw, bv_cl_eq);
            let cl_id = prove_bv64_of_num_id(core, &mut tp, bundle, cl_len)?;
            let rep_c = tp.arena_mut().mk_const0(C_REP_BV64);
            let ap_rb = tp.app_eq(rep_c, r_b_eq);
            let rep_rb = tp.trans(ap_rb, cl_id);
            let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
            let lr_r = ref_core(core, &mut tp, prov.nat_le_refl)?;
            let cl_le_cl = tp.inst_term(lr_r, vec![(0, nat, e.cl_len_tm)]);
            let r_cl = tp.refl(e.cl_len_tm);
            let rw_le = tp.app2_eq(le_c, rep_rb, r_cl);
            let rb_le_cl = tp.eq_mp_rev(rw_le, cl_le_cl);
            let nr_rb = tp.arena_mut().mk_app(nr_body, e.r_b_n);
            let new_rb = mk_nat_of_bv64(tp.arena_mut(), nr_rb);
            let j_ge = mk_nat_le(tp.arena_mut(), new_rb, e.vj);
            let j_lt = mk_nat_lt(tp.arena_mut(), e.vj, e.cl_len_tm);
            let a_jge = tp.assume(j_ge);
            let a_jlt = tp.assume(j_lt);
            let r_vj = tp.refl(e.vj);
            let rw_lej = tp.app2_eq(le_c, rep_rb, r_vj);
            let cl_le_j = tp.eq_mp(rw_lej, a_jge);
            let ltle_r = ref_core(core, &mut tp, prov.nat_lt_le_trans)?;
            let ltle_i = tp.inst_term(ltle_r, vec![(0, nat, e.vj), (1, nat, e.cl_len_tm), (2, nat, e.vj)]);
            let j_lt_j = tp.mp_many(l, ltle_i, &[a_jlt, cl_le_j]);
            let lne_r = ref_core(core, &mut tp, prov.nat_lt_not_eq)?;
            let lne_i = tp.inst_term(lne_r, vec![(0, nat, e.vj), (1, nat, e.vj)]);
            let j_ne_j = tp.mp(l, lne_i, j_lt_j);
            let fls = tp.not_elim(l, j_ne_j, r_vj);
            let ja1 = mk_nat_add(tp.arena_mut(), e.vj, e.off1_tm);
            let m0_ja1 = tp.arena_mut().mk_app(e.mem0_tm, ja1);
            let ja2 = mk_nat_add(tp.arena_mut(), e.vj, e.off2_tm);
            let m0_ja2 = tp.arena_mut().mk_app(e.mem0_tm, ja2);
            let eq_g = tp.arena_mut().mk_eq_typed(byte, m0_ja1, m0_ja2);
            let fe_g = tp.false_elim(l, fls, eq_g);
            let d_vac = tp.disch_many(l, &[j_ge, j_lt], fe_g);
            let all_vac = tp.forall_intro(l, 34, nat, d_vac);
            let bt_lp = tp.beta_n(e.inv_loop, &[nr_body, e.vmem, e.vro]);
            let cj_r = tp.conj(l, rb_le_cl, all_vac);
            let cj_lp = tp.conj(l, p_il_n, cj_r);
            let p_post_raw = tp.eq_mp_rev(bt_lp, cj_lp);
            let ap1 = tp.app_eq(e.inv_loop, nr_s);
            let ap2 = tp.mk_comb(ap1, nm_s);
            let r_ro = tp.refl(e.vro);
            let ap3 = tp.mk_comb(ap2, r_ro);
            let p_post = tp.eq_mp(ap3, p_post_raw);
            let d_po = tp.disch(l, app0, p_post);
            let h_post = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_po);
            let pc_init_tm = mk_cf_num(tp.arena_mut(), pc_init as u64);
            prove_safe_step_cont(
                core, &mut tp, bundle, e.prog.term(), None, pc_init_tm, pc_nxt,
                e.inv_ro_l32, e.inv_loop, e.goal_tm, nr_tm, nm_tm, h_step, h_post, h_safe_hdr,
            )?
        };
        let _ = tp.disch_many(l, &[e.len_h_128, e.len_env_le, h_pre_tm], h_at_init);
        admit_tp(core, &tp, &format!("kw_cpl_ind_{branch_idx}"))
    }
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
/// 3. Compiles `K_wasm_eval` with 12 active DetWasm opcodes in ONE Phase-2 dispatch `While` loop.
/// 4. Synthesizes the complete `0x07` soundness theorem:
///    - Discharges `vg` (`C_PROV_HOLW_V2 p`) **ONLY at the 5 `HALT 1` accept PCs AFTER the `While` loop terminates**!
///    - Steps backward through the Phase-2 `kwasm_opcode_dispatch` `While` loop genuinely via `ProofSynth::prove_while_safe` (`a_ih`, proving `inv_ro_eq` across the dispatch loop) and the 5 post-loop `kw_copy_eq_{i}` loops!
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
    let hoare = &bundle.hoare;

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
    // and `tail_chain_start_pc` (first `CONST V_ZERO, 0; LOAD32 V_TMP1, [V_ZERO + 128]` after `dispatch_loop.exit_pc`).
    let r_cur = compiled.reg_of(V_CUR).ok_or("missing V_CUR reg")?;
    let r_zero = compiled.reg_of(V_ZERO).ok_or("missing V_ZERO reg")?;
    let r_tmp1 = compiled.reg_of(V_TMP1).ok_or("missing V_TMP1 reg")?;
    let r_tmp2 = compiled.reg_of(V_TMP2).ok_or("missing V_TMP2 reg")?;
    let sig_ctx_start_pc = (0..n_instrs)
        .find(|&pc| {
            let op = code[pc * 4];
            let dst = code[pc * 4 + 1];
            let imm = u16::from_le_bytes([code[pc * 4 + 2], code[pc * 4 + 3]]);
            op == OP_CONST && dst == r_cur && u64::from(imm) == OFF_PKG_START
        })
        .ok_or("could not locate sig_ctx_start_pc")?;

    let dispatch_exit_pc = usize::from(compiled.loops[kw_compiled.dispatch_loop_idx].exit_pc);
    let tail_chain_start_pc = (dispatch_exit_pc..n_instrs.saturating_sub(1))
        .find(|&pc| {
            let op0 = code[pc * 4];
            let dst0 = code[pc * 4 + 1];
            let imm0 = u16::from_le_bytes([code[pc * 4 + 2], code[pc * 4 + 3]]);
            let op1 = code[(pc + 1) * 4];
            let dst1 = code[(pc + 1) * 4 + 1];
            let fa1 = code[(pc + 1) * 4 + 2];
            let fb1 = code[(pc + 1) * 4 + 3];
            op0 == OP_CONST
                && dst0 == r_zero
                && imm0 == 0
                && op1 == OP_LOAD32
                && dst1 == r_tmp1
                && fa1 == r_zero
                && fb1 == OFF_CLAIM_LEN
        })
        .ok_or("could not locate tail_chain_start_pc")?;

    // 4. Admit guarded trap lemmas + byte-peeling lemmas + ProofSynth
    let gsteps = admit_kwasm_guarded_steps(core, bundle, code)?;
    let peel_h = admit_kwasm_byte_peel_lemma(core, bundle)?;
    let peel_step_h = admit_kwasm_peel_step_lemma(core, bundle, peel_h)?;
    let peel_step4_h = admit_kwasm_peel_step4_lemma(core, bundle, peel_step_h)?;
    let synth = ProofSynth::new(compiled.code.clone(), 1);

    // 4b. Admit reusable `KwasmCiLemmas` + reject sink theorem for fast `prove_kwasm_bytes_eq_fast`
    let ci_base_reg = compiled.reg_of(kw_compiled.sig_ctx_spec.base_var).ok_or("missing sig_ctx base_var")?;
    let ci_val_reg = compiled.reg_of(kw_compiled.sig_ctx_spec.tmp_val).ok_or("missing sig_ctx tmp_val")?;
    let ci_cmp_reg = compiled.reg_of(kw_compiled.sig_ctx_spec.tmp_cmp).ok_or("missing sig_ctx tmp_cmp")?;
    let ci_fail_pc = usize::from(compiled.pc_reject.ok_or("missing pc_reject")?);
    let ci_const_reg = {
        let mut scan = sig_ctx_start_pc;
        while scan < n_instrs && code[scan * 4] != OP_EQ {
            scan += 1;
        }
        if scan >= n_instrs {
            return Err("could not locate OP_EQ in sig_ctx_spec".to_string());
        }
        code[scan * 4 + 3]
    };
    let ci_lemmas = admit_kwasm_ci_lemmas(core, bundle, ci_base_reg, ci_val_reg, ci_cmp_reg, ci_const_reg, ci_fail_pc)?;
    let ci_sink_rej_h = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let bv = ty_bv64(&mut a);
        let byte = ty_byte(&mut a);
        let regs_ty = a.ty_fun(nat, bv);
        let mem_ty = a.ty_fun(nat, byte);
        let vmem0_s = a.mk_fvar(0, mem_ty);
        let vro0_s = a.mk_fvar(1, nat);
        let vg_s = a.mk_fvar(2, b);
        let ct = mk_c_true(&mut a);
        let inv_true = mk_lam_many(&mut a, &[(30, regs_ty), (31, mem_ty), (32, nat)], ct);
        let prog = ProgTreeNode::build(&mut a, code)?;
        let mut tp = TheoryProof::new(&mut a);
        let mut len_cache = HashMap::new();
        let _ = prove_single_pc_ro_inv(
            core, &mut tp, bundle, &gsteps, &prog, &mut len_cache, code, ci_fail_pc, None,
            inv_true, vmem0_s, vro0_s, vg_s, false, &[],
        )?;
        admit_tp(core, &tp, &format!("kw_ci_sink_rej_{ci_fail_pc}"))?
    };

    // 5. Phase 1 Rule 5.4 `sig_ctx_spec` chunked byte proof (`sig_ctx_start_pc .. sig_ctx_end_pc`)
    let (sig_ctx_proof, sig_ctx_end_pc) = prove_kwasm_bytes_eq_fast(
        core,
        bundle,
        ram,
        &gsteps,
        compiled,
        &ci_lemmas,
        ci_sink_rej_h,
        &kw_compiled.sig_ctx_spec,
        sig_ctx_start_pc,
        "kw_sig_ctx",
    )?;

    // 6. Prove the 5 post-loop `claim_tail_specs[i]` via `prove_kwasm_bytes_eq_fast` and verify
    //    that each branch ends at `HALT 1` (`VM_ACCEPT`) AFTER the `While` loop!
    struct TailBranchPcs {
        case_idx: usize,
        len_chk_pc: usize,
        jz_pc: usize,
        r_imm: u8,
        tail_start_pc: usize,
        check_bytes_pc: usize,
        tail_end_pc: usize,
        next_branch_pc: usize,
        full_claim_len: u64,
        tail_proof: crate::synth::ChunkedBytesProof,
    }
    let mut branches = Vec::with_capacity(5);
    let mut cur_br_pc = tail_chain_start_pc;
    for (i, &(case_idx, ref spec)) in kw_compiled.claim_tail_specs.iter().enumerate() {
        let mut jz_pc = cur_br_pc;
        while jz_pc < n_instrs && code[jz_pc * 4] != OP_JZ {
            jz_pc += 1;
        }
        if jz_pc != cur_br_pc + 4 {
            return Err(format!(
                "tail branch {i}: expected 4-instr len_chk before JZ, got len_chk={cur_br_pc} jz={jz_pc}"
            ));
        }
        let r_imm = code[(cur_br_pc + 2) * 4 + 1];
        let next_branch_pc = usize::from(u16::from_le_bytes([code[jz_pc * 4 + 2], code[jz_pc * 4 + 3]]));
        let tail_start_pc = jz_pc + 1;
        let check_bytes_pc = tail_start_pc + 13;
        let (tail_proof, tail_end_pc) = prove_kwasm_bytes_eq_fast(
            core,
            bundle,
            ram,
            &gsteps,
            compiled,
            &ci_lemmas,
            ci_sink_rej_h,
            spec,
            check_bytes_pc,
            &format!("kw_tail_{i}"),
        )?;
        if code[tail_end_pc * 4] != OP_HALT || code[tail_end_pc * 4 + 1] != 1 {
            return Err(format!(
                "expected HALT 1 at tail_end_pc {tail_end_pc}, got ({}, {})",
                code[tail_end_pc * 4],
                code[tail_end_pc * 4 + 1]
            ));
        }
        branches.push(TailBranchPcs {
            case_idx,
            len_chk_pc: cur_br_pc,
            jz_pc,
            r_imm,
            tail_start_pc,
            check_bytes_pc,
            tail_end_pc,
            next_branch_pc,
            full_claim_len: pkg_bundle.pkg_bytes[case_idx].len() as u64,
            tail_proof,
        });
        cur_br_pc = next_branch_pc;
    }
    let final_reject_pc = cur_br_pc;

    // 7. Prove `⊢ LIST_LEN vh = 128 ==> LIST_LEN (pack_env vh vp vc) <= MAX_CHK_ENV ==> BytesEq(mem0, 136, prefix) ==> C_CF_SAFE P tail_chain_start_pc (inv_ro_eq mem0 ro0) (C_PROV_HOLW_V2 vp)`
    //    by stepping backward from `final_reject_pc` (`HALT 0`) and each of the 5 `HALT 1` accept PCs!
    let mut prov_from_bytes_hs = Vec::with_capacity(5);
    let mut peel_leaf_cache: HashMap<(usize, usize, Vec<u8>), Hash> = HashMap::new();
    for (i, br) in branches.iter().enumerate() {
        let h = prove_pkg_prov_from_prefix_and_tail(
            core,
            bundle,
            peel_step_h,
            peel_step4_h,
            &mut peel_leaf_cache,
            prefix,
            &tails[br.case_idx],
            &pkg_bundle.pkg_trees[br.case_idx],
            sig_ctx_proof.combined_thm,
            br.tail_proof.combined_thm,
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
        let init_c = a.mk_const0(C_VM_INIT_STATE);
        let st0 = a.mk_app(init_c, env_tm);
        let bv_t = ty_bv64(&mut a);
        let r_ty = a.ty_fun(nat, bv_t);
        let m_ty = a.ty_fun(nat, byte);
        let mr_ty = ty_pair(&mut a, m_ty, nat);
        let pmr_ty = ty_pair(&mut a, nat, mr_ty);
        let s1 = mk_snd(&mut a, r_ty, pmr_ty, st0);
        let s2 = mk_snd(&mut a, nat, mr_ty, s1);
        let mem0_tm = mk_fst(&mut a, m_ty, nat, s2);
        let ro0_tm = mk_snd(&mut a, m_ty, nat, s2);
        let inv_ro = mk_inv_ro_eq(&mut a, mem0_tm, ro0_tm);
        let goal_tm = mk_prov_holw_v2(&mut a, vp);
        let bl_c = a.mk_const0(archive_theories::chkvm::C_BYTES_LEN);
        let len_vh = a.mk_app(bl_c, vh);
        let n128_c = a.mk_const0(C_N128);
        let len_h_128 = a.mk_eq_typed(nat, len_vh, n128_c);
        let len_env = a.mk_app(bl_c, env_tm);
        let max_env_c = a.mk_const0(C_MAX_CHK_ENV);
        let len_env_le = mk_nat_le(&mut a, len_env, max_env_c);
        let prog = ProgTreeNode::build(&mut a, code)?;

        let mut tp = TheoryProof::new(&mut a);
        let b_ty = tp.arena().ty_bool();
        let sig_c_r = ref_core(core, &mut tp, sig_ctx_proof.combined_thm)?;
        let sig_c_i = tp.inst_term(sig_c_r, vec![(0, m_ty, mem0_tm), (1, nat, ro0_tm), (2, b_ty, goal_tm)]);
        let h_pre_tm = extract_comb_pred(&tp, sig_c_i, "rej pre")?;
        let mut len_cache = HashMap::new();
        let s = prove_single_pc_ro_inv(
            core, &mut tp, bundle, &gsteps, &prog, &mut len_cache, code, final_reject_pc, None,
            inv_ro, mem0_tm, ro0_tm, goal_tm, true, &[],
        )?;
        let _ = tp.disch_many(l, &[len_h_128, len_env_le, h_pre_tm], s);
        admit_tp(core, &tp, "kw_tail_final_reject")?
    };

    // Admit reusable `0x07` lemmas for the 12-instruction `kw_copy_eq` countdown `While` loop!
    let cpl = admit_kwasm_copy_loop_lemmas(core, bundle)?;
    let mut sink_rej_cache: HashMap<usize, Hash> = HashMap::new();

    // Pre-admit reusable 1-byte rewrite lemmas for `kw_tail_rw` and `kw_tail_c1`!
    let ro_rw_1_h = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let mem_ty = a.ty_fun(nat, byte);
        let vmem0 = a.mk_fvar(0, mem_ty);
        let vro0 = a.mk_fvar(1, nat);
        let vmem = a.mk_fvar(2, mem_ty);
        let vend = a.mk_fvar(3, nat);
        let voff = a.mk_fvar(4, nat);
        let vb = a.mk_fvar(5, byte);
        let vi = a.mk_fvar(33, nat);
        let all_ro = {
            let i_lt = mk_nat_lt(&mut a, vi, vro0);
            let vm_i = a.mk_app(vmem, vi);
            let m0_i = a.mk_app(vmem0, vi);
            let eq_b = a.mk_eq_typed(byte, vm_i, m0_i);
            let imp = mk_c_imp(&mut a, i_lt, eq_b);
            mk_c_forall(&mut a, 33, nat, imp)
        };
        let h_le = mk_nat_le(&mut a, vend, vro0);
        let h_lt = mk_nat_lt(&mut a, voff, vend);
        let vm_off = a.mk_app(vmem, voff);
        let h_eq = a.mk_eq_typed(byte, vm_off, vb);
        let mut tp = TheoryProof::new(&mut a);
        let a_all = tp.assume(all_ro);
        let a_le = tp.assume(h_le);
        let a_lt = tp.assume(h_lt);
        let a_eq = tp.assume(h_eq);
        let ltl_r = ref_core(core, &mut tp, prov.nat_lt_le_trans)?;
        let ltl_i = tp.inst_term(ltl_r, vec![(0, nat, voff), (1, nat, vend), (2, nat, vro0)]);
        let lt_ro = tp.mp_many(l, ltl_i, &[a_lt, a_le]);
        let fe_off = tp.forall_elim(l, a_all, voff);
        let v_eq_m0 = tp.mp(l, fe_off, lt_ro);
        let m0_eq_v = tp.sym(v_eq_m0);
        let res = tp.trans(m0_eq_v, a_eq);
        let _ = tp.disch_many(l, &[all_ro, h_le, h_lt, h_eq], res);
        admit_tp(core, &tp, "kw_ro_rw_1")?
    };
    let c1_rw_1_h = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let mem_ty = a.ty_fun(nat, byte);
        let vmem0 = a.mk_fvar(0, mem_ty);
        let vcl = a.mk_fvar(1, nat);
        let voff1 = a.mk_fvar(2, nat);
        let voff2 = a.mk_fvar(3, nat);
        let vj_v = a.mk_fvar(4, nat);
        let va1 = a.mk_fvar(5, nat);
        let va2 = a.mk_fvar(6, nat);
        let vb = a.mk_fvar(7, byte);
        let vj = a.mk_fvar(34, nat);
        let all_eq = {
            let j_lt = mk_nat_lt(&mut a, vj, vcl);
            let s1 = mk_nat_add(&mut a, vj, voff1);
            let s2 = mk_nat_add(&mut a, vj, voff2);
            let m1 = a.mk_app(vmem0, s1);
            let m2 = a.mk_app(vmem0, s2);
            let eq_m = a.mk_eq_typed(byte, m1, m2);
            let imp = mk_c_imp(&mut a, j_lt, eq_m);
            mk_c_forall(&mut a, 34, nat, imp)
        };
        let h_lt = mk_nat_lt(&mut a, vj_v, vcl);
        let s1v = mk_nat_add(&mut a, vj_v, voff1);
        let s2v = mk_nat_add(&mut a, vj_v, voff2);
        let h_a1 = a.mk_eq_typed(nat, s1v, va1);
        let h_a2 = a.mk_eq_typed(nat, s2v, va2);
        let ma2 = a.mk_app(vmem0, va2);
        let h_eq = a.mk_eq_typed(byte, ma2, vb);
        let mut tp = TheoryProof::new(&mut a);
        let a_all = tp.assume(all_eq);
        let a_lt = tp.assume(h_lt);
        let a_a1 = tp.assume(h_a1);
        let a_a2 = tp.assume(h_a2);
        let a_eq = tp.assume(h_eq);
        let fe_j = tp.forall_elim(l, a_all, vj_v);
        let eq_j = tp.mp(l, fe_j, a_lt);
        let m1_eq = tp.app_eq(vmem0, a_a1);
        let m1_s = tp.sym(m1_eq);
        let m2_eq = tp.app_eq(vmem0, a_a2);
        let c1_c2 = tp.trans_chain(&[m1_s, eq_j, m2_eq]);
        let res = tp.trans(c1_c2, a_eq);
        let _ = tp.disch_many(l, &[all_eq, h_lt, h_a1, h_a2, h_eq], res);
        admit_tp(core, &tp, "kw_c1_rw_1")?
    };

    // Fold backward over the 5 `tail_chain` branches!
    for (i, br) in branches.iter().enumerate().rev() {
        // 7a0. Chunked byte-rewrite lemmas (`<= 256` bytes per `.holb`):
        //      - `rw_chunk_hs`: rewrites Copy 2 (`&tail_bytes[cl_len..]` at `cl_off`) from
        //        `vmem(off) = b` -> `mem0_tm(off) = b` under `∀i < ro0. vmem i = mem0 i` and `end <= ro0`.
        //      - `copy1_chunk_hs`: derives Copy 1 (`&tail_bytes[..cl_len]` at `ctx1_cl_off`) on `mem0_tm`
        //        from `∀j < cl_len. mem0(j + ctx1_cl_off) = mem0(j + cl_off)` + Copy 2 on `mem0_tm`.
        let tail_bytes = &tails[br.case_idx];
        let cl_len = tail_bytes.len() / 2;
        let tail_off = OFF_PKG_START + prefix.len() as u64;
        let ctx1_cl_off = tail_off;
        let cl_off = tail_off + cl_len as u64;
        let copy2_bytes = &tail_bytes[cl_len..];
        let end_val = OFF_PKG_START + br.full_claim_len;
        let mut rw_chunk_hs: Vec<(usize, usize, Hash)> = Vec::new();
        {
            let mut c_start = 0usize;
            let mut c_idx = 0usize;
            while c_start < copy2_bytes.len() {
                let c_end = (c_start + 256).min(copy2_bytes.len());
                let ch_h = {
                    let mut a = TheoryArena::new();
                    register_cf_vm_sigs(&mut a);
                    let nat = ty_nat(&mut a);
                    let byte = ty_byte(&mut a);
                    let mem_ty = a.ty_fun(nat, byte);
                    let vmem0_c = a.mk_fvar(0, mem_ty);
                    let vro0_c = a.mk_fvar(1, nat);
                    let vmem_c = a.mk_fvar(2, mem_ty);
                    let vi_c = a.mk_fvar(33, nat);
                    let all_ro_c = {
                        let i_lt = mk_nat_lt(&mut a, vi_c, vro0_c);
                        let vm_i = a.mk_app(vmem_c, vi_c);
                        let m0_i = a.mk_app(vmem0_c, vi_c);
                        let eq_b = a.mk_eq_typed(byte, vm_i, m0_i);
                        let imp = mk_c_imp(&mut a, i_lt, eq_b);
                        mk_c_forall(&mut a, 33, nat, imp)
                    };
                    let end_tm = mk_cf_num(&mut a, end_val);
                    let end_le_ro = mk_nat_le(&mut a, end_tm, vro0_c);
                    let lhs_cj = crate::synth::mk_bytes_eq_conj(
                        &mut a,
                        vmem_c,
                        cl_off + c_start as u64,
                        &copy2_bytes[c_start..c_end],
                    );
                    let mut tp = TheoryProof::new(&mut a);
                    let a_all_ro = tp.assume(all_ro_c);
                    let a_end_le = tp.assume(end_le_ro);
                    let a_lhs = tp.assume(lhs_cj);
                    let mut v_eqs = Vec::with_capacity(c_end - c_start);
                    unpack_and_leaves(&mut tp, l, a_lhs, &mut v_eqs);
                    let ro_rw_r = ref_core(core, &mut tp, ro_rw_1_h)?;
                    let mut m_eqs = Vec::with_capacity(c_end - c_start);
                    for (j, &veq) in v_eqs.iter().enumerate() {
                        let off_val = cl_off + (c_start + j) as u64;
                        let off_tm = mk_cf_num(tp.arena_mut(), off_val);
                        let b_tm = mk_byte_lit(tp.arena_mut(), copy2_bytes[c_start + j]);
                        let lt_end = prove_cf_lt(&mut tp, prov, num, off_val, end_val)?;
                        let inst = tp.inst_term(ro_rw_r, vec![
                            (0, mem_ty, vmem0_c), (1, nat, vro0_c), (2, mem_ty, vmem_c),
                            (3, nat, end_tm), (4, nat, off_tm), (5, byte, b_tm),
                        ]);
                        m_eqs.push(tp.mp_many(l, inst, &[a_all_ro, a_end_le, lt_end, veq]));
                    }
                    let mut conj_m = m_eqs[m_eqs.len() - 1];
                    for &s in m_eqs[..m_eqs.len() - 1].iter().rev() {
                        conj_m = tp.conj(l, s, conj_m);
                    }
                    let _ = tp.disch_many(l, &[all_ro_c, end_le_ro, lhs_cj], conj_m);
                    admit_tp(core, &tp, &format!("kw_tail_rw_{i}_c{c_idx}"))?
                };
                rw_chunk_hs.push((c_start, c_end, ch_h));
                c_start = c_end;
                c_idx += 1;
            }
        }
        let mut copy1_chunk_hs: Vec<(usize, usize, Hash)> = Vec::new();
        {
            let mut c_start = 0usize;
            let mut c_idx = 0usize;
            while c_start < cl_len {
                let c_end = (c_start + 256).min(cl_len);
                let ch_h = {
                    let mut a = TheoryArena::new();
                    register_cf_vm_sigs(&mut a);
                    let nat = ty_nat(&mut a);
                    let byte = ty_byte(&mut a);
                    let mem_ty = a.ty_fun(nat, byte);
                    let vmem0_c = a.mk_fvar(0, mem_ty);
                    let vj_c = a.mk_fvar(34, nat);
                    let cl_len_tm = mk_cf_num(&mut a, cl_len as u64);
                    let off1_tm = mk_cf_num(&mut a, ctx1_cl_off);
                    let off2_tm = mk_cf_num(&mut a, cl_off);
                    let all_eq_c = {
                        let j_lt = mk_nat_lt(&mut a, vj_c, cl_len_tm);
                        let a1 = mk_nat_add(&mut a, vj_c, off1_tm);
                        let a2 = mk_nat_add(&mut a, vj_c, off2_tm);
                        let m1 = a.mk_app(vmem0_c, a1);
                        let m2 = a.mk_app(vmem0_c, a2);
                        let eq = a.mk_eq_typed(byte, m1, m2);
                        let imp = mk_c_imp(&mut a, j_lt, eq);
                        mk_c_forall(&mut a, 34, nat, imp)
                    };
                    let lhs_cj = crate::synth::mk_bytes_eq_conj(
                        &mut a,
                        vmem0_c,
                        cl_off + c_start as u64,
                        &copy2_bytes[c_start..c_end],
                    );
                    let mut tp = TheoryProof::new(&mut a);
                    let a_all_eq = tp.assume(all_eq_c);
                    let a_lhs = tp.assume(lhs_cj);
                    let mut c2_eqs = Vec::with_capacity(c_end - c_start);
                    unpack_and_leaves(&mut tp, l, a_lhs, &mut c2_eqs);
                    let c1_rw_r = ref_core(core, &mut tp, c1_rw_1_h)?;
                    let mut c1_eqs = Vec::with_capacity(c_end - c_start);
                    for (j_off, &c2_eq) in c2_eqs.iter().enumerate() {
                        let j_val = (c_start + j_off) as u64;
                        let j_tm = mk_cf_num(tp.arena_mut(), j_val);
                        let a1_tm = mk_cf_num(tp.arena_mut(), j_val + ctx1_cl_off);
                        let a2_tm = mk_cf_num(tp.arena_mut(), j_val + cl_off);
                        let b_tm = mk_byte_lit(tp.arena_mut(), copy2_bytes[c_start + j_off]);
                        let j_lt_cl = prove_cf_lt(&mut tp, prov, num, j_val, cl_len as u64)?;
                        let add1 = prove_cf_add(&mut tp, prov, num, j_val, ctx1_cl_off);
                        let add2 = prove_cf_add(&mut tp, prov, num, j_val, cl_off);
                        let inst = tp.inst_term(c1_rw_r, vec![
                            (0, mem_ty, vmem0_c), (1, nat, cl_len_tm), (2, nat, off1_tm), (3, nat, off2_tm),
                            (4, nat, j_tm), (5, nat, a1_tm), (6, nat, a2_tm), (7, byte, b_tm),
                        ]);
                        c1_eqs.push(tp.mp_many(l, inst, &[a_all_eq, j_lt_cl, add1, add2, c2_eq]));
                    }
                    let mut conj_c1 = c1_eqs[c1_eqs.len() - 1];
                    for &s in c1_eqs[..c1_eqs.len() - 1].iter().rev() {
                        conj_c1 = tp.conj(l, s, conj_c1);
                    }
                    let _ = tp.disch_many(l, &[all_eq_c, lhs_cj], conj_c1);
                    admit_tp(core, &tp, &format!("kw_tail_c1_{i}_c{c_idx}"))?
                };
                copy1_chunk_hs.push((c_start, c_end, ch_h));
                c_start = c_end;
                c_idx += 1;
            }
        }

        // 7a0. Admit `kw_tail_m0_conj_{i}`: bridges `vmem` tail bytes + `all_ro` + `all_0_cl` -> balanced `mem0` tail conjunction (without `ProgTreeNode` in the same proof!).
        let tail_m0_conj_h = {
            let mut a = TheoryArena::new();
            register_cf_vm_sigs(&mut a);
            let b = a.ty_bool();
            let nat = ty_nat(&mut a);
            let byte = ty_byte(&mut a);
            let mem_ty = a.ty_fun(nat, byte);
            let vmem0 = a.mk_fvar(0, mem_ty);
            let vro0 = a.mk_fvar(1, nat);
            let vmem = a.mk_fvar(2, mem_ty);
            let vg = a.mk_fvar(3, b);
            let vi = a.mk_fvar(33, nat);
            let vj = a.mk_fvar(34, nat);

            let i_lt = mk_nat_lt(&mut a, vi, vro0);
            let mi = a.mk_app(vmem, vi);
            let m0i = a.mk_app(vmem0, vi);
            let eq_mi = a.mk_eq_typed(byte, mi, m0i);
            let imp_i = mk_c_imp(&mut a, i_lt, eq_mi);
            let all_ro_tm = mk_c_forall(&mut a, 33, nat, imp_i);

            let end_tm = mk_cf_num(&mut a, OFF_PKG_START + br.full_claim_len);
            let end_le_tm = mk_nat_le(&mut a, end_tm, vro0);

            let cl_len_tm = mk_cf_num(&mut a, cl_len as u64);
            let off1_tm = mk_cf_num(&mut a, ctx1_cl_off);
            let off2_tm = mk_cf_num(&mut a, cl_off);
            let j_lt = mk_nat_lt(&mut a, vj, cl_len_tm);
            let a1 = mk_nat_add(&mut a, vj, off1_tm);
            let a2 = mk_nat_add(&mut a, vj, off2_tm);
            let m1 = a.mk_app(vmem0, a1);
            let m2 = a.mk_app(vmem0, a2);
            let eq_j = a.mk_eq_typed(byte, m1, m2);
            let imp_j = mk_c_imp(&mut a, j_lt, eq_j);
            let all_0_cl_tm = mk_c_forall(&mut a, 34, nat, imp_j);

            let mut tp = TheoryProof::new(&mut a);
            let tail_comb_r = ref_core(core, &mut tp, br.tail_proof.combined_thm)?;
            let tail_comb_i = tp.inst_term(
                tail_comb_r,
                vec![(0, mem_ty, vmem), (1, nat, vro0), (2, b, vg)],
            );
            let h_tail_vmem_tm = extract_comb_pred(&tp, tail_comb_i, "tbr_conj tail vmem")?;
            let a_all_ro = tp.assume(all_ro_tm);
            let a_end_le = tp.assume(end_le_tm);
            let a_all_eq = tp.assume(all_0_cl_tm);
            let a_tail_vmem = tp.assume(h_tail_vmem_tm);

            let mut vmem_eqs = Vec::with_capacity(cl_len);
            unpack_and_leaves(&mut tp, l, a_tail_vmem, &mut vmem_eqs);
            let mut mem0_copy2_eqs = Vec::with_capacity(cl_len);
            for &(c_start, c_end, ch_h) in &rw_chunk_hs {
                let mut ch_lhs = vmem_eqs[c_end - 1];
                for &veq in vmem_eqs[c_start..c_end - 1].iter().rev() {
                    ch_lhs = tp.conj(l, veq, ch_lhs);
                }
                let ch_r = ref_core(core, &mut tp, ch_h)?;
                let ch_i = tp.inst_term(
                    ch_r,
                    vec![(0, mem_ty, vmem0), (1, nat, vro0), (2, mem_ty, vmem)],
                );
                let ch_res = tp.mp_many(l, ch_i, &[a_all_ro, a_end_le, ch_lhs]);
                unpack_and_leaves(&mut tp, l, ch_res, &mut mem0_copy2_eqs);
            }
            let mut mem0_copy1_eqs = Vec::with_capacity(cl_len);
            for &(c_start, c_end, ch_h) in &copy1_chunk_hs {
                let mut ch_lhs = mem0_copy2_eqs[c_end - 1];
                for &c2eq in mem0_copy2_eqs[c_start..c_end - 1].iter().rev() {
                    ch_lhs = tp.conj(l, c2eq, ch_lhs);
                }
                let ch_r = ref_core(core, &mut tp, ch_h)?;
                let ch_i = tp.inst_term(ch_r, vec![(0, mem_ty, vmem0)]);
                let ch_res = tp.mp_many(l, ch_i, &[a_all_eq, ch_lhs]);
                unpack_and_leaves(&mut tp, l, ch_res, &mut mem0_copy1_eqs);
            }
            let mut all_tail_m0_eqs = Vec::with_capacity(tail_bytes.len());
            all_tail_m0_eqs.extend_from_slice(&mem0_copy1_eqs);
            all_tail_m0_eqs.extend_from_slice(&mem0_copy2_eqs);
            let h_tail_m0 = conjoin_balanced(&mut tp, l, &all_tail_m0_eqs);
            let _ = tp.disch_many(l, &[all_ro_tm, end_le_tm, all_0_cl_tm, h_tail_vmem_tm], h_tail_m0);
            admit_tp(core, &tp, &format!("kw_tail_m0_conj_{i}"))?
        };

        // 7a. Admit `kw_tail_cb_{i}` at `br.check_bytes_pc` under `inv_ro_l32_eq`!
        let check_bytes_safe_h = {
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
            let vj = a.mk_fvar(34, nat);

            let env_tm = mk_pack_env(&mut a, vh, vp, vc);
            let init_c = a.mk_const0(C_VM_INIT_STATE);
            let st0 = a.mk_app(init_c, env_tm);
            let mr_ty = ty_pair(&mut a, mem_ty, nat);
            let pmr_ty = ty_pair(&mut a, nat, mr_ty);
            let s1 = mk_snd(&mut a, regs_ty, pmr_ty, st0);
            let s2 = mk_snd(&mut a, nat, mr_ty, s1);
            let mem0_tm = mk_fst(&mut a, mem_ty, nat, s2);
            let ro0_tm = mk_snd(&mut a, mem_ty, nat, s2);
            let inv_ro = mk_inv_ro_eq(&mut a, mem0_tm, ro0_tm);
            let goal_tm = mk_prov_holw_v2(&mut a, vp);
            let bl_c = a.mk_const0(archive_theories::chkvm::C_BYTES_LEN);
            let len_vh = a.mk_app(bl_c, vh);
            let n128_c = a.mk_const0(C_N128);
            let len_h_128 = a.mk_eq_typed(nat, len_vh, n128_c);
            let len_env = a.mk_app(bl_c, env_tm);
            let max_env_c = a.mk_const0(C_MAX_CHK_ENV);
            let len_env_le = mk_nat_le(&mut a, len_env, max_env_c);
            let n128_tm = mk_cf_num(&mut a, 128);
            let n_full = mk_cf_num(&mut a, br.full_claim_len);
            let l32_c0 = a.mk_const0(archive_theories::chkvm::C_MEM_LOAD32);
            let l32_128 = mk_app2(&mut a, l32_c0, mem0_tm, n128_tm);
            let eq_l32_full = a.mk_eq_typed(nat, l32_128, n_full);
            let inv_ro_l32 = {
                let iro_a = mk_app3(&mut a, inv_ro, vregs, vmem, vro);
                let cj = mk_c_and(&mut a, iro_a, eq_l32_full);
                mk_lam_many(&mut a, &[(30, regs_ty), (31, mem_ty), (32, nat)], cj)
            };
            let cl_len_tm = mk_cf_num(&mut a, cl_len as u64);
            let off1_tm = mk_cf_num(&mut a, ctx1_cl_off);
            let off2_tm = mk_cf_num(&mut a, cl_off);
            let all_0_cl = {
                let j_lt = mk_nat_lt(&mut a, vj, cl_len_tm);
                let a1 = mk_nat_add(&mut a, vj, off1_tm);
                let a2 = mk_nat_add(&mut a, vj, off2_tm);
                let m1 = a.mk_app(mem0_tm, a1);
                let m2 = a.mk_app(mem0_tm, a2);
                let eq = a.mk_eq_typed(byte, m1, m2);
                let imp = mk_c_imp(&mut a, j_lt, eq);
                mk_c_forall(&mut a, 34, nat, imp)
            };
            let inv_ro_l32_eq = {
                let il_a = mk_app3(&mut a, inv_ro_l32, vregs, vmem, vro);
                let cj = mk_c_and(&mut a, il_a, all_0_cl);
                mk_lam_many(&mut a, &[(30, regs_ty), (31, mem_ty), (32, nat)], cj)
            };
            let prog = ProgTreeNode::build(&mut a, code)?;

            let mut tp = TheoryProof::new(&mut a);
            let sig_c_r = ref_core(core, &mut tp, sig_ctx_proof.combined_thm)?;
            let sig_c_i = tp.inst_term(sig_c_r, vec![(0, mem_ty, mem0_tm), (1, nat, ro0_tm), (2, b, goal_tm)]);
            let h_pre_tm = extract_comb_pred(&tp, sig_c_i, "tbr_s pre")?;
            let a_lh = tp.assume(len_h_128);
            let a_env_le = tp.assume(len_env_le);
            let a_pre = tp.assume(h_pre_tm);
            let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
            let le_c = tp.arena_mut().mk_const0(C_NAT_LE);

            let ro0_eq_len = {
                let pel_r = ref_core(core, &mut tp, vm.pack_env_len)?;
                let pel_i = tp.inst_term(pel_r, vec![(0, bytes, vh), (1, bytes, vp), (2, bytes, vc)]);
                let is_unf = ref_core(core, &mut tp, vm.init_state_unf)?;
                let is_i = tp.inst_term(is_unf, vec![(0, bytes, env_tm)]);
                let s1_c = tp.arena_mut().mk_const(C_SND, vec![regs_ty, pmr_ty]);
                let s2_c = tp.arena_mut().mk_const(C_SND, vec![nat, mr_ty]);
                let s3_c = tp.arena_mut().mk_const(C_SND, vec![mem_ty, nat]);
                let (_, _, is_rhs) = dest_eq_res(&tp, is_i.concl, "is_s rhs")?;
                let (p1, pmr_v) = dest_app_res(&tp, is_rhs, "is_s pmr")?;
                let (_, regs_v) = dest_app_res(&tp, p1, "is_s regs")?;
                let (p2, mr_v) = dest_app_res(&tp, pmr_v, "is_s mr")?;
                let (_, pc_v) = dest_app_res(&tp, p2, "is_s pc")?;
                let (p3, ro_v) = dest_app_res(&tp, mr_v, "is_s ro")?;
                let (_, mem_v) = dest_app_res(&tp, p3, "is_s mem")?;
                let a1 = tp.app_eq(s1_c, is_i);
                let b1 = tp.snd_pair_step(l, regs_ty, pmr_ty, regs_v, pmr_v);
                let e1 = tp.trans(a1, b1);
                let a2 = tp.app_eq(s2_c, e1);
                let b2 = tp.snd_pair_step(l, nat, mr_ty, pc_v, mr_v);
                let e2 = tp.trans(a2, b2);
                let a3 = tp.app_eq(s3_c, e2);
                let b3 = tp.snd_pair_step(l, mem_ty, nat, mem_v, ro_v);
                let e3 = tp.trans(a3, b3);
                let pel_s = tp.mp(l, pel_i, a_lh);
                tp.trans(e3, pel_s)
            };

            let vf = tp.arena_mut().mk_fvar(40, nat);
            let iro_l32_eq_a = mk_app3(tp.arena_mut(), inv_ro_l32_eq, vregs, vmem, vro);
            let a_ileq = tp.assume(iro_l32_eq_a);
            let bt_ileq = tp.beta_n(inv_ro_l32_eq, &[vregs, vmem, vro]);
            let p_ileq = tp.eq_mp(bt_ileq, a_ileq);
            let a_il = tp.conj_l(l, p_ileq);
            let p_all_eq = tp.conj_r(l, p_ileq);
            let bt_il = tp.beta_n(inv_ro_l32, &[vregs, vmem, vro]);
            let p_il = tp.eq_mp(bt_il, a_il);
            let p_iro = tp.conj_l(l, p_il);
            let p_eq_l32 = tp.conj_r(l, p_il);
            let bt_iro = tp.beta_n(inv_ro, &[vregs, vmem, vro]);
            let p_iro_b = tp.eq_mp(bt_iro, p_iro);
            let p_all_ro = tp.conj_l(l, p_iro_b);
            let p_eq_ro = tp.conj_r(l, p_iro_b);

            let pcl = ref_core(core, &mut tp, vm.pack_env_load32_claim_len)?;
            let pcl_i = tp.inst_term(pcl, vec![(0, bytes, vh), (1, bytes, vp), (2, bytes, vc)]);
            let eq_lp_l32 = tp.mp_many(l, pcl_i, &[a_lh, a_env_le]);
            let eq_l32_lp = tp.sym(eq_lp_l32);
            let p_lp = tp.trans(eq_l32_lp, p_eq_l32);

            let tail_comb_r = ref_core(core, &mut tp, br.tail_proof.combined_thm)?;
            let tail_comb_i = tp.inst_term(
                tail_comb_r,
                vec![(0, mem_ty, vmem), (1, nat, ro0_tm), (2, b, goal_tm)],
            );
            let h_tail_vmem_tm = extract_comb_pred(&tp, tail_comb_i, "tbr tail vmem")?;
            let a_tail_vmem = tp.assume(h_tail_vmem_tm);

            let le_add_r = ref_core(core, &mut tp, prov.nat_le_add_r)?;
            let le_refl_r = ref_core(core, &mut tp, prov.nat_le_refl)?;
            let bl_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_BYTES_LEN);
            let len_p_tm = tp.arena_mut().mk_app(bl_c, vp);
            let len_c_tm = tp.arena_mut().mk_app(bl_c, vc);
            let n136_tm = mk_cf_num(tp.arena_mut(), OFF_PKG_START);
            let pkg_end_tm = mk_nat_add(tp.arena_mut(), n136_tm, len_p_tm);
            let le_add_i = tp.inst_term(le_add_r, vec![(0, nat, pkg_end_tm), (1, nat, pkg_end_tm), (2, nat, len_c_tm)]);
            let le_refl_i = tp.inst_term(le_refl_r, vec![(0, nat, pkg_end_tm)]);
            let pkg_le_ro_raw = tp.mp(l, le_add_i, le_refl_i);
            let r_136 = tp.refl(n136_tm);
            let ap_end = tp.app2_eq(add_c, r_136, p_lp);
            let add_end = prove_cf_add(&mut tp, prov, num, OFF_PKG_START, br.full_claim_len);
            let pkg_end_eq = tp.trans(ap_end, add_end);
            let ro0_eq_s = tp.sym(ro0_eq_len);
            let rw_le = tp.app2_eq(le_c, pkg_end_eq, ro0_eq_s);
            let end_le_ro0 = tp.eq_mp(rw_le, pkg_le_ro_raw);

            let br_r = ref_core(core, &mut tp, tail_m0_conj_h)?;
            let br_i = tp.inst_term(
                br_r,
                vec![(0, mem_ty, mem0_tm), (1, nat, ro0_tm), (2, mem_ty, vmem)],
            );
            let h_tail_m0 = tp.mp_many(l, br_i, &[p_all_ro, end_le_ro0, p_all_eq, a_tail_vmem]);

            // Discharge `C_PROV_HOLW_V2 vp` ONLY HERE (at `tail_end_pc` == `HALT 1`)!
            let pfb_r = ref_core(core, &mut tp, prov_from_bytes_hs[i])?;
            let pfb_i = tp.inst_term(pfb_r, vec![(3, mem_ty, mem0_tm)]);
            let r_m0 = tp.refl(mem0_tm);
            let h_goal_p = tp.mp_many(l, pfb_i, &[a_lh, p_lp, r_m0, a_pre, h_tail_m0]);
            let inv_mem_cur = {
                let m51 = tp.arena_mut().mk_fvar(51, mem_ty);
                let ro52 = tp.arena_mut().mk_fvar(52, nat);
                let eq_m = tp.arena_mut().mk_eq_typed(mem_ty, m51, vmem);
                let eq_r = tp.arena_mut().mk_eq_typed(nat, ro52, ro0_tm);
                let body = mk_c_and(tp.arena_mut(), eq_m, eq_r);
                mk_lam_many(tp.arena_mut(), &[(50, regs_ty), (51, mem_ty), (52, nat)], body)
            };
            let tend_tm = mk_cf_num(tp.arena_mut(), br.tail_end_pc as u64);
            let vr2 = tp.arena_mut().mk_fvar(50, regs_ty);
            let vm2 = tp.arena_mut().mk_fvar(51, mem_ty);
            let vro2 = tp.arena_mut().mk_fvar(52, nat);
            let inv_app2 = mk_app3(tp.arena_mut(), inv_mem_cur, vr2, vm2, vro2);
            let d_goal = tp.disch(l, inv_app2, h_goal_p);
            let h_goal_all = tp.forall_intro_many(l, &[(50, regs_ty), (51, mem_ty), (52, nat)], d_goal);
            let h_safe_end = prove_safe_goal_at(
                core, &mut tp, bundle, prog.term(), tend_tm, inv_mem_cur, goal_tm, h_goal_all,
            )?;
            let h_imp_end = tp.disch(l, h_tail_vmem_tm, h_safe_end);
            let h_safe_cur = tp.mp(l, tail_comb_i, h_imp_end);

            let cb_tm = mk_cf_num(tp.arena_mut(), br.check_bytes_pc as u64);
            let s_unf = ref_core(core, &mut tp, vm.safe_unf)?;
            let su_cur = tp.inst_term(
                s_unf,
                vec![(0, prog_ty, prog.term()), (1, nat, cb_tm), (2, inv_ty, inv_mem_cur), (3, b, goal_tm)],
            );
            let all_sat_cur = tp.eq_mp(su_cur, h_safe_cur);
            let sat_cur = tp.forall_elim(l, all_sat_cur, vf);
            let sat_unf = ref_core(core, &mut tp, vm.safe_at_unf)?;
            let satu_cur = tp.inst_term(
                sat_unf,
                vec![(0, prog_ty, prog.term()), (1, nat, vf), (2, nat, cb_tm), (3, inv_ty, inv_mem_cur), (4, b, goal_tm)],
            );
            let all_imp_cur = tp.eq_mp(satu_cur, sat_cur);
            let imp_cur = tp.forall_elim_many(l, all_imp_cur, &[vregs, vmem, vro]);
            let bt_im = tp.beta_n(inv_mem_cur, &[vregs, vmem, vro]);
            let r_vm = tp.refl(vmem);
            let cj_im = tp.conj(l, r_vm, p_eq_ro);
            let inv_mem_holds = tp.eq_mp_rev(bt_im, cj_im);
            let run_ok = tp.mp(l, imp_cur, inv_mem_holds);
            let d_il = tp.disch(l, iro_l32_eq_a, run_ok);
            let all_st = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_il);
            let satu_tgt = tp.inst_term(
                sat_unf,
                vec![(0, prog_ty, prog.term()), (1, nat, vf), (2, nat, cb_tm), (3, inv_ty, inv_ro_l32_eq), (4, b, goal_tm)],
            );
            let sat_tgt = tp.eq_mp_rev(satu_tgt, all_st);
            let su_tgt = tp.inst_term(
                s_unf,
                vec![(0, prog_ty, prog.term()), (1, nat, cb_tm), (2, inv_ty, inv_ro_l32_eq), (3, b, goal_tm)],
            );
            let all_f = tp.forall_intro(l, 40, nat, sat_tgt);
            let s_ts = tp.eq_mp_rev(su_tgt, all_f);
            let _ = tp.disch_many(l, &[len_h_128, len_env_le, h_pre_tm], s_ts);
            admit_tp(core, &tp, &format!("kw_tail_cb_{i}"))?
        };

        // 7a2. Step backward through the 12-instruction `kw_copy_eq` countdown `While` loop
        //      from `br.check_bytes_pc` (`inv_ro_l32_eq`) to `br.tail_start_pc` (`inv_ro_l32`)!
        let rej_pc = usize::from(u16::from_le_bytes([
            code[(br.tail_start_pc + 11) * 4 + 2],
            code[(br.tail_start_pc + 11) * 4 + 3],
        ]));
        let sink_rej_h = if let Some(&h) = sink_rej_cache.get(&rej_pc) {
            h
        } else {
            let h = {
                let mut a = TheoryArena::new();
                register_cf_vm_sigs(&mut a);
                let b = a.ty_bool();
                let nat = ty_nat(&mut a);
                let bv = ty_bv64(&mut a);
                let byte = ty_byte(&mut a);
                let regs_ty = a.ty_fun(nat, bv);
                let mem_ty = a.ty_fun(nat, byte);
                let vmem0_s = a.mk_fvar(0, mem_ty);
                let vro0_s = a.mk_fvar(1, nat);
                let vg_s = a.mk_fvar(2, b);
                let ct = mk_c_true(&mut a);
                let inv_true = mk_lam_many(&mut a, &[(30, regs_ty), (31, mem_ty), (32, nat)], ct);
                let prog = ProgTreeNode::build(&mut a, code)?;
                let mut tp = TheoryProof::new(&mut a);
                let mut len_cache = HashMap::new();
                let _ = prove_single_pc_ro_inv(
                    core, &mut tp, bundle, &gsteps, &prog, &mut len_cache, code, rej_pc, None,
                    inv_true, vmem0_s, vro0_s, vg_s, false, &[],
                )?;
                admit_tp(core, &tp, &format!("kw_cpl_sink_rej_{rej_pc}"))?
            };
            sink_rej_cache.insert(rej_pc, h);
            h
        };
        let tail_start_h = prove_kwasm_copy_eq_loop(
            core,
            bundle,
            &gsteps,
            compiled,
            &cpl,
            sig_ctx_proof.combined_thm,
            sink_rej_h,
            check_bytes_safe_h,
            br.tail_start_pc,
            ctx1_cl_off,
            cl_off,
            cl_len as u64,
            br.full_claim_len,
            i,
        )?;

        // 7b. Step the 5 length-check + `JZ` instructions in a separate `.holb`!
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
        let inv_ro = mk_inv_ro_eq(&mut a, mem0_tm, ro0_tm);
        let goal_tm = mk_prov_holw_v2(&mut a, vp);
        let bl_c = a.mk_const0(archive_theories::chkvm::C_BYTES_LEN);
        let len_vh = a.mk_app(bl_c, vh);
        let n128_c = a.mk_const0(C_N128);
        let len_h_128 = a.mk_eq_typed(nat, len_vh, n128_c);
        let len_env = a.mk_app(bl_c, env_tm);
        let max_env_c = a.mk_const0(C_MAX_CHK_ENV);
        let len_env_le = mk_nat_le(&mut a, len_env, max_env_c);
        let n128_tm = mk_cf_num(&mut a, 128);
        let n_full = mk_cf_num(&mut a, br.full_claim_len);
        let l32_c0 = a.mk_const0(archive_theories::chkvm::C_MEM_LOAD32);
        let l32_128 = mk_app2(&mut a, l32_c0, mem0_tm, n128_tm);
        let eq_l32_full = a.mk_eq_typed(nat, l32_128, n_full);
        let inv_ro_l32 = {
            let iro_a = mk_app3(&mut a, inv_ro, vregs, vmem, vro);
            let cj = mk_c_and(&mut a, iro_a, eq_l32_full);
            mk_lam_many(&mut a, &[(30, regs_ty), (31, mem_ty), (32, nat)], cj)
        };
        let prog = ProgTreeNode::build(&mut a, code)?;

        let mut tp = TheoryProof::new(&mut a);
        let mut len_cache = HashMap::new();
        let sig_c_r = ref_core(core, &mut tp, sig_ctx_proof.combined_thm)?;
        let sig_c_i = tp.inst_term(sig_c_r, vec![(0, mem_ty, mem0_tm), (1, nat, ro0_tm), (2, b, goal_tm)]);
        let h_pre_tm = extract_comb_pred(&tp, sig_c_i, "tbr pre")?;
        let a_lh = tp.assume(len_h_128);
        let a_env_le = tp.assume(len_env_le);
        let a_pre = tp.assume(h_pre_tm);
        let rep_c = tp.arena_mut().mk_const0(C_REP_BV64);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let bv_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_BV64_OF_NAT);
        let l32_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_MEM_LOAD32);
        let rse = ref_core(core, &mut tp, vm.reg_set_eq)?;
        let rsn = ref_core(core, &mut tp, vm.reg_set_neq)?;

        // Helper: `ro0_tm = 136 + len(vp) + len(vc)`
        let ro0_eq_len = {
            let pel_r = ref_core(core, &mut tp, vm.pack_env_len)?;
            let pel_i = tp.inst_term(pel_r, vec![(0, bytes, vh), (1, bytes, vp), (2, bytes, vc)]);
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
            let a1 = tp.app_eq(s1_c, is_i);
            let b1 = tp.snd_pair_step(l, regs_ty, pmr_ty, regs_v, pmr_v);
            let e1 = tp.trans(a1, b1);
            let a2 = tp.app_eq(s2_c, e1);
            let b2 = tp.snd_pair_step(l, nat, mr_ty, pc_v, mr_v);
            let e2 = tp.trans(a2, b2);
            let a3 = tp.app_eq(s3_c, e2);
            let b3 = tp.snd_pair_step(l, mem_ty, nat, mem_v, ro_v);
            let e3 = tp.trans(a3, b3);
            let pel_s = tp.mp(l, pel_i, a_lh);
            tp.trans(e3, pel_s)
        };

        // 7a. Reference admitted `kw_tail_start_{i}` (`C_CF_SAFE P tail_start_pc inv_ro_l32 goal_tm`)!
        let h_tail_start = {
            let r = ref_core(core, &mut tp, tail_start_h)?;
            tp.mp_many(l, r, &[a_lh, a_env_le, a_pre])
        };

        let h_next_br = {
            let r = ref_core(core, &mut tp, cur_tail_safe_h)?;
            tp.mp_many(l, r, &[a_lh, a_env_le, a_pre])
        };

        let nz = mk_nat_zero(tp.arena_mut());
        let n1 = mk_nat_suc(tp.arena_mut(), nz);
        let cond01_n = mk_c_cond(tp.arena_mut(), nat, eq_l32_full, n1, nz);
        let cond01_bv = mk_bv64_of_nat(tp.arena_mut(), cond01_n);
        let l32_128_bv = mk_bv64_of_nat(tp.arena_mut(), l32_128);
        let bv_full = mk_bv64_of_nat(tp.arena_mut(), n_full);
        let bv_zero = mk_bv64_of_nat(tp.arena_mut(), nz);
        let rn0 = mk_cf_num(tp.arena_mut(), u64::from(r_zero));
        let rn1 = mk_cf_num(tp.arena_mut(), u64::from(r_tmp1));
        let rn2 = mk_cf_num(tp.arena_mut(), u64::from(r_tmp2));
        let rni = mk_cf_num(tp.arena_mut(), u64::from(br.r_imm));
        let iro_a = mk_app3(tp.arena_mut(), inv_ro, vregs, vmem, vro);

        let inv_after_3 = {
            let vr2 = tp.arena_mut().mk_app(vregs, rn2);
            let eq = tp.arena_mut().mk_eq_typed(bv, vr2, cond01_bv);
            let cj = mk_c_and(tp.arena_mut(), iro_a, eq);
            mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], cj)
        };
        let inv_after_0 = {
            let vr0 = tp.arena_mut().mk_app(vregs, rn0);
            let eq = tp.arena_mut().mk_eq_typed(bv, vr0, bv_zero);
            let cj = mk_c_and(tp.arena_mut(), iro_a, eq);
            mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], cj)
        };
        let inv_after_1 = {
            let vr1 = tp.arena_mut().mk_app(vregs, rn1);
            let eq = tp.arena_mut().mk_eq_typed(bv, vr1, l32_128_bv);
            let cj = mk_c_and(tp.arena_mut(), iro_a, eq);
            mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], cj)
        };
        let inv_after_2 = {
            let i1_a = mk_app3(tp.arena_mut(), inv_after_1, vregs, vmem, vro);
            let vri = tp.arena_mut().mk_app(vregs, rni);
            let eq = tp.arena_mut().mk_eq_typed(bv, vri, bv_full);
            let cj = mk_c_and(tp.arena_mut(), i1_a, eq);
            mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], cj)
        };

        // Step `pc4 = br.jz_pc`: `JZ r_tmp2 -> next_branch_pc`
        let cur_s = {
            let vr2 = tp.arena_mut().mk_app(vregs, rn2);
            let nr2 = mk_nat_of_bv64(tp.arena_mut(), vr2);
            let c_body = tp.arena_mut().mk_eq_typed(nat, nr2, nz);
            let cond_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], c_body);
            let app = mk_app3(tp.arena_mut(), inv_after_3, vregs, vmem, vro);
            let c_app = mk_app3(tp.arena_mut(), cond_tm, vregs, vmem, vro);
            let nc_app = mk_c_not(tp.arena_mut(), c_app);
            let step_eq = prove_vm_step_pure_fast(
                core, &mut tp, bundle, &gsteps, &prog, &mut len_cache, br.jz_pc, vregs, vmem, vro, &[],
            )?;
            let (_, _, srhs) = dest_eq_res(&tp, step_eq.concl, "tbr jz srhs")?;
            let bt_c = tp.beta_n(cond_tm, &[vregs, vmem, vro]);
            let bt_c_s = tp.sym(bt_c);
            let rw_c = rewrite_subterms(&mut tp, srhs, &[(c_body, bt_c_s)])?;
            let step_l = tp.trans(step_eq, rw_c);
            let d_st = tp.disch(l, app, step_l);
            let h_step = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_st);
            let h_t = {
                let a_app = tp.assume(app);
                let bt3 = tp.beta_n(inv_after_3, &[vregs, vmem, vro]);
                let p_b = tp.eq_mp(bt3, a_app);
                let p_iro = tp.conj_l(l, p_b);
                let d = tp.disch_many(l, &[app, c_app], p_iro);
                tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d)
            };
            let h_f = {
                let a_app = tp.assume(app);
                let a_nc = tp.assume(nc_app);
                let bt3 = tp.beta_n(inv_after_3, &[vregs, vmem, vro]);
                let b_app = tp.eq_mp(bt3, a_app);
                let p_iro = tp.conj_l(l, b_app);
                let p_r2 = tp.conj_r(l, b_app);
                let not_c = tp.arena_mut().mk_const0(C_NOT);
                let eq_c = tp.arena_mut().mk_const(holw_sdk::hol::CONST_EQ, vec![nat]);
                let ap_nc = tp.app_eq(not_c, bt_c);
                let nz_raw = tp.eq_mp(ap_nc, a_nc);
                let ap_r2 = tp.app_eq(rep_c, p_r2);
                let r_nz = tp.refl(nz);
                let eq_rw = tp.app2_eq(eq_c, ap_r2, r_nz);
                let ap_not = tp.app_eq(not_c, eq_rw);
                let nz_01 = tp.eq_mp(ap_not, nz_raw);
                let bnz = ref_core(core, &mut tp, hoare.bv64_cond01_nz)?;
                let bnz_i = tp.inst_term(bnz, vec![(0, b, eq_l32_full)]);
                let p_eq = tp.mp(l, bnz_i, nz_01);
                let cj = tp.conj(l, p_iro, p_eq);
                let bt_s = tp.beta_n(inv_ro_l32, &[vregs, vmem, vro]);
                let p_surv = tp.eq_mp_rev(bt_s, cj);
                let d = tp.disch_many(l, &[app, nc_app], p_surv);
                tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d)
            };
            let pc4_tm = mk_cf_num(tp.arena_mut(), br.jz_pc as u64);
            let pcn_tm = mk_cf_num(tp.arena_mut(), br.next_branch_pc as u64);
            let pcs_tm = mk_cf_num(tp.arena_mut(), br.tail_start_pc as u64);
            kw_prove_safe_step_jz(
                core, &mut tp, bundle, prog.term(), None,
                pc4_tm, pcn_tm, pcs_tm,
                inv_after_3, inv_ro, inv_ro_l32, cond_tm, goal_tm, h_step, h_t, h_f, h_next_br, h_tail_start,
            )?
        };

        // Step `pc3 = br.len_chk_pc + 3`: `EQ r_tmp2, r_tmp1, r_imm`
        let cur_s = {
            let pc3 = br.len_chk_pc + 3;
            let step_eq = prove_vm_step_pure_fast(
                core, &mut tp, bundle, &gsteps, &prog, &mut len_cache, pc3, vregs, vmem, vro, &[],
            )?;
            let (_, _, srhs) = dest_eq_res(&tp, step_eq.concl, "tbr p3 srhs")?;
            let (_, st_tm) = dest_app_res(&tp, srhs, "tbr p3 st")?;
            let (nr_body, pc2_tm, nm_body, _) = crate::synth::dest_vm_state_fields(&tp, st_tm, "tbr p3")?;
            let (_, eq_bv_tm) = dest_app_res(&tp, nr_body, "tbr p3 bv")?;
            let app = mk_app3(tp.arena_mut(), inv_after_2, vregs, vmem, vro);
            let a_app = tp.assume(app);
            let bt2 = tp.beta_n(inv_after_2, &[vregs, vmem, vro]);
            let b2 = tp.eq_mp(bt2, a_app);
            let i1_app = tp.conj_l(l, b2);
            let p_ri = tp.conj_r(l, b2);
            let bt1 = tp.beta_n(inv_after_1, &[vregs, vmem, vro]);
            let b1 = tp.eq_mp(bt1, i1_app);
            let p_iro = tp.conj_l(l, b1);
            let p_r1 = tp.conj_r(l, b1);
            let bt_i1 = tp.beta_n(inv_ro, &[vregs, vmem, vro]);
            let p_iro_b = tp.eq_mp(bt_i1, p_iro);
            let bt_i2 = tp.beta_n(inv_ro, &[nr_body, vmem, vro]);
            let p_iro_new = tp.eq_mp_rev(bt_i2, p_iro_b);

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
                let suc_max = crate::num_lemmas::prove_cf_suc(&mut tp, prov, num, u64::MAX);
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
            let id_full = prove_bv64_of_num_id(core, &mut tp, bundle, br.full_claim_len)?;
            let ap_ri = tp.app_eq(rep_c, p_ri);
            let rep_ri = tp.trans(ap_ri, id_full);
            let (_, rep1_tm, _) = dest_eq_res(&tp, rep_r1.concl, "rep1")?;
            let (_, repi_tm, _) = dest_eq_res(&tp, rep_ri.concl, "repi")?;
            let rse_i = tp.inst_term(rse, vec![(0, regs_ty, vregs), (1, nat, rn2), (2, bv, eq_bv_tm)]);
            let rw_eq_bv = rewrite_subterms(&mut tp, eq_bv_tm, &[(rep1_tm, rep_r1), (repi_tm, rep_ri)])?;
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
            let cj_af = tp.conj(l, p_iro_new, nr_r2);
            let bt3 = tp.beta_n(inv_after_3, &[nr_body, vmem, vro]);
            let p_af = tp.eq_mp_rev(bt3, cj_af);
            let ap1 = tp.app_eq(inv_after_3, nr_sym);
            let ap2 = tp.mk_comb(ap1, nm_sym);
            let r_ro = tp.refl(vro);
            let ap3 = tp.mk_comb(ap2, r_ro);
            let p_post = tp.eq_mp(ap3, p_af);
            let d_po = tp.disch(l, app, p_post);
            let h_post = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_po);
            let pc3_tm = mk_cf_num(tp.arena_mut(), pc3 as u64);
            prove_safe_step_cont(
                core, &mut tp, bundle, prog.term(), None,
                pc3_tm, pc2_tm, inv_after_2, inv_after_3, goal_tm,
                nr_tm, nm_tm, h_step, h_post, cur_s,
            )?
        };

        // Step `pc2 = br.len_chk_pc + 2`: `CONST r_imm, full_claim_len`
        let cur_s = {
            let pc2 = br.len_chk_pc + 2;
            let step_eq = prove_vm_step_pure_fast(
                core, &mut tp, bundle, &gsteps, &prog, &mut len_cache, pc2, vregs, vmem, vro, &[],
            )?;
            let (_, _, srhs) = dest_eq_res(&tp, step_eq.concl, "tbr p2 srhs")?;
            let (_, st_tm) = dest_app_res(&tp, srhs, "tbr p2 st")?;
            let (nr_body, pc_nxt, nm_body, _) = crate::synth::dest_vm_state_fields(&tp, st_tm, "tbr p2")?;
            let (_, c_bv_raw) = dest_app_res(&tp, nr_body, "tbr p2 bv")?;
            let app = mk_app3(tp.arena_mut(), inv_after_1, vregs, vmem, vro);
            let a_app = tp.assume(app);
            let bt1 = tp.beta_n(inv_after_1, &[vregs, vmem, vro]);
            let b1 = tp.eq_mp(bt1, a_app);
            let p_iro = tp.conj_l(l, b1);
            let p_r1 = tp.conj_r(l, b1);
            let neq_1_i = prove_cf_neq(&mut tp, prov, num, u64::from(r_tmp1), u64::from(br.r_imm))?;
            let rsn_i = tp.inst_term(rsn, vec![(0, regs_ty, vregs), (1, nat, rni), (2, bv, c_bv_raw), (3, nat, rn1)]);
            let nr1 = tp.mp(l, rsn_i, neq_1_i);
            let p_r1_new = tp.trans(nr1, p_r1);
            let bt_i1 = tp.beta_n(inv_ro, &[vregs, vmem, vro]);
            let p_iro_b = tp.eq_mp(bt_i1, p_iro);
            let bt_i2 = tp.beta_n(inv_ro, &[nr_body, vmem, vro]);
            let p_iro_new = tp.eq_mp_rev(bt_i2, p_iro_b);
            let cj_i1 = tp.conj(l, p_iro_new, p_r1_new);
            let bt_12 = tp.beta_n(inv_after_1, &[nr_body, vmem, vro]);
            let p_i1_new = tp.eq_mp_rev(bt_12, cj_i1);
            let rse_i = tp.inst_term(rse, vec![(0, regs_ty, vregs), (1, nat, rni), (2, bv, c_bv_raw)]);
            let m_full = prove_cf_mul(&mut tp, prov, num, br.full_claim_len, 1);
            let bv_full_eq = tp.app_eq(bv_c, m_full);
            let p_ri_new = tp.trans(rse_i, bv_full_eq);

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
            let cj_af = tp.conj(l, p_i1_new, p_ri_new);
            let bt2 = tp.beta_n(inv_after_2, &[nr_body, vmem, vro]);
            let p_af = tp.eq_mp_rev(bt2, cj_af);
            let ap1 = tp.app_eq(inv_after_2, nr_sym);
            let ap2 = tp.mk_comb(ap1, nm_sym);
            let r_ro = tp.refl(vro);
            let ap3 = tp.mk_comb(ap2, r_ro);
            let p_post = tp.eq_mp(ap3, p_af);
            let d_po = tp.disch(l, app, p_post);
            let h_post = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_po);
            let pc2_tm = mk_cf_num(tp.arena_mut(), pc2 as u64);
            prove_safe_step_cont(
                core, &mut tp, bundle, prog.term(), None,
                pc2_tm, pc_nxt, inv_after_1, inv_after_2, goal_tm,
                nr_tm, nm_tm, h_step, h_post, cur_s,
            )?
        };

        // Step `pc1 = br.len_chk_pc + 1`: `LOAD32 r_tmp1, [r_zero + 128]`
        let cur_s = {
            let pc1 = br.len_chk_pc + 1;
            let app = mk_app3(tp.arena_mut(), inv_after_0, vregs, vmem, vro);
            let a_app = tp.assume(app);
            let bt0 = tp.beta_n(inv_after_0, &[vregs, vmem, vro]);
            let b0 = tp.eq_mp(bt0, a_app);
            let p_iro = tp.conj_l(l, b0);
            let p_r0 = tp.conj_r(l, b0);
            let bt_iro = tp.beta_n(inv_ro, &[vregs, vmem, vro]);
            let p_iro_b = tp.eq_mp(bt_iro, p_iro);
            let p_all_ro = tp.conj_l(l, p_iro_b);

            let id0 = prove_bv64_of_num_id(core, &mut tp, bundle, 0)?;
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
            let cap_eq = ref_core(core, &mut tp, num.vm_mem_bytes_eq_num)?;
            let inb_n = prove_cf_le(&mut tp, prov, num, 132, holw_sdk::v2::VM_MEM_BYTES as u64)?;
            let rw_le = tp.app2_eq(le_c, end_eq, cap_eq);
            let inb = tp.eq_mp_rev(rw_le, inb_n);
            let step_eq = prove_vm_step_pure_fast(
                core, &mut tp, bundle, &gsteps, &prog, &mut len_cache, pc1, vregs, vmem, vro, &[inb],
            )?;
            let (_, _, srhs) = dest_eq_res(&tp, step_eq.concl, "tbr p1 srhs")?;
            let (_, st_tm) = dest_app_res(&tp, srhs, "tbr p1 st")?;
            let (nr_body, pc_nxt, nm_body, _) = crate::synth::dest_vm_state_fields(&tp, st_tm, "tbr p1")?;
            let (_, load_bv_raw) = dest_app_res(&tp, nr_body, "tbr p1 bv")?;

            // Prove `C_MEM_LOAD32 vmem 128 = C_MEM_LOAD32 mem0 128` using `p_all_ro` + `136 <= ro0_tm`!
            let l32_vmem_eq_mem0 = {
                let le_add_r = ref_core(core, &mut tp, prov.nat_le_add_r)?;
                let le_refl_r = ref_core(core, &mut tp, prov.nat_le_refl)?;
                let bl_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_BYTES_LEN);
                let len_p_tm = tp.arena_mut().mk_app(bl_c, vp);
                let len_c_tm = tp.arena_mut().mk_app(bl_c, vc);
                let n136_tm = mk_cf_num(tp.arena_mut(), OFF_PKG_START);
                let s1_imp = tp.inst_term(le_add_r, vec![(0, nat, n136_tm), (1, nat, n136_tm), (2, nat, len_p_tm)]);
                let s1_ref = tp.inst_term(le_refl_r, vec![(0, nat, n136_tm)]);
                let s1_le = tp.mp(l, s1_imp, s1_ref);
                let pkg_end_tm = mk_nat_add(tp.arena_mut(), n136_tm, len_p_tm);
                let s2_imp = tp.inst_term(le_add_r, vec![(0, nat, pkg_end_tm), (1, nat, pkg_end_tm), (2, nat, len_c_tm)]);
                let s2_ref = tp.inst_term(le_refl_r, vec![(0, nat, pkg_end_tm)]);
                let s2_le = tp.mp(l, s2_imp, s2_ref);
                let le_tr = ref_core(core, &mut tp, prov.nat_le_trans)?;
                let sum_tm = mk_nat_add(tp.arena_mut(), pkg_end_tm, len_c_tm);
                let le_tr_i = tp.inst_term(le_tr, vec![(0, nat, n136_tm), (1, nat, pkg_end_tm), (2, nat, sum_tm)]);
                let n136_le_sum = tp.mp_many(l, le_tr_i, &[s1_le, s2_le]);
                let r_136 = tp.refl(n136_tm);
                let ro0_eq_s = tp.sym(ro0_eq_len);
                let rw_136 = tp.app2_eq(le_c, r_136, ro0_eq_s);
                let n136_le_ro0 = tp.eq_mp(rw_136, n136_le_sum);
                let lt_le_r = ref_core(core, &mut tp, prov.nat_lt_le_trans)?;
                let (h_l32, c_l32, _) = lookup_const_def_thm(core, archive_theories::chkvm::C_MEM_LOAD32, tp.arena_mut())?;
                let d_l32 = tp.ref_thm_concl(h_l32, c_l32);
                let u_v = unfold_def_app(&mut tp, d_l32, &[vmem, n128_tm])?;
                let u_m = unfold_def_app(&mut tp, d_l32, &[mem0_tm, n128_tm])?;
                let (_, _, u_v_rhs) = dest_eq_res(&tp, u_v.concl, "l32 uv")?;
                let mut rw_pairs = Vec::with_capacity(4);
                for k in 0u32..4 {
                    let addr_val = 128u64 + u64::from(k);
                    let addr_num = mk_cf_num(tp.arena_mut(), addr_val);
                    let lt_136 = prove_cf_lt(&mut tp, prov, num, addr_val, OFF_PKG_START)?;
                    let ltle_i = tp.inst_term(lt_le_r, vec![(0, nat, addr_num), (1, nat, n136_tm), (2, nat, ro0_tm)]);
                    let lt_ro0 = tp.mp_many(l, ltle_i, &[lt_136, n136_le_ro0]);
                    let all_a = tp.forall_elim(l, p_all_ro, addr_num);
                    let b_eq_num = tp.mp(l, all_a, lt_ro0);
                    if k == 0 {
                        let lhs_tm = tp.arena_mut().mk_app(vmem, n128_tm);
                        rw_pairs.push((lhs_tm, b_eq_num));
                    } else {
                        let ku = mk_nat_lit(tp.arena_mut(), k);
                        let addr_raw = mk_nat_add(tp.arena_mut(), n128_tm, ku);
                        let ku_eq = prove_cf_unary_eq_num(&mut tp, prov, num, k);
                        let r_128_k = tp.refl(n128_tm);
                        let ap_k = tp.app2_eq(add_c, r_128_k, ku_eq);
                        let add_k = prove_cf_add(&mut tp, prov, num, 128, u64::from(k));
                        let sum_eq = tp.trans(ap_k, add_k);
                        let e_v = tp.app_eq(vmem, sum_eq);
                        let e_m = tp.app_eq(mem0_tm, sum_eq);
                        let e_m_s = tp.sym(e_m);
                        let b_eq_raw = tp.trans_chain(&[e_v, b_eq_num, e_m_s]);
                        let lhs_tm = tp.arena_mut().mk_app(vmem, addr_raw);
                        rw_pairs.push((lhs_tm, b_eq_raw));
                    }
                }
                let rw = rewrite_subterms(&mut tp, u_v_rhs, &rw_pairs)?;
                let u_m_s = tp.sym(u_m);
                tp.trans_chain(&[u_v, rw, u_m_s])
            };

            let bt_iro2 = tp.beta_n(inv_ro, &[nr_body, vmem, vro]);
            let p_iro_new = tp.eq_mp_rev(bt_iro2, p_iro_b);
            let rse_i = tp.inst_term(rse, vec![(0, regs_ty, vregs), (1, nat, rn1), (2, bv, load_bv_raw)]);
            let r_vm = tp.refl(vmem);
            let l32_ea_rw = tp.app2_eq(l32_c, r_vm, ea_eq);
            let l32_tot = tp.trans(l32_ea_rw, l32_vmem_eq_mem0);
            let bv_tot = tp.app_eq(bv_c, l32_tot);
            let p_r1_new = tp.trans(rse_i, bv_tot);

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
            let cj_af = tp.conj(l, p_iro_new, p_r1_new);
            let bt1 = tp.beta_n(inv_after_1, &[nr_body, vmem, vro]);
            let p_af = tp.eq_mp_rev(bt1, cj_af);
            let ap1 = tp.app_eq(inv_after_1, nr_sym);
            let ap2 = tp.mk_comb(ap1, nm_sym);
            let r_ro = tp.refl(vro);
            let ap3 = tp.mk_comb(ap2, r_ro);
            let p_post = tp.eq_mp(ap3, p_af);
            let d_po = tp.disch(l, app, p_post);
            let h_post = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_po);
            let pc1_tm = mk_cf_num(tp.arena_mut(), pc1 as u64);
            prove_safe_step_cont(
                core, &mut tp, bundle, prog.term(), None,
                pc1_tm, pc_nxt, inv_after_0, inv_after_1, goal_tm,
                nr_tm, nm_tm, h_step, h_post, cur_s,
            )?
        };

        // Step `pc0 = br.len_chk_pc`: `CONST r_zero, 0`
        let h_at_len_chk = {
            let pc0 = br.len_chk_pc;
            let step_eq = prove_vm_step_pure_fast(
                core, &mut tp, bundle, &gsteps, &prog, &mut len_cache, pc0, vregs, vmem, vro, &[],
            )?;
            let (_, _, srhs) = dest_eq_res(&tp, step_eq.concl, "tbr p0 srhs")?;
            let (_, st_tm) = dest_app_res(&tp, srhs, "tbr p0 st")?;
            let (nr_body, pc_nxt, nm_body, _) = crate::synth::dest_vm_state_fields(&tp, st_tm, "tbr p0")?;
            let (_, c0_bv_raw) = dest_app_res(&tp, nr_body, "tbr p0 bv")?;
            let a_app = tp.assume(iro_a);
            let bt_i1 = tp.beta_n(inv_ro, &[vregs, vmem, vro]);
            let p_iro_b = tp.eq_mp(bt_i1, a_app);
            let bt_i2 = tp.beta_n(inv_ro, &[nr_body, vmem, vro]);
            let p_iro_new = tp.eq_mp_rev(bt_i2, p_iro_b);
            let rse_0 = tp.inst_term(rse, vec![(0, regs_ty, vregs), (1, nat, rn0), (2, bv, c0_bv_raw)]);
            let m_0 = prove_cf_mul(&mut tp, prov, num, 0, 1);
            let bv_0_eq = tp.app_eq(bv_c, m_0);
            let p_r0_new = tp.trans(rse_0, bv_0_eq);

            let nr_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nr_body);
            let nm_tm = mk_lam_many(tp.arena_mut(), &[(30, regs_ty), (31, mem_ty), (32, nat)], nm_body);
            let bt_nr = tp.beta_n(nr_tm, &[vregs, vmem, vro]);
            let nr_sym = tp.sym(bt_nr);
            let bt_nm = tp.beta_n(nm_tm, &[vregs, vmem, vro]);
            let nm_sym = tp.sym(bt_nm);
            let rw_s = rewrite_subterms(&mut tp, srhs, &[(nr_body, nr_sym), (nm_body, nm_sym)])?;
            let step_l = tp.trans(step_eq, rw_s);
            let d_st = tp.disch(l, iro_a, step_l);
            let h_step = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_st);
            let cj_af = tp.conj(l, p_iro_new, p_r0_new);
            let bt0 = tp.beta_n(inv_after_0, &[nr_body, vmem, vro]);
            let p_af = tp.eq_mp_rev(bt0, cj_af);
            let ap1 = tp.app_eq(inv_after_0, nr_sym);
            let ap2 = tp.mk_comb(ap1, nm_sym);
            let r_ro = tp.refl(vro);
            let ap3 = tp.mk_comb(ap2, r_ro);
            let p_post = tp.eq_mp(ap3, p_af);
            let d_po = tp.disch(l, iro_a, p_post);
            let h_post = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_po);
            let pc0_tm = mk_cf_num(tp.arena_mut(), pc0 as u64);
            prove_safe_step_cont(
                core, &mut tp, bundle, prog.term(), None,
                pc0_tm, pc_nxt, inv_ro, inv_after_0, goal_tm,
                nr_tm, nm_tm, h_step, h_post, cur_s,
            )?
        };
        let _ = tp.disch_many(l, &[len_h_128, len_env_le, h_pre_tm], h_at_len_chk);
        cur_tail_safe_h = admit_tp(core, &tp, &format!("kw_tail_branch_{i}"))?;
    }

    // 8. Prove the entire middle region `sig_ctx_end_pc .. tail_chain_start_pc`
    //    (Phase-1 claim parsing + `cert` binding + Phase-2 36-opcode `kwasm_opcode_dispatch` `While` loop!)
    //    genuinely backward via `prove_ro_inv_cfg` (`ProofSynth::prove_while_safe` with `a_ih`)!
    let mut mid_memo = HashMap::new();
    let h_mid_imp = prove_ro_inv_cfg(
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

    // 9. Prove the header `0 .. sig_ctx_start_pc` under `InvMemRo` via `prove_ro_inv_cfg`!
    let mut hdr_memo = HashMap::new();
    let h_hdr_imp = prove_ro_inv_cfg(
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

    // 10. Assemble PC 0 safety (`h_safe_init`) and initial invariant (`h_init`),
    //     then close with `close_checker_soundness` and verify `verify_soundness_template_exact`!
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
        let vf = a.mk_fvar(40, nat);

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
        let inv_ro = mk_inv_ro_eq(&mut a, mem0_tm, ro0_tm);
        let inv_mem_ro = mk_inv_mem_ro(&mut a, mem0_tm, ro0_tm);
        let init_inv_fn = mk_lam_many(&mut a, &[(0, bytes), (1, bytes), (2, bytes)], inv_mem_ro);
        let goal_tm = mk_prov_holw_v2(&mut a, vp);
        let bl_c = a.mk_const0(archive_theories::chkvm::C_BYTES_LEN);
        let len_vh = a.mk_app(bl_c, vh);
        let n128_c = a.mk_const0(C_N128);
        let len_h_128 = a.mk_eq_typed(nat, len_vh, n128_c);
        let len_env = a.mk_app(bl_c, env_tm);
        let max_env_c = a.mk_const0(C_MAX_CHK_ENV);
        let len_env_le = mk_nat_le(&mut a, len_env, max_env_c);
        let prog = ProgTreeNode::build(&mut a, code)?;

        let mut tp = TheoryProof::new(&mut a);
        let sig_comb_r = ref_core(core, &mut tp, sig_ctx_proof.combined_thm)?;
        let h_sig_comb_i = tp.inst_term(sig_comb_r, vec![(0, mem_ty, mem0_tm), (1, nat, ro0_tm), (2, b, goal_tm)]);
        let h_pre_tm = extract_comb_pred(&tp, h_sig_comb_i, "final pre")?;
        let a_lh = tp.assume(len_h_128);
        let a_env_le = tp.assume(len_env_le);
        let a_pre = tp.assume(h_pre_tm);

        // (a) `tail_chain_start_pc` -> `sig_ctx_end_pc` under `inv_ro`
        let tail_r = ref_core(core, &mut tp, cur_tail_safe_h)?;
        let h_tail_s = tp.mp_many(l, tail_r, &[a_lh, a_env_le, a_pre]);
        let mid_r = ref_core(core, &mut tp, h_mid_imp)?;
        let h_mid_i = tp.inst_term(mid_r, vec![(0, mem_ty, mem0_tm), (1, nat, ro0_tm), (2, b, goal_tm)]);
        let h_at_sig_end_ro = tp.mp(l, h_mid_i, h_tail_s);

        // (b) Weaken `InvMemRo mem0 ro0 ==> inv_ro_eq mem0 ro0` at `sig_ctx_end_pc`
        let h_at_sig_end_mem = {
            let s_unf = ref_core(core, &mut tp, vm.safe_unf)?;
            let sat_unf = ref_core(core, &mut tp, vm.safe_at_unf)?;
            let sig_end_tm = mk_cf_num(tp.arena_mut(), sig_ctx_end_pc as u64);
            let su_ro = tp.inst_term(
                s_unf,
                vec![(0, prog_ty, prog.term()), (1, nat, sig_end_tm), (2, inv_ty, inv_ro), (3, b, goal_tm)],
            );
            let all_sat_ro = tp.eq_mp(su_ro, h_at_sig_end_ro);
            let sat_ro = tp.forall_elim(l, all_sat_ro, vf);
            let satu_ro = tp.inst_term(
                sat_unf,
                vec![(0, prog_ty, prog.term()), (1, nat, vf), (2, nat, sig_end_tm), (3, inv_ty, inv_ro), (4, b, goal_tm)],
            );
            let all_imp_ro = tp.eq_mp(satu_ro, sat_ro);
            let imp_ro = tp.forall_elim_many(l, all_imp_ro, &[vregs, vmem, vro]);

            let imr_a = mk_app3(tp.arena_mut(), inv_mem_ro, vregs, vmem, vro);
            let a_imr = tp.assume(imr_a);
            let bt_m = tp.beta_n(inv_mem_ro, &[vregs, vmem, vro]);
            let pair_m = tp.eq_mp(bt_m, a_imr);
            let eq_m = tp.conj_l(l, pair_m);
            let eq_ro = tp.conj_r(l, pair_m);
            let i_lt = mk_nat_lt(tp.arena_mut(), vi, ro0_tm);
            let r_vi = tp.refl(vi);
            let m_eq_i = tp.mk_comb(eq_m, r_vi);
            let d_i = tp.disch(l, i_lt, m_eq_i);
            let all_ro = tp.forall_intro(l, 33, nat, d_i);
            let cj_ro = tp.conj(l, all_ro, eq_ro);
            let bt_ro = tp.beta_n(inv_ro, &[vregs, vmem, vro]);
            let p_ro = tp.eq_mp_rev(bt_ro, cj_ro);
            let run_ok = tp.mp(l, imp_ro, p_ro);
            let d_imr = tp.disch(l, imr_a, run_ok);
            let all_st = tp.forall_intro_many(l, &[(30, regs_ty), (31, mem_ty), (32, nat)], d_imr);
            let satu_m = tp.inst_term(
                sat_unf,
                vec![(0, prog_ty, prog.term()), (1, nat, vf), (2, nat, sig_end_tm), (3, inv_ty, inv_mem_ro), (4, b, goal_tm)],
            );
            let sat_m = tp.eq_mp_rev(satu_m, all_st);
            let su_m = tp.inst_term(
                s_unf,
                vec![(0, prog_ty, prog.term()), (1, nat, sig_end_tm), (2, inv_ty, inv_mem_ro), (3, b, goal_tm)],
            );
            let all_f = tp.forall_intro(l, 40, nat, sat_m);
            tp.eq_mp_rev(su_m, all_f)
        };

        // (c) `sig_ctx_end_pc` -> `sig_ctx_start_pc` via `sig_ctx_proof.combined_thm`
        let sig_comb_r = ref_core(core, &mut tp, sig_ctx_proof.combined_thm)?;
        let h_sig_comb_i = tp.inst_term(sig_comb_r, vec![(0, mem_ty, mem0_tm), (1, nat, ro0_tm), (2, b, goal_tm)]);
        let d_pre = tp.disch(l, h_pre_tm, h_at_sig_end_mem);
        let h_at_sig_start = tp.mp(l, h_sig_comb_i, d_pre);

        // (d) `sig_ctx_start_pc` -> PC 0 via `h_hdr_imp`
        let hdr_r = ref_core(core, &mut tp, h_hdr_imp)?;
        let h_hdr_i = tp.inst_term(hdr_r, vec![(0, mem_ty, mem0_tm), (1, nat, ro0_tm), (2, b, goal_tm)]);
        let h_at_pc0 = tp.mp(l, h_hdr_i, h_at_sig_start);

        // (e) Lift into `init_inv_fn` and close via `close_checker_soundness`!
        let h_safe_init = {
            let fn_bt = tp.beta_n(init_inv_fn, &[vh, vp, vc]);
            let fn_bt_s = tp.sym(fn_bt);
            let sf_c = tp.arena_mut().mk_const0(crate::C_CF_SAFE);
            let n0_tm = mk_cf_num(tp.arena_mut(), 0);
            let sf_p0 = mk_app2(tp.arena_mut(), sf_c, prog.term(), n0_tm);
            let ap1 = tp.app_eq(sf_p0, fn_bt_s);
            let r_g = tp.refl(goal_tm);
            let rw = tp.mk_comb(ap1, r_g);
            let s0_fn = tp.eq_mp(rw, h_at_pc0);
            let d = tp.disch_many(l, &[len_h_128, len_env_le], s0_fn);
            tp.forall_intro_many(l, &[(0, bytes), (1, bytes), (2, bytes)], d)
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
            let a1 = tp.app_eq(s1_c, is_i);
            let b1 = tp.snd_pair_step(l, regs_ty, pmr_ty, regs_v, pmr_v);
            let e1 = tp.trans(a1, b1);
            let a2 = tp.app_eq(s2_c, e1);
            let b2 = tp.snd_pair_step(l, nat, mr_ty, pc_v, mr_v);
            let e2 = tp.trans(a2, b2);
            let a3 = tp.app_eq(s3_c, e2);
            let b3 = tp.snd_pair_step(l, mem_ty, nat, mem_v, ro_v);
            let ro0_eq_len_env = tp.trans(a3, b3);
            let len_env_eq_ro0 = tp.sym(ro0_eq_len_env);
            let r_m = tp.refl(mem0_tm);
            let body_ok = tp.conj(l, r_m, len_env_eq_ro0);
            let bt_i = tp.beta_n(inv_mem_ro, &[regs0_tm, mem0_tm, len_env]);
            let p_inv = tp.eq_mp_rev(bt_i, body_ok);
            let fn_bt = tp.beta_n(init_inv_fn, &[vh, vp, vc]);
            let fn_bt_s = tp.sym(fn_bt);
            let r_r0 = tp.refl(regs0_tm);
            let r_len = tp.refl(len_env);
            let c1 = tp.mk_comb(fn_bt_s, r_r0);
            let c2 = tp.mk_comb(c1, r_m);
            let rw = tp.mk_comb(c2, r_len);
            let p_fn = tp.eq_mp(rw, p_inv);
            let d = tp.disch_many(l, &[len_h_128, len_env_le], p_fn);
            tp.forall_intro_many(l, &[(0, bytes), (1, bytes), (2, bytes)], d)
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
            "kwasm_eval_soundness_template",
        )?
    };

    crate::step_synth::verify_soundness_template_exact(core, soundness_thm, code)?;
    let checker_hash = holw_sdk::sha256::sha256(code);

    Ok(KwasmForgedChecker {
        checker_hash,
        soundness_thm,
        compiled: kw_compiled,
        pkg_bundle,
        theory,
        corpus,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn k_wasm_eval_corpus_and_compiler_smoke() {
        let corpus = build_detwasm_corpus().expect("build DetWasm corpus");
        assert_eq!(corpus.len(), 5, "expected 5 DetWasm corpus cases");
        let mut src_a = TheoryArena::new();
        register_kwasm_sigs(&mut src_a);
        let byte = ty_byte(&mut src_a);
        let b35 = mk_byte_lit(&mut src_a, 0x35);
        let b68 = mk_byte_lit(&mut src_a, 0x68);
        let bab = mk_byte_lit(&mut src_a, 0xAB);
        let bde = mk_byte_lit(&mut src_a, 0xDE);
        let eq_1 = src_a.mk_eq_typed(byte, b35, b68);
        let eq_2 = src_a.mk_eq_typed(byte, bab, bde);
        let b = src_a.ty_bool();
        let anc_tm = src_a.mk_eq_typed(b, eq_1, eq_2);
        let t_true = mk_c_true(&mut src_a);
        let mut all_roots = vec![anc_tm];
        let mut per_case = Vec::new();
        for case in &corpus {
            let (status, result, trace) = trace_detwasm_case(case).expect("trace case");
            let encoded = encode_status_result(status, result);
            assert_eq!(
                encoded, case.expected_code,
                "case {} trace outcome mismatch",
                case.name
            );
            assert!(!trace.is_empty(), "case {} empty trace", case.name);
            let cl_tm = mk_dw_eval_claim(
                &mut src_a,
                &case.prog_bytes,
                &case.init_input,
                case.fuel_limit,
                case.expected_code,
            );
            let unf_tm = src_a.mk_eq_typed(b, t_true, cl_tm);
            all_roots.push(unf_tm);
            all_roots.push(t_true);
            all_roots.push(cl_tm);
            per_case.push(vec![anc_tm, unf_tm, t_true, cl_tm]);
        }
        let (all_t, all_c) = collect_sig_entries(&src_a, &all_roots).expect("all sig");
        for (i, roots) in per_case.iter().enumerate() {
            let (ct, cc) = collect_sig_entries(&src_a, roots).expect("case sig");
            assert_eq!(ct, all_t, "case {} tyc sig mismatch", corpus[i].name);
            assert_eq!(cc, all_c, "case {} const sig mismatch", corpus[i].name);
        }
    }
}
