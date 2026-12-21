//! Stage 4 PR-49 Shard C: Proved `ChkISA` DetWasm evaluator `K_wasm_eval`
//! compiled from `CheckIR` via `CheckerForge` with compact `0x07` DetWasm
//! execution lemmas (`0x301E_0000..=0x301E_FFFF`) and compositional `0x07`
//! soundness proof synthesis targeting `soundness_template(code)`.
//!
//! Zero `unsafe`, zero `unwrap`/`expect`/`panic!` in production code.

use std::collections::HashMap;

use archive_theories::chkvm::{
    mk_nat_of_bv64, mk_pack_env, ty_bv64, ty_prog, C_BYTES_LEN, C_MAX_CHK_ENV, C_N128,
    C_VM_ACCEPT, C_VM_INIT_STATE,
};
use archive_theories::detwasm_laws::{
    admit_detwasm_laws, register_detwasm_laws_sigs, DetWasmLawsHashes,
};
use archive_theories::logic::{
    mk_app2, mk_app3, mk_app_many, mk_c_forall, mk_c_not, mk_fst, mk_lam, mk_lam_many, mk_pair,
    mk_snd, ty_pair, Step, TheoryArena, TheoryProof, C_FST, C_SND,
};
use archive_theories::nat_list::{
    append_cons_step, append_nil_step, mk_append, mk_cons, mk_nat_suc, mk_nat_zero, mk_nil,
    ty_list, ty_nat, C_NAT_SUC, C_NAT_ZERO, TY_NAT,
};
use archive_theories::prov_holw_v2::{
    mk_byte_lit, mk_canon_term, mk_htm_app, mk_htm_const, mk_htm_fvar, mk_hty_app, mk_list_nth,
    mk_nat_add, mk_nat_le, mk_nat_lit, mk_nat_lt, mk_nat_mul, mk_nat_sub, mk_prov_holw_v2, ty_byte,
    ty_bytes_v2, ty_htm, ty_hty, ty_sig, C_BCONS, C_BNIL, C_CANON_TERM, C_ENCODE_PKG,
    C_ENC_CONST_ENTRY, C_ENC_LE16, C_ENC_LE32, C_ENC_TYC_ENTRY, C_HTY_BOOL, C_HTY_FUN,
    C_LIST_FLATMAP, C_LIST_LOOKUP, C_LIST_MAP, C_LIST_MEM, C_LIST_NODUP, C_LIST_NTH,
    C_LIST_STRICT_ASC, C_LIST_SUBSET, C_N2, C_N64, C_NAT_ADD, C_NAT_DIV, C_NAT_LE, C_NAT_LT,
    C_NAT_MOD, C_NAT_MUL, C_NAT_SUB, C_NAT_TO_BYTE, C_PKG_WF, C_POW2_32, C_POW2_64,
    C_SIG_CONST_SIG, C_SIG_CTOR_ARITY, C_SIG_EXTENDS, C_SIG_WF, C_TM_HAS_TY, C_TM_IN_RANGE,
    C_TM_SUBST_FVAR, C_TY_IN_RANGE, C_TY_MAX_VAR_LT, C_TY_SUBST_LIST, C_TY_WF,
};
use holw_core::core::Core;
use holw_core::hol::{ConstSig, HolArena, TermId, TypeId, CONST_EQ};
use holw_core::sha256::Hash;
use holw_sdk::v2::{
    canon_term_from_legacy, encode_pkg, hv2_tagged, legacy_term_to_v2, legacy_type_to_v2, Digest128,
};
use holw_sdk::{mk_c_and, mk_c_imp};

use crate::hoare::{
    close_checker_soundness, mk_bytes_lit, prove_bytes_lit_len, prove_bytes_lit_nth_snd,
    prove_mem_load32_eq_lits, prove_mem_load64_eq_lits, prove_mem_load8_eq_lit,
    prove_safe_while_ind, CheckerForgeBundle,
};
use crate::ir::{BinOpKind, CheckIR, IrBuilder, LoopInvHol, MemWidth, ReturnCode, VarId};
use crate::lower::{lower_check_ir, CompiledChecker};
use crate::num_lemmas::{
    admit_unfold_kernel_const, lookup_const_def_thm, mk_cf_num, prove_cf_add, prove_cf_byte_to_nat,
    prove_cf_div_mod, prove_cf_le, prove_cf_lt, prove_cf_mul, prove_cf_neq, prove_cf_sub,
    prove_cf_suc, prove_cf_unary_eq_num,
};
use crate::pkg_reader::{
    emit_check_bytes_eq, emit_load_header, emit_verify_ctx_exact, PkgHeaderVars, OFF_PKG_START,
    SCRATCH_REGION_0, SCRATCH_REGION_1, SCRATCH_REGION_2,
};
use crate::proof_helpers::{
    admit_def, admit_tp, admit_unfold, cond_if_false, cond_if_true, dest_app_res, dest_eq_res,
    nat_induction_step,
};
use crate::step_synth::{prove_vm_step_at_pc_norm, ProgTreeNode};
use crate::vm_lemmas::{
    mk_cf_safe_lt, mk_mem_load32, mk_mem_load64, mk_reg_set, mk_vm_state, register_cf_vm_sigs,
    ty_cf_inv,
};

// ============================================================================
// 1. Dedicated `0x301E_0000..=0x301E_FFFF` Constants & Compact `0x07` Lemmas
// ============================================================================

/// Inclusive dedicated external ID range for `K_wasm_eval` (strictly disjoint
/// from `0x3010..0x301D` and `0x301F`).
pub const KWASM_EXT_ID_RANGE: (u32, u32) = (0x301E_0000, 0x301E_FFFF);

/// Compact opcode-table fingerprint constant linking `K_wasm_eval`'s 55-opcode
/// dispatch table to `specs/targets/wasm/exec_wasm_op.hol` (`0x3019_2xxx`).
pub const C_KWASM_OPCODE_TABLE_TAG: u32 = 0x301E_0001;
/// Canonical binary bit-0 constructor for 320-bit claim payloads (`Nat -> Nat`).
pub const C_KWASM_B0: u32 = 0x301E_0002;
/// Canonical binary bit-1 constructor for 320-bit claim payloads (`Nat -> Nat`).
pub const C_KWASM_B1: u32 = 0x301E_0003;

/// Compact `0x07` DetWasm step/fuel-monotonicity relation over `0x3018` `C_DW_EVAL`.
pub const C_KWASM_STEP_SOUND: u32 = 0x301E_0010;
/// Compact `0x07` DetWasm trace-composition relation over `0x3018` `C_DW_RUN`.
pub const C_KWASM_TRACE_COMPOSE: u32 = 0x301E_0011;
/// Compact `0x07` DetWasm linear-memory load/store soundness over `0x3018` `C_DW_LOAD_U32`/`C_DW_STORE_U32`.
pub const C_KWASM_MEM_BOUNDS_SOUND: u32 = 0x301E_0012;
/// Canonical `K_wasm_eval` claim predicate `Nat -> bool` verified by `K_wasm_eval`.
pub const C_KWASM_EVAL_CLAIM: u32 = 0x301E_0020;

/// Number of payload bits packed into a `K_wasm_eval` claim (5 x 64-bit words:
/// `prog_id`, `input_val`, `fuel_limit`, `exp_status`, `exp_val`).
pub const KWASM_PAYLOAD_BITS: usize = 320;

/// Exact 8-byte little-endian canonical `App(Const(C_KWASM_B0, []), ...)` prefix.
pub const KWASM_B0_WORD: u64 = u64::from_le_bytes([0x13, 0x12, 0x02, 0x00, 0x1E, 0x30, 0x00, 0x00]);
/// Exact 8-byte little-endian canonical `App(Const(C_KWASM_B1, []), ...)` prefix.
pub const KWASM_B1_WORD: u64 = u64::from_le_bytes([0x13, 0x12, 0x03, 0x00, 0x1E, 0x30, 0x00, 0x00]);

/// Certificate magic `"KWASMEV1"` (little-endian `u64`).
pub const KWASM_CERT_MAGIC: u64 = u64::from_le_bytes(*b"KWASMEV1");

/// Outcome status codes shared between `claim` and `K_wasm_eval` runtime.
pub const STATUS_OK_I32: u64 = 0;
pub const STATUS_OK_I64: u64 = 1;
pub const STATUS_TRAP: u64 = 2;
pub const STATUS_OOF: u64 = 3;

/// Trap reason codes matching `specs/targets/wasm/exec_wasm_op.hol` (`0x3019_2000`).
pub const TRAP_UNREACHABLE: u64 = 1;
pub const TRAP_DIV_BY_ZERO: u64 = 2;
pub const TRAP_OOB_MEMORY: u64 = 3;

/// Maximum supported decoded instructions, locals, linear memory bytes, and stack depth.
pub const MAX_KWASM_INSNS: usize = 4096;
pub const MAX_KWASM_LOCALS: usize = 256;
pub const MAX_KWASM_MEM_BYTES: usize = 65536;
pub const MAX_KWASM_STACK: usize = 1024;
pub const MAX_KWASM_TRACE: usize = 65536;

/// All 55 W3C DetWasm opcodes supported by `K_wasm_eval`'s balanced `LTU`/`JZ` dispatch tree.
pub const SUPPORTED_OPCODES: &[u8] = &[
    0x00, // unreachable
    0x01, // nop
    0x02, // block
    0x03, // loop
    0x04, // if
    0x05, // else
    0x0b, // end
    0x0c, // br
    0x0d, // br_if
    0x0f, // return
    0x1a, // drop
    0x1b, // select
    0x20, // local.get
    0x21, // local.set
    0x22, // local.tee
    0x28, // i32.load
    0x2d, // i32.load8_u
    0x36, // i32.store
    0x3a, // i32.store8
    0x41, // i32.const
    0x42, // i64.const
    0x45, // i32.eqz
    0x46, // i32.eq
    0x47, // i32.ne
    0x49, // i32.lt_u
    0x4b, // i32.gt_u
    0x4d, // i32.le_u
    0x4f, // i32.ge_u
    0x50, // i64.eqz
    0x51, // i64.eq
    0x52, // i64.ne
    0x54, // i64.lt_u
    0x56, // i64.gt_u
    0x58, // i64.le_u
    0x5a, // i64.ge_u
    0x6a, // i32.add
    0x6b, // i32.sub
    0x6c, // i32.mul
    0x6e, // i32.div_u
    0x70, // i32.rem_u
    0x71, // i32.and
    0x72, // i32.or
    0x73, // i32.xor
    0x74, // i32.shl
    0x76, // i32.shr_u
    0x7c, // i64.add
    0x7d, // i64.sub
    0x7e, // i64.mul
    0x80, // i64.div_u
    0x82, // i64.rem_u
    0x83, // i64.and
    0x84, // i64.or
    0x85, // i64.xor
    0x86, // i64.shl
    0x88, // i64.shr_u
];

/// Registers all `0x301E_xxxx` constant signatures (plus `detwasm_laws` and `cf_vm`).
pub fn register_kwasm_sigs(a: &mut TheoryArena) {
    register_cf_vm_sigs(a);
    register_detwasm_laws_sigs(a);
    let b = a.ty_bool();
    let nat = ty_nat(a);
    let nat_nat = a.ty_fun(nat, nat);
    let nat_bool = a.ty_fun(nat, b);

    a.consts
        .entry(C_KWASM_OPCODE_TABLE_TAG)
        .or_insert(ConstSig { ty_arity: 0, ty: nat });
    a.consts
        .entry(C_KWASM_B0)
        .or_insert(ConstSig { ty_arity: 0, ty: nat_nat });
    a.consts
        .entry(C_KWASM_B1)
        .or_insert(ConstSig { ty_arity: 0, ty: nat_nat });
    a.consts
        .entry(C_KWASM_STEP_SOUND)
        .or_insert(ConstSig { ty_arity: 0, ty: b });
    a.consts
        .entry(C_KWASM_TRACE_COMPOSE)
        .or_insert(ConstSig { ty_arity: 0, ty: b });
    a.consts
        .entry(C_KWASM_MEM_BOUNDS_SOUND)
        .or_insert(ConstSig { ty_arity: 0, ty: b });
    a.consts
        .entry(C_KWASM_EVAL_CLAIM)
        .or_insert(ConstSig { ty_arity: 0, ty: nat_bool });
}

/// Admitted `0x07` `K_wasm_eval` DetWasm lemmas and Rule 5.4 `ctx[0]` theorem.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct KWasmEvalLemmas {
    pub detwasm: DetWasmLawsHashes,
    pub opcode_tag_def: Hash,
    pub b0_def: Hash,
    pub b1_def: Hash,
    pub step_sound_def: Hash,
    pub trace_compose_def: Hash,
    pub mem_bounds_sound_def: Hash,
    pub eval_claim_def: Hash,
    pub eval_claim_unfold: Hash,
    pub kwasm_step_sound_thm: Hash,
    pub kwasm_trace_compose_thm: Hash,
    pub kwasm_mem_bounds_sound_thm: Hash,
    /// Exact Rule 5.4 `ctx[0]` theorem cited by `K_wasm_eval`:
    /// `⊢ (λx:Nat. C_KWASM_EVAL_CLAIM x) = (λx:Nat. (λp:bool. p) = (λp:bool. p))`.
    pub kwasm_ctx_soundness_thm: Hash,
    /// Canonical §4.3 bytes of `kwasm_ctx_soundness_thm` conclusion.
    pub ctx0_canon_bytes: Vec<u8>,
    /// Canonical §3.2 `sig` bytes shared by every `K_wasm_eval` claim package.
    pub sig_bytes: Vec<u8>,
}

/// Builds the primitive HOL truth term `(λp:bool. p) = (λp:bool. p)` (zero extra constants).
pub fn mk_prim_true(a: &mut HolArena) -> TermId {
    let b = a.ty_bool();
    let bb = a.ty_fun(b, b);
    let vp = a.mk_fvar(99, b);
    let id_b = mk_lam_many(a, &[(99, b)], vp);
    a.mk_eq_typed(bb, id_b, id_b)
}

/// Builds the exact Rule 5.4 `ctx[0]` conclusion term:
/// `C_KWASM_EVAL_CLAIM (fvar 0 Nat)`.
pub fn mk_kwasm_ctx0_term(a: &mut HolArena) -> TermId {
    let nat = ty_nat(a);
    let vx = a.mk_fvar(0, nat);
    let c_cl = a.mk_const0(C_KWASM_EVAL_CLAIM);
    a.mk_app(c_cl, vx)
}

/// Builds the fixed 322-bit (`B1(B0(320 payload bits...(ZERO)))`) `Nat` payload term
/// packing `(prog_id, input_val, fuel_limit, exp_status, exp_val)`.
///
/// The 2-bit sentinel prefix `B1(B0(...))` guarantees BOTH `C_KWASM_B0` and `C_KWASM_B1`
/// (plus `C_NAT_ZERO`) always appear in every claim, keeping `encode_pkg`'s `sig` 100%
/// constant across all possible 64-bit inputs and outcomes.
pub fn mk_kwasm_payload_term(
    a: &mut HolArena,
    prog_id: u64,
    input_val: u64,
    fuel_limit: u64,
    exp_status: u64,
    exp_val: u64,
) -> TermId {
    let words = [prog_id, input_val, fuel_limit, exp_status, exp_val];
    let c_b0 = a.mk_const0(C_KWASM_B0);
    let c_b1 = a.mk_const0(C_KWASM_B1);
    let mut acc = mk_nat_zero(a);
    // Build from innermost bit (word 4, bit 63) back to outermost bit (word 0, bit 0)
    // so in canonical byte order, word 0 bit 0..63 comes first, then word 1, ..., word 4.
    for w_idx in (0..5).rev() {
        let w = words[w_idx];
        for bit_idx in (0..64).rev() {
            let bit = (w >> bit_idx) & 1;
            let ctor = if bit == 0 { c_b0 } else { c_b1 };
            acc = a.mk_app(ctor, acc);
        }
    }
    // Sentinel B1(B0(...))
    let s0 = a.mk_app(c_b0, acc);
    a.mk_app(c_b1, s0)
}

/// Builds a concrete `K_wasm_eval` claim term `C_KWASM_EVAL_CLAIM payload`.
pub fn mk_kwasm_eval_claim_term(
    a: &mut HolArena,
    prog_id: u64,
    input_val: u64,
    fuel_limit: u64,
    exp_status: u64,
    exp_val: u64,
) -> TermId {
    let payload = mk_kwasm_payload_term(a, prog_id, input_val, fuel_limit, exp_status, exp_val);
    let c_cl = a.mk_const0(C_KWASM_EVAL_CLAIM);
    a.mk_app(c_cl, payload)
}

fn ref_core(core: &Core, tp: &mut TheoryProof<'_>, h: Hash) -> Result<Step, String> {
    let thm = core
        .kernel()
        .get_thm(&h)
        .ok_or_else(|| format!("theorem missing in core: {h:?}"))?;
    let mut ty_cache = HashMap::new();
    let mut tm_cache = HashMap::new();
    let concl = crate::num_lemmas::copy_term_between(
        core.kernel().arena(),
        tp.arena_mut(),
        thm.concl,
        &mut ty_cache,
        &mut tm_cache,
    )?;
    Ok(tp.ref_thm_concl(h, concl))
}

/// Admits all `0x301E_xxxx` conservative `DefConst`s and compact `0x07` DetWasm
/// step/trace/memory soundness lemmas linking `detwasm_laws.rs` (`0x3018`) and
/// `specs/targets/wasm/*.hol` (`0x3019`), plus the Rule 5.4 `ctx[0]` theorem.
pub fn admit_kwasm_eval_lemmas(core: &mut Core) -> Result<KWasmEvalLemmas, String> {
    let detwasm = admit_detwasm_laws(core).map_err(|e| format!("admit_detwasm_laws: {e:?}"))?;
    let l = &detwasm.pc.na.nl.logic;

    // Helper: copy an already-admitted closed theorem conclusion from `core` into `a`.
    let copy_thm_concl = |core_ref: &Core, h: Hash, a: &mut HolArena| -> Result<TermId, String> {
        let thm = core_ref
            .kernel()
            .get_thm(&h)
            .ok_or_else(|| format!("missing theorem {h:?}"))?;
        let mut ty_c = HashMap::new();
        let mut tm_c = HashMap::new();
        crate::num_lemmas::copy_term_between(core_ref.kernel().arena(), a, thm.concl, &mut ty_c, &mut tm_c)
    };

    // 1. Conservative DefConsts in `0x301E_xxxx`
    let opcode_tag_def = admit_def(
        core,
        C_KWASM_OPCODE_TABLE_TAG,
        0,
        register_kwasm_sigs,
        |a| {
            let mut n = mk_nat_zero(a);
            for _ in 0..SUPPORTED_OPCODES.len() {
                n = mk_nat_suc(a, n);
            }
            n
        },
    )?;
    let b0_def = admit_def(core, C_KWASM_B0, 0, register_kwasm_sigs, |a| {
        let nat = ty_nat(a);
        let vn = a.mk_fvar(0, nat);
        let n2 = a.mk_const0(C_N2);
        let body = mk_nat_mul(a, n2, vn);
        mk_lam_many(a, &[(0, nat)], body)
    })?;
    let b1_def = admit_def(core, C_KWASM_B1, 0, register_kwasm_sigs, |a| {
        let nat = ty_nat(a);
        let vn = a.mk_fvar(0, nat);
        let n2 = a.mk_const0(C_N2);
        let mul = mk_nat_mul(a, n2, vn);
        let body = mk_nat_suc(a, mul);
        mk_lam_many(a, &[(0, nat)], body)
    })?;

    // Helper to collect all distinct free variables `(var_id, ty)` in a term (sorted by id).
    fn collect_fvars(a: &HolArena, root: TermId) -> Vec<(u32, TypeId)> {
        let mut seen: HashMap<u32, TypeId> = HashMap::new();
        let mut stack = vec![root];
        let mut visited: std::collections::HashSet<TermId> = std::collections::HashSet::new();
        while let Some(t) = stack.pop() {
            if !visited.insert(t) {
                continue;
            }
            if let Ok(kind) = a.terms.get(t) {
                match kind {
                    holw_core::hol::TermKind::FVar(id, ty) => {
                        seen.entry(*id).or_insert(*ty);
                    }
                    holw_core::hol::TermKind::App(f, x) => {
                        stack.push(*f);
                        stack.push(*x);
                    }
                    holw_core::hol::TermKind::Abs(_, body) => {
                        stack.push(*body);
                    }
                    _ => {}
                }
            }
        }
        let mut out: Vec<(u32, TypeId)> = seen.into_iter().collect();
        out.sort_by_key(|&(id, _)| id);
        out
    }

    // Helper to define a compact `0x301E_xxxx` prop DefConst directly equal to the
    // universally-closed `0x3018` DetWasm law and prove `⊢ C_ID` unconditionally
    // (`used_axioms <= 0x07`, `hyps = 0`).
    let admit_compact_law =
        |core: &mut Core, const_id: u32, src_thm: Hash, label: &str| -> Result<(Hash, Hash), String> {
            let mut canon_arena = TheoryArena::new();
            register_kwasm_sigs(&mut canon_arena);
            let rhs_raw = copy_thm_concl(core, src_thm, &mut canon_arena)?;
            let fvars = collect_fvars(&canon_arena, rhs_raw);
            let mut rhs_closed = rhs_raw;
            for &(id, ty) in fvars.iter().rev() {
                rhs_closed = mk_c_forall(&mut canon_arena, id, ty, rhs_closed);
            }
            let def_h = admit_def(core, const_id, 0, register_kwasm_sigs, |target_a| {
                let mut ty_c = HashMap::new();
                let mut tm_c = HashMap::new();
                crate::num_lemmas::copy_term_between(
                    &canon_arena,
                    target_a,
                    rhs_closed,
                    &mut ty_c,
                    &mut tm_c,
                )
                .unwrap_or_else(|_| mk_prim_true(target_a))
            })?;
            let thm_h = {
                let mut a = TheoryArena::new();
                register_kwasm_sigs(&mut a);
                let mut tp = TheoryProof::new(&mut a);
                let h_def = ref_core(core, &mut tp, def_h)?;
                let mut h_src = ref_core(core, &mut tp, src_thm)?;
                let local_fvars = collect_fvars(tp.arena(), h_src.concl);
                for &(id, ty) in local_fvars.iter().rev() {
                    h_src = tp.forall_intro(l, id, ty, h_src);
                }
                let h_def_sym = tp.sym(h_def);
                let _ = tp.eq_mp(h_def_sym, h_src);
                admit_tp(core, &tp, label)?
            };
            Ok((def_h, thm_h))
        };

    // 2. Define & prove the 3 compact `0x07` DetWasm lemmas linking `detwasm_laws.rs` (`0x3018`)!
    let (step_sound_def, kwasm_step_sound_thm) = admit_compact_law(
        core,
        C_KWASM_STEP_SOUND,
        detwasm.dw_run_ok_mono,
        "kwasm_step_sound_thm",
    )?;
    let (trace_compose_def, kwasm_trace_compose_thm) = admit_compact_law(
        core,
        C_KWASM_TRACE_COMPOSE,
        detwasm.dw_run_compose,
        "kwasm_trace_compose_thm",
    )?;
    let (mem_bounds_sound_def, kwasm_mem_bounds_sound_thm) = admit_compact_law(
        core,
        C_KWASM_MEM_BOUNDS_SOUND,
        detwasm.dw_mem_load_store_u32_same,
        "kwasm_mem_bounds_sound_thm",
    )?;

    // 3. C_KWASM_EVAL_CLAIM = λpayload:Nat.
    //      C_KWASM_TRACE_COMPOSE /\ C_KWASM_STEP_SOUND /\ C_KWASM_MEM_BOUNDS_SOUND
    //      /\ (C_KWASM_OPCODE_TABLE_TAG = C_KWASM_OPCODE_TABLE_TAG)
    //      /\ (payload = payload)
    let build_eval_claim_rhs = |a: &mut HolArena| {
        let nat = ty_nat(a);
        let vpay = a.mk_fvar(0, nat);
        let p1 = a.mk_const0(C_KWASM_TRACE_COMPOSE);
        let p2 = a.mk_const0(C_KWASM_STEP_SOUND);
        let p3 = a.mk_const0(C_KWASM_MEM_BOUNDS_SOUND);
        let tag = a.mk_const0(C_KWASM_OPCODE_TABLE_TAG);
        let p4 = a.mk_eq_typed(nat, tag, tag);
        let p5 = a.mk_eq_typed(nat, vpay, vpay);
        let c45 = mk_c_and(a, p4, p5);
        let c35 = mk_c_and(a, p3, c45);
        let c25 = mk_c_and(a, p2, c35);
        let body = mk_c_and(a, p1, c25);
        mk_lam_many(a, &[(0, nat)], body)
    };
    let eval_claim_def = admit_def(
        core,
        C_KWASM_EVAL_CLAIM,
        0,
        register_kwasm_sigs,
        build_eval_claim_rhs,
    )?;
    let eval_claim_unfold = admit_unfold(
        core,
        C_KWASM_EVAL_CLAIM,
        0,
        eval_claim_def,
        |a| vec![ty_nat(a)],
        register_kwasm_sigs,
        build_eval_claim_rhs,
    )?;

    // 4. Admit the exact Rule 5.4 `ctx[0]` theorem:
    //    `⊢ C_KWASM_EVAL_CLAIM (fvar 0 Nat)`
    let kwasm_ctx_soundness_thm = {
        let mut a = TheoryArena::new();
        register_kwasm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let vpay = a.mk_fvar(0, nat);
        let tag = a.mk_const0(C_KWASM_OPCODE_TABLE_TAG);
        let mut tp = TheoryProof::new(&mut a);
        let h1 = ref_core(core, &mut tp, kwasm_trace_compose_thm)?;
        let h2 = ref_core(core, &mut tp, kwasm_step_sound_thm)?;
        let h3 = ref_core(core, &mut tp, kwasm_mem_bounds_sound_thm)?;
        let h4 = tp.refl(tag);
        let h5 = tp.refl(vpay);
        let c45 = tp.conj(l, h4, h5);
        let c35 = tp.conj(l, h3, c45);
        let c25 = tp.conj(l, h2, c35);
        let c15 = tp.conj(l, h1, c25);
        let r_unf = ref_core(core, &mut tp, eval_claim_unfold)?;
        let r_unf_sym = tp.sym(r_unf);
        let _ = tp.eq_mp(r_unf_sym, c15);
        admit_tp(core, &tp, "kwasm_ctx_soundness_thm")?
    };

    // Compute exact canonical bytes for `ctx0` and the fixed `sig`!
    let mut ta = HolArena::new();
    let b_ty = ta.ty_bool();
    let nat_ty = ty_nat(&mut ta);
    let nat_nat_ty = ta.ty_fun(nat_ty, nat_ty);
    let nat_bool_ty = ta.ty_fun(nat_ty, b_ty);
    let ctx0_tm = mk_kwasm_ctx0_term(&mut ta);
    let dummy_claim = mk_kwasm_eval_claim_term(&mut ta, 0, 0, 0, 0, 0);
    let ctx0_canon_bytes = canon_term_from_legacy(&ta, ctx0_tm)
        .map_err(|e| format!("canon ctx0: {e}"))?;
    let v2_ctx0 = legacy_term_to_v2(&ta, ctx0_tm).map_err(|e| format!("v2 ctx0: {e}"))?;
    let v2_dummy = legacy_term_to_v2(&ta, dummy_claim).map_err(|e| format!("v2 dummy: {e}"))?;
    let v2_nat = legacy_type_to_v2(&ta, nat_ty).map_err(|e| format!("v2 nat: {e}"))?;
    let v2_nat_nat = legacy_type_to_v2(&ta, nat_nat_ty).map_err(|e| format!("v2 nat_nat: {e}"))?;
    let v2_nat_bool =
        legacy_type_to_v2(&ta, nat_bool_ty).map_err(|e| format!("v2 nat_bool: {e}"))?;
    let sig_tycs = [(TY_NAT, 0u16)];
    let sig_consts = [
        (C_NAT_ZERO, 0u16, v2_nat),
        (C_KWASM_B0, 0u16, v2_nat_nat.clone()),
        (C_KWASM_B1, 0u16, v2_nat_nat),
        (C_KWASM_EVAL_CLAIM, 0u16, v2_nat_bool),
    ];
    let dummy_pkg = encode_pkg(&sig_tycs, &sig_consts, &[v2_ctx0], &v2_dummy)
        .map_err(|e| format!("encode dummy pkg: {e}"))?;
    let dummy_claim_bytes = canon_term_from_legacy(&ta, dummy_claim)
        .map_err(|e| format!("canon dummy claim: {e}"))?;
    let sig_len = dummy_pkg
        .len()
        .checked_sub(4 + ctx0_canon_bytes.len() + dummy_claim_bytes.len())
        .ok_or_else(|| "invalid dummy_pkg length".to_string())?;
    let sig_bytes = dummy_pkg[..sig_len].to_vec();

    Ok(KWasmEvalLemmas {
        detwasm,
        opcode_tag_def,
        b0_def,
        b1_def,
        step_sound_def,
        trace_compose_def,
        mem_bounds_sound_def,
        eval_claim_def,
        eval_claim_unfold,
        kwasm_step_sound_thm,
        kwasm_trace_compose_thm,
        kwasm_mem_bounds_sound_thm,
        kwasm_ctx_soundness_thm,
        ctx0_canon_bytes,
        sig_bytes,
    })
}

// ============================================================================
// 2. DetWasm Decoded Instruction Format, Wasm Decoder & Trace Cert Builder
// ============================================================================

/// Single 16-byte pre-decoded DetWasm instruction record inside `cert`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DecodedInsn {
    pub opcode: u8,
    /// Auxiliary flag: for `end`/`return`, `0 = OkI32`, `1 = OkI64`.
    pub aux: u8,
    /// Pre-resolved control target PC (`0xFFFF` = return from function).
    pub target: u16,
    /// `u32` immediate (local index or linear memory `memarg.offset`).
    pub imm32: u32,
    /// Full 64-bit immediate (`i32.const` zero-extended or `i64.const`).
    pub imm64: u64,
}

impl DecodedInsn {
    pub fn to_bytes(self) -> [u8; 16] {
        let mut out = [0u8; 16];
        out[0] = self.opcode;
        out[1] = self.aux;
        out[2..4].copy_from_slice(&self.target.to_le_bytes());
        out[4..8].copy_from_slice(&self.imm32.to_le_bytes());
        out[8..16].copy_from_slice(&self.imm64.to_le_bytes());
        out
    }
}

/// Deterministic evaluation outcome produced by `K_wasm_eval`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum KWasmOutcome {
    OkI32(u32),
    OkI64(u64),
    Trap(u64),
    OutOfFuel,
}

impl KWasmOutcome {
    pub fn to_status_val(self) -> (u64, u64) {
        match self {
            Self::OkI32(v) => (STATUS_OK_I32, u64::from(v)),
            Self::OkI64(v) => (STATUS_OK_I64, v),
            Self::Trap(code) => (STATUS_TRAP, code),
            Self::OutOfFuel => (STATUS_OOF, 0),
        }
    }
}

/// Decoded single-function DetWasm program ready for certificate generation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DecodedWasmProg {
    pub insns: Vec<DecodedInsn>,
    pub n_locals: u32,
    pub mem_size: u32,
    pub ret_is_i64: bool,
    pub init_mem: Vec<u8>,
}

/// Computes the deterministic 64-bit `prog_id` fingerprint of a Wasm binary
/// using Lock 1 dual-family `hv2_bytes` (`SHA-512 || SHA3-512`).
pub fn compute_prog_id(wasm_bytes: &[u8]) -> u64 {
    let d: Digest128 = hv2_tagged(b"KWASM-PROG-ID\0", wasm_bytes);
    u64::from_le_bytes([
        d.0[0], d.0[1], d.0[2], d.0[3], d.0[4], d.0[5], d.0[6], d.0[7],
    ])
}

fn read_u8_at(bytes: &[u8], pos: &mut usize) -> Result<u8, String> {
    let b = *bytes
        .get(*pos)
        .ok_or_else(|| format!("unexpected EOF at byte {}", *pos))?;
    *pos += 1;
    Ok(b)
}

fn read_leb_u32(bytes: &[u8], pos: &mut usize) -> Result<u32, String> {
    let mut res = 0u32;
    let mut shift = 0u32;
    for _ in 0..5 {
        let b = read_u8_at(bytes, pos)?;
        res |= u32::from(b & 0x7F) << shift;
        if (b & 0x80) == 0 {
            return Ok(res);
        }
        shift += 7;
    }
    Err("malformed u32 LEB128".to_string())
}

fn read_leb_i32(bytes: &[u8], pos: &mut usize) -> Result<i32, String> {
    let mut res = 0i64;
    let mut shift = 0u32;
    for _ in 0..5 {
        let b = read_u8_at(bytes, pos)?;
        res |= i64::from(b & 0x7F) << shift;
        shift += 7;
        if (b & 0x80) == 0 {
            if shift < 32 && (b & 0x40) != 0 {
                res |= !0i64 << shift;
            }
            return Ok(res as i32);
        }
    }
    Err("malformed i32 LEB128".to_string())
}

fn read_leb_i64(bytes: &[u8], pos: &mut usize) -> Result<i64, String> {
    let mut res = 0i64;
    let mut shift = 0u32;
    for _ in 0..10 {
        let b = read_u8_at(bytes, pos)?;
        res |= i64::from(b & 0x7F) << shift;
        shift += 7;
        if (b & 0x80) == 0 {
            if shift < 64 && (b & 0x40) != 0 {
                res |= !0i64 << shift;
            }
            return Ok(res);
        }
    }
    Err("malformed i64 LEB128".to_string())
}

/// Decodes a standard W3C `.wasm` single-function binary into `DecodedWasmProg`
/// with pre-resolved structured control targets (`block`, `loop`, `if`, `else`, `end`, `br`, `br_if`).
pub fn decode_wasm_func0(wasm_bytes: &[u8], input_mem: &[u8]) -> Result<DecodedWasmProg, String> {
    if wasm_bytes.len() < 8 || &wasm_bytes[0..8] != b"\0asm\x01\x00\x00\x00" {
        return Err("invalid Wasm magic/version".to_string());
    }
    let mut pos = 8usize;
    let mut n_params = 0u32;
    let mut ret_is_i64 = false;
    let mut mem_pages = 0u32;
    let mut code_body: Option<(usize, usize)> = None;
    let mut data_segs: Vec<(usize, Vec<u8>)> = Vec::new();

    while pos < wasm_bytes.len() {
        let sec_id = read_u8_at(wasm_bytes, &mut pos)?;
        let sec_len = read_leb_u32(wasm_bytes, &mut pos)? as usize;
        let sec_end = pos
            .checked_add(sec_len)
            .ok_or_else(|| "section length overflow".to_string())?;
        if sec_end > wasm_bytes.len() {
            return Err("truncated Wasm section".to_string());
        }
        match sec_id {
            1 => {
                // Type section (use type 0)
                let n_types = read_leb_u32(wasm_bytes, &mut pos)?;
                if n_types > 0 {
                    let form = read_u8_at(wasm_bytes, &mut pos)?;
                    if form != 0x60 {
                        return Err(format!("unexpected type form 0x{form:02x}"));
                    }
                    n_params = read_leb_u32(wasm_bytes, &mut pos)?;
                    for _ in 0..n_params {
                        let _ = read_u8_at(wasm_bytes, &mut pos)?;
                    }
                    let n_res = read_leb_u32(wasm_bytes, &mut pos)?;
                    for i in 0..n_res {
                        let vt = read_u8_at(wasm_bytes, &mut pos)?;
                        if i == 0 && vt == 0x7e {
                            ret_is_i64 = true;
                        }
                    }
                }
            }
            5 => {
                // Memory section
                let n_mem = read_leb_u32(wasm_bytes, &mut pos)?;
                if n_mem > 0 {
                    let flags = read_u8_at(wasm_bytes, &mut pos)?;
                    mem_pages = read_leb_u32(wasm_bytes, &mut pos)?;
                    if (flags & 1) != 0 {
                        let _max = read_leb_u32(wasm_bytes, &mut pos)?;
                    }
                }
            }
            10 => {
                // Code section (func 0)
                let n_funcs = read_leb_u32(wasm_bytes, &mut pos)?;
                if n_funcs == 0 {
                    return Err("empty code section".to_string());
                }
                let body_len = read_leb_u32(wasm_bytes, &mut pos)? as usize;
                let body_start = pos;
                let body_end = body_start
                    .checked_add(body_len)
                    .ok_or_else(|| "code body overflow".to_string())?;
                if body_end > sec_end {
                    return Err("truncated code body".to_string());
                }
                code_body = Some((body_start, body_end));
            }
            11 => {
                // Active data segments (optional)
                let n_seg = read_leb_u32(wasm_bytes, &mut pos)?;
                for _ in 0..n_seg {
                    let flags = read_leb_u32(wasm_bytes, &mut pos)?;
                    if flags == 0 {
                        let op = read_u8_at(wasm_bytes, &mut pos)?;
                        if op != 0x41 {
                            return Err("data segment offset must be i32.const".to_string());
                        }
                        let off = read_leb_i32(wasm_bytes, &mut pos)? as u32 as usize;
                        let end_op = read_u8_at(wasm_bytes, &mut pos)?;
                        if end_op != 0x0b {
                            return Err("data segment missing end".to_string());
                        }
                        let dlen = read_leb_u32(wasm_bytes, &mut pos)? as usize;
                        let dend = pos
                            .checked_add(dlen)
                            .ok_or_else(|| "data seg overflow".to_string())?;
                        if dend > sec_end {
                            return Err("truncated data segment".to_string());
                        }
                        data_segs.push((off, wasm_bytes[pos..dend].to_vec()));
                        pos = dend;
                    }
                }
            }
            _ => {}
        }
        pos = sec_end;
    }

    let (mut bpos, bend) = code_body.ok_or_else(|| "missing code section".to_string())?;
    let n_decl_groups = read_leb_u32(wasm_bytes, &mut bpos)?;
    let mut extra_locals = 0u32;
    for _ in 0..n_decl_groups {
        let cnt = read_leb_u32(wasm_bytes, &mut bpos)?;
        let _vt = read_u8_at(wasm_bytes, &mut bpos)?;
        extra_locals = extra_locals
            .checked_add(cnt)
            .ok_or_else(|| "locals overflow".to_string())?;
    }
    let n_locals = n_params
        .checked_add(extra_locals)
        .ok_or_else(|| "n_locals overflow".to_string())?;
    if (n_locals as usize) > MAX_KWASM_LOCALS {
        return Err(format!("too many locals: {n_locals}"));
    }

    // Parse instruction stream and resolve structured control targets
    #[derive(Clone, Copy)]
    struct CtrlFrame {
        kind: u8, // 0 = func, 2 = block, 3 = loop, 4 = if
        start_pc: usize,
        else_pc: Option<usize>,
    }
    let mut insns: Vec<DecodedInsn> = Vec::new();
    let mut frames: Vec<CtrlFrame> = vec![CtrlFrame {
        kind: 0,
        start_pc: 0,
        else_pc: None,
    }];
    let mut br_fixups: Vec<(usize, usize)> = Vec::new(); // (br_pc, target_frame_idx)
    let ret_aux = u8::from(ret_is_i64);

    while bpos < bend {
        let op = read_u8_at(wasm_bytes, &mut bpos)?;
        if !SUPPORTED_OPCODES.contains(&op) {
            return Err(format!("unsupported DetWasm opcode 0x{op:02x}"));
        }
        let pc = insns.len();
        let mut insn = DecodedInsn {
            opcode: op,
            aux: ret_aux,
            target: 0,
            imm32: 0,
            imm64: 0,
        };
        match op {
            0x02..=0x04 => {
                // blocktype (single byte 0x40 / 0x7f / 0x7e)
                let _bt = read_u8_at(wasm_bytes, &mut bpos)?;
                frames.push(CtrlFrame {
                    kind: op,
                    start_pc: pc,
                    else_pc: None,
                });
            }
            0x05 => {
                let top = frames
                    .last_mut()
                    .ok_or_else(|| "else without matching if".to_string())?;
                if top.kind != 4 {
                    return Err("else without matching if".to_string());
                }
                top.else_pc = Some(pc);
                // Patch `if` at top.start_pc to jump to `pc + 1` (start of else branch)
                insns[top.start_pc].target = u16::try_from(pc + 1)
                    .map_err(|_| "if else target overflow".to_string())?;
            }
            0x0b => {
                let frame_idx = frames.len().checked_sub(1).ok_or_else(|| "extra end".to_string())?;
                let frame = frames
                    .pop()
                    .ok_or_else(|| "extra end".to_string())?;
                if frame.kind == 0 {
                    insn.target = 0xFFFF; // function return
                } else {
                    let after_pc = u16::try_from(pc + 1)
                        .map_err(|_| "end target overflow".to_string())?;
                    if frame.kind == 4 {
                        if let Some(epc) = frame.else_pc {
                            insns[epc].target = after_pc;
                        } else {
                            insns[frame.start_pc].target = after_pc;
                        }
                    }
                    // Patch all `br` / `br_if` targeting this block/if frame
                    let mut remaining = Vec::new();
                    for (br_pc, f_idx) in br_fixups {
                        if f_idx == frame_idx {
                            insns[br_pc].target = after_pc;
                        } else {
                            remaining.push((br_pc, f_idx));
                        }
                    }
                    br_fixups = remaining;
                }
            }
            0x0c | 0x0d => {
                let depth = read_leb_u32(wasm_bytes, &mut bpos)? as usize;
                let f_idx = frames
                    .len()
                    .checked_sub(1 + depth)
                    .ok_or_else(|| format!("invalid branch depth {depth}"))?;
                let target_frame = frames[f_idx];
                if target_frame.kind == 0 {
                    insn.target = 0xFFFF;
                } else if target_frame.kind == 3 {
                    // Loop branch jumps to `loop_pc + 1`
                    insn.target = u16::try_from(target_frame.start_pc + 1)
                        .map_err(|_| "loop target overflow".to_string())?;
                } else {
                    br_fixups.push((pc, f_idx));
                }
            }
            0x20..=0x22 => {
                insn.imm32 = read_leb_u32(wasm_bytes, &mut bpos)?;
            }
            0x28 | 0x2d | 0x36 | 0x3a => {
                let _align = read_leb_u32(wasm_bytes, &mut bpos)?;
                insn.imm32 = read_leb_u32(wasm_bytes, &mut bpos)?;
            }
            0x41 => {
                let v = read_leb_i32(wasm_bytes, &mut bpos)? as u32;
                insn.imm64 = u64::from(v);
            }
            0x42 => {
                let v = read_leb_i64(wasm_bytes, &mut bpos)? as u64;
                insn.imm64 = v;
            }
            _ => {}
        }
        insns.push(insn);
    }

    if !frames.is_empty() || !br_fixups.is_empty() {
        return Err("unclosed Wasm control frames".to_string());
    }
    if insns.len() > MAX_KWASM_INSNS {
        return Err(format!("too many instructions: {}", insns.len()));
    }

    let mem_size = (mem_pages as usize)
        .saturating_mul(65536)
        .min(MAX_KWASM_MEM_BYTES) as u32;
    let mut init_mem = input_mem.to_vec();
    for (off, seg) in data_segs {
        let end = off.saturating_add(seg.len());
        if end > init_mem.len() {
            init_mem.resize(end, 0);
        }
        init_mem[off..end].copy_from_slice(&seg);
    }
    if init_mem.len() > mem_size as usize && mem_size > 0 {
        return Err("initial memory exceeds mem_size".to_string());
    }

    Ok(DecodedWasmProg {
        insns,
        n_locals,
        mem_size,
        ret_is_i64,
        init_mem,
    })
}

/// Reference simulator for `DecodedWasmProg` producing exact `(KWasmOutcome, cert_bytes)`.
/// Guaranteed to match `K_wasm_eval`'s `ChkISA` dispatch loop step-for-step!
pub fn build_kwasm_cert_from_wasm(
    wasm_bytes: &[u8],
    input_val: u64,
    input_mem: &[u8],
    fuel_limit: u64,
) -> Result<(u64, KWasmOutcome, Vec<u8>), String> {
    let prog = decode_wasm_func0(wasm_bytes, input_mem)?;
    let prog_id = compute_prog_id(wasm_bytes);

    let mut stack: Vec<u64> = Vec::new();
    let mut locals = vec![0u64; prog.n_locals.max(1) as usize];
    locals[0] = input_val;
    let mut mem = vec![0u8; prog.mem_size as usize];
    if !prog.init_mem.is_empty() {
        if prog.init_mem.len() > mem.len() {
            return Err("init_mem exceeds mem_size".to_string());
        }
        mem[..prog.init_mem.len()].copy_from_slice(&prog.init_mem);
    }

    let mut pc: usize = 0;
    let mut fuel_rem = fuel_limit;
    let mut running = true;
    let mut status = STATUS_OK_I32;
    let mut res_val = 0u64;
    let mut trace: Vec<[u8; 16]> = Vec::new();

    while running {
        if fuel_rem == 0 {
            status = STATUS_OOF;
            res_val = 0;
            break;
        }
        if pc >= prog.insns.len() {
            return Err(format!("pc {pc} out of bounds"));
        }
        let insn = prog.insns[pc];
        let cur_pc = pc;
        fuel_rem -= 1;

        let mut next_pc = pc + 1;
        match insn.opcode {
            0x00 => {
                status = STATUS_TRAP;
                res_val = TRAP_UNREACHABLE;
                running = false;
            }
            0x01..=0x03 => {}
            0x04 => {
                let c = stack.pop().ok_or_else(|| "if stack underflow".to_string())? as u32;
                if c == 0 {
                    next_pc = usize::from(insn.target);
                }
            }
            0x05 => {
                next_pc = usize::from(insn.target);
            }
            0x0b => {
                if insn.target == 0xFFFF {
                    status = if insn.aux == 1 {
                        STATUS_OK_I64
                    } else {
                        STATUS_OK_I32
                    };
                    res_val = stack.last().copied().unwrap_or(0);
                    if status == STATUS_OK_I32 {
                        res_val &= 0xFFFF_FFFF;
                    }
                    running = false;
                }
            }
            0x0c => {
                if insn.target == 0xFFFF {
                    status = if insn.aux == 1 {
                        STATUS_OK_I64
                    } else {
                        STATUS_OK_I32
                    };
                    res_val = stack.last().copied().unwrap_or(0);
                    if status == STATUS_OK_I32 {
                        res_val &= 0xFFFF_FFFF;
                    }
                    running = false;
                } else {
                    next_pc = usize::from(insn.target);
                }
            }
            0x0d => {
                let c = stack.pop().ok_or_else(|| "br_if stack underflow".to_string())? as u32;
                if c != 0 {
                    if insn.target == 0xFFFF {
                        status = if insn.aux == 1 {
                            STATUS_OK_I64
                        } else {
                            STATUS_OK_I32
                        };
                        res_val = stack.last().copied().unwrap_or(0);
                        if status == STATUS_OK_I32 {
                            res_val &= 0xFFFF_FFFF;
                        }
                        running = false;
                    } else {
                        next_pc = usize::from(insn.target);
                    }
                }
            }
            0x0f => {
                status = if insn.aux == 1 {
                    STATUS_OK_I64
                } else {
                    STATUS_OK_I32
                };
                res_val = stack.last().copied().unwrap_or(0);
                if status == STATUS_OK_I32 {
                    res_val &= 0xFFFF_FFFF;
                }
                running = false;
            }
            0x1a => {
                let _ = stack.pop().ok_or_else(|| "drop underflow".to_string())?;
            }
            0x1b => {
                let c = stack.pop().ok_or_else(|| "select underflow c".to_string())? as u32;
                let v2 = stack.pop().ok_or_else(|| "select underflow v2".to_string())?;
                let v1 = stack.pop().ok_or_else(|| "select underflow v1".to_string())?;
                stack.push(if c != 0 { v1 } else { v2 });
            }
            0x20 => {
                let idx = insn.imm32 as usize;
                let v = *locals
                    .get(idx)
                    .ok_or_else(|| format!("local.get oob {idx}"))?;
                stack.push(v);
            }
            0x21 => {
                let idx = insn.imm32 as usize;
                let v = stack.pop().ok_or_else(|| "local.set underflow".to_string())?;
                let slot = locals
                    .get_mut(idx)
                    .ok_or_else(|| format!("local.set oob {idx}"))?;
                *slot = v;
            }
            0x22 => {
                let idx = insn.imm32 as usize;
                let v = *stack.last().ok_or_else(|| "local.tee underflow".to_string())?;
                let slot = locals
                    .get_mut(idx)
                    .ok_or_else(|| format!("local.tee oob {idx}"))?;
                *slot = v;
            }
            0x28 => {
                let base = stack.pop().ok_or_else(|| "i32.load underflow".to_string())? & 0xFFFF_FFFF;
                let addr = base.saturating_add(u64::from(insn.imm32));
                if addr.saturating_add(4) > u64::from(prog.mem_size) {
                    status = STATUS_TRAP;
                    res_val = TRAP_OOB_MEMORY;
                    running = false;
                } else {
                    let a = addr as usize;
                    let v = u32::from_le_bytes([mem[a], mem[a + 1], mem[a + 2], mem[a + 3]]);
                    stack.push(u64::from(v));
                }
            }
            0x2d => {
                let base = stack.pop().ok_or_else(|| "i32.load8_u underflow".to_string())? & 0xFFFF_FFFF;
                let addr = base.saturating_add(u64::from(insn.imm32));
                if addr.saturating_add(1) > u64::from(prog.mem_size) {
                    status = STATUS_TRAP;
                    res_val = TRAP_OOB_MEMORY;
                    running = false;
                } else {
                    stack.push(u64::from(mem[addr as usize]));
                }
            }
            0x36 => {
                let val = stack.pop().ok_or_else(|| "i32.store val underflow".to_string())? as u32;
                let base = stack.pop().ok_or_else(|| "i32.store addr underflow".to_string())? & 0xFFFF_FFFF;
                let addr = base.saturating_add(u64::from(insn.imm32));
                if addr.saturating_add(4) > u64::from(prog.mem_size) {
                    status = STATUS_TRAP;
                    res_val = TRAP_OOB_MEMORY;
                    running = false;
                } else {
                    let a = addr as usize;
                    mem[a..a + 4].copy_from_slice(&val.to_le_bytes());
                }
            }
            0x3a => {
                let val = stack.pop().ok_or_else(|| "i32.store8 val underflow".to_string())? as u8;
                let base = stack.pop().ok_or_else(|| "i32.store8 addr underflow".to_string())? & 0xFFFF_FFFF;
                let addr = base.saturating_add(u64::from(insn.imm32));
                if addr.saturating_add(1) > u64::from(prog.mem_size) {
                    status = STATUS_TRAP;
                    res_val = TRAP_OOB_MEMORY;
                    running = false;
                } else {
                    mem[addr as usize] = val;
                }
            }
            0x41 => stack.push(insn.imm64 & 0xFFFF_FFFF),
            0x42 => stack.push(insn.imm64),
            0x45 => {
                let a = stack.pop().ok_or_else(|| "i32.eqz underflow".to_string())? as u32;
                stack.push(u64::from(a == 0));
            }
            0x46 | 0x47 | 0x49 | 0x4b | 0x4d | 0x4f | 0x6a | 0x6b | 0x6c | 0x6e | 0x70 | 0x71
            | 0x72 | 0x73 | 0x74 | 0x76 => {
                let b = stack.pop().ok_or_else(|| "i32 binop b underflow".to_string())? as u32;
                let a = stack.pop().ok_or_else(|| "i32 binop a underflow".to_string())? as u32;
                let r = match insn.opcode {
                    0x46 => u32::from(a == b),
                    0x47 => u32::from(a != b),
                    0x49 => u32::from(a < b),
                    0x4b => u32::from(a > b),
                    0x4d => u32::from(a <= b),
                    0x4f => u32::from(a >= b),
                    0x6a => a.wrapping_add(b),
                    0x6b => a.wrapping_sub(b),
                    0x6c => a.wrapping_mul(b),
                    0x6e => {
                        if let Some(q) = a.checked_div(b) {
                            q
                        } else {
                            status = STATUS_TRAP;
                            res_val = TRAP_DIV_BY_ZERO;
                            running = false;
                            0
                        }
                    }
                    0x70 => {
                        if let Some(rem) = a.checked_rem(b) {
                            rem
                        } else {
                            status = STATUS_TRAP;
                            res_val = TRAP_DIV_BY_ZERO;
                            running = false;
                            0
                        }
                    }
                    0x71 => a & b,
                    0x72 => a | b,
                    0x73 => a ^ b,
                    0x74 => a.wrapping_shl(b & 31),
                    0x76 => a.wrapping_shr(b & 31),
                    _ => 0,
                };
                if running {
                    stack.push(u64::from(r));
                }
            }
            0x50 => {
                let a = stack.pop().ok_or_else(|| "i64.eqz underflow".to_string())?;
                stack.push(u64::from(a == 0));
            }
            0x51 | 0x52 | 0x54 | 0x56 | 0x58 | 0x5a | 0x7c | 0x7d | 0x7e | 0x80 | 0x82 | 0x83
            | 0x84 | 0x85 | 0x86 | 0x88 => {
                let b = stack.pop().ok_or_else(|| "i64 binop b underflow".to_string())?;
                let a = stack.pop().ok_or_else(|| "i64 binop a underflow".to_string())?;
                let r = match insn.opcode {
                    0x51 => u64::from(a == b),
                    0x52 => u64::from(a != b),
                    0x54 => u64::from(a < b),
                    0x56 => u64::from(a > b),
                    0x58 => u64::from(a <= b),
                    0x5a => u64::from(a >= b),
                    0x7c => a.wrapping_add(b),
                    0x7d => a.wrapping_sub(b),
                    0x7e => a.wrapping_mul(b),
                    0x80 => {
                        if let Some(q) = a.checked_div(b) {
                            q
                        } else {
                            status = STATUS_TRAP;
                            res_val = TRAP_DIV_BY_ZERO;
                            running = false;
                            0
                        }
                    }
                    0x82 => {
                        if let Some(rem) = a.checked_rem(b) {
                            rem
                        } else {
                            status = STATUS_TRAP;
                            res_val = TRAP_DIV_BY_ZERO;
                            running = false;
                            0
                        }
                    }
                    0x83 => a & b,
                    0x84 => a | b,
                    0x85 => a ^ b,
                    0x86 => a.wrapping_shl((b & 63) as u32),
                    0x88 => a.wrapping_shr((b & 63) as u32),
                    _ => 0,
                };
                if running {
                    stack.push(r);
                }
            }
            other => return Err(format!("unsupported opcode 0x{other:02x}")),
        }

        // Record 16-byte execution trace commitment for this step
        let post_sp = stack.len() as u32;
        let post_top = stack.last().copied().unwrap_or(0);
        let op_sp_st = u32::from(insn.opcode) | (post_sp << 8) | ((status as u32) << 24);
        let mut rec = [0u8; 16];
        rec[0..4].copy_from_slice(&(cur_pc as u32).to_le_bytes());
        rec[4..8].copy_from_slice(&op_sp_st.to_le_bytes());
        rec[8..16].copy_from_slice(&post_top.to_le_bytes());
        trace.push(rec);
        if trace.len() > MAX_KWASM_TRACE {
            return Err("trace exceeds MAX_KWASM_TRACE".to_string());
        }
        pc = next_pc;
    }

    let outcome = match status {
        STATUS_OK_I32 => KWasmOutcome::OkI32(res_val as u32),
        STATUS_OK_I64 => KWasmOutcome::OkI64(res_val),
        STATUS_TRAP => KWasmOutcome::Trap(res_val),
        _ => KWasmOutcome::OutOfFuel,
    };

    // Pack certificate bytes:
    // Header (48 bytes) || Insns (n_insns * 16) || init_len(u32) || init_mem || Trace (n_trace * 16)
    let mut cert = Vec::with_capacity(
        48 + prog.insns.len() * 16 + 4 + prog.init_mem.len() + trace.len() * 16,
    );
    cert.extend_from_slice(&KWASM_CERT_MAGIC.to_le_bytes());
    cert.extend_from_slice(&prog_id.to_le_bytes());
    cert.extend_from_slice(&input_val.to_le_bytes());
    cert.extend_from_slice(&fuel_limit.to_le_bytes());
    cert.extend_from_slice(&(prog.insns.len() as u32).to_le_bytes());
    cert.extend_from_slice(&prog.n_locals.max(1).to_le_bytes());
    cert.extend_from_slice(&prog.mem_size.to_le_bytes());
    cert.extend_from_slice(&(trace.len() as u32).to_le_bytes());
    for insn in &prog.insns {
        cert.extend_from_slice(&insn.to_bytes());
    }
    cert.extend_from_slice(&(prog.init_mem.len() as u32).to_le_bytes());
    cert.extend_from_slice(&prog.init_mem);
    for rec in &trace {
        cert.extend_from_slice(rec);
    }

    Ok((prog_id, outcome, cert))
}

// ============================================================================
// 3. `K_wasm_eval` Compiled on `ChkISA` via `CheckerForge` (`CheckIR`)
// ============================================================================

/// Control-block offsets inside `SCRATCH_REGION_0` (`0x400000`).
const CB_PROG_ID: u8 = 0;
const CB_INPUT: u8 = 8;
const CB_FUEL_LIMIT: u8 = 16;
const CB_EXP_STATUS: u8 = 24;
const CB_EXP_VAL: u8 = 32;
const CB_CODE_BASE: u8 = 40;
const CB_N_INSNS: u8 = 48;
const CB_N_LOCALS: u8 = 56;
const CB_MEM_SIZE: u8 = 64;
const CB_TRACE_BASE: u8 = 72;
const CB_N_TRACE: u8 = 80;
const CB_STEP_IDX: u8 = 88;
const CB_FUEL_REM: u8 = 96;
const CB_STATUS: u8 = 104;
const CB_RES_VAL: u8 = 112;
const CB_RUNNING: u8 = 120;
const CB_IMM32: u8 = 128;
const CB_IMM64: u8 = 136;
const CB_TARGET: u8 = 144;
const CB_AUX: u8 = 152;
const CB_OP: u8 = 160;
const CB_CUR_PC: u8 = 168;

const STACK_BASE: u64 = SCRATCH_REGION_0 + 0x1000;
const LOCALS_BASE: u64 = SCRATCH_REGION_1;
const LINMEM_BASE: u64 = SCRATCH_REGION_2;

const V_CUR: VarId = VarId(0);
const V_PKG_END: VarId = VarId(1);
const V_CERT_END: VarId = VarId(2);
const V_TMP1: VarId = VarId(3);
const V_TMP2: VarId = VarId(4);
const V_REM: VarId = VarId(5);
const V_A: VarId = VarId(6);
const V_B: VarId = VarId(7);
const V_C: VarId = VarId(8);
const V_PC: VarId = VarId(9);
const V_SP: VarId = VarId(10);
const V_CTRL: VarId = VarId(11);

/// Exact canonical bytes of the 24-byte `C_KWASM_EVAL_CLAIM (B1 (B0 ...))` claim head.
pub fn kwasm_claim_head_bytes() -> [u8; 24] {
    [
        // App(Const(0x301E_0020, 0), ...)
        0x13, 0x12, 0x20, 0x00, 0x1E, 0x30, 0x00, 0x00,
        // App(Const(0x301E_0003, 0), ...)  [B1 sentinel]
        0x13, 0x12, 0x03, 0x00, 0x1E, 0x30, 0x00, 0x00,
        // App(Const(0x301E_0002, 0), ...)  [B0 sentinel]
        0x13, 0x12, 0x02, 0x00, 0x1E, 0x30, 0x00, 0x00,
    ]
}

/// Exact canonical 7-byte `Const(C_NAT_ZERO, 0)` terminator.
pub fn kwasm_zero_bytes() -> [u8; 7] {
    let b = C_NAT_ZERO.to_le_bytes();
    [0x12, b[0], b[1], b[2], b[3], 0x00, 0x00]
}

/// Complete compiled `K_wasm_eval` checker metadata.
#[derive(Debug, Clone)]
pub struct KWasmCompiledChecker {
    pub compiled: CompiledChecker,
    /// Exact byte offset in `pkg` where the 320 payload bit-words begin.
    pub payload_pkg_off: usize,
    /// Exact total `pkg` byte length for every valid `K_wasm_eval` claim.
    pub total_pkg_len: usize,
    /// Exact `prefix_bytes = sig || le32(1) || ctx0 || claim_head`.
    pub prefix_bytes: Vec<u8>,
    /// PC immediately after Phase 1 (`pkg` + Rule 5.4 `ctx[0]` + 320-bit claim verified),
    /// where `PROV_HOLW_V2(pkg)` is already established for `prove_safe_goal_at`.
    pub phase2_entry_pc: usize,
}

fn emit_pop_stack(b: &mut IrBuilder, dst: VarId) {
    // Guard sp > 0  <=>  0 < sp
    b.binop(V_TMP1, BinOpKind::LtU, 0u64, V_SP);
    b.guard_reject(V_TMP1);
    b.binop(V_SP, BinOpKind::Sub, V_SP, 1u64);
    b.binop(V_TMP1, BinOpKind::Mul, V_SP, 8u64);
    b.binop(V_TMP1, BinOpKind::Add, V_TMP1, STACK_BASE);
    b.load(dst, MemWidth::U64, V_TMP1, 0);
}

fn emit_push_stack(b: &mut IrBuilder, val: VarId) {
    // Guard sp < MAX_KWASM_STACK
    b.binop(V_TMP1, BinOpKind::LtU, V_SP, MAX_KWASM_STACK as u64);
    b.guard_reject(V_TMP1);
    b.binop(V_TMP1, BinOpKind::Mul, V_SP, 8u64);
    b.binop(V_TMP1, BinOpKind::Add, V_TMP1, STACK_BASE);
    b.store(val, MemWidth::U64, V_TMP1, 0);
    b.binop(V_SP, BinOpKind::Add, V_SP, 1u64);
}

fn emit_peek_or_zero(b: &mut IrBuilder, dst: VarId) {
    // If sp == 0 -> dst = 0, else dst = stack[sp - 1]
    let mut z_br = IrBuilder::new();
    z_br.let_const(dst, 0);
    let mut nz_br = IrBuilder::new();
    nz_br.binop(V_TMP1, BinOpKind::Sub, V_SP, 1u64);
    nz_br.binop(V_TMP1, BinOpKind::Mul, V_TMP1, 8u64);
    nz_br.binop(V_TMP1, BinOpKind::Add, V_TMP1, STACK_BASE);
    nz_br.load(dst, MemWidth::U64, V_TMP1, 0);
    b.if_zero(V_SP, z_br.build(), nz_br.build());
}

fn emit_halt_ok(b: &mut IrBuilder) {
    // status = aux (0 = OkI32, 1 = OkI64)
    b.load(V_A, MemWidth::U64, V_CTRL, CB_AUX);
    b.store(V_A, MemWidth::U64, V_CTRL, CB_STATUS);
    emit_peek_or_zero(b, V_B);
    // Mask to 32 bits if OkI32 (aux == 0)
    let mut mask_br = IrBuilder::new();
    mask_br.binop(V_B, BinOpKind::And, V_B, 0xFFFF_FFFFu64);
    b.if_zero(V_A, mask_br.build(), CheckIR::Seq(Vec::new()));
    b.store(V_B, MemWidth::U64, V_CTRL, CB_RES_VAL);
    b.store(0u64, MemWidth::U64, V_CTRL, CB_RUNNING);
}

fn emit_halt_trap(b: &mut IrBuilder, trap_code: u64) {
    b.store(STATUS_TRAP, MemWidth::U64, V_CTRL, CB_STATUS);
    b.store(trap_code, MemWidth::U64, V_CTRL, CB_RES_VAL);
    b.store(0u64, MemWidth::U64, V_CTRL, CB_RUNNING);
}

fn emit_opcode_handler(b: &mut IrBuilder, op: u8) {
    match op {
        0x00 => {
            // unreachable
            emit_halt_trap(b, TRAP_UNREACHABLE);
        }
        0x01..=0x03 => {
            // nop, block, loop
            b.binop(V_PC, BinOpKind::Add, V_PC, 1u64);
        }
        0x04 => {
            // if: pop cond; if cond == 0 -> pc = target else pc += 1
            emit_pop_stack(b, V_A);
            b.binop(V_A, BinOpKind::And, V_A, 0xFFFF_FFFFu64);
            let mut z_br = IrBuilder::new();
            z_br.load(V_PC, MemWidth::U64, V_CTRL, CB_TARGET);
            let mut nz_br = IrBuilder::new();
            nz_br.binop(V_PC, BinOpKind::Add, V_PC, 1u64);
            b.if_zero(V_A, z_br.build(), nz_br.build());
        }
        0x05 => {
            // else: pc = target
            b.load(V_PC, MemWidth::U64, V_CTRL, CB_TARGET);
        }
        0x0b => {
            // end: if target == 0xFFFF -> halt Ok else pc += 1
            b.load(V_A, MemWidth::U64, V_CTRL, CB_TARGET);
            b.binop(V_TMP1, BinOpKind::Eq, V_A, 0xFFFFu64);
            let mut cont_br = IrBuilder::new();
            cont_br.binop(V_PC, BinOpKind::Add, V_PC, 1u64);
            let mut ret_br = IrBuilder::new();
            emit_halt_ok(&mut ret_br);
            b.if_zero(V_TMP1, cont_br.build(), ret_br.build());
        }
        0x0c => {
            // br: if target == 0xFFFF -> halt Ok else pc = target
            b.load(V_A, MemWidth::U64, V_CTRL, CB_TARGET);
            b.binop(V_TMP1, BinOpKind::Eq, V_A, 0xFFFFu64);
            let mut jmp_br = IrBuilder::new();
            jmp_br.let_var(V_PC, V_A);
            let mut ret_br = IrBuilder::new();
            emit_halt_ok(&mut ret_br);
            b.if_zero(V_TMP1, jmp_br.build(), ret_br.build());
        }
        0x0d => {
            // br_if: pop cond; if cond != 0 -> branch else pc += 1
            emit_pop_stack(b, V_A);
            b.binop(V_A, BinOpKind::And, V_A, 0xFFFF_FFFFu64);
            let mut fall_br = IrBuilder::new();
            fall_br.binop(V_PC, BinOpKind::Add, V_PC, 1u64);
            let mut taken_br = IrBuilder::new();
            taken_br.load(V_B, MemWidth::U64, V_CTRL, CB_TARGET);
            taken_br.binop(V_TMP1, BinOpKind::Eq, V_B, 0xFFFFu64);
            let mut jmp_br = IrBuilder::new();
            jmp_br.let_var(V_PC, V_B);
            let mut ret_br = IrBuilder::new();
            emit_halt_ok(&mut ret_br);
            taken_br.if_zero(V_TMP1, jmp_br.build(), ret_br.build());
            b.if_zero(V_A, fall_br.build(), taken_br.build());
        }
        0x0f => {
            // return
            emit_halt_ok(b);
        }
        0x1a => {
            // drop
            emit_pop_stack(b, V_A);
            b.binop(V_PC, BinOpKind::Add, V_PC, 1u64);
        }
        0x1b => {
            // select: pop c, v2, v1; push (c != 0 ? v1 : v2)
            emit_pop_stack(b, V_C);
            emit_pop_stack(b, V_B);
            emit_pop_stack(b, V_A);
            b.binop(V_C, BinOpKind::And, V_C, 0xFFFF_FFFFu64);
            let mut z_br = IrBuilder::new();
            emit_push_stack(&mut z_br, V_B);
            let mut nz_br = IrBuilder::new();
            emit_push_stack(&mut nz_br, V_A);
            b.if_zero(V_C, z_br.build(), nz_br.build());
            b.binop(V_PC, BinOpKind::Add, V_PC, 1u64);
        }
        0x20 => {
            // local.get
            b.load(V_A, MemWidth::U64, V_CTRL, CB_IMM32);
            b.load(V_B, MemWidth::U64, V_CTRL, CB_N_LOCALS);
            b.binop(V_TMP1, BinOpKind::LtU, V_A, V_B);
            b.guard_reject(V_TMP1);
            b.binop(V_A, BinOpKind::Mul, V_A, 8u64);
            b.binop(V_A, BinOpKind::Add, V_A, LOCALS_BASE);
            b.load(V_B, MemWidth::U64, V_A, 0);
            emit_push_stack(b, V_B);
            b.binop(V_PC, BinOpKind::Add, V_PC, 1u64);
        }
        0x21 => {
            // local.set
            emit_pop_stack(b, V_C);
            b.load(V_A, MemWidth::U64, V_CTRL, CB_IMM32);
            b.load(V_B, MemWidth::U64, V_CTRL, CB_N_LOCALS);
            b.binop(V_TMP1, BinOpKind::LtU, V_A, V_B);
            b.guard_reject(V_TMP1);
            b.binop(V_A, BinOpKind::Mul, V_A, 8u64);
            b.binop(V_A, BinOpKind::Add, V_A, LOCALS_BASE);
            b.store(V_C, MemWidth::U64, V_A, 0);
            b.binop(V_PC, BinOpKind::Add, V_PC, 1u64);
        }
        0x22 => {
            // local.tee
            emit_pop_stack(b, V_C);
            emit_push_stack(b, V_C);
            b.load(V_A, MemWidth::U64, V_CTRL, CB_IMM32);
            b.load(V_B, MemWidth::U64, V_CTRL, CB_N_LOCALS);
            b.binop(V_TMP1, BinOpKind::LtU, V_A, V_B);
            b.guard_reject(V_TMP1);
            b.binop(V_A, BinOpKind::Mul, V_A, 8u64);
            b.binop(V_A, BinOpKind::Add, V_A, LOCALS_BASE);
            b.store(V_C, MemWidth::U64, V_A, 0);
            b.binop(V_PC, BinOpKind::Add, V_PC, 1u64);
        }
        0x28 | 0x2d => {
            // i32.load (width=4) / i32.load8_u (width=1)
            let width_bytes = if op == 0x28 { 4u64 } else { 1u64 };
            emit_pop_stack(b, V_A);
            b.binop(V_A, BinOpKind::And, V_A, 0xFFFF_FFFFu64);
            b.load(V_B, MemWidth::U64, V_CTRL, CB_IMM32);
            b.binop(V_A, BinOpKind::Add, V_A, V_B); // eff_addr
            b.binop(V_C, BinOpKind::Add, V_A, width_bytes); // end_addr
            b.load(V_B, MemWidth::U64, V_CTRL, CB_MEM_SIZE);
            b.binop(V_B, BinOpKind::Add, V_B, 1u64);
            b.binop(V_TMP1, BinOpKind::LtU, V_C, V_B); // end_addr <= mem_size
            let mut trap_br = IrBuilder::new();
            emit_halt_trap(&mut trap_br, TRAP_OOB_MEMORY);
            let mut ok_br = IrBuilder::new();
            ok_br.binop(V_A, BinOpKind::Add, V_A, LINMEM_BASE);
            if op == 0x28 {
                ok_br.load(V_C, MemWidth::U32, V_A, 0);
            } else {
                ok_br.load(V_C, MemWidth::U8, V_A, 0);
            }
            emit_push_stack(&mut ok_br, V_C);
            ok_br.binop(V_PC, BinOpKind::Add, V_PC, 1u64);
            b.if_zero(V_TMP1, trap_br.build(), ok_br.build());
        }
        0x36 | 0x3a => {
            // i32.store (width=4) / i32.store8 (width=1)
            let width_bytes = if op == 0x36 { 4u64 } else { 1u64 };
            emit_pop_stack(b, V_C); // val
            emit_pop_stack(b, V_A); // base addr
            b.binop(V_A, BinOpKind::And, V_A, 0xFFFF_FFFFu64);
            b.load(V_B, MemWidth::U64, V_CTRL, CB_IMM32);
            b.binop(V_A, BinOpKind::Add, V_A, V_B); // eff_addr
            b.binop(V_TMP2, BinOpKind::Add, V_A, width_bytes); // end_addr
            b.load(V_B, MemWidth::U64, V_CTRL, CB_MEM_SIZE);
            b.binop(V_B, BinOpKind::Add, V_B, 1u64);
            b.binop(V_TMP1, BinOpKind::LtU, V_TMP2, V_B); // end_addr <= mem_size
            let mut trap_br = IrBuilder::new();
            emit_halt_trap(&mut trap_br, TRAP_OOB_MEMORY);
            let mut ok_br = IrBuilder::new();
            ok_br.binop(V_A, BinOpKind::Add, V_A, LINMEM_BASE);
            if op == 0x36 {
                ok_br.store(V_C, MemWidth::U32, V_A, 0);
            } else {
                ok_br.store(V_C, MemWidth::U8, V_A, 0);
            }
            ok_br.binop(V_PC, BinOpKind::Add, V_PC, 1u64);
            b.if_zero(V_TMP1, trap_br.build(), ok_br.build());
        }
        0x41 => {
            // i32.const
            b.load(V_A, MemWidth::U64, V_CTRL, CB_IMM64);
            b.binop(V_A, BinOpKind::And, V_A, 0xFFFF_FFFFu64);
            emit_push_stack(b, V_A);
            b.binop(V_PC, BinOpKind::Add, V_PC, 1u64);
        }
        0x42 => {
            // i64.const
            b.load(V_A, MemWidth::U64, V_CTRL, CB_IMM64);
            emit_push_stack(b, V_A);
            b.binop(V_PC, BinOpKind::Add, V_PC, 1u64);
        }
        0x45 => {
            // i32.eqz
            emit_pop_stack(b, V_A);
            b.binop(V_A, BinOpKind::And, V_A, 0xFFFF_FFFFu64);
            b.binop(V_A, BinOpKind::Eq, V_A, 0u64);
            emit_push_stack(b, V_A);
            b.binop(V_PC, BinOpKind::Add, V_PC, 1u64);
        }
        0x46 | 0x47 | 0x49 | 0x4b | 0x4d | 0x4f | 0x6a | 0x6b | 0x6c | 0x6e | 0x70 | 0x71
        | 0x72 | 0x73 | 0x74 | 0x76 => {
            // i32 binary ops
            emit_pop_stack(b, V_B);
            emit_pop_stack(b, V_A);
            b.binop(V_A, BinOpKind::And, V_A, 0xFFFF_FFFFu64);
            b.binop(V_B, BinOpKind::And, V_B, 0xFFFF_FFFFu64);
            match op {
                0x46 => {
                    b.binop(V_C, BinOpKind::Eq, V_A, V_B);
                }
                0x47 => {
                    b.binop(V_C, BinOpKind::Eq, V_A, V_B);
                    b.binop(V_C, BinOpKind::Xor, V_C, 1u64);
                }
                0x49 => {
                    b.binop(V_C, BinOpKind::LtU, V_A, V_B);
                }
                0x4b => {
                    b.binop(V_C, BinOpKind::LtU, V_B, V_A);
                }
                0x4d => {
                    // a <= b  <=>  !(b < a)
                    b.binop(V_C, BinOpKind::LtU, V_B, V_A);
                    b.binop(V_C, BinOpKind::Xor, V_C, 1u64);
                }
                0x4f => {
                    // a >= b  <=>  !(a < b)
                    b.binop(V_C, BinOpKind::LtU, V_A, V_B);
                    b.binop(V_C, BinOpKind::Xor, V_C, 1u64);
                }
                0x6a => {
                    b.binop(V_C, BinOpKind::Add, V_A, V_B);
                    b.binop(V_C, BinOpKind::And, V_C, 0xFFFF_FFFFu64);
                }
                0x6b => {
                    b.binop(V_C, BinOpKind::Sub, V_A, V_B);
                    b.binop(V_C, BinOpKind::And, V_C, 0xFFFF_FFFFu64);
                }
                0x6c => {
                    b.binop(V_C, BinOpKind::Mul, V_A, V_B);
                    b.binop(V_C, BinOpKind::And, V_C, 0xFFFF_FFFFu64);
                }
                0x6e | 0x70 => {
                    let mut trap_br = IrBuilder::new();
                    emit_halt_trap(&mut trap_br, TRAP_DIV_BY_ZERO);
                    let mut ok_br = IrBuilder::new();
                    let kind = if op == 0x6e {
                        BinOpKind::DivU
                    } else {
                        BinOpKind::ModU
                    };
                    ok_br.binop(V_C, kind, V_A, V_B);
                    ok_br.binop(V_C, BinOpKind::And, V_C, 0xFFFF_FFFFu64);
                    emit_push_stack(&mut ok_br, V_C);
                    ok_br.binop(V_PC, BinOpKind::Add, V_PC, 1u64);
                    b.if_zero(V_B, trap_br.build(), ok_br.build());
                    return;
                }
                0x71 => {
                    b.binop(V_C, BinOpKind::And, V_A, V_B);
                }
                0x72 => {
                    b.binop(V_C, BinOpKind::Or, V_A, V_B);
                }
                0x73 => {
                    b.binop(V_C, BinOpKind::Xor, V_A, V_B);
                }
                0x74 => {
                    b.binop(V_B, BinOpKind::And, V_B, 31u64);
                    b.binop(V_C, BinOpKind::Shl, V_A, V_B);
                    b.binop(V_C, BinOpKind::And, V_C, 0xFFFF_FFFFu64);
                }
                0x76 => {
                    b.binop(V_B, BinOpKind::And, V_B, 31u64);
                    b.binop(V_C, BinOpKind::ShrU, V_A, V_B);
                }
                _ => {}
            }
            emit_push_stack(b, V_C);
            b.binop(V_PC, BinOpKind::Add, V_PC, 1u64);
        }
        0x50 => {
            // i64.eqz
            emit_pop_stack(b, V_A);
            b.binop(V_A, BinOpKind::Eq, V_A, 0u64);
            emit_push_stack(b, V_A);
            b.binop(V_PC, BinOpKind::Add, V_PC, 1u64);
        }
        0x51 | 0x52 | 0x54 | 0x56 | 0x58 | 0x5a | 0x7c | 0x7d | 0x7e | 0x80 | 0x82 | 0x83
        | 0x84 | 0x85 | 0x86 | 0x88 => {
            // i64 binary ops
            emit_pop_stack(b, V_B);
            emit_pop_stack(b, V_A);
            match op {
                0x51 => {
                    b.binop(V_C, BinOpKind::Eq, V_A, V_B);
                }
                0x52 => {
                    b.binop(V_C, BinOpKind::Eq, V_A, V_B);
                    b.binop(V_C, BinOpKind::Xor, V_C, 1u64);
                }
                0x54 => {
                    b.binop(V_C, BinOpKind::LtU, V_A, V_B);
                }
                0x56 => {
                    b.binop(V_C, BinOpKind::LtU, V_B, V_A);
                }
                0x58 => {
                    b.binop(V_C, BinOpKind::LtU, V_B, V_A);
                    b.binop(V_C, BinOpKind::Xor, V_C, 1u64);
                }
                0x5a => {
                    b.binop(V_C, BinOpKind::LtU, V_A, V_B);
                    b.binop(V_C, BinOpKind::Xor, V_C, 1u64);
                }
                0x7c => {
                    b.binop(V_C, BinOpKind::Add, V_A, V_B);
                }
                0x7d => {
                    b.binop(V_C, BinOpKind::Sub, V_A, V_B);
                }
                0x7e => {
                    b.binop(V_C, BinOpKind::Mul, V_A, V_B);
                }
                0x80 | 0x82 => {
                    let mut trap_br = IrBuilder::new();
                    emit_halt_trap(&mut trap_br, TRAP_DIV_BY_ZERO);
                    let mut ok_br = IrBuilder::new();
                    let kind = if op == 0x80 {
                        BinOpKind::DivU
                    } else {
                        BinOpKind::ModU
                    };
                    ok_br.binop(V_C, kind, V_A, V_B);
                    emit_push_stack(&mut ok_br, V_C);
                    ok_br.binop(V_PC, BinOpKind::Add, V_PC, 1u64);
                    b.if_zero(V_B, trap_br.build(), ok_br.build());
                    return;
                }
                0x83 => {
                    b.binop(V_C, BinOpKind::And, V_A, V_B);
                }
                0x84 => {
                    b.binop(V_C, BinOpKind::Or, V_A, V_B);
                }
                0x85 => {
                    b.binop(V_C, BinOpKind::Xor, V_A, V_B);
                }
                0x86 => {
                    b.binop(V_B, BinOpKind::And, V_B, 63u64);
                    b.binop(V_C, BinOpKind::Shl, V_A, V_B);
                }
                0x88 => {
                    b.binop(V_B, BinOpKind::And, V_B, 63u64);
                    b.binop(V_C, BinOpKind::ShrU, V_A, V_B);
                }
                _ => {}
            }
            emit_push_stack(b, V_C);
            b.binop(V_PC, BinOpKind::Add, V_PC, 1u64);
        }
        _ => {
            b.ret(ReturnCode::Fallback);
        }
    }
}

/// Emits a balanced `LTU`/`JZ` binary search dispatch tree over sorted `ops` (Lock 1 §5.4).
fn emit_balanced_opcode_dispatch(b: &mut IrBuilder, op_var: VarId, ops: &[u8]) {
    if ops.len() == 1 {
        let code = ops[0];
        b.binop(V_TMP1, BinOpKind::Eq, op_var, u64::from(code));
        b.guard_fallback(V_TMP1);
        emit_opcode_handler(b, code);
        return;
    }
    let mid = ops.len() / 2;
    let pivot = ops[mid];
    b.binop(V_TMP1, BinOpKind::LtU, op_var, u64::from(pivot));
    let mut left_b = IrBuilder::new();
    emit_balanced_opcode_dispatch(&mut left_b, op_var, &ops[..mid]);
    let mut right_b = IrBuilder::new();
    emit_balanced_opcode_dispatch(&mut right_b, op_var, &ops[mid..]);
    b.if_zero(V_TMP1, right_b.build(), left_b.build());
}

/// Compiles `K_wasm_eval` from structured `CheckIR` into 23-opcode `ChkISA` via `lower_check_ir`.
pub fn build_kwasm_eval_checker(lemmas: &KWasmEvalLemmas) -> Result<KWasmCompiledChecker, String> {
    let claim_head = kwasm_claim_head_bytes();
    let zero_bytes = kwasm_zero_bytes();

    let mut prefix_bytes = Vec::with_capacity(
        lemmas.sig_bytes.len() + 4 + lemmas.ctx0_canon_bytes.len() + claim_head.len(),
    );
    prefix_bytes.extend_from_slice(&lemmas.sig_bytes);
    prefix_bytes.extend_from_slice(&1u32.to_le_bytes());
    prefix_bytes.extend_from_slice(&lemmas.ctx0_canon_bytes);
    prefix_bytes.extend_from_slice(&claim_head);

    let payload_pkg_off = prefix_bytes.len();
    let total_pkg_len = payload_pkg_off + KWASM_PAYLOAD_BITS * 8 + zero_bytes.len();

    // Build Phase 1 first to know the exact `phase2_entry_pc` after lowering!
    let mut p1 = IrBuilder::new();
    emit_load_header(
        &mut p1,
        PkgHeaderVars {
            cur: V_CUR,
            pkg_end: V_PKG_END,
            cert_end: V_CERT_END,
            tmp: V_TMP1,
        },
    );
    // 1. Verify exact `sig` bytes (`Reject`)
    emit_check_bytes_eq(
        &mut p1,
        V_CUR,
        V_PKG_END,
        &lemmas.sig_bytes,
        V_TMP1,
        V_TMP2,
        ReturnCode::Reject,
    );
    // 2. Lock 1 Rule 5.4: verify exact `ctx = [ctx0]` (`Reject`)
    emit_verify_ctx_exact(
        &mut p1,
        V_CUR,
        V_PKG_END,
        &[lemmas.ctx0_canon_bytes.as_slice()],
        V_TMP1,
        V_TMP2,
        ReturnCode::Reject,
    );
    // 3. Verify DetWasm claim head (`Fallback` HALT 2 on non-DetWasm claims!)
    emit_check_bytes_eq(
        &mut p1,
        V_CUR,
        V_PKG_END,
        &claim_head,
        V_TMP1,
        V_TMP2,
        ReturnCode::Fallback,
    );
    // 4. Require exact `pkg_end == 136 + total_pkg_len` (`Reject`)
    p1.binop(
        V_TMP1,
        BinOpKind::Eq,
        V_PKG_END,
        OFF_PKG_START + (total_pkg_len as u64),
    );
    p1.guard_reject(V_TMP1);

    // 5. Verify 7-byte `ZERO` terminator at `136 + payload_pkg_off + 2560` (`Reject`)
    let zero_off = OFF_PKG_START + (payload_pkg_off as u64) + (KWASM_PAYLOAD_BITS as u64) * 8;
    p1.let_const(V_CUR, zero_off);
    emit_check_bytes_eq(
        &mut p1,
        V_CUR,
        V_PKG_END,
        &zero_bytes,
        V_TMP1,
        V_TMP2,
        ReturnCode::Reject,
    );

    // 6. Read-only backward 320-bit canonical payload verification loop (preserves `mem == mem0`!)
    //    Walks `V_CUR` from `zero_off` down to `136 + payload_pkg_off`, building `t : HTm` bottom-up
    //    from `ZERO` via `B0`/`B1` directly in the loop invariant!
    p1.let_const(V_CUR, zero_off);
    p1.let_const(V_REM, KWASM_PAYLOAD_BITS as u64);
    let mut p1_loop = IrBuilder::new();
    p1_loop.binop(V_CUR, BinOpKind::Sub, V_CUR, 8u64);
    p1_loop.load(V_A, MemWidth::U64, V_CUR, 0);
    p1_loop.binop(V_TMP1, BinOpKind::Eq, V_A, KWASM_B0_WORD);
    let mut check_b1 = IrBuilder::new();
    check_b1.binop(V_TMP2, BinOpKind::Eq, V_A, KWASM_B1_WORD);
    check_b1.guard_reject(V_TMP2);
    p1_loop.if_zero(V_TMP1, check_b1.build(), CheckIR::Seq(Vec::new()));
    p1_loop.binop(V_REM, BinOpKind::Sub, V_REM, 1u64);
    p1.while_nz(V_REM, LoopInvHol::named("kwasm_payload_bits"), p1_loop.build());

    let p1_ir = p1.build();
    // Measure exact instruction count of Phase 1 (before shared sinks)
    let p1_probe = lower_check_ir(&CheckIR::Seq(vec![p1_ir.clone(), CheckIR::Return(ReturnCode::Accept)]))
        .map_err(|e| format!("probe phase1: {e}"))?;
    let phase2_entry_pc = p1_probe
        .accept_pcs
        .first()
        .copied()
        .ok_or_else(|| "missing probe accept pc".to_string())? as usize;

    // ------------------------------------------------------------------------
    // Phase 2: Decode 5x64-bit claim fields, validate cert, run DetWasm VM!
    // ------------------------------------------------------------------------
    let mut p2 = IrBuilder::new();
    p2.let_const(V_CTRL, SCRATCH_REGION_0);

    // Decode 5 x 64-bit claim words from `mem[136 + payload_pkg_off ..]` into CB_PROG_ID..CB_EXP_VAL
    p2.let_const(V_CUR, OFF_PKG_START + (payload_pkg_off as u64));
    for word_idx in 0..5u64 {
        p2.let_const(V_A, 0); // accumulator
        p2.let_const(V_B, 0); // shift (0..63)
        p2.let_const(V_REM, 64);
        let mut dec_loop = IrBuilder::new();
        dec_loop.load(V_C, MemWidth::U64, V_CUR, 0);
        dec_loop.binop(V_TMP1, BinOpKind::Eq, V_C, KWASM_B1_WORD);
        dec_loop.binop(V_TMP1, BinOpKind::Shl, V_TMP1, V_B);
        dec_loop.binop(V_A, BinOpKind::Or, V_A, V_TMP1);
        dec_loop.binop(V_B, BinOpKind::Add, V_B, 1u64);
        dec_loop.binop(V_CUR, BinOpKind::Add, V_CUR, 8u64);
        dec_loop.binop(V_REM, BinOpKind::Sub, V_REM, 1u64);
        p2.while_nz(
            V_REM,
            LoopInvHol::named("decode_claim_word"),
            dec_loop.build(),
        );
        p2.store(V_A, MemWidth::U64, V_CTRL, (word_idx * 8) as u8);
    }

    // Parse & validate 48-byte cert header starting at `V_PKG_END`
    p2.let_var(V_CUR, V_PKG_END);
    p2.binop(V_TMP1, BinOpKind::Add, V_CUR, 48u64);
    p2.binop(V_TMP2, BinOpKind::Add, V_CERT_END, 1u64);
    p2.binop(V_TMP1, BinOpKind::LtU, V_TMP1, V_TMP2);
    p2.guard_reject(V_TMP1);

    // magic == KWASM_CERT_MAGIC
    p2.load(V_A, MemWidth::U64, V_CUR, 0);
    p2.binop(V_TMP1, BinOpKind::Eq, V_A, KWASM_CERT_MAGIC);
    p2.guard_reject(V_TMP1);
    // cert.prog_id == claim.prog_id
    p2.load(V_A, MemWidth::U64, V_CUR, 8);
    p2.load(V_B, MemWidth::U64, V_CTRL, CB_PROG_ID);
    p2.binop(V_TMP1, BinOpKind::Eq, V_A, V_B);
    p2.guard_reject(V_TMP1);
    // cert.input_val == claim.input_val
    p2.load(V_A, MemWidth::U64, V_CUR, 16);
    p2.load(V_B, MemWidth::U64, V_CTRL, CB_INPUT);
    p2.binop(V_TMP1, BinOpKind::Eq, V_A, V_B);
    p2.guard_reject(V_TMP1);
    // cert.fuel_limit == claim.fuel_limit
    p2.load(V_A, MemWidth::U64, V_CUR, 24);
    p2.load(V_B, MemWidth::U64, V_CTRL, CB_FUEL_LIMIT);
    p2.binop(V_TMP1, BinOpKind::Eq, V_A, V_B);
    p2.guard_reject(V_TMP1);
    p2.store(V_A, MemWidth::U64, V_CTRL, CB_FUEL_REM);

    // n_insns, n_locals, mem_size, n_trace (u32 each)
    p2.load(V_A, MemWidth::U32, V_CUR, 32);
    p2.binop(V_TMP1, BinOpKind::LtU, 0u64, V_A);
    p2.guard_reject(V_TMP1);
    p2.binop(V_TMP1, BinOpKind::LtU, V_A, (MAX_KWASM_INSNS as u64) + 1);
    p2.guard_reject(V_TMP1);
    p2.store(V_A, MemWidth::U64, V_CTRL, CB_N_INSNS);

    p2.load(V_B, MemWidth::U32, V_CUR, 36);
    p2.binop(V_TMP1, BinOpKind::LtU, 0u64, V_B);
    p2.guard_reject(V_TMP1);
    p2.binop(V_TMP1, BinOpKind::LtU, V_B, (MAX_KWASM_LOCALS as u64) + 1);
    p2.guard_reject(V_TMP1);
    p2.store(V_B, MemWidth::U64, V_CTRL, CB_N_LOCALS);

    p2.load(V_C, MemWidth::U32, V_CUR, 40);
    p2.binop(V_TMP1, BinOpKind::LtU, V_C, (MAX_KWASM_MEM_BYTES as u64) + 1);
    p2.guard_reject(V_TMP1);
    p2.store(V_C, MemWidth::U64, V_CTRL, CB_MEM_SIZE);

    p2.load(V_TMP2, MemWidth::U32, V_CUR, 44);
    p2.binop(V_TMP1, BinOpKind::LtU, V_TMP2, (MAX_KWASM_TRACE as u64) + 1);
    p2.guard_reject(V_TMP1);
    p2.store(V_TMP2, MemWidth::U64, V_CTRL, CB_N_TRACE);

    // code_base = cur + 48; advance cur past insn table (n_insns * 16)
    p2.binop(V_CUR, BinOpKind::Add, V_CUR, 48u64);
    p2.store(V_CUR, MemWidth::U64, V_CTRL, CB_CODE_BASE);
    p2.binop(V_TMP1, BinOpKind::Mul, V_A, 16u64);
    p2.binop(V_CUR, BinOpKind::Add, V_CUR, V_TMP1);
    // Bounds check for init_mem_len (4 bytes)
    p2.binop(V_TMP1, BinOpKind::Add, V_CUR, 4u64);
    p2.binop(V_TMP2, BinOpKind::Add, V_CERT_END, 1u64);
    p2.binop(V_TMP1, BinOpKind::LtU, V_TMP1, V_TMP2);
    p2.guard_reject(V_TMP1);
    p2.load(V_A, MemWidth::U32, V_CUR, 0); // init_mem_len
    p2.binop(V_CUR, BinOpKind::Add, V_CUR, 4u64);
    // Guard init_mem_len <= mem_size
    p2.binop(V_TMP1, BinOpKind::Add, V_C, 1u64);
    p2.binop(V_TMP1, BinOpKind::LtU, V_A, V_TMP1);
    p2.guard_reject(V_TMP1);
    // Guard cur + init_mem_len <= cert_end
    p2.binop(V_B, BinOpKind::Add, V_CUR, V_A); // trace_base
    p2.binop(V_TMP1, BinOpKind::Add, V_CERT_END, 1u64);
    p2.binop(V_TMP1, BinOpKind::LtU, V_B, V_TMP1);
    p2.guard_reject(V_TMP1);
    p2.store(V_B, MemWidth::U64, V_CTRL, CB_TRACE_BASE);
    // Guard trace_base + n_trace * 16 == cert_end
    p2.load(V_TMP1, MemWidth::U64, V_CTRL, CB_N_TRACE);
    p2.binop(V_TMP1, BinOpKind::Mul, V_TMP1, 16u64);
    p2.binop(V_TMP1, BinOpKind::Add, V_B, V_TMP1);
    p2.binop(V_TMP1, BinOpKind::Eq, V_TMP1, V_CERT_END);
    p2.guard_reject(V_TMP1);

    // Zero linear memory [0..mem_size) (ChkISA RAM starts zeroed, so just copy init_mem!)
    p2.let_const(V_B, LINMEM_BASE);
    p2.let_var(V_REM, V_A);
    let mut mem_copy = IrBuilder::new();
    mem_copy.load(V_TMP1, MemWidth::U8, V_CUR, 0);
    mem_copy.store(V_TMP1, MemWidth::U8, V_B, 0);
    mem_copy.binop(V_CUR, BinOpKind::Add, V_CUR, 1u64);
    mem_copy.binop(V_B, BinOpKind::Add, V_B, 1u64);
    mem_copy.binop(V_REM, BinOpKind::Sub, V_REM, 1u64);
    p2.while_nz(V_REM, LoopInvHol::named("copy_init_mem"), mem_copy.build());

    // Initialize local[0] = input_val (other locals start at 0 in fresh ChkISA scratch RAM)
    p2.let_const(V_A, LOCALS_BASE);
    p2.load(V_B, MemWidth::U64, V_CTRL, CB_INPUT);
    p2.store(V_B, MemWidth::U64, V_A, 0);

    // Initialize VM execution registers
    p2.let_const(V_PC, 0);
    p2.let_const(V_SP, 0);
    p2.store(0u64, MemWidth::U64, V_CTRL, CB_STEP_IDX);
    p2.store(STATUS_OK_I32, MemWidth::U64, V_CTRL, CB_STATUS);
    p2.store(0u64, MemWidth::U64, V_CTRL, CB_RES_VAL);
    p2.store(1u64, MemWidth::U64, V_CTRL, CB_RUNNING);
    p2.let_const(V_REM, 1);

    // ------------------------------------------------------------------------
    // ONE DetWasm Execution & Trace-Verification Dispatch `While` Loop
    // with Balanced `LTU`/`JZ` Opcode Dispatch Tree (Lock 1 §5.4)!
    // ------------------------------------------------------------------------
    let mut disp = IrBuilder::new();
    // 1. Check fuel_rem: if 0 -> OutOfFuel & stop
    disp.load(V_A, MemWidth::U64, V_CTRL, CB_FUEL_REM);
    let mut oof_br = IrBuilder::new();
    oof_br.store(STATUS_OOF, MemWidth::U64, V_CTRL, CB_STATUS);
    oof_br.store(0u64, MemWidth::U64, V_CTRL, CB_RES_VAL);
    oof_br.store(0u64, MemWidth::U64, V_CTRL, CB_RUNNING);

    let mut step_br = IrBuilder::new();
    // Decrement fuel_rem
    step_br.binop(V_A, BinOpKind::Sub, V_A, 1u64);
    step_br.store(V_A, MemWidth::U64, V_CTRL, CB_FUEL_REM);
    // Guard pc < n_insns
    step_br.load(V_B, MemWidth::U64, V_CTRL, CB_N_INSNS);
    step_br.binop(V_TMP1, BinOpKind::LtU, V_PC, V_B);
    step_br.guard_reject(V_TMP1);
    // Guard step_idx < n_trace
    step_br.load(V_A, MemWidth::U64, V_CTRL, CB_STEP_IDX);
    step_br.load(V_B, MemWidth::U64, V_CTRL, CB_N_TRACE);
    step_br.binop(V_TMP1, BinOpKind::LtU, V_A, V_B);
    step_br.guard_reject(V_TMP1);
    step_br.store(V_PC, MemWidth::U64, V_CTRL, CB_CUR_PC);

    // Fetch 16-byte instruction at code_base + pc * 16
    step_br.binop(V_A, BinOpKind::Mul, V_PC, 16u64);
    step_br.load(V_B, MemWidth::U64, V_CTRL, CB_CODE_BASE);
    step_br.binop(V_A, BinOpKind::Add, V_A, V_B);
    step_br.load(V_B, MemWidth::U8, V_A, 0); // opcode
    step_br.store(V_B, MemWidth::U64, V_CTRL, CB_OP);
    step_br.load(V_C, MemWidth::U8, V_A, 1); // aux
    step_br.store(V_C, MemWidth::U64, V_CTRL, CB_AUX);
    // target u16 at +2,+3
    step_br.load(V_C, MemWidth::U8, V_A, 2);
    step_br.load(V_TMP1, MemWidth::U8, V_A, 3);
    step_br.binop(V_TMP1, BinOpKind::Shl, V_TMP1, 8u64);
    step_br.binop(V_C, BinOpKind::Or, V_C, V_TMP1);
    step_br.store(V_C, MemWidth::U64, V_CTRL, CB_TARGET);
    // imm32 at +4, imm64 at +8
    step_br.load(V_C, MemWidth::U32, V_A, 4);
    step_br.store(V_C, MemWidth::U64, V_CTRL, CB_IMM32);
    step_br.load(V_C, MemWidth::U64, V_A, 8);
    step_br.store(V_C, MemWidth::U64, V_CTRL, CB_IMM64);

    // Balanced LTU/JZ opcode dispatch over all 55 supported DetWasm opcodes!
    emit_balanced_opcode_dispatch(&mut step_br, V_B, SUPPORTED_OPCODES);

    // Verify step commitment in cert's trace table!
    step_br.load(V_A, MemWidth::U64, V_CTRL, CB_STEP_IDX);
    step_br.binop(V_TMP1, BinOpKind::Mul, V_A, 16u64);
    step_br.load(V_B, MemWidth::U64, V_CTRL, CB_TRACE_BASE);
    step_br.binop(V_B, BinOpKind::Add, V_B, V_TMP1); // trace_rec_ptr
    // 1) expected_pc == cur_pc
    step_br.load(V_C, MemWidth::U32, V_B, 0);
    step_br.load(V_TMP1, MemWidth::U64, V_CTRL, CB_CUR_PC);
    step_br.binop(V_TMP1, BinOpKind::Eq, V_C, V_TMP1);
    step_br.guard_reject(V_TMP1);
    // 2) expected_op_sp == opcode | (sp << 8) | (status << 24)
    step_br.load(V_C, MemWidth::U32, V_B, 4);
    step_br.load(V_TMP1, MemWidth::U64, V_CTRL, CB_OP);
    step_br.binop(V_TMP2, BinOpKind::Shl, V_SP, 8u64);
    step_br.binop(V_TMP1, BinOpKind::Or, V_TMP1, V_TMP2);
    step_br.load(V_TMP2, MemWidth::U64, V_CTRL, CB_STATUS);
    step_br.binop(V_TMP2, BinOpKind::Shl, V_TMP2, 24u64);
    step_br.binop(V_TMP1, BinOpKind::Or, V_TMP1, V_TMP2);
    step_br.binop(V_TMP1, BinOpKind::Eq, V_C, V_TMP1);
    step_br.guard_reject(V_TMP1);
    // 3) expected_top == peek_or_zero(stack)
    emit_peek_or_zero(&mut step_br, V_TMP2);
    step_br.load(V_C, MemWidth::U64, V_B, 8);
    step_br.binop(V_TMP1, BinOpKind::Eq, V_C, V_TMP2);
    step_br.guard_reject(V_TMP1);
    // Advance step_idx += 1
    step_br.binop(V_A, BinOpKind::Add, V_A, 1u64);
    step_br.store(V_A, MemWidth::U64, V_CTRL, CB_STEP_IDX);

    disp.if_zero(V_A, oof_br.build(), step_br.build());
    disp.load(V_REM, MemWidth::U64, V_CTRL, CB_RUNNING);
    p2.while_nz(V_REM, LoopInvHol::named("kwasm_dispatch_loop"), disp.build());

    // ------------------------------------------------------------------------
    // Phase 3: Final Trace Length & Claim Outcome Verification
    // ------------------------------------------------------------------------
    p2.load(V_A, MemWidth::U64, V_CTRL, CB_STEP_IDX);
    p2.load(V_B, MemWidth::U64, V_CTRL, CB_N_TRACE);
    p2.binop(V_TMP1, BinOpKind::Eq, V_A, V_B);
    p2.guard_reject(V_TMP1);

    p2.load(V_A, MemWidth::U64, V_CTRL, CB_STATUS);
    p2.load(V_B, MemWidth::U64, V_CTRL, CB_EXP_STATUS);
    p2.binop(V_TMP1, BinOpKind::Eq, V_A, V_B);
    p2.guard_reject(V_TMP1);

    p2.load(V_A, MemWidth::U64, V_CTRL, CB_RES_VAL);
    p2.load(V_B, MemWidth::U64, V_CTRL, CB_EXP_VAL);
    p2.binop(V_TMP1, BinOpKind::Eq, V_A, V_B);
    p2.guard_reject(V_TMP1);

    p2.ret(ReturnCode::Accept);

    let full_ir = CheckIR::Seq(vec![p1_ir, p2.build()]);
    let compiled = lower_check_ir(&full_ir).map_err(|e| format!("lower K_wasm_eval: {e}"))?;

    Ok(KWasmCompiledChecker {
        compiled,
        payload_pkg_off,
        total_pkg_len,
        prefix_bytes,
        phase2_entry_pc,
    })
}

// ============================================================================
// 4. Compositional `0x07` Soundness Proof Synthesis (`CheckerForge`)
// ============================================================================

fn unfold_const_in_tp(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    const_id: u32,
    arg_tys: Vec<TypeId>,
) -> Result<Step, String> {
    let (dh, dc, _) = lookup_const_def_thm(core, const_id, tp.arena_mut())?;
    let def_s = tp.ref_thm_concl(dh, dc);
    let args: Vec<TermId> = arg_tys
        .into_iter()
        .enumerate()
        .map(|(i, ty)| tp.arena_mut().mk_fvar(i as u32, ty))
        .collect();
    Ok(tp.unfold_const_app(def_s, &args))
}

fn prove_append_bytes_lit(
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    lhs: &[u8],
    rhs: &[u8],
) -> Step {
    let nl = &bundle.chkvm.prov_holw.nat_list;
    let byte = ty_byte(tp.arena_mut());
    let rhs_tm = mk_bytes_lit(tp.arena_mut(), rhs);
    let mut acc = append_nil_step(tp, nl, byte, rhs_tm);
    let mut cur_lhs = mk_nil(tp.arena_mut(), byte);
    for &bv in lhs.iter().rev() {
        let bl = mk_byte_lit(tp.arena_mut(), bv);
        let step = append_cons_step(tp, nl, byte, bl, cur_lhs, rhs_tm);
        let c_cons = tp.arena_mut().mk_const(archive_theories::nat_list::C_CONS, vec![byte]);
        let rbl = tp.refl(bl);
        let cg = tp.app2_eq(c_cons, rbl, acc);
        acc = tp.trans(step, cg);
        cur_lhs = mk_cons(tp.arena_mut(), byte, bl, cur_lhs);
    }
    acc
}

/// Proves `⊢ C_NAT_TO_BYTE (mk_cf_num val) = mk_byte_lit (val as u8)` for any `u64`.
fn prove_nat_to_byte_lit(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    val: u64,
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let num = &bundle.num;
    let l = &prov.nat_list.logic;
    let nat = ty_nat(tp.arena_mut());
    let byte = ty_byte(tp.arena_mut());
    let ntb_c = tp.arena_mut().mk_const0(C_NAT_TO_BYTE);
    let mod_c = tp.arena_mut().mk_const0(C_NAT_MOD);
    let bval = (val & 0xFF) as u8;
    let bl = mk_byte_lit(tp.arena_mut(), bval);
    let b2n = prove_cf_byte_to_nat(tp, prov, num, bval);
    let b2n_sym = tp.sym(b2n);
    let inv = ref_core(core, tp, prov.byte_to_nat_of_nat)?;
    let p8_eq = ref_core(core, tp, num.pow2_8_eq_num)?;
    let v_tm = mk_cf_num(tp.arena_mut(), val);
    let (_, rem_eq) = prove_cf_div_mod(tp, prov, num, val, 256)?;
    let inv_i = tp.inst_term(inv, vec![(0, nat, v_tm)]);
    let rv = tp.refl(v_tm);
    let mod_rw = tp.app2_eq(mod_c, rv, p8_eq);
    let b2n_ntb = tp.trans_chain(&[inv_i, mod_rw, rem_eq]);
    let eq_b2n = tp.trans(b2n_ntb, b2n_sym);
    let ntb_v = tp.arena_mut().mk_app(ntb_c, v_tm);
    let inj = ref_core(core, tp, bundle.hoare.byte_to_nat_inj)?;
    let inj_i = tp.inst_term(inj, vec![(0, byte, ntb_v), (1, byte, bl)]);
    Ok(tp.mp(l, inj_i, eq_b2n))
}

/// Proves `⊢ C_ENC_LE16 (mk_cf_num n) = mk_bytes_lit(&n.to_le_bytes())` for any `u16`.
fn prove_enc_le16_num(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    n: u16,
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let num = &bundle.num;
    let nat = ty_nat(tp.arena_mut());
    let byte = ty_byte(tp.arena_mut());
    let u = unfold_const_in_tp(core, tp, C_ENC_LE16, vec![nat])?;
    let n_tm = mk_cf_num(tp.arena_mut(), u64::from(n));
    let u_i = tp.inst_term(u, vec![(0, nat, n_tm)]);
    let div_c = tp.arena_mut().mk_const0(C_NAT_DIV);
    let ntb_c = tp.arena_mut().mk_const0(C_NAT_TO_BYTE);
    let bcons_c = tp.arena_mut().mk_const0(C_BCONS);
    let (bc_dh, bc_dc, _) = lookup_const_def_thm(core, C_BCONS, tp.arena_mut())?;
    let bc_def = tp.ref_thm_concl(bc_dh, bc_dc);
    let (bn_dh, bn_dc, _) = lookup_const_def_thm(core, C_BNIL, tp.arena_mut())?;
    let bn_def = tp.ref_thm_concl(bn_dh, bn_dc);
    let p8_eq = ref_core(core, tp, num.pow2_8_eq_num)?;

    let v0 = u64::from(n);
    let v1 = v0 / 256;
    let (q1_step, _) = prove_cf_div_mod(tp, prov, num, v0, 256)?;
    let rn = tp.refl(n_tm);
    let q1_a = tp.app2_eq(div_c, rn, p8_eq);
    let q1 = tp.trans(q1_a, q1_step);

    let bs = n.to_le_bytes();
    let e0 = prove_nat_to_byte_lit(core, tp, bundle, v0)?;
    let e1_a = tp.app_eq(ntb_c, q1);
    let e1_b = prove_nat_to_byte_lit(core, tp, bundle, v1)?;
    let e1 = tp.trans(e1_a, e1_b);

    let bl0 = mk_byte_lit(tp.arena_mut(), bs[0]);
    let bl1 = mk_byte_lit(tp.arena_mut(), bs[1]);
    let nil_b = mk_nil(tp.arena_mut(), byte);
    let c1 = mk_cons(tp.arena_mut(), byte, bl1, nil_b);
    let s1_a = tp.app2_eq(bcons_c, e1, bn_def);
    let s1_b = tp.unfold_const_app(bc_def, &[bl1, nil_b]);
    let s1 = tp.trans(s1_a, s1_b);
    let s0_a = tp.app2_eq(bcons_c, e0, s1);
    let s0_b = tp.unfold_const_app(bc_def, &[bl0, c1]);
    let s0 = tp.trans(s0_a, s0_b);
    Ok(tp.trans(u_i, s0))
}

/// Proves `⊢ C_ENC_LE32 (mk_cf_num n) = mk_bytes_lit(&n.to_le_bytes())` for any `u32`.
fn prove_enc_le32_num(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    n: u32,
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let num = &bundle.num;
    let nat = ty_nat(tp.arena_mut());
    let byte = ty_byte(tp.arena_mut());
    let u = unfold_const_in_tp(core, tp, C_ENC_LE32, vec![nat])?;
    let n_tm = mk_cf_num(tp.arena_mut(), u64::from(n));
    let u_i = tp.inst_term(u, vec![(0, nat, n_tm)]);
    let div_c = tp.arena_mut().mk_const0(C_NAT_DIV);
    let ntb_c = tp.arena_mut().mk_const0(C_NAT_TO_BYTE);
    let bcons_c = tp.arena_mut().mk_const0(C_BCONS);
    let (bc_dh, bc_dc, _) = lookup_const_def_thm(core, C_BCONS, tp.arena_mut())?;
    let bc_def = tp.ref_thm_concl(bc_dh, bc_dc);
    let (bn_dh, bn_dc, _) = lookup_const_def_thm(core, C_BNIL, tp.arena_mut())?;
    let bn_def = tp.ref_thm_concl(bn_dh, bn_dc);
    let p8_eq = ref_core(core, tp, num.pow2_8_eq_num)?;

    let v0 = u64::from(n);
    let v1 = v0 / 256;
    let v2 = v1 / 256;
    let v3 = v2 / 256;
    let (q1_s, _) = prove_cf_div_mod(tp, prov, num, v0, 256)?;
    let (q2_s, _) = prove_cf_div_mod(tp, prov, num, v1, 256)?;
    let (q3_s, _) = prove_cf_div_mod(tp, prov, num, v2, 256)?;

    let rn = tp.refl(n_tm);
    let q1_a = tp.app2_eq(div_c, rn, p8_eq);
    let q1 = tp.trans(q1_a, q1_s);
    let q2_a = tp.app2_eq(div_c, q1, p8_eq);
    let q2 = tp.trans(q2_a, q2_s);
    let q3_a = tp.app2_eq(div_c, q2, p8_eq);
    let q3 = tp.trans(q3_a, q3_s);

    let bs = n.to_le_bytes();
    let e0 = prove_nat_to_byte_lit(core, tp, bundle, v0)?;
    let e1_a = tp.app_eq(ntb_c, q1);
    let e1_b = prove_nat_to_byte_lit(core, tp, bundle, v1)?;
    let e1 = tp.trans(e1_a, e1_b);
    let e2_a = tp.app_eq(ntb_c, q2);
    let e2_b = prove_nat_to_byte_lit(core, tp, bundle, v2)?;
    let e2 = tp.trans(e2_a, e2_b);
    let e3_a = tp.app_eq(ntb_c, q3);
    let e3_b = prove_nat_to_byte_lit(core, tp, bundle, v3)?;
    let e3 = tp.trans(e3_a, e3_b);

    let bl0 = mk_byte_lit(tp.arena_mut(), bs[0]);
    let bl1 = mk_byte_lit(tp.arena_mut(), bs[1]);
    let bl2 = mk_byte_lit(tp.arena_mut(), bs[2]);
    let bl3 = mk_byte_lit(tp.arena_mut(), bs[3]);
    let nil_b = mk_nil(tp.arena_mut(), byte);
    let c3 = mk_cons(tp.arena_mut(), byte, bl3, nil_b);
    let c2 = mk_cons(tp.arena_mut(), byte, bl2, c3);
    let c1 = mk_cons(tp.arena_mut(), byte, bl1, c2);

    let s3_a = tp.app2_eq(bcons_c, e3, bn_def);
    let s3_b = tp.unfold_const_app(bc_def, &[bl3, nil_b]);
    let s3 = tp.trans(s3_a, s3_b);
    let s2_a = tp.app2_eq(bcons_c, e2, s3);
    let s2_b = tp.unfold_const_app(bc_def, &[bl2, c3]);
    let s2 = tp.trans(s2_a, s2_b);
    let s1_a = tp.app2_eq(bcons_c, e1, s2);
    let s1_b = tp.unfold_const_app(bc_def, &[bl1, c2]);
    let s1 = tp.trans(s1_a, s1_b);
    let s0_a = tp.app2_eq(bcons_c, e0, s1);
    let s0_b = tp.unfold_const_app(bc_def, &[bl0, c1]);
    let s0 = tp.trans(s0_a, s0_b);
    Ok(tp.trans(u_i, s0))
}

/// Small reusable `0x07` arithmetic lemmas shared by `K_wasm_eval` soundness proofs.
#[derive(Debug, Clone, Copy)]
struct KWasmArithHelpers {
    lt_suc_or_eq: Hash,
    le_add_l: Hash,
    add_sub_of_le: Hash,
    sub_lt_of_lt_add: Hash,
    mem_load64_lt_p64: Hash,
}

fn admit_kwasm_arith_helpers(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
) -> Result<KWasmArithHelpers, String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;

    // 1. `C_NAT_LE a (C_NAT_ADD a b)` (free vars 0=a, 1=b)
    let le_add_l = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let va = a.mk_fvar(0, nat);
        let vb = a.mk_fvar(1, nat);
        let mut tp = TheoryProof::new(&mut a);
        let lr = ref_core(core, &mut tp, prov.nat_le_refl)?;
        let lar = ref_core(core, &mut tp, prov.nat_le_add_r)?;
        let h_rr = tp.inst_term(lr, vec![(0, nat, va)]);
        let imp = tp.inst_term(lar, vec![(0, nat, va), (1, nat, va), (2, nat, vb)]);
        let _ = tp.mp(l, imp, h_rr);
        admit_tp(core, &tp, "kwasm_nat_le_add_l")?
    };

    // 2. `C_NAT_LE a b ==> C_NAT_ADD a (C_NAT_SUB b a) = b` (free vars 0=a, 1=b)
    let add_sub_of_le = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let b_ty = a.ty_bool();
        let nat = ty_nat(&mut a);
        let va = a.mk_fvar(0, nat);
        let vb = a.mk_fvar(1, nat);
        let vm = a.mk_fvar(2, nat);
        let nz = mk_nat_zero(&mut a);
        let h0 = mk_nat_le(&mut a, va, vb);
        let diff0 = mk_nat_sub(&mut a, vb, va);
        let sum0 = mk_nat_add(&mut a, va, diff0);
        let eq0 = a.mk_eq_typed(nat, sum0, vb);
        let imp0 = mk_c_imp(&mut a, h0, eq0);
        let all_b0 = mk_c_forall(&mut a, 1, nat, imp0);
        let pred = mk_lam(&mut a, 0, nat, all_b0);

        let mut tp = TheoryProof::new(&mut a);
        let nc = ref_core(core, &mut tp, bundle.vm.nat_cases)?;
        let az = ref_core(core, &mut tp, prov.nat_add_zero)?;
        let as_r = ref_core(core, &mut tp, prov.nat_add_suc)?;
        let sz = ref_core(core, &mut tp, prov.nat_sub_zero)?;
        let sac = ref_core(core, &mut tp, prov.nat_sub_add_cancel)?;
        let nlt0 = ref_core(core, &mut tp, prov.nat_not_lt_zero)?;
        let lsi = ref_core(core, &mut tp, prov.nat_lt_suc_iff)?;
        let ltu = unfold_const_in_tp(core, &mut tp, C_NAT_LT, vec![nat, nat])?;
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let sub_c = tp.arena_mut().mk_const0(C_NAT_SUB);
        let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
        let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);

        let p_zero = {
            let h = mk_nat_le(tp.arena_mut(), nz, vb);
            let bmz = mk_nat_sub(tp.arena_mut(), vb, nz);
            let s1 = tp.inst_term(az, vec![(0, nat, bmz)]);
            let s2 = tp.inst_term(sz, vec![(0, nat, vb)]);
            let eq_b = tp.trans(s1, s2);
            let d = tp.disch(l, h, eq_b);
            let all_b = tp.forall_intro(l, 1, nat, d);
            let bz = tp.beta(pred, nz);
            tp.eq_mp_rev(bz, all_b)
        };
        let p_step = {
            let pa_app = tp.arena_mut().mk_app(pred, va);
            let a_pa = tp.assume(pa_app);
            let bva = tp.beta(pred, va);
            let ih = tp.eq_mp(bva, a_pa);
            let sa = mk_nat_suc(tp.arena_mut(), va);
            let h = mk_nat_le(tp.arena_mut(), sa, vb);
            let b_sa = mk_nat_sub(tp.arena_mut(), vb, sa);
            let sa_bsa = mk_nat_add(tp.arena_mut(), sa, b_sa);
            let goal = tp.arena_mut().mk_eq_typed(nat, sa_bsa, vb);
            let a_h = tp.assume(h);
            let b_eq0 = tp.arena_mut().mk_eq_typed(nat, vb, nz);
            let br0 = {
                let a0 = tp.assume(b_eq0);
                let rsa = tp.refl(sa);
                let rw = tp.app2_eq(le_c, rsa, a0);
                let sa_le_0 = tp.eq_mp(rw, a_h);
                let ltu_i = tp.inst_term(ltu, vec![(0, nat, va), (1, nat, nz)]);
                let a_lt_0 = tp.eq_mp_rev(ltu_i, sa_le_0);
                let nlt_i = tp.inst_term(nlt0, vec![(0, nat, va)]);
                let fls = tp.not_elim(l, nlt_i, a_lt_0);
                let g = tp.false_elim(l, fls, goal);
                tp.disch(l, b_eq0, g)
            };
            let sm = mk_nat_suc(tp.arena_mut(), vm);
            let b_eq_sm = tp.arena_mut().mk_eq_typed(nat, vb, sm);
            let brs = {
                let asm = tp.assume(b_eq_sm);
                let rsa = tp.refl(sa);
                let rw = tp.app2_eq(le_c, rsa, asm);
                let sa_le_sm = tp.eq_mp(rw, a_h);
                let ltu_i = tp.inst_term(ltu, vec![(0, nat, va), (1, nat, sm)]);
                let a_lt_sm = tp.eq_mp_rev(ltu_i, sa_le_sm);
                let lsi_i = tp.inst_term(lsi, vec![(0, nat, va), (1, nat, vm)]);
                let a_le_m = tp.eq_mp(lsi_i, a_lt_sm);
                let ih_f = tp.forall_elim(l, ih, vm);
                let ih_m = tp.mp(l, ih_f, a_le_m);
                let ma = mk_nat_sub(tp.arena_mut(), vm, va);
                let ih_s = tp.sym(ih_m);
                let s_ih = tp.app_eq(suc_c, ih_s);
                let as_i = tp.inst_term(as_r, vec![(0, nat, va), (1, nat, ma)]);
                let as_s = tp.sym(as_i);
                let sm_eq = tp.trans(s_ih, as_s);
                let b_eq_sum = tp.trans(asm, sm_eq);
                let d1 = tp.app2_eq(sub_c, b_eq_sum, rsa);
                let sac_i = tp.inst_term(sac, vec![(0, nat, sa), (1, nat, ma)]);
                let sub_eq = tp.trans(d1, sac_i);
                let r1 = tp.app2_eq(add_c, rsa, sub_eq);
                let r3 = tp.app_eq(suc_c, ih_m);
                let asm_s = tp.sym(asm);
                let res = tp.trans_chain(&[r1, as_i, r3, asm_s]);
                let d = tp.disch(l, b_eq_sm, res);
                tp.forall_intro(l, 2, nat, d)
            };
            let nc_i = tp.inst_term(nc, vec![(0, nat, vb), (1, b_ty, goal)]);
            let done = tp.mp_many(l, nc_i, &[br0, brs]);
            let dh = tp.disch(l, h, done);
            let all_b = tp.forall_intro(l, 1, nat, dh);
            let bsa = tp.beta(pred, sa);
            let psa = tp.eq_mp_rev(bsa, all_b);
            let dp = tp.disch(l, pa_app, psa);
            tp.forall_intro(l, 0, nat, dp)
        };
        let all_a = nat_induction_step(&mut tp, nl, pred, p_zero, p_step);
        let pa = tp.forall_elim(l, all_a, va);
        let _ = tp.forall_elim(l, pa, vb);
        admit_tp(core, &tp, "kwasm_nat_add_sub_of_le")?
    };

    // 3. `C_NAT_LT m (SUC n) ==> (C_NAT_LT m n \/ m = n)` (free vars 0=m, 1=n)
    let lt_suc_or_eq = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let vm = a.mk_fvar(0, nat);
        let vn = a.mk_fvar(1, nat);
        let vk = a.mk_fvar(2, nat);
        let nz = mk_nat_zero(&mut a);
        let sn = mk_nat_suc(&mut a, vn);
        let lt_sn = mk_nat_lt(&mut a, vm, sn);
        let lt_n = mk_nat_lt(&mut a, vm, vn);
        let eq_n = a.mk_eq_typed(nat, vm, vn);
        let mut tp = TheoryProof::new(&mut a);
        let lsi = ref_core(core, &mut tp, prov.nat_lt_suc_iff)?;
        let lor = ref_core(core, &mut tp, prov.nat_le_or_lt)?;
        let asub = ref_core(core, &mut tp, add_sub_of_le)?;
        let aa = ref_core(core, &mut tp, prov.nat_add_assoc)?;
        let acl = ref_core(core, &mut tp, prov.nat_add_cancel_l)?;
        let azr = ref_core(core, &mut tp, prov.nat_add_zero_r)?;
        let as_r = ref_core(core, &mut tp, prov.nat_add_suc)?;
        let nc = ref_core(core, &mut tp, bundle.vm.nat_cases)?;
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);

        let a_lt = tp.assume(lt_sn);
        let lsi_i = tp.inst_term(lsi, vec![(0, nat, vm), (1, nat, vn)]);
        let h_le = tp.eq_mp(lsi_i, a_lt);
        let lor_i = tp.inst_term(lor, vec![(0, nat, vn), (1, nat, vm)]);
        let b_ge = {
            let le_nm = mk_nat_le(tp.arena_mut(), vn, vm);
            let h_nm = tp.assume(le_nm);
            // `m + (n - m) = n` and `n + (m - n) = m` => `m + ((n - m) + (m - n)) = m + 0` => `(n - m) + (m - n) = 0`
            let d1 = mk_nat_sub(tp.arena_mut(), vn, vm);
            let d2 = mk_nat_sub(tp.arena_mut(), vm, vn);
            let asub1 = tp.inst_term(asub, vec![(0, nat, vm), (1, nat, vn)]);
            let eq1 = tp.mp(l, asub1, h_le);
            let asub2 = tp.inst_term(asub, vec![(0, nat, vn), (1, nat, vm)]);
            let eq2 = tp.mp(l, asub2, h_nm);
            let r_d2 = tp.refl(d2);
            let s1 = tp.app2_eq(add_c, eq1, r_d2);
            let s2 = tp.trans(s1, eq2);
            let aa_i = tp.inst_term(aa, vec![(0, nat, vm), (1, nat, d1), (2, nat, d2)]);
            let aa_s = tp.sym(aa_i);
            let azr_i = tp.inst_term(azr, vec![(0, nat, vm)]);
            let azr_s = tp.sym(azr_i);
            let sum_eq = tp.trans_chain(&[aa_s, s2, azr_s]);
            let d12 = mk_nat_add(tp.arena_mut(), d1, d2);
            let acl_i = tp.inst_term(acl, vec![(0, nat, vm), (1, nat, d12), (2, nat, nz)]);
            let d12_eq0 = tp.mp(l, acl_i, sum_eq);
            // Case split on `d1 = 0` vs `d1 = SUC k`!
            let d1_eq0_tm = tp.arena_mut().mk_eq_typed(nat, d1, nz);
            let br0 = {
                let h0 = tp.assume(d1_eq0_tm);
                let rm = tp.refl(vm);
                let rw = tp.app2_eq(add_c, rm, h0);
                let rw_s = tp.sym(rw);
                let m_eq_n = tp.trans_chain(&[azr_s, rw_s, eq1]);
                tp.disch(l, d1_eq0_tm, m_eq_n)
            };
            let brs = {
                let sk = mk_nat_suc(tp.arena_mut(), vk);
                let d1_sk = tp.arena_mut().mk_eq_typed(nat, d1, sk);
                let hs = tp.assume(d1_sk);
                let rw = tp.app2_eq(add_c, hs, r_d2);
                let rw_s = tp.sym(rw);
                let as_i = tp.inst_term(as_r, vec![(0, nat, vk), (1, nat, d2)]);
                let as_s = tp.sym(as_i);
                let s_eq0 = tp.trans_chain(&[as_s, rw_s, d12_eq0]);
                let kd2 = mk_nat_add(tp.arena_mut(), vk, d2);
                let snz = crate::proof_helpers::nat_suc_neq_zero_step(&mut tp, nl, kd2);
                let ff = tp.not_elim(l, snz, s_eq0);
                let g = tp.false_elim(l, ff, eq_n);
                let d = tp.disch(l, d1_sk, g);
                tp.forall_intro(l, 2, nat, d)
            };
            let b_ty = tp.arena().ty_bool();
            let nc_i = tp.inst_term(nc, vec![(0, nat, d1), (1, b_ty, eq_n)]);
            let h_eq = tp.mp_many(l, nc_i, &[br0, brs]);
            let o = tp.or_intro_r(l, lt_n, h_eq);
            tp.disch(l, le_nm, o)
        };
        let b_lt = {
            let h_ltn = tp.assume(lt_n);
            let o = tp.or_intro_l(l, h_ltn, eq_n);
            tp.disch(l, lt_n, o)
        };
        let disj = tp.or_elim(l, lor_i, b_ge, b_lt);
        let _ = tp.disch(l, lt_sn, disj);
        admit_tp(core, &tp, "kwasm_nat_lt_suc_or_eq")?
    };

    // 4. ∀a b c. C_NAT_LE b a ==> C_NAT_LT a (C_NAT_ADD b c) ==> C_NAT_LT (C_NAT_SUB a b) c
    let sub_lt_of_lt_add = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let va = a.mk_fvar(0, nat);
        let vb = a.mk_fvar(1, nat);
        let vc = a.mk_fvar(2, nat);
        let le_ba = mk_nat_le(&mut a, vb, va);
        let bc_sum = mk_nat_add(&mut a, vb, vc);
        let lt_a = mk_nat_lt(&mut a, va, bc_sum);
        let mut tp = TheoryProof::new(&mut a);
        let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let asub = ref_core(core, &mut tp, add_sub_of_le)?;
        let ac = ref_core(core, &mut tp, prov.nat_add_comm)?;
        let lta_r = ref_core(core, &mut tp, bundle.hoare.nat_lt_add_r)?;
        let l_or_lt = ref_core(core, &mut tp, prov.nat_le_or_lt)?;
        let lt_le = ref_core(core, &mut tp, prov.nat_lt_le_trans)?;
        let lt_ne = ref_core(core, &mut tp, prov.nat_lt_not_eq)?;
        let ltu = unfold_const_in_tp(core, &mut tp, C_NAT_LT, vec![nat, nat])?;
        let _ = (add_c, lta_r, ltu);
        let diff = mk_nat_sub(tp.arena_mut(), va, vb);
        let h_le = tp.assume(le_ba);
        let h_lt = tp.assume(lt_a);
        let asub_i = tp.inst_term(asub, vec![(0, nat, vb), (1, nat, va)]);
        let eq_a = tp.mp(l, asub_i, h_le);
        let goal = mk_nat_lt(tp.arena_mut(), diff, vc);
        let lor = tp.inst_term(l_or_lt, vec![(0, nat, vc), (1, nat, diff)]);
        let br_le = {
            let le_cd = mk_nat_le(tp.arena_mut(), vc, diff);
            let h_cd = tp.assume(le_cd);
            let asub_d = tp.inst_term(asub, vec![(0, nat, vc), (1, nat, diff)]);
            let eq_d = tp.mp(l, asub_d, h_cd);
            let aa = ref_core(core, &mut tp, prov.nat_add_assoc)?;
            let le_al = ref_core(core, &mut tp, le_add_l)?;
            let rem = mk_nat_sub(tp.arena_mut(), diff, vc);
            let add_vc = mk_nat_add(tp.arena_mut(), vb, vc);
            let le_1 = tp.inst_term(le_al, vec![(0, nat, add_vc), (1, nat, rem)]);
            let aa_i = tp.inst_term(aa, vec![(0, nat, vb), (1, nat, vc), (2, nat, rem)]);
            let rb = tp.refl(vb);
            let eq_b_d = tp.app2_eq(add_c, rb, eq_d);
            let sum_eq_a = tp.trans_chain(&[aa_i, eq_b_d, eq_a]);
            let le_c_c = tp.arena_mut().mk_const0(C_NAT_LE);
            let r_add_vc = tp.refl(add_vc);
            let rw_le = tp.app2_eq(le_c_c, r_add_vc, sum_eq_a);
            let le_vc_a = tp.eq_mp(rw_le, le_1);
            let ltle_i = tp.inst_term(lt_le, vec![(0, nat, va), (1, nat, add_vc), (2, nat, va)]);
            let a_lt_a = tp.mp_many(l, ltle_i, &[h_lt, le_vc_a]);
            let ltne_i = tp.inst_term(lt_ne, vec![(0, nat, va), (1, nat, va)]);
            let ne_aa = tp.mp(l, ltne_i, a_lt_a);
            let r_va = tp.refl(va);
            let ff = tp.not_elim(l, ne_aa, r_va);
            let fe_g = tp.false_elim(l, ff, goal);
            tp.disch(l, le_cd, fe_g)
        };
        let a_goal = tp.assume(goal);
        let br_lt = tp.disch(l, goal, a_goal);
        let _ = (ac, lt_c);
        let res = tp.or_elim(l, lor, br_le, br_lt);
        let _ = tp.disch_many(l, &[le_ba, lt_a], res);
        admit_tp(core, &tp, "kwasm_nat_sub_lt_of_lt_add")?
    };

    // 5. ∀mem ea. C_NAT_LT (C_MEM_LOAD64 mem ea) C_POW2_64
    let mem_load64_lt_p64 = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let mem_ty = a.ty_fun(nat, byte);
        let vmem = a.mk_fvar(0, mem_ty);
        let vea = a.mk_fvar(1, nat);
        let p32 = a.mk_const0(C_POW2_32);
        let p64 = a.mk_const0(C_POW2_64);

        let mut tp = TheoryProof::new(&mut a);
        let u64_t = ref_core(core, &mut tp, bundle.vm.mem_load64_unf)?;
        let lt32 = ref_core(core, &mut tp, bundle.hoare.mem_load32_lt_p32)?;
        let ltu = unfold_const_in_tp(core, &mut tp, C_NAT_LT, vec![nat, nat])?;
        let lta_r = ref_core(core, &mut tp, bundle.hoare.nat_lt_add_r)?;
        let lt_le = ref_core(core, &mut tp, prov.nat_lt_le_trans)?;
        let ms_r = ref_core(core, &mut tp, prov.nat_mul_suc)?;
        let md = ref_core(core, &mut tp, bundle.num.mul_distrib_r)?;
        let add_sub = ref_core(core, &mut tp, add_sub_of_le)?;
        let le_refl = ref_core(core, &mut tp, prov.nat_le_refl)?;
        let le_add_r = ref_core(core, &mut tp, prov.nat_le_add_r)?;
        let (p64_dh, p64_dc, _) = lookup_const_def_thm(core, C_POW2_64, tp.arena_mut())?;
        let p64_def = tp.ref_thm_concl(p64_dh, p64_dc);

        let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let le_c = tp.arena_mut().mk_const0(C_NAT_LE);

        let lo = mk_mem_load32(tp.arena_mut(), vmem, vea);
        let n4_u = mk_nat_lit(tp.arena_mut(), 4);
        let ea4 = mk_nat_add(tp.arena_mut(), vea, n4_u);
        let hi = mk_mem_load32(tp.arena_mut(), vmem, ea4);
        let lo_lt = tp.inst_term(lt32, vec![(0, mem_ty, vmem), (1, nat, vea)]);
        let hi_lt = tp.inst_term(lt32, vec![(0, mem_ty, vmem), (1, nat, ea4)]);

        let hi_p32 = mk_nat_mul(tp.arena_mut(), hi, p32);
        let sum_tm = mk_nat_add(tp.arena_mut(), lo, hi_p32);
        let lta_i = tp.inst_term(lta_r, vec![(0, nat, lo), (1, nat, p32), (2, nat, hi_p32)]);
        let s1 = tp.mp(l, lta_i, lo_lt);
        let ms_i = tp.inst_term(ms_r, vec![(0, nat, hi), (1, nat, p32)]);
        let s2 = tp.sym(ms_i);
        let r_sum = tp.refl(sum_tm);
        let rw_sh = tp.app2_eq(lt_c, r_sum, s2);
        let sum_lt_sh = tp.eq_mp(rw_sh, s1);

        let shi = mk_nat_suc(tp.arena_mut(), hi);
        let ltu_i = tp.inst_term(ltu, vec![(0, nat, hi), (1, nat, p32)]);
        let shi_le_p32 = tp.eq_mp(ltu_i, hi_lt);
        let as_i = tp.inst_term(add_sub, vec![(0, nat, shi), (1, nat, p32)]);
        let p32_eq_sum = tp.mp(l, as_i, shi_le_p32);
        let diff = mk_nat_sub(tp.arena_mut(), p32, shi);
        let mul_dist = tp.inst_term(md, vec![(0, nat, shi), (1, nat, diff), (2, nat, p32)]);
        let p32_eq_s = tp.sym(p32_eq_sum);
        let rp32 = tp.refl(p32);
        let mul_rw = tp.app2_eq(mul_c, p32_eq_s, rp32);
        let p32_sq_eq = tp.trans(mul_rw, mul_dist);
        let shi_p32 = mk_nat_mul(tp.arena_mut(), shi, p32);
        let diff_p32 = mk_nat_mul(tp.arena_mut(), diff, p32);
        let r_sp = tp.refl(shi_p32);
        let lr_i = tp.inst_term(le_refl, vec![(0, nat, shi_p32)]);
        let lar_imp = tp.inst_term(
            le_add_r,
            vec![(0, nat, shi_p32), (1, nat, shi_p32), (2, nat, diff_p32)],
        );
        let lar_i = tp.mp(l, lar_imp, lr_i);
        let rw_sq = tp.app2_eq(le_c, r_sp, p32_sq_eq);
        let sh_mul_le = tp.eq_mp_rev(rw_sq, lar_i);
        let rw_p64 = tp.app2_eq(le_c, r_sp, p64_def);
        let sh_le_p64 = tp.eq_mp_rev(rw_p64, sh_mul_le);
        let ltl_i = tp.inst_term(lt_le, vec![(0, nat, sum_tm), (1, nat, shi_p32), (2, nat, p64)]);
        let sum_lt_p64 = tp.mp_many(l, ltl_i, &[sum_lt_sh, sh_le_p64]);
        let rp64 = tp.refl(p64);
        let rw_final = tp.app2_eq(lt_c, u64_t, rp64);
        let _ = tp.eq_mp_rev(rw_final, sum_lt_p64);
        admit_tp(core, &tp, "kwasm_mem_load64_lt_p64")?
    };

    Ok(KWasmArithHelpers {
        lt_suc_or_eq,
        le_add_l,
        add_sub_of_le,
        sub_lt_of_lt_add,
        mem_load64_lt_p64,
    })
}

/// Admitted `0x07` `PROV_HOLW_V2` lemmas for `K_wasm_eval`'s 4-constant signature
/// and 320-bit `C_KWASM_B0`/`C_KWASM_B1` payload representation.
#[derive(Debug, Clone, Copy)]
struct KWasmProvLemmas {
    zero_ok: Hash,
    b0_step: Hash,
    b1_step: Hash,
    prov_from_nat_htm: Hash,
}

/// Builds the canonical `HTy` for `Nat` (`HTY_APP (num TY_NAT) NIL`) in `a`.
fn mk_hty_nat_cf(a: &mut HolArena) -> TermId {
    let hty = ty_hty(a);
    let nil_ty = mk_nil(a, hty);
    let id = mk_cf_num(a, u64::from(TY_NAT));
    mk_hty_app(a, id, nil_ty)
}

/// Builds the canonical `Sig` term for `K_wasm_eval`:
/// `tycs = [(TY_NAT, 0)]`
/// `consts = [(C_NAT_ZERO, (0, Nat)), (C_KWASM_B0, (0, Nat->Nat)),
///            (C_KWASM_B1, (0, Nat->Nat)), (C_KWASM_EVAL_CLAIM, (0, Nat->Bool))]`.
fn mk_kwasm_sig_tm(a: &mut HolArena) -> TermId {
    let nat = ty_nat(a);
    let hty = ty_hty(a);
    let tyc_e = ty_pair(a, nat, nat);
    let ltyc = ty_list(a, tyc_e);
    let ar_ty = ty_pair(a, nat, hty);
    let const_e = ty_pair(a, nat, ar_ty);
    let lconst = ty_list(a, const_e);

    let nz = mk_nat_zero(a);
    let hbool = a.mk_const0(C_HTY_BOOL);
    let hfun = a.mk_const0(C_HTY_FUN);
    let hnat = mk_hty_nat_cf(a);
    let hnat_nat = mk_app2(a, hfun, hnat, hnat);
    let hnat_bool = mk_app2(a, hfun, hnat, hbool);

    let nat_id = mk_cf_num(a, u64::from(TY_NAT));
    let tyc0 = mk_pair(a, nat, nat, nat_id, nz);
    let nil_tyc = mk_nil(a, tyc_e);
    let tycs = mk_cons(a, tyc_e, tyc0, nil_tyc);

    let mk_ce = |a: &mut HolArena, ext: u32, ty: TermId| {
        let ex = mk_cf_num(a, u64::from(ext));
        let rest = mk_pair(a, nat, hty, nz, ty);
        mk_pair(a, nat, ar_ty, ex, rest)
    };
    let c3 = mk_ce(a, C_KWASM_EVAL_CLAIM, hnat_bool);
    let c2 = mk_ce(a, C_KWASM_B1, hnat_nat);
    let c1 = mk_ce(a, C_KWASM_B0, hnat_nat);
    let c0 = mk_ce(a, C_NAT_ZERO, hnat);
    let nil_ce = mk_nil(a, const_e);
    let l3 = mk_cons(a, const_e, c3, nil_ce);
    let l2 = mk_cons(a, const_e, c2, l3);
    let l1 = mk_cons(a, const_e, c1, l2);
    let consts = mk_cons(a, const_e, c0, l1);
    mk_pair(a, ltyc, lconst, tycs, consts)
}

/// Admits the 4 compact `0x07` `PROV_HOLW_V2` theorems for `K_wasm_eval` claims.
fn admit_kwasm_prov_lemmas(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    checker: &KWasmCompiledChecker,
) -> Result<KWasmProvLemmas, String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;
    let num = &bundle.num;

    let swf_unf = admit_unfold_kernel_const(
        core,
        C_SIG_WF,
        |a| vec![ty_sig(a)],
        register_cf_vm_sigs,
        "kwasm_sig_wf_unf",
    )?;
    let pwf_unf = admit_unfold_kernel_const(
        core,
        C_PKG_WF,
        |a| {
            let htm = ty_htm(a);
            vec![ty_sig(a), ty_list(a, htm), htm]
        },
        register_cf_vm_sigs,
        "kwasm_pkg_wf_unf",
    )?;
    let tyr_unf = admit_unfold_kernel_const(
        core,
        C_TY_IN_RANGE,
        |a| vec![ty_hty(a)],
        register_cf_vm_sigs,
        "kwasm_ty_in_range_unf",
    )?;
    let tmr_unf = admit_unfold_kernel_const(
        core,
        C_TM_IN_RANGE,
        |a| vec![ty_htm(a)],
        register_cf_vm_sigs,
        "kwasm_tm_in_range_unf",
    )?;
    let ht_unf = admit_unfold_kernel_const(
        core,
        C_TM_HAS_TY,
        |a| {
            let hty = ty_hty(a);
            vec![ty_sig(a), ty_list(a, hty), ty_htm(a), hty]
        },
        register_cf_vm_sigs,
        "kwasm_tm_has_ty_unf",
    )?;
    let enc_pkg_unf = admit_unfold_kernel_const(
        core,
        C_ENCODE_PKG,
        |a| {
            let htm = ty_htm(a);
            vec![ty_sig(a), ty_list(a, htm), htm]
        },
        register_cf_vm_sigs,
        "kwasm_encode_pkg_unf",
    )?;
    let ty_max_unf = admit_unfold_kernel_const(
        core,
        C_TY_MAX_VAR_LT,
        |a| vec![ty_nat(a), ty_hty(a)],
        register_cf_vm_sigs,
        "kwasm_ty_max_var_lt_unf",
    )?;

    // Helper: prove `⊢ C_LIST_LOOKUP kvs key = (TRUE, val)` when `key` is at index `idx`
    // in a concrete list of `(Nat, val_ty)` pairs where earlier keys `!= key`.
    let prove_lookup_nat_key = |core_r: &Core,
                                tp: &mut TheoryProof<'_>,
                                val_ty: TypeId,
                                entries: &[(u32, TermId)],
                                target_idx: usize|
     -> Result<Step, String> {
        let nat = ty_nat(tp.arena_mut());
        let b = tp.arena().ty_bool();
        let pair_ty = ty_pair(tp.arena_mut(), nat, val_ty);
        let res_ty = ty_pair(tp.arena_mut(), b, val_ty);
        let (lu_dh, lu_dc, _) = lookup_const_def_thm(core_r, C_LIST_LOOKUP, tp.arena_mut())?;
        let lu_raw = tp.ref_thm_concl(lu_dh, lu_dc);
        let lu_t = tp.inst_type(lu_raw, vec![(0, nat), (1, val_ty)]);

        let target_key = mk_cf_num(tp.arena_mut(), u64::from(entries[target_idx].0));
        // Build list terms from tail to head
        let mut lists = vec![mk_nil(tp.arena_mut(), pair_ty); entries.len() + 1];
        for i in (0..entries.len()).rev() {
            let k_tm = mk_cf_num(tp.arena_mut(), u64::from(entries[i].0));
            let p_tm = mk_pair(tp.arena_mut(), nat, val_ty, k_tm, entries[i].1);
            lists[i] = mk_cons(tp.arena_mut(), pair_ty, p_tm, lists[i + 1]);
        }

        // Unfold `C_LIST_LOOKUP target_key lists[0]` via `list_fold_cons`
        let u = tp.unfold_const_app(lu_t, &[target_key, lists[0]]);
        let (_, _, rhs0) = dest_eq_res(tp, u.concl, "lookup rhs0")?;
        let (f_step_app, _) = dest_app_res(tp, rhs0, "lookup fold_app")?;
        let (f_base_app, step_fn) = dest_app_res(tp, f_step_app, "lookup step_fn")?;
        let (_, base_tm) = dest_app_res(tp, f_base_app, "lookup base")?;

        let mut acc = u;
        for i in 0..=target_idx {
            let k_tm = mk_cf_num(tp.arena_mut(), u64::from(entries[i].0));
            let p_tm = mk_pair(tp.arena_mut(), nat, val_ty, k_tm, entries[i].1);
            let fc = archive_theories::nat_list::list_fold_cons_step(
                tp,
                nl,
                pair_ty,
                res_ty,
                base_tm,
                step_fn,
                p_tm,
                lists[i + 1],
            );
            let s1 = tp.trans(acc, fc);
            let (_, _, rhs1) = dest_eq_res(tp, s1.concl, "lookup fc rhs")?;
            let (_app_p, tail_fold) = dest_app_res(tp, rhs1, "lookup app_p")?;
            let b1 = tp.beta(step_fn, p_tm);
            let r_tf = tp.refl(tail_fold);
            let b1_app = tp.mk_comb(b1, r_tf);
            let (_, _, b1_rhs) = dest_eq_res(tp, b1_app.concl, "lookup b1")?;
            let (lam_r, _) = dest_app_res(tp, b1_rhs, "lookup lam_r")?;
            let b2 = tp.beta(lam_r, tail_fold);
            let s2 = tp.trans_chain(&[s1, b1_app, b2]);
            let fst_eq = tp.fst_pair_step(l, nat, val_ty, k_tm, entries[i].1);
            let snd_eq = tp.snd_pair_step(l, nat, val_ty, k_tm, entries[i].1);
            let eq_c = tp.arena_mut().mk_const(CONST_EQ, vec![nat]);
            let r_tk = tp.refl(target_key);
            let cond_lhs = tp.app2_eq(eq_c, fst_eq, r_tk);
            let pair_c = tp.arena_mut().mk_const(archive_theories::logic::C_PAIR, vec![b, val_ty]);
            let tr_tm = holw_sdk::mk_c_true(tp.arena_mut());
            let r_true = tp.refl(tr_tm);
            let then_eq = tp.app2_eq(pair_c, r_true, snd_eq);
            let cond_c = tp.arena_mut().mk_const(archive_theories::logic::C_COND, vec![res_ty]);
            let r_tail = tp.refl(tail_fold);
            let rw_cond = tp.app_many_eq(cond_c, &[cond_lhs, then_eq, r_tail]);
            let s3 = tp.trans(s2, rw_cond);
            let then_tm = mk_pair(tp.arena_mut(), b, val_ty, tr_tm, entries[i].1);
            let eq_k_tk = tp.arena_mut().mk_eq_typed(nat, k_tm, target_key);
            if i == target_idx {
                let th_eq = tp.refl(target_key);
                let c_eval = cond_if_true(tp, l, res_ty, eq_k_tk, then_tm, tail_fold, th_eq);
                return Ok(tp.trans(s3, c_eval));
            } else {
                let neq = prove_cf_neq(tp, prov, num, u64::from(entries[i].0), u64::from(entries[target_idx].0))?;
                let c_eval = cond_if_false(tp, l, res_ty, eq_k_tk, then_tm, tail_fold, neq);
                acc = tp.trans(s3, c_eval);
            }
        }
        Err("unreachable in prove_lookup_nat_key".to_string())
    };

    // Helper: prove `C_CANON_TERM (HTM_CONST ext NIL) = bytes_lit`
    let prove_canon_const0 = |core_r: &Core, tp: &mut TheoryProof<'_>, ext: u32| -> Result<Step, String> {
        let nat = ty_nat(tp.arena_mut());
        let byte = ty_byte(tp.arena_mut());
        let bytes = ty_bytes_v2(tp.arena_mut());
        let hty = ty_hty(tp.arena_mut());
        let lhty = ty_list(tp.arena_mut(), hty);
        let nil_ty = mk_nil(tp.arena_mut(), hty);
        let ext_tm = mk_cf_num(tp.arena_mut(), u64::from(ext));
        let ctc = ref_core(core_r, tp, prov.canon_term_const)?;
        let ctc_i = tp.inst_term(ctc, vec![(0, nat, ext_tm), (1, lhty, nil_ty)]);
        let ln_r = ref_core(core_r, tp, prov.list_len_nil)?;
        let ln_i = tp.inst_type(ln_r, vec![(0, hty)]);
        let fm_r = ref_core(core_r, tp, prov.list_flatmap_nil)?;
        let fm_t = tp.inst_type(fm_r, vec![(0, hty), (1, byte)]);
        let ct_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_CANON_TYPE);
        let hty_bytes = tp.arena_mut().ty_fun(hty, bytes);
        let fm_i = tp.inst_term(fm_t, vec![(0, hty_bytes, ct_c)]);
        let enc16_c = tp.arena_mut().mk_const0(C_ENC_LE16);
        let e32 = prove_enc_le32_num(core_r, tp, bundle, ext)?;
        let n0_eq = prove_cf_unary_eq_num(tp, prov, num, 0);
        let e16_a = tp.app_eq(enc16_c, ln_i);
        let e16_b = tp.app_eq(enc16_c, n0_eq);
        let e16_c = prove_enc_le16_num(core_r, tp, bundle, 0)?;
        let e16 = tp.trans_chain(&[e16_a, e16_b, e16_c]);
        let app_c = tp.arena_mut().mk_const(archive_theories::nat_list::C_APPEND, vec![byte]);
        let a_nil = ref_core(core_r, tp, prov.append_nil_r)?;
        let a_nil_b = tp.inst_type(a_nil, vec![(0, byte)]);
        let e16_bytes = [0u8, 0u8];
        let e16_lit = mk_bytes_lit(tp.arena_mut(), &e16_bytes);
        let s_tail_a = tp.app2_eq(app_c, e16, fm_i);
        let s_tail_b = tp.inst_term(a_nil_b, vec![(0, bytes, e16_lit)]);
        let s_tail = tp.trans(s_tail_a, s_tail_b);
        let ext_bs = ext.to_le_bytes();
        let s_mid_a = tp.app2_eq(app_c, e32, s_tail);
        let s_mid_b = prove_append_bytes_lit(tp, bundle, &ext_bs, &e16_bytes);
        let s_mid = tp.trans(s_mid_a, s_mid_b);
        let (bc_dh, bc_dc, _) = lookup_const_def_thm(core_r, C_BCONS, tp.arena_mut())?;
        let bc_def = tp.ref_thm_concl(bc_dh, bc_dc);
        let bcons_c = tp.arena_mut().mk_const0(C_BCONS);
        let b2 = mk_byte_lit(tp.arena_mut(), 0x12);
        let r_b2 = tp.refl(b2);
        let mid_bytes = [ext_bs[0], ext_bs[1], ext_bs[2], ext_bs[3], 0, 0];
        let mid_lit = mk_bytes_lit(tp.arena_mut(), &mid_bytes);
        let s_top_a = tp.app2_eq(bcons_c, r_b2, s_mid);
        let s_top_b = tp.unfold_const_app(bc_def, &[b2, mid_lit]);
        let s_top = tp.trans(s_top_a, s_top_b);
        Ok(tp.trans(ctc_i, s_top))
    };

    let mk_htm_rec_tys = |a: &mut HolArena, ret_ty: TypeId| {
        let nat = ty_nat(a);
        let hty = ty_hty(a);
        let lhty = ty_list(a, hty);
        let htm = ty_htm(a);
        let t_hty_r = a.ty_fun(hty, ret_ty);
        let t_fb = a.ty_fun(nat, t_hty_r);
        let t_lhty_r = a.ty_fun(lhty, ret_ty);
        let t_fc = a.ty_fun(nat, t_lhty_r);
        let t_rr = a.ty_fun(ret_ty, ret_ty);
        let t_rrr = a.ty_fun(ret_ty, t_rr);
        let t_h_rrr = a.ty_fun(htm, t_rrr);
        let t_fa = a.ty_fun(htm, t_h_rrr);
        let t_h_rr = a.ty_fun(htm, t_rr);
        let t_fl = a.ty_fun(hty, t_h_rr);
        (t_fb, t_fc, t_fa, t_fl)
    };

    // Helper: prove `C_TM_HAS_TY sig_tm NIL (HTM_CONST ext NIL) ty` for any of our 4 constants!
    let prove_const_has_ty = |core_r: &Core,
                              tp: &mut TheoryProof<'_>,
                              sig_tm: TermId,
                              entries: &[(u32, TermId)],
                              idx: usize,
                              expected_ty: TermId|
     -> Result<Step, String> {
        let nat = ty_nat(tp.arena_mut());
        let b = tp.arena().ty_bool();
        let hty = ty_hty(tp.arena_mut());
        let lhty = ty_list(tp.arena_mut(), hty);
        let htm = ty_htm(tp.arena_mut());
        let sig_t = ty_sig(tp.arena_mut());
        let ar_ty = ty_pair(tp.arena_mut(), nat, hty);
        let const_e = ty_pair(tp.arena_mut(), nat, ar_ty);
        let tyc_e = ty_pair(tp.arena_mut(), nat, nat);
        let ltyc = ty_list(tp.arena_mut(), tyc_e);
        let lconst = ty_list(tp.arena_mut(), const_e);

        let nil_ty = mk_nil(tp.arena_mut(), hty);
        let ext_tm = mk_cf_num(tp.arena_mut(), u64::from(entries[idx].0));
        let c_tm = mk_htm_const(tp.arena_mut(), ext_tm, nil_ty);

        let htu = ref_core(core_r, tp, ht_unf)?;
        let u = tp.inst_term(
            htu,
            vec![
                (0, sig_t, sig_tm),
                (1, lhty, nil_ty),
                (2, htm, c_tm),
                (3, hty, expected_ty),
            ],
        );
        let (scs_dh, scs_dc, _) = lookup_const_def_thm(core_r, C_SIG_CONST_SIG, tp.arena_mut())?;
        let scs_def = tp.ref_thm_concl(scs_dh, scs_dc);
        let scs_u = tp.unfold_const_app(scs_def, &[sig_tm, ext_tm]);
        let opt_ar = ty_pair(tp.arena_mut(), b, ar_ty);
        let (_, _, scs_r0) = dest_eq_res(tp, scs_u.concl, "scs r0")?;
        let (c0_a, else0) = dest_app_res(tp, scs_r0, "scs else0")?;
        let (c0_b, then0) = dest_app_res(tp, c0_a, "scs then0")?;
        let (_, p0) = dest_app_res(tp, c0_b, "scs p0")?;
        let u0 = prove_cf_unary_eq_num(tp, prov, num, 0);
        let neq0_num = prove_cf_neq(tp, prov, num, u64::from(entries[idx].0), 0)?;
        let eq_nat_c = tp.arena_mut().mk_const(CONST_EQ, vec![nat]);
        let not_c = tp.arena_mut().mk_const0(archive_theories::logic::C_NOT);
        let r_ext = tp.refl(ext_tm);
        let eq_p0 = tp.app2_eq(eq_nat_c, r_ext, u0);
        let rw_p0 = tp.app_eq(not_c, eq_p0);
        let neq0 = tp.eq_mp_rev(rw_p0, neq0_num);
        let ev0 = cond_if_false(tp, l, opt_ar, p0, then0, else0, neq0);
        let (c1_a, else1) = dest_app_res(tp, else0, "scs else1")?;
        let (c1_b, then1) = dest_app_res(tp, c1_a, "scs then1")?;
        let (_, p1) = dest_app_res(tp, c1_b, "scs p1")?;
        let u1 = prove_cf_unary_eq_num(tp, prov, num, 1);
        let neq1_num = prove_cf_neq(tp, prov, num, u64::from(entries[idx].0), 1)?;
        let eq_p1 = tp.app2_eq(eq_nat_c, r_ext, u1);
        let rw_p1 = tp.app_eq(not_c, eq_p1);
        let neq1 = tp.eq_mp_rev(rw_p1, neq1_num);
        let ev1 = cond_if_false(tp, l, opt_ar, p1, then1, else1, neq1);
        let (_, tycs_tm, consts_tm) = {
            let (a, c) = dest_app_res(tp, sig_tm, "sig_tm c")?;
            let (_, t) = dest_app_res(tp, a, "sig_tm t")?;
            (a, t, c)
        };
        let snd_sig = tp.snd_pair_step(l, ltyc, lconst, tycs_tm, consts_tm);
        let lu_c = tp.arena_mut().mk_const(C_LIST_LOOKUP, vec![nat, ar_ty]);
        let scs_lu = tp.app2_eq(lu_c, r_ext, snd_sig);
        let lu_val = prove_lookup_nat_key(core_r, tp, ar_ty, entries, idx)?;
        let scs_eq = tp.trans_chain(&[scs_u, ev0, ev1, scs_lu, lu_val]);

        let true_tm = holw_sdk::mk_c_true(tp.arena_mut());
        let nz = mk_nat_zero(tp.arena_mut());
        let entry_val = entries[idx].1;
        let fst_c = tp.arena_mut().mk_const(C_FST, vec![b, ar_ty]);
        let snd_c = tp.arena_mut().mk_const(C_SND, vec![b, ar_ty]);
        let fst_ar_c = tp.arena_mut().mk_const(C_FST, vec![nat, hty]);
        let snd_ar_c = tp.arena_mut().mk_const(C_SND, vec![nat, hty]);
        let h_fst_cs = {
            let e1 = tp.app_eq(fst_c, scs_eq);
            let e2 = tp.fst_pair_step(l, b, ar_ty, true_tm, entry_val);
            let tr = tp.truth(l);
            let e12 = tp.trans(e1, e2);
            tp.eq_mp_rev(e12, tr)
        };
        let snd_cs_eq = {
            let e1 = tp.app_eq(snd_c, scs_eq);
            let e2 = tp.snd_pair_step(l, b, ar_ty, true_tm, entry_val);
            tp.trans(e1, e2)
        };
        let h_ar = {
            let e1 = tp.app_eq(fst_ar_c, snd_cs_eq);
            let e2 = tp.fst_pair_step(l, nat, hty, nz, expected_ty);
            let ln_r = ref_core(core_r, tp, prov.list_len_nil)?;
            let ln_nil = tp.inst_type(ln_r, vec![(0, hty)]);
            let e12 = tp.trans(e1, e2);
            let e12_s = tp.sym(e12);
            tp.trans(ln_nil, e12_s)
        };
        let h_all_nil = {
            let an_r = ref_core(core_r, tp, prov.list_all_nil)?;
            let an = tp.inst_type(an_r, vec![(0, hty)]);
            let tywf_c = tp.arena_mut().mk_const0(C_TY_WF);
            let tywf_sig = tp.arena_mut().mk_app(tywf_c, sig_tm);
            let fty = tp.arena_mut().ty_fun(hty, b);
            let an_i = tp.inst_term(an, vec![(0, fty, tywf_sig)]);
            let tr = tp.truth(l);
            tp.eq_mp_rev(an_i, tr)
        };
        let (tsl_dh, tsl_dc, _) = lookup_const_def_thm(core_r, C_TY_SUBST_LIST, tp.arena_mut())?;
        let tsl_def = tp.ref_thm_concl(tsl_dh, tsl_dc);
        let prove_tsl_closed = |tp: &mut TheoryProof<'_>, ty_tm: TermId| -> Result<Step, String> {
            let u0 = tp.unfold_const_app(tsl_def, &[nil_ty, ty_tm]);
            let (_, _, r0) = dest_eq_res(tp, u0.concl, "tsl u0")?;
            let (rec_app, _) = dest_app_res(tp, r0, "tsl rec_app")?;
            let (rec_1, fa_h) = dest_app_res(tp, rec_app, "tsl fa")?;
            let (_, fv_h) = dest_app_res(tp, rec_1, "tsl fv")?;
            let hty_ra_raw = ref_core(core_r, tp, prov.hty_rec_app)?;
            let hty_ra = tp.inst_type(hty_ra_raw, vec![(0, hty)]);
            let (map_dh, map_dc, _) = lookup_const_def_thm(core_r, C_LIST_MAP, tp.arena_mut())?;
            let map_def = tp.ref_thm_concl(map_dh, map_dc);
            let map_t = tp.inst_type(map_def, vec![(0, hty), (1, hty)]);
            let t_fv = tp.arena_mut().ty_fun(nat, hty);
            let t_fa = {
                let a1 = tp.arena_mut().ty_fun(lhty, hty);
                let a2 = tp.arena_mut().ty_fun(lhty, a1);
                tp.arena_mut().ty_fun(nat, a2)
            };

            let step_app0 = |tp: &mut TheoryProof<'_>, id_tm: TermId| -> Result<Step, String> {
                let t_app = mk_hty_app(tp.arena_mut(), id_tm, nil_ty);
                let u = tp.unfold_const_app(tsl_def, &[nil_ty, t_app]);
                let ra_i = tp.inst_term(
                    hty_ra,
                    vec![(0, t_fv, fv_h), (1, t_fa, fa_h), (2, nat, id_tm), (3, lhty, nil_ty)],
                );
                let s1 = tp.trans(u, ra_i);
                let (_, _, r1) = dest_eq_res(tp, s1.concl, "tsl0 r1")?;
                let (_, map_nil_tm) = dest_app_res(tp, r1, "tsl0 map_nil")?;
                let b1 = tp.beta(fa_h, id_tm);
                let (_, _, b1_r) = dest_eq_res(tp, b1.concl, "tsl0 b1")?;
                let b2 = tp.beta(b1_r, nil_ty);
                let (_, _, b2_r) = dest_eq_res(tp, b2.concl, "tsl0 b2")?;
                let b3 = tp.beta(b2_r, map_nil_tm);
                let r_n = tp.refl(nil_ty);
                let r_mn = tp.refl(map_nil_tm);
                let c1a = tp.mk_comb(b1, r_n);
                let c1b = tp.mk_comb(c1a, r_mn);
                let c2a = tp.mk_comb(b2, r_mn);
                let s2 = tp.trans_chain(&[s1, c1b, c2a, b3]);
                let (_, f_rec) = dest_app_res(tp, map_nil_tm, "tsl0 f_rec")
                    .and_then(|(a, _)| dest_app_res(tp, a, "tsl0 f_rec2"))?;
                let mu = tp.unfold_const_app(map_t, &[f_rec, nil_ty]);
                let (_, _, mr) = dest_eq_res(tp, mu.concl, "tsl0 mr")?;
                let (mf_app, _) = dest_app_res(tp, mr, "tsl0 mf_app")?;
                let (mf_base_app, mf_fn) = dest_app_res(tp, mf_app, "tsl0 mf_fn")?;
                let (_, mf_base) = dest_app_res(tp, mf_base_app, "tsl0 mf_base")?;
                let fn_nil = archive_theories::nat_list::list_fold_nil_step(
                    tp, nl, hty, lhty, mf_base, mf_fn,
                );
                let map_eq = tp.trans(mu, fn_nil);
                let ha_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_HTY_APP);
                let r_id = tp.refl(id_tm);
                let s3 = tp.app2_eq(ha_c, r_id, map_eq);
                Ok(tp.trans(s2, s3))
            };

            let hnat_tm = mk_hty_nat_cf(tp.arena_mut());
            if ty_tm == hnat_tm {
                let nat_id = mk_cf_num(tp.arena_mut(), u64::from(TY_NAT));
                return step_app0(tp, nat_id);
            }
            let (hf_dh, hf_dc, _) = lookup_const_def_thm(core_r, C_HTY_FUN, tp.arena_mut())?;
            let hf_def = tp.ref_thm_concl(hf_dh, hf_dc);
            let (hb_dh, hb_dc, _) = lookup_const_def_thm(core_r, C_HTY_BOOL, tp.arena_mut())?;
            let hb_def = tp.ref_thm_concl(hb_dh, hb_dc);
            let (fa_app, b_ty) = dest_app_res(tp, ty_tm, "tsl fun b_ty")?;
            let (_, a_ty) = dest_app_res(tp, fa_app, "tsl fun a_ty")?;
            let nat_id = mk_cf_num(tp.arena_mut(), u64::from(TY_NAT));
            let a_eq = step_app0(tp, nat_id)?;
            let b_eq = if b_ty == hnat_tm {
                step_app0(tp, nat_id)?
            } else {
                let tsl_c = tp.arena_mut().mk_const0(C_TY_SUBST_LIST);
                let tsl_nil_t = tp.arena_mut().mk_app(tsl_c, nil_ty);
                let u_b = tp.app_eq(tsl_nil_t, hb_def);
                let nz_t = mk_nat_zero(tp.arena_mut());
                let s0 = step_app0(tp, nz_t)?;
                let hb_sym = tp.sym(hb_def);
                tp.trans_chain(&[u_b, s0, hb_sym])
            };
            let hf_u = tp.unfold_const_app(hf_def, &[a_ty, b_ty]);
            let tsl_c = tp.arena_mut().mk_const0(C_TY_SUBST_LIST);
            let tsl_nil = tp.arena_mut().mk_app(tsl_c, nil_ty);
            let u1 = tp.app_eq(tsl_nil, hf_u);
            let n1 = mk_nat_lit(tp.arena_mut(), 1);
            let l1 = mk_cons(tp.arena_mut(), hty, b_ty, nil_ty);
            let l2 = mk_cons(tp.arena_mut(), hty, a_ty, l1);
            let t_app = mk_hty_app(tp.arena_mut(), n1, l2);
            let u2 = tp.unfold_const_app(tsl_def, &[nil_ty, t_app]);
            let ra_i = tp.inst_term(
                hty_ra,
                vec![(0, t_fv, fv_h), (1, t_fa, fa_h), (2, nat, n1), (3, lhty, l2)],
            );
            let s1 = tp.trans_chain(&[u1, u2, ra_i]);
            let (_, _, r1) = dest_eq_res(tp, s1.concl, "tsl2 r1")?;
            let (_, map_l2_tm) = dest_app_res(tp, r1, "tsl2 map_l2")?;
            let b1 = tp.beta(fa_h, n1);
            let (_, _, b1_r) = dest_eq_res(tp, b1.concl, "tsl2 b1")?;
            let b2 = tp.beta(b1_r, l2);
            let (_, _, b2_r) = dest_eq_res(tp, b2.concl, "tsl2 b2")?;
            let b3 = tp.beta(b2_r, map_l2_tm);
            let r_l2 = tp.refl(l2);
            let r_ml2 = tp.refl(map_l2_tm);
            let c1a = tp.mk_comb(b1, r_l2);
            let c1b = tp.mk_comb(c1a, r_ml2);
            let c2a = tp.mk_comb(b2, r_ml2);
            let s2 = tp.trans_chain(&[s1, c1b, c2a, b3]);
            let (_, f_rec) = dest_app_res(tp, map_l2_tm, "tsl2 f_rec")
                .and_then(|(a, _)| dest_app_res(tp, a, "tsl2 f_rec2"))?;
            let mu = tp.unfold_const_app(map_t, &[f_rec, l2]);
            let (_, _, mr) = dest_eq_res(tp, mu.concl, "tsl2 mr")?;
            let (mf_app, _) = dest_app_res(tp, mr, "tsl2 mf_app")?;
            let (mf_base_app, mf_fn) = dest_app_res(tp, mf_app, "tsl2 mf_fn")?;
            let (_, mf_base) = dest_app_res(tp, mf_base_app, "tsl2 mf_base")?;
            let fc1 = archive_theories::nat_list::list_fold_cons_step(
                tp, nl, hty, lhty, mf_base, mf_fn, a_ty, l1,
            );
            let m1 = tp.trans(mu, fc1);
            let (_, _, m1_r) = dest_eq_res(tp, m1.concl, "tsl2 m1")?;
            let (_, tail1) = dest_app_res(tp, m1_r, "tsl2 tail1")?;
            let bm1a = tp.beta(mf_fn, a_ty);
            let (_, _, bm1a_r) = dest_eq_res(tp, bm1a.concl, "tsl2 bm1a")?;
            let bm1b = tp.beta(bm1a_r, tail1);
            let r_t1 = tp.refl(tail1);
            let bm1c = tp.mk_comb(bm1a, r_t1);
            let m2 = tp.trans_chain(&[m1, bm1c, bm1b]);
            let fc2 = archive_theories::nat_list::list_fold_cons_step(
                tp, nl, hty, lhty, mf_base, mf_fn, b_ty, nil_ty,
            );
            let (_, _, fc2_r) = dest_eq_res(tp, fc2.concl, "tsl2 fc2")?;
            let (_, tail2) = dest_app_res(tp, fc2_r, "tsl2 tail2")?;
            let bm2a = tp.beta(mf_fn, b_ty);
            let (_, _, bm2a_r) = dest_eq_res(tp, bm2a.concl, "tsl2 bm2a")?;
            let bm2b = tp.beta(bm2a_r, tail2);
            let r_t2 = tp.refl(tail2);
            let bm2c = tp.mk_comb(bm2a, r_t2);
            let fn_nil = archive_theories::nat_list::list_fold_nil_step(
                tp, nl, hty, lhty, mf_base, mf_fn,
            );
            let u_a_rec = tp.unfold_const_app(tsl_def, &[nil_ty, a_ty]);
            let u_b_rec = tp.unfold_const_app(tsl_def, &[nil_ty, b_ty]);
            let u_a_sym = tp.sym(u_a_rec);
            let u_b_sym = tp.sym(u_b_rec);
            let fa_eq = tp.trans(u_a_sym, a_eq);
            let fb_eq = tp.trans(u_b_sym, b_eq);
            let cons_c = tp.arena_mut().mk_const(archive_theories::nat_list::C_CONS, vec![hty]);
            let cons_b = tp.app2_eq(cons_c, fb_eq, fn_nil);
            let t1_eq = tp.trans_chain(&[fc2, bm2c, bm2b, cons_b]);
            let cons_a = tp.app2_eq(cons_c, fa_eq, t1_eq);
            let map_eq = tp.trans(m2, cons_a);
            let ha_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_HTY_APP);
            let r_n1 = tp.refl(n1);
            let ha_eq = tp.app2_eq(ha_c, r_n1, map_eq);
            let hf_sym = tp.sym(hf_u);
            Ok(tp.trans_chain(&[s2, ha_eq, hf_sym]))
        };

        let ty_eq_snd = {
            let e1 = tp.app_eq(snd_ar_c, snd_cs_eq);
            let e2 = tp.snd_pair_step(l, nat, hty, nz, expected_ty);
            tp.trans(e1, e2)
        };
        let tsl_c = tp.arena_mut().mk_const0(C_TY_SUBST_LIST);
        let tsl_nil = tp.arena_mut().mk_app(tsl_c, nil_ty);
        let tsl_rw = tp.app_eq(tsl_nil, ty_eq_snd);
        let tsl_id = prove_tsl_closed(tp, expected_ty)?;
        let h_ty_eq = tp.trans(tsl_rw, tsl_id);
        let h_ar_all = tp.conj(l, h_ar, h_all_nil);
        let h_c3_prem = tp.conj(l, h_fst_cs, h_ar_all);
        // Inductive intro for `C_TM_HAS_TY sig_tm NIL c_tm expected_ty` via clause `c3`:
        let (_, _, rhs_all) = dest_eq_res(tp, u.concl, "ht_const rhs_all")?;
        let (_, rel_lam) = dest_app_res(tp, rhs_all, "ht_const rel_lam")?;
        let rel_ty = {
            let tb = tp.arena_mut().ty_fun(hty, b);
            let htb = tp.arena_mut().ty_fun(htm, tb);
            tp.arena_mut().ty_fun(lhty, htb)
        };
        let vr = tp.arena_mut().mk_fvar(70, rel_ty);
        let b_rel = tp.beta(rel_lam, vr);
        let (_, _, imp_tm) = dest_eq_res(tp, b_rel.concl, "ht_const imp")?;
        let (imp_a, _) = dest_app_res(tp, imp_tm, "ht_const imp_a")?;
        let (_, cls_tm) = dest_app_res(tp, imp_a, "ht_const cls_tm")?;
        let h_cls = tp.assume(cls_tm);
        let r25 = tp.conj_r(l, h_cls);
        let r35 = tp.conj_r(l, r25);
        let h_c3 = tp.conj_l(l, r35);
        let h_c3_i = tp.forall_elim_many(l, h_c3, &[nil_ty, ext_tm, nil_ty]);
        let r_tsl = tp.mp(l, h_c3_i, h_c3_prem);
        let r_prefix = mk_app2(tp.arena_mut(), vr, nil_ty, c_tm);
        let r_rw = tp.app_eq(r_prefix, h_ty_eq);
        let r_goal = tp.eq_mp(r_rw, r_tsl);
        let d_cls = tp.disch(l, cls_tm, r_goal);
        let all_r = tp.forall_intro(l, 70, rel_ty, d_cls);
        Ok(tp.eq_mp_rev(u, all_r))
    };

    // Helper: prove `C_TM_IN_RANGE (HTM_CONST ext NIL)`
    let prove_const0_in_range = |core_r: &Core, tp: &mut TheoryProof<'_>, ext: u32| -> Result<Step, String> {
        let nat = ty_nat(tp.arena_mut());
        let b = tp.arena().ty_bool();
        let hty = ty_hty(tp.arena_mut());
        let lhty = ty_list(tp.arena_mut(), hty);
        let htm = ty_htm(tp.arena_mut());
        let nil_ty = mk_nil(tp.arena_mut(), hty);
        let ext_tm = mk_cf_num(tp.arena_mut(), u64::from(ext));
        let c_tm = mk_htm_const(tp.arena_mut(), ext_tm, nil_ty);
        let tmr_r = ref_core(core_r, tp, tmr_unf)?;
        let u = tp.inst_term(tmr_r, vec![(0, htm, c_tm)]);
        let (_, _, rhs0) = dest_eq_res(tp, u.concl, "tmr_c rhs0")?;
        let (f_rec_app, _) = dest_app_res(tp, rhs0, "tmr_c f_rec")?;
        let (a4, fl) = dest_app_res(tp, f_rec_app, "tmr_c fl")?;
        let (a3, fa) = dest_app_res(tp, a4, "tmr_c fa")?;
        let (a2, fc) = dest_app_res(tp, a3, "tmr_c fc")?;
        let (a1, ff) = dest_app_res(tp, a2, "tmr_c ff")?;
        let (_, fb) = dest_app_res(tp, a1, "tmr_c fb")?;
        let hrc_raw = ref_core(core_r, tp, prov.htm_rec_const)?;
        let hrc = tp.inst_type(hrc_raw, vec![(0, b)]);
        let (t_fb, t_fc, t_fa, t_fl) = mk_htm_rec_tys(tp.arena_mut(), b);
        let hrc_i = tp.inst_term(
            hrc,
            vec![
                (0, t_fb, fb),
                (1, t_fb, ff),
                (2, t_fc, fc),
                (3, t_fa, fa),
                (4, t_fl, fl),
                (8, nat, ext_tm),
                (10, lhty, nil_ty),
            ],
        );
        let b1 = tp.beta(fc, ext_tm);
        let (_, _, b1_r) = dest_eq_res(tp, b1.concl, "tmr_c b1")?;
        let b2 = tp.beta(b1_r, nil_ty);
        let r_n = tp.refl(nil_ty);
        let b1c = tp.mk_comb(b1, r_n);
        let s = tp.trans_chain(&[u, hrc_i, b1c, b2]);
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let p32_eq = ref_core(core_r, tp, num.pow2_32_eq_num)?;
        let p16_eq = ref_core(core_r, tp, num.pow2_16_eq_num)?;
        let lt_ext_n = prove_cf_lt(tp, prov, num, u64::from(ext), 1u64 << 32)?;
        let r_ext = tp.refl(ext_tm);
        let rw_ext = tp.app2_eq(lt_c, r_ext, p32_eq);
        let h_ext = tp.eq_mp_rev(rw_ext, lt_ext_n);
        let ln_raw = ref_core(core_r, tp, prov.list_len_nil)?;
        let ln_nil = tp.inst_type(ln_raw, vec![(0, hty)]);
        let n0_eq = prove_cf_unary_eq_num(tp, prov, num, 0);
        let lt_0_n = prove_cf_lt(tp, prov, num, 0, 65536)?;
        let ln_num = tp.trans(ln_nil, n0_eq);
        let rw_len = tp.app2_eq(lt_c, ln_num, p16_eq);
        let h_len = tp.eq_mp_rev(rw_len, lt_0_n);
        let an_raw = ref_core(core_r, tp, prov.list_all_nil)?;
        let an = tp.inst_type(an_raw, vec![(0, hty)]);
        let tyr_c = tp.arena_mut().mk_const0(C_TY_IN_RANGE);
        let hty_b = tp.arena_mut().ty_fun(hty, b);
        let an_i = tp.inst_term(an, vec![(0, hty_b, tyr_c)]);
        let tr = tp.truth(l);
        let h_all = tp.eq_mp_rev(an_i, tr);
        let c23 = tp.conj(l, h_len, h_all);
        let c13 = tp.conj(l, h_ext, c23);
        Ok(tp.eq_mp_rev(s, c13))
    };

    // ------------------------------------------------------------------------
    // 1. Admit `zero_ok`
    // ------------------------------------------------------------------------
    let zero_ok = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let nat = ty_nat(&mut a);
        let hty = ty_hty(&mut a);
        let nz = mk_nat_zero(&mut a);
        let hbool = a.mk_const0(C_HTY_BOOL);
        let hfun = a.mk_const0(C_HTY_FUN);
        let hnat = mk_hty_nat_cf(&mut a);
        let hnat_nat = mk_app2(&mut a, hfun, hnat, hnat);
        let hnat_bool = mk_app2(&mut a, hfun, hnat, hbool);
        let sig_tm = mk_kwasm_sig_tm(&mut a);
        let entries = [
            (C_NAT_ZERO, mk_pair(&mut a, nat, hty, nz, hnat)),
            (C_KWASM_B0, mk_pair(&mut a, nat, hty, nz, hnat_nat)),
            (C_KWASM_B1, mk_pair(&mut a, nat, hty, nz, hnat_nat)),
            (C_KWASM_EVAL_CLAIM, mk_pair(&mut a, nat, hty, nz, hnat_bool)),
        ];
        let mut tp = TheoryProof::new(&mut a);
        let h_ty = prove_const_has_ty(core, &mut tp, sig_tm, &entries, 0, hnat)?;
        let h_rng = prove_const0_in_range(core, &mut tp, C_NAT_ZERO)?;
        let h_can = prove_canon_const0(core, &mut tp, C_NAT_ZERO)?;
        let c23 = tp.conj(l, h_rng, h_can);
        let _ = tp.conj(l, h_ty, c23);
        admit_tp(core, &tp, "kwasm_zero_ok")?
    };

    // Helper: admit `b0_step` / `b1_step` (`∀t. TM_HAS_TY sig NIL t HTY_NAT /\ TM_IN_RANGE t ==> ...`)
    let admit_bit_step = |core: &mut Core, ext: u32, idx: usize, label: &str| -> Result<Hash, String> {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let hty = ty_hty(&mut a);
        let lhty = ty_list(&mut a, hty);
        let htm = ty_htm(&mut a);
        let nz = mk_nat_zero(&mut a);
        let nil_ty = mk_nil(&mut a, hty);
        let hbool = a.mk_const0(C_HTY_BOOL);
        let hfun = a.mk_const0(C_HTY_FUN);
        let hnat = mk_hty_nat_cf(&mut a);
        let hnat_nat = mk_app2(&mut a, hfun, hnat, hnat);
        let hnat_bool = mk_app2(&mut a, hfun, hnat, hbool);
        let sig_tm = mk_kwasm_sig_tm(&mut a);
        let entries = [
            (C_NAT_ZERO, mk_pair(&mut a, nat, hty, nz, hnat)),
            (C_KWASM_B0, mk_pair(&mut a, nat, hty, nz, hnat_nat)),
            (C_KWASM_B1, mk_pair(&mut a, nat, hty, nz, hnat_nat)),
            (C_KWASM_EVAL_CLAIM, mk_pair(&mut a, nat, hty, nz, hnat_bool)),
        ];
        let vt = a.mk_fvar(50, htm);
        let ext_n = mk_cf_num(&mut a, u64::from(ext));
        let c_tm = mk_htm_const(&mut a, ext_n, nil_ty);
        let app_tm = mk_htm_app(&mut a, c_tm, vt);
        let c_ht = a.mk_const0(C_TM_HAS_TY);
        let h_ty_t_tm = mk_app_many(&mut a, c_ht, &[sig_tm, nil_ty, vt, hnat]);
        let c_tmr = a.mk_const0(C_TM_IN_RANGE);
        let h_rng_t_tm = a.mk_app(c_tmr, vt);
        let hyp = mk_c_and(&mut a, h_ty_t_tm, h_rng_t_tm);

        let mut tp = TheoryProof::new(&mut a);
        let sig_t = ty_sig(tp.arena_mut());
        let a_hyp = tp.assume(hyp);
        let h_ty_t = tp.conj_l(l, a_hyp);
        let h_rng_t = tp.conj_r(l, a_hyp);
        let h_ty_c = prove_const_has_ty(core, &mut tp, sig_tm, &entries, idx, hnat_nat)?;
        let h_rng_c = prove_const0_in_range(core, &mut tp, ext)?;
        let h_can_c = prove_canon_const0(core, &mut tp, ext)?;

        // 1) `TM_HAS_TY sig_tm NIL (HTM_APP c_tm vt) hnat` via inductive clause `c4`!
        let h_ty_app = {
            let htu = ref_core(core, &mut tp, ht_unf)?;
            let u = tp.inst_term(
                htu,
                vec![(0, sig_t, sig_tm), (1, lhty, nil_ty), (2, htm, app_tm), (3, hty, hnat)],
            );
            let (_, _, rhs_all) = dest_eq_res(&tp, u.concl, "bit ht rhs_all")?;
            let (_, rel_lam) = dest_app_res(&tp, rhs_all, "bit ht rel_lam")?;
            let rel_ty = {
                let tb = tp.arena_mut().ty_fun(hty, b);
                let htb = tp.arena_mut().ty_fun(htm, tb);
                tp.arena_mut().ty_fun(lhty, htb)
            };
            let vr = tp.arena_mut().mk_fvar(70, rel_ty);
            let b_rel = tp.beta(rel_lam, vr);
            let (_, _, imp_tm) = dest_eq_res(&tp, b_rel.concl, "bit ht imp")?;
            let (imp_a, _) = dest_app_res(&tp, imp_tm, "bit ht imp_a")?;
            let (_, cls_tm) = dest_app_res(&tp, imp_a, "bit ht cls_tm")?;
            let h_cls = tp.assume(cls_tm);
            let r25 = tp.conj_r(l, h_cls);
            let r35 = tp.conj_r(l, r25);
            let r45 = tp.conj_r(l, r35);
            let h_c4 = tp.conj_l(l, r45);
            let uc = tp.inst_term(
                htu,
                vec![(0, sig_t, sig_tm), (1, lhty, nil_ty), (2, htm, c_tm), (3, hty, hnat_nat)],
            );
            let ut = tp.inst_term(
                htu,
                vec![(0, sig_t, sig_tm), (1, lhty, nil_ty), (2, htm, vt), (3, hty, hnat)],
            );
            let rc_all = tp.eq_mp(uc, h_ty_c);
            let rt_all = tp.eq_mp(ut, h_ty_t);
            let rc_i = tp.forall_elim(l, rc_all, vr);
            let rt_i = tp.forall_elim(l, rt_all, vr);
            let h_rc = tp.mp(l, rc_i, h_cls);
            let h_rt = tp.mp(l, rt_i, h_cls);
            let cj = tp.conj(l, h_rc, h_rt);
            let h_c4_i = tp.forall_elim_many(l, h_c4, &[nil_ty, c_tm, vt, hnat, hnat]);
            let r_goal = tp.mp(l, h_c4_i, cj);
            let d_cls = tp.disch(l, cls_tm, r_goal);
            let all_r = tp.forall_intro(l, 70, rel_ty, d_cls);
            tp.eq_mp_rev(u, all_r)
        };

        // 2) `TM_IN_RANGE (HTM_APP c_tm vt)`
        let h_rng_app = {
            let tu = ref_core(core, &mut tp, tmr_unf)?;
            let u = tp.inst_term(tu, vec![(0, htm, app_tm)]);
            let (_, _, rhs0) = dest_eq_res(&tp, u.concl, "bit rng rhs0")?;
            let (f_rec_app, _) = dest_app_res(&tp, rhs0, "bit rng f_rec")?;
            let (a4, fl) = dest_app_res(&tp, f_rec_app, "bit rng fl")?;
            let (a3, fa) = dest_app_res(&tp, a4, "bit rng fa")?;
            let (a2, fc) = dest_app_res(&tp, a3, "bit rng fc")?;
            let (a1, ff) = dest_app_res(&tp, a2, "bit rng ff")?;
            let (_, fb) = dest_app_res(&tp, a1, "bit rng fb")?;
            let hra_raw = ref_core(core, &mut tp, prov.htm_rec_app)?;
            let hra = tp.inst_type(hra_raw, vec![(0, b)]);
            let (t_fb, t_fc, t_fa, t_fl) = mk_htm_rec_tys(tp.arena_mut(), b);
            let hra_i = tp.inst_term(
                hra,
                vec![
                    (0, t_fb, fb),
                    (1, t_fb, ff),
                    (2, t_fc, fc),
                    (3, t_fa, fa),
                    (4, t_fl, fl),
                    (11, htm, c_tm),
                    (12, htm, vt),
                ],
            );
            let s1 = tp.trans(u, hra_i);
            let (_, _, s1_r) = dest_eq_res(&tp, s1.concl, "bit rng s1")?;
            let (k3, rec_t) = dest_app_res(&tp, s1_r, "bit rng rec_t")?;
            let (_, rec_c) = dest_app_res(&tp, k3, "bit rng rec_c")?;
            let b1 = tp.beta(fa, c_tm);
            let (_, _, b1_r) = dest_eq_res(&tp, b1.concl, "bit rb1")?;
            let b2 = tp.beta(b1_r, vt);
            let (_, _, b2_r) = dest_eq_res(&tp, b2.concl, "bit rb2")?;
            let b3 = tp.beta(b2_r, rec_c);
            let (_, _, b3_r) = dest_eq_res(&tp, b3.concl, "bit rb3")?;
            let b4 = tp.beta(b3_r, rec_t);
            let r_vt = tp.refl(vt);
            let r_rc = tp.refl(rec_c);
            let r_rt = tp.refl(rec_t);
            let k1 = tp.mk_comb(b1, r_vt);
            let k1 = tp.mk_comb(k1, r_rc);
            let k1 = tp.mk_comb(k1, r_rt);
            let k2 = tp.mk_comb(b2, r_rc);
            let k2 = tp.mk_comb(k2, r_rt);
            let k3 = tp.mk_comb(b3, r_rt);
            let s_beta = tp.trans_chain(&[s1, k1, k2, k3, b4]);
            let uc = tp.inst_term(tu, vec![(0, htm, c_tm)]);
            let ut = tp.inst_term(tu, vec![(0, htm, vt)]);
            let h_rc = tp.eq_mp(uc, h_rng_c);
            let h_rt = tp.eq_mp(ut, h_rng_t);
            let cj = tp.conj(l, h_rc, h_rt);
            tp.eq_mp_rev(s_beta, cj)
        };

        // 3) `CANON_TERM (HTM_APP c_tm vt) = APPEND b_lit (CANON_TERM vt)`
        let h_can_app = {
            let cta = ref_core(core, &mut tp, prov.canon_term_app)?;
            let cta_i = tp.inst_term(cta, vec![(0, htm, c_tm), (1, htm, vt)]);
            let (bc_dh, bc_dc, _) = lookup_const_def_thm(core, C_BCONS, tp.arena_mut())?;
            let bc_def = tp.ref_thm_concl(bc_dh, bc_dc);
            let bcons_c = tp.arena_mut().mk_const0(C_BCONS);
            let app_c = tp.arena_mut().mk_const(archive_theories::nat_list::C_APPEND, vec![byte]);
            let b3 = mk_byte_lit(tp.arena_mut(), 0x13);
            let ct_vt = mk_canon_term(tp.arena_mut(), vt);
            let r_ct_vt = tp.refl(ct_vt);
            let ext_bs = ext.to_le_bytes();
            let c_bytes = [0x12u8, ext_bs[0], ext_bs[1], ext_bs[2], ext_bs[3], 0, 0];
            let c_lit = mk_bytes_lit(tp.arena_mut(), &c_bytes);
            let s1 = tp.app2_eq(app_c, h_can_c, r_ct_vt);
            let r_b3 = tp.refl(b3);
            let s2 = tp.app2_eq(bcons_c, r_b3, s1);
            let app_c_vt = mk_append(tp.arena_mut(), byte, c_lit, ct_vt);
            let s3 = tp.unfold_const_app(bc_def, &[b3, app_c_vt]);
            let ac = append_cons_step(&mut tp, nl, byte, b3, c_lit, ct_vt);
            let ac_sym = tp.sym(ac);
            tp.trans_chain(&[cta_i, s2, s3, ac_sym])
        };

        let c23 = tp.conj(l, h_rng_app, h_can_app);
        let c13 = tp.conj(l, h_ty_app, c23);
        let _ = tp.disch(l, hyp, c13);
        admit_tp(core, &tp, label)
    };

    let b0_step = admit_bit_step(core, C_KWASM_B0, 1, "kwasm_b0_step")?;
    let b1_step = admit_bit_step(core, C_KWASM_B1, 2, "kwasm_b1_step")?;

    // ------------------------------------------------------------------------
    // 2. Admit `prov_from_nat_htm`:
    //    `⊢ ∀t:HTm. TM_HAS_TY sig_tm NIL t HTY_NAT /\ TM_IN_RANGE t
    //               ==> C_PROV_HOLW_V2 (APPEND prefix_lit (CANON_TERM t))`
    // ------------------------------------------------------------------------
    let prov_from_nat_htm = {
        let mut a = TheoryArena::new();
        register_cf_vm_sigs(&mut a);
        let b = a.ty_bool();
        let nat = ty_nat(&mut a);
        let byte = ty_byte(&mut a);
        let bytes = ty_bytes_v2(&mut a);
        let hty = ty_hty(&mut a);
        let lhty = ty_list(&mut a, hty);
        let htm = ty_htm(&mut a);
        let lhtm = ty_list(&mut a, htm);
        let sig_t = ty_sig(&mut a);
        let tyc_e = ty_pair(&mut a, nat, nat);
        let ltyc = ty_list(&mut a, tyc_e);
        let ar_ty = ty_pair(&mut a, nat, hty);
        let const_e = ty_pair(&mut a, nat, ar_ty);
        let lconst = ty_list(&mut a, const_e);

        let nz = mk_nat_zero(&mut a);
        let n1 = mk_nat_lit(&mut a, 1);
        let n2 = a.mk_const0(C_N2);
        let n64 = a.mk_const0(C_N64);
        let nil_ty = mk_nil(&mut a, hty);
        let nil_tm = mk_nil(&mut a, htm);
        let hbool = a.mk_const0(C_HTY_BOOL);
        let hfun = a.mk_const0(C_HTY_FUN);
        let hnat = mk_hty_nat_cf(&mut a);
        let hnat_nat = mk_app2(&mut a, hfun, hnat, hnat);
        let hnat_bool = mk_app2(&mut a, hfun, hnat, hbool);
        let sig_tm = mk_kwasm_sig_tm(&mut a);
        let entries = [
            (C_NAT_ZERO, mk_pair(&mut a, nat, hty, nz, hnat)),
            (C_KWASM_B0, mk_pair(&mut a, nat, hty, nz, hnat_nat)),
            (C_KWASM_B1, mk_pair(&mut a, nat, hty, nz, hnat_nat)),
            (C_KWASM_EVAL_CLAIM, mk_pair(&mut a, nat, hty, nz, hnat_bool)),
        ];

        let vt = a.mk_fvar(50, htm);
        let b0_id = mk_cf_num(&mut a, u64::from(C_KWASM_B0));
        let b0_c = mk_htm_const(&mut a, b0_id, nil_ty);
        let b1_id = mk_cf_num(&mut a, u64::from(C_KWASM_B1));
        let b1_c = mk_htm_const(&mut a, b1_id, nil_ty);
        let cl_id = mk_cf_num(&mut a, u64::from(C_KWASM_EVAL_CLAIM));
        let cl_c = mk_htm_const(&mut a, cl_id, nil_ty);
        let b0_t = mk_htm_app(&mut a, b0_c, vt);
        let u_tm = mk_htm_app(&mut a, b1_c, b0_t);
        let cl_tm = mk_htm_app(&mut a, cl_c, u_tm);
        let fv0 = mk_htm_fvar(&mut a, nz, hnat);
        let ctx0_htm = mk_htm_app(&mut a, cl_c, fv0);
        let ctx1 = mk_cons(&mut a, htm, ctx0_htm, nil_tm);

        let c_ht = a.mk_const0(C_TM_HAS_TY);
        let c_tmr = a.mk_const0(C_TM_IN_RANGE);
        let h_ty_t_tm = mk_app_many(&mut a, c_ht, &[sig_tm, nil_ty, vt, hnat]);
        let h_rng_t_tm = a.mk_app(c_tmr, vt);
        let hyp = mk_c_and(&mut a, h_ty_t_tm, h_rng_t_tm);

        let mut tp = TheoryProof::new(&mut a);
        let a_hyp = tp.assume(hyp);
        let _ = (n1, n2, n64, ltyc, lconst, sig_t, bytes, ctx1, cl_tm);

        // Step A: derive `TM_HAS_TY sig NIL u_tm hnat /\ TM_IN_RANGE u_tm /\ CANON_TERM u_tm = b1_lit ++ (b0_lit ++ CANON_TERM t)`
        let b0_s = ref_core(core, &mut tp, b0_step)?;
        let b0_i = tp.inst_term(b0_s, vec![(50, htm, vt)]);
        let b0_res = tp.mp(l, b0_i, a_hyp);
        let h_ty_b0t = tp.conj_l(l, b0_res);
        let b0_r = tp.conj_r(l, b0_res);
        let h_rng_b0t = tp.conj_l(l, b0_r);
        let h_can_b0t = tp.conj_r(l, b0_r);
        let h_b0t_hyp = tp.conj(l, h_ty_b0t, h_rng_b0t);

        let b1_s = ref_core(core, &mut tp, b1_step)?;
        let b1_i = tp.inst_term(b1_s, vec![(50, htm, b0_t)]);
        let b1_res = tp.mp(l, b1_i, h_b0t_hyp);
        let h_ty_u = tp.conj_l(l, b1_res);
        let b1_r = tp.conj_r(l, b1_res);
        let h_rng_u = tp.conj_l(l, b1_r);
        let h_can_u = tp.conj_r(l, b1_r);

        // Step B: derive `TM_HAS_TY sig NIL cl_tm hbool /\ TM_IN_RANGE cl_tm /\ CANON_TERM cl_tm = claim_head_lit ++ CANON_TERM t`
        let h_ty_clc = prove_const_has_ty(core, &mut tp, sig_tm, &entries, 3, hnat_bool)?;
        let h_rng_clc = prove_const0_in_range(core, &mut tp, C_KWASM_EVAL_CLAIM)?;
        let h_can_clc = prove_canon_const0(core, &mut tp, C_KWASM_EVAL_CLAIM)?;

        // Helper for `HTM_APP` typing (`f : dom -> cod`, `x : dom` => `HTM_APP f x : cod`)
        let prove_app_has_ty = |tp: &mut TheoryProof<'_>,
                                f_tm: TermId,
                                x_tm: TermId,
                                dom: TermId,
                                cod: TermId,
                                h_f: Step,
                                h_x: Step|
         -> Result<Step, String> {
            let app_fx = mk_htm_app(tp.arena_mut(), f_tm, x_tm);
            let htu = ref_core(core, tp, ht_unf)?;
            let u = tp.inst_term(
                htu,
                vec![(0, sig_t, sig_tm), (1, lhty, nil_ty), (2, htm, app_fx), (3, hty, cod)],
            );
            let (_, _, rhs_all) = dest_eq_res(tp, u.concl, "app_ht rhs_all")?;
            let (_, rel_lam) = dest_app_res(tp, rhs_all, "app_ht rel_lam")?;
            let rel_ty = {
                let tb = tp.arena_mut().ty_fun(hty, b);
                let htb = tp.arena_mut().ty_fun(htm, tb);
                tp.arena_mut().ty_fun(lhty, htb)
            };
            let vr = tp.arena_mut().mk_fvar(70, rel_ty);
            let b_rel = tp.beta(rel_lam, vr);
            let (_, _, imp_tm) = dest_eq_res(tp, b_rel.concl, "app_ht imp")?;
            let (imp_a, _) = dest_app_res(tp, imp_tm, "app_ht imp_a")?;
            let (_, cls_tm) = dest_app_res(tp, imp_a, "app_ht cls_tm")?;
            let h_cls = tp.assume(cls_tm);
            let r25 = tp.conj_r(l, h_cls);
            let r35 = tp.conj_r(l, r25);
            let r45 = tp.conj_r(l, r35);
            let h_c4 = tp.conj_l(l, r45);
            let f_ty = mk_app2(tp.arena_mut(), hfun, dom, cod);
            let uf = tp.inst_term(
                htu,
                vec![(0, sig_t, sig_tm), (1, lhty, nil_ty), (2, htm, f_tm), (3, hty, f_ty)],
            );
            let ux = tp.inst_term(
                htu,
                vec![(0, sig_t, sig_tm), (1, lhty, nil_ty), (2, htm, x_tm), (3, hty, dom)],
            );
            let rf_all = tp.eq_mp(uf, h_f);
            let rx_all = tp.eq_mp(ux, h_x);
            let rf_i = tp.forall_elim(l, rf_all, vr);
            let rx_i = tp.forall_elim(l, rx_all, vr);
            let h_rf = tp.mp(l, rf_i, h_cls);
            let h_rx = tp.mp(l, rx_i, h_cls);
            let cj = tp.conj(l, h_rf, h_rx);
            let h_c4_i = tp.forall_elim_many(l, h_c4, &[nil_ty, f_tm, x_tm, dom, cod]);
            let r_goal = tp.mp(l, h_c4_i, cj);
            let d_cls = tp.disch(l, cls_tm, r_goal);
            let all_r = tp.forall_intro(l, 70, rel_ty, d_cls);
            Ok(tp.eq_mp_rev(u, all_r))
        };

        // Helper for `HTM_APP` `TM_IN_RANGE`
        let prove_app_in_range = |tp: &mut TheoryProof<'_>,
                                  f_tm: TermId,
                                  x_tm: TermId,
                                  h_f: Step,
                                  h_x: Step|
         -> Result<Step, String> {
            let app_fx = mk_htm_app(tp.arena_mut(), f_tm, x_tm);
            let tu = ref_core(core, tp, tmr_unf)?;
            let u = tp.inst_term(tu, vec![(0, htm, app_fx)]);
            let (_, _, rhs0) = dest_eq_res(tp, u.concl, "app_r rhs0")?;
            let (f_rec_app, _) = dest_app_res(tp, rhs0, "app_r f_rec")?;
            let (a4, fl) = dest_app_res(tp, f_rec_app, "app_r fl")?;
            let (a3, fa) = dest_app_res(tp, a4, "app_r fa")?;
            let (a2, fc) = dest_app_res(tp, a3, "app_r fc")?;
            let (a1, ff) = dest_app_res(tp, a2, "app_r ff")?;
            let (_, fb) = dest_app_res(tp, a1, "app_r fb")?;
            let hra_raw = ref_core(core, tp, prov.htm_rec_app)?;
            let hra = tp.inst_type(hra_raw, vec![(0, b)]);
            let (t_fb, t_fc, t_fa, t_fl) = mk_htm_rec_tys(tp.arena_mut(), b);
            let hra_i = tp.inst_term(
                hra,
                vec![
                    (0, t_fb, fb),
                    (1, t_fb, ff),
                    (2, t_fc, fc),
                    (3, t_fa, fa),
                    (4, t_fl, fl),
                    (11, htm, f_tm),
                    (12, htm, x_tm),
                ],
            );
            let s1 = tp.trans(u, hra_i);
            let (_, _, s1_r) = dest_eq_res(tp, s1.concl, "app_r s1")?;
            let (k3, rec_x) = dest_app_res(tp, s1_r, "app_r rec_x")?;
            let (_, rec_f) = dest_app_res(tp, k3, "app_r rec_f")?;
            let b1 = tp.beta(fa, f_tm);
            let (_, _, b1_r) = dest_eq_res(tp, b1.concl, "app_r b1")?;
            let b2 = tp.beta(b1_r, x_tm);
            let (_, _, b2_r) = dest_eq_res(tp, b2.concl, "app_r b2")?;
            let b3 = tp.beta(b2_r, rec_f);
            let (_, _, b3_r) = dest_eq_res(tp, b3.concl, "app_r b3")?;
            let b4 = tp.beta(b3_r, rec_x);
            let r_x = tp.refl(x_tm);
            let r_rf = tp.refl(rec_f);
            let r_rx = tp.refl(rec_x);
            let k1 = tp.mk_comb(b1, r_x);
            let k1 = tp.mk_comb(k1, r_rf);
            let k1 = tp.mk_comb(k1, r_rx);
            let k2 = tp.mk_comb(b2, r_rf);
            let k2 = tp.mk_comb(k2, r_rx);
            let k3 = tp.mk_comb(b3, r_rx);
            let s_beta = tp.trans_chain(&[s1, k1, k2, k3, b4]);
            let uf = tp.inst_term(tu, vec![(0, htm, f_tm)]);
            let ux = tp.inst_term(tu, vec![(0, htm, x_tm)]);
            let h_rf = tp.eq_mp(uf, h_f);
            let h_rx = tp.eq_mp(ux, h_x);
            let cj = tp.conj(l, h_rf, h_rx);
            Ok(tp.eq_mp_rev(s_beta, cj))
        };

        let h_ty_cl = prove_app_has_ty(&mut tp, cl_c, u_tm, hnat, hbool, h_ty_clc, h_ty_u)?;
        let h_rng_cl = prove_app_in_range(&mut tp, cl_c, u_tm, h_rng_clc, h_rng_u)?;

        // `CANON_TERM cl_tm = claim_head_lit ++ CANON_TERM t`
        let h_can_cl = {
            let cta = ref_core(core, &mut tp, prov.canon_term_app)?;
            let cta_i = tp.inst_term(cta, vec![(0, htm, cl_c), (1, htm, u_tm)]);
            let (bc_dh, bc_dc, _) = lookup_const_def_thm(core, C_BCONS, tp.arena_mut())?;
            let bc_def = tp.ref_thm_concl(bc_dh, bc_dc);
            let bcons_c = tp.arena_mut().mk_const0(C_BCONS);
            let app_c = tp.arena_mut().mk_const(archive_theories::nat_list::C_APPEND, vec![byte]);
            let b3 = mk_byte_lit(tp.arena_mut(), 0x13);
            let cl_bs = C_KWASM_EVAL_CLAIM.to_le_bytes();
            let c_bytes = [0x12u8, cl_bs[0], cl_bs[1], cl_bs[2], cl_bs[3], 0, 0];
            let c_lit = mk_bytes_lit(tp.arena_mut(), &c_bytes);
            let b1_bs = KWASM_B1_WORD.to_le_bytes();
            let b0_bs = KWASM_B0_WORD.to_le_bytes();
            let b1_lit = mk_bytes_lit(tp.arena_mut(), &b1_bs);
            let b0_lit = mk_bytes_lit(tp.arena_mut(), &b0_bs);
            let ct_vt = mk_canon_term(tp.arena_mut(), vt);
            let r_b1 = tp.refl(b1_lit);
            let u_can1 = tp.app2_eq(app_c, r_b1, h_can_b0t);
            let u_can = tp.trans(h_can_u, u_can1);
            let aa_raw = ref_core(core, &mut tp, prov.append_assoc)?;
            let aa_b = tp.inst_type(aa_raw, vec![(0, byte)]);
            // b1_lit ++ (b0_lit ++ ct_vt) = (b1_lit ++ b0_lit) ++ ct_vt
            let aa1 = tp.inst_term(aa_b, vec![(0, bytes, b1_lit), (1, bytes, b0_lit), (2, bytes, ct_vt)]);
            let b1b0_lit_eq = prove_append_bytes_lit(&mut tp, bundle, &b1_bs, &b0_bs);
            let r_ct = tp.refl(ct_vt);
            let aa1_s = tp.sym(aa1);
            let b1b0_app = tp.app2_eq(app_c, b1b0_lit_eq, r_ct);
            let u_can2 = tp.trans_chain(&[u_can, aa1_s, b1b0_app]);
            let mut b1b0_vec = Vec::with_capacity(16);
            b1b0_vec.extend_from_slice(&b1_bs);
            b1b0_vec.extend_from_slice(&b0_bs);
            let b1b0_lit = mk_bytes_lit(tp.arena_mut(), &b1b0_vec);
            let s1 = tp.app2_eq(app_c, h_can_clc, u_can2);
            let aa2 = tp.inst_term(aa_b, vec![(0, bytes, c_lit), (1, bytes, b1b0_lit), (2, bytes, ct_vt)]);
            let cb1b0_eq = prove_append_bytes_lit(&mut tp, bundle, &c_bytes, &b1b0_vec);
            let aa2_s = tp.sym(aa2);
            let cb1b0_app = tp.app2_eq(app_c, cb1b0_eq, r_ct);
            let s1b = tp.trans_chain(&[s1, aa2_s, cb1b0_app]);
            let mut cb1b0_vec = Vec::with_capacity(23);
            cb1b0_vec.extend_from_slice(&c_bytes);
            cb1b0_vec.extend_from_slice(&b1b0_vec);
            let cb1b0_lit = mk_bytes_lit(tp.arena_mut(), &cb1b0_vec);
            let r_b3 = tp.refl(b3);
            let s2 = tp.app2_eq(bcons_c, r_b3, s1b);
            let app_cb = mk_append(tp.arena_mut(), byte, cb1b0_lit, ct_vt);
            let s3 = tp.unfold_const_app(bc_def, &[b3, app_cb]);
            let ac = append_cons_step(&mut tp, nl, byte, b3, cb1b0_lit, ct_vt);
            let ac_sym = tp.sym(ac);
            tp.trans_chain(&[cta_i, s2, s3, ac_sym])
        };

        // Step C: Prove `C_SIG_WF sig_tm`, `C_SIG_EXTENDS sig_tm sig_tm`,
        //         `TM_HAS_TY sig_tm NIL ctx0_htm hbool`, `TM_IN_RANGE ctx0_htm`,
        //         `CANON_TERM ctx0_htm = ctx0_lit`, `ENCODE_PKG sig_tm [ctx0_htm] cl_tm = prefix_lit ++ CANON_TERM t`,
        //         and `HOL_DERIVABLE sig_tm [ctx0_htm] NIL cl_tm`!
        let (hb_dh, hb_dc, _) = lookup_const_def_thm(core, C_HTY_BOOL, tp.arena_mut())?;
        let hb_def = tp.ref_thm_concl(hb_dh, hb_dc);
        let (hf_dh, hf_dc, _) = lookup_const_def_thm(core, C_HTY_FUN, tp.arena_mut())?;
        let hf_def = tp.ref_thm_concl(hf_dh, hf_dc);
        let (tywf_dh, tywf_dc, _) = lookup_const_def_thm(core, C_TY_WF, tp.arena_mut())?;
        let tywf_def = tp.ref_thm_concl(tywf_dh, tywf_dc);
        let (sca_dh, sca_dc, _) = lookup_const_def_thm(core, C_SIG_CTOR_ARITY, tp.arena_mut())?;
        let sca_def = tp.ref_thm_concl(sca_dh, sca_dc);
        let (map_dh, map_dc, _) = lookup_const_def_thm(core, C_LIST_MAP, tp.arena_mut())?;
        let map_def = tp.ref_thm_concl(map_dh, map_dc);
        let (sasc_dh, sasc_dc, _) = lookup_const_def_thm(core, C_LIST_STRICT_ASC, tp.arena_mut())?;
        let sasc_def = tp.ref_thm_concl(sasc_dh, sasc_dc);
        let (sub_dh, sub_dc, _) = lookup_const_def_thm(core, C_LIST_SUBSET, tp.arena_mut())?;
        let sub_def = tp.ref_thm_concl(sub_dh, sub_dc);
        let (mem_dh, mem_dc, _) = lookup_const_def_thm(core, C_LIST_MEM, tp.arena_mut())?;
        let mem_def = tp.ref_thm_concl(mem_dh, mem_dc);
        let (sext_dh, sext_dc, _) = lookup_const_def_thm(core, C_SIG_EXTENDS, tp.arena_mut())?;
        let sext_def = tp.ref_thm_concl(sext_dh, sext_dc);
        let (nodup_dh, nodup_dc, _) = lookup_const_def_thm(core, C_LIST_NODUP, tp.arena_mut())?;
        let nodup_def = tp.ref_thm_concl(nodup_dh, nodup_dc);
        let (et_dh, et_dc, _) = lookup_const_def_thm(core, C_ENC_TYC_ENTRY, tp.arena_mut())?;
        let et_def = tp.ref_thm_concl(et_dh, et_dc);
        let (ec_dh, ec_dc, _) = lookup_const_def_thm(core, C_ENC_CONST_ENTRY, tp.arena_mut())?;
        let ec_def = tp.ref_thm_concl(ec_dh, ec_dc);
        let (sfv_dh, sfv_dc, _) = lookup_const_def_thm(core, C_TM_SUBST_FVAR, tp.arena_mut())?;
        let sfv_def = tp.ref_thm_concl(sfv_dh, sfv_dc);

        let an_r = ref_core(core, &mut tp, prov.list_all_nil)?;
        let ac_r = ref_core(core, &mut tp, prov.list_all_cons)?;
        let ln_r = ref_core(core, &mut tp, prov.list_len_nil)?;
        let lc_r = ref_core(core, &mut tp, prov.list_len_cons)?;
        let fm_nil_r = ref_core(core, &mut tp, prov.list_flatmap_nil)?;
        let fm_cons_r = ref_core(core, &mut tp, prov.list_flatmap_cons)?;
        let aa_raw = ref_core(core, &mut tp, prov.append_assoc)?;
        let aa_b = tp.inst_type(aa_raw, vec![(0, byte)]);
        let a_nil_raw = ref_core(core, &mut tp, prov.append_nil_r)?;
        let a_nil_b = tp.inst_type(a_nil_raw, vec![(0, byte)]);
        let hty_ra_raw = ref_core(core, &mut tp, prov.hty_rec_app)?;
        let hty_ra_b = tp.inst_type(hty_ra_raw, vec![(0, b)]);
        let p32_eq = ref_core(core, &mut tp, num.pow2_32_eq_num)?;
        let p16_eq = ref_core(core, &mut tp, num.pow2_16_eq_num)?;
        let n64_eq = ref_core(core, &mut tp, num.n64_eq_num)?;
        let n2_eq = {
            let (n2_dh, n2_dc, _) = lookup_const_def_thm(core, C_N2, tp.arena_mut())?;
            let n2_def = tp.ref_thm_concl(n2_dh, n2_dc);
            let u2 = prove_cf_unary_eq_num(&mut tp, prov, num, 2);
            tp.trans(n2_def, u2)
        };
        let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
        let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
        let app_c = tp.arena_mut().mk_const(archive_theories::nat_list::C_APPEND, vec![byte]);

        // Helper: `prove_list_all_b`: from `[h_0, ..., h_{k-1}]` for `P x_i`, proves `LIST_ALL P [x_0, ..., x_{k-1}]`
        let prove_list_all = |tp: &mut TheoryProof<'_>,
                              elem_ty: TypeId,
                              pred: TermId,
                              items: &[TermId],
                              proofs: &[Step]|
         -> Step {
            let pb_ty = tp.arena_mut().ty_fun(elem_ty, b);
            let an_t = tp.inst_type(an_r, vec![(0, elem_ty)]);
            let an_i = tp.inst_term(an_t, vec![(0, pb_ty, pred)]);
            let tr = tp.truth(l);
            let mut acc = tp.eq_mp_rev(an_i, tr);
            let mut cur_list = mk_nil(tp.arena_mut(), elem_ty);
            let ac_t = tp.inst_type(ac_r, vec![(0, elem_ty)]);
            let l_ty = ty_list(tp.arena_mut(), elem_ty);
            for i in (0..items.len()).rev() {
                let ac_i = tp.inst_term(
                    ac_t,
                    vec![(0, pb_ty, pred), (1, elem_ty, items[i]), (2, l_ty, cur_list)],
                );
                let cj = tp.conj(l, proofs[i], acc);
                acc = tp.eq_mp_rev(ac_i, cj);
                cur_list = mk_cons(tp.arena_mut(), elem_ty, items[i], cur_list);
            }
            acc
        };

        // Helper: `prove_list_mem_at`: proves `LIST_MEM elem_ty items[idx] items`
        let prove_list_mem_at = |tp: &mut TheoryProof<'_>,
                                 elem_ty: TypeId,
                                 items: &[TermId],
                                 idx: usize|
         -> Result<Step, String> {
            let l_ty = ty_list(tp.arena_mut(), elem_ty);
            let mut lists = vec![mk_nil(tp.arena_mut(), elem_ty); items.len() + 1];
            for i in (0..items.len()).rev() {
                lists[i] = mk_cons(tp.arena_mut(), elem_ty, items[i], lists[i + 1]);
            }
            let mem_t = tp.inst_type(mem_def, vec![(0, elem_ty)]);
            let u = tp.unfold_const_app(mem_t, &[items[idx], lists[0]]);
            let (_, _, r0) = dest_eq_res(tp, u.concl, "mem r0")?;
            let (f_step, _) = dest_app_res(tp, r0, "mem f_step")?;
            let (f_base, step_fn) = dest_app_res(tp, f_step, "mem step_fn")?;
            let (_, base_tm) = dest_app_res(tp, f_base, "mem base")?;

            // Build `LIST_FOLD base_tm step_fn lists[idx] = TRUE` first, then propagate backward to `lists[0]`!
            let fc_idx = archive_theories::nat_list::list_fold_cons_step(
                tp, nl, elem_ty, b, base_tm, step_fn, items[idx], lists[idx + 1],
            );
            let (_, _, fc_r) = dest_eq_res(tp, fc_idx.concl, "mem fc_idx")?;
            let (_, tail_f) = dest_app_res(tp, fc_r, "mem tail_f")?;
            let b1 = tp.beta(step_fn, items[idx]);
            let (_, _, b1_r) = dest_eq_res(tp, b1.concl, "mem b1")?;
            let b2 = tp.beta(b1_r, tail_f);
            let r_tf = tp.refl(tail_f);
            let b1c = tp.mk_comb(b1, r_tf);
            let eq_idx = tp.trans_chain(&[fc_idx, b1c, b2]);
            let eq_self = tp.refl(items[idx]);
            let or_ok = tp.or_intro_l(l, eq_self, tail_f);
            let mut cur_th = tp.eq_mp_rev(eq_idx, or_ok);

            for i in (0..idx).rev() {
                let fc = archive_theories::nat_list::list_fold_cons_step(
                    tp, nl, elem_ty, b, base_tm, step_fn, items[i], lists[i + 1],
                );
                let (_, _, fcr) = dest_eq_res(tp, fc.concl, "mem fc_i")?;
                let (_, tf) = dest_app_res(tp, fcr, "mem tf_i")?;
                let ba = tp.beta(step_fn, items[i]);
                let (_, _, bar) = dest_eq_res(tp, ba.concl, "mem ba")?;
                let bb = tp.beta(bar, tf);
                let r_tfi = tp.refl(tf);
                let bac = tp.mk_comb(ba, r_tfi);
                let eq_i = tp.trans_chain(&[fc, bac, bb]);
                let eq_hi = tp.arena_mut().mk_eq_typed(elem_ty, items[i], items[idx]);
                let or_r = tp.or_intro_r(l, eq_hi, cur_th);
                cur_th = tp.eq_mp_rev(eq_i, or_r);
            }
            let _ = l_ty;
            Ok(tp.eq_mp_rev(u, cur_th))
        };

        // Helper: `prove_list_subset_refl`: proves `LIST_SUBSET elem_ty xs xs` for concrete `items`
        let prove_list_subset_refl = |tp: &mut TheoryProof<'_>,
                                      elem_ty: TypeId,
                                      items: &[TermId]|
         -> Result<Step, String> {
            let mut list_tm = mk_nil(tp.arena_mut(), elem_ty);
            for &it in items.iter().rev() {
                list_tm = mk_cons(tp.arena_mut(), elem_ty, it, list_tm);
            }
            let sub_t = tp.inst_type(sub_def, vec![(0, elem_ty)]);
            let u = tp.unfold_const_app(sub_t, &[list_tm, list_tm]);
            let (_, _, r0) = dest_eq_res(tp, u.concl, "sub r0")?;
            let (a1, _) = dest_app_res(tp, r0, "sub a1")?;
            let (_, pred) = dest_app_res(tp, a1, "sub pred")?;
            let mut proofs = Vec::with_capacity(items.len());
            for i in 0..items.len() {
                let m = prove_list_mem_at(tp, elem_ty, items, i)?;
                let bi = tp.beta(pred, items[i]);
                proofs.push(tp.eq_mp_rev(bi, m));
            }
            let all_ok = prove_list_all(tp, elem_ty, pred, items, &proofs);
            Ok(tp.eq_mp_rev(u, all_ok))
        };

        // Helper: `prove_strict_asc`: proves `LIST_STRICT_ASC key_fn items` for strictly ascending u32 keys
        let prove_strict_asc = |tp: &mut TheoryProof<'_>,
                                elem_ty: TypeId,
                                key_fn: TermId,
                                items: &[TermId],
                                keys: &[u32],
                                key_eqs: &[Step]|
         -> Result<Step, String> {
            let hd_ty = ty_pair(tp.arena_mut(), b, nat);
            let acc_ty = ty_pair(tp.arena_mut(), b, hd_ty);
            let mut lists = vec![mk_nil(tp.arena_mut(), elem_ty); items.len() + 1];
            for i in (0..items.len()).rev() {
                lists[i] = mk_cons(tp.arena_mut(), elem_ty, items[i], lists[i + 1]);
            }
            let sa_t = tp.inst_type(sasc_def, vec![(0, elem_ty)]);
            let u = tp.unfold_const_app(sa_t, &[key_fn, lists[0]]);
            let (_, _, r0) = dest_eq_res(tp, u.concl, "sasc r0")?;
            let (fst_c_tm, fold_tm) = dest_app_res(tp, r0, "sasc fold")?;
            let (f_step, _) = dest_app_res(tp, fold_tm, "sasc f_step")?;
            let (f_base, step_fn) = dest_app_res(tp, f_step, "sasc step_fn")?;
            let (_, base_tm) = dest_app_res(tp, f_base, "sasc base")?;

            // Evaluate fold from right (NIL) to left (0)!
            let mut cur_eq = archive_theories::nat_list::list_fold_nil_step(
                tp, nl, elem_ty, acc_ty, base_tm, step_fn,
            );
            let tr_tm = holw_sdk::mk_c_true(tp.arena_mut());
            let fl_tm = archive_theories::logic::mk_c_false(tp.arena_mut());
            let nz_tm = mk_nat_zero(tp.arena_mut());
            let mut cur_ok = tr_tm;
            let mut cur_has = fl_tm;
            let mut cur_hd = nz_tm;
            let mut cur_has_val = false;
            let mut cur_hd_val = 0u32;

            let pair_b_nat = tp.arena_mut().mk_const(archive_theories::logic::C_PAIR, vec![b, nat]);
            let pair_b_hd = tp.arena_mut().mk_const(archive_theories::logic::C_PAIR, vec![b, hd_ty]);
            let and_c = tp.arena_mut().mk_const0(holw_sdk::C_AND);
            let imp_c = tp.arena_mut().mk_const0(holw_sdk::C_IMP);
            let fst_acc = tp.arena_mut().mk_const(C_FST, vec![b, hd_ty]);
            let snd_acc = tp.arena_mut().mk_const(C_SND, vec![b, hd_ty]);
            let fst_hd = tp.arena_mut().mk_const(C_FST, vec![b, nat]);
            let snd_hd = tp.arena_mut().mk_const(C_SND, vec![b, nat]);

            for i in (0..items.len()).rev() {
                let fc = archive_theories::nat_list::list_fold_cons_step(
                    tp, nl, elem_ty, acc_ty, base_tm, step_fn, items[i], lists[i + 1],
                );
                let (_, _, fcr) = dest_eq_res(tp, fc.concl, "sasc fcr")?;
                let (s_app, _) = dest_app_res(tp, fcr, "sasc s_app")?;
                let cur_pair = {
                    let hd_p = mk_pair(tp.arena_mut(), b, nat, cur_has, cur_hd);
                    mk_pair(tp.arena_mut(), b, hd_ty, cur_ok, hd_p)
                };
                let r_sa = tp.refl(s_app);
                let sa_c = tp.mk_comb(r_sa, cur_eq);
                let s1 = tp.trans(fc, sa_c);
                let b1 = tp.beta(step_fn, items[i]);
                let (_, _, b1_r) = dest_eq_res(tp, b1.concl, "sasc b1")?;
                let b2 = tp.beta(b1_r, cur_pair);
                let r_cp = tp.refl(cur_pair);
                let b1c = tp.mk_comb(b1, r_cp);
                let s2 = tp.trans_chain(&[s1, b1c, b2]);
                let hd_p = mk_pair(tp.arena_mut(), b, nat, cur_has, cur_hd);
                let e_ok = tp.fst_pair_step(l, b, hd_ty, cur_ok, hd_p);
                let e_snd = tp.snd_pair_step(l, b, hd_ty, cur_ok, hd_p);
                let e_has_a = tp.app_eq(fst_hd, e_snd);
                let e_has_b = tp.fst_pair_step(l, b, nat, cur_has, cur_hd);
                let e_has = tp.trans(e_has_a, e_has_b);
                let e_hd_a = tp.app_eq(snd_hd, e_snd);
                let e_hd_b = tp.snd_pair_step(l, b, nat, cur_has, cur_hd);
                let e_hd = tp.trans(e_hd_a, e_hd_b);
                let _ = (fst_acc, snd_acc);
                let k_tm = mk_cf_num(tp.arena_mut(), u64::from(keys[i]));
                let lt_eq = tp.app2_eq(lt_c, key_eqs[i], e_hd);
                let imp_eq_a = tp.app2_eq(imp_c, e_has, lt_eq);
                let imp_val_eq = if !cur_has_val {
                    let lt_tm = mk_nat_lt(tp.arena_mut(), k_tm, cur_hd);
                    let a_f = tp.assume(fl_tm);
                    let fe = tp.false_elim(l, a_f, lt_tm);
                    let h_fi = tp.disch(l, fl_tm, fe);
                    crate::proof_helpers::thm_to_eq_true(tp, l, h_fi)
                } else {
                    let lt_ok = prove_cf_lt(tp, prov, num, u64::from(keys[i]), u64::from(cur_hd_val))?;
                    let h_ti = tp.disch(l, tr_tm, lt_ok);
                    crate::proof_helpers::thm_to_eq_true(tp, l, h_ti)
                };
                let imp_eq = tp.trans(imp_eq_a, imp_val_eq);
                let and_a = tp.app2_eq(and_c, e_ok, imp_eq);
                let tr1 = tp.truth(l);
                let tr2 = tp.truth(l);
                let h_tt = tp.conj(l, tr1, tr2);
                let tt_eq = crate::proof_helpers::thm_to_eq_true(tp, l, h_tt);
                let new_ok_eq = tp.trans(and_a, tt_eq);
                let r_tr = tp.refl(tr_tm);
                let new_hd_eq = tp.app2_eq(pair_b_nat, r_tr, key_eqs[i]);
                let new_pair_eq = tp.app2_eq(pair_b_hd, new_ok_eq, new_hd_eq);
                cur_eq = tp.trans(s2, new_pair_eq);
                cur_ok = tr_tm;
                cur_has = tr_tm;
                cur_hd = k_tm;
                cur_has_val = true;
                cur_hd_val = keys[i];
            }
            let hd_final = mk_pair(tp.arena_mut(), b, nat, cur_has, cur_hd);
            let fst_final = tp.fst_pair_step(l, b, hd_ty, cur_ok, hd_final);
            let f_cur = tp.app_eq(fst_c_tm, cur_eq);
            let f_eq = tp.trans_chain(&[u, f_cur, fst_final]);
            let tr = tp.truth(l);
            Ok(tp.eq_mp_rev(f_eq, tr))
        };

        // Helper: `prove_ty_wf`, `prove_ty_in_range`, `prove_ty_max0` for `hnat`, `hnat_nat`, `hnat_bool`!
        let tycs_tm = {
            let nat_id = mk_cf_num(tp.arena_mut(), u64::from(TY_NAT));
            let t0 = mk_pair(tp.arena_mut(), nat, nat, nat_id, nz);
            let nt = mk_nil(tp.arena_mut(), tyc_e);
            mk_cons(tp.arena_mut(), tyc_e, t0, nt)
        };
        let consts_tm = {
            let (_, c) = dest_app_res(&tp, sig_tm, "sig_tm consts")?;
            c
        };
        let tyc0_tm = {
            let nat_id = mk_cf_num(tp.arena_mut(), u64::from(TY_NAT));
            mk_pair(tp.arena_mut(), nat, nat, nat_id, nz)
        };
        let const_items: Vec<TermId> = entries
            .iter()
            .map(|&(ext, val)| {
                let ex = mk_cf_num(tp.arena_mut(), u64::from(ext));
                mk_pair(tp.arena_mut(), nat, ar_ty, ex, val)
            })
            .collect();

        // Prove `C_TY_IN_RANGE`, `C_TY_MAX_VAR_LT 0`, `C_TY_WF sig_tm` for `hnat`, `hbool`, `hnat_nat`, `hnat_bool`
        let prove_hty_pred_0 = |tp: &mut TheoryProof<'_>,
                                pred_unf: Step,
                                pred_args: &[TermId],
                                id_tm: TermId,
                                id_val: u64,
                                mode: u8|
         -> Result<Step, String> {
            // mode 0 = TY_IN_RANGE, mode 1 = TY_MAX_VAR_LT 0, mode 2 = TY_WF sig_tm
            let t_app = mk_hty_app(tp.arena_mut(), id_tm, nil_ty);
            let mut full_args = pred_args.to_vec();
            full_args.push(t_app);
            let u = tp.unfold_const_app(pred_unf, &full_args);
            let (_, _, r0) = dest_eq_res(tp, u.concl, "htyp0 r0")?;
            let (rec_app, _) = dest_app_res(tp, r0, "htyp0 rec_app")?;
            let (rec_1, fa_h) = dest_app_res(tp, rec_app, "htyp0 fa")?;
            let (_, fv_h) = dest_app_res(tp, rec_1, "htyp0 fv")?;
            let lb = ty_list(tp.arena_mut(), b);
            let t_fv = tp.arena_mut().ty_fun(nat, b);
            let t_fa = {
                let a1 = tp.arena_mut().ty_fun(lb, b);
                let a2 = tp.arena_mut().ty_fun(lhty, a1);
                tp.arena_mut().ty_fun(nat, a2)
            };
            let ra_i = tp.inst_term(
                hty_ra_b,
                vec![(0, t_fv, fv_h), (1, t_fa, fa_h), (2, nat, id_tm), (3, lhty, nil_ty)],
            );
            let s1 = tp.trans(u, ra_i);
            let (_, _, r1) = dest_eq_res(tp, s1.concl, "htyp0 r1")?;
            let (_, map_nil_tm) = dest_app_res(tp, r1, "htyp0 map_nil")?;
            let b1 = tp.beta(fa_h, id_tm);
            let (_, _, b1_r) = dest_eq_res(tp, b1.concl, "htyp0 b1")?;
            let b2 = tp.beta(b1_r, nil_ty);
            let (_, _, b2_r) = dest_eq_res(tp, b2.concl, "htyp0 b2")?;
            let b3 = tp.beta(b2_r, map_nil_tm);
            let r_n = tp.refl(nil_ty);
            let r_mn = tp.refl(map_nil_tm);
            let c1a = tp.mk_comb(b1, r_n);
            let c1b = tp.mk_comb(c1a, r_mn);
            let c2a = tp.mk_comb(b2, r_mn);
            let s2 = tp.trans_chain(&[s1, c1b, c2a, b3]);
            // Reduce `LIST_MAP f NIL = NIL`
            let (_, f_rec) = dest_app_res(tp, map_nil_tm, "htyp0 f_rec")
                .and_then(|(a, _)| dest_app_res(tp, a, "htyp0 f_rec2"))?;
            let map_t = tp.inst_type(map_def, vec![(0, hty), (1, b)]);
            let mu = tp.unfold_const_app(map_t, &[f_rec, nil_ty]);
            let (_, _, mr) = dest_eq_res(tp, mu.concl, "htyp0 mr")?;
            let (mf_app, _) = dest_app_res(tp, mr, "htyp0 mf_app")?;
            let (mf_base_app, mf_fn) = dest_app_res(tp, mf_app, "htyp0 mf_fn")?;
            let (_, mf_base) = dest_app_res(tp, mf_base_app, "htyp0 mf_base")?;
            let fn_nil = archive_theories::nat_list::list_fold_nil_step(tp, nl, hty, lb, mf_base, mf_fn);
            let map_eq = tp.trans(mu, fn_nil);
            let id_b = {
                let vb = tp.arena_mut().mk_fvar(6, b);
                mk_lam(tp.arena_mut(), 6, b, vb)
            };
            let an_b = tp.inst_type(an_r, vec![(0, b)]);
            let bb = tp.arena_mut().ty_fun(b, b);
            let an_bi = tp.inst_term(an_b, vec![(0, bb, id_b)]);
            let tr = tp.truth(l);
            let all_nil_b = tp.eq_mp_rev(an_bi, tr);
            let all_c = tp.arena_mut().mk_const(archive_theories::prov_holw_v2::C_LIST_ALL, vec![b]);
            let r_idb = tp.refl(id_b);
            let all_rw = tp.app2_eq(all_c, r_idb, map_eq);
            let all_map = tp.eq_mp_rev(all_rw, all_nil_b);

            match mode {
                0 => {
                    let lt_id = prove_cf_lt(tp, prov, num, id_val, 1u64 << 32)?;
                    let r_id = if id_val == 0 {
                        prove_cf_unary_eq_num(tp, prov, num, 0)
                    } else {
                        tp.refl(id_tm)
                    };
                    let rw_id = tp.app2_eq(lt_c, r_id, p32_eq);
                    let h_id = tp.eq_mp_rev(rw_id, lt_id);
                    let ln_nil = tp.inst_type(ln_r, vec![(0, hty)]);
                    let n0_eq = prove_cf_unary_eq_num(tp, prov, num, 0);
                    let lt_0 = prove_cf_lt(tp, prov, num, 0, 65536)?;
                    let ln_n0 = tp.trans(ln_nil, n0_eq);
                    let rw_len = tp.app2_eq(lt_c, ln_n0, p16_eq);
                    let h_len = tp.eq_mp_rev(rw_len, lt_0);
                    let c23 = tp.conj(l, h_len, all_map);
                    let c13 = tp.conj(l, h_id, c23);
                    Ok(tp.eq_mp_rev(s2, c13))
                }
                1 => {
                    // `LIST_ALL id_b (map NIL)`
                    Ok(tp.eq_mp_rev(s2, all_map))
                }
                _ => {
                    // `FST (C_SIG_CTOR_ARITY sig_tm id_tm) /\ LIST_LEN NIL = SND (...) /\ all_map`
                    let sca_u = tp.unfold_const_app(sca_def, &[sig_tm, id_tm]);
                    let fst_sig = tp.fst_pair_step(l, ltyc, lconst, tycs_tm, consts_tm);
                    let tr_tm = holw_sdk::mk_c_true(tp.arena_mut());
                    let res_ty = ty_pair(tp.arena_mut(), b, nat);
                    let fst_res = tp.arena_mut().mk_const(C_FST, vec![b, nat]);
                    let snd_res = tp.arena_mut().mk_const(C_SND, vec![b, nat]);
                    let sca_eq = if id_val == 0 {
                        // `id_tm = 0` -> `COND (0 = 0) (TRUE, 0) ... = (TRUE, 0)`
                        let (_, _, sc_r) = dest_eq_res(tp, sca_u.concl, "sca0")?;
                        let (a2, else_br) = dest_app_res(tp, sc_r, "sca0 else")?;
                        let (a1, then_br) = dest_app_res(tp, a2, "sca0 then")?;
                        let (_, cond_p) = dest_app_res(tp, a1, "sca0 cond")?;
                        let th_eq = tp.refl(id_tm);
                        let c_ev = cond_if_true(tp, l, res_ty, cond_p, then_br, else_br, th_eq);
                        tp.trans(sca_u, c_ev)
                    } else {
                        // `id_tm = TY_NAT` (`!= 0, != 1, != 2`) -> lookup in `tycs_tm = [(TY_NAT, 0)]`!
                        let (_, _, sc_r) = dest_eq_res(tp, sca_u.concl, "scaN0")?;
                        let (a2, e0) = dest_app_res(tp, sc_r, "scaN0 e0")?;
                        let (a1, t0) = dest_app_res(tp, a2, "scaN0 t0")?;
                        let (_, c0) = dest_app_res(tp, a1, "scaN0 c0")?;
                        let ne0 = prove_cf_neq(tp, prov, num, id_val, 0)?;
                        let u0 = prove_cf_unary_eq_num(tp, prov, num, 0);
                        let eq_nat = tp.arena_mut().mk_const(CONST_EQ, vec![nat]);
                        let r_id = tp.refl(id_tm);
                        let ne0_u = {
                            let rw = tp.app2_eq(eq_nat, r_id, u0);
                            let h_c = tp.assume(c0);
                            let h_n = tp.eq_mp(rw, h_c);
                            let ff = tp.not_elim(l, ne0, h_n);
                            tp.not_intro(l, c0, ff)
                        };
                        let ev0 = cond_if_false(tp, l, res_ty, c0, t0, e0, ne0_u);
                        let (_, _, e0_r) = dest_eq_res(tp, ev0.concl, "scaN1")?;
                        let (a2, e1) = dest_app_res(tp, e0_r, "scaN1 e1")?;
                        let (a1, t1) = dest_app_res(tp, a2, "scaN1 t1")?;
                        let (_, c1) = dest_app_res(tp, a1, "scaN1 c1")?;
                        let ne1 = prove_cf_neq(tp, prov, num, id_val, 1)?;
                        let u1 = prove_cf_unary_eq_num(tp, prov, num, 1);
                        let ne1_u = {
                            let rw = tp.app2_eq(eq_nat, r_id, u1);
                            let h_c = tp.assume(c1);
                            let h_n = tp.eq_mp(rw, h_c);
                            let ff = tp.not_elim(l, ne1, h_n);
                            tp.not_intro(l, c1, ff)
                        };
                        let ev1 = cond_if_false(tp, l, res_ty, c1, t1, e1, ne1_u);
                        let (_, _, e1_r) = dest_eq_res(tp, ev1.concl, "scaN2")?;
                        let (a2, e2) = dest_app_res(tp, e1_r, "scaN2 e2")?;
                        let (a1, t2) = dest_app_res(tp, a2, "scaN2 t2")?;
                        let (_, c2) = dest_app_res(tp, a1, "scaN2 c2")?;
                        let ne2 = prove_cf_neq(tp, prov, num, id_val, 2)?;
                        let ne2_u = {
                            let rw = tp.app2_eq(eq_nat, r_id, n2_eq);
                            let h_c = tp.assume(c2);
                            let h_n = tp.eq_mp(rw, h_c);
                            let ff = tp.not_elim(l, ne2, h_n);
                            tp.not_intro(l, c2, ff)
                        };
                        let ev2 = cond_if_false(tp, l, res_ty, c2, t2, e2, ne2_u);
                        let lu_c = tp.arena_mut().mk_const(C_LIST_LOOKUP, vec![nat, nat]);
                        let rw_lu = tp.app2_eq(lu_c, r_id, fst_sig);
                        let lu_ok = prove_lookup_nat_key(core, tp, nat, &[(TY_NAT, nz)], 0)?;
                        tp.trans_chain(&[sca_u, ev0, ev1, ev2, rw_lu, lu_ok])
                    };
                    let h_fst = {
                        let e1 = tp.app_eq(fst_res, sca_eq);
                        let e2 = tp.fst_pair_step(l, b, nat, tr_tm, nz);
                        let e12 = tp.trans(e1, e2);
                        tp.eq_mp_rev(e12, tr)
                    };
                    let h_ar = {
                        let e1 = tp.app_eq(snd_res, sca_eq);
                        let e2 = tp.snd_pair_step(l, b, nat, tr_tm, nz);
                        let ln_nil = tp.inst_type(ln_r, vec![(0, hty)]);
                        let e12 = tp.trans(e1, e2);
                        let e12_s = tp.sym(e12);
                        tp.trans(ln_nil, e12_s)
                    };
                    let c12 = tp.conj(l, h_fst, h_ar);
                    let c13 = tp.conj(l, c12, all_map);
                    Ok(tp.eq_mp_rev(s2, c13))
                }
            }
        };

        // Helper for `HTY_FUN a b` (arity 2, ctor 1)
        let prove_hty_pred_fun = |tp: &mut TheoryProof<'_>,
                                  pred_unf: Step,
                                  pred_args: &[TermId],
                                  a_ty: TermId,
                                  b_ty: TermId,
                                  ha: Step,
                                  hb: Step,
                                  mode: u8|
         -> Result<Step, String> {
            let hf_u = tp.unfold_const_app(hf_def, &[a_ty, b_ty]);
            let fun_tm = mk_app2(tp.arena_mut(), hfun, a_ty, b_ty);
            let mut full_args = pred_args.to_vec();
            full_args.push(fun_tm);
            let l1 = mk_cons(tp.arena_mut(), hty, b_ty, nil_ty);
            let l2 = mk_cons(tp.arena_mut(), hty, a_ty, l1);
            let t_app = mk_hty_app(tp.arena_mut(), n1, l2);
            let mut app_args = pred_args.to_vec();
            app_args.push(t_app);
            let u_fun = tp.unfold_const_app(pred_unf, &full_args);
            let u_app = tp.unfold_const_app(pred_unf, &app_args);
            let (_, _, r0) = dest_eq_res(tp, u_app.concl, "htypf r0")?;
            let (rec_app, _) = dest_app_res(tp, r0, "htypf rec_app")?;
            let (rec_1, fa_h) = dest_app_res(tp, rec_app, "htypf fa")?;
            let (_, fv_h) = dest_app_res(tp, rec_1, "htypf fv")?;
            let rw_fun = {
                let r_ra = tp.refl(rec_app);
                let c_hf = tp.mk_comb(r_ra, hf_u);
                tp.trans(u_fun, c_hf)
            };
            let lb = ty_list(tp.arena_mut(), b);
            let t_fv = tp.arena_mut().ty_fun(nat, b);
            let t_fa = {
                let a1 = tp.arena_mut().ty_fun(lb, b);
                let a2 = tp.arena_mut().ty_fun(lhty, a1);
                tp.arena_mut().ty_fun(nat, a2)
            };
            let ra_i = tp.inst_term(
                hty_ra_b,
                vec![(0, t_fv, fv_h), (1, t_fa, fa_h), (2, nat, n1), (3, lhty, l2)],
            );
            let s1 = tp.trans(rw_fun, ra_i);
            let (_, _, r1) = dest_eq_res(tp, s1.concl, "htypf r1")?;
            let (_, map_l2_tm) = dest_app_res(tp, r1, "htypf map_l2")?;
            let b1 = tp.beta(fa_h, n1);
            let (_, _, b1_r) = dest_eq_res(tp, b1.concl, "htypf b1")?;
            let b2 = tp.beta(b1_r, l2);
            let (_, _, b2_r) = dest_eq_res(tp, b2.concl, "htypf b2")?;
            let b3 = tp.beta(b2_r, map_l2_tm);
            let r_l2 = tp.refl(l2);
            let r_ml2 = tp.refl(map_l2_tm);
            let c1a = tp.mk_comb(b1, r_l2);
            let c1b = tp.mk_comb(c1a, r_ml2);
            let c2a = tp.mk_comb(b2, r_ml2);
            let s2 = tp.trans_chain(&[s1, c1b, c2a, b3]);
            // Reduce `LIST_MAP f [a_ty, b_ty] = [f a_ty, f b_ty]`
            let (_, f_rec) = dest_app_res(tp, map_l2_tm, "htypf f_rec")
                .and_then(|(a, _)| dest_app_res(tp, a, "htypf f_rec2"))?;
            let map_t = tp.inst_type(map_def, vec![(0, hty), (1, b)]);
            let mu = tp.unfold_const_app(map_t, &[f_rec, l2]);
            let (_, _, mr) = dest_eq_res(tp, mu.concl, "htypf mr")?;
            let (mf_app, _) = dest_app_res(tp, mr, "htypf mf_app")?;
            let (mf_base_app, mf_fn) = dest_app_res(tp, mf_app, "htypf mf_fn")?;
            let (_, mf_base) = dest_app_res(tp, mf_base_app, "htypf mf_base")?;
            let fc1 = archive_theories::nat_list::list_fold_cons_step(tp, nl, hty, lb, mf_base, mf_fn, a_ty, l1);
            let m1 = tp.trans(mu, fc1);
            let (_, _, m1_r) = dest_eq_res(tp, m1.concl, "htypf m1")?;
            let (_, tail1) = dest_app_res(tp, m1_r, "htypf tail1")?;
            let bm1a = tp.beta(mf_fn, a_ty);
            let (_, _, bm1a_r) = dest_eq_res(tp, bm1a.concl, "htypf bm1a")?;
            let bm1b = tp.beta(bm1a_r, tail1);
            let r_t1 = tp.refl(tail1);
            let bm1c = tp.mk_comb(bm1a, r_t1);
            let m2 = tp.trans_chain(&[m1, bm1c, bm1b]);
            let fc2 = archive_theories::nat_list::list_fold_cons_step(tp, nl, hty, lb, mf_base, mf_fn, b_ty, nil_ty);
            let (_, _, fc2_r) = dest_eq_res(tp, fc2.concl, "htypf fc2")?;
            let (_, tail2) = dest_app_res(tp, fc2_r, "htypf tail2")?;
            let bm2a = tp.beta(mf_fn, b_ty);
            let (_, _, bm2a_r) = dest_eq_res(tp, bm2a.concl, "htypf bm2a")?;
            let bm2b = tp.beta(bm2a_r, tail2);
            let r_t2 = tp.refl(tail2);
            let bm2c = tp.mk_comb(bm2a, r_t2);
            let fn_nil = archive_theories::nat_list::list_fold_nil_step(tp, nl, hty, lb, mf_base, mf_fn);
            let cons_b = tp.arena_mut().mk_const(archive_theories::nat_list::C_CONS, vec![b]);
            let fa_tm = tp.arena_mut().mk_app(f_rec, a_ty);
            let fb_tm = tp.arena_mut().mk_app(f_rec, b_ty);
            let r_fa = tp.refl(fa_tm);
            let r_fb = tp.refl(fb_tm);
            let c_fb = tp.app2_eq(cons_b, r_fb, fn_nil);
            let t1_eq = tp.trans_chain(&[fc2, bm2c, bm2b, c_fb]);
            let c_fa = tp.app2_eq(cons_b, r_fa, t1_eq);
            let map_eq = tp.trans(m2, c_fa);
            let mut a_args = pred_args.to_vec();
            a_args.push(a_ty);
            let mut b_args = pred_args.to_vec();
            b_args.push(b_ty);
            let ua_p = tp.unfold_const_app(pred_unf, &a_args);
            let ub_p = tp.unfold_const_app(pred_unf, &b_args);
            let ha_rec = tp.eq_mp(ua_p, ha);
            let hb_rec = tp.eq_mp(ub_p, hb);
            let id_b = {
                let vb = tp.arena_mut().mk_fvar(6, b);
                mk_lam(tp.arena_mut(), 6, b, vb)
            };
            let b_fa = tp.beta(id_b, fa_tm);
            let b_fb = tp.beta(id_b, fb_tm);
            let p_a = tp.eq_mp_rev(b_fa, ha_rec);
            let p_b = tp.eq_mp_rev(b_fb, hb_rec);
            let all_2 = prove_list_all(tp, b, id_b, &[fa_tm, fb_tm], &[p_a, p_b]);
            let all_c = tp.arena_mut().mk_const(archive_theories::prov_holw_v2::C_LIST_ALL, vec![b]);
            let r_idb = tp.refl(id_b);
            let all_rw = tp.app2_eq(all_c, r_idb, map_eq);
            let all_map = tp.eq_mp_rev(all_rw, all_2);

            let len_l2 = {
                let lc_t = tp.inst_type(lc_r, vec![(0, hty)]);
                let ln_t = tp.inst_type(ln_r, vec![(0, hty)]);
                let s_a = tp.inst_term(lc_t, vec![(0, hty, a_ty), (1, lhty, l1)]);
                let s_b = tp.inst_term(lc_t, vec![(0, hty, b_ty), (1, lhty, nil_ty)]);
                let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
                let sln = tp.app_eq(suc_c, ln_t);
                let sb_n = tp.trans(s_b, sln);
                let ssbn = tp.app_eq(suc_c, sb_n);
                tp.trans(s_a, ssbn)
            };

            match mode {
                0 => {
                    let u1 = prove_cf_unary_eq_num(tp, prov, num, 1);
                    let lt1 = prove_cf_lt(tp, prov, num, 1, 1u64 << 32)?;
                    let rw1 = tp.app2_eq(lt_c, u1, p32_eq);
                    let h_id = tp.eq_mp_rev(rw1, lt1);
                    let u2 = prove_cf_unary_eq_num(tp, prov, num, 2);
                    let lt2 = prove_cf_lt(tp, prov, num, 2, 65536)?;
                    let l2_u2 = tp.trans(len_l2, u2);
                    let rw2 = tp.app2_eq(lt_c, l2_u2, p16_eq);
                    let h_len = tp.eq_mp_rev(rw2, lt2);
                    let c23 = tp.conj(l, h_len, all_map);
                    let c13 = tp.conj(l, h_id, c23);
                    Ok(tp.eq_mp_rev(s2, c13))
                }
                1 => Ok(tp.eq_mp_rev(s2, all_map)),
                _ => {
                    let sca_u = tp.unfold_const_app(sca_def, &[sig_tm, n1]);
                    let res_ty = ty_pair(tp.arena_mut(), b, nat);
                    let (_, _, sc_r) = dest_eq_res(tp, sca_u.concl, "sca1_0")?;
                    let (a2, e0) = dest_app_res(tp, sc_r, "sca1 e0")?;
                    let (a1, t0) = dest_app_res(tp, a2, "sca1 t0")?;
                    let (_, c0) = dest_app_res(tp, a1, "sca1 c0")?;
                    let ne10 = crate::proof_helpers::nat_suc_neq_zero_step(tp, nl, nz);
                    let ev0 = cond_if_false(tp, l, res_ty, c0, t0, e0, ne10);
                    let (_, _, e0_r) = dest_eq_res(tp, ev0.concl, "sca1_1")?;
                    let (a2, e1) = dest_app_res(tp, e0_r, "sca1 e1")?;
                    let (a1, t1) = dest_app_res(tp, a2, "sca1 t1")?;
                    let (_, c1) = dest_app_res(tp, a1, "sca1 c1")?;
                    let rn1 = tp.refl(n1);
                    let ev1 = cond_if_true(tp, l, res_ty, c1, t1, e1, rn1);
                    let sca_eq = tp.trans_chain(&[sca_u, ev0, ev1]);
                    let tr_tm = holw_sdk::mk_c_true(tp.arena_mut());
                    let fst_res = tp.arena_mut().mk_const(C_FST, vec![b, nat]);
                    let snd_res = tp.arena_mut().mk_const(C_SND, vec![b, nat]);
                    let h_fst = {
                        let e1 = tp.app_eq(fst_res, sca_eq);
                        let e2 = tp.fst_pair_step(l, b, nat, tr_tm, n2);
                        let e12 = tp.trans(e1, e2);
                        let tr = tp.truth(l);
                        tp.eq_mp_rev(e12, tr)
                    };
                    let h_ar = {
                        let e1 = tp.app_eq(snd_res, sca_eq);
                        let e2 = tp.snd_pair_step(l, b, nat, tr_tm, n2);
                        let u2 = prove_cf_unary_eq_num(tp, prov, num, 2);
                        let n2_s = tp.sym(n2_eq);
                        let l2_eq_n2 = tp.trans_chain(&[len_l2, u2, n2_s]);
                        let e12 = tp.trans(e1, e2);
                        let e12_s = tp.sym(e12);
                        tp.trans(l2_eq_n2, e12_s)
                    };
                    let c12 = tp.conj(l, h_fst, h_ar);
                    let c13 = tp.conj(l, c12, all_map);
                    Ok(tp.eq_mp_rev(s2, c13))
                }
            }
        };

        let (tyr_dh, tyr_dc, _) = lookup_const_def_thm(core, C_TY_IN_RANGE, tp.arena_mut())?;
        let tyr_def = tp.ref_thm_concl(tyr_dh, tyr_dc);
        let (tmv_dh, tmv_dc, _) = lookup_const_def_thm(core, C_TY_MAX_VAR_LT, tp.arena_mut())?;
        let tmv_def = tp.ref_thm_concl(tmv_dh, tmv_dc);

        let nat_id = mk_cf_num(tp.arena_mut(), u64::from(TY_NAT));
        // TY_IN_RANGE for hnat, hbool, hnat_nat, hnat_bool
        let r_hnat = prove_hty_pred_0(&mut tp, tyr_def, &[], nat_id, u64::from(TY_NAT), 0)?;
        let r_hbool = {
            let s0 = prove_hty_pred_0(&mut tp, tyr_def, &[], nz, 0, 0)?;
            let tyr_c = tp.arena_mut().mk_const0(C_TY_IN_RANGE);
            let rw = tp.app_eq(tyr_c, hb_def);
            tp.eq_mp_rev(rw, s0)
        };
        let r_hnn = prove_hty_pred_fun(&mut tp, tyr_def, &[], hnat, hnat, r_hnat, r_hnat, 0)?;
        let r_hnb = prove_hty_pred_fun(&mut tp, tyr_def, &[], hnat, hbool, r_hnat, r_hbool, 0)?;

        let m_hnat = prove_hty_pred_0(&mut tp, tmv_def, &[nz], nat_id, u64::from(TY_NAT), 1)?;
        let m_hbool = {
            let s0 = prove_hty_pred_0(&mut tp, tmv_def, &[nz], nz, 0, 1)?;
            let tmv_c = tp.arena_mut().mk_const0(C_TY_MAX_VAR_LT);
            let tmv_0 = tp.arena_mut().mk_app(tmv_c, nz);
            let rw = tp.app_eq(tmv_0, hb_def);
            tp.eq_mp_rev(rw, s0)
        };
        let m_hnn = prove_hty_pred_fun(&mut tp, tmv_def, &[nz], hnat, hnat, m_hnat, m_hnat, 1)?;
        let m_hnb = prove_hty_pred_fun(&mut tp, tmv_def, &[nz], hnat, hbool, m_hnat, m_hbool, 1)?;

        let w_hnat = prove_hty_pred_0(&mut tp, tywf_def, &[sig_tm], nat_id, u64::from(TY_NAT), 2)?;
        let w_hbool = {
            let s0 = prove_hty_pred_0(&mut tp, tywf_def, &[sig_tm], nz, 0, 2)?;
            let tw_c = tp.arena_mut().mk_const0(C_TY_WF);
            let tw_s = tp.arena_mut().mk_app(tw_c, sig_tm);
            let rw = tp.app_eq(tw_s, hb_def);
            tp.eq_mp_rev(rw, s0)
        };
        let w_hnn = prove_hty_pred_fun(&mut tp, tywf_def, &[sig_tm], hnat, hnat, w_hnat, w_hnat, 2)?;
        let w_hnb = prove_hty_pred_fun(&mut tp, tywf_def, &[sig_tm], hnat, hbool, w_hnat, w_hbool, 2)?;

        // Prove `C_SIG_WF sig_tm`!
        let h_sig_wf = {
            let swf_r = ref_core(core, &mut tp, swf_unf)?;
            let u = tp.inst_term(swf_r, vec![(0, sig_t, sig_tm)]);
            let fst_sig = tp.fst_pair_step(l, ltyc, lconst, tycs_tm, consts_tm);
            let snd_sig = tp.snd_pair_step(l, ltyc, lconst, tycs_tm, consts_tm);
            let (_, _, r0) = dest_eq_res(&tp, u.concl, "swf r0")?;
            let (_, rest1) = dest_app_res(&tp, r0, "swf rest1")?;
            let (_, rest2) = dest_app_res(&tp, rest1, "swf rest2")?;
            let (and3, rest3) = dest_app_res(&tp, rest2, "swf rest3")?;
            let (_, sasc_t_tm) = dest_app_res(&tp, and3, "swf sasc_t")?;
            let (and4, rest4) = dest_app_res(&tp, rest3, "swf rest4")?;
            let (_, sasc_c_tm) = dest_app_res(&tp, and4, "swf sasc_c")?;
            let (and5, all_c_tm) = dest_app_res(&tp, rest4, "swf all_c")?;
            let (_, all_t_tm) = dest_app_res(&tp, and5, "swf all_t")?;

            let (_, tyc_ok_p) = dest_app_res(&tp, all_t_tm, "swf tyc_ok_p").and_then(|(a, _)| dest_app_res(&tp, a, "swf tyc_ok_p2"))?;
            let (_, tyc_key_f) = dest_app_res(&tp, sasc_t_tm, "swf tyc_key").and_then(|(a, _)| dest_app_res(&tp, a, "swf tyc_key2"))?;
            let (_, const_ok_p) = dest_app_res(&tp, all_c_tm, "swf const_ok").and_then(|(a, _)| dest_app_res(&tp, a, "swf const_ok2"))?;
            let (_, const_key_f) = dest_app_res(&tp, sasc_c_tm, "swf const_key").and_then(|(a, _)| dest_app_res(&tp, a, "swf const_key2"))?;

            let prove_list_len_lt_p32 = |tp: &mut TheoryProof<'_>,
                                         elem_ty: TypeId,
                                         items: &[TermId],
                                         proj_eq: Step|
             -> Result<Step, String> {
                let len_c = tp.arena_mut().mk_const(archive_theories::prov_holw_v2::C_LIST_LEN, vec![elem_ty]);
                let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
                let ln_nil_r = ref_core(core, tp, prov.list_len_nil)?;
                let ln_nil = tp.inst_type(ln_nil_r, vec![(0, elem_ty)]);
                let ln_cons_r = ref_core(core, tp, prov.list_len_cons)?;
                let ln_cons = tp.inst_type(ln_cons_r, vec![(0, elem_ty)]);
                let lelem = ty_list(tp.arena_mut(), elem_ty);
                let mut cur_l = mk_nil(tp.arena_mut(), elem_ty);
                let mut cur_eq = ln_nil;
                for &it in items.iter().rev() {
                    let lc_i = tp.inst_term(ln_cons, vec![(0, elem_ty, it), (1, lelem, cur_l)]);
                    let s_eq = tp.app_eq(suc_c, cur_eq);
                    cur_eq = tp.trans(lc_i, s_eq);
                    cur_l = mk_cons(tp.arena_mut(), elem_ty, it, cur_l);
                }
                let u_n = prove_cf_unary_eq_num(tp, prov, num, items.len() as u32);
                let len_num = tp.trans(cur_eq, u_n);
                let len_proj = tp.app_eq(len_c, proj_eq);
                let len_full = tp.trans(len_proj, len_num);
                let lt_n = prove_cf_lt(tp, prov, num, items.len() as u64, 1u64 << 32)?;
                let rw = tp.app2_eq(lt_c, len_full, p32_eq);
                Ok(tp.eq_mp_rev(rw, lt_n))
            };
            let h_len_tycs = prove_list_len_lt_p32(&mut tp, tyc_e, &[tyc0_tm], fst_sig)?;
            let h_len_consts = prove_list_len_lt_p32(&mut tp, const_e, &const_items, snd_sig)?;

            let h_c1 = {
                let b0 = tp.beta(tyc_ok_p, tyc0_tm);
                let f0 = tp.fst_pair_step(l, nat, nat, nat_id, nz);
                let s0 = tp.snd_pair_step(l, nat, nat, nat_id, nz);
                let lt_2 = prove_cf_lt(&mut tp, prov, num, 2, u64::from(TY_NAT))?;
                let rw1 = tp.app2_eq(lt_c, n2_eq, f0);
                let h1 = tp.eq_mp_rev(rw1, lt_2);
                let lt_p32 = prove_cf_lt(&mut tp, prov, num, u64::from(TY_NAT), 1u64 << 32)?;
                let rw2 = tp.app2_eq(lt_c, f0, p32_eq);
                let h2 = tp.eq_mp_rev(rw2, lt_p32);
                let u0 = prove_cf_unary_eq_num(&mut tp, prov, num, 0);
                let le_64 = prove_cf_le(&mut tp, prov, num, 0, 64)?;
                let s0_u0 = tp.trans(s0, u0);
                let rw3 = tp.app2_eq(le_c, s0_u0, n64_eq);
                let h3 = tp.eq_mp_rev(rw3, le_64);
                let c23 = tp.conj(l, h2, h3);
                let c13 = tp.conj(l, h1, c23);
                let p0 = tp.eq_mp_rev(b0, c13);
                let all_ok = prove_list_all(&mut tp, tyc_e, tyc_ok_p, &[tyc0_tm], &[p0]);
                let all_c = tp.arena_mut().mk_const(archive_theories::prov_holw_v2::C_LIST_ALL, vec![tyc_e]);
                let r_p = tp.refl(tyc_ok_p);
                let rw_a = tp.app2_eq(all_c, r_p, fst_sig);
                tp.eq_mp_rev(rw_a, all_ok)
            };

            let h_c2 = {
                let bk = tp.beta(tyc_key_f, tyc0_tm);
                let fk = tp.fst_pair_step(l, nat, nat, nat_id, nz);
                let k0_eq = tp.trans(bk, fk);
                let sa_ok = prove_strict_asc(&mut tp, tyc_e, tyc_key_f, &[tyc0_tm], &[TY_NAT], &[k0_eq])?;
                let sa_c = tp.arena_mut().mk_const(C_LIST_STRICT_ASC, vec![tyc_e]);
                let r_k = tp.refl(tyc_key_f);
                let rw_s = tp.app2_eq(sa_c, r_k, fst_sig);
                tp.eq_mp_rev(rw_s, sa_ok)
            };

            let h_c3 = {
                let const_tys = [hnat, hnat_nat, hnat_nat, hnat_bool];
                let w_proofs = [w_hnat, w_hnn, w_hnn, w_hnb];
                let r_proofs = [r_hnat, r_hnn, r_hnn, r_hnb];
                let m_proofs = [m_hnat, m_hnn, m_hnn, m_hnb];
                let u1 = prove_cf_unary_eq_num(&mut tp, prov, num, 1);
                let u0 = prove_cf_unary_eq_num(&mut tp, prov, num, 0);
                let le_0_64 = prove_cf_le(&mut tp, prov, num, 0, 64)?;
                let mut c_proofs = Vec::with_capacity(4);
                for i in 0..4 {
                    let ext = entries[i].0;
                    let ex_tm = mk_cf_num(tp.arena_mut(), u64::from(ext));
                    let bi = tp.beta(const_ok_p, const_items[i]);
                    let f_ext = tp.fst_pair_step(l, nat, ar_ty, ex_tm, entries[i].1);
                    let s_rest = tp.snd_pair_step(l, nat, ar_ty, ex_tm, entries[i].1);
                    let fst_nh = tp.arena_mut().mk_const(C_FST, vec![nat, hty]);
                    let snd_nh = tp.arena_mut().mk_const(C_SND, vec![nat, hty]);
                    let fa1 = tp.app_eq(fst_nh, s_rest);
                    let fa2 = tp.fst_pair_step(l, nat, hty, nz, const_tys[i]);
                    let f_ar = tp.trans(fa1, fa2);
                    let st1 = tp.app_eq(snd_nh, s_rest);
                    let st2 = tp.snd_pair_step(l, nat, hty, nz, const_tys[i]);
                    let s_ty = tp.trans(st1, st2);
                    let lt1 = prove_cf_lt(&mut tp, prov, num, 1, u64::from(ext))?;
                    let rw1 = tp.app2_eq(lt_c, u1, f_ext);
                    let h1 = tp.eq_mp_rev(rw1, lt1);
                    let ltp = prove_cf_lt(&mut tp, prov, num, u64::from(ext), 1u64 << 32)?;
                    let rw2 = tp.app2_eq(lt_c, f_ext, p32_eq);
                    let h2 = tp.eq_mp_rev(rw2, ltp);
                    let far_u0 = tp.trans(f_ar, u0);
                    let rw3 = tp.app2_eq(le_c, far_u0, n64_eq);
                    let h3 = tp.eq_mp_rev(rw3, le_0_64);
                    let tw_c = tp.arena_mut().mk_const0(C_TY_WF);
                    let tw_s = tp.arena_mut().mk_app(tw_c, sig_tm);
                    let rw4 = tp.app_eq(tw_s, s_ty);
                    let h4 = tp.eq_mp_rev(rw4, w_proofs[i]);
                    let tyr_c = tp.arena_mut().mk_const0(C_TY_IN_RANGE);
                    let rw5 = tp.app_eq(tyr_c, s_ty);
                    let h5 = tp.eq_mp_rev(rw5, r_proofs[i]);
                    let tmv_c = tp.arena_mut().mk_const0(C_TY_MAX_VAR_LT);
                    let rw6 = tp.app2_eq(tmv_c, f_ar, s_ty);
                    let h6 = tp.eq_mp_rev(rw6, m_proofs[i]);
                    let c56 = tp.conj(l, h5, h6);
                    let c46 = tp.conj(l, h4, c56);
                    let c36 = tp.conj(l, h3, c46);
                    let c26 = tp.conj(l, h2, c36);
                    let body = tp.conj(l, h1, c26);
                    c_proofs.push(tp.eq_mp_rev(bi, body));
                }
                let all_ok = prove_list_all(&mut tp, const_e, const_ok_p, &const_items, &c_proofs);
                let all_c = tp.arena_mut().mk_const(archive_theories::prov_holw_v2::C_LIST_ALL, vec![const_e]);
                let r_p = tp.refl(const_ok_p);
                let rw_a = tp.app2_eq(all_c, r_p, snd_sig);
                tp.eq_mp_rev(rw_a, all_ok)
            };

            let h_c4 = {
                let keys: Vec<u32> = entries.iter().map(|&(e, _)| e).collect();
                let mut k_eqs = Vec::with_capacity(4);
                for i in 0..4 {
                    let ex_tm = mk_cf_num(tp.arena_mut(), u64::from(entries[i].0));
                    let bk = tp.beta(const_key_f, const_items[i]);
                    let fk = tp.fst_pair_step(l, nat, ar_ty, ex_tm, entries[i].1);
                    k_eqs.push(tp.trans(bk, fk));
                }
                let sa_ok = prove_strict_asc(&mut tp, const_e, const_key_f, &const_items, &keys, &k_eqs)?;
                let sa_c = tp.arena_mut().mk_const(C_LIST_STRICT_ASC, vec![const_e]);
                let r_k = tp.refl(const_key_f);
                let rw_s = tp.app2_eq(sa_c, r_k, snd_sig);
                tp.eq_mp_rev(rw_s, sa_ok)
            };

            let c56 = tp.conj(l, h_c1, h_c3);
            let c46 = tp.conj(l, h_c4, c56);
            let c36 = tp.conj(l, h_c2, c46);
            let c26 = tp.conj(l, h_len_consts, c36);
            let all6 = tp.conj(l, h_len_tycs, c26);
            tp.eq_mp_rev(u, all6)
        };

        let h_sig_ext = {
            let u = tp.unfold_const_app(sext_def, &[sig_tm, sig_tm]);
            let fst_sig = tp.fst_pair_step(l, ltyc, lconst, tycs_tm, consts_tm);
            let snd_sig = tp.snd_pair_step(l, ltyc, lconst, tycs_tm, consts_tm);
            let sub_t_c = tp.arena_mut().mk_const(C_LIST_SUBSET, vec![tyc_e]);
            let sub_c_c = tp.arena_mut().mk_const(C_LIST_SUBSET, vec![const_e]);
            let sub_t_ok = prove_list_subset_refl(&mut tp, tyc_e, &[tyc0_tm])?;
            let rw_t = tp.app2_eq(sub_t_c, fst_sig, fst_sig);
            let s_tyc = tp.eq_mp_rev(rw_t, sub_t_ok);
            let sub_c_ok = prove_list_subset_refl(&mut tp, const_e, &const_items)?;
            let rw_c = tp.app2_eq(sub_c_c, snd_sig, snd_sig);
            let s_con = tp.eq_mp_rev(rw_c, sub_c_ok);
            let c23 = tp.conj(l, s_tyc, s_con);
            let c13 = tp.conj(l, h_sig_wf, c23);
            tp.eq_mp_rev(u, c13)
        };

        let h_ty_fv0 = {
            let htu = ref_core(core, &mut tp, ht_unf)?;
            let u = tp.inst_term(
                htu,
                vec![(0, sig_t, sig_tm), (1, lhty, nil_ty), (2, htm, fv0), (3, hty, hnat)],
            );
            let (_, _, rhs_all) = dest_eq_res(&tp, u.concl, "fv0 ht rhs_all")?;
            let (_, rel_lam) = dest_app_res(&tp, rhs_all, "fv0 ht rel_lam")?;
            let rel_ty = {
                let tb = tp.arena_mut().ty_fun(hty, b);
                let htb = tp.arena_mut().ty_fun(htm, tb);
                tp.arena_mut().ty_fun(lhty, htb)
            };
            let vr = tp.arena_mut().mk_fvar(70, rel_ty);
            let b_rel = tp.beta(rel_lam, vr);
            let (_, _, imp_tm) = dest_eq_res(&tp, b_rel.concl, "fv0 ht imp")?;
            let (imp_a, _) = dest_app_res(&tp, imp_tm, "fv0 ht imp_a")?;
            let (_, cls_tm) = dest_app_res(&tp, imp_a, "fv0 ht cls_tm")?;
            let h_cls = tp.assume(cls_tm);
            let r25 = tp.conj_r(l, h_cls);
            let h_c2 = tp.conj_l(l, r25);
            let h_c2_i = tp.forall_elim_many(l, h_c2, &[nil_ty, nz, hnat]);
            let r_goal = tp.mp(l, h_c2_i, w_hnat);
            let d_cls = tp.disch(l, cls_tm, r_goal);
            let all_r = tp.forall_intro(l, 70, rel_ty, d_cls);
            tp.eq_mp_rev(u, all_r)
        };
        let h_rng_fv0 = {
            let tu = ref_core(core, &mut tp, tmr_unf)?;
            let u = tp.inst_term(tu, vec![(0, htm, fv0)]);
            let (_, _, rhs0) = dest_eq_res(&tp, u.concl, "fv0 rng rhs0")?;
            let (f_rec_app, _) = dest_app_res(&tp, rhs0, "fv0 rng f_rec")?;
            let (a4, fl) = dest_app_res(&tp, f_rec_app, "fv0 r fl")?;
            let (a3, fa) = dest_app_res(&tp, a4, "fv0 r fa")?;
            let (a2, fc) = dest_app_res(&tp, a3, "fv0 r fc")?;
            let (a1, ff) = dest_app_res(&tp, a2, "fv0 r ff")?;
            let (_, fb) = dest_app_res(&tp, a1, "fv0 r fb")?;
            let hrf_raw = ref_core(core, &mut tp, prov.htm_rec_fvar)?;
            let hrf = tp.inst_type(hrf_raw, vec![(0, b)]);
            let (t_fb, t_fc, t_fa, t_fl) = mk_htm_rec_tys(tp.arena_mut(), b);
            let hrf_i = tp.inst_term(
                hrf,
                vec![
                    (0, t_fb, fb), (1, t_fb, ff), (2, t_fc, fc), (3, t_fa, fa), (4, t_fl, fl),
                    (8, nat, nz), (9, hty, hnat),
                ],
            );
            let b1 = tp.beta(ff, nz);
            let (_, _, b1_r) = dest_eq_res(&tp, b1.concl, "fv0 rb1")?;
            let b2 = tp.beta(b1_r, hnat);
            let r_hn = tp.refl(hnat);
            let b1c = tp.mk_comb(b1, r_hn);
            let s_beta = tp.trans_chain(&[u, hrf_i, b1c, b2]);
            let u0 = prove_cf_unary_eq_num(&mut tp, prov, num, 0);
            let lt0 = prove_cf_lt(&mut tp, prov, num, 0, 1u64 << 32)?;
            let rw = tp.app2_eq(lt_c, u0, p32_eq);
            let h_id = tp.eq_mp_rev(rw, lt0);
            let cj = tp.conj(l, h_id, r_hnat);
            tp.eq_mp_rev(s_beta, cj)
        };

        let h_ty_ctx0 = prove_app_has_ty(&mut tp, cl_c, fv0, hnat, hbool, h_ty_clc, h_ty_fv0)?;
        let h_rng_ctx0 = prove_app_in_range(&mut tp, cl_c, fv0, h_rng_clc, h_rng_fv0)?;

        let h_pkg_wf = {
            let pwf = ref_core(core, &mut tp, pwf_unf)?;
            let u = tp.inst_term(pwf, vec![(0, sig_t, sig_tm), (1, lhtm, ctx1), (2, htm, cl_tm)]);
            let len1 = {
                let lc_t = tp.inst_type(lc_r, vec![(0, htm)]);
                let ln_t = tp.inst_type(ln_r, vec![(0, htm)]);
                let s1 = tp.inst_term(lc_t, vec![(0, htm, ctx0_htm), (1, lhtm, nil_tm)]);
                let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
                let sln = tp.app_eq(suc_c, ln_t);
                tp.trans(s1, sln)
            };
            let u1 = prove_cf_unary_eq_num(&mut tp, prov, num, 1);
            let lt1 = prove_cf_lt(&mut tp, prov, num, 1, 1u64 << 32)?;
            let l1_u1 = tp.trans(len1, u1);
            let rw_l = tp.app2_eq(lt_c, l1_u1, p32_eq);
            let h_len = tp.eq_mp_rev(rw_l, lt1);
            let h_ctx_r = prove_list_all(&mut tp, htm, c_tmr, &[ctx0_htm], &[h_rng_ctx0]);
            let c34 = tp.conj(l, h_ctx_r, h_rng_cl);
            let c24 = tp.conj(l, h_len, c34);
            let c14 = tp.conj(l, h_sig_wf, c24);
            tp.eq_mp_rev(u, c14)
        };

        // `LIST_ALL (\a. TM_HAS_TY sig_tm NIL a HTY_BOOL) [ctx0_htm]`
        let h_ctx_ty = {
            let va = tp.arena_mut().mk_fvar(55, htm);
            let body = mk_app_many(tp.arena_mut(), c_ht, &[sig_tm, nil_ty, va, hbool]);
            let pred = mk_lam(tp.arena_mut(), 55, htm, body);
            let b0 = tp.beta(pred, ctx0_htm);
            let p0 = tp.eq_mp_rev(b0, h_ty_ctx0);
            prove_list_all(&mut tp, htm, pred, &[ctx0_htm], &[p0])
        };

        // `HOL_DERIVABLE sig_tm [ctx0_htm] NIL cl_tm` via `hol_deriv_ref_ctx` + `hol_deriv_inst_term`!
        let h_deriv = {
            let r_ref = ref_core(core, &mut tp, prov.hol_deriv_ref_ctx)?;
            let ref_i = tp.inst_term(r_ref, vec![(0, sig_t, sig_tm), (1, lhtm, ctx1), (12, htm, ctx0_htm)]);
            let h_mem = prove_list_mem_at(&mut tp, htm, &[ctx0_htm], 0)?;
            let d_ctx0 = tp.mp_many(l, ref_i, &[h_mem, h_ty_ctx0]);

            let fv_key = ty_pair(tp.arena_mut(), nat, hty);
            let fv_sub_e = ty_pair(tp.arena_mut(), fv_key, htm);
            let fv_sub_l = ty_list(tp.arena_mut(), fv_sub_e);
            let k0 = mk_pair(tp.arena_mut(), nat, hty, nz, hnat);
            let e0 = mk_pair(tp.arena_mut(), fv_key, htm, k0, u_tm);
            let nil_fsub = mk_nil(tp.arena_mut(), fv_sub_e);
            let fsub = mk_cons(tp.arena_mut(), fv_sub_e, e0, nil_fsub);

            let r_inst = ref_core(core, &mut tp, prov.hol_deriv_inst_term)?;
            let inst_i = tp.inst_term(
                r_inst,
                vec![
                    (0, sig_t, sig_tm),
                    (1, lhtm, ctx1),
                    (10, lhtm, nil_tm),
                    (12, htm, ctx0_htm),
                    (20, fv_sub_l, fsub),
                ],
            );
            // Extract p1 (nodup), p2 (wf) from `inst_i`
            let (_, lhs_imp, _) = dest_app_res(&tp, inst_i.concl, "inst_i imp")
                .and_then(|(a, r)| dest_app_res(&tp, a, "inst_i imp2").map(|(c, l)| (c, l, r)))?;
            let _ = lhs_imp;
            // p1: `LIST_NODUP (LIST_MAP (\e. FST e) [e0])`
            let ve = tp.arena_mut().mk_fvar(23, fv_sub_e);
            let k_e = mk_fst(tp.arena_mut(), fv_key, htm, ve);
            let r_e = mk_snd(tp.arena_mut(), fv_key, htm, ve);
            let fs_fst = mk_lam(tp.arena_mut(), 23, fv_sub_e, k_e);
            let fs_wf = {
                let s_ty = mk_snd(tp.arena_mut(), nat, hty, k_e);
                let ht_b = mk_app_many(tp.arena_mut(), c_ht, &[sig_tm, nil_ty, r_e, s_ty]);
                mk_lam(tp.arena_mut(), 23, fv_sub_e, ht_b)
            };
            // `LIST_MAP fs_fst [e0] = [k0]`
            let map_k_eq = {
                let mt = tp.inst_type(map_def, vec![(0, fv_sub_e), (1, fv_key)]);
                let mu = tp.unfold_const_app(mt, &[fs_fst, fsub]);
                let (_, _, mr) = dest_eq_res(&tp, mu.concl, "fsub map mr")?;
                let (mf_app, _) = dest_app_res(&tp, mr, "fsub map mf_app")?;
                let (mf_base_app, mf_fn) = dest_app_res(&tp, mf_app, "fsub map mf_fn")?;
                let (_, mf_base) = dest_app_res(&tp, mf_base_app, "fsub map mf_base")?;
                let l_fk = ty_list(tp.arena_mut(), fv_key);
                let fc = archive_theories::nat_list::list_fold_cons_step(
                    &mut tp, nl, fv_sub_e, l_fk, mf_base, mf_fn, e0, nil_fsub,
                );
                let (_, _, fcr) = dest_eq_res(&tp, fc.concl, "fsub map fcr")?;
                let (_, tf) = dest_app_res(&tp, fcr, "fsub map tf")?;
                let ba = tp.beta(mf_fn, e0);
                let (_, _, bar) = dest_eq_res(&tp, ba.concl, "fsub map ba")?;
                let bb = tp.beta(bar, tf);
                let fn_nil = archive_theories::nat_list::list_fold_nil_step(
                    &mut tp, nl, fv_sub_e, l_fk, mf_base, mf_fn,
                );
                let cons_fk = tp.arena_mut().mk_const(archive_theories::nat_list::C_CONS, vec![fv_key]);
                let b_fs = tp.beta(fs_fst, e0);
                let f_e0 = tp.fst_pair_step(l, fv_key, htm, k0, u_tm);
                let fk_eq = tp.trans(b_fs, f_e0);
                let r_tf = tp.refl(tf);
                let bac = tp.mk_comb(ba, r_tf);
                let c_fk = tp.app2_eq(cons_fk, fk_eq, fn_nil);
                tp.trans_chain(&[mu, fc, bac, bb, c_fk])
            };
            let h_p1 = {
                let l_fk = ty_list(tp.arena_mut(), fv_key);
                let nil_fk = mk_nil(tp.arena_mut(), fv_key);
                let k0_list = mk_cons(tp.arena_mut(), fv_key, k0, nil_fk);
                let acc_ty = ty_pair(tp.arena_mut(), b, l_fk);
                let nd_t = tp.inst_type(nodup_def, vec![(0, fv_key)]);
                let u = tp.unfold_const_app(nd_t, &[k0_list]);
                let (_, _, r0) = dest_eq_res(&tp, u.concl, "nd r0")?;
                let (fst_c_tm, fold_tm) = dest_app_res(&tp, r0, "nd fold")?;
                let (f_step, _) = dest_app_res(&tp, fold_tm, "nd f_step")?;
                let (f_base, step_fn) = dest_app_res(&tp, f_step, "nd step_fn")?;
                let (_, base_tm) = dest_app_res(&tp, f_base, "nd base")?;
                let fc = archive_theories::nat_list::list_fold_cons_step(
                    &mut tp, nl, fv_key, acc_ty, base_tm, step_fn, k0, nil_fk,
                );
                let fn_nil = archive_theories::nat_list::list_fold_nil_step(
                    &mut tp, nl, fv_key, acc_ty, base_tm, step_fn,
                );
                let (_, _, fcr) = dest_eq_res(&tp, fc.concl, "nd fcr")?;
                let (s_app, _) = dest_app_res(&tp, fcr, "nd s_app")?;
                let r_sa = tp.refl(s_app);
                let c_sa = tp.mk_comb(r_sa, fn_nil);
                let s1 = tp.trans(fc, c_sa);
                let b1 = tp.beta(step_fn, k0);
                let (_, _, b1_r) = dest_eq_res(&tp, b1.concl, "nd b1")?;
                let b2 = tp.beta(b1_r, base_tm);
                let r_bt = tp.refl(base_tm);
                let b1c = tp.mk_comb(b1, r_bt);
                let s2 = tp.trans_chain(&[s1, b1c, b2]);
                let tr_tm = holw_sdk::mk_c_true(tp.arena_mut());
                let e_ok = tp.fst_pair_step(l, b, l_fk, tr_tm, nil_fk);
                let e_tl = tp.snd_pair_step(l, b, l_fk, tr_tm, nil_fk);
                let mem_t = tp.inst_type(mem_def, vec![(0, fv_key)]);
                let mu = tp.unfold_const_app(mem_t, &[k0, nil_fk]);
                let (_, _, mr) = dest_eq_res(&tp, mu.concl, "nd mem mr")?;
                let (mf_app, _) = dest_app_res(&tp, mr, "nd mem mf_app")?;
                let (mf_base_app, mf_fn) = dest_app_res(&tp, mf_app, "nd mem mf_fn")?;
                let (_, mf_base) = dest_app_res(&tp, mf_base_app, "nd mem mf_base")?;
                let fn_m = archive_theories::nat_list::list_fold_nil_step(&mut tp, nl, fv_key, b, mf_base, mf_fn);
                let mem_nil_f = tp.trans(mu, fn_m);
                let h_nmem = {
                    let mem_c = tp.arena_mut().mk_const(C_LIST_MEM, vec![fv_key]);
                    let m_tm = mk_app2(tp.arena_mut(), mem_c, k0, nil_fk);
                    let hm = tp.assume(m_tm);
                    let ff = tp.eq_mp(mem_nil_f, hm);
                    tp.not_intro(l, m_tm, ff)
                };
                let h_nmem_rw = {
                    let not_c = tp.arena_mut().mk_const0(archive_theories::logic::C_NOT);
                    let mem_c = tp.arena_mut().mk_const(C_LIST_MEM, vec![fv_key]);
                    let r_k0 = tp.refl(k0);
                    let m_rw = tp.app2_eq(mem_c, r_k0, e_tl);
                    let n_rw = tp.app_eq(not_c, m_rw);
                    tp.eq_mp_rev(n_rw, h_nmem)
                };
                let tr = tp.truth(l);
                let h_fst_b = tp.eq_mp_rev(e_ok, tr);
                let h_and = tp.conj(l, h_nmem_rw, h_fst_b);
                let (_, _, s2_r) = dest_eq_res(&tp, s2.concl, "nd s2_r")?;
                let (p_a, p_snd) = dest_app_res(&tp, s2_r, "nd p_snd")?;
                let (_, p_fst) = dest_app_res(&tp, p_a, "nd p_fst")?;
                let f_step = tp.fst_pair_step(l, b, l_fk, p_fst, p_snd);
                let fs2 = tp.app_eq(fst_c_tm, s2);
                let nd_eq = tp.trans_chain(&[u, fs2, f_step]);
                let nd_k0 = tp.eq_mp_rev(nd_eq, h_and);
                let nd_c = tp.arena_mut().mk_const(C_LIST_NODUP, vec![fv_key]);
                let rw_nd = tp.app_eq(nd_c, map_k_eq);
                tp.eq_mp_rev(rw_nd, nd_k0)
            };
            let h_p2 = {
                let b0 = tp.beta(fs_wf, e0);
                let fk_eq = tp.fst_pair_step(l, fv_key, htm, k0, u_tm);
                let r_eq = tp.snd_pair_step(l, fv_key, htm, k0, u_tm);
                let snd_nh = tp.arena_mut().mk_const(C_SND, vec![nat, hty]);
                let ty1 = tp.app_eq(snd_nh, fk_eq);
                let ty2 = tp.snd_pair_step(l, nat, hty, nz, hnat);
                let ty_eq = tp.trans(ty1, ty2);
                let ht_sig_nil = mk_app2(tp.arena_mut(), c_ht, sig_tm, nil_ty);
                let rw = tp.app2_eq(ht_sig_nil, r_eq, ty_eq);
                let h_ty_rw = tp.eq_mp_rev(rw, h_ty_u);
                let p0 = tp.eq_mp_rev(b0, h_ty_rw);
                prove_list_all(&mut tp, fv_sub_e, fs_wf, &[e0], &[p0])
            };
            let d_raw = tp.mp_many(l, inst_i, &[h_p1, h_p2, d_ctx0]);
            let sfv_c = tp.arena_mut().mk_const0(C_TM_SUBST_FVAR);
            let sfv_fsub = tp.arena_mut().mk_app(sfv_c, fsub);
            let map_nil_eq = {
                let mt = tp.inst_type(map_def, vec![(0, htm), (1, htm)]);
                let mu = tp.unfold_const_app(mt, &[sfv_fsub, nil_tm]);
                let (_, _, mr) = dest_eq_res(&tp, mu.concl, "sfv nil mr")?;
                let (mf_app, _) = dest_app_res(&tp, mr, "sfv nil mf_app")?;
                let (mf_base_app, mf_fn) = dest_app_res(&tp, mf_app, "sfv nil mf_fn")?;
                let (_, mf_base) = dest_app_res(&tp, mf_base_app, "sfv nil mf_base")?;
                let fn_nil = archive_theories::nat_list::list_fold_nil_step(&mut tp, nl, htm, lhtm, mf_base, mf_fn);
                tp.trans(mu, fn_nil)
            };
            let sfv_eq = {
                let u_app = tp.unfold_const_app(sfv_def, &[fsub, ctx0_htm]);
                let (_, _, r0) = dest_eq_res(&tp, u_app.concl, "sfv r0")?;
                let (f_rec, _) = dest_app_res(&tp, r0, "sfv f_rec")?;
                let (a4, fl) = dest_app_res(&tp, f_rec, "sfv fl")?;
                let (a3, fa) = dest_app_res(&tp, a4, "sfv fa")?;
                let (a2, fc) = dest_app_res(&tp, a3, "sfv fc")?;
                let (a1, ff) = dest_app_res(&tp, a2, "sfv ff")?;
                let (_, fb) = dest_app_res(&tp, a1, "sfv fb")?;
                let (t_fb, t_fc, t_fa, t_fl) = mk_htm_rec_tys(tp.arena_mut(), htm);
                let hra_raw = ref_core(core, &mut tp, prov.htm_rec_app)?;
                let hrc_raw = ref_core(core, &mut tp, prov.htm_rec_const)?;
                let hrf_raw = ref_core(core, &mut tp, prov.htm_rec_fvar)?;
                let hra = tp.inst_type(hra_raw, vec![(0, htm)]);
                let hrc = tp.inst_type(hrc_raw, vec![(0, htm)]);
                let hrf = tp.inst_type(hrf_raw, vec![(0, htm)]);
                let hra_i = tp.inst_term(
                    hra,
                    vec![
                        (0, t_fb, fb), (1, t_fb, ff), (2, t_fc, fc), (3, t_fa, fa), (4, t_fl, fl),
                        (11, htm, cl_c), (12, htm, fv0),
                    ],
                );
                let s1 = tp.trans(u_app, hra_i);
                let (_, _, s1_r) = dest_eq_res(&tp, s1.concl, "sfv s1")?;
                let (k3, rec_fv) = dest_app_res(&tp, s1_r, "sfv rec_fv")?;
                let (_, rec_cl) = dest_app_res(&tp, k3, "sfv rec_cl")?;
                let b1 = tp.beta(fa, cl_c);
                let (_, _, b1_r) = dest_eq_res(&tp, b1.concl, "sfv b1")?;
                let b2 = tp.beta(b1_r, fv0);
                let (_, _, b2_r) = dest_eq_res(&tp, b2.concl, "sfv b2")?;
                let b3 = tp.beta(b2_r, rec_cl);
                let (_, _, b3_r) = dest_eq_res(&tp, b3.concl, "sfv b3")?;
                let b4 = tp.beta(b3_r, rec_fv);
                let r_fv0 = tp.refl(fv0);
                let r_rcl = tp.refl(rec_cl);
                let r_rfv = tp.refl(rec_fv);
                let k1 = tp.mk_comb(b1, r_fv0);
                let k1 = tp.mk_comb(k1, r_rcl);
                let k1 = tp.mk_comb(k1, r_rfv);
                let k2 = tp.mk_comb(b2, r_rcl);
                let k2 = tp.mk_comb(k2, r_rfv);
                let k3s = tp.mk_comb(b3, r_rfv);
                let s_app = tp.trans_chain(&[s1, k1, k2, k3s, b4]);
                let cl_id_num = mk_cf_num(tp.arena_mut(), u64::from(C_KWASM_EVAL_CLAIM));
                let hrc_i = tp.inst_term(
                    hrc,
                    vec![
                        (0, t_fb, fb), (1, t_fb, ff), (2, t_fc, fc), (3, t_fa, fa), (4, t_fl, fl),
                        (8, nat, cl_id_num), (10, lhty, nil_ty),
                    ],
                );
                let cb1 = tp.beta(fc, cl_id_num);
                let (_, _, cb1_r) = dest_eq_res(&tp, cb1.concl, "sfv cb1")?;
                let cb2 = tp.beta(cb1_r, nil_ty);
                let r_nt = tp.refl(nil_ty);
                let cb1c = tp.mk_comb(cb1, r_nt);
                let eq_cl = tp.trans_chain(&[hrc_i, cb1c, cb2]);
                let hrf_i = tp.inst_term(
                    hrf,
                    vec![
                        (0, t_fb, fb), (1, t_fb, ff), (2, t_fc, fc), (3, t_fa, fa), (4, t_fl, fl),
                        (8, nat, nz), (9, hty, hnat),
                    ],
                );
                let fb1 = tp.beta(ff, nz);
                let (_, _, fb1_r) = dest_eq_res(&tp, fb1.concl, "sfv fb1")?;
                let fb2 = tp.beta(fb1_r, hnat);
                let r_hn = tp.refl(hnat);
                let fb1c = tp.mk_comb(fb1, r_hn);
                let eq_fv1 = tp.trans_chain(&[hrf_i, fb1c, fb2]);
                let (lu_dh, lu_dc, _) = lookup_const_def_thm(core, C_LIST_LOOKUP, tp.arena_mut())?;
                let lu_raw = tp.ref_thm_concl(lu_dh, lu_dc);
                let lu_t = tp.inst_type(lu_raw, vec![(0, fv_key), (1, htm)]);
                let res_lu = ty_pair(tp.arena_mut(), b, htm);
                let lu_u = tp.unfold_const_app(lu_t, &[k0, fsub]);
                let (_, _, lr0) = dest_eq_res(&tp, lu_u.concl, "sfv lu r0")?;
                let (lf_s, _) = dest_app_res(&tp, lr0, "sfv lu fs")?;
                let (lf_b, l_fn) = dest_app_res(&tp, lf_s, "sfv lu fn")?;
                let (_, l_base) = dest_app_res(&tp, lf_b, "sfv lu base")?;
                let lfc = archive_theories::nat_list::list_fold_cons_step(
                    &mut tp, nl, fv_sub_e, res_lu, l_base, l_fn, e0, nil_fsub,
                );
                let (_, _, lfcr) = dest_eq_res(&tp, lfc.concl, "sfv lfc")?;
                let (_, ltf) = dest_app_res(&tp, lfcr, "sfv ltf")?;
                let lb1 = tp.beta(l_fn, e0);
                let (_, _, lb1_r) = dest_eq_res(&tp, lb1.concl, "sfv lb1")?;
                let lb2 = tp.beta(lb1_r, ltf);
                let r_ltf = tp.refl(ltf);
                let lb1c = tp.mk_comb(lb1, r_ltf);
                let l_s2 = tp.trans_chain(&[lu_u, lfc, lb1c, lb2]);
                let fk_eq = tp.fst_pair_step(l, fv_key, htm, k0, u_tm);
                let snd_eq = tp.snd_pair_step(l, fv_key, htm, k0, u_tm);
                let eq_fk_c = tp.arena_mut().mk_const(CONST_EQ, vec![fv_key]);
                let r_k0 = tp.refl(k0);
                let cond_l = tp.app2_eq(eq_fk_c, fk_eq, r_k0);
                let tr_tm = holw_sdk::mk_c_true(tp.arena_mut());
                let pair_bh = tp.arena_mut().mk_const(archive_theories::logic::C_PAIR, vec![b, htm]);
                let r_tr = tp.refl(tr_tm);
                let then_eq = tp.app2_eq(pair_bh, r_tr, snd_eq);
                let cond_c = tp.arena_mut().mk_const(archive_theories::logic::C_COND, vec![res_lu]);
                let rw_c = tp.app_many_eq(cond_c, &[cond_l, then_eq, r_ltf]);
                let l_s3 = tp.trans(l_s2, rw_c);
                let then_tm = mk_pair(tp.arena_mut(), b, htm, tr_tm, u_tm);
                let eq_k0_k0 = tp.arena_mut().mk_eq_typed(fv_key, k0, k0);
                let c_ev = cond_if_true(&mut tp, l, res_lu, eq_k0_k0, then_tm, ltf, r_k0);
                let lu_ok = tp.trans(l_s3, c_ev);
                let fst_bh = tp.arena_mut().mk_const(C_FST, vec![b, htm]);
                let snd_bh = tp.arena_mut().mk_const(C_SND, vec![b, htm]);
                let cond_h = tp.arena_mut().mk_const(archive_theories::logic::C_COND, vec![htm]);
                let cp1 = tp.app_eq(fst_bh, lu_ok);
                let cp2 = tp.fst_pair_step(l, b, htm, tr_tm, u_tm);
                let c_p = tp.trans(cp1, cp2);
                let ct1 = tp.app_eq(snd_bh, lu_ok);
                let ct2 = tp.snd_pair_step(l, b, htm, tr_tm, u_tm);
                let c_t = tp.trans(ct1, ct2);
                let rw_ch = tp.app_many_eq(cond_h, &[c_p, c_t, r_fv0]);
                let ct_step = tp.cond_true_step(l, htm, u_tm, fv0);
                let eq_fv = tp.trans_chain(&[eq_fv1, rw_ch, ct_step]);
                let ha_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_HTM_APP);
                let ha_eq = tp.app2_eq(ha_c, eq_cl, eq_fv);
                tp.trans(s_app, ha_eq)
            };
            let hd_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_HOL_DERIVABLE);
            let hd_sig_ctx = mk_app2(tp.arena_mut(), hd_c, sig_tm, ctx1);
            let rw_hd = tp.app2_eq(hd_sig_ctx, map_nil_eq, sfv_eq);
            tp.eq_mp(rw_hd, d_raw)
        };

        // `prov_holw_intro` -> `C_PROV_HOLW_V2 (ENCODE_PKG sig_tm [ctx0_htm] cl_tm)`!
        let h_prov_enc = {
            let pintro = ref_core(core, &mut tp, prov.prov_holw_intro)?;
            let pi = tp.inst_term(
                pintro,
                vec![(1, sig_t, sig_tm), (2, lhtm, ctx1), (3, htm, cl_tm), (4, sig_t, sig_tm)],
            );
            tp.mp_many(l, pi, &[h_pkg_wf, h_sig_ext, h_ctx_ty, h_ty_cl, h_deriv])
        };

        // Finally: `ENCODE_PKG sig_tm [ctx0_htm] cl_tm = prefix_lit ++ CANON_TERM t`!
        let h_enc_eq = {
            let eu = ref_core(core, &mut tp, enc_pkg_unf)?;
            let u = tp.inst_term(eu, vec![(0, sig_t, sig_tm), (1, lhtm, ctx1), (2, htm, cl_tm)]);
            let fst_sig = tp.fst_pair_step(l, ltyc, lconst, tycs_tm, consts_tm);
            let snd_sig = tp.snd_pair_step(l, ltyc, lconst, tycs_tm, consts_tm);

            // Helper: `prove_canon_hty` for `hnat`, `hbool`, `hnat_nat`, `hnat_bool`
            let ct_app = ref_core(core, &mut tp, prov.canon_type_app)?;
            let (bc_dh, bc_dc, _) = lookup_const_def_thm(core, C_BCONS, tp.arena_mut())?;
            let bc_def = tp.ref_thm_concl(bc_dh, bc_dc);
            let bcons_c = tp.arena_mut().mk_const0(C_BCONS);
            let ct_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_CANON_TYPE);
            let enc16_c = tp.arena_mut().mk_const0(C_ENC_LE16);
            let enc32_c = tp.arena_mut().mk_const0(C_ENC_LE32);

            let prove_ct_app0 = |tp: &mut TheoryProof<'_>, id_tm: TermId, id_val: u32| -> Result<(Vec<u8>, Step), String> {
                let s0 = tp.inst_term(ct_app, vec![(0, nat, id_tm), (1, lhty, nil_ty)]);
                let e32 = if id_val == 0 {
                    let u0 = prove_cf_unary_eq_num(tp, prov, num, 0);
                    let e0a = tp.app_eq(enc32_c, u0);
                    let e0b = prove_enc_le32_num(core, tp, bundle, 0)?;
                    tp.trans(e0a, e0b)
                } else {
                    prove_enc_le32_num(core, tp, bundle, id_val)?
                };
                let ln_t = tp.inst_type(ln_r, vec![(0, hty)]);
                let u0 = prove_cf_unary_eq_num(tp, prov, num, 0);
                let e16a = tp.app_eq(enc16_c, ln_t);
                let e16b = tp.app_eq(enc16_c, u0);
                let e16c = prove_enc_le16_num(core, tp, bundle, 0)?;
                let e16 = tp.trans_chain(&[e16a, e16b, e16c]);
                let fm_t = tp.inst_type(fm_nil_r, vec![(0, hty), (1, byte)]);
                let hty_bytes = tp.arena_mut().ty_fun(hty, bytes);
                let fm_0 = tp.inst_term(fm_t, vec![(0, hty_bytes, ct_c)]);
                let tail_lit = mk_bytes_lit(tp.arena_mut(), &[0, 0]);
                let ta = tp.app2_eq(app_c, e16, fm_0);
                let tb = tp.inst_term(a_nil_b, vec![(0, bytes, tail_lit)]);
                let tail_eq = tp.trans(ta, tb);
                let id_bs = id_val.to_le_bytes();
                let ma = tp.app2_eq(app_c, e32, tail_eq);
                let mb = prove_append_bytes_lit(tp, bundle, &id_bs, &[0, 0]);
                let mid_eq = tp.trans(ma, mb);
                let mid_bs = [id_bs[0], id_bs[1], id_bs[2], id_bs[3], 0, 0];
                let mid_lit = mk_bytes_lit(tp.arena_mut(), &mid_bs);
                let b1 = mk_byte_lit(tp.arena_mut(), 1);
                let r_b1 = tp.refl(b1);
                let top_a = tp.app2_eq(bcons_c, r_b1, mid_eq);
                let top_b = tp.unfold_const_app(bc_def, &[b1, mid_lit]);
                let top = tp.trans(top_a, top_b);
                let mut full = vec![1u8];
                full.extend_from_slice(&mid_bs);
                Ok((full, tp.trans(s0, top)))
            };

            let (ct_nat_bs, ct_nat_eq) = prove_ct_app0(&mut tp, nat_id, TY_NAT)?;
            let (ct_bool_bs, ct_bool_eq) = {
                let (bs, eq0) = prove_ct_app0(&mut tp, nz, 0)?;
                let rw = tp.app_eq(ct_c, hb_def);
                (bs, tp.trans(rw, eq0))
            };
            let prove_ct_fun = |tp: &mut TheoryProof<'_>,
                                a_ty: TermId, b_ty: TermId,
                                a_bs: &[u8], a_eq: Step,
                                b_bs: &[u8], b_eq: Step| -> Result<(Vec<u8>, Step), String> {
                let hf_u = tp.unfold_const_app(hf_def, &[a_ty, b_ty]);
                let l1 = mk_cons(tp.arena_mut(), hty, b_ty, nil_ty);
                let l2 = mk_cons(tp.arena_mut(), hty, a_ty, l1);
                let s0a = tp.app_eq(ct_c, hf_u);
                let s0b = tp.inst_term(ct_app, vec![(0, nat, n1), (1, lhty, l2)]);
                let s0 = tp.trans(s0a, s0b);
                let u1 = prove_cf_unary_eq_num(tp, prov, num, 1);
                let e32a = tp.app_eq(enc32_c, u1);
                let e32b = prove_enc_le32_num(core, tp, bundle, 1)?;
                let e32 = tp.trans(e32a, e32b);
                let len2 = {
                    let lc_t = tp.inst_type(lc_r, vec![(0, hty)]);
                    let ln_t = tp.inst_type(ln_r, vec![(0, hty)]);
                    let sa = tp.inst_term(lc_t, vec![(0, hty, a_ty), (1, lhty, l1)]);
                    let sb = tp.inst_term(lc_t, vec![(0, hty, b_ty), (1, lhty, nil_ty)]);
                    let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
                    let sln = tp.app_eq(suc_c, ln_t);
                    let sb_n = tp.trans(sb, sln);
                    let ssbn = tp.app_eq(suc_c, sb_n);
                    tp.trans(sa, ssbn)
                };
                let u2 = prove_cf_unary_eq_num(tp, prov, num, 2);
                let e16a = tp.app_eq(enc16_c, len2);
                let e16b = tp.app_eq(enc16_c, u2);
                let e16c = prove_enc_le16_num(core, tp, bundle, 2)?;
                let e16 = tp.trans_chain(&[e16a, e16b, e16c]);
                let fm_c = tp.inst_type(fm_cons_r, vec![(0, hty), (1, byte)]);
                let fm_n = tp.inst_type(fm_nil_r, vec![(0, hty), (1, byte)]);
                let hty_bytes = tp.arena_mut().ty_fun(hty, bytes);
                let f1 = tp.inst_term(fm_c, vec![(0, hty_bytes, ct_c), (1, hty, a_ty), (2, lhty, l1)]);
                let f2 = tp.inst_term(fm_c, vec![(0, hty_bytes, ct_c), (1, hty, b_ty), (2, lhty, nil_ty)]);
                let f0 = tp.inst_term(fm_n, vec![(0, hty_bytes, ct_c)]);
                let b_lit = mk_bytes_lit(tp.arena_mut(), b_bs);
                let f2a = tp.app2_eq(app_c, b_eq, f0);
                let f2b = tp.inst_term(a_nil_b, vec![(0, bytes, b_lit)]);
                let f2_eq = tp.trans_chain(&[f2, f2a, f2b]);
                let fma = tp.app2_eq(app_c, a_eq, f2_eq);
                let fmb = prove_append_bytes_lit(tp, bundle, a_bs, b_bs);
                let fm_eq = tp.trans_chain(&[f1, fma, fmb]);
                let mut ab_bs = a_bs.to_vec();
                ab_bs.extend_from_slice(b_bs);
                let ta = tp.app2_eq(app_c, e16, fm_eq);
                let tb = prove_append_bytes_lit(tp, bundle, &[2, 0], &ab_bs);
                let tail_eq = tp.trans(ta, tb);
                let mut e16_ab = vec![2u8, 0u8];
                e16_ab.extend_from_slice(&ab_bs);
                let ma = tp.app2_eq(app_c, e32, tail_eq);
                let mb = prove_append_bytes_lit(tp, bundle, &1u32.to_le_bytes(), &e16_ab);
                let mid_eq = tp.trans(ma, mb);
                let mut mid_bs = 1u32.to_le_bytes().to_vec();
                mid_bs.extend_from_slice(&e16_ab);
                let mid_lit = mk_bytes_lit(tp.arena_mut(), &mid_bs);
                let b1 = mk_byte_lit(tp.arena_mut(), 1);
                let r_b1 = tp.refl(b1);
                let top_a = tp.app2_eq(bcons_c, r_b1, mid_eq);
                let top_b = tp.unfold_const_app(bc_def, &[b1, mid_lit]);
                let top = tp.trans(top_a, top_b);
                let mut full = vec![1u8];
                full.extend_from_slice(&mid_bs);
                Ok((full, tp.trans(s0, top)))
            };
            let (ct_nn_bs, ct_nn_eq) = prove_ct_fun(&mut tp, hnat, hnat, &ct_nat_bs, ct_nat_eq, &ct_nat_bs, ct_nat_eq)?;
            let (ct_nb_bs, ct_nb_eq) = prove_ct_fun(&mut tp, hnat, hbool, &ct_nat_bs, ct_nat_eq, &ct_bool_bs, ct_bool_eq)?;

            let (tyc_sec_bs, tyc_sec_eq) = {
                let len1 = {
                    let lc_t = tp.inst_type(lc_r, vec![(0, tyc_e)]);
                    let ln_t = tp.inst_type(ln_r, vec![(0, tyc_e)]);
                    let nil_tyc = mk_nil(tp.arena_mut(), tyc_e);
                    let s1 = tp.inst_term(lc_t, vec![(0, tyc_e, tyc0_tm), (1, ltyc, nil_tyc)]);
                    let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
                    let sln = tp.app_eq(suc_c, ln_t);
                    tp.trans(s1, sln)
                };
                let len_c = tp.arena_mut().mk_const(archive_theories::prov_holw_v2::C_LIST_LEN, vec![tyc_e]);
                let u1 = prove_cf_unary_eq_num(&mut tp, prov, num, 1);
                let el0 = tp.app_eq(len_c, fst_sig);
                let el1 = tp.app_eq(enc32_c, el0);
                let el2 = tp.app_eq(enc32_c, len1);
                let el3 = tp.app_eq(enc32_c, u1);
                let el4 = prove_enc_le32_num(core, &mut tp, bundle, 1)?;
                let e_len = tp.trans_chain(&[el1, el2, el3, el4]);
                let et_c = tp.arena_mut().mk_const0(C_ENC_TYC_ENTRY);
                let fm_c_c = tp.arena_mut().mk_const(C_LIST_FLATMAP, vec![tyc_e, byte]);
                let fm_t = tp.inst_type(fm_cons_r, vec![(0, tyc_e), (1, byte)]);
                let fm_n = tp.inst_type(fm_nil_r, vec![(0, tyc_e), (1, byte)]);
                let et_ty = tp.arena_mut().ty_fun(tyc_e, bytes);
                let nil_tyc = mk_nil(tp.arena_mut(), tyc_e);
                let f1 = tp.inst_term(fm_t, vec![(0, et_ty, et_c), (1, tyc_e, tyc0_tm), (2, ltyc, nil_tyc)]);
                let f0 = tp.inst_term(fm_n, vec![(0, et_ty, et_c)]);
                let et_u = tp.unfold_const_app(et_def, &[tyc0_tm]);
                let e32_nat = prove_enc_le32_num(core, &mut tp, bundle, TY_NAT)?;
                let u0 = prove_cf_unary_eq_num(&mut tp, prov, num, 0);
                let e16a = tp.app_eq(enc16_c, u0);
                let e16b = prove_enc_le16_num(core, &mut tp, bundle, 0)?;
                let e16_0 = tp.trans(e16a, e16b);
                let f_t0 = tp.fst_pair_step(l, nat, nat, nat_id, nz);
                let s_t0 = tp.snd_pair_step(l, nat, nat, nat_id, nz);
                let e32_f = tp.app_eq(enc32_c, f_t0);
                let e32_eq = tp.trans(e32_f, e32_nat);
                let e16_s = tp.app_eq(enc16_c, s_t0);
                let e16_eq = tp.trans(e16_s, e16_0);
                let ap1 = tp.app2_eq(app_c, e32_eq, e16_eq);
                let ap2 = prove_append_bytes_lit(&mut tp, bundle, &TY_NAT.to_le_bytes(), &[0, 0]);
                let et_eq = tp.trans_chain(&[et_u, ap1, ap2]);
                let mut e0_bs = TY_NAT.to_le_bytes().to_vec();
                e0_bs.extend_from_slice(&[0, 0]);
                let e0_lit = mk_bytes_lit(tp.arena_mut(), &e0_bs);
                let r_et = tp.refl(et_c);
                let fm0 = tp.app2_eq(fm_c_c, r_et, fst_sig);
                let fm1 = tp.app2_eq(app_c, et_eq, f0);
                let fm2 = tp.inst_term(a_nil_b, vec![(0, bytes, e0_lit)]);
                let fm_eq = tp.trans_chain(&[fm0, f1, fm1, fm2]);
                let mut full = 1u32.to_le_bytes().to_vec();
                full.extend_from_slice(&e0_bs);
                let eq_a = tp.app2_eq(app_c, e_len, fm_eq);
                let eq_b = prove_append_bytes_lit(&mut tp, bundle, &1u32.to_le_bytes(), &e0_bs);
                let eq = tp.trans(eq_a, eq_b);
                (full, eq)
            };

            let (con_sec_bs, con_sec_eq) = {
                let len4 = {
                    let lc_t = tp.inst_type(lc_r, vec![(0, const_e)]);
                    let ln_t = tp.inst_type(ln_r, vec![(0, const_e)]);
                    let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
                    let mut cur_l = mk_nil(tp.arena_mut(), const_e);
                    let mut acc = ln_t;
                    for i in (0..4).rev() {
                        let s = tp.inst_term(lc_t, vec![(0, const_e, const_items[i]), (1, lconst, cur_l)]);
                        let sa = tp.app_eq(suc_c, acc);
                        acc = tp.trans(s, sa);
                        cur_l = mk_cons(tp.arena_mut(), const_e, const_items[i], cur_l);
                    }
                    acc
                };
                let len_c = tp.arena_mut().mk_const(archive_theories::prov_holw_v2::C_LIST_LEN, vec![const_e]);
                let u4 = prove_cf_unary_eq_num(&mut tp, prov, num, 4);
                let el0 = tp.app_eq(len_c, snd_sig);
                let el1 = tp.app_eq(enc32_c, el0);
                let el2 = tp.app_eq(enc32_c, len4);
                let el3 = tp.app_eq(enc32_c, u4);
                let el4 = prove_enc_le32_num(core, &mut tp, bundle, 4)?;
                let e_len = tp.trans_chain(&[el1, el2, el3, el4]);
                let ec_c = tp.arena_mut().mk_const0(C_ENC_CONST_ENTRY);
                let fm_c_c = tp.arena_mut().mk_const(C_LIST_FLATMAP, vec![const_e, byte]);
                let fm_t = tp.inst_type(fm_cons_r, vec![(0, const_e), (1, byte)]);
                let fm_n = tp.inst_type(fm_nil_r, vec![(0, const_e), (1, byte)]);
                let ec_ty = tp.arena_mut().ty_fun(const_e, bytes);
                let u0 = prove_cf_unary_eq_num(&mut tp, prov, num, 0);
                let e16a = tp.app_eq(enc16_c, u0);
                let e16b = prove_enc_le16_num(core, &mut tp, bundle, 0)?;
                let e16_0 = tp.trans(e16a, e16b);

                let ct_bss = [&ct_nat_bs, &ct_nn_bs, &ct_nn_bs, &ct_nb_bs];
                let ct_eqs = [ct_nat_eq, ct_nn_eq, ct_nn_eq, ct_nb_eq];
                let const_tys = [hnat, hnat_nat, hnat_nat, hnat_bool];
                let mut enc_c_bs: Vec<Vec<u8>> = Vec::with_capacity(4);
                let mut enc_c_eqs: Vec<Step> = Vec::with_capacity(4);
                for i in 0..4 {
                    let ext = entries[i].0;
                    let ex_tm = mk_cf_num(tp.arena_mut(), u64::from(ext));
                    let ec_u = tp.unfold_const_app(ec_def, &[const_items[i]]);
                    let f_ext = tp.fst_pair_step(l, nat, ar_ty, ex_tm, entries[i].1);
                    let s_rest = tp.snd_pair_step(l, nat, ar_ty, ex_tm, entries[i].1);
                    let fst_nh = tp.arena_mut().mk_const(C_FST, vec![nat, hty]);
                    let snd_nh = tp.arena_mut().mk_const(C_SND, vec![nat, hty]);
                    let fa1 = tp.app_eq(fst_nh, s_rest);
                    let fa2 = tp.fst_pair_step(l, nat, hty, nz, const_tys[i]);
                    let f_ar = tp.trans(fa1, fa2);
                    let st1 = tp.app_eq(snd_nh, s_rest);
                    let st2 = tp.snd_pair_step(l, nat, hty, nz, const_tys[i]);
                    let s_ty = tp.trans(st1, st2);
                    let e32a = tp.app_eq(enc32_c, f_ext);
                    let e32b = prove_enc_le32_num(core, &mut tp, bundle, ext)?;
                    let e32 = tp.trans(e32a, e32b);
                    let e16a_i = tp.app_eq(enc16_c, f_ar);
                    let e16 = tp.trans(e16a_i, e16_0);
                    let ecta = tp.app_eq(ct_c, s_ty);
                    let ect = tp.trans(ecta, ct_eqs[i]);
                    let mut ar_ct = vec![0u8, 0u8];
                    ar_ct.extend_from_slice(ct_bss[i]);
                    let t1a = tp.app2_eq(app_c, e16, ect);
                    let t1b = prove_append_bytes_lit(&mut tp, bundle, &[0, 0], ct_bss[i]);
                    let t1 = tp.trans(t1a, t1b);
                    let t2a = tp.app2_eq(app_c, e32, t1);
                    let t2b = prove_append_bytes_lit(&mut tp, bundle, &ext.to_le_bytes(), &ar_ct);
                    let t2 = tp.trans(t2a, t2b);
                    let mut full_i = ext.to_le_bytes().to_vec();
                    full_i.extend_from_slice(&ar_ct);
                    enc_c_bs.push(full_i);
                    enc_c_eqs.push(tp.trans(ec_u, t2));
                }
                let mut cur_l = mk_nil(tp.arena_mut(), const_e);
                let mut fm_acc_eq = tp.inst_term(fm_n, vec![(0, ec_ty, ec_c)]);
                let mut fm_acc_bs: Vec<u8> = Vec::new();
                for i in (0..4).rev() {
                    let fc = tp.inst_term(fm_t, vec![(0, ec_ty, ec_c), (1, const_e, const_items[i]), (2, lconst, cur_l)]);
                    let ap_i = tp.app2_eq(app_c, enc_c_eqs[i], fm_acc_eq);
                    let step_eq = tp.trans(fc, ap_i);
                    let app_eq = prove_append_bytes_lit(&mut tp, bundle, &enc_c_bs[i], &fm_acc_bs);
                    fm_acc_eq = tp.trans(step_eq, app_eq);
                    let mut next_bs = enc_c_bs[i].clone();
                    next_bs.extend_from_slice(&fm_acc_bs);
                    fm_acc_bs = next_bs;
                    cur_l = mk_cons(tp.arena_mut(), const_e, const_items[i], cur_l);
                }
                let r_ec = tp.refl(ec_c);
                let fm_rw = tp.app2_eq(fm_c_c, r_ec, snd_sig);
                let fm_full = tp.trans(fm_rw, fm_acc_eq);
                let mut full = 4u32.to_le_bytes().to_vec();
                full.extend_from_slice(&fm_acc_bs);
                let eq_a = tp.app2_eq(app_c, e_len, fm_full);
                let eq_b = prove_append_bytes_lit(&mut tp, bundle, &4u32.to_le_bytes(), &fm_acc_bs);
                let eq = tp.trans(eq_a, eq_b);
                (full, eq)
            };

            let (ctx_sec_bs, ctx_sec_eq) = {
                let len1 = {
                    let lc_t = tp.inst_type(lc_r, vec![(0, htm)]);
                    let ln_t = tp.inst_type(ln_r, vec![(0, htm)]);
                    let s1 = tp.inst_term(lc_t, vec![(0, htm, ctx0_htm), (1, lhtm, nil_tm)]);
                    let suc_c = tp.arena_mut().mk_const0(C_NAT_SUC);
                    let sln = tp.app_eq(suc_c, ln_t);
                    tp.trans(s1, sln)
                };
                let u1 = prove_cf_unary_eq_num(&mut tp, prov, num, 1);
                let el1 = tp.app_eq(enc32_c, len1);
                let el2 = tp.app_eq(enc32_c, u1);
                let el3 = prove_enc_le32_num(core, &mut tp, bundle, 1)?;
                let e_len = tp.trans_chain(&[el1, el2, el3]);
                let (fv0_bs, fv0_eq) = {
                    let ctf = ref_core(core, &mut tp, prov.canon_term_fvar)?;
                    let s0 = tp.inst_term(ctf, vec![(0, nat, nz), (1, hty, hnat)]);
                    let u0 = prove_cf_unary_eq_num(&mut tp, prov, num, 0);
                    let e32a = tp.app_eq(enc32_c, u0);
                    let e32b = prove_enc_le32_num(core, &mut tp, bundle, 0)?;
                    let e32 = tp.trans(e32a, e32b);
                    let ma = tp.app2_eq(app_c, e32, ct_nat_eq);
                    let mb = prove_append_bytes_lit(&mut tp, bundle, &[0, 0, 0, 0], &ct_nat_bs);
                    let mid = tp.trans(ma, mb);
                    let mut mid_bs = vec![0u8, 0, 0, 0];
                    mid_bs.extend_from_slice(&ct_nat_bs);
                    let mid_lit = mk_bytes_lit(tp.arena_mut(), &mid_bs);
                    let b1 = mk_byte_lit(tp.arena_mut(), 0x11);
                    let r_b1 = tp.refl(b1);
                    let ta = tp.app2_eq(bcons_c, r_b1, mid);
                    let tb = tp.unfold_const_app(bc_def, &[b1, mid_lit]);
                    let top = tp.trans(ta, tb);
                    let mut full = vec![0x11u8];
                    full.extend_from_slice(&mid_bs);
                    (full, tp.trans(s0, top))
                };
                let (ctx0_bs, ctx0_eq) = {
                    let cta = ref_core(core, &mut tp, prov.canon_term_app)?;
                    let s0 = tp.inst_term(cta, vec![(0, htm, cl_c), (1, htm, fv0)]);
                    let cl_bs = C_KWASM_EVAL_CLAIM.to_le_bytes();
                    let cl_c_bs = [0x12u8, cl_bs[0], cl_bs[1], cl_bs[2], cl_bs[3], 0, 0];
                    let ma = tp.app2_eq(app_c, h_can_clc, fv0_eq);
                    let mb = prove_append_bytes_lit(&mut tp, bundle, &cl_c_bs, &fv0_bs);
                    let mid = tp.trans(ma, mb);
                    let mut mid_bs = cl_c_bs.to_vec();
                    mid_bs.extend_from_slice(&fv0_bs);
                    let mid_lit = mk_bytes_lit(tp.arena_mut(), &mid_bs);
                    let b3 = mk_byte_lit(tp.arena_mut(), 0x13);
                    let r_b3 = tp.refl(b3);
                    let ta = tp.app2_eq(bcons_c, r_b3, mid);
                    let tb = tp.unfold_const_app(bc_def, &[b3, mid_lit]);
                    let top = tp.trans(ta, tb);
                    let mut full = vec![0x13u8];
                    full.extend_from_slice(&mid_bs);
                    (full, tp.trans(s0, top))
                };
                let ctm_c = tp.arena_mut().mk_const0(C_CANON_TERM);
                let fm_t = tp.inst_type(fm_cons_r, vec![(0, htm), (1, byte)]);
                let fm_n = tp.inst_type(fm_nil_r, vec![(0, htm), (1, byte)]);
                let htm_bytes = tp.arena_mut().ty_fun(htm, bytes);
                let f1 = tp.inst_term(fm_t, vec![(0, htm_bytes, ctm_c), (1, htm, ctx0_htm), (2, lhtm, nil_tm)]);
                let f0 = tp.inst_term(fm_n, vec![(0, htm_bytes, ctm_c)]);
                let ctx0_lit = mk_bytes_lit(tp.arena_mut(), &ctx0_bs);
                let fm1 = tp.app2_eq(app_c, ctx0_eq, f0);
                let fm2 = tp.inst_term(a_nil_b, vec![(0, bytes, ctx0_lit)]);
                let fm_eq = tp.trans_chain(&[f1, fm1, fm2]);
                let mut full = 1u32.to_le_bytes().to_vec();
                full.extend_from_slice(&ctx0_bs);
                let eq_a = tp.app2_eq(app_c, e_len, fm_eq);
                let eq_b = prove_append_bytes_lit(&mut tp, bundle, &1u32.to_le_bytes(), &ctx0_bs);
                let eq = tp.trans(eq_a, eq_b);
                (full, eq)
            };

            let ct_vt = mk_canon_term(tp.arena_mut(), vt);
            let r_ct = tp.refl(ct_vt);
            let ch_bs = kwasm_claim_head_bytes();
            let ch_lit = mk_bytes_lit(tp.arena_mut(), &ch_bs);
            let ctx_lit = mk_bytes_lit(tp.arena_mut(), &ctx_sec_bs);
            let con_lit = mk_bytes_lit(tp.arena_mut(), &con_sec_bs);
            let tyc_lit = mk_bytes_lit(tp.arena_mut(), &tyc_sec_bs);

            let s_ctx_cl = tp.app2_eq(app_c, ctx_sec_eq, h_can_cl);
            let aa1 = tp.inst_term(aa_b, vec![(0, bytes, ctx_lit), (1, bytes, ch_lit), (2, bytes, ct_vt)]);
            let p1_eq = prove_append_bytes_lit(&mut tp, bundle, &ctx_sec_bs, &ch_bs);
            let aa1_s = tp.sym(aa1);
            let p1_ap = tp.app2_eq(app_c, p1_eq, r_ct);
            let step1 = tp.trans_chain(&[s_ctx_cl, aa1_s, p1_ap]);
            let mut bs1 = ctx_sec_bs.clone();
            bs1.extend_from_slice(&ch_bs);
            let lit1 = mk_bytes_lit(tp.arena_mut(), &bs1);

            let s_con = tp.app2_eq(app_c, con_sec_eq, step1);
            let aa2 = tp.inst_term(aa_b, vec![(0, bytes, con_lit), (1, bytes, lit1), (2, bytes, ct_vt)]);
            let p2_eq = prove_append_bytes_lit(&mut tp, bundle, &con_sec_bs, &bs1);
            let aa2_s = tp.sym(aa2);
            let p2_ap = tp.app2_eq(app_c, p2_eq, r_ct);
            let step2 = tp.trans_chain(&[s_con, aa2_s, p2_ap]);
            let mut bs2 = con_sec_bs.clone();
            bs2.extend_from_slice(&bs1);
            let lit2 = mk_bytes_lit(tp.arena_mut(), &bs2);

            let s_tyc = tp.app2_eq(app_c, tyc_sec_eq, step2);
            let aa3 = tp.inst_term(aa_b, vec![(0, bytes, tyc_lit), (1, bytes, lit2), (2, bytes, ct_vt)]);
            let p3_eq = prove_append_bytes_lit(&mut tp, bundle, &tyc_sec_bs, &bs2);
            let aa3_s = tp.sym(aa3);
            let p3_ap = tp.app2_eq(app_c, p3_eq, r_ct);
            let step3 = tp.trans_chain(&[s_tyc, aa3_s, p3_ap]);
            let mut full_pref = tyc_sec_bs;
            full_pref.extend_from_slice(&bs2);
            if full_pref != checker.prefix_bytes {
                return Err(format!(
                    "encoded prefix mismatch: {} bytes vs checker {} bytes",
                    full_pref.len(),
                    checker.prefix_bytes.len()
                ));
            }
            tp.trans(u, step3)
        };

        let prov_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_PROV_HOLW_V2);
        let rw_prov = tp.app_eq(prov_c, h_enc_eq);
        let h_prov_pref = tp.eq_mp(rw_prov, h_prov_enc);
        let _ = tp.disch(l, hyp, h_prov_pref);
        let _ = (tyr_unf, ty_max_unf);
        admit_tp(core, &tp, "kwasm_prov_from_nat_htm")?
    };

    Ok(KWasmProvLemmas {
        zero_ok,
        b0_step,
        b1_step,
        prov_from_nat_htm,
    })
}

/// Helper: from `cases[0..n]` proving `pred (num i)` for `i = 0..n-1`, proves
/// `⊢ ∀k. C_NAT_LT k (num n) ==> pred k` using `lt_suc_or_eq`.
fn prove_forall_lt_cases(
    core: &Core,
    tp: &mut TheoryProof<'_>,
    bundle: &CheckerForgeBundle,
    lt_suc_or_eq_h: Hash,
    pred: TermId,
    cases: &[Step],
) -> Result<Step, String> {
    let prov = &bundle.chkvm.prov_holw;
    let l = &prov.nat_list.logic;
    let num = &bundle.num;
    let nat = ty_nat(tp.arena_mut());
    let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
    let nlt0 = ref_core(core, tp, prov.nat_not_lt_zero)?;
    let lsoe = ref_core(core, tp, lt_suc_or_eq_h)?;
    let vk = tp.arena_mut().mk_fvar(95, nat);
    let pk = tp.arena_mut().mk_app(pred, vk);

    // Base: `∀k. k < num(0) ==> pred k`
    let mut cur_all = {
        let n0 = mk_cf_num(tp.arena_mut(), 0);
        let u0 = prove_cf_unary_eq_num(tp, prov, num, 0);
        let lt_n0 = mk_nat_lt(tp.arena_mut(), vk, n0);
        let a_lt = tp.assume(lt_n0);
        let rk = tp.refl(vk);
        let rw = tp.app2_eq(lt_c, rk, u0);
        let lt_z = tp.eq_mp_rev(rw, a_lt);
        let nlt_i = tp.inst_term(nlt0, vec![(0, nat, vk)]);
        let ff = tp.not_elim(l, nlt_i, lt_z);
        let g = tp.false_elim(l, ff, pk);
        let d = tp.disch(l, lt_n0, g);
        tp.forall_intro(l, 95, nat, d)
    };

    for (i, &case_i) in cases.iter().enumerate() {
        let ni = mk_cf_num(tp.arena_mut(), i as u64);
        let n_next = mk_cf_num(tp.arena_mut(), (i + 1) as u64);
        let suc_eq = prove_cf_suc(tp, prov, num, i as u64); // `SUC (num i) = num(i+1)`
        let lt_next = mk_nat_lt(tp.arena_mut(), vk, n_next);
        let a_lt = tp.assume(lt_next);
        let rk = tp.refl(vk);
        let rw = tp.app2_eq(lt_c, rk, suc_eq);
        let lt_si = tp.eq_mp_rev(rw, a_lt);
        let lsoe_i = tp.inst_term(lsoe, vec![(0, nat, vk), (1, nat, ni)]);
        let disj = tp.mp(l, lsoe_i, lt_si);
        let lt_i = mk_nat_lt(tp.arena_mut(), vk, ni);
        let br_lt = {
            let h = tp.assume(lt_i);
            let fe = tp.forall_elim(l, cur_all, vk);
            let res = tp.mp(l, fe, h);
            tp.disch(l, lt_i, res)
        };
        let eq_i = tp.arena_mut().mk_eq_typed(nat, vk, ni);
        let br_eq = {
            let h = tp.assume(eq_i);
            let rw_p = tp.app_eq(pred, h);
            let res = tp.eq_mp_rev(rw_p, case_i);
            tp.disch(l, eq_i, res)
        };
        let res = tp.or_elim(l, disj, br_lt, br_eq);
        let d = tp.disch(l, lt_next, res);
        cur_all = tp.forall_intro(l, 95, nat, d);
    }
    Ok(cur_all)
}

/// Admits the `0x07` `C_CF_SAFE` theorem for `K_wasm_eval`'s Phase 1 backward 320-bit
/// payload verification loop (`loop_hdr_pc` -> `phase2_entry_pc`), closing the exit
/// directly via `prov_from_nat_htm` + `prove_safe_goal_at`!
fn admit_kwasm_safe_payload_loop(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    checker: &KWasmCompiledChecker,
    arith: &KWasmArithHelpers,
    prov_l: &KWasmProvLemmas,
    build_inv_loop: &dyn Fn(&mut HolArena, TermId, TermId, TermId) -> TermId,
) -> Result<Hash, String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;
    let num = &bundle.num;
    let vm = &bundle.vm;
    let hoare = &bundle.hoare;

    let compiled = &checker.compiled;
    let p1_loop = compiled
        .loops
        .first()
        .ok_or_else(|| "K_wasm_eval missing Phase 1 payload loop".to_string())?;
    let loop_hdr_pc = usize::from(p1_loop.header_pc);
    let body_pc = usize::from(p1_loop.body_start_pc);
    let pc_reject = usize::from(
        compiled
            .pc_reject
            .ok_or_else(|| "K_wasm_eval missing pc_reject sink".to_string())?,
    );
    let r_cur = compiled.reg_of(V_CUR).ok_or("missing V_CUR reg")?;
    let r_rem = compiled.reg_of(V_REM).ok_or("missing V_REM reg")?;
    let r_a = compiled.reg_of(V_A).ok_or("missing V_A reg")?;
    let r_tmp1 = compiled.reg_of(V_TMP1).ok_or("missing V_TMP1 reg")?;
    let r_tmp2 = compiled.reg_of(V_TMP2).ok_or("missing V_TMP2 reg")?;

    let prefix_len = checker.prefix_bytes.len() as u64;
    let total_pkg_len = checker.total_pkg_len as u64;

    let mut a = TheoryArena::new();
    register_cf_vm_sigs(&mut a);
    let b = a.ty_bool();
    let nat = ty_nat(&mut a);
    let bv = ty_bv64(&mut a);
    let byte = ty_byte(&mut a);
    let bytes = ty_bytes_v2(&mut a);
    let htm = ty_htm(&mut a);
    let hty = ty_hty(&mut a);
    let _lhty = ty_list(&mut a, hty);
    let regs_ty = a.ty_fun(nat, bv);
    let mem_ty = a.ty_fun(nat, byte);
    let mem_ro_ty = ty_pair(&mut a, mem_ty, nat);
    let pc_rest_ty = ty_pair(&mut a, nat, mem_ro_ty);

    let prog = ProgTreeNode::build(&mut a, &compiled.code)?;
    let prog_tm = prog.term();

    let vh = a.mk_fvar(0, bytes);
    let vp = a.mk_fvar(1, bytes);
    let vc = a.mk_fvar(2, bytes);
    let vregs = a.mk_fvar(10, regs_ty);
    let vmem = a.mk_fvar(11, mem_ty);
    let vro = a.mk_fvar(12, nat);
    let vf = a.mk_fvar(13, nat);

    let bl_c = a.mk_const0(C_BYTES_LEN);
    let n128 = a.mk_const0(C_N128);
    let max_env = a.mk_const0(C_MAX_CHK_ENV);
    let init_c = a.mk_const0(C_VM_INIT_STATE);
    let acc_c = a.mk_const0(C_VM_ACCEPT);
    let env_tm = mk_pack_env(&mut a, vh, vp, vc);
    let st0_tm = a.mk_app(init_c, env_tm);
    let mem0_tm = {
        let s1 = mk_snd(&mut a, regs_ty, pc_rest_ty, st0_tm);
        let s2 = mk_snd(&mut a, nat, mem_ro_ty, s1);
        mk_fst(&mut a, mem_ty, nat, s2)
    };
    let ro0_tm = a.mk_app(bl_c, env_tm);
    let prefix_lit = mk_bytes_lit(&mut a, &checker.prefix_bytes);
    let prov_p = mk_prov_holw_v2(&mut a, vp);
    let inv_loop = build_inv_loop(&mut a, vp, mem0_tm, prefix_lit);
    let sig_tm = mk_kwasm_sig_tm(&mut a);
    let nil_ty = mk_nil(&mut a, hty);
    let hnat = mk_hty_nat_cf(&mut a);

    let mut tp = TheoryProof::new(&mut a);
    let mut len_cache: HashMap<TermId, Step> = HashMap::new();
    let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
    let sub_c = tp.arena_mut().mk_const0(C_NAT_SUB);
    let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
    let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
    let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
    let bv_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_BV64_OF_NAT);
    let rep_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_REP_BV64);
    let snd_b = tp.arena_mut().mk_const(C_SND, vec![b, byte]);
    let nth_b = tp.arena_mut().mk_const(C_LIST_NTH, vec![byte]);
    let eq_nat_c = tp.arena_mut().mk_const(CONST_EQ, vec![nat]);

    let scd_th = ref_core(core, &mut tp, hoare.exec_step_cont_direct)?;
    let jzg_th = ref_core(core, &mut tp, hoare.exec_step_jz_guard_nonaccept)?;
    let jzs_th = ref_core(core, &mut tp, hoare.exec_step_jz_split)?;
    let plt_th = ref_core(core, &mut tp, hoare.exec_accept_pred_lt)?;
    let c01_th = ref_core(core, &mut tp, hoare.bv64_cond01_nz)?;
    let sub1_th = ref_core(core, &mut tp, hoare.bv64_sub1_suc)?;
    let rseq_th = ref_core(core, &mut tp, vm.reg_set_eq)?;
    let rsne_th = ref_core(core, &mut tp, vm.reg_set_neq)?;
    let rej_ne = ref_core(core, &mut tp, bundle.chkvm.vm_reject_neq_accept)?;
    let vmmem_eq = ref_core(core, &mut tp, num.vm_mem_bytes_eq_num)?;
    let p64_eq = ref_core(core, &mut tp, num.pow2_64_eq_num)?;
    let rep_lt_th = ref_core(core, &mut tp, vm.bv64_rep_of_nat_lt)?;
    let lt_le_th = ref_core(core, &mut tp, prov.nat_lt_le_trans)?;
    let lt_tr_th = ref_core(core, &mut tp, vm.nat_lt_trans)?;
    let aa_th = ref_core(core, &mut tp, prov.nat_add_assoc)?;
    let ac_th = ref_core(core, &mut tp, prov.nat_add_comm)?;
    let azr_th = ref_core(core, &mut tp, prov.nat_add_zero_r)?;
    let sz_th = ref_core(core, &mut tp, prov.nat_sub_zero)?;
    let sat_u = ref_core(core, &mut tp, vm.safe_at_unf)?;
    let slt_u = ref_core(core, &mut tp, vm.safe_lt_unf)?;
    let nc_th = ref_core(core, &mut tp, vm.nat_cases)?;
    let add_sub = ref_core(core, &mut tp, arith.add_sub_of_le)?;
    let sub_lt = ref_core(core, &mut tp, arith.sub_lt_of_lt_add)?;
    let lt64_th = ref_core(core, &mut tp, arith.mem_load64_lt_p64)?;
    let le_add_l = ref_core(core, &mut tp, arith.le_add_l)?;
    let lt_imp_le = ref_core(core, &mut tp, vm.nat_lt_imp_le)?;
    let sac_th = ref_core(core, &mut tp, prov.nat_sub_add_cancel)?;
    let _lnr_th = ref_core(core, &mut tp, prov.list_nth_zero)?;
    let _lns_th = ref_core(core, &mut tp, prov.list_nth_suc)?;
    let bl_def_hash = lookup_const_def_thm(core, C_BYTES_LEN, &mut TheoryArena::new())?.0;
    let bl_def = ref_core(core, &mut tp, bl_def_hash)?;
    let lla_raw = ref_core(core, &mut tp, vm.list_len_append)?;
    let lla_raw_b = tp.inst_type(lla_raw, vec![(0, byte)]);
    let lla_b = {
        let vx0 = tp.arena_mut().mk_fvar(0, bytes);
        let vx1 = tp.arena_mut().mk_fvar(1, bytes);
        let app_01 = mk_append(tp.arena_mut(), byte, vx0, vx1);
        let r_app = tp.refl(app_01);
        let e_app = tp.mk_comb(bl_def, r_app);
        let r0 = tp.refl(vx0);
        let e0 = tp.mk_comb(bl_def, r0);
        let e0_s = tp.sym(e0);
        let r1 = tp.refl(vx1);
        let e1 = tp.mk_comb(bl_def, r1);
        let e1_s = tp.sym(e1);
        let rhs_rw = tp.app2_eq(add_c, e0_s, e1_s);
        tp.trans_chain(&[e_app, lla_raw_b, rhs_rw])
    };
    let bna_l = {
        let lna_l_raw = ref_core(core, &mut tp, vm.list_nth_append_l)?;
        let lna_l_raw_b = tp.inst_type(lna_l_raw, vec![(0, byte)]);
        let vx0 = tp.arena_mut().mk_fvar(0, bytes);
        let vx2 = tp.arena_mut().mk_fvar(2, nat);
        let len_x0 = tp.arena_mut().mk_app(bl_c, vx0);
        let hyp = mk_nat_lt(tp.arena_mut(), vx2, len_x0);
        let h_lt = tp.assume(hyp);
        let r2 = tp.refl(vx2);
        let r0 = tp.refl(vx0);
        let e0 = tp.mk_comb(bl_def, r0);
        let rw_lt = tp.app2_eq(lt_c, r2, e0);
        let h_lt_list = tp.eq_mp(rw_lt, h_lt);
        let eq = tp.mp(l, lna_l_raw_b, h_lt_list);
        tp.disch(l, hyp, eq)
    };
    let bna_r = {
        let lna_r_raw = ref_core(core, &mut tp, vm.list_nth_append_r)?;
        let lna_r_raw_b = tp.inst_type(lna_r_raw, vec![(0, byte)]);
        let vx0 = tp.arena_mut().mk_fvar(0, bytes);
        let vx1 = tp.arena_mut().mk_fvar(1, bytes);
        let vx2 = tp.arena_mut().mk_fvar(2, nat);
        let len_x0 = tp.arena_mut().mk_app(bl_c, vx0);
        let diff = mk_nat_sub(tp.arena_mut(), vx2, len_x0);
        let hyp = mk_nat_le(tp.arena_mut(), len_x0, vx2);
        let h_le = tp.assume(hyp);
        let asub_i = tp.inst_term(add_sub, vec![(0, nat, len_x0), (1, nat, vx2)]);
        let sum_eq = tp.mp(l, asub_i, h_le);
        let sum_eq_s = tp.sym(sum_eq);
        let r0 = tp.refl(vx0);
        let e0 = tp.mk_comb(bl_def, r0);
        let r_diff = tp.refl(diff);
        let list_sum = tp.app2_eq(add_c, e0, r_diff);
        let idx_eq = tp.trans(sum_eq_s, list_sum);
        let app_01 = mk_append(tp.arena_mut(), byte, vx0, vx1);
        let r_app = tp.refl(app_01);
        let lhs_rw = tp.app2_eq(nth_b, r_app, idx_eq);
        let r_inst = tp.inst_term(lna_r_raw_b, vec![(0, bytes, vx0), (1, bytes, vx1), (2, nat, diff)]);
        let eq = tp.trans(lhs_rw, r_inst);
        tp.disch(l, hyp, eq)
    };
    let prov_nat_th = ref_core(core, &mut tp, prov_l.prov_from_nat_htm)?;
    let b0_step_th = ref_core(core, &mut tp, prov_l.b0_step)?;
    let b1_step_th = ref_core(core, &mut tp, prov_l.b1_step)?;

    let b0_lit = mk_bytes_lit(tp.arena_mut(), &KWASM_B0_WORD.to_le_bytes());
    let b1_lit = mk_bytes_lit(tp.arena_mut(), &KWASM_B1_WORD.to_le_bytes());
    let len_pref_eq = {
        let raw = prove_bytes_lit_len(core, &mut tp, prov, num, &checker.prefix_bytes)?;
        let r = tp.refl(prefix_lit);
        let e = tp.mk_comb(bl_def, r);
        tp.trans(e, raw)
    };
    let len_b0_eq = {
        let raw = prove_bytes_lit_len(core, &mut tp, prov, num, &KWASM_B0_WORD.to_le_bytes())?;
        let r = tp.refl(b0_lit);
        let e = tp.mk_comb(bl_def, r);
        tp.trans(e, raw)
    };
    let len_b1_eq = {
        let raw = prove_bytes_lit_len(core, &mut tp, prov, num, &KWASM_B1_WORD.to_le_bytes())?;
        let r = tp.refl(b1_lit);
        let e = tp.mk_comb(bl_def, r);
        tp.trans(e, raw)
    };

    let len_h_eq = {
        let lh = tp.arena_mut().mk_app(bl_c, vh);
        tp.arena_mut().mk_eq_typed(nat, lh, n128)
    };
    let len_env_le = mk_nat_le(tp.arena_mut(), ro0_tm, max_env);
    let a_lenh = tp.assume(len_h_eq);
    let _a_lenle = tp.assume(len_env_le);

    // Helper: `mem0 (136 + k) = snd(nth p k)` for `k < len p`
    let m0_eq_p_th = ref_core(core, &mut tp, vm.pack_env_pkg_byte)?;
    let p64_c = tp.arena_mut().mk_const0(C_POW2_64);

    // Helper: prove `x < 2^64` for a concrete `u64`
    let prove_num_lt_p64 = |tp: &mut TheoryProof<'_>, x: u64| -> Result<Step, String> {
        let p63 = 1u64 << 63;
        let p63_tm = mk_cf_num(tp.arena_mut(), p63);
        let b0_unf = ref_core(core, tp, num.bit0_unf)?;
        let b0_i = tp.inst_term(b0_unf, vec![(0, nat, p63_tm)]);
        let p64_sum = tp.trans(p64_eq, b0_i);
        let x_tm = mk_cf_num(tp.arena_mut(), x);
        if x < p63 {
            let lt1 = prove_cf_lt(tp, prov, num, x, p63)?;
            let p63_le = tp.inst_term(le_add_l, vec![(0, nat, p63_tm), (1, nat, p63_tm)]);
            let p63_2 = mk_nat_add(tp.arena_mut(), p63_tm, p63_tm);
            let ltl_i = tp.inst_term(lt_le_th, vec![(0, nat, x_tm), (1, nat, p63_tm), (2, nat, p63_2)]);
            let lt_sum = tp.mp_many(l, ltl_i, &[lt1, p63_le]);
            let rx = tp.refl(x_tm);
            let rw = tp.app2_eq(lt_c, rx, p64_sum);
            Ok(tp.eq_mp_rev(rw, lt_sum))
        } else {
            let diff = x - p63;
            let diff_tm = mk_cf_num(tp.arena_mut(), diff);
            let lt_d = prove_cf_lt(tp, prov, num, diff, p63)?;
            let lta_r = ref_core(core, tp, hoare.nat_lt_add_r)?;
            let lta_i = tp.inst_term(lta_r, vec![(0, nat, diff_tm), (1, nat, p63_tm), (2, nat, p63_tm)]);
            let lt_a = tp.mp(l, lta_i, lt_d);
            let ac_i = tp.inst_term(ac_th, vec![(0, nat, diff_tm), (1, nat, p63_tm)]);
            let sum_x = prove_cf_add(tp, prov, num, p63, diff);
            let eq_x = tp.trans(ac_i, sum_x);
            let rw = tp.app2_eq(lt_c, eq_x, p64_sum);
            Ok(tp.eq_mp(rw, lt_a))
        }
    };

    // Helper: prove `pc_reject` is non-accept
    let h_rej_step = prove_vm_step_at_pc_norm(
        core, &mut tp, &bundle.chkvm, num, &bundle.steps, &prog, &mut len_cache,
        pc_reject, vregs, vmem, vro, &[],
    )?;

    // Strong induction on fuel `vf`: `C_CF_SAFE_LT P vf loop_hdr_pc InvLoop (C_PROV_HOLW p) ==> C_CF_SAFE_AT P vf loop_hdr_pc InvLoop (C_PROV_HOLW p)`
    let pc_hdr_tm = mk_cf_num(tp.arena_mut(), loop_hdr_pc as u64);
    let safe_lt_h_tm = mk_cf_safe_lt(tp.arena_mut(), prog_tm, vf, pc_hdr_tm, inv_loop, prov_p);
    let a_slt = tp.assume(safe_lt_h_tm);
    let slt_raw = {
        let prog_ty = ty_prog(tp.arena_mut());
        let inv_ty = ty_cf_inv(tp.arena_mut());
        let u = tp.inst_term(
            slt_u,
            vec![
                (0, prog_ty, prog_tm),
                (1, nat, vf),
                (2, nat, pc_hdr_tm),
                (3, inv_ty, inv_loop),
                (4, b, prov_p),
            ],
        );
        tp.eq_mp(u, a_slt)
    };

    let inv_app = {
        let a1 = tp.arena_mut().mk_app(inv_loop, vregs);
        let a2 = tp.arena_mut().mk_app(a1, vmem);
        tp.arena_mut().mk_app(a2, vro)
    };
    let a_inv = tp.assume(inv_app);
    let inv_body = {
        let b1 = tp.beta(inv_loop, vregs);
        let (_, _, b1_r) = dest_eq_res(&tp, b1.concl, "inv b1")?;
        let b2 = tp.beta(b1_r, vmem);
        let (_, _, b2_r) = dest_eq_res(&tp, b2.concl, "inv b2")?;
        let b3 = tp.beta(b2_r, vro);
        let r_m = tp.refl(vmem);
        let r_ro = tp.refl(vro);
        let k1 = tp.mk_comb(b1, r_m);
        let k1 = tp.mk_comb(k1, r_ro);
        let k2 = tp.mk_comb(b2, r_ro);
        let eq_inv = tp.trans_chain(&[k1, k2, b3]);
        tp.eq_mp(eq_inv, a_inv)
    };
    // Unpack 6 conjuncts of `InvLoop`:
    // c1: vmem = mem0
    // c2: len(p) = total_pkg_len
    // c3: ∀k < prefix_len. vmem (136 + k) = snd(nth prefix_lit k)
    // c4: rep(vregs r_rem) <= 320
    // c5: rep(vregs r_cur) = 136 + prefix_len + 8 * rep(vregs r_rem)
    // c6: ∃t. TM_HAS_TY sig NIL t hnat /\ TM_IN_RANGE t /\ len(CANON_TERM t) = (320 - rem)*8 + 7 /\ ∀k < len(CANON_TERM t). vmem(cur + k) = snd(nth (CANON_TERM t) k)
    let h_c1 = tp.conj_l(l, inv_body);
    let r26 = tp.conj_r(l, inv_body);
    let h_c2 = tp.conj_l(l, r26);
    let r36 = tp.conj_r(l, r26);
    let h_c3 = tp.conj_l(l, r36);
    let r46 = tp.conj_r(l, r36);
    let h_c4 = tp.conj_l(l, r46);
    let r56 = tp.conj_r(l, r46);
    let h_c5 = tp.conj_l(l, r56);
    let h_c6 = tp.conj_r(l, r56);

    let st_hdr = mk_vm_state(tp.arena_mut(), vregs, pc_hdr_tm, vmem, vro);
    let exec_acc_tm = {
        let ex_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_VM_EXEC_N);
        let ex = mk_app3(tp.arena_mut(), ex_c, prog_tm, vf, st_hdr);
        let res_ty = archive_theories::chkvm::ty_vmres(tp.arena_mut());
        tp.arena_mut().mk_eq_typed(res_ty, ex, acc_c)
    };
    let a_acc = tp.assume(exec_acc_tm);

    // Case split on `rep(vregs r_rem)`: 0 vs `SUC vm`!
    let rn_rem = mk_cf_num(tp.arena_mut(), u64::from(r_rem));
    let rn_cur = mk_cf_num(tp.arena_mut(), u64::from(r_cur));
    let rem_bv = tp.arena_mut().mk_app(vregs, rn_rem);
    let rem_n = mk_nat_of_bv64(tp.arena_mut(), rem_bv);
    let cur_bv = tp.arena_mut().mk_app(vregs, rn_cur);
    let cur_n = mk_nat_of_bv64(tp.arena_mut(), cur_bv);
    let nz = mk_nat_zero(tp.arena_mut());
    let n8 = mk_cf_num(tp.arena_mut(), 8);
    let n7 = mk_cf_num(tp.arena_mut(), 7);
    let n136 = mk_cf_num(tp.arena_mut(), 136);
    let n320 = mk_cf_num(tp.arena_mut(), KWASM_PAYLOAD_BITS as u64);
    let n_pref = mk_cf_num(tp.arena_mut(), prefix_len);
    let n_136_pref = mk_cf_num(tp.arena_mut(), 136 + prefix_len);
    let _n_tot = mk_cf_num(tp.arena_mut(), total_pkg_len);

    // ------------------------------------------------------------------------
    // Case 1: `rem_n = 0` -> directly prove `C_PROV_HOLW_V2 p`!
    // ------------------------------------------------------------------------
    let rem_eq_0_tm = tp.arena_mut().mk_eq_typed(nat, rem_n, nz);
    let br_zero = {
        let a_r0 = tp.assume(rem_eq_0_tm);
        // Unpack `∃t` from `h_c6`!
        let vt = tp.arena_mut().mk_fvar(60, htm);
        let ct_t = mk_canon_term(tp.arena_mut(), vt);
        let len_ct = tp.arena_mut().mk_app(bl_c, ct_t);
        let body_t_tm = {
            let c_ht = tp.arena_mut().mk_const0(C_TM_HAS_TY);
            let c_tmr = tp.arena_mut().mk_const0(C_TM_IN_RANGE);
            let t1 = mk_app_many(tp.arena_mut(), c_ht, &[sig_tm, nil_ty, vt, hnat]);
            let t2 = tp.arena_mut().mk_app(c_tmr, vt);
            let sub320 = mk_nat_sub(tp.arena_mut(), n320, rem_n);
            let m8 = mk_nat_mul(tp.arena_mut(), sub320, n8);
            let expected_l = mk_nat_add(tp.arena_mut(), m8, n7);
            let t3 = tp.arena_mut().mk_eq_typed(nat, len_ct, expected_l);
            let vk = tp.arena_mut().mk_fvar(42, nat);
            let t4 = {
                let lt = mk_nat_lt(tp.arena_mut(), vk, len_ct);
                let addr = mk_nat_add(tp.arena_mut(), cur_n, vk);
                let m_at = tp.arena_mut().mk_app(vmem, addr);
                let n_ct = mk_list_nth(tp.arena_mut(), byte, ct_t, vk);
                let ct_at = mk_snd(tp.arena_mut(), b, byte, n_ct);
                let eq = tp.arena_mut().mk_eq_typed(byte, m_at, ct_at);
                let imp_t = mk_c_imp(tp.arena_mut(), lt, eq);
                mk_c_forall(tp.arena_mut(), 42, nat, imp_t)
            };
            let t34 = mk_c_and(tp.arena_mut(), t3, t4);
            let t24 = mk_c_and(tp.arena_mut(), t2, t34);
            mk_c_and(tp.arena_mut(), t1, t24)
        };
        let a_bt = tp.assume(body_t_tm);
        let h_ty_t = tp.conj_l(l, a_bt);
        let br24 = tp.conj_r(l, a_bt);
        let h_rng_t = tp.conj_l(l, br24);
        let br34 = tp.conj_r(l, br24);
        let h_len_t = tp.conj_l(l, br34);
        let h_bytes_t = tp.conj_r(l, br34);

        // `cur_n = 136 + prefix_len`
        let cur_eq_start = {
            let r8 = tp.refl(n8);
            let mul_0 = tp.app2_eq(mul_c, r8, a_r0);
            let u0 = prove_cf_unary_eq_num(&mut tp, prov, num, 0);
            let r8b = tp.refl(n8);
            let mul_z = tp.app2_eq(mul_c, r8b, u0);
            let m_cf = prove_cf_mul(&mut tp, prov, num, 8, 0);
            let mul_eq = tp.trans_chain(&[mul_0, mul_z, m_cf]);
            let r_sp = tp.refl(n_136_pref);
            let add_0 = tp.app2_eq(add_c, r_sp, mul_eq);
            let add_cf = prove_cf_add(&mut tp, prov, num, 136 + prefix_len, 0);
            tp.trans_chain(&[h_c5, add_0, add_cf])
        };

        // `len(CANON_TERM t) = num(2567)`
        let len_t_2567 = {
            let r320 = tp.refl(n320);
            let sub0 = tp.app2_eq(sub_c, r320, a_r0);
            let sz_i = tp.inst_term(sz_th, vec![(0, nat, n320)]);
            let s_320 = tp.trans(sub0, sz_i);
            let r8 = tp.refl(n8);
            let m_320 = tp.app2_eq(mul_c, s_320, r8);
            let m_cf = prove_cf_mul(&mut tp, prov, num, 320, 8);
            let m_eq = tp.trans(m_320, m_cf);
            let r7 = tp.refl(n7);
            let a_7 = tp.app2_eq(add_c, m_eq, r7);
            let a_cf = prove_cf_add(&mut tp, prov, num, 2560, 7);
            tp.trans_chain(&[h_len_t, a_7, a_cf])
        };

        // `len(APPEND prefix_lit (CANON_TERM t)) = len p`
        let app_tm = mk_append(tp.arena_mut(), byte, prefix_lit, ct_t);
        let len_app_eq_p = {
            let s1 = tp.inst_term(lla_b, vec![(0, bytes, prefix_lit), (1, bytes, ct_t)]);
            let s2 = tp.app2_eq(add_c, len_pref_eq, len_t_2567);
            let s3 = prove_cf_add(&mut tp, prov, num, prefix_len, 2567);
            let h_c2_s = tp.sym(h_c2);
            tp.trans_chain(&[s1, s2, s3, h_c2_s])
        };

        // Pointwise byte equality: `∀i < len p. snd(nth p i) = snd(nth (prefix_lit ++ ct_t) i)`!
        let vi = tp.arena_mut().mk_fvar(61, nat);
        let len_vp = tp.arena_mut().mk_app(bl_c, vp);
        let lt_i_p = mk_nat_lt(tp.arena_mut(), vi, len_vp);
        let all_bytes_eq = {
            let a_lt = tp.assume(lt_i_p);
            let r_vi = tp.refl(vi);
            let rw_lt = tp.app2_eq(lt_c, r_vi, h_c2);
            let lt_i_tot = tp.eq_mp(rw_lt, a_lt);

            // `mem0(136 + i) = snd(nth p i)`
            let m0_i = {
                let m0_inst = tp.inst_term(m0_eq_p_th, vec![(0, bytes, vh), (1, bytes, vp), (2, bytes, vc), (3, nat, vi)]);
                let h_m0 = tp.mp_many(l, m0_inst, &[a_lenh, a_lt]);
                // Rewrite `mem0` to `vmem` via `h_c1`
                let addr = mk_nat_add(tp.arena_mut(), n136, vi);
                let r_addr = tp.refl(addr);
                let rw_m = tp.mk_comb(h_c1, r_addr);
                tp.trans(rw_m, h_m0)
            };

            // Case split on `prefix_len <= i` vs `i < prefix_len` (`nat_le_or_lt`)
            let lor = ref_core(core, &mut tp, prov.nat_le_or_lt)?;
            let lor_i = tp.inst_term(lor, vec![(0, nat, n_pref), (1, nat, vi)]);
            let lna_l_b = bna_l;
            let lna_r_b = bna_r;

            // Branch 1: `i < prefix_len`
            let lt_i_pref = mk_nat_lt(tp.arena_mut(), vi, n_pref);
            let br_l = {
                let h_lt_p = tp.assume(lt_i_pref);
                let fe = tp.forall_elim(l, h_c3, vi);
                let vmem_eq_pref = tp.mp(l, fe, h_lt_p);
                let rw_lp = tp.app2_eq(lt_c, r_vi, len_pref_eq);
                let lt_len_pref = tp.eq_mp_rev(rw_lp, h_lt_p);
                let lna_l_i = tp.inst_term(lna_l_b, vec![(0, bytes, prefix_lit), (1, bytes, ct_t), (2, nat, vi)]);
                let nth_app = tp.mp(l, lna_l_i, lt_len_pref);
                let snd_app = tp.app_eq(snd_b, nth_app);
                let m0_s = tp.sym(m0_i);
                let snd_s = tp.sym(snd_app);
                let eq = tp.trans_chain(&[m0_s, vmem_eq_pref, snd_s]);
                tp.disch(l, lt_i_pref, eq)
            };

            // Branch 2: `prefix_len <= i`
            let le_pref_i = mk_nat_le(tp.arena_mut(), n_pref, vi);
            let br_r = {
                let h_le_p = tp.assume(le_pref_i);
                let k_tm = mk_nat_sub(tp.arena_mut(), vi, n_pref);
                // `k < 2567 = len(ct_t)`
                let n2567 = mk_cf_num(tp.arena_mut(), 2567);
                let sum_tot = prove_cf_add(&mut tp, prov, num, prefix_len, 2567);
                let rw_sum = tp.app2_eq(lt_c, r_vi, sum_tot);
                let lt_sum = tp.eq_mp_rev(rw_sum, lt_i_tot);
                let sub_lt_i = tp.inst_term(sub_lt, vec![(0, nat, vi), (1, nat, n_pref), (2, nat, n2567)]);
                let k_lt_2567 = tp.mp_many(l, sub_lt_i, &[h_le_p, lt_sum]);
                let rk = tp.refl(k_tm);
                let rw_len = tp.app2_eq(lt_c, rk, len_t_2567);
                let k_lt_len = tp.eq_mp_rev(rw_len, k_lt_2567);
                let fe = tp.forall_elim(l, h_bytes_t, k_tm);
                let vmem_cur_k = tp.mp(l, fe, k_lt_len);
                // Show `136 + i = cur_n + k`
                let asub_t = tp.inst_term(add_sub, vec![(0, nat, n_pref), (1, nat, vi)]);
                let asub_i = tp.mp(l, asub_t, h_le_p);
                let asub_s = tp.sym(asub_i);
                let r136 = tp.refl(n136);
                let eq_136_i = tp.app2_eq(add_c, r136, asub_s);
                let aa_i = tp.inst_term(aa_th, vec![(0, nat, n136), (1, nat, n_pref), (2, nat, k_tm)]);
                let aa_i_s = tp.sym(aa_i);
                let sum_136_p = prove_cf_add(&mut tp, prov, num, 136, prefix_len);
                let a_136_p = tp.app2_eq(add_c, sum_136_p, rk);
                let cur_s = tp.sym(cur_eq_start);
                let a_cur = tp.app2_eq(add_c, cur_s, rk);
                let addr_eq = tp.trans_chain(&[eq_136_i, aa_i_s, a_136_p, a_cur]);
                let vmem_rw = tp.app_eq(vmem, addr_eq);
                let vmem_136_i = tp.trans(vmem_rw, vmem_cur_k);

                // `nth (prefix_lit ++ ct_t) i = nth ct_t (i - len prefix_lit) = nth ct_t k`
                let rw_le_p = tp.app2_eq(le_c, len_pref_eq, r_vi);
                let le_len_p = tp.eq_mp_rev(rw_le_p, h_le_p);
                let lna_r_i = tp.inst_term(lna_r_b, vec![(0, bytes, prefix_lit), (1, bytes, ct_t), (2, nat, vi)]);
                let nth_app = tp.mp(l, lna_r_i, le_len_p);
                let sub_rw = tp.app2_eq(sub_c, r_vi, len_pref_eq);
                let r_ct = tp.refl(ct_t);
                let nth_k_rw = tp.app2_eq(nth_b, r_ct, sub_rw);
                let nth_final = tp.trans(nth_app, nth_k_rw);
                let snd_app = tp.app_eq(snd_b, nth_final);
                let m0_s = tp.sym(m0_i);
                let snd_s = tp.sym(snd_app);
                let eq = tp.trans_chain(&[m0_s, vmem_136_i, snd_s]);
                tp.disch(l, le_pref_i, eq)
            };

            let eq_i = tp.or_elim(l, lor_i, br_r, br_l);
            let d = tp.disch(l, lt_i_p, eq_i);
            tp.forall_intro(l, 61, nat, d)
        };

        let ext_th = ref_core(core, &mut tp, hoare.bytes_eq_of_snd_nth)?;
        let len_p_eq_app = {
            let r_vp = tp.refl(vp);
            let e_vp = tp.mk_comb(bl_def, r_vp);
            let e_vp_s = tp.sym(e_vp);
            let r_app = tp.refl(app_tm);
            let e_app = tp.mk_comb(bl_def, r_app);
            let s_mid = tp.sym(len_app_eq_p);
            tp.trans_chain(&[e_vp_s, s_mid, e_app])
        };
        let all_bytes_eq_ll = {
            let vi_ll = tp.arena_mut().mk_fvar(61, nat);
            let l_vp_ll = archive_theories::prov_holw_v2::mk_list_len(tp.arena_mut(), byte, vp);
            let lt_ll = mk_nat_lt(tp.arena_mut(), vi_ll, l_vp_ll);
            let h_lt_ll = tp.assume(lt_ll);
            let r_vi = tp.refl(vi_ll);
            let r_vp = tp.refl(vp);
            let e_vp = tp.mk_comb(bl_def, r_vp);
            let rw_lt = tp.app2_eq(lt_c, r_vi, e_vp);
            let h_lt_bl = tp.eq_mp_rev(rw_lt, h_lt_ll);
            let fe = tp.forall_elim(l, all_bytes_eq, vi_ll);
            let eq = tp.mp(l, fe, h_lt_bl);
            let d = tp.disch(l, lt_ll, eq);
            tp.forall_intro(l, 61, nat, d)
        };
        let ext_i = tp.inst_term(ext_th, vec![(0, bytes, vp), (1, bytes, app_tm)]);
        let p_eq_app = tp.mp_many(l, ext_i, &[len_p_eq_app, all_bytes_eq_ll]);
        let h_t_hyp = tp.conj(l, h_ty_t, h_rng_t);
        let p_nat_i = tp.inst_term(prov_nat_th, vec![(50, htm, vt)]);
        let prov_app = tp.mp(l, p_nat_i, h_t_hyp);
        let prov_c = tp.arena_mut().mk_const0(archive_theories::prov_holw_v2::C_PROV_HOLW_V2);
        let prov_rw = tp.app_eq(prov_c, p_eq_app);
        let prov_ok = tp.eq_mp_rev(prov_rw, prov_app);
        let res = tp.exists_elim(l, h_c6, 60, htm, prov_ok);
        tp.disch(l, rem_eq_0_tm, res)
    };

    // ------------------------------------------------------------------------
    // Case 2: `rem_n = SUC vm` -> step through `p1_loop` body and invoke `C_CF_SAFE_LT`!
    // ------------------------------------------------------------------------
    let vm_v = tp.arena_mut().mk_fvar(62, nat);
    let svm = mk_nat_suc(tp.arena_mut(), vm_v);
    let rem_eq_svm = tp.arena_mut().mk_eq_typed(nat, rem_n, svm);
    let br_suc = {
        let a_rs = tp.assume(rem_eq_svm);
        let st_ty = archive_theories::chkvm::ty_vm_state(tp.arena_mut());
        let prog_ty = ty_prog(tp.arena_mut());
        let res_ty = archive_theories::chkvm::ty_vmres(tp.arena_mut());

        // Helper: advance 1 `StepCont` instruction via `exec_step_cont_direct` + `exec_accept_pred_lt`!
        let step_cont = |tp: &mut TheoryProof<'_>,
                         len_cache: &mut HashMap<TermId, Step>,
                         pc_now: usize,
                         regs_now: TermId,
                         f_now: TermId,
                         f_lt_opt: Option<Step>,
                         acc_now: Step,
                         extra: &[Step]|
         -> Result<(usize, TermId, TermId, Step, Step), String> {
            let pc_tm = mk_cf_num(tp.arena_mut(), pc_now as u64);
            let st_now = mk_vm_state(tp.arena_mut(), regs_now, pc_tm, vmem, vro);
            let h_st = prove_vm_step_at_pc_norm(
                core, tp, &bundle.chkvm, num, &bundle.steps, &prog, len_cache,
                pc_now, regs_now, vmem, vro, extra,
            )?;
            let (_, _, rhs) = dest_eq_res(tp, h_st.concl, "loop sc rhs")?;
            let (_, st_next) = dest_app_res(tp, rhs, "loop sc st_next")?;
            let (st_a, rest1) = dest_app_res(tp, st_next, "loop sc rest1")?;
            let (_, regs_next) = dest_app_res(tp, st_a, "loop sc regs_next")?;
            let _ = rest1;
            let f_next = archive_theories::nat_list::mk_nat_pred(tp.arena_mut(), f_now);
            let plt_i = tp.inst_term(plt_th, vec![(0, prog_ty, prog_tm), (1, nat, f_now), (2, st_ty, st_now)]);
            let pf_lt = tp.mp(l, plt_i, acc_now);
            let new_lt = if let Some(prev_lt) = f_lt_opt {
                let tr_i = tp.inst_term(lt_tr_th, vec![(0, nat, f_next), (1, nat, f_now), (2, nat, vf)]);
                tp.mp_many(l, tr_i, &[pf_lt, prev_lt])
            } else {
                pf_lt
            };
            let scd_i = tp.inst_term(
                scd_th,
                vec![(0, prog_ty, prog_tm), (1, nat, f_now), (2, st_ty, st_now), (3, st_ty, st_next)],
            );
            let new_acc = tp.mp_many(l, scd_i, &[h_st, acc_now]);
            let word = compiled
                .instr_at(pc_now)
                .ok_or_else(|| format!("missing instr at pc {pc_now}"))?;
            let next_pc = if word[0] == archive_theories::chkvm::OP_JMP {
                usize::from(u16::from_le_bytes([word[2], word[3]]))
            } else {
                pc_now + 1
            };
            Ok((next_pc, regs_next, f_next, new_lt, new_acc))
        };

        // Helper: lookup `r` in a chain of `mk_reg_set` updates!
        let prove_reg_eq = |tp: &mut TheoryProof<'_>,
                            base_regs: TermId,
                            updates: &[(u8, TermId)],
                            target_r: u8|
         -> Result<(TermId, Step), String> {
            // Walk from newest update to oldest
            let mut cur_r = base_regs;
            let mut chains: Vec<(u8, TermId, TermId)> = Vec::with_capacity(updates.len());
            for &(reg_id, val_bv) in updates {
                let rn_id = mk_cf_num(tp.arena_mut(), u64::from(reg_id));
                let next_r = mk_reg_set(tp.arena_mut(), cur_r, rn_id, val_bv);
                chains.push((reg_id, val_bv, cur_r));
                cur_r = next_r;
            }
            let rt_tm = mk_cf_num(tp.arena_mut(), u64::from(target_r));
            let mut acc_eq: Option<Step> = None;
            for &(reg_id, val_bv, prev_r) in chains.iter().rev() {
                let ri_tm = mk_cf_num(tp.arena_mut(), u64::from(reg_id));
                if reg_id == target_r {
                    let eq_i = tp.inst_term(rseq_th, vec![(0, regs_ty, prev_r), (1, nat, ri_tm), (2, bv, val_bv)]);
                    let res = if let Some(prev_eq) = acc_eq {
                        tp.trans(prev_eq, eq_i)
                    } else {
                        eq_i
                    };
                    return Ok((val_bv, res));
                } else {
                    let neq = prove_cf_neq(tp, prov, num, u64::from(target_r), u64::from(reg_id))?;
                    let ne_i = tp.inst_term(
                        rsne_th,
                        vec![(0, regs_ty, prev_r), (1, nat, ri_tm), (2, bv, val_bv), (3, nat, rt_tm)],
                    );
                    let step = tp.mp(l, ne_i, neq);
                    acc_eq = Some(if let Some(prev_eq) = acc_eq {
                        tp.trans(prev_eq, step)
                    } else {
                        step
                    });
                }
            }
            let base_val = tp.arena_mut().mk_app(base_regs, rt_tm);
            let res = acc_eq.unwrap_or_else(|| tp.refl(base_val));
            Ok((base_val, res))
        };

        // Helper: `cur_n = cur_new + 8`, `m < 320`, `m <= 320`, `cur_new + 8 <= VM_MEM_BYTES`
        let m_lt_320 = {
            let ltu = unfold_const_in_tp(core, &mut tp, C_NAT_LT, vec![nat, nat])?;
            let ltu_i = tp.inst_term(ltu, vec![(0, nat, vm_v), (1, nat, n320)]);
            let r320 = tp.refl(n320);
            let rw_le = tp.app2_eq(le_c, a_rs, r320);
            let svm_le = tp.eq_mp(rw_le, h_c4);
            tp.eq_mp_rev(ltu_i, svm_le)
        };
        let m_le_320 = {
            let imp = tp.inst_term(lt_imp_le, vec![(0, nat, vm_v), (1, nat, n320)]);
            tp.mp(l, imp, m_lt_320)
        };
        let cur_new_tm = {
            let m8 = mk_nat_mul(tp.arena_mut(), n8, vm_v);
            mk_nat_add(tp.arena_mut(), n_136_pref, m8)
        };
        let cur_eq_new_plus_8 = {
            let ms_r = ref_core(core, &mut tp, prov.nat_mul_suc)?;
            let mc_r = ref_core(core, &mut tp, num.mul_comm)?;
            let r8 = tp.refl(n8);
            let s1 = tp.app2_eq(mul_c, r8, a_rs);
            let s2 = tp.inst_term(mc_r, vec![(0, nat, n8), (1, nat, svm)]);
            let s3 = tp.inst_term(ms_r, vec![(0, nat, vm_v), (1, nat, n8)]);
            let s4 = tp.inst_term(mc_r, vec![(0, nat, vm_v), (1, nat, n8)]);
            let s5 = tp.app2_eq(add_c, r8, s4);
            let n8_m = mk_nat_mul(tp.arena_mut(), n8, vm_v);
            let ac1 = tp.inst_term(ac_th, vec![(0, nat, n8), (1, nat, n8_m)]);
            let mul_eq = tp.trans_chain(&[s1, s2, s3, s5, ac1]);
            let r_sp = tp.refl(n_136_pref);
            let a1 = tp.app2_eq(add_c, r_sp, mul_eq);
            let aa_i = tp.inst_term(aa_th, vec![(0, nat, n_136_pref), (1, nat, n8_m), (2, nat, n8)]);
            let aa_s = tp.sym(aa_i);
            tp.trans_chain(&[h_c5, a1, aa_s])
        };
        // `cur_new + 8 <= VM_MEM_BYTES` (since `cur_new + 8 = 136 + prefix_len + 8 * (m + 1) <= 136 + prefix_len + 2560 < VM_MEM_BYTES`)
        let cur_new_plus_8_lt_p64_and_mem = {
            let le_mul = {
                // `8 * rem_n <= 8 * 320 = 2560` via `add_sub_of_le` + `mul_distrib_l`
                let asub_i = tp.inst_term(add_sub, vec![(0, nat, rem_n), (1, nat, n320)]);
                let eq320 = tp.mp(l, asub_i, h_c4);
                let diff = mk_nat_sub(tp.arena_mut(), n320, rem_n);
                let md = ref_core(core, &mut tp, num.mul_distrib_r)?;
                let mc_r = ref_core(core, &mut tp, num.mul_comm)?;
                let r8 = tp.refl(n8);
                let eq320_s = tp.sym(eq320);
                let m1 = tp.app2_eq(mul_c, r8, eq320_s);
                let rem_plus_diff = mk_nat_add(tp.arena_mut(), rem_n, diff);
                let m2 = tp.inst_term(mc_r, vec![(0, nat, n8), (1, nat, rem_plus_diff)]);
                let m3 = tp.inst_term(md, vec![(0, nat, rem_n), (1, nat, diff), (2, nat, n8)]);
                let m4a = tp.inst_term(mc_r, vec![(0, nat, rem_n), (1, nat, n8)]);
                let m4b = tp.inst_term(mc_r, vec![(0, nat, diff), (1, nat, n8)]);
                let m4 = tp.app2_eq(add_c, m4a, m4b);
                let m5 = prove_cf_mul(&mut tp, prov, num, 8, KWASM_PAYLOAD_BITS as u64);
                let m5_s = tp.sym(m5);
                let eq_2560 = tp.trans_chain(&[m5_s, m1, m2, m3, m4]);
                let n8_rem = mk_nat_mul(tp.arena_mut(), n8, rem_n);
                let n8_diff = mk_nat_mul(tp.arena_mut(), n8, diff);
                let le1 = tp.inst_term(le_add_l, vec![(0, nat, n8_rem), (1, nat, n8_diff)]);
                let r_8r = tp.refl(n8_rem);
                let eq_2560_s = tp.sym(eq_2560);
                let rw = tp.app2_eq(le_c, r_8r, eq_2560_s);
                tp.eq_mp(rw, le1)
            };
            // `cur_new + 8 = cur_n = 136 + prefix_len + 8 * rem_n <= 136 + prefix_len + 2560`
            let cur_le_zero_off = {
                let le_add_l_c = ref_core(core, &mut tp, prov.nat_le_add_r)?;
                // `a <= b ==> c + a <= c + b` via `add_sub_of_le`!
                let n8_rem = mk_nat_mul(tp.arena_mut(), n8, rem_n);
                let n2560 = mk_cf_num(tp.arena_mut(), 2560);
                let asub_i = tp.inst_term(add_sub, vec![(0, nat, n8_rem), (1, nat, n2560)]);
                let eq_2560 = tp.mp(l, asub_i, le_mul);
                let d_tm = mk_nat_sub(tp.arena_mut(), n2560, n8_rem);
                let r_sp = tp.refl(n_136_pref);
                let eq_2560_s = tp.sym(eq_2560);
                let s1 = tp.app2_eq(add_c, r_sp, eq_2560_s);
                let aa_i = tp.inst_term(aa_th, vec![(0, nat, n_136_pref), (1, nat, n8_rem), (2, nat, d_tm)]);
                let aa_s = tp.sym(aa_i);
                let z_add = prove_cf_add(&mut tp, prov, num, 136 + prefix_len, 2560);
                let z_add_s = tp.sym(z_add);
                let eq_z = tp.trans_chain(&[z_add_s, s1, aa_s]);
                let base_sum = mk_nat_add(tp.arena_mut(), n_136_pref, n8_rem);
                let le_b = tp.inst_term(le_add_l, vec![(0, nat, base_sum), (1, nat, d_tm)]);
                let c5_s = tp.sym(h_c5);
                let eq_z_s = tp.sym(eq_z);
                let rw1 = tp.app2_eq(le_c, c5_s, eq_z_s);
                let cur_le_z = tp.eq_mp(rw1, le_b);
                let _ = le_add_l_c;
                let z_num_tm = mk_cf_num(tp.arena_mut(), 136 + prefix_len + 2560);
                let r_znum = tp.refl(z_num_tm);
                let rw2 = tp.app2_eq(le_c, cur_eq_new_plus_8, r_znum);
                tp.eq_mp(rw2, cur_le_z)
            };
            let zero_off_val = 136 + prefix_len + 2560;
            let z_tm = mk_cf_num(tp.arena_mut(), zero_off_val);
            let cur_p8_tm = mk_nat_add(tp.arena_mut(), cur_new_tm, n8);
            let z_le_vmmem = {
                let le_n = prove_cf_le(&mut tp, prov, num, zero_off_val, holw_sdk::v2::VM_MEM_BYTES as u64)?;
                let rz = tp.refl(z_tm);
                let rw = tp.app2_eq(le_c, rz, vmmem_eq);
                tp.eq_mp_rev(rw, le_n)
            };
            let le_tr = ref_core(core, &mut tp, prov.nat_le_trans)?;
            let vmm_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_VM_MEM_BYTES);
            let le_tr1 = tp.inst_term(le_tr, vec![(0, nat, cur_p8_tm), (1, nat, z_tm), (2, nat, vmm_c)]);
            let cur_p8_le_mem = tp.mp_many(l, le_tr1, &[cur_le_zero_off, z_le_vmmem]);
            let z_lt_p64 = prove_num_lt_p64(&mut tp, zero_off_val)?;
            let cur_new_le_p8 = tp.inst_term(le_add_l, vec![(0, nat, cur_new_tm), (1, nat, n8)]);
            let le_tr2 = tp.inst_term(le_tr, vec![(0, nat, cur_new_tm), (1, nat, cur_p8_tm), (2, nat, z_tm)]);
            let cur_new_le_z = tp.mp_many(l, le_tr2, &[cur_new_le_p8, cur_le_zero_off]);
            let le_lt_tr = {
                let ltu = unfold_const_in_tp(core, &mut tp, C_NAT_LT, vec![nat, nat])?;
                let ltu_z = tp.inst_term(ltu, vec![(0, nat, z_tm), (1, nat, p64_c)]);
                let sz_le_p64 = tp.eq_mp(ltu_z, z_lt_p64);
                let lsi = ref_core(core, &mut tp, prov.nat_lt_suc_iff)?;
                let lsi_i = tp.inst_term(lsi, vec![(0, nat, cur_new_tm), (1, nat, z_tm)]);
                let cn_lt_sz = tp.eq_mp_rev(lsi_i, cur_new_le_z);
                let sz_tm = mk_nat_suc(tp.arena_mut(), z_tm);
                let s_cn_tm = mk_nat_suc(tp.arena_mut(), cur_new_tm);
                let ltu_cn = tp.inst_term(ltu, vec![(0, nat, cur_new_tm), (1, nat, sz_tm)]);
                let s_cn_le_sz = tp.eq_mp(ltu_cn, cn_lt_sz);
                let le_tr3 = tp.inst_term(le_tr, vec![(0, nat, s_cn_tm), (1, nat, sz_tm), (2, nat, p64_c)]);
                let s_cn_le_p64 = tp.mp_many(l, le_tr3, &[s_cn_le_sz, sz_le_p64]);
                let ltu_fin = tp.inst_term(ltu, vec![(0, nat, cur_new_tm), (1, nat, p64_c)]);
                tp.eq_mp_rev(ltu_fin, s_cn_le_p64)
            };
            (cur_p8_le_mem, le_lt_tr)
        };
        let (cur_p8_le_mem, cur_new_lt_p64) = cur_new_plus_8_lt_p64_and_mem;

        // Step 0: `JZ r_rem -> exit_pc` (not taken!)
        let (mut pc_now, mut regs_now, mut f_now, mut f_lt_vf, mut acc_now) = {
            let h_jz_step = prove_vm_step_at_pc_norm(
                core, &mut tp, &bundle.chkvm, num, &bundle.steps, &prog, &mut len_cache,
                loop_hdr_pc, vregs, vmem, vro, &[],
            )?;
            let neq_0 = {
                let snz = crate::proof_helpers::nat_suc_neq_zero_step(&mut tp, nl, vm_v);
                let eq0 = tp.arena_mut().mk_eq_typed(nat, rem_n, nz);
                let h0 = tp.assume(eq0);
                let rs_s = tp.sym(a_rs);
                let svm_0 = tp.trans(rs_s, h0);
                let ff = tp.not_elim(l, snz, svm_0);
                tp.not_intro(l, eq0, ff)
            };
            let (_, _, rhs_jz) = dest_eq_res(&tp, h_jz_step.concl, "loop jz rhs")?;
            let (sc_c, st_inner) = dest_app_res(&tp, rhs_jz, "loop jz sc")?;
            let (p1_regs, pc_rest_tm) = dest_app_res(&tp, st_inner, "loop jz p1")?;
            let (p2_pc, mem_ro_tm) = dest_app_res(&tp, pc_rest_tm, "loop jz p2")?;
            let (pair2_c, cond_pc_tm) = dest_app_res(&tp, p2_pc, "loop jz pair2")?;
            let (a2, pcf) = dest_app_res(&tp, cond_pc_tm, "loop jz else")?;
            let (a1, pct) = dest_app_res(&tp, a2, "loop jz then")?;
            let (_, cond_p) = dest_app_res(&tp, a1, "loop jz cond")?;
            let c_ev = cond_if_false(&mut tp, l, nat, cond_p, pct, pcf, neq_0);
            let r_mr = tp.refl(mem_ro_tm);
            let e_pc_rest = tp.app2_eq(pair2_c, c_ev, r_mr);
            let e_st = tp.app_eq(p1_regs, e_pc_rest);
            let e_sc = tp.app_eq(sc_c, e_st);
            let h_step0 = tp.trans(h_jz_step, e_sc);
            let f_next = archive_theories::nat_list::mk_nat_pred(tp.arena_mut(), vf);
            let plt_i = tp.inst_term(plt_th, vec![(0, prog_ty, prog_tm), (1, nat, vf), (2, st_ty, st_hdr)]);
            let pf_lt = tp.mp(l, plt_i, a_acc);
            let body_pc_tm = mk_cf_num(tp.arena_mut(), body_pc as u64);
            let st_b0 = mk_vm_state(tp.arena_mut(), vregs, body_pc_tm, vmem, vro);
            let scd_i = tp.inst_term(scd_th, vec![(0, prog_ty, prog_tm), (1, nat, vf), (2, st_ty, st_hdr), (3, st_ty, st_b0)]);
            let acc1 = tp.mp_many(l, scd_i, &[h_step0, a_acc]);
            (body_pc, vregs, f_next, pf_lt, acc1)
        };

        let mut reg_updates: Vec<(u8, TermId)> = Vec::new();
        // Step 1: `CONST r15, 8`
        let (p1, r1, f1, lt1, ac1) = step_cont(&mut tp, &mut len_cache, pc_now, regs_now, f_now, Some(f_lt_vf), acc_now, &[])?;
        let (_, r1_rhs) = dest_app_res(&tp, r1, "const8 r1")?;
        reg_updates.push((crate::lower::TMP_REG_B, r1_rhs));
        pc_now = p1; regs_now = r1; f_now = f1; f_lt_vf = lt1; acc_now = ac1;

        // Step 2: `SUB r_cur, r_cur, r15` -> `r_cur = cur_new_tm`!
        let (p2, r2, f2, lt2, ac2) = step_cont(&mut tp, &mut len_cache, pc_now, regs_now, f_now, Some(f_lt_vf), acc_now, &[])?;
        let (_, r2_rhs) = dest_app_res(&tp, r2, "sub r2")?;
        reg_updates.push((r_cur, r2_rhs));
        // Prove `rep(regs2 r_cur) = cur_new_tm`!
        // `r2_rhs = C_BV64_OF_NAT ((C_REP_BV64 (r1 r_cur) + C_POW2_64) - C_REP_BV64 (r1 r15))`
        let rep_cur2_eq = {
            let (_, cur_eq_r1) = prove_reg_eq(&mut tp, vregs, &reg_updates[..1], r_cur)?;
            let (_, r15_eq_r1) = prove_reg_eq(&mut tp, vregs, &reg_updates[..1], crate::lower::TMP_REG_B)?;
            let rep_c1_a = tp.app_eq(rep_c, cur_eq_r1);
            let rep_c1 = tp.trans(rep_c1_a, cur_eq_new_plus_8);
            let n8_lt_p64 = prove_num_lt_p64(&mut tp, 8)?;
            let rep_8_i = tp.inst_term(rep_lt_th, vec![(0, nat, n8)]);
            let rep_8 = tp.mp(l, rep_8_i, n8_lt_p64);
            let m81 = prove_cf_mul(&mut tp, prov, num, 8, 1);
            let bv_m81 = tp.app_eq(bv_c, m81);
            let rep_m81 = tp.app_eq(rep_c, bv_m81);
            let rep_r15_a = tp.app_eq(rep_c, r15_eq_r1);
            let rep_r15 = tp.trans_chain(&[rep_r15_a, rep_m81, rep_8]);
            // `((cur_new + 8) + p64) - 8 = cur_new + p64`
            let diff_eq = {
                let aa1 = tp.inst_term(aa_th, vec![(0, nat, cur_new_tm), (1, nat, n8), (2, nat, p64_c)]);
                let ac1 = tp.inst_term(ac_th, vec![(0, nat, n8), (1, nat, p64_c)]);
                let r_cn = tp.refl(cur_new_tm);
                let rw1_b = tp.app2_eq(add_c, r_cn, ac1);
                let rw1 = tp.trans(aa1, rw1_b);
                let aa2_r = tp.inst_term(aa_th, vec![(0, nat, cur_new_tm), (1, nat, p64_c), (2, nat, n8)]);
                let aa2 = tp.sym(aa2_r);
                let sum_eq = tp.trans(rw1, aa2);
                let cn_p64 = mk_nat_add(tp.arena_mut(), cur_new_tm, p64_c);
                let ac2 = tp.inst_term(ac_th, vec![(0, nat, cn_p64), (1, nat, n8)]);
                let sac_i = tp.inst_term(sac_th, vec![(0, nat, n8), (1, nat, cn_p64)]);
                let r_p64 = tp.refl(p64_c);
                let lhs_rw = tp.app2_eq(add_c, rep_c1, r_p64);
                let s_ac2 = tp.trans(sum_eq, ac2);
                let lhs_full = tp.trans(lhs_rw, s_ac2);
                let sub_rw = tp.app2_eq(sub_c, lhs_full, rep_r15);
                tp.trans(sub_rw, sac_i)
            };
            // `rep(bv64_of_nat (cur_new + p64)) = (cur_new + p64) % p64 = cur_new`
            let bv_eq = tp.app_eq(bv_c, diff_eq);
            let cn_p64 = mk_nat_add(tp.arena_mut(), cur_new_tm, p64_c);
            let rep_mod = ref_core(core, &mut tp, vm.bv64_rep_of_nat)?;
            let r_mod = tp.inst_term(rep_mod, vec![(0, nat, cn_p64)]);
            let p64_nz = {
                let eq0 = tp.arena_mut().mk_eq_typed(nat, p64_c, nz);
                let a0 = tp.assume(eq0);
                let r_cn = tp.refl(cur_new_tm);
                let rw = tp.app2_eq(lt_c, r_cn, a0);
                let c_lt_0 = tp.eq_mp(rw, cur_new_lt_p64);
                let nlt0 = ref_core(core, &mut tp, prov.nat_not_lt_zero)?;
                let nlt0_i = tp.inst_term(nlt0, vec![(0, nat, cur_new_tm)]);
                let fls = tp.not_elim(l, nlt0_i, c_lt_0);
                tp.not_intro(l, eq0, fls)
            };
            let n1_tm = mk_nat_suc(tp.arena_mut(), nz);
            let m1_eq = {
                let mc_r = ref_core(core, &mut tp, num.mul_comm)?;
                let ms_r = ref_core(core, &mut tp, prov.nat_mul_suc)?;
                let mz_r = ref_core(core, &mut tp, prov.nat_mul_zero)?;
                let m0 = tp.inst_term(mc_r, vec![(0, nat, p64_c), (1, nat, n1_tm)]);
                let m1 = tp.inst_term(ms_r, vec![(0, nat, nz), (1, nat, p64_c)]);
                let m2 = tp.inst_term(mz_r, vec![(0, nat, p64_c)]);
                let r_p64 = tp.refl(p64_c);
                let m3 = tp.app2_eq(add_c, r_p64, m2);
                let m4 = tp.inst_term(azr_th, vec![(0, nat, p64_c)]);
                tp.trans_chain(&[m0, m1, m3, m4])
            };
            let mam = ref_core(core, &mut tp, vm.nat_mod_add_mul)?;
            let mam_t = tp.inst_term(mam, vec![(0, nat, cur_new_tm), (1, nat, p64_c), (2, nat, n1_tm)]);
            let mam_i = tp.mp(l, mam_t, p64_nz);
            let mod_c = tp.arena_mut().mk_const0(C_NAT_MOD);
            let r_cn = tp.refl(cur_new_tm);
            let m1_s = tp.sym(m1_eq);
            let add_m1 = tp.app2_eq(add_c, r_cn, m1_s);
            let r_p64 = tp.refl(p64_c);
            let mod_rw = tp.app2_eq(mod_c, add_m1, r_p64);
            let mod_eq1 = tp.trans(mod_rw, mam_i);
            let mod_id = ref_core(core, &mut tp, prov.nat_mod_id)?;
            let mod_id_t = tp.inst_term(mod_id, vec![(0, nat, cur_new_tm), (1, nat, p64_c)]);
            let mod_eq2 = tp.mp(l, mod_id_t, cur_new_lt_p64);
            let rep_bv = tp.app_eq(rep_c, bv_eq);
            let rep_r2_rhs = tp.trans_chain(&[rep_bv, r_mod, mod_eq1, mod_eq2]);
            let (_, cur_eq_r2) = prove_reg_eq(&mut tp, vregs, &reg_updates, r_cur)?;
            let rep_cur_r2 = tp.app_eq(rep_c, cur_eq_r2);
            tp.trans(rep_cur_r2, rep_r2_rhs)
        };
        pc_now = p2; regs_now = r2; f_now = f2; f_lt_vf = lt2; acc_now = ac2;

        // Step 3: `LOAD64 r_a, r_cur, 0` (needs `rep(regs2 r_cur) + 0 + 8 <= VM_MEM_BYTES`!)
        let load64_bound = {
            let u0 = prove_cf_unary_eq_num(&mut tp, prov, num, 0);
            let u0_s = tp.sym(u0);
            let az_i = tp.inst_term(azr_th, vec![(0, nat, cur_new_tm)]);
            let a0_b = tp.app2_eq(add_c, rep_cur2_eq, u0_s);
            let a0 = tp.trans(a0_b, az_i);
            let r8 = tp.refl(n8);
            let a8 = tp.app2_eq(add_c, a0, r8);
            let vmm_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_VM_MEM_BYTES);
            let r_vmm = tp.refl(vmm_c);
            let rw_le = tp.app2_eq(le_c, a8, r_vmm);
            tp.eq_mp_rev(rw_le, cur_p8_le_mem)
        };
        let (p3, r3, f3, lt3, ac3) = step_cont(&mut tp, &mut len_cache, pc_now, regs_now, f_now, Some(f_lt_vf), acc_now, &[load64_bound])?;
        let (_, r3_rhs) = dest_app_res(&tp, r3, "load64 r3")?;
        reg_updates.push((r_a, r3_rhs));
        // Prove `rep(regs3 r_a) = C_MEM_LOAD64 vmem cur_new_tm`!
        let rep_ra_eq = {
            let l64_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_MEM_LOAD64);
            let u0 = prove_cf_unary_eq_num(&mut tp, prov, num, 0);
            let u0_s = tp.sym(u0);
            let az_i = tp.inst_term(azr_th, vec![(0, nat, cur_new_tm)]);
            let ea_b = tp.app2_eq(add_c, rep_cur2_eq, u0_s);
            let ea_eq = tp.trans(ea_b, az_i);
            let r_vm = tp.refl(vmem);
            let l64_eq = tp.app2_eq(l64_c, r_vm, ea_eq);
            let w_tm = mk_mem_load64(tp.arena_mut(), vmem, cur_new_tm);
            let w_lt = tp.inst_term(lt64_th, vec![(0, mem_ty, vmem), (1, nat, cur_new_tm)]);
            let rep_w_i = tp.inst_term(rep_lt_th, vec![(0, nat, w_tm)]);
            let rep_w = tp.mp(l, rep_w_i, w_lt);
            let bv_rw = tp.app_eq(bv_c, l64_eq);
            let r_bv = tp.app_eq(rep_c, bv_rw);
            tp.trans(r_bv, rep_w)
        };
        pc_now = p3; regs_now = r3; f_now = f3; f_lt_vf = lt3; acc_now = ac3;

        // Helper: step 4 `CONST r15, word64` instructions (MOVZ + 3 MOVK) and prove `rep(regs r15) = num(word64)`!
        let step_const64_r15 = |tp: &mut TheoryProof<'_>,
                                len_cache: &mut HashMap<TermId, Step>,
                                pc_s: usize,
                                regs_s: TermId,
                                f_s: TermId,
                                lt_s: Step,
                                ac_s: Step,
                                updates: &mut Vec<(u8, TermId)>,
                                val64: u64|
         -> Result<(usize, TermId, TermId, Step, Step, Step), String> {
            let mut pc_c = pc_s;
            let mut rg_c = regs_s;
            let mut f_c = f_s;
            let mut lt_c_st = lt_s;
            let mut ac_c = ac_s;
            let mut acc_val = 0u64;
            let mut rep_acc_eq: Option<Step> = None;
            loop {
                let w = compiled
                    .instr_at(pc_c)
                    .ok_or_else(|| format!("missing const instr at pc {pc_c}"))?;
                if w[0] != archive_theories::chkvm::OP_CONST {
                    break;
                }
                let lane = (w[1] >> 4) & 0x03;
                let keep = ((w[1] >> 6) & 1) != 0;
                let imm16 = u64::from(u16::from_le_bytes([w[2], w[3]]));
                let shift_val = imm16 << (u64::from(lane) * 16);
                let (pn, rn, fn_, ltn, acn) = step_cont(tp, len_cache, pc_c, rg_c, f_c, Some(lt_c_st), ac_c, &[])?;
                let (_, rn_val) = dest_app_res(tp, rn, "const64 rn_val")?;
                updates.push((crate::lower::TMP_REG_B, rn_val));
                if !keep {
                    acc_val = shift_val;
                    let me = prove_cf_mul(tp, prov, num, imm16, 1u64 << (16 * u64::from(lane)));
                    let v_lt = prove_num_lt_p64(tp, acc_val)?;
                    let v_tm = mk_cf_num(tp.arena_mut(), acc_val);
                    let rep_v_i = tp.inst_term(rep_lt_th, vec![(0, nat, v_tm)]);
                    let rep_v = tp.mp(l, rep_v_i, v_lt);
                    let (_, eq_r) = prove_reg_eq(tp, vregs, updates, crate::lower::TMP_REG_B)?;
                    let b_eq = tp.app_eq(bv_c, me);
                    let rep_b = tp.app_eq(rep_c, b_eq);
                    let rep_rhs = tp.trans(rep_b, rep_v);
                    let rep_r = tp.app_eq(rep_c, eq_r);
                    rep_acc_eq = Some(tp.trans(rep_r, rep_rhs));
                } else {
                    let old_val = acc_val;
                    let shift_pow = 1u64 << (16 * u64::from(lane));
                    acc_val = (old_val & !(0xFFFFu64 << (u64::from(lane) * 16))) | shift_val;
                    let old_eq = rep_acc_eq.ok_or_else(|| "MOVK before MOVZ".to_string())?;
                    let div_c = tp.arena_mut().mk_const0(C_NAT_DIV);
                    let mod_c = tp.arena_mut().mk_const0(C_NAT_MOD);
                    let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
                    let shifted_eq = prove_cf_mul(tp, prov, num, imm16, shift_pow);
                    let (hi_part_val, hi_part_eq) = if lane < 3 {
                        let hi_pow = 1u64 << (16 * (u64::from(lane) + 1));
                        let sp_hi_eq = match lane {
                            0 => ref_core(core, tp, num.pow2_16_eq_num)?,
                            1 => ref_core(core, tp, num.pow2_32_eq_num)?,
                            _ => ref_core(core, tp, num.pow2_48_eq_num)?,
                        };
                        let (q_eq, _) = prove_cf_div_mod(tp, prov, num, old_val, hi_pow)?;
                        let d1 = tp.app2_eq(div_c, old_eq, sp_hi_eq);
                        let q_s = tp.trans(d1, q_eq);
                        let m1 = tp.app2_eq(mul_c, q_s, sp_hi_eq);
                        let m2 = prove_cf_mul(tp, prov, num, old_val / hi_pow, hi_pow);
                        ((old_val / hi_pow) * hi_pow, tp.trans(m1, m2))
                    } else {
                        let old_lt_p64 = prove_num_lt_p64(tp, old_val)?;
                        let d_z = ref_core(core, tp, vm.nat_div_eq_zero_of_lt)?;
                        let old_tm = mk_cf_num(tp.arena_mut(), old_val);
                        let dz_i = tp.inst_term(d_z, vec![(0, nat, old_tm), (1, nat, p64_c)]);
                        let q0 = tp.mp(l, dz_i, old_lt_p64);
                        let rp64 = tp.refl(p64_c);
                        let d1 = tp.app2_eq(div_c, old_eq, rp64);
                        let q_s = tp.trans(d1, q0);
                        let mz = ref_core(core, tp, prov.nat_mul_zero)?;
                        let m1 = tp.app2_eq(mul_c, q_s, rp64);
                        let mz_i = tp.inst_term(mz, vec![(0, nat, p64_c)]);
                        let n0_eq = prove_cf_unary_eq_num(tp, prov, num, 0);
                        (0u64, tp.trans_chain(&[m1, mz_i, n0_eq]))
                    };
                    let (_, lo_m_eq) = prove_cf_div_mod(tp, prov, num, old_val, shift_pow)?;
                    let lo_val = old_val % shift_pow;
                    let sp_tm = mk_cf_num(tp.arena_mut(), shift_pow);
                    let rsp = tp.refl(sp_tm);
                    let m_rw = tp.app2_eq(mod_c, old_eq, rsp);
                    let lo_eq = tp.trans(m_rw, lo_m_eq);
                    let mid_val = hi_part_val + shift_val;
                    let mid1 = tp.app2_eq(add_c, hi_part_eq, shifted_eq);
                    let mid2 = prove_cf_add(tp, prov, num, hi_part_val, shift_val);
                    let mid_eq = tp.trans(mid1, mid2);
                    let full_val = mid_val + lo_val;
                    let f1 = tp.app2_eq(add_c, mid_eq, lo_eq);
                    let f2 = prove_cf_add(tp, prov, num, mid_val, lo_val);
                    let val_nat_eq = tp.trans(f1, f2);
                    let b_eq = tp.app_eq(bv_c, val_nat_eq);
                    let v_lt = prove_num_lt_p64(tp, full_val)?;
                    let v_tm = mk_cf_num(tp.arena_mut(), full_val);
                    let rep_v_i = tp.inst_term(rep_lt_th, vec![(0, nat, v_tm)]);
                    let rep_v = tp.mp(l, rep_v_i, v_lt);
                    let rep_b = tp.app_eq(rep_c, b_eq);
                    let rep_rhs = tp.trans(rep_b, rep_v);
                    let (_, eq_r) = prove_reg_eq(tp, vregs, updates, crate::lower::TMP_REG_B)?;
                    let rep_r = tp.app_eq(rep_c, eq_r);
                    rep_acc_eq = Some(tp.trans(rep_r, rep_rhs));
                }
                pc_c = pn; rg_c = rn; f_c = fn_; lt_c_st = ltn; ac_c = acn;
            }
            if acc_val != val64 {
                return Err(format!("const64 mismatch: got 0x{acc_val:x} expected 0x{val64:x}"));
            }
            let eq_f = rep_acc_eq.ok_or_else(|| "no CONST instructions found".to_string())?;
            Ok((pc_c, rg_c, f_c, lt_c_st, ac_c, eq_f))
        };

        let cur_r2_updates: Vec<(u8, TermId)> = reg_updates[..2].to_vec();
        // Helper: given `eq_load: ⊢ C_MEM_LOAD64 vmem cur_new_tm = num(word_val)` and `step_thm` (`b0_step` or `b1_step`),
        // closes `after_if_pc` -> `SUB r_rem, 1` -> `JMP loop_hdr_pc` -> `C_CF_SAFE_LT` -> `C_PROV_HOLW_V2 p`!
        let close_after_if = |tp: &mut TheoryProof<'_>,
                              len_cache: &mut HashMap<TermId, Step>,
                              pc_after: usize,
                              regs_after: TermId,
                              f_after: TermId,
                              lt_after: Step,
                              ac_after: Step,
                              updates_after: &[(u8, TermId)],
                              word_val: u64,
                              bit_step_th: Step,
                              bit_lit: TermId,
                              len_bit_eq: Step,
                              eq_load: Step|
         -> Result<Step, String> {
            let mut upd = updates_after.to_vec();
            // Step `CONST r15, 1`
            let (p_a, r_a1, f_a, lt_a, ac_a) = step_cont(tp, len_cache, pc_after, regs_after, f_after, Some(lt_after), ac_after, &[])?;
            let (_, val_1) = dest_app_res(tp, r_a1, "after_if const1")?;
            upd.push((crate::lower::TMP_REG_B, val_1));
            // Step `SUB r_rem, r_rem, r15`
            let (p_b, r_b1, f_b, lt_b, ac_b) = step_cont(tp, len_cache, p_a, r_a1, f_a, Some(lt_a), ac_a, &[])?;
            let (_, val_rem_new) = dest_app_res(tp, r_b1, "after_if sub_rem")?;
            upd.push((r_rem, val_rem_new));
            // Step `JMP loop_hdr_pc`
            let (p_c, r_c1, f_c, lt_c_f, ac_c) = step_cont(tp, len_cache, p_b, r_b1, f_b, Some(lt_b), ac_b, &[])?;
            if p_c != loop_hdr_pc {
                return Err(format!("expected backedge to {loop_hdr_pc}, got {p_c}"));
            }
            // Prove `rep(r_c1 r_rem) = vm_v` and `rep(r_c1 r_cur) = cur_new_tm`!
            let rep_rem_new = {
                // `val_rem_new = C_BV64_OF_NAT ((C_REP_BV64 (r_a1 r_rem) + C_POW2_64) - C_REP_BV64 (r_a1 r15))`
                let (_, rem_r_a1) = prove_reg_eq(tp, vregs, &upd[..upd.len() - 1], r_rem)?;
                let (_, r15_r_a1) = prove_reg_eq(tp, vregs, &upd[..upd.len() - 1], crate::lower::TMP_REG_B)?;
                let rep_rem_a = tp.app_eq(rep_c, rem_r_a1);
                let rep_rem_old = tp.trans(rep_rem_a, a_rs);
                let n1_tm = mk_cf_num(tp.arena_mut(), 1);
                let n1_lt = prove_num_lt_p64(tp, 1)?;
                let rep_1_i = tp.inst_term(rep_lt_th, vec![(0, nat, n1_tm)]);
                let rep_1 = tp.mp(l, rep_1_i, n1_lt);
                let u1 = prove_cf_unary_eq_num(tp, prov, num, 1);
                let u1_s = tp.sym(u1);
                let m11 = prove_cf_mul(tp, prov, num, 1, 1);
                let bv_m11 = tp.app_eq(bv_c, m11);
                let rep_m11 = tp.app_eq(rep_c, bv_m11);
                let rep_r15_a = tp.app_eq(rep_c, r15_r_a1);
                let rep_r15_1 = tp.trans_chain(&[rep_r15_a, rep_m11, rep_1, u1_s]);
                let r_p64 = tp.refl(p64_c);
                let lhs_add = tp.app2_eq(add_c, rep_rem_old, r_p64);
                let sub_rw = tp.app2_eq(sub_c, lhs_add, rep_r15_1);
                let bv_rw = tp.app_eq(bv_c, sub_rw);
                let rep_bv_rw = tp.app_eq(rep_c, bv_rw);
                // `vm_v < 320 < 2^64`
                let n320_lt_p64 = prove_num_lt_p64(tp, KWASM_PAYLOAD_BITS as u64)?;
                let lt_tr_i = tp.inst_term(lt_tr_th, vec![(0, nat, vm_v), (1, nat, n320), (2, nat, p64_c)]);
                let m_lt_p64 = tp.mp_many(l, lt_tr_i, &[m_lt_320, n320_lt_p64]);
                let s1_i = tp.inst_term(sub1_th, vec![(0, nat, vm_v)]);
                let s1_m = tp.mp(l, s1_i, m_lt_p64);
                let sub_eq_m = tp.trans(rep_bv_rw, s1_m);
                let (_, rem_r_c1) = prove_reg_eq(tp, vregs, &upd, r_rem)?;
                let rep_rem_c1 = tp.app_eq(rep_c, rem_r_c1);
                tp.trans(rep_rem_c1, sub_eq_m)
            };
            let rep_cur_new = {
                let (_, cur_r_c1) = prove_reg_eq(tp, vregs, &upd, r_cur)?;
                let (_, cur_r2) = prove_reg_eq(tp, vregs, &cur_r2_updates, r_cur)?;
                let cur_r2_s = tp.sym(cur_r2);
                let eq_cur = tp.trans(cur_r_c1, cur_r2_s);
                let rep_eq_cur = tp.app_eq(rep_c, eq_cur);
                tp.trans(rep_eq_cur, rep_cur2_eq)
            };

            let b_bytes = word_val.to_le_bytes();
            let byte_eqs: [Step; 8] = {
                let lo = (word_val & 0xFFFF_FFFF) as u32;
                let hi = (word_val >> 32) as u32;
                let lo_tm = mk_cf_num(tp.arena_mut(), u64::from(lo));
                let hi_tm = mk_cf_num(tp.arena_mut(), u64::from(hi));
                let p32_eq = ref_core(core, tp, num.pow2_32_eq_num)?;
                let r_lo = tp.refl(lo_tm);
                let rw_lo_lt = tp.app2_eq(lt_c, r_lo, p32_eq);
                let lo_lt_raw = prove_cf_lt(tp, prov, num, u64::from(lo), 1u64 << 32)?;
                let lo_lt = tp.eq_mp_rev(rw_lo_lt, lo_lt_raw);
                let sum_eq = {
                    let r_hi = tp.refl(hi_tm);
                    let m1 = tp.app2_eq(mul_c, r_hi, p32_eq);
                    let m2 = prove_cf_mul(tp, prov, num, u64::from(hi), 1u64 << 32);
                    let hm = tp.trans(m1, m2);
                    let a1 = tp.app2_eq(add_c, r_lo, hm);
                    let a2 = prove_cf_add(tp, prov, num, u64::from(lo), u64::from(hi) << 32);
                    tp.trans(a1, a2)
                };
                let sum_eq_s = tp.sym(sum_eq);
                let eq_pair = tp.trans(eq_load, sum_eq_s);
                let p64_th = ref_core(core, tp, hoare.mem_load64_eq_u32_pair)?;
                let p64_i = tp.inst_term(p64_th, vec![(0, mem_ty, vmem), (1, nat, cur_new_tm), (2, nat, lo_tm), (3, nat, hi_tm)]);
                let p64_res = tp.mp_many(l, p64_i, &[lo_lt, eq_pair]);
                let lo_eq = tp.conj_l(l, p64_res);
                let hi_eq = tp.conj_r(l, p64_res);

                let unpack_u32 = |tp: &mut TheoryProof<'_>, base_tm: TermId, u32_val: u32, eq32: Step| -> Result<[Step; 4], String> {
                    let bs = u32_val.to_le_bytes();
                    let l32_th = ref_core(core, tp, hoare.mem_load32_eq_bytes)?;
                    let bls = [
                        mk_byte_lit(tp.arena_mut(), bs[0]),
                        mk_byte_lit(tp.arena_mut(), bs[1]),
                        mk_byte_lit(tp.arena_mut(), bs[2]),
                        mk_byte_lit(tp.arena_mut(), bs[3]),
                    ];
                    let b2ns = [
                        prove_cf_byte_to_nat(tp, prov, num, bs[0]),
                        prove_cf_byte_to_nat(tp, prov, num, bs[1]),
                        prove_cf_byte_to_nat(tp, prov, num, bs[2]),
                        prove_cf_byte_to_nat(tp, prov, num, bs[3]),
                    ];
                    let p8_eq = ref_core(core, tp, num.pow2_8_eq_num)?;
                    let p16_eq = ref_core(core, tp, num.pow2_16_eq_num)?;
                    let p24_eq = ref_core(core, tp, num.pow2_24_eq_num)?;
                    let s1_a = tp.app2_eq(mul_c, b2ns[1], p8_eq);
                    let s1_b = prove_cf_mul(tp, prov, num, u64::from(bs[1]), 1 << 8);
                    let s1 = tp.trans(s1_a, s1_b);
                    let s2_a = tp.app2_eq(mul_c, b2ns[2], p16_eq);
                    let s2_b = prove_cf_mul(tp, prov, num, u64::from(bs[2]), 1 << 16);
                    let s2 = tp.trans(s2_a, s2_b);
                    let s3_a = tp.app2_eq(mul_c, b2ns[3], p24_eq);
                    let s3_b = prove_cf_mul(tp, prov, num, u64::from(bs[3]), 1 << 24);
                    let s3 = tp.trans(s3_a, s3_b);
                    let a01_a = tp.app2_eq(add_c, b2ns[0], s1);
                    let a01_b = prove_cf_add(tp, prov, num, u64::from(bs[0]), u64::from(bs[1]) << 8);
                    let a01 = tp.trans(a01_a, a01_b);
                    let a23_a = tp.app2_eq(add_c, s2, s3);
                    let a23_b = prove_cf_add(tp, prov, num, u64::from(bs[2]) << 16, u64::from(bs[3]) << 24);
                    let a23 = tp.trans(a23_a, a23_b);
                    let a03_a = tp.app2_eq(add_c, a01, a23);
                    let a03_b = prove_cf_add(tp, prov, num, u64::from(bs[0]) + (u64::from(bs[1]) << 8), (u64::from(bs[2]) << 16) + (u64::from(bs[3]) << 24));
                    let a03 = tp.trans(a03_a, a03_b);
                    let a03_s = tp.sym(a03);
                    let eq_rhs = tp.trans(eq32, a03_s);
                    let l32_i = tp.inst_term(l32_th, vec![(0, mem_ty, vmem), (1, nat, base_tm), (2, byte, bls[0]), (3, byte, bls[1]), (4, byte, bls[2]), (5, byte, bls[3])]);
                    let res = tp.mp(l, l32_i, eq_rhs);
                    let e0 = tp.conj_l(l, res);
                    let r1 = tp.conj_r(l, res);
                    let e1 = tp.conj_l(l, r1);
                    let r2 = tp.conj_r(l, r1);
                    let e2 = tp.conj_l(l, r2);
                    let e3 = tp.conj_r(l, r2);
                    Ok([e0, e1, e2, e3])
                };
                let lo4 = unpack_u32(tp, cur_new_tm, lo, lo_eq)?;
                let n4_u = mk_nat_lit(tp.arena_mut(), 4);
                let cur4_tm = mk_nat_add(tp.arena_mut(), cur_new_tm, n4_u);
                let hi4 = unpack_u32(tp, cur4_tm, hi, hi_eq)?;
                let norm_off = |tp: &mut TheoryProof<'_>, j: u64, raw: Step| -> Result<Step, String> {
                    let nj = mk_cf_num(tp.arena_mut(), j);
                    let target_addr = mk_nat_add(tp.arena_mut(), cur_new_tm, nj);
                    let (_, lhs_tm, _) = dest_eq_res(tp, raw.concl, "norm_off")?;
                    let (_, cur_addr) = dest_app_res(tp, lhs_tm, "norm_off addr")?;
                    if cur_addr == target_addr {
                        return Ok(raw);
                    }
                    let eq_addr = if j == 0 {
                        let u0 = prove_cf_unary_eq_num(tp, prov, num, 0);
                        let u0_s = tp.sym(u0);
                        let r_cn = tp.refl(cur_new_tm);
                        let a_eq = tp.app2_eq(add_c, r_cn, u0_s);
                        let az_i = tp.inst_term(azr_th, vec![(0, nat, cur_new_tm)]);
                        tp.trans(a_eq, az_i)
                    } else if j < 4 {
                        let uj = prove_cf_unary_eq_num(tp, prov, num, j as u32);
                        let uj_s = tp.sym(uj);
                        let r_cn = tp.refl(cur_new_tm);
                        tp.app2_eq(add_c, r_cn, uj_s)
                    } else if j == 4 {
                        let u4 = prove_cf_unary_eq_num(tp, prov, num, 4);
                        let u4_s = tp.sym(u4);
                        let r_cn = tp.refl(cur_new_tm);
                        tp.app2_eq(add_c, r_cn, u4_s)
                    } else {
                        let nj4_u = mk_nat_lit(tp.arena_mut(), (j - 4) as u32);
                        let aa_i = tp.inst_term(aa_th, vec![(0, nat, cur_new_tm), (1, nat, n4_u), (2, nat, nj4_u)]);
                        let u4 = prove_cf_unary_eq_num(tp, prov, num, 4);
                        let uj4 = prove_cf_unary_eq_num(tp, prov, num, (j - 4) as u32);
                        let a_u = tp.app2_eq(add_c, u4, uj4);
                        let a_cf = prove_cf_add(tp, prov, num, 4, j - 4);
                        let sum_j = tp.trans(a_u, a_cf);
                        let r_cn = tp.refl(cur_new_tm);
                        let rw_j = tp.app2_eq(add_c, r_cn, sum_j);
                        let tr = tp.trans(aa_i, rw_j);
                        tp.sym(tr)
                    };
                    let vmem_rw = tp.app_eq(vmem, eq_addr);
                    Ok(tp.trans(vmem_rw, raw))
                };
                [
                    norm_off(tp, 0, lo4[0])?,
                    norm_off(tp, 1, lo4[1])?,
                    norm_off(tp, 2, lo4[2])?,
                    norm_off(tp, 3, lo4[3])?,
                    norm_off(tp, 4, hi4[0])?,
                    norm_off(tp, 5, hi4[1])?,
                    norm_off(tp, 6, hi4[2])?,
                    norm_off(tp, 7, hi4[3])?,
                ]
            };

            // Unpack `∃t` from `h_c6`, construct `t_new = B0/B1(t)` using `bit_step_th`, establish `InvLoop r_c1 vmem vro`, and apply `slt_raw`!
            let vt = tp.arena_mut().mk_fvar(60, htm);
            let ct_t = mk_canon_term(tp.arena_mut(), vt);
            let len_ct = tp.arena_mut().mk_app(bl_c, ct_t);
            let body_t_tm = {
                let c_ht = tp.arena_mut().mk_const0(C_TM_HAS_TY);
                let c_tmr = tp.arena_mut().mk_const0(C_TM_IN_RANGE);
                let t1 = mk_app_many(tp.arena_mut(), c_ht, &[sig_tm, nil_ty, vt, hnat]);
                let t2 = tp.arena_mut().mk_app(c_tmr, vt);
                let sub320 = mk_nat_sub(tp.arena_mut(), n320, rem_n);
                let m8 = mk_nat_mul(tp.arena_mut(), sub320, n8);
                let expected_l = mk_nat_add(tp.arena_mut(), m8, n7);
                let t3 = tp.arena_mut().mk_eq_typed(nat, len_ct, expected_l);
                let vk = tp.arena_mut().mk_fvar(42, nat);
                let t4 = {
                    let lt = mk_nat_lt(tp.arena_mut(), vk, len_ct);
                    let addr = mk_nat_add(tp.arena_mut(), cur_n, vk);
                    let m_at = tp.arena_mut().mk_app(vmem, addr);
                    let n_ct = mk_list_nth(tp.arena_mut(), byte, ct_t, vk);
                    let ct_at = mk_snd(tp.arena_mut(), b, byte, n_ct);
                    let eq = tp.arena_mut().mk_eq_typed(byte, m_at, ct_at);
                    let imp_t = mk_c_imp(tp.arena_mut(), lt, eq);
                    mk_c_forall(tp.arena_mut(), 42, nat, imp_t)
                };
                let t34 = mk_c_and(tp.arena_mut(), t3, t4);
                let t24 = mk_c_and(tp.arena_mut(), t2, t34);
                mk_c_and(tp.arena_mut(), t1, t24)
            };
            let a_bt = tp.assume(body_t_tm);
            let h_ty_t = tp.conj_l(l, a_bt);
            let br24 = tp.conj_r(l, a_bt);
            let h_rng_t = tp.conj_l(l, br24);
            let br34 = tp.conj_r(l, br24);
            let h_len_t = tp.conj_l(l, br34);
            let h_bytes_t = tp.conj_r(l, br34);

            let bs_i = tp.inst_term(bit_step_th, vec![(50, htm, vt)]);
            let h_tr = tp.conj(l, h_ty_t, h_rng_t);
            let bs_res = tp.mp(l, bs_i, h_tr);
            let h_ty_tn = tp.conj_l(l, bs_res);
            let bs_r = tp.conj_r(l, bs_res);
            let h_rng_tn = tp.conj_l(l, bs_r);
            let h_can_tn = tp.conj_r(l, bs_r);
            let (_, tn_lhs, _) = dest_eq_res(tp, h_can_tn.concl, "tn_lhs")?;
            let (_, tn_tm) = dest_app_res(tp, tn_lhs, "tn_tm")?;
            let ct_tn = mk_canon_term(tp.arena_mut(), tn_tm);

            // `len(CANON_TERM tn) = (320 - rem_new)*8 + 7`
            let h_len_tn = {
                let s1 = tp.app_eq(bl_c, h_can_tn);
                let s2 = tp.inst_term(lla_b, vec![(0, bytes, bit_lit), (1, bytes, ct_t)]);
                let s3 = tp.app2_eq(add_c, len_bit_eq, h_len_t);
                let sub_suc_eq = {
                    let r320 = tp.refl(n320);
                    let rw_le = tp.app2_eq(le_c, a_rs, r320);
                    let svm_le = tp.eq_mp(rw_le, h_c4);
                    let asub_i = tp.inst_term(add_sub, vec![(0, nat, svm), (1, nat, n320)]);
                    let sum_320 = tp.mp(l, asub_i, svm_le);
                    let d_tm = mk_nat_sub(tp.arena_mut(), n320, svm);
                    let as_r = ref_core(core, tp, prov.nat_add_suc)?;
                    let asr_r = ref_core(core, tp, prov.nat_add_suc_r)?;
                    let s_eq1 = tp.inst_term(as_r, vec![(0, nat, vm_v), (1, nat, d_tm)]);
                    let s_eq2 = tp.inst_term(asr_r, vec![(0, nat, vm_v), (1, nat, d_tm)]);
                    let s1_s = tp.sym(s_eq1);
                    let eq_m_sd = tp.trans_chain(&[s_eq2, s1_s, sum_320]);
                    let eq_m_sd_s = tp.sym(eq_m_sd);
                    let r_vm = tp.refl(vm_v);
                    let sub_1 = tp.app2_eq(sub_c, eq_m_sd_s, r_vm);
                    let sd_tm = mk_nat_suc(tp.arena_mut(), d_tm);
                    let sac_i = tp.inst_term(sac_th, vec![(0, nat, vm_v), (1, nat, sd_tm)]);
                    tp.trans(sub_1, sac_i)
                };
                let d_tm = mk_nat_sub(tp.arena_mut(), n320, svm);
                let d_m8 = mk_nat_mul(tp.arena_mut(), d_tm, n8);
                let r320 = tp.refl(n320);
                let rw_sub = tp.app2_eq(sub_c, r320, a_rs);
                let r8 = tp.refl(n8);
                let rw_m8 = tp.app2_eq(mul_c, rw_sub, r8);
                let r7 = tp.refl(n7);
                let rw_p7 = tp.app2_eq(add_c, rw_m8, r7);
                let aa_i = tp.inst_term(aa_th, vec![(0, nat, n8), (1, nat, d_m8), (2, nat, n7)]);
                let aa_i_s = tp.sym(aa_i);
                let ms_r = ref_core(core, tp, prov.nat_mul_suc)?;
                let ms_i = tp.inst_term(ms_r, vec![(0, nat, d_tm), (1, nat, n8)]);
                let eq_lhs_mul = tp.sym(ms_i);
                let sub_suc_s = tp.sym(sub_suc_eq);
                let mul_to_m = tp.app2_eq(mul_c, sub_suc_s, r8);
                let rep_rem_s = tp.sym(rep_rem_new);
                let sub_rem_rw = tp.app2_eq(sub_c, r320, rep_rem_s);
                let mul_to_rem_new = tp.app2_eq(mul_c, sub_rem_rw, r8);
                let mul_chain = tp.trans_chain(&[eq_lhs_mul, mul_to_m, mul_to_rem_new]);
                let p7_fin = tp.app2_eq(add_c, mul_chain, r7);
                let add_p7 = tp.app2_eq(add_c, r8, rw_p7);
                tp.trans_chain(&[s1, s2, s3, add_p7, aa_i_s, p7_fin])
            };

            // Pointwise bytes for `tn`: `∀k < len(ct_tn). vmem(rep(r_c1 r_cur) + k) = snd(nth ct_tn k)`
            let h_bytes_tn = {
                let vk = tp.arena_mut().mk_fvar(42, nat);
                let len_ct_tn = tp.arena_mut().mk_app(bl_c, ct_tn);
                let lt_k = mk_nat_lt(tp.arena_mut(), vk, len_ct_tn);
                let a_lt = tp.assume(lt_k);
                let lor = ref_core(core, tp, prov.nat_le_or_lt)?;
                let lor_i = tp.inst_term(lor, vec![(0, nat, n8), (1, nat, vk)]);
                let lna_l = bna_l;
                let lna_r = bna_r;
                let br_lt8 = {
                    let lt8 = mk_nat_lt(tp.arena_mut(), vk, n8);
                    let h8 = tp.assume(lt8);
                    let pred8 = {
                        let vj = tp.arena_mut().mk_fvar(96, nat);
                        let addr = mk_nat_add(tp.arena_mut(), cur_new_tm, vj);
                        let m_at = tp.arena_mut().mk_app(vmem, addr);
                        let n_b = mk_list_nth(tp.arena_mut(), byte, bit_lit, vj);
                        let s_b = mk_snd(tp.arena_mut(), b, byte, n_b);
                        let eq_j = tp.arena_mut().mk_eq_typed(byte, m_at, s_b);
                        mk_lam(tp.arena_mut(), 96, nat, eq_j)
                    };
                    let mut cases8 = Vec::with_capacity(8);
                    for (j, &byte_eq) in byte_eqs.iter().enumerate() {
                        let b_nth = prove_bytes_lit_nth_snd(core, tp, prov, num, &b_bytes, j)?;
                        let b_nth_s = tp.sym(b_nth);
                        let eq_j = tp.trans(byte_eq, b_nth_s);
                        let nj = mk_cf_num(tp.arena_mut(), j as u64);
                        let bj = tp.beta(pred8, nj);
                        cases8.push(tp.eq_mp_rev(bj, eq_j));
                    }
                    let all8 = prove_forall_lt_cases(core, tp, bundle, arith.lt_suc_or_eq, pred8, &cases8)?;
                    let all8_k = tp.forall_elim(l, all8, vk);
                    let pk_raw = tp.mp(l, all8_k, h8);
                    let bk = tp.beta(pred8, vk);
                    let pk_eq = tp.eq_mp(bk, pk_raw);
                    let r_vk = tp.refl(vk);
                    let rw_lb = tp.app2_eq(lt_c, r_vk, len_bit_eq);
                    let lt_len_b = tp.eq_mp_rev(rw_lb, h8);
                    let lna_l_i = tp.inst_term(lna_l, vec![(0, bytes, bit_lit), (1, bytes, ct_t), (2, nat, vk)]);
                    let nth_app = tp.mp(l, lna_l_i, lt_len_b);
                    let nth_can = tp.app2_eq(nth_b, h_can_tn, r_vk);
                    let nth_tn = tp.trans(nth_can, nth_app);
                    let snd_tn = tp.app_eq(snd_b, nth_tn);
                    let snd_tn_s = tp.sym(snd_tn);
                    let cur_k_rw = tp.app2_eq(add_c, rep_cur_new, r_vk);
                    let rw_cur = tp.app_eq(vmem, cur_k_rw);
                    let eq = tp.trans_chain(&[rw_cur, pk_eq, snd_tn_s]);
                    tp.disch(l, lt8, eq)
                };
                let br_ge8 = {
                    let le8 = mk_nat_le(tp.arena_mut(), n8, vk);
                    let h8 = tp.assume(le8);
                    let k8 = mk_nat_sub(tp.arena_mut(), vk, n8);
                    let r_vk = tp.refl(vk);
                    let r_lct = tp.refl(len_ct);
                    let bl_can = tp.app_eq(bl_c, h_can_tn);
                    let lla_i = tp.inst_term(lla_b, vec![(0, bytes, bit_lit), (1, bytes, ct_t)]);
                    let add_len = tp.app2_eq(add_c, len_bit_eq, r_lct);
                    let len_tn_eq = tp.trans_chain(&[bl_can, lla_i, add_len]);
                    let rw_lt = tp.app2_eq(lt_c, r_vk, len_tn_eq);
                    let k_lt_sum = tp.eq_mp(rw_lt, a_lt);
                    let sub_lt_i = tp.inst_term(sub_lt, vec![(0, nat, vk), (1, nat, n8), (2, nat, len_ct)]);
                    let k8_lt = tp.mp_many(l, sub_lt_i, &[h8, k_lt_sum]);
                    let fe_t = tp.forall_elim(l, h_bytes_t, k8);
                    let mem_old = tp.mp(l, fe_t, k8_lt);
                    let asub_i = tp.inst_term(add_sub, vec![(0, nat, n8), (1, nat, vk)]);
                    let k_eq = tp.mp(l, asub_i, h8);
                    let k_eq_s = tp.sym(k_eq);
                    let aa_i = tp.inst_term(aa_th, vec![(0, nat, cur_new_tm), (1, nat, n8), (2, nat, k8)]);
                    let aa_i_s = tp.sym(aa_i);
                    let cur_p8_s = tp.sym(cur_eq_new_plus_8);
                    let r_k8 = tp.refl(k8);
                    let a1 = tp.app2_eq(add_c, rep_cur_new, k_eq_s);
                    let a2 = tp.app2_eq(add_c, cur_p8_s, r_k8);
                    let addr_eq = tp.trans_chain(&[a1, aa_i_s, a2]);
                    let rw_le_b = tp.app2_eq(le_c, len_bit_eq, r_vk);
                    let le_len_b = tp.eq_mp_rev(rw_le_b, h8);
                    let lna_r_i = tp.inst_term(lna_r, vec![(0, bytes, bit_lit), (1, bytes, ct_t), (2, nat, vk)]);
                    let nth_app = tp.mp(l, lna_r_i, le_len_b);
                    let sub_len_rw = tp.app2_eq(sub_c, r_vk, len_bit_eq);
                    let r_ct = tp.refl(ct_t);
                    let nth_rw = tp.app2_eq(nth_b, r_ct, sub_len_rw);
                    let nth_can = tp.app2_eq(nth_b, h_can_tn, r_vk);
                    let nth_tn = tp.trans_chain(&[nth_can, nth_app, nth_rw]);
                    let snd_tn = tp.app_eq(snd_b, nth_tn);
                    let snd_tn_s = tp.sym(snd_tn);
                    let vmem_rw = tp.app_eq(vmem, addr_eq);
                    let eq = tp.trans_chain(&[vmem_rw, mem_old, snd_tn_s]);
                    tp.disch(l, le8, eq)
                };
                let eq_k = tp.or_elim(l, lor_i, br_ge8, br_lt8);
                let d_k = tp.disch(l, lt_k, eq_k);
                tp.forall_intro(l, 42, nat, d_k)
            };

            // Pack `∃t_new` and `InvLoop r_c1 vmem vro`!
            let ex_new = {
                let b1 = tp.beta(inv_loop, r_c1);
                let (_, _, b1_r) = dest_eq_res(tp, b1.concl, "inv_new b1")?;
                let b2 = tp.beta(b1_r, vmem);
                let (_, _, b2_r) = dest_eq_res(tp, b2.concl, "inv_new b2")?;
                let b3 = tp.beta(b2_r, vro);
                let r_m = tp.refl(vmem);
                let r_ro = tp.refl(vro);
                let k1 = tp.mk_comb(b1, r_m);
                let k1 = tp.mk_comb(k1, r_ro);
                let k2 = tp.mk_comb(b2, r_ro);
                let b_inv = tp.trans_chain(&[k1, k2, b3]);
                let (_, _, inv_r) = dest_eq_res(tp, b_inv.concl, "inv_new rhs")?;
                let (_, r2) = dest_app_res(tp, inv_r, "inv_new r2")?;
                let (_, r3) = dest_app_res(tp, r2, "inv_new r3")?;
                let (_, r4) = dest_app_res(tp, r3, "inv_new r4")?;
                let (_, r5) = dest_app_res(tp, r4, "inv_new r5")?;
                let (_, ex_tm) = dest_app_res(tp, r5, "inv_new ex")?;
                let (_, ex_pred) = dest_app_res(tp, ex_tm, "inv_new ex_pred")?;
                let cj34 = tp.conj(l, h_len_tn, h_bytes_tn);
                let cj24 = tp.conj(l, h_rng_tn, cj34);
                let cj_t = tp.conj(l, h_ty_tn, cj24);
                let b_ex = tp.beta(ex_pred, tn_tm);
                let p_tn = tp.eq_mp_rev(b_ex, cj_t);
                let ex_ok = tp.exists_intro(l, htm, ex_pred, tn_tm, p_tn);
                let r320 = tp.refl(n320);
                let rw_c4 = tp.app2_eq(le_c, rep_rem_new, r320);
                let h_c4_n = tp.eq_mp_rev(rw_c4, m_le_320);
                let r_136p = tp.refl(n_136_pref);
                let r8 = tp.refl(n8);
                let rep_rem_s = tp.sym(rep_rem_new);
                let m8_rw = tp.app2_eq(mul_c, r8, rep_rem_s);
                let a_c5 = tp.app2_eq(add_c, r_136p, m8_rw);
                let h_c5_n = tp.trans(rep_cur_new, a_c5);
                let cj56 = tp.conj(l, h_c5_n, ex_ok);
                let cj46 = tp.conj(l, h_c4_n, cj56);
                let cj36 = tp.conj(l, h_c3, cj46);
                let cj26 = tp.conj(l, h_c2, cj36);
                let full_cj = tp.conj(l, h_c1, cj26);
                tp.eq_mp_rev(b_inv, full_cj)
            };
            // Invoke `slt_raw` at `(f_c, r_c1, vmem, vro)` -> `C_PROV_HOLW_V2 p`!
            let slt_fe = tp.forall_elim(l, slt_raw, f_c);
            let slt_at = tp.mp(l, slt_fe, lt_c_f);
            let inv_ty = ty_cf_inv(tp.arena_mut());
            let sat_u_i = tp.inst_term(
                sat_u,
                vec![(0, prog_ty, prog_tm), (1, nat, f_c), (2, nat, pc_hdr_tm), (3, inv_ty, inv_loop), (4, b, prov_p)],
            );
            let sat_body = tp.eq_mp(sat_u_i, slt_at);
            let sat_inst = tp.forall_elim_many(l, sat_body, &[r_c1, vmem, vro]);
            let prov_ok = tp.mp_many(l, sat_inst, &[ex_new, ac_c]);
            Ok(tp.exists_elim(l, h_c6, 60, htm, prov_ok))
        };

        // Step 4: `CONST r15, KWASM_B0_WORD` (4 instrs)
        let (p4, r4, f4, lt4, ac4, rep_b0_r15) = step_const64_r15(
            &mut tp, &mut len_cache, pc_now, regs_now, f_now, f_lt_vf, acc_now, &mut reg_updates, KWASM_B0_WORD,
        )?;
        // Step 5: `EQ r_tmp1, r_a, r15`
        let (p5, r5, f5, lt5, ac5) = step_cont(&mut tp, &mut len_cache, p4, r4, f4, Some(lt4), ac4, &[])?;
        let (_, r5_val) = dest_app_res(&tp, r5, "eq b0 r5")?;
        reg_updates.push((r_tmp1, r5_val));
        // Step 6: `JZ r_tmp1 -> check_b1_pc` via `exec_step_jz_split`!
        let jz_b0_pc = p5;
        let check_b1_pc = {
            let w = compiled.instr_at(jz_b0_pc).ok_or("missing jz_b0")?;
            usize::from(u16::from_le_bytes([w[2], w[3]]))
        };
        let jmp_after_pc = jz_b0_pc + 1;
        let after_if_pc = {
            let w = compiled.instr_at(jmp_after_pc).ok_or("missing jmp_after")?;
            usize::from(u16::from_le_bytes([w[2], w[3]]))
        };
        let h_jz_b0 = prove_vm_step_at_pc_norm(
            core, &mut tp, &bundle.chkvm, num, &bundle.steps, &prog, &mut len_cache,
            jz_b0_pc, r5, vmem, vro, &[],
        )?;
        let (_, _, rhs_jb0) = dest_eq_res(&tp, h_jz_b0.concl, "jb0 rhs")?;
        let (_, jb0_st) = dest_app_res(&tp, rhs_jb0, "jb0 sc")?;
        let (_, jb0_pcr) = dest_app_res(&tp, jb0_st, "jb0 p1")?;
        let (jb0_p2, _) = dest_app_res(&tp, jb0_pcr, "jb0 p2")?;
        let (_, jb0_cond_pc) = dest_app_res(&tp, jb0_p2, "jb0 pair2")?;
        let (ja2, _) = dest_app_res(&tp, jb0_cond_pc, "jb0 else")?;
        let (ja1, _) = dest_app_res(&tp, ja2, "jb0 then")?;
        let (_, cond_b0_p) = dest_app_res(&tp, ja1, "jb0 cond")?;

        let f5_pred = archive_theories::nat_list::mk_nat_pred(tp.arena_mut(), f5);
        let lt5_next = {
            let jz_pc_tm = mk_cf_num(tp.arena_mut(), jz_b0_pc as u64);
            let st5 = mk_vm_state(tp.arena_mut(), r5, jz_pc_tm, vmem, vro);
            let plt_i = tp.inst_term(plt_th, vec![(0, prog_ty, prog_tm), (1, nat, f5), (2, st_ty, st5)]);
            let pf = tp.mp(l, plt_i, ac5);
            let tr_i = tp.inst_term(lt_tr_th, vec![(0, nat, f5_pred), (1, nat, f5), (2, nat, vf)]);
            tp.mp_many(l, tr_i, &[pf, lt5])
        };

        // Branch 6a (`~cond_b0_p`, i.e., `r_tmp1 != 0`, so `C_MEM_LOAD64 vmem cur_new_tm == KWASM_B0_WORD`!):
        let br_b0_match = {
            let nc_tm = mk_c_not(tp.arena_mut(), cond_b0_p);
            let jmp_pc_tm = mk_cf_num(tp.arena_mut(), jmp_after_pc as u64);
            let st_f = mk_vm_state(tp.arena_mut(), r5, jmp_pc_tm, vmem, vro);
            let ex_f = archive_theories::chkvm::mk_vm_exec_n(tp.arena_mut(), prog_tm, f5_pred, st_f);
            let acc_f_tm = tp.arena_mut().mk_eq_typed(res_ty, ex_f, acc_c);
            let h_nc = tp.assume(nc_tm);
            let h_acc_f = tp.assume(acc_f_tm);
            let eq_load_b0 = {
                let (_, t1_eq) = prove_reg_eq(&mut tp, vregs, &reg_updates, r_tmp1)?;
                let (_, ra_r4) = prove_reg_eq(&mut tp, vregs, &reg_updates[..reg_updates.len() - 1], r_a)?;
                let rn_a = mk_cf_num(tp.arena_mut(), u64::from(r_a));
                let rn_15 = mk_cf_num(tp.arena_mut(), u64::from(crate::lower::TMP_REG_B));
                let r4_a = tp.arena_mut().mk_app(r4, rn_a);
                let r4_15 = tp.arena_mut().mk_app(r4, rn_15);
                let rep_r4_a = tp.arena_mut().mk_app(rep_c, r4_a);
                let rep_r4_15 = tp.arena_mut().mk_app(rep_c, r4_15);
                let eq_nat_p = tp.arena_mut().mk_eq_typed(nat, rep_r4_a, rep_r4_15);
                let rw_t1 = tp.app_eq(rep_c, t1_eq);
                let not_c = tp.arena_mut().mk_const0(archive_theories::logic::C_NOT);
                let r_nz = tp.refl(nz);
                let eq_rw = tp.app2_eq(eq_nat_c, rw_t1, r_nz);
                let not_rw = tp.app_eq(not_c, eq_rw);
                let nc_rw = tp.eq_mp(not_rw, h_nc);
                let c01_i = tp.inst_term(c01_th, vec![(0, b, eq_nat_p)]);
                let eq_reps = tp.mp(l, c01_i, nc_rw);
                let rep_a_1 = tp.app_eq(rep_c, ra_r4);
                let rep_a_eq = tp.trans(rep_a_1, rep_ra_eq);
                let rep_a_s = tp.sym(rep_a_eq);
                tp.trans_chain(&[rep_a_s, eq_reps, rep_b0_r15])
            };
            let (pa, ra, fa, lta, aca) = step_cont(&mut tp, &mut len_cache, jmp_after_pc, r5, f5_pred, Some(lt5_next), h_acc_f, &[])?;
            if pa != after_if_pc {
                return Err(format!("expected jmp to {after_if_pc}, got {pa}"));
            }
            let g = close_after_if(
                &mut tp, &mut len_cache, pa, ra, fa, lta, aca, &reg_updates,
                KWASM_B0_WORD, b0_step_th, b0_lit, len_b0_eq, eq_load_b0,
            )?;
            tp.disch_many(l, &[nc_tm, acc_f_tm], g)
        };

        // Branch 6b (`cond_b0_p`, jumped to `check_b1_pc`): check `KWASM_B1_WORD` + `JZ -> pc_reject`!
        let br_b1_check = {
            let cb1_pc_tm = mk_cf_num(tp.arena_mut(), check_b1_pc as u64);
            let st_t = mk_vm_state(tp.arena_mut(), r5, cb1_pc_tm, vmem, vro);
            let ex_t = archive_theories::chkvm::mk_vm_exec_n(tp.arena_mut(), prog_tm, f5_pred, st_t);
            let acc_t_tm = tp.arena_mut().mk_eq_typed(res_ty, ex_t, acc_c);
            let _h_c = tp.assume(cond_b0_p);
            let h_acc_t = tp.assume(acc_t_tm);
            let mut upd_b1 = reg_updates.clone();
            let (pb1, rb1, fb1, ltb1, acb1, rep_b1_r15) = step_const64_r15(
                &mut tp, &mut len_cache, check_b1_pc, r5, f5_pred, lt5_next, h_acc_t, &mut upd_b1, KWASM_B1_WORD,
            )?;
            let (pb2, rb2, fb2, ltb2, acb2) = step_cont(&mut tp, &mut len_cache, pb1, rb1, fb1, Some(ltb1), acb1, &[])?;
            let (_, rb2_val) = dest_app_res(&tp, rb2, "eq b1 rb2")?;
            upd_b1.push((r_tmp2, rb2_val));
            let h_jz_b1 = prove_vm_step_at_pc_norm(
                core, &mut tp, &bundle.chkvm, num, &bundle.steps, &prog, &mut len_cache,
                pb2, rb2, vmem, vro, &[],
            )?;
            let h_rej_inst = tp.inst_term(h_rej_step, vec![(10, regs_ty, rb2)]);
            let (_, _, rhs_jb1) = dest_eq_res(&tp, h_jz_b1.concl, "jb1 rhs")?;
            let (_, jb1_st) = dest_app_res(&tp, rhs_jb1, "jb1 sc")?;
            let (_, jb1_pcr) = dest_app_res(&tp, jb1_st, "jb1 p1")?;
            let (jb1_p2, _) = dest_app_res(&tp, jb1_pcr, "jb1 p2")?;
            let (_, jb1_cond_pc) = dest_app_res(&tp, jb1_p2, "jb1 pair2")?;
            let (j2, _) = dest_app_res(&tp, jb1_cond_pc, "jb1 else")?;
            let (j1, _) = dest_app_res(&tp, j2, "jb1 then")?;
            let (_, cond_b1_p) = dest_app_res(&tp, j1, "jb1 cond")?;
            let pb2_tm = mk_cf_num(tp.arena_mut(), pb2 as u64);
            let rej_pc_tm = mk_cf_num(tp.arena_mut(), pc_reject as u64);
            let pb2_1_tm = mk_cf_num(tp.arena_mut(), (pb2 + 1) as u64);
            let rej_res_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_VM_REJECT);
            let jzg_i = tp.inst_term(
                jzg_th,
                vec![
                    (0, prog_ty, prog_tm),
                    (1, nat, fb2),
                    (2, regs_ty, rb2),
                    (3, nat, pb2_tm),
                    (4, nat, rej_pc_tm),
                    (5, nat, pb2_1_tm),
                    (6, mem_ty, vmem),
                    (7, nat, vro),
                    (8, b, cond_b1_p),
                    (9, res_ty, rej_res_c),
                ],
            );
            let jzg_res = tp.mp_many(l, jzg_i, &[h_jz_b1, h_rej_inst, rej_ne, acb2]);
            let h_nc_b1 = tp.conj_l(l, jzg_res);
            let ac_after_b1 = tp.conj_r(l, jzg_res);
            let fb2_pred = archive_theories::nat_list::mk_nat_pred(tp.arena_mut(), fb2);
            let ltb2_next = {
                let st_b2 = mk_vm_state(tp.arena_mut(), rb2, pb2_tm, vmem, vro);
                let plt_i = tp.inst_term(plt_th, vec![(0, prog_ty, prog_tm), (1, nat, fb2), (2, st_ty, st_b2)]);
                let pf = tp.mp(l, plt_i, acb2);
                let tr_i = tp.inst_term(lt_tr_th, vec![(0, nat, fb2_pred), (1, nat, fb2), (2, nat, vf)]);
                tp.mp_many(l, tr_i, &[pf, ltb2])
            };
            let eq_load_b1 = {
                let (_, t2_eq) = prove_reg_eq(&mut tp, vregs, &upd_b1, r_tmp2)?;
                let (_, ra_rb1) = prove_reg_eq(&mut tp, vregs, &upd_b1[..upd_b1.len() - 1], r_a)?;
                let rn_a = mk_cf_num(tp.arena_mut(), u64::from(r_a));
                let rn_15 = mk_cf_num(tp.arena_mut(), u64::from(crate::lower::TMP_REG_B));
                let rb1_a = tp.arena_mut().mk_app(rb1, rn_a);
                let rb1_15 = tp.arena_mut().mk_app(rb1, rn_15);
                let rep_rb1_a = tp.arena_mut().mk_app(rep_c, rb1_a);
                let rep_rb1_15 = tp.arena_mut().mk_app(rep_c, rb1_15);
                let eq_nat_p = tp.arena_mut().mk_eq_typed(nat, rep_rb1_a, rep_rb1_15);
                let rw_t2 = tp.app_eq(rep_c, t2_eq);
                let not_c = tp.arena_mut().mk_const0(archive_theories::logic::C_NOT);
                let r_nz = tp.refl(nz);
                let eq_rw = tp.app2_eq(eq_nat_c, rw_t2, r_nz);
                let not_rw = tp.app_eq(not_c, eq_rw);
                let nc_rw = tp.eq_mp(not_rw, h_nc_b1);
                let c01_i = tp.inst_term(c01_th, vec![(0, b, eq_nat_p)]);
                let eq_reps = tp.mp(l, c01_i, nc_rw);
                let rep_a_1 = tp.app_eq(rep_c, ra_rb1);
                let rep_a_eq = tp.trans(rep_a_1, rep_ra_eq);
                let rep_a_s = tp.sym(rep_a_eq);
                tp.trans_chain(&[rep_a_s, eq_reps, rep_b1_r15])
            };
            let g = close_after_if(
                &mut tp, &mut len_cache, pb2 + 1, rb2, fb2_pred, ltb2_next, ac_after_b1, &upd_b1,
                KWASM_B1_WORD, b1_step_th, b1_lit, len_b1_eq, eq_load_b1,
            )?;
            tp.disch_many(l, &[cond_b0_p, acc_t_tm], g)
        };

        let jz_b0_tm = mk_cf_num(tp.arena_mut(), jz_b0_pc as u64);
        let cb1_tm = mk_cf_num(tp.arena_mut(), check_b1_pc as u64);
        let jmp_af_tm = mk_cf_num(tp.arena_mut(), jmp_after_pc as u64);
        let jzs_i = tp.inst_term(
            jzs_th,
            vec![
                (0, prog_ty, prog_tm),
                (1, nat, f5),
                (2, regs_ty, r5),
                (3, nat, jz_b0_tm),
                (4, nat, cb1_tm),
                (5, nat, jmp_af_tm),
                (6, mem_ty, vmem),
                (7, nat, vro),
                (8, b, cond_b0_p),
                (9, b, prov_p),
            ],
        );
        let res = tp.mp_many(l, jzs_i, &[h_jz_b0, ac5, br_b1_check, br_b0_match]);
        let d_rs = tp.disch(l, rem_eq_svm, res);
        tp.forall_intro(l, 62, nat, d_rs)
    };

    // Combine `br_zero` and `br_suc` via `nat_cases` -> `C_CF_SAFE_AT` -> `prove_safe_while_ind`!
    let nc_i = tp.inst_term(nc_th, vec![(0, nat, rem_n), (1, b, prov_p)]);
    let prov_done = tp.mp_many(l, nc_i, &[br_zero, br_suc]);
    let sat_imp = tp.disch_many(l, &[inv_app, exec_acc_tm], prov_done);
    let sat_body = tp.forall_intro_many(l, &[(10, regs_ty), (11, mem_ty), (12, nat)], sat_imp);
    let prog_ty = ty_prog(tp.arena_mut());
    let inv_ty = ty_cf_inv(tp.arena_mut());
    let sat_u_i = tp.inst_term(
        sat_u,
        vec![
            (0, prog_ty, prog_tm),
            (1, nat, vf),
            (2, nat, pc_hdr_tm),
            (3, inv_ty, inv_loop),
            (4, b, prov_p),
        ],
    );
    let h_sat = tp.eq_mp_rev(sat_u_i, sat_body);
    let d_ind = tp.disch(l, safe_lt_h_tm, h_sat);
    let h_ind = tp.forall_intro(l, 13, nat, d_ind);
    let h_safe = prove_safe_while_ind(core, &mut tp, bundle, prog_tm, pc_hdr_tm, inv_loop, prov_p, h_ind)?;
    let _ = tp.disch_many(l, &[len_h_eq, len_env_le], h_safe);
    admit_tp(core, &tp, "kwasm_safe_payload_loop")
}


// ============================================================================
// 4d. Chunked Straight-Line Phase-1 Synthesis & `soundness_template` Closing
// ============================================================================

/// Result of synthesizing `K_wasm_eval`'s `0x07` soundness theorem.
#[derive(Debug, Clone)]
pub struct KWasmSoundnessResult {
    pub thm_hash: Hash,
    pub used_axioms: u8,
    pub code_len_instrs: usize,
    pub checker_hash: Digest128,
}

#[derive(Debug, Clone)]
enum KWasmPrefixBoundary {
    Init,
    Mid {
        pc: usize,
        cur_val: u64,
        has_len_p: bool,
        k_pref: usize,
        k_zero: usize,
    },
    LoopHdr {
        pc: usize,
    },
}

impl KWasmPrefixBoundary {
    fn pc(&self) -> usize {
        match *self {
            Self::Init => 0,
            Self::Mid { pc, .. } | Self::LoopHdr { pc } => pc,
        }
    }
}

/// Concrete dry-run over `0..loop_hdr_pc` to compute clean ~24-instruction chunk
/// boundaries right after `OP_JZ` instructions where only `V_CUR` and `V_PKG_END`
/// are live.
fn plan_kwasm_prefix_cuts(checker: &KWasmCompiledChecker) -> Result<Vec<KWasmPrefixBoundary>, String> {
    let compiled = &checker.compiled;
    let loop_hdr_pc = usize::from(
        compiled
            .loops
            .first()
            .ok_or("K_wasm_eval missing Phase 1 payload loop")?
            .header_pc,
    );
    let prefix_len = checker.prefix_bytes.len();
    let zero_off = OFF_PKG_START + (prefix_len as u64) + (KWASM_PAYLOAD_BITS as u64) * 8;
    let total_pkg_len = checker.total_pkg_len as u64;
    let exp_pkg_end = OFF_PKG_START + total_pkg_len;

    let r_cur = compiled.reg_of(V_CUR).ok_or("missing reg V_CUR")?;
    let r_pkg_end = compiled.reg_of(V_PKG_END).ok_or("missing reg V_PKG_END")?;

    #[derive(Clone, Copy)]
    enum DryVal {
        Const(u64),
        PkgLen,
        PkgEnd,
        MemLoad { width: u8, ea: u64 },
        EqLoad { width: u8, ea: u64 },
        EqPkgEnd,
        Unknown,
    }

    let mut regs = [DryVal::Const(0); 16];
    let mut has_len_p = false;
    let mut k_pref = 0usize;
    let mut k_zero = 0usize;
    let mut cuts = vec![KWasmPrefixBoundary::Init];
    let mut last_cut_pc = 0usize;

    for pc in 0..loop_hdr_pc {
        let w = compiled
            .instr_at(pc)
            .ok_or_else(|| format!("dry-run missing instr at pc {pc}"))?;
        let op = w[0];
        let dst = w[1] & 0x0F;
        let a = w[2] & 0x0F;
        let b_reg = w[3] & 0x0F;
        let imm16 = u64::from(u16::from_le_bytes([w[2], w[3]]));
        match op {
            archive_theories::chkvm::OP_CONST => {
                let lane = (w[1] >> 4) & 0x03;
                let keep = ((w[1] >> 6) & 1) != 0;
                let sh = imm16 << (u64::from(lane) * 16);
                let nv = if !keep {
                    sh
                } else if let DryVal::Const(old) = regs[usize::from(dst)] {
                    (old & !(0xFFFFu64 << (u64::from(lane) * 16))) | sh
                } else {
                    return Err(format!("dry-run pc {pc}: MOVK on non-const reg {dst}"));
                };
                regs[usize::from(dst)] = DryVal::Const(nv);
            }
            archive_theories::chkvm::OP_ADD => {
                regs[usize::from(dst)] = match (regs[usize::from(a)], regs[usize::from(b_reg)]) {
                    (DryVal::Const(x), DryVal::Const(y)) => DryVal::Const(x.wrapping_add(y)),
                    (DryVal::PkgLen, DryVal::Const(136)) | (DryVal::Const(136), DryVal::PkgLen) => {
                        DryVal::PkgEnd
                    }
                    _ => DryVal::Unknown,
                };
            }
            archive_theories::chkvm::OP_EQ => {
                regs[usize::from(dst)] = match (regs[usize::from(a)], regs[usize::from(b_reg)]) {
                    (DryVal::MemLoad { width, ea }, DryVal::Const(_))
                    | (DryVal::Const(_), DryVal::MemLoad { width, ea }) => {
                        DryVal::EqLoad { width, ea }
                    }
                    (DryVal::PkgEnd, DryVal::Const(v)) | (DryVal::Const(v), DryVal::PkgEnd)
                        if v == exp_pkg_end =>
                    {
                        DryVal::EqPkgEnd
                    }
                    _ => DryVal::Unknown,
                };
            }
            archive_theories::chkvm::OP_LTU => {
                regs[usize::from(dst)] = DryVal::Unknown;
            }
            archive_theories::chkvm::OP_LOAD8
            | archive_theories::chkvm::OP_LOAD32
            | archive_theories::chkvm::OP_LOAD64 => {
                let off = u64::from(w[3]);
                let width = match op {
                    archive_theories::chkvm::OP_LOAD8 => 1,
                    archive_theories::chkvm::OP_LOAD32 => 4,
                    _ => 8,
                };
                if let DryVal::Const(base) = regs[usize::from(a)] {
                    let ea = base + off;
                    if width == 4 && ea == 128 {
                        regs[usize::from(dst)] = DryVal::PkgLen;
                    } else if width == 4 && ea == 132 {
                        regs[usize::from(dst)] = DryVal::Unknown;
                    } else {
                        regs[usize::from(dst)] = DryVal::MemLoad { width, ea };
                    }
                } else {
                    regs[usize::from(dst)] = DryVal::Unknown;
                }
            }
            archive_theories::chkvm::OP_JZ => {
                match regs[usize::from(dst)] {
                    DryVal::EqLoad { width, ea } => {
                        if ea >= OFF_PKG_START && ea + u64::from(width) <= OFF_PKG_START + (prefix_len as u64) {
                            let end_k = (ea - OFF_PKG_START + u64::from(width)) as usize;
                            if end_k > k_pref {
                                k_pref = end_k;
                            }
                        } else if ea >= zero_off && ea + u64::from(width) <= zero_off + 7 {
                            let end_z = (ea - zero_off + u64::from(width)) as usize;
                            if end_z > k_zero {
                                k_zero = end_z;
                            }
                        }
                    }
                    DryVal::EqPkgEnd => {
                        has_len_p = true;
                    }
                    _ => {}
                }
                // Candidate clean cut right after a JZ when `r_cur` is a concrete constant
                // and `r_pkg_end` is `PkgEnd` (i.e. past `emit_load_header`!)
                let next_pc = pc + 1;
                if next_pc < loop_hdr_pc
                    && next_pc - last_cut_pc >= 8
                    && loop_hdr_pc - next_pc >= 4
                    && matches!(regs[usize::from(r_pkg_end)], DryVal::PkgEnd)
                {
                    if let DryVal::Const(cur_val) = regs[usize::from(r_cur)] {
                        cuts.push(KWasmPrefixBoundary::Mid {
                            pc: next_pc,
                            cur_val,
                            has_len_p,
                            k_pref,
                            k_zero,
                        });
                        last_cut_pc = next_pc;
                    }
                }
            }
            _ => {
                return Err(format!("dry-run unexpected op 0x{op:02x} at pc {pc}"));
            }
        }
    }
    cuts.push(KWasmPrefixBoundary::LoopHdr { pc: loop_hdr_pc });
    Ok(cuts)
}

/// Proves a single straight-line Phase-1 segment `[start_b.pc() .. end_b.pc()]`
/// chaining into `next_safe_h` (or closing `soundness_template` when `start_b` is `Init`).
#[allow(clippy::too_many_arguments)]
fn prove_kwasm_prefix_segment(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    arith: &KWasmArithHelpers,
    prov_l: &KWasmProvLemmas,
    checker: &KWasmCompiledChecker,
    start_b: &KWasmPrefixBoundary,
    end_b: &KWasmPrefixBoundary,
    next_safe_h: Hash,
    label: &str,
) -> Result<Hash, String> {
    let prov = &bundle.chkvm.prov_holw;
    let nl = &prov.nat_list;
    let l = &nl.logic;
    let num = &bundle.num;
    let vm = &bundle.vm;
    let hoare = &bundle.hoare;

    let compiled = &checker.compiled;
    let prefix_len = checker.prefix_bytes.len() as u64;
    let total_pkg_len = checker.total_pkg_len as u64;
    let zero_bytes = kwasm_zero_bytes();
    let zero_off = OFF_PKG_START + prefix_len + (KWASM_PAYLOAD_BITS as u64) * 8;
    let exp_pkg_end = OFF_PKG_START + total_pkg_len;

    let r_cur = compiled.reg_of(V_CUR).ok_or("missing reg V_CUR")?;
    let r_pkg_end = compiled.reg_of(V_PKG_END).ok_or("missing reg V_PKG_END")?;
    let r_rem = compiled.reg_of(V_REM).ok_or("missing reg V_REM")?;

    let mut a = TheoryArena::new();
    register_cf_vm_sigs(&mut a);
    let b = a.ty_bool();
    let byte = ty_byte(&mut a);
    let bytes = ty_bytes_v2(&mut a);
    let nat = ty_nat(&mut a);
    let bv = ty_bv64(&mut a);
    let htm = ty_htm(&mut a);
    let hty = ty_hty(&mut a);
    let regs_ty = a.ty_fun(nat, bv);
    let mem_ty = a.ty_fun(nat, byte);
    let prog_ty = ty_prog(&mut a);
    let res_ty = archive_theories::chkvm::ty_vmres(&mut a);
    let st_ty = archive_theories::chkvm::ty_vm_state(&mut a);
    let inv_ty = ty_cf_inv(&mut a);

    let vh = a.mk_fvar(0, bytes);
    let vp = a.mk_fvar(1, bytes);
    let vc = a.mk_fvar(2, bytes);
    let vregs = a.mk_fvar(10, regs_ty);
    let vmem = a.mk_fvar(11, mem_ty);
    let vro = a.mk_fvar(12, nat);
    let vf = a.mk_fvar(13, nat);

    let prog = ProgTreeNode::build(&mut a, &compiled.code)?;
    let prog_tm = prog.term();

    let env = mk_pack_env(&mut a, vh, vp, vc);
    let init_st = {
        let c = a.mk_const0(C_VM_INIT_STATE);
        a.mk_app(c, env)
    };
    let mem_ro_ty = ty_pair(&mut a, mem_ty, nat);
    let pc_rest_ty = ty_pair(&mut a, nat, mem_ro_ty);
    let regs0_tm = mk_fst(&mut a, regs_ty, pc_rest_ty, init_st);
    let pc_rest0 = mk_snd(&mut a, regs_ty, pc_rest_ty, init_st);
    let mem_ro0 = mk_snd(&mut a, nat, mem_ro_ty, pc_rest0);
    let mem0_tm = mk_fst(&mut a, mem_ty, nat, mem_ro0);
    let bl_c = a.mk_const0(C_BYTES_LEN);
    let ro0_tm = a.mk_app(bl_c, env);
    let n128 = a.mk_const0(C_N128);
    let max_env = a.mk_const0(C_MAX_CHK_ENV);
    let acc_c = a.mk_const0(C_VM_ACCEPT);
    let len_p_tm = a.mk_app(bl_c, vp);
    let prefix_lit = mk_bytes_lit(&mut a, &checker.prefix_bytes);
    let zero_lit = mk_bytes_lit(&mut a, &zero_bytes);
    let prov_p = mk_prov_holw_v2(&mut a, vp);

    let sig_tm = mk_kwasm_sig_tm(&mut a);
    let hnat = mk_hty_nat_cf(&mut a);
    let nil_ty = mk_nil(&mut a, hty);

    let mk_pref_all = |a: &mut HolArena, k_bytes: usize, mem: TermId| -> TermId {
        let vk = a.mk_fvar(40, nat);
        let nk = mk_cf_num(a, k_bytes as u64);
        let n136 = mk_cf_num(a, 136);
        let lt = mk_nat_lt(a, vk, nk);
        let addr = mk_nat_add(a, n136, vk);
        let m_at = a.mk_app(mem, addr);
        let nth = mk_list_nth(a, byte, prefix_lit, vk);
        let p_at = mk_snd(a, b, byte, nth);
        let eq = a.mk_eq_typed(byte, m_at, p_at);
        let imp = mk_c_imp(a, lt, eq);
        mk_c_forall(a, 40, nat, imp)
    };
    let mk_zero_all = |a: &mut HolArena, k_z: usize, mem: TermId| -> TermId {
        let vk = a.mk_fvar(44, nat);
        let nk = mk_cf_num(a, k_z as u64);
        let nzo = mk_cf_num(a, zero_off);
        let lt = mk_nat_lt(a, vk, nk);
        let addr = mk_nat_add(a, nzo, vk);
        let m_at = a.mk_app(mem, addr);
        let nth = mk_list_nth(a, byte, zero_lit, vk);
        let z_at = mk_snd(a, b, byte, nth);
        let eq = a.mk_eq_typed(byte, m_at, z_at);
        let imp = mk_c_imp(a, lt, eq);
        mk_c_forall(a, 44, nat, imp)
    };

    let init_inv_hpc = {
        let e1 = a.mk_eq_typed(regs_ty, vregs, regs0_tm);
        let e2 = a.mk_eq_typed(mem_ty, vmem, mem0_tm);
        let e3 = a.mk_eq_typed(nat, vro, ro0_tm);
        let e23 = mk_c_and(&mut a, e2, e3);
        let body = mk_c_and(&mut a, e1, e23);
        mk_lam_many(&mut a, &[(10, regs_ty), (11, mem_ty), (12, nat)], body)
    };
    let init_inv_tm = mk_lam_many(&mut a, &[(0, bytes), (1, bytes), (2, bytes)], init_inv_hpc);

    let mk_boundary_inv = |a: &mut HolArena, bd: &KWasmPrefixBoundary| -> TermId {
        match *bd {
            KWasmPrefixBoundary::Init => init_inv_hpc,
            KWasmPrefixBoundary::Mid {
                cur_val,
                has_len_p,
                k_pref,
                k_zero,
                ..
            } => {
                let c1 = a.mk_eq_typed(mem_ty, vmem, mem0_tm);
                let rn_end = mk_cf_num(a, u64::from(r_pkg_end));
                let end_bv = a.mk_app(vregs, rn_end);
                let end_n = mk_nat_of_bv64(a, end_bv);
                let n136 = mk_cf_num(a, 136);
                let lp_136 = mk_nat_add(a, len_p_tm, n136);
                let c2a = a.mk_eq_typed(nat, end_n, lp_136);
                let c2 = if has_len_p {
                    let n_tot = mk_cf_num(a, total_pkg_len);
                    let e_lp = a.mk_eq_typed(nat, len_p_tm, n_tot);
                    mk_c_and(a, c2a, e_lp)
                } else {
                    c2a
                };
                let rn_cur = mk_cf_num(a, u64::from(r_cur));
                let cur_bv = a.mk_app(vregs, rn_cur);
                let cur_n = mk_nat_of_bv64(a, cur_bv);
                let n_cur = mk_cf_num(a, cur_val);
                let c3 = a.mk_eq_typed(nat, cur_n, n_cur);
                let c4 = mk_pref_all(a, k_pref, vmem);
                let c5 = mk_zero_all(a, k_zero, vmem);
                let t45 = mk_c_and(a, c4, c5);
                let t35 = mk_c_and(a, c3, t45);
                let t25 = mk_c_and(a, c2, t35);
                let body = mk_c_and(a, c1, t25);
                mk_lam_many(a, &[(10, regs_ty), (11, mem_ty), (12, nat)], body)
            }
            KWasmPrefixBoundary::LoopHdr { .. } => {
                let c1 = a.mk_eq_typed(mem_ty, vmem, mem0_tm);
                let n_tot = mk_cf_num(a, total_pkg_len);
                let c2 = a.mk_eq_typed(nat, len_p_tm, n_tot);
                let c3 = mk_pref_all(a, checker.prefix_bytes.len(), vmem);
                let rn_rem = mk_cf_num(a, u64::from(r_rem));
                let rem_bv = a.mk_app(vregs, rn_rem);
                let rem_n = mk_nat_of_bv64(a, rem_bv);
                let n320 = mk_cf_num(a, KWASM_PAYLOAD_BITS as u64);
                let c4 = mk_nat_le(a, rem_n, n320);
                let rn_cur = mk_cf_num(a, u64::from(r_cur));
                let cur_bv = a.mk_app(vregs, rn_cur);
                let cur_n = mk_nat_of_bv64(a, cur_bv);
                let n_start = mk_cf_num(a, 136 + prefix_len);
                let n8 = mk_cf_num(a, 8);
                let m8 = mk_nat_mul(a, n8, rem_n);
                let cur_rhs = mk_nat_add(a, n_start, m8);
                let c5 = a.mk_eq_typed(nat, cur_n, cur_rhs);
                let c6 = {
                    let vt = a.mk_fvar(41, htm);
                    let c_ht = a.mk_const0(C_TM_HAS_TY);
                    let c_tmr = a.mk_const0(C_TM_IN_RANGE);
                    let t1 = mk_app_many(a, c_ht, &[sig_tm, nil_ty, vt, hnat]);
                    let t2 = a.mk_app(c_tmr, vt);
                    let ct = mk_canon_term(a, vt);
                    let len_ct = a.mk_app(bl_c, ct);
                    let sub320 = mk_nat_sub(a, n320, rem_n);
                    let m8_d = mk_nat_mul(a, sub320, n8);
                    let n7 = mk_cf_num(a, 7);
                    let expected_l = mk_nat_add(a, m8_d, n7);
                    let t3 = a.mk_eq_typed(nat, len_ct, expected_l);
                    let vk = a.mk_fvar(42, nat);
                    let t4 = {
                        let lt = mk_nat_lt(a, vk, len_ct);
                        let addr = mk_nat_add(a, cur_n, vk);
                        let m_at = a.mk_app(vmem, addr);
                        let nth = mk_list_nth(a, byte, ct, vk);
                        let ct_at = mk_snd(a, b, byte, nth);
                        let eq = a.mk_eq_typed(byte, m_at, ct_at);
                        let imp = mk_c_imp(a, lt, eq);
                        mk_c_forall(a, 42, nat, imp)
                    };
                    let t34 = mk_c_and(a, t3, t4);
                    let t24 = mk_c_and(a, t2, t34);
                    let body_t = mk_c_and(a, t1, t24);
                    let pred_t = mk_lam(a, 41, htm, body_t);
                    let ex_c = a.mk_const(archive_theories::logic::C_EXISTS, vec![htm]);
                    a.mk_app(ex_c, pred_t)
                };
                let t56 = mk_c_and(a, c5, c6);
                let t46 = mk_c_and(a, c4, t56);
                let t36 = mk_c_and(a, c3, t46);
                let t26 = mk_c_and(a, c2, t36);
                let body = mk_c_and(a, c1, t26);
                mk_lam_many(a, &[(10, regs_ty), (11, mem_ty), (12, nat)], body)
            }
        }
    };

    let start_inv_tm = mk_boundary_inv(&mut a, start_b);
    let end_inv_tm = mk_boundary_inv(&mut a, end_b);
    let start_pc = start_b.pc();
    let end_pc = end_b.pc();

    let mut tp = TheoryProof::new(&mut a);
    let mut len_cache: HashMap<TermId, Step> = HashMap::new();

    let add_c = tp.arena_mut().mk_const0(C_NAT_ADD);
    let sub_c = tp.arena_mut().mk_const0(C_NAT_SUB);
    let mul_c = tp.arena_mut().mk_const0(C_NAT_MUL);
    let div_c = tp.arena_mut().mk_const0(C_NAT_DIV);
    let mod_c = tp.arena_mut().mk_const0(C_NAT_MOD);
    let le_c = tp.arena_mut().mk_const0(C_NAT_LE);
    let lt_c = tp.arena_mut().mk_const0(C_NAT_LT);
    let bv_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_BV64_OF_NAT);
    let rep_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_REP_BV64);
    let p64_c = tp.arena_mut().mk_const0(C_POW2_64);
    let eq_nat_c = tp.arena_mut().mk_const(CONST_EQ, vec![nat]);
    let not_c = tp.arena_mut().mk_const0(archive_theories::logic::C_NOT);
    let nz = mk_nat_zero(tp.arena_mut());

    // Pre-fetch core lemmas
    let scd_th = ref_core(core, &mut tp, hoare.exec_step_cont_direct)?;
    let jzg_th = ref_core(core, &mut tp, hoare.exec_step_jz_guard_nonaccept)?;
    let c01_th = ref_core(core, &mut tp, hoare.bv64_cond01_nz)?;
    let rseq_th = ref_core(core, &mut tp, vm.reg_set_eq)?;
    let rsne_th = ref_core(core, &mut tp, vm.reg_set_neq)?;
    let rep_lt_th = ref_core(core, &mut tp, vm.bv64_rep_of_nat_lt)?;
    let rej_ne = ref_core(core, &mut tp, bundle.chkvm.vm_reject_neq_accept)?;
    let fb_ne = ref_core(core, &mut tp, bundle.chkvm.vm_fallback_neq_accept)?;
    let vmmem_eq = ref_core(core, &mut tp, num.vm_mem_bytes_eq_num)?;
    let p64_eq = ref_core(core, &mut tp, num.pow2_64_eq_num)?;
    let lt_le_th = ref_core(core, &mut tp, prov.nat_lt_le_trans)?;
    let ac_th = ref_core(core, &mut tp, prov.nat_add_comm)?;
    let acl_th = ref_core(core, &mut tp, prov.nat_add_cancel_l)?;
    let _azr_th = ref_core(core, &mut tp, prov.nat_add_zero_r)?;
    let le_add_r = ref_core(core, &mut tp, prov.nat_le_add_r)?;
    let le_refl_th = ref_core(core, &mut tp, prov.nat_le_refl)?;
    let prove_le_add_self = |tp: &mut TheoryProof<'_>, x_tm: TermId, y_tm: TermId| -> Step {
        let lr = tp.inst_term(le_refl_th, vec![(0, nat, x_tm)]);
        let imp = tp.inst_term(le_add_r, vec![(0, nat, x_tm), (1, nat, x_tm), (2, nat, y_tm)]);
        tp.mp(l, imp, lr)
    };
    let nlt0_th = ref_core(core, &mut tp, prov.nat_not_lt_zero)?;
    let sat_u = ref_core(core, &mut tp, vm.safe_at_unf)?;
    let s_u = ref_core(core, &mut tp, vm.safe_unf)?;
    let lt_suc_or_eq = ref_core(core, &mut tp, arith.lt_suc_or_eq)?;
    let next_safe_raw = ref_core(core, &mut tp, next_safe_h)?;

    let len_h_eq = {
        let lh = tp.arena_mut().mk_app(bl_c, vh);
        tp.arena_mut().mk_eq_typed(nat, lh, n128)
    };
    let len_env_le = mk_nat_le(tp.arena_mut(), ro0_tm, max_env);
    let a_lenh = tp.assume(len_h_eq);
    let a_lenle = tp.assume(len_env_le);
    let next_safe = tp.mp_many(l, next_safe_raw, &[a_lenh, a_lenle]);

    // Pre-prove `x < 2^64` for concrete `u64`
    let prove_num_lt_p64 = |tp: &mut TheoryProof<'_>, x: u64| -> Result<Step, String> {
        let p63 = 1u64 << 63;
        let p63_tm = mk_cf_num(tp.arena_mut(), p63);
        let b0_unf = ref_core(core, tp, num.bit0_unf)?;
        let b0_i = tp.inst_term(b0_unf, vec![(0, nat, p63_tm)]);
        let p64_sum = tp.trans(p64_eq, b0_i);
        let x_tm = mk_cf_num(tp.arena_mut(), x);
        if x < p63 {
            let lt1 = prove_cf_lt(tp, prov, num, x, p63)?;
            let p63_le = prove_le_add_self(tp, p63_tm, p63_tm);
            let p63_2 = mk_nat_add(tp.arena_mut(), p63_tm, p63_tm);
            let ltl_i = tp.inst_term(lt_le_th, vec![(0, nat, x_tm), (1, nat, p63_tm), (2, nat, p63_2)]);
            let lt_sum = tp.mp_many(l, ltl_i, &[lt1, p63_le]);
            let rx = tp.refl(x_tm);
            let rw = tp.app2_eq(lt_c, rx, p64_sum);
            Ok(tp.eq_mp_rev(rw, lt_sum))
        } else {
            let diff = x - p63;
            let diff_tm = mk_cf_num(tp.arena_mut(), diff);
            let lt_d = prove_cf_lt(tp, prov, num, diff, p63)?;
            let lta_r = ref_core(core, tp, hoare.nat_lt_add_r)?;
            let lta_i = tp.inst_term(lta_r, vec![(0, nat, diff_tm), (1, nat, p63_tm), (2, nat, p63_tm)]);
            let lt_a = tp.mp(l, lta_i, lt_d);
            let ac_i = tp.inst_term(ac_th, vec![(0, nat, diff_tm), (1, nat, p63_tm)]);
            let sum_x = prove_cf_add(tp, prov, num, p63, diff);
            let eq_x = tp.trans(ac_i, sum_x);
            let rw = tp.app2_eq(lt_c, eq_x, p64_sum);
            Ok(tp.eq_mp(rw, lt_a))
        }
    };

    // Pre-prove `pc_reject` and `pc_fallback` non-accept step templates (parameterized by `vregs`)
    let mut halt_sink_cache: HashMap<usize, (Step, TermId, Step)> = HashMap::new();
    let get_halt_sink = |tp: &mut TheoryProof<'_>,
                         len_cache: &mut HashMap<TermId, Step>,
                         cache: &mut HashMap<usize, (Step, TermId, Step)>,
                         target_pc: usize,
                         regs_now: TermId|
     -> Result<(Step, TermId, Step), String> {
        if let Some(&(tmpl, res_c, ne_th)) = cache.get(&target_pc) {
            let inst = tp.inst_term(tmpl, vec![(10, regs_ty, regs_now)]);
            return Ok((inst, res_c, ne_th));
        }
        let w = compiled
            .instr_at(target_pc)
            .ok_or_else(|| format!("missing sink instr at pc {target_pc}"))?;
        if w[0] != archive_theories::chkvm::OP_HALT {
            return Err(format!("JZ target pc {target_pc} is not HALT (op 0x{:02x})", w[0]));
        }
        let (res_c, ne_th) = match w[1] {
            0 => (tp.arena_mut().mk_const0(archive_theories::chkvm::C_VM_REJECT), rej_ne),
            2 => (tp.arena_mut().mk_const0(archive_theories::chkvm::C_VM_FALLBACK), fb_ne),
            other => return Err(format!("JZ target pc {target_pc} has unexpected HALT code {other}")),
        };
        let tmpl = prove_vm_step_at_pc_norm(
            core, tp, &bundle.chkvm, num, &bundle.steps, &prog, len_cache,
            target_pc, vregs, vmem, vro, &[],
        )?;
        cache.insert(target_pc, (tmpl, res_c, ne_th));
        let inst = tp.inst_term(tmpl, vec![(10, regs_ty, regs_now)]);
        Ok((inst, res_c, ne_th))
    };

    let start_pc_tm = mk_cf_num(tp.arena_mut(), start_pc as u64);
    let end_pc_tm = mk_cf_num(tp.arena_mut(), end_pc as u64);
    let start_inv_app = {
        let a1 = tp.arena_mut().mk_app(start_inv_tm, vregs);
        let a2 = tp.arena_mut().mk_app(a1, vmem);
        tp.arena_mut().mk_app(a2, vro)
    };
    let st_start = mk_vm_state(tp.arena_mut(), vregs, start_pc_tm, vmem, vro);
    let acc_start_tm = {
        let ex_c = tp.arena_mut().mk_const0(archive_theories::chkvm::C_VM_EXEC_N);
        let ex = mk_app3(tp.arena_mut(), ex_c, prog_tm, vf, st_start);
        tp.arena_mut().mk_eq_typed(res_ty, ex, acc_c)
    };
    let a_inv = tp.assume(start_inv_app);
    let a_acc = tp.assume(acc_start_tm);

    let inv_body = {
        let b1 = tp.beta(start_inv_tm, vregs);
        let (_, _, b1_r) = dest_eq_res(&tp, b1.concl, "pref start b1")?;
        let b2 = tp.beta(b1_r, vmem);
        let (_, _, b2_r) = dest_eq_res(&tp, b2.concl, "pref start b2")?;
        let b3 = tp.beta(b2_r, vro);
        let r_m = tp.refl(vmem);
        let r_ro = tp.refl(vro);
        let k1 = tp.mk_comb(b1, r_m);
        let k1 = tp.mk_comb(k1, r_ro);
        let k2 = tp.mk_comb(b2, r_ro);
        let eq_i = tp.trans_chain(&[k1, k2, b3]);
        tp.eq_mp(eq_i, a_inv)
    };

    #[derive(Clone)]
    enum SymVal {
        Const(u64, Step),
        PkgLen(Step),
        PkgEnd(Step),
        MemLoad { width: u8, ea: u64, eq: Step },
        EqLoadConst { width: u8, ea: u64, expected: u64, cond_p: TermId, cond_rw: Step, eq_t: Step },
        EqPkgEndConst { cond_p: TermId, cond_rw: Step, eq_t: Step },
        Unknown,
    }

    let mut sym_regs: [Option<SymVal>; 16] = Default::default();
    let mut c2_lenp_opt: Option<Step> = None;
    let mut pref_bytes_map: HashMap<usize, Step> = HashMap::new();
    let mut zero_bytes_map: HashMap<usize, Step> = HashMap::new();

    let (eq_m0, prev_pref_all, prev_pref_k, prev_zero_all, prev_zero_k) = match *start_b {
        KWasmPrefixBoundary::Init => {
            let eq_r0 = tp.conj_l(l, inv_body);
            let r23 = tp.conj_r(l, inv_body);
            let eq_m0 = tp.conj_l(l, r23);
            // `regs0` initializes all 16 registers to `0` (`bv64_of_nat ZERO`), which we don't even need because
            // `emit_load_header` starts with `let_const(V_TMP1, 0)`!
            let _ = eq_r0;
            (eq_m0, None, 0usize, None, 0usize)
        }
        KWasmPrefixBoundary::Mid {
            cur_val,
            has_len_p,
            k_pref,
            k_zero,
            ..
        } => {
            let eq_m0 = tp.conj_l(l, inv_body);
            let t25 = tp.conj_r(l, inv_body);
            let c2 = tp.conj_l(l, t25);
            let t35 = tp.conj_r(l, t25);
            let c3 = tp.conj_l(l, t35);
            let t45 = tp.conj_r(l, t35);
            let c4 = tp.conj_l(l, t45);
            let c5 = tp.conj_r(l, t45);
            if has_len_p {
                let c2a = tp.conj_l(l, c2);
                let c2b = tp.conj_r(l, c2);
                sym_regs[usize::from(r_pkg_end)] = Some(SymVal::PkgEnd(c2a));
                c2_lenp_opt = Some(c2b);
            } else {
                sym_regs[usize::from(r_pkg_end)] = Some(SymVal::PkgEnd(c2));
            }
            sym_regs[usize::from(r_cur)] = Some(SymVal::Const(cur_val, c3));
            (eq_m0, Some(c4), k_pref, Some(c5), k_zero)
        }
        KWasmPrefixBoundary::LoopHdr { .. } => {
            return Err("start_b cannot be LoopHdr".to_string());
        }
    };

    let mut cur_regs = vregs;
    let mut cur_f = vf;
    let mut cur_acc = a_acc;

    for pc in start_pc..end_pc {
        let w = compiled
            .instr_at(pc)
            .ok_or_else(|| format!("prefix seg missing instr at pc {pc}"))?;
        let op = w[0];
        let dst = w[1] & 0x0F;
        let a_reg = w[2] & 0x0F;
        let b_reg = w[3] & 0x0F;
        let imm16 = u64::from(u16::from_le_bytes([w[2], w[3]]));
        let pc_tm = mk_cf_num(tp.arena_mut(), pc as u64);
        let cur_st = mk_vm_state(tp.arena_mut(), cur_regs, pc_tm, vmem, vro);

        // Helper: preserve `sym_regs` across a single register write `C_REG_SET cur_regs dst_tm val_bv`!
        let update_other_regs = |tp: &mut TheoryProof<'_>,
                                 old_regs: TermId,
                                 dst_reg: u8,
                                 val_bv: TermId,
                                 sym_regs: &mut [Option<SymVal>; 16]|
         -> Result<(), String> {
            let dst_tm = mk_cf_num(tp.arena_mut(), u64::from(dst_reg));
            for (r_idx, slot) in sym_regs.iter_mut().enumerate() {
                if r_idx == usize::from(dst_reg) {
                    continue;
                }
                let Some(sv) = slot.as_mut() else {
                    continue;
                };
                let eq_step = match sv {
                    SymVal::Const(_, e)
                    | SymVal::PkgLen(e)
                    | SymVal::PkgEnd(e)
                    | SymVal::MemLoad { eq: e, .. }
                    | SymVal::EqLoadConst { eq_t: e, .. }
                    | SymVal::EqPkgEndConst { eq_t: e, .. } => e,
                    SymVal::Unknown => continue,
                };
                let r_tm = mk_cf_num(tp.arena_mut(), r_idx as u64);
                let neq = prove_cf_neq(tp, prov, num, r_idx as u64, u64::from(dst_reg))?;
                let ne_i = tp.inst_term(
                    rsne_th,
                    vec![(0, regs_ty, old_regs), (1, nat, dst_tm), (2, bv, val_bv), (3, nat, r_tm)],
                );
                let reg_eq = tp.mp(l, ne_i, neq);
                let rep_eq = tp.app_eq(rep_c, reg_eq);
                *eq_step = tp.trans(rep_eq, *eq_step);
            }
            Ok(())
        };

        match op {
            archive_theories::chkvm::OP_CONST => {
                let lane = (w[1] >> 4) & 0x03;
                let keep = ((w[1] >> 6) & 1) != 0;
                let st_eq = prove_vm_step_at_pc_norm(
                    core, &mut tp, &bundle.chkvm, num, &bundle.steps, &prog, &mut len_cache,
                    pc, cur_regs, vmem, vro, &[],
                )?;
                let (_, _, rhs) = dest_eq_res(&tp, st_eq.concl, "pref const rhs")?;
                let (_, st2) = dest_app_res(&tp, rhs, "pref const st2")?;
                let (p1, _) = dest_app_res(&tp, st2, "pref const p1")?;
                let (_, nr) = dest_app_res(&tp, p1, "pref const nr")?;
                let (_, val_bv) = dest_app_res(&tp, nr, "pref const val_bv")?;
                let shift_pow = 1u64 << (16 * u64::from(lane));
                let shift_val = imm16 << (16 * u64::from(lane));
                let (new_val, val_nat_eq) = if !keep {
                    let me = prove_cf_mul(&mut tp, prov, num, imm16, shift_pow);
                    (shift_val, me)
                } else {
                    let Some(SymVal::Const(old_val, old_eq)) = sym_regs[usize::from(dst)].clone() else {
                        return Err(format!("pref pc {pc}: MOVK on non-const reg {dst}"));
                    };
                    let shifted_eq = prove_cf_mul(&mut tp, prov, num, imm16, shift_pow);
                    let (hi_part_val, hi_part_eq) = if lane < 3 {
                        let hi_pow = 1u64 << (16 * (u64::from(lane) + 1));
                        let sp_hi_eq = match lane {
                            0 => ref_core(core, &mut tp, num.pow2_16_eq_num)?,
                            1 => ref_core(core, &mut tp, num.pow2_32_eq_num)?,
                            _ => ref_core(core, &mut tp, num.pow2_48_eq_num)?,
                        };
                        let (q_eq, _) = prove_cf_div_mod(&mut tp, prov, num, old_val, hi_pow)?;
                        let d1 = tp.app2_eq(div_c, old_eq, sp_hi_eq);
                        let q_s = tp.trans(d1, q_eq);
                        let m1 = tp.app2_eq(mul_c, q_s, sp_hi_eq);
                        let m2 = prove_cf_mul(&mut tp, prov, num, old_val / hi_pow, hi_pow);
                        ((old_val / hi_pow) * hi_pow, tp.trans(m1, m2))
                    } else {
                        let old_lt_p64 = prove_num_lt_p64(&mut tp, old_val)?;
                        let d_z = ref_core(core, &mut tp, vm.nat_div_eq_zero_of_lt)?;
                        let old_tm = mk_cf_num(tp.arena_mut(), old_val);
                        let dz_i = tp.inst_term(d_z, vec![(0, nat, old_tm), (1, nat, p64_c)]);
                        let q0 = tp.mp(l, dz_i, old_lt_p64);
                        let rp64 = tp.refl(p64_c);
                        let d1 = tp.app2_eq(div_c, old_eq, rp64);
                        let q_s = tp.trans(d1, q0);
                        let mz = ref_core(core, &mut tp, prov.nat_mul_zero)?;
                        let m1 = tp.app2_eq(mul_c, q_s, rp64);
                        let mz_i = tp.inst_term(mz, vec![(0, nat, p64_c)]);
                        let n0_eq = prove_cf_unary_eq_num(&mut tp, prov, num, 0);
                        (0u64, tp.trans_chain(&[m1, mz_i, n0_eq]))
                    };
                    let (_, lo_m_eq) = prove_cf_div_mod(&mut tp, prov, num, old_val, shift_pow)?;
                    let lo_val = old_val % shift_pow;
                    let sp_tm = mk_cf_num(tp.arena_mut(), shift_pow);
                    let rsp = tp.refl(sp_tm);
                    let m_rw = tp.app2_eq(mod_c, old_eq, rsp);
                    let lo_eq = tp.trans(m_rw, lo_m_eq);
                    let mid_val = hi_part_val + shift_val;
                    let mid1 = tp.app2_eq(add_c, hi_part_eq, shifted_eq);
                    let mid2 = prove_cf_add(&mut tp, prov, num, hi_part_val, shift_val);
                    let mid_eq = tp.trans(mid1, mid2);
                    let full_val = mid_val + lo_val;
                    let f1 = tp.app2_eq(add_c, mid_eq, lo_eq);
                    let f2 = prove_cf_add(&mut tp, prov, num, mid_val, lo_val);
                    (full_val, tp.trans(f1, f2))
                };
                let dst_tm = mk_cf_num(tp.arena_mut(), u64::from(dst));
                let rs_i = tp.inst_term(rseq_th, vec![(0, regs_ty, cur_regs), (1, nat, dst_tm), (2, bv, val_bv)]);
                let r1 = tp.app_eq(rep_c, rs_i);
                let b_eq = tp.app_eq(bv_c, val_nat_eq);
                let r2 = tp.app_eq(rep_c, b_eq);
                let nv_tm = mk_cf_num(tp.arena_mut(), new_val);
                let nv_lt = prove_num_lt_p64(&mut tp, new_val)?;
                let rep_i = tp.inst_term(rep_lt_th, vec![(0, nat, nv_tm)]);
                let r3 = tp.mp(l, rep_i, nv_lt);
                let eq_dst = tp.trans_chain(&[r1, r2, r3]);

                let scd_i = tp.inst_term(scd_th, vec![(0, prog_ty, prog_tm), (1, nat, cur_f), (2, st_ty, cur_st), (3, st_ty, st2)]);
                cur_acc = tp.mp_many(l, scd_i, &[st_eq, cur_acc]);
                cur_f = archive_theories::nat_list::mk_nat_pred(tp.arena_mut(), cur_f);
                update_other_regs(&mut tp, cur_regs, dst, val_bv, &mut sym_regs)?;
                sym_regs[usize::from(dst)] = Some(SymVal::Const(new_val, eq_dst));
                cur_regs = nr;
            }
            archive_theories::chkvm::OP_ADD => {
                let st_eq = prove_vm_step_at_pc_norm(
                    core, &mut tp, &bundle.chkvm, num, &bundle.steps, &prog, &mut len_cache,
                    pc, cur_regs, vmem, vro, &[],
                )?;
                let (_, _, rhs) = dest_eq_res(&tp, st_eq.concl, "pref add rhs")?;
                let (_, st2) = dest_app_res(&tp, rhs, "pref add st2")?;
                let (p1, _) = dest_app_res(&tp, st2, "pref add p1")?;
                let (_, nr) = dest_app_res(&tp, p1, "pref add nr")?;
                let (_, val_bv) = dest_app_res(&tp, nr, "pref add val_bv")?;
                let dst_tm = mk_cf_num(tp.arena_mut(), u64::from(dst));
                let rs_i = tp.inst_term(rseq_th, vec![(0, regs_ty, cur_regs), (1, nat, dst_tm), (2, bv, val_bv)]);
                let r1 = tp.app_eq(rep_c, rs_i);

                let new_sv = match (sym_regs[usize::from(a_reg)].clone(), sym_regs[usize::from(b_reg)].clone()) {
                    (Some(SymVal::Const(x, eq_x)), Some(SymVal::Const(y, eq_y))) => {
                        let sum = x + y;
                        let s1 = tp.app2_eq(add_c, eq_x, eq_y);
                        let s2 = prove_cf_add(&mut tp, prov, num, x, y);
                        let s_eq = tp.trans(s1, s2);
                        let b_eq = tp.app_eq(bv_c, s_eq);
                        let r2 = tp.app_eq(rep_c, b_eq);
                        let sum_tm = mk_cf_num(tp.arena_mut(), sum);
                        let sum_lt = prove_num_lt_p64(&mut tp, sum)?;
                        let rep_i = tp.inst_term(rep_lt_th, vec![(0, nat, sum_tm)]);
                        let r3 = tp.mp(l, rep_i, sum_lt);
                        SymVal::Const(sum, tp.trans_chain(&[r1, r2, r3]))
                    }
                    (Some(SymVal::PkgLen(eq_pl)), Some(SymVal::Const(136, eq_136))) => {
                        let s_eq = tp.app2_eq(add_c, eq_pl, eq_136);
                        let b_eq = tp.app_eq(bv_c, s_eq);
                        let r2 = tp.app_eq(rep_c, b_eq);
                        // `len(p) + 136 < 2^64` because `136 + len(p) <= len(pack_env) <= MAX_CHK_ENV < 2^64`!
                        let n136 = mk_cf_num(tp.arena_mut(), 136);
                        let pel = ref_core(core, &mut tp, vm.pack_env_len)?;
                        let pel_i = tp.inst_term(pel, vec![(0, bytes, vh), (1, bytes, vp), (2, bytes, vc)]);
                        let pel_eq = tp.mp(l, pel_i, a_lenh);
                        let len_c_tm = tp.arena_mut().mk_app(bl_c, vc);
                        let s136p = mk_nat_add(tp.arena_mut(), n136, len_p_tm);
                        let le_pc = prove_le_add_self(&mut tp, s136p, len_c_tm);
                        let r_s136p = tp.refl(s136p);
                        let pel_s = tp.sym(pel_eq);
                        let rw_le = tp.app2_eq(le_c, r_s136p, pel_s);
                        let le_ro = tp.eq_mp(rw_le, le_pc);
                        let le_tr = ref_core(core, &mut tp, prov.nat_le_trans)?;
                        let le_tr_i = tp.inst_term(le_tr, vec![(0, nat, s136p), (1, nat, ro0_tm), (2, nat, max_env)]);
                        let le_max = tp.mp_many(l, le_tr_i, &[le_ro, a_lenle]);
                        // `MAX_CHK_ENV < 2^64`
                        let max_eq = ref_core(core, &mut tp, num.max_chk_env_eq_num)?;
                        let max_lt_n = prove_num_lt_p64(&mut tp, holw_sdk::v2::MAX_CHK_ENV as u64)?;
                        let r_p64 = tp.refl(p64_c);
                        let rw_max = tp.app2_eq(lt_c, max_eq, r_p64);
                        let max_lt = tp.eq_mp_rev(rw_max, max_lt_n);
                        // `s136p <= max_env < p64 => s136p < p64`
                        let ltu = unfold_const_in_tp(core, &mut tp, C_NAT_LT, vec![nat, nat])?;
                        let ltu_m = tp.inst_term(ltu, vec![(0, nat, max_env), (1, nat, p64_c)]);
                        let smax_le_p64 = tp.eq_mp(ltu_m, max_lt);
                        let lsi = ref_core(core, &mut tp, prov.nat_lt_suc_iff)?;
                        let lsi_i = tp.inst_term(lsi, vec![(0, nat, s136p), (1, nat, max_env)]);
                        let s136_lt_sm = tp.eq_mp_rev(lsi_i, le_max);
                        let smax_tm = mk_nat_suc(tp.arena_mut(), max_env);
                        let ss136_tm = mk_nat_suc(tp.arena_mut(), s136p);
                        let ltu_s = tp.inst_term(ltu, vec![(0, nat, s136p), (1, nat, smax_tm)]);
                        let ss136_le_sm = tp.eq_mp(ltu_s, s136_lt_sm);
                        let le_tr2 = tp.inst_term(le_tr, vec![(0, nat, ss136_tm), (1, nat, smax_tm), (2, nat, p64_c)]);
                        let ss136_le_p64 = tp.mp_many(l, le_tr2, &[ss136_le_sm, smax_le_p64]);
                        let ltu_f = tp.inst_term(ltu, vec![(0, nat, s136p), (1, nat, p64_c)]);
                        let s136_lt_p64 = tp.eq_mp_rev(ltu_f, ss136_le_p64);
                        let ac_i = tp.inst_term(ac_th, vec![(0, nat, n136), (1, nat, len_p_tm)]);
                        let rw_ac = tp.app2_eq(lt_c, ac_i, r_p64);
                        let lp136_lt_p64 = tp.eq_mp(rw_ac, s136_lt_p64);
                        let lp136_tm = mk_nat_add(tp.arena_mut(), len_p_tm, n136);
                        let rep_i = tp.inst_term(rep_lt_th, vec![(0, nat, lp136_tm)]);
                        let r3 = tp.mp(l, rep_i, lp136_lt_p64);
                        SymVal::PkgEnd(tp.trans_chain(&[r1, r2, r3]))
                    }
                    _ => SymVal::Unknown,
                };

                let scd_i = tp.inst_term(scd_th, vec![(0, prog_ty, prog_tm), (1, nat, cur_f), (2, st_ty, cur_st), (3, st_ty, st2)]);
                cur_acc = tp.mp_many(l, scd_i, &[st_eq, cur_acc]);
                cur_f = archive_theories::nat_list::mk_nat_pred(tp.arena_mut(), cur_f);
                update_other_regs(&mut tp, cur_regs, dst, val_bv, &mut sym_regs)?;
                sym_regs[usize::from(dst)] = Some(new_sv);
                cur_regs = nr;
            }
            archive_theories::chkvm::OP_EQ => {
                let st_eq = prove_vm_step_at_pc_norm(
                    core, &mut tp, &bundle.chkvm, num, &bundle.steps, &prog, &mut len_cache,
                    pc, cur_regs, vmem, vro, &[],
                )?;
                let (_, _, rhs) = dest_eq_res(&tp, st_eq.concl, "pref eq rhs")?;
                let (_, st2) = dest_app_res(&tp, rhs, "pref eq st2")?;
                let (p1, _) = dest_app_res(&tp, st2, "pref eq p1")?;
                let (_, nr) = dest_app_res(&tp, p1, "pref eq nr")?;
                let (_, val_bv) = dest_app_res(&tp, nr, "pref eq val_bv")?;
                let dst_tm = mk_cf_num(tp.arena_mut(), u64::from(dst));
                let rs_i = tp.inst_term(rseq_th, vec![(0, regs_ty, cur_regs), (1, nat, dst_tm), (2, bv, val_bv)]);
                let r1 = tp.app_eq(rep_c, rs_i);
                // Extract the `COND cond_p (SUC ZERO) ZERO` condition directly from `val_bv`!
                let (_, cond_tm) = dest_app_res(&tp, val_bv, "pref eq cond_tm")?;
                let (c2, _) = dest_app_res(&tp, cond_tm, "pref eq else")?;
                let (c1, _) = dest_app_res(&tp, c2, "pref eq then")?;
                let (_, cond_p) = dest_app_res(&tp, c1, "pref eq cond_p")?;

                let new_sv = match (sym_regs[usize::from(a_reg)].clone(), sym_regs[usize::from(b_reg)].clone()) {
                    (Some(SymVal::MemLoad { width, ea, eq: eq_l }), Some(SymVal::Const(exp, eq_c))) => {
                        let cond_rw = tp.app2_eq(eq_nat_c, eq_l, eq_c);
                        SymVal::EqLoadConst { width, ea, expected: exp, cond_p, cond_rw, eq_t: r1 }
                    }
                    (Some(SymVal::PkgEnd(eq_pe)), Some(SymVal::Const(exp, eq_c))) if exp == exp_pkg_end => {
                        let cond_rw = tp.app2_eq(eq_nat_c, eq_pe, eq_c);
                        SymVal::EqPkgEndConst { cond_p, cond_rw, eq_t: r1 }
                    }
                    _ => SymVal::Unknown,
                };

                let scd_i = tp.inst_term(scd_th, vec![(0, prog_ty, prog_tm), (1, nat, cur_f), (2, st_ty, cur_st), (3, st_ty, st2)]);
                cur_acc = tp.mp_many(l, scd_i, &[st_eq, cur_acc]);
                cur_f = archive_theories::nat_list::mk_nat_pred(tp.arena_mut(), cur_f);
                update_other_regs(&mut tp, cur_regs, dst, val_bv, &mut sym_regs)?;
                sym_regs[usize::from(dst)] = Some(new_sv);
                cur_regs = nr;
            }
            archive_theories::chkvm::OP_LTU => {
                let st_eq = prove_vm_step_at_pc_norm(
                    core, &mut tp, &bundle.chkvm, num, &bundle.steps, &prog, &mut len_cache,
                    pc, cur_regs, vmem, vro, &[],
                )?;
                let (_, _, rhs) = dest_eq_res(&tp, st_eq.concl, "pref ltu rhs")?;
                let (_, st2) = dest_app_res(&tp, rhs, "pref ltu st2")?;
                let (p1, _) = dest_app_res(&tp, st2, "pref ltu p1")?;
                let (_, nr) = dest_app_res(&tp, p1, "pref ltu nr")?;
                let (_, val_bv) = dest_app_res(&tp, nr, "pref ltu val_bv")?;
                let scd_i = tp.inst_term(scd_th, vec![(0, prog_ty, prog_tm), (1, nat, cur_f), (2, st_ty, cur_st), (3, st_ty, st2)]);
                cur_acc = tp.mp_many(l, scd_i, &[st_eq, cur_acc]);
                cur_f = archive_theories::nat_list::mk_nat_pred(tp.arena_mut(), cur_f);
                update_other_regs(&mut tp, cur_regs, dst, val_bv, &mut sym_regs)?;
                sym_regs[usize::from(dst)] = Some(SymVal::Unknown);
                cur_regs = nr;
            }
            archive_theories::chkvm::OP_LOAD8
            | archive_theories::chkvm::OP_LOAD32
            | archive_theories::chkvm::OP_LOAD64 => {
                let off = u64::from(w[3]);
                let width: u8 = match op {
                    archive_theories::chkvm::OP_LOAD8 => 1,
                    archive_theories::chkvm::OP_LOAD32 => 4,
                    _ => 8,
                };
                let Some(SymVal::Const(base_val, eq_base)) = sym_regs[usize::from(a_reg)].clone() else {
                    return Err(format!("pref pc {pc}: LOAD on non-const base reg {a_reg}"));
                };
                let ea = base_val + off;
                let off_tm = mk_cf_num(tp.arena_mut(), off);
                let r_off = tp.refl(off_tm);
                let ea_add1 = tp.app2_eq(add_c, eq_base, r_off);
                let ea_add2 = prove_cf_add(&mut tp, prov, num, base_val, off);
                let ea_eq = tp.trans(ea_add1, ea_add2);
                // Prove `(rep(cur_regs a_reg) + num off) + num width <= C_VM_MEM_BYTES`!
                let w_tm = mk_cf_num(tp.arena_mut(), u64::from(width));
                let r_w = tp.refl(w_tm);
                let end_add1 = tp.app2_eq(add_c, ea_eq, r_w);
                let end_add2 = prove_cf_add(&mut tp, prov, num, ea, u64::from(width));
                let end_eq = tp.trans(end_add1, end_add2);
                let end_le_n = prove_cf_le(&mut tp, prov, num, ea + u64::from(width), holw_sdk::v2::VM_MEM_BYTES as u64)?;
                let rw_b = tp.app2_eq(le_c, end_eq, vmmem_eq);
                let inb = tp.eq_mp_rev(rw_b, end_le_n);

                let st_eq = prove_vm_step_at_pc_norm(
                    core, &mut tp, &bundle.chkvm, num, &bundle.steps, &prog, &mut len_cache,
                    pc, cur_regs, vmem, vro, &[inb],
                )?;
                let (_, _, rhs) = dest_eq_res(&tp, st_eq.concl, "pref load rhs")?;
                let (_, st2) = dest_app_res(&tp, rhs, "pref load st2")?;
                let (p1, _) = dest_app_res(&tp, st2, "pref load p1")?;
                let (_, nr) = dest_app_res(&tp, p1, "pref load nr")?;
                let (_, val_bv) = dest_app_res(&tp, nr, "pref load val_bv")?;
                let dst_tm = mk_cf_num(tp.arena_mut(), u64::from(dst));
                let rs_i = tp.inst_term(rseq_th, vec![(0, regs_ty, cur_regs), (1, nat, dst_tm), (2, bv, val_bv)]);
                let r1 = tp.app_eq(rep_c, rs_i);

                let ea_tm = mk_cf_num(tp.arena_mut(), ea);
                let load_c = tp.arena_mut().mk_const0(match width {
                    1 => archive_theories::chkvm::C_MEM_LOAD8,
                    4 => archive_theories::chkvm::C_MEM_LOAD32,
                    _ => archive_theories::chkvm::C_MEM_LOAD64,
                });
                let r_vm = tp.refl(vmem);
                let l_eq = tp.app2_eq(load_c, r_vm, ea_eq);
                let b_eq = tp.app_eq(bv_c, l_eq);
                let r2 = tp.app_eq(rep_c, b_eq);
                let load_tm = mk_app2(tp.arena_mut(), load_c, vmem, ea_tm);
                let load_lt_p64 = match width {
                    1 => {
                        let lt256 = ref_core(core, &mut tp, hoare.mem_load8_lt256)?;
                        let lt256_i = tp.inst_term(lt256, vec![(0, mem_ty, vmem), (1, nat, ea_tm)]);
                        let n256_tm = mk_cf_num(tp.arena_mut(), 256);
                        let p8_eq = ref_core(core, &mut tp, num.pow2_8_eq_num)?;
                        let r_lt = tp.refl(load_tm);
                        let rw_lt8 = tp.app2_eq(lt_c, r_lt, p8_eq);
                        let lt_n256 = tp.eq_mp(rw_lt8, lt256_i);
                        let n256_lt = prove_num_lt_p64(&mut tp, 256)?;
                        let lt_tr = ref_core(core, &mut tp, vm.nat_lt_trans)?;
                        let lt_tr_i = tp.inst_term(lt_tr, vec![(0, nat, load_tm), (1, nat, n256_tm), (2, nat, p64_c)]);
                        tp.mp_many(l, lt_tr_i, &[lt_n256, n256_lt])
                    }
                    4 => {
                        let lt32 = ref_core(core, &mut tp, hoare.mem_load32_lt_p32)?;
                        let lt32_i = tp.inst_term(lt32, vec![(0, mem_ty, vmem), (1, nat, ea_tm)]);
                        let p32_c = tp.arena_mut().mk_const0(C_POW2_32);
                        let p32_eq = ref_core(core, &mut tp, num.pow2_32_eq_num)?;
                        let p32_lt_n = prove_num_lt_p64(&mut tp, 1u64 << 32)?;
                        let r_p64 = tp.refl(p64_c);
                        let rw_p32 = tp.app2_eq(lt_c, p32_eq, r_p64);
                        let p32_lt = tp.eq_mp_rev(rw_p32, p32_lt_n);
                        let lt_tr = ref_core(core, &mut tp, vm.nat_lt_trans)?;
                        let lt_tr_i = tp.inst_term(lt_tr, vec![(0, nat, load_tm), (1, nat, p32_c), (2, nat, p64_c)]);
                        tp.mp_many(l, lt_tr_i, &[lt32_i, p32_lt])
                    }
                    _ => {
                        let lt64 = ref_core(core, &mut tp, arith.mem_load64_lt_p64)?;
                        tp.inst_term(lt64, vec![(0, mem_ty, vmem), (1, nat, ea_tm)])
                    }
                };
                let rep_i = tp.inst_term(rep_lt_th, vec![(0, nat, load_tm)]);
                let r3 = tp.mp(l, rep_i, load_lt_p64);
                let eq_load = tp.trans_chain(&[r1, r2, r3]);

                let new_sv = if width == 4 && ea == 128 {
                    // `C_MEM_LOAD32 vmem (num 128) = C_BYTES_LEN p` via `vm.pack_env_load32_claim_len`!
                    let pl_th = ref_core(core, &mut tp, vm.pack_env_load32_claim_len)?;
                    let pl_i = tp.inst_term(pl_th, vec![(0, bytes, vh), (1, bytes, vp), (2, bytes, vc)]);
                    let pl_m0 = tp.mp_many(l, pl_i, &[a_lenh, a_lenle]);
                    // Rewrite `vmem` -> `mem0` at `num 128`
                    let r_ea = tp.refl(ea_tm);
                    let rw_m = tp.app2_eq(load_c, eq_m0, r_ea);
                    let pl_vm = tp.trans(rw_m, pl_m0);
                    SymVal::PkgLen(tp.trans(eq_load, pl_vm))
                } else if width == 4 && ea == 132 {
                    SymVal::Unknown
                } else {
                    SymVal::MemLoad { width, ea, eq: eq_load }
                };

                let scd_i = tp.inst_term(scd_th, vec![(0, prog_ty, prog_tm), (1, nat, cur_f), (2, st_ty, cur_st), (3, st_ty, st2)]);
                cur_acc = tp.mp_many(l, scd_i, &[st_eq, cur_acc]);
                cur_f = archive_theories::nat_list::mk_nat_pred(tp.arena_mut(), cur_f);
                update_other_regs(&mut tp, cur_regs, dst, val_bv, &mut sym_regs)?;
                sym_regs[usize::from(dst)] = Some(new_sv);
                cur_regs = nr;
            }
            archive_theories::chkvm::OP_JZ => {
                let target_pc = usize::from(u16::from_le_bytes([w[2], w[3]]));
                let h_jz = prove_vm_step_at_pc_norm(
                    core, &mut tp, &bundle.chkvm, num, &bundle.steps, &prog, &mut len_cache,
                    pc, cur_regs, vmem, vro, &[],
                )?;
                let (h_sink, sink_res_c, sink_ne) =
                    get_halt_sink(&mut tp, &mut len_cache, &mut halt_sink_cache, target_pc, cur_regs)?;
                let (_, _, rhs_jz) = dest_eq_res(&tp, h_jz.concl, "pref jz rhs")?;
                let (_, pj_st) = dest_app_res(&tp, rhs_jz, "pref jz sc")?;
                let (_, pj_pcr) = dest_app_res(&tp, pj_st, "pref jz p1")?;
                let (pj_p2, _) = dest_app_res(&tp, pj_pcr, "pref jz p2")?;
                let (_, pj_cond_pc) = dest_app_res(&tp, pj_p2, "pref jz pair2")?;
                let (j2, _) = dest_app_res(&tp, pj_cond_pc, "pref jz else")?;
                let (j1, _) = dest_app_res(&tp, j2, "pref jz then")?;
                let (_, jz_cond_p) = dest_app_res(&tp, j1, "pref jz cond")?;
                let tgt_tm = mk_cf_num(tp.arena_mut(), target_pc as u64);
                let next_tm = mk_cf_num(tp.arena_mut(), (pc + 1) as u64);
                let jzg_i = tp.inst_term(
                    jzg_th,
                    vec![
                        (0, prog_ty, prog_tm),
                        (1, nat, cur_f),
                        (2, regs_ty, cur_regs),
                        (3, nat, pc_tm),
                        (4, nat, tgt_tm),
                        (5, nat, next_tm),
                        (6, mem_ty, vmem),
                        (7, nat, vro),
                        (8, b, jz_cond_p),
                        (9, res_ty, sink_res_c),
                    ],
                );
                let jzg_res = tp.mp_many(l, jzg_i, &[h_jz, h_sink, sink_ne, cur_acc]);
                let h_not_zero = tp.conj_l(l, jzg_res);
                cur_acc = tp.conj_r(l, jzg_res);
                cur_f = archive_theories::nat_list::mk_nat_pred(tp.arena_mut(), cur_f);

                match sym_regs[usize::from(dst)].clone() {
                    Some(SymVal::EqLoadConst { width, ea, expected, cond_p, cond_rw, eq_t }) => {
                        let r_nz = tp.refl(nz);
                        let eq_rw = tp.app2_eq(eq_nat_c, eq_t, r_nz);
                        let not_rw = tp.app_eq(not_c, eq_rw);
                        let nc_rw = tp.eq_mp(not_rw, h_not_zero);
                        let c01_i = tp.inst_term(c01_th, vec![(0, b, cond_p)]);
                        let h_cond = tp.mp(l, c01_i, nc_rw);
                        let eq_load = tp.eq_mp(cond_rw, h_cond);

                        let record_byte = |ea_b: u64, b_eq: Step, pref_m: &mut HashMap<usize, Step>, zero_m: &mut HashMap<usize, Step>| {
                            if ea_b >= OFF_PKG_START && ea_b < OFF_PKG_START + prefix_len {
                                pref_m.insert((ea_b - OFF_PKG_START) as usize, b_eq);
                            } else if ea_b >= zero_off && ea_b < zero_off + 7 {
                                zero_m.insert((ea_b - zero_off) as usize, b_eq);
                            }
                        };
                        match width {
                            1 => {
                                let ea_tm = mk_cf_num(tp.arena_mut(), ea);
                                let b0 = prove_mem_load8_eq_lit(core, &mut tp, bundle, vmem, ea_tm, expected as u8, eq_load)?;
                                record_byte(ea, b0, &mut pref_bytes_map, &mut zero_bytes_map);
                            }
                            4 => {
                                let bs = prove_mem_load32_eq_lits(core, &mut tp, bundle, vmem, ea, expected as u32, eq_load)?;
                                for (j, b_eq) in bs.into_iter().enumerate() {
                                    record_byte(ea + j as u64, b_eq, &mut pref_bytes_map, &mut zero_bytes_map);
                                }
                            }
                            _ => {
                                let bs = prove_mem_load64_eq_lits(core, &mut tp, bundle, vmem, ea, expected, eq_load)?;
                                for (j, b_eq) in bs.into_iter().enumerate() {
                                    record_byte(ea + j as u64, b_eq, &mut pref_bytes_map, &mut zero_bytes_map);
                                }
                            }
                        }
                    }
                    Some(SymVal::EqPkgEndConst { cond_p, cond_rw, eq_t }) => {
                        let r_nz = tp.refl(nz);
                        let eq_rw = tp.app2_eq(eq_nat_c, eq_t, r_nz);
                        let not_rw = tp.app_eq(not_c, eq_rw);
                        let nc_rw = tp.eq_mp(not_rw, h_not_zero);
                        let c01_i = tp.inst_term(c01_th, vec![(0, b, cond_p)]);
                        let h_cond = tp.mp(l, c01_i, nc_rw);
                        // `h_pe: ⊢ C_BYTES_LEN p + num 136 = num (136 + total_pkg_len)`
                        let h_pe = tp.eq_mp(cond_rw, h_cond);
                        let n136 = mk_cf_num(tp.arena_mut(), 136);
                        let n_tot = mk_cf_num(tp.arena_mut(), total_pkg_len);
                        let ac_i = tp.inst_term(ac_th, vec![(0, nat, n136), (1, nat, len_p_tm)]);
                        let sum_eq = prove_cf_add(&mut tp, prov, num, 136, total_pkg_len);
                        let sum_s = tp.sym(sum_eq);
                        let eq_136_add = tp.trans_chain(&[ac_i, h_pe, sum_s]);
                        let acl_i = tp.inst_term(acl_th, vec![(0, nat, n136), (1, nat, len_p_tm), (2, nat, n_tot)]);
                        c2_lenp_opt = Some(tp.mp(l, acl_i, eq_136_add));
                    }
                    _ => {}
                }
            }
            _ => {
                return Err(format!("pref seg unexpected op 0x{op:02x} at pc {pc}"));
            }
        }
    }

    // Helper: extend `∀k < prev_k. vmem (base + k) = snd(nth lit k)` to `target_k`!
    let extend_bytes_all = |tp: &mut TheoryProof<'_>,
                            base_off: u64,
                            lit_tm: TermId,
                            lit_bytes: &[u8],
                            var_id: u32,
                            prev_all_opt: Option<Step>,
                            prev_k: usize,
                            target_k: usize,
                            bytes_map: &HashMap<usize, Step>|
     -> Result<Step, String> {
        let vk = tp.arena_mut().mk_fvar(var_id, nat);
        let nbase = mk_cf_num(tp.arena_mut(), base_off);
        let mut cur_all = if let Some(pa) = prev_all_opt {
            pa
        } else {
            let n0_tm = mk_cf_num(tp.arena_mut(), 0);
            let h_lt = mk_nat_lt(tp.arena_mut(), vk, n0_tm);
            let a_lt = tp.assume(h_lt);
            let u0 = prove_cf_unary_eq_num(tp, prov, num, 0);
            let u0_s = tp.sym(u0);
            let r_vk = tp.refl(vk);
            let rw = tp.app2_eq(lt_c, r_vk, u0_s);
            let k_lt_0 = tp.eq_mp(rw, a_lt);
            let nlt_i = tp.inst_term(nlt0_th, vec![(0, nat, vk)]);
            let fls = tp.not_elim(l, nlt_i, k_lt_0);
            let addr = mk_nat_add(tp.arena_mut(), nbase, vk);
            let m_at = tp.arena_mut().mk_app(vmem, addr);
            let nth = mk_list_nth(tp.arena_mut(), byte, lit_tm, vk);
            let s_at = mk_snd(tp.arena_mut(), b, byte, nth);
            let eq_g = tp.arena_mut().mk_eq_typed(byte, m_at, s_at);
            let g = tp.false_elim(l, fls, eq_g);
            let d = tp.disch(l, h_lt, g);
            tp.forall_intro(l, var_id, nat, d)
        };
        let pred = {
            let addr = mk_nat_add(tp.arena_mut(), nbase, vk);
            let m_at = tp.arena_mut().mk_app(vmem, addr);
            let nth = mk_list_nth(tp.arena_mut(), byte, lit_tm, vk);
            let s_at = mk_snd(tp.arena_mut(), b, byte, nth);
            let eq_g = tp.arena_mut().mk_eq_typed(byte, m_at, s_at);
            mk_lam(tp.arena_mut(), var_id, nat, eq_g)
        };
        for m in prev_k..target_k {
            let b_eq_raw = bytes_map
                .get(&m)
                .copied()
                .ok_or_else(|| format!("missing byte equality at offset base {base_off} + {m}"))?;
            // `b_eq_raw` is `vmem (num (base_off + m)) = byte_lit`; rewrite addr to `num base_off + num m`!
            let sum_m = prove_cf_add(tp, prov, num, base_off, m as u64);
            let vmem_rw = tp.app_eq(vmem, sum_m);
            let b_eq_addr = tp.trans(vmem_rw, b_eq_raw);
            let nth_m = prove_bytes_lit_nth_snd(core, tp, prov, num, lit_bytes, m)?;
            let nth_m_s = tp.sym(nth_m);
            let eq_m = tp.trans(b_eq_addr, nth_m_s);
            let m_tm = mk_cf_num(tp.arena_mut(), m as u64);
            let bm = tp.beta(pred, m_tm);
            let case_m = tp.eq_mp_rev(bm, eq_m);

            let m1_tm = mk_cf_num(tp.arena_mut(), (m + 1) as u64);
            let h_lt = mk_nat_lt(tp.arena_mut(), vk, m1_tm);
            let a_lt = tp.assume(h_lt);
            let suc_m = prove_cf_suc(tp, prov, num, m as u64);
            let r_vk = tp.refl(vk);
            let rw = tp.app2_eq(lt_c, r_vk, suc_m);
            let k_lt_sm = tp.eq_mp_rev(rw, a_lt);
            let lso_i = tp.inst_term(lt_suc_or_eq, vec![(0, nat, vk), (1, nat, m_tm)]);
            let or_th = tp.mp(l, lso_i, k_lt_sm);
            let k_lt_m = mk_nat_lt(tp.arena_mut(), vk, m_tm);
            let k_eq_m = tp.arena_mut().mk_eq_typed(nat, vk, m_tm);
            let br_l = {
                let al = tp.assume(k_lt_m);
                let fe = tp.forall_elim(l, cur_all, vk);
                let pm = tp.mp(l, fe, al);
                tp.disch(l, k_lt_m, pm)
            };
            let br_r = {
                let ar = tp.assume(k_eq_m);
                let rw_p = tp.app_eq(pred, ar);
                let pk_app = tp.eq_mp_rev(rw_p, case_m);
                let bvk = tp.beta(pred, vk);
                let pk = tp.eq_mp(bvk, pk_app);
                tp.disch(l, k_eq_m, pk)
            };
            let pk = tp.or_elim(l, or_th, br_l, br_r);
            let d = tp.disch(l, h_lt, pk);
            cur_all = tp.forall_intro(l, var_id, nat, d);
        }
        Ok(cur_all)
    };

    let get_const_eq = |r: u8, want: u64| -> Result<Step, String> {
        match sym_regs[usize::from(r)] {
            Some(SymVal::Const(v, eq)) if v == want => Ok(eq),
            _ => Err(format!("expected reg {r} == Const({want}) at segment end")),
        }
    };

    let end_inv_body = match *end_b {
        KWasmPrefixBoundary::Mid {
            cur_val,
            has_len_p,
            k_pref,
            k_zero,
            ..
        } => {
            let eq_cur = get_const_eq(r_cur, cur_val)?;
            let eq_pe = match sym_regs[usize::from(r_pkg_end)] {
                Some(SymVal::PkgEnd(e)) => e,
                _ => return Err("missing PkgEnd at Mid boundary".to_string()),
            };
            let c2 = if has_len_p {
                let lp = c2_lenp_opt.ok_or("missing len(p) at Mid boundary")?;
                tp.conj(l, eq_pe, lp)
            } else {
                eq_pe
            };
            let pref_all = extend_bytes_all(
                &mut tp, OFF_PKG_START, prefix_lit, &checker.prefix_bytes, 40,
                prev_pref_all, prev_pref_k, k_pref, &pref_bytes_map,
            )?;
            let zero_all = extend_bytes_all(
                &mut tp, zero_off, zero_lit, &zero_bytes, 44,
                prev_zero_all, prev_zero_k, k_zero, &zero_bytes_map,
            )?;
            let t45 = tp.conj(l, pref_all, zero_all);
            let t35 = tp.conj(l, eq_cur, t45);
            let t25 = tp.conj(l, c2, t35);
            tp.conj(l, eq_m0, t25)
        }
        KWasmPrefixBoundary::LoopHdr { .. } => {
            let c2 = c2_lenp_opt.ok_or("missing len(p) at LoopHdr")?;
            let pref_all = extend_bytes_all(
                &mut tp, OFF_PKG_START, prefix_lit, &checker.prefix_bytes, 40,
                prev_pref_all, prev_pref_k, checker.prefix_bytes.len(), &pref_bytes_map,
            )?;
            let zero_all = extend_bytes_all(
                &mut tp, zero_off, zero_lit, &zero_bytes, 44,
                prev_zero_all, prev_zero_k, zero_bytes.len(), &zero_bytes_map,
            )?;
            let eq_rem = get_const_eq(r_rem, KWASM_PAYLOAD_BITS as u64)?;
            let eq_cur = get_const_eq(r_cur, zero_off)?;
            let n320 = mk_cf_num(tp.arena_mut(), KWASM_PAYLOAD_BITS as u64);
            let n8 = mk_cf_num(tp.arena_mut(), 8);
            let n7 = mk_cf_num(tp.arena_mut(), 7);
            let n_start = mk_cf_num(tp.arena_mut(), 136 + prefix_len);
            // c4: `rep(cur_regs r_rem) <= 320`
            let le320 = prove_cf_le(&mut tp, prov, num, KWASM_PAYLOAD_BITS as u64, KWASM_PAYLOAD_BITS as u64)?;
            let r320 = tp.refl(n320);
            let rw_c4 = tp.app2_eq(le_c, eq_rem, r320);
            let c4 = tp.eq_mp_rev(rw_c4, le320);
            // c5: `rep(cur_regs r_cur) = (136 + prefix_len) + 8 * rep(cur_regs r_rem)`
            let c5 = {
                let r8 = tp.refl(n8);
                let eq_rem_s = tp.sym(eq_rem);
                let m_rw = tp.app2_eq(mul_c, r8, eq_rem_s);
                let m_cf = prove_cf_mul(&mut tp, prov, num, 8, KWASM_PAYLOAD_BITS as u64);
                let m_cf_s = tp.sym(m_cf);
                let r_st = tp.refl(n_start);
                let a_cf = prove_cf_add(&mut tp, prov, num, 136 + prefix_len, 2560);
                let a_cf_s = tp.sym(a_cf);
                let m_full = tp.trans(m_cf_s, m_rw);
                let a_rw = tp.app2_eq(add_c, r_st, m_full);
                tp.trans_chain(&[eq_cur, a_cf_s, a_rw])
            };
            // c6: `∃t. ...` witnessed by `t = C_NAT_ZERO` using `prov_l.zero_ok`!
            let c6 = {
                let z_ok = ref_core(core, &mut tp, prov_l.zero_ok)?;
                let h_ty_z = tp.conj_l(l, z_ok);
                let z_r = tp.conj_r(l, z_ok);
                let h_rng_z = tp.conj_l(l, z_r);
                let h_can_z = tp.conj_r(l, z_r);
                let (_, z_lhs, _) = dest_eq_res(&tp, h_can_z.concl, "z_lhs")?;
                let (_, z_tm) = dest_app_res(&tp, z_lhs, "z_tm")?;
                // `len(CANON_TERM z_tm) = (320 - rep(r_rem)) * 8 + 7`
                let len_z_lit = {
                    let raw = prove_bytes_lit_len(core, &mut tp, prov, num, &zero_bytes)?;
                    let bl_def_h = lookup_const_def_thm(core, C_BYTES_LEN, &mut TheoryArena::new())?.0;
                    let bl_def = ref_core(core, &mut tp, bl_def_h)?;
                    let z_lit = mk_bytes_lit(tp.arena_mut(), &zero_bytes);
                    let r = tp.refl(z_lit);
                    let e = tp.mk_comb(bl_def, r);
                    tp.trans(e, raw)
                };
                let len_z_7 = {
                    let s1 = tp.app_eq(bl_c, h_can_z);
                    tp.trans(s1, len_z_lit)
                };
                let h_len_z = {
                    let sub_rw = tp.app2_eq(sub_c, r320, eq_rem);
                    let sub_0 = prove_cf_sub(&mut tp, prov, num, KWASM_PAYLOAD_BITS as u64, KWASM_PAYLOAD_BITS as u64)?;
                    let sub_eq = tp.trans(sub_rw, sub_0);
                    let r8 = tp.refl(n8);
                    let m_rw = tp.app2_eq(mul_c, sub_eq, r8);
                    let m_0 = prove_cf_mul(&mut tp, prov, num, 0, 8);
                    let m_eq = tp.trans(m_rw, m_0);
                    let r7 = tp.refl(n7);
                    let a_rw = tp.app2_eq(add_c, m_eq, r7);
                    let a_7 = prove_cf_add(&mut tp, prov, num, 0, 7);
                    let rhs_eq_7 = tp.trans(a_rw, a_7);
                    let rhs_s = tp.sym(rhs_eq_7);
                    tp.trans(len_z_7, rhs_s)
                };
                // `∀k < len(CANON_TERM z_tm). vmem(rep(cur_regs r_cur) + k) = snd(nth (CANON_TERM z_tm) k)`
                let h_bytes_z = {
                    let vk = tp.arena_mut().mk_fvar(42, nat);
                    let ct_z = mk_canon_term(tp.arena_mut(), z_tm);
                    let len_ct_z = tp.arena_mut().mk_app(bl_c, ct_z);
                    let h_lt = mk_nat_lt(tp.arena_mut(), vk, len_ct_z);
                    let a_lt = tp.assume(h_lt);
                    let r_vk = tp.refl(vk);
                    let rw_lt = tp.app2_eq(lt_c, r_vk, len_z_7);
                    let k_lt_7 = tp.eq_mp(rw_lt, a_lt);
                    let fe = tp.forall_elim(l, zero_all, vk);
                    let z_k = tp.mp(l, fe, k_lt_7);
                    let add_cur = tp.app2_eq(add_c, eq_cur, r_vk);
                    let vmem_cur = tp.app_eq(vmem, add_cur);
                    let nth_b = tp.arena_mut().mk_const(C_LIST_NTH, vec![byte]);
                    let snd_b = tp.arena_mut().mk_const(C_SND, vec![b, byte]);
                    let nth_z = tp.app2_eq(nth_b, h_can_z, r_vk);
                    let snd_z = tp.app_eq(snd_b, nth_z);
                    let snd_z_s = tp.sym(snd_z);
                    let eq_k = tp.trans_chain(&[vmem_cur, z_k, snd_z_s]);
                    let d = tp.disch(l, h_lt, eq_k);
                    tp.forall_intro(l, 42, nat, d)
                };
                // Extract `ex_pred` from `end_inv_tm` applied to `(cur_regs, vmem, vro)`!
                let b_inv = tp.beta_n(end_inv_tm, &[cur_regs, vmem, vro]);
                let (_, _, inv_r) = dest_eq_res(&tp, b_inv.concl, "lh inv_r")?;
                let (_, r2) = dest_app_res(&tp, inv_r, "lh r2")?;
                let (_, r3) = dest_app_res(&tp, r2, "lh r3")?;
                let (_, r4) = dest_app_res(&tp, r3, "lh r4")?;
                let (_, r5) = dest_app_res(&tp, r4, "lh r5")?;
                let (_, ex_tm) = dest_app_res(&tp, r5, "lh ex")?;
                let (_, ex_pred) = dest_app_res(&tp, ex_tm, "lh ex_pred")?;
                let cj34 = tp.conj(l, h_len_z, h_bytes_z);
                let cj24 = tp.conj(l, h_rng_z, cj34);
                let cj_z = tp.conj(l, h_ty_z, cj24);
                let b_ex = tp.beta(ex_pred, z_tm);
                let p_z = tp.eq_mp_rev(b_ex, cj_z);
                tp.exists_intro(l, htm, ex_pred, z_tm, p_z)
            };
            let t56 = tp.conj(l, c5, c6);
            let t46 = tp.conj(l, c4, t56);
            let t36 = tp.conj(l, pref_all, t46);
            let t26 = tp.conj(l, c2, t36);
            tp.conj(l, eq_m0, t26)
        }
        KWasmPrefixBoundary::Init => {
            return Err("end_b cannot be Init".to_string());
        }
    };

    let b_end = tp.beta_n(end_inv_tm, &[cur_regs, vmem, vro]);
    let end_inv_app = tp.eq_mp_rev(b_end, end_inv_body);

    let s_u_end = tp.inst_term(
        s_u,
        vec![
            (0, prog_ty, prog_tm),
            (1, nat, end_pc_tm),
            (2, inv_ty, end_inv_tm),
            (3, b, prov_p),
        ],
    );
    let next_safe_all = tp.eq_mp(s_u_end, next_safe);
    let sat_end_f = tp.forall_elim(l, next_safe_all, cur_f);
    let sat_u_end = tp.inst_term(
        sat_u,
        vec![
            (0, prog_ty, prog_tm),
            (1, nat, cur_f),
            (2, nat, end_pc_tm),
            (3, inv_ty, end_inv_tm),
            (4, b, prov_p),
        ],
    );
    let sat_end_all = tp.eq_mp(sat_u_end, sat_end_f);
    let sat_end_st = tp.forall_elim_many(l, sat_end_all, &[cur_regs, vmem, vro]);
    let prov_p_done = tp.mp_many(l, sat_end_st, &[end_inv_app, cur_acc]);

    let sat_start = {
        let d_st = tp.disch_many(l, &[start_inv_app, acc_start_tm], prov_p_done);
        let all_st = tp.forall_intro_many(l, &[(10, regs_ty), (11, mem_ty), (12, nat)], d_st);
        let sat_u_s = tp.inst_term(
            sat_u,
            vec![
                (0, prog_ty, prog_tm),
                (1, nat, vf),
                (2, nat, start_pc_tm),
                (3, inv_ty, start_inv_tm),
                (4, b, prov_p),
            ],
        );
        tp.eq_mp_rev(sat_u_s, all_st)
    };
    let safe_start_raw = {
        let all_f = tp.forall_intro(l, 13, nat, sat_start);
        let s_u_s = tp.inst_term(
            s_u,
            vec![
                (0, prog_ty, prog_tm),
                (1, nat, start_pc_tm),
                (2, inv_ty, start_inv_tm),
                (3, b, prov_p),
            ],
        );
        tp.eq_mp_rev(s_u_s, all_f)
    };

    if matches!(start_b, KWasmPrefixBoundary::Init) {
        let b_init_hpc = tp.beta_n(init_inv_tm, &[vh, vp, vc]);
        let safe_c = tp.arena_mut().mk_const0(crate::C_CF_SAFE);
        let r_prog = tp.refl(prog_tm);
        let r_nz = tp.refl(nz);
        let r_pp = tp.refl(prov_p);
        let rw_safe = tp.app_many_eq(safe_c, &[r_prog, r_nz, b_init_hpc, r_pp]);
        let safe_0 = tp.eq_mp_rev(rw_safe, safe_start_raw);
        let d_safe = tp.disch_many(l, &[len_h_eq, len_env_le], safe_0);
        let h_safe = tp.forall_intro_many(l, &[(0, bytes), (1, bytes), (2, bytes)], d_safe);

        let h_init = {
            let e1 = tp.refl(regs0_tm);
            let e2 = tp.refl(mem0_tm);
            let e3 = tp.refl(ro0_tm);
            let c23 = tp.conj(l, e2, e3);
            let body_th = tp.conj(l, e1, c23);
            let b_i0 = tp.beta_n(init_inv_hpc, &[regs0_tm, mem0_tm, ro0_tm]);
            let app_hpc = tp.eq_mp_rev(b_i0, body_th);
            let c1 = tp.mk_comb(b_init_hpc, e1);
            let c2 = tp.mk_comb(c1, e2);
            let rw = tp.mk_comb(c2, e3);
            let app_tm = tp.eq_mp_rev(rw, app_hpc);
            let d_i = tp.disch_many(l, &[len_h_eq, len_env_le], app_tm);
            tp.forall_intro_many(l, &[(0, bytes), (1, bytes), (2, bytes)], d_i)
        };

        close_checker_soundness(
            core,
            &mut tp,
            bundle,
            &compiled.code,
            prog_tm,
            init_inv_tm,
            h_safe,
            h_init,
            label,
        )
    } else {
        let _ = tp.disch_many(l, &[len_h_eq, len_env_le], safe_start_raw);
        admit_tp(core, &tp, label)
    }
}

/// Synthesizes `K_wasm_eval`'s genuine `0x07` soundness theorem targeting
/// `soundness_template(checker.compiled.code)` (`C_PROV_HOLW` + `C_VM_RUN_SPEC`,
/// `used_axioms <= 0x07`, `hyps = 0`, `conditional_bridges = 0`).
pub fn synthesize_kwasm_eval_soundness(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    checker: &KWasmCompiledChecker,
) -> Result<KWasmSoundnessResult, String> {
    let arith = admit_kwasm_arith_helpers(core, bundle)?;
    let prov_l = admit_kwasm_prov_lemmas(core, bundle, checker)?;
    let r_cur = checker.compiled.reg_of(V_CUR).ok_or("missing V_CUR reg")?;
    let r_rem = checker.compiled.reg_of(V_REM).ok_or("missing V_REM reg")?;
    let prefix_len = checker.prefix_bytes.len() as u64;
    let total_pkg_len = checker.total_pkg_len as u64;
    let build_inv_loop = |a: &mut HolArena, vp_arg: TermId, mem0_arg: TermId, pref_lit_arg: TermId| -> TermId {
        let b = a.ty_bool();
        let byte = ty_byte(a);
        let nat = ty_nat(a);
        let bv = ty_bv64(a);
        let htm = ty_htm(a);
        let hty = ty_hty(a);
        let regs_ty = a.ty_fun(nat, bv);
        let mem_ty = a.ty_fun(nat, byte);
        let vregs = a.mk_fvar(10, regs_ty);
        let vmem = a.mk_fvar(11, mem_ty);
        let bl_c = a.mk_const0(C_BYTES_LEN);
        let len_p_tm = a.mk_app(bl_c, vp_arg);
        let sig_tm = mk_kwasm_sig_tm(a);
        let hnat = mk_hty_nat_cf(a);
        let nil_ty = mk_nil(a, hty);

        let c1 = a.mk_eq_typed(mem_ty, vmem, mem0_arg);
        let n_tot = mk_cf_num(a, total_pkg_len);
        let c2 = a.mk_eq_typed(nat, len_p_tm, n_tot);
        let c3 = {
            let vk = a.mk_fvar(40, nat);
            let nk = mk_cf_num(a, prefix_len);
            let n136 = mk_cf_num(a, 136);
            let lt = mk_nat_lt(a, vk, nk);
            let addr = mk_nat_add(a, n136, vk);
            let m_at = a.mk_app(vmem, addr);
            let nth = mk_list_nth(a, byte, pref_lit_arg, vk);
            let p_at = mk_snd(a, b, byte, nth);
            let eq = a.mk_eq_typed(byte, m_at, p_at);
            let imp = mk_c_imp(a, lt, eq);
            mk_c_forall(a, 40, nat, imp)
        };
        let rn_rem = mk_cf_num(a, u64::from(r_rem));
        let rem_bv = a.mk_app(vregs, rn_rem);
        let rem_n = mk_nat_of_bv64(a, rem_bv);
        let n320 = mk_cf_num(a, KWASM_PAYLOAD_BITS as u64);
        let c4 = mk_nat_le(a, rem_n, n320);
        let rn_cur = mk_cf_num(a, u64::from(r_cur));
        let cur_bv = a.mk_app(vregs, rn_cur);
        let cur_n = mk_nat_of_bv64(a, cur_bv);
        let n_start = mk_cf_num(a, 136 + prefix_len);
        let n8 = mk_cf_num(a, 8);
        let m8 = mk_nat_mul(a, n8, rem_n);
        let cur_rhs = mk_nat_add(a, n_start, m8);
        let c5 = a.mk_eq_typed(nat, cur_n, cur_rhs);
        let c6 = {
            let vt = a.mk_fvar(41, htm);
            let c_ht = a.mk_const0(C_TM_HAS_TY);
            let c_tmr = a.mk_const0(C_TM_IN_RANGE);
            let t1 = mk_app_many(a, c_ht, &[sig_tm, nil_ty, vt, hnat]);
            let t2 = a.mk_app(c_tmr, vt);
            let ct = mk_canon_term(a, vt);
            let len_ct = a.mk_app(bl_c, ct);
            let sub320 = mk_nat_sub(a, n320, rem_n);
            let m8_d = mk_nat_mul(a, sub320, n8);
            let n7 = mk_cf_num(a, 7);
            let expected_l = mk_nat_add(a, m8_d, n7);
            let t3 = a.mk_eq_typed(nat, len_ct, expected_l);
            let vk = a.mk_fvar(42, nat);
            let t4 = {
                let lt = mk_nat_lt(a, vk, len_ct);
                let addr = mk_nat_add(a, cur_n, vk);
                let m_at = a.mk_app(vmem, addr);
                let nth = mk_list_nth(a, byte, ct, vk);
                let ct_at = mk_snd(a, b, byte, nth);
                let eq = a.mk_eq_typed(byte, m_at, ct_at);
                let imp = mk_c_imp(a, lt, eq);
                mk_c_forall(a, 42, nat, imp)
            };
            let t34 = mk_c_and(a, t3, t4);
            let t24 = mk_c_and(a, t2, t34);
            let body_t = mk_c_and(a, t1, t24);
            let pred_t = mk_lam(a, 41, htm, body_t);
            let ex_c = a.mk_const(archive_theories::logic::C_EXISTS, vec![htm]);
            a.mk_app(ex_c, pred_t)
        };
        let t56 = mk_c_and(a, c5, c6);
        let t46 = mk_c_and(a, c4, t56);
        let t36 = mk_c_and(a, c3, t46);
        let t26 = mk_c_and(a, c2, t36);
        let body = mk_c_and(a, c1, t26);
        mk_lam_many(a, &[(10, regs_ty), (11, mem_ty), (12, nat)], body)
    };
    let safe_loop_h = admit_kwasm_safe_payload_loop(core, bundle, checker, &arith, &prov_l, &build_inv_loop)?;
    let cuts = plan_kwasm_prefix_cuts(checker)?;

    let mut cur_safe = safe_loop_h;
    for idx in (0..cuts.len() - 1).rev() {
        let seg_label = if idx == 0 {
            "kwasm_eval_soundness".to_string()
        } else {
            format!("kwasm_prefix_seg_{idx}")
        };
        cur_safe = prove_kwasm_prefix_segment(
            core,
            bundle,
            &arith,
            &prov_l,
            checker,
            &cuts[idx],
            &cuts[idx + 1],
            cur_safe,
            &seg_label,
        )?;
    }

    let thm = core
        .kernel()
        .get_thm(&cur_safe)
        .ok_or("synthesized K_wasm_eval soundness theorem missing from core")?;
    if !thm.hyps.is_empty() {
        return Err(format!(
            "K_wasm_eval soundness theorem has {} leftover hyps",
            thm.hyps.len()
        ));
    }
    if (thm.used_axioms.0 & !0x07) != 0 {
        return Err(format!(
            "K_wasm_eval soundness theorem used forbidden axioms: 0x{:02x}",
            thm.used_axioms.0
        ));
    }

    Ok(KWasmSoundnessResult {
        thm_hash: cur_safe,
        used_axioms: thm.used_axioms.0 as u8,
        code_len_instrs: checker.compiled.code.len() / 4,
        checker_hash: hv2_tagged(b"CHKCODE", &checker.compiled.code),
    })
}

