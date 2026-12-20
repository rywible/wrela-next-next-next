//! PR-38: Universal `DetVm` bytecode bridge theories, all-input byte-bound
//! equivalence proofs, negative controls, and PR-39 baseline benchmarks.
//!
//! Using the approved PR-38 minimal operational bridge in `holw-core`
//! (`ProofOp::WasmBridge`, `AxiomSet::WASM_BYTECODE_BRIDGE`,
//! `CONST_ENCODE_I32_LE`, `CONST_OUTCOME_OK_I32`, and
//! `WasmBridgeAxiomKind::{OkIsOk, OkNeqOof}`) together with `WASM_SMALL_STEP`
//! (`AluIdentity` / `AluStepEval`), `HOL_ETA`, and `archive/theories/src/logic.rs`,
//! this module derives genuine **universal all-input (`∀x: U32`) byte-bound
//! theorems** over real decoded `.wasm` modules and replays them from genesis.

use std::path::Path;
use std::time::{Instant, SystemTime, UNIX_EPOCH};

use holw_core::core::{Core, CoreError};
use holw_core::hol::{
    ConstSig, FoundationalAxiomKind, HolArena, HolError, ProofOp, TermId, TermKind,
    CONST_WASM_IS_OK, CONST_WASM_STEP,
};
use holw_core::holb::decode_holb;
use holw_core::relation::{Relationship, ALLOWED_FOUNDATIONAL_AXIOMS};
use holw_core::sha256::Hash;
use holw_core::wasm::{lift_straight_line_i32, parse_det_wasm, Trap, VmMemoryConfig, VmOutcome};
use holw_core::wasm_axioms::{SymbolicAluOp, WasmAxiomKind, WasmBridgeAxiomKind};
use holw_sdk::{
    mk_c_and, mk_c_imp, mk_encode_i32_le_term, mk_eval_wasm_term, mk_outcome_ok_i32_term,
    mk_wasm_is_ok_term, ProofBuilder, WasmBuilder, C_AND, C_IMP,
};

use crate::logic::{
    admit_logic, admit_or_reuse_def_const, admit_unfold_eq, mk_app_many, mk_c_not,
    mk_lam, register_logic_sigs, LogicHashes, Step, TheoryArena, TheoryProof,
};

// ============================================================================
// Dedicated Constant ID Block (`0x3005_0100..=0x3005_01FF`)
// ============================================================================

/// Conservative specification constant for the 10-instruction `.wasm` verifier:
/// `C_VERIFIER_10_SPEC : U32 -> U32 = λx: U32. WASM_STEP 0x45 x 0`.
pub const C_VERIFIER_10_SPEC: u32 = 0x3005_0101;

/// Exact deterministic DetVm fuel requirement for `wasm_verifier_10_ops()`
/// (10 body instructions + trailing function `end`).
pub const FUEL_VERIFIER_10_MIN: u64 = 11;

/// Exact deterministic DetVm fuel requirement for `wasm_verifier_opt_2_ops()`
/// (2 body instructions + trailing function `end`).
pub const FUEL_VERIFIER_OPT_2_MIN: u64 = 3;

// ============================================================================
// Real Decoded `.wasm` Modules (Positive & Negative Controls)
// ============================================================================

/// Real 10-instruction straight-line `.wasm` verifier (`(i32) -> (i32)`):
///
/// ```wat
/// (func (export "check") (param i32) (result i32) (local i32)
///   local.get 0      ;; 1: [x]
///   i32.const 3      ;; 2: [x, 3]
///   i32.const 2      ;; 3: [x, 3, 2]
///   i32.sub          ;; 4: [x, 3 - 2]
///   i32.mul          ;; 5: [x * (3 - 2)]
///   local.tee 1      ;; 6: local1 = t; [t]
///   local.get 1      ;; 7: [t, t]
///   i32.and          ;; 8: [t & t]
///   i32.const 0      ;; 9: [t & t, 0]
///   i32.eq)          ;; 10: [(t & t) == 0]
/// ;; + trailing `end` => exact DetVm fuel = 11
/// ```
///
/// Exercises `local.get`, `local.tee`, extra `i32` local #1, `i32.const`,
/// constant folding (`AluStepEval`: `3 - 2 = 1`), and algebraic identities
/// (`I32Mul`, `I32And`, `I32Eqz`).
pub fn wasm_verifier_10_ops() -> Vec<u8> {
    let mut b = WasmBuilder::new();
    b.local_i32s(1)
        .local_get(0)
        .i32_const(3)
        .i32_const(2)
        .i32_sub()
        .i32_mul()
        .local_tee(1)
        .local_get(1)
        .i32_and()
        .i32_const(0)
        .i32_eq();
    b.finish_narrow_verified()
        .expect("wasm_verifier_10_ops is valid narrow DetWasm")
}

/// Optimized 2-instruction straight-line `.wasm` verifier (`(i32) -> (i32)`):
/// `local.get 0; i32.eqz` (+ trailing `end` => exact DetVm fuel = 3).
pub fn wasm_verifier_opt_2_ops() -> Vec<u8> {
    let mut b = WasmBuilder::new();
    b.local_get(0).i32_eqz();
    b.finish_narrow_verified()
        .expect("wasm_verifier_opt_2_ops is valid narrow DetWasm")
}

/// Mutates a single constant byte (`i32.const 3` -> `i32.const 4`) in
/// `wasm_verifier_10_ops()`, changing `(x * (3 - 2)) == 0` into `(x * (4 - 2)) == 0`.
pub fn wasm_verifier_10_ops_mutated_const() -> Vec<u8> {
    let mut bytes = wasm_verifier_10_ops();
    let idx = bytes
        .windows(2)
        .position(|w| w == [0x41, 0x03])
        .expect("locate i32.const 3");
    bytes[idx + 1] = 0x04;
    parse_det_wasm(&bytes).expect("mutated const wasm still parses");
    bytes
}

/// Mutates a single opcode byte (`i32.eq` `0x46` -> `i32.ne` `0x47`) in
/// `wasm_verifier_10_ops()`, inverting the verifier predicate on every input.
pub fn wasm_verifier_10_ops_mutated_op() -> Vec<u8> {
    let mut bytes = wasm_verifier_10_ops();
    let idx = bytes
        .iter()
        .rposition(|&b| b == 0x46)
        .expect("locate i32.eq opcode");
    bytes[idx] = 0x47;
    parse_det_wasm(&bytes).expect("mutated op wasm still parses");
    bytes
}

/// Distinct straight-line module A (`x + 1`, exact fuel = 4) for shared-OOF negative control.
pub fn wasm_inc1() -> Vec<u8> {
    let mut b = WasmBuilder::new();
    b.local_get(0).i32_const(1).i32_add();
    b.finish_narrow_verified().expect("wasm_inc1 is valid")
}

/// Distinct straight-line module B (`x - 99`, exact fuel = 4) for shared-OOF negative control.
pub fn wasm_sub99() -> Vec<u8> {
    let mut b = WasmBuilder::new();
    b.local_get(0).i32_const(99).i32_sub();
    b.finish_narrow_verified().expect("wasm_sub99 is valid")
}

/// Trapping module using `i32.div_s` (must be rejected by `WasmBridge`).
pub fn wasm_unsupported_div_s() -> Vec<u8> {
    let mut b = WasmBuilder::new();
    b.local_get(0).i32_const(2).i32_div_s();
    b.finish_narrow_verified().expect("div_s wasm parses")
}

/// Trapping module using `unreachable` (must be rejected by `WasmBridge`).
pub fn wasm_unsupported_unreachable() -> Vec<u8> {
    let mut b = WasmBuilder::new();
    b.unreachable();
    b.finish_narrow_verified().expect("unreachable wasm parses")
}

/// Looping module using `loop` (must be rejected by `WasmBridge`).
pub fn wasm_unsupported_loop() -> Vec<u8> {
    let mut b = WasmBuilder::new();
    b.loop_void().br(0).end().i32_const(0);
    b.finish_narrow_verified().expect("loop wasm parses")
}

/// Linear-memory module performing `i32.store` (must be rejected by `WasmBridge`).
pub fn wasm_unsupported_memory_write() -> Vec<u8> {
    // Minimal valid Wasm module with (memory 1) and (func (export "check") (param i32) (result i32)
    //   (i32.store (i32.const 0) (local.get 0)) (local.get 0))
    let mut out = b"\0asm\x01\0\0\0".to_vec();
    let push_sec = |buf: &mut Vec<u8>, id: u8, payload: &[u8]| {
        buf.push(id);
        buf.push(payload.len() as u8);
        buf.extend_from_slice(payload);
    };
    push_sec(&mut out, 1, &[1, 0x60, 1, 0x7f, 1, 0x7f]);
    push_sec(&mut out, 3, &[1, 0]);
    push_sec(&mut out, 5, &[1, 0x00, 1]);
    push_sec(&mut out, 7, &[1, 5, b'c', b'h', b'e', b'c', b'k', 0, 0]);
    let body = [0u8, 0x41, 0x00, 0x20, 0x00, 0x36, 0x02, 0x00, 0x20, 0x00, 0x0b];
    let mut code = vec![1, body.len() as u8];
    code.extend_from_slice(&body);
    push_sec(&mut out, 10, &code);
    parse_det_wasm(&out).expect("memory-write wasm parses");
    out
}

// ============================================================================
// Suite Hashes & Benchmark Telemetry
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BridgeArtifactMetrics {
    pub name: &'static str,
    pub thm_hash: Hash,
    pub proof_hash: Hash,
    pub proof_op_count: usize,
    pub holb_bytes: usize,
    pub used_axioms: u32,
    pub gen_ns: u64,
}

#[derive(Debug, Clone)]
pub struct BytecodeBridgeHashes {
    pub logic: LogicHashes,

    // Registered Wasm module hashes
    pub verifier_10_hash: Hash,
    pub verifier_opt2_hash: Hash,

    // Conservative spec definition & prelude bridge helpers
    pub verifier_10_spec_def: Hash,
    pub verifier_10_spec_unfold: Hash,
    pub ok_neq_oof_c: Hash,
    pub fuel_monotonicity_c: Hash,

    // Raw 1-op WasmBridge theorems (admitted as ResourceBound)
    pub verifier_10_raw_bridge: Hash,
    pub verifier_opt2_raw_bridge: Hash,

    // Universal specification theorem for the 10-instruction .wasm verifier
    pub verifier_10_universal_spec: Hash,

    // Extensional (HOL_ETA) denotation theorem
    pub verifier_10_eta_denotation: Hash,

    // Universal all-input byte-bound equivalence theorems (admitted as Equivalent)
    pub verifier_10_vs_opt2_universal_equiv: Hash,
    pub verifier_10_vs_opt2_shared_fuel_equiv: Hash,

    // Universal fuel-monotonicity lifting using OkNeqOof + FuelMonotonicity
    pub verifier_10_fuel_monotonicity_universal: Hash,

    // Measured per-artifact metrics
    pub metrics: Vec<BridgeArtifactMetrics>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BridgePerfRow {
    pub label: &'static str,
    pub runs: usize,
    pub ledger_entries: usize,
    pub target_proof_ops: usize,
    pub target_holb_bytes: usize,
    pub total_proof_ops: usize,
    pub total_holb_bytes: usize,
    pub gen_ns_median: u64,
    pub gen_ns_min: u64,
    pub gen_ns_max: u64,
    pub replay_ns_median: u64,
    pub replay_ns_min: u64,
    pub replay_ns_max: u64,
}

// ============================================================================
// Term & Signature Helpers
// ============================================================================

pub fn register_bytecode_bridge_sigs(arena: &mut TheoryArena) {
    register_logic_sigs(arena);
    let u = arena.ty_u32();
    let u_u = arena.ty_fun(u, u);
    arena
        .consts
        .entry(C_VERIFIER_10_SPEC)
        .or_insert(ConstSig { ty_arity: 0, ty: u_u });
}

fn mk_wasm_step_term(a: &mut HolArena, op: SymbolicAluOp, lhs: TermId, rhs: TermId) -> TermId {
    let c = a.mk_const0(CONST_WASM_STEP);
    let op_lit = a.intern_term(TermKind::U32Lit(u32::from(op.opcode_byte())));
    mk_app_many(a, c, &[op_lit, lhs, rhs])
}

fn mk_oof_lit(a: &mut HolArena) -> TermId {
    a.intern_term(TermKind::OutcomeLit(VmOutcome::Trap(Trap::OutOfFuel)))
}

fn mk_verifier_10_spec_rhs(a: &mut HolArena) -> TermId {
    let u = a.ty_u32();
    let x = a.mk_fvar(0, u);
    let zero = a.intern_term(TermKind::U32Lit(0));
    let body = mk_wasm_step_term(a, SymbolicAluOp::I32Eqz, x, zero);
    mk_lam(a, 0, u, body)
}

/// Symbolic denotation `D1(x)` lifted by `ProofOp::WasmBridge` for `wasm_verifier_10_ops()`.
pub fn mk_verifier_10_lifted_term(a: &mut HolArena, x: TermId) -> TermId {
    let c3 = a.intern_term(TermKind::U32Lit(3));
    let c2 = a.intern_term(TermKind::U32Lit(2));
    let c0 = a.intern_term(TermKind::U32Lit(0));
    let sub32 = mk_wasm_step_term(a, SymbolicAluOp::I32Sub, c3, c2);
    let t = mk_wasm_step_term(a, SymbolicAluOp::I32Mul, x, sub32);
    let and_tt = mk_wasm_step_term(a, SymbolicAluOp::I32And, t, t);
    mk_wasm_step_term(a, SymbolicAluOp::I32Eq, and_tt, c0)
}

/// Symbolic denotation `D2(x)` lifted by `ProofOp::WasmBridge` for `wasm_verifier_opt_2_ops()`.
pub fn mk_verifier_opt2_lifted_term(a: &mut HolArena, x: TermId) -> TermId {
    let c0 = a.intern_term(TermKind::U32Lit(0));
    mk_wasm_step_term(a, SymbolicAluOp::I32Eqz, x, c0)
}

fn mk_bridge_concl(
    a: &mut HolArena,
    module_hash: Hash,
    fuel: u64,
    build_denote: impl FnOnce(&mut HolArena, TermId) -> TermId,
) -> (TermId, TermId, TermId) {
    let u = a.ty_u32();
    let o = a.ty_outcome();
    let fn_ty = a.ty_fun(u, o);
    let x = a.mk_fvar(0, u);
    let h_lit = a.intern_term(TermKind::HashLit(module_hash));
    let f_lit = a.intern_term(TermKind::U64Lit(fuel));
    let enc_x = mk_encode_i32_le_term(a, x);
    let eval_x = mk_eval_wasm_term(a, h_lit, enc_x, f_lit);
    let lhs = mk_lam(a, 0, u, eval_x);
    let dx = build_denote(a, x);
    let ok_dx = mk_outcome_ok_i32_term(a, dx);
    let rhs = mk_lam(a, 0, u, ok_dx);
    let concl = a.mk_eq_typed(fn_ty, lhs, rhs);
    (lhs, rhs, concl)
}

/// Emits `ProofOp::WasmBridge` inside `TheoryProof` and beta-specializes it to
/// `⊢ EVAL_WASM(module_hash, ENCODE_I32_LE(x), fuel) = OUTCOME_OK_I32(D(x))`.
fn emit_bridge_pointwise(
    tp: &mut TheoryProof<'_>,
    module_hash: Hash,
    fuel: u64,
    x: TermId,
    build_denote: impl FnOnce(&mut HolArena, TermId) -> TermId,
) -> Step {
    let (lhs_lam, rhs_lam, bridge_concl) =
        mk_bridge_concl(tp.arena_mut(), module_hash, fuel, build_denote);
    let bridge = tp.raw_emit(ProofOp::WasmBridge { module_hash, fuel }, bridge_concl);
    let rx = tp.refl(x);
    let app_eq = tp.mk_comb(bridge, rx);
    let bl = tp.beta(lhs_lam, x);
    let br = tp.beta(rhs_lam, x);
    let bl_sym = tp.sym(bl);
    tp.trans_chain(&[bl_sym, app_eq, br])
}

/// Derives `⊢ D1(x) = WASM_STEP 0x45 x 0` from `WASM_SMALL_STEP` (`AluStepEval` + `AluIdentity`).
fn derive_verifier_10_eq_eqz(tp: &mut TheoryProof<'_>, x: TermId) -> Step {
    let u = tp.arena().ty_u32();
    let c3 = tp.arena_mut().intern_term(TermKind::U32Lit(3));
    let c2 = tp.arena_mut().intern_term(TermKind::U32Lit(2));
    let c1 = tp.arena_mut().intern_term(TermKind::U32Lit(1));
    let c0 = tp.arena_mut().intern_term(TermKind::U32Lit(0));

    // 1. 3 - 2 = 1 via AluStepEval
    let sub32 = mk_wasm_step_term(tp.arena_mut(), SymbolicAluOp::I32Sub, c3, c2);
    let sub32_eq_1_concl = tp.arena_mut().mk_eq_typed(u, sub32, c1);
    let sub32_eq_1 = tp.foundational_axiom(
        FoundationalAxiomKind::Wasm(WasmAxiomKind::AluStepEval {
            op: SymbolicAluOp::I32Sub,
            a: 3,
            b: 2,
        }),
        sub32_eq_1_concl,
    );

    // 2. x * (3 - 2) = x * 1 = x via MkComb + AluIdentity(I32Mul)
    let mul_head = {
        let sc = tp.arena_mut().mk_const0(CONST_WASM_STEP);
        let op = tp
            .arena_mut()
            .intern_term(TermKind::U32Lit(u32::from(SymbolicAluOp::I32Mul.opcode_byte())));
        let m1 = tp.arena_mut().mk_app(sc, op);
        tp.arena_mut().mk_app(m1, x)
    };
    let t_eq_mul1 = tp.app_eq(mul_head, sub32_eq_1);

    let v0 = tp.arena_mut().mk_fvar(0, u);
    let mul_id_concl = {
        let lhs = mk_wasm_step_term(tp.arena_mut(), SymbolicAluOp::I32Mul, v0, c1);
        tp.arena_mut().mk_eq_typed(u, lhs, v0)
    };
    let mul_id_ax = tp.foundational_axiom(
        FoundationalAxiomKind::Wasm(WasmAxiomKind::AluIdentity(SymbolicAluOp::I32Mul)),
        mul_id_concl,
    );
    let mul_id = if x == v0 {
        mul_id_ax
    } else {
        tp.inst_term(mul_id_ax, vec![(0, u, x)])
    };
    let t_eq_x = tp.trans(t_eq_mul1, mul_id);

    // 3. t & t = t via AluIdentity(I32And), then t & t = x
    let t_tm = mk_wasm_step_term(tp.arena_mut(), SymbolicAluOp::I32Mul, x, sub32);
    let and_id_concl = {
        let lhs = mk_wasm_step_term(tp.arena_mut(), SymbolicAluOp::I32And, v0, v0);
        tp.arena_mut().mk_eq_typed(u, lhs, v0)
    };
    let and_id_ax = tp.foundational_axiom(
        FoundationalAxiomKind::Wasm(WasmAxiomKind::AluIdentity(SymbolicAluOp::I32And)),
        and_id_concl,
    );
    let and_tt_eq_t = tp.inst_term(and_id_ax, vec![(0, u, t_tm)]);
    let and_tt_eq_x = tp.trans(and_tt_eq_t, t_eq_x);

    // 4. ((t & t) == 0) = (x == 0)
    let eq_head = {
        let sc = tp.arena_mut().mk_const0(CONST_WASM_STEP);
        let op = tp
            .arena_mut()
            .intern_term(TermKind::U32Lit(u32::from(SymbolicAluOp::I32Eq.opcode_byte())));
        tp.arena_mut().mk_app(sc, op)
    };
    let eq_arg = tp.app_eq(eq_head, and_tt_eq_x);
    let r0 = tp.refl(c0);
    let d1_eq_eq0 = tp.mk_comb(eq_arg, r0);

    // 5. (x == 0) = eqz(x) via sym(AluIdentity(I32Eqz))
    let eqz_id_concl = {
        let lhs = mk_wasm_step_term(tp.arena_mut(), SymbolicAluOp::I32Eqz, v0, c0);
        let rhs = mk_wasm_step_term(tp.arena_mut(), SymbolicAluOp::I32Eq, v0, c0);
        tp.arena_mut().mk_eq_typed(u, lhs, rhs)
    };
    let eqz_id_ax = tp.foundational_axiom(
        FoundationalAxiomKind::Wasm(WasmAxiomKind::AluIdentity(SymbolicAluOp::I32Eqz)),
        eqz_id_concl,
    );
    let eqz_id = if x == v0 {
        eqz_id_ax
    } else {
        tp.inst_term(eqz_id_ax, vec![(0, u, x)])
    };
    let eq0_eq_eqz = tp.sym(eqz_id);
    tp.trans(d1_eq_eq0, eq0_eq_eqz)
}

/// Derives `⊢ WASM_IS_OK (EVAL_WASM ...)` from `⊢ EVAL_WASM ... = OUTCOME_OK_I32(y)`
/// using `WasmBridgeAxiomKind::OkIsOk`.
fn derive_is_ok_from_bridge_eq(tp: &mut TheoryProof<'_>, eval_eq_ok_y: Step, y_tm: TermId) -> Step {
    let u = tp.arena().ty_u32();
    let v0 = tp.arena_mut().mk_fvar(0, u);
    let ok_v0 = mk_outcome_ok_i32_term(tp.arena_mut(), v0);
    let ok_schema = mk_wasm_is_ok_term(tp.arena_mut(), ok_v0);
    let ok_ax = tp.foundational_axiom(
        FoundationalAxiomKind::WasmBridge(WasmBridgeAxiomKind::OkIsOk),
        ok_schema,
    );
    let ok_y = tp.inst_term(ok_ax, vec![(0, u, y_tm)]);
    let rev = tp.sym(eval_eq_ok_y);
    let is_ok_c = tp.arena_mut().mk_const0(CONST_WASM_IS_OK);
    let is_ok_eq = tp.app_eq(is_ok_c, rev);
    tp.eq_mp(is_ok_eq, ok_y)
}

fn admit_ok_neq_oof_c(core: &mut Core, l: &LogicHashes) -> Result<Hash, CoreError> {
    let mut a = TheoryArena::new();
    register_bytecode_bridge_sigs(&mut a);
    let b = a.ty_bool();
    let u = a.ty_u32();
    let o = a.ty_outcome();
    let y = a.mk_fvar(0, u);
    let ok_y = mk_outcome_ok_i32_term(&mut a, y);
    let oof = mk_oof_lit(&mut a);
    let eq_oof = a.mk_eq_typed(o, ok_y, oof);
    let prim_concl = a.mk_not(eq_oof);
    let pne_schema = {
        let vp = a.mk_fvar(0, b);
        let lhs = a.mk_not(vp);
        let rhs = mk_c_not(&mut a, vp);
        a.mk_eq_typed(b, lhs, rhs)
    };

    let mut tp = TheoryProof::new(&mut a);
    let ax = tp.foundational_axiom(
        FoundationalAxiomKind::WasmBridge(WasmBridgeAxiomKind::OkNeqOof),
        prim_concl,
    );
    let pne = tp.ref_thm_concl(l.prim_not_eq, pne_schema);
    let pne_inst = tp.inst_term(pne, vec![(0, b, eq_oof)]);
    let _ = tp.eq_mp(pne_inst, ax);
    let holb = tp.encode_holb()?;
    Ok(core.admit(&holb, Relationship::Theorem)?.thm_hash)
}

fn admit_fuel_monotonicity_c(core: &mut Core, l: &LogicHashes) -> Result<Hash, CoreError> {
    let mut a = TheoryArena::new();
    register_bytecode_bridge_sigs(&mut a);
    let b = a.ty_bool();
    let th = a.ty_hash();
    let tb = a.ty_bytes();
    let tu64 = a.ty_u64();
    let to = a.ty_outcome();
    let h = a.mk_fvar(0, th);
    let inp = a.mk_fvar(1, tb);
    let f1 = a.mk_fvar(2, tu64);
    let f2 = a.mk_fvar(3, tu64);
    let e1 = mk_eval_wasm_term(&mut a, h, inp, f1);
    let e2 = mk_eval_wasm_term(&mut a, h, inp, f2);
    let oof = mk_oof_lit(&mut a);
    let eq1 = a.mk_eq_typed(to, e1, oof);
    let eq2 = a.mk_eq_typed(to, e2, oof);
    let p_ne1 = a.mk_not(eq1);
    let p_ne2 = a.mk_not(eq2);
    let p_hyp = a.mk_and(p_ne1, p_ne2);
    let eq12 = a.mk_eq_typed(to, e1, e2);
    let prim_concl = a.mk_imp(p_hyp, eq12);

    let pie_schema = {
        let vp = a.mk_fvar(0, b);
        let vq = a.mk_fvar(1, b);
        let lhs = a.mk_imp(vp, vq);
        let rhs = mk_c_imp(&mut a, vp, vq);
        a.mk_eq_typed(b, lhs, rhs)
    };
    let pae_schema = {
        let vp = a.mk_fvar(0, b);
        let vq = a.mk_fvar(1, b);
        let lhs = a.mk_and(vp, vq);
        let rhs = mk_c_and(&mut a, vp, vq);
        a.mk_eq_typed(b, lhs, rhs)
    };
    let pne_schema = {
        let vp = a.mk_fvar(0, b);
        let lhs = a.mk_not(vp);
        let rhs = mk_c_not(&mut a, vp);
        a.mk_eq_typed(b, lhs, rhs)
    };

    let mut tp = TheoryProof::new(&mut a);
    let ax = tp.foundational_axiom(
        FoundationalAxiomKind::Wasm(WasmAxiomKind::FuelMonotonicity),
        prim_concl,
    );
    let pie = tp.ref_thm_concl(l.prim_imp_eq, pie_schema);
    let pae = tp.ref_thm_concl(l.prim_and_eq, pae_schema);
    let pne = tp.ref_thm_concl(l.prim_not_eq, pne_schema);

    let imp_step = tp.inst_term(pie, vec![(0, b, p_hyp), (1, b, eq12)]);
    let and_step = tp.inst_term(pae, vec![(0, b, p_ne1), (1, b, p_ne2)]);
    let ne1_step = tp.inst_term(pne, vec![(0, b, eq1)]);
    let ne2_step = tp.inst_term(pne, vec![(0, b, eq2)]);
    let c_and = tp.arena_mut().mk_const0(C_AND);
    let and_args_eq = tp.app2_eq(c_and, ne1_step, ne2_step);
    let hyp_eq = tp.trans(and_step, and_args_eq);

    let c_imp = tp.arena_mut().mk_const0(C_IMP);
    let r_eq12 = tp.refl(eq12);
    let imp_args_eq = tp.app2_eq(c_imp, hyp_eq, r_eq12);
    let total_eq = tp.trans(imp_step, imp_args_eq);
    let _ = tp.eq_mp(total_eq, ax);

    let holb = tp.encode_holb()?;
    Ok(core.admit(&holb, Relationship::Theorem)?.thm_hash)
}

// ============================================================================
// Proof Builders for Universal Bytecode Bridge Theorems
// ============================================================================

/// Builds the minimal 1-op `.holb` proof invoking `ProofOp::WasmBridge { module_hash, fuel }`.
pub fn build_raw_wasm_bridge_holb(module_hash: Hash, fuel: u64) -> Result<(Vec<u8>, usize), HolError> {
    let mut arena = HolArena::new();
    let mut pb = ProofBuilder::new(&mut arena);
    let _ = pb.wasm_bridge(module_hash, fuel);
    let ops = pb.ops().len();
    Ok((pb.encode_holb()?, ops))
}

/// Builds the `.holb` proof of the **universal all-input specification theorem**
/// for the real 10-instruction `.wasm` verifier:
///
/// `⊢ ∀x: U32. EVAL_WASM(verifier_10_hash, ENCODE_I32_LE(x), fuel) = OUTCOME_OK_I32(C_VERIFIER_10_SPEC x) ∧ WASM_IS_OK(EVAL_WASM(verifier_10_hash, ENCODE_I32_LE(x), fuel))`.
pub fn build_verifier_10_universal_spec_holb(
    l: &LogicHashes,
    spec_unfold: Hash,
    verifier_10_hash: Hash,
    fuel: u64,
) -> Result<(Vec<u8>, usize), HolError> {
    let mut a = TheoryArena::new();
    register_bytecode_bridge_sigs(&mut a);
    let u = a.ty_u32();
    let x = a.mk_fvar(0, u);
    let ok_c = a.mk_const0(holw_core::hol::CONST_OUTCOME_OK_I32);
    let spec_c = a.mk_const0(C_VERIFIER_10_SPEC);
    let spec_x = a.mk_app(spec_c, x);
    let eqz_x = mk_verifier_opt2_lifted_term(&mut a, x);
    let spec_unfold_schema = a.mk_eq_typed(u, spec_x, eqz_x);

    let mut tp = TheoryProof::new(&mut a);
    let eval_eq_d1 = emit_bridge_pointwise(
        &mut tp,
        verifier_10_hash,
        fuel,
        x,
        mk_verifier_10_lifted_term,
    );
    let d1_eq_eqz = derive_verifier_10_eq_eqz(&mut tp, x);
    let spec_unf = tp.ref_thm_concl(spec_unfold, spec_unfold_schema);
    let eqz_eq_spec = tp.sym(spec_unf);
    let d1_eq_spec = tp.trans(d1_eq_eqz, eqz_eq_spec);
    let ok_d1_eq_spec = tp.app_eq(ok_c, d1_eq_spec);
    let eval_eq_spec = tp.trans(eval_eq_d1, ok_d1_eq_spec);

    let is_ok_eval = derive_is_ok_from_bridge_eq(&mut tp, eval_eq_spec, spec_x);
    let body = tp.conj(l, eval_eq_spec, is_ok_eval);
    let _ = tp.forall_intro(l, 0, u, body);

    let ops = tp.ops().len();
    Ok((tp.encode_holb()?, ops))
}

/// Builds the `.holb` proof equating the lifted 10-instruction denotation
/// `(λx: U32. D1(x))` directly to `C_VERIFIER_10_SPEC` using `HOL_ETA` and
/// `WASM_SMALL_STEP`.
pub fn build_verifier_10_eta_denotation_holb(
    spec_def: Hash,
) -> Result<(Vec<u8>, usize), HolError> {
    let mut a = TheoryArena::new();
    register_bytecode_bridge_sigs(&mut a);
    let u = a.ty_u32();
    let u_u = a.ty_fun(u, u);
    let x = a.mk_fvar(0, u);
    let spec_c = a.mk_const0(C_VERIFIER_10_SPEC);
    let spec_rhs = mk_verifier_10_spec_rhs(&mut a);
    let spec_def_concl = a.mk_eq_typed(u_u, spec_c, spec_rhs);

    let tv0 = a.ty_var(0);
    let tv1 = a.ty_var(1);
    let t01 = a.ty_fun(tv0, tv1);
    let eta_schema = {
        let vf = a.mk_fvar(0, t01);
        let bv0 = a.mk_bvar(0, tv0);
        let f_bv0 = a.mk_app(vf, bv0);
        let lhs = a.mk_abs(tv0, f_bv0);
        a.mk_eq_typed(t01, lhs, vf)
    };

    let mut tp = TheoryProof::new(&mut a);
    let d1_eq_eqz = derive_verifier_10_eq_eqz(&mut tp, x);
    let lam_d1_eq_lam_eqz = tp.abs(0, u, d1_eq_eqz);
    let def_step = tp.ref_thm_concl(spec_def, spec_def_concl);
    let lam_eqz_eq_spec = tp.sym(def_step);
    let lam_d1_eq_spec = tp.trans(lam_d1_eq_lam_eqz, lam_eqz_eq_spec);

    // Apply HOL_ETA on C_VERIFIER_10_SPEC: (λx. SPEC x) = SPEC, showing
    // extensional equivalence (λx. D1(x)) = (λx. SPEC x) = SPEC.
    let eta_ax = tp.foundational_axiom(FoundationalAxiomKind::HolEta, eta_schema);
    let eta_ty = tp.inst_type(eta_ax, vec![(0, u), (1, u)]);
    let eta_spec = tp.inst_term(eta_ty, vec![(0, u_u, spec_c)]);
    let spec_eq_eta = tp.sym(eta_spec);
    let d1_eq_eta = tp.trans(lam_d1_eq_spec, spec_eq_eta);
    let _ = tp.trans(d1_eq_eta, eta_spec);

    let ops = tp.ops().len();
    Ok((tp.encode_holb()?, ops))
}

/// Builds the `.holb` proof of the **universal all-input byte-bound equivalence theorem**
/// between the 10-instruction `.wasm` verifier (`m1`, fuel `f1`) and the optimized
/// 2-instruction `.wasm` verifier (`m2`, fuel `f2`):
///
/// `⊢ ∀x: U32. EVAL_WASM(m1, ENCODE_I32_LE(x), f1) = EVAL_WASM(m2, ENCODE_I32_LE(x), f2) ∧ WASM_IS_OK(EVAL_WASM(m1, ENCODE_I32_LE(x), f1))`.
pub fn build_verifier_10_vs_opt2_universal_equiv_holb(
    l: &LogicHashes,
    verifier_10_hash: Hash,
    f1: u64,
    verifier_opt2_hash: Hash,
    f2: u64,
) -> Result<(Vec<u8>, usize), HolError> {
    let mut a = TheoryArena::new();
    register_bytecode_bridge_sigs(&mut a);
    let u = a.ty_u32();
    let x = a.mk_fvar(0, u);
    let ok_c = a.mk_const0(holw_core::hol::CONST_OUTCOME_OK_I32);
    let d2_x = mk_verifier_opt2_lifted_term(&mut a, x);

    let mut tp = TheoryProof::new(&mut a);
    let e1_eq_d1 = emit_bridge_pointwise(
        &mut tp,
        verifier_10_hash,
        f1,
        x,
        mk_verifier_10_lifted_term,
    );
    let e2_eq_d2 = emit_bridge_pointwise(
        &mut tp,
        verifier_opt2_hash,
        f2,
        x,
        mk_verifier_opt2_lifted_term,
    );
    let d1_eq_d2 = derive_verifier_10_eq_eqz(&mut tp, x);
    let ok_d1_eq_d2 = tp.app_eq(ok_c, d1_eq_d2);
    let e1_eq_ok_d2 = tp.trans(e1_eq_d1, ok_d1_eq_d2);
    let ok_d2_eq_e2 = tp.sym(e2_eq_d2);
    let e1_eq_e2 = tp.trans(e1_eq_ok_d2, ok_d2_eq_e2);

    let is_ok_e1 = derive_is_ok_from_bridge_eq(&mut tp, e1_eq_ok_d2, d2_x);
    let body = tp.conj(l, e1_eq_e2, is_ok_e1);
    let _ = tp.forall_intro(l, 0, u, body);

    let ops = tp.ops().len();
    Ok((tp.encode_holb()?, ops))
}

/// Builds the `.holb` proof lifting the 10-instruction `.wasm` verifier
/// universally across **all** non-OOF fuel budgets `f: U64` using
/// `WasmBridge` + `WasmBridgeAxiomKind::OkNeqOof` + `WasmAxiomKind::FuelMonotonicity`:
///
/// `⊢ ∀x: U32. ∀f: U64. ¬(EVAL_WASM(m1, ENCODE_I32_LE(x), f) = OOF) ⇒ EVAL_WASM(m1, ENCODE_I32_LE(x), f) = OUTCOME_OK_I32(C_VERIFIER_10_SPEC x)`.
pub fn build_verifier_10_fuel_monotonicity_universal_holb(
    l: &LogicHashes,
    spec_unfold: Hash,
    ok_neq_oof_c: Hash,
    fuel_monotonicity_c: Hash,
    verifier_10_hash: Hash,
    base_fuel: u64,
) -> Result<(Vec<u8>, usize), HolError> {
    let mut a = TheoryArena::new();
    register_bytecode_bridge_sigs(&mut a);
    let u = a.ty_u32();
    let th = a.ty_hash();
    let tb = a.ty_bytes();
    let tu64 = a.ty_u64();
    let to = a.ty_outcome();

    let x = a.mk_fvar(0, u);
    let f_var = a.mk_fvar(10, tu64);
    let h_lit = a.intern_term(TermKind::HashLit(verifier_10_hash));
    let f_base = a.intern_term(TermKind::U64Lit(base_fuel));
    let enc_x = mk_encode_i32_le_term(&mut a, x);
    let eval_f = mk_eval_wasm_term(&mut a, h_lit, enc_x, f_var);
    let oof = mk_oof_lit(&mut a);
    let hyp_not_oof_f = {
        let eq_oof = a.mk_eq_typed(to, eval_f, oof);
        mk_c_not(&mut a, eq_oof)
    };

    let spec_c = a.mk_const0(C_VERIFIER_10_SPEC);
    let spec_x = a.mk_app(spec_c, x);
    let eqz_x = mk_verifier_opt2_lifted_term(&mut a, x);
    let spec_unfold_schema = a.mk_eq_typed(u, spec_x, eqz_x);
    let ok_c = a.mk_const0(holw_core::hol::CONST_OUTCOME_OK_I32);

    let ok_neq_schema = {
        let vy = a.mk_fvar(0, u);
        let ok_y = mk_outcome_ok_i32_term(&mut a, vy);
        let eq = a.mk_eq_typed(to, ok_y, oof);
        mk_c_not(&mut a, eq)
    };
    let fm_schema = {
        let vh = a.mk_fvar(0, th);
        let vi = a.mk_fvar(1, tb);
        let vf1 = a.mk_fvar(2, tu64);
        let vf2 = a.mk_fvar(3, tu64);
        let e1 = mk_eval_wasm_term(&mut a, vh, vi, vf1);
        let e2 = mk_eval_wasm_term(&mut a, vh, vi, vf2);
        let eq1 = a.mk_eq_typed(to, e1, oof);
        let eq2 = a.mk_eq_typed(to, e2, oof);
        let ne1 = mk_c_not(&mut a, eq1);
        let ne2 = mk_c_not(&mut a, eq2);
        let hyp = mk_c_and(&mut a, ne1, ne2);
        let eq12 = a.mk_eq_typed(to, e1, e2);
        mk_c_imp(&mut a, hyp, eq12)
    };
    let not_oof_ctx = {
        let vo = a.mk_fvar(20, to);
        let eq_o = a.mk_eq_typed(to, vo, oof);
        let not_o = mk_c_not(&mut a, eq_o);
        mk_lam(&mut a, 20, to, not_o)
    };

    let mut tp = TheoryProof::new(&mut a);
    let eval_base_eq_d1 = emit_bridge_pointwise(
        &mut tp,
        verifier_10_hash,
        base_fuel,
        x,
        mk_verifier_10_lifted_term,
    );
    let d1_eq_eqz = derive_verifier_10_eq_eqz(&mut tp, x);
    let spec_unf = tp.ref_thm_concl(spec_unfold, spec_unfold_schema);
    let eqz_eq_spec = tp.sym(spec_unf);
    let d1_eq_spec = tp.trans(d1_eq_eqz, eqz_eq_spec);
    let ok_d1_eq_spec = tp.app_eq(ok_c, d1_eq_spec);
    let eval_base_eq_spec = tp.trans(eval_base_eq_d1, ok_d1_eq_spec);

    // Derive ¬(EVAL_WASM(m1, enc(x), base_fuel) = OOF) via OkNeqOof
    let ok_neq = tp.ref_thm_concl(ok_neq_oof_c, ok_neq_schema);
    let not_oof_ok = tp.inst_term(ok_neq, vec![(0, u, spec_x)]);
    let rev = tp.sym(eval_base_eq_spec);
    let rw_not_oof = tp.rewrite_ctx(not_oof_ctx, rev);
    let not_oof_base = tp.eq_mp(rw_not_oof, not_oof_ok);

    // Apply FuelMonotonicity(m1, enc(x), base_fuel, f)
    let a_hyp = tp.assume(hyp_not_oof_f);
    let fm = tp.ref_thm_concl(fuel_monotonicity_c, fm_schema);
    let fm_inst = tp.inst_term(
        fm,
        vec![(0, th, h_lit), (1, tb, enc_x), (2, tu64, f_base), (3, tu64, f_var)],
    );
    let conj_no_oof = tp.conj(l, not_oof_base, a_hyp);
    let base_eq_f = tp.mp(l, fm_inst, conj_no_oof);
    let f_eq_base = tp.sym(base_eq_f);
    let f_eq_spec = tp.trans(f_eq_base, eval_base_eq_spec);
    let imp = tp.disch(l, hyp_not_oof_f, f_eq_spec);
    let all_f = tp.forall_intro(l, 10, tu64, imp);
    let _ = tp.forall_intro(l, 0, u, all_f);

    let ops = tp.ops().len();
    Ok((tp.encode_holb()?, ops))
}

// ============================================================================
// Full Suite Admission, CAS Export, and PR-39 Release Perf Baseline
// ============================================================================

/// Admits the complete PR-38 universal bytecode bridge suite into `core`.
pub fn admit_bytecode_bridge_suite(core: &mut Core) -> Result<BytecodeBridgeHashes, CoreError> {
    let logic = admit_logic(core)?;
    let verifier_10_hash = core.put_wasm(&wasm_verifier_10_ops())?;
    let verifier_opt2_hash = core.put_wasm(&wasm_verifier_opt_2_ops())?;

    let verifier_10_spec_def = admit_or_reuse_def_const(
        core,
        C_VERIFIER_10_SPEC,
        0,
        register_bytecode_bridge_sigs,
        mk_verifier_10_spec_rhs,
    )?;
    let verifier_10_spec_unfold = admit_unfold_eq(
        core,
        C_VERIFIER_10_SPEC,
        0,
        verifier_10_spec_def,
        |a| vec![a.ty_u32()],
        register_bytecode_bridge_sigs,
        mk_verifier_10_spec_rhs,
    )?;
    let ok_neq_oof_c = admit_ok_neq_oof_c(core, &logic)?;
    let fuel_monotonicity_c = admit_fuel_monotonicity_c(core, &logic)?;

    let mut metrics = Vec::with_capacity(7);

    // 1. Raw 1-op WasmBridge for 10-instruction verifier
    let t0 = Instant::now();
    let (raw10_holb, raw10_ops) =
        build_raw_wasm_bridge_holb(verifier_10_hash, FUEL_VERIFIER_10_MIN)?;
    let raw10_gen = t0.elapsed().as_nanos() as u64;
    let raw10_entry = core.admit(
        &raw10_holb,
        Relationship::ResourceBound {
            module_hash: verifier_10_hash,
            max_fuel: FUEL_VERIFIER_10_MIN,
        },
    )?;
    metrics.push(BridgeArtifactMetrics {
        name: "verifier_10_raw_bridge",
        thm_hash: raw10_entry.thm_hash,
        proof_hash: raw10_entry.proof_hash,
        proof_op_count: raw10_ops,
        holb_bytes: raw10_holb.len(),
        used_axioms: raw10_entry.used_axioms,
        gen_ns: raw10_gen,
    });

    // 2. Raw 1-op WasmBridge for 2-instruction optimized verifier
    let t0 = Instant::now();
    let (raw2_holb, raw2_ops) =
        build_raw_wasm_bridge_holb(verifier_opt2_hash, FUEL_VERIFIER_OPT_2_MIN)?;
    let raw2_gen = t0.elapsed().as_nanos() as u64;
    let raw2_entry = core.admit(
        &raw2_holb,
        Relationship::ResourceBound {
            module_hash: verifier_opt2_hash,
            max_fuel: FUEL_VERIFIER_OPT_2_MIN,
        },
    )?;
    metrics.push(BridgeArtifactMetrics {
        name: "verifier_opt2_raw_bridge",
        thm_hash: raw2_entry.thm_hash,
        proof_hash: raw2_entry.proof_hash,
        proof_op_count: raw2_ops,
        holb_bytes: raw2_holb.len(),
        used_axioms: raw2_entry.used_axioms,
        gen_ns: raw2_gen,
    });

    // 3. Universal all-input specification theorem for the 10-instruction .wasm verifier
    let t0 = Instant::now();
    let (spec10_holb, spec10_ops) = build_verifier_10_universal_spec_holb(
        &logic,
        verifier_10_spec_unfold,
        verifier_10_hash,
        FUEL_VERIFIER_10_MIN,
    )?;
    let spec10_gen = t0.elapsed().as_nanos() as u64;
    let spec10_entry = core.admit(
        &spec10_holb,
        Relationship::ResourceBound {
            module_hash: verifier_10_hash,
            max_fuel: FUEL_VERIFIER_10_MIN,
        },
    )?;
    metrics.push(BridgeArtifactMetrics {
        name: "verifier_10_universal_spec",
        thm_hash: spec10_entry.thm_hash,
        proof_hash: spec10_entry.proof_hash,
        proof_op_count: spec10_ops,
        holb_bytes: spec10_holb.len(),
        used_axioms: spec10_entry.used_axioms,
        gen_ns: spec10_gen,
    });

    // 4. Extensional HOL_ETA denotation theorem
    let t0 = Instant::now();
    let (eta_holb, eta_ops) = build_verifier_10_eta_denotation_holb(verifier_10_spec_def)?;
    let eta_gen = t0.elapsed().as_nanos() as u64;
    let eta_entry = core.admit(&eta_holb, Relationship::Theorem)?;
    metrics.push(BridgeArtifactMetrics {
        name: "verifier_10_eta_denotation",
        thm_hash: eta_entry.thm_hash,
        proof_hash: eta_entry.proof_hash,
        proof_op_count: eta_ops,
        holb_bytes: eta_holb.len(),
        used_axioms: eta_entry.used_axioms,
        gen_ns: eta_gen,
    });

    // 5. Universal all-input byte-bound equivalence (10-op at fuel=11 vs 2-op at fuel=3)
    let t0 = Instant::now();
    let (eq_holb, eq_ops) = build_verifier_10_vs_opt2_universal_equiv_holb(
        &logic,
        verifier_10_hash,
        FUEL_VERIFIER_10_MIN,
        verifier_opt2_hash,
        FUEL_VERIFIER_OPT_2_MIN,
    )?;
    let eq_gen = t0.elapsed().as_nanos() as u64;
    let eq_entry = core.admit(
        &eq_holb,
        Relationship::Equivalent {
            lhs_hash: verifier_10_hash,
            rhs_hash: verifier_opt2_hash,
        },
    )?;
    metrics.push(BridgeArtifactMetrics {
        name: "verifier_10_vs_opt2_universal_equiv",
        thm_hash: eq_entry.thm_hash,
        proof_hash: eq_entry.proof_hash,
        proof_op_count: eq_ops,
        holb_bytes: eq_holb.len(),
        used_axioms: eq_entry.used_axioms,
        gen_ns: eq_gen,
    });

    // 6. Universal shared-fuel byte-bound equivalence (both at fuel=11)
    let t0 = Instant::now();
    let (eq_sf_holb, eq_sf_ops) = build_verifier_10_vs_opt2_universal_equiv_holb(
        &logic,
        verifier_10_hash,
        FUEL_VERIFIER_10_MIN,
        verifier_opt2_hash,
        FUEL_VERIFIER_10_MIN,
    )?;
    let eq_sf_gen = t0.elapsed().as_nanos() as u64;
    let eq_sf_entry = core.admit(
        &eq_sf_holb,
        Relationship::Equivalent {
            lhs_hash: verifier_10_hash,
            rhs_hash: verifier_opt2_hash,
        },
    )?;
    metrics.push(BridgeArtifactMetrics {
        name: "verifier_10_vs_opt2_shared_fuel_equiv",
        thm_hash: eq_sf_entry.thm_hash,
        proof_hash: eq_sf_entry.proof_hash,
        proof_op_count: eq_sf_ops,
        holb_bytes: eq_sf_holb.len(),
        used_axioms: eq_sf_entry.used_axioms,
        gen_ns: eq_sf_gen,
    });

    // 7. Universal fuel-monotonicity lifting via OkNeqOof + FuelMonotonicity
    let t0 = Instant::now();
    let (fm_holb, fm_ops) = build_verifier_10_fuel_monotonicity_universal_holb(
        &logic,
        verifier_10_spec_unfold,
        ok_neq_oof_c,
        fuel_monotonicity_c,
        verifier_10_hash,
        FUEL_VERIFIER_10_MIN,
    )?;
    let fm_gen = t0.elapsed().as_nanos() as u64;
    let fm_entry = core.admit(&fm_holb, Relationship::Theorem)?;
    metrics.push(BridgeArtifactMetrics {
        name: "verifier_10_fuel_monotonicity_universal",
        thm_hash: fm_entry.thm_hash,
        proof_hash: fm_entry.proof_hash,
        proof_op_count: fm_ops,
        holb_bytes: fm_holb.len(),
        used_axioms: fm_entry.used_axioms,
        gen_ns: fm_gen,
    });

    Ok(BytecodeBridgeHashes {
        logic,
        verifier_10_hash,
        verifier_opt2_hash,
        verifier_10_spec_def,
        verifier_10_spec_unfold,
        ok_neq_oof_c,
        fuel_monotonicity_c,
        verifier_10_raw_bridge: raw10_entry.thm_hash,
        verifier_opt2_raw_bridge: raw2_entry.thm_hash,
        verifier_10_universal_spec: spec10_entry.thm_hash,
        verifier_10_eta_denotation: eta_entry.thm_hash,
        verifier_10_vs_opt2_universal_equiv: eq_entry.thm_hash,
        verifier_10_vs_opt2_shared_fuel_equiv: eq_sf_entry.thm_hash,
        verifier_10_fuel_monotonicity_universal: fm_entry.thm_hash,
        metrics,
    })
}

/// Exports the full PR-38 universal bytecode bridge suite into a fresh disk CAS directory
/// ready for `./target/release/holw-core replay --cas <dir>`.
pub fn export_bytecode_bridge_cas(dir: &Path) -> Result<BytecodeBridgeHashes, CoreError> {
    let mut core = Core::open(dir)?;
    admit_bytecode_bridge_suite(&mut core)
}

fn count_holb_ops(holb: &[u8]) -> Result<usize, HolError> {
    let mut arena = HolArena::new();
    Ok(decode_holb(&mut arena, holb)?.len())
}

fn stats_ns(mut samples: Vec<u64>) -> (u64, u64, u64) {
    samples.sort_unstable();
    let min = samples[0];
    let max = samples[samples.len() - 1];
    let med = samples[samples.len() / 2];
    (med, min, max)
}

fn cas_total_ops_and_bytes(dir: &Path, core: &Core) -> Result<(usize, usize), CoreError> {
    let mut total_ops = 0usize;
    let mut total_bytes = 0usize;
    for entry in core.entries() {
        let p = dir
            .join("blobs")
            .join(format!("{}.holb", holw_core::sha256::to_hex(&entry.proof_hash)));
        let bytes = std::fs::read(&p)?;
        total_bytes += bytes.len();
        total_ops += count_holb_ops(&bytes)?;
    }
    Ok((total_ops, total_bytes))
}

fn measure_scenario(
    label: &'static str,
    runs: usize,
    mut build_and_admit: impl FnMut(&mut Core) -> Result<(usize, usize, u64), CoreError>,
) -> Result<BridgePerfRow, CoreError> {
    let runs = runs.max(1);
    let mut gen_samples = Vec::with_capacity(runs);
    let mut replay_samples = Vec::with_capacity(runs);
    let mut ledger_entries = 0usize;
    let mut target_proof_ops = 0usize;
    let mut target_holb_bytes = 0usize;
    let mut total_proof_ops = 0usize;
    let mut total_holb_bytes = 0usize;

    for r in 0..runs {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0);
        let dir = std::env::temp_dir().join(format!(
            "wrela-pr38-bench-{label}-{}-{r}-{nanos}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir)?;

        let (t_ops, t_bytes, gen_ns, entries) = {
            let mut core = Core::open(&dir)?;
            let (ops, bytes, gen_ns) = build_and_admit(&mut core)?;
            if r == 0 {
                let (all_ops, all_bytes) = cas_total_ops_and_bytes(&dir, &core)?;
                total_proof_ops = all_ops;
                total_holb_bytes = all_bytes;
            }
            (ops, bytes, gen_ns, core.entries().len())
        };
        gen_samples.push(gen_ns);
        target_proof_ops = t_ops;
        target_holb_bytes = t_bytes;
        ledger_entries = entries;

        let t1 = Instant::now();
        let replayed = Core::replay(&dir)?;
        let replay_ns = t1.elapsed().as_nanos() as u64;
        assert_eq!(replayed.entries().len(), entries);
        replay_samples.push(replay_ns);

        let _ = std::fs::remove_dir_all(&dir);
    }

    let (gen_ns_median, gen_ns_min, gen_ns_max) = stats_ns(gen_samples);
    let (replay_ns_median, replay_ns_min, replay_ns_max) = stats_ns(replay_samples);

    Ok(BridgePerfRow {
        label,
        runs,
        ledger_entries,
        target_proof_ops,
        target_holb_bytes,
        total_proof_ops,
        total_holb_bytes,
        gen_ns_median,
        gen_ns_min,
        gen_ns_max,
        replay_ns_median,
        replay_ns_min,
        replay_ns_max,
    })
}

/// Measures clean-slate PR-39 baseline performance across `runs` repetitions
/// for:
/// 1. `verifier_10_raw_bridge`: minimal 1-op `ProofOp::WasmBridge` on the 10-instruction verifier,
/// 2. `verifier_10_universal_spec`: full `∀x:U32` specification theorem on the 10-instruction verifier,
/// 3. `verifier_10_vs_opt2_equiv`: universal all-input byte-bound equivalence (10-op vs 2-op),
/// 4. `full_pr38_bridge_suite`: entire PR-38 theory suite from genesis.
pub fn measure_pr38_baselines(runs: usize) -> Result<Vec<BridgePerfRow>, CoreError> {
    let mut rows = Vec::with_capacity(4);

    // 1. Minimal 1-op WasmBridge on the 10-instruction verifier (zero prelude overhead)
    rows.push(measure_scenario("verifier_10_raw_bridge", runs, |core| {
        let h_v10 = core.put_wasm(&wasm_verifier_10_ops())?;
        let t0 = Instant::now();
        let (holb, ops) = build_raw_wasm_bridge_holb(h_v10, FUEL_VERIFIER_10_MIN)?;
        let gen_ns = t0.elapsed().as_nanos() as u64;
        let _ = core.admit(
            &holb,
            Relationship::ResourceBound {
                module_hash: h_v10,
                max_fuel: FUEL_VERIFIER_10_MIN,
            },
        )?;
        Ok((ops, holb.len(), gen_ns))
    })?);

    // 2. Universal all-input specification theorem on the 10-instruction verifier
    rows.push(measure_scenario("verifier_10_universal_spec", runs, |core| {
        let logic = admit_logic(core)?;
        let h_v10 = core.put_wasm(&wasm_verifier_10_ops())?;
        let spec_def = admit_or_reuse_def_const(
            core,
            C_VERIFIER_10_SPEC,
            0,
            register_bytecode_bridge_sigs,
            mk_verifier_10_spec_rhs,
        )?;
        let spec_unfold = admit_unfold_eq(
            core,
            C_VERIFIER_10_SPEC,
            0,
            spec_def,
            |a| vec![a.ty_u32()],
            register_bytecode_bridge_sigs,
            mk_verifier_10_spec_rhs,
        )?;
        let t0 = Instant::now();
        let (holb, ops) = build_verifier_10_universal_spec_holb(
            &logic,
            spec_unfold,
            h_v10,
            FUEL_VERIFIER_10_MIN,
        )?;
        let gen_ns = t0.elapsed().as_nanos() as u64;
        let _ = core.admit(
            &holb,
            Relationship::ResourceBound {
                module_hash: h_v10,
                max_fuel: FUEL_VERIFIER_10_MIN,
            },
        )?;
        Ok((ops, holb.len(), gen_ns))
    })?);

    // 3. Universal all-input byte-bound equivalence (10-instruction verifier vs 2-instruction opt)
    rows.push(measure_scenario("verifier_10_vs_opt2_equiv", runs, |core| {
        let logic = admit_logic(core)?;
        let h_v10 = core.put_wasm(&wasm_verifier_10_ops())?;
        let h_opt2 = core.put_wasm(&wasm_verifier_opt_2_ops())?;
        let t0 = Instant::now();
        let (holb, ops) = build_verifier_10_vs_opt2_universal_equiv_holb(
            &logic,
            h_v10,
            FUEL_VERIFIER_10_MIN,
            h_opt2,
            FUEL_VERIFIER_OPT_2_MIN,
        )?;
        let gen_ns = t0.elapsed().as_nanos() as u64;
        let _ = core.admit(
            &holb,
            Relationship::Equivalent {
                lhs_hash: h_v10,
                rhs_hash: h_opt2,
            },
        )?;
        Ok((ops, holb.len(), gen_ns))
    })?);

    // 4. Full PR-38 bytecode bridge suite
    rows.push(measure_scenario("full_pr38_bridge_suite", runs, |core| {
        let t0 = Instant::now();
        let suite = admit_bytecode_bridge_suite(core)?;
        let gen_ns = t0.elapsed().as_nanos() as u64;
        let spec_m = suite
            .metrics
            .iter()
            .find(|m| m.name == "verifier_10_universal_spec")
            .expect("spec metric");
        Ok((spec_m.proof_op_count, spec_m.holb_bytes, gen_ns))
    })?);

    Ok(rows)
}

/// Checks that a theorem in `core` is strictly closed (0 FVars, empty hyps)
/// and uses only `ALLOWED_FOUNDATIONAL_AXIOMS`.
pub fn assert_closed_and_foundational(core: &Core, thm_hash: &Hash) -> bool {
    let Some(thm) = core.kernel().get_thm(thm_hash) else {
        return false;
    };
    thm.hyps.is_empty()
        && !core.kernel().arena().terms.has_fvar(thm.concl)
        && (thm.used_axioms.0 & !ALLOWED_FOUNDATIONAL_AXIOMS) == 0
}

/// Returns the lifted fuel requirement for a valid straight-line `.wasm` module
/// under the default PR-37 memory config.
pub fn inspect_lifted_fuel(wasm_bytes: &[u8]) -> Result<u64, String> {
    let m = parse_det_wasm(wasm_bytes).map_err(|e| format!("{e:?}"))?;
    let lifted = lift_straight_line_i32(&m, VmMemoryConfig::default_4mib())
        .map_err(str::to_owned)?;
    Ok(lifted.required_fuel)
}

#[cfg(test)]
mod tests {
    use std::path::PathBuf;
    use std::time::{SystemTime, UNIX_EPOCH};

    use holw_core::core::{Core, CoreError};
    use holw_core::hol::{AxiomSet, HolError};
    use holw_core::relation::{Relationship, ALLOWED_FOUNDATIONAL_AXIOMS};
    use holw_core::sha256::to_hex;
    use holw_core::wasm::{eval_module_bytes, parse_det_wasm, Trap, Val, VmOutcome};

    use super::{
        admit_bytecode_bridge_suite, assert_closed_and_foundational, build_raw_wasm_bridge_holb,
        build_verifier_10_universal_spec_holb, build_verifier_10_vs_opt2_universal_equiv_holb,
        export_bytecode_bridge_cas, inspect_lifted_fuel, measure_pr38_baselines, wasm_inc1,
        wasm_sub99, wasm_unsupported_div_s, wasm_unsupported_loop, wasm_unsupported_memory_write,
        wasm_unsupported_unreachable, wasm_verifier_10_ops, wasm_verifier_10_ops_mutated_const,
        wasm_verifier_10_ops_mutated_op, wasm_verifier_opt_2_ops, FUEL_VERIFIER_10_MIN,
        FUEL_VERIFIER_OPT_2_MIN,
    };
    use crate::bytecode_reflection::build_raw_eval_equiv_holb;
    use crate::logic::admit_logic;

    fn fresh_temp_dir(label: &str) -> PathBuf {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .expect("clock")
            .as_nanos();
        let dir = std::env::temp_dir().join(format!(
            "wrela-pr38-{label}-{}-{nanos}",
            std::process::id()
        ));
        std::fs::create_dir_all(&dir).expect("create temp cas dir");
        dir
    }

    #[test]
    fn verifier_10_and_opt2_exact_fuel_and_semantics() {
        let v10_bytes = wasm_verifier_10_ops();
        let opt2_bytes = wasm_verifier_opt_2_ops();
        assert_eq!(inspect_lifted_fuel(&v10_bytes).expect("lift v10"), FUEL_VERIFIER_10_MIN);
        assert_eq!(inspect_lifted_fuel(&opt2_bytes).expect("lift opt2"), FUEL_VERIFIER_OPT_2_MIN);

        let m10 = parse_det_wasm(&v10_bytes).expect("parse v10");
        let m2 = parse_det_wasm(&opt2_bytes).expect("parse opt2");
        for x in [0u32, 1, 2, 7, 42, 0x7fff_ffff, 0x8000_0000, u32::MAX] {
            let inp = x.to_le_bytes();
            let expected = u32::from(x == 0);
            assert_eq!(
                eval_module_bytes(&m10, &inp, FUEL_VERIFIER_10_MIN - 1).outcome,
                VmOutcome::Trap(Trap::OutOfFuel)
            );
            let r10 = eval_module_bytes(&m10, &inp, FUEL_VERIFIER_10_MIN);
            assert_eq!(r10.outcome, VmOutcome::Ok(Some(Val::I32(expected))));
            assert_eq!(r10.fuel_used, FUEL_VERIFIER_10_MIN);

            assert_eq!(
                eval_module_bytes(&m2, &inp, FUEL_VERIFIER_OPT_2_MIN - 1).outcome,
                VmOutcome::Trap(Trap::OutOfFuel)
            );
            let r2 = eval_module_bytes(&m2, &inp, FUEL_VERIFIER_OPT_2_MIN);
            assert_eq!(r2.outcome, VmOutcome::Ok(Some(Val::I32(expected))));
            assert_eq!(r2.fuel_used, FUEL_VERIFIER_OPT_2_MIN);
        }
    }

    #[test]
    fn positive_universal_verifier_10_and_2module_equiv_replay_from_genesis() {
        let dir = fresh_temp_dir("genesis_replay");
        let suite = {
            let mut core = Core::open(&dir).expect("open fresh cas");
            let s = admit_bytecode_bridge_suite(&mut core).expect("admit pr38 suite");

            for thm in [
                s.verifier_10_spec_def,
                s.verifier_10_raw_bridge,
                s.verifier_opt2_raw_bridge,
                s.verifier_10_universal_spec,
                s.verifier_10_eta_denotation,
                s.verifier_10_vs_opt2_universal_equiv,
                s.verifier_10_vs_opt2_shared_fuel_equiv,
                s.verifier_10_fuel_monotonicity_universal,
            ] {
                assert!(
                    assert_closed_and_foundational(&core, &thm),
                    "theorem {} must be strictly closed and foundational-only",
                    to_hex(&thm)
                );
            }

            // Raw WasmBridge uses ONLY WASM_BYTECODE_BRIDGE (never folded under WASM_SMALL_STEP!)
            let raw10_e = core.by_thm(&s.verifier_10_raw_bridge).expect("raw10 entry");
            assert_eq!(raw10_e.used_axioms, AxiomSet::WASM_BYTECODE_BRIDGE.0);
            assert_eq!(raw10_e.used_modules, vec![s.verifier_10_hash]);

            // Universal spec theorem uses WASM_BYTECODE_BRIDGE | WASM_SMALL_STEP (no WasmEval!)
            let spec10_e = core.by_thm(&s.verifier_10_universal_spec).expect("spec10 entry");
            assert_eq!(
                spec10_e.used_axioms,
                AxiomSet::WASM_BYTECODE_BRIDGE.0 | AxiomSet::WASM_SMALL_STEP.0
            );
            assert_eq!(spec10_e.used_modules, vec![s.verifier_10_hash]);

            // Universal 2-module equivalence cites BOTH modules and uses WASM_BYTECODE_BRIDGE | WASM_SMALL_STEP
            let eq_e = core
                .by_thm(&s.verifier_10_vs_opt2_universal_equiv)
                .expect("equiv entry");
            assert_eq!(
                eq_e.used_axioms,
                AxiomSet::WASM_BYTECODE_BRIDGE.0 | AxiomSet::WASM_SMALL_STEP.0
            );
            assert_eq!(eq_e.used_modules.len(), 2);
            assert!(eq_e.used_modules.contains(&s.verifier_10_hash));
            assert!(eq_e.used_modules.contains(&s.verifier_opt2_hash));
            assert_eq!(
                eq_e.relationship,
                Relationship::Equivalent {
                    lhs_hash: s.verifier_10_hash,
                    rhs_hash: s.verifier_opt2_hash,
                }
            );

            // HOL_ETA theorem uses HOL_ETA | WASM_SMALL_STEP
            let eta_e = core.by_thm(&s.verifier_10_eta_denotation).expect("eta entry");
            assert_eq!(
                eta_e.used_axioms,
                AxiomSet::HOL_ETA.0 | AxiomSet::WASM_SMALL_STEP.0
            );

            // Every admitted entry stays strictly within ALLOWED_FOUNDATIONAL_AXIOMS
            for entry in core.entries() {
                assert_eq!(entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS, 0);
            }

            s
        };

        // Clean-slate disk replay from genesis
        let replayed = Core::replay(&dir).expect("clean-slate genesis replay");
        assert_eq!(replayed.wasm_count(), 2);
        assert!(replayed.by_thm(&suite.verifier_10_universal_spec).is_some());
        assert!(replayed
            .by_thm(&suite.verifier_10_vs_opt2_universal_equiv)
            .is_some());
        assert!(replayed
            .by_thm(&suite.verifier_10_vs_opt2_shared_fuel_equiv)
            .is_some());
        assert!(replayed
            .by_thm(&suite.verifier_10_fuel_monotonicity_universal)
            .is_some());

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn negative_1_rejects_wrong_or_zero_fuel_budget() {
        let mut core = Core::in_memory();
        let suite = admit_bytecode_bridge_suite(&mut core).expect("admit suite");

        // fuel = 0 and fuel = F_req - 1 rejected by WasmBridge and Core::admit!
        for bad_fuel in [0u64, 1, FUEL_VERIFIER_10_MIN - 1] {
            let (raw_holb, _) =
                build_raw_wasm_bridge_holb(suite.verifier_10_hash, bad_fuel).expect("encode");
            let err = core
                .admit(&raw_holb, Relationship::Theorem)
                .expect_err("insufficient fuel must be rejected by WasmBridge");
            assert!(
                matches!(err, CoreError::Hol(HolError::InvalidHolb("wasm bridge: insufficient fuel"))),
                "unexpected error at fuel={bad_fuel}: {err:?}"
            );

            let (spec_holb, _) = build_verifier_10_universal_spec_holb(
                &suite.logic,
                suite.verifier_10_spec_unfold,
                suite.verifier_10_hash,
                bad_fuel,
            )
            .expect("encode spec");
            let err_spec = core
                .admit(
                    &spec_holb,
                    Relationship::ResourceBound {
                        module_hash: suite.verifier_10_hash,
                        max_fuel: bad_fuel,
                    },
                )
                .expect_err("universal spec at insufficient fuel must fail");
            assert!(matches!(
                err_spec,
                CoreError::Hol(HolError::InvalidHolb("wasm bridge: insufficient fuel"))
            ));
        }

        // Valid fuel=11 bridge proof rejected as ResourceBound with max_fuel=10 (< 11)!
        let (valid_raw, _) =
            build_raw_wasm_bridge_holb(suite.verifier_10_hash, FUEL_VERIFIER_10_MIN).expect("enc");
        let err_rb = core
            .admit(
                &valid_raw,
                Relationship::ResourceBound {
                    module_hash: suite.verifier_10_hash,
                    max_fuel: FUEL_VERIFIER_10_MIN - 1,
                },
            )
            .expect_err("ResourceBound with max_fuel < bridge fuel must fail");
        assert!(matches!(err_rb, CoreError::UnboundRelationship(_)));
    }

    #[test]
    fn negative_2_rejects_shared_out_of_fuel_traps_as_universal_productive_equiv() {
        let mut core = Core::in_memory();
        let logic = admit_logic(&mut core).expect("logic");
        let h_a = core.put_wasm(&wasm_inc1()).expect("put inc1");
        let h_b = core.put_wasm(&wasm_sub99()).expect("put sub99");

        // At fuel = 0, 1, 2, 3 BOTH modules trap OutOfFuel on every input!
        for low_fuel in [0u64, 1, 2, 3] {
            // 1. WasmBridge itself rejects low_fuel < 4
            let (ba, _) = build_raw_wasm_bridge_holb(h_a, low_fuel).expect("enc a");
            let (bb, _) = build_raw_wasm_bridge_holb(h_b, low_fuel).expect("enc b");
            assert!(matches!(
                core.admit(&ba, Relationship::Theorem),
                Err(CoreError::Hol(HolError::InvalidHolb("wasm bridge: insufficient fuel")))
            ));
            assert!(matches!(
                core.admit(&bb, Relationship::Theorem),
                Err(CoreError::Hol(HolError::InvalidHolb("wasm bridge: insufficient fuel")))
            ));

            // 2. Concrete shared OutOfFuel equality via WasmEval is rejected by Relationship::Equivalent
            let (raw_eq, _) =
                build_raw_eval_equiv_holb(&logic.prelude.refs, h_a, h_b, &[0, 1], low_fuel)
                    .expect("raw eq");
            assert!(matches!(
                core.admit(
                    &raw_eq,
                    Relationship::Equivalent {
                        lhs_hash: h_a,
                        rhs_hash: h_b,
                    }
                ),
                Err(CoreError::UnboundRelationship(_))
            ));
        }
    }

    #[test]
    fn negative_3_rejects_mutated_wasm_bytes_for_equivalence_and_spec() {
        let mut core = Core::in_memory();
        let suite = admit_bytecode_bridge_suite(&mut core).expect("admit suite");

        for (label, mutated_bytes) in [
            ("const_byte_mutated", wasm_verifier_10_ops_mutated_const()),
            ("opcode_byte_mutated", wasm_verifier_10_ops_mutated_op()),
        ] {
            let h_mut = core.put_wasm(&mutated_bytes).expect("put mutated wasm");
            assert_ne!(h_mut, suite.verifier_10_hash, "{label} must change hash");

            // Attempting to prove the original universal spec theorem for mutated bytes fails kernel!
            let (bad_spec, _) = build_verifier_10_universal_spec_holb(
                &suite.logic,
                suite.verifier_10_spec_unfold,
                h_mut,
                FUEL_VERIFIER_10_MIN,
            )
            .expect("build spec proof against mutated module");
            let err_spec = core
                .admit(&bad_spec, Relationship::Theorem)
                .expect_err("mutated wasm must fail spec proof");
            assert!(
                matches!(err_spec, CoreError::Hol(HolError::TermMismatch)),
                "{label}: expected TermMismatch on spec proof, got {err_spec:?}"
            );

            // Attempting to prove universal equivalence between mutated bytes and opt2 fails kernel!
            let (bad_eq, _) = build_verifier_10_vs_opt2_universal_equiv_holb(
                &suite.logic,
                h_mut,
                FUEL_VERIFIER_10_MIN,
                suite.verifier_opt2_hash,
                FUEL_VERIFIER_OPT_2_MIN,
            )
            .expect("build equiv proof against mutated module");
            let err_eq = core
                .admit(
                    &bad_eq,
                    Relationship::Equivalent {
                        lhs_hash: h_mut,
                        rhs_hash: suite.verifier_opt2_hash,
                    },
                )
                .expect_err("mutated wasm must fail equivalence proof");
            assert!(
                matches!(err_eq, CoreError::Hol(HolError::TermMismatch)),
                "{label}: expected TermMismatch on equiv proof, got {err_eq:?}"
            );
        }
    }

    #[test]
    fn negative_4_rejects_unsupported_or_trapping_bytecode_cleanly() {
        let mut core = Core::in_memory();
        let cases: [(&str, Vec<u8>); 4] = [
            ("div_s", wasm_unsupported_div_s()),
            ("unreachable", wasm_unsupported_unreachable()),
            ("loop", wasm_unsupported_loop()),
            ("memory_write", wasm_unsupported_memory_write()),
        ];
        for (name, bytes) in cases {
            let h = core.put_wasm(&bytes).expect("put unsupported module");
            let (holb, _) = build_raw_wasm_bridge_holb(h, 10_000).expect("encode bridge");
            let err = core
                .admit(&holb, Relationship::Theorem)
                .expect_err("unsupported bytecode must be rejected cleanly");
            assert!(
                matches!(err, CoreError::Hol(HolError::InvalidHolb(_))),
                "{name}: expected HolError::InvalidHolb, got {err:?}"
            );
        }
    }

    #[test]
    fn perf_baseline_and_optional_cas_export_for_pr39() {
        let runs: usize = std::env::var("PR38_BENCH_RUNS")
            .ok()
            .and_then(|s| s.parse().ok())
            .unwrap_or(1);
        let rows = measure_pr38_baselines(runs).expect("measure pr38 baselines");
        assert_eq!(rows.len(), 4);
        for row in &rows {
            assert!(row.target_proof_ops >= 1);
            assert!(row.target_holb_bytes >= 16);
            if runs > 1 {
                eprintln!(
                    "PR38_BENCH {:<28} entries={:<3} target_ops={:<4} target_bytes={:<5} total_ops={:<5} total_bytes={:<6} gen_ms={:.3} ({:.3}..{:.3}) replay_ms={:.3} ({:.3}..{:.3})",
                    row.label,
                    row.ledger_entries,
                    row.target_proof_ops,
                    row.target_holb_bytes,
                    row.total_proof_ops,
                    row.total_holb_bytes,
                    row.gen_ns_median as f64 / 1e6,
                    row.gen_ns_min as f64 / 1e6,
                    row.gen_ns_max as f64 / 1e6,
                    row.replay_ns_median as f64 / 1e6,
                    row.replay_ns_min as f64 / 1e6,
                    row.replay_ns_max as f64 / 1e6,
                );
            }
        }

        if let Ok(export_dir) = std::env::var("PR38_EXPORT_CAS_DIR") {
            let p = PathBuf::from(export_dir);
            let _ = std::fs::remove_dir_all(&p);
            let suite = export_bytecode_bridge_cas(&p).expect("export pr38 cas");
            eprintln!("PR38_WASM verifier_10={}", to_hex(&suite.verifier_10_hash));
            eprintln!("PR38_WASM verifier_opt2={}", to_hex(&suite.verifier_opt2_hash));
            for m in &suite.metrics {
                eprintln!(
                    "PR38_ARTIFACT {:<40} thm={} ops={:<4} bytes={:<5} axioms=0x{:02x} gen_us={:.1}",
                    m.name,
                    to_hex(&m.thm_hash),
                    m.proof_op_count,
                    m.holb_bytes,
                    m.used_axioms,
                    m.gen_ns as f64 / 1e3,
                );
            }
        }
    }
}
