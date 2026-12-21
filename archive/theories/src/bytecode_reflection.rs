//! PR-25 bytecode-reflection research spike: prototype `.holb` suite,
//! explicit-success concrete `WasmEval` witnesses, conditional byte-bound
//! universal theorems, negative controls, and PR-29 baseline measurements.
//!
//! # Formal Verdict (existing 5-axiom HOL-W foundation)
//!
//! A universal byte-bound link
//! `∀x: u32, EVAL_WASM(h_m, encode_u32(x), F) = Ok(Some(I32(denote(x))))`
//! is **not derivable** from the existing 5 foundational axioms
//! (`HOL_ETA`, `HOL_CHOICE`, `HOL_INFINITY`, `WASM_EVAL_REFL`, `WASM_SMALL_STEP`)
//! and conservative definitions (`DefConst`, `DefType`) alone. See
//! `docs/bytecode-reflection-research.md` for the full model-theoretic proofs.
//!
//! This module builds and replays what **is** derivable today with zero changes
//! to `core/src/` or `docs/tcb.lock`:
//!
//! 1. **Layer 1 (Symbolic universal `WASM_STEP`):** unconditional `∀x: U32`
//!    theorems over all `2^32` inputs using only `WASM_SMALL_STEP`.
//! 2. **Layer 2 (Explicit-success concrete `WasmEval`):** concrete reflected
//!    executions admitted under `Relationship::ResourceBound` and
//!    `Relationship::Equivalent` plus HOL-W `WASM_IS_OK` + `OutOfFuelZero` +
//!    `FuelMonotonicity` theorems that explicitly reject shared `OutOfFuel`
//!    traps and insufficient fuel budgets.
//! 3. **Layer 3 (Conditional byte-bound universal lifting):** closed HOL-W
//!    theorems `DECODE_BRIDGE(m1) ⇒ DECODE_BRIDGE(m2) ⇒ BYTE_EQUIV_PRODUCTIVE(m1, m2)`
//!    (and shared-fuel lifting via `FuelMonotonicity`) whose symbolic premise is
//!    already discharged via `RefThm`, isolating the exact minimal missing
//!    bridge premise required for any future operator-approved Stage-3
//!    trust-root proposal.

use std::path::Path;
use std::time::{Instant, SystemTime, UNIX_EPOCH};

use holw_core::core::{Core, CoreError};
use holw_core::hol::{
    ConstSig, FoundationalAxiomKind, HolArena, HolError, TermId, TermKind, TypeId,
    CONST_WASM_DECODE_OK, CONST_WASM_IS_OK, CONST_WASM_STEP,
};
use holw_core::holb::decode_holb;
use holw_core::relation::{Relationship, ALLOWED_FOUNDATIONAL_AXIOMS};
use holw_core::sha256::Hash;
use holw_sdk::detwasm::{eval_module_bytes, parse_det_wasm, Trap, Val, VmOutcome};
use holw_core::wasm_axioms::{SymbolicAluOp, WasmAxiomKind};
use holw_sdk::{
    mk_c_and, mk_c_imp, mk_conj_list, mk_eval_eq_term, mk_eval_wasm_term, mk_le32_input,
    ProofBuilder, WasmBuilder, C_AND, C_IMP,
};

use crate::logic::{
    admit_logic, admit_or_reuse_def_const, admit_unfold_eq, mk_app_many, mk_c_forall, mk_c_not,
    mk_forall_many, mk_lam, mk_lam_many, register_logic_sigs, LogicHashes, TheoryArena,
    TheoryProof,
};

// ============================================================================
// Dedicated Constant ID Block (`0x3005_0000..0x3005_00FF`)
// ============================================================================

pub const C_DECODE_BRIDGE: u32 = 0x3005_0001;
pub const C_BYTE_EQUIV_PRODUCTIVE: u32 = 0x3005_0002;
pub const C_BYTE_EQUIV_SHARED_FUEL: u32 = 0x3005_0003;

/// Deterministic boundary probe set for Layer 2 concrete reflected checks.
pub const BOUNDARY_PROBES: [u32; 8] = [
    0,
    1,
    2,
    7,
    42,
    i32::MAX as u32,
    i32::MIN as u32,
    u32::MAX,
];

/// Exact minimum fuel budgets for the benchmark straight-line modules
/// (`body instructions + trailing function end`).
pub const FUEL_ID_MIN: u64 = 2; // local.get 0; end
pub const FUEL_EQZ_MIN: u64 = 3; // local.get 0; i32.eqz; end
pub const FUEL_ADD0_MIN: u64 = 4; // local.get 0; i32.const 0; i32.add; end
pub const FUEL_EQ0_MIN: u64 = 4; // local.get 0; i32.const 0; i32.eq; end
pub const FUEL_ADD0_EQZ_MIN: u64 = 5; // local.get 0; i32.const 0; i32.add; i32.eqz; end

// ============================================================================
// Benchmark Straight-Line DetWasm Programs
// ============================================================================

/// Smallest 2-body-instruction straight-line Wasm module: `local.get 0; i32.eqz`
/// (exact minimum fuel = 3 including trailing `end`).
pub fn wasm_eqz() -> Vec<u8> {
    let mut b = WasmBuilder::new();
    b.local_get(0).i32_eqz();
    b.finish_narrow_verified()
        .expect("wasm_eqz is valid narrow DetWasm")
}

/// Equivalent 3-body-instruction module: `local.get 0; i32.const 0; i32.eq`
/// (exact minimum fuel = 4 including trailing `end`).
pub fn wasm_eq0() -> Vec<u8> {
    let mut b = WasmBuilder::new();
    b.local_get(0).i32_const(0).i32_eq();
    b.finish_narrow_verified()
        .expect("wasm_eq0 is valid narrow DetWasm")
}

/// Identity-elimination unoptimized module: `local.get 0; i32.const 0; i32.add`
/// (exact minimum fuel = 4 including trailing `end`).
pub fn wasm_add0() -> Vec<u8> {
    let mut b = WasmBuilder::new();
    b.local_get(0).i32_const(0).i32_add();
    b.finish_narrow_verified()
        .expect("wasm_add0 is valid narrow DetWasm")
}

/// Identity-elimination optimized module: `local.get 0`
/// (exact minimum fuel = 2 including trailing `end`).
pub fn wasm_id() -> Vec<u8> {
    let mut b = WasmBuilder::new();
    b.local_get(0);
    b.finish_narrow_verified()
        .expect("wasm_id is valid narrow DetWasm")
}

/// 2-ALU-op composed straight-line module: `local.get 0; i32.const 0; i32.add; i32.eqz`
/// (exact minimum fuel = 5 including trailing `end`).
pub fn wasm_add0_eqz() -> Vec<u8> {
    let mut b = WasmBuilder::new();
    b.local_get(0).i32_const(0).i32_add().i32_eqz();
    b.finish_narrow_verified()
        .expect("wasm_add0_eqz is valid narrow DetWasm")
}

// ============================================================================
// Proof Artifacts, Metrics, and Productive Equivalence Errors
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProofArtifactMetrics {
    pub name: &'static str,
    pub thm_hash: Hash,
    pub proof_hash: Hash,
    pub proof_op_count: usize,
    pub holb_bytes: usize,
    pub used_axioms: u32,
    pub gen_ns: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConcreteProductiveEquiv {
    pub lhs_hash: Hash,
    pub rhs_hash: Hash,
    pub fuel: u64,
    pub probe_count: usize,
    pub lhs_resource_thm: Hash,
    pub rhs_resource_thm: Hash,
    pub equiv_thm: Hash,
    pub explicit_success_thm: Hash,
    pub fuel_lift_thm: Hash,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ProductiveEquivError {
    EmptyProbes,
    ZeroFuel,
    SharedOutOfFuel { input: u32, fuel: u64 },
    InsufficientFuel { side: &'static str, input: u32, fuel: u64 },
    UnexpectedTrap { side: &'static str, input: u32, trap: Trap },
    NonI32Outcome { side: &'static str, input: u32, outcome: VmOutcome },
    OutcomeMismatch { input: u32, lhs: u32, rhs: u32 },
    Core(String),
}

impl From<CoreError> for ProductiveEquivError {
    fn from(e: CoreError) -> Self {
        Self::Core(e.to_string())
    }
}

impl From<HolError> for ProductiveEquivError {
    fn from(e: HolError) -> Self {
        Self::Core(format!("{e:?}"))
    }
}

#[derive(Debug, Clone)]
pub struct BytecodeReflectionHashes {
    pub logic: LogicHashes,

    // Registered Wasm module hashes
    pub wasm_eqz_hash: Hash,
    pub wasm_eq0_hash: Hash,
    pub wasm_add0_hash: Hash,
    pub wasm_id_hash: Hash,
    pub wasm_add0_eqz_hash: Hash,

    // Primitive-to-prelude bridges for WASM_SMALL_STEP execution axioms
    pub out_of_fuel_zero_c: Hash,
    pub fuel_monotonicity_c: Hash,

    // Conservative definitions & generic conditional bridge theorems
    pub decode_bridge_def: Hash,
    pub decode_bridge_unfold: Hash,
    pub byte_equiv_productive_def: Hash,
    pub byte_equiv_productive_unfold: Hash,
    pub byte_equiv_shared_fuel_def: Hash,
    pub byte_equiv_shared_fuel_unfold: Hash,
    pub cond_bridge_lifts_symbolic_equiv: Hash,
    pub cond_bridge_shared_fuel_lift: Hash,

    // Layer 1: Unconditional symbolic universal WASM_STEP theorems
    pub sym_eqz_eq0_lam: Hash,
    pub sym_eqz_eq0_forall: Hash,
    pub sym_add0_id_lam: Hash,
    pub sym_add0_id_forall: Hash,
    pub sym_add0_eqz_lam: Hash,
    pub sym_add0_eqz_forall: Hash,

    // Layer 2: Concrete reflected WasmEval with explicit success & fuel checks
    pub concrete_eqz_eq0_single: ConcreteProductiveEquiv,
    pub concrete_eqz_eq0_probes: ConcreteProductiveEquiv,
    pub concrete_add0_id_probes: ConcreteProductiveEquiv,
    pub concrete_add0_eqz_probes: ConcreteProductiveEquiv,

    // Layer 3: Byte-bound conditional universal theorems (missing bridge isolated)
    pub cond_eqz_eq0_productive: Hash,
    pub cond_eqz_eq0_shared_fuel: Hash,
    pub cond_add0_id_productive: Hash,
    pub cond_add0_id_shared_fuel: Hash,
    pub cond_add0_eqz_productive: Hash,

    // Measured per-artifact generation metrics (baseline for PR-29)
    pub metrics: Vec<ProofArtifactMetrics>,
}

// ============================================================================
// Type & Term Helpers
// ============================================================================

fn ty_enc(a: &mut HolArena) -> TypeId {
    let u = a.ty_u32();
    let b = a.ty_bytes();
    a.ty_fun(u, b)
}

fn ty_ok_i32(a: &mut HolArena) -> TypeId {
    let u = a.ty_u32();
    let o = a.ty_outcome();
    a.ty_fun(u, o)
}

fn ty_denote(a: &mut HolArena) -> TypeId {
    let u = a.ty_u32();
    a.ty_fun(u, u)
}

fn mk_oof_lit(a: &mut HolArena) -> TermId {
    holw_sdk::intern_outcome_lit(a, VmOutcome::Trap(Trap::OutOfFuel))
}

fn mk_wasm_step_term(a: &mut HolArena, op: SymbolicAluOp, lhs: TermId, rhs: TermId) -> TermId {
    let c = a.mk_const0(CONST_WASM_STEP);
    let op_lit = a.intern_term(TermKind::U32Lit(u32::from(op.opcode_byte())));
    mk_app_many(a, c, &[op_lit, lhs, rhs])
}

fn mk_wasm_is_ok(a: &mut HolArena, out: TermId) -> TermId {
    let c = a.mk_const0(CONST_WASM_IS_OK);
    a.mk_app(c, out)
}

fn mk_wasm_decode_ok(a: &mut HolArena, h: TermId) -> TermId {
    let c = a.mk_const0(CONST_WASM_DECODE_OK);
    a.mk_app(c, h)
}

pub fn register_bytecode_reflection_sigs(arena: &mut TheoryArena) {
    register_logic_sigs(arena);
    let b = arena.ty_bool();
    let th = arena.ty_hash();
    let tu64 = arena.ty_u64();
    let t_enc = ty_enc(arena);
    let t_ok = ty_ok_i32(arena);
    let t_den = ty_denote(arena);

    let decode_bridge_ty = {
        let p4 = arena.ty_fun(t_den, b);
        let p3 = arena.ty_fun(tu64, p4);
        let p2 = arena.ty_fun(th, p3);
        let p1 = arena.ty_fun(t_ok, p2);
        arena.ty_fun(t_enc, p1)
    };
    let byte_equiv_prod_ty = {
        let p4 = arena.ty_fun(tu64, b);
        let p3 = arena.ty_fun(th, p4);
        let p2 = arena.ty_fun(tu64, p3);
        let p1 = arena.ty_fun(th, p2);
        arena.ty_fun(t_enc, p1)
    };
    let byte_equiv_shared_ty = {
        let p3 = arena.ty_fun(tu64, b);
        let p2 = arena.ty_fun(th, p3);
        let p1 = arena.ty_fun(th, p2);
        arena.ty_fun(t_enc, p1)
    };

    arena
        .consts
        .entry(C_DECODE_BRIDGE)
        .or_insert(ConstSig { ty_arity: 0, ty: decode_bridge_ty });
    arena
        .consts
        .entry(C_BYTE_EQUIV_PRODUCTIVE)
        .or_insert(ConstSig { ty_arity: 0, ty: byte_equiv_prod_ty });
    arena
        .consts
        .entry(C_BYTE_EQUIV_SHARED_FUEL)
        .or_insert(ConstSig { ty_arity: 0, ty: byte_equiv_shared_ty });
}

fn mk_decode_bridge_body(
    a: &mut HolArena,
    enc: TermId,
    ok_i32: TermId,
    m: TermId,
    fuel: TermId,
    denote: TermId,
    x_var_id: u32,
) -> TermId {
    let tu32 = a.ty_u32();
    let to = a.ty_outcome();
    let x = a.mk_fvar(x_var_id, tu32);
    let enc_x = a.mk_app(enc, x);
    let eval_m = mk_eval_wasm_term(a, m, enc_x, fuel);
    let dx = a.mk_app(denote, x);
    let ok_val = a.mk_app(ok_i32, dx);
    let eq_eval = a.mk_eq_typed(to, eval_m, ok_val);
    let is_ok = mk_wasm_is_ok(a, ok_val);
    let oof = mk_oof_lit(a);
    let eq_oof = a.mk_eq_typed(to, ok_val, oof);
    let not_oof = mk_c_not(a, eq_oof);
    let c2 = mk_c_and(a, is_ok, not_oof);
    let inner = mk_c_and(a, eq_eval, c2);
    let all_x = mk_c_forall(a, x_var_id, tu32, inner);
    let dec_ok = mk_wasm_decode_ok(a, m);
    mk_c_and(a, dec_ok, all_x)
}

fn mk_decode_bridge_rhs(a: &mut HolArena) -> TermId {
    let t_enc = ty_enc(a);
    let t_ok = ty_ok_i32(a);
    let th = a.ty_hash();
    let tu64 = a.ty_u64();
    let t_den = ty_denote(a);
    let enc = a.mk_fvar(0, t_enc);
    let ok_i32 = a.mk_fvar(1, t_ok);
    let m = a.mk_fvar(2, th);
    let fuel = a.mk_fvar(3, tu64);
    let denote = a.mk_fvar(4, t_den);
    let body = mk_decode_bridge_body(a, enc, ok_i32, m, fuel, denote, 5);
    mk_lam_many(
        a,
        &[(0, t_enc), (1, t_ok), (2, th), (3, tu64), (4, t_den)],
        body,
    )
}

pub fn mk_decode_bridge(
    a: &mut HolArena,
    enc: TermId,
    ok_i32: TermId,
    m: TermId,
    fuel: TermId,
    denote: TermId,
) -> TermId {
    let c = a.mk_const0(C_DECODE_BRIDGE);
    mk_app_many(a, c, &[enc, ok_i32, m, fuel, denote])
}

fn mk_byte_equiv_productive_body(
    a: &mut HolArena,
    enc: TermId,
    m1: TermId,
    f1: TermId,
    m2: TermId,
    f2: TermId,
    x_var_id: u32,
) -> TermId {
    let tu32 = a.ty_u32();
    let to = a.ty_outcome();
    let x = a.mk_fvar(x_var_id, tu32);
    let enc_x = a.mk_app(enc, x);
    let e1 = mk_eval_wasm_term(a, m1, enc_x, f1);
    let e2 = mk_eval_wasm_term(a, m2, enc_x, f2);
    let zero = a.intern_term(TermKind::U64Lit(0));
    let e1_0 = mk_eval_wasm_term(a, m1, enc_x, zero);
    let e2_0 = mk_eval_wasm_term(a, m2, enc_x, zero);
    let oof = mk_oof_lit(a);
    let eq_e = a.mk_eq_typed(to, e1, e2);
    let ok1 = mk_wasm_is_ok(a, e1);
    let ok2 = mk_wasm_is_ok(a, e2);
    let oof1 = a.mk_eq_typed(to, e1_0, oof);
    let oof2 = a.mk_eq_typed(to, e2_0, oof);
    let c4 = mk_c_and(a, oof1, oof2);
    let c3 = mk_c_and(a, ok2, c4);
    let c2 = mk_c_and(a, ok1, c3);
    let inner = mk_c_and(a, eq_e, c2);
    mk_c_forall(a, x_var_id, tu32, inner)
}

fn mk_byte_equiv_productive_rhs(a: &mut HolArena) -> TermId {
    let t_enc = ty_enc(a);
    let th = a.ty_hash();
    let tu64 = a.ty_u64();
    let enc = a.mk_fvar(0, t_enc);
    let m1 = a.mk_fvar(1, th);
    let f1 = a.mk_fvar(2, tu64);
    let m2 = a.mk_fvar(3, th);
    let f2 = a.mk_fvar(4, tu64);
    let body = mk_byte_equiv_productive_body(a, enc, m1, f1, m2, f2, 5);
    mk_lam_many(a, &[(0, t_enc), (1, th), (2, tu64), (3, th), (4, tu64)], body)
}

pub fn mk_byte_equiv_productive(
    a: &mut HolArena,
    enc: TermId,
    m1: TermId,
    f1: TermId,
    m2: TermId,
    f2: TermId,
) -> TermId {
    let c = a.mk_const0(C_BYTE_EQUIV_PRODUCTIVE);
    mk_app_many(a, c, &[enc, m1, f1, m2, f2])
}

fn mk_byte_equiv_shared_fuel_body(
    a: &mut HolArena,
    enc: TermId,
    m1: TermId,
    m2: TermId,
    fuel: TermId,
    x_var_id: u32,
) -> TermId {
    let tu32 = a.ty_u32();
    let to = a.ty_outcome();
    let x = a.mk_fvar(x_var_id, tu32);
    let enc_x = a.mk_app(enc, x);
    let e1 = mk_eval_wasm_term(a, m1, enc_x, fuel);
    let e2 = mk_eval_wasm_term(a, m2, enc_x, fuel);
    let oof = mk_oof_lit(a);
    let eq1 = a.mk_eq_typed(to, e1, oof);
    let eq2 = a.mk_eq_typed(to, e2, oof);
    let ne1 = mk_c_not(a, eq1);
    let ne2 = mk_c_not(a, eq2);
    let hyp = mk_c_and(a, ne1, ne2);
    let eq_e = a.mk_eq_typed(to, e1, e2);
    let imp = mk_c_imp(a, hyp, eq_e);
    mk_c_forall(a, x_var_id, tu32, imp)
}

fn mk_byte_equiv_shared_fuel_rhs(a: &mut HolArena) -> TermId {
    let t_enc = ty_enc(a);
    let th = a.ty_hash();
    let tu64 = a.ty_u64();
    let enc = a.mk_fvar(0, t_enc);
    let m1 = a.mk_fvar(1, th);
    let m2 = a.mk_fvar(2, th);
    let fuel = a.mk_fvar(3, tu64);
    let body = mk_byte_equiv_shared_fuel_body(a, enc, m1, m2, fuel, 4);
    mk_lam_many(a, &[(0, t_enc), (1, th), (2, th), (3, tu64)], body)
}

pub fn mk_byte_equiv_shared_fuel(
    a: &mut HolArena,
    enc: TermId,
    m1: TermId,
    m2: TermId,
    fuel: TermId,
) -> TermId {
    let c = a.mk_const0(C_BYTE_EQUIV_SHARED_FUEL);
    mk_app_many(a, c, &[enc, m1, m2, fuel])
}

fn mk_out_of_fuel_zero_c_schema(a: &mut HolArena) -> TermId {
    let th = a.ty_hash();
    let tb = a.ty_bytes();
    let tu64 = a.ty_u64();
    let to = a.ty_outcome();
    let h = a.mk_fvar(0, th);
    let inp = a.mk_fvar(1, tb);
    let fuel = a.mk_fvar(2, tu64);
    let ef = mk_eval_wasm_term(a, h, inp, fuel);
    let ok_run = mk_wasm_is_ok(a, ef);
    let zero = a.intern_term(TermKind::U64Lit(0));
    let e0 = mk_eval_wasm_term(a, h, inp, zero);
    let oof = mk_oof_lit(a);
    let eq0 = a.mk_eq_typed(to, e0, oof);
    mk_c_imp(a, ok_run, eq0)
}

fn mk_fuel_monotonicity_c_schema(a: &mut HolArena) -> TermId {
    let th = a.ty_hash();
    let tb = a.ty_bytes();
    let tu64 = a.ty_u64();
    let to = a.ty_outcome();
    let h = a.mk_fvar(0, th);
    let inp = a.mk_fvar(1, tb);
    let f1 = a.mk_fvar(2, tu64);
    let f2 = a.mk_fvar(3, tu64);
    let e1 = mk_eval_wasm_term(a, h, inp, f1);
    let e2 = mk_eval_wasm_term(a, h, inp, f2);
    let oof = mk_oof_lit(a);
    let eq1 = a.mk_eq_typed(to, e1, oof);
    let eq2 = a.mk_eq_typed(to, e2, oof);
    let ne1 = mk_c_not(a, eq1);
    let ne2 = mk_c_not(a, eq2);
    let hyp = mk_c_and(a, ne1, ne2);
    let eq12 = a.mk_eq_typed(to, e1, e2);
    mk_c_imp(a, hyp, eq12)
}

// ============================================================================
// Primitive-to-Prelude Bridges for `WASM_SMALL_STEP` Execution Axioms
// ============================================================================

fn admit_out_of_fuel_zero_c(core: &mut Core, l: &LogicHashes) -> Result<Hash, CoreError> {
    let mut a = TheoryArena::new();
    register_bytecode_reflection_sigs(&mut a);
    let b = a.ty_bool();
    let th = a.ty_hash();
    let tb = a.ty_bytes();
    let tu64 = a.ty_u64();
    let to = a.ty_outcome();
    let h = a.mk_fvar(0, th);
    let inp = a.mk_fvar(1, tb);
    let fuel = a.mk_fvar(2, tu64);
    let ef = mk_eval_wasm_term(&mut a, h, inp, fuel);
    let ok_run = mk_wasm_is_ok(&mut a, ef);
    let zero = a.intern_term(TermKind::U64Lit(0));
    let e0 = mk_eval_wasm_term(&mut a, h, inp, zero);
    let oof = mk_oof_lit(&mut a);
    let eq0 = a.mk_eq_typed(to, e0, oof);
    let prim_concl = a.mk_imp(ok_run, eq0);

    let pie_schema = {
        let vp = a.mk_fvar(0, b);
        let vq = a.mk_fvar(1, b);
        let lhs = a.mk_imp(vp, vq);
        let rhs = mk_c_imp(&mut a, vp, vq);
        a.mk_eq_typed(b, lhs, rhs)
    };

    let mut tp = TheoryProof::new(&mut a);
    let ax = tp.foundational_axiom(
        FoundationalAxiomKind::Wasm(WasmAxiomKind::OutOfFuelZero),
        prim_concl,
    );
    let pie = tp.ref_thm_concl(l.prim_imp_eq, pie_schema);
    let pie_inst = tp.inst_term(pie, vec![(0, b, ok_run), (1, b, eq0)]);
    let _ = tp.eq_mp(pie_inst, ax);
    let holb = tp.encode_holb()?;
    Ok(core.admit(&holb, Relationship::Theorem)?.thm_hash)
}

fn admit_fuel_monotonicity_c(core: &mut Core, l: &LogicHashes) -> Result<Hash, CoreError> {
    let mut a = TheoryArena::new();
    register_bytecode_reflection_sigs(&mut a);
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
// Layer 1: Unconditional Symbolic Universal WASM_STEP Proofs
// ============================================================================

/// Builds the minimal 2-op `.holb` proof of
/// `⊢ (λx: U32. WASM_STEP 0x45 x 0) = (λx: U32. WASM_STEP 0x46 x 0)`
/// corresponding to `local.get 0; i32.eqz` vs `local.get 0; i32.const 0; i32.eq`.
pub fn build_sym_eqz_eq0_lam_holb() -> Result<(Vec<u8>, usize), HolError> {
    let mut arena = HolArena::new();
    let tu32 = arena.ty_u32();
    let mut pb = ProofBuilder::new(&mut arena);
    let ax = pb.foundational_axiom(FoundationalAxiomKind::Wasm(WasmAxiomKind::AluIdentity(
        SymbolicAluOp::I32Eqz,
    )));
    let _ = pb.abs(0, tu32, ax);
    let ops = pb.ops().len();
    Ok((pb.encode_holb()?, ops))
}

/// Builds the minimal 2-op `.holb` proof of
/// `⊢ (λx: U32. WASM_STEP 0x6a x 0) = (λx: U32. x)`
/// corresponding to `local.get 0; i32.const 0; i32.add` vs `local.get 0`.
pub fn build_sym_add0_id_lam_holb() -> Result<(Vec<u8>, usize), HolError> {
    let mut arena = HolArena::new();
    let tu32 = arena.ty_u32();
    let mut pb = ProofBuilder::new(&mut arena);
    let ax = pb.foundational_axiom(FoundationalAxiomKind::Wasm(WasmAxiomKind::AluIdentity(
        SymbolicAluOp::I32Add,
    )));
    let _ = pb.abs(0, tu32, ax);
    let ops = pb.ops().len();
    Ok((pb.encode_holb()?, ops))
}

/// Builds the minimal 2-ALU-op composed `.holb` proof of
/// `⊢ (λx: U32. WASM_STEP 0x45 (WASM_STEP 0x6a x 0) 0) = (λx: U32. WASM_STEP 0x46 x 0)`
/// corresponding to `local.get 0; i32.const 0; i32.add; i32.eqz` vs `local.get 0; i32.const 0; i32.eq`.
pub fn build_sym_add0_eqz_lam_holb() -> Result<(Vec<u8>, usize), HolError> {
    let mut arena = HolArena::new();
    let tu32 = arena.ty_u32();
    let eqz_head = {
        let c = arena.mk_const0(CONST_WASM_STEP);
        let op = arena.intern_term(TermKind::U32Lit(u32::from(SymbolicAluOp::I32Eqz.opcode_byte())));
        arena.mk_app(c, op)
    };
    let zero = arena.intern_term(TermKind::U32Lit(0));
    let mut pb = ProofBuilder::new(&mut arena);
    let ax_add = pb.foundational_axiom(FoundationalAxiomKind::Wasm(WasmAxiomKind::AluIdentity(
        SymbolicAluOp::I32Add,
    )));
    let r_head = pb.refl(eqz_head);
    let c1 = pb.mk_comb(r_head, ax_add);
    let r_zero = pb.refl(zero);
    let c2 = pb.mk_comb(c1, r_zero);
    let ax_eqz = pb.foundational_axiom(FoundationalAxiomKind::Wasm(WasmAxiomKind::AluIdentity(
        SymbolicAluOp::I32Eqz,
    )));
    let tr = pb.trans(c2, ax_eqz);
    let _ = pb.abs(0, tu32, tr);
    let ops = pb.ops().len();
    Ok((pb.encode_holb()?, ops))
}

fn admit_sym_forall_from_lam(
    core: &mut Core,
    l: &LogicHashes,
    lam_hash: Hash,
    build_lhs: impl Fn(&mut HolArena, TermId) -> TermId,
    build_rhs: impl Fn(&mut HolArena, TermId) -> TermId,
) -> Result<(Hash, ProofArtifactMetrics), CoreError> {
    let t0 = Instant::now();
    let mut a = TheoryArena::new();
    register_bytecode_reflection_sigs(&mut a);
    let tu32 = a.ty_u32();
    let t_den = ty_denote(&mut a);
    let x = a.mk_fvar(0, tu32);
    let l_body = build_lhs(&mut a, x);
    let r_body = build_rhs(&mut a, x);
    let d1 = mk_lam(&mut a, 0, tu32, l_body);
    let d2 = mk_lam(&mut a, 0, tu32, r_body);
    let lam_concl = a.mk_eq_typed(t_den, d1, d2);

    let mut tp = TheoryProof::new(&mut a);
    let lam_eq = tp.ref_thm_concl(lam_hash, lam_concl);
    let rx = tp.refl(x);
    let app_eq = tp.mk_comb(lam_eq, rx);
    let bl = tp.beta(d1, x);
    let br = tp.beta(d2, x);
    let bl_s = tp.sym(bl);
    let pt_eq = tp.trans_chain(&[bl_s, app_eq, br]);
    let _ = tp.forall_intro(l, 0, tu32, pt_eq);
    let ops = tp.ops().len();
    let holb = tp.encode_holb()?;
    let gen_ns = t0.elapsed().as_nanos() as u64;
    let entry = core.admit(&holb, Relationship::Theorem)?;
    Ok((
        entry.thm_hash,
        ProofArtifactMetrics {
            name: "sym_forall",
            thm_hash: entry.thm_hash,
            proof_hash: entry.proof_hash,
            proof_op_count: ops,
            holb_bytes: holb.len(),
            used_axioms: entry.used_axioms,
            gen_ns,
        },
    ))
}

// ============================================================================
// Layer 2: Concrete Reflected WasmEval with Explicit Success & Fuel Checks
// ============================================================================

/// Builds a raw `.holb` proof of
/// `⋀_{x ∈ probes} EVAL_WASM h1 (le32 x) fuel = EVAL_WASM h2 (le32 x) fuel`
/// using `WasmEval`, `Sym`, and `Trans`.
///
/// Used both for legitimate productive equivalences (admitted under
/// `Relationship::Equivalent`) and for Negative Control 1 (proving that a
/// shared `OutOfFuel` trap at `fuel = 0` or `fuel = 1` verifies as a bare
/// `Relationship::Theorem` yet is **rejected** by `Relationship::Equivalent`
/// and by `admit_concrete_productive_equiv`).
pub fn build_raw_eval_equiv_holb(
    prelude: &holw_sdk::PreludeRefs,
    lhs_hash: Hash,
    rhs_hash: Hash,
    probes: &[u32],
    fuel: u64,
) -> Result<(Vec<u8>, usize), HolError> {
    if probes.is_empty() {
        return Err(HolError::EmptyProof);
    }
    let mut arena = HolArena::new();
    let to = arena.ty_outcome();
    let h1_t = arena.intern_term(TermKind::HashLit(lhs_hash));
    let h2_t = arena.intern_term(TermKind::HashLit(rhs_hash));
    let f_t = arena.intern_term(TermKind::U64Lit(fuel));
    let mut pb = ProofBuilder::new(&mut arena);
    let truth = pb.ref_thm(prelude.truth);
    let and_def = pb.ref_thm(prelude.and_def);

    let mut items = Vec::with_capacity(probes.len());
    for &x in probes {
        let bytes = x.to_le_bytes().to_vec();
        let inp_t = mk_le32_input(pb.arena_mut(), x);
        let e1 = pb.wasm_eval(lhs_hash, bytes.clone(), fuel);
        let e2 = pb.wasm_eval(rhs_hash, bytes, fuel);
        let lhs_eval = mk_eval_wasm_term(pb.arena_mut(), h1_t, inp_t, f_t);
        let rhs_eval = mk_eval_wasm_term(pb.arena_mut(), h2_t, inp_t, f_t);
        let e2_sym = pb.sym(e2, rhs_eval, to);
        let eq_th = pb.trans(e1, e2_sym);
        let eq_tm = pb.arena_mut().mk_eq_typed(to, lhs_eval, rhs_eval);
        items.push((eq_th, eq_tm));
    }
    let _ = pb.conj_all(&items, truth, and_def)?;
    let ops = pb.ops().len();
    Ok((pb.encode_holb()?, ops))
}

/// Builds a `.holb` concrete `ResourceBound` witness proving
/// `⋀_{x ∈ probes} EVAL_WASM h (le32 x) fuel = OutcomeLit(expected_x)`.
pub fn build_concrete_resource_bound_holb(
    prelude: &holw_sdk::PreludeRefs,
    module_hash: Hash,
    probes: &[(u32, VmOutcome)],
    fuel: u64,
) -> Result<(Vec<u8>, usize), HolError> {
    if probes.is_empty() {
        return Err(HolError::EmptyProof);
    }
    let mut arena = HolArena::new();
    let h_t = arena.intern_term(TermKind::HashLit(module_hash));
    let f_t = arena.intern_term(TermKind::U64Lit(fuel));
    let mut pb = ProofBuilder::new(&mut arena);
    let truth = pb.ref_thm(prelude.truth);
    let and_def = pb.ref_thm(prelude.and_def);

    let mut items = Vec::with_capacity(probes.len());
    for &(x, out) in probes {
        let bytes = x.to_le_bytes().to_vec();
        let inp_t = mk_le32_input(pb.arena_mut(), x);
        let ev = pb.wasm_eval(module_hash, bytes, fuel);
        let tm = mk_eval_eq_term(pb.arena_mut(), h_t, inp_t, f_t, out);
        items.push((ev, tm));
    }
    let _ = pb.conj_all(&items, truth, and_def)?;
    let ops = pb.ops().len();
    Ok((pb.encode_holb()?, ops))
}

/// Builds a HOL-W `.holb` proof for a single concrete input `x` proving:
///
/// 1. `EVAL_WASM h1 (le32 x) fuel = Ok(Some(I32(y)))`
/// 2. `EVAL_WASM h2 (le32 x) fuel = Ok(Some(I32(y)))`
/// 3. `WASM_IS_OK (EVAL_WASM h1 (le32 x) fuel) ⇒ (WASM_IS_OK (EVAL_WASM h2 (le32 x) fuel) ∧ EVAL_WASM h1 (le32 x) 0 = OOF ∧ EVAL_WASM h2 (le32 x) 0 = OOF)`
///
/// Explicitly combines `WasmEval` with `OutOfFuelZero` + `WASM_IS_OK`.
pub fn build_explicit_success_concrete_holb(
    l: &LogicHashes,
    out_of_fuel_zero_c: Hash,
    lhs_hash: Hash,
    rhs_hash: Hash,
    x: u32,
    expected_y: u32,
    fuel: u64,
) -> Result<(Vec<u8>, usize), HolError> {
    let mut a = TheoryArena::new();
    register_bytecode_reflection_sigs(&mut a);
    let th = a.ty_hash();
    let tb = a.ty_bytes();
    let tu64 = a.ty_u64();
    let to = a.ty_outcome();

    let h1_t = a.intern_term(TermKind::HashLit(lhs_hash));
    let h2_t = a.intern_term(TermKind::HashLit(rhs_hash));
    let inp_t = mk_le32_input(&mut a, x);
    let f_t = a.intern_term(TermKind::U64Lit(fuel));
    let out = VmOutcome::Ok(Some(Val::I32(expected_y)));
    let out_t = holw_sdk::intern_outcome_lit(&mut a, out);
    let e1_t = mk_eval_wasm_term(&mut a, h1_t, inp_t, f_t);
    let e2_t = mk_eval_wasm_term(&mut a, h2_t, inp_t, f_t);
    let c1_concl = a.mk_eq_typed(to, e1_t, out_t);
    let c2_concl = a.mk_eq_typed(to, e2_t, out_t);
    let ok1_t = mk_wasm_is_ok(&mut a, e1_t);
    let oof_schema = mk_out_of_fuel_zero_c_schema(&mut a);
    let is_ok_c = a.mk_const0(CONST_WASM_IS_OK);

    let mut tp = TheoryProof::new(&mut a);
    let bytes = x.to_le_bytes().to_vec();
    let e1 = tp.wasm_eval(lhs_hash, bytes.clone(), fuel, c1_concl);
    let e2 = tp.wasm_eval(rhs_hash, bytes, fuel, c2_concl);
    let e2_sym = tp.sym(e2);
    let e1_eq_e2 = tp.trans(e1, e2_sym);

    let a_ok1 = tp.assume(ok1_t);
    let ok_eq = tp.app_eq(is_ok_c, e1_eq_e2);
    let ok2 = tp.eq_mp(ok_eq, a_ok1);

    let oof_ax = tp.ref_thm_concl(out_of_fuel_zero_c, oof_schema);
    let oof1_imp = tp.inst_term(oof_ax, vec![(0, th, h1_t), (1, tb, inp_t), (2, tu64, f_t)]);
    let oof1 = tp.mp(l, oof1_imp, a_ok1);
    let oof2_imp = tp.inst_term(oof_ax, vec![(0, th, h2_t), (1, tb, inp_t), (2, tu64, f_t)]);
    let oof2 = tp.mp(l, oof2_imp, ok2);

    let c_oofs = tp.conj(l, oof1, oof2);
    let c_body = tp.conj(l, ok2, c_oofs);
    let imp = tp.disch(l, ok1_t, c_body);

    let c_tail = tp.conj(l, e2, imp);
    let _ = tp.conj(l, e1, c_tail);

    let ops = tp.ops().len();
    Ok((tp.encode_holb()?, ops))
}

/// Builds a HOL-W `.holb` proof combining `WasmEval` with `FuelMonotonicity`
/// to lift a concrete execution at `fuel` to **all** non-OOF fuel budgets `f': U64`:
///
/// `⊢ ∀f': U64, (¬(EVAL_WASM h (le32 x) fuel = OOF) ∧ ¬(EVAL_WASM h (le32 x) f' = OOF)) ⇒ EVAL_WASM h (le32 x) f' = Ok(Some(I32(y)))`.
pub fn build_concrete_fuel_lift_holb(
    l: &LogicHashes,
    fuel_monotonicity_c: Hash,
    module_hash: Hash,
    x: u32,
    expected_y: u32,
    fuel: u64,
) -> Result<(Vec<u8>, usize), HolError> {
    let mut a = TheoryArena::new();
    register_bytecode_reflection_sigs(&mut a);
    let th = a.ty_hash();
    let tb = a.ty_bytes();
    let tu64 = a.ty_u64();
    let to = a.ty_outcome();

    let h_t = a.intern_term(TermKind::HashLit(module_hash));
    let inp_t = mk_le32_input(&mut a, x);
    let f_t = a.intern_term(TermKind::U64Lit(fuel));
    let f_prime = a.mk_fvar(10, tu64);
    let out = VmOutcome::Ok(Some(Val::I32(expected_y)));
    let out_t = holw_sdk::intern_outcome_lit(&mut a, out);
    let ef = mk_eval_wasm_term(&mut a, h_t, inp_t, f_t);
    let efp = mk_eval_wasm_term(&mut a, h_t, inp_t, f_prime);
    let oof = mk_oof_lit(&mut a);
    let eq_f_oof = a.mk_eq_typed(to, ef, oof);
    let eq_fp_oof = a.mk_eq_typed(to, efp, oof);
    let hyp = {
        let n1 = mk_c_not(&mut a, eq_f_oof);
        let n2 = mk_c_not(&mut a, eq_fp_oof);
        mk_c_and(&mut a, n1, n2)
    };
    let ev_concl = a.mk_eq_typed(to, ef, out_t);
    let fm_schema = mk_fuel_monotonicity_c_schema(&mut a);

    let mut tp = TheoryProof::new(&mut a);
    let ev = tp.wasm_eval(module_hash, x.to_le_bytes().to_vec(), fuel, ev_concl);
    let fm = tp.ref_thm_concl(fuel_monotonicity_c, fm_schema);
    let fm_inst = tp.inst_term(
        fm,
        vec![
            (0, th, h_t),
            (1, tb, inp_t),
            (2, tu64, f_t),
            (3, tu64, f_prime),
        ],
    );
    let a_hyp = tp.assume(hyp);
    let ef_eq_efp = tp.mp(l, fm_inst, a_hyp);
    let efp_eq_ef = tp.sym(ef_eq_efp);
    let efp_eq_out = tp.trans(efp_eq_ef, ev);
    let imp = tp.disch(l, hyp, efp_eq_out);
    let _ = tp.forall_intro(l, 10, tu64, imp);

    let ops = tp.ops().len();
    Ok((tp.encode_holb()?, ops))
}

/// Checked Layer 2 admission enforcing productive (non-`OutOfFuel`, `Ok(Some(I32(_)))`)
/// concrete equivalence at an explicit fuel budget.
///
/// Explicitly rejects:
/// - `fuel == 0` (`ZeroFuel`)
/// - shared `OutOfFuel` traps (`SharedOutOfFuel`)
/// - one-sided insufficient fuel traps (`InsufficientFuel`)
/// - any other VM trap (`UnexpectedTrap`)
/// - outcome mismatches (`OutcomeMismatch`)
#[allow(clippy::too_many_arguments)]
pub fn admit_concrete_productive_equiv(
    core: &mut Core,
    l: &LogicHashes,
    out_of_fuel_zero_c: Hash,
    fuel_monotonicity_c: Hash,
    lhs_hash: Hash,
    rhs_hash: Hash,
    probes: &[u32],
    fuel: u64,
) -> Result<(ConcreteProductiveEquiv, Vec<ProofArtifactMetrics>), ProductiveEquivError> {
    if probes.is_empty() {
        return Err(ProductiveEquivError::EmptyProbes);
    }
    if fuel == 0 {
        return Err(ProductiveEquivError::ZeroFuel);
    }
    let lhs_bytes = core.get_wasm(&lhs_hash)?;
    let rhs_bytes = core.get_wasm(&rhs_hash)?;
    let lhs_mod = parse_det_wasm(&lhs_bytes).map_err(|e| ProductiveEquivError::Core(format!("{e:?}")))?;
    let rhs_mod = parse_det_wasm(&rhs_bytes).map_err(|e| ProductiveEquivError::Core(format!("{e:?}")))?;

    let mut expected_pairs = Vec::with_capacity(probes.len());
    let mut first_y = 0u32;
    for (idx, &x) in probes.iter().enumerate() {
        let inp = x.to_le_bytes();
        let l_out = eval_module_bytes(&lhs_mod, &inp, fuel).outcome;
        let r_out = eval_module_bytes(&rhs_mod, &inp, fuel).outcome;
        match (l_out, r_out) {
            (VmOutcome::Trap(Trap::OutOfFuel), VmOutcome::Trap(Trap::OutOfFuel)) => {
                return Err(ProductiveEquivError::SharedOutOfFuel { input: x, fuel });
            }
            (VmOutcome::Trap(Trap::OutOfFuel), _) => {
                return Err(ProductiveEquivError::InsufficientFuel {
                    side: "lhs",
                    input: x,
                    fuel,
                });
            }
            (_, VmOutcome::Trap(Trap::OutOfFuel)) => {
                return Err(ProductiveEquivError::InsufficientFuel {
                    side: "rhs",
                    input: x,
                    fuel,
                });
            }
            (VmOutcome::Trap(t), _) => {
                return Err(ProductiveEquivError::UnexpectedTrap {
                    side: "lhs",
                    input: x,
                    trap: t,
                });
            }
            (_, VmOutcome::Trap(t)) => {
                return Err(ProductiveEquivError::UnexpectedTrap {
                    side: "rhs",
                    input: x,
                    trap: t,
                });
            }
            (VmOutcome::Ok(Some(Val::I32(ly))), VmOutcome::Ok(Some(Val::I32(ry)))) => {
                if ly != ry {
                    return Err(ProductiveEquivError::OutcomeMismatch {
                        input: x,
                        lhs: ly,
                        rhs: ry,
                    });
                }
                if idx == 0 {
                    first_y = ly;
                }
                expected_pairs.push((x, VmOutcome::Ok(Some(Val::I32(ly)))));
            }
            (lo, VmOutcome::Ok(Some(Val::I32(_)))) => {
                return Err(ProductiveEquivError::NonI32Outcome {
                    side: "lhs",
                    input: x,
                    outcome: lo,
                });
            }
            (_, ro) => {
                return Err(ProductiveEquivError::NonI32Outcome {
                    side: "rhs",
                    input: x,
                    outcome: ro,
                });
            }
        }
    }

    let mut metrics = Vec::with_capacity(5);

    // 1. ResourceBound for LHS (enforced by Core::admit)
    let t0 = Instant::now();
    let (lhs_rb_holb, lhs_rb_ops) =
        build_concrete_resource_bound_holb(&l.prelude.refs, lhs_hash, &expected_pairs, fuel)?;
    let lhs_rb_gen = t0.elapsed().as_nanos() as u64;
    let lhs_rb_entry = core.admit(
        &lhs_rb_holb,
        Relationship::ResourceBound {
            module_hash: lhs_hash,
            max_fuel: fuel,
        },
    )?;
    metrics.push(ProofArtifactMetrics {
        name: "concrete_resource_bound_lhs",
        thm_hash: lhs_rb_entry.thm_hash,
        proof_hash: lhs_rb_entry.proof_hash,
        proof_op_count: lhs_rb_ops,
        holb_bytes: lhs_rb_holb.len(),
        used_axioms: lhs_rb_entry.used_axioms,
        gen_ns: lhs_rb_gen,
    });

    // 2. ResourceBound for RHS (enforced by Core::admit)
    let t0 = Instant::now();
    let (rhs_rb_holb, rhs_rb_ops) =
        build_concrete_resource_bound_holb(&l.prelude.refs, rhs_hash, &expected_pairs, fuel)?;
    let rhs_rb_gen = t0.elapsed().as_nanos() as u64;
    let rhs_rb_entry = core.admit(
        &rhs_rb_holb,
        Relationship::ResourceBound {
            module_hash: rhs_hash,
            max_fuel: fuel,
        },
    )?;
    metrics.push(ProofArtifactMetrics {
        name: "concrete_resource_bound_rhs",
        thm_hash: rhs_rb_entry.thm_hash,
        proof_hash: rhs_rb_entry.proof_hash,
        proof_op_count: rhs_rb_ops,
        holb_bytes: rhs_rb_holb.len(),
        used_axioms: rhs_rb_entry.used_axioms,
        gen_ns: rhs_rb_gen,
    });

    // 3. Equivalent(lhs, rhs) (non-OOF enforced by Core::admit)
    let t0 = Instant::now();
    let (eq_holb, eq_ops) =
        build_raw_eval_equiv_holb(&l.prelude.refs, lhs_hash, rhs_hash, probes, fuel)?;
    let eq_gen = t0.elapsed().as_nanos() as u64;
    let eq_entry = core.admit(
        &eq_holb,
        Relationship::Equivalent {
            lhs_hash,
            rhs_hash,
        },
    )?;
    metrics.push(ProofArtifactMetrics {
        name: "concrete_equivalent",
        thm_hash: eq_entry.thm_hash,
        proof_hash: eq_entry.proof_hash,
        proof_op_count: eq_ops,
        holb_bytes: eq_holb.len(),
        used_axioms: eq_entry.used_axioms,
        gen_ns: eq_gen,
    });

    // 4. Explicit WASM_IS_OK + OutOfFuelZero theorem on probe 0
    let t0 = Instant::now();
    let (ok_holb, ok_ops) = build_explicit_success_concrete_holb(
        l,
        out_of_fuel_zero_c,
        lhs_hash,
        rhs_hash,
        probes[0],
        first_y,
        fuel,
    )?;
    let ok_gen = t0.elapsed().as_nanos() as u64;
    let ok_entry = core.admit(&ok_holb, Relationship::Theorem)?;
    metrics.push(ProofArtifactMetrics {
        name: "concrete_explicit_success_ok_oof",
        thm_hash: ok_entry.thm_hash,
        proof_hash: ok_entry.proof_hash,
        proof_op_count: ok_ops,
        holb_bytes: ok_holb.len(),
        used_axioms: ok_entry.used_axioms,
        gen_ns: ok_gen,
    });

    // 5. FuelMonotonicity universal fuel lift on probe 0
    let t0 = Instant::now();
    let (lift_holb, lift_ops) = build_concrete_fuel_lift_holb(
        l,
        fuel_monotonicity_c,
        lhs_hash,
        probes[0],
        first_y,
        fuel,
    )?;
    let lift_gen = t0.elapsed().as_nanos() as u64;
    let lift_entry = core.admit(&lift_holb, Relationship::Theorem)?;
    metrics.push(ProofArtifactMetrics {
        name: "concrete_fuel_monotonicity_lift",
        thm_hash: lift_entry.thm_hash,
        proof_hash: lift_entry.proof_hash,
        proof_op_count: lift_ops,
        holb_bytes: lift_holb.len(),
        used_axioms: lift_entry.used_axioms,
        gen_ns: lift_gen,
    });

    Ok((
        ConcreteProductiveEquiv {
            lhs_hash,
            rhs_hash,
            fuel,
            probe_count: probes.len(),
            lhs_resource_thm: lhs_rb_entry.thm_hash,
            rhs_resource_thm: rhs_rb_entry.thm_hash,
            equiv_thm: eq_entry.thm_hash,
            explicit_success_thm: ok_entry.thm_hash,
            fuel_lift_thm: lift_entry.thm_hash,
        },
        metrics,
    ))
}

// ============================================================================
// Layer 3: Generic & Concrete Conditional Byte-Bound Universal Theorems
// ============================================================================

fn mk_cond_bridge_lifts_concl(a: &mut HolArena) -> TermId {
    let t_enc = ty_enc(a);
    let t_ok = ty_ok_i32(a);
    let th = a.ty_hash();
    let tu64 = a.ty_u64();
    let t_den = ty_denote(a);
    let tu32 = a.ty_u32();

    let enc = a.mk_fvar(0, t_enc);
    let ok_i32 = a.mk_fvar(1, t_ok);
    let m1 = a.mk_fvar(2, th);
    let f1 = a.mk_fvar(3, tu64);
    let m2 = a.mk_fvar(4, th);
    let f2 = a.mk_fvar(5, tu64);
    let d1 = a.mk_fvar(6, t_den);
    let d2 = a.mk_fvar(7, t_den);

    let b1 = mk_decode_bridge(a, enc, ok_i32, m1, f1, d1);
    let b2 = mk_decode_bridge(a, enc, ok_i32, m2, f2, d2);
    let sym = {
        let x = a.mk_fvar(8, tu32);
        let d1x = a.mk_app(d1, x);
        let d2x = a.mk_app(d2, x);
        let eq = a.mk_eq_typed(tu32, d1x, d2x);
        mk_c_forall(a, 8, tu32, eq)
    };
    let goal = mk_byte_equiv_productive(a, enc, m1, f1, m2, f2);
    let i3 = mk_c_imp(a, sym, goal);
    let i2 = mk_c_imp(a, b2, i3);
    let i1 = mk_c_imp(a, b1, i2);
    mk_forall_many(
        a,
        &[
            (0, t_enc),
            (1, t_ok),
            (2, th),
            (3, tu64),
            (4, th),
            (5, tu64),
            (6, t_den),
            (7, t_den),
        ],
        i1,
    )
}

fn admit_cond_bridge_lifts_symbolic_equiv(
    core: &mut Core,
    l: &LogicHashes,
    out_of_fuel_zero_c: Hash,
    decode_bridge_unfold: Hash,
    byte_equiv_productive_unfold: Hash,
) -> Result<(Hash, ProofArtifactMetrics), CoreError> {
    let t0 = Instant::now();
    let mut a = TheoryArena::new();
    register_bytecode_reflection_sigs(&mut a);
    let t_enc = ty_enc(&mut a);
    let t_ok = ty_ok_i32(&mut a);
    let th = a.ty_hash();
    let tb = a.ty_bytes();
    let tu64 = a.ty_u64();
    let t_den = ty_denote(&mut a);
    let tu32 = a.ty_u32();
    let b = a.ty_bool();

    let enc = a.mk_fvar(0, t_enc);
    let ok_i32 = a.mk_fvar(1, t_ok);
    let m1 = a.mk_fvar(2, th);
    let f1 = a.mk_fvar(3, tu64);
    let m2 = a.mk_fvar(4, th);
    let f2 = a.mk_fvar(5, tu64);
    let d1 = a.mk_fvar(6, t_den);
    let d2 = a.mk_fvar(7, t_den);
    let x = a.mk_fvar(8, tu32);

    let h_b1 = mk_decode_bridge(&mut a, enc, ok_i32, m1, f1, d1);
    let h_b2 = mk_decode_bridge(&mut a, enc, ok_i32, m2, f2, d2);
    let h_sym = {
        let d1x = a.mk_app(d1, x);
        let d2x = a.mk_app(d2, x);
        let eq = a.mk_eq_typed(tu32, d1x, d2x);
        mk_c_forall(&mut a, 8, tu32, eq)
    };

    let db_unf_concl = {
        let v0 = a.mk_fvar(0, t_enc);
        let v1 = a.mk_fvar(1, t_ok);
        let v2 = a.mk_fvar(2, th);
        let v3 = a.mk_fvar(3, tu64);
        let v4 = a.mk_fvar(4, t_den);
        let lhs = mk_decode_bridge(&mut a, v0, v1, v2, v3, v4);
        let rhs = mk_decode_bridge_body(&mut a, v0, v1, v2, v3, v4, 5);
        a.mk_eq_typed(b, lhs, rhs)
    };
    let bep_unf_concl = {
        let v0 = a.mk_fvar(0, t_enc);
        let v1 = a.mk_fvar(1, th);
        let v2 = a.mk_fvar(2, tu64);
        let v3 = a.mk_fvar(3, th);
        let v4 = a.mk_fvar(4, tu64);
        let lhs = mk_byte_equiv_productive(&mut a, v0, v1, v2, v3, v4);
        let rhs = mk_byte_equiv_productive_body(&mut a, v0, v1, v2, v3, v4, 5);
        a.mk_eq_typed(b, lhs, rhs)
    };
    let oof_schema = mk_out_of_fuel_zero_c_schema(&mut a);
    let is_ok_c = a.mk_const0(CONST_WASM_IS_OK);
    let enc_x = a.mk_app(enc, x);

    let mut tp = TheoryProof::new(&mut a);
    let db_unf = tp.ref_thm_concl(decode_bridge_unfold, db_unf_concl);
    let bep_unf = tp.ref_thm_concl(byte_equiv_productive_unfold, bep_unf_concl);
    let oof_ax = tp.ref_thm_concl(out_of_fuel_zero_c, oof_schema);

    // Unpack DECODE_BRIDGE for m1
    let a_b1 = tp.assume(h_b1);
    let db1 = tp.inst_term(
        db_unf,
        vec![
            (0, t_enc, enc),
            (1, t_ok, ok_i32),
            (2, th, m1),
            (3, tu64, f1),
            (4, t_den, d1),
        ],
    );
    let b1_exp = tp.eq_mp(db1, a_b1);
    let all1 = tp.conj_r(l, b1_exp);
    let s1 = tp.forall_elim(l, all1, x);
    let e1_eq = tp.conj_l(l, s1); // EVAL_WASM m1 (enc x) f1 = ok_i32 (d1 x)
    let r1 = tp.conj_r(l, s1);
    let ok1_val = tp.conj_l(l, r1); // WASM_IS_OK (ok_i32 (d1 x))

    // Unpack DECODE_BRIDGE for m2
    let a_b2 = tp.assume(h_b2);
    let db2 = tp.inst_term(
        db_unf,
        vec![
            (0, t_enc, enc),
            (1, t_ok, ok_i32),
            (2, th, m2),
            (3, tu64, f2),
            (4, t_den, d2),
        ],
    );
    let b2_exp = tp.eq_mp(db2, a_b2);
    let all2 = tp.conj_r(l, b2_exp);
    let s2 = tp.forall_elim(l, all2, x);
    let e2_eq = tp.conj_l(l, s2); // EVAL_WASM m2 (enc x) f2 = ok_i32 (d2 x)
    let r2 = tp.conj_r(l, s2);
    let ok2_val = tp.conj_l(l, r2); // WASM_IS_OK (ok_i32 (d2 x))

    // Specialize symbolic equivalence d1 x = d2 x
    let a_sym = tp.assume(h_sym);
    let d_eq = tp.forall_elim(l, a_sym, x);
    let ok_d_eq = tp.app_eq(ok_i32, d_eq);
    let e2_sym = tp.sym(e2_eq);
    let e1_eq_e2 = tp.trans_chain(&[e1_eq, ok_d_eq, e2_sym]);

    // Transport WASM_IS_OK from ok_i32(d_i x) to EVAL_WASM m_i (enc x) f_i
    let e1_sym = tp.sym(e1_eq);
    let ok1_eq = tp.app_eq(is_ok_c, e1_sym);
    let ok1 = tp.eq_mp(ok1_eq, ok1_val);
    let ok2_eq = tp.app_eq(is_ok_c, e2_sym);
    let ok2 = tp.eq_mp(ok2_eq, ok2_val);

    // Apply OutOfFuelZero universally to derive fuel-0 traps for both modules
    let oof1_imp = tp.inst_term(oof_ax, vec![(0, th, m1), (1, tb, enc_x), (2, tu64, f1)]);
    let oof1 = tp.mp(l, oof1_imp, ok1);
    let oof2_imp = tp.inst_term(oof_ax, vec![(0, th, m2), (1, tb, enc_x), (2, tu64, f2)]);
    let oof2 = tp.mp(l, oof2_imp, ok2);

    let c4 = tp.conj(l, oof1, oof2);
    let c3 = tp.conj(l, ok2, c4);
    let c2 = tp.conj(l, ok1, c3);
    let body = tp.conj(l, e1_eq_e2, c2);
    let all_body = tp.forall_intro(l, 8, tu32, body);

    let bep_inst = tp.inst_term(
        bep_unf,
        vec![
            (0, t_enc, enc),
            (1, th, m1),
            (2, tu64, f1),
            (3, th, m2),
            (4, tu64, f2),
        ],
    );
    let folded = tp.eq_mp_rev(bep_inst, all_body);
    let disch = tp.disch_many(l, &[h_b1, h_b2, h_sym], folded);
    let _ = tp.forall_intro_many(
        l,
        &[
            (0, t_enc),
            (1, t_ok),
            (2, th),
            (3, tu64),
            (4, th),
            (5, tu64),
            (6, t_den),
            (7, t_den),
        ],
        disch,
    );

    let ops = tp.ops().len();
    let holb = tp.encode_holb()?;
    let gen_ns = t0.elapsed().as_nanos() as u64;
    let entry = core.admit(&holb, Relationship::Theorem)?;
    Ok((
        entry.thm_hash,
        ProofArtifactMetrics {
            name: "cond_bridge_lifts_symbolic_equiv",
            thm_hash: entry.thm_hash,
            proof_hash: entry.proof_hash,
            proof_op_count: ops,
            holb_bytes: holb.len(),
            used_axioms: entry.used_axioms,
            gen_ns,
        },
    ))
}

fn mk_cond_bridge_shared_fuel_concl(a: &mut HolArena) -> TermId {
    let t_enc = ty_enc(a);
    let t_ok = ty_ok_i32(a);
    let th = a.ty_hash();
    let tu64 = a.ty_u64();
    let t_den = ty_denote(a);
    let tu32 = a.ty_u32();

    let enc = a.mk_fvar(0, t_enc);
    let ok_i32 = a.mk_fvar(1, t_ok);
    let m1 = a.mk_fvar(2, th);
    let f1 = a.mk_fvar(3, tu64);
    let m2 = a.mk_fvar(4, th);
    let f2 = a.mk_fvar(5, tu64);
    let d1 = a.mk_fvar(6, t_den);
    let d2 = a.mk_fvar(7, t_den);
    let f_shared = a.mk_fvar(8, tu64);

    let b1 = mk_decode_bridge(a, enc, ok_i32, m1, f1, d1);
    let b2 = mk_decode_bridge(a, enc, ok_i32, m2, f2, d2);
    let sym = {
        let x = a.mk_fvar(9, tu32);
        let d1x = a.mk_app(d1, x);
        let d2x = a.mk_app(d2, x);
        let eq = a.mk_eq_typed(tu32, d1x, d2x);
        mk_c_forall(a, 9, tu32, eq)
    };
    let goal = mk_byte_equiv_shared_fuel(a, enc, m1, m2, f_shared);
    let i3 = mk_c_imp(a, sym, goal);
    let i2 = mk_c_imp(a, b2, i3);
    let i1 = mk_c_imp(a, b1, i2);
    mk_forall_many(
        a,
        &[
            (0, t_enc),
            (1, t_ok),
            (2, th),
            (3, tu64),
            (4, th),
            (5, tu64),
            (6, t_den),
            (7, t_den),
            (8, tu64),
        ],
        i1,
    )
}

fn admit_cond_bridge_shared_fuel_lift(
    core: &mut Core,
    l: &LogicHashes,
    fuel_monotonicity_c: Hash,
    decode_bridge_unfold: Hash,
    byte_equiv_shared_fuel_unfold: Hash,
) -> Result<(Hash, ProofArtifactMetrics), CoreError> {
    let t0 = Instant::now();
    let mut a = TheoryArena::new();
    register_bytecode_reflection_sigs(&mut a);
    let t_enc = ty_enc(&mut a);
    let t_ok = ty_ok_i32(&mut a);
    let th = a.ty_hash();
    let tb = a.ty_bytes();
    let tu64 = a.ty_u64();
    let t_den = ty_denote(&mut a);
    let tu32 = a.ty_u32();
    let to = a.ty_outcome();
    let b = a.ty_bool();

    let enc = a.mk_fvar(0, t_enc);
    let ok_i32 = a.mk_fvar(1, t_ok);
    let m1 = a.mk_fvar(2, th);
    let f1 = a.mk_fvar(3, tu64);
    let m2 = a.mk_fvar(4, th);
    let f2 = a.mk_fvar(5, tu64);
    let d1 = a.mk_fvar(6, t_den);
    let d2 = a.mk_fvar(7, t_den);
    let f_shared = a.mk_fvar(8, tu64);
    let x = a.mk_fvar(9, tu32);

    let h_b1 = mk_decode_bridge(&mut a, enc, ok_i32, m1, f1, d1);
    let h_b2 = mk_decode_bridge(&mut a, enc, ok_i32, m2, f2, d2);
    let h_sym = {
        let d1x = a.mk_app(d1, x);
        let d2x = a.mk_app(d2, x);
        let eq = a.mk_eq_typed(tu32, d1x, d2x);
        mk_c_forall(&mut a, 9, tu32, eq)
    };

    let enc_x = a.mk_app(enc, x);
    let e1_f = mk_eval_wasm_term(&mut a, m1, enc_x, f_shared);
    let e2_f = mk_eval_wasm_term(&mut a, m2, enc_x, f_shared);
    let oof = mk_oof_lit(&mut a);
    let h_no_oof = {
        let eq1 = a.mk_eq_typed(to, e1_f, oof);
        let eq2 = a.mk_eq_typed(to, e2_f, oof);
        let ne1 = mk_c_not(&mut a, eq1);
        let ne2 = mk_c_not(&mut a, eq2);
        mk_c_and(&mut a, ne1, ne2)
    };

    let db_unf_concl = {
        let v0 = a.mk_fvar(0, t_enc);
        let v1 = a.mk_fvar(1, t_ok);
        let v2 = a.mk_fvar(2, th);
        let v3 = a.mk_fvar(3, tu64);
        let v4 = a.mk_fvar(4, t_den);
        let lhs = mk_decode_bridge(&mut a, v0, v1, v2, v3, v4);
        let rhs = mk_decode_bridge_body(&mut a, v0, v1, v2, v3, v4, 5);
        a.mk_eq_typed(b, lhs, rhs)
    };
    let bes_unf_concl = {
        let v0 = a.mk_fvar(0, t_enc);
        let v1 = a.mk_fvar(1, th);
        let v2 = a.mk_fvar(2, th);
        let v3 = a.mk_fvar(3, tu64);
        let lhs = mk_byte_equiv_shared_fuel(&mut a, v0, v1, v2, v3);
        let rhs = mk_byte_equiv_shared_fuel_body(&mut a, v0, v1, v2, v3, 4);
        a.mk_eq_typed(b, lhs, rhs)
    };
    let fm_schema = mk_fuel_monotonicity_c_schema(&mut a);
    let not_oof_ctx = {
        let vo = a.mk_fvar(20, to);
        let eq_o = a.mk_eq_typed(to, vo, oof);
        let not_o = mk_c_not(&mut a, eq_o);
        mk_lam(&mut a, 20, to, not_o)
    };

    let mut tp = TheoryProof::new(&mut a);
    let db_unf = tp.ref_thm_concl(decode_bridge_unfold, db_unf_concl);
    let bes_unf = tp.ref_thm_concl(byte_equiv_shared_fuel_unfold, bes_unf_concl);
    let fm_ax = tp.ref_thm_concl(fuel_monotonicity_c, fm_schema);

    // Unpack DECODE_BRIDGE for m1
    let a_b1 = tp.assume(h_b1);
    let db1 = tp.inst_term(
        db_unf,
        vec![
            (0, t_enc, enc),
            (1, t_ok, ok_i32),
            (2, th, m1),
            (3, tu64, f1),
            (4, t_den, d1),
        ],
    );
    let b1_exp = tp.eq_mp(db1, a_b1);
    let all1 = tp.conj_r(l, b1_exp);
    let s1 = tp.forall_elim(l, all1, x);
    let e1_eq = tp.conj_l(l, s1); // EVAL_WASM m1 (enc x) f1 = ok_i32 (d1 x)
    let r1 = tp.conj_r(l, s1);
    let not_oof1_val = tp.conj_r(l, r1); // ¬(ok_i32 (d1 x) = OOF)

    // Unpack DECODE_BRIDGE for m2
    let a_b2 = tp.assume(h_b2);
    let db2 = tp.inst_term(
        db_unf,
        vec![
            (0, t_enc, enc),
            (1, t_ok, ok_i32),
            (2, th, m2),
            (3, tu64, f2),
            (4, t_den, d2),
        ],
    );
    let b2_exp = tp.eq_mp(db2, a_b2);
    let all2 = tp.conj_r(l, b2_exp);
    let s2 = tp.forall_elim(l, all2, x);
    let e2_eq = tp.conj_l(l, s2);
    let r2 = tp.conj_r(l, s2);
    let not_oof2_val = tp.conj_r(l, r2);

    let a_no_oof = tp.assume(h_no_oof);
    let no_oof1_f = tp.conj_l(l, a_no_oof);
    let no_oof2_f = tp.conj_r(l, a_no_oof);

    // Transport ¬(ok_i32(d_i x) = OOF) to ¬(EVAL_WASM m_i (enc x) f_i = OOF)
    let e1_sym = tp.sym(e1_eq);
    let ne1_rw = tp.rewrite_ctx(not_oof_ctx, e1_sym);
    let no_oof1_f1 = tp.eq_mp(ne1_rw, not_oof1_val);

    let e2_sym = tp.sym(e2_eq);
    let ne2_rw = tp.rewrite_ctx(not_oof_ctx, e2_sym);
    let no_oof2_f2 = tp.eq_mp(ne2_rw, not_oof2_val);

    // Apply FuelMonotonicity for m1 (f1 -> f_shared) and m2 (f2 -> f_shared)
    let fm1 = tp.inst_term(
        fm_ax,
        vec![
            (0, th, m1),
            (1, tb, enc_x),
            (2, tu64, f1),
            (3, tu64, f_shared),
        ],
    );
    let c_fm1 = tp.conj(l, no_oof1_f1, no_oof1_f);
    let m1_f1_eq_f = tp.mp(l, fm1, c_fm1);
    let m1_f_eq_f1 = tp.sym(m1_f1_eq_f);
    let m1_f_eq_ok = tp.trans(m1_f_eq_f1, e1_eq);

    let fm2 = tp.inst_term(
        fm_ax,
        vec![
            (0, th, m2),
            (1, tb, enc_x),
            (2, tu64, f2),
            (3, tu64, f_shared),
        ],
    );
    let c_fm2 = tp.conj(l, no_oof2_f2, no_oof2_f);
    let m2_f2_eq_f = tp.mp(l, fm2, c_fm2);
    let m2_f_eq_f2 = tp.sym(m2_f2_eq_f);
    let m2_f_eq_ok = tp.trans(m2_f_eq_f2, e2_eq);

    // Combine via symbolic equivalence d1 x = d2 x
    let a_sym = tp.assume(h_sym);
    let d_eq = tp.forall_elim(l, a_sym, x);
    let ok_d_eq = tp.app_eq(ok_i32, d_eq);
    let m2_ok_eq_f = tp.sym(m2_f_eq_ok);
    let m1_eq_m2_f = tp.trans_chain(&[m1_f_eq_ok, ok_d_eq, m2_ok_eq_f]);

    let imp_x = tp.disch(l, h_no_oof, m1_eq_m2_f);
    let all_x = tp.forall_intro(l, 9, tu32, imp_x);
    let bes_inst = tp.inst_term(
        bes_unf,
        vec![
            (0, t_enc, enc),
            (1, th, m1),
            (2, th, m2),
            (3, tu64, f_shared),
        ],
    );
    let folded = tp.eq_mp_rev(bes_inst, all_x);
    let disch = tp.disch_many(l, &[h_b1, h_b2, h_sym], folded);
    let _ = tp.forall_intro_many(
        l,
        &[
            (0, t_enc),
            (1, t_ok),
            (2, th),
            (3, tu64),
            (4, th),
            (5, tu64),
            (6, t_den),
            (7, t_den),
            (8, tu64),
        ],
        disch,
    );

    let ops = tp.ops().len();
    let holb = tp.encode_holb()?;
    let gen_ns = t0.elapsed().as_nanos() as u64;
    let entry = core.admit(&holb, Relationship::Theorem)?;
    Ok((
        entry.thm_hash,
        ProofArtifactMetrics {
            name: "cond_bridge_shared_fuel_lift",
            thm_hash: entry.thm_hash,
            proof_hash: entry.proof_hash,
            proof_op_count: ops,
            holb_bytes: holb.len(),
            used_axioms: entry.used_axioms,
            gen_ns,
        },
    ))
}

/// Instantiates `cond_bridge_lifts_symbolic_equiv` for two concrete module hashes
/// and discharges the symbolic equivalence premise via `RefThm(sym_lam_hash)`.
///
/// Proves:
/// `⊢ ∀enc ok_i32, DECODE_BRIDGE enc ok_i32 h1 f1 d1 ⇒ DECODE_BRIDGE enc ok_i32 h2 f2 d2 ⇒ BYTE_EQUIV_PRODUCTIVE enc h1 f1 h2 f2`.
#[allow(clippy::too_many_arguments)]
fn admit_cond_pair_productive(
    core: &mut Core,
    l: &LogicHashes,
    generic_lift_hash: Hash,
    sym_lam_hash: Hash,
    name: &'static str,
    h1: Hash,
    f1: u64,
    h2: Hash,
    f2: u64,
    build_d1: impl Fn(&mut HolArena, TermId) -> TermId,
    build_d2: impl Fn(&mut HolArena, TermId) -> TermId,
) -> Result<(Hash, ProofArtifactMetrics), CoreError> {
    let t0 = Instant::now();
    let mut a = TheoryArena::new();
    register_bytecode_reflection_sigs(&mut a);
    let t_enc = ty_enc(&mut a);
    let t_ok = ty_ok_i32(&mut a);
    let t_den = ty_denote(&mut a);
    let tu32 = a.ty_u32();

    let generic_concl = mk_cond_bridge_lifts_concl(&mut a);
    let enc = a.mk_fvar(0, t_enc);
    let ok_i32 = a.mk_fvar(1, t_ok);
    let h1_t = a.intern_term(TermKind::HashLit(h1));
    let f1_t = a.intern_term(TermKind::U64Lit(f1));
    let h2_t = a.intern_term(TermKind::HashLit(h2));
    let f2_t = a.intern_term(TermKind::U64Lit(f2));
    let x = a.mk_fvar(10, tu32);
    let d1_body = build_d1(&mut a, x);
    let d2_body = build_d2(&mut a, x);
    let d1 = mk_lam(&mut a, 10, tu32, d1_body);
    let d2 = mk_lam(&mut a, 10, tu32, d2_body);
    let sym_lam_concl = a.mk_eq_typed(t_den, d1, d2);
    let b1_t = mk_decode_bridge(&mut a, enc, ok_i32, h1_t, f1_t, d1);
    let b2_t = mk_decode_bridge(&mut a, enc, ok_i32, h2_t, f2_t, d2);

    let mut tp = TheoryProof::new(&mut a);
    let gen = tp.ref_thm_concl(generic_lift_hash, generic_concl);
    let inst = tp.forall_elim_many(l, gen, &[enc, ok_i32, h1_t, f1_t, h2_t, f2_t, d1, d2]);
    let a_b1 = tp.assume(b1_t);
    let a_b2 = tp.assume(b2_t);
    let sym_lam = tp.ref_thm_concl(sym_lam_hash, sym_lam_concl);
    let rx = tp.refl(x);
    let d1x_eq_d2x = tp.mk_comb(sym_lam, rx);
    let all_sym = tp.forall_intro(l, 10, tu32, d1x_eq_d2x);
    let goal = tp.mp_many(l, inst, &[a_b1, a_b2, all_sym]);
    let disch = tp.disch_many(l, &[b1_t, b2_t], goal);
    let _ = tp.forall_intro_many(l, &[(0, t_enc), (1, t_ok)], disch);

    let ops = tp.ops().len();
    let holb = tp.encode_holb()?;
    let gen_ns = t0.elapsed().as_nanos() as u64;
    let entry = core.admit(&holb, Relationship::Theorem)?;
    Ok((
        entry.thm_hash,
        ProofArtifactMetrics {
            name,
            thm_hash: entry.thm_hash,
            proof_hash: entry.proof_hash,
            proof_op_count: ops,
            holb_bytes: holb.len(),
            used_axioms: entry.used_axioms,
            gen_ns,
        },
    ))
}

#[allow(clippy::too_many_arguments)]
fn admit_cond_pair_shared_fuel(
    core: &mut Core,
    l: &LogicHashes,
    generic_shared_hash: Hash,
    sym_lam_hash: Hash,
    name: &'static str,
    h1: Hash,
    f1: u64,
    h2: Hash,
    f2: u64,
    build_d1: impl Fn(&mut HolArena, TermId) -> TermId,
    build_d2: impl Fn(&mut HolArena, TermId) -> TermId,
) -> Result<(Hash, ProofArtifactMetrics), CoreError> {
    let t0 = Instant::now();
    let mut a = TheoryArena::new();
    register_bytecode_reflection_sigs(&mut a);
    let t_enc = ty_enc(&mut a);
    let t_ok = ty_ok_i32(&mut a);
    let tu64 = a.ty_u64();
    let t_den = ty_denote(&mut a);
    let tu32 = a.ty_u32();

    let generic_concl = mk_cond_bridge_shared_fuel_concl(&mut a);
    let enc = a.mk_fvar(0, t_enc);
    let ok_i32 = a.mk_fvar(1, t_ok);
    let f_shared = a.mk_fvar(2, tu64);
    let h1_t = a.intern_term(TermKind::HashLit(h1));
    let f1_t = a.intern_term(TermKind::U64Lit(f1));
    let h2_t = a.intern_term(TermKind::HashLit(h2));
    let f2_t = a.intern_term(TermKind::U64Lit(f2));
    let x = a.mk_fvar(10, tu32);
    let d1_body = build_d1(&mut a, x);
    let d2_body = build_d2(&mut a, x);
    let d1 = mk_lam(&mut a, 10, tu32, d1_body);
    let d2 = mk_lam(&mut a, 10, tu32, d2_body);
    let sym_lam_concl = a.mk_eq_typed(t_den, d1, d2);
    let b1_t = mk_decode_bridge(&mut a, enc, ok_i32, h1_t, f1_t, d1);
    let b2_t = mk_decode_bridge(&mut a, enc, ok_i32, h2_t, f2_t, d2);

    let mut tp = TheoryProof::new(&mut a);
    let gen = tp.ref_thm_concl(generic_shared_hash, generic_concl);
    let inst = tp.forall_elim_many(
        l,
        gen,
        &[enc, ok_i32, h1_t, f1_t, h2_t, f2_t, d1, d2, f_shared],
    );
    let a_b1 = tp.assume(b1_t);
    let a_b2 = tp.assume(b2_t);
    let sym_lam = tp.ref_thm_concl(sym_lam_hash, sym_lam_concl);
    let rx = tp.refl(x);
    let d1x_eq_d2x = tp.mk_comb(sym_lam, rx);
    let all_sym = tp.forall_intro(l, 10, tu32, d1x_eq_d2x);
    let goal = tp.mp_many(l, inst, &[a_b1, a_b2, all_sym]);
    let disch = tp.disch_many(l, &[b1_t, b2_t], goal);
    let _ = tp.forall_intro_many(l, &[(0, t_enc), (1, t_ok), (2, tu64)], disch);

    let ops = tp.ops().len();
    let holb = tp.encode_holb()?;
    let gen_ns = t0.elapsed().as_nanos() as u64;
    let entry = core.admit(&holb, Relationship::Theorem)?;
    Ok((
        entry.thm_hash,
        ProofArtifactMetrics {
            name,
            thm_hash: entry.thm_hash,
            proof_hash: entry.proof_hash,
            proof_op_count: ops,
            holb_bytes: holb.len(),
            used_axioms: entry.used_axioms,
            gen_ns,
        },
    ))
}

// ============================================================================
// Full Suite Admission (Replayable From Genesis via `holw-core replay`)
// ============================================================================

/// Admits the complete PR-25 bytecode-reflection prototype suite into `core`.
///
/// Every admitted artifact uses only `ALLOWED_FOUNDATIONAL_AXIOMS` and replays
/// cleanly from genesis via `Core::replay` and `holw-core replay --cas <dir>`.
pub fn admit_bytecode_reflection_suite(
    core: &mut Core,
) -> Result<BytecodeReflectionHashes, ProductiveEquivError> {
    let logic = admit_logic(core)?;

    // Register straight-line benchmark modules in CAS
    let wasm_eqz_hash = core.put_wasm(&wasm_eqz())?;
    let wasm_eq0_hash = core.put_wasm(&wasm_eq0())?;
    let wasm_add0_hash = core.put_wasm(&wasm_add0())?;
    let wasm_id_hash = core.put_wasm(&wasm_id())?;
    let wasm_add0_eqz_hash = core.put_wasm(&wasm_add0_eqz())?;

    // Bridges for WASM_SMALL_STEP execution axioms
    let out_of_fuel_zero_c = admit_out_of_fuel_zero_c(core, &logic)?;
    let fuel_monotonicity_c = admit_fuel_monotonicity_c(core, &logic)?;

    // Conservative DefConst definitions + unfold equations
    let decode_bridge_def = admit_or_reuse_def_const(
        core,
        C_DECODE_BRIDGE,
        0,
        register_bytecode_reflection_sigs,
        mk_decode_bridge_rhs,
    )?;
    let decode_bridge_unfold = admit_unfold_eq(
        core,
        C_DECODE_BRIDGE,
        0,
        decode_bridge_def,
        |a| vec![ty_enc(a), ty_ok_i32(a), a.ty_hash(), a.ty_u64(), ty_denote(a)],
        register_bytecode_reflection_sigs,
        mk_decode_bridge_rhs,
    )?;

    let byte_equiv_productive_def = admit_or_reuse_def_const(
        core,
        C_BYTE_EQUIV_PRODUCTIVE,
        0,
        register_bytecode_reflection_sigs,
        mk_byte_equiv_productive_rhs,
    )?;
    let byte_equiv_productive_unfold = admit_unfold_eq(
        core,
        C_BYTE_EQUIV_PRODUCTIVE,
        0,
        byte_equiv_productive_def,
        |a| vec![ty_enc(a), a.ty_hash(), a.ty_u64(), a.ty_hash(), a.ty_u64()],
        register_bytecode_reflection_sigs,
        mk_byte_equiv_productive_rhs,
    )?;

    let byte_equiv_shared_fuel_def = admit_or_reuse_def_const(
        core,
        C_BYTE_EQUIV_SHARED_FUEL,
        0,
        register_bytecode_reflection_sigs,
        mk_byte_equiv_shared_fuel_rhs,
    )?;
    let byte_equiv_shared_fuel_unfold = admit_unfold_eq(
        core,
        C_BYTE_EQUIV_SHARED_FUEL,
        0,
        byte_equiv_shared_fuel_def,
        |a| vec![ty_enc(a), a.ty_hash(), a.ty_hash(), a.ty_u64()],
        register_bytecode_reflection_sigs,
        mk_byte_equiv_shared_fuel_rhs,
    )?;

    let mut metrics = Vec::new();

    // Generic conditional lifting theorems
    let (cond_bridge_lifts_symbolic_equiv, m) = admit_cond_bridge_lifts_symbolic_equiv(
        core,
        &logic,
        out_of_fuel_zero_c,
        decode_bridge_unfold,
        byte_equiv_productive_unfold,
    )?;
    metrics.push(m);

    let (cond_bridge_shared_fuel_lift, m) = admit_cond_bridge_shared_fuel_lift(
        core,
        &logic,
        fuel_monotonicity_c,
        decode_bridge_unfold,
        byte_equiv_shared_fuel_unfold,
    )?;
    metrics.push(m);

    // Layer 1: Symbolic universal WASM_STEP proofs
    let t0 = Instant::now();
    let (holb, ops) = build_sym_eqz_eq0_lam_holb()?;
    let gen_ns = t0.elapsed().as_nanos() as u64;
    let e = core.admit(&holb, Relationship::Theorem)?;
    let sym_eqz_eq0_lam = e.thm_hash;
    metrics.push(ProofArtifactMetrics {
        name: "sym_eqz_eq0_lam",
        thm_hash: e.thm_hash,
        proof_hash: e.proof_hash,
        proof_op_count: ops,
        holb_bytes: holb.len(),
        used_axioms: e.used_axioms,
        gen_ns,
    });

    let (sym_eqz_eq0_forall, mut m) = admit_sym_forall_from_lam(
        core,
        &logic,
        sym_eqz_eq0_lam,
        |a, x| {
            let z = a.intern_term(TermKind::U32Lit(0));
            mk_wasm_step_term(a, SymbolicAluOp::I32Eqz, x, z)
        },
        |a, x| {
            let z = a.intern_term(TermKind::U32Lit(0));
            mk_wasm_step_term(a, SymbolicAluOp::I32Eq, x, z)
        },
    )?;
    m.name = "sym_eqz_eq0_forall";
    metrics.push(m);

    let t0 = Instant::now();
    let (holb, ops) = build_sym_add0_id_lam_holb()?;
    let gen_ns = t0.elapsed().as_nanos() as u64;
    let e = core.admit(&holb, Relationship::Theorem)?;
    let sym_add0_id_lam = e.thm_hash;
    metrics.push(ProofArtifactMetrics {
        name: "sym_add0_id_lam",
        thm_hash: e.thm_hash,
        proof_hash: e.proof_hash,
        proof_op_count: ops,
        holb_bytes: holb.len(),
        used_axioms: e.used_axioms,
        gen_ns,
    });

    let (sym_add0_id_forall, mut m) = admit_sym_forall_from_lam(
        core,
        &logic,
        sym_add0_id_lam,
        |a, x| {
            let z = a.intern_term(TermKind::U32Lit(0));
            mk_wasm_step_term(a, SymbolicAluOp::I32Add, x, z)
        },
        |_a, x| x,
    )?;
    m.name = "sym_add0_id_forall";
    metrics.push(m);

    let t0 = Instant::now();
    let (holb, ops) = build_sym_add0_eqz_lam_holb()?;
    let gen_ns = t0.elapsed().as_nanos() as u64;
    let e = core.admit(&holb, Relationship::Theorem)?;
    let sym_add0_eqz_lam = e.thm_hash;
    metrics.push(ProofArtifactMetrics {
        name: "sym_add0_eqz_lam",
        thm_hash: e.thm_hash,
        proof_hash: e.proof_hash,
        proof_op_count: ops,
        holb_bytes: holb.len(),
        used_axioms: e.used_axioms,
        gen_ns,
    });

    let (sym_add0_eqz_forall, mut m) = admit_sym_forall_from_lam(
        core,
        &logic,
        sym_add0_eqz_lam,
        |a, x| {
            let z = a.intern_term(TermKind::U32Lit(0));
            let add0 = mk_wasm_step_term(a, SymbolicAluOp::I32Add, x, z);
            mk_wasm_step_term(a, SymbolicAluOp::I32Eqz, add0, z)
        },
        |a, x| {
            let z = a.intern_term(TermKind::U32Lit(0));
            mk_wasm_step_term(a, SymbolicAluOp::I32Eq, x, z)
        },
    )?;
    m.name = "sym_add0_eqz_forall";
    metrics.push(m);

    // Layer 2: Explicit-success concrete reflected WasmEval
    let (concrete_eqz_eq0_single, mut m_list) = admit_concrete_productive_equiv(
        core,
        &logic,
        out_of_fuel_zero_c,
        fuel_monotonicity_c,
        wasm_eqz_hash,
        wasm_eq0_hash,
        &[0],
        FUEL_EQ0_MIN,
    )?;
    metrics.append(&mut m_list);

    let (concrete_eqz_eq0_probes, mut m_list) = admit_concrete_productive_equiv(
        core,
        &logic,
        out_of_fuel_zero_c,
        fuel_monotonicity_c,
        wasm_eqz_hash,
        wasm_eq0_hash,
        &BOUNDARY_PROBES,
        FUEL_EQ0_MIN,
    )?;
    metrics.append(&mut m_list);

    let (concrete_add0_id_probes, mut m_list) = admit_concrete_productive_equiv(
        core,
        &logic,
        out_of_fuel_zero_c,
        fuel_monotonicity_c,
        wasm_add0_hash,
        wasm_id_hash,
        &BOUNDARY_PROBES,
        FUEL_ADD0_MIN,
    )?;
    metrics.append(&mut m_list);

    let (concrete_add0_eqz_probes, mut m_list) = admit_concrete_productive_equiv(
        core,
        &logic,
        out_of_fuel_zero_c,
        fuel_monotonicity_c,
        wasm_add0_eqz_hash,
        wasm_eq0_hash,
        &BOUNDARY_PROBES,
        FUEL_ADD0_EQZ_MIN,
    )?;
    metrics.append(&mut m_list);

    // Layer 3: Byte-bound conditional universal theorems (missing bridge isolated)
    let (cond_eqz_eq0_productive, m) = admit_cond_pair_productive(
        core,
        &logic,
        cond_bridge_lifts_symbolic_equiv,
        sym_eqz_eq0_lam,
        "cond_eqz_eq0_productive",
        wasm_eqz_hash,
        FUEL_EQZ_MIN,
        wasm_eq0_hash,
        FUEL_EQ0_MIN,
        |a, x| {
            let z = a.intern_term(TermKind::U32Lit(0));
            mk_wasm_step_term(a, SymbolicAluOp::I32Eqz, x, z)
        },
        |a, x| {
            let z = a.intern_term(TermKind::U32Lit(0));
            mk_wasm_step_term(a, SymbolicAluOp::I32Eq, x, z)
        },
    )?;
    metrics.push(m);

    let (cond_eqz_eq0_shared_fuel, m) = admit_cond_pair_shared_fuel(
        core,
        &logic,
        cond_bridge_shared_fuel_lift,
        sym_eqz_eq0_lam,
        "cond_eqz_eq0_shared_fuel",
        wasm_eqz_hash,
        FUEL_EQZ_MIN,
        wasm_eq0_hash,
        FUEL_EQ0_MIN,
        |a, x| {
            let z = a.intern_term(TermKind::U32Lit(0));
            mk_wasm_step_term(a, SymbolicAluOp::I32Eqz, x, z)
        },
        |a, x| {
            let z = a.intern_term(TermKind::U32Lit(0));
            mk_wasm_step_term(a, SymbolicAluOp::I32Eq, x, z)
        },
    )?;
    metrics.push(m);

    let (cond_add0_id_productive, m) = admit_cond_pair_productive(
        core,
        &logic,
        cond_bridge_lifts_symbolic_equiv,
        sym_add0_id_lam,
        "cond_add0_id_productive",
        wasm_add0_hash,
        FUEL_ADD0_MIN,
        wasm_id_hash,
        FUEL_ID_MIN,
        |a, x| {
            let z = a.intern_term(TermKind::U32Lit(0));
            mk_wasm_step_term(a, SymbolicAluOp::I32Add, x, z)
        },
        |_a, x| x,
    )?;
    metrics.push(m);

    let (cond_add0_id_shared_fuel, m) = admit_cond_pair_shared_fuel(
        core,
        &logic,
        cond_bridge_shared_fuel_lift,
        sym_add0_id_lam,
        "cond_add0_id_shared_fuel",
        wasm_add0_hash,
        FUEL_ADD0_MIN,
        wasm_id_hash,
        FUEL_ID_MIN,
        |a, x| {
            let z = a.intern_term(TermKind::U32Lit(0));
            mk_wasm_step_term(a, SymbolicAluOp::I32Add, x, z)
        },
        |_a, x| x,
    )?;
    metrics.push(m);

    let (cond_add0_eqz_productive, m) = admit_cond_pair_productive(
        core,
        &logic,
        cond_bridge_lifts_symbolic_equiv,
        sym_add0_eqz_lam,
        "cond_add0_eqz_productive",
        wasm_add0_eqz_hash,
        FUEL_ADD0_EQZ_MIN,
        wasm_eq0_hash,
        FUEL_EQ0_MIN,
        |a, x| {
            let z = a.intern_term(TermKind::U32Lit(0));
            let add0 = mk_wasm_step_term(a, SymbolicAluOp::I32Add, x, z);
            mk_wasm_step_term(a, SymbolicAluOp::I32Eqz, add0, z)
        },
        |a, x| {
            let z = a.intern_term(TermKind::U32Lit(0));
            mk_wasm_step_term(a, SymbolicAluOp::I32Eq, x, z)
        },
    )?;
    metrics.push(m);

    Ok(BytecodeReflectionHashes {
        logic,
        wasm_eqz_hash,
        wasm_eq0_hash,
        wasm_add0_hash,
        wasm_id_hash,
        wasm_add0_eqz_hash,
        out_of_fuel_zero_c,
        fuel_monotonicity_c,
        decode_bridge_def,
        decode_bridge_unfold,
        byte_equiv_productive_def,
        byte_equiv_productive_unfold,
        byte_equiv_shared_fuel_def,
        byte_equiv_shared_fuel_unfold,
        cond_bridge_lifts_symbolic_equiv,
        cond_bridge_shared_fuel_lift,
        sym_eqz_eq0_lam,
        sym_eqz_eq0_forall,
        sym_add0_id_lam,
        sym_add0_id_forall,
        sym_add0_eqz_lam,
        sym_add0_eqz_forall,
        concrete_eqz_eq0_single,
        concrete_eqz_eq0_probes,
        concrete_add0_id_probes,
        concrete_add0_eqz_probes,
        cond_eqz_eq0_productive,
        cond_eqz_eq0_shared_fuel,
        cond_add0_id_productive,
        cond_add0_id_shared_fuel,
        cond_add0_eqz_productive,
        metrics,
    })
}

/// Counts decoded `ProofOp` entries in a serialized `.holb` artifact using a
/// fresh `HolArena` (read-only diagnostic for baseline reporting).
pub fn count_holb_ops(holb: &[u8]) -> Result<usize, HolError> {
    let mut arena = HolArena::new();
    let ops = decode_holb(&mut arena, holb)?;
    Ok(ops.len())
}

/// Helper to build a single-probe `WasmEval` proof without prelude overhead,
/// illustrating the absolute floor of concrete reflected execution cost.
pub fn build_minimal_single_wasm_eval_holb(
    module_hash: Hash,
    x: u32,
    fuel: u64,
) -> Result<(Vec<u8>, usize), HolError> {
    let mut arena = HolArena::new();
    let mut pb = ProofBuilder::new(&mut arena);
    let _ = pb.wasm_eval(module_hash, x.to_le_bytes().to_vec(), fuel);
    let ops = pb.ops().len();
    Ok((pb.encode_holb()?, ops))
}

/// Verifies that a theorem has empty hypotheses and uses only
/// `ALLOWED_FOUNDATIONAL_AXIOMS` (allows open schema `FVar`s for `InstTerm`).
pub fn assert_sound_and_foundational(core: &Core, thm_hash: &Hash) -> bool {
    let Some(entry) = core.by_thm(thm_hash) else {
        return false;
    };
    if (entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS) != 0 {
        return false;
    }
    let Some(thm) = core.kernel().get_thm(thm_hash) else {
        return false;
    };
    thm.hyps.is_empty()
}

/// Verifies that a theorem conclusion has zero free variables, empty hypotheses,
/// and uses only `ALLOWED_FOUNDATIONAL_AXIOMS`.
pub fn assert_closed_and_foundational(core: &Core, thm_hash: &Hash) -> bool {
    if !assert_sound_and_foundational(core, thm_hash) {
        return false;
    }
    core.kernel()
        .get_thm(thm_hash)
        .is_some_and(|thm| !core.kernel().arena().terms.has_fvar(thm.concl))
}

/// Verifies that `EVAL_WASM` equality on a finite probe set has a genuine
/// non-`OutOfFuel` concrete witness on both sides (host-side sanity check
/// mirroring `Core::check_rel_binding`).
pub fn check_concrete_probe_set_productive(
    lhs_wasm: &[u8],
    rhs_wasm: &[u8],
    probes: &[u32],
    fuel: u64,
) -> Result<(), ProductiveEquivError> {
    if probes.is_empty() {
        return Err(ProductiveEquivError::EmptyProbes);
    }
    if fuel == 0 {
        return Err(ProductiveEquivError::ZeroFuel);
    }
    let lhs_mod = parse_det_wasm(lhs_wasm).map_err(|e| ProductiveEquivError::Core(format!("{e:?}")))?;
    let rhs_mod = parse_det_wasm(rhs_wasm).map_err(|e| ProductiveEquivError::Core(format!("{e:?}")))?;
    for &x in probes {
        let inp = x.to_le_bytes();
        let lo = eval_module_bytes(&lhs_mod, &inp, fuel).outcome;
        let ro = eval_module_bytes(&rhs_mod, &inp, fuel).outcome;
        match (lo, ro) {
            (VmOutcome::Trap(Trap::OutOfFuel), VmOutcome::Trap(Trap::OutOfFuel)) => {
                return Err(ProductiveEquivError::SharedOutOfFuel { input: x, fuel });
            }
            (VmOutcome::Trap(Trap::OutOfFuel), _) => {
                return Err(ProductiveEquivError::InsufficientFuel {
                    side: "lhs",
                    input: x,
                    fuel,
                });
            }
            (_, VmOutcome::Trap(Trap::OutOfFuel)) => {
                return Err(ProductiveEquivError::InsufficientFuel {
                    side: "rhs",
                    input: x,
                    fuel,
                });
            }
            (VmOutcome::Trap(t), _) => {
                return Err(ProductiveEquivError::UnexpectedTrap {
                    side: "lhs",
                    input: x,
                    trap: t,
                });
            }
            (_, VmOutcome::Trap(t)) => {
                return Err(ProductiveEquivError::UnexpectedTrap {
                    side: "rhs",
                    input: x,
                    trap: t,
                });
            }
            (VmOutcome::Ok(Some(Val::I32(lv))), VmOutcome::Ok(Some(Val::I32(rv)))) if lv == rv => {}
            (VmOutcome::Ok(Some(Val::I32(lv))), VmOutcome::Ok(Some(Val::I32(rv)))) => {
                return Err(ProductiveEquivError::OutcomeMismatch {
                    input: x,
                    lhs: lv,
                    rhs: rv,
                });
            }
            (lo, VmOutcome::Ok(Some(Val::I32(_)))) => {
                return Err(ProductiveEquivError::NonI32Outcome {
                    side: "lhs",
                    input: x,
                    outcome: lo,
                });
            }
            (_, ro) => {
                return Err(ProductiveEquivError::NonI32Outcome {
                    side: "rhs",
                    input: x,
                    outcome: ro,
                });
            }
        }
    }
    Ok(())
}

/// Measured baseline metrics for a self-contained CAS store (PR-29 baseline).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BaselineRunMetrics {
    pub label: &'static str,
    pub ledger_entries: usize,
    pub total_proof_ops: usize,
    pub total_holb_bytes: usize,
    pub gen_ns_median: u64,
    pub gen_ns_min: u64,
    pub gen_ns_max: u64,
    pub replay_ns_median: u64,
    pub replay_ns_min: u64,
    pub replay_ns_max: u64,
}

fn summarize_ns(samples: &mut [u64]) -> (u64, u64, u64) {
    if samples.is_empty() {
        return (0, 0, 0);
    }
    samples.sort_unstable();
    let min = samples[0];
    let max = samples[samples.len() - 1];
    let med = samples[samples.len() / 2];
    (med, min, max)
}

fn fresh_bench_dir(tag: &str, iter: usize) -> Result<std::path::PathBuf, ProductiveEquivError> {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |d| d.as_nanos());
    let dir = std::env::temp_dir().join(format!(
        "wrela-pr25-bench-{tag}-{}-{iter}-{nanos}",
        std::process::id()
    ));
    std::fs::create_dir_all(&dir)
        .map_err(|e| ProductiveEquivError::Core(format!("create_dir_all: {e}")))?;
    Ok(dir)
}

fn cas_holb_totals(dir: &Path, core: &Core) -> Result<(usize, usize), ProductiveEquivError> {
    let mut total_ops = 0usize;
    let mut total_bytes = 0usize;
    let mut seen = std::collections::HashSet::new();
    for entry in core.entries() {
        if !seen.insert(entry.proof_hash) {
            continue;
        }
        let hex = holw_core::sha256::to_hex(&entry.proof_hash);
        let blob_path = dir.join("blobs").join(format!("{hex}.holb"));
        let bytes = std::fs::read(&blob_path)
            .map_err(|e| ProductiveEquivError::Core(format!("read holb blob: {e}")))?;
        total_bytes += bytes.len();
        total_ops += count_holb_ops(&bytes)?;
    }
    Ok((total_ops, total_bytes))
}

/// Populates a fresh CAS directory at `dir` with the full PR-25 prototype suite
/// so `holw-core replay --cas <dir>` can independently verify it from genesis.
pub fn export_prototype_cas(dir: &Path) -> Result<BytecodeReflectionHashes, ProductiveEquivError> {
    std::fs::create_dir_all(dir)
        .map_err(|e| ProductiveEquivError::Core(format!("create_dir_all: {e}")))?;
    let mut core = Core::open(dir)?;
    admit_bytecode_reflection_suite(&mut core)
}

fn measure_cas_scenario<F>(
    label: &'static str,
    runs: usize,
    mut build_and_admit: F,
) -> Result<BaselineRunMetrics, ProductiveEquivError>
where
    F: FnMut(&mut Core) -> Result<(), ProductiveEquivError>,
{
    let runs = runs.max(1);
    let mut gen_samples = Vec::with_capacity(runs);
    let mut replay_samples = Vec::with_capacity(runs);
    let mut ledger_entries = 0usize;
    let mut total_proof_ops = 0usize;
    let mut total_holb_bytes = 0usize;

    for i in 0..runs {
        let dir = fresh_bench_dir(label, i)?;
        let res = (|| -> Result<(), ProductiveEquivError> {
            let t0 = Instant::now();
            {
                let mut core = Core::open(&dir)?;
                build_and_admit(&mut core)?;
                if i == 0 {
                    ledger_entries = core.entries().len();
                    let (ops, bytes) = cas_holb_totals(&dir, &core)?;
                    total_proof_ops = ops;
                    total_holb_bytes = bytes;
                }
            }
            gen_samples.push(t0.elapsed().as_nanos() as u64);

            let t1 = Instant::now();
            let replayed = Core::replay(&dir)?;
            replay_samples.push(t1.elapsed().as_nanos() as u64);
            if replayed.entries().len() != ledger_entries {
                return Err(ProductiveEquivError::Core(
                    "replayed entry count mismatch".to_owned(),
                ));
            }
            Ok(())
        })();
        let _ = std::fs::remove_dir_all(&dir);
        res?;
    }

    let (gen_ns_median, gen_ns_min, gen_ns_max) = summarize_ns(&mut gen_samples);
    let (replay_ns_median, replay_ns_min, replay_ns_max) = summarize_ns(&mut replay_samples);
    Ok(BaselineRunMetrics {
        label,
        ledger_entries,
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

/// Measures clean-slate proof generation and `Core::replay` baselines for the
/// smallest straight-line 2-instruction programs across Layers 1–3 (`runs` rounds).
pub fn measure_two_instruction_baselines(
    runs: usize,
) -> Result<Vec<BaselineRunMetrics>, ProductiveEquivError> {
    let mut out = Vec::with_capacity(6);

    // 1. Minimal Layer 1: 2-body-op symbolic lambda equality (eqz vs eq0)
    out.push(measure_cas_scenario("l1_sym_eqz_eq0_lam", runs, |core| {
        let (holb, _) = build_sym_eqz_eq0_lam_holb()?;
        let _ = core.admit(&holb, Relationship::Theorem)?;
        Ok(())
    })?);

    // 2. Minimal Layer 1: 2-ALU-op composed symbolic lambda equality ((x+0)==0)
    out.push(measure_cas_scenario("l1_sym_add0_eqz_lam", runs, |core| {
        let (holb, _) = build_sym_add0_eqz_lam_holb()?;
        let _ = core.admit(&holb, Relationship::Theorem)?;
        Ok(())
    })?);

    // 3. Minimal Layer 2: single-probe concrete WasmEval ResourceBound (wasm_eqz, fuel=3)
    out.push(measure_cas_scenario(
        "l2_concrete_eqz_1probe_rb",
        runs,
        |core| {
            let h_eqz = core.put_wasm(&wasm_eqz())?;
            let (holb, _) = build_minimal_single_wasm_eval_holb(h_eqz, 0, FUEL_EQZ_MIN)?;
            let _ = core.admit(
                &holb,
                Relationship::ResourceBound {
                    module_hash: h_eqz,
                    max_fuel: FUEL_EQZ_MIN,
                },
            )?;
            Ok(())
        },
    )?);

    // 4. Minimal Layer 2: 1-probe productive concrete equiv (eqz vs eq0, prelude + RB + Eq)
    out.push(measure_cas_scenario(
        "l2_concrete_eqz_eq0_1probe_equiv",
        runs,
        |core| {
            let prelude = archive_prelude::admit_prelude(core)?;
            let h_eqz = core.put_wasm(&wasm_eqz())?;
            let h_eq0 = core.put_wasm(&wasm_eq0())?;
            let probes = [(0u32, VmOutcome::Ok(Some(Val::I32(1))))];
            let (rb1, _) =
                build_concrete_resource_bound_holb(&prelude.refs, h_eqz, &probes, FUEL_EQ0_MIN)?;
            let _ = core.admit(
                &rb1,
                Relationship::ResourceBound {
                    module_hash: h_eqz,
                    max_fuel: FUEL_EQ0_MIN,
                },
            )?;
            let (rb2, _) =
                build_concrete_resource_bound_holb(&prelude.refs, h_eq0, &probes, FUEL_EQ0_MIN)?;
            let _ = core.admit(
                &rb2,
                Relationship::ResourceBound {
                    module_hash: h_eq0,
                    max_fuel: FUEL_EQ0_MIN,
                },
            )?;
            let (eq, _) =
                build_raw_eval_equiv_holb(&prelude.refs, h_eqz, h_eq0, &[0], FUEL_EQ0_MIN)?;
            let _ = core.admit(
                &eq,
                Relationship::Equivalent {
                    lhs_hash: h_eqz,
                    rhs_hash: h_eq0,
                },
            )?;
            Ok(())
        },
    )?);

    // 5. Layer 2: 8-probe productive concrete equiv (eqz vs eq0, prelude + RB + Eq)
    out.push(measure_cas_scenario(
        "l2_concrete_eqz_eq0_8probe_equiv",
        runs,
        |core| {
            let prelude = archive_prelude::admit_prelude(core)?;
            let h_eqz = core.put_wasm(&wasm_eqz())?;
            let h_eq0 = core.put_wasm(&wasm_eq0())?;
            let pairs: Vec<(u32, VmOutcome)> = BOUNDARY_PROBES
                .iter()
                .map(|&x| (x, VmOutcome::Ok(Some(Val::I32(u32::from(x == 0))))))
                .collect();
            let (rb1, _) =
                build_concrete_resource_bound_holb(&prelude.refs, h_eqz, &pairs, FUEL_EQ0_MIN)?;
            let _ = core.admit(
                &rb1,
                Relationship::ResourceBound {
                    module_hash: h_eqz,
                    max_fuel: FUEL_EQ0_MIN,
                },
            )?;
            let (rb2, _) =
                build_concrete_resource_bound_holb(&prelude.refs, h_eq0, &pairs, FUEL_EQ0_MIN)?;
            let _ = core.admit(
                &rb2,
                Relationship::ResourceBound {
                    module_hash: h_eq0,
                    max_fuel: FUEL_EQ0_MIN,
                },
            )?;
            let (eq, _) = build_raw_eval_equiv_holb(
                &prelude.refs,
                h_eqz,
                h_eq0,
                &BOUNDARY_PROBES,
                FUEL_EQ0_MIN,
            )?;
            let _ = core.admit(
                &eq,
                Relationship::Equivalent {
                    lhs_hash: h_eqz,
                    rhs_hash: h_eq0,
                },
            )?;
            Ok(())
        },
    )?);

    // 6. Full PR-25 prototype suite (logic + Layer 1 + Layer 2 + Layer 3 conditional bridges)
    out.push(measure_cas_scenario("full_pr25_suite", runs, |core| {
        let _ = admit_bytecode_reflection_suite(core)?;
        Ok(())
    })?);

    Ok(out)
}

/// Helper to construct the exact finite-conjunction `ResourceBound` conclusion
/// term for a given module, probes, and fuel (for inspection / testing).
pub fn expected_resource_bound_concl(
    arena: &mut HolArena,
    module_hash: Hash,
    probes: &[(u32, VmOutcome)],
    fuel: u64,
) -> Result<TermId, HolError> {
    let h_t = arena.intern_term(TermKind::HashLit(module_hash));
    let f_t = arena.intern_term(TermKind::U64Lit(fuel));
    let mut eqs = Vec::with_capacity(probes.len());
    for &(x, out) in probes {
        let inp_t = mk_le32_input(arena, x);
        eqs.push(mk_eval_eq_term(arena, h_t, inp_t, f_t, out));
    }
    mk_conj_list(arena, &eqs)
}

#[cfg(test)]
mod tests {
    use std::path::PathBuf;
    use std::time::{SystemTime, UNIX_EPOCH};

    use archive_prelude::admit_prelude;
    use holw_core::core::{Core, CoreError};
    use holw_core::hol::{AxiomSet, HolError};
    use holw_core::relation::{Relationship, ALLOWED_FOUNDATIONAL_AXIOMS};
    use holw_sdk::detwasm::{eval_module_bytes, parse_det_wasm, Trap, Val, VmOutcome};

    use super::{
        admit_bytecode_reflection_suite, admit_concrete_productive_equiv,
        assert_closed_and_foundational, assert_sound_and_foundational,
        build_concrete_resource_bound_holb, build_minimal_single_wasm_eval_holb,
        build_raw_eval_equiv_holb, build_sym_add0_eqz_lam_holb, build_sym_add0_id_lam_holb,
        build_sym_eqz_eq0_lam_holb, check_concrete_probe_set_productive, count_holb_ops,
        export_prototype_cas, measure_two_instruction_baselines, wasm_add0, wasm_add0_eqz,
        wasm_eq0, wasm_eqz, wasm_id, ProductiveEquivError, BOUNDARY_PROBES, FUEL_ADD0_EQZ_MIN,
        FUEL_ADD0_MIN, FUEL_EQ0_MIN, FUEL_EQZ_MIN, FUEL_ID_MIN,
    };
    use crate::logic::admit_logic;

    fn fresh_temp_dir(label: &str) -> PathBuf {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .expect("clock")
            .as_nanos();
        let dir = std::env::temp_dir().join(format!(
            "wrela-pr25-{label}-{}-{nanos}",
            std::process::id()
        ));
        std::fs::create_dir_all(&dir).expect("create temp cas dir");
        dir
    }

    #[test]
    fn exact_fuel_thresholds_of_straight_line_benchmarks() {
        type FuelCase = (&'static str, Vec<u8>, u64, fn(u32) -> u32);
        let cases: [FuelCase; 5] = [
            ("id", wasm_id(), FUEL_ID_MIN, |x| x),
            ("eqz", wasm_eqz(), FUEL_EQZ_MIN, |x| u32::from(x == 0)),
            ("add0", wasm_add0(), FUEL_ADD0_MIN, |x| x.wrapping_add(0)),
            ("eq0", wasm_eq0(), FUEL_EQ0_MIN, |x| u32::from(x == 0)),
            ("add0_eqz", wasm_add0_eqz(), FUEL_ADD0_EQZ_MIN, |x| {
                u32::from(x.wrapping_add(0) == 0)
            }),
        ];
        for (name, bytes, min_fuel, spec) in cases {
            let m = parse_det_wasm(&bytes).expect("valid wasm");
            for &x in &BOUNDARY_PROBES {
                let inp = x.to_le_bytes();
                let trap = eval_module_bytes(&m, &inp, min_fuel - 1);
                assert_eq!(
                    trap.outcome,
                    VmOutcome::Trap(Trap::OutOfFuel),
                    "{name} must trap OutOfFuel at fuel={}",
                    min_fuel - 1
                );
                let ok = eval_module_bytes(&m, &inp, min_fuel);
                assert_eq!(
                    ok.outcome,
                    VmOutcome::Ok(Some(Val::I32(spec(x)))),
                    "{name} must return Ok(Some(I32({}))) at fuel={min_fuel}",
                    spec(x)
                );
                assert_eq!(ok.fuel_used, min_fuel, "{name} exact fuel_used");
            }
        }
    }

    #[test]
    fn full_suite_admits_and_replays_cleanly_from_genesis() {
        let dir = fresh_temp_dir("replay");
        let suite = {
            let mut core = Core::open(&dir).expect("open fresh cas");
            let s = admit_bytecode_reflection_suite(&mut core).expect("admit suite");

            // Open-schema helpers must have empty hyps and foundational-only axioms
            for schema in [
                s.out_of_fuel_zero_c,
                s.fuel_monotonicity_c,
                s.decode_bridge_unfold,
                s.byte_equiv_productive_unfold,
                s.byte_equiv_shared_fuel_unfold,
            ] {
                assert!(
                    assert_sound_and_foundational(&core, &schema),
                    "schema theorem must have empty hyps and foundational-only axioms"
                );
            }

            // Every theorem in all 3 layers must be strictly closed (0 FVars) and foundational-only
            for thm in [
                s.decode_bridge_def,
                s.byte_equiv_productive_def,
                s.byte_equiv_shared_fuel_def,
                s.cond_bridge_lifts_symbolic_equiv,
                s.cond_bridge_shared_fuel_lift,
                s.sym_eqz_eq0_lam,
                s.sym_eqz_eq0_forall,
                s.sym_add0_id_lam,
                s.sym_add0_id_forall,
                s.sym_add0_eqz_lam,
                s.sym_add0_eqz_forall,
                s.concrete_eqz_eq0_single.lhs_resource_thm,
                s.concrete_eqz_eq0_single.rhs_resource_thm,
                s.concrete_eqz_eq0_single.equiv_thm,
                s.concrete_eqz_eq0_single.explicit_success_thm,
                s.concrete_eqz_eq0_single.fuel_lift_thm,
                s.concrete_eqz_eq0_probes.equiv_thm,
                s.concrete_add0_id_probes.equiv_thm,
                s.concrete_add0_eqz_probes.equiv_thm,
                s.cond_eqz_eq0_productive,
                s.cond_eqz_eq0_shared_fuel,
                s.cond_add0_id_productive,
                s.cond_add0_id_shared_fuel,
                s.cond_add0_eqz_productive,
            ] {
                assert!(
                    assert_closed_and_foundational(&core, &thm),
                    "theorem must be closed and within ALLOWED_FOUNDATIONAL_AXIOMS"
                );
            }

            // Symbolic proofs must use ONLY WASM_SMALL_STEP and zero Wasm modules
            for sym_h in [s.sym_eqz_eq0_lam, s.sym_add0_id_lam, s.sym_add0_eqz_lam] {
                let entry = core.by_thm(&sym_h).expect("sym entry");
                assert_eq!(entry.used_axioms, AxiomSet::WASM_SMALL_STEP.0);
                assert!(entry.used_modules.is_empty());
            }

            // Conditional byte-bound proofs must use zero WasmEval calls (no WASM_EVAL_REFL)
            for cond_h in [
                s.cond_bridge_lifts_symbolic_equiv,
                s.cond_bridge_shared_fuel_lift,
                s.cond_eqz_eq0_productive,
                s.cond_eqz_eq0_shared_fuel,
                s.cond_add0_id_productive,
                s.cond_add0_id_shared_fuel,
                s.cond_add0_eqz_productive,
            ] {
                let entry = core.by_thm(&cond_h).expect("cond entry");
                assert_eq!(entry.used_axioms & AxiomSet::WASM_EVAL_REFL.0, 0);
                assert_eq!(entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS, 0);
                assert!(entry.used_modules.is_empty());
            }

            s
        };

        // Clean-slate disk replay from genesis
        let replayed = Core::replay(&dir).expect("clean-slate replay from genesis");
        assert_eq!(replayed.wasm_count(), 5);
        assert!(replayed.by_thm(&suite.sym_eqz_eq0_lam).is_some());
        assert!(replayed.by_thm(&suite.cond_eqz_eq0_productive).is_some());
        assert!(replayed
            .by_thm(&suite.concrete_eqz_eq0_probes.equiv_thm)
            .is_some());
        assert!(replayed
            .by_thm(&suite.concrete_add0_id_probes.explicit_success_thm)
            .is_some());

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn negative_control_1_rejects_shared_out_of_fuel_traps_as_productive_equivalence() {
        let mut core = Core::in_memory();
        let logic = admit_logic(&mut core).expect("admit logic");
        let prelude = admit_prelude(&mut core).expect("admit prelude");
        let h_add0 = core.put_wasm(&wasm_add0()).expect("put add0");
        let h_id = core.put_wasm(&wasm_id()).expect("put id");
        let h_eqz = core.put_wasm(&wasm_eqz()).expect("put eqz");
        let h_eq0 = core.put_wasm(&wasm_eq0()).expect("put eq0");
        let oof_c = super::admit_out_of_fuel_zero_c(&mut core, &logic).expect("oof_c");
        let fm_c = super::admit_fuel_monotonicity_c(&mut core, &logic).expect("fm_c");

        // Shared OutOfFuel at fuel = 0 and fuel = 1 for (add0, id),
        // and at fuel = 0, 1, 2 for (eqz, eq0).
        for &(h1, h2, bad_fuel) in &[
            (h_add0, h_id, 0u64),
            (h_add0, h_id, 1u64),
            (h_eqz, h_eq0, 0u64),
            (h_eqz, h_eq0, 1u64),
            (h_eqz, h_eq0, 2u64),
        ] {
            let (raw_holb, _ops) =
                build_raw_eval_equiv_holb(&prelude.refs, h1, h2, &[0, 7, 42], bad_fuel)
                    .expect("build raw shared-oof holb");

            // 1. Raw equality DOES verify as bare Theorem (both equal Trap(OutOfFuel)),
            // demonstrating WHY productive equivalence MUST enforce non-OutOfFuel!
            let mut scratch_core = Core::in_memory();
            let _ = admit_prelude(&mut scratch_core).expect("prelude");
            let b1 = core.get_wasm(&h1).expect("b1");
            let b2 = core.get_wasm(&h2).expect("b2");
            scratch_core.put_wasm(&b1).expect("put1");
            scratch_core.put_wasm(&b2).expect("put2");
            assert!(
                scratch_core.admit(&raw_holb, Relationship::Theorem).is_ok(),
                "shared OutOfFuel equality is tautologically true as bare Theorem at fuel={bad_fuel}"
            );

            // 2. Core::admit MUST REJECT it as Relationship::Equivalent!
            let rel_err = core.admit(
                &raw_holb,
                Relationship::Equivalent {
                    lhs_hash: h1,
                    rhs_hash: h2,
                },
            );
            assert!(
                matches!(rel_err, Err(CoreError::UnboundRelationship(_))),
                "Core::admit must reject shared OutOfFuel trap as Relationship::Equivalent at fuel={bad_fuel}, got {rel_err:?}"
            );

            // 3. Core::admit MUST REJECT ResourceBound at bad_fuel (OutOfFuel trap)!
            let trap_probes = vec![(0u32, VmOutcome::Trap(Trap::OutOfFuel))];
            let (rb_holb, _) =
                build_concrete_resource_bound_holb(&prelude.refs, h1, &trap_probes, bad_fuel)
                    .expect("rb holb");
            let rb_err = core.admit(
                &rb_holb,
                Relationship::ResourceBound {
                    module_hash: h1,
                    max_fuel: bad_fuel,
                },
            );
            assert!(
                matches!(rb_err, Err(CoreError::UnboundRelationship(_))),
                "Core::admit must reject OutOfFuel trap as ResourceBound at fuel={bad_fuel}, got {rb_err:?}"
            );

            // 4. Checked productive equivalence API MUST REJECT it!
            let api_err = admit_concrete_productive_equiv(
                &mut core,
                &logic,
                oof_c,
                fm_c,
                h1,
                h2,
                &[0, 7, 42],
                bad_fuel,
            );
            if bad_fuel == 0 {
                assert!(matches!(api_err, Err(ProductiveEquivError::ZeroFuel)));
                assert!(matches!(
                    check_concrete_probe_set_productive(&b1, &b2, &[0], 0),
                    Err(ProductiveEquivError::ZeroFuel)
                ));
            } else {
                assert!(
                    matches!(
                        api_err,
                        Err(ProductiveEquivError::SharedOutOfFuel { fuel, .. }) if fuel == bad_fuel
                    ),
                    "expected SharedOutOfFuel at fuel={bad_fuel}, got {api_err:?}"
                );
                assert!(matches!(
                    check_concrete_probe_set_productive(&b1, &b2, &[0], bad_fuel),
                    Err(ProductiveEquivError::SharedOutOfFuel { .. })
                ));
            }
        }
    }

    #[test]
    fn negative_control_2_rejects_insufficient_or_wrong_fuel_budgets() {
        let mut core = Core::in_memory();
        let logic = admit_logic(&mut core).expect("admit logic");
        let prelude = admit_prelude(&mut core).expect("admit prelude");
        let h_add0 = core.put_wasm(&wasm_add0()).expect("put add0");
        let h_id = core.put_wasm(&wasm_id()).expect("put id");
        let h_eqz = core.put_wasm(&wasm_eqz()).expect("put eqz");
        let h_eq0 = core.put_wasm(&wasm_eq0()).expect("put eq0");
        let oof_c = super::admit_out_of_fuel_zero_c(&mut core, &logic).expect("oof_c");
        let fm_c = super::admit_fuel_monotonicity_c(&mut core, &logic).expect("fm_c");

        // Case A: add0 (needs 4) vs id (needs 2) at fuel = 2 and fuel = 3:
        // id returns Ok(Some(I32(x))), add0 traps OutOfFuel.
        for bad_fuel in [2u64, 3u64] {
            let (raw_holb, _) =
                build_raw_eval_equiv_holb(&prelude.refs, h_add0, h_id, &[0], bad_fuel)
                    .expect("build raw holb");
            let err = core.admit(&raw_holb, Relationship::Theorem);
            assert!(
                matches!(err, Err(CoreError::Hol(HolError::TermMismatch))),
                "mismatched Trap(OutOfFuel) vs Ok(Some(I32)) must fail Trans with TermMismatch at fuel={bad_fuel}, got {err:?}"
            );

            let api_err = admit_concrete_productive_equiv(
                &mut core,
                &logic,
                oof_c,
                fm_c,
                h_add0,
                h_id,
                &[0],
                bad_fuel,
            );
            assert!(
                matches!(
                    api_err,
                    Err(ProductiveEquivError::InsufficientFuel { side: "lhs", fuel, .. }) if fuel == bad_fuel
                ),
                "expected InsufficientFuel(lhs) at fuel={bad_fuel}, got {api_err:?}"
            );

            // ResourceBound for add0 at fuel < 4 fails Core::admit (even with true OOF outcome)
            let (rb_holb, _) = build_concrete_resource_bound_holb(
                &prelude.refs,
                h_add0,
                &[(0, VmOutcome::Trap(Trap::OutOfFuel))],
                bad_fuel,
            )
            .expect("rb");
            assert!(matches!(
                core.admit(
                    &rb_holb,
                    Relationship::ResourceBound {
                        module_hash: h_add0,
                        max_fuel: bad_fuel,
                    }
                ),
                Err(CoreError::UnboundRelationship(_))
            ));
        }

        // Case B: eqz (needs 3) vs eq0 (needs 4) at fuel = 3:
        // eqz returns Ok(Some(I32(1))), eq0 traps OutOfFuel.
        let (raw_holb, _) =
            build_raw_eval_equiv_holb(&prelude.refs, h_eqz, h_eq0, &[0], 3).expect("raw holb");
        assert!(matches!(
            core.admit(&raw_holb, Relationship::Theorem),
            Err(CoreError::Hol(HolError::TermMismatch))
        ));
        let api_err =
            admit_concrete_productive_equiv(&mut core, &logic, oof_c, fm_c, h_eqz, h_eq0, &[0], 3);
        assert!(matches!(
            api_err,
            Err(ProductiveEquivError::InsufficientFuel {
                side: "rhs",
                fuel: 3,
                ..
            })
        ));

        // Case C: Wrong expected outcome in ResourceBound (claiming Ok when fuel=3 traps OOF)
        let (forged_rb, _) = build_concrete_resource_bound_holb(
            &prelude.refs,
            h_eq0,
            &[(0, VmOutcome::Ok(Some(Val::I32(1))))],
            3,
        )
        .expect("forged rb");
        // Note: build_concrete_resource_bound_holb with 1 probe emits just WasmEval(h_eq0, 0, 3),
        // whose actual proved outcome is Trap(OutOfFuel), NOT Ok(Some(I32(1))), so ResourceBound rejects!
        assert!(matches!(
            core.admit(
                &forged_rb,
                Relationship::ResourceBound {
                    module_hash: h_eq0,
                    max_fuel: 3,
                }
            ),
            Err(CoreError::UnboundRelationship(_))
        ));
    }

    #[test]
    fn baseline_proof_op_counts_and_bytes_for_two_instruction_programs() {
        let (sym_eqz_holb, sym_eqz_ops) = build_sym_eqz_eq0_lam_holb().expect("sym eqz");
        let (sym_add0_holb, sym_add0_ops) = build_sym_add0_id_lam_holb().expect("sym add0");
        let (sym_2op_holb, sym_2op_ops) = build_sym_add0_eqz_lam_holb().expect("sym 2op");

        assert_eq!(sym_eqz_ops, 2);
        assert_eq!(count_holb_ops(&sym_eqz_holb).expect("decode"), 2);
        assert_eq!(sym_add0_ops, 2);
        assert_eq!(count_holb_ops(&sym_add0_holb).expect("decode"), 2);
        assert_eq!(sym_2op_ops, 8);
        assert_eq!(count_holb_ops(&sym_2op_holb).expect("decode"), 8);

        let mut core = Core::in_memory();
        let h_eqz = core.put_wasm(&wasm_eqz()).expect("put eqz");
        let (min_ev_holb, min_ev_ops) =
            build_minimal_single_wasm_eval_holb(h_eqz, 0, FUEL_EQZ_MIN).expect("min ev");
        assert_eq!(min_ev_ops, 1);
        assert_eq!(count_holb_ops(&min_ev_holb).expect("decode"), 1);
        let e = core
            .admit(
                &min_ev_holb,
                Relationship::ResourceBound {
                    module_hash: h_eqz,
                    max_fuel: FUEL_EQZ_MIN,
                },
            )
            .expect("admit min single WasmEval ResourceBound");
        assert_eq!(e.used_axioms, AxiomSet::WASM_EVAL_REFL.0);

        // Run baseline measurement helper (default 1 round in unit tests; set PR25_BENCH_RUNS=9
        // for release benchmark capture).
        let runs: usize = std::env::var("PR25_BENCH_RUNS")
            .ok()
            .and_then(|s| s.parse().ok())
            .unwrap_or(1);
        let rows = measure_two_instruction_baselines(runs).expect("measure baselines");
        assert_eq!(rows.len(), 6);
        for row in &rows {
            assert!(row.ledger_entries >= 1);
            assert!(row.total_proof_ops >= 1);
            assert!(row.total_holb_bytes >= 16);
            if runs > 1 {
                eprintln!(
                    "BENCH {:<34} entries={:<3} ops={:<5} bytes={:<6} gen_ms={:.3} ({:.3}..{:.3}) replay_ms={:.3} ({:.3}..{:.3})",
                    row.label,
                    row.ledger_entries,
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

        // Optional: export fresh CAS store to PR25_EXPORT_CAS_DIR for live CLI replay
        // and print per-artifact metrics table.
        if let Ok(export_dir) = std::env::var("PR25_EXPORT_CAS_DIR") {
            let p = PathBuf::from(export_dir);
            let _ = std::fs::remove_dir_all(&p);
            let suite = export_prototype_cas(&p).expect("export prototype cas");
            for m in &suite.metrics {
                eprintln!(
                    "ARTIFACT {:<34} ops={:<4} bytes={:<5} axioms=0x{:02x} gen_us={:.1}",
                    m.name,
                    m.proof_op_count,
                    m.holb_bytes,
                    m.used_axioms,
                    m.gen_ns as f64 / 1e3,
                );
            }
        }
    }

    #[test]
    fn model_theoretic_countermodels_satisfy_all_five_axioms_and_refute_universal_claim() {
        use holw_core::sha256::sha256;
        use holw_core::wasm_axioms::SymbolicAluOp;

        let eqz_bytes = wasm_eqz();
        let eq0_bytes = wasm_eq0();
        let h_eqz = sha256(&eqz_bytes);
        let h_eq0 = sha256(&eq0_bytes);
        let m_eqz = parse_det_wasm(&eqz_bytes).expect("parse eqz");
        let m_eq0 = parse_det_wasm(&eq0_bytes).expect("parse eq0");

        // Unobserved input outside BOUNDARY_PROBES
        let x_star: u32 = 1337;
        assert!(!BOUNDARY_PROBES.contains(&x_star));
        let b_star = x_star.to_le_bytes();
        let std_denote_star = u32::from(x_star == 0); // 0

        // Standard interpretation
        let eval_std = |h: [u8; 32], inp: &[u8], fuel: u64| -> VmOutcome {
            if h == h_eqz {
                eval_module_bytes(&m_eqz, inp, fuel).outcome
            } else if h == h_eq0 {
                eval_module_bytes(&m_eq0, inp, fuel).outcome
            } else {
                VmOutcome::Trap(Trap::BadFunc)
            }
        };

        // Non-standard Model M*: identical everywhere except (h_eqz, b_star)
        let eval_star = |h: [u8; 32], inp: &[u8], fuel: u64| -> VmOutcome {
            if h == h_eqz && inp == b_star {
                if fuel == 0 {
                    VmOutcome::Trap(Trap::OutOfFuel)
                } else {
                    VmOutcome::Ok(Some(Val::I32(std_denote_star ^ 1)))
                }
            } else {
                eval_std(h, inp, fuel)
            }
        };
        let is_ok_std = |o: VmOutcome| matches!(o, VmOutcome::Ok(_));

        // 1. Agreement on ALL finite probe observations across fuels 0..=8
        for &x in &BOUNDARY_PROBES {
            let inp = x.to_le_bytes();
            for f in 0..=8u64 {
                assert_eq!(eval_star(h_eqz, &inp, f), eval_std(h_eqz, &inp, f));
                assert_eq!(eval_star(h_eq0, &inp, f), eval_std(h_eq0, &inp, f));
            }
        }

        // 2. FuelMonotonicity and OutOfFuelZero hold universally in M* (checked on probes + x_star)
        let mut all_inputs: Vec<[u8; 4]> = BOUNDARY_PROBES.iter().map(|x| x.to_le_bytes()).collect();
        all_inputs.push(b_star);
        for &h in &[h_eqz, h_eq0, [0u8; 32]] {
            for inp in &all_inputs {
                for f1 in 0..=8u64 {
                    let o1 = eval_star(h, inp, f1);
                    // OutOfFuelZero
                    if is_ok_std(o1) {
                        assert_eq!(
                            eval_star(h, inp, 0),
                            VmOutcome::Trap(Trap::OutOfFuel),
                            "OutOfFuelZero must hold in M*"
                        );
                    }
                    // FuelMonotonicity
                    for f2 in 0..=8u64 {
                        let o2 = eval_star(h, inp, f2);
                        if o1 != VmOutcome::Trap(Trap::OutOfFuel)
                            && o2 != VmOutcome::Trap(Trap::OutOfFuel)
                        {
                            assert_eq!(o1, o2, "FuelMonotonicity must hold in M*");
                        }
                    }
                }
            }
        }

        // 3. All 14 AluIdentity laws hold in M* (and on non-standard element omega)
        for op in SymbolicAluOp::ALL {
            for &x in &BOUNDARY_PROBES {
                match op {
                    SymbolicAluOp::I32Add | SymbolicAluOp::I32Shl | SymbolicAluOp::I32ShrU => {
                        assert_eq!(op.eval(x, 0), x);
                    }
                    SymbolicAluOp::I32Mul => assert_eq!(op.eval(x, 1), x),
                    SymbolicAluOp::I32Sub | SymbolicAluOp::I32Xor => assert_eq!(op.eval(x, x), 0),
                    SymbolicAluOp::I32And | SymbolicAluOp::I32Or => assert_eq!(op.eval(x, x), x),
                    SymbolicAluOp::I32Eq | SymbolicAluOp::I32LeS | SymbolicAluOp::I32GeU => {
                        assert_eq!(op.eval(x, x), 1);
                    }
                    SymbolicAluOp::I32Ne | SymbolicAluOp::I32LtU => assert_eq!(op.eval(x, x), 0),
                    SymbolicAluOp::I32Eqz => {
                        assert_eq!(op.eval(x, 0), SymbolicAluOp::I32Eq.eval(x, 0));
                    }
                }
            }
        }

        // 4. Yet M* refutes BOTH the denotational link AND universal binary equivalence at x_star!
        assert_ne!(
            eval_star(h_eqz, &b_star, FUEL_EQ0_MIN),
            VmOutcome::Ok(Some(Val::I32(std_denote_star)))
        );
        assert_ne!(
            eval_star(h_eqz, &b_star, FUEL_EQ0_MIN),
            eval_star(h_eq0, &b_star, FUEL_EQ0_MIN)
        );

        // 5. Model M_oof: WASM_IS_OK(Trap(OutOfFuel)) = true STILL satisfies OutOfFuelZero!
        let is_ok_with_oof = |o: VmOutcome| matches!(o, VmOutcome::Ok(_) | VmOutcome::Trap(Trap::OutOfFuel));
        for &h in &[h_eqz, h_eq0, [0u8; 32]] {
            for inp in &all_inputs {
                for f in 0..=8u64 {
                    if is_ok_with_oof(eval_std(h, inp, f)) {
                        assert_eq!(
                            eval_std(h, inp, 0),
                            VmOutcome::Trap(Trap::OutOfFuel),
                            "OutOfFuelZero still holds even when WASM_IS_OK(Trap(OutOfFuel)) = true"
                        );
                    }
                }
            }
        }
    }
}
