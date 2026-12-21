//! PR-39: Untrusted prover-side composite checker dispatch, automatic fallback
//! to native Rust `K_0`, 34-probe polynomial equivalence provers (`K_0` `.holb`
//! vs `K_1.wasm`/`K_2.wasm` `WCHK`), and `K_0 -> K_1 -> K_2` bootstrap helpers.
//!
//! `core/` NEVER implements a linear fallback chain: it performs one O(1)
//! lookup by `checker_id` and rejects cleanly if the named checker does not
//! return `Accept (1)`. All fallback logic (`Fallback (2)` / `Reject (0)` ->
//! synthesize `.holb` proof for `K_0`) lives strictly here on the untrusted
//! prover side.

#[path = "../../checkers/poly34_checker.rs"]
pub mod poly34_checker;

use archive_theories::detvm_k1::admit_k1_unconditional_soundness;
use archive_theories::detvm_k2::admit_k2_unconditional_soundness;
use archive_theories::detvm_sem::{admit_detvm_sem, DetVmSemHashes};
use poly34_checker::{emit_k2_schedule_checker_wasm, K2Schedule};
use archive_theories::logic::{mk_lam, Step, TheoryArena, TheoryProof};
use archive_theories::prov_holw::{
    admit_checker_eval_rollout_switch_dominance, mk_poly34_agrees_app, mk_poly34_agrees_body,
    register_prov_holw_sigs, ProvHolwHashes, POLY34_PROBE_COUNT,
};
use holw_core::core::{Core, CoreError};
use holw_core::hol::{
    FoundationalAxiomKind, HolArena, HolError, TermId, TermKind, CONST_WASM_STEP,
};
use holw_core::holb::{encode_term_canonical, encode_wchk, hash_thm_concl};
use holw_core::relation::{AdmitEntry, Relationship};
use holw_core::sha256::Hash;
use holw_core::wasm_axioms::{SymbolicAluOp, WasmAxiomKind};

pub use poly34_checker::{
    build_checker_vm_input, emit_k1_poly34_checker_wasm, emit_k2_fast_horner_checker_wasm,
    encode_poly34_cert, run_checker_wasm, K1_POLY34_DEFAULT_FUEL, K2_POLY34_DEFAULT_FUEL,
    POLY34_AGREES_CONST_ID, POLY34_CERT_BYTES_LEN, POLY34_CERT_MAGIC,
};

// ============================================================================
// 34-Probe Univariate Polynomial Expression AST (`WASM_STEP` / `U32`)
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Poly34Expr {
    Var,
    Const(u32),
    Bin(SymbolicAluOp, Box<Poly34Expr>, Box<Poly34Expr>),
}

impl Poly34Expr {
    #[allow(clippy::should_implement_trait)]
    pub fn add(lhs: Self, rhs: Self) -> Self {
        Self::Bin(SymbolicAluOp::I32Add, Box::new(lhs), Box::new(rhs))
    }
    #[allow(clippy::should_implement_trait)]
    pub fn sub(lhs: Self, rhs: Self) -> Self {
        Self::Bin(SymbolicAluOp::I32Sub, Box::new(lhs), Box::new(rhs))
    }
    #[allow(clippy::should_implement_trait)]
    pub fn mul(lhs: Self, rhs: Self) -> Self {
        Self::Bin(SymbolicAluOp::I32Mul, Box::new(lhs), Box::new(rhs))
    }
    pub fn xor(lhs: Self, rhs: Self) -> Self {
        Self::Bin(SymbolicAluOp::I32Xor, Box::new(lhs), Box::new(rhs))
    }
    pub fn and(lhs: Self, rhs: Self) -> Self {
        Self::Bin(SymbolicAluOp::I32And, Box::new(lhs), Box::new(rhs))
    }
    pub fn or(lhs: Self, rhs: Self) -> Self {
        Self::Bin(SymbolicAluOp::I32Or, Box::new(lhs), Box::new(rhs))
    }

    /// Canonical Horner form: `c_0 + x * (c_1 + x * (... + x * c_d))`.
    pub fn horner(coeffs: &[u32]) -> Self {
        if coeffs.is_empty() {
            return Self::Const(0);
        }
        let mut acc = Self::Const(coeffs[coeffs.len() - 1]);
        for &c in coeffs[..coeffs.len() - 1].iter().rev() {
            acc = Self::add(Self::Const(c), Self::mul(Self::Var, acc));
        }
        acc
    }

    /// Syntactically distinct equivalent polynomial formed by splitting every
    /// coefficient `c_i = a_i + b_i (mod 2^32)` into two independent Horner
    /// chains `Horner(a) + Horner(b)`.
    pub fn split_horner_sum(coeffs: &[u32], seed: u32) -> Self {
        let mut a = Vec::with_capacity(coeffs.len());
        let mut b = Vec::with_capacity(coeffs.len());
        let mut st = seed.wrapping_mul(0x9e37_79b9).wrapping_add(1);
        for &c in coeffs {
            st = st.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
            let ai = st;
            let bi = c.wrapping_sub(ai);
            a.push(ai);
            b.push(bi);
        }
        Self::add(Self::horner(&a), Self::horner(&b))
    }

    pub fn eval(&self, x: u32) -> u32 {
        match self {
            Self::Var => x,
            Self::Const(c) => *c,
            Self::Bin(op, l, r) => op.eval(l.eval(x), r.eval(x)),
        }
    }

    pub fn eval_34_probes(&self) -> [u32; 34] {
        core::array::from_fn(|i| self.eval(i as u32))
    }

    pub fn to_hol_body(&self, a: &mut HolArena, x_tm: TermId) -> TermId {
        match self {
            Self::Var => x_tm,
            Self::Const(c) => a.intern_term(TermKind::U32Lit(*c)),
            Self::Bin(op, l, r) => {
                let lt = l.to_hol_body(a, x_tm);
                let rt = r.to_hol_body(a, x_tm);
                let step_c = a.mk_const0(CONST_WASM_STEP);
                let op_lit = a.intern_term(TermKind::U32Lit(u32::from(op.opcode_byte())));
                let s1 = a.mk_app(step_c, op_lit);
                let s2 = a.mk_app(s1, lt);
                a.mk_app(s2, rt)
            }
        }
    }

    pub fn to_hol_lambda(&self, a: &mut HolArena) -> TermId {
        let tu32 = a.ty_u32();
        let vx = a.mk_fvar(0, tu32);
        let body = self.to_hol_body(a, vx);
        mk_lam(a, 0, tu32, body)
    }
}

/// Computes the canonical `C_POLY34_AGREES p_lam q_lam` claim bytes and exact
/// canonical `thm_hash` (`hash_thm_concl`).
pub fn poly34_claim_bytes_and_hash(
    p: &Poly34Expr,
    q: &Poly34Expr,
) -> Result<(Vec<u8>, Hash), HolError> {
    let mut a = TheoryArena::new();
    register_prov_holw_sigs(&mut a);
    let p_lam = p.to_hol_lambda(&mut a);
    let q_lam = q.to_hol_lambda(&mut a);
    let claim = mk_poly34_agrees_app(&mut a, p_lam, q_lam);
    let bytes = encode_term_canonical(&a, claim)?;
    let hash = hash_thm_concl(&a, claim)?;
    Ok((bytes, hash))
}

/// Evaluates `expr(x)` inside `TheoryProof`, deriving `⊢ expr_body[U32Lit(x)] = U32Lit(val)`.
fn eval_poly_expr_in_tp(tp: &mut TheoryProof<'_>, expr: &Poly34Expr, x: u32) -> (Step, u32) {
    match expr {
        Poly34Expr::Var => {
            let lx = tp.arena_mut().intern_term(TermKind::U32Lit(x));
            (tp.refl(lx), x)
        }
        Poly34Expr::Const(c) => {
            let lc = tp.arena_mut().intern_term(TermKind::U32Lit(*c));
            (tp.refl(lc), *c)
        }
        Poly34Expr::Bin(op, l, r) => {
            let (sl, vl) = eval_poly_expr_in_tp(tp, l, x);
            let (sr, vr) = eval_poly_expr_in_tp(tp, r, x);
            let step_head = {
                let a = tp.arena_mut();
                let sc = a.mk_const0(CONST_WASM_STEP);
                let ol = a.intern_term(TermKind::U32Lit(u32::from(op.opcode_byte())));
                a.mk_app(sc, ol)
            };
            let eq_lits = tp.app2_eq(step_head, sl, sr);
            let out = op.eval(vl, vr);
            let ax_concl = {
                let a = tp.arena_mut();
                let tu32 = a.ty_u32();
                let sc = a.mk_const0(CONST_WASM_STEP);
                let ol = a.intern_term(TermKind::U32Lit(u32::from(op.opcode_byte())));
                let la = a.intern_term(TermKind::U32Lit(vl));
                let lb = a.intern_term(TermKind::U32Lit(vr));
                let lo = a.intern_term(TermKind::U32Lit(out));
                let t1 = a.mk_app(sc, ol);
                let t2 = a.mk_app(t1, la);
                let lhs = a.mk_app(t2, lb);
                a.mk_eq_typed(tu32, lhs, lo)
            };
            let ax = tp.foundational_axiom(
                FoundationalAxiomKind::Wasm(WasmAxiomKind::AluStepEval {
                    op: *op,
                    a: vl,
                    b: vr,
                }),
                ax_concl,
            );
            (tp.trans(eq_lits, ax), out)
        }
    }
}

/// Proves `⊢ C_POLY34_AGREES p q` purely via native Rust `K_0` `.holb`
/// derivations across all 34 probes `x = 0..34`.
///
/// Produces the **bit-identical `thm_hash`** as `build_poly34_wchk`!
pub fn prove_poly34_agrees_k0_holb(
    h: &ProvHolwHashes,
    p: &Poly34Expr,
    q: &Poly34Expr,
) -> Result<(Vec<u8>, Hash, usize), String> {
    let mut a = TheoryArena::new();
    register_prov_holw_sigs(&mut a);
    let (tu32, b) = (a.ty_u32(), a.ty_bool());
    let u32_u32 = a.ty_fun(tu32, tu32);
    let p_lam = p.to_hol_lambda(&mut a);
    let q_lam = q.to_hol_lambda(&mut a);

    let unf_concl = {
        let vp = a.mk_fvar(0, u32_u32);
        let vq = a.mk_fvar(1, u32_u32);
        let lhs = mk_poly34_agrees_app(&mut a, vp, vq);
        let rhs = mk_poly34_agrees_body(&mut a, vp, vq);
        a.mk_eq_typed(b, lhs, rhs)
    };

    let mut tp = TheoryProof::new(&mut a);
    let mut probe_eqs = Vec::with_capacity(POLY34_PROBE_COUNT as usize);
    for x in 0..POLY34_PROBE_COUNT {
        let lx = tp.arena_mut().intern_term(TermKind::U32Lit(x));
        let bp = tp.beta(p_lam, lx);
        let (ep, vp) = eval_poly_expr_in_tp(&mut tp, p, x);
        let p_eq = tp.trans(bp, ep);

        let bq = tp.beta(q_lam, lx);
        let (eq, vq) = eval_poly_expr_in_tp(&mut tp, q, x);
        let q_eq = tp.trans(bq, eq);
        if vp != vq {
            return Err(format!("polynomials disagree at probe x={x}: {vp} != {vq}"));
        }
        let q_sym = tp.sym(q_eq);
        probe_eqs.push(tp.trans(p_eq, q_sym));
    }

    let mut conj_step = probe_eqs[probe_eqs.len() - 1];
    for &st in probe_eqs[..probe_eqs.len() - 1].iter().rev() {
        conj_step = tp.conj(&h.logic, st, conj_step);
    }

    let r_unf = tp.ref_thm_concl(h.poly34_agrees_unfold, unf_concl);
    let u_pq = tp.inst_term(r_unf, vec![(0, u32_u32, p_lam), (1, u32_u32, q_lam)]);
    let goal = tp.eq_mp_rev(u_pq, conj_step);
    let expected_hash = hash_thm_concl(tp.arena(), goal.concl).map_err(|e| format!("{e:?}"))?;
    let op_count = tp.ops().len();
    let holb = tp.encode_holb().map_err(|e| format!("{e:?}"))?;
    Ok((holb, expected_hash, op_count))
}

/// Builds a compact `WCHK` proof envelope for `C_POLY34_AGREES p q` dispatched
/// to registered checker `checker_id >= 1` (`K_1.wasm` or `K_2.wasm`).
///
/// Produces the **bit-identical `thm_hash`** as `prove_poly34_agrees_k0_holb`!
pub fn build_poly34_wchk(
    checker_id: u32,
    fuel: u64,
    p: &Poly34Expr,
    q: &Poly34Expr,
) -> Result<(Vec<u8>, Hash), String> {
    let probes_p = p.eval_34_probes();
    let probes_q = q.eval_34_probes();
    if probes_p != probes_q {
        return Err("polynomials disagree on 34 probes".to_owned());
    }
    let cert = encode_poly34_cert(&probes_p);
    let mut a = TheoryArena::new();
    register_prov_holw_sigs(&mut a);
    let p_lam = p.to_hol_lambda(&mut a);
    let q_lam = q.to_hol_lambda(&mut a);
    let claim = mk_poly34_agrees_app(&mut a, p_lam, q_lam);
    let expected_hash = hash_thm_concl(&a, claim).map_err(|e| format!("{e:?}"))?;
    let wchk = encode_wchk(&a, checker_id, fuel, claim, &[], &[], &cert)
        .map_err(|e| format!("{e:?}"))?;
    Ok((wchk, expected_hash))
}

// ============================================================================
// Prover-Side Dispatch & Automatic Fallback to `K_0` (Strictly Outside `core/`)
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompositeAdmitOutcome {
    pub entry: AdmitEntry,
    pub used_fallback: bool,
    pub attempted_checker_id: u32,
    pub fallback_reason: Option<String>,
}

/// Attempts checked admission under registered checker `checker_id >= 1` via
/// `Core::admit_with_checker`. If `core/` returns `CheckerFallback` (`2`) or
/// `CheckerRejected` (`0`), falls back strictly on the untrusted prover side
/// to synthesizing a standard `.holb` proof admitted by native Rust `K_0`!
pub fn admit_with_prover_fallback<F>(
    core: &mut Core,
    wchk_blob: &[u8],
    rel: Relationship,
    attempted_checker_id: u32,
    build_k0_fallback_holb: F,
) -> Result<CompositeAdmitOutcome, CoreError>
where
    F: FnOnce() -> Result<Vec<u8>, CoreError>,
{
    match core.admit_with_checker(wchk_blob, rel.clone()) {
        Ok(entry) => Ok(CompositeAdmitOutcome {
            entry,
            used_fallback: false,
            attempted_checker_id,
            fallback_reason: None,
        }),
        Err(CoreError::CheckerFallback { checker_id }) => {
            let holb = build_k0_fallback_holb()?;
            let entry = core.admit(&holb, rel)?;
            Ok(CompositeAdmitOutcome {
                entry,
                used_fallback: true,
                attempted_checker_id,
                fallback_reason: Some(format!("checker {checker_id} returned Fallback (2)")),
            })
        }
        Err(CoreError::CheckerRejected { checker_id, code }) => {
            let holb = build_k0_fallback_holb()?;
            let entry = core.admit(&holb, rel)?;
            Ok(CompositeAdmitOutcome {
                entry,
                used_fallback: true,
                attempted_checker_id,
                fallback_reason: Some(format!("checker {checker_id} returned Reject ({code})")),
            })
        }
        Err(other) => Err(other),
    }
}

/// Convenience prover-side wrapper for `C_POLY34_AGREES p q`: tries the fast
/// `checker_id >= 1` `WCHK` path first and transparently falls back to `K_0`
/// `.holb` if the checker returns `Fallback` (`2`) (e.g. an out-of-fragment
/// polynomial op like `I32Or`, or non-Horner AST on a Horner-only schedule).
pub fn admit_poly34_with_fallback(
    core: &mut Core,
    h: &ProvHolwHashes,
    checker_id: u32,
    fuel: u64,
    p: &Poly34Expr,
    q: &Poly34Expr,
) -> Result<CompositeAdmitOutcome, String> {
    let (wchk, expected_hash) = build_poly34_wchk(checker_id, fuel, p, q)?;
    let out = admit_with_prover_fallback(core, &wchk, Relationship::Theorem, checker_id, || {
        let (holb, k0_hash, _) = prove_poly34_agrees_k0_holb(h, p, q)
            .map_err(|_| CoreError::UnboundRelationship("k0 poly34 fallback failed"))?;
        if k0_hash != expected_hash {
            return Err(CoreError::ReplayMismatch("k0 fallback hash mismatch"));
        }
        Ok(holb)
    })
    .map_err(|e| format!("{e}"))?;
    if out.entry.thm_hash != expected_hash {
        return Err("admitted theorem hash mismatch".to_owned());
    }
    Ok(out)
}

// ============================================================================
// `K_0 -> K_1 -> K_2` Registration & `K_0` `RefThm` Consumer Helpers
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RegisteredCompositeChecker {
    semantics: DetVmSemHashes,
    pub checker_id: u32,
    pub checker_hash: Hash,
    pub soundness_thm_hash: Hash,
    pub switch_thm_hash: Hash,
    pub register_entry: AdmitEntry,
}

struct WitnessVmInputs {
    valid: Vec<u8>,
    reject: Vec<u8>,
    fallback: Vec<u8>,
}

fn build_witness_vm_inputs() -> Result<WitnessVmInputs, String> {
    // Valid Horner vs split-Horner witness pair (degree 4)
    let coeffs = [7u32, 11, 19, 23, 31];
    let p = Poly34Expr::horner(&coeffs);
    let q = Poly34Expr::split_horner_sum(&coeffs, 42);
    let (valid_claim_bytes, valid_claim_hash) =
        poly34_claim_bytes_and_hash(&p, &q).map_err(|e| format!("{e:?}"))?;
    let valid_cert = encode_poly34_cert(&p.eval_34_probes());
    let valid_input = build_checker_vm_input(&valid_claim_hash, &valid_claim_bytes, &valid_cert);

    // Reject witness: flip 1 probe in cert
    let mut bad_probes = p.eval_34_probes();
    bad_probes[17] = bad_probes[17].wrapping_add(1);
    let bad_cert = encode_poly34_cert(&bad_probes);
    let reject_input = build_checker_vm_input(&valid_claim_hash, &valid_claim_bytes, &bad_cert);

    // Fallback witness: non-polynomial claim `TRUE`
    let mut fa = HolArena::new();
    let tr = fa.mk_true();
    let fb_claim_bytes = encode_term_canonical(&fa, tr).map_err(|e| format!("{e:?}"))?;
    let fb_claim_hash = hash_thm_concl(&fa, tr).map_err(|e| format!("{e:?}"))?;
    let fallback_input = build_checker_vm_input(&fb_claim_hash, &fb_claim_bytes, &valid_cert);

    Ok(WitnessVmInputs {
        valid: valid_input,
        reject: reject_input,
        fallback: fallback_input,
    })
}

fn training_cost(wasm: &[u8]) -> Result<u64, String> {
    let mut fuel = 0;
    for (p, q) in generate_poly34_benchmark_corpus(4, 9) {
        let (claim, hash) = poly34_claim_bytes_and_hash(&p, &q).map_err(|e| format!("claim: {e:?}"))?;
        let input = build_checker_vm_input(&hash, &claim, &encode_poly34_cert(&p.eval_34_probes()));
        let (out, used) = run_checker_wasm(wasm, &input, K2_POLY34_DEFAULT_FUEL).map_err(|e| format!("run: {e:?}"))?;
        if out != holw_sdk::detwasm::VmOutcome::Ok(Some(holw_sdk::detwasm::Val::I32(1))) {
            return Err(format!("training verdict: {out:?}"));
        }
        fuel += used;
    }
    Ok(fuel)
}

/// Benchmark every schedule, then choose the lowest-fuel candidate for which
/// we have a proof constructor. A fast unverified candidate never authorizes
/// itself, and a failed proof is fatal rather than a request for a bridge.
pub fn search_k2_schedule() -> Result<(K2Schedule, Vec<u8>, u64), String> {
    let mut best = None;
    for schedule in K2Schedule::ALL {
        let wasm = emit_k2_schedule_checker_wasm(schedule).map_err(|e| format!("emit: {e:?}"))?;
        let cost = training_cost(&wasm)?;
        if schedule.has_rpn_proof() && best.as_ref().is_none_or(|&(_, _, prev)| cost < prev) {
            best = Some((schedule, wasm, cost));
        }
    }
    best.ok_or_else(|| "no certifiable checker schedule".into())
}

fn rollout(core: &mut Core, candidate: Hash, parent: Hash, new: u64, old: u64) -> Result<Hash, String> {
    // One sweep is four training jobs. Costs are in 1024-fuel units, rounded
    // up. A fixed deployment horizon charges both checking and installation.
    admit_checker_eval_rollout_switch_dominance(
        core, candidate, parent, 10_000, 10, 25, 4, new.div_ceil(1024), 4, old.div_ceil(1024), 1,
    ).map(|(h, _)| h).map_err(|e| format!("checker rollout: {e}"))
}

fn k0_training_cost(h: &ProvHolwHashes) -> Result<u64, String> {
    // The deployment tariff for one native HOL inference is 64 VM fuel.
    generate_poly34_benchmark_corpus(4, 9).iter().try_fold(0, |total, (p, q)| {
        let (_, _, ops) = prove_poly34_agrees_k0_holb(h, p, q).map_err(|e| format!("K_0 training: {e:?}"))?;
        Ok(total + 64 * ops as u64)
    })
}

/// Puts `K_1.wasm` in CAS, proves its soundness against `Prov_HOLW`,
/// proves strict continuation-utility dominance (`C_SWITCH_ROLLOUT_CLAIM`), and
/// registers `K_1` at `checker_id = 1` (`parent_checker_id = 0`).
pub fn register_k1_poly34_checker(
    core: &mut Core,
    h: &ProvHolwHashes,
) -> Result<RegisteredCompositeChecker, String> {
    let k1_wasm = emit_k1_poly34_checker_wasm().map_err(|e| format!("emit K_1: {e:?}"))?;
    let k1_hash = core.put_wasm(&k1_wasm).map_err(|e| format!("put K_1: {e}"))?;
    let wits = build_witness_vm_inputs()?;

    let semantics = admit_detvm_sem(core, h).map_err(|e| format!("DetVm semantics: {e}"))?;
    let soundness_thm_hash = admit_k1_unconditional_soundness(
        core, &semantics, k1_hash, &k1_wasm, &wits.valid, K1_POLY34_DEFAULT_FUEL, &wits.reject, &wits.fallback,
    ).map_err(|e| format!("K_1 proof: {e}"))?;
    let switch_thm_hash = rollout(core, k1_hash, [0; 32], training_cost(&k1_wasm)?, k0_training_cost(h)?)?;
    let (checker_id, register_entry) = core
        .register_checker(k1_hash, soundness_thm_hash, switch_thm_hash, 0)
        .map_err(|e| format!("register K_1: {e}"))?;

    Ok(RegisteredCompositeChecker {
        checker_id,
        checker_hash: k1_hash,
        semantics,
        soundness_thm_hash,
        switch_thm_hash,
        register_entry,
    })
}

// Preserve the original API for callers; registration now uses the selected
// certified schedule, not necessarily the legacy fast Horner emitter.
pub use register_k2_poly34_checker as register_k2_fast_horner_checker;

/// Puts the selected RPN schedule in CAS and proves direct soundness,
/// citing a `K_1`-certified polynomial theorem via `ProofOp::RefThm`, proves
/// strict continuation-utility dominance, and registers `K_2` with `parent_checker_id = 1`.
pub fn register_k2_poly34_checker(
    core: &mut Core,
    h: &ProvHolwHashes,
    k1: &RegisteredCompositeChecker,
    k1_certified_thm_hash: Hash,
    k1_certified_p: &Poly34Expr,
    k1_certified_q: &Poly34Expr,
) -> Result<RegisteredCompositeChecker, String> {
    let (_, expected) = poly34_claim_bytes_and_hash(k1_certified_p, k1_certified_q).map_err(|e| format!("parent claim: {e:?}"))?;
    if *h != k1.semantics.prov || expected != k1_certified_thm_hash || core.by_thm(&expected).is_none_or(|e| e.checker_id != k1.checker_id) {
        return Err("missing K_1-certified training witness".into());
    }
    let (_, k2_wasm, cost) = search_k2_schedule()?;
    let k2_hash = core.put_wasm(&k2_wasm).map_err(|e| format!("put K_2: {e}"))?;
    let wits = build_witness_vm_inputs()?;
    let soundness_thm_hash = admit_k2_unconditional_soundness(
        core, &k1.semantics, &k2_wasm, expected, [&wits.valid, &wits.reject, &wits.fallback], K2_POLY34_DEFAULT_FUEL,
    ).map_err(|e| format!("K_2 proof: {e}"))?;
    let k1_wasm = emit_k1_poly34_checker_wasm().map_err(|e| format!("emit K_1: {e:?}"))?;
    let switch_thm_hash = rollout(core, k2_hash, k1.checker_hash, cost, training_cost(&k1_wasm)?)?;

    let (checker_id, register_entry) = core
        .register_checker(
            k2_hash,
            soundness_thm_hash,
            switch_thm_hash,
            k1.checker_id,
        )
        .map_err(|e| format!("register K_2: {e}"))?;

    Ok(RegisteredCompositeChecker {
        checker_id,
        checker_hash: k2_hash,
        semantics: k1.semantics,
        soundness_thm_hash,
        switch_thm_hash,
        register_entry,
    })
}

/// Builds a `K_0` `.holb` proof that cites a `K_1`- (or `K_2`-) admitted
/// `C_POLY34_AGREES p q` theorem in O(1) via `ProofOp::RefThm` and extracts
/// a concrete probe equality `⊢ p(0) = q(0)` (proving live cross-checker composition!).
pub fn build_k0_consumer_extract_probe0_holb(
    h: &ProvHolwHashes,
    poly_thm_hash: Hash,
    p: &Poly34Expr,
    q: &Poly34Expr,
) -> Result<(Vec<u8>, Hash), HolError> {
    let mut a = TheoryArena::new();
    register_prov_holw_sigs(&mut a);
    let (tu32, b) = (a.ty_u32(), a.ty_bool());
    let u32_u32 = a.ty_fun(tu32, tu32);
    let p_lam = p.to_hol_lambda(&mut a);
    let q_lam = q.to_hol_lambda(&mut a);
    let poly_concl = mk_poly34_agrees_app(&mut a, p_lam, q_lam);
    let unf_concl = {
        let vp = a.mk_fvar(0, u32_u32);
        let vq = a.mk_fvar(1, u32_u32);
        let lhs = mk_poly34_agrees_app(&mut a, vp, vq);
        let rhs = mk_poly34_agrees_body(&mut a, vp, vq);
        a.mk_eq_typed(b, lhs, rhs)
    };

    let mut tp = TheoryProof::new(&mut a);
    let r_poly = tp.ref_thm_concl(poly_thm_hash, poly_concl);
    let r_unf = tp.ref_thm_concl(h.poly34_agrees_unfold, unf_concl);
    let u_pq = tp.inst_term(r_unf, vec![(0, u32_u32, p_lam), (1, u32_u32, q_lam)]);
    let body = tp.eq_mp(u_pq, r_poly);
    let probe0_eq = tp.conj_l(&h.logic, body);
    let expected_hash = hash_thm_concl(tp.arena(), probe0_eq.concl)?;
    let holb = tp.encode_holb()?;
    Ok((holb, expected_hash))
}

/// Generates `count` distinct degree-`degree` (`<= 32`) 34-probe polynomial
/// equivalence pairs `(Horner(c), Horner(a) + Horner(b))` deterministically.
pub fn generate_poly34_benchmark_corpus(count: usize, degree: usize) -> Vec<(Poly34Expr, Poly34Expr)> {
    assert!(degree <= 32, "degree must be <= 32 for 34-probe fragment");
    let mut out = Vec::with_capacity(count);
    let mut state = 0x5052_3339_c0de_cafeu64;
    for idx in 0..count {
        let mut coeffs = Vec::with_capacity(degree + 1);
        for _ in 0..=degree {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            coeffs.push((state as u32) & 0x00ff_ffff);
        }
        let p = Poly34Expr::horner(&coeffs);
        let q = Poly34Expr::split_horner_sum(&coeffs, (idx as u32).wrapping_add(17));
        debug_assert_eq!(p.eval_34_probes(), q.eval_34_probes());
        out.push((p, q));
    }
    out
}

#[cfg(test)]
mod tests {
    use std::fs;
    use std::path::PathBuf;
    use std::sync::atomic::{AtomicU64, Ordering};

    use archive_theories::prov_holw::admit_prov_holw;
    use holw_core::core::{Core, CoreError};
    use holw_core::hol::HolArena;
    use holw_core::holb::{encode_term_canonical, encode_wchk, hash_thm_concl};
    use holw_core::relation::Relationship;
    use holw_sdk::detwasm::{Val, VmOutcome};

    use super::*;

    static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

    fn temp_dir(tag: &str) -> PathBuf {
        let n = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let d = std::env::temp_dir().join(format!("holw_pr39_comp_{tag}_{}_{n}", std::process::id()));
        let _ = fs::remove_dir_all(&d);
        fs::create_dir_all(&d).expect("mkdir");
        d
    }

    #[test]
    fn k1_and_k2_wasm_verdicts_bind_claim_bytes_strictly() {
        let k1 = emit_k1_poly34_checker_wasm().expect("emit k1");
        let horner = emit_k2_fast_horner_checker_wasm().expect("emit Horner candidate");
        let (selected, k2, cost) = search_k2_schedule().expect("search K_2");
        assert_ne!(k1, k2);
        assert!(selected.has_rpn_proof());
        assert_eq!(training_cost(&k2).unwrap(), cost);
        for candidate in K2Schedule::ALL {
            let code = emit_k2_schedule_checker_wasm(candidate).unwrap();
            let fuel = training_cost(&code).unwrap();
            println!("{}: {fuel} fuel, proof available: {}", candidate.name(), candidate.has_rpn_proof());
            if candidate.has_rpn_proof() { assert!(cost <= fuel); }
        }

        let coeffs = [3u32, 5, 7, 11, 13, 17, 19, 23, 29];
        let p = Poly34Expr::horner(&coeffs);
        let q = Poly34Expr::split_horner_sum(&coeffs, 99);
        let (claim_bytes, claim_hash) = poly34_claim_bytes_and_hash(&p, &q).expect("claim");
        let cert = encode_poly34_cert(&p.eval_34_probes());
        let valid_in = build_checker_vm_input(&claim_hash, &claim_bytes, &cert);

        let (o1, f1) = run_checker_wasm(&k1, &valid_in, K1_POLY34_DEFAULT_FUEL).expect("run k1");
        let (o2, f2) = run_checker_wasm(&k2, &valid_in, K2_POLY34_DEFAULT_FUEL).expect("run k2");
        assert_eq!(o1, VmOutcome::Ok(Some(Val::I32(1))));
        assert_eq!(o2, VmOutcome::Ok(Some(Val::I32(1))));
        assert!(f2 < f1, "K_2 fuel ({f2}) must beat K_1 fuel ({f1})");
        let (oh, fh) = run_checker_wasm(&horner, &valid_in, K2_POLY34_DEFAULT_FUEL).unwrap();
        assert_eq!(oh, o1);
        assert!(fh < f1);

        // Mutating a coefficient inside claim_bytes MUST cause Reject (0) on BOTH K_1 and K_2!
        let mut mut_coeffs = coeffs;
        mut_coeffs[4] = mut_coeffs[4].wrapping_add(1);
        let p_mut = Poly34Expr::horner(&mut_coeffs);
        let (mut_claim_bytes, mut_claim_hash) = poly34_claim_bytes_and_hash(&p_mut, &q).expect("mut claim");
        let mut_in = build_checker_vm_input(&mut_claim_hash, &mut_claim_bytes, &cert);
        assert_eq!(
            run_checker_wasm(&k1, &mut_in, K1_POLY34_DEFAULT_FUEL).unwrap().0,
            VmOutcome::Ok(Some(Val::I32(0)))
        );
        assert_eq!(
            run_checker_wasm(&k2, &mut_in, K2_POLY34_DEFAULT_FUEL).unwrap().0,
            VmOutcome::Ok(Some(Val::I32(0)))
        );

        assert_eq!(run_checker_wasm(&horner, &mut_in, K2_POLY34_DEFAULT_FUEL).unwrap().0, VmOutcome::Ok(Some(Val::I32(0))));

        // Out-of-fragment claim (e.g. `TRUE`) MUST return Fallback (2) on BOTH K_1 and K_2!
        let mut fa = HolArena::new();
        let tr = fa.mk_true();
        let tr_bytes = encode_term_canonical(&fa, tr).unwrap();
        let tr_hash = hash_thm_concl(&fa, tr).unwrap();
        let fb_in = build_checker_vm_input(&tr_hash, &tr_bytes, &cert);
        assert_eq!(
            run_checker_wasm(&k1, &fb_in, K1_POLY34_DEFAULT_FUEL).unwrap().0,
            VmOutcome::Ok(Some(Val::I32(2)))
        );
        assert_eq!(
            run_checker_wasm(&k2, &fb_in, K2_POLY34_DEFAULT_FUEL).unwrap().0,
            VmOutcome::Ok(Some(Val::I32(2)))
        );

        assert_eq!(run_checker_wasm(&horner, &fb_in, K2_POLY34_DEFAULT_FUEL).unwrap().0, VmOutcome::Ok(Some(Val::I32(2))));

        // Both RPN generations support XOR. The Horner-only emitter falls back.
        let px = Poly34Expr::xor(Poly34Expr::Var, Poly34Expr::Const(0x1234));
        let qx = Poly34Expr::xor(Poly34Expr::Const(0x1234), Poly34Expr::Var);
        let (x_bytes, x_hash) = poly34_claim_bytes_and_hash(&px, &qx).unwrap();
        let x_cert = encode_poly34_cert(&px.eval_34_probes());
        let x_in = build_checker_vm_input(&x_hash, &x_bytes, &x_cert);
        assert_eq!(
            run_checker_wasm(&k1, &x_in, K1_POLY34_DEFAULT_FUEL).unwrap().0,
            VmOutcome::Ok(Some(Val::I32(1)))
        );
        assert_eq!(
            run_checker_wasm(&k2, &x_in, K2_POLY34_DEFAULT_FUEL).unwrap().0,
            VmOutcome::Ok(Some(Val::I32(1)))
        );
        assert_eq!(
            run_checker_wasm(&horner, &x_in, K2_POLY34_DEFAULT_FUEL).unwrap().0,
            VmOutcome::Ok(Some(Val::I32(2)))
        );
    }

    #[test]
    fn full_k0_k1_k2_bootstrap_ref_thm_fallback_and_genesis_replay() {
        let dir = temp_dir("bootstrap");
        let (k1_hash, k2_hash, k1_poly_thm, k0_consumer_thm, k2_poly_thm, fb_thm) = {
            let mut core = Core::open(&dir).expect("open cas");
            let h = admit_prov_holw(&mut core).expect("admit Prov_HOLW");
            let k1_expected = holw_core::sha256::sha256(
                &emit_k1_poly34_checker_wasm().expect("emit K_1"),
            );
            let k2_expected = holw_core::sha256::sha256(
                &search_k2_schedule().expect("synthesize K_2").1,
            );
            let k1 = register_k1_poly34_checker(&mut core, &h).expect("register K_1");
            assert_eq!(k1.checker_id, 1);
            assert_eq!(k1.checker_hash, k1_expected);
            assert!(core.conditional_checker_bridges().is_empty());

            // Admit degree-12 polynomial equivalence theorem via K_1 (checker_id = 1)
            let corpus = generate_poly34_benchmark_corpus(3, 12);
            let (p0, q0) = &corpus[0];
            let k1_out = admit_poly34_with_fallback(&mut core, &h, k1.checker_id, K1_POLY34_DEFAULT_FUEL, p0, q0)
                .expect("admit via K_1");
            assert!(!k1_out.used_fallback);
            assert_eq!(k1_out.entry.checker_id, 1);

            // Confirm bit-identical thm_hash vs K_0 .holb prover!
            let (_, k0_hash, _) = prove_poly34_agrees_k0_holb(&h, p0, q0).expect("k0 hash");
            assert_eq!(k1_out.entry.thm_hash, k0_hash);

            // Cite K_1-admitted theorem from a K_0 .holb proof via O(1) ProofOp::RefThm!
            let (consumer_holb, consumer_hash) =
                build_k0_consumer_extract_probe0_holb(&h, k1_out.entry.thm_hash, p0, q0)
                    .expect("build k0 consumer");
            let consumer_entry = core
                .admit(&consumer_holb, Relationship::Theorem)
                .expect("admit k0 consumer citing K_1 thm");
            assert_eq!(consumer_entry.checker_id, 0);
            assert_eq!(consumer_entry.thm_hash, consumer_hash);
            assert!(consumer_entry.used_thms.contains(&k1_out.entry.thm_hash));
            assert!(consumer_entry.used_thms.contains(&k1.soundness_thm_hash));
            assert!(consumer_entry.used_modules.contains(&k1.checker_hash));

            // A mismatched parent witness must not authorize the second generation.
            assert!(register_k2_fast_horner_checker(&mut core, &h, &k1, consumer_entry.thm_hash, p0, q0).is_err());
            let k2 = register_k2_fast_horner_checker(
                &mut core,
                &h,
                &k1,
                k1_out.entry.thm_hash,
                p0,
                q0,
            )
            .expect("register K_2 via K_1");
            assert_eq!(k2.checker_id, 2);
            assert_eq!(k2.checker_hash, k2_expected);

            // Admit polynomial theorem under K_2 (checker_id = 2)
            let (p1, q1) = &corpus[1];
            let k2_out = admit_poly34_with_fallback(&mut core, &h, k2.checker_id, K2_POLY34_DEFAULT_FUEL, p1, q1)
                .expect("admit via K_2");
            assert!(!k2_out.used_fallback);
            assert_eq!(k2_out.entry.checker_id, 2);
            assert!(k2_out.entry.used_modules.contains(&k1.checker_hash));
            assert!(k2_out.entry.used_modules.contains(&k2.checker_hash));

            // Prover-side fallback: out-of-fragment `I32Or` expression makes K_1 return Fallback (2),
            // prover transparently emits K_0 .holb and admits under checker_id = 0!
            let p_or = Poly34Expr::or(Poly34Expr::Var, Poly34Expr::Const(0x55));
            let q_or = Poly34Expr::or(Poly34Expr::Const(0x55), Poly34Expr::Var);
            // Direct Core::admit_with_checker MUST return CheckerFallback (no linear fallback inside core!)
            let (wchk_or, _) = build_poly34_wchk(k1.checker_id, K1_POLY34_DEFAULT_FUEL, &p_or, &q_or).unwrap();
            assert!(matches!(
                core.admit_with_checker(&wchk_or, Relationship::Theorem),
                Err(CoreError::CheckerFallback { checker_id: 1 })
            ));
            // Prover-side fallback succeeds transparently under K_0!
            let fb_out = admit_poly34_with_fallback(&mut core, &h, k1.checker_id, K1_POLY34_DEFAULT_FUEL, &p_or, &q_or)
                .expect("prover fallback");
            assert!(fb_out.used_fallback);
            assert_eq!(fb_out.entry.checker_id, 0);

            // Out-of-fragment non-poly claim `TRUE` via WCHK -> Fallback -> K_0 Refl
            let mut a = HolArena::new();
            let tr = a.mk_true();
            let wchk_tr = encode_wchk(&a, k1.checker_id, K1_POLY34_DEFAULT_FUEL, tr, &[], &[], &encode_poly34_cert(&[0; 34])).unwrap();
            assert!(matches!(
                core.admit_with_checker(&wchk_tr, Relationship::Theorem),
                Err(CoreError::CheckerFallback { checker_id: 1 })
            ));

            (
                k1.checker_hash,
                k2.checker_hash,
                k1_out.entry.thm_hash,
                consumer_entry.thm_hash,
                k2_out.entry.thm_hash,
                fb_out.entry.thm_hash,
            )
        };

        let replayed = Core::replay(&dir).expect("unconditional genesis replay");
        assert_eq!(replayed.checker_registry().len(), 3);
        assert_eq!(replayed.checker_registry()[1].checker_hash, k1_hash);
        assert_eq!(replayed.checker_registry()[2].checker_hash, k2_hash);
        assert_eq!(replayed.checker_registry()[2].parent_checker_id, 1);
        assert!(replayed.conditional_checker_bridges().is_empty());
        assert_eq!(replayed.by_thm(&k1_poly_thm).unwrap().checker_id, 1);
        assert_eq!(replayed.by_thm(&k0_consumer_thm).unwrap().checker_id, 0);
        assert_eq!(replayed.by_thm(&k2_poly_thm).unwrap().checker_id, 2);
        assert_eq!(replayed.by_thm(&fb_thm).unwrap().checker_id, 0);
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn k2_one_byte_mutation_breaks_soundness_proof() {
        let mut core = Core::in_memory();
        let h = admit_prov_holw(&mut core).unwrap();
        let k1 = register_k1_poly34_checker(&mut core, &h).unwrap();
        let (p, q) = generate_poly34_benchmark_corpus(1, 8).remove(0);
        let witness = admit_poly34_with_fallback(&mut core, &h, k1.checker_id, K1_POLY34_DEFAULT_FUEL, &p, &q).unwrap();
        let (_, mut code, fuel) = search_k2_schedule().unwrap();
        let original = code.clone();
        let i = code.windows(3).position(|w| w == [0x41, 0x22, 0x4f]).unwrap();
        code[i + 1] = 1;
        let mutant = core.put_wasm(&code).unwrap();
        let wits = build_witness_vm_inputs().unwrap();
        let inputs = [&wits.valid[..], &wits.reject[..], &wits.fallback[..]];
        let k2 = core.put_wasm(&original).unwrap();
        let proof = admit_k2_unconditional_soundness(&mut core, &k1.semantics, &original, witness.entry.thm_hash, inputs, K2_POLY34_DEFAULT_FUEL).unwrap();
        let old = training_cost(&emit_k1_poly34_checker_wasm().unwrap()).unwrap();
        assert!(fuel < old);
        let switch = rollout(&mut core, mutant, k1.checker_hash, fuel, old).unwrap();
        assert!(matches!(core.register_checker(mutant, proof, switch, 1), Err(CoreError::InvalidCheckerRegistration("soundness theorem failed structural verification"))));
        assert_eq!(core.checker_registry().len(), 2);
        let switch = rollout(&mut core, k2, k1.checker_hash, fuel, old).unwrap();
        core.register_checker(k2, proof, switch, 1).unwrap();
        assert!(core.conditional_checker_bridges().is_empty());
    }

    #[test]
    fn activator_audits_k1_k2_checker_registration_and_rejects_tamper() {
        use archive_policy::activate::{
            verify_checker_registration_audit_log, ActivationSnapshot, Activator,
            CHECKER_REGISTRATION_AUDIT_SPLIT,
        };
        use holw_core::relation::ScoreRecord;
        use holw_core::sha256::to_hex;

        let dump_dir = std::env::var_os("PR39_DUMP_E2E_CAS").map(PathBuf::from);
        let dir = if let Some(ref d) = dump_dir {
            let _ = fs::remove_dir_all(d);
            fs::create_dir_all(d).expect("mkdir dump dir");
            d.clone()
        } else {
            temp_dir("activator_e2e")
        };

        let mut core = Core::open(&dir).expect("open cas");
        let h = admit_prov_holw(&mut core).expect("admit Prov_HOLW");
        let snap = ActivationSnapshot::new([0u8; 32], [0u8; 32], 0, 10_000, core.entries().len(), [0u8; 32]);
        let mut activator = Activator::new(snap, vec![1, 2, 3]);

        let sem = admit_detvm_sem(&mut core, &h).expect("DetVm semantics");
        let k1_wasm = emit_k1_poly34_checker_wasm().expect("emit K_1");
        let k1_hash = core.put_wasm(&k1_wasm).expect("put K_1");
        let wits = build_witness_vm_inputs().expect("witnesses");
        let k1_sound = admit_k1_unconditional_soundness(
            &mut core, &sem, k1_hash, &k1_wasm, &wits.valid, K1_POLY34_DEFAULT_FUEL, &wits.reject, &wits.fallback,
        ).expect("admit k1 soundness");
        let k1_sound_e = core.by_thm(&k1_sound).unwrap().clone();
        let k1_cost = training_cost(&k1_wasm).unwrap();
        let k1_switch_h = rollout(&mut core, k1_hash, [0; 32], k1_cost, k0_training_cost(&h).unwrap()).expect("admit k1 switch");
        let k1_audit = activator
            .authorize_and_register_checker(
                &mut core,
                "k1_poly34",
                k1_hash,
                k1_sound_e.thm_hash,
                k1_switch_h,
                0,
            )
            .expect("authorize_and_register_checker K_1");
        assert_eq!(k1_audit.checker_id, 1);

        // 2. Admit downstream 34-probe polynomial theorem under K_1
        let corpus = generate_poly34_benchmark_corpus(3, 20);
        let (p0, q0) = &corpus[0];
        let k1_poly = admit_poly34_with_fallback(
            &mut core,
            &h,
            1,
            K1_POLY34_DEFAULT_FUEL,
            p0,
            q0,
        )
        .expect("admit poly under K_1");
        assert!(!k1_poly.used_fallback);
        assert_eq!(k1_poly.entry.checker_id, 1);

        // 3. Admit K_0 .holb consumer citing K_1-admitted theorem via ProofOp::RefThm
        let (cons_holb, cons_h) =
            build_k0_consumer_extract_probe0_holb(&h, k1_poly.entry.thm_hash, p0, q0)
                .expect("consumer holb");
        let cons_e = core
            .admit(&cons_holb, Relationship::Theorem)
            .expect("admit k0 consumer");
        assert_eq!(cons_e.thm_hash, cons_h);
        assert_eq!(cons_e.checker_id, 0);

        let (schedule, k2_wasm, cost) = search_k2_schedule().expect("synthesize K_2");
        let k2_hash = core.put_wasm(&k2_wasm).expect("put K_2");
        let k2_sound = admit_k2_unconditional_soundness(
            &mut core, &sem, &k2_wasm, k1_poly.entry.thm_hash, [&wits.valid, &wits.reject, &wits.fallback], K2_POLY34_DEFAULT_FUEL,
        ).expect("admit k2 soundness");
        println!("K2_SCHEDULE={} K1_TRAIN_FUEL={k1_cost} K2_TRAIN_FUEL={cost}", schedule.name());
        let k2_sound_e = core.by_thm(&k2_sound).unwrap().clone();
        assert!(k2_sound_e.used_thms.contains(&k1_poly.entry.thm_hash));
        let k2_switch_h = rollout(&mut core, k2_hash, k1_hash, cost, k1_cost).expect("admit k2 switch");
        let k2_audit = activator
            .authorize_and_register_checker(
                &mut core,
                schedule.name(),
                k2_hash,
                k2_sound_e.thm_hash,
                k2_switch_h,
                1,
            )
            .expect("authorize_and_register_checker K_2");
        assert_eq!(k2_audit.checker_id, 2);

        // 5. Admit downstream polynomial theorem under K_2 + fallback theorem under K_0
        let (p1, q1) = &corpus[1];
        let k2_poly = admit_poly34_with_fallback(
            &mut core,
            &h,
            2,
            K2_POLY34_DEFAULT_FUEL,
            p1,
            q1,
        )
        .expect("admit poly under K_2");
        assert!(!k2_poly.used_fallback);
        assert_eq!(k2_poly.entry.checker_id, 2);

        let p_or = Poly34Expr::or(Poly34Expr::Var, Poly34Expr::Const(0x77));
        let q_or = Poly34Expr::or(Poly34Expr::Const(0x77), Poly34Expr::Var);
        let fb = admit_poly34_with_fallback(&mut core, &h, 1, K1_POLY34_DEFAULT_FUEL, &p_or, &q_or)
            .expect("fallback admit");
        assert!(fb.used_fallback);
        assert_eq!(fb.entry.checker_id, 0);

        let audit_ok = verify_checker_registration_audit_log(&core).expect("verify audit log");
        assert_eq!(audit_ok, vec![k1_audit.clone(), k2_audit.clone()]);

        let replayed = Core::replay(&dir).expect("replay e2e cas");
        assert!(replayed.conditional_checker_bridges().is_empty());
        let audit_replayed =
            verify_checker_registration_audit_log(&replayed).expect("verify replayed audit log");
        assert_eq!(audit_replayed, vec![k1_audit, k2_audit]);

        println!("PR39_E2E_CAS={}", dir.display());
        println!("PROV_HOLW_DEF={}", to_hex(&h.prov_holw_def));
        println!("PROV_HOLW_IND={}", to_hex(&h.prov_holw_ind));
        println!("CHECKER_SOUND_COMPOSE={}", to_hex(&h.checker_sound_compose));
        println!("K1_WASM_HASH={}", to_hex(&k1_hash));
        println!("K1_SOUNDNESS_THM={}", to_hex(&k1_sound_e.thm_hash));
        println!("K1_SWITCH_THM={}", to_hex(&k1_switch_h));
        println!("K1_REGISTER_ENTRY_THM={}", to_hex(&replayed.entries()[replayed.get_checker(1).unwrap().registered_entry_id as usize].thm_hash));
        println!("K1_POLY_THM={}", to_hex(&k1_poly.entry.thm_hash));
        println!("K0_REF_THM_CONSUMER={}", to_hex(&cons_e.thm_hash));
        println!("K2_WASM_HASH={}", to_hex(&k2_hash));
        println!("K2_SOUNDNESS_THM={}", to_hex(&k2_sound_e.thm_hash));
        println!("K2_SWITCH_THM={}", to_hex(&k2_switch_h));
        println!("K2_REGISTER_ENTRY_THM={}", to_hex(&replayed.entries()[replayed.get_checker(2).unwrap().registered_entry_id as usize].thm_hash));
        println!("K2_POLY_THM={}", to_hex(&k2_poly.entry.thm_hash));
        println!("FALLBACK_K0_THM={}", to_hex(&fb.entry.thm_hash));
        println!("TOTAL_ENTRIES={}", replayed.entries().len());

        // Only tamper scores on non-dumped temp dir so dumped E2E CAS stays 100% clean for CLI replay!
        if dump_dir.is_none() {
            core.record_score(ScoreRecord {
                module_hash: [0xee; 32],
                split: CHECKER_REGISTRATION_AUDIT_SPLIT.to_owned(),
                solved: 1,
                total: 0,
                search_fuel: 0,
                cert_prod_fuel: 0,
                check_fuel: 0,
                archive_fuel: 0,
                install_fuel: 0,
                wall_ns: 0,
                note: format!(
                    "v=1;label=forged;checker_id=1;parent_id=0;soundness_thm={};switch_thm={}",
                    to_hex(&k1_sound_e.thm_hash),
                    to_hex(&k1_switch_h),
                ),
            })
            .expect("append forged score");
            assert!(
                verify_checker_registration_audit_log(&core).is_err(),
                "tampered checker registration score MUST fail audit verification"
            );
            let _ = fs::remove_dir_all(&dir);
        }
    }

    #[test]
    #[ignore = "Release benchmark: run with --release -- --ignored --nocapture --test-threads=1"]
    fn bench_pr39_poly34_k0_vs_k1_k2_corpus() {
        use std::time::Instant;

        const CORPUS_N: usize = 30;
        const DEGREE: usize = 20;
        const RUNS: usize = 9;

        let corpus = generate_poly34_benchmark_corpus(CORPUS_N, DEGREE);

        // Setup directories (optionally persisted via PR39_DUMP_BENCH_DIR for CLI replay)
        let dump_root = std::env::var_os("PR39_DUMP_BENCH_DIR").map(PathBuf::from);
        let root = if let Some(ref r) = dump_root {
            let _ = fs::remove_dir_all(r);
            fs::create_dir_all(r).expect("mkdir bench root");
            r.clone()
        } else {
            temp_dir("poly34_bench")
        };
        let d_k0_pure = root.join("k0_pure_cas");
        let d_k0 = root.join("k0_cas");
        let d_k1 = root.join("k1_cas");
        let d_k2 = root.join("k2_cas");
        for d in [&d_k0_pure, &d_k0, &d_k1, &d_k2] {
            fs::create_dir_all(d).expect("mkdir");
        }

        // Pre-build proof blobs and assert bit-identical theorem hashes across K_0, K_1, K_2!
        let mut core_init = Core::in_memory();
        let h_init = admit_prov_holw(&mut core_init).expect("prov_holw");
        let k1_wasm = emit_k1_poly34_checker_wasm().expect("k1 wasm");
        let (schedule, k2_wasm, training) = search_k2_schedule().expect("synthesize K_2");
        println!("K2_SCHEDULE={} training_fuel={training}", schedule.name());

        let mut k0_blobs = Vec::with_capacity(CORPUS_N);
        let mut k1_blobs = Vec::with_capacity(CORPUS_N);
        let mut k2_blobs = Vec::with_capacity(CORPUS_N);
        let mut k0_total_ops = 0usize;
        let mut k1_total_fuel = 0u64;
        let mut k2_total_fuel = 0u64;

        for (p, q) in &corpus {
            let (holb, h0, ops) = prove_poly34_agrees_k0_holb(&h_init, p, q).expect("k0 holb");
            let (wchk1, h1) = build_poly34_wchk(1, K1_POLY34_DEFAULT_FUEL, p, q).expect("k1 wchk");
            let (wchk2, h2) = build_poly34_wchk(2, K2_POLY34_DEFAULT_FUEL, p, q).expect("k2 wchk");
            assert_eq!(h0, h1, "K_0 and K_1 theorem hashes must be bit-identical");
            assert_eq!(h0, h2, "K_0 and K_2 theorem hashes must be bit-identical");
            k0_total_ops += ops;

            let (cb, ch) = poly34_claim_bytes_and_hash(p, q).expect("claim");
            let cert = encode_poly34_cert(&p.eval_34_probes());
            let vmin = build_checker_vm_input(&ch, &cb, &cert);
            let (o1, f1) = run_checker_wasm(&k1_wasm, &vmin, K1_POLY34_DEFAULT_FUEL).expect("run k1");
            let (o2, f2) = run_checker_wasm(&k2_wasm, &vmin, K2_POLY34_DEFAULT_FUEL).expect("run k2");
            assert_eq!(o1, VmOutcome::Ok(Some(Val::I32(1))));
            assert_eq!(o2, VmOutcome::Ok(Some(Val::I32(1))));
            k1_total_fuel += f1;
            k2_total_fuel += f2;

            k0_blobs.push(holb);
            k1_blobs.push(wchk1);
            k2_blobs.push(wchk2);
        }

        let k0_bytes: usize = k0_blobs.iter().map(Vec::len).sum();
        let k1_bytes: usize = k1_blobs.iter().map(Vec::len).sum();
        let k2_bytes: usize = k2_blobs.iter().map(Vec::len).sum();

        // Populate pure K_0 CAS (compatible with untouched trunk holw-core!)
        {
            let mut c = Core::open(&d_k0_pure).expect("open k0 pure");
            let _ = admit_prov_holw(&mut c).expect("prov_holw");
            for b in &k0_blobs {
                c.admit(b, Relationship::Theorem).expect("admit k0 pure");
            }
        }

        // Populate identical-base CAS stores for K_0, K_1, and K_2 (Prov_HOLW + K_1 + K_2 registered)
        let setup_base_core = |c: &mut Core| {
            let h = admit_prov_holw(c).expect("prov_holw");
            let k1 = register_k1_poly34_checker(c, &h).expect("reg k1");
            // Small witness theorem admitted under K_1 for K_2 bootstrap
            let wp = Poly34Expr::horner(&[1, 2, 3]);
            let wq = Poly34Expr::split_horner_sum(&[1, 2, 3], 5);
            let w_out = admit_poly34_with_fallback(c, &h, 1, K1_POLY34_DEFAULT_FUEL, &wp, &wq)
                .expect("witness under k1");
            let _k2 = register_k2_fast_horner_checker(c, &h, &k1, w_out.entry.thm_hash, &wp, &wq)
                .expect("reg k2");
        };

        {
            let mut c0 = Core::open(&d_k0).expect("open k0");
            setup_base_core(&mut c0);
            for b in &k0_blobs {
                c0.admit(b, Relationship::Theorem).expect("admit k0");
            }
        }
        {
            let mut c1 = Core::open(&d_k1).expect("open k1");
            setup_base_core(&mut c1);
            for b in &k1_blobs {
                c1.admit_with_checker(b, Relationship::Theorem).expect("admit k1");
            }
        }
        {
            let mut c2 = Core::open(&d_k2).expect("open k2");
            setup_base_core(&mut c2);
            for b in &k2_blobs {
                c2.admit_with_checker(b, Relationship::Theorem).expect("admit k2");
            }
        }

        // Measure pure checking time (Core::in_memory() admit of ONLY the 30 polynomial blobs
        // with zero disk fsync noise, 9 runs each) AND full on-disk genesis Core::replay (9 runs each)!
        let mut replay_k0_pure_ms = Vec::with_capacity(RUNS);
        let mut replay_k0_ms = Vec::with_capacity(RUNS);
        let mut replay_k1_ms = Vec::with_capacity(RUNS);
        let mut replay_k2_ms = Vec::with_capacity(RUNS);
        let mut check_only_k0_ms = Vec::with_capacity(RUNS);
        let mut check_only_k1_ms = Vec::with_capacity(RUNS);
        let mut check_only_k2_ms = Vec::with_capacity(RUNS);

        // Warmup 1 pass
        let _ = Core::replay(&d_k0_pure).expect("warm k0 pure");
        let _ = Core::replay(&d_k0).expect("warm k0");
        let _ = Core::replay(&d_k1).expect("warm k1");
        let _ = Core::replay(&d_k2).expect("warm k2");

        for _ in 0..RUNS {
            let t = Instant::now();
            let c = Core::replay(&d_k0_pure).expect("replay k0 pure");
            assert!(c.entries().len() > CORPUS_N);
            replay_k0_pure_ms.push(t.elapsed().as_secs_f64() * 1e3);

            let t = Instant::now();
            let _ = Core::replay(&d_k0).expect("replay k0");
            replay_k0_ms.push(t.elapsed().as_secs_f64() * 1e3);

            let t = Instant::now();
            let _ = Core::replay(&d_k1).expect("replay k1");
            replay_k1_ms.push(t.elapsed().as_secs_f64() * 1e3);

            let t = Instant::now();
            let _ = Core::replay(&d_k2).expect("replay k2");
            replay_k2_ms.push(t.elapsed().as_secs_f64() * 1e3);

            // Pure CPU checking of ONLY the 30 corpus proofs in memory (no disk fsync!)
            let mut c0 = Core::in_memory();
            setup_base_core(&mut c0);
            let t = Instant::now();
            for b in &k0_blobs {
                c0.admit(b, Relationship::Theorem).expect("chk k0");
            }
            check_only_k0_ms.push(t.elapsed().as_secs_f64() * 1e3);

            let mut c1 = Core::in_memory();
            setup_base_core(&mut c1);
            let t = Instant::now();
            for b in &k1_blobs {
                c1.admit_with_checker(b, Relationship::Theorem).expect("chk k1");
            }
            check_only_k1_ms.push(t.elapsed().as_secs_f64() * 1e3);

            let mut c2 = Core::in_memory();
            setup_base_core(&mut c2);
            let t = Instant::now();
            for b in &k2_blobs {
                c2.admit_with_checker(b, Relationship::Theorem).expect("chk k2");
            }
            check_only_k2_ms.push(t.elapsed().as_secs_f64() * 1e3);
        }

        let stats = |v: &mut Vec<f64>| -> (f64, f64, f64) {
            v.sort_by(|a, b| a.total_cmp(b));
            (v[v.len() / 2], v[0], v[v.len() - 1])
        };
        let (rk0p_med, rk0p_min, rk0p_max) = stats(&mut replay_k0_pure_ms);
        let (rk0_med, rk0_min, rk0_max) = stats(&mut replay_k0_ms);
        let (rk1_med, rk1_min, rk1_max) = stats(&mut replay_k1_ms);
        let (rk2_med, rk2_min, rk2_max) = stats(&mut replay_k2_ms);
        let (ck0_med, ck0_min, ck0_max) = stats(&mut check_only_k0_ms);
        let (ck1_med, ck1_min, ck1_max) = stats(&mut check_only_k1_ms);
        let (ck2_med, ck2_min, ck2_max) = stats(&mut check_only_k2_ms);

        println!("=== PR-39 POLY34 BENCHMARK (corpus={CORPUS_N}, degree={DEGREE}, probes=34, runs={RUNS}) ===");
        println!("BLOB_BYTES: K0={k0_bytes} B ({:.1} KB), K1={k1_bytes} B ({:.1} KB, {:.2}x smaller), K2={k2_bytes} B ({:.1} KB, {:.2}x smaller)",
            k0_bytes as f64 / 1024.0,
            k1_bytes as f64 / 1024.0,
            k0_bytes as f64 / k1_bytes as f64,
            k2_bytes as f64 / 1024.0,
            k0_bytes as f64 / k2_bytes as f64,
        );
        println!("COST: K0_PROOF_OPS={k0_total_ops}, K1_WASM_FUEL={k1_total_fuel}, K2_WASM_FUEL={k2_total_fuel} ({:.2}x less fuel than K1)",
            k1_total_fuel as f64 / k2_total_fuel as f64
        );
        println!("CHECK_ONLY_30_PROOFS_MS:");
        println!("  K0 (.holb):      median={ck0_med:.3} ms (min..max {ck0_min:.3}..{ck0_max:.3})");
        println!("  K1 (WCHK wasm):  median={ck1_med:.3} ms (min..max {ck1_min:.3}..{ck1_max:.3})  speedup={:.2}x", ck0_med / ck1_med);
        println!("  K2 (WCHK wasm):  median={ck2_med:.3} ms (min..max {ck2_min:.3}..{ck2_max:.3})  speedup={:.2}x", ck0_med / ck2_med);
        println!("FULL_GENESIS_REPLAY_MS:");
        println!("  K0_pure (.holb): median={rk0p_med:.3} ms (min..max {rk0p_min:.3}..{rk0p_max:.3})");
        println!("  K0_base (.holb): median={rk0_med:.3} ms (min..max {rk0_min:.3}..{rk0_max:.3})");
        println!("  K1 (WCHK wasm):  median={rk1_med:.3} ms (min..max {rk1_min:.3}..{rk1_max:.3})  speedup_vs_K0_base={:.2}x", rk0_med / rk1_med);
        println!("  K2 (WCHK wasm):  median={rk2_med:.3} ms (min..max {rk2_min:.3}..{rk2_max:.3})  speedup_vs_K0_base={:.2}x", rk0_med / rk2_med);

        assert!(
            ck0_med / ck1_med >= 5.0,
            "K_1.wasm check-only speedup {:.2}x failed >= 5.0x gate!",
            ck0_med / ck1_med
        );
        assert!(
            rk0_med / rk1_med >= 5.0,
            "K_1.wasm full genesis replay speedup {:.2}x failed >= 5.0x gate!",
            rk0_med / rk1_med
        );

        if dump_root.is_none() {
            let _ = fs::remove_dir_all(&root);
        }
    }
}
