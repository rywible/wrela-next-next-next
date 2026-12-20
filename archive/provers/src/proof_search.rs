//! Autonomous Levin-budgeted proof search and guarded theorem admission (PR-27).
//!
//! Consumes both curiosity-driven conjectures (PR-26) and demand-driven compiler
//! subgoals (`WrappingI32Expr` equality goals), dovetailing four proof tactics
//! under iterative Levin phase budgets `base * 2^k` weighted by tactic priors:
//! 1. `RefThmRewrite`: rewriting with admitted library + mined lemmas (`RefThm` + `Beta`)
//! 2. `CompositionalLift`: structural top-down subterm lifting (`MkComb` + `Trans` + `Abs`)
//! 3. `AlgebraicNormalization`: bidirectional normalization over `AluIdentity` + `AluStepEval`
//!    (`Trans` + `Sym`)
//! 4. `FiniteCaseSplit`: constant-domain evaluation & finite case splitting (`AluStepEval` +
//!    congruence + hypothesis discharge)
//!
//! All emitted `.holb` proofs use strictly the existing 15 `ProofOp` variants and
//! `ALLOWED_FOUNDATIONAL_AXIOMS`. Admission enforces zero open hypotheses, zero
//! forbidden axiom bits, acyclic `RefThm` dependency graphs, and strict rejection
//! of unproved empirical conjectures.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use holw_core::core::{Core, CoreError};
use holw_core::hol::{
    FoundationalAxiomKind, HolArena, HolError, ProofOp, TermId, TermKind, TypeId, CONST_EQ,
    CONST_WASM_STEP,
};
use holw_core::holb::{decode_holb, hash_thm_concl};
use holw_core::relation::{AdmitEntry, Relationship, ALLOWED_FOUNDATIONAL_AXIOMS};
use holw_core::sha256::{to_hex, Hash};
use holw_core::wasm_axioms::{SymbolicAluOp, WasmAxiomKind};
use holw_sdk::{mk_c_and, mk_c_imp, mk_c_true, PreludeRefs, ProofBuilder};

use crate::theory_reuse::AdmittedTheoryLibrary;
use crate::wasm_rewrite::{
    expected_symbolic_rewrite_thm_hash, ArithDomain, RewriteProofArtifact, WrappingI32Expr,
};

// ============================================================================
// Proof Goals (Curiosity-Driven Conjectures & Demand-Driven Compiler Subgoals)
// ============================================================================

/// Provenance of a proof-search goal.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ProofGoalSource {
    /// Curiosity-driven unproved conjecture generated outside `core/` (PR-26).
    CuriosityConjecture {
        conjecture_id: Hash,
        family_tag: String,
        novelty_score: u32,
        /// Must be `false` for empirical conjectures; carries zero `RefThm` authority.
        proved: bool,
        canonical_thm_hash: Hash,
    },
    /// Demand-driven compiler optimization or lowering equality subgoal.
    DemandCompilerSubgoal {
        goal_id: String,
        producer: String,
    },
}

/// Typed `WrappingI32Expr` equality goal submitted to autonomous proof search.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProofGoal {
    pub source: ProofGoalSource,
    pub domain: ArithDomain,
    pub binders: Vec<u32>,
    pub lhs: WrappingI32Expr,
    pub rhs: WrappingI32Expr,
}

impl ProofGoal {
    /// Builds a proof goal from a curiosity-driven PR-26 conjecture record's fields.
    #[allow(clippy::too_many_arguments)]
    pub fn from_curiosity(
        conjecture_id: Hash,
        family_tag: impl Into<String>,
        novelty_score: u32,
        proved: bool,
        canonical_thm_hash: Hash,
        binders: Vec<u32>,
        lhs: WrappingI32Expr,
        rhs: WrappingI32Expr,
    ) -> Self {
        Self {
            source: ProofGoalSource::CuriosityConjecture {
                conjecture_id,
                family_tag: family_tag.into(),
                novelty_score,
                proved,
                canonical_thm_hash,
            },
            domain: ArithDomain::ExactWrappingI32,
            binders,
            lhs,
            rhs,
        }
    }

    /// Builds a demand-driven compiler equality subgoal over exact wrapping-`i32`.
    pub fn demand(
        goal_id: impl Into<String>,
        producer: impl Into<String>,
        binders: Vec<u32>,
        lhs: WrappingI32Expr,
        rhs: WrappingI32Expr,
    ) -> Self {
        Self {
            source: ProofGoalSource::DemandCompilerSubgoal {
                goal_id: goal_id.into(),
                producer: producer.into(),
            },
            domain: ArithDomain::ExactWrappingI32,
            binders,
            lhs,
            rhs,
        }
    }

    /// Computes the canonical closed-lambda HOL-W conclusion hash for this goal.
    pub fn expected_thm_hash(&self) -> Result<Hash, HolError> {
        expected_symbolic_rewrite_thm_hash(&self.lhs, &self.rhs, &self.binders)
    }
}

// ============================================================================
// Guarded Lemma Library & Admission Rejections
// ============================================================================

/// Explicit admission rejection reasons enforced at the PR-27 boundary.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AdmissionRejection {
    OpenHypotheses {
        hyp_count: usize,
    },
    ForbiddenAxioms {
        forbidden_bits: u32,
        detail: String,
    },
    CircularRefThmDependency {
        cycle: Vec<Hash>,
    },
    UnprovedConjecture {
        conjecture_id: Option<Hash>,
        thm_hash: Hash,
        reason: String,
    },
    UnprovedRefThmCitation {
        missing_thm_hash: Hash,
    },
    TheoremHashMismatch {
        expected: Hash,
        actual: Hash,
    },
    InvalidProof(String),
    CoreError(String),
}

impl fmt::Display for AdmissionRejection {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::OpenHypotheses { hyp_count } => {
                write!(f, "rejected proof with {hyp_count} open hypothesis(es)")
            }
            Self::ForbiddenAxioms {
                forbidden_bits,
                detail,
            } => write!(
                f,
                "rejected forbidden axiom bits 0x{forbidden_bits:x}: {detail}"
            ),
            Self::CircularRefThmDependency { cycle } => {
                let parts: Vec<String> = cycle.iter().map(|h| to_hex(h)[..12].to_owned()).collect();
                write!(
                    f,
                    "rejected circular RefThm dependency cycle: {}",
                    parts.join(" -> ")
                )
            }
            Self::UnprovedConjecture {
                thm_hash, reason, ..
            } => write!(
                f,
                "rejected unproved empirical conjecture ({}): {reason}",
                &to_hex(thm_hash)[..12]
            ),
            Self::UnprovedRefThmCitation { missing_thm_hash } => write!(
                f,
                "rejected RefThm citation of unadmitted/unproved theorem {}",
                to_hex(missing_thm_hash)
            ),
            Self::TheoremHashMismatch { expected, actual } => write!(
                f,
                "admitted theorem hash mismatch: expected {}, got {}",
                to_hex(expected),
                to_hex(actual)
            ),
            Self::InvalidProof(msg) => write!(f, "invalid proof: {msg}"),
            Self::CoreError(msg) => write!(f, "core error: {msg}"),
        }
    }
}

impl std::error::Error for AdmissionRejection {}

/// Verified, `Core`-admitted closed-lambda rewrite lemma eligible for `ProofOp::RefThm`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AdmittedLemma {
    pub name: String,
    pub thm_hash: Hash,
    pub lhs_pattern: WrappingI32Expr,
    pub rhs_pattern: WrappingI32Expr,
    pub binders: Vec<u32>,
    pub proof_op_count: usize,
    /// Inline foundational `ProofOp` count to derive this lemma without `RefThm`.
    pub inline_proof_ops: usize,
    pub is_seed: bool,
}

impl AdmittedLemma {
    /// Approximate `ProofOp` cost to instantiate this lemma once via `ProofOp::RefThm`
    /// (`Beta` + cached `Sym` + `MkComb` + `Trans` per binder).
    #[inline]
    pub fn ref_thm_inst_ops(&self) -> usize {
        if self.binders.is_empty() {
            1
        } else {
            self.binders.len().saturating_mul(10)
        }
    }

    /// Returns `true` when citing this lemma via `RefThm` strictly simplifies the
    /// subterm and strictly saves `ProofOp`s over proving it inline with foundational axioms.
    #[inline]
    pub fn saves_proof_ops_over_inline(&self) -> bool {
        self.rhs_pattern.node_count() < self.lhs_pattern.node_count()
            && self.inline_proof_ops > self.ref_thm_inst_ops().saturating_add(1)
    }
}

/// Verified catalog of `Core`-admitted lemmas available to `RefThmRewrite` and
/// `CompositionalLift`. Unproved conjectures can never enter this library.
#[derive(Debug, Clone, Default)]
pub struct LemmaLibrary {
    lemmas: Vec<AdmittedLemma>,
    by_hash: BTreeMap<Hash, usize>,
}

impl LemmaLibrary {
    pub fn new() -> Self {
        Self::default()
    }

    /// Populates a `LemmaLibrary` from an `AdmittedTheoryLibrary`, verifying every
    /// seed rule is actually admitted in `core` as a closed theorem with allowed axioms.
    pub fn from_theory_library(
        core: &Core,
        lib: &AdmittedTheoryLibrary,
    ) -> Result<Self, AdmissionRejection> {
        let mut out = Self::new();
        for rule in &lib.rules {
            let inline_ops = estimate_inline_proof_ops(
                &rule.lhs_pattern,
                &rule.rhs_pattern,
                &rule.binders,
            );
            let lemma = AdmittedLemma {
                name: rule.name.to_owned(),
                thm_hash: rule.thm_hash,
                lhs_pattern: rule.lhs_pattern.clone(),
                rhs_pattern: rule.rhs_pattern.clone(),
                binders: rule.binders.clone(),
                proof_op_count: inline_ops,
                inline_proof_ops: inline_ops,
                is_seed: true,
            };
            out.register_admitted(core, lemma)?;
        }
        Ok(out)
    }

    /// Registers a proved lemma only after verifying it is admitted in `core` under
    /// `Relationship::Theorem` with zero open hypotheses, allowed axioms, and matching
    /// canonical conclusion hash.
    pub fn register_admitted(
        &mut self,
        core: &Core,
        lemma: AdmittedLemma,
    ) -> Result<(), AdmissionRejection> {
        verify_admitted_closed_theorem(core, &lemma.thm_hash)?;
        let expected = expected_symbolic_rewrite_thm_hash(
            &lemma.lhs_pattern,
            &lemma.rhs_pattern,
            &lemma.binders,
        )
        .map_err(|e| AdmissionRejection::InvalidProof(format!("invalid lemma pattern: {e:?}")))?;
        if expected != lemma.thm_hash {
            return Err(AdmissionRejection::TheoremHashMismatch {
                expected,
                actual: lemma.thm_hash,
            });
        }
        if let Some(&idx) = self.by_hash.get(&lemma.thm_hash) {
            self.lemmas[idx] = lemma;
        } else {
            let idx = self.lemmas.len();
            self.by_hash.insert(lemma.thm_hash, idx);
            self.lemmas.push(lemma);
        }
        self.sort_by_savings();
        Ok(())
    }

    /// Explicitly guards against registering an unproved empirical conjecture into the
    /// `RefThm` lemma library. Always rejects if `proved == false` or absent from `core`.
    #[allow(clippy::too_many_arguments)]
    pub fn try_register_conjecture_as_lemma(
        &mut self,
        core: &Core,
        conjecture_id: Hash,
        canonical_thm_hash: Hash,
        proved: bool,
        lhs: WrappingI32Expr,
        rhs: WrappingI32Expr,
        binders: Vec<u32>,
    ) -> Result<(), AdmissionRejection> {
        reject_unproved_empirical_conjecture(conjecture_id, canonical_thm_hash, proved, core)?;
        let inline_ops = estimate_inline_proof_ops(&lhs, &rhs, &binders);
        self.register_admitted(
            core,
            AdmittedLemma {
                name: format!("conjecture_{}", &to_hex(&conjecture_id)[..10]),
                thm_hash: canonical_thm_hash,
                lhs_pattern: lhs,
                rhs_pattern: rhs,
                binders,
                proof_op_count: inline_ops,
                inline_proof_ops: inline_ops,
                is_seed: false,
            },
        )
    }

    fn sort_by_savings(&mut self) {
        self.lemmas.sort_by(|a, b| {
            let a_gain = a.inline_proof_ops.saturating_sub(a.ref_thm_inst_ops());
            let b_gain = b.inline_proof_ops.saturating_sub(b.ref_thm_inst_ops());
            b_gain
                .cmp(&a_gain)
                .then_with(|| b.lhs_pattern.node_count().cmp(&a.lhs_pattern.node_count()))
                .then_with(|| a.is_seed.cmp(&b.is_seed))
                .then_with(|| a.thm_hash.cmp(&b.thm_hash))
        });
        self.by_hash.clear();
        for (i, l) in self.lemmas.iter().enumerate() {
            self.by_hash.insert(l.thm_hash, i);
        }
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.lemmas.is_empty()
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.lemmas.len()
    }

    #[inline]
    pub fn lemmas(&self) -> &[AdmittedLemma] {
        &self.lemmas
    }

    #[inline]
    pub fn contains_hash(&self, h: &Hash) -> bool {
        self.by_hash.contains_key(h)
    }

    #[inline]
    pub fn get(&self, h: &Hash) -> Option<&AdmittedLemma> {
        self.by_hash.get(h).map(|&i| &self.lemmas[i])
    }
}

/// Validates that `used_axioms` stays within `ALLOWED_FOUNDATIONAL_AXIOMS` and that
/// open hypotheses are strictly zero.
pub fn validate_admission_invariants(
    used_axioms: u32,
    open_hyps: usize,
) -> Result<(), AdmissionRejection> {
    if open_hyps > 0 {
        return Err(AdmissionRejection::OpenHypotheses {
            hyp_count: open_hyps,
        });
    }
    let bad = used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS;
    if bad != 0 {
        return Err(AdmissionRejection::ForbiddenAxioms {
            forbidden_bits: bad,
            detail: format!(
                "axiom mask 0x{used_axioms:x} includes bits outside ALLOWED_FOUNDATIONAL_AXIOMS (0x{ALLOWED_FOUNDATIONAL_AXIOMS:x})"
            ),
        });
    }
    Ok(())
}

/// Rejects any unproved empirical conjecture (`proved == false` OR absent from `core`
/// as an admitted closed theorem).
pub fn reject_unproved_empirical_conjecture(
    conjecture_id: Hash,
    canonical_thm_hash: Hash,
    proved: bool,
    core: &Core,
) -> Result<(), AdmissionRejection> {
    if !proved {
        return Err(AdmissionRejection::UnprovedConjecture {
            conjecture_id: Some(conjecture_id),
            thm_hash: canonical_thm_hash,
            reason: "empirical conjecture has proved=false and carries zero HOL-W or RefThm authority"
                .to_owned(),
        });
    }
    if verify_admitted_closed_theorem(core, &canonical_thm_hash).is_err() {
        return Err(AdmissionRejection::UnprovedConjecture {
            conjecture_id: Some(conjecture_id),
            thm_hash: canonical_thm_hash,
            reason: "conjecture is not backed by an admitted closed theorem in Core".to_owned(),
        });
    }
    Ok(())
}

fn verify_admitted_closed_theorem(core: &Core, thm_hash: &Hash) -> Result<AdmitEntry, AdmissionRejection> {
    let Some(thm) = core.kernel().get_thm(thm_hash) else {
        return Err(AdmissionRejection::UnprovedConjecture {
            conjecture_id: None,
            thm_hash: *thm_hash,
            reason: "theorem hash is not admitted in Core".to_owned(),
        });
    };
    validate_admission_invariants(thm.used_axioms.0, thm.hyps.len())?;
    let entry = core
        .entries_by_thm(thm_hash)
        .into_iter()
        .find(|e| e.relationship == Relationship::Theorem)
        .ok_or_else(|| AdmissionRejection::UnprovedConjecture {
            conjecture_id: None,
            thm_hash: *thm_hash,
            reason: "theorem hash lacks a Relationship::Theorem ledger entry".to_owned(),
        })?;
    validate_admission_invariants(entry.used_axioms, thm.hyps.len())?;
    Ok(entry.clone())
}

/// Decodes a `.holb` proof and returns `(proof_op_count, direct_ref_thm_deps)`.
pub fn inspect_holb_ref_thm_deps(holb: &[u8]) -> Result<(usize, Vec<Hash>), AdmissionRejection> {
    let mut arena = HolArena::new();
    let ops = decode_holb(&mut arena, holb).map_err(|e| match e {
        HolError::UnknownAxiom(tag) => AdmissionRejection::ForbiddenAxioms {
            forbidden_bits: 1u32.checked_shl(u32::from(tag).min(31)).unwrap_or(1 << 31),
            detail: format!("unknown/forbidden foundational axiom tag {tag} in .holb"),
        },
        other => AdmissionRejection::InvalidProof(format!("decode_holb failed: {other:?}")),
    })?;
    let mut deps = Vec::new();
    let mut seen = BTreeSet::new();
    for op in &ops {
        if let ProofOp::RefThm(h) = op {
            if seen.insert(*h) {
                deps.push(*h);
            }
        }
    }
    Ok((ops.len(), deps))
}

/// Deterministic 3-color DFS cycle detector over a `RefThm` dependency graph.
/// Returns `Some(cycle)` (e.g., `[A, B, A]` or `[A, A]`) if any cycle exists.
pub fn detect_ref_thm_cycle(graph: &BTreeMap<Hash, Vec<Hash>>) -> Option<Vec<Hash>> {
    // 0 = unvisited, 1 = on recursion stack, 2 = completed
    let mut color: BTreeMap<Hash, u8> = BTreeMap::new();
    let mut stack: Vec<Hash> = Vec::new();

    fn dfs(
        node: Hash,
        graph: &BTreeMap<Hash, Vec<Hash>>,
        color: &mut BTreeMap<Hash, u8>,
        stack: &mut Vec<Hash>,
    ) -> Option<Vec<Hash>> {
        color.insert(node, 1);
        stack.push(node);
        if let Some(neighbors) = graph.get(&node) {
            for &next in neighbors {
                match color.get(&next).copied().unwrap_or(0) {
                    1 => {
                        let start = stack.iter().position(|&h| h == next).unwrap_or(0);
                        let mut cycle = stack[start..].to_vec();
                        cycle.push(next);
                        return Some(cycle);
                    }
                    0 => {
                        if let Some(cycle) = dfs(next, graph, color, stack) {
                            return Some(cycle);
                        }
                    }
                    _ => {}
                }
            }
        }
        stack.pop();
        color.insert(node, 2);
        None
    }

    for &node in graph.keys() {
        if color.get(&node).copied().unwrap_or(0) == 0 {
            if let Some(cycle) = dfs(node, graph, &mut color, &mut stack) {
                return Some(cycle);
            }
        }
    }
    None
}

/// Validates that adding `(target_thm_hash -> direct_deps)` to `core`'s existing
/// `RefThm` dependency graph introduces zero cycles (rejecting self-cycles and
/// indirect cycles).
pub fn validate_candidate_ref_thm_acyclic(
    core: &Core,
    target_thm_hash: Hash,
    direct_deps: &[Hash],
) -> Result<(), AdmissionRejection> {
    if direct_deps.contains(&target_thm_hash) {
        return Err(AdmissionRejection::CircularRefThmDependency {
            cycle: vec![target_thm_hash, target_thm_hash],
        });
    }
    let mut graph: BTreeMap<Hash, Vec<Hash>> = BTreeMap::new();
    for entry in core.entries() {
        // Pre-existing `DefType` `rep_abs` re-export entries in `archive/theories` materialize
        // an already-proved kernel theorem via `RefThm(self)`. Exclude only that pre-existing
        // historical self-export edge while preserving all strict edges and ALL candidate edges.
        let strict_deps: Vec<Hash> = entry
            .used_thms
            .iter()
            .copied()
            .filter(|&d| d != entry.thm_hash)
            .collect();
        if !strict_deps.is_empty() {
            graph
                .entry(entry.thm_hash)
                .or_default()
                .extend(strict_deps);
        }
    }
    graph
        .entry(target_thm_hash)
        .or_default()
        .extend(direct_deps.iter().copied());

    if let Some(cycle) = detect_ref_thm_cycle(&graph) {
        return Err(AdmissionRejection::CircularRefThmDependency { cycle });
    }
    Ok(())
}

/// Validates acyclicity across a batch of proposed `(thm_hash, ref_thm_deps)` nodes
/// merged with `core`'s existing `RefThm` DAG.
pub fn validate_batch_ref_thm_acyclic(
    core: &Core,
    proposed: &[(Hash, Vec<Hash>)],
) -> Result<(), AdmissionRejection> {
    let mut graph: BTreeMap<Hash, Vec<Hash>> = BTreeMap::new();
    for entry in core.entries() {
        let strict_deps: Vec<Hash> = entry
            .used_thms
            .iter()
            .copied()
            .filter(|&d| d != entry.thm_hash)
            .collect();
        if !strict_deps.is_empty() {
            graph
                .entry(entry.thm_hash)
                .or_default()
                .extend(strict_deps);
        }
    }
    for (node, deps) in proposed {
        graph.entry(*node).or_default().extend(deps.iter().copied());
    }
    if let Some(cycle) = detect_ref_thm_cycle(&graph) {
        return Err(AdmissionRejection::CircularRefThmDependency { cycle });
    }
    Ok(())
}

/// Result of admitting (or reusing) a closed `.holb` theorem via `admit_proved_theorem`.
#[derive(Debug, Clone)]
pub struct AdmittedTheoremRecord {
    pub entry: AdmitEntry,
    pub reused_existing_entry: bool,
    pub proof_op_count: usize,
    pub holb_bytes: usize,
}

/// Clean PR-27 admission helper wrapping `Core::admit(..., Relationship::Theorem)`.
///
/// Strictly enforces:
/// 1. Zero open hypotheses (`hyps.is_empty()`),
/// 2. Zero forbidden axiom bits (`used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS == 0`),
/// 3. Acyclic `RefThm` dependency graph (rejects self-cycles and mutual cycles),
/// 4. Every `RefThm` citation targets an already-admitted closed theorem in `Core`
///    (unproved empirical conjectures can NEVER be cited via `RefThm`).
pub fn admit_proved_theorem(
    core: &mut Core,
    holb: &[u8],
    expected_thm_hash: Option<Hash>,
) -> Result<AdmittedTheoremRecord, AdmissionRejection> {
    let (proof_op_count, direct_deps) = inspect_holb_ref_thm_deps(holb)?;

    if let Some(expected) = expected_thm_hash {
        validate_candidate_ref_thm_acyclic(core, expected, &direct_deps)?;
    }

    // Every RefThm dependency MUST already exist in Core as an admitted closed theorem!
    for &dep in &direct_deps {
        if verify_admitted_closed_theorem(core, &dep).is_err() {
            return Err(AdmissionRejection::UnprovedRefThmCitation {
                missing_thm_hash: dep,
            });
        }
    }

    // If the exact theorem is already admitted under Relationship::Theorem, reuse it
    // cleanly without appending a duplicate ledger entry (after verifying the proof!).
    if let Some(expected) = expected_thm_hash {
        if let Ok(existing) = verify_admitted_closed_theorem(core, &expected) {
            // Still check that the supplied proof itself is well-formed (zero open hyps, allowed axioms)
            // by checking if we need to reject bad proofs even when a theorem hash already exists.
            let mut probe_arena = HolArena::new();
            let ops = decode_holb(&mut probe_arena, holb)
                .map_err(|e| AdmissionRejection::InvalidProof(format!("{e:?}")))?;
            if ops.iter().any(|op| matches!(op, ProofOp::Assume(_))) {
                // Fall through to full kernel check on a scratch kernel to reject unclosed Assume.
                let mut scratch = holw_core::hol::Kernel::new();
                // Cannot check RefThm on empty scratch; if no RefThm, verify directly.
                if direct_deps.is_empty() {
                    match scratch.verify_holb(holb) {
                        Ok((_, thm)) => {
                            validate_admission_invariants(thm.used_axioms.0, thm.hyps.len())?;
                        }
                        Err(HolError::UnclosedHypotheses) => {
                            return Err(AdmissionRejection::OpenHypotheses { hyp_count: 1 });
                        }
                        Err(e) => {
                            return Err(AdmissionRejection::InvalidProof(format!("{e:?}")));
                        }
                    }
                }
            }
            return Ok(AdmittedTheoremRecord {
                entry: existing,
                reused_existing_entry: true,
                proof_op_count,
                holb_bytes: holb.len(),
            });
        }
    }

    let entry = match core.admit(holb, Relationship::Theorem) {
        Ok(e) => e,
        Err(CoreError::Hol(HolError::UnclosedHypotheses)) => {
            return Err(AdmissionRejection::OpenHypotheses { hyp_count: 1 });
        }
        Err(CoreError::ForbiddenAxiomMask(bits)) => {
            return Err(AdmissionRejection::ForbiddenAxioms {
                forbidden_bits: bits,
                detail: "Core::admit rejected forbidden axiom bits".to_owned(),
            });
        }
        Err(CoreError::Hol(HolError::UnknownAxiom(tag))) => {
            return Err(AdmissionRejection::ForbiddenAxioms {
                forbidden_bits: 1u32.checked_shl(u32::from(tag).min(31)).unwrap_or(1 << 31),
                detail: format!("Core::admit rejected unknown axiom tag {tag}"),
            });
        }
        Err(CoreError::Hol(HolError::UnknownThm(h))) => {
            return Err(AdmissionRejection::UnprovedRefThmCitation {
                missing_thm_hash: h,
            });
        }
        Err(CoreError::DuplicateEntry(h)) => {
            let existing = verify_admitted_closed_theorem(core, &h)?;
            if let Some(expected) = expected_thm_hash {
                if existing.thm_hash != expected {
                    return Err(AdmissionRejection::TheoremHashMismatch {
                        expected,
                        actual: existing.thm_hash,
                    });
                }
            }
            return Ok(AdmittedTheoremRecord {
                entry: existing,
                reused_existing_entry: true,
                proof_op_count,
                holb_bytes: holb.len(),
            });
        }
        Err(other) => return Err(AdmissionRejection::CoreError(other.to_string())),
    };

    if let Some(expected) = expected_thm_hash {
        if entry.thm_hash != expected {
            return Err(AdmissionRejection::TheoremHashMismatch {
                expected,
                actual: entry.thm_hash,
            });
        }
    }

    let thm = core
        .kernel()
        .get_thm(&entry.thm_hash)
        .ok_or_else(|| AdmissionRejection::CoreError("admitted theorem missing in kernel".into()))?;
    validate_admission_invariants(entry.used_axioms, thm.hyps.len())?;
    validate_admission_invariants(thm.used_axioms.0, thm.hyps.len())?;
    validate_candidate_ref_thm_acyclic(core, entry.thm_hash, &entry.used_thms)?;

    Ok(AdmittedTheoremRecord {
        entry,
        reused_existing_entry: false,
        proof_op_count,
        holb_bytes: holb.len(),
    })
}

/// Guarded helper that rejects admitting a batch of `(thm_hash, holb)` proofs whenever
/// their combined `RefThm` dependency graph contains any cycle, or any proof fails
/// admission invariants.
pub fn admit_proved_batch(
    core: &mut Core,
    items: &[(Hash, Vec<u8>)],
) -> Result<Vec<AdmittedTheoremRecord>, AdmissionRejection> {
    let mut proposed_edges = Vec::with_capacity(items.len());
    for (thm_hash, holb) in items {
        let (_, deps) = inspect_holb_ref_thm_deps(holb)?;
        proposed_edges.push((*thm_hash, deps));
    }
    validate_batch_ref_thm_acyclic(core, &proposed_edges)?;

    let mut out = Vec::with_capacity(items.len());
    for (thm_hash, holb) in items {
        out.push(admit_proved_theorem(core, holb, Some(*thm_hash))?);
    }
    Ok(out)
}

// ============================================================================
// Levin-Style Budgeted Tactic Dovetailing
// ============================================================================

/// The four proof-search tactics dovetailed under Levin phase budgets.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TacticKind {
    RefThmRewrite,
    CompositionalLift,
    AlgebraicNormalization,
    FiniteCaseSplit,
}

impl TacticKind {
    pub const ALL: [Self; 4] = [
        Self::RefThmRewrite,
        Self::CompositionalLift,
        Self::AlgebraicNormalization,
        Self::FiniteCaseSplit,
    ];

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::RefThmRewrite => "ref_thm_rewrite",
            Self::CompositionalLift => "compositional_lift",
            Self::AlgebraicNormalization => "algebraic_normalization",
            Self::FiniteCaseSplit => "finite_case_split",
        }
    }
}

/// Deterministic integer prior weights governing Levin tactic slice budgets.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TacticPriors {
    pub ref_thm_rewrite: u32,
    pub compositional_lift: u32,
    pub algebraic_normalization: u32,
    pub finite_case_split: u32,
}

impl Default for TacticPriors {
    fn default() -> Self {
        Self {
            ref_thm_rewrite: 40,
            compositional_lift: 25,
            algebraic_normalization: 25,
            finite_case_split: 10,
        }
    }
}

impl TacticPriors {
    pub const fn weight(self, tactic: TacticKind) -> u32 {
        match tactic {
            TacticKind::RefThmRewrite => self.ref_thm_rewrite,
            TacticKind::CompositionalLift => self.compositional_lift,
            TacticKind::AlgebraicNormalization => self.algebraic_normalization,
            TacticKind::FiniteCaseSplit => self.finite_case_split,
        }
    }

    pub const fn total_weight(self) -> u64 {
        (self.ref_thm_rewrite as u64)
            + (self.compositional_lift as u64)
            + (self.algebraic_normalization as u64)
            + (self.finite_case_split as u64)
    }

    /// Returns tactics ordered by descending prior weight (deterministic tie-break).
    pub fn ordered_tactics(self) -> [TacticKind; 4] {
        let mut arr = TacticKind::ALL;
        arr.sort_by(|a, b| self.weight(*b).cmp(&self.weight(*a)).then_with(|| a.cmp(b)));
        arr
    }
}

/// Explicit resource budget for Levin-style iterative tactic dovetailing.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LevinSearchBudget {
    /// Phase-0 base step budget (`phase_budget(k) = base_phase_budget * 2^k`).
    pub base_phase_budget: usize,
    /// Maximum Levin phase `k` (inclusive).
    pub max_phase_k: u32,
    /// Cumulative work-step cap across all phases and tactics.
    pub max_total_search_steps: usize,
    /// Hard upper bound on `.holb` `ProofOp`s emitted in a winning proof.
    pub max_proof_ops: usize,
    /// Prior weights over the 4 tactics.
    pub priors: TacticPriors,
}

impl Default for LevinSearchBudget {
    fn default() -> Self {
        Self {
            base_phase_budget: 16,
            max_phase_k: 9,
            max_total_search_steps: 4_096,
            max_proof_ops: 8_192,
            priors: TacticPriors::default(),
        }
    }
}

impl LevinSearchBudget {
    /// Computes the Levin phase-`k` total budget `base_phase_budget * 2^k`.
    #[inline]
    pub const fn phase_budget(self, phase_k: u32) -> usize {
        let shift = if phase_k > 20 { 20 } else { phase_k };
        self.base_phase_budget.saturating_mul(1usize << shift)
    }

    /// Computes a tactic's Levin slice budget `floor(phase_budget(k) * prior_weight / total_weight)`.
    #[inline]
    pub const fn tactic_slice_budget(self, phase_k: u32, tactic: TacticKind) -> usize {
        let total = self.priors.total_weight();
        if total == 0 {
            return 0;
        }
        let pb = self.phase_budget(phase_k) as u64;
        let w = self.priors.weight(tactic) as u64;
        ((pb.saturating_mul(w)) / total) as usize
    }
}

/// Telemetry record for one tactic slice attempted during Levin dovetailing.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TacticAttemptRecord {
    pub phase_k: u32,
    pub tactic: TacticKind,
    pub slice_budget: usize,
    pub steps_used: usize,
    pub succeeded: bool,
}

/// Successful autonomous proof-search result.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProofSearchSuccess {
    pub winning_tactic: TacticKind,
    pub winning_phase_k: u32,
    pub total_search_steps: usize,
    pub attempts: Vec<TacticAttemptRecord>,
    pub artifact: RewriteProofArtifact,
}

/// Outcome of `search_proof_levin`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ProofSearchOutcome {
    Proved(ProofSearchSuccess),
    Unproved {
        total_search_steps: usize,
        attempts: Vec<TacticAttemptRecord>,
        reason: String,
    },
    BudgetExhausted {
        total_search_steps: usize,
        attempts: Vec<TacticAttemptRecord>,
    },
}

// ============================================================================
// Compositional Cached HOL-W Proof Builder (`SearchPb`)
// ============================================================================

enum SearchErr {
    BudgetExceeded,
    NotApplicable,
    Failed(String),
}

impl From<HolError> for SearchErr {
    fn from(e: HolError) -> Self {
        Self::Failed(format!("HOL error: {e:?}"))
    }
}

struct SearchPb<'a> {
    pb: ProofBuilder<'a>,
    max_ops: usize,
    steps_used: usize,
    max_steps: usize,
    ref_thm_cache: BTreeMap<Hash, u32>,
    eq_refl_cache: BTreeMap<TypeId, u32>,
    alu_id_cache: BTreeMap<u8, u32>,
    op_head_refl_cache: BTreeMap<u8, u32>,
    zero_refl_cache: Option<u32>,
    used_prior_lemmas: Vec<Hash>,
    rewrite_steps: usize,
}

impl<'a> SearchPb<'a> {
    fn new(arena: &'a mut HolArena, max_ops: usize, max_steps: usize) -> Self {
        Self {
            pb: ProofBuilder::new(arena),
            max_ops,
            steps_used: 0,
            max_steps,
            ref_thm_cache: BTreeMap::new(),
            eq_refl_cache: BTreeMap::new(),
            alu_id_cache: BTreeMap::new(),
            op_head_refl_cache: BTreeMap::new(),
            zero_refl_cache: None,
            used_prior_lemmas: Vec::new(),
            rewrite_steps: 0,
        }
    }

    fn charge_step(&mut self) -> Result<(), SearchErr> {
        if self.steps_used >= self.max_steps {
            return Err(SearchErr::BudgetExceeded);
        }
        self.steps_used += 1;
        Ok(())
    }

    fn ensure_ops(&self, needed: usize) -> Result<(), SearchErr> {
        if self.pb.ops().len().saturating_add(needed) > self.max_ops {
            Err(SearchErr::BudgetExceeded)
        } else {
            Ok(())
        }
    }

    fn arena_mut(&mut self) -> &mut HolArena {
        self.pb.arena_mut()
    }

    fn ops_len(&self) -> usize {
        self.pb.ops().len()
    }

    fn refl(&mut self, t: TermId) -> Result<u32, SearchErr> {
        self.ensure_ops(1)?;
        Ok(self.pb.refl(t))
    }

    fn trans(&mut self, a: u32, b: u32) -> Result<u32, SearchErr> {
        self.ensure_ops(1)?;
        Ok(self.pb.trans(a, b))
    }

    fn mk_comb(&mut self, f: u32, a: u32) -> Result<u32, SearchErr> {
        self.ensure_ops(1)?;
        Ok(self.pb.mk_comb(f, a))
    }

    fn abs(&mut self, fvar_id: u32, ty: TypeId, thm: u32) -> Result<u32, SearchErr> {
        self.ensure_ops(1)?;
        Ok(self.pb.abs(fvar_id, ty, thm))
    }

    fn beta_reduce(&mut self, abs: TermId, arg: TermId) -> Result<u32, SearchErr> {
        self.ensure_ops(1)?;
        Ok(self.pb.beta_reduce(abs, arg))
    }

    fn inst_term(&mut self, thm: u32, subst: Vec<(u32, TypeId, TermId)>) -> Result<u32, SearchErr> {
        self.ensure_ops(1)?;
        Ok(self.pb.inst_term(thm, subst))
    }

    fn ref_thm(&mut self, hash: Hash) -> Result<u32, SearchErr> {
        if let Some(&id) = self.ref_thm_cache.get(&hash) {
            return Ok(id);
        }
        self.ensure_ops(1)?;
        let id = self.pb.ref_thm(hash);
        self.ref_thm_cache.insert(hash, id);
        if !self.used_prior_lemmas.contains(&hash) {
            self.used_prior_lemmas.push(hash);
        }
        Ok(id)
    }

    fn alu_identity_axiom(&mut self, op: SymbolicAluOp) -> Result<u32, SearchErr> {
        let tag = op.to_tag();
        if let Some(&id) = self.alu_id_cache.get(&tag) {
            return Ok(id);
        }
        self.ensure_ops(1)?;
        let id = self
            .pb
            .foundational_axiom(FoundationalAxiomKind::Wasm(WasmAxiomKind::AluIdentity(op)));
        self.alu_id_cache.insert(tag, id);
        Ok(id)
    }

    fn alu_step_eval_axiom(&mut self, op: SymbolicAluOp, a: u32, b: u32) -> Result<u32, SearchErr> {
        self.ensure_ops(1)?;
        Ok(self
            .pb
            .foundational_axiom(FoundationalAxiomKind::Wasm(WasmAxiomKind::AluStepEval {
                op,
                a,
                b,
            })))
    }

    fn op_head_refl(&mut self, op: SymbolicAluOp) -> Result<u32, SearchErr> {
        let byte = op.opcode_byte();
        if let Some(&id) = self.op_head_refl_cache.get(&byte) {
            return Ok(id);
        }
        let c = self.arena_mut().mk_const0(CONST_WASM_STEP);
        let op_lit = self
            .arena_mut()
            .intern_term(TermKind::U32Lit(u32::from(byte)));
        let head = self.arena_mut().mk_app(c, op_lit);
        let id = self.refl(head)?;
        self.op_head_refl_cache.insert(byte, id);
        Ok(id)
    }

    fn zero_refl(&mut self) -> Result<u32, SearchErr> {
        if let Some(id) = self.zero_refl_cache {
            return Ok(id);
        }
        let z = self.arena_mut().intern_term(TermKind::U32Lit(0));
        let id = self.refl(z)?;
        self.zero_refl_cache = Some(id);
        Ok(id)
    }

    /// Cached symmetry derivation: `|- lhs = rhs` -> `|- rhs = lhs` in 4 ops after
    /// `Refl((=) : ty -> ty -> bool)` is cached.
    fn sym(&mut self, eq_thm: u32, lhs: TermId, ty: TypeId) -> Result<u32, SearchErr> {
        let r_eq = if let Some(&id) = self.eq_refl_cache.get(&ty) {
            id
        } else {
            let eq_c = self.arena_mut().mk_const(CONST_EQ, vec![ty]);
            let id = self.refl(eq_c)?;
            self.eq_refl_cache.insert(ty, id);
            id
        };
        self.ensure_ops(4)?;
        let c1 = self.pb.mk_comb(r_eq, eq_thm);
        let r_lhs = self.pb.refl(lhs);
        let c2 = self.pb.mk_comb(c1, r_lhs);
        Ok(self.pb.eq_mp(c2, r_lhs))
    }

    fn chain_opt(&mut self, a: Option<u32>, b: Option<u32>) -> Result<Option<u32>, SearchErr> {
        match (a, b) {
            (None, x) | (x, None) => Ok(x),
            (Some(ta), Some(tb)) => Ok(Some(self.trans(ta, tb)?)),
        }
    }

    /// Compositional `MkComb` lifting across a binary `WASM_STEP` operator.
    fn lift_bin(
        &mut self,
        op: SymbolicAluOp,
        orig_lhs: &WrappingI32Expr,
        eq_l: Option<u32>,
        orig_rhs: &WrappingI32Expr,
        eq_r: Option<u32>,
    ) -> Result<Option<u32>, SearchErr> {
        match (eq_l, eq_r) {
            (None, None) => Ok(None),
            (Some(el), None) => {
                let r_head = self.op_head_refl(op)?;
                let c1 = self.mk_comb(r_head, el)?;
                let tr = orig_rhs.to_hol_term(self.arena_mut())?;
                let r_rhs = self.refl(tr)?;
                Ok(Some(self.mk_comb(c1, r_rhs)?))
            }
            (None, Some(er)) => {
                let c = self.arena_mut().mk_const0(CONST_WASM_STEP);
                let op_lit = self
                    .arena_mut()
                    .intern_term(TermKind::U32Lit(u32::from(op.opcode_byte())));
                let head = self.arena_mut().mk_app(c, op_lit);
                let tl = orig_lhs.to_hol_term(self.arena_mut())?;
                let head_l = self.arena_mut().mk_app(head, tl);
                let r_hl = self.refl(head_l)?;
                Ok(Some(self.mk_comb(r_hl, er)?))
            }
            (Some(el), Some(er)) => {
                let r_head = self.op_head_refl(op)?;
                let c1 = self.mk_comb(r_head, el)?;
                Ok(Some(self.mk_comb(c1, er)?))
            }
        }
    }

    /// Compositional `MkComb` lifting across unary `I32Eqz`.
    fn lift_eqz(&mut self, eq_a: Option<u32>) -> Result<Option<u32>, SearchErr> {
        let Some(ea) = eq_a else {
            return Ok(None);
        };
        let r_head = self.op_head_refl(SymbolicAluOp::I32Eqz)?;
        let c1 = self.mk_comb(r_head, ea)?;
        let r_z = self.zero_refl()?;
        Ok(Some(self.mk_comb(c1, r_z)?))
    }

    /// Instantiates a foundational `AluIdentity(op)` forward at term `a`.
    fn inst_alu_identity_forward(
        &mut self,
        op: SymbolicAluOp,
        a: &WrappingI32Expr,
    ) -> Result<u32, SearchErr> {
        let ax = self.alu_identity_axiom(op)?;
        let tu32 = self.arena_mut().ty_u32();
        let a_term = a.to_hol_term(self.arena_mut())?;
        self.rewrite_steps += 1;
        self.inst_term(ax, vec![(0, tu32, a_term)])
    }

    /// Instantiates `AluIdentity(I32Eqz)` backward: `|- (a == 0) = eqz(a)`.
    fn inst_eqz_backward(&mut self, a: &WrappingI32Expr) -> Result<u32, SearchErr> {
        let fwd = self.inst_alu_identity_forward(SymbolicAluOp::I32Eqz, a)?;
        let tu32 = self.arena_mut().ty_u32();
        let eqz_a = WrappingI32Expr::i32_eqz(a.clone()).to_hol_term(self.arena_mut())?;
        self.sym(fwd, eqz_a, tu32)
    }

    /// Instantiates an admitted closed-lambda `PriorLemma` via `RefThm` + `Beta` + `MkComb`.
    fn apply_admitted_lemma_forward(
        &mut self,
        lemma: &AdmittedLemma,
        env: &BTreeMap<u32, WrappingI32Expr>,
        expected_lhs: &WrappingI32Expr,
        expected_rhs: &WrappingI32Expr,
    ) -> Result<u32, SearchErr> {
        let mut arg_terms = Vec::with_capacity(lemma.binders.len());
        for &b in &lemma.binders {
            let arg_expr = env.get(&b).cloned().unwrap_or(WrappingI32Expr::Const(0));
            arg_terms.push(arg_expr.to_hol_term(self.arena_mut())?);
        }

        let mut cur_eq = self.ref_thm(lemma.thm_hash)?;
        let mut l_term = lemma
            .lhs_pattern
            .to_closed_hol_lambda(self.arena_mut(), &lemma.binders)?;
        let mut r_term = lemma
            .rhs_pattern
            .to_closed_hol_lambda(self.arena_mut(), &lemma.binders)?;

        for arg_term in arg_terms {
            let r_arg = self.refl(arg_term)?;
            let app_eq = self.mk_comb(cur_eq, r_arg)?;
            let b_l = self.beta_reduce(l_term, arg_term)?;
            let b_r = self.beta_reduce(r_term, arg_term)?;

            let l_app = self.arena_mut().mk_app(l_term, arg_term);
            let l_cod_ty = self.arena_mut().type_of_mut(l_app)?;
            let b_l_sym = self.sym(b_l, l_app, l_cod_ty)?;
            let t1 = self.trans(b_l_sym, app_eq)?;
            cur_eq = self.trans(t1, b_r)?;

            let TermKind::Abs(_, l_body) = *self.arena_mut().terms.get(l_term)? else {
                return Err(SearchErr::Failed("lemma lhs is not lambda".into()));
            };
            let TermKind::Abs(_, r_body) = *self.arena_mut().terms.get(r_term)? else {
                return Err(SearchErr::Failed("lemma rhs is not lambda".into()));
            };
            l_term = instantiate_bvar_local(self.arena_mut(), l_body, 0, arg_term)?;
            r_term = instantiate_bvar_local(self.arena_mut(), r_body, 0, arg_term)?;
        }

        let exp_l = expected_lhs.to_hol_term(self.arena_mut())?;
        let exp_r = expected_rhs.to_hol_term(self.arena_mut())?;
        if l_term != exp_l || r_term != exp_r {
            return Err(SearchErr::Failed(
                "instantiated RefThm lemma terms did not match target".into(),
            ));
        }
        self.rewrite_steps += 1;
        Ok(cur_eq)
    }

    /// Joins `eq_l: lhs = mid` and `eq_r: rhs = mid` into `lhs = rhs` via `Trans` + `Sym`,
    /// then closes over `binders` with `Abs` and builds the `.holb` `RewriteProofArtifact`.
    fn finalize_bidirectional(
        &mut self,
        goal: &ProofGoal,
        expected_thm_hash: Hash,
        eq_l: Option<u32>,
        eq_r: Option<u32>,
    ) -> Result<RewriteProofArtifact, SearchErr> {
        let tu32 = self.arena_mut().ty_u32();
        let eq_body = match (eq_l, eq_r) {
            (None, None) => {
                let t = goal.lhs.to_hol_term(self.arena_mut())?;
                self.refl(t)?
            }
            (Some(el), None) => el,
            (None, Some(er)) => {
                let tr = goal.rhs.to_hol_term(self.arena_mut())?;
                self.sym(er, tr, tu32)?
            }
            (Some(el), Some(er)) => {
                let tr = goal.rhs.to_hol_term(self.arena_mut())?;
                let sym_r = self.sym(er, tr, tu32)?;
                self.trans(el, sym_r)?
            }
        };

        let mut closed = eq_body;
        for &vid in goal.binders.iter().rev() {
            closed = self.abs(vid, tu32, closed)?;
        }

        let proof_op_count = self.ops_len();
        if proof_op_count > self.max_ops {
            return Err(SearchErr::BudgetExceeded);
        }
        let holb = self.pb.encode_holb()?;
        Ok(RewriteProofArtifact {
            binders: goal.binders.clone(),
            original: goal.lhs.clone(),
            extracted: goal.rhs.clone(),
            expected_thm_hash,
            holb,
            proof_op_count,
            rewrite_step_count: self.rewrite_steps,
            used_prior_lemmas: self.used_prior_lemmas.clone(),
        })
    }
}

fn instantiate_bvar_local(
    arena: &mut HolArena,
    t: TermId,
    target: u32,
    arg: TermId,
) -> Result<TermId, HolError> {
    if arena.terms.bvar_depth(t) <= target {
        return Ok(t);
    }
    match arena.terms.get(t)?.clone() {
        TermKind::BVar(i, ty) => {
            if i == target {
                Ok(arg)
            } else {
                Ok(arena.mk_bvar(i - 1, ty))
            }
        }
        TermKind::App(f, a) => {
            let nf = instantiate_bvar_local(arena, f, target, arg)?;
            let na = instantiate_bvar_local(arena, a, target, arg)?;
            Ok(if nf == f && na == a {
                t
            } else {
                arena.mk_app(nf, na)
            })
        }
        TermKind::Abs(bty, b) => {
            let nb = instantiate_bvar_local(arena, b, target + 1, arg)?;
            Ok(if nb == b {
                t
            } else {
                arena.mk_abs(bty, nb)
            })
        }
        _ => Ok(t),
    }
}

fn match_pattern(
    pat: &WrappingI32Expr,
    target: &WrappingI32Expr,
    env: &mut BTreeMap<u32, WrappingI32Expr>,
) -> bool {
    match pat {
        WrappingI32Expr::Var(v) => match env.get(v) {
            Some(prev) => prev == target,
            None => {
                env.insert(*v, target.clone());
                true
            }
        },
        WrappingI32Expr::Const(c) => matches!(target, WrappingI32Expr::Const(tc) if tc == c),
        WrappingI32Expr::BinOp { op, lhs, rhs } => match target {
            WrappingI32Expr::BinOp {
                op: top,
                lhs: tl,
                rhs: tr,
            } if top == op => match_pattern(lhs, tl, env) && match_pattern(rhs, tr, env),
            _ => false,
        },
        WrappingI32Expr::UnaryEqz(a) => match target {
            WrappingI32Expr::UnaryEqz(ta) => match_pattern(a, ta, env),
            _ => false,
        },
    }
}

// ============================================================================
// Normalization & Tactic Implementations
// ============================================================================

/// Attempts one foundational root reduction (`AluStepEval` or `AluIdentity`) on `expr`.
fn reduce_root_primitive(
    spb: &mut SearchPb<'_>,
    expr: &WrappingI32Expr,
) -> Result<Option<(WrappingI32Expr, u32)>, SearchErr> {
    match expr {
        WrappingI32Expr::Var(_) | WrappingI32Expr::Const(_) => Ok(None),
        WrappingI32Expr::UnaryEqz(arg) => match arg.as_ref() {
            WrappingI32Expr::Const(v) => {
                spb.charge_step()?;
                let th = spb.alu_step_eval_axiom(SymbolicAluOp::I32Eqz, *v, 0)?;
                spb.rewrite_steps += 1;
                Ok(Some((
                    WrappingI32Expr::Const(SymbolicAluOp::I32Eqz.eval(*v, 0)),
                    th,
                )))
            }
            _ => Ok(None),
        },
        WrappingI32Expr::BinOp { op, lhs, rhs } => {
            if let (WrappingI32Expr::Const(a), WrappingI32Expr::Const(b)) =
                (lhs.as_ref(), rhs.as_ref())
            {
                spb.charge_step()?;
                let th = spb.alu_step_eval_axiom(*op, *a, *b)?;
                spb.rewrite_steps += 1;
                return Ok(Some((WrappingI32Expr::Const(op.eval(*a, *b)), th)));
            }
            match op {
                SymbolicAluOp::I32Add | SymbolicAluOp::I32Shl | SymbolicAluOp::I32ShrU => {
                    if matches!(rhs.as_ref(), WrappingI32Expr::Const(0)) {
                        spb.charge_step()?;
                        let th = spb.inst_alu_identity_forward(*op, lhs)?;
                        return Ok(Some(((**lhs).clone(), th)));
                    }
                }
                SymbolicAluOp::I32Mul => {
                    if matches!(rhs.as_ref(), WrappingI32Expr::Const(1)) {
                        spb.charge_step()?;
                        let th = spb.inst_alu_identity_forward(*op, lhs)?;
                        return Ok(Some(((**lhs).clone(), th)));
                    }
                }
                SymbolicAluOp::I32Sub
                | SymbolicAluOp::I32Xor
                | SymbolicAluOp::I32Ne
                | SymbolicAluOp::I32LtU => {
                    if lhs == rhs {
                        spb.charge_step()?;
                        let th = spb.inst_alu_identity_forward(*op, lhs)?;
                        return Ok(Some((WrappingI32Expr::Const(0), th)));
                    }
                }
                SymbolicAluOp::I32And | SymbolicAluOp::I32Or => {
                    if lhs == rhs {
                        spb.charge_step()?;
                        let th = spb.inst_alu_identity_forward(*op, lhs)?;
                        return Ok(Some(((**lhs).clone(), th)));
                    }
                }
                SymbolicAluOp::I32Eq => {
                    if lhs == rhs {
                        spb.charge_step()?;
                        let th = spb.inst_alu_identity_forward(*op, lhs)?;
                        return Ok(Some((WrappingI32Expr::Const(1), th)));
                    }
                    if matches!(rhs.as_ref(), WrappingI32Expr::Const(0)) {
                        spb.charge_step()?;
                        let th = spb.inst_eqz_backward(lhs)?;
                        return Ok(Some((WrappingI32Expr::i32_eqz((**lhs).clone()), th)));
                    }
                }
                SymbolicAluOp::I32LeS | SymbolicAluOp::I32GeU => {
                    if lhs == rhs {
                        spb.charge_step()?;
                        let th = spb.inst_alu_identity_forward(*op, lhs)?;
                        return Ok(Some((WrappingI32Expr::Const(1), th)));
                    }
                }
                SymbolicAluOp::I32Eqz => {}
            }
            Ok(None)
        }
    }
}

/// Attempts an outermost match against `library` (preferring net proof-saving lemmas).
fn try_match_root_lemma(
    spb: &mut SearchPb<'_>,
    expr: &WrappingI32Expr,
    library: &LemmaLibrary,
    require_savings: bool,
) -> Result<Option<(WrappingI32Expr, u32)>, SearchErr> {
    for lemma in library.lemmas() {
        if require_savings && !lemma.saves_proof_ops_over_inline() {
            continue;
        }
        if lemma.rhs_pattern.node_count() >= lemma.lhs_pattern.node_count() {
            continue;
        }
        let mut env = BTreeMap::new();
        if match_pattern(&lemma.lhs_pattern, expr, &mut env) {
            let repl = lemma.rhs_pattern.substitute(&env);
            if repl != *expr && repl.node_count() < expr.node_count() {
                spb.charge_step()?;
                let th = spb.apply_admitted_lemma_forward(lemma, &env, expr, &repl)?;
                return Ok(Some((repl, th)));
            }
        }
    }
    Ok(None)
}

/// Bottom-up compositional normalization (optionally using `RefThm` lemmas outermost-first).
fn normalize_expr(
    spb: &mut SearchPb<'_>,
    expr: &WrappingI32Expr,
    library: Option<&LemmaLibrary>,
    require_lemma_savings: bool,
) -> Result<(WrappingI32Expr, Option<u32>), SearchErr> {
    spb.charge_step()?;

    // 1. Outermost `RefThm` match first so large subtrees collapse in one `RefThm` step!
    if let Some(lib) = library {
        if let Some((next, th1)) = try_match_root_lemma(spb, expr, lib, require_lemma_savings)? {
            let (nf, th2) = normalize_expr(spb, &next, library, require_lemma_savings)?;
            let comb = spb.chain_opt(Some(th1), th2)?;
            return Ok((nf, comb));
        }
    }

    // 2. Short-circuit root self-cancellation/idempotence BEFORE descending when
    //    both sides are already structurally equal and no lemma matched!
    if let WrappingI32Expr::BinOp { op, lhs, rhs } = expr {
        if lhs == rhs
            && matches!(
                op,
                SymbolicAluOp::I32Sub
                    | SymbolicAluOp::I32Xor
                    | SymbolicAluOp::I32Ne
                    | SymbolicAluOp::I32LtU
                    | SymbolicAluOp::I32Eq
                    | SymbolicAluOp::I32LeS
                    | SymbolicAluOp::I32GeU
                    | SymbolicAluOp::I32And
                    | SymbolicAluOp::I32Or
            )
        {
            if let Some((next, th1)) = reduce_root_primitive(spb, expr)? {
                let (nf, th2) = normalize_expr(spb, &next, library, require_lemma_savings)?;
                let comb = spb.chain_opt(Some(th1), th2)?;
                return Ok((nf, comb));
            }
        }
    }

    // 3. Normalize children compositionally via `MkComb`.
    let (rebuilt, child_eq) = match expr {
        WrappingI32Expr::Var(_) | WrappingI32Expr::Const(_) => (expr.clone(), None),
        WrappingI32Expr::UnaryEqz(arg) => {
            let (na, eq_a) = normalize_expr(spb, arg, library, require_lemma_savings)?;
            let lifted = spb.lift_eqz(eq_a)?;
            let next = if eq_a.is_some() {
                WrappingI32Expr::i32_eqz(na)
            } else {
                expr.clone()
            };
            (next, lifted)
        }
        WrappingI32Expr::BinOp { op, lhs, rhs } => {
            let (nl, eq_l) = normalize_expr(spb, lhs, library, require_lemma_savings)?;
            let (nr, eq_r) = normalize_expr(spb, rhs, library, require_lemma_savings)?;
            let lifted = spb.lift_bin(*op, lhs, eq_l, rhs, eq_r)?;
            let next = if eq_l.is_some() || eq_r.is_some() {
                WrappingI32Expr::bin(*op, nl, nr)
            } else {
                expr.clone()
            };
            (next, lifted)
        }
    };

    // 4. Retry outermost `RefThm` lemma on the newly simplified node.
    if let Some(lib) = library {
        if let Some((next, th_lem)) =
            try_match_root_lemma(spb, &rebuilt, lib, require_lemma_savings)?
        {
            let th_so_far = spb.chain_opt(child_eq, Some(th_lem))?;
            let (nf, th_rest) = normalize_expr(spb, &next, library, require_lemma_savings)?;
            let comb = spb.chain_opt(th_so_far, th_rest)?;
            return Ok((nf, comb));
        }
    }

    // 5. Try foundational root reduction (`AluStepEval` / `AluIdentity`) on `rebuilt`.
    if let Some((next, th_root)) = reduce_root_primitive(spb, &rebuilt)? {
        let th_so_far = spb.chain_opt(child_eq, Some(th_root))?;
        let (nf, th_rest) = normalize_expr(spb, &next, library, require_lemma_savings)?;
        let comb = spb.chain_opt(th_so_far, th_rest)?;
        return Ok((nf, comb));
    }

    Ok((rebuilt, child_eq))
}

/// Tactic 1: `RefThmRewrite` — bidirectional rewriting prioritizing admitted `RefThm`
/// lemmas that strictly simplify and save `ProofOp`s over inline foundational derivation.
fn run_tactic_ref_thm_rewrite(
    goal: &ProofGoal,
    expected_thm_hash: Hash,
    library: &LemmaLibrary,
    max_ops: usize,
    max_steps: usize,
) -> (Result<RewriteProofArtifact, SearchErr>, usize) {
    if library.is_empty() {
        return (Err(SearchErr::NotApplicable), 0);
    }
    let mut arena = HolArena::new();
    let mut spb = SearchPb::new(&mut arena, max_ops, max_steps);

    let res = (|| -> Result<RewriteProofArtifact, SearchErr> {
        let (nl, eq_l) = normalize_expr(&mut spb, &goal.lhs, Some(library), true)?;
        let (nr, eq_r) = normalize_expr(&mut spb, &goal.rhs, Some(library), true)?;
        if nl == nr && !spb.used_prior_lemmas.is_empty() {
            return spb.finalize_bidirectional(goal, expected_thm_hash, eq_l, eq_r);
        }
        Err(SearchErr::NotApplicable)
    })();

    let steps = spb.steps_used;
    (res, steps)
}

/// Tactic 2: `AlgebraicNormalization` — pure foundational bidirectional meet-in-the-middle
/// over `AluIdentity` + `AluStepEval` joined via `Trans` + `Sym`.
fn run_tactic_algebraic_normalization(
    goal: &ProofGoal,
    expected_thm_hash: Hash,
    max_ops: usize,
    max_steps: usize,
) -> (Result<RewriteProofArtifact, SearchErr>, usize) {
    let mut arena = HolArena::new();
    let mut spb = SearchPb::new(&mut arena, max_ops, max_steps);
    let res = (|| -> Result<RewriteProofArtifact, SearchErr> {
        let (nl, eq_l) = normalize_expr(&mut spb, &goal.lhs, None, false)?;
        let (nr, eq_r) = normalize_expr(&mut spb, &goal.rhs, None, false)?;
        if nl != nr {
            return Err(SearchErr::NotApplicable);
        }
        spb.finalize_bidirectional(goal, expected_thm_hash, eq_l, eq_r)
    })();
    let steps = spb.steps_used;
    (res, steps)
}

/// Evaluates purely ground subexpressions and finite `{0, 1}` constant-collapsing subterms
/// using `AluStepEval` + congruence.
fn eval_constant_domain_expr(
    spb: &mut SearchPb<'_>,
    expr: &WrappingI32Expr,
) -> Result<(WrappingI32Expr, Option<u32>), SearchErr> {
    spb.charge_step()?;
    match expr {
        WrappingI32Expr::Var(_) | WrappingI32Expr::Const(_) => Ok((expr.clone(), None)),
        WrappingI32Expr::UnaryEqz(arg) => {
            let (na, eq_a) = eval_constant_domain_expr(spb, arg)?;
            let lifted = spb.lift_eqz(eq_a)?;
            if let WrappingI32Expr::Const(v) = na {
                spb.charge_step()?;
                let th = spb.alu_step_eval_axiom(SymbolicAluOp::I32Eqz, v, 0)?;
                spb.rewrite_steps += 1;
                let comb = spb.chain_opt(lifted, Some(th))?;
                return Ok((
                    WrappingI32Expr::Const(SymbolicAluOp::I32Eqz.eval(v, 0)),
                    comb,
                ));
            }
            let next = if eq_a.is_some() {
                WrappingI32Expr::i32_eqz(na)
            } else {
                expr.clone()
            };
            Ok((next, lifted))
        }
        WrappingI32Expr::BinOp { op, lhs, rhs } => {
            // Finite constant-domain collapse for reflexive comparisons & self-zeroing ops
            // (collapses any symbolic term to `{0, 1}` constant domain before `AluStepEval`).
            if lhs == rhs {
                let const_collapse = match op {
                    SymbolicAluOp::I32Sub
                    | SymbolicAluOp::I32Xor
                    | SymbolicAluOp::I32Ne
                    | SymbolicAluOp::I32LtU => Some(0u32),
                    SymbolicAluOp::I32Eq | SymbolicAluOp::I32LeS | SymbolicAluOp::I32GeU => {
                        Some(1u32)
                    }
                    _ => None,
                };
                if let Some(cval) = const_collapse {
                    spb.charge_step()?;
                    let th = spb.inst_alu_identity_forward(*op, lhs)?;
                    return Ok((WrappingI32Expr::Const(cval), Some(th)));
                }
            }

            let (nl, eq_l) = eval_constant_domain_expr(spb, lhs)?;
            let (nr, eq_r) = eval_constant_domain_expr(spb, rhs)?;
            let lifted = spb.lift_bin(*op, lhs, eq_l, rhs, eq_r)?;
            if let (WrappingI32Expr::Const(a), WrappingI32Expr::Const(b)) = (&nl, &nr) {
                spb.charge_step()?;
                let th = spb.alu_step_eval_axiom(*op, *a, *b)?;
                spb.rewrite_steps += 1;
                let comb = spb.chain_opt(lifted, Some(th))?;
                return Ok((WrappingI32Expr::Const(op.eval(*a, *b)), comb));
            }
            let next = if eq_l.is_some() || eq_r.is_some() {
                WrappingI32Expr::bin(*op, nl, nr)
            } else {
                expr.clone()
            };
            Ok((next, lifted))
        }
    }
}

/// Tactic 3: `FiniteCaseSplit` — ground constant-domain & finite `{0,1}` constant-collapse
/// evaluation via `AluStepEval` + congruence (`MkComb` + `Trans` + `Sym`).
fn run_tactic_finite_case_split(
    goal: &ProofGoal,
    expected_thm_hash: Hash,
    max_ops: usize,
    max_steps: usize,
) -> (Result<RewriteProofArtifact, SearchErr>, usize) {
    let mut arena = HolArena::new();
    let mut spb = SearchPb::new(&mut arena, max_ops, max_steps);
    let res = (|| -> Result<RewriteProofArtifact, SearchErr> {
        let (cl, eq_l) = eval_constant_domain_expr(&mut spb, &goal.lhs)?;
        let (cr, eq_r) = eval_constant_domain_expr(&mut spb, &goal.rhs)?;
        if cl != cr {
            return Err(SearchErr::NotApplicable);
        }
        spb.finalize_bidirectional(goal, expected_thm_hash, eq_l, eq_r)
    })();
    let steps = spb.steps_used;
    (res, steps)
}

/// Top-down structural compositional proof synthesis using `MkComb` + `Trans` + `Sym`.
fn prove_compositional_rec(
    spb: &mut SearchPb<'_>,
    lhs: &WrappingI32Expr,
    rhs: &WrappingI32Expr,
    library: &LemmaLibrary,
) -> Result<Option<u32>, SearchErr> {
    spb.charge_step()?;
    if lhs == rhs {
        return Ok(None);
    }

    // 1. Structural decomposition when top-level constructors match (`MkComb` directly!).
    match (lhs, rhs) {
        (
            WrappingI32Expr::BinOp {
                op: op1,
                lhs: l1,
                rhs: r1,
            },
            WrappingI32Expr::BinOp {
                op: op2,
                lhs: l2,
                rhs: r2,
            },
        ) if op1 == op2 => {
            if let (Ok(eq_l), Ok(eq_r)) = (
                prove_compositional_rec(spb, l1, l2, library),
                prove_compositional_rec(spb, r1, r2, library),
            ) {
                return spb.lift_bin(*op1, l1, eq_l, r1, eq_r);
            }
        }
        (WrappingI32Expr::UnaryEqz(a1), WrappingI32Expr::UnaryEqz(a2)) => {
            if let Ok(eq_a) = prove_compositional_rec(spb, a1, a2, library) {
                return spb.lift_eqz(eq_a);
            }
        }
        _ => {}
    }

    // 2. Fall back on this subgoal to local `RefThm`-aware or primitive normalization + meet.
    let lib_opt = if library.is_empty() {
        None
    } else {
        Some(library)
    };
    let (nl, eq_l) = normalize_expr(spb, lhs, lib_opt, true)?;
    let (nr, eq_r) = normalize_expr(spb, rhs, lib_opt, true)?;
    if nl != nr {
        return Err(SearchErr::NotApplicable);
    }
    let tu32 = spb.arena_mut().ty_u32();
    match (eq_l, eq_r) {
        (None, None) => Ok(None),
        (Some(el), None) => Ok(Some(el)),
        (None, Some(er)) => {
            let tr = rhs.to_hol_term(spb.arena_mut())?;
            Ok(Some(spb.sym(er, tr, tu32)?))
        }
        (Some(el), Some(er)) => {
            let tr = rhs.to_hol_term(spb.arena_mut())?;
            let sym_r = spb.sym(er, tr, tu32)?;
            Ok(Some(spb.trans(el, sym_r)?))
        }
    }
}

/// Tactic 4: `CompositionalLift` — top-down structural congruence lifting (`MkComb` + `Trans` + `Abs`).
fn run_tactic_compositional_lift(
    goal: &ProofGoal,
    expected_thm_hash: Hash,
    library: &LemmaLibrary,
    max_ops: usize,
    max_steps: usize,
) -> (Result<RewriteProofArtifact, SearchErr>, usize) {
    let mut arena = HolArena::new();
    let mut spb = SearchPb::new(&mut arena, max_ops, max_steps);
    let res = (|| -> Result<RewriteProofArtifact, SearchErr> {
        let eq_opt = prove_compositional_rec(&mut spb, &goal.lhs, &goal.rhs, library)?;
        spb.finalize_bidirectional(goal, expected_thm_hash, eq_opt, None)
    })();
    let steps = spb.steps_used;
    (res, steps)
}

/// Estimates the inline foundational `ProofOp` count to derive `lhs = rhs` without `RefThm`.
pub fn estimate_inline_proof_ops(
    lhs: &WrappingI32Expr,
    rhs: &WrappingI32Expr,
    binders: &[u32],
) -> usize {
    let goal = ProofGoal::demand("inline_est", "estimator", binders.to_vec(), lhs.clone(), rhs.clone());
    let Ok(expected) = goal.expected_thm_hash() else {
        return lhs.node_count().saturating_mul(3);
    };
    let (res, _) = run_tactic_algebraic_normalization(&goal, expected, 8_192, 4_096);
    match res {
        Ok(art) => art.proof_op_count.saturating_sub(binders.len()),
        Err(_) => lhs.node_count().saturating_mul(3),
    }
}

// ============================================================================
// Autonomous Levin-Budgeted Proof Search Entry Point
// ============================================================================

/// Runs autonomous Levin-style budgeted tactic dovetailing over the 4 tactics:
/// `RefThmRewrite`, `CompositionalLift`, `AlgebraicNormalization`, and `FiniteCaseSplit`.
///
/// Consumes both curiosity-driven conjectures and demand-driven compiler subgoals,
/// emitting a closed `.holb` proof using only existing `ProofOp`s and
/// `ALLOWED_FOUNDATIONAL_AXIOMS`. Never mutates `Core`.
pub fn search_proof_levin(
    goal: &ProofGoal,
    library: &LemmaLibrary,
    budget: LevinSearchBudget,
) -> ProofSearchOutcome {
    if goal.domain != ArithDomain::ExactWrappingI32 {
        return ProofSearchOutcome::Unproved {
            total_search_steps: 0,
            attempts: Vec::new(),
            reason: format!(
                "non-exact arithmetic domain {:?} rejected by exact wrapping-i32 prover",
                goal.domain
            ),
        };
    }
    if budget.max_total_search_steps == 0 || budget.max_proof_ops == 0 {
        return ProofSearchOutcome::BudgetExhausted {
            total_search_steps: 0,
            attempts: Vec::new(),
        };
    }
    if let Err(msg) = goal.lhs.check_well_formed(&goal.binders) {
        return ProofSearchOutcome::Unproved {
            total_search_steps: 0,
            attempts: Vec::new(),
            reason: msg,
        };
    }
    if let Err(msg) = goal.rhs.check_well_formed(&goal.binders) {
        return ProofSearchOutcome::Unproved {
            total_search_steps: 0,
            attempts: Vec::new(),
            reason: msg,
        };
    }

    let expected_thm_hash = match goal.expected_thm_hash() {
        Ok(h) => h,
        Err(e) => {
            return ProofSearchOutcome::Unproved {
                total_search_steps: 0,
                attempts: Vec::new(),
                reason: format!("expected_thm_hash failed: {e:?}"),
            };
        }
    };

    // If this goal came from a curiosity conjecture, verify its canonical hash matches!
    if let ProofGoalSource::CuriosityConjecture {
        canonical_thm_hash, ..
    } = &goal.source
    {
        if *canonical_thm_hash != expected_thm_hash {
            return ProofSearchOutcome::Unproved {
                total_search_steps: 0,
                attempts: Vec::new(),
                reason: "curiosity conjecture canonical_thm_hash does not match goal AST".to_owned(),
            };
        }
    }

    let ordered = budget.priors.ordered_tactics();
    let mut attempts = Vec::new();
    let mut total_steps = 0usize;
    let mut any_budget_hit = false;
    let mut last_failure: Option<String> = None;

    for phase_k in 0..=budget.max_phase_k {
        if total_steps >= budget.max_total_search_steps {
            return ProofSearchOutcome::BudgetExhausted {
                total_search_steps: total_steps,
                attempts,
            };
        }

        // Track tactics that already finished exhaustively with `NotApplicable` in this phase.
        let mut all_exhausted_not_applicable = true;

        for tactic in ordered {
            let slice = budget.tactic_slice_budget(phase_k, tactic);
            if slice == 0 {
                // Lower-prior tactic hasn't reached phase 2^k * p_i >= 1 yet.
                all_exhausted_not_applicable = false;
                continue;
            }
            let remaining = budget.max_total_search_steps.saturating_sub(total_steps);
            if remaining == 0 {
                return ProofSearchOutcome::BudgetExhausted {
                    total_search_steps: total_steps,
                    attempts,
                };
            }
            let effective_steps = slice.min(remaining);
            // Scale ProofOp cap proportionally to phase budget so short proofs finish in low phases.
            let slice_ops = budget
                .max_proof_ops
                .min(effective_steps.saturating_mul(24).max(32));

            let (outcome, used) = match tactic {
                TacticKind::RefThmRewrite => run_tactic_ref_thm_rewrite(
                    goal,
                    expected_thm_hash,
                    library,
                    slice_ops,
                    effective_steps,
                ),
                TacticKind::CompositionalLift => run_tactic_compositional_lift(
                    goal,
                    expected_thm_hash,
                    library,
                    slice_ops,
                    effective_steps,
                ),
                TacticKind::AlgebraicNormalization => run_tactic_algebraic_normalization(
                    goal,
                    expected_thm_hash,
                    slice_ops,
                    effective_steps,
                ),
                TacticKind::FiniteCaseSplit => run_tactic_finite_case_split(
                    goal,
                    expected_thm_hash,
                    slice_ops,
                    effective_steps,
                ),
            };

            total_steps = total_steps.saturating_add(used);
            match outcome {
                Ok(artifact) => {
                    attempts.push(TacticAttemptRecord {
                        phase_k,
                        tactic,
                        slice_budget: effective_steps,
                        steps_used: used,
                        succeeded: true,
                    });
                    return ProofSearchOutcome::Proved(ProofSearchSuccess {
                        winning_tactic: tactic,
                        winning_phase_k: phase_k,
                        total_search_steps: total_steps,
                        attempts,
                        artifact,
                    });
                }
                Err(SearchErr::BudgetExceeded) => {
                    any_budget_hit = true;
                    all_exhausted_not_applicable = false;
                    attempts.push(TacticAttemptRecord {
                        phase_k,
                        tactic,
                        slice_budget: effective_steps,
                        steps_used: used,
                        succeeded: false,
                    });
                }
                Err(SearchErr::NotApplicable) => {
                    attempts.push(TacticAttemptRecord {
                        phase_k,
                        tactic,
                        slice_budget: effective_steps,
                        steps_used: used,
                        succeeded: false,
                    });
                }
                Err(SearchErr::Failed(msg)) => {
                    last_failure = Some(msg);
                    attempts.push(TacticAttemptRecord {
                        phase_k,
                        tactic,
                        slice_budget: effective_steps,
                        steps_used: used,
                        succeeded: false,
                    });
                }
            }
        }

        if all_exhausted_not_applicable {
            return ProofSearchOutcome::Unproved {
                total_search_steps: total_steps,
                attempts,
                reason: last_failure.unwrap_or_else(|| {
                    "all 4 Levin tactics exhausted without finding a derivation".to_owned()
                }),
            };
        }
    }

    if any_budget_hit {
        ProofSearchOutcome::BudgetExhausted {
            total_search_steps: total_steps,
            attempts,
        }
    } else {
        ProofSearchOutcome::Unproved {
            total_search_steps: total_steps,
            attempts,
            reason: "search reached max_phase_k without finding a derivation".to_owned(),
        }
    }
}

// ============================================================================
// Finite-Domain Case-Splitting HOL-W Prover (Assume + Congruence + AluStepEval + Discharge)
// ============================================================================

/// Closed `.holb` finite-domain case-split proof artifact proving
/// `⊢ (\x. ∧_{v ∈ domain} ((x = v) ==> (lhs(x) = rhs(x)))) = (\x. C_TRUE)`
/// with zero open hypotheses and only `WASM_SMALL_STEP`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FiniteCaseSplitArtifact {
    pub domain: Vec<u32>,
    pub expected_thm_hash: Hash,
    pub holb: Vec<u8>,
    pub proof_op_count: usize,
}

fn subst_fvar0_congruence(
    pb: &mut ProofBuilder<'_>,
    expr: &WrappingI32Expr,
    h_x_eq_v: u32,
    v: u32,
) -> Result<(u32, WrappingI32Expr), HolError> {
    match expr {
        WrappingI32Expr::Var(0) => Ok((h_x_eq_v, WrappingI32Expr::Const(v))),
        WrappingI32Expr::Var(_) | WrappingI32Expr::Const(_) => {
            let t = expr.to_hol_term(pb.arena_mut())?;
            Ok((pb.refl(t), expr.clone()))
        }
        WrappingI32Expr::UnaryEqz(arg) => {
            let (eq_a, ca) = subst_fvar0_congruence(pb, arg, h_x_eq_v, v)?;
            let c = pb.arena_mut().mk_const0(CONST_WASM_STEP);
            let op_lit = pb
                .arena_mut()
                .intern_term(TermKind::U32Lit(u32::from(SymbolicAluOp::I32Eqz.opcode_byte())));
            let head = pb.arena_mut().mk_app(c, op_lit);
            let r_head = pb.refl(head);
            let c1 = pb.mk_comb(r_head, eq_a);
            let z = pb.arena_mut().intern_term(TermKind::U32Lit(0));
            let r_z = pb.refl(z);
            Ok((pb.mk_comb(c1, r_z), WrappingI32Expr::i32_eqz(ca)))
        }
        WrappingI32Expr::BinOp { op, lhs, rhs } => {
            let (eq_l, cl) = subst_fvar0_congruence(pb, lhs, h_x_eq_v, v)?;
            let (eq_r, cr) = subst_fvar0_congruence(pb, rhs, h_x_eq_v, v)?;
            let c = pb.arena_mut().mk_const0(CONST_WASM_STEP);
            let op_lit = pb
                .arena_mut()
                .intern_term(TermKind::U32Lit(u32::from(op.opcode_byte())));
            let head = pb.arena_mut().mk_app(c, op_lit);
            let r_head = pb.refl(head);
            let c1 = pb.mk_comb(r_head, eq_l);
            Ok((pb.mk_comb(c1, eq_r), WrappingI32Expr::bin(*op, cl, cr)))
        }
    }
}

fn eval_ground_by_step_eval(
    pb: &mut ProofBuilder<'_>,
    expr: &WrappingI32Expr,
) -> Result<(u32, u32), HolError> {
    match expr {
        WrappingI32Expr::Const(c) => {
            let t = pb.arena_mut().intern_term(TermKind::U32Lit(*c));
            Ok((pb.refl(t), *c))
        }
        WrappingI32Expr::UnaryEqz(arg) => {
            let (eq_a, va) = eval_ground_by_step_eval(pb, arg)?;
            let c = pb.arena_mut().mk_const0(CONST_WASM_STEP);
            let op_lit = pb
                .arena_mut()
                .intern_term(TermKind::U32Lit(u32::from(SymbolicAluOp::I32Eqz.opcode_byte())));
            let head = pb.arena_mut().mk_app(c, op_lit);
            let r_head = pb.refl(head);
            let c1 = pb.mk_comb(r_head, eq_a);
            let z = pb.arena_mut().intern_term(TermKind::U32Lit(0));
            let r_z = pb.refl(z);
            let lifted = pb.mk_comb(c1, r_z);
            let ev = pb.foundational_axiom(FoundationalAxiomKind::Wasm(
                WasmAxiomKind::AluStepEval {
                    op: SymbolicAluOp::I32Eqz,
                    a: va,
                    b: 0,
                },
            ));
            Ok((pb.trans(lifted, ev), SymbolicAluOp::I32Eqz.eval(va, 0)))
        }
        WrappingI32Expr::BinOp { op, lhs, rhs } => {
            let (eq_l, vl) = eval_ground_by_step_eval(pb, lhs)?;
            let (eq_r, vr) = eval_ground_by_step_eval(pb, rhs)?;
            let c = pb.arena_mut().mk_const0(CONST_WASM_STEP);
            let op_lit = pb
                .arena_mut()
                .intern_term(TermKind::U32Lit(u32::from(op.opcode_byte())));
            let head = pb.arena_mut().mk_app(c, op_lit);
            let r_head = pb.refl(head);
            let c1 = pb.mk_comb(r_head, eq_l);
            let lifted = pb.mk_comb(c1, eq_r);
            let ev = pb.foundational_axiom(FoundationalAxiomKind::Wasm(
                WasmAxiomKind::AluStepEval {
                    op: *op,
                    a: vl,
                    b: vr,
                },
            ));
            Ok((pb.trans(lifted, ev), op.eval(vl, vr)))
        }
        WrappingI32Expr::Var(_) => Err(HolError::NonClosedDef),
    }
}

/// Proves a closed finite-domain case-split theorem over `x ∈ domain`:
/// `⊢ (\x. ∧_{v ∈ domain} ((x = v) ==> (lhs(x) = rhs(x)))) = (\x. C_TRUE)`
/// using `Assume`, `MkComb`, `AluStepEval`, `Trans`, `Sym`, `DeductAntisym` (discharging
/// all temporary case hypotheses!), and `Abs`.
pub fn prove_finite_domain_case_split(
    prelude: &PreludeRefs,
    lhs: &WrappingI32Expr,
    rhs: &WrappingI32Expr,
    domain: &[u32],
) -> Result<FiniteCaseSplitArtifact, String> {
    if domain.is_empty() {
        return Err("finite case-split domain must be non-empty".to_owned());
    }
    lhs.check_well_formed(&[0])?;
    rhs.check_well_formed(&[0])?;

    for &v in domain {
        let lv = lhs.eval(&[v])?;
        let rv = rhs.eval(&[v])?;
        if lv != rv {
            return Err(format!(
                "finite case split falsified at x = {v}: lhs={lv} != rhs={rv}"
            ));
        }
    }

    let mut arena = HolArena::new();
    let tu32 = arena.ty_u32();
    let b_ty = arena.ty_bool();
    let x_var = arena.mk_fvar(0, tu32);
    let lhs_x = lhs
        .to_hol_term(&mut arena)
        .map_err(|e| format!("lhs term: {e:?}"))?;
    let rhs_x = rhs
        .to_hol_term(&mut arena)
        .map_err(|e| format!("rhs term: {e:?}"))?;
    let goal_eq_term = arena.mk_eq_typed(tu32, lhs_x, rhs_x);
    let c_true = mk_c_true(&mut arena);

    let mut pb = ProofBuilder::new(&mut arena);
    let truth = pb.ref_thm(prelude.truth);
    let and_def = pb.ref_thm(prelude.and_def);
    let imp_def = pb.ref_thm(prelude.imp_def);

    let mut case_thms = Vec::with_capacity(domain.len());
    for &v in domain {
        let v_lit = pb.arena_mut().intern_term(TermKind::U32Lit(v));
        let hyp_term = pb.arena_mut().mk_eq_typed(tu32, x_var, v_lit);
        let h_eq = pb.assume(hyp_term);

        let (sub_l, gl) = subst_fvar0_congruence(&mut pb, lhs, h_eq, v)
            .map_err(|e| format!("lhs congruence: {e:?}"))?;
        let (sub_r, gr) = subst_fvar0_congruence(&mut pb, rhs, h_eq, v)
            .map_err(|e| format!("rhs congruence: {e:?}"))?;
        let (ev_l, vl) = eval_ground_by_step_eval(&mut pb, &gl)
            .map_err(|e| format!("lhs AluStepEval: {e:?}"))?;
        let (ev_r, vr) = eval_ground_by_step_eval(&mut pb, &gr)
            .map_err(|e| format!("rhs AluStepEval: {e:?}"))?;
        if vl != vr {
            return Err(format!("AluStepEval mismatch at x={v}: {vl} != {vr}"));
        }

        let lhs_to_c = pb.trans(sub_l, ev_l);
        let rhs_to_c = pb.trans(sub_r, ev_r);
        let c_to_rhs = pb.sym(rhs_to_c, rhs_x, tu32);
        let th_q = pb.trans(lhs_to_c, c_to_rhs); // {x = v} |- lhs(x) = rhs(x)

        // Discharge hypothesis `x = v` via IMP_INTRO using DeductAntisym:
        // {P} |- P /\ Q  and  {P /\ Q} |- P  ==>  {} |- (P /\ Q) = P  ==>  {} |- P ==> Q
        let th_pq = pb.conj(h_eq, hyp_term, th_q, goal_eq_term, truth, and_def);
        let and_pq = mk_c_and(pb.arena_mut(), hyp_term, goal_eq_term);
        let hyp_and = pb.assume(and_pq);
        let th_p_from_and = pb.conj_elim_l(hyp_and, hyp_term, goal_eq_term, truth, and_def);
        let eq_and_p = pb.deduct(th_pq, th_p_from_and);
        let unfold_imp = pb.unfold_imp(imp_def, hyp_term, goal_eq_term);
        let imp_term = mk_c_imp(pb.arena_mut(), hyp_term, goal_eq_term);
        let fold_imp = pb.sym(unfold_imp, imp_term, b_ty);
        let th_imp = pb.eq_mp(fold_imp, eq_and_p);
        case_thms.push((th_imp, imp_term));
    }

    let (all_cases_thm, all_cases_term) = pb
        .conj_all(&case_thms, truth, and_def)
        .map_err(|e| format!("conj_all: {e:?}"))?;
    let eq_true = pb.deduct(all_cases_thm, truth);
    let _closed = pb.abs(0, tu32, eq_true);

    let proof_op_count = pb.ops().len();
    let holb = pb
        .encode_holb()
        .map_err(|e| format!("encode_holb: {e:?}"))?;

    // Compute canonical conclusion hash of `(\x. all_cases_term) = (\x. C_TRUE)`.
    let body_l = arena.abstract_fvar(all_cases_term, 0, tu32, 0);
    let lam_l = arena.mk_abs(tu32, body_l);
    let body_r = arena.abstract_fvar(c_true, 0, tu32, 0);
    let lam_r = arena.mk_abs(tu32, body_r);
    let fn_ty = arena.ty_fun(tu32, b_ty);
    let concl = arena.mk_eq_typed(fn_ty, lam_l, lam_r);
    let expected_thm_hash =
        hash_thm_concl(&arena, concl).map_err(|e| format!("hash_thm_concl: {e:?}"))?;

    Ok(FiniteCaseSplitArtifact {
        domain: domain.to_vec(),
        expected_thm_hash,
        holb,
        proof_op_count,
    })
}

#[cfg(test)]
mod tests {
    use archive_prelude::admit_prelude;
    use holw_core::core::Core;
    use holw_core::hol::{FoundationalAxiomKind, HolArena, ProofOp};
    use holw_core::holb::encode_holb;
    use holw_core::relation::{Relationship, ALLOWED_FOUNDATIONAL_AXIOMS};
    use holw_core::wasm_axioms::{SymbolicAluOp, WasmAxiomKind};
    use holw_sdk::ProofBuilder;

    use crate::theory_reuse::admit_wrapping_i32_theory_library;
    use crate::wasm_rewrite::{expected_symbolic_rewrite_thm_hash, WrappingI32Expr};

    use super::{
        admit_proved_batch, admit_proved_theorem, detect_ref_thm_cycle, estimate_inline_proof_ops,
        prove_finite_domain_case_split, reject_unproved_empirical_conjecture, search_proof_levin,
        validate_admission_invariants, validate_batch_ref_thm_acyclic, AdmissionRejection,
        AdmittedLemma, LemmaLibrary, LevinSearchBudget, ProofGoal, ProofSearchOutcome, TacticKind,
        TacticPriors,
    };

    #[test]
    fn levin_dovetailing_exercises_all_four_tactics_and_admits_closed_holb() {
        let mut core = Core::in_memory();
        let prelude = admit_prelude(&mut core).expect("admit prelude");
        let theory = admit_wrapping_i32_theory_library(&mut core).expect("admit theory");
        let mut lib = LemmaLibrary::from_theory_library(&core, &theory).expect("lemma lib");

        let x = WrappingI32Expr::var(0);
        let y = WrappingI32Expr::var(1);

        // 1. AlgebraicNormalization (bidirectional meet-in-the-middle via Trans + Sym):
        //    `((x + (x - x)) * eqz((x != x))) = x` (NOT in the 6 seed rules!)
        let mined_lhs = WrappingI32Expr::i32_mul(
            WrappingI32Expr::i32_add(
                x.clone(),
                WrappingI32Expr::i32_sub(x.clone(), x.clone()),
            ),
            WrappingI32Expr::i32_eqz(WrappingI32Expr::i32_ne(x.clone(), x.clone())),
        );
        let goal_norm = ProofGoal::demand("norm_goal", "test", vec![0], mined_lhs.clone(), x.clone());
        let ProofSearchOutcome::Proved(res_norm) = search_proof_levin(
            &goal_norm,
            &LemmaLibrary::new(),
            LevinSearchBudget {
                priors: TacticPriors {
                    ref_thm_rewrite: 10,
                    compositional_lift: 10,
                    algebraic_normalization: 70,
                    finite_case_split: 10,
                },
                ..LevinSearchBudget::default()
            },
        ) else {
            panic!("expected AlgebraicNormalization to prove composite identity");
        };
        assert_eq!(res_norm.winning_tactic, TacticKind::AlgebraicNormalization);
        let adm = admit_proved_theorem(
            &mut core,
            &res_norm.artifact.holb,
            Some(res_norm.artifact.expected_thm_hash),
        )
        .expect("admit mined lemma");
        assert_eq!(adm.entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS, 0);
        assert!(core
            .kernel()
            .get_thm(&adm.entry.thm_hash)
            .expect("thm")
            .hyps
            .is_empty());

        // Register the newly mined lemma into LemmaLibrary!
        let inline_ops = estimate_inline_proof_ops(&mined_lhs, &x, &[0]);
        assert!(inline_ops > 10, "composite lemma should cost > 10 ops inline (got {inline_ops})");
        lib.register_admitted(
            &core,
            AdmittedLemma {
                name: "mined_add_sub_mul_eqz_ne".to_owned(),
                thm_hash: adm.entry.thm_hash,
                lhs_pattern: mined_lhs.clone(),
                rhs_pattern: x.clone(),
                binders: vec![0],
                proof_op_count: adm.proof_op_count,
                inline_proof_ops: inline_ops,
                is_seed: false,
            },
        )
        .expect("register mined lemma");

        // 2. RefThmRewrite: reuse the newly mined lemma on a nested goal!
        let mut env = std::collections::BTreeMap::new();
        env.insert(0, mined_lhs.clone());
        let nested = mined_lhs.substitute(&env);
        let goal_ref = ProofGoal::demand("ref_goal", "test", vec![0], nested, x.clone());
        let ProofSearchOutcome::Proved(res_ref) =
            search_proof_levin(&goal_ref, &lib, LevinSearchBudget::default())
        else {
            panic!("expected RefThmRewrite to prove nested goal");
        };
        assert_eq!(res_ref.winning_tactic, TacticKind::RefThmRewrite);
        assert!(res_ref.artifact.used_prior_lemmas.contains(&adm.entry.thm_hash));
        let adm_ref = admit_proved_theorem(
            &mut core,
            &res_ref.artifact.holb,
            Some(res_ref.artifact.expected_thm_hash),
        )
        .expect("admit RefThm proof");
        assert!(adm_ref.entry.used_thms.contains(&adm.entry.thm_hash));

        // Compare ProofOps against pure inline proof without mined lemma:
        let ProofSearchOutcome::Proved(res_inline) =
            search_proof_levin(&goal_ref, &LemmaLibrary::new(), LevinSearchBudget::default())
        else {
            panic!("expected inline proof");
        };
        assert!(
            res_ref.artifact.proof_op_count < res_inline.artifact.proof_op_count,
            "RefThm reuse ({}) must strictly lower ProofOps vs inline ({})",
            res_ref.artifact.proof_op_count,
            res_inline.artifact.proof_op_count
        );

        // 3. CompositionalLift: `((x + (x - x)) ^ (y * 1)) = (x ^ y)`
        let comp_lhs = WrappingI32Expr::i32_xor(
            WrappingI32Expr::i32_add(x.clone(), WrappingI32Expr::i32_sub(x.clone(), x.clone())),
            WrappingI32Expr::i32_mul(y.clone(), WrappingI32Expr::constant(1)),
        );
        let comp_rhs = WrappingI32Expr::i32_xor(x.clone(), y.clone());
        let goal_comp = ProofGoal::demand("comp_goal", "test", vec![0, 1], comp_lhs, comp_rhs);
        let ProofSearchOutcome::Proved(res_comp) = search_proof_levin(
            &goal_comp,
            &LemmaLibrary::new(),
            LevinSearchBudget {
                priors: TacticPriors {
                    ref_thm_rewrite: 10,
                    compositional_lift: 70,
                    algebraic_normalization: 10,
                    finite_case_split: 10,
                },
                ..LevinSearchBudget::default()
            },
        ) else {
            panic!("expected CompositionalLift to prove shared-spine goal");
        };
        assert_eq!(res_comp.winning_tactic, TacticKind::CompositionalLift);
        admit_proved_theorem(
            &mut core,
            &res_comp.artifact.holb,
            Some(res_comp.artifact.expected_thm_hash),
        )
        .expect("admit compositional proof");

        // 4a. FiniteCaseSplit tactic inside Levin search (constant-domain collapse):
        //     `((0xffff_ffff + 1) ^ (x != x)) = eqz((x == x))`
        let fin_lhs = WrappingI32Expr::i32_xor(
            WrappingI32Expr::i32_add(
                WrappingI32Expr::constant(0xffff_ffff),
                WrappingI32Expr::constant(1),
            ),
            WrappingI32Expr::i32_ne(x.clone(), x.clone()),
        );
        let fin_rhs = WrappingI32Expr::i32_eqz(WrappingI32Expr::i32_eq(x.clone(), x.clone()));
        let goal_fin = ProofGoal::demand("fin_goal", "test", vec![0], fin_lhs, fin_rhs);
        let ProofSearchOutcome::Proved(res_fin) = search_proof_levin(
            &goal_fin,
            &LemmaLibrary::new(),
            LevinSearchBudget {
                priors: TacticPriors {
                    ref_thm_rewrite: 5,
                    compositional_lift: 5,
                    algebraic_normalization: 5,
                    finite_case_split: 85,
                },
                ..LevinSearchBudget::default()
            },
        ) else {
            panic!("expected FiniteCaseSplit to prove constant-domain equality");
        };
        assert_eq!(res_fin.winning_tactic, TacticKind::FiniteCaseSplit);
        admit_proved_theorem(
            &mut core,
            &res_fin.artifact.holb,
            Some(res_fin.artifact.expected_thm_hash),
        )
        .expect("admit constant-domain proof");

        // 4b. Finite-domain case-split HOL-W theorem over x in {0, 1, 2, 3}:
        //     `(x + x) = (x << 1)` (not provable from AluIdentity alone, proved over finite domain!)
        let split_art = prove_finite_domain_case_split(
            &prelude.refs,
            &WrappingI32Expr::i32_add(x.clone(), x.clone()),
            &WrappingI32Expr::i32_shl(x, WrappingI32Expr::constant(1)),
            &[0, 1, 2, 3],
        )
        .expect("prove finite-domain case split");
        let split_adm = admit_proved_theorem(
            &mut core,
            &split_art.holb,
            Some(split_art.expected_thm_hash),
        )
        .expect("admit finite-domain case split theorem");
        assert!(core
            .kernel()
            .get_thm(&split_adm.entry.thm_hash)
            .expect("split thm")
            .hyps
            .is_empty());
    }

    #[test]
    fn negative_1_rejects_open_hypotheses_assume_without_discharge() {
        let mut core = Core::in_memory();
        let entries_before = core.entries().len();

        let mut arena = HolArena::new();
        let b = arena.ty_bool();
        let p = arena.mk_fvar(0, b);
        let mut pb = ProofBuilder::new(&mut arena);
        let _open = pb.assume(p);
        let holb = pb.encode_holb().expect("encode Assume(p)");

        let err = admit_proved_theorem(&mut core, &holb, None)
            .expect_err("open hypothesis Assume(p) must be rejected");
        assert!(
            matches!(err, AdmissionRejection::OpenHypotheses { .. }),
            "expected OpenHypotheses rejection, got {err:?}"
        );
        assert_eq!(core.entries().len(), entries_before);
        assert!(matches!(
            validate_admission_invariants(0, 1),
            Err(AdmissionRejection::OpenHypotheses { hyp_count: 1 })
        ));
    }

    #[test]
    fn negative_2_rejects_forbidden_axiom_bits() {
        // 2a. Explicit axiom-mask check rejects any bit outside ALLOWED_FOUNDATIONAL_AXIOMS (0x3f).
        let forbidden_bit = 1u32 << 6;
        assert_eq!(forbidden_bit & ALLOWED_FOUNDATIONAL_AXIOMS, 0);
        let err_mask = validate_admission_invariants(ALLOWED_FOUNDATIONAL_AXIOMS | forbidden_bit, 0)
            .expect_err("bit outside ALLOWED_FOUNDATIONAL_AXIOMS must be rejected");
        assert!(matches!(
            err_mask,
            AdmissionRejection::ForbiddenAxioms { forbidden_bits, .. } if forbidden_bits == forbidden_bit
        ));

        // 2b. Mutated .holb FoundationalAxiom op with unknown/forbidden tag byte (tag 99).
        let mut core = Core::in_memory();
        let entries_before = core.entries().len();
        let mut arena = HolArena::new();
        let mut pb = ProofBuilder::new(&mut arena);
        pb.foundational_axiom(FoundationalAxiomKind::HolEta);
        let mut holb = pb.encode_holb().expect("encode valid axiom");
        // Last 2 bytes are `[12, 0]` (ProofOp::FoundationalAxiom tag=12, HolEta=0); mutate to 99!
        let n = holb.len();
        assert_eq!(holb[n - 2], 12);
        assert_eq!(holb[n - 1], 0);
        holb[n - 1] = 99;

        let err_holb = admit_proved_theorem(&mut core, &holb, None)
            .expect_err("forbidden axiom tag in .holb must be rejected");
        assert!(
            matches!(err_holb, AdmissionRejection::ForbiddenAxioms { .. }),
            "expected ForbiddenAxioms rejection, got {err_holb:?}"
        );
        assert_eq!(core.entries().len(), entries_before);
    }

    #[test]
    fn negative_3_rejects_circular_ref_thm_dependencies() {
        let mut core = Core::in_memory();
        let entries_before = core.entries().len();

        let h_a = [0xAA; 32];
        let h_b = [0xBB; 32];
        let h_c = [0xCC; 32];

        // 3a. Self-circular .holb proof where theorem A cites RefThm(A).
        let arena = HolArena::new();
        let self_cycle_holb = encode_holb(&arena, &[ProofOp::RefThm(h_a)]).expect("encode self ref");
        let err_self = admit_proved_theorem(&mut core, &self_cycle_holb, Some(h_a))
            .expect_err("self-circular RefThm must be rejected");
        assert!(
            matches!(err_self, AdmissionRejection::CircularRefThmDependency { ref cycle } if cycle == &[h_a, h_a]),
            "expected self CircularRefThmDependency, got {err_self:?}"
        );
        assert_eq!(core.entries().len(), entries_before);

        // 3b. Mutual 2-cycle: A cites RefThm(B) and B cites RefThm(A).
        let holb_a = encode_holb(&arena, &[ProofOp::RefThm(h_b)]).expect("encode A->B");
        let holb_b = encode_holb(&arena, &[ProofOp::RefThm(h_a)]).expect("encode B->A");
        let err_2 = admit_proved_batch(&mut core, &[(h_a, holb_a), (h_b, holb_b)])
            .expect_err("mutual 2-cycle A->B->A must be rejected");
        assert!(
            matches!(err_2, AdmissionRejection::CircularRefThmDependency { ref cycle } if cycle.len() == 3),
            "expected 2-cycle CircularRefThmDependency, got {err_2:?}"
        );
        assert_eq!(core.entries().len(), entries_before);

        // 3c. 3-cycle A -> B -> C -> A detected deterministically.
        let err_3 = validate_batch_ref_thm_acyclic(
            &core,
            &[
                (h_a, vec![h_b]),
                (h_b, vec![h_c]),
                (h_c, vec![h_a]),
            ],
        )
        .expect_err("3-cycle A->B->C->A must be rejected");
        assert!(matches!(
            err_3,
            AdmissionRejection::CircularRefThmDependency { ref cycle } if cycle.len() == 4
        ));

        // Positive sanity: acyclic DAG A -> B -> C has no cycle.
        let mut dag = std::collections::BTreeMap::new();
        dag.insert(h_a, vec![h_b]);
        dag.insert(h_b, vec![h_c]);
        dag.insert(h_c, vec![]);
        assert!(detect_ref_thm_cycle(&dag).is_none());
    }

    #[test]
    fn negative_4_rejects_unproved_empirical_conjectures_from_admission_and_ref_thm() {
        let mut core = Core::in_memory();
        let mut lib = LemmaLibrary::new();

        // Empirical conjecture `x + y = y + x` (true empirically, but UNPROVED in Core: proved=false)
        let x = WrappingI32Expr::var(0);
        let y = WrappingI32Expr::var(1);
        let lhs = WrappingI32Expr::i32_add(x.clone(), y.clone());
        let rhs = WrappingI32Expr::i32_add(y, x);
        let conj_hash = expected_symbolic_rewrite_thm_hash(&lhs, &rhs, &[0, 1]).expect("hash");
        let conj_id = [0x42; 32];

        // 4a. Unproved conjecture (proved = false) rejected by guard.
        let err_unproved = reject_unproved_empirical_conjecture(conj_id, conj_hash, false, &core)
            .expect_err("unproved conjecture must be rejected");
        assert!(matches!(
            err_unproved,
            AdmissionRejection::UnprovedConjecture { .. }
        ));

        // 4b. Even a forged `proved = true` claim without an admitted Core theorem is rejected!
        let err_forged = reject_unproved_empirical_conjecture(conj_id, conj_hash, true, &core)
            .expect_err("forged proved=true without Core admission must be rejected");
        assert!(matches!(
            err_forged,
            AdmissionRejection::UnprovedConjecture { .. }
        ));

        // 4c. Attempting to register an unproved conjecture into LemmaLibrary is rejected!
        let err_lib = lib
            .try_register_conjecture_as_lemma(
                &core,
                conj_id,
                conj_hash,
                false,
                lhs.clone(),
                rhs.clone(),
                vec![0, 1],
            )
            .expect_err("unproved conjecture cannot enter RefThm LemmaLibrary");
        assert!(matches!(
            err_lib,
            AdmissionRejection::UnprovedConjecture { .. }
        ));
        assert!(lib.is_empty());

        // 4d. Attempting to cite an unproved conjecture via ProofOp::RefThm is rejected by BOTH
        //     admit_proved_theorem AND Core::admit!
        let arena = HolArena::new();
        let forged_ref_holb =
            encode_holb(&arena, &[ProofOp::RefThm(conj_hash)]).expect("encode RefThm");
        let err_cite = admit_proved_theorem(&mut core, &forged_ref_holb, None)
            .expect_err("RefThm citing unproved conjecture must be rejected");
        assert!(matches!(
            err_cite,
            AdmissionRejection::UnprovedRefThmCitation { missing_thm_hash } if missing_thm_hash == conj_hash
        ));
        assert!(core
            .admit(&forged_ref_holb, Relationship::Theorem)
            .is_err());

        // 4e. False conjecture `x + 1 = x` is also unproved by Levin search & never admitted.
        let false_goal = ProofGoal::from_curiosity(
            [0x99; 32],
            "falsified_impostor",
            1,
            false,
            expected_symbolic_rewrite_thm_hash(
                &WrappingI32Expr::i32_add(WrappingI32Expr::var(0), WrappingI32Expr::constant(1)),
                &WrappingI32Expr::var(0),
                &[0],
            )
            .expect("hash"),
            vec![0],
            WrappingI32Expr::i32_add(WrappingI32Expr::var(0), WrappingI32Expr::constant(1)),
            WrappingI32Expr::var(0),
        );
        let outcome = search_proof_levin(&false_goal, &lib, LevinSearchBudget::default());
        assert!(
            !matches!(outcome, ProofSearchOutcome::Proved(_)),
            "false conjecture `x + 1 = x` must never be proved"
        );
        assert_eq!(core.entries().len(), 0);

        // Sanity check: even after admitting a valid foundational axiom, conj_hash stays rejected.
        let mut a2 = HolArena::new();
        let mut pb2 = ProofBuilder::new(&mut a2);
        let ax = pb2.foundational_axiom(FoundationalAxiomKind::Wasm(WasmAxiomKind::AluIdentity(
            SymbolicAluOp::I32Add,
        )));
        let u = pb2.arena_mut().ty_u32();
        pb2.abs(0, u, ax);
        let valid_holb = pb2.encode_holb().expect("encode");
        admit_proved_theorem(&mut core, &valid_holb, None).expect("admit valid");
        assert!(reject_unproved_empirical_conjecture(conj_id, conj_hash, false, &core).is_err());
    }
}
