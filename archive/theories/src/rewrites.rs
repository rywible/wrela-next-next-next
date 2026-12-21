//! Archive-proposed rewrite theory packages, witnessed types, separating-set
//! soundness gates, and negative probe controls (PR-19).
//!
//! Every reusable rewrite rule is packaged as ordered `ProofOp::DefConst` and
//! witnessed `ProofOp::DefType` definitions plus ordinary closed `.holb`
//! theorems using only `ALLOWED_FOUNDATIONAL_AXIOMS` and the existing 15
//! `ProofOp` variants. Zero new inference rules, zero new axiom bits, and zero
//! dependency on any optimizer crate.
//!
//! # PR-10 Universal `Prog2` Theorems (Explicitly Lean-Only)
//!
//! The following PR-10 universal `Prog2` checker theorems were proved in Lean 4
//! (`metatheory/Metatheory/EqCheckerSpec.lean`) and are **explicitly marked as
//! Lean-only** until ported to replayable `.holb` theorems. They carry **zero**
//! `RefThm` authority in `holw-core`:
//! - `Metatheory.EqCheckerSpec.swar3_fast_0_7_9_correct_all` (`EqCheckerCorrectAll`, 1,048,576 cases)
//! - `Metatheory.EqCheckerSpec.algebraic_swar3_correct_all` (`EqCheckerCorrectAll`, 1,048,576 cases)

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use holw_core::core::{Core, CoreError};
use holw_core::hol::{
    ConstSig, FoundationalAxiomKind, HolArena, HolError, TermId, TermKind, TypeId, CONST_WASM_STEP,
};
use holw_core::holb::{decode_holb, hash_thm_concl};
use holw_core::relation::{Relationship, ALLOWED_FOUNDATIONAL_AXIOMS};
use holw_core::sha256::Hash;
use holw_sdk::detwasm::{eval_module_bytes, parse_det_wasm, VmOutcome};
use holw_core::wasm_axioms::{SymbolicAluOp, WasmAxiomKind};
use holw_sdk::{mk_c_imp, ProofBuilder};

use crate::logic::{
    admit_logic, admit_or_reuse_def_const, admit_type_with_bijection, mk_app2, mk_c_exists,
    mk_c_forall, mk_lam, register_logic_sigs, LogicHashes, Step, TheoryArena, TheoryProof,
    TypeBijectionHashes,
};

// ============================================================================
// Dedicated Constant & Type ID Block (`0x3004_0000..0x3004_00FF`)
// ============================================================================

/// Predicate `\f : U32 -> U32. f = f` witnessing `TY_U32_ENDOMAP`.
pub const C_U32_FN_PRED: u32 = 0x3004_0001;
/// Witnessed `DefType` for unary wrapping-`i32` endomaps (`U32 -> U32`).
pub const TY_U32_ENDOMAP: u32 = 0x3004_0002;
pub const C_ABS_U32_ENDOMAP: u32 = 0x3004_0003;
pub const C_REP_U32_ENDOMAP: u32 = 0x3004_0004;

// Ordered primitive `WASM_STEP` algebraic combinators (`DefConst` layer 1).
pub const C_W32_ADD: u32 = 0x3004_0010;
pub const C_W32_SUB: u32 = 0x3004_0011;
pub const C_W32_MUL: u32 = 0x3004_0012;
pub const C_W32_AND: u32 = 0x3004_0013;
pub const C_W32_OR: u32 = 0x3004_0014;
pub const C_W32_XOR: u32 = 0x3004_0015;
pub const C_W32_SHL: u32 = 0x3004_0016;
pub const C_W32_SHR_U: u32 = 0x3004_0017;
pub const C_W32_EQ: u32 = 0x3004_0018;
pub const C_W32_NE: u32 = 0x3004_0019;
pub const C_W32_LT_U: u32 = 0x3004_001A;
pub const C_W32_LE_S: u32 = 0x3004_001B;
pub const C_W32_GE_U: u32 = 0x3004_001C;
pub const C_W32_EQZ: u32 = 0x3004_001D;

// Composite `DefConst` wrappers (`DefConst` layer 2, ordered after layer 1).
pub const C_W32_WRAP_STEP: u32 = 0x3004_0020;
pub const C_W32_ZERO_NOISE: u32 = 0x3004_0021;
pub const C_W32_ONE_UNIT: u32 = 0x3004_0022;

// Separating-set soundness & fragment predicates (`DefConst` layer 3).
pub const C_FN_EQ_ALL: u32 = 0x3004_0030;
pub const C_IS_SEPARATING_PRED: u32 = 0x3004_0031;
pub const C_FRAG_CONST_U32: u32 = 0x3004_0032;
pub const C_AGREES_AT_0: u32 = 0x3004_0033;

// ============================================================================
// PR-10 Lean-Only Inventory Metadata
// ============================================================================

/// Tracks whether a mathematical theorem is proved and replayable in HOL-W `.holb`
/// or remains Lean-only without `.holb` `RefThm` authority.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TheoremPortStatus {
    /// Proved and replayable in HOL-W `.holb` inside `archive/theories`.
    HolbAdmitted,
    /// Proved in Lean 4 only; NOT yet ported to `.holb` and grants ZERO HOL-W `RefThm` authority.
    LeanOnlyNotPortedToHolb,
}

/// Explicit metadata entry for theorems whose status must remain visible across the archive.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ExternalTheoremStatus {
    pub lean_module: &'static str,
    pub lean_name: &'static str,
    pub contract: &'static str,
    pub domain_size: u64,
    pub status: TheoremPortStatus,
    pub note: &'static str,
}

/// PR-10's universal `Prog2` checker theorems remain explicitly marked as Lean-only
/// until ported to `.holb`.
pub const PR10_LEAN_ONLY_THEOREMS: &[ExternalTheoremStatus] = &[
    ExternalTheoremStatus {
        lean_module: "Metatheory.EqCheckerSpec",
        lean_name: "swar3_fast_0_7_9_correct_all",
        contract: "EqCheckerCorrectAll (universal Prog2 1,048,576 cases)",
        domain_size: 1_048_576,
        status: TheoremPortStatus::LeanOnlyNotPortedToHolb,
        note: "PR-10 universal Prog2 theorem remains Lean-only until ported to .holb; grants zero HOL-W RefThm authority.",
    },
    ExternalTheoremStatus {
        lean_module: "Metatheory.EqCheckerSpec",
        lean_name: "algebraic_swar3_correct_all",
        contract: "EqCheckerCorrectAll (universal Prog2 1,048,576 cases)",
        domain_size: 1_048_576,
        status: TheoremPortStatus::LeanOnlyNotPortedToHolb,
        note: "PR-10 universal Prog2 theorem remains Lean-only until ported to .holb; grants zero HOL-W RefThm authority.",
    },
];

/// Returns `Err(TheoryRejection::LeanOnlyAuthorityRejected)` if a caller attempts to cite
/// a Lean-only theorem as HOL-W `.holb` authority.
pub fn reject_if_lean_only_theorem(name: &str) -> Result<(), TheoryRejection> {
    for entry in PR10_LEAN_ONLY_THEOREMS {
        if entry.status == TheoremPortStatus::LeanOnlyNotPortedToHolb
            && (name == entry.lean_name
                || name == format!("{}.{}", entry.lean_module, entry.lean_name))
        {
            return Err(TheoryRejection::LeanOnlyAuthorityRejected {
                lean_theorem: format!("{}.{}", entry.lean_module, entry.lean_name),
            });
        }
    }
    Ok(())
}

// ============================================================================
// Pure Theory AST for Reusable Wrapping-i32 Rules (Optimizer-Independent)
// ============================================================================

/// Pure symbolic `WASM_STEP` expression AST inside `archive/theories` with zero
/// dependency on any optimizer or prover crate.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum TheoryAluExpr {
    Var(u32),
    Const(u32),
    BinOp {
        op: SymbolicAluOp,
        lhs: Box<TheoryAluExpr>,
        rhs: Box<TheoryAluExpr>,
    },
    UnaryEqz(Box<TheoryAluExpr>),
}

impl TheoryAluExpr {
    pub fn var(idx: u32) -> Self {
        Self::Var(idx)
    }

    pub fn constant(v: u32) -> Self {
        Self::Const(v)
    }

    pub fn bin(op: SymbolicAluOp, lhs: Self, rhs: Self) -> Self {
        Self::BinOp {
            op,
            lhs: Box::new(lhs),
            rhs: Box::new(rhs),
        }
    }

    pub fn unary_eqz(arg: Self) -> Self {
        Self::UnaryEqz(Box::new(arg))
    }

    pub fn eval(&self, env: &[u32]) -> Result<u32, String> {
        match self {
            Self::Var(i) => env
                .get(*i as usize)
                .copied()
                .ok_or_else(|| format!("missing argument for x{i}")),
            Self::Const(v) => Ok(*v),
            Self::BinOp { op, lhs, rhs } => {
                if *op == SymbolicAluOp::I32Eqz {
                    return Err("I32Eqz must use UnaryEqz".to_owned());
                }
                Ok(op.eval(lhs.eval(env)?, rhs.eval(env)?))
            }
            Self::UnaryEqz(a) => Ok(SymbolicAluOp::I32Eqz.eval(a.eval(env)?, 0)),
        }
    }

    pub fn to_hol_term(&self, arena: &mut HolArena) -> Result<TermId, HolError> {
        match self {
            Self::Var(idx) => {
                let tu32 = arena.ty_u32();
                Ok(arena.mk_fvar(*idx, tu32))
            }
            Self::Const(v) => Ok(arena.intern_term(TermKind::U32Lit(*v))),
            Self::BinOp { op, lhs, rhs } => {
                if *op == SymbolicAluOp::I32Eqz {
                    return Err(HolError::TypeMismatch);
                }
                let tl = lhs.to_hol_term(arena)?;
                let tr = rhs.to_hol_term(arena)?;
                Ok(mk_wasm_step(arena, op.opcode_byte(), tl, tr))
            }
            Self::UnaryEqz(a) => {
                let ta = a.to_hol_term(arena)?;
                let z = arena.intern_term(TermKind::U32Lit(0));
                Ok(mk_wasm_step(
                    arena,
                    SymbolicAluOp::I32Eqz.opcode_byte(),
                    ta,
                    z,
                ))
            }
        }
    }

    pub fn to_closed_lambda(&self, arena: &mut HolArena, binders: &[u32]) -> Result<TermId, HolError> {
        let mut cur = self.to_hol_term(arena)?;
        let tu32 = arena.ty_u32();
        for &vid in binders.iter().rev() {
            let body = arena.abstract_fvar(cur, vid, tu32, 0);
            cur = arena.mk_abs(tu32, body);
        }
        Ok(cur)
    }
}

/// Reusable rewrite rule entry exported by the admitted theory package.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RewriteRuleEntry {
    pub name: &'static str,
    pub thm_hash: Hash,
    pub binders: Vec<u32>,
    pub lhs: TheoryAluExpr,
    pub rhs: TheoryAluExpr,
    pub status: TheoremPortStatus,
}

// ============================================================================
// Theory Proposal Validation, Cycle Detection, Side Conditions & Probe Gates
// ============================================================================

/// Explicit resource budget for candidate rule proposals and finite separating-set probes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ProposalBudget {
    pub max_candidates: usize,
    pub max_probe_evals: usize,
    pub max_proof_ops: usize,
}

impl Default for ProposalBudget {
    fn default() -> Self {
        Self {
            max_candidates: 128,
            max_probe_evals: 4_096,
            max_proof_ops: 32_768,
        }
    }
}

/// Side condition attached to a proposed theory theorem or rewrite rule.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SideCondition {
    pub description: String,
    /// Optional closed `.holb` proof discharging the side condition. `None` is rejected.
    pub proof_holb: Option<Vec<u8>>,
    /// Alternatively, an already-admitted closed theorem hash present in `Core`.
    pub admitted_thm_hash: Option<Hash>,
}

/// Unproved Wasm checker verdict record. Passing this without a checked soundness
/// theorem and membership proofs is always rejected.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UnprovedCheckerClaim {
    pub checker_id: String,
    pub wasm_bytes: Vec<u8>,
    pub input_bytes: Vec<u8>,
    pub fuel: u64,
}

/// Kind of item in an ordered theory package proposal.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TheoryProposalKind {
    DefConst {
        const_id: u32,
        ty_arity: u16,
    },
    DefType {
        ty_id: u32,
        ty_arity: u16,
        abs_id: u32,
        rep_id: u32,
        /// Must reference an earlier witness theorem item `⊢ P w`.
        witness_item: Option<String>,
    },
    RewriteTheorem,
    SeparationTheorem {
        domain_id: String,
    },
}

/// Single proposed definition or theorem item inside a `TheoryPackageProposal`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TheoryProposalItem {
    pub id: String,
    pub kind: TheoryProposalKind,
    pub depends_on: Vec<String>,
    pub side_conditions: Vec<SideCondition>,
    /// Closed `.holb` proof for this item (or `None` if unproved).
    pub proof_holb: Option<Vec<u8>>,
    /// If present, represents an unproved Wasm checker verdict attempting to justify this item.
    pub unproved_checker: Option<UnprovedCheckerClaim>,
}

/// Strict rejection reasons enforced on archive theory proposals and separating-set probes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TheoryRejection {
    CircularDefinition {
        cycle: Vec<String>,
    },
    DuplicateItemId {
        id: String,
    },
    MissingDependency {
        item: String,
        missing: String,
    },
    OpenHypotheses {
        item: String,
    },
    UnprovedSideCondition {
        item: String,
        condition: String,
    },
    UnwitnessedDefType {
        item: String,
    },
    MissingProof {
        item: String,
    },
    UnprovedCheckerVerdict {
        checker_id: String,
        observed_outcome: String,
        reason: String,
    },
    LeanOnlyAuthorityRejected {
        lean_theorem: String,
    },
    MissingSeparationTheorem {
        declared_domain: String,
    },
    SeparationDomainMismatch {
        declared_domain: String,
        expected_hash: Hash,
        actual_hash: Hash,
    },
    MissingLhsMembershipProof {
        fragment: String,
    },
    MissingRhsMembershipProof {
        fragment: String,
    },
    MembershipHashMismatch {
        side: &'static str,
        expected_hash: Hash,
        actual_hash: Hash,
    },
    MissingProbeAgreementProof,
    ProbeAgreementHashMismatch {
        expected_hash: Hash,
        actual_hash: Hash,
    },
    UndersizedProbeSet {
        domain: String,
        provided: usize,
        required: usize,
    },
    ProbeCounterexample {
        input: u32,
        lhs_val: u32,
        rhs_val: u32,
    },
    BudgetExceeded {
        stage: &'static str,
        limit: usize,
    },
    ForbiddenAxioms {
        item: String,
        forbidden_bits: u32,
    },
    CoreError(String),
}

impl fmt::Display for TheoryRejection {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::CircularDefinition { cycle } => {
                write!(f, "circular theory definition rejected: {}", cycle.join(" -> "))
            }
            Self::DuplicateItemId { id } => write!(f, "duplicate theory item id `{id}`"),
            Self::MissingDependency { item, missing } => {
                write!(f, "theory item `{item}` depends on missing item `{missing}`")
            }
            Self::OpenHypotheses { item } => {
                write!(f, "theory item `{item}` rejected: proof has open hypotheses")
            }
            Self::UnprovedSideCondition { item, condition } => {
                write!(
                    f,
                    "theory item `{item}` rejected: unproved side condition `{condition}`"
                )
            }
            Self::UnwitnessedDefType { item } => {
                write!(f, "DefType `{item}` rejected: missing nonemptiness witness")
            }
            Self::MissingProof { item } => {
                write!(f, "theory item `{item}` rejected: missing .holb proof")
            }
            Self::UnprovedCheckerVerdict {
                checker_id,
                observed_outcome,
                reason,
            } => write!(
                f,
                "unproved checker `{checker_id}` (observed {observed_outcome}) grants zero logical authority: {reason}"
            ),
            Self::LeanOnlyAuthorityRejected { lean_theorem } => write!(
                f,
                "Lean-only theorem `{lean_theorem}` is not ported to .holb and cannot be cited as HOL-W authority"
            ),
            Self::MissingSeparationTheorem { declared_domain } => write!(
                f,
                "missing checked separation theorem for declared domain `{declared_domain}`"
            ),
            Self::SeparationDomainMismatch { declared_domain, .. } => write!(
                f,
                "separation theorem conclusion hash does not match declared domain `{declared_domain}`"
            ),
            Self::MissingLhsMembershipProof { fragment } => {
                write!(f, "missing checked lhs membership proof for fragment `{fragment}`")
            }
            Self::MissingRhsMembershipProof { fragment } => {
                write!(f, "missing checked rhs membership proof for fragment `{fragment}`")
            }
            Self::MembershipHashMismatch { side, .. } => {
                write!(f, "checked {side} membership theorem hash mismatch")
            }
            Self::MissingProbeAgreementProof => {
                write!(f, "missing checked finite probe-agreement proof")
            }
            Self::ProbeAgreementHashMismatch { .. } => {
                write!(f, "checked probe-agreement theorem hash mismatch")
            }
            Self::UndersizedProbeSet {
                domain,
                provided,
                required,
            } => write!(
                f,
                "undersized probe set for `{domain}`: provided {provided} probes, required {required}"
            ),
            Self::ProbeCounterexample {
                input,
                lhs_val,
                rhs_val,
            } => write!(
                f,
                "probe counterexample at x={input}: lhs={lhs_val:#x} != rhs={rhs_val:#x}"
            ),
            Self::BudgetExceeded { stage, limit } => {
                write!(f, "proposal budget exceeded at `{stage}` (limit={limit})")
            }
            Self::ForbiddenAxioms {
                item,
                forbidden_bits,
            } => write!(
                f,
                "theory item `{item}` uses forbidden axiom bits 0x{forbidden_bits:x}"
            ),
            Self::CoreError(msg) => write!(f, "core error: {msg}"),
        }
    }
}

impl std::error::Error for TheoryRejection {}

/// Validates acyclic dependency structure and returns a deterministic topological
/// admission order (`deps` always appear before dependents).
///
/// Strictly rejects self-loops, 2-cycles, and multi-hop cycles with
/// `TheoryRejection::CircularDefinition`.
pub fn validate_and_order_theory_package(
    items: &[TheoryProposalItem],
) -> Result<Vec<usize>, TheoryRejection> {
    let mut id_to_idx: BTreeMap<&str, usize> = BTreeMap::new();
    for (i, item) in items.iter().enumerate() {
        if id_to_idx.insert(item.id.as_str(), i).is_some() {
            return Err(TheoryRejection::DuplicateItemId {
                id: item.id.clone(),
            });
        }
    }
    for item in items {
        for dep in &item.depends_on {
            if !id_to_idx.contains_key(dep.as_str()) {
                return Err(TheoryRejection::MissingDependency {
                    item: item.id.clone(),
                    missing: dep.clone(),
                });
            }
        }
        if let TheoryProposalKind::DefType {
            witness_item: Some(w),
            ..
        } = &item.kind
        {
            if !id_to_idx.contains_key(w.as_str()) {
                return Err(TheoryRejection::MissingDependency {
                    item: item.id.clone(),
                    missing: w.clone(),
                });
            }
        }
    }

    // 0 = unvisited, 1 = on active DFS stack, 2 = completed
    let mut state = vec![0u8; items.len()];
    let mut stack: Vec<usize> = Vec::new();
    let mut order: Vec<usize> = Vec::with_capacity(items.len());

    fn dfs(
        idx: usize,
        items: &[TheoryProposalItem],
        id_to_idx: &BTreeMap<&str, usize>,
        state: &mut [u8],
        stack: &mut Vec<usize>,
        order: &mut Vec<usize>,
    ) -> Result<(), TheoryRejection> {
        state[idx] = 1;
        stack.push(idx);

        let mut deps: Vec<usize> = items[idx]
            .depends_on
            .iter()
            .map(|d| id_to_idx[d.as_str()])
            .collect();
        if let TheoryProposalKind::DefType {
            witness_item: Some(w),
            ..
        } = &items[idx].kind
        {
            let wi = id_to_idx[w.as_str()];
            if !deps.contains(&wi) {
                deps.push(wi);
            }
        }

        for dep_idx in deps {
            match state[dep_idx] {
                0 => dfs(dep_idx, items, id_to_idx, state, stack, order)?,
                1 => {
                    let pos = stack.iter().position(|&x| x == dep_idx).unwrap_or(0);
                    let mut cycle: Vec<String> =
                        stack[pos..].iter().map(|&i| items[i].id.clone()).collect();
                    cycle.push(items[dep_idx].id.clone());
                    return Err(TheoryRejection::CircularDefinition { cycle });
                }
                _ => {}
            }
        }

        stack.pop();
        state[idx] = 2;
        order.push(idx);
        Ok(())
    }

    for i in 0..items.len() {
        if state[i] == 0 {
            dfs(i, items, &id_to_idx, &mut state, &mut stack, &mut order)?;
        }
    }
    Ok(order)
}

/// Evaluates an unproved Wasm checker module in `DetVm` and unconditionally rejects
/// treating its verdict as logical proof authority.
pub fn reject_unproved_wasm_checker_verdict(
    claim: &UnprovedCheckerClaim,
) -> Result<VmOutcome, TheoryRejection> {
    let module = parse_det_wasm(&claim.wasm_bytes)
        .map_err(|e| TheoryRejection::CoreError(format!("invalid checker wasm: {e:?}")))?;
    let run = eval_module_bytes(&module, &claim.input_bytes, claim.fuel);
    Err(TheoryRejection::UnprovedCheckerVerdict {
        checker_id: claim.checker_id.clone(),
        observed_outcome: format!("{:?}", run.outcome),
        reason: "an unproved Wasm checker returning 1 grants zero logical authority without a checked separation/soundness theorem and checked membership proofs".to_owned(),
    })
}

/// Validates and admits a proposed theory package into `Core` under an explicit budget.
///
/// Rejects before admitting:
/// - circular definitions,
/// - unproved Wasm checker verdicts,
/// - unwitnessed `DefType` declarations,
/// - unproved or open-hypothesis side conditions,
/// - open hypotheses in item `.holb` proofs,
/// - forbidden non-foundational axiom bits,
/// - proofs exceeding `budget.max_proof_ops`.
pub fn admit_theory_package_proposal(
    core: &mut Core,
    items: &[TheoryProposalItem],
    budget: ProposalBudget,
) -> Result<Vec<Hash>, TheoryRejection> {
    if items.len() > budget.max_candidates {
        return Err(TheoryRejection::BudgetExceeded {
            stage: "candidate_count",
            limit: budget.max_candidates,
        });
    }

    let order = validate_and_order_theory_package(items)?;

    // Pre-validate every item before mutating Core so invalid proposals leave the ledger untouched.
    for &idx in &order {
        let item = &items[idx];
        if let Some(claim) = &item.unproved_checker {
            let _ = reject_unproved_wasm_checker_verdict(claim)?;
        }
        if let TheoryProposalKind::DefType { witness_item, .. } = &item.kind {
            if witness_item.is_none() {
                return Err(TheoryRejection::UnwitnessedDefType {
                    item: item.id.clone(),
                });
            }
        }
        for sc in &item.side_conditions {
            match (&sc.proof_holb, sc.admitted_thm_hash) {
                (None, None) => {
                    return Err(TheoryRejection::UnprovedSideCondition {
                        item: item.id.clone(),
                        condition: sc.description.clone(),
                    });
                }
                (None, Some(h)) => {
                    let Some(thm) = core.kernel().get_thm(&h) else {
                        return Err(TheoryRejection::UnprovedSideCondition {
                            item: item.id.clone(),
                            condition: format!(
                                "{} (referenced theorem not admitted in Core)",
                                sc.description
                            ),
                        });
                    };
                    if !thm.hyps.is_empty() {
                        return Err(TheoryRejection::OpenHypotheses {
                            item: format!("{}::side_condition({})", item.id, sc.description),
                        });
                    }
                    let bad = thm.used_axioms.0 & !ALLOWED_FOUNDATIONAL_AXIOMS;
                    if bad != 0 {
                        return Err(TheoryRejection::ForbiddenAxioms {
                            item: item.id.clone(),
                            forbidden_bits: bad,
                        });
                    }
                }
                (Some(bytes), _) => {
                    let mut tmp_arena = HolArena::new();
                    let ops = decode_holb(&mut tmp_arena, bytes).map_err(|_| {
                        TheoryRejection::UnprovedSideCondition {
                            item: item.id.clone(),
                            condition: format!("{} (malformed .holb)", sc.description),
                        }
                    })?;
                    if ops.len() > budget.max_proof_ops {
                        return Err(TheoryRejection::BudgetExceeded {
                            stage: "side_condition_proof_ops",
                            limit: budget.max_proof_ops,
                        });
                    }
                }
            }
        }
        let Some(proof_bytes) = &item.proof_holb else {
            return Err(TheoryRejection::MissingProof {
                item: item.id.clone(),
            });
        };
        let mut tmp_arena = HolArena::new();
        let ops = decode_holb(&mut tmp_arena, proof_bytes)
            .map_err(|e| TheoryRejection::CoreError(format!("decode_holb({}): {e:?}", item.id)))?;
        if ops.len() > budget.max_proof_ops {
            return Err(TheoryRejection::BudgetExceeded {
                stage: "item_proof_ops",
                limit: budget.max_proof_ops,
            });
        }
    }

    let mut admitted = Vec::with_capacity(order.len());
    for &idx in &order {
        let item = &items[idx];
        for sc in &item.side_conditions {
            if let Some(bytes) = &sc.proof_holb {
                admit_closed_proof_checked(
                    core,
                    &format!("{}::side_condition({})", item.id, sc.description),
                    bytes,
                )?;
            }
        }
        let bytes = item
            .proof_holb
            .as_deref()
            .ok_or_else(|| TheoryRejection::MissingProof {
                item: item.id.clone(),
            })?;
        let thm_hash = admit_closed_proof_checked(core, &item.id, bytes)?;
        admitted.push(thm_hash);
    }

    Ok(admitted)
}

fn admit_closed_proof_checked(
    core: &mut Core,
    label: &str,
    holb_bytes: &[u8],
) -> Result<Hash, TheoryRejection> {
    match core.admit(holb_bytes, Relationship::Theorem) {
        Ok(entry) => {
            if let Some(thm) = core.kernel().get_thm(&entry.thm_hash) {
                if !thm.hyps.is_empty() {
                    return Err(TheoryRejection::OpenHypotheses {
                        item: label.to_owned(),
                    });
                }
            }
            let bad = entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS;
            if bad != 0 {
                return Err(TheoryRejection::ForbiddenAxioms {
                    item: label.to_owned(),
                    forbidden_bits: bad,
                });
            }
            Ok(entry.thm_hash)
        }
        Err(CoreError::Hol(HolError::UnclosedHypotheses)) => Err(TheoryRejection::OpenHypotheses {
            item: label.to_owned(),
        }),
        Err(CoreError::ForbiddenAxiomMask(bits)) => Err(TheoryRejection::ForbiddenAxioms {
            item: label.to_owned(),
            forbidden_bits: bits,
        }),
        Err(other) => Err(TheoryRejection::CoreError(other.to_string())),
    }
}

// ============================================================================
// Finite Separating-Set Probes & Sharp Negative Controls (`x == 34`, `F_33`)
// ============================================================================

/// The 34-input separating set `0..=33` for polynomial functions modulo `2^32`
/// (since `v_2(34!) = 17 + 8 + 4 + 2 + 1 = 32`, so `2^32 | 34!`).
pub const POLY_MOD_2_32_SEPARATING_PROBES: [u32; 34] = [
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
    26, 27, 28, 29, 30, 31, 32, 33,
];

/// Undersized 33-input set `0..=32` that fails to separate polynomials modulo `2^32`
/// because `v_2(33!) = 31 < 32` (`33! mod 2^32 = 0x8000_0000 != 0`).
pub const UNDERSIZED_33_PROBES: [u32; 33] = [
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
    26, 27, 28, 29, 30, 31, 32,
];

/// Negative probe control #1: indicator function `x == 34`.
///
/// Agrees with `0` on ALL 34 inputs `0..=33`, yet fails at `x = 34` (`1 != 0`)
/// and is NOT a polynomial function modulo `2^32`.
pub const fn eval_indicator_eq_34(x: u32) -> u32 {
    if x == 34 {
        1
    } else {
        0
    }
}

/// Symbolic `TheoryAluExpr` for `x == 34`.
pub fn indicator_eq_34_expr() -> TheoryAluExpr {
    TheoryAluExpr::bin(
        SymbolicAluOp::I32Eq,
        TheoryAluExpr::var(0),
        TheoryAluExpr::constant(34),
    )
}

/// Negative probe control #2: 33-factor falling factorial polynomial
/// `F_33(x) = x * (x - 1) * ... * (x - 32) mod 2^32`.
///
/// This IS a genuine polynomial modulo `2^32`. It agrees with `0` on all 33 inputs
/// `0..=32`, and FAILS at `x = 33` because `33! mod 2^32 = 2^31 = 0x8000_0000 != 0`.
pub fn eval_falling_product_33(x: u32) -> u32 {
    let mut acc = 1u32;
    let mut k = 0u32;
    while k < 33 {
        acc = acc.wrapping_mul(x.wrapping_sub(k));
        k += 1;
    }
    acc
}

/// Symbolic `TheoryAluExpr` polynomial for `F_33(x) = x*(x-1)*...*(x-32) mod 2^32`.
pub fn falling_product_33_expr() -> TheoryAluExpr {
    let mut acc = TheoryAluExpr::var(0);
    for k in 1..33u32 {
        let factor = TheoryAluExpr::bin(
            SymbolicAluOp::I32Sub,
            TheoryAluExpr::var(0),
            TheoryAluExpr::constant(k),
        );
        acc = TheoryAluExpr::bin(SymbolicAluOp::I32Mul, acc, factor);
    }
    acc
}

/// Reference 34-factor falling factorial `F_34(x) = x*(x-1)*...*(x-33) mod 2^32`,
/// identically `0` on all `u32` because `34!` is divisible by `2^32`.
pub fn eval_falling_product_34(x: u32) -> u32 {
    let mut acc = 1u32;
    let mut k = 0u32;
    while k < 34 {
        acc = acc.wrapping_mul(x.wrapping_sub(k));
        k += 1;
    }
    acc
}

/// Outcome of budgeted empirical probing on a finite input set.
///
/// NOTE: `AgreedOnProbes` grants **zero logical authority** on its own!
/// Soundness requires BOTH a checked separation theorem for the exact declared domain
/// AND checked membership proofs for both functions.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ProbeOutcome {
    AgreedOnProbes { probes_checked: usize },
    Counterexample { input: u32, lhs_val: u32, rhs_val: u32 },
}

/// Runs a budgeted finite probe comparison between two `u32 -> u32` functions.
pub fn probe_candidate_pair(
    lhs: impl Fn(u32) -> u32,
    rhs: impl Fn(u32) -> u32,
    probes: &[u32],
    budget: ProposalBudget,
) -> Result<ProbeOutcome, TheoryRejection> {
    if probes.len() > budget.max_probe_evals {
        return Err(TheoryRejection::BudgetExceeded {
            stage: "probe_evals",
            limit: budget.max_probe_evals,
        });
    }
    for &x in probes {
        let lv = lhs(x);
        let rv = rhs(x);
        if lv != rv {
            return Ok(ProbeOutcome::Counterexample {
                input: x,
                lhs_val: lv,
                rhs_val: rv,
            });
        }
    }
    Ok(ProbeOutcome::AgreedOnProbes {
        probes_checked: probes.len(),
    })
}

/// Request to certify `⊢ lhs_fn = rhs_fn` via a finite separating-set probe theorem.
///
/// Requires ALL of:
/// 1. A checked separation theorem for the exact declared `(domain_id, frag_term, agrees_term)`,
/// 2. A checked membership proof `⊢ frag_term lhs_fn`,
/// 3. A checked membership proof `⊢ frag_term rhs_fn`,
/// 4. A checked finite probe-agreement proof `⊢ agrees_term lhs_fn rhs_fn`,
/// 5. Zero reliance on unproved Wasm checker verdicts.
#[derive(Debug, Clone)]
pub struct SeparatingProbeCertRequest {
    pub declared_domain: String,
    pub fragment_name: String,
    pub required_probe_count: usize,
    pub probes_used: Vec<u32>,
    pub separation_thm: Option<Hash>,
    pub lhs_membership_thm: Option<Hash>,
    pub rhs_membership_thm: Option<Hash>,
    pub probe_agreement_thm: Option<Hash>,
    pub unproved_checker: Option<UnprovedCheckerClaim>,
}

/// Certified functional equality `⊢ lhs_fn = rhs_fn` derived in HOL-W from a checked
/// separation theorem + checked membership proofs + checked probe agreement.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CertifiedProbeEquivalence {
    pub thm_hash: Hash,
    pub used_thms: Vec<Hash>,
    pub proof_op_count: usize,
    pub holb_bytes: usize,
}

// ============================================================================
// HOL-W Rewrite Theory Package (`DefConst`, Witnessed `DefType`, Theorems)
// ============================================================================

/// Complete set of admitted theorem hashes for the PR-19 rewrite theory package.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RewriteTheoryHashes {
    pub logic: LogicHashes,
    pub u32_fn_pred_def: Hash,
    pub u32_endomap_bij: TypeBijectionHashes,

    // Layer 1: ordered primitive `WASM_STEP` `DefConst` definitions
    pub w32_add_def: Hash,
    pub w32_sub_def: Hash,
    pub w32_mul_def: Hash,
    pub w32_and_def: Hash,
    pub w32_or_def: Hash,
    pub w32_xor_def: Hash,
    pub w32_shl_def: Hash,
    pub w32_shr_u_def: Hash,
    pub w32_eq_def: Hash,
    pub w32_ne_def: Hash,
    pub w32_lt_u_def: Hash,
    pub w32_le_s_def: Hash,
    pub w32_ge_u_def: Hash,
    pub w32_eqz_def: Hash,

    // Layer 2: composite `DefConst` wrappers
    pub w32_wrap_step_def: Hash,
    pub w32_zero_noise_def: Hash,
    pub w32_one_unit_def: Hash,

    // Layer 3: separating-set predicates & soundness theorems
    pub fn_eq_all_def: Hash,
    pub is_separating_pred_def: Hash,
    pub frag_const_u32_def: Hash,
    pub agrees_at_0_def: Hash,
    pub sep_soundness_elim: Hash,
    pub const_u32_sep_0: Hash,
    pub const_zero_mem: Hash,
    pub zero_noise_const_mem: Hash,
    pub zero_noise_agrees_0: Hash,

    // Layer 4: reusable closed-lambda `WASM_STEP` rewrite theorems (`RefThm` targets)
    pub add0_mul1: Hash,
    pub shl0_shru0: Hash,
    pub wrap_identity_5: Hash,
    pub zero_noise_elim: Hash,
    pub one_unit_elim: Hash,
    pub eqz_clean: Hash,

    // Layer 5: `DefConst` simplification bridge theorems
    pub w32_wrap_step_eq_id: Hash,
    pub w32_zero_noise_eq_zero: Hash,
    pub w32_one_unit_eq_one: Hash,
}

impl RewriteTheoryHashes {
    /// Returns the ordered catalog of reusable closed-lambda `WASM_STEP` rewrite rules
    /// admitted by this theory package for consumption via `ProofOp::RefThm`.
    pub fn rewrite_rules(&self) -> Vec<RewriteRuleEntry> {
        let mut out = Vec::new();
        for (name, thm_hash, lhs, rhs) in [
            (
                "wrap_identity_5",
                self.wrap_identity_5,
                wrap_identity_5_lhs(),
                TheoryAluExpr::var(0),
            ),
            (
                "zero_noise_elim",
                self.zero_noise_elim,
                zero_noise_lhs(),
                TheoryAluExpr::constant(0),
            ),
            (
                "one_unit_elim",
                self.one_unit_elim,
                one_unit_lhs(),
                TheoryAluExpr::constant(1),
            ),
            (
                "eqz_clean",
                self.eqz_clean,
                eqz_clean_lhs(),
                TheoryAluExpr::unary_eqz(TheoryAluExpr::var(0)),
            ),
            (
                "add0_mul1",
                self.add0_mul1,
                add0_mul1_lhs(),
                TheoryAluExpr::var(0),
            ),
            (
                "shl0_shru0",
                self.shl0_shru0,
                shl0_shru0_lhs(),
                TheoryAluExpr::var(0),
            ),
        ] {
            out.push(RewriteRuleEntry {
                name,
                thm_hash,
                binders: vec![0],
                lhs,
                rhs,
                status: TheoremPortStatus::HolbAdmitted,
            });
        }
        out
    }
}

/// Canonical LHS patterns for the reusable theory rewrite rules.
pub fn add0_mul1_lhs() -> TheoryAluExpr {
    let x = TheoryAluExpr::var(0);
    TheoryAluExpr::bin(
        SymbolicAluOp::I32Mul,
        TheoryAluExpr::bin(SymbolicAluOp::I32Add, x, TheoryAluExpr::constant(0)),
        TheoryAluExpr::constant(1),
    )
}

pub fn shl0_shru0_lhs() -> TheoryAluExpr {
    let x = TheoryAluExpr::var(0);
    TheoryAluExpr::bin(
        SymbolicAluOp::I32ShrU,
        TheoryAluExpr::bin(SymbolicAluOp::I32Shl, x, TheoryAluExpr::constant(0)),
        TheoryAluExpr::constant(0),
    )
}

/// `((((x + 0) * 1) << 0) >>u 0) + 0` (5-step composite wrapping identity).
pub fn wrap_identity_5_lhs() -> TheoryAluExpr {
    let x = TheoryAluExpr::var(0);
    let s1 = TheoryAluExpr::bin(SymbolicAluOp::I32Add, x, TheoryAluExpr::constant(0));
    let s2 = TheoryAluExpr::bin(SymbolicAluOp::I32Mul, s1, TheoryAluExpr::constant(1));
    let s3 = TheoryAluExpr::bin(SymbolicAluOp::I32Shl, s2, TheoryAluExpr::constant(0));
    let s4 = TheoryAluExpr::bin(SymbolicAluOp::I32ShrU, s3, TheoryAluExpr::constant(0));
    TheoryAluExpr::bin(SymbolicAluOp::I32Add, s4, TheoryAluExpr::constant(0))
}

/// `((x - x) ^ (x != x)) | ((x <u x) & (x <u x))` (reduces to `0`).
pub fn zero_noise_lhs() -> TheoryAluExpr {
    let x = TheoryAluExpr::var(0);
    let sub = TheoryAluExpr::bin(SymbolicAluOp::I32Sub, x.clone(), x.clone());
    let ne = TheoryAluExpr::bin(SymbolicAluOp::I32Ne, x.clone(), x.clone());
    let left = TheoryAluExpr::bin(SymbolicAluOp::I32Xor, sub, ne);
    let lt1 = TheoryAluExpr::bin(SymbolicAluOp::I32LtU, x.clone(), x.clone());
    let lt2 = TheoryAluExpr::bin(SymbolicAluOp::I32LtU, x.clone(), x);
    let right = TheoryAluExpr::bin(SymbolicAluOp::I32And, lt1, lt2);
    TheoryAluExpr::bin(SymbolicAluOp::I32Or, left, right)
}

/// `((x == x) | (x >=u x)) & ((x <=s x) | (x == x))` (reduces to `1`).
pub fn one_unit_lhs() -> TheoryAluExpr {
    let x = TheoryAluExpr::var(0);
    let eq1 = TheoryAluExpr::bin(SymbolicAluOp::I32Eq, x.clone(), x.clone());
    let ge = TheoryAluExpr::bin(SymbolicAluOp::I32GeU, x.clone(), x.clone());
    let left = TheoryAluExpr::bin(SymbolicAluOp::I32Or, eq1, ge);
    let le = TheoryAluExpr::bin(SymbolicAluOp::I32LeS, x.clone(), x.clone());
    let eq2 = TheoryAluExpr::bin(SymbolicAluOp::I32Eq, x.clone(), x);
    let right = TheoryAluExpr::bin(SymbolicAluOp::I32Or, le, eq2);
    TheoryAluExpr::bin(SymbolicAluOp::I32And, left, right)
}

/// `((x == 0) + ((x - x) ^ (x != x))) * ((x <=s x) | (x >=u x))` (reduces to `eqz(x)`).
pub fn eqz_clean_lhs() -> TheoryAluExpr {
    let x = TheoryAluExpr::var(0);
    let eq0 = TheoryAluExpr::bin(SymbolicAluOp::I32Eq, x.clone(), TheoryAluExpr::constant(0));
    let sub = TheoryAluExpr::bin(SymbolicAluOp::I32Sub, x.clone(), x.clone());
    let ne = TheoryAluExpr::bin(SymbolicAluOp::I32Ne, x.clone(), x.clone());
    let zero_part = TheoryAluExpr::bin(SymbolicAluOp::I32Xor, sub, ne);
    let sum = TheoryAluExpr::bin(SymbolicAluOp::I32Add, eq0, zero_part);
    let le = TheoryAluExpr::bin(SymbolicAluOp::I32LeS, x.clone(), x.clone());
    let ge = TheoryAluExpr::bin(SymbolicAluOp::I32GeU, x.clone(), x);
    let one_part = TheoryAluExpr::bin(SymbolicAluOp::I32Or, le, ge);
    TheoryAluExpr::bin(SymbolicAluOp::I32Mul, sum, one_part)
}

/// Computes the deterministic expected canonical theorem hash for a closed-lambda
/// `WASM_STEP` rewrite rule `(\v0... lhs) = (\v0... rhs)`.
pub fn expected_theory_rule_hash(
    lhs: &TheoryAluExpr,
    rhs: &TheoryAluExpr,
    binders: &[u32],
) -> Result<Hash, HolError> {
    let mut a = HolArena::new();
    let tl = lhs.to_closed_lambda(&mut a, binders)?;
    let tr = rhs.to_closed_lambda(&mut a, binders)?;
    let ty = a.type_of_mut(tl)?;
    let concl = a.mk_eq_typed(ty, tl, tr);
    hash_thm_concl(&a, concl)
}

/// Discovers previously admitted PR-19 rewrite rule entries strictly from a replayed
/// read-only `Core` without re-admitting anything (used across separate CLI invocations!).
pub fn discover_admitted_rewrite_rules(core: &Core) -> Result<Vec<RewriteRuleEntry>, HolError> {
    let catalog: [(&'static str, TheoryAluExpr, TheoryAluExpr); 6] = [
        ("wrap_identity_5", wrap_identity_5_lhs(), TheoryAluExpr::var(0)),
        ("zero_noise_elim", zero_noise_lhs(), TheoryAluExpr::constant(0)),
        ("one_unit_elim", one_unit_lhs(), TheoryAluExpr::constant(1)),
        (
            "eqz_clean",
            eqz_clean_lhs(),
            TheoryAluExpr::unary_eqz(TheoryAluExpr::var(0)),
        ),
        ("add0_mul1", add0_mul1_lhs(), TheoryAluExpr::var(0)),
        ("shl0_shru0", shl0_shru0_lhs(), TheoryAluExpr::var(0)),
    ];
    let mut found = Vec::new();
    for (name, lhs, rhs) in catalog {
        let thm_hash = expected_theory_rule_hash(&lhs, &rhs, &[0])?;
        if let Some(entry) = core.by_thm(&thm_hash) {
            if entry.relationship == Relationship::Theorem
                && (entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS) == 0
                && core
                    .kernel()
                    .get_thm(&thm_hash)
                    .is_some_and(|t| t.hyps.is_empty())
            {
                found.push(RewriteRuleEntry {
                    name,
                    thm_hash,
                    binders: vec![0],
                    lhs,
                    rhs,
                    status: TheoremPortStatus::HolbAdmitted,
                });
            }
        }
    }
    Ok(found)
}

// ============================================================================
// Term Helpers & Signature Registration
// ============================================================================

fn mk_wasm_step(arena: &mut HolArena, op_byte: u8, a: TermId, b: TermId) -> TermId {
    let c = arena.mk_const0(CONST_WASM_STEP);
    let op = arena.intern_term(TermKind::U32Lit(u32::from(op_byte)));
    let t1 = arena.mk_app(c, op);
    let t2 = arena.mk_app(t1, a);
    arena.mk_app(t2, b)
}

pub fn ty_u32_fn(arena: &mut HolArena) -> TypeId {
    let u = arena.ty_u32();
    arena.ty_fun(u, u)
}

pub fn ty_u32_endomap(arena: &mut HolArena) -> TypeId {
    arena.ty_app(TY_U32_ENDOMAP, Vec::new())
}

pub fn register_rewrite_theory_sigs(arena: &mut TheoryArena) {
    register_logic_sigs(arena);
    let u = arena.ty_u32();
    let b = arena.ty_bool();
    let fn_ty = arena.ty_fun(u, u);
    let bin_u = arena.ty_fun(u, fn_ty);
    let pred_fn = arena.ty_fun(fn_ty, b);
    let rel_fn = arena.ty_fun(fn_ty, pred_fn);
    let sep_ty = {
        let r_b = arena.ty_fun(rel_fn, b);
        arena.ty_fun(pred_fn, r_b)
    };

    arena
        .consts
        .entry(C_U32_FN_PRED)
        .or_insert(ConstSig { ty_arity: 0, ty: pred_fn });
    arena.type_arities.entry(TY_U32_ENDOMAP).or_insert(0);
    let ty_em = ty_u32_endomap(arena);
    let abs_ty = arena.ty_fun(fn_ty, ty_em);
    let rep_ty = arena.ty_fun(ty_em, fn_ty);
    arena
        .consts
        .entry(C_ABS_U32_ENDOMAP)
        .or_insert(ConstSig { ty_arity: 0, ty: abs_ty });
    arena
        .consts
        .entry(C_REP_U32_ENDOMAP)
        .or_insert(ConstSig { ty_arity: 0, ty: rep_ty });

    for cid in [
        C_W32_ADD,
        C_W32_SUB,
        C_W32_MUL,
        C_W32_AND,
        C_W32_OR,
        C_W32_XOR,
        C_W32_SHL,
        C_W32_SHR_U,
        C_W32_EQ,
        C_W32_NE,
        C_W32_LT_U,
        C_W32_LE_S,
        C_W32_GE_U,
    ] {
        arena
            .consts
            .entry(cid)
            .or_insert(ConstSig { ty_arity: 0, ty: bin_u });
    }
    for cid in [C_W32_EQZ, C_W32_WRAP_STEP, C_W32_ZERO_NOISE, C_W32_ONE_UNIT] {
        arena
            .consts
            .entry(cid)
            .or_insert(ConstSig { ty_arity: 0, ty: fn_ty });
    }

    arena
        .consts
        .entry(C_FN_EQ_ALL)
        .or_insert(ConstSig { ty_arity: 0, ty: rel_fn });
    arena
        .consts
        .entry(C_IS_SEPARATING_PRED)
        .or_insert(ConstSig { ty_arity: 0, ty: sep_ty });
    arena
        .consts
        .entry(C_FRAG_CONST_U32)
        .or_insert(ConstSig { ty_arity: 0, ty: pred_fn });
    arena
        .consts
        .entry(C_AGREES_AT_0)
        .or_insert(ConstSig { ty_arity: 0, ty: rel_fn });
}

fn mk_u32_fn_pred_rhs(a: &mut HolArena) -> TermId {
    let fn_ty = ty_u32_fn(a);
    let vf = a.mk_fvar(0, fn_ty);
    let eq = a.mk_eq_typed(fn_ty, vf, vf);
    mk_lam(a, 0, fn_ty, eq)
}

fn mk_w32_binop_rhs(a: &mut HolArena, op: SymbolicAluOp) -> TermId {
    let u = a.ty_u32();
    let vx = a.mk_fvar(0, u);
    let vy = a.mk_fvar(1, u);
    let body = mk_wasm_step(a, op.opcode_byte(), vx, vy);
    let ly = mk_lam(a, 1, u, body);
    mk_lam(a, 0, u, ly)
}

fn mk_w32_eqz_rhs(a: &mut HolArena) -> TermId {
    let u = a.ty_u32();
    let vx = a.mk_fvar(0, u);
    let z = a.intern_term(TermKind::U32Lit(0));
    let body = mk_wasm_step(a, SymbolicAluOp::I32Eqz.opcode_byte(), vx, z);
    mk_lam(a, 0, u, body)
}

fn mk_c2(a: &mut HolArena, cid: u32, x: TermId, y: TermId) -> TermId {
    let c = a.mk_const0(cid);
    mk_app2(a, c, x, y)
}

fn mk_w32_wrap_step_rhs(a: &mut HolArena) -> TermId {
    let u = a.ty_u32();
    let vx = a.mk_fvar(0, u);
    let z = a.intern_term(TermKind::U32Lit(0));
    let one = a.intern_term(TermKind::U32Lit(1));
    let s1 = mk_c2(a, C_W32_ADD, vx, z);
    let s2 = mk_c2(a, C_W32_MUL, s1, one);
    let s3 = mk_c2(a, C_W32_SHL, s2, z);
    let s4 = mk_c2(a, C_W32_SHR_U, s3, z);
    let s5 = mk_c2(a, C_W32_ADD, s4, z);
    mk_lam(a, 0, u, s5)
}

fn mk_w32_zero_noise_rhs(a: &mut HolArena) -> TermId {
    let u = a.ty_u32();
    let vx = a.mk_fvar(0, u);
    let sub = mk_c2(a, C_W32_SUB, vx, vx);
    let ne = mk_c2(a, C_W32_NE, vx, vx);
    let left = mk_c2(a, C_W32_XOR, sub, ne);
    let lt = mk_c2(a, C_W32_LT_U, vx, vx);
    let right = mk_c2(a, C_W32_AND, lt, lt);
    let body = mk_c2(a, C_W32_OR, left, right);
    mk_lam(a, 0, u, body)
}

fn mk_w32_one_unit_rhs(a: &mut HolArena) -> TermId {
    let u = a.ty_u32();
    let vx = a.mk_fvar(0, u);
    let eq = mk_c2(a, C_W32_EQ, vx, vx);
    let ge = mk_c2(a, C_W32_GE_U, vx, vx);
    let left = mk_c2(a, C_W32_OR, eq, ge);
    let le = mk_c2(a, C_W32_LE_S, vx, vx);
    let right = mk_c2(a, C_W32_OR, le, eq);
    let body = mk_c2(a, C_W32_AND, left, right);
    mk_lam(a, 0, u, body)
}

fn mk_fn_eq_all_rhs(a: &mut HolArena) -> TermId {
    let u = a.ty_u32();
    let fn_ty = a.ty_fun(u, u);
    let vf = a.mk_fvar(0, fn_ty);
    let vg = a.mk_fvar(1, fn_ty);
    let vx = a.mk_fvar(2, u);
    let fx = a.mk_app(vf, vx);
    let gx = a.mk_app(vg, vx);
    let eq = a.mk_eq_typed(u, fx, gx);
    let all_x = mk_c_forall(a, 2, u, eq);
    let lg = mk_lam(a, 1, fn_ty, all_x);
    mk_lam(a, 0, fn_ty, lg)
}

fn mk_is_separating_pred_rhs(a: &mut HolArena) -> TermId {
    let u = a.ty_u32();
    let b = a.ty_bool();
    let fn_ty = a.ty_fun(u, u);
    let pred_fn = a.ty_fun(fn_ty, b);
    let rel_fn = a.ty_fun(fn_ty, pred_fn);
    let vfrag = a.mk_fvar(0, pred_fn);
    let vagrees = a.mk_fvar(1, rel_fn);
    let vf = a.mk_fvar(2, fn_ty);
    let vg = a.mk_fvar(3, fn_ty);
    let mf = a.mk_app(vfrag, vf);
    let mg = a.mk_app(vfrag, vg);
    let ag = mk_app2(a, vagrees, vf, vg);
    let eq_all = mk_c2(a, C_FN_EQ_ALL, vf, vg);
    let i3 = mk_c_imp(a, ag, eq_all);
    let i2 = mk_c_imp(a, mg, i3);
    let i1 = mk_c_imp(a, mf, i2);
    let all_g = mk_c_forall(a, 3, fn_ty, i1);
    let all_fg = mk_c_forall(a, 2, fn_ty, all_g);
    let la = mk_lam(a, 1, rel_fn, all_fg);
    mk_lam(a, 0, pred_fn, la)
}

fn mk_frag_const_u32_rhs(a: &mut HolArena) -> TermId {
    let u = a.ty_u32();
    let fn_ty = a.ty_fun(u, u);
    let vf = a.mk_fvar(0, fn_ty);
    let vc = a.mk_fvar(1, u);
    let vx = a.mk_fvar(2, u);
    let fx = a.mk_app(vf, vx);
    let eq = a.mk_eq_typed(u, fx, vc);
    let all_x = mk_c_forall(a, 2, u, eq);
    let ex_c = mk_c_exists(a, 1, u, all_x);
    mk_lam(a, 0, fn_ty, ex_c)
}

fn mk_agrees_at_0_rhs(a: &mut HolArena) -> TermId {
    let u = a.ty_u32();
    let fn_ty = a.ty_fun(u, u);
    let vf = a.mk_fvar(0, fn_ty);
    let vg = a.mk_fvar(1, fn_ty);
    let z = a.intern_term(TermKind::U32Lit(0));
    let f0 = a.mk_app(vf, z);
    let g0 = a.mk_app(vg, z);
    let eq = a.mk_eq_typed(u, f0, g0);
    let lg = mk_lam(a, 1, fn_ty, eq);
    mk_lam(a, 0, fn_ty, lg)
}

fn alu_id_step(tp: &mut TheoryProof<'_>, op: SymbolicAluOp, arg: TermId) -> Step {
    let u = tp.arena().ty_u32();
    let a0 = tp.arena_mut().mk_fvar(0, u);
    let z = tp.arena_mut().intern_term(TermKind::U32Lit(0));
    let one = tp.arena_mut().intern_term(TermKind::U32Lit(1));
    let b = op.opcode_byte();
    let (lhs, rhs) = match op {
        SymbolicAluOp::I32Add | SymbolicAluOp::I32Shl | SymbolicAluOp::I32ShrU => {
            (mk_wasm_step(tp.arena_mut(), b, a0, z), a0)
        }
        SymbolicAluOp::I32Mul => (mk_wasm_step(tp.arena_mut(), b, a0, one), a0),
        SymbolicAluOp::I32Sub | SymbolicAluOp::I32Xor => {
            (mk_wasm_step(tp.arena_mut(), b, a0, a0), z)
        }
        SymbolicAluOp::I32And | SymbolicAluOp::I32Or => {
            (mk_wasm_step(tp.arena_mut(), b, a0, a0), a0)
        }
        SymbolicAluOp::I32Eq | SymbolicAluOp::I32LeS | SymbolicAluOp::I32GeU => {
            (mk_wasm_step(tp.arena_mut(), b, a0, a0), one)
        }
        SymbolicAluOp::I32Ne | SymbolicAluOp::I32LtU => {
            (mk_wasm_step(tp.arena_mut(), b, a0, a0), z)
        }
        SymbolicAluOp::I32Eqz => (
            mk_wasm_step(tp.arena_mut(), b, a0, z),
            mk_wasm_step(tp.arena_mut(), SymbolicAluOp::I32Eq.opcode_byte(), a0, z),
        ),
    };
    let concl = tp.arena_mut().mk_eq_typed(u, lhs, rhs);
    let ax = tp.foundational_axiom(FoundationalAxiomKind::Wasm(WasmAxiomKind::AluIdentity(op)), concl);
    if arg == a0 {
        ax
    } else {
        tp.inst_term(ax, vec![(0, u, arg)])
    }
}

fn alu_eval_step(tp: &mut TheoryProof<'_>, op: SymbolicAluOp, a: u32, b: u32) -> Step {
    let u = tp.arena().ty_u32();
    let ta = tp.arena_mut().intern_term(TermKind::U32Lit(a));
    let tb = tp.arena_mut().intern_term(TermKind::U32Lit(b));
    let lhs = mk_wasm_step(tp.arena_mut(), op.opcode_byte(), ta, tb);
    let rhs = tp.arena_mut().intern_term(TermKind::U32Lit(op.eval(a, b)));
    let concl = tp.arena_mut().mk_eq_typed(u, lhs, rhs);
    tp.foundational_axiom(
        FoundationalAxiomKind::Wasm(WasmAxiomKind::AluStepEval { op, a, b }),
        concl,
    )
}

fn wasm_step_cong(tp: &mut TheoryProof<'_>, op: SymbolicAluOp, eq_l: Step, eq_r: Step) -> Step {
    let c = tp.arena_mut().mk_const0(CONST_WASM_STEP);
    let op_lit = tp
        .arena_mut()
        .intern_term(TermKind::U32Lit(u32::from(op.opcode_byte())));
    let head = tp.arena_mut().mk_app(c, op_lit);
    tp.app2_eq(head, eq_l, eq_r)
}

fn admit_or_reuse_thm(
    core: &mut Core,
    build: impl FnOnce() -> Result<(Hash, Vec<u8>), CoreError>,
) -> Result<Hash, CoreError> {
    let (expected, holb) = build()?;
    if core.by_thm(&expected).is_some_and(|e| e.relationship == Relationship::Theorem) {
        return Ok(expected);
    }
    let entry = core.admit(&holb, Relationship::Theorem)?;
    debug_assert_eq!(entry.thm_hash, expected);
    Ok(entry.thm_hash)
}

fn ref_lambda_eq_apply(
    tp: &mut TheoryProof<'_>,
    thm_hash: Hash,
    lhs_lam: TermId,
    rhs_lam: TermId,
    arg: TermId,
) -> Step {
    let fn_ty = ty_u32_fn(tp.arena_mut());
    let concl = tp.arena_mut().mk_eq_typed(fn_ty, lhs_lam, rhs_lam);
    let r = tp.ref_thm_concl(thm_hash, concl);
    let r_arg = tp.refl(arg);
    let app_eq = tp.mk_comb(r, r_arg);
    let b_l = tp.beta(lhs_lam, arg);
    let b_r = tp.beta(rhs_lam, arg);
    let b_l_s = tp.sym(b_l);
    let t1 = tp.trans(b_l_s, app_eq);
    tp.trans(t1, b_r)
}

/// Validates the dependency DAG of the built-in PR-19 rewrite theory package
/// using `validate_and_order_theory_package`, then admits all ordered `DefConst`s,
/// the witnessed `DefType` (`TY_U32_ENDOMAP`), separating-set soundness theorems,
/// and reusable closed `.holb` `WASM_STEP` rewrite rules into `Core`.
pub fn admit_rewrite_theory_package(core: &mut Core) -> Result<RewriteTheoryHashes, CoreError> {
    // 1. Validate our own theory package dependency graph is strictly acyclic!
    let manifest = builtin_rewrite_theory_manifest();
    validate_and_order_theory_package(&manifest)
        .map_err(|e| CoreError::ReplayMismatch(Box::leak(e.to_string().into_boxed_str())))?;

    let logic = admit_logic(core)?;

    // 2. Witnessed `DefType`: `TY_U32_ENDOMAP`
    let u32_fn_pred_def = admit_or_reuse_def_const(
        core,
        C_U32_FN_PRED,
        0,
        register_rewrite_theory_sigs,
        mk_u32_fn_pred_rhs,
    )?;

    let u32_endomap_bij = admit_type_with_bijection(
        core,
        &logic,
        TY_U32_ENDOMAP,
        0,
        C_ABS_U32_ENDOMAP,
        C_REP_U32_ENDOMAP,
        register_rewrite_theory_sigs,
        |a| (a.mk_const0(C_U32_FN_PRED), ty_u32_fn(a)),
        |tp| {
            let u = tp.arena().ty_u32();
            let fn_ty = ty_u32_fn(tp.arena_mut());
            let b = tp.arena().ty_bool();
            let pred_ty = tp.arena_mut().ty_fun(fn_ty, b);
            let rhs_def = mk_u32_fn_pred_rhs(tp.arena_mut());
            let lhs_def = tp.arena_mut().mk_const0(C_U32_FN_PRED);
            let def_concl = tp.arena_mut().mk_eq_typed(pred_ty, lhs_def, rhs_def);
            let def_step = tp.ref_thm_concl(u32_fn_pred_def, def_concl);
            let x0 = tp.arena_mut().mk_bvar(0, u);
            let id_u32 = tp.arena_mut().mk_abs(u, x0);
            let unfolded = tp.unfold_const_app(def_step, &[id_u32]);
            let r_id = tp.refl(id_u32);
            tp.eq_mp_rev(unfolded, r_id)
        },
    )?;

    // 3. Layer 1: ordered primitive `WASM_STEP` `DefConst` definitions
    let w32_add_def = admit_or_reuse_def_const(core, C_W32_ADD, 0, register_rewrite_theory_sigs, |a| {
        mk_w32_binop_rhs(a, SymbolicAluOp::I32Add)
    })?;
    let w32_sub_def = admit_or_reuse_def_const(core, C_W32_SUB, 0, register_rewrite_theory_sigs, |a| {
        mk_w32_binop_rhs(a, SymbolicAluOp::I32Sub)
    })?;
    let w32_mul_def = admit_or_reuse_def_const(core, C_W32_MUL, 0, register_rewrite_theory_sigs, |a| {
        mk_w32_binop_rhs(a, SymbolicAluOp::I32Mul)
    })?;
    let w32_and_def = admit_or_reuse_def_const(core, C_W32_AND, 0, register_rewrite_theory_sigs, |a| {
        mk_w32_binop_rhs(a, SymbolicAluOp::I32And)
    })?;
    let w32_or_def = admit_or_reuse_def_const(core, C_W32_OR, 0, register_rewrite_theory_sigs, |a| {
        mk_w32_binop_rhs(a, SymbolicAluOp::I32Or)
    })?;
    let w32_xor_def = admit_or_reuse_def_const(core, C_W32_XOR, 0, register_rewrite_theory_sigs, |a| {
        mk_w32_binop_rhs(a, SymbolicAluOp::I32Xor)
    })?;
    let w32_shl_def = admit_or_reuse_def_const(core, C_W32_SHL, 0, register_rewrite_theory_sigs, |a| {
        mk_w32_binop_rhs(a, SymbolicAluOp::I32Shl)
    })?;
    let w32_shr_u_def = admit_or_reuse_def_const(core, C_W32_SHR_U, 0, register_rewrite_theory_sigs, |a| {
        mk_w32_binop_rhs(a, SymbolicAluOp::I32ShrU)
    })?;
    let w32_eq_def = admit_or_reuse_def_const(core, C_W32_EQ, 0, register_rewrite_theory_sigs, |a| {
        mk_w32_binop_rhs(a, SymbolicAluOp::I32Eq)
    })?;
    let w32_ne_def = admit_or_reuse_def_const(core, C_W32_NE, 0, register_rewrite_theory_sigs, |a| {
        mk_w32_binop_rhs(a, SymbolicAluOp::I32Ne)
    })?;
    let w32_lt_u_def = admit_or_reuse_def_const(core, C_W32_LT_U, 0, register_rewrite_theory_sigs, |a| {
        mk_w32_binop_rhs(a, SymbolicAluOp::I32LtU)
    })?;
    let w32_le_s_def = admit_or_reuse_def_const(core, C_W32_LE_S, 0, register_rewrite_theory_sigs, |a| {
        mk_w32_binop_rhs(a, SymbolicAluOp::I32LeS)
    })?;
    let w32_ge_u_def = admit_or_reuse_def_const(core, C_W32_GE_U, 0, register_rewrite_theory_sigs, |a| {
        mk_w32_binop_rhs(a, SymbolicAluOp::I32GeU)
    })?;
    let w32_eqz_def = admit_or_reuse_def_const(
        core,
        C_W32_EQZ,
        0,
        register_rewrite_theory_sigs,
        mk_w32_eqz_rhs,
    )?;

    // 4. Layer 2: composite `DefConst` definitions built on layer 1
    let w32_wrap_step_def = admit_or_reuse_def_const(
        core,
        C_W32_WRAP_STEP,
        0,
        register_rewrite_theory_sigs,
        mk_w32_wrap_step_rhs,
    )?;
    let w32_zero_noise_def = admit_or_reuse_def_const(
        core,
        C_W32_ZERO_NOISE,
        0,
        register_rewrite_theory_sigs,
        mk_w32_zero_noise_rhs,
    )?;
    let w32_one_unit_def = admit_or_reuse_def_const(
        core,
        C_W32_ONE_UNIT,
        0,
        register_rewrite_theory_sigs,
        mk_w32_one_unit_rhs,
    )?;

    // 5. Layer 3: separating-set predicates and HOL-W soundness theorems
    let fn_eq_all_def = admit_or_reuse_def_const(
        core,
        C_FN_EQ_ALL,
        0,
        register_rewrite_theory_sigs,
        mk_fn_eq_all_rhs,
    )?;
    let is_separating_pred_def = admit_or_reuse_def_const(
        core,
        C_IS_SEPARATING_PRED,
        0,
        register_rewrite_theory_sigs,
        mk_is_separating_pred_rhs,
    )?;
    let frag_const_u32_def = admit_or_reuse_def_const(
        core,
        C_FRAG_CONST_U32,
        0,
        register_rewrite_theory_sigs,
        mk_frag_const_u32_rhs,
    )?;
    let agrees_at_0_def = admit_or_reuse_def_const(
        core,
        C_AGREES_AT_0,
        0,
        register_rewrite_theory_sigs,
        mk_agrees_at_0_rhs,
    )?;

    // 5a. `sep_soundness_elim`:
    // `⊢ ∀frag agrees f g. C_IS_SEPARATING_PRED frag agrees ==> frag f ==> frag g ==> agrees f g ==> (f = g)`
    let sep_soundness_elim = admit_or_reuse_thm(core, || {
        let mut a = TheoryArena::new();
        register_rewrite_theory_sigs(&mut a);
        let u = a.ty_u32();
        let b = a.ty_bool();
        let fn_ty = a.ty_fun(u, u);
        let pred_fn = a.ty_fun(fn_ty, b);
        let rel_fn = a.ty_fun(fn_ty, pred_fn);
        let r_b = a.ty_fun(rel_fn, b);
        let sep_ty = a.ty_fun(pred_fn, r_b);

        let vfrag = a.mk_fvar(0, pred_fn);
        let vagrees = a.mk_fvar(1, rel_fn);
        let vf = a.mk_fvar(2, fn_ty);
        let vg = a.mk_fvar(3, fn_ty);

        let h_sep_tm = mk_c2(&mut a, C_IS_SEPARATING_PRED, vfrag, vagrees);
        let h_mf_tm = a.mk_app(vfrag, vf);
        let h_mg_tm = a.mk_app(vfrag, vg);
        let h_ag_tm = mk_app2(&mut a, vagrees, vf, vg);

        let sep_def_concl = {
            let lhs = a.mk_const0(C_IS_SEPARATING_PRED);
            let rhs = mk_is_separating_pred_rhs(&mut a);
            a.mk_eq_typed(sep_ty, lhs, rhs)
        };
        let fn_eq_def_concl = {
            let lhs = a.mk_const0(C_FN_EQ_ALL);
            let rhs = mk_fn_eq_all_rhs(&mut a);
            a.mk_eq_typed(rel_fn, lhs, rhs)
        };
        let fun_ext_schema = {
            let ta = a.ty_var(0);
            let tb = a.ty_var(1);
            let ab = a.ty_fun(ta, tb);
            let f0 = a.mk_fvar(0, ab);
            let g0 = a.mk_fvar(1, ab);
            let x0 = a.mk_fvar(2, ta);
            let fx = a.mk_app(f0, x0);
            let gx = a.mk_app(g0, x0);
            let eq = a.mk_eq_typed(tb, fx, gx);
            let hyp = mk_c_forall(&mut a, 2, ta, eq);
            let f_eq_g = a.mk_eq_typed(ab, f0, g0);
            mk_c_imp(&mut a, hyp, f_eq_g)
        };

        let mut tp = TheoryProof::new(&mut a);
        let h_sep = tp.assume(h_sep_tm);
        let h_mf = tp.assume(h_mf_tm);
        let h_mg = tp.assume(h_mg_tm);
        let h_ag = tp.assume(h_ag_tm);

        let sep_def = tp.ref_thm_concl(is_separating_pred_def, sep_def_concl);
        let sep_unf = tp.unfold_const_app(sep_def, &[vfrag, vagrees]);
        let all_fg = tp.eq_mp(sep_unf, h_sep);
        let body = tp.forall_elim_many(&logic, all_fg, &[vf, vg]);
        let eq_all = tp.mp_many(&logic, body, &[h_mf, h_mg, h_ag]);

        let fe_def = tp.ref_thm_concl(fn_eq_all_def, fn_eq_def_concl);
        let fe_unf = tp.unfold_const_app(fe_def, &[vf, vg]);
        let all_x_eq = tp.eq_mp(fe_unf, eq_all);

        let fext = tp.ref_thm_concl(logic.fun_ext, fun_ext_schema);
        let fext_ty = tp.inst_type(fext, vec![(0, u), (1, u)]);
        let fext_fg = tp.inst_term(fext_ty, vec![(0, fn_ty, vf), (1, fn_ty, vg)]);
        let f_eq_g = tp.mp(&logic, fext_fg, all_x_eq);

        let imp_all = tp.disch_many(&logic, &[h_sep_tm, h_mf_tm, h_mg_tm, h_ag_tm], f_eq_g);
        let goal = tp.forall_intro_many(
            &logic,
            &[(0, pred_fn), (1, rel_fn), (2, fn_ty), (3, fn_ty)],
            imp_all,
        );
        let expected = hash_thm_concl(tp.arena(), goal.concl)?;
        Ok((expected, tp.encode_holb()?))
    })?;

    // 5b. `const_u32_sep_0`: `⊢ C_IS_SEPARATING_PRED C_FRAG_CONST_U32 C_AGREES_AT_0`
    let const_u32_sep_0 = admit_or_reuse_thm(core, || {
        let mut a = TheoryArena::new();
        register_rewrite_theory_sigs(&mut a);
        let u = a.ty_u32();
        let b = a.ty_bool();
        let fn_ty = a.ty_fun(u, u);
        let pred_fn = a.ty_fun(fn_ty, b);
        let rel_fn = a.ty_fun(fn_ty, pred_fn);
        let r_b = a.ty_fun(rel_fn, b);
        let sep_ty = a.ty_fun(pred_fn, r_b);
        let z = a.intern_term(TermKind::U32Lit(0));

        let c_frag = a.mk_const0(C_FRAG_CONST_U32);
        let c_ag0 = a.mk_const0(C_AGREES_AT_0);
        let vf = a.mk_fvar(0, fn_ty);
        let vg = a.mk_fvar(1, fn_ty);
        let vc1 = a.mk_fvar(2, u);
        let vc2 = a.mk_fvar(3, u);
        let vx = a.mk_fvar(4, u);

        let h_mf_tm = a.mk_app(c_frag, vf);
        let h_mg_tm = a.mk_app(c_frag, vg);
        let h_ag_tm = mk_app2(&mut a, c_ag0, vf, vg);

        let frag_def_concl = {
            let rhs = mk_frag_const_u32_rhs(&mut a);
            a.mk_eq_typed(pred_fn, c_frag, rhs)
        };
        let ag0_def_concl = {
            let rhs = mk_agrees_at_0_rhs(&mut a);
            a.mk_eq_typed(rel_fn, c_ag0, rhs)
        };
        let fn_eq_def_concl = {
            let lhs = a.mk_const0(C_FN_EQ_ALL);
            let rhs = mk_fn_eq_all_rhs(&mut a);
            a.mk_eq_typed(rel_fn, lhs, rhs)
        };
        let sep_def_concl = {
            let lhs = a.mk_const0(C_IS_SEPARATING_PRED);
            let rhs = mk_is_separating_pred_rhs(&mut a);
            a.mk_eq_typed(sep_ty, lhs, rhs)
        };

        let h1_tm = {
            let fx = a.mk_app(vf, vx);
            let eq = a.mk_eq_typed(u, fx, vc1);
            mk_c_forall(&mut a, 4, u, eq)
        };
        let h2_tm = {
            let gx = a.mk_app(vg, vx);
            let eq = a.mk_eq_typed(u, gx, vc2);
            mk_c_forall(&mut a, 4, u, eq)
        };

        let mut tp = TheoryProof::new(&mut a);
        let h_mf = tp.assume(h_mf_tm);
        let h_mg = tp.assume(h_mg_tm);
        let h_ag = tp.assume(h_ag_tm);

        let frag_def = tp.ref_thm_concl(frag_const_u32_def, frag_def_concl);
        let unf_f = tp.unfold_const_app(frag_def, &[vf]);
        let ex_f = tp.eq_mp(unf_f, h_mf);
        let unf_g = tp.unfold_const_app(frag_def, &[vg]);
        let ex_g = tp.eq_mp(unf_g, h_mg);

        let ag0_def = tp.ref_thm_concl(agrees_at_0_def, ag0_def_concl);
        let unf_ag = tp.unfold_const_app(ag0_def, &[vf, vg]);
        let f0_eq_g0 = tp.eq_mp(unf_ag, h_ag);

        let a_h1 = tp.assume(h1_tm);
        let a_h2 = tp.assume(h2_tm);
        let f0_eq_c1 = tp.forall_elim(&logic, a_h1, z);
        let g0_eq_c2 = tp.forall_elim(&logic, a_h2, z);
        let c1_eq_f0 = tp.sym(f0_eq_c1);
        let c1_eq_c2 = tp.trans_chain(&[c1_eq_f0, f0_eq_g0, g0_eq_c2]);

        let fx_eq_c1 = tp.forall_elim(&logic, a_h1, vx);
        let gx_eq_c2 = tp.forall_elim(&logic, a_h2, vx);
        let c2_eq_gx = tp.sym(gx_eq_c2);
        let fx_eq_gx = tp.trans_chain(&[fx_eq_c1, c1_eq_c2, c2_eq_gx]);
        let all_x = tp.forall_intro(&logic, 4, u, fx_eq_gx);

        let fe_def = tp.ref_thm_concl(fn_eq_all_def, fn_eq_def_concl);
        let fe_unf = tp.unfold_const_app(fe_def, &[vf, vg]);
        let eq_all_inner = tp.eq_mp_rev(fe_unf, all_x);

        let eq_all_after_g = tp.exists_elim(&logic, ex_g, 3, u, eq_all_inner);
        let eq_all_after_f = tp.exists_elim(&logic, ex_f, 2, u, eq_all_after_g);

        let imp_body = tp.disch_many(&logic, &[h_mf_tm, h_mg_tm, h_ag_tm], eq_all_after_f);
        let all_fg = tp.forall_intro_many(&logic, &[(0, fn_ty), (1, fn_ty)], imp_body);

        let sep_def = tp.ref_thm_concl(is_separating_pred_def, sep_def_concl);
        let sep_unf = tp.unfold_const_app(sep_def, &[c_frag, c_ag0]);
        let goal = tp.eq_mp_rev(sep_unf, all_fg);
        let expected = hash_thm_concl(tp.arena(), goal.concl)?;
        Ok((expected, tp.encode_holb()?))
    })?;

    // 6. Layer 4: Reusable closed-lambda `WASM_STEP` rewrite rules!

    // 6a. `add0_mul1`: `(\x. (x + 0) * 1) = (\x. x)`
    let add0_mul1 = admit_or_reuse_thm(core, || {
        let mut a = TheoryArena::new();
        register_rewrite_theory_sigs(&mut a);
        let u = a.ty_u32();
        let vx = a.mk_fvar(0, u);
        let one = a.intern_term(TermKind::U32Lit(1));
        let mut tp = TheoryProof::new(&mut a);
        let s1 = alu_id_step(&mut tp, SymbolicAluOp::I32Add, vx);
        let r1 = tp.refl(one);
        let c1 = wasm_step_cong(&mut tp, SymbolicAluOp::I32Mul, s1, r1);
        let s2 = alu_id_step(&mut tp, SymbolicAluOp::I32Mul, vx);
        let eq = tp.trans(c1, s2);
        let goal = tp.abs(0, u, eq);
        let expected = hash_thm_concl(tp.arena(), goal.concl)?;
        Ok((expected, tp.encode_holb()?))
    })?;

    // 6b. `shl0_shru0`: `(\x. (x << 0) >>u 0) = (\x. x)`
    let shl0_shru0 = admit_or_reuse_thm(core, || {
        let mut a = TheoryArena::new();
        register_rewrite_theory_sigs(&mut a);
        let u = a.ty_u32();
        let vx = a.mk_fvar(0, u);
        let z = a.intern_term(TermKind::U32Lit(0));
        let mut tp = TheoryProof::new(&mut a);
        let s1 = alu_id_step(&mut tp, SymbolicAluOp::I32Shl, vx);
        let rz = tp.refl(z);
        let c1 = wasm_step_cong(&mut tp, SymbolicAluOp::I32ShrU, s1, rz);
        let s2 = alu_id_step(&mut tp, SymbolicAluOp::I32ShrU, vx);
        let eq = tp.trans(c1, s2);
        let goal = tp.abs(0, u, eq);
        let expected = hash_thm_concl(tp.arena(), goal.concl)?;
        Ok((expected, tp.encode_holb()?))
    })?;

    // 6c. `wrap_identity_5`: `(\x. ((((x + 0) * 1) << 0) >>u 0) + 0) = (\x. x)`
    // Composes `add0_mul1` and `shl0_shru0` via `RefThm`!
    let wrap_identity_5 = admit_or_reuse_thm(core, || {
        let mut a = TheoryArena::new();
        register_rewrite_theory_sigs(&mut a);
        let u = a.ty_u32();
        let vx = a.mk_fvar(0, u);
        let z = a.intern_term(TermKind::U32Lit(0));
        let add0_mul1_l = add0_mul1_lhs().to_closed_lambda(&mut a, &[0])?;
        let id_lam = TheoryAluExpr::var(0).to_closed_lambda(&mut a, &[0])?;
        let shl0_shru0_l = shl0_shru0_lhs().to_closed_lambda(&mut a, &[0])?;

        let mut tp = TheoryProof::new(&mut a);
        let s_am = ref_lambda_eq_apply(&mut tp, add0_mul1, add0_mul1_l, id_lam, vx);
        let rz = tp.refl(z);
        let c_shl = wasm_step_cong(&mut tp, SymbolicAluOp::I32Shl, s_am, rz);
        let c_shru = wasm_step_cong(&mut tp, SymbolicAluOp::I32ShrU, c_shl, rz);
        let s_sh = ref_lambda_eq_apply(&mut tp, shl0_shru0, shl0_shru0_l, id_lam, vx);
        let inner = tp.trans(c_shru, s_sh);
        let c_add = wasm_step_cong(&mut tp, SymbolicAluOp::I32Add, inner, rz);
        let s_add = alu_id_step(&mut tp, SymbolicAluOp::I32Add, vx);
        let eq = tp.trans(c_add, s_add);
        let goal = tp.abs(0, u, eq);
        let expected = hash_thm_concl(tp.arena(), goal.concl)?;
        Ok((expected, tp.encode_holb()?))
    })?;

    // 6d. `zero_noise_elim`: `(\x. ((x - x) ^ (x != x)) | ((x <u x) & (x <u x))) = (\x. 0)`
    let zero_noise_elim = admit_or_reuse_thm(core, || {
        let mut a = TheoryArena::new();
        register_rewrite_theory_sigs(&mut a);
        let u = a.ty_u32();
        let vx = a.mk_fvar(0, u);
        let mut tp = TheoryProof::new(&mut a);
        let s_sub = alu_id_step(&mut tp, SymbolicAluOp::I32Sub, vx);
        let s_ne = alu_id_step(&mut tp, SymbolicAluOp::I32Ne, vx);
        let c_xor = wasm_step_cong(&mut tp, SymbolicAluOp::I32Xor, s_sub, s_ne);
        let ev_xor = alu_eval_step(&mut tp, SymbolicAluOp::I32Xor, 0, 0);
        let left_eq = tp.trans(c_xor, ev_xor);

        let s_lt = alu_id_step(&mut tp, SymbolicAluOp::I32LtU, vx);
        let c_and = wasm_step_cong(&mut tp, SymbolicAluOp::I32And, s_lt, s_lt);
        let ev_and = alu_eval_step(&mut tp, SymbolicAluOp::I32And, 0, 0);
        let right_eq = tp.trans(c_and, ev_and);

        let c_or = wasm_step_cong(&mut tp, SymbolicAluOp::I32Or, left_eq, right_eq);
        let ev_or = alu_eval_step(&mut tp, SymbolicAluOp::I32Or, 0, 0);
        let eq = tp.trans(c_or, ev_or);
        let goal = tp.abs(0, u, eq);
        let expected = hash_thm_concl(tp.arena(), goal.concl)?;
        Ok((expected, tp.encode_holb()?))
    })?;

    // 6e. `one_unit_elim`: `(\x. ((x == x) | (x >=u x)) & ((x <=s x) | (x == x))) = (\x. 1)`
    let one_unit_elim = admit_or_reuse_thm(core, || {
        let mut a = TheoryArena::new();
        register_rewrite_theory_sigs(&mut a);
        let u = a.ty_u32();
        let vx = a.mk_fvar(0, u);
        let mut tp = TheoryProof::new(&mut a);
        let s_eq = alu_id_step(&mut tp, SymbolicAluOp::I32Eq, vx);
        let s_ge = alu_id_step(&mut tp, SymbolicAluOp::I32GeU, vx);
        let c_or1 = wasm_step_cong(&mut tp, SymbolicAluOp::I32Or, s_eq, s_ge);
        let ev_or = alu_eval_step(&mut tp, SymbolicAluOp::I32Or, 1, 1);
        let left_eq = tp.trans(c_or1, ev_or);

        let s_le = alu_id_step(&mut tp, SymbolicAluOp::I32LeS, vx);
        let c_or2 = wasm_step_cong(&mut tp, SymbolicAluOp::I32Or, s_le, s_eq);
        let right_eq = tp.trans(c_or2, ev_or);

        let c_and = wasm_step_cong(&mut tp, SymbolicAluOp::I32And, left_eq, right_eq);
        let ev_and = alu_eval_step(&mut tp, SymbolicAluOp::I32And, 1, 1);
        let eq = tp.trans(c_and, ev_and);
        let goal = tp.abs(0, u, eq);
        let expected = hash_thm_concl(tp.arena(), goal.concl)?;
        Ok((expected, tp.encode_holb()?))
    })?;

    // 6f. `eqz_clean`: `(\x. ((x == 0) + ((x - x) ^ (x != x))) * ((x <=s x) | (x >=u x))) = (\x. eqz(x))`
    let eqz_clean = admit_or_reuse_thm(core, || {
        let mut a = TheoryArena::new();
        register_rewrite_theory_sigs(&mut a);
        let u = a.ty_u32();
        let vx = a.mk_fvar(0, u);
        let z = a.intern_term(TermKind::U32Lit(0));
        let eq0 = mk_wasm_step(&mut a, SymbolicAluOp::I32Eq.opcode_byte(), vx, z);
        let mut tp = TheoryProof::new(&mut a);

        let s_sub = alu_id_step(&mut tp, SymbolicAluOp::I32Sub, vx);
        let s_ne = alu_id_step(&mut tp, SymbolicAluOp::I32Ne, vx);
        let c_xor = wasm_step_cong(&mut tp, SymbolicAluOp::I32Xor, s_sub, s_ne);
        let ev_xor = alu_eval_step(&mut tp, SymbolicAluOp::I32Xor, 0, 0);
        let zero_eq = tp.trans(c_xor, ev_xor);

        let r_eq0 = tp.refl(eq0);
        let c_add = wasm_step_cong(&mut tp, SymbolicAluOp::I32Add, r_eq0, zero_eq);
        let s_add0 = alu_id_step(&mut tp, SymbolicAluOp::I32Add, eq0);
        let sum_eq = tp.trans(c_add, s_add0);

        let s_le = alu_id_step(&mut tp, SymbolicAluOp::I32LeS, vx);
        let s_ge = alu_id_step(&mut tp, SymbolicAluOp::I32GeU, vx);
        let c_or = wasm_step_cong(&mut tp, SymbolicAluOp::I32Or, s_le, s_ge);
        let ev_or = alu_eval_step(&mut tp, SymbolicAluOp::I32Or, 1, 1);
        let one_eq = tp.trans(c_or, ev_or);

        let c_mul = wasm_step_cong(&mut tp, SymbolicAluOp::I32Mul, sum_eq, one_eq);
        let s_mul1 = alu_id_step(&mut tp, SymbolicAluOp::I32Mul, eq0);
        let s_eqz = alu_id_step(&mut tp, SymbolicAluOp::I32Eqz, vx);
        let eq0_to_eqz = tp.sym(s_eqz);
        let eq = tp.trans_chain(&[c_mul, s_mul1, eq0_to_eqz]);
        let goal = tp.abs(0, u, eq);
        let expected = hash_thm_concl(tp.arena(), goal.concl)?;
        Ok((expected, tp.encode_holb()?))
    })?;

    // 7. Layer 3b: Concrete checked membership + probe-agreement theorems for `C_FRAG_CONST_U32`
    let const_zero_mem = admit_or_reuse_thm(core, || {
        let mut a = TheoryArena::new();
        register_rewrite_theory_sigs(&mut a);
        let u = a.ty_u32();
        let b = a.ty_bool();
        let fn_ty = a.ty_fun(u, u);
        let pred_fn = a.ty_fun(fn_ty, b);
        let z = a.intern_term(TermKind::U32Lit(0));
        let vx = a.mk_fvar(0, u);
        let const_z = TheoryAluExpr::constant(0).to_closed_lambda(&mut a, &[0])?;
        let c_frag = a.mk_const0(C_FRAG_CONST_U32);
        let frag_def_concl = {
            let rhs = mk_frag_const_u32_rhs(&mut a);
            a.mk_eq_typed(pred_fn, c_frag, rhs)
        };
        let pred_c = {
            let vc = a.mk_fvar(1, u);
            let fx = a.mk_app(const_z, vx);
            let eq = a.mk_eq_typed(u, fx, vc);
            let all_x = mk_c_forall(&mut a, 0, u, eq);
            mk_lam(&mut a, 1, u, all_x)
        };
        let mut tp = TheoryProof::new(&mut a);
        let b0 = tp.beta(const_z, vx);
        let all_x = tp.forall_intro(&logic, 0, u, b0);
        let ex = tp.exists_intro(&logic, u, pred_c, z, all_x);
        let fdef = tp.ref_thm_concl(frag_const_u32_def, frag_def_concl);
        let unf = tp.unfold_const_app(fdef, &[const_z]);
        let goal = tp.eq_mp_rev(unf, ex);
        let expected = hash_thm_concl(tp.arena(), goal.concl)?;
        Ok((expected, tp.encode_holb()?))
    })?;

    let zero_noise_const_mem = admit_or_reuse_thm(core, || {
        let mut a = TheoryArena::new();
        register_rewrite_theory_sigs(&mut a);
        let u = a.ty_u32();
        let b = a.ty_bool();
        let fn_ty = a.ty_fun(u, u);
        let pred_fn = a.ty_fun(fn_ty, b);
        let z = a.intern_term(TermKind::U32Lit(0));
        let vx = a.mk_fvar(0, u);
        let zn_lam = zero_noise_lhs().to_closed_lambda(&mut a, &[0])?;
        let cz_lam = TheoryAluExpr::constant(0).to_closed_lambda(&mut a, &[0])?;
        let c_frag = a.mk_const0(C_FRAG_CONST_U32);
        let frag_def_concl = {
            let rhs = mk_frag_const_u32_rhs(&mut a);
            a.mk_eq_typed(pred_fn, c_frag, rhs)
        };
        let zn_eq_cz_concl = a.mk_eq_typed(fn_ty, zn_lam, cz_lam);
        let pred_c = {
            let vc = a.mk_fvar(1, u);
            let fx = a.mk_app(zn_lam, vx);
            let eq = a.mk_eq_typed(u, fx, vc);
            let all_x = mk_c_forall(&mut a, 0, u, eq);
            mk_lam(&mut a, 1, u, all_x)
        };
        let mut tp = TheoryProof::new(&mut a);
        let r_eq = tp.ref_thm_concl(zero_noise_elim, zn_eq_cz_concl);
        let rx = tp.refl(vx);
        let app_eq = tp.mk_comb(r_eq, rx);
        let b_cz = tp.beta(cz_lam, vx);
        let zn_x_eq_0 = tp.trans(app_eq, b_cz);
        let all_x = tp.forall_intro(&logic, 0, u, zn_x_eq_0);
        let ex = tp.exists_intro(&logic, u, pred_c, z, all_x);
        let fdef = tp.ref_thm_concl(frag_const_u32_def, frag_def_concl);
        let unf = tp.unfold_const_app(fdef, &[zn_lam]);
        let goal = tp.eq_mp_rev(unf, ex);
        let expected = hash_thm_concl(tp.arena(), goal.concl)?;
        Ok((expected, tp.encode_holb()?))
    })?;

    let zero_noise_agrees_0 = admit_or_reuse_thm(core, || {
        let mut a = TheoryArena::new();
        register_rewrite_theory_sigs(&mut a);
        let u = a.ty_u32();
        let b = a.ty_bool();
        let fn_ty = a.ty_fun(u, u);
        let pred_fn = a.ty_fun(fn_ty, b);
        let rel_fn = a.ty_fun(fn_ty, pred_fn);
        let z = a.intern_term(TermKind::U32Lit(0));
        let zn_lam = zero_noise_lhs().to_closed_lambda(&mut a, &[0])?;
        let cz_lam = TheoryAluExpr::constant(0).to_closed_lambda(&mut a, &[0])?;
        let c_ag0 = a.mk_const0(C_AGREES_AT_0);
        let ag0_def_concl = {
            let rhs = mk_agrees_at_0_rhs(&mut a);
            a.mk_eq_typed(rel_fn, c_ag0, rhs)
        };
        let zn_eq_cz_concl = a.mk_eq_typed(fn_ty, zn_lam, cz_lam);

        let mut tp = TheoryProof::new(&mut a);
        let r_eq = tp.ref_thm_concl(zero_noise_elim, zn_eq_cz_concl);
        let rz = tp.refl(z);
        let f0_eq_g0 = tp.mk_comb(r_eq, rz);
        let adef = tp.ref_thm_concl(agrees_at_0_def, ag0_def_concl);
        let unf = tp.unfold_const_app(adef, &[zn_lam, cz_lam]);
        let goal = tp.eq_mp_rev(unf, f0_eq_g0);
        let expected = hash_thm_concl(tp.arena(), goal.concl)?;
        Ok((expected, tp.encode_holb()?))
    })?;

    // 8. Layer 5: `DefConst` simplification bridge theorems (unfolding ordered `DefConst`s + `RefThm`)
    let w32_wrap_step_eq_id = admit_or_reuse_thm(core, || {
        let mut a = TheoryArena::new();
        register_rewrite_theory_sigs(&mut a);
        let u = a.ty_u32();
        let fn_ty = a.ty_fun(u, u);
        let bin_u = a.ty_fun(u, fn_ty);
        let vx = a.mk_fvar(0, u);
        let z = a.intern_term(TermKind::U32Lit(0));
        let one = a.intern_term(TermKind::U32Lit(1));

        let def_c = |a: &mut TheoryArena, cid: u32, rhs_fn: fn(&mut HolArena) -> TermId, ty: TypeId| {
            let lhs = a.mk_const0(cid);
            let rhs = rhs_fn(a);
            a.mk_eq_typed(ty, lhs, rhs)
        };
        let def_bin = |a: &mut TheoryArena, cid: u32, op: SymbolicAluOp, ty: TypeId| {
            let lhs = a.mk_const0(cid);
            let rhs = mk_w32_binop_rhs(a, op);
            a.mk_eq_typed(ty, lhs, rhs)
        };
        let c_wrap_def = def_c(&mut a, C_W32_WRAP_STEP, mk_w32_wrap_step_rhs, fn_ty);
        let c_add_def = def_bin(&mut a, C_W32_ADD, SymbolicAluOp::I32Add, bin_u);
        let c_mul_def = def_bin(&mut a, C_W32_MUL, SymbolicAluOp::I32Mul, bin_u);
        let c_shl_def = def_bin(&mut a, C_W32_SHL, SymbolicAluOp::I32Shl, bin_u);
        let c_shru_def = def_bin(&mut a, C_W32_SHR_U, SymbolicAluOp::I32ShrU, bin_u);
        let wrap_lam = wrap_identity_5_lhs().to_closed_lambda(&mut a, &[0])?;
        let id_lam = TheoryAluExpr::var(0).to_closed_lambda(&mut a, &[0])?;

        let mut tp = TheoryProof::new(&mut a);
        let d_wrap = tp.ref_thm_concl(w32_wrap_step_def, c_wrap_def);
        let d_add = tp.ref_thm_concl(w32_add_def, c_add_def);
        let d_mul = tp.ref_thm_concl(w32_mul_def, c_mul_def);
        let d_shl = tp.ref_thm_concl(w32_shl_def, c_shl_def);
        let d_shru = tp.ref_thm_concl(w32_shr_u_def, c_shru_def);

        // Unfold `C_W32_WRAP_STEP x` layer-by-layer to raw `WASM_STEP`, then cite `RefThm(wrap_identity_5)`.
        let u0 = tp.unfold_const_app(d_wrap, &[vx]);
        let u1 = tp.unfold_const_app(d_add, &[vx, z]);
        let w1 = tp.arena().dest_eq(u1.concl)?.2;
        let c_mul = tp.arena_mut().mk_const0(C_W32_MUL);
        let r_one = tp.refl(one);
        let a2 = tp.app2_eq(c_mul, u1, r_one);
        let u2 = tp.unfold_const_app(d_mul, &[w1, one]);
        let t2 = tp.trans(a2, u2);
        let w2 = tp.arena().dest_eq(t2.concl)?.2;

        let c_shl = tp.arena_mut().mk_const0(C_W32_SHL);
        let r_z = tp.refl(z);
        let a3 = tp.app2_eq(c_shl, t2, r_z);
        let u3 = tp.unfold_const_app(d_shl, &[w2, z]);
        let t3 = tp.trans(a3, u3);
        let w3 = tp.arena().dest_eq(t3.concl)?.2;

        let c_shru = tp.arena_mut().mk_const0(C_W32_SHR_U);
        let a4 = tp.app2_eq(c_shru, t3, r_z);
        let u4 = tp.unfold_const_app(d_shru, &[w3, z]);
        let t4 = tp.trans(a4, u4);
        let w4 = tp.arena().dest_eq(t4.concl)?.2;

        let c_add = tp.arena_mut().mk_const0(C_W32_ADD);
        let a5 = tp.app2_eq(c_add, t4, r_z);
        let u5 = tp.unfold_const_app(d_add, &[w4, z]);
        let t5 = tp.trans(a5, u5);

        let unfolded_all = tp.trans(u0, t5);
        let th_wrap = ref_lambda_eq_apply(&mut tp, wrap_identity_5, wrap_lam, id_lam, vx);
        let x_eq = tp.trans(unfolded_all, th_wrap);
        let lam_eq = tp.abs(0, u, x_eq);
        // Eta on `C_W32_WRAP_STEP`: `(\x. C_W32_WRAP_STEP x) = C_W32_WRAP_STEP`
        let eta_schema = {
            let ta = tp.arena_mut().ty_var(0);
            let tb = tp.arena_mut().ty_var(1);
            let ab = tp.arena_mut().ty_fun(ta, tb);
            let f0 = tp.arena_mut().mk_fvar(0, ab);
            let b0 = tp.arena_mut().mk_bvar(0, ta);
            let fx = tp.arena_mut().mk_app(f0, b0);
            let lhs = tp.arena_mut().mk_abs(ta, fx);
            tp.arena_mut().mk_eq_typed(ab, lhs, f0)
        };
        let eta = tp.foundational_axiom(FoundationalAxiomKind::HolEta, eta_schema);
        let eta_ty = tp.inst_type(eta, vec![(0, u), (1, u)]);
        let c_wrap = tp.arena_mut().mk_const0(C_W32_WRAP_STEP);
        let eta_wrap = tp.inst_term(eta_ty, vec![(0, fn_ty, c_wrap)]);
        let eta_s = tp.sym(eta_wrap);
        let goal = tp.trans(eta_s, lam_eq);
        let expected = hash_thm_concl(tp.arena(), goal.concl)?;
        Ok((expected, tp.encode_holb()?))
    })?;

    let w32_zero_noise_eq_zero = admit_or_reuse_thm(core, || {
        let mut a = TheoryArena::new();
        register_rewrite_theory_sigs(&mut a);
        let u = a.ty_u32();
        let fn_ty = a.ty_fun(u, u);
        let bin_u = a.ty_fun(u, fn_ty);
        let vx = a.mk_fvar(0, u);

        let def_c = |a: &mut TheoryArena, cid: u32, rhs_fn: fn(&mut HolArena) -> TermId, ty: TypeId| {
            let lhs = a.mk_const0(cid);
            let rhs = rhs_fn(a);
            a.mk_eq_typed(ty, lhs, rhs)
        };
        let def_bin = |a: &mut TheoryArena, cid: u32, op: SymbolicAluOp, ty: TypeId| {
            let lhs = a.mk_const0(cid);
            let rhs = mk_w32_binop_rhs(a, op);
            a.mk_eq_typed(ty, lhs, rhs)
        };
        let c_zn_def = def_c(&mut a, C_W32_ZERO_NOISE, mk_w32_zero_noise_rhs, fn_ty);
        let c_sub_def = def_bin(&mut a, C_W32_SUB, SymbolicAluOp::I32Sub, bin_u);
        let c_ne_def = def_bin(&mut a, C_W32_NE, SymbolicAluOp::I32Ne, bin_u);
        let c_xor_def = def_bin(&mut a, C_W32_XOR, SymbolicAluOp::I32Xor, bin_u);
        let c_lt_def = def_bin(&mut a, C_W32_LT_U, SymbolicAluOp::I32LtU, bin_u);
        let c_and_def = def_bin(&mut a, C_W32_AND, SymbolicAluOp::I32And, bin_u);
        let c_or_def = def_bin(&mut a, C_W32_OR, SymbolicAluOp::I32Or, bin_u);
        let zn_lam = zero_noise_lhs().to_closed_lambda(&mut a, &[0])?;
        let z_lam = TheoryAluExpr::constant(0).to_closed_lambda(&mut a, &[0])?;

        let mut tp = TheoryProof::new(&mut a);
        let d_zn = tp.ref_thm_concl(w32_zero_noise_def, c_zn_def);
        let d_sub = tp.ref_thm_concl(w32_sub_def, c_sub_def);
        let d_ne = tp.ref_thm_concl(w32_ne_def, c_ne_def);
        let d_xor = tp.ref_thm_concl(w32_xor_def, c_xor_def);
        let d_lt = tp.ref_thm_concl(w32_lt_u_def, c_lt_def);
        let d_and = tp.ref_thm_concl(w32_and_def, c_and_def);
        let d_or = tp.ref_thm_concl(w32_or_def, c_or_def);

        let u0 = tp.unfold_const_app(d_zn, &[vx]);
        let u_sub = tp.unfold_const_app(d_sub, &[vx, vx]);
        let w_sub = tp.arena().dest_eq(u_sub.concl)?.2;
        let u_ne = tp.unfold_const_app(d_ne, &[vx, vx]);
        let w_ne = tp.arena().dest_eq(u_ne.concl)?.2;
        let c_xor = tp.arena_mut().mk_const0(C_W32_XOR);
        let a_xor = tp.app2_eq(c_xor, u_sub, u_ne);
        let u_xor = tp.unfold_const_app(d_xor, &[w_sub, w_ne]);
        let t_left = tp.trans(a_xor, u_xor);
        let w_left = tp.arena().dest_eq(t_left.concl)?.2;

        let u_lt = tp.unfold_const_app(d_lt, &[vx, vx]);
        let w_lt = tp.arena().dest_eq(u_lt.concl)?.2;
        let c_and = tp.arena_mut().mk_const0(C_W32_AND);
        let a_and = tp.app2_eq(c_and, u_lt, u_lt);
        let u_and = tp.unfold_const_app(d_and, &[w_lt, w_lt]);
        let t_right = tp.trans(a_and, u_and);
        let w_right = tp.arena().dest_eq(t_right.concl)?.2;

        let c_or = tp.arena_mut().mk_const0(C_W32_OR);
        let a_or = tp.app2_eq(c_or, t_left, t_right);
        let u_or = tp.unfold_const_app(d_or, &[w_left, w_right]);
        let t_or = tp.trans(a_or, u_or);

        let unfolded_all = tp.trans(u0, t_or);
        let th_zn = ref_lambda_eq_apply(&mut tp, zero_noise_elim, zn_lam, z_lam, vx);
        let x_eq = tp.trans(unfolded_all, th_zn);
        let lam_eq = tp.abs(0, u, x_eq);
        let eta_schema = {
            let ta = tp.arena_mut().ty_var(0);
            let tb = tp.arena_mut().ty_var(1);
            let ab = tp.arena_mut().ty_fun(ta, tb);
            let f0 = tp.arena_mut().mk_fvar(0, ab);
            let b0 = tp.arena_mut().mk_bvar(0, ta);
            let fx = tp.arena_mut().mk_app(f0, b0);
            let lhs = tp.arena_mut().mk_abs(ta, fx);
            tp.arena_mut().mk_eq_typed(ab, lhs, f0)
        };
        let eta = tp.foundational_axiom(FoundationalAxiomKind::HolEta, eta_schema);
        let eta_ty = tp.inst_type(eta, vec![(0, u), (1, u)]);
        let c_zn = tp.arena_mut().mk_const0(C_W32_ZERO_NOISE);
        let eta_zn = tp.inst_term(eta_ty, vec![(0, fn_ty, c_zn)]);
        let eta_s = tp.sym(eta_zn);
        let goal = tp.trans(eta_s, lam_eq);
        let expected = hash_thm_concl(tp.arena(), goal.concl)?;
        Ok((expected, tp.encode_holb()?))
    })?;

    let w32_one_unit_eq_one = admit_or_reuse_thm(core, || {
        let mut a = TheoryArena::new();
        register_rewrite_theory_sigs(&mut a);
        let u = a.ty_u32();
        let fn_ty = a.ty_fun(u, u);
        let bin_u = a.ty_fun(u, fn_ty);
        let vx = a.mk_fvar(0, u);

        let def_c = |a: &mut TheoryArena, cid: u32, rhs_fn: fn(&mut HolArena) -> TermId, ty: TypeId| {
            let lhs = a.mk_const0(cid);
            let rhs = rhs_fn(a);
            a.mk_eq_typed(ty, lhs, rhs)
        };
        let def_bin = |a: &mut TheoryArena, cid: u32, op: SymbolicAluOp, ty: TypeId| {
            let lhs = a.mk_const0(cid);
            let rhs = mk_w32_binop_rhs(a, op);
            a.mk_eq_typed(ty, lhs, rhs)
        };
        let c_ou_def = def_c(&mut a, C_W32_ONE_UNIT, mk_w32_one_unit_rhs, fn_ty);
        let c_eq_def = def_bin(&mut a, C_W32_EQ, SymbolicAluOp::I32Eq, bin_u);
        let c_ge_def = def_bin(&mut a, C_W32_GE_U, SymbolicAluOp::I32GeU, bin_u);
        let c_le_def = def_bin(&mut a, C_W32_LE_S, SymbolicAluOp::I32LeS, bin_u);
        let c_or_def = def_bin(&mut a, C_W32_OR, SymbolicAluOp::I32Or, bin_u);
        let c_and_def = def_bin(&mut a, C_W32_AND, SymbolicAluOp::I32And, bin_u);
        let ou_lam = one_unit_lhs().to_closed_lambda(&mut a, &[0])?;
        let one_lam = TheoryAluExpr::constant(1).to_closed_lambda(&mut a, &[0])?;

        let mut tp = TheoryProof::new(&mut a);
        let d_ou = tp.ref_thm_concl(w32_one_unit_def, c_ou_def);
        let d_eq = tp.ref_thm_concl(w32_eq_def, c_eq_def);
        let d_ge = tp.ref_thm_concl(w32_ge_u_def, c_ge_def);
        let d_le = tp.ref_thm_concl(w32_le_s_def, c_le_def);
        let d_or = tp.ref_thm_concl(w32_or_def, c_or_def);
        let d_and = tp.ref_thm_concl(w32_and_def, c_and_def);

        let u0 = tp.unfold_const_app(d_ou, &[vx]);
        let u_eq = tp.unfold_const_app(d_eq, &[vx, vx]);
        let w_eq = tp.arena().dest_eq(u_eq.concl)?.2;
        let u_ge = tp.unfold_const_app(d_ge, &[vx, vx]);
        let w_ge = tp.arena().dest_eq(u_ge.concl)?.2;
        let c_or = tp.arena_mut().mk_const0(C_W32_OR);
        let a_or1 = tp.app2_eq(c_or, u_eq, u_ge);
        let u_or1 = tp.unfold_const_app(d_or, &[w_eq, w_ge]);
        let t_left = tp.trans(a_or1, u_or1);
        let w_left = tp.arena().dest_eq(t_left.concl)?.2;

        let u_le = tp.unfold_const_app(d_le, &[vx, vx]);
        let w_le = tp.arena().dest_eq(u_le.concl)?.2;
        let a_or2 = tp.app2_eq(c_or, u_le, u_eq);
        let u_or2 = tp.unfold_const_app(d_or, &[w_le, w_eq]);
        let t_right = tp.trans(a_or2, u_or2);
        let w_right = tp.arena().dest_eq(t_right.concl)?.2;

        let c_and = tp.arena_mut().mk_const0(C_W32_AND);
        let a_and = tp.app2_eq(c_and, t_left, t_right);
        let u_and = tp.unfold_const_app(d_and, &[w_left, w_right]);
        let t_and = tp.trans(a_and, u_and);

        let unfolded_all = tp.trans(u0, t_and);
        let th_ou = ref_lambda_eq_apply(&mut tp, one_unit_elim, ou_lam, one_lam, vx);
        let x_eq = tp.trans(unfolded_all, th_ou);
        let lam_eq = tp.abs(0, u, x_eq);
        let eta_schema = {
            let ta = tp.arena_mut().ty_var(0);
            let tb = tp.arena_mut().ty_var(1);
            let ab = tp.arena_mut().ty_fun(ta, tb);
            let f0 = tp.arena_mut().mk_fvar(0, ab);
            let b0 = tp.arena_mut().mk_bvar(0, ta);
            let fx = tp.arena_mut().mk_app(f0, b0);
            let lhs = tp.arena_mut().mk_abs(ta, fx);
            tp.arena_mut().mk_eq_typed(ab, lhs, f0)
        };
        let eta = tp.foundational_axiom(FoundationalAxiomKind::HolEta, eta_schema);
        let eta_ty = tp.inst_type(eta, vec![(0, u), (1, u)]);
        let c_ou = tp.arena_mut().mk_const0(C_W32_ONE_UNIT);
        let eta_ou = tp.inst_term(eta_ty, vec![(0, fn_ty, c_ou)]);
        let eta_s = tp.sym(eta_ou);
        let goal = tp.trans(eta_s, lam_eq);
        let expected = hash_thm_concl(tp.arena(), goal.concl)?;
        Ok((expected, tp.encode_holb()?))
    })?;

    Ok(RewriteTheoryHashes {
        logic,
        u32_fn_pred_def,
        u32_endomap_bij,
        w32_add_def,
        w32_sub_def,
        w32_mul_def,
        w32_and_def,
        w32_or_def,
        w32_xor_def,
        w32_shl_def,
        w32_shr_u_def,
        w32_eq_def,
        w32_ne_def,
        w32_lt_u_def,
        w32_le_s_def,
        w32_ge_u_def,
        w32_eqz_def,
        w32_wrap_step_def,
        w32_zero_noise_def,
        w32_one_unit_def,
        fn_eq_all_def,
        is_separating_pred_def,
        frag_const_u32_def,
        agrees_at_0_def,
        sep_soundness_elim,
        const_u32_sep_0,
        const_zero_mem,
        zero_noise_const_mem,
        zero_noise_agrees_0,
        add0_mul1,
        shl0_shru0,
        wrap_identity_5,
        zero_noise_elim,
        one_unit_elim,
        eqz_clean,
        w32_wrap_step_eq_id,
        w32_zero_noise_eq_zero,
        w32_one_unit_eq_one,
    })
}

/// Builds the ordered dependency manifest for the built-in PR-19 rewrite theory package.
pub fn builtin_rewrite_theory_manifest() -> Vec<TheoryProposalItem> {
    let mk_def = |id: &str, const_id: u32, deps: &[&str]| TheoryProposalItem {
        id: id.to_owned(),
        kind: TheoryProposalKind::DefConst {
            const_id,
            ty_arity: 0,
        },
        depends_on: deps.iter().map(|s| (*s).to_owned()).collect(),
        side_conditions: Vec::new(),
        proof_holb: None,
        unproved_checker: None,
    };
    let mk_thm = |id: &str, deps: &[&str]| TheoryProposalItem {
        id: id.to_owned(),
        kind: TheoryProposalKind::RewriteTheorem,
        depends_on: deps.iter().map(|s| (*s).to_owned()).collect(),
        side_conditions: Vec::new(),
        proof_holb: None,
        unproved_checker: None,
    };
    vec![
        mk_def("u32_fn_pred", C_U32_FN_PRED, &[]),
        mk_thm("u32_fn_pred_witness", &["u32_fn_pred"]),
        TheoryProposalItem {
            id: "u32_endomap_ty".to_owned(),
            kind: TheoryProposalKind::DefType {
                ty_id: TY_U32_ENDOMAP,
                ty_arity: 0,
                abs_id: C_ABS_U32_ENDOMAP,
                rep_id: C_REP_U32_ENDOMAP,
                witness_item: Some("u32_fn_pred_witness".to_owned()),
            },
            depends_on: vec!["u32_fn_pred".to_owned(), "u32_fn_pred_witness".to_owned()],
            side_conditions: Vec::new(),
            proof_holb: None,
            unproved_checker: None,
        },
        mk_def("w32_add", C_W32_ADD, &[]),
        mk_def("w32_sub", C_W32_SUB, &[]),
        mk_def("w32_mul", C_W32_MUL, &[]),
        mk_def("w32_and", C_W32_AND, &[]),
        mk_def("w32_or", C_W32_OR, &[]),
        mk_def("w32_xor", C_W32_XOR, &[]),
        mk_def("w32_shl", C_W32_SHL, &[]),
        mk_def("w32_shr_u", C_W32_SHR_U, &[]),
        mk_def("w32_eq", C_W32_EQ, &[]),
        mk_def("w32_ne", C_W32_NE, &[]),
        mk_def("w32_lt_u", C_W32_LT_U, &[]),
        mk_def("w32_le_s", C_W32_LE_S, &[]),
        mk_def("w32_ge_u", C_W32_GE_U, &[]),
        mk_def("w32_eqz", C_W32_EQZ, &[]),
        mk_def(
            "w32_wrap_step",
            C_W32_WRAP_STEP,
            &["w32_add", "w32_mul", "w32_shl", "w32_shr_u"],
        ),
        mk_def(
            "w32_zero_noise",
            C_W32_ZERO_NOISE,
            &["w32_sub", "w32_ne", "w32_xor", "w32_lt_u", "w32_and", "w32_or"],
        ),
        mk_def(
            "w32_one_unit",
            C_W32_ONE_UNIT,
            &["w32_eq", "w32_ge_u", "w32_le_s", "w32_or", "w32_and"],
        ),
        mk_def("fn_eq_all", C_FN_EQ_ALL, &[]),
        mk_def("is_separating_pred", C_IS_SEPARATING_PRED, &["fn_eq_all"]),
        mk_def("frag_const_u32", C_FRAG_CONST_U32, &[]),
        mk_def("agrees_at_0", C_AGREES_AT_0, &[]),
        TheoryProposalItem {
            id: "sep_soundness_elim".to_owned(),
            kind: TheoryProposalKind::SeparationTheorem {
                domain_id: "u32_generic_sep".to_owned(),
            },
            depends_on: vec!["is_separating_pred".to_owned(), "fn_eq_all".to_owned()],
            side_conditions: Vec::new(),
            proof_holb: None,
            unproved_checker: None,
        },
        TheoryProposalItem {
            id: "const_u32_sep_0".to_owned(),
            kind: TheoryProposalKind::SeparationTheorem {
                domain_id: "u32_const_at_0".to_owned(),
            },
            depends_on: vec![
                "is_separating_pred".to_owned(),
                "frag_const_u32".to_owned(),
                "agrees_at_0".to_owned(),
                "fn_eq_all".to_owned(),
            ],
            side_conditions: Vec::new(),
            proof_holb: None,
            unproved_checker: None,
        },
        mk_thm("add0_mul1", &[]),
        mk_thm("shl0_shru0", &[]),
        mk_thm("wrap_identity_5", &["add0_mul1", "shl0_shru0"]),
        mk_thm("zero_noise_elim", &[]),
        mk_thm("one_unit_elim", &[]),
        mk_thm("eqz_clean", &[]),
        mk_thm("w32_wrap_step_eq_id", &["w32_wrap_step", "wrap_identity_5"]),
        mk_thm(
            "w32_zero_noise_eq_zero",
            &["w32_zero_noise", "zero_noise_elim"],
        ),
        mk_thm("w32_one_unit_eq_one", &["w32_one_unit", "one_unit_elim"]),
    ]
}

// ============================================================================
// Checked Separating-Set Probe Equivalence Certification (`certify_probe_equivalence`)
// ============================================================================

/// Certifies `⊢ lhs_fn = rhs_fn` inside `holw-core` via finite probe agreement ONLY WHEN:
/// 1. No unproved Wasm checker verdict is offered as logical authority,
/// 2. The probe set meets the declared domain's exact size,
/// 3. `separation_thm` is admitted in `Core`, closed, axiom-clean, and matches the exact
///    expected `C_IS_SEPARATING_PRED <frag> <agrees>` hash for the declared domain,
/// 4. `lhs_membership_thm` is admitted in `Core`, closed, axiom-clean, and matches `⊢ <frag> <lhs>`,
/// 5. `rhs_membership_thm` is admitted in `Core`, closed, axiom-clean, and matches `⊢ <frag> <rhs>`,
/// 6. `probe_agreement_thm` is admitted in `Core`, closed, axiom-clean, and matches `⊢ <agrees> <lhs> <rhs>`.
pub fn certify_probe_equivalence(
    core: &mut Core,
    h: &RewriteTheoryHashes,
    frag_const_id: u32,
    agrees_const_id: u32,
    lhs_expr: &TheoryAluExpr,
    rhs_expr: &TheoryAluExpr,
    req: &SeparatingProbeCertRequest,
) -> Result<CertifiedProbeEquivalence, TheoryRejection> {
    if let Some(claim) = &req.unproved_checker {
        let _ = reject_unproved_wasm_checker_verdict(claim)?;
    }

    if req.probes_used.len() < req.required_probe_count {
        return Err(TheoryRejection::UndersizedProbeSet {
            domain: req.declared_domain.clone(),
            provided: req.probes_used.len(),
            required: req.required_probe_count,
        });
    }

    let sep_hash = req.separation_thm.ok_or_else(|| {
        TheoryRejection::MissingSeparationTheorem {
            declared_domain: req.declared_domain.clone(),
        }
    })?;
    let lhs_mem_hash = req.lhs_membership_thm.ok_or_else(|| {
        TheoryRejection::MissingLhsMembershipProof {
            fragment: req.fragment_name.clone(),
        }
    })?;
    let rhs_mem_hash = req.rhs_membership_thm.ok_or_else(|| {
        TheoryRejection::MissingRhsMembershipProof {
            fragment: req.fragment_name.clone(),
        }
    })?;
    let ag_hash = req
        .probe_agreement_thm
        .ok_or(TheoryRejection::MissingProbeAgreementProof)?;

    // Build expected canonical hashes for all 4 required premises.
    let (expected_sep, expected_lhs_mem, expected_rhs_mem, expected_ag) = {
        let mut a = TheoryArena::new();
        register_rewrite_theory_sigs(&mut a);
        let c_frag = a.mk_const0(frag_const_id);
        let c_ag = a.mk_const0(agrees_const_id);
        let lhs_lam = lhs_expr
            .to_closed_lambda(&mut a, &[0])
            .map_err(|e| TheoryRejection::CoreError(format!("lhs lambda: {e:?}")))?;
        let rhs_lam = rhs_expr
            .to_closed_lambda(&mut a, &[0])
            .map_err(|e| TheoryRejection::CoreError(format!("rhs lambda: {e:?}")))?;

        let sep_tm = mk_c2(&mut a, C_IS_SEPARATING_PRED, c_frag, c_ag);
        let lhs_mem_tm = a.mk_app(c_frag, lhs_lam);
        let rhs_mem_tm = a.mk_app(c_frag, rhs_lam);
        let ag_tm = mk_app2(&mut a, c_ag, lhs_lam, rhs_lam);
        (
            hash_thm_concl(&a, sep_tm)
                .map_err(|e| TheoryRejection::CoreError(format!("hash sep: {e:?}")))?,
            hash_thm_concl(&a, lhs_mem_tm)
                .map_err(|e| TheoryRejection::CoreError(format!("hash lhs mem: {e:?}")))?,
            hash_thm_concl(&a, rhs_mem_tm)
                .map_err(|e| TheoryRejection::CoreError(format!("hash rhs mem: {e:?}")))?,
            hash_thm_concl(&a, ag_tm)
                .map_err(|e| TheoryRejection::CoreError(format!("hash ag: {e:?}")))?,
        )
    };

    // Check separation theorem exists, is closed, axiom-clean, and matches exact declared domain.
    verify_admitted_premise(core, sep_hash, &req.declared_domain)?;
    if sep_hash != expected_sep {
        return Err(TheoryRejection::SeparationDomainMismatch {
            declared_domain: req.declared_domain.clone(),
            expected_hash: expected_sep,
            actual_hash: sep_hash,
        });
    }

    // Check BOTH membership proofs exist, are closed, axiom-clean, and match exact targets.
    verify_admitted_premise(core, lhs_mem_hash, "lhs_membership")?;
    if lhs_mem_hash != expected_lhs_mem {
        return Err(TheoryRejection::MembershipHashMismatch {
            side: "lhs",
            expected_hash: expected_lhs_mem,
            actual_hash: lhs_mem_hash,
        });
    }
    verify_admitted_premise(core, rhs_mem_hash, "rhs_membership")?;
    if rhs_mem_hash != expected_rhs_mem {
        return Err(TheoryRejection::MembershipHashMismatch {
            side: "rhs",
            expected_hash: expected_rhs_mem,
            actual_hash: rhs_mem_hash,
        });
    }

    // Check probe-agreement proof exists, is closed, axiom-clean, and matches exact targets.
    verify_admitted_premise(core, ag_hash, "probe_agreement")?;
    if ag_hash != expected_ag {
        return Err(TheoryRejection::ProbeAgreementHashMismatch {
            expected_hash: expected_ag,
            actual_hash: ag_hash,
        });
    }

    // Instantiate `sep_soundness_elim` via `RefThm` to derive `⊢ lhs_lam = rhs_lam` in HOL-W!
    let mut a = TheoryArena::new();
    register_rewrite_theory_sigs(&mut a);
    let u = a.ty_u32();
    let b = a.ty_bool();
    let fn_ty = a.ty_fun(u, u);
    let pred_fn = a.ty_fun(fn_ty, b);
    let rel_fn = a.ty_fun(fn_ty, pred_fn);
    let c_frag = a.mk_const0(frag_const_id);
    let c_ag = a.mk_const0(agrees_const_id);
    let lhs_lam = lhs_expr
        .to_closed_lambda(&mut a, &[0])
        .map_err(|e| TheoryRejection::CoreError(format!("lhs lambda: {e:?}")))?;
    let rhs_lam = rhs_expr
        .to_closed_lambda(&mut a, &[0])
        .map_err(|e| TheoryRejection::CoreError(format!("rhs lambda: {e:?}")))?;

    let elim_concl = {
        let vfrag = a.mk_fvar(0, pred_fn);
        let vag = a.mk_fvar(1, rel_fn);
        let vf = a.mk_fvar(2, fn_ty);
        let vg = a.mk_fvar(3, fn_ty);
        let h1 = mk_c2(&mut a, C_IS_SEPARATING_PRED, vfrag, vag);
        let h2 = a.mk_app(vfrag, vf);
        let h3 = a.mk_app(vfrag, vg);
        let h4 = mk_app2(&mut a, vag, vf, vg);
        let eq = a.mk_eq_typed(fn_ty, vf, vg);
        let i4 = mk_c_imp(&mut a, h4, eq);
        let i3 = mk_c_imp(&mut a, h3, i4);
        let i2 = mk_c_imp(&mut a, h2, i3);
        let i1 = mk_c_imp(&mut a, h1, i2);
        let a3 = mk_c_forall(&mut a, 3, fn_ty, i1);
        let a2 = mk_c_forall(&mut a, 2, fn_ty, a3);
        let a1 = mk_c_forall(&mut a, 1, rel_fn, a2);
        mk_c_forall(&mut a, 0, pred_fn, a1)
    };
    let sep_tm = mk_c2(&mut a, C_IS_SEPARATING_PRED, c_frag, c_ag);
    let lhs_mem_tm = a.mk_app(c_frag, lhs_lam);
    let rhs_mem_tm = a.mk_app(c_frag, rhs_lam);
    let ag_tm = mk_app2(&mut a, c_ag, lhs_lam, rhs_lam);

    let mut tp = TheoryProof::new(&mut a);
    let r_elim = tp.ref_thm_concl(h.sep_soundness_elim, elim_concl);
    let r_sep = tp.ref_thm_concl(sep_hash, sep_tm);
    let r_lm = tp.ref_thm_concl(lhs_mem_hash, lhs_mem_tm);
    let r_rm = tp.ref_thm_concl(rhs_mem_hash, rhs_mem_tm);
    let r_ag = tp.ref_thm_concl(ag_hash, ag_tm);

    let inst = tp.forall_elim_many(&h.logic, r_elim, &[c_frag, c_ag, lhs_lam, rhs_lam]);
    let goal = tp.mp_many(&h.logic, inst, &[r_sep, r_lm, r_rm, r_ag]);
    let expected_goal = hash_thm_concl(tp.arena(), goal.concl)
        .map_err(|e| TheoryRejection::CoreError(format!("hash goal: {e:?}")))?;
    let proof_op_count = tp.ops().len();
    let holb = tp
        .encode_holb()
        .map_err(|e| TheoryRejection::CoreError(format!("encode holb: {e:?}")))?;
    let holb_bytes = holb.len();

    // Reuse existing ledger entry if already admitted, otherwise admit cleanly.
    if let Some(existing) = core
        .entries_by_thm(&expected_goal)
        .into_iter()
        .find(|e| e.relationship == Relationship::Theorem)
        .cloned()
    {
        return Ok(CertifiedProbeEquivalence {
            thm_hash: existing.thm_hash,
            used_thms: existing.used_thms,
            proof_op_count: 0,
            holb_bytes: 0,
        });
    }

    let entry = core
        .admit(&holb, Relationship::Theorem)
        .map_err(|e| TheoryRejection::CoreError(e.to_string()))?;
    Ok(CertifiedProbeEquivalence {
        thm_hash: entry.thm_hash,
        used_thms: entry.used_thms,
        proof_op_count,
        holb_bytes,
    })
}

fn verify_admitted_premise(core: &Core, hash: Hash, label: &str) -> Result<(), TheoryRejection> {
    let Some(thm) = core.kernel().get_thm(&hash) else {
        return Err(TheoryRejection::CoreError(format!(
            "premise `{label}` theorem hash not admitted in Core"
        )));
    };
    if !thm.hyps.is_empty() {
        return Err(TheoryRejection::OpenHypotheses {
            item: label.to_owned(),
        });
    }
    let bad = thm.used_axioms.0 & !ALLOWED_FOUNDATIONAL_AXIOMS;
    if bad != 0 {
        return Err(TheoryRejection::ForbiddenAxioms {
            item: label.to_owned(),
            forbidden_bits: bad,
        });
    }
    Ok(())
}

/// Helper building an open-hypothesis `.holb` proof (`Assume(p)` with no discharge),
/// useful for negative-control testing.
pub fn build_open_hypothesis_holb() -> Result<Vec<u8>, HolError> {
    let mut arena = HolArena::new();
    let b = arena.ty_bool();
    let p = arena.mk_fvar(0, b);
    let mut pb = ProofBuilder::new(&mut arena);
    pb.assume(p);
    pb.encode_holb()
}

/// Checks whether a `BTreeSet` of constant/type IDs used by `rewrites.rs` stays strictly
/// inside its dedicated `0x3004_0000..=0x3004_00FF` block.
pub fn rewrite_theory_id_block() -> BTreeSet<u32> {
    [
        C_U32_FN_PRED,
        TY_U32_ENDOMAP,
        C_ABS_U32_ENDOMAP,
        C_REP_U32_ENDOMAP,
        C_W32_ADD,
        C_W32_SUB,
        C_W32_MUL,
        C_W32_AND,
        C_W32_OR,
        C_W32_XOR,
        C_W32_SHL,
        C_W32_SHR_U,
        C_W32_EQ,
        C_W32_NE,
        C_W32_LT_U,
        C_W32_LE_S,
        C_W32_GE_U,
        C_W32_EQZ,
        C_W32_WRAP_STEP,
        C_W32_ZERO_NOISE,
        C_W32_ONE_UNIT,
        C_FN_EQ_ALL,
        C_IS_SEPARATING_PRED,
        C_FRAG_CONST_U32,
        C_AGREES_AT_0,
    ]
    .into_iter()
    .collect()
}

#[cfg(test)]
mod tests {
    use std::fs;
    use std::path::PathBuf;
    use std::sync::atomic::{AtomicU64, Ordering};

    use holw_core::core::Core;
    use holw_core::hol::HolArena;
    use holw_core::relation::ALLOWED_FOUNDATIONAL_AXIOMS;
    use holw_sdk::detwasm::{eval_module_bytes, parse_det_wasm, Val, VmOutcome};
    use holw_sdk::{ProofBuilder, WasmBuilder};

    use super::{
        admit_rewrite_theory_package, admit_theory_package_proposal, build_open_hypothesis_holb,
        certify_probe_equivalence, discover_admitted_rewrite_rules, eval_falling_product_33,
        eval_falling_product_34, eval_indicator_eq_34, falling_product_33_expr,
        indicator_eq_34_expr, probe_candidate_pair, reject_if_lean_only_theorem,
        reject_unproved_wasm_checker_verdict, rewrite_theory_id_block,
        validate_and_order_theory_package, zero_noise_lhs, ProbeOutcome, ProposalBudget,
        SeparatingProbeCertRequest, SideCondition, TheoremPortStatus, TheoryAluExpr,
        TheoryProposalItem, TheoryProposalKind, TheoryRejection, UnprovedCheckerClaim,
        C_AGREES_AT_0, C_FRAG_CONST_U32, POLY_MOD_2_32_SEPARATING_PROBES, PR10_LEAN_ONLY_THEOREMS,
        UNDERSIZED_33_PROBES,
    };

    static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

    fn temp_cas(tag: &str) -> PathBuf {
        let n = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "wrela_theories_pr19_{tag}_{}_{n}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        dir
    }

    fn emit_always_one_checker_wasm() -> Vec<u8> {
        let mut wb = WasmBuilder::with_export("check");
        wb.i32_const(1);
        wb.finish_narrow_verified().expect("valid narrow wasm")
    }

    #[test]
    fn admit_rewrite_theory_package_replays_cleanly_and_supports_checked_probe_certification() {
        let dir = temp_cas("admit_and_replay");
        let mut core = Core::open(&dir).expect("open cas");
        let h = admit_rewrite_theory_package(&mut core).expect("admit rewrite theory package");

        // All IDs stay strictly in 0x3004_0000..=0x3004_00FF.
        for id in rewrite_theory_id_block() {
            assert!((0x3004_0000..=0x3004_00FF).contains(&id));
        }

        // Every admitted entry uses only foundational axioms and has zero open hypotheses.
        for e in core.entries() {
            assert_eq!(e.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS, 0);
            let thm = core.kernel().get_thm(&e.thm_hash).expect("thm");
            assert!(thm.hyps.is_empty());
        }

        // Idempotent re-admission appends zero entries.
        let before = core.entries().len();
        let h2 = admit_rewrite_theory_package(&mut core).expect("idempotent re-admit");
        assert_eq!(h, h2);
        assert_eq!(core.entries().len(), before);

        // Discovery from read-only Core finds all 6 reusable rewrite rules.
        let rules = discover_admitted_rewrite_rules(&core).expect("discover rules");
        assert_eq!(rules.len(), 6);
        assert!(rules.iter().all(|r| r.status == TheoremPortStatus::HolbAdmitted));

        // Positive separating-set probe certification (freshly admitting via `sep_soundness_elim`!):
        // Prove `(\x. x - x) = (\x. 0)` ONLY via checked separation theorem + checked membership + probe agreement!
        let sub_self = TheoryAluExpr::bin(
            holw_core::wasm_axioms::SymbolicAluOp::I32Sub,
            TheoryAluExpr::var(0),
            TheoryAluExpr::var(0),
        );
        let (sub_self_mem, sub_self_ag0) = {
            use crate::logic::{mk_c_forall, mk_lam, TheoryArena, TheoryProof};
            use holw_core::hol::TermKind;
            use holw_core::relation::Relationship;

            let mem_hash = {
                let mut a = TheoryArena::new();
                super::register_rewrite_theory_sigs(&mut a);
                let u = a.ty_u32();
                let b = a.ty_bool();
                let fn_ty = a.ty_fun(u, u);
                let pred_fn = a.ty_fun(fn_ty, b);
                let z = a.intern_term(TermKind::U32Lit(0));
                let vx = a.mk_fvar(0, u);
                let sf_lam = sub_self.to_closed_lambda(&mut a, &[0]).expect("sf lam");
                let c_frag = a.mk_const0(C_FRAG_CONST_U32);
                let frag_def_concl = {
                    let rhs = super::mk_frag_const_u32_rhs(&mut a);
                    a.mk_eq_typed(pred_fn, c_frag, rhs)
                };
                let pred_c = {
                    let vc = a.mk_fvar(1, u);
                    let fx = a.mk_app(sf_lam, vx);
                    let eq = a.mk_eq_typed(u, fx, vc);
                    let all_x = mk_c_forall(&mut a, 0, u, eq);
                    mk_lam(&mut a, 1, u, all_x)
                };
                let mut tp = TheoryProof::new(&mut a);
                let b_sf = tp.beta(sf_lam, vx);
                let s_sub = super::alu_id_step(&mut tp, holw_core::wasm_axioms::SymbolicAluOp::I32Sub, vx);
                let fx_eq_0 = tp.trans(b_sf, s_sub);
                let all_x = tp.forall_intro(&h.logic, 0, u, fx_eq_0);
                let ex = tp.exists_intro(&h.logic, u, pred_c, z, all_x);
                let fdef = tp.ref_thm_concl(h.frag_const_u32_def, frag_def_concl);
                let unf = tp.unfold_const_app(fdef, &[sf_lam]);
                let _ = tp.eq_mp_rev(unf, ex);
                core.admit(&tp.encode_holb().expect("holb"), Relationship::Theorem)
                    .expect("admit sub_self_mem")
                    .thm_hash
            };
            let ag0_hash = {
                let mut a = TheoryArena::new();
                super::register_rewrite_theory_sigs(&mut a);
                let u = a.ty_u32();
                let b = a.ty_bool();
                let fn_ty = a.ty_fun(u, u);
                let pred_fn = a.ty_fun(fn_ty, b);
                let rel_fn = a.ty_fun(fn_ty, pred_fn);
                let z = a.intern_term(TermKind::U32Lit(0));
                let sf_lam = sub_self.to_closed_lambda(&mut a, &[0]).expect("sf lam");
                let cz_lam = TheoryAluExpr::constant(0)
                    .to_closed_lambda(&mut a, &[0])
                    .expect("cz lam");
                let c_ag0 = a.mk_const0(C_AGREES_AT_0);
                let ag0_def_concl = {
                    let rhs = super::mk_agrees_at_0_rhs(&mut a);
                    a.mk_eq_typed(rel_fn, c_ag0, rhs)
                };
                let mut tp = TheoryProof::new(&mut a);
                let b_l = tp.beta(sf_lam, z);
                let ev = super::alu_eval_step(&mut tp, holw_core::wasm_axioms::SymbolicAluOp::I32Sub, 0, 0);
                let b_r = tp.beta(cz_lam, z);
                let b_r_s = tp.sym(b_r);
                let f0_eq_g0 = tp.trans_chain(&[b_l, ev, b_r_s]);
                let adef = tp.ref_thm_concl(h.agrees_at_0_def, ag0_def_concl);
                let unf = tp.unfold_const_app(adef, &[sf_lam, cz_lam]);
                let _ = tp.eq_mp_rev(unf, f0_eq_g0);
                core.admit(&tp.encode_holb().expect("holb"), Relationship::Theorem)
                    .expect("admit sub_self_ag0")
                    .thm_hash
            };
            (mem_hash, ag0_hash)
        };
        let fresh_cert_req = SeparatingProbeCertRequest {
            declared_domain: "u32_const_at_0".to_owned(),
            fragment_name: "C_FRAG_CONST_U32".to_owned(),
            required_probe_count: 1,
            probes_used: vec![0],
            separation_thm: Some(h.const_u32_sep_0),
            lhs_membership_thm: Some(sub_self_mem),
            rhs_membership_thm: Some(h.const_zero_mem),
            probe_agreement_thm: Some(sub_self_ag0),
            unproved_checker: None,
        };
        let fresh_cert = certify_probe_equivalence(
            &mut core,
            &h,
            C_FRAG_CONST_U32,
            C_AGREES_AT_0,
            &sub_self,
            &TheoryAluExpr::constant(0),
            &fresh_cert_req,
        )
        .expect("freshly certify (\\x. x - x) = (\\x. 0) via sep_soundness_elim");
        assert!(fresh_cert.proof_op_count > 0);
        assert!(fresh_cert.used_thms.contains(&h.sep_soundness_elim));
        assert!(fresh_cert.used_thms.contains(&h.const_u32_sep_0));
        assert!(fresh_cert.used_thms.contains(&sub_self_mem));
        assert!(fresh_cert.used_thms.contains(&h.const_zero_mem));
        assert!(fresh_cert.used_thms.contains(&sub_self_ag0));
        let expected_sub_eq =
            super::expected_theory_rule_hash(&sub_self, &TheoryAluExpr::constant(0), &[0])
                .expect("hash");
        assert_eq!(fresh_cert.thm_hash, expected_sub_eq);

        // Positive separating-set probe certification (ledger-reuse path for already-admitted `zero_noise_elim`):
        let cert_req = SeparatingProbeCertRequest {
            declared_domain: "u32_const_at_0".to_owned(),
            fragment_name: "C_FRAG_CONST_U32".to_owned(),
            required_probe_count: 1,
            probes_used: vec![0],
            separation_thm: Some(h.const_u32_sep_0),
            lhs_membership_thm: Some(h.zero_noise_const_mem),
            rhs_membership_thm: Some(h.const_zero_mem),
            probe_agreement_thm: Some(h.zero_noise_agrees_0),
            unproved_checker: None,
        };
        let cert = certify_probe_equivalence(
            &mut core,
            &h,
            C_FRAG_CONST_U32,
            C_AGREES_AT_0,
            &zero_noise_lhs(),
            &TheoryAluExpr::constant(0),
            &cert_req,
        )
        .expect("certify probe equivalence");
        // Reuses the existing `zero_noise_elim` theorem hash without appending a competing proof!
        assert_eq!(cert.thm_hash, h.zero_noise_elim);
        assert_eq!(cert.proof_op_count, 0);

        // Clean-slate Core::replay from disk succeeds!
        let replayed = Core::replay(&dir).expect("Core::replay");
        assert_eq!(replayed.entries().len(), core.entries().len());
        let replayed_rules = discover_admitted_rewrite_rules(&replayed).expect("discover replayed");
        assert_eq!(replayed_rules, rules);

        // Verify PR-10 universal Prog2 theorems are explicitly marked Lean-only and rejected for RefThm.
        assert_eq!(PR10_LEAN_ONLY_THEOREMS.len(), 2);
        for t in PR10_LEAN_ONLY_THEOREMS {
            assert_eq!(t.status, TheoremPortStatus::LeanOnlyNotPortedToHolb);
            assert!(matches!(
                reject_if_lean_only_theorem(t.lean_name),
                Err(TheoryRejection::LeanOnlyAuthorityRejected { .. })
            ));
        }

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn negative_1_rejects_circular_theory_definitions() {
        let mut core = Core::in_memory();
        let before = core.entries().len();

        // 2-cycle: A -> B -> A
        let cycle_2 = vec![
            TheoryProposalItem {
                id: "def_a".to_owned(),
                kind: TheoryProposalKind::DefConst {
                    const_id: 0x3004_00F0,
                    ty_arity: 0,
                },
                depends_on: vec!["def_b".to_owned()],
                side_conditions: Vec::new(),
                proof_holb: None,
                unproved_checker: None,
            },
            TheoryProposalItem {
                id: "def_b".to_owned(),
                kind: TheoryProposalKind::DefConst {
                    const_id: 0x3004_00F1,
                    ty_arity: 0,
                },
                depends_on: vec!["def_a".to_owned()],
                side_conditions: Vec::new(),
                proof_holb: None,
                unproved_checker: None,
            },
        ];
        let err = admit_theory_package_proposal(&mut core, &cycle_2, ProposalBudget::default())
            .expect_err("2-cycle must be rejected");
        assert!(
            matches!(err, TheoryRejection::CircularDefinition { ref cycle } if cycle.len() == 3),
            "expected CircularDefinition, got {err:?}"
        );
        assert_eq!(core.entries().len(), before);

        // Self-loop: X -> X
        let self_loop = vec![TheoryProposalItem {
            id: "def_self".to_owned(),
            kind: TheoryProposalKind::DefConst {
                const_id: 0x3004_00F2,
                ty_arity: 0,
            },
            depends_on: vec!["def_self".to_owned()],
            side_conditions: Vec::new(),
            proof_holb: None,
            unproved_checker: None,
        }];
        assert!(matches!(
            validate_and_order_theory_package(&self_loop),
            Err(TheoryRejection::CircularDefinition { .. })
        ));
    }

    #[test]
    fn negative_2_rejects_open_hypotheses_unproved_side_conditions_and_unwitnessed_deftype() {
        let mut core = Core::in_memory();
        let before = core.entries().len();

        // 2a: Open hypothesis in .holb proof rejected
        let open_holb = build_open_hypothesis_holb().expect("open holb");
        let open_pkg = vec![TheoryProposalItem {
            id: "open_hyp_thm".to_owned(),
            kind: TheoryProposalKind::RewriteTheorem,
            depends_on: Vec::new(),
            side_conditions: Vec::new(),
            proof_holb: Some(open_holb),
            unproved_checker: None,
        }];
        let err = admit_theory_package_proposal(&mut core, &open_pkg, ProposalBudget::default())
            .expect_err("open hypotheses must be rejected");
        assert!(matches!(err, TheoryRejection::OpenHypotheses { .. }));
        assert_eq!(core.entries().len(), before);

        // 2b: Valid main proof (`Refl(0)`) with an UNPROVED side condition rejected
        let valid_refl = {
            let mut a = HolArena::new();
            let z = a.intern_term(holw_core::hol::TermKind::U32Lit(0));
            let mut pb = ProofBuilder::new(&mut a);
            pb.refl(z);
            pb.encode_holb().expect("encode refl")
        };
        let unproved_sc_pkg = vec![TheoryProposalItem {
            id: "rule_with_unproved_side_cond".to_owned(),
            kind: TheoryProposalKind::RewriteTheorem,
            depends_on: Vec::new(),
            side_conditions: vec![SideCondition {
                description: "divisor != 0".to_owned(),
                proof_holb: None,
                admitted_thm_hash: None,
            }],
            proof_holb: Some(valid_refl.clone()),
            unproved_checker: None,
        }];
        let err_sc =
            admit_theory_package_proposal(&mut core, &unproved_sc_pkg, ProposalBudget::default())
                .expect_err("unproved side condition must be rejected");
        assert!(matches!(err_sc, TheoryRejection::UnprovedSideCondition { .. }));
        assert_eq!(core.entries().len(), before);

        // 2c: Unwitnessed DefType rejected
        let unwitnessed = vec![TheoryProposalItem {
            id: "empty_type".to_owned(),
            kind: TheoryProposalKind::DefType {
                ty_id: 0x3004_00F9,
                ty_arity: 0,
                abs_id: 0x3004_00FA,
                rep_id: 0x3004_00FB,
                witness_item: None,
            },
            depends_on: Vec::new(),
            side_conditions: Vec::new(),
            proof_holb: Some(valid_refl),
            unproved_checker: None,
        }];
        let err_dt =
            admit_theory_package_proposal(&mut core, &unwitnessed, ProposalBudget::default())
                .expect_err("unwitnessed DefType must be rejected");
        assert!(matches!(err_dt, TheoryRejection::UnwitnessedDefType { .. }));
        assert_eq!(core.entries().len(), before);
    }

    #[test]
    fn negative_3_rejects_unproved_wasm_checker_verdict_returning_1() {
        let mut core = Core::in_memory();
        let h = admit_rewrite_theory_package(&mut core).expect("admit theory");
        let before = core.entries().len();

        // Real narrow Wasm module that unconditionally returns 1!
        let wasm = emit_always_one_checker_wasm();
        let parsed = parse_det_wasm(&wasm).expect("valid wasm");
        let run = eval_module_bytes(&parsed, &0u32.to_le_bytes(), 100);
        assert_eq!(
            run.outcome,
            VmOutcome::Ok(Some(Val::I32(1))),
            "unproved Wasm checker literally returns 1 in DetVm"
        );

        let claim = UnprovedCheckerClaim {
            checker_id: "always_true_impostor_wasm".to_owned(),
            wasm_bytes: wasm,
            input_bytes: 0u32.to_le_bytes().to_vec(),
            fuel: 100,
        };
        assert!(matches!(
            reject_unproved_wasm_checker_verdict(&claim),
            Err(TheoryRejection::UnprovedCheckerVerdict { .. })
        ));

        // Submitting the unproved checker verdict to proposal admission fails with zero ledger writes.
        let prop = vec![TheoryProposalItem {
            id: "checker_claimed_rule".to_owned(),
            kind: TheoryProposalKind::RewriteTheorem,
            depends_on: Vec::new(),
            side_conditions: Vec::new(),
            proof_holb: None,
            unproved_checker: Some(claim.clone()),
        }];
        assert!(matches!(
            admit_theory_package_proposal(&mut core, &prop, ProposalBudget::default()),
            Err(TheoryRejection::UnprovedCheckerVerdict { .. })
        ));
        assert_eq!(core.entries().len(), before);

        // Submitting it to `certify_probe_equivalence` also fails cleanly.
        let req = SeparatingProbeCertRequest {
            declared_domain: "u32_poly_mod_2_32".to_owned(),
            fragment_name: "PolyMod2^32".to_owned(),
            required_probe_count: 34,
            probes_used: POLY_MOD_2_32_SEPARATING_PROBES.to_vec(),
            separation_thm: None,
            lhs_membership_thm: None,
            rhs_membership_thm: None,
            probe_agreement_thm: None,
            unproved_checker: Some(claim),
        };
        assert!(matches!(
            certify_probe_equivalence(
                &mut core,
                &h,
                C_FRAG_CONST_U32,
                C_AGREES_AT_0,
                &indicator_eq_34_expr(),
                &TheoryAluExpr::constant(0),
                &req,
            ),
            Err(TheoryRejection::UnprovedCheckerVerdict { .. })
        ));
        assert_eq!(core.entries().len(), before);
    }

    #[test]
    fn negative_4_indicator_eq_34_and_falling_product_33_probe_controls() {
        let mut core = Core::in_memory();
        let h = admit_rewrite_theory_package(&mut core).expect("admit theory");
        let before = core.entries().len();
        let budget = ProposalBudget::default();

        // ---- Control 4a: `x == 34` versus `0` ----
        // Agrees on ALL 34 polynomial probes `0..=33`!
        let eq34_expr = indicator_eq_34_expr();
        let p34 = probe_candidate_pair(
            eval_indicator_eq_34,
            |_| 0,
            &POLY_MOD_2_32_SEPARATING_PROBES,
            budget,
        )
        .expect("probe 0..=33");
        assert_eq!(p34, ProbeOutcome::AgreedOnProbes { probes_checked: 34 });
        // Yet fails at x = 34 (both direct eval and TheoryAluExpr eval)!
        assert_eq!(eval_indicator_eq_34(34), 1);
        assert_eq!(eq34_expr.eval(&[34]).expect("eval"), 1);
        let p35 = probe_candidate_pair(eval_indicator_eq_34, |_| 0, &[34], budget).expect("probe 34");
        assert_eq!(
            p35,
            ProbeOutcome::Counterexample {
                input: 34,
                lhs_val: 1,
                rhs_val: 0,
            }
        );
        // Attempting to rely on 34-probe agreement WITHOUT checked membership proof for `x == 34` fails!
        let req_eq34_no_mem = SeparatingProbeCertRequest {
            declared_domain: "u32_const_at_0".to_owned(),
            fragment_name: "C_FRAG_CONST_U32".to_owned(),
            required_probe_count: 1,
            probes_used: POLY_MOD_2_32_SEPARATING_PROBES.to_vec(),
            separation_thm: Some(h.const_u32_sep_0),
            lhs_membership_thm: None, // `x == 34` is NOT a constant or polynomial function!
            rhs_membership_thm: Some(h.const_zero_mem),
            probe_agreement_thm: None,
            unproved_checker: None,
        };
        assert!(matches!(
            certify_probe_equivalence(
                &mut core,
                &h,
                C_FRAG_CONST_U32,
                C_AGREES_AT_0,
                &eq34_expr,
                &TheoryAluExpr::constant(0),
                &req_eq34_no_mem,
            ),
            Err(TheoryRejection::MissingLhsMembershipProof { .. })
        ));
        // Even forging a mismatched membership hash (offering `const_zero_mem` for `x == 34`) is rejected!
        let req_eq34_wrong_mem = SeparatingProbeCertRequest {
            lhs_membership_thm: Some(h.const_zero_mem),
            probe_agreement_thm: Some(h.zero_noise_agrees_0),
            ..req_eq34_no_mem
        };
        assert!(matches!(
            certify_probe_equivalence(
                &mut core,
                &h,
                C_FRAG_CONST_U32,
                C_AGREES_AT_0,
                &eq34_expr,
                &TheoryAluExpr::constant(0),
                &req_eq34_wrong_mem,
            ),
            Err(TheoryRejection::MembershipHashMismatch { side: "lhs", .. })
        ));

        // ---- Control 4b: 33-factor falling product `F_33(x) = x*(x-1)*...*(x-32) mod 2^32` vs `0` ----
        let f33_expr = falling_product_33_expr();
        // Agrees with 0 on ALL 33 inputs `0..=32`!
        let p_f33_33 = probe_candidate_pair(
            eval_falling_product_33,
            |_| 0,
            &UNDERSIZED_33_PROBES,
            budget,
        )
        .expect("probe 0..=32");
        assert_eq!(
            p_f33_33,
            ProbeOutcome::AgreedOnProbes { probes_checked: 33 }
        );
        // Fails at x = 33 because `v_2(33!) = 31 < 32`, so `33! mod 2^32 = 0x8000_0000 != 0`!
        assert_eq!(eval_falling_product_33(33), 0x8000_0000);
        assert_eq!(f33_expr.eval(&[33]).expect("eval f33"), 0x8000_0000);
        let p_f33_34 = probe_candidate_pair(
            eval_falling_product_33,
            |_| 0,
            &POLY_MOD_2_32_SEPARATING_PROBES,
            budget,
        )
        .expect("probe 0..=33");
        assert_eq!(
            p_f33_34,
            ProbeOutcome::Counterexample {
                input: 33,
                lhs_val: 0x8000_0000,
                rhs_val: 0,
            }
        );
        // Contrast with F_34(x): `v_2(34!) = 32`, so F_34(x) == 0 everywhere (sharp threshold!).
        for x in [0u32, 1, 32, 33, 34, 35, 100, 0x8000_0000, u32::MAX] {
            assert_eq!(eval_falling_product_34(x), 0);
        }
        // Relying on the undersized 33-probe set `0..=32` is strictly rejected (undersized + missing sep theorem)!
        let req_f33_undersized = SeparatingProbeCertRequest {
            declared_domain: "u32_poly_mod_2_32".to_owned(),
            fragment_name: "PolyMod2^32".to_owned(),
            required_probe_count: 34,
            probes_used: UNDERSIZED_33_PROBES.to_vec(),
            separation_thm: None,
            lhs_membership_thm: None,
            rhs_membership_thm: None,
            probe_agreement_thm: None,
            unproved_checker: None,
        };
        assert!(matches!(
            certify_probe_equivalence(
                &mut core,
                &h,
                C_FRAG_CONST_U32,
                C_AGREES_AT_0,
                &f33_expr,
                &TheoryAluExpr::constant(0),
                &req_f33_undersized,
            ),
            Err(TheoryRejection::UndersizedProbeSet {
                provided: 33,
                required: 34,
                ..
            })
        ));
        // Even if someone passes 34 probes without a checked separation theorem for PolyMod2^32, rejected!
        let req_f33_no_sep = SeparatingProbeCertRequest {
            probes_used: POLY_MOD_2_32_SEPARATING_PROBES.to_vec(),
            ..req_f33_undersized
        };
        assert!(matches!(
            certify_probe_equivalence(
                &mut core,
                &h,
                C_FRAG_CONST_U32,
                C_AGREES_AT_0,
                &f33_expr,
                &TheoryAluExpr::constant(0),
                &req_f33_no_sep,
            ),
            Err(TheoryRejection::MissingSeparationTheorem { .. })
        ));
        assert_eq!(core.entries().len(), before);
    }
}
