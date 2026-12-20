//! Unified budgeted joint program-and-proof search (`joint_compile`), decoupled
//! generate-then-prove baseline (`decoupled_compile`), certified fragment steering
//! (PR-29), and demand-driven bridge lemma mining (PR-27) (PR-30).
//!
//! Co-evolves program structure and proof structure under one explicit
//! `TotalCompileBudget { search_fuel, cert_prod_fuel, check_fuel, rollout_fuel, total_budget }`,
//! treating `cert_prod_fuel`, `.holb` bytes, `check_fuel`, and `replay_proof_ops`
//! as first-class objectives while strictly enforcing all deployment contract limits
//! (`max_code_size`, `max_peak_cost`, `max_fuel_cap`, `Obligation`, `ProofScope`).

use std::collections::BTreeMap;
use std::fmt;
use std::time::Instant;

use archive_policy::{
    score_module_trace, ArchivePlanEntry, CandidateFamily, CostModel, CostScoreBreakdown,
    DeploymentUtility, EmitterKind, JointArchiveEntry, JointParetoArchive, LemmaArchive,
    LemmaEntry, LemmaMetrics, LemmaNiche, LemmaStructuralClass, Obligation, PlanMetrics,
    ProofCostMetrics, ProofScope, WasmAbi, JOINT_COMPILE_COST_SPLIT,
};
use archive_provers::{
    admit_decider_proof_artifact, admit_io_table_certified, admit_proved_theorem,
    admit_wrapping_i32_theory_library, build_certified_decision_procedures, compress_holb_ops,
    estimate_inline_proof_ops, prove_bv8_equiv_brute_force, prove_mask_xor_bv8_equiv_certified,
    prove_quad_poly_mod32_equiv_brute_force, prove_quad_poly_mod32_equiv_certified,
    prove_xor_affine_bv8_equiv_certified, search_proof_levin, simplify_wrapping_i32_foundational,
    AdmittedLemma, Bv8Expr, CertifiedDecisionProcedure, DeciderProofArtifact, FragmentKind,
    LemmaLibrary, LevinSearchBudget, ProofGoal, ProofSearchOutcome, QuadZ32Expr,
    C_WRAPPING_I32_IO_SPEC,
};
use archive_theories::deciders::{admit_decider_theories, DeciderTheoryHashes};
use holw_core::core::Core;
use holw_core::hol::HolArena;
use holw_core::holb::decode_holb;
use holw_core::relation::ALLOWED_FOUNDATIONAL_AXIOMS;
use holw_core::sha256::Hash;
use holw_core::wasm_axioms::SymbolicAluOp;
use holw_sdk::WasmBuilder;
use wrela_lower::{
    lower_wrapping_i32_expr, validate_emitted_wrapping_i32_bytes, DEFAULT_WRAPPING_I32_FUEL,
    DEFAULT_WRAPPING_I32_PROBES,
};

use crate::wrapping_i32::{
    optimize_wrapping_i32, ArithDomain, PriorLemmaSpec, WrappingI32CostModel, WrappingI32Expr,
};

// ============================================================================
// Unified Compile Budget & Spent Accounting
// ============================================================================

/// Explicit unified compile budget across implementation search, proof generation,
/// kernel verification/replay checking, and rollout overhead.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TotalCompileBudget {
    pub search_fuel: u64,
    pub cert_prod_fuel: u64,
    pub check_fuel: u64,
    pub rollout_fuel: u64,
    pub total_budget: u64,
}

impl TotalCompileBudget {
    pub const fn new(
        search_fuel: u64,
        cert_prod_fuel: u64,
        check_fuel: u64,
        rollout_fuel: u64,
        total_budget: u64,
    ) -> Self {
        Self {
            search_fuel,
            cert_prod_fuel,
            check_fuel,
            rollout_fuel,
            total_budget,
        }
    }

    /// Creates a budget capped by one unified `total_budget` across all four buckets.
    pub const fn from_total(total_budget: u64) -> Self {
        Self {
            search_fuel: total_budget,
            cert_prod_fuel: total_budget,
            check_fuel: total_budget,
            rollout_fuel: total_budget,
            total_budget,
        }
    }

    #[inline]
    pub const fn remaining_total(self, spent: &BudgetSpent) -> u64 {
        self.total_budget.saturating_sub(spent.grand_total())
    }

    #[inline]
    pub const fn remaining_search(self, spent: &BudgetSpent) -> u64 {
        let cap = self.search_fuel.saturating_sub(spent.search_fuel);
        let rem = self.remaining_total(spent);
        if cap < rem {
            cap
        } else {
            rem
        }
    }

    #[inline]
    pub const fn remaining_cert_prod(self, spent: &BudgetSpent) -> u64 {
        let cap = self.cert_prod_fuel.saturating_sub(spent.cert_prod_fuel);
        let rem = self.remaining_total(spent);
        if cap < rem {
            cap
        } else {
            rem
        }
    }

    #[inline]
    pub const fn remaining_check(self, spent: &BudgetSpent) -> u64 {
        let cap = self.check_fuel.saturating_sub(spent.check_fuel);
        let rem = self.remaining_total(spent);
        if cap < rem {
            cap
        } else {
            rem
        }
    }

    #[inline]
    pub const fn can_afford(
        self,
        spent: &BudgetSpent,
        ds: u64,
        dp: u64,
        dc: u64,
        dr: u64,
    ) -> bool {
        let ns = spent.search_fuel.saturating_add(ds);
        let np = spent.cert_prod_fuel.saturating_add(dp);
        let nc = spent.check_fuel.saturating_add(dc);
        let nr = spent.rollout_fuel.saturating_add(dr);
        let tot = ns.saturating_add(np).saturating_add(nc).saturating_add(nr);
        ns <= self.search_fuel
            && np <= self.cert_prod_fuel
            && nc <= self.check_fuel
            && nr <= self.rollout_fuel
            && tot <= self.total_budget
    }
}

/// Realized fuel consumption across the unified compile budget buckets.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct BudgetSpent {
    pub search_fuel: u64,
    pub cert_prod_fuel: u64,
    pub check_fuel: u64,
    pub rollout_fuel: u64,
}

impl BudgetSpent {
    /// Primary PR-30 compile budget metric: `search_fuel + cert_prod_fuel + check_fuel`.
    #[inline]
    pub const fn compile_total(self) -> u64 {
        self.search_fuel
            .saturating_add(self.cert_prod_fuel)
            .saturating_add(self.check_fuel)
    }

    /// Full four-bucket total including rollout overhead.
    #[inline]
    pub const fn grand_total(self) -> u64 {
        self.compile_total().saturating_add(self.rollout_fuel)
    }
}

/// Compilation strategy selector.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CompileMode {
    Joint,
    Decoupled,
}

impl CompileMode {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Joint => "joint",
            Self::Decoupled => "decoupled",
        }
    }
}

/// Explicit failure modes returned by `joint_compile` and `decoupled_compile`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum JointCompileError {
    BudgetExhausted {
        mode: CompileMode,
        spent: BudgetSpent,
        budget: TotalCompileBudget,
        detail: String,
    },
    NoFeasibleCandidate {
        mode: CompileMode,
        ruled_out: Vec<(String, String)>,
    },
    ProofFailed(String),
    CoreError(String),
}

impl fmt::Display for JointCompileError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::BudgetExhausted {
                mode,
                spent,
                budget,
                detail,
            } => write!(
                f,
                "{} compile stalled (budget exhausted: compile={} grand={} limit={}, detail: {detail})",
                mode.as_str(),
                spent.compile_total(),
                spent.grand_total(),
                budget.total_budget
            ),
            Self::NoFeasibleCandidate { mode, ruled_out } => {
                write!(
                    f,
                    "{} compile rejected all candidates under deployment contract limits ({} ruled out):",
                    mode.as_str(),
                    ruled_out.len()
                )?;
                for (id, reason) in ruled_out {
                    write!(f, " [{id}: {reason}]")?;
                }
                Ok(())
            }
            Self::ProofFailed(msg) => write!(f, "proof failed: {msg}"),
            Self::CoreError(msg) => write!(f, "core error: {msg}"),
        }
    }
}

impl std::error::Error for JointCompileError {}

// ============================================================================
// Archive State & Workload Specifications
// ============================================================================

/// Read/write archive context shared across `joint_compile` and `decoupled_compile`.
#[derive(Debug, Clone)]
pub struct JointCompileArchive {
    pub plans: JointParetoArchive,
    pub lemma_library: LemmaLibrary,
    pub lemma_archive: LemmaArchive,
    pub decider_hashes: Option<DeciderTheoryHashes>,
    pub decider_procs: Vec<CertifiedDecisionProcedure>,
    pub cost_model: CostModel,
}

impl Default for JointCompileArchive {
    fn default() -> Self {
        Self::new()
    }
}

impl JointCompileArchive {
    pub fn new() -> Self {
        Self {
            plans: JointParetoArchive::new(),
            lemma_library: LemmaLibrary::new(),
            lemma_archive: LemmaArchive::new(),
            decider_hashes: None,
            decider_procs: Vec::new(),
            cost_model: CostModel::unit_fuel(),
        }
    }

    /// Initializes the archive with PR-29 certified decision procedures admitted in `core`.
    pub fn with_deciders(core: &mut Core) -> Result<Self, String> {
        let hashes = admit_decider_theories(core).map_err(|e| format!("admit deciders: {e}"))?;
        let procs = build_certified_decision_procedures(core, &hashes)
            .map_err(|e| format!("build certified procs: {e}"))?;
        Ok(Self {
            decider_hashes: Some(hashes),
            decider_procs: procs,
            ..Self::new()
        })
    }

    /// Initializes the archive with PR-19 wrapping-`i32` theory lemmas admitted in `core`.
    pub fn with_wrapping_i32_theories(core: &mut Core) -> Result<Self, String> {
        let lib = admit_wrapping_i32_theory_library(core)
            .map_err(|e| format!("admit wrapping_i32 theories: {e}"))?;
        let lemma_library = LemmaLibrary::from_theory_library(core, &lib)
            .map_err(|e| format!("build lemma library: {e}"))?;
        Ok(Self {
            lemma_library,
            ..Self::new()
        })
    }

    pub fn find_certified_proc(&self, frag: FragmentKind) -> Option<&CertifiedDecisionProcedure> {
        self.decider_procs.iter().find(|p| p.fragment == frag)
    }
}

/// Concrete candidate implementation for a `Bv8` algebraic compilation workload.
#[derive(Debug, Clone)]
pub struct Bv8Candidate {
    pub id: String,
    pub expr: Bv8Expr,
    pub wasm: Vec<u8>,
    /// Certified PR-29 fragment this candidate is structured to occupy (or `None` if unstructured).
    pub certified_fragment: Option<FragmentKind>,
    pub proof_scope: ProofScope,
}

/// Concrete candidate implementation for a `QuadZ32` polynomial compilation workload.
#[derive(Debug, Clone)]
pub struct QuadZ32Candidate {
    pub id: String,
    pub expr: QuadZ32Expr,
    pub wasm: Vec<u8>,
    pub certified_fragment: Option<FragmentKind>,
    pub proof_scope: ProofScope,
}

/// Concrete candidate implementation for a wrapping-`i32` workload.
#[derive(Debug, Clone)]
pub struct WrappingI32Candidate {
    pub id: String,
    pub expr: WrappingI32Expr,
    pub wasm_override: Option<Vec<u8>>,
    pub proof_scope: ProofScope,
}

/// Unified specification input to `joint_compile` and `decoupled_compile`.
#[derive(Debug, Clone)]
pub enum CompileSpec {
    Bv8Algebraic {
        name: String,
        spec_expr: Bv8Expr,
        candidates: Vec<Bv8Candidate>,
    },
    QuadPolyMod32 {
        name: String,
        spec_expr: QuadZ32Expr,
        candidates: Vec<QuadZ32Candidate>,
    },
    WrappingI32 {
        name: String,
        binders: Vec<u32>,
        spec_expr: WrappingI32Expr,
        candidates: Vec<WrappingI32Candidate>,
        probes: Vec<u32>,
        exec_fuel_cap: u64,
        /// Optional per-attempt ProofOp ceiling; if an inline proof stalls at this cap,
        /// `joint_compile` triggers demand-driven lemma mining to unblock it!
        per_goal_proof_op_cap: Option<usize>,
        /// When `true`, also validates emitted `.wasm` bytes and admits `WasmEval` IO-table
        /// `Implements` + `ResourceBound` proofs verified against `Obligation::for_io_table`.
        admit_wasm_io_obligation: bool,
    },
}

impl CompileSpec {
    pub fn name(&self) -> &str {
        match self {
            Self::Bv8Algebraic { name, .. }
            | Self::QuadPolyMod32 { name, .. }
            | Self::WrappingI32 { name, .. } => name,
        }
    }

    /// Builds a `CompileSpec::WrappingI32` from a `.wrela` wrapping-`i32` machine expression.
    pub fn from_wrapping_i32_machine(
        name: impl Into<String>,
        spec_expr: WrappingI32Expr,
        binders: Vec<u32>,
    ) -> Self {
        Self::WrappingI32 {
            name: name.into(),
            binders,
            spec_expr,
            candidates: Vec::new(),
            probes: DEFAULT_WRAPPING_I32_PROBES.to_vec(),
            exec_fuel_cap: DEFAULT_WRAPPING_I32_FUEL,
            per_goal_proof_op_cap: None,
            admit_wasm_io_obligation: true,
        }
    }
}

/// Metadata for a bridge lemma mined on demand during `joint_compile`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MinedBridgeLemmaRecord {
    pub name: String,
    pub thm_hash: Hash,
    pub lhs: String,
    pub rhs: String,
    pub proof_ops: usize,
    pub holb_bytes: usize,
}

/// Complete certified output of `joint_compile` or `decoupled_compile`.
#[derive(Debug, Clone)]
pub struct JointCompileReport {
    pub mode: CompileMode,
    pub spec_name: String,
    pub champion_id: String,
    pub champion_module_hash: Hash,
    pub champion_wasm: Vec<u8>,
    pub runtime_fuel: u64,
    pub peak_cost: u64,
    pub code_size: usize,
    pub utility_score: i64,
    pub proof_cost: ProofCostMetrics,
    pub spent: BudgetSpent,
    pub primary_thm_hash: Hash,
    pub implements_thm_hash: Option<Hash>,
    pub resource_bound_thm_hash: Option<Hash>,
    pub verified_scope: ProofScope,
    pub used_certified_fragment: Option<FragmentKind>,
    pub proof_strategy: String,
    pub mined_lemmas: Vec<MinedBridgeLemmaRecord>,
    pub ruled_out: Vec<(String, String)>,
    pub wall_ns: u64,
}

/// Side-by-side comparison result from running `joint_compile` vs `decoupled_compile`.
#[derive(Debug, Clone)]
pub struct JointVsDecoupledComparison {
    pub spec_name: String,
    pub budget: TotalCompileBudget,
    pub joint: Result<JointCompileReport, JointCompileError>,
    pub decoupled: Result<JointCompileReport, JointCompileError>,
}

// ============================================================================
// Narrow DetWasm Emitters for Concrete Algebraic Workloads
// ============================================================================

fn emit_bv8_body(wb: &mut WasmBuilder, expr: &Bv8Expr, tmp_local: u32) {
    match expr {
        Bv8Expr::Var => {
            wb.local_get(0).i32_const(255).i32_and();
        }
        Bv8Expr::Const(c) => {
            wb.i32_const(i32::from(*c));
        }
        Bv8Expr::Xor(a, b) => {
            emit_bv8_body(wb, a, tmp_local);
            emit_bv8_body(wb, b, tmp_local);
            wb.i32_xor();
        }
        Bv8Expr::AndMask(a, m) => {
            emit_bv8_body(wb, a, tmp_local);
            wb.i32_const(i32::from(*m)).i32_and();
        }
        Bv8Expr::Shl1(a) => {
            emit_bv8_body(wb, a, tmp_local);
            wb.i32_const(1).i32_shl().i32_const(255).i32_and();
        }
        Bv8Expr::Shr1(a) => {
            emit_bv8_body(wb, a, tmp_local);
            wb.i32_const(1).i32_shr_u();
        }
        Bv8Expr::Rotl1(a) => {
            emit_bv8_body(wb, a, tmp_local);
            wb.local_tee(tmp_local)
                .i32_const(1)
                .i32_shl()
                .local_get(tmp_local)
                .i32_const(7)
                .i32_shr_u()
                .i32_or()
                .i32_const(255)
                .i32_and();
        }
        Bv8Expr::SwapNibbles(a) => {
            emit_bv8_body(wb, a, tmp_local);
            wb.local_tee(tmp_local)
                .i32_const(4)
                .i32_shl()
                .local_get(tmp_local)
                .i32_const(4)
                .i32_shr_u()
                .i32_or()
                .i32_const(255)
                .i32_and();
        }
        Bv8Expr::EqConst(k) => {
            wb.local_get(0)
                .i32_const(255)
                .i32_and()
                .i32_const(i32::from(*k))
                .i32_eq();
        }
    }
}

/// Compiles a `Bv8Expr` into a real `parse_det_wasm`-verified narrow DetWasm module.
pub fn emit_bv8_expr_wasm(expr: &Bv8Expr, extra_padding_ops: usize) -> Result<Vec<u8>, String> {
    let mut wb = WasmBuilder::with_export("eval");
    wb.local_i32s(1);
    let tmp = 1u32;
    emit_bv8_body(&mut wb, expr, tmp);
    for _ in 0..extra_padding_ops {
        wb.i32_const(0).i32_or();
    }
    wb.finish_narrow_verified()
        .map_err(|e| format!("emit_bv8_expr_wasm: {e:?}"))
}

fn emit_quad_z32_body(wb: &mut WasmBuilder, expr: &QuadZ32Expr, tmp_local: u32) {
    match expr {
        QuadZ32Expr::Var => {
            wb.local_get(0).i32_const(31).i32_and();
        }
        QuadZ32Expr::Const(c) => {
            wb.i32_const((c & 31) as i32);
        }
        QuadZ32Expr::Add(a, b) => {
            emit_quad_z32_body(wb, a, tmp_local);
            emit_quad_z32_body(wb, b, tmp_local);
            wb.i32_add().i32_const(31).i32_and();
        }
        QuadZ32Expr::Sub(a, b) => {
            emit_quad_z32_body(wb, a, tmp_local);
            emit_quad_z32_body(wb, b, tmp_local);
            wb.i32_sub().i32_const(31).i32_and();
        }
        QuadZ32Expr::Mul(a, b) => {
            emit_quad_z32_body(wb, a, tmp_local);
            emit_quad_z32_body(wb, b, tmp_local);
            wb.i32_mul().i32_const(31).i32_and();
        }
        QuadZ32Expr::QuadCanon { c0, c1, c2 } => {
            wb.local_get(0).i32_const(31).i32_and().local_set(tmp_local);
            wb.i32_const((c0 & 31) as i32)
                .i32_const((c1 & 31) as i32)
                .local_get(tmp_local)
                .i32_mul()
                .i32_add()
                .i32_const((c2 & 31) as i32)
                .local_get(tmp_local)
                .local_get(tmp_local)
                .i32_mul()
                .i32_mul()
                .i32_add()
                .i32_const(31)
                .i32_and();
        }
        QuadZ32Expr::EqConst(k) => {
            wb.local_get(0)
                .i32_const(31)
                .i32_and()
                .i32_const(*k as i32)
                .i32_eq();
        }
    }
}

/// Compiles a `QuadZ32Expr` into a real `parse_det_wasm`-verified narrow DetWasm module.
pub fn emit_quad_z32_expr_wasm(
    expr: &QuadZ32Expr,
    extra_padding_ops: usize,
) -> Result<Vec<u8>, String> {
    let mut wb = WasmBuilder::with_export("eval");
    wb.local_i32s(1);
    let tmp = 1u32;
    emit_quad_z32_body(&mut wb, expr, tmp);
    for _ in 0..extra_padding_ops {
        wb.i32_const(0).i32_or();
    }
    wb.finish_narrow_verified()
        .map_err(|e| format!("emit_quad_z32_expr_wasm: {e:?}"))
}

// ============================================================================
// Standard Concrete Workloads
// ============================================================================

/// Algebraic `Bit8` workload contrasting an unstructured fastest-runtime candidate
/// (requiring 256-case brute force) against a certified `mask_xor_bv8` (2-probe)
/// and `xor_affine_bv8` (9-probe) candidate.
pub fn default_bv8_fragment_workload() -> Result<CompileSpec, String> {
    let spec_expr = Bv8Expr::xor(
        Bv8Expr::and_mask(
            Bv8Expr::xor(
                Bv8Expr::and_mask(Bv8Expr::var(), 0xF3),
                Bv8Expr::constant(0x5A),
            ),
            0x3F,
        ),
        Bv8Expr::constant(0xC3),
    );
    let canon_mask_xor = Bv8Expr::xor(
        Bv8Expr::and_mask(Bv8Expr::var(), 0x33),
        Bv8Expr::constant(0xD9),
    );
    let swap_equiv = Bv8Expr::swap_nibbles(Bv8Expr::swap_nibbles(canon_mask_xor.clone()));

    Ok(CompileSpec::Bv8Algebraic {
        name: "bv8_mask_xor_pipeline".to_owned(),
        spec_expr,
        candidates: vec![
            Bv8Candidate {
                id: "fast_unstructured_bv8".to_owned(),
                expr: canon_mask_xor.clone(),
                wasm: emit_bv8_expr_wasm(&canon_mask_xor, 0)?,
                certified_fragment: None,
                proof_scope: ProofScope::UniversalFunction,
            },
            Bv8Candidate {
                id: "certified_mask_xor_bv8".to_owned(),
                expr: canon_mask_xor.clone(),
                wasm: emit_bv8_expr_wasm(&canon_mask_xor, 1)?,
                certified_fragment: Some(FragmentKind::MaskXorBv8),
                proof_scope: ProofScope::UniversalFunction,
            },
            Bv8Candidate {
                id: "certified_xor_affine_bv8".to_owned(),
                expr: swap_equiv.clone(),
                wasm: emit_bv8_expr_wasm(&swap_equiv, 0)?,
                certified_fragment: Some(FragmentKind::XorAffineBv8),
                proof_scope: ProofScope::UniversalFunction,
            },
        ],
    })
}

/// Algebraic `Bit8` XOR-affine Gray-code prefix XOR workload (`xor_affine_bv8` 9-probe vs 256-case).
pub fn default_xor_affine_bv8_workload() -> Result<CompileSpec, String> {
    let g1 = Bv8Expr::xor(Bv8Expr::var(), Bv8Expr::shr1(Bv8Expr::var()));
    let spec_expr = Bv8Expr::xor(
        Bv8Expr::xor(g1.clone(), Bv8Expr::shr1(Bv8Expr::shr1(Bv8Expr::var()))),
        Bv8Expr::shr1(Bv8Expr::shr1(Bv8Expr::shr1(Bv8Expr::var()))),
    );
    let factored = Bv8Expr::xor(g1.clone(), Bv8Expr::shr1(Bv8Expr::shr1(g1)));

    Ok(CompileSpec::Bv8Algebraic {
        name: "bv8_gray_prefix_xor".to_owned(),
        spec_expr,
        candidates: vec![
            Bv8Candidate {
                id: "fast_unstructured_gray".to_owned(),
                expr: factored.clone(),
                wasm: emit_bv8_expr_wasm(&factored, 0)?,
                certified_fragment: None,
                proof_scope: ProofScope::UniversalFunction,
            },
            Bv8Candidate {
                id: "certified_xor_affine_gray".to_owned(),
                expr: factored.clone(),
                wasm: emit_bv8_expr_wasm(&factored, 1)?,
                certified_fragment: Some(FragmentKind::XorAffineBv8),
                proof_scope: ProofScope::UniversalFunction,
            },
        ],
    })
}

/// Algebraic degree-<=2 polynomial mod 32 workload (`quad_poly_mod32` 3-probe Newton vs 32-case).
pub fn default_quad_z32_fragment_workload() -> Result<CompileSpec, String> {
    let spec_expr = QuadZ32Expr::mul(
        QuadZ32Expr::constant(16),
        QuadZ32Expr::mul(
            QuadZ32Expr::var(),
            QuadZ32Expr::sub(QuadZ32Expr::var(), QuadZ32Expr::constant(1)),
        ),
    );
    let zero_canon = QuadZ32Expr::quad_canon(0, 0, 0);

    Ok(CompileSpec::QuadPolyMod32 {
        name: "quad_poly_mod32_zero_divisor".to_owned(),
        spec_expr,
        candidates: vec![
            QuadZ32Candidate {
                id: "fast_unstructured_quad32".to_owned(),
                expr: zero_canon.clone(),
                wasm: emit_quad_z32_expr_wasm(&zero_canon, 0)?,
                certified_fragment: None,
                proof_scope: ProofScope::UniversalFunction,
            },
            QuadZ32Candidate {
                id: "certified_quad_poly_mod32".to_owned(),
                expr: zero_canon.clone(),
                wasm: emit_quad_z32_expr_wasm(&zero_canon, 1)?,
                certified_fragment: Some(FragmentKind::QuadPolyMod32),
                proof_scope: ProofScope::UniversalFunction,
            },
        ],
    })
}

/// Builds the complex wrapping-`i32` identity motif `M(t)` whose inline foundational
/// proof requires ~28+ `ProofOp`s per occurrence without `RefThm` reuse.
pub fn complex_identity_motif(inner: WrappingI32Expr) -> WrappingI32Expr {
    let s1 = WrappingI32Expr::i32_shr_u(
        WrappingI32Expr::i32_shl(
            WrappingI32Expr::i32_mul(
                WrappingI32Expr::i32_add(inner, WrappingI32Expr::constant(0)),
                WrappingI32Expr::constant(1),
            ),
            WrappingI32Expr::constant(0),
        ),
        WrappingI32Expr::constant(0),
    );
    WrappingI32Expr::i32_shr_u(
        WrappingI32Expr::i32_shl(
            WrappingI32Expr::i32_mul(
                WrappingI32Expr::i32_add(s1, WrappingI32Expr::constant(0)),
                WrappingI32Expr::constant(1),
            ),
            WrappingI32Expr::constant(0),
        ),
        WrappingI32Expr::constant(0),
    )
}

/// Wrapping-`i32` workload applying `complex_identity_motif` 6 times in a deep chain
/// whose direct inline proof search stalls at `per_goal_proof_op_cap = Some(140)` until
/// demand-driven lemma mining discovers and admits `M(v0) = v0`!
pub fn default_demand_mining_wrapping_i32_workload() -> CompileSpec {
    let x = WrappingI32Expr::var(0);
    let mut spec_expr = x.clone();
    for _ in 0..6 {
        spec_expr = complex_identity_motif(spec_expr);
    }

    CompileSpec::WrappingI32 {
        name: "wrapping_i32_demand_bridge".to_owned(),
        binders: vec![0],
        spec_expr,
        candidates: vec![WrappingI32Candidate {
            id: "optimized_identity_x".to_owned(),
            expr: x,
            wasm_override: None,
            proof_scope: ProofScope::UniversalFunction,
        }],
        probes: DEFAULT_WRAPPING_I32_PROBES.to_vec(),
        exec_fuel_cap: DEFAULT_WRAPPING_I32_FUEL,
        per_goal_proof_op_cap: Some(140),
        admit_wasm_io_obligation: false,
    }
}

// ============================================================================
// Hard Contract & Scope Enforcement Helpers
// ============================================================================

fn check_scope_against_deployment(
    deployment: &DeploymentUtility,
    candidate_scope: ProofScope,
) -> Result<(), String> {
    if candidate_scope.is_trace_only() && !deployment.allow_trace_only {
        return Err(format!(
            "candidate scope `{candidate_scope}` is trace-only but deployment `{}` does not allow trace-only scope",
            deployment.name
        ));
    }
    if let Some(required) = deployment.required_scope {
        let satisfied = match required {
            ProofScope::ConcreteWitness => true,
            ProofScope::FiniteDomain => !matches!(candidate_scope, ProofScope::ConcreteWitness),
            ProofScope::UniversalFunction => matches!(
                candidate_scope,
                ProofScope::UniversalFunction | ProofScope::UniversalTraceRefinement
            ),
            ProofScope::ReachableStateInvariant => matches!(
                candidate_scope,
                ProofScope::ReachableStateInvariant | ProofScope::UniversalTraceRefinement
            ),
            ProofScope::UniversalTraceRefinement => {
                candidate_scope == ProofScope::UniversalTraceRefinement
            }
        };
        if !satisfied {
            return Err(format!(
                "proof scope mismatch: deployment `{}` requires `{required}`, candidate provides `{candidate_scope}`",
                deployment.name
            ));
        }
    }
    Ok(())
}

fn check_candidate_hard_limits(
    deployment: &DeploymentUtility,
    breakdown: &CostScoreBreakdown,
    peak_cost: u64,
    candidate_scope: ProofScope,
) -> Result<(), String> {
    let mut reasons = Vec::new();
    if let Some(cap) = deployment.max_code_size {
        if breakdown.code_size_bytes > cap {
            reasons.push(format!(
                "code_size {}B > {}B cap",
                breakdown.code_size_bytes, cap
            ));
        }
    }
    if let Some(cap) = deployment.max_peak_cost {
        if peak_cost > cap {
            reasons.push(format!("peak_cost {peak_cost} > {cap} cap"));
        }
    }
    if let Some(cap) = deployment.max_fuel_cap {
        if breakdown.unit_fuel > cap {
            reasons.push(format!(
                "unit_fuel {} > {cap} fuel cap",
                breakdown.unit_fuel
            ));
        }
    }
    if let Err(scope_err) = check_scope_against_deployment(deployment, candidate_scope) {
        reasons.push(scope_err);
    }
    if reasons.is_empty() {
        Ok(())
    } else {
        Err(reasons.join("; "))
    }
}

fn record_joint_score_in_core(
    core: &mut Core,
    module_hash: Hash,
    proof_cost: ProofCostMetrics,
    spent: BudgetSpent,
    wall_ns: u64,
    label: &str,
) -> Result<(), JointCompileError> {
    let score = proof_cost.to_score_record(
        module_hash,
        JOINT_COMPILE_COST_SPLIT,
        1,
        1,
        spent.search_fuel,
        spent.rollout_fuel,
        wall_ns,
        label,
    );
    core.record_score(score)
        .map_err(|e| JointCompileError::CoreError(format!("record_score: {e}")))
}

fn holb_op_count_checked(holb: &[u8]) -> Result<usize, JointCompileError> {
    let mut arena = HolArena::new();
    let ops = decode_holb(&mut arena, holb)
        .map_err(|e| JointCompileError::ProofFailed(format!("decode_holb: {e:?}")))?;
    Ok(ops.len())
}

// ============================================================================
// Estimated Proof Costs for Joint Ranking & Certified Fragment Steering
// ============================================================================

fn estimated_bv8_proof_cost(
    spec_expr: &Bv8Expr,
    cand: &Bv8Candidate,
    archive: &JointCompileArchive,
) -> (Option<FragmentKind>, ProofCostMetrics) {
    if let Some(frag) = cand.certified_fragment {
        if archive.find_certified_proc(frag).is_some() {
            match frag {
                FragmentKind::MaskXorBv8
                    if spec_expr.check_mask_xor().is_ok() && cand.expr.check_mask_xor().is_ok() =>
                {
                    return (
                        Some(FragmentKind::MaskXorBv8),
                        ProofCostMetrics::new(1_200, 12_000, 1_000, 1_000),
                    );
                }
                FragmentKind::XorAffineBv8
                    if spec_expr.check_xor_affine().is_ok()
                        && cand.expr.check_xor_affine().is_ok() =>
                {
                    return (
                        Some(FragmentKind::XorAffineBv8),
                        ProofCostMetrics::new(5_500, 50_000, 5_000, 5_000),
                    );
                }
                _ => {}
            }
        }
    }
    // General 256-case brute force estimate
    (None, ProofCostMetrics::new(45_000, 350_000, 45_000, 45_000))
}

fn estimated_quad_z32_proof_cost(
    spec_expr: &QuadZ32Expr,
    cand: &QuadZ32Candidate,
    archive: &JointCompileArchive,
) -> (Option<FragmentKind>, ProofCostMetrics) {
    if let Some(FragmentKind::QuadPolyMod32) = cand.certified_fragment {
        if archive
            .find_certified_proc(FragmentKind::QuadPolyMod32)
            .is_some()
            && spec_expr.classify_degree().is_ok()
            && cand.expr.classify_degree().is_ok()
        {
            return (
                Some(FragmentKind::QuadPolyMod32),
                ProofCostMetrics::new(1_200, 14_000, 1_000, 1_000),
            );
        }
    }
    // General 32-case brute force estimate
    (None, ProofCostMetrics::new(6_500, 75_000, 6_500, 6_500))
}

// ============================================================================
// Demand-Driven Bridge Lemma Mining (PR-27 Integration)
// ============================================================================

fn collect_subexprs(expr: &WrappingI32Expr, out: &mut Vec<WrappingI32Expr>) {
    out.push(expr.clone());
    match expr {
        WrappingI32Expr::Var(_) | WrappingI32Expr::Const(_) => {}
        WrappingI32Expr::UnaryEqz(a) => collect_subexprs(a, out),
        WrappingI32Expr::BinOp { lhs, rhs, .. } => {
            collect_subexprs(lhs, out);
            collect_subexprs(rhs, out);
        }
    }
}

fn replace_subexpr_with_var0(
    expr: &WrappingI32Expr,
    target: &WrappingI32Expr,
) -> WrappingI32Expr {
    if expr == target {
        return WrappingI32Expr::Var(0);
    }
    match expr {
        WrappingI32Expr::Var(_) | WrappingI32Expr::Const(_) => expr.clone(),
        WrappingI32Expr::UnaryEqz(a) => {
            WrappingI32Expr::i32_eqz(replace_subexpr_with_var0(a, target))
        }
        WrappingI32Expr::BinOp { op, lhs, rhs } => WrappingI32Expr::bin(
            *op,
            replace_subexpr_with_var0(lhs, target),
            replace_subexpr_with_var0(rhs, target),
        ),
    }
}

fn op_profile_mask(expr: &WrappingI32Expr) -> u16 {
    match expr {
        WrappingI32Expr::Var(_) | WrappingI32Expr::Const(_) => 0,
        WrappingI32Expr::UnaryEqz(a) => {
            (1u16 << SymbolicAluOp::I32Eqz.to_tag()) | op_profile_mask(a)
        }
        WrappingI32Expr::BinOp { op, lhs, rhs } => {
            (1u16 << op.to_tag()) | op_profile_mask(lhs) | op_profile_mask(rhs)
        }
    }
}

/// Demand-driven lemma mining triggered when proof search for a strong wrapping-`i32`
/// candidate stalls: extracts recurring simplifiable subterm motifs from `spec_expr`,
/// proves the highest-leverage bridge lemma via PR-27 `search_proof_levin`, admits it
/// into `Core`, and registers it into `archive.lemma_library` + `archive.lemma_archive`.
fn mine_demand_bridge_lemmas(
    core: &mut Core,
    spec_expr: &WrappingI32Expr,
    archive: &mut JointCompileArchive,
    budget: TotalCompileBudget,
    spent: &mut BudgetSpent,
) -> Result<Vec<MinedBridgeLemmaRecord>, JointCompileError> {
    let mut subexprs = Vec::new();
    collect_subexprs(spec_expr, &mut subexprs);

    // Count recurring pattern frequencies (including direct single-var subterms AND
    // generalized patterns obtained by abstracting nested non-constant subterms to Var(0)).
    let mut freq: BTreeMap<WrappingI32Expr, usize> = BTreeMap::new();
    let root_nodes = spec_expr.node_count();

    for sub in &subexprs {
        let nc = sub.node_count();
        if nc < 5 || nc >= root_nodes {
            continue;
        }
        let fvs = sub.free_vars();
        if fvs.len() == 1 && fvs.contains(&0) {
            *freq.entry(sub.clone()).or_insert(0) += 1;
        }
        // Also abstract any strict sub-subexpression carrying Var(0) into Var(0), so
        // `M(M(x))` yields `M(Var(0))`!
        let mut inner_subs = Vec::new();
        collect_subexprs(sub, &mut inner_subs);
        for inner in inner_subs {
            if inner != *sub && inner.node_count() >= 3 && inner.free_vars().contains(&0) {
                let gen = replace_subexpr_with_var0(sub, &inner);
                if gen.node_count() >= 5 && gen.node_count() < nc && gen.free_vars().contains(&0) {
                    *freq.entry(gen).or_insert(0) += 1;
                }
            }
        }
    }

    let mut ranked: Vec<(usize, WrappingI32Expr, WrappingI32Expr, Vec<u32>)> = Vec::new();
    for (pat, count) in freq {
        if count < 2 || pat.node_count() > 24 {
            continue;
        }
        let binders: Vec<u32> = pat.free_vars().into_iter().collect();
        if binders.is_empty() || binders.len() > 2 {
            continue;
        }
        let rhs = simplify_wrapping_i32_foundational(&pat);
        if rhs.node_count() >= pat.node_count() {
            continue;
        }
        let reduction = pat.node_count().saturating_sub(rhs.node_count());
        let score = count.saturating_mul(reduction);
        ranked.push((score, pat, rhs, binders));
    }

    // Prefer highest total AST reduction, then smallest pattern (easiest bridge lemma to prove!).
    ranked.sort_by(|a, b| {
        b.0.cmp(&a.0)
            .then_with(|| a.1.node_count().cmp(&b.1.node_count()))
            .then_with(|| a.1.cmp(&b.1))
    });

    let mut mined = Vec::new();
    for (idx, (_, pat, rhs, binders)) in ranked.into_iter().take(3).enumerate() {
        let goal = ProofGoal::demand(
            format!("demand_bridge_{idx}"),
            "joint_compile_demand_miner",
            binders.clone(),
            pat.clone(),
            rhs.clone(),
        );
        let Ok(expected_hash) = goal.expected_thm_hash() else {
            continue;
        };
        if archive.lemma_library.contains_hash(&expected_hash) {
            continue;
        }

        let rem_prod = budget.remaining_cert_prod(spent) as usize;
        let rem_check = budget.remaining_check(spent) as usize;
        if rem_prod < 8 || rem_check < 8 {
            break;
        }
        let bridge_budget = LevinSearchBudget {
            max_total_search_steps: rem_prod.min(512),
            max_proof_ops: rem_check.min(512),
            ..LevinSearchBudget::default()
        };

        match search_proof_levin(&goal, &archive.lemma_library, bridge_budget) {
            ProofSearchOutcome::Proved(succ) => {
                let raw_prod_ops = succ.artifact.proof_op_count as u64;
                let (comp_holb, _, comp_ops) = compress_holb_ops(&succ.artifact.holb)
                    .unwrap_or_else(|_| (succ.artifact.holb.clone(), succ.artifact.proof_op_count, succ.artifact.proof_op_count));
                let check_ops = comp_ops as u64;

                if !budget.can_afford(spent, 0, raw_prod_ops, check_ops, 0) {
                    continue;
                }

                let adm = admit_proved_theorem(core, &comp_holb, Some(expected_hash))
                    .map_err(|e| JointCompileError::ProofFailed(format!("admit bridge lemma: {e}")))?;
                spent.cert_prod_fuel = spent.cert_prod_fuel.saturating_add(raw_prod_ops);
                if !adm.reused_existing_entry {
                    spent.check_fuel = spent.check_fuel.saturating_add(check_ops);
                }

                let inline_ops = estimate_inline_proof_ops(&pat, &rhs, &binders);
                let lemma = AdmittedLemma {
                    name: format!("demand_bridge_{idx}"),
                    thm_hash: adm.entry.thm_hash,
                    lhs_pattern: pat.clone(),
                    rhs_pattern: rhs.clone(),
                    binders: binders.clone(),
                    proof_op_count: comp_ops,
                    inline_proof_ops: inline_ops,
                    is_seed: false,
                };
                if lemma.saves_proof_ops_over_inline() {
                    let _ = archive.lemma_library.register_admitted(core, lemma.clone());
                    archive.lemma_archive.insert(LemmaEntry {
                        thm_hash: adm.entry.thm_hash,
                        label: lemma.name.clone(),
                        lhs: pat.to_string(),
                        rhs: rhs.to_string(),
                        binders: binders.clone(),
                        proof_op_count: comp_ops,
                        holb_bytes: comp_holb.len(),
                        metrics: LemmaMetrics {
                            proof_ops_saved: inline_ops.saturating_sub(lemma.ref_thm_inst_ops())
                                as u64,
                            ref_thm_reuse_count: 1,
                            generality: binders.len() as u32,
                            description_length: (pat.node_count() + rhs.node_count()) as u32,
                            novelty_niche: LemmaNiche {
                                op_profile: op_profile_mask(&pat),
                                arity: binders.len() as u8,
                                theory_signature: 1,
                                structural_class: LemmaStructuralClass::CompositionalBridge,
                            },
                        },
                        is_seed: false,
                    });
                    mined.push(MinedBridgeLemmaRecord {
                        name: lemma.name,
                        thm_hash: adm.entry.thm_hash,
                        lhs: pat.to_string(),
                        rhs: rhs.to_string(),
                        proof_ops: comp_ops,
                        holb_bytes: comp_holb.len(),
                    });
                    // One high-leverage bridge lemma is often enough; break and retry immediately!
                    break;
                }
            }
            ProofSearchOutcome::BudgetExhausted {
                total_search_steps, ..
            }
            | ProofSearchOutcome::Unproved {
                total_search_steps, ..
            } => {
                spent.cert_prod_fuel = spent
                    .cert_prod_fuel
                    .saturating_add(total_search_steps as u64);
            }
        }
    }

    Ok(mined)
}

// ============================================================================
// Core Unified Entry Points: `joint_compile` & `decoupled_compile`
// ============================================================================

/// Unified budgeted joint program-and-proof search: co-evolves implementation
/// structure and proof structure under `TotalCompileBudget`, preferring cheap PR-29
/// certified decision-procedure fragments when tight and triggering PR-27 demand-driven
/// lemma mining when a strong wrapping-`i32` candidate stalls proof search.
pub fn joint_compile(
    core: &mut Core,
    spec: &CompileSpec,
    deployment: &DeploymentUtility,
    archive: &mut JointCompileArchive,
    budget: TotalCompileBudget,
) -> Result<JointCompileReport, JointCompileError> {
    compile_dispatch(core, spec, deployment, archive, budget, CompileMode::Joint)
}

/// Decoupled generate-then-prove baseline: picks the fastest-looking runtime candidate
/// ignoring proof cost and certified fragment structure, then attempts general /
/// brute-force proof generation under the remaining budget without demand-driven mining.
pub fn decoupled_compile(
    core: &mut Core,
    spec: &CompileSpec,
    deployment: &DeploymentUtility,
    archive: &mut JointCompileArchive,
    budget: TotalCompileBudget,
) -> Result<JointCompileReport, JointCompileError> {
    compile_dispatch(
        core,
        spec,
        deployment,
        archive,
        budget,
        CompileMode::Decoupled,
    )
}

fn compile_dispatch(
    core: &mut Core,
    spec: &CompileSpec,
    deployment: &DeploymentUtility,
    archive: &mut JointCompileArchive,
    budget: TotalCompileBudget,
    mode: CompileMode,
) -> Result<JointCompileReport, JointCompileError> {
    match spec {
        CompileSpec::Bv8Algebraic {
            name,
            spec_expr,
            candidates,
        } => compile_bv8(core, name, spec_expr, candidates, deployment, archive, budget, mode),
        CompileSpec::QuadPolyMod32 {
            name,
            spec_expr,
            candidates,
        } => compile_quad_z32(core, name, spec_expr, candidates, deployment, archive, budget, mode),
        CompileSpec::WrappingI32 {
            name,
            binders,
            spec_expr,
            candidates,
            probes,
            exec_fuel_cap,
            per_goal_proof_op_cap,
            admit_wasm_io_obligation,
        } => compile_wrapping_i32(
            core,
            name,
            binders,
            spec_expr,
            candidates,
            probes,
            *exec_fuel_cap,
            *per_goal_proof_op_cap,
            *admit_wasm_io_obligation,
            deployment,
            archive,
            budget,
            mode,
        ),
    }
}

#[allow(clippy::too_many_arguments)]
fn compile_bv8(
    core: &mut Core,
    spec_name: &str,
    spec_expr: &Bv8Expr,
    candidates: &[Bv8Candidate],
    deployment: &DeploymentUtility,
    archive: &mut JointCompileArchive,
    budget: TotalCompileBudget,
    mode: CompileMode,
) -> Result<JointCompileReport, JointCompileError> {
    let t0 = Instant::now();
    let mut spent = BudgetSpent::default();
    let mut ruled_out = Vec::new();

    let probes: Vec<Vec<u8>> = [0u32, 1, 2, 4, 8, 16, 32, 64, 128, 255]
        .iter()
        .map(|x| x.to_le_bytes().to_vec())
        .collect();

    struct ScoredBv8<'a> {
        cand: &'a Bv8Candidate,
        breakdown: CostScoreBreakdown,
        peak: u64,
        frag: Option<FragmentKind>,
        est_proof: ProofCostMetrics,
        est_utility: i64,
    }

    let mut feasible = Vec::new();
    for cand in candidates {
        let eval_search_cost = 12u64;
        if !budget.can_afford(&spent, eval_search_cost, 0, 0, 0) {
            return Err(JointCompileError::BudgetExhausted {
                mode,
                spent,
                budget,
                detail: format!("exhausted search budget while scoring candidate `{}`", cand.id),
            });
        }
        spent.search_fuel = spent.search_fuel.saturating_add(eval_search_cost);

        let (bd, peak, _) = score_module_trace(&cand.wasm, &probes, 10_000, &archive.cost_model)
            .map_err(|e| JointCompileError::ProofFailed(e.to_string()))?;
        if let Err(reason) = check_candidate_hard_limits(deployment, &bd, peak, cand.proof_scope) {
            ruled_out.push((cand.id.clone(), reason));
            continue;
        }
        let (frag, est_proof) = match mode {
            CompileMode::Joint => estimated_bv8_proof_cost(spec_expr, cand, archive),
            CompileMode::Decoupled => (None, ProofCostMetrics::ZERO),
        };
        let est_utility = deployment.evaluate_with_proof_cost(&bd, peak, &est_proof);
        feasible.push(ScoredBv8 {
            cand,
            breakdown: bd,
            peak,
            frag,
            est_proof,
            est_utility,
        });
    }

    if feasible.is_empty() {
        return Err(JointCompileError::NoFeasibleCandidate { mode, ruled_out });
    }

    match mode {
        CompileMode::Decoupled => {
            // Generate-then-prove: pick fastest-looking runtime candidate ignoring proof cost!
            feasible.sort_by(|a, b| {
                a.breakdown
                    .total_cost
                    .cmp(&b.breakdown.total_cost)
                    .then_with(|| a.breakdown.code_size_bytes.cmp(&b.breakdown.code_size_bytes))
                    .then_with(|| a.cand.id.cmp(&b.cand.id))
            });
        }
        CompileMode::Joint => {
            // Joint: prioritize affordable certified-fragment candidates & joint utility!
            let rem = budget.remaining_total(&spent);
            feasible.sort_by(|a, b| {
                let a_aff = a.est_proof.total_proof_fuel() <= rem;
                let b_aff = b.est_proof.total_proof_fuel() <= rem;
                b_aff
                    .cmp(&a_aff)
                    .then_with(|| b.frag.is_some().cmp(&a.frag.is_some()))
                    .then_with(|| {
                        a.est_proof
                            .total_proof_fuel()
                            .cmp(&b.est_proof.total_proof_fuel())
                    })
                    .then_with(|| b.est_utility.cmp(&a.est_utility))
                    .then_with(|| a.breakdown.total_cost.cmp(&b.breakdown.total_cost))
                    .then_with(|| a.cand.id.cmp(&b.cand.id))
            });
        }
    }

    let dh = archive.decider_hashes.ok_or_else(|| {
        JointCompileError::ProofFailed(
            "Bv8Algebraic requires DeciderTheoryHashes in JointCompileArchive".to_owned(),
        )
    })?;

    let mut last_budget_err: Option<JointCompileError> = None;
    for item in feasible {
        let art: DeciderProofArtifact = match (mode, item.frag) {
            (CompileMode::Joint, Some(FragmentKind::MaskXorBv8)) => {
                let proc = archive
                    .find_certified_proc(FragmentKind::MaskXorBv8)
                    .expect("checked");
                prove_mask_xor_bv8_equiv_certified(core, &dh.bv8, proc, spec_expr, &item.cand.expr)
                    .map_err(|e| JointCompileError::ProofFailed(e.to_string()))?
            }
            (CompileMode::Joint, Some(FragmentKind::XorAffineBv8)) => {
                let proc = archive
                    .find_certified_proc(FragmentKind::XorAffineBv8)
                    .expect("checked");
                prove_xor_affine_bv8_equiv_certified(
                    core,
                    &dh.bv8,
                    proc,
                    spec_expr,
                    &item.cand.expr,
                )
                .map_err(|e| JointCompileError::ProofFailed(e.to_string()))?
            }
            _ => prove_bv8_equiv_brute_force(&dh.bv8, spec_expr, &item.cand.expr)
                .map_err(|e| JointCompileError::ProofFailed(e.to_string()))?,
        };

        let raw_prod_fuel = art.proof_op_count as u64;
        let (final_holb, final_ops) = if mode == CompileMode::Joint {
            let (ch, _, co) = compress_holb_ops(&art.holb)
                .unwrap_or_else(|_| (art.holb.clone(), art.proof_op_count, art.proof_op_count));
            (ch, co)
        } else {
            (art.holb.clone(), art.proof_op_count)
        };
        let check_fuel = final_ops as u64;
        let rollout_fuel = (item.cand.wasm.len() as u64) / 8 + 1;

        if !budget.can_afford(&spent, 0, raw_prod_fuel, check_fuel, rollout_fuel) {
            let mut attempted = spent;
            attempted.cert_prod_fuel = attempted.cert_prod_fuel.saturating_add(raw_prod_fuel);
            attempted.check_fuel = attempted.check_fuel.saturating_add(check_fuel);
            attempted.rollout_fuel = attempted.rollout_fuel.saturating_add(rollout_fuel);
            let err = JointCompileError::BudgetExhausted {
                mode,
                spent: attempted,
                budget,
                detail: format!(
                    "candidate `{}` strategy `{}` needs prod={raw_prod_fuel} + check={check_fuel} + rollout={rollout_fuel} (remaining={})",
                    item.cand.id,
                    art.strategy,
                    budget.remaining_total(&spent)
                ),
            };
            // Decoupled commits to its runtime-chosen candidate and stalls if proof exceeds budget!
            if mode == CompileMode::Decoupled {
                return Err(err);
            }
            last_budget_err = Some(err);
            continue;
        }

        let final_art = DeciderProofArtifact {
            holb: final_holb.clone(),
            proof_op_count: final_ops,
            ..art.clone()
        };
        let mod_hash = core
            .put_wasm(&item.cand.wasm)
            .map_err(|e| JointCompileError::CoreError(e.to_string()))?;
        let (thm_hash, _) = admit_decider_proof_artifact(core, &final_art)
            .map_err(|e| JointCompileError::ProofFailed(e.to_string()))?;

        spent.cert_prod_fuel = spent.cert_prod_fuel.saturating_add(raw_prod_fuel);
        spent.check_fuel = spent.check_fuel.saturating_add(check_fuel);
        spent.rollout_fuel = spent.rollout_fuel.saturating_add(rollout_fuel);

        let proof_cost = ProofCostMetrics::new(
            raw_prod_fuel,
            final_holb.len() as u64,
            check_fuel,
            final_ops as u64,
        );
        let utility_score =
            deployment.evaluate_with_proof_cost(&item.breakdown, item.peak, &proof_cost);
        let wall_ns = t0.elapsed().as_nanos().min(u64::MAX as u128) as u64;

        archive.plans.insert(JointArchiveEntry {
            plan: ArchivePlanEntry {
                id: item.cand.id.clone(),
                family: CandidateFamily::AlgebraicRules,
                emitter: EmitterKind::DirectNarrowWasm,
                module_hash: mod_hash,
                wasm: item.cand.wasm.clone(),
                metrics: PlanMetrics {
                    train_fuel: item.breakdown.unit_fuel,
                    code_size: item.cand.wasm.len(),
                    peak_pair_fuel: item.peak,
                    held_out_fuel: item.breakdown.unit_fuel,
                },
                sound_thm_hash: Some(thm_hash),
                resource_bound_thm_hash: None,
            },
            proof_cost,
        });
        record_joint_score_in_core(
            core,
            mod_hash,
            proof_cost,
            spent,
            wall_ns,
            &format!("{}:{}:{}", mode.as_str(), spec_name, item.cand.id),
        )?;

        return Ok(JointCompileReport {
            mode,
            spec_name: spec_name.to_owned(),
            champion_id: item.cand.id.clone(),
            champion_module_hash: mod_hash,
            champion_wasm: item.cand.wasm.clone(),
            runtime_fuel: item.breakdown.unit_fuel,
            peak_cost: item.peak,
            code_size: item.cand.wasm.len(),
            utility_score,
            proof_cost,
            spent,
            primary_thm_hash: thm_hash,
            implements_thm_hash: None,
            resource_bound_thm_hash: None,
            verified_scope: item.cand.proof_scope,
            used_certified_fragment: if mode == CompileMode::Joint {
                item.frag
            } else {
                None
            },
            proof_strategy: art.strategy.to_owned(),
            mined_lemmas: Vec::new(),
            ruled_out,
            wall_ns,
        });
    }

    Err(last_budget_err.unwrap_or(JointCompileError::NoFeasibleCandidate { mode, ruled_out }))
}

#[allow(clippy::too_many_arguments)]
fn compile_quad_z32(
    core: &mut Core,
    spec_name: &str,
    spec_expr: &QuadZ32Expr,
    candidates: &[QuadZ32Candidate],
    deployment: &DeploymentUtility,
    archive: &mut JointCompileArchive,
    budget: TotalCompileBudget,
    mode: CompileMode,
) -> Result<JointCompileReport, JointCompileError> {
    let t0 = Instant::now();
    let mut spent = BudgetSpent::default();
    let mut ruled_out = Vec::new();

    let probes: Vec<Vec<u8>> = [0u32, 1, 2, 7, 15, 31]
        .iter()
        .map(|x| x.to_le_bytes().to_vec())
        .collect();

    struct ScoredQuad<'a> {
        cand: &'a QuadZ32Candidate,
        breakdown: CostScoreBreakdown,
        peak: u64,
        frag: Option<FragmentKind>,
        est_proof: ProofCostMetrics,
        est_utility: i64,
    }

    let mut feasible = Vec::new();
    for cand in candidates {
        let eval_search_cost = 10u64;
        if !budget.can_afford(&spent, eval_search_cost, 0, 0, 0) {
            return Err(JointCompileError::BudgetExhausted {
                mode,
                spent,
                budget,
                detail: format!("exhausted search budget scoring `{}`", cand.id),
            });
        }
        spent.search_fuel = spent.search_fuel.saturating_add(eval_search_cost);

        let (bd, peak, _) = score_module_trace(&cand.wasm, &probes, 10_000, &archive.cost_model)
            .map_err(|e| JointCompileError::ProofFailed(e.to_string()))?;
        if let Err(reason) = check_candidate_hard_limits(deployment, &bd, peak, cand.proof_scope) {
            ruled_out.push((cand.id.clone(), reason));
            continue;
        }
        let (frag, est_proof) = match mode {
            CompileMode::Joint => estimated_quad_z32_proof_cost(spec_expr, cand, archive),
            CompileMode::Decoupled => (None, ProofCostMetrics::ZERO),
        };
        let est_utility = deployment.evaluate_with_proof_cost(&bd, peak, &est_proof);
        feasible.push(ScoredQuad {
            cand,
            breakdown: bd,
            peak,
            frag,
            est_proof,
            est_utility,
        });
    }

    if feasible.is_empty() {
        return Err(JointCompileError::NoFeasibleCandidate { mode, ruled_out });
    }

    match mode {
        CompileMode::Decoupled => {
            feasible.sort_by(|a, b| {
                a.breakdown
                    .total_cost
                    .cmp(&b.breakdown.total_cost)
                    .then_with(|| a.breakdown.code_size_bytes.cmp(&b.breakdown.code_size_bytes))
                    .then_with(|| a.cand.id.cmp(&b.cand.id))
            });
        }
        CompileMode::Joint => {
            let rem = budget.remaining_total(&spent);
            feasible.sort_by(|a, b| {
                let a_aff = a.est_proof.total_proof_fuel() <= rem;
                let b_aff = b.est_proof.total_proof_fuel() <= rem;
                b_aff
                    .cmp(&a_aff)
                    .then_with(|| b.frag.is_some().cmp(&a.frag.is_some()))
                    .then_with(|| {
                        a.est_proof
                            .total_proof_fuel()
                            .cmp(&b.est_proof.total_proof_fuel())
                    })
                    .then_with(|| b.est_utility.cmp(&a.est_utility))
                    .then_with(|| a.breakdown.total_cost.cmp(&b.breakdown.total_cost))
                    .then_with(|| a.cand.id.cmp(&b.cand.id))
            });
        }
    }

    let dh = archive.decider_hashes.ok_or_else(|| {
        JointCompileError::ProofFailed(
            "QuadPolyMod32 requires DeciderTheoryHashes in JointCompileArchive".to_owned(),
        )
    })?;

    let mut last_budget_err: Option<JointCompileError> = None;
    for item in feasible {
        let art = match (mode, item.frag) {
            (CompileMode::Joint, Some(FragmentKind::QuadPolyMod32)) => {
                let proc = archive
                    .find_certified_proc(FragmentKind::QuadPolyMod32)
                    .expect("checked");
                prove_quad_poly_mod32_equiv_certified(
                    core,
                    &dh.quad_z32,
                    proc,
                    spec_expr,
                    &item.cand.expr,
                )
                .map_err(|e| JointCompileError::ProofFailed(e.to_string()))?
            }
            _ => prove_quad_poly_mod32_equiv_brute_force(&dh.quad_z32, spec_expr, &item.cand.expr)
                .map_err(|e| JointCompileError::ProofFailed(e.to_string()))?,
        };

        let raw_prod_fuel = art.proof_op_count as u64;
        let (final_holb, final_ops) = if mode == CompileMode::Joint {
            let (ch, _, co) = compress_holb_ops(&art.holb)
                .unwrap_or_else(|_| (art.holb.clone(), art.proof_op_count, art.proof_op_count));
            (ch, co)
        } else {
            (art.holb.clone(), art.proof_op_count)
        };
        let check_fuel = final_ops as u64;
        let rollout_fuel = (item.cand.wasm.len() as u64) / 8 + 1;

        if !budget.can_afford(&spent, 0, raw_prod_fuel, check_fuel, rollout_fuel) {
            let mut attempted = spent;
            attempted.cert_prod_fuel = attempted.cert_prod_fuel.saturating_add(raw_prod_fuel);
            attempted.check_fuel = attempted.check_fuel.saturating_add(check_fuel);
            attempted.rollout_fuel = attempted.rollout_fuel.saturating_add(rollout_fuel);
            let err = JointCompileError::BudgetExhausted {
                mode,
                spent: attempted,
                budget,
                detail: format!(
                    "candidate `{}` strategy `{}` needs prod={raw_prod_fuel} + check={check_fuel} + rollout={rollout_fuel} (remaining={})",
                    item.cand.id,
                    art.strategy,
                    budget.remaining_total(&spent)
                ),
            };
            if mode == CompileMode::Decoupled {
                return Err(err);
            }
            last_budget_err = Some(err);
            continue;
        }

        let final_art = DeciderProofArtifact {
            holb: final_holb.clone(),
            proof_op_count: final_ops,
            ..art.clone()
        };
        let mod_hash = core
            .put_wasm(&item.cand.wasm)
            .map_err(|e| JointCompileError::CoreError(e.to_string()))?;
        let (thm_hash, _) = admit_decider_proof_artifact(core, &final_art)
            .map_err(|e| JointCompileError::ProofFailed(e.to_string()))?;

        spent.cert_prod_fuel = spent.cert_prod_fuel.saturating_add(raw_prod_fuel);
        spent.check_fuel = spent.check_fuel.saturating_add(check_fuel);
        spent.rollout_fuel = spent.rollout_fuel.saturating_add(rollout_fuel);

        let proof_cost = ProofCostMetrics::new(
            raw_prod_fuel,
            final_holb.len() as u64,
            check_fuel,
            final_ops as u64,
        );
        let utility_score =
            deployment.evaluate_with_proof_cost(&item.breakdown, item.peak, &proof_cost);
        let wall_ns = t0.elapsed().as_nanos().min(u64::MAX as u128) as u64;

        archive.plans.insert(JointArchiveEntry {
            plan: ArchivePlanEntry {
                id: item.cand.id.clone(),
                family: CandidateFamily::AlgebraicRules,
                emitter: EmitterKind::DirectNarrowWasm,
                module_hash: mod_hash,
                wasm: item.cand.wasm.clone(),
                metrics: PlanMetrics {
                    train_fuel: item.breakdown.unit_fuel,
                    code_size: item.cand.wasm.len(),
                    peak_pair_fuel: item.peak,
                    held_out_fuel: item.breakdown.unit_fuel,
                },
                sound_thm_hash: Some(thm_hash),
                resource_bound_thm_hash: None,
            },
            proof_cost,
        });
        record_joint_score_in_core(
            core,
            mod_hash,
            proof_cost,
            spent,
            wall_ns,
            &format!("{}:{}:{}", mode.as_str(), spec_name, item.cand.id),
        )?;

        return Ok(JointCompileReport {
            mode,
            spec_name: spec_name.to_owned(),
            champion_id: item.cand.id.clone(),
            champion_module_hash: mod_hash,
            champion_wasm: item.cand.wasm.clone(),
            runtime_fuel: item.breakdown.unit_fuel,
            peak_cost: item.peak,
            code_size: item.cand.wasm.len(),
            utility_score,
            proof_cost,
            spent,
            primary_thm_hash: thm_hash,
            implements_thm_hash: None,
            resource_bound_thm_hash: None,
            verified_scope: item.cand.proof_scope,
            used_certified_fragment: if mode == CompileMode::Joint {
                item.frag
            } else {
                None
            },
            proof_strategy: art.strategy.to_owned(),
            mined_lemmas: Vec::new(),
            ruled_out,
            wall_ns,
        });
    }

    Err(last_budget_err.unwrap_or(JointCompileError::NoFeasibleCandidate { mode, ruled_out }))
}

#[allow(clippy::too_many_arguments)]
fn compile_wrapping_i32(
    core: &mut Core,
    spec_name: &str,
    binders: &[u32],
    spec_expr: &WrappingI32Expr,
    explicit_candidates: &[WrappingI32Candidate],
    probes: &[u32],
    exec_fuel_cap: u64,
    per_goal_proof_op_cap: Option<usize>,
    admit_wasm_io_obligation: bool,
    deployment: &DeploymentUtility,
    archive: &mut JointCompileArchive,
    budget: TotalCompileBudget,
    mode: CompileMode,
) -> Result<JointCompileReport, JointCompileError> {
    let t0 = Instant::now();
    let mut spent = BudgetSpent::default();
    let mut ruled_out = Vec::new();
    let mut mined_lemmas = Vec::new();

    // Step 1: Candidate generation (explicit list OR baseline + e-graph extraction).
    let candidates: Vec<WrappingI32Candidate> = if !explicit_candidates.is_empty() {
        explicit_candidates.to_vec()
    } else {
        let prior_lemmas: Vec<PriorLemmaSpec> = if mode == CompileMode::Joint {
            archive
                .lemma_library
                .lemmas()
                .iter()
                .map(|l| PriorLemmaSpec {
                    thm_hash: l.thm_hash,
                    lhs_pattern: l.lhs_pattern.clone(),
                    rhs_pattern: l.rhs_pattern.clone(),
                    binders: l.binders.clone(),
                })
                .collect()
        } else {
            Vec::new()
        };

        // Decoupled runs full unbudgeted saturation (16 iters, 2000 nodes);
        // Joint uses incremental budgeted saturation (3 iters, 256 nodes) with archive lemmas.
        let (max_iters, max_nodes, sat_search_cost) = match mode {
            CompileMode::Joint => (3usize, 256usize, 18u64),
            CompileMode::Decoupled => (16usize, 2000usize, 96u64),
        };
        if !budget.can_afford(&spent, sat_search_cost, 0, 0, 0) {
            return Err(JointCompileError::BudgetExhausted {
                mode,
                spent,
                budget,
                detail: "exhausted search budget before e-graph extraction".to_owned(),
            });
        }
        spent.search_fuel = spent.search_fuel.saturating_add(sat_search_cost);

        let rw = optimize_wrapping_i32(
            spec_expr,
            binders,
            ArithDomain::ExactWrappingI32,
            &prior_lemmas,
            &WrappingI32CostModel::default(),
            max_iters,
            max_nodes,
        )
        .map_err(JointCompileError::ProofFailed)?;

        let mut list = Vec::new();
        let scope = if admit_wasm_io_obligation {
            ProofScope::FiniteDomain
        } else {
            ProofScope::UniversalFunction
        };
        if rw.extracted != *spec_expr {
            list.push(WrappingI32Candidate {
                id: format!("{spec_name}_extracted"),
                expr: rw.extracted,
                wasm_override: None,
                proof_scope: scope,
            });
        }
        list.push(WrappingI32Candidate {
            id: format!("{spec_name}_baseline"),
            expr: spec_expr.clone(),
            wasm_override: None,
            proof_scope: scope,
        });
        list
    };

    // Lower baseline once for emitted-byte equivalence checking.
    let baseline_plan = lower_wrapping_i32_expr(
        format!("{spec_name}_baseline_ref"),
        spec_expr,
        binders,
    )
    .map_err(|e| JointCompileError::ProofFailed(e.to_string()))?;
    let probe_inputs: Vec<Vec<u8>> = probes.iter().map(|x| x.to_le_bytes().to_vec()).collect();

    struct ScoredW32 {
        cand: WrappingI32Candidate,
        wasm: Vec<u8>,
        breakdown: CostScoreBreakdown,
        peak: u64,
        est_proof_ops: u64,
    }

    let mut feasible = Vec::new();
    for cand in candidates {
        let eval_cost = 6u64;
        if !budget.can_afford(&spent, eval_cost, 0, 0, 0) {
            return Err(JointCompileError::BudgetExhausted {
                mode,
                spent,
                budget,
                detail: format!("exhausted search budget lowering `{}`", cand.id),
            });
        }
        spent.search_fuel = spent.search_fuel.saturating_add(eval_cost);

        let wasm = match &cand.wasm_override {
            Some(w) => w.clone(),
            None => lower_wrapping_i32_expr(&cand.id, &cand.expr, binders)
                .map_err(|e| JointCompileError::ProofFailed(e.to_string()))?
                .wasm,
        };
        let (bd, peak, _) =
            score_module_trace(&wasm, &probe_inputs, exec_fuel_cap, &archive.cost_model)
                .map_err(|e| JointCompileError::ProofFailed(e.to_string()))?;
        if let Err(reason) = check_candidate_hard_limits(deployment, &bd, peak, cand.proof_scope) {
            ruled_out.push((cand.id.clone(), reason));
            continue;
        }
        let est_proof_ops = if cand.expr == *spec_expr {
            1
        } else {
            (spec_expr.node_count().saturating_mul(6)).max(12) as u64
        };
        feasible.push(ScoredW32 {
            cand,
            wasm,
            breakdown: bd,
            peak,
            est_proof_ops,
        });
    }

    if feasible.is_empty() {
        return Err(JointCompileError::NoFeasibleCandidate { mode, ruled_out });
    }

    match mode {
        CompileMode::Decoupled => {
            feasible.sort_by(|a, b| {
                a.breakdown
                    .total_cost
                    .cmp(&b.breakdown.total_cost)
                    .then_with(|| a.breakdown.code_size_bytes.cmp(&b.breakdown.code_size_bytes))
                    .then_with(|| a.cand.id.cmp(&b.cand.id))
            });
        }
        CompileMode::Joint => {
            let rem = budget.remaining_total(&spent);
            feasible.sort_by(|a, b| {
                let a_aff = a.est_proof_ops.saturating_mul(2) <= rem;
                let b_aff = b.est_proof_ops.saturating_mul(2) <= rem;
                b_aff
                    .cmp(&a_aff)
                    .then_with(|| a.breakdown.total_cost.cmp(&b.breakdown.total_cost))
                    .then_with(|| a.est_proof_ops.cmp(&b.est_proof_ops))
                    .then_with(|| a.cand.id.cmp(&b.cand.id))
            });
        }
    }

    let mut last_err: Option<JointCompileError> = None;
    for item in feasible {
        let goal = ProofGoal::demand(
            format!("{}:{}", spec_name, item.cand.id),
            mode.as_str(),
            binders.to_vec(),
            spec_expr.clone(),
            item.cand.expr.clone(),
        );
        let expected_sym_hash = goal
            .expected_thm_hash()
            .map_err(|e| JointCompileError::ProofFailed(format!("expected_thm_hash: {e:?}")))?;

        let rem_prod = budget.remaining_cert_prod(&spent) as usize;
        let rem_check = budget.remaining_check(&spent) as usize;
        let max_ops_cap = per_goal_proof_op_cap
            .map_or(rem_check, |cap| cap.min(rem_check))
            .min(8_192);
        let max_steps_cap = per_goal_proof_op_cap
            .map_or(rem_prod, |cap| cap.min(rem_prod))
            .min(4_096);

        let search_budget = LevinSearchBudget {
            max_total_search_steps: max_steps_cap,
            max_proof_ops: max_ops_cap,
            ..LevinSearchBudget::default()
        };

        // Decoupled searches with an EMPTY lemma library (no RefThm archive steering, no mining);
        // Joint uses `archive.lemma_library` AND triggers demand-driven bridge mining on stall!
        let empty_lib = LemmaLibrary::new();
        let initial_lib = match mode {
            CompileMode::Joint => &archive.lemma_library,
            CompileMode::Decoupled => &empty_lib,
        };

        let first_attempt = search_proof_levin(&goal, initial_lib, search_budget);
        let (winning_art, winning_strategy, attempt_prod_steps) = match first_attempt {
            ProofSearchOutcome::Proved(succ) => (
                succ.artifact,
                format!("levin:{}", succ.winning_tactic.as_str()),
                succ.total_search_steps as u64,
            ),
            ProofSearchOutcome::BudgetExhausted {
                total_search_steps, ..
            } => {
                spent.cert_prod_fuel = spent
                    .cert_prod_fuel
                    .saturating_add(total_search_steps as u64);

                if mode == CompileMode::Decoupled {
                    return Err(JointCompileError::BudgetExhausted {
                        mode,
                        spent,
                        budget,
                        detail: format!(
                            "decoupled proof search stalled on `{}` (steps={total_search_steps}, max_ops={max_ops_cap})",
                            item.cand.id
                        ),
                    });
                }

                // Demand-driven lemma mining triggered on stall!
                let newly_mined =
                    mine_demand_bridge_lemmas(core, spec_expr, archive, budget, &mut spent)?;
                if newly_mined.is_empty() {
                    last_err = Some(JointCompileError::BudgetExhausted {
                        mode,
                        spent,
                        budget,
                        detail: format!(
                            "joint proof search stalled on `{}` and no bridge lemma applied",
                            item.cand.id
                        ),
                    });
                    continue;
                }
                mined_lemmas.extend(newly_mined);

                // Retry the stalled candidate with the newly mined bridge lemma in `LemmaLibrary`!
                let retry_prod = budget.remaining_cert_prod(&spent) as usize;
                let retry_check = budget.remaining_check(&spent) as usize;
                let retry_budget = LevinSearchBudget {
                    max_total_search_steps: per_goal_proof_op_cap
                        .map_or(retry_prod, |c| c.min(retry_prod))
                        .min(4_096),
                    max_proof_ops: per_goal_proof_op_cap
                        .map_or(retry_check, |c| c.min(retry_check))
                        .min(8_192),
                    ..LevinSearchBudget::default()
                };
                match search_proof_levin(&goal, &archive.lemma_library, retry_budget) {
                    ProofSearchOutcome::Proved(succ) => (
                        succ.artifact,
                        format!("demand_mined_levin:{}", succ.winning_tactic.as_str()),
                        succ.total_search_steps as u64,
                    ),
                    ProofSearchOutcome::BudgetExhausted {
                        total_search_steps: s2,
                        ..
                    } => {
                        spent.cert_prod_fuel = spent.cert_prod_fuel.saturating_add(s2 as u64);
                        last_err = Some(JointCompileError::BudgetExhausted {
                            mode,
                            spent,
                            budget,
                            detail: format!(
                                "joint retry after lemma mining exhausted budget on `{}`",
                                item.cand.id
                            ),
                        });
                        continue;
                    }
                    ProofSearchOutcome::Unproved { reason, .. } => {
                        last_err = Some(JointCompileError::ProofFailed(reason));
                        continue;
                    }
                }
            }
            ProofSearchOutcome::Unproved { reason, .. } => {
                last_err = Some(JointCompileError::ProofFailed(reason));
                continue;
            }
        };

        let raw_sym_prod_fuel = (winning_art.proof_op_count as u64).max(attempt_prod_steps);
        let (final_sym_holb, final_sym_ops) = if mode == CompileMode::Joint {
            let (ch, _, co) = compress_holb_ops(&winning_art.holb).unwrap_or_else(|_| {
                (
                    winning_art.holb.clone(),
                    winning_art.proof_op_count,
                    winning_art.proof_op_count,
                )
            });
            (ch, co)
        } else {
            (winning_art.holb.clone(), winning_art.proof_op_count)
        };
        let sym_check_fuel = final_sym_ops as u64;
        let rollout_fuel = (item.wasm.len() as u64) / 8 + 1;

        if !budget.can_afford(&spent, 0, raw_sym_prod_fuel, sym_check_fuel, rollout_fuel) {
            let mut attempted = spent;
            attempted.cert_prod_fuel = attempted.cert_prod_fuel.saturating_add(raw_sym_prod_fuel);
            attempted.check_fuel = attempted.check_fuel.saturating_add(sym_check_fuel);
            attempted.rollout_fuel = attempted.rollout_fuel.saturating_add(rollout_fuel);
            let err = JointCompileError::BudgetExhausted {
                mode,
                spent: attempted,
                budget,
                detail: format!(
                    "symbolic proof for `{}` exceeds budget (prod={raw_sym_prod_fuel}, check={sym_check_fuel})",
                    item.cand.id
                ),
            };
            if mode == CompileMode::Decoupled {
                return Err(err);
            }
            last_err = Some(err);
            continue;
        }

        // Validate emitted `.wasm` bytes against baseline on probes!
        let val_rep = validate_emitted_wrapping_i32_bytes(
            &baseline_plan.wasm,
            &item.wasm,
            spec_expr,
            &item.cand.expr,
            probes,
            exec_fuel_cap,
        )
        .map_err(|e| JointCompileError::ProofFailed(format!("emitted wasm validation: {e}")))?;

        let mod_hash = core
            .put_wasm(&item.wasm)
            .map_err(|e| JointCompileError::CoreError(e.to_string()))?;
        let sym_adm = admit_proved_theorem(core, &final_sym_holb, Some(expected_sym_hash))
            .map_err(|e| JointCompileError::ProofFailed(format!("admit symbolic thm: {e}")))?;

        let mut total_cert_prod = raw_sym_prod_fuel;
        let mut total_check = if sym_adm.reused_existing_entry {
            0
        } else {
            sym_check_fuel
        };
        let mut total_holb_bytes = final_sym_holb.len() as u64;
        let mut total_replay_ops = final_sym_ops as u64;

        let (impl_thm_hash, rb_thm_hash, final_scope) = if admit_wasm_io_obligation {
            let io_adm = admit_io_table_certified(
                core,
                C_WRAPPING_I32_IO_SPEC,
                mod_hash,
                &val_rep.probe_cases,
                val_rep.extracted_max_fuel,
                mode == CompileMode::Joint,
            )
            .map_err(JointCompileError::ProofFailed)?;

            total_cert_prod = total_cert_prod.saturating_add(io_adm.cert_prod_ops);
            total_check = total_check.saturating_add(io_adm.replay_proof_ops);
            total_holb_bytes = total_holb_bytes.saturating_add(io_adm.holb_bytes);
            total_replay_ops = total_replay_ops.saturating_add(io_adm.replay_proof_ops);

            if !budget.can_afford(&spent, 0, total_cert_prod, total_check, rollout_fuel) {
                let mut attempted = spent;
                attempted.cert_prod_fuel = attempted.cert_prod_fuel.saturating_add(total_cert_prod);
                attempted.check_fuel = attempted.check_fuel.saturating_add(total_check);
                attempted.rollout_fuel = attempted.rollout_fuel.saturating_add(rollout_fuel);
                return Err(JointCompileError::BudgetExhausted {
                    mode,
                    spent: attempted,
                    budget,
                    detail: format!(
                        "IO-table certification for `{}` exceeded budget (prod={total_cert_prod}, check={total_check})",
                        item.cand.id
                    ),
                });
            }

            // Verify exact `Obligation::for_io_table` against `Core`!
            let mut ob = Obligation::for_io_table(
                spec_name.to_lowercase(),
                WasmAbi::Narrow,
                C_WRAPPING_I32_IO_SPEC,
                &val_rep.probe_cases,
                None,
                None,
                mod_hash,
                val_rep.extracted_max_fuel,
                exec_fuel_cap,
            )
            .map_err(|e| JointCompileError::ProofFailed(format!("build IO obligation: {e}")))?;
            ob.fuel_policy.require_resource_bound = true;

            let check_entry = ArchivePlanEntry {
                id: item.cand.id.clone(),
                family: CandidateFamily::AlgebraicRules,
                emitter: EmitterKind::DirectNarrowWasm,
                module_hash: mod_hash,
                wasm: item.wasm.clone(),
                metrics: PlanMetrics {
                    train_fuel: item.breakdown.unit_fuel,
                    code_size: item.wasm.len(),
                    peak_pair_fuel: item.peak,
                    held_out_fuel: item.breakdown.unit_fuel,
                },
                sound_thm_hash: Some(io_adm.implements_thm_hash),
                resource_bound_thm_hash: Some(io_adm.resource_bound_thm_hash),
            };
            let verified = deployment
                .check_obligation(core, &check_entry, &ob)
                .map_err(|e| {
                    JointCompileError::ProofFailed(format!("deployment obligation check failed: {e}"))
                })?;

            (
                Some(io_adm.implements_thm_hash),
                Some(io_adm.resource_bound_thm_hash),
                verified.scope,
            )
        } else {
            (None, None, item.cand.proof_scope)
        };

        // Ensure all admitted theorems used allowed foundational axioms only.
        for e in core.entries() {
            if (e.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS) != 0 {
                return Err(JointCompileError::ProofFailed(format!(
                    "forbidden axiom bits 0x{:x} in admitted entry {}",
                    e.used_axioms, e.entry_id
                )));
            }
        }

        spent.cert_prod_fuel = spent.cert_prod_fuel.saturating_add(total_cert_prod);
        spent.check_fuel = spent.check_fuel.saturating_add(total_check);
        spent.rollout_fuel = spent.rollout_fuel.saturating_add(rollout_fuel);

        let proof_cost = ProofCostMetrics::new(
            total_cert_prod,
            total_holb_bytes,
            total_check,
            total_replay_ops,
        );
        let utility_score =
            deployment.evaluate_with_proof_cost(&item.breakdown, item.peak, &proof_cost);
        let wall_ns = t0.elapsed().as_nanos().min(u64::MAX as u128) as u64;

        archive.plans.insert(JointArchiveEntry {
            plan: ArchivePlanEntry {
                id: item.cand.id.clone(),
                family: CandidateFamily::AlgebraicRules,
                emitter: EmitterKind::DirectNarrowWasm,
                module_hash: mod_hash,
                wasm: item.wasm.clone(),
                metrics: PlanMetrics {
                    train_fuel: item.breakdown.unit_fuel,
                    code_size: item.wasm.len(),
                    peak_pair_fuel: item.peak,
                    held_out_fuel: item.breakdown.unit_fuel,
                },
                sound_thm_hash: impl_thm_hash.or(Some(sym_adm.entry.thm_hash)),
                resource_bound_thm_hash: rb_thm_hash,
            },
            proof_cost,
        });
        record_joint_score_in_core(
            core,
            mod_hash,
            proof_cost,
            spent,
            wall_ns,
            &format!("{}:{}:{}", mode.as_str(), spec_name, item.cand.id),
        )?;

        return Ok(JointCompileReport {
            mode,
            spec_name: spec_name.to_owned(),
            champion_id: item.cand.id,
            champion_module_hash: mod_hash,
            champion_wasm: item.wasm,
            runtime_fuel: item.breakdown.unit_fuel,
            peak_cost: item.peak,
            code_size: item.breakdown.code_size_bytes,
            utility_score,
            proof_cost,
            spent,
            primary_thm_hash: sym_adm.entry.thm_hash,
            implements_thm_hash: impl_thm_hash,
            resource_bound_thm_hash: rb_thm_hash,
            verified_scope: final_scope,
            used_certified_fragment: None,
            proof_strategy: winning_strategy,
            mined_lemmas,
            ruled_out,
            wall_ns,
        });
    }

    Err(last_err.unwrap_or(JointCompileError::NoFeasibleCandidate { mode, ruled_out }))
}

/// Runs `joint_compile` and `decoupled_compile` side-by-side in fresh isolated `Core`
/// instances under the exact same `TotalCompileBudget` and `DeploymentUtility`.
pub fn compare_joint_vs_decoupled(
    spec: &CompileSpec,
    deployment: &DeploymentUtility,
    budget: TotalCompileBudget,
    init_deciders: bool,
) -> Result<JointVsDecoupledComparison, String> {
    let mut core_joint = Core::in_memory();
    let mut core_decoupled = Core::in_memory();
    let mut arch_joint = if init_deciders {
        JointCompileArchive::with_deciders(&mut core_joint)?
    } else {
        JointCompileArchive::new()
    };
    let mut arch_decoupled = if init_deciders {
        JointCompileArchive::with_deciders(&mut core_decoupled)?
    } else {
        JointCompileArchive::new()
    };

    let joint = joint_compile(&mut core_joint, spec, deployment, &mut arch_joint, budget);
    let decoupled = decoupled_compile(
        &mut core_decoupled,
        spec,
        deployment,
        &mut arch_decoupled,
        budget,
    );

    Ok(JointVsDecoupledComparison {
        spec_name: spec.name().to_owned(),
        budget,
        joint,
        decoupled,
    })
}

/// Helper verifying that a compiled `.holb` proof count is strictly tracked.
pub fn count_holb_ops(holb: &[u8]) -> Result<usize, JointCompileError> {
    holb_op_count_checked(holb)
}

#[cfg(test)]
mod tests {
    use super::*;
    use archive_policy::ProofCostWeights;

    #[test]
    fn positive_1_joint_solves_tight_budget_where_decoupled_stalls_and_beats_total_budget() {
        let bv8_spec = default_bv8_fragment_workload().expect("bv8 workload");
        let deployment = DeploymentUtility::throughput(1_000_000, 10)
            .with_required_scope(ProofScope::UniversalFunction)
            .with_proof_cost_weights(ProofCostWeights::balanced());

        // 1a. Tight budget: joint succeeds via certified MaskXorBv8 decider, decoupled stalls!
        let tight_budget = TotalCompileBudget::from_total(10_000);
        let tight_cmp = compare_joint_vs_decoupled(&bv8_spec, &deployment, tight_budget, true)
            .expect("tight cmp");
        let joint_tight = tight_cmp
            .joint
            .expect("joint_compile must succeed under tight budget=10_000");
        let dec_tight_err = tight_cmp
            .decoupled
            .expect_err("decoupled_compile must stall under tight budget=10_000");
        assert!(matches!(
            dec_tight_err,
            JointCompileError::BudgetExhausted {
                mode: CompileMode::Decoupled,
                ..
            }
        ));
        assert_eq!(
            joint_tight.used_certified_fragment,
            Some(FragmentKind::MaskXorBv8)
        );
        assert!(joint_tight.spent.compile_total() <= tight_budget.total_budget);

        // 1b. Generous budget: both succeed, bit-identical thm_hash, joint strictly beats decoupled!
        let generous_budget = TotalCompileBudget::from_total(500_000);
        let gen_cmp = compare_joint_vs_decoupled(&bv8_spec, &deployment, generous_budget, true)
            .expect("generous cmp");
        let joint_gen = gen_cmp.joint.expect("joint generous");
        let dec_gen = gen_cmp.decoupled.expect("decoupled generous");
        assert_eq!(
            joint_gen.primary_thm_hash, dec_gen.primary_thm_hash,
            "joint and decoupled must certify the bit-identical C_EQUIV_BV8 theorem"
        );
        assert!(
            joint_gen.spent.compile_total() < dec_gen.spent.compile_total(),
            "joint compile_total ({}) must strictly beat decoupled ({})",
            joint_gen.spent.compile_total(),
            dec_gen.spent.compile_total()
        );
        println!(
            "PR-30 BV8 JOINT vs DECOUPLED (generous): joint total={} (search={} prod={} check={} ops={}) vs decoupled total={} (search={} prod={} check={} ops={}) | ratio={:.2}x",
            joint_gen.spent.compile_total(),
            joint_gen.spent.search_fuel,
            joint_gen.spent.cert_prod_fuel,
            joint_gen.spent.check_fuel,
            joint_gen.proof_cost.replay_proof_ops,
            dec_gen.spent.compile_total(),
            dec_gen.spent.search_fuel,
            dec_gen.spent.cert_prod_fuel,
            dec_gen.spent.check_fuel,
            dec_gen.proof_cost.replay_proof_ops,
            dec_gen.spent.compile_total() as f64 / joint_gen.spent.compile_total().max(1) as f64,
        );

        // 1c. Also verify QuadPolyMod32 fragment steering (tight stall + generous win)!
        let quad_spec = default_quad_z32_fragment_workload().expect("quad workload");
        let q_tight = compare_joint_vs_decoupled(
            &quad_spec,
            &deployment,
            TotalCompileBudget::from_total(6_000),
            true,
        )
        .expect("quad tight");
        assert!(
            q_tight.joint.is_ok(),
            "joint must solve QuadPolyMod32 under tight budget=6_000: {:?}",
            q_tight.joint
        );
        assert!(
            matches!(
                q_tight.decoupled,
                Err(JointCompileError::BudgetExhausted { .. })
            ),
            "decoupled must stall on QuadPolyMod32 under tight budget=6_000"
        );

        let q_gen = compare_joint_vs_decoupled(
            &quad_spec,
            &deployment,
            TotalCompileBudget::from_total(100_000),
            true,
        )
        .expect("quad generous");
        let qj = q_gen.joint.expect("qj");
        let qd = q_gen.decoupled.expect("qd");
        assert_eq!(qj.primary_thm_hash, qd.primary_thm_hash);
        assert!(qj.spent.compile_total() < qd.spent.compile_total());
        println!(
            "PR-30 QUAD32 JOINT vs DECOUPLED (generous): joint total={} vs decoupled total={} | ratio={:.2}x",
            qj.spent.compile_total(),
            qd.spent.compile_total(),
            qd.spent.compile_total() as f64 / qj.spent.compile_total().max(1) as f64,
        );
    }

    #[test]
    fn positive_2_demand_driven_lemma_mining_unblocks_stalled_wrapping_i32_proof() {
        let spec = default_demand_mining_wrapping_i32_workload();
        let deployment = DeploymentUtility::throughput(1_000_000, 8)
            .with_required_scope(ProofScope::UniversalFunction)
            .with_proof_cost_weights(ProofCostWeights::balanced());

        // Under per_goal_proof_op_cap = Some(140), decoupled stalls without the bridge lemma,
        // while joint_compile triggers demand-driven lemma mining, proves M(v0) = v0, and unblocks!
        let budget = TotalCompileBudget::from_total(1_500);
        let cmp = compare_joint_vs_decoupled(&spec, &deployment, budget, false).expect("cmp");
        let dec_err = cmp
            .decoupled
            .expect_err("decoupled must stall without mined bridge lemma");
        assert!(matches!(
            dec_err,
            JointCompileError::BudgetExhausted {
                mode: CompileMode::Decoupled,
                ..
            }
        ));

        let joint_ok = cmp
            .joint
            .expect("joint_compile must unblock stalled proof via demand-driven lemma mining");
        assert!(
            !joint_ok.mined_lemmas.is_empty(),
            "joint_compile must record at least one demand-mined bridge lemma"
        );
        assert!(
            joint_ok.proof_strategy.starts_with("demand_mined_levin:"),
            "expected demand_mined_levin strategy, got {}",
            joint_ok.proof_strategy
        );

        // Also compare with generous budget (no per-goal cap) where decoupled succeeds inline!
        let mut generous_spec = spec;
        if let CompileSpec::WrappingI32 {
            ref mut per_goal_proof_op_cap,
            ..
        } = generous_spec
        {
            // Keep cap for joint? No — test BOTH on the exact same spec with cap=Some(160)
            // vs cap=None on decoupled so we verify total budget savings too!
            *per_goal_proof_op_cap = None;
        }
        let mut core_dec = Core::in_memory();
        let mut arch_dec = JointCompileArchive::new();
        let dec_unblocked = decoupled_compile(
            &mut core_dec,
            &generous_spec,
            &deployment,
            &mut arch_dec,
            TotalCompileBudget::from_total(50_000),
        )
        .expect("decoupled inline succeeds with generous uncapped budget");

        assert_eq!(joint_ok.primary_thm_hash, dec_unblocked.primary_thm_hash);
        assert!(
            joint_ok.spent.compile_total() < dec_unblocked.spent.compile_total(),
            "demand-mined joint ({}) must use strictly less total budget than inline decoupled ({})",
            joint_ok.spent.compile_total(),
            dec_unblocked.spent.compile_total()
        );
        println!(
            "PR-30 DEMAND MINING: mined={} bridge lemma(s) | joint total={} vs inline decoupled total={}",
            joint_ok.mined_lemmas.len(),
            joint_ok.spent.compile_total(),
            dec_unblocked.spent.compile_total(),
        );
    }

    #[test]
    fn negative_1_joint_compile_rejects_candidates_violating_deployment_contract_limits() {
        let mut spec = default_bv8_fragment_workload().expect("bv8");
        // Make every certified candidate violate a strict max_code_size cap (e.g., 16B)
        // OR violate max_peak_cost / max_fuel_cap / ProofScope!
        let mut core = Core::in_memory();
        let mut archive = JointCompileArchive::with_deciders(&mut core).expect("arch");

        // 1. max_code_size violation even with ultra-tight ProofCostWeights:
        let tiny_size_deploy = DeploymentUtility::compact(16, 1_000_000, 10)
            .with_proof_cost_weights(ProofCostWeights::proof_tight());
        let err_size = joint_compile(
            &mut core,
            &spec,
            &tiny_size_deploy,
            &mut archive,
            TotalCompileBudget::from_total(100_000),
        )
        .expect_err("must reject all candidates exceeding max_code_size=16B");
        assert!(matches!(
            err_size,
            JointCompileError::NoFeasibleCandidate { .. }
        ));
        assert!(err_size.to_string().contains("16B cap"));

        // 2. max_peak_cost violation:
        let tight_peak_deploy = DeploymentUtility::low_latency(1, 1_000_000, 10)
            .with_proof_cost_weights(ProofCostWeights::proof_tight());
        let err_peak = joint_compile(
            &mut core,
            &spec,
            &tight_peak_deploy,
            &mut archive,
            TotalCompileBudget::from_total(100_000),
        )
        .expect_err("must reject all candidates exceeding max_peak_cost=1");
        assert!(err_peak.to_string().contains("1 cap"));

        // 3. max_fuel_cap violation:
        let tight_fuel_deploy = DeploymentUtility::throughput(1_000_000, 10)
            .with_max_fuel_cap(5)
            .with_proof_cost_weights(ProofCostWeights::proof_tight());
        let err_fuel = joint_compile(
            &mut core,
            &spec,
            &tight_fuel_deploy,
            &mut archive,
            TotalCompileBudget::from_total(100_000),
        )
        .expect_err("must reject all candidates exceeding max_fuel_cap=5");
        assert!(err_fuel.to_string().contains("5 fuel cap"));

        // 4. ProofScope violation: UniversalFunction candidate cannot satisfy UniversalTraceRefinement!
        let trace_ref_deploy = DeploymentUtility::throughput(1_000_000, 10)
            .with_required_scope(ProofScope::UniversalTraceRefinement)
            .with_proof_cost_weights(ProofCostWeights::proof_tight());
        let err_scope = joint_compile(
            &mut core,
            &spec,
            &trace_ref_deploy,
            &mut archive,
            TotalCompileBudget::from_total(100_000),
        )
        .expect_err("must reject UniversalFunction offered for UniversalTraceRefinement");
        assert!(err_scope.to_string().contains("proof scope mismatch"));

        // 5. ConcreteWitness trace-only candidate rejected when deployment does not allow trace-only!
        if let CompileSpec::Bv8Algebraic {
            ref mut candidates, ..
        } = spec
        {
            for c in candidates.iter_mut() {
                c.proof_scope = ProofScope::ConcreteWitness;
            }
        }
        let strict_deploy = DeploymentUtility::throughput(1_000_000, 10)
            .with_proof_cost_weights(ProofCostWeights::proof_tight());
        let err_trace_only = joint_compile(
            &mut core,
            &spec,
            &strict_deploy,
            &mut archive,
            TotalCompileBudget::from_total(100_000),
        )
        .expect_err("must reject undeclared ConcreteWitness trace-only candidate");
        assert!(err_trace_only.to_string().contains("trace-only"));
    }

    #[test]
    fn wrapping_i32_machine_joint_beats_decoupled_and_verifies_io_obligation() {
        let expr = WrappingI32Expr::i32_mul(
            WrappingI32Expr::i32_add(WrappingI32Expr::var(0), WrappingI32Expr::constant(0)),
            WrappingI32Expr::constant(1),
        );
        let spec = CompileSpec::from_wrapping_i32_machine("WrappingI32", expr, vec![0]);
        let deploy = DeploymentUtility::compact(2048, 100_000, 8)
            .with_required_scope(ProofScope::FiniteDomain)
            .with_proof_cost_weights(ProofCostWeights::balanced());

        let cmp = compare_joint_vs_decoupled(
            &spec,
            &deploy,
            TotalCompileBudget::from_total(20_000),
            false,
        )
        .expect("w32 machine cmp");
        let j = cmp.joint.expect("joint wrapping_i32");
        let d = cmp.decoupled.expect("decoupled wrapping_i32");
        assert_eq!(j.champion_id, "WrappingI32_extracted");
        assert_eq!(j.primary_thm_hash, d.primary_thm_hash);
        assert_eq!(j.implements_thm_hash, d.implements_thm_hash);
        assert_eq!(j.resource_bound_thm_hash, d.resource_bound_thm_hash);
        assert!(
            j.spent.compile_total() < d.spent.compile_total(),
            "joint wrapping_i32 ({}) must strictly beat decoupled ({})",
            j.spent.compile_total(),
            d.spent.compile_total()
        );
        assert!(
            j.proof_cost.replay_proof_ops < d.proof_cost.replay_proof_ops,
            "joint replay ops ({}) must strictly beat decoupled ({})",
            j.proof_cost.replay_proof_ops,
            d.proof_cost.replay_proof_ops
        );
        println!(
            "PR-30 WRAPPING_I32 MACHINE: joint total={} (ops={}, bytes={}B) vs decoupled total={} (ops={}, bytes={}B)",
            j.spent.compile_total(),
            j.proof_cost.replay_proof_ops,
            j.proof_cost.holb_bytes,
            d.spent.compile_total(),
            d.proof_cost.replay_proof_ops,
            d.proof_cost.holb_bytes,
        );
    }

    #[test]
    fn perf_release_7_run_joint_vs_decoupled_medians() {
        const RUNS: usize = 7;
        let deploy_univ = DeploymentUtility::throughput(1_000_000, 10)
            .with_required_scope(ProofScope::UniversalFunction)
            .with_proof_cost_weights(ProofCostWeights::balanced());

        let bv8_spec = default_bv8_fragment_workload().expect("bv8");
        let quad_spec = default_quad_z32_fragment_workload().expect("quad");

        for (label, spec, budget) in [
            ("bv8_mask_xor", &bv8_spec, TotalCompileBudget::from_total(500_000)),
            ("quad_poly_mod32", &quad_spec, TotalCompileBudget::from_total(100_000)),
        ] {
            let mut j_ms = Vec::with_capacity(RUNS);
            let mut d_ms = Vec::with_capacity(RUNS);
            let mut j_budget = 0u64;
            let mut d_budget = 0u64;
            for r in 0..RUNS {
                let run_one = |joint: bool| -> (f64, u64) {
                    let mut core = Core::in_memory();
                    let mut arch = JointCompileArchive::with_deciders(&mut core).expect("deciders");
                    let t0 = Instant::now();
                    let rep = if joint {
                        joint_compile(&mut core, spec, &deploy_univ, &mut arch, budget)
                            .expect("joint")
                    } else {
                        decoupled_compile(&mut core, spec, &deploy_univ, &mut arch, budget)
                            .expect("decoupled")
                    };
                    (t0.elapsed().as_secs_f64() * 1_000.0, rep.spent.compile_total())
                };
                if r % 2 == 0 {
                    let (ms, b) = run_one(true);
                    j_ms.push(ms);
                    j_budget = b;
                    let (ms, b) = run_one(false);
                    d_ms.push(ms);
                    d_budget = b;
                } else {
                    let (ms, b) = run_one(false);
                    d_ms.push(ms);
                    d_budget = b;
                    let (ms, b) = run_one(true);
                    j_ms.push(ms);
                    j_budget = b;
                }
            }
            j_ms.sort_by(|a, b| a.total_cmp(b));
            d_ms.sort_by(|a, b| a.total_cmp(b));
            println!(
                "PR-30 PERF[{label}] ({RUNS} runs): joint budget={j_budget} wall_med={:.3}ms [{:.3}..{:.3}]ms | decoupled budget={d_budget} wall_med={:.3}ms [{:.3}..{:.3}]ms | budget_ratio={:.2}x",
                j_ms[RUNS / 2],
                j_ms[0],
                j_ms[RUNS - 1],
                d_ms[RUNS / 2],
                d_ms[0],
                d_ms[RUNS - 1],
                d_budget as f64 / j_budget.max(1) as f64,
            );
            assert!(j_budget < d_budget);
        }
    }
}
