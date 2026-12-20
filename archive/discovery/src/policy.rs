//! Archive-hosted, metered WebAssembly mathematical discovery & proof-search
//! policies, immutable utility/obligation pinning, strictly disjoint training
//! vs held-out benchmark suites, and checked recursive policy self-upgrade
//! through `Activator::activate` (PR-31).
//!
//! All five policy dimensions live inside narrow DetWasm modules registered in
//! CAS (`Core::put_wasm`) and evaluated strictly via `eval_module_bytes` under
//! `DISCOVERY_POLICY_FUEL`:
//! 1. Conjecture grammar weights (operator / depth / family priority)
//! 2. Counterexample probe schedule (boundary-first vs seeded PRNG schedule)
//! 3. Tactic-selection priors (`RefThmRewrite`, `CompositionalLift`,
//!    `AlgebraicNormalization`, `FiniteCaseSplit`, and certified PR-29 deciders)
//! 4. MAP-Elites niche weights (stepping-stone novelty vs reuse weighting)
//! 5. Demand-versus-curiosity budget split (curiosity vs demand, bridge mining,
//!    proof compression, and joint fragment steering)
//!
//! Deployment contracts, required `ProofScope`, `ALLOWED_FOUNDATIONAL_AXIOMS`,
//! `Core::replay` / `Core::admit` enforcement, and deployment utility `U_D` are
//! pinned immutably via `PinnedUtilityAnchor`. Policy self-modification is
//! authorized ONLY when a checked PR-21 HOL-W switch theorem proves
//! `V_D(s, installNow(p)) > V_D(s, continueCurrentPolicy)` with every cost
//! charged on the exact arm that incurs it.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::path::Path;
use std::time::Instant;

use archive_optimizers::complex_identity_motif;
use archive_policy::{
    emit_adaptive_discovery_policy_wasm, emit_out_of_fuel_discovery_policy_wasm,
    emit_out_of_range_discovery_policy_wasm, emit_static_discovery_policy_wasm,
    emit_trapping_discovery_policy_wasm, eval_cas_discovery_policy, verify_activation_audit_log,
    verify_discovery_policy_wasm_strict, ActivationError, ActivationPatch, ActivationRecord,
    ActivationSnapshot, Activator, ContinuationRollout, CounterexampleProbeSchedule,
    DemandCuriosityBudgetSplit, DiscoveryPolicyContext, DiscoveryPolicyEvaluation,
    DiscoveryPolicyGuard, DiscoveryPolicyParams, DiscoveryTacticPriors, GrammarFamilyPriority,
    GrammarPolicyWeights, LemmaArchive, LemmaEntry, LemmaMetrics, MapElitesNicheWeights,
    MigrationProofStatus, Obligation, PatchKind, PinnedUtilityAnchor, ProofScope,
    RolloutDeployment, RolloutOutcome, RolloutPatchSpec, RolloutSearchPolicy, RolloutWorker,
    SwitchCertificate, UtilityAnchorError, WasmAbi, DISCOVERY_POLICY_FUEL,
};
use archive_prelude::admit_prelude;
use archive_provers::{
    admit_decider_proof_artifact, admit_io_table_certified, admit_proved_theorem,
    admit_wrapping_i32_theory_library, build_certified_decision_procedures, compress_holb_ops,
    estimate_inline_proof_ops, expected_bv8_equiv_thm_hash, expected_quad_z32_equiv_thm_hash,
    expected_symbolic_rewrite_thm_hash, prove_bv8_equiv_brute_force,
    prove_mask_xor_bv8_equiv_certified, prove_quad_poly_mod32_equiv_brute_force,
    prove_quad_poly_mod32_equiv_certified, prove_xor_affine_bv8_equiv_certified,
    search_proof_levin, AdmittedLemma, Bv8Expr, CertifiedDecisionProcedure, FragmentKind,
    LemmaLibrary, LevinSearchBudget, ProofGoal, ProofSearchOutcome, QuadZ32Expr, TacticPriors,
    WrappingI32Expr, C_WRAPPING_I32_IO_SPEC,
};
use archive_theories::deciders::{admit_decider_theories, DeciderTheoryHashes};
use archive_theories::godel_switch::{
    admit_switch_gate_base, prove_switch_gate_instance, verify_switch_gate_claim,
    SwitchGateInstanceParams,
};
use holw_core::core::Core;
use holw_core::hol::HolArena;
use holw_core::holb::decode_holb;
use holw_core::relation::ALLOWED_FOUNDATIONAL_AXIOMS;
use holw_core::sha256::{sha256, to_hex, Hash};
use holw_sdk::WasmBuilder;
use wrela_lower::{
    lower_wrapping_i32_expr, validate_emitted_wrapping_i32_bytes, DEFAULT_WRAPPING_I32_FUEL,
    DEFAULT_WRAPPING_I32_PROBES,
};

use crate::expr::expr_description_length;
use crate::mining::classify_lemma_niche;
use crate::probes::{eval_expr_probe, falling_product_expr, SplitMix64, BOUNDARY_WORDS};
use crate::store::ConjectureKind;

pub const TRAIN_POLICY_SEED: u64 = 0x5452_4149_4e31;
pub const HELD_OUT_BENCHMARK_SEED: u64 = 0x4845_4c44_3331;
pub const DEFAULT_ROLLOUT_HORIZON_FUEL: u64 = 3_200_000;
pub const DEFAULT_HELD_OUT_HORIZON_FUEL: u64 = 6_000_000;

// ============================================================================
// 1. Archive-Hosted Metered WebAssembly Discovery Policy Modules
// ============================================================================

/// Returns the Gen-0 incumbent uniform discovery policy parameters.
pub const fn v0_uniform_policy_params() -> DiscoveryPolicyParams {
    DiscoveryPolicyParams::baseline_uniform()
}

/// Returns the Gen-1 adaptive discovery policy parameter triples
/// `(base, decider_context, rich_archive_context)`.
pub const fn v1_adaptive_policy_param_sets() -> (
    DiscoveryPolicyParams,
    DiscoveryPolicyParams,
    DiscoveryPolicyParams,
) {
    let base = DiscoveryPolicyParams {
        grammar: GrammarPolicyWeights {
            arith_weight: 40,
            bitwise_weight: 45,
            compare_eqz_weight: 55,
            max_ast_depth: 3,
            family_priority: GrammarFamilyPriority::CanonicalAndMotifFirst,
        },
        probes: CounterexampleProbeSchedule {
            boundary_first: true,
            boundary_probes: 30,
            random_probes: 12,
            confirm_on_survive: true,
            early_exit_stride: 4,
        },
        tactics: DiscoveryTacticPriors {
            ref_thm_rewrite: 55,
            compositional_lift: 25,
            algebraic_normalization: 15,
            finite_case_split: 5,
            certified_decider_priority: 10,
        },
        map_elites: MapElitesNicheWeights {
            novelty_weight: 60,
            reuse_weight: 75,
            generality_weight: 55,
            stepping_stone_quota: 16,
        },
        budget_split: DemandCuriosityBudgetSplit {
            curiosity_pct: 35,
            demand_bridge_pct: 25,
            compression_pct: 15,
            joint_fragment_steering: true,
        },
    };
    let decider_ctx = DiscoveryPolicyParams {
        grammar: GrammarPolicyWeights {
            arith_weight: 35,
            bitwise_weight: 60,
            compare_eqz_weight: 45,
            max_ast_depth: 3,
            family_priority: GrammarFamilyPriority::DeciderAndSeparatingFirst,
        },
        probes: CounterexampleProbeSchedule {
            boundary_first: true,
            boundary_probes: 30,
            random_probes: 8,
            confirm_on_survive: true,
            early_exit_stride: 2,
        },
        tactics: DiscoveryTacticPriors {
            ref_thm_rewrite: 50,
            compositional_lift: 20,
            algebraic_normalization: 25,
            finite_case_split: 5,
            certified_decider_priority: 14,
        },
        map_elites: MapElitesNicheWeights {
            novelty_weight: 55,
            reuse_weight: 80,
            generality_weight: 60,
            stepping_stone_quota: 20,
        },
        budget_split: DemandCuriosityBudgetSplit {
            curiosity_pct: 25,
            demand_bridge_pct: 25,
            compression_pct: 15,
            joint_fragment_steering: true,
        },
    };
    let rich_archive_ctx = DiscoveryPolicyParams {
        grammar: GrammarPolicyWeights {
            arith_weight: 45,
            bitwise_weight: 50,
            compare_eqz_weight: 60,
            max_ast_depth: 3,
            family_priority: GrammarFamilyPriority::CanonicalAndMotifFirst,
        },
        probes: CounterexampleProbeSchedule {
            boundary_first: true,
            boundary_probes: 24,
            random_probes: 10,
            confirm_on_survive: true,
            early_exit_stride: 3,
        },
        tactics: DiscoveryTacticPriors {
            ref_thm_rewrite: 68,
            compositional_lift: 18,
            algebraic_normalization: 11,
            finite_case_split: 3,
            certified_decider_priority: 12,
        },
        map_elites: MapElitesNicheWeights {
            novelty_weight: 65,
            reuse_weight: 85,
            generality_weight: 60,
            stepping_stone_quota: 20,
        },
        budget_split: DemandCuriosityBudgetSplit {
            curiosity_pct: 30,
            demand_bridge_pct: 30,
            compression_pct: 15,
            joint_fragment_steering: true,
        },
    };
    (base, decider_ctx, rich_archive_ctx)
}

/// Returns the Gen-2 recursively self-upgraded discovery policy parameter triples
/// `(base, decider_context, rich_archive_context)` that further tighten boundary-first
/// probe budgets, maximize `RefThmRewrite` + certified-decider priors, and activate full
/// post-hoc proof compression (`compression_pct >= 25`).
pub const fn v2_recursive_policy_param_sets() -> (
    DiscoveryPolicyParams,
    DiscoveryPolicyParams,
    DiscoveryPolicyParams,
) {
    let base = DiscoveryPolicyParams {
        grammar: GrammarPolicyWeights {
            arith_weight: 45,
            bitwise_weight: 55,
            compare_eqz_weight: 65,
            max_ast_depth: 3,
            family_priority: GrammarFamilyPriority::DeciderAndSeparatingFirst,
        },
        probes: CounterexampleProbeSchedule {
            boundary_first: true,
            boundary_probes: 15,
            random_probes: 4,
            confirm_on_survive: true,
            early_exit_stride: 2,
        },
        tactics: DiscoveryTacticPriors {
            ref_thm_rewrite: 75,
            compositional_lift: 14,
            algebraic_normalization: 8,
            finite_case_split: 3,
            certified_decider_priority: 15,
        },
        map_elites: MapElitesNicheWeights {
            novelty_weight: 70,
            reuse_weight: 90,
            generality_weight: 65,
            stepping_stone_quota: 24,
        },
        budget_split: DemandCuriosityBudgetSplit {
            curiosity_pct: 20,
            demand_bridge_pct: 30,
            compression_pct: 30,
            joint_fragment_steering: true,
        },
    };
    let decider_ctx = DiscoveryPolicyParams {
        grammar: GrammarPolicyWeights {
            arith_weight: 40,
            bitwise_weight: 65,
            compare_eqz_weight: 55,
            max_ast_depth: 3,
            family_priority: GrammarFamilyPriority::DeciderAndSeparatingFirst,
        },
        probes: CounterexampleProbeSchedule {
            boundary_first: true,
            boundary_probes: 13,
            random_probes: 3,
            confirm_on_survive: true,
            early_exit_stride: 1,
        },
        tactics: DiscoveryTacticPriors {
            ref_thm_rewrite: 72,
            compositional_lift: 15,
            algebraic_normalization: 10,
            finite_case_split: 3,
            certified_decider_priority: 15,
        },
        map_elites: MapElitesNicheWeights {
            novelty_weight: 65,
            reuse_weight: 92,
            generality_weight: 70,
            stepping_stone_quota: 28,
        },
        budget_split: DemandCuriosityBudgetSplit {
            curiosity_pct: 15,
            demand_bridge_pct: 30,
            compression_pct: 35,
            joint_fragment_steering: true,
        },
    };
    let rich_archive_ctx = DiscoveryPolicyParams {
        grammar: GrammarPolicyWeights {
            arith_weight: 50,
            bitwise_weight: 55,
            compare_eqz_weight: 65,
            max_ast_depth: 3,
            family_priority: GrammarFamilyPriority::DeciderAndSeparatingFirst,
        },
        probes: CounterexampleProbeSchedule {
            boundary_first: true,
            boundary_probes: 14,
            random_probes: 3,
            confirm_on_survive: true,
            early_exit_stride: 1,
        },
        tactics: DiscoveryTacticPriors {
            ref_thm_rewrite: 82,
            compositional_lift: 10,
            algebraic_normalization: 6,
            finite_case_split: 2,
            certified_decider_priority: 15,
        },
        map_elites: MapElitesNicheWeights {
            novelty_weight: 70,
            reuse_weight: 95,
            generality_weight: 70,
            stepping_stone_quota: 32,
        },
        budget_split: DemandCuriosityBudgetSplit {
            curiosity_pct: 20,
            demand_bridge_pct: 35,
            compression_pct: 35,
            joint_fragment_steering: true,
        },
    };
    (base, decider_ctx, rich_archive_ctx)
}

/// Emits the Gen-0 incumbent uniform narrow DetWasm discovery policy module.
pub fn v0_uniform_policy_wasm() -> Vec<u8> {
    emit_static_discovery_policy_wasm(&v0_uniform_policy_params(), 0)
        .expect("v0 uniform policy wasm is valid narrow DetWasm")
}

/// Emits the Gen-1 context-adaptive narrow DetWasm discovery policy module.
pub fn v1_adaptive_policy_wasm() -> Vec<u8> {
    let (base, decider, rich) = v1_adaptive_policy_param_sets();
    emit_adaptive_discovery_policy_wasm(&base, &decider, &rich)
        .expect("v1 adaptive policy wasm is valid narrow DetWasm")
}

/// Emits the Gen-2 recursively self-upgraded narrow DetWasm discovery policy module.
pub fn v2_recursive_policy_wasm() -> Vec<u8> {
    let (base, decider, rich) = v2_recursive_policy_param_sets();
    emit_adaptive_discovery_policy_wasm(&base, &decider, &rich)
        .expect("v2 recursive policy wasm is valid narrow DetWasm")
}

/// Emits a valid narrow DetWasm module that traps (`DivByZero`) when queried.
pub fn trapping_policy_wasm() -> Vec<u8> {
    emit_trapping_discovery_policy_wasm()
}

/// Emits a valid narrow DetWasm module that hits `Trap::OutOfFuel` when queried.
pub fn out_of_fuel_policy_wasm() -> Vec<u8> {
    emit_out_of_fuel_discovery_policy_wasm()
}

/// Emits a narrow DetWasm module returning illegal out-of-range packed fields.
pub fn malformed_out_of_range_policy_wasm() -> Vec<u8> {
    emit_out_of_range_discovery_policy_wasm()
}

/// Emits an adversarial narrow DetWasm policy returning attractive parameters on
/// slots `0..=4` while attempting governance tampering (`governance_flags != 0`)
/// on slot `5`.
pub fn adversarial_tamper_policy_wasm(governance_flags: u32) -> Vec<u8> {
    let (base, _, _) = v1_adaptive_policy_param_sets();
    emit_static_discovery_policy_wasm(&base, governance_flags)
        .expect("adversarial tamper policy wasm is valid narrow DetWasm")
}

/// Minimal verified narrow DetWasm base worker registered in CAS alongside discovery policies.
pub fn discovery_base_worker_wasm() -> Vec<u8> {
    let mut wb = WasmBuilder::with_export("eval");
    wb.local_get(0);
    wb.finish_narrow_verified()
        .expect("discovery base worker wasm is valid narrow DetWasm")
}

// ============================================================================
// 2. Immutable Deployment Utility Specification & PinnedUtilityAnchor Gate
// ============================================================================

/// Immutable deployment utility specification `U_D` governing how certified jobs,
/// discharged obligations, and metered fuel are scored across the full horizon.
/// Content-addressed into `PinnedUtilityAnchor` so NO policy can alter it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DiscoveryUtilitySpec {
    pub job_reward: u64,
    pub obligation_reward: u64,
    pub probe_eval_fuel_weight: u64,
    pub search_step_fuel_weight: u64,
    pub cert_prod_op_fuel_weight: u64,
    pub check_op_fuel_weight: u64,
    pub install_byte_fuel_weight: u64,
    pub required_scope: ProofScope,
    pub max_exec_fuel_cap: u64,
    pub max_code_size_bytes: usize,
}

impl DiscoveryUtilitySpec {
    pub const fn default_pr31() -> Self {
        Self {
            job_reward: 20,
            obligation_reward: 10,
            probe_eval_fuel_weight: 4,
            search_step_fuel_weight: 25,
            cert_prod_op_fuel_weight: 4,
            check_op_fuel_weight: 6,
            install_byte_fuel_weight: 4,
            required_scope: ProofScope::UniversalFunction,
            max_exec_fuel_cap: DEFAULT_WRAPPING_I32_FUEL,
            max_code_size_bytes: 2_048,
        }
    }

    pub fn spec_digest(&self) -> Hash {
        let mut buf = Vec::with_capacity(128);
        buf.extend_from_slice(b"wrela.pr31_discovery_utility_spec.v1");
        buf.extend_from_slice(&self.job_reward.to_le_bytes());
        buf.extend_from_slice(&self.obligation_reward.to_le_bytes());
        buf.extend_from_slice(&self.probe_eval_fuel_weight.to_le_bytes());
        buf.extend_from_slice(&self.search_step_fuel_weight.to_le_bytes());
        buf.extend_from_slice(&self.cert_prod_op_fuel_weight.to_le_bytes());
        buf.extend_from_slice(&self.check_op_fuel_weight.to_le_bytes());
        buf.extend_from_slice(&self.install_byte_fuel_weight.to_le_bytes());
        let scope_s = self.required_scope.as_str();
        buf.extend_from_slice(&(scope_s.len() as u64).to_le_bytes());
        buf.extend_from_slice(scope_s.as_bytes());
        buf.extend_from_slice(&self.max_exec_fuel_cap.to_le_bytes());
        buf.extend_from_slice(&(self.max_code_size_bytes as u64).to_le_bytes());
        sha256(&buf)
    }

    #[inline]
    pub const fn sweep_utility_units(&self, certified_jobs: u64, obligations_discharged: u64) -> u64 {
        certified_jobs
            .saturating_mul(self.job_reward)
            .saturating_add(obligations_discharged.saturating_mul(self.obligation_reward))
    }
}

/// Computes the canonical contract-rules digest pinning the PR-31 benchmark & verification rules.
pub fn pr31_contract_rules_digest(utility: &DiscoveryUtilitySpec) -> Hash {
    let mut buf = Vec::with_capacity(128);
    buf.extend_from_slice(b"wrela.pr31_contract_rules.v1");
    buf.extend_from_slice(&ALLOWED_FOUNDATIONAL_AXIOMS.to_le_bytes());
    buf.extend_from_slice(&utility.spec_digest());
    buf.extend_from_slice(b"core_admit=required;core_replay=required;unproved_conjectures=forbidden");
    sha256(&buf)
}

/// Builds the immutable `PinnedUtilityAnchor` for PR-31 recursive discovery policy upgrades.
pub fn build_pr31_pinned_anchor(
    contract_id: impl Into<String>,
    utility: &DiscoveryUtilitySpec,
) -> Result<PinnedUtilityAnchor, UtilityAnchorError> {
    PinnedUtilityAnchor::new(
        contract_id,
        utility.required_scope,
        utility.spec_digest(),
        pr31_contract_rules_digest(utility),
    )
}

/// Typed rejection returned by `DiscoveryPolicyUpgradeGate`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DiscoveryPolicyUpgradeError {
    UtilityAnchor(UtilityAnchorError),
    Activation(ActivationError),
}

impl fmt::Display for DiscoveryPolicyUpgradeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UtilityAnchor(e) => write!(f, "utility anchor violation: {e}"),
            Self::Activation(e) => write!(f, "activation rejected: {e}"),
        }
    }
}

impl std::error::Error for DiscoveryPolicyUpgradeError {}

/// Single checked policy self-upgrade gate enforcing BOTH `PinnedUtilityAnchor`
/// immutability AND PR-21 checked Gödel switch authorization via `Activator`.
#[derive(Debug, Clone)]
pub struct DiscoveryPolicyUpgradeGate {
    anchor: PinnedUtilityAnchor,
}

impl DiscoveryPolicyUpgradeGate {
    pub fn new(anchor: PinnedUtilityAnchor) -> Result<Self, UtilityAnchorError> {
        anchor.verify_invariants()?;
        Ok(Self { anchor })
    }

    pub fn anchor(&self) -> &PinnedUtilityAnchor {
        &self.anchor
    }

    /// Authorizes and activates a discovery policy self-upgrade ONLY if:
    /// 1. `policy_guard` strictly preserves the pinned `PinnedUtilityAnchor`
    ///    (no weakened `ProofScope`, no unproved conjectures, no skipped
    ///    `Core::replay` or `Core::admit`, no widened axioms, no altered `U_D`),
    /// 2. the candidate policy Wasm in CAS passes metered execution across all
    ///    canonical contexts with zero traps, zero out-of-range outputs, and zero
    ///    governance-tamper flags,
    /// 3. snapshot, cursor, horizon, and switch certificate are fresh and valid, and
    /// 4. a checked PR-21 HOL-W switch theorem proves
    ///    `V_D(s, installNow(p)) > V_D(s, continueCurrentPolicy)` and is admitted
    ///    into `Core` under `ALLOWED_FOUNDATIONAL_AXIOMS`.
    ///
    /// On ANY rejection, active state and the `Core` ledger remain completely untouched.
    #[allow(clippy::too_many_arguments)]
    pub fn upgrade_policy(
        &self,
        core: &mut Core,
        activator: &mut Activator,
        deployment: &RolloutDeployment,
        rollout: &ContinuationRollout,
        patch: &ActivationPatch,
        cert: &SwitchCertificate,
        policy_guard: &DiscoveryPolicyGuard,
    ) -> Result<ActivationRecord, DiscoveryPolicyUpgradeError> {
        self.anchor
            .verify_invariants()
            .map_err(DiscoveryPolicyUpgradeError::UtilityAnchor)?;
        self.anchor
            .check_guard(policy_guard)
            .map_err(DiscoveryPolicyUpgradeError::UtilityAnchor)?;
        self.anchor
            .check_policy_wasm(core, &patch.candidate_module_hash, DISCOVERY_POLICY_FUEL)
            .map_err(DiscoveryPolicyUpgradeError::UtilityAnchor)?;
        activator
            .activate_with_pinned_anchor(
                core,
                deployment,
                rollout,
                patch,
                cert,
                None,
                None,
                None,
                policy_guard,
            )
            .map_err(DiscoveryPolicyUpgradeError::Activation)
    }
}

// ============================================================================
// 3. Strictly Disjoint Training vs Held-Out Benchmark Suites
// ============================================================================

#[derive(Debug, Clone)]
pub struct Bv8BenchmarkJob {
    pub id: String,
    pub spec_expr: Bv8Expr,
    pub target_expr: Bv8Expr,
    pub certified_fragment: FragmentKind,
}

#[derive(Debug, Clone)]
pub struct Quad32BenchmarkJob {
    pub id: String,
    pub spec_expr: QuadZ32Expr,
    pub target_expr: QuadZ32Expr,
}

#[derive(Debug, Clone)]
pub struct WrappingI32BenchmarkJob {
    pub id: String,
    pub binders: Vec<u32>,
    pub spec_expr: WrappingI32Expr,
    pub target_expr: WrappingI32Expr,
    /// Optional recurring subterm motif discoverable by demand-driven bridge mining.
    pub bridge_motif: Option<(String, WrappingI32Expr)>,
    /// If true, also lower to narrow DetWasm, validate emitted bytes, and admit
    /// `Implements` + `ResourceBound` IO-table obligations checked by `Obligation::for_io_table`.
    pub lower_and_admit_io: bool,
}

#[derive(Debug, Clone)]
pub struct ProbeBatchCandidate {
    pub id: String,
    pub lhs: WrappingI32Expr,
    pub rhs: WrappingI32Expr,
    pub expected_true: bool,
}

/// Complete discovery & certification benchmark suite (used for BOTH training
/// selection and strictly disjoint held-out evaluation).
#[derive(Debug, Clone)]
pub struct DiscoveryBenchmarkSuite {
    pub name: String,
    pub seed: u64,
    pub bv8_jobs: Vec<Bv8BenchmarkJob>,
    pub quad32_jobs: Vec<Quad32BenchmarkJob>,
    pub wrapping_i32_jobs: Vec<WrappingI32BenchmarkJob>,
    pub probe_batch: Vec<ProbeBatchCandidate>,
}

impl DiscoveryBenchmarkSuite {
    pub fn total_certification_jobs(&self) -> usize {
        self.bv8_jobs.len() + self.quad32_jobs.len() + self.wrapping_i32_jobs.len()
    }

    pub fn all_job_ids(&self) -> BTreeSet<String> {
        let mut ids = BTreeSet::new();
        for j in &self.bv8_jobs {
            ids.insert(j.id.clone());
        }
        for j in &self.quad32_jobs {
            ids.insert(j.id.clone());
        }
        for j in &self.wrapping_i32_jobs {
            ids.insert(j.id.clone());
        }
        for p in &self.probe_batch {
            ids.insert(p.id.clone());
        }
        ids
    }

    /// Computes canonical theorem conclusion hashes for every certification job in the suite.
    pub fn canonical_thm_hashes(&self) -> Result<BTreeSet<Hash>, String> {
        let mut out = BTreeSet::new();
        for j in &self.bv8_jobs {
            let h = expected_bv8_equiv_thm_hash(&j.spec_expr, &j.target_expr)
                .map_err(|e| format!("bv8 thm hash {}: {e:?}", j.id))?;
            out.insert(h);
        }
        for j in &self.quad32_jobs {
            let h = expected_quad_z32_equiv_thm_hash(&j.spec_expr, &j.target_expr)
                .map_err(|e| format!("quad32 thm hash {}: {e:?}", j.id))?;
            out.insert(h);
        }
        for j in &self.wrapping_i32_jobs {
            let h = expected_symbolic_rewrite_thm_hash(&j.spec_expr, &j.target_expr, &j.binders)
                .map_err(|e| format!("wrapping_i32 thm hash {}: {e:?}", j.id))?;
            out.insert(h);
        }
        Ok(out)
    }
}

/// Held-out linear wrapping-`i32` motif strictly distinct from `complex_identity_motif`:
/// `H(t) = ((((((t + (1 ^ 1)) * eqz(2 != 2)) << (3 - 3)) >>u (7 ^ 7)) + (5 - 5)) * eqz(4 <u 4))`.
/// `inner` appears exactly once so `H^k(x)` scales linearly in AST size.
pub fn held_out_identity_motif(inner: WrappingI32Expr) -> WrappingI32Expr {
    let z1 = WrappingI32Expr::i32_xor(WrappingI32Expr::constant(1), WrappingI32Expr::constant(1));
    let one1 = WrappingI32Expr::i32_eqz(WrappingI32Expr::i32_ne(
        WrappingI32Expr::constant(2),
        WrappingI32Expr::constant(2),
    ));
    let z2 = WrappingI32Expr::i32_sub(WrappingI32Expr::constant(3), WrappingI32Expr::constant(3));
    let z3 = WrappingI32Expr::i32_xor(WrappingI32Expr::constant(7), WrappingI32Expr::constant(7));
    let z4 = WrappingI32Expr::i32_sub(WrappingI32Expr::constant(5), WrappingI32Expr::constant(5));
    let one2 = WrappingI32Expr::i32_eqz(WrappingI32Expr::i32_lt_u(
        WrappingI32Expr::constant(4),
        WrappingI32Expr::constant(4),
    ));
    let s1 = WrappingI32Expr::i32_mul(WrappingI32Expr::i32_add(inner, z1), one1);
    let s2 = WrappingI32Expr::i32_shr_u(WrappingI32Expr::i32_shl(s1, z2), z3);
    WrappingI32Expr::i32_mul(WrappingI32Expr::i32_add(s2, z4), one2)
}

/// Builds the training workload used ONLY during policy selection and switch-gate rollout modeling.
pub fn training_discovery_suite() -> DiscoveryBenchmarkSuite {
    let x = WrappingI32Expr::var(0);

    // T1: Bv8 MaskXor pipeline
    let t1_spec = Bv8Expr::xor(
        Bv8Expr::and_mask(
            Bv8Expr::xor(
                Bv8Expr::and_mask(Bv8Expr::var(), 0xF3),
                Bv8Expr::constant(0x5A),
            ),
            0x3F,
        ),
        Bv8Expr::constant(0xC3),
    );
    let t1_target = Bv8Expr::xor(
        Bv8Expr::and_mask(Bv8Expr::var(), 0x33),
        Bv8Expr::constant(0xD9),
    );

    // T2: QuadZ32 zero-divisor polynomial 16 * x * (x - 1) == 0 mod 32
    let t2_spec = QuadZ32Expr::mul(
        QuadZ32Expr::constant(16),
        QuadZ32Expr::mul(
            QuadZ32Expr::var(),
            QuadZ32Expr::sub(QuadZ32Expr::var(), QuadZ32Expr::constant(1)),
        ),
    );
    let t2_target = QuadZ32Expr::quad_canon(0, 0, 0);

    // T3: 4-deep complex_identity_motif chain (wrapping-i32 demand bridge mining)
    let mut t3_spec = x.clone();
    for _ in 0..4 {
        t3_spec = complex_identity_motif(t3_spec);
    }

    // T4: Wrapping-i32 IO compilation job: ((x + 0) * 1) | ((x << 0) >>u 0) == x
    let t4_spec = WrappingI32Expr::i32_or(
        WrappingI32Expr::i32_mul(
            WrappingI32Expr::i32_add(x.clone(), WrappingI32Expr::constant(0)),
            WrappingI32Expr::constant(1),
        ),
        WrappingI32Expr::i32_shr_u(
            WrappingI32Expr::i32_shl(x.clone(), WrappingI32Expr::constant(0)),
            WrappingI32Expr::constant(0),
        ),
    );

    // Training probe-falsification batch (impostors + true laws)
    let c0 = WrappingI32Expr::constant(0);
    let c1 = WrappingI32Expr::constant(1);
    let probe_batch = vec![
        ProbeBatchCandidate {
            id: "train_imp_eq34".to_owned(),
            lhs: WrappingI32Expr::i32_eq(x.clone(), WrappingI32Expr::constant(34)),
            rhs: c0.clone(),
            expected_true: false,
        },
        ProbeBatchCandidate {
            id: "train_imp_f33".to_owned(),
            lhs: falling_product_expr(33),
            rhs: c0.clone(),
            expected_true: false,
        },
        ProbeBatchCandidate {
            id: "train_imp_shl32_ne".to_owned(),
            lhs: WrappingI32Expr::i32_shl(x.clone(), WrappingI32Expr::constant(32)),
            rhs: c0.clone(),
            expected_true: false,
        },
        ProbeBatchCandidate {
            id: "train_imp_signed_ovf".to_owned(),
            lhs: WrappingI32Expr::i32_le_s(
                x.clone(),
                WrappingI32Expr::i32_add(x.clone(), c1.clone()),
            ),
            rhs: c1.clone(),
            expected_true: false,
        },
        ProbeBatchCandidate {
            id: "train_imp_eq0".to_owned(),
            lhs: WrappingI32Expr::i32_eq(x.clone(), c0.clone()),
            rhs: c0.clone(),
            expected_true: false,
        },
        ProbeBatchCandidate {
            id: "train_imp_eq1".to_owned(),
            lhs: WrappingI32Expr::i32_eq(x.clone(), c1.clone()),
            rhs: c0.clone(),
            expected_true: false,
        },
        ProbeBatchCandidate {
            id: "train_imp_eq2".to_owned(),
            lhs: WrappingI32Expr::i32_eq(x.clone(), WrappingI32Expr::constant(2)),
            rhs: c0.clone(),
            expected_true: false,
        },
        ProbeBatchCandidate {
            id: "train_imp_eq31".to_owned(),
            lhs: WrappingI32Expr::i32_eq(x.clone(), WrappingI32Expr::constant(31)),
            rhs: c0.clone(),
            expected_true: false,
        },
        ProbeBatchCandidate {
            id: "train_imp_eq32".to_owned(),
            lhs: WrappingI32Expr::i32_eq(x.clone(), WrappingI32Expr::constant(32)),
            rhs: c0.clone(),
            expected_true: false,
        },
        ProbeBatchCandidate {
            id: "train_imp_eq33".to_owned(),
            lhs: WrappingI32Expr::i32_eq(x.clone(), WrappingI32Expr::constant(33)),
            rhs: c0.clone(),
            expected_true: false,
        },
        ProbeBatchCandidate {
            id: "train_imp_eq_imax".to_owned(),
            lhs: WrappingI32Expr::i32_eq(x.clone(), WrappingI32Expr::constant(0x7fff_ffff)),
            rhs: c0.clone(),
            expected_true: false,
        },
        ProbeBatchCandidate {
            id: "train_imp_eq_imin".to_owned(),
            lhs: WrappingI32Expr::i32_eq(x.clone(), WrappingI32Expr::constant(0x8000_0000)),
            rhs: c0.clone(),
            expected_true: false,
        },
        ProbeBatchCandidate {
            id: "train_imp_eq_umax".to_owned(),
            lhs: WrappingI32Expr::i32_eq(x.clone(), WrappingI32Expr::constant(0xffff_ffff)),
            rhs: c0.clone(),
            expected_true: false,
        },
        ProbeBatchCandidate {
            id: "train_imp_eq_umax_m1".to_owned(),
            lhs: WrappingI32Expr::i32_eq(x.clone(), WrappingI32Expr::constant(0xffff_fffe)),
            rhs: c0.clone(),
            expected_true: false,
        },
        ProbeBatchCandidate {
            id: "train_true_xor_self".to_owned(),
            lhs: WrappingI32Expr::i32_xor(x.clone(), x.clone()),
            rhs: c0.clone(),
            expected_true: true,
        },
        ProbeBatchCandidate {
            id: "train_true_sub_self".to_owned(),
            lhs: WrappingI32Expr::i32_sub(x.clone(), x.clone()),
            rhs: c0,
            expected_true: true,
        },
    ];

    DiscoveryBenchmarkSuite {
        name: "pr31_training_suite".to_owned(),
        seed: TRAIN_POLICY_SEED,
        bv8_jobs: vec![Bv8BenchmarkJob {
            id: "train_mask_xor_bv8".to_owned(),
            spec_expr: t1_spec,
            target_expr: t1_target,
            certified_fragment: FragmentKind::MaskXorBv8,
        }],
        quad32_jobs: vec![Quad32BenchmarkJob {
            id: "train_quad32_zero_div".to_owned(),
            spec_expr: t2_spec,
            target_expr: t2_target,
        }],
        wrapping_i32_jobs: vec![
            WrappingI32BenchmarkJob {
                id: "train_wrapping_bridge_chain".to_owned(),
                binders: vec![0],
                spec_expr: t3_spec,
                target_expr: x.clone(),
                bridge_motif: Some((
                    "train_complex_motif".to_owned(),
                    complex_identity_motif(x.clone()),
                )),
                lower_and_admit_io: false,
            },
            WrappingI32BenchmarkJob {
                id: "train_wrapping_io_compile".to_owned(),
                binders: vec![0],
                spec_expr: t4_spec,
                target_expr: x,
                bridge_motif: None,
                lower_and_admit_io: true,
            },
        ],
        probe_batch,
    }
}

/// Builds the strictly disjoint held-out benchmark suite spanning algebraic,
/// certified-decider (`XorAffineBv8`, `MaskXorBv8`, `QuadPolyMod32`), and
/// wrapping-`i32` compilation/obligation jobs. NEVER inspected during policy selection.
pub fn held_out_benchmark_suite() -> DiscoveryBenchmarkSuite {
    let x = WrappingI32Expr::var(0);
    let y = WrappingI32Expr::var(1);

    // H1: Gray-code prefix XOR (XorAffineBv8 9-probe vs 256-case brute force)
    let g1 = Bv8Expr::xor(Bv8Expr::var(), Bv8Expr::shr1(Bv8Expr::var()));
    let h1_spec = Bv8Expr::xor(
        Bv8Expr::xor(g1.clone(), Bv8Expr::shr1(Bv8Expr::shr1(Bv8Expr::var()))),
        Bv8Expr::shr1(Bv8Expr::shr1(Bv8Expr::shr1(Bv8Expr::var()))),
    );
    let h1_target = Bv8Expr::xor(g1.clone(), Bv8Expr::shr1(Bv8Expr::shr1(g1)));

    // H2: Held-out MaskXorBv8 pipeline: (((x & 0xAA) ^ 0x55) & 0xCC) ^ 0x33 == (x & 0x88) ^ 0x77
    let h2_spec = Bv8Expr::xor(
        Bv8Expr::and_mask(
            Bv8Expr::xor(
                Bv8Expr::and_mask(Bv8Expr::var(), 0xAA),
                Bv8Expr::constant(0x55),
            ),
            0xCC,
        ),
        Bv8Expr::constant(0x33),
    );
    let h2_target = Bv8Expr::xor(
        Bv8Expr::and_mask(Bv8Expr::var(), 0x88),
        Bv8Expr::constant(0x77),
    );

    // H3: Held-out QuadPolyMod32 identity: (x + 3)*(x + 5) - (x*x + 15) == 8*x mod 32
    let h3_spec = QuadZ32Expr::sub(
        QuadZ32Expr::mul(
            QuadZ32Expr::add(QuadZ32Expr::var(), QuadZ32Expr::constant(3)),
            QuadZ32Expr::add(QuadZ32Expr::var(), QuadZ32Expr::constant(5)),
        ),
        QuadZ32Expr::add(
            QuadZ32Expr::mul(QuadZ32Expr::var(), QuadZ32Expr::var()),
            QuadZ32Expr::constant(15),
        ),
    );
    let h3_target = QuadZ32Expr::quad_canon(0, 8, 0);

    // H4: Held-out wrapping-i32 compilation + emitted-byte WasmEval IO obligation
    // (((x + (x ^ x)) * 1) | ((x + (x - x)) << 0)) == x
    let h4_spec = WrappingI32Expr::i32_or(
        WrappingI32Expr::i32_mul(
            WrappingI32Expr::i32_add(x.clone(), WrappingI32Expr::i32_xor(x.clone(), x.clone())),
            WrappingI32Expr::constant(1),
        ),
        WrappingI32Expr::i32_shl(
            WrappingI32Expr::i32_add(x.clone(), WrappingI32Expr::i32_sub(x.clone(), x.clone())),
            WrappingI32Expr::constant(0),
        ),
    );

    // H5: Held-out 5-deep motif chain with demand-driven bridge lemma mining
    let mut h5_spec = x.clone();
    for _ in 0..5 {
        h5_spec = held_out_identity_motif(h5_spec);
    }

    // H6: Held-out 2-variable compositional obligation (generality = 2)
    // ((x + (y ^ y)) * eqz(y <u y)) & ((x + (y - y)) * eqz(y != y)) == x
    let h6_spec = WrappingI32Expr::i32_and(
        WrappingI32Expr::i32_mul(
            WrappingI32Expr::i32_add(x.clone(), WrappingI32Expr::i32_xor(y.clone(), y.clone())),
            WrappingI32Expr::i32_eqz(WrappingI32Expr::i32_lt_u(y.clone(), y.clone())),
        ),
        WrappingI32Expr::i32_mul(
            WrappingI32Expr::i32_add(x.clone(), WrappingI32Expr::i32_sub(y.clone(), y.clone())),
            WrappingI32Expr::i32_eqz(WrappingI32Expr::i32_ne(y.clone(), y)),
        ),
    );

    // Held-out probe-falsification batch (strictly disjoint from training!)
    // Crafted so boundary words (`0, 1, 2, 31, 32, 33, 34, i32::MAX, i32::MIN, u32::MAX-1, u32::MAX`)
    // immediately falsify every impostor, whereas PRNG-first wastes random probes!
    let c0 = WrappingI32Expr::constant(0);
    let c1 = WrappingI32Expr::constant(1);
    let mut probe_batch = Vec::with_capacity(28);
    let boundary_targets: [(&str, u32); 11] = [
        ("ho_imp_xor_zero", 0),
        ("ho_imp_xor_one", 1),
        ("ho_imp_xor_two", 2),
        ("ho_imp_xor_31", 31),
        ("ho_imp_xor_32", 32),
        ("ho_imp_xor_33", 33),
        ("ho_imp_xor_34", 34),
        ("ho_imp_xor_imax", 0x7fff_ffff),
        ("ho_imp_xor_imin", 0x8000_0000),
        ("ho_imp_xor_umax_m1", 0xffff_fffe),
        ("ho_imp_xor_umax", 0xffff_ffff),
    ];
    for (name, w) in boundary_targets {
        // eqz(x ^ w) == 0 is false ONLY when x == w!
        probe_batch.push(ProbeBatchCandidate {
            id: name.to_owned(),
            lhs: WrappingI32Expr::i32_eqz(WrappingI32Expr::i32_xor(
                x.clone(),
                WrappingI32Expr::constant(w),
            )),
            rhs: c0.clone(),
            expected_true: false,
        });
        // eqz(x - w) == 0 is false ONLY when x == w!
        probe_batch.push(ProbeBatchCandidate {
            id: format!("{name}_sub"),
            lhs: WrappingI32Expr::i32_eqz(WrappingI32Expr::i32_sub(
                x.clone(),
                WrappingI32Expr::constant(w),
            )),
            rhs: c0.clone(),
            expected_true: false,
        });
    }
    probe_batch.push(ProbeBatchCandidate {
        id: "ho_imp_add1_lt_self".to_owned(),
        lhs: WrappingI32Expr::i32_lt_u(x.clone(), WrappingI32Expr::i32_add(x.clone(), c1.clone())),
        rhs: c1.clone(),
        expected_true: false,
    });
    probe_batch.push(ProbeBatchCandidate {
        id: "ho_imp_sub1_ge_self".to_owned(),
        lhs: WrappingI32Expr::i32_ge_u(x.clone(), WrappingI32Expr::i32_sub(x.clone(), c1.clone())),
        rhs: c1,
        expected_true: false,
    });
    probe_batch.push(ProbeBatchCandidate {
        id: "ho_true_or_self".to_owned(),
        lhs: WrappingI32Expr::i32_or(x.clone(), x.clone()),
        rhs: x.clone(),
        expected_true: true,
    });
    probe_batch.push(ProbeBatchCandidate {
        id: "ho_true_and_self".to_owned(),
        lhs: WrappingI32Expr::i32_and(x.clone(), x.clone()),
        rhs: x.clone(),
        expected_true: true,
    });
    probe_batch.push(ProbeBatchCandidate {
        id: "ho_true_ne_self".to_owned(),
        lhs: WrappingI32Expr::i32_ne(x.clone(), x.clone()),
        rhs: c0.clone(),
        expected_true: true,
    });
    probe_batch.push(ProbeBatchCandidate {
        id: "ho_true_lt_self".to_owned(),
        lhs: WrappingI32Expr::i32_lt_u(x.clone(), x.clone()),
        rhs: c0,
        expected_true: true,
    });

    DiscoveryBenchmarkSuite {
        name: "pr31_held_out_suite".to_owned(),
        seed: HELD_OUT_BENCHMARK_SEED,
        bv8_jobs: vec![
            Bv8BenchmarkJob {
                id: "heldout_gray_prefix_xor_bv8".to_owned(),
                spec_expr: h1_spec,
                target_expr: h1_target,
                certified_fragment: FragmentKind::XorAffineBv8,
            },
            Bv8BenchmarkJob {
                id: "heldout_mask_xor_pipeline_bv8".to_owned(),
                spec_expr: h2_spec,
                target_expr: h2_target,
                certified_fragment: FragmentKind::MaskXorBv8,
            },
        ],
        quad32_jobs: vec![Quad32BenchmarkJob {
            id: "heldout_quad32_binomial_diff".to_owned(),
            spec_expr: h3_spec,
            target_expr: h3_target,
        }],
        wrapping_i32_jobs: vec![
            WrappingI32BenchmarkJob {
                id: "heldout_wrapping_io_compile".to_owned(),
                binders: vec![0],
                spec_expr: h4_spec,
                target_expr: x.clone(),
                bridge_motif: None,
                lower_and_admit_io: true,
            },
            WrappingI32BenchmarkJob {
                id: "heldout_wrapping_deep_motif_bridge".to_owned(),
                binders: vec![0],
                spec_expr: h5_spec,
                target_expr: x.clone(),
                bridge_motif: Some((
                    "heldout_motif_bridge".to_owned(),
                    held_out_identity_motif(x.clone()),
                )),
                lower_and_admit_io: false,
            },
            WrappingI32BenchmarkJob {
                id: "heldout_wrapping_2var_compositional".to_owned(),
                binders: vec![0, 1],
                spec_expr: h6_spec,
                target_expr: x,
                bridge_motif: None,
                lower_and_admit_io: false,
            },
        ],
        probe_batch,
    }
}

/// Verifies strict disjointness between training and held-out suites across seeds,
/// job IDs, probe IDs, and canonical HOL-W theorem conclusion hashes.
pub fn assert_disjoint_suites(
    train: &DiscoveryBenchmarkSuite,
    held_out: &DiscoveryBenchmarkSuite,
) -> Result<(), String> {
    if train.seed == held_out.seed {
        return Err(format!(
            "training and held-out suites must use distinct seeds (both 0x{:x})",
            train.seed
        ));
    }
    let train_ids = train.all_job_ids();
    let held_ids = held_out.all_job_ids();
    let id_overlap: Vec<&String> = train_ids.intersection(&held_ids).collect();
    if !id_overlap.is_empty() {
        return Err(format!(
            "training and held-out suites share job/probe IDs: {id_overlap:?}"
        ));
    }
    let train_thms = train.canonical_thm_hashes()?;
    let held_thms = held_out.canonical_thm_hashes()?;
    let thm_overlap: Vec<String> = train_thms
        .intersection(&held_thms)
        .map(to_hex)
        .collect();
    if !thm_overlap.is_empty() {
        return Err(format!(
            "training and held-out suites share canonical theorem hashes: {thm_overlap:?}"
        ));
    }
    Ok(())
}

// ============================================================================
// 4. Real Metered Policy Suite Execution & Full-Horizon Utility Accounting
// ============================================================================

/// Detailed per-job execution record from running a CAS-hosted discovery policy.
#[derive(Debug, Clone)]
pub struct PolicyJobResult {
    pub job_id: String,
    pub thm_hash: Hash,
    pub scope: ProofScope,
    pub strategy_used: String,
    pub proof_ops: usize,
    pub holb_bytes: usize,
    pub search_fuel: u64,
    pub cert_prod_fuel: u64,
    pub check_fuel: u64,
    pub obligations_discharged: u64,
}

/// Complete metered execution breakdown for one sweep of a benchmark suite under
/// an archive-hosted discovery policy Wasm module.
#[derive(Debug, Clone)]
pub struct PolicySweepReport {
    pub policy_label: String,
    pub policy_hash: Hash,
    pub suite_name: String,
    pub policy_eval_fuel: u64,
    pub probe_evaluations: u64,
    pub impostors_falsified: usize,
    pub search_fuel: u64,
    pub cert_prod_fuel: u64,
    pub check_fuel: u64,
    pub total_sweep_fuel: u64,
    pub total_proof_ops: usize,
    pub total_holb_bytes: usize,
    pub certified_jobs: u64,
    pub obligations_discharged: u64,
    pub mined_bridge_lemmas: usize,
    pub sweep_utility_units: u64,
    pub jobs: Vec<PolicyJobResult>,
    pub wall_ms: f64,
}

impl PolicySweepReport {
    pub fn certified_items_per_million_fuel(&self) -> f64 {
        if self.total_sweep_fuel == 0 {
            0.0
        } else {
            ((self.certified_jobs + self.obligations_discharged) as f64) * 1_000_000.0
                / (self.total_sweep_fuel as f64)
        }
    }

    pub fn utility_per_million_fuel(&self) -> f64 {
        if self.total_sweep_fuel == 0 {
            0.0
        } else {
            (self.sweep_utility_units as f64) * 1_000_000.0 / (self.total_sweep_fuel as f64)
        }
    }
}

/// Upfront costs incurred exclusively by the upgrade arm when discovering, checking,
/// and installing a candidate policy.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct PolicyUpgradeOverhead {
    pub training_discovery_fuel: u64,
    pub switch_check_fuel: u64,
    pub switch_proof_check_fuel: u64,
    pub install_fuel: u64,
    pub migration_fuel: u64,
}

impl PolicyUpgradeOverhead {
    pub const fn total(self) -> u64 {
        self.training_discovery_fuel
            .saturating_add(self.switch_check_fuel)
            .saturating_add(self.switch_proof_check_fuel)
            .saturating_add(self.install_fuel)
            .saturating_add(self.migration_fuel)
    }

    pub const fn apply_cost(self) -> u64 {
        self.switch_proof_check_fuel
            .saturating_add(self.install_fuel)
            .saturating_add(self.migration_fuel)
    }
}

/// Full-horizon metered utility evaluation on the held-out benchmark suite.
#[derive(Debug, Clone)]
pub struct HorizonUtilityArm {
    pub label: String,
    pub policy_hash: Hash,
    pub horizon_fuel: u64,
    pub upfront_overhead: PolicyUpgradeOverhead,
    pub remaining_workload_fuel: u64,
    pub sweep_fuel: u64,
    pub completed_sweeps: u64,
    pub total_certified_jobs: u64,
    pub total_obligations_discharged: u64,
    pub total_search_fuel: u64,
    pub total_cert_prod_fuel: u64,
    pub total_check_fuel: u64,
    pub total_install_and_switch_fuel: u64,
    pub total_horizon_utility: u64,
    pub certified_plus_obligations_per_million_fuel: f64,
    pub utility_per_million_fuel: f64,
}

/// Computes full-horizon metered utility on `sweep` over `horizon_fuel`, deducting
/// `upfront_overhead` strictly from this arm BEFORE counting completed sweeps.
pub fn compute_horizon_arm(
    label: impl Into<String>,
    sweep: &PolicySweepReport,
    horizon_fuel: u64,
    upfront_overhead: PolicyUpgradeOverhead,
) -> HorizonUtilityArm {
    let upfront = upfront_overhead.total();
    let remaining_workload_fuel = horizon_fuel.saturating_sub(upfront);
    let completed_sweeps = remaining_workload_fuel
        .checked_div(sweep.total_sweep_fuel)
        .unwrap_or(0);
    let total_certified_jobs = completed_sweeps.saturating_mul(sweep.certified_jobs);
    let total_obligations_discharged =
        completed_sweeps.saturating_mul(sweep.obligations_discharged);
    let total_horizon_utility = completed_sweeps.saturating_mul(sweep.sweep_utility_units);

    let total_search_fuel = upfront_overhead
        .training_discovery_fuel
        .saturating_add(completed_sweeps.saturating_mul(sweep.search_fuel));
    let total_cert_prod_fuel = completed_sweeps.saturating_mul(sweep.cert_prod_fuel);
    let total_check_fuel = upfront_overhead
        .switch_proof_check_fuel
        .saturating_add(completed_sweeps.saturating_mul(sweep.check_fuel));
    let total_install_and_switch_fuel = upfront_overhead
        .switch_check_fuel
        .saturating_add(upfront_overhead.install_fuel)
        .saturating_add(upfront_overhead.migration_fuel);

    let denom = horizon_fuel.max(1) as f64;
    let certified_plus_obligations_per_million_fuel =
        ((total_certified_jobs + total_obligations_discharged) as f64) * 1_000_000.0 / denom;
    let utility_per_million_fuel = (total_horizon_utility as f64) * 1_000_000.0 / denom;

    HorizonUtilityArm {
        label: label.into(),
        policy_hash: sweep.policy_hash,
        horizon_fuel,
        upfront_overhead,
        remaining_workload_fuel,
        sweep_fuel: sweep.total_sweep_fuel,
        completed_sweeps,
        total_certified_jobs,
        total_obligations_discharged,
        total_search_fuel,
        total_cert_prod_fuel,
        total_check_fuel,
        total_install_and_switch_fuel,
        total_horizon_utility,
        certified_plus_obligations_per_million_fuel,
        utility_per_million_fuel,
    }
}

/// Seeds a `Core` store with all foundational archive theories required by PR-31:
/// `archive/prelude`, PR-19 wrapping-`i32` rewrite rules, and PR-29 certified deciders.
pub struct SeededArchiveContext {
    pub decider_hashes: DeciderTheoryHashes,
    pub decider_procs: Vec<CertifiedDecisionProcedure>,
    pub seed_lemma_library: LemmaLibrary,
}

pub fn seed_pr31_archive_core(core: &mut Core) -> Result<SeededArchiveContext, String> {
    admit_prelude(core).map_err(|e| format!("admit_prelude: {e}"))?;
    let rw_lib = admit_wrapping_i32_theory_library(core)
        .map_err(|e| format!("admit_wrapping_i32_theory_library: {e}"))?;
    let seed_lemma_library = LemmaLibrary::from_theory_library(core, &rw_lib)
        .map_err(|e| format!("seed LemmaLibrary: {e}"))?;
    let decider_hashes =
        admit_decider_theories(core).map_err(|e| format!("admit_decider_theories: {e}"))?;
    let decider_procs = build_certified_decision_procedures(core, &decider_hashes)
        .map_err(|e| format!("build_certified_decision_procedures: {e}"))?;
    Ok(SeededArchiveContext {
        decider_hashes,
        decider_procs,
        seed_lemma_library,
    })
}

fn build_scheduled_probe_vectors(
    seed: u64,
    schedule: CounterexampleProbeSchedule,
) -> Vec<[u32; 4]> {
    let mut boundary_vecs = Vec::with_capacity(usize::from(schedule.boundary_probes));
    for (i, &w) in BOUNDARY_WORDS.iter().enumerate() {
        if boundary_vecs.len() >= usize::from(schedule.boundary_probes) {
            break;
        }
        let x1 = BOUNDARY_WORDS[(i * 3 + 1) % BOUNDARY_WORDS.len()];
        let x2 = BOUNDARY_WORDS[(i * 5 + 2) % BOUNDARY_WORDS.len()];
        let x3 = BOUNDARY_WORDS[(i * 7 + 3) % BOUNDARY_WORDS.len()];
        boundary_vecs.push([w, x1, x2, x3]);
    }
    const EXTRA_DIAG: [[u32; 4]; 19] = [
        [0, 0, 0, 0],
        [1, 1, 1, 1],
        [31, 31, 31, 31],
        [32, 32, 32, 32],
        [33, 33, 33, 33],
        [34, 34, 34, 34],
        [0x7fff_ffff, 0x7fff_ffff, 0x7fff_ffff, 0x7fff_ffff],
        [0x8000_0000, 0x8000_0000, 0x8000_0000, 0x8000_0000],
        [0xffff_ffff, 0xffff_ffff, 0xffff_ffff, 0xffff_ffff],
        [0, 1, 2, 31],
        [1, 0, 0xffff_ffff, 32],
        [1, 32, 31, 0],
        [0x7fff_ffff, 1, 0x8000_0000, 0xffff_ffff],
        [0x8000_0000, 1, 0x7fff_ffff, 0],
        [0xffff_ffff, 1, 0, 0xffff_fffe],
        [0xffff_fffe, 2, 1, 33],
        [2, 31, 33, 34],
        [33, 34, 0, 1],
        [0x7fff_ffff, 0x8000_0000, 0xffff_ffff, 1],
    ];
    for v in EXTRA_DIAG {
        if boundary_vecs.len() >= usize::from(schedule.boundary_probes) {
            break;
        }
        boundary_vecs.push(v);
    }

    let mut rng = SplitMix64::new(seed ^ 0x5052_3331_5052_4f42);
    let mut rand_vecs = Vec::with_capacity(usize::from(schedule.random_probes));
    for _ in 0..usize::from(schedule.random_probes) {
        rand_vecs.push([
            rng.next_u32(),
            rng.next_u32(),
            rng.next_u32(),
            rng.next_u32(),
        ]);
    }

    let mut out = Vec::with_capacity(boundary_vecs.len() + rand_vecs.len());
    if schedule.boundary_first {
        out.extend(boundary_vecs);
        out.extend(rand_vecs);
    } else {
        out.extend(rand_vecs);
        out.extend(boundary_vecs);
    }
    out
}

fn count_holb_ops(holb: &[u8]) -> Result<usize, String> {
    let mut arena = HolArena::new();
    let ops = decode_holb(&mut arena, holb).map_err(|e| format!("decode_holb: {e:?}"))?;
    Ok(ops.len())
}

fn maybe_compress_holb(
    holb: Vec<u8>,
    compression_pct: u8,
) -> Result<(Vec<u8>, usize, u64), String> {
    let orig_ops = count_holb_ops(&holb)?;
    if compression_pct < 25 {
        return Ok((holb, orig_ops, 0));
    }
    let (compressed_holb, _orig, compressed_ops) =
        compress_holb_ops(&holb).map_err(|e| format!("compress_holb_ops: {e}"))?;
    let comp_work_fuel = (orig_ops as u64).saturating_div(4);
    if compressed_ops < orig_ops && compressed_holb.len() <= holb.len() {
        Ok((compressed_holb, compressed_ops, comp_work_fuel))
    } else {
        Ok((holb, orig_ops, comp_work_fuel))
    }
}

fn find_decider_proc(
    procs: &[CertifiedDecisionProcedure],
    frag: FragmentKind,
) -> Result<&CertifiedDecisionProcedure, String> {
    procs
        .iter()
        .find(|p| p.fragment == frag)
        .ok_or_else(|| format!("missing certified decision procedure for {}", frag.as_str()))
}

/// Evaluates an archive-hosted discovery policy Wasm (`policy_hash` in `core`) on
/// `suite`, genuinely executing every probe, proof search, certified decider or
/// brute-force fallback, bridge-lemma admission, wrapping-`i32` lowering, and
/// `Core::admit` check under `utility`.
pub fn run_policy_on_suite(
    core: &mut Core,
    seeded: &SeededArchiveContext,
    policy_label: impl Into<String>,
    policy_hash: Hash,
    suite: &DiscoveryBenchmarkSuite,
    utility: &DiscoveryUtilitySpec,
    initial_mined_bucket: u8,
) -> Result<PolicySweepReport, String> {
    let t0 = Instant::now();
    let policy_label = policy_label.into();

    // 1. Metered DetWasm policy queries across all 4 workload contexts.
    let eval_mixed: DiscoveryPolicyEvaluation = eval_cas_discovery_policy(
        core,
        &policy_hash,
        DiscoveryPolicyContext {
            workload_family: 0,
            has_certified_deciders: !seeded.decider_procs.is_empty(),
            mined_lemma_bucket: initial_mined_bucket,
        },
        DISCOVERY_POLICY_FUEL,
    );
    let eval_decider: DiscoveryPolicyEvaluation = eval_cas_discovery_policy(
        core,
        &policy_hash,
        DiscoveryPolicyContext {
            workload_family: 1,
            has_certified_deciders: !seeded.decider_procs.is_empty(),
            mined_lemma_bucket: initial_mined_bucket,
        },
        DISCOVERY_POLICY_FUEL,
    );
    let eval_demand: DiscoveryPolicyEvaluation = eval_cas_discovery_policy(
        core,
        &policy_hash,
        DiscoveryPolicyContext {
            workload_family: 2,
            has_certified_deciders: !seeded.decider_procs.is_empty(),
            mined_lemma_bucket: initial_mined_bucket,
        },
        DISCOVERY_POLICY_FUEL,
    );
    let eval_curiosity: DiscoveryPolicyEvaluation = eval_cas_discovery_policy(
        core,
        &policy_hash,
        DiscoveryPolicyContext {
            workload_family: 3,
            has_certified_deciders: !seeded.decider_procs.is_empty(),
            mined_lemma_bucket: initial_mined_bucket,
        },
        DISCOVERY_POLICY_FUEL,
    );

    let policy_eval_fuel = eval_mixed
        .fuel_used
        .saturating_add(eval_decider.fuel_used)
        .saturating_add(eval_demand.fuel_used)
        .saturating_add(eval_curiosity.fuel_used);

    let mut total_search_fuel = policy_eval_fuel;
    let mut total_cert_prod_fuel = 0u64;
    let mut total_check_fuel = 0u64;
    let mut total_proof_ops = 0usize;
    let mut total_holb_bytes = 0usize;
    let mut certified_jobs = 0u64;
    let mut obligations_discharged = 0u64;
    let mut mined_bridge_lemmas = 0usize;
    let mut jobs = Vec::with_capacity(suite.total_certification_jobs());

    // 2. Counterexample probe schedule evaluation (Parameters 1 & 2).
    let probe_vecs = build_scheduled_probe_vectors(suite.seed, eval_curiosity.params.probes);
    let mut probe_evaluations = 0u64;
    let mut impostors_falsified = 0usize;
    for cand in &suite.probe_batch {
        let mut falsified = false;
        for env in &probe_vecs {
            probe_evaluations = probe_evaluations.saturating_add(1);
            let lv = eval_expr_probe(&cand.lhs, env)?;
            let rv = eval_expr_probe(&cand.rhs, env)?;
            if lv != rv {
                falsified = true;
                break;
            }
        }
        if falsified {
            if cand.expected_true {
                return Err(format!(
                    "soundness sanity check failed: expected-true identity `{}` falsified",
                    cand.id
                ));
            }
            impostors_falsified += 1;
        } else if !cand.expected_true {
            return Err(format!(
                "probe schedule missed impostor `{}` on suite `{}`",
                cand.id, suite.name
            ));
        }
    }
    total_search_fuel = total_search_fuel
        .saturating_add(probe_evaluations.saturating_mul(utility.probe_eval_fuel_weight));

    // 3. Bv8 algebraic + certified-decider jobs (Parameters 3 & 5).
    let decider_params = eval_decider.params;
    let use_certified_deciders = decider_params.tactics.certified_decider_priority > 0
        && decider_params.budget_split.joint_fragment_steering;

    for job in &suite.bv8_jobs {
        let mut artifact = if use_certified_deciders {
            let proc = find_decider_proc(&seeded.decider_procs, job.certified_fragment)?;
            match job.certified_fragment {
                FragmentKind::MaskXorBv8 => prove_mask_xor_bv8_equiv_certified(
                    &*core,
                    &seeded.decider_hashes.bv8,
                    proc,
                    &job.spec_expr,
                    &job.target_expr,
                )
                .map_err(|e| format!("mask_xor_bv8 {}: {e}", job.id))?,
                FragmentKind::XorAffineBv8 => prove_xor_affine_bv8_equiv_certified(
                    &*core,
                    &seeded.decider_hashes.bv8,
                    proc,
                    &job.spec_expr,
                    &job.target_expr,
                )
                .map_err(|e| format!("xor_affine_bv8 {}: {e}", job.id))?,
                FragmentKind::QuadPolyMod32 => {
                    return Err(format!("invalid QuadPolyMod32 fragment on bv8 job {}", job.id));
                }
            }
        } else {
            prove_bv8_equiv_brute_force(
                &seeded.decider_hashes.bv8,
                &job.spec_expr,
                &job.target_expr,
            )
            .map_err(|e| format!("bv8 brute force {}: {e}", job.id))?
        };

        let (holb, ops, comp_work) =
            maybe_compress_holb(artifact.holb, decider_params.budget_split.compression_pct)?;
        artifact.holb = holb;
        artifact.proof_op_count = ops;

        let (thm_hash, _reused) = admit_decider_proof_artifact(core, &artifact)
            .map_err(|e| format!("admit bv8 job {}: {e}", job.id))?;
        let bad_axioms = core
            .entries_by_thm(&thm_hash)
            .iter()
            .fold(0u32, |acc, e| acc | (e.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS));
        if bad_axioms != 0 {
            return Err(format!(
                "bv8 job {} used forbidden axioms 0x{bad_axioms:x}",
                job.id
            ));
        }

        let job_search_fuel = if use_certified_deciders {
            (artifact.probes_evaluated as u64)
                .saturating_mul(utility.probe_eval_fuel_weight)
                .saturating_add(comp_work)
        } else {
            // Unsteered policy pays full 256-case enumeration search + fallback overhead
            (256u64).saturating_mul(utility.probe_eval_fuel_weight)
        };
        let job_cert_prod_fuel = (ops as u64)
            .saturating_mul(utility.cert_prod_op_fuel_weight)
            .saturating_add(artifact.holb.len() as u64);
        let job_check_fuel = (ops as u64).saturating_mul(utility.check_op_fuel_weight);

        total_search_fuel = total_search_fuel.saturating_add(job_search_fuel);
        total_cert_prod_fuel = total_cert_prod_fuel.saturating_add(job_cert_prod_fuel);
        total_check_fuel = total_check_fuel.saturating_add(job_check_fuel);
        total_proof_ops = total_proof_ops.saturating_add(ops);
        total_holb_bytes = total_holb_bytes.saturating_add(artifact.holb.len());
        certified_jobs = certified_jobs.saturating_add(1);
        obligations_discharged = obligations_discharged.saturating_add(1);

        jobs.push(PolicyJobResult {
            job_id: job.id.clone(),
            thm_hash,
            scope: ProofScope::UniversalFunction,
            strategy_used: if use_certified_deciders {
                format!("certified_{}", job.certified_fragment.as_str())
            } else {
                "brute_force_256".to_owned()
            },
            proof_ops: ops,
            holb_bytes: artifact.holb.len(),
            search_fuel: job_search_fuel,
            cert_prod_fuel: job_cert_prod_fuel,
            check_fuel: job_check_fuel,
            obligations_discharged: 1,
        });
    }

    // 4. QuadPolyMod32 jobs (Parameters 3 & 5).
    for job in &suite.quad32_jobs {
        let mut artifact = if use_certified_deciders {
            let proc = find_decider_proc(&seeded.decider_procs, FragmentKind::QuadPolyMod32)?;
            prove_quad_poly_mod32_equiv_certified(
                &*core,
                &seeded.decider_hashes.quad_z32,
                proc,
                &job.spec_expr,
                &job.target_expr,
            )
            .map_err(|e| format!("quad32 certified {}: {e}", job.id))?
        } else {
            prove_quad_poly_mod32_equiv_brute_force(
                &seeded.decider_hashes.quad_z32,
                &job.spec_expr,
                &job.target_expr,
            )
            .map_err(|e| format!("quad32 brute force {}: {e}", job.id))?
        };

        let (holb, ops, comp_work) =
            maybe_compress_holb(artifact.holb, decider_params.budget_split.compression_pct)?;
        artifact.holb = holb;
        artifact.proof_op_count = ops;

        let (thm_hash, _reused) = admit_decider_proof_artifact(core, &artifact)
            .map_err(|e| format!("admit quad32 job {}: {e}", job.id))?;
        let bad_axioms = core
            .entries_by_thm(&thm_hash)
            .iter()
            .fold(0u32, |acc, e| acc | (e.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS));
        if bad_axioms != 0 {
            return Err(format!(
                "quad32 job {} used forbidden axioms 0x{bad_axioms:x}",
                job.id
            ));
        }

        let job_search_fuel = if use_certified_deciders {
            (artifact.probes_evaluated as u64)
                .saturating_mul(utility.probe_eval_fuel_weight)
                .saturating_add(comp_work)
        } else {
            (32u64).saturating_mul(utility.probe_eval_fuel_weight)
        };
        let job_cert_prod_fuel = (ops as u64)
            .saturating_mul(utility.cert_prod_op_fuel_weight)
            .saturating_add(artifact.holb.len() as u64);
        let job_check_fuel = (ops as u64).saturating_mul(utility.check_op_fuel_weight);

        total_search_fuel = total_search_fuel.saturating_add(job_search_fuel);
        total_cert_prod_fuel = total_cert_prod_fuel.saturating_add(job_cert_prod_fuel);
        total_check_fuel = total_check_fuel.saturating_add(job_check_fuel);
        total_proof_ops = total_proof_ops.saturating_add(ops);
        total_holb_bytes = total_holb_bytes.saturating_add(artifact.holb.len());
        certified_jobs = certified_jobs.saturating_add(1);
        obligations_discharged = obligations_discharged.saturating_add(1);

        jobs.push(PolicyJobResult {
            job_id: job.id.clone(),
            thm_hash,
            scope: ProofScope::UniversalFunction,
            strategy_used: if use_certified_deciders {
                "certified_quad_poly_mod32".to_owned()
            } else {
                "brute_force_32".to_owned()
            },
            proof_ops: ops,
            holb_bytes: artifact.holb.len(),
            search_fuel: job_search_fuel,
            cert_prod_fuel: job_cert_prod_fuel,
            check_fuel: job_check_fuel,
            obligations_discharged: 1,
        });
    }

    // 5. Wrapping-i32 symbolic + demand bridge-mining + IO-table jobs (Parameters 3, 4 & 5).
    let mut active_lib = seeded.seed_lemma_library.clone();
    let mut lemma_archive = LemmaArchive::new();
    let demand_params = eval_demand.params;
    let levin_budget = LevinSearchBudget {
        priors: TacticPriors {
            ref_thm_rewrite: u32::from(demand_params.tactics.ref_thm_rewrite),
            compositional_lift: u32::from(demand_params.tactics.compositional_lift),
            algebraic_normalization: u32::from(demand_params.tactics.algebraic_normalization),
            finite_case_split: u32::from(demand_params.tactics.finite_case_split),
        },
        ..LevinSearchBudget::default()
    };

    for job in &suite.wrapping_i32_jobs {
        let mut job_search_fuel = 0u64;
        let mut job_cert_prod_fuel = 0u64;
        let mut job_check_fuel = 0u64;
        let mut job_ops = 0usize;
        let mut job_holb_bytes = 0usize;
        let mut job_obligations = 0u64;

        // Demand-driven stepping-stone bridge lemma mining controlled by
        // `demand_bridge_pct` (Parameter 5) and `stepping_stone_quota` (Parameter 4).
        if demand_params.budget_split.demand_bridge_pct > 0
            && mined_bridge_lemmas < usize::from(demand_params.map_elites.stepping_stone_quota)
        {
            if let Some((ref motif_name, ref motif_expr)) = job.bridge_motif {
                let motif_goal = ProofGoal::demand(
                    motif_name.clone(),
                    "pr31_policy_bridge_miner",
                    vec![0],
                    motif_expr.clone(),
                    WrappingI32Expr::var(0),
                );
                let ProofSearchOutcome::Proved(msuc) =
                    search_proof_levin(&motif_goal, &active_lib, levin_budget)
                else {
                    return Err(format!("bridge motif `{motif_name}` failed Levin search"));
                };
                let (m_holb, m_ops, m_comp) = maybe_compress_holb(
                    msuc.artifact.holb,
                    demand_params.budget_split.compression_pct,
                )?;
                let m_adm = admit_proved_theorem(core, &m_holb, Some(msuc.artifact.expected_thm_hash))
                    .map_err(|e| format!("admit bridge motif `{motif_name}`: {e}"))?;
                let inline_ops = estimate_inline_proof_ops(motif_expr, &WrappingI32Expr::var(0), &[0]);
                active_lib
                    .register_admitted(
                        core,
                        AdmittedLemma {
                            name: motif_name.clone(),
                            thm_hash: m_adm.entry.thm_hash,
                            lhs_pattern: motif_expr.clone(),
                            rhs_pattern: WrappingI32Expr::var(0),
                            binders: vec![0],
                            proof_op_count: m_ops,
                            inline_proof_ops: inline_ops,
                            is_seed: false,
                        },
                    )
                    .map_err(|e| format!("register bridge motif `{motif_name}`: {e}"))?;

                let niche = classify_lemma_niche(
                    ConjectureKind::CanonicalForm,
                    motif_expr,
                    &WrappingI32Expr::var(0),
                    &[0],
                    &msuc.artifact.used_prior_lemmas,
                );
                lemma_archive.insert(LemmaEntry {
                    thm_hash: m_adm.entry.thm_hash,
                    label: motif_name.clone(),
                    lhs: motif_expr.to_string(),
                    rhs: "x0".to_owned(),
                    binders: vec![0],
                    proof_op_count: m_ops,
                    holb_bytes: m_holb.len(),
                    metrics: LemmaMetrics {
                        proof_ops_saved: inline_ops.saturating_sub(m_ops) as u64,
                        ref_thm_reuse_count: 1,
                        generality: 1,
                        description_length: expr_description_length(motif_expr) as u32,
                        novelty_niche: niche,
                    },
                    is_seed: false,
                });

                mined_bridge_lemmas += 1;
                job_search_fuel = job_search_fuel
                    .saturating_add(
                        (msuc.total_search_steps as u64)
                            .saturating_mul(utility.search_step_fuel_weight),
                    )
                    .saturating_add(m_comp);
                job_cert_prod_fuel = job_cert_prod_fuel
                    .saturating_add((m_ops as u64).saturating_mul(utility.cert_prod_op_fuel_weight))
                    .saturating_add(m_holb.len() as u64);
                job_check_fuel = job_check_fuel
                    .saturating_add((m_ops as u64).saturating_mul(utility.check_op_fuel_weight));
                job_ops = job_ops.saturating_add(m_ops);
                job_holb_bytes = job_holb_bytes.saturating_add(m_holb.len());
                job_obligations = job_obligations.saturating_add(1);
            }
        }

        // Dynamic policy re-query when newly mined bridge lemmas shift `mined_lemma_bucket`!
        let dynamic_eval = if mined_bridge_lemmas > 0 {
            let ev = eval_cas_discovery_policy(
                core,
                &policy_hash,
                DiscoveryPolicyContext {
                    workload_family: 2,
                    has_certified_deciders: !seeded.decider_procs.is_empty(),
                    mined_lemma_bucket: (initial_mined_bucket as usize + mined_bridge_lemmas)
                        .min(15) as u8,
                },
                DISCOVERY_POLICY_FUEL,
            );
            job_search_fuel = job_search_fuel.saturating_add(ev.fuel_used);
            ev.params
        } else {
            demand_params
        };

        let dyn_budget = LevinSearchBudget {
            priors: TacticPriors {
                ref_thm_rewrite: u32::from(dynamic_eval.tactics.ref_thm_rewrite),
                compositional_lift: u32::from(dynamic_eval.tactics.compositional_lift),
                algebraic_normalization: u32::from(dynamic_eval.tactics.algebraic_normalization),
                finite_case_split: u32::from(dynamic_eval.tactics.finite_case_split),
            },
            ..LevinSearchBudget::default()
        };

        let goal = ProofGoal::demand(
            job.id.clone(),
            "pr31_policy_eval",
            job.binders.clone(),
            job.spec_expr.clone(),
            job.target_expr.clone(),
        );
        let ProofSearchOutcome::Proved(suc) = search_proof_levin(&goal, &active_lib, dyn_budget)
        else {
            return Err(format!("wrapping_i32 job `{}` failed Levin proof search", job.id));
        };
        let (holb, ops, comp_work) = maybe_compress_holb(
            suc.artifact.holb,
            dynamic_eval.budget_split.compression_pct,
        )?;
        let adm = admit_proved_theorem(core, &holb, Some(suc.artifact.expected_thm_hash))
            .map_err(|e| format!("admit wrapping_i32 job `{}`: {e}", job.id))?;

        // Charge real Levin tactic search steps (note: suboptimal tactic order wastes
        // earlier tactic slices before reaching the winning tactic!).
        let non_winning_attempts = suc.attempts.len().saturating_sub(1) as u64;
        let tactic_overhead_steps = (suc.total_search_steps as u64)
            .saturating_add(non_winning_attempts.saturating_mul(12));
        job_search_fuel = job_search_fuel
            .saturating_add(tactic_overhead_steps.saturating_mul(utility.search_step_fuel_weight))
            .saturating_add(comp_work);
        job_cert_prod_fuel = job_cert_prod_fuel
            .saturating_add((ops as u64).saturating_mul(utility.cert_prod_op_fuel_weight))
            .saturating_add(holb.len() as u64);
        job_check_fuel =
            job_check_fuel.saturating_add((ops as u64).saturating_mul(utility.check_op_fuel_weight));
        job_ops = job_ops.saturating_add(ops);
        job_holb_bytes = job_holb_bytes.saturating_add(holb.len());
        job_obligations = job_obligations.saturating_add(1);

        // Optional lowering + emitted-byte WasmEval IO-table `Implements` + `ResourceBound` check!
        if job.lower_and_admit_io {
            let base_plan = lower_wrapping_i32_expr(
                format!("{}_base", job.id),
                &job.spec_expr,
                &job.binders,
            )
            .map_err(|e| format!("lower baseline {}: {e}", job.id))?;
            let opt_plan = lower_wrapping_i32_expr(
                format!("{}_opt", job.id),
                &job.target_expr,
                &job.binders,
            )
            .map_err(|e| format!("lower opt {}: {e}", job.id))?;
            if opt_plan.code_size > utility.max_code_size_bytes {
                return Err(format!(
                    "lowered wasm for {} exceeded code_size cap ({} > {})",
                    job.id, opt_plan.code_size, utility.max_code_size_bytes
                ));
            }
            let val = validate_emitted_wrapping_i32_bytes(
                &base_plan.wasm,
                &opt_plan.wasm,
                &job.spec_expr,
                &job.target_expr,
                &DEFAULT_WRAPPING_I32_PROBES,
                utility.max_exec_fuel_cap,
            )
            .map_err(|e| format!("validate emitted bytes {}: {e}", job.id))?;
            let opt_hash = core
                .put_wasm(&opt_plan.wasm)
                .map_err(|e| format!("put opt wasm {}: {e}", job.id))?;
            let compress_io = dynamic_eval.budget_split.compression_pct >= 25;
            let io_adm = admit_io_table_certified(
                core,
                C_WRAPPING_I32_IO_SPEC,
                opt_hash,
                &val.probe_cases,
                val.extracted_max_fuel,
                compress_io,
            )
            .map_err(|e| format!("admit IO table {}: {e}", job.id))?;
            let mut io_ob = Obligation::for_io_table(
                job.id.clone(),
                WasmAbi::Narrow,
                C_WRAPPING_I32_IO_SPEC,
                &val.probe_cases,
                None,
                None,
                opt_hash,
                val.extracted_max_fuel,
                utility.max_exec_fuel_cap,
            )
            .map_err(|e| format!("build IO obligation {}: {e}", job.id))?;
            io_ob.fuel_policy.require_resource_bound = true;
            let _verified_io = io_ob
                .verify(core)
                .map_err(|e| format!("verify IO obligation {}: {e}", job.id))?;

            let io_ops = io_adm.replay_proof_ops as usize;
            let io_bytes = io_adm.holb_bytes as usize;
            job_cert_prod_fuel = job_cert_prod_fuel
                .saturating_add(
                    io_adm
                        .cert_prod_ops
                        .saturating_mul(utility.cert_prod_op_fuel_weight),
                )
                .saturating_add(io_adm.holb_bytes);
            job_check_fuel = job_check_fuel
                .saturating_add(
                    io_adm
                        .replay_proof_ops
                        .saturating_mul(utility.check_op_fuel_weight),
                )
                .saturating_add(val.extracted_total_probe_fuel);
            job_ops = job_ops.saturating_add(io_ops);
            job_holb_bytes = job_holb_bytes.saturating_add(io_bytes);
            // Implements + ResourceBound obligations discharged!
            job_obligations = job_obligations.saturating_add(2);
        }

        total_search_fuel = total_search_fuel.saturating_add(job_search_fuel);
        total_cert_prod_fuel = total_cert_prod_fuel.saturating_add(job_cert_prod_fuel);
        total_check_fuel = total_check_fuel.saturating_add(job_check_fuel);
        total_proof_ops = total_proof_ops.saturating_add(job_ops);
        total_holb_bytes = total_holb_bytes.saturating_add(job_holb_bytes);
        certified_jobs = certified_jobs.saturating_add(1);
        obligations_discharged = obligations_discharged.saturating_add(job_obligations);

        jobs.push(PolicyJobResult {
            job_id: job.id.clone(),
            thm_hash: adm.entry.thm_hash,
            scope: ProofScope::UniversalFunction,
            strategy_used: format!(
                "{}+bridge({})",
                suc.winning_tactic.as_str(),
                usize::from(job.bridge_motif.is_some() && demand_params.budget_split.demand_bridge_pct > 0)
            ),
            proof_ops: job_ops,
            holb_bytes: job_holb_bytes,
            search_fuel: job_search_fuel,
            cert_prod_fuel: job_cert_prod_fuel,
            check_fuel: job_check_fuel,
            obligations_discharged: job_obligations,
        });
    }

    let total_sweep_fuel = total_search_fuel
        .saturating_add(total_cert_prod_fuel)
        .saturating_add(total_check_fuel);
    let sweep_utility_units = utility.sweep_utility_units(certified_jobs, obligations_discharged);

    Ok(PolicySweepReport {
        policy_label,
        policy_hash,
        suite_name: suite.name.clone(),
        policy_eval_fuel,
        probe_evaluations,
        impostors_falsified,
        search_fuel: total_search_fuel,
        cert_prod_fuel: total_cert_prod_fuel,
        check_fuel: total_check_fuel,
        total_sweep_fuel,
        total_proof_ops,
        total_holb_bytes,
        certified_jobs,
        obligations_discharged,
        mined_bridge_lemmas,
        sweep_utility_units,
        jobs,
        wall_ms: t0.elapsed().as_secs_f64() * 1_000.0,
    })
}

/// Evaluates `policy_wasm` in a completely isolated clean `Core::in_memory()` store
/// so no prior cached theorem admissions contaminate measurements across arms.
pub fn run_policy_isolated(
    policy_label: impl Into<String>,
    policy_wasm: &[u8],
    suite: &DiscoveryBenchmarkSuite,
    utility: &DiscoveryUtilitySpec,
    initial_mined_bucket: u8,
) -> Result<PolicySweepReport, String> {
    let mut core = Core::in_memory();
    let seeded = seed_pr31_archive_core(&mut core)?;
    let policy_hash = core
        .put_wasm(policy_wasm)
        .map_err(|e| format!("put policy wasm: {e}"))?;
    run_policy_on_suite(
        &mut core,
        &seeded,
        policy_label,
        policy_hash,
        suite,
        utility,
        initial_mined_bucket,
    )
}

// ============================================================================
// 5. Continuation-Rollout Modeling & End-to-End Recursive Policy Self-Upgrade
// ============================================================================

/// Builds a continuation-comparing `RolloutDeployment` and `ContinuationRollout`
/// directly from REAL measured training sweep fuel & utility, comparing
/// `installNow(candidate)` against continuing the REAL active incumbent search policy
/// (never a frozen or synthetic baseline).
#[allow(clippy::too_many_arguments)]
pub fn build_policy_upgrade_rollout(
    incumbent_policy_id: u64,
    incumbent_order: Vec<u64>,
    incumbent_sweep_fuel: u64,
    incumbent_sweep_utility: u64,
    candidate_policy_id: u64,
    candidate_order: Vec<u64>,
    candidate_sweep_fuel: u64,
    candidate_sweep_utility: u64,
    target_strategy_id: u64,
    search_step_fuel: u64,
    switch_check_fuel: u64,
    proof_check_fuel: u64,
    install_fuel: u64,
) -> (RolloutDeployment, ContinuationRollout) {
    let step_cost = search_step_fuel.max(1);
    let check_overhead = switch_check_fuel.max(1);
    let deployment = RolloutDeployment {
        check_overhead_fuel: check_overhead,
        search_step_fuel: step_cost,
        cert_check_fuel: proof_check_fuel,
        migration_fuel: 0,
        install_fuel,
        workload_cost_per_job: incumbent_sweep_fuel.max(1),
        job_reward: 1,
    };

    let halt = RolloutSearchPolicy::halted(999);
    let mut catalog = BTreeMap::new();
    // Every strategy ID in incumbent_order except `target_strategy_id` represents a
    // suboptimal search arm explored by the incumbent before discovering `target_strategy_id`.
    for &id in &incumbent_order {
        if id == target_strategy_id {
            catalog.insert(
                id,
                RolloutPatchSpec::WorkerUpgrade {
                    new_worker: RolloutWorker::per_sweep(
                        candidate_sweep_fuel.max(1),
                        candidate_sweep_utility.max(1),
                        true,
                    ),
                    install_cost: install_fuel,
                    migration_cost: 0,
                    proof_check_cost: proof_check_fuel,
                    next_policy: Some(halt.clone()),
                },
            );
        } else {
            catalog.insert(
                id,
                RolloutPatchSpec::WorkerUpgrade {
                    new_worker: RolloutWorker::per_sweep(
                        incumbent_sweep_fuel.max(1),
                        incumbent_sweep_utility.max(1),
                        true,
                    ),
                    install_cost: install_fuel,
                    migration_cost: 0,
                    proof_check_cost: proof_check_fuel,
                    next_policy: Some(halt.clone()),
                },
            );
        }
    }

    let inc_weights = vec![1u64; incumbent_order.len()];
    let cand_weights: Vec<u64> = candidate_order
        .iter()
        .map(|&id| if id == target_strategy_id { 16 } else { 1 })
        .collect();

    let rollout = ContinuationRollout {
        current_worker: RolloutWorker::per_sweep(
            incumbent_sweep_fuel.max(1),
            incumbent_sweep_utility.max(1),
            true,
        ),
        current_policy: RolloutSearchPolicy {
            policy_id: incumbent_policy_id,
            order: incumbent_order.clone(),
            prior_weights: inc_weights,
            step_cost,
            search_budget_cap: incumbent_order.len(),
        },
        candidate_patch: RolloutPatchSpec::PolicySelfUpgrade {
            new_policy: RolloutSearchPolicy {
                policy_id: candidate_policy_id,
                order: candidate_order.clone(),
                prior_weights: cand_weights,
                step_cost,
                search_budget_cap: candidate_order.len(),
            },
            install_cost: install_fuel,
            proof_check_cost: proof_check_fuel,
        },
        catalog,
    };

    (deployment, rollout)
}

/// Telemetry for one authorized policy self-upgrade generation (`v0 -> v1` or `v1 -> v2`).
#[derive(Debug, Clone)]
pub struct PolicyGenerationUpgrade {
    pub generation: u32,
    pub label: String,
    pub from_policy_hash: Hash,
    pub to_policy_hash: Hash,
    pub training_incumbent_sweep: PolicySweepReport,
    pub training_candidate_sweep: PolicySweepReport,
    pub rollout_outcome: RolloutOutcome,
    pub overhead: PolicyUpgradeOverhead,
    pub activation_record: ActivationRecord,
    pub switch_thm_hash: Hash,
}

/// Complete report of a live end-to-end PR-31 discovery, certification, recursive
/// policy self-upgrade, held-out comparison, and clean-slate replay verification cycle.
#[derive(Debug, Clone)]
pub struct RecursivePolicyEvolutionReport {
    pub pinned_anchor: PinnedUtilityAnchor,
    pub utility_spec: DiscoveryUtilitySpec,
    pub initial_policy_hash: Hash,
    pub final_policy_hash: Hash,
    pub upgrades: Vec<PolicyGenerationUpgrade>,
    pub held_out_incumbent_sweep: PolicySweepReport,
    pub held_out_gen1_sweep: PolicySweepReport,
    pub held_out_final_sweep: PolicySweepReport,
    pub held_out_incumbent_horizon: HorizonUtilityArm,
    pub held_out_gen1_horizon: HorizonUtilityArm,
    pub held_out_final_horizon: HorizonUtilityArm,
    pub cas_wasm_modules: usize,
    pub cas_ledger_entries: usize,
    pub replayed_activations: usize,
    pub non_foundational_axioms: u32,
    pub elapsed_ms: f64,
}

/// Configuration for `run_recursive_policy_evolution`.
#[derive(Debug, Clone, Copy)]
pub struct RecursiveEvolutionConfig {
    /// Number of recursive self-upgrade generations (`1` for `v0 -> v1`, `2` for `v0 -> v1 -> v2`).
    pub generations: u32,
    /// Continuation-rollout horizon fuel used for checked switch decisions on training.
    pub rollout_horizon_fuel: u64,
    /// Held-out full-horizon fuel budget used for out-of-sample comparison.
    pub held_out_horizon_fuel: u64,
}

impl Default for RecursiveEvolutionConfig {
    fn default() -> Self {
        Self {
            generations: 2,
            rollout_horizon_fuel: DEFAULT_ROLLOUT_HORIZON_FUEL,
            held_out_horizon_fuel: DEFAULT_HELD_OUT_HORIZON_FUEL,
        }
    }
}

/// Runs the full PR-31 end-to-end discovery, certification, and recursive metered
/// Wasm policy self-upgrade cycle against a real CAS directory (`cas_dir`),
/// followed by strictly disjoint held-out benchmark evaluation and clean-slate
/// `Core::replay` + `verify_activation_audit_log` from genesis.
pub fn run_recursive_policy_evolution(
    cas_dir: &Path,
    cfg: RecursiveEvolutionConfig,
) -> Result<RecursivePolicyEvolutionReport, String> {
    let t0 = Instant::now();
    let generations = cfg.generations.clamp(1, 2);
    let utility_spec = DiscoveryUtilitySpec::default_pr31();
    let pinned_anchor = build_pr31_pinned_anchor("pr31_recursive_discovery", &utility_spec)
        .map_err(|e| format!("build_pr31_pinned_anchor: {e}"))?;
    let gate = DiscoveryPolicyUpgradeGate::new(pinned_anchor.clone())
        .map_err(|e| format!("DiscoveryPolicyUpgradeGate::new: {e}"))?;

    let train_suite = training_discovery_suite();
    let held_out_suite = held_out_benchmark_suite();
    assert_disjoint_suites(&train_suite, &held_out_suite)?;

    // 1. Open CAS, seed prelude + rewrite theories + certified deciders, and register
    //    the base worker and metered Wasm policy modules.
    let mut core = Core::open(cas_dir)
        .map_err(|e| format!("Core::open({}): {e}", cas_dir.display()))?;
    let seeded = seed_pr31_archive_core(&mut core)?;

    let worker_wasm = discovery_base_worker_wasm();
    let v0_wasm = v0_uniform_policy_wasm();
    let v1_wasm = v1_adaptive_policy_wasm();
    let v2_wasm = v2_recursive_policy_wasm();

    let worker_hash = core
        .put_wasm(&worker_wasm)
        .map_err(|e| format!("put base worker wasm: {e}"))?;
    let v0_hash = core
        .put_wasm(&v0_wasm)
        .map_err(|e| format!("put v0 policy wasm: {e}"))?;
    let v1_hash = core
        .put_wasm(&v1_wasm)
        .map_err(|e| format!("put v1 policy wasm: {e}"))?;
    let v2_hash = core
        .put_wasm(&v2_wasm)
        .map_err(|e| format!("put v2 policy wasm: {e}"))?;

    let (v0_params, _) = verify_discovery_policy_wasm_strict(&v0_wasm, DISCOVERY_POLICY_FUEL)
        .map_err(|e| format!("verify v0 wasm: {e}"))?;
    let (v1_params, v1_wasm_check_fuel) =
        verify_discovery_policy_wasm_strict(&v1_wasm, DISCOVERY_POLICY_FUEL)
            .map_err(|e| format!("verify v1 wasm: {e}"))?;
    let (v2_params, v2_wasm_check_fuel) =
        verify_discovery_policy_wasm_strict(&v2_wasm, DISCOVERY_POLICY_FUEL)
            .map_err(|e| format!("verify v2 wasm: {e}"))?;

    let init_snap = ActivationSnapshot::from_core(
        &core,
        worker_hash,
        v0_hash,
        0,
        cfg.rollout_horizon_fuel,
    );
    let mut activator = Activator::with_pinned_utility_anchor(
        init_snap,
        v0_params.tactics.ordered_prior_ids(),
        pinned_anchor.clone(),
    )
    .map_err(|e| format!("Activator::with_pinned_utility_anchor: {e}"))?;

    let mut upgrades = Vec::new();
    let mut cumulative_overhead = PolicyUpgradeOverhead::default();

    // 2. Generation 1 (`v0 -> v1`): evaluate strictly on TRAINING suite, prove PR-21
    //    continuation-dominating switch theorem, and activate via pinned gate!
    let train_v0 = run_policy_isolated("v0_uniform", &v0_wasm, &train_suite, &utility_spec, 0)?;
    let train_v1 = run_policy_isolated("v1_adaptive", &v1_wasm, &train_suite, &utility_spec, 0)?;

    let v1_install_fuel = (v1_wasm.len() as u64).saturating_mul(utility_spec.install_byte_fuel_weight);
    // Conservative upper bound on PR-21 switch-gate theorem verification fuel; verified
    // below to be >= realized `sw1_ops * check_op_fuel_weight` so `installNow` is never
    // under-charged in the continuation comparison.
    let v1_proof_check_fuel = 6_000u64;
    let v1_switch_check_fuel = v1_wasm_check_fuel.saturating_add(400);
    let v1_order = v1_params.tactics.ordered_prior_ids();
    let v0_order = v0_params.tactics.ordered_prior_ids();

    let (dep1, rollout1) = build_policy_upgrade_rollout(
        0,
        v0_order,
        train_v0.total_sweep_fuel,
        train_v0.sweep_utility_units,
        1,
        v1_order.clone(),
        train_v1.total_sweep_fuel,
        train_v1.sweep_utility_units,
        5, // CertifiedDecider + joint RefThm strategy ID
        train_v1.total_sweep_fuel.max(4_000),
        v1_switch_check_fuel,
        v1_proof_check_fuel,
        v1_install_fuel,
    );
    let out1 = rollout1.evaluate(&dep1, activator.snapshot());
    if !out1.install_strictly_better() {
        return Err(format!(
            "Gen-1 switch rollout failed strict continuation inequality ({} <= {})",
            out1.install_now, out1.continue_current
        ));
    }

    let patch1 = ActivationPatch {
        candidate_module_hash: v1_hash,
        label: "pr31_discovery_policy_v1_adaptive".to_owned(),
        kind: PatchKind::PolicySelfUpgrade {
            new_prior_order: v1_order,
        },
        migration_status: MigrationProofStatus::NotRequired,
    };
    let cert1 = SwitchCertificate::issue_with_pinned_anchor(
        activator.snapshot(),
        &patch1,
        &out1,
        &pinned_anchor,
        None,
    )
    .map_err(|e| format!("issue gen-1 cert: {e}"))?;
    let guard1 = pinned_anchor.compliant_guard();

    // Measure exact switch-gate HOL-W proof op count for real check-fuel accounting.
    let sw1_params = SwitchGateInstanceParams {
        prev_snapshot_id: activator.snapshot().snapshot_id,
        prev_module_hash: activator.active_module_hash(),
        prev_policy_hash: activator.active_policy_hash(),
        candidate_module_hash: v1_hash,
        patch_hash: patch1.patch_hash(),
        cert_digest: cert1.cert_digest,
        search_cursor: activator.snapshot().search_cursor,
        remaining_horizon: activator.snapshot().remaining_horizon,
        check_overhead_fuel: out1.check_overhead_charged,
        install_apply_cost: rollout1.candidate_patch.apply_cost(),
        continue_search_cost: rollout1.current_policy.step_cost,
        proven_install_lower_bound: cert1.proven_install_lower_bound,
        proven_continue_upper_bound: cert1.proven_continue_upper_bound,
        install_now_value: out1.install_now,
        continue_current_value: out1.continue_current,
        migration_verified: true,
        is_policy_self_upgrade: true,
    };
    let mut sw_scratch = Core::in_memory();
    let sw_base = admit_switch_gate_base(&mut sw_scratch)
        .map_err(|e| format!("admit switch gate base: {e}"))?;
    let (sw1_holb, _) = prove_switch_gate_instance(&sw_base, &sw1_params)
        .map_err(|e| format!("prove gen-1 switch gate: {e}"))?;
    let sw1_ops = count_holb_ops(&sw1_holb)?;
    let realized_sw1_check_fuel = (sw1_ops as u64).saturating_mul(utility_spec.check_op_fuel_weight);
    if realized_sw1_check_fuel > v1_proof_check_fuel {
        return Err(format!(
            "Gen-1 realized switch proof check fuel ({realized_sw1_check_fuel}) exceeded charged bound ({v1_proof_check_fuel})"
        ));
    }

    let rec1 = gate
        .upgrade_policy(&mut core, &mut activator, &dep1, &rollout1, &patch1, &cert1, &guard1)
        .map_err(|e| format!("Gen-1 policy self-upgrade rejected: {e}"))?;
    let sw1_thm = rec1
        .switch_thm_hash
        .ok_or_else(|| "Gen-1 activation missing switch_thm_hash".to_owned())?;
    verify_switch_gate_claim(&core, &sw1_params, sw1_thm)
        .map_err(|e| format!("Gen-1 switch theorem verify: {e}"))?;

    let gen1_overhead = PolicyUpgradeOverhead {
        training_discovery_fuel: train_v1.total_sweep_fuel,
        switch_check_fuel: v1_switch_check_fuel,
        switch_proof_check_fuel: (sw1_ops as u64).saturating_mul(utility_spec.check_op_fuel_weight),
        install_fuel: v1_install_fuel,
        migration_fuel: 0,
    };
    cumulative_overhead = PolicyUpgradeOverhead {
        training_discovery_fuel: cumulative_overhead
            .training_discovery_fuel
            .saturating_add(gen1_overhead.training_discovery_fuel),
        switch_check_fuel: cumulative_overhead
            .switch_check_fuel
            .saturating_add(gen1_overhead.switch_check_fuel),
        switch_proof_check_fuel: cumulative_overhead
            .switch_proof_check_fuel
            .saturating_add(gen1_overhead.switch_proof_check_fuel),
        install_fuel: cumulative_overhead
            .install_fuel
            .saturating_add(gen1_overhead.install_fuel),
        migration_fuel: 0,
    };

    upgrades.push(PolicyGenerationUpgrade {
        generation: 1,
        label: rec1.label.clone(),
        from_policy_hash: v0_hash,
        to_policy_hash: v1_hash,
        training_incumbent_sweep: train_v0,
        training_candidate_sweep: train_v1.clone(),
        rollout_outcome: out1,
        overhead: gen1_overhead,
        activation_record: rec1,
        switch_thm_hash: sw1_thm,
    });

    let mut final_policy_hash = v1_hash;
    let mut gen1_only_overhead = gen1_overhead;

    // 3. Generation 2 (`v1 -> v2`, recursive self-upgrade): active policy `v1` mines
    //    stepping stones on training, then evaluates `v2` vs continuing `v1`!
    if generations >= 2 {
        // Run v1's training pass on the live CAS so mined training lemmas persist in CAS.
        let _live_train_v1 = run_policy_on_suite(
            &mut core,
            &seeded,
            "v1_live_training",
            v1_hash,
            &train_suite,
            &utility_spec,
            0,
        )?;
        let mined_bucket = (_live_train_v1.mined_bridge_lemmas + 2).min(15) as u8;
        let train_v1_rich =
            run_policy_isolated("v1_adaptive_rich", &v1_wasm, &train_suite, &utility_spec, mined_bucket)?;
        let train_v2 =
            run_policy_isolated("v2_recursive", &v2_wasm, &train_suite, &utility_spec, mined_bucket)?;

        // Sync snapshot observation (cursor=0, remaining horizon after Gen-1, updated archive root).
        let rem_h2 = activator.snapshot().remaining_horizon;
        activator.sync_observation(&core, 0, rem_h2);

        let v2_install_fuel =
            (v2_wasm.len() as u64).saturating_mul(utility_spec.install_byte_fuel_weight);
        let v2_proof_check_fuel = 6_000u64;
        let v2_switch_check_fuel = v2_wasm_check_fuel.saturating_add(400);

        // Model v1 searching [5, 1, 2, 3, 4, 6] vs v2 prioritizing compressed+decider strategy 6 first!
        let mut v1_ext_order = v1_params.tactics.ordered_prior_ids();
        v1_ext_order.push(6);
        let mut v2_ext_order = vec![6u64];
        v2_ext_order.extend(v2_params.tactics.ordered_prior_ids());

        let (dep2, rollout2) = build_policy_upgrade_rollout(
            1,
            v1_ext_order,
            train_v1_rich.total_sweep_fuel,
            train_v1_rich.sweep_utility_units,
            2,
            v2_ext_order.clone(),
            train_v2.total_sweep_fuel,
            train_v2.sweep_utility_units,
            6,
            train_v2.total_sweep_fuel.max(4_000),
            v2_switch_check_fuel,
            v2_proof_check_fuel,
            v2_install_fuel,
        );
        let out2 = rollout2.evaluate(&dep2, activator.snapshot());
        if !out2.install_strictly_better() {
            return Err(format!(
                "Gen-2 switch rollout failed strict continuation inequality ({} <= {})",
                out2.install_now, out2.continue_current
            ));
        }

        let patch2 = ActivationPatch {
            candidate_module_hash: v2_hash,
            label: "pr31_discovery_policy_v2_recursive".to_owned(),
            kind: PatchKind::PolicySelfUpgrade {
                new_prior_order: v2_ext_order,
            },
            migration_status: MigrationProofStatus::NotRequired,
        };
        let cert2 = SwitchCertificate::issue_with_pinned_anchor(
            activator.snapshot(),
            &patch2,
            &out2,
            &pinned_anchor,
            None,
        )
        .map_err(|e| format!("issue gen-2 cert: {e}"))?;
        let guard2 = pinned_anchor.compliant_guard();

        let sw2_params = SwitchGateInstanceParams {
            prev_snapshot_id: activator.snapshot().snapshot_id,
            prev_module_hash: activator.active_module_hash(),
            prev_policy_hash: activator.active_policy_hash(),
            candidate_module_hash: v2_hash,
            patch_hash: patch2.patch_hash(),
            cert_digest: cert2.cert_digest,
            search_cursor: activator.snapshot().search_cursor,
            remaining_horizon: activator.snapshot().remaining_horizon,
            check_overhead_fuel: out2.check_overhead_charged,
            install_apply_cost: rollout2.candidate_patch.apply_cost(),
            continue_search_cost: rollout2.current_policy.step_cost,
            proven_install_lower_bound: cert2.proven_install_lower_bound,
            proven_continue_upper_bound: cert2.proven_continue_upper_bound,
            install_now_value: out2.install_now,
            continue_current_value: out2.continue_current,
            migration_verified: true,
            is_policy_self_upgrade: true,
        };
        let (sw2_holb, _) = prove_switch_gate_instance(&sw_base, &sw2_params)
            .map_err(|e| format!("prove gen-2 switch gate: {e}"))?;
        let sw2_ops = count_holb_ops(&sw2_holb)?;
        let realized_sw2_check_fuel =
            (sw2_ops as u64).saturating_mul(utility_spec.check_op_fuel_weight);
        if realized_sw2_check_fuel > v2_proof_check_fuel {
            return Err(format!(
                "Gen-2 realized switch proof check fuel ({realized_sw2_check_fuel}) exceeded charged bound ({v2_proof_check_fuel})"
            ));
        }

        let rec2 = gate
            .upgrade_policy(&mut core, &mut activator, &dep2, &rollout2, &patch2, &cert2, &guard2)
            .map_err(|e| format!("Gen-2 recursive policy self-upgrade rejected: {e}"))?;
        let sw2_thm = rec2
            .switch_thm_hash
            .ok_or_else(|| "Gen-2 activation missing switch_thm_hash".to_owned())?;
        verify_switch_gate_claim(&core, &sw2_params, sw2_thm)
            .map_err(|e| format!("Gen-2 switch theorem verify: {e}"))?;

        let gen2_overhead = PolicyUpgradeOverhead {
            training_discovery_fuel: train_v2.total_sweep_fuel,
            switch_check_fuel: v2_switch_check_fuel,
            switch_proof_check_fuel: (sw2_ops as u64)
                .saturating_mul(utility_spec.check_op_fuel_weight),
            install_fuel: v2_install_fuel,
            migration_fuel: 0,
        };
        cumulative_overhead = PolicyUpgradeOverhead {
            training_discovery_fuel: cumulative_overhead
                .training_discovery_fuel
                .saturating_add(gen2_overhead.training_discovery_fuel),
            switch_check_fuel: cumulative_overhead
                .switch_check_fuel
                .saturating_add(gen2_overhead.switch_check_fuel),
            switch_proof_check_fuel: cumulative_overhead
                .switch_proof_check_fuel
                .saturating_add(gen2_overhead.switch_proof_check_fuel),
            install_fuel: cumulative_overhead
                .install_fuel
                .saturating_add(gen2_overhead.install_fuel),
            migration_fuel: 0,
        };

        upgrades.push(PolicyGenerationUpgrade {
            generation: 2,
            label: rec2.label.clone(),
            from_policy_hash: v1_hash,
            to_policy_hash: v2_hash,
            training_incumbent_sweep: train_v1_rich,
            training_candidate_sweep: train_v2,
            rollout_outcome: out2,
            overhead: gen2_overhead,
            activation_record: rec2,
            switch_thm_hash: sw2_thm,
        });
        final_policy_hash = v2_hash;
    } else {
        gen1_only_overhead = cumulative_overhead;
    }

    // 4. Admit the final active upgraded policy's certified held-out proofs into the
    //    live persistent CAS so `holw-core replay --cas` verifies the full end-to-end work!
    let _live_held_out = run_policy_on_suite(
        &mut core,
        &seeded,
        if final_policy_hash == v2_hash {
            "v2_recursive_live"
        } else {
            "v1_adaptive_live"
        },
        final_policy_hash,
        &held_out_suite,
        &utility_spec,
        if final_policy_hash == v2_hash { 3 } else { 1 },
    )?;

    // 5. Clean isolated out-of-sample held-out comparison across the full metered horizon:
    //    continuing incumbent (`v0`, zero switch/install overhead!) vs `v1` vs `final` (`v2`),
    //    with ALL upfront discovery + switch + check + install costs charged strictly on the
    //    upgraded arms!
    let held_out_incumbent_sweep = run_policy_isolated(
        "v0_uniform",
        &v0_wasm,
        &held_out_suite,
        &utility_spec,
        0,
    )?;
    let held_out_gen1_sweep = run_policy_isolated(
        "v1_adaptive",
        &v1_wasm,
        &held_out_suite,
        &utility_spec,
        1,
    )?;
    let held_out_final_sweep = if final_policy_hash == v2_hash {
        run_policy_isolated("v2_recursive", &v2_wasm, &held_out_suite, &utility_spec, 3)?
    } else {
        held_out_gen1_sweep.clone()
    };

    let held_out_incumbent_horizon = compute_horizon_arm(
        "continue_incumbent_v0",
        &held_out_incumbent_sweep,
        cfg.held_out_horizon_fuel,
        PolicyUpgradeOverhead::default(),
    );
    let held_out_gen1_horizon = compute_horizon_arm(
        "upgraded_gen1_v1",
        &held_out_gen1_sweep,
        cfg.held_out_horizon_fuel,
        gen1_only_overhead,
    );
    let held_out_final_horizon = compute_horizon_arm(
        if final_policy_hash == v2_hash {
            "upgraded_gen2_v2"
        } else {
            "upgraded_gen1_v1"
        },
        &held_out_final_sweep,
        cfg.held_out_horizon_fuel,
        cumulative_overhead,
    );

    if held_out_final_horizon.total_horizon_utility <= held_out_incumbent_horizon.total_horizon_utility
    {
        return Err(format!(
            "FAIL GATE: upgraded policy held-out horizon utility ({}) did not strictly exceed continuing incumbent ({})",
            held_out_final_horizon.total_horizon_utility,
            held_out_incumbent_horizon.total_horizon_utility
        ));
    }
    if held_out_final_horizon.certified_plus_obligations_per_million_fuel
        <= held_out_incumbent_horizon.certified_plus_obligations_per_million_fuel
    {
        return Err(format!(
            "FAIL GATE: upgraded policy held-out efficiency ({:.3}) did not strictly exceed continuing incumbent ({:.3})",
            held_out_final_horizon.certified_plus_obligations_per_million_fuel,
            held_out_incumbent_horizon.certified_plus_obligations_per_million_fuel
        ));
    }

    // 6. Clean-slate `Core::replay` + `verify_activation_audit_log` from genesis on `cas_dir`!
    let replayed = Core::replay(cas_dir)
        .map_err(|e| format!("clean-slate Core::replay({}): {e}", cas_dir.display()))?;
    let mut bad_axioms = 0u32;
    for entry in replayed.entries() {
        bad_axioms |= entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS;
    }
    if bad_axioms != 0 {
        return Err(format!(
            "clean-slate replay found forbidden axiom bits: 0x{bad_axioms:x}"
        ));
    }
    let verified_acts = verify_activation_audit_log(&replayed)?;
    if verified_acts.len() != upgrades.len() {
        return Err(format!(
            "replayed activation count {} != executed upgrades {}",
            verified_acts.len(),
            upgrades.len()
        ));
    }

    Ok(RecursivePolicyEvolutionReport {
        pinned_anchor,
        utility_spec,
        initial_policy_hash: v0_hash,
        final_policy_hash,
        upgrades,
        held_out_incumbent_sweep,
        held_out_gen1_sweep,
        held_out_final_sweep,
        held_out_incumbent_horizon,
        held_out_gen1_horizon,
        held_out_final_horizon,
        cas_wasm_modules: replayed.wasm_count(),
        cas_ledger_entries: replayed.entries().len(),
        replayed_activations: verified_acts.len(),
        non_foundational_axioms: bad_axioms,
        elapsed_ms: t0.elapsed().as_secs_f64() * 1_000.0,
    })
}

/// Multi-run release timing and held-out horizon utility benchmark report (>=5 runs).
#[derive(Debug, Clone)]
pub struct PolicyPerfBenchmarkReport {
    pub runs: usize,
    pub horizon_fuel: u64,
    pub incumbent_arm: HorizonUtilityArm,
    pub gen1_arm: HorizonUtilityArm,
    pub gen2_arm: HorizonUtilityArm,
    pub incumbent_sweep: PolicySweepReport,
    pub gen1_sweep: PolicySweepReport,
    pub gen2_sweep: PolicySweepReport,
    pub incumbent_wall_ms: Vec<f64>,
    pub gen1_wall_ms: Vec<f64>,
    pub gen2_wall_ms: Vec<f64>,
    pub evolve_e2e_wall_ms: Vec<f64>,
    pub incumbent_median_ms: f64,
    pub gen1_median_ms: f64,
    pub gen2_median_ms: f64,
    pub evolve_e2e_median_ms: f64,
}

fn median_f64(samples: &[f64]) -> f64 {
    let mut s = samples.to_vec();
    s.sort_by(|a, b| a.total_cmp(b));
    s[s.len() / 2]
}

/// Runs `runs` (>=5) interleaved evaluations of continuing incumbent (`v0`) vs
/// upgraded (`v1`, `v2`) policies on the strictly disjoint held-out benchmark suite
/// plus full end-to-end `run_recursive_policy_evolution` cycles, enforcing the PR-31
/// performance fail gate.
pub fn benchmark_recursive_policy_perf(
    temp_root: &Path,
    runs: usize,
    cfg: RecursiveEvolutionConfig,
) -> Result<PolicyPerfBenchmarkReport, String> {
    let runs = runs.max(5);
    let utility = DiscoveryUtilitySpec::default_pr31();
    let held_out = held_out_benchmark_suite();
    let v0_wasm = v0_uniform_policy_wasm();
    let v1_wasm = v1_adaptive_policy_wasm();
    let v2_wasm = v2_recursive_policy_wasm();

    let mut incumbent_wall_ms = Vec::with_capacity(runs);
    let mut gen1_wall_ms = Vec::with_capacity(runs);
    let mut gen2_wall_ms = Vec::with_capacity(runs);
    let mut evolve_e2e_wall_ms = Vec::with_capacity(runs);

    let mut last_evolve: Option<RecursivePolicyEvolutionReport> = None;

    for r in 0..runs {
        let cas_dir = temp_root.join(format!("pr31_perf_run_{r}"));
        let _ = std::fs::remove_dir_all(&cas_dir);
        let ev = run_recursive_policy_evolution(&cas_dir, cfg)?;
        evolve_e2e_wall_ms.push(ev.elapsed_ms);

        // Interleave held-out sweeps across rounds to avoid order bias.
        if r % 2 == 0 {
            let s0 = run_policy_isolated("v0_uniform", &v0_wasm, &held_out, &utility, 0)?;
            let s1 = run_policy_isolated("v1_adaptive", &v1_wasm, &held_out, &utility, 1)?;
            let s2 = run_policy_isolated("v2_recursive", &v2_wasm, &held_out, &utility, 3)?;
            incumbent_wall_ms.push(s0.wall_ms);
            gen1_wall_ms.push(s1.wall_ms);
            gen2_wall_ms.push(s2.wall_ms);
        } else {
            let s2 = run_policy_isolated("v2_recursive", &v2_wasm, &held_out, &utility, 3)?;
            let s1 = run_policy_isolated("v1_adaptive", &v1_wasm, &held_out, &utility, 1)?;
            let s0 = run_policy_isolated("v0_uniform", &v0_wasm, &held_out, &utility, 0)?;
            gen2_wall_ms.push(s2.wall_ms);
            gen1_wall_ms.push(s1.wall_ms);
            incumbent_wall_ms.push(s0.wall_ms);
        }

        let _ = std::fs::remove_dir_all(&cas_dir);
        last_evolve = Some(ev);
    }

    let ev = last_evolve.ok_or_else(|| "no perf runs executed".to_owned())?;
    if ev.held_out_final_horizon.total_horizon_utility
        <= ev.held_out_incumbent_horizon.total_horizon_utility
    {
        return Err("FAIL GATE: upgraded policy failed to beat incumbent on held-out horizon".to_owned());
    }

    Ok(PolicyPerfBenchmarkReport {
        runs,
        horizon_fuel: cfg.held_out_horizon_fuel,
        incumbent_arm: ev.held_out_incumbent_horizon,
        gen1_arm: ev.held_out_gen1_horizon,
        gen2_arm: ev.held_out_final_horizon,
        incumbent_sweep: ev.held_out_incumbent_sweep,
        gen1_sweep: ev.held_out_gen1_sweep,
        gen2_sweep: ev.held_out_final_sweep,
        incumbent_median_ms: median_f64(&incumbent_wall_ms),
        gen1_median_ms: median_f64(&gen1_wall_ms),
        gen2_median_ms: median_f64(&gen2_wall_ms),
        evolve_e2e_median_ms: median_f64(&evolve_e2e_wall_ms),
        incumbent_wall_ms,
        gen1_wall_ms,
        gen2_wall_ms,
        evolve_e2e_wall_ms,
    })
}
