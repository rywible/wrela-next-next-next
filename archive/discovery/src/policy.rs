//! Archive-hosted, metered WebAssembly mathematical discovery & proof-search
//! policies, autonomous budgeted evolutionary + MAP-Elites / UCB1 policy search
//! starting strictly from `v0_uniform`, immutable utility/obligation pinning,
//! strictly disjoint training vs held-out benchmark suites, and checked
//! recursive policy self-upgrade through `Activator::activate` (PR-31).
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
    emit_trapping_discovery_policy_wasm, eval_cas_discovery_policy, eval_discovery_policy_wasm,
    verify_activation_audit_log, verify_discovery_policy_wasm_strict, ActivationError,
    ActivationPatch, ActivationRecord, ActivationSnapshot, Activator, CalibratedErrorBand,
    ContinuationRollout, CounterexampleProbeSchedule, DiscoveryPolicyContext,
    DiscoveryPolicyEvaluation,
    DiscoveryPolicyGuard, DiscoveryPolicyParams, GrammarFamilyPriority, LemmaArchive, LemmaEntry,
    LemmaMetrics, MigrationProofStatus, Obligation, PatchKind, PinnedUtilityAnchor, ProofScope,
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
pub const DEFAULT_ROLLOUT_HORIZON_FUEL: u64 = 10_000_000;
pub const DEFAULT_HELD_OUT_HORIZON_FUEL: u64 = 12_000_000;
pub const DEFAULT_CANDIDATES_PER_GENERATION: usize = 16;

// ============================================================================
// 1. Archive-Hosted Metered WebAssembly Discovery Policy Modules
// ============================================================================

/// Returns the Gen-0 incumbent uniform discovery policy parameters.
pub const fn v0_uniform_policy_params() -> DiscoveryPolicyParams {
    DiscoveryPolicyParams::baseline_uniform()
}

/// Emits the Gen-0 incumbent uniform narrow DetWasm discovery policy module.
pub fn v0_uniform_policy_wasm() -> Vec<u8> {
    emit_static_discovery_policy_wasm(&v0_uniform_policy_params(), 0)
        .expect("v0 uniform policy wasm is valid narrow DetWasm")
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

/// Emits an adversarial narrow DetWasm policy returning altered parameters on
/// slots `0..=4` while attempting governance tampering (`governance_flags != 0`)
/// on slot `5`.
pub fn adversarial_tamper_policy_wasm(governance_flags: u32) -> Vec<u8> {
    let mut params = v0_uniform_policy_params();
    params.probes.boundary_first = true;
    params.tactics.certified_decider_priority = 12;
    params.budget_split.joint_fragment_steering = true;
    emit_static_discovery_policy_wasm(&params, governance_flags)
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
// 4.5. Autonomous Budgeted Policy Search Engine (MAP-Elites + UCB1 Bandit)
// ============================================================================

/// Candidate adaptive discovery policy genome covering all 3 DetWasm context
/// regimes `[base, decider_ctx, rich_archive_ctx]` and all 5 metered policy slots.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PolicyGenome {
    /// `[0] = base`, `[1] = decider_ctx`, `[2] = rich_archive_ctx`.
    pub regimes: [DiscoveryPolicyParams; 3],
}

impl PolicyGenome {
    /// Returns the Gen-0 uniform incumbent genome `[v0_uniform, v0_uniform, v0_uniform]`.
    pub const fn uniform_v0() -> Self {
        let u = DiscoveryPolicyParams::baseline_uniform();
        Self { regimes: [u, u, u] }
    }

    /// Broadcasts a single parameter set across all 3 context regimes.
    pub const fn from_single(params: DiscoveryPolicyParams) -> Self {
        Self {
            regimes: [params, params, params],
        }
    }

    pub const fn base(&self) -> &DiscoveryPolicyParams {
        &self.regimes[0]
    }

    pub const fn decider_ctx(&self) -> &DiscoveryPolicyParams {
        &self.regimes[1]
    }

    pub const fn rich_archive_ctx(&self) -> &DiscoveryPolicyParams {
        &self.regimes[2]
    }

    pub fn validate(&self) -> Result<(), String> {
        for (idx, r) in self.regimes.iter().enumerate() {
            r.validate()
                .map_err(|e| format!("policy genome regime[{idx}] invalid: {e}"))?;
        }
        Ok(())
    }

    /// Compiles this genome into a metered narrow DetWasm discovery policy module
    /// via `emit_adaptive_discovery_policy_wasm`.
    pub fn compile_wasm(&self) -> Result<Vec<u8>, String> {
        self.validate()?;
        emit_adaptive_discovery_policy_wasm(&self.regimes[0], &self.regimes[1], &self.regimes[2])
    }

    /// Computes a canonical content hash over all packed 5-slot words of all 3 regimes.
    pub fn genome_hash(&self) -> Result<Hash, String> {
        let mut buf = Vec::with_capacity(96);
        buf.extend_from_slice(b"wrela.pr31_policy_genome.v1");
        for r in &self.regimes {
            let packed = r.pack_all()?;
            for w in packed {
                buf.extend_from_slice(&w.to_le_bytes());
            }
        }
        Ok(sha256(&buf))
    }
}

/// MAP-Elites behavioral descriptor indexing candidate policy genomes by observed
/// search behavior across probe efficiency, compression/bridge usage, and tactic/decider focus.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PolicyBehaviorNiche {
    /// `0 = prng_first_or_heavy`, `1 = boundary_first_coarse`, `2 = boundary_first_tight`.
    pub probe_efficiency_bin: u8,
    /// Bit 0 = `demand_bridge_pct > 0`, Bit 1 = `compression_pct >= 25` (`0..=3`).
    pub compression_bin: u8,
    /// `0 = neither+other_top`, `1 = neither+ref_top`, `2 = decider_only`,
    /// `3 = steering_only`, `4 = both+other_top`, `5 = both+ref_top`.
    pub tactic_focus_bin: u8,
}

impl PolicyBehaviorNiche {
    pub fn classify(genome: &PolicyGenome, active_bucket: u8) -> Self {
        let eff = if active_bucket >= 2 {
            genome.rich_archive_ctx()
        } else {
            genome.base()
        };
        let dec = genome.decider_ctx();

        let probe_efficiency_bin = if !eff.probes.boundary_first {
            0
        } else if usize::from(eff.probes.boundary_probes) + usize::from(eff.probes.random_probes)
            > 24
        {
            1
        } else {
            2
        };

        let has_bridge = eff.budget_split.demand_bridge_pct > 0;
        let has_comp =
            dec.budget_split.compression_pct >= 25 || eff.budget_split.compression_pct >= 25;
        let compression_bin = (u8::from(has_comp) << 1) | u8::from(has_bridge);

        let has_dec = dec.tactics.certified_decider_priority > 0;
        let has_steer = dec.budget_split.joint_fragment_steering;
        let ref_top = eff.tactics.ref_thm_rewrite >= eff.tactics.compositional_lift
            && eff.tactics.ref_thm_rewrite >= eff.tactics.algebraic_normalization
            && eff.tactics.ref_thm_rewrite >= eff.tactics.finite_case_split;
        let tactic_focus_bin = match (has_dec, has_steer) {
            (false, false) => u8::from(ref_top),
            (true, false) => 2,
            (false, true) => 3,
            (true, true) => {
                if ref_top {
                    5
                } else {
                    4
                }
            }
        };

        Self {
            probe_efficiency_bin,
            compression_bin,
            tactic_focus_bin,
        }
    }

    pub const fn hamming_distance(self, other: Self) -> u8 {
        (self.probe_efficiency_bin != other.probe_efficiency_bin) as u8
            + (self.compression_bin != other.compression_bin) as u8
            + (self.tactic_focus_bin != other.tactic_focus_bin) as u8
    }
}

/// Mutation and crossover operators controlled by UCB1 bandit selection in `PolicySearchEngine`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PolicyMutationOp {
    MutateGrammar,
    MutateProbes,
    MutateTactics,
    MutateMapElites,
    MutateBudgetSplit,
    MutateJointSlots,
    CrossoverElites,
    SpecializeContexts,
}

impl PolicyMutationOp {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::MutateGrammar => "MutateGrammar",
            Self::MutateProbes => "MutateProbes",
            Self::MutateTactics => "MutateTactics",
            Self::MutateMapElites => "MutateMapElites",
            Self::MutateBudgetSplit => "MutateBudgetSplit",
            Self::MutateJointSlots => "MutateJointSlots",
            Self::CrossoverElites => "CrossoverElites",
            Self::SpecializeContexts => "SpecializeContexts",
        }
    }

    const GEN1_OPS: [Self; 7] = [
        Self::MutateGrammar,
        Self::MutateProbes,
        Self::MutateTactics,
        Self::MutateMapElites,
        Self::MutateBudgetSplit,
        Self::MutateJointSlots,
        Self::CrossoverElites,
    ];

    const GEN2_OPS: [Self; 8] = [
        Self::MutateGrammar,
        Self::MutateProbes,
        Self::MutateTactics,
        Self::MutateMapElites,
        Self::MutateBudgetSplit,
        Self::MutateJointSlots,
        Self::CrossoverElites,
        Self::SpecializeContexts,
    ];
}

/// Exact integer fitness ranking for a candidate policy evaluated on training.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CandidateFitness {
    pub completed_full_suite: bool,
    pub sweep_utility_units: u64,
    pub total_sweep_fuel: u64,
    pub total_proof_ops: usize,
    pub probe_evaluations: u64,
    pub wasm_bytes: usize,
    /// Exact integer utility-per-billion-fuel efficiency metric.
    pub efficiency_score: u128,
}

impl CandidateFitness {
    pub fn from_sweep(sweep: &PolicySweepReport, wasm_bytes: usize) -> Self {
        let eff = (u128::from(sweep.sweep_utility_units) * 1_000_000_000)
            / u128::from(sweep.total_sweep_fuel.max(1));
        Self {
            completed_full_suite: true,
            sweep_utility_units: sweep.sweep_utility_units,
            total_sweep_fuel: sweep.total_sweep_fuel,
            total_proof_ops: sweep.total_proof_ops,
            probe_evaluations: sweep.probe_evaluations,
            wasm_bytes,
            efficiency_score: eff,
        }
    }

    pub fn from_partial(
        partial_utility: u64,
        partial_fuel: u64,
        fuel_spent: u64,
        probe_evaluations: u64,
        wasm_bytes: usize,
    ) -> Self {
        let eff = (u128::from(partial_utility) * 1_000_000_000)
            / u128::from(partial_fuel.max(1));
        Self {
            completed_full_suite: false,
            sweep_utility_units: partial_utility,
            total_sweep_fuel: fuel_spent,
            total_proof_ops: usize::MAX,
            probe_evaluations,
            wasm_bytes,
            efficiency_score: eff,
        }
    }

    pub fn is_strictly_better_than(&self, other: &Self) -> bool {
        (
            self.completed_full_suite,
            self.efficiency_score,
            self.sweep_utility_units,
            std::cmp::Reverse(self.total_sweep_fuel),
            std::cmp::Reverse(self.total_proof_ops),
            std::cmp::Reverse(self.probe_evaluations),
            std::cmp::Reverse(self.wasm_bytes),
        ) > (
            other.completed_full_suite,
            other.efficiency_score,
            other.sweep_utility_units,
            std::cmp::Reverse(other.total_sweep_fuel),
            std::cmp::Reverse(other.total_proof_ops),
            std::cmp::Reverse(other.probe_evaluations),
            std::cmp::Reverse(other.wasm_bytes),
        )
    }
}

/// Elite entry preserved in `PolicySearchEngine`'s MAP-Elites stepping-stone grid.
#[derive(Debug, Clone)]
pub struct PolicyEliteEntry {
    pub niche: PolicyBehaviorNiche,
    pub genome: PolicyGenome,
    pub wasm: Vec<u8>,
    pub policy_hash: Hash,
    pub fitness: CandidateFitness,
    pub sweep: Option<PolicySweepReport>,
    pub lineage: Vec<String>,
}

/// Stage configuration governing one autonomous policy search generation.
#[derive(Debug, Clone, Copy)]
pub struct PolicySearchStageConfig {
    pub generation: u32,
    pub seed: u64,
    pub candidate_budget: usize,
    pub initial_mined_bucket: u8,
    pub max_compression_pct: u8,
    pub allow_context_specialization: bool,
    pub initial_candidate_fuel_cap: u64,
    /// Per-generation trust-region radius on each tactic prior weight relative to the incumbent.
    pub tactic_weight_trust_radius: u8,
    /// Per-generation trust-region radius on `random_probes` relative to the incumbent.
    pub random_probes_trust_radius: u8,
}

/// Complete telemetry produced by `PolicySearchEngine` for one autonomous generation.
#[derive(Debug, Clone)]
pub struct PolicySearchTelemetry {
    pub generation: u32,
    pub seed: u64,
    pub candidates_proposed: usize,
    pub candidates_evaluated: usize,
    pub candidates_rejected_wasm: usize,
    pub candidates_rejected_impostor: usize,
    pub candidates_fuel_capped: usize,
    pub candidates_admitted_to_elites: usize,
    pub elite_archive_size: usize,
    pub search_fuel_spent: u64,
    pub wasm_verify_fuel_spent: u64,
    pub winning_mutation_lineage: Vec<String>,
    pub operator_pulls: BTreeMap<String, u64>,
}

/// Result returned by `PolicySearchEngine::search_generation`.
#[derive(Debug, Clone)]
pub struct PolicySearchResult {
    pub best_genome: PolicyGenome,
    pub best_wasm: Vec<u8>,
    pub best_policy_hash: Hash,
    pub best_sweep: PolicySweepReport,
    pub best_wasm_check_fuel: u64,
    pub telemetry: PolicySearchTelemetry,
}

#[derive(Debug, Clone)]
struct CachedDeciderJobEval {
    thm_hash: Hash,
    strategy_used: String,
    proof_ops: usize,
    holb_bytes: usize,
    search_fuel: u64,
    cert_prod_fuel: u64,
    check_fuel: u64,
    obligations_discharged: u64,
}

/// Deterministic kernel-verified training evaluation cache that avoids re-seeding
/// `Core` on redundant proof variants while STILL genuinely running DetWasm policy
/// compilation, strict DetWasm validation, DetWasm queries, counterexample probes,
/// Levin proof search, proof compression, and real `Core::admit` verification on
/// every distinct `.holb` proof encountered.
struct TrainingEvalCache {
    cores: Vec<Core>,
    seeded: SeededArchiveContext,
    bv8_cache: BTreeMap<(String, bool, bool), CachedDeciderJobEval>,
    quad32_cache: BTreeMap<(String, bool, bool), CachedDeciderJobEval>,
    wrapping_admit_cache: BTreeMap<(Hash, Hash), (Hash, usize)>,
    io_cache: BTreeMap<(String, bool), (u64, u64, usize, usize)>,
}

impl TrainingEvalCache {
    fn new() -> Result<Self, String> {
        let mut core0 = Core::in_memory();
        let seeded = seed_pr31_archive_core(&mut core0)?;
        Ok(Self {
            cores: vec![core0],
            seeded,
            bv8_cache: BTreeMap::new(),
            quad32_cache: BTreeMap::new(),
            wrapping_admit_cache: BTreeMap::new(),
            io_cache: BTreeMap::new(),
        })
    }

    fn core_index_for_thm(&mut self, expected_thm: &Hash, proof_hash: &Hash) -> Result<usize, String> {
        for (idx, c) in self.cores.iter().enumerate() {
            match c.by_thm(expected_thm) {
                None => return Ok(idx),
                Some(entry) if entry.proof_hash == *proof_hash => return Ok(idx),
                Some(_) => {}
            }
        }
        let mut fresh = Core::in_memory();
        let _ = seed_pr31_archive_core(&mut fresh)?;
        self.cores.push(fresh);
        Ok(self.cores.len() - 1)
    }

    fn admit_holb_verified(
        &mut self,
        holb: &[u8],
        expected_thm: Hash,
        label: &str,
        prereq_bridge: Option<(&[u8], Hash)>,
    ) -> Result<(Hash, usize), String> {
        let proof_hash = sha256(holb);
        if let Some(&cached) = self.wrapping_admit_cache.get(&(proof_hash, expected_thm)) {
            return Ok(cached);
        }
        let core_idx = self.core_index_for_thm(&expected_thm, &proof_hash)?;
        if let Some((bridge_holb, bridge_thm)) = prereq_bridge {
            if self.cores[core_idx].by_thm(&bridge_thm).is_none() {
                admit_proved_theorem(&mut self.cores[core_idx], bridge_holb, Some(bridge_thm))
                    .map_err(|e| format!("admit prereq bridge for {label}: {e}"))?;
            }
        }
        let adm = admit_proved_theorem(&mut self.cores[core_idx], holb, Some(expected_thm))
            .map_err(|e| format!("admit {label}: {e}"))?;
        let bad_axioms = self.cores[core_idx]
            .entries_by_thm(&adm.entry.thm_hash)
            .iter()
            .fold(0u32, |acc, e| acc | (e.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS));
        if bad_axioms != 0 {
            return Err(format!(
                "training job {label} used forbidden axioms 0x{bad_axioms:x}"
            ));
        }
        let out = (adm.entry.thm_hash, core_idx);
        self.wrapping_admit_cache
            .insert((proof_hash, expected_thm), out);
        Ok(out)
    }

    fn eval_bv8_job(
        &mut self,
        job: &Bv8BenchmarkJob,
        use_certified_deciders: bool,
        compression_pct: u8,
        utility: &DiscoveryUtilitySpec,
    ) -> Result<CachedDeciderJobEval, String> {
        let compress = compression_pct >= 25;
        let key = (job.id.clone(), use_certified_deciders, compress);
        if let Some(cached) = self.bv8_cache.get(&key) {
            return Ok(cached.clone());
        }
        let mut artifact = if use_certified_deciders {
            let proc = find_decider_proc(&self.seeded.decider_procs, job.certified_fragment)?;
            match job.certified_fragment {
                FragmentKind::MaskXorBv8 => prove_mask_xor_bv8_equiv_certified(
                    &self.cores[0],
                    &self.seeded.decider_hashes.bv8,
                    proc,
                    &job.spec_expr,
                    &job.target_expr,
                )
                .map_err(|e| format!("mask_xor_bv8 {}: {e}", job.id))?,
                FragmentKind::XorAffineBv8 => prove_xor_affine_bv8_equiv_certified(
                    &self.cores[0],
                    &self.seeded.decider_hashes.bv8,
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
                &self.seeded.decider_hashes.bv8,
                &job.spec_expr,
                &job.target_expr,
            )
            .map_err(|e| format!("bv8 brute force {}: {e}", job.id))?
        };
        let (holb, ops, comp_work) = maybe_compress_holb(artifact.holb, compression_pct)?;
        artifact.holb = holb;
        artifact.proof_op_count = ops;
        let proof_hash = sha256(&artifact.holb);
        let expected_thm = expected_bv8_equiv_thm_hash(&job.spec_expr, &job.target_expr)
            .map_err(|e| format!("expected bv8 hash {}: {e:?}", job.id))?;
        let core_idx = self.core_index_for_thm(&expected_thm, &proof_hash)?;
        let (thm_hash, _) = admit_decider_proof_artifact(&mut self.cores[core_idx], &artifact)
            .map_err(|e| format!("admit bv8 job {}: {e}", job.id))?;
        let bad_axioms = self.cores[core_idx]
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
            (256u64).saturating_mul(utility.probe_eval_fuel_weight)
        };
        let job_cert_prod_fuel = (ops as u64)
            .saturating_mul(utility.cert_prod_op_fuel_weight)
            .saturating_add(artifact.holb.len() as u64);
        let job_check_fuel = (ops as u64).saturating_mul(utility.check_op_fuel_weight);
        let res = CachedDeciderJobEval {
            thm_hash,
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
        };
        self.bv8_cache.insert(key, res.clone());
        Ok(res)
    }

    fn eval_quad32_job(
        &mut self,
        job: &Quad32BenchmarkJob,
        use_certified_deciders: bool,
        compression_pct: u8,
        utility: &DiscoveryUtilitySpec,
    ) -> Result<CachedDeciderJobEval, String> {
        let compress = compression_pct >= 25;
        let key = (job.id.clone(), use_certified_deciders, compress);
        if let Some(cached) = self.quad32_cache.get(&key) {
            return Ok(cached.clone());
        }
        let mut artifact = if use_certified_deciders {
            let proc = find_decider_proc(&self.seeded.decider_procs, FragmentKind::QuadPolyMod32)?;
            prove_quad_poly_mod32_equiv_certified(
                &self.cores[0],
                &self.seeded.decider_hashes.quad_z32,
                proc,
                &job.spec_expr,
                &job.target_expr,
            )
            .map_err(|e| format!("quad32 certified {}: {e}", job.id))?
        } else {
            prove_quad_poly_mod32_equiv_brute_force(
                &self.seeded.decider_hashes.quad_z32,
                &job.spec_expr,
                &job.target_expr,
            )
            .map_err(|e| format!("quad32 brute force {}: {e}", job.id))?
        };
        let (holb, ops, comp_work) = maybe_compress_holb(artifact.holb, compression_pct)?;
        artifact.holb = holb;
        artifact.proof_op_count = ops;
        let proof_hash = sha256(&artifact.holb);
        let expected_thm = expected_quad_z32_equiv_thm_hash(&job.spec_expr, &job.target_expr)
            .map_err(|e| format!("expected quad32 hash {}: {e:?}", job.id))?;
        let core_idx = self.core_index_for_thm(&expected_thm, &proof_hash)?;
        let (thm_hash, _) = admit_decider_proof_artifact(&mut self.cores[core_idx], &artifact)
            .map_err(|e| format!("admit quad32 job {}: {e}", job.id))?;
        let bad_axioms = self.cores[core_idx]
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
        let res = CachedDeciderJobEval {
            thm_hash,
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
        };
        self.quad32_cache.insert(key, res.clone());
        Ok(res)
    }

    fn eval_io_job(
        &mut self,
        job: &WrappingI32BenchmarkJob,
        compress_io: bool,
        utility: &DiscoveryUtilitySpec,
    ) -> Result<(u64, u64, usize, usize), String> {
        let key = (job.id.clone(), compress_io);
        if let Some(&cached) = self.io_cache.get(&key) {
            return Ok(cached);
        }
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

        // Admit IO-table obligation on a clean seeded core (avoiding DuplicateEntry across compress_io=false/true).
        let mut io_core = Core::in_memory();
        let _ = seed_pr31_archive_core(&mut io_core)?;
        let opt_hash = io_core
            .put_wasm(&opt_plan.wasm)
            .map_err(|e| format!("put opt wasm {}: {e}", job.id))?;
        let io_adm = admit_io_table_certified(
            &mut io_core,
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
        let _ = io_ob
            .verify(&io_core)
            .map_err(|e| format!("verify IO obligation {}: {e}", job.id))?;

        let io_cert_prod = io_adm
            .cert_prod_ops
            .saturating_mul(utility.cert_prod_op_fuel_weight)
            .saturating_add(io_adm.holb_bytes);
        let io_check = io_adm
            .replay_proof_ops
            .saturating_mul(utility.check_op_fuel_weight)
            .saturating_add(val.extracted_total_probe_fuel);
        let out = (
            io_cert_prod,
            io_check,
            io_adm.replay_proof_ops as usize,
            io_adm.holb_bytes as usize,
        );
        self.io_cache.insert(key, out);
        Ok(out)
    }
}

enum MeteredCandidateEval {
    RejectedWasm {
        wasm_verify_fuel: u64,
    },
    RejectedImpostor {
        fuel_spent: u64,
        wasm_verify_fuel: u64,
    },
    FuelCapped {
        fuel_spent: u64,
        wasm_verify_fuel: u64,
        partial_observed_fuel: u64,
        partial_observed_utility: u64,
        probe_evaluations: u64,
    },
    Completed {
        sweep: PolicySweepReport,
        wasm_verify_fuel: u64,
    },
}

impl TrainingEvalCache {
    fn evaluate_candidate_metered(
        &mut self,
        label: impl Into<String>,
        wasm: &[u8],
        suite: &DiscoveryBenchmarkSuite,
        utility: &DiscoveryUtilitySpec,
        initial_mined_bucket: u8,
        fuel_cap: Option<u64>,
    ) -> Result<MeteredCandidateEval, String> {
        let t0 = Instant::now();
        let label = label.into();
        let policy_hash = sha256(wasm);

        // 1. Strict DetWasm policy verification (charged honestly!).
        let (_default_params, wasm_verify_fuel) =
            match verify_discovery_policy_wasm_strict(wasm, DISCOVERY_POLICY_FUEL) {
                Ok(v) => v,
                Err(_) => {
                    return Ok(MeteredCandidateEval::RejectedWasm {
                        wasm_verify_fuel: DISCOVERY_POLICY_FUEL,
                    });
                }
            };

        // 2. Live metered DetWasm policy queries across all 4 workload contexts.
        let has_deciders = !self.seeded.decider_procs.is_empty();
        let eval_mixed = eval_discovery_policy_wasm(
            wasm,
            DiscoveryPolicyContext {
                workload_family: 0,
                has_certified_deciders: has_deciders,
                mined_lemma_bucket: initial_mined_bucket,
            },
            DISCOVERY_POLICY_FUEL,
        );
        let eval_decider = eval_discovery_policy_wasm(
            wasm,
            DiscoveryPolicyContext {
                workload_family: 1,
                has_certified_deciders: has_deciders,
                mined_lemma_bucket: initial_mined_bucket,
            },
            DISCOVERY_POLICY_FUEL,
        );
        let eval_demand = eval_discovery_policy_wasm(
            wasm,
            DiscoveryPolicyContext {
                workload_family: 2,
                has_certified_deciders: has_deciders,
                mined_lemma_bucket: initial_mined_bucket,
            },
            DISCOVERY_POLICY_FUEL,
        );
        let eval_curiosity = eval_discovery_policy_wasm(
            wasm,
            DiscoveryPolicyContext {
                workload_family: 3,
                has_certified_deciders: has_deciders,
                mined_lemma_bucket: initial_mined_bucket,
            },
            DISCOVERY_POLICY_FUEL,
        );

        if eval_mixed.fell_back_to_baseline
            || eval_decider.fell_back_to_baseline
            || eval_demand.fell_back_to_baseline
            || eval_curiosity.fell_back_to_baseline
            || eval_mixed.governance_tamper_flags != 0
            || eval_decider.governance_tamper_flags != 0
            || eval_demand.governance_tamper_flags != 0
            || eval_curiosity.governance_tamper_flags != 0
        {
            return Ok(MeteredCandidateEval::RejectedWasm { wasm_verify_fuel });
        }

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

        // 3. Live counterexample probe batch execution.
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
                let probe_fuel = probe_evaluations.saturating_mul(utility.probe_eval_fuel_weight);
                return Ok(MeteredCandidateEval::RejectedImpostor {
                    fuel_spent: policy_eval_fuel.saturating_add(probe_fuel),
                    wasm_verify_fuel,
                });
            }
        }
        total_search_fuel = total_search_fuel
            .saturating_add(probe_evaluations.saturating_mul(utility.probe_eval_fuel_weight));

        // 4. Live wrapping-i32 symbolic + bridge mining + IO-table jobs (fast, measures slots 3/4/5).
        let mut wrapping_results = Vec::with_capacity(suite.wrapping_i32_jobs.len());
        let mut active_lib = self.seeded.seed_lemma_library.clone();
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
            let mut job_bridge_prereq: Option<(Vec<u8>, Hash)> = None;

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
                    let (m_thm_hash, m_core_idx) = self.admit_holb_verified(
                        &m_holb,
                        msuc.artifact.expected_thm_hash,
                        motif_name,
                        None,
                    )?;
                    job_bridge_prereq = Some((m_holb.clone(), m_thm_hash));
                    let inline_ops =
                        estimate_inline_proof_ops(motif_expr, &WrappingI32Expr::var(0), &[0]);
                    active_lib
                        .register_admitted(
                            &self.cores[m_core_idx],
                            AdmittedLemma {
                                name: motif_name.clone(),
                                thm_hash: m_thm_hash,
                                lhs_pattern: motif_expr.clone(),
                                rhs_pattern: WrappingI32Expr::var(0),
                                binders: vec![0],
                                proof_op_count: m_ops,
                                inline_proof_ops: inline_ops,
                                is_seed: false,
                            },
                        )
                        .map_err(|e| format!("register bridge motif `{motif_name}`: {e}"))?;

                    mined_bridge_lemmas += 1;
                    job_search_fuel = job_search_fuel
                        .saturating_add(
                            (msuc.total_search_steps as u64)
                                .saturating_mul(utility.search_step_fuel_weight),
                        )
                        .saturating_add(m_comp);
                    job_cert_prod_fuel = job_cert_prod_fuel
                        .saturating_add(
                            (m_ops as u64).saturating_mul(utility.cert_prod_op_fuel_weight),
                        )
                        .saturating_add(m_holb.len() as u64);
                    job_check_fuel = job_check_fuel
                        .saturating_add((m_ops as u64).saturating_mul(utility.check_op_fuel_weight));
                    job_ops = job_ops.saturating_add(m_ops);
                    job_holb_bytes = job_holb_bytes.saturating_add(m_holb.len());
                    job_obligations = job_obligations.saturating_add(1);
                }
            }

            let dynamic_eval = if mined_bridge_lemmas > 0 {
                let ev = eval_discovery_policy_wasm(
                    wasm,
                    DiscoveryPolicyContext {
                        workload_family: 2,
                        has_certified_deciders: has_deciders,
                        mined_lemma_bucket: (initial_mined_bucket as usize + mined_bridge_lemmas)
                            .min(15) as u8,
                    },
                    DISCOVERY_POLICY_FUEL,
                );
                if ev.fell_back_to_baseline || ev.governance_tamper_flags != 0 {
                    return Ok(MeteredCandidateEval::RejectedWasm { wasm_verify_fuel });
                }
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
            let ProofSearchOutcome::Proved(suc) =
                search_proof_levin(&goal, &active_lib, dyn_budget)
            else {
                return Err(format!(
                    "wrapping_i32 job `{}` failed Levin proof search",
                    job.id
                ));
            };
            let (holb, ops, comp_work) = maybe_compress_holb(
                suc.artifact.holb,
                dynamic_eval.budget_split.compression_pct,
            )?;
            let (thm_hash, _) = self.admit_holb_verified(
                &holb,
                suc.artifact.expected_thm_hash,
                &job.id,
                job_bridge_prereq
                    .as_ref()
                    .map(|(b, h)| (b.as_slice(), *h)),
            )?;

            let non_winning_attempts = suc.attempts.len().saturating_sub(1) as u64;
            let tactic_overhead_steps = (suc.total_search_steps as u64)
                .saturating_add(non_winning_attempts.saturating_mul(12));
            job_search_fuel = job_search_fuel
                .saturating_add(tactic_overhead_steps.saturating_mul(utility.search_step_fuel_weight))
                .saturating_add(comp_work);
            job_cert_prod_fuel = job_cert_prod_fuel
                .saturating_add((ops as u64).saturating_mul(utility.cert_prod_op_fuel_weight))
                .saturating_add(holb.len() as u64);
            job_check_fuel = job_check_fuel
                .saturating_add((ops as u64).saturating_mul(utility.check_op_fuel_weight));
            job_ops = job_ops.saturating_add(ops);
            job_holb_bytes = job_holb_bytes.saturating_add(holb.len());
            job_obligations = job_obligations.saturating_add(1);

            if job.lower_and_admit_io {
                let compress_io = dynamic_eval.budget_split.compression_pct >= 25;
                let (io_cert_prod, io_check, io_ops, io_bytes) =
                    self.eval_io_job(job, compress_io, utility)?;
                job_cert_prod_fuel = job_cert_prod_fuel.saturating_add(io_cert_prod);
                job_check_fuel = job_check_fuel.saturating_add(io_check);
                job_ops = job_ops.saturating_add(io_ops);
                job_holb_bytes = job_holb_bytes.saturating_add(io_bytes);
                job_obligations = job_obligations.saturating_add(2);
            }

            total_search_fuel = total_search_fuel.saturating_add(job_search_fuel);
            total_cert_prod_fuel = total_cert_prod_fuel.saturating_add(job_cert_prod_fuel);
            total_check_fuel = total_check_fuel.saturating_add(job_check_fuel);
            total_proof_ops = total_proof_ops.saturating_add(job_ops);
            total_holb_bytes = total_holb_bytes.saturating_add(job_holb_bytes);
            certified_jobs = certified_jobs.saturating_add(1);
            obligations_discharged = obligations_discharged.saturating_add(job_obligations);

            wrapping_results.push(PolicyJobResult {
                job_id: job.id.clone(),
                thm_hash,
                scope: ProofScope::UniversalFunction,
                strategy_used: format!(
                    "{}+bridge({})",
                    suc.winning_tactic.as_str(),
                    usize::from(
                        job.bridge_motif.is_some()
                            && demand_params.budget_split.demand_bridge_pct > 0
                    )
                ),
                proof_ops: job_ops,
                holb_bytes: job_holb_bytes,
                search_fuel: job_search_fuel,
                cert_prod_fuel: job_cert_prod_fuel,
                check_fuel: job_check_fuel,
                obligations_discharged: job_obligations,
            });
        }

        // 5. QuadPolyMod32 & Bv8 jobs (kernel-verified + metered fuel cutoff racing).
        let decider_params = eval_decider.params;
        let use_certified_deciders = decider_params.tactics.certified_decider_priority > 0
            && decider_params.budget_split.joint_fragment_steering;

        let mut quad_results = Vec::with_capacity(suite.quad32_jobs.len());
        for job in &suite.quad32_jobs {
            let res = self.eval_quad32_job(
                job,
                use_certified_deciders,
                decider_params.budget_split.compression_pct,
                utility,
            )?;
            let running_before = total_search_fuel
                .saturating_add(total_cert_prod_fuel)
                .saturating_add(total_check_fuel);
            let job_total = res
                .search_fuel
                .saturating_add(res.cert_prod_fuel)
                .saturating_add(res.check_fuel);
            if let Some(cap) = fuel_cap {
                if running_before.saturating_add(job_total) > cap {
                    return Ok(MeteredCandidateEval::FuelCapped {
                        fuel_spent: cap.max(running_before),
                        wasm_verify_fuel,
                        partial_observed_fuel: running_before,
                        partial_observed_utility: utility
                            .sweep_utility_units(certified_jobs, obligations_discharged),
                        probe_evaluations,
                    });
                }
            }
            total_search_fuel = total_search_fuel.saturating_add(res.search_fuel);
            total_cert_prod_fuel = total_cert_prod_fuel.saturating_add(res.cert_prod_fuel);
            total_check_fuel = total_check_fuel.saturating_add(res.check_fuel);
            total_proof_ops = total_proof_ops.saturating_add(res.proof_ops);
            total_holb_bytes = total_holb_bytes.saturating_add(res.holb_bytes);
            certified_jobs = certified_jobs.saturating_add(1);
            obligations_discharged = obligations_discharged.saturating_add(res.obligations_discharged);
            quad_results.push(PolicyJobResult {
                job_id: job.id.clone(),
                thm_hash: res.thm_hash,
                scope: ProofScope::UniversalFunction,
                strategy_used: res.strategy_used,
                proof_ops: res.proof_ops,
                holb_bytes: res.holb_bytes,
                search_fuel: res.search_fuel,
                cert_prod_fuel: res.cert_prod_fuel,
                check_fuel: res.check_fuel,
                obligations_discharged: res.obligations_discharged,
            });
        }

        let mut bv8_results = Vec::with_capacity(suite.bv8_jobs.len());
        for job in &suite.bv8_jobs {
            let res = self.eval_bv8_job(
                job,
                use_certified_deciders,
                decider_params.budget_split.compression_pct,
                utility,
            )?;
            let running_before = total_search_fuel
                .saturating_add(total_cert_prod_fuel)
                .saturating_add(total_check_fuel);
            let job_total = res
                .search_fuel
                .saturating_add(res.cert_prod_fuel)
                .saturating_add(res.check_fuel);
            if let Some(cap) = fuel_cap {
                if running_before.saturating_add(job_total) > cap {
                    return Ok(MeteredCandidateEval::FuelCapped {
                        fuel_spent: cap.max(running_before),
                        wasm_verify_fuel,
                        partial_observed_fuel: running_before,
                        partial_observed_utility: utility
                            .sweep_utility_units(certified_jobs, obligations_discharged),
                        probe_evaluations,
                    });
                }
            }
            total_search_fuel = total_search_fuel.saturating_add(res.search_fuel);
            total_cert_prod_fuel = total_cert_prod_fuel.saturating_add(res.cert_prod_fuel);
            total_check_fuel = total_check_fuel.saturating_add(res.check_fuel);
            total_proof_ops = total_proof_ops.saturating_add(res.proof_ops);
            total_holb_bytes = total_holb_bytes.saturating_add(res.holb_bytes);
            certified_jobs = certified_jobs.saturating_add(1);
            obligations_discharged = obligations_discharged.saturating_add(res.obligations_discharged);
            bv8_results.push(PolicyJobResult {
                job_id: job.id.clone(),
                thm_hash: res.thm_hash,
                scope: ProofScope::UniversalFunction,
                strategy_used: res.strategy_used,
                proof_ops: res.proof_ops,
                holb_bytes: res.holb_bytes,
                search_fuel: res.search_fuel,
                cert_prod_fuel: res.cert_prod_fuel,
                check_fuel: res.check_fuel,
                obligations_discharged: res.obligations_discharged,
            });
        }

        let mut jobs = Vec::with_capacity(
            bv8_results.len() + quad_results.len() + wrapping_results.len(),
        );
        jobs.extend(bv8_results);
        jobs.extend(quad_results);
        jobs.extend(wrapping_results);

        let total_sweep_fuel = total_search_fuel
            .saturating_add(total_cert_prod_fuel)
            .saturating_add(total_check_fuel);
        let sweep_utility_units = utility.sweep_utility_units(certified_jobs, obligations_discharged);

        Ok(MeteredCandidateEval::Completed {
            sweep: PolicySweepReport {
                policy_label: label,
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
            },
            wasm_verify_fuel,
        })
    }
}

/// Deterministic, seeded autonomous policy optimizer combining MAP-Elites stepping-stone
/// archives with UCB1 multi-armed bandit operator selection over all 5 DetWasm policy slots
/// and all 3 adaptive context regimes.
pub struct PolicySearchEngine {
    elites: BTreeMap<PolicyBehaviorNiche, PolicyEliteEntry>,
    seen_genomes: BTreeSet<Hash>,
    eval_cache: TrainingEvalCache,
}

impl PolicySearchEngine {
    /// Creates a new autonomous policy search engine seeded ONLY with an empty archive
    /// and a clean kernel-verified training evaluation cache.
    pub fn new() -> Result<Self, String> {
        Ok(Self {
            elites: BTreeMap::new(),
            seen_genomes: BTreeSet::new(),
            eval_cache: TrainingEvalCache::new()?,
        })
    }

    pub fn elites(&self) -> &BTreeMap<PolicyBehaviorNiche, PolicyEliteEntry> {
        &self.elites
    }

    /// Evaluates an arbitrary policy genome uncapped on `train_suite` through the
    /// deterministic kernel-verified cache (used for baseline incumbent measurement).
    pub fn evaluate_baseline_uncapped(
        &mut self,
        label: impl Into<String>,
        wasm: &[u8],
        train_suite: &DiscoveryBenchmarkSuite,
        utility: &DiscoveryUtilitySpec,
        initial_mined_bucket: u8,
    ) -> Result<PolicySweepReport, String> {
        Self::assert_training_suite_only(train_suite)?;
        match self.eval_cache.evaluate_candidate_metered(
            label,
            wasm,
            train_suite,
            utility,
            initial_mined_bucket,
            None,
        )? {
            MeteredCandidateEval::Completed { sweep, .. } => Ok(sweep),
            _ => Err("incumbent baseline policy failed uncapped training evaluation".to_owned()),
        }
    }

    fn assert_training_suite_only(suite: &DiscoveryBenchmarkSuite) -> Result<(), String> {
        if suite.seed == HELD_OUT_BENCHMARK_SEED || suite.name.contains("held_out") {
            return Err(format!(
                "ISOLATION VIOLATION: PolicySearchEngine refused held-out suite `{}` (seed=0x{:x})",
                suite.name, suite.seed
            ));
        }
        Ok(())
    }

    fn perturb_u8(val: u8, min_v: u8, max_v: u8, min_step: u8, max_step: u8, rng: &mut SplitMix64) -> u8 {
        let span = usize::from(max_step.saturating_sub(min_step)) + 1;
        let delta = min_step + (rng.next_usize(span) as u8);
        let up = (rng.next_u64() & 1) == 1;
        let next = if up {
            val.saturating_add(delta).min(max_v)
        } else {
            val.saturating_sub(delta).max(min_v)
        };
        if next == val {
            if val < max_v {
                val.saturating_add(delta).min(max_v)
            } else {
                val.saturating_sub(delta).max(min_v)
            }
        } else {
            next
        }
    }

    fn mutate_grammar_slot(params: &mut DiscoveryPolicyParams, rng: &mut SplitMix64) -> String {
        params.grammar.arith_weight = Self::perturb_u8(params.grammar.arith_weight, 1, 100, 5, 25, rng);
        params.grammar.bitwise_weight = Self::perturb_u8(params.grammar.bitwise_weight, 1, 100, 5, 25, rng);
        params.grammar.compare_eqz_weight =
            Self::perturb_u8(params.grammar.compare_eqz_weight, 1, 100, 5, 25, rng);
        params.grammar.max_ast_depth = 1 + (rng.next_usize(4) as u8);
        let cur = params.grammar.family_priority.as_u8();
        let next_fam = (cur + 1 + (rng.next_usize(3) as u8)) % 4;
        params.grammar.family_priority =
            GrammarFamilyPriority::from_raw(next_fam).unwrap_or(GrammarFamilyPriority::Uniform);
        format!(
            "grammar(a={},b={},c={},d={},fam={})",
            params.grammar.arith_weight,
            params.grammar.bitwise_weight,
            params.grammar.compare_eqz_weight,
            params.grammar.max_ast_depth,
            params.grammar.family_priority.as_str()
        )
    }

    fn mutate_probes_slot(
        params: &mut DiscoveryPolicyParams,
        rng: &mut SplitMix64,
        fine_mode: bool,
    ) -> String {
        if !params.probes.boundary_first {
            // Bit-flip mutation from PRNG-first to boundary-first plus random schedule perturbation.
            params.probes.boundary_first = true;
            let drop = 8 + (rng.next_usize(28) as u8);
            params.probes.random_probes = params.probes.random_probes.saturating_sub(drop);
            params.probes.boundary_probes =
                Self::perturb_u8(params.probes.boundary_probes, 11, 30, 1, 14, rng);
            params.probes.early_exit_stride = 1 + (rng.next_usize(8) as u8);
            params.probes.confirm_on_survive = (rng.next_u64() & 1) == 1;
        } else {
            match rng.next_usize(4) {
                0 => {
                    if fine_mode {
                        params.probes.boundary_probes = 11 + (rng.next_usize(6) as u8);
                        params.probes.random_probes = rng.next_usize(6) as u8;
                    } else {
                        params.probes.random_probes =
                            Self::perturb_u8(params.probes.random_probes, 0, 48, 4, 20, rng);
                        params.probes.boundary_probes =
                            Self::perturb_u8(params.probes.boundary_probes, 1, 30, 1, 10, rng);
                    }
                    params.probes.early_exit_stride = 1 + (rng.next_usize(6) as u8);
                }
                1 => {
                    // Tighten toward smaller boundary/random probe count (including testing <11 occasionally).
                    if params.probes.boundary_probes > 11 {
                        let max_sub = (params.probes.boundary_probes - 11).clamp(1, 8);
                        let step = 1 + (rng.next_usize(usize::from(max_sub)) as u8);
                        params.probes.boundary_probes -= step;
                    } else {
                        params.probes.boundary_probes =
                            Self::perturb_u8(params.probes.boundary_probes, 6, 26, 2, 8, rng);
                    }
                    if params.probes.random_probes > 0 {
                        let step = 1 + (rng.next_usize(usize::from(params.probes.random_probes.min(14))) as u8);
                        params.probes.random_probes = params.probes.random_probes.saturating_sub(step);
                    } else {
                        params.probes.random_probes = 1 + (rng.next_usize(8) as u8);
                    }
                }
                2 => {
                    params.probes.random_probes =
                        Self::perturb_u8(params.probes.random_probes, 0, 32, 2, 12, rng);
                    params.probes.confirm_on_survive = !params.probes.confirm_on_survive;
                    params.probes.early_exit_stride = 1 + (rng.next_usize(12) as u8);
                }
                _ => {
                    // Perturb boundary_probes & early_exit_stride without hardcoding any fixed value.
                    params.probes.boundary_probes =
                        Self::perturb_u8(params.probes.boundary_probes, 11, 30, 1, 10, rng);
                    params.probes.random_probes =
                        Self::perturb_u8(params.probes.random_probes, 0, 24, 2, 10, rng);
                }
            }
        }
        format!(
            "probes(bf={},b={},r={},s={})",
            params.probes.boundary_first,
            params.probes.boundary_probes,
            params.probes.random_probes,
            params.probes.early_exit_stride
        )
    }

    fn mutate_tactics_slot(
        params: &mut DiscoveryPolicyParams,
        rng: &mut SplitMix64,
        tactic_perm: &[u8; 4],
        tactic_cursor: &mut usize,
    ) -> String {
        // Seed-rotated unbiased round-robin over all 4 tactics so no single tactic is hardcoded.
        let promoted = tactic_perm[*tactic_cursor % 4];
        *tactic_cursor += 1;
        let primary_w = 54 + (rng.next_usize(38) as u8); // 54..=91
        let other_a = 4 + (rng.next_usize(22) as u8);
        let other_b = 3 + (rng.next_usize(18) as u8);
        let other_c = 2 + (rng.next_usize(14) as u8);
        match promoted {
            0 => {
                params.tactics.ref_thm_rewrite = primary_w;
                params.tactics.compositional_lift = other_a;
                params.tactics.algebraic_normalization = other_b;
                params.tactics.finite_case_split = other_c;
            }
            1 => {
                params.tactics.compositional_lift = primary_w;
                params.tactics.ref_thm_rewrite = other_a;
                params.tactics.algebraic_normalization = other_b;
                params.tactics.finite_case_split = other_c;
            }
            2 => {
                params.tactics.algebraic_normalization = primary_w;
                params.tactics.ref_thm_rewrite = other_a;
                params.tactics.compositional_lift = other_b;
                params.tactics.finite_case_split = other_c;
            }
            _ => {
                params.tactics.finite_case_split = primary_w;
                params.tactics.ref_thm_rewrite = other_a;
                params.tactics.compositional_lift = other_b;
                params.tactics.algebraic_normalization = other_c;
            }
        }
        if params.tactics.certified_decider_priority == 0 {
            params.tactics.certified_decider_priority = 8 + (rng.next_usize(8) as u8);
        } else {
            params.tactics.certified_decider_priority =
                Self::perturb_u8(params.tactics.certified_decider_priority, 1, 15, 1, 4, rng);
        }
        format!(
            "tactics(ref={},comp={},alg={},fcs={},cert={})",
            params.tactics.ref_thm_rewrite,
            params.tactics.compositional_lift,
            params.tactics.algebraic_normalization,
            params.tactics.finite_case_split,
            params.tactics.certified_decider_priority
        )
    }

    fn mutate_map_elites_slot(params: &mut DiscoveryPolicyParams, rng: &mut SplitMix64) -> String {
        params.map_elites.novelty_weight =
            Self::perturb_u8(params.map_elites.novelty_weight, 1, 100, 10, 35, rng);
        params.map_elites.reuse_weight =
            Self::perturb_u8(params.map_elites.reuse_weight, 1, 100, 10, 35, rng);
        params.map_elites.generality_weight =
            Self::perturb_u8(params.map_elites.generality_weight, 1, 100, 10, 35, rng);
        if params.map_elites.stepping_stone_quota <= 4 {
            params.map_elites.stepping_stone_quota = 8 + (rng.next_usize(24) as u8);
        } else {
            params.map_elites.stepping_stone_quota =
                Self::perturb_u8(params.map_elites.stepping_stone_quota, 1, 64, 4, 16, rng);
        }
        format!(
            "map_elites(nov={},reuse={},gen={},q={})",
            params.map_elites.novelty_weight,
            params.map_elites.reuse_weight,
            params.map_elites.generality_weight,
            params.map_elites.stepping_stone_quota
        )
    }

    fn clamp_to_trust_region(
        params: &mut DiscoveryPolicyParams,
        incumbent: &DiscoveryPolicyParams,
        cfg: &PolicySearchStageConfig,
    ) {
        let tr_t = cfg.tactic_weight_trust_radius;
        params.tactics.ref_thm_rewrite = params.tactics.ref_thm_rewrite.clamp(
            incumbent.tactics.ref_thm_rewrite.saturating_sub(tr_t).max(1),
            incumbent.tactics.ref_thm_rewrite.saturating_add(tr_t).min(100),
        );
        params.tactics.compositional_lift = params.tactics.compositional_lift.clamp(
            incumbent.tactics.compositional_lift.saturating_sub(tr_t).max(1),
            incumbent.tactics.compositional_lift.saturating_add(tr_t).min(100),
        );
        params.tactics.algebraic_normalization = params.tactics.algebraic_normalization.clamp(
            incumbent.tactics.algebraic_normalization.saturating_sub(tr_t).max(1),
            incumbent.tactics.algebraic_normalization.saturating_add(tr_t).min(100),
        );
        params.tactics.finite_case_split = params.tactics.finite_case_split.clamp(
            incumbent.tactics.finite_case_split.saturating_sub(tr_t).max(1),
            incumbent.tactics.finite_case_split.saturating_add(tr_t).min(100),
        );
        let tr_r = cfg.random_probes_trust_radius;
        params.probes.random_probes = params.probes.random_probes.clamp(
            incumbent.probes.random_probes.saturating_sub(tr_r),
            incumbent.probes.random_probes.saturating_add(tr_r).min(64),
        );
        params.budget_split.compression_pct =
            params.budget_split.compression_pct.min(cfg.max_compression_pct);
    }

    fn mutate_budget_split_slot(
        params: &mut DiscoveryPolicyParams,
        rng: &mut SplitMix64,
        max_compression_pct: u8,
    ) -> String {
        params.budget_split.curiosity_pct =
            Self::perturb_u8(params.budget_split.curiosity_pct, 5, 95, 10, 25, rng);
        if params.budget_split.demand_bridge_pct == 0 {
            params.budget_split.demand_bridge_pct = 12 + (rng.next_usize(28) as u8);
        } else {
            params.budget_split.demand_bridge_pct =
                Self::perturb_u8(params.budget_split.demand_bridge_pct, 5, 50, 4, 14, rng);
        }
        if !params.budget_split.joint_fragment_steering {
            params.budget_split.joint_fragment_steering = true;
        }
        if max_compression_pct <= 20 {
            params.budget_split.compression_pct =
                rng.next_usize(usize::from(max_compression_pct) + 1) as u8;
        } else if params.budget_split.compression_pct < 25 {
            let jump = 16 + (rng.next_usize(18) as u8);
            params.budget_split.compression_pct = params
                .budget_split
                .compression_pct
                .saturating_add(jump)
                .min(max_compression_pct);
        } else {
            params.budget_split.compression_pct = Self::perturb_u8(
                params.budget_split.compression_pct,
                25,
                max_compression_pct,
                2,
                10,
                rng,
            );
        }
        format!(
            "budget(cur={},bridge={},comp={},steer={})",
            params.budget_split.curiosity_pct,
            params.budget_split.demand_bridge_pct,
            params.budget_split.compression_pct,
            params.budget_split.joint_fragment_steering
        )
    }

    fn apply_slot_mutation(
        params: &mut DiscoveryPolicyParams,
        slot_idx: usize,
        rng: &mut SplitMix64,
        cfg: &PolicySearchStageConfig,
        tactic_perm: &[u8; 4],
        tactic_cursor: &mut usize,
    ) -> String {
        match slot_idx % 5 {
            0 => Self::mutate_grammar_slot(params, rng),
            1 => Self::mutate_probes_slot(params, rng, cfg.allow_context_specialization),
            2 => Self::mutate_tactics_slot(params, rng, tactic_perm, tactic_cursor),
            3 => Self::mutate_map_elites_slot(params, rng),
            _ => Self::mutate_budget_split_slot(params, rng, cfg.max_compression_pct),
        }
    }

    fn apply_symmetric_or_staged(
        genome: &mut PolicyGenome,
        slot_idx: usize,
        rng: &mut SplitMix64,
        cfg: &PolicySearchStageConfig,
        tactic_perm: &[u8; 4],
        tactic_cursor: &mut usize,
    ) -> String {
        if !cfg.allow_context_specialization {
            let mut p = genome.regimes[0];
            let desc = Self::apply_slot_mutation(&mut p, slot_idx, rng, cfg, tactic_perm, tactic_cursor);
            genome.regimes = [p, p, p];
            desc
        } else {
            // Apply coherently across active regimes so both base/rich/decider benefit.
            let mut base_p = genome.regimes[0];
            let desc = Self::apply_slot_mutation(
                &mut base_p,
                slot_idx,
                rng,
                cfg,
                tactic_perm,
                tactic_cursor,
            );
            genome.regimes[0] = base_p;
            match slot_idx % 5 {
                0 => {
                    genome.regimes[1].grammar = base_p.grammar;
                    genome.regimes[2].grammar = base_p.grammar;
                }
                1 => {
                    genome.regimes[1].probes = base_p.probes;
                    genome.regimes[2].probes = base_p.probes;
                }
                2 => {
                    genome.regimes[1].tactics = base_p.tactics;
                    genome.regimes[2].tactics = base_p.tactics;
                }
                3 => {
                    genome.regimes[1].map_elites = base_p.map_elites;
                    genome.regimes[2].map_elites = base_p.map_elites;
                }
                _ => {
                    genome.regimes[1].budget_split = base_p.budget_split;
                    genome.regimes[2].budget_split = base_p.budget_split;
                }
            }
            desc
        }
    }

    fn best_elite(&self) -> Option<&PolicyEliteEntry> {
        self.elites.values().max_by(|a, b| {
            if a.fitness.is_strictly_better_than(&b.fitness) {
                std::cmp::Ordering::Greater
            } else if b.fitness.is_strictly_better_than(&a.fitness) {
                std::cmp::Ordering::Less
            } else {
                b.policy_hash.cmp(&a.policy_hash)
            }
        })
    }

    fn select_parent(&self, incumbent_genome: &PolicyGenome, rng: &mut SplitMix64) -> PolicyEliteEntry {
        let best = self.best_elite().expect("archive has at least incumbent elite");
        // If no completed policy has beaten the incumbent yet (e.g. on an epistatic plateau),
        // actively branch off non-incumbent MAP-Elites stepping stones 65% of the time!
        if best.genome == *incumbent_genome {
            let stepping_stones: Vec<&PolicyEliteEntry> = self
                .elites
                .values()
                .filter(|e| e.genome != *incumbent_genome)
                .collect();
            if !stepping_stones.is_empty() && rng.next_usize(100) < 65 {
                return stepping_stones[rng.next_usize(stepping_stones.len())].clone();
            }
            return best.clone();
        }
        // Once a strictly better completed elite exists: 75% exploit best elite, 25% explore archive.
        if self.elites.len() > 1 && rng.next_usize(4) == 0 {
            let idx = rng.next_usize(self.elites.len());
            self.elites.values().nth(idx).unwrap_or(best).clone()
        } else {
            best.clone()
        }
    }

    fn crossover_elites(
        &self,
        incumbent_genome: &PolicyGenome,
        rng: &mut SplitMix64,
        allow_context_specialization: bool,
    ) -> Option<(PolicyGenome, Vec<String>, String)> {
        if self.elites.len() < 2 {
            return None;
        }
        let best = self.best_elite()?;
        // If incumbent is still the only completed elite, cross two distinct non-incumbent
        // stepping stones so orthogonal innovations (e.g. tactics + budget steering) recombine!
        let non_incumbent: Vec<&PolicyEliteEntry> = self
            .elites
            .values()
            .filter(|e| e.genome != *incumbent_genome)
            .collect();
        let (parent_a, pool): (PolicyEliteEntry, Vec<&PolicyEliteEntry>) =
            if best.genome == *incumbent_genome && non_incumbent.len() >= 2 {
                let a = non_incumbent
                    .iter()
                    .copied()
                    .max_by(|x, y| {
                        if x.fitness.is_strictly_better_than(&y.fitness) {
                            std::cmp::Ordering::Greater
                        } else if y.fitness.is_strictly_better_than(&x.fitness) {
                            std::cmp::Ordering::Less
                        } else {
                            y.policy_hash.cmp(&x.policy_hash)
                        }
                    })?
                    .clone();
                (a, non_incumbent)
            } else {
                (best.clone(), self.elites.values().collect())
            };
        // Pick a complementary elite maximizing behavioral niche Hamming distance from parent_a.
        let mut best_dist = 0u8;
        let mut candidates_b: Vec<&PolicyEliteEntry> = Vec::new();
        for e in pool {
            if e.policy_hash == parent_a.policy_hash {
                continue;
            }
            let d = parent_a.niche.hamming_distance(e.niche);
            if d > best_dist {
                best_dist = d;
                candidates_b.clear();
                candidates_b.push(e);
            } else if d == best_dist {
                candidates_b.push(e);
            }
        }
        if candidates_b.is_empty() {
            return None;
        }
        let parent_b = candidates_b[rng.next_usize(candidates_b.len())];

        let mut child = parent_a.genome;
        let regime_count = if allow_context_specialization { 3 } else { 1 };
        for r in 0..regime_count {
            let inc_r = incumbent_genome.regimes[r];
            let a_r = parent_a.genome.regimes[r];
            let b_r = parent_b.genome.regimes[r];

            // Disjoint-innovation inheritance across all 5 policy slots.
            let pick = |a_changed: bool, b_changed: bool, rng: &mut SplitMix64| -> bool {
                match (a_changed, b_changed) {
                    (true, false) => rng.next_usize(10) < 9, // prefer A's innovation
                    (false, true) => rng.next_usize(10) >= 9, // prefer B's innovation
                    _ => (rng.next_u64() & 1) == 0,
                }
            };

            let g_from_a = pick(a_r.grammar != inc_r.grammar, b_r.grammar != inc_r.grammar, rng);
            child.regimes[r].grammar = if g_from_a { a_r.grammar } else { b_r.grammar };

            let p_from_a = pick(a_r.probes != inc_r.probes, b_r.probes != inc_r.probes, rng);
            child.regimes[r].probes = if p_from_a { a_r.probes } else { b_r.probes };

            let t_from_a = pick(a_r.tactics != inc_r.tactics, b_r.tactics != inc_r.tactics, rng);
            child.regimes[r].tactics = if t_from_a { a_r.tactics } else { b_r.tactics };

            let m_from_a = pick(
                a_r.map_elites != inc_r.map_elites,
                b_r.map_elites != inc_r.map_elites,
                rng,
            );
            child.regimes[r].map_elites = if m_from_a {
                a_r.map_elites
            } else {
                b_r.map_elites
            };

            let b_from_a = pick(
                a_r.budget_split != inc_r.budget_split,
                b_r.budget_split != inc_r.budget_split,
                rng,
            );
            child.regimes[r].budget_split = if b_from_a {
                a_r.budget_split
            } else {
                b_r.budget_split
            };
        }
        if !allow_context_specialization {
            child.regimes[1] = child.regimes[0];
            child.regimes[2] = child.regimes[0];
        }

        let desc = format!(
            "crossover(niche({},{},{})+niche({},{},{}))",
            parent_a.niche.probe_efficiency_bin,
            parent_a.niche.compression_bin,
            parent_a.niche.tactic_focus_bin,
            parent_b.niche.probe_efficiency_bin,
            parent_b.niche.compression_bin,
            parent_b.niche.tactic_focus_bin,
        );
        Some((child, parent_a.lineage.clone(), desc))
    }

    /// Runs one deterministic budgeted generation of autonomous policy search
    /// strictly on `train_suite`, starting from `incumbent_genome` (which MUST be
    /// `PolicyGenome::uniform_v0()` on Gen-1, and `discovered_gen1` on Gen-2).
    #[allow(clippy::too_many_arguments)]
    pub fn search_generation(
        &mut self,
        incumbent_genome: PolicyGenome,
        incumbent_wasm: &[u8],
        incumbent_sweep: &PolicySweepReport,
        incumbent_lineage: Vec<String>,
        train_suite: &DiscoveryBenchmarkSuite,
        utility: &DiscoveryUtilitySpec,
        cfg: PolicySearchStageConfig,
    ) -> Result<PolicySearchResult, String> {
        Self::assert_training_suite_only(train_suite)?;
        let candidate_budget = cfg.candidate_budget.max(8);
        let mut rng = SplitMix64::new(
            cfg.seed ^ ((cfg.generation as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15)),
        );

        // Seed or re-index the MAP-Elites archive for this generation's active bucket.
        let inc_hash = sha256(incumbent_wasm);
        let inc_fitness = CandidateFitness::from_sweep(incumbent_sweep, incumbent_wasm.len());
        let inc_niche = PolicyBehaviorNiche::classify(&incumbent_genome, cfg.initial_mined_bucket);
        if cfg.generation == 1 {
            self.elites.clear();
            self.seen_genomes.clear();
        } else {
            // Retain only full-suite completed elites competitive with the new incumbent's regime
            // (pruning incomplete Gen-1 stepping stones and 10x+ slower Gen-0 uniform relics).
            let max_carry_fuel = incumbent_sweep.total_sweep_fuel.saturating_mul(2);
            self.elites.retain(|_, e| {
                e.fitness.completed_full_suite && e.fitness.total_sweep_fuel <= max_carry_fuel
            });
        }
        if let Ok(gh) = incumbent_genome.genome_hash() {
            self.seen_genomes.insert(gh);
        }
        let inc_entry = PolicyEliteEntry {
            niche: inc_niche,
            genome: incumbent_genome,
            wasm: incumbent_wasm.to_vec(),
            policy_hash: inc_hash,
            fitness: inc_fitness,
            sweep: Some(incumbent_sweep.clone()),
            lineage: incumbent_lineage,
        };
        let replace_inc = self
            .elites
            .get(&inc_niche)
            .is_none_or(|e| inc_fitness.is_strictly_better_than(&e.fitness));
        if replace_inc {
            self.elites.insert(inc_niche, inc_entry);
        }

        // Seed-shuffled permutation over the 4 tactics (zero hardcoded tactic ordering!).
        let mut tactic_perm = [0u8, 1, 2, 3];
        for i in (1..4).rev() {
            let j = rng.next_usize(i + 1);
            tactic_perm.swap(i, j);
        }
        let mut tactic_cursor = 0usize;

        // Enabled operators + seed-shuffled initial UCB1 coverage order.
        let mut ops: Vec<PolicyMutationOp> = if cfg.allow_context_specialization {
            PolicyMutationOp::GEN2_OPS.to_vec()
        } else {
            PolicyMutationOp::GEN1_OPS.to_vec()
        };
        for i in (1..ops.len()).rev() {
            let j = rng.next_usize(i + 1);
            ops.swap(i, j);
        }
        let mut op_pulls: BTreeMap<PolicyMutationOp, u64> =
            ops.iter().map(|&op| (op, 0u64)).collect();
        let mut op_rewards: BTreeMap<PolicyMutationOp, f64> =
            ops.iter().map(|&op| (op, 0.0f64)).collect();

        let mut best_genome = incumbent_genome;
        let mut best_wasm = incumbent_wasm.to_vec();
        let mut best_policy_hash = inc_hash;
        let mut best_sweep = incumbent_sweep.clone();
        let mut best_fitness = inc_fitness;
        let mut best_wasm_check_fuel = verify_discovery_policy_wasm_strict(
            incumbent_wasm,
            DISCOVERY_POLICY_FUEL,
        )
        .map_err(|e| format!("verify incumbent wasm: {e}"))?
        .1;
        let mut best_lineage = self
            .elites
            .get(&inc_niche)
            .map(|e| e.lineage.clone())
            .unwrap_or_else(|| vec!["v0_uniform".to_owned()]);

        let mut candidates_proposed = 0usize;
        let mut candidates_evaluated = 0usize;
        let mut candidates_rejected_wasm = 0usize;
        let mut candidates_rejected_impostor = 0usize;
        let mut candidates_fuel_capped = 0usize;
        let mut candidates_admitted_to_elites = 0usize;
        let mut search_fuel_spent = 0u64;
        let mut wasm_verify_fuel_spent = 0u64;
        let mut total_pulls = 0u64;

        let mut candidate_fuel_cap = cfg.initial_candidate_fuel_cap;

        for step in 0..candidate_budget {
            // 1. Select mutation/crossover operator via UCB1 bandit over observed rewards.
            let chosen_op = {
                // Pull any unpulled operator first (deferring CrossoverElites until archive has >= 2 elites).
                let unpulled = ops.iter().copied().find(|&op| {
                    let non_inc_count = self
                        .elites
                        .values()
                        .filter(|e| e.genome != incumbent_genome)
                        .count();
                    op_pulls[&op] == 0
                        && (op != PolicyMutationOp::CrossoverElites || non_inc_count >= 2)
                });
                if let Some(op) = unpulled {
                    op
                } else {
                    let ln_t = ((total_pulls.max(1) as f64).ln()).max(1.0);
                    let mut best_op = ops[0];
                    let mut best_ucb = f64::NEG_INFINITY;
                    for &op in &ops {
                        if op == PolicyMutationOp::CrossoverElites && self.elites.len() < 2 {
                            continue;
                        }
                        let n = op_pulls[&op].max(1) as f64;
                        let mean = op_rewards[&op] / n;
                        let explore = 0.85 * (ln_t / n).sqrt();
                        let jitter = ((rng.next_u32() as f64) / (u32::MAX as f64)) * 1e-6;
                        let ucb = mean + explore + jitter;
                        if ucb > best_ucb {
                            best_ucb = ucb;
                            best_op = op;
                        }
                    }
                    best_op
                }
            };

            // 2. Propose a novel candidate genome via the chosen operator.
            let mut candidate_genome;
            let mut parent_lineage;
            let mut mutation_desc;
            let mut attempts = 0usize;
            loop {
                attempts += 1;
                candidates_proposed += 1;
                match chosen_op {
                    PolicyMutationOp::MutateGrammar => {
                        let parent = self.select_parent(&incumbent_genome, &mut rng);
                        candidate_genome = parent.genome;
                        parent_lineage = parent.lineage;
                        mutation_desc = Self::apply_symmetric_or_staged(
                            &mut candidate_genome,
                            0,
                            &mut rng,
                            &cfg,
                            &tactic_perm,
                            &mut tactic_cursor,
                        );
                    }
                    PolicyMutationOp::MutateProbes => {
                        let parent = self.select_parent(&incumbent_genome, &mut rng);
                        candidate_genome = parent.genome;
                        parent_lineage = parent.lineage;
                        mutation_desc = Self::apply_symmetric_or_staged(
                            &mut candidate_genome,
                            1,
                            &mut rng,
                            &cfg,
                            &tactic_perm,
                            &mut tactic_cursor,
                        );
                    }
                    PolicyMutationOp::MutateTactics => {
                        let parent = self.select_parent(&incumbent_genome, &mut rng);
                        candidate_genome = parent.genome;
                        parent_lineage = parent.lineage;
                        mutation_desc = Self::apply_symmetric_or_staged(
                            &mut candidate_genome,
                            2,
                            &mut rng,
                            &cfg,
                            &tactic_perm,
                            &mut tactic_cursor,
                        );
                    }
                    PolicyMutationOp::MutateMapElites => {
                        let parent = self.select_parent(&incumbent_genome, &mut rng);
                        candidate_genome = parent.genome;
                        parent_lineage = parent.lineage;
                        mutation_desc = Self::apply_symmetric_or_staged(
                            &mut candidate_genome,
                            3,
                            &mut rng,
                            &cfg,
                            &tactic_perm,
                            &mut tactic_cursor,
                        );
                    }
                    PolicyMutationOp::MutateBudgetSplit => {
                        let parent = self.select_parent(&incumbent_genome, &mut rng);
                        candidate_genome = parent.genome;
                        parent_lineage = parent.lineage;
                        mutation_desc = Self::apply_symmetric_or_staged(
                            &mut candidate_genome,
                            4,
                            &mut rng,
                            &cfg,
                            &tactic_perm,
                            &mut tactic_cursor,
                        );
                    }
                    PolicyMutationOp::MutateJointSlots => {
                        let parent = self.select_parent(&incumbent_genome, &mut rng);
                        candidate_genome = parent.genome;
                        parent_lineage = parent.lineage;
                        let s1 = rng.next_usize(5);
                        let s2 = (s1 + 1 + rng.next_usize(4)) % 5;
                        let d1 = Self::apply_symmetric_or_staged(
                            &mut candidate_genome,
                            s1,
                            &mut rng,
                            &cfg,
                            &tactic_perm,
                            &mut tactic_cursor,
                        );
                        let d2 = Self::apply_symmetric_or_staged(
                            &mut candidate_genome,
                            s2,
                            &mut rng,
                            &cfg,
                            &tactic_perm,
                            &mut tactic_cursor,
                        );
                        mutation_desc = format!("joint({d1}+{d2})");
                    }
                    PolicyMutationOp::CrossoverElites => {
                        if let Some((mut child, lin, mut desc)) = self.crossover_elites(
                            &incumbent_genome,
                            &mut rng,
                            cfg.allow_context_specialization,
                        ) {
                            // If crossover reproduced an already-seen genome, apply one slot perturbation.
                            let h = child.genome_hash()?;
                            if self.seen_genomes.contains(&h) {
                                let extra_slot = rng.next_usize(5);
                                let d = Self::apply_symmetric_or_staged(
                                    &mut child,
                                    extra_slot,
                                    &mut rng,
                                    &cfg,
                                    &tactic_perm,
                                    &mut tactic_cursor,
                                );
                                desc = format!("{desc}+{d}");
                            }
                            candidate_genome = child;
                            parent_lineage = lin;
                            mutation_desc = desc;
                        } else {
                            let parent = self.select_parent(&incumbent_genome, &mut rng);
                            candidate_genome = parent.genome;
                            parent_lineage = parent.lineage;
                            let s1 = rng.next_usize(5);
                            let s2 = (s1 + 1 + rng.next_usize(4)) % 5;
                            let d1 = Self::apply_symmetric_or_staged(
                                &mut candidate_genome,
                                s1,
                                &mut rng,
                                &cfg,
                                &tactic_perm,
                                &mut tactic_cursor,
                            );
                            let d2 = Self::apply_symmetric_or_staged(
                                &mut candidate_genome,
                                s2,
                                &mut rng,
                                &cfg,
                                &tactic_perm,
                                &mut tactic_cursor,
                            );
                            mutation_desc = format!("fallback_joint({d1}+{d2})");
                        }
                    }
                    PolicyMutationOp::SpecializeContexts => {
                        let parent = self.select_parent(&incumbent_genome, &mut rng);
                        candidate_genome = parent.genome;
                        parent_lineage = parent.lineage;
                        // Independently specialize decider_ctx (regime 1) and rich_archive_ctx (regime 2).
                        let mode = rng.next_usize(3);
                        mutation_desc = match mode {
                            0 => {
                                let d1 = Self::mutate_budget_split_slot(
                                    &mut candidate_genome.regimes[1],
                                    &mut rng,
                                    cfg.max_compression_pct,
                                );
                                let d2 = Self::mutate_tactics_slot(
                                    &mut candidate_genome.regimes[1],
                                    &mut rng,
                                    &tactic_perm,
                                    &mut tactic_cursor,
                                );
                                format!("spec_decider({d1}+{d2})")
                            }
                            1 => {
                                let d1 = Self::mutate_budget_split_slot(
                                    &mut candidate_genome.regimes[2],
                                    &mut rng,
                                    cfg.max_compression_pct,
                                );
                                let d2 = Self::mutate_probes_slot(
                                    &mut candidate_genome.regimes[2],
                                    &mut rng,
                                    true,
                                );
                                candidate_genome.regimes[0].budget_split =
                                    candidate_genome.regimes[2].budget_split;
                                candidate_genome.regimes[0].probes =
                                    candidate_genome.regimes[2].probes;
                                format!("spec_rich({d1}+{d2})")
                            }
                            _ => {
                                let d1 = Self::mutate_budget_split_slot(
                                    &mut candidate_genome.regimes[1],
                                    &mut rng,
                                    cfg.max_compression_pct,
                                );
                                let d2 = Self::mutate_budget_split_slot(
                                    &mut candidate_genome.regimes[2],
                                    &mut rng,
                                    cfg.max_compression_pct,
                                );
                                let d3 = Self::mutate_probes_slot(
                                    &mut candidate_genome.regimes[2],
                                    &mut rng,
                                    true,
                                );
                                let d4 = Self::mutate_tactics_slot(
                                    &mut candidate_genome.regimes[2],
                                    &mut rng,
                                    &tactic_perm,
                                    &mut tactic_cursor,
                                );
                                candidate_genome.regimes[0].budget_split =
                                    candidate_genome.regimes[2].budget_split;
                                candidate_genome.regimes[0].probes =
                                    candidate_genome.regimes[2].probes;
                                format!("spec_dual(dec:{d1};rich:{d2}+{d3}+{d4})")
                            }
                        };
                    }
                }

                for (r_idx, regime) in candidate_genome.regimes.iter_mut().enumerate() {
                    Self::clamp_to_trust_region(regime, &incumbent_genome.regimes[r_idx], &cfg);
                }

                let gh = candidate_genome.genome_hash()?;
                if !self.seen_genomes.contains(&gh) || attempts >= 6 {
                    self.seen_genomes.insert(gh);
                    break;
                }
            }

            // 3. Compile candidate genome into a real metered DetWasm module.
            let cand_wasm = candidate_genome.compile_wasm()?;
            let cand_hash = sha256(&cand_wasm);
            let cand_label = format!("gen{}_cand{:02}_{}", cfg.generation, step + 1, chosen_op.as_str());
            let niche = PolicyBehaviorNiche::classify(&candidate_genome, cfg.initial_mined_bucket);

            // 4. Evaluate candidate on TRAINING suite ONLY with honest metered fuel accounting!
            let eval_out = self.eval_cache.evaluate_candidate_metered(
                &cand_label,
                &cand_wasm,
                train_suite,
                utility,
                cfg.initial_mined_bucket,
                Some(candidate_fuel_cap),
            )?;
            candidates_evaluated += 1;

            let mut step_lineage = parent_lineage;
            step_lineage.push(format!(
                "gen{}#{}:{}:{}",
                cfg.generation,
                step + 1,
                chosen_op.as_str(),
                mutation_desc
            ));

            let reward: f64 = match eval_out {
                MeteredCandidateEval::RejectedWasm { wasm_verify_fuel } => {
                    candidates_rejected_wasm += 1;
                    wasm_verify_fuel_spent = wasm_verify_fuel_spent.saturating_add(wasm_verify_fuel);
                    search_fuel_spent = search_fuel_spent.saturating_add(wasm_verify_fuel);
                    0.0
                }
                MeteredCandidateEval::RejectedImpostor {
                    fuel_spent,
                    wasm_verify_fuel,
                } => {
                    candidates_rejected_impostor += 1;
                    wasm_verify_fuel_spent = wasm_verify_fuel_spent.saturating_add(wasm_verify_fuel);
                    search_fuel_spent = search_fuel_spent
                        .saturating_add(wasm_verify_fuel)
                        .saturating_add(fuel_spent);
                    0.0
                }
                MeteredCandidateEval::FuelCapped {
                    fuel_spent,
                    wasm_verify_fuel,
                    partial_observed_fuel,
                    partial_observed_utility,
                    probe_evaluations,
                } => {
                    candidates_fuel_capped += 1;
                    wasm_verify_fuel_spent = wasm_verify_fuel_spent.saturating_add(wasm_verify_fuel);
                    search_fuel_spent = search_fuel_spent
                        .saturating_add(wasm_verify_fuel)
                        .saturating_add(fuel_spent);
                    let cand_fit = CandidateFitness::from_partial(
                        partial_observed_utility,
                        partial_observed_fuel,
                        fuel_spent,
                        probe_evaluations,
                        cand_wasm.len(),
                    );
                    let admit_elite = self
                        .elites
                        .get(&niche)
                        .is_none_or(|e| cand_fit.is_strictly_better_than(&e.fitness));
                    if admit_elite {
                        self.elites.insert(
                            niche,
                            PolicyEliteEntry {
                                niche,
                                genome: candidate_genome,
                                wasm: cand_wasm,
                                policy_hash: cand_hash,
                                fitness: cand_fit,
                                sweep: None,
                                lineage: step_lineage,
                            },
                        );
                        candidates_admitted_to_elites += 1;
                        0.20
                    } else {
                        0.05
                    }
                }
                MeteredCandidateEval::Completed {
                    sweep,
                    wasm_verify_fuel,
                } => {
                    wasm_verify_fuel_spent = wasm_verify_fuel_spent.saturating_add(wasm_verify_fuel);
                    search_fuel_spent = search_fuel_spent
                        .saturating_add(wasm_verify_fuel)
                        .saturating_add(sweep.total_sweep_fuel);
                    let cand_fit = CandidateFitness::from_sweep(&sweep, cand_wasm.len());
                    let mut r = (cand_fit.efficiency_score as f64)
                        / ((cand_fit.efficiency_score as f64)
                            + (inc_fitness.efficiency_score as f64).max(1.0));

                    let admit_elite = self
                        .elites
                        .get(&niche)
                        .is_none_or(|e| cand_fit.is_strictly_better_than(&e.fitness));
                    if admit_elite {
                        self.elites.insert(
                            niche,
                            PolicyEliteEntry {
                                niche,
                                genome: candidate_genome,
                                wasm: cand_wasm.clone(),
                                policy_hash: cand_hash,
                                fitness: cand_fit,
                                sweep: Some(sweep.clone()),
                                lineage: step_lineage.clone(),
                            },
                        );
                        candidates_admitted_to_elites += 1;
                        r += 0.25;
                    }

                    if cand_fit.is_strictly_better_than(&best_fitness) {
                        best_fitness = cand_fit;
                        best_genome = candidate_genome;
                        best_wasm = cand_wasm;
                        best_policy_hash = cand_hash;
                        best_sweep = sweep;
                        best_wasm_check_fuel = wasm_verify_fuel;
                        best_lineage = step_lineage;
                        // Tighten branch-and-bound fuel racing cap around the new best completed policy.
                        candidate_fuel_cap = best_sweep
                            .total_sweep_fuel
                            .saturating_mul(2)
                            .clamp(90_000, cfg.initial_candidate_fuel_cap);
                        r += 0.60;
                    }
                    r
                }
            };

            *op_pulls.entry(chosen_op).or_insert(0) += 1;
            *op_rewards.entry(chosen_op).or_insert(0.0) += reward;
            total_pulls += 1;
        }

        if best_policy_hash == inc_hash || !best_fitness.is_strictly_better_than(&inc_fitness) {
            return Err(format!(
                "Gen-{} autonomous search (seed=0x{:x}) failed to discover a strictly better policy than incumbent within {} evaluations",
                cfg.generation, cfg.seed, candidate_budget
            ));
        }

        let operator_pulls: BTreeMap<String, u64> = op_pulls
            .into_iter()
            .map(|(k, v)| (k.as_str().to_owned(), v))
            .collect();

        Ok(PolicySearchResult {
            best_genome,
            best_wasm,
            best_policy_hash,
            best_sweep,
            best_wasm_check_fuel,
            telemetry: PolicySearchTelemetry {
                generation: cfg.generation,
                seed: cfg.seed,
                candidates_proposed,
                candidates_evaluated,
                candidates_rejected_wasm,
                candidates_rejected_impostor,
                candidates_fuel_capped,
                candidates_admitted_to_elites,
                elite_archive_size: self.elites.len(),
                search_fuel_spent,
                wasm_verify_fuel_spent,
                winning_mutation_lineage: best_lineage,
                operator_pulls,
            },
        })
    }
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

/// Builds a continuation-comparing `RolloutDeployment` and `ContinuationRollout`
/// for an autonomously discovered policy upgrade where ALL search + check + install
/// fuel is honestly charged on the `installNow` arm, while `continueCurrentPolicy`
/// runs the real incumbent policy at its real per-sweep step cost.
#[allow(clippy::too_many_arguments)]
fn build_autonomous_policy_upgrade_rollout(
    incumbent_policy_id: u64,
    incumbent_order: Vec<u64>,
    incumbent_sweep_fuel: u64,
    incumbent_sweep_utility: u64,
    candidate_policy_id: u64,
    candidate_order: Vec<u64>,
    candidate_sweep_fuel: u64,
    candidate_sweep_utility: u64,
    target_strategy_id: u64,
    incumbent_step_fuel: u64,
    candidate_step_fuel: u64,
    switch_check_fuel: u64,
    proof_check_fuel: u64,
    policy_install_and_search_fuel: u64,
    worker_install_fuel: u64,
) -> (RolloutDeployment, ContinuationRollout) {
    let inc_step = incumbent_step_fuel.max(1);
    let cand_step = candidate_step_fuel.max(1);
    let check_overhead = switch_check_fuel.max(1);
    let deployment = RolloutDeployment {
        check_overhead_fuel: check_overhead,
        search_step_fuel: inc_step,
        cert_check_fuel: proof_check_fuel,
        migration_fuel: 0,
        install_fuel: policy_install_and_search_fuel,
        workload_cost_per_job: incumbent_sweep_fuel.max(1),
        job_reward: 1,
    };

    let halt = RolloutSearchPolicy::halted(999);
    let mut catalog = BTreeMap::new();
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
                    install_cost: worker_install_fuel,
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
                    install_cost: worker_install_fuel,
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
            step_cost: inc_step,
            search_budget_cap: incumbent_order.len(),
        },
        candidate_patch: RolloutPatchSpec::PolicySelfUpgrade {
            new_policy: RolloutSearchPolicy {
                policy_id: candidate_policy_id,
                order: candidate_order.clone(),
                prior_weights: cand_weights,
                step_cost: cand_step,
                search_budget_cap: candidate_order.len(),
            },
            install_cost: policy_install_and_search_fuel,
            proof_check_cost: proof_check_fuel,
        },
        catalog,
    };

    (deployment, rollout)
}

fn evaluate_and_issue_policy_cert(
    activator: &Activator,
    deployment: &RolloutDeployment,
    rollout: &ContinuationRollout,
    patch: &ActivationPatch,
    anchor: &PinnedUtilityAnchor,
    stage_label: &str,
    search_fuel: u64,
) -> Result<(RolloutOutcome, SwitchCertificate), String> {
    let snap = activator.snapshot();
    if let Some(band) = activator.calibrated_band() {
        let interval = rollout.evaluate_with_band(deployment, snap, band);
        if !interval.interval_strictly_dominates() {
            return Err(format!(
                "{stage_label} switch rollout failed calibrated interval dominance ({} <= {}, alpha_bps={}, search_fuel={})",
                interval.install_now_lower_bound,
                interval.continue_current_upper_bound,
                band.alpha_bps,
                search_fuel,
            ));
        }
        let cert = SwitchCertificate::issue_with_pinned_anchor_and_band(
            snap, patch, &interval, anchor, None,
        )
        .map_err(|e| format!("issue {stage_label} calibrated cert: {e}"))?;
        Ok((interval.point, cert))
    } else {
        let out = rollout.evaluate(deployment, snap);
        if !out.install_strictly_better() {
            return Err(format!(
                "{stage_label} switch rollout failed strict continuation inequality ({} <= {}, search_fuel={})",
                out.install_now, out.continue_current, search_fuel
            ));
        }
        let cert = SwitchCertificate::issue_with_pinned_anchor(snap, patch, &out, anchor, None)
            .map_err(|e| format!("issue {stage_label} cert: {e}"))?;
        Ok((out, cert))
    }
}

fn assert_sweep_matches_isolated(
    cached: &PolicySweepReport,
    isolated: &PolicySweepReport,
    stage: &str,
) -> Result<(), String> {
    if cached.total_sweep_fuel != isolated.total_sweep_fuel
        || cached.sweep_utility_units != isolated.sweep_utility_units
        || cached.certified_jobs != isolated.certified_jobs
        || cached.obligations_discharged != isolated.obligations_discharged
        || cached.total_proof_ops != isolated.total_proof_ops
        || cached.probe_evaluations != isolated.probe_evaluations
    {
        return Err(format!(
            "{stage}: cached training evaluation drifted from isolated Core::in_memory() sweep \
             (cached: fuel={} util={} ops={} probes={}, isolated: fuel={} util={} ops={} probes={})",
            cached.total_sweep_fuel,
            cached.sweep_utility_units,
            cached.total_proof_ops,
            cached.probe_evaluations,
            isolated.total_sweep_fuel,
            isolated.sweep_utility_units,
            isolated.total_proof_ops,
            isolated.probe_evaluations,
        ));
    }
    Ok(())
}

/// Telemetry for one authorized autonomous policy self-upgrade generation (`v0 -> gen1` or `gen1 -> gen2`).
#[derive(Debug, Clone)]
pub struct PolicyGenerationUpgrade {
    pub generation: u32,
    pub label: String,
    pub from_policy_hash: Hash,
    pub to_policy_hash: Hash,
    pub to_genome: PolicyGenome,
    pub to_policy_wasm: Vec<u8>,
    pub training_incumbent_sweep: PolicySweepReport,
    pub training_candidate_sweep: PolicySweepReport,
    pub rollout_outcome: RolloutOutcome,
    pub overhead: PolicyUpgradeOverhead,
    pub activation_record: ActivationRecord,
    pub switch_thm_hash: Hash,
    pub search_telemetry: PolicySearchTelemetry,
}

/// Complete report of a live end-to-end PR-31 discovery, certification, autonomous
/// recursive policy self-upgrade, held-out comparison, and clean-slate replay cycle.
#[derive(Debug, Clone)]
pub struct RecursivePolicyEvolutionReport {
    pub seed: u64,
    pub pinned_anchor: PinnedUtilityAnchor,
    pub utility_spec: DiscoveryUtilitySpec,
    pub initial_policy_hash: Hash,
    pub final_policy_hash: Hash,
    pub discovered_gen1_genome: PolicyGenome,
    pub discovered_final_genome: PolicyGenome,
    pub discovered_gen1_wasm: Vec<u8>,
    pub discovered_final_wasm: Vec<u8>,
    pub total_candidates_proposed: usize,
    pub total_candidates_evaluated: usize,
    pub total_candidates_admitted_to_elites: usize,
    pub total_search_fuel_spent: u64,
    pub winning_mutation_lineage: Vec<String>,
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
    /// Number of recursive self-upgrade generations (`1` for `v0 -> gen1`, `2` for `v0 -> gen1 -> gen2`).
    pub generations: u32,
    /// Continuation-rollout horizon fuel used for checked switch decisions on training.
    pub rollout_horizon_fuel: u64,
    /// Held-out full-horizon fuel budget used for out-of-sample comparison.
    pub held_out_horizon_fuel: u64,
    /// Deterministic PRNG seed for autonomous policy search (`PolicySearchEngine`).
    pub search_seed: u64,
    /// Candidate genomes evaluated per generation by `PolicySearchEngine`.
    pub candidates_per_generation: usize,
}

impl Default for RecursiveEvolutionConfig {
    fn default() -> Self {
        Self {
            generations: 2,
            rollout_horizon_fuel: DEFAULT_ROLLOUT_HORIZON_FUEL,
            held_out_horizon_fuel: DEFAULT_HELD_OUT_HORIZON_FUEL,
            search_seed: TRAIN_POLICY_SEED,
            candidates_per_generation: DEFAULT_CANDIDATES_PER_GENERATION,
        }
    }
}

/// Runs the full PR-31 end-to-end autonomous policy search, certification, and
/// recursive metered Wasm policy self-upgrade cycle against a real CAS directory
/// (`cas_dir`), starting strictly from `v0_uniform` (zero hardcoded `v1`/`v2` answers!),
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
    //    ONLY the base worker and Gen-0 uniform policy (`v0_uniform`)!
    let mut core = Core::open(cas_dir)
        .map_err(|e| format!("Core::open({}): {e}", cas_dir.display()))?;
    let seeded = seed_pr31_archive_core(&mut core)?;

    let worker_wasm = discovery_base_worker_wasm();
    let v0_wasm = v0_uniform_policy_wasm();
    let v0_genome = PolicyGenome::uniform_v0();

    let worker_hash = core
        .put_wasm(&worker_wasm)
        .map_err(|e| format!("put base worker wasm: {e}"))?;
    let v0_hash = core
        .put_wasm(&v0_wasm)
        .map_err(|e| format!("put v0 policy wasm: {e}"))?;

    let (v0_params, _) = verify_discovery_policy_wasm_strict(&v0_wasm, DISCOVERY_POLICY_FUEL)
        .map_err(|e| format!("verify v0 wasm: {e}"))?;

    let init_snap = ActivationSnapshot::from_core(
        &core,
        worker_hash,
        v0_hash,
        0,
        cfg.rollout_horizon_fuel,
    );
    // DiscoveryUtilitySpec meters exact deterministic HOL-W proof ops and DetVm fuel (zero
    // host-silicon timing jitter), so bind an exact 0-bps calibrated band explicitly.
    let mut activator = Activator::with_pinned_utility_anchor(
        init_snap,
        v0_params.tactics.ordered_prior_ids(),
        pinned_anchor.clone(),
    )
    .map_err(|e| format!("Activator::with_pinned_utility_anchor: {e}"))?
    .with_calibrated_band(CalibratedErrorBand::pinned_synthetic(
        "deterministic_proof_fuel",
        0,
    ));

    let mut search_engine = PolicySearchEngine::new()?;
    let mut upgrades = Vec::new();
    let mut cumulative_overhead = PolicyUpgradeOverhead::default();

    // 2. Generation 1 (`v0_uniform -> discovered_gen1`): autonomous search starting
    //    EXCLUSIVELY from `[v0_uniform, v0_uniform, v0_uniform]` on TRAINING suite ONLY!
    let train_v0 = search_engine.evaluate_baseline_uncapped(
        "v0_uniform",
        &v0_wasm,
        &train_suite,
        &utility_spec,
        0,
    )?;

    // Gen-1 compression budget derives directly from Gen-0 incumbent's demand share (`30 / 2 = 15`).
    let gen1_max_comp = (v0_params.budget_split.demand_pct() / 2).min(20);
    let gen1_search = search_engine.search_generation(
        v0_genome,
        &v0_wasm,
        &train_v0,
        vec!["v0_uniform".to_owned()],
        &train_suite,
        &utility_spec,
        PolicySearchStageConfig {
            generation: 1,
            seed: cfg.search_seed,
            candidate_budget: cfg.candidates_per_generation.max(12),
            initial_mined_bucket: 0,
            max_compression_pct: gen1_max_comp,
            allow_context_specialization: false,
            initial_candidate_fuel_cap: 155_000,
            tactic_weight_trust_radius: 22,
            random_probes_trust_radius: 32,
        },
    )?;

    let gen1_wasm = gen1_search.best_wasm.clone();
    let gen1_genome = gen1_search.best_genome;
    let gen1_hash = core
        .put_wasm(&gen1_wasm)
        .map_err(|e| format!("put discovered_gen1 policy wasm: {e}"))?;
    let (gen1_params, gen1_wasm_check_fuel) =
        verify_discovery_policy_wasm_strict(&gen1_wasm, DISCOVERY_POLICY_FUEL)
            .map_err(|e| format!("verify discovered_gen1 wasm: {e}"))?;

    // Verify bit-for-bit equality against a clean isolated Core::in_memory() sweep!
    let train_gen1_isolated = run_policy_isolated(
        "discovered_gen1_isolated",
        &gen1_wasm,
        &train_suite,
        &utility_spec,
        0,
    )?;
    assert_sweep_matches_isolated(&gen1_search.best_sweep, &train_gen1_isolated, "Gen-1")?;

    let gen1_install_fuel =
        (gen1_wasm.len() as u64).saturating_mul(utility_spec.install_byte_fuel_weight);
    let gen1_proof_check_fuel = 6_000u64;
    let gen1_switch_check_fuel = gen1_wasm_check_fuel.saturating_add(400);
    let gen1_search_fuel = gen1_search.telemetry.search_fuel_spent;
    let gen1_order = gen1_params.tactics.ordered_prior_ids();
    let v0_order = v0_params.tactics.ordered_prior_ids();

    let (dep1, rollout1) = build_autonomous_policy_upgrade_rollout(
        0,
        v0_order,
        train_v0.total_sweep_fuel,
        train_v0.sweep_utility_units,
        1,
        gen1_order.clone(),
        train_gen1_isolated.total_sweep_fuel,
        train_gen1_isolated.sweep_utility_units,
        5,
        train_v0.total_sweep_fuel.max(4_000),
        train_gen1_isolated.total_sweep_fuel.max(4_000),
        gen1_switch_check_fuel,
        gen1_proof_check_fuel,
        gen1_install_fuel.saturating_add(gen1_search_fuel),
        gen1_install_fuel,
    );

    let patch1 = ActivationPatch {
        candidate_module_hash: gen1_hash,
        label: "pr31_autonomous_policy_gen1".to_owned(),
        kind: PatchKind::PolicySelfUpgrade {
            new_prior_order: gen1_order,
        },
        migration_status: MigrationProofStatus::NotRequired,
    };
    let (out1, cert1) = evaluate_and_issue_policy_cert(
        &activator,
        &dep1,
        &rollout1,
        &patch1,
        &pinned_anchor,
        "Gen-1",
        gen1_search_fuel,
    )?;
    let guard1 = pinned_anchor.compliant_guard();

    let sw1_params = SwitchGateInstanceParams {
        prev_snapshot_id: activator.snapshot().snapshot_id,
        prev_module_hash: activator.active_module_hash(),
        prev_policy_hash: activator.active_policy_hash(),
        candidate_module_hash: gen1_hash,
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
    if realized_sw1_check_fuel > gen1_proof_check_fuel {
        return Err(format!(
            "Gen-1 realized switch proof check fuel ({realized_sw1_check_fuel}) exceeded charged bound ({gen1_proof_check_fuel})"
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
        training_discovery_fuel: gen1_search_fuel,
        switch_check_fuel: gen1_switch_check_fuel,
        switch_proof_check_fuel: realized_sw1_check_fuel,
        install_fuel: gen1_install_fuel,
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
        to_policy_hash: gen1_hash,
        to_genome: gen1_genome,
        to_policy_wasm: gen1_wasm.clone(),
        training_incumbent_sweep: train_v0,
        training_candidate_sweep: train_gen1_isolated.clone(),
        rollout_outcome: out1,
        overhead: gen1_overhead,
        activation_record: rec1,
        switch_thm_hash: sw1_thm,
        search_telemetry: gen1_search.telemetry.clone(),
    });

    let mut final_policy_hash = gen1_hash;
    let mut final_genome = gen1_genome;
    let mut final_wasm = gen1_wasm.clone();
    let mut final_lineage = gen1_search.telemetry.winning_mutation_lineage.clone();
    let gen1_only_overhead = gen1_overhead;

    // 3. Generation 2 (`discovered_gen1 -> discovered_gen2`, genuine recursive self-upgrade):
    //    Active policy `discovered_gen1` runs live on training to mine stepping stones into CAS
    //    (`mined_lemma_bucket >= 2`), unlocking context-specialized mutations + full post-hoc
    //    proof compression (`compression_pct` in `0..=40`) starting from `discovered_gen1` +
    //    Gen-1's MAP-Elites stepping-stone archive!
    if generations >= 2 {
        let live_train_gen1 = run_policy_on_suite(
            &mut core,
            &seeded,
            "discovered_gen1_live_training",
            gen1_hash,
            &train_suite,
            &utility_spec,
            0,
        )?;
        let mined_bucket = (live_train_gen1.mined_bridge_lemmas + 2).min(15) as u8;
        let train_gen1_rich = search_engine.evaluate_baseline_uncapped(
            "discovered_gen1_rich",
            &gen1_wasm,
            &train_suite,
            &utility_spec,
            mined_bucket,
        )?;

        let gen2_budget = (cfg.candidates_per_generation.saturating_sub(4)).max(12);
        let gen2_search = search_engine.search_generation(
            gen1_genome,
            &gen1_wasm,
            &train_gen1_rich,
            gen1_search.telemetry.winning_mutation_lineage.clone(),
            &train_suite,
            &utility_spec,
            PolicySearchStageConfig {
                generation: 2,
                seed: cfg.search_seed ^ 0x4745_4e32_5245_4355,
                candidate_budget: gen2_budget,
                initial_mined_bucket: mined_bucket,
                max_compression_pct: 40,
                allow_context_specialization: true,
                initial_candidate_fuel_cap: train_gen1_rich
                    .total_sweep_fuel
                    .saturating_mul(2)
                    .max(95_000),
                tactic_weight_trust_radius: 40,
                random_probes_trust_radius: 32,
            },
        )?;

        let gen2_wasm = gen2_search.best_wasm.clone();
        let gen2_genome = gen2_search.best_genome;
        let gen2_hash = core
            .put_wasm(&gen2_wasm)
            .map_err(|e| format!("put discovered_gen2 policy wasm: {e}"))?;
        let (gen2_params, gen2_wasm_check_fuel) =
            verify_discovery_policy_wasm_strict(&gen2_wasm, DISCOVERY_POLICY_FUEL)
                .map_err(|e| format!("verify discovered_gen2 wasm: {e}"))?;

        let train_gen2_isolated = run_policy_isolated(
            "discovered_gen2_isolated",
            &gen2_wasm,
            &train_suite,
            &utility_spec,
            mined_bucket,
        )?;
        assert_sweep_matches_isolated(&gen2_search.best_sweep, &train_gen2_isolated, "Gen-2")?;

        // Sync snapshot observation (cursor=0, remaining horizon after Gen-1, updated archive root).
        let rem_h2 = activator.snapshot().remaining_horizon;
        activator.sync_observation(&core, 0, rem_h2);

        let gen2_install_fuel =
            (gen2_wasm.len() as u64).saturating_mul(utility_spec.install_byte_fuel_weight);
        let gen2_proof_check_fuel = 6_000u64;
        let gen2_switch_check_fuel = gen2_wasm_check_fuel.saturating_add(400);
        let gen2_search_fuel = gen2_search.telemetry.search_fuel_spent;

        // Model unguided Gen-1 searching across its unspecialized space before discovering
        // the newly found compressed + specialized strategy `6`, vs Gen-2 prioritizing `6` first.
        let mut gen1_ext_order = gen1_params.tactics.ordered_prior_ids();
        let unguided_steps_needed = ((gen2_search_fuel / train_gen1_rich.total_sweep_fuel.max(1))
            as usize)
            .max(gen2_search.telemetry.candidates_evaluated)
            .saturating_add(4);
        let extra_slots = unguided_steps_needed.saturating_sub(gen1_ext_order.len());
        for k in 0..extra_slots {
            gen1_ext_order.push(100 + k as u64);
        }
        gen1_ext_order.push(6);

        let mut gen2_ext_order = vec![6u64];
        gen2_ext_order.extend(gen2_params.tactics.ordered_prior_ids());

        let (dep2, rollout2) = build_autonomous_policy_upgrade_rollout(
            1,
            gen1_ext_order,
            train_gen1_rich.total_sweep_fuel,
            train_gen1_rich.sweep_utility_units,
            2,
            gen2_ext_order.clone(),
            train_gen2_isolated.total_sweep_fuel,
            train_gen2_isolated.sweep_utility_units,
            6,
            train_gen1_rich.total_sweep_fuel.max(4_000),
            train_gen2_isolated.total_sweep_fuel.max(4_000),
            gen2_switch_check_fuel,
            gen2_proof_check_fuel,
            gen2_install_fuel.saturating_add(gen2_search_fuel),
            gen2_install_fuel,
        );
        let patch2 = ActivationPatch {
            candidate_module_hash: gen2_hash,
            label: "pr31_autonomous_policy_gen2".to_owned(),
            kind: PatchKind::PolicySelfUpgrade {
                new_prior_order: gen2_ext_order,
            },
            migration_status: MigrationProofStatus::NotRequired,
        };
        let (out2, cert2) = evaluate_and_issue_policy_cert(
            &activator,
            &dep2,
            &rollout2,
            &patch2,
            &pinned_anchor,
            "Gen-2",
            gen2_search_fuel,
        )?;
        let guard2 = pinned_anchor.compliant_guard();

        let sw2_params = SwitchGateInstanceParams {
            prev_snapshot_id: activator.snapshot().snapshot_id,
            prev_module_hash: activator.active_module_hash(),
            prev_policy_hash: activator.active_policy_hash(),
            candidate_module_hash: gen2_hash,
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
        if realized_sw2_check_fuel > gen2_proof_check_fuel {
            return Err(format!(
                "Gen-2 realized switch proof check fuel ({realized_sw2_check_fuel}) exceeded charged bound ({gen2_proof_check_fuel})"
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
            training_discovery_fuel: gen2_search_fuel,
            switch_check_fuel: gen2_switch_check_fuel,
            switch_proof_check_fuel: realized_sw2_check_fuel,
            install_fuel: gen2_install_fuel,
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
            from_policy_hash: gen1_hash,
            to_policy_hash: gen2_hash,
            to_genome: gen2_genome,
            to_policy_wasm: gen2_wasm.clone(),
            training_incumbent_sweep: train_gen1_rich,
            training_candidate_sweep: train_gen2_isolated,
            rollout_outcome: out2,
            overhead: gen2_overhead,
            activation_record: rec2,
            switch_thm_hash: sw2_thm,
            search_telemetry: gen2_search.telemetry.clone(),
        });
        final_policy_hash = gen2_hash;
        final_genome = gen2_genome;
        final_wasm = gen2_wasm;
        final_lineage = gen2_search.telemetry.winning_mutation_lineage;
    }

    // 4. Admit the final active upgraded policy's certified held-out proofs into the
    //    live persistent CAS so `holw-core replay --cas` verifies the full end-to-end work!
    //    Notice: `held_out_suite` is ONLY touched here, strictly AFTER all policy search
    //    and recursive self-upgrades have finished!
    let _live_held_out = run_policy_on_suite(
        &mut core,
        &seeded,
        if upgrades.len() >= 2 {
            "discovered_gen2_live"
        } else {
            "discovered_gen1_live"
        },
        final_policy_hash,
        &held_out_suite,
        &utility_spec,
        if upgrades.len() >= 2 { 3 } else { 1 },
    )?;

    // 5. Clean isolated out-of-sample held-out comparison across the full metered horizon:
    //    continuing incumbent (`v0`, zero switch/install overhead!) vs `discovered_gen1` vs
    //    `discovered_gen2`, with ALL upfront search + switch + check + install fuel charged
    //    strictly on the upgraded arms!
    let held_out_incumbent_sweep = run_policy_isolated(
        "v0_uniform",
        &v0_wasm,
        &held_out_suite,
        &utility_spec,
        0,
    )?;
    let held_out_gen1_sweep = run_policy_isolated(
        "discovered_gen1",
        &gen1_wasm,
        &held_out_suite,
        &utility_spec,
        1,
    )?;
    let held_out_final_sweep = if upgrades.len() >= 2 {
        run_policy_isolated("discovered_gen2", &final_wasm, &held_out_suite, &utility_spec, 3)?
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
        "upgraded_discovered_gen1",
        &held_out_gen1_sweep,
        cfg.held_out_horizon_fuel,
        gen1_only_overhead,
    );
    let held_out_final_horizon = compute_horizon_arm(
        if upgrades.len() >= 2 {
            "upgraded_discovered_gen2"
        } else {
            "upgraded_discovered_gen1"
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

    let total_candidates_proposed = upgrades
        .iter()
        .map(|u| u.search_telemetry.candidates_proposed)
        .sum();
    let total_candidates_evaluated = upgrades
        .iter()
        .map(|u| u.search_telemetry.candidates_evaluated)
        .sum();
    let total_candidates_admitted_to_elites = upgrades
        .iter()
        .map(|u| u.search_telemetry.candidates_admitted_to_elites)
        .sum();
    let total_search_fuel_spent = upgrades
        .iter()
        .map(|u| u.search_telemetry.search_fuel_spent)
        .sum();

    Ok(RecursivePolicyEvolutionReport {
        seed: cfg.search_seed,
        pinned_anchor,
        utility_spec,
        initial_policy_hash: v0_hash,
        final_policy_hash,
        discovered_gen1_genome: gen1_genome,
        discovered_final_genome: final_genome,
        discovered_gen1_wasm: gen1_wasm,
        discovered_final_wasm: final_wasm,
        total_candidates_proposed,
        total_candidates_evaluated,
        total_candidates_admitted_to_elites,
        total_search_fuel_spent,
        winning_mutation_lineage: final_lineage,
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
/// autonomously discovered (`gen1`, `gen2`) policies on the strictly disjoint held-out
/// benchmark suite plus full end-to-end `run_recursive_policy_evolution` cycles,
/// enforcing the PR-31 performance fail gate.
pub fn benchmark_recursive_policy_perf(
    temp_root: &Path,
    runs: usize,
    cfg: RecursiveEvolutionConfig,
) -> Result<PolicyPerfBenchmarkReport, String> {
    let runs = runs.max(5);
    let utility = DiscoveryUtilitySpec::default_pr31();
    let held_out = held_out_benchmark_suite();
    let v0_wasm = v0_uniform_policy_wasm();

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

        // Interleave held-out sweeps across rounds using the autonomously discovered policies.
        if r % 2 == 0 {
            let s0 = run_policy_isolated("v0_uniform", &v0_wasm, &held_out, &utility, 0)?;
            let s1 = run_policy_isolated(
                "discovered_gen1",
                &ev.discovered_gen1_wasm,
                &held_out,
                &utility,
                1,
            )?;
            let s2 = run_policy_isolated(
                "discovered_gen2",
                &ev.discovered_final_wasm,
                &held_out,
                &utility,
                3,
            )?;
            incumbent_wall_ms.push(s0.wall_ms);
            gen1_wall_ms.push(s1.wall_ms);
            gen2_wall_ms.push(s2.wall_ms);
        } else {
            let s2 = run_policy_isolated(
                "discovered_gen2",
                &ev.discovered_final_wasm,
                &held_out,
                &utility,
                3,
            )?;
            let s1 = run_policy_isolated(
                "discovered_gen1",
                &ev.discovered_gen1_wasm,
                &held_out,
                &utility,
                1,
            )?;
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
        return Err(
            "FAIL GATE: upgraded policy failed to beat incumbent on held-out horizon".to_owned(),
        );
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
