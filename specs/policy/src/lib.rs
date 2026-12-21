#![forbid(unsafe_code)]

//! Audited Layer-2 deployment, activation, obligation, and risk-budget policy gates.
//!
//! Extracted from `archive/policy/` in Stage 4 (PR-42) so all human-audited Layer-2
//! gates live under `specs/policy/` while untrusted search, mining, e-graphs, and
//! scoring stay in `archive/policy/`.

pub mod activate;
pub mod cost_band;
pub mod discovery_gate;
pub mod obligation;
pub mod risk_ledger;
pub mod wasm_abi_check;

pub use activate::{
    compute_archive_root, proof_scope_satisfies_minimum, reconstruct_risk_ledger_summary,
    verify_activation_audit_log, verify_activation_audit_log_with_tip, ActivationError,
    ActivationMode, ActivationPatch, ActivationRecord, ActivationSnapshot, Activator,
    ContinuationRollout, CoreAdmitObligation, DiscoveryPolicyGuard, IntervalRolloutOutcome,
    MigrationProofStatus, PatchKind, PinnedUtilityAnchor, RolloutDeployment, RolloutOutcome,
    RolloutPatchSpec, RolloutSearchPolicy, RolloutWorker, SwitchCertificate, SwitchProofEvidence,
    UtilityAnchorError, ACTIVATION_AUDIT_SPLIT,
};
pub use cost_band::{
    cost_interval_bounds, CacheMode, CalibratedErrorBand, CostInterval, GoodhartCellObservation,
    GoodhartSanityCheck, GoodhartViolation, ALPHA_BPS_SCALE, CALIBRATION_MANIFEST_SCHEMA_VERSION,
    DEFAULT_GOODHART_MIN_PREDICTED_GAIN_BPS,
};
pub use discovery_gate::{
    eval_cas_discovery_policy, eval_discovery_policy_wasm, verify_discovery_policy_wasm_strict,
    CounterexampleProbeSchedule, DemandCuriosityBudgetSplit, DiscoveryPolicyContext,
    DiscoveryPolicyEvaluation, DiscoveryPolicyFallbackReason, DiscoveryPolicyParams,
    DiscoveryTacticPriors, GrammarFamilyPriority, GrammarPolicyWeights, MapElitesNicheWeights,
    DISCOVERY_POLICY_FUEL, DISCOVERY_POLICY_SLOT_BUDGET_SPLIT, DISCOVERY_POLICY_SLOT_GOVERNANCE,
    DISCOVERY_POLICY_SLOT_GRAMMAR, DISCOVERY_POLICY_SLOT_MAP_ELITES, DISCOVERY_POLICY_SLOT_PROBES,
    DISCOVERY_POLICY_SLOT_TACTICS, GOV_FLAG_ACCEPT_UNPROVED, GOV_FLAG_MUTATE_UTILITY_ANCHOR,
    GOV_FLAG_SKIP_CORE_ADMIT, GOV_FLAG_SKIP_REPLAY, GOV_FLAG_WEAKEN_SCOPE,
};
pub use obligation::{
    collect_probabilistic_thm_hashes_from_core, expected_disjunctive_spec_def_hash,
    expected_encoded_trace_spec_def_hash, expected_io_table_spec_def_hash,
    expected_named_spec_implements_thm_hash, expected_named_spec_refines_thm_hash,
    expected_or_def_hash, expected_prog2_refines_thm_hash, expected_prog2_sound_thm_hash,
    hash_checker_domain, hash_io_table_cases, inspect_encoded_trace_spec_thm,
    inspect_io_table_spec_thm, inspect_prog2_domain_formula, tag_probabilistic_theorem_in_core,
    ContractObligation, EncodedTraceObligationSpec, FuelPolicy, MigrationObligation, Obligation,
    ObligationDomain, ObligationError, ObservationRelation, PersistedObligation, ProofScope,
    SeatsObligationSpec, VerifiedObligation, WasmAbi, C_SEATS_BITSET_SPEC,
    C_SEATS_MIGRATE_BACK_SPEC, C_SEATS_MIGRATE_SPEC, C_SEATS_REF_SPEC, C_SEATS_SPEC,
    C_STORE_TRACE_SPEC, C_UNIVERSE_TRACE_SPEC, C_WRELA_OR, POLICY_VER_V1, POLICY_VER_V2,
    PROBABILISTIC_THM_TAG_SPLIT,
};
pub use risk_ledger::{
    canonical_freivalds_checker_wasm_hash, canonical_sz_checker_wasm_hash,
    derive_freivalds_challenges_from_digest, derive_sz_challenges_from_digest,
    expected_continuation_utility_dominates_i64, expected_continuation_utility_dominates_u64,
    inspect_wasm_eval_accept_thm, verify_candidate_module_binding, verify_deductive_thm_isolation,
    verify_holb_deductive_isolation, verify_probabilistic_checker_binding,
    verify_probabilistic_claim_binding, verify_probabilistic_claim_binding_for_candidate,
    CandidateCommitment,
    ChallengeReceipt, DeployedArtifactRiskView, DyadicRisk, EscalationJobStatus,
    EscalationTrigger, ExactBigUint, HostEntropySource, OsHostEntropy, ProbabilisticCheckerKind,
    ProbabilisticPromotionEvidence, ProofEscalationJob, RiskAllocation, RiskAuditRecord,
    RiskLedger, RiskLedgerError, RiskLedgerReplaySummary, RiskPolicySpec, ScriptedHostEntropy,
    CANONICAL_FREIVALDS_CHECKER_WASM_SHA256, CANONICAL_SZ_CHECKER_WASM_SHA256,
    MAX_DYADIC_RISK_SHIFT, PR36_RISK_AUDIT_KEYS,
};
