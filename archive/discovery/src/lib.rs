#![forbid(unsafe_code)]

//! Autonomous typed conjecture generation over admitted `archive/theories/`
//! and `WASM_STEP` (`WrappingI32Expr` / `SymbolicAluOp`) (PR-26).
//!
//! Strictly read-only toward `core/` and `archive/theories/`:
//! - The exploration runner takes `&Core` (immutable reference) so ledger
//!   immutability is enforced statically by the Rust type system.
//! - Outputs are typed, canonically hashed **unproved** conjecture records
//!   (`proved: false`) persisted strictly outside `core/`'s CAS ledger.
//! - Empirical agreement generates conjectures only — NEVER admissions or
//!   `RefThm` authority.

pub mod catalog;
pub mod constraint_profiler;
pub mod decider_discovery;
pub mod expr;
pub mod falsify;
pub mod filter;
pub mod generator;
pub mod invention;
pub mod machine_check;
pub mod mining;
pub mod policy;
pub mod probes;
pub mod rsi_submit;
pub mod separating;
pub mod store;
pub mod unify_index;

pub use catalog::{
    build_curation_queue, build_mechanical_catalog, build_seeded_catalog_cas,
    compute_statement_digest, const_display_name, count_term_nodes, format_canonical_term,
    format_canonical_type, format_curated_card_json, is_valid_canonical_name, is_valid_digest_hex,
    load_curated_cards, parse_curated_card_json, parse_mechanical_jsonl, query_catalog,
    serialize_mechanical_jsonl, show_catalog_entry, sync_mechanical_catalog, type_display_name,
    validate_catalog, BlindCurationDossier, CatalogProofScope, CatalogQuery, CatalogQueryHit,
    CatalogQueryReport, CatalogRelationshipFilter, CatalogStatusFilter, CatalogSyncReport,
    CatalogValidationDiagnostic, CatalogValidationReport, CuratedCard, CuratedCardStatus,
    CurationQueueReport, DirectDepStatement, MechanicalCatalogRow, UnfoldedConstDef,
    CATALOG_SCHEMA_VERSION, DEFAULT_CURATION_QUEUE_LIMIT, DEFAULT_DIGEST_ALG,
    STATEMENT_DIGEST_DOMAIN,
};
pub use constraint_profiler::{
    apply_unified_diff, build_unified_diff, evaluate_relaxation_proposal,
    profile_machine_constraints, profile_wrela_constraints, profile_wrela_file, BindingConstraint,
    BudgetUsage, CandidateRelaxationProposal, ConstraintProfileReport, ConstraintProfilerBudget,
    DistinguishingTrace, DistinguishingTraceStep, ProvedRelaxation, RejectedRelaxation,
};
pub use decider_discovery::{
    benchmark_certified_vs_brute_force, check_general_tactic_search_on_modular_target,
    discover_fragment_separating_bases, mask_xor_bv8_tables, pr29_target_equivalence_suite,
    quad_poly_mod32_tables, run_certified_decider_discovery, xor_affine_bv8_parity_tables,
    DeciderDiscoveryReport, DeciderPerfReport, DeciderTargetExprPair, DeciderTargetSpec,
    DiscoveredFragmentBasis, FragmentPerfSummary, GeneralTacticBaselineCheck,
    ProvedTargetEquivalence, TargetPerfRow, TimingStatsMs,
};
pub use expr::{
    alpha_normalize_pair, expr_arity_mask, expr_cost, expr_depth, expr_description_length,
    expr_op_mask, parse_wrapping_expr, CanonicalEquation, BINARY_ALU_OPS,
};
pub use filter::{CandidateFilter, FilterDecision, FilterStats};
pub use generator::{
    inspect_theory_context, run_discovery, DiscoveryReport, DiscoveryStats, ExplorationBudget,
    TheoryContext,
};
pub use invention::{
    anti_unify_exprs, benchmark_pr28_corpus_compression, check_seats_representation_candidate,
    discover_and_admit_seats_representation, discover_def_const_candidates,
    pr28_wasm_step_benchmark_corpus, run_full_definition_invention,
    run_wasm_step_def_const_invention, AntiUnificationResult, CorpusTheoremCompressionRow,
    CorpusTheoremGoal, DefConstInventionConfig, DefConstPerfReport, DiscoveredDefConstCandidate,
    FullInventionReport, SeatsRepCandidateKind, SeatsRepresentationInventionReport,
    WasmStepInventionReport,
};
pub use machine_check::{
    check_machine_ir, check_wrela_file, check_wrela_source, format_value, push_json_str,
    push_str_array_json, push_string_map_json, CheckDiagnostic, CheckReport, ContractSummary,
    CounterexampleStep, DiagnosticKind, DiagnosticSeverity, EmittedEffectTrace, MachineCheckConfig,
    SourceSpan, CHECK_SCHEMA_VERSION,
};
pub use mining::{
    benchmark_catalog_preloaded_reuse, benchmark_mining_before_vs_after, classify_lemma_niche,
    conjecture_to_proof_goal, downstream_benchmark_wrapping_i32_expr, run_autonomous_lemma_mining,
    seed_fresh_store_with_theories, CatalogPreloadedReuseReport, DownstreamReuseComparison,
    MinedLemmaRecord, MiningConfig, MiningPerfReport, MiningReport,
};
pub use policy::{
    adversarial_tamper_policy_wasm, assert_disjoint_suites, benchmark_recursive_policy_perf,
    build_policy_upgrade_rollout, build_pr31_pinned_anchor, compute_horizon_arm,
    discovery_base_worker_wasm, held_out_benchmark_suite, held_out_identity_motif,
    malformed_out_of_range_policy_wasm, out_of_fuel_policy_wasm, pr31_contract_rules_digest,
    run_policy_isolated, run_policy_on_suite, run_recursive_policy_evolution,
    seed_pr31_archive_core, training_discovery_suite, trapping_policy_wasm,
    v0_uniform_policy_params, v0_uniform_policy_wasm, Bv8BenchmarkJob, CandidateFitness,
    DiscoveryBenchmarkSuite, DiscoveryPolicyUpgradeError, DiscoveryPolicyUpgradeGate,
    DiscoveryUtilitySpec, HorizonUtilityArm, PolicyBehaviorNiche, PolicyEliteEntry,
    PolicyGenerationUpgrade, PolicyGenome, PolicyJobResult, PolicyMutationOp,
    PolicyPerfBenchmarkReport, PolicySearchEngine, PolicySearchResult, PolicySearchStageConfig,
    PolicySearchTelemetry, PolicySweepReport, PolicyUpgradeOverhead, ProbeBatchCandidate,
    Quad32BenchmarkJob, RecursiveEvolutionConfig, RecursivePolicyEvolutionReport,
    SeededArchiveContext, WrappingI32BenchmarkJob, DEFAULT_CANDIDATES_PER_GENERATION,
    DEFAULT_HELD_OUT_HORIZON_FUEL, DEFAULT_ROLLOUT_HORIZON_FUEL, HELD_OUT_BENCHMARK_SEED,
    TRAIN_POLICY_SEED,
};
pub use probes::{
    check_equivalence_probes, compare_output_vectors, eval_expr_outputs, eval_expr_probe,
    falling_product_expr, fingerprint_outputs, Counterexample, ProbeCheck, ProbeSuite, SplitMix64,
    BOUNDARY_WORDS,
};
pub use rsi_submit::{
    parse_hex_hash_arg, run_rsi_submit, run_rsi_submit_on_core, RsiSubmitConfig, RsiSuiteSpec,
    DEFAULT_RSI_SUITE_NAME,
};
pub use separating::{
    discover_minimal_separating_set, discover_small_domain_separating_sets,
    find_separating_collision, is_separating_set, separating_set_canonical_thm_hash,
    SeparatingFragmentEvaluation, SeparatingSetSpec,
};
pub use store::{
    compute_conjecture_id, ensure_outside_cas_ledger, read_conjectures_jsonl,
    write_conjectures_jsonl, ConjectureKind, ConjectureRecord,
};
