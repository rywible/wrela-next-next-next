#![forbid(unsafe_code)]

//! Archive-hosted, replaceable optimizers and metered Wasm search strategies.
//!
//! `holw-core` and `Core::replay` have zero dependency on this crate. Every
//! optimizer implements `OptimizerProducer` and competes alongside the
//! reference lowerer; live e-graph structures are ephemeral and never stored
//! in CAS.

pub mod egraph;
pub mod joint_search;
pub mod las_vegas;
pub mod normalizer;
pub mod producer;
pub mod search;
pub mod strategy;
pub mod wrapping_i32;

pub use egraph::{
    extract_best, EClass, EGraph, ExprCostModel, ExprOp, Id, OptExpr, RewriteConfig,
    SaturationReport,
};
pub use joint_search::{
    compare_joint_vs_decoupled, complex_identity_motif, count_holb_ops, decoupled_compile,
    default_bv8_fragment_workload, default_demand_mining_wrapping_i32_workload,
    default_quad_z32_fragment_workload, default_xor_affine_bv8_workload, emit_bv8_expr_wasm,
    emit_quad_z32_expr_wasm, joint_compile, BudgetSpent, Bv8Candidate, CompileMode, CompileSpec,
    JointCompileArchive, JointCompileError, JointCompileReport, JointVsDecoupledComparison,
    MinedBridgeLemmaRecord, QuadZ32Candidate, TotalCompileBudget, WrappingI32Candidate,
};
pub use las_vegas::{
    emit_isqrt_broken_fallback_wasm, emit_isqrt_fast_only_wasm,
    emit_isqrt_validator_standalone_wasm, emit_isqrt_verified_fallback_wasm,
    emit_las_vegas_isqrt_wrapper_wasm, isqrt_exact_rust, isqrt_validator_rust,
    measure_isqrt_module_fuel, measure_las_vegas_components, FallbackVariant, FastIsqrtCandidate,
    WorkloadFuelReport, CRAFTED_ADVERSARIAL_INPUTS, DEFAULT_ISQRT_FALLBACK_FUEL_CAP,
    DEFAULT_ISQRT_WORKLOAD,
};
pub use normalizer::{
    prior_lemmas_from_theory_library, run_ref_thm_vs_inline_benchmark, AlgebraicNormalizerProducer,
    RefThmBenchmarkReport, RewriteBenchMetrics,
};
pub use producer::{
    EGraphProducer, NoOpProducer, OptimizerProducer, ProducedPlan, ProducerContext, ProducerOutput,
    ReferenceLowererProducer, ReferenceOnlyProducer,
};
pub use search::{
    build_seats_trace_inputs, run_stepping_stone_comparison, run_stepping_stone_search,
    search_machine_plans, search_machine_plans_for_recipe, search_machine_plans_with_cas_strategy,
    search_machine_plans_with_optimizer, search_machine_plans_with_producers,
    search_machine_plans_with_strategy, EGraphRewriteSummary, FastQdArchive, MachineArchive,
    MachineCandidateRecord, MachineSearchReport, RetentionMode, SteppingStoneComparison,
    SteppingStoneRun,
};
pub use strategy::{
    emit_baseline_only_strategy_wasm, emit_constant_recipe_strategy_wasm,
    emit_default_egraph_strategy_wasm, evaluate_cas_strategy, evaluate_strategy_wasm,
    read_candidate_recipe_records, CandidateRecipeRecord, RecipeId, RecipeVersion,
    StrategyFallbackReason, StrategyInput, StrategySelection, CANDIDATE_RECIPE_SPLIT,
    DEFAULT_STRATEGY_FUEL, RECIPE_SEMVER,
};
pub use wrapping_i32::{
    expected_symbolic_rewrite_thm_hash, optimize_wrapping_i32, prove_extracted_rewrite,
    wrapping_i32_from_opt_expr, ArithDomain, ExprChild, ExtractedRewrite, PriorLemmaSpec,
    ProverBudget, ProverOutcome, RewriteDirection, RewriteProofArtifact, RewriteRule, RewriteStep,
    WrappingI32CostModel, WrappingI32EGraph, WrappingI32Expr,
};
