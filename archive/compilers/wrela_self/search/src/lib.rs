//! Stage 5 PR-57 self-hosted compiler part 3: **`part search`** (`0x3026_xxxx`,
//! `mask = 0x0080`, `strength underspec_detpar`).
//!
//! Strictly `#![forbid(unsafe_code)]`, zero `HashMap`/`HashSet` iteration, zero
//! `unwrap`/`expect`/`panic!` in non-test `src/`, and uses ONLY
//! `holw_core::seed::SeedCore` and `holw_sdk::*`.

#![forbid(unsafe_code)]

pub mod checkir;
pub mod detpar;
pub mod dossier;
pub mod engine;
pub mod plan;
pub mod proofs;
pub mod sketch;
pub mod wasm_module;
pub mod wire;

pub use checkir::{
    forge_checker, run_chkisa, BinOpKind, CheckIr, ChkVmResult, ForgeError, ForgedChecker,
    MemWidth, Operand, ReturnCode, VarId,
};
pub use detpar::{unified_compile_fuel, CompileProfile, DetParVm, DetRng, FuelMeter};
pub use dossier::{
    CatalogMatchBrief, DossierLocation, FailureDossier, FailureKind, VmFailureInfo,
    DOSSIER_MAX_LINES,
};
pub use engine::{
    compile_explain_plan, emit_compiled_machine_detwasm, sr_run_par, sr_run_seq, BuildSubmitBody,
    CatalogEntry, CatalogIndex, CompileJointBody, ForgeCheckerBody, LowerSketchBody, PolicyState,
    ProveGoalBody, SearchRunOutput, SuiteFamilyScore,
};
pub use plan::{
    diff_plans, CheckerBreakdownEntry, ExecTreeNode, ExecutionPlan, HotBottleneck, ParetoRunnerUp,
    PlanDiff, PlanProvenance, ProvenanceRefEntry, RepChange, RepLoweringEntry, MAX_HOT_BOTTLENECKS,
    MAX_PARETO_RUNNERS_UP,
};
pub use proofs::{
    admit_and_verify_part_search_proofs, PartSearchProofReport, ProofError, C_PART_EFFS_ALLOWED,
    C_PART_MASK, C_PART_SEARCH_SPEC, C_SR_EFFECTS, C_SR_FUEL_BUDGET, C_SR_FUEL_USED,
    C_SR_PEAK_MEM, C_SR_PROPOSAL_K1, C_SR_PROPOSAL_K2, C_SR_PROPOSAL_K3, C_SR_PROPOSAL_K4,
    C_SR_PROPOSAL_K5, C_SR_RUN_PAR, C_SR_RUN_SEQ, C_SR_WITNESS, C_VALID_PROPOSAL,
};
pub use sketch::{
    compile_sketch, parse_proof_sketch_dsl, LemmaOracle, MatchKind, OracleHit, ProofEmitter,
    ProofSketch, SketchCtx, SketchError, SketchJust, SketchOutput, SketchStep, TAG_OP_HOLE,
};
pub use wasm_module::{build_part_search_detwasm_module, PartSearchWasmRunner, WasmStepResult};
pub use wire::{
    digest_active, digest_hld2, digest_mir2, digest_module, digest_weights, ActiveManifestWam2,
    FrozenWeights, HintItem, HintKind, Mir2Summary, MirEventSummary, MirStateField, Proposal,
    SearchEffectFrame, SearchOp, SearchRequest, SearchResponse, WeightQuant, WireError,
    DEFAULT_SEARCH_SEED, EFFECT_TAG_EMIT_JSON, MAX_SEARCH_MEM, PART_ABI_VERSION, PART_ID_SEARCH,
    PART_MASK_SEARCH, STATUS_ERR, STATUS_OK, STATUS_OUT_OF_FUEL, UNIFIED_COMPILE_FUEL_BUDGET,
};
