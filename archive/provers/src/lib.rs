#![forbid(unsafe_code)]

//! Read-only archive proof producers built on `holw_sdk` and `archive-prelude`.
//!
//! Producers in this crate emit `.holb` proof artifacts from read-only inputs and
//! never mutate `Core`'s CAS store or admission ledger.

pub mod catalog_loader;
pub mod checker_bench;
pub mod composite;
pub mod constraint_relax;
pub mod deciders;
pub mod def_compress;
pub mod diagnose;
pub mod holes;
pub mod las_vegas;
pub mod probability;
pub mod proof_compress;
pub mod proof_search;
pub mod proof_sketch;
pub mod seats;
pub mod theory_reuse;
pub mod trace;
pub mod wasm_rewrite;

use holw_sdk::hol::{HolArena, HolError, TermId, TypeId};
use holw_sdk::holb::hash_thm_concl;
use holw_sdk::sha256::Hash;
use holw_sdk::ProofBuilder;

pub use archive_policy::{
    registered_wasm_checkers, resolve_checker_by_hash, resolve_checker_hash_by_id,
    resolve_checker_id_by_hash,
};
pub use archive_theories::prov_holw::admit_prov_holw;
pub use catalog_loader::{
    CatalogPreloadFilter, CatalogPreloadProofScope, CatalogPreloadReport,
    CatalogPreloadStatusFilter,
};
pub use checker_bench::{
    bench_checker_bytes, bench_checker_file, decode_hex_bytes, infer_cert_bytes,
    load_checker_corpus, BaselineCheckerRef, CheckerBenchCase, CheckerBenchCaseResult,
    CheckerBenchReport, CHECKER_BENCH_SCHEMA_VERSION, DEFAULT_CHECKER_BENCH_FUEL,
};
pub use diagnose::{
    default_diag_mem_config, detect_proof_format, diagnose_proof_bytes, diagnose_proof_file,
    DiagnoseReport, HolbDiagnoseReport, MemoryDiffRange, ProofFormat, WchkDiagnoseReport,
    DIAGNOSE_SCHEMA_VERSION,
};
pub use composite::{
    admit_poly34_with_fallback, admit_with_prover_fallback, build_checker_vm_input,
    build_k0_consumer_extract_probe0_holb, build_poly34_wchk, emit_k1_poly34_checker_wasm,
    emit_k2_fast_horner_checker_wasm, encode_poly34_cert, generate_poly34_benchmark_corpus,
    poly34_claim_bytes_and_hash, prove_poly34_agrees_k0_holb, register_k1_poly34_checker,
    register_k2_fast_horner_checker, register_k2_poly34_checker, run_checker_wasm, search_k2_schedule,
    CompositeAdmitOutcome, Poly34Expr,
    RegisteredCompositeChecker, K1_POLY34_DEFAULT_FUEL, K2_POLY34_DEFAULT_FUEL,
};
pub use constraint_relax::{
    invalid_forged_proof_claim, prove_conjunct_guard_relaxation, prove_dirty_rect_relaxation,
    prove_durable_before_reply_relaxation, prove_numeric_bound_relaxation,
    verify_relaxation_proof_claim_isolated, RelaxationProofClaim, RelaxationProofError,
    VerifiedRelaxationProofBundle,
};
pub use deciders::{
    admit_decider_proof_artifact, build_certified_decision_procedures,
    decide_mask_xor_bv8_untrusted, decide_quad_poly_mod32_untrusted,
    decide_xor_affine_bv8_untrusted, emit_mask_xor_bv8_checker_wasm,
    emit_quad_poly_mod32_checker_wasm, emit_uncertified_always_one_checker_wasm,
    emit_xor_affine_bv8_basis_checker_wasm, expected_bv8_equiv_thm_hash,
    expected_quad_z32_equiv_thm_hash, pack_bv8_mask_bias_pair, pack_quad_z32_pair,
    prove_bv8_equiv_brute_force, prove_mask_xor_bv8_equiv_certified,
    prove_mask_xor_bv8_membership_holb, prove_quad_poly_mod32_equiv_brute_force,
    prove_quad_poly_mod32_equiv_certified, prove_quad_poly_mod32_membership_holb,
    prove_xor_affine_bv8_equiv_certified, prove_xor_affine_bv8_membership_holb,
    run_fragment_checker_wasm, verify_certified_procedure_in_core,
    verify_wasm_checker_claim_strict, Bv8Expr, CertifiedDecisionProcedure, DeciderError,
    DeciderProofArtifact, FragmentKind, MaskXorCanonForm, QuadZ32CanonForm, QuadZ32Expr,
    WasmCheckerVerdictRequest, XorAffineCanonForm,
};
pub use def_compress::{
    admit_expect_core_err, admit_invented_def_const, build_def_type_missing_witness_holb,
    build_def_type_non_app_witness_holb, build_def_type_open_hyp_witness_holb,
    build_def_type_open_pred_witness_holb, build_free_tyvar_def_const_holb,
    build_open_fvar_def_const_holb, build_self_cyclic_def_const_holb,
    extract_wasm_step_theorem_from_kernel, match_expr_pattern, prove_expr_uncompressed,
    prove_expr_with_def_consts, scan_admitted_wasm_step_corpus,
    simplify_wrapping_i32_foundational, AdmittedWasmStepTheorem, CompressedProofArtifact,
    DefConstAbstraction, DefConstRegistry,
};
pub use las_vegas::{
    certify_and_admit_las_vegas_wrapper, expected_concrete_lv_wrap_safe_thm_hash,
    expected_fallback_wasm_sound_thm_hash, prove_and_admit_isqrt_fallback_soundness,
    AdmittedLasVegasWrapper, FallbackSoundnessBundle, LasVegasProverError, C_ISQRT_IO_SPEC,
    C_ISQRT_SPEC_FB, C_ISQRT_WORKLOAD_DOM,
};
pub use probability::{
    build_fresh_freivalds_gf2_target, build_fresh_freivalds_prime_target,
    build_fresh_freivalds_prime_target_seeded, build_fresh_sz_target_5var_deg4,
    build_fresh_sz_target_5var_deg4_seeded, compose_probabilistic_bounds,
    emit_freivalds_u16_checker_wasm, emit_freivalds_u16_deterministic_matmul_wasm,
    emit_schwartz_zippel_checker_wasm, emit_schwartz_zippel_deterministic_grid_wasm,
    emit_uncertified_prob_always_one_wasm, encode_freivalds_input, encode_matmul_input,
    encode_sz_grid_input, encode_sz_input, generate_freivalds_challenges, generate_sz_challenges,
    prove_freivalds_certified, prove_freivalds_deterministic_matmul_baseline,
    prove_schwartz_zippel_certified, prove_sz_deterministic_grid_baseline,
    run_probabilistic_checker_wasm, verify_probabilistic_wasm_claim_strict,
    DeterministicBaselineCert, ErrorBoundSpec, FreivaldsTarget, MPolyExpr, MatrixSpec,
    ProbabilisticCert, ProbabilisticError, ProbabilisticWasmVerdictRequest, RpnOp, UnionBoundCert,
};
pub use proof_compress::{
    admit_io_table_certified, benchmark_corpus_replay, compress_cas_corpus, compress_holb_ops,
    compress_proof_corpus_in_memory, verify_compressed_proof, verify_compressed_proof_isolated,
    CompressedEntryRecord, CompressionContext, CompressionError, CompressionStrategy,
    CorpusCompressionReport, IoTableAdmission, OriginalProofSpec, ReplayBenchmarkReport,
    VerifiedCompressedProof, COMPRESSED_BLOBS_DIR, PROOF_COMPRESS_SPLIT,
};
pub use proof_search::{
    admit_proved_batch, admit_proved_theorem, detect_ref_thm_cycle, estimate_inline_proof_ops,
    inspect_holb_ref_thm_deps, prove_finite_domain_case_split,
    reject_unproved_empirical_conjecture, search_proof_levin, validate_admission_invariants,
    validate_batch_ref_thm_acyclic, validate_candidate_ref_thm_acyclic, AdmissionRejection,
    AdmittedLemma, AdmittedTheoremRecord, FiniteCaseSplitArtifact, LemmaLibrary,
    LevinSearchBudget, ProofGoal, ProofGoalSource, ProofSearchOutcome, ProofSearchSuccess,
    TacticAttemptRecord, TacticKind, TacticPriors,
};
pub use seats::{
    expected_io_table_spec_thm_hash, expected_or_def_thm_hash, expected_seats_shared_spec_thm_hash,
    prove_io_table_implements, prove_io_table_resource_bound, prove_io_table_spec_def,
    prove_or_def, prove_seats_refines, prove_seats_shared_spec_def, prove_shared_seats_spec,
    SeatsSpecHashes, C_SEATS_BITSET_SPEC, C_SEATS_MIGRATE_BACK_SPEC, C_SEATS_MIGRATE_SPEC,
    C_SEATS_REF_SPEC, C_SEATS_SPEC, C_WRELA_OR,
};
pub use theory_reuse::{
    admit_wrapping_i32_theory_library, benchmark_composite_wrapping_i32_expr,
    discover_admitted_theory_library, lookup_admitted_rewrite_goal, pr10_lean_only_inventory,
    prove_and_admit_rewrite_with_reuse, theory_expr_from_wrapping_i32,
    wrapping_i32_from_theory_expr, AdmittedTheoryLibrary, ProducerProofResult,
    TheoryLemmaDescriptor,
};
pub use trace::{
    expected_trace_spec_thm_hash, prove_trace_implements, prove_trace_refines,
    prove_trace_resource_bound, prove_trace_spec_def, C_STORE_TRACE_SPEC, C_UNIVERSE_TRACE_SPEC,
};
pub use wasm_rewrite::{
    expected_symbolic_rewrite_thm_hash, mk_wasm_step_term, prove_extracted_rewrite,
    prove_io_table_refines, ArithDomain, ExprChild, ExtractedRewrite, ProverBudget, ProverOutcome,
    RewriteDirection, RewriteProofArtifact, RewriteRule, RewriteStep, WrappingI32Expr,
    C_WRAPPING_I32_IO_SPEC,
};

/// A read-only `.holb` constant-definition proof artifact plus its expected conclusion hash.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConstDefProof {
    pub const_id: u32,
    pub expected_thm_hash: Hash,
    pub holb: Vec<u8>,
}

pub(crate) fn mk_app2_const(arena: &mut HolArena, const_id: u32, a: TermId, b: TermId) -> TermId {
    let c = arena.mk_const(const_id, Vec::new());
    let ca = arena.mk_app(c, a);
    arena.mk_app(ca, b)
}

pub(crate) fn expected_const_def_thm_hash(
    const_id: u32,
    build_ty: impl FnOnce(&mut HolArena) -> TypeId,
    build_rhs: impl FnOnce(&mut HolArena) -> Result<TermId, HolError>,
) -> Result<Hash, HolError> {
    let mut arena = HolArena::new();
    let ty = build_ty(&mut arena);
    let rhs = build_rhs(&mut arena)?;
    let lhs = arena.mk_const(const_id, Vec::new());
    let concl = arena.mk_eq_typed(ty, lhs, rhs);
    hash_thm_concl(&arena, concl)
}

pub(crate) fn build_const_def_proof(
    const_id: u32,
    build_ty: impl FnOnce(&mut HolArena) -> TypeId,
    build_rhs: impl FnOnce(&mut HolArena) -> Result<TermId, HolError>,
) -> Result<ConstDefProof, HolError> {
    let mut arena = HolArena::new();
    let ty = build_ty(&mut arena);
    let rhs = build_rhs(&mut arena)?;
    let lhs = arena.mk_const(const_id, Vec::new());
    let concl = arena.mk_eq_typed(ty, lhs, rhs);
    let expected_thm_hash = hash_thm_concl(&arena, concl)?;
    let mut pb = ProofBuilder::new(&mut arena);
    pb.def_const(const_id, 0, rhs);
    let holb = pb.encode_holb()?;
    Ok(ConstDefProof {
        const_id,
        expected_thm_hash,
        holb,
    })
}

pub(crate) fn ty_module_fuel_pred(arena: &mut HolArena) -> TypeId {
    let b = arena.ty_bool();
    let ty_h = arena.ty_hash();
    let ty_u64 = arena.ty_u64();
    let fb = arena.ty_fun(ty_u64, b);
    arena.ty_fun(ty_h, fb)
}
