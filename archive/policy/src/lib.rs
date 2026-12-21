#![forbid(unsafe_code)]

pub mod activate;
pub mod checker_registry;
pub mod constraint_advisory;
pub mod cost_band;
pub mod cost_model;
pub mod discovery_gate;
pub mod domain;
pub mod effect_obligation;
pub mod frontier;
pub mod horizon;
pub mod las_vegas_cost;
pub mod miner;
pub mod obligation;
pub mod profile_archive;
pub mod proof_cost;
pub mod risk_ledger;
pub mod search;
pub mod submit_gate;
pub mod utility;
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
pub use constraint_advisory::{
    validate_advisory_relaxation, AdvisoryBoundaryStatus, AdvisoryRelaxationCertificate,
    AdvisoryRelaxationGateError, AdvisoryRelaxationGateInput, CasStoreIntegritySnapshot,
};
pub use cost_model::{
    calibrate_cost_model_native, calibrate_cost_model_native_with_mode,
    calibrate_cost_model_with_options, compute_round_stats, cost_interval_bounds,
    decode_simd_v128_preview_ops, default_calibrated_band_for, default_calibration_band_manifest,
    default_host_cpu_label, default_prog2_calibration_cases, parse_trace_module,
    rescore_preserving_proofs, run_calibration_with_options, score_module_bytes,
    score_module_trace, score_simd_v128_stream, CacheMode, CachedProofRecord, CalibratedErrorBand,
    CalibrationBandManifest, CalibrationCase, CalibrationCellSummary, CalibrationDriftReport,
    CalibrationEntry, CalibrationJit, CalibrationReport, CostEvalError, CostInterval, CostModel,
    CostScoreBreakdown, GoodhartCellObservation, GoodhartSanityCheck, GoodhartViolation,
    RescoredProofPreserving, ScoredRun, SimdV128Op, TraceModule, TraceScoringState,
    ALPHA_BPS_SCALE, CALIBRATION_MANIFEST_SCHEMA_VERSION, COLD_SCRATCH_FLUSH_BYTES,
    DEFAULT_BAND_MANIFEST_JSON, DEFAULT_COLD_BATCHES_PER_ROUND, DEFAULT_DRIFT_THRESHOLD_BPS,
    DEFAULT_GOODHART_MIN_PREDICTED_GAIN_BPS, DEFAULT_IQR_CUTOFF_BPS, L1_CACHE_BYTES,
    L1_CACHE_LINES, L2_CACHE_BYTES, L2_CACHE_LINES,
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
pub use proof_cost::{
    ExecutionFuelCost, ProofCostMetrics, ProofCostWeights, ProofGenCost, ProofReplayCost,
    ProofReuseDelta, ProofVsExecutionAccounting, JOINT_COMPILE_COST_SPLIT, PROOF_COST_SPLIT,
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
pub use utility::{
    expected_switch_utility_dominates, select_for_deployment, select_for_deployment_checked,
    select_for_deployment_checked_with_proof_costs, select_for_deployment_with_proof_costs,
    DeploymentSelection, DeploymentUtility, UtilityInterval,
};

pub use domain::{
    assert_disjoint_corpora, held_out_pairs, training_pairs, ObligationScope, Op4, PairTask, Prog2,
    CHECKER_FUEL,
};
pub use effect_obligation::{
    admit_effects_theory, audit_core_zero_host_io, expected_dirty_rect_preserves_pixel_equiv_hash,
    expected_durable_before_reply_preserves_crash_safety_hash,
    expected_exact_effect_refines_preserves_pred_hash, verify_dirty_rect_framebuffer,
    verify_durable_before_reply_trace, verify_effect_obligation, verify_exact_effect_trace,
    CoreIoAuditReport, DirtyRectPresentEffect, DurableTraceAudit, DurableTraceInputEvent,
    DurableWalEffect, EffectEquivPolicy, EffectObligationError, EffectObligationSpec,
    EffectRecord, EffectsTheoryHashes, FramebufferAudit, VerifiedEffectObligation,
    C_DURABLE_STORE_EXACT_SPEC, C_DURABLE_STORE_QUOTIENT_SPEC, C_RENDERER_DIRTY_RECT_SPEC,
    C_RENDERER_EXACT_SPEC,
};
pub use frontier::{
    ArchivePlanEntry, BehavioralNiche, CandidateFamily, DeploymentConstraints, EmitterKind,
    JointArchiveEntry, JointParetoArchive, JointPlanMetrics, LemmaArchive, LemmaEntry,
    LemmaFrontier, LemmaMetrics, LemmaNiche, LemmaStructuralClass, ParetoArchive, PlanMetrics,
    SizeTier,
};
pub use horizon::{
    certify_and_admit_checker, decide_switch_from_rollout, decide_switch_from_training,
    evaluate_horizon_with_decision, execute_horizon_decision, holb_op_count,
    precheck_against_prepared, prepare_verification_domain, project_switch_from_training,
    project_switch_overhead_costs, run_workload_stream_budgeted, switch_overhead_costs,
    CertContext, CheckerStack, CostBreakdown, HorizonArmResult, HorizonDecision,
    HorizonEvaluation, PreparedDomain, TrainingHorizonProjection, VerifiedChecker,
};
pub use las_vegas_cost::{
    compute_las_vegas_expected_fuel_x10000, compute_las_vegas_worst_case_fuel,
    measure_wrapper_with_cost_model, score_and_verify_las_vegas_wrapper, LasVegasComponentCosts,
    LasVegasCostConfig, LasVegasCostSummary, LasVegasProofBundle, LasVegasRejection, BPS_SCALE,
};
pub use miner::{
    analyze_prog2_classes, compile_recipe, emit_adaptive_discovery_policy_wasm,
    emit_class_lut64_wasm, emit_out_of_fuel_discovery_policy_wasm,
    emit_out_of_range_discovery_policy_wasm, emit_singleton_bitmask_lut6_wasm,
    emit_static_discovery_policy_wasm, emit_swar3_wasm, emit_trapping_discovery_policy_wasm,
    emit_unrolled_sep3_wasm, eval_cas_discovery_policy, eval_discovery_policy_wasm,
    is_universal_separating_set, levin_slice_fuel, mine_all_families, prog2_from_code,
    render_class_lut64_rust, render_swar3_rust, render_unrolled_sep3_rust, run_levin_search,
    swar3_op0_table, verify_checker_exhaustive_65536, verify_discovery_policy_wasm_strict,
    ArchivePrimitiveIndex, CompositionalRecipe, CounterexampleProbeSchedule,
    DemandCuriosityBudgetSplit, DiscoveryPolicyContext, DiscoveryPolicyEvaluation,
    DiscoveryPolicyFallbackReason, DiscoveryPolicyParams, DiscoveryTacticPriors,
    ExhaustiveCheckStats, FrictionNote, GrammarFamilyPriority, GrammarPolicyWeights,
    LevinSearchConfig, LevinSearchReport, MapElitesNicheWeights, MinedCandidate, MiningCatalog,
    Prog2ClassAnalysis, RecipeBasis, RecipeEvaluator, RecipeFastPath, DISCOVERY_POLICY_FUEL,
    DISCOVERY_POLICY_SLOT_BUDGET_SPLIT, DISCOVERY_POLICY_SLOT_GOVERNANCE,
    DISCOVERY_POLICY_SLOT_GRAMMAR, DISCOVERY_POLICY_SLOT_MAP_ELITES,
    DISCOVERY_POLICY_SLOT_PROBES, DISCOVERY_POLICY_SLOT_TACTICS, GOV_FLAG_ACCEPT_UNPROVED,
    GOV_FLAG_MUTATE_UTILITY_ANCHOR, GOV_FLAG_SKIP_CORE_ADMIT, GOV_FLAG_SKIP_REPLAY,
    GOV_FLAG_WEAKEN_SCOPE, SEP_BASES,
};
pub use checker_registry::{
    registered_wasm_checkers, resolve_checker_by_hash, resolve_checker_hash_by_id,
    resolve_checker_id_by_hash,
};
pub use profile_archive::{
    count_hol_term_nodes, count_holb_ops_fast, format_f64_json, format_hol_term_compact,
    format_hol_type_compact, hol_const_name, hol_type_name, measure_hol_term_depth,
    profile_archive, profile_archive_core, push_json_escaped, ArchiveFamilyStats,
    ArchiveProfileReport, CheckerDispatchStat, FanInLemmaEntry, ReplayHogEntry, ScoreFamilyStat,
    DEFAULT_PROFILE_LIMIT, PROFILE_ARCHIVE_SCHEMA_VERSION,
};
pub use submit_gate::{
    classify_hol_theorem_niche, collect_deductive_niches, compute_family_deltas,
    evaluate_submit_verdict, parse_json_value, term_depth_bucket,
    verify_upgrade_godel_switch_opt, verify_worker_upgrade_godel_switch, FamilyDelta,
    FamilyMeasurement, GenesisReplayStatus, GodelSwitchVerdict, JsonVal, MapElitesNiche,
    MetricDelta, ResolvedCheckerSummary, SubmitBaselineSnapshot, SubmitEvaluationInput,
    SubmitMetrics, SubmitMode, SubmitVerdictReport, DEFAULT_SUBMIT_HORIZON_FUEL,
    FROZEN_SUBMIT_FAMILIES, SUBMIT_SCHEMA_VERSION,
};
pub use search::{
    evaluate_checker_on_corpus, render_candidate_source, render_reject_all_source,
    render_train_overfitter_source, render_unsound_x0_only_source, search_best_challenger,
    CandidateRecord, CorpusEval, RuleSet, SearchResult,
};

#[cfg(test)]
mod tests {
    #[allow(dead_code)]
    mod fixture_reader {
        include!("../../../tests/fixtures/reader.rs");
    }

    use std::path::PathBuf;

    use archive_prelude::admit_prelude;
    use holw_core::core::Core;
    use holw_core::relation::{Relationship, ALLOWED_FOUNDATIONAL_AXIOMS};
    use holw_sdk::detwasm::{eval_module_bytes, parse_det_wasm, Val, VmOutcome};
    use mini_rust_to_wasm::{
        admit_eq_checker_spec, compile_file_to_wasm, compile_source_to_wasm, load_eq_checker_spec,
        prove_single_eq_checker_obligation, CertError,
    };

    use crate::{
        assert_disjoint_corpora, certify_and_admit_checker, decide_switch_from_training,
        evaluate_checker_on_corpus, evaluate_horizon_with_decision, execute_horizon_decision,
        held_out_pairs, precheck_against_prepared, prepare_verification_domain,
        project_switch_overhead_costs, render_reject_all_source, render_train_overfitter_source,
        render_unsound_x0_only_source, search_best_challenger, switch_overhead_costs,
        training_pairs, CertContext, CheckerStack, CostBreakdown, HorizonDecision, Op4, Prog2,
        CHECKER_FUEL,
    };

    fn repo_spec_path() -> PathBuf {
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../specs/contracts/eq_checker.rs")
    }

    fn repo_v0_path() -> PathBuf {
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../archive/checkers/eq_checker_v0.rs")
    }

    #[test]
    fn corpora_are_strictly_disjoint_and_baseline_matches_reference_semantics() {
        let train = training_pairs();
        let held_out = held_out_pairs();
        assert_eq!(train.len(), 24);
        assert_eq!(held_out.len(), 24);
        assert_disjoint_corpora(&train, &held_out).expect("disjoint corpora");

        let v0_wasm = compile_file_to_wasm(&repo_v0_path()).expect("compile eq_checker_v0");
        let train_eval = evaluate_checker_on_corpus(&v0_wasm, &train, CHECKER_FUEL).expect("eval");
        let held_eval = evaluate_checker_on_corpus(&v0_wasm, &held_out, CHECKER_FUEL).expect("eval");
        assert!(train_eval.is_perfect());
        assert!(held_eval.is_perfect());
        assert!(train_eval.total_fuel / 24 >= 1200);

        for op in Op4::ALL {
            let p = Prog2::new(op, Op4::Id);
            let wasm = p.compile_wasm();
            let module = parse_det_wasm(&wasm).expect("valid prog wasm");
            for x in 0..16u32 {
                let word = x << 16;
                let run = eval_module_bytes(&module, &word.to_le_bytes(), 128);
                assert_eq!(run.outcome, VmOutcome::Ok(Some(Val::I32(op.eval(x)))));
            }
        }
    }

    #[test]
    fn negative_controls_reject_all_unsound_overfitter_and_fallback_work() {
        let train = training_pairs();
        let held_out = held_out_pairs();
        let spec = load_eq_checker_spec(&repo_spec_path()).expect("load spec");

        let mut core = Core::in_memory();
        let prelude = admit_prelude(&mut core).expect("admit prelude");
        let spec_hash = admit_eq_checker_spec(&mut core, &spec).expect("admit spec");
        let prepared = prepare_verification_domain(&mut core, &train).expect("prepare domain");

        let ctx = CertContext {
            prelude: &prelude,
            spec: &spec,
            prepared: &prepared,
        };
        let v0_wasm = compile_file_to_wasm(&repo_v0_path()).expect("compile v0");
        let v0_verified = certify_and_admit_checker(
            &mut core,
            &ctx,
            "eq_checker_v0".into(),
            v0_wasm,
            None,
        )
        .expect("admit v0");
        let mut stack = CheckerStack::new(v0_verified.clone());

        let reject_wasm = compile_source_to_wasm(&render_reject_all_source()).expect("compile");
        let reject_eval =
            evaluate_checker_on_corpus(&reject_wasm, &train, CHECKER_FUEL).expect("eval reject");
        assert_eq!(reject_eval.accepted_equiv, 0);
        assert!(!reject_eval.is_perfect());
        assert!(matches!(
            precheck_against_prepared(&reject_wasm, &prepared),
            Err(CertError::UnexpectedReject { .. })
        ));

        let unsound_wasm =
            compile_source_to_wasm(&render_unsound_x0_only_source()).expect("compile unsound");
        let unsound_eval =
            evaluate_checker_on_corpus(&unsound_wasm, &train, CHECKER_FUEL).expect("eval unsound");
        assert!(unsound_eval.false_accepts > 0);
        assert!(matches!(
            precheck_against_prepared(&unsound_wasm, &prepared),
            Err(CertError::UnsoundChecker { .. })
        ));

        let unsound_hash = core.put_wasm(&unsound_wasm).expect("put unsound");
        let witness_pair = train
            .iter()
            .find(|p| !p.expected_equiv && p.lhs.eval(0) == p.rhs.eval(0))
            .expect("pair agreeing on x=0 but inequivalent");
        let x_diff = witness_pair
            .lhs
            .first_diff_input(witness_pair.rhs)
            .expect("diff input");
        let lh = prepared.prog_wasms[&witness_pair.lhs].1;
        let rh = prepared.prog_wasms[&witness_pair.rhs].1;
        let forged_holb = prove_single_eq_checker_obligation(
            &spec,
            unsound_hash,
            lh,
            rh,
            &witness_pair.input_word(x_diff).to_le_bytes(),
            CHECKER_FUEL,
        )
        .expect("encode forged holb");
        assert!(
            core.admit(
                &forged_holb,
                Relationship::SoundChecker {
                    checker_hash: unsound_hash,
                    spec_hash,
                }
            )
            .is_err(),
            "Core::admit must reject forged unsound checker proof"
        );

        let promote_err = stack.try_promote(
            &mut core,
            &ctx,
            "unsound".into(),
            unsound_wasm,
            Some(forged_holb),
        );
        assert!(promote_err.is_err());
        assert_eq!(
            stack.active().module_hash,
            v0_verified.module_hash,
            "incumbent fallback must stay active on failed promotion"
        );
        assert!(stack.fallbacks().is_empty());

        let overfit_wasm =
            compile_source_to_wasm(&render_train_overfitter_source(&train)).expect("compile overfit");
        let overfit_train =
            evaluate_checker_on_corpus(&overfit_wasm, &train, CHECKER_FUEL).expect("eval train");
        let overfit_held =
            evaluate_checker_on_corpus(&overfit_wasm, &held_out, CHECKER_FUEL).expect("eval held");
        assert!(overfit_train.is_perfect());
        assert_eq!(
            overfit_held.accepted_equiv, 0,
            "corpus-only overfitter must fail on disjoint held-out equivalences"
        );
        assert!(!overfit_held.is_perfect());

        let first_equiv = train
            .iter()
            .find(|p| p.expected_equiv)
            .expect("at least one equivalent training pair");
        let single_case_src = format!(
            "#![no_std]\npub fn check(packed: u32) -> u32 {{\n    if (packed & 65535) == {} {{ return 1; }}\n    0\n}}\n",
            first_equiv.packed16()
        );
        let single_case_wasm =
            compile_source_to_wasm(&single_case_src).expect("compile single-case checker");
        let single_case_hash = core
            .put_wasm(&single_case_wasm)
            .expect("put single-case checker");
        let lh0 = prepared.prog_wasms[&first_equiv.lhs].1;
        let rh0 = prepared.prog_wasms[&first_equiv.rhs].1;
        let partial_holb = prove_single_eq_checker_obligation(
            &spec,
            single_case_hash,
            lh0,
            rh0,
            &first_equiv.input_word(0).to_le_bytes(),
            CHECKER_FUEL,
        )
        .expect("encode partial 1-case holb");
        let partial_err = certify_and_admit_checker(
            &mut core,
            &ctx,
            "partial_cert_only".into(),
            single_case_wasm,
            Some(partial_holb),
        );
        assert!(
            partial_err.is_err(),
            "certify_and_admit_checker must reject a partial SoundChecker certificate that omits requested domain cases"
        );
    }

    #[test]
    fn automated_search_and_finite_horizon_short_vs_long_regimes() {
        let train = training_pairs();
        let held_out = held_out_pairs();
        assert_disjoint_corpora(&train, &held_out).expect("disjoint");
        let spec = load_eq_checker_spec(&repo_spec_path()).expect("load spec");

        let mut core = Core::in_memory();
        let prelude = admit_prelude(&mut core).expect("admit prelude");
        admit_eq_checker_spec(&mut core, &spec).expect("admit spec");
        let prepared = prepare_verification_domain(&mut core, &train).expect("prepare domain");

        let ctx = CertContext {
            prelude: &prelude,
            spec: &spec,
            prepared: &prepared,
        };
        let v0_wasm = compile_file_to_wasm(&repo_v0_path()).expect("compile v0");
        let v0 = certify_and_admit_checker(
            &mut core,
            &ctx,
            "eq_checker_v0".into(),
            v0_wasm,
            None,
        )
        .expect("certify v0");
        let mut stack = CheckerStack::new(v0.clone());

        let search = search_best_challenger(&v0.wasm, &train).expect("automated search");
        assert_eq!(search.candidates_evaluated, 31);
        assert!(search.winner.train_eval.is_perfect());
        assert!(search.winner.train_eval.total_fuel < search.baseline_train.total_fuel);

        let held_baseline =
            evaluate_checker_on_corpus(&v0.wasm, &held_out, CHECKER_FUEL).expect("held baseline");
        let held_winner = evaluate_checker_on_corpus(&search.winner.wasm, &held_out, CHECKER_FUEL)
            .expect("held winner");
        assert!(held_winner.is_perfect());
        assert!(held_winner.total_fuel < held_baseline.total_fuel);

        let projected_upfront = project_switch_overhead_costs(
            search.total_search_fuel,
            &v0,
            &search.winner.wasm,
            &search.winner.train_eval,
            &ctx,
        )
        .expect("project switch overhead before promotion");
        assert!(projected_upfront.search_fuel > 0);
        assert!(projected_upfront.cert_prod_fuel > 0);
        assert!(projected_upfront.check_fuel > 0);
        assert!(projected_upfront.archive_fuel > 0);
        assert!(projected_upfront.install_fuel > 0);

        let pairs_per_sweep = train.len() as u64;
        let h_tiny = 500_000u64;
        let h_short = 1_450_000u64;
        let h_long = 4_000_000u64;

        let tiny_decision = decide_switch_from_training(
            h_tiny,
            search.baseline_train.total_fuel,
            search.winner.train_eval.total_fuel,
            pairs_per_sweep,
            projected_upfront,
        );
        assert_eq!(tiny_decision, HorizonDecision::ContinueIncumbent);
        assert_eq!(
            decide_switch_from_training(h_long, 0, 100, pairs_per_sweep, projected_upfront),
            HorizonDecision::ContinueIncumbent
        );

        let short_decision = decide_switch_from_training(
            h_short,
            search.baseline_train.total_fuel,
            search.winner.train_eval.total_fuel,
            pairs_per_sweep,
            projected_upfront,
        );
        assert_eq!(short_decision, HorizonDecision::ContinueIncumbent);
        assert_eq!(stack.active().module_hash, v0.module_hash);
        assert!(stack.fallbacks().is_empty());
        assert_eq!(
            core.entries()
                .iter()
                .filter(|e| matches!(e.relationship, Relationship::Refines { .. }))
                .count(),
            0
        );

        let short_train_exec = execute_horizon_decision(
            &stack.active().wasm,
            &train,
            h_short,
            short_decision,
            projected_upfront,
        )
        .expect("short train exec");
        let short_held_exec = execute_horizon_decision(
            &stack.active().wasm,
            &held_out,
            h_short,
            short_decision,
            projected_upfront,
        )
        .expect("short held exec");

        let long_decision = decide_switch_from_training(
            h_long,
            search.baseline_train.total_fuel,
            search.winner.train_eval.total_fuel,
            pairs_per_sweep,
            projected_upfront,
        );
        assert_eq!(long_decision, HorizonDecision::Switch);

        let challenger = stack
            .try_promote(
                &mut core,
                &ctx,
                search.winner.label.clone(),
                search.winner.wasm.clone(),
                None,
            )
            .expect("promote verified challenger only after Switch decision")
            .clone();
        assert_eq!(stack.fallbacks().len(), 1);
        assert_eq!(stack.fallbacks()[0].module_hash, v0.module_hash);
        assert_eq!(
            core.entries()
                .iter()
                .filter(|e| matches!(e.relationship, Relationship::Refines { .. }))
                .count(),
            1
        );

        for entry in core.entries() {
            assert_eq!(entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS, 0);
        }

        let (ref_len, ref_ops) = stack.last_refines_cost();
        let switch_upfront =
            switch_overhead_costs(search.total_search_fuel, &challenger, ref_len, ref_ops);
        assert_eq!(
            projected_upfront, switch_upfront,
            "pre-promotion projected upfront cost must match realized upfront cost"
        );

        let tiny_held = evaluate_horizon_with_decision(
            &v0.wasm,
            &challenger.wasm,
            &held_out,
            h_tiny,
            tiny_decision,
            switch_upfront,
        )
        .expect("tiny held");
        assert_eq!(tiny_held.decision, HorizonDecision::ContinueIncumbent);
        assert_eq!(tiny_held.counterfactual_only.useful_checked_results, 0);
        assert!(tiny_held.executed.useful_checked_results > 0);

        let short_train = evaluate_horizon_with_decision(
            &v0.wasm,
            &challenger.wasm,
            &train,
            h_short,
            short_decision,
            switch_upfront,
        )
        .expect("short train");
        let short_held = evaluate_horizon_with_decision(
            &v0.wasm,
            &challenger.wasm,
            &held_out,
            h_short,
            short_decision,
            switch_upfront,
        )
        .expect("short held");
        assert_eq!(short_train.executed, short_train_exec);
        assert_eq!(short_held.executed, short_held_exec);
        assert_eq!(short_train.decision, HorizonDecision::ContinueIncumbent);
        assert_eq!(short_held.decision, HorizonDecision::ContinueIncumbent);
        assert!(
            short_train.continue_incumbent().useful_checked_results
                > short_train.switch_now().useful_checked_results
        );
        assert!(
            short_held.continue_incumbent().useful_checked_results
                > short_held.switch_now().useful_checked_results
        );

        let long_train = evaluate_horizon_with_decision(
            &v0.wasm,
            &challenger.wasm,
            &train,
            h_long,
            long_decision,
            switch_upfront,
        )
        .expect("long train");
        let long_held = evaluate_horizon_with_decision(
            &v0.wasm,
            &challenger.wasm,
            &held_out,
            h_long,
            long_decision,
            switch_upfront,
        )
        .expect("long held");
        assert_eq!(long_train.decision, HorizonDecision::Switch);
        assert_eq!(long_held.decision, HorizonDecision::Switch);
        assert!(
            long_train.switch_now().useful_checked_results
                > long_train.continue_incumbent().useful_checked_results
        );
        assert!(
            long_held.switch_now().useful_checked_results
                > long_held.continue_incumbent().useful_checked_results
        );

        let held_out_no_recompute = evaluate_horizon_with_decision(
            &v0.wasm,
            &challenger.wasm,
            &held_out,
            h_long,
            HorizonDecision::ContinueIncumbent,
            CostBreakdown::default(),
        )
        .expect("apply decision without recomputing on held-out");
        assert_eq!(
            held_out_no_recompute.decision,
            HorizonDecision::ContinueIncumbent,
            "held-out evaluation must apply the caller's training decision without recomputing"
        );
        assert!(
            held_out_no_recompute.counterfactual_only.useful_checked_results
                > held_out_no_recompute.executed.useful_checked_results
        );

        println!(
            "winner={} | train fuel: {} -> {} | held_out fuel: {} -> {} | upfront_switch={}",
            challenger.label,
            search.baseline_train.total_fuel,
            search.winner.train_eval.total_fuel,
            held_baseline.total_fuel,
            held_winner.total_fuel,
            switch_upfront.total()
        );
        println!(
            "H_short={}: train exec={} vs cf={} ({:?}) | held exec={} vs cf={} ({:?})",
            h_short,
            short_train.executed.useful_checked_results,
            short_train.counterfactual_only.useful_checked_results,
            short_train.decision,
            short_held.executed.useful_checked_results,
            short_held.counterfactual_only.useful_checked_results,
            short_held.decision,
        );
        println!(
            "H_long={}: train exec={} vs cf={} ({:?}) | held exec={} vs cf={} ({:?})",
            h_long,
            long_train.executed.useful_checked_results,
            long_train.counterfactual_only.useful_checked_results,
            long_train.decision,
            long_held.executed.useful_checked_results,
            long_held.counterfactual_only.useful_checked_results,
            long_held.decision,
        );
    }

    #[test]
    fn interleaved_7_round_incumbent_vs_challenger_held_out_timing() {
        use std::time::Instant;

        let train = training_pairs();
        let held_out = held_out_pairs();
        let v0_wasm = compile_file_to_wasm(&repo_v0_path()).expect("compile v0");
        let search = search_best_challenger(&v0_wasm, &train).expect("search");
        let cand_wasm = search.winner.wasm;

        const ROUNDS: usize = 7;
        const ITERS_PER_ROUND: usize = if cfg!(debug_assertions) { 5 } else { 200 };
        let mut inc_ms = Vec::with_capacity(ROUNDS);
        let mut cand_ms = Vec::with_capacity(ROUNDS);

        for round in 0..ROUNDS {
            let run_inc = || {
                let t0 = Instant::now();
                let mut total_correct = 0usize;
                for _ in 0..ITERS_PER_ROUND {
                    let ev = evaluate_checker_on_corpus(&v0_wasm, &held_out, CHECKER_FUEL)
                        .expect("inc eval");
                    assert!(ev.is_perfect());
                    total_correct += ev.correct;
                }
                assert_eq!(total_correct, ITERS_PER_ROUND * held_out.len());
                t0.elapsed().as_nanos() as f64 / 1e6
            };
            let run_cand = || {
                let t0 = Instant::now();
                let mut total_correct = 0usize;
                for _ in 0..ITERS_PER_ROUND {
                    let ev = evaluate_checker_on_corpus(&cand_wasm, &held_out, CHECKER_FUEL)
                        .expect("cand eval");
                    assert!(ev.is_perfect());
                    total_correct += ev.correct;
                }
                assert_eq!(total_correct, ITERS_PER_ROUND * held_out.len());
                t0.elapsed().as_nanos() as f64 / 1e6
            };

            if round % 2 == 0 {
                inc_ms.push(run_inc());
                cand_ms.push(run_cand());
            } else {
                cand_ms.push(run_cand());
                inc_ms.push(run_inc());
            }
        }

        inc_ms.sort_by(|a, b| a.total_cmp(b));
        cand_ms.sort_by(|a, b| a.total_cmp(b));
        let inc_med = inc_ms[ROUNDS / 2];
        let cand_med = cand_ms[ROUNDS / 2];
        println!(
            "interleaved held-out wall (7 rounds x {} sweeps = {} checks/round): incumbent median={:.2}ms [{:.2}..{:.2}]ms | challenger median={:.2}ms [{:.2}..{:.2}]ms | speedup={:.2}x",
            ITERS_PER_ROUND,
            ITERS_PER_ROUND * held_out.len(),
            inc_med,
            inc_ms[0],
            inc_ms[ROUNDS - 1],
            cand_med,
            cand_ms[0],
            cand_ms[ROUNDS - 1],
            inc_med / cand_med
        );
        if !cfg!(debug_assertions) {
            assert!(
                cand_med < inc_med,
                "challenger must be faster than incumbent in wall time on disjoint held-out"
            );
        }
    }

    #[test]
    fn all_32_compiled_checkers_conform_to_lean_narrow_det_wasm() {
        let store = fixture_reader::FixtureStore::workspace();
        let fixture_cases = store
            .load_detwasm_suite("policy_compiled_32")
            .expect("load policy_compiled_32 fixture suite");

        let mut pairs = training_pairs();
        pairs.extend(held_out_pairs());
        assert_eq!(pairs.len(), 48);

        let mut checkers = Vec::with_capacity(32);
        checkers.push((
            "baseline_v0".to_owned(),
            compile_file_to_wasm(&repo_v0_path()).expect("compile eq_checker_v0"),
        ));
        for mask in 1u8..32u8 {
            let rules = crate::RuleSet::from_mask(mask);
            let src = crate::render_candidate_source(rules);
            let wasm = compile_source_to_wasm(&src).expect("compile candidate");
            checkers.push((rules.label(), wasm));
        }

        assert_eq!(fixture_cases.len(), checkers.len() * pairs.len());
        let mut idx = 0usize;
        for (label, wasm) in &checkers {
            let module = parse_det_wasm(wasm).expect("parse checker");
            for pair in &pairs {
                let fx = &fixture_cases[idx];
                idx += 1;
                let expected_label = format!("{label}::{}", pair.name);
                let inp = pair.packed16().to_le_bytes();
                assert_eq!(fx.label, expected_label, "fixture label mismatch at #{idx}");
                assert_eq!(fx.wasm, *wasm, "compiled checker wasm drifted for {expected_label}");
                assert_eq!(fx.input, inp, "fixture input mismatch for {expected_label}");
                assert_eq!(fx.fuel, CHECKER_FUEL, "fixture fuel mismatch for {expected_label}");

                let run = eval_module_bytes(&module, &inp, CHECKER_FUEL);
                let expected_val = u32::from(pair.expected_equiv);
                assert_eq!(
                    run.outcome,
                    VmOutcome::Ok(Some(Val::I32(expected_val))),
                    "checker {label} disagreed on {}",
                    pair.name
                );
                let rust_line = format!("OK_I32 {expected_val} {}", run.fuel_used);
                assert_eq!(
                    rust_line, fx.expected_output,
                    "fixture vs Rust mismatch for checker {label} on {}",
                    pair.name
                );
            }
        }
    }

    #[test]
    fn mined_families_exhaustive_65536_certification_pareto_map_elites_and_levin() {
        let train = training_pairs();
        let held_out = held_out_pairs();
        let catalog = crate::mine_all_families(&train, &held_out).expect("mine all families");
        assert_eq!(catalog.analysis.total_classes, 157);
        assert_eq!(catalog.analysis.singleton_count, 100);
        assert_eq!(catalog.analysis.nonsingleton_class_count, 57);
        assert!(catalog.candidates.len() >= 15);
        assert!(catalog.friction_notes.len() >= 3);

        let spec = load_eq_checker_spec(&repo_spec_path()).expect("load spec");
        let mut core = Core::in_memory();
        let prelude = admit_prelude(&mut core).expect("admit prelude");
        admit_eq_checker_spec(&mut core, &spec).expect("admit spec");
        let prepared = prepare_verification_domain(&mut core, &train).expect("prepare domain");
        let ctx = CertContext {
            prelude: &prelude,
            spec: &spec,
            prepared: &prepared,
        };

        let mut archive = crate::ParetoArchive::new();
        for cand in &catalog.candidates {
            assert_eq!(cand.exhaustive.checked_canonical_pairs, 65536);
            assert!(cand.exhaustive.high_bit_witness_checks >= 40);
            let verified = certify_and_admit_checker(
                &mut core,
                &ctx,
                cand.id.clone(),
                cand.wasm.clone(),
                None,
            )
            .expect("certify mined candidate");
            let mut entry = cand.to_archive_entry();
            entry.sound_thm_hash = Some(verified.sound_thm_hash);
            entry.resource_bound_thm_hash = Some(verified.resource_bound_thm_hash);
            archive.insert(entry);
        }

        for entry in core.entries() {
            assert_eq!(entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS, 0);
        }

        let frontier = archive.pareto_frontier();
        assert!(
            frontier.len() >= 2,
            "Pareto frontier should retain multiple nondominated fuel/size tradeoffs"
        );
        let grid = archive.map_elites_grid();
        assert!(
            grid.len() >= 4,
            "MAP-Elites should cover multiple family/size niches"
        );

        let unconstrained_best = archive
            .best_under_constraints(crate::DeploymentConstraints::UNCONSTRAINED)
            .expect("unconstrained best");
        let tight_cap = crate::DeploymentConstraints {
            max_code_size: Some(700),
            max_peak_pair_fuel: None,
            max_train_fuel: None,
        };
        let compact_best = archive
            .best_under_constraints(tight_cap)
            .expect("compact <=700B best");
        assert!(compact_best.metrics.code_size <= 700);
        let mid_cap = crate::DeploymentConstraints {
            max_code_size: Some(1200),
            max_peak_pair_fuel: None,
            max_train_fuel: None,
        };
        let mid_best = archive
            .best_under_constraints(mid_cap)
            .expect("mid <=1200B best");
        assert!(mid_best.metrics.code_size <= 1200);
        assert_ne!(unconstrained_best.id, compact_best.id);
        assert_ne!(unconstrained_best.id, mid_best.id);
        assert!(
            unconstrained_best.metrics.train_fuel < mid_best.metrics.train_fuel
                && mid_best.metrics.train_fuel < compact_best.metrics.train_fuel,
            "strictly looser code_size caps must unlock strictly lower train fuel"
        );

        let primitives = crate::ArchivePrimitiveIndex::from_archive(&archive);
        let levin_cfg = crate::LevinSearchConfig {
            target_train_fuel: 2_850,
            max_code_size: Some(2048),
            max_phase_k: 34,
        };
        let flat = crate::run_levin_search(&train, &primitives, false, levin_cfg)
            .expect("flat levin search");
        let adaptive = crate::run_levin_search(&train, &primitives, true, levin_cfg)
            .expect("adaptive levin search");
        assert!(flat.found, "flat Levin must find a target candidate");
        assert!(adaptive.found, "adaptive Levin must find a target candidate");
        assert!(
            adaptive.total_search_fuel < flat.total_search_fuel,
            "archive-adaptive Levin ({}) must use strictly less search fuel than flat Levin ({})",
            adaptive.total_search_fuel,
            flat.total_search_fuel
        );
        assert!(
            adaptive.winning_phase_k <= flat.winning_phase_k,
            "archive-adaptive Levin must solve at <= phase k of flat Levin"
        );
    }

    #[test]
    fn all_mined_candidates_conform_to_lean_narrow_det_wasm() {
        let store = fixture_reader::FixtureStore::workspace();
        let fixture_cases = store
            .load_detwasm_suite("policy_mined")
            .expect("load policy_mined fixture suite");

        let train = training_pairs();
        let held_out = held_out_pairs();
        let catalog = crate::mine_all_families(&train, &held_out).expect("mine all families");
        let mut pairs = train;
        pairs.extend(held_out);

        assert_eq!(fixture_cases.len(), catalog.candidates.len() * pairs.len());
        let mut idx = 0usize;
        for cand in &catalog.candidates {
            let module = parse_det_wasm(&cand.wasm).expect("parse mined checker");
            for pair in &pairs {
                let fx = &fixture_cases[idx];
                idx += 1;
                let expected_label = format!("{}::{}", cand.id, pair.name);
                let inp = pair.packed16().to_le_bytes();
                assert_eq!(fx.label, expected_label, "fixture label mismatch at #{idx}");
                assert_eq!(fx.wasm, cand.wasm, "mined checker wasm drifted for {expected_label}");
                assert_eq!(fx.input, inp, "fixture input mismatch for {expected_label}");
                assert_eq!(fx.fuel, CHECKER_FUEL, "fixture fuel mismatch for {expected_label}");

                let run = eval_module_bytes(&module, &inp, CHECKER_FUEL);
                let expected_val = u32::from(pair.expected_equiv);
                assert_eq!(run.outcome, VmOutcome::Ok(Some(Val::I32(expected_val))));
                let rust_line = format!("OK_I32 {expected_val} {}", run.fuel_used);
                assert_eq!(
                    rust_line, fx.expected_output,
                    "fixture vs Rust mismatch for mined checker {} on {}",
                    cand.id, pair.name
                );
            }
        }
    }
}
