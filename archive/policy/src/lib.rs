#![forbid(unsafe_code)]

pub mod activate;
pub mod cost_model;
pub mod domain;
pub mod frontier;
pub mod horizon;
pub mod miner;
pub mod obligation;
pub mod search;
pub mod utility;

pub use activate::{
    compute_archive_root, verify_activation_audit_log, ActivationError, ActivationPatch,
    ActivationRecord, ActivationSnapshot, Activator, ContinuationRollout, CoreAdmitObligation,
    MigrationProofStatus, PatchKind, RolloutDeployment, RolloutOutcome, RolloutPatchSpec,
    RolloutSearchPolicy, RolloutWorker, SwitchCertificate, ACTIVATION_AUDIT_SPLIT,
};
pub use cost_model::{
    calibrate_cost_model_native, decode_simd_v128_preview_ops, default_prog2_calibration_cases,
    parse_trace_module, rescore_preserving_proofs, score_module_bytes, score_module_trace,
    score_simd_v128_stream, CachedProofRecord, CalibrationCase, CalibrationEntry,
    CalibrationReport, CostEvalError, CostModel, CostScoreBreakdown, RescoredProofPreserving,
    ScoredRun, SimdV128Op, TraceModule, TraceScoringState,
};
pub use obligation::{
    expected_disjunctive_spec_def_hash, expected_encoded_trace_spec_def_hash,
    expected_io_table_spec_def_hash, expected_named_spec_implements_thm_hash,
    expected_named_spec_refines_thm_hash, expected_or_def_hash, expected_prog2_refines_thm_hash,
    expected_prog2_sound_thm_hash, hash_checker_domain, hash_io_table_cases,
    inspect_encoded_trace_spec_thm, inspect_io_table_spec_thm, inspect_prog2_domain_formula,
    ContractObligation, EncodedTraceObligationSpec, FuelPolicy, MigrationObligation, Obligation,
    ObligationDomain, ObligationError, ObservationRelation, PersistedObligation, ProofScope,
    SeatsObligationSpec, VerifiedObligation, WasmAbi, C_SEATS_BITSET_SPEC,
    C_SEATS_MIGRATE_BACK_SPEC, C_SEATS_MIGRATE_SPEC, C_SEATS_REF_SPEC, C_SEATS_SPEC,
    C_STORE_TRACE_SPEC, C_UNIVERSE_TRACE_SPEC, C_WRELA_OR, POLICY_VER_V1, POLICY_VER_V2,
};
pub use utility::{
    select_for_deployment, select_for_deployment_checked, DeploymentSelection, DeploymentUtility,
};

pub use domain::{
    assert_disjoint_corpora, held_out_pairs, training_pairs, Op4, PairTask, Prog2, CHECKER_FUEL,
};
pub use frontier::{
    ArchivePlanEntry, BehavioralNiche, CandidateFamily, DeploymentConstraints, EmitterKind,
    ParetoArchive, PlanMetrics, SizeTier,
};
pub use horizon::{
    certify_and_admit_checker, decide_switch_from_training, evaluate_horizon_with_decision,
    execute_horizon_decision, holb_op_count, precheck_against_prepared,
    prepare_verification_domain, project_switch_from_training, project_switch_overhead_costs,
    run_workload_stream_budgeted, switch_overhead_costs, CertContext, CheckerStack, CostBreakdown,
    HorizonArmResult, HorizonDecision, HorizonEvaluation, PreparedDomain,
    TrainingHorizonProjection, VerifiedChecker,
};
pub use miner::{
    analyze_prog2_classes, compile_recipe, emit_class_lut64_wasm, emit_singleton_bitmask_lut6_wasm,
    emit_swar3_wasm, emit_unrolled_sep3_wasm, is_universal_separating_set, levin_slice_fuel,
    mine_all_families, prog2_from_code, render_class_lut64_rust, render_swar3_rust,
    render_unrolled_sep3_rust, run_levin_search, swar3_op0_table, verify_checker_exhaustive_65536,
    ArchivePrimitiveIndex, CompositionalRecipe, ExhaustiveCheckStats, FrictionNote,
    LevinSearchConfig, LevinSearchReport, MinedCandidate, MiningCatalog, Prog2ClassAnalysis,
    RecipeBasis, RecipeEvaluator, RecipeFastPath, SEP_BASES,
};
pub use search::{
    evaluate_checker_on_corpus, render_candidate_source, render_reject_all_source,
    render_train_overfitter_source, render_unsound_x0_only_source, search_best_challenger,
    CandidateRecord, CorpusEval, RuleSet, SearchResult,
};

#[cfg(test)]
mod tests {
    use std::path::PathBuf;

    use archive_prelude::admit_prelude;
    use holw_core::core::Core;
    use holw_core::relation::{Relationship, ALLOWED_FOUNDATIONAL_AXIOMS};
    use holw_core::wasm::{eval_module_bytes, parse_det_wasm, Val, VmOutcome};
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
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../archive/specs/eq_checker.rs")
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
        use std::io::Write;
        use std::process::{Command, Stdio};

        let metatheory_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../metatheory");
        let cli = metatheory_dir.join(".lake/build/bin/conformance_cli");
        if !cli.is_file() {
            let mut path_env = std::env::var("PATH").unwrap_or_default();
            if let Ok(home) = std::env::var("HOME") {
                let elan = format!("{home}/.elan/bin");
                if !path_env.split(':').any(|p| p == elan) {
                    path_env = format!("{elan}:{path_env}");
                }
            }
            let out = Command::new("lake")
                .arg("build")
                .arg("conformance_cli")
                .current_dir(&metatheory_dir)
                .env("PATH", path_env)
                .output()
                .expect("build Lean conformance_cli");
            assert!(
                out.status.success(),
                "lake build conformance_cli failed:\n{}",
                String::from_utf8_lossy(&out.stderr)
            );
        }

        let hex = |bytes: &[u8]| -> String {
            let mut s = String::with_capacity(bytes.len() * 2);
            for &b in bytes {
                use std::fmt::Write as _;
                let _ = write!(s, "{b:02x}");
            }
            s
        };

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

        let mut payload = String::new();
        let mut expected_lines = Vec::with_capacity(checkers.len() * pairs.len());
        for (label, wasm) in &checkers {
            let wasm_hex = hex(wasm);
            let module = parse_det_wasm(wasm).expect("parse checker");
            for pair in &pairs {
                let inp = pair.packed16().to_le_bytes();
                let run = eval_module_bytes(&module, &inp, CHECKER_FUEL);
                let expected_val = u32::from(pair.expected_equiv);
                assert_eq!(
                    run.outcome,
                    VmOutcome::Ok(Some(Val::I32(expected_val))),
                    "checker {label} disagreed on {}",
                    pair.name
                );
                expected_lines.push((
                    label.clone(),
                    pair.name.clone(),
                    format!("OK_I32 {expected_val} {}", run.fuel_used),
                ));
                use std::fmt::Write as _;
                let _ = writeln!(payload, "{wasm_hex} {} {CHECKER_FUEL}", hex(&inp));
            }
        }

        let mut child = Command::new(&cli)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("spawn conformance_cli");
        child
            .stdin
            .take()
            .expect("stdin")
            .write_all(payload.as_bytes())
            .expect("write payload");
        let output = child.wait_with_output().expect("wait conformance_cli");
        assert!(
            output.status.success(),
            "conformance_cli failed: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        let stdout = String::from_utf8(output.stdout).expect("utf8");
        let lean_lines: Vec<&str> = stdout.lines().collect();
        assert_eq!(lean_lines.len(), expected_lines.len());
        for ((label, pair_name, rust_line), lean_line) in expected_lines.iter().zip(lean_lines) {
            assert_eq!(
                rust_line, lean_line,
                "Lean vs Rust mismatch for checker {label} on {pair_name}"
            );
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
        use std::io::Write;
        use std::process::{Command, Stdio};

        let metatheory_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../metatheory");
        let cli = metatheory_dir.join(".lake/build/bin/conformance_cli");
        if !cli.is_file() {
            let mut path_env = std::env::var("PATH").unwrap_or_default();
            if let Ok(home) = std::env::var("HOME") {
                let elan = format!("{home}/.elan/bin");
                if !path_env.split(':').any(|p| p == elan) {
                    path_env = format!("{elan}:{path_env}");
                }
            }
            let out = Command::new("lake")
                .arg("build")
                .arg("conformance_cli")
                .current_dir(&metatheory_dir)
                .env("PATH", path_env)
                .output()
                .expect("build Lean conformance_cli");
            assert!(out.status.success());
        }

        let hex = |bytes: &[u8]| -> String {
            let mut s = String::with_capacity(bytes.len() * 2);
            for &b in bytes {
                use std::fmt::Write as _;
                let _ = write!(s, "{b:02x}");
            }
            s
        };

        let train = training_pairs();
        let held_out = held_out_pairs();
        let catalog = crate::mine_all_families(&train, &held_out).expect("mine all families");
        let mut pairs = train;
        pairs.extend(held_out);

        let mut payload = String::new();
        let mut expected_lines = Vec::with_capacity(catalog.candidates.len() * pairs.len());
        for cand in &catalog.candidates {
            let wasm_hex = hex(&cand.wasm);
            let module = parse_det_wasm(&cand.wasm).expect("parse mined checker");
            for pair in &pairs {
                let inp = pair.packed16().to_le_bytes();
                let run = eval_module_bytes(&module, &inp, CHECKER_FUEL);
                let expected_val = u32::from(pair.expected_equiv);
                assert_eq!(run.outcome, VmOutcome::Ok(Some(Val::I32(expected_val))));
                expected_lines.push((
                    cand.id.clone(),
                    pair.name.clone(),
                    format!("OK_I32 {expected_val} {}", run.fuel_used),
                ));
                use std::fmt::Write as _;
                let _ = writeln!(payload, "{wasm_hex} {} {CHECKER_FUEL}", hex(&inp));
            }
        }

        let mut child = Command::new(&cli)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("spawn conformance_cli");
        child
            .stdin
            .take()
            .expect("stdin")
            .write_all(payload.as_bytes())
            .expect("write payload");
        let output = child.wait_with_output().expect("wait conformance_cli");
        assert!(
            output.status.success(),
            "conformance_cli failed: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        let stdout = String::from_utf8(output.stdout).expect("utf8");
        let lean_lines: Vec<&str> = stdout.lines().collect();
        assert_eq!(lean_lines.len(), expected_lines.len());
        for ((label, pair_name, rust_line), lean_line) in expected_lines.iter().zip(lean_lines) {
            assert_eq!(
                rust_line, lean_line,
                "Lean vs Rust mismatch for mined checker {label} on {pair_name}"
            );
        }
    }
}
