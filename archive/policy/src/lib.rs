#![forbid(unsafe_code)]

pub mod domain;
pub mod horizon;
pub mod search;

pub use domain::{
    assert_disjoint_corpora, held_out_pairs, training_pairs, Op4, PairTask, Prog2, CHECKER_FUEL,
};
pub use horizon::{
    certify_and_admit_checker, evaluate_finite_horizon, holb_op_count,
    precheck_against_prepared, prepare_verification_domain, run_workload_stream_budgeted,
    switch_overhead_costs, CertContext, CheckerStack, CostBreakdown, HorizonArmResult,
    HorizonDecision, HorizonEvaluation, PreparedDomain, VerifiedChecker,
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
        assert_disjoint_corpora, certify_and_admit_checker, evaluate_checker_on_corpus,
        evaluate_finite_horizon, held_out_pairs, precheck_against_prepared,
        prepare_verification_domain, render_reject_all_source, render_train_overfitter_source,
        render_unsound_x0_only_source, search_best_challenger, switch_overhead_costs,
        training_pairs, CertContext, CheckerStack, HorizonDecision, Op4, Prog2, CHECKER_FUEL,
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

        let challenger = stack
            .try_promote(
                &mut core,
                &ctx,
                search.winner.label.clone(),
                search.winner.wasm.clone(),
                None,
            )
            .expect("promote verified challenger")
            .clone();
        assert_eq!(stack.fallbacks().len(), 1);
        assert_eq!(stack.fallbacks()[0].module_hash, v0.module_hash);

        for entry in core.entries() {
            assert_eq!(entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS, 0);
        }

        let (ref_len, ref_ops) = stack.last_refines_cost();
        let switch_upfront =
            switch_overhead_costs(search.total_search_fuel, &challenger, ref_len, ref_ops);
        assert!(switch_upfront.search_fuel > 0);
        assert!(switch_upfront.cert_prod_fuel > 0);
        assert!(switch_upfront.check_fuel > 0);
        assert!(switch_upfront.archive_fuel > 0);
        assert!(switch_upfront.install_fuel > 0);

        let h_tiny = 500_000u64;
        let tiny_held =
            evaluate_finite_horizon(&v0.wasm, &challenger.wasm, &held_out, h_tiny, switch_upfront)
                .expect("tiny held");
        assert_eq!(tiny_held.decision, HorizonDecision::ContinueIncumbent);
        assert_eq!(tiny_held.switch_now.useful_checked_results, 0);
        assert!(tiny_held.continue_incumbent.useful_checked_results > 0);

        let h_short = 1_450_000u64;
        let h_long = 4_000_000u64;

        let short_train =
            evaluate_finite_horizon(&v0.wasm, &challenger.wasm, &train, h_short, switch_upfront)
                .expect("short train");
        let short_held =
            evaluate_finite_horizon(&v0.wasm, &challenger.wasm, &held_out, h_short, switch_upfront)
                .expect("short held");
        assert_eq!(short_train.decision, HorizonDecision::ContinueIncumbent);
        assert_eq!(short_held.decision, HorizonDecision::ContinueIncumbent);
        assert!(
            short_train.continue_incumbent.useful_checked_results
                > short_train.switch_now.useful_checked_results
        );
        assert!(
            short_held.continue_incumbent.useful_checked_results
                > short_held.switch_now.useful_checked_results
        );

        let long_train =
            evaluate_finite_horizon(&v0.wasm, &challenger.wasm, &train, h_long, switch_upfront)
                .expect("long train");
        let long_held =
            evaluate_finite_horizon(&v0.wasm, &challenger.wasm, &held_out, h_long, switch_upfront)
                .expect("long held");
        assert_eq!(long_train.decision, HorizonDecision::Switch);
        assert_eq!(long_held.decision, HorizonDecision::Switch);
        assert!(
            long_train.switch_now.useful_checked_results
                > long_train.continue_incumbent.useful_checked_results
        );
        assert!(
            long_held.switch_now.useful_checked_results
                > long_held.continue_incumbent.useful_checked_results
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
            "H_short={}: train inc={} vs sw={} ({:?}) | held inc={} vs sw={} ({:?})",
            h_short,
            short_train.continue_incumbent.useful_checked_results,
            short_train.switch_now.useful_checked_results,
            short_train.decision,
            short_held.continue_incumbent.useful_checked_results,
            short_held.switch_now.useful_checked_results,
            short_held.decision,
        );
        println!(
            "H_long={}: train inc={} vs sw={} ({:?}) | held inc={} vs sw={} ({:?})",
            h_long,
            long_train.continue_incumbent.useful_checked_results,
            long_train.switch_now.useful_checked_results,
            long_train.decision,
            long_held.continue_incumbent.useful_checked_results,
            long_held.switch_now.useful_checked_results,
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
}
