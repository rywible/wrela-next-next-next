use std::collections::BTreeSet;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use archive_experiment::corpus::{
    assert_disjoint_corpora, held_out_tasks, training_tasks,
};
use archive_experiment::experiment::{
    admit_baseline_policy, admit_equational_checker, format_report, run_demo,
    run_experiment_in_core, PolicyStack, EVAL_BUDGET, MAX_PROPOSALS,
};
use archive_experiment::isa::{
    check_program_in_vm, compile_checker_wasm, compile_reject_all_wasm, eval_policy_in_vm,
    eval_program_in_vm, policy_preimages, Op4, Program, CHECKER_FUEL, POLICY_FUEL, PROG_FUEL,
};
use archive_experiment::search::{
    evaluate_tasks_budgeted, Proposal,
};
use archive_prelude::{admit_prelude, admit_truth_table_spec};
use holw_core::core::{Core, CoreError};
use holw_core::hol::{AxiomSet, HolError};
use holw_core::relation::{Relationship, ALLOWED_FOUNDATIONAL_AXIOMS};
use holw_sdk::detwasm::{eval_module_bytes, parse_det_wasm, Trap, Val, VmOutcome};
use holw_sdk::{
    prove_policy_surjective, prove_truth_table_implements, WasmBuilder,
};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn temp_cas(tag: &str) -> PathBuf {
    let n = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "archive_exp_test_{tag}_{}_{n}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    dir
}

#[test]
fn isa_wasm_and_checker_match_reference_semantics() {
    let checker = compile_checker_wasm();
    for op in Op4::ALL {
        let prog = Program(vec![op]);
        let wasm = prog.compile_wasm();
        let (table, _) = eval_program_in_vm(&wasm, PROG_FUEL).expect("eval single op");
        assert_eq!(table, prog.table_ref(), "mismatch on op {}", op.name());
        let (ok, _) = check_program_in_vm(&checker, &prog, &table, CHECKER_FUEL).unwrap();
        assert!(ok, "checker rejected valid op {}", op.name());
        let mut bad = table;
        bad[7] ^= 1;
        let (ok_bad, _) = check_program_in_vm(&checker, &prog, &bad, CHECKER_FUEL).unwrap();
        assert!(!ok_bad, "checker accepted bad table for op {}", op.name());
    }

    let policy_wasm = Program::identity().compile_policy_wasm();
    let policy_mod = parse_det_wasm(&policy_wasm).unwrap();
    let oob = eval_module_bytes(&policy_mod, &16u32.to_le_bytes(), POLICY_FUEL);
    assert_eq!(oob.outcome, VmOutcome::Trap(Trap::Unreachable));
}

#[test]
fn corpora_are_strictly_disjoint_and_include_genuine_depth3_held_out_tasks() {
    let train = training_tasks();
    let held_out = held_out_tasks();
    assert_eq!(train.len(), 12);
    assert_eq!(held_out.len(), 12);
    assert_disjoint_corpora(&train, &held_out).expect("disjoint corpora");

    let mut depth_le_2 = BTreeSet::new();
    depth_le_2.insert(Program::identity().table_ref());
    for a in Op4::ALL {
        depth_le_2.insert(Program(vec![a]).table_ref());
        for b in Op4::ALL {
            depth_le_2.insert(Program(vec![a, b]).table_ref());
        }
    }

    let strictly_depth3: Vec<_> = held_out
        .iter()
        .filter(|t| !depth_le_2.contains(&t.table))
        .map(|t| t.name.as_str())
        .collect();
    assert!(
        !strictly_depth3.is_empty(),
        "expected at least one held-out task unreachable at depth <= 2"
    );
    assert!(
        strictly_depth3.contains(&"lo inc dbl"),
        "expected 'lo inc dbl' to be strictly depth 3, got {:?}",
        strictly_depth3
    );
}

#[test]
fn full_experiment_multi_gen_promotions_warm_reuse_determinism_and_replay() {
    let dir_a = temp_cas("det_a");
    let dir_b = temp_cas("det_b");

    let rep_a = run_demo(&dir_a).expect("demo run A");
    let rep_b = run_demo(&dir_b).expect("demo run B");

    assert!(
        rep_a.generations.len() >= 3,
        "expected at least 2 automated promotions, got {} gens",
        rep_a.generations.len()
    );
    assert!(rep_a.fallback_count >= 2);
    assert_eq!(rep_a.reject_all_train_solved, 0);

    for pair in rep_a.generations.windows(2) {
        assert!(
            pair[1].train.is_strictly_better_than(&pair[0].train),
            "gen {} did not strictly beat gen {}",
            pair[1].generation,
            pair[0].generation
        );
    }

    let first = rep_a.generations.first().unwrap();
    let last = rep_a.generations.last().unwrap();
    assert!(last.train.solved > first.train.solved);
    assert!(last.held_out_cold.solved > first.held_out_cold.solved);
    assert!(
        last.held_out_warm.solved > last.held_out_cold.solved,
        "expected warm held-out ({}) > cold held-out ({}) under equal budget",
        last.held_out_warm.solved,
        last.held_out_cold.solved
    );
    assert!(
        last.held_out_warm.fuel.archive_fuel > last.held_out_cold.fuel.archive_fuel,
        "warm run must charge archive_fuel for loading verified seeds"
    );
    assert!(
        last.held_out_warm
            .hits
            .iter()
            .any(|h| h.task_name == "lo inc dbl" && h.program.0.len() == 3),
        "expected warm run to solve strictly depth-3 held-out task 'lo inc dbl'"
    );
    assert!(
        !last
            .held_out_cold
            .hits
            .iter()
            .any(|h| h.task_name == "lo inc dbl"),
        "cold run must not solve strictly depth-3 held-out task 'lo inc dbl'"
    );

    for g in &rep_a.generations {
        assert!(g.train.fuel.total() <= EVAL_BUDGET);
        assert!(g.held_out_cold.fuel.total() <= EVAL_BUDGET);
        assert!(g.held_out_warm.fuel.total() <= EVAL_BUDGET);
        assert!(g.train.fuel.install_fuel > 0);
        assert_eq!(g.meta_total_fuel(), g.meta_search_fuel + g.meta_eval_fuel);
        if g.meta_candidates_tried > 0 {
            assert!(
                g.meta_eval_fuel > 0,
                "gen {} tried {} meta candidates but recorded zero meta_eval_fuel",
                g.generation,
                g.meta_candidates_tried
            );
        }
    }
    assert!(
        rep_a
            .generations
            .iter()
            .any(|g| g.meta_candidates_tried > 0 && g.meta_eval_fuel > 0),
        "expected at least one generation with nonzero meta_eval_fuel"
    );

    let ledger_a = fs::read(dir_a.join("ledger.jsonl")).expect("read ledger A");
    let ledger_b = fs::read(dir_b.join("ledger.jsonl")).expect("read ledger B");
    assert_eq!(ledger_a, ledger_b, "ledger.jsonl must be byte-for-byte identical");
    assert_eq!(rep_a.ledger_entries, rep_b.ledger_entries);

    let replayed = Core::replay(&dir_a).expect("clean-slate replay");
    assert_eq!(replayed.entries().len(), rep_a.ledger_entries);
    for entry in replayed.entries() {
        assert_eq!(
            entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS,
            0,
            "forbidden axiom bit in entry {}",
            entry.entry_id
        );
    }

    let scores = replayed.scores().expect("read scores");
    assert!(scores.iter().any(|s| s.split == "train"));
    assert!(scores.iter().any(|s| s.split == "held_out_cold"));
    assert!(scores.iter().any(|s| s.split == "held_out_warm"));
    let meta_scores: Vec<_> = scores.iter().filter(|s| s.split == "meta_search").collect();
    assert_eq!(meta_scores.len(), rep_a.generations.len());
    for (ms, g) in meta_scores.iter().zip(&rep_a.generations) {
        assert_eq!(ms.search_fuel, g.meta_total_fuel());
        assert!(
            ms.note
                .contains(&format!("meta_eval_fuel={}", g.meta_eval_fuel)),
            "meta_search score note missing meta_eval_fuel: {}",
            ms.note
        );
        if g.meta_candidates_tried > 0 {
            assert!(ms.search_fuel > g.meta_search_fuel);
        }
    }

    let activations = archive_policy::verify_activation_audit_log(&replayed)
        .expect("clean-slate replay must verify every policy activation from genesis");
    assert_eq!(activations.len(), rep_a.fallback_count);
    assert!(activations.len() >= 2);
    for (idx, act) in activations.iter().enumerate() {
        assert_eq!(act.kind_tag, "policy_self_upgrade");
        assert!(act.install_now_value > act.continue_current_value);
        assert!(act.check_overhead_fuel > 0);
        assert!(
            act.check_overhead_fuel * 100 < act.remaining_horizon,
            "policy switch check overhead must stay under 1% of horizon"
        );
        assert!(act.migration_thm_hash.is_some());
        assert!(act.refines_thm_hash.is_some());
        assert_eq!(act.prev_policy_hash, rep_a.generations[idx].policy_hash);
        assert_eq!(act.new_policy_hash, rep_a.generations[idx + 1].policy_hash);
    }

    let report_txt = format_report(&rep_a);
    assert!(report_txt.contains("zero fixture axioms"));
    assert!(report_txt.contains("meta_search_fuel="));
    assert!(report_txt.contains("meta_eval_fuel="));
    assert!(report_txt.contains("meta_total_fuel="));

    let _ = fs::remove_dir_all(&dir_a);
    let _ = fs::remove_dir_all(&dir_b);
}

#[test]
fn negative_control_1_forged_output_hint_rejected_by_checker_and_core() {
    let mut core = Core::in_memory();
    let prelude = admit_prelude(&mut core).unwrap();
    let (checker_wasm, _, _) = admit_equational_checker(&mut core, &prelude).unwrap();
    let baseline = admit_baseline_policy(&mut core, &prelude).unwrap();

    let target_prog = Program::parse("lo inc").unwrap();
    let target_table = target_prog.table_ref();
    let spec_hash = admit_truth_table_spec(&mut core, &prelude, &target_table).unwrap();

    let wrong_prog = Program::identity();
    let wrong_wasm = wrong_prog.compile_wasm();
    let wrong_hash = core.put_wasm(&wrong_wasm).unwrap();
    let forged_prop = Proposal {
        program: wrong_prog,
        hint_table: target_table,
        wasm: wrong_wasm,
    };

    let task = archive_experiment::corpus::TaskSpec {
        name: "lo inc".to_owned(),
        table: target_table,
    };
    let eval = evaluate_tasks_budgeted(
        &baseline.wasm,
        &checker_wasm,
        &prelude.refs,
        &[task],
        &[spec_hash],
        &[],
        EVAL_BUDGET,
        MAX_PROPOSALS,
        0,
        Some(vec![forged_prop]),
    )
    .unwrap();
    assert_eq!(eval.solved, 0, "checker must reject forged output hint");

    let bad_holb =
        prove_truth_table_implements(&prelude.refs, spec_hash, wrong_hash, &target_table, PROG_FUEL)
            .unwrap();
    let admit_res = core.admit(
        &bad_holb,
        Relationship::Implements {
            spec_hash,
            module_hash: wrong_hash,
        },
    );
    assert!(matches!(admit_res, Err(CoreError::Hol(HolError::TermMismatch))));
}

#[test]
fn negative_control_2_non_surjective_policy_rejected_by_core() {
    let mut core = Core::in_memory();
    let prelude = admit_prelude(&mut core).unwrap();

    let mut wb = WasmBuilder::new();
    wb.local_get(0)
        .i32_const(16)
        .i32_ge_u()
        .if_void()
        .unreachable()
        .end()
        .local_get(0)
        .i32_const(15)
        .i32_eq()
        .if_i32()
        .i32_const(0)
        .else_()
        .local_get(0)
        .end();
    let bad_policy_wasm = wb.finish_verified().unwrap();
    let (order, _) = eval_policy_in_vm(&bad_policy_wasm, POLICY_FUEL).unwrap();
    assert!(
        policy_preimages(&order).is_none(),
        "dropped opcode 15 must fail surjectivity"
    );

    let bad_hash = core.put_wasm(&bad_policy_wasm).unwrap();
    let forged_preimages: [u32; 16] = std::array::from_fn(|i| i as u32);
    let bad_holb = prove_policy_surjective(
        &prelude.refs,
        prelude.policy_surjective_spec,
        bad_hash,
        &forged_preimages,
        POLICY_FUEL,
    )
    .unwrap();
    let res = core.admit(
        &bad_holb,
        Relationship::Implements {
            spec_hash: prelude.policy_surjective_spec,
            module_hash: bad_hash,
        },
    );
    assert!(matches!(res, Err(CoreError::Hol(HolError::TermMismatch))));
}

#[test]
fn negative_control_3_reject_all_checker_has_zero_coverage_and_never_promoted() {
    let mut core = Core::in_memory();
    let prelude = admit_prelude(&mut core).unwrap();
    let (good_checker, _, chk_spec) = admit_equational_checker(&mut core, &prelude).unwrap();
    let reject_all = compile_reject_all_wasm();
    let reject_hash = core.put_wasm(&reject_all).unwrap();

    let reject_mod = parse_det_wasm(&reject_all).unwrap();
    for x in 0..16u32 {
        let r = eval_module_bytes(&reject_mod, &x.to_le_bytes(), CHECKER_FUEL);
        assert_eq!(r.outcome, VmOutcome::Ok(Some(Val::I32(0))));
    }

    let cases = archive_experiment::isa::checker_agreement_cases();
    let bad_chk_holb = holw_sdk::prove_sound_checker(
        &prelude.refs,
        chk_spec,
        reject_hash,
        &cases,
        CHECKER_FUEL,
    )
    .unwrap();
    assert!(matches!(
        core.admit(
            &bad_chk_holb,
            Relationship::SoundChecker {
                checker_hash: reject_hash,
                spec_hash: chk_spec,
            }
        ),
        Err(CoreError::Hol(HolError::TermMismatch))
    ));

    let train = training_tasks();
    let spec_hashes: Vec<_> = train
        .iter()
        .map(|t| admit_truth_table_spec(&mut core, &prelude, &t.table).unwrap())
        .collect();
    let xor8_wasm = Program::parse("xor8").unwrap().compile_policy_wasm();

    let good_eval = evaluate_tasks_budgeted(
        &xor8_wasm,
        &good_checker,
        &prelude.refs,
        &train,
        &spec_hashes,
        &[],
        EVAL_BUDGET,
        MAX_PROPOSALS,
        0,
        None,
    )
    .unwrap();
    let reject_eval = evaluate_tasks_budgeted(
        &xor8_wasm,
        &reject_all,
        &prelude.refs,
        &train,
        &spec_hashes,
        &[],
        EVAL_BUDGET,
        MAX_PROPOSALS,
        0,
        None,
    )
    .unwrap();

    assert_eq!(reject_eval.solved, 0);
    assert!(good_eval.solved >= 12);
    assert!(!reject_eval.is_strictly_better_than(&good_eval));
}

#[test]
fn negative_control_4_overspending_searcher_capped_cleanly() {
    let mut core = Core::in_memory();
    let prelude = admit_prelude(&mut core).unwrap();
    let (checker_wasm, _, _) = admit_equational_checker(&mut core, &prelude).unwrap();
    let baseline = admit_baseline_policy(&mut core, &prelude).unwrap();
    let train = training_tasks();
    let spec_hashes: Vec<_> = train
        .iter()
        .map(|t| admit_truth_table_spec(&mut core, &prelude, &t.table).unwrap())
        .collect();

    let mut overspend_proposals = Vec::with_capacity(500);
    for i in 0..500usize {
        let p = Program(vec![Op4::ALL[i % 16], Op4::ALL[(i / 16) % 16]]);
        let wasm = p.compile_wasm();
        let table = p.table_ref();
        overspend_proposals.push(Proposal {
            program: p,
            hint_table: table,
            wasm,
        });
    }

    let tight_budget = 1_500u64;
    let eval = evaluate_tasks_budgeted(
        &baseline.wasm,
        &checker_wasm,
        &prelude.refs,
        &train,
        &spec_hashes,
        &[],
        tight_budget,
        500,
        0,
        Some(overspend_proposals),
    )
    .unwrap();

    assert!(eval.budget_exhausted);
    assert!(
        eval.fuel.total() <= tight_budget,
        "overspending searcher exceeded budget: {} > {}",
        eval.fuel.total(),
        tight_budget
    );
    assert!(eval.proposals_checked < 50);
}

#[test]
fn negative_control_5_incumbent_fallback_preserved_on_failed_promotion() {
    let mut core = Core::in_memory();
    let prelude = admit_prelude(&mut core).unwrap();
    let (checker_wasm, _, _) = admit_equational_checker(&mut core, &prelude).unwrap();
    let baseline = admit_baseline_policy(&mut core, &prelude).unwrap();
    let baseline_hash = baseline.module_hash;
    let mut stack = PolicyStack::new(baseline);

    let bad_prog = Program::parse("dbl").unwrap();
    let bad_wasm = bad_prog.compile_policy_wasm();
    assert!(stack
        .try_promote(&mut core, &prelude, bad_prog, bad_wasm, None)
        .is_err());
    assert_eq!(stack.active().module_hash, baseline_hash);
    assert!(stack.fallbacks().is_empty());

    let good_prog = Program::parse("xor8").unwrap();
    let good_wasm = good_prog.compile_policy_wasm();
    assert!(stack
        .try_promote(
            &mut core,
            &prelude,
            good_prog.clone(),
            good_wasm.clone(),
            Some(b"NOT_A_VALID_HOLB".to_vec()),
        )
        .is_err());
    assert_eq!(stack.active().module_hash, baseline_hash);
    assert!(stack.fallbacks().is_empty());

    let train = training_tasks();
    let spec_hashes: Vec<_> = train
        .iter()
        .map(|t| admit_truth_table_spec(&mut core, &prelude, &t.table).unwrap())
        .collect();
    let eval = evaluate_tasks_budgeted(
        &stack.active().wasm,
        &checker_wasm,
        &prelude.refs,
        &train,
        &spec_hashes,
        &[],
        EVAL_BUDGET,
        MAX_PROPOSALS,
        0,
        None,
    )
    .unwrap();
    assert!(eval.solved > 0);

    stack
        .try_promote(&mut core, &prelude, good_prog, good_wasm, None)
        .expect("valid promotion");
    assert_eq!(stack.fallbacks().len(), 1);
    assert_eq!(stack.fallbacks()[0].module_hash, baseline_hash);
    assert_eq!(stack.activator().active_policy_hash(), stack.active().module_hash);
    assert_eq!(stack.activations().len(), 1);
}

#[test]
fn negative_control_6_tampered_wasm_and_injected_axiom_fail_replay() {
    let dir = temp_cas("tamper");
    let _rep = run_demo(&dir).expect("demo run");
    assert!(Core::replay(&dir).is_ok());

    let dir_wasm = temp_cas("tamper_wasm");
    copy_dir(&dir, &dir_wasm);
    let wasm_file = fs::read_dir(dir_wasm.join("blobs"))
        .unwrap()
        .filter_map(|e| e.ok())
        .map(|e| e.path())
        .find(|p| p.extension().and_then(|s| s.to_str()) == Some("wasm"))
        .expect("at least one wasm blob");
    let mut bytes = fs::read(&wasm_file).unwrap();
    let last = bytes.len() - 1;
    bytes[last] ^= 0xff;
    fs::write(&wasm_file, &bytes).unwrap();
    assert!(
        Core::replay(&dir_wasm).is_err(),
        "tampered .wasm blob must fail replay"
    );

    let dir_ax = temp_cas("tamper_axiom");
    copy_dir(&dir, &dir_ax);
    let ledger_path = dir_ax.join("ledger.jsonl");
    let ledger = fs::read_to_string(&ledger_path).unwrap();
    let forbidden_bit = 1u32 << 6;
    assert_eq!(forbidden_bit & ALLOWED_FOUNDATIONAL_AXIOMS, 0);
    let tampered = ledger.replacen(
        r#""used_axioms":0"#,
        &format!(r#""used_axioms":{forbidden_bit}"#),
        1,
    );
    assert_ne!(tampered, ledger);
    fs::write(&ledger_path, tampered).unwrap();
    let replay_res = Core::replay(&dir_ax);
    assert!(
        matches!(replay_res, Err(CoreError::ForbiddenAxiomMask(m)) if m == forbidden_bit),
        "expected ForbiddenAxiomMask({forbidden_bit}), got {:?}",
        replay_res.err()
    );

    let _ = fs::remove_dir_all(&dir);
    let _ = fs::remove_dir_all(&dir_wasm);
    let _ = fs::remove_dir_all(&dir_ax);
}

#[test]
fn in_memory_experiment_uses_only_foundational_axioms() {
    let mut core = Core::in_memory();
    let rep = run_experiment_in_core(&mut core).expect("in-memory run");
    assert!(rep.generations.len() >= 3);
    let mut saw_empty = false;
    let mut saw_wasm_refl = false;
    let mut saw_small_step = false;
    for e in core.entries() {
        assert_eq!(e.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS, 0);
        if e.used_axioms == AxiomSet::EMPTY.0 {
            saw_empty = true;
        }
        if (e.used_axioms & AxiomSet::WASM_EVAL_REFL.0) != 0 {
            saw_wasm_refl = true;
        }
        if (e.used_axioms & AxiomSet::WASM_SMALL_STEP.0) != 0 {
            saw_small_step = true;
        }
    }
    assert!(saw_empty && saw_wasm_refl && saw_small_step);
}

fn copy_dir(src: &PathBuf, dst: &PathBuf) {
    fs::create_dir_all(dst).unwrap();
    for entry in fs::read_dir(src).unwrap() {
        let entry = entry.unwrap();
        let src_p = entry.path();
        let dst_p = dst.join(entry.file_name());
        if src_p.is_dir() {
            copy_dir(&src_p, &dst_p);
        } else {
            fs::copy(&src_p, &dst_p).unwrap();
        }
    }
}
