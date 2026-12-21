#![forbid(unsafe_code)]

use std::fs;
use std::path::PathBuf;
use std::time::{SystemTime, UNIX_EPOCH};

use archive_discovery::{
    benchmark_certified_vs_brute_force, find_separating_collision, mask_xor_bv8_tables,
    pr29_target_equivalence_suite, quad_poly_mod32_tables, run_certified_decider_discovery,
    xor_affine_bv8_parity_tables, DeciderTargetExprPair,
};
use archive_provers::deciders::{
    build_certified_decision_procedures, decide_mask_xor_bv8_untrusted,
    decide_quad_poly_mod32_untrusted, decide_xor_affine_bv8_untrusted,
    emit_quad_poly_mod32_checker_wasm, emit_uncertified_always_one_checker_wasm,
    pack_quad_z32_pair, prove_bv8_equiv_brute_force, prove_mask_xor_bv8_equiv_certified,
    prove_mask_xor_bv8_membership_holb, prove_quad_poly_mod32_equiv_brute_force,
    prove_quad_poly_mod32_equiv_certified, prove_quad_poly_mod32_membership_holb,
    prove_xor_affine_bv8_equiv_certified, prove_xor_affine_bv8_membership_holb,
    run_fragment_checker_wasm, verify_certified_procedure_in_core,
    verify_wasm_checker_claim_strict, Bv8Expr, CertifiedDecisionProcedure, DeciderError,
    FragmentKind, QuadZ32Expr, WasmCheckerVerdictRequest,
};
use archive_theories::deciders::{admit_decider_theories, BV8_BASIS_VALUES, QUAD_Z32_PROBES};
use holw_core::core::Core;
use holw_core::relation::ALLOWED_FOUNDATIONAL_AXIOMS;
use holw_sdk::detwasm::{Val, VmOutcome};

fn temp_cas_dir(tag: &str) -> PathBuf {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .expect("system time")
        .as_nanos();
    let dir = std::env::temp_dir().join(format!(
        "wrela_pr29_{tag}_{}_{nanos}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    dir
}

#[test]
fn pr29_discovers_certifies_applies_and_replays_from_genesis() {
    let cas_dir = temp_cas_dir("positive_replay");
    let mut core = Core::open(&cas_dir).expect("open fresh CAS");

    // First run: discover bases, admit soundness theorems, certify procedures, prove all 8 targets
    let report = run_certified_decider_discovery(&mut core).expect("run discovery pipeline");

    assert_eq!(report.discovered_bases.len(), 3);
    assert_eq!(report.certified_procedures.len(), 3);
    assert_eq!(report.proved_targets.len(), 8);
    assert!(report.ledger_entries_after > report.ledger_entries_before);

    // Verify all 3 discovered separating bases are exact and inclusion-minimal
    assert_eq!(
        report.discovered_bases[0].fragment,
        FragmentKind::XorAffineBv8
    );
    assert_eq!(
        report.discovered_bases[0].discovered_probes,
        vec![0, 1, 2, 4, 8, 16, 32, 64, 128]
    );
    assert_eq!(report.discovered_bases[0].subset_falsifications, 9);
    assert!(report.discovered_bases[0].matches_certified_soundness_probes);

    assert_eq!(
        report.discovered_bases[1].fragment,
        FragmentKind::QuadPolyMod32
    );
    assert_eq!(report.discovered_bases[1].discovered_probes, vec![0, 1, 2]);
    assert_eq!(report.discovered_bases[1].subset_falsifications, 3);
    assert!(report.discovered_bases[1].matches_certified_soundness_probes);

    assert_eq!(
        report.discovered_bases[2].fragment,
        FragmentKind::MaskXorBv8
    );
    assert_eq!(report.discovered_bases[2].discovered_probes, vec![0, 255]);
    assert_eq!(report.discovered_bases[2].subset_falsifications, 2);
    assert!(report.discovered_bases[2].matches_certified_soundness_probes);

    // Verify every proved target matches the exact bit-identical brute-force thm_hash
    let suite = pr29_target_equivalence_suite();
    for (spec, proved) in suite.iter().zip(report.proved_targets.iter()) {
        assert_eq!(spec.name, proved.name);
        assert!(proved.wasm_checker_verdict);
        assert!(!proved.reused_existing);
        let bf = match (&spec.fragment, &spec.pair) {
            (
                FragmentKind::XorAffineBv8 | FragmentKind::MaskXorBv8,
                DeciderTargetExprPair::Bv8 { lhs, rhs },
            ) => prove_bv8_equiv_brute_force(&report.theory_hashes.bv8, lhs, rhs)
                .expect("brute force bv8"),
            (FragmentKind::QuadPolyMod32, DeciderTargetExprPair::QuadZ32 { lhs, rhs }) => {
                prove_quad_poly_mod32_equiv_brute_force(&report.theory_hashes.quad_z32, lhs, rhs)
                    .expect("brute force z32")
            }
            _ => unreachable!(),
        };
        assert_eq!(
            proved.thm_hash, bf.expected_thm_hash,
            "certified and brute-force thm_hash must be bit-identical for {}",
            spec.name
        );
        assert!(
            bf.proof_op_count >= proved.certified_proof_ops * 2,
            "target `{}` must beat brute-force ProofOps by >=2x (cert={}, bf={})",
            spec.name,
            proved.certified_proof_ops,
            bf.proof_op_count
        );
    }

    // Second run on the same Core must be completely idempotent
    let report2 = run_certified_decider_discovery(&mut core).expect("idempotent second run");
    assert_eq!(report2.ledger_entries_before, report2.ledger_entries_after);
    assert!(report2.proved_targets.iter().all(|t| t.reused_existing));

    // Clean-slate replay from genesis via Core::replay (independent of archive/discovery!)
    let replayed = Core::replay(&cas_dir).expect("Core::replay from genesis must succeed");
    assert_eq!(replayed.entries().len(), core.entries().len());

    // Verify EVERY soundness theorem and EVERY proved target theorem in the replayed kernel
    // has zero open hypotheses and ONLY foundational axioms.
    for proc in &report.certified_procedures {
        let thm = replayed
            .kernel()
            .get_thm(&proc.soundness_thm_hash)
            .expect("soundness thm present after replay");
        assert!(thm.hyps.is_empty());
        assert_eq!(thm.used_axioms.0 & !ALLOWED_FOUNDATIONAL_AXIOMS, 0);
        if let Some(canon_h) = proc.canonical_normalizer_thm_hash {
            let c_thm = replayed
                .kernel()
                .get_thm(&canon_h)
                .expect("canon normalizer thm present after replay");
            assert!(c_thm.hyps.is_empty());
            assert_eq!(c_thm.used_axioms.0 & !ALLOWED_FOUNDATIONAL_AXIOMS, 0);
        }
    }
    for proved in &report.proved_targets {
        let entry = replayed
            .by_thm(&proved.thm_hash)
            .expect("target equivalence admitted in replayed ledger");
        assert_eq!(entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS, 0);
        assert!(
            entry.used_thms.contains(&proved.cited_soundness_thm),
            "target `{}` must cite its Core-admitted soundness theorem via RefThm",
            proved.name
        );
        let thm = replayed
            .kernel()
            .get_thm(&proved.thm_hash)
            .expect("target thm in replayed kernel");
        assert!(thm.hyps.is_empty());
        assert_eq!(thm.used_axioms.0 & !ALLOWED_FOUNDATIONAL_AXIOMS, 0);
    }

    let _ = fs::remove_dir_all(&cas_dir);
}

#[test]
fn pr29_negative_control_1_out_of_fragment_impostor_rejected() {
    let mut core = Core::in_memory();
    let h = admit_decider_theories(&mut core).expect("admit decider theories");
    let procs = build_certified_decision_procedures(&core, &h).expect("build procs");
    let f1_proc = &procs[0];
    let f2_proc = &procs[1];
    let f3_proc = &procs[2];
    let entries_before = core.entries().len();

    // 1A. Fragment 1 (`xor_affine_bv8`): indicator impostor `(x == 3)` vs `0`
    // Agrees on ALL 9 basis probes `{0, 1, 2, 4, 8, 16, 32, 64, 128}`, differs at `x = 3`!
    let imp_bv8 = Bv8Expr::eq_const(3);
    let zero_bv8 = Bv8Expr::constant(0);
    for &probe in &BV8_BASIS_VALUES {
        assert_eq!(
            imp_bv8.eval(probe),
            zero_bv8.eval(probe),
            "impostor (x == 3) agrees with 0 on basis probe {probe}"
        );
    }
    assert_ne!(imp_bv8.eval(3), zero_bv8.eval(3));

    assert!(matches!(
        decide_xor_affine_bv8_untrusted(&imp_bv8, &zero_bv8),
        Err(DeciderError::OutOfFragment {
            fragment: FragmentKind::XorAffineBv8,
            ..
        })
    ));
    assert!(matches!(
        prove_xor_affine_bv8_membership_holb(&h.bv8, &imp_bv8),
        Err(DeciderError::OutOfFragment {
            fragment: FragmentKind::XorAffineBv8,
            ..
        })
    ));
    assert!(matches!(
        prove_xor_affine_bv8_equiv_certified(&core, &h.bv8, f1_proc, &imp_bv8, &zero_bv8),
        Err(DeciderError::OutOfFragment {
            fragment: FragmentKind::XorAffineBv8,
            ..
        })
    ));

    // Formal HOL-W refutation `⊢ ¬ IN_XOR_AFFINE_BV8 (\x. BV8_EQ_CONST 3 x)` is admitted in Core!
    let refut_thm = core
        .kernel()
        .get_thm(&h.bv8.impostor_eq3_not_xor_affine)
        .expect("impostor refutation theorem admitted");
    assert!(refut_thm.hyps.is_empty());
    assert_eq!(refut_thm.used_axioms.0 & !ALLOWED_FOUNDATIONAL_AXIOMS, 0);

    // 1B. Fragment 2 (`quad_poly_mod32`): indicator impostor `(x == 5)` vs `0`
    // Agrees on ALL 3 probes `{0, 1, 2}`, differs at `x = 5`!
    let imp_z32 = QuadZ32Expr::eq_const(5);
    let zero_z32 = QuadZ32Expr::constant(0);
    for &probe in &QUAD_Z32_PROBES {
        assert_eq!(
            imp_z32.eval(probe),
            zero_z32.eval(probe),
            "impostor (x == 5) agrees with 0 on probe {probe}"
        );
    }
    assert_ne!(imp_z32.eval(5), zero_z32.eval(5));

    assert!(matches!(
        decide_quad_poly_mod32_untrusted(&imp_z32, &zero_z32),
        Err(DeciderError::OutOfFragment {
            fragment: FragmentKind::QuadPolyMod32,
            ..
        })
    ));
    assert!(matches!(
        prove_quad_poly_mod32_membership_holb(&h.quad_z32, &imp_z32),
        Err(DeciderError::OutOfFragment {
            fragment: FragmentKind::QuadPolyMod32,
            ..
        })
    ));
    assert!(matches!(
        prove_quad_poly_mod32_equiv_certified(&core, &h.quad_z32, f2_proc, &imp_z32, &zero_z32),
        Err(DeciderError::OutOfFragment {
            fragment: FragmentKind::QuadPolyMod32,
            ..
        })
    ));

    // Also test degree-3 polynomial impostor `x * (x - 1) * (x - 2)` vs `0`:
    // vanishes on ALL 3 probes `{0, 1, 2}`, equals `6 != 0` at `x = 3`!
    let cubic_imp = QuadZ32Expr::mul(
        QuadZ32Expr::mul(
            QuadZ32Expr::var(),
            QuadZ32Expr::sub(QuadZ32Expr::var(), QuadZ32Expr::constant(1)),
        ),
        QuadZ32Expr::sub(QuadZ32Expr::var(), QuadZ32Expr::constant(2)),
    );
    for &probe in &QUAD_Z32_PROBES {
        assert_eq!(cubic_imp.eval(probe), 0);
    }
    assert_eq!(cubic_imp.eval(3), 6);
    assert!(matches!(
        prove_quad_poly_mod32_equiv_certified(&core, &h.quad_z32, f2_proc, &cubic_imp, &zero_z32),
        Err(DeciderError::OutOfFragment {
            fragment: FragmentKind::QuadPolyMod32,
            ..
        })
    ));

    // 1C. Fragment 3 (`mask_xor_bv8`): indicator `(x == 3)` vs `0` agrees on `{0, 255}`
    assert_eq!(imp_bv8.eval(0), 0);
    assert_eq!(imp_bv8.eval(255), 0);
    assert!(matches!(
        decide_mask_xor_bv8_untrusted(&imp_bv8, &zero_bv8),
        Err(DeciderError::OutOfFragment {
            fragment: FragmentKind::MaskXorBv8,
            ..
        })
    ));
    assert!(matches!(
        prove_mask_xor_bv8_membership_holb(&h.bv8, &imp_bv8),
        Err(DeciderError::OutOfFragment {
            fragment: FragmentKind::MaskXorBv8,
            ..
        })
    ));
    assert!(matches!(
        prove_mask_xor_bv8_equiv_certified(&core, &h.bv8, f3_proc, &imp_bv8, &zero_bv8),
        Err(DeciderError::OutOfFragment {
            fragment: FragmentKind::MaskXorBv8,
            ..
        })
    ));

    // Zero ledger mutation across all out-of-fragment impostor rejections
    assert_eq!(core.entries().len(), entries_before);
}

#[test]
fn pr29_negative_control_2_undersized_separating_set_rejected() {
    let mut core = Core::in_memory();
    let h = admit_decider_theories(&mut core).expect("admit decider theories");
    let procs = build_certified_decision_procedures(&core, &h).expect("build procs");
    let entries_before = core.entries().len();

    // 2A. Fragment 1 (`xor_affine_bv8`): omit basis vector `e_3 = 8` (8 probes instead of 9)
    let f1_tables = xor_affine_bv8_parity_tables();
    let f1_no_e3 = vec![0, 1, 2, 4, 16, 32, 64, 128];
    let (ci, cj) = find_separating_collision(&f1_tables, &f1_no_e3)
        .expect("omitting e_3=8 must produce a colliding XOR-affine pair");
    assert_ne!(f1_tables[ci][8], f1_tables[cj][8]);

    let mut bad_f1 = procs[0].clone();
    bad_f1.separating_probes = f1_no_e3;
    assert!(matches!(
        verify_certified_procedure_in_core(&core, &bad_f1),
        Err(DeciderError::UndersizedSeparatingSet {
            fragment: FragmentKind::XorAffineBv8,
            ..
        })
    ));
    assert!(matches!(
        prove_xor_affine_bv8_equiv_certified(
            &core,
            &h.bv8,
            &bad_f1,
            &Bv8Expr::var(),
            &Bv8Expr::var(),
        ),
        Err(DeciderError::UndersizedSeparatingSet {
            fragment: FragmentKind::XorAffineBv8,
            ..
        })
    ));

    // Formal HOL-W refutation `⊢ ¬ (∀ p q. ... AGREES_XOR_UNDERSIZED_NO_E3 p q ==> EQUIV_BV8 p q)`!
    let refut_u = core
        .kernel()
        .get_thm(&h.bv8.undersized_no_e3_not_sound)
        .expect("undersized refutation theorem admitted");
    assert!(refut_u.hyps.is_empty());
    assert_eq!(refut_u.used_axioms.0 & !ALLOWED_FOUNDATIONAL_AXIOMS, 0);

    // 2B. Fragment 2 (`quad_poly_mod32`): 2 probes `[0, 1]` (omitting `2`)
    let f2_tables = quad_poly_mod32_tables();
    let f2_undersized = vec![0, 1];
    let (qi, qj) = find_separating_collision(&f2_tables, &f2_undersized)
        .expect("2 probes [0, 1] must collide on degree-2 polynomials mod 32");
    assert_ne!(f2_tables[qi][2], f2_tables[qj][2]);

    // Explicit concrete quadratic colliding pair `x*(x - 1)` vs `0`
    let x_x_minus_1 = QuadZ32Expr::mul(
        QuadZ32Expr::var(),
        QuadZ32Expr::sub(QuadZ32Expr::var(), QuadZ32Expr::constant(1)),
    );
    assert_eq!(x_x_minus_1.eval(0), 0);
    assert_eq!(x_x_minus_1.eval(1), 0);
    assert_eq!(x_x_minus_1.eval(2), 2);

    let mut bad_f2 = procs[1].clone();
    bad_f2.separating_probes = f2_undersized;
    assert!(matches!(
        verify_certified_procedure_in_core(&core, &bad_f2),
        Err(DeciderError::UndersizedSeparatingSet {
            fragment: FragmentKind::QuadPolyMod32,
            ..
        })
    ));
    assert!(matches!(
        prove_quad_poly_mod32_equiv_certified(
            &core,
            &h.quad_z32,
            &bad_f2,
            &QuadZ32Expr::var(),
            &QuadZ32Expr::var(),
        ),
        Err(DeciderError::UndersizedSeparatingSet {
            fragment: FragmentKind::QuadPolyMod32,
            ..
        })
    ));

    // 2C. Fragment 3 (`mask_xor_bv8`): 1 probe `[0]` (omitting `255`)
    let f3_tables = mask_xor_bv8_tables();
    let f3_undersized = vec![0];
    let (mi, mj) = find_separating_collision(&f3_tables, &f3_undersized)
        .expect("1 probe [0] must collide on mask-XOR maps");
    assert_ne!(f3_tables[mi][255], f3_tables[mj][255]);

    let mut bad_f3 = procs[2].clone();
    bad_f3.separating_probes = f3_undersized;
    assert!(matches!(
        verify_certified_procedure_in_core(&core, &bad_f3),
        Err(DeciderError::UndersizedSeparatingSet {
            fragment: FragmentKind::MaskXorBv8,
            ..
        })
    ));
    assert!(matches!(
        prove_mask_xor_bv8_equiv_certified(
            &core,
            &h.bv8,
            &bad_f3,
            &Bv8Expr::var(),
            &Bv8Expr::var(),
        ),
        Err(DeciderError::UndersizedSeparatingSet {
            fragment: FragmentKind::MaskXorBv8,
            ..
        })
    ));

    assert_eq!(core.entries().len(), entries_before);
}

#[test]
fn pr29_negative_control_3_uncertified_wasm_returning_one_rejected() {
    let mut core = Core::in_memory();
    let h = admit_decider_theories(&mut core).expect("admit decider theories");
    let entries_before = core.entries().len();

    // Real narrow DetWasm module that unconditionally returns `i32(1)` ("true")
    let rogue_wasm = emit_uncertified_always_one_checker_wasm().expect("emit rogue wasm");
    let (rogue_outcome, _) =
        run_fragment_checker_wasm(&rogue_wasm, 0x1234_5678, 10_000).expect("run rogue wasm");
    assert_eq!(rogue_outcome, VmOutcome::Ok(Some(Val::I32(1))));

    // Case 3A: Uncertified Wasm returning `1` with NO soundness theorem hash -> REJECTED
    let req_no_soundness = WasmCheckerVerdictRequest {
        checker_id: "rogue_always_one_no_soundness".to_owned(),
        fragment: FragmentKind::QuadPolyMod32,
        wasm_bytes: rogue_wasm.clone(),
        packed_input: 0x1234_5678,
        fuel: 10_000,
        soundness_thm_hash: None,
        lhs_membership_thm: None,
        rhs_membership_thm: None,
    };
    assert!(matches!(
        verify_wasm_checker_claim_strict(&core, &req_no_soundness),
        Err(DeciderError::UncertifiedWasmChecker { .. })
    ));

    // Case 3B: Uncertified Wasm returning `1` with a forged/unadmitted soundness hash -> REJECTED
    let req_forged_soundness = WasmCheckerVerdictRequest {
        checker_id: "rogue_always_one_forged_hash".to_owned(),
        fragment: FragmentKind::XorAffineBv8,
        wasm_bytes: rogue_wasm.clone(),
        packed_input: 0,
        fuel: 10_000,
        soundness_thm_hash: Some([0xAB; 32]),
        lhs_membership_thm: None,
        rhs_membership_thm: None,
    };
    assert!(matches!(
        verify_wasm_checker_claim_strict(&core, &req_forged_soundness),
        Err(DeciderError::UncertifiedWasmChecker { .. })
    ));

    // Case 3C: Uncertified Wasm returning `1` citing an unrelated admitted Core theorem -> REJECTED
    let req_wrong_thm = WasmCheckerVerdictRequest {
        checker_id: "rogue_always_one_unrelated_thm".to_owned(),
        fragment: FragmentKind::XorAffineBv8,
        wasm_bytes: rogue_wasm.clone(),
        packed_input: 0,
        fuel: 10_000,
        soundness_thm_hash: Some(h.bv8.logic.and_t_t),
        lhs_membership_thm: None,
        rhs_membership_thm: None,
    };
    assert!(matches!(
        verify_wasm_checker_claim_strict(&core, &req_wrong_thm),
        Err(DeciderError::UncertifiedWasmChecker { .. })
    ));

    // Case 3D: Even the real Fragment 2 DetWasm checker returning `1` WITH the genuine
    // Core-admitted soundness theorem, BUT WITHOUT admitted fragment membership proofs -> REJECTED!
    let real_f2_wasm = emit_quad_poly_mod32_checker_wasm().expect("emit f2 wasm");
    let packed_eq = pack_quad_z32_pair(1, 2, 3, 1, 2, 3);
    let (real_outcome, _) =
        run_fragment_checker_wasm(&real_f2_wasm, packed_eq, 10_000).expect("run f2 wasm");
    assert_eq!(real_outcome, VmOutcome::Ok(Some(Val::I32(1))));

    let req_missing_mem = WasmCheckerVerdictRequest {
        checker_id: "quad_z32_missing_membership".to_owned(),
        fragment: FragmentKind::QuadPolyMod32,
        wasm_bytes: real_f2_wasm.clone(),
        packed_input: packed_eq,
        fuel: 10_000,
        soundness_thm_hash: Some(h.quad_z32.quad_poly_mod32_sound),
        lhs_membership_thm: None,
        rhs_membership_thm: None,
    };
    assert!(matches!(
        verify_wasm_checker_claim_strict(&core, &req_missing_mem),
        Err(DeciderError::MissingMembershipProof { .. })
    ));

    // Case 3E: Fake/unadmitted membership theorem hashes -> REJECTED!
    let req_fake_mem = WasmCheckerVerdictRequest {
        checker_id: "quad_z32_fake_membership".to_owned(),
        fragment: FragmentKind::QuadPolyMod32,
        wasm_bytes: real_f2_wasm,
        packed_input: packed_eq,
        fuel: 10_000,
        soundness_thm_hash: Some(h.quad_z32.quad_poly_mod32_sound),
        lhs_membership_thm: Some([0x11; 32]),
        rhs_membership_thm: Some([0x22; 32]),
    };
    assert!(matches!(
        verify_wasm_checker_claim_strict(&core, &req_fake_mem),
        Err(DeciderError::MissingMembershipProof { .. })
    ));

    // Case 3F: Tampered `CertifiedDecisionProcedure` pointing to a mismatched soundness hash -> REJECTED!
    let bad_proc_mismatch = CertifiedDecisionProcedure {
        fragment: FragmentKind::XorAffineBv8,
        procedure_name: "rogue_uncertified_wasm_decider".to_owned(),
        separating_probes: FragmentKind::XorAffineBv8.required_probes(),
        checker_wasm: rogue_wasm.clone(),
        soundness_thm_hash: [0xCD; 32],
        canonical_normalizer_thm_hash: None,
    };
    assert!(matches!(
        verify_certified_procedure_in_core(&core, &bad_proc_mismatch),
        Err(DeciderError::SoundnessTheoremMismatch { .. })
    ));

    // Case 3G: Expected soundness hash on an empty Core (soundness theorem NOT admitted) -> REJECTED!
    let empty_core = Core::in_memory();
    let unadmitted_proc = CertifiedDecisionProcedure {
        fragment: FragmentKind::XorAffineBv8,
        procedure_name: "unadmitted_soundness_decider".to_owned(),
        separating_probes: FragmentKind::XorAffineBv8.required_probes(),
        checker_wasm: rogue_wasm,
        soundness_thm_hash: h.bv8.xor_affine_bv8_sound,
        canonical_normalizer_thm_hash: None,
    };
    assert!(matches!(
        verify_certified_procedure_in_core(&empty_core, &unadmitted_proc),
        Err(DeciderError::MissingSoundnessTheorem { .. })
    ));
    assert_eq!(empty_core.entries().len(), 0);

    // Zero ledger admission across ALL 7 uncertified-Wasm negative controls!
    assert_eq!(core.entries().len(), entries_before);
}

#[test]
fn pr29_certified_deciders_beat_brute_force_by_at_least_2x() {
    let perf = benchmark_certified_vs_brute_force(5).expect("run 5-iteration perf bench");

    // General unrestricted U32 rewrite tactic search cannot prove modular Z/32Z zero-divisor identity
    assert!(
        !perf.general_tactic_check.proved_by_levin_rewrite_search,
        "general U32 Levin rewrite search must not solve modular Z/32Z zero-divisor identity directly"
    );

    assert_eq!(perf.target_rows.len(), 8);
    assert_eq!(perf.fragment_summaries.len(), 3);

    // Every single target and every fragment MUST beat brute force by >= 2x in BOTH
    // ProofOp count AND proof generation wall time!
    for row in &perf.target_rows {
        assert!(
            row.proof_op_speedup >= 2.0,
            "target `{}` ProofOp speedup {:.2}x < 2.0x (cert={}, bf={})",
            row.name,
            row.proof_op_speedup,
            row.certified_proof_ops,
            row.brute_force_proof_ops,
        );
        assert!(
            row.gen_speedup >= 2.0,
            "target `{}` gen wall-time speedup {:.2}x < 2.0x (cert={:.3}ms, bf={:.3}ms)",
            row.name,
            row.gen_speedup,
            row.certified_gen_ms.median_ms,
            row.brute_force_gen_ms.median_ms,
        );
    }

    for s in &perf.fragment_summaries {
        assert!(
            s.proof_op_speedup >= 2.0,
            "fragment `{}` ProofOp speedup {:.2}x < 2.0x",
            s.fragment.as_str(),
            s.proof_op_speedup,
        );
        assert!(
            s.gen_speedup >= 2.0,
            "fragment `{}` gen wall-time speedup {:.2}x < 2.0x",
            s.fragment.as_str(),
            s.gen_speedup,
        );
    }
}
