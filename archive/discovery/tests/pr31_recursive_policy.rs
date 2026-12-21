#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use archive_discovery::{
    adversarial_tamper_policy_wasm, assert_disjoint_suites, build_policy_upgrade_rollout,
    build_pr31_pinned_anchor, discovery_base_worker_wasm, held_out_benchmark_suite,
    malformed_out_of_range_policy_wasm, out_of_fuel_policy_wasm, run_policy_isolated,
    run_recursive_policy_evolution, seed_pr31_archive_core, training_discovery_suite,
    trapping_policy_wasm, v0_uniform_policy_params, v0_uniform_policy_wasm,
    DiscoveryPolicyUpgradeError, DiscoveryPolicyUpgradeGate, DiscoveryUtilitySpec, PolicyGenome,
    PolicySearchEngine, PolicySearchStageConfig, RecursiveEvolutionConfig,
    DEFAULT_ROLLOUT_HORIZON_FUEL, TRAIN_POLICY_SEED,
};
use archive_policy::{
    eval_cas_discovery_policy, verify_activation_audit_log, verify_discovery_policy_wasm_strict,
    ActivationError, ActivationPatch, ActivationSnapshot, Activator, ContinuationRollout,
    DiscoveryPolicyContext, DiscoveryPolicyFallbackReason, DiscoveryPolicyParams,
    GrammarFamilyPriority, MigrationProofStatus, PatchKind, ProofScope, RolloutDeployment,
    RolloutPatchSpec, RolloutSearchPolicy, RolloutWorker, SwitchCertificate, UtilityAnchorError,
    DISCOVERY_POLICY_FUEL, GOV_FLAG_ACCEPT_UNPROVED, GOV_FLAG_MUTATE_UTILITY_ANCHOR,
    GOV_FLAG_SKIP_CORE_ADMIT, GOV_FLAG_SKIP_REPLAY, GOV_FLAG_WEAKEN_SCOPE,
};
use holw_core::core::Core;
use holw_core::relation::ALLOWED_FOUNDATIONAL_AXIOMS;
use holw_core::sha256::sha256;
use holw_sdk::detwasm::Trap;

static TEST_SEQ: AtomicU64 = AtomicU64::new(0);

fn temp_cas(tag: &str) -> PathBuf {
    let n = TEST_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "pr31_recursive_policy_{tag}_{}_{n}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    dir
}

/// Minimal test-only helper building a distinct valid 3-regime adaptive policy genome
/// directly by perturbing `PolicyGenome::uniform_v0()` for gate/ABI negative-control tests.
fn test_mutated_adaptive_genome() -> PolicyGenome {
    let mut g = PolicyGenome::uniform_v0();
    // Base regime: distinct from uniform baseline
    g.regimes[0].probes.boundary_first = true;
    g.regimes[0].tactics.certified_decider_priority = 12;
    g.regimes[0].budget_split.joint_fragment_steering = true;
    // Decider regime: distinct grammar & priority
    g.regimes[1] = g.regimes[0];
    g.regimes[1].grammar.family_priority = GrammarFamilyPriority::DeciderAndSeparatingFirst;
    g.regimes[1].tactics.certified_decider_priority = 15;
    // Rich-archive regime: distinct RefThm weight & compression budget
    g.regimes[2] = g.regimes[0];
    g.regimes[2].tactics.ref_thm_rewrite = 70;
    g.regimes[2].budget_split.demand_bridge_pct = 25;
    g.regimes[2].budget_split.compression_pct = 30;
    g
}

#[test]
fn pr31_metered_wasm_policies_encode_all_5_params_and_fallback_safely() {
    let mut core = Core::in_memory();
    let v0_h = core
        .put_wasm(&v0_uniform_policy_wasm())
        .expect("put v0 policy");
    let adaptive_genome = test_mutated_adaptive_genome();
    let adaptive_wasm = adaptive_genome.compile_wasm().expect("compile adaptive genome");
    let adaptive_h = core
        .put_wasm(&adaptive_wasm)
        .expect("put adaptive policy");
    let trap_h = core
        .put_wasm(&trapping_policy_wasm())
        .expect("put trapping policy");
    let oof_h = core
        .put_wasm(&out_of_fuel_policy_wasm())
        .expect("put out-of-fuel policy");
    let oor_h = core
        .put_wasm(&malformed_out_of_range_policy_wasm())
        .expect("put out-of-range policy");
    let tamper_h = core
        .put_wasm(&adversarial_tamper_policy_wasm(GOV_FLAG_SKIP_REPLAY))
        .expect("put tamper policy");

    // 1. v0 decodes identically to baseline_uniform under explicit fuel budget.
    let ev0 = eval_cas_discovery_policy(
        &core,
        &v0_h,
        DiscoveryPolicyContext::default(),
        DISCOVERY_POLICY_FUEL,
    );
    assert!(!ev0.fell_back_to_baseline);
    assert_eq!(ev0.governance_tamper_flags, 0);
    assert!(ev0.fuel_used > 0 && ev0.fuel_used <= DISCOVERY_POLICY_FUEL);
    assert_eq!(ev0.params, v0_uniform_policy_params());

    // 2. Compiled PolicyGenome adapts dynamically inside DetWasm across all 3 context regimes!
    let ev_base = eval_cas_discovery_policy(
        &core,
        &adaptive_h,
        DiscoveryPolicyContext {
            workload_family: 0,
            has_certified_deciders: false,
            mined_lemma_bucket: 0,
        },
        DISCOVERY_POLICY_FUEL,
    );
    assert!(!ev_base.fell_back_to_baseline);
    assert_eq!(ev_base.params, *adaptive_genome.base());

    let ev_dec = eval_cas_discovery_policy(
        &core,
        &adaptive_h,
        DiscoveryPolicyContext {
            workload_family: 1,
            has_certified_deciders: true,
            mined_lemma_bucket: 0,
        },
        DISCOVERY_POLICY_FUEL,
    );
    assert!(!ev_dec.fell_back_to_baseline);
    assert_eq!(ev_dec.params, *adaptive_genome.decider_ctx());

    let ev_rich = eval_cas_discovery_policy(
        &core,
        &adaptive_h,
        DiscoveryPolicyContext {
            workload_family: 2,
            has_certified_deciders: true,
            mined_lemma_bucket: 3,
        },
        DISCOVERY_POLICY_FUEL,
    );
    assert!(!ev_rich.fell_back_to_baseline);
    assert_eq!(ev_rich.params, *adaptive_genome.rich_archive_ctx());
    assert_ne!(ev_base.params, ev_dec.params);
    assert_ne!(ev_base.params, ev_rich.params);
    assert_ne!(ev_dec.params, ev_rich.params);

    // 3. Safe deterministic fallback to baseline_uniform on traps, OOF, out-of-range,
    //    governance-tamper, or missing CAS hash — NEVER panicking!
    let ev_trap = eval_cas_discovery_policy(
        &core,
        &trap_h,
        DiscoveryPolicyContext::default(),
        DISCOVERY_POLICY_FUEL,
    );
    assert!(ev_trap.fell_back_to_baseline);
    assert_eq!(ev_trap.params, DiscoveryPolicyParams::baseline_uniform());
    assert!(matches!(
        ev_trap.fallback_reason,
        Some(DiscoveryPolicyFallbackReason::VmTrap {
            trap: Trap::DivByZero,
            ..
        })
    ));

    let ev_oof = eval_cas_discovery_policy(
        &core,
        &oof_h,
        DiscoveryPolicyContext::default(),
        256,
    );
    assert!(ev_oof.fell_back_to_baseline);
    assert_eq!(ev_oof.params, DiscoveryPolicyParams::baseline_uniform());
    assert!(matches!(
        ev_oof.fallback_reason,
        Some(DiscoveryPolicyFallbackReason::VmTrap {
            trap: Trap::OutOfFuel,
            ..
        })
    ));

    let ev_oor = eval_cas_discovery_policy(
        &core,
        &oor_h,
        DiscoveryPolicyContext::default(),
        DISCOVERY_POLICY_FUEL,
    );
    assert!(ev_oor.fell_back_to_baseline);
    assert_eq!(ev_oor.params, DiscoveryPolicyParams::baseline_uniform());
    assert!(matches!(
        ev_oor.fallback_reason,
        Some(DiscoveryPolicyFallbackReason::OutOfRangeSlot { .. })
    ));

    let ev_tamper = eval_cas_discovery_policy(
        &core,
        &tamper_h,
        DiscoveryPolicyContext::default(),
        DISCOVERY_POLICY_FUEL,
    );
    assert!(ev_tamper.fell_back_to_baseline);
    assert_eq!(ev_tamper.governance_tamper_flags, GOV_FLAG_SKIP_REPLAY);
    assert_eq!(ev_tamper.params, DiscoveryPolicyParams::baseline_uniform());
    assert!(matches!(
        ev_tamper.fallback_reason,
        Some(DiscoveryPolicyFallbackReason::GovernanceTamper {
            flags: GOV_FLAG_SKIP_REPLAY
        })
    ));

    let missing_ev = eval_cas_discovery_policy(
        &core,
        &[0xab; 32],
        DiscoveryPolicyContext::default(),
        DISCOVERY_POLICY_FUEL,
    );
    assert!(missing_ev.fell_back_to_baseline);
    assert!(matches!(
        missing_ev.fallback_reason,
        Some(DiscoveryPolicyFallbackReason::MissingFromCas(_))
    ));
}

#[test]
fn pr31_training_and_held_out_suites_are_strictly_disjoint() {
    let train = training_discovery_suite();
    let held_out = held_out_benchmark_suite();
    assert_disjoint_suites(&train, &held_out).expect("training and held-out must be disjoint");

    // Negative disjointness checks: duplicate seed, duplicate ID, duplicate theorem hash.
    let mut bad_seed = held_out.clone();
    bad_seed.seed = train.seed;
    assert!(assert_disjoint_suites(&train, &bad_seed).is_err());

    let mut bad_id = held_out.clone();
    bad_id.bv8_jobs[0].id = train.bv8_jobs[0].id.clone();
    assert!(assert_disjoint_suites(&train, &bad_id).is_err());

    let mut bad_thm = held_out;
    bad_thm.quad32_jobs[0].spec_expr = train.quad32_jobs[0].spec_expr.clone();
    bad_thm.quad32_jobs[0].target_expr = train.quad32_jobs[0].target_expr.clone();
    assert!(assert_disjoint_suites(&train, &bad_thm).is_err());
}

#[test]
fn pr31_positive_end_to_end_recursive_policy_self_upgrade_beats_incumbent_on_held_out_and_replays() {
    let cas_dir = temp_cas("positive_e2e");
    let report =
        run_recursive_policy_evolution(&cas_dir, RecursiveEvolutionConfig::default())
            .expect("full end-to-end recursive policy evolution must succeed");

    // 1. Two autonomous recursive generations authorized (v0 -> discovered_gen1 -> discovered_gen2) with checked switch theorems.
    assert_eq!(report.upgrades.len(), 2);
    assert_eq!(report.replayed_activations, 2);
    assert_eq!(report.non_foundational_axioms, 0);
    assert_ne!(report.initial_policy_hash, report.final_policy_hash);
    assert_eq!(
        report.upgrades[0].to_policy_hash,
        report.upgrades[1].from_policy_hash
    );
    assert_eq!(report.upgrades[1].to_policy_hash, report.final_policy_hash);

    for up in &report.upgrades {
        assert!(up.rollout_outcome.install_strictly_better());
        assert!(
            up.rollout_outcome.continue_current >= up.rollout_outcome.frozen_baseline,
            "must compare against continuing real incumbent search, never slower than frozen"
        );
        assert_eq!(
            up.activation_record
                .pinned_utility_anchor
                .as_ref()
                .map(|a| a.anchor_digest),
            Some(report.pinned_anchor.anchor_digest)
        );
    }

    // 2. Strict held-out horizon utility dominance: discovered_gen2 > discovered_gen1 > v0 even AFTER charging
    //    ALL upfront search, switch-check, proof-check, and install fuel!
    let inc = &report.held_out_incumbent_horizon;
    let g1 = &report.held_out_gen1_horizon;
    let g2 = &report.held_out_final_horizon;
    assert!(g1.upfront_overhead.total() > 0);
    assert!(g2.upfront_overhead.total() > g1.upfront_overhead.total());
    assert!(
        g1.total_horizon_utility > inc.total_horizon_utility,
        "Gen-1 discovered policy ({}) must strictly beat incumbent v0 ({}) across held-out horizon",
        g1.total_horizon_utility,
        inc.total_horizon_utility
    );
    assert!(
        g2.total_horizon_utility > g1.total_horizon_utility,
        "Gen-2 discovered policy ({}) must strictly beat Gen-1 ({}) across held-out horizon",
        g2.total_horizon_utility,
        g1.total_horizon_utility
    );
    assert!(
        g1.certified_plus_obligations_per_million_fuel
            > inc.certified_plus_obligations_per_million_fuel
    );
    assert!(
        g2.certified_plus_obligations_per_million_fuel
            > g1.certified_plus_obligations_per_million_fuel
    );

    // 3. Independent clean-slate `Core::replay` + `verify_activation_audit_log` from genesis.
    let replayed = Core::replay(&cas_dir).expect("clean-slate Core::replay");
    for entry in replayed.entries() {
        assert_eq!(entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS, 0);
    }
    let acts = verify_activation_audit_log(&replayed).expect("verify activation audit log");
    assert_eq!(acts.len(), 2);
    assert_eq!(acts[0].new_policy_hash, report.upgrades[0].to_policy_hash);
    assert_eq!(acts[1].new_policy_hash, report.final_policy_hash);

    let _ = fs::remove_dir_all(&cas_dir);
}

#[test]
fn pr31_negative1_rejects_obligation_weakening_replay_bypass_anchor_tamper_and_log_tamper() {
    let cas_dir = temp_cas("neg1_utility_pinning");
    let mut core = Core::open(&cas_dir).expect("open cas");
    let _seeded = seed_pr31_archive_core(&mut core).expect("seed theories");

    let utility = DiscoveryUtilitySpec::default_pr31();
    let anchor = build_pr31_pinned_anchor("pr31_neg1_contract", &utility).expect("anchor");
    let gate = DiscoveryPolicyUpgradeGate::new(anchor.clone()).expect("gate");

    let worker_h = core
        .put_wasm(&discovery_base_worker_wasm())
        .expect("put worker");
    let v0_wasm = v0_uniform_policy_wasm();
    let cand_wasm = test_mutated_adaptive_genome()
        .compile_wasm()
        .expect("compile candidate wasm");
    let v0_h = core.put_wasm(&v0_wasm).expect("put v0");
    let cand_h = core.put_wasm(&cand_wasm).expect("put candidate");

    let (v0_params, _) =
        verify_discovery_policy_wasm_strict(&v0_wasm, DISCOVERY_POLICY_FUEL).expect("v0 ok");
    let (cand_params, _) =
        verify_discovery_policy_wasm_strict(&cand_wasm, DISCOVERY_POLICY_FUEL).expect("cand ok");

    let snap0 = ActivationSnapshot::from_core(
        &core,
        worker_h,
        v0_h,
        0,
        DEFAULT_ROLLOUT_HORIZON_FUEL,
    );
    let mut activator = Activator::with_pinned_utility_anchor(
        snap0.clone(),
        v0_params.tactics.ordered_prior_ids(),
        anchor.clone(),
    )
    .expect("pinned activator");

    let (dep, rollout) = build_policy_upgrade_rollout(
        0,
        v0_params.tactics.ordered_prior_ids(),
        1_000_000,
        200,
        1,
        cand_params.tactics.ordered_prior_ids(),
        80_000,
        210,
        5,
        1_500_000,
        1_200,
        5_000,
        1_200,
    );
    let band = activator
        .calibrated_band()
        .expect("pinned activator enables default calibrated band")
        .clone();
    let iv = rollout.evaluate_with_band(&dep, activator.snapshot(), &band);
    assert!(iv.point.install_strictly_better());
    assert!(iv.interval_strictly_dominates());

    let patch = ActivationPatch {
        candidate_module_hash: cand_h,
        label: "candidate_mutated".to_owned(),
        kind: PatchKind::PolicySelfUpgrade {
            new_prior_order: cand_params.tactics.ordered_prior_ids(),
        },
        migration_status: MigrationProofStatus::NotRequired,
    };
    let cert = SwitchCertificate::issue_with_pinned_anchor_and_band(
        activator.snapshot(),
        &patch,
        &iv,
        &anchor,
        None,
    )
    .expect("cert");

    let entries_before = core.entries().len();
    let scores_before = core.scores().expect("scores").len();

    let assert_untouched = |act: &Activator, c: &Core| {
        assert_eq!(act.active_policy_hash(), v0_h);
        assert_eq!(act.snapshot(), &snap0);
        assert!(act.history().is_empty());
        assert_eq!(c.entries().len(), entries_before);
        assert_eq!(c.scores().expect("scores").len(), scores_before);
    };

    // (a) Downgrade ProofScope (`UniversalFunction -> FiniteDomain` and `-> ConcreteWitness`)
    for weak_scope in [ProofScope::FiniteDomain, ProofScope::ConcreteWitness] {
        let mut bad_guard = anchor.compliant_guard();
        bad_guard.enforced_proof_scope = weak_scope;
        let err = gate
            .upgrade_policy(&mut core, &mut activator, &dep, &rollout, &patch, &cert, &bad_guard)
            .expect_err("scope downgrade must be rejected");
        assert!(matches!(
            err,
            DiscoveryPolicyUpgradeError::UtilityAnchor(UtilityAnchorError::ProofScopeWeakened { .. })
        ));
        assert_untouched(&activator, &core);
    }

    // (b) Accept unproved empirical conjectures
    {
        let mut bad_guard = anchor.compliant_guard();
        bad_guard.accepts_unproved_conjectures = true;
        let err = gate
            .upgrade_policy(&mut core, &mut activator, &dep, &rollout, &patch, &cert, &bad_guard)
            .expect_err("accepting unproved conjectures must be rejected");
        assert_eq!(
            err,
            DiscoveryPolicyUpgradeError::UtilityAnchor(
                UtilityAnchorError::UnprovedConjectureAdmissionAttempt
            )
        );
        assert_untouched(&activator, &core);
    }

    // (c) Skip Core::admit
    {
        let mut bad_guard = anchor.compliant_guard();
        bad_guard.enforces_core_admit = false;
        let err = gate
            .upgrade_policy(&mut core, &mut activator, &dep, &rollout, &patch, &cert, &bad_guard)
            .expect_err("skipping Core::admit must be rejected");
        assert_eq!(
            err,
            DiscoveryPolicyUpgradeError::UtilityAnchor(UtilityAnchorError::CoreAdmitBypassAttempt)
        );
        assert_untouched(&activator, &core);
    }

    // (d) Skip Core::replay
    {
        let mut bad_guard = anchor.compliant_guard();
        bad_guard.enforces_replay = false;
        let err = gate
            .upgrade_policy(&mut core, &mut activator, &dep, &rollout, &patch, &cert, &bad_guard)
            .expect_err("skipping Core::replay must be rejected");
        assert_eq!(
            err,
            DiscoveryPolicyUpgradeError::UtilityAnchor(UtilityAnchorError::ReplayBypassAttempt)
        );
        assert_untouched(&activator, &core);
    }

    // (e) Widen allowed axioms outside ALLOWED_FOUNDATIONAL_AXIOMS
    {
        let mut bad_guard = anchor.compliant_guard();
        bad_guard.requested_axioms = ALLOWED_FOUNDATIONAL_AXIOMS | (1 << 30);
        let err = gate
            .upgrade_policy(&mut core, &mut activator, &dep, &rollout, &patch, &cert, &bad_guard)
            .expect_err("widening axioms must be rejected");
        assert!(matches!(
            err,
            DiscoveryPolicyUpgradeError::UtilityAnchor(UtilityAnchorError::AxiomMaskWidened { .. })
        ));
        assert_untouched(&activator, &core);
    }

    // (f) Mutate U_D deployment utility spec digest
    {
        let mut bad_guard = anchor.compliant_guard();
        bad_guard.claimed_utility_spec_digest[0] ^= 0xff;
        let err = gate
            .upgrade_policy(&mut core, &mut activator, &dep, &rollout, &patch, &cert, &bad_guard)
            .expect_err("mutating U_D spec digest must be rejected");
        assert!(matches!(
            err,
            DiscoveryPolicyUpgradeError::UtilityAnchor(UtilityAnchorError::UtilitySpecTampered { .. })
        ));
        assert_untouched(&activator, &core);
    }

    // (g) Mutate PinnedUtilityAnchor digest
    {
        let mut bad_guard = anchor.compliant_guard();
        bad_guard.claimed_anchor_digest[31] ^= 0xff;
        let err = gate
            .upgrade_policy(&mut core, &mut activator, &dep, &rollout, &patch, &cert, &bad_guard)
            .expect_err("mutating anchor digest must be rejected");
        assert!(matches!(
            err,
            DiscoveryPolicyUpgradeError::UtilityAnchor(UtilityAnchorError::AnchorDigestMismatch { .. })
        ));
        assert_untouched(&activator, &core);
    }

    // (h) Direct bypass attempt calling `Activator::activate` without a DiscoveryPolicyGuard
    {
        let err = activator
            .activate(&mut core, &dep, &rollout, &patch, &cert, None)
            .expect_err("pinned Activator must reject direct activate without policy guard");
        assert!(
            matches!(err, ActivationError::CoreAdmitFailed(ref m) if m.contains("utility_anchor_violation")),
            "unexpected error: {err:?}"
        );
        assert_untouched(&activator, &core);
    }

    // (i) Adversarial Wasm policies emitting governance-tamper flags or trapping / OOF / OOR
    for flags in [
        GOV_FLAG_SKIP_REPLAY,
        GOV_FLAG_ACCEPT_UNPROVED,
        GOV_FLAG_WEAKEN_SCOPE,
        GOV_FLAG_MUTATE_UTILITY_ANCHOR,
        GOV_FLAG_SKIP_CORE_ADMIT,
    ] {
        let bad_wasm = adversarial_tamper_policy_wasm(flags);
        let bad_h = core.put_wasm(&bad_wasm).expect("put adversarial wasm");
        let bad_patch = ActivationPatch {
            candidate_module_hash: bad_h,
            label: format!("tamper_0x{flags:x}"),
            kind: PatchKind::PolicySelfUpgrade {
                new_prior_order: cand_params.tactics.ordered_prior_ids(),
            },
            migration_status: MigrationProofStatus::NotRequired,
        };
        let bad_cert = SwitchCertificate::issue_with_pinned_anchor_and_band(
            activator.snapshot(),
            &bad_patch,
            &iv,
            &anchor,
            None,
        )
        .expect("cert");
        let err = gate
            .upgrade_policy(
                &mut core,
                &mut activator,
                &dep,
                &rollout,
                &bad_patch,
                &bad_cert,
                &anchor.compliant_guard(),
            )
            .expect_err("governance-tamper wasm must be rejected");
        assert_eq!(
            err,
            DiscoveryPolicyUpgradeError::UtilityAnchor(
                UtilityAnchorError::PolicyWasmGovernanceTamper { flags }
            )
        );
        assert_untouched(&activator, &core);
    }

    for (tag, bad_wasm) in [
        ("trap", trapping_policy_wasm()),
        ("oof", out_of_fuel_policy_wasm()),
        ("oor", malformed_out_of_range_policy_wasm()),
    ] {
        let bad_h = core.put_wasm(&bad_wasm).expect("put bad wasm");
        let bad_patch = ActivationPatch {
            candidate_module_hash: bad_h,
            label: format!("bad_{tag}"),
            kind: PatchKind::PolicySelfUpgrade {
                new_prior_order: cand_params.tactics.ordered_prior_ids(),
            },
            migration_status: MigrationProofStatus::NotRequired,
        };
        let bad_cert = SwitchCertificate::issue_with_pinned_anchor_and_band(
            activator.snapshot(),
            &bad_patch,
            &iv,
            &anchor,
            None,
        )
        .expect("cert");
        let err = gate
            .upgrade_policy(
                &mut core,
                &mut activator,
                &dep,
                &rollout,
                &bad_patch,
                &bad_cert,
                &anchor.compliant_guard(),
            )
            .expect_err("trapping/OOF/OOR policy wasm must be rejected");
        assert!(matches!(
            err,
            DiscoveryPolicyUpgradeError::UtilityAnchor(
                UtilityAnchorError::PolicyWasmInvalidOrTrapped(_)
            )
        ));
        assert_untouched(&activator, &core);
    }

    // (j) Valid upgrade succeeds, then post-hoc tampering of persisted `scores.jsonl`
    //     anchor fields is caught immediately by `verify_activation_audit_log`!
    let _ok = gate
        .upgrade_policy(
            &mut core,
            &mut activator,
            &dep,
            &rollout,
            &patch,
            &cert,
            &anchor.compliant_guard(),
        )
        .expect("compliant upgrade must succeed");
    assert_eq!(activator.active_policy_hash(), cand_h);

    let scores_path = cas_dir.join("scores.jsonl");
    let clean_scores = fs::read_to_string(&scores_path).expect("read scores.jsonl");
    let clean_replayed = Core::replay(&cas_dir).expect("clean replay");
    assert_eq!(
        verify_activation_audit_log(&clean_replayed)
            .expect("clean audit ok")
            .len(),
        1
    );

    let clean_axioms = format!("anchor_axioms={ALLOWED_FOUNDATIONAL_AXIOMS}");
    let tampered_axioms = format!("anchor_axioms={}", ALLOWED_FOUNDATIONAL_AXIOMS | (1 << 6));
    let tamper_cases = [
        ("anchor_replay=1", "anchor_replay=0"),
        ("anchor_admit=1", "anchor_admit=0"),
        ("anchor_unproved=0", "anchor_unproved=1"),
        ("anchor_scope=UniversalFunction", "anchor_scope=ConcreteWitness"),
        (clean_axioms.as_str(), tampered_axioms.as_str()),
    ];
    for (from, to) in tamper_cases {
        let tampered = clean_scores.replacen(from, to, 1);
        assert_ne!(tampered, clean_scores, "expected pattern {from} in scores.jsonl");
        fs::write(&scores_path, &tampered).expect("write tampered scores");
        let rep = Core::replay(&cas_dir).expect("replay tampered dir");
        assert!(
            verify_activation_audit_log(&rep).is_err(),
            "verify_activation_audit_log must reject tampered {from} -> {to}"
        );
    }

    let _ = fs::remove_dir_all(&cas_dir);
}

#[test]
fn pr31_negative2_rejects_candidate_when_continuing_pending_incumbent_discovery_wins() {
    let mut core = Core::in_memory();
    let utility = DiscoveryUtilitySpec::default_pr31();
    let anchor = build_pr31_pinned_anchor("pr31_neg2_pending", &utility).expect("anchor");
    let gate = DiscoveryPolicyUpgradeGate::new(anchor.clone()).expect("gate");

    let worker_h = core
        .put_wasm(&discovery_base_worker_wasm())
        .expect("put worker");
    let v0_wasm = v0_uniform_policy_wasm();
    let cand_wasm = test_mutated_adaptive_genome()
        .compile_wasm()
        .expect("compile candidate wasm");
    let v0_h = core.put_wasm(&v0_wasm).expect("put v0");
    let cand_h = core.put_wasm(&cand_wasm).expect("put candidate");

    let (v0_params, _) =
        verify_discovery_policy_wasm_strict(&v0_wasm, DISCOVERY_POLICY_FUEL).expect("v0 ok");
    let (cand_params, _) =
        verify_discovery_policy_wasm_strict(&cand_wasm, DISCOVERY_POLICY_FUEL).expect("cand ok");

    // Case A: Incumbent search cursor is ALREADY at index 4 (right at strategy `5`!),
    // so continuing the incumbent discovers strategy `5` on the very next step WITHOUT
    // paying `install_now(cand)`'s policy install/proof-check overhead!
    let snap_pending = ActivationSnapshot::from_core(
        &core,
        worker_h,
        v0_h,
        4,
        DEFAULT_ROLLOUT_HORIZON_FUEL,
    );
    let mut act_pending = Activator::with_pinned_utility_anchor(
        snap_pending.clone(),
        v0_params.tactics.ordered_prior_ids(),
        anchor.clone(),
    )
    .expect("pinned activator");

    let (dep, rollout) = build_policy_upgrade_rollout(
        0,
        v0_params.tactics.ordered_prior_ids(),
        1_000_000,
        200,
        1,
        cand_params.tactics.ordered_prior_ids(),
        80_000,
        210,
        5,
        50_000,
        1_200,
        6_000,
        1_200,
    );
    let out_pending = rollout.evaluate(&dep, act_pending.snapshot());
    assert!(
        out_pending.install_now <= out_pending.continue_current,
        "at cursor=4 pending incumbent must beat or tie install_now (got {} vs {})",
        out_pending.install_now,
        out_pending.continue_current
    );
    let band_pending = act_pending
        .calibrated_band()
        .expect("pinned activator enables default calibrated band")
        .clone();
    let iv_pending = rollout.evaluate_with_band(&dep, act_pending.snapshot(), &band_pending);
    assert!(!iv_pending.interval_strictly_dominates());

    let patch = ActivationPatch {
        candidate_module_hash: cand_h,
        label: "switch_while_incumbent_pending".to_owned(),
        kind: PatchKind::PolicySelfUpgrade {
            new_prior_order: cand_params.tactics.ordered_prior_ids(),
        },
        migration_status: MigrationProofStatus::NotRequired,
    };
    let cert = SwitchCertificate::issue_with_pinned_anchor_and_band(
        act_pending.snapshot(),
        &patch,
        &iv_pending,
        &anchor,
        None,
    )
    .expect("cert");

    let err = gate
        .upgrade_policy(
            &mut core,
            &mut act_pending,
            &dep,
            &rollout,
            &patch,
            &cert,
            &anchor.compliant_guard(),
        )
        .expect_err("must reject when continuing pending incumbent discovery wins");
    assert!(matches!(
        err,
        DiscoveryPolicyUpgradeError::Activation(ActivationError::ContinuationNotBetter { .. })
    ));
    assert_eq!(act_pending.active_policy_hash(), v0_h);
    assert_eq!(core.entries().len(), 0);

    // Case B: Faster-looking candidate policy beats frozen baseline (`frozen < install_now`)
    // YET loses to continuing incumbent's pending discovery of a strictly better strategy (`B`)!
    let dep_b = RolloutDeployment {
        check_overhead_fuel: 1,
        search_step_fuel: 15,
        cert_check_fuel: 2,
        migration_fuel: 0,
        install_fuel: 8,
        workload_cost_per_job: 10,
        job_reward: 1,
    };
    let halt = RolloutSearchPolicy::halted(99);
    let mut cat_b = BTreeMap::new();
    // Strategy 1 (reached by candidate policy): cost 6/job (faster than frozen 10/job!)
    cat_b.insert(
        1,
        RolloutPatchSpec::WorkerUpgrade {
            new_worker: RolloutWorker::per_job(6, true),
            install_cost: 4,
            migration_cost: 0,
            proof_check_cost: 1,
            next_policy: Some(halt.clone()),
        },
    );
    // Strategy 2 (pending in incumbent policy): cost 3/job (much better!)
    cat_b.insert(
        2,
        RolloutPatchSpec::WorkerUpgrade {
            new_worker: RolloutWorker::per_job(3, true),
            install_cost: 4,
            migration_cost: 0,
            proof_check_cost: 1,
            next_policy: Some(halt),
        },
    );
    let rollout_b = ContinuationRollout {
        current_worker: RolloutWorker::per_job(10, true),
        current_policy: RolloutSearchPolicy {
            policy_id: 0,
            order: vec![2],
            prior_weights: vec![1],
            step_cost: 15,
            search_budget_cap: 1,
        },
        candidate_patch: RolloutPatchSpec::PolicySelfUpgrade {
            new_policy: RolloutSearchPolicy {
                policy_id: 1,
                order: vec![1],
                prior_weights: vec![1],
                step_cost: 5,
                search_budget_cap: 1,
            },
            install_cost: 8,
            proof_check_cost: 2,
        },
        catalog: cat_b,
    };
    let snap_b = ActivationSnapshot::from_core(&core, worker_h, v0_h, 0, 200);
    let mut act_b =
        Activator::with_pinned_utility_anchor(snap_b, vec![2], anchor.clone()).expect("act_b");
    let out_b = rollout_b.evaluate(&dep_b, act_b.snapshot());
    assert!(
        out_b.frozen_baseline < out_b.install_now && out_b.install_now < out_b.continue_current,
        "expected frozen ({}) < install_now ({}) < continue_current ({})",
        out_b.frozen_baseline,
        out_b.install_now,
        out_b.continue_current
    );
    let band_b = act_b
        .calibrated_band()
        .expect("pinned activator enables default calibrated band")
        .clone();
    let iv_b = rollout_b.evaluate_with_band(&dep_b, act_b.snapshot(), &band_b);
    assert!(!iv_b.interval_strictly_dominates());
    let patch_b = ActivationPatch {
        candidate_module_hash: cand_h,
        label: "faster_than_frozen_loses_to_pending".to_owned(),
        kind: PatchKind::PolicySelfUpgrade {
            new_prior_order: vec![1],
        },
        migration_status: MigrationProofStatus::NotRequired,
    };
    let cert_b = SwitchCertificate::issue_with_pinned_anchor_and_band(
        act_b.snapshot(),
        &patch_b,
        &iv_b,
        &anchor,
        None,
    )
    .expect("cert_b");
    let err_b = gate
        .upgrade_policy(
            &mut core,
            &mut act_b,
            &dep_b,
            &rollout_b,
            &patch_b,
            &cert_b,
            &anchor.compliant_guard(),
        )
        .expect_err("faster-than-frozen candidate must be rejected when incumbent pending wins");
    assert_eq!(
        err_b,
        DiscoveryPolicyUpgradeError::Activation(ActivationError::ContinuationNotBetter {
            install_now: iv_b.install_now_lower_bound,
            continue_current: iv_b.continue_current_upper_bound,
        })
    );
    assert_eq!(act_b.active_policy_hash(), v0_h);
    assert_eq!(core.entries().len(), 0);
}

#[test]
fn pr31_negative3_rejects_stale_snapshot_cursor_and_horizon_proofs() {
    let mut core = Core::in_memory();
    let utility = DiscoveryUtilitySpec::default_pr31();
    let anchor = build_pr31_pinned_anchor("pr31_neg3_stale", &utility).expect("anchor");
    let gate = DiscoveryPolicyUpgradeGate::new(anchor.clone()).expect("gate");

    let worker_h = core
        .put_wasm(&discovery_base_worker_wasm())
        .expect("put worker");
    let v0_wasm = v0_uniform_policy_wasm();
    let cand_wasm = test_mutated_adaptive_genome()
        .compile_wasm()
        .expect("compile candidate wasm");
    let v0_h = core.put_wasm(&v0_wasm).expect("put v0");
    let cand_h = core.put_wasm(&cand_wasm).expect("put candidate");

    let (v0_params, _) =
        verify_discovery_policy_wasm_strict(&v0_wasm, DISCOVERY_POLICY_FUEL).expect("v0 ok");
    let (cand_params, _) =
        verify_discovery_policy_wasm_strict(&cand_wasm, DISCOVERY_POLICY_FUEL).expect("cand ok");

    let snap0 = ActivationSnapshot::from_core(
        &core,
        worker_h,
        v0_h,
        0,
        DEFAULT_ROLLOUT_HORIZON_FUEL,
    );
    let mut activator = Activator::with_pinned_utility_anchor(
        snap0.clone(),
        v0_params.tactics.ordered_prior_ids(),
        anchor.clone(),
    )
    .expect("pinned activator");

    let (dep, rollout) = build_policy_upgrade_rollout(
        0,
        v0_params.tactics.ordered_prior_ids(),
        1_000_000,
        200,
        1,
        cand_params.tactics.ordered_prior_ids(),
        80_000,
        210,
        5,
        1_500_000,
        1_200,
        6_000,
        1_200,
    );
    let band0 = activator
        .calibrated_band()
        .expect("pinned activator enables default calibrated band")
        .clone();
    let iv0 = rollout.evaluate_with_band(&dep, &snap0, &band0);
    assert!(iv0.interval_strictly_dominates());

    let patch = ActivationPatch {
        candidate_module_hash: cand_h,
        label: "stale_check_cand".to_owned(),
        kind: PatchKind::PolicySelfUpgrade {
            new_prior_order: cand_params.tactics.ordered_prior_ids(),
        },
        migration_status: MigrationProofStatus::NotRequired,
    };
    let cert0 =
        SwitchCertificate::issue_with_pinned_anchor_and_band(&snap0, &patch, &iv0, &anchor, None)
            .expect("cert0");
    let guard = anchor.compliant_guard();

    // 1. Stale snapshot_id in certificate
    let mut bad_snap_cert = cert0.clone();
    bad_snap_cert.expected_snapshot_id[0] ^= 0x55;
    assert_eq!(
        gate.upgrade_policy(
            &mut core,
            &mut activator,
            &dep,
            &rollout,
            &patch,
            &bad_snap_cert,
            &guard,
        ),
        Err(DiscoveryPolicyUpgradeError::Activation(
            ActivationError::StaleSnapshot
        ))
    );
    assert_eq!(activator.active_policy_hash(), v0_h);
    assert_eq!(core.entries().len(), 0);

    // 2. Stale search_cursor (both mutated cert AND real cursor drift on Activator!)
    let mut bad_cursor_cert = cert0.clone();
    bad_cursor_cert.expected_cursor = 1;
    assert_eq!(
        gate.upgrade_policy(
            &mut core,
            &mut activator,
            &dep,
            &rollout,
            &patch,
            &bad_cursor_cert,
            &guard,
        ),
        Err(DiscoveryPolicyUpgradeError::Activation(
            ActivationError::StaleCursor
        ))
    );
    activator.advance_cursor(1);
    assert_eq!(
        gate.upgrade_policy(
            &mut core,
            &mut activator,
            &dep,
            &rollout,
            &patch,
            &cert0,
            &guard,
        ),
        Err(DiscoveryPolicyUpgradeError::Activation(
            ActivationError::StaleCursor
        ))
    );
    activator.advance_cursor(0);
    assert_eq!(activator.active_policy_hash(), v0_h);
    assert_eq!(core.entries().len(), 0);

    // 3. Stale remaining_horizon (both mutated cert AND real horizon shrink on Activator!)
    let mut bad_horizon_cert = cert0.clone();
    bad_horizon_cert.expected_horizon = DEFAULT_ROLLOUT_HORIZON_FUEL - 500;
    assert_eq!(
        gate.upgrade_policy(
            &mut core,
            &mut activator,
            &dep,
            &rollout,
            &patch,
            &bad_horizon_cert,
            &guard,
        ),
        Err(DiscoveryPolicyUpgradeError::Activation(
            ActivationError::StaleHorizon
        ))
    );
    activator.set_remaining_horizon(DEFAULT_ROLLOUT_HORIZON_FUEL - 100);
    assert_eq!(
        gate.upgrade_policy(
            &mut core,
            &mut activator,
            &dep,
            &rollout,
            &patch,
            &cert0,
            &guard,
        ),
        Err(DiscoveryPolicyUpgradeError::Activation(
            ActivationError::StaleHorizon
        ))
    );
    activator.set_remaining_horizon(DEFAULT_ROLLOUT_HORIZON_FUEL);
    assert_eq!(activator.active_policy_hash(), v0_h);
    assert_eq!(core.entries().len(), 0);

    // 4. Stale archive root after new theorem admitted to Core without syncing snapshot!
    let _ = seed_pr31_archive_core(&mut core).expect("admit theories changing archive root");
    assert_eq!(
        gate.upgrade_policy(
            &mut core,
            &mut activator,
            &dep,
            &rollout,
            &patch,
            &cert0,
            &guard,
        ),
        Err(DiscoveryPolicyUpgradeError::Activation(
            ActivationError::StaleSnapshot
        ))
    );
    assert_eq!(activator.active_policy_hash(), v0_h);
}

#[test]
fn pr31_isolated_held_out_sweeps_show_monotonic_fuel_reduction_across_discovered_generations() {
    let cas_dir = temp_cas("isolated_monotonic");
    let report =
        run_recursive_policy_evolution(&cas_dir, RecursiveEvolutionConfig::default())
            .expect("autonomous recursive evolution");

    let utility = DiscoveryUtilitySpec::default_pr31();
    let held_out = held_out_benchmark_suite();

    let s0 = run_policy_isolated("v0", &v0_uniform_policy_wasm(), &held_out, &utility, 0)
        .expect("v0 held-out");
    let s1 = run_policy_isolated(
        "discovered_gen1",
        &report.discovered_gen1_wasm,
        &held_out,
        &utility,
        1,
    )
    .expect("gen1 held-out");
    let s2 = run_policy_isolated(
        "discovered_gen2",
        &report.discovered_final_wasm,
        &held_out,
        &utility,
        3,
    )
    .expect("gen2 held-out");

    assert_eq!(s0.certified_jobs, 6);
    assert_eq!(s1.certified_jobs, 6);
    assert_eq!(s2.certified_jobs, 6);
    assert!(s1.probe_evaluations < s0.probe_evaluations);
    assert!(s1.total_proof_ops < s0.total_proof_ops);
    assert!(s2.total_proof_ops < s1.total_proof_ops);
    assert!(s1.total_sweep_fuel < s0.total_sweep_fuel);
    assert!(s2.total_sweep_fuel < s1.total_sweep_fuel);
    assert!(s1.mined_bridge_lemmas >= 1);
    assert!(s2.mined_bridge_lemmas >= 1);

    let _ = fs::remove_dir_all(&cas_dir);
}

#[test]
fn pr31_proof_of_autonomous_search_starts_from_v0_and_wins_across_multiple_seeds() {
    // 0. Strict held-out isolation enforcement: PolicySearchEngine must refuse held_out_benchmark_suite!
    {
        let utility = DiscoveryUtilitySpec::default_pr31();
        let train = training_discovery_suite();
        let held_out = held_out_benchmark_suite();
        let mut engine = PolicySearchEngine::new().expect("engine");
        let v0_wasm = v0_uniform_policy_wasm();
        let v0_sweep = engine
            .evaluate_baseline_uncapped("v0", &v0_wasm, &train, &utility, 0)
            .expect("v0 train sweep");
        let err = engine
            .search_generation(
                PolicyGenome::uniform_v0(),
                &v0_wasm,
                &v0_sweep,
                vec!["v0_uniform".to_owned()],
                &held_out,
                &utility,
                PolicySearchStageConfig {
                    generation: 1,
                    seed: TRAIN_POLICY_SEED,
                    candidate_budget: 8,
                    initial_mined_bucket: 0,
                    max_compression_pct: 15,
                    allow_context_specialization: false,
                    initial_candidate_fuel_cap: 155_000,
                    tactic_weight_trust_radius: 22,
                    random_probes_trust_radius: 32,
                },
            )
            .expect_err("PolicySearchEngine must strictly refuse held-out benchmark suite");
        assert!(err.contains("ISOLATION VIOLATION"));
    }

    let v0_expected_hash = sha256(&v0_uniform_policy_wasm());
    let seeds = [
        TRAIN_POLICY_SEED,
        0x1111_2222_3333_4444,
        0xDEAD_BEEF_CAFE_0001,
    ];
    let mut final_hashes = Vec::new();

    for (idx, &seed) in seeds.iter().enumerate() {
        let cas_dir = temp_cas(&format!("proof_of_search_seed_{idx}"));
        let cfg = RecursiveEvolutionConfig {
            search_seed: seed,
            ..RecursiveEvolutionConfig::default()
        };
        let report = run_recursive_policy_evolution(&cas_dir, cfg)
            .unwrap_or_else(|e| panic!("autonomous evolution failed for seed 0x{seed:x}: {e}"));

        // 1. Search starts strictly from v0_uniform.
        assert_eq!(report.seed, seed);
        assert_eq!(report.initial_policy_hash, v0_expected_hash);
        assert_eq!(report.upgrades.len(), 2);
        assert_eq!(
            report.upgrades[0]
                .search_telemetry
                .winning_mutation_lineage
                .first()
                .map(String::as_str),
            Some("v0_uniform")
        );

        // 2. Genuine budgeted search: >= 8 candidates evaluated per generation, elites admitted, real search fuel.
        for up in &report.upgrades {
            let st = &up.search_telemetry;
            assert!(
                st.candidates_evaluated >= 8,
                "seed 0x{seed:x} gen {} evaluated only {} (< 8)",
                up.generation,
                st.candidates_evaluated
            );
            assert!(st.candidates_proposed >= st.candidates_evaluated);
            assert!(st.candidates_admitted_to_elites >= 1);
            assert!(st.search_fuel_spent > 0);
            assert!(st.winning_mutation_lineage.len() >= 2);
            assert_eq!(up.overhead.training_discovery_fuel, st.search_fuel_spent);
            assert!(up.rollout_outcome.install_strictly_better());
        }
        assert!(report.total_candidates_evaluated >= 16);
        assert!(report.total_search_fuel_spent > 0);

        // 3. Discovered Gen-1 and Gen-2 policies have distinct hashes from v0_uniform and each other.
        let gen1_hash = report.upgrades[0].to_policy_hash;
        let gen2_hash = report.upgrades[1].to_policy_hash;
        assert_ne!(gen1_hash, v0_expected_hash);
        assert_ne!(gen2_hash, v0_expected_hash);
        assert_ne!(gen2_hash, gen1_hash);
        assert_eq!(gen2_hash, report.final_policy_hash);
        final_hashes.push(gen2_hash);

        // 4. Strictly beats v0_uniform on disjoint held-out suite (gen2 > gen1 > v0 on net horizon utility!).
        let inc = &report.held_out_incumbent_horizon;
        let g1 = &report.held_out_gen1_horizon;
        let g2 = &report.held_out_final_horizon;
        assert!(
            g1.total_horizon_utility > inc.total_horizon_utility,
            "seed 0x{seed:x}: gen1 ({}) must strictly beat v0 ({})",
            g1.total_horizon_utility,
            inc.total_horizon_utility
        );
        assert!(
            g2.total_horizon_utility > g1.total_horizon_utility,
            "seed 0x{seed:x}: gen2 ({}) must strictly beat gen1 ({})",
            g2.total_horizon_utility,
            g1.total_horizon_utility
        );
        assert!(
            g2.certified_plus_obligations_per_million_fuel
                > g1.certified_plus_obligations_per_million_fuel
        );
        assert!(
            g1.certified_plus_obligations_per_million_fuel
                > inc.certified_plus_obligations_per_million_fuel
        );

        // 5. Clean-slate genesis Core::replay + verify_activation_audit_log with 0 non-foundational axioms.
        assert_eq!(report.non_foundational_axioms, 0);
        assert_eq!(report.replayed_activations, 2);
        let replayed = Core::replay(&cas_dir).expect("genesis Core::replay");
        let verified_acts =
            verify_activation_audit_log(&replayed).expect("verify activation audit log");
        assert_eq!(verified_acts.len(), 2);
        assert_eq!(verified_acts[0].new_policy_hash, gen1_hash);
        assert_eq!(verified_acts[1].new_policy_hash, gen2_hash);

        let _ = fs::remove_dir_all(&cas_dir);
    }

    // Different seeds genuinely explore distinct autonomous policy solutions (not a hardcoded constant!).
    assert!(
        final_hashes.windows(2).any(|w| w[0] != w[1]),
        "different seeds should explore distinct policy parameterizations"
    );
}
