use std::collections::BTreeSet;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use archive_policy::{
    default_calibrated_band_for, default_calibration_band_manifest, emit_swar3_wasm,
    emit_unrolled_sep3_wasm, evaluate_submit_verdict, parse_json_value, profile_archive,
    resolve_checker_by_hash, resolve_checker_id_by_hash, verify_worker_upgrade_godel_switch,
    CalibrationBandManifest, CalibrationReport, CostModel, FamilyMeasurement, GenesisReplayStatus,
    GodelSwitchVerdict, MapElitesNiche, SubmitBaselineSnapshot, SubmitEvaluationInput,
    SubmitMetrics, SubmitMode, DEFAULT_SUBMIT_HORIZON_FUEL, FROZEN_SUBMIT_FAMILIES, SEP_BASES,
};
use archive_theories::prov_holw::{
    admit_checker_eval_rollout_switch_dominance, admit_prov_holw,
    build_k1_relative_soundness_holb,
};
use holw_core::core::Core;
use holw_core::hol::{HolArena, ProofOp, TermKind};
use holw_core::holb::encode_holb;
use holw_core::relation::{Relationship, ScoreRecord};
use holw_core::sha256::{sha256, Hash};
use holw_sdk::ProofBuilder;
use mini_rust_to_wasm::compile_file_to_wasm;

static TEST_SEQ: AtomicU64 = AtomicU64::new(0);

fn temp_dir(tag: &str) -> PathBuf {
    let n = TEST_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "wrela_pr46b_policy_{tag}_{}_{n}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn push_u32_leb(out: &mut Vec<u8>, mut v: u32) {
    loop {
        let b = (v & 0x7f) as u8;
        v >>= 7;
        if v == 0 {
            out.push(b);
            break;
        }
        out.push(b | 0x80);
    }
}

fn push_i32_leb(out: &mut Vec<u8>, val: i32) {
    let mut v = i64::from(val);
    loop {
        let mut b = (v & 0x7f) as u8;
        v >>= 7;
        let done = (v == 0 && (b & 0x40) == 0) || (v == -1 && (b & 0x40) != 0);
        if !done {
            b |= 0x80;
        }
        out.push(b);
        if done {
            break;
        }
    }
}

fn wrap_mem_check_module(body: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(b"\0asm\x01\0\0\0");
    // Type section: 1 type: (i32) -> (i32)
    out.extend_from_slice(&[1, 6, 1, 0x60, 1, 0x7f, 1, 0x7f]);
    // Function section: 1 func -> type 0
    out.extend_from_slice(&[3, 2, 1, 0]);
    // Memory section: 1 memory min=1 max=1
    out.extend_from_slice(&[5, 4, 1, 0x01, 1, 1]);
    // Export section: "check" -> func 0
    out.extend_from_slice(&[7, 9, 1, 5, b'c', b'h', b'e', b'c', b'k', 0x00, 0]);
    // Code section: 1 body
    let mut func_body = vec![0]; // 0 extra local decls
    func_body.extend_from_slice(body);
    func_body.push(0x0b); // end
    let mut sec = vec![1]; // 1 function body
    push_u32_leb(&mut sec, func_body.len() as u32);
    sec.extend_from_slice(&func_body);
    out.push(10);
    push_u32_leb(&mut out, sec.len() as u32);
    out.extend_from_slice(&sec);
    out
}

fn build_trivial_checker_wasm(tag_const: i32) -> Vec<u8> {
    let mut body = Vec::new();
    // if local.get 0 == tag_const -> return 1
    body.extend_from_slice(&[0x20, 0, 0x41]);
    push_i32_leb(&mut body, tag_const);
    body.extend_from_slice(&[0x46, 0x04, 0x40, 0x41, 1, 0x0f, 0x0b]);
    // if local.get 0 == tag_const + 1 -> return 0
    body.extend_from_slice(&[0x20, 0, 0x41]);
    push_i32_leb(&mut body, tag_const + 1);
    body.extend_from_slice(&[0x46, 0x04, 0x40, 0x41, 0, 0x0f, 0x0b]);
    // otherwise return 2 (Fallback)
    body.extend_from_slice(&[0x41, 2]);
    wrap_mem_check_module(&body)
}

fn register_bridge_checker(core: &mut Core, wasm: &[u8], tag_const: i32) -> (u32, Hash) {
    let h = admit_prov_holw(core).expect("admit prov_holw");
    let chash = core.put_wasm(wasm).expect("put wasm");
    core.allow_checker_bridge(chash);
    let accept_inp = vec![0u8; tag_const as usize];
    let reject_inp = vec![0u8; (tag_const + 1) as usize];
    let fallback_inp = vec![0u8; (tag_const + 2) as usize];
    let sound_holb = build_k1_relative_soundness_holb(
        &h,
        chash,
        &accept_inp,
        10_000,
        &reject_inp,
        &fallback_inp,
    )
    .expect("build bridge soundness");
    let sound_entry = core
        .admit(&sound_holb, Relationship::Theorem)
        .expect("admit soundness");
    let (switch_hash, _) = admit_checker_eval_rollout_switch_dominance(
        core, chash, [0u8; 32], 10_000, 10, 25, 4, 2, 4, 100, 1,
    )
    .expect("admit switch");
    let (cid, _) = core
        .register_checker(chash, sound_entry.thm_hash, switch_hash, 0)
        .expect("register checker");
    (cid, chash)
}

#[test]
fn dynamic_checker_hash_resolution_is_independent_of_registration_order() {
    let wasm_a = build_trivial_checker_wasm(40);
    let wasm_b = build_trivial_checker_wasm(44);
    let hash_a = sha256(&wasm_a);
    let hash_b = sha256(&wasm_b);
    assert_ne!(hash_a, hash_b);

    let mut cas1 = Core::in_memory();
    let (id_a1, _) = register_bridge_checker(&mut cas1, &wasm_a, 40);
    let (id_b1, _) = register_bridge_checker(&mut cas1, &wasm_b, 44);
    assert_eq!(id_a1, 1);
    assert_eq!(id_b1, 2);

    let mut cas2 = Core::in_memory();
    let (id_b2, _) = register_bridge_checker(&mut cas2, &wasm_b, 44);
    let (id_a2, _) = register_bridge_checker(&mut cas2, &wasm_a, 40);
    assert_eq!(id_b2, 1);
    assert_eq!(id_a2, 2);

    assert_eq!(resolve_checker_id_by_hash(&cas1, &hash_a), Some(1));
    assert_eq!(resolve_checker_id_by_hash(&cas1, &hash_b), Some(2));
    assert_eq!(resolve_checker_id_by_hash(&cas2, &hash_a), Some(2));
    assert_eq!(resolve_checker_id_by_hash(&cas2, &hash_b), Some(1));

    let reg_a1 = resolve_checker_by_hash(&cas1, &hash_a).expect("resolve A in cas1");
    let reg_a2 = resolve_checker_by_hash(&cas2, &hash_a).expect("resolve A in cas2");
    assert_eq!(reg_a1.checker_hash, hash_a);
    assert_eq!(reg_a2.checker_hash, hash_a);
    assert_ne!(reg_a1.checker_id, reg_a2.checker_id);

    assert_eq!(resolve_checker_id_by_hash(&cas1, &[0u8; 32]), None);
    assert_eq!(resolve_checker_id_by_hash(&cas1, &[0xAB; 32]), None);
}

#[test]
fn submit_gate_enforces_pareto_collapse_bridges_godel_switch_and_map_elites() {
    let base_fams = vec![
        FamilyMeasurement {
            family: "arith_simplify".to_owned(),
            score: 1.0,
            solved: 4,
            total: 4,
            sound: true,
        },
        FamilyMeasurement {
            family: "wasm_rewrite".to_owned(),
            score: 1.0,
            solved: 24,
            total: 24,
            sound: true,
        },
    ];
    let base_metrics = SubmitMetrics {
        exec_fuel: 50_000,
        check_fuel: 20_000,
        proof_ops: 500,
        code_size: 1_200,
    };
    let ok_replay = GenesisReplayStatus {
        ok: true,
        entries: 12,
        wasm_modules: 2,
        conditional_bridges: 0,
        error: None,
    };
    let empty_snap = SubmitBaselineSnapshot {
        suite: "heldout-v1".to_owned(),
        per_family: base_fams.clone(),
        metrics: base_metrics,
        thm_hashes: Vec::new(),
        checker_hashes: Vec::new(),
        niches: BTreeSet::new(),
        active_worker_hash: None,
        known_worker_hashes: Vec::new(),
    };

    // 1. Non-Pareto regression (faster exec_fuel, but code_size regresses) -> REJECT
    let non_pareto = evaluate_submit_verdict(SubmitEvaluationInput {
        suite: "heldout-v1".to_owned(),
        cas_dir: PathBuf::from("./cas"),
        requested_mode: SubmitMode::Upgrade,
        effective_mode: SubmitMode::Upgrade,
        has_upgrade_artifact: true,
        baseline_error: None,
        genesis_replay: ok_replay.clone(),
        before_families: base_fams.clone(),
        after_families: base_fams.clone(),
        before_metrics: base_metrics,
        after_metrics: SubmitMetrics {
            exec_fuel: 10_000,
            check_fuel: 20_000,
            proof_ops: 500,
            code_size: 2_400,
        },
        map_elites_niche: None,
        godel_switch: GodelSwitchVerdict {
            checked: true,
            verified: true,
            activated: true,
            install_lower_bound: 900,
            continue_upper_bound: 200,
            alpha_bps: 3035,
            detail: "ok".to_owned(),
        },
        new_thm_hashes: Vec::new(),
        cost_model: "throughput_x86".to_owned(),
        alpha_bps: 3035,
        resolved_checkers: Vec::new(),
        after_snapshot: empty_snap.clone(),
    });
    assert!(!non_pareto.accepted);
    assert!(!non_pareto.pareto_dominates);
    assert!(non_pareto.reason.contains("non_pareto_regression"));

    // 2. Family collapse -> REJECT
    let mut collapsed_fams = base_fams.clone();
    collapsed_fams[1].solved = 0;
    collapsed_fams[1].score = 0.0;
    let collapsed = evaluate_submit_verdict(SubmitEvaluationInput {
        suite: "heldout-v1".to_owned(),
        cas_dir: PathBuf::from("./cas"),
        requested_mode: SubmitMode::Upgrade,
        effective_mode: SubmitMode::Upgrade,
        has_upgrade_artifact: true,
        baseline_error: None,
        genesis_replay: ok_replay.clone(),
        before_families: base_fams.clone(),
        after_families: collapsed_fams,
        before_metrics: base_metrics,
        after_metrics: SubmitMetrics {
            exec_fuel: 10_000,
            check_fuel: 10_000,
            proof_ops: 100,
            code_size: 800,
        },
        map_elites_niche: None,
        godel_switch: GodelSwitchVerdict::skipped("skipped", 3035),
        new_thm_hashes: Vec::new(),
        cost_model: "throughput_x86".to_owned(),
        alpha_bps: 3035,
        resolved_checkers: Vec::new(),
        after_snapshot: empty_snap.clone(),
    });
    assert!(!collapsed.accepted);
    assert!(collapsed.reason.contains("family_collapse"));
    assert!(collapsed.per_family.iter().any(|f| f.collapsed));

    // 3. Conditional bridges > 0 -> REJECT
    let bridged = evaluate_submit_verdict(SubmitEvaluationInput {
        suite: "heldout-v1".to_owned(),
        cas_dir: PathBuf::from("./cas"),
        requested_mode: SubmitMode::Upgrade,
        effective_mode: SubmitMode::Upgrade,
        has_upgrade_artifact: true,
        baseline_error: None,
        genesis_replay: GenesisReplayStatus {
            ok: true,
            entries: 12,
            wasm_modules: 2,
            conditional_bridges: 1,
            error: None,
        },
        before_families: base_fams.clone(),
        after_families: base_fams.clone(),
        before_metrics: base_metrics,
        after_metrics: SubmitMetrics {
            exec_fuel: 10_000,
            check_fuel: 5_000,
            proof_ops: 100,
            code_size: 800,
        },
        map_elites_niche: None,
        godel_switch: GodelSwitchVerdict {
            checked: true,
            verified: true,
            activated: true,
            install_lower_bound: 900,
            continue_upper_bound: 200,
            alpha_bps: 3035,
            detail: "ok".to_owned(),
        },
        new_thm_hashes: Vec::new(),
        cost_model: "throughput_x86".to_owned(),
        alpha_bps: 3035,
        resolved_checkers: Vec::new(),
        after_snapshot: empty_snap.clone(),
    });
    assert!(!bridged.accepted);
    assert_eq!(bridged.conditional_bridges, 1);
    assert!(bridged.reason.contains("conditional_bridges_nonzero"));

    // 4. Genuine Pareto winner with REAL GodelSwitch + Activator::activate_with_pinned_anchor
    let v0_path =
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../archive/checkers/eq_checker_v0.rs");
    let v0_wasm = compile_file_to_wasm(&v0_path).expect("compile eq_checker_v0");
    let fast_wasm = emit_swar3_wasm(SEP_BASES[0], true, true).expect("emit swar3");
    let cm = CostModel::throughput_x86();
    let band = default_calibrated_band_for(&cm);

    let real_switch = verify_worker_upgrade_godel_switch(
        &v0_wasm,
        &fast_wasm,
        40_000,
        4_000,
        24,
        500,
        250,
        DEFAULT_SUBMIT_HORIZON_FUEL,
        &cm,
        &band,
        "v0_to_swar3",
    );
    assert!(real_switch.checked);
    assert!(
        real_switch.verified && real_switch.activated,
        "real GodelSwitch must verify & activate genuine speedup: {:?}",
        real_switch
    );
    assert!(real_switch.install_lower_bound > real_switch.continue_upper_bound);

    // Also confirm real GodelSwitch REJECTS a slower challenger (honest grounding!)
    let slow_switch = verify_worker_upgrade_godel_switch(
        &fast_wasm,
        &v0_wasm,
        4_000,
        40_000,
        24,
        500,
        250,
        DEFAULT_SUBMIT_HORIZON_FUEL,
        &cm,
        &band,
        "swar3_to_v0_regression",
    );
    assert!(slow_switch.checked);
    assert!(!slow_switch.verified);
    assert!(!slow_switch.activated);

    let winner = evaluate_submit_verdict(SubmitEvaluationInput {
        suite: "heldout-v1".to_owned(),
        cas_dir: PathBuf::from("./cas"),
        requested_mode: SubmitMode::Upgrade,
        effective_mode: SubmitMode::Upgrade,
        has_upgrade_artifact: true,
        baseline_error: None,
        genesis_replay: ok_replay.clone(),
        before_families: base_fams.clone(),
        after_families: base_fams.clone(),
        before_metrics: base_metrics,
        after_metrics: SubmitMetrics {
            exec_fuel: 4_000,
            check_fuel: 20_000,
            proof_ops: 500,
            code_size: fast_wasm.len() as u64,
        },
        map_elites_niche: None,
        godel_switch: real_switch,
        new_thm_hashes: Vec::new(),
        cost_model: cm.name.clone(),
        alpha_bps: band.alpha_bps,
        resolved_checkers: Vec::new(),
        after_snapshot: empty_snap.clone(),
    });
    assert!(winner.accepted, "winner rejected: {}", winner.reason);
    assert!(winner.pareto_dominates);
    assert!(winner.godel_switch.verified && winner.godel_switch.activated);

    // Verify JSON parses cleanly and baseline round-trips cleanly
    let json = winner.to_json();
    let parsed = parse_json_value(&json).expect("valid submit JSON");
    assert_eq!(parsed.as_obj().and_then(|o| o.get("accepted")).and_then(|v| v.as_bool()), Some(true));
    let roundtrip = SubmitBaselineSnapshot::from_json(&json).expect("parse submit JSON as baseline");
    assert_eq!(roundtrip.metrics.exec_fuel, 4_000);
    assert_eq!(roundtrip.per_family.len(), 2);

    // 5. MAP-Elites stepping-stone pure lemma admission -> ACCEPT
    let lemma_verdict = evaluate_submit_verdict(SubmitEvaluationInput {
        suite: "heldout-v1".to_owned(),
        cas_dir: PathBuf::from("./cas"),
        requested_mode: SubmitMode::Lemma,
        effective_mode: SubmitMode::Lemma,
        has_upgrade_artifact: false,
        baseline_error: None,
        genesis_replay: ok_replay,
        before_families: base_fams.clone(),
        after_families: base_fams,
        before_metrics: base_metrics,
        after_metrics: base_metrics,
        map_elites_niche: Some(MapElitesNiche {
            head_symbol: "wasm_step".to_owned(),
            term_depth_bucket: "d4_7".to_owned(),
            binder_arity: 2,
            novel: true,
            thm_hash: Some([0x11; 32]),
        }),
        godel_switch: GodelSwitchVerdict::skipped("pure lemma", band.alpha_bps),
        new_thm_hashes: vec![[0x11; 32]],
        cost_model: cm.name,
        alpha_bps: band.alpha_bps,
        resolved_checkers: Vec::new(),
        after_snapshot: empty_snap,
    });
    assert!(lemma_verdict.accepted);
    assert_eq!(lemma_verdict.reason, "map_elites_stepping_stone_accepted");

    let _ = emit_unrolled_sep3_wasm(SEP_BASES[0], false).expect("unrolled sep3 valid");
}

fn build_chain_refl_holb(lit: u32, extra_trans: usize) -> Vec<u8> {
    let mut a = HolArena::new();
    let t = a.intern_term(TermKind::U32Lit(lit));
    let mut ops = Vec::with_capacity(1 + extra_trans);
    ops.push(ProofOp::Refl(t));
    for i in 0..extra_trans {
        ops.push(ProofOp::Trans(i as u32, 0));
    }
    encode_holb(&a, &ops).expect("encode chain holb")
}

#[test]
fn profile_archive_ranks_injected_hog_fan_in_lemma_and_worst_score_family_first() {
    let dir = temp_dir("profile_rank");
    let mut core = Core::open(&dir).expect("open cas");

    // 1. Seed a heavily cited base theorem
    let base_holb = build_chain_refl_holb(999_001, 0);
    let base_entry = core
        .admit(&base_holb, Relationship::Theorem)
        .expect("admit base");

    // 2. Cite base_entry 12 times in distinct downstream theorems via RefThm
    for k in 0u32..12u32 {
        let mut a = HolArena::new();
        let b = a.ty_bool();
        let mut pb = ProofBuilder::new(&mut a);
        let r = pb.ref_thm(base_entry.thm_hash);
        let t = pb.arena_mut().intern_term(TermKind::U32Lit(100 + k));
        let rf = pb.refl(t);
        let _eq = pb.deduct(r, rf);
        let _ = b;
        let holb = pb.encode_holb().expect("encode citing holb");
        core.admit(&holb, Relationship::Theorem)
            .expect("admit citing thm");
    }

    // 3. Inject a 150-op replay hog theorem
    let hog_holb = build_chain_refl_holb(777_777, 149);
    let hog_entry = core
        .admit(&hog_holb, Relationship::Theorem)
        .expect("admit hog");

    // 4. Record score families with differing rejection/fallback rates
    core.record_score(ScoreRecord {
        module_hash: [1u8; 32],
        split: "healthy_family".to_owned(),
        solved: 10,
        total: 10,
        check_fuel: 500,
        note: "ok".to_owned(),
        ..ScoreRecord::default()
    })
    .expect("record healthy");
    core.record_score(ScoreRecord {
        module_hash: [2u8; 32],
        split: "failing_fallback_family".to_owned(),
        solved: 2,
        total: 10,
        check_fuel: 9_000,
        note: "checker returned fallback".to_owned(),
        ..ScoreRecord::default()
    })
    .expect("record failing");

    drop(core);

    let report1 = profile_archive(&dir, 5).expect("profile archive 1");
    let report2 = profile_archive(&dir, 5).expect("profile archive 2");
    assert_eq!(report1.to_json(), report2.to_json(), "profile JSON must be deterministic");

    assert_eq!(report1.total_entries, 14);
    assert_eq!(report1.conditional_bridges, 0);
    assert_eq!(
        report1.top_replay_hogs[0].entry_id, hog_entry.entry_id,
        "injected 150-op hog must rank #1"
    );
    assert_eq!(report1.top_replay_hogs[0].proof_ops, 150);

    assert_eq!(
        report1.top_fan_in_lemmas[0].thm_hash, base_entry.thm_hash,
        "heavily cited RefThm lemma must rank #1"
    );
    assert_eq!(report1.top_fan_in_lemmas[0].reuse_count, 12);
    assert!(!report1.top_fan_in_lemmas[0].canonical_statement.is_empty());

    assert_eq!(
        report1.family_stats.score_families[0].family,
        "failing_fallback_family"
    );
    assert_eq!(report1.family_stats.score_families[0].rejected, 8);
    assert_eq!(report1.family_stats.score_families[0].fallback_count, 1);

    let parsed = parse_json_value(&report1.to_json()).expect("valid profile JSON");
    assert_eq!(
        parsed
            .as_obj()
            .and_then(|o| o.get("total_entries"))
            .and_then(|v| v.as_u64()),
        Some(14)
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn perf_gate_profile_archive_1000_entries_under_250ms() {
    let dir = temp_dir("perf_1000");
    {
        let mut core = Core::open(&dir).expect("open 1000-entry cas");
        for i in 0u32..1000u32 {
            let extra = if i == 500 { 49 } else { (i % 4) as usize };
            let holb = build_chain_refl_holb(i, extra);
            core.admit(&holb, Relationship::Theorem)
                .expect("admit entry");
        }
    }

    const RUNS: usize = 7;
    let mut times_ms = Vec::with_capacity(RUNS);
    for _ in 0..RUNS {
        let t0 = Instant::now();
        let rep = profile_archive(&dir, 10).expect("profile 1000-entry cas");
        let ms = t0.elapsed().as_secs_f64() * 1_000.0;
        assert_eq!(rep.total_entries, 1000);
        assert_eq!(rep.top_replay_hogs[0].proof_ops, 50);
        times_ms.push(ms);
    }
    times_ms.sort_by(|a, b| a.total_cmp(b));
    let median = times_ms[RUNS / 2];
    println!(
        "PERF profile-archive (1000 entries, {RUNS} runs): median={median:.2}ms range=[{:.2}..{:.2}]ms",
        times_ms[0],
        times_ms[RUNS - 1]
    );
    if !cfg!(debug_assertions) {
        assert!(
            median <= 250.0,
            "profile-archive 1000-entry median {median:.2}ms exceeded 250ms gate"
        );
    }
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn submit_gate_rejects_lemma_mode_with_upgrade_artifact_and_invalid_baselines() {
    let fams: Vec<FamilyMeasurement> = FROZEN_SUBMIT_FAMILIES
        .iter()
        .map(|name| FamilyMeasurement {
            family: (*name).to_owned(),
            score: 1.0,
            solved: 4,
            total: 4,
            sound: true,
        })
        .collect();
    let metrics = SubmitMetrics {
        exec_fuel: 10_000,
        check_fuel: 10_000,
        proof_ops: 200,
        code_size: 500,
    };
    let ok_replay = GenesisReplayStatus {
        ok: true,
        entries: 10,
        wasm_modules: 2,
        conditional_bridges: 0,
        error: None,
    };
    let snap = SubmitBaselineSnapshot {
        suite: "heldout-v1".to_owned(),
        per_family: fams.clone(),
        metrics,
        thm_hashes: Vec::new(),
        checker_hashes: Vec::new(),
        niches: BTreeSet::new(),
        active_worker_hash: None,
        known_worker_hashes: Vec::new(),
    };

    // 1. `--mode lemma` with an upgrade artifact MUST be rejected immediately
    let lemma_bypass = evaluate_submit_verdict(SubmitEvaluationInput {
        suite: "heldout-v1".to_owned(),
        cas_dir: PathBuf::from("./cas"),
        requested_mode: SubmitMode::Lemma,
        effective_mode: SubmitMode::Lemma,
        has_upgrade_artifact: true,
        baseline_error: None,
        genesis_replay: ok_replay,
        before_families: fams.clone(),
        after_families: fams,
        before_metrics: metrics,
        after_metrics: SubmitMetrics {
            exec_fuel: 2_000,
            check_fuel: 10_000,
            proof_ops: 200,
            code_size: 400,
        },
        map_elites_niche: Some(MapElitesNiche {
            head_symbol: "wasm_step".to_owned(),
            term_depth_bucket: "d4_7".to_owned(),
            binder_arity: 1,
            novel: true,
            thm_hash: Some([0x22; 32]),
        }),
        godel_switch: GodelSwitchVerdict::skipped("bypass attempt", 3035),
        new_thm_hashes: vec![[0x22; 32]],
        cost_model: "throughput_x86".to_owned(),
        alpha_bps: 3035,
        resolved_checkers: Vec::new(),
        after_snapshot: snap.clone(),
    });
    assert!(!lemma_bypass.accepted);
    assert_eq!(lemma_bypass.reason, "lemma_mode_with_upgrade_artifact");
    assert!(parse_json_value(&lemma_bypass.to_json()).is_ok());

    // 2. Baseline suite & family validation rejects cross-suite, empty, missing, and extra families
    assert!(snap
        .validate_for_suite("heldout-v1", &FROZEN_SUBMIT_FAMILIES)
        .is_ok());
    assert!(snap
        .validate_for_suite("other-suite", &FROZEN_SUBMIT_FAMILIES)
        .is_err());

    let mut missing_fam = snap.clone();
    missing_fam.per_family.pop();
    assert!(missing_fam
        .validate_for_suite("heldout-v1", &FROZEN_SUBMIT_FAMILIES)
        .is_err());

    let mut extra_fam = snap.clone();
    extra_fam.per_family.push(FamilyMeasurement {
        family: "rogue_family".to_owned(),
        score: 1.0,
        solved: 1,
        total: 1,
        sound: true,
    });
    assert!(extra_fam
        .validate_for_suite("heldout-v1", &FROZEN_SUBMIT_FAMILIES)
        .is_err());

    // Empty `per_family` and missing `suite` rejected by `SubmitBaselineSnapshot::from_json`
    assert!(SubmitBaselineSnapshot::from_json(r#"{"suite":"heldout-v1","per_family":[]}"#).is_err());
    assert!(SubmitBaselineSnapshot::from_json(
        r#"{"per_family":[{"family":"arith_simplify","after":1.0,"total":4,"after_solved":4}]}"#
    )
    .is_err());
}

#[test]
fn submit_gate_strict_rfc8259_json_numbers_and_exact_u64() {
    // Malformed RFC 8259 numbers MUST be rejected by `parse_json_value`
    for bad in ["1.", "0001", "-01", "00", "1e", "1E+", "1e-", "-", "-.5", ".5", "1.e2"] {
        let err = parse_json_value(bad);
        assert!(
            err.is_err(),
            "expected strict RFC 8259 parser to reject `{bad}`, got {err:?}"
        );
    }

    // Valid floats and overflowing scientific notation MUST NOT silently coerce to u64
    for non_u64 in ["1e30", "1.0", "1.5", "-1", "-0", "18446744073709551616"] {
        let val = parse_json_value(non_u64)
            .unwrap_or_else(|e| panic!("valid JSON number `{non_u64}` failed to parse: {e}"));
        assert_eq!(
            val.as_u64(),
            None,
            "`{non_u64}` must not parse as exact u64 (got {:?})",
            val.as_u64()
        );
    }

    // Exact unsigned 64-bit integers parse losslessly (including 0 and u64::MAX)
    assert_eq!(parse_json_value("0").unwrap().as_u64(), Some(0));
    assert_eq!(parse_json_value("42").unwrap().as_u64(), Some(42));
    assert_eq!(
        parse_json_value("18446744073709551615").unwrap().as_u64(),
        Some(u64::MAX)
    );
    assert_eq!(parse_json_value("-42").unwrap().as_i64(), Some(-42));
    assert_eq!(parse_json_value("1.5").unwrap().as_f64(), Some(1.5));

    // Baseline JSON with `1e30` metric fails cleanly rather than saturating to u64::MAX
    let bad_baseline = r#"{
        "suite": "heldout-v1",
        "exec_fuel": {"after": 1e30},
        "per_family": [{"family": "arith_simplify", "after": 1.0, "after_solved": 4, "total": 4}]
    }"#;
    assert!(SubmitBaselineSnapshot::from_json(bad_baseline).is_err());
}

#[test]
fn cost_model_json_parser_depth_guard_and_manifest_integrity_invariants() {
    // 1. 20,000-deep nested `[` and `{` return clean Err with zero stack overflow
    let deep_arr = "[".repeat(20_000);
    let err_rep = CalibrationReport::from_json(&deep_arr)
        .expect_err("20000-deep array must fail without stack overflow");
    assert!(
        err_rep.contains("JSON nesting depth exceeded"),
        "unexpected error: {err_rep}"
    );
    let err_man = CalibrationBandManifest::from_json(&deep_arr)
        .expect_err("20000-deep array must fail manifest parse without stack overflow");
    assert!(
        err_man.contains("JSON nesting depth exceeded"),
        "unexpected error: {err_man}"
    );

    let deep_obj = format!("{}{}", "{\"a\":".repeat(20_000), "0");
    let err_obj = CalibrationBandManifest::from_json(&deep_obj)
        .expect_err("20000-deep object must fail without stack overflow");
    assert!(
        err_obj.contains("JSON nesting depth exceeded"),
        "unexpected error: {err_obj}"
    );

    // 2. Default bundled manifest passes tightened `verify_integrity`
    let base = default_calibration_band_manifest().expect("default_band.json must be valid");
    base.verify_integrity().expect("default manifest integrity ok");

    // 3. Tampering `total_pairs_evaluated`, `discarded_noisy_pairs`, or `alpha_bps < max(cell_p99)`
    //    is rejected by `verify_integrity` even after recomputing `snapshot_hash`!
    let mut bad_pairs = base.clone();
    bad_pairs.total_pairs_evaluated += 1;
    bad_pairs.snapshot_hash = bad_pairs.compute_snapshot_hash();
    assert!(
        bad_pairs
            .verify_integrity()
            .expect_err("mismatched total_pairs_evaluated must fail")
            .contains("total_pairs_evaluated")
    );

    let mut bad_discarded = base.clone();
    bad_discarded.discarded_noisy_pairs += 1;
    bad_discarded.snapshot_hash = bad_discarded.compute_snapshot_hash();
    assert!(
        bad_discarded
            .verify_integrity()
            .expect_err("mismatched discarded_noisy_pairs must fail")
            .contains("discarded_noisy_pairs")
    );

    let mut bad_alpha = base.clone();
    bad_alpha.alpha_bps = bad_alpha.alpha_bps.saturating_sub(1);
    bad_alpha.snapshot_hash = bad_alpha.compute_snapshot_hash();
    assert!(
        bad_alpha
            .verify_integrity()
            .expect_err("alpha_bps < max(cell_p99_alpha_bps) must fail")
            .contains("cell_p99_alpha_bps")
    );
}
