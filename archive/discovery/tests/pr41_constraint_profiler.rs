//! PR-41 integration, negative-control, trust-boundary, and performance tests
//! for `wrela check` BFS diagnostics and the offline counterfactual constraint
//! profiler.

use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use archive_discovery::{
    apply_unified_diff, check_wrela_file, check_wrela_source, evaluate_relaxation_proposal,
    profile_wrela_constraints, CandidateRelaxationProposal, ConstraintProfilerBudget,
    DiagnosticKind, MachineCheckConfig,
};
use archive_policy::{
    default_calibrated_band_for, validate_advisory_relaxation, AdvisoryRelaxationGateError,
    AdvisoryRelaxationGateInput, CasStoreIntegritySnapshot, CostModel,
};
use archive_provers::{
    prove_durable_before_reply_relaxation, verify_relaxation_proof_claim_isolated,
    RelaxationProofClaim,
};
use holw_core::core::Core;
use holw_core::sha256::to_hex;
use wrela_ir::{compile_wrela_source, EffectEquivContract};

static TEST_SEQ: AtomicU64 = AtomicU64::new(0);

fn temp_dir(tag: &str) -> PathBuf {
    let n = TEST_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("wrela_pr41_{tag}_{}_{n}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn repo_machine(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../archive/machines")
        .join(name)
}

const OVERSPECIFIED_DURABLE_STORE_SRC: &str = r#"machine DurableStore {
  type Key = 0..63
  type Val = U32
  type ReqId = U32

  state lsn: U32 = 0
  state durable_lsn: U32 = 0
  state pending_count: U32 = 0
  state kv: Map<Key, Val> = {}
  state durable_kv: Map<Key, Val> = {}

  effect WalAppend(lsn: U32, key: Key, val: Val)
  effect Fsync(upto_lsn: U32)
  effect Respond(req_id: ReqId, status: U32)

  view committed_lsn: U32 = durable_lsn
  view inflight_writes: U32 = pending_count
  view current_lsn: U32 = lsn

  invariant durable_never_exceeds_lsn: durable_lsn <= lsn

  on write(req_id: ReqId, key: Key, val: Val) {
    next lsn = lsn + 1
    next pending_count = pending_count + 1
    next kv[key] = val
    emit WalAppend(lsn + 1, key, val)
    emit Fsync(lsn + 1)
    reply Pending
  }

  on fsync_done(upto_lsn: U32) {
    require upto_lsn <= lsn else InvalidLsn
    next durable_lsn = if upto_lsn > durable_lsn then upto_lsn else durable_lsn
    next pending_count = if upto_lsn >= lsn then 0 else lsn - upto_lsn
    next durable_kv = kv
    emit Respond(upto_lsn, 1)
    reply Acked
  }

  on crash() {
    next lsn = durable_lsn
    next pending_count = 0
    next kv = durable_kv
    reply Recovered
  }
}

deploy DurableStore on wasm.mem {
  require code_size <= 8 KiB
  minimize fsync_count over burst_wal_trace within 10_000_000 fuel
}
"#;

const OVERSPECIFIED_RENDERER_SRC: &str = r#"machine Renderer {
  type Coord = 0..1279
  type Row = 0..1023
  type Color = U32

  buffer framebuffer: U32[1310720]

  state frame_id: U32 = 0
  state width: U32 = 1280
  state height: U32 = 1024
  state bg_color: Color = 0
  state sprite_x: U32 = 0
  state sprite_y: U32 = 0
  state sprite_w: U32 = 64
  state sprite_h: U32 = 64
  state sprite_color: Color = 0

  effect PresentFrame(frame_id: U32, width: U32, height: U32, dirty_x: U32, dirty_y: U32, dirty_w: U32, dirty_h: U32)

  view current_frame: U32 = frame_id
  view fb_width: U32 = width
  view fb_height: U32 = height

  invariant sprite_in_bounds_x: sprite_x + sprite_w <= width
  invariant sprite_in_bounds_y: sprite_y + sprite_h <= height

  on draw_rect(x: U32, y: U32, w: U32, h: U32, color: Color) {
    require x + w <= width else OutOfBounds
    require y + h <= height else OutOfBounds
    next frame_id = frame_id + 1
    next sprite_x = x
    next sprite_y = y
    next sprite_w = w
    next sprite_h = h
    next sprite_color = color
    emit PresentFrame(frame_id + 1, width, height, 0, 0, width, height)
    reply Presented
  }

  on clear(color: Color) {
    next frame_id = frame_id + 1
    next bg_color = color
    emit PresentFrame(frame_id + 1, width, height, 0, 0, width, height)
    reply Cleared
  }
}

deploy Renderer on wasm.mem {
  require code_size <= 8 KiB
  require memory <= 6 MiB
  minimize frame_fuel over sparse_frame_trace within 100_000_000 fuel
}
"#;

#[test]
fn reference_machines_pass_wrela_check_cleanly() {
    for fname in [
        "seats.wrela",
        "store.wrela",
        "universe.wrela",
        "durable_store.wrela",
        "renderer.wrela",
    ] {
        let rep = check_wrela_file(&repo_machine(fname), MachineCheckConfig::default())
            .unwrap_or_else(|e| panic!("check {fname}: {e}"));
        assert!(
            rep.ok,
            "reference machine {fname} must pass check cleanly, got: {}",
            rep.to_text()
        );
        assert!(rep.diagnostics.is_empty());
        assert_eq!(rep.schema_version, 1);
        assert!(rep.states_explored >= 1);
        let json = rep.to_json();
        assert!(json.contains(r#""schema_version":1"#));
        assert!(json.contains(r#""ok":true"#));
        assert!(json.contains(r#""diagnostics":[]"#));
    }
}

#[test]
fn neg1_missing_require_guard_reports_exact_span_and_shortest_trace() {
    // Missing `require id in tasks else Missing` on `assign` causes a runtime map lookup failure
    // at trace depth 1 (and NOT depth 0!).
    let missing_guard_src = r#"machine BrokenStore {
  type Id = 0..7
  type User = 0..3
  type Task = { owner: User, done: Bool }
  state tasks: Map<Id, Task> = {}
  on put(id: Id, task: Task) {
    next tasks[id] = task
    reply Stored
  }
  on assign(id: Id, owner: User) {
    next tasks[id] = { owner: owner, done: tasks[id].done }
    reply Assigned
  }
}
"#;
    let rep = check_wrela_source(
        "broken_store.wrela",
        missing_guard_src,
        MachineCheckConfig::default(),
    );
    assert!(!rep.ok);
    let diag = rep
        .diagnostics
        .iter()
        .find(|d| d.kind == DiagnosticKind::MissingRequireGuard)
        .expect("missing_require_guard diagnostic");
    assert_eq!(diag.clause_name, "assign");
    assert_eq!(diag.span.file, "broken_store.wrela");
    assert_eq!(diag.span.line, 11, "exact line of unguarded `next tasks[id]`");
    assert!(diag.span.source_line.contains("tasks[id].done"));
    assert_eq!(
        diag.counterexample_trace.len(),
        1,
        "shortest failing trace has exact length 1 (depth 0 cannot fail)"
    );
    assert_eq!(diag.counterexample_trace[0].event, "assign");

    // Verify no shorter trace (depth 0) triggers the violation!
    let depth0 = check_wrela_source(
        "broken_store.wrela",
        missing_guard_src,
        MachineCheckConfig {
            max_depth: 0,
            ..MachineCheckConfig::default()
        },
    );
    assert!(
        depth0.ok,
        "depth 0 must NOT trigger violation, confirming len=1 is strictly shortest"
    );

    // Also verify missing `require upto_lsn <= lsn` on DurableStore!
    let unguarded_ds = OVERSPECIFIED_DURABLE_STORE_SRC
        .replace("    require upto_lsn <= lsn else InvalidLsn\n", "");
    let ds_rep = check_wrela_source(
        "unguarded_ds.wrela",
        &unguarded_ds,
        MachineCheckConfig::default(),
    );
    assert!(!ds_rep.ok);
    assert!(ds_rep
        .diagnostics
        .iter()
        .any(|d| d.kind == DiagnosticKind::MissingRequireGuard
            && d.clause_name == "fsync_done"
            && d.counterexample_trace.len() == 1));
}

#[test]
fn neg2_broken_state_invariant_reports_exact_span_and_shortest_trace() {
    // Guard allows count < 5, but invariant demands count <= 2 -> shortest violation is exact length 3!
    let broken_inv_src = r#"machine BoundedCounter {
  state count: U32 = 0
  invariant max_two: count <= 2
  on inc() {
    require count < 5 else Full
    next count = count + 1
    reply Ok
  }
  on reset() {
    next count = 0
    reply Reset
  }
}
"#;
    let rep = check_wrela_source(
        "bounded_counter.wrela",
        broken_inv_src,
        MachineCheckConfig::default(),
    );
    assert!(!rep.ok);
    let diag = rep
        .diagnostics
        .iter()
        .find(|d| d.kind == DiagnosticKind::InvariantViolation)
        .expect("invariant_violation diagnostic");
    assert_eq!(diag.clause_name, "max_two");
    assert_eq!(diag.span.file, "bounded_counter.wrela");
    assert_eq!(diag.span.line, 3, "exact line of `invariant max_two`");
    assert!(diag.span.source_line.contains("invariant max_two: count <= 2"));
    assert_eq!(
        diag.counterexample_trace.len(),
        3,
        "shortest failing trace is [inc(), inc(), inc()] (len=3)"
    );
    assert!(diag
        .counterexample_trace
        .iter()
        .all(|s| s.event == "inc"));

    // Prove no shorter trace (max_depth = 2) triggers the invariant violation!
    let depth2 = check_wrela_source(
        "bounded_counter.wrela",
        broken_inv_src,
        MachineCheckConfig {
            max_depth: 2,
            ..MachineCheckConfig::default()
        },
    );
    assert!(
        depth2.ok,
        "no trace of length <= 2 violates `count <= 2`, confirming len=3 is strictly shortest"
    );
}

#[test]
fn neg3_neg4_neg5_rejects_unsafe_unproved_and_noop_relaxations() {
    let band = default_calibrated_band_for(&CostModel::throughput_x86());
    let budget = ConstraintProfilerBudget::default();

    // Negative Control 3a: Unsafe premature Respond(Ok) before fsync_done across crash MUST reject!
    let err_prem = evaluate_relaxation_proposal(
        "overspec_ds.wrela",
        OVERSPECIFIED_DURABLE_STORE_SRC,
        &CandidateRelaxationProposal::UnsafePrematureRespondBeforeFsync,
        &band,
        budget,
    )
    .expect_err("premature Respond(Ok) relaxation must be rejected");
    assert!(
        matches!(err_prem, AdvisoryRelaxationGateError::SafetyInvariantViolated { .. }),
        "expected SafetyInvariantViolated, got: {err_prem}"
    );

    // Negative Control 3b: Dropping Fsync across crash MUST reject!
    let err_drop = evaluate_relaxation_proposal(
        "overspec_ds.wrela",
        OVERSPECIFIED_DURABLE_STORE_SRC,
        &CandidateRelaxationProposal::UnsafeDropFsyncAcrossCrash,
        &band,
        budget,
    )
    .expect_err("dropping Fsync relaxation must be rejected");
    assert!(
        matches!(err_drop, AdvisoryRelaxationGateError::SafetyInvariantViolated { .. }),
        "expected SafetyInvariantViolated, got: {err_drop}"
    );

    // Negative Control 3c: Dropping a load-bearing conjunct guard that breaks a state invariant MUST reject!
    let load_bearing_guard_src = r#"machine SafeCap {
  state count: U32 = 0
  invariant bounded: count <= 2
  on add(n: U32) {
    require count + n <= 2 and n <= 1 else TooBig
    next count = count + n
    reply Ok
  }
}
"#;
    let err_guard = evaluate_relaxation_proposal(
        "safe_cap.wrela",
        load_bearing_guard_src,
        &CandidateRelaxationProposal::ConjunctGuardDrop {
            event_name: "add".to_owned(),
            guard_index: 0,
            keep_left: false, // drops `count + n <= 2`, keeping only `n <= 1` -> breaks `count <= 2`!
        },
        &band,
        budget,
    )
    .expect_err("dropping load-bearing conjunct breaking invariant must be rejected");
    assert!(
        matches!(err_guard, AdvisoryRelaxationGateError::SafetyInvariantViolated { .. }),
        "expected SafetyInvariantViolated, got: {err_guard}"
    );

    // Negative Control 4: Missing / forged C_strict ==> C_weak HOL-W proof MUST reject!
    let err_gen = evaluate_relaxation_proposal(
        "overspec_ds.wrela",
        OVERSPECIFIED_DURABLE_STORE_SRC,
        &CandidateRelaxationProposal::MissingGeneralizationProof {
            weak_clause: "forged_relaxation".to_owned(),
        },
        &band,
        budget,
    )
    .expect_err("forged generalization proof must be rejected");
    assert!(
        matches!(
            err_gen,
            AdvisoryRelaxationGateError::MissingOrInvalidGeneralizationProof { .. }
        ),
        "expected MissingOrInvalidGeneralizationProof, got: {err_gen}"
    );

    // Also test valid proof bundle with tampered generalization hash directly at Layer 2 gate.
    let valid_bundle = prove_durable_before_reply_relaxation(8).expect("valid proof");
    let mut bad_hash = valid_bundle.generalization_thm_hash;
    bad_hash[0] ^= 0x01;
    let err_tampered = validate_advisory_relaxation(&AdvisoryRelaxationGateInput {
        candidate_id: "tampered_gen_hash",
        safety_invariants_preserved: true,
        safety_violation_reason: None,
        generalization_thm_hash: bad_hash,
        generalization_holb: &valid_bundle.generalization_holb,
        safety_thm_hash: valid_bundle.safety_thm_hash,
        safety_holb: &valid_bundle.safety_holb,
        distinguishing_trace_len: 3,
        distinguishing_delta_nonempty: true,
        unified_diff: "--- a/x\n+++ b/x\n@@ -1,1 +1,1 @@\n-a\n+b\n",
    })
    .expect_err("tampered generalization_thm_hash must be rejected");
    assert!(matches!(
        err_tampered,
        AdvisoryRelaxationGateError::MissingOrInvalidGeneralizationProof { .. }
    ));

    // Negative Control 5: Equivalent no-op relaxation lacking a concrete distinguishing trace MUST reject!
    let err_noop = evaluate_relaxation_proposal(
        "overspec_ds.wrela",
        OVERSPECIFIED_DURABLE_STORE_SRC,
        &CandidateRelaxationProposal::EquivalentNoOpExact,
        &band,
        budget,
    )
    .expect_err("no-op equivalent relaxation without observable delta must be rejected");
    assert!(
        matches!(
            err_noop,
            AdvisoryRelaxationGateError::MissingDistinguishingTrace { .. }
        ),
        "expected MissingDistinguishingTrace, got: {err_noop}"
    );
}

#[test]
fn neg6_constraint_profiler_makes_zero_writes_to_cas_and_never_invokes_activator() {
    let cas_dir = temp_dir("cas_immutability");
    // Seed a real CAS directory with ledger.jsonl, scores.jsonl, and blobs/.
    {
        let mut core = Core::open(&cas_dir).expect("open seeded cas");
        let _ = archive_theories::effects::admit_effects_theory(&mut core)
            .expect("seed effects theory");
    }
    let before = CasStoreIntegritySnapshot::capture(&cas_dir).expect("capture before");
    assert!(before.exists);
    assert!(before.files.contains_key("ledger.jsonl"));

    let band = default_calibrated_band_for(&CostModel::throughput_x86());
    let report = profile_wrela_constraints(
        "overspecified_durable_store.wrela",
        OVERSPECIFIED_DURABLE_STORE_SRC,
        &band,
        ConstraintProfilerBudget::default(),
    )
    .expect("profile overspecified DurableStore");

    assert!(report.boundary.diagnostic_only);
    assert!(!report.boundary.ledger_mutated);
    assert!(!report.boundary.activator_invoked);
    assert!(!report.relaxations.is_empty());

    // Assert exact byte-for-byte SHA-256 identity of every file in the CAS directory!
    before
        .verify_unmutated(&cas_dir)
        .expect("constraint profiler must make ZERO writes to CAS directory");

    let _ = fs::remove_dir_all(&cas_dir);
}

#[test]
fn synthesizes_proved_relaxations_distinguishing_traces_and_valid_patches_within_budget() {
    let band = default_calibrated_band_for(&CostModel::throughput_x86());

    // 1. Overspecified DurableStore -> durable_before_reply(max_batch_ticks = 8)
    let ds_budget = ConstraintProfilerBudget {
        max_fuel: 10_000_000,
        max_wall_ms: 5_000,
        max_candidates: 4,
    };
    let ds_rep = profile_wrela_constraints(
        "overspecified_durable_store.wrela",
        OVERSPECIFIED_DURABLE_STORE_SRC,
        &band,
        ds_budget,
    )
    .expect("profile overspecified DurableStore");
    assert!(ds_rep.budget.within_budget);
    assert!(ds_rep.budget.used_fuel <= ds_budget.max_fuel);
    assert_eq!(ds_rep.relaxations.len(), 1);
    let ds_rel = &ds_rep.relaxations[0];
    assert_eq!(
        ds_rel.weak_clause,
        "effect_equiv durable_before_reply(max_batch_ticks = 8)"
    );
    assert!(ds_rel.effect_reduction_ratio >= 6.0);
    assert_eq!(ds_rel.distinguishing_trace.strict_fsync_count, Some(2));
    assert_eq!(ds_rel.distinguishing_trace.weak_fsync_count, Some(1));
    assert!(ds_rel.distinguishing_trace.has_observable_delta());

    // Independently verify both admitted theorem hashes!
    let proof_bundle = prove_durable_before_reply_relaxation(8).expect("re-prove dbr(8)");
    assert_eq!(
        ds_rel.generalization_thm_hash,
        proof_bundle.generalization_thm_hash
    );
    assert_eq!(ds_rel.safety_thm_hash, proof_bundle.safety_thm_hash);
    verify_relaxation_proof_claim_isolated(&RelaxationProofClaim::from(&proof_bundle))
        .expect("independent verification");

    // Apply unified diff cleanly and confirm patched .wrela compiles & checks!
    let patched_ds = apply_unified_diff(OVERSPECIFIED_DURABLE_STORE_SRC, &ds_rel.unified_diff)
        .expect("apply DurableStore unified diff");
    let patched_prog = compile_wrela_source(&patched_ds).expect("compile patched DurableStore");
    assert_eq!(
        patched_prog.effective_effect_equiv("DurableStore"),
        EffectEquivContract::DurableBeforeReply { max_batch_ticks: 8 }
    );
    let patched_check = check_wrela_source(
        "patched_durable_store.wrela",
        &patched_ds,
        MachineCheckConfig::default(),
    );
    assert!(patched_check.ok);

    // 2. Overspecified Renderer -> dirty_rect(pixel_tolerance = 0)
    let r_budget = ConstraintProfilerBudget {
        max_fuel: 50_000_000,
        max_wall_ms: 5_000,
        max_candidates: 4,
    };
    let r_rep = profile_wrela_constraints(
        "overspecified_renderer.wrela",
        OVERSPECIFIED_RENDERER_SRC,
        &band,
        r_budget,
    )
    .expect("profile overspecified Renderer");
    assert!(r_rep.budget.within_budget);
    assert!(r_rep.budget.used_fuel <= r_budget.max_fuel);
    assert_eq!(r_rep.relaxations.len(), 1);
    let r_rel = &r_rep.relaxations[0];
    assert_eq!(
        r_rel.weak_clause,
        "effect_equiv dirty_rect(pixel_tolerance = 0)"
    );
    assert!(r_rel.effect_reduction_ratio >= 2.0);
    assert!(r_rel.distinguishing_trace.has_observable_delta());

    let patched_r = apply_unified_diff(OVERSPECIFIED_RENDERER_SRC, &r_rel.unified_diff)
        .expect("apply Renderer unified diff");
    let patched_r_prog = compile_wrela_source(&patched_r).expect("compile patched Renderer");
    assert_eq!(
        patched_r_prog.effective_effect_equiv("Renderer"),
        EffectEquivContract::DirtyRect { pixel_tolerance: 0 }
    );

    // 3. Redundant conjunct guard weakening on a general machine!
    let redundant_guard_src = r#"machine FlexCap {
  state count: U32 = 0
  invariant bounded: count <= 3
  on add(n: U32) {
    require count + n <= 3 and n <= 1 else Rejected
    next count = count + n
    reply Ok
  }
}
"#;
    let g_rep = profile_wrela_constraints(
        "flex_cap.wrela",
        redundant_guard_src,
        &band,
        ConstraintProfilerBudget::default(),
    )
    .expect("profile FlexCap");
    assert_eq!(g_rep.relaxations.len(), 1);
    assert_eq!(
        g_rep.relaxations[0].weak_clause,
        "require ((count + n) <= 3) else Rejected"
    );
    let patched_g = apply_unified_diff(redundant_guard_src, &g_rep.relaxations[0].unified_diff)
        .expect("apply FlexCap diff");
    assert!(check_wrela_source("flex_cap.wrela", &patched_g, MachineCheckConfig::default()).ok);

    println!(
        "PR41_RELAXATIONS ds_gen={} ds_safety={} ds_reduction={:.2}x | renderer_gen={} renderer_safety={} renderer_reduction={:.2}x",
        to_hex(&ds_rel.generalization_thm_hash),
        to_hex(&ds_rel.safety_thm_hash),
        ds_rel.effect_reduction_ratio,
        to_hex(&r_rel.generalization_thm_hash),
        to_hex(&r_rel.safety_thm_hash),
        r_rel.effect_reduction_ratio,
    );
}

#[test]
fn perf_check_and_profiler_stay_within_release_gates() {
    const RUNS: usize = 9;
    let machines = [
        "seats.wrela",
        "store.wrela",
        "universe.wrela",
        "durable_store.wrela",
        "renderer.wrela",
    ];
    for fname in machines {
        let path = repo_machine(fname);
        let mut samples = Vec::with_capacity(RUNS);
        for _ in 0..RUNS {
            let t0 = Instant::now();
            let rep = check_wrela_file(&path, MachineCheckConfig::default()).expect("check");
            assert!(rep.ok);
            let _json = rep.to_json();
            samples.push(t0.elapsed().as_nanos() as f64 / 1e6);
        }
        samples.sort_by(|a, b| a.total_cmp(b));
        let med = samples[RUNS / 2];
        println!(
            "PR41_CHECK_PERF {fname:<20} runs={RUNS} median_ms={med:.3} range=[{:.3}..{:.3}]",
            samples[0],
            samples[RUNS - 1]
        );
        if !cfg!(debug_assertions) {
            assert!(
                med <= 100.0,
                "wrela check --json exceeded 100ms gate on {fname}: {med:.3}ms"
            );
        }
    }
}
