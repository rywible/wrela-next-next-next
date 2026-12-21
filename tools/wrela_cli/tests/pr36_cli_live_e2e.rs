use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering as AtomicOrdering};

use archive_policy::risk_ledger::admit_probability_theories;
use archive_policy::{
    derive_sz_challenges_from_digest, reconstruct_risk_ledger_summary,
    verify_activation_audit_log, ActivationMode, ActivationPatch, ActivationSnapshot, Activator,
    CasStoreIntegritySnapshot, ContinuationRollout, CoreAdmitObligation, DyadicRisk,
    EscalationJobStatus, EscalationTrigger, MigrationProofStatus, Obligation, OsHostEntropy,
    PatchKind, ProbabilisticCheckerKind, ProbabilisticPromotionEvidence, ProofScope,
    RiskPolicySpec, RolloutDeployment, SwitchCertificate, WasmAbi,
};
use archive_prelude::admit_prelude;
use archive_provers::{build_fresh_sz_target_5var_deg4, prove_schwartz_zippel_certified};
use holw_core::core::Core;
use holw_core::hol::{HolArena, TermKind};
use holw_core::relation::{Relationship, ALLOWED_FOUNDATIONAL_AXIOMS};
use holw_core::sha256::Hash;
use holw_sdk::detwasm::{eval_module_bytes, parse_det_wasm, Val, VmOutcome};
use holw_sdk::{
    mk_c_and, mk_conj_list, mk_eval_eq_term, mk_le32_input, ProofBuilder, WasmBuilder,
};

const WRELA_BIN: &str = env!("CARGO_BIN_EXE_wrela");
const CLI_E2E_SPEC_CONST_ID: u32 = 0x2000_9937;
static TEMP_COUNTER: AtomicU64 = AtomicU64::new(0);

fn fresh_temp_dir(tag: &str) -> PathBuf {
    let n = TEMP_COUNTER.fetch_add(1, AtomicOrdering::Relaxed);
    let pid = std::process::id();
    let dir = std::env::temp_dir().join(format!("wrela_pr36_cli_live_{tag}_{pid}_{n}"));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp cas dir");
    dir
}

fn emit_inc_worker_wasm(pad_nops: usize) -> Vec<u8> {
    let mut wb = WasmBuilder::with_export("check");
    wb.local_get(0);
    for _ in 0..pad_nops {
        wb.i32_const(0).i32_add();
    }
    wb.i32_const(1).i32_add();
    wb.finish_narrow_verified().expect("valid narrow wasm")
}

fn dummy_policy_wasm(val: i32) -> Vec<u8> {
    let mut wb = WasmBuilder::with_export("check");
    wb.i32_const(val);
    wb.finish_narrow_verified().expect("valid narrow wasm")
}

fn admit_candidate_module_binding(
    core: &mut Core,
    cand_hash: Hash,
    fuel: u64,
    target_bound_thm_hash: Hash,
) -> Hash {
    let prelude = admit_prelude(core).expect("admit prelude");
    let wasm = core.get_wasm(&cand_hash).expect("get cand wasm");
    let parsed = parse_det_wasm(&wasm).expect("parse cand wasm");
    let outcome = eval_module_bytes(&parsed, &[0u8; 4], fuel).outcome;
    let bind_holb = {
        let mut arena = HolArena::new();
        let ty_h = arena.ty_hash();
        let m_lit = arena.intern_term(TermKind::HashLit(cand_hash));
        let inp = arena.intern_bytes(&[0u8; 4]);
        let f_lit = arena.intern_term(TermKind::U64Lit(fuel));
        let ev_tm = mk_eval_eq_term(&mut arena, m_lit, inp, f_lit, outcome);
        let tgt_lit = arena.intern_term(TermKind::HashLit(target_bound_thm_hash));
        let tag_tm = arena.mk_eq_typed(ty_h, tgt_lit, tgt_lit);
        let mut pb = ProofBuilder::new(&mut arena);
        let truth_step = pb.ref_thm(prelude.refs.truth);
        let and_def_step = pb.ref_thm(prelude.refs.and_def);
        let ev_step = pb.wasm_eval(cand_hash, vec![0u8; 4], fuel);
        let tag_step = pb.refl(tgt_lit);
        let _ = pb.conj(ev_step, ev_tm, tag_step, tag_tm, truth_step, and_def_step);
        pb.encode_holb().expect("encode candidate binding holb")
    };
    match core.admit(&bind_holb, Relationship::Theorem) {
        Ok(e) => e.thm_hash,
        Err(holw_core::core::CoreError::DuplicateEntry(h)) => h,
        Err(e) => panic!("admit candidate binding theorem: {e}"),
    }
}

fn admit_io_table_spec(core: &mut Core, spec_const_id: u32, cases: &[(u32, u32)]) -> Hash {
    let _ = admit_prelude(core).expect("admit prelude");
    let holb = {
        let mut arena = HolArena::new();
        let ty_h = arena.ty_hash();
        let ty_u64 = arena.ty_u64();
        let m = arena.mk_bvar(1, ty_h);
        let f = arena.mk_bvar(0, ty_u64);
        let mut eqs = Vec::with_capacity(cases.len());
        for &(inp_w, out_w) in cases {
            let inp = mk_le32_input(&mut arena, inp_w);
            eqs.push(mk_eval_eq_term(
                &mut arena,
                m,
                inp,
                f,
                VmOutcome::Ok(Some(Val::I32(out_w))),
            ));
        }
        let body = mk_conj_list(&mut arena, &eqs).expect("conj");
        let abs_f = arena.mk_abs(ty_u64, body);
        let rhs = arena.mk_abs(ty_h, abs_f);
        let mut pb = ProofBuilder::new(&mut arena);
        pb.def_const(spec_const_id, 0, rhs);
        pb.encode_holb().expect("encode io spec")
    };
    core.admit(&holb, Relationship::Theorem)
        .expect("admit io spec")
        .thm_hash
}

fn admit_io_table_implements(
    core: &mut Core,
    spec_const_id: u32,
    spec_hash: Hash,
    wasm: &[u8],
    cases: &[(u32, u32)],
    fuel: u64,
) -> (Hash, Hash) {
    let prelude = admit_prelude(core).expect("admit prelude");
    let mod_hash = core.put_wasm(wasm).expect("put wasm");
    let parsed = parse_det_wasm(wasm).expect("parse wasm");
    for &(inp_w, out_w) in cases {
        let run = eval_module_bytes(&parsed, &inp_w.to_le_bytes(), fuel);
        assert_eq!(run.outcome, VmOutcome::Ok(Some(Val::I32(out_w))));
    }

    let impl_holb = {
        let mut arena = HolArena::new();
        let ty_b = arena.ty_bool();
        let ty_h = arena.ty_hash();
        let ty_u64 = arena.ty_u64();
        let m_lit = arena.intern_term(TermKind::HashLit(mod_hash));
        let f_lit = arena.intern_term(TermKind::U64Lit(fuel));

        let m_bv = arena.mk_bvar(1, ty_h);
        let f_bv = arena.mk_bvar(0, ty_u64);
        let mut spec_eqs = Vec::with_capacity(cases.len());
        let mut body_m_eqs = Vec::with_capacity(cases.len());
        for &(inp_w, out_w) in cases {
            let inp = mk_le32_input(&mut arena, inp_w);
            spec_eqs.push(mk_eval_eq_term(
                &mut arena,
                m_bv,
                inp,
                f_bv,
                VmOutcome::Ok(Some(Val::I32(out_w))),
            ));
            body_m_eqs.push(mk_eval_eq_term(
                &mut arena,
                m_lit,
                inp,
                f_bv,
                VmOutcome::Ok(Some(Val::I32(out_w))),
            ));
        }
        let spec_body = mk_conj_list(&mut arena, &spec_eqs).expect("conj");
        let spec_abs_f = arena.mk_abs(ty_u64, spec_body);
        let spec_rhs = arena.mk_abs(ty_h, spec_abs_f);

        let body_m = mk_conj_list(&mut arena, &body_m_eqs).expect("conj");
        let mid_abs = arena.mk_abs(ty_u64, body_m);

        let c = arena.mk_const(spec_const_id, Vec::new());
        let cm = arena.mk_app(c, m_lit);
        let spec_app = arena.mk_app(cm, f_lit);

        let mut pb = ProofBuilder::new(&mut arena);
        let sdef = pb.ref_thm(spec_hash);
        let rm = pb.refl(m_lit);
        let c1 = pb.mk_comb(sdef, rm);
        let b1 = pb.beta_reduce(spec_rhs, m_lit);
        let t1 = pb.trans(c1, b1);
        let rf = pb.refl(f_lit);
        let c2 = pb.mk_comb(t1, rf);
        let b2 = pb.beta_reduce(mid_abs, f_lit);
        let unfold = pb.trans(c2, b2);

        let truth_step = pb.ref_thm(prelude.refs.truth);
        let and_def_step = pb.ref_thm(prelude.refs.and_def);
        let mut eval_steps = Vec::with_capacity(cases.len());
        for &(inp_w, out_w) in cases {
            let ev = pb.wasm_eval(mod_hash, inp_w.to_le_bytes().to_vec(), fuel);
            let inp = mk_le32_input(pb.arena_mut(), inp_w);
            let term = mk_eval_eq_term(
                pb.arena_mut(),
                m_lit,
                inp,
                f_lit,
                VmOutcome::Ok(Some(Val::I32(out_w))),
            );
            eval_steps.push((ev, term));
        }
        let conj_step = {
            let mut iter = eval_steps.into_iter().rev();
            let (mut acc_step, mut acc_tm) = iter.next().expect("non-empty cases");
            for (lhs_step, lhs_tm) in iter {
                acc_step = pb.conj(lhs_step, lhs_tm, acc_step, acc_tm, truth_step, and_def_step);
                acc_tm = mk_c_and(pb.arena_mut(), lhs_tm, acc_tm);
            }
            acc_step
        };
        let fold = pb.sym(unfold, spec_app, ty_b);
        let _ = pb.eq_mp(fold, conj_step);
        pb.encode_holb().expect("encode impl holb")
    };
    let impl_thm = core
        .admit(
            &impl_holb,
            Relationship::Implements {
                spec_hash,
                module_hash: mod_hash,
            },
        )
        .expect("admit implements")
        .thm_hash;
    (mod_hash, impl_thm)
}

#[allow(clippy::too_many_arguments)]
fn build_io_table_refines_holb(
    core: &mut Core,
    spec_const_id: u32,
    old_mod: Hash,
    old_fuel: u64,
    old_impl_thm: Hash,
    new_mod: Hash,
    new_fuel: u64,
    new_impl_thm: Hash,
) -> Vec<u8> {
    let prelude = admit_prelude(core).expect("admit prelude");
    let mut arena = HolArena::new();
    let om = arena.intern_term(TermKind::HashLit(old_mod));
    let of = arena.intern_term(TermKind::U64Lit(old_fuel));
    let nm = arena.intern_term(TermKind::HashLit(new_mod));
    let nf = arena.intern_term(TermKind::U64Lit(new_fuel));
    let c = arena.mk_const(spec_const_id, Vec::new());
    let p_old = {
        let a = arena.mk_app(c, om);
        arena.mk_app(a, of)
    };
    let p_new = {
        let a = arena.mk_app(c, nm);
        arena.mk_app(a, nf)
    };
    let mut pb = ProofBuilder::new(&mut arena);
    let truth_step = pb.ref_thm(prelude.refs.truth);
    let and_def_step = pb.ref_thm(prelude.refs.and_def);
    let s_old = pb.ref_thm(old_impl_thm);
    let s_new = pb.ref_thm(new_impl_thm);
    let _ = pb.conj(s_old, p_old, s_new, p_new, truth_step, and_def_step);
    pb.encode_holb().expect("encode refines holb")
}

fn default_deploy() -> RolloutDeployment {
    RolloutDeployment {
        check_overhead_fuel: 16,
        search_step_fuel: 100,
        cert_check_fuel: 100,
        migration_fuel: 50,
        install_fuel: 100,
        workload_cost_per_job: 1_000,
        job_reward: 1,
    }
}

fn run_wrela_checked(args: &[&str]) -> String {
    let out = Command::new(WRELA_BIN)
        .args(args)
        .output()
        .unwrap_or_else(|e| panic!("failed to execute {WRELA_BIN} {args:?}: {e}"));
    assert!(
        out.status.success(),
        "wrela {:?} exited with {:?}\nstdout:\n{}\nstderr:\n{}",
        args,
        out.status.code(),
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8(out.stdout).expect("utf-8 stdout")
}

#[test]
fn pr36_cli_live_e2e_promotion_fallback_escalation_and_replay() {
    assert!(
        Path::new(WRELA_BIN).is_file(),
        "CARGO_BIN_EXE_wrela must point to a compiled wrela binary: {WRELA_BIN}"
    );

    let cas_dir = fresh_temp_dir("full");
    let cas_arg = cas_dir.to_string_lossy().into_owned();
    let seats_path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../specs/contracts/seats.wrela");
    let seats_arg = seats_path.to_string_lossy().into_owned();

    let mut core = Core::open(&cas_dir).expect("open fresh temp CAS");

    // Step 1: Cold-install an eps=0 deductive incumbent in the fresh CAS.
    let cases = [(0u32, 1u32), (1u32, 2u32), (41u32, 42u32)];
    let spec_hash = admit_io_table_spec(&mut core, CLI_E2E_SPEC_CONST_ID, &cases);
    let inc_wasm = emit_inc_worker_wasm(4);
    let cand_wasm = emit_inc_worker_wasm(0);
    let (inc_hash, inc_impl) = admit_io_table_implements(
        &mut core,
        CLI_E2E_SPEC_CONST_ID,
        spec_hash,
        &inc_wasm,
        &cases,
        64,
    );
    let cand_hash = core.put_wasm(&cand_wasm).expect("put cand wasm");
    let pol_hash = core.put_wasm(&dummy_policy_wasm(7)).expect("put pol wasm");

    let budget = DyadicRisk::from_neg_log2(128);
    let policy = RiskPolicySpec::new(1_000_000, budget.clone(), 5_000, 128).unwrap();
    let snap0 = ActivationSnapshot::from_core(&core, inc_hash, pol_hash, 0, 20_000_000);
    let mut act = Activator::new(snap0, vec![1])
        .with_risk_policy(policy)
        .unwrap();

    let cold_ob = Obligation::for_io_table(
        "inc_worker".to_owned(),
        WasmAbi::Narrow,
        CLI_E2E_SPEC_CONST_ID,
        &cases,
        None,
        None,
        inc_hash,
        64,
        64,
    )
    .unwrap();
    let cold_rec = act
        .cold_install(
            &mut core,
            "cli_e2e_cold_deductive".to_owned(),
            inc_hash,
            MigrationProofStatus::NotRequired,
            &cold_ob,
        )
        .expect("cold install eps=0 incumbent");
    assert_eq!(cold_rec.activation_mode, ActivationMode::ColdInstall);

    // Step 2: Admit real PR-35 probability theories, commit candidate, draw OS entropy,
    //         prove a 5-variable degree-4 Schwartz-Zippel target at eps <= 2^-128 bound
    //         to the exact post-commit challenge_digest, and promote under ProbabilisticBound(128).
    let prob_th = admit_probability_theories(&mut core).expect("admit PR-35 theories");
    let commitment = act
        .commit_candidate(&core, cand_hash)
        .expect("commit candidate");
    let mut os_entropy = OsHostEntropy;
    let receipt = act
        .draw_host_challenge(&commitment, &mut os_entropy)
        .expect("draw OS host challenge");

    let (p_expr, q_expr) = build_fresh_sz_target_5var_deg4();
    let challenges = derive_sz_challenges_from_digest(&receipt.challenge_digest, 65_521, 5, 10);
    let sz_cert = prove_schwartz_zippel_certified(
        &mut core,
        &prob_th,
        &p_expr,
        &q_expr,
        65_521,
        5,
        4,
        10,
        128,
        &challenges,
        10_000_000,
    )
    .expect("prove real PR-35 Schwartz-Zippel at 2^-128");
    assert_eq!(sz_cert.eps_den_pow2, 128);
    admit_candidate_module_binding(&mut core, cand_hash, 64, sz_cert.target_bound_thm_hash);

    let prob_ob = Obligation::for_probabilistic_bound(
        "inc_worker".to_owned(),
        128,
        WasmAbi::Narrow,
        cand_hash,
        64,
        64,
        sz_cert.soundness_thm_hash,
        sz_cert.target_bound_thm_hash,
        sz_cert.wasm_eval_thm_hash,
        sz_cert.wasm_hash,
        receipt.challenge_digest,
        "pr35_sz_5var_deg4_2m128".to_owned(),
    )
    .unwrap();
    let prob_ev = ProbabilisticPromotionEvidence {
        checker_kind: ProbabilisticCheckerKind::SchwartzZippel,
        max_eps_neg_log2: 128,
        blast_radius: 1_000,
        soundness_thm_hash: sz_cert.soundness_thm_hash,
        target_bound_thm_hash: sz_cert.target_bound_thm_hash,
        wasm_eval_thm_hash: sz_cert.wasm_eval_thm_hash,
        checker_wasm_hash: sz_cert.wasm_hash,
        challenge_receipt: receipt,
    };

    act.sync_observation(&core, 0, act.snapshot().remaining_horizon);
    let snap1 = act.snapshot().clone();
    let deploy = default_deploy();
    let rollout = ContinuationRollout::for_worker_upgrade(1_000, 400, 64, 100, 50, 100);
    let patch_prob = ActivationPatch {
        candidate_module_hash: cand_hash,
        label: "cli_e2e_prob_sz_2m128".to_owned(),
        kind: PatchKind::WorkerUpgrade,
        migration_status: MigrationProofStatus::NotRequired,
    };
    let out1 = rollout.evaluate(&deploy, &snap1);
    let cert1 =
        SwitchCertificate::issue_with_obligation(&snap1, &patch_prob, &out1, &prob_ob).unwrap();
    let prob_rec = act
        .activate_probabilistic(
            &mut core,
            &deploy,
            &rollout,
            &patch_prob,
            &cert1,
            &prob_ob,
            &prob_ev,
            None,
            None,
        )
        .expect("promote under ProbabilisticBound(128)");
    assert_eq!(
        prob_rec.activation_mode,
        ActivationMode::ProbabilisticPromotion
    );
    assert_eq!(act.active_module_hash(), cand_hash);
    assert_eq!(act.risk_ledger().unwrap().cumulative_risk, budget);

    // Step 3: Risk cap reached -> automatic audited fallback to eps=0 + queued escalation job.
    let (fb_rec, queued_job) = act
        .enforce_risk_ceiling_or_fallback(
            &mut core,
            "cli_e2e_risk_cap_fallback".to_owned(),
            None,
            None,
            ProofScope::FiniteDomain,
        )
        .expect("enforce risk ceiling")
        .expect("risk ceiling must trigger fallback");
    assert_eq!(fb_rec.activation_mode, ActivationMode::RiskFallbackToDeductive);
    assert_eq!(fb_rec.new_module_hash, inc_hash);
    assert_eq!(
        queued_job.trigger_reason,
        EscalationTrigger::CumulativeRiskCeiling
    );
    assert_eq!(queued_job.status, EscalationJobStatus::Queued);

    // Mid-flight mandatory live `wrela` CLI checks (never skipped!).
    let mid_snap = CasStoreIntegritySnapshot::capture(&cas_dir).expect("mid cas snapshot");
    let mid_replay = run_wrela_checked(&["replay", "--cas", &cas_arg]);
    assert!(mid_replay.contains("REPLAY_OK"));
    assert!(mid_replay.contains("risk_budget_ok=true"));
    assert!(mid_replay.contains("active_mode=risk_fallback_to_deductive"));
    assert!(mid_replay.contains("escalations=queued:1,discharged:0"));

    let mid_explain_json = run_wrela_checked(&["explain", &seats_arg, "--json", "--cas", &cas_arg]);
    assert!(mid_explain_json.contains(r#""active_incumbent_mode":"risk_fallback_to_deductive""#));
    assert!(mid_explain_json.contains(r#""cumulative_risk_used":"2^-128""#));
    assert!(mid_explain_json.contains(r#""remaining_risk_budget":"0""#));
    mid_snap
        .verify_unmutated(&cas_dir)
        .expect("mid-flight CLI replay/explain must not mutate CAS");

    // Step 4: Discharge real deductive eps=0 HOL-W proof and re-promote candidate!
    let (_, cand_impl) = admit_io_table_implements(
        &mut core,
        CLI_E2E_SPEC_CONST_ID,
        spec_hash,
        &cand_wasm,
        &cases,
        64,
    );
    let clean_refines_holb = build_io_table_refines_holb(
        &mut core,
        CLI_E2E_SPEC_CONST_ID,
        inc_hash,
        64,
        inc_impl,
        cand_hash,
        64,
        cand_impl,
    );
    let ded_ob = Obligation::for_io_table(
        "inc_worker".to_owned(),
        WasmAbi::Narrow,
        CLI_E2E_SPEC_CONST_ID,
        &cases,
        Some(inc_hash),
        Some(64),
        cand_hash,
        64,
        64,
    )
    .unwrap();
    act.sync_observation(&core, 0, act.snapshot().remaining_horizon);
    let snap2 = act.snapshot().clone();
    let patch_ded = ActivationPatch {
        candidate_module_hash: cand_hash,
        label: "cli_e2e_escalated_deductive".to_owned(),
        kind: PatchKind::WorkerUpgrade,
        migration_status: MigrationProofStatus::NotRequired,
    };
    let out2 = rollout.evaluate(&deploy, &snap2);
    let cert2 =
        SwitchCertificate::issue_with_obligation(&snap2, &patch_ded, &out2, &ded_ob).unwrap();
    let (repro_rec, discharged_job) = act
        .repromote_escalated_deductive(
            &mut core,
            &deploy,
            &rollout,
            &patch_ded,
            &cert2,
            Some(CoreAdmitObligation {
                holb: &clean_refines_holb,
                relationship: ded_ob.expected_relationship(),
            }),
            &ded_ob,
            queued_job.job_id,
            None,
            None,
        )
        .expect("repromote escalated deductive");
    assert_eq!(
        repro_rec.activation_mode,
        ActivationMode::DeductiveEscalationRepromote
    );
    assert_eq!(act.active_module_hash(), cand_hash);
    assert!(matches!(
        discharged_job.status,
        EscalationJobStatus::Discharged { .. }
    ));
    assert_eq!(act.risk_ledger().unwrap().cumulative_risk, DyadicRisk::zero());

    // Step 5: Final mandatory live `wrela` CLI checks (`replay`, `explain`, `explain --json`)
    //         AND full in-process `Core::replay(&cas_dir)` from genesis!
    let final_snap = CasStoreIntegritySnapshot::capture(&cas_dir).expect("final cas snapshot");

    let replay_out = run_wrela_checked(&["replay", "--cas", &cas_arg]);
    assert!(replay_out.contains("REPLAY_OK"));
    assert!(replay_out.contains("risk_budget_ok=true"));
    assert!(replay_out.contains("active_mode=deductive_escalation_repromote"));
    assert!(replay_out.contains("escalations=queued:0,discharged:1"));

    let explain_txt = run_wrela_checked(&["explain", &seats_arg, "--cas", &cas_arg]);
    assert!(explain_txt.contains("Verified Risk Ledger & Proof Scope"));
    assert!(explain_txt.contains("ProbabilisticBound(128)"));
    assert!(explain_txt.contains("remaining_risk_budget: 2^-128"));
    assert!(explain_txt.contains("proved_eps: eps=0"));

    let explain_json = run_wrela_checked(&["explain", &seats_arg, "--json", "--cas", &cas_arg]);
    assert!(explain_json.contains(r#""risk_ledger":{"has_risk_ledger":true"#));
    assert!(explain_json.contains(r#""proved_eps":"eps=0""#));
    assert!(explain_json.contains(r#""proved_eps":"eps<=2^-128""#));
    assert!(explain_json.contains(r#""remaining_risk_budget":"2^-128""#));
    assert!(
        explain_json.contains(r#""active_incumbent_mode":"deductive_escalation_repromote""#)
    );

    final_snap
        .verify_unmutated(&cas_dir)
        .expect("final CLI replay/explain must not mutate CAS");

    let replayed = Core::replay(&cas_dir).expect("Core::replay from genesis");
    assert_eq!(replayed.entries().len(), core.entries().len());
    assert_eq!(replayed.wasm_count(), core.wasm_count());
    for entry in replayed.entries() {
        assert_eq!(
            entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS,
            0,
            "zero non-foundational axioms permitted"
        );
    }
    let recs = verify_activation_audit_log(&replayed).expect("verify_activation_audit_log");
    assert_eq!(recs.len(), 4);
    assert_eq!(recs[0].activation_mode, ActivationMode::ColdInstall);
    assert_eq!(recs[1].activation_mode, ActivationMode::ProbabilisticPromotion);
    assert_eq!(recs[2].activation_mode, ActivationMode::RiskFallbackToDeductive);
    assert_eq!(
        recs[3].activation_mode,
        ActivationMode::DeductiveEscalationRepromote
    );
    let summary = reconstruct_risk_ledger_summary(&replayed).expect("reconstruct risk summary");
    assert!(summary.has_risk_ledger);
    assert!(summary.risk_budget_ok);
    assert_eq!(summary.cumulative_risk_used, DyadicRisk::zero());
    assert_eq!(summary.remaining_risk_budget, Some(budget));
    assert!(summary.queued_escalation_jobs.is_empty());
    assert_eq!(summary.discharged_escalation_jobs.len(), 1);
    assert_eq!(summary.deployed_artifacts.len(), 4);

    let _ = fs::remove_dir_all(&cas_dir);
}
