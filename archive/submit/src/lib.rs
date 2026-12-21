#![forbid(unsafe_code)]

use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::time::Instant;

use archive_policy::{
    assert_disjoint_corpora, certify_and_admit_checker, decide_switch_from_training,
    evaluate_checker_on_corpus, execute_horizon_decision, held_out_pairs, mine_all_families,
    precheck_against_prepared, prepare_verification_domain, project_switch_from_training,
    project_switch_overhead_costs, render_reject_all_source, render_train_overfitter_source,
    render_unsound_x0_only_source, run_levin_search, search_best_challenger,
    switch_overhead_costs, training_pairs, verify_checker_exhaustive_65536, ActivationError,
    ArchivePlanEntry, ArchivePrimitiveIndex, CandidateFamily, CertContext, CheckerStack,
    ContinuationRollout, CorpusEval, CostBreakdown, DeploymentConstraints, EmitterKind,
    FrictionNote, HorizonArmResult, HorizonDecision, HorizonEvaluation, LevinSearchConfig,
    LevinSearchReport, ParetoArchive, PlanMetrics, RolloutDeployment, TrainingHorizonProjection,
    VerifiedChecker, CHECKER_FUEL,
};
use archive_prelude::admit_prelude;
use holw_core::core::Core;
use holw_core::relation::{AdmitEntry, Relationship, ScoreRecord, ALLOWED_FOUNDATIONAL_AXIOMS};
use holw_core::sha256::{sha256, to_hex, Hash};
use mini_rust_to_wasm::{
    admit_eq_checker_spec, compile_file_to_wasm, compile_source_to_wasm, load_eq_checker_spec,
};

pub const DEFAULT_H_SHORT: u64 = 1_450_000;
pub const DEFAULT_H_LONG: u64 = 4_000_000;

#[derive(Debug, Clone)]
pub struct SubmitConfig {
    pub cas_dir: PathBuf,
    pub spec_path: PathBuf,
    pub checker_v0_path: PathBuf,
    pub h_short: u64,
    pub h_long: u64,
}

impl SubmitConfig {
    pub fn with_defaults(cas_dir: PathBuf) -> Self {
        Self {
            cas_dir,
            spec_path: resolve_repo_file("specs/contracts/eq_checker.rs"),
            checker_v0_path: resolve_repo_file("archive/checkers/eq_checker_v0.rs"),
            h_short: DEFAULT_H_SHORT,
            h_long: DEFAULT_H_LONG,
        }
    }
}

pub fn resolve_repo_file(rel: &str) -> PathBuf {
    let direct = PathBuf::from(rel);
    if direct.is_file() {
        return direct;
    }
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(rel)
}

#[derive(Debug, Clone)]
pub struct NegativeControlSummary {
    pub reject_all_train_equiv: usize,
    pub reject_all_precheck_rejected: bool,
    pub unsound_false_accepts: usize,
    pub unsound_precheck_rejected: bool,
    pub overfitter_train_correct: usize,
    pub overfitter_held_out_equiv: usize,
}

#[derive(Debug, Clone)]
pub struct SubmitReport {
    pub spec_thm_hash: Hash,
    pub incumbent_hash: Hash,
    pub challenger_label: String,
    pub challenger_hash: Hash,
    pub candidates_evaluated: usize,
    pub baseline_train: CorpusEval,
    pub challenger_train: CorpusEval,
    pub baseline_held_out: CorpusEval,
    pub challenger_held_out: CorpusEval,
    pub projected_switch_upfront: CostBreakdown,
    pub switch_upfront: CostBreakdown,
    pub short_projection: TrainingHorizonProjection,
    pub short_promoted: bool,
    pub short_active_hash: Hash,
    pub short_refines_entries: usize,
    pub short_train: HorizonEvaluation,
    pub short_held_out: HorizonEvaluation,
    pub long_projection: TrainingHorizonProjection,
    pub long_promoted: bool,
    pub long_active_hash: Hash,
    pub long_refines_entries: usize,
    pub long_train: HorizonEvaluation,
    pub long_held_out: HorizonEvaluation,
    pub negative_controls: NegativeControlSummary,
    pub fallback_count: usize,
    pub ledger_entries: usize,
    pub wasm_modules: usize,
    pub max_non_foundational_axioms: u32,
    pub total_wall_ns: u64,
}

fn count_refines_entries(entries: &[AdmitEntry]) -> usize {
    entries
        .iter()
        .filter(|e| matches!(e.relationship, Relationship::Refines { .. }))
        .count()
}

fn opposite_decision(d: HorizonDecision) -> HorizonDecision {
    match d {
        HorizonDecision::ContinueIncumbent => HorizonDecision::Switch,
        HorizonDecision::Switch => HorizonDecision::ContinueIncumbent,
    }
}

fn record_arm_score(
    core: &mut Core,
    module_hash: Hash,
    split: &str,
    arm: &HorizonArmResult,
    wall_ns: u64,
    note: String,
) -> Result<(), String> {
    core.record_score(ScoreRecord {
        module_hash,
        split: split.to_owned(),
        solved: arm.useful_checked_results,
        total: arm.useful_checked_results,
        search_fuel: arm.costs.search_fuel,
        cert_prod_fuel: arm.costs.cert_prod_fuel,
        check_fuel: arm.costs.check_fuel,
        archive_fuel: arm.costs.archive_fuel,
        install_fuel: arm.costs.install_fuel,
        wall_ns,
        note,
    })
    .map_err(|e| format!("record_score({split}): {e}"))
}

const SUBMIT_SWITCH_CHECK_OVERHEAD_FUEL: u64 = 64;

fn build_submit_switch_gate(
    incumbent_sweep_fuel: u64,
    challenger_sweep_fuel: u64,
    pairs_per_sweep: u64,
    upfront: CostBreakdown,
) -> (RolloutDeployment, ContinuationRollout) {
    let cert_and_search = upfront
        .search_fuel
        .saturating_add(upfront.cert_prod_fuel)
        .saturating_add(upfront.check_fuel);
    let deployment = RolloutDeployment {
        check_overhead_fuel: SUBMIT_SWITCH_CHECK_OVERHEAD_FUEL,
        search_step_fuel: upfront.search_fuel,
        cert_check_fuel: upfront
            .cert_prod_fuel
            .saturating_add(upfront.check_fuel),
        migration_fuel: upfront.archive_fuel,
        install_fuel: upfront.install_fuel,
        workload_cost_per_job: (incumbent_sweep_fuel / pairs_per_sweep.max(1)).max(1),
        job_reward: 1,
    };
    let rollout = ContinuationRollout::for_worker_upgrade(
        incumbent_sweep_fuel,
        challenger_sweep_fuel,
        pairs_per_sweep,
        cert_and_search,
        upfront.archive_fuel,
        upfront.install_fuel,
    );
    (deployment, rollout)
}

pub fn run_submit_pipeline(cfg: &SubmitConfig) -> Result<SubmitReport, String> {
    let t_start = Instant::now();

    let train = training_pairs();
    let held_out = held_out_pairs();
    assert_disjoint_corpora(&train, &held_out)?;
    let pairs_per_sweep = train.len() as u64;

    let mut core = Core::open(&cfg.cas_dir).map_err(|e| format!("Core::open: {e}"))?;
    let prelude = admit_prelude(&mut core).map_err(|e| format!("admit_prelude: {e}"))?;

    let spec = load_eq_checker_spec(&cfg.spec_path).map_err(|e| format!("load spec: {e}"))?;
    let spec_thm_hash =
        admit_eq_checker_spec(&mut core, &spec).map_err(|e| format!("admit spec: {e}"))?;

    let prepared = prepare_verification_domain(&mut core, &train)?;
    let cert_ctx = CertContext {
        prelude: &prelude,
        spec: &spec,
        prepared: &prepared,
    };

    let v0_wasm = compile_file_to_wasm(&cfg.checker_v0_path)
        .map_err(|e| format!("compile eq_checker_v0: {e}"))?;
    let incumbent = certify_and_admit_checker(
        &mut core,
        &cert_ctx,
        "eq_checker_v0".to_owned(),
        v0_wasm,
        None,
    )?;
    let mut stack = CheckerStack::new(incumbent.clone());

    let search = search_best_challenger(&incumbent.wasm, &train)?;
    let challenger_candidate_hash = sha256(&search.winner.wasm);

    let projected_switch_upfront = project_switch_overhead_costs(
        search.total_search_fuel,
        &incumbent,
        &search.winner.wasm,
        &search.winner.train_eval,
        &cert_ctx,
    )?;
    let mut switch_upfront = projected_switch_upfront;
    let mut promoted_challenger: Option<VerifiedChecker> = None;

    let short_projection = project_switch_from_training(
        cfg.h_short,
        search.baseline_train.total_fuel,
        search.winner.train_eval.total_fuel,
        pairs_per_sweep,
        projected_switch_upfront,
    );
    let short_decision = decide_switch_from_training(
        cfg.h_short,
        search.baseline_train.total_fuel,
        search.winner.train_eval.total_fuel,
        pairs_per_sweep,
        projected_switch_upfront,
    );
    debug_assert_eq!(short_decision, short_projection.decision);

    let (switch_deployment, switch_rollout) = build_submit_switch_gate(
        search.baseline_train.total_fuel,
        search.winner.train_eval.total_fuel,
        pairs_per_sweep,
        projected_switch_upfront,
    );
    let search_cursor = search.candidates_evaluated as u64;

    if short_decision == HorizonDecision::Switch {
        match stack.try_promote_gated(
            &mut core,
            &cert_ctx,
            search.winner.label.clone(),
            search.winner.wasm.clone(),
            None,
            &switch_deployment,
            &switch_rollout,
            search_cursor,
            cfg.h_short,
        ) {
            Ok((verified, _record)) => {
                let verified = verified.clone();
                let (ref_len, ref_ops) = stack.last_refines_cost();
                switch_upfront =
                    switch_overhead_costs(search.total_search_fuel, &verified, ref_len, ref_ops);
                promoted_challenger = Some(verified);
            }
            Err(ActivationError::ContinuationNotBetter { .. }) => {}
            Err(e) => return Err(format!("short-horizon activation failed: {e}")),
        }
    }
    let short_promoted = promoted_challenger.is_some();
    let short_active_hash = stack.active().module_hash;
    let short_refines_entries = count_refines_entries(core.entries());

    let t_st = Instant::now();
    let short_train_exec = execute_horizon_decision(
        &stack.active().wasm,
        &train,
        cfg.h_short,
        short_decision,
        switch_upfront,
    )?;
    let st_ns = t_st.elapsed().as_nanos() as u64;

    let t_sh = Instant::now();
    let short_held_exec = execute_horizon_decision(
        &stack.active().wasm,
        &held_out,
        cfg.h_short,
        short_decision,
        switch_upfront,
    )?;
    let sh_ns = t_sh.elapsed().as_nanos() as u64;

    let long_projection = project_switch_from_training(
        cfg.h_long,
        search.baseline_train.total_fuel,
        search.winner.train_eval.total_fuel,
        pairs_per_sweep,
        projected_switch_upfront,
    );
    let long_decision = decide_switch_from_training(
        cfg.h_long,
        search.baseline_train.total_fuel,
        search.winner.train_eval.total_fuel,
        pairs_per_sweep,
        projected_switch_upfront,
    );
    debug_assert_eq!(long_decision, long_projection.decision);

    if long_decision == HorizonDecision::Switch && promoted_challenger.is_none() {
        match stack.try_promote_gated(
            &mut core,
            &cert_ctx,
            search.winner.label.clone(),
            search.winner.wasm.clone(),
            None,
            &switch_deployment,
            &switch_rollout,
            search_cursor,
            cfg.h_long,
        ) {
            Ok((verified, _record)) => {
                let verified = verified.clone();
                let (ref_len, ref_ops) = stack.last_refines_cost();
                switch_upfront =
                    switch_overhead_costs(search.total_search_fuel, &verified, ref_len, ref_ops);
                promoted_challenger = Some(verified);
            }
            Err(ActivationError::ContinuationNotBetter { .. }) => {}
            Err(e) => return Err(format!("long-horizon activation failed: {e}")),
        }
    }
    let long_promoted = long_decision == HorizonDecision::Switch && promoted_challenger.is_some();
    let (long_active_wasm, long_active_hash) = match long_decision {
        HorizonDecision::Switch => (stack.active().wasm.as_slice(), stack.active().module_hash),
        HorizonDecision::ContinueIncumbent => (incumbent.wasm.as_slice(), incumbent.module_hash),
    };
    let long_refines_entries = count_refines_entries(core.entries());

    let t_lt = Instant::now();
    let long_train_exec = execute_horizon_decision(
        long_active_wasm,
        &train,
        cfg.h_long,
        long_decision,
        switch_upfront,
    )?;
    let lt_ns = t_lt.elapsed().as_nanos() as u64;

    let t_lh = Instant::now();
    let long_held_exec = execute_horizon_decision(
        long_active_wasm,
        &held_out,
        cfg.h_long,
        long_decision,
        switch_upfront,
    )?;
    let lh_ns = t_lh.elapsed().as_nanos() as u64;

    let challenger_wasm = promoted_challenger
        .as_ref()
        .map_or(search.winner.wasm.as_slice(), |c| c.wasm.as_slice());
    let challenger_hash = promoted_challenger
        .as_ref()
        .map_or(challenger_candidate_hash, |c| c.module_hash);

    let short_cf_decision = opposite_decision(short_decision);
    let (short_cf_wasm, short_cf_hash) = match short_cf_decision {
        HorizonDecision::Switch => (challenger_wasm, challenger_hash),
        HorizonDecision::ContinueIncumbent => (incumbent.wasm.as_slice(), incumbent.module_hash),
    };
    let t_st_cf = Instant::now();
    let short_train_cf = execute_horizon_decision(
        short_cf_wasm,
        &train,
        cfg.h_short,
        short_cf_decision,
        switch_upfront,
    )?;
    let st_cf_ns = t_st_cf.elapsed().as_nanos() as u64;

    let t_sh_cf = Instant::now();
    let short_held_cf = execute_horizon_decision(
        short_cf_wasm,
        &held_out,
        cfg.h_short,
        short_cf_decision,
        switch_upfront,
    )?;
    let sh_cf_ns = t_sh_cf.elapsed().as_nanos() as u64;

    let long_cf_decision = opposite_decision(long_decision);
    let (long_cf_wasm, long_cf_hash) = match long_cf_decision {
        HorizonDecision::Switch => (challenger_wasm, challenger_hash),
        HorizonDecision::ContinueIncumbent => (incumbent.wasm.as_slice(), incumbent.module_hash),
    };
    let t_lt_cf = Instant::now();
    let long_train_cf = execute_horizon_decision(
        long_cf_wasm,
        &train,
        cfg.h_long,
        long_cf_decision,
        switch_upfront,
    )?;
    let lt_cf_ns = t_lt_cf.elapsed().as_nanos() as u64;

    let t_lh_cf = Instant::now();
    let long_held_cf = execute_horizon_decision(
        long_cf_wasm,
        &held_out,
        cfg.h_long,
        long_cf_decision,
        switch_upfront,
    )?;
    let lh_cf_ns = t_lh_cf.elapsed().as_nanos() as u64;

    let short_train = HorizonEvaluation {
        horizon_fuel: cfg.h_short,
        decision: short_decision,
        executed: short_train_exec,
        counterfactual_only: short_train_cf,
    };
    let short_held_out = HorizonEvaluation {
        horizon_fuel: cfg.h_short,
        decision: short_decision,
        executed: short_held_exec,
        counterfactual_only: short_held_cf,
    };
    let long_train = HorizonEvaluation {
        horizon_fuel: cfg.h_long,
        decision: long_decision,
        executed: long_train_exec,
        counterfactual_only: long_train_cf,
    };
    let long_held_out = HorizonEvaluation {
        horizon_fuel: cfg.h_long,
        decision: long_decision,
        executed: long_held_exec,
        counterfactual_only: long_held_cf,
    };

    let baseline_held_out =
        evaluate_checker_on_corpus(&incumbent.wasm, &held_out, CHECKER_FUEL)?;
    let challenger_held_out =
        evaluate_checker_on_corpus(challenger_wasm, &held_out, CHECKER_FUEL)?;

    let reject_wasm = compile_source_to_wasm(&render_reject_all_source())
        .map_err(|e| format!("compile reject_all: {e}"))?;
    let reject_eval = evaluate_checker_on_corpus(&reject_wasm, &train, CHECKER_FUEL)?;
    let reject_all_precheck_rejected = precheck_against_prepared(&reject_wasm, &prepared).is_err();

    let unsound_wasm = compile_source_to_wasm(&render_unsound_x0_only_source())
        .map_err(|e| format!("compile unsound: {e}"))?;
    let unsound_eval = evaluate_checker_on_corpus(&unsound_wasm, &train, CHECKER_FUEL)?;
    let unsound_precheck_rejected = precheck_against_prepared(&unsound_wasm, &prepared).is_err();

    let overfit_wasm = compile_source_to_wasm(&render_train_overfitter_source(&train))
        .map_err(|e| format!("compile overfitter: {e}"))?;
    let overfit_train = evaluate_checker_on_corpus(&overfit_wasm, &train, CHECKER_FUEL)?;
    let overfit_held = evaluate_checker_on_corpus(&overfit_wasm, &held_out, CHECKER_FUEL)?;

    record_arm_score(
        &mut core,
        short_active_hash,
        "h_short_train_executed",
        &short_train.executed,
        st_ns,
        format!(
            "H={} train_decision={:?} promoted={} refines_entries={}",
            cfg.h_short, short_decision, short_promoted, short_refines_entries
        ),
    )?;
    record_arm_score(
        &mut core,
        short_cf_hash,
        "h_short_train_counterfactual_only",
        &short_train.counterfactual_only,
        st_cf_ns,
        format!(
            "H={} counterfactual_only arm={:?} not_used_for_selection",
            cfg.h_short, short_cf_decision
        ),
    )?;
    record_arm_score(
        &mut core,
        short_active_hash,
        "h_short_held_out_executed",
        &short_held_out.executed,
        sh_ns,
        format!(
            "H={} applied_train_decision={:?} promoted={} refines_entries={}",
            cfg.h_short, short_decision, short_promoted, short_refines_entries
        ),
    )?;
    record_arm_score(
        &mut core,
        short_cf_hash,
        "h_short_held_out_counterfactual_only",
        &short_held_out.counterfactual_only,
        sh_cf_ns,
        format!(
            "H={} counterfactual_only arm={:?} not_used_for_selection",
            cfg.h_short, short_cf_decision
        ),
    )?;
    record_arm_score(
        &mut core,
        long_active_hash,
        "h_long_train_executed",
        &long_train.executed,
        lt_ns,
        format!(
            "H={} train_decision={:?} promoted={} refines_entries={} challenger={}",
            cfg.h_long, long_decision, long_promoted, long_refines_entries, search.winner.label
        ),
    )?;
    record_arm_score(
        &mut core,
        long_cf_hash,
        "h_long_train_counterfactual_only",
        &long_train.counterfactual_only,
        lt_cf_ns,
        format!(
            "H={} counterfactual_only arm={:?} not_used_for_selection",
            cfg.h_long, long_cf_decision
        ),
    )?;
    record_arm_score(
        &mut core,
        long_active_hash,
        "h_long_held_out_executed",
        &long_held_out.executed,
        lh_ns,
        format!(
            "H={} applied_train_decision={:?} promoted={} refines_entries={} challenger={}",
            cfg.h_long, long_decision, long_promoted, long_refines_entries, search.winner.label
        ),
    )?;
    record_arm_score(
        &mut core,
        long_cf_hash,
        "h_long_held_out_counterfactual_only",
        &long_held_out.counterfactual_only,
        lh_cf_ns,
        format!(
            "H={} counterfactual_only arm={:?} not_used_for_selection",
            cfg.h_long, long_cf_decision
        ),
    )?;

    let mut bad_axioms = 0u32;
    for entry in core.entries() {
        bad_axioms |= entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS;
    }

    Ok(SubmitReport {
        spec_thm_hash,
        incumbent_hash: incumbent.module_hash,
        challenger_label: search.winner.label,
        challenger_hash,
        candidates_evaluated: search.candidates_evaluated,
        baseline_train: search.baseline_train,
        challenger_train: search.winner.train_eval,
        baseline_held_out,
        challenger_held_out,
        projected_switch_upfront,
        switch_upfront,
        short_projection,
        short_promoted,
        short_active_hash,
        short_refines_entries,
        short_train,
        short_held_out,
        long_projection,
        long_promoted,
        long_active_hash,
        long_refines_entries,
        long_train,
        long_held_out,
        negative_controls: NegativeControlSummary {
            reject_all_train_equiv: reject_eval.accepted_equiv,
            reject_all_precheck_rejected,
            unsound_false_accepts: unsound_eval.false_accepts,
            unsound_precheck_rejected,
            overfitter_train_correct: overfit_train.correct,
            overfitter_held_out_equiv: overfit_held.accepted_equiv,
        },
        fallback_count: stack.fallbacks().len(),
        ledger_entries: core.entries().len(),
        wasm_modules: core.wasm_count(),
        max_non_foundational_axioms: bad_axioms,
        total_wall_ns: t_start.elapsed().as_nanos() as u64,
    })
}

fn fmt_decision(d: HorizonDecision) -> &'static str {
    match d {
        HorizonDecision::ContinueIncumbent => "ContinueIncumbent",
        HorizonDecision::Switch => "Switch",
    }
}

fn push_horizon_table(out: &mut String, title: &str, eval: &HorizonEvaluation, is_held_out: bool) {
    let decision_label = if is_held_out {
        "Applied training decision (not recomputed on held-out)"
    } else {
        "Training-only decision"
    };
    let _ = writeln!(
        out,
        "{title} (H={} fuel) -> {decision_label}: {}",
        eval.horizon_fuel,
        fmt_decision(eval.decision)
    );
    let _ = writeln!(
        out,
        "  {:<40} {:>8} {:>10} {:>10} {:>10} {:>10} {:>10} {:>10}",
        "arm", "useful", "search", "cert_prod", "check", "archive", "install", "total"
    );
    let exec_name = format!("Executed ({})", fmt_decision(eval.decision));
    let cf_name = format!(
        "counterfactual_only ({})",
        fmt_decision(opposite_decision(eval.decision))
    );
    for (name, arm) in [
        (exec_name.as_str(), &eval.executed),
        (cf_name.as_str(), &eval.counterfactual_only),
    ] {
        let c = &arm.costs;
        let _ = writeln!(
            out,
            "  {:<40} {:>8} {:>10} {:>10} {:>10} {:>10} {:>10} {:>10}",
            name,
            arm.useful_checked_results,
            c.search_fuel,
            c.cert_prod_fuel,
            c.check_fuel,
            c.archive_fuel,
            c.install_fuel,
            c.total()
        );
    }
}

pub fn format_report(r: &SubmitReport) -> String {
    let mut out = String::with_capacity(3072);
    let _ = writeln!(
        out,
        "=== Bounded finite-horizon switch-policy experiment (not a Gödel machine) ==="
    );
    let _ = writeln!(
        out,
        "Proof scope (v1)     : Archive SoundChecker proves bounded finite-domain agreement on 24 training pairs (204 concrete packed words; archive-policy checks exact domain conclusion hash against eq_checker_spec, while Core checks structural witness binding). Universal correctness over all 2^16 Prog2 pairs / 2^20 (p,q,x) words remains unproved in HOL-W (see docs/tcb.md and docs/bytecode-reflection-research.md)."
    );
    let _ = writeln!(
        out,
        "Held-out & Refines   : Held-out correctness is checked empirically via DetVm against reference semantics; Refines proves both incumbent and challenger satisfy the spec rather than behavioral equivalence on unproved inputs."
    );
    let _ = writeln!(
        out,
        "Axiom discipline     : zero fixture axioms (foundational WASM_EVAL_REFL only; non_foundational_axioms=0x{:x})",
        r.max_non_foundational_axioms
    );
    let _ = writeln!(
        out,
        "Decision policy      : no-foresight training-only projection (decide_switch_from_training); conservatively charges discovery search_fuel to the Switch arm only; gates CheckerStack::try_promote and Refines admission; applied unchanged to disjoint held-out."
    );
    let _ = writeln!(
        out,
        "Spec eq_checker_spec : {}",
        &to_hex(&r.spec_thm_hash)[..16]
    );
    let _ = writeln!(
        out,
        "Incumbent v0         : {} | train={}/{} ({} fuel) | held_out={}/{} ({} fuel, empirical post-hoc)",
        &to_hex(&r.incumbent_hash)[..16],
        r.baseline_train.correct,
        r.baseline_train.total,
        r.baseline_train.total_fuel,
        r.baseline_held_out.correct,
        r.baseline_held_out.total,
        r.baseline_held_out.total_fuel
    );
    let _ = writeln!(
        out,
        "Discovered challenger: {} ({}) [searched {} candidates on train only]",
        r.challenger_label,
        &to_hex(&r.challenger_hash)[..16],
        r.candidates_evaluated
    );
    let _ = writeln!(
        out,
        "  train={}/{} ({} fuel) | held_out={}/{} ({} fuel, empirical post-hoc)",
        r.challenger_train.correct,
        r.challenger_train.total,
        r.challenger_train.total_fuel,
        r.challenger_held_out.correct,
        r.challenger_held_out.total,
        r.challenger_held_out.total_fuel
    );
    let u = &r.switch_upfront;
    let _ = writeln!(
        out,
        "Upfront switch cost  : total={} (search={} cert_prod={} check={} archive={} install={}) [pre-promotion projected={}]",
        u.total(),
        u.search_fuel,
        u.cert_prod_fuel,
        u.check_fuel,
        u.archive_fuel,
        u.install_fuel,
        r.projected_switch_upfront.total()
    );
    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "Short Horizon gating : H={} | train projection: continue={} vs switch={} -> {} | promoted={} | active={} | Refines entries={}",
        r.short_projection.horizon_fuel,
        r.short_projection.projected_continue,
        r.short_projection.projected_switch,
        fmt_decision(r.short_projection.decision),
        r.short_promoted,
        &to_hex(&r.short_active_hash)[..16],
        r.short_refines_entries
    );
    push_horizon_table(&mut out, "Short Horizon [train]", &r.short_train, false);
    push_horizon_table(&mut out, "Short Horizon [held_out]", &r.short_held_out, true);
    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "Long Horizon gating  : H={} | train projection: continue={} vs switch={} -> {} | promoted={} | active={} | Refines entries={}",
        r.long_projection.horizon_fuel,
        r.long_projection.projected_continue,
        r.long_projection.projected_switch,
        fmt_decision(r.long_projection.decision),
        r.long_promoted,
        &to_hex(&r.long_active_hash)[..16],
        r.long_refines_entries
    );
    push_horizon_table(&mut out, "Long Horizon [train]", &r.long_train, false);
    push_horizon_table(&mut out, "Long Horizon [held_out]", &r.long_held_out, true);
    let _ = writeln!(
        out,
        "Note: counterfactual_only rows are post-hoc comparisons only and are never used for decision selection or promotion."
    );
    let _ = writeln!(out);
    let nc = &r.negative_controls;
    let _ = writeln!(
        out,
        "Negative controls    : reject_all(train_equiv={}, cert_rejected={}) | unsound_x0(false_accepts={}, cert_rejected={}) | overfitter(train={}/24, held_out_equiv={}/12)",
        nc.reject_all_train_equiv,
        nc.reject_all_precheck_rejected,
        nc.unsound_false_accepts,
        nc.unsound_precheck_rejected,
        nc.overfitter_train_correct,
        nc.overfitter_held_out_equiv
    );
    let _ = writeln!(
        out,
        "CAS summary          : entries={} | wasm_modules={} | fallbacks={} | zero fixture axioms (non_foundational=0x{:x}) | wall={:.2}ms",
        r.ledger_entries,
        r.wasm_modules,
        r.fallback_count,
        r.max_non_foundational_axioms,
        r.total_wall_ns as f64 / 1e6
    );
    out
}

pub fn run_for_cas(cas_dir: &Path) -> Result<SubmitReport, String> {
    run_submit_pipeline(&SubmitConfig::with_defaults(cas_dir.to_path_buf()))
}

#[derive(Debug, Clone)]
pub struct MineConfig {
    pub cas_dir: PathBuf,
    pub spec_path: PathBuf,
    pub checker_v0_path: PathBuf,
    pub bench_sweeps_per_round: usize,
}

impl MineConfig {
    pub fn with_defaults(cas_dir: PathBuf) -> Self {
        Self {
            cas_dir,
            spec_path: resolve_repo_file("specs/contracts/eq_checker.rs"),
            checker_v0_path: resolve_repo_file("archive/checkers/eq_checker_v0.rs"),
            bench_sweeps_per_round: if cfg!(debug_assertions) { 4 } else { 200 },
        }
    }
}

#[derive(Debug, Clone)]
pub struct InterleavedBenchResult {
    pub rounds: usize,
    pub sweeps_per_round: usize,
    pub lhs_label: String,
    pub rhs_label: String,
    pub lhs_median_ms: f64,
    pub lhs_min_ms: f64,
    pub lhs_max_ms: f64,
    pub rhs_median_ms: f64,
    pub rhs_min_ms: f64,
    pub rhs_max_ms: f64,
    pub speedup: f64,
    pub total_checks_verified: usize,
}

#[derive(Debug, Clone)]
pub struct MineReport {
    pub total_classes: usize,
    pub singleton_count: usize,
    pub nonsingleton_class_count: usize,
    pub baseline_v0_id: String,
    pub baseline_v0_train_fuel: u64,
    pub rule5_id: String,
    pub rule5_train_fuel: u64,
    pub archive: ParetoArchive,
    pub flat_levin: LevinSearchReport,
    pub adaptive_levin: LevinSearchReport,
    pub bench_vs_v0: InterleavedBenchResult,
    pub bench_vs_rule5: InterleavedBenchResult,
    pub friction_notes: Vec<FrictionNote>,
    pub ledger_entries: usize,
    pub wasm_modules: usize,
    pub max_non_foundational_axioms: u32,
    pub total_wall_ns: u64,
}

fn run_interleaved_7_round_bench(
    lhs_label: &str,
    lhs_wasm: &[u8],
    rhs_label: &str,
    rhs_wasm: &[u8],
    held_out: &[archive_policy::PairTask],
    sweeps_per_round: usize,
) -> Result<InterleavedBenchResult, String> {
    const ROUNDS: usize = 7;
    let mut lhs_ms = Vec::with_capacity(ROUNDS);
    let mut rhs_ms = Vec::with_capacity(ROUNDS);
    let mut total_checks_verified = 0usize;

    for round in 0..ROUNDS {
        let mut run_side = |wasm: &[u8]| -> Result<f64, String> {
            let t0 = Instant::now();
            let mut checks = 0usize;
            for _ in 0..sweeps_per_round {
                let ev = evaluate_checker_on_corpus(wasm, held_out, CHECKER_FUEL)?;
                if !ev.is_perfect() {
                    return Err("benchmark side failed correctness check".to_owned());
                }
                checks += ev.correct;
            }
            if checks != sweeps_per_round * held_out.len() {
                return Err("benchmark work count mismatch".to_owned());
            }
            total_checks_verified += checks;
            Ok(t0.elapsed().as_nanos() as f64 / 1e6)
        };

        if round % 2 == 0 {
            lhs_ms.push(run_side(lhs_wasm)?);
            rhs_ms.push(run_side(rhs_wasm)?);
        } else {
            rhs_ms.push(run_side(rhs_wasm)?);
            lhs_ms.push(run_side(lhs_wasm)?);
        }
    }

    lhs_ms.sort_by(|a, b| a.total_cmp(b));
    rhs_ms.sort_by(|a, b| a.total_cmp(b));
    let lhs_median_ms = lhs_ms[ROUNDS / 2];
    let rhs_median_ms = rhs_ms[ROUNDS / 2];

    Ok(InterleavedBenchResult {
        rounds: ROUNDS,
        sweeps_per_round,
        lhs_label: lhs_label.to_owned(),
        rhs_label: rhs_label.to_owned(),
        lhs_median_ms,
        lhs_min_ms: lhs_ms[0],
        lhs_max_ms: lhs_ms[ROUNDS - 1],
        rhs_median_ms,
        rhs_min_ms: rhs_ms[0],
        rhs_max_ms: rhs_ms[ROUNDS - 1],
        speedup: lhs_median_ms / rhs_median_ms.max(1e-9),
        total_checks_verified,
    })
}

pub fn run_mine_pipeline(cfg: &MineConfig) -> Result<MineReport, String> {
    let t_start = Instant::now();
    let train = training_pairs();
    let held_out = held_out_pairs();
    assert_disjoint_corpora(&train, &held_out)?;

    let mut core = Core::open(&cfg.cas_dir).map_err(|e| format!("Core::open: {e}"))?;
    let prelude = admit_prelude(&mut core).map_err(|e| format!("admit_prelude: {e}"))?;
    let spec = load_eq_checker_spec(&cfg.spec_path).map_err(|e| format!("load spec: {e}"))?;
    admit_eq_checker_spec(&mut core, &spec).map_err(|e| format!("admit spec: {e}"))?;
    let prepared = prepare_verification_domain(&mut core, &train)?;
    let cert_ctx = CertContext {
        prelude: &prelude,
        spec: &spec,
        prepared: &prepared,
    };

    let v0_wasm = compile_file_to_wasm(&cfg.checker_v0_path)
        .map_err(|e| format!("compile eq_checker_v0: {e}"))?;
    let v0_verified = certify_and_admit_checker(
        &mut core,
        &cert_ctx,
        "eq_checker_v0".to_owned(),
        v0_wasm.clone(),
        None,
    )?;
    let v0_train = evaluate_checker_on_corpus(&v0_wasm, &train, CHECKER_FUEL)?;
    let v0_held = evaluate_checker_on_corpus(&v0_wasm, &held_out, CHECKER_FUEL)?;
    let v0_exhaustive = verify_checker_exhaustive_65536(&v0_wasm, CHECKER_FUEL)?;

    let rule_search = search_best_challenger(&v0_wasm, &train)?;
    let rule5_verified = certify_and_admit_checker(
        &mut core,
        &cert_ctx,
        rule_search.winner.label.clone(),
        rule_search.winner.wasm.clone(),
        None,
    )?;
    let rule5_held = evaluate_checker_on_corpus(&rule_search.winner.wasm, &held_out, CHECKER_FUEL)?;
    let rule5_exhaustive = verify_checker_exhaustive_65536(&rule_search.winner.wasm, CHECKER_FUEL)?;

    let mut archive = ParetoArchive::new();
    archive.insert(ArchivePlanEntry {
        id: "eq_checker_v0".to_owned(),
        family: CandidateFamily::BaselineV0,
        emitter: EmitterKind::MiniRustToWasm,
        module_hash: v0_verified.module_hash,
        wasm: v0_wasm.clone(),
        metrics: PlanMetrics {
            train_fuel: v0_train.total_fuel,
            code_size: v0_wasm.len(),
            peak_pair_fuel: v0_exhaustive.peak_pair_fuel,
            held_out_fuel: v0_held.total_fuel,
        },
        sound_thm_hash: Some(v0_verified.sound_thm_hash),
        resource_bound_thm_hash: Some(v0_verified.resource_bound_thm_hash),
    });
    archive.insert(ArchivePlanEntry {
        id: rule_search.winner.label.clone(),
        family: CandidateFamily::AlgebraicRules,
        emitter: EmitterKind::MiniRustToWasm,
        module_hash: rule5_verified.module_hash,
        wasm: rule_search.winner.wasm.clone(),
        metrics: PlanMetrics {
            train_fuel: rule_search.winner.train_eval.total_fuel,
            code_size: rule_search.winner.wasm.len(),
            peak_pair_fuel: rule5_exhaustive.peak_pair_fuel,
            held_out_fuel: rule5_held.total_fuel,
        },
        sound_thm_hash: Some(rule5_verified.sound_thm_hash),
        resource_bound_thm_hash: Some(rule5_verified.resource_bound_thm_hash),
    });

    let catalog = mine_all_families(&train, &held_out)?;
    for cand in &catalog.candidates {
        let t_cand = Instant::now();
        let verified = certify_and_admit_checker(
            &mut core,
            &cert_ctx,
            cand.id.clone(),
            cand.wasm.clone(),
            None,
        )?;
        let mut entry = cand.to_archive_entry();
        entry.sound_thm_hash = Some(verified.sound_thm_hash);
        entry.resource_bound_thm_hash = Some(verified.resource_bound_thm_hash);
        core.record_score(ScoreRecord {
            module_hash: verified.module_hash,
            split: format!("mined_{}", cand.family.as_str()),
            solved: cand.train_eval.correct as u64,
            total: cand.train_eval.total as u64,
            search_fuel: 0,
            cert_prod_fuel: verified.sound_holb_ops + verified.rb_holb_ops,
            check_fuel: cand.train_eval.total_fuel,
            archive_fuel: cand.wasm.len() as u64,
            install_fuel: verified.rb_eval_fuel,
            wall_ns: t_cand.elapsed().as_nanos() as u64,
            note: format!(
                "id={} emitter={} peak65536={} held_fuel={}",
                cand.id,
                cand.emitter.as_str(),
                cand.exhaustive.peak_pair_fuel,
                cand.held_out_eval.total_fuel
            ),
        })
        .map_err(|e| format!("record mined score {}: {e}", cand.id))?;
        archive.insert(entry);
    }

    let primitives = ArchivePrimitiveIndex::from_archive(&archive);
    let levin_cfg = LevinSearchConfig {
        target_train_fuel: 2_850,
        max_code_size: Some(2048),
        max_phase_k: 34,
    };
    let flat_levin = run_levin_search(&train, &primitives, false, levin_cfg)?;
    let adaptive_levin = run_levin_search(&train, &primitives, true, levin_cfg)?;

    let best_mined = archive
        .best_under_constraints(DeploymentConstraints::UNCONSTRAINED)
        .ok_or("empty mined archive")?
        .clone();

    let bench_vs_v0 = run_interleaved_7_round_bench(
        "eq_checker_v0",
        &v0_wasm,
        &best_mined.id,
        &best_mined.wasm,
        &held_out,
        cfg.bench_sweeps_per_round,
    )?;
    let bench_vs_rule5 = run_interleaved_7_round_bench(
        &rule_search.winner.label,
        &rule_search.winner.wasm,
        &best_mined.id,
        &best_mined.wasm,
        &held_out,
        cfg.bench_sweeps_per_round,
    )?;

    let mut bad_axioms = 0u32;
    for entry in core.entries() {
        bad_axioms |= entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS;
    }

    Ok(MineReport {
        total_classes: catalog.analysis.total_classes,
        singleton_count: catalog.analysis.singleton_count,
        nonsingleton_class_count: catalog.analysis.nonsingleton_class_count,
        baseline_v0_id: "eq_checker_v0".to_owned(),
        baseline_v0_train_fuel: v0_train.total_fuel,
        rule5_id: rule_search.winner.label,
        rule5_train_fuel: rule_search.winner.train_eval.total_fuel,
        archive,
        flat_levin,
        adaptive_levin,
        bench_vs_v0,
        bench_vs_rule5,
        friction_notes: catalog.friction_notes,
        ledger_entries: core.entries().len(),
        wasm_modules: core.wasm_count(),
        max_non_foundational_axioms: bad_axioms,
        total_wall_ns: t_start.elapsed().as_nanos() as u64,
    })
}

pub fn format_mine_report(r: &MineReport) -> String {
    let mut out = String::with_capacity(4096);
    let _ = writeln!(out, "=== PR-9 Archive Mining & Archive-Backed Levin Search ===");
    let _ = writeln!(
        out,
        "Prog2 structure      : {} classes ({} singletons, {} non-singleton classes)",
        r.total_classes, r.singleton_count, r.nonsingleton_class_count
    );
    let _ = writeln!(
        out,
        "Baselines            : v0={} fuel | 5-rule={} fuel",
        r.baseline_v0_train_fuel, r.rule5_train_fuel
    );
    let _ = writeln!(
        out,
        "\n{:<38} {:<22} {:<18} {:>6} {:>7} {:>7} {:>6} {:>8}",
        "candidate", "family", "emitter", "bytes", "train", "held", "peak", "vs_v0"
    );
    let mut sorted: Vec<&ArchivePlanEntry> = r.archive.entries().iter().collect();
    sorted.sort_by_key(|e| (e.metrics.train_fuel, e.metrics.code_size));
    for e in sorted {
        let ratio = r.baseline_v0_train_fuel as f64 / e.metrics.train_fuel.max(1) as f64;
        let _ = writeln!(
            out,
            "{:<38} {:<22} {:<18} {:>6} {:>7} {:>7} {:>6} {:>7.2}x",
            e.id,
            e.family.as_str(),
            e.emitter.as_str(),
            e.metrics.code_size,
            e.metrics.train_fuel,
            e.metrics.held_out_fuel,
            e.metrics.peak_pair_fuel,
            ratio
        );
    }

    let frontier = r.archive.pareto_frontier();
    let _ = writeln!(out, "\nPareto frontier ({} nondominated plans):", frontier.len());
    for e in &frontier {
        let _ = writeln!(
            out,
            "  - {} [train_fuel={}, code_size={}B, peak_pair_fuel={}]",
            e.id, e.metrics.train_fuel, e.metrics.code_size, e.metrics.peak_pair_fuel
        );
    }

    let grid = r.archive.map_elites_grid();
    let _ = writeln!(out, "\nMAP-Elites niches ({} populated):", grid.len());
    for (niche, e) in &grid {
        let _ = writeln!(
            out,
            "  - ({}, {}) -> {} [train_fuel={}, {}B]",
            niche.family.as_str(),
            niche.size_tier.as_str(),
            e.id,
            e.metrics.train_fuel,
            e.metrics.code_size
        );
    }

    let _ = writeln!(
        out,
        "\nLevin search (target <= 2850 train fuel, <= 2048B):"
    );
    let _ = writeln!(
        out,
        "  flat     : found={} phase_k={:?} evals={} total_search_fuel={} winner={:?}",
        r.flat_levin.found,
        r.flat_levin.winning_phase_k,
        r.flat_levin.candidates_evaluated,
        r.flat_levin.total_search_fuel,
        r.flat_levin.winning_recipe.map(|x| x.label())
    );
    let _ = writeln!(
        out,
        "  adaptive : found={} phase_k={:?} evals={} total_search_fuel={} winner={:?}",
        r.adaptive_levin.found,
        r.adaptive_levin.winning_phase_k,
        r.adaptive_levin.candidates_evaluated,
        r.adaptive_levin.total_search_fuel,
        r.adaptive_levin.winning_recipe.map(|x| x.label())
    );

    let _ = writeln!(out, "\n7-round interleaved held-out wall-clock benchmarks:");
    for b in [&r.bench_vs_v0, &r.bench_vs_rule5] {
        let _ = writeln!(
            out,
            "  {} vs {} ({} rounds x {} sweeps, {} verified checks): {:.2}ms [{:.2}..{:.2}] -> {:.2}ms [{:.2}..{:.2}] ({:.2}x)",
            b.lhs_label,
            b.rhs_label,
            b.rounds,
            b.sweeps_per_round,
            b.total_checks_verified,
            b.lhs_median_ms,
            b.lhs_min_ms,
            b.lhs_max_ms,
            b.rhs_median_ms,
            b.rhs_min_ms,
            b.rhs_max_ms,
            b.speedup
        );
    }

    let _ = writeln!(out, "\nFriction notes feeding PR-11:");
    for note in &r.friction_notes {
        let _ = writeln!(out, "  [{}]", note.topic);
        let _ = writeln!(out, "    mini_rust : {}", note.mini_rust_observation);
        let _ = writeln!(out, "    direct    : {}", note.direct_wasm_observation);
        let _ = writeln!(out, "    PR-11     : {}", note.pr11_implication);
    }

    let _ = writeln!(
        out,
        "\nCAS summary          : entries={} | wasm_modules={} | non_foundational_axioms=0x{:x} | wall={:.2}ms",
        r.ledger_entries,
        r.wasm_modules,
        r.max_non_foundational_axioms,
        r.total_wall_ns as f64 / 1e6
    );
    out
}

#[cfg(test)]
mod tests {
    use std::fs;
    use std::sync::atomic::{AtomicU64, Ordering};

    use archive_policy::HorizonDecision;
    use holw_core::core::Core;
    use holw_core::relation::{Relationship, ALLOWED_FOUNDATIONAL_AXIOMS};

    use crate::{format_report, run_for_cas, run_submit_pipeline, SubmitConfig};

    static SEQ: AtomicU64 = AtomicU64::new(0);

    fn temp_cas(tag: &str) -> std::path::PathBuf {
        let n = SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "archive_submit_test_{tag}_{}_{n}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        dir
    }

    #[test]
    fn end_to_end_pipeline_is_deterministic_gated_and_replays_cleanly() {
        let dir_a = temp_cas("det_a");
        let dir_b = temp_cas("det_b");

        let rep_a = run_for_cas(&dir_a).expect("run_for_cas a");
        let rep_b = run_for_cas(&dir_b).expect("run_for_cas b");

        assert_eq!(rep_a.max_non_foundational_axioms, 0);
        assert_eq!(rep_b.max_non_foundational_axioms, 0);
        assert_eq!(rep_a.projected_switch_upfront, rep_a.switch_upfront);

        assert_eq!(rep_a.short_train.decision, HorizonDecision::ContinueIncumbent);
        assert_eq!(rep_a.short_held_out.decision, HorizonDecision::ContinueIncumbent);
        assert!(!rep_a.short_promoted);
        assert_eq!(rep_a.short_active_hash, rep_a.incumbent_hash);
        assert_eq!(rep_a.short_refines_entries, 0);

        assert_eq!(rep_a.long_train.decision, HorizonDecision::Switch);
        assert_eq!(rep_a.long_held_out.decision, HorizonDecision::Switch);
        assert!(rep_a.long_promoted);
        assert_eq!(rep_a.long_active_hash, rep_a.challenger_hash);
        assert_eq!(rep_a.long_refines_entries, 1);
        assert!(
            rep_a.long_held_out.executed.useful_checked_results
                > rep_a.long_held_out.counterfactual_only.useful_checked_results
        );
        assert!(
            rep_a.short_held_out.executed.useful_checked_results
                > rep_a.short_held_out.counterfactual_only.useful_checked_results
        );
        assert_eq!(rep_a.fallback_count, 1);

        let ledger_a = fs::read(dir_a.join("ledger.jsonl")).expect("read ledger a");
        let ledger_b = fs::read(dir_b.join("ledger.jsonl")).expect("read ledger b");
        assert_eq!(
            ledger_a, ledger_b,
            "cas/ledger.jsonl must be byte-identical across deterministic runs"
        );

        let replayed = Core::replay(&dir_a).expect("clean-slate Core::replay");
        assert_eq!(replayed.entries().len(), rep_a.ledger_entries);
        for entry in replayed.entries() {
            assert_eq!(entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS, 0);
        }
        let scores = replayed.scores().expect("read scores");
        let horizon_scores: Vec<_> = scores
            .iter()
            .filter(|s| s.split != archive_policy::ACTIVATION_AUDIT_SPLIT)
            .collect();
        assert_eq!(horizon_scores.len(), 8);
        assert_eq!(
            horizon_scores
                .iter()
                .filter(|s| s.split.ends_with("_counterfactual_only"))
                .count(),
            4
        );
        let activations = archive_policy::verify_activation_audit_log(&replayed)
            .expect("verify activation audit log from genesis");
        assert_eq!(activations.len(), 1);
        assert_eq!(activations[0].prev_module_hash, rep_a.incumbent_hash);
        assert_eq!(activations[0].new_module_hash, rep_a.challenger_hash);
        assert!(activations[0].refines_thm_hash.is_some());
        assert!(activations[0].install_now_value > activations[0].continue_current_value);
        assert!(activations[0].check_overhead_fuel > 0);
        assert!(
            activations[0].check_overhead_fuel * 100 < activations[0].remaining_horizon,
            "submit switch check overhead must stay under 1% of rollout horizon"
        );

        let report_txt = format_report(&rep_a);
        assert!(report_txt
            .contains("Bounded finite-horizon switch-policy experiment (not a Gödel machine)"));
        assert!(report_txt.contains("zero fixture axioms"));
        assert!(report_txt.contains("204 concrete packed words"));
        assert!(report_txt.contains("docs/tcb.md"));
        assert!(report_txt.contains("counterfactual_only"));
        println!("{report_txt}");

        let _ = fs::remove_dir_all(&dir_a);
        let _ = fs::remove_dir_all(&dir_b);
    }

    #[test]
    fn short_only_horizons_never_promote_or_admit_refines() {
        let dir = temp_cas("short_only");
        let mut cfg = SubmitConfig::with_defaults(dir.clone());
        cfg.h_short = 1_450_000;
        cfg.h_long = 1_450_000;

        let rep = run_submit_pipeline(&cfg).expect("short-only run");
        assert_eq!(rep.short_train.decision, HorizonDecision::ContinueIncumbent);
        assert_eq!(rep.long_train.decision, HorizonDecision::ContinueIncumbent);
        assert!(!rep.short_promoted);
        assert!(!rep.long_promoted);
        assert_eq!(rep.short_active_hash, rep.incumbent_hash);
        assert_eq!(rep.long_active_hash, rep.incumbent_hash);
        assert_eq!(rep.short_refines_entries, 0);
        assert_eq!(rep.long_refines_entries, 0);
        assert_eq!(rep.fallback_count, 0);

        let replayed = Core::replay(&dir).expect("replay short-only CAS");
        assert_eq!(
            replayed
                .entries()
                .iter()
                .filter(|e| matches!(e.relationship, Relationship::Refines { .. }))
                .count(),
            0,
            "when decision is ContinueIncumbent, zero Refines entries may be admitted"
        );
        let activations = archive_policy::verify_activation_audit_log(&replayed)
            .expect("verify zero activations on short-only CAS");
        assert!(activations.is_empty());

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn mine_pipeline_admits_all_families_replays_cleanly_and_improves_levin() {
        let dir = temp_cas("mine_e2e");
        let cfg = crate::MineConfig::with_defaults(dir.clone());
        let rep = crate::run_mine_pipeline(&cfg).expect("run_mine_pipeline");

        assert_eq!(rep.max_non_foundational_axioms, 0);
        assert_eq!(rep.total_classes, 157);
        assert_eq!(rep.singleton_count, 100);
        assert!(rep.archive.pareto_frontier().len() >= 2);
        assert!(rep.adaptive_levin.found);
        assert!(rep.flat_levin.found);
        assert!(rep.adaptive_levin.total_search_fuel < rep.flat_levin.total_search_fuel);
        assert!(rep.bench_vs_v0.total_checks_verified > 0);
        assert!(rep.bench_vs_rule5.total_checks_verified > 0);

        let replayed = Core::replay(&dir).expect("clean-slate Core::replay on mined CAS");
        assert_eq!(replayed.entries().len(), rep.ledger_entries);
        for entry in replayed.entries() {
            assert_eq!(entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS, 0);
        }

        let txt = crate::format_mine_report(&rep);
        assert!(txt.contains("Pareto frontier"));
        assert!(txt.contains("MAP-Elites niches"));
        assert!(txt.contains("Friction notes feeding PR-11"));

        let _ = fs::remove_dir_all(&dir);
    }

    fn has_whole_word(line: &str, word: &str) -> bool {
        let bytes = line.as_bytes();
        let wlen = word.len();
        let mut offset = 0usize;
        while let Some(pos) = line[offset..].find(word) {
            let start = offset + pos;
            let end = start + wlen;
            let left_ok =
                start == 0 || !(bytes[start - 1].is_ascii_alphanumeric() || bytes[start - 1] == b'_');
            let right_ok =
                end == bytes.len() || !(bytes[end].is_ascii_alphanumeric() || bytes[end] == b'_');
            if left_ok && right_ok {
                return true;
            }
            offset = start + 1;
        }
        false
    }

    fn collect_files_recursive(dir: &std::path::Path, out: &mut Vec<std::path::PathBuf>) {
        let entries = fs::read_dir(dir).expect("read_dir");
        for entry in entries {
            let path = entry.expect("dir entry").path();
            if path.is_dir() {
                collect_files_recursive(&path, out);
            } else if path.is_file() {
                out.push(path);
            }
        }
    }

    #[test]
    fn lean_retirement_structural_invariants_hold() {
        let repo_root = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../..")
            .canonicalize()
            .expect("canonicalize repo root");

        let retired_dir = concat!("meta", "theory");
        let retired_dir_slash = concat!("meta", "theory/");
        let retired_doc = concat!("trust-gap", ".md");
        let retired_checker = concat!("lean", "checker");
        let retired_tool = concat!("la", "ke");

        assert!(
            !repo_root.join(retired_dir).exists(),
            "retired Lean directory must not exist"
        );
        assert!(
            !repo_root.join("docs").join(retired_doc).exists(),
            "retired trust-gap document must not exist"
        );
        assert!(
            repo_root.join("docs/tcb.md").is_file(),
            "docs/tcb.md must be present as sole TCB specification"
        );
        assert!(
            repo_root.join("docs/tcb.lock").is_file(),
            "docs/tcb.lock must be present"
        );
        assert_eq!(
            ALLOWED_FOUNDATIONAL_AXIOMS, 0x3f,
            "ALLOWED_FOUNDATIONAL_AXIOMS must match the 6 approved foundational axiom bits"
        );

        // Scan active source, scripts, tests, and CI workflows for dangling references.
        let mut active_files = Vec::new();
        for dir in ["core", "tools", "archive", "scripts", ".github"] {
            let p = repo_root.join(dir);
            if p.is_dir() {
                collect_files_recursive(&p, &mut active_files);
            }
        }
        active_files.push(repo_root.join("tests/fixtures/reader.rs"));

        let mut violations = Vec::new();
        for path in active_files {
            let rel = path
                .strip_prefix(&repo_root)
                .expect("strip repo root")
                .to_string_lossy()
                .replace('\\', "/");
            let Ok(text) = fs::read_to_string(&path) else {
                continue;
            };
            let is_theories_provenance = rel.starts_with("archive/theories/src/");
            for (idx, line) in text.lines().enumerate() {
                let lineno = idx + 1;
                let trimmed = line.trim_start();
                let is_doc_comment = trimmed.starts_with("//!") || trimmed.starts_with("///");
                if line.contains(retired_doc) {
                    violations.push(format!("{rel}:{lineno}: dangling retired doc reference"));
                }
                if line.contains(retired_checker) {
                    violations.push(format!("{rel}:{lineno}: dangling retired checker reference"));
                }
                if has_whole_word(line, retired_tool) {
                    violations.push(format!("{rel}:{lineno}: dangling retired build-tool reference"));
                }
                if line.contains(retired_dir_slash) && !(is_theories_provenance && is_doc_comment) {
                    violations.push(format!("{rel}:{lineno}: dangling retired directory path"));
                }
            }
        }
        assert!(
            violations.is_empty(),
            "dangling retired references in active files:\n{}",
            violations.join("\n")
        );

        // Verify zero broken relative markdown links in docs/*.md.
        let docs_dir = repo_root.join("docs");
        let mut broken_links = Vec::new();
        for entry in fs::read_dir(&docs_dir).expect("read docs dir") {
            let path = entry.expect("docs entry").path();
            if path.extension().and_then(|s| s.to_str()) != Some("md") {
                continue;
            }
            let rel = path
                .strip_prefix(&repo_root)
                .expect("strip root")
                .to_string_lossy()
                .replace('\\', "/");
            let text = fs::read_to_string(&path).expect("read doc markdown");
            let mut rest = text.as_str();
            while let Some(open) = rest.find("](") {
                rest = &rest[open + 2..];
                if let Some(close) = rest.find(')') {
                    let target = rest[..close].trim();
                    rest = &rest[close + 1..];
                    if target.is_empty()
                        || target.starts_with("http://")
                        || target.starts_with("https://")
                        || target.starts_with('#')
                        || target.contains(' ')
                    {
                        continue;
                    }
                    let file_part = target.split('#').next().unwrap_or("");
                    if !file_part.is_empty() && !docs_dir.join(file_part).exists() {
                        broken_links.push(format!("{rel}: broken link `{target}`"));
                    }
                } else {
                    break;
                }
            }
        }
        assert!(
            broken_links.is_empty(),
            "broken relative markdown links in docs/:\n{}",
            broken_links.join("\n")
        );
    }
}
