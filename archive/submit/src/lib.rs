#![forbid(unsafe_code)]

use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::time::Instant;

use archive_policy::{
    assert_disjoint_corpora, certify_and_admit_checker, decide_switch_from_training,
    evaluate_checker_on_corpus, execute_horizon_decision, held_out_pairs,
    precheck_against_prepared, prepare_verification_domain, project_switch_from_training,
    project_switch_overhead_costs, render_reject_all_source, render_train_overfitter_source,
    render_unsound_x0_only_source, search_best_challenger, switch_overhead_costs, training_pairs,
    CertContext, CheckerStack, CorpusEval, CostBreakdown, HorizonArmResult, HorizonDecision,
    HorizonEvaluation, TrainingHorizonProjection, VerifiedChecker, CHECKER_FUEL,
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
            spec_path: resolve_repo_file("archive/specs/eq_checker.rs"),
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

    if short_decision == HorizonDecision::Switch {
        let verified = stack
            .try_promote(
                &mut core,
                &cert_ctx,
                search.winner.label.clone(),
                search.winner.wasm.clone(),
                None,
            )?
            .clone();
        let (ref_len, ref_ops) = stack.last_refines_cost();
        switch_upfront =
            switch_overhead_costs(search.total_search_fuel, &verified, ref_len, ref_ops);
        promoted_challenger = Some(verified);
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
        let verified = stack
            .try_promote(
                &mut core,
                &cert_ctx,
                search.winner.label.clone(),
                search.winner.wasm.clone(),
                None,
            )?
            .clone();
        let (ref_len, ref_ops) = stack.last_refines_cost();
        switch_upfront =
            switch_overhead_costs(search.total_search_fuel, &verified, ref_len, ref_ops);
        promoted_challenger = Some(verified);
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
        "Proof scope (v1)     : Archive SoundChecker proves bounded finite-domain agreement on 24 training pairs (204 concrete packed words; archive-policy checks exact domain conclusion hash against eq_checker_spec, while Core checks structural witness binding). Universal correctness over all 2^16 Prog2 pairs / 2^20 (p,q,x) words (Metatheory.EqCheckerSpec.EqCheckerCorrectAll) remains unproved in v1."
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
        assert_eq!(scores.len(), 8);
        assert_eq!(
            scores
                .iter()
                .filter(|s| s.split.ends_with("_counterfactual_only"))
                .count(),
            4
        );

        let report_txt = format_report(&rep_a);
        assert!(report_txt
            .contains("Bounded finite-horizon switch-policy experiment (not a Gödel machine)"));
        assert!(report_txt.contains("zero fixture axioms"));
        assert!(report_txt.contains("204 concrete packed words"));
        assert!(report_txt.contains("EqCheckerCorrectAll"));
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

        let _ = fs::remove_dir_all(&dir);
    }
}
