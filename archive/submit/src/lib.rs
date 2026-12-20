#![forbid(unsafe_code)]

use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::time::Instant;

use archive_policy::{
    assert_disjoint_corpora, certify_and_admit_checker, evaluate_checker_on_corpus,
    evaluate_finite_horizon, held_out_pairs, precheck_against_prepared,
    prepare_verification_domain, render_reject_all_source, render_train_overfitter_source,
    render_unsound_x0_only_source, search_best_challenger, switch_overhead_costs, training_pairs,
    CertContext, CheckerStack, CorpusEval, CostBreakdown, HorizonDecision, HorizonEvaluation,
    CHECKER_FUEL,
};
use archive_prelude::admit_prelude;
use holw_core::core::Core;
use holw_core::relation::{ScoreRecord, ALLOWED_FOUNDATIONAL_AXIOMS};
use holw_core::sha256::{to_hex, Hash};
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
    pub switch_upfront: CostBreakdown,
    pub short_train: HorizonEvaluation,
    pub short_held_out: HorizonEvaluation,
    pub long_train: HorizonEvaluation,
    pub long_held_out: HorizonEvaluation,
    pub negative_controls: NegativeControlSummary,
    pub fallback_count: usize,
    pub ledger_entries: usize,
    pub wasm_modules: usize,
    pub max_non_foundational_axioms: u32,
    pub total_wall_ns: u64,
}

fn record_arm_score(
    core: &mut Core,
    module_hash: Hash,
    split: &str,
    arm: &archive_policy::HorizonArmResult,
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
    let challenger = stack
        .try_promote(
            &mut core,
            &cert_ctx,
            search.winner.label.clone(),
            search.winner.wasm.clone(),
            None,
        )?
        .clone();

    let (ref_len, ref_ops) = stack.last_refines_cost();
    let switch_upfront =
        switch_overhead_costs(search.total_search_fuel, &challenger, ref_len, ref_ops);

    let baseline_held_out =
        evaluate_checker_on_corpus(&incumbent.wasm, &held_out, CHECKER_FUEL)?;
    let challenger_held_out =
        evaluate_checker_on_corpus(&challenger.wasm, &held_out, CHECKER_FUEL)?;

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

    let t_st = Instant::now();
    let short_train = evaluate_finite_horizon(
        &incumbent.wasm,
        &challenger.wasm,
        &train,
        cfg.h_short,
        switch_upfront,
    )?;
    let st_ns = t_st.elapsed().as_nanos() as u64;

    let t_sh = Instant::now();
    let short_held_out = evaluate_finite_horizon(
        &incumbent.wasm,
        &challenger.wasm,
        &held_out,
        cfg.h_short,
        switch_upfront,
    )?;
    let sh_ns = t_sh.elapsed().as_nanos() as u64;

    let t_lt = Instant::now();
    let long_train = evaluate_finite_horizon(
        &incumbent.wasm,
        &challenger.wasm,
        &train,
        cfg.h_long,
        switch_upfront,
    )?;
    let lt_ns = t_lt.elapsed().as_nanos() as u64;

    let t_lh = Instant::now();
    let long_held_out = evaluate_finite_horizon(
        &incumbent.wasm,
        &challenger.wasm,
        &held_out,
        cfg.h_long,
        switch_upfront,
    )?;
    let lh_ns = t_lh.elapsed().as_nanos() as u64;

    record_arm_score(
        &mut core,
        incumbent.module_hash,
        "h_short_train_incumbent",
        &short_train.continue_incumbent,
        st_ns,
        format!("H={} decision={:?}", cfg.h_short, short_train.decision),
    )?;
    record_arm_score(
        &mut core,
        challenger.module_hash,
        "h_short_train_switch",
        &short_train.switch_now,
        st_ns,
        format!(
            "H={} decision={:?} challenger={}",
            cfg.h_short, short_train.decision, challenger.label
        ),
    )?;
    record_arm_score(
        &mut core,
        incumbent.module_hash,
        "h_short_held_out_incumbent",
        &short_held_out.continue_incumbent,
        sh_ns,
        format!("H={} decision={:?}", cfg.h_short, short_held_out.decision),
    )?;
    record_arm_score(
        &mut core,
        challenger.module_hash,
        "h_short_held_out_switch",
        &short_held_out.switch_now,
        sh_ns,
        format!(
            "H={} decision={:?} challenger={}",
            cfg.h_short, short_held_out.decision, challenger.label
        ),
    )?;
    record_arm_score(
        &mut core,
        incumbent.module_hash,
        "h_long_train_incumbent",
        &long_train.continue_incumbent,
        lt_ns,
        format!("H={} decision={:?}", cfg.h_long, long_train.decision),
    )?;
    record_arm_score(
        &mut core,
        challenger.module_hash,
        "h_long_train_switch",
        &long_train.switch_now,
        lt_ns,
        format!(
            "H={} decision={:?} challenger={}",
            cfg.h_long, long_train.decision, challenger.label
        ),
    )?;
    record_arm_score(
        &mut core,
        incumbent.module_hash,
        "h_long_held_out_incumbent",
        &long_held_out.continue_incumbent,
        lh_ns,
        format!("H={} decision={:?}", cfg.h_long, long_held_out.decision),
    )?;
    record_arm_score(
        &mut core,
        challenger.module_hash,
        "h_long_held_out_switch",
        &long_held_out.switch_now,
        lh_ns,
        format!(
            "H={} decision={:?} challenger={}",
            cfg.h_long, long_held_out.decision, challenger.label
        ),
    )?;

    let mut bad_axioms = 0u32;
    for entry in core.entries() {
        bad_axioms |= entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS;
    }

    Ok(SubmitReport {
        spec_thm_hash,
        incumbent_hash: incumbent.module_hash,
        challenger_label: challenger.label,
        challenger_hash: challenger.module_hash,
        candidates_evaluated: search.candidates_evaluated,
        baseline_train: search.baseline_train,
        challenger_train: search.winner.train_eval,
        baseline_held_out,
        challenger_held_out,
        switch_upfront,
        short_train,
        short_held_out,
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

fn push_horizon_table(out: &mut String, title: &str, eval: &HorizonEvaluation) {
    let _ = writeln!(
        out,
        "{title} (H={} fuel) -> Decision: {}",
        eval.horizon_fuel,
        fmt_decision(eval.decision)
    );
    let _ = writeln!(
        out,
        "  {:<18} {:>8} {:>10} {:>10} {:>10} {:>10} {:>10} {:>10}",
        "arm", "useful", "search", "cert_prod", "check", "archive", "install", "total"
    );
    for (name, arm) in [
        ("ContinueIncumbent", &eval.continue_incumbent),
        ("SwitchNow", &eval.switch_now),
    ] {
        let c = &arm.costs;
        let _ = writeln!(
            out,
            "  {:<18} {:>8} {:>10} {:>10} {:>10} {:>10} {:>10} {:>10}",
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
    let mut out = String::with_capacity(2048);
    let _ = writeln!(
        out,
        "=== Bounded finite-horizon switch-policy experiment (not a Gödel machine) ==="
    );
    let _ = writeln!(
        out,
        "Spec eq_checker_spec : {}",
        &to_hex(&r.spec_thm_hash)[..16]
    );
    let _ = writeln!(
        out,
        "Incumbent v0         : {} | train={}/{} ({} fuel) | held_out={}/{} ({} fuel)",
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
        "  train={}/{} ({} fuel) | held_out={}/{} ({} fuel)",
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
        "Upfront switch cost  : total={} (search={} cert_prod={} check={} archive={} install={})",
        u.total(),
        u.search_fuel,
        u.cert_prod_fuel,
        u.check_fuel,
        u.archive_fuel,
        u.install_fuel
    );
    let _ = writeln!(out);
    push_horizon_table(&mut out, "Short Horizon [train]", &r.short_train);
    push_horizon_table(&mut out, "Short Horizon [held_out]", &r.short_held_out);
    let _ = writeln!(out);
    push_horizon_table(&mut out, "Long Horizon [train]", &r.long_train);
    push_horizon_table(&mut out, "Long Horizon [held_out]", &r.long_held_out);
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
        "CAS summary          : entries={} | wasm_modules={} | fallbacks={} | non_foundational_axioms=0x{:x} | wall={:.2}ms",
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
    use holw_core::relation::ALLOWED_FOUNDATIONAL_AXIOMS;

    use crate::{format_report, run_for_cas};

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
    fn end_to_end_pipeline_is_deterministic_zero_axiom_and_replays_cleanly() {
        let dir_a = temp_cas("det_a");
        let dir_b = temp_cas("det_b");

        let rep_a = run_for_cas(&dir_a).expect("run_for_cas a");
        let rep_b = run_for_cas(&dir_b).expect("run_for_cas b");

        assert_eq!(rep_a.max_non_foundational_axioms, 0);
        assert_eq!(rep_b.max_non_foundational_axioms, 0);
        assert_eq!(rep_a.short_train.decision, HorizonDecision::ContinueIncumbent);
        assert_eq!(rep_a.short_held_out.decision, HorizonDecision::ContinueIncumbent);
        assert_eq!(rep_a.long_train.decision, HorizonDecision::Switch);
        assert_eq!(rep_a.long_held_out.decision, HorizonDecision::Switch);
        assert!(
            rep_a.long_held_out.switch_now.useful_checked_results
                > rep_a.long_held_out.continue_incumbent.useful_checked_results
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

        let report_txt = format_report(&rep_a);
        assert!(report_txt.contains("Bounded finite-horizon switch-policy experiment (not a Gödel machine)"));
        println!("{report_txt}");

        let _ = fs::remove_dir_all(&dir_a);
        let _ = fs::remove_dir_all(&dir_b);
    }
}
