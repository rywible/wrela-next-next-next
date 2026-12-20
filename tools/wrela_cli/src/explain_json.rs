//! Deterministic `wrela explain --json` renderer with PR-32 calibrated error-band
//! intervals and PR-41 strictly diagnostic counterfactual constraint profiling.

use std::fmt::Write as _;
use std::fs;
use std::path::Path;

use archive_discovery::{
    profile_machine_constraints, push_json_str, ConstraintProfileReport, ConstraintProfilerBudget,
};
use archive_optimizers::{search_machine_plans, search_machine_plans_with_optimizer, NoOpProducer};
use archive_policy::{
    default_calibrated_band_for, reconstruct_risk_ledger_summary, CalibratedErrorBand,
    CalibrationBandManifest, CasStoreIntegritySnapshot, CostInterval, CostModel,
    CostScoreBreakdown, DeploymentUtility, DyadicRisk, EscalationJobStatus, ProofEscalationJob,
    ProofScope, RiskLedgerReplaySummary, UtilityInterval,
};
use holw_core::core::Core;
use holw_core::sha256::to_hex;
use wrela_ir::{compile_wrela_source, EffectEquivContract, MachineIr, ProgramIr};
use wrela_lower::{
    burst_durable_store_trace, lower_durable_store_exact, lower_durable_store_group_commit,
    lower_renderer_dirty_rect, lower_renderer_full_redraw, run_durable_store_plan_wasm,
    run_renderer_plan_wasm, sparse_renderer_trace,
};

use crate::{primary_machine, utility_from_deploy, OptimizerMode};

pub const EXPLAIN_SCHEMA_VERSION: u32 = 1;

#[derive(Debug, Clone)]
pub struct ParetoFrontierJsonEntry {
    pub id: String,
    pub family: String,
    pub total_cost: u64,
    pub unit_fuel: u64,
    pub code_size: usize,
    pub peak_cost: u64,
}

impl ParetoFrontierJsonEntry {
    fn push_json(&self, out: &mut String) {
        out.push_str(r#"{"id":"#);
        push_json_str(out, &self.id);
        out.push_str(r#","family":"#);
        push_json_str(out, &self.family);
        let _ = write!(
            out,
            r#","total_cost":{},"unit_fuel":{},"code_size":{},"peak_cost":{}}}"#,
            self.total_cost, self.unit_fuel, self.code_size, self.peak_cost
        );
    }
}

#[allow(clippy::too_many_arguments)]
pub fn cmd_explain_json(
    machine_path: &Path,
    cost_model: &CostModel,
    max_code_size: Option<usize>,
    cas_dir: Option<&Path>,
    optimizer: OptimizerMode,
    band_path: Option<&Path>,
    budget: ConstraintProfilerBudget,
) -> Result<String, String> {
    // Defense-in-depth Layer 2 snapshot: guarantee ZERO mutations to any referenced CAS directory!
    let cas_snap = match cas_dir {
        Some(dir) => Some((dir, CasStoreIntegritySnapshot::capture(dir)?)),
        None => None,
    };

    let source = fs::read_to_string(machine_path)
        .map_err(|e| format!("read {}: {e}", machine_path.display()))?;
    let prog = compile_wrela_source(&source).map_err(|e| e.to_string())?;
    let (ir, deploy) = primary_machine(&prog)?;
    let file_str = machine_path.to_string_lossy().into_owned();

    let calibrated_band = match band_path {
        Some(path) => CalibrationBandManifest::load_from_file(path)?.band(),
        None => default_calibrated_band_for(cost_model),
    };
    let util = utility_from_deploy(ir, deploy, max_code_size)
        .with_calibrated_band(calibrated_band.clone());

    // Read-only CAS verification if `--cas` was passed (Core::replay never writes!).
    let risk_summary = if let Some(dir) = cas_dir {
        let replayed = Core::replay(dir).map_err(|e| format!("Core::replay failed: {e}"))?;
        reconstruct_risk_ledger_summary(&replayed)?
    } else {
        RiskLedgerReplaySummary {
            has_risk_ledger: false,
            risk_policy: None,
            active_module_hash: None,
            active_proof_scope: util.required_scope.or(Some(ProofScope::FiniteDomain)),
            active_proved_eps: DyadicRisk::zero(),
            active_incumbent_mode: "deductive_default".to_owned(),
            last_deductive_incumbent: None,
            cumulative_risk_used: DyadicRisk::zero(),
            remaining_risk_budget: None,
            risk_budget_ok: true,
            queued_escalation_jobs: Vec::new(),
            discharged_escalation_jobs: Vec::new(),
            deployed_artifacts: Vec::new(),
        }
    };

    let (champion, utility_score, utility_interval, cost_interval, pareto_frontier) =
        evaluate_explain_metrics(ir, &prog, cost_model, &util, &calibrated_band, optimizer)?;

    // Strictly offline counterfactual constraint profiling (ephemeral Core::in_memory only!).
    let constraint_profile =
        profile_machine_constraints(&file_str, &source, &prog, ir, &calibrated_band, budget)?;

    // Verify exact byte-for-byte CAS immutability before returning!
    if let Some((dir, ref snap)) = cas_snap {
        snap.verify_unmutated(dir).map_err(|e| e.to_string())?;
    }

    Ok(render_explain_json(
        &ir.name,
        &file_str,
        &cost_model.name,
        &calibrated_band,
        &champion,
        utility_score,
        utility_interval,
        cost_interval,
        &pareto_frontier,
        &constraint_profile,
        &risk_summary,
    ))
}

fn evaluate_explain_metrics(
    ir: &MachineIr,
    prog: &ProgramIr,
    cost_model: &CostModel,
    util: &DeploymentUtility,
    band: &CalibratedErrorBand,
    optimizer: OptimizerMode,
) -> Result<
    (
        String,
        i64,
        UtilityInterval,
        CostInterval,
        Vec<ParetoFrontierJsonEntry>,
    ),
    String,
> {
    if is_durable_store_machine(ir) {
        let contract = prog.effective_effect_equiv(&ir.name);
        let use_opt = matches!(optimizer, OptimizerMode::EGraph)
            && matches!(contract, EffectEquivContract::DurableBeforeReply { .. });
        let trace = burst_durable_store_trace();
        let exact = lower_durable_store_exact(ir).map_err(|e| e.to_string())?;
        let er = run_durable_store_plan_wasm(&exact, &trace, 1, 5_000_000)
            .map_err(|e| e.to_string())?;
        let mut frontier = vec![ParetoFrontierJsonEntry {
            id: exact.name.clone(),
            family: "baseline_exact".to_owned(),
            total_cost: er.fuel_used,
            unit_fuel: er.fuel_used,
            code_size: exact.code_size,
            peak_cost: er.fuel_used,
        }];
        let (champ_id, champ_fuel, champ_size) = if use_opt {
            let gc = lower_durable_store_group_commit(ir, contract).map_err(|e| e.to_string())?;
            let gr = run_durable_store_plan_wasm(&gc, &trace, 1, 5_000_000)
                .map_err(|e| e.to_string())?;
            frontier.push(ParetoFrontierJsonEntry {
                id: gc.name.clone(),
                family: "group_commit".to_owned(),
                total_cost: gr.fuel_used,
                unit_fuel: gr.fuel_used,
                code_size: gc.code_size,
                peak_cost: gr.fuel_used,
            });
            (gc.name, gr.fuel_used, gc.code_size)
        } else {
            (exact.name, er.fuel_used, exact.code_size)
        };
        let bd = synthetic_breakdown(champ_fuel, champ_size);
        let u_int = util.evaluate_interval(&bd, champ_fuel, band);
        return Ok((champ_id, u_int.point, u_int, u_int.cost_interval, frontier));
    }

    if is_renderer_machine(ir) {
        let contract = prog.effective_effect_equiv(&ir.name);
        let use_opt = matches!(optimizer, OptimizerMode::EGraph)
            && matches!(contract, EffectEquivContract::DirtyRect { .. });
        let (bg, cmds) = sparse_renderer_trace();
        let full = lower_renderer_full_redraw(ir).map_err(|e| e.to_string())?;
        let fr = run_renderer_plan_wasm(&full, bg, &cmds, 1, 100_000_000)
            .map_err(|e| e.to_string())?;
        let mut frontier = vec![ParetoFrontierJsonEntry {
            id: full.name.clone(),
            family: "baseline_full_redraw".to_owned(),
            total_cost: fr.total_fuel,
            unit_fuel: fr.total_fuel,
            code_size: full.code_size,
            peak_cost: fr.avg_frame_fuel,
        }];
        let (champ_id, champ_fuel, champ_peak, champ_size) = if use_opt {
            let dirty = lower_renderer_dirty_rect(ir, contract).map_err(|e| e.to_string())?;
            let dr = run_renderer_plan_wasm(&dirty, bg, &cmds, 1, 100_000_000)
                .map_err(|e| e.to_string())?;
            frontier.push(ParetoFrontierJsonEntry {
                id: dirty.name.clone(),
                family: "dirty_rect".to_owned(),
                total_cost: dr.total_fuel,
                unit_fuel: dr.total_fuel,
                code_size: dirty.code_size,
                peak_cost: dr.avg_frame_fuel,
            });
            (dirty.name, dr.total_fuel, dr.avg_frame_fuel, dirty.code_size)
        } else {
            (full.name, fr.total_fuel, fr.avg_frame_fuel, full.code_size)
        };
        let bd = synthetic_breakdown(champ_fuel, champ_size);
        let u_int = util.evaluate_interval(&bd, champ_peak, band);
        return Ok((champ_id, u_int.point, u_int, u_int.cost_interval, frontier));
    }

    let search_res = match optimizer {
        OptimizerMode::EGraph => search_machine_plans(ir, cost_model, util, false),
        OptimizerMode::NoOp => {
            search_machine_plans_with_optimizer(ir, cost_model, util, false, &NoOpProducer)
        }
    };
    match search_res {
        Ok(report) => {
            let mut frontier = Vec::new();
            for entry in report.archive.qd.pareto_frontier() {
                let cand = report.candidates.iter().find(|c| c.id == entry.id);
                let total_cost = cand.map_or(entry.metrics.train_fuel, |c| c.breakdown.total_cost);
                let peak_cost = cand.map_or(entry.metrics.peak_pair_fuel, |c| c.peak_cost);
                frontier.push(ParetoFrontierJsonEntry {
                    id: entry.id.clone(),
                    family: entry.family.as_str().to_owned(),
                    total_cost,
                    unit_fuel: entry.metrics.train_fuel,
                    code_size: entry.metrics.code_size,
                    peak_cost,
                });
            }
            Ok((
                report.selection.champion_id,
                report.selection.utility_score,
                report.selection.champion_utility_interval,
                report.selection.champion_cost_interval,
                frontier,
            ))
        }
        Err(_) => {
            let ci = band.interval_for(0);
            let ui = UtilityInterval {
                point: 0,
                lower: 0,
                upper: 0,
                cost_interval: ci,
                peak_interval: ci,
            };
            Ok(("ir_only".to_owned(), 0, ui, ci, Vec::new()))
        }
    }
}

fn synthetic_breakdown(fuel: u64, code_size_bytes: usize) -> CostScoreBreakdown {
    CostScoreBreakdown {
        total_cost: fuel,
        unit_fuel: fuel,
        alu_cost: fuel,
        code_size_bytes,
        ..CostScoreBreakdown::default()
    }
}

fn is_durable_store_machine(ir: &MachineIr) -> bool {
    ir.effects.iter().any(|e| e.name == "WalAppend")
        && ir.effects.iter().any(|e| e.name == "Fsync")
        && ir.effects.iter().any(|e| e.name == "Respond")
        && ir.events.iter().any(|e| e.name == "write")
        && ir.events.iter().any(|e| e.name == "fsync_done")
        && ir.events.iter().any(|e| e.name == "crash")
}

fn is_renderer_machine(ir: &MachineIr) -> bool {
    !ir.buffers.is_empty()
        && ir.effects.iter().any(|e| e.name == "PresentFrame")
        && ir.events.iter().any(|e| e.name == "draw_rect")
}

#[allow(clippy::too_many_arguments)]
fn render_explain_json(
    machine: &str,
    file: &str,
    cost_model: &str,
    band: &CalibratedErrorBand,
    champion: &str,
    utility_score: i64,
    utility_interval: UtilityInterval,
    cost_interval: CostInterval,
    pareto_frontier: &[ParetoFrontierJsonEntry],
    constraint_profile: &ConstraintProfileReport,
    risk_summary: &RiskLedgerReplaySummary,
) -> String {
    let mut out = String::with_capacity(2048);
    let _ = write!(out, r#"{{"schema_version":{EXPLAIN_SCHEMA_VERSION},"machine":"#);
    push_json_str(&mut out, machine);
    out.push_str(r#","file":"#);
    push_json_str(&mut out, file);
    out.push_str(r#","cost_model":"#);
    push_json_str(&mut out, cost_model);
    let _ = write!(
        out,
        r#","calibrated_band":{{"alpha":{:.6},"alpha_bps":{},"min_speedup":{:.6},"snapshot_hash":"{}"}},"champion":"#,
        band.alpha_f64(),
        band.alpha_bps,
        band.min_speedup_ratio(),
        to_hex(&band.snapshot_hash),
    );
    push_json_str(&mut out, champion);
    let _ = write!(
        out,
        r#","utility_score":{},"utility_interval":{{"point":{},"lower":{},"upper":{}}},"cost_interval":{{"point":{},"lower":{},"upper":{}}},"pareto_frontier":["#,
        utility_score,
        utility_interval.point,
        utility_interval.lower,
        utility_interval.upper,
        cost_interval.point,
        cost_interval.lower,
        cost_interval.upper,
    );
    for (i, entry) in pareto_frontier.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        entry.push_json(&mut out);
    }
    out.push_str(r#"],"constraint_profile":"#);
    constraint_profile.push_json(&mut out);
    out.push_str(r#","risk_ledger":"#);
    push_risk_ledger_json(&mut out, risk_summary);
    out.push_str("}\n");
    out
}

fn push_escalation_job_json(out: &mut String, job: &ProofEscalationJob) {
    let status_str = match job.status {
        EscalationJobStatus::Queued => "queued".to_owned(),
        EscalationJobStatus::Discharged { deductive_thm_hash } => {
            format!("discharged:{}", to_hex(&deductive_thm_hash))
        }
    };
    let _ = write!(
        out,
        r#"{{"job_id":"{}","candidate_module_hash":"{}","current_eps_neg_log2":{},"target_scope":"#,
        to_hex(&job.job_id),
        to_hex(&job.candidate_module_hash),
        job.current_eps_neg_log2,
    );
    push_json_str(out, &job.target_scope.to_string());
    out.push_str(r#","trigger_reason":"#);
    push_json_str(out, job.trigger_reason.as_str());
    let _ = write!(out, r#","queued_at_seq":{},"status":"#, job.queued_at_seq);
    push_json_str(out, &status_str);
    out.push('}');
}

fn push_risk_ledger_json(out: &mut String, summary: &RiskLedgerReplaySummary) {
    let scope_str = summary
        .active_proof_scope
        .map_or_else(|| "unspecified".to_owned(), |s| s.to_string());
    let proved_eps_str = summary.active_proof_scope.map_or_else(
        || "eps=0".to_owned(),
        |s| RiskLedgerReplaySummary::proved_eps_label(s, &summary.active_proved_eps),
    );
    let rem_str = summary
        .remaining_risk_budget
        .as_ref()
        .map_or_else(|| "deductive_only".to_owned(), DyadicRisk::to_string);
    let _ = write!(
        out,
        r#"{{"has_risk_ledger":{},"proof_scope":"#,
        summary.has_risk_ledger
    );
    push_json_str(out, &scope_str);
    out.push_str(r#","proved_eps":"#);
    push_json_str(out, &proved_eps_str);
    out.push_str(r#","cumulative_risk_used":"#);
    push_json_str(out, &summary.cumulative_risk_used.to_string());
    out.push_str(r#","remaining_risk_budget":"#);
    push_json_str(out, &rem_str);
    let _ = write!(
        out,
        r#","risk_budget_ok":{},"active_incumbent_mode":"#,
        summary.risk_budget_ok
    );
    push_json_str(out, &summary.active_incumbent_mode);
    out.push_str(r#","queued_escalation_jobs":["#);
    for (i, job) in summary.queued_escalation_jobs.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        push_escalation_job_json(out, job);
    }
    out.push_str(r#"],"discharged_escalation_jobs":["#);
    for (i, job) in summary.discharged_escalation_jobs.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        push_escalation_job_json(out, job);
    }
    out.push_str(r#"],"deployed_artifacts":["#);
    for (i, art) in summary.deployed_artifacts.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let art_eps = RiskLedgerReplaySummary::proved_eps_label(art.proof_scope, &art.proved_eps);
        let _ = write!(out, r#"{{"seq":{},"label":"#, art.seq);
        push_json_str(out, &art.label);
        let _ = write!(out, r#","module_hash":"{}","activation_mode":"#, to_hex(&art.module_hash));
        push_json_str(out, &art.activation_mode);
        out.push_str(r#","proof_scope":"#);
        push_json_str(out, &art.proof_scope.to_string());
        out.push_str(r#","proved_eps":"#);
        push_json_str(out, &art_eps);
        let _ = write!(
            out,
            r#","blast_radius":{},"is_active":{}}}"#,
            art.blast_radius, art.is_active
        );
    }
    out.push_str("]}");
}
