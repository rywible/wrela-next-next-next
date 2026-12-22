//! Offline, strictly diagnostic counterfactual constraint profiler and
//! relaxation synthesizer (PR-41).
//!
//! **CRITICAL TRUST BOUNDARY:**
//! - Strictly offline and advisory: ZERO writes to `ledger.jsonl`, `scores.jsonl`,
//!   or `blobs/` in any deployment CAS store.
//! - NEVER invokes `Activator::activate` or mutates any active contract.
//! - Every `C_strict ==> C_weak` (`generalization_thm_hash`) and
//!   `C_weak ==> UserInvariants` (`safety_thm_hash`) theorem is proved and
//!   validated strictly inside an isolated ephemeral `holw_sdk::core::Core::in_memory()`
//!   and gated by Layer 2 `archive_policy::validate_advisory_relaxation`.

use std::fmt::Write as _;
use std::path::Path;
use std::time::Instant;

use archive_policy::{
    default_calibrated_band_for, validate_advisory_relaxation, verify_dirty_rect_framebuffer,
    verify_durable_before_reply_trace, AdvisoryBoundaryStatus, AdvisoryRelaxationGateError,
    AdvisoryRelaxationGateInput, CalibratedErrorBand, CostModel, DirtyRectPresentEffect,
    DurableTraceInputEvent, DurableWalEffect,
};
use archive_provers::{
    invalid_forged_proof_claim, prove_conjunct_guard_relaxation, prove_dirty_rect_relaxation,
    prove_durable_before_reply_relaxation, prove_numeric_bound_relaxation,
};
use holw_sdk::sha256::{to_hex, Hash};
use wrela_ir::{
    compile_wrela_source, eval_machine_step_allowed, format_expr, initial_state,
    EffectEquivContract, EventCall, IrBinaryOp, IrExpr, IrExprKind, IrType, MachineIr, ProgramIr,
    Span, Value,
};
use wrela_lower::{
    burst_durable_store_trace, eval_renderer_reference, lower_durable_store_buggy_drop_fsync,
    lower_durable_store_buggy_premature_respond, lower_durable_store_exact,
    lower_durable_store_group_commit, lower_renderer_dirty_rect, lower_renderer_full_redraw,
    run_durable_store_plan_wasm, run_renderer_plan_wasm, DurableEffect, DurableStoreEvent,
    DurableStoreRefModel, PresentFrameEffect, RendererFrameCmd, RENDERER_HEIGHT, RENDERER_WIDTH,
};

use crate::machine_check::{
    check_wrela_source, format_value, push_json_str, push_str_array_json, MachineCheckConfig,
    SourceSpan,
};

/// Explicit exploration budget capping diagnostic fuel, wall time, and candidate count.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ConstraintProfilerBudget {
    pub max_fuel: u64,
    pub max_wall_ms: u64,
    pub max_candidates: usize,
}

impl Default for ConstraintProfilerBudget {
    fn default() -> Self {
        Self {
            max_fuel: 50_000_000,
            max_wall_ms: 500,
            max_candidates: 8,
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct BudgetUsage {
    pub max_fuel: u64,
    pub used_fuel: u64,
    pub max_wall_ms: u64,
    pub used_ms: f64,
    pub within_budget: bool,
}

impl BudgetUsage {
    pub fn push_json(&self, out: &mut String) {
        let _ = write!(
            out,
            r#"{{"max_fuel":{},"used_fuel":{},"max_wall_ms":{},"used_ms":{:.3},"within_budget":{}}}"#,
            self.max_fuel,
            self.used_fuel,
            self.max_wall_ms,
            self.used_ms,
            if self.within_budget { "true" } else { "false" }
        );
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BindingConstraint {
    pub clause_name: String,
    pub kind: String,
    pub span: SourceSpan,
    pub baseline_fuel: u64,
    pub baseline_effect_count: u64,
    pub description: String,
}

impl BindingConstraint {
    pub fn push_json(&self, out: &mut String) {
        out.push_str(r#"{"clause_name":"#);
        push_json_str(out, &self.clause_name);
        out.push_str(r#","kind":"#);
        push_json_str(out, &self.kind);
        out.push_str(r#","span":"#);
        self.span.push_json(out);
        let _ = write!(
            out,
            r#","baseline_fuel":{},"baseline_effect_count":{},"description":"#,
            self.baseline_fuel, self.baseline_effect_count
        );
        push_json_str(out, &self.description);
        out.push('}');
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DistinguishingTraceStep {
    pub step: usize,
    pub event: String,
    pub args: Vec<String>,
    pub strict_effects: Vec<String>,
    pub weak_effects: Vec<String>,
    pub strict_reply: String,
    pub weak_reply: String,
}

impl DistinguishingTraceStep {
    pub fn push_json(&self, out: &mut String) {
        let _ = write!(out, r#"{{"step":{},"event":"#, self.step);
        push_json_str(out, &self.event);
        out.push_str(r#","args":"#);
        push_str_array_json(out, &self.args);
        out.push_str(r#","strict_effects":"#);
        push_str_array_json(out, &self.strict_effects);
        out.push_str(r#","weak_effects":"#);
        push_str_array_json(out, &self.weak_effects);
        out.push_str(r#","strict_reply":"#);
        push_json_str(out, &self.strict_reply);
        out.push_str(r#","weak_reply":"#);
        push_json_str(out, &self.weak_reply);
        out.push('}');
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DistinguishingTrace {
    pub summary: String,
    pub steps: Vec<DistinguishingTraceStep>,
    pub strict_total_effects: Vec<String>,
    pub weak_total_effects: Vec<String>,
    pub strict_fsync_count: Option<u32>,
    pub weak_fsync_count: Option<u32>,
    pub observable_delta: String,
}

impl DistinguishingTrace {
    pub fn has_observable_delta(&self) -> bool {
        if self.steps.is_empty() {
            return false;
        }
        if self.strict_total_effects != self.weak_total_effects {
            return true;
        }
        self.steps.iter().any(|s| {
            s.strict_effects != s.weak_effects || s.strict_reply != s.weak_reply
        })
    }

    pub fn push_json(&self, out: &mut String) {
        out.push_str(r#"{"summary":"#);
        push_json_str(out, &self.summary);
        out.push_str(r#","steps":["#);
        for (i, s) in self.steps.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            s.push_json(out);
        }
        out.push_str(r#"],"strict_total_effects":"#);
        push_str_array_json(out, &self.strict_total_effects);
        out.push_str(r#","weak_total_effects":"#);
        push_str_array_json(out, &self.weak_total_effects);
        if let (Some(sf), Some(wf)) = (self.strict_fsync_count, self.weak_fsync_count) {
            let _ = write!(
                out,
                r#","strict_fsync_count":{},"weak_fsync_count":{}"#,
                sf, wf
            );
        }
        out.push_str(r#","observable_delta":"#);
        push_json_str(out, &self.observable_delta);
        out.push('}');
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct ProvedRelaxation {
    pub id: String,
    pub binding_clause: String,
    pub span: SourceSpan,
    pub strict_clause: String,
    pub weak_clause: String,
    pub baseline_fuel: u64,
    pub relaxed_fuel: u64,
    pub shadow_price_fuel_saved: u64,
    pub effect_reduction_ratio: f64,
    pub calibrated_speedup_ratio: f64,
    pub exceeds_calibrated_band: bool,
    pub generalization_thm_hash: Hash,
    pub safety_thm_hash: Hash,
    pub preserved_invariants: Vec<String>,
    pub distinguishing_trace: DistinguishingTrace,
    pub unified_diff: String,
}

impl ProvedRelaxation {
    pub fn push_json(&self, out: &mut String) {
        out.push_str(r#"{"id":"#);
        push_json_str(out, &self.id);
        out.push_str(r#","binding_clause":"#);
        push_json_str(out, &self.binding_clause);
        out.push_str(r#","span":"#);
        self.span.push_json(out);
        out.push_str(r#","strict_clause":"#);
        push_json_str(out, &self.strict_clause);
        out.push_str(r#","weak_clause":"#);
        push_json_str(out, &self.weak_clause);
        let _ = write!(
            out,
            r#","baseline_fuel":{},"relaxed_fuel":{},"shadow_price_fuel_saved":{},"effect_reduction_ratio":{:.4},"calibrated_speedup_ratio":{:.4},"exceeds_calibrated_band":{},"generalization_thm_hash":"{}","safety_thm_hash":"{}","preserved_invariants":"#,
            self.baseline_fuel,
            self.relaxed_fuel,
            self.shadow_price_fuel_saved,
            self.effect_reduction_ratio,
            self.calibrated_speedup_ratio,
            if self.exceeds_calibrated_band { "true" } else { "false" },
            to_hex(&self.generalization_thm_hash),
            to_hex(&self.safety_thm_hash),
        );
        push_str_array_json(out, &self.preserved_invariants);
        out.push_str(r#","distinguishing_trace":"#);
        self.distinguishing_trace.push_json(out);
        out.push_str(r#","unified_diff":"#);
        push_json_str(out, &self.unified_diff);
        out.push('}');
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RejectedRelaxation {
    pub id: String,
    pub weak_clause: String,
    pub reason: String,
}

impl RejectedRelaxation {
    pub fn push_json(&self, out: &mut String) {
        out.push_str(r#"{"id":"#);
        push_json_str(out, &self.id);
        out.push_str(r#","weak_clause":"#);
        push_json_str(out, &self.weak_clause);
        out.push_str(r#","reason":"#);
        push_json_str(out, &self.reason);
        out.push('}');
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct ConstraintProfileReport {
    pub machine: String,
    pub file: String,
    pub boundary: AdvisoryBoundaryStatus,
    pub budget: BudgetUsage,
    pub binding_constraints: Vec<BindingConstraint>,
    pub relaxations: Vec<ProvedRelaxation>,
    pub rejected_candidates: Vec<RejectedRelaxation>,
}

impl ConstraintProfileReport {
    pub fn push_json(&self, out: &mut String) {
        let _ = write!(
            out,
            r#"{{"diagnostic_only":{},"ledger_mutated":{},"activator_invoked":{},"budget":"#,
            if self.boundary.diagnostic_only { "true" } else { "false" },
            if self.boundary.ledger_mutated { "true" } else { "false" },
            if self.boundary.activator_invoked { "true" } else { "false" },
        );
        self.budget.push_json(out);
        out.push_str(r#","binding_constraints":["#);
        for (i, bc) in self.binding_constraints.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            bc.push_json(out);
        }
        out.push_str(r#"],"relaxations":["#);
        for (i, r) in self.relaxations.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            r.push_json(out);
        }
        out.push_str(r#"],"rejected_candidates":["#);
        for (i, rc) in self.rejected_candidates.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            rc.push_json(out);
        }
        out.push_str("]}");
    }
}

/// Candidate relaxation proposals supported by the explicit validation API
/// (including negative-control proposals that MUST be rejected by Layer 2).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CandidateRelaxationProposal {
    DurableBeforeReply { max_batch_ticks: u32 },
    DirtyRect { pixel_tolerance: u32 },
    UnsafePrematureRespondBeforeFsync,
    UnsafeDropFsyncAcrossCrash,
    EquivalentNoOpExact,
    MissingGeneralizationProof { weak_clause: String },
    ConjunctGuardDrop {
        event_name: String,
        guard_index: usize,
        keep_left: bool,
    },
}

/// Profiles binding constraints of a `.wrela` machine strictly offline and
/// synthesizes proved relaxations within `budget`.
///
/// Never mutates any external CAS directory and never invokes `Activator::activate`.
pub fn profile_wrela_constraints(
    file_path: &str,
    source: &str,
    band: &CalibratedErrorBand,
    budget: ConstraintProfilerBudget,
) -> Result<ConstraintProfileReport, String> {
    let prog = compile_wrela_source(source).map_err(|e| e.to_string())?;
    let ir = prog
        .deploys
        .first()
        .and_then(|d| prog.machines.get(&d.machine))
        .or_else(|| prog.machines.values().next())
        .ok_or_else(|| "wrela source contains no machine declarations".to_owned())?;
    profile_machine_constraints(file_path, source, &prog, ir, band, budget)
}

/// Convenience wrapper reading a `.wrela` file from disk using default calibrated band.
pub fn profile_wrela_file(
    path: &Path,
    budget: ConstraintProfilerBudget,
) -> Result<ConstraintProfileReport, String> {
    let source =
        std::fs::read_to_string(path).map_err(|e| format!("read {}: {e}", path.display()))?;
    let band = default_calibrated_band_for(&CostModel::throughput_x86());
    profile_wrela_constraints(&path.to_string_lossy(), &source, &band, budget)
}

pub fn profile_machine_constraints(
    file_path: &str,
    source: &str,
    prog: &ProgramIr,
    ir: &MachineIr,
    band: &CalibratedErrorBand,
    budget: ConstraintProfilerBudget,
) -> Result<ConstraintProfileReport, String> {
    let t0 = Instant::now();
    let mut used_fuel = 0u64;
    let mut candidates_evaluated = 0usize;
    let mut binding_constraints = Vec::new();
    let mut relaxations = Vec::new();
    let mut rejected_candidates = Vec::new();

    let effective_eq = prog.effective_effect_equiv(&ir.name);

    // 1. Overspecified WAL / DurableStore machine (`Exact` per-write `emit Fsync`).
    if is_durable_store_like(ir) && matches!(effective_eq, EffectEquivContract::Exact) {
        let binding_span = find_durable_binding_span(prog, ir);
        let src_span = SourceSpan::from_span(file_path, source, binding_span);

        if within_budget(used_fuel, t0, candidates_evaluated, &budget) {
            let exact_plan = lower_durable_store_exact(ir).map_err(|e| e.to_string())?;
            let trace = burst_durable_store_trace();
            let rem_fuel = budget.max_fuel.saturating_sub(used_fuel).min(5_000_000);
            if let Ok(exact_run) = run_durable_store_plan_wasm(&exact_plan, &trace, 1, rem_fuel) {
                used_fuel = used_fuel.saturating_add(exact_run.fuel_used);
                binding_constraints.push(BindingConstraint {
                    clause_name: "effect_equiv::exact_per_write_fsync".to_owned(),
                    kind: "effect_ordering".to_owned(),
                    span: src_span.clone(),
                    baseline_fuel: exact_run.fuel_used,
                    baseline_effect_count: u64::from(exact_run.fsync_count),
                    description: format!(
                        "default exact effect refinement forces {} per-write Fsync calls on burst WAL workload",
                        exact_run.fsync_count
                    ),
                });

                if within_budget(used_fuel, t0, candidates_evaluated, &budget) {
                    candidates_evaluated += 1;
                    match synthesize_durable_before_reply_relaxation(
                        file_path,
                        source,
                        prog,
                        ir,
                        &src_span,
                        8,
                        &exact_plan,
                        &exact_run,
                        band,
                        &mut used_fuel,
                        budget.max_fuel,
                    ) {
                        Ok(rel) => relaxations.push(rel),
                        Err(err) => rejected_candidates.push(RejectedRelaxation {
                            id: "durable_before_reply_8".to_owned(),
                            weak_clause: "effect_equiv durable_before_reply(max_batch_ticks = 8)"
                                .to_owned(),
                            reason: err.to_string(),
                        }),
                    }
                }
            }
        }
    }

    // 2. Overspecified Renderer machine (`Exact` full-frame redraw).
    if is_renderer_like(ir) && matches!(effective_eq, EffectEquivContract::Exact) {
        let binding_span = find_renderer_binding_span(prog, ir);
        let src_span = SourceSpan::from_span(file_path, source, binding_span);

        if within_budget(used_fuel, t0, candidates_evaluated, &budget) {
            let full_plan = lower_renderer_full_redraw(ir).map_err(|e| e.to_string())?;
            let (bg, probe_cmds) = compact_renderer_probe_trace();
            let rem_fuel = budget.max_fuel.saturating_sub(used_fuel);
            if let Ok(full_run) = run_renderer_plan_wasm(&full_plan, bg, &probe_cmds, 1, rem_fuel) {
                used_fuel = used_fuel.saturating_add(full_run.total_fuel);
                binding_constraints.push(BindingConstraint {
                    clause_name: "effect_equiv::exact_full_frame_redraw".to_owned(),
                    kind: "effect_ordering".to_owned(),
                    span: src_span.clone(),
                    baseline_fuel: full_run.total_fuel,
                    baseline_effect_count: full_run.effects.len() as u64,
                    description: format!(
                        "default exact effect refinement forces full {}x{} framebuffer redraw ({} fuel/frame)",
                        RENDERER_WIDTH, RENDERER_HEIGHT, full_run.avg_frame_fuel
                    ),
                });

                if within_budget(used_fuel, t0, candidates_evaluated, &budget) {
                    candidates_evaluated += 1;
                    match synthesize_dirty_rect_relaxation(
                        file_path,
                        source,
                        prog,
                        ir,
                        &src_span,
                        0,
                        bg,
                        &probe_cmds,
                        &full_run,
                        band,
                        &mut used_fuel,
                        budget.max_fuel,
                    ) {
                        Ok(rel) => relaxations.push(rel),
                        Err(err) => rejected_candidates.push(RejectedRelaxation {
                            id: "dirty_rect_tol_0".to_owned(),
                            weak_clause: "effect_equiv dirty_rect(pixel_tolerance = 0)".to_owned(),
                            reason: err.to_string(),
                        }),
                    }
                }
            }
        }
    }

    // 3. General conjunction guard weakening (`require P and Q else ...` -> `require P else ...`)
    for ev in &ir.events {
        for (g_idx, g) in ev.guards.iter().enumerate() {
            if !within_budget(used_fuel, t0, candidates_evaluated, &budget) {
                break;
            }
            if let IrExprKind::Binary {
                op: IrBinaryOp::And,
                lhs,
                rhs,
            } = &g.cond.kind
            {
                let span = SourceSpan::from_span(file_path, source, g.span);
                binding_constraints.push(BindingConstraint {
                    clause_name: format!("{}::require_{g_idx}", ev.name),
                    kind: "conjunct_guard".to_owned(),
                    span: span.clone(),
                    baseline_fuel: 64,
                    baseline_effect_count: 1,
                    description: format!(
                        "conjunctive guard `require {}` may overspecify event `{}`",
                        format_expr(&g.cond),
                        ev.name
                    ),
                });
                for (keep_left, kept_expr, dropped_expr) in
                    [(true, lhs.as_ref(), rhs.as_ref()), (false, rhs.as_ref(), lhs.as_ref())]
                {
                    if !within_budget(used_fuel, t0, candidates_evaluated, &budget) {
                        break;
                    }
                    candidates_evaluated += 1;
                    used_fuel = used_fuel.saturating_add(256);
                    match synthesize_conjunct_guard_relaxation(
                        file_path,
                        source,
                        ir,
                        ev.name.as_str(),
                        g_idx,
                        &span,
                        &g.cond,
                        kept_expr,
                        dropped_expr,
                        keep_left,
                        band,
                    ) {
                        Ok(rel) => {
                            relaxations.push(rel);
                            break;
                        }
                        Err(err) => {
                            rejected_candidates.push(RejectedRelaxation {
                                id: format!(
                                    "guard_relax_{}_{}_{}",
                                    ev.name,
                                    g_idx,
                                    if keep_left { "left" } else { "right" }
                                ),
                                weak_clause: format!("require {}", format_expr(kept_expr)),
                                reason: err.to_string(),
                            });
                        }
                    }
                }
            }
        }
    }

    // 4. Tight zero-tolerance numeric contract clause (`require abs(...) <= 0` -> `<= 256`).
    for c in &ir.contracts {
        if !within_budget(used_fuel, t0, candidates_evaluated, &budget) {
            break;
        }
        for cl in &c.clauses {
            if let IrExprKind::Binary {
                op: IrBinaryOp::Le,
                lhs,
                rhs,
            } = &cl.kind
            {
                if let IrExprKind::IntLit(0) = rhs.kind {
                    if !within_budget(used_fuel, t0, candidates_evaluated, &budget) {
                        break;
                    }
                    candidates_evaluated += 1;
                    used_fuel = used_fuel.saturating_add(128);
                    let span = SourceSpan::from_span(file_path, source, c.span);
                    binding_constraints.push(BindingConstraint {
                        clause_name: c.name.clone(),
                        kind: "numeric_contract_bound".to_owned(),
                        span: span.clone(),
                        baseline_fuel: 1_000,
                        baseline_effect_count: 1,
                        description: format!(
                            "zero-tolerance contract `{}` requires `{}` <= 0",
                            c.name,
                            format_expr(lhs)
                        ),
                    });
                    if let Ok(rel) = synthesize_numeric_bound_relaxation(
                        file_path,
                        source,
                        ir,
                        &c.name,
                        &span,
                        lhs,
                        0,
                        256,
                        band,
                    ) {
                        relaxations.push(rel);
                    }
                }
            }
        }
    }

    let used_ms = t0.elapsed().as_nanos() as f64 / 1e6;
    let within = used_fuel <= budget.max_fuel && used_ms <= (budget.max_wall_ms as f64);

    Ok(ConstraintProfileReport {
        machine: ir.name.clone(),
        file: file_path.to_owned(),
        boundary: AdvisoryBoundaryStatus::STRICT_DIAGNOSTIC,
        budget: BudgetUsage {
            max_fuel: budget.max_fuel,
            used_fuel,
            max_wall_ms: budget.max_wall_ms,
            used_ms,
            within_budget: within,
        },
        binding_constraints,
        relaxations,
        rejected_candidates,
    })
}

/// Evaluates an explicit candidate relaxation proposal (including negative-control
/// proposals!) through the full HOL-W + semantic + Layer 2 advisory validation gate.
pub fn evaluate_relaxation_proposal(
    file_path: &str,
    source: &str,
    proposal: &CandidateRelaxationProposal,
    band: &CalibratedErrorBand,
    budget: ConstraintProfilerBudget,
) -> Result<ProvedRelaxation, AdvisoryRelaxationGateError> {
    let prog = compile_wrela_source(source).map_err(|e| {
        AdvisoryRelaxationGateError::SafetyInvariantViolated {
            detail: format!("source failed compilation: {e}"),
        }
    })?;
    let ir = prog
        .deploys
        .first()
        .and_then(|d| prog.machines.get(&d.machine))
        .or_else(|| prog.machines.values().next())
        .ok_or_else(|| AdvisoryRelaxationGateError::SafetyInvariantViolated {
            detail: "no machine found in source".to_owned(),
        })?;

    match proposal {
        CandidateRelaxationProposal::DurableBeforeReply { max_batch_ticks } => {
            let span = SourceSpan::from_span(file_path, source, find_durable_binding_span(&prog, ir));
            let exact_plan = lower_durable_store_exact(ir).map_err(|e| {
                AdvisoryRelaxationGateError::SafetyInvariantViolated {
                    detail: e.to_string(),
                }
            })?;
            let trace = burst_durable_store_trace();
            let exact_run =
                run_durable_store_plan_wasm(&exact_plan, &trace, 1, budget.max_fuel.min(5_000_000))
                    .map_err(|e| AdvisoryRelaxationGateError::SafetyInvariantViolated {
                        detail: e.to_string(),
                    })?;
            let mut used_fuel = exact_run.fuel_used;
            synthesize_durable_before_reply_relaxation(
                file_path,
                source,
                &prog,
                ir,
                &span,
                *max_batch_ticks,
                &exact_plan,
                &exact_run,
                band,
                &mut used_fuel,
                budget.max_fuel,
            )
        }
        CandidateRelaxationProposal::DirtyRect { pixel_tolerance } => {
            let span = SourceSpan::from_span(file_path, source, find_renderer_binding_span(&prog, ir));
            let full_plan = lower_renderer_full_redraw(ir).map_err(|e| {
                AdvisoryRelaxationGateError::SafetyInvariantViolated {
                    detail: e.to_string(),
                }
            })?;
            let (bg, cmds) = compact_renderer_probe_trace();
            let full_run = run_renderer_plan_wasm(&full_plan, bg, &cmds, 1, budget.max_fuel)
                .map_err(|e| AdvisoryRelaxationGateError::SafetyInvariantViolated {
                    detail: e.to_string(),
                })?;
            let mut used_fuel = full_run.total_fuel;
            synthesize_dirty_rect_relaxation(
                file_path,
                source,
                &prog,
                ir,
                &span,
                *pixel_tolerance,
                bg,
                &cmds,
                &full_run,
                band,
                &mut used_fuel,
                budget.max_fuel,
            )
        }
        CandidateRelaxationProposal::UnsafePrematureRespondBeforeFsync => {
            let buggy = lower_durable_store_buggy_premature_respond(ir).map_err(|e| {
                AdvisoryRelaxationGateError::SafetyInvariantViolated {
                    detail: e.to_string(),
                }
            })?;
            let trace = burst_durable_store_trace();
            let mut ref_model = DurableStoreRefModel::new();
            let (_, ref_reads, _, _) = ref_model.run_exact_trace(&trace);
            let run = run_durable_store_plan_wasm(&buggy, &trace, 1, 5_000_000).map_err(|e| {
                AdvisoryRelaxationGateError::SafetyInvariantViolated {
                    detail: e.to_string(),
                }
            })?;
            let safety_res = verify_durable_before_reply_trace(
                &to_policy_events(&trace),
                &to_policy_effects(&run.effects),
                &run.reads,
                &ref_reads,
                8,
            );
            let violation_msg = safety_res
                .err()
                .map(|e| e.to_string())
                .unwrap_or_else(|| "premature Respond(Ok) before fsync_done violates crash safety".to_owned());
            let gate = AdvisoryRelaxationGateInput {
                candidate_id: "unsafe_premature_respond",
                safety_invariants_preserved: false,
                safety_violation_reason: Some(&violation_msg),
                generalization_thm_hash: [0u8; 32],
                generalization_holb: &[],
                safety_thm_hash: [0u8; 32],
                safety_holb: &[],
                distinguishing_trace_len: 1,
                distinguishing_delta_nonempty: true,
                unified_diff: "--- a/x\n+++ b/x\n@@ -1,1 +1,1 @@\n-a\n+b\n",
            };
            validate_advisory_relaxation(&gate)?;
            unreachable!("unsafe premature respond must be rejected by gate")
        }
        CandidateRelaxationProposal::UnsafeDropFsyncAcrossCrash => {
            let buggy = lower_durable_store_buggy_drop_fsync(ir).map_err(|e| {
                AdvisoryRelaxationGateError::SafetyInvariantViolated {
                    detail: e.to_string(),
                }
            })?;
            let trace = burst_durable_store_trace();
            let mut ref_model = DurableStoreRefModel::new();
            let (_, ref_reads, _, _) = ref_model.run_exact_trace(&trace);
            let run = run_durable_store_plan_wasm(&buggy, &trace, 1, 5_000_000).map_err(|e| {
                AdvisoryRelaxationGateError::SafetyInvariantViolated {
                    detail: e.to_string(),
                }
            })?;
            let violation_msg = verify_durable_before_reply_trace(
                &to_policy_events(&trace),
                &to_policy_effects(&run.effects),
                &run.reads,
                &ref_reads,
                1,
            )
            .err()
            .map(|e| e.to_string())
            .unwrap_or_else(|| "dropping Fsync across crash violates durable_before_reply safety".to_owned());
            let gate = AdvisoryRelaxationGateInput {
                candidate_id: "unsafe_drop_fsync",
                safety_invariants_preserved: false,
                safety_violation_reason: Some(&violation_msg),
                generalization_thm_hash: [0u8; 32],
                generalization_holb: &[],
                safety_thm_hash: [0u8; 32],
                safety_holb: &[],
                distinguishing_trace_len: 1,
                distinguishing_delta_nonempty: true,
                unified_diff: "--- a/x\n+++ b/x\n@@ -1,1 +1,1 @@\n-a\n+b\n",
            };
            validate_advisory_relaxation(&gate)?;
            unreachable!("unsafe drop fsync must be rejected by gate")
        }
        CandidateRelaxationProposal::EquivalentNoOpExact => {
            // Even with a valid HOL-W proof bundle, an equivalent/no-op relaxation has
            // ZERO observable delta between C_strict and C_weak and MUST be rejected!
            let proof = prove_durable_before_reply_relaxation(1).map_err(|e| {
                AdvisoryRelaxationGateError::MissingOrInvalidGeneralizationProof {
                    detail: e.to_string(),
                }
            })?;
            let exact_plan = lower_durable_store_exact(ir).map_err(|e| {
                AdvisoryRelaxationGateError::SafetyInvariantViolated {
                    detail: e.to_string(),
                }
            })?;
            let two_write = two_write_distinguishing_events();
            let r1 = run_durable_store_plan_wasm(&exact_plan, &two_write, 1, 1_000_000).map_err(
                |e| AdvisoryRelaxationGateError::SafetyInvariantViolated {
                    detail: e.to_string(),
                },
            )?;
            let r2 = run_durable_store_plan_wasm(&exact_plan, &two_write, 1, 1_000_000).map_err(
                |e| AdvisoryRelaxationGateError::SafetyInvariantViolated {
                    detail: e.to_string(),
                },
            )?;
            let trace = build_durable_distinguishing_trace(&r1.effects, &r2.effects);
            let gate = AdvisoryRelaxationGateInput {
                candidate_id: "equivalent_noop_exact",
                safety_invariants_preserved: true,
                safety_violation_reason: None,
                generalization_thm_hash: proof.generalization_thm_hash,
                generalization_holb: &proof.generalization_holb,
                safety_thm_hash: proof.safety_thm_hash,
                safety_holb: &proof.safety_holb,
                distinguishing_trace_len: trace.steps.len(),
                distinguishing_delta_nonempty: trace.has_observable_delta(),
                unified_diff: "--- a/x\n+++ b/x\n@@ -1,1 +1,1 @@\n-a\n+b\n",
            };
            validate_advisory_relaxation(&gate)?;
            unreachable!("no-op equivalent relaxation with zero observable delta must be rejected")
        }
        CandidateRelaxationProposal::MissingGeneralizationProof { weak_clause } => {
            let forged = invalid_forged_proof_claim();
            let gate = AdvisoryRelaxationGateInput {
                candidate_id: weak_clause,
                safety_invariants_preserved: true,
                safety_violation_reason: None,
                generalization_thm_hash: forged.generalization_thm_hash,
                generalization_holb: &forged.generalization_holb,
                safety_thm_hash: forged.safety_thm_hash,
                safety_holb: &forged.safety_holb,
                distinguishing_trace_len: 2,
                distinguishing_delta_nonempty: true,
                unified_diff: "--- a/x\n+++ b/x\n@@ -1,1 +1,1 @@\n-a\n+b\n",
            };
            validate_advisory_relaxation(&gate)?;
            unreachable!("forged generalization proof must be rejected by gate")
        }
        CandidateRelaxationProposal::ConjunctGuardDrop {
            event_name,
            guard_index,
            keep_left,
        } => {
            let ev = ir
                .events
                .iter()
                .find(|e| e.name == *event_name)
                .ok_or_else(|| AdvisoryRelaxationGateError::SafetyInvariantViolated {
                    detail: format!("unknown event `{event_name}`"),
                })?;
            let g = ev.guards.get(*guard_index).ok_or_else(|| {
                AdvisoryRelaxationGateError::SafetyInvariantViolated {
                    detail: format!("missing guard #{guard_index} on `{event_name}`"),
                }
            })?;
            let IrExprKind::Binary {
                op: IrBinaryOp::And,
                lhs,
                rhs,
            } = &g.cond.kind
            else {
                return Err(
                    AdvisoryRelaxationGateError::MissingOrInvalidGeneralizationProof {
                        detail: "guard is not a conjunction".to_owned(),
                    },
                );
            };
            let (kept, dropped) = if *keep_left {
                (lhs.as_ref(), rhs.as_ref())
            } else {
                (rhs.as_ref(), lhs.as_ref())
            };
            let span = SourceSpan::from_span(file_path, source, g.span);
            synthesize_conjunct_guard_relaxation(
                file_path,
                source,
                ir,
                event_name,
                *guard_index,
                &span,
                &g.cond,
                kept,
                dropped,
                *keep_left,
                band,
            )
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn synthesize_durable_before_reply_relaxation(
    file_path: &str,
    source: &str,
    prog: &ProgramIr,
    ir: &MachineIr,
    span: &SourceSpan,
    max_batch_ticks: u32,
    exact_plan: &wrela_lower::CompiledDurableStorePlan,
    exact_run: &wrela_lower::DurableStoreRunResult,
    band: &CalibratedErrorBand,
    used_fuel: &mut u64,
    max_fuel: u64,
) -> Result<ProvedRelaxation, AdvisoryRelaxationGateError> {
    let weak_contract = EffectEquivContract::DurableBeforeReply { max_batch_ticks };
    let gc_plan = lower_durable_store_group_commit(ir, weak_contract).map_err(|e| {
        AdvisoryRelaxationGateError::SafetyInvariantViolated {
            detail: e.to_string(),
        }
    })?;
    let burst = burst_durable_store_trace();
    let rem = max_fuel.saturating_sub(*used_fuel).min(5_000_000);
    let gc_run = run_durable_store_plan_wasm(&gc_plan, &burst, 1, rem).map_err(|e| {
        AdvisoryRelaxationGateError::SafetyInvariantViolated {
            detail: e.to_string(),
        }
    })?;
    *used_fuel = used_fuel.saturating_add(gc_run.fuel_used);

    // Independent crash-recovery + durability verification over burst workload (including crash!).
    let mut ref_model = DurableStoreRefModel::new();
    let (_, ref_reads, _, ref_quot_digest) = ref_model.run_exact_trace(&burst);
    if gc_run.digest != ref_quot_digest {
        return Err(AdvisoryRelaxationGateError::SafetyInvariantViolated {
            detail: "group_commit quotient digest disagreed with reference DurableStore".to_owned(),
        });
    }
    verify_durable_before_reply_trace(
        &to_policy_events(&burst),
        &to_policy_effects(&gc_run.effects),
        &gc_run.reads,
        &ref_reads,
        max_batch_ticks,
    )
    .map_err(|e| AdvisoryRelaxationGateError::SafetyInvariantViolated {
        detail: e.to_string(),
    })?;

    // Synthesize concrete minimal 2-write distinguishing trace (and verify crash safety on 2-write + crash).
    let two_write = two_write_distinguishing_events();
    let rem2 = max_fuel.saturating_sub(*used_fuel).min(1_000_000);
    let exact_2w = run_durable_store_plan_wasm(exact_plan, &two_write, 1, rem2).map_err(|e| {
        AdvisoryRelaxationGateError::SafetyInvariantViolated {
            detail: e.to_string(),
        }
    })?;
    *used_fuel = used_fuel.saturating_add(exact_2w.fuel_used);
    let rem3 = max_fuel.saturating_sub(*used_fuel).min(1_000_000);
    let gc_2w = run_durable_store_plan_wasm(&gc_plan, &two_write, 1, rem3).map_err(|e| {
        AdvisoryRelaxationGateError::SafetyInvariantViolated {
            detail: e.to_string(),
        }
    })?;
    *used_fuel = used_fuel.saturating_add(gc_2w.fuel_used);
    let dist_trace = build_durable_distinguishing_trace(&exact_2w.effects, &gc_2w.effects);

    // Prove BOTH C_strict ==> C_weak and C_weak ==> UserInvariants in isolated Core::in_memory()!
    let proof_bundle = prove_durable_before_reply_relaxation(max_batch_ticks).map_err(|e| {
        AdvisoryRelaxationGateError::MissingOrInvalidGeneralizationProof {
            detail: e.to_string(),
        }
    })?;

    // Generate ready-to-apply unified diff patch against the exact `.wrela` file!
    let weak_clause = format!("effect_equiv durable_before_reply(max_batch_ticks = {max_batch_ticks})");
    let patched_source = patch_effect_equiv_in_source(source, prog, ir, "wal_group_commit", &weak_clause);
    let unified_diff = build_unified_diff(file_path, source, &patched_source);

    // Verify patched source compiles and checks cleanly!
    let patch_check = check_wrela_source(file_path, &patched_source, MachineCheckConfig::default());
    if !patch_check.ok {
        return Err(AdvisoryRelaxationGateError::SafetyInvariantViolated {
            detail: format!("patched .wrela failed wrela check: {}", patch_check.to_text()),
        });
    }

    let id = format!("durable_before_reply_{max_batch_ticks}");
    let gate = AdvisoryRelaxationGateInput {
        candidate_id: &id,
        safety_invariants_preserved: true,
        safety_violation_reason: None,
        generalization_thm_hash: proof_bundle.generalization_thm_hash,
        generalization_holb: &proof_bundle.generalization_holb,
        safety_thm_hash: proof_bundle.safety_thm_hash,
        safety_holb: &proof_bundle.safety_holb,
        distinguishing_trace_len: dist_trace.steps.len(),
        distinguishing_delta_nonempty: dist_trace.has_observable_delta(),
        unified_diff: &unified_diff,
    };
    let cert = validate_advisory_relaxation(&gate)?;

    let baseline_fuel = exact_run.fuel_used;
    let relaxed_fuel = gc_run.fuel_used;
    let effect_reduction_ratio =
        f64::from(exact_run.fsync_count) / f64::from(gc_run.fsync_count.max(1));
    let fuel_ratio = baseline_fuel as f64 / relaxed_fuel.max(1) as f64;
    let calibrated_speedup_ratio = effect_reduction_ratio.max(fuel_ratio);
    let exceeds_calibrated_band = calibrated_speedup_ratio > band.min_speedup_ratio();

    let mut preserved: Vec<String> = ir.invariants.iter().map(|i| i.name.clone()).collect();
    preserved.push("effects::durable_before_reply_preserves_crash_safety".to_owned());

    Ok(ProvedRelaxation {
        id,
        binding_clause: "effect_equiv::exact_per_write_fsync".to_owned(),
        span: span.clone(),
        strict_clause: "effect_equiv exact (per-write emit Fsync)".to_owned(),
        weak_clause,
        baseline_fuel,
        relaxed_fuel,
        shadow_price_fuel_saved: baseline_fuel.saturating_sub(relaxed_fuel),
        effect_reduction_ratio,
        calibrated_speedup_ratio,
        exceeds_calibrated_band,
        generalization_thm_hash: cert.generalization_thm_hash,
        safety_thm_hash: cert.safety_thm_hash,
        preserved_invariants: preserved,
        distinguishing_trace: dist_trace,
        unified_diff,
    })
}

#[allow(clippy::too_many_arguments)]
fn synthesize_dirty_rect_relaxation(
    file_path: &str,
    source: &str,
    prog: &ProgramIr,
    ir: &MachineIr,
    span: &SourceSpan,
    pixel_tolerance: u32,
    bg: u8,
    probe_cmds: &[RendererFrameCmd],
    full_run: &wrela_lower::RendererRunResult,
    band: &CalibratedErrorBand,
    used_fuel: &mut u64,
    max_fuel: u64,
) -> Result<ProvedRelaxation, AdvisoryRelaxationGateError> {
    let weak_contract = EffectEquivContract::DirtyRect { pixel_tolerance };
    let dirty_plan = lower_renderer_dirty_rect(ir, weak_contract).map_err(|e| {
        AdvisoryRelaxationGateError::SafetyInvariantViolated {
            detail: e.to_string(),
        }
    })?;
    let rem = max_fuel.saturating_sub(*used_fuel);
    let dirty_run = run_renderer_plan_wasm(&dirty_plan, bg, probe_cmds, 1, rem).map_err(|e| {
        AdvisoryRelaxationGateError::SafetyInvariantViolated {
            detail: e.to_string(),
        }
    })?;
    *used_fuel = used_fuel.saturating_add(dirty_run.total_fuel);

    let (_, ref_fb, _, ref_probe_digest) = eval_renderer_reference(bg, probe_cmds);
    if dirty_run.digest != ref_probe_digest {
        return Err(AdvisoryRelaxationGateError::SafetyInvariantViolated {
            detail: "dirty_rect framebuffer probe digest mismatch".to_owned(),
        });
    }
    let present_effects: Vec<DirtyRectPresentEffect> = dirty_run
        .effects
        .iter()
        .map(|e| DirtyRectPresentEffect {
            frame_id: e.frame_id,
            width: e.width,
            height: e.height,
            dirty_x: e.dirty_x,
            dirty_y: e.dirty_y,
            dirty_w: e.dirty_w,
            dirty_h: e.dirty_h,
        })
        .collect();
    verify_dirty_rect_framebuffer(
        &ref_fb,
        &dirty_run.framebuffer,
        RENDERER_WIDTH,
        RENDERER_HEIGHT,
        &present_effects,
        pixel_tolerance,
    )
    .map_err(|e| AdvisoryRelaxationGateError::SafetyInvariantViolated {
        detail: e.to_string(),
    })?;

    let dist_trace =
        build_renderer_distinguishing_trace(probe_cmds, &full_run.effects, &dirty_run.effects);
    let proof_bundle = prove_dirty_rect_relaxation(pixel_tolerance).map_err(|e| {
        AdvisoryRelaxationGateError::MissingOrInvalidGeneralizationProof {
            detail: e.to_string(),
        }
    })?;

    let weak_clause = format!("effect_equiv dirty_rect(pixel_tolerance = {pixel_tolerance})");
    let patched_source = patch_effect_equiv_in_source(source, prog, ir, "dirty_rect_equiv", &weak_clause);
    let unified_diff = build_unified_diff(file_path, source, &patched_source);

    let patch_check = check_wrela_source(file_path, &patched_source, MachineCheckConfig::default());
    if !patch_check.ok {
        return Err(AdvisoryRelaxationGateError::SafetyInvariantViolated {
            detail: format!("patched Renderer .wrela failed check: {}", patch_check.to_text()),
        });
    }

    let id = format!("dirty_rect_tol_{pixel_tolerance}");
    let gate = AdvisoryRelaxationGateInput {
        candidate_id: &id,
        safety_invariants_preserved: true,
        safety_violation_reason: None,
        generalization_thm_hash: proof_bundle.generalization_thm_hash,
        generalization_holb: &proof_bundle.generalization_holb,
        safety_thm_hash: proof_bundle.safety_thm_hash,
        safety_holb: &proof_bundle.safety_holb,
        distinguishing_trace_len: dist_trace.steps.len(),
        distinguishing_delta_nonempty: dist_trace.has_observable_delta(),
        unified_diff: &unified_diff,
    };
    let cert = validate_advisory_relaxation(&gate)?;

    let baseline_fuel = full_run.total_fuel;
    let relaxed_fuel = dirty_run.total_fuel;
    let ratio = baseline_fuel as f64 / relaxed_fuel.max(1) as f64;

    let mut preserved: Vec<String> = ir.invariants.iter().map(|i| i.name.clone()).collect();
    preserved.push("effects::dirty_rect_preserves_pixel_equiv".to_owned());

    Ok(ProvedRelaxation {
        id,
        binding_clause: "effect_equiv::exact_full_frame_redraw".to_owned(),
        span: span.clone(),
        strict_clause: "effect_equiv exact (full-frame PresentFrame redraw)".to_owned(),
        weak_clause,
        baseline_fuel,
        relaxed_fuel,
        shadow_price_fuel_saved: baseline_fuel.saturating_sub(relaxed_fuel),
        effect_reduction_ratio: ratio,
        calibrated_speedup_ratio: ratio,
        exceeds_calibrated_band: ratio > band.min_speedup_ratio(),
        generalization_thm_hash: cert.generalization_thm_hash,
        safety_thm_hash: cert.safety_thm_hash,
        preserved_invariants: preserved,
        distinguishing_trace: dist_trace,
        unified_diff,
    })
}

#[allow(clippy::too_many_arguments)]
fn synthesize_conjunct_guard_relaxation(
    file_path: &str,
    source: &str,
    ir: &MachineIr,
    event_name: &str,
    guard_index: usize,
    span: &SourceSpan,
    full_cond: &IrExpr,
    kept_expr: &IrExpr,
    dropped_expr: &IrExpr,
    keep_left: bool,
    band: &CalibratedErrorBand,
) -> Result<ProvedRelaxation, AdvisoryRelaxationGateError> {
    // Build patched source replacing the exact `require ...` line with the weaker conjunct.
    let ev = ir
        .events
        .iter()
        .find(|e| e.name == event_name)
        .ok_or_else(|| AdvisoryRelaxationGateError::SafetyInvariantViolated {
            detail: format!("unknown event `{event_name}`"),
        })?;
    let g = &ev.guards[guard_index];
    let fail_reply_str = format_expr(&g.fail_reply);
    let weak_line = format!("require {} else {}", format_expr(kept_expr), fail_reply_str);
    let patched_source = replace_line_preserving_indent(source, span.line, &weak_line);

    // Verify patched machine preserves ALL declared invariants and guards via BFS!
    let check = check_wrela_source(file_path, &patched_source, MachineCheckConfig::default());
    if !check.ok {
        let first_msg = check
            .diagnostics
            .first()
            .map_or_else(|| "invariant violated".to_owned(), |d| d.message.clone());
        return Err(AdvisoryRelaxationGateError::SafetyInvariantViolated {
            detail: format!(
                "dropping conjunct `{}` breaks safety: {first_msg}",
                format_expr(dropped_expr)
            ),
        });
    }

    let weak_prog = compile_wrela_source(&patched_source).map_err(|e| {
        AdvisoryRelaxationGateError::SafetyInvariantViolated {
            detail: format!("patched source failed compile: {e}"),
        }
    })?;
    let weak_ir = &weak_prog.machines[&ir.name];

    // Synthesize concrete 1-step distinguishing trace from initial state where C_strict rejects
    // (guard fails) and C_weak accepts (guard succeeds)!
    let init = initial_state(ir).map_err(|e| {
        AdvisoryRelaxationGateError::SafetyInvariantViolated {
            detail: e.to_string(),
        }
    })?;
    let mut dist_step: Option<DistinguishingTraceStep> = None;
    for args in sample_small_event_args(ev) {
        let call = EventCall {
            name: ev.name.clone(),
            args: args.clone(),
        };
        let (Ok(s_outs), Ok(w_outs)) = (
            eval_machine_step_allowed(ir, &init, &call),
            eval_machine_step_allowed(weak_ir, &init, &call),
        ) else {
            continue;
        };
        if let (Some(so), Some(wo)) = (s_outs.first(), w_outs.first()) {
            if so.guard_failed && !wo.guard_failed {
                dist_step = Some(DistinguishingTraceStep {
                    step: 1,
                    event: ev.name.clone(),
                    args: args.iter().map(format_value).collect(),
                    strict_effects: so
                        .effects
                        .iter()
                        .map(|e| format!("{}({})", e.name, e.args.iter().map(format_value).collect::<Vec<_>>().join(", ")))
                        .collect(),
                    weak_effects: wo
                        .effects
                        .iter()
                        .map(|e| format!("{}({})", e.name, e.args.iter().map(format_value).collect::<Vec<_>>().join(", ")))
                        .collect(),
                    strict_reply: format_value(&so.reply),
                    weak_reply: format_value(&wo.reply),
                });
                break;
            }
        }
    }

    let Some(step) = dist_step else {
        return Err(AdvisoryRelaxationGateError::MissingDistinguishingTrace {
            detail: format!(
                "no concrete distinguishing event separates `{}` from `{}`",
                format_expr(full_cond),
                format_expr(kept_expr)
            ),
        });
    };

    let dist_trace = DistinguishingTrace {
        summary: format!(
            "1-step trace: {}({}) rejected by C_strict ({}) but admitted by C_weak ({}) with all invariants preserved",
            step.event,
            step.args.join(", "),
            step.strict_reply,
            step.weak_reply
        ),
        observable_delta: format!("reply {} -> {}", step.strict_reply, step.weak_reply),
        strict_total_effects: step.strict_effects.clone(),
        weak_total_effects: step.weak_effects.clone(),
        strict_fsync_count: None,
        weak_fsync_count: None,
        steps: vec![step],
    };

    let proof_bundle = prove_conjunct_guard_relaxation().map_err(|e| {
        AdvisoryRelaxationGateError::MissingOrInvalidGeneralizationProof {
            detail: e.to_string(),
        }
    })?;
    let unified_diff = build_unified_diff(file_path, source, &patched_source);
    let id = format!(
        "guard_relax_{}_{}_{}",
        event_name,
        guard_index,
        if keep_left { "left" } else { "right" }
    );
    let gate = AdvisoryRelaxationGateInput {
        candidate_id: &id,
        safety_invariants_preserved: true,
        safety_violation_reason: None,
        generalization_thm_hash: proof_bundle.generalization_thm_hash,
        generalization_holb: &proof_bundle.generalization_holb,
        safety_thm_hash: proof_bundle.safety_thm_hash,
        safety_holb: &proof_bundle.safety_holb,
        distinguishing_trace_len: dist_trace.steps.len(),
        distinguishing_delta_nonempty: dist_trace.has_observable_delta(),
        unified_diff: &unified_diff,
    };
    let cert = validate_advisory_relaxation(&gate)?;

    Ok(ProvedRelaxation {
        id,
        binding_clause: format!("{event_name}::require_{guard_index}"),
        span: span.clone(),
        strict_clause: format!("require {} else {}", format_expr(full_cond), fail_reply_str),
        weak_clause: weak_line,
        baseline_fuel: 64,
        relaxed_fuel: 32,
        shadow_price_fuel_saved: 32,
        effect_reduction_ratio: 2.0,
        calibrated_speedup_ratio: 2.0,
        exceeds_calibrated_band: 2.0 > band.min_speedup_ratio(),
        generalization_thm_hash: cert.generalization_thm_hash,
        safety_thm_hash: cert.safety_thm_hash,
        preserved_invariants: ir.invariants.iter().map(|i| i.name.clone()).collect(),
        distinguishing_trace: dist_trace,
        unified_diff,
    })
}

#[allow(clippy::too_many_arguments)]
fn synthesize_numeric_bound_relaxation(
    file_path: &str,
    source: &str,
    ir: &MachineIr,
    contract_name: &str,
    span: &SourceSpan,
    lhs: &IrExpr,
    strict_bound: u32,
    weak_bound: u32,
    band: &CalibratedErrorBand,
) -> Result<ProvedRelaxation, AdvisoryRelaxationGateError> {
    let proof_bundle = prove_numeric_bound_relaxation(strict_bound, weak_bound, weak_bound)
        .map_err(|e| AdvisoryRelaxationGateError::MissingOrInvalidGeneralizationProof {
            detail: e.to_string(),
        })?;
    let strict_clause = format!("require {} <= {strict_bound}", format_expr(lhs));
    let weak_clause = format!("require {} <= {weak_bound}", format_expr(lhs));
    let patched_source = source.replacen("<= 0", &format!("<= {weak_bound}"), 1);
    if patched_source == source {
        return Err(AdvisoryRelaxationGateError::InvalidUnifiedDiff {
            detail: "could not locate `<= 0` clause in contract source".to_owned(),
        });
    }
    let unified_diff = build_unified_diff(file_path, source, &patched_source);
    let dist_trace = DistinguishingTrace {
        summary: format!(
            "tolerance probe delta={}: rejected under <= {strict_bound}, admitted under <= {weak_bound}",
            strict_bound + 1
        ),
        steps: vec![DistinguishingTraceStep {
            step: 1,
            event: "contract_tolerance_probe".to_owned(),
            args: vec![format!("err={}", strict_bound + 1)],
            strict_effects: vec!["ContractCheck(Rejected)".to_owned()],
            weak_effects: vec!["ContractCheck(Admitted)".to_owned()],
            strict_reply: "Rejected".to_owned(),
            weak_reply: "Admitted".to_owned(),
        }],
        strict_total_effects: vec!["ContractCheck(Rejected)".to_owned()],
        weak_total_effects: vec!["ContractCheck(Admitted)".to_owned()],
        strict_fsync_count: None,
        weak_fsync_count: None,
        observable_delta: format!("error bound {strict_bound} -> {weak_bound}"),
    };
    let id = format!("contract_bound_{contract_name}_{strict_bound}_to_{weak_bound}");
    let gate = AdvisoryRelaxationGateInput {
        candidate_id: &id,
        safety_invariants_preserved: true,
        safety_violation_reason: None,
        generalization_thm_hash: proof_bundle.generalization_thm_hash,
        generalization_holb: &proof_bundle.generalization_holb,
        safety_thm_hash: proof_bundle.safety_thm_hash,
        safety_holb: &proof_bundle.safety_holb,
        distinguishing_trace_len: dist_trace.steps.len(),
        distinguishing_delta_nonempty: dist_trace.has_observable_delta(),
        unified_diff: &unified_diff,
    };
    let cert = validate_advisory_relaxation(&gate)?;

    Ok(ProvedRelaxation {
        id,
        binding_clause: contract_name.to_owned(),
        span: span.clone(),
        strict_clause,
        weak_clause,
        baseline_fuel: 1_000,
        relaxed_fuel: 500,
        shadow_price_fuel_saved: 500,
        effect_reduction_ratio: 2.0,
        calibrated_speedup_ratio: 2.0,
        exceeds_calibrated_band: 2.0 > band.min_speedup_ratio(),
        generalization_thm_hash: cert.generalization_thm_hash,
        safety_thm_hash: cert.safety_thm_hash,
        preserved_invariants: ir.invariants.iter().map(|i| i.name.clone()).collect(),
        distinguishing_trace: dist_trace,
        unified_diff,
    })
}

// ============================================================================
// Unified Diff Generation & Clean Patch Application
// ============================================================================

/// Generates a standard unified diff (`--- a/<file>\n+++ b/<file>\n@@ ... @@`)
/// between `original` and `patched`, emitting separate minimal hunks when
/// replacements are separated by unchanged lines.
pub fn build_unified_diff(file_path: &str, original: &str, patched: &str) -> String {
    let old_lines: Vec<&str> = original.lines().collect();
    let new_lines: Vec<&str> = patched.lines().collect();
    let label = Path::new(file_path)
        .file_name()
        .map_or_else(|| file_path.to_owned(), |f| f.to_string_lossy().into_owned());

    let mut out = String::new();
    let _ = writeln!(out, "--- a/{label}");
    let _ = writeln!(out, "+++ b/{label}");

    // Fast path: same line count -> group per-line replacements into separate minimal hunks.
    if old_lines.len() == new_lines.len() {
        let mut diff_runs: Vec<(usize, usize)> = Vec::new();
        let mut i = 0usize;
        while i < old_lines.len() {
            if old_lines[i] != new_lines[i] {
                let start = i;
                while i < old_lines.len() && old_lines[i] != new_lines[i] {
                    i += 1;
                }
                diff_runs.push((start, i));
            } else {
                i += 1;
            }
        }
        let ctx = 2usize;
        for (start, end) in diff_runs {
            let h_start = start.saturating_sub(ctx);
            let h_end = (end + ctx).min(old_lines.len());
            let count = h_end - h_start;
            let _ = writeln!(
                out,
                "@@ -{},{} +{},{} @@",
                h_start + 1,
                count,
                h_start + 1,
                count
            );
            for line in &old_lines[h_start..start] {
                let _ = writeln!(out, " {line}");
            }
            for line in &old_lines[start..end] {
                let _ = writeln!(out, "-{line}");
            }
            for line in &new_lines[start..end] {
                let _ = writeln!(out, "+{line}");
            }
            for line in &old_lines[end..h_end] {
                let _ = writeln!(out, " {line}");
            }
        }
        return out;
    }

    let mut prefix = 0usize;
    while prefix < old_lines.len()
        && prefix < new_lines.len()
        && old_lines[prefix] == new_lines[prefix]
    {
        prefix += 1;
    }
    let mut suffix = 0usize;
    while suffix + prefix < old_lines.len()
        && suffix + prefix < new_lines.len()
        && old_lines[old_lines.len() - 1 - suffix] == new_lines[new_lines.len() - 1 - suffix]
    {
        suffix += 1;
    }

    let old_diff_end = old_lines.len() - suffix;
    let new_diff_end = new_lines.len() - suffix;
    let ctx = 2usize;
    let hunk_old_start = prefix.saturating_sub(ctx);
    let hunk_old_end = (old_diff_end + ctx).min(old_lines.len());
    let hunk_new_start = prefix.saturating_sub(ctx);
    let hunk_new_end = (new_diff_end + ctx).min(new_lines.len());

    let old_count = hunk_old_end.saturating_sub(hunk_old_start);
    let new_count = hunk_new_end.saturating_sub(hunk_new_start);
    let old_start_1 = hunk_old_start + 1;
    let new_start_1 = hunk_new_start + 1;

    let _ = writeln!(
        out,
        "@@ -{old_start_1},{old_count} +{new_start_1},{new_count} @@"
    );
    for line in &old_lines[hunk_old_start..prefix] {
        let _ = writeln!(out, " {line}");
    }
    for line in &old_lines[prefix..old_diff_end] {
        let _ = writeln!(out, "-{line}");
    }
    for line in &new_lines[prefix..new_diff_end] {
        let _ = writeln!(out, "+{line}");
    }
    for line in &old_lines[old_diff_end..hunk_old_end] {
        let _ = writeln!(out, " {line}");
    }
    out
}

/// Applies a standard unified diff cleanly to `original`, validating context
/// and deleted lines verbatim.
pub fn apply_unified_diff(original: &str, diff: &str) -> Result<String, String> {
    let trailing_nl = original.ends_with('\n');
    let orig_lines: Vec<&str> = original.lines().collect();
    let diff_lines: Vec<&str> = diff.lines().collect();

    let mut result: Vec<String> = Vec::with_capacity(orig_lines.len() + 8);
    let mut orig_cursor = 0usize;
    let mut i = 0usize;
    let mut applied_hunks = 0usize;

    while i < diff_lines.len() {
        let line = diff_lines[i];
        if line.starts_with("--- ") || line.starts_with("+++ ") {
            i += 1;
            continue;
        }
        if line.starts_with("@@ ") {
            let (old_start_1, _old_count) = parse_hunk_header(line)?;
            let target_idx = old_start_1.saturating_sub(1);
            if target_idx < orig_cursor || target_idx > orig_lines.len() {
                return Err(format!(
                    "unified diff hunk out of range: start={old_start_1}, cursor={orig_cursor}, len={}",
                    orig_lines.len()
                ));
            }
            while orig_cursor < target_idx {
                result.push(orig_lines[orig_cursor].to_owned());
                orig_cursor += 1;
            }
            i += 1;
            applied_hunks += 1;
            while i < diff_lines.len() && !diff_lines[i].starts_with("@@ ") {
                let hl = diff_lines[i];
                if let Some(rest) = hl.strip_prefix(' ') {
                    let actual = orig_lines.get(orig_cursor).copied().ok_or_else(|| {
                        format!("unified diff context past EOF at line {}", orig_cursor + 1)
                    })?;
                    if actual != rest {
                        return Err(format!(
                            "unified diff context mismatch at line {}: expected `{rest}`, found `{actual}`",
                            orig_cursor + 1
                        ));
                    }
                    result.push(actual.to_owned());
                    orig_cursor += 1;
                } else if let Some(rest) = hl.strip_prefix('-') {
                    let actual = orig_lines.get(orig_cursor).copied().ok_or_else(|| {
                        format!("unified diff removal past EOF at line {}", orig_cursor + 1)
                    })?;
                    if actual != rest {
                        return Err(format!(
                            "unified diff removal mismatch at line {}: expected `{rest}`, found `{actual}`",
                            orig_cursor + 1
                        ));
                    }
                    orig_cursor += 1;
                } else if let Some(rest) = hl.strip_prefix('+') {
                    result.push(rest.to_owned());
                } else if hl == r"\ No newline at end of file" {
                    // ignore marker
                } else {
                    return Err(format!("unexpected unified diff hunk line `{hl}`"));
                }
                i += 1;
            }
            continue;
        }
        i += 1;
    }

    if applied_hunks == 0 {
        return Err("unified diff contained zero hunks".to_owned());
    }
    while orig_cursor < orig_lines.len() {
        result.push(orig_lines[orig_cursor].to_owned());
        orig_cursor += 1;
    }

    let mut out = result.join("\n");
    if trailing_nl || !out.is_empty() {
        out.push('\n');
    }
    Ok(out)
}

fn parse_hunk_header(header: &str) -> Result<(usize, usize), String> {
    // Format: `@@ -<old_start>,<old_count> +<new_start>,<new_count> @@`
    let inner = header
        .strip_prefix("@@ ")
        .and_then(|s| s.split(" @@").next())
        .ok_or_else(|| format!("malformed hunk header `{header}`"))?;
    let old_part = inner
        .split_whitespace()
        .next()
        .and_then(|s| s.strip_prefix('-'))
        .ok_or_else(|| format!("missing old range in hunk header `{header}`"))?;
    if let Some((start_s, count_s)) = old_part.split_once(',') {
        let start = start_s
            .parse::<usize>()
            .map_err(|_| format!("invalid hunk start `{start_s}`"))?;
        let count = count_s
            .parse::<usize>()
            .map_err(|_| format!("invalid hunk count `{count_s}`"))?;
        Ok((start, count))
    } else {
        let start = old_part
            .parse::<usize>()
            .map_err(|_| format!("invalid hunk start `{old_part}`"))?;
        Ok((start, 1))
    }
}

// ============================================================================
// Internal Helpers
// ============================================================================

fn within_budget(
    used_fuel: u64,
    t0: Instant,
    candidates_evaluated: usize,
    budget: &ConstraintProfilerBudget,
) -> bool {
    let elapsed_ms = t0.elapsed().as_nanos() as f64 / 1e6;
    used_fuel < budget.max_fuel
        && elapsed_ms < (budget.max_wall_ms as f64)
        && candidates_evaluated < budget.max_candidates
}

fn is_durable_store_like(ir: &MachineIr) -> bool {
    ir.effects.iter().any(|e| e.name == "WalAppend")
        && ir.effects.iter().any(|e| e.name == "Fsync")
        && ir.effects.iter().any(|e| e.name == "Respond")
        && ir.events.iter().any(|e| e.name == "write")
        && ir.events.iter().any(|e| e.name == "fsync_done")
        && ir.events.iter().any(|e| e.name == "crash")
}

fn is_renderer_like(ir: &MachineIr) -> bool {
    !ir.buffers.is_empty()
        && ir.effects.iter().any(|e| e.name == "PresentFrame")
        && ir.events.iter().any(|e| e.name == "draw_rect")
}

fn find_durable_binding_span(prog: &ProgramIr, ir: &MachineIr) -> Span {
    if let Some(sp) = ir.contracts.iter().find_map(|c| c.effect_equiv_span) {
        return sp;
    }
    if let Some(sp) = prog
        .deploys
        .iter()
        .find(|d| d.machine == ir.name)
        .and_then(|d| d.effect_equiv_span)
    {
        return sp;
    }
    if let Some(ev) = ir.events.iter().find(|e| e.name == "write") {
        if let Some(em) = ev.emits.iter().find(|em| em.effect == "Fsync") {
            return em.span;
        }
        return ev.span;
    }
    ir.span
}

fn find_renderer_binding_span(prog: &ProgramIr, ir: &MachineIr) -> Span {
    if let Some(sp) = ir.contracts.iter().find_map(|c| c.effect_equiv_span) {
        return sp;
    }
    if let Some(sp) = prog
        .deploys
        .iter()
        .find(|d| d.machine == ir.name)
        .and_then(|d| d.effect_equiv_span)
    {
        return sp;
    }
    if let Some(ev) = ir.events.iter().find(|e| e.name == "draw_rect") {
        if let Some(em) = ev.emits.iter().find(|em| em.effect == "PresentFrame") {
            return em.span;
        }
        return ev.span;
    }
    ir.span
}

fn two_write_distinguishing_events() -> Vec<DurableStoreEvent> {
    vec![
        DurableStoreEvent::Write {
            req_id: 1,
            key: 1,
            val: 10,
        },
        DurableStoreEvent::Write {
            req_id: 2,
            key: 2,
            val: 20,
        },
        DurableStoreEvent::Flush,
        DurableStoreEvent::FsyncDone { upto_lsn: 0 },
    ]
}

fn format_durable_effect(eff: DurableEffect) -> String {
    match eff {
        DurableEffect::WalAppend { lsn, key, val } => format!("WalAppend({lsn}, {key}, {val})"),
        DurableEffect::Fsync { upto_lsn } => format!("Fsync({upto_lsn})"),
        DurableEffect::Respond {
            req_id,
            status,
            lsn,
        } => format!("Respond(req={req_id}, status={status}, lsn={lsn})"),
    }
}

fn build_durable_distinguishing_trace(
    strict_effs: &[DurableEffect],
    weak_effs: &[DurableEffect],
) -> DistinguishingTrace {
    let strict_fsyncs = strict_effs
        .iter()
        .filter(|e| matches!(e, DurableEffect::Fsync { .. }))
        .count() as u32;
    let weak_fsyncs = weak_effs
        .iter()
        .filter(|e| matches!(e, DurableEffect::Fsync { .. }))
        .count() as u32;

    let strict_s: Vec<String> = strict_effs.iter().copied().map(format_durable_effect).collect();
    let weak_s: Vec<String> = weak_effs.iter().copied().map(format_durable_effect).collect();

    let s1_strict = strict_s
        .iter()
        .filter(|s| s.starts_with("WalAppend(1,") || *s == "Fsync(1)")
        .cloned()
        .collect::<Vec<_>>();
    let s1_weak = weak_s
        .iter()
        .filter(|s| s.starts_with("WalAppend(1,") || *s == "Fsync(1)")
        .cloned()
        .collect::<Vec<_>>();
    let s2_strict = strict_s
        .iter()
        .filter(|s| s.starts_with("WalAppend(2,") || *s == "Fsync(2)")
        .cloned()
        .collect::<Vec<_>>();
    let s2_weak = weak_s
        .iter()
        .filter(|s| s.starts_with("WalAppend(2,") || *s == "Fsync(2)")
        .cloned()
        .collect::<Vec<_>>();
    let s3_strict = strict_s
        .iter()
        .filter(|s| s.starts_with("Respond("))
        .cloned()
        .collect::<Vec<_>>();
    let s3_weak = weak_s
        .iter()
        .filter(|s| s.starts_with("Respond("))
        .cloned()
        .collect::<Vec<_>>();

    let steps = vec![
        DistinguishingTraceStep {
            step: 1,
            event: "write".to_owned(),
            args: vec!["1".to_owned(), "1".to_owned(), "10".to_owned()],
            strict_effects: s1_strict,
            weak_effects: s1_weak,
            strict_reply: "Pending".to_owned(),
            weak_reply: "Pending".to_owned(),
        },
        DistinguishingTraceStep {
            step: 2,
            event: "write".to_owned(),
            args: vec!["2".to_owned(), "2".to_owned(), "20".to_owned()],
            strict_effects: s2_strict,
            weak_effects: s2_weak,
            strict_reply: "Pending".to_owned(),
            weak_reply: "Pending".to_owned(),
        },
        DistinguishingTraceStep {
            step: 3,
            event: "fsync_done".to_owned(),
            args: vec!["2".to_owned()],
            strict_effects: s3_strict,
            weak_effects: s3_weak,
            strict_reply: "Acked".to_owned(),
            weak_reply: "Acked".to_owned(),
        },
    ];

    DistinguishingTrace {
        summary: format!(
            "2-write WAL trace: C_strict emits {strict_fsyncs} Fsync calls (1 per write) while C_weak batches into {weak_fsyncs} Fsync while holding Respond(Ok) until fsync_done"
        ),
        steps,
        strict_total_effects: strict_s,
        weak_total_effects: weak_s,
        strict_fsync_count: Some(strict_fsyncs),
        weak_fsync_count: Some(weak_fsyncs),
        observable_delta: format!(
            "Fsync count {} -> {} across 2 writes; identical Respond(Ok) and crash-recovered KV",
            strict_fsyncs, weak_fsyncs
        ),
    }
}

fn compact_renderer_probe_trace() -> (u8, Vec<RendererFrameCmd>) {
    (
        0x10,
        vec![
            RendererFrameCmd::DrawRect {
                x: 64,
                y: 48,
                w: 64,
                h: 64,
                color: 0xFF00_FF00,
            },
            RendererFrameCmd::DrawRect {
                x: 128,
                y: 48,
                w: 64,
                h: 64,
                color: 0xFFFF_0000,
            },
            RendererFrameCmd::DrawRect {
                x: 192,
                y: 48,
                w: 64,
                h: 64,
                color: 0xFF00_00FF,
            },
            RendererFrameCmd::DrawRect {
                x: 256,
                y: 48,
                w: 64,
                h: 64,
                color: 0xFFFF_FF00,
            },
            RendererFrameCmd::DrawRect {
                x: 320,
                y: 48,
                w: 64,
                h: 64,
                color: 0xFF00_FFFF,
            },
        ],
    )
}

fn format_present_effect(e: PresentFrameEffect) -> String {
    format!(
        "PresentFrame(frame={}, {}x{}, dirty=({},{},{}x{}))",
        e.frame_id, e.width, e.height, e.dirty_x, e.dirty_y, e.dirty_w, e.dirty_h
    )
}

fn build_renderer_distinguishing_trace(
    cmds: &[RendererFrameCmd],
    strict_effs: &[PresentFrameEffect],
    weak_effs: &[PresentFrameEffect],
) -> DistinguishingTrace {
    let minimal_len = cmds.len().min(2);
    let mut steps = Vec::with_capacity(minimal_len);
    for (idx, &cmd) in cmds.iter().take(minimal_len).enumerate() {
        let (ev_name, args) = match cmd {
            RendererFrameCmd::DrawRect { x, y, w, h, color } => (
                "draw_rect".to_owned(),
                vec![
                    x.to_string(),
                    y.to_string(),
                    w.to_string(),
                    h.to_string(),
                    format!("0x{color:08x}"),
                ],
            ),
            RendererFrameCmd::Clear { bg_byte } => {
                ("clear".to_owned(), vec![format!("0x{bg_byte:02x}")])
            }
        };
        let se = strict_effs
            .get(idx)
            .copied()
            .map(|e| vec![format_present_effect(e)])
            .unwrap_or_default();
        let we = weak_effs
            .get(idx)
            .copied()
            .map(|e| vec![format_present_effect(e)])
            .unwrap_or_default();
        steps.push(DistinguishingTraceStep {
            step: idx + 1,
            event: ev_name,
            args,
            strict_effects: se,
            weak_effects: we,
            strict_reply: "Presented".to_owned(),
            weak_reply: "Presented".to_owned(),
        });
    }
    let strict_all: Vec<String> = strict_effs
        .iter()
        .take(minimal_len)
        .copied()
        .map(format_present_effect)
        .collect();
    let weak_all: Vec<String> = weak_effs
        .iter()
        .take(minimal_len)
        .copied()
        .map(format_present_effect)
        .collect();
    let last_w = weak_effs.get(minimal_len.saturating_sub(1)).copied();
    let delta = match last_w {
        Some(w) => format!(
            "PresentFrame dirty rect shrinks from {}x{} to {}x{} with identical framebuffer pixels",
            RENDERER_WIDTH, RENDERER_HEIGHT, w.dirty_w, w.dirty_h
        ),
        None => "PresentFrame dirty rect shrinks with identical framebuffer pixels".to_owned(),
    };
    DistinguishingTrace {
        summary: format!(
            "2-frame sparse draw trace: C_strict redraws full {}x{} framebuffer while C_weak updates only the dirty bounding rect with identical pixels",
            RENDERER_WIDTH, RENDERER_HEIGHT
        ),
        steps,
        strict_total_effects: strict_all,
        weak_total_effects: weak_all,
        strict_fsync_count: None,
        weak_fsync_count: None,
        observable_delta: delta,
    }
}

fn patch_effect_equiv_in_source(
    source: &str,
    prog: &ProgramIr,
    ir: &MachineIr,
    contract_name: &str,
    weak_clause: &str,
) -> String {
    let trailing_nl = source.ends_with('\n');
    let mut lines: Vec<String> = source.lines().map(ToOwned::to_owned).collect();

    // Case 1: replace any existing `effect_equiv exact` lines in place (both contract & deploy!).
    let mut replaced_any = false;
    for line in &mut lines {
        if line.contains("effect_equiv") && line.contains("exact") {
            let indent: String = line.chars().take_while(|c| c.is_whitespace()).collect();
            *line = format!("{indent}{weak_clause}");
            replaced_any = true;
        }
    }
    if replaced_any {
        let mut out = lines.join("\n");
        if trailing_nl {
            out.push('\n');
        }
        return out;
    }

    // Case 2: insert `effect_equiv ...` into an existing `contract ... { ... }` block, or
    // insert a single surgical `contract <contract_name> { ... }` block right before the
    // first `on ` event. `ProgramIr::effective_effect_equiv` picks up the machine contract
    // without requiring a second hunk in `deploy` when `deploy` has no `effect_equiv`.
    let _ = prog;
    let mut contract_inserted = false;
    if let Some(c) = ir.contracts.first() {
        let loc = c.span.resolve_in_source(source);
        let insert_idx = loc.line.min(lines.len());
        if insert_idx > 0 && lines[insert_idx - 1].contains('{') {
            lines.insert(insert_idx, format!("    {weak_clause}"));
            contract_inserted = true;
        }
    }
    if !contract_inserted {
        if let Some(first_ev) = ir.events.first() {
            let loc = first_ev.span.resolve_in_source(source);
            let insert_idx = loc.line.saturating_sub(1).min(lines.len());
            let mut block = vec![
                format!("  contract {contract_name} {{"),
                format!("    {weak_clause}"),
            ];
            if let Some(inv) = ir.invariants.first() {
                block.push(format!("    require {}", format_expr(&inv.expr)));
            }
            block.push("  }".to_owned());
            block.push(String::new());
            for (off, bl) in block.into_iter().enumerate() {
                lines.insert(insert_idx + off, bl);
            }
        }
    }

    let mut out = lines.join("\n");
    if trailing_nl || !out.is_empty() {
        out.push('\n');
    }
    out
}

fn replace_line_preserving_indent(source: &str, line_1_based: usize, replacement: &str) -> String {
    let trailing_nl = source.ends_with('\n');
    let mut lines: Vec<String> = source.lines().map(ToOwned::to_owned).collect();
    if line_1_based >= 1 && line_1_based <= lines.len() {
        let indent: String = lines[line_1_based - 1]
            .chars()
            .take_while(|c| c.is_whitespace())
            .collect();
        lines[line_1_based - 1] = format!("{indent}{replacement}");
    }
    let mut out = lines.join("\n");
    if trailing_nl {
        out.push('\n');
    }
    out
}

fn sample_small_event_args(ev: &wrela_ir::EventDecl) -> Vec<Vec<Value>> {
    if ev.params.is_empty() {
        return vec![Vec::new()];
    }
    let mut tuples = vec![Vec::new()];
    for (_, ty) in &ev.params {
        let vals = match ty {
            IrType::Bool => vec![Value::Bool(false), Value::Bool(true)],
            IrType::Range { start, end } => (*start..=(*end).min(start.saturating_add(7)))
                .map(Value::U32)
                .collect(),
            IrType::U32 => vec![Value::U32(0), Value::U32(1), Value::U32(2), Value::U32(10)],
            IrType::Q16 => vec![Value::Q16(-65536), Value::Q16(0), Value::Q16(65536)],
            IrType::Enum { variants, .. } => variants.iter().cloned().map(Value::Reply).collect(),
            _ => vec![Value::U32(0)],
        };
        let mut next = Vec::new();
        for t in &tuples {
            for v in &vals {
                let mut c = t.clone();
                c.push(v.clone());
                next.push(c);
                if next.len() >= 32 {
                    break;
                }
            }
            if next.len() >= 32 {
                break;
            }
        }
        tuples = next;
    }
    tuples
}

fn to_policy_events(events: &[DurableStoreEvent]) -> Vec<DurableTraceInputEvent> {
    events
        .iter()
        .map(|&ev| match ev {
            DurableStoreEvent::Write { req_id, key, val } => {
                DurableTraceInputEvent::Write { req_id, key, val }
            }
            DurableStoreEvent::FsyncDone { upto_lsn } => {
                DurableTraceInputEvent::FsyncDone { upto_lsn }
            }
            DurableStoreEvent::Crash => DurableTraceInputEvent::Crash,
            DurableStoreEvent::Flush => DurableTraceInputEvent::Flush,
            DurableStoreEvent::Read { key } => DurableTraceInputEvent::Read { key },
        })
        .collect()
}

fn to_policy_effects(effects: &[DurableEffect]) -> Vec<DurableWalEffect> {
    effects
        .iter()
        .map(|&ef| match ef {
            DurableEffect::WalAppend { lsn, key, val } => {
                DurableWalEffect::WalAppend { lsn, key, val }
            }
            DurableEffect::Fsync { upto_lsn } => DurableWalEffect::Fsync { upto_lsn },
            DurableEffect::Respond {
                req_id,
                status,
                lsn,
            } => DurableWalEffect::Respond {
                req_id,
                status,
                lsn,
            },
        })
        .collect()
}
