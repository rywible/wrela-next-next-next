//! Typed `FailureKind` Compact Dossiers (`<= 50` formatted lines, Lock 2 §5.4 & §6.5)
//! with deterministic `--json` and plain-English `--prose` renderers.

use crate::wire::{
    digest_alg_json_field, json_escape, json_u64_hex, json_u64_safe, truncate_with_ellipsis,
};

pub const MAX_DOSSIER_LINES: usize = 50;

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct DossierLocation {
    pub file: String,
    pub line: u32,
    pub col: u32,
    pub op_or_pc: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TraceStepSummary {
    pub step: u32,
    pub event: String,
    pub args: Vec<String>,
    pub reply: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct MinimalCounterexample {
    pub bindings: Vec<(String, String)>,
    pub trace: Vec<TraceStepSummary>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CatalogMatchBrief {
    pub thm_hash_16: String,
    pub name: String,
    pub kind: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VmFailureInfo {
    pub status: u32,
    pub trap: u32,
    pub pc: u32,
    pub fuel_used: u64,
}

/// Lock 2 §6.5: All 4 typed `FailureKind` variants.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FailureKind {
    UnsatisfiableSpec {
        /// Minimal conflicting clause subset (`<= 6`).
        conflicting_clauses: Vec<String>,
    },
    BudgetMissedWithVerifiedFallback {
        /// Admitted slower verified binary's 256-hex `v2:sha512+sha3_512` CAS hash
        /// usable directly via `wrela compile --accept-verified-fallback`.
        verified_fallback_hash: String,
        fallback_cost_fuel: u64,
        budget_fuel: u64,
        bottleneck_clause: String,
    },
    SearchBudgetExhausted {
        /// Ready-to-run `ProofSketch` / `HLD2` hole skeleton.
        proof_sketch_skeleton: String,
        /// Exact `wrela goals --json ...` invocation.
        goals_cmd: String,
    },
    DegenerateSpecWarning {
        /// Trivially vacuous or always-rejecting event branches (`<= 6`).
        degenerate_events: Vec<String>,
        reason: String,
    },
}

impl FailureKind {
    pub fn variant_name(&self) -> &'static str {
        match self {
            Self::UnsatisfiableSpec { .. } => "UnsatisfiableSpec",
            Self::BudgetMissedWithVerifiedFallback { .. } => "BudgetMissedWithVerifiedFallback",
            Self::SearchBudgetExhausted { .. } => "SearchBudgetExhausted",
            Self::DegenerateSpecWarning { .. } => "DegenerateSpecWarning",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FailureDossier {
    pub source: String,
    pub error_code: String,
    pub failure_kind: FailureKind,
    pub failing_goal: String,
    pub expected: String,
    pub actual: String,
    pub location: DossierLocation,
    pub minimal_counterexample: MinimalCounterexample,
    pub top_catalog_matches: Vec<CatalogMatchBrief>,
    pub cost_delta_by_family: Vec<(String, i64)>,
    pub vm: Option<VmFailureInfo>,
    pub repro_cmd: String,
}

impl FailureDossier {
    pub fn new(
        source: impl Into<String>,
        error_code: impl Into<String>,
        failure_kind: FailureKind,
        failing_goal: impl Into<String>,
    ) -> Self {
        Self {
            source: source.into(),
            error_code: error_code.into(),
            failure_kind,
            failing_goal: failing_goal.into(),
            expected: String::new(),
            actual: String::new(),
            location: DossierLocation::default(),
            minimal_counterexample: MinimalCounterexample::default(),
            top_catalog_matches: Vec::new(),
            cost_delta_by_family: Vec::new(),
            vm: None,
            repro_cmd: "wrela check --json".to_string(),
        }
    }

    /// Deterministic Lock 2 §5.4 + §6.5 `--json` renderer:
    /// Exact schema key order, one key per line, compact single-line values,
    /// structurally guaranteed `<= 50` formatted lines (16 lines exact + trailing LF).
    pub fn render_json(&self) -> String {
        let mut lines = Vec::with_capacity(18);
        lines.push("{".to_string());
        lines.push("\"schema_version\":1,".to_string());
        lines.push(format!(
            "\"digest_alg\":{},",
            json_escape(digest_alg_json_field())
        ));
        lines.push(format!("\"source\":{},", json_escape(&self.source)));
        lines.push(format!("\"error_code\":{},", json_escape(&self.error_code)));
        lines.push(format!(
            "\"failure_kind\":{},",
            json_escape(self.failure_kind.variant_name())
        ));
        lines.push(format!(
            "\"failure_detail\":{},",
            render_failure_detail_json(&self.failure_kind)
        ));
        lines.push(format!(
            "\"failing_goal\":{},",
            json_escape(&truncate_with_ellipsis(&self.failing_goal, 240))
        ));
        lines.push(format!(
            "\"expected_vs_actual\":{{\"expected\":{},\"actual\":{}}},",
            json_escape(&truncate_with_ellipsis(&self.expected, 160)),
            json_escape(&truncate_with_ellipsis(&self.actual, 160)),
        ));
        lines.push(format!(
            "\"location\":{{\"file\":{},\"line\":{},\"col\":{},\"op_or_pc\":{}}},",
            json_escape(&self.location.file),
            self.location.line,
            self.location.col,
            self.location.op_or_pc,
        ));
        lines.push(format!(
            "\"minimal_counterexample\":{},",
            render_counterexample_json(&self.minimal_counterexample)
        ));
        lines.push(format!(
            "\"top_catalog_matches\":{},",
            render_catalog_matches_json(&self.top_catalog_matches)
        ));
        lines.push(format!(
            "\"cost_delta_by_family\":{},",
            render_cost_deltas_json(&self.cost_delta_by_family)
        ));
        lines.push(format!("\"vm\":{},", render_vm_json(self.vm.as_ref())));
        lines.push(format!("\"repro_cmd\":{}", json_escape(&self.repro_cmd)));
        lines.push("}".to_string());
        let mut out = lines.join("\n");
        out.push('\n');
        debug_assert!(out.lines().count() <= MAX_DOSSIER_LINES);
        out
    }

    /// Deterministic plain-English `--prose` renderer derived strictly from the typed
    /// `FailureKind` dossier fields (zero extra kernel calls, strictly `<= 50` lines).
    pub fn render_prose(&self) -> String {
        let mut lines = Vec::with_capacity(16);
        lines.push(format!(
            "Failure [{}] ({}) from {}:",
            self.error_code,
            self.failure_kind.variant_name(),
            self.source
        ));
        if !self.failing_goal.is_empty() {
            lines.push(format!(
                "  Goal: {}",
                truncate_with_ellipsis(&self.failing_goal, 240)
            ));
        }
        if !self.expected.is_empty() || !self.actual.is_empty() {
            lines.push(format!(
                "  Expected: {} | Actual: {}",
                truncate_with_ellipsis(&self.expected, 160),
                truncate_with_ellipsis(&self.actual, 160)
            ));
        }
        if !self.location.file.is_empty() || self.location.op_or_pc > 0 {
            lines.push(format!(
                "  Location: {}:{}:{} (op/pc {})",
                self.location.file, self.location.line, self.location.col, self.location.op_or_pc
            ));
        }
        match &self.failure_kind {
            FailureKind::UnsatisfiableSpec {
                conflicting_clauses,
            } => {
                lines.push("  Diagnosis: The specification constraints cannot be satisfied simultaneously.".to_string());
                if !conflicting_clauses.is_empty() {
                    let shown: Vec<&str> = conflicting_clauses
                        .iter()
                        .take(6)
                        .map(String::as_str)
                        .collect();
                    lines.push(format!("  Conflicting clauses: {}", shown.join(", ")));
                }
            }
            FailureKind::BudgetMissedWithVerifiedFallback {
                verified_fallback_hash,
                fallback_cost_fuel,
                budget_fuel,
                bottleneck_clause,
            } => {
                lines.push(format!(
                    "  Diagnosis: Target fuel budget ({budget_fuel}) was exceeded, but a verified fallback exists (fuel {fallback_cost_fuel})."
                ));
                lines.push(format!("  Bottleneck: {bottleneck_clause}"));
                lines.push(format!(
                    "  Verified fallback CAS hash: {verified_fallback_hash}"
                ));
                lines.push(
                    "  Action: Re-run with `wrela compile --accept-verified-fallback` to accept the verified fallback."
                        .to_string(),
                );
            }
            FailureKind::SearchBudgetExhausted {
                proof_sketch_skeleton,
                goals_cmd,
            } => {
                lines.push(
                    "  Diagnosis: Proof search exhausted its fuel budget before closing all subgoals."
                        .to_string(),
                );
                lines.push(format!("  Inspect holes: {goals_cmd}"));
                lines.push(format!(
                    "  Proof sketch skeleton: {}",
                    truncate_with_ellipsis(proof_sketch_skeleton, 200)
                ));
            }
            FailureKind::DegenerateSpecWarning {
                degenerate_events,
                reason,
            } => {
                lines.push(format!(
                    "  Diagnosis: Degenerate or vacuous contract behavior detected: {reason}"
                ));
                if !degenerate_events.is_empty() {
                    let shown: Vec<&str> = degenerate_events
                        .iter()
                        .take(6)
                        .map(String::as_str)
                        .collect();
                    lines.push(format!("  Affected events: {}", shown.join(", ")));
                }
            }
        }
        if !self.minimal_counterexample.bindings.is_empty() {
            let pairs: Vec<String> = self
                .minimal_counterexample
                .bindings
                .iter()
                .take(6)
                .map(|(k, v)| format!("{k}={v}"))
                .collect();
            lines.push(format!("  Counterexample bindings: {}", pairs.join(", ")));
        }
        if !self.minimal_counterexample.trace.is_empty() {
            let steps: Vec<String> = self
                .minimal_counterexample
                .trace
                .iter()
                .take(6)
                .map(|t| format!("{}({}) -> {}", t.event, t.args.join(","), t.reply))
                .collect();
            lines.push(format!("  Counterexample trace: {}", steps.join(" ; ")));
        }
        if !self.top_catalog_matches.is_empty() {
            let hits: Vec<String> = self
                .top_catalog_matches
                .iter()
                .take(3)
                .map(|m| format!("{} ({}, {})", m.name, m.kind, m.thm_hash_16))
                .collect();
            lines.push(format!("  Top catalog matches: {}", hits.join("; ")));
        }
        if let Some(vm) = &self.vm {
            lines.push(format!(
                "  Checker VM: status={} trap={} pc={} fuel_used={}",
                vm.status, vm.trap, vm.pc, vm.fuel_used
            ));
        }
        lines.push(format!("  Reproduce: {}", self.repro_cmd));
        let mut out = lines.join("\n");
        out.push('\n');
        debug_assert!(out.lines().count() <= MAX_DOSSIER_LINES);
        out
    }
}

fn render_failure_detail_json(kind: &FailureKind) -> String {
    match kind {
        FailureKind::UnsatisfiableSpec {
            conflicting_clauses,
        } => {
            let items: Vec<String> = conflicting_clauses
                .iter()
                .take(6)
                .map(|c| json_escape(&truncate_with_ellipsis(c, 120)))
                .collect();
            format!("{{\"conflicting_clauses\":[{}]}}", items.join(","))
        }
        FailureKind::BudgetMissedWithVerifiedFallback {
            verified_fallback_hash,
            fallback_cost_fuel,
            budget_fuel,
            bottleneck_clause,
        } => {
            format!(
                "{{\"verified_fallback_hash\":{},\"fallback_cost_fuel\":{},\"budget_fuel\":{},\"bottleneck_clause\":{}}}",
                json_escape(verified_fallback_hash),
                json_u64_safe(*fallback_cost_fuel),
                json_u64_safe(*budget_fuel),
                json_escape(&truncate_with_ellipsis(bottleneck_clause, 160)),
            )
        }
        FailureKind::SearchBudgetExhausted {
            proof_sketch_skeleton,
            goals_cmd,
        } => {
            format!(
                "{{\"proof_sketch_skeleton\":{},\"goals_cmd\":{}}}",
                json_escape(&truncate_with_ellipsis(proof_sketch_skeleton, 240)),
                json_escape(&truncate_with_ellipsis(goals_cmd, 200)),
            )
        }
        FailureKind::DegenerateSpecWarning {
            degenerate_events,
            reason,
        } => {
            let items: Vec<String> = degenerate_events
                .iter()
                .take(6)
                .map(|e| json_escape(&truncate_with_ellipsis(e, 64)))
                .collect();
            format!(
                "{{\"degenerate_events\":[{}],\"reason\":{}}}",
                items.join(","),
                json_escape(&truncate_with_ellipsis(reason, 200)),
            )
        }
    }
}

fn render_counterexample_json(ce: &MinimalCounterexample) -> String {
    let bindings: Vec<String> = ce
        .bindings
        .iter()
        .take(6)
        .map(|(k, v)| format!("[{},{}]", json_escape(k), json_escape(v)))
        .collect();
    let trace: Vec<String> = ce
        .trace
        .iter()
        .take(6)
        .map(|t| {
            let args: Vec<String> = t.args.iter().map(|a| json_escape(a)).collect();
            format!(
                "{{\"step\":{},\"event\":{},\"args\":[{}],\"reply\":{}}}",
                t.step,
                json_escape(&t.event),
                args.join(","),
                json_escape(&t.reply)
            )
        })
        .collect();
    format!(
        "{{\"bindings\":[{}],\"trace\":[{}]}}",
        bindings.join(","),
        trace.join(",")
    )
}

fn render_catalog_matches_json(matches: &[CatalogMatchBrief]) -> String {
    let items: Vec<String> = matches
        .iter()
        .take(3)
        .map(|m| {
            format!(
                "{{\"thm_hash_16\":{},\"name\":{},\"kind\":{}}}",
                json_escape(&m.thm_hash_16),
                json_escape(&m.name),
                json_escape(&m.kind),
            )
        })
        .collect();
    format!("[{}]", items.join(","))
}

fn render_cost_deltas_json(deltas: &[(String, i64)]) -> String {
    let mut sorted = deltas.to_vec();
    sorted.sort_by(|a, b| a.0.cmp(&b.0));
    let items: Vec<String> = sorted
        .iter()
        .take(6)
        .map(|(fam, d)| format!("[{},{}]", json_escape(fam), d))
        .collect();
    format!("[{}]", items.join(","))
}

fn render_vm_json(vm: Option<&VmFailureInfo>) -> String {
    match vm {
        None => "null".to_string(),
        Some(v) => format!(
            "{{\"status\":{},\"trap\":{},\"pc\":{},\"fuel_used\":{}}}",
            v.status,
            v.trap,
            v.pc,
            json_u64_hex(v.fuel_used),
        ),
    }
}
