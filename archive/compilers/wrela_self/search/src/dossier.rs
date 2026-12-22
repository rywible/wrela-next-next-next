//! Lock 2 §5.4 + §6.5 Compact Failure Dossier (`<= 50` formatted lines),
//! typed `FailureKind`, deterministic §7.3 JSON writer, and dual `--json` /
//! `--prose` rendering with zero extra kernel calls.
//!
//! Zero `unsafe`, zero `HashMap`/`HashSet`, zero `unwrap`/`expect`/`panic!`.

use holw_sdk::v2::DIGEST_ALG_NAME_V2;

pub const DOSSIER_MAX_LINES: usize = 50;
pub const MAX_SAFE_JSON_U64: u64 = 1u64 << 53;

// ============================================================================
// Deterministic Lock 2 §7.3 JSON Writer Helpers
// ============================================================================

pub fn json_escape(s: &str, out: &mut String) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            c if (c as u32) < 0x20 => {
                let b = c as u8;
                out.push_str(&format!("\\u00{b:02x}"));
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

/// Formats a `u64` per Lock 2 §7.3: integer when `<= 2^53`, else `"0x..."` hex string.
pub fn json_push_u64(v: u64, out: &mut String) {
    if v > MAX_SAFE_JSON_U64 {
        out.push_str(&format!("\"0x{v:x}\""));
    } else {
        out.push_str(&v.to_string());
    }
}

pub fn json_push_hex_u64(v: u64, out: &mut String) {
    out.push_str(&format!("\"0x{v:x}\""));
}

pub fn truncate_with_ellipsis(s: &str, max_chars: usize) -> String {
    let mut chars = s.chars();
    let mut out = String::new();
    for _ in 0..max_chars {
        match chars.next() {
            Some(c) => out.push(c),
            None => return out,
        }
    }
    if chars.next().is_some() {
        if max_chars > 0 {
            out.pop();
        }
        out.push('…');
    }
    out
}

// ============================================================================
// Typed FailureKind (Lock 2 §6.5)
// ============================================================================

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

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DossierLocation {
    pub file: String,
    pub line: u32,
    pub col: u32,
    pub op_or_pc: u32,
}

impl Default for DossierLocation {
    fn default() -> Self {
        Self {
            file: "search".to_owned(),
            line: 0,
            col: 0,
            op_or_pc: 0,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FailureKind {
    UnsatisfiableSpec {
        /// Minimal conflicting clause subset (`<= 6`).
        conflicting_clauses: Vec<String>,
    },
    BudgetMissedWithVerifiedFallback {
        /// Admitted slower verified binary's 256-hex CAS digest.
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
        /// Vacuous or always-rejecting event branches (`<= 6`).
        degenerate_events: Vec<String>,
        reason: String,
    },
}

impl FailureKind {
    pub const fn tag_name(&self) -> &'static str {
        match self {
            Self::UnsatisfiableSpec { .. } => "UnsatisfiableSpec",
            Self::BudgetMissedWithVerifiedFallback { .. } => "BudgetMissedWithVerifiedFallback",
            Self::SearchBudgetExhausted { .. } => "SearchBudgetExhausted",
            Self::DegenerateSpecWarning { .. } => "DegenerateSpecWarning",
        }
    }
}

// ============================================================================
// Compact Failure Dossier (Lock 2 §5.4 + §6.5; strictly `<= 50` formatted lines)
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FailureDossier {
    pub source: String,
    pub error_code: String,
    pub failure_kind: FailureKind,
    pub failing_goal: String,
    pub expected: String,
    pub actual: String,
    pub location: DossierLocation,
    pub bindings: Vec<(String, String)>,
    pub trace: Vec<String>,
    pub top_catalog_matches: Vec<CatalogMatchBrief>,
    pub cost_delta_by_family: Vec<(String, i64)>,
    pub vm: Option<VmFailureInfo>,
    pub repro_cmd: String,
}

impl FailureDossier {
    /// Renders deterministic §5.4 + §6.5 JSON (`15` lines total, structurally `<= 50`).
    pub fn to_json(&self) -> String {
        let mut cost_sorted = self.cost_delta_by_family.clone();
        cost_sorted.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
        cost_sorted.truncate(6);

        let mut out = String::with_capacity(1024);
        out.push_str("{\n");
        out.push_str("\"schema_version\":1,\n");
        out.push_str("\"digest_alg\":");
        json_escape(DIGEST_ALG_NAME_V2, &mut out);
        out.push_str(",\n");
        out.push_str("\"source\":");
        json_escape(&self.source, &mut out);
        out.push_str(",\n");
        out.push_str("\"error_code\":");
        json_escape(&self.error_code, &mut out);
        out.push_str(",\n");

        // Lock 2 §6.5 typed FailureKind line (single-line compact JSON object).
        out.push_str("\"failure_kind\":{\"kind\":");
        json_escape(self.failure_kind.tag_name(), &mut out);
        match &self.failure_kind {
            FailureKind::UnsatisfiableSpec {
                conflicting_clauses,
            } => {
                out.push_str(",\"conflicting_clauses\":[");
                for (i, cl) in conflicting_clauses.iter().take(6).enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    json_escape(&truncate_with_ellipsis(cl, 120), &mut out);
                }
                out.push(']');
            }
            FailureKind::BudgetMissedWithVerifiedFallback {
                verified_fallback_hash,
                fallback_cost_fuel,
                budget_fuel,
                bottleneck_clause,
            } => {
                out.push_str(",\"verified_fallback_hash\":");
                json_escape(verified_fallback_hash, &mut out);
                out.push_str(",\"fallback_cost_fuel\":");
                json_push_u64(*fallback_cost_fuel, &mut out);
                out.push_str(",\"budget_fuel\":");
                json_push_u64(*budget_fuel, &mut out);
                out.push_str(",\"bottleneck_clause\":");
                json_escape(&truncate_with_ellipsis(bottleneck_clause, 120), &mut out);
            }
            FailureKind::SearchBudgetExhausted {
                proof_sketch_skeleton,
                goals_cmd,
            } => {
                out.push_str(",\"proof_sketch_skeleton\":");
                json_escape(&truncate_with_ellipsis(proof_sketch_skeleton, 240), &mut out);
                out.push_str(",\"goals_cmd\":");
                json_escape(&truncate_with_ellipsis(goals_cmd, 180), &mut out);
            }
            FailureKind::DegenerateSpecWarning {
                degenerate_events,
                reason,
            } => {
                out.push_str(",\"degenerate_events\":[");
                for (i, ev) in degenerate_events.iter().take(6).enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    json_escape(&truncate_with_ellipsis(ev, 80), &mut out);
                }
                out.push_str("],\"reason\":");
                json_escape(&truncate_with_ellipsis(reason, 160), &mut out);
            }
        }
        out.push_str("},\n");

        out.push_str("\"failing_goal\":");
        json_escape(&truncate_with_ellipsis(&self.failing_goal, 240), &mut out);
        out.push_str(",\n");

        out.push_str("\"expected_vs_actual\":{\"expected\":");
        json_escape(&truncate_with_ellipsis(&self.expected, 160), &mut out);
        out.push_str(",\"actual\":");
        json_escape(&truncate_with_ellipsis(&self.actual, 160), &mut out);
        out.push_str("},\n");

        out.push_str("\"location\":{\"file\":");
        json_escape(&self.location.file, &mut out);
        out.push_str(&format!(
            ",\"line\":{},\"col\":{},\"op_or_pc\":{}}},\n",
            self.location.line, self.location.col, self.location.op_or_pc
        ));

        out.push_str("\"minimal_counterexample\":{\"bindings\":[");
        for (i, (k, v)) in self.bindings.iter().take(6).enumerate() {
            if i > 0 {
                out.push(',');
            }
            out.push('[');
            json_escape(k, &mut out);
            out.push(',');
            json_escape(v, &mut out);
            out.push(']');
        }
        out.push_str("],\"trace\":[");
        for (i, t) in self.trace.iter().take(6).enumerate() {
            if i > 0 {
                out.push(',');
            }
            json_escape(&truncate_with_ellipsis(t, 120), &mut out);
        }
        out.push_str("]},\n");

        out.push_str("\"top_catalog_matches\":[");
        for (i, m) in self.top_catalog_matches.iter().take(3).enumerate() {
            if i > 0 {
                out.push(',');
            }
            out.push_str("{\"thm_hash_16\":");
            json_escape(&m.thm_hash_16, &mut out);
            out.push_str(",\"name\":");
            json_escape(&m.name, &mut out);
            out.push_str(",\"kind\":");
            json_escape(&m.kind, &mut out);
            out.push('}');
        }
        out.push_str("],\n");

        out.push_str("\"cost_delta_by_family\":[");
        for (i, (fam, delta)) in cost_sorted.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            out.push('[');
            json_escape(fam, &mut out);
            out.push_str(&format!(",{delta}]"));
        }
        out.push_str("],\n");

        out.push_str("\"vm\":");
        match &self.vm {
            None => out.push_str("null,\n"),
            Some(v) => {
                out.push_str(&format!(
                    "{{\"status\":{},\"trap\":{},\"pc\":{},\"fuel_used\":",
                    v.status, v.trap, v.pc
                ));
                json_push_hex_u64(v.fuel_used, &mut out);
                out.push_str("},\n");
            }
        }

        out.push_str("\"repro_cmd\":");
        json_escape(&self.repro_cmd, &mut out);
        out.push_str("\n}\n");
        out
    }

    /// Renders deterministic plain-English `--prose` directly from the typed
    /// `FailureKind` dossier fields (zero extra kernel calls, strictly `<= 50` lines).
    pub fn to_prose(&self) -> String {
        let mut lines = Vec::new();
        lines.push(format!(
            "Failure [{}] ({} / {})",
            self.failure_kind.tag_name(),
            self.source,
            self.error_code
        ));
        lines.push(format!(
            "Location: {}:{}:{} (op/pc {})",
            self.location.file, self.location.line, self.location.col, self.location.op_or_pc
        ));
        lines.push(format!(
            "Goal: {}",
            truncate_with_ellipsis(&self.failing_goal, 240)
        ));
        lines.push(format!(
            "Expected: {} | Actual: {}",
            truncate_with_ellipsis(&self.expected, 160),
            truncate_with_ellipsis(&self.actual, 160)
        ));

        match &self.failure_kind {
            FailureKind::UnsatisfiableSpec {
                conflicting_clauses,
            } => {
                lines.push("Diagnosis: Specification clauses are mutually unsatisfiable.".to_owned());
                for cl in conflicting_clauses.iter().take(6) {
                    lines.push(format!("  - Conflicting clause: {cl}"));
                }
            }
            FailureKind::BudgetMissedWithVerifiedFallback {
                verified_fallback_hash,
                fallback_cost_fuel,
                budget_fuel,
                bottleneck_clause,
            } => {
                lines.push(format!(
                    "Diagnosis: Performance budget missed ({fallback_cost_fuel} fuel > {budget_fuel} fuel), but a verified fallback exists."
                ));
                lines.push(format!("  - Bottleneck clause: {bottleneck_clause}"));
                lines.push(format!(
                    "  - Verified fallback hash: {verified_fallback_hash}"
                ));
                lines.push(
                    "  - Action: accept slower verified binary with `wrela compile --accept-verified-fallback`."
                        .to_owned(),
                );
            }
            FailureKind::SearchBudgetExhausted {
                proof_sketch_skeleton,
                goals_cmd,
            } => {
                lines.push(
                    "Diagnosis: Proof/synthesis search exhausted its unified fuel budget."
                        .to_owned(),
                );
                lines.push(format!("  - Sketch skeleton: {proof_sketch_skeleton}"));
                lines.push(format!("  - Inspect holes: {goals_cmd}"));
            }
            FailureKind::DegenerateSpecWarning {
                degenerate_events,
                reason,
            } => {
                lines.push(format!(
                    "Diagnosis: Degenerate or vacuous specification branches detected ({reason})."
                ));
                for ev in degenerate_events.iter().take(6) {
                    lines.push(format!("  - Degenerate event: {ev}"));
                }
            }
        }

        if !self.bindings.is_empty() {
            let joined: Vec<String> = self
                .bindings
                .iter()
                .take(6)
                .map(|(k, v)| format!("{k}={v}"))
                .collect();
            lines.push(format!("Counterexample bindings: {}", joined.join(", ")));
        }
        if !self.top_catalog_matches.is_empty() {
            lines.push("Top catalog matches (display-only):".to_owned());
            for m in self.top_catalog_matches.iter().take(3) {
                lines.push(format!(
                    "  - {} [{}] ({})",
                    m.name, m.kind, m.thm_hash_16
                ));
            }
        }
        if !self.cost_delta_by_family.is_empty() {
            let mut cost_sorted = self.cost_delta_by_family.clone();
            cost_sorted.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
            let deltas: Vec<String> = cost_sorted
                .iter()
                .take(6)
                .map(|(f, d)| format!("{f}: {d:+}"))
                .collect();
            lines.push(format!("Cost delta by family: {}", deltas.join(", ")));
        }
        lines.push(format!("Repro: {}", self.repro_cmd));

        lines.truncate(DOSSIER_MAX_LINES);
        let mut out = lines.join("\n");
        out.push('\n');
        out
    }
}
