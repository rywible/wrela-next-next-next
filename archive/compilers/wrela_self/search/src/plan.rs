//! Lock 2 §6.6 & §6.7 Synthesis & Execution Plan Inspection:
//! - `wrela explain --plan [--diff <old-manifest>] --prose|--json`
//! - `wrela compile --explain-plan [--dry-run]`
//!
//! Emits deterministic `--json` (Lock 2 §7.3) AND plain-English `--prose`
//! grounded strictly in admitted `RefThm` DAG + lowered IR:
//! 1. `rep_lowering`
//! 2. `exec_tree` (including explicit `SubmitComputeBatch` / `ReadbackBuf` nodes)
//! 3. `provenance` (with `curated_advisory: true` and `checker_hash` breakdown)
//! 4. `pareto_runners_up` (`<= 5`)
//! 5. `hot_bottlenecks` (`<= 5`)
//!
//! Zero `unsafe`, zero `HashMap`/`HashSet`, zero `unwrap`/`expect`/`panic!`.

use std::collections::BTreeMap;

use holw_sdk::v2::DIGEST_ALG_NAME_V2;

use crate::dossier::{json_escape, json_push_u64};

pub const MAX_PARETO_RUNNERS_UP: usize = 5;
pub const MAX_HOT_BOTTLENECKS: usize = 5;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RepLoweringEntry {
    pub field_name: String,
    pub mir_type: String,
    pub chosen_rep: String, // e.g., BTreeMap, FlatRing, GpuBuf, BitSet, FlatArray, ScalarReg
    pub ref_thm_hash: String, // 256-hex Digest128 proving data-refinement equivalence
    pub est_bytes: u64,
    pub hint_prior_applied: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExecTreeNode {
    pub node_id: u32,
    pub parent_id: Option<u32>,
    pub kind: String, // "CpuKernel" | "SubmitComputeBatch" | "ReadbackBuf" | "EmitJson"
    pub label: String,
    pub est_fuel: u64,
    pub est_mem_bytes: u64,
    pub detpar_lanes_invariant: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProvenanceRefEntry {
    pub thm_hash: String,
    pub canonical_name: String,
    pub domain: String,
    /// Display-only curated name flag (Lock 2 §6.6: ALWAYS `true`).
    pub curated_advisory: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckerBreakdownEntry {
    pub checker_name: String,
    pub checker_hash: String,
    pub claims_verified: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PlanProvenance {
    pub ref_thm_count: u32,
    pub curated_advisory: bool,
    pub catalog_refs: Vec<ProvenanceRefEntry>,
    pub checker_breakdown: Vec<CheckerBreakdownEntry>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParetoRunnerUp {
    pub candidate_id: String,
    pub rep_summary: String,
    pub schedule: String,
    pub est_fuel: u64,
    pub est_mem_bytes: u64,
    pub cost_delta_by_family: Vec<(String, i64)>,
    pub rejection_reason: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HotBottleneck {
    pub clause_or_event: String,
    pub est_fuel: u64,
    pub share_bps: u32, // basis points (0..=10000)
    pub suggestion: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExecutionPlan {
    pub machine_name: String,
    pub mir_digest: String,
    pub weights_digest: String,
    pub module_digest: String,
    pub unified_fuel_budget: u64,
    pub total_est_fuel: u64,
    pub total_est_mem_bytes: u64,
    pub dry_run: bool,
    pub activate_emitted: bool,
    pub ledger_writes: u32,
    pub rep_lowering: Vec<RepLoweringEntry>,
    pub exec_tree: Vec<ExecTreeNode>,
    pub provenance: PlanProvenance,
    pub pareto_runners_up: Vec<ParetoRunnerUp>,
    pub hot_bottlenecks: Vec<HotBottleneck>,
}

impl ExecutionPlan {
    /// Emits deterministic Lock 2 §7.3 JSON for `wrela explain --plan --json`
    /// and `wrela compile --explain-plan [--dry-run] --json`.
    pub fn to_json(&self) -> String {
        let mut out = String::with_capacity(2048);
        out.push_str("{\"schema_version\":1,\"digest_alg\":");
        json_escape(DIGEST_ALG_NAME_V2, &mut out);
        out.push_str(",\"machine_name\":");
        json_escape(&self.machine_name, &mut out);
        out.push_str(",\"mir_digest\":");
        json_escape(&self.mir_digest, &mut out);
        out.push_str(",\"weights_digest\":");
        json_escape(&self.weights_digest, &mut out);
        out.push_str(",\"module_digest\":");
        json_escape(&self.module_digest, &mut out);
        out.push_str(",\"unified_fuel_budget\":");
        json_push_u64(self.unified_fuel_budget, &mut out);
        out.push_str(",\"total_est_fuel\":");
        json_push_u64(self.total_est_fuel, &mut out);
        out.push_str(",\"total_est_mem_bytes\":");
        json_push_u64(self.total_est_mem_bytes, &mut out);
        out.push_str(&format!(
            ",\"dry_run\":{},\"activate_emitted\":{},\"ledger_writes\":{}",
            self.dry_run, self.activate_emitted, self.ledger_writes
        ));

        // 1. rep_lowering
        out.push_str(",\"rep_lowering\":[");
        for (i, r) in self.rep_lowering.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            out.push_str("{\"field\":");
            json_escape(&r.field_name, &mut out);
            out.push_str(",\"mir_type\":");
            json_escape(&r.mir_type, &mut out);
            out.push_str(",\"chosen_rep\":");
            json_escape(&r.chosen_rep, &mut out);
            out.push_str(",\"ref_thm_hash\":");
            json_escape(&r.ref_thm_hash, &mut out);
            out.push_str(",\"est_bytes\":");
            json_push_u64(r.est_bytes, &mut out);
            out.push_str(&format!(",\"hint_prior_applied\":{}}}", r.hint_prior_applied));
        }
        out.push(']');

        // 2. exec_tree
        out.push_str(",\"exec_tree\":[");
        for (i, n) in self.exec_tree.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            out.push_str(&format!("{{\"node_id\":{},\"parent_id\":", n.node_id));
            match n.parent_id {
                None => out.push_str("null"),
                Some(p) => out.push_str(&p.to_string()),
            }
            out.push_str(",\"kind\":");
            json_escape(&n.kind, &mut out);
            out.push_str(",\"label\":");
            json_escape(&n.label, &mut out);
            out.push_str(",\"est_fuel\":");
            json_push_u64(n.est_fuel, &mut out);
            out.push_str(",\"est_mem_bytes\":");
            json_push_u64(n.est_mem_bytes, &mut out);
            out.push_str(&format!(
                ",\"detpar_lanes_invariant\":{}}}",
                n.detpar_lanes_invariant
            ));
        }
        out.push(']');

        // 3. provenance (curated_advisory: true)
        out.push_str(&format!(
            ",\"provenance\":{{\"ref_thm_count\":{},\"curated_advisory\":{},\"catalog_refs\":[",
            self.provenance.ref_thm_count, self.provenance.curated_advisory
        ));
        for (i, cr) in self.provenance.catalog_refs.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            out.push_str("{\"thm_hash\":");
            json_escape(&cr.thm_hash, &mut out);
            out.push_str(",\"canonical_name\":");
            json_escape(&cr.canonical_name, &mut out);
            out.push_str(",\"domain\":");
            json_escape(&cr.domain, &mut out);
            out.push_str(&format!(",\"curated_advisory\":{}}}", cr.curated_advisory));
        }
        out.push_str("],\"checker_breakdown\":[");
        for (i, cb) in self.provenance.checker_breakdown.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            out.push_str("{\"checker_name\":");
            json_escape(&cb.checker_name, &mut out);
            out.push_str(",\"checker_hash\":");
            json_escape(&cb.checker_hash, &mut out);
            out.push_str(&format!(",\"claims_verified\":{}}}", cb.claims_verified));
        }
        out.push_str("]}");

        // 4. pareto_runners_up (<= 5)
        out.push_str(",\"pareto_runners_up\":[");
        for (i, ru) in self
            .pareto_runners_up
            .iter()
            .take(MAX_PARETO_RUNNERS_UP)
            .enumerate()
        {
            if i > 0 {
                out.push(',');
            }
            out.push_str("{\"candidate_id\":");
            json_escape(&ru.candidate_id, &mut out);
            out.push_str(",\"rep_summary\":");
            json_escape(&ru.rep_summary, &mut out);
            out.push_str(",\"schedule\":");
            json_escape(&ru.schedule, &mut out);
            out.push_str(",\"est_fuel\":");
            json_push_u64(ru.est_fuel, &mut out);
            out.push_str(",\"est_mem_bytes\":");
            json_push_u64(ru.est_mem_bytes, &mut out);
            out.push_str(",\"cost_delta_by_family\":[");
            let mut sorted = ru.cost_delta_by_family.clone();
            sorted.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
            for (j, (fam, delta)) in sorted.iter().enumerate() {
                if j > 0 {
                    out.push(',');
                }
                out.push('[');
                json_escape(fam, &mut out);
                out.push_str(&format!(",{delta}]"));
            }
            out.push_str("],\"rejection_reason\":");
            json_escape(&ru.rejection_reason, &mut out);
            out.push('}');
        }
        out.push(']');

        // 5. hot_bottlenecks (<= 5)
        out.push_str(",\"hot_bottlenecks\":[");
        for (i, hb) in self
            .hot_bottlenecks
            .iter()
            .take(MAX_HOT_BOTTLENECKS)
            .enumerate()
        {
            if i > 0 {
                out.push(',');
            }
            out.push_str("{\"clause_or_event\":");
            json_escape(&hb.clause_or_event, &mut out);
            out.push_str(",\"est_fuel\":");
            json_push_u64(hb.est_fuel, &mut out);
            out.push_str(&format!(",\"share_bps\":{},\"suggestion\":", hb.share_bps));
            json_escape(&hb.suggestion, &mut out);
            out.push('}');
        }
        out.push_str("]}\n");
        out
    }

    /// Emits deterministic plain-English `--prose` grounded strictly in the typed
    /// `ExecutionPlan` (zero hallucinated prose, zero extra kernel calls).
    pub fn to_prose(&self) -> String {
        let mut out = String::with_capacity(2048);
        out.push_str(&format!(
            "# Execution Plan: {} (unified fuel budget: {}, est fuel: {}, est mem: {} bytes, dry_run: {})\n",
            self.machine_name,
            self.unified_fuel_budget,
            self.total_est_fuel,
            self.total_est_mem_bytes,
            self.dry_run
        ));
        out.push_str(&format!(
            "Module digest: {} | Activate emitted: {} | Ledger writes: {}\n\n",
            &self.module_digest[..self.module_digest.len().min(32)],
            self.activate_emitted,
            self.ledger_writes
        ));

        out.push_str("## 1. Representation Lowering\n");
        for r in &self.rep_lowering {
            out.push_str(&format!(
                "- Field `{}` ({}) -> `{}` (~{} bytes, ref_thm: `{}…`, hint_prior: {})\n",
                r.field_name,
                r.mir_type,
                r.chosen_rep,
                r.est_bytes,
                &r.ref_thm_hash[..r.ref_thm_hash.len().min(16)],
                r.hint_prior_applied
            ));
        }

        out.push_str("\n## 2. Execution Tree\n");
        for n in &self.exec_tree {
            let indent = if n.parent_id.is_some() { "  " } else { "" };
            out.push_str(&format!(
                "{indent}- [{}] {} `{}` (est_fuel: {}, est_mem: {} B, detpar_invariant: {})\n",
                n.node_id, n.kind, n.label, n.est_fuel, n.est_mem_bytes, n.detpar_lanes_invariant
            ));
        }

        out.push_str(&format!(
            "\n## 3. Provenance ({} admitted RefThms, curated_advisory: {})\n",
            self.provenance.ref_thm_count, self.provenance.curated_advisory
        ));
        for cr in &self.provenance.catalog_refs {
            out.push_str(&format!(
                "- `{}` [{}] (`{}…`, curated_advisory: {})\n",
                cr.canonical_name,
                cr.domain,
                &cr.thm_hash[..cr.thm_hash.len().min(16)],
                cr.curated_advisory
            ));
        }
        for cb in &self.provenance.checker_breakdown {
            out.push_str(&format!(
                "- Checker `{}` (`{}…`): {} claims verified\n",
                cb.checker_name,
                &cb.checker_hash[..cb.checker_hash.len().min(16)],
                cb.claims_verified
            ));
        }

        out.push_str("\n## 4. Pareto Runners-Up\n");
        for ru in self.pareto_runners_up.iter().take(MAX_PARETO_RUNNERS_UP) {
            out.push_str(&format!(
                "- {} [{} / {}]: est_fuel={}, est_mem={} B — rejected: {}\n",
                ru.candidate_id,
                ru.rep_summary,
                ru.schedule,
                ru.est_fuel,
                ru.est_mem_bytes,
                ru.rejection_reason
            ));
        }

        out.push_str("\n## 5. Hot Bottlenecks\n");
        for hb in self.hot_bottlenecks.iter().take(MAX_HOT_BOTTLENECKS) {
            out.push_str(&format!(
                "- `{}`: {} fuel ({}.{:02}%) — {}\n",
                hb.clause_or_event,
                hb.est_fuel,
                hb.share_bps / 100,
                hb.share_bps % 100,
                hb.suggestion
            ));
        }

        out
    }
}

// ============================================================================
// Plan Diffing (`wrela explain --plan --diff <old-manifest> --prose|--json`)
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RepChange {
    pub field_name: String,
    pub old_rep: String,
    pub new_rep: String,
    pub bytes_delta: i64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PlanDiff {
    pub machine_name: String,
    pub old_module_digest: String,
    pub new_module_digest: String,
    pub module_changed: bool,
    pub fuel_delta: i64,
    pub mem_bytes_delta: i64,
    pub rep_changes: Vec<RepChange>,
    pub added_exec_nodes: Vec<String>,
    pub removed_exec_nodes: Vec<String>,
}

pub fn diff_plans(old: &ExecutionPlan, new: &ExecutionPlan) -> PlanDiff {
    let mut old_reps: BTreeMap<&str, &RepLoweringEntry> = BTreeMap::new();
    for r in &old.rep_lowering {
        old_reps.insert(r.field_name.as_str(), r);
    }
    let mut new_reps: BTreeMap<&str, &RepLoweringEntry> = BTreeMap::new();
    for r in &new.rep_lowering {
        new_reps.insert(r.field_name.as_str(), r);
    }

    let mut rep_changes = Vec::new();
    for (field, nr) in &new_reps {
        match old_reps.get(field) {
            Some(or) => {
                if or.chosen_rep != nr.chosen_rep || or.est_bytes != nr.est_bytes {
                    rep_changes.push(RepChange {
                        field_name: (*field).to_owned(),
                        old_rep: or.chosen_rep.clone(),
                        new_rep: nr.chosen_rep.clone(),
                        bytes_delta: (nr.est_bytes as i64) - (or.est_bytes as i64),
                    });
                }
            }
            None => {
                rep_changes.push(RepChange {
                    field_name: (*field).to_owned(),
                    old_rep: "<none>".to_owned(),
                    new_rep: nr.chosen_rep.clone(),
                    bytes_delta: nr.est_bytes as i64,
                });
            }
        }
    }
    for (field, or) in &old_reps {
        if !new_reps.contains_key(field) {
            rep_changes.push(RepChange {
                field_name: (*field).to_owned(),
                old_rep: or.chosen_rep.clone(),
                new_rep: "<removed>".to_owned(),
                bytes_delta: -(or.est_bytes as i64),
            });
        }
    }

    let old_labels: Vec<String> = old
        .exec_tree
        .iter()
        .map(|n| format!("{}:{}", n.kind, n.label))
        .collect();
    let new_labels: Vec<String> = new
        .exec_tree
        .iter()
        .map(|n| format!("{}:{}", n.kind, n.label))
        .collect();

    let added_exec_nodes = new_labels
        .iter()
        .filter(|l| !old_labels.contains(l))
        .cloned()
        .collect();
    let removed_exec_nodes = old_labels
        .iter()
        .filter(|l| !new_labels.contains(l))
        .cloned()
        .collect();

    PlanDiff {
        machine_name: new.machine_name.clone(),
        old_module_digest: old.module_digest.clone(),
        new_module_digest: new.module_digest.clone(),
        module_changed: old.module_digest != new.module_digest,
        fuel_delta: (new.total_est_fuel as i64) - (old.total_est_fuel as i64),
        mem_bytes_delta: (new.total_est_mem_bytes as i64) - (old.total_est_mem_bytes as i64),
        rep_changes,
        added_exec_nodes,
        removed_exec_nodes,
    }
}

impl PlanDiff {
    pub fn to_json(&self) -> String {
        let mut out = String::with_capacity(512);
        out.push_str("{\"schema_version\":1,\"digest_alg\":");
        json_escape(DIGEST_ALG_NAME_V2, &mut out);
        out.push_str(",\"machine_name\":");
        json_escape(&self.machine_name, &mut out);
        out.push_str(",\"old_module_digest\":");
        json_escape(&self.old_module_digest, &mut out);
        out.push_str(",\"new_module_digest\":");
        json_escape(&self.new_module_digest, &mut out);
        out.push_str(&format!(
            ",\"module_changed\":{},\"fuel_delta\":{},\"mem_bytes_delta\":{},\"rep_changes\":[",
            self.module_changed, self.fuel_delta, self.mem_bytes_delta
        ));
        for (i, rc) in self.rep_changes.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            out.push_str("{\"field\":");
            json_escape(&rc.field_name, &mut out);
            out.push_str(",\"old_rep\":");
            json_escape(&rc.old_rep, &mut out);
            out.push_str(",\"new_rep\":");
            json_escape(&rc.new_rep, &mut out);
            out.push_str(&format!(",\"bytes_delta\":{}}}", rc.bytes_delta));
        }
        out.push_str("],\"added_exec_nodes\":[");
        for (i, a) in self.added_exec_nodes.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            json_escape(a, &mut out);
        }
        out.push_str("],\"removed_exec_nodes\":[");
        for (i, r) in self.removed_exec_nodes.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            json_escape(r, &mut out);
        }
        out.push_str("]}\n");
        out
    }

    pub fn to_prose(&self) -> String {
        let mut out = String::new();
        out.push_str(&format!("# Execution Plan Diff: {}\n", self.machine_name));
        out.push_str(&format!(
            "- Module changed: {} ({}… -> {}…)\n",
            self.module_changed,
            &self.old_module_digest[..self.old_module_digest.len().min(16)],
            &self.new_module_digest[..self.new_module_digest.len().min(16)]
        ));
        out.push_str(&format!("- Estimated fuel delta: {:+}\n", self.fuel_delta));
        out.push_str(&format!(
            "- Estimated memory delta: {:+} bytes\n",
            self.mem_bytes_delta
        ));
        if self.rep_changes.is_empty() {
            out.push_str("- Representation changes: none\n");
        } else {
            out.push_str("- Representation changes:\n");
            for rc in &self.rep_changes {
                out.push_str(&format!(
                    "  * `{}`: `{}` -> `{}` ({:+} bytes)\n",
                    rc.field_name, rc.old_rep, rc.new_rep, rc.bytes_delta
                ));
            }
        }
        if !self.added_exec_nodes.is_empty() {
            out.push_str(&format!(
                "- Added execution nodes: {}\n",
                self.added_exec_nodes.join(", ")
            ));
        }
        if !self.removed_exec_nodes.is_empty() {
            out.push_str(&format!(
                "- Removed execution nodes: {}\n",
                self.removed_exec_nodes.join(", ")
            ));
        }
        out
    }
}
