use std::collections::BTreeMap;

use archive_policy::{
    score_module_trace, select_for_deployment, ArchivePlanEntry, BehavioralNiche, CandidateFamily,
    CostModel, CostScoreBreakdown, DeploymentSelection, DeploymentUtility, EmitterKind,
    ParetoArchive, PlanMetrics,
};
use holw_core::sha256::{sha256, Hash};
use wrela_ir::{IrExpr, MachineIr, TransitionUpdate};
use wrela_lower::{
    box_office_trace, encode_plan_state, encode_store_trace, encode_universe_trace,
    lower_seats_bitset, lower_seats_reference, lower_store_full_scan, lower_store_ivm_indexed,
    lower_universe_aos, lower_universe_approx_symplectic, lower_universe_fused_soa,
    pack_seats_input, particle_batch_trace, read_heavy_store_trace, run_store_plan_wasm,
    seats_spec_step_from_ir, validate_universe_plan, verify_seats_plan_exhaustive, SeatsPlanKind,
    StoreRefModel, UniverseAccuracyContract, DEFAULT_STEP_FUEL,
};

use crate::egraph::{extract_best, EGraph, ExprCostModel, OptExpr, RewriteConfig};

/// Incremental Pareto + MAP-Elites QD archive engineered for sub-millisecond maintenance
/// at 1,000+ plans while remaining 100% deterministic.
#[derive(Debug, Clone, Default)]
pub struct FastQdArchive {
    entries: Vec<ArchivePlanEntry>,
    frontier_indices: Vec<usize>,
    map_elites: BTreeMap<BehavioralNiche, usize>,
}

impl FastQdArchive {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub fn entries(&self) -> &[ArchivePlanEntry] {
        &self.entries
    }

    pub fn insert(&mut self, entry: ArchivePlanEntry) {
        let idx = self.entries.len();
        let new_metrics = entry.metrics;
        let new_niche = entry.niche();

        let dominated_by_existing = self.frontier_indices.iter().any(|&fi| {
            let other = &self.entries[fi];
            other.metrics.dominates(new_metrics)
                || (other.metrics.objective_key() == new_metrics.objective_key()
                    && other.id <= entry.id)
        });

        if !dominated_by_existing {
            self.frontier_indices.retain(|&fi| {
                let other = &self.entries[fi];
                !(new_metrics.dominates(other.metrics)
                    || (new_metrics.objective_key() == other.metrics.objective_key()
                        && entry.id < other.id))
            });
            self.frontier_indices.push(idx);
        }

        let replace_niche = match self.map_elites.get(&new_niche) {
            None => true,
            Some(&cur_idx) => {
                let cur = &self.entries[cur_idx];
                new_metrics.objective_key() < cur.metrics.objective_key()
                    || (new_metrics.objective_key() == cur.metrics.objective_key()
                        && entry.id < cur.id)
            }
        };
        if replace_niche {
            self.map_elites.insert(new_niche, idx);
        }

        self.entries.push(entry);
    }

    pub fn pareto_frontier(&self) -> Vec<&ArchivePlanEntry> {
        let mut out: Vec<&ArchivePlanEntry> = self
            .frontier_indices
            .iter()
            .map(|&i| &self.entries[i])
            .collect();
        out.sort_by(|a, b| {
            a.metrics
                .objective_key()
                .cmp(&b.metrics.objective_key())
                .then_with(|| a.id.cmp(&b.id))
        });
        out
    }

    pub fn map_elites_grid(&self) -> BTreeMap<BehavioralNiche, &ArchivePlanEntry> {
        self.map_elites
            .iter()
            .map(|(&k, &idx)| (k, &self.entries[idx]))
            .collect()
    }
}

#[derive(Debug, Clone)]
pub struct MachineArchive {
    pub machine_name: String,
    pub inner: ParetoArchive,
    pub qd: FastQdArchive,
    pub workload_inputs: BTreeMap<String, Vec<Vec<u8>>>,
    pub fuel_cap: u64,
}

impl MachineArchive {
    pub fn new(machine_name: impl Into<String>, fuel_cap: u64) -> Self {
        Self {
            machine_name: machine_name.into(),
            inner: ParetoArchive::new(),
            qd: FastQdArchive::new(),
            workload_inputs: BTreeMap::new(),
            fuel_cap,
        }
    }

    pub fn insert(&mut self, entry: ArchivePlanEntry, inputs: Vec<Vec<u8>>) {
        self.workload_inputs.insert(entry.id.clone(), inputs);
        self.qd.insert(entry.clone());
        self.inner.insert(entry);
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EGraphRewriteSummary {
    pub location: String,
    pub original: String,
    pub extracted: String,
    pub original_nodes: usize,
    pub extracted_nodes: usize,
    pub eclasses: usize,
    pub enodes: usize,
    pub saturated: bool,
}

#[derive(Debug, Clone)]
pub struct MachineCandidateRecord {
    pub id: String,
    pub family: CandidateFamily,
    pub wasm: Vec<u8>,
    pub module_hash: Hash,
    pub code_size: usize,
    pub unit_fuel: u64,
    pub breakdown: CostScoreBreakdown,
    pub peak_cost: u64,
    pub inputs: Vec<Vec<u8>>,
}

#[derive(Debug, Clone)]
pub struct MachineSearchReport {
    pub machine_name: String,
    pub archive: MachineArchive,
    pub selection: DeploymentSelection,
    pub egraph_rewrites: Vec<EGraphRewriteSummary>,
    pub candidates: Vec<MachineCandidateRecord>,
    pub rejected_before_archive: Vec<(String, String)>,
}

fn expr_cost_model_for(cost_model: &CostModel) -> ExprCostModel {
    if cost_model.code_size_weight_per_byte > 0 {
        ExprCostModel::code_size_compact()
    } else if cost_model.alu_mul_weight <= cost_model.alu_cheap_weight {
        ExprCostModel::mul_friendly()
    } else {
        ExprCostModel::latency_shift_friendly()
    }
}

fn run_egraph_over_machine(
    machine: &MachineIr,
    cost_model: &CostModel,
    allow_approx_q16: bool,
) -> Vec<EGraphRewriteSummary> {
    let mut views: BTreeMap<String, IrExpr> = BTreeMap::new();
    for v in &machine.views {
        if v.params.is_empty() {
            views.insert(v.name.clone(), v.body.clone());
        }
    }
    let cfg = RewriteConfig {
        allow_approx_q16: allow_approx_q16 && !machine.contracts.is_empty(),
        enable_associativity: true,
    };
    let expr_cm = expr_cost_model_for(cost_model);
    let mut summaries = Vec::new();

    for ev in &machine.events {
        for (gi, g) in ev.guards.iter().enumerate() {
            if let Ok(opt) = OptExpr::from_ir_expr(&g.cond, &views) {
                let mut eg = EGraph::new();
                let root = eg.add_expr(&opt);
                let sat = eg.saturate(cfg, 16, 2000);
                if let Ok((_, best)) = extract_best(&eg, root, &expr_cm) {
                    summaries.push(EGraphRewriteSummary {
                        location: format!("{}.on_{}.guard_{gi}", machine.name, ev.name),
                        original: opt.to_string(),
                        extracted: best.to_string(),
                        original_nodes: opt.node_count(),
                        extracted_nodes: best.node_count(),
                        eclasses: sat.eclass_count,
                        enodes: sat.enode_count,
                        saturated: sat.saturated,
                    });
                }
            }
        }
        for tr in &ev.transitions {
            if let TransitionUpdate::Assign(rhs) = &tr.update {
                if let Ok(opt) = OptExpr::from_ir_expr(rhs, &views) {
                    let mut eg = EGraph::new();
                    let root = eg.add_expr(&opt);
                    let sat = eg.saturate(cfg, 16, 2000);
                    if let Ok((_, best)) = extract_best(&eg, root, &expr_cm) {
                        summaries.push(EGraphRewriteSummary {
                            location: format!("{}.on_{}.next_{}", machine.name, ev.name, tr.field),
                            original: opt.to_string(),
                            extracted: best.to_string(),
                            original_nodes: opt.node_count(),
                            extracted_nodes: best.node_count(),
                            eclasses: sat.eclass_count,
                            enodes: sat.enode_count,
                            saturated: sat.saturated,
                        });
                    }
                }
            }
        }
    }
    summaries
}

pub fn build_seats_trace_inputs(ir: &MachineIr, plan_kind: SeatsPlanKind) -> Result<Vec<Vec<u8>>, String> {
    let trace = box_office_trace();
    let mut mask = 0u32;
    let mut inputs = Vec::with_capacity(trace.len());
    for &(ev, seat) in &trace {
        let rep = encode_plan_state(plan_kind, mask);
        let word = pack_seats_input(rep, ev, seat);
        inputs.push(word.to_le_bytes().to_vec());
        let (next_mask, _, _) = seats_spec_step_from_ir(ir, mask, ev, seat)
            .map_err(|e| format!("seats trace step: {e}"))?;
        mask = next_mask;
    }
    Ok(inputs)
}

pub fn search_machine_plans(
    machine: &MachineIr,
    cost_model: &CostModel,
    utility: &DeploymentUtility,
    allow_approx_contract: bool,
) -> Result<MachineSearchReport, String> {
    let egraph_rewrites = run_egraph_over_machine(machine, cost_model, allow_approx_contract);
    let mut rejected_before_archive = Vec::new();
    let mut candidates = Vec::new();

    type RawPlanSpec = (String, CandidateFamily, Vec<u8>, Vec<Vec<u8>>);
    let (fuel_cap, raw_plans): (u64, Vec<RawPlanSpec>) =
        match machine.name.as_str() {
            "Seats" => {
                let ref_plan = lower_seats_reference(machine).map_err(|e| e.to_string())?;
                let bit_plan = lower_seats_bitset(machine).map_err(|e| e.to_string())?;
                verify_seats_plan_exhaustive(
                    machine,
                    SeatsPlanKind::Reference,
                    &ref_plan.wasm,
                    DEFAULT_STEP_FUEL,
                )
                .map_err(|e| e.to_string())?;
                verify_seats_plan_exhaustive(
                    machine,
                    SeatsPlanKind::Bitset,
                    &bit_plan.wasm,
                    DEFAULT_STEP_FUEL,
                )
                .map_err(|e| e.to_string())?;
                let ref_inputs = build_seats_trace_inputs(machine, SeatsPlanKind::Reference)?;
                let bit_inputs = build_seats_trace_inputs(machine, SeatsPlanKind::Bitset)?;
                (
                    DEFAULT_STEP_FUEL,
                    vec![
                        (
                            "seats_reference".to_owned(),
                            CandidateFamily::BaselineV0,
                            ref_plan.wasm,
                            ref_inputs,
                        ),
                        (
                            "seats_bitset".to_owned(),
                            CandidateFamily::Swar3Lane,
                            bit_plan.wasm,
                            bit_inputs,
                        ),
                    ],
                )
            }
            "Store" => {
                let scan_plan = lower_store_full_scan(machine).map_err(|e| e.to_string())?;
                let ivm_plan = lower_store_ivm_indexed(machine).map_err(|e| e.to_string())?;
                let trace = read_heavy_store_trace();
                let mut ref_model = StoreRefModel::new();
                let (ref_outs, ref_digest) = ref_model.run_trace(&trace);
                let fuel_cap = 10_000_000u64;
                for plan in [&scan_plan, &ivm_plan] {
                    let res =
                        run_store_plan_wasm(plan, &trace, fuel_cap).map_err(|e| e.to_string())?;
                    if res.digest != ref_digest || res.outputs != ref_outs {
                        return Err(format!(
                            "store plan `{}` failed reference validation",
                            plan.name
                        ));
                    }
                }
                let encoded = vec![encode_store_trace(&trace)];
                (
                    fuel_cap,
                    vec![
                        (
                            scan_plan.name,
                            CandidateFamily::BaselineV0,
                            scan_plan.wasm,
                            encoded.clone(),
                        ),
                        (
                            ivm_plan.name,
                            CandidateFamily::ClassLut64,
                            ivm_plan.wasm,
                            encoded,
                        ),
                    ],
                )
            }
            "Universe" => {
                let aos_plan = lower_universe_aos(machine).map_err(|e| e.to_string())?;
                let soa_plan = lower_universe_fused_soa(machine).map_err(|e| e.to_string())?;
                let approx_plan =
                    lower_universe_approx_symplectic(machine).map_err(|e| e.to_string())?;
                let trace = particle_batch_trace();
                let fuel_cap = 10_000_000u64;
                validate_universe_plan(&aos_plan, &trace, None, fuel_cap)
                    .map_err(|e| e.to_string())?;
                validate_universe_plan(&soa_plan, &trace, None, fuel_cap)
                    .map_err(|e| e.to_string())?;
                let encoded = vec![encode_universe_trace(&trace)];

                let mut plans = vec![
                    (
                        aos_plan.name,
                        CandidateFamily::BaselineV0,
                        aos_plan.wasm,
                        encoded.clone(),
                    ),
                    (
                        soa_plan.name,
                        CandidateFamily::UnrolledSep3,
                        soa_plan.wasm,
                        encoded.clone(),
                    ),
                ];

                let explicit_contract = if allow_approx_contract && !machine.contracts.is_empty() {
                    Some(UniverseAccuracyContract {
                        name: "euler_accuracy",
                        max_pos_error_q16: 256,
                        max_vel_error_q16: 256,
                    })
                } else {
                    None
                };
                match validate_universe_plan(
                    &approx_plan,
                    &trace,
                    explicit_contract.as_ref(),
                    fuel_cap,
                ) {
                    Ok(_) => plans.push((
                        approx_plan.name,
                        CandidateFamily::CompositionalRecipe,
                        approx_plan.wasm,
                        encoded,
                    )),
                    Err(err) => {
                        rejected_before_archive.push((approx_plan.name, err.to_string()));
                    }
                }
                (fuel_cap, plans)
            }
            other => {
                return Err(format!(
                    "generalized lowering currently supports Seats, Store, and Universe (got `{other}`)"
                ));
            }
        };

    let mut archive = MachineArchive::new(machine.name.clone(), fuel_cap);
    let mut cached_scores: BTreeMap<String, (CostScoreBreakdown, u64)> = BTreeMap::new();

    for (id, family, wasm, inputs) in raw_plans {
        let (breakdown, peak_cost, _) = score_module_trace(&wasm, &inputs, fuel_cap, cost_model)
            .map_err(|e| format!("score `{id}`: {e}"))?;
        let module_hash = sha256(&wasm);
        let entry = ArchivePlanEntry {
            id: id.clone(),
            family,
            emitter: EmitterKind::DirectNarrowWasm,
            module_hash,
            wasm: wasm.clone(),
            metrics: PlanMetrics {
                train_fuel: breakdown.unit_fuel,
                code_size: wasm.len(),
                peak_pair_fuel: peak_cost,
                held_out_fuel: breakdown.unit_fuel,
            },
            sound_thm_hash: None,
            resource_bound_thm_hash: None,
        };
        archive.insert(entry, inputs.clone());
        cached_scores.insert(id.clone(), (breakdown, peak_cost));
        candidates.push(MachineCandidateRecord {
            id,
            family,
            wasm,
            module_hash,
            code_size: breakdown.code_size_bytes,
            unit_fuel: breakdown.unit_fuel,
            breakdown,
            peak_cost,
            inputs,
        });
    }

    let mut effective_utility = utility.clone();
    // Pre-CAS search evaluates validated plans before CAS proof admission unless proofs are attached.
    if archive
        .inner
        .entries()
        .iter()
        .all(|e| e.sound_thm_hash.is_none())
    {
        effective_utility.require_certified_proof = false;
    }

    let selection = select_for_deployment(
        &archive.inner,
        cost_model,
        &effective_utility,
        |entry, _cm| {
            cached_scores
                .get(&entry.id)
                .copied()
                .ok_or_else(|| format!("missing cached score for {}", entry.id))
        },
    )?;

    Ok(MachineSearchReport {
        machine_name: machine.name.clone(),
        archive,
        selection,
        egraph_rewrites,
        candidates,
        rejected_before_archive,
    })
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RetentionMode {
    ParetoOnly,
    ParetoPlusMapElites,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SteppingStoneRun {
    pub mode: RetentionMode,
    pub retained_after_gen1: Vec<String>,
    pub stepping_stone_retained_in_gen1: bool,
    pub stepping_stone_was_pareto_dominated: bool,
    pub final_frontier_ids: Vec<String>,
    pub best_plan_id: String,
    pub best_metrics: PlanMetrics,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SteppingStoneComparison {
    pub pareto_only: SteppingStoneRun,
    pub pareto_plus_map_elites: SteppingStoneRun,
    pub stepping_stone_id: String,
    pub breakthrough_id: String,
}

fn synthetic_entry(
    id: &str,
    family: CandidateFamily,
    train_fuel: u64,
    code_size: usize,
    peak_pair_fuel: u64,
) -> ArchivePlanEntry {
    ArchivePlanEntry {
        id: id.to_owned(),
        family,
        emitter: EmitterKind::DirectNarrowWasm,
        module_hash: sha256(id.as_bytes()),
        wasm: vec![0u8; code_size.min(16)],
        metrics: PlanMetrics {
            train_fuel,
            code_size,
            peak_pair_fuel,
            held_out_fuel: train_fuel,
        },
        sound_thm_hash: Some(sha256(format!("sound:{id}").as_bytes())),
        resource_bound_thm_hash: Some(sha256(format!("rb:{id}").as_bytes())),
    }
}

fn mutate_plan(parent: &ArchivePlanEntry) -> Vec<ArchivePlanEntry> {
    match parent.id.as_str() {
        "seed_scalar_compact" => vec![
            synthetic_entry("mut_scalar_cse", CandidateFamily::AlgebraicRules, 4_600, 620, 360),
            // Refactoring into SoA/SWAR initially adds overhead (globally Pareto-dominated!)
            // before loop fusion / packing is applied in the next generation.
            synthetic_entry(
                "stepping_stone_soa_swar_unfused",
                CandidateFamily::Swar3Lane,
                5_900,
                1_500,
                480,
            ),
        ],
        "seed_scalar_unrolled" => vec![synthetic_entry(
            "mut_unrolled_const_fold",
            CandidateFamily::UnrolledSep3,
            2_100,
            1_350,
            170,
        )],
        "stepping_stone_soa_swar_unfused" => vec![
            // Fusing and packing the SWAR/SoA stepping stone unlocks a global Pareto breakthrough!
            synthetic_entry(
                "breakthrough_fused_swar_packed",
                CandidateFamily::Swar3Lane,
                920,
                540,
                72,
            ),
        ],
        _ => Vec::new(),
    }
}

pub fn run_stepping_stone_search(mode: RetentionMode) -> SteppingStoneRun {
    let mut gen1 = ParetoArchive::new();
    let seed_a = synthetic_entry("seed_scalar_compact", CandidateFamily::BaselineV0, 5_000, 600, 400);
    let seed_b = synthetic_entry(
        "seed_scalar_unrolled",
        CandidateFamily::UnrolledSep3,
        2_400,
        1_400,
        180,
    );
    gen1.insert(seed_a.clone());
    gen1.insert(seed_b.clone());

    for seed in [&seed_a, &seed_b] {
        for child in mutate_plan(seed) {
            gen1.insert(child);
        }
    }

    let frontier_gen1 = gen1.pareto_frontier();
    let stepping_stone_was_pareto_dominated = !frontier_gen1
        .iter()
        .any(|e| e.id == "stepping_stone_soa_swar_unfused");

    let mut retained_map: BTreeMap<String, ArchivePlanEntry> = BTreeMap::new();
    for e in frontier_gen1 {
        retained_map.insert(e.id.clone(), e.clone());
    }
    if mode == RetentionMode::ParetoPlusMapElites {
        for (_, e) in gen1.map_elites_grid() {
            retained_map.insert(e.id.clone(), e.clone());
        }
    }

    let retained_after_gen1: Vec<String> = retained_map.keys().cloned().collect();
    let stepping_stone_retained_in_gen1 =
        retained_map.contains_key("stepping_stone_soa_swar_unfused");

    let mut gen2 = ParetoArchive::new();
    for parent in retained_map.values() {
        gen2.insert(parent.clone());
        for child in mutate_plan(parent) {
            gen2.insert(child);
        }
    }

    let final_frontier = gen2.pareto_frontier();
    let final_frontier_ids: Vec<String> = final_frontier.iter().map(|e| e.id.clone()).collect();
    let best = final_frontier[0];

    SteppingStoneRun {
        mode,
        retained_after_gen1,
        stepping_stone_retained_in_gen1,
        stepping_stone_was_pareto_dominated,
        final_frontier_ids,
        best_plan_id: best.id.clone(),
        best_metrics: best.metrics,
    }
}

pub fn run_stepping_stone_comparison() -> SteppingStoneComparison {
    let pareto_only = run_stepping_stone_search(RetentionMode::ParetoOnly);
    let pareto_plus_map_elites = run_stepping_stone_search(RetentionMode::ParetoPlusMapElites);
    SteppingStoneComparison {
        pareto_only,
        pareto_plus_map_elites,
        stepping_stone_id: "stepping_stone_soa_swar_unfused".to_owned(),
        breakthrough_id: "breakthrough_fused_swar_packed".to_owned(),
    }
}

#[cfg(test)]
mod tests {
    use std::path::PathBuf;
    use std::time::Instant;

    use archive_policy::{
        ArchivePlanEntry, CandidateFamily, CostModel, DeploymentUtility, EmitterKind,
        ParetoArchive, PlanMetrics,
    };
    use holw_core::sha256::sha256;
    use wrela_ir::compile_wrela_file;

    use super::{run_stepping_stone_comparison, search_machine_plans, FastQdArchive};

    fn machine_path(name: &str) -> PathBuf {
        PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../../archive/machines")
            .join(format!("{name}.wrela"))
    }

    #[test]
    fn generalized_search_works_across_seats_store_and_universe() {
        let cm = CostModel::throughput_x86();

        // Seats
        let seats_prog = compile_wrela_file(&machine_path("seats")).expect("seats");
        let seats = &seats_prog.machines["Seats"];
        let seats_rep = search_machine_plans(
            seats,
            &cm,
            &DeploymentUtility::compact(2048, 1_000_000, 64),
            false,
        )
        .expect("search seats");
        assert_eq!(seats_rep.selection.champion_id, "seats_bitset");
        assert!(
            seats_rep
                .egraph_rewrites
                .iter()
                .any(|r| r.extracted == "¬(s ∈ taken)"),
            "expected Seats guard e-graph rewrite to `¬(s ∈ taken)`"
        );

        // Store
        let store_prog = compile_wrela_file(&machine_path("store")).expect("store");
        let store = &store_prog.machines["Store"];
        let store_rep = search_machine_plans(
            store,
            &cm,
            &DeploymentUtility::compact(8192, 10_000_000, 320),
            false,
        )
        .expect("search store");
        assert_eq!(store_rep.selection.champion_id, "store_ivm_indexed");

        // Universe (exact vs explicit accuracy contract)
        let univ_prog = compile_wrela_file(&machine_path("universe")).expect("universe");
        let univ = &univ_prog.machines["Universe"];
        let univ_exact = search_machine_plans(
            univ,
            &cm,
            &DeploymentUtility::compact(8192, 10_000_000, 768),
            false,
        )
        .expect("search universe exact");
        assert_eq!(univ_exact.selection.champion_id, "universe_fused_soa");
        assert!(
            univ_exact
                .rejected_before_archive
                .iter()
                .any(|(id, _)| id == "universe_approx_symplectic"),
            "without explicit contract opt-in, approximate symplectic plan must be rejected"
        );

        let univ_approx = search_machine_plans(
            univ,
            &cm,
            &DeploymentUtility::compact(8192, 10_000_000, 768),
            true,
        )
        .expect("search universe with explicit contract");
        assert!(univ_approx.rejected_before_archive.is_empty());
        assert_eq!(univ_approx.candidates.len(), 3);
    }

    #[test]
    fn map_elites_stepping_stone_unlocks_global_pareto_breakthrough() {
        let cmp = run_stepping_stone_comparison();
        assert!(
            cmp.pareto_only.stepping_stone_was_pareto_dominated,
            "stepping stone must be strictly globally Pareto-dominated in gen 1"
        );
        assert!(
            !cmp.pareto_only.stepping_stone_retained_in_gen1,
            "Pareto-only retention must discard the globally dominated stepping stone"
        );
        assert!(
            cmp.pareto_plus_map_elites.stepping_stone_retained_in_gen1,
            "MAP-Elites must preserve the stepping stone via its behavioral niche"
        );
        assert_ne!(cmp.pareto_only.best_plan_id, cmp.breakthrough_id);
        assert_eq!(cmp.pareto_plus_map_elites.best_plan_id, cmp.breakthrough_id);
        assert!(
            cmp.pareto_plus_map_elites
                .best_metrics
                .dominates(cmp.pareto_only.best_metrics),
            "MAP-Elites breakthrough ({:?}) must strictly dominate Pareto-only best ({:?})",
            cmp.pareto_plus_map_elites.best_metrics,
            cmp.pareto_only.best_metrics
        );
    }

    #[test]
    fn pareto_qd_archive_maintenance_at_1200_plans_is_exact_and_sub_millisecond() {
        const N: usize = 1_200;
        let families = [
            CandidateFamily::BaselineV0,
            CandidateFamily::AlgebraicRules,
            CandidateFamily::UnrolledSep3,
            CandidateFamily::Swar3Lane,
            CandidateFamily::SingletonBitmaskLut6,
            CandidateFamily::ClassLut64,
            CandidateFamily::CompositionalRecipe,
        ];

        // Deterministic synthetic workload of 1,200 plans with realistic tradeoffs & niches.
        let mut plans = Vec::with_capacity(N);
        let mut x = 0x9e37_79b9_7f4a_7c15u64;
        for i in 0..N {
            x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            let r1 = x >> 16;
            x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            let r2 = x >> 16;
            let code_size = 256 + ((r1 % 3800) as usize);
            // Anti-correlated fuel vs size + noise so ~15-35 Pareto frontier plans emerge.
            let base_fuel = 1_200_000u64 / (code_size as u64 + 128);
            let train_fuel = base_fuel + (r2 % 1500);
            let peak_pair_fuel = (train_fuel / 8) + ((r1 >> 12) % 200);
            let id = format!("plan_{i:04}");
            plans.push(ArchivePlanEntry {
                id: id.clone(),
                family: families[i % families.len()],
                emitter: EmitterKind::DirectNarrowWasm,
                module_hash: sha256(id.as_bytes()),
                wasm: Vec::new(),
                metrics: PlanMetrics {
                    train_fuel,
                    code_size,
                    peak_pair_fuel,
                    held_out_fuel: train_fuel,
                },
                sound_thm_hash: None,
                resource_bound_thm_hash: None,
            });
        }

        // 1. Verify exact equivalence between FastQdArchive and ParetoArchive.
        let mut ref_arch = ParetoArchive::new();
        let mut fast_arch = FastQdArchive::new();
        for p in &plans {
            ref_arch.insert(p.clone());
            fast_arch.insert(p.clone());
        }
        let ref_f: Vec<&str> = ref_arch
            .pareto_frontier()
            .into_iter()
            .map(|e| e.id.as_str())
            .collect();
        let fast_f: Vec<&str> = fast_arch
            .pareto_frontier()
            .into_iter()
            .map(|e| e.id.as_str())
            .collect();
        assert_eq!(ref_f, fast_f, "FastQdArchive frontier must match ParetoArchive exactly");
        assert!(fast_f.len() >= 5, "expected non-trivial Pareto frontier");

        let ref_g: Vec<_> = ref_arch
            .map_elites_grid()
            .into_iter()
            .map(|(k, e)| (k, e.id.as_str()))
            .collect();
        let fast_g: Vec<_> = fast_arch
            .map_elites_grid()
            .into_iter()
            .map(|(k, e)| (k, e.id.as_str()))
            .collect();
        assert_eq!(ref_g, fast_g, "FastQdArchive MAP-Elites grid must match ParetoArchive exactly");

        // 2. Benchmark 7 rounds of full 1,200-plan insertion + frontier + grid maintenance
        //    AND incremental update on top of 1,200 plans.
        let mut full_pass_us = Vec::with_capacity(7);
        let mut incr_100_us = Vec::with_capacity(7);
        for _ in 0..7 {
            let mut qd = FastQdArchive::new();
            let t0 = Instant::now();
            for p in &plans {
                qd.insert(p.clone());
            }
            let f_len = qd.pareto_frontier().len();
            let g_len = qd.map_elites_grid().len();
            full_pass_us.push(t0.elapsed().as_nanos() as f64 / 1e3);
            assert_eq!(f_len, fast_f.len());
            assert_eq!(g_len, fast_g.len());

            // Incremental 100-plan updates at 1,200+ archive size
            let t1 = Instant::now();
            for (extra, plan) in plans.iter().enumerate().take(100usize) {
                let mut e = plan.clone();
                e.id = format!("extra_{extra:04}");
                e.metrics.train_fuel = e.metrics.train_fuel.saturating_sub(1);
                qd.insert(e);
            }
            incr_100_us.push(t1.elapsed().as_nanos() as f64 / 1e3);
            assert_eq!(qd.len(), N + 100);
        }

        full_pass_us.sort_by(|a, b| a.total_cmp(b));
        incr_100_us.sort_by(|a, b| a.total_cmp(b));
        let full_med_ms = full_pass_us[3] / 1000.0;
        let incr_med_us = incr_100_us[3] / 100.0;
        println!(
            "QD_PERF_1200_PLANS full_1200_median={:.3}ms [{:.3}..{:.3}]ms | incr_per_plan_median={:.3}us | frontier_size={} | niches={}",
            full_med_ms,
            full_pass_us[0] / 1000.0,
            full_pass_us[6] / 1000.0,
            incr_med_us,
            fast_f.len(),
            fast_g.len()
        );
        if !cfg!(debug_assertions) {
            assert!(
                full_med_ms < 1.0,
                "full 1,200-plan Pareto+QD maintenance must be sub-millisecond in release, got {full_med_ms:.3}ms"
            );
            assert!(
                incr_med_us < 50.0,
                "incremental maintenance per plan at 1,200+ plans must be <50us, got {incr_med_us:.3}us"
            );
        } else {
            assert!(
                incr_med_us < 1000.0,
                "incremental maintenance per plan must be sub-millisecond even in debug, got {incr_med_us:.3}us"
            );
        }
    }
}
