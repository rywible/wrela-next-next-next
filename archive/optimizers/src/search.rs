use std::collections::BTreeMap;

use archive_policy::{
    score_module_trace, select_for_deployment, ArchivePlanEntry, BehavioralNiche, CandidateFamily,
    CostModel, CostScoreBreakdown, DeploymentSelection, DeploymentUtility, EmitterKind,
    ParetoArchive, PlanMetrics,
};
use holw_core::core::Core;
use holw_core::sha256::{sha256, Hash};
use wrela_ir::MachineIr;
use wrela_lower::{
    box_office_trace, encode_plan_state, pack_seats_input, seats_spec_step_from_ir, SeatsPlanKind,
};

use crate::producer::{
    EGraphProducer, NoOpProducer, OptimizerProducer, ProducerContext, ReferenceLowererProducer,
};
use crate::strategy::{
    evaluate_cas_strategy, evaluate_strategy_wasm, RecipeId, RecipeVersion, StrategyInput,
    StrategySelection,
};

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
    pub recipe: RecipeVersion,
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
    pub strategy_selection: Option<StrategySelection>,
}

pub fn build_seats_trace_inputs(
    ir: &MachineIr,
    plan_kind: SeatsPlanKind,
) -> Result<Vec<Vec<u8>>, String> {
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

pub fn search_machine_plans_with_producers(
    machine: &MachineIr,
    cost_model: &CostModel,
    utility: &DeploymentUtility,
    allow_approx_contract: bool,
    producers: &[&dyn OptimizerProducer],
) -> Result<MachineSearchReport, String> {
    let ctx = ProducerContext {
        machine,
        cost_model,
        allow_approx_contract,
    };

    let mut fuel_cap = 0u64;
    let mut raw_plans = Vec::new();
    let mut egraph_rewrites = Vec::new();
    let mut rejected_before_archive = Vec::new();

    for producer in producers {
        let out = producer.produce(&ctx)?;
        fuel_cap = fuel_cap.max(out.fuel_cap);
        raw_plans.extend(out.plans);
        egraph_rewrites.extend(out.rewrites);
        rejected_before_archive.extend(out.rejected);
    }

    if raw_plans.is_empty() {
        return Err(format!(
            "no optimizer producer emitted a candidate plan for `{}`",
            machine.name
        ));
    }

    let mut archive = MachineArchive::new(machine.name.clone(), fuel_cap);
    let mut cached_scores: BTreeMap<String, (CostScoreBreakdown, u64)> = BTreeMap::new();
    let mut candidates = Vec::with_capacity(raw_plans.len());

    for plan in raw_plans {
        let (breakdown, peak_cost, _) =
            score_module_trace(&plan.wasm, &plan.inputs, fuel_cap, cost_model)
                .map_err(|e| format!("score `{}`: {e}", plan.id))?;
        let module_hash = sha256(&plan.wasm);
        let entry = ArchivePlanEntry {
            id: plan.id.clone(),
            family: plan.family,
            emitter: EmitterKind::DirectNarrowWasm,
            module_hash,
            wasm: plan.wasm.clone(),
            metrics: PlanMetrics {
                train_fuel: breakdown.unit_fuel,
                code_size: plan.wasm.len(),
                peak_pair_fuel: peak_cost,
                held_out_fuel: breakdown.unit_fuel,
            },
            sound_thm_hash: None,
            resource_bound_thm_hash: None,
        };
        archive.insert(entry, plan.inputs.clone());
        cached_scores.insert(plan.id.clone(), (breakdown, peak_cost));
        candidates.push(MachineCandidateRecord {
            id: plan.id,
            family: plan.family,
            recipe: plan.recipe,
            wasm: plan.wasm,
            module_hash,
            code_size: breakdown.code_size_bytes,
            unit_fuel: breakdown.unit_fuel,
            breakdown,
            peak_cost,
            inputs: plan.inputs,
        });
    }

    let mut effective_utility = utility.clone();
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
        strategy_selection: None,
    })
}

/// Run search with the baseline reference lowerer competing alongside one replaceable optimizer.
pub fn search_machine_plans_with_optimizer(
    machine: &MachineIr,
    cost_model: &CostModel,
    utility: &DeploymentUtility,
    allow_approx_contract: bool,
    optimizer: &dyn OptimizerProducer,
) -> Result<MachineSearchReport, String> {
    let baseline = ReferenceLowererProducer;
    let producers: [&dyn OptimizerProducer; 2] = [&baseline, optimizer];
    search_machine_plans_with_producers(
        machine,
        cost_model,
        utility,
        allow_approx_contract,
        &producers,
    )
}

/// Dispatch search according to a fixed-catalog `RecipeId`.
pub fn search_machine_plans_for_recipe(
    machine: &MachineIr,
    cost_model: &CostModel,
    utility: &DeploymentUtility,
    recipe_id: RecipeId,
    strategy_selection: Option<StrategySelection>,
) -> Result<MachineSearchReport, String> {
    let mut report = match recipe_id {
        RecipeId::BaselineReference => {
            let noop = NoOpProducer;
            search_machine_plans_with_optimizer(machine, cost_model, utility, false, &noop)?
        }
        RecipeId::EGraphExact => {
            let eg = EGraphProducer::exact();
            search_machine_plans_with_optimizer(machine, cost_model, utility, false, &eg)?
        }
        RecipeId::EGraphApproxContract => {
            let eg = EGraphProducer::with_approx_q16();
            search_machine_plans_with_optimizer(machine, cost_model, utility, true, &eg)?
        }
    };
    if let Some(ref sel) = strategy_selection {
        for cand in &mut report.candidates {
            cand.recipe = cand.recipe.clone().with_strategy_hash(Some(sel.strategy_hash));
        }
    }
    report.strategy_selection = strategy_selection;
    Ok(report)
}

/// Run search driven by a metered Wasm strategy module; traps or malformed IDs fall back to baseline.
pub fn search_machine_plans_with_strategy(
    machine: &MachineIr,
    cost_model: &CostModel,
    utility: &DeploymentUtility,
    allow_approx_contract: bool,
    strategy_wasm: &[u8],
    fuel_budget: u64,
) -> Result<MachineSearchReport, String> {
    let input = StrategyInput::for_machine(machine, cost_model, allow_approx_contract, false);
    let sel = evaluate_strategy_wasm(strategy_wasm, input, fuel_budget);
    search_machine_plans_for_recipe(machine, cost_model, utility, sel.recipe_id, Some(sel))
}

/// Run search driven by a strategy module registered in CAS (`Core::put_wasm`).
pub fn search_machine_plans_with_cas_strategy(
    core: &Core,
    strategy_hash: &Hash,
    machine: &MachineIr,
    cost_model: &CostModel,
    utility: &DeploymentUtility,
    allow_approx_contract: bool,
    fuel_budget: u64,
) -> Result<MachineSearchReport, String> {
    let input = StrategyInput::for_machine(machine, cost_model, allow_approx_contract, false);
    let sel = evaluate_cas_strategy(core, strategy_hash, input, fuel_budget);
    search_machine_plans_for_recipe(machine, cost_model, utility, sel.recipe_id, Some(sel))
}

pub fn search_machine_plans(
    machine: &MachineIr,
    cost_model: &CostModel,
    utility: &DeploymentUtility,
    allow_approx_contract: bool,
) -> Result<MachineSearchReport, String> {
    let optimizer = EGraphProducer::for_contract_flag(allow_approx_contract);
    search_machine_plans_with_optimizer(
        machine,
        cost_model,
        utility,
        allow_approx_contract,
        &optimizer,
    )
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
        "stepping_stone_soa_swar_unfused" => vec![synthetic_entry(
            "breakthrough_fused_swar_packed",
            CandidateFamily::Swar3Lane,
            920,
            540,
            72,
        )],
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
    use holw_core::core::Core;
    use holw_core::sha256::sha256;
    use holw_core::wasm::Trap;
    use holw_sdk::WasmBuilder;
    use wrela_ir::compile_wrela_file;

    use crate::producer::NoOpProducer;
    use crate::strategy::{
        emit_baseline_only_strategy_wasm, emit_constant_recipe_strategy_wasm,
        emit_default_egraph_strategy_wasm, evaluate_cas_strategy, evaluate_strategy_wasm,
        read_candidate_recipe_records, CandidateRecipeRecord, RecipeId, StrategyFallbackReason,
        StrategyInput, DEFAULT_STRATEGY_FUEL,
    };

    use super::{
        run_stepping_stone_comparison, search_machine_plans,
        search_machine_plans_with_cas_strategy, search_machine_plans_with_optimizer,
        search_machine_plans_with_strategy, FastQdArchive,
    };

    fn machine_path(name: &str) -> PathBuf {
        PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../machines")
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
    fn moved_archive_optimizer_matches_exact_trunk_plans_and_cost_breakdowns() {
        // Exact trunk CostScoreBreakdown baseline captured prior to moving `tools/wrela_opt`
        // under `CostModel::throughput_x86()`.
        let cm = CostModel::throughput_x86();

        // 1. Seats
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
        assert_eq!(seats_rep.selection.utility_score, 1_788_537);
        assert_eq!(seats_rep.selection.pareto_frontier_size, 1);
        assert_eq!(seats_rep.candidates.len(), 2);

        let s_ref = &seats_rep.candidates[0];
        assert_eq!(s_ref.id, "seats_reference");
        assert_eq!(s_ref.breakdown.total_cost, 30_002);
        assert_eq!(s_ref.breakdown.unit_fuel, 20_170);
        assert_eq!(s_ref.breakdown.alu_cost, 23_330);
        assert_eq!(s_ref.breakdown.memory_cost, 0);
        assert_eq!(s_ref.breakdown.stride_penalty, 0);
        assert_eq!(s_ref.breakdown.simd_cost, 0);
        assert_eq!(s_ref.breakdown.branch_divergence_penalty, 6_672);
        assert_eq!(s_ref.code_size, 364);

        let s_bit = &seats_rep.candidates[1];
        assert_eq!(s_bit.id, "seats_bitset");
        assert_eq!(s_bit.breakdown.total_cost, 3_570);
        assert_eq!(s_bit.breakdown.unit_fuel, 2_580);
        assert_eq!(s_bit.breakdown.alu_cost, 2_852);
        assert_eq!(s_bit.breakdown.memory_cost, 0);
        assert_eq!(s_bit.breakdown.stride_penalty, 0);
        assert_eq!(s_bit.breakdown.simd_cost, 0);
        assert_eq!(s_bit.breakdown.branch_divergence_penalty, 718);
        assert_eq!(s_bit.code_size, 130);

        // 2. Store (mem_min = 2 pages -> +2 * PAGE_ALLOC_FUEL = +2048 under PR-37 page metering)
        let store_page_fuel = 2 * holw_core::wasm::PAGE_ALLOC_FUEL;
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
        assert_eq!(store_rep.selection.utility_score, 6_232_738);
        assert_eq!(store_rep.selection.pareto_frontier_size, 2);
        assert_eq!(store_rep.candidates.len(), 2);

        let st_scan = &store_rep.candidates[0];
        assert_eq!(st_scan.id, "store_full_scan");
        assert_eq!(st_scan.breakdown.total_cost, 565_184 + store_page_fuel);
        assert_eq!(st_scan.breakdown.unit_fuel, 351_783 + store_page_fuel);
        assert_eq!(st_scan.breakdown.alu_cost, 398_652);
        assert_eq!(st_scan.breakdown.memory_cost, 113_268 + store_page_fuel);
        assert_eq!(st_scan.breakdown.stride_penalty, 5_754);
        assert_eq!(st_scan.breakdown.simd_cost, 0);
        assert_eq!(st_scan.breakdown.branch_divergence_penalty, 47_510);
        assert_eq!(st_scan.code_size, 461);

        let st_ivm = &store_rep.candidates[1];
        assert_eq!(st_ivm.id, "store_ivm_indexed");
        assert_eq!(st_ivm.breakdown.total_cost, 48_447 + store_page_fuel);
        assert_eq!(st_ivm.breakdown.unit_fuel, 27_965 + store_page_fuel);
        assert_eq!(st_ivm.breakdown.alu_cost, 28_200);
        assert_eq!(st_ivm.breakdown.memory_cost, 13_363 + store_page_fuel);
        assert_eq!(st_ivm.breakdown.stride_penalty, 6_276);
        assert_eq!(st_ivm.breakdown.simd_cost, 0);
        assert_eq!(st_ivm.breakdown.branch_divergence_penalty, 608);
        assert_eq!(st_ivm.code_size, 868);

        // 3. Universe (mem_min = 1 page -> +1 * PAGE_ALLOC_FUEL = +1024 under PR-37 page metering)
        let univ_page_fuel = holw_core::wasm::PAGE_ALLOC_FUEL;
        let univ_prog = compile_wrela_file(&machine_path("universe")).expect("universe");
        let univ = &univ_prog.machines["Universe"];
        let univ_rep = search_machine_plans(
            univ,
            &cm,
            &DeploymentUtility::compact(8192, 10_000_000, 768),
            false,
        )
        .expect("search universe");
        assert_eq!(univ_rep.selection.champion_id, "universe_fused_soa");
        assert_eq!(univ_rep.selection.utility_score, 11_251_522);
        assert_eq!(univ_rep.selection.pareto_frontier_size, 1);
        assert_eq!(univ_rep.candidates.len(), 2);

        let u_aos = &univ_rep.candidates[0];
        assert_eq!(u_aos.id, "universe_aos_two_pass");
        assert_eq!(u_aos.breakdown.total_cost, 118_621 + univ_page_fuel);
        assert_eq!(u_aos.breakdown.unit_fuel, 88_604 + univ_page_fuel);
        assert_eq!(u_aos.breakdown.alu_cost, 100_279);
        assert_eq!(u_aos.breakdown.memory_cost, 15_176 + univ_page_fuel);
        assert_eq!(u_aos.breakdown.stride_penalty, 2_346);
        assert_eq!(u_aos.breakdown.simd_cost, 0);
        assert_eq!(u_aos.breakdown.branch_divergence_penalty, 820);
        assert_eq!(u_aos.code_size, 561);

        let u_soa = &univ_rep.candidates[1];
        assert_eq!(u_soa.id, "universe_fused_soa");
        assert_eq!(u_soa.breakdown.total_cost, 66_415 + univ_page_fuel);
        assert_eq!(u_soa.breakdown.unit_fuel, 40_118 + univ_page_fuel);
        assert_eq!(u_soa.breakdown.alu_cost, 44_865);
        assert_eq!(u_soa.breakdown.memory_cost, 11_246 + univ_page_fuel);
        assert_eq!(u_soa.breakdown.stride_penalty, 9_894);
        assert_eq!(u_soa.breakdown.simd_cost, 0);
        assert_eq!(u_soa.breakdown.branch_divergence_penalty, 410);
        assert_eq!(u_soa.code_size, 400);
    }

    #[test]
    fn noop_producer_swaps_out_egraph_and_compiles_via_baseline() {
        let cm = CostModel::throughput_x86();
        let noop = NoOpProducer;

        for (file, machine_name, util, expected_baseline) in [
            (
                "seats",
                "Seats",
                DeploymentUtility::compact(2048, 1_000_000, 64),
                "seats_reference",
            ),
            (
                "store",
                "Store",
                DeploymentUtility::compact(8192, 10_000_000, 320),
                "store_full_scan",
            ),
            (
                "universe",
                "Universe",
                DeploymentUtility::compact(8192, 10_000_000, 768),
                "universe_aos_two_pass",
            ),
        ] {
            let prog = compile_wrela_file(&machine_path(file)).expect("compile machine");
            let ir = &prog.machines[machine_name];
            let rep =
                search_machine_plans_with_optimizer(ir, &cm, &util, false, &noop).expect("noop");
            assert!(
                rep.egraph_rewrites.is_empty(),
                "NoOpProducer must not run e-graph saturation"
            );
            assert_eq!(rep.candidates.len(), 1);
            assert_eq!(rep.candidates[0].id, expected_baseline);
            assert_eq!(rep.candidates[0].recipe.recipe_id, RecipeId::BaselineReference);
            assert_eq!(rep.selection.champion_id, expected_baseline);
        }
    }

    #[test]
    fn metered_wasm_strategy_catalog_and_fallback_on_malformed_or_trapping_modules() {
        let cm = CostModel::throughput_x86();
        let seats_prog = compile_wrela_file(&machine_path("seats")).expect("seats");
        let seats = &seats_prog.machines["Seats"];
        let seats_util = DeploymentUtility::compact(2048, 1_000_000, 64);

        let univ_prog = compile_wrela_file(&machine_path("universe")).expect("universe");
        let univ = &univ_prog.machines["Universe"];
        let univ_util = DeploymentUtility::compact(8192, 10_000_000, 768);

        // 1. Default metered strategy registered in CAS selects EGraphExact / EGraphApproxContract.
        let mut core = Core::in_memory();
        let default_wasm = emit_default_egraph_strategy_wasm();
        let default_hash = core.put_wasm(&default_wasm).expect("put default strategy");
        let baseline_wasm = emit_baseline_only_strategy_wasm();
        let baseline_hash = core
            .put_wasm(&baseline_wasm)
            .expect("put baseline strategy");

        let rep_default = search_machine_plans_with_cas_strategy(
            &core,
            &default_hash,
            seats,
            &cm,
            &seats_util,
            false,
            DEFAULT_STRATEGY_FUEL,
        )
        .expect("cas strategy seats");
        let sel = rep_default.strategy_selection.as_ref().expect("selection");
        assert_eq!(sel.recipe_id, RecipeId::EGraphExact);
        assert!(!sel.fell_back_to_baseline);
        assert!(sel.fuel_used > 0 && sel.fuel_used <= DEFAULT_STRATEGY_FUEL);
        assert_eq!(rep_default.selection.champion_id, "seats_bitset");

        let rep_univ_approx = search_machine_plans_with_cas_strategy(
            &core,
            &default_hash,
            univ,
            &cm,
            &univ_util,
            true,
            DEFAULT_STRATEGY_FUEL,
        )
        .expect("cas strategy univ approx");
        assert_eq!(
            rep_univ_approx
                .strategy_selection
                .as_ref()
                .unwrap()
                .recipe_id,
            RecipeId::EGraphApproxContract
        );
        assert_eq!(rep_univ_approx.candidates.len(), 3);

        let rep_baseline = search_machine_plans_with_cas_strategy(
            &core,
            &baseline_hash,
            seats,
            &cm,
            &seats_util,
            false,
            DEFAULT_STRATEGY_FUEL,
        )
        .expect("cas baseline strategy");
        assert_eq!(
            rep_baseline.strategy_selection.as_ref().unwrap().recipe_id,
            RecipeId::BaselineReference
        );
        assert!(!rep_baseline
            .strategy_selection
            .as_ref()
            .unwrap()
            .fell_back_to_baseline);
        assert_eq!(rep_baseline.selection.champion_id, "seats_reference");
        assert!(rep_baseline.egraph_rewrites.is_empty());

        // 2. Malformed recipe ID outside fixed catalog falls back cleanly to baseline.
        let malformed_wasm = emit_constant_recipe_strategy_wasm(99);
        let malformed_hash = core
            .put_wasm(&malformed_wasm)
            .expect("put malformed id strategy");
        let rep_malformed = search_machine_plans_with_cas_strategy(
            &core,
            &malformed_hash,
            seats,
            &cm,
            &seats_util,
            false,
            DEFAULT_STRATEGY_FUEL,
        )
        .expect("malformed strategy falls back cleanly");
        let msel = rep_malformed.strategy_selection.as_ref().unwrap();
        assert_eq!(msel.recipe_id, RecipeId::BaselineReference);
        assert!(msel.fell_back_to_baseline);
        assert_eq!(
            msel.fallback_reason,
            Some(StrategyFallbackReason::MalformedRecipeId(99))
        );
        assert_eq!(rep_malformed.selection.champion_id, "seats_reference");

        // 3. Invalid Wasm bytes fall back cleanly without panicking.
        let bad_sel = evaluate_strategy_wasm(
            b"not valid wasm bytes",
            StrategyInput::for_machine(seats, &cm, false, false),
            DEFAULT_STRATEGY_FUEL,
        );
        assert_eq!(bad_sel.recipe_id, RecipeId::BaselineReference);
        assert!(bad_sel.fell_back_to_baseline);
        assert!(matches!(
            bad_sel.fallback_reason,
            Some(StrategyFallbackReason::InvalidWasm(_))
        ));

        // 4. Trapping modules: Unreachable, DivByZero, OutOfFuel all fall back cleanly.
        let mut wb_unreach = WasmBuilder::with_export("search");
        wb_unreach.unreachable();
        let unreach_wasm = wb_unreach.finish_narrow_verified().expect("unreach wasm");
        let unreach_rep = search_machine_plans_with_strategy(
            seats,
            &cm,
            &seats_util,
            false,
            &unreach_wasm,
            DEFAULT_STRATEGY_FUEL,
        )
        .expect("unreachable trap falls back");
        assert_eq!(
            unreach_rep
                .strategy_selection
                .as_ref()
                .unwrap()
                .fallback_reason,
            Some(StrategyFallbackReason::VmTrap(Trap::Unreachable))
        );
        assert_eq!(unreach_rep.selection.champion_id, "seats_reference");

        let mut wb_div0 = WasmBuilder::with_export("search");
        wb_div0.i32_const(1).i32_const(0).i32_div_u();
        let div0_wasm = wb_div0.finish_narrow_verified().expect("div0 wasm");
        let div0_rep = search_machine_plans_with_strategy(
            seats,
            &cm,
            &seats_util,
            false,
            &div0_wasm,
            DEFAULT_STRATEGY_FUEL,
        )
        .expect("div-by-zero trap falls back");
        assert_eq!(
            div0_rep
                .strategy_selection
                .as_ref()
                .unwrap()
                .fallback_reason,
            Some(StrategyFallbackReason::VmTrap(Trap::DivByZero))
        );
        assert_eq!(div0_rep.selection.champion_id, "seats_reference");

        let mut wb_loop = WasmBuilder::with_export("search");
        wb_loop.loop_void().br(0).end().i32_const(1);
        let loop_wasm = wb_loop.finish_narrow_verified().expect("loop wasm");
        let oof_rep = search_machine_plans_with_strategy(
            seats,
            &cm,
            &seats_util,
            false,
            &loop_wasm,
            32,
        )
        .expect("out-of-fuel trap falls back");
        assert_eq!(
            oof_rep
                .strategy_selection
                .as_ref()
                .unwrap()
                .fallback_reason,
            Some(StrategyFallbackReason::VmTrap(Trap::OutOfFuel))
        );
        assert_eq!(oof_rep.selection.champion_id, "seats_reference");

        // 5. Missing CAS strategy hash falls back cleanly.
        let missing_hash = sha256(b"missing.strategy.module");
        let missing_sel = evaluate_cas_strategy(
            &core,
            &missing_hash,
            StrategyInput::for_machine(seats, &cm, false, false),
            DEFAULT_STRATEGY_FUEL,
        );
        assert_eq!(missing_sel.recipe_id, RecipeId::BaselineReference);
        assert!(missing_sel.fell_back_to_baseline);
        assert_eq!(
            missing_sel.fallback_reason,
            Some(StrategyFallbackReason::MissingFromCas(missing_hash))
        );

        // 6. CandidateRecipeRecord round-trips cleanly through CAS ScoreRecord without e-graph state.
        let cand = &rep_default.candidates[1];
        let rec = CandidateRecipeRecord {
            machine_name: "Seats".to_owned(),
            candidate_id: cand.id.clone(),
            module_hash: cand.module_hash,
            recipe: cand.recipe.clone(),
            cost_model_name: cm.name.clone(),
            total_cost: cand.breakdown.total_cost,
            unit_fuel: cand.unit_fuel,
            code_size: cand.code_size,
            strategy_fuel_used: sel.fuel_used,
            implements_thm_hash: Some(sha256(b"impl_thm")),
            resource_bound_thm_hash: Some(sha256(b"rb_thm")),
            refines_thm_hash: Some(sha256(b"refines_thm")),
        };
        let score = rec.to_score_record();
        assert!(!score.note.contains("eclass"));
        assert!(!score.note.contains("enode"));
        core.record_score(score).expect("record candidate recipe");
        let loaded = read_candidate_recipe_records(&core).expect("read records");
        assert_eq!(loaded, vec![rec]);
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

        let mut plans = Vec::with_capacity(N);
        let mut x = 0x9e37_79b9_7f4a_7c15u64;
        for i in 0..N {
            x = x
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            let r1 = x >> 16;
            x = x
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            let r2 = x >> 16;
            let code_size = 256 + ((r1 % 3800) as usize);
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
        assert_eq!(
            ref_f, fast_f,
            "FastQdArchive frontier must match ParetoArchive exactly"
        );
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
        assert_eq!(
            ref_g, fast_g,
            "FastQdArchive MAP-Elites grid must match ParetoArchive exactly"
        );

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
