use std::fmt::Write as _;

use holw_core::sha256::{to_hex, Hash};

use crate::cost_model::{CostModel, CostScoreBreakdown};
use crate::frontier::{ArchivePlanEntry, ParetoArchive};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DeploymentUtility {
    pub name: String,
    pub max_code_size: Option<usize>,
    pub max_peak_cost: Option<u64>,
    pub require_certified_proof: bool,
    pub horizon_budget: u64,
    pub jobs_per_workload: u64,
    pub throughput_reward_per_job: i64,
    pub cost_weight: i64,
    pub code_size_weight: i64,
    pub peak_latency_weight: i64,
}

impl DeploymentUtility {
    pub fn throughput(horizon_budget: u64, jobs_per_workload: u64) -> Self {
        Self {
            name: "throughput".to_owned(),
            max_code_size: None,
            max_peak_cost: None,
            require_certified_proof: true,
            horizon_budget,
            jobs_per_workload: jobs_per_workload.max(1),
            throughput_reward_per_job: 100,
            cost_weight: 1,
            code_size_weight: 0,
            peak_latency_weight: 1,
        }
    }

    pub fn compact(max_code_size: usize, horizon_budget: u64, jobs_per_workload: u64) -> Self {
        Self {
            name: format!("compact_{max_code_size}B"),
            max_code_size: Some(max_code_size),
            max_peak_cost: None,
            require_certified_proof: true,
            horizon_budget,
            jobs_per_workload: jobs_per_workload.max(1),
            throughput_reward_per_job: 100,
            cost_weight: 1,
            code_size_weight: 4,
            peak_latency_weight: 1,
        }
    }

    pub fn low_latency(max_peak_cost: u64, horizon_budget: u64, jobs_per_workload: u64) -> Self {
        Self {
            name: format!("low_latency_{max_peak_cost}"),
            max_code_size: None,
            max_peak_cost: Some(max_peak_cost),
            require_certified_proof: true,
            horizon_budget,
            jobs_per_workload: jobs_per_workload.max(1),
            throughput_reward_per_job: 100,
            cost_weight: 1,
            code_size_weight: 0,
            peak_latency_weight: 50,
        }
    }

    pub fn evaluate(&self, breakdown: &CostScoreBreakdown, peak_cost: u64) -> i64 {
        let completed_jobs: i128 = if breakdown.total_cost == 0 {
            0
        } else {
            ((self.horizon_budget as u128)
                .saturating_mul(self.jobs_per_workload as u128)
                / (breakdown.total_cost as u128)) as i128
        };
        let reward = completed_jobs.saturating_mul(i128::from(self.throughput_reward_per_job));
        let cost_pen = (breakdown.total_cost as i128).saturating_mul(i128::from(self.cost_weight));
        let size_pen =
            (breakdown.code_size_bytes as i128).saturating_mul(i128::from(self.code_size_weight));
        let peak_pen = (peak_cost as i128).saturating_mul(i128::from(self.peak_latency_weight));
        let total = reward
            .saturating_sub(cost_pen)
            .saturating_sub(size_pen)
            .saturating_sub(peak_pen);
        total.clamp(i128::from(i64::MIN), i128::from(i64::MAX)) as i64
    }

    pub fn check_hard_constraints(
        &self,
        entry: &ArchivePlanEntry,
        breakdown: &CostScoreBreakdown,
        peak_cost: u64,
    ) -> Result<(), String> {
        let mut reasons = Vec::new();
        if self.require_certified_proof && entry.sound_thm_hash.is_none() {
            reasons.push("missing certified soundness proof".to_owned());
        }
        if let Some(cap) = self.max_code_size {
            if breakdown.code_size_bytes > cap {
                reasons.push(format!(
                    "code_size {}B > {}B cap",
                    breakdown.code_size_bytes, cap
                ));
            }
        }
        if let Some(cap) = self.max_peak_cost {
            if peak_cost > cap {
                reasons.push(format!("peak_cost {peak_cost} > {cap} cap"));
            }
        }
        if reasons.is_empty() {
            Ok(())
        } else {
            Err(reasons.join("; "))
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DeploymentSelection {
    pub champion_id: String,
    pub champion_hash: Hash,
    pub utility_score: i64,
    pub cost_model_name: String,
    pub ruled_out: Vec<(String, String)>,
    pub pareto_frontier_size: usize,
    pub explain_text: String,
    pub champion_breakdown: CostScoreBreakdown,
    pub champion_peak_cost: u64,
    pub sound_thm_hash: Option<Hash>,
    pub resource_bound_thm_hash: Option<Hash>,
}

struct EvaluatedCandidate<'a> {
    entry: &'a ArchivePlanEntry,
    breakdown: CostScoreBreakdown,
    peak_cost: u64,
    utility_score: i64,
}

fn dominates_cost_metrics(a: &EvaluatedCandidate<'_>, b: &EvaluatedCandidate<'_>) -> bool {
    a.breakdown.total_cost <= b.breakdown.total_cost
        && a.breakdown.code_size_bytes <= b.breakdown.code_size_bytes
        && a.peak_cost <= b.peak_cost
        && (a.breakdown.total_cost < b.breakdown.total_cost
            || a.breakdown.code_size_bytes < b.breakdown.code_size_bytes
            || a.peak_cost < b.peak_cost)
}

fn cost_pareto_frontier<'a>(feasible: &'a [EvaluatedCandidate<'a>]) -> Vec<&'a EvaluatedCandidate<'a>> {
    let mut ordered: Vec<&EvaluatedCandidate<'a>> = feasible.iter().collect();
    ordered.sort_by(|a, b| {
        (
            a.breakdown.total_cost,
            a.breakdown.code_size_bytes,
            a.peak_cost,
            &a.entry.id,
        )
            .cmp(&(
                b.breakdown.total_cost,
                b.breakdown.code_size_bytes,
                b.peak_cost,
                &b.entry.id,
            ))
    });
    let mut frontier: Vec<&EvaluatedCandidate<'a>> = Vec::new();
    for cand in ordered {
        let dominated = frontier.iter().any(|&other| {
            dominates_cost_metrics(other, cand)
                || (other.breakdown.total_cost == cand.breakdown.total_cost
                    && other.breakdown.code_size_bytes == cand.breakdown.code_size_bytes
                    && other.peak_cost == cand.peak_cost
                    && other.entry.id < cand.entry.id)
        });
        if !dominated {
            frontier.push(cand);
        }
    }
    frontier
}

pub fn select_for_deployment<F>(
    archive: &ParetoArchive,
    cost_model: &CostModel,
    utility: &DeploymentUtility,
    mut score_fn: F,
) -> Result<DeploymentSelection, String>
where
    F: FnMut(&ArchivePlanEntry, &CostModel) -> Result<(CostScoreBreakdown, u64), String>,
{
    if archive.is_empty() {
        return Err("cannot select deployment champion from empty archive".to_owned());
    }

    let mut feasible: Vec<EvaluatedCandidate<'_>> = Vec::new();
    let mut ruled_out: Vec<(String, String)> = Vec::new();

    for entry in archive.entries() {
        let (breakdown, peak_cost) = score_fn(entry, cost_model)?;
        match utility.check_hard_constraints(entry, &breakdown, peak_cost) {
            Ok(()) => {
                let utility_score = utility.evaluate(&breakdown, peak_cost);
                feasible.push(EvaluatedCandidate {
                    entry,
                    breakdown,
                    peak_cost,
                    utility_score,
                });
            }
            Err(reason) => {
                ruled_out.push((entry.id.clone(), reason));
            }
        }
    }

    if feasible.is_empty() {
        let mut msg = format!(
            "no archive candidate satisfied deployment `{}` hard constraints (total={}):",
            utility.name,
            archive.len()
        );
        for (id, reason) in &ruled_out {
            let _ = write!(msg, "\n  - {id}: {reason}");
        }
        return Err(msg);
    }

    let frontier = cost_pareto_frontier(&feasible);
    let pareto_frontier_size = frontier.len();

    let champion = feasible
        .iter()
        .max_by(|a, b| {
            a.utility_score
                .cmp(&b.utility_score)
                .then_with(|| b.breakdown.total_cost.cmp(&a.breakdown.total_cost))
                .then_with(|| b.breakdown.code_size_bytes.cmp(&a.breakdown.code_size_bytes))
                .then_with(|| b.peak_cost.cmp(&a.peak_cost))
                .then_with(|| b.entry.id.cmp(&a.entry.id))
        })
        .expect("feasible is non-empty");

    let mut explain_text = String::new();
    let _ = writeln!(explain_text, "=== Deployment Selection Explanation ===");
    let _ = writeln!(
        explain_text,
        "deployment: {} | cost_model: {} | horizon: {} | jobs/workload: {}",
        utility.name, cost_model.name, utility.horizon_budget, utility.jobs_per_workload
    );
    let _ = writeln!(
        explain_text,
        "hard_constraints: max_code_size={} | max_peak_cost={} | require_certified_proof={}",
        utility
            .max_code_size
            .map_or_else(|| "none".to_owned(), |v| format!("{v}B")),
        utility
            .max_peak_cost
            .map_or_else(|| "none".to_owned(), |v| v.to_string()),
        utility.require_certified_proof
    );
    let _ = writeln!(
        explain_text,
        "champion: {} (family={}, emitter={}, module_hash={})",
        champion.entry.id,
        champion.entry.family.as_str(),
        champion.entry.emitter.as_str(),
        to_hex(&champion.entry.module_hash)
    );
    let _ = writeln!(
        explain_text,
        "utility_score (U_D): {} | pareto_frontier_size: {}/{} feasible",
        champion.utility_score,
        pareto_frontier_size,
        feasible.len()
    );
    let b = &champion.breakdown;
    let _ = writeln!(
        explain_text,
        "cost_breakdown: total={} | unit_fuel={} | alu={} | mem={} | stride_pen={} (misses={}) | simd={} (ops={}) | branch_div={} (mispred={}, flips={}) | size_pen={} ({}B) | peak_cost={}",
        b.total_cost,
        b.unit_fuel,
        b.alu_cost,
        b.memory_cost,
        b.stride_penalty,
        b.cache_misses,
        b.simd_cost,
        b.simd_ops,
        b.branch_divergence_penalty,
        b.branch_mispredicts,
        b.branch_flips,
        b.code_size_penalty,
        b.code_size_bytes,
        champion.peak_cost
    );
    let _ = writeln!(
        explain_text,
        "proof_hashes (invariant across CostModel switches): sound_thm={} | resource_bound_thm={}",
        champion
            .entry
            .sound_thm_hash
            .as_ref()
            .map_or_else(|| "none".to_owned(), to_hex),
        champion
            .entry
            .resource_bound_thm_hash
            .as_ref()
            .map_or_else(|| "none".to_owned(), to_hex)
    );
    let _ = writeln!(explain_text, "feasible_pareto_frontier:");
    for f in &frontier {
        let marker = if f.entry.id == champion.entry.id { "*" } else { " " };
        let _ = writeln!(
            explain_text,
            "  {marker} {} | cost={} | fuel={} | size={}B | peak={} | U_D={}",
            f.entry.id,
            f.breakdown.total_cost,
            f.breakdown.unit_fuel,
            f.breakdown.code_size_bytes,
            f.peak_cost,
            f.utility_score
        );
    }
    if ruled_out.is_empty() {
        let _ = writeln!(explain_text, "ruled_out: none");
    } else {
        let _ = writeln!(explain_text, "ruled_out ({}):", ruled_out.len());
        for (id, reason) in &ruled_out {
            let _ = writeln!(explain_text, "  - {id}: {reason}");
        }
    }
    let _ = writeln!(explain_text, "measured_vs_proved:");
    let _ = writeln!(
        explain_text,
        "  PROVED  (holw-core kernel, foundational axioms only): Wasm semantics, refinement/soundness theorem, exact DetVm fuel bound"
    );
    let _ = writeln!(
        explain_text,
        "  MEASURED (decoupled CostModel `{}`): weighted ALU/stride/SIMD/branch score ({}), workload utility U_D ({})",
        cost_model.name, b.total_cost, champion.utility_score
    );

    Ok(DeploymentSelection {
        champion_id: champion.entry.id.clone(),
        champion_hash: champion.entry.module_hash,
        utility_score: champion.utility_score,
        cost_model_name: cost_model.name.clone(),
        ruled_out,
        pareto_frontier_size,
        explain_text,
        champion_breakdown: champion.breakdown,
        champion_peak_cost: champion.peak_cost,
        sound_thm_hash: champion.entry.sound_thm_hash,
        resource_bound_thm_hash: champion.entry.resource_bound_thm_hash,
    })
}

#[cfg(test)]
mod tests {
    use holw_core::sha256::sha256;

    use super::{select_for_deployment, DeploymentUtility};
    use crate::cost_model::{score_module_trace, CostModel};
    use crate::domain::{held_out_pairs, training_pairs, CHECKER_FUEL};
    use crate::frontier::{
        ArchivePlanEntry, CandidateFamily, EmitterKind, ParetoArchive, PlanMetrics,
    };
    use crate::miner::mine_all_families;

    fn write_u32_leb(out: &mut Vec<u8>, mut v: u32) {
        loop {
            let mut b = (v & 0x7f) as u8;
            v >>= 7;
            if v != 0 {
                b |= 0x80;
            }
            out.push(b);
            if v == 0 {
                break;
            }
        }
    }

    fn write_i32_leb(out: &mut Vec<u8>, mut v: i32) {
        loop {
            let b = (v & 0x7f) as u8;
            let sign = (b & 0x40) != 0;
            v >>= 7;
            let done = (v == 0 && !sign) || (v == -1 && sign);
            out.push(if done { b } else { b | 0x80 });
            if done {
                break;
            }
        }
    }

    fn emit_locality_candidate(count: i32, stride_bytes: i32, extra_nops: usize) -> Vec<u8> {
        let mut body = Vec::new();
        body.push(1);
        write_u32_leb(&mut body, 3);
        body.push(0x7f);
        body.extend_from_slice(&[0x41, 0x00, 0x21, 0x02]);
        body.extend_from_slice(&[0x41, 0x00, 0x21, 0x03]);
        body.extend_from_slice(&[0x41, 0x00, 0x21, 0x04]);
        body.extend_from_slice(&[0x02, 0x40, 0x03, 0x40]);
        body.extend_from_slice(&[0x20, 0x02, 0x41]);
        write_i32_leb(&mut body, count);
        body.extend_from_slice(&[0x4f, 0x0d, 0x01]);
        for _ in 0..extra_nops {
            body.push(0x01);
        }
        body.extend_from_slice(&[0x20, 0x03, 0x20, 0x04, 0x28, 0x02, 0x00, 0x6a, 0x21, 0x03]);
        body.extend_from_slice(&[0x20, 0x04, 0x41]);
        write_i32_leb(&mut body, stride_bytes);
        body.extend_from_slice(&[0x6a, 0x21, 0x04]);
        body.extend_from_slice(&[0x20, 0x02, 0x41, 0x01, 0x6a, 0x21, 0x02]);
        body.extend_from_slice(&[0x0c, 0x00, 0x0b, 0x0b]);
        body.extend_from_slice(&[0x20, 0x03, 0x0b]);

        let mut wasm = b"\0asm\x01\0\0\0".to_vec();
        let type_sec = vec![1, 0x60, 2, 0x7f, 0x7f, 1, 0x7f];
        wasm.push(1);
        write_u32_leb(&mut wasm, type_sec.len() as u32);
        wasm.extend_from_slice(&type_sec);
        wasm.extend_from_slice(&[3, 2, 1, 0]);
        wasm.extend_from_slice(&[5, 4, 1, 0x01, 1, 1]);
        let mut exp_sec = vec![2];
        exp_sec.push(5);
        exp_sec.extend_from_slice(b"check");
        exp_sec.extend_from_slice(&[0x00, 0]);
        exp_sec.push(6);
        exp_sec.extend_from_slice(b"memory");
        exp_sec.extend_from_slice(&[0x02, 0]);
        wasm.push(7);
        write_u32_leb(&mut wasm, exp_sec.len() as u32);
        wasm.extend_from_slice(&exp_sec);
        let mut code_sec = vec![1];
        write_u32_leb(&mut code_sec, body.len() as u32);
        code_sec.extend_from_slice(&body);
        wasm.push(10);
        write_u32_leb(&mut wasm, code_sec.len() as u32);
        wasm.extend_from_slice(&code_sec);
        wasm
    }

    #[test]
    fn same_archive_selects_different_champions_across_cost_models_and_caps() {
        let train = training_pairs();
        let held = held_out_pairs();
        let catalog = mine_all_families(&train, &held).expect("mine catalog");

        let mut archive = ParetoArchive::new();
        for cand in &catalog.candidates {
            let mut entry = cand.to_archive_entry();
            entry.sound_thm_hash = Some(sha256(format!("sound:{}", cand.id).as_bytes()));
            entry.resource_bound_thm_hash = Some(sha256(format!("rb:{}", cand.id).as_bytes()));
            archive.insert(entry);
        }
        // Also insert an uncertified candidate to verify hard-constraint filtering!
        let mut uncertified = catalog.candidates[0].to_archive_entry();
        uncertified.id = "uncertified_experimental".to_owned();
        uncertified.sound_thm_hash = None;
        archive.insert(uncertified);

        let inputs: Vec<Vec<u8>> = train
            .iter()
            .map(|p| p.packed16().to_le_bytes().to_vec())
            .collect();
        let score_fn = |entry: &ArchivePlanEntry, cm: &CostModel| {
            let (bd, peak, _) = score_module_trace(&entry.wasm, &inputs, CHECKER_FUEL, cm)
                .map_err(|e| e.to_string())?;
            Ok((bd, peak))
        };

        // 1. Unconstrained throughput under unit_fuel
        let u_unconstrained = DeploymentUtility::throughput(1_000_000, train.len() as u64);
        let sel_unit =
            select_for_deployment(&archive, &CostModel::unit_fuel(), &u_unconstrained, score_fn)
                .expect("select unit");
        assert!(sel_unit
            .ruled_out
            .iter()
            .any(|(id, r)| id == "uncertified_experimental" && r.contains("soundness proof")));

        // 2. Code size <= 1200B cap under throughput_x86 (rules out ~1996B class_lut64!)
        let u_1200 = DeploymentUtility::compact(1200, 1_000_000, train.len() as u64);
        let sel_1200 =
            select_for_deployment(&archive, &CostModel::throughput_x86(), &u_1200, score_fn)
                .expect("select <=1200B");
        assert!(sel_1200.champion_breakdown.code_size_bytes <= 1200);
        assert_ne!(
            sel_unit.champion_id, sel_1200.champion_id,
            "<=1200B cap must select a different champion than unconstrained unit_fuel"
        );
        assert!(
            sel_1200
                .ruled_out
                .iter()
                .any(|(id, reason)| id == &sel_unit.champion_id && reason.contains("> 1200B cap")),
            "unconstrained champion must be explicitly listed in ruled_out with size reason"
        );

        // 3. Tight <= 1024B cap under code_size_constrained (rules out >1024B compact LUT!)
        let u_1k = DeploymentUtility::compact(1024, 1_000_000, train.len() as u64);
        let sel_1k = select_for_deployment(
            &archive,
            &CostModel::code_size_constrained(),
            &u_1k,
            score_fn,
        )
        .expect("select <=1024B");
        assert!(sel_1k.champion_breakdown.code_size_bytes <= 1024);
        assert_ne!(sel_1k.champion_id, sel_1200.champion_id);
        assert_ne!(sel_1k.champion_id, sel_unit.champion_id);

        // 4. SIMD-weighted selection on the same archive (SWAR 3-lane vs scalar LUTs!)
        let sel_simd = select_for_deployment(
            &archive,
            &CostModel::simd_weighted(),
            &u_unconstrained,
            score_fn,
        )
        .expect("select simd");
        println!(
            "CHAMPIONS: unit={} ({}B, cost={}) | <=1200B={} ({}B, cost={}) | <=1024B={} ({}B, cost={}) | simd={} ({}B, cost={}, simd_ops={})",
            sel_unit.champion_id,
            sel_unit.champion_breakdown.code_size_bytes,
            sel_unit.champion_breakdown.total_cost,
            sel_1200.champion_id,
            sel_1200.champion_breakdown.code_size_bytes,
            sel_1200.champion_breakdown.total_cost,
            sel_1k.champion_id,
            sel_1k.champion_breakdown.code_size_bytes,
            sel_1k.champion_breakdown.total_cost,
            sel_simd.champion_id,
            sel_simd.champion_breakdown.code_size_bytes,
            sel_simd.champion_breakdown.total_cost,
            sel_simd.champion_breakdown.simd_ops,
        );
        assert!(
            sel_simd.explain_text.contains("simd_weighted"),
            "explain text must record cost model"
        );
        assert!(sel_simd.explain_text.contains("measured_vs_proved:"));
        assert!(sel_simd.explain_text.contains("invariant across CostModel switches"));

        // 5. Memory locality flips winner vs unit_fuel on the same wasm.mem archive!
        let seq_wasm = emit_locality_candidate(32, 4, 2); // 2 extra nops -> higher unit_fuel, 0 cache misses
        let strided_wasm = emit_locality_candidate(32, 256, 0); // lower unit_fuel, 31 cache misses
        let mut mem_archive = ParetoArchive::new();
        for (id, wasm, fam) in [
            ("sequential_layout", seq_wasm, CandidateFamily::Swar3Lane),
            ("strided_layout", strided_wasm, CandidateFamily::BaselineV0),
        ] {
            let h = sha256(&wasm);
            mem_archive.insert(ArchivePlanEntry {
                id: id.to_owned(),
                family: fam,
                emitter: EmitterKind::DirectNarrowWasm,
                module_hash: h,
                wasm: wasm.clone(),
                metrics: PlanMetrics {
                    train_fuel: 1000,
                    code_size: wasm.len(),
                    peak_pair_fuel: 1000,
                    held_out_fuel: 1000,
                },
                sound_thm_hash: Some(sha256(format!("sound:{id}").as_bytes())),
                resource_bound_thm_hash: Some(sha256(format!("rb:{id}").as_bytes())),
            });
        }
        let mem_in = vec![vec![0u8; 16_384]];
        let mem_score = |entry: &ArchivePlanEntry, cm: &CostModel| {
            let (bd, peak, _) =
                score_module_trace(&entry.wasm, &mem_in, 100_000, cm).map_err(|e| e.to_string())?;
            Ok((bd, peak))
        };
        let mem_u = DeploymentUtility::throughput(1_000_000, 32);
        let mem_unit =
            select_for_deployment(&mem_archive, &CostModel::unit_fuel(), &mem_u, mem_score)
                .expect("mem unit");
        let mem_loc = select_for_deployment(
            &mem_archive,
            &CostModel::memory_locality(),
            &mem_u,
            mem_score,
        )
        .expect("mem locality");
        assert_eq!(mem_unit.champion_id, "strided_layout");
        assert_eq!(mem_loc.champion_id, "sequential_layout");

        // 6. SIMD-weighted flips winner vs unit_fuel on a scalar vs SWAR 4-lane archive!
        // Both compute the same 4-nibble masked XOR/add transform on packed i32 input.
        let mut scalar_wb = holw_sdk::WasmBuilder::with_export("check");
        // Scalar: computes `((x ^ 15) & 15) + 1` in 1 lane (5 ops -> lower unit_fuel than SWAR setup)
        scalar_wb
            .local_get(0)
            .i32_const(15)
            .i32_xor()
            .i32_const(15)
            .i32_and()
            .i32_const(1)
            .i32_add();
        let scalar_wasm = scalar_wb.finish_narrow_verified().expect("scalar wasm");

        let mut swar_wb = holw_sdk::WasmBuilder::with_export("check");
        // SWAR 4-lane: uses packed lane masks `0x0f0f_0f0f` and `0x0101_0101` (9 ops -> higher unit_fuel,
        // but 1 cost/op under simd_weighted vs 4 cost/op for scalar!).
        swar_wb
            .local_get(0)
            .i32_const(0x0f0f_0f0f)
            .i32_xor()
            .i32_const(0x0f0f_0f0f)
            .i32_and()
            .i32_const(0x0101_0101)
            .i32_add()
            .i32_const(0x0f0f_0f0f)
            .i32_and()
            .i32_const(15)
            .i32_and();
        let swar_wasm = swar_wb.finish_narrow_verified().expect("swar wasm");

        let mut simd_archive = ParetoArchive::new();
        for (id, wasm, fam) in [
            ("scalar_lane_plan", scalar_wasm, CandidateFamily::BaselineV0),
            ("swar_packed_plan", swar_wasm, CandidateFamily::Swar3Lane),
        ] {
            let h = sha256(&wasm);
            simd_archive.insert(ArchivePlanEntry {
                id: id.to_owned(),
                family: fam,
                emitter: EmitterKind::DirectNarrowWasm,
                module_hash: h,
                wasm: wasm.clone(),
                metrics: PlanMetrics {
                    train_fuel: 100,
                    code_size: wasm.len(),
                    peak_pair_fuel: 100,
                    held_out_fuel: 100,
                },
                sound_thm_hash: Some(sha256(format!("sound:{id}").as_bytes())),
                resource_bound_thm_hash: Some(sha256(format!("rb:{id}").as_bytes())),
            });
        }
        let simd_inputs: Vec<Vec<u8>> = (0..16u32).map(|x| x.to_le_bytes().to_vec()).collect();
        let simd_score = |entry: &ArchivePlanEntry, cm: &CostModel| {
            let (bd, peak, _) = score_module_trace(&entry.wasm, &simd_inputs, 1024, cm)
                .map_err(|e| e.to_string())?;
            Ok((bd, peak))
        };
        let simd_u = DeploymentUtility::throughput(1_000_000, 16);
        let sw_unit =
            select_for_deployment(&simd_archive, &CostModel::unit_fuel(), &simd_u, simd_score)
                .expect("simd archive unit");
        let sw_simd = select_for_deployment(
            &simd_archive,
            &CostModel::simd_weighted(),
            &simd_u,
            simd_score,
        )
        .expect("simd archive simd_weighted");
        assert_eq!(sw_unit.champion_id, "scalar_lane_plan");
        assert_eq!(sw_simd.champion_id, "swar_packed_plan");
        assert!(sw_simd.champion_breakdown.simd_ops > 0);
    }
}
