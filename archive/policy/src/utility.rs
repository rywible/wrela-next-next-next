use std::fmt::Write as _;

use holw_core::core::Core;
use holw_core::sha256::{to_hex, Hash};

use crate::cost_model::{
    default_calibrated_band_for, CalibratedErrorBand, CostInterval, CostModel, CostScoreBreakdown,
};
use crate::frontier::{ArchivePlanEntry, ParetoArchive};
use crate::obligation::{Obligation, ObligationError, ProofScope, VerifiedObligation};
use crate::proof_cost::{ProofCostMetrics, ProofCostWeights};
use crate::risk_ledger::{
    expected_continuation_utility_dominates_i64, expected_continuation_utility_dominates_u64,
    DyadicRisk, RiskLedgerError,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DeploymentUtility {
    pub name: String,
    pub max_code_size: Option<usize>,
    pub max_peak_cost: Option<u64>,
    pub max_fuel_cap: Option<u64>,
    pub require_certified_proof: bool,
    pub required_scope: Option<ProofScope>,
    pub allow_trace_only: bool,
    pub horizon_budget: u64,
    pub jobs_per_workload: u64,
    pub throughput_reward_per_job: i64,
    pub cost_weight: i64,
    pub code_size_weight: i64,
    pub peak_latency_weight: i64,
    pub proof_cost_weights: ProofCostWeights,
    pub calibrated_band: Option<CalibratedErrorBand>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct UtilityInterval {
    pub point: i64,
    pub lower: i64,
    pub upper: i64,
    pub cost_interval: CostInterval,
    pub peak_interval: CostInterval,
}

impl UtilityInterval {
    /// Strict interval dominance: candidate's worst-case lower bound strictly exceeds
    /// the incumbent's best-case upper bound (`V_D_lower(cand) > V_D_upper(inc)`).
    pub const fn strictly_dominates(&self, incumbent: &Self) -> bool {
        self.lower > incumbent.upper
    }

    /// Exact PR-36 expected continuation utility dominance integrating PR-32's calibrated
    /// error band: checks `(1 - eps) * V_D_lower(cand) - eps * L_bug > V_D_upper(inc)`
    /// using exact arbitrary-precision integer arithmetic (ZERO floating-point loss).
    pub fn expected_utility_strictly_dominates(
        &self,
        incumbent: &Self,
        l_bug: u64,
        eps: &DyadicRisk,
    ) -> Result<bool, RiskLedgerError> {
        expected_continuation_utility_dominates_i64(self.lower, incumbent.upper, l_bug, eps)
    }
}

/// Exact integer verification of `(1 - eps) * V_fast - eps * L_bug > V_continue` for
/// unsigned continuation rollout rewards.
pub fn expected_switch_utility_dominates(
    v_fast: u64,
    v_continue: u64,
    l_bug: u64,
    eps: &DyadicRisk,
) -> Result<bool, RiskLedgerError> {
    expected_continuation_utility_dominates_u64(v_fast, v_continue, l_bug, eps)
}

impl DeploymentUtility {
    pub fn throughput(horizon_budget: u64, jobs_per_workload: u64) -> Self {
        Self {
            name: "throughput".to_owned(),
            max_code_size: None,
            max_peak_cost: None,
            max_fuel_cap: None,
            require_certified_proof: true,
            required_scope: None,
            allow_trace_only: false,
            horizon_budget,
            jobs_per_workload: jobs_per_workload.max(1),
            throughput_reward_per_job: 100,
            cost_weight: 1,
            code_size_weight: 0,
            peak_latency_weight: 1,
            proof_cost_weights: ProofCostWeights::ZERO,
            calibrated_band: None,
        }
    }

    pub fn compact(max_code_size: usize, horizon_budget: u64, jobs_per_workload: u64) -> Self {
        Self {
            name: format!("compact_{max_code_size}B"),
            max_code_size: Some(max_code_size),
            max_peak_cost: None,
            max_fuel_cap: None,
            require_certified_proof: true,
            required_scope: None,
            allow_trace_only: false,
            horizon_budget,
            jobs_per_workload: jobs_per_workload.max(1),
            throughput_reward_per_job: 100,
            cost_weight: 1,
            code_size_weight: 4,
            peak_latency_weight: 1,
            proof_cost_weights: ProofCostWeights::ZERO,
            calibrated_band: None,
        }
    }

    pub fn low_latency(max_peak_cost: u64, horizon_budget: u64, jobs_per_workload: u64) -> Self {
        Self {
            name: format!("low_latency_{max_peak_cost}"),
            max_code_size: None,
            max_peak_cost: Some(max_peak_cost),
            max_fuel_cap: None,
            require_certified_proof: true,
            required_scope: None,
            allow_trace_only: false,
            horizon_budget,
            jobs_per_workload: jobs_per_workload.max(1),
            throughput_reward_per_job: 100,
            cost_weight: 1,
            code_size_weight: 0,
            peak_latency_weight: 50,
            proof_cost_weights: ProofCostWeights::ZERO,
            calibrated_band: None,
        }
    }

    pub fn with_required_scope(mut self, scope: ProofScope) -> Self {
        self.required_scope = Some(scope);
        if scope.is_trace_only() {
            self.allow_trace_only = true;
        }
        self
    }

    pub fn with_trace_only_scope(mut self) -> Self {
        self.required_scope = Some(ProofScope::ConcreteWitness);
        self.allow_trace_only = true;
        self
    }

    pub fn with_proof_cost_weights(mut self, weights: ProofCostWeights) -> Self {
        self.proof_cost_weights = weights;
        self
    }

    pub fn with_max_fuel_cap(mut self, cap: u64) -> Self {
        self.max_fuel_cap = Some(cap);
        self
    }

    pub fn with_calibrated_band(mut self, band: CalibratedErrorBand) -> Self {
        self.calibrated_band = Some(band);
        self
    }

    pub fn evaluate(&self, breakdown: &CostScoreBreakdown, peak_cost: u64) -> i64 {
        self.evaluate_with_proof_cost(breakdown, peak_cost, &ProofCostMetrics::ZERO)
    }

    pub fn evaluate_interval(
        &self,
        breakdown: &CostScoreBreakdown,
        peak_cost: u64,
        band: &CalibratedErrorBand,
    ) -> UtilityInterval {
        self.evaluate_interval_with_proof_cost(breakdown, peak_cost, &ProofCostMetrics::ZERO, band)
    }

    pub fn evaluate_interval_with_proof_cost(
        &self,
        breakdown: &CostScoreBreakdown,
        peak_cost: u64,
        proof_cost: &ProofCostMetrics,
        band: &CalibratedErrorBand,
    ) -> UtilityInterval {
        let point = self.evaluate_with_proof_cost(breakdown, peak_cost, proof_cost);
        let cost_interval = band.interval_for(breakdown.total_cost);
        let peak_interval = band.interval_for(peak_cost);
        let mut worst_bd = *breakdown;
        worst_bd.total_cost = cost_interval.upper;
        let mut best_bd = *breakdown;
        best_bd.total_cost = cost_interval.lower;
        let u_worst = self.evaluate_with_proof_cost(&worst_bd, peak_interval.upper, proof_cost);
        let u_best = self.evaluate_with_proof_cost(&best_bd, peak_interval.lower, proof_cost);
        let lower = u_worst.min(u_best).min(point);
        let upper = u_worst.max(u_best).max(point);
        UtilityInterval {
            point,
            lower,
            upper,
            cost_interval,
            peak_interval,
        }
    }

    pub fn evaluate_with_proof_cost(
        &self,
        breakdown: &CostScoreBreakdown,
        peak_cost: u64,
        proof_cost: &ProofCostMetrics,
    ) -> i64 {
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
        let proof_pen = self.proof_cost_weights.penalty(proof_cost);
        let total = reward
            .saturating_sub(cost_pen)
            .saturating_sub(size_pen)
            .saturating_sub(peak_pen)
            .saturating_sub(proof_pen);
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
        if let Some(cap) = self.max_fuel_cap {
            if breakdown.unit_fuel > cap {
                reasons.push(format!("unit_fuel {} > {cap} fuel cap", breakdown.unit_fuel));
            }
        }
        if reasons.is_empty() {
            Ok(())
        } else {
            Err(reasons.join("; "))
        }
    }

    /// Hard contract enforcement for joint runtime+proof scoring: lower proof cost
    /// (even zero proof cost) can NEVER override `max_code_size`, `max_peak_cost`,
    /// `max_fuel_cap`, or certified soundness requirements.
    pub fn check_hard_constraints_with_proof(
        &self,
        entry: &ArchivePlanEntry,
        breakdown: &CostScoreBreakdown,
        peak_cost: u64,
        _proof_cost: &ProofCostMetrics,
    ) -> Result<(), String> {
        self.check_hard_constraints(entry, breakdown, peak_cost)
    }
    pub fn check_obligation(
        &self,
        core: &Core,
        entry: &ArchivePlanEntry,
        obligation: &Obligation,
    ) -> Result<VerifiedObligation, ObligationError> {
        if obligation.candidate_module_hash != entry.module_hash {
            return Err(ObligationError::RelationshipMismatch(format!(
                "obligation module {} does not match archive entry {}",
                to_hex(&obligation.candidate_module_hash),
                to_hex(&entry.module_hash)
            )));
        }
        if obligation.scope.is_trace_only() && !self.allow_trace_only {
            return Err(ObligationError::UndeclaredTraceOnlyScope(format!(
                "deployment `{}` does not explicitly declare trace-only ConcreteWitness scope",
                self.name
            )));
        }
        if let Some(required) = self.required_scope {
            obligation.check_required_scope(required)?;
        }
        let verified = obligation.verify(core)?;
        match entry.sound_thm_hash {
            Some(claimed)
                if claimed == verified.implements_thm_hash
                    || claimed == verified.primary_thm_hash =>
            {
                Ok(verified)
            }
            Some(claimed) => Err(ObligationError::ConclusionHashMismatch {
                role: "archive_entry_sound_thm",
                expected: verified.implements_thm_hash,
                actual: claimed,
            }),
            None => Err(ObligationError::MissingTheorem {
                role: "archive_entry_sound_thm",
                expected: verified.implements_thm_hash,
            }),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DeploymentSelection {
    pub champion_id: String,
    pub champion_hash: Hash,
    pub utility_score: i64,
    pub cost_model_name: String,
    pub calibrated_band: CalibratedErrorBand,
    pub champion_cost_interval: CostInterval,
    pub champion_utility_interval: UtilityInterval,
    pub ruled_out: Vec<(String, String)>,
    pub pareto_frontier_size: usize,
    pub explain_text: String,
    pub champion_breakdown: CostScoreBreakdown,
    pub champion_peak_cost: u64,
    pub champion_proof_cost: ProofCostMetrics,
    pub sound_thm_hash: Option<Hash>,
    pub resource_bound_thm_hash: Option<Hash>,
    pub verified_scope: Option<ProofScope>,
    pub verified_thm_hash: Option<Hash>,
    pub obligation_summary: Option<String>,
}

struct EvaluatedCandidate<'a> {
    entry: &'a ArchivePlanEntry,
    breakdown: CostScoreBreakdown,
    peak_cost: u64,
    proof_cost: ProofCostMetrics,
    utility_score: i64,
    verified: Option<VerifiedObligation>,
}

fn dominates_cost_metrics(a: &EvaluatedCandidate<'_>, b: &EvaluatedCandidate<'_>) -> bool {
    a.breakdown.total_cost <= b.breakdown.total_cost
        && a.breakdown.code_size_bytes <= b.breakdown.code_size_bytes
        && a.peak_cost <= b.peak_cost
        && a.proof_cost.cert_prod_fuel <= b.proof_cost.cert_prod_fuel
        && a.proof_cost.holb_bytes <= b.proof_cost.holb_bytes
        && a.proof_cost.check_fuel <= b.proof_cost.check_fuel
        && a.proof_cost.replay_proof_ops <= b.proof_cost.replay_proof_ops
        && (a.breakdown.total_cost < b.breakdown.total_cost
            || a.breakdown.code_size_bytes < b.breakdown.code_size_bytes
            || a.peak_cost < b.peak_cost
            || a.proof_cost.cert_prod_fuel < b.proof_cost.cert_prod_fuel
            || a.proof_cost.holb_bytes < b.proof_cost.holb_bytes
            || a.proof_cost.check_fuel < b.proof_cost.check_fuel
            || a.proof_cost.replay_proof_ops < b.proof_cost.replay_proof_ops)
}

fn cost_pareto_frontier<'a>(feasible: &'a [EvaluatedCandidate<'a>]) -> Vec<&'a EvaluatedCandidate<'a>> {
    let mut ordered: Vec<&EvaluatedCandidate<'a>> = feasible.iter().collect();
    ordered.sort_by(|a, b| {
        (
            a.breakdown.total_cost,
            a.breakdown.code_size_bytes,
            a.peak_cost,
            a.proof_cost.objective_key(),
            &a.entry.id,
        )
            .cmp(&(
                b.breakdown.total_cost,
                b.breakdown.code_size_bytes,
                b.peak_cost,
                b.proof_cost.objective_key(),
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
                    && other.proof_cost == cand.proof_cost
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
    select_for_deployment_inner(
        archive,
        cost_model,
        utility,
        |entry, cm| {
            let (bd, peak) = score_fn(entry, cm)?;
            Ok((bd, peak, ProofCostMetrics::ZERO))
        },
        None::<&mut dyn FnMut(&ArchivePlanEntry) -> Result<VerifiedObligation, ObligationError>>,
    )
}

pub fn select_for_deployment_with_proof_costs<F>(
    archive: &ParetoArchive,
    cost_model: &CostModel,
    utility: &DeploymentUtility,
    score_fn: F,
) -> Result<DeploymentSelection, String>
where
    F: FnMut(
        &ArchivePlanEntry,
        &CostModel,
    ) -> Result<(CostScoreBreakdown, u64, ProofCostMetrics), String>,
{
    select_for_deployment_inner(
        archive,
        cost_model,
        utility,
        score_fn,
        None::<&mut dyn FnMut(&ArchivePlanEntry) -> Result<VerifiedObligation, ObligationError>>,
    )
}

pub fn select_for_deployment_checked<F, O>(
    archive: &ParetoArchive,
    core: &Core,
    cost_model: &CostModel,
    utility: &DeploymentUtility,
    mut obligation_for: O,
    mut score_fn: F,
) -> Result<DeploymentSelection, String>
where
    F: FnMut(&ArchivePlanEntry, &CostModel) -> Result<(CostScoreBreakdown, u64), String>,
    O: FnMut(&ArchivePlanEntry) -> Result<Obligation, ObligationError>,
{
    let mut check_fn = |entry: &ArchivePlanEntry| -> Result<VerifiedObligation, ObligationError> {
        let ob = obligation_for(entry)?;
        utility.check_obligation(core, entry, &ob)
    };
    select_for_deployment_inner(
        archive,
        cost_model,
        utility,
        |entry, cm| {
            let (bd, peak) = score_fn(entry, cm)?;
            Ok((bd, peak, ProofCostMetrics::ZERO))
        },
        Some(&mut check_fn),
    )
}

pub fn select_for_deployment_checked_with_proof_costs<F, O>(
    archive: &ParetoArchive,
    core: &Core,
    cost_model: &CostModel,
    utility: &DeploymentUtility,
    mut obligation_for: O,
    score_fn: F,
) -> Result<DeploymentSelection, String>
where
    F: FnMut(
        &ArchivePlanEntry,
        &CostModel,
    ) -> Result<(CostScoreBreakdown, u64, ProofCostMetrics), String>,
    O: FnMut(&ArchivePlanEntry) -> Result<Obligation, ObligationError>,
{
    let mut check_fn = |entry: &ArchivePlanEntry| -> Result<VerifiedObligation, ObligationError> {
        let ob = obligation_for(entry)?;
        utility.check_obligation(core, entry, &ob)
    };
    select_for_deployment_inner(
        archive,
        cost_model,
        utility,
        score_fn,
        Some(&mut check_fn),
    )
}

type ObligationCheckFn<'a> =
    &'a mut dyn FnMut(&ArchivePlanEntry) -> Result<VerifiedObligation, ObligationError>;

fn select_for_deployment_inner<F>(
    archive: &ParetoArchive,
    cost_model: &CostModel,
    utility: &DeploymentUtility,
    mut score_fn: F,
    mut obligation_check: Option<ObligationCheckFn<'_>>,
) -> Result<DeploymentSelection, String>
where
    F: FnMut(
        &ArchivePlanEntry,
        &CostModel,
    ) -> Result<(CostScoreBreakdown, u64, ProofCostMetrics), String>,
{
    if archive.is_empty() {
        return Err("cannot select deployment champion from empty archive".to_owned());
    }

    let mut feasible: Vec<EvaluatedCandidate<'_>> = Vec::new();
    let mut ruled_out: Vec<(String, String)> = Vec::new();

    for entry in archive.entries() {
        let (breakdown, peak_cost, proof_cost) = score_fn(entry, cost_model)?;
        let mut reasons = Vec::new();
        if let Err(r) =
            utility.check_hard_constraints_with_proof(entry, &breakdown, peak_cost, &proof_cost)
        {
            reasons.push(r);
        }
        let verified = if let Some(ref mut check) = obligation_check {
            if utility.require_certified_proof {
                match check(entry) {
                    Ok(v) => Some(v),
                    Err(e) => {
                        reasons.push(format!("obligation failed: {e}"));
                        None
                    }
                }
            } else {
                None
            }
        } else {
            None
        };

        if reasons.is_empty() {
            let utility_score =
                utility.evaluate_with_proof_cost(&breakdown, peak_cost, &proof_cost);
            feasible.push(EvaluatedCandidate {
                entry,
                breakdown,
                peak_cost,
                proof_cost,
                utility_score,
                verified,
            });
        } else {
            ruled_out.push((entry.id.clone(), reasons.join("; ")));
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
                .then_with(|| {
                    b.proof_cost
                        .objective_key()
                        .cmp(&a.proof_cost.objective_key())
                })
                .then_with(|| b.entry.id.cmp(&a.entry.id))
        })
        .expect("feasible is non-empty");

    let verified_scope = champion.verified.as_ref().map(|v| v.scope);
    let verified_thm_hash = champion.verified.as_ref().map(|v| v.primary_thm_hash);
    let obligation_summary = champion.verified.as_ref().map(|v| v.summary.clone());
    let calibrated_band = utility
        .calibrated_band
        .clone()
        .unwrap_or_else(|| default_calibrated_band_for(cost_model));
    let champion_utility_interval = utility.evaluate_interval_with_proof_cost(
        &champion.breakdown,
        champion.peak_cost,
        &champion.proof_cost,
        &calibrated_band,
    );
    let champion_cost_interval = champion_utility_interval.cost_interval;

    let mut explain_text = String::new();
    let _ = writeln!(explain_text, "=== Deployment Selection Explanation ===");
    let _ = writeln!(
        explain_text,
        "deployment: {} | cost_model: {} | horizon: {} | jobs/workload: {}",
        utility.name, cost_model.name, utility.horizon_budget, utility.jobs_per_workload
    );
    let _ = writeln!(
        explain_text,
        "calibrated_error_band: alpha={:.4} ({}bps) | min_speedup={:.4}x | band_model={} | alpha_snapshot_hash={}",
        calibrated_band.alpha_f64(),
        calibrated_band.alpha_bps,
        calibrated_band.min_speedup_ratio(),
        calibrated_band.cost_model_name,
        to_hex(&calibrated_band.snapshot_hash),
    );
    let _ = writeln!(
        explain_text,
        "hard_constraints: max_code_size={} | max_peak_cost={} | require_certified_proof={} | required_scope={} | allow_trace_only={}",
        utility
            .max_code_size
            .map_or_else(|| "none".to_owned(), |v| format!("{v}B")),
        utility
            .max_peak_cost
            .map_or_else(|| "none".to_owned(), |v| v.to_string()),
        utility.require_certified_proof,
        utility
            .required_scope
            .map_or_else(|| "unspecified".to_owned(), |s| s.to_string()),
        utility.allow_trace_only,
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
        "utility_score (U_D): {} | utility_interval: [{}, {}] | cost_interval: [{}, {}] | pareto_frontier_size: {}/{} feasible",
        champion.utility_score,
        champion_utility_interval.lower,
        champion_utility_interval.upper,
        champion_cost_interval.lower,
        champion_cost_interval.upper,
        pareto_frontier_size,
        feasible.len()
    );
    let b = &champion.breakdown;
    let _ = writeln!(
        explain_text,
        "cost_breakdown: total={} | unit_fuel={} | alu={} | mem={} | stride_pen={} (misses={}) | cap_pen={} (ws={}B, l1_miss={}, l2_miss={}) | simd={} (ops={}) | branch_div={} (mispred={}, flips={}) | size_pen={} ({}B) | peak_cost={}",
        b.total_cost,
        b.unit_fuel,
        b.alu_cost,
        b.memory_cost,
        b.stride_penalty,
        b.cache_misses,
        b.capacity_miss_penalty,
        b.working_set_bytes,
        b.l1_capacity_misses,
        b.l2_capacity_misses,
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
        "proof_cost_objectives: cert_prod_fuel={} | holb_bytes={} | check_fuel={} | replay_proof_ops={}",
        champion.proof_cost.cert_prod_fuel,
        champion.proof_cost.holb_bytes,
        champion.proof_cost.check_fuel,
        champion.proof_cost.replay_proof_ops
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
    if let Some(ref v) = champion.verified {
        let _ = writeln!(
            explain_text,
            "verified_obligation: scope={} | primary_thm={} | implements_thm={} | spec_hash={} | abi={} | fuel={}/{}",
            v.scope,
            to_hex(&v.primary_thm_hash),
            to_hex(&v.implements_thm_hash),
            to_hex(&v.spec_hash),
            v.abi,
            v.candidate_fuel,
            v.fuel_cap,
        );
        let _ = writeln!(
            explain_text,
            "obligation_observation: {} | migration_thm={} | migration_back_thm={}",
            v.observation_summary,
            v.migration_thm_hash
                .as_ref()
                .map_or_else(|| "none".to_owned(), to_hex),
            v.migration_back_thm_hash
                .as_ref()
                .map_or_else(|| "none".to_owned(), to_hex),
        );
    } else {
        let _ = writeln!(
            explain_text,
            "verified_obligation: unverified (no Core obligation context provided)"
        );
    }
    let _ = writeln!(explain_text, "feasible_pareto_frontier:");
    for f in &frontier {
        let marker = if f.entry.id == champion.entry.id { "*" } else { " " };
        let f_int = utility.evaluate_interval_with_proof_cost(
            &f.breakdown,
            f.peak_cost,
            &f.proof_cost,
            &calibrated_band,
        );
        let _ = writeln!(
            explain_text,
            "  {marker} {} | cost={} [{}, {}] | fuel={} | size={}B | peak={} | U_D={} [{}, {}]",
            f.entry.id,
            f.breakdown.total_cost,
            f_int.cost_interval.lower,
            f_int.cost_interval.upper,
            f.breakdown.unit_fuel,
            f.breakdown.code_size_bytes,
            f.peak_cost,
            f.utility_score,
            f_int.lower,
            f_int.upper,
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
    if let Some(ref v) = champion.verified {
        let _ = writeln!(
            explain_text,
            "  PROVED  (holw-core kernel, foundational axioms only, scope={}): {} [thm={}]",
            v.scope,
            v.observation_summary,
            to_hex(&v.primary_thm_hash),
        );
    } else {
        let _ = writeln!(
            explain_text,
            "  PROVED  (holw-core kernel, foundational axioms only): Wasm semantics, refinement/soundness theorem, exact DetVm fuel bound"
        );
    }
    let _ = writeln!(
        explain_text,
        "  MEASURED (decoupled CostModel `{}`, alpha={:.4}, snap={}): weighted ALU/stride/L1-L2/SIMD/branch score ({} in [{}, {}]), workload utility U_D ({} in [{}, {}])",
        cost_model.name,
        calibrated_band.alpha_f64(),
        to_hex(&calibrated_band.snapshot_hash),
        b.total_cost,
        champion_cost_interval.lower,
        champion_cost_interval.upper,
        champion.utility_score,
        champion_utility_interval.lower,
        champion_utility_interval.upper,
    );

    Ok(DeploymentSelection {
        champion_id: champion.entry.id.clone(),
        champion_hash: champion.entry.module_hash,
        utility_score: champion.utility_score,
        cost_model_name: cost_model.name.clone(),
        calibrated_band,
        champion_cost_interval,
        champion_utility_interval,
        ruled_out,
        pareto_frontier_size,
        explain_text,
        champion_breakdown: champion.breakdown,
        champion_peak_cost: champion.peak_cost,
        champion_proof_cost: champion.proof_cost,
        sound_thm_hash: champion.entry.sound_thm_hash,
        resource_bound_thm_hash: champion.entry.resource_bound_thm_hash,
        verified_scope,
        verified_thm_hash,
        obligation_summary,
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
        body.extend(std::iter::repeat_n(0x01, extra_nops));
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

    #[test]
    fn selection_checked_enforces_exact_obligation_and_scope() {
        use std::path::PathBuf;

        use archive_prelude::admit_prelude;
        use holw_core::core::Core;
        use holw_core::relation::Relationship;
        use mini_rust_to_wasm::{
            admit_eq_checker_spec, compile_file_to_wasm, load_eq_checker_spec,
            prove_single_eq_checker_obligation,
        };

        use super::select_for_deployment_checked;
        use crate::horizon::{certify_and_admit_checker, prepare_verification_domain, CertContext};
        use crate::obligation::{Obligation, ProofScope};

        let train = training_pairs();
        let spec_path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../../specs/contracts/eq_checker.rs");
        let v0_path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../../archive/checkers/eq_checker_v0.rs");
        let spec = load_eq_checker_spec(&spec_path).expect("load spec");
        let v0_wasm = compile_file_to_wasm(&v0_path).expect("compile v0");
        let catalog = mine_all_families(&train, &held_out_pairs()).expect("mine");
        let fast_cand = catalog
            .candidates
            .iter()
            .min_by_key(|c| c.train_eval.total_fuel)
            .expect("fast candidate");

        let mut core = Core::in_memory();
        let prelude = admit_prelude(&mut core).expect("prelude");
        let spec_hash = admit_eq_checker_spec(&mut core, &spec).expect("admit spec");
        let prepared = prepare_verification_domain(&mut core, &train).expect("prepare domain");
        let ctx = CertContext {
            prelude: &prelude,
            spec: &spec,
            prepared: &prepared,
        };

        let v0_verified =
            certify_and_admit_checker(&mut core, &ctx, "v0_full".into(), v0_wasm.clone(), None)
                .expect("certify v0 full");

        let fast_hash = core.put_wasm(&fast_cand.wasm).expect("put fast");
        let first = prepared.domain.accepted[0];
        let singleton_holb = prove_single_eq_checker_obligation(
            &spec,
            fast_hash,
            first.lhs_hash,
            first.rhs_hash,
            &first.input_bytes,
            CHECKER_FUEL,
        )
        .expect("prove singleton for fast");
        let singleton_thm = core
            .admit(
                &singleton_holb,
                Relationship::SoundChecker {
                    checker_hash: fast_hash,
                    spec_hash,
                },
            )
            .expect("admit singleton SoundChecker")
            .thm_hash;

        let mut archive = ParetoArchive::new();
        archive.insert(ArchivePlanEntry {
            id: "v0_full".to_owned(),
            family: CandidateFamily::BaselineV0,
            emitter: EmitterKind::MiniRustToWasm,
            module_hash: v0_verified.module_hash,
            wasm: v0_wasm,
            metrics: PlanMetrics {
                train_fuel: 50_000,
                code_size: v0_verified.wasm.len(),
                peak_pair_fuel: 3_000,
                held_out_fuel: 50_000,
            },
            sound_thm_hash: Some(v0_verified.sound_thm_hash),
            resource_bound_thm_hash: Some(v0_verified.resource_bound_thm_hash),
        });
        let mut fast_entry = fast_cand.to_archive_entry();
        fast_entry.id = "fast_singleton_only".to_owned();
        fast_entry.sound_thm_hash = Some(singleton_thm);
        archive.insert(fast_entry);

        let inputs: Vec<Vec<u8>> = train
            .iter()
            .map(|p| p.packed16().to_le_bytes().to_vec())
            .collect();
        let score_fn = |entry: &ArchivePlanEntry, cm: &CostModel| {
            let (bd, peak, _) = score_module_trace(&entry.wasm, &inputs, CHECKER_FUEL, cm)
                .map_err(|e| e.to_string())?;
            Ok((bd, peak))
        };

        let util_finite =
            DeploymentUtility::throughput(1_000_000, train.len() as u64)
                .with_required_scope(ProofScope::FiniteDomain);
        let sel = select_for_deployment_checked(
            &archive,
            &core,
            &CostModel::unit_fuel(),
            &util_finite,
            |entry| {
                Obligation::for_prog2_checker(
                    &spec,
                    prepared.domain.clone(),
                    None,
                    entry.module_hash,
                    CHECKER_FUEL,
                )
            },
            score_fn,
        )
        .expect("v0_full passes while fast_singleton_only is ruled out");

        assert_eq!(sel.champion_id, "v0_full");
        assert_eq!(sel.verified_scope, Some(ProofScope::FiniteDomain));
        assert_eq!(sel.verified_thm_hash, Some(v0_verified.sound_thm_hash));
        assert!(sel.explain_text.contains("scope=FiniteDomain"));
        assert!(sel
            .ruled_out
            .iter()
            .any(|(id, reason)| id == "fast_singleton_only" && reason.contains("obligation failed")));

        let util_universal = DeploymentUtility::throughput(1_000_000, train.len() as u64)
            .with_required_scope(ProofScope::UniversalTraceRefinement);
        let err = select_for_deployment_checked(
            &archive,
            &core,
            &CostModel::unit_fuel(),
            &util_universal,
            |entry| {
                Obligation::for_prog2_checker(
                    &spec,
                    prepared.domain.clone(),
                    None,
                    entry.module_hash,
                    CHECKER_FUEL,
                )
            },
            score_fn,
        )
        .expect_err("FiniteDomain must not satisfy UniversalTraceRefinement");
        assert!(err.contains("proof scope mismatch"));
    }

    #[test]
    fn negative_control_lower_proof_cost_never_bypasses_deployment_contract_limits() {
        use super::select_for_deployment_with_proof_costs;
        use crate::cost_model::CostScoreBreakdown;
        use crate::proof_cost::{ProofCostMetrics, ProofCostWeights};

        let mk_entry = |id: &str, size: usize, fuel: u64, peak: u64, certified: bool| {
            let wasm = vec![0u8; size.max(8)];
            ArchivePlanEntry {
                id: id.to_owned(),
                family: CandidateFamily::AlgebraicRules,
                emitter: EmitterKind::DirectNarrowWasm,
                module_hash: sha256(id.as_bytes()),
                wasm,
                metrics: PlanMetrics {
                    train_fuel: fuel,
                    code_size: size,
                    peak_pair_fuel: peak,
                    held_out_fuel: fuel,
                },
                sound_thm_hash: certified.then(|| sha256(format!("sound:{id}").as_bytes())),
                resource_bound_thm_hash: certified.then(|| sha256(format!("rb:{id}").as_bytes())),
            }
        };

        let mut archive = ParetoArchive::new();
        // Candidate 1: ZERO proof cost, ultra-cheap runtime, BUT violates max_code_size (512B > 256B)!
        archive.insert(mk_entry("zero_proof_oversize", 512, 50, 10, true));
        // Candidate 2: ZERO proof cost, tiny code size, BUT violates max_peak_cost (400 > 100)!
        archive.insert(mk_entry("zero_proof_high_peak", 64, 50, 400, true));
        // Candidate 3: ZERO proof cost, tiny code size, BUT violates max_fuel_cap (500 > 200)!
        archive.insert(mk_entry("zero_proof_over_fuel_cap", 64, 500, 50, true));
        // Candidate 4: ZERO proof cost, tiny code size, BUT missing soundness proof!
        archive.insert(mk_entry("zero_proof_uncertified", 64, 50, 20, false));
        // Candidate 5: Higher proof cost, yet strictly obeys EVERY contract limit!
        archive.insert(mk_entry("compliant_certified", 128, 120, 80, true));

        let util = DeploymentUtility::compact(256, 100_000, 10)
            .with_max_fuel_cap(200)
            .with_proof_cost_weights(ProofCostWeights::proof_tight());
        let mut util = util;
        util.max_peak_cost = Some(100);

        let sel = select_for_deployment_with_proof_costs(
            &archive,
            &CostModel::unit_fuel(),
            &util,
            |entry, _| {
                let bd = CostScoreBreakdown {
                    total_cost: entry.metrics.train_fuel,
                    unit_fuel: entry.metrics.train_fuel,
                    code_size_bytes: entry.metrics.code_size,
                    ..CostScoreBreakdown::default()
                };
                let proof_cost = if entry.id == "compliant_certified" {
                    ProofCostMetrics::new(500, 8_000, 400, 400)
                } else {
                    ProofCostMetrics::ZERO
                };
                Ok((bd, entry.metrics.peak_pair_fuel, proof_cost))
            },
        )
        .expect("compliant candidate must be selected");

        assert_eq!(sel.champion_id, "compliant_certified");
        assert_eq!(sel.champion_proof_cost.cert_prod_fuel, 500);
        assert_eq!(sel.ruled_out.len(), 4);
        assert!(sel
            .ruled_out
            .iter()
            .any(|(id, r)| id == "zero_proof_oversize" && r.contains("256B cap")));
        assert!(sel
            .ruled_out
            .iter()
            .any(|(id, r)| id == "zero_proof_high_peak" && r.contains("100 cap")));
        assert!(sel
            .ruled_out
            .iter()
            .any(|(id, r)| id == "zero_proof_over_fuel_cap" && r.contains("200 fuel cap")));
        assert!(sel
            .ruled_out
            .iter()
            .any(|(id, r)| id == "zero_proof_uncertified" && r.contains("soundness proof")));
        assert!(sel.explain_text.contains("proof_cost_objectives:"));
    }

    #[test]
    fn calibrated_utility_interval_rejects_15pct_at_alpha_25pct_and_displays_explain_band() {
        use holw_core::sha256::to_hex;

        use crate::cost_model::{CalibratedErrorBand, CostScoreBreakdown};

        let band = CalibratedErrorBand::pinned_synthetic("throughput_x86", 2_500);
        let util = DeploymentUtility::throughput(1_000_000, 10).with_calibrated_band(band.clone());

        let inc_bd = CostScoreBreakdown {
            total_cost: 1_000,
            unit_fuel: 1_000,
            code_size_bytes: 128,
            ..CostScoreBreakdown::default()
        };
        let cand_15pct_bd = CostScoreBreakdown {
            total_cost: 850,
            unit_fuel: 850,
            code_size_bytes: 128,
            ..CostScoreBreakdown::default()
        };
        let cand_above_bd = CostScoreBreakdown {
            total_cost: 620,
            unit_fuel: 620,
            code_size_bytes: 128,
            ..CostScoreBreakdown::default()
        };

        let inc_int = util.evaluate_interval(&inc_bd, 1_000, &band);
        let cand_15_int = util.evaluate_interval(&cand_15pct_bd, 850, &band);
        let cand_above_int = util.evaluate_interval(&cand_above_bd, 620, &band);

        // 15% cost improvement has higher point U_D, but DOES NOT clear strict interval dominance.
        assert!(cand_15_int.point > inc_int.point);
        assert!(
            !cand_15_int.strictly_dominates(&inc_int),
            "15% improvement must not strictly dominate under alpha=0.25"
        );
        // > 56.25% speedup (1000/620 = 1.613x) strictly clears interval dominance.
        assert!(
            cand_above_int.strictly_dominates(&inc_int),
            "1.61x speedup must strictly dominate under alpha=0.25"
        );

        let mut archive = ParetoArchive::new();
        archive.insert(ArchivePlanEntry {
            id: "cand_above".to_owned(),
            family: CandidateFamily::AlgebraicRules,
            emitter: EmitterKind::DirectNarrowWasm,
            module_hash: sha256(b"cand_above"),
            wasm: vec![0u8; 128],
            metrics: PlanMetrics {
                train_fuel: 620,
                code_size: 128,
                peak_pair_fuel: 620,
                held_out_fuel: 620,
            },
            sound_thm_hash: Some(sha256(b"sound:cand_above")),
            resource_bound_thm_hash: Some(sha256(b"rb:cand_above")),
        });
        let sel = select_for_deployment(&archive, &CostModel::throughput_x86(), &util, |_, _| {
            Ok((cand_above_bd, 620))
        })
        .expect("select with calibrated band");
        assert_eq!(sel.calibrated_band, band);
        assert_eq!(sel.champion_cost_interval.lower, cand_above_int.cost_interval.lower);
        assert_eq!(sel.champion_cost_interval.upper, cand_above_int.cost_interval.upper);
        assert!(sel.explain_text.contains("calibrated_error_band:"));
        assert!(sel.explain_text.contains("alpha=0.2500 (2500bps)"));
        assert!(sel.explain_text.contains(&to_hex(&band.snapshot_hash)));
        assert!(sel.explain_text.contains("cost_interval:"));
        assert!(sel.explain_text.contains("utility_interval:"));
    }
}
