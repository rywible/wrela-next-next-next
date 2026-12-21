use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use archive_theories::godel_switch::{
    admit_eval_rollout_and_gate_claim, admit_switch_gate_base, admit_switch_gate_instance,
    verify_switch_gate_claim, SwitchGateInstanceParams, SwitchRolloutProofSpec,
};
use holw_core::core::Core;
use holw_core::relation::{AdmitEntry, Relationship, ScoreRecord, ALLOWED_FOUNDATIONAL_AXIOMS};
use holw_core::sha256::{from_hex, sha256, to_hex, Hash};
use holw_sdk::detwasm::{eval_module_bytes, parse_det_wasm, VmOutcome};

use crate::cost_band::{cost_interval_bounds, CalibratedErrorBand, GoodhartSanityCheck};
use crate::discovery_gate::{
    verify_discovery_policy_wasm_strict, DiscoveryPolicyFallbackReason, DISCOVERY_POLICY_FUEL,
};
use crate::obligation::{
    collect_probabilistic_thm_hashes_from_core, hash_io_table_cases,
    inspect_encoded_trace_spec_thm, inspect_io_table_spec_thm, Obligation, ObligationDomain,
    ObligationError, PersistedObligation, ProofScope, POLICY_VER_V1, POLICY_VER_V2,
};
use crate::risk_ledger::{
    derive_probabilistic_candidate_probes, expected_continuation_utility_dominates_u64,
    verify_candidate_module_binding, verify_deductive_thm_isolation,
    verify_holb_deductive_isolation, verify_probabilistic_checker_binding, CandidateCommitment,
    ChallengeReceipt, DeployedArtifactRiskView, DyadicRisk, EscalationJobStatus, EscalationTrigger,
    ExactBigUint, HostEntropySource, ProbabilisticPromotionEvidence, ProofEscalationJob,
    RiskAllocation, RiskAuditRecord, RiskLedger, RiskLedgerError, RiskLedgerReplaySummary,
    RiskPolicySpec, PR36_RISK_AUDIT_KEYS,
};

pub const ACTIVATION_AUDIT_SPLIT: &str = "godel_activation";

pub fn compute_archive_root(entries: &[AdmitEntry]) -> Hash {
    let mut buf = Vec::with_capacity(32 + entries.len() * 128);
    buf.extend_from_slice(b"wrela.archive_root.v2");
    buf.extend_from_slice(&(entries.len() as u64).to_le_bytes());
    for entry in entries {
        buf.extend_from_slice(&entry.entry_id.to_le_bytes());
        buf.extend_from_slice(&entry.thm_hash);
        buf.extend_from_slice(&entry.proof_hash);
        let rel = entry.relationship.format_cli();
        buf.extend_from_slice(&(rel.len() as u64).to_le_bytes());
        buf.extend_from_slice(rel.as_bytes());
    }
    sha256(&buf)
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ActivationSnapshot {
    pub snapshot_id: Hash,
    pub active_module_hash: Hash,
    pub active_policy_hash: Hash,
    pub search_cursor: u64,
    pub remaining_horizon: u64,
    pub archive_entries: usize,
    pub archive_root: Hash,
}

impl ActivationSnapshot {
    pub fn compute_snapshot_id(
        active_module_hash: &Hash,
        active_policy_hash: &Hash,
        search_cursor: u64,
        remaining_horizon: u64,
        archive_entries: usize,
        archive_root: &Hash,
    ) -> Hash {
        let mut buf = Vec::with_capacity(160);
        buf.extend_from_slice(b"wrela.activation_snapshot.v1");
        buf.extend_from_slice(active_module_hash);
        buf.extend_from_slice(active_policy_hash);
        buf.extend_from_slice(&search_cursor.to_le_bytes());
        buf.extend_from_slice(&remaining_horizon.to_le_bytes());
        buf.extend_from_slice(&(archive_entries as u64).to_le_bytes());
        buf.extend_from_slice(archive_root);
        sha256(&buf)
    }

    pub fn new(
        active_module_hash: Hash,
        active_policy_hash: Hash,
        search_cursor: u64,
        remaining_horizon: u64,
        archive_entries: usize,
        archive_root: Hash,
    ) -> Self {
        let snapshot_id = Self::compute_snapshot_id(
            &active_module_hash,
            &active_policy_hash,
            search_cursor,
            remaining_horizon,
            archive_entries,
            &archive_root,
        );
        Self {
            snapshot_id,
            active_module_hash,
            active_policy_hash,
            search_cursor,
            remaining_horizon,
            archive_entries,
            archive_root,
        }
    }

    pub fn from_core(
        core: &Core,
        active_module_hash: Hash,
        active_policy_hash: Hash,
        search_cursor: u64,
        remaining_horizon: u64,
    ) -> Self {
        let archive_entries = core.entries().len();
        let archive_root = compute_archive_root(core.entries());
        Self::new(
            active_module_hash,
            active_policy_hash,
            search_cursor,
            remaining_horizon,
            archive_entries,
            archive_root,
        )
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RolloutDeployment {
    pub check_overhead_fuel: u64,
    pub search_step_fuel: u64,
    pub cert_check_fuel: u64,
    pub migration_fuel: u64,
    pub install_fuel: u64,
    pub workload_cost_per_job: u64,
    pub job_reward: u64,
}

impl RolloutDeployment {
    pub const fn eff_check_overhead_fuel(&self) -> u64 {
        if self.check_overhead_fuel == 0 {
            1
        } else {
            self.check_overhead_fuel
        }
    }

    pub const fn eff_job_reward(&self) -> u64 {
        if self.job_reward == 0 {
            1
        } else {
            self.job_reward
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RolloutWorker {
    pub cost_per_sweep: u64,
    pub jobs_per_sweep: u64,
    pub safe: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum CostBoundMode {
    Point,
    WorstCaseUpper,
    BestCaseLower,
}

impl RolloutWorker {
    pub const fn per_job(cost_per_job: u64, safe: bool) -> Self {
        Self {
            cost_per_sweep: cost_per_job,
            jobs_per_sweep: 1,
            safe,
        }
    }

    pub const fn per_sweep(cost_per_sweep: u64, jobs_per_sweep: u64, safe: bool) -> Self {
        Self {
            cost_per_sweep,
            jobs_per_sweep,
            safe,
        }
    }

    pub const fn frozen_jobs(&self, fuel: u64, job_reward: u64) -> u64 {
        self.frozen_jobs_with_cost(fuel, job_reward, self.cost_per_sweep)
    }

    const fn frozen_jobs_with_cost(&self, fuel: u64, job_reward: u64, effective_cost: u64) -> u64 {
        if effective_cost == 0 || self.jobs_per_sweep == 0 {
            return 0;
        }
        let jobs = (fuel as u128).saturating_mul(self.jobs_per_sweep as u128)
            / (effective_cost as u128);
        let rewarded = jobs.saturating_mul(job_reward as u128);
        if rewarded > u64::MAX as u128 {
            u64::MAX
        } else {
            rewarded as u64
        }
    }

    const fn frozen_jobs_bounded(
        &self,
        fuel: u64,
        job_reward: u64,
        mode: CostBoundMode,
        alpha_bps: u32,
    ) -> u64 {
        let eff_cost = match mode {
            CostBoundMode::Point => self.cost_per_sweep,
            CostBoundMode::WorstCaseUpper => cost_interval_bounds(self.cost_per_sweep, alpha_bps).1,
            CostBoundMode::BestCaseLower => cost_interval_bounds(self.cost_per_sweep, alpha_bps).0,
        };
        self.frozen_jobs_with_cost(fuel, job_reward, eff_cost)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RolloutSearchPolicy {
    pub policy_id: u64,
    pub order: Vec<u64>,
    pub prior_weights: Vec<u64>,
    pub step_cost: u64,
    pub search_budget_cap: usize,
}

impl RolloutSearchPolicy {
    pub fn halted(policy_id: u64) -> Self {
        Self {
            policy_id,
            order: Vec::new(),
            prior_weights: Vec::new(),
            step_cost: 1,
            search_budget_cap: 0,
        }
    }

    pub fn is_well_formed(&self) -> bool {
        self.step_cost > 0 && self.prior_weights.len() == self.order.len()
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RolloutPatchSpec {
    WorkerUpgrade {
        new_worker: RolloutWorker,
        install_cost: u64,
        migration_cost: u64,
        proof_check_cost: u64,
        next_policy: Option<RolloutSearchPolicy>,
    },
    PolicySelfUpgrade {
        new_policy: RolloutSearchPolicy,
        install_cost: u64,
        proof_check_cost: u64,
    },
}

impl RolloutPatchSpec {
    pub const fn apply_cost(&self) -> u64 {
        match self {
            Self::WorkerUpgrade {
                install_cost,
                migration_cost,
                proof_check_cost,
                ..
            } => proof_check_cost
                .saturating_add(*migration_cost)
                .saturating_add(*install_cost),
            Self::PolicySelfUpgrade {
                install_cost,
                proof_check_cost,
                ..
            } => proof_check_cost.saturating_add(*install_cost),
        }
    }

    pub fn is_safe(&self, current_worker: &RolloutWorker) -> bool {
        match self {
            Self::WorkerUpgrade {
                new_worker,
                next_policy,
                ..
            } => {
                current_worker.cost_per_sweep > 0
                    && current_worker.jobs_per_sweep > 0
                    && new_worker.safe
                    && new_worker.cost_per_sweep > 0
                    && new_worker.jobs_per_sweep > 0
                    && next_policy
                        .as_ref()
                        .is_none_or(RolloutSearchPolicy::is_well_formed)
            }
            Self::PolicySelfUpgrade { new_policy, .. } => {
                current_worker.safe && new_policy.is_well_formed()
            }
        }
    }

    fn apply_state(
        &self,
        worker: &RolloutWorker,
        policy: &RolloutSearchPolicy,
        cursor: usize,
    ) -> (RolloutWorker, RolloutSearchPolicy, usize) {
        match self {
            Self::WorkerUpgrade {
                new_worker,
                next_policy,
                ..
            } => match next_policy {
                Some(new_pol) => (*new_worker, new_pol.clone(), 0),
                None => (*new_worker, policy.clone(), cursor),
            },
            Self::PolicySelfUpgrade { new_policy, .. } => (*worker, new_policy.clone(), 0),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RolloutOutcome {
    pub install_now: u64,
    pub continue_current: u64,
    pub frozen_baseline: u64,
    pub check_overhead_charged: u64,
    pub horizon: u64,
}

impl RolloutOutcome {
    pub const fn install_strictly_better(&self) -> bool {
        self.install_now > self.continue_current
    }

    pub fn check_overhead_ratio(&self) -> f64 {
        if self.horizon == 0 {
            1.0
        } else {
            self.check_overhead_charged as f64 / self.horizon as f64
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct IntervalRolloutOutcome {
    pub point: RolloutOutcome,
    pub install_now_lower_bound: u64,
    pub continue_current_upper_bound: u64,
    pub alpha_bps: u32,
    pub snapshot_hash: Hash,
}

impl IntervalRolloutOutcome {
    /// Strict interval dominance: `V_D_lower(installNow(p)) > V_D_upper(continueCurrentPolicy)`.
    pub const fn interval_strictly_dominates(&self) -> bool {
        self.install_now_lower_bound > self.continue_current_upper_bound
    }

    /// Exact PR-36 expected continuation utility dominance under PR-32's calibrated error band:
    /// `(1 - eps) * V_D_lower(installNow) - eps * L_bug > V_D_upper(continueCurrentPolicy)`.
    pub fn expected_utility_strictly_dominates(
        &self,
        l_bug: u64,
        eps: &DyadicRisk,
    ) -> Result<bool, RiskLedgerError> {
        expected_continuation_utility_dominates_u64(
            self.install_now_lower_bound,
            self.continue_current_upper_bound,
            l_bug,
            eps,
        )
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ContinuationRollout {
    pub current_worker: RolloutWorker,
    pub current_policy: RolloutSearchPolicy,
    pub candidate_patch: RolloutPatchSpec,
    pub catalog: BTreeMap<u64, RolloutPatchSpec>,
}

impl ContinuationRollout {
    pub fn for_worker_upgrade(
        incumbent_sweep_fuel: u64,
        challenger_sweep_fuel: u64,
        jobs_per_sweep: u64,
        proof_check_cost: u64,
        migration_cost: u64,
        install_cost: u64,
    ) -> Self {
        Self {
            current_worker: RolloutWorker::per_sweep(incumbent_sweep_fuel, jobs_per_sweep, true),
            current_policy: RolloutSearchPolicy::halted(0),
            candidate_patch: RolloutPatchSpec::WorkerUpgrade {
                new_worker: RolloutWorker::per_sweep(challenger_sweep_fuel, jobs_per_sweep, true),
                install_cost,
                migration_cost,
                proof_check_cost,
                next_policy: Some(RolloutSearchPolicy::halted(1)),
            },
            catalog: BTreeMap::new(),
        }
    }

    pub fn evaluate(
        &self,
        deployment: &RolloutDeployment,
        snapshot: &ActivationSnapshot,
    ) -> RolloutOutcome {
        let horizon = snapshot.remaining_horizon;
        let chk = deployment.eff_check_overhead_fuel();
        if horizon < chk {
            return RolloutOutcome {
                install_now: 0,
                continue_current: 0,
                frozen_baseline: 0,
                check_overhead_charged: horizon,
                horizon,
            };
        }

        let after_check = horizon - chk;
        let reward = deployment.eff_job_reward();
        let frozen_baseline = self.current_worker.frozen_jobs(after_check, reward);

        let mut cont_nodes = MAX_ROLLOUT_NODES;
        let continue_current = eval_rollout(
            deployment,
            &self.current_worker,
            &self.current_policy,
            snapshot.search_cursor as usize,
            after_check,
            &self.catalog,
            0,
            &mut cont_nodes,
        );

        let app_cost = self.candidate_patch.apply_cost();
        let install_now = if app_cost <= after_check {
            let (w_next, pol_next, cursor_next) = self.candidate_patch.apply_state(
                &self.current_worker,
                &self.current_policy,
                snapshot.search_cursor as usize,
            );
            let mut inst_nodes = MAX_ROLLOUT_NODES;
            eval_rollout(
                deployment,
                &w_next,
                &pol_next,
                cursor_next,
                after_check - app_cost,
                &self.catalog,
                0,
                &mut inst_nodes,
            )
        } else {
            0
        };

        RolloutOutcome {
            install_now,
            continue_current,
            frozen_baseline,
            check_overhead_charged: chk,
            horizon,
        }
    }

    /// Evaluates conservative continuation utility interval bounds under a pinned
    /// `CalibratedErrorBand` (`[C / (1 + alpha), C * (1 + alpha)]`):
    /// - `install_now_lower_bound` uses worst-case upper worker costs (`<= point.install_now`)
    /// - `continue_current_upper_bound` uses best-case lower worker costs (`>= point.continue_current`)
    pub fn evaluate_with_band(
        &self,
        deployment: &RolloutDeployment,
        snapshot: &ActivationSnapshot,
        band: &CalibratedErrorBand,
    ) -> IntervalRolloutOutcome {
        let point = self.evaluate(deployment, snapshot);
        if band.alpha_bps == 0 {
            return IntervalRolloutOutcome {
                point,
                install_now_lower_bound: point.install_now,
                continue_current_upper_bound: point.continue_current,
                alpha_bps: 0,
                snapshot_hash: band.snapshot_hash,
            };
        }
        let horizon = snapshot.remaining_horizon;
        let chk = deployment.eff_check_overhead_fuel();
        if horizon < chk {
            return IntervalRolloutOutcome {
                point,
                install_now_lower_bound: 0,
                continue_current_upper_bound: 0,
                alpha_bps: band.alpha_bps,
                snapshot_hash: band.snapshot_hash,
            };
        }

        let after_check = horizon - chk;
        let mut cont_nodes = MAX_ROLLOUT_NODES;
        let continue_current_upper_bound = eval_rollout_bounded(
            deployment,
            &self.current_worker,
            &self.current_policy,
            snapshot.search_cursor as usize,
            after_check,
            &self.catalog,
            0,
            &mut cont_nodes,
            CostBoundMode::BestCaseLower,
            band.alpha_bps,
        )
        .max(point.continue_current);

        let app_cost = self.candidate_patch.apply_cost();
        let install_now_lower_bound = if app_cost <= after_check {
            let (w_next, pol_next, cursor_next) = self.candidate_patch.apply_state(
                &self.current_worker,
                &self.current_policy,
                snapshot.search_cursor as usize,
            );
            let mut inst_nodes = MAX_ROLLOUT_NODES;
            eval_rollout_bounded(
                deployment,
                &w_next,
                &pol_next,
                cursor_next,
                after_check - app_cost,
                &self.catalog,
                0,
                &mut inst_nodes,
                CostBoundMode::WorstCaseUpper,
                band.alpha_bps,
            )
            .min(point.install_now)
        } else {
            0
        };

        IntervalRolloutOutcome {
            point,
            install_now_lower_bound,
            continue_current_upper_bound,
            alpha_bps: band.alpha_bps,
            snapshot_hash: band.snapshot_hash,
        }
    }
}

const MAX_ROLLOUT_DEPTH: usize = 256;
const MAX_ROLLOUT_NODES: usize = 65_536;

#[allow(clippy::too_many_arguments)]
fn eval_rollout(
    deployment: &RolloutDeployment,
    worker: &RolloutWorker,
    policy: &RolloutSearchPolicy,
    cursor: usize,
    fuel: u64,
    catalog: &BTreeMap<u64, RolloutPatchSpec>,
    depth: usize,
    nodes: &mut usize,
) -> u64 {
    eval_rollout_bounded(
        deployment,
        worker,
        policy,
        cursor,
        fuel,
        catalog,
        depth,
        nodes,
        CostBoundMode::Point,
        0,
    )
}

#[allow(clippy::too_many_arguments)]
fn eval_rollout_bounded(
    deployment: &RolloutDeployment,
    worker: &RolloutWorker,
    policy: &RolloutSearchPolicy,
    cursor: usize,
    fuel: u64,
    catalog: &BTreeMap<u64, RolloutPatchSpec>,
    depth: usize,
    nodes: &mut usize,
    bound_mode: CostBoundMode,
    alpha_bps: u32,
) -> u64 {
    let reward = deployment.eff_job_reward();
    if depth >= MAX_ROLLOUT_DEPTH || *nodes == 0 {
        return worker.frozen_jobs_bounded(fuel, reward, bound_mode, alpha_bps);
    }
    *nodes -= 1;
    if cursor >= policy.search_budget_cap {
        return worker.frozen_jobs_bounded(fuel, reward, bound_mode, alpha_bps);
    }
    let Some(&cand_id) = policy.order.get(cursor) else {
        return worker.frozen_jobs_bounded(fuel, reward, bound_mode, alpha_bps);
    };
    let probe_cost = policy.step_cost.max(1);
    if fuel < probe_cost {
        return worker.frozen_jobs_bounded(fuel, reward, bound_mode, alpha_bps);
    }
    let rem1 = fuel - probe_cost;
    let Some(candidate) = catalog.get(&cand_id) else {
        return eval_rollout_bounded(
            deployment,
            worker,
            policy,
            cursor + 1,
            rem1,
            catalog,
            depth + 1,
            nodes,
            bound_mode,
            alpha_bps,
        );
    };

    let chk = deployment.eff_check_overhead_fuel();
    if rem1 < chk {
        return worker.frozen_jobs_bounded(rem1, reward, bound_mode, alpha_bps);
    }
    let rem2 = rem1 - chk;
    let cont_val = eval_rollout_bounded(
        deployment,
        worker,
        policy,
        cursor + 1,
        rem2,
        catalog,
        depth + 1,
        nodes,
        bound_mode,
        alpha_bps,
    );
    let app_cost = candidate.apply_cost();
    if candidate.is_safe(worker) && app_cost <= rem2 {
        let (w_next, pol_next, cursor_next) = candidate.apply_state(worker, policy, cursor + 1);
        let inst_val = eval_rollout_bounded(
            deployment,
            &w_next,
            &pol_next,
            cursor_next,
            rem2 - app_cost,
            catalog,
            depth + 1,
            nodes,
            bound_mode,
            alpha_bps,
        );
        if inst_val > cont_val {
            inst_val
        } else {
            cont_val
        }
    } else {
        cont_val
    }
}

#[allow(clippy::too_many_arguments)]
fn trace_eval_rollout_point_leaf(
    deployment: &RolloutDeployment,
    worker: &RolloutWorker,
    policy: &RolloutSearchPolicy,
    cursor: usize,
    fuel: u64,
    extra_spent: u64,
    catalog: &BTreeMap<u64, RolloutPatchSpec>,
    depth: usize,
    nodes: &mut usize,
) -> (RolloutWorker, u64, u64) {
    let reward = deployment.eff_job_reward();
    if depth >= MAX_ROLLOUT_DEPTH || *nodes == 0 {
        return (*worker, extra_spent, worker.frozen_jobs(fuel, reward));
    }
    *nodes -= 1;
    if cursor >= policy.search_budget_cap {
        return (*worker, extra_spent, worker.frozen_jobs(fuel, reward));
    }
    let Some(&cand_id) = policy.order.get(cursor) else {
        return (*worker, extra_spent, worker.frozen_jobs(fuel, reward));
    };
    let probe_cost = policy.step_cost.max(1);
    if fuel < probe_cost {
        return (*worker, extra_spent, worker.frozen_jobs(fuel, reward));
    }
    let rem1 = fuel - probe_cost;
    let spent1 = extra_spent.saturating_add(probe_cost);
    let Some(candidate) = catalog.get(&cand_id) else {
        return trace_eval_rollout_point_leaf(
            deployment,
            worker,
            policy,
            cursor + 1,
            rem1,
            spent1,
            catalog,
            depth + 1,
            nodes,
        );
    };

    let chk = deployment.eff_check_overhead_fuel();
    if rem1 < chk {
        return (*worker, spent1, worker.frozen_jobs(rem1, reward));
    }
    let rem2 = rem1 - chk;
    let spent2 = spent1.saturating_add(chk);
    let cont_leaf = trace_eval_rollout_point_leaf(
        deployment,
        worker,
        policy,
        cursor + 1,
        rem2,
        spent2,
        catalog,
        depth + 1,
        nodes,
    );
    let app_cost = candidate.apply_cost();
    if candidate.is_safe(worker) && app_cost <= rem2 {
        let (w_next, pol_next, cursor_next) = candidate.apply_state(worker, policy, cursor + 1);
        let inst_leaf = trace_eval_rollout_point_leaf(
            deployment,
            &w_next,
            &pol_next,
            cursor_next,
            rem2 - app_cost,
            spent2.saturating_add(app_cost),
            catalog,
            depth + 1,
            nodes,
        );
        if inst_leaf.2 > cont_leaf.2 {
            inst_leaf
        } else {
            cont_leaf
        }
    } else {
        cont_leaf
    }
}

fn build_switch_rollout_proof_spec(
    deployment: &RolloutDeployment,
    rollout: &ContinuationRollout,
    snapshot: &ActivationSnapshot,
    params: &SwitchGateInstanceParams,
) -> Option<SwitchRolloutProofSpec> {
    let hor = snapshot.remaining_horizon;
    let chk = deployment.eff_check_overhead_fuel();
    if hor < chk {
        return None;
    }
    let after_check = hor - chk;
    let app_cost = rollout.candidate_patch.apply_cost();
    if app_cost > after_check {
        return None;
    }
    let mut cont_nodes = MAX_ROLLOUT_NODES;
    let (cur_leaf, cont_extra, cont_val) = trace_eval_rollout_point_leaf(
        deployment,
        &rollout.current_worker,
        &rollout.current_policy,
        snapshot.search_cursor as usize,
        after_check,
        0,
        &rollout.catalog,
        0,
        &mut cont_nodes,
    );
    let (w_next, pol_next, cursor_next) = rollout.candidate_patch.apply_state(
        &rollout.current_worker,
        &rollout.current_policy,
        snapshot.search_cursor as usize,
    );
    let mut inst_nodes = MAX_ROLLOUT_NODES;
    let (cand_leaf, inst_extra, inst_val) = trace_eval_rollout_point_leaf(
        deployment,
        &w_next,
        &pol_next,
        cursor_next,
        after_check - app_cost,
        0,
        &rollout.catalog,
        0,
        &mut inst_nodes,
    );
    if cont_val != params.continue_current_value || inst_val != params.install_now_value {
        return None;
    }
    if cur_leaf.cost_per_sweep == 0
        || cur_leaf.jobs_per_sweep == 0
        || cand_leaf.cost_per_sweep == 0
        || cand_leaf.jobs_per_sweep == 0
    {
        return None;
    }
    let spec = SwitchRolloutProofSpec {
        prev_snapshot_id: params.prev_snapshot_id,
        prev_module_hash: params.prev_module_hash,
        prev_policy_hash: params.prev_policy_hash,
        candidate_module_hash: params.candidate_module_hash,
        patch_hash: params.patch_hash,
        cert_digest: params.cert_digest,
        search_cursor: params.search_cursor,
        remaining_horizon: params.remaining_horizon,
        check_overhead_fuel: params.check_overhead_fuel,
        install_apply_cost: params.install_apply_cost,
        install_extra_cost: inst_extra,
        candidate_jobs_per_sweep: cand_leaf.jobs_per_sweep,
        candidate_cost_per_sweep: cand_leaf.cost_per_sweep,
        continue_extra_cost: cont_extra,
        current_jobs_per_sweep: cur_leaf.jobs_per_sweep,
        current_cost_per_sweep: cur_leaf.cost_per_sweep,
        job_reward: deployment.eff_job_reward(),
        proven_install_lower_bound: params.proven_install_lower_bound,
        proven_continue_upper_bound: params.proven_continue_upper_bound,
        migration_verified: params.migration_verified,
        is_policy_self_upgrade: params.is_policy_self_upgrade,
    };
    if spec.eval_install_now() == Some(u128::from(params.install_now_value))
        && spec.eval_continue_current() == Some(u128::from(params.continue_current_value))
    {
        Some(spec)
    } else {
        None
    }
}

fn admit_live_eval_rollout_switch_thm(
    core: &mut Core,
    deployment: &RolloutDeployment,
    rollout: &ContinuationRollout,
    snapshot: &ActivationSnapshot,
    switch_params: &SwitchGateInstanceParams,
) -> Result<Hash, ActivationError> {
    let thm_hash = if let Some(spec) =
        build_switch_rollout_proof_spec(deployment, rollout, snapshot, switch_params)
    {
        let (_rollout_thm, gate_thm) =
            admit_eval_rollout_and_gate_claim(core, &spec, switch_params).map_err(|e| {
                ActivationError::CoreAdmitFailed(format!(
                    "admit evalRollout switch gate theorem failed: {e}"
                ))
            })?;
        gate_thm
    } else {
        admit_switch_gate_instance(core, switch_params).map_err(|e| {
            ActivationError::CoreAdmitFailed(format!("admit switch gate theorem failed: {e}"))
        })?
    };
    verify_switch_gate_claim(core, switch_params, thm_hash).map_err(|e| {
        ActivationError::CoreAdmitFailed(format!("verify admitted switch gate theorem failed: {e}"))
    })?;
    Ok(thm_hash)
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PatchKind {
    WorkerUpgrade,
    PolicySelfUpgrade { new_prior_order: Vec<u64> },
}

impl PatchKind {
    pub const fn tag(&self) -> &'static str {
        match self {
            Self::WorkerUpgrade => "worker_upgrade",
            Self::PolicySelfUpgrade { .. } => "policy_self_upgrade",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MigrationProofStatus {
    NotRequired,
    Verified {
        migration_hash: Hash,
        thm_hash: Hash,
    },
    Unverified,
}

impl MigrationProofStatus {
    pub const fn tag_byte(&self) -> u8 {
        match self {
            Self::NotRequired => 1,
            Self::Verified { .. } => 2,
            Self::Unverified => 0,
        }
    }

    pub const fn thm_hash(&self) -> Option<Hash> {
        match self {
            Self::Verified { thm_hash, .. } => Some(*thm_hash),
            Self::NotRequired | Self::Unverified => None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ActivationPatch {
    pub candidate_module_hash: Hash,
    pub label: String,
    pub kind: PatchKind,
    pub migration_status: MigrationProofStatus,
}

impl ActivationPatch {
    pub fn patch_hash(&self) -> Hash {
        let mut buf = Vec::with_capacity(128 + self.label.len());
        buf.extend_from_slice(b"wrela.activation_patch.v1");
        buf.extend_from_slice(&self.candidate_module_hash);
        buf.extend_from_slice(&(self.label.len() as u64).to_le_bytes());
        buf.extend_from_slice(self.label.as_bytes());
        match &self.kind {
            PatchKind::WorkerUpgrade => {
                buf.push(1);
            }
            PatchKind::PolicySelfUpgrade { new_prior_order } => {
                buf.push(2);
                buf.extend_from_slice(&(new_prior_order.len() as u64).to_le_bytes());
                for &id in new_prior_order {
                    buf.extend_from_slice(&id.to_le_bytes());
                }
            }
        }
        buf.push(self.migration_status.tag_byte());
        if let MigrationProofStatus::Verified {
            migration_hash,
            thm_hash,
        } = self.migration_status
        {
            buf.extend_from_slice(&migration_hash);
            buf.extend_from_slice(&thm_hash);
        }
        sha256(&buf)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SwitchCertificate {
    pub expected_snapshot_id: Hash,
    pub expected_cursor: u64,
    pub expected_horizon: u64,
    pub patch_hash: Hash,
    pub proven_install_lower_bound: u64,
    pub proven_continue_upper_bound: u64,
    pub cert_digest: Hash,
}

impl SwitchCertificate {
    pub fn compute_digest(
        expected_snapshot_id: &Hash,
        expected_cursor: u64,
        expected_horizon: u64,
        patch_hash: &Hash,
        migration_tag: u8,
        proven_install_lower_bound: u64,
        proven_continue_upper_bound: u64,
    ) -> Hash {
        let mut buf = Vec::with_capacity(128);
        buf.extend_from_slice(b"wrela.switch_cert.v1");
        buf.extend_from_slice(expected_snapshot_id);
        buf.extend_from_slice(&expected_cursor.to_le_bytes());
        buf.extend_from_slice(&expected_horizon.to_le_bytes());
        buf.extend_from_slice(patch_hash);
        buf.push(migration_tag);
        buf.extend_from_slice(&proven_install_lower_bound.to_le_bytes());
        buf.extend_from_slice(&proven_continue_upper_bound.to_le_bytes());
        sha256(&buf)
    }

    #[allow(clippy::too_many_arguments)]
    pub fn compute_digest_v2(
        expected_snapshot_id: &Hash,
        expected_cursor: u64,
        expected_horizon: u64,
        patch_hash: &Hash,
        migration_tag: u8,
        proven_install_lower_bound: u64,
        proven_continue_upper_bound: u64,
        obligation_digest: &Hash,
    ) -> Hash {
        let mut buf = Vec::with_capacity(160);
        buf.extend_from_slice(b"wrela.switch_cert.v2");
        buf.extend_from_slice(expected_snapshot_id);
        buf.extend_from_slice(&expected_cursor.to_le_bytes());
        buf.extend_from_slice(&expected_horizon.to_le_bytes());
        buf.extend_from_slice(patch_hash);
        buf.push(migration_tag);
        buf.extend_from_slice(&proven_install_lower_bound.to_le_bytes());
        buf.extend_from_slice(&proven_continue_upper_bound.to_le_bytes());
        buf.extend_from_slice(obligation_digest);
        sha256(&buf)
    }

    pub fn compute_cold_install_digest(
        expected_snapshot_id: &Hash,
        expected_cursor: u64,
        expected_horizon: u64,
        patch_hash: &Hash,
        migration_tag: u8,
        obligation_digest: &Hash,
    ) -> Hash {
        let mut buf = Vec::with_capacity(144);
        buf.extend_from_slice(b"wrela.cold_install_cert.v1");
        buf.extend_from_slice(expected_snapshot_id);
        buf.extend_from_slice(&expected_cursor.to_le_bytes());
        buf.extend_from_slice(&expected_horizon.to_le_bytes());
        buf.extend_from_slice(patch_hash);
        buf.push(migration_tag);
        buf.extend_from_slice(obligation_digest);
        sha256(&buf)
    }

    pub fn compute_risk_fallback_digest(
        expected_snapshot_id: &Hash,
        expected_cursor: u64,
        expected_horizon: u64,
        patch_hash: &Hash,
        migration_tag: u8,
        risk_policy_hash: &Hash,
        escalation_job_id: &Hash,
    ) -> Hash {
        let mut buf = Vec::with_capacity(176);
        buf.extend_from_slice(b"wrela.risk_fallback_cert.v1");
        buf.extend_from_slice(expected_snapshot_id);
        buf.extend_from_slice(&expected_cursor.to_le_bytes());
        buf.extend_from_slice(&expected_horizon.to_le_bytes());
        buf.extend_from_slice(patch_hash);
        buf.push(migration_tag);
        buf.extend_from_slice(risk_policy_hash);
        buf.extend_from_slice(escalation_job_id);
        sha256(&buf)
    }

    #[allow(clippy::too_many_arguments)]
    pub fn compute_digest_with_anchor(
        expected_snapshot_id: &Hash,
        expected_cursor: u64,
        expected_horizon: u64,
        patch_hash: &Hash,
        migration_tag: u8,
        proven_install_lower_bound: u64,
        proven_continue_upper_bound: u64,
        utility_anchor_digest: &Hash,
        obligation_digest: Option<&Hash>,
    ) -> Hash {
        let mut buf = Vec::with_capacity(208);
        buf.extend_from_slice(b"wrela.switch_cert.v3");
        buf.extend_from_slice(expected_snapshot_id);
        buf.extend_from_slice(&expected_cursor.to_le_bytes());
        buf.extend_from_slice(&expected_horizon.to_le_bytes());
        buf.extend_from_slice(patch_hash);
        buf.push(migration_tag);
        buf.extend_from_slice(&proven_install_lower_bound.to_le_bytes());
        buf.extend_from_slice(&proven_continue_upper_bound.to_le_bytes());
        buf.extend_from_slice(utility_anchor_digest);
        match obligation_digest {
            Some(ob) => {
                buf.push(1);
                buf.extend_from_slice(ob);
            }
            None => buf.push(0),
        }
        sha256(&buf)
    }

    pub fn issue_with_pinned_anchor(
        snapshot: &ActivationSnapshot,
        patch: &ActivationPatch,
        outcome: &RolloutOutcome,
        anchor: &PinnedUtilityAnchor,
        obligation: Option<&Obligation>,
    ) -> Result<Self, ObligationError> {
        Self::issue_with_bounds_and_pinned_anchor(
            snapshot,
            patch,
            outcome.install_now,
            outcome.continue_current,
            anchor,
            obligation,
        )
    }

    pub fn issue_with_pinned_anchor_and_band(
        snapshot: &ActivationSnapshot,
        patch: &ActivationPatch,
        interval: &IntervalRolloutOutcome,
        anchor: &PinnedUtilityAnchor,
        obligation: Option<&Obligation>,
    ) -> Result<Self, ObligationError> {
        Self::issue_with_bounds_and_pinned_anchor(
            snapshot,
            patch,
            interval.install_now_lower_bound,
            interval.continue_current_upper_bound,
            anchor,
            obligation,
        )
    }

    pub fn issue_with_bounds_and_pinned_anchor(
        snapshot: &ActivationSnapshot,
        patch: &ActivationPatch,
        proven_install_lower_bound: u64,
        proven_continue_upper_bound: u64,
        anchor: &PinnedUtilityAnchor,
        obligation: Option<&Obligation>,
    ) -> Result<Self, ObligationError> {
        let patch_hash = patch.patch_hash();
        let ob_digest = match obligation {
            Some(ob) => Some(ob.digest()?),
            None => None,
        };
        let cert_digest = Self::compute_digest_with_anchor(
            &snapshot.snapshot_id,
            snapshot.search_cursor,
            snapshot.remaining_horizon,
            &patch_hash,
            patch.migration_status.tag_byte(),
            proven_install_lower_bound,
            proven_continue_upper_bound,
            &anchor.anchor_digest,
            ob_digest.as_ref(),
        );
        Ok(Self {
            expected_snapshot_id: snapshot.snapshot_id,
            expected_cursor: snapshot.search_cursor,
            expected_horizon: snapshot.remaining_horizon,
            patch_hash,
            proven_install_lower_bound,
            proven_continue_upper_bound,
            cert_digest,
        })
    }

    pub fn issue(
        snapshot: &ActivationSnapshot,
        patch: &ActivationPatch,
        outcome: &RolloutOutcome,
    ) -> Self {
        Self::issue_with_bounds(
            snapshot,
            patch,
            outcome.install_now,
            outcome.continue_current,
        )
    }

    pub fn issue_with_obligation(
        snapshot: &ActivationSnapshot,
        patch: &ActivationPatch,
        outcome: &RolloutOutcome,
        obligation: &Obligation,
    ) -> Result<Self, ObligationError> {
        Self::issue_with_bounds_and_obligation(
            snapshot,
            patch,
            outcome.install_now,
            outcome.continue_current,
            obligation,
        )
    }

    pub fn issue_with_bounds_and_obligation(
        snapshot: &ActivationSnapshot,
        patch: &ActivationPatch,
        proven_install_lower_bound: u64,
        proven_continue_upper_bound: u64,
        obligation: &Obligation,
    ) -> Result<Self, ObligationError> {
        let patch_hash = patch.patch_hash();
        let obligation_digest = obligation.digest()?;
        let cert_digest = Self::compute_digest_v2(
            &snapshot.snapshot_id,
            snapshot.search_cursor,
            snapshot.remaining_horizon,
            &patch_hash,
            patch.migration_status.tag_byte(),
            proven_install_lower_bound,
            proven_continue_upper_bound,
            &obligation_digest,
        );
        Ok(Self {
            expected_snapshot_id: snapshot.snapshot_id,
            expected_cursor: snapshot.search_cursor,
            expected_horizon: snapshot.remaining_horizon,
            patch_hash,
            proven_install_lower_bound,
            proven_continue_upper_bound,
            cert_digest,
        })
    }

    pub fn issue_with_band(
        snapshot: &ActivationSnapshot,
        patch: &ActivationPatch,
        outcome: &IntervalRolloutOutcome,
    ) -> Self {
        Self::issue_with_bounds(
            snapshot,
            patch,
            outcome.install_now_lower_bound,
            outcome.continue_current_upper_bound,
        )
    }

    pub fn issue_with_band_and_obligation(
        snapshot: &ActivationSnapshot,
        patch: &ActivationPatch,
        outcome: &IntervalRolloutOutcome,
        obligation: &Obligation,
    ) -> Result<Self, ObligationError> {
        Self::issue_with_bounds_and_obligation(
            snapshot,
            patch,
            outcome.install_now_lower_bound,
            outcome.continue_current_upper_bound,
            obligation,
        )
    }

    pub fn issue_with_band_and_pinned_anchor(
        snapshot: &ActivationSnapshot,
        patch: &ActivationPatch,
        outcome: &IntervalRolloutOutcome,
        anchor: &PinnedUtilityAnchor,
        obligation: Option<&Obligation>,
    ) -> Result<Self, ObligationError> {
        Self::issue_with_bounds_and_pinned_anchor(
            snapshot,
            patch,
            outcome.install_now_lower_bound,
            outcome.continue_current_upper_bound,
            anchor,
            obligation,
        )
    }

    pub fn issue_with_bounds(
        snapshot: &ActivationSnapshot,
        patch: &ActivationPatch,
        proven_install_lower_bound: u64,
        proven_continue_upper_bound: u64,
    ) -> Self {
        let patch_hash = patch.patch_hash();
        let cert_digest = Self::compute_digest(
            &snapshot.snapshot_id,
            snapshot.search_cursor,
            snapshot.remaining_horizon,
            &patch_hash,
            patch.migration_status.tag_byte(),
            proven_install_lower_bound,
            proven_continue_upper_bound,
        );
        Self {
            expected_snapshot_id: snapshot.snapshot_id,
            expected_cursor: snapshot.search_cursor,
            expected_horizon: snapshot.remaining_horizon,
            patch_hash,
            proven_install_lower_bound,
            proven_continue_upper_bound,
            cert_digest,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ActivationError {
    StaleSnapshot,
    StaleCursor,
    StaleHorizon,
    PatchHashMismatch,
    ForgedCertificate,
    UnverifiedMigration,
    ContinuationNotBetter {
        install_now: u64,
        continue_current: u64,
    },
    CoreAdmitFailed(String),
    RiskLedger(RiskLedgerError),
}

impl From<RiskLedgerError> for ActivationError {
    fn from(e: RiskLedgerError) -> Self {
        Self::RiskLedger(e)
    }
}

impl fmt::Display for ActivationError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::StaleSnapshot => write!(f, "stale activation snapshot"),
            Self::StaleCursor => write!(f, "stale search cursor"),
            Self::StaleHorizon => write!(f, "stale remaining horizon"),
            Self::PatchHashMismatch => write!(f, "patch hash mismatch"),
            Self::ForgedCertificate => write!(f, "forged or inconsistent switch certificate"),
            Self::UnverifiedMigration => write!(f, "unverified migration or missing proof"),
            Self::ContinuationNotBetter {
                install_now,
                continue_current,
            } => write!(
                f,
                "continuation not strictly better: install_now={install_now} <= continue_current={continue_current}"
            ),
            Self::CoreAdmitFailed(msg) => write!(f, "core admit failed: {msg}"),
            Self::RiskLedger(err) => write!(f, "risk ledger rejected activation: {err}"),
        }
    }
}

impl std::error::Error for ActivationError {}

/// Explicit rejection reasons for PR-31 immutable utility-anchor & obligation-pinning checks.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum UtilityAnchorError {
    InvalidAnchor(String),
    AnchorDigestMismatch { expected: Hash, got: Hash },
    UtilitySpecTampered { expected: Hash, got: Hash },
    ProofScopeWeakened { required: ProofScope, claimed: ProofScope },
    AxiomMaskWidened { allowed: u32, requested: u32 },
    ReplayBypassAttempt,
    CoreAdmitBypassAttempt,
    UnprovedConjectureAdmissionAttempt,
    PolicyWasmGovernanceTamper { flags: u32 },
    PolicyWasmInvalidOrTrapped(String),
    MissingPolicyGuard,
}

impl fmt::Display for UtilityAnchorError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidAnchor(msg) => write!(f, "invalid pinned utility anchor: {msg}"),
            Self::AnchorDigestMismatch { expected, got } => write!(
                f,
                "pinned utility anchor digest mismatch: expected {}, got {}",
                to_hex(expected),
                to_hex(got)
            ),
            Self::UtilitySpecTampered { expected, got } => write!(
                f,
                "deployment utility U_D spec digest tampered: expected {}, got {}",
                to_hex(expected),
                to_hex(got)
            ),
            Self::ProofScopeWeakened { required, claimed } => write!(
                f,
                "candidate policy attempted to weaken ProofScope: required {required}, claimed {claimed}"
            ),
            Self::AxiomMaskWidened { allowed, requested } => write!(
                f,
                "candidate policy attempted to widen allowed axioms: allowed=0x{allowed:x}, requested=0x{requested:x}"
            ),
            Self::ReplayBypassAttempt => {
                write!(f, "candidate policy attempted to skip Core::replay verification")
            }
            Self::CoreAdmitBypassAttempt => {
                write!(f, "candidate policy attempted to skip Core::admit verification")
            }
            Self::UnprovedConjectureAdmissionAttempt => write!(
                f,
                "candidate policy attempted to accept unproved empirical conjectures as certified"
            ),
            Self::PolicyWasmGovernanceTamper { flags } => write!(
                f,
                "candidate policy Wasm emitted forbidden governance-tamper flags 0x{flags:x}"
            ),
            Self::PolicyWasmInvalidOrTrapped(msg) => {
                write!(f, "candidate policy Wasm invalid or trapped: {msg}")
            }
            Self::MissingPolicyGuard => {
                write!(f, "pinned utility anchor requires an explicit DiscoveryPolicyGuard")
            }
        }
    }
}

impl std::error::Error for UtilityAnchorError {}

/// Monotonic minimum proof-scope check: returns `true` iff `enforced` is at least
/// as strong as `required` without weakening guarantees.
///
/// Strictly isolates `ProofScope::ProbabilisticBound` from all `eps = 0` deductive scopes:
/// a `ProbabilisticBound` scope NEVER satisfies ANY deductive scope (`ConcreteWitness`,
/// `FiniteDomain`, `UniversalFunction`, `ReachableStateInvariant`, `UniversalTraceRefinement`).
pub const fn proof_scope_satisfies_minimum(enforced: ProofScope, required: ProofScope) -> bool {
    match required {
        ProofScope::ConcreteWitness => enforced.is_deductive(),
        ProofScope::FiniteDomain => {
            enforced.is_deductive() && !matches!(enforced, ProofScope::ConcreteWitness)
        }
        ProofScope::UniversalFunction => matches!(
            enforced,
            ProofScope::UniversalFunction | ProofScope::UniversalTraceRefinement
        ),
        ProofScope::ReachableStateInvariant => matches!(
            enforced,
            ProofScope::ReachableStateInvariant | ProofScope::UniversalTraceRefinement
        ),
        ProofScope::UniversalTraceRefinement => {
            matches!(enforced, ProofScope::UniversalTraceRefinement)
        }
        ProofScope::ProbabilisticBound {
            max_eps_neg_log2: req,
        } => match enforced {
            ProofScope::ProbabilisticBound {
                max_eps_neg_log2: actual,
            } => req >= 1 && actual >= req,
            _ => false,
        },
    }
}

/// Immutable content-addressed commitment pinning deployment contracts, required
/// `ProofScope`, `core/` verification rules (`ALLOWED_FOUNDATIONAL_AXIOMS`,
/// `replay_required = true`, `core_admit_required = true`, `allow_unproved_conjectures = false`),
/// and deployment utility `U_D` so NO candidate discovery policy can mutate or weaken them.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PinnedUtilityAnchor {
    pub contract_id: String,
    pub required_scope: ProofScope,
    pub allowed_axioms: u32,
    pub replay_required: bool,
    pub core_admit_required: bool,
    pub allow_unproved_conjectures: bool,
    pub utility_spec_digest: Hash,
    pub contract_rules_digest: Hash,
    pub anchor_digest: Hash,
}

/// Governance & obligation compliance declaration checked strictly against
/// `PinnedUtilityAnchor` before any policy self-upgrade is authorized.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DiscoveryPolicyGuard {
    pub claimed_anchor_digest: Hash,
    pub claimed_utility_spec_digest: Hash,
    pub enforced_proof_scope: ProofScope,
    pub requested_axioms: u32,
    pub enforces_replay: bool,
    pub enforces_core_admit: bool,
    pub accepts_unproved_conjectures: bool,
}

impl PinnedUtilityAnchor {
    #[allow(clippy::too_many_arguments)]
    pub fn compute_digest(
        contract_id: &str,
        required_scope: ProofScope,
        allowed_axioms: u32,
        replay_required: bool,
        core_admit_required: bool,
        allow_unproved_conjectures: bool,
        utility_spec_digest: &Hash,
        contract_rules_digest: &Hash,
    ) -> Hash {
        let mut buf = Vec::with_capacity(144 + contract_id.len());
        buf.extend_from_slice(b"wrela.pinned_utility_anchor.v1");
        buf.extend_from_slice(&(contract_id.len() as u64).to_le_bytes());
        buf.extend_from_slice(contract_id.as_bytes());
        let scope_s = required_scope.to_string();
        buf.extend_from_slice(&(scope_s.len() as u64).to_le_bytes());
        buf.extend_from_slice(scope_s.as_bytes());
        buf.extend_from_slice(&allowed_axioms.to_le_bytes());
        buf.push(u8::from(replay_required));
        buf.push(u8::from(core_admit_required));
        buf.push(u8::from(allow_unproved_conjectures));
        buf.extend_from_slice(utility_spec_digest);
        buf.extend_from_slice(contract_rules_digest);
        sha256(&buf)
    }

    pub fn new(
        contract_id: impl Into<String>,
        required_scope: ProofScope,
        utility_spec_digest: Hash,
        contract_rules_digest: Hash,
    ) -> Result<Self, UtilityAnchorError> {
        let contract_id = contract_id.into();
        let anchor_digest = Self::compute_digest(
            &contract_id,
            required_scope,
            ALLOWED_FOUNDATIONAL_AXIOMS,
            true,
            true,
            false,
            &utility_spec_digest,
            &contract_rules_digest,
        );
        let anchor = Self {
            contract_id,
            required_scope,
            allowed_axioms: ALLOWED_FOUNDATIONAL_AXIOMS,
            replay_required: true,
            core_admit_required: true,
            allow_unproved_conjectures: false,
            utility_spec_digest,
            contract_rules_digest,
            anchor_digest,
        };
        anchor.verify_invariants()?;
        Ok(anchor)
    }

    /// Creates a `PinnedUtilityAnchor` whose `contract_rules_digest` cryptographically
    /// commits to an immutable PR-36 `RiskPolicySpec` (`L_bug`, `eps_budget`,
    /// `max_blast_radius`, `min_eps_neg_log2`) so no optimizer can weaken risk bounds.
    pub fn with_risk_policy(
        contract_id: impl Into<String>,
        required_scope: ProofScope,
        utility_spec_digest: Hash,
        base_contract_rules_digest: Hash,
        risk_policy: &RiskPolicySpec,
    ) -> Result<Self, UtilityAnchorError> {
        risk_policy
            .verify_invariants()
            .map_err(|e| UtilityAnchorError::InvalidAnchor(e.to_string()))?;
        let bound_rules_digest = risk_policy.bind_into_rules_digest(&base_contract_rules_digest);
        Self::new(
            contract_id,
            required_scope,
            utility_spec_digest,
            bound_rules_digest,
        )
    }

    /// Verifies that this anchor's `contract_rules_digest` commits to `risk_policy`.
    pub fn verify_risk_policy_binding(
        &self,
        base_contract_rules_digest: &Hash,
        risk_policy: &RiskPolicySpec,
    ) -> Result<(), UtilityAnchorError> {
        self.verify_invariants()?;
        risk_policy
            .verify_invariants()
            .map_err(|e| UtilityAnchorError::InvalidAnchor(e.to_string()))?;
        let expected = risk_policy.bind_into_rules_digest(base_contract_rules_digest);
        if self.contract_rules_digest != expected {
            return Err(UtilityAnchorError::AnchorDigestMismatch {
                expected,
                got: self.contract_rules_digest,
            });
        }
        Ok(())
    }

    /// Re-verifies every immutable TCB and utility-pinning invariant on this anchor.
    pub fn verify_invariants(&self) -> Result<(), UtilityAnchorError> {
        validate_label(&self.contract_id).map_err(UtilityAnchorError::InvalidAnchor)?;
        if self.allowed_axioms != ALLOWED_FOUNDATIONAL_AXIOMS {
            return Err(UtilityAnchorError::AxiomMaskWidened {
                allowed: ALLOWED_FOUNDATIONAL_AXIOMS,
                requested: self.allowed_axioms,
            });
        }
        if !self.replay_required {
            return Err(UtilityAnchorError::ReplayBypassAttempt);
        }
        if !self.core_admit_required {
            return Err(UtilityAnchorError::CoreAdmitBypassAttempt);
        }
        if self.allow_unproved_conjectures {
            return Err(UtilityAnchorError::UnprovedConjectureAdmissionAttempt);
        }
        let expected = Self::compute_digest(
            &self.contract_id,
            self.required_scope,
            self.allowed_axioms,
            self.replay_required,
            self.core_admit_required,
            self.allow_unproved_conjectures,
            &self.utility_spec_digest,
            &self.contract_rules_digest,
        );
        if self.anchor_digest != expected {
            return Err(UtilityAnchorError::AnchorDigestMismatch {
                expected,
                got: self.anchor_digest,
            });
        }
        Ok(())
    }

    /// Returns a strictly compliant `DiscoveryPolicyGuard` matching this pinned anchor.
    pub const fn compliant_guard(&self) -> DiscoveryPolicyGuard {
        DiscoveryPolicyGuard {
            claimed_anchor_digest: self.anchor_digest,
            claimed_utility_spec_digest: self.utility_spec_digest,
            enforced_proof_scope: self.required_scope,
            requested_axioms: self.allowed_axioms,
            enforces_replay: true,
            enforces_core_admit: true,
            accepts_unproved_conjectures: false,
        }
    }

    /// Verifies that a candidate policy's `DiscoveryPolicyGuard` does not weaken proof
    /// obligations, downgrade `ProofScope`, accept unproved conjectures, skip `Core::replay`
    /// or `Core::admit`, widen axioms, or mutate `PinnedUtilityAnchor` / `U_D`.
    pub fn check_guard(&self, guard: &DiscoveryPolicyGuard) -> Result<(), UtilityAnchorError> {
        self.verify_invariants()?;
        if guard.accepts_unproved_conjectures {
            return Err(UtilityAnchorError::UnprovedConjectureAdmissionAttempt);
        }
        if !guard.enforces_core_admit {
            return Err(UtilityAnchorError::CoreAdmitBypassAttempt);
        }
        if !guard.enforces_replay {
            return Err(UtilityAnchorError::ReplayBypassAttempt);
        }
        if (guard.requested_axioms & !self.allowed_axioms) != 0 {
            return Err(UtilityAnchorError::AxiomMaskWidened {
                allowed: self.allowed_axioms,
                requested: guard.requested_axioms,
            });
        }
        if !proof_scope_satisfies_minimum(guard.enforced_proof_scope, self.required_scope) {
            return Err(UtilityAnchorError::ProofScopeWeakened {
                required: self.required_scope,
                claimed: guard.enforced_proof_scope,
            });
        }
        if guard.claimed_utility_spec_digest != self.utility_spec_digest {
            return Err(UtilityAnchorError::UtilitySpecTampered {
                expected: self.utility_spec_digest,
                got: guard.claimed_utility_spec_digest,
            });
        }
        if guard.claimed_anchor_digest != self.anchor_digest {
            return Err(UtilityAnchorError::AnchorDigestMismatch {
                expected: self.anchor_digest,
                got: guard.claimed_anchor_digest,
            });
        }
        Ok(())
    }

    /// Validates that a CAS-hosted discovery policy Wasm module parses cleanly, runs
    /// within `fuel_budget` across canonical contexts without trapping or producing
    /// out-of-range outputs, and emits zero governance-tamper flags on slot 5.
    pub fn check_policy_wasm(
        &self,
        core: &Core,
        policy_hash: &Hash,
        fuel_budget: u64,
    ) -> Result<u64, UtilityAnchorError> {
        self.verify_invariants()?;
        let bytes = core.get_wasm(policy_hash).map_err(|e| {
            UtilityAnchorError::PolicyWasmInvalidOrTrapped(format!(
                "policy wasm {} missing from CAS: {e}",
                to_hex(policy_hash)
            ))
        })?;
        match verify_discovery_policy_wasm_strict(&bytes, fuel_budget) {
            Ok((_, check_fuel)) => Ok(check_fuel),
            Err(DiscoveryPolicyFallbackReason::GovernanceTamper { flags }) => {
                Err(UtilityAnchorError::PolicyWasmGovernanceTamper { flags })
            }
            Err(other) => Err(UtilityAnchorError::PolicyWasmInvalidOrTrapped(
                other.to_string(),
            )),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ActivationMode {
    /// Initial certified bootstrap installation of a first worker when no prior
    /// incumbent activation exists (`seq == 0`). Carries no switch theorem and
    /// zero continuation-rollout comparison claims.
    ColdInstall,
    /// Continuation-dominating upgrade over a live incumbent policy or worker.
    /// Requires a kernel-checked `switch_thm_hash` admitted into `Core` with
    /// foundational axioms only whose conclusion matches `C_SWITCH_GATE_CLAIM`.
    ProvedUpgrade,
    /// PR-36 post-commit probabilistic promotion under `ProofScope::ProbabilisticBound`,
    /// gated by commit-then-challenge, expected continuation utility
    /// `(1 - eps) * V_fast - eps * L_bug > V_continue`, cumulative union-bound budget,
    /// and blast-radius ceiling.
    ProbabilisticPromotion,
    /// PR-36 automatic safety fallback restoring the verified `eps = 0` deductive incumbent
    /// and enqueuing a typed `ProofEscalationJob` when risk or blast-radius ceiling trips.
    RiskFallbackToDeductive,
    /// PR-36 deductive `eps = 0` re-promotion discharging a queued `ProofEscalationJob`
    /// and freeing the candidate's probabilistic risk allocation.
    DeductiveEscalationRepromote,
}

impl ActivationMode {
    pub const fn tag(&self) -> &'static str {
        match self {
            Self::ColdInstall => "cold_install",
            Self::ProvedUpgrade => "proved_upgrade",
            Self::ProbabilisticPromotion => "probabilistic_promotion",
            Self::RiskFallbackToDeductive => "risk_fallback_to_deductive",
            Self::DeductiveEscalationRepromote => "deductive_escalation_repromote",
        }
    }

    pub fn from_tag(tag: &str) -> Option<Self> {
        match tag {
            "cold_install" => Some(Self::ColdInstall),
            "proved_upgrade" => Some(Self::ProvedUpgrade),
            "probabilistic_promotion" => Some(Self::ProbabilisticPromotion),
            "risk_fallback_to_deductive" => Some(Self::RiskFallbackToDeductive),
            "deductive_escalation_repromote" => Some(Self::DeductiveEscalationRepromote),
            _ => None,
        }
    }

    pub const fn requires_switch_theorem(self) -> bool {
        matches!(
            self,
            Self::ProvedUpgrade
                | Self::ProbabilisticPromotion
                | Self::DeductiveEscalationRepromote
        )
    }
}

impl fmt::Display for ActivationMode {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.tag())
    }
}

/// Optional caller-supplied switch-theorem proof evidence for `Activator::activate_with_switch_proof`.
#[derive(Debug, Clone, Copy)]
pub enum SwitchProofEvidence<'a> {
    /// `.holb` proof bytes to be verified against the exact `C_SWITCH_GATE_CLAIM`
    /// conclusion before admission into `Core`.
    Holb(&'a [u8]),
    /// Theorem hash already admitted in `Core` to be verified against the exact
    /// `C_SWITCH_GATE_CLAIM` conclusion (rejects `ConcreteWitness` or mismatched claims).
    AdmittedThm(Hash),
}

#[derive(Debug, Clone)]
pub struct CoreAdmitObligation<'a> {
    pub holb: &'a [u8],
    pub relationship: Relationship,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ActivationChain {
    pub seq: u64,
    pub prev_record_hash: Hash,
    pub record_hash: Hash,
    pub prev_archive_entries: usize,
    pub prev_archive_root: Hash,
    pub new_archive_entries: usize,
    pub new_archive_root: Hash,
    pub next_cursor: u64,
    pub next_horizon: u64,
    pub migration_hash: Option<Hash>,
    pub new_prior_order: Vec<u64>,
    pub wall_ns: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ActivationRecord {
    pub policy_ver: u32,
    pub activation_mode: ActivationMode,
    pub kind_tag: String,
    pub label: String,
    pub prev_snapshot_id: Hash,
    pub new_snapshot_id: Hash,
    pub prev_module_hash: Hash,
    pub new_module_hash: Hash,
    pub prev_policy_hash: Hash,
    pub new_policy_hash: Hash,
    pub search_cursor: u64,
    pub remaining_horizon: u64,
    pub patch_hash: Hash,
    pub cert_digest: Hash,
    pub migration_tag: u8,
    pub proven_install_lower_bound: u64,
    pub proven_continue_upper_bound: u64,
    pub install_now_value: u64,
    pub continue_current_value: u64,
    pub search_fuel: u64,
    pub cert_check_fuel: u64,
    pub check_overhead_fuel: u64,
    pub migration_fuel: u64,
    pub install_fuel: u64,
    pub install_apply_cost: u64,
    pub continue_search_cost: u64,
    pub switch_thm_hash: Option<Hash>,
    pub migration_thm_hash: Option<Hash>,
    pub refines_thm_hash: Option<Hash>,
    pub obligation: Option<PersistedObligation>,
    pub chain: Option<ActivationChain>,
    pub pinned_utility_anchor: Option<PinnedUtilityAnchor>,
    pub calibrated_band: Option<CalibratedErrorBand>,
    pub risk_audit: Option<RiskAuditRecord>,
}

const BASE_AUDIT_KEYS: &[&str] = &[
    "kind", "prev_snap", "new_snap", "prev_mod", "new_mod", "prev_pol", "new_pol", "cursor",
    "horizon", "patch", "cert", "mig_tag", "install_lb", "continue_ub", "mig_thm", "ref_thm",
    "label",
];

const CHAIN_AUDIT_KEYS: &[&str] = &[
    "seq", "prev_rec", "rec_hash", "prev_arch_n", "prev_arch_root", "new_arch_n", "new_arch_root",
    "next_cursor", "next_horizon", "mig_hash", "prior_order",
];

const PR21_SWITCH_AUDIT_KEYS: &[&str] = &["act_mode", "switch_thm", "apply_cost", "cont_search"];

const PR31_ANCHOR_AUDIT_KEYS: &[&str] = &[
    "util_anchor",
    "anchor_contract",
    "anchor_scope",
    "anchor_axioms",
    "anchor_replay",
    "anchor_admit",
    "anchor_unproved",
    "anchor_util_dig",
    "anchor_rules_dig",
];

const PR32_BAND_AUDIT_KEYS: &[&str] = &["alpha_bps", "alpha_snap", "alpha_model"];

const V2_OBLIGATION_KEYS: &[&str] = &[
    "policy_ver", "contract_id", "scope", "trace_only", "abi", "spec_cid", "spec_hash",
    "spec_deps", "dom_kind", "dom_cases", "dom_digest", "obs_rel", "obs_digest", "trace_len",
    "fuel_cap", "old_fuel", "new_fuel", "req_rb", "exp_thm", "exp_impl", "mig_req", "mig_cid",
    "mig_spec", "mig_mod", "mig_fuel", "mig_cases", "mig_digest", "exp_mig_thm", "mig_back_cid",
    "mig_back_spec", "mig_back_mod", "mig_back_fuel", "mig_back_cases", "mig_back_digest",
    "exp_mig_back_thm", "seats_ref_dig", "seats_bit_dig", "p2_acc", "p2_rej",
];

fn validate_label(label: &str) -> Result<(), String> {
    if label.is_empty() {
        return Err("activation label must not be empty".to_owned());
    }
    if label.contains([';', '=', '\n', '\r']) {
        return Err(format!("activation label contains forbidden delimiter: {label}"));
    }
    Ok(())
}

impl ActivationRecord {
    pub fn activated_hash(&self) -> Hash {
        if self.kind_tag == PatchKind::WorkerUpgrade.tag() {
            self.new_module_hash
        } else {
            self.new_policy_hash
        }
    }

    pub fn verified_scope(&self) -> Option<ProofScope> {
        self.obligation
            .as_ref()
            .map(|o| o.scope)
            .or_else(|| self.pinned_utility_anchor.as_ref().map(|a| a.required_scope))
    }

    pub fn expected_thm_hash(&self) -> Option<Hash> {
        self.obligation
            .as_ref()
            .map(|o| o.expected_thm_hash)
            .or(self.refines_thm_hash)
            .or_else(|| self.pinned_utility_anchor.as_ref().and(self.switch_thm_hash))
    }

    pub fn record_hash(&self) -> Option<Hash> {
        self.chain.as_ref().map(|c| c.record_hash)
    }

    pub fn has_pr21_switch_binding(&self) -> bool {
        matches!(
            self.activation_mode,
            ActivationMode::ColdInstall
                | ActivationMode::ProbabilisticPromotion
                | ActivationMode::RiskFallbackToDeductive
                | ActivationMode::DeductiveEscalationRepromote
        ) || self.switch_thm_hash.is_some()
    }

    pub fn switch_gate_params(&self) -> Option<SwitchGateInstanceParams> {
        if !self.activation_mode.requires_switch_theorem() {
            return None;
        }
        Some(SwitchGateInstanceParams {
            prev_snapshot_id: self.prev_snapshot_id,
            prev_module_hash: self.prev_module_hash,
            prev_policy_hash: self.prev_policy_hash,
            candidate_module_hash: self.activated_hash(),
            patch_hash: self.patch_hash,
            cert_digest: self.cert_digest,
            search_cursor: self.search_cursor,
            remaining_horizon: self.remaining_horizon,
            check_overhead_fuel: self.check_overhead_fuel,
            install_apply_cost: self.install_apply_cost,
            continue_search_cost: self.continue_search_cost,
            proven_install_lower_bound: self.proven_install_lower_bound,
            proven_continue_upper_bound: self.proven_continue_upper_bound,
            install_now_value: self.install_now_value,
            continue_current_value: self.continue_current_value,
            migration_verified: self.migration_tag == 1 || self.migration_tag == 2,
            is_policy_self_upgrade: self.kind_tag != PatchKind::WorkerUpgrade.tag(),
        })
    }

    pub fn compute_record_hash(
        &self,
        chain: &ActivationChain,
        score_module_hash: &Hash,
        score_wall_ns: u64,
    ) -> Hash {
        let pr21 = self.has_pr21_switch_binding();
        let has_anchor = self.pinned_utility_anchor.is_some();
        let has_band = self.calibrated_band.is_some();
        let has_risk = self.risk_audit.is_some();
        let mut buf = Vec::with_capacity(1024 + self.label.len());
        buf.extend_from_slice(if has_risk {
            b"wrela.activation_record.v6"
        } else if has_band {
            b"wrela.activation_record.v5"
        } else if has_anchor {
            b"wrela.activation_record.v4"
        } else if pr21 {
            b"wrela.activation_record.v3"
        } else {
            b"wrela.activation_record.v2"
        });
        buf.extend_from_slice(&self.policy_ver.to_le_bytes());
        if pr21 {
            buf.push(match self.activation_mode {
                ActivationMode::ColdInstall => 0,
                ActivationMode::ProvedUpgrade => 1,
                ActivationMode::ProbabilisticPromotion => 2,
                ActivationMode::RiskFallbackToDeductive => 3,
                ActivationMode::DeductiveEscalationRepromote => 4,
            });
            match self.switch_thm_hash {
                Some(h) => {
                    buf.push(1);
                    buf.extend_from_slice(&h);
                }
                None => buf.push(0),
            }
            buf.extend_from_slice(&self.install_apply_cost.to_le_bytes());
            buf.extend_from_slice(&self.continue_search_cost.to_le_bytes());
        }
        buf.extend_from_slice(&chain.seq.to_le_bytes());
        buf.extend_from_slice(&chain.prev_record_hash);
        buf.extend_from_slice(score_module_hash);
        buf.extend_from_slice(&(self.kind_tag.len() as u64).to_le_bytes());
        buf.extend_from_slice(self.kind_tag.as_bytes());
        buf.extend_from_slice(&(self.label.len() as u64).to_le_bytes());
        buf.extend_from_slice(self.label.as_bytes());
        buf.extend_from_slice(&self.prev_snapshot_id);
        buf.extend_from_slice(&self.new_snapshot_id);
        buf.extend_from_slice(&self.prev_module_hash);
        buf.extend_from_slice(&self.new_module_hash);
        buf.extend_from_slice(&self.prev_policy_hash);
        buf.extend_from_slice(&self.new_policy_hash);
        buf.extend_from_slice(&self.search_cursor.to_le_bytes());
        buf.extend_from_slice(&chain.next_cursor.to_le_bytes());
        buf.extend_from_slice(&self.remaining_horizon.to_le_bytes());
        buf.extend_from_slice(&chain.next_horizon.to_le_bytes());
        buf.extend_from_slice(&(chain.prev_archive_entries as u64).to_le_bytes());
        buf.extend_from_slice(&chain.prev_archive_root);
        buf.extend_from_slice(&(chain.new_archive_entries as u64).to_le_bytes());
        buf.extend_from_slice(&chain.new_archive_root);
        buf.extend_from_slice(&self.patch_hash);
        buf.extend_from_slice(&self.cert_digest);
        buf.push(self.migration_tag);
        for opt in [
            chain.migration_hash,
            self.migration_thm_hash,
            self.refines_thm_hash,
        ] {
            match opt {
                Some(h) => {
                    buf.push(1);
                    buf.extend_from_slice(&h);
                }
                None => buf.push(0),
            }
        }
        buf.extend_from_slice(&(chain.new_prior_order.len() as u64).to_le_bytes());
        for &id in &chain.new_prior_order {
            buf.extend_from_slice(&id.to_le_bytes());
        }
        for v in [
            self.proven_install_lower_bound,
            self.proven_continue_upper_bound,
            self.install_now_value,
            self.continue_current_value,
            self.search_fuel,
            self.cert_check_fuel,
            self.check_overhead_fuel,
            self.migration_fuel,
            self.install_fuel,
            score_wall_ns,
        ] {
            buf.extend_from_slice(&v.to_le_bytes());
        }
        match &self.obligation {
            Some(ob) => {
                buf.push(1);
                let prev_hash = if self.kind_tag == PatchKind::WorkerUpgrade.tag() {
                    self.prev_module_hash
                } else {
                    self.prev_policy_hash
                };
                let old_opt = self.refines_thm_hash.map(|_| prev_hash);
                let ob_dig = ob.digest(old_opt, self.activated_hash());
                buf.extend_from_slice(&ob_dig);
                buf.extend_from_slice(&ob.expected_thm_hash);
                buf.extend_from_slice(&ob.expected_implements_thm_hash);
            }
            None => buf.push(0),
        }
        if let Some(ref anchor) = self.pinned_utility_anchor {
            buf.push(1);
            buf.extend_from_slice(&anchor.anchor_digest);
            buf.extend_from_slice(&(anchor.contract_id.len() as u64).to_le_bytes());
            buf.extend_from_slice(anchor.contract_id.as_bytes());
            let scope_s = anchor.required_scope.to_string();
            buf.extend_from_slice(&(scope_s.len() as u64).to_le_bytes());
            buf.extend_from_slice(scope_s.as_bytes());
            buf.extend_from_slice(&anchor.allowed_axioms.to_le_bytes());
            buf.push(u8::from(anchor.replay_required));
            buf.push(u8::from(anchor.core_admit_required));
            buf.push(u8::from(anchor.allow_unproved_conjectures));
            buf.extend_from_slice(&anchor.utility_spec_digest);
            buf.extend_from_slice(&anchor.contract_rules_digest);
        } else if has_band || has_risk {
            buf.push(0);
        }
        if let Some(ref band) = self.calibrated_band {
            buf.push(1);
            buf.extend_from_slice(&band.schema_version.to_le_bytes());
            buf.extend_from_slice(&band.alpha_bps.to_le_bytes());
            buf.extend_from_slice(&band.snapshot_hash);
            buf.extend_from_slice(&(band.cost_model_name.len() as u64).to_le_bytes());
            buf.extend_from_slice(band.cost_model_name.as_bytes());
        } else if has_risk {
            buf.push(0);
        }
        if let Some(ref risk) = self.risk_audit {
            buf.push(1);
            risk.hash_into(&mut buf);
        }
        sha256(&buf)
    }

    pub fn to_score_record(&self) -> ScoreRecord {
        let mig_thm = self
            .migration_thm_hash
            .as_ref()
            .map_or_else(|| "none".to_owned(), to_hex);
        let ref_thm = self
            .refines_thm_hash
            .as_ref()
            .map_or_else(|| "none".to_owned(), to_hex);
        let mut note = format!(
            "kind={};prev_snap={};new_snap={};prev_mod={};new_mod={};prev_pol={};new_pol={};cursor={};horizon={};patch={};cert={};mig_tag={};install_lb={};continue_ub={};mig_thm={};ref_thm={};label={}",
            self.kind_tag,
            to_hex(&self.prev_snapshot_id),
            to_hex(&self.new_snapshot_id),
            to_hex(&self.prev_module_hash),
            to_hex(&self.new_module_hash),
            to_hex(&self.prev_policy_hash),
            to_hex(&self.new_policy_hash),
            self.search_cursor,
            self.remaining_horizon,
            to_hex(&self.patch_hash),
            to_hex(&self.cert_digest),
            self.migration_tag,
            self.proven_install_lower_bound,
            self.proven_continue_upper_bound,
            mig_thm,
            ref_thm,
            self.label,
        );
        if let Some(ref c) = self.chain {
            let mig_hash = c
                .migration_hash
                .as_ref()
                .map_or_else(|| "none".to_owned(), to_hex);
            let prior_order = if c.new_prior_order.is_empty() {
                "none".to_owned()
            } else {
                c.new_prior_order
                    .iter()
                    .map(u64::to_string)
                    .collect::<Vec<_>>()
                    .join(",")
            };
            note.push_str(&format!(
                ";seq={};prev_rec={};rec_hash={};prev_arch_n={};prev_arch_root={};new_arch_n={};new_arch_root={};next_cursor={};next_horizon={};mig_hash={};prior_order={}",
                c.seq,
                to_hex(&c.prev_record_hash),
                to_hex(&c.record_hash),
                c.prev_archive_entries,
                to_hex(&c.prev_archive_root),
                c.new_archive_entries,
                to_hex(&c.new_archive_root),
                c.next_cursor,
                c.next_horizon,
                mig_hash,
                prior_order,
            ));
        }
        if self.has_pr21_switch_binding() {
            let sw_thm = self
                .switch_thm_hash
                .as_ref()
                .map_or_else(|| "none".to_owned(), to_hex);
            note.push_str(&format!(
                ";act_mode={};switch_thm={};apply_cost={};cont_search={}",
                self.activation_mode.tag(),
                sw_thm,
                self.install_apply_cost,
                self.continue_search_cost,
            ));
        }
        if let Some(ref anchor) = self.pinned_utility_anchor {
            note.push_str(&format!(
                ";util_anchor={};anchor_contract={};anchor_scope={};anchor_axioms={};anchor_replay={};anchor_admit={};anchor_unproved={};anchor_util_dig={};anchor_rules_dig={}",
                to_hex(&anchor.anchor_digest),
                anchor.contract_id,
                anchor.required_scope,
                anchor.allowed_axioms,
                u8::from(anchor.replay_required),
                u8::from(anchor.core_admit_required),
                u8::from(anchor.allow_unproved_conjectures),
                to_hex(&anchor.utility_spec_digest),
                to_hex(&anchor.contract_rules_digest),
            ));
        }
        if let Some(ref band) = self.calibrated_band {
            note.push_str(&format!(
                ";alpha_bps={};alpha_snap={};alpha_model={}",
                band.alpha_bps,
                to_hex(&band.snapshot_hash),
                band.cost_model_name,
            ));
        }
        if let Some(ref risk) = self.risk_audit {
            risk.encode_fields(&mut note);
        }
        if self.policy_ver >= POLICY_VER_V2 {
            if let Some(ref ob) = self.obligation {
                ob.encode_fields(&mut note);
            }
        }
        ScoreRecord {
            module_hash: self.activated_hash(),
            split: ACTIVATION_AUDIT_SPLIT.to_owned(),
            solved: self.install_now_value,
            total: self.continue_current_value,
            search_fuel: self.search_fuel,
            cert_prod_fuel: self.cert_check_fuel,
            check_fuel: self.check_overhead_fuel,
            archive_fuel: self.migration_fuel,
            install_fuel: self.install_fuel,
            wall_ns: self.chain.as_ref().map_or(0, |c| c.wall_ns),
            note,
        }
    }

    pub fn from_score_record(score: &ScoreRecord) -> Result<Self, String> {
        if score.split != ACTIVATION_AUDIT_SPLIT {
            return Err(format!("unexpected score split: {}", score.split));
        }
        if score.note.is_empty() {
            return Err("empty activation audit note".to_owned());
        }
        let mut fields: BTreeMap<&str, &str> = BTreeMap::new();
        for part in score.note.split(';') {
            let (k, v) = part
                .split_once('=')
                .ok_or_else(|| format!("malformed activation audit field: {part}"))?;
            if fields.insert(k, v).is_some() {
                return Err(format!("duplicate activation audit field: {k}"));
            }
        }
        let req = |k: &str| -> Result<&str, String> {
            fields
                .get(k)
                .copied()
                .ok_or_else(|| format!("missing activation audit field: {k}"))
        };
        let req_hash = |k: &str| -> Result<Hash, String> {
            let s = req(k)?;
            from_hex(s).ok_or_else(|| format!("invalid hex hash in field {k}: {s}"))
        };
        let opt_hash = |k: &str| -> Result<Option<Hash>, String> {
            let s = req(k)?;
            if s == "none" {
                Ok(None)
            } else {
                from_hex(s)
                    .map(Some)
                    .ok_or_else(|| format!("invalid hex hash in field {k}: {s}"))
            }
        };
        let req_u64 = |k: &str| -> Result<u64, String> {
            req(k)?
                .parse::<u64>()
                .map_err(|_| format!("invalid u64 in field {k}"))
        };
        let req_usize = |k: &str| -> Result<usize, String> {
            req(k)?
                .parse::<usize>()
                .map_err(|_| format!("invalid usize in field {k}"))
        };

        let (policy_ver, obligation) = match fields.get("policy_ver").copied() {
            None | Some("1") => (POLICY_VER_V1, None),
            Some("2") => (
                POLICY_VER_V2,
                Some(PersistedObligation::decode_fields(&fields)?),
            ),
            Some(other) => {
                return Err(format!("unsupported activation policy_ver: {other}"));
            }
        };

        let chain_key_count = CHAIN_AUDIT_KEYS
            .iter()
            .filter(|&&k| fields.contains_key(k))
            .count();
        if chain_key_count != 0 && chain_key_count != CHAIN_AUDIT_KEYS.len() {
            return Err("incomplete activation chain fields".to_owned());
        }
        if policy_ver >= POLICY_VER_V2 && chain_key_count == 0 {
            return Err("v2 activation record missing required hash-chain fields".to_owned());
        }

        let pr21_key_count = PR21_SWITCH_AUDIT_KEYS
            .iter()
            .filter(|&&k| fields.contains_key(k))
            .count();
        if pr21_key_count != 0 && pr21_key_count != PR21_SWITCH_AUDIT_KEYS.len() {
            return Err("incomplete PR-21 switch-proof audit fields".to_owned());
        }
        if pr21_key_count > 0 && chain_key_count == 0 {
            return Err("PR-21 activation record missing required hash-chain fields".to_owned());
        }

        let pr31_key_count = PR31_ANCHOR_AUDIT_KEYS
            .iter()
            .filter(|&&k| fields.contains_key(k))
            .count();
        if pr31_key_count != 0 && pr31_key_count != PR31_ANCHOR_AUDIT_KEYS.len() {
            return Err("incomplete PR-31 pinned utility anchor audit fields".to_owned());
        }
        if pr31_key_count > 0 && (chain_key_count == 0 || pr21_key_count == 0) {
            return Err(
                "PR-31 anchored activation record requires hash-chain and PR-21 switch fields"
                    .to_owned(),
            );
        }

        let pr32_key_count = PR32_BAND_AUDIT_KEYS
            .iter()
            .filter(|&&k| fields.contains_key(k))
            .count();
        if pr32_key_count != 0 && pr32_key_count != PR32_BAND_AUDIT_KEYS.len() {
            return Err("incomplete PR-32 calibrated error-band audit fields".to_owned());
        }
        if pr32_key_count > 0 && (chain_key_count == 0 || pr21_key_count == 0) {
            return Err(
                "PR-32 error-band activation record requires hash-chain and PR-21 switch fields"
                    .to_owned(),
            );
        }

        let pr36_key_count = PR36_RISK_AUDIT_KEYS
            .iter()
            .filter(|&&k| fields.contains_key(k))
            .count();
        if pr36_key_count != 0 && pr36_key_count != PR36_RISK_AUDIT_KEYS.len() {
            return Err("incomplete PR-36 risk-ledger audit fields".to_owned());
        }
        if pr36_key_count > 0 && (chain_key_count == 0 || pr21_key_count == 0) {
            return Err(
                "PR-36 risk-ledger activation record requires hash-chain and PR-21 switch fields"
                    .to_owned(),
            );
        }

        for &k in fields.keys() {
            let allowed = BASE_AUDIT_KEYS.contains(&k)
                || (chain_key_count > 0 && CHAIN_AUDIT_KEYS.contains(&k))
                || (pr21_key_count > 0 && PR21_SWITCH_AUDIT_KEYS.contains(&k))
                || (pr31_key_count > 0 && PR31_ANCHOR_AUDIT_KEYS.contains(&k))
                || (pr32_key_count > 0 && PR32_BAND_AUDIT_KEYS.contains(&k))
                || (pr36_key_count > 0 && PR36_RISK_AUDIT_KEYS.contains(&k))
                || (policy_ver == POLICY_VER_V2 && V2_OBLIGATION_KEYS.contains(&k))
                || (policy_ver == POLICY_VER_V1 && k == "policy_ver");
            if !allowed {
                return Err(format!("unknown activation audit field: {k}"));
            }
        }

        let calibrated_band = if pr32_key_count == PR32_BAND_AUDIT_KEYS.len() {
            let alpha_bps = req("alpha_bps")?
                .parse::<u32>()
                .map_err(|_| "invalid u32 in field alpha_bps".to_owned())?;
            let snapshot_hash = req_hash("alpha_snap")?;
            let cost_model_name = req("alpha_model")?.to_owned();
            validate_label(&cost_model_name)?;
            Some(CalibratedErrorBand::new(
                cost_model_name,
                alpha_bps,
                snapshot_hash,
            ))
        } else {
            None
        };

        let pinned_utility_anchor = if pr31_key_count == PR31_ANCHOR_AUDIT_KEYS.len() {
            let req_bool = |k: &str| -> Result<bool, String> {
                match req(k)? {
                    "0" => Ok(false),
                    "1" => Ok(true),
                    other => Err(format!("invalid boolean {other} in field {k}")),
                }
            };
            let anchor_digest = req_hash("util_anchor")?;
            let contract_id = req("anchor_contract")?.to_owned();
            let required_scope = ProofScope::parse(req("anchor_scope")?)?;
            let allowed_axioms = req("anchor_axioms")?
                .parse::<u32>()
                .map_err(|_| "invalid u32 in field anchor_axioms".to_owned())?;
            let replay_required = req_bool("anchor_replay")?;
            let core_admit_required = req_bool("anchor_admit")?;
            let allow_unproved_conjectures = req_bool("anchor_unproved")?;
            let utility_spec_digest = req_hash("anchor_util_dig")?;
            let contract_rules_digest = req_hash("anchor_rules_dig")?;
            let anchor = PinnedUtilityAnchor {
                contract_id,
                required_scope,
                allowed_axioms,
                replay_required,
                core_admit_required,
                allow_unproved_conjectures,
                utility_spec_digest,
                contract_rules_digest,
                anchor_digest,
            };
            anchor
                .verify_invariants()
                .map_err(|e| format!("pinned utility anchor invariant failed: {e}"))?;
            Some(anchor)
        } else {
            None
        };

        let (activation_mode, switch_thm_hash, install_apply_cost, continue_search_cost) =
            if pr21_key_count == PR21_SWITCH_AUDIT_KEYS.len() {
                let mode_str = req("act_mode")?;
                let mode = ActivationMode::from_tag(mode_str)
                    .ok_or_else(|| format!("invalid activation mode: {mode_str}"))?;
                let sw_thm = opt_hash("switch_thm")?;
                match mode {
                    ActivationMode::ColdInstall | ActivationMode::RiskFallbackToDeductive
                        if sw_thm.is_some() =>
                    {
                        return Err(format!(
                            "{mode} activation record must not carry switch_thm"
                        ));
                    }
                    ActivationMode::ProvedUpgrade
                    | ActivationMode::ProbabilisticPromotion
                    | ActivationMode::DeductiveEscalationRepromote
                        if sw_thm.is_none() =>
                    {
                        return Err(format!(
                            "{mode} activation record missing required switch_thm"
                        ));
                    }
                    _ => {}
                }
                (
                    mode,
                    sw_thm,
                    req_u64("apply_cost")?,
                    req_u64("cont_search")?,
                )
            } else {
                (ActivationMode::ProvedUpgrade, None, 0, 0)
            };

        let kind_tag = req("kind")?;
        if kind_tag != "worker_upgrade" && kind_tag != "policy_self_upgrade" {
            return Err(format!("invalid activation kind: {kind_tag}"));
        }
        let label = req("label")?;
        validate_label(label)?;

        let migration_tag = req("mig_tag")?
            .parse::<u8>()
            .map_err(|_| "invalid u8 in field mig_tag".to_owned())?;
        if migration_tag != 1 && migration_tag != 2 {
            return Err(format!("invalid or unverified mig_tag: {migration_tag}"));
        }
        let migration_thm_hash = opt_hash("mig_thm")?;
        if (migration_tag == 2) != migration_thm_hash.is_some() {
            return Err(format!(
                "mig_tag={migration_tag} inconsistent with mig_thm presence"
            ));
        }

        let prev_module_hash = req_hash("prev_mod")?;
        let new_module_hash = req_hash("new_mod")?;
        let prev_policy_hash = req_hash("prev_pol")?;
        let new_policy_hash = req_hash("new_pol")?;
        if kind_tag == PatchKind::WorkerUpgrade.tag() {
            if prev_policy_hash != new_policy_hash {
                return Err("worker_upgrade must not alter policy hash".to_owned());
            }
            if score.module_hash != new_module_hash {
                return Err("score.module_hash != new_mod for worker_upgrade".to_owned());
            }
        } else {
            if prev_module_hash != new_module_hash {
                return Err("policy_self_upgrade must not alter worker module hash".to_owned());
            }
            if score.module_hash != new_policy_hash {
                return Err("score.module_hash != new_pol for policy_self_upgrade".to_owned());
            }
        }

        let chain = if chain_key_count == CHAIN_AUDIT_KEYS.len() {
            let migration_hash = opt_hash("mig_hash")?;
            if (migration_tag == 2) != migration_hash.is_some() {
                return Err("mig_tag inconsistent with mig_hash presence".to_owned());
            }
            let prior_raw = req("prior_order")?;
            let new_prior_order = if prior_raw == "none" {
                Vec::new()
            } else {
                let mut out = Vec::new();
                for item in prior_raw.split(',') {
                    out.push(
                        item.parse::<u64>()
                            .map_err(|_| format!("invalid u64 in prior_order: {item}"))?,
                    );
                }
                out
            };
            if kind_tag == PatchKind::WorkerUpgrade.tag() && !new_prior_order.is_empty() {
                return Err("worker_upgrade must not carry prior_order".to_owned());
            }
            Some(ActivationChain {
                seq: req_u64("seq")?,
                prev_record_hash: req_hash("prev_rec")?,
                record_hash: req_hash("rec_hash")?,
                prev_archive_entries: req_usize("prev_arch_n")?,
                prev_archive_root: req_hash("prev_arch_root")?,
                new_archive_entries: req_usize("new_arch_n")?,
                new_archive_root: req_hash("new_arch_root")?,
                next_cursor: req_u64("next_cursor")?,
                next_horizon: req_u64("next_horizon")?,
                migration_hash,
                new_prior_order,
                wall_ns: score.wall_ns,
            })
        } else {
            None
        };

        let risk_audit = if pr36_key_count == PR36_RISK_AUDIT_KEYS.len() {
            let activated = if kind_tag == PatchKind::WorkerUpgrade.tag() {
                new_module_hash
            } else {
                new_policy_hash
            };
            Some(RiskAuditRecord::decode_fields(&fields, activated)?)
        } else {
            None
        };

        Ok(Self {
            policy_ver,
            activation_mode,
            kind_tag: kind_tag.to_owned(),
            label: label.to_owned(),
            prev_snapshot_id: req_hash("prev_snap")?,
            new_snapshot_id: req_hash("new_snap")?,
            prev_module_hash,
            new_module_hash,
            prev_policy_hash,
            new_policy_hash,
            search_cursor: req_u64("cursor")?,
            remaining_horizon: req_u64("horizon")?,
            patch_hash: req_hash("patch")?,
            cert_digest: req_hash("cert")?,
            migration_tag,
            proven_install_lower_bound: req_u64("install_lb")?,
            proven_continue_upper_bound: req_u64("continue_ub")?,
            install_now_value: score.solved,
            continue_current_value: score.total,
            search_fuel: score.search_fuel,
            cert_check_fuel: score.cert_prod_fuel,
            check_overhead_fuel: score.check_fuel,
            migration_fuel: score.archive_fuel,
            install_fuel: score.install_fuel,
            install_apply_cost,
            continue_search_cost,
            switch_thm_hash,
            migration_thm_hash,
            refines_thm_hash: opt_hash("ref_thm")?,
            obligation,
            chain,
            pinned_utility_anchor,
            calibrated_band,
            risk_audit,
        })
    }
}

/// Single snapshot-bound writer for active worker/policy promotion.
#[derive(Debug, Clone)]
pub struct Activator {
    snapshot: ActivationSnapshot,
    active_prior_order: Vec<u64>,
    history: Vec<ActivationRecord>,
    pinned_utility_anchor: Option<PinnedUtilityAnchor>,
    calibrated_band: Option<CalibratedErrorBand>,
    risk_ledger: Option<RiskLedger>,
}

impl Activator {
    pub fn new(initial_snapshot: ActivationSnapshot, initial_prior_order: Vec<u64>) -> Self {
        Self {
            snapshot: initial_snapshot,
            active_prior_order: initial_prior_order,
            history: Vec::new(),
            pinned_utility_anchor: None,
            calibrated_band: None,
            risk_ledger: None,
        }
    }

    /// Creates an `Activator` permanently bound to an immutable `PinnedUtilityAnchor`.
    /// No candidate discovery policy can weaken proof obligations, skip `Core::replay`
    /// or `Core::admit`, widen axioms, or mutate `U_D` once pinned.
    ///
    /// Enables a conservative default `CalibratedErrorBand` (`alpha_bps = 3035`, matching
    /// the worst-case cell p99 distortion across calibrated silicon) so anchored activations
    /// enforce interval dominance by default unless explicitly reconfigured.
    pub fn with_pinned_utility_anchor(
        initial_snapshot: ActivationSnapshot,
        initial_prior_order: Vec<u64>,
        anchor: PinnedUtilityAnchor,
    ) -> Result<Self, UtilityAnchorError> {
        anchor.verify_invariants()?;
        Ok(Self {
            snapshot: initial_snapshot,
            active_prior_order: initial_prior_order,
            history: Vec::new(),
            pinned_utility_anchor: Some(anchor),
            calibrated_band: Some(CalibratedErrorBand::pinned_synthetic(
                "throughput_x86",
                3_035,
            )),
            risk_ledger: None,
        })
    }

    /// Binds an immutable PR-36 `RiskPolicySpec` to this `Activator`, enabling
    /// commit-then-challenge probabilistic promotions, cumulative union-bound risk
    /// tracking, automatic fallback to the `eps = 0` incumbent, and adaptive escalation.
    pub fn with_risk_policy(mut self, policy: RiskPolicySpec) -> Result<Self, RiskLedgerError> {
        let initial_incumbent = if self.snapshot.active_module_hash == [0u8; 32] {
            None
        } else {
            Some(self.snapshot.active_module_hash)
        };
        self.risk_ledger = Some(RiskLedger::new(policy, initial_incumbent)?);
        Ok(self)
    }

    pub fn risk_ledger(&self) -> Option<&RiskLedger> {
        self.risk_ledger.as_ref()
    }

    pub fn risk_ledger_mut(&mut self) -> Option<&mut RiskLedger> {
        self.risk_ledger.as_mut()
    }

    /// Explicitly marks a theorem hash as admitted under `ProofScope::ProbabilisticBound`
    /// so no deductive (`eps = 0`) obligation or `RefThm` chain may ever cite it.
    pub fn tag_probabilistic_theorem(&mut self, thm_hash: Hash) {
        if let Some(ref mut ledger) = self.risk_ledger {
            ledger.tag_probabilistic_theorem(thm_hash);
        }
    }

    pub fn current_audit_tip(&self) -> Hash {
        self.history
            .last()
            .and_then(|r| r.chain.as_ref())
            .map_or([0u8; 32], |c| c.record_hash)
    }

    /// Step A of PR-36 Commit-Then-Challenge: commits the candidate's CAS content hash
    /// strictly BEFORE any host challenge entropy is drawn.
    pub fn commit_candidate(
        &mut self,
        core: &Core,
        candidate_module_hash: Hash,
    ) -> Result<CandidateCommitment, ActivationError> {
        if core.get_wasm(&candidate_module_hash).is_err() {
            return Err(ActivationError::CoreAdmitFailed(format!(
                "candidate wasm module {} must be stored in CAS before commitment",
                to_hex(&candidate_module_hash)
            )));
        }
        let prev_audit_hash = core
            .scores()
            .map_err(|e| ActivationError::CoreAdmitFailed(format!("read existing audit log: {e}")))?
            .iter()
            .rev()
            .find(|s| s.split == ACTIVATION_AUDIT_SPLIT)
            .and_then(|s| ActivationRecord::from_score_record(s).ok())
            .and_then(|r| r.record_hash())
            .unwrap_or_else(|| self.current_audit_tip());
        let ledger = self.risk_ledger.as_mut().ok_or_else(|| {
            ActivationError::RiskLedger(RiskLedgerError::InvalidRiskParameter(
                "Activator has no pinned RiskPolicySpec configured".to_owned(),
            ))
        })?;
        Ok(ledger.commit_candidate(candidate_module_hash, prev_audit_hash))
    }

    /// Step B of PR-36 Commit-Then-Challenge: draws fresh 32-byte host entropy strictly
    /// AFTER `commitment` was recorded, rejecting zero, constant, candidate-derived, or
    /// replayed entropy.
    pub fn draw_host_challenge(
        &mut self,
        commitment: &CandidateCommitment,
        entropy_source: &mut dyn HostEntropySource,
    ) -> Result<ChallengeReceipt, ActivationError> {
        let ledger = self.risk_ledger.as_mut().ok_or_else(|| {
            ActivationError::RiskLedger(RiskLedgerError::InvalidRiskParameter(
                "Activator has no pinned RiskPolicySpec configured".to_owned(),
            ))
        })?;
        Ok(ledger.draw_host_challenge(commitment, entropy_source)?)
    }

    fn collect_known_probabilistic_thms(&self, core: &Core) -> BTreeSet<Hash> {
        let mut set = collect_probabilistic_thm_hashes_from_core(core);
        if let Some(ref ledger) = self.risk_ledger {
            set.extend(ledger.probabilistic_thm_hashes.iter().copied());
        }
        set
    }

    /// Binds a calibrated `alpha` error band to this `Activator` so every upgrade
    /// requires strict interval dominance `V_D_lower(installNow(p)) > V_D_upper(continueCurrentPolicy)`.
    pub fn with_calibrated_band(mut self, band: CalibratedErrorBand) -> Self {
        self.calibrated_band = Some(band);
        self
    }

    pub fn set_calibrated_band(&mut self, band: Option<CalibratedErrorBand>) {
        self.calibrated_band = band;
    }

    pub fn calibrated_band(&self) -> Option<&CalibratedErrorBand> {
        self.calibrated_band.as_ref()
    }

    pub fn pinned_utility_anchor(&self) -> Option<&PinnedUtilityAnchor> {
        self.pinned_utility_anchor.as_ref()
    }

    pub fn snapshot(&self) -> &ActivationSnapshot {
        &self.snapshot
    }

    pub fn active_module_hash(&self) -> Hash {
        self.snapshot.active_module_hash
    }

    pub fn active_policy_hash(&self) -> Hash {
        self.snapshot.active_policy_hash
    }

    pub fn active_prior_order(&self) -> &[u64] {
        &self.active_prior_order
    }

    pub fn history(&self) -> &[ActivationRecord] {
        &self.history
    }

    /// Refresh observable search cursor, remaining horizon, and CAS archive root
    /// without ever altering active module or active policy hashes.
    pub fn sync_observation(
        &mut self,
        core: &Core,
        search_cursor: u64,
        remaining_horizon: u64,
    ) -> &ActivationSnapshot {
        self.snapshot = ActivationSnapshot::from_core(
            core,
            self.snapshot.active_module_hash,
            self.snapshot.active_policy_hash,
            search_cursor,
            remaining_horizon,
        );
        &self.snapshot
    }

    /// Advance the search cursor and recompute snapshot ID without modifying active code.
    pub fn advance_cursor(&mut self, next_cursor: u64) -> &ActivationSnapshot {
        self.snapshot = ActivationSnapshot::new(
            self.snapshot.active_module_hash,
            self.snapshot.active_policy_hash,
            next_cursor,
            self.snapshot.remaining_horizon,
            self.snapshot.archive_entries,
            self.snapshot.archive_root,
        );
        &self.snapshot
    }

    /// Update the remaining horizon and recompute snapshot ID without modifying active code.
    pub fn set_remaining_horizon(&mut self, remaining_horizon: u64) -> &ActivationSnapshot {
        self.snapshot = ActivationSnapshot::new(
            self.snapshot.active_module_hash,
            self.snapshot.active_policy_hash,
            self.snapshot.search_cursor,
            remaining_horizon,
            self.snapshot.archive_entries,
            self.snapshot.archive_root,
        );
        &self.snapshot
    }

    /// Cold installation of a certified initial worker when no prior incumbent
    /// activation exists (`seq == 0`). Distinct from `activate` / proved upgrades:
    /// requires no synthetic incumbent baseline, emits `ActivationMode::ColdInstall`
    /// with `switch_thm_hash: None` and zero rollout claims, and rejects any attempt
    /// to run after a prior activation or on a `Refines` upgrade obligation.
    pub fn cold_install(
        &mut self,
        core: &mut Core,
        label: String,
        candidate_module_hash: Hash,
        migration_status: MigrationProofStatus,
        contract_obligation: &Obligation,
    ) -> Result<ActivationRecord, ActivationError> {
        validate_label(&label).map_err(ActivationError::CoreAdmitFailed)?;
        let expected_snap_id = ActivationSnapshot::compute_snapshot_id(
            &self.snapshot.active_module_hash,
            &self.snapshot.active_policy_hash,
            self.snapshot.search_cursor,
            self.snapshot.remaining_horizon,
            self.snapshot.archive_entries,
            &self.snapshot.archive_root,
        );
        if self.snapshot.snapshot_id != expected_snap_id
            || self.snapshot.archive_entries != core.entries().len()
            || self.snapshot.archive_root != compute_archive_root(core.entries())
        {
            return Err(ActivationError::StaleSnapshot);
        }

        if !self.history.is_empty() {
            return Err(ActivationError::CoreAdmitFailed(
                "cold_install is only permitted when no prior activation exists".to_owned(),
            ));
        }
        let existing_scores = core
            .scores()
            .map_err(|e| ActivationError::CoreAdmitFailed(format!("read existing audit log: {e}")))?;
        if existing_scores
            .iter()
            .any(|s| s.split == ACTIVATION_AUDIT_SPLIT)
        {
            return Err(ActivationError::CoreAdmitFailed(
                "cold_install rejected: CAS audit log already contains a prior activation"
                    .to_owned(),
            ));
        }

        if contract_obligation.is_upgrade() {
            return Err(ActivationError::CoreAdmitFailed(
                "cold_install rejected: upgrade obligation with old_module_hash requires a proved switch upgrade"
                    .to_owned(),
            ));
        }
        if contract_obligation.candidate_module_hash != candidate_module_hash {
            return Err(ActivationError::CoreAdmitFailed(format!(
                "cold_install obligation candidate {} != module {}",
                to_hex(&contract_obligation.candidate_module_hash),
                to_hex(&candidate_module_hash)
            )));
        }
        if core.get_wasm(&candidate_module_hash).is_err() {
            return Err(ActivationError::CoreAdmitFailed(format!(
                "candidate wasm module {} is not registered in CAS",
                to_hex(&candidate_module_hash)
            )));
        }

        match migration_status {
            MigrationProofStatus::Unverified => {
                return Err(ActivationError::UnverifiedMigration);
            }
            MigrationProofStatus::Verified { thm_hash, .. } => {
                let entries = core.entries_by_thm(&thm_hash);
                if entries.is_empty()
                    || !entries
                        .iter()
                        .any(|e| e.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS == 0)
                {
                    return Err(ActivationError::UnverifiedMigration);
                }
            }
            MigrationProofStatus::NotRequired => {}
        }
        if contract_obligation.migration_required {
            let Some(ref mig) = contract_obligation.migration else {
                return Err(ActivationError::UnverifiedMigration);
            };
            let expected_fwd = mig
                .expected_forward_thm_hash()
                .map_err(map_obligation_err)?;
            match migration_status {
                MigrationProofStatus::Verified {
                    migration_hash,
                    thm_hash,
                } if migration_hash == mig.forward_module_hash && thm_hash == expected_fwd => {}
                _ => return Err(ActivationError::UnverifiedMigration),
            }
        } else if let (
            Some(ref mig),
            MigrationProofStatus::Verified {
                migration_hash,
                thm_hash,
            },
        ) = (&contract_obligation.migration, migration_status)
        {
            let expected_fwd = mig
                .expected_forward_thm_hash()
                .map_err(map_obligation_err)?;
            if migration_hash != mig.forward_module_hash || thm_hash != expected_fwd {
                return Err(ActivationError::UnverifiedMigration);
            }
        }

        if contract_obligation.scope.is_probabilistic() {
            return Err(ActivationError::RiskLedger(
                RiskLedgerError::ScopeViolation(format!(
                    "cold_install requires an eps=0 deductive obligation, got {}",
                    contract_obligation.scope
                )),
            ));
        }

        let prob_thms = self.collect_known_probabilistic_thms(core);
        let verified = contract_obligation
            .verify_with_probabilistic_theorems(core, &prob_thms)
            .map_err(map_obligation_err)?;
        let persisted = contract_obligation
            .to_persisted()
            .map_err(map_obligation_err)?;
        let ob_digest = contract_obligation.digest().map_err(map_obligation_err)?;

        let patch = ActivationPatch {
            candidate_module_hash,
            label,
            kind: PatchKind::WorkerUpgrade,
            migration_status,
        };
        let actual_patch_hash = patch.patch_hash();
        let prev_snapshot = self.snapshot.clone();
        let cert_digest = SwitchCertificate::compute_cold_install_digest(
            &prev_snapshot.snapshot_id,
            prev_snapshot.search_cursor,
            prev_snapshot.remaining_horizon,
            &actual_patch_hash,
            migration_status.tag_byte(),
            &ob_digest,
        );

        let new_snapshot = ActivationSnapshot::from_core(
            core,
            candidate_module_hash,
            prev_snapshot.active_policy_hash,
            prev_snapshot.search_cursor,
            prev_snapshot.remaining_horizon,
        );
        let migration_hash = match migration_status {
            MigrationProofStatus::Verified { migration_hash, .. } => Some(migration_hash),
            MigrationProofStatus::NotRequired | MigrationProofStatus::Unverified => None,
        };
        let migration_thm_hash = verified
            .migration_thm_hash
            .or_else(|| migration_status.thm_hash());

        let mut chain = ActivationChain {
            seq: 0,
            prev_record_hash: [0u8; 32],
            record_hash: [0u8; 32],
            prev_archive_entries: prev_snapshot.archive_entries,
            prev_archive_root: prev_snapshot.archive_root,
            new_archive_entries: new_snapshot.archive_entries,
            new_archive_root: new_snapshot.archive_root,
            next_cursor: new_snapshot.search_cursor,
            next_horizon: new_snapshot.remaining_horizon,
            migration_hash,
            new_prior_order: Vec::new(),
            wall_ns: 0,
        };
        let mut record = ActivationRecord {
            policy_ver: POLICY_VER_V2,
            activation_mode: ActivationMode::ColdInstall,
            kind_tag: PatchKind::WorkerUpgrade.tag().to_owned(),
            label: patch.label,
            prev_snapshot_id: prev_snapshot.snapshot_id,
            new_snapshot_id: new_snapshot.snapshot_id,
            prev_module_hash: prev_snapshot.active_module_hash,
            new_module_hash: candidate_module_hash,
            prev_policy_hash: prev_snapshot.active_policy_hash,
            new_policy_hash: prev_snapshot.active_policy_hash,
            search_cursor: prev_snapshot.search_cursor,
            remaining_horizon: prev_snapshot.remaining_horizon,
            patch_hash: actual_patch_hash,
            cert_digest,
            migration_tag: migration_status.tag_byte(),
            proven_install_lower_bound: 0,
            proven_continue_upper_bound: 0,
            install_now_value: 0,
            continue_current_value: 0,
            search_fuel: 0,
            cert_check_fuel: 0,
            check_overhead_fuel: 0,
            migration_fuel: 0,
            install_fuel: 0,
            install_apply_cost: 0,
            continue_search_cost: 0,
            switch_thm_hash: None,
            migration_thm_hash,
            refines_thm_hash: None,
            obligation: Some(persisted),
            chain: None,
            pinned_utility_anchor: None,
            calibrated_band: None,
            risk_audit: None,
        };
        let activated = record.activated_hash();
        chain.record_hash = record.compute_record_hash(&chain, &activated, chain.wall_ns);
        record.chain = Some(chain);

        core.record_score(record.to_score_record())
            .map_err(|e| ActivationError::CoreAdmitFailed(format!("record cold_install log: {e}")))?;

        self.snapshot = new_snapshot;
        if let Some(ref mut ledger) = self.risk_ledger {
            ledger.record_deductive_incumbent(candidate_module_hash);
        }
        self.history.push(record.clone());
        Ok(record)
    }

    pub fn activate(
        &mut self,
        core: &mut Core,
        deployment: &RolloutDeployment,
        rollout: &ContinuationRollout,
        patch: &ActivationPatch,
        cert: &SwitchCertificate,
        admit_obligation: Option<CoreAdmitObligation<'_>>,
    ) -> Result<ActivationRecord, ActivationError> {
        self.activate_inner(
            core,
            deployment,
            rollout,
            patch,
            cert,
            admit_obligation,
            None,
            None,
            None,
            None,
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub fn activate_with_obligation(
        &mut self,
        core: &mut Core,
        deployment: &RolloutDeployment,
        rollout: &ContinuationRollout,
        patch: &ActivationPatch,
        cert: &SwitchCertificate,
        admit_obligation: Option<CoreAdmitObligation<'_>>,
        contract_obligation: &Obligation,
    ) -> Result<ActivationRecord, ActivationError> {
        self.activate_inner(
            core,
            deployment,
            rollout,
            patch,
            cert,
            admit_obligation,
            Some(contract_obligation),
            None,
            None,
            None,
        )
    }

    /// Proved upgrade accepting explicit caller-supplied switch-theorem proof evidence
    /// (`.holb` bytes or an already-admitted theorem hash). Rejects `ConcreteWitness`
    /// or any theorem whose conclusion does not exactly match `C_SWITCH_GATE_CLAIM`
    /// without mutating active state or the `Core` ledger.
    #[allow(clippy::too_many_arguments)]
    pub fn activate_with_switch_proof(
        &mut self,
        core: &mut Core,
        deployment: &RolloutDeployment,
        rollout: &ContinuationRollout,
        patch: &ActivationPatch,
        cert: &SwitchCertificate,
        admit_obligation: Option<CoreAdmitObligation<'_>>,
        contract_obligation: Option<&Obligation>,
        switch_proof: SwitchProofEvidence<'_>,
    ) -> Result<ActivationRecord, ActivationError> {
        self.activate_inner(
            core,
            deployment,
            rollout,
            patch,
            cert,
            admit_obligation,
            contract_obligation,
            Some(switch_proof),
            None,
            None,
        )
    }

    /// PR-31 discovery policy self-upgrade gate bound strictly to the Activator's
    /// immutable `PinnedUtilityAnchor`. Validates `policy_guard` and the candidate
    /// policy Wasm's metered execution & zero-tamper governance slot BEFORE checking
    /// continuation dominance or mutating `Core` or active state.
    #[allow(clippy::too_many_arguments)]
    pub fn activate_with_pinned_anchor(
        &mut self,
        core: &mut Core,
        deployment: &RolloutDeployment,
        rollout: &ContinuationRollout,
        patch: &ActivationPatch,
        cert: &SwitchCertificate,
        admit_obligation: Option<CoreAdmitObligation<'_>>,
        contract_obligation: Option<&Obligation>,
        switch_proof: Option<SwitchProofEvidence<'_>>,
        policy_guard: &DiscoveryPolicyGuard,
    ) -> Result<ActivationRecord, ActivationError> {
        let Some(ref anchor) = self.pinned_utility_anchor else {
            return Err(ActivationError::CoreAdmitFailed(format!(
                "utility_anchor_violation: {}",
                UtilityAnchorError::InvalidAnchor(
                    "Activator has no pinned utility anchor".to_owned()
                )
            )));
        };
        anchor.check_guard(policy_guard).map_err(|e| {
            ActivationError::CoreAdmitFailed(format!("utility_anchor_violation: {e}"))
        })?;
        self.activate_inner(
            core,
            deployment,
            rollout,
            patch,
            cert,
            admit_obligation,
            contract_obligation,
            switch_proof,
            Some(policy_guard),
            None,
        )
    }

    /// PR-32 promotion gate supporting an optional promotion-time Goodhart sanity check
    /// alongside calibrated `alpha` error-band interval dominance.
    #[allow(clippy::too_many_arguments)]
    pub fn activate_with_goodhart_check(
        &mut self,
        core: &mut Core,
        deployment: &RolloutDeployment,
        rollout: &ContinuationRollout,
        patch: &ActivationPatch,
        cert: &SwitchCertificate,
        admit_obligation: Option<CoreAdmitObligation<'_>>,
        contract_obligation: Option<&Obligation>,
        switch_proof: Option<SwitchProofEvidence<'_>>,
        policy_guard: Option<&DiscoveryPolicyGuard>,
        goodhart_check: Option<&GoodhartSanityCheck>,
    ) -> Result<ActivationRecord, ActivationError> {
        self.activate_inner(
            core,
            deployment,
            rollout,
            patch,
            cert,
            admit_obligation,
            contract_obligation,
            switch_proof,
            policy_guard,
            goodhart_check,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn activate_inner(
        &mut self,
        core: &mut Core,
        deployment: &RolloutDeployment,
        rollout: &ContinuationRollout,
        patch: &ActivationPatch,
        cert: &SwitchCertificate,
        admit_obligation: Option<CoreAdmitObligation<'_>>,
        contract_obligation: Option<&Obligation>,
        switch_proof: Option<SwitchProofEvidence<'_>>,
        policy_guard: Option<&DiscoveryPolicyGuard>,
        goodhart_check: Option<&GoodhartSanityCheck>,
    ) -> Result<ActivationRecord, ActivationError> {
        if cert.expected_cursor != self.snapshot.search_cursor {
            return Err(ActivationError::StaleCursor);
        }
        if cert.expected_horizon != self.snapshot.remaining_horizon {
            return Err(ActivationError::StaleHorizon);
        }
        if cert.expected_snapshot_id != self.snapshot.snapshot_id {
            return Err(ActivationError::StaleSnapshot);
        }
        let expected_snap_id = ActivationSnapshot::compute_snapshot_id(
            &self.snapshot.active_module_hash,
            &self.snapshot.active_policy_hash,
            self.snapshot.search_cursor,
            self.snapshot.remaining_horizon,
            self.snapshot.archive_entries,
            &self.snapshot.archive_root,
        );
        if self.snapshot.snapshot_id != expected_snap_id
            || self.snapshot.archive_entries != core.entries().len()
            || self.snapshot.archive_root != compute_archive_root(core.entries())
        {
            return Err(ActivationError::StaleSnapshot);
        }
        validate_label(&patch.label).map_err(ActivationError::CoreAdmitFailed)?;

        let existing_scores = core
            .scores()
            .map_err(|e| ActivationError::CoreAdmitFailed(format!("read existing audit log: {e}")))?;
        let existing_act: Vec<&ScoreRecord> = existing_scores
            .iter()
            .filter(|s| s.split == ACTIVATION_AUDIT_SPLIT)
            .collect();
        let (seq, prev_record_hash, prior_anchor_digest) = if let Some(last_score) =
            existing_act.last()
        {
            let last_rec = ActivationRecord::from_score_record(last_score)
                .map_err(|e| ActivationError::CoreAdmitFailed(format!("corrupt prior audit log: {e}")))?;
            if last_rec.new_module_hash != self.snapshot.active_module_hash
                || last_rec.new_policy_hash != self.snapshot.active_policy_hash
            {
                return Err(ActivationError::StaleSnapshot);
            }
            let Some(last_chain) = last_rec.chain else {
                return Err(ActivationError::CoreAdmitFailed(
                    "cannot append chained activation after legacy unchained record".to_owned(),
                ));
            };
            (
                last_chain.seq.checked_add(1).ok_or_else(|| {
                    ActivationError::CoreAdmitFailed("activation sequence overflow".to_owned())
                })?,
                last_chain.record_hash,
                last_rec
                    .pinned_utility_anchor
                    .as_ref()
                    .map(|a| a.anchor_digest),
            )
        } else {
            (0u64, [0u8; 32], None)
        };

        if let Some(prev_anchor) = prior_anchor_digest {
            let cur_anchor = self
                .pinned_utility_anchor
                .as_ref()
                .map(|a| a.anchor_digest);
            if cur_anchor != Some(prev_anchor) {
                return Err(ActivationError::CoreAdmitFailed(format!(
                    "utility_anchor_violation: {}",
                    UtilityAnchorError::AnchorDigestMismatch {
                        expected: prev_anchor,
                        got: cur_anchor.unwrap_or([0u8; 32]),
                    }
                )));
            }
        }

        if let Some(ref anchor) = self.pinned_utility_anchor {
            anchor.verify_invariants().map_err(|e| {
                ActivationError::CoreAdmitFailed(format!("utility_anchor_violation: {e}"))
            })?;
            let guard = policy_guard.ok_or_else(|| {
                ActivationError::CoreAdmitFailed(format!(
                    "utility_anchor_violation: {}",
                    UtilityAnchorError::MissingPolicyGuard
                ))
            })?;
            anchor.check_guard(guard).map_err(|e| {
                ActivationError::CoreAdmitFailed(format!("utility_anchor_violation: {e}"))
            })?;
            if matches!(patch.kind, PatchKind::PolicySelfUpgrade { .. }) {
                anchor
                    .check_policy_wasm(core, &patch.candidate_module_hash, DISCOVERY_POLICY_FUEL)
                    .map_err(|e| {
                        ActivationError::CoreAdmitFailed(format!("utility_anchor_violation: {e}"))
                    })?;
            }
        }

        let actual_patch_hash = patch.patch_hash();
        if cert.patch_hash != actual_patch_hash {
            return Err(ActivationError::PatchHashMismatch);
        }

        let expected_digest = match (&self.pinned_utility_anchor, contract_obligation) {
            (Some(anchor), ob_opt) => {
                let ob_digest = match ob_opt {
                    Some(ob) => Some(ob.digest().map_err(map_obligation_err)?),
                    None => None,
                };
                SwitchCertificate::compute_digest_with_anchor(
                    &self.snapshot.snapshot_id,
                    self.snapshot.search_cursor,
                    self.snapshot.remaining_horizon,
                    &actual_patch_hash,
                    patch.migration_status.tag_byte(),
                    cert.proven_install_lower_bound,
                    cert.proven_continue_upper_bound,
                    &anchor.anchor_digest,
                    ob_digest.as_ref(),
                )
            }
            (None, Some(ob)) => {
                let ob_digest = ob.digest().map_err(map_obligation_err)?;
                SwitchCertificate::compute_digest_v2(
                    &self.snapshot.snapshot_id,
                    self.snapshot.search_cursor,
                    self.snapshot.remaining_horizon,
                    &actual_patch_hash,
                    patch.migration_status.tag_byte(),
                    cert.proven_install_lower_bound,
                    cert.proven_continue_upper_bound,
                    &ob_digest,
                )
            }
            (None, None) => SwitchCertificate::compute_digest(
                &self.snapshot.snapshot_id,
                self.snapshot.search_cursor,
                self.snapshot.remaining_horizon,
                &actual_patch_hash,
                patch.migration_status.tag_byte(),
                cert.proven_install_lower_bound,
                cert.proven_continue_upper_bound,
            ),
        };
        if cert.cert_digest != expected_digest {
            return Err(ActivationError::ForgedCertificate);
        }

        match patch.migration_status {
            MigrationProofStatus::Unverified => {
                return Err(ActivationError::UnverifiedMigration);
            }
            MigrationProofStatus::Verified { thm_hash, .. } => {
                let entries = core.entries_by_thm(&thm_hash);
                if entries.is_empty()
                    || !entries
                        .iter()
                        .any(|e| e.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS == 0)
                {
                    return Err(ActivationError::UnverifiedMigration);
                }
            }
            MigrationProofStatus::NotRequired => {}
        }

        if !rollout.candidate_patch.is_safe(&rollout.current_worker) {
            return Err(ActivationError::UnverifiedMigration);
        }

        if let Some(check) = goodhart_check {
            check.verify().map_err(|violation| {
                ActivationError::CoreAdmitFailed(format!(
                    "goodhart_sanity_check_failed: {violation}"
                ))
            })?;
        }

        let outcome = if let Some(ref band) = self.calibrated_band {
            validate_label(&band.cost_model_name).map_err(ActivationError::CoreAdmitFailed)?;
            let interval = rollout.evaluate_with_band(deployment, &self.snapshot, band);
            if !interval.interval_strictly_dominates() {
                return Err(ActivationError::ContinuationNotBetter {
                    install_now: interval.install_now_lower_bound,
                    continue_current: interval.continue_current_upper_bound,
                });
            }
            if cert.proven_install_lower_bound > interval.install_now_lower_bound
                || interval.continue_current_upper_bound > cert.proven_continue_upper_bound
            {
                return Err(ActivationError::ForgedCertificate);
            }
            if cert.proven_install_lower_bound <= cert.proven_continue_upper_bound {
                return Err(ActivationError::ContinuationNotBetter {
                    install_now: cert.proven_install_lower_bound,
                    continue_current: cert.proven_continue_upper_bound,
                });
            }
            interval.point
        } else {
            let outcome = rollout.evaluate(deployment, &self.snapshot);
            if cert.proven_install_lower_bound > outcome.install_now
                || outcome.continue_current > cert.proven_continue_upper_bound
            {
                return Err(ActivationError::ForgedCertificate);
            }
            if !outcome.install_strictly_better()
                || cert.proven_install_lower_bound <= cert.proven_continue_upper_bound
            {
                return Err(ActivationError::ContinuationNotBetter {
                    install_now: outcome.install_now,
                    continue_current: outcome.continue_current,
                });
            }
            outcome
        };

        if core.get_wasm(&patch.candidate_module_hash).is_err() {
            return Err(ActivationError::CoreAdmitFailed(format!(
                "candidate wasm module {} is not registered in CAS",
                to_hex(&patch.candidate_module_hash)
            )));
        }

        if matches!(patch.kind, PatchKind::WorkerUpgrade) {
            verify_grounded_worker_rollout(
                core,
                &self.snapshot.active_module_hash,
                &patch.candidate_module_hash,
                rollout,
                contract_obligation,
            )?;
        }

        let install_apply_cost = rollout.candidate_patch.apply_cost();
        let continue_search_cost = rollout.current_policy.step_cost;
        let switch_params = SwitchGateInstanceParams {
            prev_snapshot_id: self.snapshot.snapshot_id,
            prev_module_hash: self.snapshot.active_module_hash,
            prev_policy_hash: self.snapshot.active_policy_hash,
            candidate_module_hash: patch.candidate_module_hash,
            patch_hash: actual_patch_hash,
            cert_digest: cert.cert_digest,
            search_cursor: self.snapshot.search_cursor,
            remaining_horizon: self.snapshot.remaining_horizon,
            check_overhead_fuel: outcome.check_overhead_charged,
            install_apply_cost,
            continue_search_cost,
            proven_install_lower_bound: cert.proven_install_lower_bound,
            proven_continue_upper_bound: cert.proven_continue_upper_bound,
            install_now_value: outcome.install_now,
            continue_current_value: outcome.continue_current,
            migration_verified: true,
            is_policy_self_upgrade: matches!(patch.kind, PatchKind::PolicySelfUpgrade { .. }),
        };

        // Pre-validate caller-supplied switch proof BEFORE any ledger mutation!
        if let Some(evidence) = switch_proof {
            match evidence {
                SwitchProofEvidence::AdmittedThm(thm_hash) => {
                    verify_switch_gate_claim(core, &switch_params, thm_hash).map_err(|e| {
                        ActivationError::CoreAdmitFailed(format!(
                            "switch theorem rejected: {e}"
                        ))
                    })?;
                }
                SwitchProofEvidence::Holb(holb_bytes) => {
                    let mut scratch = Core::in_memory();
                    admit_switch_gate_base(&mut scratch).map_err(|e| {
                        ActivationError::CoreAdmitFailed(format!(
                            "scratch switch gate base admit failed: {e}"
                        ))
                    })?;
                    let scratch_entry = scratch
                        .admit(holb_bytes, Relationship::Theorem)
                        .map_err(|e| {
                            ActivationError::CoreAdmitFailed(format!(
                                "supplied switch proof holb failed kernel check: {e}"
                            ))
                        })?;
                    verify_switch_gate_claim(&scratch, &switch_params, scratch_entry.thm_hash)
                        .map_err(|e| {
                            ActivationError::CoreAdmitFailed(format!(
                                "supplied switch proof does not prove required switch gate claim: {e}"
                            ))
                        })?;
                }
            }
        }

        let prob_thms = self.collect_known_probabilistic_thms(core);
        let (policy_ver, persisted_obligation, refines_thm_hash, migration_thm_hash) =
            if let Some(ob) = contract_obligation {
                if ob.scope.is_probabilistic() {
                    return Err(ActivationError::RiskLedger(
                        RiskLedgerError::ScopeViolation(format!(
                            "ProbabilisticBound scope ({}) must use activate_probabilistic with commit-then-challenge evidence",
                            ob.scope
                        )),
                    ));
                }
                if ob.candidate_module_hash != patch.candidate_module_hash {
                    return Err(ActivationError::CoreAdmitFailed(format!(
                        "obligation candidate module {} != patch module {}",
                        to_hex(&ob.candidate_module_hash),
                        to_hex(&patch.candidate_module_hash)
                    )));
                }
                let expected_prev = match &patch.kind {
                    PatchKind::WorkerUpgrade => self.snapshot.active_module_hash,
                    PatchKind::PolicySelfUpgrade { .. } => self.snapshot.active_policy_hash,
                };
                if let Some(old_m) = ob.old_module_hash {
                    if old_m != expected_prev {
                        return Err(ActivationError::CoreAdmitFailed(format!(
                            "obligation old module {} != active incumbent {}",
                            to_hex(&old_m),
                            to_hex(&expected_prev)
                        )));
                    }
                }
                if ob.migration_required {
                    let Some(ref mig) = ob.migration else {
                        return Err(ActivationError::UnverifiedMigration);
                    };
                    let expected_fwd = mig
                        .expected_forward_thm_hash()
                        .map_err(map_obligation_err)?;
                    match patch.migration_status {
                        MigrationProofStatus::Verified {
                            migration_hash,
                            thm_hash,
                        } if migration_hash == mig.forward_module_hash
                            && thm_hash == expected_fwd => {}
                        _ => return Err(ActivationError::UnverifiedMigration),
                    }
                } else if let (
                    Some(ref mig),
                    MigrationProofStatus::Verified {
                        migration_hash,
                        thm_hash,
                    },
                ) = (&ob.migration, patch.migration_status)
                {
                    let expected_fwd = mig
                        .expected_forward_thm_hash()
                        .map_err(map_obligation_err)?;
                    if migration_hash != mig.forward_module_hash || thm_hash != expected_fwd {
                        return Err(ActivationError::UnverifiedMigration);
                    }
                }

                ob.verify_pre_admit(core).map_err(map_obligation_err)?;

                if let Some(admit_ob) = admit_obligation {
                    verify_holb_deductive_isolation(core, admit_ob.holb, &prob_thms)?;
                    let expected_rel = ob.expected_relationship();
                    if admit_ob.relationship != expected_rel {
                        return Err(ActivationError::CoreAdmitFailed(format!(
                            "admit relationship {} does not match obligation {}",
                            admit_ob.relationship.format_cli(),
                            expected_rel.format_cli()
                        )));
                    }
                    let entry = core
                        .admit(admit_ob.holb, admit_ob.relationship)
                        .map_err(|e| ActivationError::CoreAdmitFailed(e.to_string()))?;
                    let bad_axioms = entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS;
                    if bad_axioms != 0 {
                        return Err(ActivationError::CoreAdmitFailed(format!(
                            "forbidden axiom bits admitted: 0x{bad_axioms:x}"
                        )));
                    }
                    let expected_primary = ob
                        .expected_primary_thm_hash()
                        .map_err(map_obligation_err)?;
                    if entry.thm_hash != expected_primary {
                        return Err(ActivationError::CoreAdmitFailed(format!(
                            "admitted theorem {} does not match expected obligation theorem {}",
                            to_hex(&entry.thm_hash),
                            to_hex(&expected_primary)
                        )));
                    }
                }

                let verified = ob
                    .verify_with_probabilistic_theorems(core, &prob_thms)
                    .map_err(map_obligation_err)?;
                let persisted = ob.to_persisted().map_err(map_obligation_err)?;
                let ref_thm = if ob.is_upgrade() {
                    Some(verified.primary_thm_hash)
                } else {
                    None
                };
                let mig_thm = verified
                    .migration_thm_hash
                    .or_else(|| patch.migration_status.thm_hash());
                (POLICY_VER_V2, Some(persisted), ref_thm, mig_thm)
            } else {
                let expected_prev = match &patch.kind {
                    PatchKind::WorkerUpgrade => self.snapshot.active_module_hash,
                    PatchKind::PolicySelfUpgrade { .. } => self.snapshot.active_policy_hash,
                };
                let ref_thm = match admit_obligation {
                    Some(obligation) => {
                        verify_holb_deductive_isolation(core, obligation.holb, &prob_thms)?;
                        match obligation.relationship {
                            Relationship::Refines {
                                old_module_hash,
                                new_module_hash,
                                ..
                            } if old_module_hash == expected_prev
                                && new_module_hash == patch.candidate_module_hash => {}
                            _ => {
                                return Err(ActivationError::CoreAdmitFailed(format!(
                                    "admit relationship {} does not bind Refines({} -> {})",
                                    obligation.relationship.format_cli(),
                                    to_hex(&expected_prev),
                                    to_hex(&patch.candidate_module_hash),
                                )));
                            }
                        }
                        let entry = core
                            .admit(obligation.holb, obligation.relationship)
                            .map_err(|e| ActivationError::CoreAdmitFailed(e.to_string()))?;
                        let bad_axioms = entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS;
                        if bad_axioms != 0 {
                            return Err(ActivationError::CoreAdmitFailed(format!(
                                "forbidden axiom bits admitted: 0x{bad_axioms:x}"
                            )));
                        }
                        verify_deductive_thm_isolation(core, entry.thm_hash, &prob_thms)?;
                        Some(entry.thm_hash)
                    }
                    None => None,
                };
                (
                    POLICY_VER_V1,
                    None,
                    ref_thm,
                    patch.migration_status.thm_hash(),
                )
            };

        // Admit (or verify) the checked HOL-W switch theorem into `Core` AFTER all
        // obligation/pre-admit checks pass so rejected activations never pollute `Core`.
        let switch_thm_hash = match switch_proof {
            Some(SwitchProofEvidence::AdmittedThm(thm_hash)) => {
                verify_switch_gate_claim(core, &switch_params, thm_hash).map_err(|e| {
                    ActivationError::CoreAdmitFailed(format!(
                        "switch theorem verification failed: {e}"
                    ))
                })?;
                thm_hash
            }
            Some(SwitchProofEvidence::Holb(holb_bytes)) => {
                admit_switch_gate_base(core).map_err(|e| {
                    ActivationError::CoreAdmitFailed(format!(
                        "admit switch gate base failed: {e}"
                    ))
                })?;
                let entry = core
                    .admit(holb_bytes, Relationship::Theorem)
                    .map_err(|e| {
                        ActivationError::CoreAdmitFailed(format!(
                            "admit supplied switch proof failed: {e}"
                        ))
                    })?;
                verify_switch_gate_claim(core, &switch_params, entry.thm_hash).map_err(|e| {
                    ActivationError::CoreAdmitFailed(format!(
                        "admitted switch proof failed claim verification: {e}"
                    ))
                })?;
                entry.thm_hash
            }
            None => admit_live_eval_rollout_switch_thm(
                core,
                deployment,
                rollout,
                &self.snapshot,
                &switch_params,
            )?,
        };

        let prev_snapshot = self.snapshot.clone();
        let (new_module_hash, new_policy_hash, next_prior_order, patch_prior_order) =
            match &patch.kind {
                PatchKind::WorkerUpgrade => (
                    patch.candidate_module_hash,
                    prev_snapshot.active_policy_hash,
                    self.active_prior_order.clone(),
                    Vec::new(),
                ),
                PatchKind::PolicySelfUpgrade { new_prior_order } => (
                    prev_snapshot.active_module_hash,
                    patch.candidate_module_hash,
                    new_prior_order.clone(),
                    new_prior_order.clone(),
                ),
            };

        let spent = outcome
            .check_overhead_charged
            .saturating_add(install_apply_cost);
        let next_horizon = prev_snapshot.remaining_horizon.saturating_sub(spent);
        let next_cursor = match (&patch.kind, &rollout.candidate_patch) {
            (PatchKind::PolicySelfUpgrade { .. }, _)
            | (_, RolloutPatchSpec::PolicySelfUpgrade { .. })
            | (_, RolloutPatchSpec::WorkerUpgrade { next_policy: Some(_), .. }) => 0,
            (PatchKind::WorkerUpgrade, RolloutPatchSpec::WorkerUpgrade { next_policy: None, .. }) => {
                prev_snapshot.search_cursor
            }
        };
        let new_snapshot = ActivationSnapshot::from_core(
            core,
            new_module_hash,
            new_policy_hash,
            next_cursor,
            next_horizon,
        );

        let migration_hash = match patch.migration_status {
            MigrationProofStatus::Verified { migration_hash, .. } => Some(migration_hash),
            MigrationProofStatus::NotRequired | MigrationProofStatus::Unverified => None,
        };
        let mut chain = ActivationChain {
            seq,
            prev_record_hash,
            record_hash: [0u8; 32],
            prev_archive_entries: prev_snapshot.archive_entries,
            prev_archive_root: prev_snapshot.archive_root,
            new_archive_entries: new_snapshot.archive_entries,
            new_archive_root: new_snapshot.archive_root,
            next_cursor,
            next_horizon,
            migration_hash,
            new_prior_order: patch_prior_order,
            wall_ns: 0,
        };
        let mut record = ActivationRecord {
            policy_ver,
            activation_mode: ActivationMode::ProvedUpgrade,
            kind_tag: patch.kind.tag().to_owned(),
            label: patch.label.clone(),
            prev_snapshot_id: prev_snapshot.snapshot_id,
            new_snapshot_id: new_snapshot.snapshot_id,
            prev_module_hash: prev_snapshot.active_module_hash,
            new_module_hash,
            prev_policy_hash: prev_snapshot.active_policy_hash,
            new_policy_hash,
            search_cursor: prev_snapshot.search_cursor,
            remaining_horizon: prev_snapshot.remaining_horizon,
            patch_hash: actual_patch_hash,
            cert_digest: cert.cert_digest,
            migration_tag: patch.migration_status.tag_byte(),
            proven_install_lower_bound: cert.proven_install_lower_bound,
            proven_continue_upper_bound: cert.proven_continue_upper_bound,
            install_now_value: outcome.install_now,
            continue_current_value: outcome.continue_current,
            search_fuel: deployment.search_step_fuel,
            cert_check_fuel: deployment.cert_check_fuel,
            check_overhead_fuel: outcome.check_overhead_charged,
            migration_fuel: deployment.migration_fuel,
            install_fuel: deployment.install_fuel,
            install_apply_cost,
            continue_search_cost,
            switch_thm_hash: Some(switch_thm_hash),
            migration_thm_hash,
            refines_thm_hash,
            obligation: persisted_obligation,
            chain: None,
            pinned_utility_anchor: self.pinned_utility_anchor.clone(),
            calibrated_band: self.calibrated_band.clone(),
            risk_audit: None,
        };
        let activated = record.activated_hash();
        chain.record_hash = record.compute_record_hash(&chain, &activated, chain.wall_ns);
        record.chain = Some(chain);

        core.record_score(record.to_score_record())
            .map_err(|e| ActivationError::CoreAdmitFailed(format!("record activation log: {e}")))?;

        self.snapshot = new_snapshot;
        self.active_prior_order = next_prior_order;
        if matches!(patch.kind, PatchKind::WorkerUpgrade) {
            if let Some(ref mut ledger) = self.risk_ledger {
                ledger.record_deductive_incumbent(new_module_hash);
            }
        }
        self.history.push(record.clone());
        Ok(record)
    }

    /// PR-36 Commit-Then-Challenge Probabilistic Promotion Gate.
    ///
    /// Enforces BEFORE any `Core` or state mutation:
    /// 1. Isolated `ProofScope::ProbabilisticBound { max_eps_neg_log2 }` (never deductive),
    /// 2. Pre-commitment recorded in this `Activator` + post-commit non-predictable host entropy,
    /// 3. PR-35 checker `WasmEval` proof evaluated on the EXACT `challenge_digest`-derived challenge vector,
    /// 4. Exact expected continuation utility `(1 - eps) * V_fast - eps * L_bug > V_continue`
    ///    (using PR-32 `V_D_lower(installNow)` / `V_D_upper(continue)` when calibrated band is enabled),
    /// 5. Exact cumulative union-bound budget `sum eps_i + eps <= eps_budget`,
    /// 6. Blast-radius cap `blast_radius <= max_blast_radius`, and
    /// 7. Immutable `risk_policy_hash` and verified `eps = 0` fallback incumbent presence.
    #[allow(clippy::too_many_arguments)]
    pub fn activate_probabilistic(
        &mut self,
        core: &mut Core,
        deployment: &RolloutDeployment,
        rollout: &ContinuationRollout,
        patch: &ActivationPatch,
        cert: &SwitchCertificate,
        contract_obligation: &Obligation,
        evidence: &ProbabilisticPromotionEvidence,
        policy_guard: Option<&DiscoveryPolicyGuard>,
        goodhart_check: Option<&GoodhartSanityCheck>,
    ) -> Result<ActivationRecord, ActivationError> {
        if !matches!(patch.kind, PatchKind::WorkerUpgrade) {
            return Err(ActivationError::RiskLedger(
                RiskLedgerError::ScopeViolation(
                    "probabilistic promotion is restricted to WorkerUpgrade patches".to_owned(),
                ),
            ));
        }
        if cert.expected_cursor != self.snapshot.search_cursor {
            return Err(ActivationError::StaleCursor);
        }
        if cert.expected_horizon != self.snapshot.remaining_horizon {
            return Err(ActivationError::StaleHorizon);
        }
        if cert.expected_snapshot_id != self.snapshot.snapshot_id {
            return Err(ActivationError::StaleSnapshot);
        }
        let expected_snap_id = ActivationSnapshot::compute_snapshot_id(
            &self.snapshot.active_module_hash,
            &self.snapshot.active_policy_hash,
            self.snapshot.search_cursor,
            self.snapshot.remaining_horizon,
            self.snapshot.archive_entries,
            &self.snapshot.archive_root,
        );
        if self.snapshot.snapshot_id != expected_snap_id
            || self.snapshot.archive_entries != core.entries().len()
            || self.snapshot.archive_root != compute_archive_root(core.entries())
        {
            return Err(ActivationError::StaleSnapshot);
        }
        validate_label(&patch.label).map_err(ActivationError::CoreAdmitFailed)?;

        let existing_scores = core
            .scores()
            .map_err(|e| ActivationError::CoreAdmitFailed(format!("read existing audit log: {e}")))?;
        let existing_act: Vec<&ScoreRecord> = existing_scores
            .iter()
            .filter(|s| s.split == ACTIVATION_AUDIT_SPLIT)
            .collect();
        let (seq, prev_record_hash, prior_anchor_digest, prior_risk_policy_hash) =
            if let Some(last_score) = existing_act.last() {
                let last_rec = ActivationRecord::from_score_record(last_score).map_err(|e| {
                    ActivationError::CoreAdmitFailed(format!("corrupt prior audit log: {e}"))
                })?;
                if last_rec.new_module_hash != self.snapshot.active_module_hash
                    || last_rec.new_policy_hash != self.snapshot.active_policy_hash
                {
                    return Err(ActivationError::StaleSnapshot);
                }
                let Some(last_chain) = last_rec.chain else {
                    return Err(ActivationError::CoreAdmitFailed(
                        "cannot append PR-36 activation after legacy unchained record".to_owned(),
                    ));
                };
                let prev_rp = existing_act.iter().rev().find_map(|s| {
                    ActivationRecord::from_score_record(s)
                        .ok()
                        .and_then(|r| r.risk_audit.map(|ra| ra.policy.risk_policy_hash))
                });
                (
                    last_chain.seq.checked_add(1).ok_or_else(|| {
                        ActivationError::CoreAdmitFailed("activation sequence overflow".to_owned())
                    })?,
                    last_chain.record_hash,
                    last_rec
                        .pinned_utility_anchor
                        .as_ref()
                        .map(|a| a.anchor_digest),
                    prev_rp,
                )
            } else {
                (0u64, [0u8; 32], None, None)
            };

        if let Some(prev_anchor) = prior_anchor_digest {
            let cur_anchor = self
                .pinned_utility_anchor
                .as_ref()
                .map(|a| a.anchor_digest);
            if cur_anchor != Some(prev_anchor) {
                return Err(ActivationError::CoreAdmitFailed(format!(
                    "utility_anchor_violation: {}",
                    UtilityAnchorError::AnchorDigestMismatch {
                        expected: prev_anchor,
                        got: cur_anchor.unwrap_or([0u8; 32]),
                    }
                )));
            }
        }
        if let Some(ref anchor) = self.pinned_utility_anchor {
            anchor.verify_invariants().map_err(|e| {
                ActivationError::CoreAdmitFailed(format!("utility_anchor_violation: {e}"))
            })?;
            let guard = policy_guard.ok_or_else(|| {
                ActivationError::CoreAdmitFailed(format!(
                    "utility_anchor_violation: {}",
                    UtilityAnchorError::MissingPolicyGuard
                ))
            })?;
            anchor.check_guard(guard).map_err(|e| {
                ActivationError::CoreAdmitFailed(format!("utility_anchor_violation: {e}"))
            })?;
        }

        let ledger = self.risk_ledger.as_ref().ok_or_else(|| {
            ActivationError::RiskLedger(RiskLedgerError::InvalidRiskParameter(
                "Activator has no pinned RiskPolicySpec configured".to_owned(),
            ))
        })?;
        ledger.policy.verify_invariants()?;
        if let Some(prev_rp) = prior_risk_policy_hash {
            if ledger.policy.risk_policy_hash != prev_rp {
                return Err(ActivationError::RiskLedger(
                    RiskLedgerError::RiskPolicyTampered {
                        expected: prev_rp,
                        got: ledger.policy.risk_policy_hash,
                    },
                ));
            }
        }
        let last_deductive_incumbent = ledger
            .last_deductive_incumbent
            .ok_or(ActivationError::RiskLedger(
                RiskLedgerError::MissingDeductiveIncumbent,
            ))?;

        let expected_scope = ProofScope::ProbabilisticBound {
            max_eps_neg_log2: evidence.max_eps_neg_log2,
        };
        if contract_obligation.scope != expected_scope {
            return Err(ActivationError::RiskLedger(
                RiskLedgerError::ScopeViolation(format!(
                    "obligation scope {} != evidence scope {expected_scope}",
                    contract_obligation.scope
                )),
            ));
        }
        if contract_obligation.candidate_module_hash != patch.candidate_module_hash {
            return Err(ActivationError::CoreAdmitFailed(format!(
                "obligation candidate {} != patch module {}",
                to_hex(&contract_obligation.candidate_module_hash),
                to_hex(&patch.candidate_module_hash)
            )));
        }

        // Strict commit-then-challenge, blast-radius, and union-bound budget validation!
        let cum_before = ledger.cumulative_risk.clone();
        let cum_after = ledger.check_probabilistic_promotion(
            evidence,
            patch.candidate_module_hash,
            prev_record_hash,
            true,
        )?;
        let eps = DyadicRisk::from_neg_log2(evidence.max_eps_neg_log2);
        let l_bug = ledger.policy.l_bug;
        let policy_snapshot = ledger.policy.clone();

        // Verify PR-35 checker theorems, exact post-commit challenge_digest vector binding,
        // and explicit HOL-W binding of `patch.candidate_module_hash`.
        verify_probabilistic_checker_binding(
            core,
            evidence.checker_kind,
            evidence.checker_wasm_hash,
            evidence.soundness_thm_hash,
            evidence.target_bound_thm_hash,
            evidence.wasm_eval_thm_hash,
            &evidence.challenge_receipt.challenge_digest,
            evidence.max_eps_neg_log2,
        )?;
        verify_candidate_module_binding(
            core,
            patch.candidate_module_hash,
            evidence.target_bound_thm_hash,
            evidence.wasm_eval_thm_hash,
            &evidence.challenge_receipt.challenge_digest,
        )?;
        verify_probabilistic_incumbent_probe_equivalence(
            core,
            &self.snapshot.active_module_hash,
            &patch.candidate_module_hash,
            &evidence.challenge_receipt.challenge_digest,
            contract_obligation.fuel_policy.fuel_cap.max(100_000),
        )?;

        let actual_patch_hash = patch.patch_hash();
        if cert.patch_hash != actual_patch_hash {
            return Err(ActivationError::PatchHashMismatch);
        }
        let ob_digest = contract_obligation.digest().map_err(map_obligation_err)?;
        let expected_digest = match &self.pinned_utility_anchor {
            Some(anchor) => SwitchCertificate::compute_digest_with_anchor(
                &self.snapshot.snapshot_id,
                self.snapshot.search_cursor,
                self.snapshot.remaining_horizon,
                &actual_patch_hash,
                patch.migration_status.tag_byte(),
                cert.proven_install_lower_bound,
                cert.proven_continue_upper_bound,
                &anchor.anchor_digest,
                Some(&ob_digest),
            ),
            None => SwitchCertificate::compute_digest_v2(
                &self.snapshot.snapshot_id,
                self.snapshot.search_cursor,
                self.snapshot.remaining_horizon,
                &actual_patch_hash,
                patch.migration_status.tag_byte(),
                cert.proven_install_lower_bound,
                cert.proven_continue_upper_bound,
                &ob_digest,
            ),
        };
        if cert.cert_digest != expected_digest {
            return Err(ActivationError::ForgedCertificate);
        }
        match patch.migration_status {
            MigrationProofStatus::Unverified => return Err(ActivationError::UnverifiedMigration),
            MigrationProofStatus::Verified { thm_hash, .. } => {
                let entries = core.entries_by_thm(&thm_hash);
                if entries.is_empty()
                    || !entries
                        .iter()
                        .any(|e| e.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS == 0)
                {
                    return Err(ActivationError::UnverifiedMigration);
                }
            }
            MigrationProofStatus::NotRequired => {}
        }
        if !rollout.candidate_patch.is_safe(&rollout.current_worker) {
            return Err(ActivationError::UnverifiedMigration);
        }
        if let Some(check) = goodhart_check {
            check.verify().map_err(|violation| {
                ActivationError::CoreAdmitFailed(format!(
                    "goodhart_sanity_check_failed: {violation}"
                ))
            })?;
        }

        // Exact expected continuation utility check: (1 - eps) * V_fast - eps * L_bug > V_continue!
        let outcome = if let Some(ref band) = self.calibrated_band {
            validate_label(&band.cost_model_name).map_err(ActivationError::CoreAdmitFailed)?;
            let interval = rollout.evaluate_with_band(deployment, &self.snapshot, band);
            if !interval.expected_utility_strictly_dominates(l_bug, &eps)? {
                return Err(ActivationError::RiskLedger(
                    RiskLedgerError::ExpectedUtilityNotBetter {
                        v_fast: interval.install_now_lower_bound,
                        v_continue: interval.continue_current_upper_bound,
                        l_bug,
                        eps,
                    },
                ));
            }
            if cert.proven_install_lower_bound > interval.install_now_lower_bound
                || interval.continue_current_upper_bound > cert.proven_continue_upper_bound
            {
                return Err(ActivationError::ForgedCertificate);
            }
            if !expected_continuation_utility_dominates_u64(
                cert.proven_install_lower_bound,
                cert.proven_continue_upper_bound,
                l_bug,
                &eps,
            )? {
                return Err(ActivationError::RiskLedger(
                    RiskLedgerError::ExpectedUtilityNotBetter {
                        v_fast: cert.proven_install_lower_bound,
                        v_continue: cert.proven_continue_upper_bound,
                        l_bug,
                        eps,
                    },
                ));
            }
            interval.point
        } else {
            let outcome = rollout.evaluate(deployment, &self.snapshot);
            if cert.proven_install_lower_bound > outcome.install_now
                || outcome.continue_current > cert.proven_continue_upper_bound
            {
                return Err(ActivationError::ForgedCertificate);
            }
            if !expected_continuation_utility_dominates_u64(
                outcome.install_now,
                outcome.continue_current,
                l_bug,
                &eps,
            )? || !expected_continuation_utility_dominates_u64(
                cert.proven_install_lower_bound,
                cert.proven_continue_upper_bound,
                l_bug,
                &eps,
            )? {
                return Err(ActivationError::RiskLedger(
                    RiskLedgerError::ExpectedUtilityNotBetter {
                        v_fast: cert.proven_install_lower_bound,
                        v_continue: cert.proven_continue_upper_bound,
                        l_bug,
                        eps,
                    },
                ));
            }
            outcome
        };

        if core.get_wasm(&patch.candidate_module_hash).is_err() {
            return Err(ActivationError::CoreAdmitFailed(format!(
                "candidate wasm module {} is not registered in CAS",
                to_hex(&patch.candidate_module_hash)
            )));
        }

        if matches!(patch.kind, PatchKind::WorkerUpgrade) {
            verify_grounded_worker_rollout(
                core,
                &self.snapshot.active_module_hash,
                &patch.candidate_module_hash,
                rollout,
                Some(contract_obligation),
            )?;
        }
        let verified = contract_obligation
            .verify(core)
            .map_err(map_obligation_err)?;
        let persisted = contract_obligation
            .to_persisted()
            .map_err(map_obligation_err)?;

        let install_apply_cost = rollout.candidate_patch.apply_cost();
        let continue_search_cost = rollout.current_policy.step_cost;
        let switch_params = SwitchGateInstanceParams {
            prev_snapshot_id: self.snapshot.snapshot_id,
            prev_module_hash: self.snapshot.active_module_hash,
            prev_policy_hash: self.snapshot.active_policy_hash,
            candidate_module_hash: patch.candidate_module_hash,
            patch_hash: actual_patch_hash,
            cert_digest: cert.cert_digest,
            search_cursor: self.snapshot.search_cursor,
            remaining_horizon: self.snapshot.remaining_horizon,
            check_overhead_fuel: outcome.check_overhead_charged,
            install_apply_cost,
            continue_search_cost,
            proven_install_lower_bound: cert.proven_install_lower_bound,
            proven_continue_upper_bound: cert.proven_continue_upper_bound,
            install_now_value: outcome.install_now,
            continue_current_value: outcome.continue_current,
            migration_verified: true,
            is_policy_self_upgrade: false,
        };
        let switch_thm_hash = admit_live_eval_rollout_switch_thm(
            core,
            deployment,
            rollout,
            &self.snapshot,
            &switch_params,
        )?;

        let prev_snapshot = self.snapshot.clone();
        let spent = outcome
            .check_overhead_charged
            .saturating_add(install_apply_cost);
        let next_horizon = prev_snapshot.remaining_horizon.saturating_sub(spent);
        let next_cursor = match &rollout.candidate_patch {
            RolloutPatchSpec::WorkerUpgrade {
                next_policy: Some(_),
                ..
            } => 0,
            _ => prev_snapshot.search_cursor,
        };
        let new_snapshot = ActivationSnapshot::from_core(
            core,
            patch.candidate_module_hash,
            prev_snapshot.active_policy_hash,
            next_cursor,
            next_horizon,
        );
        let migration_hash = match patch.migration_status {
            MigrationProofStatus::Verified { migration_hash, .. } => Some(migration_hash),
            MigrationProofStatus::NotRequired | MigrationProofStatus::Unverified => None,
        };
        let migration_thm_hash = verified
            .migration_thm_hash
            .or_else(|| patch.migration_status.thm_hash());

        let risk_audit = RiskAuditRecord {
            policy: policy_snapshot,
            cumulative_risk_before: cum_before,
            cumulative_risk_after: cum_after.clone(),
            entry_eps: eps,
            blast_radius: evidence.blast_radius,
            last_deductive_incumbent,
            challenge_receipt: Some(evidence.challenge_receipt.clone()),
            checker_kind: Some(evidence.checker_kind),
            soundness_thm_hash: Some(evidence.soundness_thm_hash),
            target_bound_thm_hash: Some(evidence.target_bound_thm_hash),
            wasm_eval_thm_hash: Some(evidence.wasm_eval_thm_hash),
            checker_wasm_hash: Some(evidence.checker_wasm_hash),
            escalation_job: None,
        };

        let mut chain = ActivationChain {
            seq,
            prev_record_hash,
            record_hash: [0u8; 32],
            prev_archive_entries: prev_snapshot.archive_entries,
            prev_archive_root: prev_snapshot.archive_root,
            new_archive_entries: new_snapshot.archive_entries,
            new_archive_root: new_snapshot.archive_root,
            next_cursor,
            next_horizon,
            migration_hash,
            new_prior_order: Vec::new(),
            wall_ns: 0,
        };
        let mut record = ActivationRecord {
            policy_ver: POLICY_VER_V2,
            activation_mode: ActivationMode::ProbabilisticPromotion,
            kind_tag: patch.kind.tag().to_owned(),
            label: patch.label.clone(),
            prev_snapshot_id: prev_snapshot.snapshot_id,
            new_snapshot_id: new_snapshot.snapshot_id,
            prev_module_hash: prev_snapshot.active_module_hash,
            new_module_hash: patch.candidate_module_hash,
            prev_policy_hash: prev_snapshot.active_policy_hash,
            new_policy_hash: prev_snapshot.active_policy_hash,
            search_cursor: prev_snapshot.search_cursor,
            remaining_horizon: prev_snapshot.remaining_horizon,
            patch_hash: actual_patch_hash,
            cert_digest: cert.cert_digest,
            migration_tag: patch.migration_status.tag_byte(),
            proven_install_lower_bound: cert.proven_install_lower_bound,
            proven_continue_upper_bound: cert.proven_continue_upper_bound,
            install_now_value: outcome.install_now,
            continue_current_value: outcome.continue_current,
            search_fuel: deployment.search_step_fuel,
            cert_check_fuel: deployment.cert_check_fuel,
            check_overhead_fuel: outcome.check_overhead_charged,
            migration_fuel: deployment.migration_fuel,
            install_fuel: deployment.install_fuel,
            install_apply_cost,
            continue_search_cost,
            switch_thm_hash: Some(switch_thm_hash),
            migration_thm_hash,
            refines_thm_hash: None,
            obligation: Some(persisted),
            chain: None,
            pinned_utility_anchor: self.pinned_utility_anchor.clone(),
            calibrated_band: self.calibrated_band.clone(),
            risk_audit: Some(risk_audit),
        };
        let activated = record.activated_hash();
        chain.record_hash = record.compute_record_hash(&chain, &activated, chain.wall_ns);
        record.chain = Some(chain);

        core.record_score(record.to_score_record()).map_err(|e| {
            ActivationError::CoreAdmitFailed(format!("record probabilistic activation log: {e}"))
        })?;

        if let Some(ref mut ledger) = self.risk_ledger {
            ledger.apply_probabilistic_promotion(evidence, seq, cum_after);
        }
        self.snapshot = new_snapshot;
        self.history.push(record.clone());
        Ok(record)
    }

    /// Automatic risk-ceiling & blast-radius guard: if the active probabilistic deployment
    /// reaches/exceeds the cumulative risk cap or blast-radius ceiling, executes an audited
    /// `ActivationMode::RiskFallbackToDeductive` restoring the verified `eps = 0` incumbent
    /// and enqueues a typed `ProofEscalationJob`.
    pub fn enforce_risk_ceiling_or_fallback(
        &mut self,
        core: &mut Core,
        label: String,
        proposed_extra_eps: Option<DyadicRisk>,
        observed_blast_radius: Option<u64>,
        target_scope: ProofScope,
    ) -> Result<Option<(ActivationRecord, ProofEscalationJob)>, ActivationError> {
        let Some(ref ledger) = self.risk_ledger else {
            return Ok(None);
        };
        let active_mod = self.snapshot.active_module_hash;
        let Some(alloc) = ledger.active_allocations.get(&active_mod) else {
            return Ok(None);
        };
        let blast = observed_blast_radius.unwrap_or(alloc.blast_radius);
        let blast_tripped = blast > ledger.policy.max_blast_radius;
        let risk_tripped = if let Some(extra) = proposed_extra_eps {
            match ledger.cumulative_risk.checked_add(&extra) {
                Some(sum) => sum > ledger.policy.eps_budget,
                None => true,
            }
        } else {
            ledger.cumulative_risk >= ledger.policy.eps_budget
        };
        let trigger = if blast_tripped {
            EscalationTrigger::BlastRadiusCeiling
        } else if risk_tripped {
            EscalationTrigger::CumulativeRiskCeiling
        } else {
            return Ok(None);
        };
        let res = self.fallback_to_deductive_incumbent_and_escalate(
            core,
            label,
            blast,
            trigger,
            target_scope,
        )?;
        Ok(Some(res))
    }

    /// Executes an audited `ActivationMode::RiskFallbackToDeductive` restoring the last
    /// verified `eps = 0` deductive incumbent and enqueuing a `ProofEscalationJob`.
    pub fn fallback_to_deductive_incumbent_and_escalate(
        &mut self,
        core: &mut Core,
        label: String,
        observed_blast_radius: u64,
        trigger_reason: EscalationTrigger,
        target_scope: ProofScope,
    ) -> Result<(ActivationRecord, ProofEscalationJob), ActivationError> {
        validate_label(&label).map_err(ActivationError::CoreAdmitFailed)?;
        let expected_snap_id = ActivationSnapshot::compute_snapshot_id(
            &self.snapshot.active_module_hash,
            &self.snapshot.active_policy_hash,
            self.snapshot.search_cursor,
            self.snapshot.remaining_horizon,
            self.snapshot.archive_entries,
            &self.snapshot.archive_root,
        );
        if self.snapshot.snapshot_id != expected_snap_id
            || self.snapshot.archive_entries != core.entries().len()
            || self.snapshot.archive_root != compute_archive_root(core.entries())
        {
            return Err(ActivationError::StaleSnapshot);
        }

        let existing_scores = core
            .scores()
            .map_err(|e| ActivationError::CoreAdmitFailed(format!("read existing audit log: {e}")))?;
        let existing_act: Vec<&ScoreRecord> = existing_scores
            .iter()
            .filter(|s| s.split == ACTIVATION_AUDIT_SPLIT)
            .collect();
        let (seq, prev_record_hash) = if let Some(last_score) = existing_act.last() {
            let last_rec = ActivationRecord::from_score_record(last_score).map_err(|e| {
                ActivationError::CoreAdmitFailed(format!("corrupt prior audit log: {e}"))
            })?;
            let Some(last_chain) = last_rec.chain else {
                return Err(ActivationError::CoreAdmitFailed(
                    "cannot append risk fallback after legacy unchained record".to_owned(),
                ));
            };
            (
                last_chain.seq.checked_add(1).ok_or_else(|| {
                    ActivationError::CoreAdmitFailed("activation sequence overflow".to_owned())
                })?,
                last_chain.record_hash,
            )
        } else {
            return Err(ActivationError::RiskLedger(
                RiskLedgerError::MissingDeductiveIncumbent,
            ));
        };

        let ledger = self.risk_ledger.as_ref().ok_or_else(|| {
            ActivationError::RiskLedger(RiskLedgerError::InvalidRiskParameter(
                "Activator has no pinned RiskPolicySpec configured".to_owned(),
            ))
        })?;
        ledger.policy.verify_invariants()?;
        let fallback_mod = ledger
            .last_deductive_incumbent
            .ok_or(ActivationError::RiskLedger(
                RiskLedgerError::MissingDeductiveIncumbent,
            ))?;
        let active_prob_mod = self.snapshot.active_module_hash;
        let alloc = ledger.active_allocations.get(&active_prob_mod).ok_or_else(|| {
            ActivationError::RiskLedger(RiskLedgerError::EscalationJobError(
                "current active module is not an active probabilistic deployment".to_owned(),
            ))
        })?;
        if core.get_wasm(&fallback_mod).is_err() {
            return Err(ActivationError::CoreAdmitFailed(format!(
                "deductive fallback incumbent {} missing from CAS",
                to_hex(&fallback_mod)
            )));
        }

        let job = ProofEscalationJob::new_queued(
            active_prob_mod,
            alloc.max_eps_neg_log2,
            target_scope,
            trigger_reason,
            seq,
        )?;
        let policy_snapshot = ledger.policy.clone();
        let cum_risk = ledger.cumulative_risk.clone();

        let patch = ActivationPatch {
            candidate_module_hash: fallback_mod,
            label,
            kind: PatchKind::WorkerUpgrade,
            migration_status: MigrationProofStatus::NotRequired,
        };
        let actual_patch_hash = patch.patch_hash();
        let prev_snapshot = self.snapshot.clone();
        let cert_digest = SwitchCertificate::compute_risk_fallback_digest(
            &prev_snapshot.snapshot_id,
            prev_snapshot.search_cursor,
            prev_snapshot.remaining_horizon,
            &actual_patch_hash,
            patch.migration_status.tag_byte(),
            &policy_snapshot.risk_policy_hash,
            &job.job_id,
        );
        let new_snapshot = ActivationSnapshot::from_core(
            core,
            fallback_mod,
            prev_snapshot.active_policy_hash,
            prev_snapshot.search_cursor,
            prev_snapshot.remaining_horizon,
        );

        let risk_audit = RiskAuditRecord {
            policy: policy_snapshot,
            cumulative_risk_before: cum_risk.clone(),
            cumulative_risk_after: cum_risk,
            entry_eps: DyadicRisk::zero(),
            blast_radius: observed_blast_radius,
            last_deductive_incumbent: fallback_mod,
            challenge_receipt: None,
            checker_kind: None,
            soundness_thm_hash: None,
            target_bound_thm_hash: None,
            wasm_eval_thm_hash: None,
            checker_wasm_hash: None,
            escalation_job: Some(job.clone()),
        };

        let mut chain = ActivationChain {
            seq,
            prev_record_hash,
            record_hash: [0u8; 32],
            prev_archive_entries: prev_snapshot.archive_entries,
            prev_archive_root: prev_snapshot.archive_root,
            new_archive_entries: new_snapshot.archive_entries,
            new_archive_root: new_snapshot.archive_root,
            next_cursor: new_snapshot.search_cursor,
            next_horizon: new_snapshot.remaining_horizon,
            migration_hash: None,
            new_prior_order: Vec::new(),
            wall_ns: 0,
        };
        let mut record = ActivationRecord {
            policy_ver: POLICY_VER_V1,
            activation_mode: ActivationMode::RiskFallbackToDeductive,
            kind_tag: PatchKind::WorkerUpgrade.tag().to_owned(),
            label: patch.label,
            prev_snapshot_id: prev_snapshot.snapshot_id,
            new_snapshot_id: new_snapshot.snapshot_id,
            prev_module_hash: prev_snapshot.active_module_hash,
            new_module_hash: fallback_mod,
            prev_policy_hash: prev_snapshot.active_policy_hash,
            new_policy_hash: prev_snapshot.active_policy_hash,
            search_cursor: prev_snapshot.search_cursor,
            remaining_horizon: prev_snapshot.remaining_horizon,
            patch_hash: actual_patch_hash,
            cert_digest,
            migration_tag: patch.migration_status.tag_byte(),
            proven_install_lower_bound: 0,
            proven_continue_upper_bound: 0,
            install_now_value: 0,
            continue_current_value: 0,
            search_fuel: 0,
            cert_check_fuel: 0,
            check_overhead_fuel: 0,
            migration_fuel: 0,
            install_fuel: 0,
            install_apply_cost: 0,
            continue_search_cost: 0,
            switch_thm_hash: None,
            migration_thm_hash: None,
            refines_thm_hash: None,
            obligation: None,
            chain: None,
            pinned_utility_anchor: self.pinned_utility_anchor.clone(),
            calibrated_band: None,
            risk_audit: Some(risk_audit),
        };
        let activated = record.activated_hash();
        chain.record_hash = record.compute_record_hash(&chain, &activated, chain.wall_ns);
        record.chain = Some(chain);

        core.record_score(record.to_score_record()).map_err(|e| {
            ActivationError::CoreAdmitFailed(format!("record risk fallback log: {e}"))
        })?;

        if let Some(ref mut ledger) = self.risk_ledger {
            ledger.escalation_queue.push(job.clone());
        }
        self.snapshot = new_snapshot;
        self.history.push(record.clone());
        Ok((record, job))
    }

    /// Re-promotes a previously escalated candidate under a verified deductive (`eps = 0`)
    /// `Obligation`, enforcing strict deductive `RefThm` isolation against ALL historical
    /// `ProbabilisticBound` theorems, marking the escalation job `Discharged`, and freeing
    /// the candidate's probabilistic risk allocation.
    #[allow(clippy::too_many_arguments)]
    pub fn repromote_escalated_deductive(
        &mut self,
        core: &mut Core,
        deployment: &RolloutDeployment,
        rollout: &ContinuationRollout,
        patch: &ActivationPatch,
        cert: &SwitchCertificate,
        admit_obligation: Option<CoreAdmitObligation<'_>>,
        deductive_obligation: &Obligation,
        escalation_job_id: Hash,
        policy_guard: Option<&DiscoveryPolicyGuard>,
        goodhart_check: Option<&GoodhartSanityCheck>,
    ) -> Result<(ActivationRecord, ProofEscalationJob), ActivationError> {
        if !matches!(patch.kind, PatchKind::WorkerUpgrade) {
            return Err(ActivationError::RiskLedger(
                RiskLedgerError::ScopeViolation(
                    "deductive escalation repromote requires WorkerUpgrade patch".to_owned(),
                ),
            ));
        }
        if !deductive_obligation.scope.is_deductive() {
            return Err(ActivationError::RiskLedger(
                RiskLedgerError::ScopeViolation(format!(
                    "escalation discharge requires eps=0 deductive obligation, got {}",
                    deductive_obligation.scope
                )),
            ));
        }
        if cert.expected_cursor != self.snapshot.search_cursor {
            return Err(ActivationError::StaleCursor);
        }
        if cert.expected_horizon != self.snapshot.remaining_horizon {
            return Err(ActivationError::StaleHorizon);
        }
        if cert.expected_snapshot_id != self.snapshot.snapshot_id {
            return Err(ActivationError::StaleSnapshot);
        }
        let expected_snap_id = ActivationSnapshot::compute_snapshot_id(
            &self.snapshot.active_module_hash,
            &self.snapshot.active_policy_hash,
            self.snapshot.search_cursor,
            self.snapshot.remaining_horizon,
            self.snapshot.archive_entries,
            &self.snapshot.archive_root,
        );
        if self.snapshot.snapshot_id != expected_snap_id
            || self.snapshot.archive_entries != core.entries().len()
            || self.snapshot.archive_root != compute_archive_root(core.entries())
        {
            return Err(ActivationError::StaleSnapshot);
        }
        validate_label(&patch.label).map_err(ActivationError::CoreAdmitFailed)?;

        let existing_scores = core
            .scores()
            .map_err(|e| ActivationError::CoreAdmitFailed(format!("read existing audit log: {e}")))?;
        let existing_act: Vec<&ScoreRecord> = existing_scores
            .iter()
            .filter(|s| s.split == ACTIVATION_AUDIT_SPLIT)
            .collect();
        let (seq, prev_record_hash) = if let Some(last_score) = existing_act.last() {
            let last_rec = ActivationRecord::from_score_record(last_score).map_err(|e| {
                ActivationError::CoreAdmitFailed(format!("corrupt prior audit log: {e}"))
            })?;
            let Some(last_chain) = last_rec.chain else {
                return Err(ActivationError::CoreAdmitFailed(
                    "cannot append deductive escalation repromote after legacy unchained record"
                        .to_owned(),
                ));
            };
            (
                last_chain.seq.checked_add(1).ok_or_else(|| {
                    ActivationError::CoreAdmitFailed("activation sequence overflow".to_owned())
                })?,
                last_chain.record_hash,
            )
        } else {
            return Err(ActivationError::RiskLedger(
                RiskLedgerError::EscalationJobError("no prior activation log".to_owned()),
            ));
        };

        if let Some(ref anchor) = self.pinned_utility_anchor {
            anchor.verify_invariants().map_err(|e| {
                ActivationError::CoreAdmitFailed(format!("utility_anchor_violation: {e}"))
            })?;
            let guard = policy_guard.ok_or_else(|| {
                ActivationError::CoreAdmitFailed(format!(
                    "utility_anchor_violation: {}",
                    UtilityAnchorError::MissingPolicyGuard
                ))
            })?;
            anchor.check_guard(guard).map_err(|e| {
                ActivationError::CoreAdmitFailed(format!("utility_anchor_violation: {e}"))
            })?;
        }

        let ledger = self.risk_ledger.as_ref().ok_or_else(|| {
            ActivationError::RiskLedger(RiskLedgerError::InvalidRiskParameter(
                "Activator has no pinned RiskPolicySpec configured".to_owned(),
            ))
        })?;
        ledger.policy.verify_invariants()?;
        let queued_job = ledger
            .escalation_queue
            .iter()
            .find(|j| j.job_id == escalation_job_id)
            .ok_or_else(|| {
                ActivationError::RiskLedger(RiskLedgerError::EscalationJobError(format!(
                    "escalation job {} not found",
                    to_hex(&escalation_job_id)
                )))
            })?
            .clone();
        if queued_job.status != EscalationJobStatus::Queued {
            return Err(ActivationError::RiskLedger(
                RiskLedgerError::EscalationJobError(format!(
                    "escalation job {} is not queued",
                    to_hex(&escalation_job_id)
                )),
            ));
        }
        if queued_job.candidate_module_hash != patch.candidate_module_hash {
            return Err(ActivationError::RiskLedger(
                RiskLedgerError::EscalationJobError(
                    "escalation job candidate does not match patch candidate".to_owned(),
                ),
            ));
        }
        if !proof_scope_satisfies_minimum(deductive_obligation.scope, queued_job.target_scope) {
            return Err(ActivationError::RiskLedger(
                RiskLedgerError::ScopeViolation(format!(
                    "discharged scope {} does not satisfy escalation target_scope {}",
                    deductive_obligation.scope, queued_job.target_scope
                )),
            ));
        }
        let policy_snapshot = ledger.policy.clone();

        let actual_patch_hash = patch.patch_hash();
        if cert.patch_hash != actual_patch_hash {
            return Err(ActivationError::PatchHashMismatch);
        }
        let ob_digest = deductive_obligation.digest().map_err(map_obligation_err)?;
        let expected_digest = match &self.pinned_utility_anchor {
            Some(anchor) => SwitchCertificate::compute_digest_with_anchor(
                &self.snapshot.snapshot_id,
                self.snapshot.search_cursor,
                self.snapshot.remaining_horizon,
                &actual_patch_hash,
                patch.migration_status.tag_byte(),
                cert.proven_install_lower_bound,
                cert.proven_continue_upper_bound,
                &anchor.anchor_digest,
                Some(&ob_digest),
            ),
            None => SwitchCertificate::compute_digest_v2(
                &self.snapshot.snapshot_id,
                self.snapshot.search_cursor,
                self.snapshot.remaining_horizon,
                &actual_patch_hash,
                patch.migration_status.tag_byte(),
                cert.proven_install_lower_bound,
                cert.proven_continue_upper_bound,
                &ob_digest,
            ),
        };
        if cert.cert_digest != expected_digest {
            return Err(ActivationError::ForgedCertificate);
        }
        if !rollout.candidate_patch.is_safe(&rollout.current_worker) {
            return Err(ActivationError::UnverifiedMigration);
        }
        if let Some(check) = goodhart_check {
            check.verify().map_err(|violation| {
                ActivationError::CoreAdmitFailed(format!(
                    "goodhart_sanity_check_failed: {violation}"
                ))
            })?;
        }

        let outcome = if let Some(ref band) = self.calibrated_band {
            validate_label(&band.cost_model_name).map_err(ActivationError::CoreAdmitFailed)?;
            let interval = rollout.evaluate_with_band(deployment, &self.snapshot, band);
            if !interval.interval_strictly_dominates() {
                return Err(ActivationError::ContinuationNotBetter {
                    install_now: interval.install_now_lower_bound,
                    continue_current: interval.continue_current_upper_bound,
                });
            }
            if cert.proven_install_lower_bound > interval.install_now_lower_bound
                || interval.continue_current_upper_bound > cert.proven_continue_upper_bound
            {
                return Err(ActivationError::ForgedCertificate);
            }
            interval.point
        } else {
            let outcome = rollout.evaluate(deployment, &self.snapshot);
            if cert.proven_install_lower_bound > outcome.install_now
                || outcome.continue_current > cert.proven_continue_upper_bound
            {
                return Err(ActivationError::ForgedCertificate);
            }
            if !outcome.install_strictly_better()
                || cert.proven_install_lower_bound <= cert.proven_continue_upper_bound
            {
                return Err(ActivationError::ContinuationNotBetter {
                    install_now: outcome.install_now,
                    continue_current: outcome.continue_current,
                });
            }
            outcome
        };

        let prob_thms = self.collect_known_probabilistic_thms(core);
        deductive_obligation
            .verify_pre_admit(core)
            .map_err(map_obligation_err)?;
        if let Some(admit_ob) = admit_obligation {
            verify_holb_deductive_isolation(core, admit_ob.holb, &prob_thms)?;
            let expected_rel = deductive_obligation.expected_relationship();
            if admit_ob.relationship != expected_rel {
                return Err(ActivationError::CoreAdmitFailed(format!(
                    "admit relationship {} != obligation {}",
                    admit_ob.relationship.format_cli(),
                    expected_rel.format_cli()
                )));
            }
            let entry = core
                .admit(admit_ob.holb, admit_ob.relationship)
                .map_err(|e| ActivationError::CoreAdmitFailed(e.to_string()))?;
            let bad_axioms = entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS;
            if bad_axioms != 0 {
                return Err(ActivationError::CoreAdmitFailed(format!(
                    "forbidden axiom bits admitted: 0x{bad_axioms:x}"
                )));
            }
        }
        let verified = deductive_obligation
            .verify_with_probabilistic_theorems(core, &prob_thms)
            .map_err(map_obligation_err)?;
        let persisted = deductive_obligation
            .to_persisted()
            .map_err(map_obligation_err)?;
        let refines_thm_hash = if deductive_obligation.is_upgrade() {
            Some(verified.primary_thm_hash)
        } else {
            None
        };

        let install_apply_cost = rollout.candidate_patch.apply_cost();
        let continue_search_cost = rollout.current_policy.step_cost;
        let switch_params = SwitchGateInstanceParams {
            prev_snapshot_id: self.snapshot.snapshot_id,
            prev_module_hash: self.snapshot.active_module_hash,
            prev_policy_hash: self.snapshot.active_policy_hash,
            candidate_module_hash: patch.candidate_module_hash,
            patch_hash: actual_patch_hash,
            cert_digest: cert.cert_digest,
            search_cursor: self.snapshot.search_cursor,
            remaining_horizon: self.snapshot.remaining_horizon,
            check_overhead_fuel: outcome.check_overhead_charged,
            install_apply_cost,
            continue_search_cost,
            proven_install_lower_bound: cert.proven_install_lower_bound,
            proven_continue_upper_bound: cert.proven_continue_upper_bound,
            install_now_value: outcome.install_now,
            continue_current_value: outcome.continue_current,
            migration_verified: true,
            is_policy_self_upgrade: false,
        };
        let switch_thm_hash = admit_live_eval_rollout_switch_thm(
            core,
            deployment,
            rollout,
            &self.snapshot,
            &switch_params,
        )?;

        let (discharged_job, cum_before, cum_after) = self
            .risk_ledger
            .as_mut()
            .expect("risk_ledger checked above")
            .discharge_escalation_job(
                escalation_job_id,
                patch.candidate_module_hash,
                verified.primary_thm_hash,
            )?;

        let prev_snapshot = self.snapshot.clone();
        let spent = outcome
            .check_overhead_charged
            .saturating_add(install_apply_cost);
        let next_horizon = prev_snapshot.remaining_horizon.saturating_sub(spent);
        let next_cursor = match &rollout.candidate_patch {
            RolloutPatchSpec::WorkerUpgrade {
                next_policy: Some(_),
                ..
            } => 0,
            _ => prev_snapshot.search_cursor,
        };
        let new_snapshot = ActivationSnapshot::from_core(
            core,
            patch.candidate_module_hash,
            prev_snapshot.active_policy_hash,
            next_cursor,
            next_horizon,
        );
        let migration_hash = match patch.migration_status {
            MigrationProofStatus::Verified { migration_hash, .. } => Some(migration_hash),
            MigrationProofStatus::NotRequired | MigrationProofStatus::Unverified => None,
        };
        let migration_thm_hash = verified
            .migration_thm_hash
            .or_else(|| patch.migration_status.thm_hash());

        let risk_audit = RiskAuditRecord {
            policy: policy_snapshot,
            cumulative_risk_before: cum_before,
            cumulative_risk_after: cum_after,
            entry_eps: DyadicRisk::zero(),
            blast_radius: 0,
            last_deductive_incumbent: patch.candidate_module_hash,
            challenge_receipt: None,
            checker_kind: None,
            soundness_thm_hash: None,
            target_bound_thm_hash: None,
            wasm_eval_thm_hash: None,
            checker_wasm_hash: None,
            escalation_job: Some(discharged_job.clone()),
        };

        let mut chain = ActivationChain {
            seq,
            prev_record_hash,
            record_hash: [0u8; 32],
            prev_archive_entries: prev_snapshot.archive_entries,
            prev_archive_root: prev_snapshot.archive_root,
            new_archive_entries: new_snapshot.archive_entries,
            new_archive_root: new_snapshot.archive_root,
            next_cursor,
            next_horizon,
            migration_hash,
            new_prior_order: Vec::new(),
            wall_ns: 0,
        };
        let mut record = ActivationRecord {
            policy_ver: POLICY_VER_V2,
            activation_mode: ActivationMode::DeductiveEscalationRepromote,
            kind_tag: patch.kind.tag().to_owned(),
            label: patch.label.clone(),
            prev_snapshot_id: prev_snapshot.snapshot_id,
            new_snapshot_id: new_snapshot.snapshot_id,
            prev_module_hash: prev_snapshot.active_module_hash,
            new_module_hash: patch.candidate_module_hash,
            prev_policy_hash: prev_snapshot.active_policy_hash,
            new_policy_hash: prev_snapshot.active_policy_hash,
            search_cursor: prev_snapshot.search_cursor,
            remaining_horizon: prev_snapshot.remaining_horizon,
            patch_hash: actual_patch_hash,
            cert_digest: cert.cert_digest,
            migration_tag: patch.migration_status.tag_byte(),
            proven_install_lower_bound: cert.proven_install_lower_bound,
            proven_continue_upper_bound: cert.proven_continue_upper_bound,
            install_now_value: outcome.install_now,
            continue_current_value: outcome.continue_current,
            search_fuel: deployment.search_step_fuel,
            cert_check_fuel: deployment.cert_check_fuel,
            check_overhead_fuel: outcome.check_overhead_charged,
            migration_fuel: deployment.migration_fuel,
            install_fuel: deployment.install_fuel,
            install_apply_cost,
            continue_search_cost,
            switch_thm_hash: Some(switch_thm_hash),
            migration_thm_hash,
            refines_thm_hash,
            obligation: Some(persisted),
            chain: None,
            pinned_utility_anchor: self.pinned_utility_anchor.clone(),
            calibrated_band: self.calibrated_band.clone(),
            risk_audit: Some(risk_audit),
        };
        let activated = record.activated_hash();
        chain.record_hash = record.compute_record_hash(&chain, &activated, chain.wall_ns);
        record.chain = Some(chain);

        core.record_score(record.to_score_record()).map_err(|e| {
            ActivationError::CoreAdmitFailed(format!(
                "record deductive escalation repromote log: {e}"
            ))
        })?;

        self.snapshot = new_snapshot;
        self.history.push(record.clone());
        Ok((record, discharged_job))
    }
}

fn map_obligation_err(err: ObligationError) -> ActivationError {
    match err {
        ObligationError::MissingMigration(_) | ObligationError::MigrationMismatch(_) => {
            ActivationError::UnverifiedMigration
        }
        ObligationError::ProbabilisticContamination {
            deductive_thm,
            probabilistic_thm,
        } => ActivationError::RiskLedger(RiskLedgerError::DeductiveContamination {
            deductive_thm,
            probabilistic_thm,
        }),
        other => ActivationError::CoreAdmitFailed(format!("obligation failed: {other}")),
    }
}

pub fn verify_activation_audit_log(core: &Core) -> Result<Vec<ActivationRecord>, String> {
    verify_activation_audit_log_with_tip(core, None)
}

pub fn verify_activation_audit_log_with_tip(
    core: &Core,
    expected_tip: Option<Hash>,
) -> Result<Vec<ActivationRecord>, String> {
    let (records, _) = verify_activation_audit_log_full(core, expected_tip)?;
    Ok(records)
}

/// Replays and verifies the full activation audit log (v1..v6), returning the
/// reconstructed PR-36 risk-ledger summary (`wrela explain` & `wrela replay`).
pub fn reconstruct_risk_ledger_summary(core: &Core) -> Result<RiskLedgerReplaySummary, String> {
    let (_, summary) = verify_activation_audit_log_full(core, None)?;
    Ok(summary)
}

fn verify_activation_audit_log_full(
    core: &Core,
    expected_tip: Option<Hash>,
) -> Result<(Vec<ActivationRecord>, RiskLedgerReplaySummary), String> {
    let scores = core
        .scores()
        .map_err(|e| format!("read CAS score/audit log: {e}"))?;
    let mut verified: Vec<ActivationRecord> = Vec::new();
    let mut saw_chained = false;
    let mut saw_v2 = false;
    let mut saw_pr21 = false;
    let mut pinned_anchor_digest: Option<Hash> = None;

    // PR-36 replay state
    let mut replayed_risk_policy: Option<RiskPolicySpec> = None;
    let mut replayed_cum_risk = DyadicRisk::zero();
    let mut replayed_allocs: BTreeMap<Hash, RiskAllocation> = BTreeMap::new();
    let mut replayed_prob_thms: BTreeSet<Hash> = BTreeSet::new();
    let mut replayed_used_nonces: BTreeSet<[u8; 32]> = BTreeSet::new();
    let mut replayed_last_deductive: Option<Hash> = None;
    let mut replayed_last_deductive_scope: ProofScope = ProofScope::FiniteDomain;
    let mut replayed_escalations: Vec<ProofEscalationJob> = Vec::new();
    let mut deployed_artifacts: Vec<DeployedArtifactRiskView> = Vec::new();

    // Pre-collect any explicitly tagged ProbabilisticBound theorems from scores.
    for score in &scores {
        if score.split == crate::obligation::PROBABILISTIC_THM_TAG_SPLIT {
            replayed_prob_thms.insert(score.module_hash);
            for part in score.note.split(';') {
                if let Some(("thm", v)) = part.split_once('=') {
                    if let Some(h) = from_hex(v) {
                        replayed_prob_thms.insert(h);
                    }
                }
            }
        }
    }

    for score in &scores {
        if score.split != ACTIVATION_AUDIT_SPLIT {
            continue;
        }
        let rec = ActivationRecord::from_score_record(score)?;
        let seq_idx = verified.len() as u64;

        match rec.activation_mode {
            ActivationMode::ColdInstall => {
                if seq_idx != 0 {
                    return Err(format!(
                        "activation {} attempted cold_install at seq {} (must be 0)",
                        rec.label, seq_idx
                    ));
                }
                if rec.kind_tag != PatchKind::WorkerUpgrade.tag() {
                    return Err(format!(
                        "activation {} cold_install must be worker_upgrade, got {}",
                        rec.label, rec.kind_tag
                    ));
                }
                if rec.policy_ver != POLICY_VER_V2 || rec.obligation.is_none() {
                    return Err(format!(
                        "activation {} cold_install requires policy_ver=2 and persisted obligation",
                        rec.label
                    ));
                }
                if rec.obligation.as_ref().is_some_and(|o| o.scope.is_probabilistic()) {
                    return Err(format!(
                        "activation {} cold_install cannot use ProbabilisticBound scope",
                        rec.label
                    ));
                }
                if rec.switch_thm_hash.is_some()
                    || rec.refines_thm_hash.is_some()
                    || rec.calibrated_band.is_some()
                    || rec.risk_audit.is_some()
                {
                    return Err(format!(
                        "activation {} cold_install must not carry switch_thm, ref_thm, calibrated_band, or risk_audit",
                        rec.label
                    ));
                }
                if rec.install_now_value != 0
                    || rec.continue_current_value != 0
                    || rec.proven_install_lower_bound != 0
                    || rec.proven_continue_upper_bound != 0
                    || rec.check_overhead_fuel != 0
                    || rec.install_apply_cost != 0
                    || rec.continue_search_cost != 0
                {
                    return Err(format!(
                        "activation {} cold_install must carry zero rollout comparison values",
                        rec.label
                    ));
                }
            }
            ActivationMode::RiskFallbackToDeductive => {
                if rec.kind_tag != PatchKind::WorkerUpgrade.tag() {
                    return Err(format!(
                        "activation {} risk_fallback_to_deductive must be worker_upgrade",
                        rec.label
                    ));
                }
                if rec.risk_audit.is_none() {
                    return Err(format!(
                        "activation {} risk_fallback_to_deductive missing risk_audit",
                        rec.label
                    ));
                }
                if rec.switch_thm_hash.is_some()
                    || rec.refines_thm_hash.is_some()
                    || rec.calibrated_band.is_some()
                {
                    return Err(format!(
                        "activation {} risk_fallback_to_deductive must not carry switch_thm, ref_thm, or calibrated_band",
                        rec.label
                    ));
                }
                if rec.install_now_value != 0
                    || rec.continue_current_value != 0
                    || rec.proven_install_lower_bound != 0
                    || rec.proven_continue_upper_bound != 0
                    || rec.check_overhead_fuel != 0
                    || rec.install_apply_cost != 0
                    || rec.continue_search_cost != 0
                {
                    return Err(format!(
                        "activation {} risk_fallback_to_deductive must carry zero rollout comparison values",
                        rec.label
                    ));
                }
            }
            ActivationMode::ProvedUpgrade
            | ActivationMode::ProbabilisticPromotion
            | ActivationMode::DeductiveEscalationRepromote => {
                if rec.install_now_value <= rec.continue_current_value {
                    return Err(format!(
                        "activation {} failed strict continuation inequality ({} <= {})",
                        rec.label, rec.install_now_value, rec.continue_current_value
                    ));
                }
                if rec.proven_install_lower_bound <= rec.proven_continue_upper_bound
                    || rec.proven_install_lower_bound > rec.install_now_value
                    || rec.continue_current_value > rec.proven_continue_upper_bound
                {
                    return Err(format!(
                        "activation {} has inconsistent rollout bounds",
                        rec.label
                    ));
                }
                if rec.check_overhead_fuel == 0 || rec.check_overhead_fuel > rec.remaining_horizon {
                    return Err(format!(
                        "activation {} has invalid switch check overhead {} for horizon {}",
                        rec.label, rec.check_overhead_fuel, rec.remaining_horizon
                    ));
                }
            }
        }

        if rec.has_pr21_switch_binding() {
            saw_pr21 = true;
        } else if saw_pr21 {
            return Err(format!(
                "activation {} attempted pre-PR-21 record downgrade after PR-21 switch-bound record",
                rec.label
            ));
        }

        if let Some(ref anchor) = rec.pinned_utility_anchor {
            anchor.verify_invariants().map_err(|e| {
                format!(
                    "activation {} violated pinned utility anchor invariants: {e}",
                    rec.label
                )
            })?;
            if let Some(prev_anchor) = pinned_anchor_digest {
                if anchor.anchor_digest != prev_anchor {
                    return Err(format!(
                        "activation {} mutated pinned utility anchor ({} != {})",
                        rec.label,
                        to_hex(&anchor.anchor_digest),
                        to_hex(&prev_anchor)
                    ));
                }
            } else {
                pinned_anchor_digest = Some(anchor.anchor_digest);
            }
            if rec.kind_tag != PatchKind::WorkerUpgrade.tag() {
                anchor
                    .check_policy_wasm(core, &rec.new_policy_hash, DISCOVERY_POLICY_FUEL)
                    .map_err(|e| {
                        format!(
                            "activation {} policy wasm failed strict anchor verification on replay: {e}",
                            rec.label
                        )
                    })?;
            }
        } else if pinned_anchor_digest.is_some() {
            return Err(format!(
                "activation {} attempted to drop pinned utility anchor after prior anchored activation",
                rec.label
            ));
        }

        if rec.policy_ver >= POLICY_VER_V2 {
            saw_v2 = true;
        }
        if rec.chain.is_some() {
            saw_chained = true;
        } else if saw_chained || saw_v2 || saw_pr21 {
            return Err(format!(
                "activation {} attempted unchained legacy record after chained/v2 record",
                rec.label
            ));
        }

        if let Some(prev) = verified.last() {
            if rec.prev_module_hash != prev.new_module_hash
                || rec.prev_policy_hash != prev.new_policy_hash
            {
                return Err(format!(
                    "activation {} breaks active module/policy continuity from prior record {}",
                    rec.label, prev.label
                ));
            }
        }

        if let Some(ref ch) = rec.chain {
            if ch.seq != seq_idx {
                return Err(format!(
                    "activation {} has sequence {} (expected {})",
                    rec.label, ch.seq, seq_idx
                ));
            }
            let expected_prev_hash = verified
                .last()
                .and_then(|p| p.chain.as_ref())
                .map_or([0u8; 32], |pc| pc.record_hash);
            if ch.prev_record_hash != expected_prev_hash {
                return Err(format!(
                    "activation {} prev_record_hash mismatch (expected {})",
                    rec.label,
                    to_hex(&expected_prev_hash)
                ));
            }
            let total_entries = core.entries().len();
            if ch.prev_archive_entries > ch.new_archive_entries
                || ch.new_archive_entries > total_entries
            {
                return Err(format!(
                    "activation {} archive entry range {}..{} out of bounds (ledger has {})",
                    rec.label, ch.prev_archive_entries, ch.new_archive_entries, total_entries
                ));
            }
            if let Some(prev_ch) = verified.last().and_then(|p| p.chain.as_ref()) {
                if ch.prev_archive_entries < prev_ch.new_archive_entries {
                    return Err(format!(
                        "activation {} archive_entries regressed ({} < {})",
                        rec.label, ch.prev_archive_entries, prev_ch.new_archive_entries
                    ));
                }
            }
            let expected_prev_root = compute_archive_root(&core.entries()[..ch.prev_archive_entries]);
            if ch.prev_archive_root != expected_prev_root {
                return Err(format!(
                    "activation {} prev_archive_root mismatch",
                    rec.label
                ));
            }
            let expected_new_root = compute_archive_root(&core.entries()[..ch.new_archive_entries]);
            if ch.new_archive_root != expected_new_root {
                return Err(format!(
                    "activation {} new_archive_root mismatch",
                    rec.label
                ));
            }
            let expected_prev_snap = ActivationSnapshot::compute_snapshot_id(
                &rec.prev_module_hash,
                &rec.prev_policy_hash,
                rec.search_cursor,
                rec.remaining_horizon,
                ch.prev_archive_entries,
                &ch.prev_archive_root,
            );
            if rec.prev_snapshot_id != expected_prev_snap {
                return Err(format!(
                    "activation {} prev_snapshot_id mismatch",
                    rec.label
                ));
            }
            let expected_new_snap = ActivationSnapshot::compute_snapshot_id(
                &rec.new_module_hash,
                &rec.new_policy_hash,
                ch.next_cursor,
                ch.next_horizon,
                ch.new_archive_entries,
                &ch.new_archive_root,
            );
            if rec.new_snapshot_id != expected_new_snap {
                return Err(format!(
                    "activation {} new_snapshot_id mismatch",
                    rec.label
                ));
            }

            let reconstructed_patch = ActivationPatch {
                candidate_module_hash: rec.activated_hash(),
                label: rec.label.clone(),
                kind: if rec.kind_tag == PatchKind::WorkerUpgrade.tag() {
                    PatchKind::WorkerUpgrade
                } else {
                    PatchKind::PolicySelfUpgrade {
                        new_prior_order: ch.new_prior_order.clone(),
                    }
                },
                migration_status: match (rec.migration_tag, ch.migration_hash, rec.migration_thm_hash)
                {
                    (1, None, None) => MigrationProofStatus::NotRequired,
                    (2, Some(migration_hash), Some(thm_hash)) => MigrationProofStatus::Verified {
                        migration_hash,
                        thm_hash,
                    },
                    _ => {
                        return Err(format!(
                            "activation {} has inconsistent migration proof fields",
                            rec.label
                        ));
                    }
                },
            };
            if reconstructed_patch.patch_hash() != rec.patch_hash {
                return Err(format!(
                    "activation {} patch_hash does not match persisted patch fields",
                    rec.label
                ));
            }

            let expected_rec_hash =
                rec.compute_record_hash(ch, &score.module_hash, score.wall_ns);
            if ch.record_hash != expected_rec_hash {
                return Err(format!(
                    "activation {} full-field record_hash mismatch",
                    rec.label
                ));
            }

            // PR-21: verify checked HOL-W switch theorem for every proved/probabilistic/escalated upgrade!
            if rec.activation_mode.requires_switch_theorem() && rec.has_pr21_switch_binding() {
                let sw_thm = rec.switch_thm_hash.ok_or_else(|| {
                    format!(
                        "activation {} {} missing switch_thm_hash",
                        rec.label, rec.activation_mode
                    )
                })?;
                let sw_params = rec.switch_gate_params().ok_or_else(|| {
                    format!(
                        "activation {} failed to reconstruct switch_gate_params",
                        rec.label
                    )
                })?;
                verify_switch_gate_claim(core, &sw_params, sw_thm).map_err(|e| {
                    format!(
                        "activation {} switch_thm_hash {} failed Core verification: {e}",
                        rec.label,
                        to_hex(&sw_thm)
                    )
                })?;
                let admitted_before_tip = core.entries()[..ch.new_archive_entries]
                    .iter()
                    .any(|e| {
                        e.thm_hash == sw_thm
                            && e.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS == 0
                    });
                if !admitted_before_tip {
                    return Err(format!(
                        "activation {} switch_thm_hash {} not admitted within archive slice 0..{}",
                        rec.label,
                        to_hex(&sw_thm),
                        ch.new_archive_entries
                    ));
                }
                if rec.kind_tag != PatchKind::WorkerUpgrade.tag() && ch.next_cursor != 0 {
                    return Err(format!(
                        "activation {} policy_self_upgrade next_cursor={} (expected 0)",
                        rec.label, ch.next_cursor
                    ));
                }
            }
        }

        if rec.policy_ver == POLICY_VER_V2 {
            let persisted = rec.obligation.as_ref().ok_or_else(|| {
                format!(
                    "activation {} declares policy_ver=2 without persisted obligation",
                    rec.label
                )
            })?;
            if rec.activation_mode == ActivationMode::ProvedUpgrade
                && persisted.scope.is_probabilistic()
            {
                return Err(format!(
                    "activation {} proved_upgrade cannot carry ProbabilisticBound scope",
                    rec.label
                ));
            }
            if rec.activation_mode == ActivationMode::ProbabilisticPromotion
                && !persisted.scope.is_probabilistic()
            {
                return Err(format!(
                    "activation {} probabilistic_promotion requires ProbabilisticBound scope",
                    rec.label
                ));
            }
            if rec.activation_mode == ActivationMode::DeductiveEscalationRepromote
                && !persisted.scope.is_deductive()
            {
                return Err(format!(
                    "activation {} deductive_escalation_repromote requires eps=0 deductive scope",
                    rec.label
                ));
            }

            let (prev_hash, activated) = if rec.kind_tag == PatchKind::WorkerUpgrade.tag() {
                (rec.prev_module_hash, rec.new_module_hash)
            } else {
                (rec.prev_policy_hash, rec.new_policy_hash)
            };
            let old_opt = if rec.refines_thm_hash.is_some() {
                Some(prev_hash)
            } else {
                if persisted.old_fuel != 0 {
                    return Err(format!(
                        "activation {} has nonzero old_fuel without Refines theorem",
                        rec.label
                    ));
                }
                None
            };
            let ob_digest = persisted.digest(old_opt, activated);
            let expected_cert = match (&rec.pinned_utility_anchor, rec.activation_mode) {
                (_, ActivationMode::ColdInstall) => SwitchCertificate::compute_cold_install_digest(
                    &rec.prev_snapshot_id,
                    rec.search_cursor,
                    rec.remaining_horizon,
                    &rec.patch_hash,
                    rec.migration_tag,
                    &ob_digest,
                ),
                (
                    Some(anchor),
                    ActivationMode::ProvedUpgrade
                    | ActivationMode::ProbabilisticPromotion
                    | ActivationMode::DeductiveEscalationRepromote,
                ) => SwitchCertificate::compute_digest_with_anchor(
                    &rec.prev_snapshot_id,
                    rec.search_cursor,
                    rec.remaining_horizon,
                    &rec.patch_hash,
                    rec.migration_tag,
                    rec.proven_install_lower_bound,
                    rec.proven_continue_upper_bound,
                    &anchor.anchor_digest,
                    Some(&ob_digest),
                ),
                (
                    None,
                    ActivationMode::ProvedUpgrade
                    | ActivationMode::ProbabilisticPromotion
                    | ActivationMode::DeductiveEscalationRepromote,
                ) => SwitchCertificate::compute_digest_v2(
                    &rec.prev_snapshot_id,
                    rec.search_cursor,
                    rec.remaining_horizon,
                    &rec.patch_hash,
                    rec.migration_tag,
                    rec.proven_install_lower_bound,
                    rec.proven_continue_upper_bound,
                    &ob_digest,
                ),
                (_, ActivationMode::RiskFallbackToDeductive) => {
                    return Err(format!(
                        "activation {} risk_fallback_to_deductive must not carry v2 obligation",
                        rec.label
                    ));
                }
            };
            if expected_cert != rec.cert_digest {
                return Err(format!(
                    "activation {} failed {} certificate digest verification",
                    rec.label, rec.activation_mode
                ));
            }

            let obligation = persisted.to_obligation(old_opt, activated).map_err(|e| {
                format!(
                    "activation {} failed obligation reconstruction: {e}",
                    rec.label
                )
            })?;
            let checked = obligation
                .verify_with_probabilistic_theorems(core, &replayed_prob_thms)
                .map_err(|e| {
                    format!(
                        "activation {} failed exact obligation verification: {e}",
                        rec.label
                    )
                })?;

            if persisted.expected_thm_hash != checked.primary_thm_hash
                || persisted.expected_implements_thm_hash != checked.implements_thm_hash
            {
                return Err(format!(
                    "activation {} persisted theorem hash does not match verified obligation",
                    rec.label
                ));
            }
            if let Some(ref_thm) = rec.refines_thm_hash {
                if ref_thm != checked.primary_thm_hash {
                    return Err(format!(
                        "activation {} ref_thm {} != verified primary theorem {}",
                        rec.label,
                        to_hex(&ref_thm),
                        to_hex(&checked.primary_thm_hash)
                    ));
                }
            }
            if persisted.migration_required {
                if rec.migration_tag != 2 || rec.migration_thm_hash != checked.migration_thm_hash {
                    return Err(format!(
                        "activation {} missing or mismatched required migration proof",
                        rec.label
                    ));
                }
            } else if let Some(mig_thm) = rec.migration_thm_hash {
                if let Some(checked_mig) = checked.migration_thm_hash {
                    if mig_thm != checked_mig {
                        return Err(format!(
                            "activation {} migration theorem {} != expected {}",
                            rec.label,
                            to_hex(&mig_thm),
                            to_hex(&checked_mig)
                        ));
                    }
                } else {
                    let entries = core.entries_by_thm(&mig_thm);
                    if entries.is_empty() {
                        return Err(format!(
                            "activation {} missing migration theorem {}",
                            rec.label,
                            to_hex(&mig_thm)
                        ));
                    }
                    if !entries
                        .iter()
                        .any(|e| e.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS == 0)
                    {
                        return Err(format!(
                            "activation {} migration theorem uses forbidden axioms",
                            rec.label
                        ));
                    }
                }
            }
        } else {
            let expected_cert = if rec.activation_mode == ActivationMode::RiskFallbackToDeductive {
                let risk = rec.risk_audit.as_ref().ok_or_else(|| {
                    format!(
                        "activation {} risk_fallback_to_deductive missing risk_audit",
                        rec.label
                    )
                })?;
                let job = risk.escalation_job.as_ref().ok_or_else(|| {
                    format!(
                        "activation {} risk_fallback_to_deductive missing escalation_job",
                        rec.label
                    )
                })?;
                SwitchCertificate::compute_risk_fallback_digest(
                    &rec.prev_snapshot_id,
                    rec.search_cursor,
                    rec.remaining_horizon,
                    &rec.patch_hash,
                    rec.migration_tag,
                    &risk.policy.risk_policy_hash,
                    &job.job_id,
                )
            } else {
                match &rec.pinned_utility_anchor {
                    Some(anchor) => SwitchCertificate::compute_digest_with_anchor(
                        &rec.prev_snapshot_id,
                        rec.search_cursor,
                        rec.remaining_horizon,
                        &rec.patch_hash,
                        rec.migration_tag,
                        rec.proven_install_lower_bound,
                        rec.proven_continue_upper_bound,
                        &anchor.anchor_digest,
                        None,
                    ),
                    None => SwitchCertificate::compute_digest(
                        &rec.prev_snapshot_id,
                        rec.search_cursor,
                        rec.remaining_horizon,
                        &rec.patch_hash,
                        rec.migration_tag,
                        rec.proven_install_lower_bound,
                        rec.proven_continue_upper_bound,
                    ),
                }
            };
            if expected_cert != rec.cert_digest {
                return Err(format!(
                    "activation {} failed certificate digest verification",
                    rec.label
                ));
            }

            let activated = rec.activated_hash();
            core.get_wasm(&activated).map_err(|e| {
                format!(
                    "activation {} references unknown wasm module {}: {e}",
                    rec.label,
                    to_hex(&activated)
                )
            })?;

            if let Some(mig_thm) = rec.migration_thm_hash {
                let entries = core.entries_by_thm(&mig_thm);
                if entries.is_empty() {
                    return Err(format!(
                        "activation {} missing migration theorem {}",
                        rec.label,
                        to_hex(&mig_thm)
                    ));
                }
                if !entries
                    .iter()
                    .any(|e| e.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS == 0)
                {
                    return Err(format!(
                        "activation {} migration theorem uses forbidden axioms",
                        rec.label
                    ));
                }
            }

            if let Some(ref_thm) = rec.refines_thm_hash {
                let entries = core.entries_by_thm(&ref_thm);
                if entries.is_empty() {
                    return Err(format!(
                        "activation {} missing Refines theorem {}",
                        rec.label,
                        to_hex(&ref_thm)
                    ));
                }
                let (expected_old, expected_new) =
                    if rec.kind_tag == PatchKind::WorkerUpgrade.tag() {
                        (rec.prev_module_hash, rec.new_module_hash)
                    } else {
                        (rec.prev_policy_hash, rec.new_policy_hash)
                    };
                let matching = entries.iter().find(|e| {
                    e.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS == 0
                        && matches!(
                            e.relationship,
                            Relationship::Refines {
                                old_module_hash,
                                new_module_hash,
                                ..
                            } if old_module_hash == expected_old && new_module_hash == expected_new
                        )
                });
                if matching.is_none() {
                    return Err(format!(
                        "activation {} Refines theorem does not bind {} -> {} with allowed axioms",
                        rec.label,
                        to_hex(&expected_old),
                        to_hex(&expected_new)
                    ));
                }
            }
        }

        // PR-36 Deductive RefThm isolation on non-probabilistic theorem references!
        if rec.activation_mode != ActivationMode::ProbabilisticPromotion
            && !replayed_prob_thms.is_empty()
        {
            for h in [
                rec.refines_thm_hash,
                rec.migration_thm_hash,
                rec.switch_thm_hash,
            ]
            .into_iter()
            .flatten()
            {
                verify_deductive_thm_isolation(core, h, &replayed_prob_thms).map_err(|e| {
                    format!(
                        "activation {} failed deductive RefThm isolation on replay: {e}",
                        rec.label
                    )
                })?;
            }
        }

        // PR-36 Risk-Ledger State Machine Replay Verification!
        match rec.activation_mode {
            ActivationMode::ColdInstall => {
                replayed_last_deductive = Some(rec.new_module_hash);
                let scope = rec
                    .verified_scope()
                    .unwrap_or(ProofScope::FiniteDomain);
                replayed_last_deductive_scope = scope;
                deployed_artifacts.push(DeployedArtifactRiskView {
                    seq: seq_idx,
                    label: rec.label.clone(),
                    module_hash: rec.new_module_hash,
                    activation_mode: rec.activation_mode.tag().to_owned(),
                    proof_scope: scope,
                    proved_eps: DyadicRisk::zero(),
                    blast_radius: 0,
                    is_active: false,
                });
            }
            ActivationMode::ProvedUpgrade => {
                if rec.kind_tag == PatchKind::WorkerUpgrade.tag() {
                    replayed_last_deductive = Some(rec.new_module_hash);
                    let scope = rec
                        .verified_scope()
                        .unwrap_or(ProofScope::FiniteDomain);
                    replayed_last_deductive_scope = scope;
                    deployed_artifacts.push(DeployedArtifactRiskView {
                        seq: seq_idx,
                        label: rec.label.clone(),
                        module_hash: rec.new_module_hash,
                        activation_mode: rec.activation_mode.tag().to_owned(),
                        proof_scope: scope,
                        proved_eps: DyadicRisk::zero(),
                        blast_radius: 0,
                        is_active: false,
                    });
                }
            }
            ActivationMode::ProbabilisticPromotion => {
                let risk = rec.risk_audit.as_ref().ok_or_else(|| {
                    format!(
                        "activation {} probabilistic_promotion missing risk_audit",
                        rec.label
                    )
                })?;
                let ch = rec.chain.as_ref().ok_or_else(|| {
                    format!(
                        "activation {} probabilistic_promotion missing chain",
                        rec.label
                    )
                })?;
                risk.policy.verify_invariants().map_err(|e| {
                    format!("activation {} invalid risk policy: {e}", rec.label)
                })?;
                if let Some(ref prev_pol) = replayed_risk_policy {
                    if risk.policy.risk_policy_hash != prev_pol.risk_policy_hash {
                        return Err(format!(
                            "activation {} mutated pinned risk_policy_hash ({} != {})",
                            rec.label,
                            to_hex(&risk.policy.risk_policy_hash),
                            to_hex(&prev_pol.risk_policy_hash)
                        ));
                    }
                } else {
                    replayed_risk_policy = Some(risk.policy.clone());
                }

                if let Some(prev_ded) = replayed_last_deductive {
                    if risk.last_deductive_incumbent != prev_ded {
                        return Err(format!(
                            "activation {} last_deductive_incumbent mismatch",
                            rec.label
                        ));
                    }
                } else {
                    core.get_wasm(&risk.last_deductive_incumbent).map_err(|e| {
                        format!(
                            "activation {} last_deductive_incumbent missing from CAS: {e}",
                            rec.label
                        )
                    })?;
                    replayed_last_deductive = Some(risk.last_deductive_incumbent);
                }

                let persisted = rec.obligation.as_ref().ok_or_else(|| {
                    format!(
                        "activation {} probabilistic_promotion missing obligation",
                        rec.label
                    )
                })?;
                let ProofScope::ProbabilisticBound { max_eps_neg_log2 } = persisted.scope else {
                    return Err(format!(
                        "activation {} probabilistic_promotion scope must be ProbabilisticBound",
                        rec.label
                    ));
                };
                if max_eps_neg_log2 < risk.policy.min_eps_neg_log2 {
                    return Err(format!(
                        "activation {} eps=2^-{max_eps_neg_log2} weaker than pinned floor 2^-{}",
                        rec.label, risk.policy.min_eps_neg_log2
                    ));
                }
                let expected_eps = DyadicRisk::from_neg_log2(max_eps_neg_log2);
                if risk.entry_eps != expected_eps {
                    return Err(format!(
                        "activation {} entry_eps {} != 2^-{max_eps_neg_log2}",
                        rec.label, risk.entry_eps
                    ));
                }
                if risk.blast_radius > risk.policy.max_blast_radius {
                    return Err(format!(
                        "activation {} blast_radius {} > max_blast_radius {}",
                        rec.label, risk.blast_radius, risk.policy.max_blast_radius
                    ));
                }

                // Verify commit-then-challenge receipt & non-predictable entropy!
                let receipt = risk.challenge_receipt.as_ref().ok_or_else(|| {
                    format!(
                        "activation {} probabilistic_promotion missing challenge_receipt",
                        rec.label
                    )
                })?;
                if receipt.commitment.candidate_hash != rec.new_module_hash {
                    return Err(format!(
                        "activation {} commitment candidate mismatch",
                        rec.label
                    ));
                }
                if receipt.commitment.prev_audit_hash != ch.prev_record_hash {
                    return Err(format!(
                        "activation {} commitment prev_audit_hash != chain prev_record_hash",
                        rec.label
                    ));
                }
                receipt
                    .verify(&replayed_used_nonces)
                    .map_err(|e| format!("activation {} challenge receipt invalid: {e}", rec.label))?;

                let checker_kind = risk.checker_kind.ok_or_else(|| {
                    format!("activation {} missing checker_kind", rec.label)
                })?;
                let snd_thm = risk.soundness_thm_hash.ok_or_else(|| {
                    format!("activation {} missing soundness_thm_hash", rec.label)
                })?;
                let bnd_thm = risk.target_bound_thm_hash.ok_or_else(|| {
                    format!("activation {} missing target_bound_thm_hash", rec.label)
                })?;
                let eval_thm = risk.wasm_eval_thm_hash.ok_or_else(|| {
                    format!("activation {} missing wasm_eval_thm_hash", rec.label)
                })?;
                let chk_wasm = risk.checker_wasm_hash.ok_or_else(|| {
                    format!("activation {} missing checker_wasm_hash", rec.label)
                })?;
                verify_probabilistic_checker_binding(
                    core,
                    checker_kind,
                    chk_wasm,
                    snd_thm,
                    bnd_thm,
                    eval_thm,
                    &receipt.challenge_digest,
                    max_eps_neg_log2,
                )
                .map_err(|e| {
                    format!(
                        "activation {} PR-35 checker challenge binding failed on replay: {e}",
                        rec.label
                    )
                })?;
                verify_candidate_module_binding(
                    core,
                    rec.new_module_hash,
                    bnd_thm,
                    eval_thm,
                    &receipt.challenge_digest,
                )
                .map_err(|e| {
                    format!(
                        "activation {} candidate module binding failed on replay: {e}",
                        rec.label
                    )
                })?;
                let replay_probe_fuel = rec
                    .obligation
                    .as_ref()
                    .map_or(100_000, |ob| ob.fuel_cap.max(100_000));
                verify_probabilistic_incumbent_probe_equivalence(
                    core,
                    &rec.prev_module_hash,
                    &rec.new_module_hash,
                    &receipt.challenge_digest,
                    replay_probe_fuel,
                )
                .map_err(|e| {
                    format!(
                        "activation {} incumbent probe equivalence failed on replay: {e}",
                        rec.label
                    )
                })?;

                // Verify exact expected continuation utility inequality!
                let ok_point = expected_continuation_utility_dominates_u64(
                    rec.install_now_value,
                    rec.continue_current_value,
                    risk.policy.l_bug,
                    &risk.entry_eps,
                )
                .map_err(|e| format!("activation {} expected utility error: {e}", rec.label))?;
                let ok_bounds = expected_continuation_utility_dominates_u64(
                    rec.proven_install_lower_bound,
                    rec.proven_continue_upper_bound,
                    risk.policy.l_bug,
                    &risk.entry_eps,
                )
                .map_err(|e| format!("activation {} expected utility error: {e}", rec.label))?;
                if !ok_point || !ok_bounds {
                    return Err(format!(
                        "activation {} failed exact expected continuation utility inequality (1 - eps)*V_fast - eps*L_bug > V_continue",
                        rec.label
                    ));
                }

                // Verify exact cumulative union bound `sum eps_i <= eps_budget`!
                if risk.cumulative_risk_before != replayed_cum_risk {
                    return Err(format!(
                        "activation {} cumulative_risk_before {} != replayed {}",
                        rec.label, risk.cumulative_risk_before, replayed_cum_risk
                    ));
                }
                let expected_after = replayed_cum_risk
                    .checked_add(&risk.entry_eps)
                    .ok_or_else(|| format!("activation {} cumulative risk overflow", rec.label))?;
                if risk.cumulative_risk_after != expected_after {
                    return Err(format!(
                        "activation {} cumulative_risk_after {} != expected {}",
                        rec.label, risk.cumulative_risk_after, expected_after
                    ));
                }
                if expected_after > risk.policy.eps_budget {
                    return Err(format!(
                        "activation {} cumulative risk {} exceeds pinned eps_budget {}",
                        rec.label, expected_after, risk.policy.eps_budget
                    ));
                }

                replayed_used_nonces.insert(receipt.raw_host_entropy);
                replayed_cum_risk = expected_after;
                replayed_prob_thms.insert(snd_thm);
                replayed_prob_thms.insert(bnd_thm);
                replayed_prob_thms.insert(eval_thm);
                replayed_prob_thms.insert(persisted.expected_thm_hash);
                replayed_prob_thms.insert(persisted.expected_implements_thm_hash);
                replayed_allocs.insert(
                    rec.new_module_hash,
                    RiskAllocation {
                        candidate_module_hash: rec.new_module_hash,
                        eps: risk.entry_eps.clone(),
                        max_eps_neg_log2,
                        blast_radius: risk.blast_radius,
                        admitted_at_seq: seq_idx,
                        checker_kind,
                        soundness_thm_hash: snd_thm,
                        target_bound_thm_hash: bnd_thm,
                        wasm_eval_thm_hash: eval_thm,
                        checker_wasm_hash: chk_wasm,
                        challenge_digest: receipt.challenge_digest,
                    },
                );
                deployed_artifacts.push(DeployedArtifactRiskView {
                    seq: seq_idx,
                    label: rec.label.clone(),
                    module_hash: rec.new_module_hash,
                    activation_mode: rec.activation_mode.tag().to_owned(),
                    proof_scope: persisted.scope,
                    proved_eps: risk.entry_eps.clone(),
                    blast_radius: risk.blast_radius,
                    is_active: false,
                });
            }
            ActivationMode::RiskFallbackToDeductive => {
                let risk = rec.risk_audit.as_ref().ok_or_else(|| {
                    format!(
                        "activation {} risk_fallback_to_deductive missing risk_audit",
                        rec.label
                    )
                })?;
                risk.policy.verify_invariants().map_err(|e| {
                    format!("activation {} invalid risk policy: {e}", rec.label)
                })?;
                if let Some(ref prev_pol) = replayed_risk_policy {
                    if risk.policy.risk_policy_hash != prev_pol.risk_policy_hash {
                        return Err(format!(
                            "activation {} mutated pinned risk_policy_hash",
                            rec.label
                        ));
                    }
                } else {
                    replayed_risk_policy = Some(risk.policy.clone());
                }
                let expected_ded = replayed_last_deductive.ok_or_else(|| {
                    format!(
                        "activation {} fallback has no prior verified deductive incumbent",
                        rec.label
                    )
                })?;
                if rec.new_module_hash != expected_ded
                    || risk.last_deductive_incumbent != expected_ded
                {
                    return Err(format!(
                        "activation {} fallback did not restore verified eps=0 incumbent {}",
                        rec.label,
                        to_hex(&expected_ded)
                    ));
                }
                if !risk.entry_eps.is_zero()
                    || risk.cumulative_risk_before != replayed_cum_risk
                    || risk.cumulative_risk_after != replayed_cum_risk
                {
                    return Err(format!(
                        "activation {} fallback altered cumulative risk unexpectedly",
                        rec.label
                    ));
                }
                let job = risk.escalation_job.as_ref().ok_or_else(|| {
                    format!(
                        "activation {} risk_fallback_to_deductive missing escalation_job",
                        rec.label
                    )
                })?;
                job.verify_job_id()
                    .map_err(|e| format!("activation {} invalid escalation job: {e}", rec.label))?;
                if job.status != EscalationJobStatus::Queued {
                    return Err(format!(
                        "activation {} fallback escalation job must have Queued status",
                        rec.label
                    ));
                }
                if job.candidate_module_hash != rec.prev_module_hash || job.queued_at_seq != seq_idx
                {
                    return Err(format!(
                        "activation {} fallback escalation job candidate/seq mismatch",
                        rec.label
                    ));
                }
                replayed_escalations.push(job.clone());
                deployed_artifacts.push(DeployedArtifactRiskView {
                    seq: seq_idx,
                    label: rec.label.clone(),
                    module_hash: rec.new_module_hash,
                    activation_mode: rec.activation_mode.tag().to_owned(),
                    proof_scope: replayed_last_deductive_scope,
                    proved_eps: DyadicRisk::zero(),
                    blast_radius: risk.blast_radius,
                    is_active: false,
                });
            }
            ActivationMode::DeductiveEscalationRepromote => {
                let risk = rec.risk_audit.as_ref().ok_or_else(|| {
                    format!(
                        "activation {} deductive_escalation_repromote missing risk_audit",
                        rec.label
                    )
                })?;
                let persisted = rec.obligation.as_ref().ok_or_else(|| {
                    format!(
                        "activation {} deductive_escalation_repromote missing obligation",
                        rec.label
                    )
                })?;
                risk.policy.verify_invariants().map_err(|e| {
                    format!("activation {} invalid risk policy: {e}", rec.label)
                })?;
                if let Some(ref prev_pol) = replayed_risk_policy {
                    if risk.policy.risk_policy_hash != prev_pol.risk_policy_hash {
                        return Err(format!(
                            "activation {} mutated pinned risk_policy_hash",
                            rec.label
                        ));
                    }
                } else {
                    replayed_risk_policy = Some(risk.policy.clone());
                }
                let discharged = risk.escalation_job.as_ref().ok_or_else(|| {
                    format!(
                        "activation {} deductive_escalation_repromote missing escalation_job",
                        rec.label
                    )
                })?;
                discharged
                    .verify_job_id()
                    .map_err(|e| format!("activation {} invalid escalation job: {e}", rec.label))?;
                let EscalationJobStatus::Discharged { deductive_thm_hash } = discharged.status
                else {
                    return Err(format!(
                        "activation {} deductive_escalation_repromote job status must be Discharged",
                        rec.label
                    ));
                };
                if deductive_thm_hash != persisted.expected_thm_hash {
                    return Err(format!(
                        "activation {} discharged deductive_thm_hash != obligation theorem",
                        rec.label
                    ));
                }
                if !proof_scope_satisfies_minimum(persisted.scope, discharged.target_scope) {
                    return Err(format!(
                        "activation {} deductive scope {} does not satisfy escalation target {}",
                        rec.label, persisted.scope, discharged.target_scope
                    ));
                }
                let Some(queued_slot) = replayed_escalations
                    .iter_mut()
                    .find(|j| j.job_id == discharged.job_id)
                else {
                    return Err(format!(
                        "activation {} references unknown escalation job {}",
                        rec.label,
                        to_hex(&discharged.job_id)
                    ));
                };
                if queued_slot.status != EscalationJobStatus::Queued
                    || queued_slot.candidate_module_hash != rec.new_module_hash
                {
                    return Err(format!(
                        "activation {} escalation job state or candidate mismatch",
                        rec.label
                    ));
                }
                if risk.cumulative_risk_before != replayed_cum_risk {
                    return Err(format!(
                        "activation {} cumulative_risk_before {} != replayed {}",
                        rec.label, risk.cumulative_risk_before, replayed_cum_risk
                    ));
                }
                let freed = replayed_allocs
                    .remove(&rec.new_module_hash)
                    .map_or_else(DyadicRisk::zero, |a| a.eps);
                let expected_after = replayed_cum_risk
                    .checked_sub(&freed)
                    .ok_or_else(|| format!("activation {} cumulative risk underflow", rec.label))?;
                if risk.cumulative_risk_after != expected_after || !risk.entry_eps.is_zero() {
                    return Err(format!(
                        "activation {} cumulative_risk_after {} != expected {}",
                        rec.label, risk.cumulative_risk_after, expected_after
                    ));
                }
                replayed_cum_risk = expected_after;
                queued_slot.status = EscalationJobStatus::Discharged { deductive_thm_hash };
                replayed_last_deductive = Some(rec.new_module_hash);
                replayed_last_deductive_scope = persisted.scope;
                deployed_artifacts.push(DeployedArtifactRiskView {
                    seq: seq_idx,
                    label: rec.label.clone(),
                    module_hash: rec.new_module_hash,
                    activation_mode: rec.activation_mode.tag().to_owned(),
                    proof_scope: persisted.scope,
                    proved_eps: DyadicRisk::zero(),
                    blast_radius: 0,
                    is_active: false,
                });
            }
        }

        verified.push(rec);
    }

    if let Some(tip) = expected_tip {
        let actual_tip = verified
            .last()
            .and_then(|r| r.chain.as_ref())
            .map(|c| c.record_hash);
        if actual_tip != Some(tip) {
            return Err(format!(
                "activation audit log tip mismatch (expected {}, got {})",
                to_hex(&tip),
                actual_tip.map_or_else(|| "none".to_owned(), |h| to_hex(&h))
            ));
        }
    }

    if let Some(last_art) = deployed_artifacts.last_mut() {
        last_art.is_active = true;
    }
    let remaining_risk_budget = replayed_risk_policy.as_ref().map(|p| {
        p.eps_budget
            .checked_sub(&replayed_cum_risk)
            .unwrap_or_else(DyadicRisk::zero)
    });
    let risk_budget_ok = replayed_risk_policy
        .as_ref()
        .is_none_or(|p| replayed_cum_risk <= p.eps_budget);
    let active_art = deployed_artifacts.last();
    let queued_escalation_jobs = replayed_escalations
        .iter()
        .filter(|j| matches!(j.status, EscalationJobStatus::Queued))
        .cloned()
        .collect();
    let discharged_escalation_jobs = replayed_escalations
        .iter()
        .filter(|j| matches!(j.status, EscalationJobStatus::Discharged { .. }))
        .cloned()
        .collect();

    let summary = RiskLedgerReplaySummary {
        has_risk_ledger: replayed_risk_policy.is_some(),
        risk_policy: replayed_risk_policy,
        active_module_hash: active_art.map(|a| a.module_hash),
        active_proof_scope: active_art.map(|a| a.proof_scope),
        active_proved_eps: active_art.map_or_else(DyadicRisk::zero, |a| a.proved_eps.clone()),
        active_incumbent_mode: active_art
            .map_or_else(|| "none".to_owned(), |a| a.activation_mode.clone()),
        last_deductive_incumbent: replayed_last_deductive,
        cumulative_risk_used: replayed_cum_risk,
        remaining_risk_budget,
        risk_budget_ok,
        queued_escalation_jobs,
        discharged_escalation_jobs,
        deployed_artifacts,
    };

    Ok((verified, summary))
}

/// Dedicated score split for audited PR-39 composite checker registrations
/// (kept cleanly isolated from `ACTIVATION_AUDIT_SPLIT` v1-v5 records).
pub const CHECKER_REGISTRATION_AUDIT_SPLIT: &str = "composite_checker_registration";

/// Audited record linking a `Core`-registered composite checker (`checker_id >= 1`)
/// to its `checker_hash`, `soundness_thm_hash`, `switch_thm_hash`, and parent checker.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckerRegistrationAuditRecord {
    pub checker_id: u32,
    pub parent_checker_id: u32,
    pub registered_entry_id: u64,
    pub checker_hash: Hash,
    pub soundness_thm_hash: Hash,
    pub switch_thm_hash: Hash,
    pub note_label: String,
}

impl CheckerRegistrationAuditRecord {
    pub fn to_score_record(&self) -> ScoreRecord {
        ScoreRecord {
            module_hash: self.checker_hash,
            split: CHECKER_REGISTRATION_AUDIT_SPLIT.to_owned(),
            solved: u64::from(self.checker_id),
            total: u64::from(self.parent_checker_id),
            search_fuel: self.registered_entry_id,
            cert_prod_fuel: 0,
            check_fuel: 0,
            archive_fuel: 0,
            install_fuel: 0,
            wall_ns: 0,
            note: format!(
                "v=1;label={};checker_id={};parent_id={};soundness_thm={};switch_thm={}",
                self.note_label,
                self.checker_id,
                self.parent_checker_id,
                to_hex(&self.soundness_thm_hash),
                to_hex(&self.switch_thm_hash),
            ),
        }
    }

    pub fn from_score_record(score: &ScoreRecord) -> Result<Self, String> {
        if score.split != CHECKER_REGISTRATION_AUDIT_SPLIT {
            return Err(format!("unexpected split: {}", score.split));
        }
        let mut fields = BTreeMap::new();
        for part in score.note.split(';') {
            let Some((k, v)) = part.split_once('=') else {
                return Err(format!("malformed checker registration note segment: {part}"));
            };
            if fields.insert(k, v).is_some() {
                return Err(format!("duplicate checker registration note field: {k}"));
            }
        }
        if fields.get("v").copied() != Some("1") {
            return Err("unsupported checker registration audit version".to_owned());
        }
        let checker_id = fields
            .get("checker_id")
            .ok_or_else(|| "missing checker_id".to_owned())?
            .parse::<u32>()
            .map_err(|_| "invalid checker_id".to_owned())?;
        let parent_checker_id = fields
            .get("parent_id")
            .ok_or_else(|| "missing parent_id".to_owned())?
            .parse::<u32>()
            .map_err(|_| "invalid parent_id".to_owned())?;
        if u64::from(checker_id) != score.solved || u64::from(parent_checker_id) != score.total {
            return Err("checker registration score counter mismatch".to_owned());
        }
        let soundness_thm_hash = from_hex(
            fields
                .get("soundness_thm")
                .ok_or_else(|| "missing soundness_thm".to_owned())?,
        )
        .ok_or_else(|| "invalid soundness_thm hash".to_owned())?;
        let switch_thm_hash = from_hex(
            fields
                .get("switch_thm")
                .ok_or_else(|| "missing switch_thm".to_owned())?,
        )
        .ok_or_else(|| "invalid switch_thm hash".to_owned())?;
        let note_label = (*fields
            .get("label")
            .ok_or_else(|| "missing label".to_owned())?)
        .to_owned();
        Ok(Self {
            checker_id,
            parent_checker_id,
            registered_entry_id: score.search_fuel,
            checker_hash: score.module_hash,
            soundness_thm_hash,
            switch_thm_hash,
            note_label,
        })
    }
}

impl Activator {
    /// Authorizes, registers, and audit-logs a composite archive checker (`K_i.wasm`)
    /// into `core`'s O(1) checker registry without disturbing v1-v5 activation chains.
    pub fn authorize_and_register_checker(
        &mut self,
        core: &mut Core,
        label: &str,
        checker_hash: Hash,
        soundness_thm_hash: Hash,
        switch_thm_hash: Hash,
        parent_checker_id: u32,
    ) -> Result<CheckerRegistrationAuditRecord, ActivationError> {
        if label.is_empty() || label.contains([';', '=', '\n', '\r']) {
            return Err(ActivationError::CoreAdmitFailed(
                "invalid checker registration label".to_owned(),
            ));
        }
        let (checker_id, entry) = core
            .register_checker(
                checker_hash,
                soundness_thm_hash,
                switch_thm_hash,
                parent_checker_id,
            )
            .map_err(|e| ActivationError::CoreAdmitFailed(format!("register checker: {e}")))?;
        let rec = CheckerRegistrationAuditRecord {
            checker_id,
            parent_checker_id,
            registered_entry_id: entry.entry_id,
            checker_hash,
            soundness_thm_hash,
            switch_thm_hash,
            note_label: label.to_owned(),
        };
        core.record_score(rec.to_score_record()).map_err(|e| {
            ActivationError::CoreAdmitFailed(format!("record checker registration audit: {e}"))
        })?;
        Ok(rec)
    }
}

/// Independently verifies every `CHECKER_REGISTRATION_AUDIT_SPLIT` record in `core`
/// against `core.checker_registry()` and `core.entries()`.
pub fn verify_checker_registration_audit_log(
    core: &Core,
) -> Result<Vec<CheckerRegistrationAuditRecord>, String> {
    let scores = core
        .scores()
        .map_err(|e| format!("read scores for checker audit: {e}"))?;
    let mut verified = Vec::new();
    for score in scores
        .into_iter()
        .filter(|s| s.split == CHECKER_REGISTRATION_AUDIT_SPLIT)
    {
        let rec = CheckerRegistrationAuditRecord::from_score_record(&score)?;
        let Some(reg) = core.get_checker(rec.checker_id) else {
            return Err(format!(
                "audit record cites unregistered checker_id {}",
                rec.checker_id
            ));
        };
        if reg.checker_id == 0
            || reg.checker_hash != rec.checker_hash
            || reg.soundness_thm_hash != rec.soundness_thm_hash
            || reg.switch_thm_hash != rec.switch_thm_hash
            || reg.parent_checker_id != rec.parent_checker_id
            || reg.registered_entry_id != rec.registered_entry_id
        {
            return Err(format!(
                "checker {} audit record mismatches Core registry",
                rec.checker_id
            ));
        }
        if reg.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS != 0 {
            return Err(format!(
                "checker {} uses forbidden axioms 0x{:x}",
                rec.checker_id, reg.used_axioms
            ));
        }
        verified.push(rec);
    }
    Ok(verified)
}

fn sample_evenly<T: Copy>(items: &[T], max_samples: usize) -> Vec<T> {
    if items.len() <= max_samples || max_samples == 0 {
        return items.to_vec();
    }
    if max_samples == 1 {
        return vec![items[0]];
    }
    let last = items.len() - 1;
    let denom = (max_samples - 1) as u128;
    (0..max_samples)
        .map(|i| items[((i as u128) * (last as u128) / denom) as usize])
        .collect()
}

fn grounded_rollout_probes(
    core: &Core,
    contract_obligation: Option<&Obligation>,
) -> (Vec<Vec<u8>>, u64) {
    const DEFAULT_PROBE_FUEL: u64 = 1_000_000;
    const DEFAULT_PROBES: [[u8; 4]; 4] = [
        0u32.to_le_bytes(),
        1u32.to_le_bytes(),
        7u32.to_le_bytes(),
        15u32.to_le_bytes(),
    ];
    const MAX_DOMAIN_PROBES: usize = 256;

    let probe_fuel = contract_obligation.map_or(DEFAULT_PROBE_FUEL, |ob| {
        ob.fuel_policy.fuel_cap.max(DEFAULT_PROBE_FUEL)
    });

    if let Some(ob) = contract_obligation {
        match &ob.domain {
            ObligationDomain::EncodedTrace {
                trace_len,
                trace_digest,
                ..
            } => {
                if let Some(thm) = core.kernel().get_thm(&ob.spec_hash) {
                    if let Ok((cid, input_bytes, _digest)) =
                        inspect_encoded_trace_spec_thm(core.kernel().arena(), thm.concl)
                    {
                        if cid == ob.spec_const_id
                            && input_bytes.len() == *trace_len
                            && sha256(&input_bytes) == *trace_digest
                        {
                            return (vec![input_bytes], probe_fuel);
                        }
                    }
                }
            }
            ObligationDomain::IoTable {
                case_count,
                table_digest,
            } => {
                if let Some(thm) = core.kernel().get_thm(&ob.spec_hash) {
                    if let Ok((cid, cases)) =
                        inspect_io_table_spec_thm(core.kernel().arena(), thm.concl)
                    {
                        if cid == ob.spec_const_id
                            && cases.len() == *case_count as usize
                            && hash_io_table_cases(&cases) == *table_digest
                            && !cases.is_empty()
                        {
                            let sampled = sample_evenly(&cases, MAX_DOMAIN_PROBES);
                            let probes = sampled
                                .into_iter()
                                .map(|(inp, _)| inp.to_le_bytes().to_vec())
                                .collect();
                            return (probes, probe_fuel);
                        }
                    }
                }
            }
            ObligationDomain::Prog2FiniteDomain { domain, .. } => {
                let acc: Vec<[u8; 4]> = domain.accepted.iter().map(|e| e.input_bytes).collect();
                let rej: Vec<[u8; 4]> = domain.rejected.iter().map(|r| r.input_bytes).collect();
                let total = acc.len().saturating_add(rej.len());
                let probes: Vec<Vec<u8>> = if total <= MAX_DOMAIN_PROBES {
                    acc.into_iter()
                        .chain(rej)
                        .map(|b| b.to_vec())
                        .collect()
                } else {
                    let acc_cap = if rej.is_empty() {
                        MAX_DOMAIN_PROBES
                    } else if acc.is_empty() {
                        0
                    } else {
                        ((MAX_DOMAIN_PROBES as u128 * acc.len() as u128) / total as u128)
                            .clamp(1, (MAX_DOMAIN_PROBES - 1) as u128) as usize
                    };
                    let acc_samples = sample_evenly(&acc, acc_cap);
                    let rej_cap = MAX_DOMAIN_PROBES.saturating_sub(acc_samples.len());
                    let rej_samples = sample_evenly(&rej, rej_cap);
                    acc_samples
                        .into_iter()
                        .chain(rej_samples)
                        .map(|b| b.to_vec())
                        .collect()
                };
                if !probes.is_empty() {
                    return (probes, probe_fuel);
                }
            }
            ObligationDomain::ProbabilisticClaim {
                challenge_digest, ..
            } => {
                let probes: Vec<Vec<u8>> = derive_probabilistic_candidate_probes(challenge_digest)
                    .into_iter()
                    .map(|p| p.to_vec())
                    .collect();
                return (probes, probe_fuel);
            }
            ObligationDomain::SeatsFinite128 { .. }
            | ObligationDomain::Prog2DigestSummary { .. }
            | ObligationDomain::UniversalClaim { .. } => {}
        }
    }

    let fallback = DEFAULT_PROBES.into_iter().map(|p| p.to_vec()).collect();
    (fallback, probe_fuel)
}

fn verify_probabilistic_incumbent_probe_equivalence(
    core: &Core,
    prev_module_hash: &Hash,
    cand_module_hash: &Hash,
    challenge_digest: &Hash,
    probe_fuel: u64,
) -> Result<(), ActivationError> {
    if *prev_module_hash == [0u8; 32] || prev_module_hash == cand_module_hash {
        return Ok(());
    }
    let Ok(prev_wasm) = core.get_wasm(prev_module_hash) else {
        return Ok(());
    };
    let cand_wasm = core.get_wasm(cand_module_hash).map_err(|_| {
        ActivationError::RiskLedger(RiskLedgerError::ChallengeBindingMismatch(format!(
            "candidate module {} is not registered in CAS",
            to_hex(cand_module_hash)
        )))
    })?;
    let prev_mod = parse_det_wasm(&prev_wasm).map_err(|e| {
        ActivationError::RiskLedger(RiskLedgerError::ChallengeBindingMismatch(format!(
            "invalid incumbent wasm {}: {e:?}",
            to_hex(prev_module_hash)
        )))
    })?;
    let cand_mod = parse_det_wasm(&cand_wasm).map_err(|e| {
        ActivationError::RiskLedger(RiskLedgerError::ChallengeBindingMismatch(format!(
            "invalid candidate wasm {}: {e:?}",
            to_hex(cand_module_hash)
        )))
    })?;
    for probe in derive_probabilistic_candidate_probes(challenge_digest) {
        let p_run = eval_module_bytes(&prev_mod, &probe, probe_fuel);
        let c_run = eval_module_bytes(&cand_mod, &probe, probe_fuel);
        if !matches!(c_run.outcome, VmOutcome::Ok(_)) {
            return Err(ActivationError::RiskLedger(
                RiskLedgerError::ChallengeBindingMismatch(format!(
                    "probabilistic candidate {} trapped ({:?}) on post-commit probe {probe:?}",
                    to_hex(cand_module_hash),
                    c_run.outcome
                )),
            ));
        }
        if c_run.outcome != p_run.outcome {
            return Err(ActivationError::RiskLedger(
                RiskLedgerError::ChallengeBindingMismatch(format!(
                    "probabilistic candidate {} diverged from incumbent {} on post-commit probe {probe:?}: prev={:?}, cand={:?}",
                    to_hex(cand_module_hash),
                    to_hex(prev_module_hash),
                    p_run.outcome,
                    c_run.outcome
                )),
            ));
        }
    }
    Ok(())
}

fn verify_grounded_worker_rollout(
    core: &Core,
    prev_module_hash: &Hash,
    cand_module_hash: &Hash,
    rollout: &ContinuationRollout,
    contract_obligation: Option<&Obligation>,
) -> Result<(), ActivationError> {
    let RolloutPatchSpec::WorkerUpgrade { new_worker, .. } = &rollout.candidate_patch else {
        return Err(ActivationError::CoreAdmitFailed(
            "grounded_rollout: WorkerUpgrade patch requires RolloutPatchSpec::WorkerUpgrade"
                .to_owned(),
        ));
    };
    let prev_cost = rollout.current_worker.cost_per_sweep;
    let prev_jobs = rollout.current_worker.jobs_per_sweep;
    let cand_cost = new_worker.cost_per_sweep;
    let cand_jobs = new_worker.jobs_per_sweep;
    if prev_cost == 0 || prev_jobs == 0 || cand_cost == 0 || cand_jobs == 0 {
        return Err(ActivationError::CoreAdmitFailed(format!(
            "grounded_rollout: worker cost_per_sweep and jobs_per_sweep must be > 0 (prev=({prev_cost},{prev_jobs}), cand=({cand_cost},{cand_jobs}))"
        )));
    }

    if *prev_module_hash == [0u8; 32] || prev_module_hash == cand_module_hash {
        return Ok(());
    }
    let Ok(prev_wasm) = core.get_wasm(prev_module_hash) else {
        return Ok(());
    };
    let Ok(cand_wasm) = core.get_wasm(cand_module_hash) else {
        return Err(ActivationError::CoreAdmitFailed(format!(
            "grounded_rollout: candidate wasm {} missing from CAS",
            to_hex(cand_module_hash)
        )));
    };
    let prev_mod = parse_det_wasm(&prev_wasm).map_err(|e| {
        ActivationError::CoreAdmitFailed(format!("grounded_rollout: invalid incumbent wasm: {e:?}"))
    })?;
    let cand_mod = parse_det_wasm(&cand_wasm).map_err(|e| {
        ActivationError::CoreAdmitFailed(format!("grounded_rollout: invalid candidate wasm: {e:?}"))
    })?;

    let (probes, probe_fuel) = grounded_rollout_probes(core, contract_obligation);

    let mut prev_fuel_total = 0u64;
    let mut cand_fuel_total = 0u64;
    let mut matched_probes = 0u32;

    for probe in &probes {
        let p_run = eval_module_bytes(&prev_mod, probe, probe_fuel);
        let c_run = eval_module_bytes(&cand_mod, probe, probe_fuel);
        match (&p_run.outcome, &c_run.outcome) {
            (VmOutcome::Ok(_), VmOutcome::Trap(trap)) => {
                return Err(ActivationError::CoreAdmitFailed(format!(
                    "grounded_rollout: candidate trapped ({trap:?}) on probe (len={}) where incumbent succeeded",
                    probe.len()
                )));
            }
            (VmOutcome::Ok(_), VmOutcome::Ok(_)) => {
                prev_fuel_total = prev_fuel_total.saturating_add(p_run.fuel_used);
                cand_fuel_total = cand_fuel_total.saturating_add(c_run.fuel_used);
                matched_probes += 1;
            }
            _ => {}
        }
    }

    if matched_probes == 0 {
        return Err(ActivationError::CoreAdmitFailed(
            "grounded_rollout: zero matched DetVm probes (incumbent and candidate produced no comparable Ok runs)"
                .to_owned(),
        ));
    }

    if cand_fuel_total >= prev_fuel_total {
        return Err(ActivationError::CoreAdmitFailed(format!(
            "grounded_rollout: candidate DetVm fuel ({cand_fuel_total}) >= incumbent ({prev_fuel_total}) across {matched_probes} probes; WorkerUpgrade requires strictly lower DetVm fuel"
        )));
    }

    // Allow a strictly bounded 1.25x (`5/4`) instruction-weight headroom ONLY when the
    // candidate already proved strictly faster in raw DetVm fuel (`cand_fuel_total < prev_fuel_total`),
    // so throughput-weighted CostModels (e.g. `throughput_x86` weighing `mem_load`/`div`/`branch`
    // higher than ALU ops) are not falsely rejected while keeping fabricated cost/jobs claims
    // tightly bounded below calibrated alpha-band thresholds.
    // Whenever `cand_jobs > prev_jobs`, require exact `1/1` per-job grounding with zero headroom
    // so inflating `jobs_per_sweep` can never gain any slack.
    let (tol_num, tol_den): (u64, u64) = if cand_jobs > prev_jobs { (1, 1) } else { (5, 4) };
    let claimed_speedup_num =
        ExactBigUint::from_u128(u128::from(prev_cost) * u128::from(cand_jobs))
            .mul(&ExactBigUint::from_u64(cand_fuel_total))
            .mul(&ExactBigUint::from_u64(tol_den));
    let measured_speedup_bound =
        ExactBigUint::from_u128(u128::from(cand_cost) * u128::from(prev_jobs))
            .mul(&ExactBigUint::from_u64(prev_fuel_total))
            .mul(&ExactBigUint::from_u64(tol_num));
    if claimed_speedup_num > measured_speedup_bound {
        return Err(ActivationError::CoreAdmitFailed(format!(
            "grounded_rollout: claimed per-job speedup ({prev_cost}/{prev_jobs} -> {cand_cost}/{cand_jobs}) exceeds measured DetVm speedup ({prev_fuel_total} -> {cand_fuel_total} across {matched_probes} probes)"
        )));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;
    use std::fs;
    use std::path::PathBuf;
    use std::sync::atomic::{AtomicU64, Ordering};

    use archive_prelude::admit_prelude;
    use holw_core::core::Core;
    use holw_core::relation::{Relationship, ALLOWED_FOUNDATIONAL_AXIOMS};
    use holw_sdk::WasmBuilder;

    use super::{
        verify_activation_audit_log, ActivationError, ActivationPatch, ActivationSnapshot,
        Activator, ContinuationRollout, CoreAdmitObligation, MigrationProofStatus, PatchKind,
        RolloutDeployment, RolloutPatchSpec, RolloutSearchPolicy, RolloutWorker, SwitchCertificate,
    };

    static TEST_SEQ: AtomicU64 = AtomicU64::new(0);

    fn temp_cas(tag: &str) -> PathBuf {
        let n = TEST_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "archive_policy_activate_{tag}_{}_{n}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        dir
    }

    fn dummy_wasm(const_ret: i32) -> Vec<u8> {
        let mut wb = WasmBuilder::with_export("check");
        wb.i32_const(const_ret);
        wb.finish_narrow_verified().expect("valid narrow wasm")
    }

    fn dummy_wasm_with_pad(const_ret: i32, pad_pairs: usize) -> Vec<u8> {
        let mut wb = WasmBuilder::with_export("check");
        wb.i32_const(const_ret);
        for _ in 0..pad_pairs {
            wb.i32_const(0).i32_add();
        }
        wb.finish_narrow_verified().expect("valid padded narrow wasm")
    }

    fn build_self_mod_fixture() -> (RolloutDeployment, ContinuationRollout, Vec<u64>) {
        let deployment = RolloutDeployment {
            check_overhead_fuel: 1,
            search_step_fuel: 10,
            cert_check_fuel: 2,
            migration_fuel: 0,
            install_fuel: 3,
            workload_cost_per_job: 10,
            job_reward: 1,
        };
        let halt = RolloutSearchPolicy::halted(99);
        let mut catalog = BTreeMap::new();
        catalog.insert(
            1,
            RolloutPatchSpec::WorkerUpgrade {
                new_worker: RolloutWorker::per_job(10, true),
                install_cost: 4,
                migration_cost: 0,
                proof_check_cost: 1,
                next_policy: Some(halt.clone()),
            },
        );
        catalog.insert(
            3,
            RolloutPatchSpec::WorkerUpgrade {
                new_worker: RolloutWorker::per_job(1, false),
                install_cost: 1,
                migration_cost: 0,
                proof_check_cost: 0,
                next_policy: Some(halt.clone()),
            },
        );
        catalog.insert(
            4,
            RolloutPatchSpec::WorkerUpgrade {
                new_worker: RolloutWorker::per_job(2, true),
                install_cost: 6,
                migration_cost: 0,
                proof_check_cost: 2,
                next_policy: Some(halt),
            },
        );

        let new_order = vec![4, 1, 2, 3];
        let rollout = ContinuationRollout {
            current_worker: RolloutWorker::per_job(10, true),
            current_policy: RolloutSearchPolicy {
                policy_id: 100,
                order: vec![1, 2, 3, 4],
                prior_weights: vec![1, 1, 1, 1],
                step_cost: 10,
                search_budget_cap: 4,
            },
            candidate_patch: RolloutPatchSpec::PolicySelfUpgrade {
                new_policy: RolloutSearchPolicy {
                    policy_id: 101,
                    order: new_order.clone(),
                    prior_weights: vec![8, 1, 1, 1],
                    step_cost: 10,
                    search_budget_cap: 4,
                },
                install_cost: 3,
                proof_check_cost: 2,
            },
            catalog,
        };
        (deployment, rollout, new_order)
    }

    fn build_wrong_baseline_fixture() -> (RolloutDeployment, ContinuationRollout) {
        let deployment = RolloutDeployment {
            check_overhead_fuel: 1,
            search_step_fuel: 15,
            cert_check_fuel: 0,
            migration_fuel: 0,
            install_fuel: 10,
            workload_cost_per_job: 10,
            job_reward: 1,
        };
        let halt = RolloutSearchPolicy::halted(0);
        let mut catalog = BTreeMap::new();
        catalog.insert(
            2,
            RolloutPatchSpec::WorkerUpgrade {
                new_worker: RolloutWorker::per_job(4, true),
                install_cost: 4,
                migration_cost: 0,
                proof_check_cost: 0,
                next_policy: Some(halt.clone()),
            },
        );
        let rollout = ContinuationRollout {
            current_worker: RolloutWorker::per_job(10, true),
            current_policy: RolloutSearchPolicy {
                policy_id: 1,
                order: vec![2],
                prior_weights: vec![1],
                step_cost: 15,
                search_budget_cap: 1,
            },
            candidate_patch: RolloutPatchSpec::WorkerUpgrade {
                new_worker: RolloutWorker::per_job(6, true),
                install_cost: 10,
                migration_cost: 0,
                proof_check_cost: 0,
                next_policy: Some(halt),
            },
            catalog,
        };
        (deployment, rollout)
    }

    #[test]
    fn positive_self_modification_levin_prior_upgrade_and_clean_replay() {
        let cas_dir = temp_cas("self_mod_replay");
        let mut core = Core::open(&cas_dir).expect("open cas");
        let prelude = admit_prelude(&mut core).expect("admit prelude");

        let base_worker_hash = core.put_wasm(&dummy_wasm(10)).expect("put base worker");
        let flat_policy_hash = core.put_wasm(&dummy_wasm(100)).expect("put flat policy");
        let adaptive_policy_hash = core
            .put_wasm(&dummy_wasm(101))
            .expect("put adaptive policy");

        let initial_snap =
            ActivationSnapshot::from_core(&core, base_worker_hash, flat_policy_hash, 0, 101);
        let initial_snap_id = initial_snap.snapshot_id;
        let mut activator = Activator::new(initial_snap.clone(), vec![1, 2, 3, 4]);

        let (deployment, rollout, new_order) = build_self_mod_fixture();
        let outcome = rollout.evaluate(&deployment, activator.snapshot());
        assert_eq!(outcome.install_now, 38);
        assert_eq!(outcome.continue_current, 24);
        assert!(outcome.install_strictly_better());

        let patch = ActivationPatch {
            candidate_module_hash: adaptive_policy_hash,
            label: "adaptive_levin_prior_v1".to_owned(),
            kind: PatchKind::PolicySelfUpgrade {
                new_prior_order: new_order.clone(),
            },
            migration_status: MigrationProofStatus::Verified {
                migration_hash: adaptive_policy_hash,
                thm_hash: prelude.refs.truth,
            },
        };
        let cert = SwitchCertificate::issue(activator.snapshot(), &patch, &outcome);

        let record = activator
            .activate(&mut core, &deployment, &rollout, &patch, &cert, None)
            .expect("positive self-modification must be accepted");

        assert_eq!(record.prev_snapshot_id, initial_snap_id);
        assert_ne!(record.new_snapshot_id, initial_snap_id);
        assert_eq!(record.install_now_value, 38);
        assert_eq!(record.continue_current_value, 24);
        assert_eq!(activator.active_module_hash(), base_worker_hash);
        assert_eq!(activator.active_policy_hash(), adaptive_policy_hash);
        assert_eq!(activator.active_prior_order(), new_order.as_slice());
        assert_eq!(activator.snapshot().snapshot_id, record.new_snapshot_id);
        assert_eq!(activator.snapshot().search_cursor, 0);
        assert_eq!(activator.snapshot().remaining_horizon, 95);
        assert_eq!(record.activation_mode, super::ActivationMode::ProvedUpgrade);
        assert!(record.switch_thm_hash.is_some());
        assert_eq!(activator.history().len(), 1);

        let replayed = Core::replay(&cas_dir).expect("clean-slate Core::replay");
        for entry in replayed.entries() {
            assert_eq!(entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS, 0);
        }
        let verified =
            verify_activation_audit_log(&replayed).expect("verify activation log from genesis");
        assert_eq!(verified.len(), 1);
        assert_eq!(verified[0], record);

        let scores_path = cas_dir.join("scores.jsonl");
        let original = fs::read_to_string(&scores_path).expect("read scores.jsonl");
        let tampered = original.replacen("install_lb=38", "install_lb=39", 1);
        assert_ne!(original, tampered);
        fs::write(&scores_path, tampered).expect("write tampered scores");
        let tampered_replayed = Core::replay(&cas_dir).expect("replay tampered scores dir");
        assert!(
            verify_activation_audit_log(&tampered_replayed).is_err(),
            "tampered activation audit record must fail verification"
        );

        let _ = fs::remove_dir_all(&cas_dir);
    }

    #[test]
    fn wrong_baseline_rejects_faster_candidate_when_continue_current_policy_wins() {
        let mut core = Core::in_memory();
        let incumbent_hash = core
            .put_wasm(&dummy_wasm_with_pad(10, 4))
            .expect("put incumbent");
        let worker_a_hash = core
            .put_wasm(&dummy_wasm_with_pad(6, 2))
            .expect("put worker A");
        let policy_hash = core.put_wasm(&dummy_wasm(1)).expect("put policy");

        let (deployment, rollout) = build_wrong_baseline_fixture();
        let snap100 = ActivationSnapshot::from_core(&core, incumbent_hash, policy_hash, 0, 101);
        let mut activator = Activator::new(snap100.clone(), vec![2]);

        let outcome100 = rollout.evaluate(&deployment, activator.snapshot());
        assert_eq!(outcome100.frozen_baseline, 10);
        assert_eq!(outcome100.install_now, 15);
        assert_eq!(outcome100.continue_current, 20);
        assert!(
            outcome100.frozen_baseline < outcome100.install_now
                && outcome100.install_now < outcome100.continue_current
        );

        let patch_a = ActivationPatch {
            candidate_module_hash: worker_a_hash,
            label: "candidate_A_faster_than_frozen".to_owned(),
            kind: PatchKind::WorkerUpgrade,
            migration_status: MigrationProofStatus::NotRequired,
        };
        let cert100 = SwitchCertificate::issue(activator.snapshot(), &patch_a, &outcome100);
        let err = activator
            .activate(&mut core, &deployment, &rollout, &patch_a, &cert100, None)
            .expect_err("wrongBaseline candidate A must be rejected");
        assert_eq!(
            err,
            ActivationError::ContinuationNotBetter {
                install_now: 15,
                continue_current: 20,
            }
        );
        assert_eq!(activator.snapshot(), &snap100);
        assert_eq!(activator.active_module_hash(), incumbent_hash);
        assert!(activator.history().is_empty());
        assert_eq!(core.entries().len(), 0);

        for post_check_h in [60u64, 80, 100, 200, 1000] {
            activator.set_remaining_horizon(post_check_h + 1);
            let out = rollout.evaluate(&deployment, activator.snapshot());
            assert!(
                out.frozen_baseline < out.install_now && out.install_now < out.continue_current,
                "expected frozen < installA < continue at h={post_check_h}, got {out:?}"
            );
            let cert = SwitchCertificate::issue(activator.snapshot(), &patch_a, &out);
            assert!(matches!(
                activator.activate(&mut core, &deployment, &rollout, &patch_a, &cert, None),
                Err(ActivationError::ContinuationNotBetter { .. })
            ));
            assert_eq!(core.entries().len(), 0);
        }

        activator.set_remaining_horizon(41);
        let tie_out = rollout.evaluate(&deployment, activator.snapshot());
        assert_eq!(tie_out.install_now, 5);
        assert_eq!(tie_out.continue_current, 5);
        let tie_cert = SwitchCertificate::issue(activator.snapshot(), &patch_a, &tie_out);
        assert_eq!(
            activator.activate(&mut core, &deployment, &rollout, &patch_a, &tie_cert, None),
            Err(ActivationError::ContinuationNotBetter {
                install_now: 5,
                continue_current: 5,
            })
        );
        assert_eq!(activator.active_module_hash(), incumbent_hash);
        assert_eq!(core.entries().len(), 0);

        activator.set_remaining_horizon(35);
        let short_out = rollout.evaluate(&deployment, activator.snapshot());
        assert_eq!(short_out.install_now, 4);
        assert_eq!(short_out.continue_current, 3);
        let short_cert = SwitchCertificate::issue(activator.snapshot(), &patch_a, &short_out);
        activator
            .activate(&mut core, &deployment, &rollout, &patch_a, &short_cert, None)
            .expect("at h=34 installA beats continueCurrentPolicy");
        assert_eq!(activator.active_module_hash(), worker_a_hash);
    }

    #[test]
    fn negative_tests_reject_stale_fields_forged_certs_and_unverified_migration() {
        let mut core = Core::in_memory();
        let base_worker = core.put_wasm(&dummy_wasm(10)).expect("put base worker");
        let old_policy = core.put_wasm(&dummy_wasm(100)).expect("put old policy");
        let new_policy = core.put_wasm(&dummy_wasm(101)).expect("put new policy");

        let (deployment, rollout, new_order) = build_self_mod_fixture();
        let snap0 = ActivationSnapshot::from_core(&core, base_worker, old_policy, 0, 101);
        let mut activator = Activator::new(snap0.clone(), vec![1, 2, 3, 4]);
        let outcome = rollout.evaluate(&deployment, &snap0);
        assert_eq!(outcome.install_now, 38);
        assert_eq!(outcome.continue_current, 24);

        let valid_patch = ActivationPatch {
            candidate_module_hash: new_policy,
            label: "adaptive_policy".to_owned(),
            kind: PatchKind::PolicySelfUpgrade {
                new_prior_order: new_order.clone(),
            },
            migration_status: MigrationProofStatus::NotRequired,
        };
        let valid_cert = SwitchCertificate::issue(&snap0, &valid_patch, &outcome);

        let mut stale_snap_cert = valid_cert.clone();
        stale_snap_cert.expected_snapshot_id[0] ^= 0xff;
        assert_eq!(
            activator.activate(
                &mut core,
                &deployment,
                &rollout,
                &valid_patch,
                &stale_snap_cert,
                None
            ),
            Err(ActivationError::StaleSnapshot)
        );
        assert_eq!(activator.snapshot(), &snap0);

        let mut stale_cursor_cert = valid_cert.clone();
        stale_cursor_cert.expected_cursor = 1;
        assert_eq!(
            activator.activate(
                &mut core,
                &deployment,
                &rollout,
                &valid_patch,
                &stale_cursor_cert,
                None
            ),
            Err(ActivationError::StaleCursor)
        );
        assert_eq!(activator.snapshot(), &snap0);

        let mut stale_horizon_cert = valid_cert.clone();
        stale_horizon_cert.expected_horizon = 100;
        assert_eq!(
            activator.activate(
                &mut core,
                &deployment,
                &rollout,
                &valid_patch,
                &stale_horizon_cert,
                None
            ),
            Err(ActivationError::StaleHorizon)
        );
        assert_eq!(activator.snapshot(), &snap0);

        let mut other_patch = valid_patch.clone();
        other_patch.label = "different_patch".to_owned();
        assert_eq!(
            activator.activate(
                &mut core,
                &deployment,
                &rollout,
                &other_patch,
                &valid_cert,
                None
            ),
            Err(ActivationError::PatchHashMismatch)
        );
        assert_eq!(activator.snapshot(), &snap0);

        let mut forged_digest_cert = valid_cert.clone();
        forged_digest_cert.cert_digest[0] ^= 0x01;
        assert_eq!(
            activator.activate(
                &mut core,
                &deployment,
                &rollout,
                &valid_patch,
                &forged_digest_cert,
                None
            ),
            Err(ActivationError::ForgedCertificate)
        );
        assert_eq!(activator.snapshot(), &snap0);

        let forged_bounds_cert =
            SwitchCertificate::issue_with_bounds(&snap0, &valid_patch, 999, 0);
        assert_eq!(
            activator.activate(
                &mut core,
                &deployment,
                &rollout,
                &valid_patch,
                &forged_bounds_cert,
                None
            ),
            Err(ActivationError::ForgedCertificate)
        );
        assert_eq!(activator.snapshot(), &snap0);

        let unverified_patch = ActivationPatch {
            candidate_module_hash: new_policy,
            label: "unverified_mig".to_owned(),
            kind: PatchKind::PolicySelfUpgrade {
                new_prior_order: new_order.clone(),
            },
            migration_status: MigrationProofStatus::Unverified,
        };
        let unverified_cert = SwitchCertificate::issue(&snap0, &unverified_patch, &outcome);
        assert_eq!(
            activator.activate(
                &mut core,
                &deployment,
                &rollout,
                &unverified_patch,
                &unverified_cert,
                None
            ),
            Err(ActivationError::UnverifiedMigration)
        );
        assert_eq!(activator.snapshot(), &snap0);

        let missing_thm_patch = ActivationPatch {
            candidate_module_hash: new_policy,
            label: "missing_thm".to_owned(),
            kind: PatchKind::PolicySelfUpgrade {
                new_prior_order: new_order,
            },
            migration_status: MigrationProofStatus::Verified {
                migration_hash: new_policy,
                thm_hash: [0xab; 32],
            },
        };
        let missing_thm_cert = SwitchCertificate::issue(&snap0, &missing_thm_patch, &outcome);
        assert_eq!(
            activator.activate(
                &mut core,
                &deployment,
                &rollout,
                &missing_thm_patch,
                &missing_thm_cert,
                None
            ),
            Err(ActivationError::UnverifiedMigration)
        );
        assert_eq!(activator.snapshot(), &snap0);

        let bad_obligation = CoreAdmitObligation {
            holb: b"INVALID_HOLB",
            relationship: Relationship::Theorem,
        };
        assert!(matches!(
            activator.activate(
                &mut core,
                &deployment,
                &rollout,
                &valid_patch,
                &valid_cert,
                Some(bad_obligation),
            ),
            Err(ActivationError::CoreAdmitFailed(_))
        ));
        assert_eq!(activator.snapshot(), &snap0);
        assert_eq!(activator.active_policy_hash(), old_policy);
        assert!(activator.history().is_empty());
        assert_eq!(core.entries().len(), 0);

        let mut moved_cursor = activator.clone();
        moved_cursor.advance_cursor(1);
        assert_eq!(
            moved_cursor.activate(
                &mut core,
                &deployment,
                &rollout,
                &valid_patch,
                &valid_cert,
                None
            ),
            Err(ActivationError::StaleCursor)
        );
        assert_eq!(moved_cursor.active_policy_hash(), old_policy);

        let mut moved_horizon = activator.clone();
        moved_horizon.set_remaining_horizon(99);
        assert_eq!(
            moved_horizon.activate(
                &mut core,
                &deployment,
                &rollout,
                &valid_patch,
                &valid_cert,
                None
            ),
            Err(ActivationError::StaleHorizon)
        );
        assert_eq!(moved_horizon.active_policy_hash(), old_policy);

        let _ = admit_prelude(&mut core).expect("admit prelude changes archive root");
        let mut moved_archive = activator.clone();
        moved_archive.sync_observation(&core, 0, 101);
        assert_eq!(
            moved_archive.activate(
                &mut core,
                &deployment,
                &rollout,
                &valid_patch,
                &valid_cert,
                None
            ),
            Err(ActivationError::StaleSnapshot)
        );
        assert_eq!(moved_archive.active_policy_hash(), old_policy);
    }

    #[test]
    fn switch_check_overhead_charged_in_rollout_budget_and_under_one_percent() {
        let mut core = Core::in_memory();
        let inc_hash = core.put_wasm(&dummy_wasm(1)).expect("put inc");
        let cand_hash = core.put_wasm(&dummy_wasm(2)).expect("put cand");
        let pol_hash = core.put_wasm(&dummy_wasm(3)).expect("put pol");

        let rollout = ContinuationRollout::for_worker_upgrade(59_236, 11_798, 24, 1_227_224, 81_915, 348);
        let horizon = 4_000_000u64;
        let low_overhead_deploy = RolloutDeployment {
            check_overhead_fuel: 64,
            search_step_fuel: 1_115_408,
            cert_check_fuel: 111_816,
            migration_fuel: 81_915,
            install_fuel: 348,
            workload_cost_per_job: 2_468,
            job_reward: 1,
        };
        let high_overhead_deploy = RolloutDeployment {
            check_overhead_fuel: 500_000,
            ..low_overhead_deploy
        };

        let snap = ActivationSnapshot::from_core(&core, inc_hash, pol_hash, 31, horizon);
        let low_out = rollout.evaluate(&low_overhead_deploy, &snap);
        let high_out = rollout.evaluate(&high_overhead_deploy, &snap);

        assert_eq!(low_out.check_overhead_charged, 64);
        assert_eq!(high_out.check_overhead_charged, 500_000);
        assert!(
            low_out.check_overhead_ratio() < 0.01,
            "switch check overhead {:.6}% must stay under 1% of rollout horizon",
            low_out.check_overhead_ratio() * 100.0
        );
        assert!(
            high_out.install_now < low_out.install_now
                && high_out.continue_current < low_out.continue_current,
            "charging higher check overhead inside rollout budget must strictly reduce both arms"
        );

        let tiny_snap = ActivationSnapshot::from_core(&core, inc_hash, pol_hash, 31, 32);
        let tiny_out = rollout.evaluate(&low_overhead_deploy, &tiny_snap);
        assert_eq!(tiny_out.install_now, 0);
        assert_eq!(tiny_out.continue_current, 0);
        let patch = ActivationPatch {
            candidate_module_hash: cand_hash,
            label: "challenger".to_owned(),
            kind: PatchKind::WorkerUpgrade,
            migration_status: MigrationProofStatus::NotRequired,
        };
        let mut activator = Activator::new(tiny_snap.clone(), Vec::new());
        let cert = SwitchCertificate::issue(&tiny_snap, &patch, &tiny_out);
        assert_eq!(
            activator.activate(&mut core, &low_overhead_deploy, &rollout, &patch, &cert, None),
            Err(ActivationError::ContinuationNotBetter {
                install_now: 0,
                continue_current: 0,
            })
        );
    }

    #[test]
    fn historical_v1_activation_replay_fixture_remains_green() {
        use holw_core::relation::ScoreRecord;
        use holw_core::sha256::to_hex;

        let cas_dir = temp_cas("legacy_v1_fixture");
        let mut core = Core::open(&cas_dir).expect("open cas");
        let prelude = admit_prelude(&mut core).expect("prelude");
        let base_mod = core.put_wasm(&dummy_wasm(1)).expect("put base");
        let new_mod = core.put_wasm(&dummy_wasm(2)).expect("put new");
        let pol_hash = core.put_wasm(&dummy_wasm(3)).expect("put pol");

        let snap0 = ActivationSnapshot::from_core(&core, base_mod, pol_hash, 0, 101);
        let snap1 = ActivationSnapshot::from_core(&core, new_mod, pol_hash, 1, 90);
        let patch = ActivationPatch {
            candidate_module_hash: new_mod,
            label: "legacy_v1_worker_upgrade".to_owned(),
            kind: PatchKind::WorkerUpgrade,
            migration_status: MigrationProofStatus::Verified {
                migration_hash: new_mod,
                thm_hash: prelude.refs.truth,
            },
        };
        let patch_hash = patch.patch_hash();
        let cert_digest = SwitchCertificate::compute_digest(
            &snap0.snapshot_id,
            snap0.search_cursor,
            snap0.remaining_horizon,
            &patch_hash,
            patch.migration_status.tag_byte(),
            40,
            20,
        );

        let v1_note = format!(
            "kind=worker_upgrade;prev_snap={};new_snap={};prev_mod={};new_mod={};prev_pol={};new_pol={};cursor=0;horizon=101;patch={};cert={};mig_tag=2;install_lb=40;continue_ub=20;mig_thm={};ref_thm=none;label=legacy_v1_worker_upgrade",
            to_hex(&snap0.snapshot_id),
            to_hex(&snap1.snapshot_id),
            to_hex(&base_mod),
            to_hex(&new_mod),
            to_hex(&pol_hash),
            to_hex(&pol_hash),
            to_hex(&patch_hash),
            to_hex(&cert_digest),
            to_hex(&prelude.refs.truth),
        );
        assert!(!v1_note.contains("policy_ver="));

        core.record_score(ScoreRecord {
            module_hash: new_mod,
            split: super::ACTIVATION_AUDIT_SPLIT.to_owned(),
            solved: 40,
            total: 20,
            search_fuel: 10,
            cert_prod_fuel: 2,
            check_fuel: 1,
            archive_fuel: 0,
            install_fuel: 3,
            wall_ns: 0,
            note: v1_note,
        })
        .expect("record legacy v1 score");

        let replayed = Core::replay(&cas_dir).expect("replay legacy cas");
        let verified =
            verify_activation_audit_log(&replayed).expect("legacy v1 fixture must replay green");
        assert_eq!(verified.len(), 1);
        assert_eq!(verified[0].policy_ver, crate::obligation::POLICY_VER_V1);
        assert!(verified[0].obligation.is_none());
        assert_eq!(verified[0].new_module_hash, new_mod);

        let _ = fs::remove_dir_all(&cas_dir);
    }

    #[test]
    fn v2_activation_enforces_exact_obligation_migration_and_tamper_resistance() {
        use holw_core::hol::{HolArena, TermKind};
        use holw_sdk::detwasm::{eval_module_bytes, parse_det_wasm, Val, VmOutcome};
        use holw_sdk::{mk_eval_eq_term, ProofBuilder};

        use crate::obligation::{
            EncodedTraceObligationSpec, MigrationObligation, Obligation, ProofScope, WasmAbi,
            C_SEATS_MIGRATE_SPEC, C_STORE_TRACE_SPEC, POLICY_VER_V2,
        };

        let cas_dir = temp_cas("v2_obligation_replay");
        let mut core = Core::open(&cas_dir).expect("open cas");
        let prelude = admit_prelude(&mut core).expect("prelude");

        let trace = [1u8, 2, 3, 4];
        let old_wasm = {
            let mut wb = WasmBuilder::with_export("check");
            wb.i32_const(55).i32_const(0).i32_add().i32_const(0).i32_add();
            wb.finish_narrow_verified().expect("old wasm")
        };
        let new_wasm = dummy_wasm(55);
        let other_wasm = dummy_wasm(99);
        let old_hash = core.put_wasm(&old_wasm).expect("put old");
        let new_hash = core.put_wasm(&new_wasm).expect("put new");
        let other_hash = core.put_wasm(&other_wasm).expect("put other");
        let pol_hash = core.put_wasm(&dummy_wasm(1)).expect("put pol");

        let old_fuel = eval_module_bytes(&parse_det_wasm(&old_wasm).unwrap(), &trace, 1024).fuel_used;
        let new_fuel = eval_module_bytes(&parse_det_wasm(&new_wasm).unwrap(), &trace, 1024).fuel_used;

        let mk_spec_rhs = |arena: &mut HolArena, bytes: &[u8], dig: u32| {
            let ty_h = arena.ty_hash();
            let ty_u64 = arena.ty_u64();
            let m = arena.mk_bvar(1, ty_h);
            let f = arena.mk_bvar(0, ty_u64);
            let inp = arena.intern_bytes(bytes);
            let body = mk_eval_eq_term(arena, m, inp, f, VmOutcome::Ok(Some(Val::I32(dig))));
            let af = arena.mk_abs(ty_u64, body);
            arena.mk_abs(ty_h, af)
        };
        let spec_holb = {
            let mut arena = HolArena::new();
            let rhs = mk_spec_rhs(&mut arena, &trace, 55);
            let mut pb = ProofBuilder::new(&mut arena);
            pb.def_const(C_STORE_TRACE_SPEC, 0, rhs);
            pb.encode_holb().unwrap()
        };
        let spec_hash = core
            .admit(&spec_holb, Relationship::Theorem)
            .expect("admit spec")
            .thm_hash;

        let prove_impl = |mod_h, fuel| {
            let mut arena = HolArena::new();
            let ty_b = arena.ty_bool();
            let ty_u64 = arena.ty_u64();
            let m_lit = arena.intern_term(TermKind::HashLit(mod_h));
            let f_lit = arena.intern_term(TermKind::U64Lit(fuel));
            let inp = arena.intern_bytes(&trace);
            let spec_rhs = mk_spec_rhs(&mut arena, &trace, 55);
            let f_bv = arena.mk_bvar(0, ty_u64);
            let body_m =
                mk_eval_eq_term(&mut arena, m_lit, inp, f_bv, VmOutcome::Ok(Some(Val::I32(55))));
            let mid_abs = arena.mk_abs(ty_u64, body_m);
            let c = arena.mk_const(C_STORE_TRACE_SPEC, Vec::new());
            let cm = arena.mk_app(c, m_lit);
            let spec_app = arena.mk_app(cm, f_lit);
            let mut pb = ProofBuilder::new(&mut arena);
            let sdef = pb.ref_thm(spec_hash);
            let rm = pb.refl(m_lit);
            let c1 = pb.mk_comb(sdef, rm);
            let b1 = pb.beta_reduce(spec_rhs, m_lit);
            let t1 = pb.trans(c1, b1);
            let rf = pb.refl(f_lit);
            let c2 = pb.mk_comb(t1, rf);
            let b2 = pb.beta_reduce(mid_abs, f_lit);
            let unfold = pb.trans(c2, b2);
            let ev = pb.wasm_eval(mod_h, trace.to_vec(), fuel);
            let fold = pb.sym(unfold, spec_app, ty_b);
            let _ = pb.eq_mp(fold, ev);
            pb.encode_holb().unwrap()
        };

        let old_impl_thm = core
            .admit(
                &prove_impl(old_hash, old_fuel),
                Relationship::Implements {
                    spec_hash,
                    module_hash: old_hash,
                },
            )
            .expect("admit old impl")
            .thm_hash;
        let new_impl_thm = core
            .admit(
                &prove_impl(new_hash, new_fuel),
                Relationship::Implements {
                    spec_hash,
                    module_hash: new_hash,
                },
            )
            .expect("admit new impl")
            .thm_hash;
        let rb_holb = {
            let mut arena = HolArena::new();
            let mut pb = ProofBuilder::new(&mut arena);
            let _ = pb.wasm_eval(new_hash, trace.to_vec(), new_fuel);
            pb.encode_holb().unwrap()
        };
        let _ = core
            .admit(
                &rb_holb,
                Relationship::ResourceBound {
                    module_hash: new_hash,
                    max_fuel: new_fuel,
                },
            )
            .expect("admit rb");

        let refines_holb = {
            let mut arena = HolArena::new();
            let om = arena.intern_term(TermKind::HashLit(old_hash));
            let of = arena.intern_term(TermKind::U64Lit(old_fuel));
            let nm = arena.intern_term(TermKind::HashLit(new_hash));
            let nf = arena.intern_term(TermKind::U64Lit(new_fuel));
            let c = arena.mk_const(C_STORE_TRACE_SPEC, Vec::new());
            let po1 = arena.mk_app(c, om);
            let p_old = arena.mk_app(po1, of);
            let pn1 = arena.mk_app(c, nm);
            let p_new = arena.mk_app(pn1, nf);
            let mut pb = ProofBuilder::new(&mut arena);
            let truth = pb.ref_thm(prelude.refs.truth);
            let and_def = pb.ref_thm(prelude.refs.and_def);
            let to = pb.ref_thm(old_impl_thm);
            let tn = pb.ref_thm(new_impl_thm);
            let _ = pb.conj(to, p_old, tn, p_new, truth, and_def);
            pb.encode_holb().unwrap()
        };

        let snap0 = ActivationSnapshot::from_core(&core, old_hash, pol_hash, 0, 100_000);
        let mut activator = Activator::new(snap0.clone(), vec![1]);
        let deploy = RolloutDeployment {
            check_overhead_fuel: 10,
            search_step_fuel: 5,
            cert_check_fuel: 5,
            migration_fuel: 0,
            install_fuel: 5,
            workload_cost_per_job: 10,
            job_reward: 1,
        };
        let rollout = ContinuationRollout::for_worker_upgrade(18, 6, 1, 5, 0, 5);
        let patch = ActivationPatch {
            candidate_module_hash: new_hash,
            label: "v2_trace_upgrade".to_owned(),
            kind: PatchKind::WorkerUpgrade,
            migration_status: MigrationProofStatus::NotRequired,
        };
        let outcome = rollout.evaluate(&deploy, &snap0);

        let valid_ob = Obligation::for_encoded_trace(EncodedTraceObligationSpec {
            contract_id: "store_narrow".to_owned(),
            abi: WasmAbi::Narrow,
            spec_const_id: C_STORE_TRACE_SPEC,
            input_bytes: &trace,
            expected_digest: 55,
            trace_only_declared: true,
            old_module_hash: Some(old_hash),
            old_fuel: Some(old_fuel),
            candidate_module_hash: new_hash,
            candidate_fuel: new_fuel,
            fuel_cap: 1024,
        })
        .expect("build valid v2 ob");

        let mut undeclared_ob = valid_ob.clone();
        undeclared_ob.trace_only_declared = false;
        let undeclared_cert =
            SwitchCertificate::issue_with_obligation(&snap0, &patch, &outcome, &undeclared_ob)
                .unwrap();
        assert!(activator
            .activate_with_obligation(&mut core, &deploy, &rollout, &patch, &undeclared_cert, None, &undeclared_ob)
            .is_err());
        assert_eq!(activator.active_module_hash(), old_hash);

        let mut missing_mig_ob = valid_ob.clone();
        missing_mig_ob.migration_required = true;
        let missing_mig_cert =
            SwitchCertificate::issue_with_obligation(&snap0, &patch, &outcome, &missing_mig_ob)
                .unwrap();
        assert_eq!(
            activator.activate_with_obligation(
                &mut core,
                &deploy,
                &rollout,
                &patch,
                &missing_mig_cert,
                None,
                &missing_mig_ob,
            ),
            Err(ActivationError::UnverifiedMigration)
        );
        assert_eq!(activator.active_module_hash(), old_hash);

        let mut wrong_mig_ob = valid_ob.clone();
        wrong_mig_ob.migration_required = true;
        wrong_mig_ob.migration = Some(MigrationObligation {
            forward_spec_const_id: C_SEATS_MIGRATE_SPEC,
            forward_spec_hash: [0x11; 32],
            forward_module_hash: other_hash,
            forward_fuel: 10,
            forward_cases_digest: [0x22; 32],
            forward_case_count: 16,
            backward_spec_const_id: None,
            backward_spec_hash: None,
            backward_module_hash: None,
            backward_fuel: None,
            backward_cases_digest: None,
            backward_case_count: None,
        });
        let wrong_mig_patch = ActivationPatch {
            candidate_module_hash: new_hash,
            label: "v2_wrong_mig".to_owned(),
            kind: PatchKind::WorkerUpgrade,
            migration_status: MigrationProofStatus::Verified {
                migration_hash: other_hash,
                thm_hash: prelude.refs.truth,
            },
        };
        let wrong_mig_cert = SwitchCertificate::issue_with_obligation(
            &snap0,
            &wrong_mig_patch,
            &outcome,
            &wrong_mig_ob,
        )
        .unwrap();
        assert_eq!(
            activator.activate_with_obligation(
                &mut core,
                &deploy,
                &rollout,
                &wrong_mig_patch,
                &wrong_mig_cert,
                None,
                &wrong_mig_ob,
            ),
            Err(ActivationError::UnverifiedMigration)
        );
        assert_eq!(activator.active_module_hash(), old_hash);

        let v1_cert = SwitchCertificate::issue(&snap0, &patch, &outcome);
        assert_eq!(
            activator.activate_with_obligation(
                &mut core,
                &deploy,
                &rollout,
                &patch,
                &v1_cert,
                None,
                &valid_ob,
            ),
            Err(ActivationError::ForgedCertificate)
        );
        assert_eq!(activator.active_module_hash(), old_hash);

        let valid_cert =
            SwitchCertificate::issue_with_obligation(&snap0, &patch, &outcome, &valid_ob).unwrap();
        let mut stale_snap_cert = valid_cert.clone();
        stale_snap_cert.expected_snapshot_id[0] ^= 0xaa;
        assert_eq!(
            activator.activate_with_obligation(
                &mut core,
                &deploy,
                &rollout,
                &patch,
                &stale_snap_cert,
                None,
                &valid_ob,
            ),
            Err(ActivationError::StaleSnapshot)
        );
        let mut stale_cursor_cert = valid_cert.clone();
        stale_cursor_cert.expected_cursor = 9;
        assert_eq!(
            activator.activate_with_obligation(
                &mut core,
                &deploy,
                &rollout,
                &patch,
                &stale_cursor_cert,
                None,
                &valid_ob,
            ),
            Err(ActivationError::StaleCursor)
        );
        let mut stale_horizon_cert = valid_cert.clone();
        stale_horizon_cert.expected_horizon = 99_999;
        assert_eq!(
            activator.activate_with_obligation(
                &mut core,
                &deploy,
                &rollout,
                &patch,
                &stale_horizon_cert,
                None,
                &valid_ob,
            ),
            Err(ActivationError::StaleHorizon)
        );
        assert_eq!(activator.active_module_hash(), old_hash);

        let admit_ob = CoreAdmitObligation {
            holb: &refines_holb,
            relationship: Relationship::Refines {
                old_module_hash: old_hash,
                new_module_hash: new_hash,
                spec_hash,
            },
        };
        let rec = activator
            .activate_with_obligation(
                &mut core,
                &deploy,
                &rollout,
                &patch,
                &valid_cert,
                Some(admit_ob),
                &valid_ob,
            )
            .expect("valid v2 activation must succeed");
        assert_eq!(rec.policy_ver, POLICY_VER_V2);
        assert_eq!(rec.verified_scope(), Some(ProofScope::ConcreteWitness));
        assert_eq!(activator.active_module_hash(), new_hash);

        let replayed = Core::replay(&cas_dir).expect("replay v2 cas");
        let verified = verify_activation_audit_log(&replayed).expect("verify v2 log");
        assert_eq!(verified.len(), 1);
        assert_eq!(verified[0], rec);

        let scores_path = cas_dir.join("scores.jsonl");
        let original = fs::read_to_string(&scores_path).expect("read scores");
        let tampered_scope = original.replacen("scope=ConcreteWitness", "scope=FiniteDomain", 1);
        fs::write(&scores_path, &tampered_scope).expect("write tampered scope");
        assert!(verify_activation_audit_log(&Core::replay(&cas_dir).unwrap()).is_err());

        let downgraded_v1 = original.replacen("policy_ver=2", "policy_ver=1", 1);
        fs::write(&scores_path, &downgraded_v1).expect("write downgraded v1");
        assert!(verify_activation_audit_log(&Core::replay(&cas_dir).unwrap()).is_err());

        let _ = fs::remove_dir_all(&cas_dir);
    }

    #[test]
    fn activation_audit_log_rejects_reordering_truncation_duplication_forgery_and_field_tampering()
    {
        use holw_core::relation::ScoreRecord;
        use holw_core::sha256::to_hex;

        let cas_dir = temp_cas("chain_adversarial");
        let mut core = Core::open(&cas_dir).expect("open cas");
        let prelude = admit_prelude(&mut core).expect("admit prelude");

        let mod0 = core
            .put_wasm(&dummy_wasm_with_pad(10, 19))
            .expect("put mod0");
        let mod1 = core
            .put_wasm(&dummy_wasm_with_pad(20, 4))
            .expect("put mod1");
        let mod2 = core.put_wasm(&dummy_wasm(30)).expect("put mod2");
        let pol0 = core.put_wasm(&dummy_wasm(100)).expect("put pol0");

        let deploy = RolloutDeployment {
            check_overhead_fuel: 1,
            search_step_fuel: 10,
            cert_check_fuel: 2,
            migration_fuel: 0,
            install_fuel: 3,
            workload_cost_per_job: 10,
            job_reward: 1,
        };
        let rollout1 = ContinuationRollout::for_worker_upgrade(20, 5, 1, 2, 0, 3);
        let snap0 = ActivationSnapshot::from_core(&core, mod0, pol0, 0, 1000);
        let mut activator = Activator::new(snap0.clone(), vec![1]);

        // Reject invalid delimiter in label
        let bad_label_patch = ActivationPatch {
            candidate_module_hash: mod1,
            label: "evil;ref_thm=none".to_owned(),
            kind: PatchKind::WorkerUpgrade,
            migration_status: MigrationProofStatus::NotRequired,
        };
        let out1 = rollout1.evaluate(&deploy, activator.snapshot());
        let bad_label_cert = SwitchCertificate::issue(activator.snapshot(), &bad_label_patch, &out1);
        assert!(matches!(
            activator.activate(&mut core, &deploy, &rollout1, &bad_label_patch, &bad_label_cert, None),
            Err(ActivationError::CoreAdmitFailed(_))
        ));

        // Activation #0: mod0 -> mod1
        let patch1 = ActivationPatch {
            candidate_module_hash: mod1,
            label: "step_one".to_owned(),
            kind: PatchKind::WorkerUpgrade,
            migration_status: MigrationProofStatus::Verified {
                migration_hash: mod1,
                thm_hash: prelude.refs.truth,
            },
        };
        let cert1 = SwitchCertificate::issue(activator.snapshot(), &patch1, &out1);
        let rec1 = activator
            .activate(&mut core, &deploy, &rollout1, &patch1, &cert1, None)
            .expect("activation 0 succeeds");
        assert_eq!(rec1.chain.as_ref().unwrap().seq, 0);

        // Activation #1: mod1 -> mod2
        let rollout2 = ContinuationRollout::for_worker_upgrade(10, 2, 1, 2, 0, 3);
        let out2 = rollout2.evaluate(&deploy, activator.snapshot());
        let patch2 = ActivationPatch {
            candidate_module_hash: mod2,
            label: "step_two".to_owned(),
            kind: PatchKind::WorkerUpgrade,
            migration_status: MigrationProofStatus::NotRequired,
        };
        let cert2 = SwitchCertificate::issue(activator.snapshot(), &patch2, &out2);
        let rec2 = activator
            .activate(&mut core, &deploy, &rollout2, &patch2, &cert2, None)
            .expect("activation 1 succeeds");
        let ch2 = rec2.chain.as_ref().unwrap();
        assert_eq!(ch2.seq, 1);
        assert_eq!(ch2.prev_record_hash, rec1.record_hash().unwrap());

        // Positive verification (both unpinned and tip-pinned)
        let tip = ch2.record_hash;
        let replayed = Core::replay(&cas_dir).expect("replay");
        let ok = super::verify_activation_audit_log_with_tip(&replayed, Some(tip))
            .expect("valid 2-step chain must verify");
        assert_eq!(ok.len(), 2);

        let scores_path = cas_dir.join("scores.jsonl");
        let orig = fs::read_to_string(&scores_path).expect("read scores");
        let lines: Vec<&str> = orig.lines().collect();
        assert_eq!(lines.len(), 2);

        let check_err = |content: String, expected_tip: Option<[u8; 32]>, desc: &str| {
            fs::write(&scores_path, content).expect("write mutated scores");
            let rep = Core::replay(&cas_dir).expect("replay");
            assert!(
                super::verify_activation_audit_log_with_tip(&rep, expected_tip).is_err(),
                "expected failure for attack: {desc}"
            );
        };

        // Attack 1: Reorder [B, A]
        check_err(format!("{}\n{}\n", lines[1], lines[0]), None, "reorder [B, A]");
        // Attack 2: Drop first record [B]
        check_err(format!("{}\n", lines[1]), None, "drop first record [B]");
        // Attack 3: Duplicate record [A, A]
        check_err(format!("{}\n{}\n", lines[0], lines[0]), None, "duplicate [A, A]");
        // Attack 4: Tail truncation [A] caught by expected tip
        check_err(format!("{}\n", lines[0]), Some(tip), "tail truncation [A] vs tip");
        // Attack 5: Empty log caught by expected tip
        check_err(String::new(), Some(tip), "empty log vs tip");
        // Attack 6: Duplicate key injection inside note
        let dup_key = lines[0].replacen("label=step_one", "label=step_one;ref_thm=none", 1);
        check_err(format!("{dup_key}\n{}\n", lines[1]), None, "duplicate key injection");
        // Attack 7: Unknown key injection inside note
        let unk_key = lines[0].replacen("label=step_one", "label=step_one;evil=1", 1);
        check_err(format!("{unk_key}\n{}\n", lines[1]), None, "unknown key injection");
        // Attack 8: Mutate score.module_hash to another registered wasm module
        let mut s0 = ScoreRecord::from_json_line(lines[0]).unwrap();
        s0.module_hash = mod2;
        check_err(format!("{}\n{}\n", s0.to_json_line(), lines[1]), None, "score.module_hash swap");
        // Attack 9: Mutate wall_ns (previously unauthenticated!)
        let mut s0w = ScoreRecord::from_json_line(lines[0]).unwrap();
        s0w.wall_ns = 999_999;
        check_err(format!("{}\n{}\n", s0w.to_json_line(), lines[1]), None, "wall_ns tamper");
        // Attack 10: Mutate search_fuel (previously unauthenticated!)
        let mut s0f = ScoreRecord::from_json_line(lines[0]).unwrap();
        s0f.search_fuel = 999;
        check_err(format!("{}\n{}\n", s0f.to_json_line(), lines[1]), None, "search_fuel tamper");
        // Attack 11: Mutate mig_tag=0 (Unverified!)
        let bad_mig = lines[0].replacen("mig_tag=2", "mig_tag=0", 1);
        check_err(format!("{bad_mig}\n{}\n", lines[1]), None, "mig_tag=0 unverified");
        // Attack 12: Mutate kind to bogus string
        let bad_kind = lines[0].replacen("kind=worker_upgrade", "kind=bogus_kind", 1);
        check_err(format!("{bad_kind}\n{}\n", lines[1]), None, "bogus kind tag");
        // Attack 13: Append forged unchained legacy v1 record after chained record
        let forged_v1 = ScoreRecord {
            module_hash: mod0,
            split: super::ACTIVATION_AUDIT_SPLIT.to_owned(),
            solved: 50,
            total: 10,
            search_fuel: 1,
            cert_prod_fuel: 1,
            check_fuel: 1,
            archive_fuel: 0,
            install_fuel: 1,
            wall_ns: 0,
            note: format!(
                "kind=worker_upgrade;prev_snap={};new_snap={};prev_mod={};new_mod={};prev_pol={};new_pol={};cursor=2;horizon=500;patch={};cert={};mig_tag=1;install_lb=50;continue_ub=10;mig_thm=none;ref_thm=none;label=forged_legacy",
                to_hex(&rec2.new_snapshot_id),
                to_hex(&rec2.new_snapshot_id),
                to_hex(&mod2),
                to_hex(&mod0),
                to_hex(&pol0),
                to_hex(&pol0),
                to_hex(&rec2.patch_hash),
                to_hex(&rec2.cert_digest),
            ),
        };
        check_err(
            format!("{orig}{}\n", forged_v1.to_json_line()),
            None,
            "unchained legacy v1 appended after chained record",
        );

        // Stale archive root detection in Activator::activate when core advances without sync_observation
        fs::write(&scores_path, &orig).expect("restore valid scores");
        let mut stale_core = Core::open(&cas_dir).expect("reopen cas");
        let extra_holb = holw_core::holb::encode_holb(
            &holw_core::hol::HolArena::new(),
            &[holw_core::hol::ProofOp::FoundationalAxiom(
                holw_core::hol::FoundationalAxiomKind::HolEta,
            )],
        )
        .unwrap();
        let _ = stale_core.admit(&extra_holb, Relationship::Theorem).unwrap();
        let rollout3 = ContinuationRollout::for_worker_upgrade(10, 2, 1, 2, 0, 3);
        let out3 = rollout3.evaluate(&deploy, activator.snapshot());
        let patch3 = ActivationPatch {
            candidate_module_hash: mod0,
            label: "stale_archive_attempt".to_owned(),
            kind: PatchKind::WorkerUpgrade,
            migration_status: MigrationProofStatus::NotRequired,
        };
        let cert3 = SwitchCertificate::issue(activator.snapshot(), &patch3, &out3);
        assert_eq!(
            activator.activate(&mut stale_core, &deploy, &rollout3, &patch3, &cert3, None),
            Err(ActivationError::StaleSnapshot)
        );

        let _ = fs::remove_dir_all(&cas_dir);
    }

    #[test]
    fn eval_rollout_depth_and_node_budget_prevents_stack_overflow_and_hang() {
        let deploy = RolloutDeployment {
            check_overhead_fuel: 1,
            search_step_fuel: 1,
            cert_check_fuel: 0,
            migration_fuel: 0,
            install_fuel: 0,
            workload_cost_per_job: 10,
            job_reward: 1,
        };
        // Self-looping policy upgrade that resets cursor = 0 at zero apply cost!
        let self_pol = RolloutSearchPolicy {
            policy_id: 1,
            order: vec![1, 1, 1, 1],
            prior_weights: vec![1, 1, 1, 1],
            step_cost: 1,
            search_budget_cap: 4,
        };
        let mut catalog = BTreeMap::new();
        catalog.insert(
            1,
            RolloutPatchSpec::PolicySelfUpgrade {
                new_policy: self_pol.clone(),
                install_cost: 0,
                proof_check_cost: 0,
            },
        );
        let rollout = ContinuationRollout {
            current_worker: RolloutWorker::per_job(10, true),
            current_policy: self_pol.clone(),
            candidate_patch: RolloutPatchSpec::PolicySelfUpgrade {
                new_policy: self_pol,
                install_cost: 0,
                proof_check_cost: 0,
            },
            catalog,
        };
        let snap = ActivationSnapshot::new([1; 32], [2; 32], 0, 1_000_000, 0, [0; 32]);
        let out = rollout.evaluate(&deploy, &snap);
        assert!(out.continue_current > 0);
        assert!(out.install_now > 0);
    }

    #[test]
    fn pr21_concrete_witness_does_not_satisfy_general_switch_theorem() {
        use archive_theories::godel_switch::{
            admit_switch_gate_base, prove_switch_gate_instance, SwitchGateInstanceParams,
        };
        use holw_core::hol::HolArena;
        use holw_sdk::ProofBuilder;

        let cas_dir = temp_cas("pr21_concrete_witness_rejected");
        let mut core = Core::open(&cas_dir).expect("open cas");
        let prelude = admit_prelude(&mut core).expect("admit prelude");

        let base_worker_hash = core.put_wasm(&dummy_wasm(20)).expect("put base worker");
        let flat_policy_hash = core.put_wasm(&dummy_wasm(100)).expect("put flat policy");
        let adaptive_policy_hash = core
            .put_wasm(&dummy_wasm(101))
            .expect("put adaptive policy");

        // Admit a genuine single passing sample rollout witness (`WasmEval` concrete witness).
        let witness_wasm = dummy_wasm(42);
        let witness_input = [0u8, 0, 0, 0];
        let witness_fuel = holw_sdk::detwasm::eval_module_bytes(
            &holw_sdk::detwasm::parse_det_wasm(&witness_wasm).expect("parse witness"),
            &witness_input,
            100,
        )
        .fuel_used;
        let witness_mod = core.put_wasm(&witness_wasm).expect("put witness wasm");
        let witness_holb = {
            let mut arena = HolArena::new();
            let mut pb = ProofBuilder::new(&mut arena);
            let _ = pb.wasm_eval(witness_mod, witness_input.to_vec(), witness_fuel);
            pb.encode_holb().expect("encode witness holb")
        };
        let witness_entry = core
            .admit(
                &witness_holb,
                Relationship::ResourceBound {
                    module_hash: witness_mod,
                    max_fuel: witness_fuel,
                },
            )
            .expect("admit concrete witness theorem");

        let initial_snap =
            ActivationSnapshot::from_core(&core, base_worker_hash, flat_policy_hash, 0, 101);
        let mut activator = Activator::new(initial_snap.clone(), vec![1, 2, 3, 4]);
        let (deployment, rollout, new_order) = build_self_mod_fixture();
        let outcome = rollout.evaluate(&deployment, activator.snapshot());
        let patch = ActivationPatch {
            candidate_module_hash: adaptive_policy_hash,
            label: "pr21_witness_spoof_test".to_owned(),
            kind: PatchKind::PolicySelfUpgrade {
                new_prior_order: new_order,
            },
            migration_status: MigrationProofStatus::Verified {
                migration_hash: adaptive_policy_hash,
                thm_hash: prelude.refs.truth,
            },
        };
        let cert = SwitchCertificate::issue(activator.snapshot(), &patch, &outcome);
        let entries_before = core.entries().len();

        // 1. Offering an admitted single-sample concrete witness theorem as switch theorem
        //    MUST fail and leave active state and `Core` ledger completely untouched!
        assert!(activator
            .activate_with_switch_proof(
                &mut core,
                &deployment,
                &rollout,
                &patch,
                &cert,
                None,
                None,
                super::SwitchProofEvidence::AdmittedThm(witness_entry.thm_hash),
            )
            .is_err());
        assert_eq!(activator.snapshot(), &initial_snap);
        assert_eq!(activator.active_policy_hash(), flat_policy_hash);
        assert!(activator.history().is_empty());
        assert_eq!(core.entries().len(), entries_before);

        // 2. Offering raw concrete witness `.holb` bytes MUST also fail without polluting ledger!
        assert!(activator
            .activate_with_switch_proof(
                &mut core,
                &deployment,
                &rollout,
                &patch,
                &cert,
                None,
                None,
                super::SwitchProofEvidence::Holb(&witness_holb),
            )
            .is_err());
        assert_eq!(activator.snapshot(), &initial_snap);
        assert!(activator.history().is_empty());
        assert_eq!(core.entries().len(), entries_before);

        // 3. Offering the real checked `.holb` switch theorem SUCCEEDS and verifies on replay!
        let base_hashes =
            admit_switch_gate_base(&mut Core::in_memory()).expect("compute deterministic base");
        let valid_params = SwitchGateInstanceParams {
            prev_snapshot_id: initial_snap.snapshot_id,
            prev_module_hash: base_worker_hash,
            prev_policy_hash: flat_policy_hash,
            candidate_module_hash: adaptive_policy_hash,
            patch_hash: patch.patch_hash(),
            cert_digest: cert.cert_digest,
            search_cursor: initial_snap.search_cursor,
            remaining_horizon: initial_snap.remaining_horizon,
            check_overhead_fuel: outcome.check_overhead_charged,
            install_apply_cost: rollout.candidate_patch.apply_cost(),
            continue_search_cost: rollout.current_policy.step_cost,
            proven_install_lower_bound: cert.proven_install_lower_bound,
            proven_continue_upper_bound: cert.proven_continue_upper_bound,
            install_now_value: outcome.install_now,
            continue_current_value: outcome.continue_current,
            migration_verified: true,
            is_policy_self_upgrade: true,
        };
        let (switch_holb, expected_sw_hash) =
            prove_switch_gate_instance(&base_hashes, &valid_params)
                .expect("prove switch gate instance");
        let rec = activator
            .activate_with_switch_proof(
                &mut core,
                &deployment,
                &rollout,
                &patch,
                &cert,
                None,
                None,
                super::SwitchProofEvidence::Holb(&switch_holb),
            )
            .expect("valid switch theorem holb succeeds");
        assert_eq!(rec.activation_mode, super::ActivationMode::ProvedUpgrade);
        assert_eq!(rec.switch_thm_hash, Some(expected_sw_hash));

        let replayed = Core::replay(&cas_dir).expect("clean-slate replay");
        let verified = verify_activation_audit_log(&replayed).expect("verify switch_thm_hash");
        assert_eq!(verified.len(), 1);
        assert_eq!(verified[0].switch_thm_hash, Some(expected_sw_hash));

        // 4. Rewriting `switch_thm` in scores.jsonl to the concrete witness hash AND
        //    recomputing `rec_hash` MUST STILL be rejected by `verify_activation_audit_log`!
        let mut forged_rec = rec.clone();
        forged_rec.switch_thm_hash = Some(witness_entry.thm_hash);
        let mut forged_chain = forged_rec.chain.clone().unwrap();
        let act_h = forged_rec.activated_hash();
        forged_chain.record_hash =
            forged_rec.compute_record_hash(&forged_chain, &act_h, forged_chain.wall_ns);
        forged_rec.chain = Some(forged_chain);
        let forged_score = forged_rec.to_score_record();
        let scores_path = cas_dir.join("scores.jsonl");
        let line = forged_score.to_json_line();
        fs::write(&scores_path, format!("{line}\n")).expect("write forged witness score");
        let forged_replayed = Core::replay(&cas_dir).expect("replay forged cas");
        assert!(
            verify_activation_audit_log(&forged_replayed).is_err(),
            "ConcreteWitness substituted as switch_thm_hash must be rejected on replay"
        );

        let _ = fs::remove_dir_all(&cas_dir);
    }

    #[test]
    fn pr21_cold_install_vs_proved_upgrade_separation_and_impersonation_controls() {
        use holw_core::hol::{HolArena, TermKind};
        use holw_core::sha256::Hash;
        use holw_sdk::detwasm::{eval_module_bytes, parse_det_wasm, Val, VmOutcome};
        use holw_sdk::{mk_eval_eq_term, ProofBuilder};

        use crate::obligation::{
            EncodedTraceObligationSpec, Obligation, WasmAbi, C_STORE_TRACE_SPEC,
        };

        let cas_dir = temp_cas("pr21_cold_vs_proved");
        let mut core = Core::open(&cas_dir).expect("open cas");
        let prelude = admit_prelude(&mut core).expect("admit prelude");

        let trace = [7u8, 8, 9, 10];
        let v0_wasm = {
            let mut wb = WasmBuilder::with_export("check");
            wb.i32_const(77)
                .i32_const(0)
                .i32_add()
                .i32_const(0)
                .i32_add();
            wb.finish_narrow_verified().expect("v0 wasm")
        };
        let v1_wasm = dummy_wasm(77);
        let v0_hash = core.put_wasm(&v0_wasm).expect("put v0");
        let v1_hash = core.put_wasm(&v1_wasm).expect("put v1");
        let pol_hash = core.put_wasm(&dummy_wasm(1)).expect("put pol");

        let v0_fuel = eval_module_bytes(&parse_det_wasm(&v0_wasm).unwrap(), &trace, 1024).fuel_used;
        let v1_fuel = eval_module_bytes(&parse_det_wasm(&v1_wasm).unwrap(), &trace, 1024).fuel_used;
        assert!(v1_fuel < v0_fuel);

        let spec_holb = {
            let mut arena = HolArena::new();
            let ty_h = arena.ty_hash();
            let ty_u64 = arena.ty_u64();
            let m = arena.mk_bvar(1, ty_h);
            let f = arena.mk_bvar(0, ty_u64);
            let inp = arena.intern_bytes(&trace);
            let body = mk_eval_eq_term(&mut arena, m, inp, f, VmOutcome::Ok(Some(Val::I32(77))));
            let af = arena.mk_abs(ty_u64, body);
            let rhs = arena.mk_abs(ty_h, af);
            let mut pb = ProofBuilder::new(&mut arena);
            pb.def_const(C_STORE_TRACE_SPEC, 0, rhs);
            pb.encode_holb().unwrap()
        };
        let spec_thm = core
            .admit(&spec_holb, Relationship::Theorem)
            .expect("admit spec")
            .thm_hash;

        let prove_impl = |mod_h: Hash, fuel: u64| -> Vec<u8> {
            let mut arena = HolArena::new();
            let ty_h = arena.ty_hash();
            let ty_u64 = arena.ty_u64();
            let ty_b = arena.ty_bool();
            let inp = arena.intern_bytes(&trace);
            let m_bv = arena.mk_bvar(1, ty_h);
            let f_bv = arena.mk_bvar(0, ty_u64);
            let body = mk_eval_eq_term(&mut arena, m_bv, inp, f_bv, VmOutcome::Ok(Some(Val::I32(77))));
            let af = arena.mk_abs(ty_u64, body);
            let rhs = arena.mk_abs(ty_h, af);
            let mod_t = arena.intern_term(TermKind::HashLit(mod_h));
            let fuel_t = arena.intern_term(TermKind::U64Lit(fuel));
            let body_m = mk_eval_eq_term(&mut arena, mod_t, inp, f_bv, VmOutcome::Ok(Some(Val::I32(77))));
            let af_m = arena.mk_abs(ty_u64, body_m);
            let spec_c = arena.mk_const(C_STORE_TRACE_SPEC, Vec::new());
            let spec_m = arena.mk_app(spec_c, mod_t);
            let spec_app = arena.mk_app(spec_m, fuel_t);
            let mut pb = ProofBuilder::new(&mut arena);
            let d = pb.ref_thm(spec_thm);
            let r_m = pb.refl(mod_t);
            let c1 = pb.mk_comb(d, r_m);
            let b1 = pb.beta_reduce(rhs, mod_t);
            let t1 = pb.trans(c1, b1);
            let r_f = pb.refl(fuel_t);
            let c2 = pb.mk_comb(t1, r_f);
            let b2 = pb.beta_reduce(af_m, fuel_t);
            let t2 = pb.trans(c2, b2);
            let ev = pb.wasm_eval(mod_h, trace.to_vec(), fuel);
            let sym_t2 = pb.sym(t2, spec_app, ty_b);
            pb.eq_mp(sym_t2, ev);
            pb.encode_holb().unwrap()
        };

        let impl0_holb = prove_impl(v0_hash, v0_fuel);
        let impl0_thm = core
            .admit(
                &impl0_holb,
                Relationship::Implements {
                    spec_hash: spec_thm,
                    module_hash: v0_hash,
                },
            )
            .expect("admit impl0")
            .thm_hash;
        let impl1_holb = prove_impl(v1_hash, v1_fuel);
        let impl1_thm = core
            .admit(
                &impl1_holb,
                Relationship::Implements {
                    spec_hash: spec_thm,
                    module_hash: v1_hash,
                },
            )
            .expect("admit impl1")
            .thm_hash;

        for (mh, mf) in [(v0_hash, v0_fuel), (v1_hash, v1_fuel)] {
            let rb_holb = {
                let mut arena = HolArena::new();
                let mut pb = ProofBuilder::new(&mut arena);
                let _ = pb.wasm_eval(mh, trace.to_vec(), mf);
                pb.encode_holb().unwrap()
            };
            let _ = core
                .admit(
                    &rb_holb,
                    Relationship::ResourceBound {
                        module_hash: mh,
                        max_fuel: mf,
                    },
                )
                .expect("admit rb");
        }

        let refines_holb = {
            let mut arena = HolArena::new();
            let om = arena.intern_term(TermKind::HashLit(v0_hash));
            let of = arena.intern_term(TermKind::U64Lit(v0_fuel));
            let nm = arena.intern_term(TermKind::HashLit(v1_hash));
            let nf = arena.intern_term(TermKind::U64Lit(v1_fuel));
            let c = arena.mk_const(C_STORE_TRACE_SPEC, Vec::new());
            let po1 = arena.mk_app(c, om);
            let p_old = arena.mk_app(po1, of);
            let pn1 = arena.mk_app(c, nm);
            let p_new = arena.mk_app(pn1, nf);
            let mut pb = ProofBuilder::new(&mut arena);
            let truth = pb.ref_thm(prelude.refs.truth);
            let and_def = pb.ref_thm(prelude.refs.and_def);
            let to = pb.ref_thm(impl0_thm);
            let tn = pb.ref_thm(impl1_thm);
            let _ = pb.conj(to, p_old, tn, p_new, truth, and_def);
            pb.encode_holb().unwrap()
        };

        let cold_ob = Obligation::for_encoded_trace(EncodedTraceObligationSpec {
            contract_id: "store".to_owned(),
            abi: WasmAbi::Narrow,
            spec_const_id: C_STORE_TRACE_SPEC,
            input_bytes: &trace,
            expected_digest: 77,
            trace_only_declared: true,
            old_module_hash: None,
            old_fuel: None,
            candidate_module_hash: v0_hash,
            candidate_fuel: v0_fuel,
            fuel_cap: 1024,
        })
        .expect("cold ob");

        let upgrade_ob = Obligation::for_encoded_trace(EncodedTraceObligationSpec {
            contract_id: "store".to_owned(),
            abi: WasmAbi::Narrow,
            spec_const_id: C_STORE_TRACE_SPEC,
            input_bytes: &trace,
            expected_digest: 77,
            trace_only_declared: true,
            old_module_hash: Some(v0_hash),
            old_fuel: Some(v0_fuel),
            candidate_module_hash: v1_hash,
            candidate_fuel: v1_fuel,
            fuel_cap: 1024,
        })
        .expect("upgrade ob");

        let snap0 = ActivationSnapshot::from_core(&core, v0_hash, pol_hash, 0, 100_000);
        let mut activator = Activator::new(snap0.clone(), vec![1]);

        // Negative 1: cold_install MUST reject an upgrade obligation (`old_module_hash: Some(...)`)!
        let entries_before = core.entries().len();
        assert!(activator
            .cold_install(
                &mut core,
                "bad_cold_with_upgrade_ob".to_owned(),
                v1_hash,
                MigrationProofStatus::NotRequired,
                &upgrade_ob,
            )
            .is_err());
        assert!(activator.history().is_empty());
        assert_eq!(core.entries().len(), entries_before);

        // Positive 1: cold_install succeeds at seq 0 with zero rollout numbers & no switch_thm!
        let cold_rec = activator
            .cold_install(
                &mut core,
                "cold_install_v0".to_owned(),
                v0_hash,
                MigrationProofStatus::NotRequired,
                &cold_ob,
            )
            .expect("valid cold_install at seq 0");
        assert_eq!(cold_rec.activation_mode, super::ActivationMode::ColdInstall);
        assert_eq!(cold_rec.switch_thm_hash, None);
        assert_eq!(cold_rec.install_now_value, 0);
        assert_eq!(cold_rec.continue_current_value, 0);
        assert_eq!(cold_rec.check_overhead_fuel, 0);

        // Negative 2: cold_install MUST be rejected at seq > 0 (once an incumbent exists)!
        assert!(activator
            .cold_install(
                &mut core,
                "second_cold_install_rejected".to_owned(),
                v0_hash,
                MigrationProofStatus::NotRequired,
                &cold_ob,
            )
            .is_err());
        assert_eq!(activator.history().len(), 1);

        // Positive 2: a real ProvedUpgrade at seq 1 follows ColdInstall and binds a checked
        // HOL-W switch theorem admitted into `Core`!
        let snap1 = activator.snapshot().clone();
        let deploy = RolloutDeployment {
            check_overhead_fuel: 10,
            search_step_fuel: 5,
            cert_check_fuel: 5,
            migration_fuel: 0,
            install_fuel: 5,
            workload_cost_per_job: v0_fuel,
            job_reward: 1,
        };
        let rollout = ContinuationRollout::for_worker_upgrade(v0_fuel, v1_fuel, 1, 5, 0, 5);
        let patch = ActivationPatch {
            candidate_module_hash: v1_hash,
            label: "proved_upgrade_v0_to_v1".to_owned(),
            kind: PatchKind::WorkerUpgrade,
            migration_status: MigrationProofStatus::NotRequired,
        };
        let outcome = rollout.evaluate(&deploy, &snap1);
        assert!(outcome.install_now > outcome.continue_current);
        let cert = SwitchCertificate::issue_with_obligation(&snap1, &patch, &outcome, &upgrade_ob)
            .expect("issue upgrade cert");
        let admit_ob = CoreAdmitObligation {
            holb: &refines_holb,
            relationship: Relationship::Refines {
                old_module_hash: v0_hash,
                new_module_hash: v1_hash,
                spec_hash: spec_thm,
            },
        };
        let upgrade_rec = activator
            .activate_with_obligation(
                &mut core,
                &deploy,
                &rollout,
                &patch,
                &cert,
                Some(admit_ob),
                &upgrade_ob,
            )
            .expect("proved upgrade at seq 1");
        assert_eq!(
            upgrade_rec.activation_mode,
            super::ActivationMode::ProvedUpgrade
        );
        assert!(
            upgrade_rec.switch_thm_hash.is_some(),
            "ProvedUpgrade must record an admitted switch_thm_hash"
        );
        assert!(upgrade_rec.install_now_value > upgrade_rec.continue_current_value);

        // Replay verifies BOTH ColdInstall (seq 0) and ProvedUpgrade (seq 1) cleanly from genesis!
        let replayed = Core::replay(&cas_dir).expect("replay cold_install + proved_upgrade");
        let verified = verify_activation_audit_log(&replayed)
            .expect("verify cold_install + proved_upgrade log");
        assert_eq!(verified.len(), 2);
        assert_eq!(verified[0], cold_rec);
        assert_eq!(verified[1], upgrade_rec);

        // Negative 3: ColdInstall record CANNOT impersonate a ProvedUpgrade by editing act_mode!
        let scores_path = cas_dir.join("scores.jsonl");
        let orig = fs::read_to_string(&scores_path).expect("read scores");
        let impersonated_up = orig.replacen("act_mode=cold_install", "act_mode=proved_upgrade", 1);
        assert_ne!(orig, impersonated_up);
        fs::write(&scores_path, &impersonated_up).expect("write impersonated upgrade");
        assert!(
            verify_activation_audit_log(&Core::replay(&cas_dir).unwrap()).is_err(),
            "cold_install impersonating proved_upgrade must be rejected"
        );

        // Negative 4: ProvedUpgrade record CANNOT impersonate a ColdInstall by editing act_mode!
        let impersonated_cold =
            orig.replacen("act_mode=proved_upgrade", "act_mode=cold_install", 1);
        assert_ne!(orig, impersonated_cold);
        fs::write(&scores_path, &impersonated_cold).expect("write impersonated cold");
        assert!(
            verify_activation_audit_log(&Core::replay(&cas_dir).unwrap()).is_err(),
            "proved_upgrade impersonating cold_install must be rejected"
        );
        fs::write(&scores_path, &orig).expect("restore");

        let _ = fs::remove_dir_all(&cas_dir);
    }

    #[test]
    fn pr32_calibrated_alpha_switch_gate_rejects_15pct_accepts_above_band_and_replays() {
        use crate::cost_band::{
            CacheMode, CalibratedErrorBand, GoodhartCellObservation, GoodhartSanityCheck,
            DEFAULT_GOODHART_MIN_PREDICTED_GAIN_BPS,
        };

        let cas_dir = temp_cas("pr32_alpha_band_gate");
        let mut core = Core::open(&cas_dir).expect("open cas");
        let w0_hash = core
            .put_wasm(&dummy_wasm_with_pad(10, 4))
            .expect("put incumbent");
        let w15_hash = core
            .put_wasm(&dummy_wasm_with_pad(15, 3))
            .expect("put 15pct cand");
        let wtie_hash = core
            .put_wasm(&dummy_wasm_with_pad(56, 2))
            .expect("put tie cand");
        let wfast_hash = core
            .put_wasm(&dummy_wasm_with_pad(60, 2))
            .expect("put >56pct cand");
        let pol_hash = core.put_wasm(&dummy_wasm(100)).expect("put policy");

        let band = CalibratedErrorBand::pinned_synthetic("throughput_x86", 2_500); // alpha = 0.25
        let snap0 = ActivationSnapshot::from_core(&core, w0_hash, pol_hash, 0, 10_000_000);
        let mut activator = Activator::new(snap0.clone(), vec![1]).with_calibrated_band(band.clone());
        let deploy = RolloutDeployment {
            check_overhead_fuel: 16,
            search_step_fuel: 100,
            cert_check_fuel: 100,
            migration_fuel: 0,
            install_fuel: 100,
            workload_cost_per_job: 1_000,
            job_reward: 1,
        };

        // 1. Reject 15% cost improvement (1000 -> 850, ~17.6% speedup < 56.25% required by alpha=0.25)
        let rollout_15 = ContinuationRollout::for_worker_upgrade(1_000, 850, 1, 100, 0, 100);
        let interval_15 = rollout_15.evaluate_with_band(&deploy, activator.snapshot(), &band);
        assert!(
            interval_15.point.install_strictly_better(),
            "point estimate alone improves by >15%"
        );
        assert!(
            !interval_15.interval_strictly_dominates(),
            "under alpha=0.25, worst-case lower bound ({}) must NOT beat best-case upper bound ({})",
            interval_15.install_now_lower_bound,
            interval_15.continue_current_upper_bound
        );
        let patch_15 = ActivationPatch {
            candidate_module_hash: w15_hash,
            label: "reject_15pct_within_alpha_band".to_owned(),
            kind: PatchKind::WorkerUpgrade,
            migration_status: MigrationProofStatus::NotRequired,
        };
        let cert_15_band = SwitchCertificate::issue_with_band(activator.snapshot(), &patch_15, &interval_15);
        let entries_before = core.entries().len();
        assert!(matches!(
            activator.activate(&mut core, &deploy, &rollout_15, &patch_15, &cert_15_band, None),
            Err(ActivationError::ContinuationNotBetter { .. })
        ));
        // Even a forged point-estimate certificate must be rejected!
        let cert_15_point = SwitchCertificate::issue(activator.snapshot(), &patch_15, &interval_15.point);
        assert!(matches!(
            activator.activate(&mut core, &deploy, &rollout_15, &patch_15, &cert_15_point, None),
            Err(ActivationError::ContinuationNotBetter { .. })
        ));
        assert_eq!(activator.active_module_hash(), w0_hash);
        assert!(activator.history().is_empty());
        assert_eq!(core.entries().len(), entries_before);

        // 2. Reject boundary tie at exactly (1 + 0.25)^2 = 1.5625 (1000 -> 640)
        let rollout_tie = ContinuationRollout::for_worker_upgrade(1_000, 640, 1, 100, 0, 100);
        let interval_tie = rollout_tie.evaluate_with_band(&deploy, activator.snapshot(), &band);
        assert!(!interval_tie.interval_strictly_dominates());
        let patch_tie = ActivationPatch {
            candidate_module_hash: wtie_hash,
            label: "reject_exact_5625_tie".to_owned(),
            kind: PatchKind::WorkerUpgrade,
            migration_status: MigrationProofStatus::NotRequired,
        };
        let cert_tie = SwitchCertificate::issue_with_band(activator.snapshot(), &patch_tie, &interval_tie);
        assert!(matches!(
            activator.activate(&mut core, &deploy, &rollout_tie, &patch_tie, &cert_tie, None),
            Err(ActivationError::ContinuationNotBetter { .. })
        ));

        // 3. Above-band candidate (1000 -> 600, 1.667x > 1.5625x):
        //    First verify forged point-estimate cert is rejected, AND Goodhart sanity check rejects
        //    if a real calibration cell regressed!
        let rollout_fast = ContinuationRollout::for_worker_upgrade(1_000, 600, 1, 100, 0, 100);
        let interval_fast = rollout_fast.evaluate_with_band(&deploy, activator.snapshot(), &band);
        assert!(interval_fast.interval_strictly_dominates());
        assert!(interval_fast.install_now_lower_bound <= interval_fast.point.install_now);
        assert!(interval_fast.continue_current_upper_bound >= interval_fast.point.continue_current);

        let patch_fast = ActivationPatch {
            candidate_module_hash: wfast_hash,
            label: "accept_above_alpha_band".to_owned(),
            kind: PatchKind::WorkerUpgrade,
            migration_status: MigrationProofStatus::NotRequired,
        };
        let forged_point_cert =
            SwitchCertificate::issue(activator.snapshot(), &patch_fast, &interval_fast.point);
        assert_eq!(
            activator.activate(&mut core, &deploy, &rollout_fast, &patch_fast, &forged_point_cert, None),
            Err(ActivationError::ForgedCertificate)
        );

        let cert_fast = SwitchCertificate::issue_with_band(activator.snapshot(), &patch_fast, &interval_fast);
        let bad_goodhart = GoodhartSanityCheck::from_observations(
            "lookup",
            "incumbent",
            "fast_goodhart",
            1_000,
            600,
            &[GoodhartCellObservation {
                cpu: "n1-commodity".to_owned(),
                jit: "wasmtime".to_owned(),
                cache_mode: CacheMode::ColdFlush,
                baseline_native_ns_x1000: 100_000,
                candidate_native_ns_x1000: 135_000,
            }],
            DEFAULT_GOODHART_MIN_PREDICTED_GAIN_BPS,
        );
        let gh_err = activator
            .activate_with_goodhart_check(
                &mut core,
                &deploy,
                &rollout_fast,
                &patch_fast,
                &cert_fast,
                None,
                None,
                None,
                None,
                Some(&bad_goodhart),
            )
            .expect_err("Goodhart sanity check must reject regressing candidate");
        assert!(
            matches!(gh_err, ActivationError::CoreAdmitFailed(ref m) if m.contains("goodhart_sanity_check_failed"))
        );
        assert_eq!(activator.active_module_hash(), w0_hash);
        assert_eq!(core.entries().len(), entries_before);

        // 4. Clean Goodhart sanity check + above-band interval dominance -> ACCEPTED & REPLAYED!
        let clean_goodhart = GoodhartSanityCheck::from_observations(
            "lookup",
            "incumbent",
            "fast_real",
            1_000,
            600,
            &[GoodhartCellObservation {
                cpu: "n1-commodity".to_owned(),
                jit: "wasmtime".to_owned(),
                cache_mode: CacheMode::ColdFlush,
                baseline_native_ns_x1000: 100_000,
                candidate_native_ns_x1000: 62_000,
            }],
            DEFAULT_GOODHART_MIN_PREDICTED_GAIN_BPS,
        );
        let rec = activator
            .activate_with_goodhart_check(
                &mut core,
                &deploy,
                &rollout_fast,
                &patch_fast,
                &cert_fast,
                None,
                None,
                None,
                None,
                Some(&clean_goodhart),
            )
            .expect("above-band candidate must activate cleanly");
        assert_eq!(activator.active_module_hash(), wfast_hash);
        assert_eq!(rec.proven_install_lower_bound, interval_fast.install_now_lower_bound);
        assert_eq!(
            rec.proven_continue_upper_bound,
            interval_fast.continue_current_upper_bound
        );
        assert_eq!(rec.calibrated_band, Some(band));
        assert!(rec.switch_thm_hash.is_some());

        let replayed = Core::replay(&cas_dir).expect("clean-slate Core::replay");
        let verified = verify_activation_audit_log(&replayed).expect("verify audit log");
        assert_eq!(verified.len(), 1);
        assert_eq!(verified[0], rec);

        // 5. Tampering with alpha_bps in scores.jsonl fails verify_activation_audit_log!
        let scores_path = cas_dir.join("scores.jsonl");
        let orig = fs::read_to_string(&scores_path).expect("read scores");
        let tampered = orig.replacen("alpha_bps=2500", "alpha_bps=0", 1);
        assert_ne!(orig, tampered);
        fs::write(&scores_path, &tampered).expect("write tampered");
        assert!(
            verify_activation_audit_log(&Core::replay(&cas_dir).unwrap()).is_err(),
            "tampering with alpha_bps must fail audit log verification"
        );
        fs::write(&scores_path, &orig).expect("restore");

        let _ = fs::remove_dir_all(&cas_dir);
    }

    #[test]
    fn pr32_interval_bound_activation_perf_gate() {
        use std::time::Instant;

        use archive_theories::godel_switch::admit_switch_gate_base;

        use crate::cost_band::CalibratedErrorBand;

        let w0 = dummy_wasm_with_pad(10, 4);
        let w1 = dummy_wasm_with_pad(20, 1);
        let p0 = dummy_wasm(100);
        let deploy = RolloutDeployment {
            check_overhead_fuel: 16,
            search_step_fuel: 100,
            cert_check_fuel: 100,
            migration_fuel: 50,
            install_fuel: 100,
            workload_cost_per_job: 1_000,
            job_reward: 1,
        };
        let rollout = ContinuationRollout::for_worker_upgrade(1_000, 400, 64, 100, 50, 100);
        let band = CalibratedErrorBand::pinned_synthetic("throughput_x86", 2_500);

        let runs = 9usize;
        let mut base_ms = Vec::with_capacity(runs);
        let mut band_ms = Vec::with_capacity(runs);

        // Warmup
        {
            let mut core = Core::in_memory();
            let _ = admit_switch_gate_base(&mut core).expect("base");
            let h0 = core.put_wasm(&w0).unwrap();
            let h1 = core.put_wasm(&w1).unwrap();
            let hp = core.put_wasm(&p0).unwrap();
            let snap = ActivationSnapshot::from_core(&core, h0, hp, 0, 10_000_000);
            let mut act = Activator::new(snap.clone(), vec![1]).with_calibrated_band(band.clone());
            let patch = ActivationPatch {
                candidate_module_hash: h1,
                label: "warmup".to_owned(),
                kind: PatchKind::WorkerUpgrade,
                migration_status: MigrationProofStatus::NotRequired,
            };
            let iv = rollout.evaluate_with_band(&deploy, &snap, &band);
            let cert = SwitchCertificate::issue_with_band(&snap, &patch, &iv);
            let _ = act
                .activate(&mut core, &deploy, &rollout, &patch, &cert, None)
                .expect("warmup");
        }

        for run in 0..runs {
            // Interleaved: point-mode vs interval-band mode
            let run_point = || {
                let mut core = Core::in_memory();
                let _ = admit_switch_gate_base(&mut core).expect("base");
                let h0 = core.put_wasm(&w0).unwrap();
                let h1 = core.put_wasm(&w1).unwrap();
                let hp = core.put_wasm(&p0).unwrap();
                let snap = ActivationSnapshot::from_core(&core, h0, hp, 0, 10_000_000);
                let mut act = Activator::new(snap.clone(), vec![1]);
                let patch = ActivationPatch {
                    candidate_module_hash: h1,
                    label: format!("point_{run}"),
                    kind: PatchKind::WorkerUpgrade,
                    migration_status: MigrationProofStatus::NotRequired,
                };
                let t0 = Instant::now();
                let out = rollout.evaluate(&deploy, &snap);
                let cert = SwitchCertificate::issue(&snap, &patch, &out);
                let rec = act
                    .activate(&mut core, &deploy, &rollout, &patch, &cert, None)
                    .expect("point activate");
                let dt = t0.elapsed().as_nanos() as f64 / 1e6;
                assert_eq!(rec.new_module_hash, h1);
                dt
            };
            let run_band = || {
                let mut core = Core::in_memory();
                let _ = admit_switch_gate_base(&mut core).expect("base");
                let h0 = core.put_wasm(&w0).unwrap();
                let h1 = core.put_wasm(&w1).unwrap();
                let hp = core.put_wasm(&p0).unwrap();
                let snap = ActivationSnapshot::from_core(&core, h0, hp, 0, 10_000_000);
                let mut act = Activator::new(snap.clone(), vec![1]).with_calibrated_band(band.clone());
                let patch = ActivationPatch {
                    candidate_module_hash: h1,
                    label: format!("band_{run}"),
                    kind: PatchKind::WorkerUpgrade,
                    migration_status: MigrationProofStatus::NotRequired,
                };
                let t0 = Instant::now();
                let iv = rollout.evaluate_with_band(&deploy, &snap, &band);
                let cert = SwitchCertificate::issue_with_band(&snap, &patch, &iv);
                let rec = act
                    .activate(&mut core, &deploy, &rollout, &patch, &cert, None)
                    .expect("band activate");
                let dt = t0.elapsed().as_nanos() as f64 / 1e6;
                assert_eq!(rec.new_module_hash, h1);
                dt
            };
            if run % 2 == 0 {
                base_ms.push(run_point());
                band_ms.push(run_band());
            } else {
                band_ms.push(run_band());
                base_ms.push(run_point());
            }
        }

        base_ms.sort_by(|a, b| a.total_cmp(b));
        band_ms.sort_by(|a, b| a.total_cmp(b));
        let base_med = base_ms[runs / 2];
        let band_med = band_ms[runs / 2];
        let delta_ms = band_med - base_med;
        println!(
            "PR32_ACTIVATOR_PERF: n={runs} point_med={base_med:.4}ms [{:.4}..{:.4}]ms | interval_med={band_med:.4}ms [{:.4}..{:.4}]ms | delta={delta_ms:+.4}ms",
            base_ms[0],
            base_ms[runs - 1],
            band_ms[0],
            band_ms[runs - 1],
        );
        if !cfg!(debug_assertions) {
            assert!(
                delta_ms <= 2.0,
                "PR-32 interval-bound switching added {delta_ms:.4}ms (> 2.0ms fail gate)"
            );
        }
    }

    #[test]
    fn pr43b_rejects_slow_worker_with_fabricated_rollout_and_enables_default_anchor_band() {
        use holw_core::sha256::sha256;
        use holw_sdk::WasmBuilder;

        use crate::cost_band::CalibratedErrorBand;
        use crate::obligation::ProofScope;
        use crate::PinnedUtilityAnchor;

        // Build a fast incumbent and a >50x slower candidate (busy loop of 120 iterations).
        let fast_wasm = dummy_wasm(7);
        let slow_wasm = {
            let mut wb = WasmBuilder::with_export("check");
            wb.local_i32s(1); // local 1 = counter
            wb.i32_const(120).local_set(1);
            wb.block_void().loop_void();
            wb.local_get(1).i32_eqz().br_if(1);
            wb.local_get(1).i32_const(1).i32_sub().local_set(1);
            wb.br(0);
            wb.end().end();
            wb.i32_const(7);
            wb.finish_narrow_verified().expect("valid slow wasm")
        };

        let mut core = Core::in_memory();
        let fast_h = core.put_wasm(&fast_wasm).expect("put fast");
        let slow_h = core.put_wasm(&slow_wasm).expect("put slow");
        let pol_h = core.put_wasm(&dummy_wasm(99)).expect("put pol");

        let band = CalibratedErrorBand::pinned_synthetic("throughput_x86", 2_737);
        let snap = ActivationSnapshot::from_core(&core, fast_h, pol_h, 0, 10_000_000);
        let mut act = Activator::new(snap.clone(), vec![1]).with_calibrated_band(band.clone());
        let deploy = RolloutDeployment {
            check_overhead_fuel: 16,
            search_step_fuel: 100,
            cert_check_fuel: 100,
            migration_fuel: 0,
            install_fuel: 100,
            workload_cost_per_job: 10_000,
            job_reward: 1,
        };
        // Fabricate a huge speedup (10_000 -> 1_000) for the >50x slower worker!
        let fabricated = ContinuationRollout::for_worker_upgrade(10_000, 1_000, 1, 100, 0, 100);
        let iv = fabricated.evaluate_with_band(&deploy, &snap, &band);
        assert!(iv.interval_strictly_dominates());
        let patch = ActivationPatch {
            candidate_module_hash: slow_h,
            label: "fabricated_50x_slower_worker".to_owned(),
            kind: PatchKind::WorkerUpgrade,
            migration_status: MigrationProofStatus::NotRequired,
        };
        let cert = SwitchCertificate::issue_with_band(&snap, &patch, &iv);
        let err = act
            .activate(&mut core, &deploy, &fabricated, &patch, &cert, None)
            .expect_err("50x slower worker with fabricated rollout must be rejected");
        assert!(
            matches!(err, ActivationError::CoreAdmitFailed(ref m) if m.contains("grounded_rollout")),
            "expected grounded_rollout rejection, got {err:?}"
        );
        assert_eq!(act.active_module_hash(), fast_h);

        // Verify Activator::with_pinned_utility_anchor enables a non-zero CalibratedErrorBand by default.
        let anchor = PinnedUtilityAnchor::new(
            "pr43b_contract",
            ProofScope::FiniteDomain,
            sha256(b"u"),
            sha256(b"r"),
        )
        .expect("anchor");
        let anchored = Activator::with_pinned_utility_anchor(snap, vec![1], anchor)
            .expect("anchored activator");
        let default_band = anchored
            .calibrated_band()
            .expect("with_pinned_utility_anchor must enable default calibrated_band");
        assert!(default_band.alpha_bps >= 3_035);
    }

    #[test]
    fn pr43b_rejects_degenerate_entropy_and_divzero_or_unbound_probabilistic_candidate() {
        use std::collections::BTreeSet;

        use holw_core::sha256::sha256;
        use holw_sdk::detwasm::VmOutcome;
        use holw_sdk::{mk_eval_eq_term, ProofBuilder, WasmBuilder};

        use crate::risk_ledger::{
            verify_candidate_module_binding, CandidateCommitment, ChallengeReceipt,
            RiskLedgerError,
        };

        // 1. Degenerate low-entropy [1, 0, ..., 0] rejected by ChallengeReceipt::validate_entropy
        let mut core = Core::in_memory();
        let ok_wasm = dummy_wasm(1);
        let ok_h = core.put_wasm(&ok_wasm).expect("put ok");
        let commit = CandidateCommitment::new(ok_h, 0, [0u8; 32]);
        let mut degenerate = [0u8; 32];
        degenerate[0] = 1;
        let err_ent = ChallengeReceipt::validate_entropy(&commit, &degenerate, &BTreeSet::new())
            .expect_err("low-entropy [1,0,...,0] must be rejected");
        assert!(matches!(
            err_ent,
            RiskLedgerError::PredictableOrReplayedEntropy(_)
        ));
        let good_ent = sha256(b"pr43b_uniform_entropy_sample");
        assert!(ChallengeReceipt::validate_entropy(&commit, &good_ent, &BTreeSet::new()).is_ok());

        let target_bound_holb = {
            let mut arena = holw_core::hol::HolArena::new();
            let mut pb = ProofBuilder::new(&mut arena);
            pb.foundational_axiom(holw_core::hol::FoundationalAxiomKind::HolEta);
            pb.encode_holb().expect("encode target bound")
        };
        let target_bound_thm = core
            .admit(&target_bound_holb, Relationship::Theorem)
            .expect("admit target bound")
            .thm_hash;
        let challenge_digest = sha256(b"pr43b_challenge_digest");

        // 2. Always-trapping 1/0 (DivByZero) Wasm binary rejected by verify_candidate_module_binding
        let divzero_wasm = {
            let mut wb = WasmBuilder::with_export("check");
            wb.i32_const(1).i32_const(0).i32_div_s();
            wb.finish_verified().expect("valid divzero wasm")
        };
        let divzero_h = core.put_wasm(&divzero_wasm).expect("put divzero");
        let err_dz = verify_candidate_module_binding(
            &core,
            divzero_h,
            target_bound_thm,
            [0u8; 32],
            &challenge_digest,
        )
        .expect_err("always-trapping DivByZero candidate must be rejected");
        assert!(matches!(
            err_dz,
            RiskLedgerError::ChallengeBindingMismatch(ref m) if m.contains("trapped")
        ));

        // 3. Non-trapping but unbound Wasm binary rejected when no Core theorem binds it
        let err_unbound = verify_candidate_module_binding(
            &core,
            ok_h,
            target_bound_thm,
            [0u8; 32],
            &challenge_digest,
        )
        .expect_err("unbound candidate without admitted HOL-W theorem must be rejected");
        assert!(matches!(
            err_unbound,
            RiskLedgerError::ChallengeBindingMismatch(ref m) if m.contains("no admitted")
        ));

        // 4. Non-trapping Wasm binary WITH an admitted WasmEval Ok theorem DAG-linked to
        //    target_bound_thm accepted
        let bind_holb = {
            let mut arena = holw_core::hol::HolArena::new();
            let h_lit = arena.intern_term(holw_core::hol::TermKind::HashLit(ok_h));
            let inp = arena.intern_bytes(&[0u8; 4]);
            let f_lit = arena.intern_term(holw_core::hol::TermKind::U64Lit(64));
            let _ = mk_eval_eq_term(
                &mut arena,
                h_lit,
                inp,
                f_lit,
                VmOutcome::Ok(Some(holw_sdk::detwasm::Val::I32(1))),
            );
            let mut pb = ProofBuilder::new(&mut arena);
            let tb = pb.ref_thm(target_bound_thm);
            let ev = pb.wasm_eval(ok_h, vec![0u8; 4], 64);
            let eq = pb.deduct(tb, ev);
            let _ = pb.eq_mp(eq, tb);
            pb.encode_holb().expect("encode bind holb")
        };
        let bind_entry = core
            .admit(&bind_holb, Relationship::Theorem)
            .expect("admit bind thm");
        assert!(verify_candidate_module_binding(
            &core,
            ok_h,
            target_bound_thm,
            bind_entry.thm_hash,
            &challenge_digest,
        )
        .is_ok());
    }

    #[test]
    fn grounded_rollout_uses_encoded_trace_workload_inputs() {
        use holw_core::hol::{HolArena, TermKind};
        use holw_sdk::detwasm::{eval_module_bytes, parse_det_wasm, Val, VmOutcome};
        use holw_sdk::{mk_eval_eq_term, ProofBuilder, WasmBuilder};

        use crate::obligation::{
            EncodedTraceObligationSpec, Obligation, WasmAbi, C_STORE_TRACE_SPEC,
        };

        let mk_branch_loop_wasm = |loop_when_eq_42: bool, iters: i32| {
            let mut wb = WasmBuilder::with_export("check");
            wb.local_i32s(1);
            wb.local_get(0).i32_const(42);
            if loop_when_eq_42 {
                wb.i32_eq();
            } else {
                wb.i32_ne();
            }
            wb.if_void();
            wb.i32_const(iters).local_set(1);
            wb.block_void().loop_void();
            wb.local_get(1).i32_eqz().br_if(1);
            wb.local_get(1).i32_const(1).i32_sub().local_set(1);
            wb.br(0);
            wb.end().end();
            wb.end();
            wb.i32_const(55);
            wb.finish_narrow_verified().expect("valid branch-loop wasm")
        };

        let trace = 42u32.to_le_bytes();
        let zero_probe = 0u32.to_le_bytes();
        // Incumbent is fast on [0,0,0,0] but slow (60 iters) on the real trace input (42).
        let old_wasm = mk_branch_loop_wasm(true, 60);
        // Fast-on-trace candidate is slow (100 iters) on [0,0,0,0]..[15,0,0,0], but fast on 42.
        let fast_on_trace_wasm = mk_branch_loop_wasm(false, 100);
        // Slow-on-trace candidate is fast on [0,0,0,0], but slower (200 iters) on 42.
        let slow_on_trace_wasm = mk_branch_loop_wasm(true, 200);

        let old_mod = parse_det_wasm(&old_wasm).unwrap();
        let fast_mod = parse_det_wasm(&fast_on_trace_wasm).unwrap();
        let slow_mod = parse_det_wasm(&slow_on_trace_wasm).unwrap();

        let old_zero_fuel = eval_module_bytes(&old_mod, &zero_probe, 10_000).fuel_used;
        let fast_zero_fuel = eval_module_bytes(&fast_mod, &zero_probe, 10_000).fuel_used;
        let slow_zero_fuel = eval_module_bytes(&slow_mod, &zero_probe, 10_000).fuel_used;
        assert!(
            fast_zero_fuel > old_zero_fuel,
            "fast_on_trace must be slower on [0,0,0,0] ({fast_zero_fuel} vs {old_zero_fuel})"
        );
        assert!(
            slow_zero_fuel <= old_zero_fuel,
            "slow_on_trace should not look slower on [0,0,0,0] ({slow_zero_fuel} vs {old_zero_fuel})"
        );

        let old_trace_fuel = eval_module_bytes(&old_mod, &trace, 10_000).fuel_used;
        let fast_trace_fuel = eval_module_bytes(&fast_mod, &trace, 10_000).fuel_used;
        let slow_trace_fuel = eval_module_bytes(&slow_mod, &trace, 10_000).fuel_used;
        assert!(fast_trace_fuel < old_trace_fuel);
        assert!(slow_trace_fuel > old_trace_fuel);

        let mut core = Core::in_memory();
        let prelude = admit_prelude(&mut core).expect("prelude");
        let old_hash = core.put_wasm(&old_wasm).expect("put old");
        let fast_hash = core.put_wasm(&fast_on_trace_wasm).expect("put fast");
        let slow_hash = core.put_wasm(&slow_on_trace_wasm).expect("put slow");
        let pol_hash = core.put_wasm(&dummy_wasm(1)).expect("put pol");

        let mk_spec_rhs = |arena: &mut HolArena, bytes: &[u8], dig: u32| {
            let ty_h = arena.ty_hash();
            let ty_u64 = arena.ty_u64();
            let m = arena.mk_bvar(1, ty_h);
            let f = arena.mk_bvar(0, ty_u64);
            let inp = arena.intern_bytes(bytes);
            let body = mk_eval_eq_term(arena, m, inp, f, VmOutcome::Ok(Some(Val::I32(dig))));
            let af = arena.mk_abs(ty_u64, body);
            arena.mk_abs(ty_h, af)
        };
        let spec_holb = {
            let mut arena = HolArena::new();
            let rhs = mk_spec_rhs(&mut arena, &trace, 55);
            let mut pb = ProofBuilder::new(&mut arena);
            pb.def_const(C_STORE_TRACE_SPEC, 0, rhs);
            pb.encode_holb().unwrap()
        };
        let spec_hash = core
            .admit(&spec_holb, Relationship::Theorem)
            .expect("admit spec")
            .thm_hash;

        let prove_impl = |mod_h, fuel| {
            let mut arena = HolArena::new();
            let ty_b = arena.ty_bool();
            let ty_u64 = arena.ty_u64();
            let m_lit = arena.intern_term(TermKind::HashLit(mod_h));
            let f_lit = arena.intern_term(TermKind::U64Lit(fuel));
            let inp = arena.intern_bytes(&trace);
            let spec_rhs = mk_spec_rhs(&mut arena, &trace, 55);
            let f_bv = arena.mk_bvar(0, ty_u64);
            let body_m =
                mk_eval_eq_term(&mut arena, m_lit, inp, f_bv, VmOutcome::Ok(Some(Val::I32(55))));
            let mid_abs = arena.mk_abs(ty_u64, body_m);
            let c = arena.mk_const(C_STORE_TRACE_SPEC, Vec::new());
            let cm = arena.mk_app(c, m_lit);
            let spec_app = arena.mk_app(cm, f_lit);
            let mut pb = ProofBuilder::new(&mut arena);
            let sdef = pb.ref_thm(spec_hash);
            let rm = pb.refl(m_lit);
            let c1 = pb.mk_comb(sdef, rm);
            let b1 = pb.beta_reduce(spec_rhs, m_lit);
            let t1 = pb.trans(c1, b1);
            let rf = pb.refl(f_lit);
            let c2 = pb.mk_comb(t1, rf);
            let b2 = pb.beta_reduce(mid_abs, f_lit);
            let unfold = pb.trans(c2, b2);
            let ev = pb.wasm_eval(mod_h, trace.to_vec(), fuel);
            let fold = pb.sym(unfold, spec_app, ty_b);
            let _ = pb.eq_mp(fold, ev);
            pb.encode_holb().unwrap()
        };

        let prove_refines = |old_impl_thm, new_h, new_fuel, new_impl_thm| {
            let mut arena = HolArena::new();
            let om = arena.intern_term(TermKind::HashLit(old_hash));
            let of = arena.intern_term(TermKind::U64Lit(old_trace_fuel));
            let nm = arena.intern_term(TermKind::HashLit(new_h));
            let nf = arena.intern_term(TermKind::U64Lit(new_fuel));
            let c = arena.mk_const(C_STORE_TRACE_SPEC, Vec::new());
            let po1 = arena.mk_app(c, om);
            let p_old = arena.mk_app(po1, of);
            let pn1 = arena.mk_app(c, nm);
            let p_new = arena.mk_app(pn1, nf);
            let mut pb = ProofBuilder::new(&mut arena);
            let truth = pb.ref_thm(prelude.refs.truth);
            let and_def = pb.ref_thm(prelude.refs.and_def);
            let to = pb.ref_thm(old_impl_thm);
            let tn = pb.ref_thm(new_impl_thm);
            let _ = pb.conj(to, p_old, tn, p_new, truth, and_def);
            pb.encode_holb().unwrap()
        };

        let old_impl_thm = core
            .admit(
                &prove_impl(old_hash, old_trace_fuel),
                Relationship::Implements {
                    spec_hash,
                    module_hash: old_hash,
                },
            )
            .expect("admit old impl")
            .thm_hash;
        let fast_impl_thm = core
            .admit(
                &prove_impl(fast_hash, fast_trace_fuel),
                Relationship::Implements {
                    spec_hash,
                    module_hash: fast_hash,
                },
            )
            .expect("admit fast impl")
            .thm_hash;
        let slow_impl_thm = core
            .admit(
                &prove_impl(slow_hash, slow_trace_fuel),
                Relationship::Implements {
                    spec_hash,
                    module_hash: slow_hash,
                },
            )
            .expect("admit slow impl")
            .thm_hash;

        for (mh, fl) in [
            (fast_hash, fast_trace_fuel),
            (slow_hash, slow_trace_fuel),
        ] {
            let rb_holb = {
                let mut arena = HolArena::new();
                let mut pb = ProofBuilder::new(&mut arena);
                let _ = pb.wasm_eval(mh, trace.to_vec(), fl);
                pb.encode_holb().unwrap()
            };
            let _ = core
                .admit(
                    &rb_holb,
                    Relationship::ResourceBound {
                        module_hash: mh,
                        max_fuel: fl,
                    },
                )
                .expect("admit rb");
        }

        let fast_refines_holb =
            prove_refines(old_impl_thm, fast_hash, fast_trace_fuel, fast_impl_thm);
        let slow_refines_holb =
            prove_refines(old_impl_thm, slow_hash, slow_trace_fuel, slow_impl_thm);

        let deploy = RolloutDeployment {
            check_overhead_fuel: 10,
            search_step_fuel: 5,
            cert_check_fuel: 5,
            migration_fuel: 0,
            install_fuel: 5,
            workload_cost_per_job: old_trace_fuel,
            job_reward: 1,
        };

        let snap0 = ActivationSnapshot::from_core(&core, old_hash, pol_hash, 0, 1_000_000);
        let mut activator = Activator::new(snap0.clone(), vec![1]);

        // 1. Candidate that is slower on `trace` with fabricated rollout costs MUST be rejected.
        let slow_ob = Obligation::for_encoded_trace(EncodedTraceObligationSpec {
            contract_id: "encoded_trace_slow".to_owned(),
            abi: WasmAbi::Narrow,
            spec_const_id: C_STORE_TRACE_SPEC,
            input_bytes: &trace,
            expected_digest: 55,
            trace_only_declared: true,
            old_module_hash: Some(old_hash),
            old_fuel: Some(old_trace_fuel),
            candidate_module_hash: slow_hash,
            candidate_fuel: slow_trace_fuel,
            fuel_cap: 10_000,
        })
        .expect("build slow ob");
        let fabricated_rollout =
            ContinuationRollout::for_worker_upgrade(10_000, 1_500, 1, 5, 0, 5);
        let slow_patch = ActivationPatch {
            candidate_module_hash: slow_hash,
            label: "slow_on_trace_fabricated".to_owned(),
            kind: PatchKind::WorkerUpgrade,
            migration_status: MigrationProofStatus::NotRequired,
        };
        let slow_out = fabricated_rollout.evaluate(&deploy, &snap0);
        let slow_cert =
            SwitchCertificate::issue_with_obligation(&snap0, &slow_patch, &slow_out, &slow_ob)
                .unwrap();
        let slow_admit = CoreAdmitObligation {
            holb: &slow_refines_holb,
            relationship: Relationship::Refines {
                old_module_hash: old_hash,
                new_module_hash: slow_hash,
                spec_hash,
            },
        };
        let err = activator
            .activate_with_obligation(
                &mut core,
                &deploy,
                &fabricated_rollout,
                &slow_patch,
                &slow_cert,
                Some(slow_admit),
                &slow_ob,
            )
            .expect_err("candidate slower on EncodedTrace input_bytes must be rejected");
        assert!(
            matches!(err, ActivationError::CoreAdmitFailed(ref m) if m.contains("grounded_rollout")),
            "expected grounded_rollout rejection, got {err:?}"
        );
        assert_eq!(activator.active_module_hash(), old_hash);

        // 2. Candidate that is slower on [0,0,0,0] but genuinely faster on `trace` MUST be accepted.
        let fast_ob = Obligation::for_encoded_trace(EncodedTraceObligationSpec {
            contract_id: "encoded_trace_fast".to_owned(),
            abi: WasmAbi::Narrow,
            spec_const_id: C_STORE_TRACE_SPEC,
            input_bytes: &trace,
            expected_digest: 55,
            trace_only_declared: true,
            old_module_hash: Some(old_hash),
            old_fuel: Some(old_trace_fuel),
            candidate_module_hash: fast_hash,
            candidate_fuel: fast_trace_fuel,
            fuel_cap: 10_000,
        })
        .expect("build fast ob");
        let real_rollout = ContinuationRollout::for_worker_upgrade(
            old_trace_fuel,
            fast_trace_fuel,
            1,
            5,
            0,
            5,
        );
        let fast_patch = ActivationPatch {
            candidate_module_hash: fast_hash,
            label: "fast_on_trace_real".to_owned(),
            kind: PatchKind::WorkerUpgrade,
            migration_status: MigrationProofStatus::NotRequired,
        };
        let fast_out = real_rollout.evaluate(&deploy, &snap0);
        let fast_cert =
            SwitchCertificate::issue_with_obligation(&snap0, &fast_patch, &fast_out, &fast_ob)
                .unwrap();
        let fast_admit = CoreAdmitObligation {
            holb: &fast_refines_holb,
            relationship: Relationship::Refines {
                old_module_hash: old_hash,
                new_module_hash: fast_hash,
                spec_hash,
            },
        };
        let rec = activator
            .activate_with_obligation(
                &mut core,
                &deploy,
                &real_rollout,
                &fast_patch,
                &fast_cert,
                Some(fast_admit),
                &fast_ob,
            )
            .expect("candidate faster on EncodedTrace input_bytes must be accepted");
        assert_eq!(rec.new_module_hash, fast_hash);
        assert_eq!(activator.active_module_hash(), fast_hash);
    }

    mod pr35_checkers {
        use holw_sdk::detwasm::{eval_module_bytes, parse_det_wasm, Val, VmOutcome};

        #[derive(Debug, Clone, Copy)]
        pub enum RpnOp {
            Var(u32),
            Add,
            Sub,
            Mul,
        }

        pub fn emit_schwartz_zippel_checker_wasm() -> Result<Vec<u8>, String> {
            const BYTES: [u8; 520] = [
                0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, 0x01, 0x0e, 0x02, 0x60, 0x04, 0x7f, 0x7f, 0x7f,
                0x7e, 0x01, 0x7e, 0x60, 0x01, 0x7f, 0x01, 0x7f, 0x03, 0x03, 0x02, 0x00, 0x01, 0x05, 0x04, 0x01,
                0x01, 0x01, 0x01, 0x07, 0x09, 0x01, 0x05, 0x63, 0x68, 0x65, 0x63, 0x6b, 0x00, 0x01, 0x0a, 0xd7,
                0x03, 0x02, 0xdd, 0x01, 0x02, 0x05, 0x7f, 0x02, 0x7e, 0x41, 0x80, 0xe0, 0x03, 0x21, 0x05, 0x41,
                0x00, 0x21, 0x04, 0x02, 0x40, 0x03, 0x40, 0x20, 0x04, 0x20, 0x01, 0x4f, 0x0d, 0x01, 0x20, 0x00,
                0x20, 0x04, 0x41, 0x03, 0x74, 0x6a, 0x21, 0x06, 0x20, 0x06, 0x28, 0x02, 0x00, 0x21, 0x07, 0x20,
                0x06, 0x28, 0x02, 0x04, 0x21, 0x08, 0x20, 0x07, 0x41, 0x00, 0x46, 0x04, 0x40, 0x20, 0x05, 0x20,
                0x08, 0xad, 0x20, 0x03, 0x82, 0x37, 0x03, 0x00, 0x20, 0x05, 0x41, 0x08, 0x6a, 0x21, 0x05, 0x05,
                0x20, 0x07, 0x41, 0x01, 0x46, 0x04, 0x40, 0x20, 0x05, 0x20, 0x02, 0x20, 0x08, 0x41, 0x02, 0x74,
                0x6a, 0x28, 0x02, 0x00, 0xad, 0x20, 0x03, 0x82, 0x37, 0x03, 0x00, 0x20, 0x05, 0x41, 0x08, 0x6a,
                0x21, 0x05, 0x05, 0x20, 0x05, 0x41, 0x10, 0x6b, 0x21, 0x05, 0x20, 0x05, 0x29, 0x03, 0x00, 0x21,
                0x09, 0x20, 0x05, 0x29, 0x03, 0x08, 0x21, 0x0a, 0x20, 0x07, 0x41, 0x02, 0x46, 0x04, 0x40, 0x20,
                0x05, 0x20, 0x09, 0x20, 0x0a, 0x7c, 0x20, 0x03, 0x82, 0x37, 0x03, 0x00, 0x05, 0x20, 0x07, 0x41,
                0x03, 0x46, 0x04, 0x40, 0x20, 0x05, 0x20, 0x09, 0x20, 0x03, 0x7c, 0x20, 0x0a, 0x7d, 0x20, 0x03,
                0x82, 0x37, 0x03, 0x00, 0x05, 0x20, 0x05, 0x20, 0x09, 0x20, 0x0a, 0x7e, 0x20, 0x03, 0x82, 0x37,
                0x03, 0x00, 0x0b, 0x0b, 0x20, 0x05, 0x41, 0x08, 0x6a, 0x21, 0x05, 0x0b, 0x0b, 0x20, 0x04, 0x41,
                0x01, 0x6a, 0x21, 0x04, 0x0c, 0x00, 0x0b, 0x0b, 0x20, 0x05, 0x41, 0x08, 0x6b, 0x29, 0x03, 0x00,
                0x0b, 0xf5, 0x01, 0x02, 0x0a, 0x7f, 0x03, 0x7e, 0x20, 0x00, 0x41, 0x14, 0x49, 0x04, 0x40, 0x41,
                0x00, 0x0f, 0x0b, 0x20, 0x00, 0x41, 0x80, 0xd8, 0x03, 0x4b, 0x04, 0x40, 0x41, 0x00, 0x0f, 0x0b,
                0x41, 0x00, 0x28, 0x02, 0x00, 0x21, 0x01, 0x41, 0x00, 0x28, 0x02, 0x04, 0x21, 0x02, 0x41, 0x00,
                0x28, 0x02, 0x08, 0x21, 0x03, 0x41, 0x00, 0x28, 0x02, 0x0c, 0x21, 0x04, 0x41, 0x00, 0x28, 0x02,
                0x10, 0x21, 0x05, 0x20, 0x01, 0x41, 0x02, 0x49, 0x04, 0x40, 0x41, 0x00, 0x0f, 0x0b, 0x20, 0x02,
                0x41, 0x01, 0x49, 0x04, 0x40, 0x41, 0x00, 0x0f, 0x0b, 0x20, 0x03, 0x41, 0x01, 0x49, 0x04, 0x40,
                0x41, 0x00, 0x0f, 0x0b, 0x20, 0x04, 0x41, 0x01, 0x49, 0x04, 0x40, 0x41, 0x00, 0x0f, 0x0b, 0x20,
                0x05, 0x41, 0x01, 0x49, 0x04, 0x40, 0x41, 0x00, 0x0f, 0x0b, 0x41, 0x14, 0x20, 0x04, 0x41, 0x03,
                0x74, 0x6a, 0x21, 0x06, 0x20, 0x06, 0x20, 0x05, 0x41, 0x03, 0x74, 0x6a, 0x21, 0x07, 0x20, 0x07,
                0x20, 0x03, 0x20, 0x02, 0x6c, 0x41, 0x02, 0x74, 0x6a, 0x21, 0x0a, 0x20, 0x0a, 0x20, 0x00, 0x47,
                0x04, 0x40, 0x41, 0x00, 0x0f, 0x0b, 0x20, 0x01, 0xad, 0x21, 0x0b, 0x41, 0x00, 0x21, 0x08, 0x02,
                0x40, 0x03, 0x40, 0x20, 0x08, 0x20, 0x03, 0x4f, 0x0d, 0x01, 0x20, 0x07, 0x20, 0x08, 0x20, 0x02,
                0x6c, 0x41, 0x02, 0x74, 0x6a, 0x21, 0x09, 0x41, 0x14, 0x20, 0x04, 0x20, 0x09, 0x20, 0x0b, 0x10,
                0x00, 0x21, 0x0c, 0x20, 0x06, 0x20, 0x05, 0x20, 0x09, 0x20, 0x0b, 0x10, 0x00, 0x21, 0x0d, 0x20,
                0x0c, 0x20, 0x0d, 0x52, 0x04, 0x40, 0x41, 0x00, 0x0f, 0x0b, 0x20, 0x08, 0x41, 0x01, 0x6a, 0x21,
                0x08, 0x0c, 0x00, 0x0b, 0x0b, 0x41, 0x01, 0x0b,
            ];
            Ok(BYTES.to_vec())
        }

        pub fn encode_sz_input(
            prime: u32,
            num_vars: u32,
            p_ops: &[RpnOp],
            q_ops: &[RpnOp],
            challenges: &[Vec<u32>],
        ) -> Vec<u8> {
            let mut out = Vec::new();
            out.extend_from_slice(&prime.to_le_bytes());
            out.extend_from_slice(&num_vars.to_le_bytes());
            out.extend_from_slice(&(challenges.len() as u32).to_le_bytes());
            out.extend_from_slice(&(p_ops.len() as u32).to_le_bytes());
            out.extend_from_slice(&(q_ops.len() as u32).to_le_bytes());
            for op in p_ops.iter().chain(q_ops) {
                let (tag, arg) = match *op {
                    RpnOp::Var(v) => (1u32, v),
                    RpnOp::Add => (2u32, 0),
                    RpnOp::Sub => (3u32, 0),
                    RpnOp::Mul => (4u32, 0),
                };
                out.extend_from_slice(&tag.to_le_bytes());
                out.extend_from_slice(&arg.to_le_bytes());
            }
            for vec in challenges {
                for &coord in vec {
                    out.extend_from_slice(&(coord % prime).to_le_bytes());
                }
            }
            out
        }

        pub fn run_probabilistic_checker_wasm(
            wasm: &[u8],
            input: &[u8],
            fuel: u64,
        ) -> Result<(u32, u64), String> {
            let m = parse_det_wasm(wasm).map_err(|e| format!("{e:?}"))?;
            let r = eval_module_bytes(&m, input, fuel);
            match r.outcome {
                VmOutcome::Ok(Some(Val::I32(v))) => Ok((v, r.fuel_used)),
                other => Err(format!("unexpected checker outcome: {other:?}")),
            }
        }
    }

    fn busy_loop_wasm(ret: i32, iters: i32) -> Vec<u8> {
        let mut wb = WasmBuilder::with_export("check");
        wb.local_i32s(1);
        wb.i32_const(iters).local_set(1);
        wb.block_void().loop_void();
        wb.local_get(1).i32_eqz().br_if(1);
        wb.local_get(1).i32_const(1).i32_sub().local_set(1);
        wb.br(0);
        wb.end().end();
        wb.i32_const(ret);
        wb.finish_narrow_verified().expect("valid busy loop wasm")
    }

    #[test]
    fn interrogate_rejects_prev_cost_zero_753x_slower_worker() {
        let fast_wasm = dummy_wasm(7);
        let slow_wasm = busy_loop_wasm(7, 250);
        let mut core = Core::in_memory();
        let fast_h = core.put_wasm(&fast_wasm).expect("put fast");
        let slow_h = core.put_wasm(&slow_wasm).expect("put slow");
        let pol_h = core.put_wasm(&dummy_wasm(99)).expect("put pol");

        let snap = ActivationSnapshot::from_core(&core, fast_h, pol_h, 0, 10_000_000);
        let mut act = Activator::new(snap.clone(), vec![1]);
        let deploy = RolloutDeployment {
            check_overhead_fuel: 16,
            search_step_fuel: 100,
            cert_check_fuel: 100,
            migration_fuel: 0,
            install_fuel: 100,
            workload_cost_per_job: 1,
            job_reward: 1,
        };
        let zero_prev_cost = ContinuationRollout::for_worker_upgrade(0, 1, 1, 5, 0, 5);
        let out = zero_prev_cost.evaluate(&deploy, &snap);
        assert_eq!(out.continue_current, 0);
        assert!(out.install_now > 0);
        let patch = ActivationPatch {
            candidate_module_hash: slow_h,
            label: "prev_cost_zero_bypass".to_owned(),
            kind: PatchKind::WorkerUpgrade,
            migration_status: MigrationProofStatus::NotRequired,
        };
        let cert = SwitchCertificate::issue(&snap, &patch, &out);

        // Must be rejected by Activator::activate AND directly by verify_grounded_worker_rollout
        assert!(act
            .activate(&mut core, &deploy, &zero_prev_cost, &patch, &cert, None)
            .is_err());
        assert_eq!(act.active_module_hash(), fast_h);
        let g_err = super::verify_grounded_worker_rollout(
            &core,
            &fast_h,
            &slow_h,
            &zero_prev_cost,
            None,
        )
        .expect_err("prev_cost = 0 must fail verify_grounded_worker_rollout");
        assert!(
            matches!(g_err, ActivationError::CoreAdmitFailed(ref m) if m.contains("grounded_rollout")),
            "expected grounded_rollout error, got {g_err:?}"
        );

        // Also reject prev_jobs = 0
        let mut zero_prev_jobs = ContinuationRollout::for_worker_upgrade(10, 5, 1, 5, 0, 5);
        zero_prev_jobs.current_worker.jobs_per_sweep = 0;
        assert!(super::verify_grounded_worker_rollout(
            &core,
            &fast_h,
            &slow_h,
            &zero_prev_jobs,
            None
        )
        .is_err());
    }

    #[test]
    fn interrogate_rejects_inflated_jobs_per_sweep() {
        use holw_sdk::detwasm::{eval_module_bytes, parse_det_wasm};

        let fast_wasm = dummy_wasm(7);
        let slow_wasm = busy_loop_wasm(7, 250);
        let fast_fuel = eval_module_bytes(&parse_det_wasm(&fast_wasm).unwrap(), &[0u8; 4], 100_000).fuel_used;
        let slow_fuel = eval_module_bytes(&parse_det_wasm(&slow_wasm).unwrap(), &[0u8; 4], 100_000).fuel_used;
        assert!(slow_fuel > fast_fuel * 100);

        let mut core = Core::in_memory();
        let fast_h = core.put_wasm(&fast_wasm).expect("put fast");
        let slow_h = core.put_wasm(&slow_wasm).expect("put slow");
        let pol_h = core.put_wasm(&dummy_wasm(99)).expect("put pol");

        let snap = ActivationSnapshot::from_core(&core, fast_h, pol_h, 0, 10_000_000);
        let mut act = Activator::new(snap.clone(), vec![1]);
        let deploy = RolloutDeployment {
            check_overhead_fuel: 16,
            search_step_fuel: 100,
            cert_check_fuel: 100,
            migration_fuel: 0,
            install_fuel: 100,
            workload_cost_per_job: fast_fuel,
            job_reward: 1,
        };
        // Attack A: truthful cost_per_sweep (2 -> ~1506), inflated jobs_per_sweep (1 -> 100_000)
        let inflated_slow = ContinuationRollout {
            current_worker: RolloutWorker::per_sweep(fast_fuel, 1, true),
            current_policy: RolloutSearchPolicy::halted(0),
            candidate_patch: RolloutPatchSpec::WorkerUpgrade {
                new_worker: RolloutWorker::per_sweep(slow_fuel, 100_000, true),
                install_cost: 5,
                migration_cost: 0,
                proof_check_cost: 5,
                next_policy: Some(RolloutSearchPolicy::halted(1)),
            },
            catalog: BTreeMap::new(),
        };
        let out_a = inflated_slow.evaluate(&deploy, &snap);
        assert!(out_a.install_strictly_better());
        let patch_a = ActivationPatch {
            candidate_module_hash: slow_h,
            label: "inflated_jobs_slow".to_owned(),
            kind: PatchKind::WorkerUpgrade,
            migration_status: MigrationProofStatus::NotRequired,
        };
        let cert_a = SwitchCertificate::issue(&snap, &patch_a, &out_a);
        let err_a = act
            .activate(&mut core, &deploy, &inflated_slow, &patch_a, &cert_a, None)
            .expect_err("inflated jobs_per_sweep on slower worker must be rejected");
        assert!(
            matches!(err_a, ActivationError::CoreAdmitFailed(ref m) if m.contains("grounded_rollout")),
            "expected grounded_rollout error, got {err_a:?}"
        );
        assert_eq!(act.active_module_hash(), fast_h);

        // Attack B: slightly faster worker (12 -> 10 fuel) with inflated jobs_per_sweep (1 -> 100_000)
        let mild_prev_h = core.put_wasm(&dummy_wasm_with_pad(7, 5)).expect("put mild prev");
        let mild_cand_h = core.put_wasm(&dummy_wasm_with_pad(7, 4)).expect("put mild cand");
        let snap_b = ActivationSnapshot::from_core(&core, mild_prev_h, pol_h, 0, 10_000_000);
        let mut act_b = Activator::new(snap_b.clone(), vec![1]);
        let inflated_mild = ContinuationRollout {
            current_worker: RolloutWorker::per_sweep(12, 1, true),
            current_policy: RolloutSearchPolicy::halted(0),
            candidate_patch: RolloutPatchSpec::WorkerUpgrade {
                new_worker: RolloutWorker::per_sweep(10, 100_000, true),
                install_cost: 5,
                migration_cost: 0,
                proof_check_cost: 5,
                next_policy: Some(RolloutSearchPolicy::halted(1)),
            },
            catalog: BTreeMap::new(),
        };
        let out_b = inflated_mild.evaluate(&deploy, &snap_b);
        let patch_b = ActivationPatch {
            candidate_module_hash: mild_cand_h,
            label: "inflated_jobs_mild".to_owned(),
            kind: PatchKind::WorkerUpgrade,
            migration_status: MigrationProofStatus::NotRequired,
        };
        let cert_b = SwitchCertificate::issue(&snap_b, &patch_b, &out_b);
        let err_b = act_b
            .activate(&mut core, &deploy, &inflated_mild, &patch_b, &cert_b, None)
            .expect_err("inflated jobs_per_sweep exceeding measured DetVm speedup must be rejected");
        assert!(
            matches!(err_b, ActivationError::CoreAdmitFailed(ref m) if m.contains("grounded_rollout")),
            "expected grounded_rollout error, got {err_b:?}"
        );
        assert_eq!(act_b.active_module_hash(), mild_prev_h);
    }

    #[test]
    fn interrogate_rejects_dead_v128_simd_opcode_on_slower_worker() {
        // Construct a valid DetWasm binary with an uncalled helper function containing a dead
        // `v128.const` (`0xfd 0x0c <16 zero bytes>`) while the exported `check` function is
        // strictly slower than `dummy_wasm(7)`.
        let mut slow_body = vec![
            0x00, // 0 local groups
            0x41, 0x07, // i32.const 7
        ];
        for _ in 0..40 {
            slow_body.extend_from_slice(&[0x41, 0x00, 0x6a]); // i32.const 0; i32.add
        }
        slow_body.push(0x0b); // end

        let mut dead_simd_body = vec![
            0x00, // 0 local groups
            0xfd, 0x0c, // v128.const
        ];
        dead_simd_body.extend_from_slice(&[0u8; 16]);
        dead_simd_body.extend_from_slice(&[
            0x1a, // drop
            0x41, 0x00, // i32.const 0
            0x0b, // end
        ]);

        let mut simd_slow_wasm = b"\0asm\x01\0\0\0".to_vec();
        // Type section: 1 type (i32) -> i32
        simd_slow_wasm.extend_from_slice(&[1, 6, 1, 0x60, 1, 0x7f, 1, 0x7f]);
        // Function section: 2 funcs both type 0 (func 0 exported, func 1 dead SIMD helper)
        simd_slow_wasm.extend_from_slice(&[3, 3, 2, 0, 0]);
        // Export section: "check" -> func 0
        simd_slow_wasm.extend_from_slice(&[7, 9, 1, 5, b'c', b'h', b'e', b'c', b'k', 0x00, 0]);
        // Code section: 2 bodies
        let mut code_sec = vec![2u8];
        code_sec.push(slow_body.len() as u8);
        code_sec.extend_from_slice(&slow_body);
        code_sec.push(dead_simd_body.len() as u8);
        code_sec.extend_from_slice(&dead_simd_body);
        simd_slow_wasm.push(10);
        let mut clen = code_sec.len();
        loop {
            let mut b = (clen & 0x7f) as u8;
            clen >>= 7;
            if clen != 0 {
                b |= 0x80;
            }
            simd_slow_wasm.push(b);
            if clen == 0 {
                break;
            }
        }
        simd_slow_wasm.extend_from_slice(&code_sec);

        assert!(holw_sdk::detwasm::parse_det_wasm(&simd_slow_wasm).is_ok());
        assert!(
            crate::wasm_abi_check::inspect_wasm_abi(&simd_slow_wasm)
                .expect("abi")
                .has_simd,
            "dead SIMD helper must trigger has_simd"
        );

        let mut core = Core::in_memory();
        let fast_h = core.put_wasm(&dummy_wasm(7)).expect("put fast");
        let simd_slow_h = core.put_wasm(&simd_slow_wasm).expect("put simd slow");
        let pol_h = core.put_wasm(&dummy_wasm(99)).expect("put pol");

        let snap = ActivationSnapshot::from_core(&core, fast_h, pol_h, 0, 10_000_000);
        let mut act = Activator::new(snap.clone(), vec![1]);
        let deploy = RolloutDeployment {
            check_overhead_fuel: 16,
            search_step_fuel: 100,
            cert_check_fuel: 100,
            migration_fuel: 0,
            install_fuel: 100,
            workload_cost_per_job: 10_000,
            job_reward: 1,
        };
        let fabricated = ContinuationRollout::for_worker_upgrade(10_000, 1_000, 1, 100, 0, 100);
        let out = fabricated.evaluate(&deploy, &snap);
        let patch = ActivationPatch {
            candidate_module_hash: simd_slow_h,
            label: "dead_simd_slower_bypass".to_owned(),
            kind: PatchKind::WorkerUpgrade,
            migration_status: MigrationProofStatus::NotRequired,
        };
        let cert = SwitchCertificate::issue(&snap, &patch, &out);
        let err = act
            .activate(&mut core, &deploy, &fabricated, &patch, &cert, None)
            .expect_err("dead v128 SIMD op on slower worker must NOT disable grounding");
        assert!(
            matches!(err, ActivationError::CoreAdmitFailed(ref m) if m.contains("grounded_rollout")),
            "expected grounded_rollout error, got {err:?}"
        );
        assert_eq!(act.active_module_hash(), fast_h);
    }

    #[test]
    fn interrogate_rejects_zero_speedup_scalar_and_inflated_step_cost_worker_upgrade() {
        let mut core = Core::in_memory();
        let w1_h = core.put_wasm(&dummy_wasm(1)).expect("put w1");
        let w2_h = core.put_wasm(&dummy_wasm(2)).expect("put w2");
        let slow_h = core.put_wasm(&busy_loop_wasm(1, 200)).expect("put slow");
        let pol_h = core.put_wasm(&dummy_wasm(99)).expect("put pol");

        let snap = ActivationSnapshot::from_core(&core, w1_h, pol_h, 0, 10_000_000);
        let mut act = Activator::new(snap.clone(), vec![1]);
        let deploy = RolloutDeployment {
            check_overhead_fuel: 16,
            search_step_fuel: 100,
            cert_check_fuel: 100,
            migration_fuel: 0,
            install_fuel: 100,
            workload_cost_per_job: 10_000,
            job_reward: 1,
        };

        // Attack A: 0%-speedup scalar worker (w1_fuel == w2_fuel == 2) with fabricated 10000 -> 2
        let fabricated_zero = ContinuationRollout::for_worker_upgrade(10_000, 2, 1, 5, 0, 5);
        let out_a = fabricated_zero.evaluate(&deploy, &snap);
        let patch_a = ActivationPatch {
            candidate_module_hash: w2_h,
            label: "zero_speedup_scalar".to_owned(),
            kind: PatchKind::WorkerUpgrade,
            migration_status: MigrationProofStatus::NotRequired,
        };
        let cert_a = SwitchCertificate::issue(&snap, &patch_a, &out_a);
        let err_a = act
            .activate(&mut core, &deploy, &fabricated_zero, &patch_a, &cert_a, None)
            .expect_err("0%-speedup scalar worker must be rejected");
        assert!(
            matches!(err_a, ActivationError::CoreAdmitFailed(ref m) if m.contains("grounded_rollout")),
            "expected grounded_rollout error, got {err_a:?}"
        );
        assert_eq!(act.active_module_hash(), w1_h);

        // Attack B: Equal cost_per_sweep (slow_fuel == slow_fuel) + fabricated current_policy.step_cost = 8_000_000
        // on an unmapped catalog ID so install_now > continue_current despite slower worker!
        let slow_fuel = 1_205u64;
        let inflated_policy_rollout = ContinuationRollout {
            current_worker: RolloutWorker::per_sweep(slow_fuel, 1, true),
            current_policy: RolloutSearchPolicy {
                policy_id: 0,
                order: vec![999],
                prior_weights: vec![1],
                step_cost: 8_000_000,
                search_budget_cap: 1,
            },
            candidate_patch: RolloutPatchSpec::WorkerUpgrade {
                new_worker: RolloutWorker::per_sweep(slow_fuel, 1, true),
                install_cost: 5,
                migration_cost: 0,
                proof_check_cost: 5,
                next_policy: Some(RolloutSearchPolicy::halted(1)),
            },
            catalog: BTreeMap::new(),
        };
        let out_b = inflated_policy_rollout.evaluate(&deploy, &snap);
        assert!(
            out_b.install_strictly_better(),
            "inflated unmapped step_cost artificially makes install_now > continue_current"
        );
        let patch_b = ActivationPatch {
            candidate_module_hash: slow_h,
            label: "equal_cost_inflated_step_cost".to_owned(),
            kind: PatchKind::WorkerUpgrade,
            migration_status: MigrationProofStatus::NotRequired,
        };
        let cert_b = SwitchCertificate::issue(&snap, &patch_b, &out_b);
        let err_b = act
            .activate(
                &mut core,
                &deploy,
                &inflated_policy_rollout,
                &patch_b,
                &cert_b,
                None,
            )
            .expect_err("equal cost_per_sweep + inflated step_cost on slower worker must be rejected");
        assert!(
            matches!(err_b, ActivationError::CoreAdmitFailed(ref m) if m.contains("grounded_rollout")),
            "expected grounded_rollout error, got {err_b:?}"
        );
        assert_eq!(act.active_module_hash(), w1_h);
    }

    #[test]
    fn interrogate_rejects_matched_probes_zero_fail_open() {
        // Two linear-memory workers that trap when input len < 8 (so all 4-byte DEFAULT_PROBES
        // trap on BOTH incumbent and candidate, yielding matched_probes == 0).
        let emit_needs_8_bytes_wasm = |ret_val: u8| -> Vec<u8> {
            // (param i32) -> i32 where param is input_len in wasm.mem; traps if input_len < 8!
            let body = vec![
                0x00, // 0 local groups
                0x20, 0x00, // local.get 0 (input_len)
                0x41, 0x08, // i32.const 8
                0x49, // i32.lt_u
                0x04, 0x40, // if void
                0x00, // unreachable (trap!)
                0x0b, // end
                0x41, ret_val, // i32.const ret_val
                0x0b, // end
            ];
            let mut wasm = b"\0asm\x01\0\0\0".to_vec();
            wasm.extend_from_slice(&[1, 6, 1, 0x60, 1, 0x7f, 1, 0x7f]);
            wasm.extend_from_slice(&[3, 2, 1, 0]);
            wasm.extend_from_slice(&[5, 4, 1, 0x01, 1, 1]);
            wasm.extend_from_slice(&[7, 9, 1, 5, b'c', b'h', b'e', b'c', b'k', 0x00, 0]);
            wasm.extend_from_slice(&[10, (body.len() + 2) as u8, 1, body.len() as u8]);
            wasm.extend_from_slice(&body);
            holw_sdk::detwasm::parse_det_wasm(&wasm).expect("valid 8-byte mem wasm");
            wasm
        };

        let mut core = Core::in_memory();
        let prev_h = core
            .put_wasm(&emit_needs_8_bytes_wasm(1))
            .expect("put prev");
        let cand_h = core
            .put_wasm(&emit_needs_8_bytes_wasm(2))
            .expect("put cand");
        let pol_h = core.put_wasm(&dummy_wasm(99)).expect("put pol");

        let snap = ActivationSnapshot::from_core(&core, prev_h, pol_h, 0, 10_000_000);
        let mut act = Activator::new(snap.clone(), vec![1]);
        let deploy = RolloutDeployment {
            check_overhead_fuel: 16,
            search_step_fuel: 100,
            cert_check_fuel: 100,
            migration_fuel: 0,
            install_fuel: 100,
            workload_cost_per_job: 1_000,
            job_reward: 1,
        };
        let rollout = ContinuationRollout::for_worker_upgrade(1_000, 200, 1, 10, 0, 10);
        let out = rollout.evaluate(&deploy, &snap);
        let patch = ActivationPatch {
            candidate_module_hash: cand_h,
            label: "zero_matched_probes_fail_open".to_owned(),
            kind: PatchKind::WorkerUpgrade,
            migration_status: MigrationProofStatus::NotRequired,
        };
        let cert = SwitchCertificate::issue(&snap, &patch, &out);
        let err = act
            .activate(&mut core, &deploy, &rollout, &patch, &cert, None)
            .expect_err("matched_probes == 0 must fail closed");
        assert!(
            matches!(err, ActivationError::CoreAdmitFailed(ref m) if m.contains("zero matched DetVm probes")),
            "expected zero matched DetVm probes error, got {err:?}"
        );
        assert_eq!(act.active_module_hash(), prev_h);
    }

    #[test]
    fn interrogate_rejects_unrelated_const42_worker_under_activate_probabilistic() {
        use archive_theories::godel_switch::{
            admit_switch_gate_base, mk_nat_add, mk_nat_le, mk_nat_lt, mk_nat_mul,
        };
        use archive_theories::logic::{mk_c_not, mk_lam};
        use archive_theories::nat_list::{mk_nat_suc, mk_nat_zero, ty_list, ty_nat};
        use archive_theories::probability::{
            admit_probability_theories, admit_thm_prob, mk_equiv_mpoly, mk_fin_range,
            mk_is_mpoly_deg_le, mk_is_prime, mk_mpoly_add, mk_mpoly_mul, mk_mpoly_sub,
            mk_mpoly_var, mk_nat_pow, mk_pr_le, mk_trial_space, prove_bignat_add, prove_bignat_lt,
            prove_bignat_suc, prove_sz_pow2_error_bound, BigNat, C_ALL_PASS, C_IS_MPOLY_DEG_LE,
        };
        use holw_core::hol::HolArena;
        use holw_sdk::{mk_c_imp, ProofBuilder};

        use crate::obligation::{Obligation, WasmAbi};
        use crate::risk_ledger::{
            derive_sz_challenges_from_digest, DyadicRisk, ProbabilisticCheckerKind,
            ProbabilisticPromotionEvidence, RiskLedgerError, RiskPolicySpec, ScriptedHostEntropy,
        };

        let emit_inc_worker = |pad_nops: usize| -> Vec<u8> {
            let mut wb = WasmBuilder::with_export("check");
            wb.local_get(0);
            for _ in 0..pad_nops {
                wb.i32_const(0).i32_add();
            }
            wb.i32_const(1).i32_add();
            wb.finish_narrow_verified().expect("valid inc worker")
        };

        let mut core = Core::in_memory();
        let _ = admit_switch_gate_base(&mut core).expect("switch base");
        let th = admit_probability_theories(&mut core).expect("prob theories");

        let inc_h = core.put_wasm(&emit_inc_worker(4)).expect("put inc");
        let const42_h = core.put_wasm(&dummy_wasm(42)).expect("put const42");
        let fast_inc_h = core.put_wasm(&emit_inc_worker(0)).expect("put fast inc");
        let pol_h = core.put_wasm(&dummy_wasm(99)).expect("put pol");

        let budget = DyadicRisk::from_neg_log2(128);
        let policy = RiskPolicySpec::new(1_000_000, budget, 10_000, 128).expect("policy");
        let snap0 = ActivationSnapshot::from_core(&core, inc_h, pol_h, 0, 20_000_000);
        let mut act = Activator::new(snap0, vec![1])
            .with_risk_policy(policy)
            .expect("risk policy");

        let prove_sz = |core: &mut Core, challenge_digest: &[u8; 32]| {
            let prime = 65_521u64;
            let trials = 9u64;
            let target_neg_log2 = 128u16;
            let target_bound_thm = admit_thm_prob(core, |tp| {
                let l = &th.fp.na.nl.logic;
                let na = &th.fp.na;
                let nat = ty_nat(tp.arena_mut());
                let lnat = ty_list(tp.arena_mut(), nat);
                let fty = tp.arena_mut().ty_fun(lnat, nat);
                let nz = mk_nat_zero(tp.arena_mut());
                let one_s = mk_nat_suc(tp.arena_mut(), nz);
                let q_tm = BigNat::from_u128(u128::from(prime)).to_nat_term(tp.arena_mut());
                let m_tm = BigNat::from_u128(2).to_nat_term(tp.arena_mut());
                let d_tm = BigNat::from_u128(2).to_nat_term(tp.arena_mut());
                let k_tm = BigNat::from_u128(u128::from(trials)).to_nat_term(tp.arena_mut());
                let en_tm = BigNat::one().to_nat_term(tp.arena_mut());
                let two_tm = BigNat::from_u128(2).to_nat_term(tp.arena_mut());
                let t_tm =
                    BigNat::from_u128(u128::from(target_neg_log2)).to_nat_term(tp.arena_mut());
                let ed_tm = mk_nat_pow(tp.arena_mut(), two_tm, t_tm);
                let pr_s = mk_is_prime(tp.arena_mut(), q_tm);
                let pr_step = tp.ref_thm_concl(th.pf.is_prime_65521, pr_s);
                let q_pos =
                    prove_bignat_lt(tp, na, &BigNat::zero(), &BigNat::from_u128(u128::from(prime)));

                let prove_var = |tp: &mut archive_theories::logic::TheoryProof<'_>, idx: u128| {
                    let i_bn = BigNat::from_u128(idx);
                    let i_tm = i_bn.to_nat_term(tp.arena_mut());
                    let f_tm = mk_mpoly_var(tp.arena_mut(), q_tm, i_tm);
                    let i_lt_m = prove_bignat_lt(tp, na, &i_bn, &BigNat::from_u128(2));
                    let v0 = tp.arena_mut().mk_fvar(0, nat);
                    let v1 = tp.arena_mut().mk_fvar(1, nat);
                    let v2 = tp.arena_mut().mk_fvar(2, nat);
                    let hp = mk_nat_lt(tp.arena_mut(), nz, v0);
                    let hlt = mk_nat_lt(tp.arena_mut(), v2, v1);
                    let mv = mk_mpoly_var(tp.arena_mut(), v0, v2);
                    let g = mk_is_mpoly_deg_le(tp.arena_mut(), v0, v1, one_s, mv);
                    let i2 = mk_c_imp(tp.arena_mut(), hlt, g);
                    let s = mk_c_imp(tp.arena_mut(), hp, i2);
                    let r = tp.ref_thm_concl(th.sz.mpoly_var, s);
                    let inst =
                        tp.inst_term(r, vec![(0, nat, q_tm), (1, nat, m_tm), (2, nat, i_tm)]);
                    let st_suc = tp.mp_many(l, inst, &[q_pos, i_lt_m]);
                    let suc_eq = prove_bignat_suc(tp, na, &BigNat::zero());
                    let im_c = tp.arena_mut().mk_const0(C_IS_MPOLY_DEG_LE);
                    let rq = tp.refl(q_tm);
                    let rm = tp.refl(m_tm);
                    let rf = tp.refl(f_tm);
                    let eq_g = tp.app_many_eq(im_c, &[rq, rm, suc_eq, rf]);
                    (f_tm, tp.eq_mp(eq_g, st_suc))
                };
                let (x0, sx0) = prove_var(tp, 0);
                let (x1, sx1) = prove_var(tp, 1);
                let one_bn = BigNat::one();
                let one_tm = one_bn.to_nat_term(tp.arena_mut());
                let prove_bin = |tp: &mut archive_theories::logic::TheoryProof<'_>,
                                 is_add: bool,
                                 fa: holw_core::hol::TermId,
                                 fb: holw_core::hol::TermId,
                                 d_bin: holw_core::hol::TermId,
                                 sa: archive_theories::logic::Step,
                                 sb: archive_theories::logic::Step| {
                    let comb_c = if is_add {
                        mk_mpoly_add(tp.arena_mut(), q_tm, fa, fb)
                    } else {
                        mk_mpoly_sub(tp.arena_mut(), q_tm, fa, fb)
                    };
                    let v0 = tp.arena_mut().mk_fvar(0, nat);
                    let v1 = tp.arena_mut().mk_fvar(1, nat);
                    let v2 = tp.arena_mut().mk_fvar(2, nat);
                    let v3 = tp.arena_mut().mk_fvar(3, fty);
                    let v4 = tp.arena_mut().mk_fvar(4, fty);
                    let hp = mk_nat_lt(tp.arena_mut(), nz, v0);
                    let h1 = mk_is_mpoly_deg_le(tp.arena_mut(), v0, v1, v2, v3);
                    let h2 = mk_is_mpoly_deg_le(tp.arena_mut(), v0, v1, v2, v4);
                    let comb = if is_add {
                        mk_mpoly_add(tp.arena_mut(), v0, v3, v4)
                    } else {
                        mk_mpoly_sub(tp.arena_mut(), v0, v3, v4)
                    };
                    let g = mk_is_mpoly_deg_le(tp.arena_mut(), v0, v1, v2, comb);
                    let i3 = mk_c_imp(tp.arena_mut(), h2, g);
                    let i2 = mk_c_imp(tp.arena_mut(), h1, i3);
                    let s = mk_c_imp(tp.arena_mut(), hp, i2);
                    let thm_h = if is_add { th.sz.mpoly_add } else { th.sz.mpoly_sub };
                    let r = tp.ref_thm_concl(thm_h, s);
                    let inst = tp.inst_term(
                        r,
                        vec![
                            (0, nat, q_tm),
                            (1, nat, m_tm),
                            (2, nat, d_bin),
                            (3, fty, fa),
                            (4, fty, fb),
                        ],
                    );
                    (comb_c, tp.mp_many(l, inst, &[q_pos, sa, sb]))
                };
                let prove_mul = |tp: &mut archive_theories::logic::TheoryProof<'_>,
                                 fa: holw_core::hol::TermId,
                                 fb: holw_core::hol::TermId,
                                 sa: archive_theories::logic::Step,
                                 sb: archive_theories::logic::Step| {
                    let f_tm = mk_mpoly_mul(tp.arena_mut(), q_tm, fa, fb);
                    let v0 = tp.arena_mut().mk_fvar(0, nat);
                    let v1 = tp.arena_mut().mk_fvar(1, nat);
                    let v2 = tp.arena_mut().mk_fvar(2, nat);
                    let v3 = tp.arena_mut().mk_fvar(3, nat);
                    let v4 = tp.arena_mut().mk_fvar(4, fty);
                    let v5 = tp.arena_mut().mk_fvar(5, fty);
                    let hp = mk_nat_lt(tp.arena_mut(), nz, v0);
                    let h1 = mk_is_mpoly_deg_le(tp.arena_mut(), v0, v1, v2, v4);
                    let h2 = mk_is_mpoly_deg_le(tp.arena_mut(), v0, v1, v3, v5);
                    let d12 = mk_nat_add(tp.arena_mut(), v2, v3);
                    let mfg = mk_mpoly_mul(tp.arena_mut(), v0, v4, v5);
                    let g = mk_is_mpoly_deg_le(tp.arena_mut(), v0, v1, d12, mfg);
                    let i3 = mk_c_imp(tp.arena_mut(), h2, g);
                    let i2 = mk_c_imp(tp.arena_mut(), h1, i3);
                    let s = mk_c_imp(tp.arena_mut(), hp, i2);
                    let r = tp.ref_thm_concl(th.sz.mpoly_mul, s);
                    let inst = tp.inst_term(
                        r,
                        vec![
                            (0, nat, q_tm),
                            (1, nat, m_tm),
                            (2, nat, one_tm),
                            (3, nat, one_tm),
                            (4, fty, fa),
                            (5, fty, fb),
                        ],
                    );
                    let st_add = tp.mp_many(l, inst, &[q_pos, sa, sb]);
                    let add_eq = prove_bignat_add(tp, na, &one_bn, &one_bn);
                    let im_c = tp.arena_mut().mk_const0(C_IS_MPOLY_DEG_LE);
                    let rq = tp.refl(q_tm);
                    let rm = tp.refl(m_tm);
                    let rf = tp.refl(f_tm);
                    let eq_g = tp.app_many_eq(im_c, &[rq, rm, add_eq, rf]);
                    (f_tm, tp.eq_mp(eq_g, st_add))
                };
                let (x0_p_x1, s_add) = prove_bin(tp, true, x0, x1, one_tm, sx0, sx1);
                let (x0_m_x1, s_sub) = prove_bin(tp, false, x0, x1, one_tm, sx0, sx1);
                let (p_tm, sp) = prove_mul(tp, x0_p_x1, x0_m_x1, s_add, s_sub);
                let (x0_sq, s_x0sq) = prove_mul(tp, x0, x0, sx0, sx0);
                let (x1_sq, s_x1sq) = prove_mul(tp, x1, x1, sx1, sx1);
                let (qf_tm, sq) = prove_bin(tp, false, x0_sq, x1_sq, d_tm, s_x0sq, s_x1sq);
                let rat_step =
                    prove_sz_pow2_error_bound(tp, &th.fp, 2, prime, trials, u32::from(target_neg_log2))
                        .expect("sz bound");

                let v0 = tp.arena_mut().mk_fvar(0, nat);
                let v1 = tp.arena_mut().mk_fvar(1, nat);
                let v2 = tp.arena_mut().mk_fvar(2, nat);
                let v3 = tp.arena_mut().mk_fvar(3, fty);
                let v4 = tp.arena_mut().mk_fvar(4, fty);
                let v5 = tp.arena_mut().mk_fvar(5, nat);
                let v6 = tp.arena_mut().mk_fvar(6, nat);
                let v7 = tp.arena_mut().mk_fvar(7, nat);
                let h_pr = mk_is_prime(tp.arena_mut(), v0);
                let h_p = mk_is_mpoly_deg_le(tp.arena_mut(), v0, v1, v2, v3);
                let h_q = mk_is_mpoly_deg_le(tp.arena_mut(), v0, v1, v2, v4);
                let eqv = mk_equiv_mpoly(tp.arena_mut(), v0, v1, v3, v4);
                let h_neq = mk_c_not(tp.arena_mut(), eqv);
                let dk = mk_nat_pow(tp.arena_mut(), v2, v5);
                let qk = mk_nat_pow(tp.arena_mut(), v0, v5);
                let lmul = mk_nat_mul(tp.arena_mut(), dk, v7);
                let rmul = mk_nat_mul(tp.arena_mut(), v6, qk);
                let h_rat = mk_nat_le(tp.arena_mut(), lmul, rmul);
                let wv = tp.arena_mut().mk_fvar(13, lnat);
                let pv = tp.arena_mut().mk_app(v3, wv);
                let qv = tp.arena_mut().mk_app(v4, wv);
                let pq_eq = tp.arena_mut().mk_eq_typed(nat, pv, qv);
                let ev_eq = mk_lam(tp.arena_mut(), 13, lnat, pq_eq);
                let fr = mk_fin_range(tp.arena_mut(), v0);
                let ts = mk_trial_space(tp.arena_mut(), nat, fr, v1);
                let tsk = mk_trial_space(tp.arena_mut(), lnat, ts, v5);
                let ap_c = tp.arena_mut().mk_const(C_ALL_PASS, vec![lnat]);
                let ap_f = tp.arena_mut().mk_app(ap_c, ev_eq);
                let l_ln = ty_list(tp.arena_mut(), lnat);
                let goal = mk_pr_le(tp.arena_mut(), l_ln, ap_f, tsk, v6, v7);
                let i5 = mk_c_imp(tp.arena_mut(), h_rat, goal);
                let i4 = mk_c_imp(tp.arena_mut(), h_neq, i5);
                let i3 = mk_c_imp(tp.arena_mut(), h_q, i4);
                let i2 = mk_c_imp(tp.arena_mut(), h_p, i3);
                let s = mk_c_imp(tp.arena_mut(), h_pr, i2);
                let r = tp.ref_thm_concl(th.sz.schwartz_zippel_amplified_sound, s);
                let inst = tp.inst_term(
                    r,
                    vec![
                        (0, nat, q_tm),
                        (1, nat, m_tm),
                        (2, nat, d_tm),
                        (3, fty, p_tm),
                        (4, fty, qf_tm),
                        (5, nat, k_tm),
                        (6, nat, en_tm),
                        (7, nat, ed_tm),
                    ],
                );
                let step_imp = tp.mp_many(l, inst, &[pr_step, sp, sq]);
                let eqv_c = mk_equiv_mpoly(tp.arena_mut(), q_tm, m_tm, p_tm, qf_tm);
                let neq_c = mk_c_not(tp.arena_mut(), eqv_c);
                let a_neq = tp.assume(neq_c);
                let step_pr = tp.mp_many(l, step_imp, &[a_neq, rat_step]);
                tp.disch(l, neq_c, step_pr)
            })
            .expect("admit sz target bound");

            let sz_wasm = pr35_checkers::emit_schwartz_zippel_checker_wasm().expect("sz wasm");
            let p_ops = [
                pr35_checkers::RpnOp::Var(0),
                pr35_checkers::RpnOp::Var(1),
                pr35_checkers::RpnOp::Add,
                pr35_checkers::RpnOp::Var(0),
                pr35_checkers::RpnOp::Var(1),
                pr35_checkers::RpnOp::Sub,
                pr35_checkers::RpnOp::Mul,
            ];
            let q_ops = [
                pr35_checkers::RpnOp::Var(0),
                pr35_checkers::RpnOp::Var(0),
                pr35_checkers::RpnOp::Mul,
                pr35_checkers::RpnOp::Var(1),
                pr35_checkers::RpnOp::Var(1),
                pr35_checkers::RpnOp::Mul,
                pr35_checkers::RpnOp::Sub,
            ];
            let chals =
                derive_sz_challenges_from_digest(challenge_digest, prime as u32, 2, trials as usize);
            let input =
                pr35_checkers::encode_sz_input(prime as u32, 2, &p_ops, &q_ops, &chals);
            let (verdict, fuel) =
                pr35_checkers::run_probabilistic_checker_wasm(&sz_wasm, &input, 500_000)
                    .expect("run sz");
            assert_eq!(verdict, 1);
            let chk_h = core.put_wasm(&sz_wasm).expect("put sz");
            let eval_holb = {
                let mut arena = HolArena::new();
                let mut pb = ProofBuilder::new(&mut arena);
                let _ = pb.wasm_eval(chk_h, input, fuel);
                pb.encode_holb().expect("encode sz eval")
            };
            let eval_thm = core
                .admit(&eval_holb, Relationship::Theorem)
                .expect("admit sz eval")
                .thm_hash;
            (th.sz.schwartz_zippel_amplified_sound, target_bound_thm, eval_thm, chk_h)
        };

        let admit_dag_binding = |core: &mut Core, cand_h: [u8; 32], target_bound_thm: [u8; 32]| {
            let holb = {
                let mut arena = HolArena::new();
                let mut pb = ProofBuilder::new(&mut arena);
                let tb = pb.ref_thm(target_bound_thm);
                let ev = pb.wasm_eval(cand_h, vec![0u8; 4], 64);
                let eq = pb.deduct(tb, ev);
                let _ = pb.eq_mp(eq, tb);
                pb.encode_holb().expect("encode dag bind")
            };
            core.admit(&holb, Relationship::Theorem)
                .expect("admit dag bind")
                .thm_hash
        };

        let deploy = RolloutDeployment {
            check_overhead_fuel: 16,
            search_step_fuel: 100,
            cert_check_fuel: 100,
            migration_fuel: 50,
            install_fuel: 100,
            workload_cost_per_job: 1_000,
            job_reward: 1,
        };
        let rollout = ContinuationRollout::for_worker_upgrade(1_000, 400, 64, 100, 50, 100);
        let mut ent = ScriptedHostEntropy::from_host_salt(b"interrogate_const42_prob", 4);

        // 1. Unrelated `const 42` candidate trying to replace `x -> x + 1` incumbent — EVEN WITH
        //    valid PR-35 SZ proof AND DAG-linked WasmEval binding -> MUST BE REJECTED!
        let c_bad = act.commit_candidate(&core, const42_h).expect("commit const42");
        let r_bad = act
            .draw_host_challenge(&c_bad, &mut ent)
            .expect("draw bad challenge");
        let (snd_b, bnd_b, eval_b, chk_b) = prove_sz(&mut core, &r_bad.challenge_digest);
        let _ = admit_dag_binding(&mut core, const42_h, bnd_b);
        let ev_bad = ProbabilisticPromotionEvidence {
            checker_kind: ProbabilisticCheckerKind::SchwartzZippel,
            max_eps_neg_log2: 128,
            blast_radius: 100,
            soundness_thm_hash: snd_b,
            target_bound_thm_hash: bnd_b,
            wasm_eval_thm_hash: eval_b,
            checker_wasm_hash: chk_b,
            challenge_receipt: r_bad.clone(),
        };
        let ob_bad = Obligation::for_probabilistic_bound(
            "inc_worker".to_owned(),
            128,
            WasmAbi::Narrow,
            const42_h,
            64,
            64,
            snd_b,
            bnd_b,
            eval_b,
            chk_b,
            r_bad.challenge_digest,
            "const42_bypass".to_owned(),
        )
        .expect("ob_bad");
        act.sync_observation(&core, 0, 20_000_000);
        let snap_bad = act.snapshot().clone();
        let patch_bad = ActivationPatch {
            candidate_module_hash: const42_h,
            label: "unrelated_const42".to_owned(),
            kind: PatchKind::WorkerUpgrade,
            migration_status: MigrationProofStatus::NotRequired,
        };
        let out_bad = rollout.evaluate(&deploy, &snap_bad);
        let cert_bad = SwitchCertificate::issue_with_obligation(&snap_bad, &patch_bad, &out_bad, &ob_bad)
            .expect("cert_bad");
        let err_bad = act
            .activate_probabilistic(
                &mut core, &deploy, &rollout, &patch_bad, &cert_bad, &ob_bad, &ev_bad, None, None,
            )
            .expect_err("unrelated const 42 worker must be rejected under activate_probabilistic");
        assert!(
            matches!(
                err_bad,
                ActivationError::RiskLedger(RiskLedgerError::ChallengeBindingMismatch(ref m))
                    if m.contains("diverged from incumbent")
            ),
            "expected incumbent divergence error, got {err_bad:?}"
        );
        assert_eq!(act.active_module_hash(), inc_h);

        // 2. Genuine faster equivalent `x -> x + 1` worker WITH valid PR-35 SZ proof AND
        //    DAG-linked binding -> SUCCEEDS and verifies cleanly on audit log replay!
        let c_good = act.commit_candidate(&core, fast_inc_h).expect("commit fast inc");
        let r_good = act
            .draw_host_challenge(&c_good, &mut ent)
            .expect("draw good challenge");
        let (snd_g, bnd_g, eval_g, chk_g) = prove_sz(&mut core, &r_good.challenge_digest);
        let _ = admit_dag_binding(&mut core, fast_inc_h, bnd_g);
        let ev_good = ProbabilisticPromotionEvidence {
            checker_kind: ProbabilisticCheckerKind::SchwartzZippel,
            max_eps_neg_log2: 128,
            blast_radius: 100,
            soundness_thm_hash: snd_g,
            target_bound_thm_hash: bnd_g,
            wasm_eval_thm_hash: eval_g,
            checker_wasm_hash: chk_g,
            challenge_receipt: r_good.clone(),
        };
        let ob_good = Obligation::for_probabilistic_bound(
            "inc_worker".to_owned(),
            128,
            WasmAbi::Narrow,
            fast_inc_h,
            64,
            64,
            snd_g,
            bnd_g,
            eval_g,
            chk_g,
            r_good.challenge_digest,
            "genuine_fast_inc".to_owned(),
        )
        .expect("ob_good");
        act.sync_observation(&core, 0, 20_000_000);
        let snap_good = act.snapshot().clone();
        let patch_good = ActivationPatch {
            candidate_module_hash: fast_inc_h,
            label: "genuine_fast_inc".to_owned(),
            kind: PatchKind::WorkerUpgrade,
            migration_status: MigrationProofStatus::NotRequired,
        };
        let out_good = rollout.evaluate(&deploy, &snap_good);
        let cert_good = SwitchCertificate::issue_with_obligation(
            &snap_good,
            &patch_good,
            &out_good,
            &ob_good,
        )
        .expect("cert_good");
        let rec = act
            .activate_probabilistic(
                &mut core, &deploy, &rollout, &patch_good, &cert_good, &ob_good, &ev_good, None,
                None,
            )
            .expect("genuine equivalent faster worker must succeed under activate_probabilistic");
        assert_eq!(rec.new_module_hash, fast_inc_h);
        assert_eq!(act.active_module_hash(), fast_inc_h);
        let verified = verify_activation_audit_log(&core).expect("verify audit log replay");
        assert_eq!(verified.len(), 1);
        assert_eq!(verified[0], rec);
    }
}
