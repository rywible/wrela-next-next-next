use std::collections::BTreeMap;
use std::fmt;

use holw_core::core::Core;
use holw_core::relation::{AdmitEntry, Relationship, ScoreRecord, ALLOWED_FOUNDATIONAL_AXIOMS};
use holw_core::sha256::{from_hex, sha256, to_hex, Hash};

use crate::obligation::{
    Obligation, ObligationError, PersistedObligation, ProofScope, POLICY_VER_V1, POLICY_VER_V2,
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
        if self.cost_per_sweep == 0 || self.jobs_per_sweep == 0 {
            return 0;
        }
        let jobs = (fuel as u128).saturating_mul(self.jobs_per_sweep as u128)
            / (self.cost_per_sweep as u128);
        let rewarded = jobs.saturating_mul(job_reward as u128);
        if rewarded > u64::MAX as u128 {
            u64::MAX
        } else {
            rewarded as u64
        }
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
                new_worker.safe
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
    let reward = deployment.eff_job_reward();
    if depth >= MAX_ROLLOUT_DEPTH || *nodes == 0 {
        return worker.frozen_jobs(fuel, reward);
    }
    *nodes -= 1;
    if cursor >= policy.search_budget_cap {
        return worker.frozen_jobs(fuel, reward);
    }
    let Some(&cand_id) = policy.order.get(cursor) else {
        return worker.frozen_jobs(fuel, reward);
    };
    let probe_cost = policy.step_cost.max(1);
    if fuel < probe_cost {
        return worker.frozen_jobs(fuel, reward);
    }
    let rem1 = fuel - probe_cost;
    let Some(candidate) = catalog.get(&cand_id) else {
        return eval_rollout(
            deployment,
            worker,
            policy,
            cursor + 1,
            rem1,
            catalog,
            depth + 1,
            nodes,
        );
    };

    let chk = deployment.eff_check_overhead_fuel();
    if rem1 < chk {
        return worker.frozen_jobs(rem1, reward);
    }
    let rem2 = rem1 - chk;
    let cont_val = eval_rollout(
        deployment,
        worker,
        policy,
        cursor + 1,
        rem2,
        catalog,
        depth + 1,
        nodes,
    );
    let app_cost = candidate.apply_cost();
    if candidate.is_safe(worker) && app_cost <= rem2 {
        let (w_next, pol_next, cursor_next) = candidate.apply_state(worker, policy, cursor + 1);
        let inst_val = eval_rollout(
            deployment,
            &w_next,
            &pol_next,
            cursor_next,
            rem2 - app_cost,
            catalog,
            depth + 1,
            nodes,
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
        }
    }
}

impl std::error::Error for ActivationError {}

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
    pub migration_thm_hash: Option<Hash>,
    pub refines_thm_hash: Option<Hash>,
    pub obligation: Option<PersistedObligation>,
    pub chain: Option<ActivationChain>,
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
        self.obligation.as_ref().map(|o| o.scope)
    }

    pub fn expected_thm_hash(&self) -> Option<Hash> {
        self.obligation
            .as_ref()
            .map(|o| o.expected_thm_hash)
            .or(self.refines_thm_hash)
    }

    pub fn record_hash(&self) -> Option<Hash> {
        self.chain.as_ref().map(|c| c.record_hash)
    }

    pub fn compute_record_hash(
        &self,
        chain: &ActivationChain,
        score_module_hash: &Hash,
        score_wall_ns: u64,
    ) -> Hash {
        let mut buf = Vec::with_capacity(512 + self.label.len());
        buf.extend_from_slice(b"wrela.activation_record.v2");
        buf.extend_from_slice(&self.policy_ver.to_le_bytes());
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

        for &k in fields.keys() {
            let allowed = BASE_AUDIT_KEYS.contains(&k)
                || (chain_key_count > 0 && CHAIN_AUDIT_KEYS.contains(&k))
                || (policy_ver == POLICY_VER_V2 && V2_OBLIGATION_KEYS.contains(&k))
                || (policy_ver == POLICY_VER_V1 && k == "policy_ver");
            if !allowed {
                return Err(format!("unknown activation audit field: {k}"));
            }
        }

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

        Ok(Self {
            policy_ver,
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
            migration_thm_hash,
            refines_thm_hash: opt_hash("ref_thm")?,
            obligation,
            chain,
        })
    }
}

/// Single snapshot-bound writer for active worker/policy promotion.
#[derive(Debug, Clone)]
pub struct Activator {
    snapshot: ActivationSnapshot,
    active_prior_order: Vec<u64>,
    history: Vec<ActivationRecord>,
}

impl Activator {
    pub fn new(initial_snapshot: ActivationSnapshot, initial_prior_order: Vec<u64>) -> Self {
        Self {
            snapshot: initial_snapshot,
            active_prior_order: initial_prior_order,
            history: Vec::new(),
        }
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

    pub fn activate(
        &mut self,
        core: &mut Core,
        deployment: &RolloutDeployment,
        rollout: &ContinuationRollout,
        patch: &ActivationPatch,
        cert: &SwitchCertificate,
        admit_obligation: Option<CoreAdmitObligation<'_>>,
    ) -> Result<ActivationRecord, ActivationError> {
        self.activate_inner(core, deployment, rollout, patch, cert, admit_obligation, None)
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
        let (seq, prev_record_hash) = if let Some(last_score) = existing_act.last() {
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
            )
        } else {
            (0u64, [0u8; 32])
        };

        let actual_patch_hash = patch.patch_hash();
        if cert.patch_hash != actual_patch_hash {
            return Err(ActivationError::PatchHashMismatch);
        }

        let expected_digest = match contract_obligation {
            Some(ob) => {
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
            None => SwitchCertificate::compute_digest(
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

        if core.get_wasm(&patch.candidate_module_hash).is_err() {
            return Err(ActivationError::CoreAdmitFailed(format!(
                "candidate wasm module {} is not registered in CAS",
                to_hex(&patch.candidate_module_hash)
            )));
        }

        let (policy_ver, persisted_obligation, refines_thm_hash, migration_thm_hash) =
            if let Some(ob) = contract_obligation {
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

                let verified = ob.verify(core).map_err(map_obligation_err)?;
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
            .saturating_add(rollout.candidate_patch.apply_cost());
        let next_horizon = prev_snapshot.remaining_horizon.saturating_sub(spent);
        let next_cursor = prev_snapshot.search_cursor.saturating_add(1);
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
            migration_thm_hash,
            refines_thm_hash,
            obligation: persisted_obligation,
            chain: None,
        };
        let activated = record.activated_hash();
        chain.record_hash = record.compute_record_hash(&chain, &activated, chain.wall_ns);
        record.chain = Some(chain);

        core.record_score(record.to_score_record())
            .map_err(|e| ActivationError::CoreAdmitFailed(format!("record activation log: {e}")))?;

        self.snapshot = new_snapshot;
        self.active_prior_order = next_prior_order;
        self.history.push(record.clone());
        Ok(record)
    }
}

fn map_obligation_err(err: ObligationError) -> ActivationError {
    match err {
        ObligationError::MissingMigration(_) | ObligationError::MigrationMismatch(_) => {
            ActivationError::UnverifiedMigration
        }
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
    let scores = core
        .scores()
        .map_err(|e| format!("read CAS score/audit log: {e}"))?;
    let mut verified: Vec<ActivationRecord> = Vec::new();
    let mut saw_chained = false;
    let mut saw_v2 = false;

    for score in &scores {
        if score.split != ACTIVATION_AUDIT_SPLIT {
            continue;
        }
        let rec = ActivationRecord::from_score_record(score)?;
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

        if rec.policy_ver >= POLICY_VER_V2 {
            saw_v2 = true;
        }
        if rec.chain.is_some() {
            saw_chained = true;
        } else if saw_chained || saw_v2 {
            return Err(format!(
                "activation {} attempted unchained legacy record after chained/v2 record",
                rec.label
            ));
        }

        let seq_idx = verified.len() as u64;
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
        }

        if rec.policy_ver == POLICY_VER_V2 {
            let persisted = rec.obligation.as_ref().ok_or_else(|| {
                format!(
                    "activation {} declares policy_ver=2 without persisted obligation",
                    rec.label
                )
            })?;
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
            let expected_cert = SwitchCertificate::compute_digest_v2(
                &rec.prev_snapshot_id,
                rec.search_cursor,
                rec.remaining_horizon,
                &rec.patch_hash,
                rec.migration_tag,
                rec.proven_install_lower_bound,
                rec.proven_continue_upper_bound,
                &ob_digest,
            );
            if expected_cert != rec.cert_digest {
                return Err(format!(
                    "activation {} failed v2 certificate digest verification",
                    rec.label
                ));
            }

            let obligation = persisted.to_obligation(old_opt, activated).map_err(|e| {
                format!(
                    "activation {} failed obligation reconstruction: {e}",
                    rec.label
                )
            })?;
            let checked = obligation.verify(core).map_err(|e| {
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
            let expected_cert = SwitchCertificate::compute_digest(
                &rec.prev_snapshot_id,
                rec.search_cursor,
                rec.remaining_horizon,
                &rec.patch_hash,
                rec.migration_tag,
                rec.proven_install_lower_bound,
                rec.proven_continue_upper_bound,
            );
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

    Ok(verified)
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
        assert_eq!(activator.snapshot().search_cursor, 1);
        assert_eq!(activator.snapshot().remaining_horizon, 95);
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
        let incumbent_hash = core.put_wasm(&dummy_wasm(10)).expect("put incumbent");
        let worker_a_hash = core.put_wasm(&dummy_wasm(6)).expect("put worker A");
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
        use holw_core::wasm::{eval_module_bytes, parse_det_wasm, Val, VmOutcome};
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
        let rollout = ContinuationRollout::for_worker_upgrade(20, 5, 1, 5, 0, 5);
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

        let mod0 = core.put_wasm(&dummy_wasm(10)).expect("put mod0");
        let mod1 = core.put_wasm(&dummy_wasm(20)).expect("put mod1");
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
}
