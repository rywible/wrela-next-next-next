use std::collections::BTreeMap;
use std::fmt;

use holw_core::core::Core;
use holw_core::relation::{AdmitEntry, Relationship, ScoreRecord, ALLOWED_FOUNDATIONAL_AXIOMS};
use holw_core::sha256::{from_hex, sha256, to_hex, Hash};

pub const ACTIVATION_AUDIT_SPLIT: &str = "godel_activation";

pub fn compute_archive_root(entries: &[AdmitEntry]) -> Hash {
    let mut buf = Vec::with_capacity(16 + entries.len() * 72);
    buf.extend_from_slice(b"wrela.archive_root.v1");
    buf.extend_from_slice(&(entries.len() as u64).to_le_bytes());
    for entry in entries {
        buf.extend_from_slice(&entry.entry_id.to_le_bytes());
        buf.extend_from_slice(&entry.thm_hash);
        buf.extend_from_slice(&entry.proof_hash);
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
                        .map_or(true, RolloutSearchPolicy::is_well_formed)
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

        let continue_current = eval_rollout(
            deployment,
            &self.current_worker,
            &self.current_policy,
            snapshot.search_cursor as usize,
            after_check,
            &self.catalog,
        );

        let app_cost = self.candidate_patch.apply_cost();
        let install_now = if app_cost <= after_check {
            let (w_next, pol_next, cursor_next) = self.candidate_patch.apply_state(
                &self.current_worker,
                &self.current_policy,
                snapshot.search_cursor as usize,
            );
            eval_rollout(
                deployment,
                &w_next,
                &pol_next,
                cursor_next,
                after_check - app_cost,
                &self.catalog,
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

fn eval_rollout(
    deployment: &RolloutDeployment,
    worker: &RolloutWorker,
    policy: &RolloutSearchPolicy,
    cursor: usize,
    fuel: u64,
    catalog: &BTreeMap<u64, RolloutPatchSpec>,
) -> u64 {
    let reward = deployment.eff_job_reward();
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
        return eval_rollout(deployment, worker, policy, cursor + 1, rem1, catalog);
    };

    let chk = deployment.eff_check_overhead_fuel();
    if rem1 < chk {
        return worker.frozen_jobs(rem1, reward);
    }
    let rem2 = rem1 - chk;
    let cont_val = eval_rollout(deployment, worker, policy, cursor + 1, rem2, catalog);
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
pub struct ActivationRecord {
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
}

impl ActivationRecord {
    pub fn activated_hash(&self) -> Hash {
        if self.kind_tag == PatchKind::WorkerUpgrade.tag() {
            self.new_module_hash
        } else {
            self.new_policy_hash
        }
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
        let safe_label = self.label.replace(';', "_");
        let note = format!(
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
            safe_label,
        );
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
            wall_ns: 0,
            note,
        }
    }

    pub fn from_score_record(score: &ScoreRecord) -> Result<Self, String> {
        if score.split != ACTIVATION_AUDIT_SPLIT {
            return Err(format!("unexpected score split: {}", score.split));
        }
        let mut fields: BTreeMap<&str, &str> = BTreeMap::new();
        for part in score.note.split(';') {
            let (k, v) = part
                .split_once('=')
                .ok_or_else(|| format!("malformed activation audit field: {part}"))?;
            fields.insert(k, v);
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
        let migration_tag = req("mig_tag")?
            .parse::<u8>()
            .map_err(|_| "invalid u8 in field mig_tag".to_owned())?;

        Ok(Self {
            kind_tag: req("kind")?.to_owned(),
            label: req("label")?.to_owned(),
            prev_snapshot_id: req_hash("prev_snap")?,
            new_snapshot_id: req_hash("new_snap")?,
            prev_module_hash: req_hash("prev_mod")?,
            new_module_hash: req_hash("new_mod")?,
            prev_policy_hash: req_hash("prev_pol")?,
            new_policy_hash: req_hash("new_pol")?,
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
            migration_thm_hash: opt_hash("mig_thm")?,
            refines_thm_hash: opt_hash("ref_thm")?,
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

    /// Single snapshot-bound gate and writer for all worker and search-policy promotions.
    pub fn activate(
        &mut self,
        core: &mut Core,
        deployment: &RolloutDeployment,
        rollout: &ContinuationRollout,
        patch: &ActivationPatch,
        cert: &SwitchCertificate,
        admit_obligation: Option<CoreAdmitObligation<'_>>,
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

        let actual_patch_hash = patch.patch_hash();
        if cert.patch_hash != actual_patch_hash {
            return Err(ActivationError::PatchHashMismatch);
        }

        let expected_digest = SwitchCertificate::compute_digest(
            &self.snapshot.snapshot_id,
            self.snapshot.search_cursor,
            self.snapshot.remaining_horizon,
            &actual_patch_hash,
            patch.migration_status.tag_byte(),
            cert.proven_install_lower_bound,
            cert.proven_continue_upper_bound,
        );
        if cert.cert_digest != expected_digest {
            return Err(ActivationError::ForgedCertificate);
        }

        match patch.migration_status {
            MigrationProofStatus::Unverified => {
                return Err(ActivationError::UnverifiedMigration);
            }
            MigrationProofStatus::Verified { thm_hash, .. } => {
                let Some(entry) = core.by_thm(&thm_hash) else {
                    return Err(ActivationError::UnverifiedMigration);
                };
                if entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS != 0 {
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

        let refines_thm_hash = match admit_obligation {
            Some(obligation) => {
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

        let prev_snapshot = self.snapshot.clone();
        let (new_module_hash, new_policy_hash, next_prior_order) = match &patch.kind {
            PatchKind::WorkerUpgrade => (
                patch.candidate_module_hash,
                prev_snapshot.active_policy_hash,
                self.active_prior_order.clone(),
            ),
            PatchKind::PolicySelfUpgrade { new_prior_order } => (
                prev_snapshot.active_module_hash,
                patch.candidate_module_hash,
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

        let record = ActivationRecord {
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
            migration_thm_hash: patch.migration_status.thm_hash(),
            refines_thm_hash,
        };

        core.record_score(record.to_score_record())
            .map_err(|e| ActivationError::CoreAdmitFailed(format!("record activation log: {e}")))?;

        self.snapshot = new_snapshot;
        self.active_prior_order = next_prior_order;
        self.history.push(record.clone());
        Ok(record)
    }
}

/// Replay-verify every logged Gödel switch activation in CAS against the
/// replayed ledger entries and Wasm blobs from genesis.
pub fn verify_activation_audit_log(core: &Core) -> Result<Vec<ActivationRecord>, String> {
    let scores = core
        .scores()
        .map_err(|e| format!("read CAS score/audit log: {e}"))?;
    let mut verified = Vec::new();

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
            let entry = core.by_thm(&mig_thm).ok_or_else(|| {
                format!(
                    "activation {} missing migration theorem {}",
                    rec.label,
                    to_hex(&mig_thm)
                )
            })?;
            if entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS != 0 {
                return Err(format!(
                    "activation {} migration theorem uses forbidden axioms",
                    rec.label
                ));
            }
        }

        if let Some(ref_thm) = rec.refines_thm_hash {
            let entry = core.by_thm(&ref_thm).ok_or_else(|| {
                format!(
                    "activation {} missing Refines theorem {}",
                    rec.label,
                    to_hex(&ref_thm)
                )
            })?;
            if entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS != 0 {
                return Err(format!(
                    "activation {} Refines theorem uses forbidden axioms",
                    rec.label
                ));
            }
            let (expected_old, expected_new) = if rec.kind_tag == PatchKind::WorkerUpgrade.tag() {
                (rec.prev_module_hash, rec.new_module_hash)
            } else {
                (rec.prev_policy_hash, rec.new_policy_hash)
            };
            match entry.relationship {
                Relationship::Refines {
                    old_module_hash,
                    new_module_hash,
                    ..
                } if old_module_hash == expected_old && new_module_hash == expected_new => {}
                _ => {
                    return Err(format!(
                        "activation {} Refines theorem does not bind {} -> {}",
                        rec.label,
                        to_hex(&expected_old),
                        to_hex(&expected_new)
                    ));
                }
            }
        }

        verified.push(rec);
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
}
