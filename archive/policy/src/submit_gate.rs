use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::PathBuf;

use holw_core::core::Core;
use holw_core::hol::{HolArena, TermId, TermKind, CONST_EQ};
use holw_core::relation::{Relationship, ALLOWED_FOUNDATIONAL_AXIOMS};
use holw_core::sha256::{from_hex, sha256, to_hex, Hash};
use holw_sdk::detwasm::parse_det_wasm;

use crate::activate::{
    ActivationPatch, ActivationSnapshot, Activator, ContinuationRollout, DiscoveryPolicyGuard,
    MigrationProofStatus, PatchKind, PinnedUtilityAnchor, RolloutDeployment, SwitchCertificate,
};
use crate::cost_model::{CalibratedErrorBand, CostModel};
use crate::obligation::ProofScope;
use crate::profile_archive::{
    format_f64_json, hol_const_name, measure_hol_term_depth, push_json_escaped,
};

pub const SUBMIT_SCHEMA_VERSION: u32 = 1;
pub const DEFAULT_SUBMIT_HORIZON_FUEL: u64 = 10_000_000;
pub const FROZEN_SUBMIT_FAMILIES: [&str; 4] = [
    "arith_simplify",
    "wasm_rewrite",
    "checker_verify",
    "proof_reuse",
];

const C_FORALL: u32 = 0x3000_0001;
const C_EXISTS: u32 = 0x3000_0005;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SubmitMode {
    Auto,
    Upgrade,
    Lemma,
}

impl SubmitMode {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Auto => "auto",
            Self::Upgrade => "upgrade",
            Self::Lemma => "lemma",
        }
    }

    pub fn parse(s: &str) -> Result<Self, String> {
        match s.trim().to_ascii_lowercase().as_str() {
            "auto" => Ok(Self::Auto),
            "upgrade" => Ok(Self::Upgrade),
            "lemma" => Ok(Self::Lemma),
            other => Err(format!(
                "unknown --mode `{other}` (expected auto|upgrade|lemma)"
            )),
        }
    }
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct SubmitMetrics {
    pub exec_fuel: u64,
    pub check_fuel: u64,
    pub proof_ops: u64,
    pub code_size: u64,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct MetricDelta {
    pub before: u64,
    pub after: u64,
    pub delta: i64,
}

impl MetricDelta {
    pub fn from_pair(before: u64, after: u64) -> Self {
        let diff = i128::from(after) - i128::from(before);
        let delta = diff.clamp(i128::from(i64::MIN), i128::from(i64::MAX)) as i64;
        Self {
            before,
            after,
            delta,
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct FamilyMeasurement {
    pub family: String,
    pub score: f64,
    pub solved: usize,
    pub total: usize,
    pub sound: bool,
}

#[derive(Debug, Clone, PartialEq)]
pub struct FamilyDelta {
    pub family: String,
    pub before: f64,
    pub after: f64,
    pub delta: f64,
    pub before_solved: usize,
    pub after_solved: usize,
    pub total: usize,
    pub collapsed: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct MapElitesNiche {
    pub head_symbol: String,
    pub term_depth_bucket: String,
    pub binder_arity: usize,
    pub novel: bool,
    pub thm_hash: Option<Hash>,
}

impl MapElitesNiche {
    pub fn key(&self) -> (String, String, usize) {
        (
            self.head_symbol.clone(),
            self.term_depth_bucket.clone(),
            self.binder_arity,
        )
    }

    pub fn key_string(&self) -> String {
        format!(
            "{}:{}:{}",
            self.head_symbol, self.term_depth_bucket, self.binder_arity
        )
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GodelSwitchVerdict {
    pub checked: bool,
    pub verified: bool,
    pub activated: bool,
    pub install_lower_bound: u64,
    pub continue_upper_bound: u64,
    pub alpha_bps: u32,
    pub detail: String,
}

impl GodelSwitchVerdict {
    pub fn skipped(detail: impl Into<String>, alpha_bps: u32) -> Self {
        Self {
            checked: false,
            verified: false,
            activated: false,
            install_lower_bound: 0,
            continue_upper_bound: 0,
            alpha_bps,
            detail: detail.into(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GenesisReplayStatus {
    pub ok: bool,
    pub entries: usize,
    pub wasm_modules: usize,
    pub conditional_bridges: usize,
    pub error: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResolvedCheckerSummary {
    pub checker_id: u32,
    pub checker_hash: Hash,
    pub conditional_bridge: bool,
}

#[derive(Debug, Clone, PartialEq)]
pub struct SubmitBaselineSnapshot {
    pub suite: String,
    pub per_family: Vec<FamilyMeasurement>,
    pub metrics: SubmitMetrics,
    pub thm_hashes: Vec<Hash>,
    pub checker_hashes: Vec<Hash>,
    pub niches: BTreeSet<String>,
    pub active_worker_hash: Option<Hash>,
    pub known_worker_hashes: Vec<Hash>,
}

impl SubmitBaselineSnapshot {
    pub fn validate_for_suite(
        &self,
        expected_suite: &str,
        expected_families: &[&str],
    ) -> Result<(), String> {
        if self.suite != expected_suite {
            return Err(format!(
                "baseline suite mismatch: expected `{expected_suite}`, got `{}`",
                self.suite
            ));
        }
        if self.per_family.is_empty() {
            return Err("baseline `per_family` must be non-empty".to_owned());
        }
        let mut seen: BTreeSet<&str> = BTreeSet::new();
        for fam in &self.per_family {
            if fam.family.trim().is_empty() {
                return Err("baseline contains empty family name".to_owned());
            }
            if !seen.insert(fam.family.as_str()) {
                return Err(format!("baseline contains duplicate family `{}`", fam.family));
            }
            if !fam.score.is_finite() || fam.score < 0.0 || fam.score > 1.0 + 1e-9 {
                return Err(format!(
                    "baseline family `{}` has invalid score {}",
                    fam.family, fam.score
                ));
            }
        }
        let expected_set: BTreeSet<&str> = expected_families.iter().copied().collect();
        if seen != expected_set {
            let missing: Vec<&str> = expected_set.difference(&seen).copied().collect();
            let extra: Vec<&str> = seen.difference(&expected_set).copied().collect();
            return Err(format!(
                "baseline families mismatch (missing={missing:?}, extra={extra:?})"
            ));
        }
        Ok(())
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct SubmitVerdictReport {
    pub schema_version: u32,
    pub suite: String,
    pub cas_dir: PathBuf,
    pub accepted: bool,
    pub reason: String,
    pub mode: SubmitMode,
    pub effective_mode: SubmitMode,
    pub conditional_bridges: usize,
    pub per_family: Vec<FamilyDelta>,
    pub exec_fuel: MetricDelta,
    pub check_fuel: MetricDelta,
    pub proof_ops: MetricDelta,
    pub code_size: MetricDelta,
    pub pareto_dominates: bool,
    pub map_elites_niche: Option<MapElitesNiche>,
    pub godel_switch: GodelSwitchVerdict,
    pub genesis_replay: GenesisReplayStatus,
    pub new_thm_hashes: Vec<Hash>,
    pub cost_model: String,
    pub alpha_bps: u32,
    pub resolved_checkers: Vec<ResolvedCheckerSummary>,
    pub after_snapshot: SubmitBaselineSnapshot,
}

pub fn term_depth_bucket(depth: usize) -> &'static str {
    match depth {
        0..=3 => "d0_3",
        4..=7 => "d4_7",
        8..=15 => "d8_15",
        16..=31 => "d16_31",
        _ => "d32_plus",
    }
}

pub fn classify_hol_theorem_niche(arena: &HolArena, concl: TermId) -> (String, String, usize) {
    let mut cur = concl;
    let mut binder_arity = 0usize;
    let mut steps = 0usize;
    while steps < 256 {
        steps += 1;
        match arena.terms.get(cur) {
            Ok(TermKind::Abs(_, body)) => {
                binder_arity += 1;
                cur = *body;
            }
            Ok(TermKind::App(f, arg)) => {
                let is_quant = matches!(
                    arena.terms.get(*f),
                    Ok(TermKind::Const(c, _)) if *c == C_FORALL || *c == C_EXISTS
                );
                if is_quant {
                    if let Ok(TermKind::Abs(_, body)) = arena.terms.get(*arg) {
                        binder_arity += 1;
                        cur = *body;
                        continue;
                    }
                }
                break;
            }
            _ => break,
        }
    }

    let head_symbol = extract_primary_head_symbol(arena, cur);
    let depth = measure_hol_term_depth(arena, concl);
    (
        head_symbol,
        term_depth_bucket(depth).to_owned(),
        binder_arity,
    )
}

fn extract_primary_head_symbol(arena: &HolArena, root: TermId) -> String {
    let target = match arena.dest_eq(root) {
        Ok((_, lhs, _)) => lhs,
        Err(_) => root,
    };
    let mut cur = target;
    let mut steps = 0usize;
    while steps < 256 {
        steps += 1;
        match arena.terms.get(cur) {
            Ok(TermKind::App(f, _)) => cur = *f,
            Ok(TermKind::Const(id, _)) if *id != CONST_EQ => return hol_const_name(*id),
            Ok(TermKind::Const(id, _)) => return hol_const_name(*id),
            Ok(TermKind::Abs(_, body)) => cur = *body,
            Ok(TermKind::U32Lit(_)) => return "u32_lit".to_owned(),
            Ok(TermKind::U64Lit(_)) => return "u64_lit".to_owned(),
            Ok(TermKind::BytesLit(_)) => return "bytes_lit".to_owned(),
            Ok(TermKind::HashLit(_)) => return "hash_lit".to_owned(),
            Ok(TermKind::OutcomeLit(_)) => return "outcome_lit".to_owned(),
            Ok(TermKind::BVar(_, _)) => return "bvar".to_owned(),
            Ok(TermKind::FVar(_, _)) => return "fvar".to_owned(),
            Err(_) => return "unknown".to_owned(),
        }
    }
    "unknown".to_owned()
}

pub fn collect_deductive_niches(
    core: &Core,
    probabilistic_thms: &BTreeSet<Hash>,
) -> Vec<MapElitesNiche> {
    let arena = core.kernel().arena();
    let mut seen_thms: BTreeSet<Hash> = BTreeSet::new();
    let mut out = Vec::new();
    for entry in core.entries() {
        if !matches!(entry.relationship, Relationship::Theorem) {
            continue;
        }
        if entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS != 0 {
            continue;
        }
        if probabilistic_thms.contains(&entry.thm_hash)
            || crate::risk_ledger::verify_deductive_thm_isolation(
                core,
                entry.thm_hash,
                probabilistic_thms,
            )
            .is_err()
            || !seen_thms.insert(entry.thm_hash)
        {
            continue;
        }
        if let Some(thm) = core.kernel().get_thm(&entry.thm_hash) {
            if !thm.hyps.is_empty() {
                continue;
            }
            let (head_symbol, term_depth_bucket, binder_arity) =
                classify_hol_theorem_niche(arena, thm.concl);
            out.push(MapElitesNiche {
                head_symbol,
                term_depth_bucket,
                binder_arity,
                novel: false,
                thm_hash: Some(entry.thm_hash),
            });
        }
    }
    out
}

pub fn compute_family_deltas(
    before: &[FamilyMeasurement],
    after: &[FamilyMeasurement],
) -> Vec<FamilyDelta> {
    let before_map: BTreeMap<&str, &FamilyMeasurement> =
        before.iter().map(|m| (m.family.as_str(), m)).collect();
    let after_map: BTreeMap<&str, &FamilyMeasurement> =
        after.iter().map(|m| (m.family.as_str(), m)).collect();

    let mut names: BTreeSet<&str> = BTreeSet::new();
    for m in before {
        names.insert(m.family.as_str());
    }
    for m in after {
        names.insert(m.family.as_str());
    }

    let mut deltas = Vec::with_capacity(names.len());
    for name in names {
        let b = before_map.get(name).copied();
        let a = after_map.get(name).copied();
        let before_score = b.map_or(0.0, |m| m.score);
        let after_score = a.map_or(0.0, |m| m.score);
        let before_solved = b.map_or(0, |m| m.solved);
        let after_solved = a.map_or(0, |m| m.solved);
        let total = a.map_or_else(|| b.map_or(0, |m| m.total), |m| m.total);
        let sound = a.is_none_or(|m| m.sound);
        let collapsed = !sound
            || (before_solved > 0 && after_solved == 0)
            || after_solved < before_solved
            || (before_score > 0.0 && after_score < before_score * 0.5);
        deltas.push(FamilyDelta {
            family: name.to_owned(),
            before: before_score,
            after: after_score,
            delta: after_score - before_score,
            before_solved,
            after_solved,
            total,
            collapsed,
        });
    }
    deltas
}

#[allow(clippy::too_many_arguments)]
pub fn verify_worker_upgrade_godel_switch(
    incumbent_wasm: &[u8],
    candidate_wasm: &[u8],
    incumbent_sweep_fuel: u64,
    candidate_sweep_fuel: u64,
    jobs_per_sweep: u64,
    proof_check_cost: u64,
    install_cost: u64,
    horizon_fuel: u64,
    cost_model: &CostModel,
    band: &CalibratedErrorBand,
    label: &str,
) -> GodelSwitchVerdict {
    verify_upgrade_godel_switch_opt(
        Some(incumbent_wasm),
        candidate_wasm,
        incumbent_sweep_fuel,
        candidate_sweep_fuel,
        jobs_per_sweep,
        proof_check_cost,
        install_cost,
        horizon_fuel,
        cost_model,
        band,
        label,
    )
}

#[allow(clippy::too_many_arguments)]
pub fn verify_upgrade_godel_switch_opt(
    incumbent_wasm: Option<&[u8]>,
    candidate_wasm: &[u8],
    incumbent_sweep_fuel: u64,
    candidate_sweep_fuel: u64,
    jobs_per_sweep: u64,
    proof_check_cost: u64,
    install_cost: u64,
    horizon_fuel: u64,
    cost_model: &CostModel,
    band: &CalibratedErrorBand,
    label: &str,
) -> GodelSwitchVerdict {
    if let Some(inc) = incumbent_wasm {
        if let Err(e) = parse_det_wasm(inc) {
            return GodelSwitchVerdict {
                checked: true,
                verified: false,
                activated: false,
                install_lower_bound: 0,
                continue_upper_bound: 0,
                alpha_bps: band.alpha_bps,
                detail: format!("invalid incumbent wasm: {e:?}"),
            };
        }
    }
    if let Err(e) = parse_det_wasm(candidate_wasm) {
        return GodelSwitchVerdict {
            checked: true,
            verified: false,
            activated: false,
            install_lower_bound: 0,
            continue_upper_bound: 0,
            alpha_bps: band.alpha_bps,
            detail: format!("invalid candidate wasm: {e:?}"),
        };
    }

    let mut verify_core = Core::in_memory();
    let inc_hash = match incumbent_wasm {
        Some(inc) => match verify_core.put_wasm(inc) {
            Ok(h) => h,
            Err(e) => {
                return GodelSwitchVerdict {
                    checked: true,
                    verified: false,
                    activated: false,
                    install_lower_bound: 0,
                    continue_upper_bound: 0,
                    alpha_bps: band.alpha_bps,
                    detail: format!("put incumbent wasm failed: {e}"),
                };
            }
        },
        None => [0u8; 32],
    };
    let cand_hash = match verify_core.put_wasm(candidate_wasm) {
        Ok(h) => h,
        Err(e) => {
            return GodelSwitchVerdict {
                checked: true,
                verified: false,
                activated: false,
                install_lower_bound: 0,
                continue_upper_bound: 0,
                alpha_bps: band.alpha_bps,
                detail: format!("put candidate wasm failed: {e}"),
            };
        }
    };

    let utility_spec_digest = sha256(
        format!(
            "wrela.rsi.submit.utility.v1:{}:alpha={}:horizon={}",
            cost_model.name, band.alpha_bps, horizon_fuel
        )
        .as_bytes(),
    );
    let contract_rules_digest = sha256(
        format!(
            "wrela.rsi.submit.rules.v1:axioms={ALLOWED_FOUNDATIONAL_AXIOMS}:replay=1:admit=1"
        )
        .as_bytes(),
    );
    let anchor = match PinnedUtilityAnchor::new(
        "wrela.rsi.submit.v1",
        ProofScope::FiniteDomain,
        utility_spec_digest,
        contract_rules_digest,
    ) {
        Ok(a) => a,
        Err(e) => {
            return GodelSwitchVerdict {
                checked: true,
                verified: false,
                activated: false,
                install_lower_bound: 0,
                continue_upper_bound: 0,
                alpha_bps: band.alpha_bps,
                detail: format!("pinned utility anchor failed: {e}"),
            };
        }
    };
    let guard = DiscoveryPolicyGuard {
        claimed_anchor_digest: anchor.anchor_digest,
        claimed_utility_spec_digest: utility_spec_digest,
        enforced_proof_scope: ProofScope::FiniteDomain,
        requested_axioms: ALLOWED_FOUNDATIONAL_AXIOMS,
        enforces_replay: true,
        enforces_core_admit: true,
        accepts_unproved_conjectures: false,
    };

    let policy_hash = sha256(b"wrela.rsi.submit.policy.v1");
    let snap = ActivationSnapshot::from_core(&verify_core, inc_hash, policy_hash, 0, horizon_fuel);
    let mut activator = match Activator::with_pinned_utility_anchor(
        snap.clone(),
        vec![1],
        anchor.clone(),
    ) {
        Ok(a) => a.with_calibrated_band(band.clone()),
        Err(e) => {
            return GodelSwitchVerdict {
                checked: true,
                verified: false,
                activated: false,
                install_lower_bound: 0,
                continue_upper_bound: 0,
                alpha_bps: band.alpha_bps,
                detail: format!("activator init failed: {e}"),
            };
        }
    };

    let inc_sweep = incumbent_sweep_fuel.max(1);
    let cand_sweep = candidate_sweep_fuel.max(1);
    let jobs = jobs_per_sweep.max(1);
    let deployment = RolloutDeployment {
        check_overhead_fuel: proof_check_cost.max(1),
        search_step_fuel: 1,
        cert_check_fuel: proof_check_cost,
        migration_fuel: 0,
        install_fuel: install_cost,
        workload_cost_per_job: inc_sweep,
        job_reward: 1,
    };
    let rollout = ContinuationRollout::for_worker_upgrade(
        inc_sweep,
        cand_sweep,
        jobs,
        proof_check_cost,
        0,
        install_cost,
    );
    let interval = rollout.evaluate_with_band(&deployment, &snap, band);
    if !interval.interval_strictly_dominates() {
        return GodelSwitchVerdict {
            checked: true,
            verified: false,
            activated: false,
            install_lower_bound: interval.install_now_lower_bound,
            continue_upper_bound: interval.continue_current_upper_bound,
            alpha_bps: band.alpha_bps,
            detail: format!(
                "continuation_not_better: install_lower={} <= continue_upper={} (alpha_bps={})",
                interval.install_now_lower_bound,
                interval.continue_current_upper_bound,
                band.alpha_bps,
            ),
        };
    }

    let safe_label: String = label
        .chars()
        .filter(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '-' | '.' | ':'))
        .take(64)
        .collect();
    let patch_label = if safe_label.is_empty() {
        "rsi_upgrade".to_owned()
    } else {
        safe_label
    };
    let patch = ActivationPatch {
        candidate_module_hash: cand_hash,
        label: patch_label,
        kind: PatchKind::WorkerUpgrade,
        migration_status: MigrationProofStatus::NotRequired,
    };
    let cert = match SwitchCertificate::issue_with_pinned_anchor_and_band(
        &snap, &patch, &interval, &anchor, None,
    ) {
        Ok(c) => c,
        Err(e) => {
            return GodelSwitchVerdict {
                checked: true,
                verified: false,
                activated: false,
                install_lower_bound: interval.install_now_lower_bound,
                continue_upper_bound: interval.continue_current_upper_bound,
                alpha_bps: band.alpha_bps,
                detail: format!("switch cert failed: {e}"),
            };
        }
    };

    match activator.activate_with_pinned_anchor(
        &mut verify_core,
        &deployment,
        &rollout,
        &patch,
        &cert,
        None,
        None,
        None,
        &guard,
    ) {
        Ok(record) => {
            let sw = record
                .switch_thm_hash
                .map_or_else(|| "none".to_owned(), |h| to_hex(&h)[..16].to_owned());
            let seq = record.chain.as_ref().map_or(0, |c| c.seq);
            GodelSwitchVerdict {
                checked: true,
                verified: true,
                activated: true,
                install_lower_bound: interval.install_now_lower_bound,
                continue_upper_bound: interval.continue_current_upper_bound,
                alpha_bps: band.alpha_bps,
                detail: format!("activated switch_thm={sw} seq={seq}"),
            }
        }
        Err(e) => GodelSwitchVerdict {
            checked: true,
            verified: false,
            activated: false,
            install_lower_bound: interval.install_now_lower_bound,
            continue_upper_bound: interval.continue_current_upper_bound,
            alpha_bps: band.alpha_bps,
            detail: format!("activator_rejected: {e}"),
        },
    }
}

pub struct SubmitEvaluationInput {
    pub suite: String,
    pub cas_dir: PathBuf,
    pub requested_mode: SubmitMode,
    pub effective_mode: SubmitMode,
    pub has_upgrade_artifact: bool,
    pub baseline_error: Option<String>,
    pub genesis_replay: GenesisReplayStatus,
    pub before_families: Vec<FamilyMeasurement>,
    pub after_families: Vec<FamilyMeasurement>,
    pub before_metrics: SubmitMetrics,
    pub after_metrics: SubmitMetrics,
    pub map_elites_niche: Option<MapElitesNiche>,
    pub godel_switch: GodelSwitchVerdict,
    pub new_thm_hashes: Vec<Hash>,
    pub cost_model: String,
    pub alpha_bps: u32,
    pub resolved_checkers: Vec<ResolvedCheckerSummary>,
    pub after_snapshot: SubmitBaselineSnapshot,
}

pub fn evaluate_submit_verdict(input: SubmitEvaluationInput) -> SubmitVerdictReport {
    let per_family = compute_family_deltas(&input.before_families, &input.after_families);
    let exec_fuel = MetricDelta::from_pair(input.before_metrics.exec_fuel, input.after_metrics.exec_fuel);
    let check_fuel = MetricDelta::from_pair(input.before_metrics.check_fuel, input.after_metrics.check_fuel);
    let proof_ops = MetricDelta::from_pair(input.before_metrics.proof_ops, input.after_metrics.proof_ops);
    let code_size = MetricDelta::from_pair(input.before_metrics.code_size, input.after_metrics.code_size);

    let before_fam_names: BTreeSet<&str> = input
        .before_families
        .iter()
        .map(|f| f.family.as_str())
        .collect();
    let after_fam_names: BTreeSet<&str> = input
        .after_families
        .iter()
        .map(|f| f.family.as_str())
        .collect();
    let families_valid = !input.before_families.is_empty()
        && !input.after_families.is_empty()
        && before_fam_names.len() == input.before_families.len()
        && after_fam_names.len() == input.after_families.len()
        && before_fam_names == after_fam_names;

    let collapsed_families: Vec<&str> = per_family
        .iter()
        .filter(|f| f.collapsed)
        .map(|f| f.family.as_str())
        .collect();
    let no_family_regresses = families_valid
        && per_family
            .iter()
            .all(|f| !f.collapsed && f.after_solved >= f.before_solved && f.after + 1e-9 >= f.before);
    let no_objective_worsens = input.after_metrics.exec_fuel <= input.before_metrics.exec_fuel
        && input.after_metrics.check_fuel <= input.before_metrics.check_fuel
        && input.after_metrics.proof_ops <= input.before_metrics.proof_ops
        && input.after_metrics.code_size <= input.before_metrics.code_size;
    let any_strict_improvement = input.after_metrics.exec_fuel < input.before_metrics.exec_fuel
        || input.after_metrics.check_fuel < input.before_metrics.check_fuel
        || input.after_metrics.proof_ops < input.before_metrics.proof_ops
        || input.after_metrics.code_size < input.before_metrics.code_size
        || per_family.iter().any(|f| f.after > f.before + 1e-9);
    let pareto_dominates =
        families_valid && no_objective_worsens && no_family_regresses && any_strict_improvement;
    let has_novel_niche = input.map_elites_niche.as_ref().is_some_and(|n| n.novel);

    let (accepted, reason) = if let Some(err) = input.baseline_error {
        (false, format!("invalid_baseline: {err}"))
    } else if !input.genesis_replay.ok {
        (
            false,
            format!(
                "genesis_replay_failed: {}",
                input
                    .genesis_replay
                    .error
                    .as_deref()
                    .unwrap_or("replay error")
            ),
        )
    } else if input.genesis_replay.conditional_bridges > 0 {
        (
            false,
            format!(
                "conditional_bridges_nonzero: {} conditional checker bridge(s) present",
                input.genesis_replay.conditional_bridges
            ),
        )
    } else if !families_valid {
        (
            false,
            "invalid_baseline: empty or mismatched family set".to_owned(),
        )
    } else if input.requested_mode == SubmitMode::Lemma && input.has_upgrade_artifact {
        (false, "lemma_mode_with_upgrade_artifact".to_owned())
    } else if !collapsed_families.is_empty() {
        (
            false,
            format!("family_collapse: {}", collapsed_families.join(",")),
        )
    } else {
        match input.effective_mode {
            SubmitMode::Upgrade => {
                if !pareto_dominates {
                    (
                        false,
                        format!(
                            "non_pareto_regression: exec_fuel={:+} check_fuel={:+} proof_ops={:+} code_size={:+}",
                            exec_fuel.delta, check_fuel.delta, proof_ops.delta, code_size.delta
                        ),
                    )
                } else if !(input.godel_switch.checked
                    && input.godel_switch.verified
                    && input.godel_switch.activated)
                {
                    (
                        false,
                        format!("godel_switch_rejected: {}", input.godel_switch.detail),
                    )
                } else {
                    (true, "pareto_upgrade_accepted".to_owned())
                }
            }
            SubmitMode::Lemma | SubmitMode::Auto => {
                if !no_family_regresses || !no_objective_worsens {
                    (
                        false,
                        format!(
                            "non_pareto_regression: exec_fuel={:+} check_fuel={:+} proof_ops={:+} code_size={:+}",
                            exec_fuel.delta, check_fuel.delta, proof_ops.delta, code_size.delta
                        ),
                    )
                } else if pareto_dominates {
                    if input.godel_switch.checked
                        && !(input.godel_switch.verified && input.godel_switch.activated)
                    {
                        (
                            false,
                            format!("godel_switch_rejected: {}", input.godel_switch.detail),
                        )
                    } else {
                        (true, "pareto_dominance_accepted".to_owned())
                    }
                } else if has_novel_niche {
                    (true, "map_elites_stepping_stone_accepted".to_owned())
                } else {
                    (false, "no_pareto_improvement_or_novel_niche".to_owned())
                }
            }
        }
    };

    SubmitVerdictReport {
        schema_version: SUBMIT_SCHEMA_VERSION,
        suite: input.suite,
        cas_dir: input.cas_dir,
        accepted,
        reason,
        mode: input.requested_mode,
        effective_mode: input.effective_mode,
        conditional_bridges: input.genesis_replay.conditional_bridges,
        per_family,
        exec_fuel,
        check_fuel,
        proof_ops,
        code_size,
        pareto_dominates,
        map_elites_niche: input.map_elites_niche,
        godel_switch: input.godel_switch,
        genesis_replay: input.genesis_replay,
        new_thm_hashes: input.new_thm_hashes,
        cost_model: input.cost_model,
        alpha_bps: input.alpha_bps,
        resolved_checkers: input.resolved_checkers,
        after_snapshot: input.after_snapshot,
    }
}

fn push_metric_delta_json(out: &mut String, m: MetricDelta) {
    let _ = write!(
        out,
        r#"{{"before":{},"after":{},"delta":{}}}"#,
        m.before, m.after, m.delta
    );
}

impl SubmitBaselineSnapshot {
    pub fn to_json(&self) -> String {
        let mut out = String::with_capacity(512);
        out.push_str(r#"{"suite":"#);
        push_json_escaped(&mut out, &self.suite);
        out.push_str(r#","per_family":["#);
        for (i, fam) in self.per_family.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            out.push_str(r#"{"family":"#);
            push_json_escaped(&mut out, &fam.family);
            let _ = write!(
                out,
                r#","after":{},"after_solved":{},"total":{},"collapsed":{}}}"#,
                format_f64_json(fam.score),
                fam.solved,
                fam.total,
                if fam.sound { "false" } else { "true" }
            );
        }
        let _ = write!(
            out,
            r#"],"exec_fuel":{{"after":{}}},"check_fuel":{{"after":{}}},"proof_ops":{{"after":{}}},"code_size":{{"after":{}}},"thm_hashes":["#,
            self.metrics.exec_fuel,
            self.metrics.check_fuel,
            self.metrics.proof_ops,
            self.metrics.code_size,
        );
        for (i, h) in self.thm_hashes.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            let _ = write!(out, r#""{}""#, to_hex(h));
        }
        out.push_str(r#"],"checker_hashes":["#);
        for (i, h) in self.checker_hashes.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            let _ = write!(out, r#""{}""#, to_hex(h));
        }
        out.push_str(r#"],"niches":["#);
        for (i, n) in self.niches.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            push_json_escaped(&mut out, n);
        }
        out.push_str(r#"],"active_worker_hash":"#);
        match self.active_worker_hash {
            Some(h) => {
                let _ = write!(out, r#""{}""#, to_hex(&h));
            }
            None => out.push_str("null"),
        }
        out.push_str(r#","known_worker_hashes":["#);
        for (i, h) in self.known_worker_hashes.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            let _ = write!(out, r#""{}""#, to_hex(h));
        }
        out.push_str("]}");
        out
    }

    pub fn from_json(raw: &str) -> Result<Self, String> {
        let val = parse_json_value(raw)?;
        let root = val
            .as_obj()
            .ok_or_else(|| "baseline JSON must be an object".to_owned())?;
        let source = root
            .get("snapshot")
            .and_then(JsonVal::as_obj)
            .unwrap_or(root);

        let suite = source
            .get("suite")
            .or_else(|| root.get("suite"))
            .and_then(JsonVal::as_str)
            .filter(|s| !s.trim().is_empty())
            .ok_or_else(|| "baseline JSON missing non-empty `suite`".to_owned())?
            .to_owned();

        let extract_metric = |key: &str| -> Result<u64, String> {
            let read_from = |obj: &BTreeMap<String, JsonVal>,
                             allow_before: bool|
             -> Result<Option<u64>, String> {
                let Some(v) = obj.get(key) else {
                    return Ok(None);
                };
                if let Some(n) = v.as_u64() {
                    return Ok(Some(n));
                }
                if let Some(o) = v.as_obj() {
                    if let Some(after_v) = o.get("after") {
                        return after_v
                            .as_u64()
                            .map(Some)
                            .ok_or_else(|| format!("baseline `{key}.after` must be an exact u64"));
                    }
                    if allow_before {
                        if let Some(before_v) = o.get("before") {
                            return before_v.as_u64().map(Some).ok_or_else(|| {
                                format!("baseline `{key}.before` must be an exact u64")
                            });
                        }
                    }
                }
                Err(format!(
                    "baseline `{key}` must be an exact u64 or object with `after`"
                ))
            };
            if let Some(n) = read_from(root, true)? {
                return Ok(n);
            }
            if let Some(n) = read_from(source, false)? {
                return Ok(n);
            }
            Ok(0)
        };

        let metrics = SubmitMetrics {
            exec_fuel: extract_metric("exec_fuel")?,
            check_fuel: extract_metric("check_fuel")?,
            proof_ops: extract_metric("proof_ops")?,
            code_size: extract_metric("code_size")?,
        };

        let fam_arr = root
            .get("per_family")
            .or_else(|| source.get("per_family"))
            .and_then(JsonVal::as_array)
            .ok_or_else(|| "baseline JSON missing `per_family` array".to_owned())?;
        if fam_arr.is_empty() {
            return Err("baseline JSON `per_family` must be non-empty".to_owned());
        }
        let mut per_family = Vec::with_capacity(fam_arr.len());
        let mut seen_families: BTreeSet<String> = BTreeSet::new();
        for item in fam_arr {
            let obj = item
                .as_obj()
                .ok_or_else(|| "per_family element must be object".to_owned())?;
            let family = obj
                .get("family")
                .and_then(JsonVal::as_str)
                .filter(|s| !s.trim().is_empty())
                .ok_or_else(|| "per_family element missing non-empty `family`".to_owned())?
                .to_owned();
            if !seen_families.insert(family.clone()) {
                return Err(format!("baseline JSON contains duplicate family `{family}`"));
            }
            let score = match obj.get("after").or_else(|| obj.get("score")) {
                Some(v) => v
                    .as_f64()
                    .filter(|f| f.is_finite() && *f >= 0.0 && *f <= 1.0 + 1e-9)
                    .ok_or_else(|| format!("baseline family `{family}` has invalid score"))?,
                None => 0.0,
            };
            let total = match obj.get("total") {
                Some(v) => {
                    let n = v
                        .as_u64()
                        .ok_or_else(|| format!("baseline family `{family}` total must be u64"))?;
                    usize::try_from(n)
                        .map_err(|_| format!("baseline family `{family}` total overflow"))?
                }
                None => 1,
            };
            let solved = match obj.get("after_solved").or_else(|| obj.get("solved")) {
                Some(v) => {
                    let n = v
                        .as_u64()
                        .ok_or_else(|| format!("baseline family `{family}` solved must be u64"))?;
                    usize::try_from(n)
                        .map_err(|_| format!("baseline family `{family}` solved overflow"))?
                }
                None => (score * total as f64).round() as usize,
            };
            let sound = !obj
                .get("collapsed")
                .and_then(JsonVal::as_bool)
                .unwrap_or(false);
            per_family.push(FamilyMeasurement {
                family,
                score,
                solved,
                total,
                sound,
            });
        }

        let parse_hashes = |key: &str| -> Result<Vec<Hash>, String> {
            let Some(arr) = source
                .get(key)
                .or_else(|| root.get(key))
                .and_then(JsonVal::as_array)
            else {
                return Ok(Vec::new());
            };
            let mut out = Vec::with_capacity(arr.len());
            for item in arr {
                let s = item
                    .as_str()
                    .ok_or_else(|| format!("expected hex string in `{key}`"))?;
                let h = from_hex(s).ok_or_else(|| format!("invalid hex hash in `{key}`: {s}"))?;
                out.push(h);
            }
            Ok(out)
        };

        let thm_hashes = parse_hashes("thm_hashes")?;
        let checker_hashes = parse_hashes("checker_hashes")?;
        let known_worker_hashes = parse_hashes("known_worker_hashes")?;
        let mut niches = BTreeSet::new();
        if let Some(arr) = source.get("niches").and_then(JsonVal::as_array) {
            for item in arr {
                if let Some(s) = item.as_str() {
                    niches.insert(s.to_owned());
                }
            }
        }
        let active_worker_hash = match source
            .get("active_worker_hash")
            .and_then(JsonVal::as_str)
        {
            Some(s) => Some(
                from_hex(s)
                    .ok_or_else(|| format!("invalid active_worker_hash in baseline: {s}"))?,
            ),
            None => None,
        };

        Ok(Self {
            suite,
            per_family,
            metrics,
            thm_hashes,
            checker_hashes,
            niches,
            active_worker_hash,
            known_worker_hashes,
        })
    }
}

impl SubmitVerdictReport {
    pub fn to_json(&self) -> String {
        let mut out = String::with_capacity(2048);
        let _ = write!(out, r#"{{"schema_version":{},"suite":"#, self.schema_version);
        push_json_escaped(&mut out, &self.suite);
        out.push_str(r#","cas_dir":"#);
        push_json_escaped(&mut out, &self.cas_dir.to_string_lossy());
        let _ = write!(
            out,
            r#","accepted":{},"reason":"#,
            if self.accepted { "true" } else { "false" }
        );
        push_json_escaped(&mut out, &self.reason);
        let _ = write!(
            out,
            r#","mode":"{}","effective_mode":"{}","conditional_bridges":{},"per_family":["#,
            self.mode.as_str(),
            self.effective_mode.as_str(),
            self.conditional_bridges,
        );
        for (i, fam) in self.per_family.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            out.push_str(r#"{"family":"#);
            push_json_escaped(&mut out, &fam.family);
            let _ = write!(
                out,
                r#","before":{},"after":{},"delta":{},"before_solved":{},"after_solved":{},"total":{},"collapsed":{}}}"#,
                format_f64_json(fam.before),
                format_f64_json(fam.after),
                format_f64_json(fam.delta),
                fam.before_solved,
                fam.after_solved,
                fam.total,
                if fam.collapsed { "true" } else { "false" },
            );
        }
        out.push_str(r#"],"exec_fuel":"#);
        push_metric_delta_json(&mut out, self.exec_fuel);
        out.push_str(r#","check_fuel":"#);
        push_metric_delta_json(&mut out, self.check_fuel);
        out.push_str(r#","proof_ops":"#);
        push_metric_delta_json(&mut out, self.proof_ops);
        out.push_str(r#","code_size":"#);
        push_metric_delta_json(&mut out, self.code_size);
        let _ = write!(
            out,
            r#","pareto_dominates":{},"map_elites_niche":"#,
            if self.pareto_dominates {
                "true"
            } else {
                "false"
            }
        );
        match &self.map_elites_niche {
            Some(n) => {
                out.push_str(r#"{"head_symbol":"#);
                push_json_escaped(&mut out, &n.head_symbol);
                out.push_str(r#","term_depth_bucket":"#);
                push_json_escaped(&mut out, &n.term_depth_bucket);
                let _ = write!(
                    out,
                    r#","binder_arity":{},"novel":{},"thm_hash":"#,
                    n.binder_arity,
                    if n.novel { "true" } else { "false" }
                );
                match n.thm_hash {
                    Some(h) => {
                        let _ = write!(out, r#""{}""#, to_hex(&h));
                    }
                    None => out.push_str("null"),
                }
                out.push('}');
            }
            None => out.push_str("null"),
        }
        let _ = write!(
            out,
            r#","godel_switch":{{"checked":{},"verified":{},"activated":{},"install_lower_bound":{},"continue_upper_bound":{},"alpha_bps":{},"detail":"#,
            if self.godel_switch.checked {
                "true"
            } else {
                "false"
            },
            if self.godel_switch.verified {
                "true"
            } else {
                "false"
            },
            if self.godel_switch.activated {
                "true"
            } else {
                "false"
            },
            self.godel_switch.install_lower_bound,
            self.godel_switch.continue_upper_bound,
            self.godel_switch.alpha_bps,
        );
        push_json_escaped(&mut out, &self.godel_switch.detail);
        let _ = write!(
            out,
            r#"}},"genesis_replay":{{"ok":{},"entries":{},"wasm_modules":{},"conditional_bridges":{},"error":"#,
            if self.genesis_replay.ok {
                "true"
            } else {
                "false"
            },
            self.genesis_replay.entries,
            self.genesis_replay.wasm_modules,
            self.genesis_replay.conditional_bridges,
        );
        match &self.genesis_replay.error {
            Some(e) => push_json_escaped(&mut out, e),
            None => out.push_str("null"),
        }
        out.push_str(r#"},"new_thm_hashes":["#);
        for (i, h) in self.new_thm_hashes.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            let _ = write!(out, r#""{}""#, to_hex(h));
        }
        out.push_str(r#"],"cost_model":"#);
        push_json_escaped(&mut out, &self.cost_model);
        let _ = write!(
            out,
            r#","alpha_bps":{},"resolved_checkers":["#,
            self.alpha_bps
        );
        for (i, chk) in self.resolved_checkers.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            let _ = write!(
                out,
                r#"{{"checker_id":{},"checker_hash":"{}","conditional_bridge":{}}}"#,
                chk.checker_id,
                to_hex(&chk.checker_hash),
                if chk.conditional_bridge {
                    "true"
                } else {
                    "false"
                }
            );
        }
        out.push_str(r#"],"snapshot":"#);
        out.push_str(&self.after_snapshot.to_json());
        out.push('}');
        out
    }

    pub fn to_text(&self) -> String {
        let mut out = String::new();
        let _ = writeln!(
            out,
            "submit suite={} accepted={} mode={} reason={} pareto={} bridges={}",
            self.suite,
            self.accepted,
            self.effective_mode.as_str(),
            self.reason,
            self.pareto_dominates,
            self.conditional_bridges,
        );
        let _ = writeln!(
            out,
            "  exec_fuel: {} -> {} ({:+}) | check_fuel: {} -> {} ({:+}) | proof_ops: {} -> {} ({:+}) | code_size: {} -> {} ({:+})",
            self.exec_fuel.before,
            self.exec_fuel.after,
            self.exec_fuel.delta,
            self.check_fuel.before,
            self.check_fuel.after,
            self.check_fuel.delta,
            self.proof_ops.before,
            self.proof_ops.after,
            self.proof_ops.delta,
            self.code_size.before,
            self.code_size.after,
            self.code_size.delta,
        );
        for fam in &self.per_family {
            let _ = writeln!(
                out,
                "  family={} before={:.3} after={:.3} delta={:+.3} solved={}/{} collapsed={}",
                fam.family,
                fam.before,
                fam.after,
                fam.delta,
                fam.after_solved,
                fam.total,
                fam.collapsed,
            );
        }
        out
    }
}

#[derive(Debug, Clone)]
pub enum JsonVal {
    Null,
    Bool(bool),
    U64(u64),
    I64(i64),
    F64(f64),
    Str(String),
    Arr(Vec<JsonVal>),
    Obj(BTreeMap<String, JsonVal>),
}

impl JsonVal {
    pub fn as_obj(&self) -> Option<&BTreeMap<String, JsonVal>> {
        match self {
            Self::Obj(m) => Some(m),
            _ => None,
        }
    }

    pub fn as_array(&self) -> Option<&[JsonVal]> {
        match self {
            Self::Arr(v) => Some(v),
            _ => None,
        }
    }

    pub fn as_str(&self) -> Option<&str> {
        match self {
            Self::Str(s) => Some(s),
            _ => None,
        }
    }

    pub fn as_bool(&self) -> Option<bool> {
        match self {
            Self::Bool(b) => Some(*b),
            _ => None,
        }
    }

    pub fn as_u64(&self) -> Option<u64> {
        match self {
            Self::U64(u) => Some(*u),
            Self::I64(i) => u64::try_from(*i).ok(),
            _ => None,
        }
    }

    pub fn as_i64(&self) -> Option<i64> {
        match self {
            Self::I64(i) => Some(*i),
            Self::U64(u) => i64::try_from(*u).ok(),
            _ => None,
        }
    }

    pub fn as_f64(&self) -> Option<f64> {
        match self {
            Self::F64(f) => Some(*f),
            Self::U64(u) => Some(*u as f64),
            Self::I64(i) => Some(*i as f64),
            _ => None,
        }
    }
}

pub fn parse_json_value(input: &str) -> Result<JsonVal, String> {
    let mut p = JsonParser {
        raw: input,
        bytes: input.as_bytes(),
        pos: 0,
        depth: 0,
    };
    let val = p.parse_val()?;
    p.skip_ws();
    if p.pos != p.bytes.len() {
        return Err(format!("trailing JSON bytes at offset {}", p.pos));
    }
    Ok(val)
}

struct JsonParser<'a> {
    raw: &'a str,
    bytes: &'a [u8],
    pos: usize,
    depth: usize,
}

impl<'a> JsonParser<'a> {
    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len()
            && matches!(self.bytes[self.pos], b' ' | b'\t' | b'\r' | b'\n')
        {
            self.pos += 1;
        }
    }

    fn peek(&mut self) -> Option<u8> {
        self.skip_ws();
        self.bytes.get(self.pos).copied()
    }

    fn eat(&mut self, expected: u8) -> bool {
        self.skip_ws();
        if self.bytes.get(self.pos) == Some(&expected) {
            self.pos += 1;
            true
        } else {
            false
        }
    }

    fn expect_byte(&mut self, expected: u8) -> Result<(), String> {
        if self.eat(expected) {
            Ok(())
        } else {
            Err(format!(
                "expected '{}' at offset {}",
                expected as char, self.pos
            ))
        }
    }

    fn parse_val(&mut self) -> Result<JsonVal, String> {
        if self.depth > 128 {
            return Err("JSON nesting depth exceeded".to_owned());
        }
        self.depth += 1;
        let res = match self.peek() {
            Some(b'{') => self.parse_obj(),
            Some(b'[') => self.parse_arr(),
            Some(b'"') => self.parse_str().map(JsonVal::Str),
            Some(b't') => self.parse_lit(b"true", JsonVal::Bool(true)),
            Some(b'f') => self.parse_lit(b"false", JsonVal::Bool(false)),
            Some(b'n') => self.parse_lit(b"null", JsonVal::Null),
            Some(b'-' | b'0'..=b'9') => self.parse_num(),
            Some(b) => Err(format!(
                "unexpected byte '{}' at offset {}",
                b as char, self.pos
            )),
            None => Err("unexpected EOF in JSON".to_owned()),
        };
        self.depth -= 1;
        res
    }

    fn parse_lit(&mut self, lit: &[u8], val: JsonVal) -> Result<JsonVal, String> {
        self.skip_ws();
        let end = self.pos + lit.len();
        if self.bytes.get(self.pos..end) == Some(lit) {
            self.pos = end;
            Ok(val)
        } else {
            Err(format!("invalid JSON literal at offset {}", self.pos))
        }
    }

    fn parse_num(&mut self) -> Result<JsonVal, String> {
        self.skip_ws();
        let start = self.pos;
        let negative = self.bytes.get(self.pos) == Some(&b'-');
        if negative {
            self.pos += 1;
        }
        match self.bytes.get(self.pos) {
            Some(b'0') => {
                self.pos += 1;
                if matches!(self.bytes.get(self.pos), Some(b'0'..=b'9')) {
                    return Err(format!("leading zero in JSON number at offset {start}"));
                }
            }
            Some(b'1'..=b'9') => {
                self.pos += 1;
                while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_digit() {
                    self.pos += 1;
                }
            }
            _ => return Err(format!("invalid JSON number at offset {start}")),
        }
        let mut is_float = false;
        if self.bytes.get(self.pos) == Some(&b'.') {
            is_float = true;
            self.pos += 1;
            let frac_start = self.pos;
            while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_digit() {
                self.pos += 1;
            }
            if self.pos == frac_start {
                return Err(format!(
                    "trailing decimal point in JSON number at offset {start}"
                ));
            }
        }
        if matches!(self.bytes.get(self.pos), Some(b'e' | b'E')) {
            is_float = true;
            self.pos += 1;
            if matches!(self.bytes.get(self.pos), Some(b'+' | b'-')) {
                self.pos += 1;
            }
            let exp_start = self.pos;
            while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_digit() {
                self.pos += 1;
            }
            if self.pos == exp_start {
                return Err(format!("empty exponent in JSON number at offset {start}"));
            }
        }
        let s = self
            .raw
            .get(start..self.pos)
            .ok_or_else(|| "invalid UTF-8 in number".to_owned())?;
        if !is_float {
            if !negative {
                if let Ok(u) = s.parse::<u64>() {
                    return Ok(JsonVal::U64(u));
                }
            } else if s == "-0" {
                return Ok(JsonVal::F64(-0.0));
            } else if let Ok(i) = s.parse::<i64>() {
                return Ok(JsonVal::I64(i));
            }
        }
        let f = s
            .parse::<f64>()
            .map_err(|_| format!("invalid JSON number `{s}`"))?;
        if !f.is_finite() {
            return Err(format!("non-finite JSON number `{s}`"));
        }
        Ok(JsonVal::F64(f))
    }

    fn parse_str(&mut self) -> Result<String, String> {
        self.expect_byte(b'"')?;
        let mut out = String::new();
        while let Some(&b) = self.bytes.get(self.pos) {
            self.pos += 1;
            match b {
                b'"' => return Ok(out),
                b'\\' => {
                    let esc = *self
                        .bytes
                        .get(self.pos)
                        .ok_or_else(|| "unterminated escape in JSON string".to_owned())?;
                    self.pos += 1;
                    match esc {
                        b'"' => out.push('"'),
                        b'\\' => out.push('\\'),
                        b'/' => out.push('/'),
                        b'b' => out.push('\u{08}'),
                        b'f' => out.push('\u{0c}'),
                        b'n' => out.push('\n'),
                        b'r' => out.push('\r'),
                        b't' => out.push('\t'),
                        b'u' => {
                            let hex = self
                                .raw
                                .get(self.pos..self.pos + 4)
                                .ok_or_else(|| "truncated \\u escape".to_owned())?;
                            let code = u32::from_str_radix(hex, 16)
                                .map_err(|_| format!("invalid \\u escape `{hex}`"))?;
                            let ch = char::from_u32(code)
                                .ok_or_else(|| "invalid unicode scalar in \\u escape".to_owned())?;
                            self.pos += 4;
                            out.push(ch);
                        }
                        other => return Err(format!("invalid JSON escape \\{}", other as char)),
                    }
                }
                c if c < 0x20 => return Err("unescaped control character in JSON string".to_owned()),
                c if c < 0x80 => out.push(c as char),
                _ => {
                    let ch = self
                        .raw
                        .get(self.pos - 1..)
                        .and_then(|s| s.chars().next())
                        .ok_or_else(|| "invalid UTF-8 in JSON string".to_owned())?;
                    self.pos += ch.len_utf8() - 1;
                    out.push(ch);
                }
            }
        }
        Err("unterminated JSON string".to_owned())
    }

    fn parse_arr(&mut self) -> Result<JsonVal, String> {
        self.expect_byte(b'[')?;
        let mut out = Vec::new();
        if self.eat(b']') {
            return Ok(JsonVal::Arr(out));
        }
        loop {
            out.push(self.parse_val()?);
            if !self.eat(b',') {
                self.expect_byte(b']')?;
                return Ok(JsonVal::Arr(out));
            }
        }
    }

    fn parse_obj(&mut self) -> Result<JsonVal, String> {
        self.expect_byte(b'{')?;
        let mut map = BTreeMap::new();
        if self.eat(b'}') {
            return Ok(JsonVal::Obj(map));
        }
        loop {
            let k = self.parse_str()?;
            self.expect_byte(b':')?;
            let v = self.parse_val()?;
            map.insert(k, v);
            if !self.eat(b',') {
                self.expect_byte(b'}')?;
                return Ok(JsonVal::Obj(map));
            }
        }
    }
}
