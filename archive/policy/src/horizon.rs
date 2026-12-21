use std::collections::BTreeMap;

use archive_prelude::PreludeHashes;
use holw_core::core::{Core, CoreError};
use holw_core::hol::HolArena;
use holw_core::holb::decode_holb;
use holw_core::relation::{AdmitEntry, Relationship, ALLOWED_FOUNDATIONAL_AXIOMS};
use holw_core::sha256::{sha256, to_hex, Hash};
use holw_sdk::detwasm::{eval_module_bytes, parse_det_wasm, Val, VmOutcome};
use mini_rust_to_wasm::{
    expected_checker_domain_thm_hash, precheck_checker_soundness, prove_checker_refines,
    prove_checker_resource_bound, prove_sound_checker_domain, CertError, CheckerDomain,
    DomainCheckInput, EqCheckerSpec, RefinesPair,
};

use crate::activate::{
    ActivationError, ActivationMode, ActivationPatch, ActivationRecord, ActivationSnapshot,
    Activator, ContinuationRollout, CoreAdmitObligation, MigrationProofStatus, PatchKind,
    RolloutDeployment, RolloutOutcome, SwitchCertificate,
};
use crate::domain::{PairTask, Prog2, CHECKER_FUEL};
use crate::obligation::Obligation;
use crate::search::CorpusEval;

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct CostBreakdown {
    pub search_fuel: u64,
    pub cert_prod_fuel: u64,
    pub check_fuel: u64,
    pub archive_fuel: u64,
    pub install_fuel: u64,
}

impl CostBreakdown {
    pub const fn total(&self) -> u64 {
        self.search_fuel
            .saturating_add(self.cert_prod_fuel)
            .saturating_add(self.check_fuel)
            .saturating_add(self.archive_fuel)
            .saturating_add(self.install_fuel)
    }

    pub const fn add(&self, other: &Self) -> Self {
        Self {
            search_fuel: self.search_fuel.saturating_add(other.search_fuel),
            cert_prod_fuel: self.cert_prod_fuel.saturating_add(other.cert_prod_fuel),
            check_fuel: self.check_fuel.saturating_add(other.check_fuel),
            archive_fuel: self.archive_fuel.saturating_add(other.archive_fuel),
            install_fuel: self.install_fuel.saturating_add(other.install_fuel),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum HorizonDecision {
    ContinueIncumbent,
    Switch,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HorizonArmResult {
    pub useful_checked_results: u64,
    pub accepted_equivs: u64,
    pub rejected_inequivs: u64,
    pub costs: CostBreakdown,
    pub remaining_fuel: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TrainingHorizonProjection {
    pub horizon_fuel: u64,
    pub projected_continue: u64,
    pub projected_switch: u64,
    pub decision: HorizonDecision,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HorizonEvaluation {
    pub horizon_fuel: u64,
    pub decision: HorizonDecision,
    pub executed: HorizonArmResult,
    pub counterfactual_only: HorizonArmResult,
}

impl HorizonEvaluation {
    pub fn continue_incumbent(&self) -> &HorizonArmResult {
        match self.decision {
            HorizonDecision::ContinueIncumbent => &self.executed,
            HorizonDecision::Switch => &self.counterfactual_only,
        }
    }

    pub fn switch_now(&self) -> &HorizonArmResult {
        match self.decision {
            HorizonDecision::Switch => &self.executed,
            HorizonDecision::ContinueIncumbent => &self.counterfactual_only,
        }
    }
}

#[derive(Debug, Clone)]
pub struct VerifiedChecker {
    pub label: String,
    pub wasm: Vec<u8>,
    pub module_hash: Hash,
    pub sound_thm_hash: Hash,
    pub resource_bound_thm_hash: Hash,
    pub sound_holb_len: usize,
    pub sound_holb_ops: u64,
    pub rb_holb_len: usize,
    pub rb_holb_ops: u64,
    pub sound_eval_fuel: u64,
    pub rb_eval_fuel: u64,
}

#[derive(Debug, Clone)]
pub struct CheckerStack {
    active: VerifiedChecker,
    fallbacks: Vec<VerifiedChecker>,
    activator: Activator,
    last_refines_holb_len: usize,
    last_refines_ops: u64,
}

pub struct CertContext<'a> {
    pub prelude: &'a PreludeHashes,
    pub spec: &'a EqCheckerSpec,
    pub prepared: &'a PreparedDomain,
}

impl CheckerStack {
    pub fn new(incumbent: VerifiedChecker) -> Self {
        let policy_hash = sha256(b"wrela.checker_search_policy.v1");
        let initial_snapshot =
            ActivationSnapshot::new(incumbent.module_hash, policy_hash, 0, 0, 0, [0u8; 32]);
        Self {
            active: incumbent,
            fallbacks: Vec::new(),
            activator: Activator::new(initial_snapshot, Vec::new()),
            last_refines_holb_len: 0,
            last_refines_ops: 0,
        }
    }

    /// Cold-install a certified initial checker when no prior incumbent exists in `core`.
    ///
    /// Unlike `try_promote_gated` (which requires a proved continuation-dominance switch theorem
    /// `ActivationMode::ProvedUpgrade`), `cold_install` records an explicit
    /// `ActivationMode::ColdInstall` audit entry without fabricating a synthetic baseline.
    pub fn cold_install(
        core: &mut Core,
        ctx: &CertContext<'_>,
        incumbent: VerifiedChecker,
        remaining_horizon: u64,
    ) -> Result<(Self, ActivationRecord), ActivationError> {
        let policy_hash = sha256(b"wrela.checker_search_policy.v1");
        let initial_snapshot = ActivationSnapshot::from_core(
            core,
            incumbent.module_hash,
            policy_hash,
            0,
            remaining_horizon,
        );
        let mut activator = Activator::new(initial_snapshot, Vec::new());
        let cold_ob = Obligation::for_prog2_checker(
            ctx.spec,
            ctx.prepared.domain.clone(),
            None,
            incumbent.module_hash,
            CHECKER_FUEL,
        )
        .map_err(|e| {
            ActivationError::CoreAdmitFailed(format!("build prog2 cold_install obligation: {e}"))
        })?;
        let record = activator.cold_install(
            core,
            format!("cold_install:{}", incumbent.label),
            incumbent.module_hash,
            MigrationProofStatus::NotRequired,
            &cold_ob,
        )?;
        debug_assert_eq!(record.activation_mode, ActivationMode::ColdInstall);
        debug_assert!(record.switch_thm_hash.is_none());
        Ok((
            Self {
                active: incumbent,
                fallbacks: Vec::new(),
                activator,
                last_refines_holb_len: 0,
                last_refines_ops: 0,
            },
            record,
        ))
    }

    pub fn active(&self) -> &VerifiedChecker {
        &self.active
    }

    pub fn fallbacks(&self) -> &[VerifiedChecker] {
        &self.fallbacks
    }

    pub fn activator(&self) -> &Activator {
        &self.activator
    }

    pub fn snapshot(&self) -> &ActivationSnapshot {
        self.activator.snapshot()
    }

    pub fn activations(&self) -> &[ActivationRecord] {
        self.activator.history()
    }

    pub fn last_refines_cost(&self) -> (usize, u64) {
        (self.last_refines_holb_len, self.last_refines_ops)
    }

    #[allow(clippy::too_many_arguments)]
    pub fn try_promote_gated(
        &mut self,
        core: &mut Core,
        ctx: &CertContext<'_>,
        label: String,
        challenger_wasm: Vec<u8>,
        override_sound_holb: Option<Vec<u8>>,
        deployment: &RolloutDeployment,
        rollout: &ContinuationRollout,
        search_cursor: u64,
        remaining_horizon: u64,
    ) -> Result<(&VerifiedChecker, ActivationRecord), ActivationError> {
        // Gate on continuation comparison against the real active policy BEFORE admitting
        // challenger proofs so a rejected switch never pollutes the CAS ledger.
        let pre_snap = self
            .activator
            .sync_observation(core, search_cursor, remaining_horizon)
            .clone();
        let pre_outcome = rollout.evaluate(deployment, &pre_snap);
        if pre_outcome.install_now <= pre_outcome.continue_current {
            return Err(ActivationError::ContinuationNotBetter {
                install_now: pre_outcome.install_now,
                continue_current: pre_outcome.continue_current,
            });
        }

        let verified = certify_and_admit_checker(
            core,
            ctx,
            label,
            challenger_wasm,
            override_sound_holb,
        )
        .map_err(ActivationError::CoreAdmitFailed)?;
        let ref_holb = prove_checker_refines(
            &ctx.prelude.refs,
            ctx.spec,
            RefinesPair {
                old_sound_thm_hash: self.active.sound_thm_hash,
                old_checker_hash: self.active.module_hash,
                new_sound_thm_hash: verified.sound_thm_hash,
                new_checker_hash: verified.module_hash,
            },
            &ctx.prepared.domain,
            CHECKER_FUEL,
        )
        .map_err(|e| ActivationError::CoreAdmitFailed(format!("prove_checker_refines: {e:?}")))?;
        let ref_ops = holb_op_count(&ref_holb);

        let snap = self
            .activator
            .sync_observation(core, search_cursor, remaining_horizon)
            .clone();
        let patch = ActivationPatch {
            candidate_module_hash: verified.module_hash,
            label: verified.label.clone(),
            kind: PatchKind::WorkerUpgrade,
            migration_status: MigrationProofStatus::Verified {
                migration_hash: verified.module_hash,
                thm_hash: verified.sound_thm_hash,
            },
        };
        let contract_obligation = Obligation::for_prog2_checker(
            ctx.spec,
            ctx.prepared.domain.clone(),
            Some(self.active.module_hash),
            verified.module_hash,
            CHECKER_FUEL,
        )
        .map_err(|e| ActivationError::CoreAdmitFailed(format!("build prog2 obligation: {e}")))?;
        let outcome = rollout.evaluate(deployment, &snap);
        let cert = SwitchCertificate::issue_with_obligation(
            &snap,
            &patch,
            &outcome,
            &contract_obligation,
        )
        .map_err(|e| ActivationError::CoreAdmitFailed(format!("issue v2 switch cert: {e}")))?;
        let obligation = CoreAdmitObligation {
            holb: &ref_holb,
            relationship: Relationship::Refines {
                old_module_hash: self.active.module_hash,
                new_module_hash: verified.module_hash,
                spec_hash: ctx.spec.spec_thm_hash,
            },
        };

        let record = self.activator.activate_with_obligation(
            core,
            deployment,
            rollout,
            &patch,
            &cert,
            Some(obligation),
            &contract_obligation,
        )?;
        debug_assert_eq!(self.activator.active_module_hash(), verified.module_hash);
        debug_assert_eq!(record.activation_mode, ActivationMode::ProvedUpgrade);
        debug_assert!(record.switch_thm_hash.is_some());

        self.last_refines_holb_len = ref_holb.len();
        self.last_refines_ops = ref_ops;
        let prev = std::mem::replace(&mut self.active, verified);
        self.fallbacks.push(prev);
        Ok((&self.active, record))
    }

    pub fn try_promote(
        &mut self,
        core: &mut Core,
        ctx: &CertContext<'_>,
        label: String,
        challenger_wasm: Vec<u8>,
        override_sound_holb: Option<Vec<u8>>,
    ) -> Result<&VerifiedChecker, String> {
        let jobs = ctx.prepared.check_specs.len() as u64;
        if jobs == 0 {
            return Err("cannot promote checker on empty prepared check_specs".to_owned());
        }
        let inc_mod = parse_det_wasm(&self.active.wasm)
            .map_err(|e| format!("parse active checker wasm: {e:?}"))?;
        let cand_mod = parse_det_wasm(&challenger_wasm)
            .map_err(|e| format!("parse challenger checker wasm: {e:?}"))?;

        let mut inc_fuel = 0u64;
        let mut cand_fuel = 0u64;
        for &(_, _, _, inp, _) in &ctx.prepared.check_specs {
            let inc_run = eval_module_bytes(&inc_mod, &inp, CHECKER_FUEL);
            let cand_run = eval_module_bytes(&cand_mod, &inp, CHECKER_FUEL);
            if !matches!(inc_run.outcome, VmOutcome::Ok(_)) {
                return Err(format!(
                    "active checker failed during fuel measurement: {:?}",
                    inc_run.outcome
                ));
            }
            if !matches!(cand_run.outcome, VmOutcome::Ok(_)) {
                return Err(format!(
                    "challenger checker failed during fuel measurement: {:?}",
                    cand_run.outcome
                ));
            }
            inc_fuel = inc_fuel.saturating_add(inc_run.fuel_used);
            cand_fuel = cand_fuel.saturating_add(cand_run.fuel_used);
        }
        if inc_fuel == 0 || cand_fuel == 0 {
            return Err(format!(
                "measured zero checker fuel (inc_fuel={inc_fuel}, cand_fuel={cand_fuel})"
            ));
        }
        if cand_fuel >= inc_fuel {
            return Err(format!(
                "challenger is not faster than active checker (cand_fuel={cand_fuel} >= inc_fuel={inc_fuel})"
            ));
        }

        let deployment = RolloutDeployment {
            check_overhead_fuel: 1,
            search_step_fuel: 0,
            cert_check_fuel: 0,
            migration_fuel: 0,
            install_fuel: 0,
            workload_cost_per_job: inc_fuel,
            job_reward: 1,
        };
        let rollout = ContinuationRollout::for_worker_upgrade(inc_fuel, cand_fuel, jobs, 0, 0, 0);
        let cursor = self.activator.snapshot().search_cursor;
        let horizon = inc_fuel.saturating_mul(100).max(100_000);
        let (active, _) = self
            .try_promote_gated(
                core,
                ctx,
                label,
                challenger_wasm,
                override_sound_holb,
                &deployment,
                &rollout,
                cursor,
                horizon,
            )
            .map_err(|e| e.to_string())?;
        Ok(active)
    }
}

pub struct PreparedDomain {
    pub prog_wasms: BTreeMap<Prog2, (Vec<u8>, Hash)>,
    pub domain: CheckerDomain,
    pub sample_accept: [u8; 4],
    pub sample_reject: [u8; 4],
    pub sample_accept_pair_idx: usize,
    pub sample_reject_pair_idx: usize,
    pub lhs_rhs_eval_fuel: u64,
    pub check_specs: Vec<(usize, Prog2, Prog2, [u8; 4], bool)>,
}

pub fn prepare_verification_domain(
    core: &mut Core,
    train: &[PairTask],
) -> Result<PreparedDomain, String> {
    fn register_prog(
        core: &mut Core,
        prog_wasms: &mut BTreeMap<Prog2, (Vec<u8>, Hash)>,
        prog: Prog2,
    ) -> Result<Hash, String> {
        if let Some((_, h)) = prog_wasms.get(&prog) {
            return Ok(*h);
        }
        let wasm = prog.compile_wasm();
        let h = core
            .put_wasm(&wasm)
            .map_err(|e| format!("put prog wasm: {e}"))?;
        prog_wasms.insert(prog, (wasm, h));
        Ok(h)
    }

    let mut prog_wasms = BTreeMap::new();
    let mut accepted = Vec::new();
    let mut rejected = Vec::new();
    let mut check_specs = Vec::new();
    let mut sample_accept = None;
    let mut sample_reject = None;
    let mut sample_accept_pair_idx = None;
    let mut sample_reject_pair_idx = None;
    let mut lhs_rhs_eval_fuel = 0u64;

    for (idx, pair) in train.iter().enumerate() {
        let lh = register_prog(core, &mut prog_wasms, pair.lhs)?;
        let rh = register_prog(core, &mut prog_wasms, pair.rhs)?;
        if pair.expected_equiv {
            if sample_accept.is_none() {
                sample_accept = Some(pair.input_word(0).to_le_bytes());
                sample_accept_pair_idx = Some(idx);
            }
            let l_mod = parse_det_wasm(&prog_wasms[&pair.lhs].0)
                .map_err(|e| format!("parse lhs: {e:?}"))?;
            let r_mod = parse_det_wasm(&prog_wasms[&pair.rhs].0)
                .map_err(|e| format!("parse rhs: {e:?}"))?;
            for x in 0..16u32 {
                let inp = pair.input_word(x).to_le_bytes();
                let l_run = eval_module_bytes(&l_mod, &inp, CHECKER_FUEL);
                let r_run = eval_module_bytes(&r_mod, &inp, CHECKER_FUEL);
                lhs_rhs_eval_fuel = lhs_rhs_eval_fuel
                    .saturating_add(l_run.fuel_used)
                    .saturating_add(r_run.fuel_used);
                accepted.push(mini_rust_to_wasm::EquivObligation {
                    lhs_hash: lh,
                    rhs_hash: rh,
                    input_bytes: inp,
                });
                check_specs.push((idx, pair.lhs, pair.rhs, inp, true));
            }
        } else {
            let x_diff = pair
                .lhs
                .first_diff_input(pair.rhs)
                .ok_or_else(|| format!("inequiv pair {} has no diff input", pair.name))?;
            let inp = pair.input_word(x_diff).to_le_bytes();
            if sample_reject.is_none() {
                sample_reject = Some(inp);
                sample_reject_pair_idx = Some(idx);
            }
            rejected.push(mini_rust_to_wasm::RejectObligation { input_bytes: inp });
            check_specs.push((idx, pair.lhs, pair.rhs, inp, false));
        }
    }

    Ok(PreparedDomain {
        prog_wasms,
        domain: CheckerDomain { accepted, rejected },
        sample_accept: sample_accept.ok_or("no equivalent pair in domain")?,
        sample_reject: sample_reject.ok_or("no inequivalent pair in domain")?,
        sample_accept_pair_idx: sample_accept_pair_idx.ok_or("no equivalent pair in domain")?,
        sample_reject_pair_idx: sample_reject_pair_idx.ok_or("no inequivalent pair in domain")?,
        lhs_rhs_eval_fuel,
        check_specs,
    })
}

pub fn holb_op_count(holb: &[u8]) -> u64 {
    let mut arena = HolArena::new();
    decode_holb(&mut arena, holb)
        .map(|ops| ops.len() as u64)
        .unwrap_or(0)
}

fn assert_foundational_only(entry: &AdmitEntry) -> Result<(), String> {
    let bad = entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS;
    if bad != 0 {
        return Err(format!("forbidden axiom bits admitted: 0x{bad:x}"));
    }
    Ok(())
}

fn measure_domain_eval_fuel(checker_wasm: &[u8], prepared: &PreparedDomain) -> Result<(u64, u64), String> {
    let c_mod = parse_det_wasm(checker_wasm).map_err(|e| format!("parse checker: {e:?}"))?;
    let mut sound_eval_fuel = 0u64;

    for &(_, lhs, rhs, inp, expect_equiv) in &prepared.check_specs {
        let c_run = eval_module_bytes(&c_mod, &inp, CHECKER_FUEL);
        sound_eval_fuel = sound_eval_fuel.saturating_add(c_run.fuel_used);
        if expect_equiv {
            let l_mod = parse_det_wasm(&prepared.prog_wasms[&lhs].0)
                .map_err(|e| format!("parse lhs: {e:?}"))?;
            let r_mod = parse_det_wasm(&prepared.prog_wasms[&rhs].0)
                .map_err(|e| format!("parse rhs: {e:?}"))?;
            let l_run = eval_module_bytes(&l_mod, &inp, CHECKER_FUEL);
            let r_run = eval_module_bytes(&r_mod, &inp, CHECKER_FUEL);
            sound_eval_fuel = sound_eval_fuel
                .saturating_add(l_run.fuel_used)
                .saturating_add(r_run.fuel_used);
        }
    }

    let rb_acc = eval_module_bytes(&c_mod, &prepared.sample_accept, CHECKER_FUEL).fuel_used;
    let rb_rej = eval_module_bytes(&c_mod, &prepared.sample_reject, CHECKER_FUEL).fuel_used;
    let rb_oof = eval_module_bytes(&c_mod, &prepared.sample_accept, 0).fuel_used;
    let rb_eval_fuel = rb_acc.saturating_add(rb_rej).saturating_add(rb_oof);
    Ok((sound_eval_fuel, rb_eval_fuel))
}

pub fn precheck_against_prepared(
    checker_wasm: &[u8],
    prepared: &PreparedDomain,
) -> Result<CheckerDomain, CertError> {
    let inputs: Vec<DomainCheckInput<'_>> = prepared
        .check_specs
        .iter()
        .map(|&(idx, lhs, rhs, inp, expect_equiv)| {
            let (lw, lh) = &prepared.prog_wasms[&lhs];
            let (rw, rh) = &prepared.prog_wasms[&rhs];
            DomainCheckInput {
                pair_index: idx,
                lhs_wasm: lw.as_slice(),
                rhs_wasm: rw.as_slice(),
                lhs_hash: *lh,
                rhs_hash: *rh,
                input_bytes: inp,
                expect_equiv,
            }
        })
        .collect();
    precheck_checker_soundness(checker_wasm, &inputs, CHECKER_FUEL)
}

pub fn certify_and_admit_checker(
    core: &mut Core,
    ctx: &CertContext<'_>,
    label: String,
    checker_wasm: Vec<u8>,
    override_sound_holb: Option<Vec<u8>>,
) -> Result<VerifiedChecker, String> {
    let module_hash = core
        .put_wasm(&checker_wasm)
        .map_err(|e| format!("put checker wasm: {e}"))?;

    let expected_sound_thm_hash = expected_checker_domain_thm_hash(
        ctx.spec,
        module_hash,
        &ctx.prepared.domain,
        CHECKER_FUEL,
    )
    .map_err(|e| format!("expected_checker_domain_thm_hash: {e:?}"))?;

    let sound_holb = match override_sound_holb {
        Some(bytes) => bytes,
        None => {
            let verified_domain = precheck_against_prepared(&checker_wasm, ctx.prepared)
                .map_err(|e| format!("precheck failed: {e}"))?;
            prove_sound_checker_domain(
                &ctx.prelude.refs,
                ctx.spec,
                module_hash,
                &verified_domain,
                CHECKER_FUEL,
            )
            .map_err(|e| format!("prove_sound_checker_domain: {e:?}"))?
        }
    };
    let sound_holb_ops = holb_op_count(&sound_holb);
    let sound_entry = core
        .admit(
            &sound_holb,
            Relationship::SoundChecker {
                checker_hash: module_hash,
                spec_hash: ctx.spec.spec_thm_hash,
            },
        )
        .map_err(|e: CoreError| format!("admit SoundChecker: {e}"))?;
    assert_foundational_only(&sound_entry)?;
    if sound_entry.thm_hash != expected_sound_thm_hash {
        return Err(format!(
            "soundness certificate hash {} does not match requested domain hash {}",
            to_hex(&sound_entry.thm_hash),
            to_hex(&expected_sound_thm_hash),
        ));
    }

    let rb_holb = prove_checker_resource_bound(
        &ctx.prelude.refs,
        module_hash,
        ctx.prepared.sample_accept,
        ctx.prepared.sample_reject,
        CHECKER_FUEL,
    )
    .map_err(|e| format!("prove_checker_resource_bound: {e:?}"))?;
    let rb_holb_ops = holb_op_count(&rb_holb);
    let rb_entry = core
        .admit(
            &rb_holb,
            Relationship::ResourceBound {
                module_hash,
                max_fuel: CHECKER_FUEL,
            },
        )
        .map_err(|e| format!("admit ResourceBound: {e}"))?;
    assert_foundational_only(&rb_entry)?;

    let checker_obligation = Obligation::for_prog2_checker(
        ctx.spec,
        ctx.prepared.domain.clone(),
        None,
        module_hash,
        CHECKER_FUEL,
    )
    .map_err(|e| format!("build checker obligation: {e}"))?;
    checker_obligation
        .verify(core)
        .map_err(|e| format!("checker obligation verify: {e}"))?;

    let (sound_eval_fuel, rb_eval_fuel) = measure_domain_eval_fuel(&checker_wasm, ctx.prepared)?;

    Ok(VerifiedChecker {
        label,
        wasm: checker_wasm,
        module_hash,
        sound_thm_hash: sound_entry.thm_hash,
        resource_bound_thm_hash: rb_entry.thm_hash,
        sound_holb_len: sound_holb.len(),
        sound_holb_ops,
        rb_holb_len: rb_holb.len(),
        rb_holb_ops,
        sound_eval_fuel,
        rb_eval_fuel,
    })
}

pub fn switch_overhead_costs(
    search_fuel: u64,
    challenger: &VerifiedChecker,
    refines_holb_len: usize,
    refines_ops: u64,
) -> CostBreakdown {
    CostBreakdown {
        search_fuel,
        cert_prod_fuel: challenger
            .sound_holb_ops
            .saturating_add(challenger.rb_holb_ops),
        check_fuel: challenger.sound_eval_fuel,
        archive_fuel: (challenger.wasm.len() as u64)
            .saturating_add(challenger.sound_holb_len as u64)
            .saturating_add(challenger.rb_holb_len as u64)
            .saturating_add(refines_holb_len as u64),
        install_fuel: challenger.rb_eval_fuel.saturating_add(refines_ops),
    }
}

pub fn project_switch_overhead_costs(
    search_fuel: u64,
    incumbent: &VerifiedChecker,
    challenger_wasm: &[u8],
    challenger_train_eval: &CorpusEval,
    ctx: &CertContext<'_>,
) -> Result<CostBreakdown, String> {
    let mut checker_domain_fuel = 0u64;
    for &(pair_idx, _, _, _, _) in &ctx.prepared.check_specs {
        let pair_fuel = *challenger_train_eval
            .per_pair_fuel
            .get(pair_idx)
            .ok_or_else(|| format!("missing per-pair training fuel for pair {pair_idx}"))?;
        checker_domain_fuel = checker_domain_fuel.saturating_add(pair_fuel);
    }
    let sound_eval_fuel = checker_domain_fuel.saturating_add(ctx.prepared.lhs_rhs_eval_fuel);

    let rb_acc = *challenger_train_eval
        .per_pair_fuel
        .get(ctx.prepared.sample_accept_pair_idx)
        .ok_or("missing sample_accept_pair_idx training fuel")?;
    let rb_rej = *challenger_train_eval
        .per_pair_fuel
        .get(ctx.prepared.sample_reject_pair_idx)
        .ok_or("missing sample_reject_pair_idx training fuel")?;
    let rb_eval_fuel = rb_acc.saturating_add(rb_rej);

    let new_checker_hash = sha256(challenger_wasm);
    let mut placeholder_sound_thm = incumbent.sound_thm_hash;
    placeholder_sound_thm[0] ^= 0xff;
    while placeholder_sound_thm == incumbent.sound_thm_hash
        || placeholder_sound_thm == ctx.prelude.refs.truth
        || placeholder_sound_thm == ctx.prelude.refs.and_def
    {
        placeholder_sound_thm[1] = placeholder_sound_thm[1].wrapping_add(1);
    }
    let ref_holb = prove_checker_refines(
        &ctx.prelude.refs,
        ctx.spec,
        RefinesPair {
            old_sound_thm_hash: incumbent.sound_thm_hash,
            old_checker_hash: incumbent.module_hash,
            new_sound_thm_hash: placeholder_sound_thm,
            new_checker_hash,
        },
        &ctx.prepared.domain,
        CHECKER_FUEL,
    )
    .map_err(|e| format!("project refines cost: {e:?}"))?;
    let refines_holb_len = ref_holb.len();
    let refines_ops = holb_op_count(&ref_holb);

    Ok(CostBreakdown {
        search_fuel,
        cert_prod_fuel: incumbent
            .sound_holb_ops
            .saturating_add(incumbent.rb_holb_ops),
        check_fuel: sound_eval_fuel,
        archive_fuel: (challenger_wasm.len() as u64)
            .saturating_add(incumbent.sound_holb_len as u64)
            .saturating_add(incumbent.rb_holb_len as u64)
            .saturating_add(refines_holb_len as u64),
        install_fuel: rb_eval_fuel.saturating_add(refines_ops),
    })
}

pub fn project_switch_from_training(
    horizon_fuel: u64,
    incumbent_train_fuel_per_sweep: u64,
    challenger_train_fuel_per_sweep: u64,
    pairs_per_sweep: u64,
    upfront_switch_cost: CostBreakdown,
) -> TrainingHorizonProjection {
    if incumbent_train_fuel_per_sweep == 0
        || challenger_train_fuel_per_sweep == 0
        || pairs_per_sweep == 0
    {
        return TrainingHorizonProjection {
            horizon_fuel,
            projected_continue: 0,
            projected_switch: 0,
            decision: HorizonDecision::ContinueIncumbent,
        };
    }

    let projected_continue = ((u128::from(horizon_fuel) * u128::from(pairs_per_sweep))
        / u128::from(incumbent_train_fuel_per_sweep)) as u64;
    let upfront_total = upfront_switch_cost.total();
    let projected_switch = if horizon_fuel > upfront_total {
        ((u128::from(horizon_fuel - upfront_total) * u128::from(pairs_per_sweep))
            / u128::from(challenger_train_fuel_per_sweep)) as u64
    } else {
        0
    };
    let decision = if projected_switch > projected_continue {
        HorizonDecision::Switch
    } else {
        HorizonDecision::ContinueIncumbent
    };

    TrainingHorizonProjection {
        horizon_fuel,
        projected_continue,
        projected_switch,
        decision,
    }
}

pub fn decide_switch_from_training(
    horizon_fuel: u64,
    incumbent_train_fuel_per_sweep: u64,
    challenger_train_fuel_per_sweep: u64,
    pairs_per_sweep: u64,
    upfront_switch_cost: CostBreakdown,
) -> HorizonDecision {
    project_switch_from_training(
        horizon_fuel,
        incumbent_train_fuel_per_sweep,
        challenger_train_fuel_per_sweep,
        pairs_per_sweep,
        upfront_switch_cost,
    )
    .decision
}

/// Continuation-aware switch decision comparing `install_now` against continuing the real
/// active search policy (`continue_current`, including any pending search) rather than a
/// frozen incumbent baseline. Ties stay on `HorizonDecision::ContinueIncumbent`.
pub fn decide_switch_from_rollout(
    deployment: &RolloutDeployment,
    rollout: &ContinuationRollout,
    snapshot: &ActivationSnapshot,
) -> (HorizonDecision, RolloutOutcome) {
    let outcome = rollout.evaluate(deployment, snapshot);
    let decision = if outcome.install_now > outcome.continue_current {
        HorizonDecision::Switch
    } else {
        HorizonDecision::ContinueIncumbent
    };
    (decision, outcome)
}

pub fn run_workload_stream_budgeted(
    checker_wasm: &[u8],
    workload: &[PairTask],
    horizon_fuel: u64,
    upfront_costs: CostBreakdown,
) -> Result<HorizonArmResult, String> {
    if workload.is_empty() {
        return Err("empty workload".into());
    }
    if upfront_costs.total() >= horizon_fuel {
        return Ok(HorizonArmResult {
            useful_checked_results: 0,
            accepted_equivs: 0,
            rejected_inequivs: 0,
            costs: upfront_costs,
            remaining_fuel: horizon_fuel.saturating_sub(upfront_costs.total()),
        });
    }

    let module = parse_det_wasm(checker_wasm).map_err(|e| format!("wasm parse: {e:?}"))?;
    let mut costs = upfront_costs;
    let mut remaining = horizon_fuel - upfront_costs.total();
    let mut useful = 0u64;
    let mut accepted = 0u64;
    let mut rejected = 0u64;
    let mut idx = 0usize;

    loop {
        let pair = &workload[idx];
        let run = eval_module_bytes(&module, &pair.packed16().to_le_bytes(), CHECKER_FUEL);
        if run.fuel_used > remaining {
            break;
        }
        let expected = if pair.expected_equiv { 1 } else { 0 };
        if run.outcome != VmOutcome::Ok(Some(Val::I32(expected))) {
            return Err(format!(
                "checker returned {:?} on {} (expected Ok(I32({expected})))",
                run.outcome, pair.name
            ));
        }
        remaining -= run.fuel_used;
        costs.check_fuel = costs.check_fuel.saturating_add(run.fuel_used);
        useful += 1;
        if pair.expected_equiv {
            accepted += 1;
        } else {
            rejected += 1;
        }
        idx = (idx + 1) % workload.len();
    }

    Ok(HorizonArmResult {
        useful_checked_results: useful,
        accepted_equivs: accepted,
        rejected_inequivs: rejected,
        costs,
        remaining_fuel: remaining,
    })
}

pub fn execute_horizon_decision(
    active_checker_wasm: &[u8],
    workload: &[PairTask],
    horizon_fuel: u64,
    decision: HorizonDecision,
    switch_upfront: CostBreakdown,
) -> Result<HorizonArmResult, String> {
    let upfront = match decision {
        HorizonDecision::ContinueIncumbent => CostBreakdown::default(),
        HorizonDecision::Switch => switch_upfront,
    };
    run_workload_stream_budgeted(active_checker_wasm, workload, horizon_fuel, upfront)
}

pub fn evaluate_horizon_with_decision(
    incumbent_wasm: &[u8],
    challenger_wasm: &[u8],
    workload: &[PairTask],
    horizon_fuel: u64,
    decision: HorizonDecision,
    switch_upfront: CostBreakdown,
) -> Result<HorizonEvaluation, String> {
    let (executed, counterfactual_only) = match decision {
        HorizonDecision::ContinueIncumbent => (
            run_workload_stream_budgeted(
                incumbent_wasm,
                workload,
                horizon_fuel,
                CostBreakdown::default(),
            )?,
            run_workload_stream_budgeted(
                challenger_wasm,
                workload,
                horizon_fuel,
                switch_upfront,
            )?,
        ),
        HorizonDecision::Switch => (
            run_workload_stream_budgeted(
                challenger_wasm,
                workload,
                horizon_fuel,
                switch_upfront,
            )?,
            run_workload_stream_budgeted(
                incumbent_wasm,
                workload,
                horizon_fuel,
                CostBreakdown::default(),
            )?,
        ),
    };
    Ok(HorizonEvaluation {
        horizon_fuel,
        decision,
        executed,
        counterfactual_only,
    })
}

#[cfg(test)]
mod tests {
    use std::fs;
    use std::path::PathBuf;
    use std::sync::atomic::{AtomicU64, Ordering};

    use archive_prelude::admit_prelude;
    use holw_core::core::Core;
    use mini_rust_to_wasm::{
        admit_eq_checker_spec, compile_file_to_wasm, load_eq_checker_spec,
    };

    use super::{
        certify_and_admit_checker, decide_switch_from_rollout, prepare_verification_domain,
        CertContext, CheckerStack, HorizonDecision,
    };
    use crate::activate::{
        verify_activation_audit_log, ActivationError, ActivationMode, ContinuationRollout,
        RolloutDeployment,
    };
    use crate::domain::training_pairs;
    use crate::search::search_best_challenger;

    fn temp_dir(tag: &str) -> PathBuf {
        static CTR: AtomicU64 = AtomicU64::new(0);
        let id = CTR.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "wrela_horizon_pr21_{tag}_{}_{id}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create temp dir");
        dir
    }

    #[test]
    fn checker_stack_cold_install_then_rejected_and_proved_upgrade_replay_cleanly() {
        let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .unwrap()
            .parent()
            .unwrap()
            .to_path_buf();
        let spec = load_eq_checker_spec(&root.join("specs/contracts/eq_checker.rs")).expect("spec");
        let v0_wasm =
            compile_file_to_wasm(&root.join("archive/checkers/eq_checker_v0.rs")).expect("compile v0");
        let train = training_pairs();

        let cas_dir = temp_dir("cold_then_proved");
        let mut core = Core::open(&cas_dir).expect("open cas");
        let prelude = admit_prelude(&mut core).expect("admit prelude");
        admit_eq_checker_spec(&mut core, &spec).expect("admit spec");
        let prepared = prepare_verification_domain(&mut core, &train).expect("prepare domain");
        let ctx = CertContext {
            prelude: &prelude,
            spec: &spec,
            prepared: &prepared,
        };

        let v0 = certify_and_admit_checker(&mut core, &ctx, "eq_checker_v0".into(), v0_wasm, None)
            .expect("certify v0");
        let search = search_best_challenger(&v0.wasm, &train).expect("search");
        let inc_sweep_fuel = search.baseline_train.total_fuel;
        let cand_sweep_fuel = search.winner.train_eval.total_fuel;
        let jobs = train.len() as u64;
        let horizon = inc_sweep_fuel.saturating_mul(20);
        let (mut stack, cold_rec) =
            CheckerStack::cold_install(&mut core, &ctx, v0.clone(), horizon)
                .expect("cold_install v0");
        assert_eq!(cold_rec.activation_mode, ActivationMode::ColdInstall);
        assert_eq!(cold_rec.switch_thm_hash, None);

        let deploy = RolloutDeployment {
            check_overhead_fuel: 10,
            search_step_fuel: 5,
            cert_check_fuel: 5,
            migration_fuel: 0,
            install_fuel: 5,
            workload_cost_per_job: inc_sweep_fuel,
            job_reward: 1,
        };

        let tie_rollout =
            ContinuationRollout::for_worker_upgrade(inc_sweep_fuel, inc_sweep_fuel, jobs, 0, 0, 0);
        let (tie_dec, _) = decide_switch_from_rollout(&deploy, &tie_rollout, stack.snapshot());
        assert_eq!(tie_dec, HorizonDecision::ContinueIncumbent);
        let entries_before = core.entries().len();
        let tie_err = stack
            .try_promote_gated(
                &mut core,
                &ctx,
                search.winner.label.clone(),
                search.winner.wasm.clone(),
                None,
                &deploy,
                &tie_rollout,
                1,
                horizon,
            )
            .expect_err("tie rollout must be rejected");
        assert!(matches!(
            tie_err,
            ActivationError::ContinuationNotBetter { .. }
        ));
        assert_eq!(core.entries().len(), entries_before);
        assert_eq!(stack.active().module_hash, v0.module_hash);

        let win_rollout =
            ContinuationRollout::for_worker_upgrade(inc_sweep_fuel, cand_sweep_fuel, jobs, 5, 0, 5);
        let (win_dec, _) = decide_switch_from_rollout(&deploy, &win_rollout, stack.snapshot());
        assert_eq!(win_dec, HorizonDecision::Switch);
        let (promoted, up_rec) = stack
            .try_promote_gated(
                &mut core,
                &ctx,
                search.winner.label.clone(),
                search.winner.wasm.clone(),
                None,
                &deploy,
                &win_rollout,
                1,
                horizon,
            )
            .expect("positive upgrade must succeed");
        assert_ne!(promoted.module_hash, v0.module_hash);
        assert_eq!(up_rec.activation_mode, ActivationMode::ProvedUpgrade);
        assert!(up_rec.switch_thm_hash.is_some());

        let replayed = Core::replay(&cas_dir).expect("replay horizon cas");
        let verified = verify_activation_audit_log(&replayed).expect("verify horizon audit log");
        assert_eq!(verified.len(), 2);
        assert_eq!(verified[0], cold_rec);
        assert_eq!(verified[1], up_rec);

        let _ = fs::remove_dir_all(&cas_dir);
    }

    #[test]
    fn try_promote_rejects_slower_challenger_cleanly() {
        let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .unwrap()
            .parent()
            .unwrap()
            .to_path_buf();
        let spec = load_eq_checker_spec(&root.join("specs/contracts/eq_checker.rs")).expect("spec");
        let v0_wasm =
            compile_file_to_wasm(&root.join("archive/checkers/eq_checker_v0.rs")).expect("compile v0");
        let train = training_pairs();

        let mut core = Core::in_memory();
        let prelude = admit_prelude(&mut core).expect("admit prelude");
        admit_eq_checker_spec(&mut core, &spec).expect("admit spec");
        let prepared = prepare_verification_domain(&mut core, &train).expect("prepare domain");
        let ctx = CertContext {
            prelude: &prelude,
            spec: &spec,
            prepared: &prepared,
        };

        let search = search_best_challenger(&v0_wasm, &train).expect("search");
        let fast = certify_and_admit_checker(
            &mut core,
            &ctx,
            search.winner.label.clone(),
            search.winner.wasm.clone(),
            None,
        )
        .expect("certify fast winner");
        let mut stack = CheckerStack::new(fast.clone());

        let entries_before = core.entries().len();
        let err = stack
            .try_promote(
                &mut core,
                &ctx,
                "slower_v0".to_owned(),
                v0_wasm,
                None,
            )
            .expect_err("slower challenger must be rejected by try_promote");
        assert!(
            err.contains("not faster"),
            "expected slower-challenger rejection message, got: {err}"
        );
        assert_eq!(stack.active().module_hash, fast.module_hash);
        assert!(stack.fallbacks().is_empty());
        assert_eq!(core.entries().len(), entries_before);
    }
}
