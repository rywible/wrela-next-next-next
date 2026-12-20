use std::collections::{BTreeMap, VecDeque};

use archive_policy::activate::{
    ActivationError, ActivationPatch, ActivationRecord, Activator, ContinuationRollout,
    CoreAdmitObligation, MigrationProofStatus, PatchKind, RolloutDeployment, RolloutPatchSpec,
    RolloutSearchPolicy, RolloutWorker, SwitchCertificate,
};
use holw_core::core::Core;
use holw_core::hol::HolArena;
use holw_core::holb::decode_holb;
use holw_core::relation::Relationship;
use holw_core::sha256::{sha256, Hash};
use holw_sdk::{
    prove_policy_refines, prove_policy_surjective, prove_resource_bound,
    prove_truth_table_implements, PreludeRefs,
};

use crate::corpus::TaskSpec;
use crate::isa::{
    check_program_in_vm, eval_policy_in_vm, eval_program_in_vm, policy_preimages, Op4, Program,
    TruthTable, CHECKER_FUEL, POLICY_FUEL, PROG_FUEL,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FuelBucket {
    Search,
    CertProd,
    Check,
    Archive,
    Install,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct FuelBuckets {
    pub search_fuel: u64,
    pub cert_prod_fuel: u64,
    pub check_fuel: u64,
    pub archive_fuel: u64,
    pub install_fuel: u64,
}

impl FuelBuckets {
    pub const fn total(&self) -> u64 {
        self.search_fuel
            .saturating_add(self.cert_prod_fuel)
            .saturating_add(self.check_fuel)
            .saturating_add(self.archive_fuel)
            .saturating_add(self.install_fuel)
    }

    pub fn charge_bucket(&mut self, bucket: FuelBucket, amount: u64) {
        match bucket {
            FuelBucket::Search => self.search_fuel = self.search_fuel.saturating_add(amount),
            FuelBucket::CertProd => {
                self.cert_prod_fuel = self.cert_prod_fuel.saturating_add(amount)
            }
            FuelBucket::Check => self.check_fuel = self.check_fuel.saturating_add(amount),
            FuelBucket::Archive => self.archive_fuel = self.archive_fuel.saturating_add(amount),
            FuelBucket::Install => self.install_fuel = self.install_fuel.saturating_add(amount),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Budget {
    pub limit: u64,
    pub used: FuelBuckets,
}

impl Budget {
    pub const fn new(limit: u64) -> Self {
        Self {
            limit,
            used: FuelBuckets {
                search_fuel: 0,
                cert_prod_fuel: 0,
                check_fuel: 0,
                archive_fuel: 0,
                install_fuel: 0,
            },
        }
    }

    pub const fn remaining(&self) -> u64 {
        self.limit.saturating_sub(self.used.total())
    }

    pub fn try_charge(&mut self, bucket: FuelBucket, amount: u64) -> bool {
        if self.used.total().saturating_add(amount) > self.limit {
            return false;
        }
        self.used.charge_bucket(bucket, amount);
        true
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ArchiveSeed {
    pub task_name: String,
    pub spec: TruthTable,
    pub spec_hash: Hash,
    pub module_hash: Hash,
    pub program: Program,
    pub wasm_len: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Proposal {
    pub program: Program,
    pub hint_table: TruthTable,
    pub wasm: Vec<u8>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SolvedHit {
    pub task_idx: usize,
    pub task_name: String,
    pub spec_hash: Hash,
    pub table: TruthTable,
    pub program: Program,
    pub wasm: Vec<u8>,
    pub module_hash: Hash,
    pub impl_holb: Vec<u8>,
    pub rb_holb: Vec<u8>,
    pub attempt: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EvalOutcome {
    pub solved: u64,
    pub total: u64,
    pub fuel: FuelBuckets,
    pub proposals_checked: usize,
    pub hits: Vec<SolvedHit>,
    pub budget_exhausted: bool,
}

impl EvalOutcome {
    pub fn is_strictly_better_than(&self, incumbent: &Self) -> bool {
        self.solved > incumbent.solved
            || (self.solved == incumbent.solved && self.fuel.total() < incumbent.fuel.total())
    }
}

pub fn holb_op_count(holb: &[u8]) -> u64 {
    let mut arena = HolArena::new();
    decode_holb(&mut arena, holb)
        .map(|ops| ops.len() as u64)
        .unwrap_or(0)
}

struct CandidateStream {
    order: [Op4; 16],
    active_seeds: Vec<Program>,
    depth1_parents: Vec<Program>,
    parent_queue: VecDeque<Program>,
    phase: u8,
    d1_idx: usize,
    cur_parent: Option<Program>,
    child_idx: usize,
    max_depth: usize,
}

impl CandidateStream {
    fn new(order: [Op4; 16], active_seeds: Vec<Program>, max_depth: usize) -> Self {
        Self {
            order,
            active_seeds,
            depth1_parents: Vec::with_capacity(16),
            parent_queue: VecDeque::new(),
            phase: 0,
            d1_idx: 0,
            cur_parent: None,
            child_idx: 0,
            max_depth,
        }
    }
}

impl Iterator for CandidateStream {
    type Item = Program;

    fn next(&mut self) -> Option<Self::Item> {
        loop {
            match self.phase {
                0 => {
                    self.phase = 1;
                    return Some(Program::identity());
                }
                1 => {
                    if self.d1_idx < 16 {
                        let p = Program(vec![self.order[self.d1_idx]]);
                        self.d1_idx += 1;
                        self.depth1_parents.push(p.clone());
                        return Some(p);
                    }
                    self.phase = 2;
                    let split_at = self.depth1_parents.len() / 2;
                    for d1 in self.depth1_parents.drain(..split_at) {
                        self.parent_queue.push_back(d1);
                    }
                    for s in self.active_seeds.drain(..) {
                        self.parent_queue.push_back(s);
                    }
                    for d1 in self.depth1_parents.drain(..) {
                        self.parent_queue.push_back(d1);
                    }
                }
                _ => {
                    if self.cur_parent.is_none() {
                        match self.parent_queue.pop_front() {
                            Some(p) if p.0.len() < self.max_depth => {
                                self.cur_parent = Some(p);
                                self.child_idx = 0;
                            }
                            Some(_) => continue,
                            None => return None,
                        }
                    }
                    let parent = self.cur_parent.as_ref()?;
                    let op = self.order[self.child_idx];
                    self.child_idx += 1;
                    let mut ops = parent.0.clone();
                    ops.push(op);
                    let prog = Program(ops);
                    if prog.0.len() < self.max_depth {
                        self.parent_queue.push_back(prog.clone());
                    }
                    if self.child_idx >= 16 {
                        self.cur_parent = None;
                    }
                    return Some(prog);
                }
            }
        }
    }
}

fn load_ordered_seeds(
    order: &[Op4; 16],
    seeds: &[ArchiveSeed],
    budget: &mut Budget,
) -> (Vec<Program>, bool) {
    let preimages = policy_preimages(order);
    let mut ordered_seeds: Vec<&ArchiveSeed> = seeds.iter().collect();
    if let Some(pre) = preimages {
        ordered_seeds.sort_by_key(|s| {
            let mut key = [u32::MAX; 4];
            for (i, &op) in s.program.0.iter().take(4).enumerate() {
                key[i] = pre[op as usize];
            }
            (key, s.program.0.len())
        });
    }

    let mut active = Vec::new();
    let mut exhausted = false;
    for seed in ordered_seeds {
        if !budget.try_charge(FuelBucket::Archive, seed.wasm_len) {
            exhausted = true;
            break;
        }
        active.push(seed.program.clone());
    }
    (active, exhausted)
}

pub fn enumerate_candidates_with_policy(
    policy_wasm: &[u8],
    seeds: &[ArchiveSeed],
    max_proposals: usize,
    budget: &mut Budget,
) -> Result<Vec<Proposal>, String> {
    if max_proposals == 0 || budget.remaining() == 0 {
        return Ok(Vec::new());
    }

    let (order, policy_vm_fuel) = eval_policy_in_vm(policy_wasm, POLICY_FUEL)?;
    if !budget.try_charge(FuelBucket::Search, policy_vm_fuel) {
        return Ok(Vec::new());
    }

    let (active_seeds, _) = load_ordered_seeds(&order, seeds, budget);
    let mut proposals = Vec::with_capacity(max_proposals.min(256));
    for prog in CandidateStream::new(order, active_seeds, 4).take(max_proposals) {
        let wasm = prog.compile_wasm();
        let (table, vm_fuel) = eval_program_in_vm(&wasm, PROG_FUEL)?;
        if !budget.try_charge(FuelBucket::Search, vm_fuel) {
            break;
        }
        proposals.push(Proposal {
            program: prog,
            hint_table: table,
            wasm,
        });
    }
    Ok(proposals)
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CandidatePolicy {
    pub program: Program,
    pub wasm: Vec<u8>,
    pub preimages: [u32; 16],
}

pub fn enumerate_candidate_policies(
    current_policy_wasm: &[u8],
    max_candidates: usize,
    meta_budget: u64,
) -> Result<(Vec<CandidatePolicy>, u64), String> {
    let mut budget = Budget::new(meta_budget);
    let (order, init_fuel) = eval_policy_in_vm(current_policy_wasm, POLICY_FUEL)?;
    if !budget.try_charge(FuelBucket::Search, init_fuel) {
        return Ok((Vec::new(), budget.used.total()));
    }

    let mut surjective = Vec::new();
    for prog in CandidateStream::new(order, Vec::new(), 2).take(max_candidates) {
        let wasm = prog.compile_policy_wasm();
        let (p_order, p_fuel) = eval_policy_in_vm(&wasm, POLICY_FUEL)?;
        if !budget.try_charge(FuelBucket::Search, p_fuel) {
            break;
        }
        if let Some(preimages) = policy_preimages(&p_order) {
            surjective.push(CandidatePolicy {
                program: prog,
                wasm,
                preimages,
            });
        }
    }
    Ok((surjective, budget.used.total()))
}

#[allow(clippy::too_many_arguments)]
pub fn policy_install_cost(
    prelude: &PreludeRefs,
    policy_spec_hash: Hash,
    policy_wasm: &[u8],
    preimages: &[u32; 16],
    incumbent: Option<(Hash, Hash, &[u32; 16])>,
) -> Result<u64, String> {
    let (order, vm_fuel) = eval_policy_in_vm(policy_wasm, POLICY_FUEL)?;
    let table: TruthTable = order.map(|op| op as u32);
    let mod_hash = sha256(policy_wasm);

    let surj_holb =
        prove_policy_surjective(prelude, policy_spec_hash, mod_hash, preimages, POLICY_FUEL)
            .map_err(|e| format!("prove_policy_surjective: {e:?}"))?;
    let rb_holb = prove_resource_bound(prelude, mod_hash, &table, POLICY_FUEL)
        .map_err(|e| format!("prove_resource_bound: {e:?}"))?;

    let mut total = (policy_wasm.len() as u64)
        .saturating_add(vm_fuel)
        .saturating_add(holb_op_count(&surj_holb))
        .saturating_add(holb_op_count(&rb_holb));

    if let Some((old_thm, old_mod, old_pre)) = incumbent {
        let ref_holb = prove_policy_refines(
            prelude,
            old_thm,
            old_mod,
            old_pre,
            sha256(&surj_holb),
            mod_hash,
            preimages,
            POLICY_FUEL,
        )
        .map_err(|e| format!("prove_policy_refines: {e:?}"))?;
        total = total.saturating_add(holb_op_count(&ref_holb));
    }

    Ok(total)
}

#[allow(clippy::too_many_arguments)]
pub fn evaluate_tasks_budgeted(
    policy_wasm: &[u8],
    checker_wasm: &[u8],
    prelude: &PreludeRefs,
    tasks: &[TaskSpec],
    spec_hashes: &[Hash],
    seeds: &[ArchiveSeed],
    budget_limit: u64,
    max_proposals: usize,
    extra_install_fuel: u64,
    custom_proposals: Option<Vec<Proposal>>,
) -> Result<EvalOutcome, String> {
    assert_eq!(tasks.len(), spec_hashes.len());
    let mut budget = Budget::new(budget_limit);
    let mut budget_exhausted = false;

    if extra_install_fuel > 0 && !budget.try_charge(FuelBucket::Install, extra_install_fuel) {
        return Ok(EvalOutcome {
            solved: 0,
            total: tasks.len() as u64,
            fuel: budget.used,
            proposals_checked: 0,
            hits: Vec::new(),
            budget_exhausted: true,
        });
    }

    let mut solved_mask = vec![false; tasks.len()];
    let mut solved_count = 0usize;
    let mut hits: Vec<SolvedHit> = Vec::new();
    let mut proposals_checked = 0usize;

    let process_proposal = |attempt: usize,
                            prop: Proposal,
                            budget: &mut Budget,
                            solved_mask: &mut [bool],
                            solved_count: &mut usize,
                            hits: &mut Vec<SolvedHit>,
                            budget_exhausted: &mut bool|
     -> Result<bool, String> {
        for (idx, task) in tasks.iter().enumerate() {
            if solved_mask[idx] || prop.hint_table != task.table {
                continue;
            }
            let (accepted, chk_fuel) =
                check_program_in_vm(checker_wasm, &prop.program, &task.table, CHECKER_FUEL)?;
            if !budget.try_charge(FuelBucket::Check, chk_fuel) {
                *budget_exhausted = true;
                return Ok(false);
            }
            if !accepted {
                continue;
            }

            let module_hash = sha256(&prop.wasm);
            let impl_holb = prove_truth_table_implements(
                prelude,
                spec_hashes[idx],
                module_hash,
                &task.table,
                PROG_FUEL,
            )
            .map_err(|e| format!("prove_truth_table_implements: {e:?}"))?;
            let rb_holb = prove_resource_bound(prelude, module_hash, &task.table, PROG_FUEL)
                .map_err(|e| format!("prove_resource_bound: {e:?}"))?;

            let cert_ops = holb_op_count(&impl_holb) + holb_op_count(&rb_holb);
            let arch_cost = prop.wasm.len() as u64;
            if budget.remaining() < cert_ops.saturating_add(arch_cost) {
                *budget_exhausted = true;
                return Ok(false);
            }
            let _ = budget.try_charge(FuelBucket::CertProd, cert_ops);
            let _ = budget.try_charge(FuelBucket::Archive, arch_cost);

            solved_mask[idx] = true;
            *solved_count += 1;
            hits.push(SolvedHit {
                task_idx: idx,
                task_name: task.name.clone(),
                spec_hash: spec_hashes[idx],
                table: task.table,
                program: prop.program.clone(),
                wasm: prop.wasm.clone(),
                module_hash,
                impl_holb,
                rb_holb,
                attempt,
            });
            if *solved_count == tasks.len() {
                return Ok(false);
            }
        }
        Ok(true)
    };

    if let Some(ext_proposals) = custom_proposals {
        for (i, prop) in ext_proposals.into_iter().enumerate() {
            if i >= max_proposals {
                budget_exhausted = true;
                break;
            }
            let (_, vm_fuel) = eval_program_in_vm(&prop.wasm, PROG_FUEL)?;
            if !budget.try_charge(FuelBucket::Search, vm_fuel) {
                budget_exhausted = true;
                break;
            }
            proposals_checked += 1;
            if !process_proposal(
                i + 1,
                prop,
                &mut budget,
                &mut solved_mask,
                &mut solved_count,
                &mut hits,
                &mut budget_exhausted,
            )? {
                break;
            }
        }
    } else {
        let (order, policy_vm_fuel) = eval_policy_in_vm(policy_wasm, POLICY_FUEL)?;
        if !budget.try_charge(FuelBucket::Search, policy_vm_fuel) {
            return Ok(EvalOutcome {
                solved: 0,
                total: tasks.len() as u64,
                fuel: budget.used,
                proposals_checked: 0,
                hits,
                budget_exhausted: true,
            });
        }

        let (active_seeds, seeds_exhausted) = load_ordered_seeds(&order, seeds, &mut budget);
        budget_exhausted |= seeds_exhausted;

        for next_prog in CandidateStream::new(order, active_seeds, 4).take(max_proposals) {
            if solved_count >= tasks.len() {
                break;
            }
            let wasm = next_prog.compile_wasm();
            let (table, vm_fuel) = eval_program_in_vm(&wasm, PROG_FUEL)?;
            if !budget.try_charge(FuelBucket::Search, vm_fuel) {
                budget_exhausted = true;
                break;
            }
            proposals_checked += 1;
            let prop = Proposal {
                program: next_prog,
                hint_table: table,
                wasm,
            };
            if !process_proposal(
                proposals_checked,
                prop,
                &mut budget,
                &mut solved_mask,
                &mut solved_count,
                &mut hits,
                &mut budget_exhausted,
            )? {
                break;
            }
        }
    }

    debug_assert!(budget.used.total() <= budget.limit);
    Ok(EvalOutcome {
        solved: solved_count as u64,
        total: tasks.len() as u64,
        fuel: budget.used,
        proposals_checked,
        hits,
        budget_exhausted,
    })
}

pub const POLICY_SWITCH_CHECK_OVERHEAD_FUEL: u64 = 64;

const POLICY_UPGRADE_CATALOG_ID: u64 = 1;

pub fn policy_continuation_utility(eval: &EvalOutcome, horizon_fuel: u64) -> u64 {
    let remaining = horizon_fuel.saturating_sub(eval.fuel.total());
    1u64.saturating_add(
        eval.solved
            .saturating_mul(horizon_fuel.saturating_add(1))
            .saturating_add(remaining),
    )
}

pub fn build_policy_self_upgrade_rollout(
    incumbent_eval: &EvalOutcome,
    candidate_eval: &EvalOutcome,
    candidate_order: &[Op4; 16],
    candidate_install_fuel: u64,
    meta_search_fuel: u64,
    horizon_fuel: u64,
) -> (RolloutDeployment, ContinuationRollout, Vec<u64>) {
    let chk = POLICY_SWITCH_CHECK_OVERHEAD_FUEL;
    let after_check = horizon_fuel.saturating_sub(chk);
    let inc_utility = policy_continuation_utility(incumbent_eval, horizon_fuel);
    let cand_utility = policy_continuation_utility(candidate_eval, horizon_fuel);

    let deployment = RolloutDeployment {
        check_overhead_fuel: chk,
        search_step_fuel: meta_search_fuel,
        cert_check_fuel: candidate_eval.fuel.cert_prod_fuel,
        migration_fuel: candidate_eval.fuel.archive_fuel,
        install_fuel: candidate_install_fuel,
        workload_cost_per_job: (after_check / candidate_eval.total.max(1)).max(1),
        job_reward: 1,
    };

    let current_worker = RolloutWorker::per_sweep(after_check.max(1), inc_utility, true);
    let after_cand_probe = after_check
        .saturating_sub(candidate_install_fuel)
        .saturating_sub(1)
        .saturating_sub(chk);
    let cand_worker = RolloutWorker::per_sweep(after_cand_probe.max(1), cand_utility, true);

    let mut catalog = BTreeMap::new();
    catalog.insert(
        POLICY_UPGRADE_CATALOG_ID,
        RolloutPatchSpec::WorkerUpgrade {
            new_worker: cand_worker,
            install_cost: 0,
            migration_cost: 0,
            proof_check_cost: 0,
            next_policy: Some(RolloutSearchPolicy::halted(2)),
        },
    );

    let new_prior_order: Vec<u64> = candidate_order.iter().map(|op| *op as u64).collect();
    let rollout = ContinuationRollout {
        current_worker,
        current_policy: RolloutSearchPolicy::halted(1),
        candidate_patch: RolloutPatchSpec::PolicySelfUpgrade {
            new_policy: RolloutSearchPolicy {
                policy_id: 2,
                order: vec![POLICY_UPGRADE_CATALOG_ID],
                prior_weights: vec![16],
                step_cost: 1,
                search_budget_cap: 1,
            },
            install_cost: candidate_install_fuel,
            proof_check_cost: 0,
        },
        catalog,
    };

    (deployment, rollout, new_prior_order)
}

#[allow(clippy::too_many_arguments)]
pub fn activate_policy_upgrade(
    core: &mut Core,
    activator: &mut Activator,
    incumbent_eval: &EvalOutcome,
    candidate_eval: &EvalOutcome,
    candidate_order: &[Op4; 16],
    candidate_label: String,
    candidate_module_hash: Hash,
    candidate_surj_thm_hash: Hash,
    old_policy_hash: Hash,
    policy_spec_hash: Hash,
    refines_holb: &[u8],
    candidate_install_fuel: u64,
    meta_search_fuel: u64,
    search_cursor: u64,
    horizon_fuel: u64,
) -> Result<ActivationRecord, ActivationError> {
    let (deployment, rollout, new_prior_order) = build_policy_self_upgrade_rollout(
        incumbent_eval,
        candidate_eval,
        candidate_order,
        candidate_install_fuel,
        meta_search_fuel,
        horizon_fuel,
    );
    let snap = activator
        .sync_observation(core, search_cursor, horizon_fuel)
        .clone();
    let patch = ActivationPatch {
        candidate_module_hash,
        label: candidate_label,
        kind: PatchKind::PolicySelfUpgrade { new_prior_order },
        migration_status: MigrationProofStatus::Verified {
            migration_hash: candidate_module_hash,
            thm_hash: candidate_surj_thm_hash,
        },
    };
    let outcome = rollout.evaluate(&deployment, &snap);
    let cert = SwitchCertificate::issue(&snap, &patch, &outcome);
    let obligation = CoreAdmitObligation {
        holb: refines_holb,
        relationship: Relationship::Refines {
            old_module_hash: old_policy_hash,
            new_module_hash: candidate_module_hash,
            spec_hash: policy_spec_hash,
        },
    };
    activator.activate(core, &deployment, &rollout, &patch, &cert, Some(obligation))
}
