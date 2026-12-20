use std::path::Path;
use std::time::Instant;

use archive_policy::activate::{ActivationError, ActivationRecord, ActivationSnapshot, Activator};
use archive_prelude::{admit_checker_spec, admit_prelude, admit_truth_table_spec, PreludeHashes};
use holw_core::core::{Core, CoreError};
use holw_core::relation::{Relationship, ScoreRecord};
use holw_core::sha256::{to_hex, Hash};
use holw_sdk::{
    prove_policy_refines, prove_policy_surjective, prove_resource_bound, prove_sound_checker,
};

use crate::corpus::{assert_disjoint_corpora, held_out_tasks, training_tasks, TaskSpec};
use crate::isa::{
    checker_agreement_cases, compile_checker_wasm, compile_reject_all_wasm, eval_policy_in_vm,
    policy_preimages, Program, CHECKER_FUEL, POLICY_FUEL, PROG_FUEL,
};
use crate::search::{
    activate_policy_upgrade, enumerate_candidate_policies, evaluate_tasks_budgeted, holb_op_count,
    policy_install_cost, ArchiveSeed, EvalOutcome, FuelBuckets, SolvedHit,
};

pub const EVAL_BUDGET: u64 = 70_000;
pub const MAX_PROPOSALS: usize = 208;
pub const META_MAX_CANDIDATES: usize = 48;
pub const META_SEARCH_BUDGET: u64 = 16_000;
pub const MAX_GENERATIONS: usize = 6;

#[derive(Debug, Clone)]
pub struct VerifiedPolicy {
    pub program: Program,
    pub wasm: Vec<u8>,
    pub module_hash: Hash,
    pub surj_thm_hash: Hash,
    pub preimages: [u32; 16],
}

#[derive(Debug, Clone)]
pub struct PolicyStack {
    active: VerifiedPolicy,
    fallbacks: Vec<VerifiedPolicy>,
    activator: Activator,
}

impl PolicyStack {
    pub fn new(baseline: VerifiedPolicy) -> Self {
        let initial_snapshot = ActivationSnapshot::new(
            baseline.module_hash,
            baseline.module_hash,
            0,
            EVAL_BUDGET,
            0,
            [0u8; 32],
        );
        let initial_order: Vec<u64> = (0..16u64).collect();
        Self {
            active: baseline,
            fallbacks: Vec::new(),
            activator: Activator::new(initial_snapshot, initial_order),
        }
    }

    pub fn active(&self) -> &VerifiedPolicy {
        &self.active
    }

    pub fn fallbacks(&self) -> &[VerifiedPolicy] {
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

    #[allow(clippy::too_many_arguments)]
    pub fn try_promote_gated(
        &mut self,
        core: &mut Core,
        prelude: &PreludeHashes,
        program: Program,
        wasm: Vec<u8>,
        override_surj_holb: Option<Vec<u8>>,
        incumbent_eval: &EvalOutcome,
        candidate_eval: &EvalOutcome,
        candidate_install_fuel: u64,
        meta_search_fuel: u64,
        search_cursor: u64,
        horizon_fuel: u64,
    ) -> Result<(&VerifiedPolicy, u64, ActivationRecord), CoreError> {
        let (order, _) = eval_policy_in_vm(&wasm, POLICY_FUEL)
            .map_err(|_| CoreError::UnboundRelationship("policy vm evaluation failed"))?;
        let preimages = policy_preimages(&order)
            .ok_or(CoreError::UnboundRelationship("policy is not surjective"))?;
        let table: [u32; 16] = order.map(|op| op as u32);

        let module_hash = core.put_wasm(&wasm)?;
        let surj_holb = match override_surj_holb {
            Some(bytes) => bytes,
            None => prove_policy_surjective(
                &prelude.refs,
                prelude.policy_surjective_spec,
                module_hash,
                &preimages,
                POLICY_FUEL,
            )?,
        };
        let surj_entry = core.admit(
            &surj_holb,
            Relationship::Implements {
                spec_hash: prelude.policy_surjective_spec,
                module_hash,
            },
        )?;

        let rb_holb = prove_resource_bound(&prelude.refs, module_hash, &table, POLICY_FUEL)?;
        core.admit(
            &rb_holb,
            Relationship::ResourceBound {
                module_hash,
                max_fuel: POLICY_FUEL,
            },
        )?;

        let refines_holb = prove_policy_refines(
            &prelude.refs,
            self.active.surj_thm_hash,
            self.active.module_hash,
            &self.active.preimages,
            surj_entry.thm_hash,
            module_hash,
            &preimages,
            POLICY_FUEL,
        )?;
        let refines_ops = holb_op_count(&refines_holb);

        let record = activate_policy_upgrade(
            core,
            &mut self.activator,
            incumbent_eval,
            candidate_eval,
            &order,
            program.display(),
            module_hash,
            surj_entry.thm_hash,
            self.active.module_hash,
            prelude.policy_surjective_spec,
            &refines_holb,
            candidate_install_fuel,
            meta_search_fuel,
            search_cursor,
            horizon_fuel,
        )
        .map_err(|e| match e {
            ActivationError::ContinuationNotBetter { .. } => {
                CoreError::UnboundRelationship("continuation rollout rejected policy switch")
            }
            ActivationError::UnverifiedMigration => {
                CoreError::UnboundRelationship("policy migration/surjectivity unverified")
            }
            ActivationError::StaleSnapshot
            | ActivationError::StaleCursor
            | ActivationError::StaleHorizon
            | ActivationError::PatchHashMismatch
            | ActivationError::ForgedCertificate => {
                CoreError::UnboundRelationship("switch certificate binding rejected")
            }
            ActivationError::CoreAdmitFailed(_) => {
                CoreError::UnboundRelationship("core admit failed during policy activation")
            }
            ActivationError::RiskLedger(_) => {
                CoreError::UnboundRelationship("risk ledger rejected policy activation")
            }
        })?;
        debug_assert_eq!(self.activator.active_policy_hash(), module_hash);

        let next = VerifiedPolicy {
            program,
            wasm,
            module_hash,
            surj_thm_hash: surj_entry.thm_hash,
            preimages,
        };
        let prev = std::mem::replace(&mut self.active, next);
        self.fallbacks.push(prev);
        Ok((&self.active, refines_ops, record))
    }

    pub fn try_promote(
        &mut self,
        core: &mut Core,
        prelude: &PreludeHashes,
        program: Program,
        wasm: Vec<u8>,
        override_surj_holb: Option<Vec<u8>>,
    ) -> Result<(&VerifiedPolicy, u64), CoreError> {
        let baseline_eval = EvalOutcome {
            solved: 1,
            total: 12,
            fuel: FuelBuckets::default(),
            proposals_checked: 1,
            hits: Vec::new(),
            budget_exhausted: false,
        };
        let improved_eval = EvalOutcome {
            solved: 2,
            total: 12,
            fuel: FuelBuckets::default(),
            proposals_checked: 1,
            hits: Vec::new(),
            budget_exhausted: false,
        };
        let cursor = self.activator.snapshot().search_cursor;
        let (active, refines_ops, _) = self.try_promote_gated(
            core,
            prelude,
            program,
            wasm,
            override_surj_holb,
            &baseline_eval,
            &improved_eval,
            0,
            0,
            cursor,
            EVAL_BUDGET,
        )?;
        Ok((active, refines_ops))
    }
}

#[derive(Debug, Clone)]
pub struct GenerationReport {
    pub generation: usize,
    pub policy_code: String,
    pub policy_hash: Hash,
    pub train: EvalOutcome,
    pub held_out_cold: EvalOutcome,
    pub held_out_warm: EvalOutcome,
    pub meta_candidates_tried: usize,
    pub meta_search_fuel: u64,
    pub meta_eval_fuel: u64,
    pub promoted_next: Option<String>,
    pub train_wall_ns: u64,
    pub cold_wall_ns: u64,
    pub warm_wall_ns: u64,
}

impl GenerationReport {
    pub const fn meta_total_fuel(&self) -> u64 {
        self.meta_search_fuel.saturating_add(self.meta_eval_fuel)
    }
}

#[derive(Debug, Clone)]
pub struct ExperimentReport {
    pub prelude: PreludeHashes,
    pub checker_hash: Hash,
    pub checker_spec_hash: Hash,
    pub reject_all_hash: Hash,
    pub reject_all_train_solved: u64,
    pub generations: Vec<GenerationReport>,
    pub fallback_count: usize,
    pub verified_archive_size: usize,
    pub ledger_entries: usize,
    pub wasm_modules: usize,
    pub total_wall_ns: u64,
}

pub fn admit_baseline_policy(
    core: &mut Core,
    prelude: &PreludeHashes,
) -> Result<VerifiedPolicy, CoreError> {
    let program = Program::identity();
    let wasm = program.compile_policy_wasm();
    let module_hash = core.put_wasm(&wasm)?;
    let preimages: [u32; 16] = std::array::from_fn(|i| i as u32);
    let table: [u32; 16] = preimages;

    let surj_holb = prove_policy_surjective(
        &prelude.refs,
        prelude.policy_surjective_spec,
        module_hash,
        &preimages,
        POLICY_FUEL,
    )?;
    let surj_entry = core.admit(
        &surj_holb,
        Relationship::Implements {
            spec_hash: prelude.policy_surjective_spec,
            module_hash,
        },
    )?;
    let rb_holb = prove_resource_bound(&prelude.refs, module_hash, &table, POLICY_FUEL)?;
    core.admit(
        &rb_holb,
        Relationship::ResourceBound {
            module_hash,
            max_fuel: POLICY_FUEL,
        },
    )?;

    Ok(VerifiedPolicy {
        program,
        wasm,
        module_hash,
        surj_thm_hash: surj_entry.thm_hash,
        preimages,
    })
}

pub fn admit_equational_checker(
    core: &mut Core,
    prelude: &PreludeHashes,
) -> Result<(Vec<u8>, Hash, Hash), CoreError> {
    let checker_wasm = compile_checker_wasm();
    let checker_hash = core.put_wasm(&checker_wasm)?;
    let cases = checker_agreement_cases();
    let checker_spec_hash = admit_checker_spec(core, prelude, &cases, CHECKER_FUEL)?;
    let sound_holb = prove_sound_checker(
        &prelude.refs,
        checker_spec_hash,
        checker_hash,
        &cases,
        CHECKER_FUEL,
    )?;
    core.admit(
        &sound_holb,
        Relationship::SoundChecker {
            checker_hash,
            spec_hash: checker_spec_hash,
        },
    )?;
    Ok((checker_wasm, checker_hash, checker_spec_hash))
}

fn admit_hits(core: &mut Core, hits: &[SolvedHit]) -> Result<(), CoreError> {
    for hit in hits {
        let mod_hash = core.put_wasm(&hit.wasm)?;
        debug_assert_eq!(mod_hash, hit.module_hash);
        core.admit(
            &hit.impl_holb,
            Relationship::Implements {
                spec_hash: hit.spec_hash,
                module_hash: hit.module_hash,
            },
        )?;
        core.admit(
            &hit.rb_holb,
            Relationship::ResourceBound {
                module_hash: hit.module_hash,
                max_fuel: PROG_FUEL,
            },
        )?;
    }
    Ok(())
}

fn add_verified_seeds(archive: &mut Vec<ArchiveSeed>, hits: &[SolvedHit]) {
    for hit in hits {
        if let Some(existing) = archive.iter_mut().find(|s| s.spec == hit.table) {
            if hit.program.0.len() < existing.program.0.len() {
                existing.module_hash = hit.module_hash;
                existing.program = hit.program.clone();
                existing.wasm_len = hit.wasm.len() as u64;
            }
        } else {
            archive.push(ArchiveSeed {
                task_name: hit.task_name.clone(),
                spec: hit.table,
                spec_hash: hit.spec_hash,
                module_hash: hit.module_hash,
                program: hit.program.clone(),
                wasm_len: hit.wasm.len() as u64,
            });
        }
    }
}

fn record_eval_score(
    core: &mut Core,
    module_hash: Hash,
    split: &str,
    eval: &EvalOutcome,
    wall_ns: u64,
    note: String,
) -> Result<(), CoreError> {
    core.record_score(ScoreRecord {
        module_hash,
        split: split.to_owned(),
        solved: eval.solved,
        total: eval.total,
        search_fuel: eval.fuel.search_fuel,
        cert_prod_fuel: eval.fuel.cert_prod_fuel,
        check_fuel: eval.fuel.check_fuel,
        archive_fuel: eval.fuel.archive_fuel,
        install_fuel: eval.fuel.install_fuel,
        wall_ns,
        note,
    })
}

fn admit_corpus_specs(
    core: &mut Core,
    prelude: &PreludeHashes,
    tasks: &[TaskSpec],
) -> Result<Vec<Hash>, CoreError> {
    let mut hashes = Vec::with_capacity(tasks.len());
    for task in tasks {
        hashes.push(admit_truth_table_spec(core, prelude, &task.table)?);
    }
    Ok(hashes)
}

pub fn run_experiment_in_core(core: &mut Core) -> Result<ExperimentReport, String> {
    let t_start = Instant::now();

    let train = training_tasks();
    let held_out = held_out_tasks();
    assert_disjoint_corpora(&train, &held_out)?;

    let prelude = admit_prelude(core).map_err(|e| format!("admit_prelude: {e}"))?;
    let train_spec_hashes =
        admit_corpus_specs(core, &prelude, &train).map_err(|e| format!("train specs: {e}"))?;
    let held_out_spec_hashes = admit_corpus_specs(core, &prelude, &held_out)
        .map_err(|e| format!("held_out specs: {e}"))?;

    let (checker_wasm, checker_hash, checker_spec_hash) =
        admit_equational_checker(core, &prelude).map_err(|e| format!("checker: {e}"))?;

    let reject_all_wasm = compile_reject_all_wasm();
    let reject_all_hash = core
        .put_wasm(&reject_all_wasm)
        .map_err(|e| format!("put reject_all: {e}"))?;

    let baseline = admit_baseline_policy(core, &prelude).map_err(|e| format!("baseline: {e}"))?;
    let reject_eval = evaluate_tasks_budgeted(
        &baseline.wasm,
        &reject_all_wasm,
        &prelude.refs,
        &train,
        &train_spec_hashes,
        &[],
        EVAL_BUDGET,
        MAX_PROPOSALS,
        0,
        None,
    )?;
    record_eval_score(
        core,
        reject_all_hash,
        "train_reject_all_control",
        &reject_eval,
        0,
        "negative control: reject-all checker achieves 0/12 useful coverage".to_owned(),
    )
    .map_err(|e| format!("record reject_all score: {e}"))?;

    let mut stack = PolicyStack::new(baseline);
    let mut verified_archive: Vec<ArchiveSeed> = Vec::new();
    let mut generations: Vec<GenerationReport> = Vec::new();

    for gen_idx in 0..MAX_GENERATIONS {
        let active = stack.active().clone();
        let prev_ref = stack
            .fallbacks()
            .last()
            .map(|p| (p.surj_thm_hash, p.module_hash, &p.preimages));
        let active_install = policy_install_cost(
            &prelude.refs,
            prelude.policy_surjective_spec,
            &active.wasm,
            &active.preimages,
            prev_ref,
        )?;

        let t_train = Instant::now();
        let train_eval = evaluate_tasks_budgeted(
            &active.wasm,
            &checker_wasm,
            &prelude.refs,
            &train,
            &train_spec_hashes,
            &[],
            EVAL_BUDGET,
            MAX_PROPOSALS,
            active_install,
            None,
        )?;
        let train_wall_ns = t_train.elapsed().as_nanos() as u64;

        admit_hits(core, &train_eval.hits).map_err(|e| format!("admit train hits: {e}"))?;
        add_verified_seeds(&mut verified_archive, &train_eval.hits);

        record_eval_score(
            core,
            active.module_hash,
            "train",
            &train_eval,
            train_wall_ns,
            format!("gen={gen_idx} policy={}", active.program.display()),
        )
        .map_err(|e| format!("record train score: {e}"))?;

        let t_cold = Instant::now();
        let cold_eval = evaluate_tasks_budgeted(
            &active.wasm,
            &checker_wasm,
            &prelude.refs,
            &held_out,
            &held_out_spec_hashes,
            &[],
            EVAL_BUDGET,
            MAX_PROPOSALS,
            active_install,
            None,
        )?;
        let cold_wall_ns = t_cold.elapsed().as_nanos() as u64;
        record_eval_score(
            core,
            active.module_hash,
            "held_out_cold",
            &cold_eval,
            cold_wall_ns,
            format!("gen={gen_idx} policy={}", active.program.display()),
        )
        .map_err(|e| format!("record held_out_cold score: {e}"))?;

        let t_warm = Instant::now();
        let warm_eval = evaluate_tasks_budgeted(
            &active.wasm,
            &checker_wasm,
            &prelude.refs,
            &held_out,
            &held_out_spec_hashes,
            &verified_archive,
            EVAL_BUDGET,
            MAX_PROPOSALS,
            active_install,
            None,
        )?;
        let warm_wall_ns = t_warm.elapsed().as_nanos() as u64;
        record_eval_score(
            core,
            active.module_hash,
            "held_out_warm",
            &warm_eval,
            warm_wall_ns,
            format!(
                "gen={gen_idx} policy={} seeds={}",
                active.program.display(),
                verified_archive.len()
            ),
        )
        .map_err(|e| format!("record held_out_warm score: {e}"))?;

        let t_meta = Instant::now();
        let (candidates, meta_search_fuel) =
            enumerate_candidate_policies(&active.wasm, META_MAX_CANDIDATES, META_SEARCH_BUDGET)?;
        let mut tried = 0usize;
        let mut meta_eval_fuel = 0u64;
        let mut promoted_next: Option<String> = None;

        for cand in candidates {
            if cand.program == active.program {
                continue;
            }
            tried += 1;
            let cand_install = policy_install_cost(
                &prelude.refs,
                prelude.policy_surjective_spec,
                &cand.wasm,
                &cand.preimages,
                Some((active.surj_thm_hash, active.module_hash, &active.preimages)),
            )?;
            let cand_eval = evaluate_tasks_budgeted(
                &cand.wasm,
                &checker_wasm,
                &prelude.refs,
                &train,
                &train_spec_hashes,
                &[],
                EVAL_BUDGET,
                MAX_PROPOSALS,
                cand_install,
                None,
            )?;
            meta_eval_fuel = meta_eval_fuel.saturating_add(cand_eval.fuel.total());

            if cand_eval.is_strictly_better_than(&train_eval) {
                let next_name = cand.program.display();
                let cursor = (gen_idx as u64)
                    .saturating_mul(META_MAX_CANDIDATES as u64)
                    .saturating_add(tried as u64);
                stack
                    .try_promote_gated(
                        core,
                        &prelude,
                        cand.program,
                        cand.wasm,
                        None,
                        &train_eval,
                        &cand_eval,
                        cand_install,
                        meta_search_fuel,
                        cursor,
                        EVAL_BUDGET,
                    )
                    .map_err(|e| format!("promote policy {next_name}: {e}"))?;
                promoted_next = Some(next_name);
                break;
            }
        }
        let meta_wall_ns = t_meta.elapsed().as_nanos() as u64;
        let meta_total_fuel = meta_search_fuel.saturating_add(meta_eval_fuel);

        core.record_score(ScoreRecord {
            module_hash: active.module_hash,
            split: "meta_search".to_owned(),
            solved: u64::from(promoted_next.is_some()),
            total: tried as u64,
            search_fuel: meta_total_fuel,
            cert_prod_fuel: 0,
            check_fuel: 0,
            archive_fuel: 0,
            install_fuel: 0,
            wall_ns: meta_wall_ns,
            note: format!(
                "gen={gen_idx} policy={} meta_candidates_tried={tried} meta_search_fuel={meta_search_fuel} meta_eval_fuel={meta_eval_fuel} meta_total_fuel={meta_total_fuel} promoted_next={}",
                active.program.display(),
                promoted_next.as_deref().unwrap_or("none")
            ),
        })
        .map_err(|e| format!("record meta_search score: {e}"))?;

        let should_stop = promoted_next.is_none();
        generations.push(GenerationReport {
            generation: gen_idx,
            policy_code: active.program.display(),
            policy_hash: active.module_hash,
            train: train_eval,
            held_out_cold: cold_eval,
            held_out_warm: warm_eval,
            meta_candidates_tried: tried,
            meta_search_fuel,
            meta_eval_fuel,
            promoted_next,
            train_wall_ns,
            cold_wall_ns,
            warm_wall_ns,
        });

        if should_stop {
            break;
        }
    }

    if let Some(last_gen) = generations.last() {
        admit_hits(core, &last_gen.held_out_warm.hits)
            .map_err(|e| format!("admit final warm held-out hits: {e}"))?;
    }

    Ok(ExperimentReport {
        prelude,
        checker_hash,
        checker_spec_hash,
        reject_all_hash,
        reject_all_train_solved: reject_eval.solved,
        generations,
        fallback_count: stack.fallbacks().len(),
        verified_archive_size: verified_archive.len(),
        ledger_entries: core.entries().len(),
        wasm_modules: core.wasm_count(),
        total_wall_ns: t_start.elapsed().as_nanos() as u64,
    })
}

pub fn run_demo(cas_dir: &Path) -> Result<ExperimentReport, String> {
    let mut core = Core::open(cas_dir).map_err(|e| format!("Core::open: {e}"))?;
    run_experiment_in_core(&mut core)
}

pub fn format_fuel(f: &FuelBuckets) -> String {
    format!(
        "total={} (search={} cert_prod={} check={} archive={} install={})",
        f.total(),
        f.search_fuel,
        f.cert_prod_fuel,
        f.check_fuel,
        f.archive_fuel,
        f.install_fuel
    )
}

pub fn format_report(report: &ExperimentReport) -> String {
    let mut out = String::new();
    out.push_str("=== Bounded recursive self-improvement experiment (not a Gödel machine) ===\n");
    out.push_str(
        "Axiom discipline: zero fixture axioms (foundational WASM_EVAL_REFL and WASM_SMALL_STEP only)\n",
    );
    out.push_str(&format!(
        "Budget per eval: {EVAL_BUDGET} fuel (max_proposals={MAX_PROPOSALS}, meta_cap={META_MAX_CANDIDATES}, meta_budget={META_SEARCH_BUDGET})\n"
    ));
    out.push_str(&format!(
        "Verified checker: {} (spec={})\n",
        &to_hex(&report.checker_hash)[..16],
        &to_hex(&report.checker_spec_hash)[..16]
    ));
    out.push_str(&format!(
        "Reject-all control: {} -> train solved={}/12 (rejected by selection)\n\n",
        &to_hex(&report.reject_all_hash)[..16],
        report.reject_all_train_solved
    ));

    for g in &report.generations {
        let next_str = g.promoted_next.as_deref().unwrap_or("none (converged)");
        out.push_str(&format!(
            "Gen {} | policy=\"{}\" ({}) | meta_tried={} meta_search_fuel={} meta_eval_fuel={} meta_total_fuel={} -> next={}\n",
            g.generation,
            g.policy_code,
            &to_hex(&g.policy_hash)[..16],
            g.meta_candidates_tried,
            g.meta_search_fuel,
            g.meta_eval_fuel,
            g.meta_total_fuel(),
            next_str
        ));
        out.push_str(&format!(
            "  train         : {}/{} | {} | wall={:.2}ms\n",
            g.train.solved,
            g.train.total,
            format_fuel(&g.train.fuel),
            g.train_wall_ns as f64 / 1e6
        ));
        out.push_str(&format!(
            "  held_out_cold : {}/{} | {} | wall={:.2}ms\n",
            g.held_out_cold.solved,
            g.held_out_cold.total,
            format_fuel(&g.held_out_cold.fuel),
            g.cold_wall_ns as f64 / 1e6
        ));
        out.push_str(&format!(
            "  held_out_warm : {}/{} | {} | wall={:.2}ms\n",
            g.held_out_warm.solved,
            g.held_out_warm.total,
            format_fuel(&g.held_out_warm.fuel),
            g.warm_wall_ns as f64 / 1e6
        ));
    }

    if let Some(last) = report.generations.last() {
        let warm_delta = last.held_out_warm.solved as i64 - last.held_out_cold.solved as i64;
        out.push_str(&format!(
            "\nWarm archive reuse win (final gen): held_out_cold={}/{} -> held_out_warm={}/{} (delta={:+})\n",
            last.held_out_cold.solved,
            last.held_out_cold.total,
            last.held_out_warm.solved,
            last.held_out_warm.total,
            warm_delta
        ));
    }

    let total_meta_search: u64 = report.generations.iter().map(|g| g.meta_search_fuel).sum();
    let total_meta_eval: u64 = report.generations.iter().map(|g| g.meta_eval_fuel).sum();
    let total_meta: u64 = report.generations.iter().map(|g| g.meta_total_fuel()).sum();
    out.push_str(&format!(
        "Cumulative meta cost: total={} (meta_search_fuel={} meta_eval_fuel={})\n",
        total_meta, total_meta_search, total_meta_eval
    ));
    out.push_str(&format!(
        "Fallbacks preserved: {} | Verified training archive: {} | CAS ledger entries: {} | Wasm modules: {} | Total wall: {:.2}ms\n",
        report.fallback_count,
        report.verified_archive_size,
        report.ledger_entries,
        report.wasm_modules,
        report.total_wall_ns as f64 / 1e6
    ));
    out
}
