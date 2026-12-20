//! End-to-end autonomous lemma mining pipeline (PR-27).
//!
//! Connects:
//! 1. Fresh CAS store seeded with `archive/prelude` and `archive/theories/` (the 6 seed rules),
//! 2. PR-26 curiosity-driven conjecture generation (`run_discovery`, strictly read-only `&Core`),
//! 3. PR-27 Levin-budgeted proof search (`search_proof_levin`) & guarded admission
//!    (`admit_proved_theorem`, zero open hyps, zero forbidden axioms, acyclic `RefThm` DAG),
//! 4. PR-27 5D Pareto + MAP-Elites retention (`archive_policy::LemmaArchive`) preserving
//!    stepping-stone lemmas in unpopulated niches,
//! 5. Round-2 curiosity-driven stepping-stone composition over retained Round-1 MAP-Elites
//!    lemmas (strictly empirical `proved: false` conjectures -> Levin proof search -> `Core::admit`),
//! 6. Downstream demand-driven benchmark verification confirming strict `ProofOp` reduction
//!    and faster replay via `ProofOp::RefThm` citing newly mined (non-seed) lemmas.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::time::Instant;

use archive_policy::{
    LemmaArchive, LemmaEntry, LemmaMetrics, LemmaNiche, LemmaStructuralClass,
};
use archive_prelude::admit_prelude;
use archive_provers::{
    admit_proved_theorem, discover_admitted_theory_library, estimate_inline_proof_ops,
    search_proof_levin, AdmissionRejection, AdmittedLemma, CatalogPreloadFilter, LemmaLibrary,
    LevinSearchBudget, ProofGoal, ProofSearchOutcome, TacticKind, WrappingI32Expr,
};
use archive_theories::rewrites::admit_rewrite_theory_package;
use holw_core::core::Core;
use holw_core::sha256::{to_hex, Hash};
use holw_core::wasm_axioms::SymbolicAluOp;

use crate::catalog::{
    build_mechanical_catalog, format_curated_card_json, sync_mechanical_catalog, validate_catalog,
    CuratedCard, CuratedCardStatus, CATALOG_SCHEMA_VERSION,
};
use crate::expr::{expr_description_length, expr_op_mask};
use crate::filter::CandidateFilter;
use crate::generator::{run_discovery, DiscoveryStats, ExplorationBudget};
use crate::probes::ProbeSuite;
use crate::store::{ConjectureKind, ConjectureRecord};

/// Configuration for an end-to-end autonomous lemma-mining run.
#[derive(Debug, Clone)]
pub struct MiningConfig {
    pub seed: u64,
    pub discovery_budget: ExplorationBudget,
    pub prover_budget: LevinSearchBudget,
    /// Maximum Round-1 expression conjectures from PR-26 attempted by proof search.
    pub max_round1_attempts: usize,
    /// Enable Round-2 curiosity composition over Round-1 MAP-Elites stepping stones.
    pub enable_stepping_stone_round: bool,
    /// Maximum Round-2 compositional conjectures attempted by proof search.
    pub max_round2_attempts: usize,
    /// Evaluate and admit the downstream reuse benchmark after mining.
    pub run_downstream_benchmark: bool,
}

impl Default for MiningConfig {
    fn default() -> Self {
        Self {
            seed: 42,
            discovery_budget: ExplorationBudget::for_candidates(10_000),
            prover_budget: LevinSearchBudget::default(),
            max_round1_attempts: 2_000,
            enable_stepping_stone_round: true,
            max_round2_attempts: 128,
            run_downstream_benchmark: true,
        }
    }
}

/// Telemetry for one genuinely newly mined (non-seed) theorem proved and admitted to `Core`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MinedLemmaRecord {
    pub thm_hash: Hash,
    pub conjecture_id: Hash,
    pub round: u8,
    pub kind: ConjectureKind,
    pub family_tag: String,
    pub lhs: WrappingI32Expr,
    pub rhs: WrappingI32Expr,
    pub binders: Vec<u32>,
    pub winning_tactic: TacticKind,
    pub winning_phase_k: u32,
    pub proof_op_count: usize,
    pub inline_proof_ops: usize,
    pub holb_bytes: usize,
    pub used_prior_lemmas: Vec<Hash>,
    pub niche: LemmaNiche,
}

/// Before-vs-after downstream benchmark comparison proving strict `ProofOp` reduction
/// via `ProofOp::RefThm` citing newly mined (non-seed) lemma(s).
#[derive(Debug, Clone)]
pub struct DownstreamReuseComparison {
    pub goal_name: String,
    pub goal_thm_hash: Hash,
    pub before_proof_ops: usize,
    pub after_proof_ops: usize,
    pub before_holb_bytes: usize,
    pub after_holb_bytes: usize,
    pub proof_ops_saved: i64,
    pub holb_bytes_saved: i64,
    pub before_winning_tactic: TacticKind,
    pub after_winning_tactic: TacticKind,
    pub reused_all_lemmas: Vec<Hash>,
    /// Subset of `reused_all_lemmas` strictly NOT in the 6 hand-authored seed rules.
    pub reused_mined_lemmas: Vec<Hash>,
}

/// Complete report from an autonomous lemma-mining run.
#[derive(Debug, Clone)]
pub struct MiningReport {
    pub seed_rule_hashes: Vec<Hash>,
    pub round1_discovery_stats: DiscoveryStats,
    pub round1_conjectures: Vec<ConjectureRecord>,
    pub round1_conjectures_attempted: usize,
    pub round1_lemmas_mined: usize,
    pub round2_conjectures_generated: usize,
    pub round2_lemmas_mined: usize,
    pub mined_lemmas: Vec<MinedLemmaRecord>,
    pub lemma_archive: LemmaArchive,
    pub lemma_library: LemmaLibrary,
    pub downstream_reuse: Option<DownstreamReuseComparison>,
}

/// Perf report comparing BEFORE-mining vs AFTER-mining downstream benchmark proof size,
/// isolated proof verification latency, and full disk-CAS `Core::replay` latency over `runs >= 5`.
#[derive(Debug, Clone)]
pub struct MiningPerfReport {
    pub runs: usize,
    pub downstream: DownstreamReuseComparison,
    pub before_verify_samples_ms: Vec<f64>,
    pub after_verify_samples_ms: Vec<f64>,
    pub before_verify_median_ms: f64,
    pub after_verify_median_ms: f64,
    pub before_cas_replay_samples_ms: Vec<f64>,
    pub after_cas_replay_samples_ms: Vec<f64>,
    pub before_cas_replay_median_ms: f64,
    pub after_cas_replay_median_ms: f64,
    pub reused_mined_lemma_equations: Vec<(Hash, String, String)>,
}

/// Seeds a fresh `Core` store with `archive/prelude` and `archive/theories/` (the 6 seed rules).
pub fn seed_fresh_store_with_theories(core: &mut Core) -> Result<(), String> {
    admit_prelude(core).map_err(|e| format!("admit_prelude failed: {e}"))?;
    admit_rewrite_theory_package(core)
        .map_err(|e| format!("admit_rewrite_theory_package failed: {e}"))?;
    Ok(())
}

/// Converts a PR-26 `ConjectureRecord` into a typed `ProofGoal` for PR-27 Levin proof search.
///
/// Rejects `SeparatingSet` records (not `WrappingI32Expr` equalities) and rejects any
/// tampered record claiming `proved: true`.
pub fn conjecture_to_proof_goal(rec: &ConjectureRecord) -> Result<ProofGoal, String> {
    if rec.proved {
        return Err(
            "invalid discovery conjecture: `proved` must be false before proof search".to_owned(),
        );
    }
    if rec.kind == ConjectureKind::SeparatingSet {
        return Err("separating_set conjectures are not WrappingI32Expr equality goals".to_owned());
    }
    let lhs = rec
        .lhs_expr
        .clone()
        .ok_or_else(|| "missing lhs_expr in expression conjecture".to_owned())?;
    let rhs = rec
        .rhs_expr
        .clone()
        .ok_or_else(|| "missing rhs_expr in expression conjecture".to_owned())?;
    Ok(ProofGoal::from_curiosity(
        rec.conjecture_id,
        rec.family_tag.clone(),
        rec.novelty_score,
        rec.proved,
        rec.canonical_thm_hash,
        rec.binders.clone(),
        lhs,
        rhs,
    ))
}

/// Computes the MAP-Elites `LemmaNiche` (operator profile, arity/theory signature,
/// and structural class) for a proved wrapping-`i32` lemma.
pub fn classify_lemma_niche(
    kind: ConjectureKind,
    lhs: &WrappingI32Expr,
    rhs: &WrappingI32Expr,
    binders: &[u32],
    used_prior_lemmas: &[Hash],
) -> LemmaNiche {
    let op_profile = expr_op_mask(lhs) | expr_op_mask(rhs);
    let arity = binders.len().min(u8::MAX as usize) as u8;

    let has_eqz = (op_profile & (1u16 << SymbolicAluOp::I32Eqz.to_tag())) != 0;
    let cmp_mask = (1u16 << SymbolicAluOp::I32Eq.to_tag())
        | (1u16 << SymbolicAluOp::I32Ne.to_tag())
        | (1u16 << SymbolicAluOp::I32LtU.to_tag())
        | (1u16 << SymbolicAluOp::I32LeS.to_tag())
        | (1u16 << SymbolicAluOp::I32GeU.to_tag());
    let shift_mask =
        (1u16 << SymbolicAluOp::I32Shl.to_tag()) | (1u16 << SymbolicAluOp::I32ShrU.to_tag());
    let theory_signature = u8::from(has_eqz)
        | (u8::from((op_profile & cmp_mask) != 0) << 1)
        | (u8::from((op_profile & shift_mask) != 0) << 2)
        | (u8::from(!used_prior_lemmas.is_empty()) << 3);

    let structural_class = if matches!(rhs, WrappingI32Expr::Const(_)) {
        LemmaStructuralClass::ConstantCollapse
    } else if !used_prior_lemmas.is_empty() {
        LemmaStructuralClass::CompositionalBridge
    } else {
        match kind {
            ConjectureKind::AlgebraicIdentity => LemmaStructuralClass::AlgebraicIdentity,
            ConjectureKind::Invariant => LemmaStructuralClass::Invariant,
            ConjectureKind::CanonicalForm => LemmaStructuralClass::CanonicalForm,
            ConjectureKind::SeparatingSet => LemmaStructuralClass::CaseSplitLaw,
        }
    };

    LemmaNiche {
        op_profile,
        arity,
        theory_signature,
        structural_class,
    }
}

/// Fixed downstream wrapping-`i32` benchmark expression used to verify that
/// autonomously mined (non-seed) lemmas strictly lower `ProofOp` count via `RefThm`.
///
/// Built from multi-layer compositions that are NOT matched by any of the 6 seed rules
/// (`add0_mul1`, `shl0_shru0`, `wrap_identity_5`, `zero_noise_elim`, `one_unit_elim`,
/// `eqz_clean`), paired with outer `add0_mul1` wrappers so both seed rules and newly
/// mined lemmas collaborate cleanly.
pub fn downstream_benchmark_wrapping_i32_expr() -> WrappingI32Expr {
    let x = WrappingI32Expr::var(0);
    // Motif A: ((e + (e - e)) * eqz((e != e)))
    let m_a = |e: WrappingI32Expr| {
        WrappingI32Expr::i32_mul(
            WrappingI32Expr::i32_add(e.clone(), WrappingI32Expr::i32_sub(e.clone(), e.clone())),
            WrappingI32Expr::i32_eqz(WrappingI32Expr::i32_ne(e.clone(), e)),
        )
    };
    // Motif B: ((e + (e ^ e)) * eqz((e <u e)))
    let m_b = |e: WrappingI32Expr| {
        WrappingI32Expr::i32_mul(
            WrappingI32Expr::i32_add(e.clone(), WrappingI32Expr::i32_xor(e.clone(), e.clone())),
            WrappingI32Expr::i32_eqz(WrappingI32Expr::i32_lt_u(e.clone(), e)),
        )
    };
    // Seed wrapper: ((e + 0) * 1)
    let seed_wrap = |e: WrappingI32Expr| {
        WrappingI32Expr::i32_mul(
            WrappingI32Expr::i32_add(e, WrappingI32Expr::constant(0)),
            WrappingI32Expr::constant(1),
        )
    };

    // Two distinct 3-deep branches combined by `|` (distinct ASTs so `a | a` cannot
    // short-circuit before simplifying both branches!) -> 6 mined-lemma instances total.
    let left_branch = seed_wrap(m_a(m_b(m_a(x.clone()))));
    let right_branch = seed_wrap(m_b(m_a(m_b(x))));
    WrappingI32Expr::i32_or(left_branch, right_branch)
}

/// Runs the full autonomous PR-26 + PR-27 lemma-mining pipeline against `core`.
///
/// Expects `core` to already be seeded with `archive/prelude` and `archive/theories/`
/// (use `seed_fresh_store_with_theories` on a fresh store).
pub fn run_autonomous_lemma_mining(
    core: &mut Core,
    config: &MiningConfig,
) -> Result<MiningReport, String> {
    // 1. Load existing admitted seed rewrite theory library (the 6 hand-authored seed rules).
    let theory_lib = discover_admitted_theory_library(core)
        .map_err(|e| format!("discover_admitted_theory_library failed: {e:?}"))?;
    let seed_rule_hashes: Vec<Hash> = theory_lib.rule_hashes();
    let seed_hash_set: BTreeSet<Hash> = seed_rule_hashes.iter().copied().collect();

    let seed_only_library = LemmaLibrary::from_theory_library(core, &theory_lib)
        .map_err(|e| format!("building seed LemmaLibrary failed: {e}"))?;
    let mut active_library = seed_only_library.clone();
    let mut lemma_archive = LemmaArchive::new();

    for seed in seed_only_library.lemmas() {
        let niche = classify_lemma_niche(
            ConjectureKind::CanonicalForm,
            &seed.lhs_pattern,
            &seed.rhs_pattern,
            &seed.binders,
            &[],
        );
        let desc_len = (expr_description_length(&seed.lhs_pattern)
            + expr_description_length(&seed.rhs_pattern)) as u32;
        lemma_archive.insert(LemmaEntry {
            thm_hash: seed.thm_hash,
            label: seed.name.clone(),
            lhs: seed.lhs_pattern.to_string(),
            rhs: seed.rhs_pattern.to_string(),
            binders: seed.binders.clone(),
            proof_op_count: seed.proof_op_count,
            holb_bytes: 0,
            metrics: LemmaMetrics {
                proof_ops_saved: 0,
                ref_thm_reuse_count: 0,
                generality: seed.binders.len() as u32,
                description_length: desc_len,
                novelty_niche: niche,
            },
            is_seed: true,
        });
    }

    // 2. Round 1: Run PR-26 curiosity conjecture generation (strictly read-only `&Core`).
    let discovery_report = run_discovery(&*core, config.seed, config.discovery_budget)?;
    let mut mined_lemmas: Vec<MinedLemmaRecord> = Vec::new();
    let mut round1_conjectures_attempted = 0usize;
    let mut round1_lemmas_mined = 0usize;

    for rec in &discovery_report.conjectures {
        if round1_conjectures_attempted >= config.max_round1_attempts {
            break;
        }
        if rec.kind == ConjectureKind::SeparatingSet {
            continue;
        }
        let goal = conjecture_to_proof_goal(rec)?;
        round1_conjectures_attempted += 1;

        if let Some(mined) = attempt_prove_and_admit_conjecture(
            core,
            rec,
            &goal,
            1,
            &seed_hash_set,
            &mut active_library,
            &mut lemma_archive,
            config.prover_budget,
        )? {
            round1_lemmas_mined += 1;
            mined_lemmas.push(mined);
        }
    }

    // 3. Round 2: Curiosity-driven composition over retained Round-1 MAP-Elites stepping stones.
    let mut round2_conjectures_generated = 0usize;
    let mut round2_lemmas_mined = 0usize;
    if config.enable_stepping_stone_round && !mined_lemmas.is_empty() {
        let round2_conjs = generate_stepping_stone_conjectures(
            &*core,
            &mined_lemmas,
            &lemma_archive,
            config.seed ^ 0x524f_554e_4432,
            config.max_round2_attempts,
        )?;
        round2_conjectures_generated = round2_conjs.len();

        for rec in &round2_conjs {
            let goal = conjecture_to_proof_goal(rec)?;
            if let Some(mined) = attempt_prove_and_admit_conjecture(
                core,
                rec,
                &goal,
                2,
                &seed_hash_set,
                &mut active_library,
                &mut lemma_archive,
                config.prover_budget,
            )? {
                round2_lemmas_mined += 1;
                mined_lemmas.push(mined);
            }
        }
    }

    // 4. Downstream demand-driven benchmark comparison (BEFORE vs AFTER mining) + admission.
    let downstream_reuse = if config.run_downstream_benchmark {
        let cmp = evaluate_and_admit_downstream_benchmark(
            core,
            &seed_only_library,
            &active_library,
            &seed_hash_set,
            &mut lemma_archive,
            config.prover_budget,
        )?;
        Some(cmp)
    } else {
        None
    };

    Ok(MiningReport {
        seed_rule_hashes,
        round1_discovery_stats: discovery_report.stats,
        round1_conjectures: discovery_report.conjectures,
        round1_conjectures_attempted,
        round1_lemmas_mined,
        round2_conjectures_generated,
        round2_lemmas_mined,
        mined_lemmas,
        lemma_archive,
        lemma_library: active_library,
        downstream_reuse,
    })
}

#[allow(clippy::too_many_arguments)]
fn attempt_prove_and_admit_conjecture(
    core: &mut Core,
    rec: &ConjectureRecord,
    goal: &ProofGoal,
    round: u8,
    seed_hash_set: &BTreeSet<Hash>,
    active_library: &mut LemmaLibrary,
    lemma_archive: &mut LemmaArchive,
    budget: LevinSearchBudget,
) -> Result<Option<MinedLemmaRecord>, String> {
    let ProofSearchOutcome::Proved(success) = search_proof_levin(goal, active_library, budget)
    else {
        return Ok(None);
    };

    let thm_hash = success.artifact.expected_thm_hash;
    // Never treat a hand-authored seed rule as a newly mined lemma.
    if seed_hash_set.contains(&thm_hash) || active_library.contains_hash(&thm_hash) {
        return Ok(None);
    }

    let admitted = admit_proved_theorem(core, &success.artifact.holb, Some(thm_hash))
        .map_err(|e: AdmissionRejection| format!("guarded admission failed: {e}"))?;

    let inline_ops = estimate_inline_proof_ops(&goal.lhs, &goal.rhs, &goal.binders);
    let niche = classify_lemma_niche(
        rec.kind,
        &goal.lhs,
        &goal.rhs,
        &goal.binders,
        &success.artifact.used_prior_lemmas,
    );
    let label = format!("mined_r{round}_{}", &to_hex(&thm_hash)[..10]);
    let desc_len =
        (expr_description_length(&goal.lhs) + expr_description_length(&goal.rhs)) as u32;

    // Register in LemmaLibrary (only after verified Core::admit!).
    active_library
        .register_admitted(
            core,
            AdmittedLemma {
                name: label.clone(),
                thm_hash: admitted.entry.thm_hash,
                lhs_pattern: goal.lhs.clone(),
                rhs_pattern: goal.rhs.clone(),
                binders: goal.binders.clone(),
                proof_op_count: admitted.proof_op_count,
                inline_proof_ops: inline_ops,
                is_seed: false,
            },
        )
        .map_err(|e| format!("registering mined lemma failed: {e}"))?;

    // Index in 5D Pareto + MAP-Elites LemmaArchive (initial utility = 0; stepping stones survive!).
    lemma_archive.insert(LemmaEntry {
        thm_hash: admitted.entry.thm_hash,
        label,
        lhs: goal.lhs.to_string(),
        rhs: goal.rhs.to_string(),
        binders: goal.binders.clone(),
        proof_op_count: admitted.proof_op_count,
        holb_bytes: admitted.holb_bytes,
        metrics: LemmaMetrics {
            proof_ops_saved: 0,
            ref_thm_reuse_count: 0,
            generality: goal.binders.len() as u32,
            description_length: desc_len,
            novelty_niche: niche,
        },
        is_seed: false,
    });

    // Credit any prior lemmas reused while proving this new lemma!
    if !success.artifact.used_prior_lemmas.is_empty() {
        let saved = inline_ops.saturating_sub(admitted.proof_op_count) as u64;
        for &dep_h in &success.artifact.used_prior_lemmas {
            lemma_archive.record_reuse(&dep_h, saved, 1);
        }
    }

    Ok(Some(MinedLemmaRecord {
        thm_hash: admitted.entry.thm_hash,
        conjecture_id: rec.conjecture_id,
        round,
        kind: rec.kind,
        family_tag: rec.family_tag.clone(),
        lhs: goal.lhs.clone(),
        rhs: goal.rhs.clone(),
        binders: goal.binders.clone(),
        winning_tactic: success.winning_tactic,
        winning_phase_k: success.winning_phase_k,
        proof_op_count: admitted.proof_op_count,
        inline_proof_ops: inline_ops,
        holb_bytes: admitted.holb_bytes,
        used_prior_lemmas: success.artifact.used_prior_lemmas,
        niche,
    }))
}

/// Round-2 curiosity-driven conjecture synthesis from retained Round-1 MAP-Elites
/// stepping stones. Strictly read-only toward `&Core`; every candidate passes PR-26's
/// `ProbeSuite` empirical filter + `&Core` subsumption and is emitted with `proved: false`.
fn generate_stepping_stone_conjectures(
    core: &Core,
    round1_mined: &[MinedLemmaRecord],
    lemma_archive: &LemmaArchive,
    seed: u64,
    max_emitted: usize,
) -> Result<Vec<ConjectureRecord>, String> {
    // Select retained non-seed stepping stones from the MAP-Elites / Pareto archive.
    let retained_hashes: BTreeSet<Hash> = lemma_archive
        .retained_lemmas()
        .into_iter()
        .filter(|e| !e.is_seed)
        .map(|e| e.thm_hash)
        .collect();

    let mut id_unary: Vec<&MinedLemmaRecord> = Vec::new();
    let mut one_unary: Vec<&MinedLemmaRecord> = Vec::new();
    let mut zero_unary: Vec<&MinedLemmaRecord> = Vec::new();
    let mut id_binary: Vec<&MinedLemmaRecord> = Vec::new();

    for rec in round1_mined {
        if !retained_hashes.contains(&rec.thm_hash) {
            continue;
        }
        if rec.binders.as_slice() == [0] {
            if rec.rhs == WrappingI32Expr::Var(0) && rec.lhs.node_count() >= 5 {
                id_unary.push(rec);
            } else if rec.rhs == WrappingI32Expr::Const(1) && rec.lhs.node_count() >= 4 {
                one_unary.push(rec);
            } else if rec.rhs == WrappingI32Expr::Const(0) && rec.lhs.node_count() >= 4 {
                zero_unary.push(rec);
            }
        } else if rec.binders.as_slice() == [0, 1]
            && rec.rhs == WrappingI32Expr::Var(0)
            && rec.lhs.node_count() >= 5
        {
            id_binary.push(rec);
        }
    }

    // Deterministic ordering by description length then hash so discovery is reproducible.
    let sort_recs = |v: &mut Vec<&MinedLemmaRecord>| {
        v.sort_by(|a, b| {
            a.lhs
                .node_count()
                .cmp(&b.lhs.node_count())
                .then_with(|| a.thm_hash.cmp(&b.thm_hash))
        });
        v.truncate(6);
    };
    sort_recs(&mut id_unary);
    sort_recs(&mut one_unary);
    sort_recs(&mut zero_unary);
    sort_recs(&mut id_binary);

    let suite = ProbeSuite::new(seed, 18);
    let mut filter = CandidateFilter::new(core, &suite, 2_048, 256_000, 0);
    let x = WrappingI32Expr::var(0);
    let c0 = WrappingI32Expr::constant(0);
    const COMPOSE_OPS: [SymbolicAluOp; 7] = [
        SymbolicAluOp::I32Mul,
        SymbolicAluOp::I32Add,
        SymbolicAluOp::I32Shl,
        SymbolicAluOp::I32ShrU,
        SymbolicAluOp::I32And,
        SymbolicAluOp::I32Or,
        SymbolicAluOp::I32Xor,
    ];

    // 1. Compose retained identity stepping stones with one-collapse stepping stones across ops
    //    (empirically falsifies non-identity ops like `+`, `^` and retains `*`!).
    for id_rec in &id_unary {
        for one_rec in &one_unary {
            for &op in &COMPOSE_OPS {
                if !filter.has_budget() {
                    break;
                }
                let composed = WrappingI32Expr::bin(op, id_rec.lhs.clone(), one_rec.lhs.clone());
                let _ = filter.evaluate_expr_candidate(
                    ConjectureKind::CanonicalForm,
                    "stepping_stone_id_one",
                    &composed,
                    &x,
                    3,
                )?;
            }
        }
    }

    // 2. Compose retained identity stepping stones with zero-collapse stepping stones.
    for id_rec in &id_unary {
        for zero_rec in &zero_unary {
            for &op in &COMPOSE_OPS {
                if !filter.has_budget() {
                    break;
                }
                let composed = WrappingI32Expr::bin(op, id_rec.lhs.clone(), zero_rec.lhs.clone());
                let _ = filter.evaluate_expr_candidate(
                    ConjectureKind::CanonicalForm,
                    "stepping_stone_id_zero",
                    &composed,
                    &x,
                    3,
                )?;
            }
        }
    }

    // 3. Pairwise composition of distinct identity stepping stones (discovers `id1 | id2 = x`,
    //    `id1 & id2 = x`, `id1 ^ id2 = 0`, etc.).
    for i in 0..id_unary.len() {
        for j in (i + 1)..id_unary.len() {
            for &op in &[
                SymbolicAluOp::I32Or,
                SymbolicAluOp::I32And,
                SymbolicAluOp::I32Xor,
                SymbolicAluOp::I32Sub,
            ] {
                if !filter.has_budget() {
                    break;
                }
                let composed =
                    WrappingI32Expr::bin(op, id_unary[i].lhs.clone(), id_unary[j].lhs.clone());
                let _ = filter.evaluate_expr_candidate(
                    ConjectureKind::CanonicalForm,
                    "stepping_stone_id_pair",
                    &composed,
                    &x,
                    3,
                )?;
                let _ = filter.evaluate_expr_candidate(
                    ConjectureKind::Invariant,
                    "stepping_stone_id_cancel",
                    &composed,
                    &c0,
                    3,
                )?;
            }
        }
    }

    // 4. 2-variable stepping-stone compositions (`generality = 2`)!
    for id2 in id_binary.iter().take(3) {
        for one_rec in one_unary.iter().take(3) {
            if !filter.has_budget() {
                break;
            }
            let mut env_x1 = BTreeMap::new();
            env_x1.insert(0, WrappingI32Expr::var(1));
            let one_on_x1 = one_rec.lhs.substitute(&env_x1);
            let composed = WrappingI32Expr::i32_mul(id2.lhs.clone(), one_on_x1);
            let _ = filter.evaluate_expr_candidate(
                ConjectureKind::CanonicalForm,
                "stepping_stone_2var_id_one",
                &composed,
                &x,
                3,
            )?;
        }
    }

    let (records, _stats) = filter.finalize_ranked(max_emitted);
    Ok(records)
}

fn evaluate_and_admit_downstream_benchmark(
    core: &mut Core,
    seed_only_library: &LemmaLibrary,
    mined_library: &LemmaLibrary,
    seed_hash_set: &BTreeSet<Hash>,
    lemma_archive: &mut LemmaArchive,
    budget: LevinSearchBudget,
) -> Result<DownstreamReuseComparison, String> {
    let expr = downstream_benchmark_wrapping_i32_expr();
    let goal = ProofGoal::demand(
        "pr27_downstream_benchmark",
        "demand_compiler",
        vec![0],
        expr,
        WrappingI32Expr::var(0),
    );

    let ProofSearchOutcome::Proved(before) = search_proof_levin(&goal, seed_only_library, budget)
    else {
        return Err("downstream benchmark failed to prove BEFORE lemma mining".to_owned());
    };
    let ProofSearchOutcome::Proved(after) = search_proof_levin(&goal, mined_library, budget)
    else {
        return Err("downstream benchmark failed to prove AFTER lemma mining".to_owned());
    };

    if before.artifact.expected_thm_hash != after.artifact.expected_thm_hash {
        return Err("downstream benchmark theorem hash diverged BEFORE vs AFTER mining".to_owned());
    }

    let reused_mined_lemmas: Vec<Hash> = after
        .artifact
        .used_prior_lemmas
        .iter()
        .copied()
        .filter(|h| !seed_hash_set.contains(h))
        .collect();

    // Admit the compressed AFTER-mining downstream benchmark proof into Core!
    let _admitted = admit_proved_theorem(
        core,
        &after.artifact.holb,
        Some(after.artifact.expected_thm_hash),
    )
    .map_err(|e| format!("admitting downstream benchmark theorem failed: {e}"))?;

    let proof_ops_saved =
        (before.artifact.proof_op_count as i64) - (after.artifact.proof_op_count as i64);
    let holb_bytes_saved =
        (before.artifact.holb.len() as i64) - (after.artifact.holb.len() as i64);

    // Update LemmaArchive with observed downstream savings and RefThm reuse fan-in!
    let share = if !reused_mined_lemmas.is_empty() && proof_ops_saved > 0 {
        (proof_ops_saved as u64) / (reused_mined_lemmas.len() as u64)
    } else {
        0
    };
    for &h in &after.artifact.used_prior_lemmas {
        let credit = if seed_hash_set.contains(&h) { 0 } else { share.max(1) };
        lemma_archive.record_reuse(&h, credit, 1);
    }

    Ok(DownstreamReuseComparison {
        goal_name: "pr27_downstream_benchmark".to_owned(),
        goal_thm_hash: after.artifact.expected_thm_hash,
        before_proof_ops: before.artifact.proof_op_count,
        after_proof_ops: after.artifact.proof_op_count,
        before_holb_bytes: before.artifact.holb.len(),
        after_holb_bytes: after.artifact.holb.len(),
        proof_ops_saved,
        holb_bytes_saved,
        before_winning_tactic: before.winning_tactic,
        after_winning_tactic: after.winning_tactic,
        reused_all_lemmas: after.artifact.used_prior_lemmas,
        reused_mined_lemmas,
    })
}

fn median_of(samples: &[f64]) -> f64 {
    let mut s = samples.to_vec();
    s.sort_by(|a, b| a.total_cmp(b));
    s[s.len() / 2]
}

/// Benchmarks BEFORE-mining vs AFTER-mining downstream benchmark `ProofOp` count,
/// isolated proof verification wall time, and full disk-CAS `Core::replay` wall time
/// over `runs` iterations (minimum 5).
pub fn benchmark_mining_before_vs_after(
    temp_root: &Path,
    config: &MiningConfig,
    runs: usize,
) -> Result<MiningPerfReport, String> {
    let runs = runs.max(5);

    // 1. Mine once in memory to get the exact mined lemma proofs and BEFORE/AFTER benchmark proofs.
    let mut mine_core = Core::in_memory();
    seed_fresh_store_with_theories(&mut mine_core)?;
    let report = run_autonomous_lemma_mining(&mut mine_core, config)?;
    let downstream = report
        .downstream_reuse
        .clone()
        .ok_or_else(|| "downstream reuse comparison missing".to_owned())?;

    if downstream.after_proof_ops >= downstream.before_proof_ops {
        return Err(format!(
            "FAIL GATE: mined lemma did not strictly reduce ProofOp count ({} vs {})",
            downstream.after_proof_ops, downstream.before_proof_ops
        ));
    }
    if downstream.reused_mined_lemmas.is_empty() {
        return Err(
            "FAIL GATE: downstream benchmark did not reuse any newly mined non-seed lemma"
                .to_owned(),
        );
    }

    // Build BEFORE & AFTER benchmark `.holb` proofs for the downstream goal.
    let theory_lib = discover_admitted_theory_library(&mine_core)
        .map_err(|e| format!("discover theory: {e:?}"))?;
    let seed_only_lib = LemmaLibrary::from_theory_library(&mine_core, &theory_lib)
        .map_err(|e| format!("seed lib: {e}"))?;
    let goal = ProofGoal::demand(
        "pr27_downstream_benchmark",
        "demand_compiler",
        vec![0],
        downstream_benchmark_wrapping_i32_expr(),
        WrappingI32Expr::var(0),
    );
    let ProofSearchOutcome::Proved(before_succ) =
        search_proof_levin(&goal, &seed_only_lib, config.prover_budget)
    else {
        return Err("before benchmark failed".to_owned());
    };
    let ProofSearchOutcome::Proved(after_succ) =
        search_proof_levin(&goal, &report.lemma_library, config.prover_budget)
    else {
        return Err("after benchmark failed".to_owned());
    };

    // Collect the exact newly mined lemmas cited by the downstream benchmark (and their equations).
    let mut reused_mined_lemma_equations = Vec::new();
    let mut reused_mined_holbs: Vec<(Hash, Vec<u8>)> = Vec::new();
    for &h in &downstream.reused_mined_lemmas {
        if let Some(rec) = report.mined_lemmas.iter().find(|m| m.thm_hash == h) {
            reused_mined_lemma_equations.push((h, rec.lhs.to_string(), rec.rhs.to_string()));
            // Re-derive minimal .holb for the mined lemma to populate the clean AFTER disk CAS.
            let g = ProofGoal::demand(
                "mined_lemma",
                "miner",
                rec.binders.clone(),
                rec.lhs.clone(),
                rec.rhs.clone(),
            );
            if let ProofSearchOutcome::Proved(s) =
                search_proof_levin(&g, &seed_only_lib, config.prover_budget)
            {
                reused_mined_holbs.push((h, s.artifact.holb));
            }
        }
    }

    // 2. Prepare clean BEFORE and AFTER disk CAS directories for authentic `Core::replay` timing!
    let before_dir = temp_root.join("cas_before");
    let after_dir = temp_root.join("cas_after");
    let _ = std::fs::remove_dir_all(&before_dir);
    let _ = std::fs::remove_dir_all(&after_dir);

    {
        let mut c_before = Core::open(&before_dir).map_err(|e| format!("open before cas: {e}"))?;
        seed_fresh_store_with_theories(&mut c_before)?;
        admit_proved_theorem(
            &mut c_before,
            &before_succ.artifact.holb,
            Some(before_succ.artifact.expected_thm_hash),
        )
        .map_err(|e| format!("admit before benchmark: {e}"))?;
    }
    {
        let mut c_after = Core::open(&after_dir).map_err(|e| format!("open after cas: {e}"))?;
        seed_fresh_store_with_theories(&mut c_after)?;
        for (h, holb) in &reused_mined_holbs {
            admit_proved_theorem(&mut c_after, holb, Some(*h))
                .map_err(|e| format!("admit mined lemma into after cas: {e}"))?;
        }
        admit_proved_theorem(
            &mut c_after,
            &after_succ.artifact.holb,
            Some(after_succ.artifact.expected_thm_hash),
        )
        .map_err(|e| format!("admit after benchmark: {e}"))?;
    }

    // 3. Measure isolated downstream benchmark verification time & full CAS `Core::replay` time.
    let mut before_verify_samples_ms = Vec::with_capacity(runs);
    let mut after_verify_samples_ms = Vec::with_capacity(runs);
    let mut before_cas_replay_samples_ms = Vec::with_capacity(runs);
    let mut after_cas_replay_samples_ms = Vec::with_capacity(runs);

    for _ in 0..runs {
        // Isolated verification of BEFORE benchmark proof on seeded store:
        {
            let mut c = Core::in_memory();
            seed_fresh_store_with_theories(&mut c)?;
            let t0 = Instant::now();
            let adm = admit_proved_theorem(
                &mut c,
                &before_succ.artifact.holb,
                Some(before_succ.artifact.expected_thm_hash),
            )
            .map_err(|e| format!("verify before: {e}"))?;
            before_verify_samples_ms.push(t0.elapsed().as_secs_f64() * 1_000.0);
            debug_assert_eq!(adm.entry.thm_hash, downstream.goal_thm_hash);
        }

        // Isolated verification of AFTER benchmark proof on store with mined lemmas:
        {
            let mut c = Core::in_memory();
            seed_fresh_store_with_theories(&mut c)?;
            for (h, holb) in &reused_mined_holbs {
                admit_proved_theorem(&mut c, holb, Some(*h))
                    .map_err(|e| format!("prep mined: {e}"))?;
            }
            let t0 = Instant::now();
            let adm = admit_proved_theorem(
                &mut c,
                &after_succ.artifact.holb,
                Some(after_succ.artifact.expected_thm_hash),
            )
            .map_err(|e| format!("verify after: {e}"))?;
            after_verify_samples_ms.push(t0.elapsed().as_secs_f64() * 1_000.0);
            debug_assert_eq!(adm.entry.thm_hash, downstream.goal_thm_hash);
        }

        // Full from-genesis disk `Core::replay` BEFORE:
        {
            let t0 = Instant::now();
            let replayed = Core::replay(&before_dir).map_err(|e| format!("replay before: {e}"))?;
            before_cas_replay_samples_ms.push(t0.elapsed().as_secs_f64() * 1_000.0);
            if replayed.kernel().get_thm(&downstream.goal_thm_hash).is_none() {
                return Err("before CAS replay missing downstream benchmark theorem".to_owned());
            }
        }

        // Full from-genesis disk `Core::replay` AFTER:
        {
            let t0 = Instant::now();
            let replayed = Core::replay(&after_dir).map_err(|e| format!("replay after: {e}"))?;
            after_cas_replay_samples_ms.push(t0.elapsed().as_secs_f64() * 1_000.0);
            if replayed.kernel().get_thm(&downstream.goal_thm_hash).is_none() {
                return Err("after CAS replay missing downstream benchmark theorem".to_owned());
            }
        }
    }

    let _ = std::fs::remove_dir_all(&before_dir);
    let _ = std::fs::remove_dir_all(&after_dir);

    let before_verify_median_ms = median_of(&before_verify_samples_ms);
    let after_verify_median_ms = median_of(&after_verify_samples_ms);
    let before_cas_replay_median_ms = median_of(&before_cas_replay_samples_ms);
    let after_cas_replay_median_ms = median_of(&after_cas_replay_samples_ms);

    Ok(MiningPerfReport {
        runs,
        downstream,
        before_verify_samples_ms,
        after_verify_samples_ms,
        before_verify_median_ms,
        after_verify_median_ms,
        before_cas_replay_samples_ms,
        after_cas_replay_samples_ms,
        before_cas_replay_median_ms,
        after_cas_replay_median_ms,
        reused_mined_lemma_equations,
    })
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CatalogPreloadedReuseReport {
    pub goal_name: String,
    pub goal_thm_hash: Hash,
    pub catalog_preloaded_count: usize,
    pub cold_proof_ops: usize,
    pub preloaded_proof_ops: usize,
    pub proof_ops_saved: i64,
    pub cold_holb_bytes: usize,
    pub preloaded_holb_bytes: usize,
    pub cold_search_fuel: usize,
    pub preloaded_search_fuel: usize,
    pub cold_winning_tactic: TacticKind,
    pub preloaded_winning_tactic: TacticKind,
    pub reused_all_lemmas: Vec<Hash>,
    pub reused_catalog_non_seed_lemmas: Vec<Hash>,
    pub replay_after_catalog_delete_ok: bool,
    pub replayed_entries: usize,
}

/// Benchmarks cold proof search (seed theories only) vs catalog-preloaded proof search
/// on the downstream wrapping-`i32` reuse benchmark in a fresh CAS directory, then
/// deletes the catalog directory and verifies genesis `Core::replay` succeeds.
pub fn benchmark_catalog_preloaded_reuse(
    work_dir: &Path,
    config: &MiningConfig,
) -> Result<CatalogPreloadedReuseReport, String> {
    if work_dir.as_os_str().is_empty() || work_dir == Path::new("/") {
        return Err("refusing to use root or empty work directory".to_owned());
    }
    let cas_dir = work_dir.join("cas");
    let catalog_dir = work_dir.join("catalog");
    if cas_dir.exists() {
        std::fs::remove_dir_all(&cas_dir)
            .map_err(|e| format!("remove_dir_all({}): {e}", cas_dir.display()))?;
    }
    if catalog_dir.exists() {
        std::fs::remove_dir_all(&catalog_dir)
            .map_err(|e| format!("remove_dir_all({}): {e}", catalog_dir.display()))?;
    }
    std::fs::create_dir_all(&cas_dir)
        .map_err(|e| format!("create_dir_all({}): {e}", cas_dir.display()))?;

    let mut mine_cfg = config.clone();
    mine_cfg.run_downstream_benchmark = false;

    let (seed_hash_set, mined_hashes): (BTreeSet<Hash>, Vec<Hash>) = {
        let mut core =
            Core::open(&cas_dir).map_err(|e| format!("Core::open({}): {e}", cas_dir.display()))?;
        seed_fresh_store_with_theories(&mut core)?;
        let mined_report = run_autonomous_lemma_mining(&mut core, &mine_cfg)?;
        let seeds: BTreeSet<Hash> = mined_report.seed_rule_hashes.iter().copied().collect();
        let mined: Vec<Hash> = mined_report
            .mined_lemmas
            .iter()
            .map(|m| m.thm_hash)
            .collect();
        (seeds, mined)
    };

    let replayed =
        Core::replay(&cas_dir).map_err(|e| format!("Core::replay({}): {e}", cas_dir.display()))?;
    sync_mechanical_catalog(
        &replayed,
        &catalog_dir.join("mechanical.jsonl"),
        false,
        "",
    )?;

    let mech_rows = build_mechanical_catalog(&replayed, "")?;
    let curated_arith_dir = catalog_dir.join("curated").join("arith");
    std::fs::create_dir_all(&curated_arith_dir)
        .map_err(|e| format!("create_dir_all({}): {e}", curated_arith_dir.display()))?;

    let mined_set: BTreeSet<Hash> = mined_hashes.iter().copied().collect();
    for row in &mech_rows {
        if !mined_set.contains(&row.thm_hash) {
            continue;
        }
        let hex = to_hex(&row.thm_hash);
        let card = CuratedCard {
            schema_version: CATALOG_SCHEMA_VERSION,
            digest_alg: row.digest_alg.clone(),
            thm_hash: hex.clone(),
            statement_digest: to_hex(&row.statement_digest),
            canonical_name: format!("arith.mined.lemma_{}", &hex[..12]),
            aliases: vec![format!("mined_alias_{}", &hex[..8])],
            meaning: format!("Admitted wrapping-i32 identity {}.", row.canonical_statement),
            tags: vec![
                "arith".to_owned(),
                "bv32".to_owned(),
                "mined".to_owned(),
            ],
            status: CuratedCardStatus::Curated,
            superseded_by: None,
            curated_by: "blind-curator".to_owned(),
            curated_commit: String::new(),
        };
        let card_path = curated_arith_dir.join(format!("{}.json", &hex[..16]));
        std::fs::write(&card_path, format_curated_card_json(&card))
            .map_err(|e| format!("write {}: {e}", card_path.display()))?;
    }

    let val = validate_catalog(&catalog_dir, Some(&replayed))?;
    if !val.ok {
        return Err(format!("catalog validation failed: {}", val.to_text()));
    }

    let theory_lib = discover_admitted_theory_library(&replayed)
        .map_err(|e| format!("discover_admitted_theory_library failed: {e:?}"))?;
    let seed_only_lib = LemmaLibrary::from_theory_library(&replayed, &theory_lib)
        .map_err(|e| format!("seed LemmaLibrary failed: {e}"))?;

    let mut catalog_lib = seed_only_lib.clone();
    let preload_report = catalog_lib.preload_from_catalog_dir(
        &replayed,
        &catalog_dir,
        &CatalogPreloadFilter::default(),
    )?;

    let goal = ProofGoal::demand(
        "pr46_catalog_downstream_benchmark",
        "demand_compiler",
        vec![0],
        downstream_benchmark_wrapping_i32_expr(),
        WrappingI32Expr::var(0),
    );

    let ProofSearchOutcome::Proved(cold) =
        search_proof_levin(&goal, &seed_only_lib, config.prover_budget)
    else {
        return Err("cold downstream benchmark proof search failed".to_owned());
    };
    let ProofSearchOutcome::Proved(preloaded) =
        search_proof_levin(&goal, &catalog_lib, config.prover_budget)
    else {
        return Err("catalog-preloaded downstream benchmark proof search failed".to_owned());
    };

    if cold.artifact.expected_thm_hash != preloaded.artifact.expected_thm_hash {
        return Err("cold vs catalog-preloaded theorem hash mismatch".to_owned());
    }

    let reused_catalog_non_seed_lemmas: Vec<Hash> = preloaded
        .artifact
        .used_prior_lemmas
        .iter()
        .copied()
        .filter(|h| !seed_hash_set.contains(h))
        .collect();

    {
        let mut open_core = Core::open(&cas_dir)
            .map_err(|e| format!("Core::open({}): {e}", cas_dir.display()))?;
        admit_proved_theorem(
            &mut open_core,
            &preloaded.artifact.holb,
            Some(preloaded.artifact.expected_thm_hash),
        )
        .map_err(|e| format!("admit catalog-preloaded downstream theorem failed: {e}"))?;
    }

    std::fs::remove_dir_all(&catalog_dir)
        .map_err(|e| format!("delete catalog {}: {e}", catalog_dir.display()))?;

    let mut optional_lib = LemmaLibrary::new();
    let missing_report = optional_lib.preload_from_catalog_dir(
        &replayed,
        &catalog_dir,
        &CatalogPreloadFilter::default(),
    )?;
    if missing_report.catalog_present || missing_report.loaded_count() != 0 {
        return Err("deleted catalog dir did not return missing_optional report".to_owned());
    }

    let replayed_after = Core::replay(&cas_dir)
        .map_err(|e| format!("Core::replay after catalog deletion failed: {e}"))?;
    let replay_after_catalog_delete_ok = replayed_after
        .kernel()
        .get_thm(&preloaded.artifact.expected_thm_hash)
        .is_some();
    if !replay_after_catalog_delete_ok {
        return Err("admitted downstream theorem missing after genesis replay".to_owned());
    }

    let proof_ops_saved =
        (cold.artifact.proof_op_count as i64) - (preloaded.artifact.proof_op_count as i64);

    Ok(CatalogPreloadedReuseReport {
        goal_name: "pr46_catalog_downstream_benchmark".to_owned(),
        goal_thm_hash: preloaded.artifact.expected_thm_hash,
        catalog_preloaded_count: preload_report.loaded_count(),
        cold_proof_ops: cold.artifact.proof_op_count,
        preloaded_proof_ops: preloaded.artifact.proof_op_count,
        proof_ops_saved,
        cold_holb_bytes: cold.artifact.holb.len(),
        preloaded_holb_bytes: preloaded.artifact.holb.len(),
        cold_search_fuel: cold.total_search_steps,
        preloaded_search_fuel: preloaded.total_search_steps,
        cold_winning_tactic: cold.winning_tactic,
        preloaded_winning_tactic: preloaded.winning_tactic,
        reused_all_lemmas: preloaded.artifact.used_prior_lemmas,
        reused_catalog_non_seed_lemmas,
        replay_after_catalog_delete_ok,
        replayed_entries: replayed_after.entries().len(),
    })
}
