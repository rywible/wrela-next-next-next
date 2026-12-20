//! Curiosity-driven exploration runner over admitted `archive/theories/` and
//! `WASM_STEP` (`WrappingI32Expr` / `SymbolicAluOp`).
//!
//! Strictly read-only toward `&Core` and `archive/theories/`: takes `&Core`
//! (immutable reference) and runs under an explicit `ExplorationBudget` separate
//! from demand-driven compilation.

use std::collections::{HashMap, HashSet};

use archive_provers::{wrapping_i32_from_theory_expr, WrappingI32Expr};
use archive_theories::rewrites::{
    add0_mul1_lhs, discover_admitted_rewrite_rules, eqz_clean_lhs, one_unit_lhs, shl0_shru0_lhs,
    wrap_identity_5_lhs, zero_noise_lhs, RewriteRuleEntry, C_IS_SEPARATING_PRED, C_W32_ADD,
    C_W32_AND, C_W32_EQ, C_W32_EQZ, C_W32_GE_U, C_W32_LE_S, C_W32_LT_U, C_W32_MUL, C_W32_NE,
    C_W32_OR, C_W32_SHL, C_W32_SHR_U, C_W32_SUB, C_W32_XOR,
};
use holw_core::core::Core;
use holw_core::wasm_axioms::SymbolicAluOp;

use crate::expr::{expr_arity_mask, expr_cost, expr_depth, expr_op_mask, BINARY_ALU_OPS};
use crate::filter::CandidateFilter;
use crate::probes::{
    eval_binop_outputs, eval_eqz_outputs, fingerprint_outputs, ProbeSuite, SplitMix64,
};
use crate::separating::discover_small_domain_separating_sets;
use crate::store::{ConjectureKind, ConjectureRecord};

/// Explicit curiosity-driven exploration budget strictly separate from
/// demand-driven compilation budgets.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ExplorationBudget {
    /// Maximum candidate relational statements empirically evaluated.
    pub max_candidates: usize,
    /// Maximum well-typed expressions enumerated for equivalence clustering.
    pub max_expressions: usize,
    /// Maximum AST depth for enumerated expressions.
    pub max_ast_depth: usize,
    /// Total abstract exploration fuel units across enumeration & filtering.
    pub exploration_fuel: u64,
    /// Number of seeded `SplitMix64` PRNG probe vectors added after boundary words.
    pub random_probe_vectors: usize,
    /// Maximum distinct variable arity (`1..=3`).
    pub max_arity: usize,
    /// Maximum ranked conjectures emitted (`0` = emit all surviving unique conjectures).
    pub max_emitted: usize,
}

impl ExplorationBudget {
    /// Constructs a balanced curiosity budget centered on a target candidate evaluation cap.
    pub fn for_candidates(max_candidates: usize) -> Self {
        let max_expressions = (max_candidates / 4).clamp(256, 3_072);
        let exploration_fuel = (max_candidates as u64).saturating_mul(256).max(4_096);
        Self {
            max_candidates,
            max_expressions,
            max_ast_depth: 3,
            exploration_fuel,
            random_probe_vectors: 18,
            max_arity: 3,
            max_emitted: 0,
        }
    }
}

impl Default for ExplorationBudget {
    fn default() -> Self {
        Self::for_candidates(10_000)
    }
}

/// Read-only snapshot of admitted theories inspected from `&Core`.
#[derive(Debug, Clone)]
pub struct TheoryContext {
    pub core_entries_observed: usize,
    pub admitted_rewrite_rules: Vec<RewriteRuleEntry>,
    pub admitted_w32_defs: usize,
    pub has_separating_pred_def: bool,
}

/// Read-only inspection of admitted `archive/theories/` items present in `&Core`.
pub fn inspect_theory_context(core: &Core) -> Result<TheoryContext, String> {
    let admitted_rewrite_rules = discover_admitted_rewrite_rules(core)
        .map_err(|e| format!("failed inspecting admitted rewrite rules: {e:?}"))?;
    let arena = core.kernel().arena();
    const W32_DEFS: [u32; 14] = [
        C_W32_ADD,
        C_W32_SUB,
        C_W32_MUL,
        C_W32_AND,
        C_W32_OR,
        C_W32_XOR,
        C_W32_SHL,
        C_W32_SHR_U,
        C_W32_EQ,
        C_W32_NE,
        C_W32_LT_U,
        C_W32_LE_S,
        C_W32_GE_U,
        C_W32_EQZ,
    ];
    let admitted_w32_defs = W32_DEFS.iter().filter(|&&c| arena.has_const(c)).count();
    let has_separating_pred_def = arena.has_const(C_IS_SEPARATING_PRED);
    Ok(TheoryContext {
        core_entries_observed: core.entries().len(),
        admitted_rewrite_rules,
        admitted_w32_defs,
        has_separating_pred_def,
    })
}

/// Complete telemetry from one curiosity-driven discovery run.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DiscoveryStats {
    pub seed: u64,
    pub expressions_enumerated: usize,
    pub equivalence_clusters: usize,
    pub probes_per_candidate: usize,
    pub boundary_probes: usize,
    pub random_probes: usize,
    pub candidates_evaluated: usize,
    pub candidates_falsified: usize,
    pub reflexive_filtered: usize,
    pub deduplicated: usize,
    pub subsumed_by_core: usize,
    pub emitted: usize,
    pub emitted_algebraic_identity: usize,
    pub emitted_invariant: usize,
    pub emitted_canonical_form: usize,
    pub emitted_separating_set: usize,
    pub fuel_spent: u64,
    pub fuel_budget: u64,
    pub admitted_theory_rules_detected: usize,
    pub admitted_w32_defs_detected: usize,
    pub core_entries_observed: usize,
}

/// Output bundle of `run_discovery`: deterministic ranked unproved conjectures + telemetry.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DiscoveryReport {
    pub stats: DiscoveryStats,
    pub conjectures: Vec<ConjectureRecord>,
}

struct EnumExpr {
    expr: WrappingI32Expr,
    depth: usize,
    arity_mask: u8,
    cost: usize,
    outputs: Vec<u32>,
    fingerprint: u64,
}

/// Runs the curiosity-driven typed conjecture generator against a strictly
/// read-only `&Core` reference under `budget` and deterministic `seed`.
pub fn run_discovery(
    core: &Core,
    seed: u64,
    budget: ExplorationBudget,
) -> Result<DiscoveryReport, String> {
    let theory_ctx = inspect_theory_context(core)?;
    let suite = ProbeSuite::new(seed, budget.random_probe_vectors);
    let mut rng = SplitMix64::new(seed ^ 0x4449_5343_4f56_4552);

    // Phase 1: Bottom-up typed expression enumeration & equivalence clustering.
    let (pool, clusters, enum_fuel) = enumerate_and_cluster(&suite, &budget, &mut rng);

    let mut filter = CandidateFilter::new(
        core,
        &suite,
        budget.max_candidates,
        budget.exploration_fuel,
        enum_fuel,
    );

    // Phase 2, Stream 1: Probe PR-19 rewrite theory patterns (verifies live subsumption
    // when `archive/theories/` is admitted in `Core`, or discovers them on an empty store!).
    run_theory_seed_stream(&mut filter)?;

    // Phase 2, Stream 2: Structured invariant & algebraic law sweep across all 14 ops.
    run_structured_law_stream(&mut filter, budget.max_arity)?;

    // Phase 2, Stream 3: Small-domain separating-set discovery over bitwidth & algebraic fragments.
    if filter.has_budget() {
        let sep_evals = discover_small_domain_separating_sets(8);
        for ev in sep_evals {
            if !filter.has_budget() {
                break;
            }
            let _ = filter.accept_separating_set(ev)?;
        }
    }

    // Phase 2, Stream 4: Equivalence-class clustering -> Canonical Forms & Algebraic Identities.
    run_cluster_extraction_stream(&mut filter, &pool, &clusters)?;

    // Phase 2, Stream 5: Seeded exploratory candidate probing over the enumerated pool
    // until `max_candidates` or `exploration_fuel` is reached.
    run_seeded_exploration_stream(&mut filter, &pool, &mut rng)?;

    // Phase 3: Novelty scoring & deterministic total ranking.
    let (conjectures, fstats) = filter.finalize_ranked(budget.max_emitted);

    let mut emitted_algebraic_identity = 0usize;
    let mut emitted_invariant = 0usize;
    let mut emitted_canonical_form = 0usize;
    let mut emitted_separating_set = 0usize;
    for rec in &conjectures {
        match rec.kind {
            ConjectureKind::AlgebraicIdentity => emitted_algebraic_identity += 1,
            ConjectureKind::Invariant => emitted_invariant += 1,
            ConjectureKind::CanonicalForm => emitted_canonical_form += 1,
            ConjectureKind::SeparatingSet => emitted_separating_set += 1,
        }
    }

    let stats = DiscoveryStats {
        seed,
        expressions_enumerated: pool.len(),
        equivalence_clusters: clusters.len(),
        probes_per_candidate: suite.len(),
        boundary_probes: suite.boundary_count(),
        random_probes: suite.random_count(),
        candidates_evaluated: fstats.candidates_evaluated,
        candidates_falsified: fstats.candidates_falsified,
        reflexive_filtered: fstats.reflexive_filtered,
        deduplicated: fstats.deduplicated,
        subsumed_by_core: fstats.subsumed_by_core,
        emitted: conjectures.len(),
        emitted_algebraic_identity,
        emitted_invariant,
        emitted_canonical_form,
        emitted_separating_set,
        fuel_spent: fstats.fuel_spent,
        fuel_budget: budget.exploration_fuel,
        admitted_theory_rules_detected: theory_ctx.admitted_rewrite_rules.len(),
        admitted_w32_defs_detected: theory_ctx.admitted_w32_defs,
        core_entries_observed: theory_ctx.core_entries_observed,
    };

    Ok(DiscoveryReport { stats, conjectures })
}

fn enumerate_and_cluster(
    suite: &ProbeSuite,
    budget: &ExplorationBudget,
    rng: &mut SplitMix64,
) -> (Vec<EnumExpr>, Vec<Vec<usize>>, u64) {
    let max_exprs = budget.max_expressions;
    let max_depth = budget.max_ast_depth;
    let max_arity = budget.max_arity.clamp(1, 3);
    // Reserve at least half of exploration fuel for candidate evaluation.
    let enum_fuel_cap = budget.exploration_fuel / 2;
    let mut fuel_spent = 0u64;

    let mut pool: Vec<EnumExpr> = Vec::with_capacity(max_exprs.min(4_096));
    let mut seen_ast: HashSet<WrappingI32Expr> = HashSet::with_capacity(max_exprs.min(4_096));

    let push_expr = |pool: &mut Vec<EnumExpr>,
                     seen: &mut HashSet<WrappingI32Expr>,
                     fuel: &mut u64,
                     expr: WrappingI32Expr,
                     depth: usize,
                     outputs: Vec<u32>|
     -> bool {
        if pool.len() >= max_exprs || *fuel >= enum_fuel_cap || depth > max_depth {
            return false;
        }
        if !seen.insert(expr.clone()) {
            return true;
        }
        let arity_mask = expr_arity_mask(&expr);
        let cost = expr_cost(&expr);
        let fingerprint = fingerprint_outputs(&outputs);
        pool.push(EnumExpr {
            expr,
            depth,
            arity_mask,
            cost,
            outputs,
            fingerprint,
        });
        *fuel = fuel.saturating_add(1);
        true
    };

    // Depth 0: variables & domain constants.
    for v in 0..max_arity {
        let outputs = suite.column(v).unwrap_or(&[]).to_vec();
        if !push_expr(
            &mut pool,
            &mut seen_ast,
            &mut fuel_spent,
            WrappingI32Expr::Var(v as u32),
            0,
            outputs,
        ) {
            break;
        }
    }

    const CONSTS: [u32; 8] = [
        0,
        1,
        2,
        31,
        32,
        0xffff_ffff,
        0x8000_0000,
        0x7fff_ffff,
    ];
    for &c in &CONSTS {
        let outputs = vec![c; suite.len()];
        if !push_expr(
            &mut pool,
            &mut seen_ast,
            &mut fuel_spent,
            WrappingI32Expr::Const(c),
            0,
            outputs,
        ) {
            break;
        }
    }

    let d0_end = pool.len();

    // Depth 1: unary `eqz` and binary `WASM_STEP` operations over depth-0 leaves.
    if max_depth >= 1 && pool.len() < max_exprs && fuel_spent < enum_fuel_cap {
        let mut scratch = Vec::with_capacity(suite.len());
        for i in 0..d0_end {
            if pool[i].arity_mask == 0 {
                continue;
            }
            eval_eqz_outputs(&pool[i].outputs, &mut scratch);
            let expr = WrappingI32Expr::i32_eqz(pool[i].expr.clone());
            if !push_expr(
                &mut pool,
                &mut seen_ast,
                &mut fuel_spent,
                expr,
                1,
                scratch.clone(),
            ) {
                break;
            }
        }

        'd1_outer: for op in BINARY_ALU_OPS {
            for i in 0..d0_end {
                for j in 0..d0_end {
                    let combined_arity = pool[i].arity_mask | pool[j].arity_mask;
                    // Skip constant-only pairs (pure constant folding) and 3-var depth-1.
                    if combined_arity == 0 {
                        continue;
                    }
                    // Keep depth-1 focused on (x0, const), (const, x0), (x0, x0), (x0, x1), (x1, x0).
                    if (combined_arity & 0b100) != 0 {
                        continue;
                    }
                    if pool[i].arity_mask == 0b10 && pool[j].arity_mask == 0 {
                        continue;
                    }
                    if pool[i].arity_mask == 0 && pool[j].arity_mask == 0b10 {
                        continue;
                    }
                    eval_binop_outputs(op, &pool[i].outputs, &pool[j].outputs, &mut scratch);
                    let expr =
                        WrappingI32Expr::bin(op, pool[i].expr.clone(), pool[j].expr.clone());
                    if !push_expr(
                        &mut pool,
                        &mut seen_ast,
                        &mut fuel_spent,
                        expr,
                        1,
                        scratch.clone(),
                    ) {
                        break 'd1_outer;
                    }
                }
            }
        }
    }

    let d1_end = pool.len();

    // Depth 2: structured unary/binary algebraic compositions over depth-1 & depth-0.
    if max_depth >= 2 && pool.len() < max_exprs && fuel_spent < enum_fuel_cap {
        let mut scratch = Vec::with_capacity(suite.len());

        // 2a. `eqz(d1)` for every depth-1 expression (discovers `eqz(x ^ y) = (x == y)`,
        //     `eqz(eqz(x)) = (x != 0)`, `eqz(x - x) = 1`, etc.).
        for i in d0_end..d1_end {
            eval_eqz_outputs(&pool[i].outputs, &mut scratch);
            let expr = WrappingI32Expr::i32_eqz(pool[i].expr.clone());
            if !push_expr(
                &mut pool,
                &mut seen_ast,
                &mut fuel_spent,
                expr,
                2,
                scratch.clone(),
            ) {
                break;
            }
        }

        // 2b. Core algebraic ops combining depth-1 terms with depth-0 variables and key constants.
        const CORE_OPS: [SymbolicAluOp; 8] = [
            SymbolicAluOp::I32Add,
            SymbolicAluOp::I32Sub,
            SymbolicAluOp::I32Mul,
            SymbolicAluOp::I32Xor,
            SymbolicAluOp::I32And,
            SymbolicAluOp::I32Or,
            SymbolicAluOp::I32Shl,
            SymbolicAluOp::I32ShrU,
        ];
        // Compact set of leaf indices: x0, x1 (if present), 0, 1, 31, 32, -1.
        let key_leaves: Vec<usize> = (0..d0_end)
            .filter(|&idx| {
                matches!(
                    pool[idx].expr,
                    WrappingI32Expr::Var(0 | 1)
                        | WrappingI32Expr::Const(0 | 1 | 31 | 32 | 0xffff_ffff)
                )
            })
            .collect();

        // Compact set of depth-1 expressions using core ops or `eqz`.
        let core_d1: Vec<usize> = (d0_end..d1_end)
            .filter(|&idx| {
                let e = &pool[idx].expr;
                matches!(
                    e,
                    WrappingI32Expr::UnaryEqz(_)
                        | WrappingI32Expr::BinOp {
                            op: SymbolicAluOp::I32Add
                                | SymbolicAluOp::I32Sub
                                | SymbolicAluOp::I32Mul
                                | SymbolicAluOp::I32Xor
                                | SymbolicAluOp::I32And
                                | SymbolicAluOp::I32Or
                                | SymbolicAluOp::I32Shl
                                | SymbolicAluOp::I32ShrU
                                | SymbolicAluOp::I32Eq
                                | SymbolicAluOp::I32Ne,
                            ..
                        }
                )
            })
            .collect();

        // Systematic unary & 2-variable depth-2 combinations (e.g. `(x + 0) * 1`, `(x ^ -1) + 1`,
        // `0 - (0 - x)`, `(x + y) - y`, `x & (x | y)`, `(x & y) << 1`, `(x << 0) >>u 0`).
        let d2_systematic_cap = (max_exprs * 3) / 4;
        'd2_sys: for &op in &CORE_OPS {
            for &d1_idx in &core_d1 {
                for &leaf_idx in &key_leaves {
                    if pool.len() >= d2_systematic_cap || fuel_spent >= enum_fuel_cap {
                        break 'd2_sys;
                    }
                    let mask = pool[d1_idx].arity_mask | pool[leaf_idx].arity_mask;
                    if mask == 0 || (mask & 0b100) != 0 {
                        continue;
                    }
                    // Left-nested: op(d1, leaf)
                    eval_binop_outputs(op, &pool[d1_idx].outputs, &pool[leaf_idx].outputs, &mut scratch);
                    let e_lr = WrappingI32Expr::bin(
                        op,
                        pool[d1_idx].expr.clone(),
                        pool[leaf_idx].expr.clone(),
                    );
                    if !push_expr(
                        &mut pool,
                        &mut seen_ast,
                        &mut fuel_spent,
                        e_lr,
                        2,
                        scratch.clone(),
                    ) {
                        break 'd2_sys;
                    }
                    // Right-nested: op(leaf, d1)
                    if pool.len() >= d2_systematic_cap || fuel_spent >= enum_fuel_cap {
                        break 'd2_sys;
                    }
                    eval_binop_outputs(op, &pool[leaf_idx].outputs, &pool[d1_idx].outputs, &mut scratch);
                    let e_rl = WrappingI32Expr::bin(
                        op,
                        pool[leaf_idx].expr.clone(),
                        pool[d1_idx].expr.clone(),
                    );
                    if !push_expr(
                        &mut pool,
                        &mut seen_ast,
                        &mut fuel_spent,
                        e_rl,
                        2,
                        scratch.clone(),
                    ) {
                        break 'd2_sys;
                    }
                }
            }
        }

        // 2c. Seeded depth-2 / depth-3 exploration combining deeper expressions (discovers
        //     De Morgan, adder/XOR laws, bitwise decompositions, and seed-diverse motifs).
        let mut attempts = 0usize;
        let max_attempts = max_exprs.saturating_mul(4);
        while pool.len() < max_exprs && fuel_spent < enum_fuel_cap && attempts < max_attempts {
            attempts += 1;
            let op_idx = rng.next_usize(BINARY_ALU_OPS.len() + 1);
            if op_idx == BINARY_ALU_OPS.len() {
                let a_idx = rng.next_usize(pool.len());
                let new_depth = pool[a_idx].depth + 1;
                if new_depth > max_depth || pool[a_idx].arity_mask == 0 {
                    continue;
                }
                eval_eqz_outputs(&pool[a_idx].outputs, &mut scratch);
                let expr = WrappingI32Expr::i32_eqz(pool[a_idx].expr.clone());
                if !push_expr(
                    &mut pool,
                    &mut seen_ast,
                    &mut fuel_spent,
                    expr,
                    new_depth,
                    scratch.clone(),
                ) {
                    break;
                }
            } else {
                let op = BINARY_ALU_OPS[op_idx];
                let a_idx = rng.next_usize(pool.len());
                let b_idx = rng.next_usize(pool.len());
                let new_depth = 1 + pool[a_idx].depth.max(pool[b_idx].depth);
                let arity = pool[a_idx].arity_mask | pool[b_idx].arity_mask;
                if new_depth > max_depth || arity == 0 {
                    continue;
                }
                eval_binop_outputs(op, &pool[a_idx].outputs, &pool[b_idx].outputs, &mut scratch);
                let expr = WrappingI32Expr::bin(
                    op,
                    pool[a_idx].expr.clone(),
                    pool[b_idx].expr.clone(),
                );
                if !push_expr(
                    &mut pool,
                    &mut seen_ast,
                    &mut fuel_spent,
                    expr,
                    new_depth,
                    scratch.clone(),
                ) {
                    break;
                }
            }
        }
    }

    // Build exact behavioral equivalence clusters (fingerprint bucket + exact slice match).
    let mut buckets: HashMap<u64, Vec<usize>> = HashMap::with_capacity(pool.len());
    let mut clusters: Vec<Vec<usize>> = Vec::new();
    for (idx, item) in pool.iter().enumerate() {
        let entry = buckets.entry(item.fingerprint).or_default();
        let mut matched_cluster = None;
        for &cid in entry.iter() {
            let rep_idx = clusters[cid][0];
            if pool[rep_idx].outputs == item.outputs {
                matched_cluster = Some(cid);
                break;
            }
        }
        if let Some(cid) = matched_cluster {
            clusters[cid].push(idx);
        } else {
            let cid = clusters.len();
            clusters.push(vec![idx]);
            entry.push(cid);
        }
    }

    // Sort each equivalence cluster by minimal cost -> canonical normal form is index 0!
    for cluster in &mut clusters {
        cluster.sort_by(|&a, &b| {
            pool[a]
                .cost
                .cmp(&pool[b].cost)
                .then_with(|| pool[a].expr.node_count().cmp(&pool[b].expr.node_count()))
                .then_with(|| pool[a].depth.cmp(&pool[b].depth))
                .then_with(|| pool[a].expr.cmp(&pool[b].expr))
        });
    }

    (pool, clusters, fuel_spent)
}

fn run_theory_seed_stream(filter: &mut CandidateFilter<'_>) -> Result<(), String> {
    let patterns: [(&str, WrappingI32Expr, WrappingI32Expr); 6] = [
        (
            "theory_add0_mul1",
            wrapping_i32_from_theory_expr(&add0_mul1_lhs()),
            WrappingI32Expr::var(0),
        ),
        (
            "theory_shl0_shru0",
            wrapping_i32_from_theory_expr(&shl0_shru0_lhs()),
            WrappingI32Expr::var(0),
        ),
        (
            "theory_wrap_identity_5",
            wrapping_i32_from_theory_expr(&wrap_identity_5_lhs()),
            WrappingI32Expr::var(0),
        ),
        (
            "theory_zero_noise_elim",
            wrapping_i32_from_theory_expr(&zero_noise_lhs()),
            WrappingI32Expr::constant(0),
        ),
        (
            "theory_one_unit_elim",
            wrapping_i32_from_theory_expr(&one_unit_lhs()),
            WrappingI32Expr::constant(1),
        ),
        (
            "theory_eqz_clean",
            wrapping_i32_from_theory_expr(&eqz_clean_lhs()),
            WrappingI32Expr::i32_eqz(WrappingI32Expr::var(0)),
        ),
    ];

    for (tag, lhs, rhs) in patterns {
        if !filter.has_budget() {
            break;
        }
        let _ = filter.evaluate_expr_candidate(
            ConjectureKind::CanonicalForm,
            tag,
            &lhs,
            &rhs,
            2,
        )?;
    }
    Ok(())
}

fn run_structured_law_stream(
    filter: &mut CandidateFilter<'_>,
    max_arity: usize,
) -> Result<(), String> {
    let x = WrappingI32Expr::var(0);
    let y = WrappingI32Expr::var(1);
    let z = WrappingI32Expr::var(2);
    let c0 = WrappingI32Expr::constant(0);
    let c1 = WrappingI32Expr::constant(1);
    let cm1 = WrappingI32Expr::constant(0xffff_ffff);

    // 1. Unary idempotence, self-zero, self-one, and `eqz(op(x, x)) = 1` laws.
    for op in BINARY_ALU_OPS {
        if !filter.has_budget() {
            return Ok(());
        }
        let xx = WrappingI32Expr::bin(op, x.clone(), x.clone());
        let _ = filter.evaluate_expr_candidate(
            ConjectureKind::Invariant,
            "idempotence",
            &xx,
            &x,
            2,
        )?;
        let _ = filter.evaluate_expr_candidate(
            ConjectureKind::Invariant,
            "self_zero",
            &xx,
            &c0,
            2,
        )?;
        let _ = filter.evaluate_expr_candidate(
            ConjectureKind::Invariant,
            "self_one",
            &xx,
            &c1,
            2,
        )?;
        let eqz_xx = WrappingI32Expr::i32_eqz(xx);
        let _ = filter.evaluate_expr_candidate(
            ConjectureKind::Invariant,
            "eqz_invariant",
            &eqz_xx,
            &c1,
            2,
        )?;
    }

    // 2. Left/right identities, annihilators, and shift-mask / boundary constant laws.
    const LAW_CONSTS: [u32; 7] = [0, 1, 31, 32, 0xffff_ffff, 0x8000_0000, 0x7fff_ffff];
    for op in BINARY_ALU_OPS {
        for &c in &LAW_CONSTS {
            if !filter.has_budget() {
                return Ok(());
            }
            let cv = WrappingI32Expr::constant(c);
            let xc = WrappingI32Expr::bin(op, x.clone(), cv.clone());
            let cx = WrappingI32Expr::bin(op, cv.clone(), x.clone());

            let _ = filter.evaluate_expr_candidate(
                ConjectureKind::Invariant,
                "right_identity",
                &xc,
                &x,
                2,
            )?;
            let _ = filter.evaluate_expr_candidate(
                ConjectureKind::Invariant,
                "left_identity",
                &cx,
                &x,
                2,
            )?;
            let _ = filter.evaluate_expr_candidate(
                ConjectureKind::Invariant,
                "right_annihilator",
                &xc,
                &cv,
                2,
            )?;
            let _ = filter.evaluate_expr_candidate(
                ConjectureKind::Invariant,
                "left_annihilator",
                &cx,
                &cv,
                2,
            )?;
            let _ = filter.evaluate_expr_candidate(
                ConjectureKind::Invariant,
                "right_zero_law",
                &xc,
                &c0,
                2,
            )?;
            let _ = filter.evaluate_expr_candidate(
                ConjectureKind::Invariant,
                "right_one_law",
                &xc,
                &c1,
                2,
            )?;
        }
    }

    // 3. Involutions `f(f(x)) = x` and boolean-idempotence / predicate invariants.
    let unary_templates: [(&str, WrappingI32Expr); 9] = [
        ("neg_involution", WrappingI32Expr::i32_sub(c0.clone(), x.clone())),
        ("bitnot_involution", WrappingI32Expr::i32_xor(x.clone(), cm1.clone())),
        ("xor1_involution", WrappingI32Expr::i32_xor(x.clone(), c1.clone())),
        (
            "xor_msb_involution",
            WrappingI32Expr::i32_xor(x.clone(), WrappingI32Expr::constant(0x8000_0000)),
        ),
        ("eqz_involution_test", WrappingI32Expr::i32_eqz(x.clone())),
        ("add1_involution_test", WrappingI32Expr::i32_add(x.clone(), c1.clone())),
        ("shl1_involution_test", WrappingI32Expr::i32_shl(x.clone(), c1.clone())),
        ("sub_m1_involution_test", WrappingI32Expr::i32_sub(cm1.clone(), x.clone())),
        (
            "sub_max_involution_test",
            WrappingI32Expr::i32_sub(WrappingI32Expr::constant(0x7fff_ffff), x.clone()),
        ),
    ];
    for (tag, f) in unary_templates {
        if !filter.has_budget() {
            return Ok(());
        }
        let mut env = std::collections::BTreeMap::new();
        env.insert(0, f.clone());
        let ff = f.substitute(&env);
        let _ = filter.evaluate_expr_candidate(ConjectureKind::Invariant, tag, &ff, &x, 2)?;
    }

    // 4. Bitwise, two's complement, shift-mask, and overflow-boundary predicate checks.
    let unary_and_pred_candidates: [(&str, ConjectureKind, WrappingI32Expr, WrappingI32Expr); 14] = [
        (
            "twos_complement",
            ConjectureKind::AlgebraicIdentity,
            WrappingI32Expr::i32_add(WrappingI32Expr::i32_xor(x.clone(), cm1.clone()), c1.clone()),
            WrappingI32Expr::i32_sub(c0.clone(), x.clone()),
        ),
        (
            "bitnot_sum_all_ones",
            ConjectureKind::Invariant,
            WrappingI32Expr::i32_add(x.clone(), WrappingI32Expr::i32_xor(x.clone(), cm1.clone())),
            cm1.clone(),
        ),
        (
            "bitnot_and_zero_invariant",
            ConjectureKind::Invariant,
            WrappingI32Expr::i32_eqz(WrappingI32Expr::i32_and(
                x.clone(),
                WrappingI32Expr::i32_xor(x.clone(), cm1.clone()),
            )),
            c1.clone(),
        ),
        (
            "bitnot_or_all_ones",
            ConjectureKind::Invariant,
            WrappingI32Expr::i32_or(x.clone(), WrappingI32Expr::i32_xor(x.clone(), cm1.clone())),
            cm1.clone(),
        ),
        (
            "shl1_even_invariant",
            ConjectureKind::Invariant,
            WrappingI32Expr::i32_eqz(WrappingI32Expr::i32_and(
                WrappingI32Expr::i32_shl(x.clone(), c1.clone()),
                c1.clone(),
            )),
            c1.clone(),
        ),
        (
            "double_shl1_eq_add",
            ConjectureKind::AlgebraicIdentity,
            WrappingI32Expr::i32_shl(x.clone(), c1.clone()),
            WrappingI32Expr::i32_add(x.clone(), x.clone()),
        ),
        (
            "double_mul2_eq_add",
            ConjectureKind::AlgebraicIdentity,
            WrappingI32Expr::i32_mul(x.clone(), WrappingI32Expr::constant(2)),
            WrappingI32Expr::i32_add(x.clone(), x.clone()),
        ),
        (
            "eqz_double_eq_ne0",
            ConjectureKind::AlgebraicIdentity,
            WrappingI32Expr::i32_eqz(WrappingI32Expr::i32_eqz(x.clone())),
            WrappingI32Expr::i32_ne(x.clone(), c0.clone()),
        ),
        (
            "eqz_triple_idempotent",
            ConjectureKind::Invariant,
            WrappingI32Expr::i32_eqz(WrappingI32Expr::i32_eqz(WrappingI32Expr::i32_eqz(
                x.clone(),
            ))),
            WrappingI32Expr::i32_eqz(x.clone()),
        ),
        (
            "eqz_range_bool_mask",
            ConjectureKind::Invariant,
            WrappingI32Expr::i32_and(WrappingI32Expr::i32_eqz(x.clone()), c1.clone()),
            WrappingI32Expr::i32_eqz(x.clone()),
        ),
        (
            "sub1_eq_add_all_ones",
            ConjectureKind::AlgebraicIdentity,
            WrappingI32Expr::i32_sub(x.clone(), c1.clone()),
            WrappingI32Expr::i32_add(x.clone(), cm1.clone()),
        ),
        // Genuine near-miss falsification controls tested naturally during sweep:
        (
            "signed_overflow_check",
            ConjectureKind::Invariant,
            WrappingI32Expr::i32_le_s(x.clone(), WrappingI32Expr::i32_add(x.clone(), c1.clone())),
            c1.clone(),
        ),
        (
            "unsigned_overflow_check",
            ConjectureKind::Invariant,
            WrappingI32Expr::i32_lt_u(x.clone(), WrappingI32Expr::i32_add(x.clone(), c1.clone())),
            c1.clone(),
        ),
        (
            "shift32_wraparound_check",
            ConjectureKind::Invariant,
            WrappingI32Expr::i32_shl(x.clone(), WrappingI32Expr::constant(32)),
            c0.clone(),
        ),
    ];

    for (tag, kind, lhs, rhs) in unary_and_pred_candidates {
        if !filter.has_budget() {
            return Ok(());
        }
        let _ = filter.evaluate_expr_candidate(kind, tag, &lhs, &rhs, 2)?;
    }

    if max_arity < 2 {
        return Ok(());
    }

    // 5. Commutativity `op(x, y) = op(y, x)`.
    for op in BINARY_ALU_OPS {
        if !filter.has_budget() {
            return Ok(());
        }
        let xy = WrappingI32Expr::bin(op, x.clone(), y.clone());
        let yx = WrappingI32Expr::bin(op, y.clone(), x.clone());
        let _ = filter.evaluate_expr_candidate(
            ConjectureKind::Invariant,
            "commutativity",
            &xy,
            &yx,
            2,
        )?;
    }

    // 6. Absorption `op1(x, op2(x, y)) = x` and `op1(op2(x, y), y) = x`.
    for op1 in BINARY_ALU_OPS {
        for op2 in BINARY_ALU_OPS {
            if !filter.has_budget() {
                return Ok(());
            }
            let inner = WrappingI32Expr::bin(op2, x.clone(), y.clone());
            let left_abs = WrappingI32Expr::bin(op1, x.clone(), inner.clone());
            let _ = filter.evaluate_expr_candidate(
                ConjectureKind::Invariant,
                "absorption",
                &left_abs,
                &x,
                2,
            )?;
            let right_abs = WrappingI32Expr::bin(op1, inner, y.clone());
            let _ = filter.evaluate_expr_candidate(
                ConjectureKind::Invariant,
                "cancellation_absorption",
                &right_abs,
                &x,
                2,
            )?;
        }
    }

    // 7. Key 2-variable bitwise / arithmetic / comparison / shift-mask laws.
    let bin_laws: [(&str, ConjectureKind, WrappingI32Expr, WrappingI32Expr); 12] = [
        (
            "demorgan_and",
            ConjectureKind::Invariant,
            WrappingI32Expr::i32_xor(
                WrappingI32Expr::i32_and(
                    WrappingI32Expr::i32_xor(x.clone(), cm1.clone()),
                    WrappingI32Expr::i32_xor(y.clone(), cm1.clone()),
                ),
                cm1.clone(),
            ),
            WrappingI32Expr::i32_or(x.clone(), y.clone()),
        ),
        (
            "demorgan_or",
            ConjectureKind::Invariant,
            WrappingI32Expr::i32_xor(
                WrappingI32Expr::i32_or(
                    WrappingI32Expr::i32_xor(x.clone(), cm1.clone()),
                    WrappingI32Expr::i32_xor(y.clone(), cm1.clone()),
                ),
                cm1.clone(),
            ),
            WrappingI32Expr::i32_and(x.clone(), y.clone()),
        ),
        (
            "xor_from_or_and",
            ConjectureKind::AlgebraicIdentity,
            WrappingI32Expr::i32_xor(
                WrappingI32Expr::i32_or(x.clone(), y.clone()),
                WrappingI32Expr::i32_and(x.clone(), y.clone()),
            ),
            WrappingI32Expr::i32_xor(x.clone(), y.clone()),
        ),
        (
            "xor_from_or_sub_and",
            ConjectureKind::AlgebraicIdentity,
            WrappingI32Expr::i32_sub(
                WrappingI32Expr::i32_or(x.clone(), y.clone()),
                WrappingI32Expr::i32_and(x.clone(), y.clone()),
            ),
            WrappingI32Expr::i32_xor(x.clone(), y.clone()),
        ),
        (
            "adder_xor_carry",
            ConjectureKind::AlgebraicIdentity,
            WrappingI32Expr::i32_add(
                WrappingI32Expr::i32_xor(x.clone(), y.clone()),
                WrappingI32Expr::i32_shl(WrappingI32Expr::i32_and(x.clone(), y.clone()), c1.clone()),
            ),
            WrappingI32Expr::i32_add(x.clone(), y.clone()),
        ),
        (
            "or_from_xor_add_and",
            ConjectureKind::AlgebraicIdentity,
            WrappingI32Expr::i32_add(
                WrappingI32Expr::i32_xor(x.clone(), y.clone()),
                WrappingI32Expr::i32_and(x.clone(), y.clone()),
            ),
            WrappingI32Expr::i32_or(x.clone(), y.clone()),
        ),
        (
            "eqz_xor_eq",
            ConjectureKind::AlgebraicIdentity,
            WrappingI32Expr::i32_eqz(WrappingI32Expr::i32_xor(x.clone(), y.clone())),
            WrappingI32Expr::i32_eq(x.clone(), y.clone()),
        ),
        (
            "eqz_sub_eq",
            ConjectureKind::AlgebraicIdentity,
            WrappingI32Expr::i32_eqz(WrappingI32Expr::i32_sub(x.clone(), y.clone())),
            WrappingI32Expr::i32_eq(x.clone(), y.clone()),
        ),
        (
            "shl_mask31_invariant",
            ConjectureKind::Invariant,
            WrappingI32Expr::i32_shl(
                x.clone(),
                WrappingI32Expr::i32_and(y.clone(), WrappingI32Expr::constant(31)),
            ),
            WrappingI32Expr::i32_shl(x.clone(), y.clone()),
        ),
        (
            "shru_mask31_invariant",
            ConjectureKind::Invariant,
            WrappingI32Expr::i32_shr_u(
                x.clone(),
                WrappingI32Expr::i32_and(y.clone(), WrappingI32Expr::constant(31)),
            ),
            WrappingI32Expr::i32_shr_u(x.clone(), y.clone()),
        ),
        (
            "and_le_ge_invariant",
            ConjectureKind::Invariant,
            WrappingI32Expr::i32_ge_u(x.clone(), WrappingI32Expr::i32_and(x.clone(), y.clone())),
            c1.clone(),
        ),
        (
            "or_ge_invariant",
            ConjectureKind::Invariant,
            WrappingI32Expr::i32_ge_u(WrappingI32Expr::i32_or(x.clone(), y.clone()), x.clone()),
            c1.clone(),
        ),
    ];

    for (tag, kind, lhs, rhs) in bin_laws {
        if !filter.has_budget() {
            return Ok(());
        }
        let _ = filter.evaluate_expr_candidate(kind, tag, &lhs, &rhs, 2)?;
    }

    if max_arity < 3 {
        return Ok(());
    }

    // 8. Associativity `op(op(x, y), z) = op(x, op(y, z))` across all 13 binary ops.
    for op in BINARY_ALU_OPS {
        if !filter.has_budget() {
            return Ok(());
        }
        let lhs = WrappingI32Expr::bin(
            op,
            WrappingI32Expr::bin(op, x.clone(), y.clone()),
            z.clone(),
        );
        let rhs = WrappingI32Expr::bin(
            op,
            x.clone(),
            WrappingI32Expr::bin(op, y.clone(), z.clone()),
        );
        let _ = filter.evaluate_expr_candidate(
            ConjectureKind::Invariant,
            "associativity",
            &lhs,
            &rhs,
            2,
        )?;
    }

    // 9. Distributivity `op1(x, op2(y, z)) = op2(op1(x, y), op1(x, z))` across core ops.
    const DIST_OPS: [SymbolicAluOp; 8] = [
        SymbolicAluOp::I32Add,
        SymbolicAluOp::I32Sub,
        SymbolicAluOp::I32Mul,
        SymbolicAluOp::I32Xor,
        SymbolicAluOp::I32And,
        SymbolicAluOp::I32Or,
        SymbolicAluOp::I32Shl,
        SymbolicAluOp::I32ShrU,
    ];
    for op1 in DIST_OPS {
        for op2 in DIST_OPS {
            if !filter.has_budget() {
                return Ok(());
            }
            let lhs = WrappingI32Expr::bin(
                op1,
                x.clone(),
                WrappingI32Expr::bin(op2, y.clone(), z.clone()),
            );
            let rhs = WrappingI32Expr::bin(
                op2,
                WrappingI32Expr::bin(op1, x.clone(), y.clone()),
                WrappingI32Expr::bin(op1, x.clone(), z.clone()),
            );
            let _ = filter.evaluate_expr_candidate(
                ConjectureKind::Invariant,
                "distributivity",
                &lhs,
                &rhs,
                2,
            )?;
        }
    }

    Ok(())
}

fn run_cluster_extraction_stream(
    filter: &mut CandidateFilter<'_>,
    pool: &[EnumExpr],
    clusters: &[Vec<usize>],
) -> Result<(), String> {
    // Process non-trivial equivalence classes in deterministic order of minimal representative.
    let mut multi_clusters: Vec<&Vec<usize>> = clusters
        .iter()
        .filter(|c| c.len() >= 2 && pool[c[0]].arity_mask != 0)
        .collect();
    // Also include constant equivalence classes where non-constant expressions collapse to 0/1/etc.
    let mut const_collapse_clusters: Vec<&Vec<usize>> = clusters
        .iter()
        .filter(|c| {
            c.len() >= 2
                && pool[c[0]].arity_mask == 0
                && c.iter().skip(1).any(|&idx| pool[idx].arity_mask != 0)
        })
        .collect();
    multi_clusters.append(&mut const_collapse_clusters);

    multi_clusters.sort_by(|a, b| {
        pool[a[0]]
            .cost
            .cmp(&pool[b[0]].cost)
            .then_with(|| pool[a[0]].expr.cmp(&pool[b[0]].expr))
    });

    for cluster in multi_clusters {
        if !filter.has_budget() {
            break;
        }
        let rep = &pool[cluster[0]];
        let class_size = cluster.len();
        // Limit per-cluster fanout so one giant constant-0 cluster cannot starve other clusters.
        let mut emitted_from_cluster = 0usize;
        for &idx in cluster.iter().skip(1) {
            if !filter.has_budget() || emitted_from_cluster >= 12 {
                break;
            }
            let member = &pool[idx];
            if member.arity_mask == 0 && rep.arity_mask == 0 {
                continue;
            }
            // Classify:
            // - Strictly higher cost reducing to a minimal normal form -> CanonicalForm
            // - Equal cost or cross-operator rewrite -> AlgebraicIdentity
            let (kind, tag) = if member.cost > rep.cost
                && (class_size >= 3 || member.cost >= rep.cost + 2)
            {
                (ConjectureKind::CanonicalForm, "normal_form")
            } else if expr_op_mask(&member.expr) != expr_op_mask(&rep.expr) {
                (ConjectureKind::AlgebraicIdentity, "cross_op_identity")
            } else {
                (ConjectureKind::AlgebraicIdentity, "cluster_identity")
            };

            let _ = filter.evaluate_precomputed_pair(
                kind,
                tag,
                &member.expr,
                &member.outputs,
                &rep.expr,
                &rep.outputs,
                class_size,
            )?;
            emitted_from_cluster += 1;
        }

        // Also check non-trivial equal-cost / low-cost pairs inside the cluster for cross-operator laws.
        let peer_limit = cluster.len().min(6);
        for i in 1..peer_limit {
            for j in (i + 1)..peer_limit {
                if !filter.has_budget() {
                    break;
                }
                let a = &pool[cluster[i]];
                let b = &pool[cluster[j]];
                if (a.arity_mask | b.arity_mask) == 0 {
                    continue;
                }
                if expr_op_mask(&a.expr) == expr_op_mask(&b.expr) {
                    continue;
                }
                if expr_depth(&a.expr) <= 2 && expr_depth(&b.expr) <= 2 {
                    let _ = filter.evaluate_precomputed_pair(
                        ConjectureKind::AlgebraicIdentity,
                        "cluster_cross_op",
                        &a.expr,
                        &a.outputs,
                        &b.expr,
                        &b.outputs,
                        class_size,
                    )?;
                }
            }
        }
    }

    Ok(())
}

fn run_seeded_exploration_stream(
    filter: &mut CandidateFilter<'_>,
    pool: &[EnumExpr],
    rng: &mut SplitMix64,
) -> Result<(), String> {
    if pool.len() < 2 {
        return Ok(());
    }

    // Collect indices of non-constant expressions so every probed pair involves >= 1 variable.
    let var_indices: Vec<usize> = (0..pool.len())
        .filter(|&i| pool[i].arity_mask != 0)
        .collect();
    if var_indices.is_empty() {
        return Ok(());
    }

    while filter.has_budget() {
        let a_idx = var_indices[rng.next_usize(var_indices.len())];
        let b_idx = rng.next_usize(pool.len());
        if a_idx == b_idx {
            continue;
        }
        let a = &pool[a_idx];
        let b = &pool[b_idx];
        let kind = if a.cost != b.cost && (a.cost.abs_diff(b.cost) >= 2) {
            ConjectureKind::CanonicalForm
        } else {
            ConjectureKind::AlgebraicIdentity
        };
        let _ = filter.evaluate_precomputed_pair(
            kind,
            "seeded_exploration",
            &a.expr,
            &a.outputs,
            &b.expr,
            &b.outputs,
            2,
        )?;
    }

    Ok(())
}
