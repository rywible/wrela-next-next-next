//! Autonomous definition invention and representation discovery (PR-28).
//!
//! 1. **Conservative `DefConst` anti-unification & proof-corpus compression**:
//!    - Scans admitted `WASM_STEP` theorems directly from `Core::kernel()`,
//!    - Runs Plotkin least-general generalization (anti-unification) across
//!      recurring composite subterms to synthesize closed lambda abstractions,
//!    - Validates closed RHS, zero out-of-range free type variables, acyclic
//!      constant dependency DAGs, and canonical RHS deduplication,
//!    - Admits `ProofOp::DefConst` + derived `fold_thm` + `simp_thm` into `Core`,
//!    - Re-emits the target proof corpus with identical `thm_hash`es and strictly
//!      smaller total `.holb` proof bytes (both corpus-only and net including
//!      definition + lemma overhead).
//!
//! 2. **Witnessed `DefType` representation & homomorphism discovery over `Seats`**:
//!    - Evaluates candidate state encodings over the 16-state `Seats` machine,
//!    - Rejects lossy encodings (1-bit, 2-bit seat-collapsing, 3-bit seat-dropping)
//!      with concrete distinguishing counterexamples + HOL-W impossibility proofs,
//!    - Certifies the lossless inverted-availability + cached-`any_free` sufficient-
//!      statistic representation (`RepFreeMask`) via witnessed `ProofOp::DefType`,
//!      128-case homomorphism, arbitrary-trace observation preservation, and
//!      bidirectional live migration (`RepBitset <-> RepFreeMask`).

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;
use std::time::Instant;

use archive_prelude::admit_prelude;
use archive_provers::{
    admit_invented_def_const, match_expr_pattern, prove_expr_uncompressed,
    prove_expr_with_def_consts, scan_admitted_wasm_step_corpus,
    simplify_wrapping_i32_foundational, AdmittedWasmStepTheorem, CompressedProofArtifact,
    DefConstAbstraction, DefConstRegistry, WrappingI32Expr,
};
use archive_theories::inventions::{
    admit_seats_free_mask_invention, audit_seats_free_mask_invention, canonical_def_rhs_hash,
    collect_referenced_consts, validate_def_const_batch_acyclic, validate_def_const_rhs,
    InventionRejection, SeatsFreeMaskInventionHashes, C_ABS_REP_FREE_MASK, C_REP_REP_FREE_MASK,
    INVENTED_DEF_CONST_BASE_ID, TY_REP_FREE_MASK,
};
use archive_theories::rewrites::admit_rewrite_theory_package;
use archive_theories::seats::seats_spec_step_rust;
use holw_core::core::Core;
use holw_core::hol::HolArena;
use holw_core::relation::{Relationship, ALLOWED_FOUNDATIONAL_AXIOMS};
use holw_core::sha256::Hash;
use holw_core::wasm_axioms::SymbolicAluOp;

// ============================================================================
// Part 1: Plotkin Anti-Unification Over `WrappingI32Expr`
// ============================================================================

/// Result of Plotkin least-general generalization (anti-unification) of two
/// `WrappingI32Expr` subterms `a` and `b`: `pattern[subst_a] == a` and
/// `pattern[subst_b] == b`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AntiUnificationResult {
    pub pattern: WrappingI32Expr,
    pub binders: Vec<u32>,
    pub subst_a: BTreeMap<u32, WrappingI32Expr>,
    pub subst_b: BTreeMap<u32, WrappingI32Expr>,
}

struct AntiUnifyState {
    phi: BTreeMap<(WrappingI32Expr, WrappingI32Expr), u32>,
    next_var: u32,
}

impl AntiUnifyState {
    fn new() -> Self {
        Self {
            phi: BTreeMap::new(),
            next_var: 0,
        }
    }

    fn generalize_pair(&mut self, a: &WrappingI32Expr, b: &WrappingI32Expr) -> WrappingI32Expr {
        let key = (a.clone(), b.clone());
        let id = *self.phi.entry(key).or_insert_with(|| {
            let v = self.next_var;
            self.next_var += 1;
            v
        });
        WrappingI32Expr::Var(id)
    }

    fn lgg(&mut self, a: &WrappingI32Expr, b: &WrappingI32Expr) -> WrappingI32Expr {
        match (a, b) {
            (WrappingI32Expr::Const(ca), WrappingI32Expr::Const(cb)) if ca == cb => {
                WrappingI32Expr::Const(*ca)
            }
            (
                WrappingI32Expr::BinOp {
                    op: oa,
                    lhs: la,
                    rhs: ra,
                },
                WrappingI32Expr::BinOp {
                    op: ob,
                    lhs: lb,
                    rhs: rb,
                },
            ) if oa == ob => {
                let gl = self.lgg(la, lb);
                let gr = self.lgg(ra, rb);
                WrappingI32Expr::bin(*oa, gl, gr)
            }
            (WrappingI32Expr::UnaryEqz(xa), WrappingI32Expr::UnaryEqz(xb)) => {
                let gx = self.lgg(xa, xb);
                WrappingI32Expr::i32_eqz(gx)
            }
            // Any diverging nodes OR variable leaves become consistently bound parameters!
            _ => self.generalize_pair(a, b),
        }
    }
}

/// Computes Plotkin's least-general generalization (anti-unifier) of `a` and `b`.
pub fn anti_unify_exprs(a: &WrappingI32Expr, b: &WrappingI32Expr) -> AntiUnificationResult {
    let mut st = AntiUnifyState::new();
    let pattern = st.lgg(a, b);
    let binders: Vec<u32> = (0..st.next_var).collect();
    let mut subst_a = BTreeMap::new();
    let mut subst_b = BTreeMap::new();
    for ((ea, eb), var_id) in st.phi {
        subst_a.insert(var_id, ea);
        subst_b.insert(var_id, eb);
    }
    AntiUnificationResult {
        pattern,
        binders,
        subst_a,
        subst_b,
    }
}

// ============================================================================
// Part 1B: Corpus Motif Mining & Conservative `DefConst` Compression
// ============================================================================

/// Configuration for `DefConst` anti-unification & proof-corpus compression.
#[derive(Debug, Clone)]
pub struct DefConstInventionConfig {
    pub min_pattern_nodes: usize,
    pub max_pattern_arity: usize,
    pub min_non_var_nodes: usize,
    pub min_theorem_support: usize,
    pub min_occurrences: usize,
    pub max_invented_defs: usize,
    pub max_subterms_per_bucket: usize,
}

impl Default for DefConstInventionConfig {
    fn default() -> Self {
        Self {
            min_pattern_nodes: 7,
            max_pattern_arity: 2,
            min_non_var_nodes: 5,
            min_theorem_support: 2,
            min_occurrences: 3,
            max_invented_defs: 6,
            max_subterms_per_bucket: 64,
        }
    }
}

/// A recurring motif discovered via anti-unification over an admitted `WASM_STEP` corpus.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DiscoveredDefConstCandidate {
    pub suggested_name: String,
    pub binders: Vec<u32>,
    pub pattern: WrappingI32Expr,
    pub simplified: WrappingI32Expr,
    pub canonical_rhs_hash: Hash,
    pub occurrence_count: usize,
    pub theorem_support: usize,
    pub estimated_net_bytes_saved: i64,
}

/// One target equality theorem in a `WASM_STEP` corpus.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CorpusTheoremGoal {
    pub label: String,
    pub binders: Vec<u32>,
    pub lhs: WrappingI32Expr,
    pub rhs: WrappingI32Expr,
}

/// Before-vs-after proof compression summary for one corpus theorem.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CorpusTheoremCompressionRow {
    pub label: String,
    pub thm_hash: Hash,
    pub before_holb_bytes: usize,
    pub after_holb_bytes: usize,
    pub before_proof_ops: usize,
    pub after_proof_ops: usize,
    pub used_def_consts: Vec<u32>,
    pub def_const_fold_count: usize,
}

/// Complete report from `WASM_STEP` `DefConst` anti-unification + proof compression.
#[derive(Debug, Clone)]
pub struct WasmStepInventionReport {
    pub scanned_corpus_theorems: usize,
    pub candidates_discovered: Vec<DiscoveredDefConstCandidate>,
    pub invented_defs: Vec<DefConstAbstraction>,
    pub dedup_check_reused_existing: bool,
    pub corpus_rows: Vec<CorpusTheoremCompressionRow>,
    pub before_corpus_holb_bytes: usize,
    pub after_corpus_holb_bytes: usize,
    pub def_overhead_holb_bytes: usize,
    pub after_net_holb_bytes: usize,
    pub before_corpus_proof_ops: usize,
    pub after_corpus_proof_ops: usize,
    pub def_overhead_proof_ops: usize,
    pub after_net_proof_ops: usize,
}

/// Perf report comparing clean-slate disk `Core::replay` latency and `.holb` sizes
/// BEFORE vs AFTER `DefConst` abstraction across `runs >= 5`.
#[derive(Debug, Clone)]
pub struct DefConstPerfReport {
    pub runs: usize,
    pub invention: WasmStepInventionReport,
    pub before_replay_samples_ms: Vec<f64>,
    pub after_replay_samples_ms: Vec<f64>,
    pub before_replay_median_ms: f64,
    pub before_replay_min_ms: f64,
    pub before_replay_max_ms: f64,
    pub after_replay_median_ms: f64,
    pub after_replay_min_ms: f64,
    pub after_replay_max_ms: f64,
}

fn non_var_node_count(expr: &WrappingI32Expr) -> usize {
    match expr {
        WrappingI32Expr::Var(_) => 0,
        WrappingI32Expr::Const(_) => 1,
        WrappingI32Expr::BinOp { lhs, rhs, .. } => {
            1 + non_var_node_count(lhs) + non_var_node_count(rhs)
        }
        WrappingI32Expr::UnaryEqz(a) => 1 + non_var_node_count(a),
    }
}

fn root_bucket_key(expr: &WrappingI32Expr) -> Option<u8> {
    match expr {
        WrappingI32Expr::BinOp { op, .. } => Some(op.to_tag()),
        WrappingI32Expr::UnaryEqz(_) => Some(SymbolicAluOp::I32Eqz.to_tag()),
        WrappingI32Expr::Var(_) | WrappingI32Expr::Const(_) => None,
    }
}

fn collect_subterms(expr: &WrappingI32Expr, min_nodes: usize, out: &mut Vec<WrappingI32Expr>) {
    if expr.node_count() < min_nodes {
        return;
    }
    out.push(expr.clone());
    match expr {
        WrappingI32Expr::BinOp { lhs, rhs, .. } => {
            collect_subterms(lhs, min_nodes, out);
            collect_subterms(rhs, min_nodes, out);
        }
        WrappingI32Expr::UnaryEqz(a) => collect_subterms(a, min_nodes, out),
        WrappingI32Expr::Var(_) | WrappingI32Expr::Const(_) => {}
    }
}

/// Counts non-overlapping top-down matches of `pattern` inside `expr` and returns
/// `(match_count, rewritten_expr_with_pattern_folded_to_simplified)`.
fn fold_non_overlapping_matches(
    expr: &WrappingI32Expr,
    pattern: &WrappingI32Expr,
    simplified: &WrappingI32Expr,
    binders: &[u32],
) -> (usize, WrappingI32Expr) {
    let mut env = BTreeMap::new();
    if match_expr_pattern(pattern, expr, &mut env) && binders.iter().all(|b| env.contains_key(b)) {
        // Also fold nested occurrences inside matched arguments!
        let mut inner_count = 0usize;
        let mut folded_env = BTreeMap::new();
        for (k, v) in env {
            let (c, fv) = fold_non_overlapping_matches(&v, pattern, simplified, binders);
            inner_count += c;
            folded_env.insert(k, fv);
        }
        return (1 + inner_count, simplified.substitute(&folded_env));
    }
    match expr {
        WrappingI32Expr::BinOp { op, lhs, rhs } => {
            let (cl, nl) = fold_non_overlapping_matches(lhs, pattern, simplified, binders);
            let (cr, nr) = fold_non_overlapping_matches(rhs, pattern, simplified, binders);
            (cl + cr, WrappingI32Expr::bin(*op, nl, nr))
        }
        WrappingI32Expr::UnaryEqz(a) => {
            let (ca, na) = fold_non_overlapping_matches(a, pattern, simplified, binders);
            (ca, WrappingI32Expr::i32_eqz(na))
        }
        WrappingI32Expr::Var(_) | WrappingI32Expr::Const(_) => (0, expr.clone()),
    }
}

fn count_corpus_matches(
    exprs: &[WrappingI32Expr],
    pattern: &WrappingI32Expr,
    simplified: &WrappingI32Expr,
    binders: &[u32],
) -> (usize, usize) {
    let mut occ = 0usize;
    let mut support = 0usize;
    for e in exprs {
        let (c, _) = fold_non_overlapping_matches(e, pattern, simplified, binders);
        if c > 0 {
            occ += c;
            support += 1;
        }
    }
    (occ, support)
}

/// Scans an admitted `WASM_STEP` theorem corpus (decoded from `Core`), anti-unifies
/// recurring composite subterms into closed lambda abstractions, and returns ranked,
/// non-redundant `DefConst` candidates that strictly simplify and compress the corpus.
pub fn discover_def_const_candidates(
    corpus: &[AdmittedWasmStepTheorem],
    config: &DefConstInventionConfig,
) -> Result<Vec<DiscoveredDefConstCandidate>, String> {
    // 1. Collect unique subterms per root operator bucket with theorem support counts.
    let mut buckets: BTreeMap<u8, BTreeMap<WrappingI32Expr, BTreeSet<usize>>> = BTreeMap::new();
    for (thm_idx, thm) in corpus.iter().enumerate() {
        let mut subs = Vec::new();
        collect_subterms(&thm.lhs, config.min_pattern_nodes, &mut subs);
        for sub in subs {
            if let Some(tag) = root_bucket_key(&sub) {
                buckets
                    .entry(tag)
                    .or_default()
                    .entry(sub)
                    .or_default()
                    .insert(thm_idx);
            }
        }
    }

    // 2. Anti-unify subterm pairs inside each bucket and deduplicate by canonical RHS hash.
    let mut candidate_map: BTreeMap<Hash, (Vec<u32>, WrappingI32Expr, WrappingI32Expr)> =
        BTreeMap::new();
    let mut arena = HolArena::new();

    for (_tag, sub_map) in buckets {
        let mut entries: Vec<(WrappingI32Expr, usize)> = sub_map
            .into_iter()
            .map(|(e, set)| (e, set.len()))
            .collect();
        entries.sort_by(|a, b| {
            b.1.cmp(&a.1)
                .then_with(|| b.0.node_count().cmp(&a.0.node_count()))
                .then_with(|| a.0.cmp(&b.0))
        });
        entries.truncate(config.max_subterms_per_bucket);

        for i in 0..entries.len() {
            for j in i..entries.len() {
                if i == j && entries[i].1 < config.min_theorem_support {
                    continue;
                }
                let au = anti_unify_exprs(&entries[i].0, &entries[j].0);
                if au.binders.is_empty() || au.binders.len() > config.max_pattern_arity {
                    continue;
                }
                if au.pattern.node_count() < config.min_pattern_nodes {
                    continue;
                }
                if non_var_node_count(&au.pattern) < config.min_non_var_nodes {
                    continue;
                }
                let simplified = simplify_wrapping_i32_foundational(&au.pattern);
                if simplified.node_count() >= au.pattern.node_count() {
                    continue;
                }
                let Ok(rhs_lam) = au.pattern.to_closed_hol_lambda(&mut arena, &au.binders) else {
                    continue;
                };
                if arena.terms.has_fvar(rhs_lam) {
                    continue;
                }
                let Ok(canon_hash) = canonical_def_rhs_hash(&arena, rhs_lam) else {
                    continue;
                };
                candidate_map
                    .entry(canon_hash)
                    .or_insert((au.binders, au.pattern, simplified));
            }
        }
    }

    // 3. Greedy residual selection: score candidates on remaining unfolded corpus expressions
    //    so sub-motifs of an already-selected composite motif are not redundantly invented.
    let mut residual_exprs: Vec<WrappingI32Expr> = corpus.iter().map(|t| t.lhs.clone()).collect();
    let mut remaining: Vec<(Hash, Vec<u32>, WrappingI32Expr, WrappingI32Expr)> = candidate_map
        .into_iter()
        .map(|(h, (b, p, s))| (h, b, p, s))
        .collect();

    let mut selected: Vec<DiscoveredDefConstCandidate> = Vec::new();
    while selected.len() < config.max_invented_defs && !remaining.is_empty() {
        let mut best_idx: Option<usize> = None;
        let mut best_key: Option<(i64, usize, usize, usize, Hash)> = None;
        let mut best_stats = (0usize, 0usize, 0i64);

        for (idx, (canon_hash, binders, pattern, simplified)) in remaining.iter().enumerate() {
            let (occ, support) =
                count_corpus_matches(&residual_exprs, pattern, simplified, binders);
            if support < config.min_theorem_support || occ < config.min_occurrences {
                continue;
            }
            let node_reduction = pattern.node_count().saturating_sub(simplified.node_count());
            // Empirical byte model: ~32 bytes saved per eliminated AST node per occurrence,
            // minus ~420 bytes one-time overhead for DefConst + fold_thm + simp_thm.
            let est_saved =
                (occ as i64) * (node_reduction as i64) * 32 - (420 + (pattern.node_count() as i64) * 16);
            if est_saved <= 0 {
                continue;
            }
            let key = (est_saved, occ, support, pattern.node_count(), *canon_hash);
            let better = match best_key {
                None => true,
                Some(prev) => {
                    (key.0, key.1, key.2, key.3) > (prev.0, prev.1, prev.2, prev.3)
                        || ((key.0, key.1, key.2, key.3) == (prev.0, prev.1, prev.2, prev.3)
                            && key.4 < prev.4)
                }
            };
            if better {
                best_key = Some(key);
                best_idx = Some(idx);
                best_stats = (occ, support, est_saved);
            }
        }

        let Some(idx) = best_idx else {
            break;
        };
        let (canon_hash, binders, pattern, simplified) = remaining.remove(idx);
        let (occ, support, est_saved) = best_stats;

        // Fold this motif out of residual corpus expressions before picking the next motif.
        for e in &mut residual_exprs {
            let (_, folded) = fold_non_overlapping_matches(e, &pattern, &simplified, &binders);
            *e = folded;
        }

        let name = format!("invented_w32_abs_{}_arity{}", selected.len() + 1, binders.len());
        selected.push(DiscoveredDefConstCandidate {
            suggested_name: name,
            binders,
            pattern,
            simplified,
            canonical_rhs_hash: canon_hash,
            occurrence_count: occ,
            theorem_support: support,
            estimated_net_bytes_saved: est_saved,
        });
    }

    Ok(selected)
}

/// Builds the PR-28 target `WASM_STEP` benchmark corpus (14 distinct closed-lambda
/// wrapping-`i32` theorems containing 3 recurring non-seed composite motifs across
/// varied 1-variable and 2-variable expressions).
pub fn pr28_wasm_step_benchmark_corpus() -> Vec<CorpusTheoremGoal> {
    // Recurring composite motif 1 (unary identity, 18 nodes, not in PR-19 seed rules)
    let motif_a = |u: WrappingI32Expr| {
        WrappingI32Expr::i32_shr_u(
            WrappingI32Expr::i32_shl(
                WrappingI32Expr::i32_mul(
                    WrappingI32Expr::i32_add(
                        u.clone(),
                        WrappingI32Expr::i32_sub(u.clone(), u.clone()),
                    ),
                    WrappingI32Expr::i32_eqz(WrappingI32Expr::i32_ne(u.clone(), u.clone())),
                ),
                WrappingI32Expr::i32_xor(u.clone(), u.clone()),
            ),
            WrappingI32Expr::i32_lt_u(u.clone(), u),
        )
    };
    // Recurring composite motif 2 (binary projection, 22 nodes, not in PR-19 seed rules)
    let motif_b = |u: WrappingI32Expr, v: WrappingI32Expr| {
        WrappingI32Expr::i32_and(
            WrappingI32Expr::i32_shr_u(
                WrappingI32Expr::i32_shl(
                    WrappingI32Expr::i32_mul(
                        WrappingI32Expr::i32_add(
                            u.clone(),
                            WrappingI32Expr::i32_sub(v.clone(), v.clone()),
                        ),
                        WrappingI32Expr::i32_ge_u(v.clone(), v.clone()),
                    ),
                    WrappingI32Expr::i32_xor(v.clone(), v.clone()),
                ),
                WrappingI32Expr::i32_ne(v.clone(), v),
            ),
            WrappingI32Expr::i32_or(
                u.clone(),
                WrappingI32Expr::i32_and(u.clone(), u),
            ),
        )
    };
    // Recurring composite motif 3 (unary zero-collapse, 15 nodes, not in PR-19 seed rules)
    let motif_c = |u: WrappingI32Expr| {
        WrappingI32Expr::i32_add(
            WrappingI32Expr::i32_or(
                WrappingI32Expr::i32_sub(u.clone(), u.clone()),
                WrappingI32Expr::i32_xor(u.clone(), u.clone()),
            ),
            WrappingI32Expr::i32_and(
                WrappingI32Expr::i32_ne(u.clone(), u.clone()),
                WrappingI32Expr::i32_lt_u(u.clone(), u),
            ),
        )
    };

    let x = WrappingI32Expr::var(0);
    let y = WrappingI32Expr::var(1);
    let c = WrappingI32Expr::constant;

    vec![
        CorpusTheoremGoal {
            label: "corpus_01_unary_id_x".to_owned(),
            binders: vec![0],
            lhs: motif_a(x.clone()),
            rhs: x.clone(),
        },
        CorpusTheoremGoal {
            label: "corpus_02_unary_id_add1".to_owned(),
            binders: vec![0],
            lhs: motif_a(WrappingI32Expr::i32_add(x.clone(), c(1))),
            rhs: WrappingI32Expr::i32_add(x.clone(), c(1)),
        },
        CorpusTheoremGoal {
            label: "corpus_03_unary_xor3_plus_zero".to_owned(),
            binders: vec![0],
            lhs: WrappingI32Expr::i32_add(
                motif_a(WrappingI32Expr::i32_xor(x.clone(), c(3))),
                motif_c(x.clone()),
            ),
            rhs: WrappingI32Expr::i32_xor(x.clone(), c(3)),
        },
        CorpusTheoremGoal {
            label: "corpus_04_unary_or7_shl_zero".to_owned(),
            binders: vec![0],
            lhs: WrappingI32Expr::i32_shl(
                motif_a(WrappingI32Expr::i32_or(x.clone(), c(7))),
                motif_c(WrappingI32Expr::i32_add(x.clone(), c(2))),
            ),
            rhs: WrappingI32Expr::i32_or(x.clone(), c(7)),
        },
        CorpusTheoremGoal {
            label: "corpus_05_unary_and15_shru_zero".to_owned(),
            binders: vec![0],
            lhs: WrappingI32Expr::i32_shr_u(
                motif_a(WrappingI32Expr::i32_and(x.clone(), c(15))),
                motif_c(WrappingI32Expr::i32_xor(x.clone(), c(5))),
            ),
            rhs: WrappingI32Expr::i32_and(x.clone(), c(15)),
        },
        CorpusTheoremGoal {
            label: "corpus_06_unary_mul3_plus_zero".to_owned(),
            binders: vec![0],
            lhs: WrappingI32Expr::i32_add(
                motif_a(WrappingI32Expr::i32_mul(x.clone(), c(3))),
                motif_c(WrappingI32Expr::i32_or(x.clone(), c(9))),
            ),
            rhs: WrappingI32Expr::i32_mul(x.clone(), c(3)),
        },
        CorpusTheoremGoal {
            label: "corpus_07_unary_nested_id_zero".to_owned(),
            binders: vec![0],
            lhs: motif_a(WrappingI32Expr::i32_add(
                motif_a(x.clone()),
                motif_c(WrappingI32Expr::i32_add(x.clone(), c(4))),
            )),
            rhs: x.clone(),
        },
        CorpusTheoremGoal {
            label: "corpus_08_binary_proj_xy".to_owned(),
            binders: vec![0, 1],
            lhs: motif_b(x.clone(), y.clone()),
            rhs: x.clone(),
        },
        CorpusTheoremGoal {
            label: "corpus_09_binary_proj_sum".to_owned(),
            binders: vec![0, 1],
            lhs: motif_b(
                WrappingI32Expr::i32_add(x.clone(), y.clone()),
                WrappingI32Expr::i32_xor(y.clone(), c(1)),
            ),
            rhs: WrappingI32Expr::i32_add(x.clone(), y.clone()),
        },
        CorpusTheoremGoal {
            label: "corpus_10_binary_xor_plus_zero".to_owned(),
            binders: vec![0, 1],
            lhs: WrappingI32Expr::i32_add(
                motif_b(
                    WrappingI32Expr::i32_xor(x.clone(), y.clone()),
                    WrappingI32Expr::i32_add(x.clone(), c(2)),
                ),
                motif_c(y.clone()),
            ),
            rhs: WrappingI32Expr::i32_xor(x.clone(), y.clone()),
        },
        CorpusTheoremGoal {
            label: "corpus_11_binary_or_shl_zero".to_owned(),
            binders: vec![0, 1],
            lhs: WrappingI32Expr::i32_shl(
                motif_b(
                    WrappingI32Expr::i32_or(x.clone(), y.clone()),
                    WrappingI32Expr::i32_add(y.clone(), c(3)),
                ),
                motif_c(x.clone()),
            ),
            rhs: WrappingI32Expr::i32_or(x.clone(), y.clone()),
        },
        CorpusTheoremGoal {
            label: "corpus_12_binary_and_shru_zero".to_owned(),
            binders: vec![0, 1],
            lhs: WrappingI32Expr::i32_shr_u(
                motif_b(
                    WrappingI32Expr::i32_and(x.clone(), y.clone()),
                    WrappingI32Expr::i32_xor(x.clone(), c(7)),
                ),
                motif_c(WrappingI32Expr::i32_add(x.clone(), y.clone())),
            ),
            rhs: WrappingI32Expr::i32_and(x.clone(), y.clone()),
        },
        CorpusTheoremGoal {
            label: "corpus_13_binary_composed_a_b_c".to_owned(),
            binders: vec![0, 1],
            lhs: WrappingI32Expr::i32_add(
                motif_b(motif_a(x.clone()), WrappingI32Expr::i32_add(y.clone(), c(5))),
                motif_c(WrappingI32Expr::i32_xor(y.clone(), c(2))),
            ),
            rhs: x.clone(),
        },
        CorpusTheoremGoal {
            label: "corpus_14_binary_or_composed".to_owned(),
            binders: vec![0, 1],
            lhs: WrappingI32Expr::i32_or(
                motif_a(motif_b(x.clone(), y.clone())),
                motif_b(x.clone(), WrappingI32Expr::i32_add(y.clone(), c(1))),
            ),
            rhs: x,
        },
    ]
}

/// Runs conservative `DefConst` anti-unification + proof-corpus compression against `core`.
///
/// 1. Admits the uncompressed `corpus_goals` into an isolated reference `Core` to measure
///    exact baseline `.holb` bytes and `ProofOp` counts and to expose real kernel ASTs.
/// 2. Scans admitted `WASM_STEP` theorems directly from the reference `Core`'s kernel.
/// 3. Runs Plotkin anti-unification to invent closed `DefConst` abstractions.
/// 4. Validates acyclicity & closedness, admits each `DefConst` + `fold_thm` + `simp_thm`
///    into `core`, and checks canonical RHS deduplication on an alpha-renamed re-proposal.
/// 5. Re-emits and admits all `corpus_goals` into `core` using the invented `DefConst`s,
///    preserving bit-identical `thm_hash`es while strictly shrinking total `.holb` bytes.
pub fn run_wasm_step_def_const_invention(
    core: &mut Core,
    corpus_goals: &[CorpusTheoremGoal],
    config: &DefConstInventionConfig,
) -> Result<WasmStepInventionReport, String> {
    // 1. Build uncompressed baseline corpus in an isolated reference Core.
    let mut ref_core = Core::in_memory();
    admit_prelude(&mut ref_core).map_err(|e| format!("ref_core prelude: {e}"))?;
    admit_rewrite_theory_package(&mut ref_core).map_err(|e| format!("ref_core rewrites: {e}"))?;

    let mut before_artifacts: Vec<CompressedProofArtifact> = Vec::with_capacity(corpus_goals.len());
    let mut before_corpus_holb_bytes = 0usize;
    let mut before_corpus_proof_ops = 0usize;
    for g in corpus_goals {
        let art = prove_expr_uncompressed(&g.binders, &g.lhs, &g.rhs)?;
        let entry = ref_core
            .admit(&art.holb, Relationship::Theorem)
            .map_err(|e| format!("admit uncompressed `{}` failed: {e}", g.label))?;
        if entry.thm_hash != art.expected_thm_hash {
            return Err(format!("uncompressed thm_hash mismatch for `{}`", g.label));
        }
        before_corpus_holb_bytes += art.holb.len();
        before_corpus_proof_ops += art.proof_op_count;
        before_artifacts.push(art);
    }

    // 2. Scan admitted `WASM_STEP` theorems directly out of `ref_core`'s kernel!
    let target_hashes: BTreeSet<Hash> = before_artifacts
        .iter()
        .map(|a| a.expected_thm_hash)
        .collect();
    let scanned_all = scan_admitted_wasm_step_corpus(&ref_core);
    let scanned_corpus: Vec<AdmittedWasmStepTheorem> = scanned_all
        .into_iter()
        .filter(|t| target_hashes.contains(&t.thm_hash))
        .collect();
    if scanned_corpus.len() != corpus_goals.len() {
        return Err(format!(
            "kernel corpus scan decoded {} of {} target theorems",
            scanned_corpus.len(),
            corpus_goals.len()
        ));
    }

    // 3. Anti-unify recurring composite motifs into closed lambda candidates, then
    //    apply exact MDL (Minimum Description Length) filtering in an isolated trial
    //    Core so only abstractions that strictly shrink NET `.holb` bytes (including
    //    their own `DefConst` + `simp_thm` + `fold_thm` bytes!) are admitted!
    let raw_candidates = discover_def_const_candidates(&scanned_corpus, config)?;
    if raw_candidates.is_empty() {
        return Err("anti-unification discovered zero compressible DefConst motifs".to_owned());
    }

    let mut mdl_core = Core::in_memory();
    let mut mdl_registry = DefConstRegistry::default();
    let mut accepted_trial_defs: Vec<DefConstAbstraction> = Vec::new();
    let mut candidates: Vec<DiscoveredDefConstCandidate> = Vec::new();
    let mut cur_net_bytes = before_corpus_holb_bytes;

    for cand in raw_candidates {
        let mut trial_defs = accepted_trial_defs.clone();
        let Ok(trial_abs) = admit_invented_def_const(
            &mut mdl_core,
            &mut mdl_registry,
            cand.suggested_name.clone(),
            &cand.binders,
            &cand.pattern,
            &cand.simplified,
        ) else {
            continue;
        };
        trial_defs.push(trial_abs);

        let mut trial_corpus_bytes = 0usize;
        let mut ok = true;
        for g in corpus_goals {
            match prove_expr_with_def_consts(&g.binders, &g.lhs, &g.rhs, &trial_defs) {
                Ok(art) => trial_corpus_bytes += art.holb.len(),
                Err(_) => {
                    ok = false;
                    break;
                }
            }
        }
        if !ok {
            continue;
        }
        let trial_overhead_bytes: usize = trial_defs
            .iter()
            .map(DefConstAbstraction::overhead_holb_bytes)
            .sum();
        let trial_net_bytes = trial_corpus_bytes + trial_overhead_bytes;
        if trial_net_bytes < cur_net_bytes {
            cur_net_bytes = trial_net_bytes;
            accepted_trial_defs = trial_defs;
            candidates.push(cand);
        }
    }

    if candidates.is_empty() {
        return Err("no anti-unified DefConst candidate achieved strict net .holb byte reduction".to_owned());
    }

    // 4. Validate batch acyclicity & closedness before mutating `core`.
    let mut pre_arena = HolArena::new();
    let mut batch_deps: Vec<(u32, BTreeSet<u32>)> = Vec::with_capacity(candidates.len());
    for (idx, cand) in candidates.iter().enumerate() {
        let preview_id = INVENTED_DEF_CONST_BASE_ID + idx as u32;
        let rhs_lam = cand
            .pattern
            .to_closed_hol_lambda(&mut pre_arena, &cand.binders)
            .map_err(|e| format!("preview lambda failed: {e:?}"))?;
        let (_, refs) = validate_def_const_rhs(&mut pre_arena, preview_id, 0, rhs_lam)
            .map_err(|e| e.to_string())?;
        let direct_refs = collect_referenced_consts(&pre_arena, rhs_lam)
            .map_err(|e| format!("collect refs: {e:?}"))?;
        debug_assert_eq!(refs, direct_refs);
        batch_deps.push((preview_id, refs));
    }
    validate_def_const_batch_acyclic(&batch_deps).map_err(|e| e.to_string())?;

    // 5. Admit each invented DefConst + fold_thm + simp_thm into `core`.
    let mut registry = DefConstRegistry::default();
    let mut invented_defs: Vec<DefConstAbstraction> = Vec::with_capacity(candidates.len());
    for cand in &candidates {
        let abs = admit_invented_def_const(
            core,
            &mut registry,
            cand.suggested_name.clone(),
            &cand.binders,
            &cand.pattern,
            &cand.simplified,
        )
        .map_err(|e| e.to_string())?;
        invented_defs.push(abs);
    }

    // Verify canonical RHS deduplication with an alpha-renamed re-proposal of the first motif!
    let dedup_check_reused_existing = if let Some(first) = invented_defs.first() {
        let renamed_binders: Vec<u32> = first.binders.iter().map(|&b| b + 100).collect();
        let mut rename_env = BTreeMap::new();
        for (&old_b, &new_b) in first.binders.iter().zip(renamed_binders.iter()) {
            rename_env.insert(old_b, WrappingI32Expr::Var(new_b));
        }
        let pat_alpha = first.pattern.substitute(&rename_env);
        let simp_alpha = first.simplified.substitute(&rename_env);
        let dup = admit_invented_def_const(
            core,
            &mut registry,
            format!("{}_alpha_dup", first.name),
            &renamed_binders,
            &pat_alpha,
            &simp_alpha,
        )
        .map_err(|e| e.to_string())?;
        dup.reused_existing && dup.const_id == first.const_id && dup.def_thm_hash == first.def_thm_hash
    } else {
        false
    };

    let def_overhead_holb_bytes: usize = invented_defs
        .iter()
        .map(DefConstAbstraction::overhead_holb_bytes)
        .sum();
    let def_overhead_proof_ops: usize = invented_defs
        .iter()
        .map(DefConstAbstraction::overhead_proof_ops)
        .sum();

    // 6. Re-emit and admit all target corpus proofs using the invented DefConst abstractions.
    let mut corpus_rows = Vec::with_capacity(corpus_goals.len());
    let mut after_corpus_holb_bytes = 0usize;
    let mut after_corpus_proof_ops = 0usize;

    for (g, before_art) in corpus_goals.iter().zip(before_artifacts.iter()) {
        let after_art = prove_expr_with_def_consts(&g.binders, &g.lhs, &g.rhs, &invented_defs)?;
        if after_art.expected_thm_hash != before_art.expected_thm_hash {
            return Err(format!(
                "compressed proof thm_hash diverged for `{}`",
                g.label
            ));
        }
        let entry = if let Some(existing) = core
            .entries_by_thm(&after_art.expected_thm_hash)
            .into_iter()
            .find(|e| e.relationship == Relationship::Theorem)
        {
            existing.clone()
        } else {
            core.admit(&after_art.holb, Relationship::Theorem)
                .map_err(|e| format!("admit compressed `{}` failed: {e}", g.label))?
        };
        if (entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS) != 0 {
            return Err(format!(
                "compressed proof `{}` used forbidden axiom bits 0x{:x}",
                g.label, entry.used_axioms
            ));
        }
        after_corpus_holb_bytes += after_art.holb.len();
        after_corpus_proof_ops += after_art.proof_op_count;
        corpus_rows.push(CorpusTheoremCompressionRow {
            label: g.label.clone(),
            thm_hash: entry.thm_hash,
            before_holb_bytes: before_art.holb.len(),
            after_holb_bytes: after_art.holb.len(),
            before_proof_ops: before_art.proof_op_count,
            after_proof_ops: after_art.proof_op_count,
            used_def_consts: after_art.used_def_consts,
            def_const_fold_count: after_art.def_const_fold_count,
        });
    }

    let after_net_holb_bytes = after_corpus_holb_bytes + def_overhead_holb_bytes;
    let after_net_proof_ops = after_corpus_proof_ops + def_overhead_proof_ops;

    Ok(WasmStepInventionReport {
        scanned_corpus_theorems: scanned_corpus.len(),
        candidates_discovered: candidates,
        invented_defs,
        dedup_check_reused_existing,
        corpus_rows,
        before_corpus_holb_bytes,
        after_corpus_holb_bytes,
        def_overhead_holb_bytes,
        after_net_holb_bytes,
        before_corpus_proof_ops,
        after_corpus_proof_ops,
        def_overhead_proof_ops,
        after_net_proof_ops,
    })
}

fn median_of(samples: &[f64]) -> f64 {
    let mut s = samples.to_vec();
    s.sort_by(|a, b| a.total_cmp(b));
    s[s.len() / 2]
}

/// Benchmarks BEFORE vs AFTER `DefConst` invention across two fresh disk CAS stores,
/// measuring corpus-only & net `.holb` bytes (including definition + lemma overhead),
/// `ProofOp` counts, and clean-slate disk `Core::replay` ms over `runs >= 5`.
pub fn benchmark_pr28_corpus_compression(
    temp_root: &Path,
    corpus_goals: &[CorpusTheoremGoal],
    config: &DefConstInventionConfig,
    runs: usize,
) -> Result<DefConstPerfReport, String> {
    let runs = runs.max(5);
    let before_dir = temp_root.join("cas_before_defconst");
    let after_dir = temp_root.join("cas_after_defconst");
    if before_dir.exists() {
        let _ = fs::remove_dir_all(&before_dir);
    }
    if after_dir.exists() {
        let _ = fs::remove_dir_all(&after_dir);
    }

    // 1. Populate BEFORE disk CAS store (prelude + rewrites + uncompressed corpus).
    {
        let mut before_core = Core::open(&before_dir)
            .map_err(|e| format!("open before cas: {e}"))?;
        admit_prelude(&mut before_core).map_err(|e| format!("before prelude: {e}"))?;
        admit_rewrite_theory_package(&mut before_core)
            .map_err(|e| format!("before rewrites: {e}"))?;
        for g in corpus_goals {
            let art = prove_expr_uncompressed(&g.binders, &g.lhs, &g.rhs)?;
            before_core
                .admit(&art.holb, Relationship::Theorem)
                .map_err(|e| format!("before admit `{}`: {e}", g.label))?;
        }
    }

    // 2. Populate AFTER disk CAS store (prelude + rewrites + invented DefConsts + compressed corpus).
    let invention = {
        let mut after_core = Core::open(&after_dir)
            .map_err(|e| format!("open after cas: {e}"))?;
        admit_prelude(&mut after_core).map_err(|e| format!("after prelude: {e}"))?;
        admit_rewrite_theory_package(&mut after_core)
            .map_err(|e| format!("after rewrites: {e}"))?;
        run_wasm_step_def_const_invention(&mut after_core, corpus_goals, config)?
    };

    if invention.after_corpus_holb_bytes >= invention.before_corpus_holb_bytes {
        return Err(format!(
            "FAIL GATE: corpus .holb bytes did not strictly decrease ({} >= {})",
            invention.after_corpus_holb_bytes, invention.before_corpus_holb_bytes
        ));
    }
    if invention.after_net_holb_bytes >= invention.before_corpus_holb_bytes {
        return Err(format!(
            "FAIL GATE: net .holb bytes (including DefConst + lemma overhead) did not strictly decrease ({} >= {})",
            invention.after_net_holb_bytes, invention.before_corpus_holb_bytes
        ));
    }

    // Warmup replay on both stores to stabilize OS page cache, then measure `runs` replays.
    let _ = Core::replay(&before_dir).map_err(|e| format!("warmup before replay: {e}"))?;
    let _ = Core::replay(&after_dir).map_err(|e| format!("warmup after replay: {e}"))?;

    let mut before_samples = Vec::with_capacity(runs);
    let mut after_samples = Vec::with_capacity(runs);
    for _ in 0..runs {
        let t0 = Instant::now();
        let rb = Core::replay(&before_dir).map_err(|e| format!("before replay: {e}"))?;
        before_samples.push(t0.elapsed().as_secs_f64() * 1_000.0);

        let t1 = Instant::now();
        let ra = Core::replay(&after_dir).map_err(|e| format!("after replay: {e}"))?;
        after_samples.push(t1.elapsed().as_secs_f64() * 1_000.0);

        // Sanity-check every target theorem hash is present in both replayed stores!
        for row in &invention.corpus_rows {
            if rb.by_thm(&row.thm_hash).is_none() || ra.by_thm(&row.thm_hash).is_none() {
                return Err(format!(
                    "replayed store missing target theorem `{}`",
                    row.label
                ));
            }
        }
    }

    let before_min = before_samples
        .iter()
        .copied()
        .fold(f64::INFINITY, f64::min);
    let before_max = before_samples
        .iter()
        .copied()
        .fold(f64::NEG_INFINITY, f64::max);
    let after_min = after_samples
        .iter()
        .copied()
        .fold(f64::INFINITY, f64::min);
    let after_max = after_samples
        .iter()
        .copied()
        .fold(f64::NEG_INFINITY, f64::max);

    Ok(DefConstPerfReport {
        runs,
        invention,
        before_replay_median_ms: median_of(&before_samples),
        before_replay_min_ms: before_min,
        before_replay_max_ms: before_max,
        after_replay_median_ms: median_of(&after_samples),
        after_replay_min_ms: after_min,
        after_replay_max_ms: after_max,
        before_replay_samples_ms: before_samples,
        after_replay_samples_ms: after_samples,
    })
}

// ============================================================================
// Part 2: Witnessed `DefType` Representation & Homomorphism Discovery (`Seats`)
// ============================================================================

/// Candidate `Seats` state encoding explored during representation discovery.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SeatsRepCandidateKind {
    /// Lossy 1-bit summary (`any_free: Bool`).
    LossyOneBitAnyFree,
    /// Lossy 2-bit summary collapsing seats `{0,1}` and `{2,3}` via bitwise OR.
    LossyTwoBitSeatCollapse,
    /// Lossy 3-bit summary dropping seat 3.
    LossyThreeBitDropSeat3,
    /// Lossless inverted-availability mask + cached `any_free` sufficient statistic
    /// (`Pair<Bit4, Bool>` witnessed `DefType` `RepFreeMask`).
    RepFreeMaskWithAnyFreeStat,
}

impl SeatsRepCandidateKind {
    pub const ALL_CANDIDATES: [Self; 4] = [
        Self::LossyOneBitAnyFree,
        Self::LossyTwoBitSeatCollapse,
        Self::LossyThreeBitDropSeat3,
        Self::RepFreeMaskWithAnyFreeStat,
    ];

    pub const fn name(self) -> &'static str {
        match self {
            Self::LossyOneBitAnyFree => "lossy_1bit_any_free",
            Self::LossyTwoBitSeatCollapse => "lossy_2bit_seat_collapse_01_23",
            Self::LossyThreeBitDropSeat3 => "lossy_3bit_drop_seat3",
            Self::RepFreeMaskWithAnyFreeStat => "RepFreeMask(Pair<Bit4, Bool>: free_bits + any_free)",
        }
    }

    /// Evaluates the candidate state encoding on a 4-bit `taken` `Seats` mask (`0..16`).
    pub const fn encode_mask(self, mask: u8) -> u8 {
        let m = mask & 0x0F;
        match self {
            Self::LossyOneBitAnyFree => {
                if ((!m) & 0x0F) != 0 {
                    1
                } else {
                    0
                }
            }
            Self::LossyTwoBitSeatCollapse => {
                let lo = if (m & 0b0011) != 0 { 1 } else { 0 };
                let hi = if (m & 0b1100) != 0 { 2 } else { 0 };
                lo | hi
            }
            Self::LossyThreeBitDropSeat3 => m & 0b0111,
            Self::RepFreeMaskWithAnyFreeStat => {
                let free = (!m) & 0x0F;
                let any_free = if free != 0 { 0x10 } else { 0 };
                free | any_free
            }
        }
    }
}

fn format_reply(tag: u8) -> &'static str {
    match tag {
        0 => "BOOKED",
        1 => "BUSY",
        _ => "RELEASED",
    }
}

/// Checks whether a candidate `Seats` state encoding is a valid sufficient statistic
/// (bisimulation / observation-preserving representation) over all 16 masks × 8 events.
///
/// Rejects any lossy encoding with a concrete counterexample `(mask_a, mask_b, event, obs_a, obs_b)`.
pub fn check_seats_representation_candidate(
    kind: SeatsRepCandidateKind,
) -> Result<(), InventionRejection> {
    for ma in 0..16u8 {
        for mb in (ma + 1)..16u8 {
            if kind.encode_mask(ma) != kind.encode_mask(mb) {
                continue;
            }
            for is_rel in [false, true] {
                for seat in 0..4u8 {
                    let (na, rep_a, free_a) = seats_spec_step_rust(ma, is_rel, seat);
                    let (nb, rep_b, free_b) = seats_spec_step_rust(mb, is_rel, seat);
                    if rep_a != rep_b
                        || free_a != free_b
                        || kind.encode_mask(na) != kind.encode_mask(nb)
                    {
                        let ev_name = if is_rel {
                            format!("Release(Seat{seat})")
                        } else {
                            format!("Reserve(Seat{seat})")
                        };
                        return Err(InventionRejection::LossyRepresentation {
                            name: kind.name().to_owned(),
                            mask_a: ma,
                            mask_b: mb,
                            distinguishing_event: ev_name,
                            obs_a: format!("({}, free=0b{free_a:04b})", format_reply(rep_a)),
                            obs_b: format!("({}, free=0b{free_b:04b})", format_reply(rep_b)),
                        });
                    }
                }
            }
        }
    }
    Ok(())
}

/// Complete report from witnessed `DefType` representation discovery over `Seats`.
#[derive(Debug, Clone)]
pub struct SeatsRepresentationInventionReport {
    pub evaluated_candidates: usize,
    pub rejected_lossy_candidates: Vec<InventionRejection>,
    pub accepted_candidate: SeatsRepCandidateKind,
    pub ty_id: u32,
    pub abs_id: u32,
    pub rep_id: u32,
    pub hashes: SeatsFreeMaskInventionHashes,
    pub union_used_axioms: u32,
}

/// Runs representation discovery over `Seats`:
/// 1. Evaluates all candidate encodings (`LossyOneBitAnyFree`, `LossyTwoBitSeatCollapse`,
///    `LossyThreeBitDropSeat3`, and `RepFreeMaskWithAnyFreeStat`).
/// 2. Rejects every lossy candidate with a concrete counterexample.
/// 3. Admits & audits the certified witnessed `DefType` `RepFreeMask` + nonemptiness
///    witness + 128-case homomorphism + arbitrary-trace observation preservation +
///    bidirectional live migration (`RepBitset <-> RepFreeMask`) + HOL-W lossy
///    impossibility theorems into `core`.
pub fn discover_and_admit_seats_representation(
    core: &mut Core,
) -> Result<SeatsRepresentationInventionReport, String> {
    let mut rejected = Vec::new();
    let mut surviving = Vec::new();

    for cand in SeatsRepCandidateKind::ALL_CANDIDATES {
        match check_seats_representation_candidate(cand) {
            Ok(()) => surviving.push(cand),
            Err(rej) => rejected.push(rej),
        }
    }

    let accepted = surviving
        .into_iter()
        .find(|c| *c == SeatsRepCandidateKind::RepFreeMaskWithAnyFreeStat)
        .ok_or_else(|| "no valid lossless Seats representation candidate survived".to_owned())?;

    let hashes = admit_seats_free_mask_invention(core)
        .map_err(|e| format!("admit_seats_free_mask_invention failed: {e}"))?;
    let union_used_axioms = audit_seats_free_mask_invention(core, &hashes)?;

    Ok(SeatsRepresentationInventionReport {
        evaluated_candidates: SeatsRepCandidateKind::ALL_CANDIDATES.len(),
        rejected_lossy_candidates: rejected,
        accepted_candidate: accepted,
        ty_id: TY_REP_FREE_MASK,
        abs_id: C_ABS_REP_FREE_MASK,
        rep_id: C_REP_REP_FREE_MASK,
        hashes,
        union_used_axioms,
    })
}

/// Combined report from running full PR-28 definition invention (`WASM_STEP` `DefConst`
/// compression + `Seats` witnessed `DefType` representation discovery) in one CAS store.
#[derive(Debug, Clone)]
pub struct FullInventionReport {
    pub wasm_step: WasmStepInventionReport,
    pub seats: SeatsRepresentationInventionReport,
}

/// Runs the complete PR-28 definition invention pipeline (both `WASM_STEP` `DefConst`
/// anti-unification + compression and `Seats` witnessed `DefType` representation +
/// homomorphism + bidirectional migration) into `core`.
pub fn run_full_definition_invention(
    core: &mut Core,
    config: &DefConstInventionConfig,
) -> Result<FullInventionReport, String> {
    admit_prelude(core).map_err(|e| format!("admit_prelude: {e}"))?;
    admit_rewrite_theory_package(core)
        .map_err(|e| format!("admit_rewrite_theory_package: {e}"))?;

    let corpus_goals = pr28_wasm_step_benchmark_corpus();
    let wasm_step = run_wasm_step_def_const_invention(core, &corpus_goals, config)?;
    let seats = discover_and_admit_seats_representation(core)?;

    Ok(FullInventionReport { wasm_step, seats })
}
