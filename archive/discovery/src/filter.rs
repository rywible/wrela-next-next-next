//! Empirical filtering, alpha/symmetry/reflexive deduplication, read-only
//! `&Core` theorem subsumption checks, and deterministic novelty ranking.

use std::cmp::Reverse;
use std::collections::{BTreeMap, HashSet};

use archive_provers::WrappingI32Expr;
use holw_core::core::Core;
use holw_core::hol::{HolArena, HolError};
use holw_core::holb::hash_thm_concl;
use holw_core::sha256::Hash;

use crate::expr::{expr_cost, CanonicalEquation};
use crate::probes::{
    check_equivalence_probes, compare_output_vectors, Counterexample, ProbeCheck, ProbeSuite,
};
use crate::separating::{
    separating_set_canonical_thm_hash, SeparatingFragmentEvaluation, SeparatingSetSpec,
};
use crate::store::{ConjectureKind, ConjectureRecord};

/// Decision returned by `CandidateFilter` for one candidate statement.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FilterDecision {
    Accepted,
    Falsified(Counterexample),
    Reflexive,
    Duplicate,
    SubsumedByCore(Hash),
    BudgetExhausted,
}

/// Aggregate filtering counters.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct FilterStats {
    pub candidates_evaluated: usize,
    pub candidates_falsified: usize,
    pub reflexive_filtered: usize,
    pub deduplicated: usize,
    pub subsumed_by_core: usize,
    pub fuel_spent: u64,
}

enum PendingPayload {
    Expr {
        kind: ConjectureKind,
        family_tag: String,
        eq: CanonicalEquation,
        canonical_thm_hash: Hash,
        probes_passed: usize,
        op_mask: u16,
        cost_reduction: usize,
        cluster_size: usize,
    },
    SeparatingSet {
        spec: SeparatingSetSpec,
        canonical_thm_hash: Hash,
        probes_passed: usize,
    },
}

/// Read-only empirical filter, deduplicator, and `&Core` subsumption checker.
///
/// Holding `&'a Core` (immutable reference) guarantees via the Rust borrow
/// checker that discovery can NEVER mutate `core/`'s ledger, scores, or blobs.
pub struct CandidateFilter<'a> {
    core: &'a Core,
    suite: &'a ProbeSuite,
    confirm_suite: ProbeSuite,
    max_candidates: usize,
    fuel_budget: u64,
    stats: FilterStats,
    arena: HolArena,
    seen_equations: HashSet<(WrappingI32Expr, WrappingI32Expr)>,
    seen_thm_hashes: HashSet<Hash>,
    pending: Vec<PendingPayload>,
}

impl<'a> CandidateFilter<'a> {
    pub fn new(
        core: &'a Core,
        suite: &'a ProbeSuite,
        max_candidates: usize,
        fuel_budget: u64,
        initial_fuel_spent: u64,
    ) -> Self {
        let confirm_suite = ProbeSuite::new_confirmation(suite.seed(), 64);
        Self {
            core,
            suite,
            confirm_suite,
            max_candidates,
            fuel_budget,
            stats: FilterStats {
                fuel_spent: initial_fuel_spent,
                ..FilterStats::default()
            },
            arena: HolArena::new(),
            seen_equations: HashSet::with_capacity(512),
            seen_thm_hashes: HashSet::with_capacity(512),
            pending: Vec::with_capacity(512),
        }
    }

    pub fn stats(&self) -> FilterStats {
        self.stats
    }

    pub fn has_budget(&self) -> bool {
        self.stats.candidates_evaluated < self.max_candidates
            && self.stats.fuel_spent < self.fuel_budget
    }

    pub fn remaining_candidates(&self) -> usize {
        self.max_candidates
            .saturating_sub(self.stats.candidates_evaluated)
    }

    /// Evaluates a typed expression candidate `lhs = rhs` directly on `ProbeSuite`
    /// with early-exit falsification, then deduplicates and checks `&Core` subsumption.
    pub fn evaluate_expr_candidate(
        &mut self,
        kind: ConjectureKind,
        family_tag: &str,
        lhs: &WrappingI32Expr,
        rhs: &WrappingI32Expr,
        cluster_size: usize,
    ) -> Result<FilterDecision, String> {
        if !self.has_budget() {
            return Ok(FilterDecision::BudgetExhausted);
        }
        self.stats.candidates_evaluated += 1;
        self.stats.fuel_spent = self.stats.fuel_spent.saturating_add(1);

        match check_equivalence_probes(lhs, rhs, self.suite)? {
            ProbeCheck::Falsified(ce) => {
                self.stats.candidates_falsified += 1;
                self.stats.fuel_spent = self
                    .stats
                    .fuel_spent
                    .saturating_add((ce.probe_index as u64) + 1);
                Ok(FilterDecision::Falsified(ce))
            }
            ProbeCheck::Survived { probes_passed } => {
                self.stats.fuel_spent = self
                    .stats
                    .fuel_spent
                    .saturating_add(probes_passed as u64);
                self.accept_surviving_expr(kind, family_tag, lhs, rhs, probes_passed, cluster_size)
            }
        }
    }

    /// Ultra-fast path for evaluating two enumerated expressions whose probe
    /// output vectors are already precomputed.
    #[allow(clippy::too_many_arguments)]
    pub fn evaluate_precomputed_pair(
        &mut self,
        kind: ConjectureKind,
        family_tag: &str,
        lhs: &WrappingI32Expr,
        lhs_out: &[u32],
        rhs: &WrappingI32Expr,
        rhs_out: &[u32],
        cluster_size: usize,
    ) -> Result<FilterDecision, String> {
        if !self.has_budget() {
            return Ok(FilterDecision::BudgetExhausted);
        }
        self.stats.candidates_evaluated += 1;
        self.stats.fuel_spent = self.stats.fuel_spent.saturating_add(1);

        match compare_output_vectors(lhs_out, rhs_out, self.suite) {
            ProbeCheck::Falsified(ce) => {
                self.stats.candidates_falsified += 1;
                Ok(FilterDecision::Falsified(ce))
            }
            ProbeCheck::Survived { probes_passed } => {
                self.accept_surviving_expr(kind, family_tag, lhs, rhs, probes_passed, cluster_size)
            }
        }
    }

    fn accept_surviving_expr(
        &mut self,
        kind: ConjectureKind,
        family_tag: &str,
        lhs: &WrappingI32Expr,
        rhs: &WrappingI32Expr,
        probes_passed: usize,
        cluster_size: usize,
    ) -> Result<FilterDecision, String> {
        let canon = CanonicalEquation::from_pair(lhs, rhs);
        if canon.is_reflexive() {
            self.stats.reflexive_filtered += 1;
            return Ok(FilterDecision::Reflexive);
        }

        let key = (canon.lhs.clone(), canon.rhs.clone());
        if self.seen_equations.contains(&key) {
            self.stats.deduplicated += 1;
            return Ok(FilterDecision::Duplicate);
        }

        // Stage-2 deep confirmation (121 Cartesian boundary pairs + adversarial
        // complement/±1 tuples + extra SplitMix64 vectors) eliminates accidental
        // multi-variable coincidences before hashing or emitting.
        let confirm_passed = match check_equivalence_probes(
            &canon.lhs,
            &canon.rhs,
            &self.confirm_suite,
        )? {
            ProbeCheck::Falsified(ce) => {
                self.stats.candidates_falsified += 1;
                return Ok(FilterDecision::Falsified(ce));
            }
            ProbeCheck::Survived { probes_passed: cp } => cp,
        };

        let (canonical_thm_hash, sub_hashes) =
            equation_thm_hashes_in_arena(&mut self.arena, &canon)
                .map_err(|e| format!("HOL theorem hash reconstruction failed: {e:?}"))?;

        if let Some(&admitted_hash) = sub_hashes
            .iter()
            .find(|h| self.core.kernel().get_thm(h).is_some())
        {
            self.seen_equations.insert(key);
            self.seen_thm_hashes.insert(canonical_thm_hash);
            self.stats.subsumed_by_core += 1;
            return Ok(FilterDecision::SubsumedByCore(admitted_hash));
        }

        if self.seen_thm_hashes.contains(&canonical_thm_hash) {
            self.seen_equations.insert(key);
            self.stats.deduplicated += 1;
            return Ok(FilterDecision::Duplicate);
        }

        self.seen_equations.insert(key);
        self.seen_thm_hashes.insert(canonical_thm_hash);

        let op_mask = canon.op_mask();
        let cost_reduction = expr_cost(&canon.lhs).saturating_sub(expr_cost(&canon.rhs));

        self.pending.push(PendingPayload::Expr {
            kind,
            family_tag: family_tag.to_owned(),
            eq: canon,
            canonical_thm_hash,
            probes_passed: probes_passed + confirm_passed,
            op_mask,
            cost_reduction,
            cluster_size,
        });
        Ok(FilterDecision::Accepted)
    }

    /// Evaluates and records a discovered small-domain separating set, checking
    /// strict minimality and `&Core` subsumption (e.g. `const_u32_sep_0`).
    pub fn accept_separating_set(
        &mut self,
        eval: SeparatingFragmentEvaluation,
    ) -> Result<FilterDecision, String> {
        if !self.has_budget() {
            return Ok(FilterDecision::BudgetExhausted);
        }

        // Charge the main separating-set check + its proper-subset falsifications within remaining budget.
        let remaining = self.remaining_candidates();
        let subset_checks = eval.subset_falsifications.min(remaining.saturating_sub(1));
        self.stats.candidates_evaluated += 1 + subset_checks;
        self.stats.candidates_falsified += subset_checks;
        self.stats.fuel_spent = self
            .stats
            .fuel_spent
            .saturating_add((eval.candidates_tested as u64).max(1));

        if !eval.minimal {
            self.stats.candidates_falsified += 1;
            return Ok(FilterDecision::Falsified(Counterexample {
                probe_index: 0,
                inputs: [0; 4],
                lhs_val: 1,
                rhs_val: 0,
            }));
        }

        let thm_hash = separating_set_canonical_thm_hash(&eval.spec)
            .map_err(|e| format!("separating-set HOL hash reconstruction failed: {e:?}"))?;

        if self.core.kernel().get_thm(&thm_hash).is_some() {
            self.seen_thm_hashes.insert(thm_hash);
            self.stats.subsumed_by_core += 1;
            return Ok(FilterDecision::SubsumedByCore(thm_hash));
        }

        if !self.seen_thm_hashes.insert(thm_hash) {
            self.stats.deduplicated += 1;
            return Ok(FilterDecision::Duplicate);
        }

        let probes_passed = eval.spec.function_count;
        self.pending.push(PendingPayload::SeparatingSet {
            spec: eval.spec,
            canonical_thm_hash: thm_hash,
            probes_passed,
        });
        Ok(FilterDecision::Accepted)
    }

    /// Finalizes deterministic novelty scores (including MAP-Elites niche rarity)
    /// and returns the total-ordered ranked conjecture queue alongside stats.
    pub fn finalize_ranked(self, max_emitted: usize) -> (Vec<ConjectureRecord>, FilterStats) {
        let mut niche_counts: BTreeMap<(ConjectureKind, u16), usize> = BTreeMap::new();
        for item in &self.pending {
            let niche = match item {
                PendingPayload::Expr { kind, op_mask, .. } => (*kind, *op_mask),
                PendingPayload::SeparatingSet { .. } => (ConjectureKind::SeparatingSet, 0),
            };
            *niche_counts.entry(niche).or_insert(0) += 1;
        }

        let mut records = Vec::with_capacity(self.pending.len());
        for item in self.pending {
            match item {
                PendingPayload::Expr {
                    kind,
                    family_tag,
                    eq,
                    canonical_thm_hash,
                    probes_passed,
                    op_mask,
                    cost_reduction,
                    cluster_size,
                } => {
                    let desc_len = eq.description_length();
                    let niche_count = niche_counts
                        .get(&(kind, op_mask))
                        .copied()
                        .unwrap_or(1)
                        .max(1);
                    let distinct_ops = op_mask.count_ones() as usize;
                    let arity = eq.binders.len();

                    // Deterministic integer novelty score in 1..=10_000:
                    // strongly rewards concise, high-generality, cross-operator laws
                    // and rare MAP-Elites niches while penalizing syntactic bloat.
                    let op_div_score = (distinct_ops.min(3) * 550) as u32;
                    let arity_score = (arity.min(3) * 750) as u32;
                    let concise_score = (5_400usize / (1 + desc_len)) as u32;
                    let compress_score = (cost_reduction.min(6) * 120) as u32;
                    let cluster_score = (cluster_size.saturating_sub(1).min(6) * 70) as u32;
                    let niche_score = (850usize / niche_count) as u32;
                    let bloat_penalty = (desc_len.saturating_sub(10) * 220) as u32;
                    let family_bonus: u32 = match kind {
                        ConjectureKind::Invariant => 550,
                        ConjectureKind::AlgebraicIdentity => 450,
                        ConjectureKind::CanonicalForm => 250,
                        ConjectureKind::SeparatingSet => 500,
                    };
                    let raw_score = op_div_score
                        + arity_score
                        + concise_score
                        + compress_score
                        + cluster_score
                        + niche_score
                        + family_bonus;
                    let novelty_score = raw_score.saturating_sub(bloat_penalty).clamp(1, 10_000);

                    records.push(ConjectureRecord::new_expr(
                        kind,
                        family_tag,
                        eq.binders,
                        eq.lhs,
                        eq.rhs,
                        canonical_thm_hash,
                        probes_passed,
                        novelty_score,
                        desc_len,
                    ));
                }
                PendingPayload::SeparatingSet {
                    spec,
                    canonical_thm_hash,
                    probes_passed,
                } => {
                    let desc_len = 2 + spec.probes.len();
                    let compression_ratio = if spec.probes.is_empty() {
                        1
                    } else {
                        (spec.domain_size * 100) / spec.probes.len()
                    };
                    let fn_bonus = ((spec.function_count.min(2048) as u32) * 3) / 4;
                    let ratio_bonus = (compression_ratio.min(800) as u32) * 3;
                    let novelty_score = (4_200 + ratio_bonus + fn_bonus).clamp(1, 10_000);
                    records.push(ConjectureRecord::new_separating_set(
                        spec,
                        canonical_thm_hash,
                        probes_passed,
                        novelty_score,
                        desc_len,
                    ));
                }
            }
        }

        // Strict deterministic total order: highest novelty first, then shortest description,
        // then family kind, then canonical HOL theorem hash, then conjecture_id.
        records.sort_by(|a, b| {
            Reverse(a.novelty_score)
                .cmp(&Reverse(b.novelty_score))
                .then_with(|| a.description_length.cmp(&b.description_length))
                .then_with(|| a.kind.cmp(&b.kind))
                .then_with(|| a.canonical_thm_hash.cmp(&b.canonical_thm_hash))
                .then_with(|| a.conjecture_id.cmp(&b.conjecture_id))
        });

        if max_emitted > 0 && records.len() > max_emitted {
            records.truncate(max_emitted);
        }

        (records, self.stats)
    }
}

/// Fast arena-reusing computation of canonical HOL-W `thm_hash` and equivalent
/// subsumption hashes (forward/reversed closed-lambda, swapped 2-arg binders,
/// and open-FVar equalities). Bit-identical to `expected_symbolic_rewrite_thm_hash`.
fn equation_thm_hashes_in_arena(
    arena: &mut HolArena,
    eq: &CanonicalEquation,
) -> Result<(Hash, Vec<Hash>), HolError> {
    let mut hashes = Vec::with_capacity(6);

    let hash_closed = |arena: &mut HolArena,
                       lhs: &WrappingI32Expr,
                       rhs: &WrappingI32Expr,
                       binders: &[u32]|
     -> Result<Hash, HolError> {
        let tl = lhs.to_closed_hol_lambda(arena, binders)?;
        let tr = rhs.to_closed_hol_lambda(arena, binders)?;
        if arena.terms.has_fvar(tl) || arena.terms.has_fvar(tr) {
            return Err(HolError::NonClosedDef);
        }
        let ty = arena.type_of_mut(tl)?;
        let rhs_ty = arena.type_of_mut(tr)?;
        if ty != rhs_ty {
            return Err(HolError::TypeMismatch);
        }
        let concl = arena.mk_eq_typed(ty, tl, tr);
        hash_thm_concl(arena, concl)
    };

    let canonical = hash_closed(arena, &eq.lhs, &eq.rhs, &eq.binders)?;
    hashes.push(canonical);

    let rev = hash_closed(arena, &eq.rhs, &eq.lhs, &eq.binders)?;
    if !hashes.contains(&rev) {
        hashes.push(rev);
    }

    if eq.binders.as_slice() == [0, 1] {
        let swapped = [1, 0];
        for (l, r) in [(&eq.lhs, &eq.rhs), (&eq.rhs, &eq.lhs)] {
            let h = hash_closed(arena, l, r, &swapped)?;
            if !hashes.contains(&h) {
                hashes.push(h);
            }
        }
    }

    let tu32 = arena.ty_u32();
    for (l, r) in [(&eq.lhs, &eq.rhs), (&eq.rhs, &eq.lhs)] {
        let tl = l.to_hol_term(arena)?;
        let tr = r.to_hol_term(arena)?;
        let concl = arena.mk_eq_typed(tu32, tl, tr);
        let h = hash_thm_concl(arena, concl)?;
        if !hashes.contains(&h) {
            hashes.push(h);
        }
    }

    Ok((canonical, hashes))
}
