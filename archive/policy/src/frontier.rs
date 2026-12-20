use std::cmp::Reverse;
use std::collections::{BTreeMap, HashMap};

use holw_core::sha256::Hash;

use crate::proof_cost::ProofCostMetrics;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CandidateFamily {
    BaselineV0,
    AlgebraicRules,
    UnrolledSep3,
    Swar3Lane,
    SingletonBitmaskLut6,
    ClassLut64,
    CompositionalRecipe,
}

impl CandidateFamily {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::BaselineV0 => "baseline_v0",
            Self::AlgebraicRules => "algebraic_rules",
            Self::UnrolledSep3 => "unrolled_sep3",
            Self::Swar3Lane => "swar_3lane",
            Self::SingletonBitmaskLut6 => "singleton_bitmask_lut6",
            Self::ClassLut64 => "class_lut64",
            Self::CompositionalRecipe => "compositional_recipe",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum EmitterKind {
    MiniRustToWasm,
    DirectNarrowWasm,
}

impl EmitterKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::MiniRustToWasm => "mini_rust_to_wasm",
            Self::DirectNarrowWasm => "direct_narrow_wasm",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SizeTier {
    Tiny,
    Small,
    Medium,
    Large,
}

impl SizeTier {
    pub const fn from_bytes(code_size: usize) -> Self {
        if code_size <= 512 {
            Self::Tiny
        } else if code_size <= 1024 {
            Self::Small
        } else if code_size <= 2048 {
            Self::Medium
        } else {
            Self::Large
        }
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Tiny => "<=512B",
            Self::Small => "513..1024B",
            Self::Medium => "1025..2048B",
            Self::Large => ">2048B",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct BehavioralNiche {
    pub family: CandidateFamily,
    pub size_tier: SizeTier,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PlanMetrics {
    pub train_fuel: u64,
    pub code_size: usize,
    pub peak_pair_fuel: u64,
    pub held_out_fuel: u64,
}

impl PlanMetrics {
    pub const fn dominates(self, other: Self) -> bool {
        self.train_fuel <= other.train_fuel
            && self.code_size <= other.code_size
            && self.peak_pair_fuel <= other.peak_pair_fuel
            && (self.train_fuel < other.train_fuel
                || self.code_size < other.code_size
                || self.peak_pair_fuel < other.peak_pair_fuel)
    }

    pub const fn objective_key(self) -> (u64, usize, u64) {
        (self.train_fuel, self.code_size, self.peak_pair_fuel)
    }
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct DeploymentConstraints {
    pub max_code_size: Option<usize>,
    pub max_peak_pair_fuel: Option<u64>,
    pub max_train_fuel: Option<u64>,
}

impl DeploymentConstraints {
    pub const UNCONSTRAINED: Self = Self {
        max_code_size: None,
        max_peak_pair_fuel: None,
        max_train_fuel: None,
    };

    pub const fn satisfies(self, metrics: PlanMetrics) -> bool {
        if let Some(limit) = self.max_code_size {
            if metrics.code_size > limit {
                return false;
            }
        }
        if let Some(limit) = self.max_peak_pair_fuel {
            if metrics.peak_pair_fuel > limit {
                return false;
            }
        }
        if let Some(limit) = self.max_train_fuel {
            if metrics.train_fuel > limit {
                return false;
            }
        }
        true
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ArchivePlanEntry {
    pub id: String,
    pub family: CandidateFamily,
    pub emitter: EmitterKind,
    pub module_hash: Hash,
    pub wasm: Vec<u8>,
    pub metrics: PlanMetrics,
    pub sound_thm_hash: Option<Hash>,
    pub resource_bound_thm_hash: Option<Hash>,
}

impl ArchivePlanEntry {
    pub const fn niche(&self) -> BehavioralNiche {
        BehavioralNiche {
            family: self.family,
            size_tier: SizeTier::from_bytes(self.metrics.code_size),
        }
    }
}

#[derive(Debug, Clone, Default)]
pub struct ParetoArchive {
    entries: Vec<ArchivePlanEntry>,
}

impl ParetoArchive {
    pub fn new() -> Self {
        Self {
            entries: Vec::new(),
        }
    }

    pub fn insert(&mut self, entry: ArchivePlanEntry) {
        if let Some(existing) = self
            .entries
            .iter_mut()
            .find(|e| e.module_hash == entry.module_hash && e.id == entry.id)
        {
            *existing = entry;
            return;
        }
        self.entries.push(entry);
    }

    pub fn entries(&self) -> &[ArchivePlanEntry] {
        &self.entries
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub fn pareto_frontier(&self) -> Vec<&ArchivePlanEntry> {
        self.constrained_frontier(DeploymentConstraints::UNCONSTRAINED)
    }

    pub fn constrained_frontier(&self, constraints: DeploymentConstraints) -> Vec<&ArchivePlanEntry> {
        let mut feasible: Vec<&ArchivePlanEntry> = self
            .entries
            .iter()
            .filter(|e| constraints.satisfies(e.metrics))
            .collect();

        feasible.sort_by(|a, b| {
            a.metrics
                .objective_key()
                .cmp(&b.metrics.objective_key())
                .then_with(|| a.id.cmp(&b.id))
        });

        let mut frontier: Vec<&ArchivePlanEntry> = Vec::new();
        for cand in feasible {
            let dominated = frontier.iter().any(|&other| {
                other.metrics.dominates(cand.metrics)
                    || (other.metrics.objective_key() == cand.metrics.objective_key()
                        && other.id < cand.id)
            });
            if !dominated {
                frontier.push(cand);
            }
        }
        frontier
    }

    pub fn best_under_constraints(
        &self,
        constraints: DeploymentConstraints,
    ) -> Option<&ArchivePlanEntry> {
        self.entries
            .iter()
            .filter(|e| constraints.satisfies(e.metrics))
            .min_by(|a, b| {
                a.metrics
                    .objective_key()
                    .cmp(&b.metrics.objective_key())
                    .then_with(|| a.id.cmp(&b.id))
            })
    }

    pub fn map_elites_grid(&self) -> BTreeMap<BehavioralNiche, &ArchivePlanEntry> {
        let mut grid: BTreeMap<BehavioralNiche, &ArchivePlanEntry> = BTreeMap::new();
        for entry in &self.entries {
            let niche = entry.niche();
            let replace = match grid.get(&niche) {
                None => true,
                Some(cur) => {
                    entry.metrics.objective_key() < cur.metrics.objective_key()
                        || (entry.metrics.objective_key() == cur.metrics.objective_key()
                            && entry.id < cur.id)
                }
            };
            if replace {
                grid.insert(niche, entry);
            }
        }
        grid
    }
}

// ============================================================================
// PR-30: Joint Runtime + Proof-Cost Pareto & MAP-Elites Retention
// ============================================================================

/// Combined runtime + first-class proof-cost metrics for joint program/proof search.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct JointPlanMetrics {
    pub runtime: PlanMetrics,
    pub proof: ProofCostMetrics,
}

impl JointPlanMetrics {
    #[inline]
    pub const fn dominates(self, other: Self) -> bool {
        self.runtime.train_fuel <= other.runtime.train_fuel
            && self.runtime.code_size <= other.runtime.code_size
            && self.runtime.peak_pair_fuel <= other.runtime.peak_pair_fuel
            && self.proof.cert_prod_fuel <= other.proof.cert_prod_fuel
            && self.proof.holb_bytes <= other.proof.holb_bytes
            && self.proof.check_fuel <= other.proof.check_fuel
            && self.proof.replay_proof_ops <= other.proof.replay_proof_ops
            && (self.runtime.train_fuel < other.runtime.train_fuel
                || self.runtime.code_size < other.runtime.code_size
                || self.runtime.peak_pair_fuel < other.runtime.peak_pair_fuel
                || self.proof.cert_prod_fuel < other.proof.cert_prod_fuel
                || self.proof.holb_bytes < other.proof.holb_bytes
                || self.proof.check_fuel < other.proof.check_fuel
                || self.proof.replay_proof_ops < other.proof.replay_proof_ops)
    }

    #[inline]
    pub const fn objective_key(self) -> (u64, usize, u64, u64, u64, u64, u64) {
        (
            self.runtime.train_fuel,
            self.runtime.code_size,
            self.runtime.peak_pair_fuel,
            self.proof.cert_prod_fuel,
            self.proof.holb_bytes,
            self.proof.check_fuel,
            self.proof.replay_proof_ops,
        )
    }

    /// Hard deployment constraint check: lower proof cost never overrides runtime caps.
    #[inline]
    pub const fn satisfies_constraints(self, constraints: DeploymentConstraints) -> bool {
        constraints.satisfies(self.runtime)
    }
}

/// Archive plan entry with first-class proof-cost objectives attached.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct JointArchiveEntry {
    pub plan: ArchivePlanEntry,
    pub proof_cost: ProofCostMetrics,
}

impl JointArchiveEntry {
    #[inline]
    pub const fn joint_metrics(&self) -> JointPlanMetrics {
        JointPlanMetrics {
            runtime: self.plan.metrics,
            proof: self.proof_cost,
        }
    }

    #[inline]
    pub const fn niche(&self) -> BehavioralNiche {
        self.plan.niche()
    }
}

/// Pareto + MAP-Elites archive tracking both runtime metrics and proof-cost objectives
/// (`cert_prod_fuel`, `holb_bytes`, `check_fuel`, `replay_proof_ops`).
#[derive(Debug, Clone, Default)]
pub struct JointParetoArchive {
    entries: Vec<JointArchiveEntry>,
}

impl JointParetoArchive {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn insert(&mut self, entry: JointArchiveEntry) {
        if let Some(existing) = self
            .entries
            .iter_mut()
            .find(|e| e.plan.module_hash == entry.plan.module_hash && e.plan.id == entry.plan.id)
        {
            *existing = entry;
            return;
        }
        self.entries.push(entry);
    }

    pub fn entries(&self) -> &[JointArchiveEntry] {
        &self.entries
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub fn pareto_frontier(&self) -> Vec<&JointArchiveEntry> {
        self.constrained_frontier(DeploymentConstraints::UNCONSTRAINED)
    }

    pub fn constrained_frontier(
        &self,
        constraints: DeploymentConstraints,
    ) -> Vec<&JointArchiveEntry> {
        let mut feasible: Vec<&JointArchiveEntry> = self
            .entries
            .iter()
            .filter(|e| e.joint_metrics().satisfies_constraints(constraints))
            .collect();

        feasible.sort_by(|a, b| {
            a.joint_metrics()
                .objective_key()
                .cmp(&b.joint_metrics().objective_key())
                .then_with(|| a.plan.id.cmp(&b.plan.id))
        });

        let mut frontier: Vec<&JointArchiveEntry> = Vec::new();
        for cand in feasible {
            let cm = cand.joint_metrics();
            let dominated = frontier.iter().any(|&other| {
                let om = other.joint_metrics();
                om.dominates(cm)
                    || (om.objective_key() == cm.objective_key() && other.plan.id < cand.plan.id)
            });
            if !dominated {
                frontier.push(cand);
            }
        }
        frontier
    }

    pub fn map_elites_grid(&self) -> BTreeMap<BehavioralNiche, &JointArchiveEntry> {
        let mut grid: BTreeMap<BehavioralNiche, &JointArchiveEntry> = BTreeMap::new();
        for entry in &self.entries {
            let niche = entry.niche();
            let replace = match grid.get(&niche) {
                None => true,
                Some(cur) => {
                    entry.joint_metrics().objective_key() < cur.joint_metrics().objective_key()
                        || (entry.joint_metrics().objective_key()
                            == cur.joint_metrics().objective_key()
                            && entry.plan.id < cur.plan.id)
                }
            };
            if replace {
                grid.insert(niche, entry);
            }
        }
        grid
    }

    pub fn to_pareto_archive(&self) -> ParetoArchive {
        let mut out = ParetoArchive::new();
        for entry in &self.entries {
            out.insert(entry.plan.clone());
        }
        out
    }
}

// ============================================================================
// PR-27: 5D Pareto + MAP-Elites Retention for Independently Mined Lemmas
// ============================================================================

/// Structural class dimension inside `LemmaNiche`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum LemmaStructuralClass {
    AlgebraicIdentity,
    Invariant,
    CanonicalForm,
    ConstantCollapse,
    CompositionalBridge,
    CaseSplitLaw,
}

impl LemmaStructuralClass {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::AlgebraicIdentity => "algebraic_identity",
            Self::Invariant => "invariant",
            Self::CanonicalForm => "canonical_form",
            Self::ConstantCollapse => "constant_collapse",
            Self::CompositionalBridge => "compositional_bridge",
            Self::CaseSplitLaw => "case_split_law",
        }
    }
}

/// MAP-Elites novelty niche for mined mathematical lemmas, capturing operator
/// profile, arity/theory signature, and structural class.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct LemmaNiche {
    /// Bitmask of operators (e.g., 14-bit `SymbolicAluOp` mask) occurring in the lemma.
    pub op_profile: u16,
    /// Number of universally quantified binders / arity signature.
    pub arity: u8,
    /// Theory signature identifier (e.g. core `WASM_STEP`, `eqz`-extended, comparison, composite).
    pub theory_signature: u8,
    /// Structural class of the lemma.
    pub structural_class: LemmaStructuralClass,
}

/// Multi-objective retention metrics for an admitted lemma across all 5 PR-27 dimensions:
/// 1. `proof_ops_saved` (higher is better),
/// 2. `ref_thm_reuse_count` (higher is better),
/// 3. `generality` (number of universally quantified variables / polymorphic parameters; higher is better),
/// 4. `description_length` (syntactic conciseness; smaller is better),
/// 5. `novelty_niche` (MAP-Elites behavioral/novelty cell preserving stepping-stone lemmas).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct LemmaMetrics {
    pub proof_ops_saved: u64,
    pub ref_thm_reuse_count: u64,
    pub generality: u32,
    pub description_length: u32,
    pub novelty_niche: LemmaNiche,
}

impl LemmaMetrics {
    /// Returns `true` iff `self` strictly Pareto-dominates `other` across the 4
    /// scalar dimensions `(proof_ops_saved ↑, ref_thm_reuse_count ↑, generality ↑, description_length ↓)`.
    #[inline]
    pub const fn dominates(self, other: Self) -> bool {
        self.proof_ops_saved >= other.proof_ops_saved
            && self.ref_thm_reuse_count >= other.ref_thm_reuse_count
            && self.generality >= other.generality
            && self.description_length <= other.description_length
            && (self.proof_ops_saved > other.proof_ops_saved
                || self.ref_thm_reuse_count > other.ref_thm_reuse_count
                || self.generality > other.generality
                || self.description_length < other.description_length)
    }

    #[inline]
    pub const fn scalar_key(self) -> (u64, u64, u32, u32) {
        (
            self.proof_ops_saved,
            self.ref_thm_reuse_count,
            self.generality,
            self.description_length,
        )
    }

    /// Higher-is-better lexicographic ranking tuple for MAP-Elites cell selection
    /// and deterministic frontier presentation.
    #[inline]
    pub const fn elite_rank_key(self) -> (u64, u64, u32, u32) {
        (
            self.proof_ops_saved,
            self.ref_thm_reuse_count,
            self.generality,
            u32::MAX - self.description_length,
        )
    }
}

/// Admitted theorem record indexed inside `LemmaArchive` / `LemmaFrontier`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LemmaEntry {
    pub thm_hash: Hash,
    pub label: String,
    pub lhs: String,
    pub rhs: String,
    pub binders: Vec<u32>,
    pub proof_op_count: usize,
    pub holb_bytes: usize,
    pub metrics: LemmaMetrics,
    pub is_seed: bool,
}

impl LemmaEntry {
    #[inline]
    pub const fn niche(&self) -> LemmaNiche {
        self.metrics.novelty_niche
    }
}

/// Cache-compact 32-byte slot used for fast incremental Pareto maintenance.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct ParetoSlot {
    entry_idx: usize,
    proof_ops_saved: u64,
    ref_thm_reuse_count: u64,
    generality: u32,
    description_length: u32,
}

impl ParetoSlot {
    #[inline]
    const fn new(entry_idx: usize, m: LemmaMetrics) -> Self {
        Self {
            entry_idx,
            proof_ops_saved: m.proof_ops_saved,
            ref_thm_reuse_count: m.ref_thm_reuse_count,
            generality: m.generality,
            description_length: m.description_length,
        }
    }

    #[inline]
    const fn dominates(self, other: Self) -> bool {
        self.proof_ops_saved >= other.proof_ops_saved
            && self.ref_thm_reuse_count >= other.ref_thm_reuse_count
            && self.generality >= other.generality
            && self.description_length <= other.description_length
            && (self.proof_ops_saved > other.proof_ops_saved
                || self.ref_thm_reuse_count > other.ref_thm_reuse_count
                || self.generality > other.generality
                || self.description_length < other.description_length)
    }

    #[inline]
    const fn same_scalars(self, other: Self) -> bool {
        self.proof_ops_saved == other.proof_ops_saved
            && self.ref_thm_reuse_count == other.ref_thm_reuse_count
            && self.generality == other.generality
            && self.description_length == other.description_length
    }
}

/// Alias matching the archive evolution plan terminology (`LemmaFrontier`).
pub type LemmaFrontier = LemmaArchive;

/// Incremental 5D Pareto + MAP-Elites retention archive for admitted lemmas.
///
/// Maintains both:
/// - the global non-dominated Pareto frontier over
///   `(proof_ops_saved ↑, ref_thm_reuse_count ↑, generality ↑, description_length ↓)`, and
/// - a MAP-Elites grid keyed by `LemmaNiche` so compact/novel stepping-stone lemmas
///   with `0` immediate compilation utility survive inside unpopulated niches.
#[derive(Debug, Clone, Default)]
pub struct LemmaArchive {
    entries: Vec<LemmaEntry>,
    by_hash: HashMap<Hash, usize>,
    pareto: Vec<ParetoSlot>,
    elites: HashMap<LemmaNiche, usize>,
}

impl LemmaArchive {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn with_capacity(capacity: usize) -> Self {
        Self {
            entries: Vec::with_capacity(capacity),
            by_hash: HashMap::with_capacity(capacity),
            pareto: Vec::with_capacity(capacity.min(128)),
            elites: HashMap::with_capacity(capacity),
        }
    }

    /// Inserts or updates an admitted lemma by `thm_hash`, incrementally
    /// maintaining both the global Pareto frontier and MAP-Elites niche grid.
    ///
    /// Returns `true` if the lemma is retained on either the Pareto frontier
    /// or as its MAP-Elites niche elite.
    pub fn insert(&mut self, entry: LemmaEntry) -> bool {
        let hash = entry.thm_hash;
        let new_metrics = entry.metrics;

        if let Some(&idx) = self.by_hash.get(&hash) {
            let old_metrics = self.entries[idx].metrics;
            let monotonic_same_niche = new_metrics.novelty_niche == old_metrics.novelty_niche
                && new_metrics.proof_ops_saved >= old_metrics.proof_ops_saved
                && new_metrics.ref_thm_reuse_count >= old_metrics.ref_thm_reuse_count
                && new_metrics.generality >= old_metrics.generality
                && new_metrics.description_length <= old_metrics.description_length;
            self.entries[idx] = entry;
            if monotonic_same_niche {
                self.pareto.retain(|s| s.entry_idx != idx);
                let on_pareto = self.insert_pareto_slot(idx, new_metrics);
                let is_elite = self.update_elite_for_idx(idx, new_metrics);
                return on_pareto || is_elite;
            }
            self.rebuild_indices();
            return self.contains_retained(&hash);
        }

        let idx = self.entries.len();
        self.entries.push(entry);
        self.by_hash.insert(hash, idx);
        let on_pareto = self.insert_pareto_slot(idx, new_metrics);
        let is_elite = self.update_elite_for_idx(idx, new_metrics);
        on_pareto || is_elite
    }

    /// Records additional downstream `RefThm` savings and reuse fan-in for an
    /// already-indexed lemma, incrementally updating Pareto and MAP-Elites state.
    pub fn record_reuse(
        &mut self,
        thm_hash: &Hash,
        additional_ops_saved: u64,
        additional_reuses: u64,
    ) -> bool {
        let Some(&idx) = self.by_hash.get(thm_hash) else {
            return false;
        };
        let m = &mut self.entries[idx].metrics;
        m.proof_ops_saved = m.proof_ops_saved.saturating_add(additional_ops_saved);
        m.ref_thm_reuse_count = m.ref_thm_reuse_count.saturating_add(additional_reuses);
        let updated = *m;
        self.pareto.retain(|s| s.entry_idx != idx);
        let _ = self.insert_pareto_slot(idx, updated);
        let _ = self.update_elite_for_idx(idx, updated);
        true
    }

    /// Compacts internal storage to keep ONLY entries retained on the global
    /// Pareto frontier or as a MAP-Elites niche elite (preserving stepping stones).
    /// Returns the number of pruned dominated non-elite entries.
    pub fn prune_to_retained(&mut self) -> usize {
        let total = self.entries.len();
        if total == 0 {
            return 0;
        }
        let mut keep = vec![false; total];
        for slot in &self.pareto {
            keep[slot.entry_idx] = true;
        }
        for &idx in self.elites.values() {
            keep[idx] = true;
        }
        let kept_count = keep.iter().filter(|&&k| k).count();
        if kept_count == total {
            return 0;
        }

        let mut old_to_new = vec![usize::MAX; total];
        let mut new_entries = Vec::with_capacity(kept_count);
        for (old_idx, entry) in self.entries.drain(..).enumerate() {
            if keep[old_idx] {
                let new_idx = new_entries.len();
                old_to_new[old_idx] = new_idx;
                new_entries.push(entry);
            }
        }
        self.entries = new_entries;
        self.by_hash.clear();
        self.by_hash.reserve(self.entries.len());
        for (idx, e) in self.entries.iter().enumerate() {
            self.by_hash.insert(e.thm_hash, idx);
        }
        for slot in &mut self.pareto {
            slot.entry_idx = old_to_new[slot.entry_idx];
        }
        for idx in self.elites.values_mut() {
            *idx = old_to_new[*idx];
        }
        total - kept_count
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    #[inline]
    pub fn pareto_len(&self) -> usize {
        self.pareto.len()
    }

    #[inline]
    pub fn niche_count(&self) -> usize {
        self.elites.len()
    }

    #[inline]
    pub fn entries(&self) -> &[LemmaEntry] {
        &self.entries
    }

    #[inline]
    pub fn get(&self, thm_hash: &Hash) -> Option<&LemmaEntry> {
        self.by_hash.get(thm_hash).map(|&idx| &self.entries[idx])
    }

    /// Returns `true` if `thm_hash` is currently retained either on the global
    /// Pareto frontier or as a MAP-Elites niche elite.
    pub fn contains_retained(&self, thm_hash: &Hash) -> bool {
        let Some(&idx) = self.by_hash.get(thm_hash) else {
            return false;
        };
        let niche = self.entries[idx].metrics.novelty_niche;
        if self.elites.get(&niche) == Some(&idx) {
            return true;
        }
        self.pareto.iter().any(|s| s.entry_idx == idx)
    }

    /// Returns the non-dominated global Pareto frontier in deterministic order.
    pub fn pareto_frontier(&self) -> Vec<&LemmaEntry> {
        let mut out: Vec<&LemmaEntry> = self
            .pareto
            .iter()
            .map(|s| &self.entries[s.entry_idx])
            .collect();
        out.sort_by(|a, b| {
            Reverse(a.metrics.elite_rank_key())
                .cmp(&Reverse(b.metrics.elite_rank_key()))
                .then_with(|| a.thm_hash.cmp(&b.thm_hash))
        });
        out
    }

    /// Returns the MAP-Elites niche grid in deterministic `BTreeMap` order.
    pub fn map_elites_grid(&self) -> BTreeMap<LemmaNiche, &LemmaEntry> {
        let mut grid = BTreeMap::new();
        for (&niche, &idx) in &self.elites {
            grid.insert(niche, &self.entries[idx]);
        }
        grid
    }

    /// Returns the deduplicated union of the global Pareto frontier and all
    /// MAP-Elites niche elites (guaranteeing stepping stones survive).
    pub fn retained_lemmas(&self) -> Vec<&LemmaEntry> {
        let mut seen = vec![false; self.entries.len()];
        let mut out = Vec::with_capacity(self.pareto.len() + self.elites.len());
        for slot in &self.pareto {
            if !seen[slot.entry_idx] {
                seen[slot.entry_idx] = true;
                out.push(&self.entries[slot.entry_idx]);
            }
        }
        for &idx in self.elites.values() {
            if !seen[idx] {
                seen[idx] = true;
                out.push(&self.entries[idx]);
            }
        }
        out.sort_by(|a, b| {
            Reverse(a.metrics.elite_rank_key())
                .cmp(&Reverse(b.metrics.elite_rank_key()))
                .then_with(|| a.thm_hash.cmp(&b.thm_hash))
        });
        out
    }

    fn insert_pareto_slot(&mut self, idx: usize, metrics: LemmaMetrics) -> bool {
        let cand = ParetoSlot::new(idx, metrics);
        let cand_hash = self.entries[idx].thm_hash;
        for &slot in &self.pareto {
            if slot.dominates(cand)
                || (slot.same_scalars(cand) && self.entries[slot.entry_idx].thm_hash <= cand_hash)
            {
                return false;
            }
        }
        let entries = &self.entries;
        self.pareto.retain(|&slot| {
            !cand.dominates(slot)
                && !(cand.same_scalars(slot) && cand_hash < entries[slot.entry_idx].thm_hash)
        });
        self.pareto.push(cand);
        true
    }

    fn update_elite_for_idx(&mut self, idx: usize, metrics: LemmaMetrics) -> bool {
        let niche = metrics.novelty_niche;
        match self.elites.get_mut(&niche) {
            None => {
                self.elites.insert(niche, idx);
                true
            }
            Some(cur_idx) => {
                if *cur_idx == idx {
                    return true;
                }
                let cand_key = metrics.elite_rank_key();
                let cur_key = self.entries[*cur_idx].metrics.elite_rank_key();
                let better = cand_key > cur_key
                    || (cand_key == cur_key
                        && self.entries[idx].thm_hash < self.entries[*cur_idx].thm_hash);
                if better {
                    *cur_idx = idx;
                    true
                } else {
                    false
                }
            }
        }
    }

    fn rebuild_indices(&mut self) {
        self.pareto.clear();
        self.elites.clear();
        for idx in 0..self.entries.len() {
            let m = self.entries[idx].metrics;
            let _ = self.insert_pareto_slot(idx, m);
            let _ = self.update_elite_for_idx(idx, m);
        }
    }
}

#[cfg(test)]
mod tests {
    use std::time::Instant;

    use super::{
        LemmaArchive, LemmaEntry, LemmaMetrics, LemmaNiche, LemmaStructuralClass,
    };

    fn synthetic_hash(id: u32) -> [u8; 32] {
        let mut h = [0u8; 32];
        h[0..4].copy_from_slice(&id.to_be_bytes());
        h[31] = (id as u8).wrapping_mul(37).wrapping_add(1);
        h
    }

    fn make_entry(
        id: u32,
        ops_saved: u64,
        reuses: u64,
        generality: u32,
        desc_len: u32,
        niche: LemmaNiche,
    ) -> LemmaEntry {
        LemmaEntry {
            thm_hash: synthetic_hash(id),
            label: format!("lemma_{id}"),
            lhs: format!("lhs_{id}"),
            rhs: format!("rhs_{id}"),
            binders: (0..generality).collect(),
            proof_op_count: 16,
            holb_bytes: 256,
            metrics: LemmaMetrics {
                proof_ops_saved: ops_saved,
                ref_thm_reuse_count: reuses,
                generality,
                description_length: desc_len,
                novelty_niche: niche,
            },
            is_seed: false,
        }
    }

    #[test]
    fn map_elites_retains_zero_utility_stepping_stone_in_unpopulated_niche() {
        let mut archive = LemmaArchive::new();

        // Populate several niches with high-utility, high-generality, ultra-concise lemmas
        // that strictly Pareto-dominate the stepping stone on all 4 scalar dimensions.
        for i in 1..=12u32 {
            let niche = LemmaNiche {
                op_profile: (1u16 << (i % 6)) | 1,
                arity: 2,
                theory_signature: 0,
                structural_class: LemmaStructuralClass::CanonicalForm,
            };
            archive.insert(make_entry(i, 500 + u64::from(i) * 10, 20, 3, 3, niche));
        }

        // Insert a stepping-stone lemma with ZERO immediate compilation utility (0 ops saved,
        // 0 RefThm reuses, lower generality=1, longer description_length=9) into an unpopulated niche!
        let stepping_niche = LemmaNiche {
            op_profile: 0b0010_0000_0001_0000,
            arity: 1,
            theory_signature: 1,
            structural_class: LemmaStructuralClass::CompositionalBridge,
        };
        let stepping = make_entry(999, 0, 0, 1, 9, stepping_niche);
        let stepping_hash = stepping.thm_hash;
        assert!(
            archive.insert(stepping),
            "stepping stone in unpopulated niche must be retained upon insertion"
        );

        // Confirm it is strictly Pareto-dominated globally, yet retained in MAP-Elites!
        assert!(
            !archive
                .pareto_frontier()
                .iter()
                .any(|e| e.thm_hash == stepping_hash),
            "stepping stone should be Pareto-dominated by higher-utility lemmas"
        );
        assert_eq!(
            archive
                .map_elites_grid()
                .get(&stepping_niche)
                .map(|e| e.thm_hash),
            Some(stepping_hash),
            "MAP-Elites must keep the stepping stone in its unpopulated niche"
        );
        assert!(archive.contains_retained(&stepping_hash));
        assert!(
            archive
                .retained_lemmas()
                .iter()
                .any(|e| e.thm_hash == stepping_hash),
            "retained_lemmas() must include the stepping-stone lemma"
        );

        // Even after aggressive pruning, the stepping stone MUST survive!
        let _pruned = archive.prune_to_retained();
        assert!(
            archive.contains_retained(&stepping_hash),
            "stepping-stone lemma must survive prune_to_retained()"
        );
        assert!(archive.get(&stepping_hash).is_some());

        // Later, once the stepping stone unlocks downstream reuse, record_reuse promotes it!
        assert!(archive.record_reuse(&stepping_hash, 1_200, 40));
        assert!(
            archive
                .pareto_frontier()
                .iter()
                .any(|e| e.thm_hash == stepping_hash),
            "stepping stone should enter global Pareto frontier once downstream reuse is recorded"
        );
    }

    #[test]
    fn pareto_and_map_elites_1000_lemma_maintenance_is_fast() {
        let classes = [
            LemmaStructuralClass::AlgebraicIdentity,
            LemmaStructuralClass::Invariant,
            LemmaStructuralClass::CanonicalForm,
            LemmaStructuralClass::ConstantCollapse,
            LemmaStructuralClass::CompositionalBridge,
            LemmaStructuralClass::CaseSplitLaw,
        ];

        let mut samples_ms = Vec::with_capacity(7);
        for run in 0..7u32 {
            let t0 = Instant::now();
            let mut archive = LemmaArchive::with_capacity(1_000);
            for i in 0..1_000u32 {
                let ops_saved = u64::from((i.wrapping_mul(37).wrapping_add(run)) % 250);
                let reuses = u64::from((i.wrapping_mul(19)) % 64);
                let generality = (i % 3) + 1;
                let desc_len = 3 + (i % 18);
                let niche = LemmaNiche {
                    op_profile: ((i * 13) & 0x3fff) as u16,
                    arity: generality as u8,
                    theory_signature: (i % 4) as u8,
                    structural_class: classes[(i as usize) % classes.len()],
                };
                archive.insert(make_entry(i, ops_saved, reuses, generality, desc_len, niche));
            }
            let frontier = archive.pareto_frontier();
            let grid = archive.map_elites_grid();
            let retained = archive.retained_lemmas();
            let dt_ms = t0.elapsed().as_secs_f64() * 1_000.0;
            assert!(!frontier.is_empty());
            assert!(!grid.is_empty());
            assert!(retained.len() >= frontier.len());
            assert_eq!(archive.len(), 1_000);
            samples_ms.push(dt_ms);
        }

        samples_ms.sort_by(|a, b| a.total_cmp(b));
        let median_ms = samples_ms[samples_ms.len() / 2];
        println!(
            "PR-27 LemmaArchive 1000-lemma maintenance (7 runs): median={median_ms:.3}ms range=[{:.3}..{:.3}]ms",
            samples_ms[0],
            samples_ms[samples_ms.len() - 1]
        );
        if !cfg!(debug_assertions) {
            assert!(
                median_ms <= 5.0,
                "FAIL GATE: 1,000-lemma Pareto + MAP-Elites maintenance took {median_ms:.3}ms > 5.0ms"
            );
        }
    }
}
