use std::collections::BTreeMap;

use holw_core::sha256::Hash;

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
        let feasible: Vec<&ArchivePlanEntry> = self
            .entries
            .iter()
            .filter(|e| constraints.satisfies(e.metrics))
            .collect();

        let mut frontier: Vec<&ArchivePlanEntry> = Vec::new();
        for (i, &cand) in feasible.iter().enumerate() {
            let dominated = feasible.iter().enumerate().any(|(j, &other)| {
                if i == j {
                    return false;
                }
                if other.metrics.dominates(cand.metrics) {
                    return true;
                }
                other.metrics.objective_key() == cand.metrics.objective_key() && other.id < cand.id
            });
            if !dominated {
                frontier.push(cand);
            }
        }
        frontier.sort_by(|a, b| {
            a.metrics
                .objective_key()
                .cmp(&b.metrics.objective_key())
                .then_with(|| a.id.cmp(&b.id))
        });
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
