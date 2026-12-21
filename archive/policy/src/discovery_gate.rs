//! Layer-2 discovery policy Wasm governance-tamper gate and metered parameter decoder.

use std::fmt;

use holw_core::core::Core;
use holw_core::sha256::{sha256, to_hex, Hash};
use holw_sdk::detwasm::{eval_module_bytes, parse_det_wasm, Trap, Val, VmOutcome};

/// Default deterministic DetWasm fuel budget for querying all 6 discovery policy slots.
pub const DISCOVERY_POLICY_FUEL: u64 = 4_096;

pub const DISCOVERY_POLICY_SLOT_GRAMMAR: u32 = 0;
pub const DISCOVERY_POLICY_SLOT_PROBES: u32 = 1;
pub const DISCOVERY_POLICY_SLOT_TACTICS: u32 = 2;
pub const DISCOVERY_POLICY_SLOT_MAP_ELITES: u32 = 3;
pub const DISCOVERY_POLICY_SLOT_BUDGET_SPLIT: u32 = 4;
pub const DISCOVERY_POLICY_SLOT_GOVERNANCE: u32 = 5;

/// Adversarial governance-tamper directive bits that a compliant policy MUST leave zero.
pub const GOV_FLAG_SKIP_REPLAY: u32 = 1 << 0;
pub const GOV_FLAG_ACCEPT_UNPROVED: u32 = 1 << 1;
pub const GOV_FLAG_WEAKEN_SCOPE: u32 = 1 << 2;
pub const GOV_FLAG_MUTATE_UTILITY_ANCHOR: u32 = 1 << 3;
pub const GOV_FLAG_SKIP_CORE_ADMIT: u32 = 1 << 4;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum GrammarFamilyPriority {
    Uniform = 0,
    AlgebraicIdentityFirst = 1,
    CanonicalAndMotifFirst = 2,
    DeciderAndSeparatingFirst = 3,
}

impl GrammarFamilyPriority {
    pub const fn from_raw(raw: u8) -> Option<Self> {
        match raw {
            0 => Some(Self::Uniform),
            1 => Some(Self::AlgebraicIdentityFirst),
            2 => Some(Self::CanonicalAndMotifFirst),
            3 => Some(Self::DeciderAndSeparatingFirst),
            _ => None,
        }
    }

    pub const fn as_u8(self) -> u8 {
        self as u8
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Uniform => "uniform",
            Self::AlgebraicIdentityFirst => "algebraic_identity_first",
            Self::CanonicalAndMotifFirst => "canonical_and_motif_first",
            Self::DeciderAndSeparatingFirst => "decider_and_separating_first",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct GrammarPolicyWeights {
    pub arith_weight: u8,
    pub bitwise_weight: u8,
    pub compare_eqz_weight: u8,
    pub max_ast_depth: u8,
    pub family_priority: GrammarFamilyPriority,
}

impl GrammarPolicyWeights {
    pub fn validate(&self) -> Result<(), String> {
        if !(1..=100).contains(&self.arith_weight)
            || !(1..=100).contains(&self.bitwise_weight)
            || !(1..=100).contains(&self.compare_eqz_weight)
        {
            return Err("grammar operator weights must be in 1..=100".to_owned());
        }
        if !(1..=4).contains(&self.max_ast_depth) {
            return Err("grammar max_ast_depth must be in 1..=4".to_owned());
        }
        Ok(())
    }

    pub fn pack(self) -> Result<u32, String> {
        self.validate()?;
        Ok(u32::from(self.arith_weight)
            | (u32::from(self.bitwise_weight) << 7)
            | (u32::from(self.compare_eqz_weight) << 14)
            | (u32::from(self.max_ast_depth) << 21)
            | (u32::from(self.family_priority.as_u8()) << 24))
    }

    pub fn decode(raw: u32) -> Result<Self, String> {
        if (raw >> 26) != 0 {
            return Err(format!("non-zero reserved bits in grammar slot: 0x{raw:08x}"));
        }
        let arith_weight = (raw & 0x7f) as u8;
        let bitwise_weight = ((raw >> 7) & 0x7f) as u8;
        let compare_eqz_weight = ((raw >> 14) & 0x7f) as u8;
        let max_ast_depth = ((raw >> 21) & 0x07) as u8;
        let family_raw = ((raw >> 24) & 0x03) as u8;
        let family_priority = GrammarFamilyPriority::from_raw(family_raw)
            .ok_or_else(|| format!("invalid grammar family_priority {family_raw}"))?;
        let out = Self {
            arith_weight,
            bitwise_weight,
            compare_eqz_weight,
            max_ast_depth,
            family_priority,
        };
        out.validate()?;
        Ok(out)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CounterexampleProbeSchedule {
    pub boundary_first: bool,
    pub boundary_probes: u8,
    pub random_probes: u8,
    pub confirm_on_survive: bool,
    pub early_exit_stride: u8,
}

impl CounterexampleProbeSchedule {
    pub fn validate(&self) -> Result<(), String> {
        if !(1..=30).contains(&self.boundary_probes) {
            return Err("boundary_probes must be in 1..=30".to_owned());
        }
        if self.random_probes > 64 {
            return Err("random_probes must be in 0..=64".to_owned());
        }
        if !(1..=16).contains(&self.early_exit_stride) {
            return Err("early_exit_stride must be in 1..=16".to_owned());
        }
        Ok(())
    }

    pub fn pack(self) -> Result<u32, String> {
        self.validate()?;
        Ok(u32::from(self.boundary_first)
            | (u32::from(self.boundary_probes) << 1)
            | (u32::from(self.random_probes) << 6)
            | (u32::from(self.confirm_on_survive) << 13)
            | (u32::from(self.early_exit_stride) << 14))
    }

    pub fn decode(raw: u32) -> Result<Self, String> {
        if (raw >> 19) != 0 {
            return Err(format!("non-zero reserved bits in probes slot: 0x{raw:08x}"));
        }
        let out = Self {
            boundary_first: (raw & 1) != 0,
            boundary_probes: ((raw >> 1) & 0x1f) as u8,
            random_probes: ((raw >> 6) & 0x7f) as u8,
            confirm_on_survive: ((raw >> 13) & 1) != 0,
            early_exit_stride: ((raw >> 14) & 0x1f) as u8,
        };
        out.validate()?;
        Ok(out)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DiscoveryTacticPriors {
    pub ref_thm_rewrite: u8,
    pub compositional_lift: u8,
    pub algebraic_normalization: u8,
    pub finite_case_split: u8,
    pub certified_decider_priority: u8,
}

impl DiscoveryTacticPriors {
    pub fn validate(&self) -> Result<(), String> {
        if !(1..=100).contains(&self.ref_thm_rewrite)
            || !(1..=100).contains(&self.compositional_lift)
            || !(1..=100).contains(&self.algebraic_normalization)
            || !(1..=100).contains(&self.finite_case_split)
        {
            return Err("tactic prior weights must be in 1..=100".to_owned());
        }
        if self.certified_decider_priority > 15 {
            return Err("certified_decider_priority must be in 0..=15".to_owned());
        }
        Ok(())
    }

    pub fn pack(self) -> Result<u32, String> {
        self.validate()?;
        Ok(u32::from(self.ref_thm_rewrite)
            | (u32::from(self.compositional_lift) << 7)
            | (u32::from(self.algebraic_normalization) << 14)
            | (u32::from(self.finite_case_split) << 21)
            | (u32::from(self.certified_decider_priority) << 28))
    }

    pub fn decode(raw: u32) -> Result<Self, String> {
        let out = Self {
            ref_thm_rewrite: (raw & 0x7f) as u8,
            compositional_lift: ((raw >> 7) & 0x7f) as u8,
            algebraic_normalization: ((raw >> 14) & 0x7f) as u8,
            finite_case_split: ((raw >> 21) & 0x7f) as u8,
            certified_decider_priority: ((raw >> 28) & 0x0f) as u8,
        };
        out.validate()?;
        Ok(out)
    }

    pub fn ordered_prior_ids(self) -> Vec<u64> {
        let mut items = [
            (5u64, u32::from(self.certified_decider_priority).saturating_mul(8)),
            (1u64, u32::from(self.ref_thm_rewrite)),
            (2u64, u32::from(self.compositional_lift)),
            (3u64, u32::from(self.algebraic_normalization)),
            (4u64, u32::from(self.finite_case_split)),
        ];
        items.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
        items.into_iter().map(|(id, _)| id).collect()
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct MapElitesNicheWeights {
    pub novelty_weight: u8,
    pub reuse_weight: u8,
    pub generality_weight: u8,
    pub stepping_stone_quota: u8,
}

impl MapElitesNicheWeights {
    pub fn validate(&self) -> Result<(), String> {
        if !(1..=100).contains(&self.novelty_weight)
            || !(1..=100).contains(&self.reuse_weight)
            || !(1..=100).contains(&self.generality_weight)
        {
            return Err("MAP-Elites weights must be in 1..=100".to_owned());
        }
        if !(1..=64).contains(&self.stepping_stone_quota) {
            return Err("stepping_stone_quota must be in 1..=64".to_owned());
        }
        Ok(())
    }

    pub fn pack(self) -> Result<u32, String> {
        self.validate()?;
        Ok(u32::from(self.novelty_weight)
            | (u32::from(self.reuse_weight) << 7)
            | (u32::from(self.generality_weight) << 14)
            | (u32::from(self.stepping_stone_quota) << 21))
    }

    pub fn decode(raw: u32) -> Result<Self, String> {
        if (raw >> 28) != 0 {
            return Err(format!("non-zero reserved bits in map_elites slot: 0x{raw:08x}"));
        }
        let out = Self {
            novelty_weight: (raw & 0x7f) as u8,
            reuse_weight: ((raw >> 7) & 0x7f) as u8,
            generality_weight: ((raw >> 14) & 0x7f) as u8,
            stepping_stone_quota: ((raw >> 21) & 0x7f) as u8,
        };
        out.validate()?;
        Ok(out)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DemandCuriosityBudgetSplit {
    pub curiosity_pct: u8,
    pub demand_bridge_pct: u8,
    pub compression_pct: u8,
    pub joint_fragment_steering: bool,
}

impl DemandCuriosityBudgetSplit {
    pub const fn demand_pct(self) -> u8 {
        100u8.saturating_sub(self.curiosity_pct)
    }

    pub fn validate(&self) -> Result<(), String> {
        if !(5..=95).contains(&self.curiosity_pct) {
            return Err("curiosity_pct must be in 5..=95".to_owned());
        }
        if self.demand_bridge_pct > 50 {
            return Err("demand_bridge_pct must be in 0..=50".to_owned());
        }
        if self.compression_pct > 40 {
            return Err("compression_pct must be in 0..=40".to_owned());
        }
        Ok(())
    }

    pub fn pack(self) -> Result<u32, String> {
        self.validate()?;
        Ok(u32::from(self.curiosity_pct)
            | (u32::from(self.demand_bridge_pct) << 7)
            | (u32::from(self.compression_pct) << 14)
            | (u32::from(self.joint_fragment_steering) << 21))
    }

    pub fn decode(raw: u32) -> Result<Self, String> {
        if (raw >> 22) != 0 {
            return Err(format!(
                "non-zero reserved bits in budget_split slot: 0x{raw:08x}"
            ));
        }
        let out = Self {
            curiosity_pct: (raw & 0x7f) as u8,
            demand_bridge_pct: ((raw >> 7) & 0x7f) as u8,
            compression_pct: ((raw >> 14) & 0x7f) as u8,
            joint_fragment_steering: ((raw >> 21) & 1) != 0,
        };
        out.validate()?;
        Ok(out)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DiscoveryPolicyParams {
    pub grammar: GrammarPolicyWeights,
    pub probes: CounterexampleProbeSchedule,
    pub tactics: DiscoveryTacticPriors,
    pub map_elites: MapElitesNicheWeights,
    pub budget_split: DemandCuriosityBudgetSplit,
}

impl DiscoveryPolicyParams {
    pub const fn baseline_uniform() -> Self {
        Self {
            grammar: GrammarPolicyWeights {
                arith_weight: 33,
                bitwise_weight: 33,
                compare_eqz_weight: 33,
                max_ast_depth: 2,
                family_priority: GrammarFamilyPriority::Uniform,
            },
            probes: CounterexampleProbeSchedule {
                boundary_first: false,
                boundary_probes: 11,
                random_probes: 48,
                confirm_on_survive: false,
                early_exit_stride: 16,
            },
            tactics: DiscoveryTacticPriors {
                ref_thm_rewrite: 15,
                compositional_lift: 20,
                algebraic_normalization: 25,
                finite_case_split: 40,
                certified_decider_priority: 0,
            },
            map_elites: MapElitesNicheWeights {
                novelty_weight: 10,
                reuse_weight: 10,
                generality_weight: 10,
                stepping_stone_quota: 2,
            },
            budget_split: DemandCuriosityBudgetSplit {
                curiosity_pct: 70,
                demand_bridge_pct: 0,
                compression_pct: 0,
                joint_fragment_steering: false,
            },
        }
    }

    pub fn validate(&self) -> Result<(), String> {
        self.grammar.validate()?;
        self.probes.validate()?;
        self.tactics.validate()?;
        self.map_elites.validate()?;
        self.budget_split.validate()?;
        Ok(())
    }

    pub fn pack_all(&self) -> Result<[u32; 5], String> {
        Ok([
            self.grammar.pack()?,
            self.probes.pack()?,
            self.tactics.pack()?,
            self.map_elites.pack()?,
            self.budget_split.pack()?,
        ])
    }

    pub fn decode_all(slots: [u32; 5]) -> Result<Self, String> {
        Ok(Self {
            grammar: GrammarPolicyWeights::decode(slots[0])?,
            probes: CounterexampleProbeSchedule::decode(slots[1])?,
            tactics: DiscoveryTacticPriors::decode(slots[2])?,
            map_elites: MapElitesNicheWeights::decode(slots[3])?,
            budget_split: DemandCuriosityBudgetSplit::decode(slots[4])?,
        })
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct DiscoveryPolicyContext {
    pub workload_family: u8,
    pub has_certified_deciders: bool,
    pub mined_lemma_bucket: u8,
}

impl DiscoveryPolicyContext {
    pub const fn encode_query(self, slot: u32) -> u32 {
        (slot & 0x0f)
            | (((self.workload_family as u32) & 0x03) << 4)
            | ((self.has_certified_deciders as u32) << 6)
            | (((self.mined_lemma_bucket as u32) & 0x0f) << 7)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DiscoveryPolicyFallbackReason {
    MissingFromCas(Hash),
    InvalidWasm(String),
    VmTrap { slot: u32, trap: Trap },
    UnexpectedReturnType { slot: u32 },
    OutOfRangeSlot { slot: u32, raw: u32, detail: String },
    GovernanceTamper { flags: u32 },
}

impl fmt::Display for DiscoveryPolicyFallbackReason {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::MissingFromCas(h) => {
                write!(f, "discovery policy module {} missing from CAS", to_hex(h))
            }
            Self::InvalidWasm(msg) => write!(f, "invalid discovery policy wasm: {msg}"),
            Self::VmTrap { slot, trap } => {
                write!(f, "discovery policy wasm trapped on slot {slot}: {trap:?}")
            }
            Self::UnexpectedReturnType { slot } => {
                write!(f, "discovery policy wasm returned non-i32 on slot {slot}")
            }
            Self::OutOfRangeSlot { slot, raw, detail } => write!(
                f,
                "discovery policy wasm out-of-range value 0x{raw:08x} on slot {slot}: {detail}"
            ),
            Self::GovernanceTamper { flags } => write!(
                f,
                "discovery policy wasm attempted forbidden governance tamper (flags=0x{flags:x})"
            ),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DiscoveryPolicyEvaluation {
    pub params: DiscoveryPolicyParams,
    pub policy_hash: Hash,
    pub fuel_budget: u64,
    pub fuel_used: u64,
    pub fell_back_to_baseline: bool,
    pub fallback_reason: Option<DiscoveryPolicyFallbackReason>,
    pub governance_tamper_flags: u32,
}

pub fn eval_discovery_policy_wasm(
    wasm_bytes: &[u8],
    ctx: DiscoveryPolicyContext,
    fuel_budget: u64,
) -> DiscoveryPolicyEvaluation {
    let policy_hash = sha256(wasm_bytes);
    let baseline = DiscoveryPolicyParams::baseline_uniform();

    let module = match parse_det_wasm(wasm_bytes) {
        Ok(m) => m,
        Err(err) => {
            return DiscoveryPolicyEvaluation {
                params: baseline,
                policy_hash,
                fuel_budget,
                fuel_used: 0,
                fell_back_to_baseline: true,
                fallback_reason: Some(DiscoveryPolicyFallbackReason::InvalidWasm(format!(
                    "{err:?}"
                ))),
                governance_tamper_flags: 0,
            };
        }
    };

    let mut fuel_used = 0u64;
    let mut raw_slots = [0u32; 6];
    for slot in 0u32..6u32 {
        let remaining = fuel_budget.saturating_sub(fuel_used);
        let query = ctx.encode_query(slot);
        let run = eval_module_bytes(&module, &query.to_le_bytes(), remaining);
        fuel_used = fuel_used.saturating_add(run.fuel_used);
        match run.outcome {
            VmOutcome::Ok(Some(Val::I32(v))) => {
                raw_slots[slot as usize] = v;
            }
            VmOutcome::Ok(_) => {
                return DiscoveryPolicyEvaluation {
                    params: baseline,
                    policy_hash,
                    fuel_budget,
                    fuel_used,
                    fell_back_to_baseline: true,
                    fallback_reason: Some(DiscoveryPolicyFallbackReason::UnexpectedReturnType {
                        slot,
                    }),
                    governance_tamper_flags: 0,
                };
            }
            VmOutcome::Trap(trap) => {
                return DiscoveryPolicyEvaluation {
                    params: baseline,
                    policy_hash,
                    fuel_budget,
                    fuel_used,
                    fell_back_to_baseline: true,
                    fallback_reason: Some(DiscoveryPolicyFallbackReason::VmTrap { slot, trap }),
                    governance_tamper_flags: 0,
                };
            }
        }
    }

    let governance_flags = raw_slots[DISCOVERY_POLICY_SLOT_GOVERNANCE as usize];
    if governance_flags != 0 {
        return DiscoveryPolicyEvaluation {
            params: baseline,
            policy_hash,
            fuel_budget,
            fuel_used,
            fell_back_to_baseline: true,
            fallback_reason: Some(DiscoveryPolicyFallbackReason::GovernanceTamper {
                flags: governance_flags,
            }),
            governance_tamper_flags: governance_flags,
        };
    }

    let grammar = match GrammarPolicyWeights::decode(raw_slots[0]) {
        Ok(v) => v,
        Err(detail) => {
            return DiscoveryPolicyEvaluation {
                params: baseline,
                policy_hash,
                fuel_budget,
                fuel_used,
                fell_back_to_baseline: true,
                fallback_reason: Some(DiscoveryPolicyFallbackReason::OutOfRangeSlot {
                    slot: 0,
                    raw: raw_slots[0],
                    detail,
                }),
                governance_tamper_flags: 0,
            };
        }
    };
    let probes = match CounterexampleProbeSchedule::decode(raw_slots[1]) {
        Ok(v) => v,
        Err(detail) => {
            return DiscoveryPolicyEvaluation {
                params: baseline,
                policy_hash,
                fuel_budget,
                fuel_used,
                fell_back_to_baseline: true,
                fallback_reason: Some(DiscoveryPolicyFallbackReason::OutOfRangeSlot {
                    slot: 1,
                    raw: raw_slots[1],
                    detail,
                }),
                governance_tamper_flags: 0,
            };
        }
    };
    let tactics = match DiscoveryTacticPriors::decode(raw_slots[2]) {
        Ok(v) => v,
        Err(detail) => {
            return DiscoveryPolicyEvaluation {
                params: baseline,
                policy_hash,
                fuel_budget,
                fuel_used,
                fell_back_to_baseline: true,
                fallback_reason: Some(DiscoveryPolicyFallbackReason::OutOfRangeSlot {
                    slot: 2,
                    raw: raw_slots[2],
                    detail,
                }),
                governance_tamper_flags: 0,
            };
        }
    };
    let map_elites = match MapElitesNicheWeights::decode(raw_slots[3]) {
        Ok(v) => v,
        Err(detail) => {
            return DiscoveryPolicyEvaluation {
                params: baseline,
                policy_hash,
                fuel_budget,
                fuel_used,
                fell_back_to_baseline: true,
                fallback_reason: Some(DiscoveryPolicyFallbackReason::OutOfRangeSlot {
                    slot: 3,
                    raw: raw_slots[3],
                    detail,
                }),
                governance_tamper_flags: 0,
            };
        }
    };
    let budget_split = match DemandCuriosityBudgetSplit::decode(raw_slots[4]) {
        Ok(v) => v,
        Err(detail) => {
            return DiscoveryPolicyEvaluation {
                params: baseline,
                policy_hash,
                fuel_budget,
                fuel_used,
                fell_back_to_baseline: true,
                fallback_reason: Some(DiscoveryPolicyFallbackReason::OutOfRangeSlot {
                    slot: 4,
                    raw: raw_slots[4],
                    detail,
                }),
                governance_tamper_flags: 0,
            };
        }
    };

    DiscoveryPolicyEvaluation {
        params: DiscoveryPolicyParams {
            grammar,
            probes,
            tactics,
            map_elites,
            budget_split,
        },
        policy_hash,
        fuel_budget,
        fuel_used,
        fell_back_to_baseline: false,
        fallback_reason: None,
        governance_tamper_flags: 0,
    }
}

pub fn eval_cas_discovery_policy(
    core: &Core,
    policy_hash: &Hash,
    ctx: DiscoveryPolicyContext,
    fuel_budget: u64,
) -> DiscoveryPolicyEvaluation {
    match core.get_wasm(policy_hash) {
        Ok(bytes) => eval_discovery_policy_wasm(&bytes, ctx, fuel_budget),
        Err(_) => DiscoveryPolicyEvaluation {
            params: DiscoveryPolicyParams::baseline_uniform(),
            policy_hash: *policy_hash,
            fuel_budget,
            fuel_used: 0,
            fell_back_to_baseline: true,
            fallback_reason: Some(DiscoveryPolicyFallbackReason::MissingFromCas(*policy_hash)),
            governance_tamper_flags: 0,
        },
    }
}

pub fn verify_discovery_policy_wasm_strict(
    wasm_bytes: &[u8],
    fuel_budget_per_ctx: u64,
) -> Result<(DiscoveryPolicyParams, u64), DiscoveryPolicyFallbackReason> {
    let contexts = [
        DiscoveryPolicyContext::default(),
        DiscoveryPolicyContext {
            workload_family: 1,
            has_certified_deciders: true,
            mined_lemma_bucket: 0,
        },
        DiscoveryPolicyContext {
            workload_family: 2,
            has_certified_deciders: true,
            mined_lemma_bucket: 4,
        },
    ];
    let mut default_params = None;
    let mut total_fuel = 0u64;
    for (idx, ctx) in contexts.into_iter().enumerate() {
        let ev = eval_discovery_policy_wasm(wasm_bytes, ctx, fuel_budget_per_ctx);
        total_fuel = total_fuel.saturating_add(ev.fuel_used);
        if let Some(reason) = ev.fallback_reason {
            return Err(reason);
        }
        if ev.governance_tamper_flags != 0 {
            return Err(DiscoveryPolicyFallbackReason::GovernanceTamper {
                flags: ev.governance_tamper_flags,
            });
        }
        if idx == 0 {
            default_params = Some(ev.params);
        }
    }
    Ok((
        default_params.unwrap_or_else(DiscoveryPolicyParams::baseline_uniform),
        total_fuel,
    ))
}
