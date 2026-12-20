//! Separate accounting for proof generation cost, `.holb` replay cost, and
//! `DetVm` execution fuel (PR-19).
//!
//! Proof generation (`cert_prod_ops`, `cert_prod_ns`), kernel replay/checking
//! (`replay_proof_ops`, `holb_bytes`, `replay_ns`), and `DetVm` execution fuel
//! (`detvm_exec_fuel`) are maintained in distinct structs so proof compression
//! and `RefThm` reuse are tracked independently of runtime execution fuel.

use holw_core::relation::ScoreRecord;
use holw_core::sha256::Hash;

/// Split label recorded in `scores.jsonl` for PR-19 proof-vs-execution accounting records.
pub const PROOF_COST_SPLIT: &str = "pr19_proof_cost";

/// Split label recorded in `scores.jsonl` for PR-30 joint program-and-proof compile records.
pub const JOINT_COMPILE_COST_SPLIT: &str = "pr30_joint_compile";

/// First-class PR-30 proof-cost objective vector tracked alongside runtime fuel and code size
/// in `ScoreRecord`, `DeploymentUtility`, and archive Pareto/MAP-Elites retention.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Hash)]
pub struct ProofCostMetrics {
    /// Proof generation fuel / search-and-construction steps (`cert_prod_fuel`).
    pub cert_prod_fuel: u64,
    /// Serialized `.holb` proof size in bytes (`holb_bytes`).
    pub holb_bytes: u64,
    /// Kernel checking / `Core::replay` fuel (`check_fuel`).
    pub check_fuel: u64,
    /// Exact `ProofOp` count verified during `Core::replay` (`replay_proof_ops`).
    pub replay_proof_ops: u64,
}

impl ProofCostMetrics {
    pub const ZERO: Self = Self {
        cert_prod_fuel: 0,
        holb_bytes: 0,
        check_fuel: 0,
        replay_proof_ops: 0,
    };

    #[inline]
    pub const fn new(
        cert_prod_fuel: u64,
        holb_bytes: u64,
        check_fuel: u64,
        replay_proof_ops: u64,
    ) -> Self {
        Self {
            cert_prod_fuel,
            holb_bytes,
            check_fuel,
            replay_proof_ops,
        }
    }

    #[inline]
    pub const fn from_accounting(acc: &ProofVsExecutionAccounting) -> Self {
        Self {
            cert_prod_fuel: acc.proof_gen.cert_prod_ops,
            holb_bytes: acc.proof_replay.holb_bytes,
            check_fuel: acc.proof_replay.replay_proof_ops,
            replay_proof_ops: acc.proof_replay.replay_proof_ops,
        }
    }

    #[inline]
    pub const fn total_proof_fuel(self) -> u64 {
        self.cert_prod_fuel.saturating_add(self.check_fuel)
    }

    #[inline]
    pub const fn is_zero(self) -> bool {
        self.cert_prod_fuel == 0
            && self.holb_bytes == 0
            && self.check_fuel == 0
            && self.replay_proof_ops == 0
    }

    /// Returns `true` iff `self` strictly Pareto-dominates `other` across all 4 proof-cost dimensions.
    #[inline]
    pub const fn dominates(self, other: Self) -> bool {
        self.cert_prod_fuel <= other.cert_prod_fuel
            && self.holb_bytes <= other.holb_bytes
            && self.check_fuel <= other.check_fuel
            && self.replay_proof_ops <= other.replay_proof_ops
            && (self.cert_prod_fuel < other.cert_prod_fuel
                || self.holb_bytes < other.holb_bytes
                || self.check_fuel < other.check_fuel
                || self.replay_proof_ops < other.replay_proof_ops)
    }

    #[inline]
    pub const fn objective_key(self) -> (u64, u64, u64, u64) {
        (
            self.cert_prod_fuel,
            self.holb_bytes,
            self.check_fuel,
            self.replay_proof_ops,
        )
    }

    /// Encodes this proof-cost vector together with search/rollout accounting into a
    /// `ScoreRecord` without modifying Layer 1's locked `ScoreRecord` schema.
    #[allow(clippy::too_many_arguments)]
    pub fn to_score_record(
        self,
        module_hash: Hash,
        split: &str,
        solved: u64,
        total: u64,
        search_fuel: u64,
        rollout_fuel: u64,
        wall_ns: u64,
        label: &str,
    ) -> ScoreRecord {
        let note = format!(
            "pr30_proof_v1|label={}|cert_prod_fuel={}|holb_bytes={}|check_fuel={}|replay_proof_ops={}|search_fuel={}|rollout_fuel={}",
            label.replace('|', "_"),
            self.cert_prod_fuel,
            self.holb_bytes,
            self.check_fuel,
            self.replay_proof_ops,
            search_fuel,
            rollout_fuel,
        );
        ScoreRecord {
            module_hash,
            split: split.to_owned(),
            solved,
            total,
            search_fuel,
            cert_prod_fuel: self.cert_prod_fuel,
            check_fuel: self.check_fuel,
            archive_fuel: self.holb_bytes,
            install_fuel: self.replay_proof_ops,
            wall_ns,
            note,
        }
    }

    /// Extracts first-class `ProofCostMetrics` from a PR-30 or PR-19 `ScoreRecord`.
    pub fn from_score_record(score: &ScoreRecord) -> Result<Self, String> {
        if score.note.starts_with("pr30_proof_v1|") {
            let mut out = Self::ZERO;
            let mut seen = 0u8;
            for field in score.note.split('|').skip(1) {
                let (k, v) = field
                    .split_once('=')
                    .ok_or_else(|| format!("malformed pr30 proof field `{field}`"))?;
                match k {
                    "cert_prod_fuel" => {
                        out.cert_prod_fuel = parse_u64(k, v)?;
                        seen |= 1 << 0;
                    }
                    "holb_bytes" => {
                        out.holb_bytes = parse_u64(k, v)?;
                        seen |= 1 << 1;
                    }
                    "check_fuel" => {
                        out.check_fuel = parse_u64(k, v)?;
                        seen |= 1 << 2;
                    }
                    "replay_proof_ops" => {
                        out.replay_proof_ops = parse_u64(k, v)?;
                        seen |= 1 << 3;
                    }
                    "label" | "search_fuel" | "rollout_fuel" => {}
                    other => return Err(format!("unknown pr30 proof field `{other}`")),
                }
            }
            if seen != 0x0f {
                return Err(format!("incomplete pr30 proof metrics (mask 0x{seen:x})"));
            }
            if score.cert_prod_fuel != out.cert_prod_fuel
                || score.check_fuel != out.check_fuel
                || score.archive_fuel != out.holb_bytes
                || score.install_fuel != out.replay_proof_ops
            {
                return Err(
                    "pr30 ScoreRecord numeric fields disagree with structured note".to_owned(),
                );
            }
            return Ok(out);
        }
        if score.split == PROOF_COST_SPLIT {
            let acc = ProofVsExecutionAccounting::from_score_record(score)?;
            return Ok(Self::from_accounting(&acc));
        }
        Ok(Self {
            cert_prod_fuel: score.cert_prod_fuel,
            holb_bytes: score.archive_fuel,
            check_fuel: score.check_fuel,
            replay_proof_ops: score.install_fuel.max(score.check_fuel),
        })
    }
}

/// First-class utility weights penalizing proof generation, `.holb` size, and kernel replay
/// costs alongside runtime fuel and code size in `DeploymentUtility`.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct ProofCostWeights {
    pub cert_prod_fuel_weight: i64,
    pub holb_bytes_weight: i64,
    pub check_fuel_weight: i64,
    pub replay_proof_ops_weight: i64,
}

impl ProofCostWeights {
    pub const ZERO: Self = Self {
        cert_prod_fuel_weight: 0,
        holb_bytes_weight: 0,
        check_fuel_weight: 0,
        replay_proof_ops_weight: 0,
    };

    pub const fn balanced() -> Self {
        Self {
            cert_prod_fuel_weight: 2,
            holb_bytes_weight: 1,
            check_fuel_weight: 3,
            replay_proof_ops_weight: 4,
        }
    }

    pub const fn proof_tight() -> Self {
        Self {
            cert_prod_fuel_weight: 8,
            holb_bytes_weight: 2,
            check_fuel_weight: 10,
            replay_proof_ops_weight: 12,
        }
    }

    #[inline]
    pub const fn is_zero(self) -> bool {
        self.cert_prod_fuel_weight == 0
            && self.holb_bytes_weight == 0
            && self.check_fuel_weight == 0
            && self.replay_proof_ops_weight == 0
    }

    #[inline]
    pub const fn penalty(self, proof: &ProofCostMetrics) -> i128 {
        let p_gen =
            (proof.cert_prod_fuel as i128).saturating_mul(self.cert_prod_fuel_weight as i128);
        let p_bytes = (proof.holb_bytes as i128).saturating_mul(self.holb_bytes_weight as i128);
        let p_check = (proof.check_fuel as i128).saturating_mul(self.check_fuel_weight as i128);
        let p_ops =
            (proof.replay_proof_ops as i128).saturating_mul(self.replay_proof_ops_weight as i128);
        p_gen
            .saturating_add(p_bytes)
            .saturating_add(p_check)
            .saturating_add(p_ops)
    }
}

/// Proof generation cost incurred by an archive producer/prover (distinct from
/// `DetVm` execution fuel and kernel replay cost).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct ProofGenCost {
    /// Rewrite, tactic, and proof-construction operations executed to build the `.holb` proof.
    pub cert_prod_ops: u64,
    /// Wall-clock nanoseconds spent generating the `.holb` proof.
    pub cert_prod_ns: u64,
    /// Number of previously admitted theory theorems cited via `ProofOp::RefThm`.
    pub ref_thm_count: u64,
}

/// Proof verification / replay cost incurred by `holw-core` (`Core::admit` / `Core::replay`),
/// tracked strictly separately from `DetVm` execution fuel.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct ProofReplayCost {
    /// Exact number of `ProofOp` steps verified by the HOL-W kernel (0 if an existing ledger entry was reused).
    pub replay_proof_ops: u64,
    /// Exact serialized `.holb` proof size in bytes (0 if an existing ledger entry was reused).
    pub holb_bytes: u64,
    /// Wall-clock nanoseconds spent verifying or replaying the `.holb` proof in `Core`.
    pub replay_ns: u64,
    /// True when an already-admitted ledger entry was reused instead of appending a competing proof.
    pub reused_existing_entry: bool,
}

/// Execution-only `DetVm` fuel metrics (strictly disjoint from proof generation and replay costs).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct ExecutionFuelCost {
    /// Total `DetVm` execution fuel consumed running the compiled `.wasm` module on its workload.
    pub detvm_exec_fuel: u64,
    /// Peak per-input `DetVm` execution fuel.
    pub peak_exec_fuel: u64,
    /// Emitted `.wasm` module size in bytes (0 for purely symbolic theory theorems).
    pub wasm_bytes: u64,
}

/// Unified PR-19 accounting record separating proof generation, `.holb` replay,
/// and `DetVm` execution fuel.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct ProofVsExecutionAccounting {
    pub producer: String,
    pub subject_hash: Hash,
    pub proof_gen: ProofGenCost,
    pub proof_replay: ProofReplayCost,
    pub execution: ExecutionFuelCost,
}

impl ProofVsExecutionAccounting {
    /// Serializes this record into a `ScoreRecord` stored in CAS `scores.jsonl`
    /// without altering Layer 1's `ScoreRecord` schema.
    pub fn to_score_record(&self) -> ScoreRecord {
        let note = format!(
            "pr19_cost_v1|producer={}|cert_prod_ops={}|cert_prod_ns={}|ref_thm_count={}|replay_proof_ops={}|holb_bytes={}|replay_ns={}|reused={}|detvm_exec_fuel={}|peak_exec_fuel={}|wasm_bytes={}",
            self.producer.replace('|', "_"),
            self.proof_gen.cert_prod_ops,
            self.proof_gen.cert_prod_ns,
            self.proof_gen.ref_thm_count,
            self.proof_replay.replay_proof_ops,
            self.proof_replay.holb_bytes,
            self.proof_replay.replay_ns,
            u8::from(self.proof_replay.reused_existing_entry),
            self.execution.detvm_exec_fuel,
            self.execution.peak_exec_fuel,
            self.execution.wasm_bytes,
        );
        ScoreRecord {
            module_hash: self.subject_hash,
            split: PROOF_COST_SPLIT.to_owned(),
            solved: u64::from(!self.proof_replay.reused_existing_entry),
            total: 1,
            // Keep DetVm execution fuel separate from proof-generation and replay-check fields.
            search_fuel: self.execution.detvm_exec_fuel,
            cert_prod_fuel: self.proof_gen.cert_prod_ops,
            check_fuel: self.proof_replay.replay_proof_ops,
            archive_fuel: self.proof_replay.holb_bytes,
            install_fuel: self.proof_gen.ref_thm_count,
            wall_ns: self
                .proof_gen
                .cert_prod_ns
                .saturating_add(self.proof_replay.replay_ns),
            note,
        }
    }

    /// Parses a `ProofVsExecutionAccounting` back from a `ScoreRecord`.
    pub fn from_score_record(score: &ScoreRecord) -> Result<Self, String> {
        if score.split != PROOF_COST_SPLIT {
            return Err(format!(
                "unexpected score split `{}` (expected `{PROOF_COST_SPLIT}`)",
                score.split
            ));
        }
        let mut parts = score.note.split('|');
        let tag = parts.next().ok_or_else(|| "empty proof cost note".to_owned())?;
        if tag != "pr19_cost_v1" {
            return Err(format!("unexpected proof cost tag `{tag}`"));
        }
        let mut out = Self {
            subject_hash: score.module_hash,
            ..Self::default()
        };
        let mut seen = 0u32;
        for field in parts {
            let (k, v) = field
                .split_once('=')
                .ok_or_else(|| format!("malformed proof cost field `{field}`"))?;
            match k {
                "producer" => {
                    out.producer = v.to_owned();
                    seen |= 1 << 0;
                }
                "cert_prod_ops" => {
                    out.proof_gen.cert_prod_ops = parse_u64(k, v)?;
                    seen |= 1 << 1;
                }
                "cert_prod_ns" => {
                    out.proof_gen.cert_prod_ns = parse_u64(k, v)?;
                    seen |= 1 << 2;
                }
                "ref_thm_count" => {
                    out.proof_gen.ref_thm_count = parse_u64(k, v)?;
                    seen |= 1 << 3;
                }
                "replay_proof_ops" => {
                    out.proof_replay.replay_proof_ops = parse_u64(k, v)?;
                    seen |= 1 << 4;
                }
                "holb_bytes" => {
                    out.proof_replay.holb_bytes = parse_u64(k, v)?;
                    seen |= 1 << 5;
                }
                "replay_ns" => {
                    out.proof_replay.replay_ns = parse_u64(k, v)?;
                    seen |= 1 << 6;
                }
                "reused" => {
                    out.proof_replay.reused_existing_entry = match v {
                        "0" => false,
                        "1" => true,
                        _ => return Err(format!("invalid reused flag `{v}`")),
                    };
                    seen |= 1 << 7;
                }
                "detvm_exec_fuel" => {
                    out.execution.detvm_exec_fuel = parse_u64(k, v)?;
                    seen |= 1 << 8;
                }
                "peak_exec_fuel" => {
                    out.execution.peak_exec_fuel = parse_u64(k, v)?;
                    seen |= 1 << 9;
                }
                "wasm_bytes" => {
                    out.execution.wasm_bytes = parse_u64(k, v)?;
                    seen |= 1 << 10;
                }
                other => return Err(format!("unknown proof cost field `{other}`")),
            }
        }
        if seen != 0x7ff {
            return Err(format!("incomplete proof cost record (mask 0x{seen:x})"));
        }
        Ok(out)
    }
}

fn parse_u64(k: &str, v: &str) -> Result<u64, String> {
    v.parse::<u64>()
        .map_err(|_| format!("invalid u64 `{v}` for proof cost field `{k}`"))
}

/// Comparison of inline derivation proof costs versus `RefThm`-reusing proof costs
/// for the same canonical theorem conclusion.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ProofReuseDelta {
    pub inline_replay_ops: u64,
    pub reused_replay_ops: u64,
    pub inline_holb_bytes: u64,
    pub reused_holb_bytes: u64,
    pub inline_detvm_exec_fuel: u64,
    pub reused_detvm_exec_fuel: u64,
}

impl ProofReuseDelta {
    pub fn compare(
        inline: &ProofVsExecutionAccounting,
        reused: &ProofVsExecutionAccounting,
    ) -> Self {
        Self {
            inline_replay_ops: inline.proof_replay.replay_proof_ops,
            reused_replay_ops: reused.proof_replay.replay_proof_ops,
            inline_holb_bytes: inline.proof_replay.holb_bytes,
            reused_holb_bytes: reused.proof_replay.holb_bytes,
            inline_detvm_exec_fuel: inline.execution.detvm_exec_fuel,
            reused_detvm_exec_fuel: reused.execution.detvm_exec_fuel,
        }
    }

    pub fn proof_ops_saved(&self) -> i64 {
        self.inline_replay_ops as i64 - self.reused_replay_ops as i64
    }

    pub fn holb_bytes_saved(&self) -> i64 {
        self.inline_holb_bytes as i64 - self.reused_holb_bytes as i64
    }

    pub fn strictly_reduces_replay_ops(&self) -> bool {
        self.reused_replay_ops < self.inline_replay_ops
    }

    pub fn strictly_reduces_holb_bytes(&self) -> bool {
        self.reused_holb_bytes < self.inline_holb_bytes
    }

    /// Confirms DetVm execution fuel remained unchanged while proof replay cost shrank.
    pub fn execution_fuel_unchanged(&self) -> bool {
        self.inline_detvm_exec_fuel == self.reused_detvm_exec_fuel
    }
}

#[cfg(test)]
mod tests {
    use super::{
        ExecutionFuelCost, ProofGenCost, ProofReplayCost, ProofReuseDelta,
        ProofVsExecutionAccounting,
    };

    #[test]
    fn proof_cost_round_trips_and_separates_execution_fuel() {
        let inline = ProofVsExecutionAccounting {
            producer: "inline_prover".to_owned(),
            subject_hash: [0x11; 32],
            proof_gen: ProofGenCost {
                cert_prod_ops: 620,
                cert_prod_ns: 450_000,
                ref_thm_count: 0,
            },
            proof_replay: ProofReplayCost {
                replay_proof_ops: 620,
                holb_bytes: 18_400,
                replay_ns: 320_000,
                reused_existing_entry: false,
            },
            execution: ExecutionFuelCost {
                detvm_exec_fuel: 24,
                peak_exec_fuel: 3,
                wasm_bytes: 41,
            },
        };
        let reused = ProofVsExecutionAccounting {
            producer: "normalizer_ref_thm".to_owned(),
            subject_hash: [0x11; 32],
            proof_gen: ProofGenCost {
                cert_prod_ops: 112,
                cert_prod_ns: 95_000,
                ref_thm_count: 3,
            },
            proof_replay: ProofReplayCost {
                replay_proof_ops: 112,
                holb_bytes: 3_200,
                replay_ns: 80_000,
                reused_existing_entry: false,
            },
            execution: ExecutionFuelCost {
                detvm_exec_fuel: 24,
                peak_exec_fuel: 3,
                wasm_bytes: 41,
            },
        };

        let score = reused.to_score_record();
        assert_eq!(score.cert_prod_fuel, 112);
        assert_eq!(score.check_fuel, 112);
        assert_eq!(score.archive_fuel, 3_200);
        assert_eq!(score.search_fuel, 24);
        let decoded = ProofVsExecutionAccounting::from_score_record(&score).expect("round-trip");
        assert_eq!(decoded, reused);

        let delta = ProofReuseDelta::compare(&inline, &reused);
        assert!(delta.strictly_reduces_replay_ops());
        assert!(delta.strictly_reduces_holb_bytes());
        assert!(delta.execution_fuel_unchanged());
        assert_eq!(delta.proof_ops_saved(), 508);
        assert_eq!(delta.holb_bytes_saved(), 15_200);
    }

    #[test]
    fn pr30_proof_cost_metrics_score_record_round_trip_and_weights() {
        use super::{ProofCostMetrics, ProofCostWeights, JOINT_COMPILE_COST_SPLIT};

        let cheap = ProofCostMetrics::new(120, 4_200, 110, 110);
        let heavy = ProofCostMetrics::new(4_500, 92_000, 4_400, 4_400);
        assert!(cheap.dominates(heavy));
        assert!(!heavy.dominates(cheap));

        let score = cheap.to_score_record(
            [0x22; 32],
            JOINT_COMPILE_COST_SPLIT,
            1,
            1,
            50,
            15,
            12_000,
            "joint_fragment",
        );
        assert_eq!(score.cert_prod_fuel, 120);
        assert_eq!(score.archive_fuel, 4_200);
        assert_eq!(score.check_fuel, 110);
        assert_eq!(score.install_fuel, 110);

        let decoded = ProofCostMetrics::from_score_record(&score).expect("decode pr30 score");
        assert_eq!(decoded, cheap);

        let w = ProofCostWeights::balanced();
        assert!(w.penalty(&cheap) < w.penalty(&heavy));
        assert_eq!(ProofCostWeights::ZERO.penalty(&heavy), 0);
    }
}
