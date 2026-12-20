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
}
