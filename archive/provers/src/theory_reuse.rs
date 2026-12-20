//! Theory-backed `RefThm` reuse, existing ledger-entry reuse, and separate
//! proof-cost vs `DetVm` execution-fuel accounting (PR-19).

use std::time::Instant;

use archive_policy::{
    ExecutionFuelCost, ProofGenCost, ProofReplayCost, ProofVsExecutionAccounting,
};
use archive_theories::rewrites::{
    admit_rewrite_theory_package, discover_admitted_rewrite_rules, one_unit_lhs,
    wrap_identity_5_lhs, zero_noise_lhs, RewriteRuleEntry, RewriteTheoryHashes, TheoremPortStatus,
    TheoryAluExpr, PR10_LEAN_ONLY_THEOREMS,
};
use holw_core::core::{Core, CoreError};
use holw_core::hol::HolError;
use holw_core::relation::{AdmitEntry, Relationship, ALLOWED_FOUNDATIONAL_AXIOMS};
use holw_core::sha256::Hash;

use crate::wasm_rewrite::{
    expected_symbolic_rewrite_thm_hash, prove_extracted_rewrite, ExtractedRewrite, ProverBudget,
    ProverOutcome, RewriteProofArtifact, WrappingI32Expr,
};

/// Converts an optimizer-independent `TheoryAluExpr` into `WrappingI32Expr`.
pub fn wrapping_i32_from_theory_expr(expr: &TheoryAluExpr) -> WrappingI32Expr {
    match expr {
        TheoryAluExpr::Var(i) => WrappingI32Expr::Var(*i),
        TheoryAluExpr::Const(v) => WrappingI32Expr::Const(*v),
        TheoryAluExpr::BinOp { op, lhs, rhs } => WrappingI32Expr::bin(
            *op,
            wrapping_i32_from_theory_expr(lhs),
            wrapping_i32_from_theory_expr(rhs),
        ),
        TheoryAluExpr::UnaryEqz(a) => {
            WrappingI32Expr::i32_eqz(wrapping_i32_from_theory_expr(a))
        }
    }
}

/// Converts a `WrappingI32Expr` into an optimizer-independent `TheoryAluExpr`.
pub fn theory_expr_from_wrapping_i32(expr: &WrappingI32Expr) -> TheoryAluExpr {
    match expr {
        WrappingI32Expr::Var(i) => TheoryAluExpr::Var(*i),
        WrappingI32Expr::Const(v) => TheoryAluExpr::Const(*v),
        WrappingI32Expr::BinOp { op, lhs, rhs } => TheoryAluExpr::bin(
            *op,
            theory_expr_from_wrapping_i32(lhs),
            theory_expr_from_wrapping_i32(rhs),
        ),
        WrappingI32Expr::UnaryEqz(a) => {
            TheoryAluExpr::unary_eqz(theory_expr_from_wrapping_i32(a))
        }
    }
}

/// Typed descriptor for one admitted closed `.holb` rewrite theorem usable via `RefThm`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TheoryLemmaDescriptor {
    pub name: &'static str,
    pub thm_hash: Hash,
    pub lhs_pattern: WrappingI32Expr,
    pub rhs_pattern: WrappingI32Expr,
    pub binders: Vec<u32>,
}

impl From<&RewriteRuleEntry> for TheoryLemmaDescriptor {
    fn from(entry: &RewriteRuleEntry) -> Self {
        Self {
            name: entry.name,
            thm_hash: entry.thm_hash,
            lhs_pattern: wrapping_i32_from_theory_expr(&entry.lhs),
            rhs_pattern: wrapping_i32_from_theory_expr(&entry.rhs),
            binders: entry.binders.clone(),
        }
    }
}

/// Admitted rewrite theory library ready for reuse by any archive producer via `RefThm`.
#[derive(Debug, Clone)]
pub struct AdmittedTheoryLibrary {
    pub rules: Vec<TheoryLemmaDescriptor>,
    pub hashes: Option<RewriteTheoryHashes>,
}

impl AdmittedTheoryLibrary {
    pub fn find_rule(&self, name: &str) -> Option<&TheoryLemmaDescriptor> {
        self.rules.iter().find(|r| r.name == name)
    }

    pub fn rule_hashes(&self) -> Vec<Hash> {
        self.rules.iter().map(|r| r.thm_hash).collect()
    }
}

/// Admits the PR-19 rewrite theory package into `Core` (idempotently) and returns the
/// typed library of reusable closed `.holb` rewrite rules.
pub fn admit_wrapping_i32_theory_library(core: &mut Core) -> Result<AdmittedTheoryLibrary, CoreError> {
    let hashes = admit_rewrite_theory_package(core)?;
    let rules = hashes
        .rewrite_rules()
        .iter()
        .filter(|r| r.status == TheoremPortStatus::HolbAdmitted)
        .map(TheoryLemmaDescriptor::from)
        .collect();
    Ok(AdmittedTheoryLibrary {
        rules,
        hashes: Some(hashes),
    })
}

/// Discovers previously admitted PR-19 rewrite rules from an existing (replayed) `Core`
/// without mutating the ledger.
pub fn discover_admitted_theory_library(core: &Core) -> Result<AdmittedTheoryLibrary, HolError> {
    let discovered = discover_admitted_rewrite_rules(core)?;
    let rules = discovered.iter().map(TheoryLemmaDescriptor::from).collect();
    Ok(AdmittedTheoryLibrary {
        rules,
        hashes: None,
    })
}

/// Checks whether a symbolic rewrite goal `(\binders. original) = (\binders. extracted)` is
/// already admitted in `Core` under `Relationship::Theorem`.
pub fn lookup_admitted_rewrite_goal(
    core: &Core,
    original: &WrappingI32Expr,
    extracted: &WrappingI32Expr,
    binders: &[u32],
) -> Result<Option<AdmitEntry>, HolError> {
    let expected = expected_symbolic_rewrite_thm_hash(original, extracted, binders)?;
    Ok(find_admitted_theorem_entry(core, &expected))
}

fn find_admitted_theorem_entry(core: &Core, thm_hash: &Hash) -> Option<AdmitEntry> {
    core.entries_by_thm(thm_hash)
        .into_iter()
        .find(|e| {
            e.relationship == Relationship::Theorem
                && (e.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS) == 0
                && core
                    .kernel()
                    .get_thm(thm_hash)
                    .is_some_and(|t| t.hyps.is_empty())
        })
        .cloned()
}

/// Result of proving and admitting (or reusing) a symbolic rewrite theorem from an
/// archive producer, with proof generation and replay costs kept separate from
/// `DetVm` execution fuel.
#[derive(Debug, Clone)]
pub struct ProducerProofResult {
    pub producer: String,
    pub entry: AdmitEntry,
    pub reused_existing_entry: bool,
    pub used_theory_lemmas: Vec<Hash>,
    pub artifact: RewriteProofArtifact,
    pub accounting: ProofVsExecutionAccounting,
}

/// Reconstructs an extracted rewrite into a `.holb` proof using `ProofOp::RefThm`
/// for any registered theory lemmas, and admits it into `Core` — or reuses the
/// existing ledger entry without appending a competing proof when the goal theorem
/// is already admitted.
pub fn prove_and_admit_rewrite_with_reuse(
    core: &mut Core,
    producer_name: &str,
    rewrite: &ExtractedRewrite,
    budget: ProverBudget,
    execution_cost: ExecutionFuelCost,
) -> Result<ProducerProofResult, String> {
    let t_gen = Instant::now();
    let artifact = match prove_extracted_rewrite(rewrite, budget) {
        ProverOutcome::Proved(art) => art,
        ProverOutcome::Unknown(msg) => {
            return Err(format!("producer `{producer_name}` prover unknown: {msg}"));
        }
        ProverOutcome::Timeout => {
            return Err(format!("producer `{producer_name}` prover timeout"));
        }
    };
    let cert_prod_ns = t_gen.elapsed().as_nanos().min(u64::MAX as u128) as u64;
    let cert_prod_ops = artifact.proof_op_count as u64;
    let ref_thm_count = artifact.used_prior_lemmas.len() as u64;

    // If this exact canonical goal theorem is already admitted under `Relationship::Theorem`,
    // reuse the existing ledger entry instead of appending a competing proof!
    if let Some(existing) = find_admitted_theorem_entry(core, &artifact.expected_thm_hash) {
        let accounting = ProofVsExecutionAccounting {
            producer: producer_name.to_owned(),
            subject_hash: existing.thm_hash,
            proof_gen: ProofGenCost {
                cert_prod_ops,
                cert_prod_ns,
                ref_thm_count,
            },
            proof_replay: ProofReplayCost {
                replay_proof_ops: 0,
                holb_bytes: 0,
                replay_ns: 0,
                reused_existing_entry: true,
            },
            execution: execution_cost,
        };
        return Ok(ProducerProofResult {
            producer: producer_name.to_owned(),
            entry: existing,
            reused_existing_entry: true,
            used_theory_lemmas: artifact.used_prior_lemmas.clone(),
            artifact,
            accounting,
        });
    }

    let t_replay = Instant::now();
    let entry = core
        .admit(&artifact.holb, Relationship::Theorem)
        .map_err(|e| format!("Core::admit for `{producer_name}` failed: {e}"))?;
    let replay_ns = t_replay.elapsed().as_nanos().min(u64::MAX as u128) as u64;

    if entry.thm_hash != artifact.expected_thm_hash {
        return Err(format!(
            "admitted theorem hash mismatch for producer `{producer_name}`"
        ));
    }
    if (entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS) != 0 {
        return Err(format!(
            "forbidden axiom bits 0x{:x} for producer `{producer_name}`",
            entry.used_axioms
        ));
    }

    let accounting = ProofVsExecutionAccounting {
        producer: producer_name.to_owned(),
        subject_hash: entry.thm_hash,
        proof_gen: ProofGenCost {
            cert_prod_ops,
            cert_prod_ns,
            ref_thm_count,
        },
        proof_replay: ProofReplayCost {
            replay_proof_ops: artifact.proof_op_count as u64,
            holb_bytes: artifact.holb.len() as u64,
            replay_ns,
            reused_existing_entry: false,
        },
        execution: execution_cost,
    };

    Ok(ProducerProofResult {
        producer: producer_name.to_owned(),
        entry,
        reused_existing_entry: false,
        used_theory_lemmas: artifact.used_prior_lemmas.clone(),
        artifact,
        accounting,
    })
}

/// Builds the canonical PR-19 composite wrapping-`i32` benchmark expression that
/// simplifies to `x` using multiple occurrences of `wrap_identity_5`,
/// `zero_noise_elim`, and `one_unit_elim`.
pub fn benchmark_composite_wrapping_i32_expr() -> WrappingI32Expr {
    let wrap = |inner: WrappingI32Expr| -> WrappingI32Expr {
        let pat = wrapping_i32_from_theory_expr(&wrap_identity_5_lhs());
        let mut env = std::collections::BTreeMap::new();
        env.insert(0, inner);
        pat.substitute(&env)
    };
    let znoise = |inner: WrappingI32Expr| -> WrappingI32Expr {
        let pat = wrapping_i32_from_theory_expr(&zero_noise_lhs());
        let mut env = std::collections::BTreeMap::new();
        env.insert(0, inner);
        pat.substitute(&env)
    };
    let ounit = |inner: WrappingI32Expr| -> WrappingI32Expr {
        let pat = wrapping_i32_from_theory_expr(&one_unit_lhs());
        let mut env = std::collections::BTreeMap::new();
        env.insert(0, inner);
        pat.substitute(&env)
    };

    let x = WrappingI32Expr::var(0);
    // 7 `wrap_identity_5` layers + 2 `zero_noise_elim` branches + 2 `one_unit_elim` branches.
    let core_chain = wrap(wrap(wrap(x.clone())));
    let stage1 = WrappingI32Expr::i32_mul(
        WrappingI32Expr::i32_add(core_chain, znoise(x.clone())),
        ounit(x.clone()),
    );
    let stage2 = wrap(wrap(WrappingI32Expr::i32_add(stage1, znoise(wrap(x.clone())))));
    WrappingI32Expr::i32_mul(stage2, ounit(wrap(x)))
}

/// Returns the PR-10 Lean-only universal `Prog2` theorem inventory (explicitly not
/// ported to `.holb`).
pub fn pr10_lean_only_inventory() -> &'static [archive_theories::rewrites::ExternalTheoremStatus] {
    PR10_LEAN_ONLY_THEOREMS
}
