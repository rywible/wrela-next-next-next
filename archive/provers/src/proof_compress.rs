//! Post-hoc `.holb` proof compression and strict soundness verification (PR-30).
//!
//! Compresses existing `.holb` proofs into strictly shorter `.holb` derivations
//! without mutating historical `ledger.jsonl` hashes, using:
//! 1. Reaching-definitions dead `ProofOp` elimination (remapping `ThmId`s and
//!    preserving all side-effecting `DefConst` / `DefType` declarations),
//! 2. Forward CSE deduplication of pure `ProofOp`s (`RefThm`, `Refl`, `Beta`,
//!    `FoundationalAxiom`, `WasmEval`, and structural derivation nodes) plus
//!    safe peephole simplifications (`Trans`/`EqMp` with `Refl`, empty/identity
//!    `InstTerm`/`InstType`, and `MkComb(Refl(f), Refl(a)) -> Refl(App(f, a))`),
//! 3. Semantic whole-proof replacement via already-admitted `DefConst`
//!    abstractions, `LemmaLibrary` `RefThm` proofs, PR-29 certified decision
//!    procedures, or caller-supplied shorter derivations.
//!
//! Every compressed derivation is verified by `verify_compressed_proof` against
//! a pre-entry `holw_core::hol::Kernel`, strictly enforcing:
//! - bit-identical canonical `thm_hash`,
//! - zero added hypotheses (`hyps.is_empty()`),
//! - zero axiom widening (`(compressed_axioms & !original_axioms) == 0` AND
//!   `(compressed_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS) == 0`),
//! - zero circular `RefThm` self-citations,
//! - preservation of required `Relationship` spec dependencies, and
//! - byte-for-byte unchanged historical `ledger.jsonl` hashes on disk.

use std::collections::{BTreeMap, HashMap};
use std::fmt;
use std::fs;
use std::path::Path;
use std::time::Instant;

use archive_policy::ProofCostMetrics;
use archive_prelude::admit_prelude;
use archive_theories::deciders::DeciderTheoryHashes;
use holw_core::core::Core;
use holw_core::hol::{
    AxiomSet, FoundationalAxiomKind, HolArena, HolError, Kernel, ProofOp, TermId, TermKind,
    TypeId, CONST_WASM_STEP, MAX_AST_DEPTH,
};
use holw_core::holb::{decode_holb, encode_holb};
use holw_core::relation::{AdmitEntry, Relationship, ALLOWED_FOUNDATIONAL_AXIOMS};
use holw_core::sha256::{sha256, to_hex, Hash};
use holw_core::wasm_axioms::SymbolicAluOp;

use crate::deciders::{
    prove_mask_xor_bv8_equiv_certified, prove_quad_poly_mod32_equiv_certified,
    prove_xor_affine_bv8_equiv_certified, Bv8Expr, CertifiedDecisionProcedure, FragmentKind,
    QuadZ32Expr,
};
use crate::def_compress::{prove_expr_with_def_consts, DefConstAbstraction};
use crate::proof_search::{
    search_proof_levin, LemmaLibrary, LevinSearchBudget, ProofGoal, ProofSearchOutcome,
};
use crate::seats::{
    expected_io_table_spec_thm_hash, prove_io_table_implements, prove_io_table_resource_bound,
    prove_io_table_spec_def,
};
use crate::wasm_rewrite::{expected_symbolic_rewrite_thm_hash, WrappingI32Expr};

/// Split label recorded in `scores.jsonl` for post-hoc proof compression records.
pub const PROOF_COMPRESS_SPLIT: &str = "pr30_proof_compress";

/// Sidecar directory inside a CAS store holding verified compressed `.holb` blobs
/// without mutating `blobs/` or historical `ledger.jsonl`.
pub const COMPRESSED_BLOBS_DIR: &str = "compressed_blobs";

/// Strategy that produced the shortest verified `.holb` proof for an entry.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum CompressionStrategy {
    Unchanged,
    DeadOpAndCse,
    DefConstReplacement,
    RefThmLemmaReplacement,
    CertifiedDeciderReplacement,
    CandidateProofReplacement,
}

impl CompressionStrategy {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Unchanged => "unchanged",
            Self::DeadOpAndCse => "dead_op_and_cse",
            Self::DefConstReplacement => "def_const_replacement",
            Self::RefThmLemmaReplacement => "ref_thm_lemma_replacement",
            Self::CertifiedDeciderReplacement => "certified_decider_replacement",
            Self::CandidateProofReplacement => "candidate_proof_replacement",
        }
    }
}

/// Strict safety-invariant rejections from `verify_compressed_proof` or corpus compression.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CompressionError {
    AddedHypotheses {
        hyp_count: usize,
    },
    AxiomWidening {
        original_axioms: u32,
        compressed_axioms: u32,
        widened_bits: u32,
        detail: String,
    },
    ThmHashMismatch {
        expected: Hash,
        actual: Hash,
    },
    CircularRefThm {
        thm_hash: Hash,
    },
    MissingRequiredSpecDep {
        spec_hash: Hash,
    },
    HistoricalLedgerMutated {
        before: Hash,
        after: Hash,
    },
    KernelVerificationFailed(String),
    DecodeError(String),
    IoError(String),
}

impl fmt::Display for CompressionError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::AddedHypotheses { hyp_count } => write!(
                f,
                "compressed proof rejected: introduced {hyp_count} open hypothesis(es)"
            ),
            Self::AxiomWidening {
                original_axioms,
                compressed_axioms,
                widened_bits,
                detail,
            } => write!(
                f,
                "compressed proof rejected: axiom widening original=0x{original_axioms:x} compressed=0x{compressed_axioms:x} widened=0x{widened_bits:x} ({detail})"
            ),
            Self::ThmHashMismatch { expected, actual } => write!(
                f,
                "compressed proof rejected: thm_hash mismatch expected={} actual={}",
                to_hex(expected),
                to_hex(actual)
            ),
            Self::CircularRefThm { thm_hash } => write!(
                f,
                "compressed proof rejected: circular self-citation RefThm({})",
                to_hex(thm_hash)
            ),
            Self::MissingRequiredSpecDep { spec_hash } => write!(
                f,
                "compressed proof rejected: missing required spec dependency {}",
                to_hex(spec_hash)
            ),
            Self::HistoricalLedgerMutated { before, after } => write!(
                f,
                "historical ledger.jsonl mutated: before={} after={}",
                to_hex(before),
                to_hex(after)
            ),
            Self::KernelVerificationFailed(msg) => {
                write!(f, "compressed proof failed HOL-W kernel verification: {msg}")
            }
            Self::DecodeError(msg) => write!(f, "failed to decode .holb: {msg}"),
            Self::IoError(msg) => write!(f, "I/O error: {msg}"),
        }
    }
}

impl std::error::Error for CompressionError {}

/// Immutable historical specification of the original admitted theorem being compressed.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OriginalProofSpec {
    pub thm_hash: Hash,
    pub original_proof_hash: Hash,
    pub original_used_axioms: u32,
    pub required_spec_dep: Option<Hash>,
}

impl OriginalProofSpec {
    pub fn from_entry(entry: &AdmitEntry) -> Self {
        Self {
            thm_hash: entry.thm_hash,
            original_proof_hash: entry.proof_hash,
            original_used_axioms: entry.used_axioms,
            required_spec_dep: entry.relationship.spec_hash(),
        }
    }
}

/// Cryptographically verified compressed `.holb` proof output from `verify_compressed_proof`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifiedCompressedProof {
    pub thm_hash: Hash,
    pub compressed_proof_hash: Hash,
    pub compressed_holb: Vec<u8>,
    pub compressed_proof_ops: usize,
    pub compressed_holb_bytes: usize,
    pub used_axioms: u32,
    pub used_thms: Vec<Hash>,
}

/// Optional semantic replacement aids supplied to post-hoc corpus compression.
#[derive(Debug, Clone, Default)]
pub struct CompressionContext {
    /// Admitted PR-28 `DefConstAbstraction`s eligible for `WASM_STEP` proof compression.
    pub def_consts: Vec<DefConstAbstraction>,
    /// Admitted PR-27 `LemmaLibrary` eligible for `RefThm` re-derivation of `WASM_STEP` goals.
    pub lemma_library: LemmaLibrary,
    /// Optional PR-29 decider theory hashes + certified procedures for replacing brute-force proofs.
    pub decider_hashes: Option<DeciderTheoryHashes>,
    pub decider_procs: Vec<CertifiedDecisionProcedure>,
    /// Optional explicit shorter `.holb` candidates keyed by target `thm_hash`.
    pub shorter_candidates: BTreeMap<Hash, Vec<u8>>,
    /// Optional target `Bv8Expr` pairs keyed by `C_EQUIV_BV8` `thm_hash`.
    pub bv8_targets: BTreeMap<Hash, (Bv8Expr, Bv8Expr)>,
    /// Optional target `QuadZ32Expr` pairs keyed by `C_EQUIV_Z32` `thm_hash`.
    pub quad_z32_targets: BTreeMap<Hash, (QuadZ32Expr, QuadZ32Expr)>,
}

/// Per-entry before/after compression record.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompressedEntryRecord {
    pub entry_id: u64,
    pub thm_hash: Hash,
    pub original_proof_hash: Hash,
    pub compressed_proof_hash: Hash,
    pub original_proof_ops: usize,
    pub compressed_proof_ops: usize,
    pub original_holb_bytes: usize,
    pub compressed_holb_bytes: usize,
    pub original_used_axioms: u32,
    pub compressed_used_axioms: u32,
    pub strategy: CompressionStrategy,
    pub compressed_holb: Vec<u8>,
}

impl CompressedEntryRecord {
    #[inline]
    pub fn proof_ops_saved(&self) -> usize {
        self.original_proof_ops
            .saturating_sub(self.compressed_proof_ops)
    }

    #[inline]
    pub fn holb_bytes_saved(&self) -> usize {
        self.original_holb_bytes
            .saturating_sub(self.compressed_holb_bytes)
    }

    #[inline]
    pub fn improved(&self) -> bool {
        self.compressed_proof_ops < self.original_proof_ops
            || (self.compressed_proof_ops == self.original_proof_ops
                && self.compressed_holb_bytes < self.original_holb_bytes)
    }
}

/// Aggregate result of post-hoc proof compression over a corpus or CAS store.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CorpusCompressionReport {
    pub total_entries: usize,
    pub compressed_entries: usize,
    pub original_total_proof_ops: u64,
    pub compressed_total_proof_ops: u64,
    pub original_total_holb_bytes: u64,
    pub compressed_total_holb_bytes: u64,
    pub all_thm_hashes_bit_identical: bool,
    pub ledger_sha256_before: Option<Hash>,
    pub ledger_sha256_after: Option<Hash>,
    pub ledger_unchanged: bool,
    pub entry_reports: Vec<CompressedEntryRecord>,
}

impl CorpusCompressionReport {
    #[inline]
    pub fn proof_ops_saved(&self) -> u64 {
        self.original_total_proof_ops
            .saturating_sub(self.compressed_total_proof_ops)
    }

    #[inline]
    pub fn holb_bytes_saved(&self) -> u64 {
        self.original_total_holb_bytes
            .saturating_sub(self.compressed_total_holb_bytes)
    }

    #[inline]
    pub fn strictly_reduced_proof_ops(&self) -> bool {
        self.compressed_total_proof_ops < self.original_total_proof_ops
    }

    #[inline]
    pub fn strictly_reduced_holb_bytes(&self) -> bool {
        self.compressed_total_holb_bytes < self.original_total_holb_bytes
    }

    /// Reconstructs `(AdmitEntry, compressed_holb)` pairs with updated `proof_hash`
    /// for clean-slate replay benchmarking in a fresh `Core` (never mutating the historical ledger).
    pub fn compressed_replay_pairs(
        &self,
        original_entries: &[AdmitEntry],
    ) -> Vec<(AdmitEntry, Vec<u8>)> {
        original_entries
            .iter()
            .zip(self.entry_reports.iter())
            .map(|(orig, rep)| {
                let mut e = orig.clone();
                e.proof_hash = rep.compressed_proof_hash;
                e.used_axioms = rep.compressed_used_axioms;
                (e, rep.compressed_holb.clone())
            })
            .collect()
    }
}

/// Release/debug timing report comparing clean-slate `Core::replay` wall time
/// before vs after post-hoc proof compression over `runs` interleaved rounds.
#[derive(Debug, Clone, PartialEq)]
pub struct ReplayBenchmarkReport {
    pub runs: usize,
    pub entry_count: usize,
    pub original_proof_ops: u64,
    pub compressed_proof_ops: u64,
    pub original_holb_bytes: u64,
    pub compressed_holb_bytes: u64,
    pub before_ms_samples: Vec<f64>,
    pub after_ms_samples: Vec<f64>,
    pub before_median_ms: f64,
    pub before_min_ms: f64,
    pub before_max_ms: f64,
    pub after_median_ms: f64,
    pub after_min_ms: f64,
    pub after_max_ms: f64,
}

// ============================================================================
// Pass 1 & 2: Peephole + Pure-Op CSE Deduplication + Dead ProofOp Elimination
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum CseKey {
    Refl(TermId),
    Trans(u32, u32),
    MkComb(u32, u32),
    Abs(u32, TypeId, u32),
    Beta(TermId, TermId),
    Assume(TermId),
    EqMp(u32, u32),
    DeductAntisym(u32, u32),
    InstType(Vec<(u16, TypeId)>, u32),
    InstTerm(Vec<(u32, TypeId, TermId)>, u32),
    FoundationalAxiom(FoundationalAxiomKind),
    RefThm(Hash),
    WasmEval(Hash, Vec<u8>, u64),
    WasmBridge(Hash, u64),
    WasmBytes(Hash),
    WasmStepRefl(Hash, u32, u32, u32),
}

fn is_side_effecting(op: &ProofOp) -> bool {
    matches!(op, ProofOp::DefConst { .. } | ProofOp::DefType { .. })
}

fn cse_key_for_op(op: &ProofOp) -> Option<CseKey> {
    match op {
        ProofOp::Refl(t) => Some(CseKey::Refl(*t)),
        ProofOp::Trans(a, b) => Some(CseKey::Trans(*a, *b)),
        ProofOp::MkComb(f, a) => Some(CseKey::MkComb(*f, *a)),
        ProofOp::Abs { fvar_id, ty, thm } => Some(CseKey::Abs(*fvar_id, *ty, *thm)),
        ProofOp::Beta { abs, arg } => Some(CseKey::Beta(*abs, *arg)),
        ProofOp::Assume(t) => Some(CseKey::Assume(*t)),
        ProofOp::EqMp { eq_thm, p_thm } => Some(CseKey::EqMp(*eq_thm, *p_thm)),
        ProofOp::DeductAntisym(a, b) => Some(CseKey::DeductAntisym(*a, *b)),
        ProofOp::InstType { subst, thm } => {
            let mut sorted = subst.clone();
            sorted.sort_unstable_by_key(|&(k, _)| k);
            Some(CseKey::InstType(sorted, *thm))
        }
        ProofOp::InstTerm { subst, thm } => {
            let mut sorted = subst.clone();
            sorted.sort_unstable_by_key(|&(id, ty, _)| (id, ty));
            Some(CseKey::InstTerm(sorted, *thm))
        }
        ProofOp::FoundationalAxiom(k) => Some(CseKey::FoundationalAxiom(*k)),
        ProofOp::RefThm(h) => Some(CseKey::RefThm(*h)),
        ProofOp::WasmEval {
            wasm_hash,
            input_bytes,
            fuel,
        } => Some(CseKey::WasmEval(*wasm_hash, input_bytes.clone(), *fuel)),
        ProofOp::WasmBridge { module_hash, fuel } => Some(CseKey::WasmBridge(*module_hash, *fuel)),
        ProofOp::WasmBytes { module_hash } => Some(CseKey::WasmBytes(*module_hash)),
        ProofOp::WasmStepRefl {
            module_hash,
            func_idx,
            start_pc,
            end_pc,
        } => Some(CseKey::WasmStepRefl(*module_hash, *func_idx, *start_pc, *end_pc)),
        ProofOp::DefConst { .. } | ProofOp::DefType { .. } => None,
    }
}

fn is_identity_inst_term(arena: &HolArena, subst: &[(u32, TypeId, TermId)]) -> bool {
    subst.iter().all(|&(id, ty, repl)| {
        matches!(arena.terms.get(repl), Ok(TermKind::FVar(fid, fty)) if *fid == id && *fty == ty)
    })
}

/// Runs one pass of forward peephole + pure-op CSE deduplication, returning
/// `(new_ops, final_step_index_in_new_ops)`.
fn cse_and_peephole_pass(
    arena: &mut HolArena,
    ops: &[ProofOp],
) -> Result<(Vec<ProofOp>, usize), CompressionError> {
    if ops.is_empty() {
        return Err(CompressionError::DecodeError("empty ProofOp list".to_owned()));
    }
    let mut new_ops: Vec<ProofOp> = Vec::with_capacity(ops.len());
    let mut remap: Vec<u32> = Vec::with_capacity(ops.len());
    let mut seen: HashMap<CseKey, u32> = HashMap::with_capacity(ops.len());

    let get_remap = |idx: u32, remap: &[u32]| -> Result<u32, CompressionError> {
        remap
            .get(idx as usize)
            .copied()
            .ok_or_else(|| CompressionError::DecodeError(format!("invalid ThmId ref {idx}")))
    };

    for (orig_idx, op) in ops.iter().enumerate() {
        let is_last = orig_idx + 1 == ops.len();
        // 1. Remap ThmId operands & apply semantics-preserving peephole rewrites.
        let simplified: Result<ProofOp, u32> = match op {
            ProofOp::Refl(t) => Ok(ProofOp::Refl(*t)),
            ProofOp::Trans(a, b) => {
                let ra = get_remap(*a, &remap)?;
                let rb = get_remap(*b, &remap)?;
                if matches!(new_ops.get(ra as usize), Some(ProofOp::Refl(_))) {
                    Err(rb)
                } else if matches!(new_ops.get(rb as usize), Some(ProofOp::Refl(_))) {
                    Err(ra)
                } else {
                    Ok(ProofOp::Trans(ra, rb))
                }
            }
            ProofOp::MkComb(f, a) => {
                let rf = get_remap(*f, &remap)?;
                let ra = get_remap(*a, &remap)?;
                match (new_ops.get(rf as usize), new_ops.get(ra as usize)) {
                    (Some(ProofOp::Refl(ft)), Some(ProofOp::Refl(at))) => {
                        let app = arena.mk_app(*ft, *at);
                        // Avoid exceeding MAX_AST_DEPTH (safety belt; fallback to MkComb if deep).
                        let depth_ok = matches!(
                            arena.terms.get(app),
                            Ok(TermKind::App(_, _))
                        ) && estimate_term_depth(arena, app, MAX_AST_DEPTH) <= MAX_AST_DEPTH;
                        if depth_ok {
                            Ok(ProofOp::Refl(app))
                        } else {
                            Ok(ProofOp::MkComb(rf, ra))
                        }
                    }
                    _ => Ok(ProofOp::MkComb(rf, ra)),
                }
            }
            ProofOp::Abs { fvar_id, ty, thm } => Ok(ProofOp::Abs {
                fvar_id: *fvar_id,
                ty: *ty,
                thm: get_remap(*thm, &remap)?,
            }),
            ProofOp::Beta { abs, arg } => Ok(ProofOp::Beta {
                abs: *abs,
                arg: *arg,
            }),
            ProofOp::Assume(t) => Ok(ProofOp::Assume(*t)),
            ProofOp::EqMp { eq_thm, p_thm } => {
                let req = get_remap(*eq_thm, &remap)?;
                let rp = get_remap(*p_thm, &remap)?;
                if matches!(new_ops.get(req as usize), Some(ProofOp::Refl(_))) {
                    Err(rp)
                } else {
                    Ok(ProofOp::EqMp {
                        eq_thm: req,
                        p_thm: rp,
                    })
                }
            }
            ProofOp::DeductAntisym(a, b) => Ok(ProofOp::DeductAntisym(
                get_remap(*a, &remap)?,
                get_remap(*b, &remap)?,
            )),
            ProofOp::InstType { subst, thm } => {
                let rt = get_remap(*thm, &remap)?;
                if subst.is_empty() {
                    Err(rt)
                } else {
                    Ok(ProofOp::InstType {
                        subst: subst.clone(),
                        thm: rt,
                    })
                }
            }
            ProofOp::InstTerm { subst, thm } => {
                let rt = get_remap(*thm, &remap)?;
                if subst.is_empty() || is_identity_inst_term(arena, subst) {
                    Err(rt)
                } else {
                    Ok(ProofOp::InstTerm {
                        subst: subst.clone(),
                        thm: rt,
                    })
                }
            }
            ProofOp::DefConst { id, ty_arity, rhs } => Ok(ProofOp::DefConst {
                id: *id,
                ty_arity: *ty_arity,
                rhs: *rhs,
            }),
            ProofOp::DefType {
                ty_id,
                ty_arity,
                abs_id,
                rep_id,
                witness_thm,
            } => Ok(ProofOp::DefType {
                ty_id: *ty_id,
                ty_arity: *ty_arity,
                abs_id: *abs_id,
                rep_id: *rep_id,
                witness_thm: get_remap(*witness_thm, &remap)?,
            }),
            ProofOp::FoundationalAxiom(k) => Ok(ProofOp::FoundationalAxiom(*k)),
            ProofOp::RefThm(h) => Ok(ProofOp::RefThm(*h)),
            ProofOp::WasmEval {
                wasm_hash,
                input_bytes,
                fuel,
            } => Ok(ProofOp::WasmEval {
                wasm_hash: *wasm_hash,
                input_bytes: input_bytes.clone(),
                fuel: *fuel,
            }),
            ProofOp::WasmBridge { module_hash, fuel } => Ok(ProofOp::WasmBridge {
                module_hash: *module_hash,
                fuel: *fuel,
            }),
            ProofOp::WasmBytes { module_hash } => Ok(ProofOp::WasmBytes {
                module_hash: *module_hash,
            }),
            ProofOp::WasmStepRefl {
                module_hash,
                func_idx,
                start_pc,
                end_pc,
            } => Ok(ProofOp::WasmStepRefl {
                module_hash: *module_hash,
                func_idx: *func_idx,
                start_pc: *start_pc,
                end_pc: *end_pc,
            }),
        };

        let mapped_id = match simplified {
            Err(existing_id) => {
                // If this is the final step and a side-effecting op exists after `existing_id`,
                // keep the original op at the end so `existing_id` doesn't get shadowed as final step.
                if is_last
                    && new_ops
                        .iter()
                        .skip(existing_id as usize + 1)
                        .any(is_side_effecting)
                {
                    let id = new_ops.len() as u32;
                    let cloned_op = new_ops[existing_id as usize].clone();
                    if is_side_effecting(&cloned_op) {
                        // Cannot duplicate side-effecting op; fall back to preserving original op remapped.
                        let id_orig = new_ops.len() as u32;
                        new_ops.push(remap_op_verbatim(op, &remap)?);
                        id_orig
                    } else {
                        new_ops.push(cloned_op);
                        id
                    }
                } else {
                    existing_id
                }
            }
            Ok(new_op) => {
                if let Some(key) = cse_key_for_op(&new_op) {
                    if let Some(&existing_id) = seen.get(&key) {
                        if is_last
                            && new_ops
                                .iter()
                                .skip(existing_id as usize + 1)
                                .any(is_side_effecting)
                        {
                            let id = new_ops.len() as u32;
                            new_ops.push(new_op);
                            id
                        } else {
                            existing_id
                        }
                    } else {
                        let id = new_ops.len() as u32;
                        new_ops.push(new_op);
                        seen.insert(key, id);
                        id
                    }
                } else {
                    // Side-effecting DefConst / DefType: always emit verbatim.
                    let id = new_ops.len() as u32;
                    new_ops.push(new_op);
                    id
                }
            }
        };
        remap.push(mapped_id);
    }

    let final_idx = *remap.last().expect("non-empty ops") as usize;
    Ok((new_ops, final_idx))
}

fn remap_op_verbatim(op: &ProofOp, remap: &[u32]) -> Result<ProofOp, CompressionError> {
    let g = |idx: u32| {
        remap
            .get(idx as usize)
            .copied()
            .ok_or_else(|| CompressionError::DecodeError(format!("invalid ThmId ref {idx}")))
    };
    Ok(match op {
        ProofOp::Refl(t) => ProofOp::Refl(*t),
        ProofOp::Trans(a, b) => ProofOp::Trans(g(*a)?, g(*b)?),
        ProofOp::MkComb(f, a) => ProofOp::MkComb(g(*f)?, g(*a)?),
        ProofOp::Abs { fvar_id, ty, thm } => ProofOp::Abs {
            fvar_id: *fvar_id,
            ty: *ty,
            thm: g(*thm)?,
        },
        ProofOp::Beta { abs, arg } => ProofOp::Beta {
            abs: *abs,
            arg: *arg,
        },
        ProofOp::Assume(t) => ProofOp::Assume(*t),
        ProofOp::EqMp { eq_thm, p_thm } => ProofOp::EqMp {
            eq_thm: g(*eq_thm)?,
            p_thm: g(*p_thm)?,
        },
        ProofOp::DeductAntisym(a, b) => ProofOp::DeductAntisym(g(*a)?, g(*b)?),
        ProofOp::InstType { subst, thm } => ProofOp::InstType {
            subst: subst.clone(),
            thm: g(*thm)?,
        },
        ProofOp::InstTerm { subst, thm } => ProofOp::InstTerm {
            subst: subst.clone(),
            thm: g(*thm)?,
        },
        ProofOp::DefConst { id, ty_arity, rhs } => ProofOp::DefConst {
            id: *id,
            ty_arity: *ty_arity,
            rhs: *rhs,
        },
        ProofOp::DefType {
            ty_id,
            ty_arity,
            abs_id,
            rep_id,
            witness_thm,
        } => ProofOp::DefType {
            ty_id: *ty_id,
            ty_arity: *ty_arity,
            abs_id: *abs_id,
            rep_id: *rep_id,
            witness_thm: g(*witness_thm)?,
        },
        ProofOp::FoundationalAxiom(k) => ProofOp::FoundationalAxiom(*k),
        ProofOp::RefThm(h) => ProofOp::RefThm(*h),
        ProofOp::WasmEval {
            wasm_hash,
            input_bytes,
            fuel,
        } => ProofOp::WasmEval {
            wasm_hash: *wasm_hash,
            input_bytes: input_bytes.clone(),
            fuel: *fuel,
        },
        ProofOp::WasmBridge { module_hash, fuel } => ProofOp::WasmBridge {
            module_hash: *module_hash,
            fuel: *fuel,
        },
        ProofOp::WasmBytes { module_hash } => ProofOp::WasmBytes {
            module_hash: *module_hash,
        },
        ProofOp::WasmStepRefl {
            module_hash,
            func_idx,
            start_pc,
            end_pc,
        } => ProofOp::WasmStepRefl {
            module_hash: *module_hash,
            func_idx: *func_idx,
            start_pc: *start_pc,
            end_pc: *end_pc,
        },
    })
}

fn estimate_term_depth(arena: &HolArena, t: TermId, limit: u16) -> u16 {
    fn rec(arena: &HolArena, t: TermId, cur: u16, limit: u16) -> u16 {
        if cur > limit {
            return cur;
        }
        match arena.terms.get(t) {
            Ok(TermKind::App(f, a)) => {
                let df = rec(arena, *f, cur + 1, limit);
                let da = rec(arena, *a, cur + 1, limit);
                df.max(da)
            }
            Ok(TermKind::Abs(_, b)) => rec(arena, *b, cur + 1, limit),
            _ => cur + 1,
        }
    }
    rec(arena, t, 0, limit)
}

/// Backward reaching-definitions dead `ProofOp` elimination from `final_idx` plus
/// all side-effecting `DefConst` / `DefType` steps, remapping `ThmId` operands.
fn dead_op_elimination_pass(
    ops: &[ProofOp],
    final_idx: usize,
) -> Result<Vec<ProofOp>, CompressionError> {
    if ops.is_empty() || final_idx >= ops.len() {
        return Err(CompressionError::DecodeError(
            "invalid final step index for dead op elimination".to_owned(),
        ));
    }

    let mut live = vec![false; ops.len()];
    let mut worklist = Vec::with_capacity(ops.len());
    live[final_idx] = true;
    worklist.push(final_idx);

    for (idx, op) in ops.iter().enumerate() {
        if is_side_effecting(op) && !live[idx] {
            live[idx] = true;
            worklist.push(idx);
        }
    }

    let mark = |dep: u32, live: &mut [bool], wl: &mut Vec<usize>| -> Result<(), CompressionError> {
        let d = dep as usize;
        if d >= ops.len() {
            return Err(CompressionError::DecodeError(format!(
                "out-of-range ThmId {dep} during DCE"
            )));
        }
        if !live[d] {
            live[d] = true;
            wl.push(d);
        }
        Ok(())
    };

    while let Some(idx) = worklist.pop() {
        match &ops[idx] {
            ProofOp::Trans(a, b) | ProofOp::MkComb(a, b) | ProofOp::DeductAntisym(a, b) => {
                mark(*a, &mut live, &mut worklist)?;
                mark(*b, &mut live, &mut worklist)?;
            }
            ProofOp::EqMp { eq_thm, p_thm } => {
                mark(*eq_thm, &mut live, &mut worklist)?;
                mark(*p_thm, &mut live, &mut worklist)?;
            }
            ProofOp::Abs { thm, .. }
            | ProofOp::InstType { thm, .. }
            | ProofOp::InstTerm { thm, .. } => {
                mark(*thm, &mut live, &mut worklist)?;
            }
            ProofOp::DefType { witness_thm, .. } => {
                mark(*witness_thm, &mut live, &mut worklist)?;
            }
            ProofOp::Refl(_)
            | ProofOp::Beta { .. }
            | ProofOp::Assume(_)
            | ProofOp::DefConst { .. }
            | ProofOp::FoundationalAxiom(_)
            | ProofOp::RefThm(_)
            | ProofOp::WasmEval { .. }
            | ProofOp::WasmBridge { .. }
            | ProofOp::WasmBytes { .. }
            | ProofOp::WasmStepRefl { .. } => {}
        }
    }

    let mut old_to_new = vec![u32::MAX; ops.len()];
    let mut compacted = Vec::with_capacity(ops.len());
    let mut last_live_idx = 0usize;

    for (idx, op) in ops.iter().enumerate() {
        if !live[idx] {
            continue;
        }
        let new_id = compacted.len() as u32;
        old_to_new[idx] = new_id;
        compacted.push(remap_op_verbatim(op, &old_to_new)?);
        last_live_idx = idx;
    }

    // Guarantee `final_idx` is the final step of `compacted`.
    if last_live_idx != final_idx {
        let final_op = compacted[old_to_new[final_idx] as usize].clone();
        if is_side_effecting(&final_op) {
            return Err(CompressionError::DecodeError(
                "cannot relocate side-effecting final step".to_owned(),
            ));
        }
        compacted.push(final_op);
    }

    Ok(compacted)
}

/// Applies fixed-point peephole simplification, pure-op CSE deduplication, and
/// reaching-definitions dead `ProofOp` elimination to a serialized `.holb` proof.
///
/// Returns `(compressed_holb, original_proof_ops, compressed_proof_ops)`.
pub fn compress_holb_ops(holb: &[u8]) -> Result<(Vec<u8>, usize, usize), CompressionError> {
    let mut arena = HolArena::new();
    let orig_ops = decode_holb(&mut arena, holb)
        .map_err(|e| CompressionError::DecodeError(format!("{e:?}")))?;
    let orig_len = orig_ops.len();
    if orig_len == 0 {
        return Err(CompressionError::DecodeError("empty .holb proof".to_owned()));
    }

    let mut cur_ops = orig_ops;
    for _ in 0..4 {
        let prev_len = cur_ops.len();
        let (after_cse, final_idx) = cse_and_peephole_pass(&mut arena, &cur_ops)?;
        let after_dce = dead_op_elimination_pass(&after_cse, final_idx)?;
        cur_ops = after_dce;
        if cur_ops.len() >= prev_len {
            break;
        }
    }

    let compressed_len = cur_ops.len();
    let encoded = encode_holb(&arena, &cur_ops)
        .map_err(|e| CompressionError::DecodeError(format!("encode_holb: {e:?}")))?;

    if compressed_len < orig_len || (compressed_len == orig_len && encoded.len() < holb.len()) {
        Ok((encoded, orig_len, compressed_len))
    } else {
        Ok((holb.to_vec(), orig_len, orig_len))
    }
}

// ============================================================================
// Strict Verification of Compressed Proofs (`verify_compressed_proof`)
// ============================================================================

/// Statically computes the exact `AxiomSet` mask of a decoded `.holb` proof against
/// `pre_kernel` BEFORE executing `verify_holb`, preventing any axiom-widening
/// candidate from mutating `pre_kernel`!
fn static_used_axioms_of_ops(
    pre_kernel: &Kernel,
    ops: &[ProofOp],
) -> Result<u32, CompressionError> {
    let mut step_axioms: Vec<u32> = Vec::with_capacity(ops.len());
    let get = |i: u32, v: &[u32]| -> Result<u32, CompressionError> {
        v.get(i as usize)
            .copied()
            .ok_or_else(|| CompressionError::DecodeError(format!("invalid ThmId {i}")))
    };
    for op in ops {
        let mask = match op {
            ProofOp::Refl(_) | ProofOp::Beta { .. } | ProofOp::Assume(_) | ProofOp::DefConst { .. } => {
                0
            }
            ProofOp::Trans(a, b) | ProofOp::MkComb(a, b) | ProofOp::DeductAntisym(a, b) => {
                get(*a, &step_axioms)? | get(*b, &step_axioms)?
            }
            ProofOp::EqMp { eq_thm, p_thm } => {
                get(*eq_thm, &step_axioms)? | get(*p_thm, &step_axioms)?
            }
            ProofOp::Abs { thm, .. }
            | ProofOp::InstType { thm, .. }
            | ProofOp::InstTerm { thm, .. } => get(*thm, &step_axioms)?,
            ProofOp::DefType { witness_thm, .. } => get(*witness_thm, &step_axioms)?,
            ProofOp::FoundationalAxiom(kind) => match kind {
                FoundationalAxiomKind::HolEta => AxiomSet::HOL_ETA.0,
                FoundationalAxiomKind::HolChoice => AxiomSet::HOL_CHOICE.0,
                FoundationalAxiomKind::HolInfinity => AxiomSet::HOL_INFINITY.0,
                FoundationalAxiomKind::Wasm(_) => AxiomSet::WASM_SMALL_STEP.0,
                FoundationalAxiomKind::WasmBridge(_) => AxiomSet::WASM_BYTECODE_BRIDGE.0,
            },
            ProofOp::RefThm(h) => {
                let Some(thm) = pre_kernel.get_thm(h) else {
                    return Err(CompressionError::KernelVerificationFailed(format!(
                        "UnknownThm({})",
                        to_hex(h)
                    )));
                };
                thm.used_axioms.0
            }
            ProofOp::WasmEval { .. } => AxiomSet::WASM_EVAL_REFL.0,
            ProofOp::WasmBridge { .. }
            | ProofOp::WasmBytes { .. }
            | ProofOp::WasmStepRefl { .. } => AxiomSet::WASM_BYTECODE_BRIDGE.0,
        };
        step_axioms.push(mask);
    }
    step_axioms
        .last()
        .copied()
        .ok_or_else(|| CompressionError::DecodeError("empty proof".to_owned()))
}

/// Strictly verifies a compressed `.holb` proof against a pre-entry `holw_core::hol::Kernel`.
///
/// Enforces ALL PR-30 compression safety invariants:
/// 1. Valid `.holb` encoding with zero forbidden/unknown axiom tags,
/// 2. Zero circular `RefThm(spec.thm_hash)` self-citations,
/// 3. Zero open hypotheses (`hyps.is_empty()`),
/// 4. No axiom widening (`(compressed_axioms & !original_axioms) == 0` AND
///    `(compressed_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS) == 0`),
/// 5. Bit-identical `thm_hash` (`compressed_thm_hash == spec.thm_hash`),
/// 6. Preservation of `spec.required_spec_dep` in `thm.used_thms` when present.
pub fn verify_compressed_proof(
    pre_kernel: &mut Kernel,
    spec: &OriginalProofSpec,
    compressed_holb: &[u8],
) -> Result<VerifiedCompressedProof, CompressionError> {
    let mut probe_arena = HolArena::new();
    let ops = decode_holb(&mut probe_arena, compressed_holb).map_err(|e| match e {
        HolError::UnknownAxiom(tag) => CompressionError::AxiomWidening {
            original_axioms: spec.original_used_axioms,
            compressed_axioms: 1u32.checked_shl(u32::from(tag).min(31)).unwrap_or(1 << 31),
            widened_bits: 1u32.checked_shl(u32::from(tag).min(31)).unwrap_or(1 << 31),
            detail: format!("unknown/forbidden foundational axiom tag {tag}"),
        },
        other => CompressionError::DecodeError(format!("{other:?}")),
    })?;
    if ops.is_empty() {
        return Err(CompressionError::DecodeError(
            "compressed proof is empty".to_owned(),
        ));
    }

    for op in &ops {
        if let ProofOp::RefThm(h) = op {
            if *h == spec.thm_hash {
                return Err(CompressionError::CircularRefThm { thm_hash: *h });
            }
        }
    }

    // Pre-check axiom mask statically before invoking `verify_holb` so an axiom-widening
    // candidate never pollutes `pre_kernel`.
    let static_axioms = static_used_axioms_of_ops(pre_kernel, &ops)?;
    let forbidden = static_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS;
    if forbidden != 0 {
        return Err(CompressionError::AxiomWidening {
            original_axioms: spec.original_used_axioms,
            compressed_axioms: static_axioms,
            widened_bits: forbidden,
            detail: "compressed proof uses forbidden axiom bits outside ALLOWED_FOUNDATIONAL_AXIOMS"
                .to_owned(),
        });
    }
    let widened = static_axioms & !spec.original_used_axioms;
    if widened != 0 {
        return Err(CompressionError::AxiomWidening {
            original_axioms: spec.original_used_axioms,
            compressed_axioms: static_axioms,
            widened_bits: widened,
            detail: "compressed proof widened used_axioms beyond the original proof".to_owned(),
        });
    }

    let (actual_thm_hash, thm) = match pre_kernel.verify_holb(compressed_holb) {
        Ok(res) => res,
        Err(HolError::UnclosedHypotheses) => {
            return Err(CompressionError::AddedHypotheses { hyp_count: 1 });
        }
        Err(HolError::UnknownAxiom(tag)) => {
            let bit = 1u32.checked_shl(u32::from(tag).min(31)).unwrap_or(1 << 31);
            return Err(CompressionError::AxiomWidening {
                original_axioms: spec.original_used_axioms,
                compressed_axioms: bit,
                widened_bits: bit,
                detail: format!("kernel rejected unknown axiom tag {tag}"),
            });
        }
        Err(other) => {
            return Err(CompressionError::KernelVerificationFailed(format!(
                "{other:?}"
            )));
        }
    };

    if !thm.hyps.is_empty() {
        return Err(CompressionError::AddedHypotheses {
            hyp_count: thm.hyps.len(),
        });
    }
    let actual_forbidden = thm.used_axioms.0 & !ALLOWED_FOUNDATIONAL_AXIOMS;
    if actual_forbidden != 0 {
        return Err(CompressionError::AxiomWidening {
            original_axioms: spec.original_used_axioms,
            compressed_axioms: thm.used_axioms.0,
            widened_bits: actual_forbidden,
            detail: "kernel theorem used_axioms contains forbidden bits".to_owned(),
        });
    }
    let actual_widened = thm.used_axioms.0 & !spec.original_used_axioms;
    if actual_widened != 0 {
        return Err(CompressionError::AxiomWidening {
            original_axioms: spec.original_used_axioms,
            compressed_axioms: thm.used_axioms.0,
            widened_bits: actual_widened,
            detail: "kernel theorem widened used_axioms beyond original proof".to_owned(),
        });
    }
    if actual_thm_hash != spec.thm_hash {
        return Err(CompressionError::ThmHashMismatch {
            expected: spec.thm_hash,
            actual: actual_thm_hash,
        });
    }
    if let Some(req_spec) = spec.required_spec_dep {
        if !thm.used_thms.contains(&req_spec) {
            return Err(CompressionError::MissingRequiredSpecDep {
                spec_hash: req_spec,
            });
        }
    }

    Ok(VerifiedCompressedProof {
        thm_hash: actual_thm_hash,
        compressed_proof_hash: sha256(compressed_holb),
        compressed_holb: compressed_holb.to_vec(),
        compressed_proof_ops: ops.len(),
        compressed_holb_bytes: compressed_holb.len(),
        used_axioms: thm.used_axioms.0,
        used_thms: thm.used_thms,
    })
}

/// Runs `verify_compressed_proof` inside a fresh isolated `Kernel` replayed from
/// `prior_wasms` and `prior_holbs` so failed candidates never mutate any caller state.
pub fn verify_compressed_proof_isolated(
    prior_wasms: &[Vec<u8>],
    prior_holbs: &[Vec<u8>],
    spec: &OriginalProofSpec,
    compressed_holb: &[u8],
) -> Result<VerifiedCompressedProof, CompressionError> {
    let mut kernel = Kernel::new();
    for wasm in prior_wasms {
        kernel.register_wasm_module(wasm.clone());
    }
    for holb in prior_holbs {
        kernel.verify_holb(holb).map_err(|e| {
            CompressionError::KernelVerificationFailed(format!("prior prefix replay failed: {e:?}"))
        })?;
    }
    verify_compressed_proof(&mut kernel, spec, compressed_holb)
}

// ============================================================================
// Semantic Whole-Proof Replacement Helpers (DefConst / RefThm / Certified Decider)
// ============================================================================

fn symbolic_op_from_opcode(opcode: u32) -> Option<SymbolicAluOp> {
    let byte = u8::try_from(opcode).ok()?;
    SymbolicAluOp::ALL
        .iter()
        .copied()
        .find(|op| op.opcode_byte() == byte)
}

fn decode_wasm_step_expr(arena: &HolArena, term: TermId, arity: u32) -> Option<WrappingI32Expr> {
    match arena.terms.get(term).ok()? {
        TermKind::BVar(idx, ty) if *ty == arena.ty_u32() && *idx < arity => {
            Some(WrappingI32Expr::Var(arity - 1 - *idx))
        }
        TermKind::U32Lit(v) => Some(WrappingI32Expr::Const(*v)),
        TermKind::App(f1, arg_b) => {
            let TermKind::App(f0, arg_a) = arena.terms.get(*f1).ok()? else {
                return None;
            };
            let TermKind::App(head, op_tm) = arena.terms.get(*f0).ok()? else {
                return None;
            };
            match arena.terms.get(*head).ok()? {
                TermKind::Const(id, args) if *id == CONST_WASM_STEP && args.is_empty() => {}
                _ => return None,
            }
            let TermKind::U32Lit(op_u32) = arena.terms.get(*op_tm).ok()? else {
                return None;
            };
            let op = symbolic_op_from_opcode(*op_u32)?;
            let lhs = decode_wasm_step_expr(arena, *arg_a, arity)?;
            if op == SymbolicAluOp::I32Eqz {
                if matches!(arena.terms.get(*arg_b).ok()?, TermKind::U32Lit(0)) {
                    Some(WrappingI32Expr::UnaryEqz(Box::new(lhs)))
                } else {
                    None
                }
            } else {
                let rhs = decode_wasm_step_expr(arena, *arg_b, arity)?;
                Some(WrappingI32Expr::BinOp {
                    op,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                })
            }
        }
        _ => None,
    }
}

fn strip_u32_lambdas(arena: &HolArena, mut t: TermId, max_arity: u32) -> Option<(u32, TermId)> {
    let mut arity = 0u32;
    let tu32 = arena.ty_u32();
    while let Ok(TermKind::Abs(dom, body)) = arena.terms.get(t) {
        if *dom != tu32 || arity >= max_arity {
            return None;
        }
        arity += 1;
        t = *body;
    }
    Some((arity, t))
}

fn decode_closed_wasm_step_eq_from_kernel(
    kernel: &Kernel,
    thm_hash: &Hash,
) -> Option<(Vec<u32>, WrappingI32Expr, WrappingI32Expr)> {
    let thm = kernel.get_thm(thm_hash)?;
    if !thm.hyps.is_empty() {
        return None;
    }
    let arena = kernel.arena();
    let (_, lhs_lam, rhs_lam) = arena.dest_eq(thm.concl).ok()?;
    let (ar_l, body_l) = strip_u32_lambdas(arena, lhs_lam, 4)?;
    let (ar_r, body_r) = strip_u32_lambdas(arena, rhs_lam, 4)?;
    if ar_l != ar_r {
        return None;
    }
    let lhs = decode_wasm_step_expr(arena, body_l, ar_l)?;
    let rhs = decode_wasm_step_expr(arena, body_r, ar_r)?;
    let binders: Vec<u32> = (0..ar_l).collect();
    if expected_symbolic_rewrite_thm_hash(&lhs, &rhs, &binders).ok()? != *thm_hash {
        return None;
    }
    Some((binders, lhs, rhs))
}

fn build_semantic_candidates(
    pre_kernel: &Kernel,
    orig_core: &Core,
    entry: &AdmitEntry,
    ctx: &CompressionContext,
) -> Vec<(CompressionStrategy, Vec<u8>)> {
    let mut out = Vec::new();

    // 1. Caller-supplied shorter derivation candidate.
    if let Some(cand) = ctx.shorter_candidates.get(&entry.thm_hash) {
        out.push((CompressionStrategy::CandidateProofReplacement, cand.clone()));
    }

    // 2. Certified PR-29 decider replacement for `C_EQUIV_BV8` / `C_EQUIV_Z32` targets.
    if let Some(ref dh) = ctx.decider_hashes {
        if let Some((p, q)) = ctx.bv8_targets.get(&entry.thm_hash) {
            for proc in &ctx.decider_procs {
                if pre_kernel.get_thm(&proc.soundness_thm_hash).is_none() {
                    continue;
                }
                match proc.fragment {
                    FragmentKind::MaskXorBv8 => {
                        if let Ok(art) =
                            prove_mask_xor_bv8_equiv_certified(orig_core, &dh.bv8, proc, p, q)
                        {
                            out.push((CompressionStrategy::CertifiedDeciderReplacement, art.holb));
                        }
                    }
                    FragmentKind::XorAffineBv8 => {
                        if let Ok(art) =
                            prove_xor_affine_bv8_equiv_certified(orig_core, &dh.bv8, proc, p, q)
                        {
                            out.push((CompressionStrategy::CertifiedDeciderReplacement, art.holb));
                        }
                    }
                    FragmentKind::QuadPolyMod32 => {}
                }
            }
        }
        if let Some((p, q)) = ctx.quad_z32_targets.get(&entry.thm_hash) {
            for proc in &ctx.decider_procs {
                if proc.fragment == FragmentKind::QuadPolyMod32
                    && pre_kernel.get_thm(&proc.soundness_thm_hash).is_some()
                {
                    if let Ok(art) = prove_quad_poly_mod32_equiv_certified(
                        orig_core,
                        &dh.quad_z32,
                        proc,
                        p,
                        q,
                    ) {
                        out.push((CompressionStrategy::CertifiedDeciderReplacement, art.holb));
                    }
                }
            }
        }
    }

    // 3. `DefConst` and `LemmaLibrary` `RefThm` replacement for `WASM_STEP` equalities.
    if entry.relationship == Relationship::Theorem
        && (!ctx.def_consts.is_empty() || !ctx.lemma_library.is_empty())
    {
        if let Some((binders, lhs, rhs)) =
            decode_closed_wasm_step_eq_from_kernel(orig_core.kernel(), &entry.thm_hash)
        {
            // 3a. Already-admitted `DefConstAbstraction`s (strictly preceding this entry).
            let avail_defs: Vec<DefConstAbstraction> = ctx
                .def_consts
                .iter()
                .filter(|d| {
                    d.fold_thm_hash != entry.thm_hash
                        && pre_kernel.get_thm(&d.fold_thm_hash).is_some()
                })
                .cloned()
                .collect();
            if !avail_defs.is_empty() {
                if let Ok(art) = prove_expr_with_def_consts(&binders, &lhs, &rhs, &avail_defs) {
                    if art.def_const_fold_count > 0 {
                        out.push((CompressionStrategy::DefConstReplacement, art.holb));
                    }
                }
            }

            // 3b. Already-admitted `LemmaLibrary` lemmas (strictly preceding this entry).
            if !ctx.lemma_library.is_empty() {
                let mut filtered = LemmaLibrary::new();
                for lem in ctx.lemma_library.lemmas() {
                    if lem.thm_hash != entry.thm_hash
                        && pre_kernel.get_thm(&lem.thm_hash).is_some()
                    {
                        let _ = filtered.register_admitted(orig_core, lem.clone());
                    }
                }
                if !filtered.is_empty() {
                    let goal = ProofGoal::demand(
                        "post_hoc_compress",
                        "proof_compress",
                        binders,
                        lhs,
                        rhs,
                    );
                    if let ProofSearchOutcome::Proved(succ) =
                        search_proof_levin(&goal, &filtered, LevinSearchBudget::default())
                    {
                        if !succ.artifact.used_prior_lemmas.is_empty() {
                            out.push((
                                CompressionStrategy::RefThmLemmaReplacement,
                                succ.artifact.holb,
                            ));
                        }
                    }
                }
            }
        }
    }

    out
}

// ============================================================================
// Corpus & CAS Post-Hoc Compression (Zero Historical Ledger Mutation)
// ============================================================================

/// Compresses a full corpus of `(AdmitEntry, holb)` pairs from genesis inside an
/// isolated verification `Kernel`, enforcing every safety invariant on every entry.
pub fn compress_proof_corpus_in_memory(
    wasm_modules: &[Vec<u8>],
    entries: &[(AdmitEntry, Vec<u8>)],
    ctx: &CompressionContext,
) -> Result<CorpusCompressionReport, CompressionError> {
    // Replay original corpus once into a reference `Core` for semantic introspection
    // (decider / WASM_STEP AST inspection).
    let mut orig_core = Core::in_memory();
    for wasm in wasm_modules {
        orig_core
            .put_wasm(wasm)
            .map_err(|e| CompressionError::KernelVerificationFailed(e.to_string()))?;
    }
    for (entry, holb) in entries {
        orig_core
            .admit(holb, entry.relationship.clone())
            .map_err(|e| CompressionError::KernelVerificationFailed(e.to_string()))?;
    }

    let mut verify_kernel = Kernel::new();
    for wasm in wasm_modules {
        verify_kernel.register_wasm_module(wasm.clone());
    }

    let mut entry_reports = Vec::with_capacity(entries.len());
    let mut orig_total_ops = 0u64;
    let mut comp_total_ops = 0u64;
    let mut orig_total_bytes = 0u64;
    let mut comp_total_bytes = 0u64;
    let mut compressed_count = 0usize;
    let mut all_bit_identical = true;

    // Keep accepted holbs so if any candidate fails post-check we can restore cleanly.
    let mut accepted_holbs: Vec<Vec<u8>> = Vec::with_capacity(entries.len());

    for (entry, orig_holb) in entries {
        let spec = OriginalProofSpec::from_entry(entry);
        let (cse_holb, orig_ops, cse_ops) = compress_holb_ops(orig_holb)?;

        // Gather all candidate derivations ordered by shortest `(proof_ops, holb_bytes)`.
        let mut candidates: Vec<(CompressionStrategy, usize, usize, Vec<u8>)> = Vec::new();
        if cse_ops < orig_ops || (cse_ops == orig_ops && cse_holb.len() < orig_holb.len()) {
            candidates.push((
                CompressionStrategy::DeadOpAndCse,
                cse_ops,
                cse_holb.len(),
                cse_holb,
            ));
        }
        for (strat, sem_holb) in build_semantic_candidates(&verify_kernel, &orig_core, entry, ctx) {
            if let Ok((opt_holb, _, opt_ops)) = compress_holb_ops(&sem_holb) {
                if opt_ops < orig_ops || (opt_ops == orig_ops && opt_holb.len() < orig_holb.len()) {
                    candidates.push((strat, opt_ops, opt_holb.len(), opt_holb));
                }
            }
        }
        candidates.sort_by_key(|c| (c.1, c.2));

        let mut chosen: Option<(CompressionStrategy, VerifiedCompressedProof)> = None;
        for (strat, _, _, cand_holb) in candidates {
            // Verify candidate against current pre-entry `verify_kernel` state.
            // Because `verify_compressed_proof` only mutates `verify_kernel` if `verify_holb`
            // succeeds, if a post-check ever fails we rebuild `verify_kernel` from `accepted_holbs`.
            match verify_compressed_proof(&mut verify_kernel, &spec, &cand_holb) {
                Ok(verified) => {
                    chosen = Some((strat, verified));
                    break;
                }
                Err(CompressionError::ThmHashMismatch { .. })
                | Err(CompressionError::MissingRequiredSpecDep { .. }) => {
                    verify_kernel = Kernel::new();
                    for wasm in wasm_modules {
                        verify_kernel.register_wasm_module(wasm.clone());
                    }
                    for prev in &accepted_holbs {
                        let _ = verify_kernel.verify_holb(prev);
                    }
                }
                Err(_) => {
                    // Kernel rolled back or pre-check rejected before mutation.
                }
            }
        }

        let (strategy, verified) = match chosen {
            Some(pair) => pair,
            None => {
                // Keep original proof verbatim and advance `verify_kernel`.
                let (h, thm) = verify_kernel.verify_holb(orig_holb).map_err(|e| {
                    CompressionError::KernelVerificationFailed(format!(
                        "original entry {} failed replay: {e:?}",
                        entry.entry_id
                    ))
                })?;
                if h != entry.thm_hash {
                    return Err(CompressionError::ThmHashMismatch {
                        expected: entry.thm_hash,
                        actual: h,
                    });
                }
                (
                    CompressionStrategy::Unchanged,
                    VerifiedCompressedProof {
                        thm_hash: h,
                        compressed_proof_hash: entry.proof_hash,
                        compressed_holb: orig_holb.clone(),
                        compressed_proof_ops: orig_ops,
                        compressed_holb_bytes: orig_holb.len(),
                        used_axioms: thm.used_axioms.0,
                        used_thms: thm.used_thms,
                    },
                )
            }
        };

        if verified.thm_hash != entry.thm_hash {
            all_bit_identical = false;
        }
        accepted_holbs.push(verified.compressed_holb.clone());

        let record = CompressedEntryRecord {
            entry_id: entry.entry_id,
            thm_hash: verified.thm_hash,
            original_proof_hash: entry.proof_hash,
            compressed_proof_hash: verified.compressed_proof_hash,
            original_proof_ops: orig_ops,
            compressed_proof_ops: verified.compressed_proof_ops,
            original_holb_bytes: orig_holb.len(),
            compressed_holb_bytes: verified.compressed_holb_bytes,
            original_used_axioms: entry.used_axioms,
            compressed_used_axioms: verified.used_axioms,
            strategy,
            compressed_holb: verified.compressed_holb,
        };
        if record.improved() {
            compressed_count += 1;
        }
        orig_total_ops = orig_total_ops.saturating_add(record.original_proof_ops as u64);
        comp_total_ops = comp_total_ops.saturating_add(record.compressed_proof_ops as u64);
        orig_total_bytes = orig_total_bytes.saturating_add(record.original_holb_bytes as u64);
        comp_total_bytes = comp_total_bytes.saturating_add(record.compressed_holb_bytes as u64);
        entry_reports.push(record);
    }

    // End-to-end clean-slate verification replay of the entire compressed corpus from genesis.
    let mut check_core = Core::in_memory();
    for wasm in wasm_modules {
        check_core
            .put_wasm(wasm)
            .map_err(|e| CompressionError::KernelVerificationFailed(e.to_string()))?;
    }
    for ((orig_entry, _), rep) in entries.iter().zip(entry_reports.iter()) {
        let admitted = check_core
            .admit(&rep.compressed_holb, orig_entry.relationship.clone())
            .map_err(|e| {
                CompressionError::KernelVerificationFailed(format!(
                    "compressed corpus replay failed on entry {}: {e}",
                    orig_entry.entry_id
                ))
            })?;
        if admitted.thm_hash != orig_entry.thm_hash {
            return Err(CompressionError::ThmHashMismatch {
                expected: orig_entry.thm_hash,
                actual: admitted.thm_hash,
            });
        }
        if (admitted.used_axioms & !orig_entry.used_axioms) != 0 {
            return Err(CompressionError::AxiomWidening {
                original_axioms: orig_entry.used_axioms,
                compressed_axioms: admitted.used_axioms,
                widened_bits: admitted.used_axioms & !orig_entry.used_axioms,
                detail: "end-to-end compressed corpus replay widened used_axioms".to_owned(),
            });
        }
    }

    Ok(CorpusCompressionReport {
        total_entries: entries.len(),
        compressed_entries: compressed_count,
        original_total_proof_ops: orig_total_ops,
        compressed_total_proof_ops: comp_total_ops,
        original_total_holb_bytes: orig_total_bytes,
        compressed_total_holb_bytes: comp_total_bytes,
        all_thm_hashes_bit_identical: all_bit_identical,
        ledger_sha256_before: None,
        ledger_sha256_after: None,
        ledger_unchanged: true,
        entry_reports,
    })
}

/// Runs post-hoc proof compression across all historical entries in an on-disk CAS store.
///
/// - NEVER mutates `ledger.jsonl` or any existing `blobs/*.holb` file.
/// - Stores verified shorter `.holb` blobs alongside in `<cas>/compressed_blobs/<hash>.holb`.
/// - Appends verifiable `ScoreRecord` compression entries to `scores.jsonl`.
/// - Cryptographically verifies `sha256(ledger.jsonl)` is byte-for-byte identical before and after.
pub fn compress_cas_corpus(
    cas_dir: &Path,
    ctx: &CompressionContext,
) -> Result<CorpusCompressionReport, CompressionError> {
    let ledger_path = cas_dir.join("ledger.jsonl");
    let ledger_before_bytes = fs::read(&ledger_path)
        .map_err(|e| CompressionError::IoError(format!("read {}: {e}", ledger_path.display())))?;
    let ledger_before_hash = sha256(&ledger_before_bytes);

    let mut core = Core::replay(cas_dir)
        .map_err(|e| CompressionError::KernelVerificationFailed(format!("Core::replay: {e}")))?;

    let mut wasm_modules = Vec::new();
    let blobs_dir = cas_dir.join("blobs");
    if blobs_dir.is_dir() {
        let mut wasm_files: Vec<_> = fs::read_dir(&blobs_dir)
            .map_err(|e| CompressionError::IoError(e.to_string()))?
            .filter_map(|r| r.ok())
            .filter(|e| {
                e.file_name()
                    .to_str()
                    .is_some_and(|s| s.ends_with(".wasm") && !s.starts_with(".tmp-"))
            })
            .collect();
        wasm_files.sort_by_key(|e| e.file_name());
        for ent in wasm_files {
            let bytes = fs::read(ent.path())
                .map_err(|e| CompressionError::IoError(e.to_string()))?;
            wasm_modules.push(bytes);
        }
    }

    let mut entries_with_holbs = Vec::with_capacity(core.entries().len());
    for entry in core.entries() {
        let holb_path = blobs_dir.join(format!("{}.holb", to_hex(&entry.proof_hash)));
        let holb = fs::read(&holb_path)
            .map_err(|e| CompressionError::IoError(format!("read {}: {e}", holb_path.display())))?;
        entries_with_holbs.push((entry.clone(), holb));
    }

    let mut report = compress_proof_corpus_in_memory(&wasm_modules, &entries_with_holbs, ctx)?;

    // Persist compressed `.holb` blobs into sidecar `<cas>/compressed_blobs/` and record metrics.
    let comp_dir = cas_dir.join(COMPRESSED_BLOBS_DIR);
    fs::create_dir_all(&comp_dir)
        .map_err(|e| CompressionError::IoError(format!("create {}: {e}", comp_dir.display())))?;
    for rep in &report.entry_reports {
        if rep.improved() {
            let out_path = comp_dir.join(format!("{}.holb", to_hex(&rep.compressed_proof_hash)));
            if !out_path.exists() {
                fs::write(&out_path, &rep.compressed_holb).map_err(|e| {
                    CompressionError::IoError(format!("write {}: {e}", out_path.display()))
                })?;
            }
            let metrics = ProofCostMetrics::new(
                rep.compressed_proof_ops as u64,
                rep.compressed_holb_bytes as u64,
                rep.compressed_proof_ops as u64,
                rep.compressed_proof_ops as u64,
            );
            let label = format!(
                "{}_entry_{}_saved_{}ops",
                rep.strategy.as_str(),
                rep.entry_id,
                rep.proof_ops_saved()
            );
            let score = metrics.to_score_record(
                rep.thm_hash,
                PROOF_COMPRESS_SPLIT,
                1,
                1,
                0,
                0,
                0,
                &label,
            );
            core.record_score(score)
                .map_err(|e| CompressionError::IoError(format!("record_score: {e}")))?;
        }
    }

    let ledger_after_bytes = fs::read(&ledger_path)
        .map_err(|e| CompressionError::IoError(format!("re-read {}: {e}", ledger_path.display())))?;
    let ledger_after_hash = sha256(&ledger_after_bytes);
    if ledger_before_bytes != ledger_after_bytes || ledger_before_hash != ledger_after_hash {
        return Err(CompressionError::HistoricalLedgerMutated {
            before: ledger_before_hash,
            after: ledger_after_hash,
        });
    }

    report.ledger_sha256_before = Some(ledger_before_hash);
    report.ledger_sha256_after = Some(ledger_after_hash);
    report.ledger_unchanged = true;
    Ok(report)
}

/// Benchmarks clean-slate `Core::replay` wall time BEFORE vs AFTER post-hoc proof
/// compression over `runs` interleaved rounds on real disk CAS directories.
pub fn benchmark_corpus_replay(
    wasm_modules: &[Vec<u8>],
    original_entries: &[(AdmitEntry, Vec<u8>)],
    compressed_entries: &[(AdmitEntry, Vec<u8>)],
    runs: usize,
) -> Result<ReplayBenchmarkReport, CompressionError> {
    let runs = runs.max(1);
    let stamp = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |d| d.as_nanos());
    let base_tmp = std::env::temp_dir().join(format!(
        "wrela_pr30_replay_bench_{}_{}",
        std::process::id(),
        stamp
    ));
    let dir_orig = base_tmp.join("orig");
    let dir_comp = base_tmp.join("comp");

    let build_cas = |dir: &Path, items: &[(AdmitEntry, Vec<u8>)]| -> Result<(u64, u64), CompressionError> {
        let mut core = Core::open(dir)
            .map_err(|e| CompressionError::IoError(format!("Core::open {}: {e}", dir.display())))?;
        for wasm in wasm_modules {
            core.put_wasm(wasm)
                .map_err(|e| CompressionError::KernelVerificationFailed(e.to_string()))?;
        }
        let mut total_ops = 0u64;
        let mut total_bytes = 0u64;
        for (entry, holb) in items {
            let mut arena = HolArena::new();
            let ops = decode_holb(&mut arena, holb)
                .map_err(|e| CompressionError::DecodeError(format!("{e:?}")))?;
            total_ops = total_ops.saturating_add(ops.len() as u64);
            total_bytes = total_bytes.saturating_add(holb.len() as u64);
            let admitted = core
                .admit(holb, entry.relationship.clone())
                .map_err(|e| CompressionError::KernelVerificationFailed(e.to_string()))?;
            if admitted.thm_hash != entry.thm_hash {
                return Err(CompressionError::ThmHashMismatch {
                    expected: entry.thm_hash,
                    actual: admitted.thm_hash,
                });
            }
        }
        Ok((total_ops, total_bytes))
    };

    let res = (|| -> Result<ReplayBenchmarkReport, CompressionError> {
        let (orig_ops, orig_bytes) = build_cas(&dir_orig, original_entries)?;
        let (comp_ops, comp_bytes) = build_cas(&dir_comp, compressed_entries)?;

        let mut before_samples = Vec::with_capacity(runs);
        let mut after_samples = Vec::with_capacity(runs);

        for r in 0..runs {
            let measure = |dir: &Path| -> Result<f64, CompressionError> {
                let t0 = Instant::now();
                let replayed = Core::replay(dir).map_err(|e| {
                    CompressionError::KernelVerificationFailed(format!("Core::replay: {e}"))
                })?;
                let ms = t0.elapsed().as_secs_f64() * 1_000.0;
                if replayed.entries().len() != original_entries.len() {
                    return Err(CompressionError::KernelVerificationFailed(
                        "replayed entry count mismatch".to_owned(),
                    ));
                }
                for (a, (b, _)) in replayed.entries().iter().zip(original_entries.iter()) {
                    if a.thm_hash != b.thm_hash {
                        return Err(CompressionError::ThmHashMismatch {
                            expected: b.thm_hash,
                            actual: a.thm_hash,
                        });
                    }
                }
                Ok(ms)
            };

            if r % 2 == 0 {
                before_samples.push(measure(&dir_orig)?);
                after_samples.push(measure(&dir_comp)?);
            } else {
                after_samples.push(measure(&dir_comp)?);
                before_samples.push(measure(&dir_orig)?);
            }
        }

        let mut bs = before_samples.clone();
        let mut as_ = after_samples.clone();
        bs.sort_by(|a, b| a.total_cmp(b));
        as_.sort_by(|a, b| a.total_cmp(b));

        Ok(ReplayBenchmarkReport {
            runs,
            entry_count: original_entries.len(),
            original_proof_ops: orig_ops,
            compressed_proof_ops: comp_ops,
            original_holb_bytes: orig_bytes,
            compressed_holb_bytes: comp_bytes,
            before_ms_samples: before_samples,
            after_ms_samples: after_samples,
            before_median_ms: bs[bs.len() / 2],
            before_min_ms: bs[0],
            before_max_ms: bs[bs.len() - 1],
            after_median_ms: as_[as_.len() / 2],
            after_min_ms: as_[0],
            after_max_ms: as_[as_.len() - 1],
        })
    })();

    let _ = fs::remove_dir_all(&base_tmp);
    res
}

/// Result of admitting finite-domain IO-table `Implements` + `ResourceBound` proofs
/// (optionally applying post-hoc `.holb` proof compression before `Core::admit`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IoTableAdmission {
    pub spec_hash: Hash,
    pub implements_thm_hash: Hash,
    pub resource_bound_thm_hash: Hash,
    pub cert_prod_ops: u64,
    pub replay_proof_ops: u64,
    pub holb_bytes: u64,
}

/// Admits the prelude, IO-table spec definition, `WasmEval` `Implements` proof, and
/// `ResourceBound` proof into `core`, optionally compressing the generated `.holb`
/// proofs before `Core::admit` to shrink replay `ProofOp` count and `.holb` bytes.
pub fn admit_io_table_certified(
    core: &mut Core,
    spec_const_id: u32,
    module_hash: Hash,
    cases: &[(u32, u32)],
    max_fuel: u64,
    compress_before_admit: bool,
) -> Result<IoTableAdmission, String> {
    let prelude = admit_prelude(core).map_err(|e| format!("admit_prelude: {e}"))?;
    let spec_hash = if core.kernel().arena().has_const(spec_const_id) {
        let expected = expected_io_table_spec_thm_hash(spec_const_id, cases)
            .map_err(|e| format!("expected_io_table_spec_thm_hash: {e:?}"))?;
        if core.kernel().get_thm(&expected).is_some() {
            expected
        } else {
            let def = prove_io_table_spec_def(spec_const_id, cases)
                .map_err(|e| format!("prove_io_table_spec_def: {e:?}"))?;
            core.admit(&def.holb, Relationship::Theorem)
                .map_err(|e| format!("admit io spec def: {e}"))?
                .thm_hash
        }
    } else {
        let def = prove_io_table_spec_def(spec_const_id, cases)
            .map_err(|e| format!("prove_io_table_spec_def: {e:?}"))?;
        core.admit(&def.holb, Relationship::Theorem)
            .map_err(|e| format!("admit io spec def: {e}"))?
            .thm_hash
    };

    let raw_impl = prove_io_table_implements(
        &prelude.refs,
        spec_const_id,
        spec_hash,
        module_hash,
        cases,
        max_fuel,
    )
    .map_err(|e| format!("prove_io_table_implements: {e:?}"))?;
    let raw_rb = prove_io_table_resource_bound(&prelude.refs, module_hash, cases, max_fuel)
        .map_err(|e| format!("prove_io_table_resource_bound: {e:?}"))?;

    let (impl_holb, raw_impl_ops, final_impl_ops) = if compress_before_admit {
        compress_holb_ops(&raw_impl).map_err(|e| format!("compress impl holb: {e}"))?
    } else {
        let mut a = HolArena::new();
        let n = decode_holb(&mut a, &raw_impl)
            .map_err(|e| format!("decode impl holb: {e:?}"))?
            .len();
        (raw_impl, n, n)
    };
    let (rb_holb, raw_rb_ops, final_rb_ops) = if compress_before_admit {
        compress_holb_ops(&raw_rb).map_err(|e| format!("compress rb holb: {e}"))?
    } else {
        let mut a = HolArena::new();
        let n = decode_holb(&mut a, &raw_rb)
            .map_err(|e| format!("decode rb holb: {e:?}"))?
            .len();
        (raw_rb, n, n)
    };

    let impl_rel = Relationship::Implements {
        spec_hash,
        module_hash,
    };
    let impl_entry = match core.admit(&impl_holb, impl_rel.clone()) {
        Ok(e) => e,
        Err(holw_core::core::CoreError::DuplicateEntry(h)) => core
            .entries_by_thm(&h)
            .into_iter()
            .find(|e| e.relationship == impl_rel)
            .cloned()
            .ok_or_else(|| "missing duplicate Implements entry".to_owned())?,
        Err(e) => return Err(format!("admit Implements: {e}")),
    };

    let rb_rel = Relationship::ResourceBound {
        module_hash,
        max_fuel,
    };
    let rb_entry = match core.admit(&rb_holb, rb_rel.clone()) {
        Ok(e) => e,
        Err(holw_core::core::CoreError::DuplicateEntry(h)) => core
            .entries_by_thm(&h)
            .into_iter()
            .find(|e| e.relationship == rb_rel)
            .cloned()
            .ok_or_else(|| "missing duplicate ResourceBound entry".to_owned())?,
        Err(e) => return Err(format!("admit ResourceBound: {e}")),
    };

    Ok(IoTableAdmission {
        spec_hash,
        implements_thm_hash: impl_entry.thm_hash,
        resource_bound_thm_hash: rb_entry.thm_hash,
        cert_prod_ops: (raw_impl_ops + raw_rb_ops) as u64,
        replay_proof_ops: (final_impl_ops + final_rb_ops) as u64,
        holb_bytes: (impl_holb.len() + rb_holb.len()) as u64,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use archive_theories::deciders::admit_decider_theories;
    use holw_core::hol::TermKind;
    use holw_core::holb::hash_thm_concl;
    use holw_core::wasm_axioms::WasmAxiomKind;
    use holw_sdk::ProofBuilder;

    use crate::deciders::{
        build_certified_decision_procedures, prove_bv8_equiv_brute_force,
        prove_quad_poly_mod32_equiv_brute_force,
    };
    use crate::theory_reuse::{
        admit_wrapping_i32_theory_library, benchmark_composite_wrapping_i32_expr,
    };

    #[test]
    fn positive_3_post_hoc_compression_reduces_ops_bytes_keeps_bit_identical_hashes_and_ledger() {
        let stamp = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .expect("time")
            .as_nanos();
        let cas_dir = std::env::temp_dir().join(format!(
            "wrela_pr30_compress_pos3_{}_{}",
            std::process::id(),
            stamp
        ));

        let res = (|| -> Result<(), String> {
            let mut core = Core::open(&cas_dir).map_err(|e| e.to_string())?;
            let lib = admit_wrapping_i32_theory_library(&mut core).map_err(|e| e.to_string())?;
            let decider_h = admit_decider_theories(&mut core).map_err(|e| e.to_string())?;
            let procs =
                build_certified_decision_procedures(&core, &decider_h).map_err(|e| e.to_string())?;

            // Admit an uncompressed composite wrapping-i32 theorem AND two brute-force decider proofs.
            let comp_expr = benchmark_composite_wrapping_i32_expr();
            let comp_uncomp =
                crate::def_compress::prove_expr_uncompressed(&[0], &comp_expr, &WrappingI32Expr::var(0))?;
            let comp_entry = core
                .admit(&comp_uncomp.holb, Relationship::Theorem)
                .map_err(|e| e.to_string())?;

            // Brute-force MaskXorBv8 proof (256 cases)
            let p_mask = Bv8Expr::xor(
                Bv8Expr::and_mask(
                    Bv8Expr::xor(
                        Bv8Expr::and_mask(Bv8Expr::var(), 0xF3),
                        Bv8Expr::constant(0x5A),
                    ),
                    0x3F,
                ),
                Bv8Expr::constant(0xC3),
            );
            let q_mask = Bv8Expr::xor(
                Bv8Expr::and_mask(Bv8Expr::var(), 0x33),
                Bv8Expr::constant(0xD9),
            );
            let bf_mask = prove_bv8_equiv_brute_force(&decider_h.bv8, &p_mask, &q_mask)
                .map_err(|e| e.to_string())?;
            let bf_mask_entry = core
                .admit(&bf_mask.holb, Relationship::Theorem)
                .map_err(|e| e.to_string())?;

            // Brute-force QuadZ32 proof (32 cases)
            let p_quad = QuadZ32Expr::mul(
                QuadZ32Expr::constant(16),
                QuadZ32Expr::mul(
                    QuadZ32Expr::var(),
                    QuadZ32Expr::sub(QuadZ32Expr::var(), QuadZ32Expr::constant(1)),
                ),
            );
            let q_quad = QuadZ32Expr::quad_canon(0, 0, 0);
            let bf_quad =
                prove_quad_poly_mod32_equiv_brute_force(&decider_h.quad_z32, &p_quad, &q_quad)
                    .map_err(|e| e.to_string())?;
            let bf_quad_entry = core
                .admit(&bf_quad.holb, Relationship::Theorem)
                .map_err(|e| e.to_string())?;

            let ledger_before = fs::read(cas_dir.join("ledger.jsonl")).map_err(|e| e.to_string())?;
            let ledger_hash_before = sha256(&ledger_before);

            let lemma_lib = LemmaLibrary::from_theory_library(&core, &lib)
                .map_err(|e| e.to_string())?;
            let mut ctx = CompressionContext {
                def_consts: Vec::new(),
                lemma_library: lemma_lib,
                decider_hashes: Some(decider_h),
                decider_procs: procs,
                shorter_candidates: BTreeMap::new(),
                bv8_targets: BTreeMap::new(),
                quad_z32_targets: BTreeMap::new(),
            };
            ctx.bv8_targets
                .insert(bf_mask_entry.thm_hash, (p_mask, q_mask));
            ctx.quad_z32_targets
                .insert(bf_quad_entry.thm_hash, (p_quad, q_quad));

            let report = compress_cas_corpus(&cas_dir, &ctx).map_err(|e| e.to_string())?;
            assert!(report.all_thm_hashes_bit_identical);
            assert!(report.ledger_unchanged);
            assert_eq!(report.ledger_sha256_before, Some(ledger_hash_before));
            assert_eq!(report.ledger_sha256_after, Some(ledger_hash_before));
            assert!(
                report.strictly_reduced_proof_ops(),
                "expected strict ProofOp reduction: before={} after={}",
                report.original_total_proof_ops,
                report.compressed_total_proof_ops
            );
            assert!(
                report.strictly_reduced_holb_bytes(),
                "expected strict .holb byte reduction: before={} after={}",
                report.original_total_holb_bytes,
                report.compressed_total_holb_bytes
            );

            // Confirm the brute-force proofs and composite rewrite proof were compressed!
            let mask_rep = report
                .entry_reports
                .iter()
                .find(|r| r.thm_hash == bf_mask_entry.thm_hash)
                .expect("mask report");
            assert_eq!(
                mask_rep.strategy,
                CompressionStrategy::CertifiedDeciderReplacement
            );
            assert!(mask_rep.compressed_proof_ops * 10 < mask_rep.original_proof_ops);

            let quad_rep = report
                .entry_reports
                .iter()
                .find(|r| r.thm_hash == bf_quad_entry.thm_hash)
                .expect("quad report");
            assert_eq!(
                quad_rep.strategy,
                CompressionStrategy::CertifiedDeciderReplacement
            );
            assert!(quad_rep.compressed_proof_ops * 3 < quad_rep.original_proof_ops);

            let comp_rep = report
                .entry_reports
                .iter()
                .find(|r| r.thm_hash == comp_entry.thm_hash)
                .expect("composite report");
            assert!(comp_rep.compressed_proof_ops < comp_rep.original_proof_ops);

            // Confirm historical ledger.jsonl is byte-for-byte identical AND Core::replay still passes!
            let ledger_after = fs::read(cas_dir.join("ledger.jsonl")).map_err(|e| e.to_string())?;
            assert_eq!(ledger_before, ledger_after);
            let replayed = Core::replay(&cas_dir).map_err(|e| e.to_string())?;
            assert_eq!(replayed.entries().len(), core.entries().len());
            for (a, b) in replayed.entries().iter().zip(core.entries().iter()) {
                assert_eq!(a.thm_hash, b.thm_hash);
                assert_eq!(a.proof_hash, b.proof_hash);
            }

            // Benchmark clean-slate Core::replay before vs after compression (>=5 runs)!
            let orig_pairs: Vec<(AdmitEntry, Vec<u8>)> = core
                .entries()
                .iter()
                .map(|e| {
                    let p = cas_dir
                        .join("blobs")
                        .join(format!("{}.holb", to_hex(&e.proof_hash)));
                    (e.clone(), fs::read(&p).expect("read orig holb"))
                })
                .collect();
            let comp_pairs = report.compressed_replay_pairs(core.entries());
            let bench = benchmark_corpus_replay(&[], &orig_pairs, &comp_pairs, 5)
                .map_err(|e| e.to_string())?;
            println!(
                "PR-30 POST-HOC COMPRESSION CORPUS BENCH ({} entries, 5 runs): ProofOps {} -> {} (-{}), .holb {}B -> {}B (-{}B) | replay median={:.2}ms [{:.2}..{:.2}]ms -> {:.2}ms [{:.2}..{:.2}]ms",
                bench.entry_count,
                bench.original_proof_ops,
                bench.compressed_proof_ops,
                bench.original_proof_ops - bench.compressed_proof_ops,
                bench.original_holb_bytes,
                bench.compressed_holb_bytes,
                bench.original_holb_bytes - bench.compressed_holb_bytes,
                bench.before_median_ms,
                bench.before_min_ms,
                bench.before_max_ms,
                bench.after_median_ms,
                bench.after_min_ms,
                bench.after_max_ms,
            );
            assert!(bench.compressed_proof_ops < bench.original_proof_ops);
            assert!(bench.compressed_holb_bytes < bench.original_holb_bytes);
            Ok(())
        })();

        let _ = fs::remove_dir_all(&cas_dir);
        res.expect("positive_3 compression test failed");
    }

    #[test]
    fn negative_2_reject_compressed_proof_with_added_hypothesis() {
        let mut arena = HolArena::new();
        let tr = arena.mk_true();
        let concl = arena.mk_eq_typed(arena.ty_bool(), tr, tr);
        let thm_hash = hash_thm_concl(&arena, concl).expect("hash");

        // Original: valid closed proof `Refl(true)` (0 hyps, 0 axioms).
        let orig_holb = {
            let mut a = HolArena::new();
            let t = a.mk_true();
            let mut pb = ProofBuilder::new(&mut a);
            pb.refl(t);
            pb.encode_holb().expect("encode orig")
        };
        let spec = OriginalProofSpec {
            thm_hash,
            original_proof_hash: sha256(&orig_holb),
            original_used_axioms: 0,
            required_spec_dep: None,
        };

        // Hostile "compressed" proof: `Assume(true = true)` (same conclusion, 1 open hypothesis!).
        let open_hyp_holb = {
            let mut a = HolArena::new();
            let t = a.mk_true();
            let eq_tt = a.mk_eq_typed(a.ty_bool(), t, t);
            let mut pb = ProofBuilder::new(&mut a);
            pb.assume(eq_tt);
            pb.encode_holb().expect("encode open hyp")
        };

        let mut kernel = Kernel::new();
        let err = verify_compressed_proof(&mut kernel, &spec, &open_hyp_holb)
            .expect_err("compressed proof with open Assume hypothesis must be rejected");
        assert!(
            matches!(err, CompressionError::AddedHypotheses { hyp_count: 1 }),
            "expected AddedHypotheses, got {err:?}"
        );
    }

    #[test]
    fn negative_3_reject_axiom_widening_forbidden_axioms_and_altered_thm_hash() {
        // 3a. Original used `0` axioms (`Refl(0)`); hostile compressed proof widens to `HOL_CHOICE`!
        let (zero_spec, orig_zero_holb) = {
            let mut a = HolArena::new();
            let z = a.intern_term(TermKind::U32Lit(0));
            let concl = a.mk_eq_typed(a.ty_u32(), z, z);
            let h = hash_thm_concl(&a, concl).expect("hash");
            let mut pb = ProofBuilder::new(&mut a);
            pb.refl(z);
            let bytes = pb.encode_holb().expect("encode");
            (
                OriginalProofSpec {
                    thm_hash: h,
                    original_proof_hash: sha256(&bytes),
                    original_used_axioms: 0,
                    required_spec_dep: None,
                },
                bytes,
            )
        };
        let _ = orig_zero_holb;

        // Build a closed proof concluding `0 = 0` that smuggles `HOL_CHOICE` via `DeductAntisym` / `EqMp`
        // (or simply uses `FoundationalAxiom(HolChoice)` combined with `Refl(0)`):
        // Specifically: `a = FoundationalAxiom(HolChoice)` (concl P_choice), `b = Refl(0 = 0)` ->
        // `DeductAntisym(Refl(0), a)` gives `|- (0 = 0) = P_choice` with HOL_CHOICE, then
        // `EqMp(Sym(DeductAntisym(Refl(0), a)), a)` gives `|- 0 = 0` with `used_axioms = HOL_CHOICE`!
        let widened_choice_holb = {
            let mut a = HolArena::new();
            let b = a.ty_bool();
            let z = a.intern_term(TermKind::U32Lit(0));
            let eq00 = a.mk_eq_typed(a.ty_u32(), z, z);
            let mut pb = ProofBuilder::new(&mut a);
            let ax_choice = pb.foundational_axiom(FoundationalAxiomKind::HolChoice);
            let r0 = pb.refl(z);
            let d = pb.deduct(r0, ax_choice); // |- (0 = 0) = choice_ax  [HOL_CHOICE]
            let d_sym = pb.sym(d, eq00, b); // |- choice_ax = (0 = 0)  [HOL_CHOICE]
            pb.eq_mp(d_sym, ax_choice); // |- 0 = 0  [HOL_CHOICE]!
            pb.encode_holb().expect("encode widened choice")
        };
        let mut k1 = Kernel::new();
        let err_choice = verify_compressed_proof(&mut k1, &zero_spec, &widened_choice_holb)
            .expect_err("must reject 0 -> HOL_CHOICE axiom widening");
        assert!(
            matches!(
                err_choice,
                CompressionError::AxiomWidening {
                    original_axioms: 0,
                    widened_bits,
                    ..
                } if widened_bits == AxiomSet::HOL_CHOICE.0
            ),
            "expected AxiomWidening(HOL_CHOICE), got {err_choice:?}"
        );

        // 3b. Original used `WASM_SMALL_STEP`; hostile compressed proof widens with `WASM_EVAL_REFL`!
        let mut wb = holw_sdk::WasmBuilder::with_export("f");
        wb.i32_const(0);
        let tiny_wasm = wb.finish_narrow_verified().expect("tiny wasm");
        let tiny_wasm_hash = sha256(&tiny_wasm);

        let small_step_spec = {
            let mut a = HolArena::new();
            let mut pb = ProofBuilder::new(&mut a);
            pb.foundational_axiom(FoundationalAxiomKind::Wasm(WasmAxiomKind::AluStepEval {
                op: SymbolicAluOp::I32Add,
                a: 1,
                b: 2,
            }));
            let bytes = pb.encode_holb().expect("encode");
            let mut kt = Kernel::new();
            let (h, thm) = kt.verify_holb(&bytes).expect("verify small step");
            assert_eq!(thm.used_axioms.0, AxiomSet::WASM_SMALL_STEP.0);
            OriginalProofSpec {
                thm_hash: h,
                original_proof_hash: sha256(&bytes),
                original_used_axioms: thm.used_axioms.0,
                required_spec_dep: None,
            }
        };
        let widened_eval_holb = {
            let mut a = HolArena::new();
            let b = a.ty_bool();
            let mut pb = ProofBuilder::new(&mut a);
            let ss = pb.foundational_axiom(FoundationalAxiomKind::Wasm(
                WasmAxiomKind::AluStepEval {
                    op: SymbolicAluOp::I32Add,
                    a: 1,
                    b: 2,
                },
            ));
            let we = pb.wasm_eval(tiny_wasm_hash, vec![0, 0, 0, 0], 64);
            let d = pb.deduct(ss, we);
            let c_ss = {
                // Reconstruct `WASM_STEP Add 1 2 = 3` in `a`
                let c = pb.arena_mut().mk_const0(CONST_WASM_STEP);
                let op = pb
                    .arena_mut()
                    .intern_term(TermKind::U32Lit(u32::from(SymbolicAluOp::I32Add.opcode_byte())));
                let a1 = pb.arena_mut().intern_term(TermKind::U32Lit(1));
                let a2 = pb.arena_mut().intern_term(TermKind::U32Lit(2));
                let r3 = pb.arena_mut().intern_term(TermKind::U32Lit(3));
                let t0 = pb.arena_mut().mk_app(c, op);
                let t1 = pb.arena_mut().mk_app(t0, a1);
                let lhs = pb.arena_mut().mk_app(t1, a2);
                let tu = pb.arena().ty_u32();
                pb.arena_mut().mk_eq_typed(tu, lhs, r3)
            };
            let d_sym = pb.sym(d, c_ss, b);
            pb.eq_mp(d_sym, we);
            pb.encode_holb().expect("encode widened wasm_eval")
        };
        let mut k2 = Kernel::new();
        k2.register_wasm_module(tiny_wasm);
        let err_eval = verify_compressed_proof(&mut k2, &small_step_spec, &widened_eval_holb)
            .expect_err("must reject WASM_SMALL_STEP -> WASM_SMALL_STEP|WASM_EVAL_REFL widening");
        assert!(
            matches!(
                err_eval,
                CompressionError::AxiomWidening {
                    widened_bits,
                    ..
                } if widened_bits == AxiomSet::WASM_EVAL_REFL.0
            ),
            "expected AxiomWidening(WASM_EVAL_REFL), got {err_eval:?}"
        );

        // 3c. Forbidden unknown axiom tag inside raw `.holb` bytes!
        let mut bad_axiom_holb = Vec::new();
        bad_axiom_holb.extend_from_slice(b"HOLW");
        bad_axiom_holb.push(1); // version
        bad_axiom_holb.push(0); // 0 types
        bad_axiom_holb.push(0); // 0 terms
        bad_axiom_holb.push(1); // 1 op
        bad_axiom_holb.push(12); // FoundationalAxiom tag
        bad_axiom_holb.push(99); // unknown/forbidden axiom tag!
        let mut k3 = Kernel::new();
        let err_forb = verify_compressed_proof(&mut k3, &zero_spec, &bad_axiom_holb)
            .expect_err("must reject forbidden unknown axiom tag");
        assert!(
            matches!(err_forb, CompressionError::AxiomWidening { .. }),
            "expected AxiomWidening for forbidden tag, got {err_forb:?}"
        );

        // 3d. Altered `thm_hash` (valid closed proof of `1 = 1` offered for `0 = 0`)!
        let wrong_thm_holb = {
            let mut a = HolArena::new();
            let one = a.intern_term(TermKind::U32Lit(1));
            let mut pb = ProofBuilder::new(&mut a);
            pb.refl(one);
            pb.encode_holb().expect("encode 1=1")
        };
        let mut k4 = Kernel::new();
        let err_hash = verify_compressed_proof(&mut k4, &zero_spec, &wrong_thm_holb)
            .expect_err("must reject altered thm_hash");
        assert!(
            matches!(err_hash, CompressionError::ThmHashMismatch { expected, .. } if expected == zero_spec.thm_hash),
            "expected ThmHashMismatch, got {err_hash:?}"
        );
    }

    #[test]
    fn dead_ops_and_duplicate_refl_ref_thm_are_eliminated() {
        let mut a = HolArena::new();
        let z = a.intern_term(TermKind::U32Lit(0));
        let one = a.intern_term(TermKind::U32Lit(1));
        let two = a.intern_term(TermKind::U32Lit(2));
        let mut pb = ProofBuilder::new(&mut a);
        let _dead1 = pb.refl(one);
        let _dead2 = pb.refl(two);
        let r0a = pb.refl(z);
        let r0b = pb.refl(z);
        let r0c = pb.refl(z);
        let t1 = pb.trans(r0a, r0b);
        let _final = pb.trans(t1, r0c);
        let bloated = pb.encode_holb().expect("encode bloated");

        let (compressed, orig_ops, comp_ops) = compress_holb_ops(&bloated).expect("compress");
        assert_eq!(orig_ops, 7);
        assert_eq!(comp_ops, 1, "expected 7 bloated ops to collapse to 1 Refl(0)");
        assert!(compressed.len() < bloated.len());

        let mut k_orig = Kernel::new();
        let (h_orig, t_orig) = k_orig.verify_holb(&bloated).expect("verify orig");
        let spec = OriginalProofSpec {
            thm_hash: h_orig,
            original_proof_hash: sha256(&bloated),
            original_used_axioms: t_orig.used_axioms.0,
            required_spec_dep: None,
        };
        let mut k_comp = Kernel::new();
        let verified = verify_compressed_proof(&mut k_comp, &spec, &compressed).expect("verify");
        assert_eq!(verified.thm_hash, h_orig);
        assert_eq!(verified.compressed_proof_ops, 1);
    }
}
