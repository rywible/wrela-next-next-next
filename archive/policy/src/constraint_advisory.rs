//! Strictly advisory Layer 2 diagnostic gate for counterfactual constraint
//! profiling (PR-41).
//!
//! Enforces the PR-41 trust boundary:
//! 1. **Zero mutation**: `CasStoreIntegritySnapshot` verifies exact byte-for-byte
//!    SHA-256 identity of `ledger.jsonl`, `scores.jsonl`, `blobs/`, and every
//!    other file inside any referenced CAS directory before and after profiling.
//! 2. **Zero activation**: returns `AdvisoryRelaxationCertificate` (never an
//!    `ActivationPatch` or `SwitchCertificate`), so profiling can never invoke
//!    `Activator::activate`.
//! 3. **Soundness gates**: rejects any candidate relaxation lacking valid
//!    `C_strict ==> C_weak` (`generalization_thm_hash`) and `C_weak ==> UserInvariants`
//!    (`safety_thm_hash`) proofs verified in an isolated ephemeral `Core::in_memory()`,
//!    violating any declared safety invariant, lacking a concrete distinguishing
//!    trace with observable delta, or lacking a valid unified diff patch.

use std::collections::BTreeMap;
use std::fmt;
use std::fs;
use std::path::Path;

use archive_theories::effects::admit_effects_theory;
use holw_core::core::Core;
use holw_core::relation::{Relationship, ALLOWED_FOUNDATIONAL_AXIOMS};
use holw_core::sha256::{sha256, to_hex, Hash, Sha256};

/// Explicit boundary attestation emitted with every constraint-profiler report.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct AdvisoryBoundaryStatus {
    pub diagnostic_only: bool,
    pub ledger_mutated: bool,
    pub activator_invoked: bool,
}

impl AdvisoryBoundaryStatus {
    pub const STRICT_DIAGNOSTIC: Self = Self {
        diagnostic_only: true,
        ledger_mutated: false,
        activator_invoked: false,
    };
}

/// Exact byte-for-byte SHA-256 inventory of a CAS directory (`ledger.jsonl`,
/// `scores.jsonl`, `blobs/*`, audit files) used to verify zero mutations during
/// strictly offline diagnostic runs.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CasStoreIntegritySnapshot {
    pub exists: bool,
    pub files: BTreeMap<String, Hash>,
    pub root_sha256: Hash,
}

impl CasStoreIntegritySnapshot {
    pub fn capture(cas_dir: &Path) -> Result<Self, String> {
        if !cas_dir.exists() {
            let root_sha256 = sha256(b"WRELA-CAS-SNAP-EMPTY-V1");
            return Ok(Self {
                exists: false,
                files: BTreeMap::new(),
                root_sha256,
            });
        }
        let mut files = BTreeMap::new();
        collect_dir_hashes(cas_dir, cas_dir, &mut files)?;
        let mut h = Sha256::new();
        h.update(b"WRELA-CAS-SNAP-V1\0");
        h.update(&(files.len() as u64).to_le_bytes());
        for (rel, digest) in &files {
            h.update(&(rel.len() as u64).to_le_bytes());
            h.update(rel.as_bytes());
            h.update(digest);
        }
        Ok(Self {
            exists: true,
            files,
            root_sha256: h.finalize(),
        })
    }

    pub fn verify_unmutated(&self, cas_dir: &Path) -> Result<(), AdvisoryRelaxationGateError> {
        let after = Self::capture(cas_dir).map_err(|detail| {
            AdvisoryRelaxationGateError::LedgerMutationDetected { detail }
        })?;
        if self.exists != after.exists || self.files != after.files || self.root_sha256 != after.root_sha256 {
            return Err(AdvisoryRelaxationGateError::LedgerMutationDetected {
                detail: format!(
                    "CAS directory {} mutated during offline diagnostic run: before_root={} ({} files) vs after_root={} ({} files)",
                    cas_dir.display(),
                    to_hex(&self.root_sha256),
                    self.files.len(),
                    to_hex(&after.root_sha256),
                    after.files.len()
                ),
            });
        }
        Ok(())
    }
}

fn collect_dir_hashes(
    root: &Path,
    dir: &Path,
    out: &mut BTreeMap<String, Hash>,
) -> Result<(), String> {
    let mut entries: Vec<_> = fs::read_dir(dir)
        .map_err(|e| format!("read dir {}: {e}", dir.display()))?
        .collect::<Result<Vec<_>, _>>()
        .map_err(|e| format!("iterate dir {}: {e}", dir.display()))?;
    entries.sort_by_key(|e| e.file_name());
    for entry in entries {
        let path = entry.path();
        let meta = entry
            .metadata()
            .map_err(|e| format!("metadata {}: {e}", path.display()))?;
        if meta.is_dir() {
            collect_dir_hashes(root, &path, out)?;
        } else if meta.is_file() {
            let bytes =
                fs::read(&path).map_err(|e| format!("read file {}: {e}", path.display()))?;
            let rel = path
                .strip_prefix(root)
                .unwrap_or(&path)
                .to_string_lossy()
                .replace('\\', "/");
            out.insert(rel, sha256(&bytes));
        }
    }
    Ok(())
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AdvisoryRelaxationGateError {
    SafetyInvariantViolated { detail: String },
    MissingOrInvalidGeneralizationProof { detail: String },
    MissingOrInvalidSafetyProof { detail: String },
    MissingDistinguishingTrace { detail: String },
    InvalidUnifiedDiff { detail: String },
    LedgerMutationDetected { detail: String },
}

impl fmt::Display for AdvisoryRelaxationGateError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::SafetyInvariantViolated { detail } => {
                write!(f, "safety invariant violated by candidate relaxation: {detail}")
            }
            Self::MissingOrInvalidGeneralizationProof { detail } => {
                write!(f, "missing or invalid C_strict ==> C_weak proof: {detail}")
            }
            Self::MissingOrInvalidSafetyProof { detail } => {
                write!(
                    f,
                    "missing or invalid C_weak ==> UserInvariants proof: {detail}"
                )
            }
            Self::MissingDistinguishingTrace { detail } => {
                write!(f, "missing concrete distinguishing trace: {detail}")
            }
            Self::InvalidUnifiedDiff { detail } => {
                write!(f, "invalid unified diff patch: {detail}")
            }
            Self::LedgerMutationDetected { detail } => {
                write!(f, "forbidden CAS ledger mutation detected: {detail}")
            }
        }
    }
}

impl std::error::Error for AdvisoryRelaxationGateError {}

/// Input submitted by `archive/discovery` to the Layer 2 advisory relaxation gate.
#[derive(Debug, Clone)]
pub struct AdvisoryRelaxationGateInput<'a> {
    pub candidate_id: &'a str,
    pub safety_invariants_preserved: bool,
    pub safety_violation_reason: Option<&'a str>,
    pub generalization_thm_hash: Hash,
    pub generalization_holb: &'a [u8],
    pub safety_thm_hash: Hash,
    pub safety_holb: &'a [u8],
    pub distinguishing_trace_len: usize,
    pub distinguishing_delta_nonempty: bool,
    pub unified_diff: &'a str,
}

/// Strictly diagnostic certificate returned by Layer 2 policy validation.
/// Structurally separate from `ActivationPatch` and `SwitchCertificate`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AdvisoryRelaxationCertificate {
    pub candidate_id: String,
    pub boundary: AdvisoryBoundaryStatus,
    pub generalization_thm_hash: Hash,
    pub safety_thm_hash: Hash,
    pub verified_in_ephemeral_core: bool,
}

/// Validates a candidate constraint relaxation at the Layer 2 policy boundary
/// inside a fresh ephemeral `Core::in_memory()`.
///
/// Never mutates any external CAS ledger and never activates any contract.
pub fn validate_advisory_relaxation(
    input: &AdvisoryRelaxationGateInput<'_>,
) -> Result<AdvisoryRelaxationCertificate, AdvisoryRelaxationGateError> {
    if !input.safety_invariants_preserved {
        return Err(AdvisoryRelaxationGateError::SafetyInvariantViolated {
            detail: input
                .safety_violation_reason
                .unwrap_or("candidate relaxation violates a declared safety invariant")
                .to_owned(),
        });
    }
    if input.distinguishing_trace_len == 0 || !input.distinguishing_delta_nonempty {
        return Err(AdvisoryRelaxationGateError::MissingDistinguishingTrace {
            detail: format!(
                "candidate `{}` lacks a concrete distinguishing trace with observable delta between C_strict and C_weak",
                input.candidate_id
            ),
        });
    }
    if input.generalization_thm_hash == [0u8; 32] || input.generalization_holb.is_empty() {
        return Err(
            AdvisoryRelaxationGateError::MissingOrInvalidGeneralizationProof {
                detail: format!(
                    "candidate `{}` lacks a C_strict ==> C_weak HOL-W proof",
                    input.candidate_id
                ),
            },
        );
    }
    if input.safety_thm_hash == [0u8; 32] || input.safety_holb.is_empty() {
        return Err(AdvisoryRelaxationGateError::MissingOrInvalidSafetyProof {
            detail: format!(
                "candidate `{}` lacks a C_weak ==> UserInvariants HOL-W proof",
                input.candidate_id
            ),
        });
    }
    if !input.unified_diff.contains("--- ")
        || !input.unified_diff.contains("+++ ")
        || !input.unified_diff.contains("@@ ")
    {
        return Err(AdvisoryRelaxationGateError::InvalidUnifiedDiff {
            detail: format!(
                "candidate `{}` unified diff missing standard `---`/`+++`/`@@` headers",
                input.candidate_id
            ),
        });
    }

    // Independently verify BOTH HOL-W proofs inside an isolated ephemeral `Core::in_memory()`.
    let mut ephemeral = Core::in_memory();
    let _ = admit_effects_theory(&mut ephemeral).map_err(|e| {
        AdvisoryRelaxationGateError::MissingOrInvalidGeneralizationProof {
            detail: format!("ephemeral effects theory setup failed: {e}"),
        }
    })?;

    let gen_entry = ephemeral
        .admit(input.generalization_holb, Relationship::Theorem)
        .map_err(|e| {
            AdvisoryRelaxationGateError::MissingOrInvalidGeneralizationProof {
                detail: format!("Core::admit rejected generalization proof: {e}"),
            }
        })?;
    if (gen_entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS) != 0 {
        return Err(
            AdvisoryRelaxationGateError::MissingOrInvalidGeneralizationProof {
                detail: format!(
                    "forbidden axioms in generalization proof: 0x{:x}",
                    gen_entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS
                ),
            },
        );
    }
    if gen_entry.thm_hash != input.generalization_thm_hash {
        return Err(
            AdvisoryRelaxationGateError::MissingOrInvalidGeneralizationProof {
                detail: format!(
                    "generalization theorem hash mismatch: expected {}, got {}",
                    to_hex(&input.generalization_thm_hash),
                    to_hex(&gen_entry.thm_hash)
                ),
            },
        );
    }

    let saf_entry = ephemeral
        .admit(input.safety_holb, Relationship::Theorem)
        .map_err(|e| AdvisoryRelaxationGateError::MissingOrInvalidSafetyProof {
            detail: format!("Core::admit rejected safety proof: {e}"),
        })?;
    if (saf_entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS) != 0 {
        return Err(AdvisoryRelaxationGateError::MissingOrInvalidSafetyProof {
            detail: format!(
                "forbidden axioms in safety proof: 0x{:x}",
                saf_entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS
            ),
        });
    }
    if saf_entry.thm_hash != input.safety_thm_hash {
        return Err(AdvisoryRelaxationGateError::MissingOrInvalidSafetyProof {
            detail: format!(
                "safety theorem hash mismatch: expected {}, got {}",
                to_hex(&input.safety_thm_hash),
                to_hex(&saf_entry.thm_hash)
            ),
        });
    }

    Ok(AdvisoryRelaxationCertificate {
        candidate_id: input.candidate_id.to_owned(),
        boundary: AdvisoryBoundaryStatus::STRICT_DIAGNOSTIC,
        generalization_thm_hash: gen_entry.thm_hash,
        safety_thm_hash: saf_entry.thm_hash,
        verified_in_ephemeral_core: true,
    })
}

#[cfg(test)]
mod tests {
    use std::sync::atomic::{AtomicU64, Ordering};

    use super::*;

    static SEQ: AtomicU64 = AtomicU64::new(0);

    #[test]
    fn cas_integrity_snapshot_detects_any_byte_mutation_and_passes_when_untouched() {
        let n = SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!("wrela_pr41_snap_{}_{n}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(dir.join("blobs")).unwrap();
        fs::write(dir.join("ledger.jsonl"), b"{\"entry\":1}\n").unwrap();
        fs::write(dir.join("scores.jsonl"), b"{\"score\":1}\n").unwrap();
        fs::write(dir.join("blobs/abc.bin"), b"payload").unwrap();

        let snap = CasStoreIntegritySnapshot::capture(&dir).expect("capture");
        assert_eq!(snap.files.len(), 3);
        snap.verify_unmutated(&dir).expect("unchanged CAS passes");

        // Any write to ledger.jsonl must be caught immediately.
        fs::write(dir.join("ledger.jsonl"), b"{\"entry\":1}\n{\"entry\":2}\n").unwrap();
        assert!(matches!(
            snap.verify_unmutated(&dir),
            Err(AdvisoryRelaxationGateError::LedgerMutationDetected { .. })
        ));
        let _ = fs::remove_dir_all(&dir);
    }
}
