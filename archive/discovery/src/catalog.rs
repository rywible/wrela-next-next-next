//! Read-only mechanical CAS theorem index and `wrela catalog sync` backend (Stage 4 PR-44).
//!
//! Strictly read-only toward `core/`:
//! - `build_mechanical_catalog` and `sync_mechanical_catalog` take `&Core`, enforcing
//!   ledger immutability at compile time.
//! - Generates one deterministic JSONL line per admitted `thm_hash`, sorted by
//!   `entry_id` ascending, with zero human prose.
//! - Uses zero external crates and iterative, depth- and visit-bounded HOL-W AST
//!   traversal so shared term DAGs never overflow the call stack.

use std::collections::{BTreeSet, HashMap, HashSet};
use std::fmt::Write as _;
use std::fs::{self, File, OpenOptions};
use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use archive_policy::obligation::collect_probabilistic_thm_hashes_from_core;
use archive_policy::verify_deductive_thm_isolation;
use archive_prelude::admit_prelude;
use archive_provers::admit_wrapping_i32_theory_library;
use archive_theories::{admit_logic, admit_nat_list};
use holw_core::core::Core;
use holw_core::hol::{
    HolArena, Kernel, TermId, TermKind, TypeId, TypeKind, CONST_BYTES_GET32, CONST_BYTES_GET8,
    CONST_BYTES_LEN, CONST_CHOICE, CONST_ENCODE_I32_LE, CONST_EQ, CONST_EVAL_WASM,
    CONST_IND_TYPE_ID, CONST_OUTCOME_OK_I32, CONST_PACK_WCHK_INPUT, CONST_U64_ADD, CONST_U64_LE,
    CONST_U64_SUB, CONST_VM_CALL_DEPTH, CONST_VM_DONE, CONST_VM_FUEL, CONST_VM_FUEL_LT,
    CONST_VM_FUNC, CONST_VM_GLOBAL, CONST_VM_INIT, CONST_VM_LOCAL, CONST_VM_MEM32, CONST_VM_MEM8,
    CONST_VM_MEM_LEN, CONST_VM_PC, CONST_VM_RESULT, CONST_VM_RET_OK, CONST_VM_RET_VAL,
    CONST_VM_RUN, CONST_WASM_BYTES, CONST_WASM_DECODE_OK, CONST_WASM_IS_OK, CONST_WASM_STEP,
    MAX_AST_DEPTH, TY_BOOL, TY_BYTES, TY_FUN, TY_HASH, TY_OUTCOME, TY_U32, TY_U64, TY_VM_STATE,
};
use holw_core::relation::{AdmitEntry, Relationship};
use holw_core::sha256::{from_hex, sha256, to_hex, Hash, Sha256};
use holw_core::wasm::{Val, VmOutcome};
use holw_sdk::v2::{
    hash_v2_thm_from_legacy, hv2_file_untagged, hv2_tagged, map_legacy_const_to_v2, Digest128,
    DIGEST_ALG_NAME_V2,
};
use holw_sdk::{C_AND, C_IMP, C_TRUE};

use crate::machine_check::push_json_str;
use crate::store::ensure_outside_cas_ledger;

pub const CATALOG_SCHEMA_VERSION: u32 = 1;
pub const V1_DIGEST_ALG: &str = "v1:sha256";
pub const V2_DIGEST_ALG: &str = DIGEST_ALG_NAME_V2;
pub const DEFAULT_V2_DIGEST_ALG: &str = V2_DIGEST_ALG;
/// Kept at `V1_DIGEST_ALG` for compatibility with unmodifiable Layer-1 PR-44/45/46
/// tests (`pr44_catalog_sync`, `pr45_catalog_curation`, `pr45_catalog_cli`,
/// `pr46_catalog_cli`), `archive/provers/src/catalog_loader.rs`, and kernel-zone
/// `scripts/check-scope-isolation.sh` until PR-50 retires Layer-1 `Core`.
/// Use `CatalogDigestAlg::default()` (`CatalogDigestAlg::V2Sha512Sha3_512`) or
/// `V2_DIGEST_ALG` for v2 catalog writers.
pub const DEFAULT_DIGEST_ALG: &str = V1_DIGEST_ALG;
pub const DEFAULT_CURATION_QUEUE_LIMIT: usize = 20;

/// Domain separation prefix hashed before `canonical_statement` UTF-8 bytes when
/// computing `v1:sha256` `MechanicalCatalogRow::statement_digest`:
/// `SHA-256(b"HOLW-STMT-V1\0" || canonical_statement.as_bytes())`.
pub const STATEMENT_DIGEST_DOMAIN: &[u8] = b"HOLW-STMT-V1\0";

/// Domain separation prefix hashed before `canonical_statement` UTF-8 bytes when
/// computing `v2:sha512+sha3_512` `statement_digest`:
/// `SHA-512(b"HOLW-STMT-V2\0" || stmt) || SHA3-512(b"HOLW-STMT-V2\0" || stmt)`.
pub const STATEMENT_DIGEST_DOMAIN_V2: &[u8] = b"HOLW-STMT-V2\0";

/// Domain separation prefixes used when projecting Layer-1 32-byte `Core` hashes
/// (`thm_hash` fallback for legacy non-0x07 terms, `proof_hash`, `module_hash`)
/// into 128-byte `v2:sha512+sha3_512` `Digest128` catalog identifiers.
pub const CATALOG_V2_THM_DOMAIN: &[u8] = b"WRELA-CAT-V2-THM\0";
pub const CATALOG_V2_PROOF_DOMAIN: &[u8] = b"WRELA-CAT-V2-PROOF\0";
pub const CATALOG_V2_MODULE_DOMAIN: &[u8] = b"WRELA-CAT-V2-MODULE\0";

const MAX_TERM_VISITS: usize = 500_000;
const MAX_CANONICAL_CHARS: usize = 4 * 1024 * 1024;
const INLINE_BYTES_LIT_MAX: usize = 32;

static TMP_CATALOG_SEQ: AtomicU64 = AtomicU64::new(0);

// Well-known archive constant IDs used for canonical pretty-printing.
const C_FORALL: u32 = 0x3000_0001;
const C_FALSE: u32 = 0x3000_0002;
const C_NOT: u32 = 0x3000_0003;
const C_OR: u32 = 0x3000_0004;
const C_EXISTS: u32 = 0x3000_0005;
const C_COND: u32 = 0x3000_0006;

/// Deductive vs probabilistic proof-scope classification for mechanical catalog rows.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CatalogProofScope {
    Deductive,
    Probabilistic,
}

impl CatalogProofScope {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Deductive => "deductive",
            Self::Probabilistic => "probabilistic",
        }
    }

    pub fn parse(s: &str) -> Result<Self, String> {
        match s {
            "deductive" => Ok(Self::Deductive),
            "probabilistic" => Ok(Self::Probabilistic),
            other => Err(format!("unknown proof_scope `{other}`")),
        }
    }
}

/// Cryptographic digest algorithm used for catalog snapshots (`mechanical.jsonl`,
/// curated cards, and blind curation dossiers).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub enum CatalogDigestAlg {
    /// Legacy Layer-1 SHA-256 (`"v1:sha256"`, 64 lowercase hex chars).
    V1Sha256,
    /// Stage 4 Layer-0 dual-family FIPS SHA-512 || SHA3-512 (`"v2:sha512+sha3_512"`, 256 lowercase hex chars).
    #[default]
    V2Sha512Sha3_512,
}

impl CatalogDigestAlg {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::V1Sha256 => V1_DIGEST_ALG,
            Self::V2Sha512Sha3_512 => V2_DIGEST_ALG,
        }
    }

    pub const fn hex_len(self) -> usize {
        match self {
            Self::V1Sha256 => 64,
            Self::V2Sha512Sha3_512 => 256,
        }
    }

    /// Parses strict canonical wire names (`"v1:sha256"` or `"v2:sha512+sha3_512"`).
    pub fn parse_wire(s: &str) -> Result<Self, String> {
        match s {
            V1_DIGEST_ALG => Ok(Self::V1Sha256),
            V2_DIGEST_ALG => Ok(Self::V2Sha512Sha3_512),
            other => Err(format!(
                "unsupported digest_alg `{other}` (expected `{V1_DIGEST_ALG}` or `{V2_DIGEST_ALG}`)"
            )),
        }
    }

    /// Parses CLI / API selectors (`"v1"`, `"v1:sha256"`, `"v2"`, `"v2:sha512+sha3_512"`).
    pub fn parse(s: &str) -> Result<Self, String> {
        match s.trim().to_ascii_lowercase().as_str() {
            "v1" | "v1:sha256" => Ok(Self::V1Sha256),
            "v2" | "v2:sha512+sha3_512" => Ok(Self::V2Sha512Sha3_512),
            other => Err(format!(
                "unknown digest algorithm `{other}` (expected v1|v2|v1:sha256|v2:sha512+sha3_512)"
            )),
        }
    }
}

/// Digest-algorithm-agile representation of a catalog row's `relationship` hashes
/// (64-hex for `v1:sha256`, 256-hex for `v2:sha512+sha3_512`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CatalogRelationship {
    Theorem,
    Implements {
        spec_hash: String,
        module_hash: String,
    },
    Refines {
        old_module_hash: String,
        new_module_hash: String,
        spec_hash: String,
    },
    Equivalent {
        lhs_hash: String,
        rhs_hash: String,
    },
    SoundChecker {
        checker_hash: String,
        spec_hash: String,
    },
    ResourceBound {
        module_hash: String,
        max_fuel: u64,
    },
    RegisterChecker {
        checker_id: u32,
        checker_hash: String,
        soundness_thm_hash: String,
        switch_thm_hash: String,
        parent_checker_id: u32,
    },
}

impl CatalogRelationship {
    fn from_legacy_v1(rel: &Relationship) -> Self {
        match rel {
            Relationship::Theorem => Self::Theorem,
            Relationship::Implements {
                spec_hash,
                module_hash,
            } => Self::Implements {
                spec_hash: to_hex(spec_hash),
                module_hash: to_hex(module_hash),
            },
            Relationship::Refines {
                old_module_hash,
                new_module_hash,
                spec_hash,
            } => Self::Refines {
                old_module_hash: to_hex(old_module_hash),
                new_module_hash: to_hex(new_module_hash),
                spec_hash: to_hex(spec_hash),
            },
            Relationship::Equivalent { lhs_hash, rhs_hash } => Self::Equivalent {
                lhs_hash: to_hex(lhs_hash),
                rhs_hash: to_hex(rhs_hash),
            },
            Relationship::SoundChecker {
                checker_hash,
                spec_hash,
            } => Self::SoundChecker {
                checker_hash: to_hex(checker_hash),
                spec_hash: to_hex(spec_hash),
            },
            Relationship::ResourceBound {
                module_hash,
                max_fuel,
            } => Self::ResourceBound {
                module_hash: to_hex(module_hash),
                max_fuel: *max_fuel,
            },
            Relationship::RegisterChecker {
                checker_id,
                checker_hash,
                soundness_thm_hash,
                switch_thm_hash,
                parent_checker_id,
            } => Self::RegisterChecker {
                checker_id: *checker_id,
                checker_hash: to_hex(checker_hash),
                soundness_thm_hash: to_hex(soundness_thm_hash),
                switch_thm_hash: to_hex(switch_thm_hash),
                parent_checker_id: *parent_checker_id,
            },
        }
    }

    fn from_legacy_v2(
        rel: &Relationship,
        kernel: &Kernel,
        thm_cache: &mut HashMap<Hash, (Hash, String)>,
        mod_cache: &mut HashMap<Hash, (Hash, String)>,
    ) -> (Self, Relationship) {
        match rel {
            Relationship::Theorem => (Self::Theorem, Relationship::Theorem),
            Relationship::Implements {
                spec_hash,
                module_hash,
            } => {
                let (sh_p, sh_hex) = derive_v2_thm_cached(kernel, *spec_hash, false, thm_cache);
                let (mh_p, mh_hex) = derive_v2_module_cached(*module_hash, mod_cache);
                (
                    Self::Implements {
                        spec_hash: sh_hex,
                        module_hash: mh_hex,
                    },
                    Relationship::Implements {
                        spec_hash: sh_p,
                        module_hash: mh_p,
                    },
                )
            }
            Relationship::Refines {
                old_module_hash,
                new_module_hash,
                spec_hash,
            } => {
                let (oh_p, oh_hex) = derive_v2_module_cached(*old_module_hash, mod_cache);
                let (nh_p, nh_hex) = derive_v2_module_cached(*new_module_hash, mod_cache);
                let (sh_p, sh_hex) = derive_v2_thm_cached(kernel, *spec_hash, false, thm_cache);
                (
                    Self::Refines {
                        old_module_hash: oh_hex,
                        new_module_hash: nh_hex,
                        spec_hash: sh_hex,
                    },
                    Relationship::Refines {
                        old_module_hash: oh_p,
                        new_module_hash: nh_p,
                        spec_hash: sh_p,
                    },
                )
            }
            Relationship::Equivalent { lhs_hash, rhs_hash } => {
                let (lh_p, lh_hex) = derive_v2_module_cached(*lhs_hash, mod_cache);
                let (rh_p, rh_hex) = derive_v2_module_cached(*rhs_hash, mod_cache);
                (
                    Self::Equivalent {
                        lhs_hash: lh_hex,
                        rhs_hash: rh_hex,
                    },
                    Relationship::Equivalent {
                        lhs_hash: lh_p,
                        rhs_hash: rh_p,
                    },
                )
            }
            Relationship::SoundChecker {
                checker_hash,
                spec_hash,
            } => {
                let (ch_p, ch_hex) = derive_v2_module_cached(*checker_hash, mod_cache);
                let (sh_p, sh_hex) = derive_v2_thm_cached(kernel, *spec_hash, false, thm_cache);
                (
                    Self::SoundChecker {
                        checker_hash: ch_hex,
                        spec_hash: sh_hex,
                    },
                    Relationship::SoundChecker {
                        checker_hash: ch_p,
                        spec_hash: sh_p,
                    },
                )
            }
            Relationship::ResourceBound {
                module_hash,
                max_fuel,
            } => {
                let (mh_p, mh_hex) = derive_v2_module_cached(*module_hash, mod_cache);
                (
                    Self::ResourceBound {
                        module_hash: mh_hex,
                        max_fuel: *max_fuel,
                    },
                    Relationship::ResourceBound {
                        module_hash: mh_p,
                        max_fuel: *max_fuel,
                    },
                )
            }
            Relationship::RegisterChecker {
                checker_id,
                checker_hash,
                soundness_thm_hash,
                switch_thm_hash,
                parent_checker_id,
            } => {
                let (ch_p, ch_hex) = derive_v2_module_cached(*checker_hash, mod_cache);
                let (st_p, st_hex) =
                    derive_v2_thm_cached(kernel, *soundness_thm_hash, false, thm_cache);
                let (sw_p, sw_hex) =
                    derive_v2_thm_cached(kernel, *switch_thm_hash, false, thm_cache);
                (
                    Self::RegisterChecker {
                        checker_id: *checker_id,
                        checker_hash: ch_hex,
                        soundness_thm_hash: st_hex,
                        switch_thm_hash: sw_hex,
                        parent_checker_id: *parent_checker_id,
                    },
                    Relationship::RegisterChecker {
                        checker_id: *checker_id,
                        checker_hash: ch_p,
                        soundness_thm_hash: st_p,
                        switch_thm_hash: sw_p,
                        parent_checker_id: *parent_checker_id,
                    },
                )
            }
        }
    }

    fn validate_digests(&self, digest_alg: &str) -> Result<(), String> {
        let check = |field: &str, hex: &str| -> Result<(), String> {
            if is_valid_digest_hex_for(digest_alg, hex) {
                Ok(())
            } else {
                Err(format!(
                    "invalid relationship.{field} digest `{hex}` for digest_alg `{digest_alg}`"
                ))
            }
        };
        match self {
            Self::Theorem => Ok(()),
            Self::Implements {
                spec_hash,
                module_hash,
            } => {
                check("spec_hash", spec_hash)?;
                check("module_hash", module_hash)
            }
            Self::Refines {
                old_module_hash,
                new_module_hash,
                spec_hash,
            } => {
                check("old_module_hash", old_module_hash)?;
                check("new_module_hash", new_module_hash)?;
                check("spec_hash", spec_hash)
            }
            Self::Equivalent { lhs_hash, rhs_hash } => {
                check("lhs_hash", lhs_hash)?;
                check("rhs_hash", rhs_hash)
            }
            Self::SoundChecker {
                checker_hash,
                spec_hash,
            } => {
                check("checker_hash", checker_hash)?;
                check("spec_hash", spec_hash)
            }
            Self::ResourceBound { module_hash, .. } => check("module_hash", module_hash),
            Self::RegisterChecker {
                checker_hash,
                soundness_thm_hash,
                switch_thm_hash,
                ..
            } => {
                check("checker_hash", checker_hash)?;
                check("soundness_thm_hash", soundness_thm_hash)?;
                check("switch_thm_hash", switch_thm_hash)
            }
        }
    }

    fn to_legacy_prefix(&self) -> Result<Relationship, String> {
        match self {
            Self::Theorem => Ok(Relationship::Theorem),
            Self::Implements {
                spec_hash,
                module_hash,
            } => Ok(Relationship::Implements {
                spec_hash: prefix_hash_from_validated_hex(spec_hash)?,
                module_hash: prefix_hash_from_validated_hex(module_hash)?,
            }),
            Self::Refines {
                old_module_hash,
                new_module_hash,
                spec_hash,
            } => Ok(Relationship::Refines {
                old_module_hash: prefix_hash_from_validated_hex(old_module_hash)?,
                new_module_hash: prefix_hash_from_validated_hex(new_module_hash)?,
                spec_hash: prefix_hash_from_validated_hex(spec_hash)?,
            }),
            Self::Equivalent { lhs_hash, rhs_hash } => Ok(Relationship::Equivalent {
                lhs_hash: prefix_hash_from_validated_hex(lhs_hash)?,
                rhs_hash: prefix_hash_from_validated_hex(rhs_hash)?,
            }),
            Self::SoundChecker {
                checker_hash,
                spec_hash,
            } => Ok(Relationship::SoundChecker {
                checker_hash: prefix_hash_from_validated_hex(checker_hash)?,
                spec_hash: prefix_hash_from_validated_hex(spec_hash)?,
            }),
            Self::ResourceBound {
                module_hash,
                max_fuel,
            } => Ok(Relationship::ResourceBound {
                module_hash: prefix_hash_from_validated_hex(module_hash)?,
                max_fuel: *max_fuel,
            }),
            Self::RegisterChecker {
                checker_id,
                checker_hash,
                soundness_thm_hash,
                switch_thm_hash,
                parent_checker_id,
            } => Ok(Relationship::RegisterChecker {
                checker_id: *checker_id,
                checker_hash: prefix_hash_from_validated_hex(checker_hash)?,
                soundness_thm_hash: prefix_hash_from_validated_hex(soundness_thm_hash)?,
                switch_thm_hash: prefix_hash_from_validated_hex(switch_thm_hash)?,
                parent_checker_id: *parent_checker_id,
            }),
        }
    }
}

/// One deterministic machine-extracted catalog row backed by `Core::replay`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MechanicalCatalogRow {
    pub schema_version: u32,
    pub digest_alg: String,
    pub entry_id: u64,
    pub thm_hash: Hash,
    pub thm_hash_hex: String,
    pub proof_hash: Hash,
    pub proof_hash_hex: String,
    pub checker_id: u32,
    pub relationship: Relationship,
    pub catalog_relationship: CatalogRelationship,
    pub used_axioms: u32,
    pub proof_scope: CatalogProofScope,
    pub used_thms: Vec<Hash>,
    pub used_thms_hex: Vec<String>,
    pub used_modules: Vec<Hash>,
    pub used_modules_hex: Vec<String>,
    pub canonical_statement: String,
    pub statement_digest: Hash,
    pub statement_digest_hex: String,
    pub type_signature: String,
    pub head_symbols: Vec<String>,
    pub binder_arity: usize,
    pub term_nodes: usize,
    pub reuse_count: usize,
    pub admitted_commit: String,
}

/// Summary report returned by `sync_mechanical_catalog` / `sync_mechanical_catalog_with_alg`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CatalogSyncReport {
    pub out_path: PathBuf,
    pub row_count: usize,
    pub total_entries_scanned: usize,
    pub deductive_count: usize,
    pub probabilistic_count: usize,
    pub digest_alg: String,
    pub file_sha256: Hash,
    pub file_digest: String,
    pub check_only: bool,
    pub changed: bool,
    pub admitted_commit: String,
}

impl CatalogSyncReport {
    pub fn to_json(&self) -> String {
        let mut out = String::with_capacity(512);
        let _ = write!(out, r#"{{"schema_version":{},"out_path":"#, CATALOG_SCHEMA_VERSION);
        push_json_str(&mut out, &self.out_path.to_string_lossy());
        let _ = write!(
            out,
            r#","row_count":{},"total_entries_scanned":{},"deductive_count":{},"probabilistic_count":{},"digest_alg":"#,
            self.row_count,
            self.total_entries_scanned,
            self.deductive_count,
            self.probabilistic_count,
        );
        push_json_str(&mut out, &self.digest_alg);
        let _ = write!(
            out,
            r#","file_sha256":"{}","file_digest":"#,
            to_hex(&self.file_sha256),
        );
        push_json_str(&mut out, &self.file_digest);
        let _ = write!(
            out,
            r#","check_only":{},"changed":{},"admitted_commit":"#,
            if self.check_only { "true" } else { "false" },
            if self.changed { "true" } else { "false" },
        );
        push_json_str(&mut out, &self.admitted_commit);
        out.push('}');
        out
    }
}

/// Computes the domain-tagged SHA-256 digest of a canonical HOL-W statement (`v1:sha256`):
/// `SHA-256(b"HOLW-STMT-V1\0" || canonical_statement.as_bytes())`.
pub fn compute_statement_digest(canonical_statement: &str) -> Hash {
    let mut h = Sha256::new();
    h.update(STATEMENT_DIGEST_DOMAIN);
    h.update(canonical_statement.as_bytes());
    h.finalize()
}

/// Computes the domain-tagged dual-family FIPS SHA-512 || SHA3-512 digest of a canonical
/// HOL-W statement (`v2:sha512+sha3_512`, 128 bytes / 256 lowercase hex):
/// `SHA-512(b"HOLW-STMT-V2\0" || stmt) || SHA3-512(b"HOLW-STMT-V2\0" || stmt)`.
pub fn compute_statement_digest_v2(canonical_statement: &str) -> Digest128 {
    hv2_tagged(STATEMENT_DIGEST_DOMAIN_V2, canonical_statement.as_bytes())
}

/// Computes the canonical lowercase hex `statement_digest` for `alg`.
pub fn compute_statement_digest_hex(alg: CatalogDigestAlg, canonical_statement: &str) -> String {
    match alg {
        CatalogDigestAlg::V1Sha256 => to_hex(&compute_statement_digest(canonical_statement)),
        CatalogDigestAlg::V2Sha512Sha3_512 => compute_statement_digest_v2(canonical_statement).to_hex(),
    }
}

fn prefix_hash_from_digest128(d: &Digest128) -> Hash {
    let mut out = [0u8; 32];
    out.copy_from_slice(&d.as_bytes()[..32]);
    out
}

fn prefix_hash_from_validated_hex(hex: &str) -> Result<Hash, String> {
    let prefix = hex
        .get(..64)
        .ok_or_else(|| format!("digest hex too short: `{hex}`"))?;
    from_hex(prefix).ok_or_else(|| format!("invalid hex digest `{hex}`"))
}

/// Computes the deterministic `v2:sha512+sha3_512` `Digest128` for a theorem admitted in `core`.
///
/// For pure `0x07` terms, this matches `holw-seed` Layer-0 `WRELA-V2-THM\0` canonical
/// hashing (`holw_sdk::v2::hash_v2_thm_from_legacy`). For legacy Layer-1 terms containing
/// Wasm/u32/bytes literals or non-0x07 built-ins, this projects the Layer-1 SHA-256 hash
/// under the distinct domain tag `CATALOG_V2_THM_DOMAIN` (`b"WRELA-CAT-V2-THM\0"`).
pub fn compute_catalog_v2_thm_digest(core: &Core, thm_hash: &Hash) -> Digest128 {
    derive_v2_thm_digest_raw(core.kernel(), *thm_hash, false)
}

/// Computes the deterministic `v2:sha512+sha3_512` `Digest128` for a Layer-1 `proof_hash`.
pub fn compute_catalog_v2_proof_digest(proof_hash: &Hash) -> Digest128 {
    hv2_tagged(CATALOG_V2_PROOF_DOMAIN, proof_hash)
}

/// Computes the deterministic `v2:sha512+sha3_512` `Digest128` for a Layer-1 `module_hash`.
pub fn compute_catalog_v2_module_digest(module_hash: &Hash) -> Digest128 {
    hv2_tagged(CATALOG_V2_MODULE_DOMAIN, module_hash)
}

fn derive_v2_thm_digest_raw(
    kernel: &Kernel,
    thm_hash: Hash,
    known_legacy_only: bool,
) -> Digest128 {
    if !known_legacy_only {
        if let Some(thm) = kernel.get_thm(&thm_hash) {
            if let Ok(d) = hash_v2_thm_from_legacy(kernel.arena(), thm.concl) {
                return d;
            }
        }
    }
    hv2_tagged(CATALOG_V2_THM_DOMAIN, &thm_hash)
}

fn derive_v2_thm_cached(
    kernel: &Kernel,
    thm_hash: Hash,
    known_legacy_only: bool,
    cache: &mut HashMap<Hash, (Hash, String)>,
) -> (Hash, String) {
    if let Some(existing) = cache.get(&thm_hash) {
        return existing.clone();
    }
    let d = derive_v2_thm_digest_raw(kernel, thm_hash, known_legacy_only);
    let pair = (prefix_hash_from_digest128(&d), d.to_hex());
    cache.insert(thm_hash, pair.clone());
    pair
}

fn derive_v2_module_cached(
    module_hash: Hash,
    cache: &mut HashMap<Hash, (Hash, String)>,
) -> (Hash, String) {
    if let Some(existing) = cache.get(&module_hash) {
        return existing.clone();
    }
    let d = compute_catalog_v2_module_digest(&module_hash);
    let pair = (prefix_hash_from_digest128(&d), d.to_hex());
    cache.insert(module_hash, pair.clone());
    pair
}

/// Returns a deterministic canonical display name for a HOL-W type constructor ID.
pub fn type_display_name(id: u32) -> String {
    match id {
        TY_BOOL => "bool".to_owned(),
        TY_FUN => "fun".to_owned(),
        TY_BYTES => "bytes".to_owned(),
        TY_HASH => "hash".to_owned(),
        TY_U64 => "u64".to_owned(),
        TY_OUTCOME => "outcome".to_owned(),
        TY_U32 => "u32".to_owned(),
        CONST_IND_TYPE_ID => "ind".to_owned(),
        TY_VM_STATE => "vm_state".to_owned(),
        0x3000_0010 => "unit".to_owned(),
        0x3000_0022 => "pair".to_owned(),
        0x3000_0104 => "nat".to_owned(),
        0x3000_0123 => "list".to_owned(),
        0x3002_0000 => "seat".to_owned(),
        0x3002_0003 => "seat_mask".to_owned(),
        0x3002_0006 => "seats_event".to_owned(),
        0x3002_0009 => "seats_reply".to_owned(),
        0x3002_000C => "rep_ref".to_owned(),
        0x3002_000F => "rep_bitset".to_owned(),
        0x3003_0013 => "sw_nat".to_owned(),
        0x3004_0002 => "u32_endomap".to_owned(),
        0x300B_0000 => "holw_rule".to_owned(),
        0x300B_0040 => "check_envelope".to_owned(),
        other => format!("t_{other:08x}"),
    }
}

/// Returns a deterministic canonical display name for a HOL-W constant ID.
/// Unknown constants render deterministically as `c_<8-hex>`.
pub fn const_display_name(id: u32) -> String {
    if let Some(s) = known_const_name(id) {
        s.to_owned()
    } else {
        format!("c_{id:08x}")
    }
}

fn known_const_name(id: u32) -> Option<&'static str> {
    Some(match id {
        // Core built-in constants
        CONST_EQ => "eq",
        CONST_EVAL_WASM => "eval_wasm",
        CONST_CHOICE => "choice",
        CONST_WASM_DECODE_OK => "wasm_decode_ok",
        CONST_WASM_STEP => "wasm_step",
        CONST_WASM_IS_OK => "wasm_is_ok",
        CONST_ENCODE_I32_LE => "encode_i32_le",
        CONST_OUTCOME_OK_I32 => "outcome_ok_i32",
        CONST_PACK_WCHK_INPUT => "pack_wchk_input",
        CONST_WASM_BYTES => "wasm_bytes",
        CONST_BYTES_LEN => "bytes_len",
        CONST_BYTES_GET8 => "bytes_get8",
        CONST_BYTES_GET32 => "bytes_get32",
        CONST_VM_INIT => "vm_init",
        CONST_VM_RUN => "vm_run",
        CONST_VM_RESULT => "vm_result",
        CONST_VM_DONE => "vm_done",
        CONST_VM_RET_OK => "vm_ret_ok",
        CONST_VM_RET_VAL => "vm_ret_val",
        CONST_VM_FUNC => "vm_func",
        CONST_VM_PC => "vm_pc",
        CONST_VM_LOCAL => "vm_local",
        CONST_VM_GLOBAL => "vm_global",
        CONST_VM_MEM8 => "vm_mem8",
        CONST_VM_MEM32 => "vm_mem32",
        CONST_VM_MEM_LEN => "vm_mem_len",
        CONST_VM_CALL_DEPTH => "vm_call_depth",
        CONST_VM_FUEL => "vm_fuel",
        CONST_VM_FUEL_LT => "vm_fuel_lt",
        CONST_U64_LE => "u64_le",
        CONST_U64_SUB => "u64_sub",
        CONST_U64_ADD => "u64_add",
        // Prelude
        C_TRUE => "true",
        C_AND => "and",
        C_IMP => "imp",
        // Specs policy
        0x2000_0001 => "wrela_or",
        0x2000_0010 => "seats_ref_spec",
        0x2000_0011 => "seats_bitset_spec",
        0x2000_0012 => "seats_spec",
        0x2000_0013 => "seats_migrate_spec",
        0x2000_0014 => "seats_migrate_back_spec",
        0x2000_0020 => "store_trace_spec",
        0x2000_0030 => "universe_trace_spec",
        // Logic (`archive/theories/src/logic.rs`)
        C_FORALL => "forall",
        C_FALSE => "false",
        C_NOT => "not",
        C_OR => "or",
        C_EXISTS => "exists",
        C_COND => "cond",
        0x3000_0011 => "abs_unit",
        0x3000_0012 => "rep_unit",
        0x3000_0013 => "unit_val",
        0x3000_0020 => "mk_pair_rep",
        0x3000_0021 => "is_pair_rep",
        0x3000_0023 => "abs_pair",
        0x3000_0024 => "rep_pair",
        0x3000_0025 => "pair",
        0x3000_0026 => "fst",
        0x3000_0027 => "snd",
        // Nat & List (`archive/theories/src/nat_list.rs`)
        0x3000_0101 => "ind_suc",
        0x3000_0102 => "ind_zero",
        0x3000_0103 => "is_nat_rep",
        0x3000_0105 => "abs_nat",
        0x3000_0106 => "rep_nat",
        0x3000_0107 => "nat_zero",
        0x3000_0108 => "nat_suc",
        0x3000_0109 => "nat_pred",
        0x3000_0120 => "nil_rep",
        0x3000_0121 => "cons_rep",
        0x3000_0122 => "is_list_rep",
        0x3000_0124 => "abs_list",
        0x3000_0125 => "rep_list",
        0x3000_0126 => "nil",
        0x3000_0127 => "cons",
        0x3000_0128 => "fold_rel",
        0x3000_0129 => "list_fold",
        0x3000_012A => "append",
        // Simulation (`archive/theories/src/simulation.rs`)
        0x3001_0001 => "spec_trace",
        0x3001_0002 => "allowed_trace",
        0x3001_0003 => "impl_run_from",
        0x3001_0004 => "impl_run",
        0x3001_0005 => "run_with_migration",
        0x3001_0006 => "forward_sim",
        0x3001_0007 => "rel_forward_sim",
        0x3001_0010 => "choose_bool_step",
        0x3001_0011 => "always_false_step",
        0x3001_0012 => "always_true_step",
        // Switch / Rollout (`specs/bridges/src/rollout.rs`)
        0x3003_0001 => "sw_true",
        0x3003_0002 => "sw_and",
        0x3003_0003 => "sw_imp",
        0x3003_0004 => "sw_forall",
        0x3003_0005 => "sw_false",
        0x3003_0006 => "sw_not",
        0x3003_0007 => "sw_exists",
        0x3003_0016 => "sw_zero",
        0x3003_0017 => "sw_suc",
        0x3003_0021 => "sw_add",
        0x3003_0022 => "sw_bit0",
        0x3003_0023 => "sw_bit1",
        0x3003_0024 => "sw_le",
        0x3003_0025 => "sw_lt",
        0x3003_0026 => "sw_cond",
        0x3003_0027 => "sw_sub",
        0x3003_0029 => "sw_mul",
        0x3003_002A => "sw_div",
        0x3003_002C => "sw_eval_rollout",
        0x3003_0030 => "switch_gate_claim",
        0x3003_0031 => "switch_rollout_claim",
        // Rewrites (`archive/theories/src/rewrites.rs`)
        0x3004_0001 => "u32_fn_pred",
        0x3004_0003 => "abs_u32_endomap",
        0x3004_0004 => "rep_u32_endomap",
        0x3004_0010 => "w32_add",
        0x3004_0011 => "w32_sub",
        0x3004_0012 => "w32_mul",
        0x3004_0013 => "w32_and",
        0x3004_0014 => "w32_or",
        0x3004_0015 => "w32_xor",
        0x3004_0016 => "w32_shl",
        0x3004_0017 => "w32_shr_u",
        0x3004_0018 => "w32_eq",
        0x3004_0019 => "w32_ne",
        0x3004_001A => "w32_lt_u",
        0x3004_001B => "w32_le_s",
        0x3004_001C => "w32_ge_u",
        0x3004_001D => "w32_eqz",
        0x3004_0020 => "w32_wrap_step",
        0x3004_0021 => "w32_zero_noise",
        0x3004_0022 => "w32_one_unit",
        0x3004_0030 => "fn_eq_all",
        0x3004_0031 => "is_separating_pred",
        0x3004_0032 => "frag_const_u32",
        0x3004_0033 => "agrees_at_0",
        // Reflection (`specs/bridges/src/prov_holw.rs`)
        0x300B_0030 => "prov_holw_closed",
        0x300B_0031 => "prov_holw",
        0x300B_0032 => "k0_prov_holw",
        0x300B_0033 => "pack_check_input",
        0x300B_0034 => "detvm_accepts",
        0x300B_0035 => "checker_sound",
        0x300B_0036 => "checker_simulates",
        0x300B_0037 => "checker_byte_refines",
        0x300B_0038 => "checker_sim_refines",
        _ => return None,
    })
}

fn format_bytes_hex(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
    }
    out
}

/// Deterministic, iterative, depth-bounded canonical HOL-W type pretty-printer.
pub fn format_canonical_type(arena: &HolArena, ty: TypeId) -> Result<String, String> {
    let mut cache = HashMap::new();
    format_canonical_type_cached(arena, ty, &mut cache)
}

fn format_canonical_type_cached(
    arena: &HolArena,
    ty: TypeId,
    cache: &mut HashMap<TypeId, String>,
) -> Result<String, String> {
    if let Some(existing) = cache.get(&ty) {
        return Ok(existing.clone());
    }
    enum Frame {
        Emit(TypeId, u8, usize),
        Text(&'static str),
    }

    let mut out = String::with_capacity(32);
    let mut stack = vec![Frame::Emit(ty, 0, 0)];
    let mut visits = 0usize;

    while let Some(frame) = stack.pop() {
        match frame {
            Frame::Text(s) => out.push_str(s),
            Frame::Emit(cur, min_prec, depth) => {
                if depth > MAX_AST_DEPTH as usize {
                    return Err("type AST depth limit exceeded".to_owned());
                }
                visits += 1;
                if visits > MAX_TERM_VISITS {
                    return Err("type visit limit exceeded".to_owned());
                }
                if let Some(cached) = cache.get(&cur) {
                    let is_fun = matches!(
                        arena.types.get(cur),
                        Ok(TypeKind::App(TY_FUN, args)) if args.len() == 2
                    );
                    if min_prec > 0 && is_fun {
                        out.push('(');
                        out.push_str(cached);
                        out.push(')');
                    } else {
                        out.push_str(cached);
                    }
                    continue;
                }
                match arena
                    .types
                    .get(cur)
                    .map_err(|e| format!("invalid TypeId {}: {e:?}", cur.0))?
                {
                    TypeKind::Var(v) => {
                        if *v < 26 {
                            out.push('\'');
                            out.push((b'a' + *v as u8) as char);
                        } else {
                            let _ = write!(out, "'t{v}");
                        }
                    }
                    TypeKind::App(TY_FUN, args) if args.len() == 2 => {
                        let needs_parens = min_prec > 0;
                        if needs_parens {
                            stack.push(Frame::Text(")"));
                        }
                        stack.push(Frame::Emit(args[1], 0, depth + 1));
                        stack.push(Frame::Text(" -> "));
                        stack.push(Frame::Emit(args[0], 1, depth + 1));
                        if needs_parens {
                            stack.push(Frame::Text("("));
                        }
                    }
                    TypeKind::App(ctor, args) => {
                        out.push_str(&type_display_name(*ctor));
                        if !args.is_empty() {
                            stack.push(Frame::Text(">"));
                            for (idx, &arg) in args.iter().enumerate().rev() {
                                stack.push(Frame::Emit(arg, 0, depth + 1));
                                if idx > 0 {
                                    stack.push(Frame::Text(", "));
                                }
                            }
                            stack.push(Frame::Text("<"));
                        }
                    }
                }
                if out.len() > MAX_CANONICAL_CHARS {
                    return Err("canonical type exceeded size limit".to_owned());
                }
            }
        }
    }

    cache.insert(ty, out.clone());
    Ok(out)
}

fn match_quantifier(arena: &HolArena, t: TermId) -> Option<(&'static str, TypeId, TermId)> {
    let &TermKind::App(f, pred) = arena.terms.get(t).ok()? else {
        return None;
    };
    let TermKind::Const(c, ty_args) = arena.terms.get(f).ok()? else {
        return None;
    };
    let kw = match *c {
        C_FORALL => "forall",
        C_EXISTS => "exists",
        _ => return None,
    };
    let [ty] = ty_args.as_slice() else {
        return None;
    };
    match arena.terms.get(pred).ok()? {
        &TermKind::Abs(abs_ty, body) if abs_ty == *ty => Some((kw, *ty, body)),
        _ => None,
    }
}

fn match_infix_binop(arena: &HolArena, t: TermId) -> Option<(&'static str, u8, u8, u8, TermId, TermId)> {
    let &TermKind::App(fl, rhs) = arena.terms.get(t).ok()? else {
        return None;
    };
    let &TermKind::App(head, lhs) = arena.terms.get(fl).ok()? else {
        return None;
    };
    let TermKind::Const(c, ty_args) = arena.terms.get(head).ok()? else {
        return None;
    };
    // Returns (operator, op_prec, lhs_min_prec, rhs_min_prec, lhs, rhs)
    match (*c, ty_args.as_slice()) {
        (C_IMP, []) => Some((" ==> ", 1, 2, 1, lhs, rhs)),
        (C_OR, []) => Some((" \\/ ", 2, 3, 2, lhs, rhs)),
        (C_AND, []) => Some((" /\\ ", 3, 4, 3, lhs, rhs)),
        (CONST_EQ, [_]) => Some((" = ", 4, 5, 5, lhs, rhs)),
        _ => None,
    }
}

fn format_outcome(outcome: VmOutcome) -> String {
    match outcome {
        VmOutcome::Ok(None) => "ok()".to_owned(),
        VmOutcome::Ok(Some(Val::I32(v))) => format!("ok_i32({v})"),
        VmOutcome::Ok(Some(Val::I64(v))) => format!("ok_i64({v})"),
        VmOutcome::Ok(Some(Val::V128(v))) => format!("ok_v128({})", format_bytes_hex(&v)),
        VmOutcome::Trap(t) => format!("trap({t:?})"),
    }
}

/// Deterministic, iterative, depth-bounded canonical HOL-W term pretty-printer.
pub fn format_canonical_term(arena: &HolArena, term: TermId) -> Result<String, String> {
    let mut type_cache = HashMap::new();
    format_canonical_term_with_cache(arena, term, &mut type_cache)
}

fn format_canonical_term_with_cache(
    arena: &HolArena,
    term: TermId,
    type_cache: &mut HashMap<TypeId, String>,
) -> Result<String, String> {
    enum Frame {
        Emit {
            tid: TermId,
            binder_depth: usize,
            min_prec: u8,
            ast_depth: usize,
        },
        Text(&'static str),
        Owned(String),
    }

    let mut out = String::with_capacity(128);
    let mut stack = vec![Frame::Emit {
        tid: term,
        binder_depth: 0,
        min_prec: 0,
        ast_depth: 0,
    }];
    let mut visits = 0usize;

    while let Some(frame) = stack.pop() {
        match frame {
            Frame::Text(s) => out.push_str(s),
            Frame::Owned(s) => out.push_str(&s),
            Frame::Emit {
                tid,
                binder_depth,
                min_prec,
                ast_depth,
            } => {
                if ast_depth > MAX_AST_DEPTH as usize {
                    return Err("term AST depth limit exceeded".to_owned());
                }
                visits += 1;
                if visits > MAX_TERM_VISITS {
                    return Err("term formatting visit limit exceeded".to_owned());
                }

                if let Some((kw, q_ty, body)) = match_quantifier(arena, tid) {
                    let ty_str = format_canonical_type_cached(arena, q_ty, type_cache)?;
                    let needs_parens = min_prec > 0;
                    if needs_parens {
                        stack.push(Frame::Text(")"));
                    }
                    stack.push(Frame::Emit {
                        tid: body,
                        binder_depth: binder_depth + 1,
                        min_prec: 0,
                        ast_depth: ast_depth + 1,
                    });
                    stack.push(Frame::Owned(format!("{kw} x{binder_depth}:{ty_str}. ")));
                    if needs_parens {
                        stack.push(Frame::Text("("));
                    }
                    continue;
                }

                if let Some((op, op_prec, lhs_prec, rhs_prec, lhs, rhs)) =
                    match_infix_binop(arena, tid)
                {
                    let needs_parens = min_prec > op_prec;
                    if needs_parens {
                        stack.push(Frame::Text(")"));
                    }
                    stack.push(Frame::Emit {
                        tid: rhs,
                        binder_depth,
                        min_prec: rhs_prec,
                        ast_depth: ast_depth + 1,
                    });
                    stack.push(Frame::Text(op));
                    stack.push(Frame::Emit {
                        tid: lhs,
                        binder_depth,
                        min_prec: lhs_prec,
                        ast_depth: ast_depth + 1,
                    });
                    if needs_parens {
                        stack.push(Frame::Text("("));
                    }
                    continue;
                }

                match arena
                    .terms
                    .get(tid)
                    .map_err(|e| format!("invalid TermId {}: {e:?}", tid.0))?
                {
                    TermKind::BVar(idx, ty) => {
                        let i = *idx as usize;
                        if i < binder_depth {
                            let _ = write!(out, "x{}", binder_depth - 1 - i);
                        } else {
                            let ty_str = format_canonical_type_cached(arena, *ty, type_cache)?;
                            let _ = write!(out, "bvar#{idx}:{ty_str}");
                        }
                    }
                    TermKind::FVar(id, ty) => {
                        let ty_str = format_canonical_type_cached(arena, *ty, type_cache)?;
                        let _ = write!(out, "v{id}:{ty_str}");
                    }
                    TermKind::Const(id, ty_args) => {
                        if let Some(name) = known_const_name(*id) {
                            out.push_str(name);
                        } else {
                            let _ = write!(out, "c_{id:08x}");
                        }
                        if !ty_args.is_empty() {
                            out.push('[');
                            for (idx, &arg_ty) in ty_args.iter().enumerate() {
                                if idx > 0 {
                                    out.push_str(", ");
                                }
                                let ty_str =
                                    format_canonical_type_cached(arena, arg_ty, type_cache)?;
                                out.push_str(&ty_str);
                            }
                            out.push(']');
                        }
                    }
                    TermKind::Abs(ty, body) => {
                        let ty_str = format_canonical_type_cached(arena, *ty, type_cache)?;
                        let needs_parens = min_prec > 0;
                        if needs_parens {
                            stack.push(Frame::Text(")"));
                        }
                        stack.push(Frame::Emit {
                            tid: *body,
                            binder_depth: binder_depth + 1,
                            min_prec: 0,
                            ast_depth: ast_depth + 1,
                        });
                        stack.push(Frame::Owned(format!("\\x{binder_depth}:{ty_str}. ")));
                        if needs_parens {
                            stack.push(Frame::Text("("));
                        }
                    }
                    TermKind::App(f, a) => {
                        // Flatten left-nested application spine iteratively without absorbing
                        // a head that is itself a quantifier or infix expression.
                        let mut args = vec![*a];
                        let mut head = *f;
                        let mut spine_depth = ast_depth + 1;
                        while match_quantifier(arena, head).is_none()
                            && match_infix_binop(arena, head).is_none()
                        {
                            let Ok(&TermKind::App(next_f, next_a)) = arena.terms.get(head) else {
                                break;
                            };
                            spine_depth += 1;
                            if spine_depth > MAX_AST_DEPTH as usize {
                                return Err("application spine depth limit exceeded".to_owned());
                            }
                            args.push(next_a);
                            head = next_f;
                        }
                        let needs_parens = min_prec > 5;
                        if needs_parens {
                            stack.push(Frame::Text(")"));
                        }
                        for arg in args {
                            stack.push(Frame::Emit {
                                tid: arg,
                                binder_depth,
                                min_prec: 6,
                                ast_depth: ast_depth + 1,
                            });
                            stack.push(Frame::Text(" "));
                        }
                        stack.push(Frame::Emit {
                            tid: head,
                            binder_depth,
                            min_prec: 6,
                            ast_depth: ast_depth + 1,
                        });
                        if needs_parens {
                            stack.push(Frame::Text("("));
                        }
                    }
                    TermKind::HashLit(h) => {
                        let _ = write!(out, "hash[{}]", to_hex(h));
                    }
                    TermKind::BytesLit(b) => {
                        if b.len() <= INLINE_BYTES_LIT_MAX {
                            let _ = write!(out, "bytes[{}]", format_bytes_hex(b));
                        } else {
                            let digest = sha256(b);
                            let _ = write!(out, "bytes[len={},sha256={}]", b.len(), to_hex(&digest));
                        }
                    }
                    TermKind::U32Lit(v) => {
                        let _ = write!(out, "{v}u32");
                    }
                    TermKind::U64Lit(v) => {
                        let _ = write!(out, "{v}u64");
                    }
                    TermKind::OutcomeLit(o) => {
                        out.push_str(&format_outcome(*o));
                    }
                }

                if out.len() > MAX_CANONICAL_CHARS {
                    return Err("canonical statement exceeded size limit".to_owned());
                }
            }
        }
    }

    Ok(out)
}

fn is_prim_or_const_true(arena: &HolArena, t: TermId) -> bool {
    if matches!(arena.terms.get(t), Ok(TermKind::Const(C_TRUE, args)) if args.is_empty()) {
        return true;
    }
    let b = arena.ty_bool();
    let Ok((ty, l, r)) = arena.dest_eq(t) else {
        return false;
    };
    if l != r || arena.dest_fun(ty) != Ok((b, b)) {
        return false;
    }
    matches!(
        arena.terms.get(l),
        Ok(&TermKind::Abs(at, bd)) if at == b && matches!(arena.terms.get(bd), Ok(TermKind::BVar(0, bt)) if *bt == b)
    )
}

fn extract_binders_and_type_signature(
    arena: &HolArena,
    term: TermId,
    type_cache: &mut HashMap<TypeId, String>,
) -> Result<(usize, String), String> {
    let mut binder_types: Vec<TypeId> = Vec::new();
    let mut cur = term;
    let mut saw_bool_quant = false;
    let mut steps = 0usize;

    loop {
        steps += 1;
        if steps > MAX_AST_DEPTH as usize {
            return Err("binder depth limit exceeded".to_owned());
        }
        if let Some((_, q_ty, body)) = match_quantifier(arena, cur) {
            binder_types.push(q_ty);
            saw_bool_quant = true;
            cur = body;
            continue;
        }
        if let Ok(&TermKind::Abs(ty, body)) = arena.terms.get(cur) {
            binder_types.push(ty);
            cur = body;
            continue;
        }
        if let Ok((eq_ty, lhs, rhs)) = arena.dest_eq(cur) {
            if let Ok((dom, cod)) = arena.dest_fun(eq_ty) {
                if cod == arena.ty_bool() {
                    if let (Ok(&TermKind::Abs(lt, lb)), Ok(&TermKind::Abs(rt, tr))) =
                        (arena.terms.get(lhs), arena.terms.get(rhs))
                    {
                        if lt == dom && rt == dom && is_prim_or_const_true(arena, tr) {
                            binder_types.push(dom);
                            saw_bool_quant = true;
                            cur = lb;
                            continue;
                        }
                    }
                }
            }
        }
        break;
    }

    let mut saw_common_lambda_eq = false;
    if binder_types.is_empty() {
        if let Ok((_, mut lhs, mut rhs)) = arena.dest_eq(cur) {
            let mut lam_steps = 0usize;
            while let (Ok(&TermKind::Abs(lt, lb)), Ok(&TermKind::Abs(rt, rb))) =
                (arena.terms.get(lhs), arena.terms.get(rhs))
            {
                if lt != rt {
                    break;
                }
                lam_steps += 1;
                if lam_steps > MAX_AST_DEPTH as usize {
                    return Err("lambda equality binder depth limit exceeded".to_owned());
                }
                binder_types.push(lt);
                lhs = lb;
                rhs = rb;
                saw_common_lambda_eq = true;
            }
        }
    }

    let binder_arity = binder_types.len();
    let term_ty = arena
        .type_of(term)
        .map_err(|e| format!("failed inferring theorem type: {e:?}"))?;

    if binder_types.is_empty() {
        let sig = format_canonical_type_cached(arena, term_ty, type_cache)?;
        return Ok((0, sig));
    }

    let codomain_ty = if saw_bool_quant || saw_common_lambda_eq {
        arena.ty_bool()
    } else {
        let mut cod = term_ty;
        for _ in 0..binder_arity {
            cod = arena
                .dest_fun(cod)
                .map(|(_, c)| c)
                .unwrap_or_else(|_| arena.ty_bool());
        }
        cod
    };

    let mut sig = String::with_capacity(64);
    for &bty in &binder_types {
        let formatted = format_canonical_type_cached(arena, bty, type_cache)?;
        let is_fun = matches!(
            arena.types.get(bty),
            Ok(TypeKind::App(TY_FUN, args)) if args.len() == 2
        );
        if is_fun {
            sig.push('(');
            sig.push_str(&formatted);
            sig.push(')');
        } else {
            sig.push_str(&formatted);
        }
        sig.push_str(" -> ");
    }
    sig.push_str(&format_canonical_type_cached(arena, codomain_ty, type_cache)?);

    Ok((binder_arity, sig))
}

/// Iteratively computes `(term_nodes, const_ids)` over the hash-consed term DAG
/// with explicit depth and visit bounds.
fn collect_term_const_ids(arena: &HolArena, root: TermId) -> Result<(usize, BTreeSet<u32>), String> {
    let mut stack: Vec<(TermId, usize)> = vec![(root, 0)];
    let mut visited: HashSet<TermId> = HashSet::new();
    let mut const_ids: BTreeSet<u32> = BTreeSet::new();

    while let Some((tid, depth)) = stack.pop() {
        if depth > MAX_AST_DEPTH as usize {
            return Err("term DAG depth limit exceeded".to_owned());
        }
        if !visited.insert(tid) {
            continue;
        }
        if visited.len() > MAX_TERM_VISITS {
            return Err("term DAG visit limit exceeded".to_owned());
        }
        match arena
            .terms
            .get(tid)
            .map_err(|e| format!("invalid TermId {}: {e:?}", tid.0))?
        {
            TermKind::Const(id, _) => {
                const_ids.insert(*id);
            }
            TermKind::App(f, a) => {
                stack.push((*a, depth + 1));
                stack.push((*f, depth + 1));
            }
            TermKind::Abs(_, body) => {
                stack.push((*body, depth + 1));
            }
            TermKind::BVar(_, _)
            | TermKind::FVar(_, _)
            | TermKind::HashLit(_)
            | TermKind::BytesLit(_)
            | TermKind::U32Lit(_)
            | TermKind::U64Lit(_)
            | TermKind::OutcomeLit(_) => {}
        }
    }

    Ok((visited.len(), const_ids))
}

/// Iteratively computes `(term_nodes, head_symbols)` over the hash-consed term DAG
/// with explicit depth and visit bounds.
fn analyze_term_dag(arena: &HolArena, root: TermId) -> Result<(usize, Vec<String>), String> {
    let (nodes, const_ids) = collect_term_const_ids(arena, root)?;
    let mut symbols: BTreeSet<String> = BTreeSet::new();
    for id in const_ids {
        symbols.insert(const_display_name(id));
    }
    Ok((nodes, symbols.into_iter().collect()))
}

/// Counts unique AST nodes in a term DAG iteratively with explicit depth and visit guards.
pub fn count_term_nodes(arena: &HolArena, root: TermId) -> Result<usize, String> {
    Ok(analyze_term_dag(arena, root)?.0)
}

/// Builds the read-only mechanical catalog rows directly from `&Core`.
///
/// Emits one deterministic row per admitted `thm_hash`, sorted by `entry_id` ascending.
/// When a `thm_hash` appears in multiple ledger entries (under different relationships),
/// the canonical first `entry_id` entry (matching `Core::by_thm`) is indexed.
pub fn build_mechanical_catalog(
    core: &Core,
    admitted_commit: &str,
) -> Result<Vec<MechanicalCatalogRow>, String> {
    let mut contaminated_hashes = collect_probabilistic_thm_hashes_from_core(core);
    let kernel = core.kernel();
    let arena = kernel.arena();

    let mut ordered_entries: Vec<&AdmitEntry> = core.entries().iter().collect();
    ordered_entries.sort_by_key(|e| e.entry_id);

    let mut seen_thms: HashSet<Hash> = HashSet::with_capacity(ordered_entries.len());
    let mut type_cache: HashMap<TypeId, String> = HashMap::new();
    let mut rows = Vec::with_capacity(ordered_entries.len());

    for entry in ordered_entries {
        if !seen_thms.insert(entry.thm_hash) {
            continue;
        }
        let thm = kernel.get_thm(&entry.thm_hash).ok_or_else(|| {
            format!(
                "kernel missing admitted theorem {} for entry_id {}",
                to_hex(&entry.thm_hash),
                entry.entry_id
            )
        })?;

        let canonical_statement =
            format_canonical_term_with_cache(arena, thm.concl, &mut type_cache)?;
        let statement_digest = compute_statement_digest(&canonical_statement);
        let (binder_arity, type_signature) =
            extract_binders_and_type_signature(arena, thm.concl, &mut type_cache)?;
        let (term_nodes, head_symbols) = analyze_term_dag(arena, thm.concl)?;
        let proof_scope =
            if verify_deductive_thm_isolation(core, entry.thm_hash, &contaminated_hashes).is_err() {
                contaminated_hashes.insert(entry.thm_hash);
                CatalogProofScope::Probabilistic
            } else {
                CatalogProofScope::Deductive
            };
        let reuse_count = core.dependents_of(&entry.thm_hash).len();

        let mut used_thms = entry.used_thms.clone();
        used_thms.sort_unstable();
        used_thms.dedup();
        let mut used_modules = entry.used_modules.clone();
        used_modules.sort_unstable();
        used_modules.dedup();

        rows.push(MechanicalCatalogRow {
            schema_version: CATALOG_SCHEMA_VERSION,
            digest_alg: DEFAULT_DIGEST_ALG.to_owned(),
            entry_id: entry.entry_id,
            thm_hash: entry.thm_hash,
            proof_hash: entry.proof_hash,
            checker_id: entry.checker_id,
            relationship: entry.relationship.clone(),
            used_axioms: entry.used_axioms,
            proof_scope,
            used_thms,
            used_modules,
            canonical_statement,
            statement_digest,
            type_signature,
            head_symbols,
            binder_arity,
            term_nodes,
            reuse_count,
            admitted_commit: admitted_commit.to_owned(),
        });
    }

    Ok(rows)
}

fn write_relationship_json(out: &mut String, rel: &Relationship) {
    let _ = match rel {
        Relationship::Theorem => write!(out, r#"{{"kind":"theorem"}}"#),
        Relationship::Implements {
            spec_hash,
            module_hash,
        } => write!(
            out,
            r#"{{"kind":"implements","spec_hash":"{}","module_hash":"{}"}}"#,
            to_hex(spec_hash),
            to_hex(module_hash)
        ),
        Relationship::Refines {
            old_module_hash,
            new_module_hash,
            spec_hash,
        } => write!(
            out,
            r#"{{"kind":"refines","old_module_hash":"{}","new_module_hash":"{}","spec_hash":"{}"}}"#,
            to_hex(old_module_hash),
            to_hex(new_module_hash),
            to_hex(spec_hash)
        ),
        Relationship::Equivalent { lhs_hash, rhs_hash } => write!(
            out,
            r#"{{"kind":"equivalent","lhs_hash":"{}","rhs_hash":"{}"}}"#,
            to_hex(lhs_hash),
            to_hex(rhs_hash)
        ),
        Relationship::SoundChecker {
            checker_hash,
            spec_hash,
        } => write!(
            out,
            r#"{{"kind":"sound_checker","checker_hash":"{}","spec_hash":"{}"}}"#,
            to_hex(checker_hash),
            to_hex(spec_hash)
        ),
        Relationship::ResourceBound {
            module_hash,
            max_fuel,
        } => write!(
            out,
            r#"{{"kind":"resource_bound","module_hash":"{}","max_fuel":{max_fuel}}}"#,
            to_hex(module_hash)
        ),
        Relationship::RegisterChecker {
            checker_id,
            checker_hash,
            soundness_thm_hash,
            switch_thm_hash,
            parent_checker_id,
        } => write!(
            out,
            r#"{{"kind":"register_checker","checker_id":{checker_id},"checker_hash":"{}","soundness_thm_hash":"{}","switch_thm_hash":"{}","parent_checker_id":{parent_checker_id}}}"#,
            to_hex(checker_hash),
            to_hex(soundness_thm_hash),
            to_hex(switch_thm_hash)
        ),
    };
}

fn push_hash_array(out: &mut String, hashes: &[Hash]) {
    out.push('[');
    for (i, h) in hashes.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        out.push('"');
        out.push_str(&to_hex(h));
        out.push('"');
    }
    out.push(']');
}

fn push_string_array(out: &mut String, items: &[String]) {
    out.push('[');
    for (i, s) in items.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        push_json_str(out, s);
    }
    out.push(']');
}

impl MechanicalCatalogRow {
    pub fn to_json_line(&self) -> String {
        let mut out = String::with_capacity(512);
        let _ = write!(out, r#"{{"schema_version":{},"digest_alg":"#, self.schema_version);
        push_json_str(&mut out, &self.digest_alg);
        let _ = write!(
            out,
            r#","entry_id":{},"thm_hash":"{}","proof_hash":"{}","checker_id":{},"relationship":"#,
            self.entry_id,
            to_hex(&self.thm_hash),
            to_hex(&self.proof_hash),
            self.checker_id,
        );
        write_relationship_json(&mut out, &self.relationship);
        let _ = write!(
            out,
            r#","used_axioms":{},"proof_scope":"{}","used_thms":"#,
            self.used_axioms,
            self.proof_scope.as_str(),
        );
        push_hash_array(&mut out, &self.used_thms);
        out.push_str(r#","used_modules":"#);
        push_hash_array(&mut out, &self.used_modules);
        out.push_str(r#","canonical_statement":"#);
        push_json_str(&mut out, &self.canonical_statement);
        let _ = write!(
            out,
            r#","statement_digest":"{}","type_signature":"#,
            to_hex(&self.statement_digest)
        );
        push_json_str(&mut out, &self.type_signature);
        out.push_str(r#","head_symbols":"#);
        push_string_array(&mut out, &self.head_symbols);
        let _ = write!(
            out,
            r#","binder_arity":{},"term_nodes":{},"reuse_count":{},"admitted_commit":"#,
            self.binder_arity, self.term_nodes, self.reuse_count,
        );
        push_json_str(&mut out, &self.admitted_commit);
        out.push('}');
        out
    }

    pub fn from_json_line(line: &str) -> Result<Self, String> {
        let mut c = JsonCursor::new(line);
        let mut schema_version = 0u32;
        let mut digest_alg = String::new();
        let mut entry_id = 0u64;
        let mut thm_hash = [0u8; 32];
        let mut proof_hash = [0u8; 32];
        let mut checker_id = 0u32;
        let mut relationship = Relationship::Theorem;
        let mut used_axioms = 0u32;
        let mut proof_scope = CatalogProofScope::Deductive;
        let mut used_thms = Vec::new();
        let mut used_modules = Vec::new();
        let mut canonical_statement = String::new();
        let mut statement_digest = [0u8; 32];
        let mut type_signature = String::new();
        let mut head_symbols = Vec::new();
        let mut binder_arity = 0usize;
        let mut term_nodes = 0usize;
        let mut reuse_count = 0usize;
        let mut admitted_commit = String::new();

        let mask = c.obj(|k, c| match k {
            "schema_version" => {
                schema_version = u32::try_from(c.u64()?)
                    .map_err(|_| "schema_version overflow".to_owned())?;
                Ok(0)
            }
            "digest_alg" => {
                digest_alg = c.str()?;
                Ok(1)
            }
            "entry_id" => {
                entry_id = c.u64()?;
                Ok(2)
            }
            "thm_hash" => {
                thm_hash = c.hash()?;
                Ok(3)
            }
            "proof_hash" => {
                proof_hash = c.hash()?;
                Ok(4)
            }
            "checker_id" => {
                checker_id =
                    u32::try_from(c.u64()?).map_err(|_| "checker_id overflow".to_owned())?;
                Ok(5)
            }
            "relationship" => {
                relationship = parse_relationship_json(c)?;
                Ok(6)
            }
            "used_axioms" => {
                used_axioms =
                    u32::try_from(c.u64()?).map_err(|_| "used_axioms overflow".to_owned())?;
                Ok(7)
            }
            "proof_scope" => {
                proof_scope = CatalogProofScope::parse(&c.str()?)?;
                Ok(8)
            }
            "used_thms" => {
                used_thms = c.hash_array()?;
                Ok(9)
            }
            "used_modules" => {
                used_modules = c.hash_array()?;
                Ok(10)
            }
            "canonical_statement" => {
                canonical_statement = c.str()?;
                Ok(11)
            }
            "statement_digest" => {
                statement_digest = c.hash()?;
                Ok(12)
            }
            "type_signature" => {
                type_signature = c.str()?;
                Ok(13)
            }
            "head_symbols" => {
                head_symbols = c.string_array()?;
                Ok(14)
            }
            "binder_arity" => {
                binder_arity = usize::try_from(c.u64()?)
                    .map_err(|_| "binder_arity overflow".to_owned())?;
                Ok(15)
            }
            "term_nodes" => {
                term_nodes =
                    usize::try_from(c.u64()?).map_err(|_| "term_nodes overflow".to_owned())?;
                Ok(16)
            }
            "reuse_count" => {
                reuse_count =
                    usize::try_from(c.u64()?).map_err(|_| "reuse_count overflow".to_owned())?;
                Ok(17)
            }
            "admitted_commit" => {
                admitted_commit = c.str()?;
                Ok(18)
            }
            other => Err(format!("unknown mechanical catalog field `{other}`")),
        })?;
        c.finish()?;

        const REQUIRED_MASK: u32 = (1u32 << 19) - 1;
        if mask != REQUIRED_MASK {
            return Err("missing required field in MechanicalCatalogRow".to_owned());
        }
        if schema_version != CATALOG_SCHEMA_VERSION {
            return Err(format!(
                "unsupported catalog schema_version {schema_version} (expected {CATALOG_SCHEMA_VERSION})"
            ));
        }
        let expected_digest = compute_statement_digest(&canonical_statement);
        if statement_digest != expected_digest {
            return Err(format!(
                "statement_digest mismatch: expected {}, got {}",
                to_hex(&expected_digest),
                to_hex(&statement_digest)
            ));
        }

        Ok(Self {
            schema_version,
            digest_alg,
            entry_id,
            thm_hash,
            proof_hash,
            checker_id,
            relationship,
            used_axioms,
            proof_scope,
            used_thms,
            used_modules,
            canonical_statement,
            statement_digest,
            type_signature,
            head_symbols,
            binder_arity,
            term_nodes,
            reuse_count,
            admitted_commit,
        })
    }
}

/// Serializes catalog rows into canonical newline-delimited JSON.
pub fn serialize_mechanical_jsonl(rows: &[MechanicalCatalogRow]) -> String {
    let mut out = String::with_capacity(rows.len() * 512);
    for row in rows {
        out.push_str(&row.to_json_line());
        out.push('\n');
    }
    out
}

/// Parses and validates all mechanical catalog rows from JSONL content.
pub fn parse_mechanical_jsonl(raw: &str) -> Result<Vec<MechanicalCatalogRow>, String> {
    let mut rows = Vec::new();
    for (idx, line) in raw.lines().enumerate() {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let row = MechanicalCatalogRow::from_json_line(trimmed)
            .map_err(|e| format!("mechanical.jsonl line {}: {e}", idx + 1))?;
        rows.push(row);
    }
    Ok(rows)
}

fn describe_byte_drift(expected: &[u8], actual: &[u8]) -> String {
    let mut line = 1usize;
    let mut col = 1usize;
    let min_len = expected.len().min(actual.len());
    for i in 0..min_len {
        if expected[i] != actual[i] {
            return format!(
                "first diff at byte {i} (line {line}, col {col}): expected len={} sha256={}, actual len={} sha256={}",
                expected.len(),
                to_hex(&sha256(expected)),
                actual.len(),
                to_hex(&sha256(actual))
            );
        }
        if expected[i] == b'\n' {
            line += 1;
            col = 1;
        } else {
            col += 1;
        }
    }
    format!(
        "length mismatch at byte {min_len} (line {line}, col {col}): expected len={} sha256={}, actual len={} sha256={}",
        expected.len(),
        to_hex(&sha256(expected)),
        actual.len(),
        to_hex(&sha256(actual))
    )
}

/// Regenerates or checks `mechanical.jsonl` strictly from `&Core` (read-only).
///
/// When `check_only` is `true`, returns `Err` on any single-character drift or missing file.
pub fn sync_mechanical_catalog(
    core: &Core,
    out_path: &Path,
    check_only: bool,
    admitted_commit: &str,
) -> Result<CatalogSyncReport, String> {
    let rows = build_mechanical_catalog(core, admitted_commit)?;
    let rendered = serialize_mechanical_jsonl(&rows);
    let rendered_bytes = rendered.as_bytes();
    let file_sha256 = sha256(rendered_bytes);

    let deductive_count = rows
        .iter()
        .filter(|r| r.proof_scope == CatalogProofScope::Deductive)
        .count();
    let probabilistic_count = rows.len() - deductive_count;
    let total_entries_scanned = core.entries().len();

    if check_only {
        let existing = fs::read(out_path).map_err(|e| {
            format!(
                "catalog sync --check failed: cannot read {}: {e}",
                out_path.display()
            )
        })?;
        if existing.as_slice() != rendered_bytes {
            return Err(format!(
                "catalog drift detected in {}: {}",
                out_path.display(),
                describe_byte_drift(rendered_bytes, &existing)
            ));
        }
        return Ok(CatalogSyncReport {
            out_path: out_path.to_path_buf(),
            row_count: rows.len(),
            total_entries_scanned,
            deductive_count,
            probabilistic_count,
            digest_alg: DEFAULT_DIGEST_ALG.to_owned(),
            file_sha256,
            check_only: true,
            changed: false,
            admitted_commit: admitted_commit.to_owned(),
        });
    }

    ensure_outside_cas_ledger(out_path, None)?;

    let existing = fs::read(out_path).ok();
    let changed = existing.as_deref() != Some(rendered_bytes);

    if changed {
        let parent = out_path
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or_else(|| Path::new("."));
        fs::create_dir_all(parent)
            .map_err(|e| format!("create_dir_all({}): {e}", parent.display()))?;

        let seq = TMP_CATALOG_SEQ.fetch_add(1, Ordering::Relaxed);
        let tmp_path = parent.join(format!(
            ".mechanical-catalog-tmp-{}-{seq}.jsonl",
            std::process::id()
        ));
        let write_res = (|| -> std::io::Result<()> {
            let mut f = OpenOptions::new()
                .write(true)
                .create_new(true)
                .open(&tmp_path)?;
            f.write_all(rendered_bytes)?;
            f.sync_all()?;
            drop(f);
            fs::rename(&tmp_path, out_path)?;
            Ok(())
        })();
        if let Err(e) = write_res {
            let _ = fs::remove_file(&tmp_path);
            return Err(format!(
                "failed writing mechanical catalog to {}: {e}",
                out_path.display()
            ));
        }
    }

    Ok(CatalogSyncReport {
        out_path: out_path.to_path_buf(),
        row_count: rows.len(),
        total_entries_scanned,
        deductive_count,
        probabilistic_count,
        digest_alg: DEFAULT_DIGEST_ALG.to_owned(),
        file_sha256,
        check_only: false,
        changed,
        admitted_commit: admitted_commit.to_owned(),
    })
}

/// Initializes a clean CAS directory with deterministic seeded Wrela theories:
/// prelude + `admit_wrapping_i32_theory_library` + `admit_logic` + `admit_nat_list`,
/// then verifies genesis replay via `Core::replay` and returns the replayed `Core`.
pub fn build_seeded_catalog_cas(cas_dir: &Path) -> Result<Core, String> {
    if cas_dir.as_os_str().is_empty() || cas_dir == Path::new("/") {
        return Err("refusing to initialize root or empty CAS directory".to_owned());
    }
    if cas_dir.exists() {
        fs::remove_dir_all(cas_dir)
            .map_err(|e| format!("remove_dir_all({}): {e}", cas_dir.display()))?;
    }
    fs::create_dir_all(cas_dir)
        .map_err(|e| format!("create_dir_all({}): {e}", cas_dir.display()))?;

    let mut core = Core::open(cas_dir)
        .map_err(|e| format!("Core::open({}): {e}", cas_dir.display()))?;
    admit_prelude(&mut core).map_err(|e| format!("admit_prelude failed: {e}"))?;
    admit_wrapping_i32_theory_library(&mut core)
        .map_err(|e| format!("admit_wrapping_i32_theory_library failed: {e}"))?;
    admit_logic(&mut core).map_err(|e| format!("admit_logic failed: {e}"))?;
    admit_nat_list(&mut core).map_err(|e| format!("admit_nat_list failed: {e}"))?;

    let expected_entries = core.entries().len();
    drop(core);

    let replayed = Core::replay(cas_dir)
        .map_err(|e| format!("Core::replay({}): {e}", cas_dir.display()))?;
    if replayed.entries().len() != expected_entries {
        return Err(format!(
            "seeded CAS replay entry mismatch: expected {expected_entries}, got {}",
            replayed.entries().len()
        ));
    }
    Ok(replayed)
}

// ============================================================================
// Zero-Dependency Strict JSON Parser for Mechanical Catalog Rows
// ============================================================================

fn parse_relationship_json(c: &mut JsonCursor<'_>) -> Result<Relationship, String> {
    let mut kind = String::new();
    let mut fuel = 0u64;
    let mut cid = 0u32;
    let mut pcid = 0u32;
    let mut h = [[0u8; 32]; 9];
    let mask = c.obj(|k, c| match k {
        "kind" => {
            kind = c.str()?;
            Ok(0)
        }
        "spec_hash" => {
            h[0] = c.hash()?;
            Ok(1)
        }
        "module_hash" => {
            h[1] = c.hash()?;
            Ok(2)
        }
        "old_module_hash" => {
            h[2] = c.hash()?;
            Ok(3)
        }
        "new_module_hash" => {
            h[3] = c.hash()?;
            Ok(4)
        }
        "lhs_hash" => {
            h[4] = c.hash()?;
            Ok(5)
        }
        "rhs_hash" => {
            h[5] = c.hash()?;
            Ok(6)
        }
        "checker_hash" => {
            h[6] = c.hash()?;
            Ok(7)
        }
        "max_fuel" => {
            fuel = c.u64()?;
            Ok(8)
        }
        "checker_id" => {
            cid = u32::try_from(c.u64()?).map_err(|_| "checker_id overflow".to_owned())?;
            Ok(9)
        }
        "soundness_thm_hash" => {
            h[7] = c.hash()?;
            Ok(10)
        }
        "switch_thm_hash" => {
            h[8] = c.hash()?;
            Ok(11)
        }
        "parent_checker_id" => {
            pcid =
                u32::try_from(c.u64()?).map_err(|_| "parent_checker_id overflow".to_owned())?;
            Ok(12)
        }
        other => Err(format!("unknown relationship field `{other}`")),
    })?;

    match (kind.as_str(), mask) {
        ("theorem", 0x0001) => Ok(Relationship::Theorem),
        ("implements", 0x0007) => Ok(Relationship::Implements {
            spec_hash: h[0],
            module_hash: h[1],
        }),
        ("refines", 0x001b) => Ok(Relationship::Refines {
            old_module_hash: h[2],
            new_module_hash: h[3],
            spec_hash: h[0],
        }),
        ("equivalent", 0x0061) => Ok(Relationship::Equivalent {
            lhs_hash: h[4],
            rhs_hash: h[5],
        }),
        ("sound_checker", 0x0083) => Ok(Relationship::SoundChecker {
            checker_hash: h[6],
            spec_hash: h[0],
        }),
        ("resource_bound", 0x0105) => Ok(Relationship::ResourceBound {
            module_hash: h[1],
            max_fuel: fuel,
        }),
        ("register_checker", 0x1e81) => Ok(Relationship::RegisterChecker {
            checker_id: cid,
            checker_hash: h[6],
            soundness_thm_hash: h[7],
            switch_thm_hash: h[8],
            parent_checker_id: pcid,
        }),
        _ => Err(format!("invalid relationship kind or fields: `{kind}`")),
    }
}

struct JsonCursor<'a> {
    raw: &'a str,
    s: &'a [u8],
    pos: usize,
}

impl<'a> JsonCursor<'a> {
    fn new(s: &'a str) -> Self {
        Self {
            raw: s,
            s: s.as_bytes(),
            pos: 0,
        }
    }

    fn ws(&mut self) {
        while self.pos < self.s.len() && matches!(self.s[self.pos], b' ' | b'\t' | b'\r' | b'\n') {
            self.pos += 1;
        }
    }

    fn eat(&mut self, b: u8) -> bool {
        self.ws();
        if self.s.get(self.pos) == Some(&b) {
            self.pos += 1;
            true
        } else {
            false
        }
    }

    fn expect_byte(&mut self, b: u8) -> Result<(), String> {
        if self.eat(b) {
            Ok(())
        } else {
            Err(format!("expected '{}'", b as char))
        }
    }

    fn finish(&mut self) -> Result<(), String> {
        self.ws();
        if self.pos == self.s.len() {
            Ok(())
        } else {
            Err("trailing characters after JSON object".to_owned())
        }
    }

    fn obj(
        &mut self,
        mut f: impl FnMut(&str, &mut Self) -> Result<u8, String>,
    ) -> Result<u32, String> {
        self.expect_byte(b'{')?;
        let mut mask = 0u32;
        if self.eat(b'}') {
            return Ok(mask);
        }
        loop {
            let key = self.str()?;
            self.expect_byte(b':')?;
            let bit = f(&key, self)?;
            if mask & (1u32 << bit) != 0 {
                return Err(format!("duplicate field `{key}`"));
            }
            mask |= 1u32 << bit;
            if !self.eat(b',') {
                self.expect_byte(b'}')?;
                return Ok(mask);
            }
        }
    }

    fn u64(&mut self) -> Result<u64, String> {
        self.ws();
        let start = self.pos;
        while self.pos < self.s.len() && self.s[self.pos].is_ascii_digit() {
            self.pos += 1;
        }
        let slice = &self.s[start..self.pos];
        if slice.is_empty() || (slice.len() > 1 && slice[0] == b'0') {
            return Err("invalid u64".to_owned());
        }
        std::str::from_utf8(slice)
            .map_err(|_| "invalid utf8 in u64".to_owned())?
            .parse()
            .map_err(|_| "u64 overflow".to_owned())
    }

    fn hash(&mut self) -> Result<Hash, String> {
        let s = self.str()?;
        from_hex(&s).ok_or_else(|| format!("invalid hex hash `{s}`"))
    }

    fn str(&mut self) -> Result<String, String> {
        self.expect_byte(b'"')?;
        let mut out = String::new();
        while let Some(&b) = self.s.get(self.pos) {
            self.pos += 1;
            match b {
                b'"' => return Ok(out),
                b'\\' => {
                    let esc = *self
                        .s
                        .get(self.pos)
                        .ok_or_else(|| "unterminated escape".to_owned())?;
                    self.pos += 1;
                    out.push(match esc {
                        b'"' => '"',
                        b'\\' => '\\',
                        b'/' => '/',
                        b'b' => '\u{08}',
                        b'f' => '\u{0c}',
                        b'n' => '\n',
                        b'r' => '\r',
                        b't' => '\t',
                        b'u' => {
                            let hex = self
                                .s
                                .get(self.pos..self.pos + 4)
                                .ok_or_else(|| "truncated \\u escape".to_owned())?;
                            if !hex.iter().all(u8::is_ascii_hexdigit) {
                                return Err("invalid \\u hex digits".to_owned());
                            }
                            self.pos += 4;
                            let code = u32::from_str_radix(
                                std::str::from_utf8(hex)
                                    .map_err(|_| "invalid \\u utf8".to_owned())?,
                                16,
                            )
                            .map_err(|_| "invalid \\u codepoint".to_owned())?;
                            char::from_u32(code)
                                .ok_or_else(|| "invalid unicode scalar in \\u escape".to_owned())?
                        }
                        _ => return Err("unknown JSON escape".to_owned()),
                    });
                }
                c if c < 0x20 => return Err("unescaped control character in JSON string".to_owned()),
                c if c < 0x80 => out.push(c as char),
                _ => {
                    let ch = self
                        .raw
                        .get(self.pos - 1..)
                        .and_then(|tail| tail.chars().next())
                        .ok_or_else(|| "invalid utf8 in JSON string".to_owned())?;
                    self.pos += ch.len_utf8() - 1;
                    out.push(ch);
                }
            }
        }
        Err("unterminated JSON string".to_owned())
    }

    fn hash_array(&mut self) -> Result<Vec<Hash>, String> {
        self.expect_byte(b'[')?;
        let mut out = Vec::new();
        if self.eat(b']') {
            return Ok(out);
        }
        loop {
            out.push(self.hash()?);
            if !self.eat(b',') {
                self.expect_byte(b']')?;
                return Ok(out);
            }
        }
    }

    fn opt_str(&mut self) -> Result<Option<String>, String> {
        self.ws();
        if self.s.get(self.pos..self.pos + 4) == Some(b"null") {
            self.pos += 4;
            Ok(None)
        } else {
            Ok(Some(self.str()?))
        }
    }

    fn string_array(&mut self) -> Result<Vec<String>, String> {
        self.expect_byte(b'[')?;
        let mut out = Vec::new();
        if self.eat(b']') {
            return Ok(out);
        }
        loop {
            out.push(self.str()?);
            if !self.eat(b',') {
                self.expect_byte(b']')?;
                return Ok(out);
            }
        }
    }
}

// ============================================================================
// Stage 4 PR-45: Curated Card Overlay, Blind Curation Dossiers, and Validator
// ============================================================================

/// Lifecycle status of a curated semantic catalog card.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CuratedCardStatus {
    Curated,
    Deprecated,
    Superseded,
}

impl CuratedCardStatus {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Curated => "curated",
            Self::Deprecated => "deprecated",
            Self::Superseded => "superseded",
        }
    }

    pub fn parse(s: &str) -> Result<Self, String> {
        match s {
            "curated" => Ok(Self::Curated),
            "deprecated" => Ok(Self::Deprecated),
            "superseded" => Ok(Self::Superseded),
            other => Err(format!("unknown curated card status `{other}`")),
        }
    }
}

/// Per-theorem curated semantic overlay stored at
/// `<catalog_dir>/curated/<domain>/<thm_hash_16>.json`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CuratedCard {
    pub schema_version: u32,
    pub digest_alg: String,
    pub thm_hash: String,
    pub statement_digest: String,
    pub canonical_name: String,
    pub aliases: Vec<String>,
    pub meaning: String,
    pub tags: Vec<String>,
    pub status: CuratedCardStatus,
    pub superseded_by: Option<String>,
    pub curated_by: String,
    pub curated_commit: String,
}

impl CuratedCard {
    /// Returns true if this card participates in global active `canonical_name` uniqueness.
    pub fn is_active(&self) -> bool {
        self.status != CuratedCardStatus::Superseded && self.superseded_by.is_none()
    }
}

/// Checks whether `name` matches `^[a-z][a-z0-9_]*(\.[a-z][a-z0-9_]*)+$`.
pub fn is_valid_canonical_name(name: &str) -> bool {
    let mut seg_count = 0usize;
    for seg in name.split('.') {
        let bytes = seg.as_bytes();
        let Some(&first) = bytes.first() else {
            return false;
        };
        if !first.is_ascii_lowercase() {
            return false;
        }
        if !bytes[1..]
            .iter()
            .all(|&b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'_')
        {
            return false;
        }
        seg_count += 1;
    }
    seg_count >= 2
}

/// Checks whether `s` is a valid lowercase hex cryptographic digest (`[0-9a-f]{64,128}`, even length).
pub fn is_valid_digest_hex(s: &str) -> bool {
    let len = s.len();
    (64..=128).contains(&len)
        && len.is_multiple_of(2)
        && s.bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

fn push_pretty_string_array(out: &mut String, items: &[String]) {
    out.push('[');
    for (i, s) in items.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        push_json_str(out, s);
    }
    out.push(']');
}

/// Serializes a `CuratedCard` into deterministic pretty-printed canonical JSON.
pub fn format_curated_card_json(card: &CuratedCard) -> String {
    let mut out = String::with_capacity(512);
    out.push_str("{\n");
    let _ = writeln!(out, "  \"schema_version\": {},", card.schema_version);
    out.push_str("  \"digest_alg\": ");
    push_json_str(&mut out, &card.digest_alg);
    out.push_str(",\n  \"thm_hash\": ");
    push_json_str(&mut out, &card.thm_hash);
    out.push_str(",\n  \"statement_digest\": ");
    push_json_str(&mut out, &card.statement_digest);
    out.push_str(",\n  \"canonical_name\": ");
    push_json_str(&mut out, &card.canonical_name);
    out.push_str(",\n  \"aliases\": ");
    push_pretty_string_array(&mut out, &card.aliases);
    out.push_str(",\n  \"meaning\": ");
    push_json_str(&mut out, &card.meaning);
    out.push_str(",\n  \"tags\": ");
    push_pretty_string_array(&mut out, &card.tags);
    out.push_str(",\n  \"status\": ");
    push_json_str(&mut out, card.status.as_str());
    out.push_str(",\n  \"superseded_by\": ");
    match &card.superseded_by {
        Some(target) => push_json_str(&mut out, target),
        None => out.push_str("null"),
    }
    out.push_str(",\n  \"curated_by\": ");
    push_json_str(&mut out, &card.curated_by);
    out.push_str(",\n  \"curated_commit\": ");
    push_json_str(&mut out, &card.curated_commit);
    out.push_str("\n}\n");
    out
}

/// Strictly parses a `CuratedCard` from JSON with zero external crates.
/// Rejects malformed syntax, unknown fields, duplicate fields, missing fields,
/// unsupported `schema_version`, and invalid `status`.
pub fn parse_curated_card_json(raw: &str) -> Result<CuratedCard, String> {
    let mut c = JsonCursor::new(raw);
    let mut schema_version = 0u32;
    let mut digest_alg = String::new();
    let mut thm_hash = String::new();
    let mut statement_digest = String::new();
    let mut canonical_name = String::new();
    let mut aliases = Vec::new();
    let mut meaning = String::new();
    let mut tags = Vec::new();
    let mut status = CuratedCardStatus::Curated;
    let mut superseded_by = None;
    let mut curated_by = String::new();
    let mut curated_commit = String::new();

    let mask = c.obj(|k, c| match k {
        "schema_version" => {
            schema_version = u32::try_from(c.u64()?)
                .map_err(|_| "schema_version overflow".to_owned())?;
            Ok(0)
        }
        "digest_alg" => {
            digest_alg = c.str()?;
            Ok(1)
        }
        "thm_hash" => {
            thm_hash = c.str()?;
            Ok(2)
        }
        "statement_digest" => {
            statement_digest = c.str()?;
            Ok(3)
        }
        "canonical_name" => {
            canonical_name = c.str()?;
            Ok(4)
        }
        "aliases" => {
            aliases = c.string_array()?;
            Ok(5)
        }
        "meaning" => {
            meaning = c.str()?;
            Ok(6)
        }
        "tags" => {
            tags = c.string_array()?;
            Ok(7)
        }
        "status" => {
            status = CuratedCardStatus::parse(&c.str()?)?;
            Ok(8)
        }
        "superseded_by" => {
            superseded_by = c.opt_str()?;
            Ok(9)
        }
        "curated_by" => {
            curated_by = c.str()?;
            Ok(10)
        }
        "curated_commit" => {
            curated_commit = c.str()?;
            Ok(11)
        }
        other => Err(format!("unknown curated card field `{other}`")),
    })?;
    c.finish()?;

    const REQUIRED_MASK: u32 = (1u32 << 12) - 1;
    if mask != REQUIRED_MASK {
        return Err("missing required field in CuratedCard".to_owned());
    }
    if schema_version != CATALOG_SCHEMA_VERSION {
        return Err(format!(
            "unsupported curated card schema_version {schema_version} (expected {CATALOG_SCHEMA_VERSION})"
        ));
    }

    Ok(CuratedCard {
        schema_version,
        digest_alg,
        thm_hash,
        statement_digest,
        canonical_name,
        aliases,
        meaning,
        tags,
        status,
        superseded_by,
        curated_by,
        curated_commit,
    })
}

struct WalkedCuratedEntry {
    full_path: PathBuf,
    rel_path: String,
    is_symlink: bool,
}

fn normalize_rel_path(root: &Path, path: &Path) -> String {
    let rel = path.strip_prefix(root).unwrap_or(path);
    let mut parts = Vec::new();
    for comp in rel.components() {
        parts.push(comp.as_os_str().to_string_lossy().into_owned());
    }
    parts.join("/")
}

/// Iteratively walks `<curated_dir>` and returns all non-directory entries sorted
/// deterministically by normalized POSIX relative path.
fn walk_curated_entries(curated_dir: &Path) -> Result<Vec<WalkedCuratedEntry>, String> {
    if !curated_dir.exists() {
        return Ok(Vec::new());
    }
    let root_meta = fs::symlink_metadata(curated_dir)
        .map_err(|e| format!("stat {}: {e}", curated_dir.display()))?;
    if root_meta.file_type().is_symlink() {
        return Err(format!(
            "curated directory {} must not be a symlink",
            curated_dir.display()
        ));
    }
    if !root_meta.is_dir() {
        return Err(format!(
            "curated path {} is not a directory",
            curated_dir.display()
        ));
    }

    let mut files = Vec::new();
    let mut stack = vec![curated_dir.to_path_buf()];
    while let Some(dir) = stack.pop() {
        let rd = fs::read_dir(&dir).map_err(|e| format!("read_dir({}): {e}", dir.display()))?;
        let mut children: Vec<PathBuf> = Vec::new();
        for entry in rd {
            let entry = entry.map_err(|e| format!("read_dir entry({}): {e}", dir.display()))?;
            children.push(entry.path());
        }
        children.sort();

        for child in children.into_iter().rev() {
            let meta = fs::symlink_metadata(&child)
                .map_err(|e| format!("symlink_metadata({}): {e}", child.display()))?;
            let ft = meta.file_type();
            if ft.is_symlink() {
                files.push(WalkedCuratedEntry {
                    rel_path: normalize_rel_path(curated_dir, &child),
                    full_path: child,
                    is_symlink: true,
                });
            } else if ft.is_dir() {
                stack.push(child);
            } else {
                files.push(WalkedCuratedEntry {
                    rel_path: normalize_rel_path(curated_dir, &child),
                    full_path: child,
                    is_symlink: false,
                });
            }
        }
    }

    files.sort_by(|a, b| a.rel_path.cmp(&b.rel_path));
    Ok(files)
}

/// Loads all curated cards under `<catalog_dir>/curated/**/*.json`, sorted
/// deterministically by relative path. Returns `(path, raw_json, card)` tuples.
pub fn load_curated_cards(catalog_dir: &Path) -> Result<Vec<(PathBuf, String, CuratedCard)>, String> {
    let curated_dir = catalog_dir.join("curated");
    let entries = walk_curated_entries(&curated_dir)?;
    let mut cards = Vec::with_capacity(entries.len());

    for entry in entries {
        if entry.is_symlink {
            return Err(format!(
                "symlink not allowed under curated/: {}",
                entry.rel_path
            ));
        }
        if !entry.rel_path.ends_with(".json") {
            continue;
        }
        let raw = fs::read_to_string(&entry.full_path)
            .map_err(|e| format!("read curated card {}: {e}", entry.full_path.display()))?;
        let card = parse_curated_card_json(&raw)
            .map_err(|e| format!("parse curated card {}: {e}", entry.rel_path))?;
        cards.push((entry.full_path, raw, card));
    }

    Ok(cards)
}

/// Unfolded `DefConst` definition extracted strictly from `Kernel::const_def`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UnfoldedConstDef {
    pub const_id: u32,
    pub symbol: String,
    pub definition: String,
}

/// Direct admitted theorem dependency statement included in a blind curation dossier.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DirectDepStatement {
    pub thm_hash: Hash,
    pub canonical_statement: String,
}

/// Blind mathematical curation dossier built strictly from `Core::replay` data.
/// Contains zero commit messages, PR notes, source file paths, or Rust identifiers.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BlindCurationDossier {
    pub digest_alg: String,
    pub thm_hash: Hash,
    pub statement_digest: Hash,
    pub entry_id: u64,
    pub reuse_count: usize,
    pub canonical_statement: String,
    pub type_signature: String,
    pub used_axioms: u32,
    pub proof_scope: CatalogProofScope,
    pub relationship: Relationship,
    pub const_defs: Vec<UnfoldedConstDef>,
    pub used_thms: Vec<DirectDepStatement>,
}

impl BlindCurationDossier {
    pub fn to_json(&self) -> String {
        let mut out = String::with_capacity(512);
        self.write_json_into(&mut out);
        out
    }

    fn write_json_into(&self, out: &mut String) {
        out.push_str(r#"{"digest_alg":"#);
        push_json_str(out, &self.digest_alg);
        let _ = write!(
            out,
            r#","thm_hash":"{}","statement_digest":"{}","entry_id":{},"reuse_count":{},"canonical_statement":"#,
            to_hex(&self.thm_hash),
            to_hex(&self.statement_digest),
            self.entry_id,
            self.reuse_count,
        );
        push_json_str(out, &self.canonical_statement);
        out.push_str(r#","type_signature":"#);
        push_json_str(out, &self.type_signature);
        let _ = write!(
            out,
            r#","used_axioms":{},"proof_scope":"{}","relationship":"#,
            self.used_axioms,
            self.proof_scope.as_str(),
        );
        write_relationship_json(out, &self.relationship);
        out.push_str(r#","const_defs":["#);
        for (i, def) in self.const_defs.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            let _ = write!(out, r#"{{"const_id":{},"symbol":"#, def.const_id);
            push_json_str(out, &def.symbol);
            out.push_str(r#","definition":"#);
            push_json_str(out, &def.definition);
            out.push('}');
        }
        out.push_str(r#"],"used_thms":["#);
        for (i, dep) in self.used_thms.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            let _ = write!(
                out,
                r#"{{"thm_hash":"{}","canonical_statement":"#,
                to_hex(&dep.thm_hash)
            );
            push_json_str(out, &dep.canonical_statement);
            out.push('}');
        }
        out.push_str("]}");
    }
}

/// Top-level blinded curation queue response returned by `build_curation_queue`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CurationQueueReport {
    pub schema_version: u32,
    pub digest_alg: String,
    pub total_admitted: usize,
    pub curated_count: usize,
    pub uncurated_count: usize,
    pub limit: usize,
    pub dossiers: Vec<BlindCurationDossier>,
}

impl CurationQueueReport {
    pub fn to_json(&self) -> String {
        let mut out = String::with_capacity(256 + self.dossiers.len() * 512);
        let _ = write!(
            out,
            r#"{{"schema_version":{},"digest_alg":"#,
            self.schema_version
        );
        push_json_str(&mut out, &self.digest_alg);
        let _ = write!(
            out,
            r#","total_admitted":{},"curated_count":{},"uncurated_count":{},"limit":{},"dossiers":["#,
            self.total_admitted, self.curated_count, self.uncurated_count, self.limit,
        );
        for (i, dossier) in self.dossiers.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            dossier.write_json_into(&mut out);
        }
        out.push_str("]}");
        out
    }

    pub fn to_text(&self) -> String {
        let mut out = String::with_capacity(128 + self.dossiers.len() * 160);
        let _ = writeln!(
            out,
            "OK: catalog queue total_admitted={} curated={} uncurated={} shown={}",
            self.total_admitted,
            self.curated_count,
            self.uncurated_count,
            self.dossiers.len(),
        );
        for (idx, d) in self.dossiers.iter().enumerate() {
            let hex = to_hex(&d.thm_hash);
            let _ = writeln!(
                out,
                "  [{}] entry_id={} reuse={} scope={} axioms={} thm={} type=\"{}\" stmt=\"{}\" const_defs={} used_thms={}",
                idx + 1,
                d.entry_id,
                d.reuse_count,
                d.proof_scope.as_str(),
                d.used_axioms,
                &hex[..16],
                d.type_signature,
                d.canonical_statement,
                d.const_defs.len(),
                d.used_thms.len(),
            );
        }
        out
    }
}

fn format_term_cached(
    arena: &HolArena,
    tid: TermId,
    type_cache: &mut HashMap<TypeId, String>,
    term_cache: &mut HashMap<TermId, String>,
) -> Result<String, String> {
    if let Some(existing) = term_cache.get(&tid) {
        return Ok(existing.clone());
    }
    let formatted = format_canonical_term_with_cache(arena, tid, type_cache)?;
    term_cache.insert(tid, formatted.clone());
    Ok(formatted)
}

/// Builds a ranked, blinded curation queue strictly from `&Core` while excluding
/// every `thm_hash` that already has a curated card under `<catalog_dir>/curated/**/*.json`.
///
/// Ranked deterministically by `reuse_count` descending, then `entry_id` ascending,
/// truncated to `limit`.
pub fn build_curation_queue(
    core: &Core,
    catalog_dir: &Path,
    limit: usize,
) -> Result<CurationQueueReport, String> {
    let curated_cards = load_curated_cards(catalog_dir)?;
    let mut curated_hashes: HashSet<Hash> = HashSet::with_capacity(curated_cards.len());
    for (_, _, card) in &curated_cards {
        if let Some(h) = from_hex(&card.thm_hash) {
            curated_hashes.insert(h);
        }
    }

    let mut ordered_entries: Vec<&AdmitEntry> = core.entries().iter().collect();
    ordered_entries.sort_by_key(|e| e.entry_id);

    let mut seen_thms: HashSet<Hash> = HashSet::with_capacity(ordered_entries.len());
    let mut total_admitted = 0usize;
    let mut candidates: Vec<(usize, &AdmitEntry)> = Vec::new();

    for entry in ordered_entries {
        if !seen_thms.insert(entry.thm_hash) {
            continue;
        }
        total_admitted += 1;
        if curated_hashes.contains(&entry.thm_hash) {
            continue;
        }
        let reuse_count = core.dependents_of(&entry.thm_hash).len();
        candidates.push((reuse_count, entry));
    }

    let uncurated_count = candidates.len();
    let curated_count = total_admitted - uncurated_count;

    candidates.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.entry_id.cmp(&b.1.entry_id)));
    candidates.truncate(limit);

    let mut contaminated_hashes = collect_probabilistic_thm_hashes_from_core(core);
    let kernel = core.kernel();
    let arena = kernel.arena();

    let mut type_cache: HashMap<TypeId, String> = HashMap::new();
    let mut term_cache: HashMap<TermId, String> = HashMap::new();
    let mut const_def_cache: HashMap<u32, String> = HashMap::new();
    let mut dossiers = Vec::with_capacity(candidates.len());

    for (reuse_count, entry) in candidates {
        let thm = kernel.get_thm(&entry.thm_hash).ok_or_else(|| {
            format!(
                "kernel missing admitted theorem {} for entry_id {}",
                to_hex(&entry.thm_hash),
                entry.entry_id
            )
        })?;

        let canonical_statement =
            format_term_cached(arena, thm.concl, &mut type_cache, &mut term_cache)?;
        let statement_digest = compute_statement_digest(&canonical_statement);
        let (_, type_signature) =
            extract_binders_and_type_signature(arena, thm.concl, &mut type_cache)?;
        let proof_scope =
            if verify_deductive_thm_isolation(core, entry.thm_hash, &contaminated_hashes).is_err() {
                contaminated_hashes.insert(entry.thm_hash);
                CatalogProofScope::Probabilistic
            } else {
                CatalogProofScope::Deductive
            };

        let (_, const_ids) = collect_term_const_ids(arena, thm.concl)?;
        let mut const_defs = Vec::new();
        for cid in const_ids {
            let Some(rhs_tid) = kernel.const_def(cid) else {
                continue;
            };
            let definition = if let Some(cached) = const_def_cache.get(&cid) {
                cached.clone()
            } else {
                let formatted =
                    format_term_cached(arena, rhs_tid, &mut type_cache, &mut term_cache)?;
                const_def_cache.insert(cid, formatted.clone());
                formatted
            };
            const_defs.push(UnfoldedConstDef {
                const_id: cid,
                symbol: const_display_name(cid),
                definition,
            });
        }

        let mut dep_hashes = entry.used_thms.clone();
        dep_hashes.sort_unstable();
        dep_hashes.dedup();
        let mut used_thms = Vec::with_capacity(dep_hashes.len());
        for dep_hash in dep_hashes {
            let dep_thm = kernel.get_thm(&dep_hash).ok_or_else(|| {
                format!(
                    "kernel missing dependency theorem {} referenced by entry_id {}",
                    to_hex(&dep_hash),
                    entry.entry_id
                )
            })?;
            let dep_stmt =
                format_term_cached(arena, dep_thm.concl, &mut type_cache, &mut term_cache)?;
            used_thms.push(DirectDepStatement {
                thm_hash: dep_hash,
                canonical_statement: dep_stmt,
            });
        }

        dossiers.push(BlindCurationDossier {
            digest_alg: DEFAULT_DIGEST_ALG.to_owned(),
            thm_hash: entry.thm_hash,
            statement_digest,
            entry_id: entry.entry_id,
            reuse_count,
            canonical_statement,
            type_signature,
            used_axioms: entry.used_axioms,
            proof_scope,
            relationship: entry.relationship.clone(),
            const_defs,
            used_thms,
        });
    }

    Ok(CurationQueueReport {
        schema_version: CATALOG_SCHEMA_VERSION,
        digest_alg: DEFAULT_DIGEST_ALG.to_owned(),
        total_admitted,
        curated_count,
        uncurated_count,
        limit,
        dossiers,
    })
}

/// Structured diagnostic item emitted by `validate_catalog`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CatalogValidationDiagnostic {
    pub code: String,
    pub path: String,
    pub message: String,
}

/// Structured validation verdict returned by `validate_catalog`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CatalogValidationReport {
    pub schema_version: u32,
    pub ok: bool,
    pub mechanical_rows: usize,
    pub curated_cards: usize,
    pub active_curated_cards: usize,
    pub cas_checked: bool,
    pub diagnostics: Vec<CatalogValidationDiagnostic>,
}

impl CatalogValidationReport {
    pub fn to_json(&self) -> String {
        let mut out = String::with_capacity(256 + self.diagnostics.len() * 160);
        let _ = write!(
            out,
            r#"{{"schema_version":{},"ok":{},"mechanical_rows":{},"curated_cards":{},"active_curated_cards":{},"cas_checked":{},"diagnostics":["#,
            self.schema_version,
            if self.ok { "true" } else { "false" },
            self.mechanical_rows,
            self.curated_cards,
            self.active_curated_cards,
            if self.cas_checked { "true" } else { "false" },
        );
        for (i, d) in self.diagnostics.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            out.push_str(r#"{"code":"#);
            push_json_str(&mut out, &d.code);
            out.push_str(r#","path":"#);
            push_json_str(&mut out, &d.path);
            out.push_str(r#","message":"#);
            push_json_str(&mut out, &d.message);
            out.push('}');
        }
        out.push_str("]}");
        out
    }

    pub fn to_text(&self) -> String {
        let status = if self.ok { "OK" } else { "FAIL" };
        let mut out = String::with_capacity(160 + self.diagnostics.len() * 128);
        let _ = write!(
            out,
            "{status}: catalog validate mechanical_rows={} curated_cards={} active_curated_cards={} cas_checked={} diagnostics={}",
            self.mechanical_rows,
            self.curated_cards,
            self.active_curated_cards,
            self.cas_checked,
            self.diagnostics.len(),
        );
        for d in &self.diagnostics {
            let _ = write!(out, "\n  [{}] {}: {}", d.code, d.path, d.message);
        }
        out
    }
}

fn rows_match_kernel_fields(a: &MechanicalCatalogRow, b: &MechanicalCatalogRow) -> bool {
    a.schema_version == b.schema_version
        && a.digest_alg == b.digest_alg
        && a.entry_id == b.entry_id
        && a.thm_hash == b.thm_hash
        && a.proof_hash == b.proof_hash
        && a.checker_id == b.checker_id
        && a.relationship == b.relationship
        && a.used_axioms == b.used_axioms
        && a.proof_scope == b.proof_scope
        && a.used_thms == b.used_thms
        && a.used_modules == b.used_modules
        && a.canonical_statement == b.canonical_statement
        && a.statement_digest == b.statement_digest
        && a.type_signature == b.type_signature
        && a.head_symbols == b.head_symbols
        && a.binder_arity == b.binder_arity
        && a.term_nodes == b.term_nodes
        && a.reuse_count == b.reuse_count
}

fn push_diag(
    diagnostics: &mut Vec<CatalogValidationDiagnostic>,
    code: &str,
    path: impl Into<String>,
    message: impl Into<String>,
) {
    diagnostics.push(CatalogValidationDiagnostic {
        code: code.to_owned(),
        path: path.into(),
        message: message.into(),
    });
}

/// Validates `<catalog_dir>/mechanical.jsonl` (optionally cross-checked against a
/// replayed `&Core`) and every curated overlay file under `<catalog_dir>/curated/`.
pub fn validate_catalog(
    catalog_dir: &Path,
    core: Option<&Core>,
) -> Result<CatalogValidationReport, String> {
    let mut diagnostics = Vec::new();
    let mech_path = catalog_dir.join("mechanical.jsonl");
    let mech_raw = match fs::read_to_string(&mech_path) {
        Ok(s) => s,
        Err(e) => {
            push_diag(
                &mut diagnostics,
                "mechanical_jsonl_missing",
                "mechanical.jsonl",
                format!("cannot read {}: {e}", mech_path.display()),
            );
            return Ok(CatalogValidationReport {
                schema_version: CATALOG_SCHEMA_VERSION,
                ok: false,
                mechanical_rows: 0,
                curated_cards: 0,
                active_curated_cards: 0,
                cas_checked: core.is_some(),
                diagnostics,
            });
        }
    };

    let mech_rows = match parse_mechanical_jsonl(&mech_raw) {
        Ok(rows) => rows,
        Err(e) => {
            push_diag(
                &mut diagnostics,
                "mechanical_jsonl_invalid",
                "mechanical.jsonl",
                e,
            );
            return Ok(CatalogValidationReport {
                schema_version: CATALOG_SCHEMA_VERSION,
                ok: false,
                mechanical_rows: 0,
                curated_cards: 0,
                active_curated_cards: 0,
                cas_checked: core.is_some(),
                diagnostics,
            });
        }
    };

    let mut mech_by_hash: HashMap<Hash, usize> = HashMap::with_capacity(mech_rows.len());
    for (idx, row) in mech_rows.iter().enumerate() {
        if mech_by_hash.insert(row.thm_hash, idx).is_some() {
            push_diag(
                &mut diagnostics,
                "duplicate_mechanical_thm_hash",
                "mechanical.jsonl",
                format!(
                    "duplicate thm_hash {} in mechanical.jsonl",
                    to_hex(&row.thm_hash)
                ),
            );
        }
    }

    if let Some(replayed_core) = core {
        let canonical_mech = serialize_mechanical_jsonl(&mech_rows);
        if mech_raw != canonical_mech {
            push_diag(
                &mut diagnostics,
                "cas_mechanical_mismatch",
                "mechanical.jsonl",
                format!(
                    "mechanical.jsonl formatting drift: {}",
                    describe_byte_drift(canonical_mech.as_bytes(), mech_raw.as_bytes())
                ),
            );
        }
        let replayed_rows = build_mechanical_catalog(replayed_core, "")?;
        if mech_rows.len() != replayed_rows.len() {
            push_diag(
                &mut diagnostics,
                "cas_mechanical_mismatch",
                "mechanical.jsonl",
                format!(
                    "mechanical.jsonl has {} rows, but replayed CAS has {} rows",
                    mech_rows.len(),
                    replayed_rows.len()
                ),
            );
        } else {
            for (idx, (m, r)) in mech_rows.iter().zip(replayed_rows.iter()).enumerate() {
                if !rows_match_kernel_fields(m, r) {
                    push_diag(
                        &mut diagnostics,
                        "cas_mechanical_mismatch",
                        "mechanical.jsonl",
                        format!(
                            "row {} (entry_id={}, thm_hash={}) diverges from replayed CAS (expected entry_id={}, thm_hash={})",
                            idx + 1,
                            m.entry_id,
                            to_hex(&m.thm_hash),
                            r.entry_id,
                            to_hex(&r.thm_hash),
                        ),
                    );
                    break;
                }
            }
        }
    }

    let curated_dir = catalog_dir.join("curated");
    let entries = match walk_curated_entries(&curated_dir) {
        Ok(e) => e,
        Err(e) => {
            push_diag(&mut diagnostics, "curated_dir_invalid", "curated", e);
            return Ok(CatalogValidationReport {
                schema_version: CATALOG_SCHEMA_VERSION,
                ok: false,
                mechanical_rows: mech_rows.len(),
                curated_cards: 0,
                active_curated_cards: 0,
                cas_checked: core.is_some(),
                diagnostics,
            });
        }
    };

    let mut curated_cards = 0usize;
    let mut active_curated_cards = 0usize;
    let mut seen_card_thms: HashMap<String, String> = HashMap::with_capacity(entries.len());
    let mut active_names: HashMap<String, String> = HashMap::with_capacity(entries.len());

    for entry in entries {
        let diag_path = format!("curated/{}", entry.rel_path);
        if entry.is_symlink {
            push_diag(
                &mut diagnostics,
                "symlink_not_allowed",
                diag_path,
                "symlinks are forbidden under curated/",
            );
            continue;
        }
        if !entry.rel_path.ends_with(".json") {
            push_diag(
                &mut diagnostics,
                "non_json_file",
                diag_path,
                "non-.json file is forbidden under curated/",
            );
            continue;
        }

        let raw = match fs::read_to_string(&entry.full_path) {
            Ok(s) => s,
            Err(e) => {
                push_diag(
                    &mut diagnostics,
                    "unreadable_card",
                    diag_path,
                    format!("failed reading curated card: {e}"),
                );
                continue;
            }
        };

        let card = match parse_curated_card_json(&raw) {
            Ok(c) => c,
            Err(e) => {
                push_diag(&mut diagnostics, "malformed_card_json", diag_path, e);
                continue;
            }
        };

        curated_cards += 1;

        let valid_thm_hex = is_valid_digest_hex(&card.thm_hash);
        if !valid_thm_hex {
            push_diag(
                &mut diagnostics,
                "invalid_thm_hash",
                &diag_path,
                format!("invalid lowercase hex thm_hash `{}`", card.thm_hash),
            );
        }

        let valid_stmt_hex = is_valid_digest_hex(&card.statement_digest);
        if !valid_stmt_hex {
            push_diag(
                &mut diagnostics,
                "invalid_statement_digest",
                &diag_path,
                format!(
                    "invalid lowercase hex statement_digest `{}`",
                    card.statement_digest
                ),
            );
        }

        let actual_fname = entry
            .full_path
            .file_name()
            .and_then(|s| s.to_str())
            .unwrap_or("");
        if valid_thm_hex {
            let expected_fname = format!("{}.json", &card.thm_hash[..16]);
            if actual_fname != expected_fname {
                push_diag(
                    &mut diagnostics,
                    "filename_hash_mismatch",
                    &diag_path,
                    format!(
                        "filename `{actual_fname}` does not match expected `{expected_fname}` for thm_hash `{}`",
                        card.thm_hash
                    ),
                );
            }
        } else {
            push_diag(
                &mut diagnostics,
                "filename_hash_mismatch",
                &diag_path,
                format!(
                    "filename `{actual_fname}` cannot match invalid thm_hash `{}`",
                    card.thm_hash
                ),
            );
        }

        if let Some(prev_path) = seen_card_thms.insert(card.thm_hash.clone(), diag_path.clone()) {
            push_diag(
                &mut diagnostics,
                "duplicate_curated_thm_hash",
                &diag_path,
                format!(
                    "duplicate curated card for thm_hash `{}` (already curated in {prev_path})",
                    card.thm_hash
                ),
            );
        }

        let parsed_thm_hash = if valid_thm_hex {
            from_hex(&card.thm_hash)
        } else {
            None
        };
        if let Some(mech_row) = parsed_thm_hash
            .and_then(|h| mech_by_hash.get(&h))
            .map(|&idx| &mech_rows[idx])
        {
            if card.digest_alg != mech_row.digest_alg {
                push_diag(
                    &mut diagnostics,
                    "digest_alg_mismatch",
                    &diag_path,
                    format!(
                        "card digest_alg `{}` does not match mechanical row `{}`",
                        card.digest_alg, mech_row.digest_alg
                    ),
                );
            }
            let expected_stmt = to_hex(&mech_row.statement_digest);
            if card.statement_digest != expected_stmt {
                push_diag(
                    &mut diagnostics,
                    "statement_digest_mismatch",
                    &diag_path,
                    format!(
                        "card statement_digest `{}` does not match mechanical row `{expected_stmt}`",
                        card.statement_digest
                    ),
                );
            }
        } else {
            push_diag(
                &mut diagnostics,
                "unknown_thm_hash",
                &diag_path,
                format!(
                    "thm_hash `{}` is not present in mechanical.jsonl",
                    card.thm_hash
                ),
            );
        }

        if card.meaning.trim().is_empty() {
            push_diag(
                &mut diagnostics,
                "empty_meaning",
                &diag_path,
                "curated card meaning must be non-empty",
            );
        }

        if !is_valid_canonical_name(&card.canonical_name) {
            push_diag(
                &mut diagnostics,
                "invalid_canonical_name",
                &diag_path,
                format!(
                    "canonical_name `{}` must match ^[a-z][a-z0-9_]*(\\.[a-z][a-z0-9_]*)+$",
                    card.canonical_name
                ),
            );
        } else if card.is_active() {
            active_curated_cards += 1;
            if let Some(prev_path) = active_names.insert(card.canonical_name.clone(), diag_path.clone())
            {
                push_diag(
                    &mut diagnostics,
                    "duplicate_active_canonical_name",
                    &diag_path,
                    format!(
                        "duplicate active canonical_name `{}` (already active in {prev_path})",
                        card.canonical_name
                    ),
                );
            }
        }

        if let Some(target) = &card.superseded_by {
            if target == &card.thm_hash {
                push_diag(
                    &mut diagnostics,
                    "self_supersede",
                    &diag_path,
                    format!("superseded_by must not equal card thm_hash `{target}`"),
                );
            } else {
                let target_exists = is_valid_digest_hex(target)
                    && from_hex(target).is_some_and(|h| mech_by_hash.contains_key(&h));
                if !target_exists {
                    push_diag(
                        &mut diagnostics,
                        "dangling_superseded_by",
                        &diag_path,
                        format!(
                            "superseded_by `{target}` is not an admitted thm_hash in mechanical.jsonl"
                        ),
                    );
                }
            }
        }

        let canonical = format_curated_card_json(&card);
        if raw != canonical {
            push_diag(
                &mut diagnostics,
                "non_canonical_json",
                &diag_path,
                format!(
                    "curated card JSON is not in canonical pretty-printed format ({})",
                    describe_byte_drift(canonical.as_bytes(), raw.as_bytes())
                ),
            );
        }
    }

    Ok(CatalogValidationReport {
        schema_version: CATALOG_SCHEMA_VERSION,
        ok: diagnostics.is_empty(),
        mechanical_rows: mech_rows.len(),
        curated_cards,
        active_curated_cards,
        cas_checked: core.is_some(),
        diagnostics,
    })
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CatalogRelationshipFilter {
    Theorem,
    Implements,
    Refines,
    Equivalent,
    SoundChecker,
    ResourceBound,
    RegisterChecker,
}

impl CatalogRelationshipFilter {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Theorem => "theorem",
            Self::Implements => "implements",
            Self::Refines => "refines",
            Self::Equivalent => "equivalent",
            Self::SoundChecker => "sound_checker",
            Self::ResourceBound => "resource_bound",
            Self::RegisterChecker => "register_checker",
        }
    }

    pub const fn from_relationship(rel: &Relationship) -> Self {
        match rel {
            Relationship::Theorem => Self::Theorem,
            Relationship::Implements { .. } => Self::Implements,
            Relationship::Refines { .. } => Self::Refines,
            Relationship::Equivalent { .. } => Self::Equivalent,
            Relationship::SoundChecker { .. } => Self::SoundChecker,
            Relationship::ResourceBound { .. } => Self::ResourceBound,
            Relationship::RegisterChecker { .. } => Self::RegisterChecker,
        }
    }

    pub fn parse(s: &str) -> Result<Self, String> {
        let mut norm = String::with_capacity(s.len());
        for ch in s.trim().chars() {
            if ch != '_' && ch != '-' {
                norm.push(ch.to_ascii_lowercase());
            }
        }
        match norm.as_str() {
            "theorem" => Ok(Self::Theorem),
            "implements" => Ok(Self::Implements),
            "refines" => Ok(Self::Refines),
            "equivalent" => Ok(Self::Equivalent),
            "soundchecker" => Ok(Self::SoundChecker),
            "resourcebound" => Ok(Self::ResourceBound),
            "registerchecker" => Ok(Self::RegisterChecker),
            _ => Err(format!(
                "unknown relationship `{s}` (expected theorem|implements|refines|equivalent|sound_checker|resource_bound|register_checker)"
            )),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CatalogStatusFilter {
    Active,
    Deprecated,
    Superseded,
    Uncurated,
}

impl CatalogStatusFilter {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Active => "active",
            Self::Deprecated => "deprecated",
            Self::Superseded => "superseded",
            Self::Uncurated => "uncurated",
        }
    }

    pub fn parse(s: &str) -> Result<Self, String> {
        match s.trim().to_ascii_lowercase().as_str() {
            "active" | "curated" => Ok(Self::Active),
            "deprecated" => Ok(Self::Deprecated),
            "superseded" => Ok(Self::Superseded),
            "uncurated" => Ok(Self::Uncurated),
            _ => Err(format!(
                "unknown status `{s}` (expected active|deprecated|superseded|uncurated)"
            )),
        }
    }

    pub fn matches_card(self, card: Option<&CuratedCard>) -> bool {
        match self {
            Self::Active => card.is_some_and(|c| {
                c.status == CuratedCardStatus::Curated && c.superseded_by.is_none()
            }),
            Self::Deprecated => card.is_some_and(|c| {
                c.status == CuratedCardStatus::Deprecated && c.superseded_by.is_none()
            }),
            Self::Superseded => card.is_some_and(|c| {
                c.status == CuratedCardStatus::Superseded || c.superseded_by.is_some()
            }),
            Self::Uncurated => card.is_none(),
        }
    }
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct CatalogQuery {
    pub text: Option<String>,
    pub head_symbol: Option<String>,
    pub max_axioms: Option<u32>,
    pub proof_scope: Option<CatalogProofScope>,
    pub relationship: Option<CatalogRelationshipFilter>,
    pub status: Option<CatalogStatusFilter>,
    pub min_reuse: Option<usize>,
    pub limit: Option<usize>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CatalogQueryHit {
    pub thm_hash: Hash,
    pub digest_alg: String,
    pub statement_digest: Hash,
    pub entry_id: u64,
    pub canonical_statement: String,
    pub type_signature: String,
    pub head_symbols: Vec<String>,
    pub used_axioms: u32,
    pub proof_scope: CatalogProofScope,
    pub relationship: Relationship,
    pub reuse_count: usize,
    pub canonical_name: Option<String>,
    pub domain: Option<String>,
    pub status: Option<CuratedCardStatus>,
    pub aliases: Vec<String>,
    pub tags: Vec<String>,
    pub meaning: Option<String>,
    pub superseded_by: Option<String>,
    pub score: u32,
}

impl CatalogQueryHit {
    pub fn to_json(&self) -> String {
        let mut out = String::with_capacity(512);
        self.write_json_into(&mut out);
        out
    }

    fn write_json_into(&self, out: &mut String) {
        let _ = write!(out, r#"{{"thm_hash":"{}","digest_alg":"#, to_hex(&self.thm_hash));
        push_json_str(out, &self.digest_alg);
        let _ = write!(
            out,
            r#","statement_digest":"{}","entry_id":{},"canonical_statement":"#,
            to_hex(&self.statement_digest),
            self.entry_id,
        );
        push_json_str(out, &self.canonical_statement);
        out.push_str(r#","type_signature":"#);
        push_json_str(out, &self.type_signature);
        out.push_str(r#","head_symbols":"#);
        push_string_array(out, &self.head_symbols);
        let _ = write!(
            out,
            r#","used_axioms":{},"proof_scope":"{}","relationship":"#,
            self.used_axioms,
            self.proof_scope.as_str(),
        );
        write_relationship_json(out, &self.relationship);
        let _ = write!(out, r#","reuse_count":{},"canonical_name":"#, self.reuse_count);
        push_opt_json_str(out, self.canonical_name.as_deref());
        out.push_str(r#","domain":"#);
        push_opt_json_str(out, self.domain.as_deref());
        out.push_str(r#","status":"#);
        push_opt_json_str(out, self.status.map(CuratedCardStatus::as_str));
        out.push_str(r#","aliases":"#);
        push_string_array(out, &self.aliases);
        out.push_str(r#","tags":"#);
        push_string_array(out, &self.tags);
        out.push_str(r#","meaning":"#);
        push_opt_json_str(out, self.meaning.as_deref());
        out.push_str(r#","superseded_by":"#);
        push_opt_json_str(out, self.superseded_by.as_deref());
        let _ = write!(out, r#","score":{}}}"#, self.score);
    }

    pub fn to_text(&self) -> String {
        let mut out = String::with_capacity(320);
        let hex = to_hex(&self.thm_hash);
        let name_label = self.canonical_name.as_deref().unwrap_or("<uncurated>");
        let status_label = self.status.map_or("uncurated", CuratedCardStatus::as_str);
        let _ = writeln!(
            out,
            "OK: catalog entry {} (thm={}, entry_id={}, reuse={}, scope={}, axioms={}, rel={}, status={})",
            name_label,
            hex,
            self.entry_id,
            self.reuse_count,
            self.proof_scope.as_str(),
            self.used_axioms,
            CatalogRelationshipFilter::from_relationship(&self.relationship).as_str(),
            status_label,
        );
        if let Some(ref dom) = self.domain {
            let _ = writeln!(out, "  domain: {dom}");
        }
        if !self.aliases.is_empty() {
            let _ = writeln!(out, "  aliases: {}", self.aliases.join(", "));
        }
        if !self.tags.is_empty() {
            let _ = writeln!(out, "  tags: {}", self.tags.join(", "));
        }
        if let Some(ref meaning) = self.meaning {
            let _ = writeln!(out, "  meaning: {meaning}");
        }
        if let Some(ref sup) = self.superseded_by {
            let _ = writeln!(out, "  superseded_by: {sup}");
        }
        let _ = writeln!(out, "  type: {}", self.type_signature);
        let _ = writeln!(out, "  head_symbols: {}", self.head_symbols.join(", "));
        let _ = writeln!(out, "  statement: {}", self.canonical_statement);
        out
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CatalogQueryReport {
    pub schema_version: u32,
    pub digest_alg: String,
    pub total_mechanical: usize,
    pub total_curated: usize,
    pub total_matched: usize,
    pub hits: Vec<CatalogQueryHit>,
}

impl CatalogQueryReport {
    pub fn to_json(&self) -> String {
        let mut out = String::with_capacity(256 + self.hits.len() * 512);
        let _ = write!(
            out,
            r#"{{"schema_version":{},"digest_alg":"#,
            self.schema_version
        );
        push_json_str(&mut out, &self.digest_alg);
        let _ = write!(
            out,
            r#","total_mechanical":{},"total_curated":{},"total_matched":{},"hits":["#,
            self.total_mechanical, self.total_curated, self.total_matched,
        );
        for (i, hit) in self.hits.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            hit.write_json_into(&mut out);
        }
        out.push_str("]}");
        out
    }

    pub fn to_text(&self) -> String {
        let mut out = String::with_capacity(128 + self.hits.len() * 160);
        let _ = writeln!(
            out,
            "OK: catalog query total_mechanical={} total_curated={} matched={} shown={}",
            self.total_mechanical,
            self.total_curated,
            self.total_matched,
            self.hits.len(),
        );
        for (idx, hit) in self.hits.iter().enumerate() {
            let hex = to_hex(&hit.thm_hash);
            let name = hit.canonical_name.as_deref().unwrap_or("<uncurated>");
            let status = hit.status.map_or("uncurated", CuratedCardStatus::as_str);
            let _ = writeln!(
                out,
                "  [{}] score={} reuse={} entry_id={} thm={} name={} status={} scope={} axioms={} stmt=\"{}\"",
                idx + 1,
                hit.score,
                hit.reuse_count,
                hit.entry_id,
                &hex[..16],
                name,
                status,
                hit.proof_scope.as_str(),
                hit.used_axioms,
                hit.canonical_statement,
            );
        }
        out
    }
}

fn push_opt_json_str(out: &mut String, val: Option<&str>) {
    match val {
        Some(s) => push_json_str(out, s),
        None => out.push_str("null"),
    }
}

struct CuratedOverlay {
    domain: Option<String>,
    card: CuratedCard,
}

fn load_curated_overlay_map(catalog_dir: &Path) -> Result<HashMap<Hash, CuratedOverlay>, String> {
    let curated_dir = catalog_dir.join("curated");
    let entries = walk_curated_entries(&curated_dir)?;
    let mut map: HashMap<Hash, CuratedOverlay> = HashMap::with_capacity(entries.len());

    for entry in entries {
        if entry.is_symlink {
            return Err(format!(
                "symlink not allowed under curated/: {}",
                entry.rel_path
            ));
        }
        if !entry.rel_path.ends_with(".json") {
            continue;
        }
        let raw = fs::read_to_string(&entry.full_path)
            .map_err(|e| format!("read curated card {}: {e}", entry.full_path.display()))?;
        let card = parse_curated_card_json(&raw)
            .map_err(|e| format!("parse curated card {}: {e}", entry.rel_path))?;
        let Some(thm_hash) = from_hex(&card.thm_hash) else {
            continue;
        };
        let domain = entry
            .rel_path
            .rsplit_once('/')
            .map(|(dom, _)| dom.to_owned());
        match map.get(&thm_hash) {
            Some(prev) if prev.card.is_active() => {}
            _ => {
                map.insert(thm_hash, CuratedOverlay { domain, card });
            }
        }
    }

    Ok(map)
}

fn build_query_hit(
    row: &MechanicalCatalogRow,
    overlay: Option<&CuratedOverlay>,
    score: u32,
) -> CatalogQueryHit {
    match overlay {
        Some(ov) => CatalogQueryHit {
            thm_hash: row.thm_hash,
            digest_alg: row.digest_alg.clone(),
            statement_digest: row.statement_digest,
            entry_id: row.entry_id,
            canonical_statement: row.canonical_statement.clone(),
            type_signature: row.type_signature.clone(),
            head_symbols: row.head_symbols.clone(),
            used_axioms: row.used_axioms,
            proof_scope: row.proof_scope,
            relationship: row.relationship.clone(),
            reuse_count: row.reuse_count,
            canonical_name: Some(ov.card.canonical_name.clone()),
            domain: ov.domain.clone(),
            status: Some(ov.card.status),
            aliases: ov.card.aliases.clone(),
            tags: ov.card.tags.clone(),
            meaning: Some(ov.card.meaning.clone()),
            superseded_by: ov.card.superseded_by.clone(),
            score,
        },
        None => CatalogQueryHit {
            thm_hash: row.thm_hash,
            digest_alg: row.digest_alg.clone(),
            statement_digest: row.statement_digest,
            entry_id: row.entry_id,
            canonical_statement: row.canonical_statement.clone(),
            type_signature: row.type_signature.clone(),
            head_symbols: row.head_symbols.clone(),
            used_axioms: row.used_axioms,
            proof_scope: row.proof_scope,
            relationship: row.relationship.clone(),
            reuse_count: row.reuse_count,
            canonical_name: None,
            domain: None,
            status: None,
            aliases: Vec::new(),
            tags: Vec::new(),
            meaning: None,
            superseded_by: None,
            score,
        },
    }
}

struct PreparedTextQuery {
    full_lower: String,
    tokens: Vec<String>,
}

fn prepare_text_query(raw: Option<&str>) -> Option<PreparedTextQuery> {
    let trimmed = raw?.trim();
    if trimmed.is_empty() {
        return None;
    }
    let full_lower = trimmed.to_lowercase();
    let tokens: Vec<String> = full_lower
        .split_whitespace()
        .map(str::to_owned)
        .collect();
    if tokens.is_empty() {
        None
    } else {
        Some(PreparedTextQuery { full_lower, tokens })
    }
}

fn eq_ci(haystack: &str, needle_lower: &str) -> bool {
    if haystack.is_ascii() && needle_lower.is_ascii() {
        haystack.eq_ignore_ascii_case(needle_lower)
    } else {
        haystack.to_lowercase() == needle_lower
    }
}

fn contains_ci(haystack: &str, needle_lower: &str) -> bool {
    if needle_lower.is_empty() {
        return true;
    }
    if haystack.is_ascii() && needle_lower.is_ascii() {
        let hb = haystack.as_bytes();
        let nb = needle_lower.as_bytes();
        if nb.len() > hb.len() {
            return false;
        }
        hb.windows(nb.len())
            .any(|w| w.iter().zip(nb.iter()).all(|(a, b)| a.to_ascii_lowercase() == *b))
    } else {
        haystack.to_lowercase().contains(needle_lower)
    }
}

fn score_single_token(
    token_lower: &str,
    row: &MechanicalCatalogRow,
    card: Option<&CuratedCard>,
) -> u32 {
    let mut curated_best = 0u32;
    if let Some(c) = card {
        if eq_ci(&c.canonical_name, token_lower) {
            curated_best = curated_best.max(1000);
        } else if contains_ci(&c.canonical_name, token_lower) {
            curated_best = curated_best.max(500);
        }
        for alias in &c.aliases {
            if eq_ci(alias, token_lower) {
                curated_best = curated_best.max(400);
            } else if contains_ci(alias, token_lower) {
                curated_best = curated_best.max(250);
            }
        }
        for tag in &c.tags {
            if eq_ci(tag, token_lower) {
                curated_best = curated_best.max(300);
            } else if contains_ci(tag, token_lower) {
                curated_best = curated_best.max(180);
            }
        }
        if contains_ci(&c.meaning, token_lower) {
            curated_best = curated_best.max(120);
        }
    }

    let mut mech_best = 0u32;
    for sym in &row.head_symbols {
        if eq_ci(sym, token_lower) {
            mech_best = mech_best.max(60);
        } else if contains_ci(sym, token_lower) {
            mech_best = mech_best.max(30);
        }
    }
    if contains_ci(&row.canonical_statement, token_lower) {
        mech_best = mech_best.max(20);
    }

    if curated_best > 0 {
        curated_best + u32::from(mech_best > 0) * 10
    } else {
        mech_best
    }
}

fn score_catalog_text_match(
    q: &PreparedTextQuery,
    row: &MechanicalCatalogRow,
    card: Option<&CuratedCard>,
) -> u32 {
    if q.tokens.len() == 1 {
        return score_single_token(&q.tokens[0], row, card);
    }
    let mut total = 0u32;
    for tok in &q.tokens {
        let s = score_single_token(tok, row, card);
        if s == 0 {
            return 0;
        }
        total = total.saturating_add(s);
    }
    if let Some(c) = card {
        if contains_ci(&c.canonical_name, &q.full_lower)
            || c.aliases.iter().any(|a| contains_ci(a, &q.full_lower))
            || contains_ci(&c.meaning, &q.full_lower)
        {
            total = total.saturating_add(200);
        }
    } else if contains_ci(&row.canonical_statement, &q.full_lower) {
        total = total.saturating_add(20);
    }
    total
}

fn load_mechanical_rows(catalog_dir: &Path) -> Result<Vec<MechanicalCatalogRow>, String> {
    let mech_path = catalog_dir.join("mechanical.jsonl");
    let raw = fs::read_to_string(&mech_path)
        .map_err(|e| format!("cannot read {}: {e}", mech_path.display()))?;
    parse_mechanical_jsonl(&raw)
}

/// Queries `<catalog_dir>/mechanical.jsonl` merged with `<catalog_dir>/curated/**/*.json`
/// at read time, returning deterministic ranked results.
pub fn query_catalog(
    catalog_dir: &Path,
    query: &CatalogQuery,
) -> Result<CatalogQueryReport, String> {
    let mech_rows = load_mechanical_rows(catalog_dir)?;
    let curated_map = load_curated_overlay_map(catalog_dir)?;
    let prepared_text = prepare_text_query(query.text.as_deref());

    let digest_alg = mech_rows
        .first()
        .map_or_else(|| DEFAULT_DIGEST_ALG.to_owned(), |r| r.digest_alg.clone());
    let total_mechanical = mech_rows.len();
    let mut total_curated = 0usize;
    let mut hits = Vec::new();

    for row in &mech_rows {
        let overlay = curated_map.get(&row.thm_hash);
        if overlay.is_some() {
            total_curated += 1;
        }

        if let Some(scope) = query.proof_scope {
            if row.proof_scope != scope {
                continue;
            }
        }
        if let Some(rel) = query.relationship {
            if CatalogRelationshipFilter::from_relationship(&row.relationship) != rel {
                continue;
            }
        }
        if let Some(max_ax) = query.max_axioms {
            if row.used_axioms.count_ones() > max_ax {
                continue;
            }
        }
        if let Some(min_reuse) = query.min_reuse {
            if row.reuse_count < min_reuse {
                continue;
            }
        }
        if let Some(ref head_sym) = query.head_symbol {
            if !row
                .head_symbols
                .iter()
                .any(|s| s.eq_ignore_ascii_case(head_sym))
            {
                continue;
            }
        }
        if let Some(status_filter) = query.status {
            if !status_filter.matches_card(overlay.map(|ov| &ov.card)) {
                continue;
            }
        }

        let score = if let Some(ref pq) = prepared_text {
            let s = score_catalog_text_match(pq, row, overlay.map(|ov| &ov.card));
            if s == 0 {
                continue;
            }
            s
        } else {
            0
        };

        hits.push(build_query_hit(row, overlay, score));
    }

    hits.sort_by(|a, b| {
        b.score
            .cmp(&a.score)
            .then_with(|| b.reuse_count.cmp(&a.reuse_count))
            .then_with(|| a.entry_id.cmp(&b.entry_id))
            .then_with(|| a.thm_hash.cmp(&b.thm_hash))
    });

    let total_matched = hits.len();
    if let Some(limit) = query.limit {
        hits.truncate(limit);
    }

    Ok(CatalogQueryReport {
        schema_version: CATALOG_SCHEMA_VERSION,
        digest_alg,
        total_mechanical,
        total_curated,
        total_matched,
        hits,
    })
}

fn select_unique_match(
    kind: &str,
    selector: &str,
    matches: Vec<(&MechanicalCatalogRow, Option<&CuratedOverlay>)>,
) -> Result<Option<CatalogQueryHit>, String> {
    if matches.is_empty() {
        return Ok(None);
    }
    if matches.len() == 1 {
        let (row, ov) = matches[0];
        return Ok(Some(build_query_hit(row, ov, 0)));
    }
    let active: Vec<(&MechanicalCatalogRow, Option<&CuratedOverlay>)> = matches
        .iter()
        .copied()
        .filter(|(_, ov)| ov.is_some_and(|o| o.card.is_active()))
        .collect();
    if active.len() == 1 {
        let (row, ov) = active[0];
        return Ok(Some(build_query_hit(row, ov, 0)));
    }
    let sample: Vec<String> = matches
        .iter()
        .take(5)
        .map(|(r, _)| to_hex(&r.thm_hash)[..16].to_owned())
        .collect();
    Err(format!(
        "ambiguous {kind} `{selector}` matches {} entries ({})",
        matches.len(),
        sample.join(", ")
    ))
}

/// Resolves a single catalog entry by exact `canonical_name`, alias, exact `thm_hash`,
/// or unique unambiguous `thm_hash` prefix.
pub fn show_catalog_entry(
    catalog_dir: &Path,
    name_or_hash: &str,
) -> Result<CatalogQueryHit, String> {
    let selector = name_or_hash.trim();
    if selector.is_empty() {
        return Err("empty catalog entry selector".to_owned());
    }

    let mech_rows = load_mechanical_rows(catalog_dir)?;
    let curated_map = load_curated_overlay_map(catalog_dir)?;

    let by_name: Vec<(&MechanicalCatalogRow, Option<&CuratedOverlay>)> = mech_rows
        .iter()
        .filter_map(|row| {
            let ov = curated_map.get(&row.thm_hash)?;
            (ov.card.canonical_name == selector).then_some((row, Some(ov)))
        })
        .collect();
    if let Some(hit) = select_unique_match("canonical_name", selector, by_name)? {
        return Ok(hit);
    }

    let by_alias: Vec<(&MechanicalCatalogRow, Option<&CuratedOverlay>)> = mech_rows
        .iter()
        .filter_map(|row| {
            let ov = curated_map.get(&row.thm_hash)?;
            ov.card
                .aliases
                .iter()
                .any(|a| a == selector)
                .then_some((row, Some(ov)))
        })
        .collect();
    if let Some(hit) = select_unique_match("alias", selector, by_alias)? {
        return Ok(hit);
    }

    let lower = selector.to_ascii_lowercase();
    if let Some(exact_hash) = from_hex(&lower) {
        if let Some(row) = mech_rows.iter().find(|r| r.thm_hash == exact_hash) {
            return Ok(build_query_hit(row, curated_map.get(&row.thm_hash), 0));
        }
    }

    if lower.bytes().all(|b| b.is_ascii_hexdigit()) {
        let mut prefix_matches: Vec<&MechanicalCatalogRow> = Vec::new();
        for row in &mech_rows {
            if to_hex(&row.thm_hash).starts_with(&lower) {
                prefix_matches.push(row);
            }
        }
        if prefix_matches.len() == 1 {
            let row = prefix_matches[0];
            return Ok(build_query_hit(row, curated_map.get(&row.thm_hash), 0));
        }
        if prefix_matches.len() > 1 {
            let sample: Vec<String> = prefix_matches
                .iter()
                .take(5)
                .map(|r| to_hex(&r.thm_hash)[..16].to_owned())
                .collect();
            return Err(format!(
                "ambiguous thm_hash prefix `{selector}` matches {} entries ({})",
                prefix_matches.len(),
                sample.join(", ")
            ));
        }
    }

    Err(format!(
        "catalog entry `{selector}` not found in {}",
        catalog_dir.display()
    ))
}
