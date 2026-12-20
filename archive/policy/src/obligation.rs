use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::fmt::Write as _;
use std::sync::OnceLock;

use holw_core::core::Core;
use holw_core::hol::{HolArena, HolError, TermId, TermKind, CONST_EVAL_WASM};
use holw_core::holb::hash_thm_concl;
use holw_core::relation::{AdmitEntry, Relationship, ScoreRecord, ALLOWED_FOUNDATIONAL_AXIOMS};
use holw_core::sha256::{from_hex, sha256, to_hex, Hash};
use holw_core::wasm::{parse_det_wasm, Val, VmOutcome};
use holw_sdk::{
    mk_and_rhs, mk_c_and, mk_c_imp, mk_c_true, mk_conj_list, mk_eval_eq_term, mk_imp_rhs,
    mk_le32_input, C_AND, C_IMP, C_TRUE,
};
use mini_rust_to_wasm::{
    checker_domain_formula, CheckerDomain, EqCheckerSpec, EquivObligation, RejectObligation,
};

use crate::cost_model::{decode_simd_v128_preview_ops, parse_trace_module};
use crate::risk_ledger::{verify_deductive_thm_isolation, RiskLedgerError};

pub const POLICY_VER_V1: u32 = 1;
pub const POLICY_VER_V2: u32 = 2;

/// Dedicated score split tagging theorems admitted under `ProofScope::ProbabilisticBound`
/// so deductive `RefThm` isolation catches contamination even prior to activation.
pub const PROBABILISTIC_THM_TAG_SPLIT: &str = "probabilistic_thm_tag";

pub const C_WRELA_OR: u32 = 0x2000_0001;
pub const C_SEATS_REF_SPEC: u32 = 0x2000_0010;
pub const C_SEATS_BITSET_SPEC: u32 = 0x2000_0011;
pub const C_SEATS_SPEC: u32 = 0x2000_0012;
pub const C_SEATS_MIGRATE_SPEC: u32 = 0x2000_0013;
pub const C_SEATS_MIGRATE_BACK_SPEC: u32 = 0x2000_0014;
pub const C_STORE_TRACE_SPEC: u32 = 0x2000_0020;
pub const C_UNIVERSE_TRACE_SPEC: u32 = 0x2000_0030;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum ProofScope {
    ConcreteWitness,
    FiniteDomain,
    UniversalFunction,
    ReachableStateInvariant,
    UniversalTraceRefinement,
    ProbabilisticBound { max_eps_neg_log2: u16 },
}

impl ProofScope {
    pub const ALL: [Self; 5] = [
        Self::ConcreteWitness,
        Self::FiniteDomain,
        Self::UniversalFunction,
        Self::ReachableStateInvariant,
        Self::UniversalTraceRefinement,
    ];

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::ConcreteWitness => "ConcreteWitness",
            Self::FiniteDomain => "FiniteDomain",
            Self::UniversalFunction => "UniversalFunction",
            Self::ReachableStateInvariant => "ReachableStateInvariant",
            Self::UniversalTraceRefinement => "UniversalTraceRefinement",
            Self::ProbabilisticBound { .. } => "ProbabilisticBound",
        }
    }

    pub fn parse(s: &str) -> Result<Self, String> {
        match s {
            "ConcreteWitness" | "concrete_witness" => Ok(Self::ConcreteWitness),
            "FiniteDomain" | "finite_domain" => Ok(Self::FiniteDomain),
            "UniversalFunction" | "universal_function" => Ok(Self::UniversalFunction),
            "ReachableStateInvariant" | "reachable_state_invariant" => {
                Ok(Self::ReachableStateInvariant)
            }
            "UniversalTraceRefinement" | "universal_trace_refinement" => {
                Ok(Self::UniversalTraceRefinement)
            }
            other => {
                let inner = other
                    .strip_prefix("ProbabilisticBound(")
                    .or_else(|| other.strip_prefix("probabilistic_bound("))
                    .and_then(|rest| rest.strip_suffix(')'));
                if let Some(bits_str) = inner {
                    let max_eps_neg_log2 = bits_str.parse::<u16>().map_err(|_| {
                        format!("invalid ProbabilisticBound exponent in `{other}`")
                    })?;
                    if max_eps_neg_log2 == 0 {
                        return Err(
                            "ProbabilisticBound max_eps_neg_log2 must be >= 1".to_owned(),
                        );
                    }
                    Ok(Self::ProbabilisticBound { max_eps_neg_log2 })
                } else {
                    Err(format!("unknown ProofScope `{other}`"))
                }
            }
        }
    }

    pub const fn is_trace_only(self) -> bool {
        matches!(self, Self::ConcreteWitness)
    }

    pub const fn is_probabilistic(self) -> bool {
        matches!(self, Self::ProbabilisticBound { .. })
    }

    pub const fn is_deductive(self) -> bool {
        !self.is_probabilistic()
    }

    pub const fn max_eps_neg_log2(self) -> Option<u16> {
        match self {
            Self::ProbabilisticBound { max_eps_neg_log2 } => Some(max_eps_neg_log2),
            _ => None,
        }
    }

    pub fn encode_digest_bytes(self, buf: &mut Vec<u8>) {
        match self {
            Self::ConcreteWitness => buf.push(0),
            Self::FiniteDomain => buf.push(1),
            Self::UniversalFunction => buf.push(2),
            Self::ReachableStateInvariant => buf.push(3),
            Self::UniversalTraceRefinement => buf.push(4),
            Self::ProbabilisticBound { max_eps_neg_log2 } => {
                buf.push(5);
                buf.extend_from_slice(&max_eps_neg_log2.to_le_bytes());
            }
        }
    }

    pub const fn satisfies(self, required: Self) -> bool {
        match (self, required) {
            (Self::ConcreteWitness, Self::ConcreteWitness)
            | (Self::FiniteDomain, Self::FiniteDomain)
            | (Self::UniversalFunction, Self::UniversalFunction)
            | (Self::ReachableStateInvariant, Self::ReachableStateInvariant)
            | (Self::UniversalTraceRefinement, Self::UniversalTraceRefinement) => true,
            (
                Self::ProbabilisticBound {
                    max_eps_neg_log2: actual,
                },
                Self::ProbabilisticBound {
                    max_eps_neg_log2: req,
                },
            ) => req >= 1 && actual >= req,
            _ => false,
        }
    }

    pub const fn summary(self) -> &'static str {
        match self {
            Self::ConcreteWitness => "single concrete execution or encoded trace witness (trace-only)",
            Self::FiniteDomain => "exhaustive coverage over a declared finite input domain",
            Self::UniversalFunction => "all-input functional equivalence over a typed word domain",
            Self::ReachableStateInvariant => "equivalence or safety over provably reachable states",
            Self::UniversalTraceRefinement => {
                "simulation and migration across arbitrary finite event traces"
            }
            Self::ProbabilisticBound { .. } => {
                "post-commit randomized verification with proved error bound eps <= 2^-k (isolated from eps=0)"
            }
        }
    }
}

impl fmt::Display for ProofScope {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ProbabilisticBound { max_eps_neg_log2 } => {
                write!(f, "ProbabilisticBound({max_eps_neg_log2})")
            }
            other => f.write_str(other.as_str()),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum WasmAbi {
    Narrow,
    Mem,
    Simd,
}

impl WasmAbi {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Narrow => "wasm.narrow",
            Self::Mem => "wasm.mem",
            Self::Simd => "wasm.simd",
        }
    }

    pub fn parse(s: &str) -> Result<Self, String> {
        match s {
            "wasm.narrow" | "narrow" => Ok(Self::Narrow),
            "wasm.mem" | "mem" => Ok(Self::Mem),
            "wasm.simd" | "simd" => Ok(Self::Simd),
            other => Err(format!("unknown WasmAbi `{other}`")),
        }
    }

    pub fn verify_module_bytes(self, wasm: &[u8]) -> Result<(), String> {
        parse_det_wasm(wasm).map_err(|e| format!("invalid DetWasm module: {e:?}"))?;
        let tm = parse_trace_module(wasm).map_err(|e| format!("invalid TraceModule: {e:?}"))?;
        let Some((_, arity)) = tm.entry_export_and_arity() else {
            return Err("module has no callable function export".to_owned());
        };
        let simd_ops = decode_simd_v128_preview_ops(wasm)
            .map_err(|e| format!("simd decode check failed: {e:?}"))?;
        match self {
            Self::Narrow => {
                if tm.has_memory() {
                    return Err("wasm.narrow module must not declare linear memory".to_owned());
                }
                if arity != 1 {
                    return Err(format!(
                        "wasm.narrow entry export expected arity 1, got {arity}"
                    ));
                }
                if !simd_ops.is_empty() {
                    return Err("wasm.narrow module must not use v128 SIMD instructions".to_owned());
                }
            }
            Self::Mem => {
                if !tm.has_memory() {
                    return Err("wasm.mem module must declare linear memory".to_owned());
                }
                if arity > 2 {
                    return Err(format!(
                        "wasm.mem entry export expected arity <= 2, got {arity}"
                    ));
                }
                if !simd_ops.is_empty() {
                    return Err("wasm.mem module must not use v128 SIMD instructions".to_owned());
                }
            }
            Self::Simd => {}
        }
        Ok(())
    }
}

impl fmt::Display for WasmAbi {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct FuelPolicy {
    pub fuel_cap: u64,
    pub require_nonzero: bool,
    pub require_resource_bound: bool,
}

impl FuelPolicy {
    pub const fn new(fuel_cap: u64, require_resource_bound: bool) -> Self {
        Self {
            fuel_cap,
            require_nonzero: true,
            require_resource_bound,
        }
    }

    pub fn check_fuel(&self, fuel: u64) -> Result<(), ObligationError> {
        if self.require_nonzero && fuel == 0 {
            return Err(ObligationError::FuelPolicyViolation(
                "fuel must be nonzero".to_owned(),
            ));
        }
        if fuel > self.fuel_cap {
            return Err(ObligationError::FuelPolicyViolation(format!(
                "fuel {fuel} exceeds fuel_cap {}",
                self.fuel_cap
            )));
        }
        Ok(())
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum ObservationRelation {
    SeatsStepAndMigration {
        step_cases: u32,
        migration_states: u32,
        ref_cases_digest: Hash,
        bitset_cases_digest: Hash,
    },
    EncodedTraceDigest {
        trace_len: usize,
        trace_digest: Hash,
        expected_digest: u32,
    },
    Prog2SoundnessDomain {
        accepted_cases: u32,
        rejected_cases: u32,
        domain_digest: Hash,
    },
    IoTableExact {
        case_count: u32,
        table_digest: Hash,
    },
    Custom {
        label: String,
        domain_digest: Hash,
    },
}

impl ObservationRelation {
    pub fn tag(&self) -> &'static str {
        match self {
            Self::SeatsStepAndMigration { .. } => "seats_step_and_migration",
            Self::EncodedTraceDigest { .. } => "encoded_trace_digest",
            Self::Prog2SoundnessDomain { .. } => "prog2_soundness_domain",
            Self::IoTableExact { .. } => "io_table_exact",
            Self::Custom { .. } => "custom",
        }
    }

    pub fn summary(&self) -> String {
        match self {
            Self::SeatsStepAndMigration {
                step_cases,
                migration_states,
                ref_cases_digest,
                bitset_cases_digest,
            } => format!(
                "{step_cases} step cases + {migration_states}x2 bidirectional migration states (ref={}, bitset={})",
                &to_hex(ref_cases_digest)[..12],
                &to_hex(bitset_cases_digest)[..12],
            ),
            Self::EncodedTraceDigest {
                trace_len,
                trace_digest,
                expected_digest,
            } => format!(
                "encoded trace ({trace_len}B, sha256={}) => digest=0x{expected_digest:08x}",
                &to_hex(trace_digest)[..12],
            ),
            Self::Prog2SoundnessDomain {
                accepted_cases,
                rejected_cases,
                domain_digest,
            } => format!(
                "Prog2 finite domain ({accepted_cases} accepted + {rejected_cases} rejected = {} cases, digest={})",
                accepted_cases.saturating_add(*rejected_cases),
                &to_hex(domain_digest)[..12],
            ),
            Self::IoTableExact {
                case_count,
                table_digest,
            } => format!(
                "exact I/O table ({case_count} cases, digest={})",
                &to_hex(table_digest)[..12],
            ),
            Self::Custom {
                label,
                domain_digest,
            } => format!("{label} (digest={})", &to_hex(domain_digest)[..12]),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MigrationObligation {
    pub forward_spec_const_id: u32,
    pub forward_spec_hash: Hash,
    pub forward_module_hash: Hash,
    pub forward_fuel: u64,
    pub forward_cases_digest: Hash,
    pub forward_case_count: u32,
    pub backward_spec_const_id: Option<u32>,
    pub backward_spec_hash: Option<Hash>,
    pub backward_module_hash: Option<Hash>,
    pub backward_fuel: Option<u64>,
    pub backward_cases_digest: Option<Hash>,
    pub backward_case_count: Option<u32>,
}

impl MigrationObligation {
    pub fn for_seats_bidirectional(
        forward_module_hash: Hash,
        forward_fuel: u64,
        forward_cases: &[(u32, u32)],
        backward_module_hash: Hash,
        backward_fuel: u64,
        backward_cases: &[(u32, u32)],
    ) -> Result<Self, ObligationError> {
        let forward_spec_hash =
            expected_io_table_spec_def_hash(C_SEATS_MIGRATE_SPEC, forward_cases)?;
        let backward_spec_hash =
            expected_io_table_spec_def_hash(C_SEATS_MIGRATE_BACK_SPEC, backward_cases)?;
        Ok(Self {
            forward_spec_const_id: C_SEATS_MIGRATE_SPEC,
            forward_spec_hash,
            forward_module_hash,
            forward_fuel,
            forward_cases_digest: hash_io_table_cases(forward_cases),
            forward_case_count: u32::try_from(forward_cases.len()).unwrap_or(u32::MAX),
            backward_spec_const_id: Some(C_SEATS_MIGRATE_BACK_SPEC),
            backward_spec_hash: Some(backward_spec_hash),
            backward_module_hash: Some(backward_module_hash),
            backward_fuel: Some(backward_fuel),
            backward_cases_digest: Some(hash_io_table_cases(backward_cases)),
            backward_case_count: Some(u32::try_from(backward_cases.len()).unwrap_or(u32::MAX)),
        })
    }

    pub fn expected_forward_thm_hash(&self) -> Result<Hash, ObligationError> {
        expected_named_spec_implements_thm_hash(
            self.forward_spec_const_id,
            self.forward_module_hash,
            self.forward_fuel,
        )
    }

    pub fn expected_backward_thm_hash(&self) -> Result<Option<Hash>, ObligationError> {
        match (
            self.backward_spec_const_id,
            self.backward_module_hash,
            self.backward_fuel,
        ) {
            (Some(cid), Some(mh), Some(fuel)) => Ok(Some(
                expected_named_spec_implements_thm_hash(cid, mh, fuel)?,
            )),
            (None, None, None) => Ok(None),
            _ => Err(ObligationError::MigrationMismatch(
                "incomplete backward migration specification".to_owned(),
            )),
        }
    }

    pub fn verify(
        &self,
        core: &Core,
        abi: WasmAbi,
        fuel_policy: &FuelPolicy,
    ) -> Result<(Hash, Option<Hash>), ObligationError> {
        let fwd_thm = verify_io_table_migration_dir(
            core,
            abi,
            fuel_policy,
            "forward",
            self.forward_spec_const_id,
            self.forward_spec_hash,
            self.forward_module_hash,
            self.forward_fuel,
            self.forward_case_count,
            self.forward_cases_digest,
        )?;
        let bwd_thm = match (
            self.backward_spec_const_id,
            self.backward_spec_hash,
            self.backward_module_hash,
            self.backward_fuel,
            self.backward_case_count,
            self.backward_cases_digest,
        ) {
            (Some(cid), Some(sh), Some(mh), Some(fuel), Some(count), Some(digest)) => Some(
                verify_io_table_migration_dir(
                    core,
                    abi,
                    fuel_policy,
                    "backward",
                    cid,
                    sh,
                    mh,
                    fuel,
                    count,
                    digest,
                )?,
            ),
            (None, None, None, None, None, None) => None,
            _ => {
                return Err(ObligationError::MigrationMismatch(
                    "incomplete backward migration fields".to_owned(),
                ));
            }
        };
        Ok((fwd_thm, bwd_thm))
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ObligationDomain {
    SeatsFinite128 {
        or_const_id: u32,
        or_def_hash: Hash,
        ref_spec_const_id: u32,
        ref_spec_hash: Hash,
        ref_cases_digest: Hash,
        bitset_spec_const_id: u32,
        bitset_spec_hash: Hash,
        bitset_cases_digest: Hash,
        step_cases: u32,
    },
    EncodedTrace {
        trace_len: usize,
        trace_digest: Hash,
        expected_digest: u32,
    },
    Prog2FiniteDomain {
        domain: CheckerDomain,
        domain_digest: Hash,
    },
    Prog2DigestSummary {
        accepted_cases: u32,
        rejected_cases: u32,
        domain_digest: Hash,
        expected_implements_thm_hash: Hash,
        expected_primary_thm_hash: Hash,
    },
    IoTable {
        case_count: u32,
        table_digest: Hash,
    },
    UniversalClaim {
        expected_concl_hash: Hash,
        domain_digest: Hash,
        description: String,
    },
    ProbabilisticClaim {
        max_eps_neg_log2: u16,
        soundness_thm_hash: Hash,
        target_bound_thm_hash: Hash,
        wasm_eval_thm_hash: Hash,
        checker_wasm_hash: Option<Hash>,
        challenge_digest: Hash,
        description: String,
    },
}

impl ObligationDomain {
    pub fn kind_tag(&self) -> &'static str {
        match self {
            Self::SeatsFinite128 { .. } => "seats_finite_128",
            Self::EncodedTrace { .. } => "encoded_trace",
            Self::Prog2FiniteDomain { .. } | Self::Prog2DigestSummary { .. } => {
                "prog2_finite_domain"
            }
            Self::IoTable { .. } => "io_table",
            Self::UniversalClaim { .. } => "universal_claim",
            Self::ProbabilisticClaim { .. } => "probabilistic_claim",
        }
    }

    pub fn case_count(&self) -> u32 {
        match self {
            Self::SeatsFinite128 { step_cases, .. } => *step_cases,
            Self::EncodedTrace { .. } => 1,
            Self::Prog2FiniteDomain { domain, .. } => {
                u32::try_from(domain.accepted.len().saturating_add(domain.rejected.len()))
                    .unwrap_or(u32::MAX)
            }
            Self::Prog2DigestSummary {
                accepted_cases,
                rejected_cases,
                ..
            } => accepted_cases.saturating_add(*rejected_cases),
            Self::IoTable { case_count, .. } => *case_count,
            Self::UniversalClaim { .. } => 0,
            Self::ProbabilisticClaim {
                max_eps_neg_log2, ..
            } => u32::from(*max_eps_neg_log2),
        }
    }

    pub fn digest(&self) -> Hash {
        match self {
            Self::SeatsFinite128 {
                ref_cases_digest,
                bitset_cases_digest,
                step_cases,
                ..
            } => {
                let mut buf = Vec::with_capacity(88);
                buf.extend_from_slice(b"wrela.domain.seats.v1");
                buf.extend_from_slice(&step_cases.to_le_bytes());
                buf.extend_from_slice(ref_cases_digest);
                buf.extend_from_slice(bitset_cases_digest);
                sha256(&buf)
            }
            Self::EncodedTrace { trace_digest, .. } => *trace_digest,
            Self::Prog2FiniteDomain { domain_digest, .. }
            | Self::Prog2DigestSummary { domain_digest, .. } => *domain_digest,
            Self::IoTable { table_digest, .. } => *table_digest,
            Self::UniversalClaim { domain_digest, .. } => *domain_digest,
            Self::ProbabilisticClaim {
                challenge_digest, ..
            } => *challenge_digest,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ObligationError {
    ScopeMismatch {
        offered: ProofScope,
        required: ProofScope,
    },
    UndeclaredTraceOnlyScope(String),
    AbiMismatch(String),
    FuelPolicyViolation(String),
    MissingModule(Hash),
    MissingTheorem {
        role: &'static str,
        expected: Hash,
    },
    ForbiddenAxioms {
        role: &'static str,
        bad_mask: u32,
    },
    OpenHypotheses(&'static str),
    SpecMismatch(String),
    DomainMismatch(String),
    ObservationMismatch(String),
    RelationshipMismatch(String),
    MissingMigration(String),
    MigrationMismatch(String),
    ConclusionHashMismatch {
        role: &'static str,
        expected: Hash,
        actual: Hash,
    },
    ProbabilisticContamination {
        deductive_thm: Hash,
        probabilistic_thm: Hash,
    },
    Hol(String),
    InvalidPersisted(String),
}

impl fmt::Display for ObligationError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ScopeMismatch { offered, required } => {
                write!(f, "proof scope mismatch: offered {offered}, required {required}")
            }
            Self::UndeclaredTraceOnlyScope(msg) => {
                write!(f, "undeclared trace-only scope: {msg}")
            }
            Self::AbiMismatch(msg) => write!(f, "ABI mismatch: {msg}"),
            Self::FuelPolicyViolation(msg) => write!(f, "fuel policy violation: {msg}"),
            Self::MissingModule(h) => write!(f, "missing wasm module {}", to_hex(h)),
            Self::MissingTheorem { role, expected } => {
                write!(f, "missing {role} theorem {}", to_hex(expected))
            }
            Self::ForbiddenAxioms { role, bad_mask } => {
                write!(f, "{role} theorem uses forbidden axioms 0x{bad_mask:x}")
            }
            Self::OpenHypotheses(role) => write!(f, "{role} theorem has open hypotheses"),
            Self::SpecMismatch(msg) => write!(f, "spec mismatch: {msg}"),
            Self::DomainMismatch(msg) => write!(f, "domain mismatch: {msg}"),
            Self::ObservationMismatch(msg) => write!(f, "observation mismatch: {msg}"),
            Self::RelationshipMismatch(msg) => write!(f, "relationship mismatch: {msg}"),
            Self::MissingMigration(msg) => write!(f, "missing migration proof: {msg}"),
            Self::MigrationMismatch(msg) => write!(f, "migration mismatch: {msg}"),
            Self::ConclusionHashMismatch {
                role,
                expected,
                actual,
            } => write!(
                f,
                "{role} conclusion hash mismatch: expected {}, actual {}",
                to_hex(expected),
                to_hex(actual)
            ),
            Self::ProbabilisticContamination {
                deductive_thm,
                probabilistic_thm,
            } => write!(
                f,
                "deductive theorem {} transitively cites ProbabilisticBound theorem {}",
                to_hex(deductive_thm),
                to_hex(probabilistic_thm)
            ),
            Self::Hol(msg) => write!(f, "HOL reconstruction error: {msg}"),
            Self::InvalidPersisted(msg) => write!(f, "invalid persisted obligation: {msg}"),
        }
    }
}

impl std::error::Error for ObligationError {}

impl From<HolError> for ObligationError {
    fn from(e: HolError) -> Self {
        Self::Hol(format!("{e:?}"))
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifiedObligation {
    pub contract_id: String,
    pub scope: ProofScope,
    pub abi: WasmAbi,
    pub spec_const_id: u32,
    pub spec_hash: Hash,
    pub primary_thm_hash: Hash,
    pub implements_thm_hash: Hash,
    pub migration_thm_hash: Option<Hash>,
    pub migration_back_thm_hash: Option<Hash>,
    pub observation_summary: String,
    pub fuel_cap: u64,
    pub candidate_fuel: u64,
    pub summary: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Obligation {
    pub contract_id: String,
    pub scope: ProofScope,
    pub trace_only_declared: bool,
    pub abi: WasmAbi,
    pub spec_const_id: u32,
    pub spec_hash: Hash,
    pub spec_deps: Vec<Hash>,
    pub old_module_hash: Option<Hash>,
    pub old_fuel: Option<u64>,
    pub candidate_module_hash: Hash,
    pub candidate_fuel: u64,
    pub domain: ObligationDomain,
    pub observation: ObservationRelation,
    pub fuel_policy: FuelPolicy,
    pub migration_required: bool,
    pub migration: Option<MigrationObligation>,
}

pub type ContractObligation = Obligation;

pub struct SeatsObligationSpec<'a> {
    pub ref_cases: &'a [(u32, u32)],
    pub bitset_cases: &'a [(u32, u32)],
    pub old_module_hash: Option<Hash>,
    pub old_fuel: Option<u64>,
    pub candidate_module_hash: Hash,
    pub candidate_fuel: u64,
    pub fuel_cap: u64,
    pub migration_required: bool,
    pub migration: Option<MigrationObligation>,
}

pub struct EncodedTraceObligationSpec<'a> {
    pub contract_id: String,
    pub abi: WasmAbi,
    pub spec_const_id: u32,
    pub input_bytes: &'a [u8],
    pub expected_digest: u32,
    pub trace_only_declared: bool,
    pub old_module_hash: Option<Hash>,
    pub old_fuel: Option<u64>,
    pub candidate_module_hash: Hash,
    pub candidate_fuel: u64,
    pub fuel_cap: u64,
}

impl Obligation {
    pub fn for_seats(spec: SeatsObligationSpec<'_>) -> Result<Self, ObligationError> {
        if spec.ref_cases.len() != 128 || spec.bitset_cases.len() != 128 {
            return Err(ObligationError::DomainMismatch(format!(
                "Seats requires 128 reference and 128 bitset step cases, got ({}, {})",
                spec.ref_cases.len(),
                spec.bitset_cases.len()
            )));
        }
        let or_def_hash = expected_or_def_hash(C_WRELA_OR)?;
        let ref_spec_hash = expected_io_table_spec_def_hash(C_SEATS_REF_SPEC, spec.ref_cases)?;
        let bitset_spec_hash =
            expected_io_table_spec_def_hash(C_SEATS_BITSET_SPEC, spec.bitset_cases)?;
        let shared_spec_hash = expected_disjunctive_spec_def_hash(
            C_SEATS_SPEC,
            C_SEATS_REF_SPEC,
            C_SEATS_BITSET_SPEC,
            C_WRELA_OR,
        )?;
        let ref_cases_digest = hash_io_table_cases(spec.ref_cases);
        let bitset_cases_digest = hash_io_table_cases(spec.bitset_cases);
        let migration_states = spec
            .migration
            .as_ref()
            .map_or(0, |m| m.forward_case_count);

        Ok(Self {
            contract_id: "seats".to_owned(),
            scope: ProofScope::FiniteDomain,
            trace_only_declared: false,
            abi: WasmAbi::Narrow,
            spec_const_id: C_SEATS_SPEC,
            spec_hash: shared_spec_hash,
            spec_deps: vec![or_def_hash, ref_spec_hash, bitset_spec_hash],
            old_module_hash: spec.old_module_hash,
            old_fuel: spec.old_fuel,
            candidate_module_hash: spec.candidate_module_hash,
            candidate_fuel: spec.candidate_fuel,
            domain: ObligationDomain::SeatsFinite128 {
                or_const_id: C_WRELA_OR,
                or_def_hash,
                ref_spec_const_id: C_SEATS_REF_SPEC,
                ref_spec_hash,
                ref_cases_digest,
                bitset_spec_const_id: C_SEATS_BITSET_SPEC,
                bitset_spec_hash,
                bitset_cases_digest,
                step_cases: 128,
            },
            observation: ObservationRelation::SeatsStepAndMigration {
                step_cases: 128,
                migration_states,
                ref_cases_digest,
                bitset_cases_digest,
            },
            fuel_policy: FuelPolicy::new(spec.fuel_cap, true),
            migration_required: spec.migration_required,
            migration: spec.migration,
        })
    }

    pub fn for_encoded_trace(spec: EncodedTraceObligationSpec<'_>) -> Result<Self, ObligationError> {
        let spec_hash = expected_encoded_trace_spec_def_hash(
            spec.spec_const_id,
            spec.input_bytes,
            spec.expected_digest,
        )?;
        let trace_digest = sha256(spec.input_bytes);
        let trace_len = spec.input_bytes.len();
        Ok(Self {
            contract_id: spec.contract_id,
            scope: ProofScope::ConcreteWitness,
            trace_only_declared: spec.trace_only_declared,
            abi: spec.abi,
            spec_const_id: spec.spec_const_id,
            spec_hash,
            spec_deps: Vec::new(),
            old_module_hash: spec.old_module_hash,
            old_fuel: spec.old_fuel,
            candidate_module_hash: spec.candidate_module_hash,
            candidate_fuel: spec.candidate_fuel,
            domain: ObligationDomain::EncodedTrace {
                trace_len,
                trace_digest,
                expected_digest: spec.expected_digest,
            },
            observation: ObservationRelation::EncodedTraceDigest {
                trace_len,
                trace_digest,
                expected_digest: spec.expected_digest,
            },
            fuel_policy: FuelPolicy::new(spec.fuel_cap, true),
            migration_required: false,
            migration: None,
        })
    }

    pub fn for_prog2_checker(
        spec: &EqCheckerSpec,
        domain: CheckerDomain,
        old_checker_hash: Option<Hash>,
        candidate_checker_hash: Hash,
        fuel: u64,
    ) -> Result<Self, ObligationError> {
        if domain.accepted.is_empty() {
            return Err(ObligationError::DomainMismatch(
                "Prog2 checker domain has zero accepted cases".to_owned(),
            ));
        }
        if domain.accepted.len().saturating_add(domain.rejected.len()) < 2 {
            return Err(ObligationError::DomainMismatch(
                "Prog2 FiniteDomain requires at least 2 cases (singleton witness rejected)"
                    .to_owned(),
            ));
        }
        let domain_digest = hash_checker_domain(&domain);
        let accepted_cases = u32::try_from(domain.accepted.len()).unwrap_or(u32::MAX);
        let rejected_cases = u32::try_from(domain.rejected.len()).unwrap_or(u32::MAX);
        Ok(Self {
            contract_id: "prog2".to_owned(),
            scope: ProofScope::FiniteDomain,
            trace_only_declared: false,
            abi: WasmAbi::Narrow,
            spec_const_id: spec.spec_const_id,
            spec_hash: spec.spec_thm_hash,
            spec_deps: vec![spec.fold_thm_hash],
            old_module_hash: old_checker_hash,
            old_fuel: old_checker_hash.map(|_| fuel),
            candidate_module_hash: candidate_checker_hash,
            candidate_fuel: fuel,
            domain: ObligationDomain::Prog2FiniteDomain {
                domain,
                domain_digest,
            },
            observation: ObservationRelation::Prog2SoundnessDomain {
                accepted_cases,
                rejected_cases,
                domain_digest,
            },
            fuel_policy: FuelPolicy::new(fuel, true),
            migration_required: false,
            migration: None,
        })
    }

    #[allow(clippy::too_many_arguments)]
    pub fn for_io_table(
        contract_id: String,
        abi: WasmAbi,
        spec_const_id: u32,
        cases: &[(u32, u32)],
        old_module_hash: Option<Hash>,
        old_fuel: Option<u64>,
        candidate_module_hash: Hash,
        candidate_fuel: u64,
        fuel_cap: u64,
    ) -> Result<Self, ObligationError> {
        if cases.len() < 2 {
            return Err(ObligationError::DomainMismatch(format!(
                "FiniteDomain I/O table requires at least 2 cases, got {}",
                cases.len()
            )));
        }
        let spec_hash = expected_io_table_spec_def_hash(spec_const_id, cases)?;
        let table_digest = hash_io_table_cases(cases);
        let case_count = u32::try_from(cases.len()).unwrap_or(u32::MAX);
        Ok(Self {
            contract_id,
            scope: ProofScope::FiniteDomain,
            trace_only_declared: false,
            abi,
            spec_const_id,
            spec_hash,
            spec_deps: Vec::new(),
            old_module_hash,
            old_fuel,
            candidate_module_hash,
            candidate_fuel,
            domain: ObligationDomain::IoTable {
                case_count,
                table_digest,
            },
            observation: ObservationRelation::IoTableExact {
                case_count,
                table_digest,
            },
            fuel_policy: FuelPolicy::new(fuel_cap, false),
            migration_required: false,
            migration: None,
        })
    }

    #[allow(clippy::too_many_arguments)]
    pub fn for_universal_claim(
        contract_id: String,
        scope: ProofScope,
        abi: WasmAbi,
        spec_const_id: u32,
        spec_hash: Hash,
        candidate_module_hash: Hash,
        candidate_fuel: u64,
        fuel_cap: u64,
        expected_concl_hash: Hash,
        description: String,
    ) -> Result<Self, ObligationError> {
        if matches!(
            scope,
            ProofScope::ConcreteWitness
                | ProofScope::FiniteDomain
                | ProofScope::ProbabilisticBound { .. }
        ) {
            return Err(ObligationError::ScopeMismatch {
                offered: scope,
                required: ProofScope::UniversalFunction,
            });
        }
        let domain_digest = sha256(description.as_bytes());
        Ok(Self {
            contract_id,
            scope,
            trace_only_declared: false,
            abi,
            spec_const_id,
            spec_hash,
            spec_deps: Vec::new(),
            old_module_hash: None,
            old_fuel: None,
            candidate_module_hash,
            candidate_fuel,
            domain: ObligationDomain::UniversalClaim {
                expected_concl_hash,
                domain_digest,
                description: description.clone(),
            },
            observation: ObservationRelation::Custom {
                label: description,
                domain_digest,
            },
            fuel_policy: FuelPolicy::new(fuel_cap, false),
            migration_required: false,
            migration: None,
        })
    }

    #[allow(clippy::too_many_arguments)]
    pub fn for_probabilistic_bound(
        contract_id: String,
        max_eps_neg_log2: u16,
        abi: WasmAbi,
        candidate_module_hash: Hash,
        candidate_fuel: u64,
        fuel_cap: u64,
        soundness_thm_hash: Hash,
        target_bound_thm_hash: Hash,
        wasm_eval_thm_hash: Hash,
        checker_wasm_hash: Hash,
        challenge_digest: Hash,
        description: String,
    ) -> Result<Self, ObligationError> {
        if max_eps_neg_log2 == 0 {
            return Err(ObligationError::ScopeMismatch {
                offered: ProofScope::ProbabilisticBound { max_eps_neg_log2 },
                required: ProofScope::ProbabilisticBound {
                    max_eps_neg_log2: 1,
                },
            });
        }
        Ok(Self {
            contract_id,
            scope: ProofScope::ProbabilisticBound { max_eps_neg_log2 },
            trace_only_declared: false,
            abi,
            spec_const_id: 0,
            spec_hash: soundness_thm_hash,
            spec_deps: vec![target_bound_thm_hash],
            old_module_hash: None,
            old_fuel: None,
            candidate_module_hash,
            candidate_fuel,
            domain: ObligationDomain::ProbabilisticClaim {
                max_eps_neg_log2,
                soundness_thm_hash,
                target_bound_thm_hash,
                wasm_eval_thm_hash,
                checker_wasm_hash: Some(checker_wasm_hash),
                challenge_digest,
                description: description.clone(),
            },
            observation: ObservationRelation::Custom {
                label: description,
                domain_digest: challenge_digest,
            },
            fuel_policy: FuelPolicy::new(fuel_cap, false),
            migration_required: false,
            migration: None,
        })
    }

    pub fn is_upgrade(&self) -> bool {
        self.old_module_hash.is_some()
    }

    pub fn check_required_scope(&self, required: ProofScope) -> Result<(), ObligationError> {
        if !self.scope.satisfies(required) {
            return Err(ObligationError::ScopeMismatch {
                offered: self.scope,
                required,
            });
        }
        Ok(())
    }

    pub fn expected_implements_thm_hash(&self) -> Result<Hash, ObligationError> {
        match &self.domain {
            ObligationDomain::SeatsFinite128 { .. }
            | ObligationDomain::EncodedTrace { .. }
            | ObligationDomain::IoTable { .. } => expected_named_spec_implements_thm_hash(
                self.spec_const_id,
                self.candidate_module_hash,
                self.candidate_fuel,
            ),
            ObligationDomain::Prog2FiniteDomain { domain, .. } => {
                expected_prog2_sound_thm_hash(
                    self.spec_const_id,
                    self.candidate_module_hash,
                    domain,
                    self.candidate_fuel,
                )
            }
            ObligationDomain::Prog2DigestSummary {
                expected_implements_thm_hash,
                ..
            } => Ok(*expected_implements_thm_hash),
            ObligationDomain::UniversalClaim {
                expected_concl_hash,
                ..
            } => Ok(*expected_concl_hash),
            ObligationDomain::ProbabilisticClaim {
                target_bound_thm_hash,
                ..
            } => Ok(*target_bound_thm_hash),
        }
    }

    pub fn expected_primary_thm_hash(&self) -> Result<Hash, ObligationError> {
        match (self.old_module_hash, &self.domain) {
            (
                Some(old_m),
                ObligationDomain::SeatsFinite128 { .. }
                | ObligationDomain::EncodedTrace { .. }
                | ObligationDomain::IoTable { .. },
            ) => {
                let old_fuel = self.old_fuel.ok_or_else(|| {
                    ObligationError::FuelPolicyViolation("missing old_fuel for upgrade".to_owned())
                })?;
                expected_named_spec_refines_thm_hash(
                    self.spec_const_id,
                    old_m,
                    old_fuel,
                    self.candidate_module_hash,
                    self.candidate_fuel,
                )
            }
            (Some(old_m), ObligationDomain::Prog2FiniteDomain { domain, .. }) => {
                expected_prog2_refines_thm_hash(
                    self.spec_const_id,
                    old_m,
                    self.candidate_module_hash,
                    domain,
                    self.candidate_fuel,
                )
            }
            (
                Some(_),
                ObligationDomain::Prog2DigestSummary {
                    expected_primary_thm_hash,
                    ..
                },
            ) => Ok(*expected_primary_thm_hash),
            (
                _,
                ObligationDomain::ProbabilisticClaim {
                    wasm_eval_thm_hash, ..
                },
            ) => Ok(*wasm_eval_thm_hash),
            (None, _) => self.expected_implements_thm_hash(),
            (Some(_), ObligationDomain::UniversalClaim { expected_concl_hash, .. }) => {
                Ok(*expected_concl_hash)
            }
        }
    }

    pub fn expected_relationship(&self) -> Relationship {
        if matches!(self.domain, ObligationDomain::ProbabilisticClaim { .. }) {
            return Relationship::Theorem;
        }
        if let Some(old_m) = self.old_module_hash {
            Relationship::Refines {
                old_module_hash: old_m,
                new_module_hash: self.candidate_module_hash,
                spec_hash: self.spec_hash,
            }
        } else if matches!(
            self.domain,
            ObligationDomain::Prog2FiniteDomain { .. }
                | ObligationDomain::Prog2DigestSummary { .. }
        ) {
            Relationship::SoundChecker {
                checker_hash: self.candidate_module_hash,
                spec_hash: self.spec_hash,
            }
        } else {
            Relationship::Implements {
                spec_hash: self.spec_hash,
                module_hash: self.candidate_module_hash,
            }
        }
    }

    pub fn describe(&self) -> String {
        let mig_desc = match &self.migration {
            Some(m) if m.backward_module_hash.is_some() => format!(
                "bidirectional ({}+{} states)",
                m.forward_case_count,
                m.backward_case_count.unwrap_or(0)
            ),
            Some(m) => format!("unidirectional ({} states)", m.forward_case_count),
            None if self.migration_required => "required (missing)".to_owned(),
            None => "not_required".to_owned(),
        };
        format!(
            "contract={} scope={} trace_only_declared={} abi={} spec_const=0x{:08x} obs=[{}] fuel={}/{} migration={}",
            self.contract_id,
            self.scope,
            self.trace_only_declared,
            self.abi,
            self.spec_const_id,
            self.observation.summary(),
            self.candidate_fuel,
            self.fuel_policy.fuel_cap,
            mig_desc,
        )
    }

    pub fn to_persisted(&self) -> Result<PersistedObligation, ObligationError> {
        let expected_thm_hash = self.expected_primary_thm_hash()?;
        let expected_implements_thm_hash = self.expected_implements_thm_hash()?;
        let (
            obs_digest,
            trace_len,
            seats_ref_cases_digest,
            seats_bitset_cases_digest,
            prog2_accepted,
            prog2_rejected,
        ) = match &self.domain {
            ObligationDomain::SeatsFinite128 {
                ref_cases_digest,
                bitset_cases_digest,
                ..
            } => (
                0,
                0,
                Some(*ref_cases_digest),
                Some(*bitset_cases_digest),
                None,
                None,
            ),
            ObligationDomain::EncodedTrace {
                trace_len,
                expected_digest,
                ..
            } => (*expected_digest, *trace_len, None, None, None, None),
            ObligationDomain::Prog2FiniteDomain { domain, .. } => (
                0,
                0,
                None,
                None,
                Some(u32::try_from(domain.accepted.len()).unwrap_or(u32::MAX)),
                Some(u32::try_from(domain.rejected.len()).unwrap_or(u32::MAX)),
            ),
            ObligationDomain::Prog2DigestSummary {
                accepted_cases,
                rejected_cases,
                ..
            } => (
                0,
                0,
                None,
                None,
                Some(*accepted_cases),
                Some(*rejected_cases),
            ),
            ObligationDomain::IoTable { .. }
            | ObligationDomain::UniversalClaim { .. }
            | ObligationDomain::ProbabilisticClaim { .. } => {
                (0, 0, None, None, None, None)
            }
        };

        let (
            mig_spec_const_id,
            mig_spec_hash,
            mig_module_hash,
            mig_fuel,
            mig_cases,
            mig_cases_digest,
            expected_mig_thm_hash,
            mig_back_spec_const_id,
            mig_back_spec_hash,
            mig_back_module_hash,
            mig_back_fuel,
            mig_back_cases,
            mig_back_cases_digest,
            expected_mig_back_thm_hash,
        ) = if let Some(m) = &self.migration {
            (
                Some(m.forward_spec_const_id),
                Some(m.forward_spec_hash),
                Some(m.forward_module_hash),
                Some(m.forward_fuel),
                Some(m.forward_case_count),
                Some(m.forward_cases_digest),
                Some(m.expected_forward_thm_hash()?),
                m.backward_spec_const_id,
                m.backward_spec_hash,
                m.backward_module_hash,
                m.backward_fuel,
                m.backward_case_count,
                m.backward_cases_digest,
                m.expected_backward_thm_hash()?,
            )
        } else {
            (
                None, None, None, None, None, None, None, None, None, None, None, None, None, None,
            )
        };

        Ok(PersistedObligation {
            contract_id: sanitize_field(&self.contract_id),
            scope: self.scope,
            trace_only_declared: self.trace_only_declared,
            abi: self.abi,
            spec_const_id: self.spec_const_id,
            spec_hash: self.spec_hash,
            spec_deps: self.spec_deps.clone(),
            domain_kind: self.domain.kind_tag().to_owned(),
            domain_cases: self.domain.case_count(),
            domain_digest: self.domain.digest(),
            obs_relation: self.observation.tag().to_owned(),
            obs_digest,
            trace_len,
            fuel_cap: self.fuel_policy.fuel_cap,
            old_fuel: self.old_fuel.unwrap_or(0),
            new_fuel: self.candidate_fuel,
            require_resource_bound: self.fuel_policy.require_resource_bound,
            expected_thm_hash,
            expected_implements_thm_hash,
            migration_required: self.migration_required,
            mig_spec_const_id,
            mig_spec_hash,
            mig_module_hash,
            mig_fuel,
            mig_cases,
            mig_cases_digest,
            expected_mig_thm_hash,
            mig_back_spec_const_id,
            mig_back_spec_hash,
            mig_back_module_hash,
            mig_back_fuel,
            mig_back_cases,
            mig_back_cases_digest,
            expected_mig_back_thm_hash,
            seats_ref_cases_digest,
            seats_bitset_cases_digest,
            prog2_accepted,
            prog2_rejected,
        })
    }

    pub fn digest(&self) -> Result<Hash, ObligationError> {
        let persisted = self.to_persisted()?;
        Ok(persisted.digest(self.old_module_hash, self.candidate_module_hash))
    }

    pub fn verify_pre_admit(&self, core: &Core) -> Result<(Option<Hash>, Option<Hash>), ObligationError> {
        self.check_scope_policy()?;
        verify_prelude_connectives(core)?;

        self.fuel_policy.check_fuel(self.candidate_fuel)?;
        if let Some(old_f) = self.old_fuel {
            self.fuel_policy.check_fuel(old_f)?;
        }

        verify_module_abi(core, self.candidate_module_hash, self.abi)?;
        if let Some(old_m) = self.old_module_hash {
            verify_module_abi(core, old_m, self.abi)?;
        }

        self.verify_spec_and_domain(core)?;
        self.verify_implements_clause(core)?;

        if self.fuel_policy.require_resource_bound {
            verify_resource_bound(core, self.candidate_module_hash, self.fuel_policy.fuel_cap)?;
        }

        let mig_hashes = match (self.migration_required, &self.migration) {
            (true, None) => {
                return Err(ObligationError::MissingMigration(format!(
                    "contract `{}` requires verified migration proof",
                    self.contract_id
                )));
            }
            (_, Some(mig)) => {
                let (fwd, bwd) = mig.verify(core, self.abi, &self.fuel_policy)?;
                (Some(fwd), bwd)
            }
            (false, None) => (None, None),
        };

        Ok(mig_hashes)
    }

    pub fn verify(&self, core: &Core) -> Result<VerifiedObligation, ObligationError> {
        let prob_thms = if self.scope.is_deductive() {
            collect_probabilistic_thm_hashes_from_core(core)
        } else {
            BTreeSet::new()
        };
        self.verify_with_probabilistic_theorems(core, &prob_thms)
    }

    /// Full obligation verification enforcing deductive `RefThm` chain isolation against
    /// `probabilistic_thms`: if `self.scope.is_deductive()`, rejects if ANY theorem in
    /// this obligation (spec, deps, implements, refines, or migration) directly or
    /// transitively cites a `ProbabilisticBound` theorem!
    pub fn verify_with_probabilistic_theorems(
        &self,
        core: &Core,
        probabilistic_thms: &BTreeSet<Hash>,
    ) -> Result<VerifiedObligation, ObligationError> {
        let (mig_thm, mig_back_thm) = self.verify_pre_admit(core)?;
        let implements_thm_hash = self.expected_implements_thm_hash()?;
        let primary_thm_hash = self.expected_primary_thm_hash()?;

        if let Some(old_m) = self.old_module_hash {
            let expected_rel = Relationship::Refines {
                old_module_hash: old_m,
                new_module_hash: self.candidate_module_hash,
                spec_hash: self.spec_hash,
            };
            let entry = find_exact_entry(core, primary_thm_hash, &expected_rel, "refines")?;
            verify_entry_foundational_and_closed(core, entry, "refines")?;
            if !entry.used_thms.contains(&self.spec_hash) {
                return Err(ObligationError::SpecMismatch(format!(
                    "refines theorem {} does not cite spec {}",
                    to_hex(&primary_thm_hash),
                    to_hex(&self.spec_hash)
                )));
            }
            if !entry.used_modules.contains(&old_m)
                || !entry.used_modules.contains(&self.candidate_module_hash)
            {
                return Err(ObligationError::RelationshipMismatch(
                    "refines theorem used_modules missing old or new module hash".to_owned(),
                ));
            }
            if let ObligationDomain::Prog2DigestSummary {
                accepted_cases,
                rejected_cases,
                domain_digest,
                ..
            } = &self.domain
            {
                let thm = core.kernel().get_thm(&primary_thm_hash).ok_or(
                    ObligationError::MissingTheorem {
                        role: "refines",
                        expected: primary_thm_hash,
                    },
                )?;
                let (p_old, p_new) = dest_c_and(core.kernel().arena(), thm.concl).ok_or_else(
                    || {
                        ObligationError::DomainMismatch(
                            "Prog2 Refines conclusion is not a conjunction".to_owned(),
                        )
                    },
                )?;
                let old_dom = inspect_prog2_domain_formula(
                    core.kernel().arena(),
                    p_old,
                    self.spec_const_id,
                    old_m,
                    self.old_fuel.unwrap_or(self.candidate_fuel),
                )?;
                let new_dom = inspect_prog2_domain_formula(
                    core.kernel().arena(),
                    p_new,
                    self.spec_const_id,
                    self.candidate_module_hash,
                    self.candidate_fuel,
                )?;
                check_prog2_domain_counts_and_digest(
                    &old_dom,
                    *accepted_cases,
                    *rejected_cases,
                    *domain_digest,
                )?;
                check_prog2_domain_counts_and_digest(
                    &new_dom,
                    *accepted_cases,
                    *rejected_cases,
                    *domain_digest,
                )?;
                let reconstructed = expected_prog2_refines_thm_hash(
                    self.spec_const_id,
                    old_m,
                    self.candidate_module_hash,
                    &new_dom,
                    self.candidate_fuel,
                )?;
                if reconstructed != primary_thm_hash {
                    return Err(ObligationError::ConclusionHashMismatch {
                        role: "refines",
                        expected: reconstructed,
                        actual: primary_thm_hash,
                    });
                }
            }
        }

        // PR-36 Deductive RefThm chain isolation: NO deductive (eps = 0) obligation may
        // directly or transitively cite ANY ProbabilisticBound theorem!
        if self.scope.is_deductive() && !probabilistic_thms.is_empty() {
            let mut roots = vec![self.spec_hash, implements_thm_hash, primary_thm_hash];
            roots.extend_from_slice(&self.spec_deps);
            if let Some(m) = mig_thm {
                roots.push(m);
            }
            if let Some(mb) = mig_back_thm {
                roots.push(mb);
            }
            for root in roots {
                verify_deductive_thm_isolation(core, root, probabilistic_thms).map_err(|e| {
                    match e {
                        RiskLedgerError::DeductiveContamination {
                            deductive_thm,
                            probabilistic_thm,
                        } => ObligationError::ProbabilisticContamination {
                            deductive_thm,
                            probabilistic_thm,
                        },
                        other => ObligationError::RelationshipMismatch(other.to_string()),
                    }
                })?;
            }
        }

        Ok(VerifiedObligation {
            contract_id: self.contract_id.clone(),
            scope: self.scope,
            abi: self.abi,
            spec_const_id: self.spec_const_id,
            spec_hash: self.spec_hash,
            primary_thm_hash,
            implements_thm_hash,
            migration_thm_hash: mig_thm,
            migration_back_thm_hash: mig_back_thm,
            observation_summary: self.observation.summary(),
            fuel_cap: self.fuel_policy.fuel_cap,
            candidate_fuel: self.candidate_fuel,
            summary: self.describe(),
        })
    }

    fn check_scope_policy(&self) -> Result<(), ObligationError> {
        match &self.domain {
            ObligationDomain::EncodedTrace { .. } => {
                if self.scope != ProofScope::ConcreteWitness {
                    return Err(ObligationError::ScopeMismatch {
                        offered: ProofScope::ConcreteWitness,
                        required: self.scope,
                    });
                }
                if !self.trace_only_declared {
                    return Err(ObligationError::UndeclaredTraceOnlyScope(format!(
                        "contract `{}` uses an encoded trace without explicit ConcreteWitness declaration",
                        self.contract_id
                    )));
                }
            }
            ObligationDomain::SeatsFinite128 { .. }
            | ObligationDomain::Prog2FiniteDomain { .. }
            | ObligationDomain::Prog2DigestSummary { .. }
            | ObligationDomain::IoTable { .. } => {
                if self.scope != ProofScope::FiniteDomain {
                    return Err(ObligationError::ScopeMismatch {
                        offered: ProofScope::FiniteDomain,
                        required: self.scope,
                    });
                }
            }
            ObligationDomain::UniversalClaim { .. } => {
                if matches!(
                    self.scope,
                    ProofScope::ConcreteWitness
                        | ProofScope::FiniteDomain
                        | ProofScope::ProbabilisticBound { .. }
                ) {
                    return Err(ObligationError::ScopeMismatch {
                        offered: self.scope,
                        required: ProofScope::UniversalFunction,
                    });
                }
            }
            ObligationDomain::ProbabilisticClaim {
                max_eps_neg_log2, ..
            } => {
                if *max_eps_neg_log2 == 0 {
                    return Err(ObligationError::ScopeMismatch {
                        offered: self.scope,
                        required: ProofScope::ProbabilisticBound {
                            max_eps_neg_log2: 1,
                        },
                    });
                }
                if self.scope
                    != (ProofScope::ProbabilisticBound {
                        max_eps_neg_log2: *max_eps_neg_log2,
                    })
                {
                    return Err(ObligationError::ScopeMismatch {
                        offered: self.scope,
                        required: ProofScope::ProbabilisticBound {
                            max_eps_neg_log2: *max_eps_neg_log2,
                        },
                    });
                }
            }
        }
        if self.scope.is_trace_only() && !self.trace_only_declared {
            return Err(ObligationError::UndeclaredTraceOnlyScope(format!(
                "contract `{}` did not explicitly declare trace-only ConcreteWitness scope",
                self.contract_id
            )));
        }
        Ok(())
    }

    fn verify_spec_and_domain(&self, core: &Core) -> Result<(), ObligationError> {
        let spec_entry = core.by_thm(&self.spec_hash).ok_or(ObligationError::MissingTheorem {
            role: "spec",
            expected: self.spec_hash,
        })?;
        verify_entry_foundational_and_closed(core, spec_entry, "spec")?;
        for &dep in &self.spec_deps {
            let dep_entry = core.by_thm(&dep).ok_or(ObligationError::MissingTheorem {
                role: "spec_dep",
                expected: dep,
            })?;
            verify_entry_foundational_and_closed(core, dep_entry, "spec_dep")?;
        }

        let arena = core.kernel().arena();
        match &self.domain {
            ObligationDomain::SeatsFinite128 {
                or_const_id,
                or_def_hash,
                ref_spec_const_id,
                ref_spec_hash,
                ref_cases_digest,
                bitset_spec_const_id,
                bitset_spec_hash,
                bitset_cases_digest,
                step_cases,
            } => {
                if *step_cases != 128 {
                    return Err(ObligationError::DomainMismatch(format!(
                        "Seats finite domain requires 128 step cases, got {step_cases}"
                    )));
                }
                let expected_or = expected_or_def_hash(*or_const_id)?;
                if expected_or != *or_def_hash {
                    return Err(ObligationError::SpecMismatch(
                        "Seats OR definition hash mismatch".to_owned(),
                    ));
                }
                if core.by_thm(&expected_or).is_none() {
                    return Err(ObligationError::MissingTheorem {
                        role: "seats_or_def",
                        expected: expected_or,
                    });
                }
                verify_io_table_spec_in_core(
                    core,
                    *ref_spec_const_id,
                    *ref_spec_hash,
                    *step_cases,
                    *ref_cases_digest,
                )?;
                verify_io_table_spec_in_core(
                    core,
                    *bitset_spec_const_id,
                    *bitset_spec_hash,
                    *step_cases,
                    *bitset_cases_digest,
                )?;
                let expected_shared = expected_disjunctive_spec_def_hash(
                    self.spec_const_id,
                    *ref_spec_const_id,
                    *bitset_spec_const_id,
                    *or_const_id,
                )?;
                if expected_shared != self.spec_hash {
                    return Err(ObligationError::SpecMismatch(
                        "Seats shared spec definition hash mismatch".to_owned(),
                    ));
                }
            }
            ObligationDomain::EncodedTrace {
                trace_len,
                trace_digest,
                expected_digest,
            } => {
                let thm = core.kernel().get_thm(&self.spec_hash).ok_or(
                    ObligationError::MissingTheorem {
                        role: "encoded_trace_spec",
                        expected: self.spec_hash,
                    },
                )?;
                let (cid, actual_bytes, actual_digest) =
                    inspect_encoded_trace_spec_thm(arena, thm.concl)?;
                if cid != self.spec_const_id {
                    return Err(ObligationError::SpecMismatch(format!(
                        "encoded trace spec const_id 0x{cid:08x} != expected 0x{:08x}",
                        self.spec_const_id
                    )));
                }
                if actual_bytes.len() != *trace_len || sha256(&actual_bytes) != *trace_digest {
                    return Err(ObligationError::DomainMismatch(format!(
                        "encoded trace bytes mismatch: len {} (expected {trace_len}), sha256 {} (expected {})",
                        actual_bytes.len(),
                        to_hex(&sha256(&actual_bytes)),
                        to_hex(trace_digest),
                    )));
                }
                if actual_digest != *expected_digest {
                    return Err(ObligationError::ObservationMismatch(format!(
                        "encoded trace digest 0x{actual_digest:08x} != expected 0x{expected_digest:08x}"
                    )));
                }
                let reconstructed =
                    expected_encoded_trace_spec_def_hash(cid, &actual_bytes, actual_digest)?;
                if reconstructed != self.spec_hash {
                    return Err(ObligationError::ConclusionHashMismatch {
                        role: "encoded_trace_spec",
                        expected: reconstructed,
                        actual: self.spec_hash,
                    });
                }
            }
            ObligationDomain::IoTable {
                case_count,
                table_digest,
            } => {
                if *case_count < 2 {
                    return Err(ObligationError::DomainMismatch(format!(
                        "FiniteDomain I/O table requires >= 2 cases, got {case_count}"
                    )));
                }
                verify_io_table_spec_in_core(
                    core,
                    self.spec_const_id,
                    self.spec_hash,
                    *case_count,
                    *table_digest,
                )?;
            }
            ObligationDomain::Prog2FiniteDomain { .. }
            | ObligationDomain::Prog2DigestSummary { .. }
            | ObligationDomain::UniversalClaim { .. } => {}
            ObligationDomain::ProbabilisticClaim {
                max_eps_neg_log2,
                soundness_thm_hash,
                target_bound_thm_hash,
                wasm_eval_thm_hash,
                checker_wasm_hash,
                challenge_digest,
                ..
            } => {
                let ProofScope::ProbabilisticBound {
                    max_eps_neg_log2: scope_eps_neg_log2,
                } = self.scope
                else {
                    return Err(ObligationError::ScopeMismatch {
                        offered: self.scope,
                        required: ProofScope::ProbabilisticBound {
                            max_eps_neg_log2: *max_eps_neg_log2,
                        },
                    });
                };
                if scope_eps_neg_log2 != *max_eps_neg_log2 {
                    return Err(ObligationError::ScopeMismatch {
                        offered: self.scope,
                        required: ProofScope::ProbabilisticBound {
                            max_eps_neg_log2: *max_eps_neg_log2,
                        },
                    });
                }
                if *soundness_thm_hash != self.spec_hash {
                    return Err(ObligationError::SpecMismatch(
                        "ProbabilisticClaim soundness_thm_hash != spec_hash".to_owned(),
                    ));
                }
                for (role, h) in [
                    ("prob_target_bound", *target_bound_thm_hash),
                    ("prob_wasm_eval", *wasm_eval_thm_hash),
                ] {
                    let entry = core.by_thm(&h).ok_or(ObligationError::MissingTheorem {
                        role,
                        expected: h,
                    })?;
                    verify_entry_foundational_and_closed(core, entry, role)?;
                }
                let (actual_checker, _, _) =
                    crate::risk_ledger::inspect_wasm_eval_accept_thm(core, *wasm_eval_thm_hash)
                        .map_err(|e| ObligationError::RelationshipMismatch(e.to_string()))?;
                if let Some(expected_checker) = checker_wasm_hash {
                    if actual_checker != *expected_checker {
                        return Err(ObligationError::RelationshipMismatch(format!(
                            "probabilistic wasm_eval checker {} != expected {}",
                            to_hex(&actual_checker),
                            to_hex(expected_checker)
                        )));
                    }
                }
                if core.get_wasm(&actual_checker).is_err() {
                    return Err(ObligationError::MissingModule(actual_checker));
                }
                crate::risk_ledger::verify_probabilistic_claim_binding(
                    core,
                    actual_checker,
                    *soundness_thm_hash,
                    *target_bound_thm_hash,
                    *wasm_eval_thm_hash,
                    challenge_digest,
                    scope_eps_neg_log2,
                )
                .map_err(|e| ObligationError::SpecMismatch(e.to_string()))?;
            }
        }
        Ok(())
    }

    fn verify_implements_clause(&self, core: &Core) -> Result<(), ObligationError> {
        if matches!(self.domain, ObligationDomain::ProbabilisticClaim { .. }) {
            // Structural soundness, epsilon target bound, parameter equality, and WasmEval
            // challenge binding are verified by `verify_spec_and_domain` via
            // `risk_ledger::verify_probabilistic_claim_binding`.
            return Ok(());
        }
        let expected_impl = self.expected_implements_thm_hash()?;
        let expected_rel = match self.domain {
            ObligationDomain::Prog2FiniteDomain { .. }
            | ObligationDomain::Prog2DigestSummary { .. } => Relationship::SoundChecker {
                checker_hash: self.candidate_module_hash,
                spec_hash: self.spec_hash,
            },
            _ => Relationship::Implements {
                spec_hash: self.spec_hash,
                module_hash: self.candidate_module_hash,
            },
        };
        let entry = find_exact_entry(core, expected_impl, &expected_rel, "implements")?;
        verify_entry_foundational_and_closed(core, entry, "implements")?;
        if !entry.used_thms.contains(&self.spec_hash) {
            return Err(ObligationError::SpecMismatch(format!(
                "implements theorem {} does not depend on spec {}",
                to_hex(&expected_impl),
                to_hex(&self.spec_hash)
            )));
        }
        if !entry.used_modules.contains(&self.candidate_module_hash) {
            return Err(ObligationError::RelationshipMismatch(
                "implements theorem does not evaluate candidate module".to_owned(),
            ));
        }

        if let ObligationDomain::Prog2DigestSummary {
            accepted_cases,
            rejected_cases,
            domain_digest,
            ..
        } = &self.domain
        {
            let thm = core.kernel().get_thm(&expected_impl).ok_or(
                ObligationError::MissingTheorem {
                    role: "sound_checker",
                    expected: expected_impl,
                },
            )?;
            let recovered = inspect_prog2_domain_formula(
                core.kernel().arena(),
                thm.concl,
                self.spec_const_id,
                self.candidate_module_hash,
                self.candidate_fuel,
            )?;
            check_prog2_domain_counts_and_digest(
                &recovered,
                *accepted_cases,
                *rejected_cases,
                *domain_digest,
            )?;
            let reconstructed = expected_prog2_sound_thm_hash(
                self.spec_const_id,
                self.candidate_module_hash,
                &recovered,
                self.candidate_fuel,
            )?;
            if reconstructed != expected_impl {
                return Err(ObligationError::ConclusionHashMismatch {
                    role: "sound_checker",
                    expected: reconstructed,
                    actual: expected_impl,
                });
            }
        }

        if let Some(old_m) = self.old_module_hash {
            if let (
                Some(old_fuel),
                ObligationDomain::SeatsFinite128 { .. }
                | ObligationDomain::EncodedTrace { .. }
                | ObligationDomain::IoTable { .. },
            ) = (self.old_fuel, &self.domain)
            {
                let old_impl =
                    expected_named_spec_implements_thm_hash(self.spec_const_id, old_m, old_fuel)?;
                let old_rel = Relationship::Implements {
                    spec_hash: self.spec_hash,
                    module_hash: old_m,
                };
                let old_entry = find_exact_entry(core, old_impl, &old_rel, "old_implements")?;
                verify_entry_foundational_and_closed(core, old_entry, "old_implements")?;
            }
        }
        Ok(())
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PersistedObligation {
    pub contract_id: String,
    pub scope: ProofScope,
    pub trace_only_declared: bool,
    pub abi: WasmAbi,
    pub spec_const_id: u32,
    pub spec_hash: Hash,
    pub spec_deps: Vec<Hash>,
    pub domain_kind: String,
    pub domain_cases: u32,
    pub domain_digest: Hash,
    pub obs_relation: String,
    pub obs_digest: u32,
    pub trace_len: usize,
    pub fuel_cap: u64,
    pub old_fuel: u64,
    pub new_fuel: u64,
    pub require_resource_bound: bool,
    pub expected_thm_hash: Hash,
    pub expected_implements_thm_hash: Hash,
    pub migration_required: bool,
    pub mig_spec_const_id: Option<u32>,
    pub mig_spec_hash: Option<Hash>,
    pub mig_module_hash: Option<Hash>,
    pub mig_fuel: Option<u64>,
    pub mig_cases: Option<u32>,
    pub mig_cases_digest: Option<Hash>,
    pub expected_mig_thm_hash: Option<Hash>,
    pub mig_back_spec_const_id: Option<u32>,
    pub mig_back_spec_hash: Option<Hash>,
    pub mig_back_module_hash: Option<Hash>,
    pub mig_back_fuel: Option<u64>,
    pub mig_back_cases: Option<u32>,
    pub mig_back_cases_digest: Option<Hash>,
    pub expected_mig_back_thm_hash: Option<Hash>,
    pub seats_ref_cases_digest: Option<Hash>,
    pub seats_bitset_cases_digest: Option<Hash>,
    pub prog2_accepted: Option<u32>,
    pub prog2_rejected: Option<u32>,
}

impl PersistedObligation {
    pub fn digest(&self, old_module_hash: Option<Hash>, candidate_module_hash: Hash) -> Hash {
        let mut buf = Vec::with_capacity(512);
        buf.extend_from_slice(b"wrela.obligation.v2");
        push_len_bytes(&mut buf, self.contract_id.as_bytes());
        self.scope.encode_digest_bytes(&mut buf);
        buf.push(u8::from(self.trace_only_declared));
        buf.push(self.abi as u8);
        buf.extend_from_slice(&self.spec_const_id.to_le_bytes());
        buf.extend_from_slice(&self.spec_hash);
        buf.extend_from_slice(&(self.spec_deps.len() as u64).to_le_bytes());
        for d in &self.spec_deps {
            buf.extend_from_slice(d);
        }
        match old_module_hash {
            Some(h) => {
                buf.push(1);
                buf.extend_from_slice(&h);
            }
            None => buf.push(0),
        }
        buf.extend_from_slice(&candidate_module_hash);
        push_len_bytes(&mut buf, self.domain_kind.as_bytes());
        buf.extend_from_slice(&self.domain_cases.to_le_bytes());
        buf.extend_from_slice(&self.domain_digest);
        push_len_bytes(&mut buf, self.obs_relation.as_bytes());
        buf.extend_from_slice(&self.obs_digest.to_le_bytes());
        buf.extend_from_slice(&(self.trace_len as u64).to_le_bytes());
        buf.extend_from_slice(&self.fuel_cap.to_le_bytes());
        buf.extend_from_slice(&self.old_fuel.to_le_bytes());
        buf.extend_from_slice(&self.new_fuel.to_le_bytes());
        buf.push(u8::from(self.require_resource_bound));
        buf.extend_from_slice(&self.expected_thm_hash);
        buf.extend_from_slice(&self.expected_implements_thm_hash);
        buf.push(u8::from(self.migration_required));
        push_opt_u32(&mut buf, self.mig_spec_const_id);
        push_opt_hash(&mut buf, self.mig_spec_hash);
        push_opt_hash(&mut buf, self.mig_module_hash);
        push_opt_u64(&mut buf, self.mig_fuel);
        push_opt_u32(&mut buf, self.mig_cases);
        push_opt_hash(&mut buf, self.mig_cases_digest);
        push_opt_hash(&mut buf, self.expected_mig_thm_hash);
        push_opt_u32(&mut buf, self.mig_back_spec_const_id);
        push_opt_hash(&mut buf, self.mig_back_spec_hash);
        push_opt_hash(&mut buf, self.mig_back_module_hash);
        push_opt_u64(&mut buf, self.mig_back_fuel);
        push_opt_u32(&mut buf, self.mig_back_cases);
        push_opt_hash(&mut buf, self.mig_back_cases_digest);
        push_opt_hash(&mut buf, self.expected_mig_back_thm_hash);
        push_opt_hash(&mut buf, self.seats_ref_cases_digest);
        push_opt_hash(&mut buf, self.seats_bitset_cases_digest);
        push_opt_u32(&mut buf, self.prog2_accepted);
        push_opt_u32(&mut buf, self.prog2_rejected);
        sha256(&buf)
    }

    pub fn encode_fields(&self, out: &mut String) {
        let deps = if self.spec_deps.is_empty() {
            "none".to_owned()
        } else {
            self.spec_deps
                .iter()
                .map(to_hex)
                .collect::<Vec<_>>()
                .join(",")
        };
        let _ = write!(
            out,
            ";policy_ver={};contract_id={};scope={};trace_only={};abi={};spec_cid={};spec_hash={};spec_deps={};dom_kind={};dom_cases={};dom_digest={};obs_rel={};obs_digest={};trace_len={};fuel_cap={};old_fuel={};new_fuel={};req_rb={};exp_thm={};exp_impl={};mig_req={}",
            POLICY_VER_V2,
            sanitize_field(&self.contract_id),
            self.scope,
            u8::from(self.trace_only_declared),
            self.abi.as_str(),
            self.spec_const_id,
            to_hex(&self.spec_hash),
            deps,
            sanitize_field(&self.domain_kind),
            self.domain_cases,
            to_hex(&self.domain_digest),
            sanitize_field(&self.obs_relation),
            self.obs_digest,
            self.trace_len,
            self.fuel_cap,
            self.old_fuel,
            self.new_fuel,
            u8::from(self.require_resource_bound),
            to_hex(&self.expected_thm_hash),
            to_hex(&self.expected_implements_thm_hash),
            u8::from(self.migration_required),
        );
        write_opt_u32(out, "mig_cid", self.mig_spec_const_id);
        write_opt_hash(out, "mig_spec", self.mig_spec_hash);
        write_opt_hash(out, "mig_mod", self.mig_module_hash);
        write_opt_u64(out, "mig_fuel", self.mig_fuel);
        write_opt_u32(out, "mig_cases", self.mig_cases);
        write_opt_hash(out, "mig_digest", self.mig_cases_digest);
        write_opt_hash(out, "exp_mig_thm", self.expected_mig_thm_hash);
        write_opt_u32(out, "mig_back_cid", self.mig_back_spec_const_id);
        write_opt_hash(out, "mig_back_spec", self.mig_back_spec_hash);
        write_opt_hash(out, "mig_back_mod", self.mig_back_module_hash);
        write_opt_u64(out, "mig_back_fuel", self.mig_back_fuel);
        write_opt_u32(out, "mig_back_cases", self.mig_back_cases);
        write_opt_hash(out, "mig_back_digest", self.mig_back_cases_digest);
        write_opt_hash(out, "exp_mig_back_thm", self.expected_mig_back_thm_hash);
        write_opt_hash(out, "seats_ref_dig", self.seats_ref_cases_digest);
        write_opt_hash(out, "seats_bit_dig", self.seats_bitset_cases_digest);
        write_opt_u32(out, "p2_acc", self.prog2_accepted);
        write_opt_u32(out, "p2_rej", self.prog2_rejected);
    }

    pub fn decode_fields(fields: &BTreeMap<&str, &str>) -> Result<Self, String> {
        let req = |k: &str| -> Result<&str, String> {
            fields
                .get(k)
                .copied()
                .ok_or_else(|| format!("missing v2 obligation field: {k}"))
        };
        let req_hash = |k: &str| -> Result<Hash, String> {
            let s = req(k)?;
            from_hex(s).ok_or_else(|| format!("invalid hex hash in v2 field {k}: {s}"))
        };
        let req_u32 = |k: &str| -> Result<u32, String> {
            req(k)?
                .parse::<u32>()
                .map_err(|_| format!("invalid u32 in v2 field {k}"))
        };
        let req_u64 = |k: &str| -> Result<u64, String> {
            req(k)?
                .parse::<u64>()
                .map_err(|_| format!("invalid u64 in v2 field {k}"))
        };
        let req_bool = |k: &str| -> Result<bool, String> {
            match req(k)? {
                "0" => Ok(false),
                "1" => Ok(true),
                other => Err(format!("invalid bool flag in v2 field {k}: {other}")),
            }
        };
        let opt_hash = |k: &str| -> Result<Option<Hash>, String> {
            match fields.get(k).copied() {
                None | Some("none") => Ok(None),
                Some(s) => from_hex(s)
                    .map(Some)
                    .ok_or_else(|| format!("invalid hex hash in v2 field {k}: {s}")),
            }
        };
        let opt_u32 = |k: &str| -> Result<Option<u32>, String> {
            match fields.get(k).copied() {
                None | Some("none") => Ok(None),
                Some(s) => s
                    .parse::<u32>()
                    .map(Some)
                    .map_err(|_| format!("invalid u32 in v2 field {k}: {s}")),
            }
        };
        let opt_u64 = |k: &str| -> Result<Option<u64>, String> {
            match fields.get(k).copied() {
                None | Some("none") => Ok(None),
                Some(s) => s
                    .parse::<u64>()
                    .map(Some)
                    .map_err(|_| format!("invalid u64 in v2 field {k}: {s}")),
            }
        };

        let spec_deps_str = req("spec_deps")?;
        let spec_deps = if spec_deps_str == "none" {
            Vec::new()
        } else {
            let mut out = Vec::new();
            for item in spec_deps_str.split(',') {
                out.push(
                    from_hex(item)
                        .ok_or_else(|| format!("invalid hex hash in spec_deps: {item}"))?,
                );
            }
            out
        };

        let trace_len = req("trace_len")?
            .parse::<usize>()
            .map_err(|_| "invalid usize in v2 field trace_len".to_owned())?;

        Ok(Self {
            contract_id: req("contract_id")?.to_owned(),
            scope: ProofScope::parse(req("scope")?)?,
            trace_only_declared: req_bool("trace_only")?,
            abi: WasmAbi::parse(req("abi")?)?,
            spec_const_id: req_u32("spec_cid")?,
            spec_hash: req_hash("spec_hash")?,
            spec_deps,
            domain_kind: req("dom_kind")?.to_owned(),
            domain_cases: req_u32("dom_cases")?,
            domain_digest: req_hash("dom_digest")?,
            obs_relation: req("obs_rel")?.to_owned(),
            obs_digest: req_u32("obs_digest")?,
            trace_len,
            fuel_cap: req_u64("fuel_cap")?,
            old_fuel: req_u64("old_fuel")?,
            new_fuel: req_u64("new_fuel")?,
            require_resource_bound: req_bool("req_rb")?,
            expected_thm_hash: req_hash("exp_thm")?,
            expected_implements_thm_hash: req_hash("exp_impl")?,
            migration_required: req_bool("mig_req")?,
            mig_spec_const_id: opt_u32("mig_cid")?,
            mig_spec_hash: opt_hash("mig_spec")?,
            mig_module_hash: opt_hash("mig_mod")?,
            mig_fuel: opt_u64("mig_fuel")?,
            mig_cases: opt_u32("mig_cases")?,
            mig_cases_digest: opt_hash("mig_digest")?,
            expected_mig_thm_hash: opt_hash("exp_mig_thm")?,
            mig_back_spec_const_id: opt_u32("mig_back_cid")?,
            mig_back_spec_hash: opt_hash("mig_back_spec")?,
            mig_back_module_hash: opt_hash("mig_back_mod")?,
            mig_back_fuel: opt_u64("mig_back_fuel")?,
            mig_back_cases: opt_u32("mig_back_cases")?,
            mig_back_cases_digest: opt_hash("mig_back_digest")?,
            expected_mig_back_thm_hash: opt_hash("exp_mig_back_thm")?,
            seats_ref_cases_digest: opt_hash("seats_ref_dig")?,
            seats_bitset_cases_digest: opt_hash("seats_bit_dig")?,
            prog2_accepted: opt_u32("p2_acc")?,
            prog2_rejected: opt_u32("p2_rej")?,
        })
    }

    pub fn to_obligation(
        &self,
        old_module_hash: Option<Hash>,
        candidate_module_hash: Hash,
    ) -> Result<Obligation, ObligationError> {
        let migration = match (
            self.mig_spec_const_id,
            self.mig_spec_hash,
            self.mig_module_hash,
            self.mig_fuel,
            self.mig_cases,
            self.mig_cases_digest,
        ) {
            (Some(cid), Some(sh), Some(mh), Some(fuel), Some(cases), Some(digest)) => {
                let mig = MigrationObligation {
                    forward_spec_const_id: cid,
                    forward_spec_hash: sh,
                    forward_module_hash: mh,
                    forward_fuel: fuel,
                    forward_cases_digest: digest,
                    forward_case_count: cases,
                    backward_spec_const_id: self.mig_back_spec_const_id,
                    backward_spec_hash: self.mig_back_spec_hash,
                    backward_module_hash: self.mig_back_module_hash,
                    backward_fuel: self.mig_back_fuel,
                    backward_cases_digest: self.mig_back_cases_digest,
                    backward_case_count: self.mig_back_cases,
                };
                if let Some(exp_fwd) = self.expected_mig_thm_hash {
                    let actual_fwd = mig.expected_forward_thm_hash()?;
                    if actual_fwd != exp_fwd {
                        return Err(ObligationError::ConclusionHashMismatch {
                            role: "migration_forward",
                            expected: actual_fwd,
                            actual: exp_fwd,
                        });
                    }
                }
                if let Some(exp_bwd) = self.expected_mig_back_thm_hash {
                    let actual_bwd = mig.expected_backward_thm_hash()?.ok_or_else(|| {
                        ObligationError::MigrationMismatch(
                            "expected backward migration hash without backward fields".to_owned(),
                        )
                    })?;
                    if actual_bwd != exp_bwd {
                        return Err(ObligationError::ConclusionHashMismatch {
                            role: "migration_backward",
                            expected: actual_bwd,
                            actual: exp_bwd,
                        });
                    }
                }
                Some(mig)
            }
            (None, None, None, None, None, None) => None,
            _ => {
                return Err(ObligationError::InvalidPersisted(
                    "partial migration fields in v2 record".to_owned(),
                ));
            }
        };

        let (domain, observation) = match self.domain_kind.as_str() {
            "seats_finite_128" => {
                if self.spec_deps.len() < 3 {
                    return Err(ObligationError::InvalidPersisted(
                        "seats_finite_128 requires 3 spec_deps (or, ref, bitset)".to_owned(),
                    ));
                }
                let ref_cases_digest = self.seats_ref_cases_digest.ok_or_else(|| {
                    ObligationError::InvalidPersisted("missing seats_ref_dig".to_owned())
                })?;
                let bitset_cases_digest = self.seats_bitset_cases_digest.ok_or_else(|| {
                    ObligationError::InvalidPersisted("missing seats_bit_dig".to_owned())
                })?;
                let dom = ObligationDomain::SeatsFinite128 {
                    or_const_id: C_WRELA_OR,
                    or_def_hash: self.spec_deps[0],
                    ref_spec_const_id: C_SEATS_REF_SPEC,
                    ref_spec_hash: self.spec_deps[1],
                    ref_cases_digest,
                    bitset_spec_const_id: C_SEATS_BITSET_SPEC,
                    bitset_spec_hash: self.spec_deps[2],
                    bitset_cases_digest,
                    step_cases: self.domain_cases,
                };
                let obs = ObservationRelation::SeatsStepAndMigration {
                    step_cases: self.domain_cases,
                    migration_states: migration.as_ref().map_or(0, |m| m.forward_case_count),
                    ref_cases_digest,
                    bitset_cases_digest,
                };
                (dom, obs)
            }
            "encoded_trace" => {
                let dom = ObligationDomain::EncodedTrace {
                    trace_len: self.trace_len,
                    trace_digest: self.domain_digest,
                    expected_digest: self.obs_digest,
                };
                let obs = ObservationRelation::EncodedTraceDigest {
                    trace_len: self.trace_len,
                    trace_digest: self.domain_digest,
                    expected_digest: self.obs_digest,
                };
                (dom, obs)
            }
            "prog2_finite_domain" => {
                let accepted_cases = self.prog2_accepted.ok_or_else(|| {
                    ObligationError::InvalidPersisted("missing p2_acc".to_owned())
                })?;
                let rejected_cases = self.prog2_rejected.ok_or_else(|| {
                    ObligationError::InvalidPersisted("missing p2_rej".to_owned())
                })?;
                let dom = ObligationDomain::Prog2DigestSummary {
                    accepted_cases,
                    rejected_cases,
                    domain_digest: self.domain_digest,
                    expected_implements_thm_hash: self.expected_implements_thm_hash,
                    expected_primary_thm_hash: self.expected_thm_hash,
                };
                let obs = ObservationRelation::Prog2SoundnessDomain {
                    accepted_cases,
                    rejected_cases,
                    domain_digest: self.domain_digest,
                };
                (dom, obs)
            }
            "io_table" => {
                let dom = ObligationDomain::IoTable {
                    case_count: self.domain_cases,
                    table_digest: self.domain_digest,
                };
                let obs = ObservationRelation::IoTableExact {
                    case_count: self.domain_cases,
                    table_digest: self.domain_digest,
                };
                (dom, obs)
            }
            "universal_claim" => {
                let dom = ObligationDomain::UniversalClaim {
                    expected_concl_hash: self.expected_thm_hash,
                    domain_digest: self.domain_digest,
                    description: self.obs_relation.clone(),
                };
                let obs = ObservationRelation::Custom {
                    label: self.obs_relation.clone(),
                    domain_digest: self.domain_digest,
                };
                (dom, obs)
            }
            "probabilistic_claim" => {
                let max_eps_neg_log2 = u16::try_from(self.domain_cases).map_err(|_| {
                    ObligationError::InvalidPersisted(format!(
                        "invalid probabilistic max_eps_neg_log2 {}",
                        self.domain_cases
                    ))
                })?;
                let dom = ObligationDomain::ProbabilisticClaim {
                    max_eps_neg_log2,
                    soundness_thm_hash: self.spec_hash,
                    target_bound_thm_hash: self.expected_implements_thm_hash,
                    wasm_eval_thm_hash: self.expected_thm_hash,
                    checker_wasm_hash: None,
                    challenge_digest: self.domain_digest,
                    description: self.obs_relation.clone(),
                };
                let obs = ObservationRelation::Custom {
                    label: self.obs_relation.clone(),
                    domain_digest: self.domain_digest,
                };
                (dom, obs)
            }
            other => {
                return Err(ObligationError::InvalidPersisted(format!(
                    "unknown domain_kind `{other}`"
                )));
            }
        };

        let ob = Obligation {
            contract_id: self.contract_id.clone(),
            scope: self.scope,
            trace_only_declared: self.trace_only_declared,
            abi: self.abi,
            spec_const_id: self.spec_const_id,
            spec_hash: self.spec_hash,
            spec_deps: self.spec_deps.clone(),
            old_module_hash,
            old_fuel: old_module_hash.map(|_| self.old_fuel),
            candidate_module_hash,
            candidate_fuel: self.new_fuel,
            domain,
            observation,
            fuel_policy: FuelPolicy::new(self.fuel_cap, self.require_resource_bound),
            migration_required: self.migration_required,
            migration,
        };

        let reconstructed_impl = ob.expected_implements_thm_hash()?;
        if reconstructed_impl != self.expected_implements_thm_hash {
            return Err(ObligationError::ConclusionHashMismatch {
                role: "persisted_implements",
                expected: reconstructed_impl,
                actual: self.expected_implements_thm_hash,
            });
        }
        let reconstructed_primary = ob.expected_primary_thm_hash()?;
        if reconstructed_primary != self.expected_thm_hash {
            return Err(ObligationError::ConclusionHashMismatch {
                role: "persisted_primary",
                expected: reconstructed_primary,
                actual: self.expected_thm_hash,
            });
        }

        Ok(ob)
    }
}

pub fn hash_io_table_cases(cases: &[(u32, u32)]) -> Hash {
    let mut buf = Vec::with_capacity(32 + cases.len() * 8);
    buf.extend_from_slice(b"wrela.io_table_cases.v1");
    buf.extend_from_slice(&(cases.len() as u64).to_le_bytes());
    for &(inp, out) in cases {
        buf.extend_from_slice(&inp.to_le_bytes());
        buf.extend_from_slice(&out.to_le_bytes());
    }
    sha256(&buf)
}

pub fn hash_checker_domain(domain: &CheckerDomain) -> Hash {
    let mut buf = Vec::with_capacity(
        40 + domain.accepted.len() * 68 + domain.rejected.len() * 4,
    );
    buf.extend_from_slice(b"wrela.prog2_domain.v1");
    buf.extend_from_slice(&(domain.accepted.len() as u64).to_le_bytes());
    for ob in &domain.accepted {
        buf.extend_from_slice(&ob.lhs_hash);
        buf.extend_from_slice(&ob.rhs_hash);
        buf.extend_from_slice(&ob.input_bytes);
    }
    buf.extend_from_slice(&(domain.rejected.len() as u64).to_le_bytes());
    for rej in &domain.rejected {
        buf.extend_from_slice(&rej.input_bytes);
    }
    sha256(&buf)
}

pub fn expected_or_def_hash(or_const_id: u32) -> Result<Hash, ObligationError> {
    let mut arena = HolArena::new();
    let b = arena.ty_bool();
    let bb = arena.ty_fun(b, b);
    let ty = arena.ty_fun(b, bb);
    let p = arena.mk_bvar(2, b);
    let q = arena.mk_bvar(1, b);
    let r = arena.mk_bvar(0, b);
    let pr = mk_c_imp(&mut arena, p, r);
    let qr = mk_c_imp(&mut arena, q, r);
    let qr_r = mk_c_imp(&mut arena, qr, r);
    let body = mk_c_imp(&mut arena, pr, qr_r);
    let lhs_abs = arena.mk_abs(b, body);
    let c_true = mk_c_true(&mut arena);
    let rhs_abs = arena.mk_abs(b, c_true);
    let eq = arena.mk_eq_typed(bb, lhs_abs, rhs_abs);
    let abs_q = arena.mk_abs(b, eq);
    let rhs = arena.mk_abs(b, abs_q);
    let lhs = arena.mk_const(or_const_id, Vec::new());
    let concl = arena.mk_eq_typed(ty, lhs, rhs);
    Ok(hash_thm_concl(&arena, concl)?)
}

pub fn expected_io_table_spec_def_hash(
    spec_const_id: u32,
    cases: &[(u32, u32)],
) -> Result<Hash, ObligationError> {
    let mut arena = HolArena::new();
    let ty_h = arena.ty_hash();
    let ty_u64 = arena.ty_u64();
    let ty_b = arena.ty_bool();
    let m = arena.mk_bvar(1, ty_h);
    let f = arena.mk_bvar(0, ty_u64);
    let mut eqs = Vec::with_capacity(cases.len());
    for &(inp_word, out_word) in cases {
        let inp = mk_le32_input(&mut arena, inp_word);
        eqs.push(mk_eval_eq_term(
            &mut arena,
            m,
            inp,
            f,
            VmOutcome::Ok(Some(Val::I32(out_word))),
        ));
    }
    let body = mk_conj_list(&mut arena, &eqs)?;
    let abs_f = arena.mk_abs(ty_u64, body);
    let rhs = arena.mk_abs(ty_h, abs_f);
    let fb = arena.ty_fun(ty_u64, ty_b);
    let ty = arena.ty_fun(ty_h, fb);
    let lhs = arena.mk_const(spec_const_id, Vec::new());
    let concl = arena.mk_eq_typed(ty, lhs, rhs);
    Ok(hash_thm_concl(&arena, concl)?)
}

pub fn expected_disjunctive_spec_def_hash(
    spec_const_id: u32,
    lhs_const_id: u32,
    rhs_const_id: u32,
    or_const_id: u32,
) -> Result<Hash, ObligationError> {
    let mut arena = HolArena::new();
    let ty_h = arena.ty_hash();
    let ty_u64 = arena.ty_u64();
    let ty_b = arena.ty_bool();
    let m = arena.mk_bvar(1, ty_h);
    let f = arena.mk_bvar(0, ty_u64);
    let lhs_app = mk_app2_const(&mut arena, lhs_const_id, m, f);
    let rhs_app = mk_app2_const(&mut arena, rhs_const_id, m, f);
    let body = mk_app2_const(&mut arena, or_const_id, lhs_app, rhs_app);
    let abs_f = arena.mk_abs(ty_u64, body);
    let rhs = arena.mk_abs(ty_h, abs_f);
    let fb = arena.ty_fun(ty_u64, ty_b);
    let ty = arena.ty_fun(ty_h, fb);
    let lhs = arena.mk_const(spec_const_id, Vec::new());
    let concl = arena.mk_eq_typed(ty, lhs, rhs);
    Ok(hash_thm_concl(&arena, concl)?)
}

pub fn expected_encoded_trace_spec_def_hash(
    spec_const_id: u32,
    input_bytes: &[u8],
    expected_digest: u32,
) -> Result<Hash, ObligationError> {
    let mut arena = HolArena::new();
    let ty_h = arena.ty_hash();
    let ty_u64 = arena.ty_u64();
    let ty_b = arena.ty_bool();
    let m = arena.mk_bvar(1, ty_h);
    let f = arena.mk_bvar(0, ty_u64);
    let inp = arena.intern_bytes(input_bytes);
    let body = mk_eval_eq_term(
        &mut arena,
        m,
        inp,
        f,
        VmOutcome::Ok(Some(Val::I32(expected_digest))),
    );
    let abs_f = arena.mk_abs(ty_u64, body);
    let rhs = arena.mk_abs(ty_h, abs_f);
    let fb = arena.ty_fun(ty_u64, ty_b);
    let ty = arena.ty_fun(ty_h, fb);
    let lhs = arena.mk_const(spec_const_id, Vec::new());
    let concl = arena.mk_eq_typed(ty, lhs, rhs);
    Ok(hash_thm_concl(&arena, concl)?)
}

pub fn expected_named_spec_implements_thm_hash(
    spec_const_id: u32,
    module_hash: Hash,
    fuel: u64,
) -> Result<Hash, ObligationError> {
    let mut arena = HolArena::new();
    let m = arena.intern_term(TermKind::HashLit(module_hash));
    let f = arena.intern_term(TermKind::U64Lit(fuel));
    let concl = mk_app2_const(&mut arena, spec_const_id, m, f);
    Ok(hash_thm_concl(&arena, concl)?)
}

pub fn expected_named_spec_refines_thm_hash(
    spec_const_id: u32,
    old_module_hash: Hash,
    old_fuel: u64,
    new_module_hash: Hash,
    new_fuel: u64,
) -> Result<Hash, ObligationError> {
    let mut arena = HolArena::new();
    let om = arena.intern_term(TermKind::HashLit(old_module_hash));
    let of = arena.intern_term(TermKind::U64Lit(old_fuel));
    let nm = arena.intern_term(TermKind::HashLit(new_module_hash));
    let nf = arena.intern_term(TermKind::U64Lit(new_fuel));
    let p_old = mk_app2_const(&mut arena, spec_const_id, om, of);
    let p_new = mk_app2_const(&mut arena, spec_const_id, nm, nf);
    let concl = mk_c_and(&mut arena, p_old, p_new);
    Ok(hash_thm_concl(&arena, concl)?)
}

pub fn expected_prog2_sound_thm_hash(
    spec_const_id: u32,
    checker_hash: Hash,
    domain: &CheckerDomain,
    fuel: u64,
) -> Result<Hash, ObligationError> {
    let mut arena = HolArena::new();
    let concl = checker_domain_formula(&mut arena, spec_const_id, checker_hash, domain, fuel)?;
    Ok(hash_thm_concl(&arena, concl)?)
}

pub fn expected_prog2_refines_thm_hash(
    spec_const_id: u32,
    old_checker_hash: Hash,
    new_checker_hash: Hash,
    domain: &CheckerDomain,
    fuel: u64,
) -> Result<Hash, ObligationError> {
    let mut arena = HolArena::new();
    let p_old =
        checker_domain_formula(&mut arena, spec_const_id, old_checker_hash, domain, fuel)?;
    let p_new =
        checker_domain_formula(&mut arena, spec_const_id, new_checker_hash, domain, fuel)?;
    let concl = mk_c_and(&mut arena, p_old, p_new);
    Ok(hash_thm_concl(&arena, concl)?)
}

fn prelude_def_hashes() -> (Hash, Hash, Hash) {
    static CACHE: OnceLock<(Hash, Hash, Hash)> = OnceLock::new();
    *CACHE.get_or_init(|| {
        let mut arena = HolArena::new();
        let b = arena.ty_bool();
        let bb = arena.ty_fun(b, b);
        let bbb = arena.ty_fun(b, bb);

        let c_true = arena.mk_const(C_TRUE, Vec::new());
        let true_rhs = arena.mk_true();
        let true_eq = arena.mk_eq_typed(b, c_true, true_rhs);
        let true_h = hash_thm_concl(&arena, true_eq).expect("hash C_TRUE def");

        let c_and = arena.mk_const(C_AND, Vec::new());
        let and_rhs = mk_and_rhs(&mut arena);
        let and_eq = arena.mk_eq_typed(bbb, c_and, and_rhs);
        let and_h = hash_thm_concl(&arena, and_eq).expect("hash C_AND def");

        let c_imp = arena.mk_const(C_IMP, Vec::new());
        let imp_rhs = mk_imp_rhs(&mut arena);
        let imp_eq = arena.mk_eq_typed(bbb, c_imp, imp_rhs);
        let imp_h = hash_thm_concl(&arena, imp_eq).expect("hash C_IMP def");

        (true_h, and_h, imp_h)
    })
}

fn verify_prelude_connectives(core: &Core) -> Result<(), ObligationError> {
    let (true_h, and_h, imp_h) = prelude_def_hashes();
    for (role, h) in [
        ("prelude_true_def", true_h),
        ("prelude_and_def", and_h),
        ("prelude_imp_def", imp_h),
    ] {
        let entry = core
            .by_thm(&h)
            .ok_or(ObligationError::MissingTheorem { role, expected: h })?;
        verify_entry_foundational_and_closed(core, entry, role)?;
    }
    Ok(())
}

fn verify_module_abi(core: &Core, module_hash: Hash, abi: WasmAbi) -> Result<(), ObligationError> {
    let wasm = core
        .get_wasm(&module_hash)
        .map_err(|_| ObligationError::MissingModule(module_hash))?;
    abi.verify_module_bytes(&wasm)
        .map_err(ObligationError::AbiMismatch)
}

fn verify_resource_bound(
    core: &Core,
    module_hash: Hash,
    fuel_cap: u64,
) -> Result<(), ObligationError> {
    for entry in core.by_module(&module_hash) {
        if let Relationship::ResourceBound {
            module_hash: m,
            max_fuel,
        } = entry.relationship
        {
            if m == module_hash && max_fuel > 0 && max_fuel <= fuel_cap {
                verify_entry_foundational_and_closed(core, entry, "resource_bound")?;
                return Ok(());
            }
        }
    }
    Err(ObligationError::FuelPolicyViolation(format!(
        "missing ResourceBound theorem for module {} with 0 < max_fuel <= {fuel_cap}",
        to_hex(&module_hash)
    )))
}

fn verify_entry_foundational_and_closed(
    core: &Core,
    entry: &AdmitEntry,
    role: &'static str,
) -> Result<(), ObligationError> {
    let bad = entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS;
    if bad != 0 {
        return Err(ObligationError::ForbiddenAxioms {
            role,
            bad_mask: bad,
        });
    }
    let thm = core
        .kernel()
        .get_thm(&entry.thm_hash)
        .ok_or(ObligationError::MissingTheorem {
            role,
            expected: entry.thm_hash,
        })?;
    if !thm.hyps.is_empty() {
        return Err(ObligationError::OpenHypotheses(role));
    }
    Ok(())
}

fn find_exact_entry<'a>(
    core: &'a Core,
    expected_thm_hash: Hash,
    expected_rel: &Relationship,
    role: &'static str,
) -> Result<&'a AdmitEntry, ObligationError> {
    if let Some(entry) = core.by_thm(&expected_thm_hash) {
        if &entry.relationship == expected_rel {
            return Ok(entry);
        }
    }
    if let Some(entry) = core
        .entries()
        .iter()
        .find(|e| e.thm_hash == expected_thm_hash && &e.relationship == expected_rel)
    {
        return Ok(entry);
    }
    if core.by_thm(&expected_thm_hash).is_some() {
        return Err(ObligationError::RelationshipMismatch(format!(
            "{role} theorem {} has wrong relationship (expected {})",
            to_hex(&expected_thm_hash),
            expected_rel.format_cli()
        )));
    }
    Err(ObligationError::MissingTheorem {
        role,
        expected: expected_thm_hash,
    })
}

#[allow(clippy::too_many_arguments)]
fn verify_io_table_migration_dir(
    core: &Core,
    abi: WasmAbi,
    fuel_policy: &FuelPolicy,
    dir: &'static str,
    spec_const_id: u32,
    spec_hash: Hash,
    module_hash: Hash,
    fuel: u64,
    case_count: u32,
    cases_digest: Hash,
) -> Result<Hash, ObligationError> {
    fuel_policy.check_fuel(fuel)?;
    verify_module_abi(core, module_hash, abi)?;
    if case_count < 2 {
        return Err(ObligationError::MigrationMismatch(format!(
            "{dir} migration requires >= 2 states, got {case_count}"
        )));
    }
    verify_io_table_spec_in_core(core, spec_const_id, spec_hash, case_count, cases_digest)
        .map_err(|e| ObligationError::MigrationMismatch(format!("{dir} spec: {e}")))?;

    let expected_thm =
        expected_named_spec_implements_thm_hash(spec_const_id, module_hash, fuel)?;
    let expected_rel = Relationship::Implements {
        spec_hash,
        module_hash,
    };
    let entry = find_exact_entry(core, expected_thm, &expected_rel, "migration")
        .map_err(|e| ObligationError::MigrationMismatch(format!("{dir}: {e}")))?;
    verify_entry_foundational_and_closed(core, entry, "migration")?;
    if !entry.used_thms.contains(&spec_hash) || !entry.used_modules.contains(&module_hash) {
        return Err(ObligationError::MigrationMismatch(format!(
            "{dir} migration theorem missing spec or module dependency"
        )));
    }
    Ok(expected_thm)
}

fn verify_io_table_spec_in_core(
    core: &Core,
    expected_const_id: u32,
    spec_hash: Hash,
    expected_case_count: u32,
    expected_digest: Hash,
) -> Result<(), ObligationError> {
    let entry = core.by_thm(&spec_hash).ok_or(ObligationError::MissingTheorem {
        role: "io_table_spec",
        expected: spec_hash,
    })?;
    verify_entry_foundational_and_closed(core, entry, "io_table_spec")?;
    let thm = core.kernel().get_thm(&spec_hash).ok_or(ObligationError::MissingTheorem {
        role: "io_table_spec",
        expected: spec_hash,
    })?;
    let (cid, cases) = inspect_io_table_spec_thm(core.kernel().arena(), thm.concl)?;
    if cid != expected_const_id {
        return Err(ObligationError::SpecMismatch(format!(
            "I/O table spec const_id 0x{cid:08x} != expected 0x{expected_const_id:08x}"
        )));
    }
    if cases.len() != expected_case_count as usize {
        return Err(ObligationError::DomainMismatch(format!(
            "I/O table spec has {} cases, expected {expected_case_count}",
            cases.len()
        )));
    }
    let actual_digest = hash_io_table_cases(&cases);
    if actual_digest != expected_digest {
        return Err(ObligationError::DomainMismatch(format!(
            "I/O table cases digest {} != expected {}",
            to_hex(&actual_digest),
            to_hex(&expected_digest)
        )));
    }
    let reconstructed = expected_io_table_spec_def_hash(cid, &cases)?;
    if reconstructed != spec_hash {
        return Err(ObligationError::ConclusionHashMismatch {
            role: "io_table_spec",
            expected: reconstructed,
            actual: spec_hash,
        });
    }
    Ok(())
}

fn mk_app2_const(arena: &mut HolArena, const_id: u32, a: TermId, b: TermId) -> TermId {
    let c = arena.mk_const(const_id, Vec::new());
    let ca = arena.mk_app(c, a);
    arena.mk_app(ca, b)
}

fn dest_app2_const(arena: &HolArena, t: TermId) -> Option<(u32, TermId, TermId)> {
    let &TermKind::App(ap, q) = arena.terms.get(t).ok()? else {
        return None;
    };
    let &TermKind::App(ac, p) = arena.terms.get(ap).ok()? else {
        return None;
    };
    match arena.terms.get(ac).ok()? {
        TermKind::Const(c, args) if args.is_empty() => Some((*c, p, q)),
        _ => None,
    }
}

fn dest_c_and(arena: &HolArena, t: TermId) -> Option<(TermId, TermId)> {
    dest_app2_const(arena, t).and_then(|(c, p, q)| (c == C_AND).then_some((p, q)))
}

fn dest_eval_eq_bvars(arena: &HolArena, t: TermId) -> Option<(&[u8], u32)> {
    let (ty, lhs, rhs) = arena.dest_eq(t).ok()?;
    if ty != arena.ty_outcome() {
        return None;
    }
    let &TermKind::App(a2, ft) = arena.terms.get(lhs).ok()? else {
        return None;
    };
    let (CONST_EVAL_WASM, mt, bt) = dest_app2_const(arena, a2)? else {
        return None;
    };
    let is_m = matches!(arena.terms.get(mt).ok()?, TermKind::BVar(1, t) if *t == arena.ty_hash());
    let is_f = matches!(arena.terms.get(ft).ok()?, TermKind::BVar(0, t) if *t == arena.ty_u64());
    if !is_m || !is_f {
        return None;
    }
    let TermKind::BytesLit(bytes) = arena.terms.get(bt).ok()? else {
        return None;
    };
    let &TermKind::OutcomeLit(VmOutcome::Ok(Some(Val::I32(out)))) = arena.terms.get(rhs).ok()?
    else {
        return None;
    };
    Some((bytes.as_slice(), out))
}

fn dest_spec_lam2(arena: &HolArena, concl: TermId) -> Result<(u32, TermId), ObligationError> {
    let (_, lhs, rhs) = arena
        .dest_eq(concl)
        .map_err(|_| ObligationError::SpecMismatch("spec theorem is not an equality".to_owned()))?;
    let const_id = match arena.terms.get(lhs)? {
        TermKind::Const(c, args) if args.is_empty() => *c,
        _ => {
            return Err(ObligationError::SpecMismatch(
                "spec lhs is not a 0-arity constant".to_owned(),
            ));
        }
    };
    let &TermKind::Abs(ty_h, body1) = arena.terms.get(rhs)? else {
        return Err(ObligationError::SpecMismatch(
            "spec rhs is not a Hash lambda".to_owned(),
        ));
    };
    let &TermKind::Abs(ty_u64, body2) = arena.terms.get(body1)? else {
        return Err(ObligationError::SpecMismatch(
            "spec rhs inner term is not a U64 lambda".to_owned(),
        ));
    };
    if ty_h != arena.ty_hash() || ty_u64 != arena.ty_u64() {
        return Err(ObligationError::SpecMismatch(
            "spec lambda parameter types do not match (Hash, U64)".to_owned(),
        ));
    }
    Ok((const_id, body2))
}

pub fn inspect_encoded_trace_spec_thm(
    arena: &HolArena,
    concl: TermId,
) -> Result<(u32, Vec<u8>, u32), ObligationError> {
    let (const_id, body) = dest_spec_lam2(arena, concl)?;
    let (bytes, digest) = dest_eval_eq_bvars(arena, body).ok_or_else(|| {
        ObligationError::SpecMismatch(
            "encoded trace spec body is not `eval_wasm(m, bytes, f) = Ok(I32(digest))`".to_owned(),
        )
    })?;
    Ok((const_id, bytes.to_vec(), digest))
}

pub fn inspect_io_table_spec_thm(
    arena: &HolArena,
    concl: TermId,
) -> Result<(u32, Vec<(u32, u32)>), ObligationError> {
    let (const_id, mut cur) = dest_spec_lam2(arena, concl)?;
    let mut cases = Vec::new();
    loop {
        if let Some((p, q)) = dest_c_and(arena, cur) {
            let (bytes, out) = dest_eval_eq_bvars(arena, p).ok_or_else(|| {
                ObligationError::SpecMismatch("malformed I/O table conjunct".to_owned())
            })?;
            let inp_arr: [u8; 4] = bytes.try_into().map_err(|_| {
                ObligationError::SpecMismatch("I/O table input is not 4-byte le32".to_owned())
            })?;
            cases.push((u32::from_le_bytes(inp_arr), out));
            cur = q;
        } else {
            let (bytes, out) = dest_eval_eq_bvars(arena, cur).ok_or_else(|| {
                ObligationError::SpecMismatch("malformed I/O table tail conjunct".to_owned())
            })?;
            let inp_arr: [u8; 4] = bytes.try_into().map_err(|_| {
                ObligationError::SpecMismatch("I/O table input is not 4-byte le32".to_owned())
            })?;
            cases.push((u32::from_le_bytes(inp_arr), out));
            break;
        }
    }
    Ok((const_id, cases))
}

fn dest_prog2_spec_app(
    arena: &HolArena,
    t: TermId,
    expected_spec_const: u32,
    expected_checker: Hash,
    expected_fuel: u64,
) -> Option<EquivObligation> {
    let &TermKind::App(a4, f_tm) = arena.terms.get(t).ok()? else {
        return None;
    };
    let &TermKind::App(a3, inp_tm) = arena.terms.get(a4).ok()? else {
        return None;
    };
    let &TermKind::App(a2, r_tm) = arena.terms.get(a3).ok()? else {
        return None;
    };
    let &TermKind::App(a1, l_tm) = arena.terms.get(a2).ok()? else {
        return None;
    };
    let &TermKind::App(head, c_tm) = arena.terms.get(a1).ok()? else {
        return None;
    };
    match arena.terms.get(head).ok()? {
        TermKind::Const(c, args) if *c == expected_spec_const && args.is_empty() => {}
        _ => return None,
    }
    let &TermKind::HashLit(ch) = arena.terms.get(c_tm).ok()? else {
        return None;
    };
    let &TermKind::HashLit(lh) = arena.terms.get(l_tm).ok()? else {
        return None;
    };
    let &TermKind::HashLit(rh) = arena.terms.get(r_tm).ok()? else {
        return None;
    };
    let TermKind::BytesLit(inp) = arena.terms.get(inp_tm).ok()? else {
        return None;
    };
    let &TermKind::U64Lit(fuel) = arena.terms.get(f_tm).ok()? else {
        return None;
    };
    if ch != expected_checker || fuel != expected_fuel || inp.len() != 4 {
        return None;
    }
    let mut arr = [0u8; 4];
    arr.copy_from_slice(inp);
    Some(EquivObligation {
        lhs_hash: lh,
        rhs_hash: rh,
        input_bytes: arr,
    })
}

fn dest_prog2_reject_eq(
    arena: &HolArena,
    t: TermId,
    expected_checker: Hash,
    expected_fuel: u64,
) -> Option<RejectObligation> {
    let (ty, lhs, rhs) = arena.dest_eq(t).ok()?;
    if ty != arena.ty_outcome() {
        return None;
    }
    if !matches!(
        arena.terms.get(rhs).ok()?,
        TermKind::OutcomeLit(VmOutcome::Ok(Some(Val::I32(0))))
    ) {
        return None;
    }
    let &TermKind::App(a2, f_tm) = arena.terms.get(lhs).ok()? else {
        return None;
    };
    let (CONST_EVAL_WASM, c_tm, inp_tm) = dest_app2_const(arena, a2)? else {
        return None;
    };
    let &TermKind::HashLit(ch) = arena.terms.get(c_tm).ok()? else {
        return None;
    };
    let TermKind::BytesLit(inp) = arena.terms.get(inp_tm).ok()? else {
        return None;
    };
    let &TermKind::U64Lit(fuel) = arena.terms.get(f_tm).ok()? else {
        return None;
    };
    if ch != expected_checker || fuel != expected_fuel || inp.len() != 4 {
        return None;
    }
    let mut arr = [0u8; 4];
    arr.copy_from_slice(inp);
    Some(RejectObligation { input_bytes: arr })
}

pub fn inspect_prog2_domain_formula(
    arena: &HolArena,
    mut cur: TermId,
    spec_const_id: u32,
    checker_hash: Hash,
    fuel: u64,
) -> Result<CheckerDomain, ObligationError> {
    let mut accepted = Vec::new();
    let mut rejected = Vec::new();
    let mut in_rejected = false;

    let mut parse_leaf = |leaf: TermId| -> Result<(), ObligationError> {
        if !in_rejected {
            if let Some(ob) =
                dest_prog2_spec_app(arena, leaf, spec_const_id, checker_hash, fuel)
            {
                accepted.push(ob);
                return Ok(());
            }
        }
        if let Some(rej) = dest_prog2_reject_eq(arena, leaf, checker_hash, fuel) {
            in_rejected = true;
            rejected.push(rej);
            return Ok(());
        }
        Err(ObligationError::DomainMismatch(
            "Prog2 theorem contains unexpected conjunct".to_owned(),
        ))
    };

    loop {
        if let Some((p, q)) = dest_c_and(arena, cur) {
            parse_leaf(p)?;
            cur = q;
        } else {
            parse_leaf(cur)?;
            break;
        }
    }
    Ok(CheckerDomain { accepted, rejected })
}

fn check_prog2_domain_counts_and_digest(
    domain: &CheckerDomain,
    expected_accepted: u32,
    expected_rejected: u32,
    expected_digest: Hash,
) -> Result<(), ObligationError> {
    if domain.accepted.len() != expected_accepted as usize
        || domain.rejected.len() != expected_rejected as usize
    {
        return Err(ObligationError::DomainMismatch(format!(
            "Prog2 domain case count ({}, {}) != expected ({expected_accepted}, {expected_rejected})",
            domain.accepted.len(),
            domain.rejected.len()
        )));
    }
    if expected_accepted.saturating_add(expected_rejected) < 2 {
        return Err(ObligationError::DomainMismatch(
            "Prog2 FiniteDomain requires at least 2 cases (singleton witness rejected)".to_owned(),
        ));
    }
    let actual_digest = hash_checker_domain(domain);
    if actual_digest != expected_digest {
        return Err(ObligationError::DomainMismatch(format!(
            "Prog2 domain digest {} != expected {}",
            to_hex(&actual_digest),
            to_hex(&expected_digest)
        )));
    }
    Ok(())
}

fn sanitize_field(s: &str) -> String {
    s.replace([';', '=', '\n', '\r'], "_")
}

fn push_len_bytes(buf: &mut Vec<u8>, bytes: &[u8]) {
    buf.extend_from_slice(&(bytes.len() as u64).to_le_bytes());
    buf.extend_from_slice(bytes);
}

fn push_opt_u32(buf: &mut Vec<u8>, v: Option<u32>) {
    match v {
        Some(x) => {
            buf.push(1);
            buf.extend_from_slice(&x.to_le_bytes());
        }
        None => buf.push(0),
    }
}

fn push_opt_u64(buf: &mut Vec<u8>, v: Option<u64>) {
    match v {
        Some(x) => {
            buf.push(1);
            buf.extend_from_slice(&x.to_le_bytes());
        }
        None => buf.push(0),
    }
}

fn push_opt_hash(buf: &mut Vec<u8>, v: Option<Hash>) {
    match v {
        Some(h) => {
            buf.push(1);
            buf.extend_from_slice(&h);
        }
        None => buf.push(0),
    }
}

fn write_opt_u32(out: &mut String, key: &str, v: Option<u32>) {
    if let Some(x) = v {
        let _ = write!(out, ";{key}={x}");
    }
}

fn write_opt_u64(out: &mut String, key: &str, v: Option<u64>) {
    if let Some(x) = v {
        let _ = write!(out, ";{key}={x}");
    }
}

fn write_opt_hash(out: &mut String, key: &str, v: Option<Hash>) {
    if let Some(h) = v {
        let _ = write!(out, ";{key}={}", to_hex(&h));
    }
}

/// Obligation verifying an arbitrary-trace `UniversalTraceRefinement` archive
/// theorem (e.g. `seats_ref_trace_refines`, `seats_bitset_trace_refines`, or
/// `seats_live_migration_refines`) together with its required trace-induction
/// dependencies.
///
/// Explicitly rejects `FiniteDomain` (such as 128 single-step `WasmEval`
/// checks alone) from discharging a `UniversalTraceRefinement` claim.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UniversalTraceRefinementObligation {
    pub contract_id: String,
    pub expected_thm_hash: Hash,
    pub required_induction_deps: Vec<Hash>,
    pub wasm_byte_bridge_theorems: Vec<Hash>,
}

impl UniversalTraceRefinementObligation {
    pub fn verify(
        &self,
        core: &Core,
        offered_scope: ProofScope,
        offered_thm_hash: Hash,
    ) -> Result<Hash, ObligationError> {
        if !offered_scope.satisfies(ProofScope::UniversalTraceRefinement) {
            return Err(ObligationError::ScopeMismatch {
                offered: offered_scope,
                required: ProofScope::UniversalTraceRefinement,
            });
        }
        if offered_thm_hash != self.expected_thm_hash {
            return Err(ObligationError::ConclusionHashMismatch {
                role: "universal_trace_refinement",
                expected: self.expected_thm_hash,
                actual: offered_thm_hash,
            });
        }
        let entry = core
            .by_thm(&offered_thm_hash)
            .ok_or(ObligationError::MissingTheorem {
                role: "universal_trace_refinement",
                expected: offered_thm_hash,
            })?;
        verify_entry_foundational_and_closed(core, entry, "universal_trace_refinement")?;
        if self.required_induction_deps.is_empty() {
            return Err(ObligationError::DomainMismatch(
                "UniversalTraceRefinement requires at least one trace-induction dependency theorem"
                    .to_owned(),
            ));
        }
        for &dep in &self.required_induction_deps {
            let dep_entry = core.by_thm(&dep).ok_or(ObligationError::MissingTheorem {
                role: "universal_trace_refinement_dep",
                expected: dep,
            })?;
            verify_entry_foundational_and_closed(
                core,
                dep_entry,
                "universal_trace_refinement_dep",
            )?;
            if !entry.used_thms.contains(&dep) {
                return Err(ObligationError::DomainMismatch(format!(
                    "theorem {} does not depend on trace-induction theorem {}",
                    to_hex(&offered_thm_hash),
                    to_hex(&dep)
                )));
            }
        }
        for &bridge in &self.wasm_byte_bridge_theorems {
            let bridge_entry = core.by_thm(&bridge).ok_or(ObligationError::MissingTheorem {
                role: "wasm_byte_bridge",
                expected: bridge,
            })?;
            verify_entry_foundational_and_closed(core, bridge_entry, "wasm_byte_bridge")?;
        }
        let prob_thms = collect_probabilistic_thm_hashes_from_core(core);
        if !prob_thms.is_empty() {
            verify_deductive_thm_isolation(core, offered_thm_hash, &prob_thms).map_err(|e| {
                match e {
                    RiskLedgerError::DeductiveContamination {
                        deductive_thm,
                        probabilistic_thm,
                    } => ObligationError::ProbabilisticContamination {
                        deductive_thm,
                        probabilistic_thm,
                    },
                    other => ObligationError::RelationshipMismatch(other.to_string()),
                }
            })?;
        }
        Ok(offered_thm_hash)
    }
}

/// Tags an admitted theorem in `core`'s score log as belonging to `ProofScope::ProbabilisticBound`,
/// preventing any deductive (`eps = 0`) obligation or `RefThm` chain from citing it.
pub fn tag_probabilistic_theorem_in_core(
    core: &mut Core,
    thm_hash: Hash,
    max_eps_neg_log2: u16,
    label: &str,
) -> Result<(), ObligationError> {
    if max_eps_neg_log2 == 0 {
        return Err(ObligationError::ScopeMismatch {
            offered: ProofScope::ProbabilisticBound { max_eps_neg_log2 },
            required: ProofScope::ProbabilisticBound {
                max_eps_neg_log2: 1,
            },
        });
    }
    if core.by_thm(&thm_hash).is_none() {
        return Err(ObligationError::MissingTheorem {
            role: "probabilistic_tag",
            expected: thm_hash,
        });
    }
    let clean_label = sanitize_field(label);
    let rec = ScoreRecord {
        module_hash: thm_hash,
        split: PROBABILISTIC_THM_TAG_SPLIT.to_owned(),
        solved: u64::from(max_eps_neg_log2),
        total: 0,
        search_fuel: 0,
        cert_prod_fuel: 0,
        check_fuel: 0,
        archive_fuel: 0,
        install_fuel: 0,
        wall_ns: 0,
        note: format!(
            "scope=ProbabilisticBound({max_eps_neg_log2});thm={};label={clean_label}",
            to_hex(&thm_hash)
        ),
    };
    core.record_score(rec)
        .map_err(|e| ObligationError::InvalidPersisted(format!("record probabilistic tag: {e}")))
}

/// Scans `core`'s persisted score/audit log for all theorem hashes admitted or tagged
/// under `ProofScope::ProbabilisticBound`.
pub fn collect_probabilistic_thm_hashes_from_core(core: &Core) -> BTreeSet<Hash> {
    let mut out = BTreeSet::new();
    let Ok(scores) = core.scores() else {
        return out;
    };
    for score in &scores {
        if score.split == PROBABILISTIC_THM_TAG_SPLIT {
            out.insert(score.module_hash);
            for part in score.note.split(';') {
                if let Some((k, v)) = part.split_once('=') {
                    if k == "thm" {
                        if let Some(h) = from_hex(v) {
                            out.insert(h);
                        }
                    }
                }
            }
            continue;
        }
        if score.split != crate::activate::ACTIVATION_AUDIT_SPLIT {
            continue;
        }
        let mut is_prob_record = false;
        let mut record_thms = Vec::new();
        for part in score.note.split(';') {
            let Some((k, v)) = part.split_once('=') else {
                continue;
            };
            match k {
                "act_mode" if v == "probabilistic_promotion" => {
                    is_prob_record = true;
                }
                "scope" if v.starts_with("ProbabilisticBound(") => {
                    is_prob_record = true;
                }
                "rl_snd_thm" | "rl_bnd_thm" | "rl_eval_thm" if v != "none" => {
                    if let Some(h) = from_hex(v) {
                        out.insert(h);
                    }
                }
                "exp_thm" | "exp_impl" | "spec_hash" if v != "none" => {
                    if let Some(h) = from_hex(v) {
                        record_thms.push(h);
                    }
                }
                _ => {}
            }
        }
        if is_prob_record {
            out.extend(record_thms);
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use archive_prelude::admit_prelude;
    use holw_core::core::Core;
    use holw_core::hol::{HolArena, TermKind};
    use holw_core::relation::Relationship;
    use holw_core::sha256::Hash;
    use holw_core::wasm::{eval_module_bytes, parse_det_wasm, Val, VmOutcome};
    use holw_sdk::{mk_eval_eq_term, ProofBuilder, WasmBuilder};
    use mini_rust_to_wasm::{
        admit_eq_checker_spec, compile_file_to_wasm, load_eq_checker_spec,
        prove_single_eq_checker_obligation, CheckerDomain,
    };

    use super::{
        expected_encoded_trace_spec_def_hash, EncodedTraceObligationSpec, Obligation,
        ObligationError, ProofScope, WasmAbi, C_STORE_TRACE_SPEC,
    };
    use crate::domain::{training_pairs, CHECKER_FUEL};
    use crate::horizon::{certify_and_admit_checker, prepare_verification_domain, CertContext};

    fn dummy_narrow_const(val: i32) -> Vec<u8> {
        let mut wb = WasmBuilder::with_export("check");
        wb.i32_const(val);
        wb.finish_narrow_verified().expect("valid narrow wasm")
    }

    fn emit_mem_const(val: i32) -> Vec<u8> {
        let mut body = vec![0x00, 0x41];
        let mut v = val;
        loop {
            let b = (v & 0x7f) as u8;
            let sign = (b & 0x40) != 0;
            v >>= 7;
            let done = (v == 0 && !sign) || (v == -1 && sign);
            body.push(if done { b } else { b | 0x80 });
            if done {
                break;
            }
        }
        body.push(0x0b);

        let mut wasm = b"\0asm\x01\0\0\0".to_vec();
        wasm.extend_from_slice(&[1, 7, 1, 0x60, 2, 0x7f, 0x7f, 1, 0x7f]);
        wasm.extend_from_slice(&[3, 2, 1, 0]);
        wasm.extend_from_slice(&[5, 4, 1, 0x01, 1, 1]);
        let mut exp = vec![2, 3];
        exp.extend_from_slice(b"run");
        exp.extend_from_slice(&[0x00, 0, 6]);
        exp.extend_from_slice(b"memory");
        exp.extend_from_slice(&[0x02, 0]);
        wasm.push(7);
        wasm.push(exp.len() as u8);
        wasm.extend_from_slice(&exp);
        wasm.push(10);
        wasm.push((body.len() + 2) as u8);
        wasm.push(1);
        wasm.push(body.len() as u8);
        wasm.extend_from_slice(&body);
        wasm
    }

    fn admit_trace_spec_and_impl(
        core: &mut Core,
        spec_const_id: u32,
        wasm: &[u8],
        input_bytes: &[u8],
        expected_digest: u32,
    ) -> (Hash, Hash, u64, Hash) {
        let _ = admit_prelude(core).expect("prelude");
        let parsed = parse_det_wasm(wasm).expect("parse wasm");
        let run = eval_module_bytes(&parsed, input_bytes, 10_000);
        assert_eq!(run.outcome, VmOutcome::Ok(Some(Val::I32(expected_digest))));
        let mod_hash = core.put_wasm(wasm).expect("put wasm");

        let spec_holb = {
            let mut arena = HolArena::new();
            let ty_h = arena.ty_hash();
            let ty_u64 = arena.ty_u64();
            let m = arena.mk_bvar(1, ty_h);
            let f = arena.mk_bvar(0, ty_u64);
            let inp = arena.intern_bytes(input_bytes);
            let body = mk_eval_eq_term(
                &mut arena,
                m,
                inp,
                f,
                VmOutcome::Ok(Some(Val::I32(expected_digest))),
            );
            let abs_f = arena.mk_abs(ty_u64, body);
            let rhs = arena.mk_abs(ty_h, abs_f);
            let mut pb = ProofBuilder::new(&mut arena);
            pb.def_const(spec_const_id, 0, rhs);
            pb.encode_holb().expect("encode spec")
        };
        let spec_hash = core
            .admit(&spec_holb, Relationship::Theorem)
            .expect("admit spec")
            .thm_hash;

        let impl_holb = {
            let mut arena = HolArena::new();
            let ty_b = arena.ty_bool();
            let ty_h = arena.ty_hash();
            let ty_u64 = arena.ty_u64();
            let m_lit = arena.intern_term(TermKind::HashLit(mod_hash));
            let f_lit = arena.intern_term(TermKind::U64Lit(run.fuel_used));
            let inp = arena.intern_bytes(input_bytes);

            let m_bv = arena.mk_bvar(1, ty_h);
            let f_bv = arena.mk_bvar(0, ty_u64);
            let spec_body = mk_eval_eq_term(
                &mut arena,
                m_bv,
                inp,
                f_bv,
                VmOutcome::Ok(Some(Val::I32(expected_digest))),
            );
            let spec_abs_f = arena.mk_abs(ty_u64, spec_body);
            let spec_rhs = arena.mk_abs(ty_h, spec_abs_f);

            let body_m = mk_eval_eq_term(
                &mut arena,
                m_lit,
                inp,
                f_bv,
                VmOutcome::Ok(Some(Val::I32(expected_digest))),
            );
            let mid_abs = arena.mk_abs(ty_u64, body_m);
            let c = arena.mk_const(spec_const_id, Vec::new());
            let cm = arena.mk_app(c, m_lit);
            let spec_app = arena.mk_app(cm, f_lit);

            let mut pb = ProofBuilder::new(&mut arena);
            let sdef = pb.ref_thm(spec_hash);
            let rm = pb.refl(m_lit);
            let c1 = pb.mk_comb(sdef, rm);
            let b1 = pb.beta_reduce(spec_rhs, m_lit);
            let t1 = pb.trans(c1, b1);
            let rf = pb.refl(f_lit);
            let c2 = pb.mk_comb(t1, rf);
            let b2 = pb.beta_reduce(mid_abs, f_lit);
            let unfold = pb.trans(c2, b2);
            let ev = pb.wasm_eval(mod_hash, input_bytes.to_vec(), run.fuel_used);
            let fold = pb.sym(unfold, spec_app, ty_b);
            let _ = pb.eq_mp(fold, ev);
            pb.encode_holb().expect("encode impl")
        };
        let impl_thm = core
            .admit(
                &impl_holb,
                Relationship::Implements {
                    spec_hash,
                    module_hash: mod_hash,
                },
            )
            .expect("admit impl")
            .thm_hash;

        let rb_holb = {
            let mut arena = HolArena::new();
            let mut pb = ProofBuilder::new(&mut arena);
            let _ = pb.wasm_eval(mod_hash, input_bytes.to_vec(), run.fuel_used);
            pb.encode_holb().expect("encode rb")
        };
        let _ = core
            .admit(
                &rb_holb,
                Relationship::ResourceBound {
                    module_hash: mod_hash,
                    max_fuel: run.fuel_used,
                },
            )
            .expect("admit rb");

        (spec_hash, mod_hash, run.fuel_used, impl_thm)
    }

    #[test]
    fn proof_scopes_are_strictly_distinct_and_roundtrip() {
        for &a in &ProofScope::ALL {
            assert_eq!(ProofScope::parse(a.as_str()).expect("parse scope"), a);
            for &b in &ProofScope::ALL {
                assert_eq!(a.satisfies(b), a == b);
            }
        }
        assert!(ProofScope::ConcreteWitness.is_trace_only());
        assert!(!ProofScope::FiniteDomain.is_trace_only());
        assert!(!ProofScope::ConcreteWitness.satisfies(ProofScope::FiniteDomain));
        assert!(!ProofScope::FiniteDomain.satisfies(ProofScope::UniversalFunction));
        assert!(!ProofScope::FiniteDomain.satisfies(ProofScope::ReachableStateInvariant));
        assert!(!ProofScope::FiniteDomain.satisfies(ProofScope::UniversalTraceRefinement));
        assert!(!ProofScope::ConcreteWitness.satisfies(ProofScope::UniversalTraceRefinement));
    }

    #[test]
    fn rejects_mutated_trace_wrong_digest_undeclared_trace_only_and_wrong_abi() {
        let mut core = Core::in_memory();
        let wasm = emit_mem_const(77);
        let trace = b"trace-payload-v1";
        let (spec_hash, mod_hash, fuel, impl_thm) =
            admit_trace_spec_and_impl(&mut core, C_STORE_TRACE_SPEC, &wasm, trace, 77);

        let valid = Obligation::for_encoded_trace(EncodedTraceObligationSpec {
            contract_id: "store".to_owned(),
            abi: WasmAbi::Mem,
            spec_const_id: C_STORE_TRACE_SPEC,
            input_bytes: trace,
            expected_digest: 77,
            trace_only_declared: true,
            old_module_hash: None,
            old_fuel: None,
            candidate_module_hash: mod_hash,
            candidate_fuel: fuel,
            fuel_cap: 10_000,
        })
        .expect("build valid trace obligation");
        let verified = valid.verify(&core).expect("valid trace obligation passes");
        assert_eq!(verified.scope, ProofScope::ConcreteWitness);
        assert_eq!(verified.spec_hash, spec_hash);
        assert_eq!(verified.primary_thm_hash, impl_thm);

        let undeclared = Obligation::for_encoded_trace(EncodedTraceObligationSpec {
            contract_id: "store".to_owned(),
            abi: WasmAbi::Mem,
            spec_const_id: C_STORE_TRACE_SPEC,
            input_bytes: trace,
            expected_digest: 77,
            trace_only_declared: false,
            old_module_hash: None,
            old_fuel: None,
            candidate_module_hash: mod_hash,
            candidate_fuel: fuel,
            fuel_cap: 10_000,
        })
        .expect("build undeclared");
        assert!(matches!(
            undeclared.verify(&core),
            Err(ObligationError::UndeclaredTraceOnlyScope(_))
        ));

        let mutated_input = Obligation::for_encoded_trace(EncodedTraceObligationSpec {
            contract_id: "store".to_owned(),
            abi: WasmAbi::Mem,
            spec_const_id: C_STORE_TRACE_SPEC,
            input_bytes: b"trace-payload-v2",
            expected_digest: 77,
            trace_only_declared: true,
            old_module_hash: None,
            old_fuel: None,
            candidate_module_hash: mod_hash,
            candidate_fuel: fuel,
            fuel_cap: 10_000,
        })
        .expect("build mutated input");
        assert!(matches!(
            mutated_input.verify(&core),
            Err(ObligationError::MissingTheorem { role: "spec", .. })
        ));

        let mut forged_trace_digest = valid.clone();
        if let super::ObligationDomain::EncodedTrace {
            ref mut trace_digest,
            ..
        } = forged_trace_digest.domain
        {
            trace_digest[0] ^= 0xff;
        }
        assert!(matches!(
            forged_trace_digest.verify(&core),
            Err(ObligationError::DomainMismatch(_))
        ));

        let mutated_digest = Obligation::for_encoded_trace(EncodedTraceObligationSpec {
            contract_id: "store".to_owned(),
            abi: WasmAbi::Mem,
            spec_const_id: C_STORE_TRACE_SPEC,
            input_bytes: trace,
            expected_digest: 78,
            trace_only_declared: true,
            old_module_hash: None,
            old_fuel: None,
            candidate_module_hash: mod_hash,
            candidate_fuel: fuel,
            fuel_cap: 10_000,
        })
        .expect("build mutated digest");
        assert!(matches!(
            mutated_digest.verify(&core),
            Err(ObligationError::MissingTheorem { role: "spec", .. })
        ));

        let mut forged_obs_digest = valid.clone();
        if let super::ObligationDomain::EncodedTrace {
            ref mut expected_digest,
            ..
        } = forged_obs_digest.domain
        {
            *expected_digest = 78;
        }
        assert!(matches!(
            forged_obs_digest.verify(&core),
            Err(ObligationError::ObservationMismatch(_))
        ));

        let mut wrong_abi = valid.clone();
        wrong_abi.abi = WasmAbi::Narrow;
        assert!(matches!(
            wrong_abi.verify(&core),
            Err(ObligationError::AbiMismatch(_))
        ));

        let mut wrong_scope = valid.clone();
        wrong_scope.scope = ProofScope::FiniteDomain;
        assert!(matches!(
            wrong_scope.verify(&core),
            Err(ObligationError::ScopeMismatch {
                offered: ProofScope::ConcreteWitness,
                required: ProofScope::FiniteDomain
            })
        ));

        let other_mod = core.put_wasm(&emit_mem_const(77)).expect("same bytes");
        let other_wasm = emit_mem_const(99);
        let wrong_mod = core.put_wasm(&other_wasm).expect("put other mod");
        assert_eq!(other_mod, mod_hash);
        let mut wrong_mod_ob = valid.clone();
        wrong_mod_ob.candidate_module_hash = wrong_mod;
        assert!(matches!(
            wrong_mod_ob.verify(&core),
            Err(ObligationError::MissingTheorem { role: "implements", .. })
        ));

        let mut wrong_spec_ob = valid.clone();
        wrong_spec_ob.spec_hash =
            expected_encoded_trace_spec_def_hash(C_STORE_TRACE_SPEC, b"other", 77).unwrap();
        assert!(matches!(
            wrong_spec_ob.verify(&core),
            Err(ObligationError::MissingTheorem { role: "spec", .. })
        ));

        let narrow_mod = core.put_wasm(&dummy_narrow_const(77)).expect("put narrow");
        assert!(WasmAbi::Mem.verify_module_bytes(&core.get_wasm(&narrow_mod).unwrap()).is_err());
        assert!(WasmAbi::Narrow.verify_module_bytes(&core.get_wasm(&narrow_mod).unwrap()).is_ok());
    }

    #[test]
    fn rejects_singleton_witness_offered_as_full_prog2_domain() {
        let train = training_pairs();
        let spec_path = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../../archive/specs/eq_checker.rs");
        let v0_path = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../../archive/checkers/eq_checker_v0.rs");
        let spec = load_eq_checker_spec(&spec_path).expect("load spec");
        let v0_wasm = compile_file_to_wasm(&v0_path).expect("compile v0");

        let mut core = Core::in_memory();
        let prelude = admit_prelude(&mut core).expect("prelude");
        let spec_hash = admit_eq_checker_spec(&mut core, &spec).expect("admit spec");
        let prepared = prepare_verification_domain(&mut core, &train).expect("prepare domain");
        let v0_hash = core.put_wasm(&v0_wasm).expect("put v0");

        let first = prepared.domain.accepted[0];
        let singleton_holb = prove_single_eq_checker_obligation(
            &spec,
            v0_hash,
            first.lhs_hash,
            first.rhs_hash,
            &first.input_bytes,
            CHECKER_FUEL,
        )
        .expect("prove singleton");
        core.admit(
            &singleton_holb,
            Relationship::SoundChecker {
                checker_hash: v0_hash,
                spec_hash,
            },
        )
        .expect("core accepts structurally valid singleton SoundChecker");

        let singleton_domain = CheckerDomain {
            accepted: vec![first],
            rejected: Vec::new(),
        };
        assert!(matches!(
            Obligation::for_prog2_checker(&spec, singleton_domain, None, v0_hash, CHECKER_FUEL),
            Err(ObligationError::DomainMismatch(_))
        ));

        let full_ob = Obligation::for_prog2_checker(
            &spec,
            prepared.domain.clone(),
            None,
            v0_hash,
            CHECKER_FUEL,
        )
        .expect("build full domain obligation");
        assert!(matches!(
            full_ob.verify(&core),
            Err(ObligationError::MissingTheorem { role: "implements", .. })
        ));

        let ctx = CertContext {
            prelude: &prelude,
            spec: &spec,
            prepared: &prepared,
        };
        let verified_checker =
            certify_and_admit_checker(&mut core, &ctx, "v0".into(), v0_wasm, None)
                .expect("full domain certification");
        let checked = full_ob.verify(&core).expect("full domain obligation passes");
        assert_eq!(checked.scope, ProofScope::FiniteDomain);
        assert_eq!(checked.primary_thm_hash, verified_checker.sound_thm_hash);
    }

    #[test]
    fn rejects_seats_128_finite_step_checks_alone_for_universal_trace_refinement() {
        let mut core = Core::in_memory();
        let prelude = admit_prelude(&mut core).expect("prelude");
        let dummy_mod = core.put_wasm(&dummy_narrow_const(0)).expect("put dummy");

        let ref_cases: Vec<(u32, u32)> = (0..128u32).map(|i| (i, i)).collect();
        let bitset_cases: Vec<(u32, u32)> = (0..128u32).map(|i| (i, i)).collect();
        let seats_128 = Obligation::for_seats(super::SeatsObligationSpec {
            ref_cases: &ref_cases,
            bitset_cases: &bitset_cases,
            old_module_hash: None,
            old_fuel: None,
            candidate_module_hash: dummy_mod,
            candidate_fuel: 64,
            fuel_cap: 64,
            migration_required: false,
            migration: None,
        })
        .expect("build 128-case Seats FiniteDomain obligation");

        // 1. A 128-step FiniteDomain obligation cannot satisfy UniversalTraceRefinement.
        assert_eq!(seats_128.scope, ProofScope::FiniteDomain);
        assert!(matches!(
            seats_128.check_required_scope(ProofScope::UniversalTraceRefinement),
            Err(ObligationError::ScopeMismatch {
                offered: ProofScope::FiniteDomain,
                required: ProofScope::UniversalTraceRefinement
            })
        ));

        // 2. Relabeling a SeatsFinite128 obligation as UniversalTraceRefinement fails scope policy.
        let mut relabeled = seats_128.clone();
        relabeled.scope = ProofScope::UniversalTraceRefinement;
        assert!(matches!(
            relabeled.verify(&core),
            Err(ObligationError::ScopeMismatch {
                offered: ProofScope::FiniteDomain,
                required: ProofScope::UniversalTraceRefinement
            })
        ));

        // 3. UniversalTraceRefinementObligation rejects FiniteDomain scope and missing induction deps.
        let utr = super::UniversalTraceRefinementObligation {
            contract_id: "seats".to_owned(),
            expected_thm_hash: prelude.refs.truth,
            required_induction_deps: vec![prelude.refs.and_def],
            wasm_byte_bridge_theorems: Vec::new(),
        };
        assert!(matches!(
            utr.verify(&core, ProofScope::FiniteDomain, prelude.refs.truth),
            Err(ObligationError::ScopeMismatch {
                offered: ProofScope::FiniteDomain,
                required: ProofScope::UniversalTraceRefinement
            })
        ));
        assert!(matches!(
            utr.verify(&core, ProofScope::UniversalTraceRefinement, prelude.refs.truth),
            Err(ObligationError::DomainMismatch(_))
        ));
    }
}
