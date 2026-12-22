//! Stage 5 Milestone 1 — `PR-56` (`zone=archive-proofs`):
//! Self-hosted compiler part 2: **`part check`** (`wrela-self-check`, `0x3025_xxxx`).
//!
//! - All 5 locked `CK5R`/`CK5O` ops (`CHECK_CONTRACT`, `EXTRACT_GOALS`,
//!   `STITCH_PROOF` with exact 37-op MP gadget, `VERIFY_SALIENCE_AND_EXAMPLES`, `SUBMIT_CLAIM`)
//! - Automatic spec-cached `wrela probe` (bounded solver + native `PosixDisk`/`NetChaos` DST,
//!   inline `witness`/`forbid`, vacuity/dead/degenerate/Differential-Ambiguity/deadlock errors,
//!   top 3–5 plain-English `"Surprising Allowed Behaviors"` boundary stories + `--strict`)
//! - Typed `FailureKind` compact dossiers (`<= 50` formatted lines, dual `--json` & `--prose`)
//! - Standalone zero-import DetWasm `CK5R`/`CK5O` module (`mask = 0x00B8`, `NoHoleReachesCore`)
//! - Live `0x07` `SeedCore` (`core/seed/build/holw-seed`) proofs in `0x3025_xxxx` + cold replay.

#![forbid(unsafe_code)]

pub mod dossier;
pub mod holes;
pub mod mir2;
pub mod ops;
pub mod probe;
pub mod proofs;
pub mod wasm_part;
pub mod wire;

pub use dossier::{FailureDossier, FailureKind, MAX_DOSSIER_LINES};
pub use holes::{
    decode_hld2, encode_hld2, extract_goals, stitch_proof, GoalsReport, Hld2Draft, Hld2Record,
    HoleError, HoleOp, StitchedProof,
};
pub use mir2::{MirMachine, ProjectDefaults, SafeLaw};
pub use ops::{
    build_check_contract_body, build_extract_goals_body, build_stitch_proof_body,
    build_submit_claim_body, build_verify_salience_body, EffectHost, ExampleRowCandidate,
    LiveSeedHost, PartCheckEngine, SalienceCandidate,
};
pub use probe::{run_probe, ProbeCache, ProbeConfig, ProbeReport, SurprisingBehavior};
pub use proofs::{
    admit_and_verify_part_check_proofs, generate_part_check_0x3025_hol, PartCheckProofBundle,
};
pub use wasm_part::{emit_part_check_detwasm, PartCheckWasmRunner};
pub use wire::{
    Ck5Request, Ck5Response, W5EffectFrame, W5InputFrame, WireError, OP_CHECK_CONTRACT,
    OP_EXTRACT_GOALS, OP_STITCH_PROOF, OP_SUBMIT_CLAIM, OP_VERIFY_SALIENCE_AND_EXAMPLES,
    PART_ABI_VERSION, PART_CHECK_MASK, PART_ID_CHECK,
};
