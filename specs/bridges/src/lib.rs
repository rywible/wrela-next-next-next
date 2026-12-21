#![forbid(unsafe_code)]

//! Audited reflection bridge specifications pinned by `core/src/pins.rs`.
//!
//! This crate depends solely on `holw-core` and holds the canonical constant IDs,
//! type IDs, pinned closure digests, data schemas, and HOL-W term builders for
//! `Prov_HOLW` / `WCHK` (`prov_holw`) and `SwitchGateBase` / `C_SW_EVAL_ROLLOUT`
//! (`rollout`). All derived proofs remain in untrusted `archive/theories/`.

pub mod prov_holw;
pub mod rollout;
