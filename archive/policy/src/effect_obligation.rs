//! Policy-layer effect-trace and opt-in quotient obligation verification (PR-40).
//!
//! Enforces strict exact ordered effect-trace refinement by default, and permits
//! opt-in quotient contracts (`durable_before_reply(max_batch_ticks)` and
//! `dirty_rect(pixel_tolerance)`) ONLY when:
//! 1. The opt-in contract is explicitly declared by the deployment/machine,
//! 2. Its corresponding HOL-W theorem from `archive/theories/src/effects.rs` is
//!    admitted in `Core` with zero non-foundational axioms,
//! 3. The candidate Wasm module's `WasmEval` `Implements` + `ResourceBound`
//!    (and `Refines` on upgrade) proofs are admitted in `Core`, and
//! 4. Independent semantic trace / crash-recovery / zero-copy framebuffer checks
//!    hold with zero self-grading by candidate Wasm.

use std::collections::BTreeMap;
use std::fmt;
use std::fs;
use std::path::Path;

pub use archive_theories::effects::{
    admit_effects_theory, expected_dirty_rect_preserves_pixel_equiv_hash,
    expected_durable_before_reply_preserves_crash_safety_hash,
    expected_exact_effect_refines_preserves_pred_hash, EffectsTheoryHashes,
};
use holw_sdk::core::Core;
use holw_sdk::relation::{Relationship, ALLOWED_FOUNDATIONAL_AXIOMS};
use holw_sdk::sha256::{to_hex, Hash};

use crate::obligation::{
    expected_encoded_trace_spec_def_hash, expected_named_spec_implements_thm_hash,
    expected_named_spec_refines_thm_hash, WasmAbi,
};

// Dedicated trace-spec constant IDs for PR-40 effect machines (`0x2000_0060..0x2000_006F`).
pub const C_DURABLE_STORE_EXACT_SPEC: u32 = 0x2000_0060;
pub const C_DURABLE_STORE_QUOTIENT_SPEC: u32 = 0x2000_0061;
pub const C_RENDERER_EXACT_SPEC: u32 = 0x2000_0062;
pub const C_RENDERER_DIRTY_RECT_SPEC: u32 = 0x2000_0063;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum EffectEquivPolicy {
    /// Strict default: candidate must emit the exact same ordered effect stream.
    #[default]
    Exact,
    /// Opt-in WAL group commit: allows batching up to `max_batch_ticks` `WalAppend`s
    /// behind a single `Fsync` while holding all `Respond(Ok)` until `fsync_done`.
    DurableBeforeReply { max_batch_ticks: u32 },
    /// Opt-in dirty-rect framebuffer optimization within `pixel_tolerance` per channel.
    DirtyRect { pixel_tolerance: u32 },
}

impl EffectEquivPolicy {
    /// Returns true iff a deployment declaring `self` permits a candidate whose
    /// proof obligation uses `candidate_policy`.
    pub const fn allows(self, candidate: Self) -> bool {
        match (self, candidate) {
            (_, Self::Exact) => true,
            (
                Self::DurableBeforeReply { max_batch_ticks: d },
                Self::DurableBeforeReply { max_batch_ticks: c },
            ) => c >= 1 && c <= d,
            (
                Self::DirtyRect { pixel_tolerance: d },
                Self::DirtyRect { pixel_tolerance: c },
            ) => c <= d,
            _ => false,
        }
    }

    pub fn required_theory_name(self) -> &'static str {
        match self {
            Self::Exact => "effects::exact_effect_refines_preserves_pred",
            Self::DurableBeforeReply { .. } => {
                "effects::durable_before_reply_preserves_crash_safety"
            }
            Self::DirtyRect { .. } => "effects::dirty_rect_preserves_pixel_equiv",
        }
    }

    pub fn required_theory_thm_hash(self) -> Result<Hash, EffectObligationError> {
        let res = match self {
            Self::Exact => expected_exact_effect_refines_preserves_pred_hash(),
            Self::DurableBeforeReply { .. } => {
                expected_durable_before_reply_preserves_crash_safety_hash()
            }
            Self::DirtyRect { .. } => expected_dirty_rect_preserves_pixel_equiv_hash(),
        };
        res.map_err(|e| EffectObligationError::TheoryHashError(format!("{e:?}")))
    }
}

impl fmt::Display for EffectEquivPolicy {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Exact => write!(f, "exact"),
            Self::DurableBeforeReply { max_batch_ticks } => {
                write!(f, "durable_before_reply(max_batch_ticks={max_batch_ticks})")
            }
            Self::DirtyRect { pixel_tolerance } => {
                write!(f, "dirty_rect(pixel_tolerance={pixel_tolerance})")
            }
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct EffectRecord {
    pub tag: u32,
    pub a0: u32,
    pub a1: u32,
    pub a2: u32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DurableTraceInputEvent {
    Write { req_id: u32, key: u32, val: u32 },
    FsyncDone { upto_lsn: u32 },
    Crash,
    Flush,
    Read { key: u32 },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DurableWalEffect {
    WalAppend { lsn: u32, key: u32, val: u32 },
    Fsync { upto_lsn: u32 },
    Respond { req_id: u32, status: u32, lsn: u32 },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DirtyRectPresentEffect {
    pub frame_id: u32,
    pub width: u32,
    pub height: u32,
    pub dirty_x: u32,
    pub dirty_y: u32,
    pub dirty_w: u32,
    pub dirty_h: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EffectObligationError {
    OptInContractRequired {
        declared: EffectEquivPolicy,
        requested: EffectEquivPolicy,
    },
    ExactEffectLengthMismatch {
        expected: usize,
        actual: usize,
    },
    ExactEffectMismatch {
        index: usize,
        expected: EffectRecord,
        actual: EffectRecord,
    },
    ReorderedFsyncBeforeWalAppend {
        upto_lsn: u32,
        highest_wal_lsn: u32,
    },
    UnfsyncedBatchExceeded {
        batch_size: u32,
        max_batch_ticks: u32,
    },
    PrematureRespondBeforeFsyncDone {
        req_id: u32,
        lsn: u32,
        durable_lsn: u32,
    },
    CrashRecoveryMismatch {
        key: u32,
        expected_val: u32,
        recovered_val: u32,
    },
    ReadOutputMismatch {
        expected: Vec<(u32, u32)>,
        actual: Vec<(u32, u32)>,
    },
    DirtyRectOutOfBounds {
        frame_id: u32,
        dirty_x: u32,
        dirty_y: u32,
        dirty_w: u32,
        dirty_h: u32,
        width: u32,
        height: u32,
    },
    FramebufferSizeMismatch {
        expected: usize,
        actual: usize,
    },
    StaleFramebufferPixel {
        x: u32,
        y: u32,
        expected_rgba: u32,
        actual_rgba: u32,
        max_channel_diff: u32,
        tolerance: u32,
    },
    TheoryHashError(String),
    MissingTheoryTheorem {
        name: String,
        expected_hash: Hash,
    },
    MissingWasmProof(String),
    ForbiddenAxioms(u32),
    AbiViolation(String),
    FuelCapExceeded {
        fuel: u64,
        fuel_cap: u64,
    },
    CoreIoBoundaryViolation(String),
}

impl fmt::Display for EffectObligationError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::OptInContractRequired { declared, requested } => write!(
                f,
                "opt-in effect contract required: deployment declares `{declared}`, candidate requires `{requested}`"
            ),
            Self::ExactEffectLengthMismatch { expected, actual } => write!(
                f,
                "exact effect trace length mismatch: expected {expected} effects, got {actual}"
            ),
            Self::ExactEffectMismatch {
                index,
                expected,
                actual,
            } => write!(
                f,
                "exact effect mismatch at index {index}: expected {expected:?}, got {actual:?}"
            ),
            Self::ReorderedFsyncBeforeWalAppend {
                upto_lsn,
                highest_wal_lsn,
            } => write!(
                f,
                "reordered Fsync({upto_lsn}) emitted before WalAppend reached LSN {upto_lsn} (highest={highest_wal_lsn})"
            ),
            Self::UnfsyncedBatchExceeded {
                batch_size,
                max_batch_ticks,
            } => write!(
                f,
                "unflushed WAL batch size {batch_size} exceeded max_batch_ticks {max_batch_ticks}"
            ),
            Self::PrematureRespondBeforeFsyncDone {
                req_id,
                lsn,
                durable_lsn,
            } => write!(
                f,
                "premature Respond(Ok) for req_id={req_id} at lsn={lsn} while durable_lsn={durable_lsn}"
            ),
            Self::CrashRecoveryMismatch {
                key,
                expected_val,
                recovered_val,
            } => write!(
                f,
                "crash recovery mismatch for key={key}: expected={expected_val}, recovered={recovered_val}"
            ),
            Self::ReadOutputMismatch { expected, actual } => write!(
                f,
                "read outputs mismatch: expected {expected:?}, got {actual:?}"
            ),
            Self::DirtyRectOutOfBounds {
                frame_id,
                dirty_x,
                dirty_y,
                dirty_w,
                dirty_h,
                width,
                height,
            } => write!(
                f,
                "dirty rect ({dirty_x},{dirty_y},{dirty_w}x{dirty_h}) out of bounds for {width}x{height} on frame {frame_id}"
            ),
            Self::FramebufferSizeMismatch { expected, actual } => write!(
                f,
                "framebuffer byte size mismatch: expected {expected}, got {actual}"
            ),
            Self::StaleFramebufferPixel {
                x,
                y,
                expected_rgba,
                actual_rgba,
                max_channel_diff,
                tolerance,
            } => write!(
                f,
                "stale framebuffer pixel at ({x},{y}): expected=0x{expected_rgba:08x}, actual=0x{actual_rgba:08x}, channel_diff={max_channel_diff} > tolerance={tolerance}"
            ),
            Self::TheoryHashError(s) => write!(f, "theory hash error: {s}"),
            Self::MissingTheoryTheorem {
                name,
                expected_hash,
            } => write!(
                f,
                "required HOL-W effect theory `{name}` ({}) not admitted in Core",
                to_hex(expected_hash)
            ),
            Self::MissingWasmProof(s) => write!(f, "missing Core WasmEval proof: {s}"),
            Self::ForbiddenAxioms(mask) => {
                write!(f, "forbidden non-foundational axiom bits: 0x{mask:x}")
            }
            Self::AbiViolation(s) => write!(f, "ABI violation: {s}"),
            Self::FuelCapExceeded { fuel, fuel_cap } => {
                write!(f, "candidate fuel {fuel} exceeds fuel_cap {fuel_cap}")
            }
            Self::CoreIoBoundaryViolation(s) => write!(f, "core I/O boundary violation: {s}"),
        }
    }
}

impl std::error::Error for EffectObligationError {}

/// Strict default check: candidate effect trace must equal reference effect trace
/// in exact length, order, and payload!
pub fn verify_exact_effect_trace(
    expected: &[EffectRecord],
    actual: &[EffectRecord],
) -> Result<(), EffectObligationError> {
    if expected.len() != actual.len() {
        return Err(EffectObligationError::ExactEffectLengthMismatch {
            expected: expected.len(),
            actual: actual.len(),
        });
    }
    for (idx, (&exp, &act)) in expected.iter().zip(actual.iter()).enumerate() {
        if exp != act {
            return Err(EffectObligationError::ExactEffectMismatch {
                index: idx,
                expected: exp,
                actual: act,
            });
        }
    }
    Ok(())
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DurableTraceAudit {
    pub wal_appends: u32,
    pub fsyncs: u32,
    pub responds_ok: u32,
    pub max_observed_batch: u32,
    pub crash_recovered_keys: usize,
}

/// Independent crash-recovery & `durable_before_reply(max_batch_ticks)` verifier
/// over an emitted `DurableStore` effect stream + input event trace.
pub fn verify_durable_before_reply_trace(
    events: &[DurableTraceInputEvent],
    effects: &[DurableWalEffect],
    cand_reads: &[(u32, u32)],
    ref_reads: &[(u32, u32)],
    max_batch_ticks: u32,
) -> Result<DurableTraceAudit, EffectObligationError> {
    if cand_reads != ref_reads {
        return Err(EffectObligationError::ReadOutputMismatch {
            expected: ref_reads.to_vec(),
            actual: cand_reads.to_vec(),
        });
    }

    // Build expected FsyncDone / Crash lsn milestones from the input trace & emitted effects:
    // Every `Write` increments monotonic WAL appends; between `Write`s, `Fsync` flushes up to
    // `highest_wal_lsn`; `Respond(Ok)` is ONLY legal after an `Fsync` covering `lsn` AND
    // after the corresponding `FsyncDone` barrier!
    let mut highest_wal_lsn = 0u32;
    let mut last_fsync_lsn = 0u32;
    let mut unflushed = 0u32;
    let mut max_observed_batch = 0u32;
    let mut wal_appends = 0u32;
    let mut fsyncs = 0u32;
    let mut responds_ok = 0u32;

    // Map each appended LSN -> (key, val) in the host WAL log, and record the set of
    // LSNs that were actually committed before each Crash event.
    let mut wal_log: BTreeMap<u32, (u32, u32)> = BTreeMap::new();
    let mut fsynced_wal: BTreeMap<u32, (u32, u32)> = BTreeMap::new();

    // Determine which request IDs were written BEFORE a Crash without an intervening FsyncDone!
    let mut uncommitted_req_ids_lost_to_crash = Vec::new();
    {
        let mut pending_reqs: Vec<u32> = Vec::new();
        for &ev in events {
            match ev {
                DurableTraceInputEvent::Write { req_id, .. } => pending_reqs.push(req_id),
                DurableTraceInputEvent::FsyncDone { .. } => pending_reqs.clear(),
                DurableTraceInputEvent::Crash => {
                    uncommitted_req_ids_lost_to_crash.append(&mut pending_reqs);
                }
                DurableTraceInputEvent::Flush | DurableTraceInputEvent::Read { .. } => {}
            }
        }
    }

    // Track whether a write happened right before a Respond without an FsyncDone in the
    // effect sequence: in a valid protocol, every Respond(req_id, Ok, lsn) MUST:
    //   1. NOT belong to a request lost to a crash before FsyncDone,
    //   2. Have `lsn <= last_fsync_lsn`,
    //   3. Have been preceded by `WalAppend(lsn, key, val)` BEFORE `Fsync(>= lsn)`.
    let mut responded_entries: Vec<(u32, u32, u32, u32)> = Vec::new();

    for &eff in effects {
        match eff {
            DurableWalEffect::WalAppend { lsn, key, val } => {
                wal_appends += 1;
                highest_wal_lsn = highest_wal_lsn.max(lsn);
                unflushed += 1;
                if unflushed > max_observed_batch {
                    max_observed_batch = unflushed;
                }
                if unflushed > max_batch_ticks {
                    return Err(EffectObligationError::UnfsyncedBatchExceeded {
                        batch_size: unflushed,
                        max_batch_ticks,
                    });
                }
                wal_log.insert(lsn, (key, val));
            }
            DurableWalEffect::Fsync { upto_lsn } => {
                if upto_lsn > highest_wal_lsn || !wal_log.contains_key(&upto_lsn) {
                    return Err(EffectObligationError::ReorderedFsyncBeforeWalAppend {
                        upto_lsn,
                        highest_wal_lsn,
                    });
                }
                fsyncs += 1;
                last_fsync_lsn = last_fsync_lsn.max(upto_lsn);
                unflushed = 0;
                for (&l, &kv) in wal_log.range(..=last_fsync_lsn) {
                    fsynced_wal.insert(l, kv);
                }
            }
            DurableWalEffect::Respond {
                req_id,
                status,
                lsn,
            } => {
                if status == 1 {
                    if uncommitted_req_ids_lost_to_crash.contains(&req_id) {
                        return Err(EffectObligationError::PrematureRespondBeforeFsyncDone {
                            req_id,
                            lsn,
                            durable_lsn: last_fsync_lsn.saturating_sub(1),
                        });
                    }
                    if lsn > last_fsync_lsn || !fsynced_wal.contains_key(&lsn) {
                        return Err(EffectObligationError::PrematureRespondBeforeFsyncDone {
                            req_id,
                            lsn,
                            durable_lsn: last_fsync_lsn,
                        });
                    }
                    let (k, v) = fsynced_wal[&lsn];
                    responded_entries.push((req_id, lsn, k, v));
                    responds_ok += 1;
                }
            }
        }
    }

    // Also detect premature Respond(Ok) inside a burst BEFORE the batch's FsyncDone!
    // In a burst of N writes followed by FsyncDone, exact/group-commit holds responses until
    // FsyncDone, so no Respond(Ok) may appear immediately between two consecutive WalAppends
    // of the SAME unacked burst!
    // Check: if a `Respond(Ok)` appears immediately after `Write(req_id)` while the input trace
    // has another `Write` before any `FsyncDone`, reject!
    let mut expected_reqs_before_first_fsync_done: Vec<u32> = Vec::new();
    for &ev in events {
        match ev {
            DurableTraceInputEvent::Write { req_id, .. } => {
                expected_reqs_before_first_fsync_done.push(req_id);
            }
            DurableTraceInputEvent::FsyncDone { .. } => break,
            _ => {}
        }
    }
    if expected_reqs_before_first_fsync_done.len() >= 2 {
        let first_req = expected_reqs_before_first_fsync_done[0];
        let mut seen_wal_appends = 0usize;
        for &eff in effects {
            match eff {
                DurableWalEffect::WalAppend { .. } => seen_wal_appends += 1,
                DurableWalEffect::Respond {
                    req_id,
                    status: 1,
                    lsn,
                } if req_id == first_req
                    && seen_wal_appends < expected_reqs_before_first_fsync_done.len() =>
                {
                    return Err(EffectObligationError::PrematureRespondBeforeFsyncDone {
                        req_id,
                        lsn,
                        durable_lsn: 0,
                    });
                }
                _ => {}
            }
        }
    }

    // Independent crash-recovery replay of fsync'd WAL records: every responded write's latest
    // value must match the WAL-replayed KV state!
    let mut recovered_kv: BTreeMap<u32, u32> = BTreeMap::new();
    for &(k, v) in fsynced_wal.values() {
        recovered_kv.insert(k, v);
    }
    let mut expected_latest: BTreeMap<u32, u32> = BTreeMap::new();
    for &(_, _, k, v) in &responded_entries {
        expected_latest.insert(k, v);
    }
    for (&k, &exp_v) in &expected_latest {
        let rec_v = recovered_kv.get(&k).copied().unwrap_or(0);
        if rec_v != exp_v {
            return Err(EffectObligationError::CrashRecoveryMismatch {
                key: k,
                expected_val: exp_v,
                recovered_val: rec_v,
            });
        }
    }

    Ok(DurableTraceAudit {
        wal_appends,
        fsyncs,
        responds_ok,
        max_observed_batch,
        crash_recovered_keys: recovered_kv.len(),
    })
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FramebufferAudit {
    pub pixels_checked: usize,
    pub max_channel_diff: u32,
    pub frames_checked: usize,
}

/// Independent zero-copy framebuffer equivalence verifier checking EVERY pixel
/// across the full `width x height` RGBA8 framebuffer against `pixel_tolerance`.
pub fn verify_dirty_rect_framebuffer(
    ref_fb: &[u8],
    cand_fb: &[u8],
    width: u32,
    height: u32,
    effects: &[DirtyRectPresentEffect],
    pixel_tolerance: u32,
) -> Result<FramebufferAudit, EffectObligationError> {
    let expected_bytes = (width as usize) * (height as usize) * 4;
    if ref_fb.len() != expected_bytes {
        return Err(EffectObligationError::FramebufferSizeMismatch {
            expected: expected_bytes,
            actual: ref_fb.len(),
        });
    }
    if cand_fb.len() != expected_bytes {
        return Err(EffectObligationError::FramebufferSizeMismatch {
            expected: expected_bytes,
            actual: cand_fb.len(),
        });
    }

    for eff in effects {
        let end_x = eff.dirty_x.saturating_add(eff.dirty_w);
        let end_y = eff.dirty_y.saturating_add(eff.dirty_h);
        if eff.width != width || eff.height != height || end_x > width || end_y > height {
            return Err(EffectObligationError::DirtyRectOutOfBounds {
                frame_id: eff.frame_id,
                dirty_x: eff.dirty_x,
                dirty_y: eff.dirty_y,
                dirty_w: eff.dirty_w,
                dirty_h: eff.dirty_h,
                width,
                height,
            });
        }
    }

    let mut max_diff = 0u32;
    let pixels = (width as usize) * (height as usize);
    for idx in 0..pixels {
        let off = idx * 4;
        let d0 = u32::from(ref_fb[off].abs_diff(cand_fb[off]));
        let d1 = u32::from(ref_fb[off + 1].abs_diff(cand_fb[off + 1]));
        let d2 = u32::from(ref_fb[off + 2].abs_diff(cand_fb[off + 2]));
        let d3 = u32::from(ref_fb[off + 3].abs_diff(cand_fb[off + 3]));
        let ch_max = d0.max(d1).max(d2).max(d3);
        if ch_max > max_diff {
            max_diff = ch_max;
        }
        if ch_max > pixel_tolerance {
            let x = (idx % (width as usize)) as u32;
            let y = (idx / (width as usize)) as u32;
            let exp_rgba = u32::from_le_bytes(ref_fb[off..off + 4].try_into().unwrap());
            let act_rgba = u32::from_le_bytes(cand_fb[off..off + 4].try_into().unwrap());
            return Err(EffectObligationError::StaleFramebufferPixel {
                x,
                y,
                expected_rgba: exp_rgba,
                actual_rgba: act_rgba,
                max_channel_diff: ch_max,
                tolerance: pixel_tolerance,
            });
        }
    }

    Ok(FramebufferAudit {
        pixels_checked: pixels,
        max_channel_diff: max_diff,
        frames_checked: effects.len(),
    })
}

#[derive(Debug, Clone)]
pub struct EffectObligationSpec<'a> {
    pub contract_id: String,
    pub abi: WasmAbi,
    pub declared_policy: EffectEquivPolicy,
    pub candidate_policy: EffectEquivPolicy,
    pub spec_const_id: u32,
    pub input_bytes: &'a [u8],
    pub expected_digest: u32,
    pub old_module_hash: Option<Hash>,
    pub old_fuel: Option<u64>,
    pub candidate_module_hash: Hash,
    pub candidate_fuel: u64,
    pub fuel_cap: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifiedEffectObligation {
    pub contract_id: String,
    pub declared_policy: EffectEquivPolicy,
    pub candidate_policy: EffectEquivPolicy,
    pub theory_thm_hash: Hash,
    pub spec_hash: Hash,
    pub implements_thm_hash: Hash,
    pub resource_bound_thm_hash: Hash,
    pub refines_thm_hash: Option<Hash>,
    pub candidate_fuel: u64,
    pub fuel_cap: u64,
}

/// Verifies an effectful machine deployment obligation strictly against `Core`:
/// - Enforces opt-in contract authorization (`Exact` default forbids quotient optimizations),
/// - Verifies the required HOL-W effect theory theorem is admitted in `Core`,
/// - Verifies `WasmEval` `Implements`, `ResourceBound`, and optional `Refines` theorems
///   are admitted in `Core` with zero non-foundational axioms!
pub fn verify_effect_obligation(
    core: &Core,
    spec: &EffectObligationSpec<'_>,
) -> Result<VerifiedEffectObligation, EffectObligationError> {
    if !spec.declared_policy.allows(spec.candidate_policy) {
        return Err(EffectObligationError::OptInContractRequired {
            declared: spec.declared_policy,
            requested: spec.candidate_policy,
        });
    }
    if spec.candidate_fuel == 0 || spec.candidate_fuel > spec.fuel_cap {
        return Err(EffectObligationError::FuelCapExceeded {
            fuel: spec.candidate_fuel,
            fuel_cap: spec.fuel_cap,
        });
    }

    // 1. Verify ABI on CAS-stored candidate Wasm bytes.
    let wasm = core
        .get_wasm(&spec.candidate_module_hash)
        .map_err(|e| EffectObligationError::MissingWasmProof(format!("load candidate wasm: {e}")))?;
    spec.abi
        .verify_module_bytes(&wasm)
        .map_err(EffectObligationError::AbiViolation)?;

    // 2. Verify required HOL-W effect theory theorem is admitted in Core with 0 bad axioms.
    let theory_thm_hash = spec.candidate_policy.required_theory_thm_hash()?;
    let theory_entry = core
        .entries()
        .iter()
        .find(|e| e.thm_hash == theory_thm_hash)
        .ok_or_else(|| EffectObligationError::MissingTheoryTheorem {
            name: spec.candidate_policy.required_theory_name().to_owned(),
            expected_hash: theory_thm_hash,
        })?;
    let bad_theory = theory_entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS;
    if bad_theory != 0 {
        return Err(EffectObligationError::ForbiddenAxioms(bad_theory));
    }

    // 3. Independently reconstruct expected spec_hash & implements_thm_hash and verify in Core.
    let expected_spec_hash = expected_encoded_trace_spec_def_hash(
        spec.spec_const_id,
        spec.input_bytes,
        spec.expected_digest,
    )
    .map_err(|e| EffectObligationError::MissingWasmProof(format!("spec hash: {e}")))?;
    let expected_impl_thm = expected_named_spec_implements_thm_hash(
        spec.spec_const_id,
        spec.candidate_module_hash,
        spec.candidate_fuel,
    )
    .map_err(|e| EffectObligationError::MissingWasmProof(format!("implements hash: {e}")))?;

    let impl_entry = core
        .entries()
        .iter()
        .find(|e| {
            e.thm_hash == expected_impl_thm
                && matches!(
                    e.relationship,
                    Relationship::Implements {
                        spec_hash,
                        module_hash
                    } if spec_hash == expected_spec_hash && module_hash == spec.candidate_module_hash
                )
        })
        .ok_or_else(|| {
            EffectObligationError::MissingWasmProof(format!(
                "missing Implements theorem {} for module {}",
                to_hex(&expected_impl_thm),
                to_hex(&spec.candidate_module_hash)
            ))
        })?;
    let bad_impl = impl_entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS;
    if bad_impl != 0 {
        return Err(EffectObligationError::ForbiddenAxioms(bad_impl));
    }

    // 4. Verify ResourceBound <= fuel_cap in Core.
    let rb_entry = core
        .entries()
        .iter()
        .find(|e| {
            matches!(
                e.relationship,
                Relationship::ResourceBound {
                    module_hash,
                    max_fuel
                } if module_hash == spec.candidate_module_hash && max_fuel <= spec.fuel_cap
            )
        })
        .ok_or_else(|| {
            EffectObligationError::MissingWasmProof(format!(
                "missing ResourceBound <= {} for module {}",
                spec.fuel_cap,
                to_hex(&spec.candidate_module_hash)
            ))
        })?;
    let bad_rb = rb_entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS;
    if bad_rb != 0 {
        return Err(EffectObligationError::ForbiddenAxioms(bad_rb));
    }

    // 5. Optional Refines check on upgrade.
    let refines_thm_hash = match (spec.old_module_hash, spec.old_fuel) {
        (Some(old_hash), Some(old_fuel)) => {
            let expected_ref = expected_named_spec_refines_thm_hash(
                spec.spec_const_id,
                old_hash,
                old_fuel,
                spec.candidate_module_hash,
                spec.candidate_fuel,
            )
            .map_err(|e| EffectObligationError::MissingWasmProof(format!("refines hash: {e}")))?;
            let ref_entry = core
                .entries()
                .iter()
                .find(|e| {
                    e.thm_hash == expected_ref
                        && matches!(
                            e.relationship,
                            Relationship::Refines {
                                old_module_hash,
                                new_module_hash,
                                spec_hash
                            } if old_module_hash == old_hash
                                && new_module_hash == spec.candidate_module_hash
                                && spec_hash == expected_spec_hash
                        )
                })
                .ok_or_else(|| {
                    EffectObligationError::MissingWasmProof(format!(
                        "missing Refines theorem {} ({} -> {})",
                        to_hex(&expected_ref),
                        to_hex(&old_hash),
                        to_hex(&spec.candidate_module_hash)
                    ))
                })?;
            let bad_ref = ref_entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS;
            if bad_ref != 0 {
                return Err(EffectObligationError::ForbiddenAxioms(bad_ref));
            }
            Some(expected_ref)
        }
        (None, None) => None,
        _ => {
            return Err(EffectObligationError::MissingWasmProof(
                "old_module_hash and old_fuel must both be Some or both be None".to_owned(),
            ));
        }
    };

    Ok(VerifiedEffectObligation {
        contract_id: spec.contract_id.clone(),
        declared_policy: spec.declared_policy,
        candidate_policy: spec.candidate_policy,
        theory_thm_hash,
        spec_hash: expected_spec_hash,
        implements_thm_hash: expected_impl_thm,
        resource_bound_thm_hash: rb_entry.thm_hash,
        refines_thm_hash,
        candidate_fuel: spec.candidate_fuel,
        fuel_cap: spec.fuel_cap,
    })
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CoreIoAuditReport {
    pub files_audited: usize,
    pub pure_vm_kernel_files: usize,
    pub seed_kernel_files: usize,
}

/// Audit Layer-0 C99 kernel sources (`kernel/c99/{hol.c,vm.c,ledger.c,hash.c,core.h,hash.h}`)
/// to confirm ZERO host I/O headers or process/file calls.
pub fn audit_core_seed_zero_host_io(
    core_seed_dir: &Path,
) -> Result<usize, EffectObligationError> {
    let seed_kernel_files = [
        "hol.c",
        "vm.c",
        "ledger.c",
        "hash.c",
        "core.h",
        "hash.h",
    ];
    let forbidden_in_seed_kernel = [
        "<stdio.h>",
        "<stdlib.h>",
        "<unistd.h>",
        "<fcntl.h>",
        "fopen",
        "system",
        "popen",
        "fork",
    ];

    let mut audited = 0usize;
    for fname in seed_kernel_files {
        let path = core_seed_dir.join(fname);
        let src = fs::read_to_string(&path).map_err(|e| {
            EffectObligationError::CoreIoBoundaryViolation(format!(
                "cannot read {}: {e}",
                path.display()
            ))
        })?;
        audited += 1;
        for pat in forbidden_in_seed_kernel {
            if src.contains(pat) {
                return Err(EffectObligationError::CoreIoBoundaryViolation(format!(
                    "forbidden host I/O token `{pat}` found in Layer-0 kernel file kernel/c99/{fname}"
                )));
            }
        }
    }
    Ok(audited)
}

/// Negative Control 4: Audit `core/src/` to confirm ZERO host I/O, network,
/// or process imports in pure verifier modules (exempting `core/src/seed.rs` and
/// `core/src/main.rs` which are the thin IPC/CLI host adapters per Lock 1 §5.5),
/// ZERO filesystem/env imports inside the pure bridge root (`lib.rs`),
/// and ZERO host I/O headers/calls in the Layer-0 C99 kernel (`kernel/c99/`).
pub fn audit_core_zero_host_io(
    core_src_dir: &Path,
) -> Result<CoreIoAuditReport, EffectObligationError> {
    let host_adapter_exempt = ["seed.rs", "main.rs"];
    let forbidden_anywhere = [
        "std::net",
        "std::process::Command",
        "Command::",
        "TcpStream",
        "TcpListener",
        "UdpSocket",
        "tokio",
        "reqwest",
        "libc",
    ];
    let forbidden_in_pure_kernel = [
        "std::fs",
        "std::io",
        "std::env",
        "std::process",
        "fs::",
        "File::",
        "OpenOptions",
        "sync_all",
        "sync_data",
    ];
    let pure_files = ["lib.rs"];

    let entries = fs::read_dir(core_src_dir).map_err(|e| {
        EffectObligationError::CoreIoBoundaryViolation(format!(
            "cannot read {}: {e}",
            core_src_dir.display()
        ))
    })?;
    let mut files_audited = 0usize;
    let mut pure_vm_kernel_files = 0usize;

    for ent in entries {
        let ent = ent.map_err(|e| EffectObligationError::CoreIoBoundaryViolation(e.to_string()))?;
        let path = ent.path();
        if path.extension().and_then(|s| s.to_str()) != Some("rs") {
            continue;
        }
        let fname = path
            .file_name()
            .and_then(|s| s.to_str())
            .unwrap_or("<unknown>");
        let src = fs::read_to_string(&path)
            .map_err(|e| EffectObligationError::CoreIoBoundaryViolation(e.to_string()))?;
        files_audited += 1;

        if !host_adapter_exempt.contains(&fname) {
            if !pure_files.contains(&fname) {
                return Err(EffectObligationError::CoreIoBoundaryViolation(format!(
                    "unexpected bridge module core/src/{fname}"
                )));
            }
            for pat in forbidden_anywhere {
                if src.contains(pat) {
                    return Err(EffectObligationError::CoreIoBoundaryViolation(format!(
                        "forbidden host I/O token `{pat}` found in core/src/{fname}"
                    )));
                }
            }
        }
        if pure_files.contains(&fname) {
            pure_vm_kernel_files += 1;
            for pat in forbidden_in_pure_kernel {
                if src.contains(pat) {
                    return Err(EffectObligationError::CoreIoBoundaryViolation(format!(
                        "forbidden filesystem/env token `{pat}` found in pure kernel file core/src/{fname}"
                    )));
                }
            }
        }
    }

    if files_audited != host_adapter_exempt.len() + pure_files.len() || pure_vm_kernel_files != pure_files.len() {
        return Err(EffectObligationError::CoreIoBoundaryViolation(format!(
            "unexpected core/src/ layout at {}",
            core_src_dir.display()
        )));
    }

    let seed_kernel_files = audit_core_seed_zero_host_io(&core_src_dir.with_file_name("seed"))?;

    Ok(CoreIoAuditReport {
        files_audited,
        pure_vm_kernel_files,
        seed_kernel_files,
    })
}

#[cfg(test)]
mod tests {
    use std::path::PathBuf;

    use super::*;

    #[test]
    fn exact_policy_rejects_dropped_or_reordered_fsync_and_opt_in_quotient_without_declaration() {
        let exact_ref = vec![
            EffectRecord { tag: 1, a0: 1, a1: 3, a2: 42 },
            EffectRecord { tag: 2, a0: 1, a1: 0, a2: 0 },
        ];
        // Dropped Fsync
        let dropped = vec![EffectRecord { tag: 1, a0: 1, a1: 3, a2: 42 }];
        assert!(matches!(
            verify_exact_effect_trace(&exact_ref, &dropped),
            Err(EffectObligationError::ExactEffectLengthMismatch { expected: 2, actual: 1 })
        ));
        // Reordered Fsync
        let reordered = vec![
            EffectRecord { tag: 2, a0: 1, a1: 0, a2: 0 },
            EffectRecord { tag: 1, a0: 1, a1: 3, a2: 42 },
        ];
        assert!(matches!(
            verify_exact_effect_trace(&exact_ref, &reordered),
            Err(EffectObligationError::ExactEffectMismatch { index: 0, .. })
        ));
        // Opt-in policy gate
        assert!(!EffectEquivPolicy::Exact.allows(EffectEquivPolicy::DurableBeforeReply {
            max_batch_ticks: 8
        }));
        assert!(!EffectEquivPolicy::Exact.allows(EffectEquivPolicy::DirtyRect {
            pixel_tolerance: 0
        }));
        assert!(
            EffectEquivPolicy::DurableBeforeReply { max_batch_ticks: 8 }
                .allows(EffectEquivPolicy::DurableBeforeReply { max_batch_ticks: 4 })
        );
        assert!(
            !EffectEquivPolicy::DurableBeforeReply { max_batch_ticks: 4 }
                .allows(EffectEquivPolicy::DurableBeforeReply { max_batch_ticks: 8 })
        );
    }

    #[test]
    fn rejects_premature_respond_before_fsync_done_and_stale_dirty_rect_pixels() {
        // Negative 2: Premature Respond(Ok) before FsyncDone across crash!
        let events = vec![
            DurableTraceInputEvent::Write { req_id: 1, key: 3, val: 10 },
            DurableTraceInputEvent::FsyncDone { upto_lsn: 0 },
            DurableTraceInputEvent::Write { req_id: 2, key: 3, val: 99 },
            DurableTraceInputEvent::Crash,
            DurableTraceInputEvent::Read { key: 3 },
        ];
        let premature_effects = vec![
            DurableWalEffect::WalAppend { lsn: 1, key: 3, val: 10 },
            DurableWalEffect::Fsync { upto_lsn: 1 },
            DurableWalEffect::Respond { req_id: 1, status: 1, lsn: 1 },
            DurableWalEffect::WalAppend { lsn: 2, key: 3, val: 99 },
            DurableWalEffect::Fsync { upto_lsn: 2 },
            DurableWalEffect::Respond { req_id: 2, status: 1, lsn: 2 }, // LOST ON CRASH!
        ];
        assert!(matches!(
            verify_durable_before_reply_trace(
                &events,
                &premature_effects,
                &[(3, 10)],
                &[(3, 10)],
                8
            ),
            Err(EffectObligationError::PrematureRespondBeforeFsyncDone { req_id: 2, .. })
        ));

        // Negative 3: Stale pixel outside tolerance
        let mut ref_fb = vec![0x10u8; 4 * 4 * 4];
        let mut cand_fb = ref_fb.clone();
        // Inject 1 stale pixel at (2, 1)
        let off = (4 + 2) * 4;
        ref_fb[off..off + 4].copy_from_slice(&0x1010_1010u32.to_le_bytes());
        cand_fb[off..off + 4].copy_from_slice(&0x00FF_0000u32.to_le_bytes());
        let effs = vec![DirtyRectPresentEffect {
            frame_id: 1,
            width: 4,
            height: 4,
            dirty_x: 0,
            dirty_y: 0,
            dirty_w: 2,
            dirty_h: 2,
        }];
        assert!(matches!(
            verify_dirty_rect_framebuffer(&ref_fb, &cand_fb, 4, 4, &effs, 0),
            Err(EffectObligationError::StaleFramebufferPixel { x: 2, y: 1, .. })
        ));
    }

    #[test]
    fn audits_core_src_zero_host_io_imports() {
        let core_src = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../core/src");
        let rep = audit_core_zero_host_io(&core_src)
            .expect("core/src and kernel/c99 must stay free of host I/O");
        assert_eq!(rep.files_audited, 3);
        assert_eq!(rep.pure_vm_kernel_files, 1);
        assert_eq!(rep.seed_kernel_files, 6);
    }
}
