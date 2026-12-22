#![forbid(unsafe_code)]

//! Stage 6 `PR-65` Step 2 (`zone=archive-proofs`): Web target (`target_id = 0x0006`)
//! `DetWasm` compiler, `specs/targets/web/dom_canvas.hol` (`0x3039_xxxx`) parser,
//! `effect_launcher.mjs` static XSS/LOC auditor, canonical `WRELA-V2-NATIVE-BIN\0` /
//! `WRELA-V2-FAIL-TRACE\0` dual-family digest helpers, and `WK6C` `K_web_lower`
//! `CheckerForge` checker (`0x303D_4xxx`).
//!
//! Guarantees:
//! - `#![forbid(unsafe_code)]`, zero `unsafe`, zero `.unwrap()`/`.expect()`/`panic!` in `src/`.
//! - Strictly conservative `0x07` `DefConst`s under `0x303D_4000..=0x303D_4FFF` (Lock 3 §1.1).
//! - Zero edits to `core/seed/` or `specs/`.

pub mod checker;
pub mod compiler;
pub mod spec;

use std::fmt;

use holw_sdk::v2::{hv2_tagged, Digest128};

/// Disjoint Stage 6 `0x07` external-ID block owned by `archive/compilers/targets/web/`
/// (Lock 3 §1.1 & §5.1).
pub const WEB_COMPILER_ID_RANGE: (u32, u32) = (0x303D_4000, 0x303D_4FFF);

/// Locked canonical `target_id` for `web` (Lock 3 §1.2).
pub const TARGET_ID_WEB: u16 = 0x0006;

/// Locked canonical `format_id` for emitted `DetWasm` modules (Lock 3 §1.2).
pub const FORMAT_ID_DETWASM: u8 = 4;

/// Locked canonical `format_id` for standalone client-side `holw-seed.wasm` (Lock 3 §1.2).
pub const FORMAT_ID_HOLW_SEED_WASM: u8 = 6;

/// Hard size cap for standalone `holw-seed.wasm` on disk (Lock 3 §4.2: `<= 64 KiB`).
pub const HOLW_SEED_WASM_MAX_BYTES: usize = 65_536;

/// Hard nbnc LOC cap for `specs/targets/web/effect_launcher.mjs` (Lock 3 §4.2).
pub const EFFECT_LAUNCHER_MAX_NBNC_LOC: usize = 150;

/// Locked domain tag for native/target binary identity (Lock 3 §1.3, 20 bytes incl. NUL).
pub const TAG_V2_NATIVE_BIN: &[u8] = b"WRELA-V2-NATIVE-BIN\0";

/// Locked domain tag for `FailClosedExternal` fault trace records (Lock 3 §1.3, 20 bytes incl. NUL).
pub const TAG_V2_FAIL_TRACE: &[u8] = b"WRELA-V2-FAIL-TRACE\0";

/// Locked `EffectReq` tags for `web` (Lock 3 §2.1 & `dom_canvas.hol`).
pub const EFF_LOG_FAULT: u8 = 0x10;
pub const EFF_DOM_PATCH: u8 = 0x20;
pub const EFF_CANVAS_PRESENT: u8 = 0x21;
pub const EFF_NET_FETCH: u8 = 0x22;
pub const EFF_NET_WS: u8 = 0x23;
pub const EFF_ORIGIN_PUT_FLUSH: u8 = 0x24;
pub const EFF_ORIGIN_GET: u8 = 0x25;

/// Unified error type for `wrela-target-web` (zero panics).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WebTargetError {
    Io(String),
    SpecParse(String),
    SpecInvariant(String),
    ForbiddenTag(String),
    ForbiddenAttr(String),
    ForbiddenValue(String),
    ForbiddenOrigin(String),
    ForbiddenSink(String),
    DurabilityViolation(String),
    WorkerRequired(String),
    InvalidKey(String),
    InvalidWgfx(String),
    InvalidDomPatch(String),
    WasmEmit(String),
    LauncherAudit(String),
    CheckerForge(String),
}

impl fmt::Display for WebTargetError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Io(s) => write!(f, "web target I/O error: {s}"),
            Self::SpecParse(s) => write!(f, "web spec parse error: {s}"),
            Self::SpecInvariant(s) => write!(f, "web spec invariant violation: {s}"),
            Self::ForbiddenTag(s) => write!(f, "forbidden HTML tag rejected fail-closed: {s}"),
            Self::ForbiddenAttr(s) => write!(f, "forbidden HTML attribute rejected fail-closed: {s}"),
            Self::ForbiddenValue(s) => write!(f, "forbidden XSS/URI value rejected fail-closed: {s}"),
            Self::ForbiddenOrigin(s) => write!(f, "un-allowlisted origin rejected fail-closed: {s}"),
            Self::ForbiddenSink(s) => write!(f, "forbidden launcher sink detected: {s}"),
            Self::DurabilityViolation(s) => write!(f, "EvictableOriginStorage durability violation: {s}"),
            Self::WorkerRequired(s) => write!(f, "OPFS sync handle requires Web Worker context: {s}"),
            Self::InvalidKey(s) => write!(f, "invalid origin storage key: {s}"),
            Self::InvalidWgfx(s) => write!(f, "invalid WGFX canvas frame: {s}"),
            Self::InvalidDomPatch(s) => write!(f, "invalid DomPatch operation: {s}"),
            Self::WasmEmit(s) => write!(f, "DetWasm emission/validation error: {s}"),
            Self::LauncherAudit(s) => write!(f, "effect_launcher.mjs audit failed: {s}"),
            Self::CheckerForge(s) => write!(f, "WK6C K_web_lower CheckerForge error: {s}"),
        }
    }
}

impl std::error::Error for WebTargetError {}

/// Computes the locked Lock 3 §1.3 `WRELA-V2-NATIVE-BIN\0` dual-family digest:
/// `H("WRELA-V2-NATIVE-BIN\0", le16(target_id) || u8(format_id) || u8(0) || le64(img_len) || image_bytes)`.
pub fn native_bin_digest(target_id: u16, format_id: u8, image_bytes: &[u8]) -> Digest128 {
    let mut payload = Vec::with_capacity(12 + image_bytes.len());
    payload.extend_from_slice(&target_id.to_le_bytes());
    payload.push(format_id);
    payload.push(0u8);
    payload.extend_from_slice(&(image_bytes.len() as u64).to_le_bytes());
    payload.extend_from_slice(image_bytes);
    hv2_tagged(TAG_V2_NATIVE_BIN, &payload)
}

/// Computes the canonical `WRELA-V2-NATIVE-BIN\0` digest for a `web` `DetWasm` module
/// (`target_id = 0x0006`, `format_id = 4`).
pub fn web_detwasm_digest(wasm_bytes: &[u8]) -> Digest128 {
    native_bin_digest(TARGET_ID_WEB, FORMAT_ID_DETWASM, wasm_bytes)
}

/// Computes the canonical `WRELA-V2-NATIVE-BIN\0` digest for standalone `holw-seed.wasm`
/// (`target_id = 0x0006`, `format_id = 6`).
pub fn holw_seed_wasm_digest(wasm_bytes: &[u8]) -> Digest128 {
    native_bin_digest(TARGET_ID_WEB, FORMAT_ID_HOLW_SEED_WASM, wasm_bytes)
}

/// Computes the locked Lock 3 §1.3 `WRELA-V2-FAIL-TRACE\0` dual-family digest:
/// `H("WRELA-V2-FAIL-TRACE\0", le16(target_id) || le64(seq) || u8(req_tag) || u8(0) || le32(err_code) || le32(len) || raw_reply)`.
pub fn fail_trace_digest(
    target_id: u16,
    seq: u64,
    req_tag: u8,
    err_code: u32,
    raw_reply: &[u8],
) -> Digest128 {
    let mut payload = Vec::with_capacity(20 + raw_reply.len());
    payload.extend_from_slice(&target_id.to_le_bytes());
    payload.extend_from_slice(&seq.to_le_bytes());
    payload.push(req_tag);
    payload.push(0u8);
    payload.extend_from_slice(&err_code.to_le_bytes());
    payload.extend_from_slice(&(raw_reply.len() as u32).to_le_bytes());
    payload.extend_from_slice(raw_reply);
    hv2_tagged(TAG_V2_FAIL_TRACE, &payload)
}

pub use checker::{
    encode_wk6c_cert, forge_k_web_lower, parse_wk6c_cert, ForgedKWebLower, Wk6cCert,
    Wk6cCertKind, WebLowerTheoryHashes, C_WEB_BRIDGE_OK, C_WEB_EFFECTS_OK,
    C_WEB_FORMAT_DETWASM, C_WEB_FORMAT_KSEED, C_WEB_LOWER_FORBIDDEN, C_WEB_LOWER_VALID,
    C_WEB_SPEC_OK, C_WEB_TARGET_ID, WK6C_HEADER_BYTES, WK6C_MAGIC,
};
pub use compiler::{
    compile_web_program, validate_origin_storage_key, CompiledWebArtifact, DomPatchOp,
    DurabilityPolicy, NetKind, OriginAllowlist, OriginStorageOp, SafeAttr, SafeEvent, SafeTag,
    WebProgram, WgfxFrame,
};
pub use spec::{
    audit_effect_launcher_source, load_web_spec_from_path, parse_web_spec, AllowEntry, DomOpSpec,
    LauncherAudit, WebEffectSpec, WebSpec, WgfxSpec,
};
