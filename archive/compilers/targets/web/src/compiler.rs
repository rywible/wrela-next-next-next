//! Deterministic Web target (`target_id = 0x0006`) `DetWasm` compiler.
//!
//! Emits pure-integer, zero-import `DetWasm` modules exporting `memory` and
//! `wrela_step(in_ptr, in_len, out_ptr, out_cap) -> out_len` compatible with
//! `specs/targets/web/effect_launcher.mjs` and verified by `holw_sdk::detwasm::parse_det_wasm`.
//!
//! Zero `unsafe`, zero `.unwrap()`, zero `.expect()`, zero `panic!`.

use holw_sdk::detwasm::parse_det_wasm;
use holw_sdk::v2::Digest128;

use crate::spec::WebSpec;
use crate::{
    web_detwasm_digest, WebTargetError, EFF_CANVAS_PRESENT, EFF_DOM_PATCH, EFF_LOG_FAULT,
    EFF_NET_FETCH, EFF_NET_WS, EFF_ORIGIN_GET, EFF_ORIGIN_PUT_FLUSH, FORMAT_ID_DETWASM,
    TARGET_ID_WEB,
};

const WASM_HEADER: [u8; 8] = *b"\0asm\x01\0\0\0";
const SEC_TYPE: u8 = 1;
const SEC_FUNCTION: u8 = 3;
const SEC_MEMORY: u8 = 5;
const SEC_EXPORT: u8 = 7;
const SEC_CODE: u8 = 10;
const SEC_DATA: u8 = 11;

const PAGE_BYTES: usize = 65_536;
/// Static data segment base (`128 KiB`), well above `effect_launcher.mjs` `inPtr=1024 + outCap=65536`.
const DATA_BASE: u32 = 0x0002_0000;
const MAX_DOM_OPS: usize = 65_536;
const MAX_DOM_BYTES: usize = 4_194_304;
const MAX_OPFS_BYTES: usize = 16_777_216;
const ERR_ORIGIN_DENIED: u32 = 0x0000_0050;

/// Closed safe HTML tag allowlist (`0x3039_0110..=0x3039_0120`, 17 tags).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum SafeTag {
    Div = 0,
    Span = 1,
    P = 2,
    Button = 3,
    Input = 4,
    Ul = 5,
    Li = 6,
    Table = 7,
    Tr = 8,
    Td = 9,
    Th = 10,
    Form = 11,
    Label = 12,
    H1 = 13,
    H2 = 14,
    H3 = 15,
    Canvas = 16,
}

impl SafeTag {
    pub const fn as_u8(self) -> u8 {
        self as u8
    }

    pub fn from_index(idx: u8) -> Result<Self, WebTargetError> {
        match idx {
            0 => Ok(Self::Div),
            1 => Ok(Self::Span),
            2 => Ok(Self::P),
            3 => Ok(Self::Button),
            4 => Ok(Self::Input),
            5 => Ok(Self::Ul),
            6 => Ok(Self::Li),
            7 => Ok(Self::Table),
            8 => Ok(Self::Tr),
            9 => Ok(Self::Td),
            10 => Ok(Self::Th),
            11 => Ok(Self::Form),
            12 => Ok(Self::Label),
            13 => Ok(Self::H1),
            14 => Ok(Self::H2),
            15 => Ok(Self::H3),
            16 => Ok(Self::Canvas),
            other => Err(WebTargetError::ForbiddenTag(format!("tag_enum={other}"))),
        }
    }

    pub fn from_name(spec: &WebSpec, name: &str) -> Result<Self, WebTargetError> {
        let idx = spec.lookup_safe_tag(name)?;
        Self::from_index(idx)
    }
}

/// Closed safe HTML attribute allowlist (`0x3039_0140..=0x3039_014A`, 11 attributes).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum SafeAttr {
    Id = 0,
    Class = 1,
    Type = 2,
    Value = 3,
    Placeholder = 4,
    Disabled = 5,
    AriaLabel = 6,
    Role = 7,
    TabIndex = 8,
    Width = 9,
    Height = 10,
}

impl SafeAttr {
    pub const fn as_u8(self) -> u8 {
        self as u8
    }

    pub fn from_index(idx: u8) -> Result<Self, WebTargetError> {
        match idx {
            0 => Ok(Self::Id),
            1 => Ok(Self::Class),
            2 => Ok(Self::Type),
            3 => Ok(Self::Value),
            4 => Ok(Self::Placeholder),
            5 => Ok(Self::Disabled),
            6 => Ok(Self::AriaLabel),
            7 => Ok(Self::Role),
            8 => Ok(Self::TabIndex),
            9 => Ok(Self::Width),
            10 => Ok(Self::Height),
            other => Err(WebTargetError::ForbiddenAttr(format!("attr_enum={other}"))),
        }
    }

    pub fn from_name(spec: &WebSpec, name: &str) -> Result<Self, WebTargetError> {
        let idx = spec.lookup_safe_attr(name)?;
        Self::from_index(idx)
    }
}

/// Closed safe DOM event allowlist (`0x3039_0160..=0x3039_0165`, 6 events).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum SafeEvent {
    Click = 0,
    Input = 1,
    Change = 2,
    Submit = 3,
    KeyDown = 4,
    KeyUp = 5,
}

impl SafeEvent {
    pub const fn as_u8(self) -> u8 {
        self as u8
    }

    pub fn from_index(idx: u8) -> Result<Self, WebTargetError> {
        match idx {
            0 => Ok(Self::Click),
            1 => Ok(Self::Input),
            2 => Ok(Self::Change),
            3 => Ok(Self::Submit),
            4 => Ok(Self::KeyDown),
            5 => Ok(Self::KeyUp),
            other => Err(WebTargetError::InvalidDomPatch(format!(
                "event_enum={other}"
            ))),
        }
    }

    pub fn from_name(spec: &WebSpec, name: &str) -> Result<Self, WebTargetError> {
        let idx = spec.lookup_safe_event(name)?;
        Self::from_index(idx)
    }
}

/// All 6 typed `DomPatch` operations (`0x3039_0101..=0x3039_0106`, effect tag `0x20`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DomPatchOp {
    /// `0x01 CreateNode(id, tag_enum)`
    CreateNode { id: u32, tag: SafeTag },
    /// `0x02 RemoveNode(id)`
    RemoveNode { id: u32 },
    /// `0x03 AppendChild(parent_id, child_id)`
    AppendChild { parent_id: u32, child_id: u32 },
    /// `0x04 SetText(id, utf8)` — assigned strictly via `textContent` (zero HTML parsing)
    SetText { id: u32, text: String },
    /// `0x05 SetAttr(id, attr_enum, val)` — assigned strictly via `setAttribute` on allowlist
    SetAttr {
        id: u32,
        attr: SafeAttr,
        value: String,
    },
    /// `0x06 BindEvent(id, event_enum, tag)` — bound via `addEventListener`
    BindEvent {
        id: u32,
        event: SafeEvent,
        tag: u32,
    },
}

impl DomPatchOp {
    /// Constructs `CreateNode` from a string tag name, failing closed on banned tags (`script`, `iframe`, etc.).
    pub fn create_node_by_name(
        spec: &WebSpec,
        id: u32,
        tag_name: &str,
    ) -> Result<Self, WebTargetError> {
        if id == 0 {
            return Err(WebTargetError::InvalidDomPatch(
                "CreateNode id must be non-zero".to_string(),
            ));
        }
        let tag = SafeTag::from_name(spec, tag_name)?;
        Ok(Self::CreateNode { id, tag })
    }

    /// Constructs `SetAttr` from a string attribute name and value, failing closed on `on*`/`href`/`src`/`javascript:`.
    pub fn set_attr_by_name(
        spec: &WebSpec,
        id: u32,
        attr_name: &str,
        value: impl Into<String>,
    ) -> Result<Self, WebTargetError> {
        let attr = SafeAttr::from_name(spec, attr_name)?;
        let val = value.into();
        spec.validate_attr_value(&val)?;
        Ok(Self::SetAttr {
            id,
            attr,
            value: val,
        })
    }

    /// Encodes a single validated `DomPatchOp` into the `effect_launcher.mjs` wire format.
    pub fn encode_into(&self, spec: &WebSpec, out: &mut Vec<u8>) -> Result<(), WebTargetError> {
        match self {
            Self::CreateNode { id, tag } => {
                if *id == 0 {
                    return Err(WebTargetError::InvalidDomPatch(
                        "CreateNode id cannot be 0 (root)".to_string(),
                    ));
                }
                out.push(0x01);
                out.extend_from_slice(&id.to_le_bytes());
                out.push(tag.as_u8());
            }
            Self::RemoveNode { id } => {
                if *id == 0 {
                    return Err(WebTargetError::InvalidDomPatch(
                        "RemoveNode id cannot be 0 (root)".to_string(),
                    ));
                }
                out.push(0x02);
                out.extend_from_slice(&id.to_le_bytes());
            }
            Self::AppendChild {
                parent_id,
                child_id,
            } => {
                if *child_id == 0 || parent_id == child_id {
                    return Err(WebTargetError::InvalidDomPatch(
                        "AppendChild requires child_id != 0 and parent_id != child_id".to_string(),
                    ));
                }
                out.push(0x03);
                out.extend_from_slice(&parent_id.to_le_bytes());
                out.extend_from_slice(&child_id.to_le_bytes());
            }
            Self::SetText { id, text } => {
                let bytes = text.as_bytes();
                let len = u32::try_from(bytes.len()).map_err(|_| {
                    WebTargetError::InvalidDomPatch("SetText exceeds u32".to_string())
                })?;
                out.push(0x04);
                out.extend_from_slice(&id.to_le_bytes());
                out.extend_from_slice(&len.to_le_bytes());
                out.extend_from_slice(bytes);
            }
            Self::SetAttr { id, attr, value } => {
                spec.validate_attr_value(value)?;
                let bytes = value.as_bytes();
                let len = u32::try_from(bytes.len()).map_err(|_| {
                    WebTargetError::InvalidDomPatch("SetAttr exceeds u32".to_string())
                })?;
                out.push(0x05);
                out.extend_from_slice(&id.to_le_bytes());
                out.push(attr.as_u8());
                out.extend_from_slice(&len.to_le_bytes());
                out.extend_from_slice(bytes);
            }
            Self::BindEvent { id, event, tag } => {
                out.push(0x06);
                out.extend_from_slice(&id.to_le_bytes());
                out.push(event.as_u8());
                out.extend_from_slice(&tag.to_le_bytes());
            }
        }
        Ok(())
    }
}

/// Direct `<canvas>` `WGFX` frame (`0x21`, Lock 3 §4.2 & `dom_canvas.hol` `0x3039_1xxx`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WgfxFrame {
    pub frame_id: u32,
    pub width: u32,
    pub height: u32,
    pub dx: u32,
    pub dy: u32,
    pub dw: u32,
    pub dh: u32,
    pub rgba: Vec<u8>,
}

impl WgfxFrame {
    /// Validates and encodes canonical 36-byte `WGFX` header + RGBA8 payload.
    pub fn encode(&self, spec: &WebSpec) -> Result<Vec<u8>, WebTargetError> {
        let max_dim = u32::from(spec.wgfx.max_dim);
        if self.width == 0 || self.height == 0 || self.width > max_dim || self.height > max_dim {
            return Err(WebTargetError::InvalidWgfx(format!(
                "canvas dimensions {}x{} out of 1..={max_dim}",
                self.width, self.height
            )));
        }
        if self.dw == 0 || self.dh == 0 {
            return Err(WebTargetError::InvalidWgfx(
                "dirty rect dw/dh must be non-zero".to_string(),
            ));
        }
        let x_end = self
            .dx
            .checked_add(self.dw)
            .ok_or_else(|| WebTargetError::InvalidWgfx("dx + dw overflow".to_string()))?;
        let y_end = self
            .dy
            .checked_add(self.dh)
            .ok_or_else(|| WebTargetError::InvalidWgfx("dy + dh overflow".to_string()))?;
        if x_end > self.width || y_end > self.height {
            return Err(WebTargetError::InvalidWgfx(format!(
                "dirty rect ({},{})+({},{}) exceeds {}x{}",
                self.dx, self.dy, self.dw, self.dh, self.width, self.height
            )));
        }
        let expected_len = (self.dw as usize)
            .checked_mul(self.dh as usize)
            .and_then(|px| px.checked_mul(usize::from(spec.wgfx.bpp)))
            .ok_or_else(|| WebTargetError::InvalidWgfx("rgba_len overflow".to_string()))?;
        if self.rgba.len() != expected_len {
            return Err(WebTargetError::InvalidWgfx(format!(
                "rgba len {} != expected {expected_len}",
                self.rgba.len()
            )));
        }
        let total = usize::from(spec.wgfx.header_bytes)
            .checked_add(expected_len)
            .ok_or_else(|| WebTargetError::InvalidWgfx("frame total overflow".to_string()))?;
        if total > spec.wgfx.max_bytes as usize {
            return Err(WebTargetError::InvalidWgfx(format!(
                "WGFX frame {total} bytes exceeds max {}",
                spec.wgfx.max_bytes
            )));
        }
        let rgba_len_u32 = u32::try_from(expected_len)
            .map_err(|_| WebTargetError::InvalidWgfx("rgba_len exceeds u32".to_string()))?;

        let mut out = Vec::with_capacity(total);
        out.extend_from_slice(&spec.wgfx.magic);
        out.extend_from_slice(&self.frame_id.to_le_bytes());
        out.extend_from_slice(&self.width.to_le_bytes());
        out.extend_from_slice(&self.height.to_le_bytes());
        out.extend_from_slice(&self.dx.to_le_bytes());
        out.extend_from_slice(&self.dy.to_le_bytes());
        out.extend_from_slice(&self.dw.to_le_bytes());
        out.extend_from_slice(&self.dh.to_le_bytes());
        out.extend_from_slice(&rgba_len_u32.to_le_bytes());
        out.extend_from_slice(&self.rgba);
        Ok(out)
    }
}

/// Network effect kind (`0x22 Fetch` or `0x23 WebSocket`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NetKind {
    Fetch,
    WebSocket,
}

impl NetKind {
    pub const fn effect_tag(self) -> u8 {
        match self {
            Self::Fetch => EFF_NET_FETCH,
            Self::WebSocket => EFF_NET_WS,
        }
    }
}

/// Closed `Fetch`/`WebSocket` origin allowlist (`ClosedEffects`, Lock 3 §4.2).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OriginAllowlist {
    origins: Vec<String>,
}

impl OriginAllowlist {
    /// Creates a validated origin allowlist (`https://host[:port]` or `wss://host[:port]`).
    pub fn new<I, S>(origins: I) -> Result<Self, WebTargetError>
    where
        I: IntoIterator<Item = S>,
        S: Into<String>,
    {
        let mut clean = Vec::new();
        for raw in origins {
            let s = raw.into();
            validate_origin_literal(&s)?;
            let norm = s.to_ascii_lowercase();
            if !clean.contains(&norm) {
                clean.push(norm);
            }
        }
        if clean.is_empty() {
            return Err(WebTargetError::ForbiddenOrigin(
                "origin allowlist must contain at least one origin".to_string(),
            ));
        }
        Ok(Self { origins: clean })
    }

    pub fn origins(&self) -> &[String] {
        &self.origins
    }

    /// Checks whether `url` belongs strictly to one of the allowlisted origins.
    pub fn check_url(&self, url: &str) -> Result<(), WebTargetError> {
        let lower = url.to_ascii_lowercase();
        for origin in &self.origins {
            if lower == *origin {
                return Ok(());
            }
            if let Some(rest) = lower.strip_prefix(origin.as_str()) {
                if rest.starts_with('/') || rest.starts_with('?') || rest.starts_with('#') {
                    return Ok(());
                }
            }
        }
        Err(WebTargetError::ForbiddenOrigin(url.to_string()))
    }
}

fn validate_origin_literal(origin: &str) -> Result<(), WebTargetError> {
    let lower = origin.to_ascii_lowercase();
    let rest = if let Some(r) = lower.strip_prefix("https://") {
        r
    } else if let Some(r) = lower.strip_prefix("wss://") {
        r
    } else {
        return Err(WebTargetError::ForbiddenOrigin(format!(
            "origin must use https:// or wss://: {origin}"
        )));
    };
    if rest.is_empty()
        || rest.contains('/')
        || rest.contains('?')
        || rest.contains('#')
        || rest.contains('@')
        || rest.bytes().any(|b| b.is_ascii_whitespace() || b < 0x21)
    {
        return Err(WebTargetError::ForbiddenOrigin(format!(
            "malformed origin authority: {origin}"
        )));
    }
    Ok(())
}

/// Durability contract policy for browser OPFS/IndexedDB mapped to `0x3032` `EvictableOriginStorage`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DurabilityPolicy {
    /// Waits for authenticated remote server ack (`remote_ack_restores_durable_on_ack`).
    RemoteAcked { remote_origin: String },
    /// Explicit contract override `override DurableOnAck with browser_local_only`
    /// (`browser_local_only_contract_allows_eviction`, weakens to `DurableUnlessEvicted`).
    BrowserLocalOnlyOverride,
    /// Unbacked `DurableOnAck` over local OPFS/IDB alone — **MUST fail closed**
    /// (`origin_only_cannot_satisfy_durable_on_ack`).
    DurableOnAckUnbacked,
}

/// OPFS / IndexedDB operation (`0x24 OriginPutFlush`, `0x25 OriginGet`) under `0x3032`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum OriginStorageOp {
    PutFlush {
        key: String,
        value: Vec<u8>,
        worker_context: bool,
        durability: DurabilityPolicy,
    },
    Get {
        key: String,
        worker_context: bool,
    },
}

/// Validates OPFS storage key strictly matching `effect_launcher.mjs` `KEY_RE`:
/// `^[A-Za-z0-9._-]{1,128}$`, rejecting `.` and `..`.
pub fn validate_origin_storage_key(key: &str) -> Result<(), WebTargetError> {
    if key.is_empty() || key.len() > 128 || key == "." || key == ".." {
        return Err(WebTargetError::InvalidKey(key.to_string()));
    }
    if !key
        .bytes()
        .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b'-'))
    {
        return Err(WebTargetError::InvalidKey(key.to_string()));
    }
    Ok(())
}

/// High-level declarative Web target program compiled to `DetWasm` (`wrela_step`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WebProgram {
    /// Emits a static validated `0x20 DomPatch` frame.
    DomPatch(Vec<DomPatchOp>),
    /// Emits a `0x20 DomPatch` frame with `prefix` ops, then `SetText(dynamic_text_node_id, <runtime input bytes>)`,
    /// then `suffix` ops — proving arbitrary runtime input (`<script>alert(1)</script>`) stays inert `textContent`.
    DomPatchWithDynamicText {
        prefix: Vec<DomPatchOp>,
        dynamic_text_node_id: u32,
        suffix: Vec<DomPatchOp>,
    },
    /// Emits a validated `0x21 CanvasPresent` `WGFX` frame.
    CanvasPresent(WgfxFrame),
    /// Emits a compile-time allowlist-checked `0x22 Fetch` or `0x23 WebSocket` frame.
    StaticNetRequest {
        kind: NetKind,
        url: String,
        allowlist: OriginAllowlist,
    },
    /// Emits a runtime origin-guarded `DetWasm` module: reads URL bytes from `in_ptr..in_ptr+in_len`,
    /// emits `0x22`/`0x23` iff matching `allowlist`, else emits `0x10 LogFault` (`FailClosedExternal`)!
    CheckedNetRequest {
        kind: NetKind,
        allowlist: OriginAllowlist,
    },
    /// Emits a validated `0x24 OriginPutFlush` or `0x25 OriginGet` frame mapped strictly to `0x3032`.
    OriginStorage(OriginStorageOp),
}

/// Compiled Web target artifact (`DetWasm` bytes + canonical `WRELA-V2-NATIVE-BIN\0` digest).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompiledWebArtifact {
    pub target_id: u16,
    pub format_id: u8,
    pub effect_tag: u8,
    pub wasm_bytes: Vec<u8>,
    pub native_bin_digest: Digest128,
    pub n_blocks: u32,
    pub block_map: Vec<u8>,
    pub taint_fixpoint: Vec<u8>,
}

/// Compiles a `WebProgram` against `WebSpec` (`dom_canvas.hol`) into a deterministic,
/// zero-import `DetWasm` module exporting `memory` and `wrela_step(in_ptr, in_len, out_ptr, out_cap) -> out_len`.
pub fn compile_web_program(
    spec: &WebSpec,
    prog: &WebProgram,
) -> Result<CompiledWebArtifact, WebTargetError> {
    if spec.target_id != TARGET_ID_WEB || spec.export_name != "wrela_step" {
        return Err(WebTargetError::SpecInvariant(
            "invalid WebSpec target_id or export_name".to_string(),
        ));
    }

    let (effect_tag, wasm_bytes, n_blocks) = match prog {
        WebProgram::DomPatch(ops) => {
            if ops.len() > MAX_DOM_OPS {
                return Err(WebTargetError::InvalidDomPatch(format!(
                    "DomPatch op count {} exceeds {MAX_DOM_OPS}",
                    ops.len()
                )));
            }
            let mut frame = Vec::new();
            frame.push(EFF_DOM_PATCH);
            for op in ops {
                op.encode_into(spec, &mut frame)?;
            }
            if frame.len() - 1 > MAX_DOM_BYTES {
                return Err(WebTargetError::InvalidDomPatch(
                    "DomPatch exceeds 4 MiB cap".to_string(),
                ));
            }
            let wasm = emit_static_frame_detwasm(&frame)?;
            (EFF_DOM_PATCH, wasm, 1u32)
        }
        WebProgram::DomPatchWithDynamicText {
            prefix,
            dynamic_text_node_id,
            suffix,
        } => {
            let total_ops = prefix.len().saturating_add(1).saturating_add(suffix.len());
            if total_ops > MAX_DOM_OPS {
                return Err(WebTargetError::InvalidDomPatch(
                    "DomPatch op count exceeds cap".to_string(),
                ));
            }
            let mut pre = Vec::new();
            pre.push(EFF_DOM_PATCH);
            for op in prefix {
                op.encode_into(spec, &mut pre)?;
            }
            // Start of op 0x04 SetText(dynamic_text_node_id, <runtime in_len>, <runtime input>)
            pre.push(0x04);
            pre.extend_from_slice(&dynamic_text_node_id.to_le_bytes());

            let mut suf = Vec::new();
            for op in suffix {
                op.encode_into(spec, &mut suf)?;
            }
            let wasm = emit_dynamic_text_detwasm(&pre, &suf)?;
            (EFF_DOM_PATCH, wasm, 2u32)
        }
        WebProgram::CanvasPresent(frame_spec) => {
            let wgfx = frame_spec.encode(spec)?;
            let mut frame = Vec::with_capacity(1 + wgfx.len());
            frame.push(EFF_CANVAS_PRESENT);
            frame.extend_from_slice(&wgfx);
            let wasm = emit_static_frame_detwasm(&frame)?;
            (EFF_CANVAS_PRESENT, wasm, 1u32)
        }
        WebProgram::StaticNetRequest {
            kind,
            url,
            allowlist,
        } => {
            allowlist.check_url(url)?;
            let url_bytes = url.as_bytes();
            let ulen = u32::try_from(url_bytes.len())
                .map_err(|_| WebTargetError::WasmEmit("URL exceeds u32".to_string()))?;
            let mut frame = Vec::with_capacity(5 + url_bytes.len());
            frame.push(kind.effect_tag());
            frame.extend_from_slice(&ulen.to_le_bytes());
            frame.extend_from_slice(url_bytes);
            let wasm = emit_static_frame_detwasm(&frame)?;
            (kind.effect_tag(), wasm, 1u32)
        }
        WebProgram::CheckedNetRequest { kind, allowlist } => {
            let wasm = emit_checked_net_detwasm(*kind, allowlist)?;
            (kind.effect_tag(), wasm, 3u32)
        }
        WebProgram::OriginStorage(op) => match op {
            OriginStorageOp::PutFlush {
                key,
                value,
                worker_context,
                durability,
            } => {
                if spec.opfs_worker_only && !*worker_context {
                    return Err(WebTargetError::WorkerRequired(
                        "OPFS createSyncAccessHandle requires a dedicated Web Worker".to_string(),
                    ));
                }
                match durability {
                    DurabilityPolicy::RemoteAcked { remote_origin } => {
                        validate_origin_literal(remote_origin)?;
                    }
                    DurabilityPolicy::BrowserLocalOnlyOverride => {}
                    DurabilityPolicy::DurableOnAckUnbacked => {
                        return Err(WebTargetError::DurabilityViolation(
                            "OPFS/IndexedDB maps to 0x3032 EvictableOriginStorage and cannot satisfy DurableOnAck without RemoteAcked or explicit BrowserLocalOnlyOverride"
                                .to_string(),
                        ));
                    }
                }
                validate_origin_storage_key(key)?;
                if value.len() > MAX_OPFS_BYTES {
                    return Err(WebTargetError::InvalidKey(
                        "OPFS value exceeds 16 MiB cap".to_string(),
                    ));
                }
                let kb = key.as_bytes();
                let klen = u32::try_from(kb.len())
                    .map_err(|_| WebTargetError::InvalidKey("key len overflow".to_string()))?;
                let mut frame = Vec::with_capacity(5 + kb.len() + value.len());
                frame.push(EFF_ORIGIN_PUT_FLUSH);
                frame.extend_from_slice(&klen.to_le_bytes());
                frame.extend_from_slice(kb);
                frame.extend_from_slice(value);
                let wasm = emit_static_frame_detwasm(&frame)?;
                (EFF_ORIGIN_PUT_FLUSH, wasm, 1u32)
            }
            OriginStorageOp::Get {
                key,
                worker_context,
            } => {
                if spec.opfs_worker_only && !*worker_context {
                    return Err(WebTargetError::WorkerRequired(
                        "OPFS createSyncAccessHandle requires a dedicated Web Worker".to_string(),
                    ));
                }
                validate_origin_storage_key(key)?;
                let kb = key.as_bytes();
                let klen = u32::try_from(kb.len())
                    .map_err(|_| WebTargetError::InvalidKey("key len overflow".to_string()))?;
                let mut frame = Vec::with_capacity(5 + kb.len());
                frame.push(EFF_ORIGIN_GET);
                frame.extend_from_slice(&klen.to_le_bytes());
                frame.extend_from_slice(kb);
                let wasm = emit_static_frame_detwasm(&frame)?;
                (EFF_ORIGIN_GET, wasm, 1u32)
            }
        },
    };

    // Self-verify emitted bytes strictly pass `holw_sdk::detwasm::parse_det_wasm` (zero floats/imports).
    parse_det_wasm(&wasm_bytes)
        .map_err(|e| WebTargetError::WasmEmit(format!("parse_det_wasm rejected module: {e:?}")))?;

    let digest = web_detwasm_digest(&wasm_bytes);
    let mut block_map = Vec::with_capacity(16);
    block_map.extend_from_slice(&TARGET_ID_WEB.to_le_bytes());
    block_map.push(FORMAT_ID_DETWASM);
    block_map.push(effect_tag);
    block_map.extend_from_slice(&n_blocks.to_le_bytes());
    block_map.extend_from_slice(&(wasm_bytes.len() as u32).to_le_bytes());

    let taint_fixpoint = vec![0x00, 0x00, effect_tag, 0x01];

    Ok(CompiledWebArtifact {
        target_id: TARGET_ID_WEB,
        format_id: FORMAT_ID_DETWASM,
        effect_tag,
        wasm_bytes,
        native_bin_digest: digest,
        n_blocks,
        block_map,
        taint_fixpoint,
    })
}

// ============================================================================
// Pure-Integer DetWasm Binary Emitters (`wrela_step(i32,i32,i32,i32) -> i32`)
// ============================================================================

fn emit_static_frame_detwasm(frame: &[u8]) -> Result<Vec<u8>, WebTargetError> {
    let flen = u32::try_from(frame.len())
        .map_err(|_| WebTargetError::WasmEmit("frame len exceeds u32".to_string()))?;
    // Params: 0=in_ptr, 1=in_len, 2=out_ptr, 3=out_cap. Extra locals: 4=i, 5=dst.
    let mut body = Vec::with_capacity(128);
    // if out_cap < flen { return -1; }
    emit_local_get(&mut body, 3);
    emit_i32_const(&mut body, flen as i32);
    body.push(0x49); // i32.lt_u
    body.extend_from_slice(&[0x04, 0x40]); // if void
    emit_i32_const(&mut body, -1);
    body.push(0x0f); // return
    body.push(0x0b); // end

    // dst = out_ptr
    emit_local_get(&mut body, 2);
    emit_local_set(&mut body, 5);
    emit_copy_const_to_dst(&mut body, DATA_BASE, flen, 5, 4);
    emit_i32_const(&mut body, flen as i32);

    build_wrela_step_module(&body, 2, frame)
}

fn emit_dynamic_text_detwasm(prefix: &[u8], suffix: &[u8]) -> Result<Vec<u8>, WebTargetError> {
    let pre_len = u32::try_from(prefix.len())
        .map_err(|_| WebTargetError::WasmEmit("prefix len exceeds u32".to_string()))?;
    let suf_len = u32::try_from(suffix.len())
        .map_err(|_| WebTargetError::WasmEmit("suffix len exceeds u32".to_string()))?;
    let fixed_len = pre_len
        .checked_add(4)
        .and_then(|v| v.checked_add(suf_len))
        .ok_or_else(|| WebTargetError::WasmEmit("dynamic text frame len overflow".to_string()))?;

    let mut data = Vec::with_capacity(prefix.len() + suffix.len());
    data.extend_from_slice(prefix);
    data.extend_from_slice(suffix);
    let suf_off = DATA_BASE
        .checked_add(pre_len)
        .ok_or_else(|| WebTargetError::WasmEmit("DATA_BASE overflow".to_string()))?;

    // Params: 0=in_ptr, 1=in_len, 2=out_ptr, 3=out_cap. Extra locals: 4=i, 5=dst, 6=total.
    let mut body = Vec::with_capacity(256);

    // Guard in_len <= 65536 (prevents integer wrap)
    emit_local_get(&mut body, 1);
    emit_i32_const(&mut body, 65_536);
    body.push(0x4b); // i32.gt_u
    body.extend_from_slice(&[0x04, 0x40]);
    emit_i32_const(&mut body, -1);
    body.push(0x0f);
    body.push(0x0b);

    // total = fixed_len + in_len
    emit_local_get(&mut body, 1);
    emit_i32_const(&mut body, fixed_len as i32);
    body.push(0x6a); // i32.add
    emit_local_tee(&mut body, 6);
    // if total > out_cap { return -1; }
    emit_local_get(&mut body, 3);
    body.push(0x4b); // i32.gt_u
    body.extend_from_slice(&[0x04, 0x40]);
    emit_i32_const(&mut body, -1);
    body.push(0x0f);
    body.push(0x0b);

    // dst = out_ptr
    emit_local_get(&mut body, 2);
    emit_local_set(&mut body, 5);

    // 1. copy prefix
    emit_copy_const_to_dst(&mut body, DATA_BASE, pre_len, 5, 4);

    // 2. store le32(in_len) at dst, dst += 4
    emit_local_get(&mut body, 5);
    emit_local_get(&mut body, 1);
    body.extend_from_slice(&[0x36, 0x00, 0x00]); // i32.store align=0 offset=0
    emit_local_get(&mut body, 5);
    emit_i32_const(&mut body, 4);
    body.push(0x6a);
    emit_local_set(&mut body, 5);

    // 3. copy in_ptr[0..in_len] -> dst
    emit_copy_in_to_dst(&mut body, 0, 1, 5, 4);

    // 4. copy suffix
    emit_copy_const_to_dst(&mut body, suf_off, suf_len, 5, 4);

    // return total
    emit_local_get(&mut body, 6);

    build_wrela_step_module(&body, 3, &data)
}

fn emit_checked_net_detwasm(
    kind: NetKind,
    allowlist: &OriginAllowlist,
) -> Result<Vec<u8>, WebTargetError> {
    let mut data = Vec::new();
    let mut spans: Vec<(u32, u32)> = Vec::with_capacity(allowlist.origins().len());
    for origin in allowlist.origins() {
        let off = DATA_BASE
            .checked_add(
                u32::try_from(data.len())
                    .map_err(|_| WebTargetError::WasmEmit("data offset overflow".to_string()))?,
            )
            .ok_or_else(|| WebTargetError::WasmEmit("DATA_BASE overflow".to_string()))?;
        let bytes = origin.as_bytes();
        let len = u32::try_from(bytes.len())
            .map_err(|_| WebTargetError::WasmEmit("origin len overflow".to_string()))?;
        data.extend_from_slice(bytes);
        spans.push((off, len));
    }

    // Params: 0=in_ptr, 1=in_len, 2=out_ptr, 3=out_cap.
    // Extra locals: 4=i, 5=dst, 6=matched, 7=ok_cur, 8=total.
    let mut body = Vec::with_capacity(512);

    // Guard in_len <= 65536 and total = 5 + in_len <= out_cap
    emit_local_get(&mut body, 1);
    emit_i32_const(&mut body, 65_536);
    body.push(0x4b);
    body.extend_from_slice(&[0x04, 0x40]);
    emit_i32_const(&mut body, -1);
    body.push(0x0f);
    body.push(0x0b);

    emit_local_get(&mut body, 1);
    emit_i32_const(&mut body, 5);
    body.push(0x6a);
    emit_local_tee(&mut body, 8);
    emit_local_get(&mut body, 3);
    body.push(0x4b);
    body.extend_from_slice(&[0x04, 0x40]);
    emit_i32_const(&mut body, -1);
    body.push(0x0f);
    body.push(0x0b);

    // matched = 0
    emit_i32_const(&mut body, 0);
    emit_local_set(&mut body, 6);

    for (off, olen) in spans {
        // if matched == 0 && in_len >= olen
        emit_local_get(&mut body, 6);
        body.push(0x45); // i32.eqz
        emit_local_get(&mut body, 1);
        emit_i32_const(&mut body, olen as i32);
        body.push(0x4f); // i32.ge_u
        body.push(0x71); // i32.and
        body.extend_from_slice(&[0x04, 0x40]); // if void

        // boundary check: in_len == olen || mem[in_ptr + olen] == '/' (0x2f)
        emit_local_get(&mut body, 1);
        emit_i32_const(&mut body, olen as i32);
        body.push(0x46); // i32.eq
        body.extend_from_slice(&[0x04, 0x7f]); // if i32
        emit_i32_const(&mut body, 1);
        body.push(0x05); // else
        emit_local_get(&mut body, 0);
        emit_i32_const(&mut body, olen as i32);
        body.push(0x6a);
        body.extend_from_slice(&[0x2d, 0x00, 0x00]); // i32.load8_u
        emit_i32_const(&mut body, i32::from(b'/'));
        body.push(0x46); // i32.eq
        body.push(0x0b); // end if
        emit_local_set(&mut body, 7); // ok_cur

        // if ok_cur != 0 { compare all olen bytes }
        emit_local_get(&mut body, 7);
        body.extend_from_slice(&[0x04, 0x40]);
        emit_i32_const(&mut body, 0);
        emit_local_set(&mut body, 4);
        body.extend_from_slice(&[0x02, 0x40]); // block
        body.extend_from_slice(&[0x03, 0x40]); // loop
        emit_local_get(&mut body, 4);
        emit_i32_const(&mut body, olen as i32);
        body.push(0x4f); // i32.ge_u
        emit_br_if(&mut body, 1);
        // compare mem[in_ptr + i] vs mem[off + i]
        emit_local_get(&mut body, 0);
        emit_local_get(&mut body, 4);
        body.push(0x6a);
        body.extend_from_slice(&[0x2d, 0x00, 0x00]);
        emit_i32_const(&mut body, off as i32);
        emit_local_get(&mut body, 4);
        body.push(0x6a);
        body.extend_from_slice(&[0x2d, 0x00, 0x00]);
        body.push(0x47); // i32.ne
        body.extend_from_slice(&[0x04, 0x40]);
        emit_i32_const(&mut body, 0);
        emit_local_set(&mut body, 7);
        emit_br(&mut body, 2); // break out of block
        body.push(0x0b);
        emit_local_get(&mut body, 4);
        emit_i32_const(&mut body, 1);
        body.push(0x6a);
        emit_local_set(&mut body, 4);
        emit_br(&mut body, 0);
        body.push(0x0b); // end loop
        body.push(0x0b); // end block
        // if ok_cur != 0 { matched = 1; }
        emit_local_get(&mut body, 7);
        body.extend_from_slice(&[0x04, 0x40]);
        emit_i32_const(&mut body, 1);
        emit_local_set(&mut body, 6);
        body.push(0x0b);
        body.push(0x0b); // end if ok_cur
        body.push(0x0b); // end if matched == 0 && in_len >= olen
    }

    // Write effect frame header:
    // if matched != 0: [eff_tag, le32(in_len), url...]
    // else:            [EFF_LOG_FAULT (0x10), le32(ERR_ORIGIN_DENIED), url...]
    emit_local_get(&mut body, 6);
    body.extend_from_slice(&[0x04, 0x40]);
    emit_local_get(&mut body, 2);
    emit_i32_const(&mut body, i32::from(kind.effect_tag()));
    body.extend_from_slice(&[0x3a, 0x00, 0x00]); // i32.store8
    emit_local_get(&mut body, 2);
    emit_i32_const(&mut body, 1);
    body.push(0x6a);
    emit_local_get(&mut body, 1);
    body.extend_from_slice(&[0x36, 0x00, 0x00]); // i32.store
    body.push(0x05); // else -> FailClosedExternal LOG_FAULT
    emit_local_get(&mut body, 2);
    emit_i32_const(&mut body, i32::from(EFF_LOG_FAULT));
    body.extend_from_slice(&[0x3a, 0x00, 0x00]);
    emit_local_get(&mut body, 2);
    emit_i32_const(&mut body, 1);
    body.push(0x6a);
    emit_i32_const(&mut body, ERR_ORIGIN_DENIED as i32);
    body.extend_from_slice(&[0x36, 0x00, 0x00]);
    body.push(0x0b);

    // dst = out_ptr + 5; copy in_ptr[0..in_len] -> dst
    emit_local_get(&mut body, 2);
    emit_i32_const(&mut body, 5);
    body.push(0x6a);
    emit_local_set(&mut body, 5);
    emit_copy_in_to_dst(&mut body, 0, 1, 5, 4);

    // return total
    emit_local_get(&mut body, 8);

    build_wrela_step_module(&body, 5, &data)
}

fn emit_copy_const_to_dst(
    body: &mut Vec<u8>,
    src_addr: u32,
    len: u32,
    dst_local: u32,
    idx_local: u32,
) {
    if len == 0 {
        return;
    }
    emit_i32_const(body, 0);
    emit_local_set(body, idx_local);
    body.extend_from_slice(&[0x02, 0x40]); // block
    body.extend_from_slice(&[0x03, 0x40]); // loop
    emit_local_get(body, idx_local);
    emit_i32_const(body, len as i32);
    body.push(0x4f); // i32.ge_u
    emit_br_if(body, 1);
    emit_local_get(body, dst_local);
    emit_local_get(body, idx_local);
    body.push(0x6a);
    emit_i32_const(body, src_addr as i32);
    emit_local_get(body, idx_local);
    body.push(0x6a);
    body.extend_from_slice(&[0x2d, 0x00, 0x00]); // i32.load8_u
    body.extend_from_slice(&[0x3a, 0x00, 0x00]); // i32.store8
    emit_local_get(body, idx_local);
    emit_i32_const(body, 1);
    body.push(0x6a);
    emit_local_set(body, idx_local);
    emit_br(body, 0);
    body.push(0x0b); // end loop
    body.push(0x0b); // end block
    emit_local_get(body, dst_local);
    emit_i32_const(body, len as i32);
    body.push(0x6a);
    emit_local_set(body, dst_local);
}

fn emit_copy_in_to_dst(
    body: &mut Vec<u8>,
    in_ptr_local: u32,
    in_len_local: u32,
    dst_local: u32,
    idx_local: u32,
) {
    emit_i32_const(body, 0);
    emit_local_set(body, idx_local);
    body.extend_from_slice(&[0x02, 0x40]); // block
    body.extend_from_slice(&[0x03, 0x40]); // loop
    emit_local_get(body, idx_local);
    emit_local_get(body, in_len_local);
    body.push(0x4f); // i32.ge_u
    emit_br_if(body, 1);
    emit_local_get(body, dst_local);
    emit_local_get(body, idx_local);
    body.push(0x6a);
    emit_local_get(body, in_ptr_local);
    emit_local_get(body, idx_local);
    body.push(0x6a);
    body.extend_from_slice(&[0x2d, 0x00, 0x00]); // i32.load8_u
    body.extend_from_slice(&[0x3a, 0x00, 0x00]); // i32.store8
    emit_local_get(body, idx_local);
    emit_i32_const(body, 1);
    body.push(0x6a);
    emit_local_set(body, idx_local);
    emit_br(body, 0);
    body.push(0x0b); // end loop
    body.push(0x0b); // end block
    emit_local_get(body, dst_local);
    emit_local_get(body, in_len_local);
    body.push(0x6a);
    emit_local_set(body, dst_local);
}

fn build_wrela_step_module(
    body: &[u8],
    extra_i32_locals: u32,
    data: &[u8],
) -> Result<Vec<u8>, WebTargetError> {
    let end_addr = (DATA_BASE as usize)
        .checked_add(data.len())
        .ok_or_else(|| WebTargetError::WasmEmit("linear memory size overflow".to_string()))?;
    let needed_pages = end_addr.div_ceil(PAGE_BYTES).max(4);
    let min_pages = u32::try_from(needed_pages)
        .map_err(|_| WebTargetError::WasmEmit("memory pages exceed u32".to_string()))?;
    let max_pages = min_pages.max(16);

    let mut out = Vec::with_capacity(body.len() + data.len() + 128);
    out.extend_from_slice(&WASM_HEADER);

    // Section 1: Type — (func (param i32 i32 i32 i32) (result i32))
    write_section(
        &mut out,
        SEC_TYPE,
        &[0x01, 0x60, 0x04, 0x7f, 0x7f, 0x7f, 0x7f, 0x01, 0x7f],
    );

    // Section 3: Function — 1 function with type 0
    write_section(&mut out, SEC_FUNCTION, &[0x01, 0x00]);

    // Section 5: Memory — 1 memory with (min, max) limits
    let mut mem_sec = Vec::with_capacity(12);
    write_u32_leb(&mut mem_sec, 1);
    mem_sec.push(0x01); // has_max = true
    write_u32_leb(&mut mem_sec, min_pages);
    write_u32_leb(&mut mem_sec, max_pages);
    write_section(&mut out, SEC_MEMORY, &mem_sec);

    // Section 7: Export — "memory" (0x02, 0) and "wrela_step" (0x00, 0)
    let mut exp_sec = Vec::with_capacity(32);
    write_u32_leb(&mut exp_sec, 2);
    write_export_entry(&mut exp_sec, "memory", 0x02, 0);
    write_export_entry(&mut exp_sec, "wrela_step", 0x00, 0);
    write_section(&mut out, SEC_EXPORT, &exp_sec);

    // Section 10: Code
    let mut func_body = Vec::with_capacity(body.len() + 12);
    if extra_i32_locals == 0 {
        write_u32_leb(&mut func_body, 0);
    } else {
        write_u32_leb(&mut func_body, 1);
        write_u32_leb(&mut func_body, extra_i32_locals);
        func_body.push(0x7f);
    }
    func_body.extend_from_slice(body);
    func_body.push(0x0b); // end function

    let mut code_sec = Vec::with_capacity(func_body.len() + 10);
    write_u32_leb(&mut code_sec, 1);
    write_u32_leb(&mut code_sec, func_body.len() as u32);
    code_sec.extend_from_slice(&func_body);
    write_section(&mut out, SEC_CODE, &code_sec);

    // Section 11: Data (active segment at DATA_BASE)
    if !data.is_empty() {
        let mut data_sec = Vec::with_capacity(data.len() + 24);
        write_u32_leb(&mut data_sec, 1); // 1 segment
        write_u32_leb(&mut data_sec, 0); // memory 0
        emit_i32_const(&mut data_sec, DATA_BASE as i32);
        data_sec.push(0x0b); // end const expr
        write_u32_leb(&mut data_sec, data.len() as u32);
        data_sec.extend_from_slice(data);
        write_section(&mut out, SEC_DATA, &data_sec);
    }

    Ok(out)
}

fn write_export_entry(out: &mut Vec<u8>, name: &str, kind: u8, idx: u32) {
    write_u32_leb(out, name.len() as u32);
    out.extend_from_slice(name.as_bytes());
    out.push(kind);
    write_u32_leb(out, idx);
}

fn write_section(out: &mut Vec<u8>, id: u8, payload: &[u8]) {
    out.push(id);
    write_u32_leb(out, payload.len() as u32);
    out.extend_from_slice(payload);
}

fn emit_local_get(out: &mut Vec<u8>, idx: u32) {
    out.push(0x20);
    write_u32_leb(out, idx);
}

fn emit_local_set(out: &mut Vec<u8>, idx: u32) {
    out.push(0x21);
    write_u32_leb(out, idx);
}

fn emit_local_tee(out: &mut Vec<u8>, idx: u32) {
    out.push(0x22);
    write_u32_leb(out, idx);
}

fn emit_br(out: &mut Vec<u8>, depth: u32) {
    out.push(0x0c);
    write_u32_leb(out, depth);
}

fn emit_br_if(out: &mut Vec<u8>, depth: u32) {
    out.push(0x0d);
    write_u32_leb(out, depth);
}

fn emit_i32_const(out: &mut Vec<u8>, val: i32) {
    out.push(0x41);
    write_i32_leb(out, val);
}

fn write_u32_leb(out: &mut Vec<u8>, mut v: u32) {
    loop {
        let byte = (v & 0x7f) as u8;
        v >>= 7;
        if v == 0 {
            out.push(byte);
            break;
        }
        out.push(byte | 0x80);
    }
}

fn write_i32_leb(out: &mut Vec<u8>, val: i32) {
    let mut v = i64::from(val);
    loop {
        let mut byte = (v & 0x7f) as u8;
        v >>= 7;
        let done = (v == 0 && (byte & 0x40) == 0) || (v == -1 && (byte & 0x40) != 0);
        if !done {
            byte |= 0x80;
        }
        out.push(byte);
        if done {
            break;
        }
    }
}
