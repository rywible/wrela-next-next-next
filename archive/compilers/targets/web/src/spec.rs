//! Parser and structural validator for Category-2 `specs/targets/web/dom_canvas.hol`
//! (`0x3039_xxxx`) and static XSS/LOC auditor for `specs/targets/web/effect_launcher.mjs`.
//!
//! Zero `unsafe`, zero `.unwrap()`, zero `.expect()`, zero `panic!`.

use std::collections::BTreeMap;
use std::path::Path;

use holw_sdk::v2::{
    parse_hol_v2, print_hol_v2_file, Digest128, HolV2Form, V2Term, C_B8, C_BCONS, C_BNIL,
    C_NIB_BASE,
};

use crate::{
    WebTargetError, EFFECT_LAUNCHER_MAX_NBNC_LOC, FORMAT_ID_DETWASM, FORMAT_ID_HOLW_SEED_WASM,
    HOLW_SEED_WASM_MAX_BYTES, TARGET_ID_WEB,
};

// Locked `specs/targets/web/dom_canvas.hol` IDs (`0x3039_xxxx`).
const ID_TARGET_ID: u32 = 0x3039_0000;
const ID_FORMAT_IDS: u32 = 0x3039_0001;
const ID_NAT_OF_U16: u32 = 0x3039_0002;
const ID_NAT_OF_U32: u32 = 0x3039_0003;
const ID_BYTES_CAT: u32 = 0x3039_0006;
const ID_LAUNCHER_LOC_CAP: u32 = 0x3039_0007;
const ID_KSEED_WASM_CAP: u32 = 0x3039_0008;
const ID_KSEED_MAX_MEM_PAGES: u32 = 0x3039_0009;
const ID_EXPORT_NAME: u32 = 0x3039_000A;

const ID_DOM_OP_ROW: u32 = 0x3039_0010;
const ID_ALLOW_ENTRY_ROW: u32 = 0x3039_0011;
const ID_WEB_EFFECT_ROW: u32 = 0x3039_0013;

const ID_WGFX_MAGIC: u32 = 0x3039_1000;
const ID_WGFX_HEADER_BYTES: u32 = 0x3039_1001;
const ID_WGFX_BPP: u32 = 0x3039_1002;
const ID_WGFX_MAX_DIM: u32 = 0x3039_1003;
const ID_WGFX_MAX_BYTES: u32 = 0x3039_1004;

const ID_ORIGIN_THEORY_BLOCK: u32 = 0x3039_2000;
const ID_OPFS_WORKER_ONLY: u32 = 0x3039_2001;
const ID_OPFS_SATISFIES_DURABLE: u32 = 0x3039_2002;
const ID_OPFS_SYNC_API: u32 = 0x3039_2003;
const ID_IDB_DURABILITY: u32 = 0x3039_2004;
const ID_FAIL_TRACE_TAG: u32 = 0x3039_2005;
const ID_SPEC_ROOT: u32 = 0x3039_2FFF;

const C_PAIR_MK: u32 = 0x3000_0025;
const C_BOOL_TRUE: u32 = 0x0000_0064;
const C_BOOL_FALSE: u32 = 0x3000_0002;

/// Forbidden browser sinks banned from `effect_launcher.mjs` (Lock 3 §4.2).
pub const FORBIDDEN_LAUNCHER_SINKS: &[&str] = &[
    "innerHTML",
    "outerHTML",
    "eval",
    "Function",
    "document.write",
    "insertAdjacentHTML",
];

/// Decoded `DOM_OP_ROW` entry from `dom_canvas.hol` (`0x3039_0101..=0x3039_0106`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DomOpSpec {
    pub ext_id: u32,
    pub op_code: u8,
    pub effect_tag: u8,
    pub arity: u8,
    pub kind: u8,
    pub safe: bool,
}

/// Decoded `ALLOW_ENTRY_ROW` entry from `dom_canvas.hol`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AllowEntry {
    pub ext_id: u32,
    pub index: u8,
    pub name: String,
    pub allowed: bool,
    pub category: u8,
}

/// Decoded `<canvas>` `WGFX` specification from `dom_canvas.hol` (`0x3039_1000..=0x3039_1004`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WgfxSpec {
    pub magic: [u8; 4],
    pub header_bytes: u16,
    pub bpp: u16,
    pub max_dim: u16,
    pub max_bytes: u32,
}

/// Decoded `WEB_EFFECT_ROW` entry from `dom_canvas.hol` (`0x3039_2010..=0x3039_2016`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WebEffectSpec {
    pub ext_id: u32,
    pub effect_tag: u8,
    pub storage_theory_block: u16,
    pub worker_only: bool,
    pub fail_closed: bool,
    pub max_bytes: u32,
}

/// Complete validated Category-2 Web specification decoded from `specs/targets/web/dom_canvas.hol`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WebSpec {
    pub pin: Digest128,
    pub def_count: usize,
    pub target_id: u16,
    pub format_id_detwasm: u8,
    pub format_id_kseed_wasm: u8,
    pub launcher_loc_cap: u16,
    pub kseed_wasm_cap: u32,
    pub kseed_max_mem_pages: u16,
    pub export_name: String,
    pub dom_ops: Vec<DomOpSpec>,
    pub safe_tags: Vec<AllowEntry>,
    pub banned_tags: Vec<AllowEntry>,
    pub safe_attrs: Vec<AllowEntry>,
    pub xss_bans: Vec<AllowEntry>,
    pub safe_events: Vec<AllowEntry>,
    pub wgfx: WgfxSpec,
    pub origin_storage_theory_block: u16,
    pub opfs_worker_only: bool,
    pub opfs_satisfies_durable_on_ack: bool,
    pub opfs_sync_api: String,
    pub idb_durability: String,
    pub fail_trace_tag: Vec<u8>,
    pub web_effects: Vec<WebEffectSpec>,
}

/// Static audit report for `specs/targets/web/effect_launcher.mjs`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LauncherAudit {
    pub nbnc_loc: usize,
    pub total_lines: usize,
}

/// Loads and parses `specs/targets/web/dom_canvas.hol` (or fallback `effects.hol`) from disk.
pub fn load_web_spec_from_path(path: &Path) -> Result<WebSpec, WebTargetError> {
    let raw = std::fs::read_to_string(path)
        .map_err(|e| WebTargetError::Io(format!("read {}: {e}", path.display())))?;
    parse_web_spec(&raw)
}

/// Parses and validates canonical `specs/targets/web/dom_canvas.hol` (`0x3039_xxxx`) source,
/// checking its `WRELA-V2-HOLFILE\0` pin, byte-exact roundtrip, and every allowlist/ban table.
pub fn parse_web_spec(raw: &str) -> Result<WebSpec, WebTargetError> {
    let parsed = parse_hol_v2(raw, true)
        .map_err(|e| WebTargetError::SpecParse(format!("parse_hol_v2 failed: {e}")))?;

    let reprinted = print_hol_v2_file(&parsed);
    if reprinted != raw {
        return Err(WebTargetError::SpecInvariant(
            "dom_canvas.hol is not byte-exact canonical .hol v2".to_string(),
        ));
    }

    let mut defs: BTreeMap<u32, &V2Term> = BTreeMap::new();
    for form in &parsed.forms {
        match form {
            HolV2Form::Def { ext_id, rhs, .. } => {
                if *ext_id < 0x3039_0000 || *ext_id > 0x3039_2FFF {
                    return Err(WebTargetError::SpecInvariant(format!(
                        "def ext_id 0x{ext_id:08x} outside 0x3039_0000..=0x3039_2FFF"
                    )));
                }
                if defs.insert(*ext_id, rhs).is_some() {
                    return Err(WebTargetError::SpecInvariant(format!(
                        "duplicate def ext_id 0x{ext_id:08x}"
                    )));
                }
            }
            HolV2Form::DefType { ext_id, .. } => {
                return Err(WebTargetError::SpecInvariant(format!(
                    "unexpected DefType 0x{ext_id:08x} in DefConst-only dom_canvas.hol"
                )));
            }
            HolV2Form::Formula { name, .. } => {
                return Err(WebTargetError::SpecInvariant(format!(
                    "unexpected Formula {name} in DefConst-only dom_canvas.hol"
                )));
            }
        }
    }

    if !defs.contains_key(&ID_SPEC_ROOT) {
        return Err(WebTargetError::SpecInvariant(
            "missing WEB_DOM_CANVAS_SPEC_ROOT (0x3039_2FFF)".to_string(),
        ));
    }

    let target_id = decode_u16(get_def(&defs, ID_TARGET_ID)?)?;
    if target_id != TARGET_ID_WEB {
        return Err(WebTargetError::SpecInvariant(format!(
            "target_id mismatch: expected 0x{TARGET_ID_WEB:04x}, got 0x{target_id:04x}"
        )));
    }

    let (fmt_detwasm, fmt_kseed) = decode_byte_pair(get_def(&defs, ID_FORMAT_IDS)?)?;
    if fmt_detwasm != FORMAT_ID_DETWASM || fmt_kseed != FORMAT_ID_HOLW_SEED_WASM {
        return Err(WebTargetError::SpecInvariant(format!(
            "format_ids mismatch: expected ({FORMAT_ID_DETWASM}, {FORMAT_ID_HOLW_SEED_WASM}), got ({fmt_detwasm}, {fmt_kseed})"
        )));
    }

    let launcher_loc_cap = decode_u16(get_def(&defs, ID_LAUNCHER_LOC_CAP)?)?;
    if usize::from(launcher_loc_cap) > EFFECT_LAUNCHER_MAX_NBNC_LOC {
        return Err(WebTargetError::SpecInvariant(format!(
            "launcher_loc_cap {launcher_loc_cap} exceeds {EFFECT_LAUNCHER_MAX_NBNC_LOC}"
        )));
    }

    let kseed_wasm_cap = decode_u32(get_def(&defs, ID_KSEED_WASM_CAP)?)?;
    if kseed_wasm_cap as usize > HOLW_SEED_WASM_MAX_BYTES {
        return Err(WebTargetError::SpecInvariant(format!(
            "kseed_wasm_cap {kseed_wasm_cap} exceeds {HOLW_SEED_WASM_MAX_BYTES}"
        )));
    }

    let kseed_max_mem_pages = decode_u16(get_def(&defs, ID_KSEED_MAX_MEM_PAGES)?)?;
    let export_name = decode_utf8(get_def(&defs, ID_EXPORT_NAME)?)?;
    if export_name != "wrela_step" {
        return Err(WebTargetError::SpecInvariant(format!(
            "export_name mismatch: expected wrela_step, got {export_name}"
        )));
    }

    let mut dom_ops = Vec::with_capacity(6);
    for id in 0x3039_0101u32..=0x3039_0106u32 {
        dom_ops.push(decode_dom_op_row(id, get_def(&defs, id)?)?);
    }

    let mut safe_tags = Vec::with_capacity(17);
    for id in 0x3039_0110u32..=0x3039_0120u32 {
        let entry = decode_allow_entry(id, get_def(&defs, id)?)?;
        if !entry.allowed {
            return Err(WebTargetError::SpecInvariant(format!(
                "safe tag 0x{id:08x} ({}) marked allowed=false",
                entry.name
            )));
        }
        safe_tags.push(entry);
    }

    let mut banned_tags = Vec::with_capacity(8);
    for id in 0x3039_0130u32..=0x3039_0137u32 {
        let entry = decode_allow_entry(id, get_def(&defs, id)?)?;
        if entry.allowed {
            return Err(WebTargetError::SpecInvariant(format!(
                "banned tag 0x{id:08x} ({}) marked allowed=true",
                entry.name
            )));
        }
        banned_tags.push(entry);
    }

    let mut safe_attrs = Vec::with_capacity(11);
    for id in 0x3039_0140u32..=0x3039_014Au32 {
        let entry = decode_allow_entry(id, get_def(&defs, id)?)?;
        if !entry.allowed {
            return Err(WebTargetError::SpecInvariant(format!(
                "safe attr 0x{id:08x} ({}) marked allowed=false",
                entry.name
            )));
        }
        safe_attrs.push(entry);
    }

    let mut xss_bans = Vec::with_capacity(13);
    for id in 0x3039_0150u32..=0x3039_015Cu32 {
        let entry = decode_allow_entry(id, get_def(&defs, id)?)?;
        if entry.allowed {
            return Err(WebTargetError::SpecInvariant(format!(
                "XSS ban 0x{id:08x} ({}) marked allowed=true",
                entry.name
            )));
        }
        xss_bans.push(entry);
    }

    let mut safe_events = Vec::with_capacity(6);
    for id in 0x3039_0160u32..=0x3039_0165u32 {
        let entry = decode_allow_entry(id, get_def(&defs, id)?)?;
        if !entry.allowed {
            return Err(WebTargetError::SpecInvariant(format!(
                "safe event 0x{id:08x} ({}) marked allowed=false",
                entry.name
            )));
        }
        safe_events.push(entry);
    }

    let magic_bytes = decode_bytes(get_def(&defs, ID_WGFX_MAGIC)?)?;
    if magic_bytes != b"WGFX" {
        return Err(WebTargetError::SpecInvariant(format!(
            "WGFX magic mismatch: {magic_bytes:?}"
        )));
    }
    let wgfx = WgfxSpec {
        magic: *b"WGFX",
        header_bytes: decode_u16(get_def(&defs, ID_WGFX_HEADER_BYTES)?)?,
        bpp: decode_u16(get_def(&defs, ID_WGFX_BPP)?)?,
        max_dim: decode_u16(get_def(&defs, ID_WGFX_MAX_DIM)?)?,
        max_bytes: decode_u32(get_def(&defs, ID_WGFX_MAX_BYTES)?)?,
    };
    if wgfx.header_bytes != 36 || wgfx.bpp != 4 {
        return Err(WebTargetError::SpecInvariant(format!(
            "unexpected WGFX header/bpp: {}/{}",
            wgfx.header_bytes, wgfx.bpp
        )));
    }

    let origin_storage_theory_block = decode_u16(get_def(&defs, ID_ORIGIN_THEORY_BLOCK)?)?;
    if origin_storage_theory_block != 0x3032 {
        return Err(WebTargetError::SpecInvariant(format!(
            "origin_storage theory block mismatch: expected 0x3032, got 0x{origin_storage_theory_block:04x}"
        )));
    }
    let opfs_worker_only = decode_bool(get_def(&defs, ID_OPFS_WORKER_ONLY)?)?;
    let opfs_satisfies_durable_on_ack = decode_bool(get_def(&defs, ID_OPFS_SATISFIES_DURABLE)?)?;
    if !opfs_worker_only || opfs_satisfies_durable_on_ack {
        return Err(WebTargetError::SpecInvariant(
            "OPFS must be worker_only=true and satisfies_durable_on_ack=false".to_string(),
        ));
    }
    let opfs_sync_api = decode_utf8(get_def(&defs, ID_OPFS_SYNC_API)?)?;
    let idb_durability = decode_utf8(get_def(&defs, ID_IDB_DURABILITY)?)?;
    let fail_trace_tag = decode_bytes(get_def(&defs, ID_FAIL_TRACE_TAG)?)?;
    if fail_trace_tag != crate::TAG_V2_FAIL_TRACE {
        return Err(WebTargetError::SpecInvariant(
            "fail_trace_tag mismatch vs WRELA-V2-FAIL-TRACE\\0".to_string(),
        ));
    }

    let mut web_effects = Vec::with_capacity(7);
    for id in 0x3039_2010u32..=0x3039_2016u32 {
        web_effects.push(decode_web_effect_row(id, get_def(&defs, id)?)?);
    }

    Ok(WebSpec {
        pin: parsed.pin,
        def_count: defs.len(),
        target_id,
        format_id_detwasm: fmt_detwasm,
        format_id_kseed_wasm: fmt_kseed,
        launcher_loc_cap,
        kseed_wasm_cap,
        kseed_max_mem_pages,
        export_name,
        dom_ops,
        safe_tags,
        banned_tags,
        safe_attrs,
        xss_bans,
        safe_events,
        wgfx,
        origin_storage_theory_block,
        opfs_worker_only,
        opfs_satisfies_durable_on_ack,
        opfs_sync_api,
        idb_durability,
        fail_trace_tag,
        web_effects,
    })
}

impl WebSpec {
    /// Looks up a safe tag enum index by lowercase HTML tag name, rejecting banned or unknown tags.
    pub fn lookup_safe_tag(&self, name: &str) -> Result<u8, WebTargetError> {
        let lower = name.to_ascii_lowercase();
        if self.banned_tags.iter().any(|b| b.name == lower) {
            return Err(WebTargetError::ForbiddenTag(lower));
        }
        for entry in &self.safe_tags {
            if entry.name == lower {
                return Ok(entry.index);
            }
        }
        Err(WebTargetError::ForbiddenTag(lower))
    }

    /// Looks up a safe attribute enum index by attribute name, rejecting banned or `on*` attributes.
    pub fn lookup_safe_attr(&self, name: &str) -> Result<u8, WebTargetError> {
        let lower = name.to_ascii_lowercase();
        if lower.starts_with("on") {
            return Err(WebTargetError::ForbiddenAttr(lower));
        }
        if self.xss_bans.iter().any(|b| b.name == lower) {
            return Err(WebTargetError::ForbiddenAttr(lower));
        }
        for entry in &self.safe_attrs {
            if entry.name == lower {
                return Ok(entry.index);
            }
        }
        Err(WebTargetError::ForbiddenAttr(lower))
    }

    /// Looks up a safe event enum index by event name.
    pub fn lookup_safe_event(&self, name: &str) -> Result<u8, WebTargetError> {
        let lower = name.to_ascii_lowercase();
        for entry in &self.safe_events {
            if entry.name == lower {
                return Ok(entry.index);
            }
        }
        Err(WebTargetError::InvalidDomPatch(format!(
            "unsupported DOM event: {lower}"
        )))
    }

    /// Validates an attribute value against XSS URI schemes (`javascript:`, `data:text/html`).
    pub fn validate_attr_value(&self, value: &str) -> Result<(), WebTargetError> {
        let norm: String = value
            .chars()
            .filter(|c| !c.is_ascii_whitespace() && !c.is_control())
            .collect::<String>()
            .to_ascii_lowercase();
        if norm.starts_with("javascript:") || norm.starts_with("data:text/html") || norm.starts_with("vbscript:") {
            return Err(WebTargetError::ForbiddenValue(value.to_string()));
        }
        Ok(())
    }
}

/// Audits `specs/targets/web/effect_launcher.mjs` for nbnc LOC `<= 150` and zero forbidden XSS sinks.
pub fn audit_effect_launcher_source(src: &str) -> Result<LauncherAudit, WebTargetError> {
    let mut nbnc = 0usize;
    let mut total = 0usize;
    let mut in_block_comment = false;

    for line in src.lines() {
        total += 1;
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        if in_block_comment {
            if let Some(end_idx) = trimmed.find("*/") {
                in_block_comment = false;
                let rest = trimmed[end_idx + 2..].trim();
                if !rest.is_empty() && !rest.starts_with("//") {
                    nbnc += 1;
                }
            }
            continue;
        }
        if trimmed.starts_with("//") {
            continue;
        }
        if trimmed.starts_with("/*") {
            if !trimmed.contains("*/") {
                in_block_comment = true;
            }
            continue;
        }
        nbnc += 1;
    }

    if nbnc > EFFECT_LAUNCHER_MAX_NBNC_LOC {
        return Err(WebTargetError::LauncherAudit(format!(
            "effect_launcher.mjs has {nbnc} nbnc LOC (hard cap <= {EFFECT_LAUNCHER_MAX_NBNC_LOC})"
        )));
    }

    for &sink in FORBIDDEN_LAUNCHER_SINKS {
        if contains_identifier_or_phrase(src, sink) {
            return Err(WebTargetError::ForbiddenSink(sink.to_string()));
        }
    }

    Ok(LauncherAudit {
        nbnc_loc: nbnc,
        total_lines: total,
    })
}

fn contains_identifier_or_phrase(haystack: &str, needle: &str) -> bool {
    let bytes = haystack.as_bytes();
    let nbytes = needle.as_bytes();
    if nbytes.is_empty() || nbytes.len() > bytes.len() {
        return false;
    }
    let is_ident = |b: u8| b.is_ascii_alphanumeric() || b == b'_' || b == b'$';
    let mut pos = 0usize;
    while let Some(rel) = haystack[pos..].find(needle) {
        let start = pos + rel;
        let end = start + nbytes.len();
        let left_ok = start == 0 || !is_ident(bytes[start - 1]);
        let right_ok = end == bytes.len() || !is_ident(bytes[end]);
        if left_ok && right_ok {
            return true;
        }
        pos = start + 1;
    }
    false
}

fn get_def<'a>(
    defs: &BTreeMap<u32, &'a V2Term>,
    id: u32,
) -> Result<&'a V2Term, WebTargetError> {
    defs.get(&id)
        .copied()
        .ok_or_else(|| WebTargetError::SpecInvariant(format!("missing def 0x{id:08x}")))
}

fn unroll_app(mut tm: &V2Term) -> (u32, Vec<&V2Term>) {
    let mut args = Vec::new();
    while let V2Term::App(f, a) = tm {
        args.push(a.as_ref());
        tm = f.as_ref();
    }
    args.reverse();
    match tm {
        V2Term::Const(id, _) => (*id, args),
        _ => (u32::MAX, args),
    }
}

fn decode_bool(tm: &V2Term) -> Result<bool, WebTargetError> {
    match tm {
        V2Term::Const(id, _) if *id == C_BOOL_TRUE => Ok(true),
        V2Term::Const(id, _) if *id == C_BOOL_FALSE => Ok(false),
        _ => Err(WebTargetError::SpecParse("expected bool constant".to_string())),
    }
}

fn decode_nibble(tm: &V2Term) -> Result<u8, WebTargetError> {
    match tm {
        V2Term::Const(id, _) if *id >= C_NIB_BASE && *id < C_NIB_BASE + 16 => {
            Ok((*id - C_NIB_BASE) as u8)
        }
        _ => Err(WebTargetError::SpecParse("expected nibble constant".to_string())),
    }
}

fn decode_byte(tm: &V2Term) -> Result<u8, WebTargetError> {
    let (head, args) = unroll_app(tm);
    if head != C_B8 || args.len() != 2 {
        return Err(WebTargetError::SpecParse("expected C_B8 lo hi".to_string()));
    }
    let lo = decode_nibble(args[0])?;
    let hi = decode_nibble(args[1])?;
    Ok(lo | (hi << 4))
}

fn decode_u16(tm: &V2Term) -> Result<u16, WebTargetError> {
    let (head, args) = unroll_app(tm);
    if head != ID_NAT_OF_U16 || args.len() != 2 {
        return Err(WebTargetError::SpecParse("expected WEB_NAT_OF_U16".to_string()));
    }
    let b0 = decode_byte(args[0])?;
    let b1 = decode_byte(args[1])?;
    Ok(u16::from_le_bytes([b0, b1]))
}

fn decode_u32(tm: &V2Term) -> Result<u32, WebTargetError> {
    let (head, args) = unroll_app(tm);
    if head != ID_NAT_OF_U32 || args.len() != 4 {
        return Err(WebTargetError::SpecParse("expected WEB_NAT_OF_U32".to_string()));
    }
    let b0 = decode_byte(args[0])?;
    let b1 = decode_byte(args[1])?;
    let b2 = decode_byte(args[2])?;
    let b3 = decode_byte(args[3])?;
    Ok(u32::from_le_bytes([b0, b1, b2, b3]))
}

fn decode_byte_pair(tm: &V2Term) -> Result<(u8, u8), WebTargetError> {
    let (head, args) = unroll_app(tm);
    if head != C_PAIR_MK || args.len() != 2 {
        return Err(WebTargetError::SpecParse("expected Pair of bytes".to_string()));
    }
    Ok((decode_byte(args[0])?, decode_byte(args[1])?))
}

fn decode_bytes(tm: &V2Term) -> Result<Vec<u8>, WebTargetError> {
    let mut out = Vec::new();
    decode_bytes_into(tm, &mut out, 0)?;
    Ok(out)
}

fn decode_bytes_into(tm: &V2Term, out: &mut Vec<u8>, depth: usize) -> Result<(), WebTargetError> {
    if depth > 512 {
        return Err(WebTargetError::SpecParse("byte term nesting too deep".to_string()));
    }
    let (head, args) = unroll_app(tm);
    if head == C_BNIL && args.is_empty() {
        return Ok(());
    }
    if head == C_BCONS && args.len() == 2 {
        out.push(decode_byte(args[0])?);
        return decode_bytes_into(args[1], out, depth + 1);
    }
    if head == ID_BYTES_CAT && args.len() == 2 {
        decode_bytes_into(args[0], out, depth + 1)?;
        return decode_bytes_into(args[1], out, depth + 1);
    }
    Err(WebTargetError::SpecParse(format!(
        "unexpected bytes term head 0x{head:08x}"
    )))
}

fn decode_utf8(tm: &V2Term) -> Result<String, WebTargetError> {
    let bytes = decode_bytes(tm)?;
    String::from_utf8(bytes)
        .map_err(|e| WebTargetError::SpecParse(format!("invalid UTF-8 in .hol bytes: {e}")))
}

fn decode_dom_op_row(ext_id: u32, tm: &V2Term) -> Result<DomOpSpec, WebTargetError> {
    let (head, args) = unroll_app(tm);
    if head != ID_DOM_OP_ROW || args.len() != 5 {
        return Err(WebTargetError::SpecParse(format!(
            "expected DOM_OP_ROW for 0x{ext_id:08x}"
        )));
    }
    Ok(DomOpSpec {
        ext_id,
        op_code: decode_byte(args[0])?,
        effect_tag: decode_byte(args[1])?,
        arity: decode_byte(args[2])?,
        kind: decode_byte(args[3])?,
        safe: decode_bool(args[4])?,
    })
}

fn decode_allow_entry(ext_id: u32, tm: &V2Term) -> Result<AllowEntry, WebTargetError> {
    let (head, args) = unroll_app(tm);
    if head != ID_ALLOW_ENTRY_ROW || args.len() != 4 {
        return Err(WebTargetError::SpecParse(format!(
            "expected ALLOW_ENTRY_ROW for 0x{ext_id:08x}"
        )));
    }
    Ok(AllowEntry {
        ext_id,
        index: decode_byte(args[0])?,
        name: decode_utf8(args[1])?,
        allowed: decode_bool(args[2])?,
        category: decode_byte(args[3])?,
    })
}

fn decode_web_effect_row(ext_id: u32, tm: &V2Term) -> Result<WebEffectSpec, WebTargetError> {
    let (head, args) = unroll_app(tm);
    if head != ID_WEB_EFFECT_ROW || args.len() != 5 {
        return Err(WebTargetError::SpecParse(format!(
            "expected WEB_EFFECT_ROW for 0x{ext_id:08x}"
        )));
    }
    Ok(WebEffectSpec {
        ext_id,
        effect_tag: decode_byte(args[0])?,
        storage_theory_block: decode_u16(args[1])?,
        worker_only: decode_bool(args[2])?,
        fail_closed: decode_bool(args[3])?,
        max_bytes: decode_u32(args[4])?,
    })
}
