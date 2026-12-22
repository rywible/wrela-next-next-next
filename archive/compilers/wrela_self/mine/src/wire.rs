//! Locked Stage 5 wire codecs (`MN5R`/`MN5O`, `W5EF`/`W5IN`), strict `C_MINE_NON_AUTHORITY`
//! effect permission gate (`mask = 0x0380`), write-path policy, and §5.4 compact failure dossier.

use std::fmt;

use holw_sdk::v2::{Digest128, DIGEST_ALG_NAME_V2};

use crate::json::{escape_json_str, fmt_u64_hex, truncate_ellipsis};

// ============================================================================
// Locked Constants (Lock 2 §4.3, §5.1, §5.4, §6.4)
// ============================================================================

pub const PART_ABI_VERSION: i32 = 5;

pub const MAGIC_MN5R: &[u8; 4] = b"MN5R";
pub const MAGIC_MN5O: &[u8; 4] = b"MN5O";
pub const MAGIC_W5EF: &[u8; 4] = b"W5EF";
pub const MAGIC_W5IN: &[u8; 4] = b"W5IN";

pub const MN5R_HEADER_LEN: usize = 32;
pub const MN5O_HEADER_LEN: usize = 24;
pub const W5EF_HEADER_LEN: usize = 16;
pub const W5IN_HEADER_LEN: usize = 16;

pub const MAX_FRAME_BYTES: usize = 16 * 1024 * 1024;
pub const MAX_MINE_MEM_BYTES: u64 = 256 * 1024 * 1024;

pub const PART_ID_COORDINATOR: u8 = 0;
pub const PART_ID_LEX_PARSE: u8 = 1;
pub const PART_ID_CHECK: u8 = 2;
pub const PART_ID_SEARCH: u8 = 3;
pub const PART_ID_MINE: u8 = 4;

/// Locked `C_PART_MASK(4)` = `{0x07 EMIT_JSON, 0x08 CONJECTURE, 0x09 CATALOG_ENTRY}`.
pub const MINE_EFFECT_MASK: u32 = (1 << 7) | (1 << 8) | (1 << 9); // 0x0380
/// Authoritative tags `{0x02 WRITE_FILE, 0x03 CORE_ADMIT, 0x04 CORE_REGISTER_CHECKER, 0x06 ACTIVATE}`.
pub const AUTHORITATIVE_EFFECT_MASK: u32 = (1 << 2) | (1 << 3) | (1 << 4) | (1 << 6); // 0x005C
/// All forbidden tags for `part mine`: `{0x00..=0x06}`.
pub const MINE_FORBIDDEN_MASK: u32 = 0x007F;

// Compile-time proof of bitmask disjointness (Lock 2 §4.3).
const _: () = assert!(MINE_EFFECT_MASK == 0x0380);
const _: () = assert!(AUTHORITATIVE_EFFECT_MASK == 0x005C);
const _: () = assert!((MINE_EFFECT_MASK & AUTHORITATIVE_EFFECT_MASK) == 0);
const _: () = assert!((MINE_EFFECT_MASK & MINE_FORBIDDEN_MASK) == 0);

pub const DEFAULT_MINE_SEED: u64 = 0x5752_454C_4135_0001;

// ============================================================================
// EffectTag & MineOp Enums
// ============================================================================

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
#[repr(u8)]
pub enum EffectTag {
    Exit = 0x00,
    ReadFile = 0x01,
    WriteFile = 0x02,
    CoreAdmit = 0x03,
    CoreRegisterChecker = 0x04,
    CoreQuery = 0x05,
    Activate = 0x06,
    EmitJson = 0x07,
    Conjecture = 0x08,
    CatalogEntry = 0x09,
}

impl EffectTag {
    pub fn from_u8(v: u8) -> Option<Self> {
        match v {
            0x00 => Some(Self::Exit),
            0x01 => Some(Self::ReadFile),
            0x02 => Some(Self::WriteFile),
            0x03 => Some(Self::CoreAdmit),
            0x04 => Some(Self::CoreRegisterChecker),
            0x05 => Some(Self::CoreQuery),
            0x06 => Some(Self::Activate),
            0x07 => Some(Self::EmitJson),
            0x08 => Some(Self::Conjecture),
            0x09 => Some(Self::CatalogEntry),
            _ => None,
        }
    }

    pub const fn mask_bit(self) -> u32 {
        1u32 << (self as u8)
    }

    pub const fn is_allowed_for_mine(self) -> bool {
        (MINE_EFFECT_MASK & self.mask_bit()) != 0
    }

    pub const fn name(self) -> &'static str {
        match self {
            Self::Exit => "EXIT",
            Self::ReadFile => "READ_FILE",
            Self::WriteFile => "WRITE_FILE",
            Self::CoreAdmit => "CORE_ADMIT",
            Self::CoreRegisterChecker => "CORE_REGISTER_CHECKER",
            Self::CoreQuery => "CORE_QUERY",
            Self::Activate => "ACTIVATE",
            Self::EmitJson => "EMIT_JSON",
            Self::Conjecture => "CONJECTURE",
            Self::CatalogEntry => "CATALOG_ENTRY",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
#[repr(u8)]
pub enum MineOp {
    Falsify = 0x01,
    DiffSpec = 0x02,
    CatalogMatch = 0x03,
    MineConjectures = 0x04,
    CatalogOp = 0x05,
    ProfileArchive = 0x06,
    DiagnoseProof = 0x07,
    CheckerBench = 0x08,
    OptimizeSpec = 0x09,
}

impl MineOp {
    pub fn from_u8(v: u8) -> Option<Self> {
        match v {
            0x01 => Some(Self::Falsify),
            0x02 => Some(Self::DiffSpec),
            0x03 => Some(Self::CatalogMatch),
            0x04 => Some(Self::MineConjectures),
            0x05 => Some(Self::CatalogOp),
            0x06 => Some(Self::ProfileArchive),
            0x07 => Some(Self::DiagnoseProof),
            0x08 => Some(Self::CheckerBench),
            0x09 => Some(Self::OptimizeSpec),
            _ => None,
        }
    }

    pub const fn name(self) -> &'static str {
        match self {
            Self::Falsify => "FALSIFY",
            Self::DiffSpec => "DIFF_SPEC",
            Self::CatalogMatch => "CATALOG_MATCH",
            Self::MineConjectures => "MINE_CONJECTURES",
            Self::CatalogOp => "CATALOG_OP",
            Self::ProfileArchive => "PROFILE_ARCHIVE",
            Self::DiagnoseProof => "DIAGNOSE_PROOF",
            Self::CheckerBench => "CHECKER_BENCH",
            Self::OptimizeSpec => "OPTIMIZE_SPEC",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum ResponseStatus {
    Ok = 0,
    Err = 1,
    OutOfFuel = 2,
}

impl ResponseStatus {
    pub fn from_u8(v: u8) -> Option<Self> {
        match v {
            0 => Some(Self::Ok),
            1 => Some(Self::Err),
            2 => Some(Self::OutOfFuel),
            _ => None,
        }
    }
}

// ============================================================================
// Wire Errors & Strict Non-Authority Violations
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WireError {
    BadMagic,
    Truncated,
    TrailingBytes,
    ReservedNonZero,
    UnknownOp(u8),
    UnknownTag(u8),
    FrameTooLarge(usize),
    InvalidUtf8,
    UnauthorizedPart { part_id: u8, tag: u8 },
    ForbiddenMineTag { tag: u8 },
    NonMonotonicSeq { expected: u32, got: u32 },
    ForbiddenCatalogPath(String),
    InvalidStatus(u8),
}

impl fmt::Display for WireError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::BadMagic => write!(f, "bad frame magic"),
            Self::Truncated => write!(f, "truncated binary frame"),
            Self::TrailingBytes => write!(f, "unexpected trailing bytes"),
            Self::ReservedNonZero => write!(f, "reserved header bytes must be zero"),
            Self::UnknownOp(op) => write!(f, "unknown MN5R op 0x{op:02x}"),
            Self::UnknownTag(t) => write!(f, "unknown W5EF tag 0x{t:02x}"),
            Self::FrameTooLarge(n) => write!(f, "frame exceeds 16 MiB cap: {n} bytes"),
            Self::InvalidUtf8 => write!(f, "invalid UTF-8 string"),
            Self::UnauthorizedPart { part_id, tag } => {
                write!(f, "part_id {part_id} not authorized for tag 0x{tag:02x}")
            }
            Self::ForbiddenMineTag { tag } => {
                write!(
                    f,
                    "C_MINE_NON_AUTHORITY violation: tag 0x{tag:02x} forbidden under mask 0x0380"
                )
            }
            Self::NonMonotonicSeq { expected, got } => {
                write!(f, "non-monotonic W5EF seq: expected {expected}, got {got}")
            }
            Self::ForbiddenCatalogPath(p) => {
                write!(f, "C_MINE_NON_AUTHORITY violation: forbidden catalog path '{p}'")
            }
            Self::InvalidStatus(s) => write!(f, "invalid MN5O status {s}"),
        }
    }
}

impl std::error::Error for WireError {}

// ============================================================================
// Binary Reader & Writer (Lock 2 Global Conventions: LE, no varints, no floats)
// ============================================================================

#[derive(Debug, Default, Clone)]
pub struct BinWriter {
    buf: Vec<u8>,
}

impl BinWriter {
    pub fn new() -> Self {
        Self { buf: Vec::new() }
    }

    pub fn with_capacity(cap: usize) -> Self {
        Self {
            buf: Vec::with_capacity(cap),
        }
    }

    pub fn push_u8(&mut self, v: u8) {
        self.buf.push(v);
    }

    pub fn push_le16(&mut self, v: u16) {
        self.buf.extend_from_slice(&v.to_le_bytes());
    }

    pub fn push_le32(&mut self, v: u32) {
        self.buf.extend_from_slice(&v.to_le_bytes());
    }

    pub fn push_le64(&mut self, v: u64) {
        self.buf.extend_from_slice(&v.to_le_bytes());
    }

    pub fn push_raw(&mut self, bytes: &[u8]) {
        self.buf.extend_from_slice(bytes);
    }

    pub fn push_bytes(&mut self, bytes: &[u8]) {
        self.push_le32(bytes.len() as u32);
        self.buf.extend_from_slice(bytes);
    }

    pub fn push_str(&mut self, s: &str) {
        self.push_bytes(s.as_bytes());
    }

    pub fn push_digest(&mut self, d: &Digest128) {
        self.buf.extend_from_slice(&d.0);
    }

    pub fn into_bytes(self) -> Vec<u8> {
        self.buf
    }

    pub fn as_slice(&self) -> &[u8] {
        &self.buf
    }
}

pub struct BinReader<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> BinReader<'a> {
    pub fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, pos: 0 }
    }

    pub fn remaining(&self) -> usize {
        self.bytes.len().saturating_sub(self.pos)
    }

    pub fn position(&self) -> usize {
        self.pos
    }

    pub fn expect_eof(&self) -> Result<(), WireError> {
        if self.pos == self.bytes.len() {
            Ok(())
        } else {
            Err(WireError::TrailingBytes)
        }
    }

    pub fn read_raw(&mut self, n: usize) -> Result<&'a [u8], WireError> {
        let end = self.pos.checked_add(n).ok_or(WireError::Truncated)?;
        let slice = self.bytes.get(self.pos..end).ok_or(WireError::Truncated)?;
        self.pos = end;
        Ok(slice)
    }

    pub fn read_u8(&mut self) -> Result<u8, WireError> {
        Ok(self.read_raw(1)?[0])
    }

    pub fn read_le16(&mut self) -> Result<u16, WireError> {
        let s = self.read_raw(2)?;
        Ok(u16::from_le_bytes([s[0], s[1]]))
    }

    pub fn read_le32(&mut self) -> Result<u32, WireError> {
        let s = self.read_raw(4)?;
        Ok(u32::from_le_bytes([s[0], s[1], s[2], s[3]]))
    }

    pub fn read_le64(&mut self) -> Result<u64, WireError> {
        let s = self.read_raw(8)?;
        Ok(u64::from_le_bytes([
            s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7],
        ]))
    }

    pub fn read_bytes(&mut self) -> Result<&'a [u8], WireError> {
        let len = self.read_le32()? as usize;
        if len > MAX_FRAME_BYTES {
            return Err(WireError::FrameTooLarge(len));
        }
        self.read_raw(len)
    }

    pub fn read_str(&mut self) -> Result<String, WireError> {
        let b = self.read_bytes()?;
        std::str::from_utf8(b)
            .map(str::to_owned)
            .map_err(|_| WireError::InvalidUtf8)
    }

    pub fn read_digest(&mut self) -> Result<Digest128, WireError> {
        let b = self.read_raw(128)?;
        let mut out = [0u8; 128];
        out.copy_from_slice(b);
        Ok(Digest128(out))
    }
}

// ============================================================================
// MN5R Request / MN5O Response / W5EF Effect / W5IN Input Frames
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Mn5rRequest {
    pub op: MineOp,
    pub fuel_budget: u64,
    pub seed: u64,
    pub body: Vec<u8>,
}

impl Mn5rRequest {
    pub fn new(op: MineOp, fuel_budget: u64, seed: u64, body: Vec<u8>) -> Self {
        Self {
            op,
            fuel_budget,
            seed,
            body,
        }
    }

    pub fn encode(&self) -> Result<Vec<u8>, WireError> {
        if self.body.len() > MAX_FRAME_BYTES {
            return Err(WireError::FrameTooLarge(self.body.len()));
        }
        let mut w = BinWriter::with_capacity(MN5R_HEADER_LEN + self.body.len());
        w.push_raw(MAGIC_MN5R);
        w.push_u8(self.op as u8);
        w.push_raw(&[0u8; 3]);
        w.push_le64(self.fuel_budget);
        w.push_le64(self.seed);
        w.push_le32(self.body.len() as u32);
        w.push_le32(0);
        w.push_raw(&self.body);
        Ok(w.into_bytes())
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, WireError> {
        let mut r = BinReader::new(bytes);
        if r.read_raw(4)? != MAGIC_MN5R {
            return Err(WireError::BadMagic);
        }
        let op_byte = r.read_u8()?;
        let op = MineOp::from_u8(op_byte).ok_or(WireError::UnknownOp(op_byte))?;
        let rsv = r.read_raw(3)?;
        if rsv != [0u8; 3] {
            return Err(WireError::ReservedNonZero);
        }
        let fuel_budget = r.read_le64()?;
        let seed = r.read_le64()?;
        let body_len = r.read_le32()? as usize;
        let rsv2 = r.read_le32()?;
        if rsv2 != 0 {
            return Err(WireError::ReservedNonZero);
        }
        if body_len > MAX_FRAME_BYTES {
            return Err(WireError::FrameTooLarge(body_len));
        }
        let body = r.read_raw(body_len)?.to_vec();
        r.expect_eof()?;
        Ok(Self {
            op,
            fuel_budget,
            seed,
            body,
        })
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Mn5oResponse {
    pub status: ResponseStatus,
    pub fuel_used: u64,
    pub body: Vec<u8>,
}

impl Mn5oResponse {
    pub fn ok(fuel_used: u64, body: Vec<u8>) -> Self {
        Self {
            status: ResponseStatus::Ok,
            fuel_used,
            body,
        }
    }

    pub fn err(fuel_used: u64, dossier_json: String) -> Self {
        Self {
            status: ResponseStatus::Err,
            fuel_used,
            body: dossier_json.into_bytes(),
        }
    }

    pub fn out_of_fuel(fuel_used: u64, dossier_json: String) -> Self {
        Self {
            status: ResponseStatus::OutOfFuel,
            fuel_used,
            body: dossier_json.into_bytes(),
        }
    }

    pub fn encode(&self) -> Result<Vec<u8>, WireError> {
        if self.body.len() > MAX_FRAME_BYTES {
            return Err(WireError::FrameTooLarge(self.body.len()));
        }
        let mut w = BinWriter::with_capacity(MN5O_HEADER_LEN + self.body.len());
        w.push_raw(MAGIC_MN5O);
        w.push_u8(self.status as u8);
        w.push_raw(&[0u8; 3]);
        w.push_le64(self.fuel_used);
        w.push_le32(self.body.len() as u32);
        w.push_le32(0);
        w.push_raw(&self.body);
        Ok(w.into_bytes())
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, WireError> {
        let mut r = BinReader::new(bytes);
        if r.read_raw(4)? != MAGIC_MN5O {
            return Err(WireError::BadMagic);
        }
        let st_byte = r.read_u8()?;
        let status = ResponseStatus::from_u8(st_byte).ok_or(WireError::InvalidStatus(st_byte))?;
        if r.read_raw(3)? != [0u8; 3] {
            return Err(WireError::ReservedNonZero);
        }
        let fuel_used = r.read_le64()?;
        let body_len = r.read_le32()? as usize;
        if r.read_le32()? != 0 {
            return Err(WireError::ReservedNonZero);
        }
        if body_len > MAX_FRAME_BYTES {
            return Err(WireError::FrameTooLarge(body_len));
        }
        let body = r.read_raw(body_len)?.to_vec();
        r.expect_eof()?;
        Ok(Self {
            status,
            fuel_used,
            body,
        })
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct W5efFrame {
    pub tag: EffectTag,
    pub part_id: u8,
    pub seq: u32,
    pub body: Vec<u8>,
}

impl W5efFrame {
    pub fn encode(&self) -> Result<Vec<u8>, WireError> {
        if self.body.len() > MAX_FRAME_BYTES {
            return Err(WireError::FrameTooLarge(self.body.len()));
        }
        let mut w = BinWriter::with_capacity(W5EF_HEADER_LEN + self.body.len());
        w.push_raw(MAGIC_W5EF);
        w.push_u8(self.tag as u8);
        w.push_u8(self.part_id);
        w.push_le16(0);
        w.push_le32(self.seq);
        w.push_le32(self.body.len() as u32);
        w.push_raw(&self.body);
        Ok(w.into_bytes())
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, WireError> {
        let mut r = BinReader::new(bytes);
        if r.read_raw(4)? != MAGIC_W5EF {
            return Err(WireError::BadMagic);
        }
        let tag_byte = r.read_u8()?;
        let tag = EffectTag::from_u8(tag_byte).ok_or(WireError::UnknownTag(tag_byte))?;
        let part_id = r.read_u8()?;
        if r.read_le16()? != 0 {
            return Err(WireError::ReservedNonZero);
        }
        let seq = r.read_le32()?;
        let body_len = r.read_le32()? as usize;
        if body_len > MAX_FRAME_BYTES {
            return Err(WireError::FrameTooLarge(body_len));
        }
        let body = r.read_raw(body_len)?.to_vec();
        r.expect_eof()?;
        Ok(Self {
            tag,
            part_id,
            seq,
            body,
        })
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct W5inFrame {
    pub kind: u8,
    pub status: u8,
    pub seq: u32,
    pub body: Vec<u8>,
}

impl W5inFrame {
    pub fn effect_reply_ok(seq: u32, body: Vec<u8>) -> Self {
        Self {
            kind: 2,
            status: 0,
            seq,
            body,
        }
    }

    pub fn encode(&self) -> Result<Vec<u8>, WireError> {
        if self.body.len() > MAX_FRAME_BYTES {
            return Err(WireError::FrameTooLarge(self.body.len()));
        }
        let mut w = BinWriter::with_capacity(W5IN_HEADER_LEN + self.body.len());
        w.push_raw(MAGIC_W5IN);
        w.push_u8(self.kind);
        w.push_u8(self.status);
        w.push_le16(0);
        w.push_le32(self.seq);
        w.push_le32(self.body.len() as u32);
        w.push_raw(&self.body);
        Ok(w.into_bytes())
    }
}

// ============================================================================
// Write Path Policy & C_MINE_NON_AUTHORITY Gate (Lock 2 §4.3 & §6.4)
// ============================================================================

/// Validate a `CATALOG_ENTRY` (`0x09`) output path under Lock 2 §4.3.
/// Permits `"-"` (stdout) or safe relative paths strictly outside `archive/catalog/curated/`
/// and all protected governance/TCB zones.
pub fn validate_mine_catalog_out_path(path: &str) -> Result<(), WireError> {
    if path == "-" {
        return Ok(());
    }
    if path.is_empty()
        || path.starts_with('/')
        || path.starts_with('\\')
        || path.contains('\0')
        || path.contains('\\')
    {
        return Err(WireError::ForbiddenCatalogPath(path.to_owned()));
    }
    for comp in path.split('/') {
        if comp.is_empty() || comp == "." || comp == ".." || comp == ".git" {
            return Err(WireError::ForbiddenCatalogPath(path.to_owned()));
        }
    }
    // Strictly forbid archive/catalog/curated/ (Blind-Curator write zone!).
    if path == "archive/catalog/curated" || path.starts_with("archive/catalog/curated/") {
        return Err(WireError::ForbiddenCatalogPath(path.to_owned()));
    }
    // Lock 2 §4.3 protected paths
    const FORBIDDEN_PREFIXES: &[&str] = &[
        "core/",
        "specs/",
        "verification/",
        ".githooks/",
        ".github/",
        ".agents/",
        "docs/tcb.",
        "scripts/",
        "cas/",
    ];
    const FORBIDDEN_EXACT: &[&str] = &[
        "core",
        "specs",
        "verification",
        ".githooks",
        ".github",
        ".agents",
        "AGENTS.md",
        "rust-toolchain.toml",
        "cas",
    ];
    if FORBIDDEN_EXACT.contains(&path)
        || FORBIDDEN_PREFIXES.iter().any(|&p| path.starts_with(p))
    {
        return Err(WireError::ForbiddenCatalogPath(path.to_owned()));
    }
    Ok(())
}

/// Fail-closed authority gate strictly enforcing `C_MINE_NON_AUTHORITY` (`mask = 0x0380`).
#[derive(Debug, Clone, Default)]
pub struct MineAuthorityGate {
    next_seq: u32,
    frames: Vec<W5efFrame>,
}

impl MineAuthorityGate {
    pub fn new() -> Self {
        Self {
            next_seq: 1,
            frames: Vec::new(),
        }
    }

    pub fn next_seq(&self) -> u32 {
        self.next_seq
    }

    pub fn frames(&self) -> &[W5efFrame] {
        &self.frames
    }

    pub fn into_frames(self) -> Vec<W5efFrame> {
        self.frames
    }

    /// Validate an arbitrary raw `W5EF` frame emitted by `part mine` (including DetWasm output).
    pub fn validate_and_record(&mut self, frame: W5efFrame) -> Result<(), WireError> {
        if frame.part_id != PART_ID_MINE {
            return Err(WireError::UnauthorizedPart {
                part_id: frame.part_id,
                tag: frame.tag as u8,
            });
        }
        if !frame.tag.is_allowed_for_mine() {
            return Err(WireError::ForbiddenMineTag {
                tag: frame.tag as u8,
            });
        }
        if frame.seq != self.next_seq {
            return Err(WireError::NonMonotonicSeq {
                expected: self.next_seq,
                got: frame.seq,
            });
        }
        if frame.tag == EffectTag::CatalogEntry {
            let mut r = BinReader::new(&frame.body);
            let out_path = r.read_str()?;
            let _data = r.read_bytes()?;
            r.expect_eof()?;
            validate_mine_catalog_out_path(&out_path)?;
        }
        self.next_seq = self.next_seq.saturating_add(1);
        self.frames.push(frame);
        Ok(())
    }

    /// Attempt to emit any raw tag (used for both normal emission and negative controls).
    pub fn try_emit_raw(
        &mut self,
        part_id: u8,
        tag_byte: u8,
        body: Vec<u8>,
    ) -> Result<(), WireError> {
        let tag = EffectTag::from_u8(tag_byte).ok_or(WireError::UnknownTag(tag_byte))?;
        let frame = W5efFrame {
            tag,
            part_id,
            seq: self.next_seq,
            body,
        };
        self.validate_and_record(frame)
    }

    pub fn emit_json(&mut self, stream: u32, json: &str) -> Result<(), WireError> {
        let mut w = BinWriter::with_capacity(8 + json.len());
        w.push_le32(stream);
        w.push_bytes(json.as_bytes());
        self.validate_and_record(W5efFrame {
            tag: EffectTag::EmitJson,
            part_id: PART_ID_MINE,
            seq: self.next_seq,
            body: w.into_bytes(),
        })
    }

    pub fn emit_conjecture(&mut self, line: &str) -> Result<(), WireError> {
        let clean = line.trim_end_matches('\n');
        self.validate_and_record(W5efFrame {
            tag: EffectTag::Conjecture,
            part_id: PART_ID_MINE,
            seq: self.next_seq,
            body: clean.as_bytes().to_vec(),
        })
    }

    pub fn emit_catalog_entry(&mut self, out_path: &str, data: &[u8]) -> Result<(), WireError> {
        validate_mine_catalog_out_path(out_path)?;
        let mut w = BinWriter::with_capacity(8 + out_path.len() + data.len());
        w.push_str(out_path);
        w.push_bytes(data);
        self.validate_and_record(W5efFrame {
            tag: EffectTag::CatalogEntry,
            part_id: PART_ID_MINE,
            seq: self.next_seq,
            body: w.into_bytes(),
        })
    }
}

// ============================================================================
// Lock 2 §5.4 Compact Failure Dossier (EXACTLY 14 lines <= 50 lines)
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DossierLocation {
    pub file: String,
    pub line: u32,
    pub col: u32,
    pub op_or_pc: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DossierCatalogMatch {
    pub thm_hash_16: String,
    pub name: String,
    pub kind: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DossierVmInfo {
    pub status: u32,
    pub trap: u32,
    pub pc: u32,
    pub fuel_used: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FailureDossier {
    pub source: String,
    pub error_code: String,
    pub failing_goal: String,
    pub expected: String,
    pub actual: String,
    pub location: DossierLocation,
    pub bindings: Vec<(String, String)>,
    pub trace: Vec<String>,
    pub top_catalog_matches: Vec<DossierCatalogMatch>,
    pub cost_delta_by_family: Vec<(String, i64)>,
    pub vm: Option<DossierVmInfo>,
    pub repro_cmd: String,
}

impl FailureDossier {
    /// Render strictly as Lock 2 §5.4 14-line compact JSON (`2 + 12 = 14 <= 50` lines).
    pub fn to_compact_json(&self) -> String {
        let mut out = String::with_capacity(512);
        out.push_str("{\n");
        out.push_str("\"schema_version\":1,\n");
        out.push_str("\"digest_alg\":");
        escape_json_str(DIGEST_ALG_NAME_V2, &mut out);
        out.push_str(",\n");

        out.push_str("\"source\":");
        escape_json_str(&truncate_ellipsis(&self.source, 64), &mut out);
        out.push_str(",\n");

        out.push_str("\"error_code\":");
        escape_json_str(&truncate_ellipsis(&self.error_code, 64), &mut out);
        out.push_str(",\n");

        out.push_str("\"failing_goal\":");
        escape_json_str(&truncate_ellipsis(&self.failing_goal, 240), &mut out);
        out.push_str(",\n");

        out.push_str("\"expected_vs_actual\":{\"expected\":");
        escape_json_str(&truncate_ellipsis(&self.expected, 160), &mut out);
        out.push_str(",\"actual\":");
        escape_json_str(&truncate_ellipsis(&self.actual, 160), &mut out);
        out.push_str("},\n");

        out.push_str("\"location\":{\"file\":");
        escape_json_str(&truncate_ellipsis(&self.location.file, 160), &mut out);
        out.push_str(&format!(
            ",\"line\":{},\"col\":{},\"op_or_pc\":{}}},\n",
            self.location.line, self.location.col, self.location.op_or_pc
        ));

        out.push_str("\"minimal_counterexample\":{\"bindings\":[");
        for (idx, (k, v)) in self.bindings.iter().take(6).enumerate() {
            if idx > 0 {
                out.push(',');
            }
            out.push('[');
            escape_json_str(&truncate_ellipsis(k, 64), &mut out);
            out.push(',');
            escape_json_str(&truncate_ellipsis(v, 96), &mut out);
            out.push(']');
        }
        out.push_str("],\"trace\":[");
        for (idx, step) in self.trace.iter().take(6).enumerate() {
            if idx > 0 {
                out.push(',');
            }
            escape_json_str(&truncate_ellipsis(step, 128), &mut out);
        }
        out.push_str("]},\n");

        out.push_str("\"top_catalog_matches\":[");
        for (idx, m) in self.top_catalog_matches.iter().take(3).enumerate() {
            if idx > 0 {
                out.push(',');
            }
            out.push_str("{\"thm_hash_16\":");
            escape_json_str(&truncate_ellipsis(&m.thm_hash_16, 16), &mut out);
            out.push_str(",\"name\":");
            escape_json_str(&truncate_ellipsis(&m.name, 64), &mut out);
            out.push_str(",\"kind\":");
            escape_json_str(&truncate_ellipsis(&m.kind, 32), &mut out);
            out.push('}');
        }
        out.push_str("],\n");

        let mut sorted_costs = self.cost_delta_by_family.clone();
        sorted_costs.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
        out.push_str("\"cost_delta_by_family\":[");
        for (idx, (fam, delta)) in sorted_costs.iter().take(6).enumerate() {
            if idx > 0 {
                out.push(',');
            }
            out.push('[');
            escape_json_str(&truncate_ellipsis(fam, 64), &mut out);
            out.push(',');
            out.push_str(&delta.to_string());
            out.push(']');
        }
        out.push_str("],\n");

        out.push_str("\"vm\":");
        match &self.vm {
            None => out.push_str("null"),
            Some(vm) => {
                out.push_str(&format!(
                    "{{\"status\":{},\"trap\":{},\"pc\":{},\"fuel_used\":",
                    vm.status, vm.trap, vm.pc
                ));
                escape_json_str(&fmt_u64_hex(vm.fuel_used), &mut out);
                out.push('}');
            }
        }
        out.push_str(",\n");

        out.push_str("\"repro_cmd\":");
        escape_json_str(&truncate_ellipsis(&self.repro_cmd, 240), &mut out);
        out.push_str("\n}\n");
        out
    }
}
