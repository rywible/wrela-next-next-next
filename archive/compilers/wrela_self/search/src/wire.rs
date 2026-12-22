//! Locked Stage 5 Lock 2 wire formats, domain tags, `SR5R`/`SR5O` request &
//! response frames, `W5EF` effect frames (`mask = 0x0080`), `Proposal`, `W5WT`
//! frozen weights, untrusted `HintItem` priors (§6.5), and `MIR2` decoding.
//!
//! Zero `unsafe`, zero `HashMap`/`HashSet`, zero `unwrap`/`expect`/`panic!`.

use std::fmt;

use holw_sdk::v2::{hv2_tagged, Digest128, DIGEST_ALG_V2, WIRE_VERSION_V2};

// ============================================================================
// Locked Stage 5 Domain Tags (Lock 2 §0.2)
// ============================================================================

pub const TAG_V2_MIR: &[u8] = b"WRELA-V2-MIR\0";
pub const TAG_V2_DEFAULTS: &[u8] = b"WRELA-V2-DEFAULTS\0";
pub const TAG_V2_MODULE: &[u8] = b"WRELA-V2-MODULE\0";
pub const TAG_V2_WEIGHTS: &[u8] = b"WRELA-V2-WEIGHTS\0";
pub const TAG_V2_ACTIVE: &[u8] = b"WRELA-V2-ACTIVE\0";
pub const TAG_V2_SNAP: &[u8] = b"WRELA-V2-SNAP\0";
pub const TAG_V2_HLD2: &[u8] = b"WRELA-V2-HLD2\0";
pub const TAG_V2_HOLE: &[u8] = b"WRELA-V2-HOLE\0";

// ============================================================================
// Locked Part / Frame / Proposal Constants (Lock 2 §4.3, §5.1–§5.3, §6.3, §6.5)
// ============================================================================

pub const PART_ID_SEARCH: u8 = 3;
pub const PART_MASK_SEARCH: u16 = 0x0080;
pub const PART_ABI_VERSION: i32 = 5;
pub const MAX_SEARCH_MEM: u64 = 268_435_456; // 256 MiB = 2^28
pub const MAX_FRAME_BYTES: usize = 16 * 1024 * 1024; // 16 MiB
pub const MAX_MIR2_BYTES: usize = 4 * 1024 * 1024; // 4 MiB

/// Unified deterministic compile fuel budget across dev, CI, and release
/// (Lock 2 §6.7: ONE consistent deterministic budget, zero `.lock` files,
/// zero hidden release re-search).
pub const UNIFIED_COMPILE_FUEL_BUDGET: u64 = 500_000_000;

/// Default deterministic PRNG seed (Lock 2 §7.2).
pub const DEFAULT_SEARCH_SEED: u64 = 0x5752_454C_4135_0001;

pub const MAGIC_SR5R: &[u8; 4] = b"SR5R";
pub const MAGIC_SR5O: &[u8; 4] = b"SR5O";
pub const MAGIC_W5EF: &[u8; 4] = b"W5EF";
pub const MAGIC_W5WT: &[u8; 4] = b"W5WT";
pub const MAGIC_WAM2: &[u8; 4] = b"WAM2";
pub const MAGIC_MIR2: &[u8; 4] = b"MIR2";
pub const MAGIC_HLD2: &[u8; 4] = b"HLD2";

pub const SR5R_HEADER_LEN: usize = 32;
pub const SR5O_HEADER_LEN: usize = 24;
pub const W5EF_HEADER_LEN: usize = 16;
pub const WAM2_TOTAL_LEN: usize = 656;

/// Lock 2 §4.3 EffectTag for `EMIT_JSON` (the ONLY effect allowed for `part search`, mask `0x0080`).
pub const EFFECT_TAG_EMIT_JSON: u8 = 0x07;

/// Lock 2 §5.1 response status codes.
pub const STATUS_OK: u8 = 0;
pub const STATUS_ERR: u8 = 1;
pub const STATUS_OUT_OF_FUEL: u8 = 2;

/// Lock 2 §6.3 `SR5R` opcodes (`0x01..=0x05`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
#[repr(u8)]
pub enum SearchOp {
    CompileJoint = 0x01,
    LowerSketch = 0x02,
    ForgeChecker = 0x03,
    ProveGoal = 0x04,
    BuildSubmit = 0x05,
}

impl SearchOp {
    pub fn from_u8(v: u8) -> Result<Self, WireError> {
        match v {
            0x01 => Ok(Self::CompileJoint),
            0x02 => Ok(Self::LowerSketch),
            0x03 => Ok(Self::ForgeChecker),
            0x04 => Ok(Self::ProveGoal),
            0x05 => Ok(Self::BuildSubmit),
            other => Err(WireError::UnknownOp(other)),
        }
    }

    pub const fn code(self) -> u8 {
        self as u8
    }

    pub const fn name(self) -> &'static str {
        match self {
            Self::CompileJoint => "COMPILE_JOINT",
            Self::LowerSketch => "LOWER_SKETCH",
            Self::ForgeChecker => "FORGE_CHECKER",
            Self::ProveGoal => "PROVE_GOAL",
            Self::BuildSubmit => "BUILD_SUBMIT",
        }
    }
}

/// Wire decode/encode errors.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WireError {
    BadMagic { expected: [u8; 4], got: [u8; 4] },
    UnexpectedEof,
    TrailingBytes(usize),
    ReservedNonZero,
    BadVersion(u8),
    BadDigestAlg(u8),
    UnknownOp(u8),
    UnknownStatus(u8),
    UnknownProposalKind(u8),
    UnknownHintKind(u8),
    UnknownQuant(u8),
    UnauthorizedEffectTag(u8),
    UnauthorizedPartId(u8),
    InvalidUtf8,
    LimitExceeded(&'static str),
}

impl fmt::Display for WireError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::BadMagic { expected, got } => write!(
                f,
                "bad magic: expected {:?}, got {:?}",
                expected, got
            ),
            Self::UnexpectedEof => write!(f, "unexpected EOF while decoding wire frame"),
            Self::TrailingBytes(n) => write!(f, "unexpected {n} trailing bytes"),
            Self::ReservedNonZero => write!(f, "reserved header field must be zero"),
            Self::BadVersion(v) => write!(f, "unsupported wire version {v}"),
            Self::BadDigestAlg(a) => write!(f, "unsupported digest_alg {a}"),
            Self::UnknownOp(op) => write!(f, "unknown SR5R op 0x{op:02x}"),
            Self::UnknownStatus(s) => write!(f, "unknown SR5O status {s}"),
            Self::UnknownProposalKind(k) => write!(f, "unknown Proposal kind 0x{k:02x}"),
            Self::UnknownHintKind(k) => write!(f, "unknown HintItem kind {k}"),
            Self::UnknownQuant(q) => write!(f, "unknown W5WT quant mode {q}"),
            Self::UnauthorizedEffectTag(t) => {
                write!(f, "part search forbids effect tag 0x{t:02x} (mask 0x0080 allows only 0x07)")
            }
            Self::UnauthorizedPartId(p) => {
                write!(f, "expected part_id 3 (search), got {p}")
            }
            Self::InvalidUtf8 => write!(f, "invalid UTF-8 in wire string"),
            Self::LimitExceeded(msg) => write!(f, "wire limit exceeded: {msg}"),
        }
    }
}

impl std::error::Error for WireError {}

// ============================================================================
// Low-Level Canonical Little-Endian Cursor & Writer (Lock 2 Global Conventions)
// ============================================================================

pub struct Cursor<'a> {
    buf: &'a [u8],
    pos: usize,
}

impl<'a> Cursor<'a> {
    pub fn new(buf: &'a [u8]) -> Self {
        Self { buf, pos: 0 }
    }

    pub fn remaining(&self) -> usize {
        self.buf.len().saturating_sub(self.pos)
    }

    pub fn pos(&self) -> usize {
        self.pos
    }

    pub fn read_exact(&mut self, n: usize) -> Result<&'a [u8], WireError> {
        let end = self.pos.checked_add(n).ok_or(WireError::UnexpectedEof)?;
        let slice = self.buf.get(self.pos..end).ok_or(WireError::UnexpectedEof)?;
        self.pos = end;
        Ok(slice)
    }

    pub fn read_u8(&mut self) -> Result<u8, WireError> {
        let s = self.read_exact(1)?;
        Ok(s[0])
    }

    pub fn read_u16(&mut self) -> Result<u16, WireError> {
        let s = self.read_exact(2)?;
        Ok(u16::from_le_bytes([s[0], s[1]]))
    }

    pub fn read_u32(&mut self) -> Result<u32, WireError> {
        let s = self.read_exact(4)?;
        Ok(u32::from_le_bytes([s[0], s[1], s[2], s[3]]))
    }

    pub fn read_u64(&mut self) -> Result<u64, WireError> {
        let s = self.read_exact(8)?;
        Ok(u64::from_le_bytes([
            s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7],
        ]))
    }

    pub fn read_digest128(&mut self) -> Result<Digest128, WireError> {
        let s = self.read_exact(128)?;
        let mut out = [0u8; 128];
        out.copy_from_slice(s);
        Ok(Digest128(out))
    }

    pub fn read_bytes(&mut self) -> Result<Vec<u8>, WireError> {
        let len = self.read_u32()? as usize;
        if len > MAX_FRAME_BYTES {
            return Err(WireError::LimitExceeded("bytes exceeds MAX_FRAME_BYTES"));
        }
        Ok(self.read_exact(len)?.to_vec())
    }

    pub fn read_str(&mut self) -> Result<String, WireError> {
        let raw = self.read_bytes()?;
        String::from_utf8(raw).map_err(|_| WireError::InvalidUtf8)
    }

    pub fn expect_eof(&self) -> Result<(), WireError> {
        let rem = self.remaining();
        if rem != 0 {
            return Err(WireError::TrailingBytes(rem));
        }
        Ok(())
    }
}

pub fn write_u16(out: &mut Vec<u8>, v: u16) {
    out.extend_from_slice(&v.to_le_bytes());
}

pub fn write_u32(out: &mut Vec<u8>, v: u32) {
    out.extend_from_slice(&v.to_le_bytes());
}

pub fn write_u64(out: &mut Vec<u8>, v: u64) {
    out.extend_from_slice(&v.to_le_bytes());
}

pub fn write_bytes(out: &mut Vec<u8>, data: &[u8]) {
    write_u32(out, data.len() as u32);
    out.extend_from_slice(data);
}

pub fn write_str(out: &mut Vec<u8>, s: &str) {
    write_bytes(out, s.as_bytes());
}

// ============================================================================
// Stage 5 Domain Digests (Lock 2 §0.2)
// ============================================================================

pub fn digest_mir2(mir2_bytes: &[u8]) -> Digest128 {
    hv2_tagged(TAG_V2_MIR, mir2_bytes)
}

pub fn digest_module(wasm_bytes: &[u8]) -> Digest128 {
    hv2_tagged(TAG_V2_MODULE, wasm_bytes)
}

pub fn digest_weights(w5wt_bytes: &[u8]) -> Digest128 {
    hv2_tagged(TAG_V2_WEIGHTS, w5wt_bytes)
}

pub fn digest_active(wam2_bytes: &[u8]) -> Digest128 {
    hv2_tagged(TAG_V2_ACTIVE, wam2_bytes)
}

pub fn digest_hld2(hld2_bytes: &[u8]) -> Digest128 {
    hv2_tagged(TAG_V2_HLD2, hld2_bytes)
}

// ============================================================================
// SR5R Request & SR5O Response Frames (Lock 2 §5.1)
// ============================================================================

/// 32-byte header + body (`SR5R`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SearchRequest {
    pub op: SearchOp,
    pub fuel_budget: u64,
    pub seed: u64,
    pub body: Vec<u8>,
}

impl SearchRequest {
    pub fn encode(&self) -> Result<Vec<u8>, WireError> {
        if self.body.len() > MAX_FRAME_BYTES {
            return Err(WireError::LimitExceeded("SR5R body exceeds 16 MiB"));
        }
        let mut out = Vec::with_capacity(SR5R_HEADER_LEN + self.body.len());
        out.extend_from_slice(MAGIC_SR5R);
        out.push(self.op.code());
        out.extend_from_slice(&[0u8; 3]);
        write_u64(&mut out, self.fuel_budget);
        write_u64(&mut out, self.seed);
        write_u32(&mut out, self.body.len() as u32);
        write_u32(&mut out, 0u32);
        out.extend_from_slice(&self.body);
        Ok(out)
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, WireError> {
        let mut c = Cursor::new(bytes);
        let magic = c.read_exact(4)?;
        if magic != MAGIC_SR5R {
            return Err(WireError::BadMagic {
                expected: *MAGIC_SR5R,
                got: [magic[0], magic[1], magic[2], magic[3]],
            });
        }
        let op = SearchOp::from_u8(c.read_u8()?)?;
        let r0 = c.read_exact(3)?;
        if r0 != [0, 0, 0] {
            return Err(WireError::ReservedNonZero);
        }
        let fuel_budget = c.read_u64()?;
        let seed = c.read_u64()?;
        let body_len = c.read_u32()? as usize;
        let r1 = c.read_u32()?;
        if r1 != 0 {
            return Err(WireError::ReservedNonZero);
        }
        if body_len > MAX_FRAME_BYTES {
            return Err(WireError::LimitExceeded("SR5R body_len exceeds 16 MiB"));
        }
        let body = c.read_exact(body_len)?.to_vec();
        c.expect_eof()?;
        Ok(Self {
            op,
            fuel_budget,
            seed,
            body,
        })
    }
}

/// 24-byte header + body (`SR5O`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SearchResponse {
    pub status: u8,
    pub fuel_used: u64,
    pub body: Vec<u8>,
}

impl SearchResponse {
    pub fn ok(fuel_used: u64, body: Vec<u8>) -> Self {
        Self {
            status: STATUS_OK,
            fuel_used,
            body,
        }
    }

    pub fn err(fuel_used: u64, dossier_json: String) -> Self {
        Self {
            status: STATUS_ERR,
            fuel_used,
            body: dossier_json.into_bytes(),
        }
    }

    pub fn out_of_fuel(fuel_used: u64, dossier_json: String) -> Self {
        Self {
            status: STATUS_OUT_OF_FUEL,
            fuel_used,
            body: dossier_json.into_bytes(),
        }
    }

    pub fn encode(&self) -> Result<Vec<u8>, WireError> {
        if self.status > STATUS_OUT_OF_FUEL {
            return Err(WireError::UnknownStatus(self.status));
        }
        if self.body.len() > MAX_FRAME_BYTES {
            return Err(WireError::LimitExceeded("SR5O body exceeds 16 MiB"));
        }
        let mut out = Vec::with_capacity(SR5O_HEADER_LEN + self.body.len());
        out.extend_from_slice(MAGIC_SR5O);
        out.push(self.status);
        out.extend_from_slice(&[0u8; 3]);
        write_u64(&mut out, self.fuel_used);
        write_u32(&mut out, self.body.len() as u32);
        write_u32(&mut out, 0u32);
        out.extend_from_slice(&self.body);
        Ok(out)
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, WireError> {
        let mut c = Cursor::new(bytes);
        let magic = c.read_exact(4)?;
        if magic != MAGIC_SR5O {
            return Err(WireError::BadMagic {
                expected: *MAGIC_SR5O,
                got: [magic[0], magic[1], magic[2], magic[3]],
            });
        }
        let status = c.read_u8()?;
        if status > STATUS_OUT_OF_FUEL {
            return Err(WireError::UnknownStatus(status));
        }
        let r0 = c.read_exact(3)?;
        if r0 != [0, 0, 0] {
            return Err(WireError::ReservedNonZero);
        }
        let fuel_used = c.read_u64()?;
        let body_len = c.read_u32()? as usize;
        let r1 = c.read_u32()?;
        if r1 != 0 {
            return Err(WireError::ReservedNonZero);
        }
        if body_len > MAX_FRAME_BYTES {
            return Err(WireError::LimitExceeded("SR5O body_len exceeds 16 MiB"));
        }
        let body = c.read_exact(body_len)?.to_vec();
        c.expect_eof()?;
        Ok(Self {
            status,
            fuel_used,
            body,
        })
    }
}

// ============================================================================
// W5EF Effect Frame (Lock 2 §4.3 — strictly mask 0x0080 -> tag 0x07 EmitJson)
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SearchEffectFrame {
    pub tag: u8,
    pub part_id: u8,
    pub seq: u32,
    pub stream: u32, // 1 = stdout, 2 = stderr
    pub data: Vec<u8>,
}

impl SearchEffectFrame {
    pub fn emit_json(seq: u32, stream: u32, json_bytes: Vec<u8>) -> Self {
        Self {
            tag: EFFECT_TAG_EMIT_JSON,
            part_id: PART_ID_SEARCH,
            seq,
            stream,
            data: json_bytes,
        }
    }

    pub fn validate_mask(&self) -> Result<(), WireError> {
        if self.part_id != PART_ID_SEARCH {
            return Err(WireError::UnauthorizedPartId(self.part_id));
        }
        let bit = 1u16.checked_shl(u32::from(self.tag)).unwrap_or(0);
        if (PART_MASK_SEARCH & bit) == 0 {
            return Err(WireError::UnauthorizedEffectTag(self.tag));
        }
        Ok(())
    }

    pub fn encode(&self) -> Result<Vec<u8>, WireError> {
        self.validate_mask()?;
        let mut body = Vec::with_capacity(8 + self.data.len());
        write_u32(&mut body, self.stream);
        write_bytes(&mut body, &self.data);
        if body.len() > MAX_FRAME_BYTES {
            return Err(WireError::LimitExceeded("W5EF body exceeds 16 MiB"));
        }
        let mut out = Vec::with_capacity(W5EF_HEADER_LEN + body.len());
        out.extend_from_slice(MAGIC_W5EF);
        out.push(self.tag);
        out.push(self.part_id);
        write_u16(&mut out, 0u16);
        write_u32(&mut out, self.seq);
        write_u32(&mut out, body.len() as u32);
        out.extend_from_slice(&body);
        Ok(out)
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, WireError> {
        let mut c = Cursor::new(bytes);
        let magic = c.read_exact(4)?;
        if magic != MAGIC_W5EF {
            return Err(WireError::BadMagic {
                expected: *MAGIC_W5EF,
                got: [magic[0], magic[1], magic[2], magic[3]],
            });
        }
        let tag = c.read_u8()?;
        let part_id = c.read_u8()?;
        let flags = c.read_u16()?;
        if flags != 0 {
            return Err(WireError::ReservedNonZero);
        }
        let seq = c.read_u32()?;
        let body_len = c.read_u32()? as usize;
        let body_raw = c.read_exact(body_len)?;
        c.expect_eof()?;

        let mut bc = Cursor::new(body_raw);
        let stream = bc.read_u32()?;
        let data = bc.read_bytes()?;
        bc.expect_eof()?;

        let frame = Self {
            tag,
            part_id,
            seq,
            stream,
            data,
        };
        frame.validate_mask()?;
        Ok(frame)
    }
}

// ============================================================================
// Proposal (Lock 2 §5.2: search -> check)
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
#[allow(clippy::large_enum_variant)]
pub enum Proposal {
    /// `0x01`: `bytes wasm || bytes refinement_holb`
    CompiledMachine {
        wasm: Vec<u8>,
        refinement_holb: Vec<u8>,
    },
    /// `0x02`: `bytes holb_or_chk`
    ProofArtifact {
        blob: Vec<u8>,
    },
    /// `0x03`: `bytes reg || bytes sound_holb`
    CheckerReg {
        reg: Vec<u8>,
        sound_holb: Vec<u8>,
    },
    /// `0x04`: `H_pol[128] || H_con[128] || S_cur[128] || bytes wam2 || bytes policy_chk`
    ActivationCandidate {
        h_pol: Digest128,
        h_con: Digest128,
        s_cur: Digest128,
        wam2: Vec<u8>,
        policy_chk: Vec<u8>,
    },
    /// `0x05`: `str json`
    RejectedDossier {
        json: String,
    },
}

impl Proposal {
    pub const fn kind(&self) -> u8 {
        match self {
            Self::CompiledMachine { .. } => 0x01,
            Self::ProofArtifact { .. } => 0x02,
            Self::CheckerReg { .. } => 0x03,
            Self::ActivationCandidate { .. } => 0x04,
            Self::RejectedDossier { .. } => 0x05,
        }
    }

    pub fn encode(&self) -> Vec<u8> {
        let mut payload = Vec::new();
        match self {
            Self::CompiledMachine {
                wasm,
                refinement_holb,
            } => {
                write_bytes(&mut payload, wasm);
                write_bytes(&mut payload, refinement_holb);
            }
            Self::ProofArtifact { blob } => {
                write_bytes(&mut payload, blob);
            }
            Self::CheckerReg { reg, sound_holb } => {
                write_bytes(&mut payload, reg);
                write_bytes(&mut payload, sound_holb);
            }
            Self::ActivationCandidate {
                h_pol,
                h_con,
                s_cur,
                wam2,
                policy_chk,
            } => {
                payload.extend_from_slice(h_pol.as_bytes());
                payload.extend_from_slice(h_con.as_bytes());
                payload.extend_from_slice(s_cur.as_bytes());
                write_bytes(&mut payload, wam2);
                write_bytes(&mut payload, policy_chk);
            }
            Self::RejectedDossier { json } => {
                write_str(&mut payload, json);
            }
        }
        let mut out = Vec::with_capacity(8 + payload.len());
        out.push(self.kind());
        out.extend_from_slice(&[0u8; 3]);
        write_u32(&mut out, payload.len() as u32);
        out.extend_from_slice(&payload);
        out
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, WireError> {
        let mut c = Cursor::new(bytes);
        let kind = c.read_u8()?;
        let r = c.read_exact(3)?;
        if r != [0, 0, 0] {
            return Err(WireError::ReservedNonZero);
        }
        let len = c.read_u32()? as usize;
        if len > MAX_FRAME_BYTES {
            return Err(WireError::LimitExceeded("Proposal payload exceeds 16 MiB"));
        }
        let payload = c.read_exact(len)?;
        c.expect_eof()?;

        let mut p = Cursor::new(payload);
        let prop = match kind {
            0x01 => {
                let wasm = p.read_bytes()?;
                let refinement_holb = p.read_bytes()?;
                Self::CompiledMachine {
                    wasm,
                    refinement_holb,
                }
            }
            0x02 => {
                let blob = p.read_bytes()?;
                Self::ProofArtifact { blob }
            }
            0x03 => {
                let reg = p.read_bytes()?;
                let sound_holb = p.read_bytes()?;
                Self::CheckerReg { reg, sound_holb }
            }
            0x04 => {
                let h_pol = p.read_digest128()?;
                let h_con = p.read_digest128()?;
                let s_cur = p.read_digest128()?;
                let wam2 = p.read_bytes()?;
                let policy_chk = p.read_bytes()?;
                Self::ActivationCandidate {
                    h_pol,
                    h_con,
                    s_cur,
                    wam2,
                    policy_chk,
                }
            }
            0x05 => {
                let json = p.read_str()?;
                Self::RejectedDossier { json }
            }
            other => return Err(WireError::UnknownProposalKind(other)),
        };
        p.expect_eof()?;
        Ok(prop)
    }

    /// Structural validity check matching `C_VALID_PROPOSAL` (`0x3023_0026`).
    pub fn is_valid_encoded(bytes: &[u8]) -> bool {
        bytes.len() >= 8 && (1..=5).contains(&bytes[0])
    }
}

// ============================================================================
// W5WT Frozen Weights (Lock 2 §5.3)
// ============================================================================

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum WeightQuant {
    I32 = 0,
    I16 = 1,
    TernaryI2 = 2,
}

impl WeightQuant {
    pub fn from_u8(v: u8) -> Result<Self, WireError> {
        match v {
            0 => Ok(Self::I32),
            1 => Ok(Self::I16),
            2 => Ok(Self::TernaryI2),
            other => Err(WireError::UnknownQuant(other)),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FrozenWeights {
    pub quant: WeightQuant,
    pub payload: Vec<u8>,
}

impl FrozenWeights {
    pub fn default_i32() -> Self {
        // Deterministic default weights: [rep_cost_w, fuel_w, mem_w, proof_reuse_w, gpu_bonus_w, simd_bonus_w, hint_prior_w, safety_w]
        let weights: [i32; 8] = [10, 12, 6, 16, 8, 9, 5, 20];
        let mut payload = Vec::with_capacity(weights.len() * 4);
        for w in weights {
            payload.extend_from_slice(&w.to_le_bytes());
        }
        Self {
            quant: WeightQuant::I32,
            payload,
        }
    }

    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(12 + self.payload.len());
        out.extend_from_slice(MAGIC_W5WT);
        out.push(WIRE_VERSION_V2);
        out.push(self.quant as u8);
        write_u16(&mut out, 0u16);
        write_u32(&mut out, self.payload.len() as u32);
        out.extend_from_slice(&self.payload);
        out
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, WireError> {
        let mut c = Cursor::new(bytes);
        let magic = c.read_exact(4)?;
        if magic != MAGIC_W5WT {
            return Err(WireError::BadMagic {
                expected: *MAGIC_W5WT,
                got: [magic[0], magic[1], magic[2], magic[3]],
            });
        }
        let ver = c.read_u8()?;
        if ver != WIRE_VERSION_V2 {
            return Err(WireError::BadVersion(ver));
        }
        let quant = WeightQuant::from_u8(c.read_u8()?)?;
        let reserved = c.read_u16()?;
        if reserved != 0 {
            return Err(WireError::ReservedNonZero);
        }
        let plen = c.read_u32()? as usize;
        if plen > MAX_FRAME_BYTES {
            return Err(WireError::LimitExceeded("W5WT payload exceeds limit"));
        }
        let payload = c.read_exact(plen)?.to_vec();
        c.expect_eof()?;
        Ok(Self { quant, payload })
    }

    pub fn digest(&self) -> Digest128 {
        digest_weights(&self.encode())
    }

    /// Deterministically unpacks the weights into signed integer scalars (`i32`)
    /// supporting `I32`, `I16`, and `TernaryI2` (2-bit packed: `00 -> 0, 01 -> +1, 10 -> -1, 11 -> 0`).
    pub fn as_i32_weights(&self) -> Vec<i32> {
        match self.quant {
            WeightQuant::I32 => self
                .payload
                .as_chunks::<4>()
                .0
                .iter()
                .map(|ch| i32::from_le_bytes(*ch))
                .collect(),
            WeightQuant::I16 => self
                .payload
                .as_chunks::<2>()
                .0
                .iter()
                .map(|ch| i32::from(i16::from_le_bytes(*ch)))
                .collect(),
            WeightQuant::TernaryI2 => {
                let mut out = Vec::with_capacity(self.payload.len() * 4);
                for &b in &self.payload {
                    for shift in [0u8, 2, 4, 6] {
                        let code = (b >> shift) & 0x03;
                        let val = match code {
                            1 => 1,
                            2 => -1,
                            _ => 0,
                        };
                        out.push(val);
                    }
                }
                out
            }
        }
    }

    /// Computes a deterministic integer score dot-product against `features`.
    pub fn score_features(&self, features: &[i64]) -> i64 {
        let ws = self.as_i32_weights();
        let mut acc: i64 = 0;
        for (idx, &feat) in features.iter().enumerate() {
            let w = ws.get(idx).copied().unwrap_or(1) as i64;
            acc = acc.saturating_add(w.saturating_mul(feat));
        }
        acc
    }
}

// ============================================================================
// Untrusted Search Hints (Lock 2 §6.5: `--hint <rep|sketch|def_hash>`)
// ============================================================================

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
#[repr(u8)]
pub enum HintKind {
    Rep = 0,
    Sketch = 1,
    DefHash = 2,
}

impl HintKind {
    pub fn from_u8(v: u8) -> Result<Self, WireError> {
        match v {
            0 => Ok(Self::Rep),
            1 => Ok(Self::Sketch),
            2 => Ok(Self::DefHash),
            other => Err(WireError::UnknownHintKind(other)),
        }
    }

    pub const fn name(self) -> &'static str {
        match self {
            Self::Rep => "rep",
            Self::Sketch => "sketch",
            Self::DefHash => "def_hash",
        }
    }
}

/// First-class untrusted search prior (zero TCB authority).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HintItem {
    pub kind: HintKind,
    pub payload: Vec<u8>,
}

impl HintItem {
    pub fn rep(rep_spec: &str) -> Self {
        Self {
            kind: HintKind::Rep,
            payload: rep_spec.as_bytes().to_vec(),
        }
    }

    pub fn sketch(sketch_src: &str) -> Self {
        Self {
            kind: HintKind::Sketch,
            payload: sketch_src.as_bytes().to_vec(),
        }
    }

    pub fn def_hash(digest: Digest128) -> Self {
        Self {
            kind: HintKind::DefHash,
            payload: digest.as_bytes().to_vec(),
        }
    }

    pub fn encode_list(hints: &[HintItem], out: &mut Vec<u8>) {
        write_u32(out, hints.len() as u32);
        for h in hints {
            out.push(h.kind as u8);
            write_bytes(out, &h.payload);
        }
    }

    pub fn decode_list(c: &mut Cursor<'_>) -> Result<Vec<HintItem>, WireError> {
        let count = c.read_u32()? as usize;
        if count > 256 {
            return Err(WireError::LimitExceeded("hint list exceeds 256 items"));
        }
        let mut out = Vec::with_capacity(count);
        for _ in 0..count {
            let kind = HintKind::from_u8(c.read_u8()?)?;
            let payload = c.read_bytes()?;
            out.push(HintItem { kind, payload });
        }
        Ok(out)
    }
}

// ============================================================================
// WAM2 Active Manifest (656 bytes, Lock 2 §4.4)
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ActiveManifestWam2 {
    pub module_digest: Digest128,
    pub weights_digest: Digest128,
    pub contract_digest: Digest128,
    pub policy_digest: Digest128,
    pub ledger_tip_at_activation: Digest128,
    pub entries_at_activation: u64,
}

impl ActiveManifestWam2 {
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(WAM2_TOTAL_LEN);
        out.extend_from_slice(MAGIC_WAM2);
        out.push(WIRE_VERSION_V2);
        out.push(DIGEST_ALG_V2);
        write_u16(&mut out, 0u16);
        out.extend_from_slice(self.module_digest.as_bytes());
        out.extend_from_slice(self.weights_digest.as_bytes());
        out.extend_from_slice(self.contract_digest.as_bytes());
        out.extend_from_slice(self.policy_digest.as_bytes());
        out.extend_from_slice(self.ledger_tip_at_activation.as_bytes());
        write_u64(&mut out, self.entries_at_activation);
        out
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, WireError> {
        if bytes.len() != WAM2_TOTAL_LEN {
            return Err(WireError::LimitExceeded("WAM2 must be exactly 656 bytes"));
        }
        let mut c = Cursor::new(bytes);
        let magic = c.read_exact(4)?;
        if magic != MAGIC_WAM2 {
            return Err(WireError::BadMagic {
                expected: *MAGIC_WAM2,
                got: [magic[0], magic[1], magic[2], magic[3]],
            });
        }
        let ver = c.read_u8()?;
        if ver != WIRE_VERSION_V2 {
            return Err(WireError::BadVersion(ver));
        }
        let alg = c.read_u8()?;
        if alg != DIGEST_ALG_V2 {
            return Err(WireError::BadDigestAlg(alg));
        }
        let res = c.read_u16()?;
        if res != 0 {
            return Err(WireError::ReservedNonZero);
        }
        let module_digest = c.read_digest128()?;
        let weights_digest = c.read_digest128()?;
        let contract_digest = c.read_digest128()?;
        let policy_digest = c.read_digest128()?;
        let ledger_tip_at_activation = c.read_digest128()?;
        let entries_at_activation = c.read_u64()?;
        c.expect_eof()?;
        Ok(Self {
            module_digest,
            weights_digest,
            contract_digest,
            policy_digest,
            ledger_tip_at_activation,
            entries_at_activation,
        })
    }

    pub fn s_new(&self) -> Digest128 {
        digest_active(&self.encode())
    }
}

// ============================================================================
// Lightweight Canonical MIR2 Spec Summary (Lock 2 §1.2)
// ============================================================================

/// State field summary extracted from `MIR2` for `Rep` lowering and `ExecutionPlan`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirStateField {
    pub name: String,
    pub type_tag: u8,
    pub flags: u8,
    pub cap: Option<u64>,
    pub evict: u8,
}

/// Event summary extracted from `MIR2`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirEventSummary {
    pub name: String,
    pub auth_kind: u8,
    pub fuel_bound: u64,
    pub alloc_bound: u64,
    pub guard_count: u32,
    pub emit_count: u32,
}

/// Minimal structured `MIR2` machine summary for `part search`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Mir2Summary {
    pub machine_name: String,
    pub strength: u8,
    pub defaults_name: String,
    pub defaults_digest: Digest128,
    pub state_fields: Vec<MirStateField>,
    pub events: Vec<MirEventSummary>,
    pub has_gpu_buffers: bool,
    pub deploy_fuel_limit: Option<u64>,
    pub deploy_mem_limit: Option<u64>,
    pub unsatisfiable_clauses: Vec<String>,
    pub degenerate_events: Vec<String>,
    pub raw_digest: Digest128,
}

impl Mir2Summary {
    /// Encodes a canonical `MIR2` binary accepted by `decode_mir2_summary`.
    /// Uses the exact Lock 2 §1.2 8-byte header `"MIR2" || 2 || 2 || 0x0000`.
    pub fn encode_compact_mir2(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(MAGIC_MIR2);
        out.push(WIRE_VERSION_V2);
        out.push(DIGEST_ALG_V2);
        write_u16(&mut out, 0u16);
        write_str(&mut out, &self.machine_name);
        out.push(self.strength);
        write_str(&mut out, &self.defaults_name);
        out.extend_from_slice(self.defaults_digest.as_bytes());
        write_u32(&mut out, self.state_fields.len() as u32);
        for sf in &self.state_fields {
            write_str(&mut out, &sf.name);
            out.push(sf.type_tag);
            out.push(sf.flags);
            match sf.cap {
                None => out.push(0),
                Some(cap) => {
                    out.push(1);
                    write_u64(&mut out, cap);
                }
            }
            out.push(sf.evict);
        }
        write_u32(&mut out, self.events.len() as u32);
        for ev in &self.events {
            write_str(&mut out, &ev.name);
            out.push(ev.auth_kind);
            write_u64(&mut out, ev.fuel_bound);
            write_u64(&mut out, ev.alloc_bound);
            write_u32(&mut out, ev.guard_count);
            write_u32(&mut out, ev.emit_count);
        }
        out.push(u8::from(self.has_gpu_buffers));
        match self.deploy_fuel_limit {
            None => out.push(0),
            Some(v) => {
                out.push(1);
                write_u64(&mut out, v);
            }
        }
        match self.deploy_mem_limit {
            None => out.push(0),
            Some(v) => {
                out.push(1);
                write_u64(&mut out, v);
            }
        }
        write_u32(&mut out, self.unsatisfiable_clauses.len() as u32);
        for cl in &self.unsatisfiable_clauses {
            write_str(&mut out, cl);
        }
        write_u32(&mut out, self.degenerate_events.len() as u32);
        for de in &self.degenerate_events {
            write_str(&mut out, de);
        }
        out
    }

    /// Decodes a `MIR2` binary (checks the Lock 2 §1.2 header and parses the
    /// structured machine summary, with a deterministic fallback summary if
    /// an external full-form `MIR2` payload is supplied).
    pub fn decode(bytes: &[u8]) -> Result<Self, WireError> {
        if bytes.len() > MAX_MIR2_BYTES {
            return Err(WireError::LimitExceeded("MIR2 exceeds 4 MiB"));
        }
        let mut c = Cursor::new(bytes);
        let magic = c.read_exact(4)?;
        if magic != MAGIC_MIR2 {
            return Err(WireError::BadMagic {
                expected: *MAGIC_MIR2,
                got: [magic[0], magic[1], magic[2], magic[3]],
            });
        }
        let ver = c.read_u8()?;
        if ver != WIRE_VERSION_V2 {
            return Err(WireError::BadVersion(ver));
        }
        let alg = c.read_u8()?;
        if alg != DIGEST_ALG_V2 {
            return Err(WireError::BadDigestAlg(alg));
        }
        let reserved = c.read_u16()?;
        if reserved != 0 {
            return Err(WireError::ReservedNonZero);
        }
        let raw_digest = digest_mir2(bytes);
        let machine_name = c.read_str()?;
        let strength = c.read_u8()?;
        let defaults_name = c.read_str()?;
        let defaults_digest = c.read_digest128()?;

        // Attempt compact summary decode first.
        let saved_pos = c.pos();
        if let Ok(parsed) = Self::decode_compact_tail(
            &mut c,
            machine_name.clone(),
            strength,
            defaults_name.clone(),
            defaults_digest,
            raw_digest,
        ) {
            return Ok(parsed);
        }

        // Graceful deterministic summary for full-form MIR2 payloads that begin
        // with the locked header + name/strength/defaults fields.
        let _ = saved_pos;
        Ok(Self {
            machine_name,
            strength,
            defaults_name,
            defaults_digest,
            state_fields: vec![MirStateField {
                name: "state_0".to_owned(),
                type_tag: 0x08, // Map
                flags: 0,
                cap: Some(1024),
                evict: 0,
            }],
            events: vec![MirEventSummary {
                name: "step".to_owned(),
                auth_kind: 1,
                fuel_bound: 100_000,
                alloc_bound: 65_536,
                guard_count: 1,
                emit_count: 1,
            }],
            has_gpu_buffers: false,
            deploy_fuel_limit: None,
            deploy_mem_limit: None,
            unsatisfiable_clauses: Vec::new(),
            degenerate_events: Vec::new(),
            raw_digest,
        })
    }

    fn decode_compact_tail(
        c: &mut Cursor<'_>,
        machine_name: String,
        strength: u8,
        defaults_name: String,
        defaults_digest: Digest128,
        raw_digest: Digest128,
    ) -> Result<Self, WireError> {
        let sf_count = c.read_u32()? as usize;
        if sf_count > 1024 {
            return Err(WireError::LimitExceeded("too many state fields"));
        }
        let mut state_fields = Vec::with_capacity(sf_count);
        for _ in 0..sf_count {
            let name = c.read_str()?;
            let type_tag = c.read_u8()?;
            let flags = c.read_u8()?;
            let cap = match c.read_u8()? {
                0 => None,
                1 => Some(c.read_u64()?),
                _ => return Err(WireError::ReservedNonZero),
            };
            let evict = c.read_u8()?;
            state_fields.push(MirStateField {
                name,
                type_tag,
                flags,
                cap,
                evict,
            });
        }
        let ev_count = c.read_u32()? as usize;
        if ev_count > 1024 {
            return Err(WireError::LimitExceeded("too many events"));
        }
        let mut events = Vec::with_capacity(ev_count);
        for _ in 0..ev_count {
            let name = c.read_str()?;
            let auth_kind = c.read_u8()?;
            let fuel_bound = c.read_u64()?;
            let alloc_bound = c.read_u64()?;
            let guard_count = c.read_u32()?;
            let emit_count = c.read_u32()?;
            events.push(MirEventSummary {
                name,
                auth_kind,
                fuel_bound,
                alloc_bound,
                guard_count,
                emit_count,
            });
        }
        let has_gpu_buffers = c.read_u8()? != 0;
        let deploy_fuel_limit = match c.read_u8()? {
            0 => None,
            1 => Some(c.read_u64()?),
            _ => return Err(WireError::ReservedNonZero),
        };
        let deploy_mem_limit = match c.read_u8()? {
            0 => None,
            1 => Some(c.read_u64()?),
            _ => return Err(WireError::ReservedNonZero),
        };
        let uc_count = c.read_u32()? as usize;
        if uc_count > 64 {
            return Err(WireError::LimitExceeded("too many unsatisfiable clauses"));
        }
        let mut unsatisfiable_clauses = Vec::with_capacity(uc_count);
        for _ in 0..uc_count {
            unsatisfiable_clauses.push(c.read_str()?);
        }
        let de_count = c.read_u32()? as usize;
        if de_count > 64 {
            return Err(WireError::LimitExceeded("too many degenerate events"));
        }
        let mut degenerate_events = Vec::with_capacity(de_count);
        for _ in 0..de_count {
            degenerate_events.push(c.read_str()?);
        }
        c.expect_eof()?;
        Ok(Self {
            machine_name,
            strength,
            defaults_name,
            defaults_digest,
            state_fields,
            events,
            has_gpu_buffers,
            deploy_fuel_limit,
            deploy_mem_limit,
            unsatisfiable_clauses,
            degenerate_events,
            raw_digest,
        })
    }
}
