//! Stage 5 wire framing (`CK5R`/`CK5O`, `W5EF`/`W5IN`), domain tags,
//! `part check` permission mask (`0x00B8`), `NoHoleReachesCore` validation,
//! and deterministic LE binary / JSON utilities.
//!
//! Zero external crates, zero `unsafe`, zero `HashMap`/`HashSet` iteration.

use std::fmt;

use holw_sdk::v2::{
    hv2_tagged, Digest128, DIGEST_ALG_NAME_V2, DIGEST_ALG_V2, MAGIC_CHK_V2, MAGIC_HOLB_V2,
    WIRE_VERSION_V2,
};

// ============================================================================
// Stage 5 Locked Domain Tags (Lock 2 §0.2)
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
// Locked Part / Frame Constants (Lock 2 §4.3, §5.1, §6.2)
// ============================================================================

pub const PART_ABI_VERSION: i32 = 5;
pub const PART_ID_CHECK: u8 = 2;
/// `CoreAdmit (0x008) | CoreRegisterChecker (0x010) | CoreQuery (0x020) | EmitJson (0x080) = 0x00B8`
pub const PART_CHECK_MASK: u16 = 0x00B8;
pub const MAX_CK_FUEL: u64 = 50_000_000;
pub const MAX_FRAME_BYTES: usize = 16 * 1024 * 1024;

pub const MAGIC_CK5R: &[u8; 4] = b"CK5R";
pub const MAGIC_CK5O: &[u8; 4] = b"CK5O";
pub const MAGIC_W5EF: &[u8; 4] = b"W5EF";
pub const MAGIC_W5IN: &[u8; 4] = b"W5IN";
pub const MAGIC_HLD2: &[u8; 4] = b"HLD2";
pub const MAGIC_MIR2: &[u8; 4] = b"MIR2";
pub const MAGIC_PDF2: &[u8; 4] = b"PDF2";

pub const CK5R_HEADER_BYTES: usize = 32;
pub const CK5O_HEADER_BYTES: usize = 24;
pub const W5_HEADER_BYTES: usize = 16;

// CK5R opcodes (Lock 2 §6.2)
pub const OP_CHECK_CONTRACT: u8 = 0x01;
pub const OP_EXTRACT_GOALS: u8 = 0x02;
pub const OP_STITCH_PROOF: u8 = 0x03;
pub const OP_VERIFY_SALIENCE_AND_EXAMPLES: u8 = 0x04;
pub const OP_SUBMIT_CLAIM: u8 = 0x05;

// CK5O response status
pub const CK_STATUS_OK: u8 = 0;
pub const CK_STATUS_ERR: u8 = 1;
pub const CK_STATUS_OUT_OF_FUEL: u8 = 2;

// W5IN kinds & status (Lock 2 §4.3)
pub const W5IN_KIND_CLI_START: u8 = 1;
pub const W5IN_KIND_EFFECT_REPLY: u8 = 2;
pub const W5IN_STATUS_OK: u8 = 0;
pub const W5IN_STATUS_ERR_IO: u8 = 1;
pub const W5IN_STATUS_ERR_NOT_FOUND: u8 = 2;

// Effect tags (Lock 2 §4.3)
pub const EFF_EXIT: u8 = 0x00;
pub const EFF_READ_FILE: u8 = 0x01;
pub const EFF_WRITE_FILE: u8 = 0x02;
pub const EFF_CORE_ADMIT: u8 = 0x03;
pub const EFF_CORE_REGISTER_CHECKER: u8 = 0x04;
pub const EFF_CORE_QUERY: u8 = 0x05;
pub const EFF_ACTIVATE: u8 = 0x06;
pub const EFF_EMIT_JSON: u8 = 0x07;
pub const EFF_CONJECTURE: u8 = 0x08;
pub const EFF_CATALOG_ENTRY: u8 = 0x09;

// Lock 1 IPC commands (Lock 2 §4.3)
pub const IPC_CMD_ADMIT_HOLB: u8 = 1;
pub const IPC_CMD_REGISTER_CHECKER: u8 = 2;
pub const IPC_CMD_ADMIT_CHK: u8 = 3;
pub const IPC_CMD_HAS_THM: u8 = 5;
pub const IPC_CMD_THM_CANON: u8 = 6;
pub const IPC_CMD_TIP: u8 = 7;
pub const IPC_CMD_LAST_VM: u8 = 8;
pub const IPC_CMD_DEFGRAPH: u8 = 9;

// Kernel / VM status codes (Lock 1)
pub const KERNEL_ERR_REJECT: i32 = -7;
pub const VM_STATUS_OK: u32 = 0;
pub const VM_STATUS_ACCEPT: u32 = 1;
pub const VM_STATUS_FALLBACK: u32 = 2;
pub const VM_STATUS_REJECT: u32 = 3;

pub const DEFAULT_SEED: u64 = 0x5752_454C_4135_0001;

// ============================================================================
// Stage 5 Digest Helpers
// ============================================================================

pub fn hv2_mir(mir2_bytes: &[u8]) -> Digest128 {
    hv2_tagged(TAG_V2_MIR, mir2_bytes)
}

pub fn hv2_defaults(pdf2_bytes: &[u8]) -> Digest128 {
    hv2_tagged(TAG_V2_DEFAULTS, pdf2_bytes)
}

pub fn hv2_module(wasm_bytes: &[u8]) -> Digest128 {
    hv2_tagged(TAG_V2_MODULE, wasm_bytes)
}

pub fn hv2_hld2(hld2_bytes: &[u8]) -> Digest128 {
    hv2_tagged(TAG_V2_HLD2, hld2_bytes)
}

pub fn hv2_hole(hole_payload: &[u8]) -> Digest128 {
    hv2_tagged(TAG_V2_HOLE, hole_payload)
}

// ============================================================================
// Wire Error
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WireError {
    Truncated(&'static str),
    BadMagic(&'static str),
    BadHeader(&'static str),
    InvalidUtf8,
    LimitExceeded(&'static str),
    TrailingBytes(usize),
    UnauthorizedEffect { tag: u8, part_id: u8 },
    HoleReachesCore,
    ForbiddenIpcCmd(u8),
}

impl fmt::Display for WireError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Truncated(ctx) => write!(f, "truncated wire payload: {ctx}"),
            Self::BadMagic(ctx) => write!(f, "bad magic: {ctx}"),
            Self::BadHeader(ctx) => write!(f, "invalid wire header: {ctx}"),
            Self::InvalidUtf8 => write!(f, "invalid UTF-8 string in wire stream"),
            Self::LimitExceeded(ctx) => write!(f, "wire limit exceeded: {ctx}"),
            Self::TrailingBytes(n) => write!(f, "unexpected {n} trailing bytes"),
            Self::UnauthorizedEffect { tag, part_id } => {
                write!(f, "unauthorized effect tag 0x{tag:02x} for part {part_id}")
            }
            Self::HoleReachesCore => {
                write!(f, "NoHoleReachesCore violated: non-HOLB/CHKA blob in CORE_ADMIT")
            }
            Self::ForbiddenIpcCmd(cmd) => write!(f, "forbidden IPC cmd {cmd} for effect tag"),
        }
    }
}

impl std::error::Error for WireError {}

// ============================================================================
// Binary Cursor / Writer (strict little-endian, no varints)
// ============================================================================

pub struct BinReader<'a> {
    buf: &'a [u8],
    pos: usize,
}

impl<'a> BinReader<'a> {
    pub fn new(buf: &'a [u8]) -> Self {
        Self { buf, pos: 0 }
    }

    pub fn pos(&self) -> usize {
        self.pos
    }

    pub fn remaining(&self) -> usize {
        self.buf.len().saturating_sub(self.pos)
    }

    pub fn expect_eof(&self) -> Result<(), WireError> {
        let rem = self.remaining();
        if rem != 0 {
            return Err(WireError::TrailingBytes(rem));
        }
        Ok(())
    }

    pub fn read_exact(&mut self, n: usize, ctx: &'static str) -> Result<&'a [u8], WireError> {
        let end = self
            .pos
            .checked_add(n)
            .ok_or(WireError::LimitExceeded(ctx))?;
        if end > self.buf.len() {
            return Err(WireError::Truncated(ctx));
        }
        let slice = &self.buf[self.pos..end];
        self.pos = end;
        Ok(slice)
    }

    pub fn read_u8(&mut self, ctx: &'static str) -> Result<u8, WireError> {
        Ok(self.read_exact(1, ctx)?[0])
    }

    pub fn read_u16(&mut self, ctx: &'static str) -> Result<u16, WireError> {
        let b = self.read_exact(2, ctx)?;
        Ok(u16::from_le_bytes([b[0], b[1]]))
    }

    pub fn read_u32(&mut self, ctx: &'static str) -> Result<u32, WireError> {
        let b = self.read_exact(4, ctx)?;
        Ok(u32::from_le_bytes([b[0], b[1], b[2], b[3]]))
    }

    pub fn read_u64(&mut self, ctx: &'static str) -> Result<u64, WireError> {
        let b = self.read_exact(8, ctx)?;
        Ok(u64::from_le_bytes([
            b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7],
        ]))
    }

    pub fn read_i64(&mut self, ctx: &'static str) -> Result<i64, WireError> {
        Ok(self.read_u64(ctx)? as i64)
    }

    pub fn read_digest128(&mut self, ctx: &'static str) -> Result<Digest128, WireError> {
        let b = self.read_exact(128, ctx)?;
        let mut out = [0u8; 128];
        out.copy_from_slice(b);
        Ok(Digest128(out))
    }

    pub fn read_bytes(&mut self, max_len: usize, ctx: &'static str) -> Result<Vec<u8>, WireError> {
        let len = self.read_u32(ctx)? as usize;
        if len > max_len {
            return Err(WireError::LimitExceeded(ctx));
        }
        Ok(self.read_exact(len, ctx)?.to_vec())
    }

    pub fn read_str(&mut self, max_len: usize, ctx: &'static str) -> Result<String, WireError> {
        let raw = self.read_bytes(max_len, ctx)?;
        String::from_utf8(raw).map_err(|_| WireError::InvalidUtf8)
    }
}

pub struct BinWriter {
    buf: Vec<u8>,
}

impl Default for BinWriter {
    fn default() -> Self {
        Self::new()
    }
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

    pub fn write_raw(&mut self, bytes: &[u8]) {
        self.buf.extend_from_slice(bytes);
    }

    pub fn write_u8(&mut self, v: u8) {
        self.buf.push(v);
    }

    pub fn write_u16(&mut self, v: u16) {
        self.buf.extend_from_slice(&v.to_le_bytes());
    }

    pub fn write_u32(&mut self, v: u32) {
        self.buf.extend_from_slice(&v.to_le_bytes());
    }

    pub fn write_u64(&mut self, v: u64) {
        self.buf.extend_from_slice(&v.to_le_bytes());
    }

    pub fn write_i64(&mut self, v: i64) {
        self.write_u64(v as u64);
    }

    pub fn write_digest128(&mut self, d: &Digest128) {
        self.buf.extend_from_slice(&d.0);
    }

    pub fn write_bytes(&mut self, data: &[u8]) {
        self.write_u32(data.len() as u32);
        self.buf.extend_from_slice(data);
    }

    pub fn write_str(&mut self, s: &str) {
        self.write_bytes(s.as_bytes());
    }

    pub fn into_bytes(self) -> Vec<u8> {
        self.buf
    }
}

pub fn check_v2_header(r: &mut BinReader<'_>, magic: &[u8; 4], ctx: &'static str) -> Result<(), WireError> {
    let m = r.read_exact(4, ctx)?;
    if m != magic {
        return Err(WireError::BadMagic(ctx));
    }
    let ver = r.read_u8(ctx)?;
    let alg = r.read_u8(ctx)?;
    let res = r.read_u16(ctx)?;
    if ver != WIRE_VERSION_V2 || alg != DIGEST_ALG_V2 || res != 0 {
        return Err(WireError::BadHeader(ctx));
    }
    Ok(())
}

pub fn write_v2_header(w: &mut BinWriter, magic: &[u8; 4]) {
    w.write_raw(magic);
    w.write_u8(WIRE_VERSION_V2);
    w.write_u8(DIGEST_ALG_V2);
    w.write_u16(0);
}

// ============================================================================
// CK5R / CK5O Part Request & Response Frames (Lock 2 §5.1)
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Ck5Request {
    pub op: u8,
    pub fuel_budget: u64,
    pub seed: u64,
    pub body: Vec<u8>,
}

impl Ck5Request {
    pub fn encode(&self) -> Vec<u8> {
        let mut w = BinWriter::with_capacity(CK5R_HEADER_BYTES + self.body.len());
        w.write_raw(MAGIC_CK5R);
        w.write_u8(self.op);
        w.write_raw(&[0, 0, 0]);
        w.write_u64(self.fuel_budget);
        w.write_u64(self.seed);
        w.write_u32(self.body.len() as u32);
        w.write_u32(0);
        w.write_raw(&self.body);
        w.into_bytes()
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, WireError> {
        let mut r = BinReader::new(bytes);
        if r.read_exact(4, "CK5R magic")? != MAGIC_CK5R {
            return Err(WireError::BadMagic("CK5R"));
        }
        let op = r.read_u8("CK5R op")?;
        let pad = r.read_exact(3, "CK5R reserved")?;
        if pad != [0, 0, 0] {
            return Err(WireError::BadHeader("CK5R non-zero reserved"));
        }
        let fuel_budget = r.read_u64("CK5R fuel_budget")?;
        let seed = r.read_u64("CK5R seed")?;
        let body_len = r.read_u32("CK5R body_len")? as usize;
        let pad2 = r.read_u32("CK5R reserved2")?;
        if pad2 != 0 {
            return Err(WireError::BadHeader("CK5R non-zero reserved2"));
        }
        if body_len > MAX_FRAME_BYTES {
            return Err(WireError::LimitExceeded("CK5R body_len"));
        }
        let body = r.read_exact(body_len, "CK5R body")?.to_vec();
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
pub struct Ck5Response {
    pub status: u8,
    pub fuel_used: u64,
    pub body: Vec<u8>,
}

impl Ck5Response {
    pub fn ok(fuel_used: u64, body: Vec<u8>) -> Self {
        Self {
            status: CK_STATUS_OK,
            fuel_used,
            body,
        }
    }

    pub fn err(fuel_used: u64, body: Vec<u8>) -> Self {
        Self {
            status: CK_STATUS_ERR,
            fuel_used,
            body,
        }
    }

    pub fn out_of_fuel(fuel_used: u64, body: Vec<u8>) -> Self {
        Self {
            status: CK_STATUS_OUT_OF_FUEL,
            fuel_used,
            body,
        }
    }

    pub fn encode(&self) -> Vec<u8> {
        let mut w = BinWriter::with_capacity(CK5O_HEADER_BYTES + self.body.len());
        w.write_raw(MAGIC_CK5O);
        w.write_u8(self.status);
        w.write_raw(&[0, 0, 0]);
        w.write_u64(self.fuel_used);
        w.write_u32(self.body.len() as u32);
        w.write_u32(0);
        w.write_raw(&self.body);
        w.into_bytes()
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, WireError> {
        let mut r = BinReader::new(bytes);
        if r.read_exact(4, "CK5O magic")? != MAGIC_CK5O {
            return Err(WireError::BadMagic("CK5O"));
        }
        let status = r.read_u8("CK5O status")?;
        if status > CK_STATUS_OUT_OF_FUEL {
            return Err(WireError::BadHeader("CK5O status"));
        }
        let pad = r.read_exact(3, "CK5O reserved")?;
        if pad != [0, 0, 0] {
            return Err(WireError::BadHeader("CK5O non-zero reserved"));
        }
        let fuel_used = r.read_u64("CK5O fuel_used")?;
        let body_len = r.read_u32("CK5O body_len")? as usize;
        let pad2 = r.read_u32("CK5O reserved2")?;
        if pad2 != 0 {
            return Err(WireError::BadHeader("CK5O non-zero reserved2"));
        }
        if body_len > MAX_FRAME_BYTES {
            return Err(WireError::LimitExceeded("CK5O body_len"));
        }
        let body = r.read_exact(body_len, "CK5O body")?.to_vec();
        r.expect_eof()?;
        Ok(Self {
            status,
            fuel_used,
            body,
        })
    }
}

// ============================================================================
// W5EF / W5IN Effect Frames & C_PART_CHECK_SPEC Gate (Lock 2 §4.3, §6.2)
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct W5EffectFrame {
    pub tag: u8,
    pub part_id: u8,
    pub seq: u32,
    pub body: Vec<u8>,
}

impl W5EffectFrame {
    pub fn encode(&self) -> Vec<u8> {
        let mut w = BinWriter::with_capacity(W5_HEADER_BYTES + self.body.len());
        w.write_raw(MAGIC_W5EF);
        w.write_u8(self.tag);
        w.write_u8(self.part_id);
        w.write_u16(0);
        w.write_u32(self.seq);
        w.write_u32(self.body.len() as u32);
        w.write_raw(&self.body);
        w.into_bytes()
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, WireError> {
        let mut r = BinReader::new(bytes);
        if r.read_exact(4, "W5EF magic")? != MAGIC_W5EF {
            return Err(WireError::BadMagic("W5EF"));
        }
        let tag = r.read_u8("W5EF tag")?;
        let part_id = r.read_u8("W5EF part_id")?;
        let flags = r.read_u16("W5EF flags")?;
        if flags != 0 {
            return Err(WireError::BadHeader("W5EF non-zero flags"));
        }
        let seq = r.read_u32("W5EF seq")?;
        let body_len = r.read_u32("W5EF body_len")? as usize;
        if body_len > MAX_FRAME_BYTES {
            return Err(WireError::LimitExceeded("W5EF body_len"));
        }
        let body = r.read_exact(body_len, "W5EF body")?.to_vec();
        r.expect_eof()?;
        Ok(Self {
            tag,
            part_id,
            seq,
            body,
        })
    }

    /// Mechanical enforcement of `C_PART_CHECK_SPEC`:
    /// 1. `part_id == 2` and `tag` bit set in `PART_CHECK_MASK` (`0x00B8` -> `{3, 4, 5, 7}`).
    /// 2. `CORE_ADMIT` (tag 3) uses IPC `cmd ∈ {1, 3}` AND payload magic is `HOLB` or `CHKA` (`NoHoleReachesCore`).
    /// 3. `CORE_REGISTER_CHECKER` (tag 4) uses IPC `cmd == 2`.
    /// 4. `CORE_QUERY` (tag 5) uses IPC `cmd ∈ {5, 6, 7, 8, 9}`.
    pub fn validate_for_part_check(&self) -> Result<(), WireError> {
        if self.part_id != PART_ID_CHECK {
            return Err(WireError::UnauthorizedEffect {
                tag: self.tag,
                part_id: self.part_id,
            });
        }
        if self.tag >= 16 || ((PART_CHECK_MASK >> self.tag) & 1) == 0 {
            return Err(WireError::UnauthorizedEffect {
                tag: self.tag,
                part_id: self.part_id,
            });
        }
        match self.tag {
            EFF_CORE_ADMIT => {
                if self.body.len() < 12 {
                    return Err(WireError::HoleReachesCore);
                }
                let cmd = self.body[0];
                if cmd != IPC_CMD_ADMIT_HOLB && cmd != IPC_CMD_ADMIT_CHK {
                    return Err(WireError::ForbiddenIpcCmd(cmd));
                }
                let magic = &self.body[8..12];
                if magic != MAGIC_HOLB_V2 && magic != MAGIC_CHK_V2 {
                    return Err(WireError::HoleReachesCore);
                }
                if cmd == IPC_CMD_ADMIT_HOLB && magic != MAGIC_HOLB_V2 {
                    return Err(WireError::HoleReachesCore);
                }
                if cmd == IPC_CMD_ADMIT_CHK && magic != MAGIC_CHK_V2 {
                    return Err(WireError::HoleReachesCore);
                }
            }
            EFF_CORE_REGISTER_CHECKER => {
                if self.body.len() < 8 {
                    return Err(WireError::Truncated("IPC register header"));
                }
                if self.body[0] != IPC_CMD_REGISTER_CHECKER {
                    return Err(WireError::ForbiddenIpcCmd(self.body[0]));
                }
            }
            EFF_CORE_QUERY => {
                if self.body.len() < 8 {
                    return Err(WireError::Truncated("IPC query header"));
                }
                let cmd = self.body[0];
                if !(IPC_CMD_HAS_THM..=IPC_CMD_DEFGRAPH).contains(&cmd) {
                    return Err(WireError::ForbiddenIpcCmd(cmd));
                }
            }
            EFF_EMIT_JSON => {}
            _ => {
                return Err(WireError::UnauthorizedEffect {
                    tag: self.tag,
                    part_id: self.part_id,
                });
            }
        }
        Ok(())
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct W5InputFrame {
    pub kind: u8,
    pub status: u8,
    pub seq: u32,
    pub body: Vec<u8>,
}

impl W5InputFrame {
    pub fn encode(&self) -> Vec<u8> {
        let mut w = BinWriter::with_capacity(W5_HEADER_BYTES + self.body.len());
        w.write_raw(MAGIC_W5IN);
        w.write_u8(self.kind);
        w.write_u8(self.status);
        w.write_u16(0);
        w.write_u32(self.seq);
        w.write_u32(self.body.len() as u32);
        w.write_raw(&self.body);
        w.into_bytes()
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, WireError> {
        let mut r = BinReader::new(bytes);
        if r.read_exact(4, "W5IN magic")? != MAGIC_W5IN {
            return Err(WireError::BadMagic("W5IN"));
        }
        let kind = r.read_u8("W5IN kind")?;
        let status = r.read_u8("W5IN status")?;
        let pad = r.read_u16("W5IN reserved")?;
        if pad != 0 {
            return Err(WireError::BadHeader("W5IN non-zero reserved"));
        }
        let seq = r.read_u32("W5IN seq")?;
        let body_len = r.read_u32("W5IN body_len")? as usize;
        if body_len > MAX_FRAME_BYTES {
            return Err(WireError::LimitExceeded("W5IN body_len"));
        }
        let body = r.read_exact(body_len, "W5IN body")?.to_vec();
        r.expect_eof()?;
        Ok(Self {
            kind,
            status,
            seq,
            body,
        })
    }
}

pub fn encode_ipc_request(cmd: u8, payload: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(8 + payload.len());
    out.push(cmd);
    out.extend_from_slice(&[0u8; 3]);
    out.extend_from_slice(&(payload.len() as u32).to_le_bytes());
    out.extend_from_slice(payload);
    out
}

pub fn encode_ipc_response(status: i32, payload: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(8 + payload.len());
    out.extend_from_slice(&(status as u32).to_le_bytes());
    out.extend_from_slice(&(payload.len() as u32).to_le_bytes());
    out.extend_from_slice(payload);
    out
}

pub fn decode_ipc_response(bytes: &[u8]) -> Result<(i32, &[u8]), WireError> {
    if bytes.len() < 8 {
        return Err(WireError::Truncated("IPC response header"));
    }
    let status = u32::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]) as i32;
    let len = u32::from_le_bytes([bytes[4], bytes[5], bytes[6], bytes[7]]) as usize;
    if bytes.len() != 8 + len {
        return Err(WireError::BadHeader("IPC response length mismatch"));
    }
    Ok((status, &bytes[8..]))
}

/// Checks Lock 2 §6.2 `NoHoleReachesCore` on a raw proof/claim blob before any `CORE_ADMIT`.
pub fn is_admissible_core_blob(blob: &[u8]) -> bool {
    blob.len() >= 4 && (&blob[..4] == MAGIC_HOLB_V2 || &blob[..4] == MAGIC_CHK_V2)
}

// ============================================================================
// Deterministic JSON Helpers (Lock 2 §7.3)
// ============================================================================

pub fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\u000d"),
            '\t' => out.push_str("\\u0009"),
            c if (c as u32) < 0x20 => {
                out.push_str(&format!("\\u{:04x}", c as u32));
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// Format u64 per Lock 2 §7.3: values above `2^53` are hex strings `"0x..."`.
pub fn json_u64_safe(v: u64) -> String {
    if v > (1u64 << 53) {
        format!("\"0x{v:x}\"")
    } else {
        v.to_string()
    }
}

pub fn json_u64_hex(v: u64) -> String {
    format!("\"0x{v:x}\"")
}

pub fn truncate_with_ellipsis(s: &str, max_chars: usize) -> String {
    let count = s.chars().count();
    if count <= max_chars {
        return s.to_string();
    }
    if max_chars == 0 {
        return String::new();
    }
    let mut out: String = s.chars().take(max_chars.saturating_sub(1)).collect();
    out.push('…');
    out
}

pub fn digest_alg_json_field() -> &'static str {
    DIGEST_ALG_NAME_V2
}
