//! Stage 5 `MIR2` canonical binary IR, `PDF2` (`ProjectDefaults`), `SourceMap`,
//! `ErrorSpan`, and `SafeDefaultsV1` (14 laws + 7/7 relaxable override table).
//!
//! Matches Lock 2 §1.2–§1.4, §5.1, §6.7 and `specs/contracts/{machine_ir,defaults}.hol`
//! byte-for-byte.

use alloc::boxed::Box;
use alloc::collections::BTreeSet;
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec::Vec;

use super::hash_v2::{hv2_tagged, TAG_V2_DEFAULTS, TAG_V2_MIR};

pub const MIR2_MAGIC: &[u8; 4] = b"MIR2";
pub const PDF2_MAGIC: &[u8; 4] = b"PDF2";
pub const WIRE_VERSION: u8 = 2;
pub const DIGEST_ALG: u8 = 2;
pub const MAX_MIR2_BYTES: usize = 4 * 1024 * 1024;
pub const MAX_EXPR_DEPTH: usize = 256;
pub const MAX_IDENT_BYTES: usize = 64;
pub const MAX_REASON_BYTES: usize = 256;

// ============================================================================
// Structured Error Span (Lock 2 §5.1)
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ErrorSpan {
    pub code: String,
    pub line: u32,
    pub col: u32,
    pub end_line: u32,
    pub end_col: u32,
    pub msg: String,
}

impl ErrorSpan {
    pub fn new(code: &str, line: u32, col: u32, msg: impl Into<String>) -> Self {
        Self {
            code: code.to_string(),
            line,
            col,
            end_line: line,
            end_col: col,
            msg: msg.into(),
        }
    }

    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::new();
        write_str(&mut out, &self.code);
        out.extend_from_slice(&self.line.to_le_bytes());
        out.extend_from_slice(&self.col.to_le_bytes());
        out.extend_from_slice(&self.end_line.to_le_bytes());
        out.extend_from_slice(&self.end_col.to_le_bytes());
        write_str(&mut out, &self.msg);
        out
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, String> {
        let mut r = BinReader::new(bytes);
        let code = r.read_str()?;
        let line = r.read_u32()?;
        let col = r.read_u32()?;
        let end_line = r.read_u32()?;
        let end_col = r.read_u32()?;
        let msg = r.read_str()?;
        r.expect_eof()?;
        Ok(Self {
            code,
            line,
            col,
            end_line,
            end_col,
            msg,
        })
    }
}

// ============================================================================
// Lexical Validation Helpers (Lock 2 §1.1 rule 3)
// ============================================================================

pub fn is_valid_ident(s: &str) -> bool {
    let b = s.as_bytes();
    if b.is_empty() || b.len() > MAX_IDENT_BYTES {
        return false;
    }
    if !(b[0].is_ascii_alphabetic() || b[0] == b'_') {
        return false;
    }
    for &c in &b[1..] {
        if !(c.is_ascii_alphanumeric() || c == b'_') {
            return false;
        }
    }
    true
}

pub fn is_valid_reason(s: &str) -> bool {
    let b = s.as_bytes();
    if b.len() > MAX_REASON_BYTES {
        return false;
    }
    for &c in b {
        if !(0x20..=0x7E).contains(&c) || c == b'`' {
            return false;
        }
    }
    true
}

// ============================================================================
// SafeDefaultsV1 Laws (1..=14) & Relaxable Split (Lock 2 §1.3)
// ============================================================================

pub const LAW_NO_SILENT_WRAP: u8 = 1;
pub const LAW_EXACT_ARITHMETIC: u8 = 2;
pub const LAW_IN_BOUNDS: u8 = 3;
pub const LAW_ATOMIC_STEP: u8 = 4;
pub const LAW_DETERMINISTIC_TOTAL: u8 = 5;
pub const LAW_BOUNDED_STATE: u8 = 6;
pub const LAW_VALID_MIGRATION: u8 = 7;
pub const LAW_DURABLE_ON_ACK: u8 = 8;
pub const LAW_EXACT_EFFECT_ORDER: u8 = 9;
pub const LAW_FAIL_CLOSED_EXTERNAL: u8 = 10;
pub const LAW_CLOSED_EFFECTS: u8 = 11;
pub const LAW_STRICT_ISOLATION: u8 = 12;
pub const LAW_EXPLICIT_AUTHORIZATION: u8 = 13;
pub const LAW_NO_SECRET_LEAK: u8 = 14;

pub const SAFE_DEFAULTS_V1_ALL: u32 = 0x3FFF;

pub fn law_name(law_id: u8) -> Option<&'static str> {
    match law_id {
        1 => Some("NoSilentWrap"),
        2 => Some("ExactArithmetic"),
        3 => Some("InBounds"),
        4 => Some("AtomicStep"),
        5 => Some("DeterministicTotal"),
        6 => Some("BoundedState"),
        7 => Some("ValidMigration"),
        8 => Some("DurableOnAck"),
        9 => Some("ExactEffectOrder"),
        10 => Some("FailClosedExternal"),
        11 => Some("ClosedEffects"),
        12 => Some("StrictIsolation"),
        13 => Some("ExplicitAuthorization"),
        14 => Some("NoSecretLeak"),
        _ => None,
    }
}

pub fn law_from_name(name: &str) -> Option<u8> {
    match name {
        "NoSilentWrap" => Some(1),
        "ExactArithmetic" => Some(2),
        "InBounds" => Some(3),
        "AtomicStep" => Some(4),
        "DeterministicTotal" => Some(5),
        "BoundedState" => Some(6),
        "ValidMigration" => Some(7),
        "DurableOnAck" => Some(8),
        "ExactEffectOrder" => Some(9),
        "FailClosedExternal" => Some(10),
        "ClosedEffects" => Some(11),
        "StrictIsolation" => Some(12),
        "ExplicitAuthorization" => Some(13),
        "NoSecretLeak" => Some(14),
        _ => None,
    }
}

pub fn law_is_relaxable(law_id: u8) -> bool {
    matches!(law_id, 1 | 2 | 3 | 6 | 8 | 9 | 14)
}

pub fn law_bucket(law_id: u8) -> &'static str {
    if law_is_relaxable(law_id) {
        "relaxable"
    } else {
        "hard"
    }
}

/// Exact table matching `specs/contracts/defaults.hol` (`0x3021_0010 C_OVERRIDE_ALLOWED`).
pub fn override_allowed(law_id: u8, spec_tag: u8) -> bool {
    matches!(
        (law_id, spec_tag),
        (1, 0x01)
            | (2, 0x02)
            | (2, 0x03)
            | (3, 0x0A)
            | (6, 0x08)
            | (8, 0x06)
            | (8, 0x07)
            | (9, 0x04)
            | (9, 0x05)
            | (14, 0x09)
    )
}

// ============================================================================
// Core MIR2 Types (Lock 2 §1.2 + §6.7)
// ============================================================================

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
#[repr(u8)]
pub enum Strength {
    ExactIo = 0,
    ExactBijection = 1,
    OneSidedSound = 2,
    UnderspecDetPar = 3,
    NonAuthoritative = 4,
}

impl Strength {
    pub fn from_u8(v: u8) -> Option<Self> {
        match v {
            0 => Some(Self::ExactIo),
            1 => Some(Self::ExactBijection),
            2 => Some(Self::OneSidedSound),
            3 => Some(Self::UnderspecDetPar),
            4 => Some(Self::NonAuthoritative),
            _ => None,
        }
    }

    pub fn from_str_name(s: &str) -> Option<Self> {
        match s {
            "exact_io" => Some(Self::ExactIo),
            "exact_bijection" => Some(Self::ExactBijection),
            "one_sided_sound" => Some(Self::OneSidedSound),
            "underspec_detpar" => Some(Self::UnderspecDetPar),
            "non_authoritative" => Some(Self::NonAuthoritative),
            _ => None,
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::ExactIo => "exact_io",
            Self::ExactBijection => "exact_bijection",
            Self::OneSidedSound => "one_sided_sound",
            Self::UnderspecDetPar => "underspec_detpar",
            Self::NonAuthoritative => "non_authoritative",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
#[repr(u8)]
pub enum EvictPolicy {
    Reject = 0,
    Fifo = 1,
    Lru = 2,
    Rotate = 3,
}

impl EvictPolicy {
    pub fn from_u8(v: u8) -> Option<Self> {
        match v {
            0 => Some(Self::Reject),
            1 => Some(Self::Fifo),
            2 => Some(Self::Lru),
            3 => Some(Self::Rotate),
            _ => None,
        }
    }

    pub fn from_str_name(s: &str) -> Option<Self> {
        match s {
            "reject" => Some(Self::Reject),
            "fifo" => Some(Self::Fifo),
            "lru" => Some(Self::Lru),
            "rotate" => Some(Self::Rotate),
            _ => None,
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::Reject => "reject",
            Self::Fifo => "fifo",
            Self::Lru => "lru",
            Self::Rotate => "rotate",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
#[repr(u8)]
pub enum BufferElem {
    Bytes = 0,
    U32 = 1,
    U64 = 2,
}

impl BufferElem {
    pub fn from_u8(v: u8) -> Option<Self> {
        match v {
            0 => Some(Self::Bytes),
            1 => Some(Self::U32),
            2 => Some(Self::U64),
            _ => None,
        }
    }

    pub fn from_str_name(s: &str) -> Option<Self> {
        match s {
            "Bytes" => Some(Self::Bytes),
            "U32" => Some(Self::U32),
            "U64" => Some(Self::U64),
            _ => None,
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::Bytes => "Bytes",
            Self::U32 => "U32",
            Self::U64 => "U64",
        }
    }

    pub const fn byte_width(self) -> u64 {
        match self {
            Self::Bytes => 1,
            Self::U32 => 4,
            Self::U64 => 8,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
#[repr(u8)]
pub enum CmpOp {
    Le = 0,
    Lt = 1,
    Ge = 2,
    Gt = 3,
    Eq = 4,
}

impl CmpOp {
    pub fn from_u8(v: u8) -> Option<Self> {
        match v {
            0 => Some(Self::Le),
            1 => Some(Self::Lt),
            2 => Some(Self::Ge),
            3 => Some(Self::Gt),
            4 => Some(Self::Eq),
            _ => None,
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::Le => "<=",
            Self::Lt => "<",
            Self::Ge => ">=",
            Self::Gt => ">",
            Self::Eq => "==",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
#[repr(u8)]
pub enum OptDirection {
    Maximize = 0,
    Minimize = 1,
}

impl OptDirection {
    pub fn from_u8(v: u8) -> Option<Self> {
        match v {
            0 => Some(Self::Maximize),
            1 => Some(Self::Minimize),
            _ => None,
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::Maximize => "maximize",
            Self::Minimize => "minimize",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
#[repr(u8)]
pub enum BuiltinId {
    Abs = 0,
    Min = 1,
    Max = 2,
    Len = 3,
    Keys = 4,
    Contains = 5,
}

impl BuiltinId {
    pub fn from_u8(v: u8) -> Option<Self> {
        match v {
            0 => Some(Self::Abs),
            1 => Some(Self::Min),
            2 => Some(Self::Max),
            3 => Some(Self::Len),
            4 => Some(Self::Keys),
            5 => Some(Self::Contains),
            _ => None,
        }
    }

    pub fn from_str_name(s: &str) -> Option<Self> {
        match s {
            "abs" => Some(Self::Abs),
            "min" => Some(Self::Min),
            "max" => Some(Self::Max),
            "len" => Some(Self::Len),
            "keys" => Some(Self::Keys),
            "contains" => Some(Self::Contains),
            _ => None,
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::Abs => "abs",
            Self::Min => "min",
            Self::Max => "max",
            Self::Len => "len",
            Self::Keys => "keys",
            Self::Contains => "contains",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
#[repr(u8)]
pub enum MirUnaryOp {
    Not = 0,
    Neg = 1,
}

impl MirUnaryOp {
    pub fn from_u8(v: u8) -> Option<Self> {
        match v {
            0 => Some(Self::Not),
            1 => Some(Self::Neg),
            _ => None,
        }
    }
}

/// Exact `IrBinaryOp` declaration order (`0..=19`, Lock 2 §1.2).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
#[repr(u8)]
pub enum MirBinaryOp {
    Or = 0,
    And = 1,
    Eq = 2,
    Ne = 3,
    Lt = 4,
    Le = 5,
    Gt = 6,
    Ge = 7,
    Add = 8,
    Sub = 9,
    Mul = 10,
    Div = 11,
    Rem = 12,
    SetUnion = 13,
    SetDiff = 14,
    SetSubsetEq = 15,
    SetIn = 16,
    SetNotIn = 17,
    MapIn = 18,
    MapNotIn = 19,
}

impl MirBinaryOp {
    pub fn from_u8(v: u8) -> Option<Self> {
        match v {
            0 => Some(Self::Or),
            1 => Some(Self::And),
            2 => Some(Self::Eq),
            3 => Some(Self::Ne),
            4 => Some(Self::Lt),
            5 => Some(Self::Le),
            6 => Some(Self::Gt),
            7 => Some(Self::Ge),
            8 => Some(Self::Add),
            9 => Some(Self::Sub),
            10 => Some(Self::Mul),
            11 => Some(Self::Div),
            12 => Some(Self::Rem),
            13 => Some(Self::SetUnion),
            14 => Some(Self::SetDiff),
            15 => Some(Self::SetSubsetEq),
            16 => Some(Self::SetIn),
            17 => Some(Self::SetNotIn),
            18 => Some(Self::MapIn),
            19 => Some(Self::MapNotIn),
            _ => None,
        }
    }

    pub fn cnl_symbol(self) -> &'static str {
        match self {
            Self::Or => "or",
            Self::And => "and",
            Self::Eq => "==",
            Self::Ne => "!=",
            Self::Lt => "<",
            Self::Le => "<=",
            Self::Gt => ">",
            Self::Ge => ">=",
            Self::Add => "+",
            Self::Sub => "-",
            Self::Mul => "*",
            Self::Div => "/",
            Self::Rem => "%",
            Self::SetUnion => "union",
            Self::SetDiff => "diff",
            Self::SetSubsetEq => "subseteq",
            Self::SetIn => "in",
            Self::SetNotIn => "not_in",
            Self::MapIn => "in_keys",
            Self::MapNotIn => "not_in_keys",
        }
    }

    pub fn precedence(self) -> u8 {
        match self {
            Self::Or => 1,
            Self::And => 2,
            Self::Eq
            | Self::Ne
            | Self::Lt
            | Self::Le
            | Self::Gt
            | Self::Ge
            | Self::SetIn
            | Self::SetNotIn
            | Self::MapIn
            | Self::MapNotIn
            | Self::SetSubsetEq => 4,
            Self::Add | Self::Sub | Self::SetUnion | Self::SetDiff => 5,
            Self::Mul | Self::Div | Self::Rem => 6,
        }
    }

    pub fn is_non_assoc(self) -> bool {
        self.precedence() == 4
    }
}

/// All 17 `MirType` tags (`0x00..=0x10`, Lock 2 §1.2).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum MirType {
    Bool,                                   // 0x00
    U32,                                    // 0x01
    U64,                                    // 0x02
    Q16,                                    // 0x03
    Bytes,                                  // 0x04
    Unit,                                   // 0x05
    Range { lo: u64, hi: u64 },             // 0x06
    Set(Box<MirType>),                      // 0x07
    Map(Box<MirType>, Box<MirType>),        // 0x08
    Queue(Box<MirType>),                    // 0x09
    Log(Box<MirType>),                      // 0x0A
    List(Box<MirType>),                     // 0x0B
    Option(Box<MirType>),                   // 0x0C
    History(Box<MirType>),                  // 0x0D
    Enum { name: String, variants: Vec<String> }, // 0x0E
    Record { name: String, fields: Vec<(String, MirType)> }, // 0x0F (sorted by field name)
    Opaque(String),                         // 0x10
}

impl MirType {
    pub fn is_numeric(&self) -> bool {
        matches!(self, Self::U32 | Self::U64 | Self::Q16 | Self::Range { .. })
    }

    pub fn is_seq(&self) -> bool {
        matches!(
            self,
            Self::Queue(_) | Self::Log(_) | Self::List(_) | Self::History(_)
        )
    }

    pub fn is_unbounded_collection(&self) -> bool {
        matches!(
            self,
            Self::Map(_, _)
                | Self::Queue(_)
                | Self::Log(_)
                | Self::List(_)
                | Self::History(_)
                | Self::Bytes
        ) || matches!(self, Self::Set(inner) if !inner.is_finite())
    }

    pub fn is_finite(&self) -> bool {
        match self {
            Self::Bool | Self::Unit | Self::Range { .. } | Self::Enum { .. } => true,
            Self::Set(inner) => inner.is_finite(),
            Self::Option(inner) => inner.is_finite(),
            Self::Record { fields, .. } => fields.iter().all(|(_, t)| t.is_finite()),
            _ => false,
        }
    }
}

/// All 25 `MirExpr` tags (`0x00..=0x18`, Lock 2 §1.2).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirExpr {
    pub kind: MirExprKind,
    pub ty: MirType,
}

impl MirExpr {
    pub fn new(kind: MirExprKind, ty: MirType) -> Self {
        Self { kind, ty }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MirExprKind {
    BoolLit(bool),                          // 0x00
    IntLit(i64),                            // 0x01
    EmptySet,                               // 0x02 (ty must be Set(T))
    EmptyMap,                               // 0x03 (ty must be Map(K,V))
    DomainAll,                              // 0x04
    SetLit(Vec<MirExpr>),                   // 0x05
    RecordLit(Vec<(String, MirExpr)>),      // 0x06 (sorted by field name)
    SetComp {                               // 0x07
        elem: Box<MirExpr>,
        binders: Vec<(String, MirType)>,
        src: Box<MirExpr>,
        filter: Option<Box<MirExpr>>,
    },
    StateVar(String),                       // 0x08
    ParamVar(String),                       // 0x09
    LocalVar(String),                       // 0x0A
    ViewCall(String, Vec<MirExpr>),         // 0x0B
    PartViewCall(String, String, Vec<MirExpr>), // 0x0C
    ReplyVariant(String),                   // 0x0D
    FieldAccess(Box<MirExpr>, String),      // 0x0E
    MapGet(Box<MirExpr>, Box<MirExpr>),     // 0x0F
    MapWithout(Box<MirExpr>, Box<MirExpr>), // 0x10
    BuiltinCall(BuiltinId, Vec<MirExpr>),   // 0x11
    PinnedMathCall(String, Vec<MirExpr>),   // 0x12
    Unary(MirUnaryOp, Box<MirExpr>),        // 0x13
    Binary(MirBinaryOp, Box<MirExpr>, Box<MirExpr>), // 0x14
    If(Box<MirExpr>, Box<MirExpr>, Box<MirExpr>), // 0x15
    PartStateRef(String, String),           // 0x16
    BytesLit(Vec<u8>),                      // 0x17 (ty must be Bytes)
    EmptySeq,                               // 0x18 (ty must be Queue|Log|List|History)
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UsePin {
    pub alias: String,
    pub domain: String,
    pub name: String,
    pub const_ext: u32,
    pub def_hash: [u8; 128],
    pub sanity_thms: Vec<[u8; 128]>, // >= 1, sorted asc
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TypeEntry {
    pub name: String,
    pub ty: MirType,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PartEntry {
    pub name: String,
    pub machine: String,
    pub type_args: Vec<MirType>,
    pub strength: Strength,
    pub allowed_effects: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StateEntry {
    pub name: String,
    pub ty: MirType,
    pub is_secret: bool,
    pub is_durable: bool,
    pub cap: Option<u64>,
    pub evict: EvictPolicy,
    pub init: MirExpr,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Param {
    pub name: String,
    pub ty: MirType,
    pub is_secret: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BufferEntry {
    pub name: String,
    pub elem: BufferElem,
    pub elem_count: u64,
    pub size_bytes: u64,
    pub min_wasm_pages: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EffectEntry {
    pub name: String,
    pub params: Vec<Param>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ViewEntry {
    pub name: String,
    pub params: Vec<Param>,
    pub ret: MirType,
    pub body: MirExpr,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InvEntry {
    pub name: String,
    pub expr: MirExpr,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ContractEntry {
    pub name: String,
    pub clauses: Vec<MirExpr>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum OverrideSpec {
    WrappingMod { bits: u32 },                                      // 0x01
    AbsErr { impl_expr: MirExpr, exact_expr: MirExpr, bound: u64 }, // 0x02
    RelErr { impl_expr: MirExpr, exact_expr: MirExpr, num: u64, den: u64 }, // 0x03
    DurableBeforeReply { max_batch_ticks: u32 },                    // 0x04
    DirtyRect { pixel_tolerance: u32 },                             // 0x05
    EphemeralCache,                                                 // 0x06
    BrowserLocalOnly,                                               // 0x07
    SilentEviction,                                                 // 0x08
    RedactedExport { via_alias: String },                           // 0x09
    TotalDiv { div_zero: i64 },                                     // 0x0A
}

impl OverrideSpec {
    pub fn tag(&self) -> u8 {
        match self {
            Self::WrappingMod { .. } => 0x01,
            Self::AbsErr { .. } => 0x02,
            Self::RelErr { .. } => 0x03,
            Self::DurableBeforeReply { .. } => 0x04,
            Self::DirtyRect { .. } => 0x05,
            Self::EphemeralCache => 0x06,
            Self::BrowserLocalOnly => 0x07,
            Self::SilentEviction => 0x08,
            Self::RedactedExport { .. } => 0x09,
            Self::TotalDiv { .. } => 0x0A,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OverrideEntry {
    pub law_id: u8,
    pub spec: OverrideSpec,
    pub reason: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EventAuth {
    Internal,
    Public,
    Guarded { pred: MirExpr, fail_reply: String },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ChoiceDom {
    SetExpr(MirExpr),
    FiniteType(MirType),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ChoiceEntry {
    pub var: String,
    pub ty: MirType,
    pub dom: ChoiceDom,
    pub filter: Option<MirExpr>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GuardEntry {
    pub cond: MirExpr,
    pub fail_reply: MirExpr,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PartCallEntry {
    pub part: String,
    pub event: String,
    pub args: Vec<MirExpr>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TransitionKind {
    Assign(MirExpr),
    MapPut { key: MirExpr, val: MirExpr },
    PartFieldAssign { part: String, pfield: String, val: MirExpr },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TransitionEntry {
    pub field: String,
    pub kind: TransitionKind,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EmitEntry {
    pub effect: String,
    pub args: Vec<MirExpr>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EventEntry {
    pub name: String,
    pub auth: EventAuth,
    pub fuel_bound: u64,
    pub alloc_bound: u64,
    pub params: Vec<Param>,
    pub choices: Vec<ChoiceEntry>,
    pub guards: Vec<GuardEntry>,
    pub part_calls: Vec<PartCallEntry>,
    pub transitions: Vec<TransitionEntry>,
    pub emits: Vec<EmitEntry>,
    pub reply: MirExpr,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LimitEntry {
    pub metric: String,
    pub op: CmpOp,
    pub normalized_value: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ObjectiveEntry {
    pub dir: OptDirection,
    pub metric: String,
    pub workload: String,
    pub budget_fuel: Option<u64>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DeployEntry {
    pub target: String,
    pub limits: Vec<LimitEntry>,
    pub objective: Option<ObjectiveEntry>,
}

/// Lock 2 §6.7 inline scenario (`witness` = 0, `forbid` = 1; matches `0x3020_01d9`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
#[repr(u8)]
pub enum ScenarioKind {
    Witness = 0,
    Forbid = 1,
}

impl ScenarioKind {
    pub fn from_u8(v: u8) -> Option<Self> {
        match v {
            0 => Some(Self::Witness),
            1 => Some(Self::Forbid),
            _ => None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ScenarioStep {
    pub event: String,
    pub args: Vec<MirExpr>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirScenario {
    pub kind: ScenarioKind,
    pub name: String,
    pub steps: Vec<ScenarioStep>,
    pub assertion: MirExpr,
}

/// Lock 2 §6.7 explicit relaxation (`0x3020_01e9`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
#[repr(u8)]
pub enum RelaxationKind {
    Override = 0,
    Choose = 1,
    Approx = 2,
    Terminal = 3,
    AllowBehavior = 4,
}

impl RelaxationKind {
    pub fn from_u8(v: u8) -> Option<Self> {
        match v {
            0 => Some(Self::Override),
            1 => Some(Self::Choose),
            2 => Some(Self::Approx),
            3 => Some(Self::Terminal),
            4 => Some(Self::AllowBehavior),
            _ => None,
        }
    }

    pub fn from_str_name(s: &str) -> Option<Self> {
        match s {
            "override" => Some(Self::Override),
            "choose" => Some(Self::Choose),
            "approx" => Some(Self::Approx),
            "terminal" => Some(Self::Terminal),
            "allow_behavior" => Some(Self::AllowBehavior),
            _ => None,
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::Override => "override",
            Self::Choose => "choose",
            Self::Approx => "approx",
            Self::Terminal => "terminal",
            Self::AllowBehavior => "allow_behavior",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirRelaxation {
    pub kind: RelaxationKind,
    pub name: String,
    pub condition: MirExpr,
    pub reason: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirMachine {
    pub name: String,
    pub strength: Strength,
    pub defaults_name: String,
    pub defaults_digest: [u8; 128],
    pub uses: Vec<UsePin>,
    pub types: Vec<TypeEntry>,
    pub reply_variants: Vec<String>,
    pub parts: Vec<PartEntry>,
    pub states: Vec<StateEntry>,
    pub buffers: Vec<BufferEntry>,
    pub effects: Vec<EffectEntry>,
    pub views: Vec<ViewEntry>,
    pub invariants: Vec<InvEntry>,
    pub contracts: Vec<ContractEntry>,
    pub overrides: Vec<OverrideEntry>,
    pub events: Vec<EventEntry>,
    pub deploys: Vec<DeployEntry>,
    pub scenarios: Vec<MirScenario>,
    pub relaxations: Vec<MirRelaxation>,
}

// ============================================================================
// ProjectDefaults (`PDF2`, Lock 2 §1.4)
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProjectDefaults {
    pub name: String,
    pub extras: Vec<UsePin>, // sorted asc by alias
}

impl ProjectDefaults {
    pub fn encode(&self) -> Result<Vec<u8>, ErrorSpan> {
        if !is_valid_ident(&self.name) {
            return Err(ErrorSpan::new(
                "E_PDF2_INVALID",
                0,
                0,
                "invalid project_defaults name",
            ));
        }
        let mut out = Vec::new();
        out.extend_from_slice(PDF2_MAGIC);
        out.push(WIRE_VERSION);
        out.push(DIGEST_ALG);
        out.extend_from_slice(&0u16.to_le_bytes());
        write_str(&mut out, &self.name);
        let mut extras = self.extras.clone();
        extras.sort_by(|a, b| a.alias.as_bytes().cmp(b.alias.as_bytes()));
        write_u32(&mut out, extras.len() as u32);
        for u in &extras {
            encode_use_pin(&mut out, u)?;
        }
        Ok(out)
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, ErrorSpan> {
        let mut r = BinReader::new(bytes);
        let magic = r.read_exact(4).map_err(pdf2_err)?;
        if magic != PDF2_MAGIC {
            return Err(pdf2_err("bad PDF2 magic"));
        }
        let ver = r.read_u8().map_err(pdf2_err)?;
        let alg = r.read_u8().map_err(pdf2_err)?;
        let res = r.read_u16().map_err(pdf2_err)?;
        if ver != WIRE_VERSION || alg != DIGEST_ALG || res != 0 {
            return Err(pdf2_err("invalid PDF2 header"));
        }
        let name = r.read_str().map_err(pdf2_err)?;
        if !is_valid_ident(&name) {
            return Err(pdf2_err("invalid PDF2 name"));
        }
        let n = r.read_u32().map_err(pdf2_err)? as usize;
        let mut extras: Vec<UsePin> = Vec::with_capacity(n.min(256));
        for i in 0..n {
            let u = decode_use_pin(&mut r).map_err(pdf2_err)?;
            if i > 0 && extras[i - 1].alias.as_bytes() >= u.alias.as_bytes() {
                return Err(pdf2_err("PDF2 extras not strictly sorted by alias"));
            }
            extras.push(u);
        }
        r.expect_eof().map_err(pdf2_err)?;
        Ok(Self { name, extras })
    }

    pub fn digest(&self) -> Result<[u8; 128], ErrorSpan> {
        let bytes = self.encode()?;
        Ok(hv2_tagged(TAG_V2_DEFAULTS, &bytes))
    }
}

fn pdf2_err(msg: impl Into<String>) -> ErrorSpan {
    ErrorSpan::new("E_PDF2_DECODE", 0, 0, msg)
}

// ============================================================================
// Side SourceMap (never hashed into MIR2)
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct SourceMapEntry {
    pub kind: String,
    pub name: String,
    pub line: u32,
    pub col: u32,
    pub raw_value: Option<u64>,
    pub unit: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct SourceMap {
    pub entries: Vec<SourceMapEntry>,
}

impl SourceMap {
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(b"SMP2");
        write_u32(&mut out, self.entries.len() as u32);
        for e in &self.entries {
            write_str(&mut out, &e.kind);
            write_str(&mut out, &e.name);
            write_u32(&mut out, e.line);
            write_u32(&mut out, e.col);
            match e.raw_value {
                None => out.push(0),
                Some(v) => {
                    out.push(1);
                    out.extend_from_slice(&v.to_le_bytes());
                }
            }
            match &e.unit {
                None => out.push(0),
                Some(u) => {
                    out.push(1);
                    write_str(&mut out, u);
                }
            }
        }
        out
    }
}

// ============================================================================
// MIR2 Canonical Binary Encoder & Decoder (Lock 2 §1.2 + machine_ir.hol)
// ============================================================================

pub fn mir_digest(mir2_bytes: &[u8]) -> [u8; 128] {
    hv2_tagged(TAG_V2_MIR, mir2_bytes)
}

pub fn encode_mir2(m: &MirMachine) -> Result<Vec<u8>, ErrorSpan> {
    validate_mir_wf(m)?;
    let mut out = Vec::with_capacity(512);
    out.extend_from_slice(MIR2_MAGIC);
    out.push(WIRE_VERSION);
    out.push(DIGEST_ALG);
    out.extend_from_slice(&0u16.to_le_bytes());

    write_str(&mut out, &m.name);
    out.push(m.strength as u8);
    write_str(&mut out, &m.defaults_name);
    out.extend_from_slice(&m.defaults_digest);

    write_u32(&mut out, m.uses.len() as u32);
    for u in &m.uses {
        encode_use_pin(&mut out, u)?;
    }

    write_u32(&mut out, m.types.len() as u32);
    for t in &m.types {
        write_str(&mut out, &t.name);
        encode_type(&mut out, &t.ty, 0)?;
    }

    write_u32(&mut out, m.reply_variants.len() as u32);
    for rv in &m.reply_variants {
        write_str(&mut out, rv);
    }

    write_u32(&mut out, m.parts.len() as u32);
    for p in &m.parts {
        write_str(&mut out, &p.name);
        write_str(&mut out, &p.machine);
        write_u32(&mut out, p.type_args.len() as u32);
        for ta in &p.type_args {
            encode_type(&mut out, ta, 0)?;
        }
        out.push(p.strength as u8);
        write_u32(&mut out, p.allowed_effects.len() as u32);
        for ae in &p.allowed_effects {
            write_str(&mut out, ae);
        }
    }

    write_u32(&mut out, m.states.len() as u32);
    for s in &m.states {
        write_str(&mut out, &s.name);
        encode_type(&mut out, &s.ty, 0)?;
        let flags = (u8::from(s.is_secret)) | (u8::from(s.is_durable) << 1);
        out.push(flags);
        match s.cap {
            None => out.push(0),
            Some(c) => {
                out.push(1);
                out.extend_from_slice(&c.to_le_bytes());
            }
        }
        out.push(s.evict as u8);
        encode_expr(&mut out, &s.init, 0)?;
    }

    write_u32(&mut out, m.buffers.len() as u32);
    for b in &m.buffers {
        write_str(&mut out, &b.name);
        out.push(b.elem as u8);
        out.extend_from_slice(&b.elem_count.to_le_bytes());
        out.extend_from_slice(&b.size_bytes.to_le_bytes());
        write_u32(&mut out, b.min_wasm_pages);
    }

    write_u32(&mut out, m.effects.len() as u32);
    for ef in &m.effects {
        write_str(&mut out, &ef.name);
        encode_params(&mut out, &ef.params)?;
    }

    write_u32(&mut out, m.views.len() as u32);
    for v in &m.views {
        write_str(&mut out, &v.name);
        encode_params(&mut out, &v.params)?;
        encode_type(&mut out, &v.ret, 0)?;
        encode_expr(&mut out, &v.body, 0)?;
    }

    write_u32(&mut out, m.invariants.len() as u32);
    for inv in &m.invariants {
        write_str(&mut out, &inv.name);
        encode_expr(&mut out, &inv.expr, 0)?;
    }

    write_u32(&mut out, m.contracts.len() as u32);
    for c in &m.contracts {
        write_str(&mut out, &c.name);
        write_u32(&mut out, c.clauses.len() as u32);
        for cl in &c.clauses {
            encode_expr(&mut out, cl, 0)?;
        }
    }

    write_u32(&mut out, m.overrides.len() as u32);
    for ov in &m.overrides {
        out.push(ov.law_id);
        encode_override_spec(&mut out, &ov.spec)?;
        write_str(&mut out, &ov.reason);
    }

    write_u32(&mut out, m.events.len() as u32);
    for ev in &m.events {
        write_str(&mut out, &ev.name);
        match &ev.auth {
            EventAuth::Internal => out.push(0),
            EventAuth::Public => out.push(1),
            EventAuth::Guarded { pred, fail_reply } => {
                out.push(2);
                encode_expr(&mut out, pred, 0)?;
                write_str(&mut out, fail_reply);
            }
        }
        out.extend_from_slice(&ev.fuel_bound.to_le_bytes());
        out.extend_from_slice(&ev.alloc_bound.to_le_bytes());
        encode_params(&mut out, &ev.params)?;

        write_u32(&mut out, ev.choices.len() as u32);
        for ch in &ev.choices {
            write_str(&mut out, &ch.var);
            encode_type(&mut out, &ch.ty, 0)?;
            match &ch.dom {
                ChoiceDom::SetExpr(e) => {
                    out.push(0);
                    encode_expr(&mut out, e, 0)?;
                }
                ChoiceDom::FiniteType(t) => {
                    out.push(1);
                    encode_type(&mut out, t, 0)?;
                }
            }
            match &ch.filter {
                None => out.push(0),
                Some(f) => {
                    out.push(1);
                    encode_expr(&mut out, f, 0)?;
                }
            }
        }

        write_u32(&mut out, ev.guards.len() as u32);
        for g in &ev.guards {
            encode_expr(&mut out, &g.cond, 0)?;
            encode_expr(&mut out, &g.fail_reply, 0)?;
        }

        write_u32(&mut out, ev.part_calls.len() as u32);
        for pc in &ev.part_calls {
            write_str(&mut out, &pc.part);
            write_str(&mut out, &pc.event);
            write_u32(&mut out, pc.args.len() as u32);
            for a in &pc.args {
                encode_expr(&mut out, a, 0)?;
            }
        }

        write_u32(&mut out, ev.transitions.len() as u32);
        for tr in &ev.transitions {
            write_str(&mut out, &tr.field);
            match &tr.kind {
                TransitionKind::Assign(e) => {
                    out.push(0);
                    encode_expr(&mut out, e, 0)?;
                }
                TransitionKind::MapPut { key, val } => {
                    out.push(1);
                    encode_expr(&mut out, key, 0)?;
                    encode_expr(&mut out, val, 0)?;
                }
                TransitionKind::PartFieldAssign { part, pfield, val } => {
                    out.push(2);
                    write_str(&mut out, part);
                    write_str(&mut out, pfield);
                    encode_expr(&mut out, val, 0)?;
                }
            }
        }

        write_u32(&mut out, ev.emits.len() as u32);
        for em in &ev.emits {
            write_str(&mut out, &em.effect);
            write_u32(&mut out, em.args.len() as u32);
            for a in &em.args {
                encode_expr(&mut out, a, 0)?;
            }
        }

        encode_expr(&mut out, &ev.reply, 0)?;
    }

    write_u32(&mut out, m.deploys.len() as u32);
    for d in &m.deploys {
        write_str(&mut out, &d.target);
        write_u32(&mut out, d.limits.len() as u32);
        for lim in &d.limits {
            write_str(&mut out, &lim.metric);
            out.push(lim.op as u8);
            out.extend_from_slice(&lim.normalized_value.to_le_bytes());
        }
        match &d.objective {
            None => out.push(0),
            Some(obj) => {
                out.push(1);
                out.push(obj.dir as u8);
                write_str(&mut out, &obj.metric);
                write_str(&mut out, &obj.workload);
                match obj.budget_fuel {
                    None => out.push(0),
                    Some(bf) => {
                        out.push(1);
                        out.extend_from_slice(&bf.to_le_bytes());
                    }
                }
            }
        }
    }

    write_u32(&mut out, m.scenarios.len() as u32);
    for sc in &m.scenarios {
        out.push(sc.kind as u8);
        write_str(&mut out, &sc.name);
        write_u32(&mut out, sc.steps.len() as u32);
        for st in &sc.steps {
            write_str(&mut out, &st.event);
            write_u32(&mut out, st.args.len() as u32);
            for a in &st.args {
                encode_expr(&mut out, a, 0)?;
            }
        }
        encode_expr(&mut out, &sc.assertion, 0)?;
    }

    write_u32(&mut out, m.relaxations.len() as u32);
    for rx in &m.relaxations {
        out.push(rx.kind as u8);
        write_str(&mut out, &rx.name);
        encode_expr(&mut out, &rx.condition, 0)?;
        write_str(&mut out, &rx.reason);
    }

    if out.len() > MAX_MIR2_BYTES {
        return Err(ErrorSpan::new(
            "E_MIR2_LIMIT",
            0,
            0,
            "MIR2 exceeds 4 MiB size limit",
        ));
    }
    Ok(out)
}

pub fn decode_mir2(bytes: &[u8]) -> Result<MirMachine, ErrorSpan> {
    if bytes.len() > MAX_MIR2_BYTES {
        return Err(mir_err("MIR2 exceeds 4 MiB size limit"));
    }
    let mut r = BinReader::new(bytes);
    let magic = r.read_exact(4).map_err(mir_err)?;
    if magic != MIR2_MAGIC {
        return Err(mir_err("bad MIR2 magic"));
    }
    let ver = r.read_u8().map_err(mir_err)?;
    let alg = r.read_u8().map_err(mir_err)?;
    let res = r.read_u16().map_err(mir_err)?;
    if ver != WIRE_VERSION || alg != DIGEST_ALG || res != 0 {
        return Err(mir_err("bad MIR2 header"));
    }

    let name = r.read_str().map_err(mir_err)?;
    let strength = Strength::from_u8(r.read_u8().map_err(mir_err)?)
        .ok_or_else(|| mir_err("invalid strength"))?;
    let defaults_name = r.read_str().map_err(mir_err)?;
    let defaults_digest = r.read_digest128().map_err(mir_err)?;

    let n_uses = r.read_u32().map_err(mir_err)? as usize;
    let mut uses = Vec::with_capacity(n_uses.min(256));
    for _ in 0..n_uses {
        uses.push(decode_use_pin(&mut r).map_err(mir_err)?);
    }

    let n_types = r.read_u32().map_err(mir_err)? as usize;
    let mut types = Vec::with_capacity(n_types.min(256));
    for _ in 0..n_types {
        let tn = r.read_str().map_err(mir_err)?;
        let ty = decode_type(&mut r, 0).map_err(mir_err)?;
        types.push(TypeEntry { name: tn, ty });
    }

    let n_rv = r.read_u32().map_err(mir_err)? as usize;
    let mut reply_variants = Vec::with_capacity(n_rv.min(256));
    for _ in 0..n_rv {
        reply_variants.push(r.read_str().map_err(mir_err)?);
    }

    let n_parts = r.read_u32().map_err(mir_err)? as usize;
    let mut parts = Vec::with_capacity(n_parts.min(256));
    for _ in 0..n_parts {
        let pn = r.read_str().map_err(mir_err)?;
        let pm = r.read_str().map_err(mir_err)?;
        let n_ta = r.read_u32().map_err(mir_err)? as usize;
        let mut type_args = Vec::with_capacity(n_ta.min(64));
        for _ in 0..n_ta {
            type_args.push(decode_type(&mut r, 0).map_err(mir_err)?);
        }
        let ps = Strength::from_u8(r.read_u8().map_err(mir_err)?)
            .ok_or_else(|| mir_err("invalid part strength"))?;
        let n_ae = r.read_u32().map_err(mir_err)? as usize;
        let mut allowed_effects = Vec::with_capacity(n_ae.min(64));
        for _ in 0..n_ae {
            allowed_effects.push(r.read_str().map_err(mir_err)?);
        }
        parts.push(PartEntry {
            name: pn,
            machine: pm,
            type_args,
            strength: ps,
            allowed_effects,
        });
    }

    let n_states = r.read_u32().map_err(mir_err)? as usize;
    let mut states = Vec::with_capacity(n_states.min(256));
    for _ in 0..n_states {
        let sn = r.read_str().map_err(mir_err)?;
        let ty = decode_type(&mut r, 0).map_err(mir_err)?;
        let flags = r.read_u8().map_err(mir_err)?;
        if flags & !0x03 != 0 {
            return Err(mir_err("nonzero reserved state flags"));
        }
        let is_secret = (flags & 1) != 0;
        let is_durable = (flags & 2) != 0;
        let cap = match r.read_u8().map_err(mir_err)? {
            0 => None,
            1 => Some(r.read_u64().map_err(mir_err)?),
            _ => return Err(mir_err("invalid opt tag for cap")),
        };
        let evict = EvictPolicy::from_u8(r.read_u8().map_err(mir_err)?)
            .ok_or_else(|| mir_err("invalid evict policy"))?;
        let init = decode_expr(&mut r, 0).map_err(mir_err)?;
        states.push(StateEntry {
            name: sn,
            ty,
            is_secret,
            is_durable,
            cap,
            evict,
            init,
        });
    }

    let n_bufs = r.read_u32().map_err(mir_err)? as usize;
    let mut buffers = Vec::with_capacity(n_bufs.min(64));
    for _ in 0..n_bufs {
        let bn = r.read_str().map_err(mir_err)?;
        let elem = BufferElem::from_u8(r.read_u8().map_err(mir_err)?)
            .ok_or_else(|| mir_err("invalid buffer elem"))?;
        let elem_count = r.read_u64().map_err(mir_err)?;
        let size_bytes = r.read_u64().map_err(mir_err)?;
        let min_wasm_pages = r.read_u32().map_err(mir_err)?;
        buffers.push(BufferEntry {
            name: bn,
            elem,
            elem_count,
            size_bytes,
            min_wasm_pages,
        });
    }

    let n_effs = r.read_u32().map_err(mir_err)? as usize;
    let mut effects = Vec::with_capacity(n_effs.min(64));
    for _ in 0..n_effs {
        let en = r.read_str().map_err(mir_err)?;
        let params = decode_params(&mut r).map_err(mir_err)?;
        effects.push(EffectEntry { name: en, params });
    }

    let n_views = r.read_u32().map_err(mir_err)? as usize;
    let mut views = Vec::with_capacity(n_views.min(256));
    for _ in 0..n_views {
        let vn = r.read_str().map_err(mir_err)?;
        let params = decode_params(&mut r).map_err(mir_err)?;
        let ret = decode_type(&mut r, 0).map_err(mir_err)?;
        let body = decode_expr(&mut r, 0).map_err(mir_err)?;
        views.push(ViewEntry {
            name: vn,
            params,
            ret,
            body,
        });
    }

    let n_invs = r.read_u32().map_err(mir_err)? as usize;
    let mut invariants = Vec::with_capacity(n_invs.min(256));
    for _ in 0..n_invs {
        let iname = r.read_str().map_err(mir_err)?;
        let expr = decode_expr(&mut r, 0).map_err(mir_err)?;
        invariants.push(InvEntry { name: iname, expr });
    }

    let n_contracts = r.read_u32().map_err(mir_err)? as usize;
    let mut contracts = Vec::with_capacity(n_contracts.min(64));
    for _ in 0..n_contracts {
        let cname = r.read_str().map_err(mir_err)?;
        let n_cl = r.read_u32().map_err(mir_err)? as usize;
        let mut clauses = Vec::with_capacity(n_cl.min(256));
        for _ in 0..n_cl {
            clauses.push(decode_expr(&mut r, 0).map_err(mir_err)?);
        }
        contracts.push(ContractEntry {
            name: cname,
            clauses,
        });
    }

    let n_ov = r.read_u32().map_err(mir_err)? as usize;
    let mut overrides = Vec::with_capacity(n_ov.min(16));
    for _ in 0..n_ov {
        let law_id = r.read_u8().map_err(mir_err)?;
        let spec = decode_override_spec(&mut r).map_err(mir_err)?;
        let reason = r.read_str().map_err(mir_err)?;
        overrides.push(OverrideEntry {
            law_id,
            spec,
            reason,
        });
    }

    let n_evs = r.read_u32().map_err(mir_err)? as usize;
    let mut events = Vec::with_capacity(n_evs.min(256));
    for _ in 0..n_evs {
        let ev_name = r.read_str().map_err(mir_err)?;
        let auth = match r.read_u8().map_err(mir_err)? {
            0 => EventAuth::Internal,
            1 => EventAuth::Public,
            2 => {
                let pred = decode_expr(&mut r, 0).map_err(mir_err)?;
                let fail_reply = r.read_str().map_err(mir_err)?;
                EventAuth::Guarded { pred, fail_reply }
            }
            _ => return Err(mir_err("invalid event auth tag")),
        };
        let fuel_bound = r.read_u64().map_err(mir_err)?;
        let alloc_bound = r.read_u64().map_err(mir_err)?;
        let params = decode_params(&mut r).map_err(mir_err)?;

        let n_ch = r.read_u32().map_err(mir_err)? as usize;
        let mut choices = Vec::with_capacity(n_ch.min(64));
        for _ in 0..n_ch {
            let var = r.read_str().map_err(mir_err)?;
            let ty = decode_type(&mut r, 0).map_err(mir_err)?;
            let dom = match r.read_u8().map_err(mir_err)? {
                0 => ChoiceDom::SetExpr(decode_expr(&mut r, 0).map_err(mir_err)?),
                1 => ChoiceDom::FiniteType(decode_type(&mut r, 0).map_err(mir_err)?),
                _ => return Err(mir_err("invalid choice dom tag")),
            };
            let filter = match r.read_u8().map_err(mir_err)? {
                0 => None,
                1 => Some(decode_expr(&mut r, 0).map_err(mir_err)?),
                _ => return Err(mir_err("invalid opt tag for filter")),
            };
            choices.push(ChoiceEntry {
                var,
                ty,
                dom,
                filter,
            });
        }

        let n_g = r.read_u32().map_err(mir_err)? as usize;
        let mut guards = Vec::with_capacity(n_g.min(64));
        for _ in 0..n_g {
            let cond = decode_expr(&mut r, 0).map_err(mir_err)?;
            let fail_reply = decode_expr(&mut r, 0).map_err(mir_err)?;
            guards.push(GuardEntry { cond, fail_reply });
        }

        let n_pc = r.read_u32().map_err(mir_err)? as usize;
        let mut part_calls = Vec::with_capacity(n_pc.min(64));
        for _ in 0..n_pc {
            let part = r.read_str().map_err(mir_err)?;
            let event = r.read_str().map_err(mir_err)?;
            let n_a = r.read_u32().map_err(mir_err)? as usize;
            let mut args = Vec::with_capacity(n_a.min(64));
            for _ in 0..n_a {
                args.push(decode_expr(&mut r, 0).map_err(mir_err)?);
            }
            part_calls.push(PartCallEntry { part, event, args });
        }

        let n_tr = r.read_u32().map_err(mir_err)? as usize;
        let mut transitions = Vec::with_capacity(n_tr.min(64));
        for _ in 0..n_tr {
            let field = r.read_str().map_err(mir_err)?;
            let kind = match r.read_u8().map_err(mir_err)? {
                0 => TransitionKind::Assign(decode_expr(&mut r, 0).map_err(mir_err)?),
                1 => {
                    let key = decode_expr(&mut r, 0).map_err(mir_err)?;
                    let val = decode_expr(&mut r, 0).map_err(mir_err)?;
                    TransitionKind::MapPut { key, val }
                }
                2 => {
                    let part = r.read_str().map_err(mir_err)?;
                    let pfield = r.read_str().map_err(mir_err)?;
                    let val = decode_expr(&mut r, 0).map_err(mir_err)?;
                    TransitionKind::PartFieldAssign { part, pfield, val }
                }
                _ => return Err(mir_err("invalid transition tag")),
            };
            transitions.push(TransitionEntry { field, kind });
        }

        let n_em = r.read_u32().map_err(mir_err)? as usize;
        let mut emits = Vec::with_capacity(n_em.min(64));
        for _ in 0..n_em {
            let effect = r.read_str().map_err(mir_err)?;
            let n_a = r.read_u32().map_err(mir_err)? as usize;
            let mut args = Vec::with_capacity(n_a.min(64));
            for _ in 0..n_a {
                args.push(decode_expr(&mut r, 0).map_err(mir_err)?);
            }
            emits.push(EmitEntry { effect, args });
        }

        let reply = decode_expr(&mut r, 0).map_err(mir_err)?;
        events.push(EventEntry {
            name: ev_name,
            auth,
            fuel_bound,
            alloc_bound,
            params,
            choices,
            guards,
            part_calls,
            transitions,
            emits,
            reply,
        });
    }

    let n_dep = r.read_u32().map_err(mir_err)? as usize;
    let mut deploys = Vec::with_capacity(n_dep.min(16));
    for _ in 0..n_dep {
        let target = r.read_str().map_err(mir_err)?;
        let n_lim = r.read_u32().map_err(mir_err)? as usize;
        let mut limits = Vec::with_capacity(n_lim.min(64));
        for _ in 0..n_lim {
            let metric = r.read_str().map_err(mir_err)?;
            let op = CmpOp::from_u8(r.read_u8().map_err(mir_err)?)
                .ok_or_else(|| mir_err("invalid CmpOp"))?;
            let normalized_value = r.read_u64().map_err(mir_err)?;
            limits.push(LimitEntry {
                metric,
                op,
                normalized_value,
            });
        }
        let objective = match r.read_u8().map_err(mir_err)? {
            0 => None,
            1 => {
                let dir = OptDirection::from_u8(r.read_u8().map_err(mir_err)?)
                    .ok_or_else(|| mir_err("invalid OptDirection"))?;
                let metric = r.read_str().map_err(mir_err)?;
                let workload = r.read_str().map_err(mir_err)?;
                let budget_fuel = match r.read_u8().map_err(mir_err)? {
                    0 => None,
                    1 => Some(r.read_u64().map_err(mir_err)?),
                    _ => return Err(mir_err("invalid opt tag for budget_fuel")),
                };
                Some(ObjectiveEntry {
                    dir,
                    metric,
                    workload,
                    budget_fuel,
                })
            }
            _ => return Err(mir_err("invalid opt tag for objective")),
        };
        deploys.push(DeployEntry {
            target,
            limits,
            objective,
        });
    }

    let n_sc = r.read_u32().map_err(mir_err)? as usize;
    let mut scenarios = Vec::with_capacity(n_sc.min(64));
    for _ in 0..n_sc {
        let kind = ScenarioKind::from_u8(r.read_u8().map_err(mir_err)?)
            .ok_or_else(|| mir_err("invalid ScenarioKind"))?;
        let sname = r.read_str().map_err(mir_err)?;
        let n_st = r.read_u32().map_err(mir_err)? as usize;
        let mut steps = Vec::with_capacity(n_st.min(64));
        for _ in 0..n_st {
            let ev = r.read_str().map_err(mir_err)?;
            let n_a = r.read_u32().map_err(mir_err)? as usize;
            let mut args = Vec::with_capacity(n_a.min(64));
            for _ in 0..n_a {
                args.push(decode_expr(&mut r, 0).map_err(mir_err)?);
            }
            steps.push(ScenarioStep { event: ev, args });
        }
        let assertion = decode_expr(&mut r, 0).map_err(mir_err)?;
        scenarios.push(MirScenario {
            kind,
            name: sname,
            steps,
            assertion,
        });
    }

    let n_rx = r.read_u32().map_err(mir_err)? as usize;
    let mut relaxations = Vec::with_capacity(n_rx.min(64));
    for _ in 0..n_rx {
        let kind = RelaxationKind::from_u8(r.read_u8().map_err(mir_err)?)
            .ok_or_else(|| mir_err("invalid RelaxationKind"))?;
        let rname = r.read_str().map_err(mir_err)?;
        let condition = decode_expr(&mut r, 0).map_err(mir_err)?;
        let reason = r.read_str().map_err(mir_err)?;
        relaxations.push(MirRelaxation {
            kind,
            name: rname,
            condition,
            reason,
        });
    }

    r.expect_eof().map_err(mir_err)?;
    let machine = MirMachine {
        name,
        strength,
        defaults_name,
        defaults_digest,
        uses,
        types,
        reply_variants,
        parts,
        states,
        buffers,
        effects,
        views,
        invariants,
        contracts,
        overrides,
        events,
        deploys,
        scenarios,
        relaxations,
    };
    validate_mir_wf(&machine)?;
    Ok(machine)
}

fn mir_err(msg: impl Into<String>) -> ErrorSpan {
    ErrorSpan::new("E_MIR2_DECODE", 0, 0, msg)
}

// ============================================================================
// Well-Formedness Check (`C_MIR_WF`, Lock 2 §1.2 + §1.3)
// ============================================================================

pub fn validate_mir_wf(m: &MirMachine) -> Result<(), ErrorSpan> {
    if !is_valid_ident(&m.name) {
        return Err(ErrorSpan::new("E_MIR_WF", 0, 0, "invalid machine name"));
    }
    if !is_valid_ident(&m.defaults_name) {
        return Err(ErrorSpan::new("E_MIR_WF", 0, 0, "invalid defaults_name"));
    }
    if m.defaults_name == "SafeDefaultsV1" && m.defaults_digest != [0u8; 128] {
        return Err(ErrorSpan::new(
            "E_MIR_WF",
            0,
            0,
            "SafeDefaultsV1 must carry zero defaults_digest",
        ));
    }

    // uses sorted strictly by alias, each has >= 1 sorted sanity_thms
    for (i, u) in m.uses.iter().enumerate() {
        if !is_valid_ident(&u.alias) || !is_valid_ident(&u.domain) || !is_valid_ident(&u.name) {
            return Err(ErrorSpan::new("E_MIR_WF", 0, 0, "invalid use pin ident"));
        }
        if i > 0 && m.uses[i - 1].alias.as_bytes() >= u.alias.as_bytes() {
            return Err(ErrorSpan::new(
                "E_MIR_WF",
                0,
                0,
                "uses not strictly sorted by alias",
            ));
        }
        if u.sanity_thms.is_empty() {
            return Err(ErrorSpan::new(
                "E_MIR_WF",
                0,
                0,
                "use pin requires >= 1 sanity_thm",
            ));
        }
        for j in 1..u.sanity_thms.len() {
            if u.sanity_thms[j - 1] >= u.sanity_thms[j] {
                return Err(ErrorSpan::new(
                    "E_MIR_WF",
                    0,
                    0,
                    "sanity_thms not strictly sorted",
                ));
            }
        }
    }

    // types sorted strictly by name
    for (i, t) in m.types.iter().enumerate() {
        if !is_valid_ident(&t.name) {
            return Err(ErrorSpan::new("E_MIR_WF", 0, 0, "invalid type name"));
        }
        if i > 0 && m.types[i - 1].name.as_bytes() >= t.name.as_bytes() {
            return Err(ErrorSpan::new(
                "E_MIR_WF",
                0,
                0,
                "types not strictly sorted by name",
            ));
        }
        validate_type_wf(&t.ty, 0)?;
    }

    check_unique_idents(m.reply_variants.iter().map(String::as_str), "reply_variants")?;
    check_unique_idents(m.parts.iter().map(|p| p.name.as_str()), "parts")?;
    check_unique_idents(m.states.iter().map(|s| s.name.as_str()), "states")?;
    check_unique_idents(m.buffers.iter().map(|b| b.name.as_str()), "buffers")?;
    check_unique_idents(m.effects.iter().map(|e| e.name.as_str()), "effects")?;
    check_unique_idents(m.views.iter().map(|v| v.name.as_str()), "views")?;
    check_unique_idents(m.invariants.iter().map(|v| v.name.as_str()), "invariants")?;
    check_unique_idents(m.contracts.iter().map(|c| c.name.as_str()), "contracts")?;
    check_unique_idents(m.events.iter().map(|e| e.name.as_str()), "events")?;
    check_unique_idents(m.scenarios.iter().map(|s| s.name.as_str()), "scenarios")?;
    check_unique_idents(m.relaxations.iter().map(|r| r.name.as_str()), "relaxations")?;

    // overrides sorted strictly by law_id, all legal per C_OVERRIDE_ALLOWED
    let mut has_silent_eviction = false;
    for (i, ov) in m.overrides.iter().enumerate() {
        if i > 0 && m.overrides[i - 1].law_id >= ov.law_id {
            return Err(ErrorSpan::new(
                "E_MIR_WF",
                0,
                0,
                "overrides not strictly sorted by law_id",
            ));
        }
        if !override_allowed(ov.law_id, ov.spec.tag()) {
            return Err(ErrorSpan::new(
                "E_OVERRIDE_FORBIDDEN",
                0,
                0,
                format!(
                    "override spec tag 0x{:02x} forbidden for law {}",
                    ov.spec.tag(),
                    ov.law_id
                ),
            ));
        }
        if !is_valid_reason(&ov.reason) {
            return Err(ErrorSpan::new("E_MIR_WF", 0, 0, "invalid override reason"));
        }
        match &ov.spec {
            OverrideSpec::WrappingMod { bits } => {
                if !matches!(bits, 8 | 16 | 32 | 64) {
                    return Err(ErrorSpan::new(
                        "E_MIR_WF",
                        0,
                        0,
                        "wrapping_mod bits must be in {8,16,32,64}",
                    ));
                }
            }
            OverrideSpec::RelErr { den, .. } => {
                if *den == 0 {
                    return Err(ErrorSpan::new(
                        "E_MIR_WF",
                        0,
                        0,
                        "rel_err denominator must be > 0",
                    ));
                }
            }
            OverrideSpec::SilentEviction => {
                has_silent_eviction = true;
            }
            OverrideSpec::RedactedExport { via_alias } => {
                if !m.uses.iter().any(|u| &u.alias == via_alias) {
                    return Err(ErrorSpan::new(
                        "E_UNPINNED_DOMAIN_MATH",
                        0,
                        0,
                        format!("redacted_export via `{via_alias}` is not a pinned use"),
                    ));
                }
            }
            _ => {}
        }
    }

    for s in &m.states {
        validate_type_wf(&s.ty, 0)?;
        if s.evict != EvictPolicy::Reject && !has_silent_eviction {
            return Err(ErrorSpan::new(
                "E_EVICT_WITHOUT_OVERRIDE",
                0,
                0,
                format!(
                    "state `{}` uses evict `{}` without `override BoundedState with silent_eviction`",
                    s.name,
                    s.evict.as_str()
                ),
            ));
        }
        validate_expr_wf(&s.init, 0)?;
    }

    for v in &m.views {
        validate_type_wf(&v.ret, 0)?;
        validate_expr_wf(&v.body, 0)?;
    }
    for inv in &m.invariants {
        validate_expr_wf(&inv.expr, 0)?;
    }
    for c in &m.contracts {
        for cl in &c.clauses {
            validate_expr_wf(cl, 0)?;
        }
    }
    for ev in &m.events {
        if let EventAuth::Guarded { pred, fail_reply } = &ev.auth {
            validate_expr_wf(pred, 0)?;
            if !is_valid_ident(fail_reply) {
                return Err(ErrorSpan::new("E_MIR_WF", 0, 0, "invalid auth fail_reply"));
            }
        }
        for ch in &ev.choices {
            validate_type_wf(&ch.ty, 0)?;
            match &ch.dom {
                ChoiceDom::SetExpr(e) => validate_expr_wf(e, 0)?,
                ChoiceDom::FiniteType(t) => validate_type_wf(t, 0)?,
            }
            if let Some(f) = &ch.filter {
                validate_expr_wf(f, 0)?;
            }
        }
        for g in &ev.guards {
            validate_expr_wf(&g.cond, 0)?;
            validate_expr_wf(&g.fail_reply, 0)?;
        }
        for pc in &ev.part_calls {
            for a in &pc.args {
                validate_expr_wf(a, 0)?;
            }
        }
        for tr in &ev.transitions {
            match &tr.kind {
                TransitionKind::Assign(e) => validate_expr_wf(e, 0)?,
                TransitionKind::MapPut { key, val } => {
                    validate_expr_wf(key, 0)?;
                    validate_expr_wf(val, 0)?;
                }
                TransitionKind::PartFieldAssign { val, .. } => validate_expr_wf(val, 0)?,
            }
        }
        for em in &ev.emits {
            for a in &em.args {
                validate_expr_wf(a, 0)?;
            }
        }
        validate_expr_wf(&ev.reply, 0)?;
    }
    for sc in &m.scenarios {
        for st in &sc.steps {
            for a in &st.args {
                validate_expr_wf(a, 0)?;
            }
        }
        validate_expr_wf(&sc.assertion, 0)?;
    }
    for rx in &m.relaxations {
        if !is_valid_reason(&rx.reason) {
            return Err(ErrorSpan::new("E_MIR_WF", 0, 0, "invalid relaxation reason"));
        }
        validate_expr_wf(&rx.condition, 0)?;
    }
    Ok(())
}

fn check_unique_idents<'a>(
    iter: impl Iterator<Item = &'a str>,
    section: &str,
) -> Result<(), ErrorSpan> {
    let mut seen = BTreeSet::new();
    for s in iter {
        if !is_valid_ident(s) {
            return Err(ErrorSpan::new(
                "E_MIR_WF",
                0,
                0,
                format!("invalid ident `{s}` in {section}"),
            ));
        }
        if !seen.insert(s) {
            return Err(ErrorSpan::new(
                "E_MIR_WF",
                0,
                0,
                format!("duplicate ident `{s}` in {section}"),
            ));
        }
    }
    Ok(())
}

fn validate_type_wf(ty: &MirType, depth: usize) -> Result<(), ErrorSpan> {
    if depth > MAX_EXPR_DEPTH {
        return Err(ErrorSpan::new("E_MIR_WF", 0, 0, "type nesting exceeds 256"));
    }
    match ty {
        MirType::Bool
        | MirType::U32
        | MirType::U64
        | MirType::Q16
        | MirType::Bytes
        | MirType::Unit => Ok(()),
        MirType::Range { lo, hi } => {
            if lo > hi {
                return Err(ErrorSpan::new("E_MIR_WF", 0, 0, "range lo > hi"));
            }
            Ok(())
        }
        MirType::Set(t)
        | MirType::Queue(t)
        | MirType::Log(t)
        | MirType::List(t)
        | MirType::Option(t)
        | MirType::History(t) => validate_type_wf(t, depth + 1),
        MirType::Map(k, v) => {
            validate_type_wf(k, depth + 1)?;
            validate_type_wf(v, depth + 1)
        }
        MirType::Enum { name, variants } => {
            if !is_valid_ident(name) {
                return Err(ErrorSpan::new("E_MIR_WF", 0, 0, "invalid enum name"));
            }
            check_unique_idents(variants.iter().map(String::as_str), "enum variants")
        }
        MirType::Record { name, fields } => {
            if !is_valid_ident(name) {
                return Err(ErrorSpan::new("E_MIR_WF", 0, 0, "invalid record name"));
            }
            for (i, (fn_, ft)) in fields.iter().enumerate() {
                if !is_valid_ident(fn_) {
                    return Err(ErrorSpan::new("E_MIR_WF", 0, 0, "invalid field name"));
                }
                if i > 0 && fields[i - 1].0.as_bytes() >= fn_.as_bytes() {
                    return Err(ErrorSpan::new(
                        "E_MIR_WF",
                        0,
                        0,
                        "record fields not strictly sorted",
                    ));
                }
                validate_type_wf(ft, depth + 1)?;
            }
            Ok(())
        }
        MirType::Opaque(n) => {
            if !is_valid_ident(n) {
                return Err(ErrorSpan::new("E_MIR_WF", 0, 0, "invalid opaque name"));
            }
            Ok(())
        }
    }
}

fn validate_expr_wf(e: &MirExpr, depth: usize) -> Result<(), ErrorSpan> {
    if depth > MAX_EXPR_DEPTH {
        return Err(ErrorSpan::new(
            "E_MIR_WF",
            0,
            0,
            "expression nesting exceeds 256",
        ));
    }
    validate_type_wf(&e.ty, 0)?;
    match &e.kind {
        MirExprKind::BoolLit(_) | MirExprKind::IntLit(_) | MirExprKind::DomainAll => Ok(()),
        MirExprKind::EmptySet => {
            if !matches!(e.ty, MirType::Set(_)) {
                return Err(ErrorSpan::new("E_MIR_WF", 0, 0, "EmptySet requires Set(T)"));
            }
            Ok(())
        }
        MirExprKind::EmptyMap => {
            if !matches!(e.ty, MirType::Map(_, _)) {
                return Err(ErrorSpan::new(
                    "E_MIR_WF",
                    0,
                    0,
                    "EmptyMap requires Map(K,V)",
                ));
            }
            Ok(())
        }
        MirExprKind::BytesLit(_) => {
            if e.ty != MirType::Bytes {
                return Err(ErrorSpan::new("E_MIR_WF", 0, 0, "BytesLit requires Bytes"));
            }
            Ok(())
        }
        MirExprKind::EmptySeq => {
            if !e.ty.is_seq() {
                return Err(ErrorSpan::new(
                    "E_MIR_WF",
                    0,
                    0,
                    "EmptySeq requires Queue|Log|List|History",
                ));
            }
            Ok(())
        }
        MirExprKind::SetLit(xs) => {
            for x in xs {
                validate_expr_wf(x, depth + 1)?;
            }
            Ok(())
        }
        MirExprKind::RecordLit(fs) => {
            for (i, (k, v)) in fs.iter().enumerate() {
                if !is_valid_ident(k) {
                    return Err(ErrorSpan::new("E_MIR_WF", 0, 0, "invalid record lit field"));
                }
                if i > 0 && fs[i - 1].0.as_bytes() >= k.as_bytes() {
                    return Err(ErrorSpan::new(
                        "E_MIR_WF",
                        0,
                        0,
                        "RecordLit fields not strictly sorted",
                    ));
                }
                validate_expr_wf(v, depth + 1)?;
            }
            Ok(())
        }
        MirExprKind::SetComp {
            elem,
            binders,
            src,
            filter,
        } => {
            validate_expr_wf(elem, depth + 1)?;
            for (bn, bt) in binders {
                if !is_valid_ident(bn) {
                    return Err(ErrorSpan::new("E_MIR_WF", 0, 0, "invalid binder"));
                }
                validate_type_wf(bt, 0)?;
            }
            validate_expr_wf(src, depth + 1)?;
            if let Some(f) = filter {
                validate_expr_wf(f, depth + 1)?;
            }
            Ok(())
        }
        MirExprKind::StateVar(s)
        | MirExprKind::ParamVar(s)
        | MirExprKind::LocalVar(s)
        | MirExprKind::ReplyVariant(s) => {
            if !is_valid_ident(s) {
                return Err(ErrorSpan::new("E_MIR_WF", 0, 0, "invalid var/variant"));
            }
            Ok(())
        }
        MirExprKind::ViewCall(n, args) | MirExprKind::PinnedMathCall(n, args) => {
            if !is_valid_ident(n) {
                return Err(ErrorSpan::new("E_MIR_WF", 0, 0, "invalid call target"));
            }
            for a in args {
                validate_expr_wf(a, depth + 1)?;
            }
            Ok(())
        }
        MirExprKind::PartViewCall(p, v, args) => {
            if !is_valid_ident(p) || !is_valid_ident(v) {
                return Err(ErrorSpan::new("E_MIR_WF", 0, 0, "invalid part view call"));
            }
            for a in args {
                validate_expr_wf(a, depth + 1)?;
            }
            Ok(())
        }
        MirExprKind::PartStateRef(p, f) => {
            if !is_valid_ident(p) || !is_valid_ident(f) {
                return Err(ErrorSpan::new("E_MIR_WF", 0, 0, "invalid part state ref"));
            }
            Ok(())
        }
        MirExprKind::FieldAccess(b, f) => {
            if !is_valid_ident(f) {
                return Err(ErrorSpan::new("E_MIR_WF", 0, 0, "invalid field access"));
            }
            validate_expr_wf(b, depth + 1)
        }
        MirExprKind::MapGet(m, k) | MirExprKind::MapWithout(m, k) => {
            validate_expr_wf(m, depth + 1)?;
            validate_expr_wf(k, depth + 1)
        }
        MirExprKind::BuiltinCall(_, args) => {
            for a in args {
                validate_expr_wf(a, depth + 1)?;
            }
            Ok(())
        }
        MirExprKind::Unary(_, x) => validate_expr_wf(x, depth + 1),
        MirExprKind::Binary(_, l, r) => {
            validate_expr_wf(l, depth + 1)?;
            validate_expr_wf(r, depth + 1)
        }
        MirExprKind::If(c, t, f) => {
            validate_expr_wf(c, depth + 1)?;
            validate_expr_wf(t, depth + 1)?;
            validate_expr_wf(f, depth + 1)
        }
    }
}

// ============================================================================
// Low-level Binary Primitives
// ============================================================================

pub fn write_u32(out: &mut Vec<u8>, v: u32) {
    out.extend_from_slice(&v.to_le_bytes());
}

pub fn write_bytes(out: &mut Vec<u8>, b: &[u8]) {
    write_u32(out, b.len() as u32);
    out.extend_from_slice(b);
}

pub fn write_str(out: &mut Vec<u8>, s: &str) {
    write_bytes(out, s.as_bytes());
}

fn encode_use_pin(out: &mut Vec<u8>, u: &UsePin) -> Result<(), ErrorSpan> {
    write_str(out, &u.alias);
    write_str(out, &u.domain);
    write_str(out, &u.name);
    write_u32(out, u.const_ext);
    out.extend_from_slice(&u.def_hash);
    write_u32(out, u.sanity_thms.len() as u32);
    for thm in &u.sanity_thms {
        out.extend_from_slice(thm);
    }
    Ok(())
}

fn decode_use_pin(r: &mut BinReader<'_>) -> Result<UsePin, String> {
    let alias = r.read_str()?;
    let domain = r.read_str()?;
    let name = r.read_str()?;
    let const_ext = r.read_u32()?;
    let def_hash = r.read_digest128()?;
    let n_s = r.read_u32()? as usize;
    let mut sanity_thms = Vec::with_capacity(n_s.min(64));
    for _ in 0..n_s {
        sanity_thms.push(r.read_digest128()?);
    }
    Ok(UsePin {
        alias,
        domain,
        name,
        const_ext,
        def_hash,
        sanity_thms,
    })
}

fn encode_params(out: &mut Vec<u8>, params: &[Param]) -> Result<(), ErrorSpan> {
    write_u32(out, params.len() as u32);
    for p in params {
        write_str(out, &p.name);
        encode_type(out, &p.ty, 0)?;
        out.push(u8::from(p.is_secret));
    }
    Ok(())
}

fn decode_params(r: &mut BinReader<'_>) -> Result<Vec<Param>, String> {
    let n = r.read_u32()? as usize;
    let mut params = Vec::with_capacity(n.min(64));
    for _ in 0..n {
        let name = r.read_str()?;
        let ty = decode_type(r, 0)?;
        let sec = r.read_u8()?;
        if sec > 1 {
            return Err("invalid is_secret flag".into());
        }
        params.push(Param {
            name,
            ty,
            is_secret: sec == 1,
        });
    }
    Ok(params)
}

fn encode_override_spec(out: &mut Vec<u8>, spec: &OverrideSpec) -> Result<(), ErrorSpan> {
    out.push(spec.tag());
    match spec {
        OverrideSpec::WrappingMod { bits } => write_u32(out, *bits),
        OverrideSpec::AbsErr {
            impl_expr,
            exact_expr,
            bound,
        } => {
            encode_expr(out, impl_expr, 0)?;
            encode_expr(out, exact_expr, 0)?;
            out.extend_from_slice(&bound.to_le_bytes());
        }
        OverrideSpec::RelErr {
            impl_expr,
            exact_expr,
            num,
            den,
        } => {
            encode_expr(out, impl_expr, 0)?;
            encode_expr(out, exact_expr, 0)?;
            out.extend_from_slice(&num.to_le_bytes());
            out.extend_from_slice(&den.to_le_bytes());
        }
        OverrideSpec::DurableBeforeReply { max_batch_ticks } => write_u32(out, *max_batch_ticks),
        OverrideSpec::DirtyRect { pixel_tolerance } => write_u32(out, *pixel_tolerance),
        OverrideSpec::EphemeralCache
        | OverrideSpec::BrowserLocalOnly
        | OverrideSpec::SilentEviction => {}
        OverrideSpec::RedactedExport { via_alias } => write_str(out, via_alias),
        OverrideSpec::TotalDiv { div_zero } => out.extend_from_slice(&div_zero.to_le_bytes()),
    }
    Ok(())
}

fn decode_override_spec(r: &mut BinReader<'_>) -> Result<OverrideSpec, String> {
    match r.read_u8()? {
        0x01 => Ok(OverrideSpec::WrappingMod { bits: r.read_u32()? }),
        0x02 => Ok(OverrideSpec::AbsErr {
            impl_expr: decode_expr(r, 0)?,
            exact_expr: decode_expr(r, 0)?,
            bound: r.read_u64()?,
        }),
        0x03 => Ok(OverrideSpec::RelErr {
            impl_expr: decode_expr(r, 0)?,
            exact_expr: decode_expr(r, 0)?,
            num: r.read_u64()?,
            den: r.read_u64()?,
        }),
        0x04 => Ok(OverrideSpec::DurableBeforeReply {
            max_batch_ticks: r.read_u32()?,
        }),
        0x05 => Ok(OverrideSpec::DirtyRect {
            pixel_tolerance: r.read_u32()?,
        }),
        0x06 => Ok(OverrideSpec::EphemeralCache),
        0x07 => Ok(OverrideSpec::BrowserLocalOnly),
        0x08 => Ok(OverrideSpec::SilentEviction),
        0x09 => Ok(OverrideSpec::RedactedExport {
            via_alias: r.read_str()?,
        }),
        0x0A => Ok(OverrideSpec::TotalDiv {
            div_zero: r.read_u64()? as i64,
        }),
        tag => Err(format!("unknown override spec tag 0x{tag:02x}")),
    }
}

fn encode_type(out: &mut Vec<u8>, ty: &MirType, depth: usize) -> Result<(), ErrorSpan> {
    if depth > MAX_EXPR_DEPTH {
        return Err(ErrorSpan::new("E_MIR2_LIMIT", 0, 0, "type depth > 256"));
    }
    match ty {
        MirType::Bool => out.push(0x00),
        MirType::U32 => out.push(0x01),
        MirType::U64 => out.push(0x02),
        MirType::Q16 => out.push(0x03),
        MirType::Bytes => out.push(0x04),
        MirType::Unit => out.push(0x05),
        MirType::Range { lo, hi } => {
            out.push(0x06);
            out.extend_from_slice(&lo.to_le_bytes());
            out.extend_from_slice(&hi.to_le_bytes());
        }
        MirType::Set(t) => {
            out.push(0x07);
            encode_type(out, t, depth + 1)?;
        }
        MirType::Map(k, v) => {
            out.push(0x08);
            encode_type(out, k, depth + 1)?;
            encode_type(out, v, depth + 1)?;
        }
        MirType::Queue(t) => {
            out.push(0x09);
            encode_type(out, t, depth + 1)?;
        }
        MirType::Log(t) => {
            out.push(0x0A);
            encode_type(out, t, depth + 1)?;
        }
        MirType::List(t) => {
            out.push(0x0B);
            encode_type(out, t, depth + 1)?;
        }
        MirType::Option(t) => {
            out.push(0x0C);
            encode_type(out, t, depth + 1)?;
        }
        MirType::History(t) => {
            out.push(0x0D);
            encode_type(out, t, depth + 1)?;
        }
        MirType::Enum { name, variants } => {
            out.push(0x0E);
            write_str(out, name);
            write_u32(out, variants.len() as u32);
            for v in variants {
                write_str(out, v);
            }
        }
        MirType::Record { name, fields } => {
            out.push(0x0F);
            write_str(out, name);
            write_u32(out, fields.len() as u32);
            for (k, ft) in fields {
                write_str(out, k);
                encode_type(out, ft, depth + 1)?;
            }
        }
        MirType::Opaque(n) => {
            out.push(0x10);
            write_str(out, n);
        }
    }
    Ok(())
}

fn decode_type(r: &mut BinReader<'_>, depth: usize) -> Result<MirType, String> {
    if depth > MAX_EXPR_DEPTH {
        return Err("type nesting > 256".into());
    }
    match r.read_u8()? {
        0x00 => Ok(MirType::Bool),
        0x01 => Ok(MirType::U32),
        0x02 => Ok(MirType::U64),
        0x03 => Ok(MirType::Q16),
        0x04 => Ok(MirType::Bytes),
        0x05 => Ok(MirType::Unit),
        0x06 => {
            let lo = r.read_u64()?;
            let hi = r.read_u64()?;
            Ok(MirType::Range { lo, hi })
        }
        0x07 => Ok(MirType::Set(Box::new(decode_type(r, depth + 1)?))),
        0x08 => {
            let k = decode_type(r, depth + 1)?;
            let v = decode_type(r, depth + 1)?;
            Ok(MirType::Map(Box::new(k), Box::new(v)))
        }
        0x09 => Ok(MirType::Queue(Box::new(decode_type(r, depth + 1)?))),
        0x0A => Ok(MirType::Log(Box::new(decode_type(r, depth + 1)?))),
        0x0B => Ok(MirType::List(Box::new(decode_type(r, depth + 1)?))),
        0x0C => Ok(MirType::Option(Box::new(decode_type(r, depth + 1)?))),
        0x0D => Ok(MirType::History(Box::new(decode_type(r, depth + 1)?))),
        0x0E => {
            let name = r.read_str()?;
            let n = r.read_u32()? as usize;
            let mut variants = Vec::with_capacity(n.min(64));
            for _ in 0..n {
                variants.push(r.read_str()?);
            }
            Ok(MirType::Enum { name, variants })
        }
        0x0F => {
            let name = r.read_str()?;
            let n = r.read_u32()? as usize;
            let mut fields = Vec::with_capacity(n.min(64));
            for _ in 0..n {
                let k = r.read_str()?;
                let ft = decode_type(r, depth + 1)?;
                fields.push((k, ft));
            }
            Ok(MirType::Record { name, fields })
        }
        0x10 => Ok(MirType::Opaque(r.read_str()?)),
        tag => Err(format!("unknown MirType tag 0x{tag:02x}")),
    }
}

fn encode_expr(out: &mut Vec<u8>, e: &MirExpr, depth: usize) -> Result<(), ErrorSpan> {
    if depth > MAX_EXPR_DEPTH {
        return Err(ErrorSpan::new("E_MIR2_LIMIT", 0, 0, "expr depth > 256"));
    }
    match &e.kind {
        MirExprKind::BoolLit(b) => {
            out.push(0x00);
            out.push(u8::from(*b));
        }
        MirExprKind::IntLit(v) => {
            out.push(0x01);
            out.extend_from_slice(&v.to_le_bytes());
        }
        MirExprKind::EmptySet => out.push(0x02),
        MirExprKind::EmptyMap => out.push(0x03),
        MirExprKind::DomainAll => out.push(0x04),
        MirExprKind::SetLit(xs) => {
            out.push(0x05);
            write_u32(out, xs.len() as u32);
            for x in xs {
                encode_expr(out, x, depth + 1)?;
            }
        }
        MirExprKind::RecordLit(fs) => {
            out.push(0x06);
            write_u32(out, fs.len() as u32);
            for (k, v) in fs {
                write_str(out, k);
                encode_expr(out, v, depth + 1)?;
            }
        }
        MirExprKind::SetComp {
            elem,
            binders,
            src,
            filter,
        } => {
            out.push(0x07);
            encode_expr(out, elem, depth + 1)?;
            write_u32(out, binders.len() as u32);
            for (bn, bt) in binders {
                write_str(out, bn);
                encode_type(out, bt, 0)?;
            }
            encode_expr(out, src, depth + 1)?;
            match filter {
                None => out.push(0),
                Some(f) => {
                    out.push(1);
                    encode_expr(out, f, depth + 1)?;
                }
            }
        }
        MirExprKind::StateVar(s) => {
            out.push(0x08);
            write_str(out, s);
        }
        MirExprKind::ParamVar(s) => {
            out.push(0x09);
            write_str(out, s);
        }
        MirExprKind::LocalVar(s) => {
            out.push(0x0A);
            write_str(out, s);
        }
        MirExprKind::ViewCall(n, args) => {
            out.push(0x0B);
            write_str(out, n);
            write_u32(out, args.len() as u32);
            for a in args {
                encode_expr(out, a, depth + 1)?;
            }
        }
        MirExprKind::PartViewCall(p, v, args) => {
            out.push(0x0C);
            write_str(out, p);
            write_str(out, v);
            write_u32(out, args.len() as u32);
            for a in args {
                encode_expr(out, a, depth + 1)?;
            }
        }
        MirExprKind::ReplyVariant(v) => {
            out.push(0x0D);
            write_str(out, v);
        }
        MirExprKind::FieldAccess(b, f) => {
            out.push(0x0E);
            encode_expr(out, b, depth + 1)?;
            write_str(out, f);
        }
        MirExprKind::MapGet(m, k) => {
            out.push(0x0F);
            encode_expr(out, m, depth + 1)?;
            encode_expr(out, k, depth + 1)?;
        }
        MirExprKind::MapWithout(m, k) => {
            out.push(0x10);
            encode_expr(out, m, depth + 1)?;
            encode_expr(out, k, depth + 1)?;
        }
        MirExprKind::BuiltinCall(id, args) => {
            out.push(0x11);
            out.push(*id as u8);
            write_u32(out, args.len() as u32);
            for a in args {
                encode_expr(out, a, depth + 1)?;
            }
        }
        MirExprKind::PinnedMathCall(a, args) => {
            out.push(0x12);
            write_str(out, a);
            write_u32(out, args.len() as u32);
            for arg in args {
                encode_expr(out, arg, depth + 1)?;
            }
        }
        MirExprKind::Unary(op, x) => {
            out.push(0x13);
            out.push(*op as u8);
            encode_expr(out, x, depth + 1)?;
        }
        MirExprKind::Binary(op, l, r) => {
            out.push(0x14);
            out.push(*op as u8);
            encode_expr(out, l, depth + 1)?;
            encode_expr(out, r, depth + 1)?;
        }
        MirExprKind::If(c, t, f) => {
            out.push(0x15);
            encode_expr(out, c, depth + 1)?;
            encode_expr(out, t, depth + 1)?;
            encode_expr(out, f, depth + 1)?;
        }
        MirExprKind::PartStateRef(p, f) => {
            out.push(0x16);
            write_str(out, p);
            write_str(out, f);
        }
        MirExprKind::BytesLit(b) => {
            out.push(0x17);
            write_bytes(out, b);
        }
        MirExprKind::EmptySeq => out.push(0x18),
    }
    encode_type(out, &e.ty, 0)
}

fn decode_expr(r: &mut BinReader<'_>, depth: usize) -> Result<MirExpr, String> {
    if depth > MAX_EXPR_DEPTH {
        return Err("expr nesting > 256".into());
    }
    let tag = r.read_u8()?;
    let kind = match tag {
        0x00 => {
            let v = r.read_u8()?;
            if v > 1 {
                return Err("invalid bool lit".into());
            }
            MirExprKind::BoolLit(v == 1)
        }
        0x01 => MirExprKind::IntLit(r.read_u64()? as i64),
        0x02 => MirExprKind::EmptySet,
        0x03 => MirExprKind::EmptyMap,
        0x04 => MirExprKind::DomainAll,
        0x05 => {
            let n = r.read_u32()? as usize;
            let mut xs = Vec::with_capacity(n.min(64));
            for _ in 0..n {
                xs.push(decode_expr(r, depth + 1)?);
            }
            MirExprKind::SetLit(xs)
        }
        0x06 => {
            let n = r.read_u32()? as usize;
            let mut fs = Vec::with_capacity(n.min(64));
            for _ in 0..n {
                let k = r.read_str()?;
                let v = decode_expr(r, depth + 1)?;
                fs.push((k, v));
            }
            MirExprKind::RecordLit(fs)
        }
        0x07 => {
            let elem = Box::new(decode_expr(r, depth + 1)?);
            let n = r.read_u32()? as usize;
            let mut binders = Vec::with_capacity(n.min(16));
            for _ in 0..n {
                let bn = r.read_str()?;
                let bt = decode_type(r, 0)?;
                binders.push((bn, bt));
            }
            let src = Box::new(decode_expr(r, depth + 1)?);
            let filter = match r.read_u8()? {
                0 => None,
                1 => Some(Box::new(decode_expr(r, depth + 1)?)),
                _ => return Err("invalid opt tag in SetComp".into()),
            };
            MirExprKind::SetComp {
                elem,
                binders,
                src,
                filter,
            }
        }
        0x08 => MirExprKind::StateVar(r.read_str()?),
        0x09 => MirExprKind::ParamVar(r.read_str()?),
        0x0A => MirExprKind::LocalVar(r.read_str()?),
        0x0B => {
            let n = r.read_str()?;
            let c = r.read_u32()? as usize;
            let mut args = Vec::with_capacity(c.min(64));
            for _ in 0..c {
                args.push(decode_expr(r, depth + 1)?);
            }
            MirExprKind::ViewCall(n, args)
        }
        0x0C => {
            let p = r.read_str()?;
            let v = r.read_str()?;
            let c = r.read_u32()? as usize;
            let mut args = Vec::with_capacity(c.min(64));
            for _ in 0..c {
                args.push(decode_expr(r, depth + 1)?);
            }
            MirExprKind::PartViewCall(p, v, args)
        }
        0x0D => MirExprKind::ReplyVariant(r.read_str()?),
        0x0E => {
            let b = Box::new(decode_expr(r, depth + 1)?);
            let f = r.read_str()?;
            MirExprKind::FieldAccess(b, f)
        }
        0x0F => {
            let m = Box::new(decode_expr(r, depth + 1)?);
            let k = Box::new(decode_expr(r, depth + 1)?);
            MirExprKind::MapGet(m, k)
        }
        0x10 => {
            let m = Box::new(decode_expr(r, depth + 1)?);
            let k = Box::new(decode_expr(r, depth + 1)?);
            MirExprKind::MapWithout(m, k)
        }
        0x11 => {
            let id = BuiltinId::from_u8(r.read_u8()?).ok_or("invalid builtin id")?;
            let c = r.read_u32()? as usize;
            let mut args = Vec::with_capacity(c.min(64));
            for _ in 0..c {
                args.push(decode_expr(r, depth + 1)?);
            }
            MirExprKind::BuiltinCall(id, args)
        }
        0x12 => {
            let a = r.read_str()?;
            let c = r.read_u32()? as usize;
            let mut args = Vec::with_capacity(c.min(64));
            for _ in 0..c {
                args.push(decode_expr(r, depth + 1)?);
            }
            MirExprKind::PinnedMathCall(a, args)
        }
        0x13 => {
            let op = MirUnaryOp::from_u8(r.read_u8()?).ok_or("invalid unary op")?;
            let x = Box::new(decode_expr(r, depth + 1)?);
            MirExprKind::Unary(op, x)
        }
        0x14 => {
            let op = MirBinaryOp::from_u8(r.read_u8()?).ok_or("invalid binary op")?;
            let l = Box::new(decode_expr(r, depth + 1)?);
            let rhs = Box::new(decode_expr(r, depth + 1)?);
            MirExprKind::Binary(op, l, rhs)
        }
        0x15 => {
            let c = Box::new(decode_expr(r, depth + 1)?);
            let t = Box::new(decode_expr(r, depth + 1)?);
            let f = Box::new(decode_expr(r, depth + 1)?);
            MirExprKind::If(c, t, f)
        }
        0x16 => {
            let p = r.read_str()?;
            let f = r.read_str()?;
            MirExprKind::PartStateRef(p, f)
        }
        0x17 => MirExprKind::BytesLit(r.read_bytes()?.to_vec()),
        0x18 => MirExprKind::EmptySeq,
        _ => return Err(format!("unknown MirExpr tag 0x{tag:02x}")),
    };
    let ty = decode_type(r, 0)?;
    Ok(MirExpr { kind, ty })
}

pub struct BinReader<'a> {
    data: &'a [u8],
    pos: usize,
}

impl<'a> BinReader<'a> {
    pub fn new(data: &'a [u8]) -> Self {
        Self { data, pos: 0 }
    }

    pub fn remaining(&self) -> usize {
        self.data.len().saturating_sub(self.pos)
    }

    pub fn read_exact(&mut self, n: usize) -> Result<&'a [u8], String> {
        let end = self.pos.checked_add(n).ok_or("offset overflow")?;
        if end > self.data.len() {
            return Err("unexpected EOF".into());
        }
        let s = &self.data[self.pos..end];
        self.pos = end;
        Ok(s)
    }

    pub fn read_u8(&mut self) -> Result<u8, String> {
        Ok(self.read_exact(1)?[0])
    }

    pub fn read_u16(&mut self) -> Result<u16, String> {
        let s = self.read_exact(2)?;
        Ok(u16::from_le_bytes([s[0], s[1]]))
    }

    pub fn read_u32(&mut self) -> Result<u32, String> {
        let s = self.read_exact(4)?;
        Ok(u32::from_le_bytes([s[0], s[1], s[2], s[3]]))
    }

    pub fn read_u64(&mut self) -> Result<u64, String> {
        let s = self.read_exact(8)?;
        Ok(u64::from_le_bytes([
            s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7],
        ]))
    }

    pub fn read_digest128(&mut self) -> Result<[u8; 128], String> {
        let s = self.read_exact(128)?;
        let mut out = [0u8; 128];
        out.copy_from_slice(s);
        Ok(out)
    }

    pub fn read_bytes(&mut self) -> Result<&'a [u8], String> {
        let len = self.read_u32()? as usize;
        self.read_exact(len)
    }

    pub fn read_str(&mut self) -> Result<String, String> {
        let b = self.read_bytes()?;
        core::str::from_utf8(b)
            .map(|s| s.to_string())
            .map_err(|_| "invalid UTF-8".into())
    }

    pub fn expect_eof(&self) -> Result<(), String> {
        if self.pos != self.data.len() {
            return Err("trailing bytes".into());
        }
        Ok(())
    }
}
