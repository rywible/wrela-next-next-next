//! Canonical `MIR2` & `PDF2` v2 binary codecs (Lock 2 §1.2, §1.4, §6.7),
//! `SafeDefaultsV1` 14-law table & 7/7 relaxable override legality table (§1.3),
//! and a deterministic `MIR2` state/expression/transition evaluator.
//!
//! Zero `HashMap`/`HashSet` iteration anywhere (uses `BTreeMap`/`BTreeSet`).

use std::collections::{BTreeMap, BTreeSet};

use holw_sdk::v2::Digest128;

use crate::wire::{
    check_v2_header, hv2_defaults, hv2_mir, write_v2_header, BinReader, BinWriter, WireError,
    MAGIC_MIR2, MAGIC_PDF2,
};

pub const MAX_MIR2_BYTES: usize = 4 * 1024 * 1024;
pub const MAX_EXPR_DEPTH: usize = 256;
pub const SAFE_DEFAULTS_V1_ALL: u16 = 0x3FFF;

// ============================================================================
// SafeDefaultsV1: 14 Laws & 7/7 Relaxable Split (Lock 2 §1.3)
// ============================================================================

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
#[repr(u8)]
pub enum SafeLaw {
    NoSilentWrap = 1,
    ExactArithmetic = 2,
    InBounds = 3,
    AtomicStep = 4,
    DeterministicTotal = 5,
    BoundedState = 6,
    ValidMigration = 7,
    DurableOnAck = 8,
    ExactEffectOrder = 9,
    FailClosedExternal = 10,
    ClosedEffects = 11,
    StrictIsolation = 12,
    ExplicitAuthorization = 13,
    NoSecretLeak = 14,
}

impl SafeLaw {
    pub const ALL: [SafeLaw; 14] = [
        Self::NoSilentWrap,
        Self::ExactArithmetic,
        Self::InBounds,
        Self::AtomicStep,
        Self::DeterministicTotal,
        Self::BoundedState,
        Self::ValidMigration,
        Self::DurableOnAck,
        Self::ExactEffectOrder,
        Self::FailClosedExternal,
        Self::ClosedEffects,
        Self::StrictIsolation,
        Self::ExplicitAuthorization,
        Self::NoSecretLeak,
    ];

    pub fn from_id(id: u8) -> Option<Self> {
        match id {
            1 => Some(Self::NoSilentWrap),
            2 => Some(Self::ExactArithmetic),
            3 => Some(Self::InBounds),
            4 => Some(Self::AtomicStep),
            5 => Some(Self::DeterministicTotal),
            6 => Some(Self::BoundedState),
            7 => Some(Self::ValidMigration),
            8 => Some(Self::DurableOnAck),
            9 => Some(Self::ExactEffectOrder),
            10 => Some(Self::FailClosedExternal),
            11 => Some(Self::ClosedEffects),
            12 => Some(Self::StrictIsolation),
            13 => Some(Self::ExplicitAuthorization),
            14 => Some(Self::NoSecretLeak),
            _ => None,
        }
    }

    pub fn id(self) -> u8 {
        self as u8
    }

    pub fn name(self) -> &'static str {
        match self {
            Self::NoSilentWrap => "NoSilentWrap",
            Self::ExactArithmetic => "ExactArithmetic",
            Self::InBounds => "InBounds",
            Self::AtomicStep => "AtomicStep",
            Self::DeterministicTotal => "DeterministicTotal",
            Self::BoundedState => "BoundedState",
            Self::ValidMigration => "ValidMigration",
            Self::DurableOnAck => "DurableOnAck",
            Self::ExactEffectOrder => "ExactEffectOrder",
            Self::FailClosedExternal => "FailClosedExternal",
            Self::ClosedEffects => "ClosedEffects",
            Self::StrictIsolation => "StrictIsolation",
            Self::ExplicitAuthorization => "ExplicitAuthorization",
            Self::NoSecretLeak => "NoSecretLeak",
        }
    }

    pub fn is_relaxable(self) -> bool {
        matches!(
            self,
            Self::NoSilentWrap
                | Self::ExactArithmetic
                | Self::InBounds
                | Self::BoundedState
                | Self::DurableOnAck
                | Self::ExactEffectOrder
                | Self::NoSecretLeak
        )
    }

    /// Locked `C_OVERRIDE_ALLOWED(law, spec_tag)` table (Lock 2 §1.3).
    pub fn allows_override_tag(self, spec_tag: u8) -> bool {
        match self {
            Self::NoSilentWrap => spec_tag == 0x01,
            Self::ExactArithmetic => spec_tag == 0x02 || spec_tag == 0x03,
            Self::InBounds => spec_tag == 0x0A,
            Self::BoundedState => spec_tag == 0x08,
            Self::DurableOnAck => spec_tag == 0x06 || spec_tag == 0x07,
            Self::ExactEffectOrder => spec_tag == 0x04 || spec_tag == 0x05,
            Self::NoSecretLeak => spec_tag == 0x09,
            Self::AtomicStep
            | Self::DeterministicTotal
            | Self::ValidMigration
            | Self::FailClosedExternal
            | Self::ClosedEffects
            | Self::StrictIsolation
            | Self::ExplicitAuthorization => false,
        }
    }
}

// ============================================================================
// MIR2 AST Types (Lock 2 §1.2 + §6.7 Extensions)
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
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum MirType {
    Bool,
    U32,
    U64,
    Q16,
    Bytes,
    Unit,
    Range { lo: i64, hi: i64 },
    Set(Box<MirType>),
    Map(Box<MirType>, Box<MirType>),
    Queue(Box<MirType>),
    Log(Box<MirType>),
    List(Box<MirType>),
    Option(Box<MirType>),
    History(Box<MirType>),
    Enum { name: String, variants: Vec<String> },
    Record { name: String, fields: Vec<(String, MirType)> },
    Opaque(String),
}

impl MirType {
    pub fn is_unbounded_collection(&self) -> bool {
        match self {
            Self::Bytes => true,
            Self::Set(inner)
            | Self::Queue(inner)
            | Self::Log(inner)
            | Self::List(inner)
            | Self::History(inner) => inner.finite_cardinality().is_none(),
            Self::Map(k, _) => k.finite_cardinality().is_none(),
            _ => false,
        }
    }

    pub fn finite_cardinality(&self) -> Option<u64> {
        match self {
            Self::Bool => Some(2),
            Self::Unit => Some(1),
            Self::Range { lo, hi } if lo <= hi => {
                let span = (*hi as i128) - (*lo as i128) + 1;
                u64::try_from(span).ok()
            }
            Self::Enum { variants, .. } => Some(variants.len() as u64),
            Self::Set(inner) => {
                let c = inner.finite_cardinality()?;
                if c <= 20 {
                    Some(1u64 << c)
                } else {
                    None
                }
            }
            _ => None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct MirExpr {
    pub kind: MirExprKind,
    pub ty: MirType,
}

impl MirExpr {
    pub fn new(kind: MirExprKind, ty: MirType) -> Self {
        Self { kind, ty }
    }

    pub fn bool_lit(v: bool) -> Self {
        Self::new(MirExprKind::BoolLit(v), MirType::Bool)
    }

    pub fn int_lit(v: i64, ty: MirType) -> Self {
        Self::new(MirExprKind::IntLit(v), ty)
    }

    pub fn state_var(name: impl Into<String>, ty: MirType) -> Self {
        Self::new(MirExprKind::StateVar(name.into()), ty)
    }

    pub fn param_var(name: impl Into<String>, ty: MirType) -> Self {
        Self::new(MirExprKind::ParamVar(name.into()), ty)
    }

    pub fn local_var(name: impl Into<String>, ty: MirType) -> Self {
        Self::new(MirExprKind::LocalVar(name.into()), ty)
    }

    pub fn reply(name: impl Into<String>) -> Self {
        Self::new(MirExprKind::ReplyVariant(name.into()), MirType::Unit)
    }

    pub fn binary(op: MirBinaryOp, lhs: MirExpr, rhs: MirExpr, ty: MirType) -> Self {
        Self::new(
            MirExprKind::Binary {
                op,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            },
            ty,
        )
    }

    pub fn unary(op: MirUnaryOp, expr: MirExpr, ty: MirType) -> Self {
        Self::new(
            MirExprKind::Unary {
                op,
                expr: Box::new(expr),
            },
            ty,
        )
    }

    pub fn ite(cond: MirExpr, then_br: MirExpr, else_br: MirExpr, ty: MirType) -> Self {
        Self::new(
            MirExprKind::If {
                cond: Box::new(cond),
                then_br: Box::new(then_br),
                else_br: Box::new(else_br),
            },
            ty,
        )
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum MirExprKind {
    BoolLit(bool),
    IntLit(i64),
    EmptySet,
    EmptyMap,
    DomainAll,
    SetLit(Vec<MirExpr>),
    RecordLit(Vec<(String, MirExpr)>),
    SetComp {
        elem: Box<MirExpr>,
        binders: Vec<(String, MirType)>,
        src: Box<MirExpr>,
        filter: Option<Box<MirExpr>>,
    },
    StateVar(String),
    ParamVar(String),
    LocalVar(String),
    ViewCall(String, Vec<MirExpr>),
    PartViewCall(String, String, Vec<MirExpr>),
    ReplyVariant(String),
    FieldAccess(Box<MirExpr>, String),
    MapGet(Box<MirExpr>, Box<MirExpr>),
    MapWithout(Box<MirExpr>, Box<MirExpr>),
    BuiltinCall(u8, Vec<MirExpr>),
    PinnedMathCall(String, Vec<MirExpr>),
    Unary {
        op: MirUnaryOp,
        expr: Box<MirExpr>,
    },
    Binary {
        op: MirBinaryOp,
        lhs: Box<MirExpr>,
        rhs: Box<MirExpr>,
    },
    If {
        cond: Box<MirExpr>,
        then_br: Box<MirExpr>,
        else_br: Box<MirExpr>,
    },
    PartStateRef(String, String),
    BytesLit(Vec<u8>),
    EmptySeq,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UsePin {
    pub alias: String,
    pub domain: String,
    pub name: String,
    pub const_ext: u32,
    pub def_hash: Digest128,
    pub sanity_thms: Vec<Digest128>,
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
    pub secret: bool,
    pub durable: bool,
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
    pub elem: u8,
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
    AbsErr { impl_e: MirExpr, exact_e: MirExpr, bound: u64 },       // 0x02
    RelErr { impl_e: MirExpr, exact_e: MirExpr, num: u64, den: u64 }, // 0x03
    DurableBeforeReply { max_batch_ticks: u32 },                    // 0x04
    DirtyRect { pixel_tolerance: u32 },                             // 0x05
    EphemeralCache,                                                 // 0x06
    BrowserLocalOnly,                                               // 0x07
    SilentEviction,                                                 // 0x08
    RedactedExport { alias: String },                               // 0x09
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
pub enum ChoiceDomain {
    SetExpr(MirExpr),
    FiniteType(MirType),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ChoiceEntry {
    pub var: String,
    pub ty: MirType,
    pub domain: ChoiceDomain,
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
    pub op: u8,
    pub normalized_value: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ObjectiveEntry {
    pub dir: u8,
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

// Lock 2 §6.7: Inline `witness`/`forbid` scenarios & explicit relaxations
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum ScenarioKind {
    Witness = 0,
    Forbid = 1,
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
    pub predicate: MirExpr,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MirRelaxation {
    /// Explicit nondeterministic choice relaxation (`choose`) on an event.
    Choose { event: String, reason: String },
    /// Explicit approximation relaxation (`approx`) on an event.
    Approx { event: String, reason: String },
    /// Explicit terminal state predicate (`terminal name when pred because reason`).
    Terminal { name: String, predicate: MirExpr, reason: String },
    /// Explicit acknowledgment of a boundary behavior (`allow_behavior id because reason`).
    AllowBehavior { behavior_id: String, reason: String },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirMachine {
    pub name: String,
    pub strength: Strength,
    pub defaults_name: String,
    pub defaults_digest: Digest128,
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
    /// Stage 5 Lock 2 §6.7 inline `witness`/`forbid` scenarios.
    pub scenarios: Vec<MirScenario>,
    /// Stage 5 Lock 2 §6.7 explicit relaxations (`choose`, `approx`, `terminal`, `allow_behavior`).
    pub relaxations: Vec<MirRelaxation>,
}

impl MirMachine {
    pub fn empty(name: impl Into<String>) -> Self {
        Self {
            name: name.into(),
            strength: Strength::ExactIo,
            defaults_name: "SafeDefaultsV1".to_string(),
            defaults_digest: Digest128([0u8; 128]),
            uses: Vec::new(),
            types: Vec::new(),
            reply_variants: vec!["Ok".to_string(), "Rejected".to_string()],
            parts: Vec::new(),
            states: Vec::new(),
            buffers: Vec::new(),
            effects: Vec::new(),
            views: Vec::new(),
            invariants: Vec::new(),
            contracts: Vec::new(),
            overrides: Vec::new(),
            events: Vec::new(),
            deploys: Vec::new(),
            scenarios: Vec::new(),
            relaxations: Vec::new(),
        }
    }

    pub fn has_override(&self, law: SafeLaw) -> Option<&OverrideEntry> {
        self.overrides.iter().find(|o| o.law_id == law.id())
    }

    pub fn encode(&self) -> Vec<u8> {
        let mut w = BinWriter::with_capacity(512);
        write_v2_header(&mut w, MAGIC_MIR2);
        w.write_str(&self.name);
        w.write_u8(self.strength as u8);
        w.write_str(&self.defaults_name);
        w.write_digest128(&self.defaults_digest);

        write_list(&mut w, &self.uses, encode_use_pin);
        write_list(&mut w, &self.types, |w, t| {
            w.write_str(&t.name);
            encode_type(w, &t.ty);
        });
        write_list(&mut w, &self.reply_variants, |w, s| w.write_str(s));
        write_list(&mut w, &self.parts, |w, p| {
            w.write_str(&p.name);
            w.write_str(&p.machine);
            write_list(w, &p.type_args, encode_type);
            w.write_u8(p.strength as u8);
            write_list(w, &p.allowed_effects, |w, s| w.write_str(s));
        });
        write_list(&mut w, &self.states, |w, s| {
            w.write_str(&s.name);
            encode_type(w, &s.ty);
            let flags = (u8::from(s.secret)) | (u8::from(s.durable) << 1);
            w.write_u8(flags);
            match s.cap {
                None => w.write_u8(0),
                Some(c) => {
                    w.write_u8(1);
                    w.write_u64(c);
                }
            }
            w.write_u8(s.evict as u8);
            encode_expr(w, &s.init);
        });
        write_list(&mut w, &self.buffers, |w, b| {
            w.write_str(&b.name);
            w.write_u8(b.elem);
            w.write_u64(b.elem_count);
            w.write_u64(b.size_bytes);
            w.write_u32(b.min_wasm_pages);
        });
        write_list(&mut w, &self.effects, |w, e| {
            w.write_str(&e.name);
            write_list(w, &e.params, encode_param);
        });
        write_list(&mut w, &self.views, |w, v| {
            w.write_str(&v.name);
            write_list(w, &v.params, encode_param);
            encode_type(w, &v.ret);
            encode_expr(w, &v.body);
        });
        write_list(&mut w, &self.invariants, |w, inv| {
            w.write_str(&inv.name);
            encode_expr(w, &inv.expr);
        });
        write_list(&mut w, &self.contracts, |w, c| {
            w.write_str(&c.name);
            write_list(w, &c.clauses, encode_expr);
        });
        write_list(&mut w, &self.overrides, encode_override);
        write_list(&mut w, &self.events, encode_event);
        write_list(&mut w, &self.deploys, encode_deploy);
        // Optional trailing §6.7 extension block (omitted when both empty for exact §1.2 parity!)
        if !self.scenarios.is_empty() || !self.relaxations.is_empty() {
            w.write_raw(b"S5X1");
            write_list(&mut w, &self.scenarios, encode_scenario);
            write_list(&mut w, &self.relaxations, encode_relaxation);
        }
        w.into_bytes()
    }

    pub fn spec_digest(&self) -> Digest128 {
        hv2_mir(&self.encode())
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, WireError> {
        if bytes.len() > MAX_MIR2_BYTES {
            return Err(WireError::LimitExceeded("MIR2 file > 4 MiB"));
        }
        let mut r = BinReader::new(bytes);
        check_v2_header(&mut r, MAGIC_MIR2, "MIR2")?;
        let name = r.read_str(64, "machine.name")?;
        let strength = Strength::from_u8(r.read_u8("machine.strength")?)
            .ok_or(WireError::BadHeader("invalid strength"))?;
        let defaults_name = r.read_str(64, "machine.defaults_name")?;
        let defaults_digest = r.read_digest128("machine.defaults_digest")?;

        let uses = read_list(&mut r, decode_use_pin, "uses")?;
        let types = read_list(
            &mut r,
            |r| {
                Ok(TypeEntry {
                    name: r.read_str(64, "type.name")?,
                    ty: decode_type(r, 0)?,
                })
            },
            "types",
        )?;
        let reply_variants = read_list(&mut r, |r| r.read_str(64, "reply_variant"), "replies")?;
        let parts = read_list(
            &mut r,
            |r| {
                Ok(PartEntry {
                    name: r.read_str(64, "part.name")?,
                    machine: r.read_str(64, "part.machine")?,
                    type_args: read_list(r, |r| decode_type(r, 0), "part.type_args")?,
                    strength: Strength::from_u8(r.read_u8("part.strength")?)
                        .ok_or(WireError::BadHeader("part.strength"))?,
                    allowed_effects: read_list(
                        r,
                        |r| r.read_str(64, "part.eff"),
                        "part.allowed_effects",
                    )?,
                })
            },
            "parts",
        )?;
        let states = read_list(
            &mut r,
            |r| {
                let name = r.read_str(64, "state.name")?;
                let ty = decode_type(r, 0)?;
                let flags = r.read_u8("state.flags")?;
                if (flags & !0x03) != 0 {
                    return Err(WireError::BadHeader("state.flags reserved bits"));
                }
                let cap = match r.read_u8("state.cap.tag")? {
                    0 => None,
                    1 => Some(r.read_u64("state.cap")?),
                    _ => return Err(WireError::BadHeader("state.cap opt tag")),
                };
                let evict = EvictPolicy::from_u8(r.read_u8("state.evict")?)
                    .ok_or(WireError::BadHeader("state.evict"))?;
                let init = decode_expr(r, 0)?;
                Ok(StateEntry {
                    name,
                    ty,
                    secret: (flags & 1) != 0,
                    durable: (flags & 2) != 0,
                    cap,
                    evict,
                    init,
                })
            },
            "states",
        )?;
        let buffers = read_list(
            &mut r,
            |r| {
                let name = r.read_str(64, "buf.name")?;
                let elem = r.read_u8("buf.elem")?;
                if elem > 2 {
                    return Err(WireError::BadHeader("buf.elem"));
                }
                let elem_count = r.read_u64("buf.elem_count")?;
                let size_bytes = r.read_u64("buf.size_bytes")?;
                let min_wasm_pages = r.read_u32("buf.min_wasm_pages")?;
                Ok(BufferEntry {
                    name,
                    elem,
                    elem_count,
                    size_bytes,
                    min_wasm_pages,
                })
            },
            "buffers",
        )?;
        let effects = read_list(
            &mut r,
            |r| {
                Ok(EffectEntry {
                    name: r.read_str(64, "eff.name")?,
                    params: read_list(r, decode_param, "eff.params")?,
                })
            },
            "effects",
        )?;
        let views = read_list(
            &mut r,
            |r| {
                Ok(ViewEntry {
                    name: r.read_str(64, "view.name")?,
                    params: read_list(r, decode_param, "view.params")?,
                    ret: decode_type(r, 0)?,
                    body: decode_expr(r, 0)?,
                })
            },
            "views",
        )?;
        let invariants = read_list(
            &mut r,
            |r| {
                Ok(InvEntry {
                    name: r.read_str(64, "inv.name")?,
                    expr: decode_expr(r, 0)?,
                })
            },
            "invariants",
        )?;
        let contracts = read_list(
            &mut r,
            |r| {
                Ok(ContractEntry {
                    name: r.read_str(64, "contract.name")?,
                    clauses: read_list(r, |r| decode_expr(r, 0), "contract.clauses")?,
                })
            },
            "contracts",
        )?;
        let overrides = read_list(&mut r, decode_override, "overrides")?;
        let events = read_list(&mut r, decode_event, "events")?;
        let deploys = read_list(&mut r, decode_deploy, "deploys")?;

        let (scenarios, relaxations) = if r.remaining() > 0 {
            if r.read_exact(4, "S5X1 magic")? != b"S5X1" {
                return Err(WireError::BadMagic("MIR2 S5X1 extension"));
            }
            let sc = read_list(&mut r, decode_scenario, "scenarios")?;
            let rx = read_list(&mut r, decode_relaxation, "relaxations")?;
            (sc, rx)
        } else {
            (Vec::new(), Vec::new())
        };
        r.expect_eof()?;

        Ok(Self {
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
        })
    }
}

// ============================================================================
// PDF2: ProjectDefaults (Lock 2 §1.4)
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProjectDefaults {
    pub name: String,
    pub extras: Vec<UsePin>,
}

impl ProjectDefaults {
    pub fn encode(&self) -> Vec<u8> {
        let mut w = BinWriter::with_capacity(256);
        write_v2_header(&mut w, MAGIC_PDF2);
        w.write_str(&self.name);
        write_list(&mut w, &self.extras, encode_use_pin);
        w.into_bytes()
    }

    pub fn digest(&self) -> Digest128 {
        hv2_defaults(&self.encode())
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, WireError> {
        let mut r = BinReader::new(bytes);
        check_v2_header(&mut r, MAGIC_PDF2, "PDF2")?;
        let name = r.read_str(64, "pdf2.name")?;
        let extras = read_list(&mut r, decode_use_pin, "pdf2.extras")?;
        r.expect_eof()?;
        Ok(Self { name, extras })
    }
}

// ============================================================================
// Binary Helpers for MIR2/PDF2
// ============================================================================

fn write_list<T, F: Fn(&mut BinWriter, &T)>(w: &mut BinWriter, items: &[T], f: F) {
    w.write_u32(items.len() as u32);
    for item in items {
        f(w, item);
    }
}

fn read_list<T, F: Fn(&mut BinReader<'_>) -> Result<T, WireError>>(
    r: &mut BinReader<'_>,
    f: F,
    ctx: &'static str,
) -> Result<Vec<T>, WireError> {
    let count = r.read_u32(ctx)? as usize;
    if count > 65_536 {
        return Err(WireError::LimitExceeded(ctx));
    }
    let mut out = Vec::with_capacity(count.min(256));
    for _ in 0..count {
        out.push(f(r)?);
    }
    Ok(out)
}

fn encode_use_pin(w: &mut BinWriter, u: &UsePin) {
    w.write_str(&u.alias);
    w.write_str(&u.domain);
    w.write_str(&u.name);
    w.write_u32(u.const_ext);
    w.write_digest128(&u.def_hash);
    write_list(w, &u.sanity_thms, |w, d| w.write_digest128(d));
}

fn decode_use_pin(r: &mut BinReader<'_>) -> Result<UsePin, WireError> {
    Ok(UsePin {
        alias: r.read_str(64, "use.alias")?,
        domain: r.read_str(64, "use.domain")?,
        name: r.read_str(64, "use.name")?,
        const_ext: r.read_u32("use.const_ext")?,
        def_hash: r.read_digest128("use.def_hash")?,
        sanity_thms: read_list(r, |r| r.read_digest128("use.sanity"), "use.sanity_thms")?,
    })
}

fn encode_param(w: &mut BinWriter, p: &Param) {
    w.write_str(&p.name);
    encode_type(w, &p.ty);
    w.write_u8(u8::from(p.is_secret));
}

fn decode_param(r: &mut BinReader<'_>) -> Result<Param, WireError> {
    let name = r.read_str(64, "param.name")?;
    let ty = decode_type(r, 0)?;
    let sec = r.read_u8("param.is_secret")?;
    if sec > 1 {
        return Err(WireError::BadHeader("param.is_secret"));
    }
    Ok(Param {
        name,
        ty,
        is_secret: sec == 1,
    })
}

fn encode_type(w: &mut BinWriter, ty: &MirType) {
    match ty {
        MirType::Bool => w.write_u8(0x00),
        MirType::U32 => w.write_u8(0x01),
        MirType::U64 => w.write_u8(0x02),
        MirType::Q16 => w.write_u8(0x03),
        MirType::Bytes => w.write_u8(0x04),
        MirType::Unit => w.write_u8(0x05),
        MirType::Range { lo, hi } => {
            w.write_u8(0x06);
            w.write_i64(*lo);
            w.write_i64(*hi);
        }
        MirType::Set(t) => {
            w.write_u8(0x07);
            encode_type(w, t);
        }
        MirType::Map(k, v) => {
            w.write_u8(0x08);
            encode_type(w, k);
            encode_type(w, v);
        }
        MirType::Queue(t) => {
            w.write_u8(0x09);
            encode_type(w, t);
        }
        MirType::Log(t) => {
            w.write_u8(0x0A);
            encode_type(w, t);
        }
        MirType::List(t) => {
            w.write_u8(0x0B);
            encode_type(w, t);
        }
        MirType::Option(t) => {
            w.write_u8(0x0C);
            encode_type(w, t);
        }
        MirType::History(t) => {
            w.write_u8(0x0D);
            encode_type(w, t);
        }
        MirType::Enum { name, variants } => {
            w.write_u8(0x0E);
            w.write_str(name);
            write_list(w, variants, |w, s| w.write_str(s));
        }
        MirType::Record { name, fields } => {
            w.write_u8(0x0F);
            w.write_str(name);
            write_list(w, fields, |w, (k, t)| {
                w.write_str(k);
                encode_type(w, t);
            });
        }
        MirType::Opaque(n) => {
            w.write_u8(0x10);
            w.write_str(n);
        }
    }
}

fn decode_type(r: &mut BinReader<'_>, depth: usize) -> Result<MirType, WireError> {
    if depth > MAX_EXPR_DEPTH {
        return Err(WireError::LimitExceeded("MirType depth"));
    }
    match r.read_u8("MirType tag")? {
        0x00 => Ok(MirType::Bool),
        0x01 => Ok(MirType::U32),
        0x02 => Ok(MirType::U64),
        0x03 => Ok(MirType::Q16),
        0x04 => Ok(MirType::Bytes),
        0x05 => Ok(MirType::Unit),
        0x06 => {
            let lo = r.read_i64("Range.lo")?;
            let hi = r.read_i64("Range.hi")?;
            if lo > hi {
                return Err(WireError::BadHeader("Range lo > hi"));
            }
            Ok(MirType::Range { lo, hi })
        }
        0x07 => Ok(MirType::Set(Box::new(decode_type(r, depth + 1)?))),
        0x08 => Ok(MirType::Map(
            Box::new(decode_type(r, depth + 1)?),
            Box::new(decode_type(r, depth + 1)?),
        )),
        0x09 => Ok(MirType::Queue(Box::new(decode_type(r, depth + 1)?))),
        0x0A => Ok(MirType::Log(Box::new(decode_type(r, depth + 1)?))),
        0x0B => Ok(MirType::List(Box::new(decode_type(r, depth + 1)?))),
        0x0C => Ok(MirType::Option(Box::new(decode_type(r, depth + 1)?))),
        0x0D => Ok(MirType::History(Box::new(decode_type(r, depth + 1)?))),
        0x0E => Ok(MirType::Enum {
            name: r.read_str(64, "Enum.name")?,
            variants: read_list(r, |r| r.read_str(64, "Enum.var"), "Enum.variants")?,
        }),
        0x0F => Ok(MirType::Record {
            name: r.read_str(64, "Record.name")?,
            fields: read_list(
                r,
                |r| Ok((r.read_str(64, "Record.field")?, decode_type(r, depth + 1)?)),
                "Record.fields",
            )?,
        }),
        0x10 => Ok(MirType::Opaque(r.read_str(64, "Opaque.name")?)),
        _ => Err(WireError::BadHeader("unknown MirType tag")),
    }
}

fn encode_expr(w: &mut BinWriter, e: &MirExpr) {
    match &e.kind {
        MirExprKind::BoolLit(b) => {
            w.write_u8(0x00);
            w.write_u8(u8::from(*b));
        }
        MirExprKind::IntLit(v) => {
            w.write_u8(0x01);
            w.write_i64(*v);
        }
        MirExprKind::EmptySet => w.write_u8(0x02),
        MirExprKind::EmptyMap => w.write_u8(0x03),
        MirExprKind::DomainAll => w.write_u8(0x04),
        MirExprKind::SetLit(xs) => {
            w.write_u8(0x05);
            write_list(w, xs, encode_expr);
        }
        MirExprKind::RecordLit(fs) => {
            w.write_u8(0x06);
            write_list(w, fs, |w, (k, v)| {
                w.write_str(k);
                encode_expr(w, v);
            });
        }
        MirExprKind::SetComp {
            elem,
            binders,
            src,
            filter,
        } => {
            w.write_u8(0x07);
            encode_expr(w, elem);
            write_list(w, binders, |w, (k, t)| {
                w.write_str(k);
                encode_type(w, t);
            });
            encode_expr(w, src);
            match filter {
                None => w.write_u8(0),
                Some(f) => {
                    w.write_u8(1);
                    encode_expr(w, f);
                }
            }
        }
        MirExprKind::StateVar(s) => {
            w.write_u8(0x08);
            w.write_str(s);
        }
        MirExprKind::ParamVar(s) => {
            w.write_u8(0x09);
            w.write_str(s);
        }
        MirExprKind::LocalVar(s) => {
            w.write_u8(0x0A);
            w.write_str(s);
        }
        MirExprKind::ViewCall(name, args) => {
            w.write_u8(0x0B);
            w.write_str(name);
            write_list(w, args, encode_expr);
        }
        MirExprKind::PartViewCall(p, v, args) => {
            w.write_u8(0x0C);
            w.write_str(p);
            w.write_str(v);
            write_list(w, args, encode_expr);
        }
        MirExprKind::ReplyVariant(s) => {
            w.write_u8(0x0D);
            w.write_str(s);
        }
        MirExprKind::FieldAccess(base, field) => {
            w.write_u8(0x0E);
            encode_expr(w, base);
            w.write_str(field);
        }
        MirExprKind::MapGet(m, k) => {
            w.write_u8(0x0F);
            encode_expr(w, m);
            encode_expr(w, k);
        }
        MirExprKind::MapWithout(m, k) => {
            w.write_u8(0x10);
            encode_expr(w, m);
            encode_expr(w, k);
        }
        MirExprKind::BuiltinCall(id, args) => {
            w.write_u8(0x11);
            w.write_u8(*id);
            write_list(w, args, encode_expr);
        }
        MirExprKind::PinnedMathCall(alias, args) => {
            w.write_u8(0x12);
            w.write_str(alias);
            write_list(w, args, encode_expr);
        }
        MirExprKind::Unary { op, expr } => {
            w.write_u8(0x13);
            w.write_u8(*op as u8);
            encode_expr(w, expr);
        }
        MirExprKind::Binary { op, lhs, rhs } => {
            w.write_u8(0x14);
            w.write_u8(*op as u8);
            encode_expr(w, lhs);
            encode_expr(w, rhs);
        }
        MirExprKind::If {
            cond,
            then_br,
            else_br,
        } => {
            w.write_u8(0x15);
            encode_expr(w, cond);
            encode_expr(w, then_br);
            encode_expr(w, else_br);
        }
        MirExprKind::PartStateRef(p, f) => {
            w.write_u8(0x16);
            w.write_str(p);
            w.write_str(f);
        }
        MirExprKind::BytesLit(b) => {
            w.write_u8(0x17);
            w.write_bytes(b);
        }
        MirExprKind::EmptySeq => w.write_u8(0x18),
    }
    encode_type(w, &e.ty);
}

fn decode_expr(r: &mut BinReader<'_>, depth: usize) -> Result<MirExpr, WireError> {
    if depth > MAX_EXPR_DEPTH {
        return Err(WireError::LimitExceeded("MirExpr depth > 256"));
    }
    let tag = r.read_u8("MirExpr tag")?;
    let kind = match tag {
        0x00 => {
            let b = r.read_u8("BoolLit")?;
            if b > 1 {
                return Err(WireError::BadHeader("BoolLit > 1"));
            }
            MirExprKind::BoolLit(b == 1)
        }
        0x01 => MirExprKind::IntLit(r.read_i64("IntLit")?),
        0x02 => MirExprKind::EmptySet,
        0x03 => MirExprKind::EmptyMap,
        0x04 => MirExprKind::DomainAll,
        0x05 => MirExprKind::SetLit(read_list(r, |r| decode_expr(r, depth + 1), "SetLit")?),
        0x06 => MirExprKind::RecordLit(read_list(
            r,
            |r| Ok((r.read_str(64, "RecLit.k")?, decode_expr(r, depth + 1)?)),
            "RecordLit",
        )?),
        0x07 => {
            let elem = Box::new(decode_expr(r, depth + 1)?);
            let binders = read_list(
                r,
                |r| Ok((r.read_str(64, "SetComp.b")?, decode_type(r, depth + 1)?)),
                "SetComp.binders",
            )?;
            let src = Box::new(decode_expr(r, depth + 1)?);
            let filter = match r.read_u8("SetComp.filter.tag")? {
                0 => None,
                1 => Some(Box::new(decode_expr(r, depth + 1)?)),
                _ => return Err(WireError::BadHeader("SetComp.filter.tag")),
            };
            MirExprKind::SetComp {
                elem,
                binders,
                src,
                filter,
            }
        }
        0x08 => MirExprKind::StateVar(r.read_str(64, "StateVar")?),
        0x09 => MirExprKind::ParamVar(r.read_str(64, "ParamVar")?),
        0x0A => MirExprKind::LocalVar(r.read_str(64, "LocalVar")?),
        0x0B => MirExprKind::ViewCall(
            r.read_str(64, "ViewCall.name")?,
            read_list(r, |r| decode_expr(r, depth + 1), "ViewCall.args")?,
        ),
        0x0C => MirExprKind::PartViewCall(
            r.read_str(64, "PartView.part")?,
            r.read_str(64, "PartView.view")?,
            read_list(r, |r| decode_expr(r, depth + 1), "PartView.args")?,
        ),
        0x0D => MirExprKind::ReplyVariant(r.read_str(64, "ReplyVariant")?),
        0x0E => MirExprKind::FieldAccess(
            Box::new(decode_expr(r, depth + 1)?),
            r.read_str(64, "FieldAccess.field")?,
        ),
        0x0F => MirExprKind::MapGet(
            Box::new(decode_expr(r, depth + 1)?),
            Box::new(decode_expr(r, depth + 1)?),
        ),
        0x10 => MirExprKind::MapWithout(
            Box::new(decode_expr(r, depth + 1)?),
            Box::new(decode_expr(r, depth + 1)?),
        ),
        0x11 => {
            let id = r.read_u8("BuiltinCall.id")?;
            if id > 5 {
                return Err(WireError::BadHeader("unknown BuiltinCall id"));
            }
            MirExprKind::BuiltinCall(
                id,
                read_list(r, |r| decode_expr(r, depth + 1), "BuiltinCall.args")?,
            )
        }
        0x12 => MirExprKind::PinnedMathCall(
            r.read_str(64, "PinnedMath.alias")?,
            read_list(r, |r| decode_expr(r, depth + 1), "PinnedMath.args")?,
        ),
        0x13 => {
            let op = MirUnaryOp::from_u8(r.read_u8("Unary.op")?)
                .ok_or(WireError::BadHeader("Unary.op"))?;
            MirExprKind::Unary {
                op,
                expr: Box::new(decode_expr(r, depth + 1)?),
            }
        }
        0x14 => {
            let op = MirBinaryOp::from_u8(r.read_u8("Binary.op")?)
                .ok_or(WireError::BadHeader("Binary.op"))?;
            MirExprKind::Binary {
                op,
                lhs: Box::new(decode_expr(r, depth + 1)?),
                rhs: Box::new(decode_expr(r, depth + 1)?),
            }
        }
        0x15 => MirExprKind::If {
            cond: Box::new(decode_expr(r, depth + 1)?),
            then_br: Box::new(decode_expr(r, depth + 1)?),
            else_br: Box::new(decode_expr(r, depth + 1)?),
        },
        0x16 => MirExprKind::PartStateRef(
            r.read_str(64, "PartStateRef.part")?,
            r.read_str(64, "PartStateRef.field")?,
        ),
        0x17 => MirExprKind::BytesLit(r.read_bytes(1024 * 1024, "BytesLit")?),
        0x18 => MirExprKind::EmptySeq,
        _ => return Err(WireError::BadHeader("unknown MirExpr tag")),
    };
    let ty = decode_type(r, depth + 1)?;
    Ok(MirExpr { kind, ty })
}

fn encode_override(w: &mut BinWriter, o: &OverrideEntry) {
    w.write_u8(o.law_id);
    w.write_u8(o.spec.tag());
    match &o.spec {
        OverrideSpec::WrappingMod { bits } => w.write_u32(*bits),
        OverrideSpec::AbsErr {
            impl_e,
            exact_e,
            bound,
        } => {
            encode_expr(w, impl_e);
            encode_expr(w, exact_e);
            w.write_u64(*bound);
        }
        OverrideSpec::RelErr {
            impl_e,
            exact_e,
            num,
            den,
        } => {
            encode_expr(w, impl_e);
            encode_expr(w, exact_e);
            w.write_u64(*num);
            w.write_u64(*den);
        }
        OverrideSpec::DurableBeforeReply { max_batch_ticks } => w.write_u32(*max_batch_ticks),
        OverrideSpec::DirtyRect { pixel_tolerance } => w.write_u32(*pixel_tolerance),
        OverrideSpec::EphemeralCache
        | OverrideSpec::BrowserLocalOnly
        | OverrideSpec::SilentEviction => {}
        OverrideSpec::RedactedExport { alias } => w.write_str(alias),
        OverrideSpec::TotalDiv { div_zero } => w.write_i64(*div_zero),
    }
    w.write_str(&o.reason);
}

fn decode_override(r: &mut BinReader<'_>) -> Result<OverrideEntry, WireError> {
    let law_id = r.read_u8("override.law_id")?;
    let spec_tag = r.read_u8("override.spec_tag")?;
    let spec = match spec_tag {
        0x01 => OverrideSpec::WrappingMod {
            bits: r.read_u32("override.bits")?,
        },
        0x02 => OverrideSpec::AbsErr {
            impl_e: decode_expr(r, 0)?,
            exact_e: decode_expr(r, 0)?,
            bound: r.read_u64("override.bound")?,
        },
        0x03 => OverrideSpec::RelErr {
            impl_e: decode_expr(r, 0)?,
            exact_e: decode_expr(r, 0)?,
            num: r.read_u64("override.num")?,
            den: r.read_u64("override.den")?,
        },
        0x04 => OverrideSpec::DurableBeforeReply {
            max_batch_ticks: r.read_u32("override.ticks")?,
        },
        0x05 => OverrideSpec::DirtyRect {
            pixel_tolerance: r.read_u32("override.tol")?,
        },
        0x06 => OverrideSpec::EphemeralCache,
        0x07 => OverrideSpec::BrowserLocalOnly,
        0x08 => OverrideSpec::SilentEviction,
        0x09 => OverrideSpec::RedactedExport {
            alias: r.read_str(64, "override.alias")?,
        },
        0x0A => OverrideSpec::TotalDiv {
            div_zero: r.read_i64("override.div_zero")?,
        },
        _ => return Err(WireError::BadHeader("unknown override spec_tag")),
    };
    let reason = r.read_str(256, "override.reason")?;
    Ok(OverrideEntry {
        law_id,
        spec,
        reason,
    })
}

fn encode_event(w: &mut BinWriter, ev: &EventEntry) {
    w.write_str(&ev.name);
    match &ev.auth {
        EventAuth::Internal => w.write_u8(0),
        EventAuth::Public => w.write_u8(1),
        EventAuth::Guarded { pred, fail_reply } => {
            w.write_u8(2);
            encode_expr(w, pred);
            w.write_str(fail_reply);
        }
    }
    w.write_u64(ev.fuel_bound);
    w.write_u64(ev.alloc_bound);
    write_list(w, &ev.params, encode_param);
    write_list(w, &ev.choices, |w, ch| {
        w.write_str(&ch.var);
        encode_type(w, &ch.ty);
        match &ch.domain {
            ChoiceDomain::SetExpr(e) => {
                w.write_u8(0);
                encode_expr(w, e);
            }
            ChoiceDomain::FiniteType(t) => {
                w.write_u8(1);
                encode_type(w, t);
            }
        }
        match &ch.filter {
            None => w.write_u8(0),
            Some(f) => {
                w.write_u8(1);
                encode_expr(w, f);
            }
        }
    });
    write_list(w, &ev.guards, |w, g| {
        encode_expr(w, &g.cond);
        encode_expr(w, &g.fail_reply);
    });
    write_list(w, &ev.part_calls, |w, pc| {
        w.write_str(&pc.part);
        w.write_str(&pc.event);
        write_list(w, &pc.args, encode_expr);
    });
    write_list(w, &ev.transitions, |w, t| {
        w.write_str(&t.field);
        match &t.kind {
            TransitionKind::Assign(e) => {
                w.write_u8(0);
                encode_expr(w, e);
            }
            TransitionKind::MapPut { key, val } => {
                w.write_u8(1);
                encode_expr(w, key);
                encode_expr(w, val);
            }
            TransitionKind::PartFieldAssign { part, pfield, val } => {
                w.write_u8(2);
                w.write_str(part);
                w.write_str(pfield);
                encode_expr(w, val);
            }
        }
    });
    write_list(w, &ev.emits, |w, em| {
        w.write_str(&em.effect);
        write_list(w, &em.args, encode_expr);
    });
    encode_expr(w, &ev.reply);
}

fn decode_event(r: &mut BinReader<'_>) -> Result<EventEntry, WireError> {
    let name = r.read_str(64, "event.name")?;
    let auth = match r.read_u8("event.auth")? {
        0 => EventAuth::Internal,
        1 => EventAuth::Public,
        2 => EventAuth::Guarded {
            pred: decode_expr(r, 0)?,
            fail_reply: r.read_str(64, "event.auth.fail_reply")?,
        },
        _ => return Err(WireError::BadHeader("event.auth")),
    };
    let fuel_bound = r.read_u64("event.fuel_bound")?;
    let alloc_bound = r.read_u64("event.alloc_bound")?;
    let params = read_list(r, decode_param, "event.params")?;
    let choices = read_list(
        r,
        |r| {
            let var = r.read_str(64, "choice.var")?;
            let ty = decode_type(r, 0)?;
            let domain = match r.read_u8("choice.dom")? {
                0 => ChoiceDomain::SetExpr(decode_expr(r, 0)?),
                1 => ChoiceDomain::FiniteType(decode_type(r, 0)?),
                _ => return Err(WireError::BadHeader("choice.dom")),
            };
            let filter = match r.read_u8("choice.filter.tag")? {
                0 => None,
                1 => Some(decode_expr(r, 0)?),
                _ => return Err(WireError::BadHeader("choice.filter.tag")),
            };
            Ok(ChoiceEntry {
                var,
                ty,
                domain,
                filter,
            })
        },
        "event.choices",
    )?;
    let guards = read_list(
        r,
        |r| {
            Ok(GuardEntry {
                cond: decode_expr(r, 0)?,
                fail_reply: decode_expr(r, 0)?,
            })
        },
        "event.guards",
    )?;
    let part_calls = read_list(
        r,
        |r| {
            Ok(PartCallEntry {
                part: r.read_str(64, "pc.part")?,
                event: r.read_str(64, "pc.event")?,
                args: read_list(r, |r| decode_expr(r, 0), "pc.args")?,
            })
        },
        "event.part_calls",
    )?;
    let transitions = read_list(
        r,
        |r| {
            let field = r.read_str(64, "tr.field")?;
            let kind = match r.read_u8("tr.kind")? {
                0 => TransitionKind::Assign(decode_expr(r, 0)?),
                1 => TransitionKind::MapPut {
                    key: decode_expr(r, 0)?,
                    val: decode_expr(r, 0)?,
                },
                2 => TransitionKind::PartFieldAssign {
                    part: r.read_str(64, "tr.part")?,
                    pfield: r.read_str(64, "tr.pfield")?,
                    val: decode_expr(r, 0)?,
                },
                _ => return Err(WireError::BadHeader("tr.kind")),
            };
            Ok(TransitionEntry { field, kind })
        },
        "event.transitions",
    )?;
    let emits = read_list(
        r,
        |r| {
            Ok(EmitEntry {
                effect: r.read_str(64, "emit.effect")?,
                args: read_list(r, |r| decode_expr(r, 0), "emit.args")?,
            })
        },
        "event.emits",
    )?;
    let reply = decode_expr(r, 0)?;
    Ok(EventEntry {
        name,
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
    })
}

fn encode_deploy(w: &mut BinWriter, d: &DeployEntry) {
    w.write_str(&d.target);
    write_list(w, &d.limits, |w, l| {
        w.write_str(&l.metric);
        w.write_u8(l.op);
        w.write_u64(l.normalized_value);
    });
    match &d.objective {
        None => w.write_u8(0),
        Some(o) => {
            w.write_u8(1);
            w.write_u8(o.dir);
            w.write_str(&o.metric);
            w.write_str(&o.workload);
            match o.budget_fuel {
                None => w.write_u8(0),
                Some(bf) => {
                    w.write_u8(1);
                    w.write_u64(bf);
                }
            }
        }
    }
}

fn decode_deploy(r: &mut BinReader<'_>) -> Result<DeployEntry, WireError> {
    let target = r.read_str(64, "deploy.target")?;
    let limits = read_list(
        r,
        |r| {
            Ok(LimitEntry {
                metric: r.read_str(64, "limit.metric")?,
                op: r.read_u8("limit.op")?,
                normalized_value: r.read_u64("limit.val")?,
            })
        },
        "deploy.limits",
    )?;
    let objective = match r.read_u8("deploy.obj.tag")? {
        0 => None,
        1 => {
            let dir = r.read_u8("obj.dir")?;
            let metric = r.read_str(64, "obj.metric")?;
            let workload = r.read_str(64, "obj.workload")?;
            let budget_fuel = match r.read_u8("obj.budget.tag")? {
                0 => None,
                1 => Some(r.read_u64("obj.budget")?),
                _ => return Err(WireError::BadHeader("obj.budget.tag")),
            };
            Some(ObjectiveEntry {
                dir,
                metric,
                workload,
                budget_fuel,
            })
        }
        _ => return Err(WireError::BadHeader("deploy.obj.tag")),
    };
    Ok(DeployEntry {
        target,
        limits,
        objective,
    })
}

fn encode_scenario(w: &mut BinWriter, s: &MirScenario) {
    w.write_u8(s.kind as u8);
    w.write_str(&s.name);
    write_list(w, &s.steps, |w, st| {
        w.write_str(&st.event);
        write_list(w, &st.args, encode_expr);
    });
    encode_expr(w, &s.predicate);
}

fn decode_scenario(r: &mut BinReader<'_>) -> Result<MirScenario, WireError> {
    let kind = match r.read_u8("scenario.kind")? {
        0 => ScenarioKind::Witness,
        1 => ScenarioKind::Forbid,
        _ => return Err(WireError::BadHeader("scenario.kind")),
    };
    let name = r.read_str(64, "scenario.name")?;
    let steps = read_list(
        r,
        |r| {
            Ok(ScenarioStep {
                event: r.read_str(64, "step.event")?,
                args: read_list(r, |r| decode_expr(r, 0), "step.args")?,
            })
        },
        "scenario.steps",
    )?;
    let predicate = decode_expr(r, 0)?;
    Ok(MirScenario {
        kind,
        name,
        steps,
        predicate,
    })
}

fn encode_relaxation(w: &mut BinWriter, rx: &MirRelaxation) {
    match rx {
        MirRelaxation::Choose { event, reason } => {
            w.write_u8(0);
            w.write_str(event);
            w.write_str(reason);
        }
        MirRelaxation::Approx { event, reason } => {
            w.write_u8(1);
            w.write_str(event);
            w.write_str(reason);
        }
        MirRelaxation::Terminal {
            name,
            predicate,
            reason,
        } => {
            w.write_u8(2);
            w.write_str(name);
            encode_expr(w, predicate);
            w.write_str(reason);
        }
        MirRelaxation::AllowBehavior {
            behavior_id,
            reason,
        } => {
            w.write_u8(3);
            w.write_str(behavior_id);
            w.write_str(reason);
        }
    }
}

fn decode_relaxation(r: &mut BinReader<'_>) -> Result<MirRelaxation, WireError> {
    match r.read_u8("relaxation.tag")? {
        0 => Ok(MirRelaxation::Choose {
            event: r.read_str(64, "choose.event")?,
            reason: r.read_str(256, "choose.reason")?,
        }),
        1 => Ok(MirRelaxation::Approx {
            event: r.read_str(64, "approx.event")?,
            reason: r.read_str(256, "approx.reason")?,
        }),
        2 => Ok(MirRelaxation::Terminal {
            name: r.read_str(64, "terminal.name")?,
            predicate: decode_expr(r, 0)?,
            reason: r.read_str(256, "terminal.reason")?,
        }),
        3 => Ok(MirRelaxation::AllowBehavior {
            behavior_id: r.read_str(128, "allow.id")?,
            reason: r.read_str(256, "allow.reason")?,
        }),
        _ => Err(WireError::BadHeader("relaxation.tag")),
    }
}

// ============================================================================
// Deterministic MIR2 Value & Step Evaluator
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum MirVal {
    Bool(bool),
    Int(i64),
    Bytes(Vec<u8>),
    Unit,
    Reply(String),
    Set(BTreeSet<MirVal>),
    Map(BTreeMap<MirVal, MirVal>),
    Seq(Vec<MirVal>),
    Record(BTreeMap<String, MirVal>),
}

impl MirVal {
    pub fn display_compact(&self) -> String {
        match self {
            Self::Bool(b) => b.to_string(),
            Self::Int(i) => i.to_string(),
            Self::Bytes(b) => format!("bytes({})", b.len()),
            Self::Unit => "()".to_string(),
            Self::Reply(r) => format!("#{r}"),
            Self::Set(s) => format!("{{{}}}", s.len()),
            Self::Map(m) => format!("map({})", m.len()),
            Self::Seq(v) => format!("[{}]", v.len()),
            Self::Record(r) => format!("rec({})", r.len()),
        }
    }
}

pub type MirState = BTreeMap<String, MirVal>;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EvalError {
    Overflow(String),
    DivByZero,
    OutOfBounds(String),
    CapExceeded(String),
    TypeError(String),
    MissingVar(String),
    FuelExhausted,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StepOutcome {
    pub accepted: bool,
    pub next_state: MirState,
    pub reply: MirVal,
    pub effects: Vec<(String, Vec<MirVal>)>,
    pub fuel_used: u64,
}

pub fn init_state(m: &MirMachine) -> Result<MirState, EvalError> {
    let mut st = BTreeMap::new();
    let empty = BTreeMap::new();
    let mut fuel = 100_000u64;
    for s in &m.states {
        let v = eval_expr(m, &st, &empty, &empty, &s.init, &mut fuel)?;
        st.insert(s.name.clone(), v);
    }
    Ok(st)
}

pub fn eval_invariants(m: &MirMachine, st: &MirState) -> Result<Option<String>, EvalError> {
    let empty = BTreeMap::new();
    let mut fuel = 100_000u64;
    for inv in &m.invariants {
        match eval_expr(m, st, &empty, &empty, &inv.expr, &mut fuel)? {
            MirVal::Bool(true) => {}
            MirVal::Bool(false) => return Ok(Some(inv.name.clone())),
            _ => return Err(EvalError::TypeError("invariant not bool".into())),
        }
    }
    for c in &m.contracts {
        for (idx, cl) in c.clauses.iter().enumerate() {
            match eval_expr(m, st, &empty, &empty, cl, &mut fuel)? {
                MirVal::Bool(true) => {}
                MirVal::Bool(false) => return Ok(Some(format!("{}[{}]", c.name, idx))),
                _ => return Err(EvalError::TypeError("contract clause not bool".into())),
            }
        }
    }
    Ok(None)
}

pub fn eval_expr(
    m: &MirMachine,
    state: &MirState,
    params: &BTreeMap<String, MirVal>,
    locals: &BTreeMap<String, MirVal>,
    expr: &MirExpr,
    fuel: &mut u64,
) -> Result<MirVal, EvalError> {
    if *fuel == 0 {
        return Err(EvalError::FuelExhausted);
    }
    *fuel -= 1;

    match &expr.kind {
        MirExprKind::BoolLit(b) => Ok(MirVal::Bool(*b)),
        MirExprKind::IntLit(i) => Ok(MirVal::Int(*i)),
        MirExprKind::EmptySet => Ok(MirVal::Set(BTreeSet::new())),
        MirExprKind::EmptyMap => Ok(MirVal::Map(BTreeMap::new())),
        MirExprKind::EmptySeq => Ok(MirVal::Seq(Vec::new())),
        MirExprKind::BytesLit(b) => Ok(MirVal::Bytes(b.clone())),
        MirExprKind::DomainAll => {
            let mut out = BTreeSet::new();
            if let MirType::Set(inner) = &expr.ty {
                for v in finite_domain_values(inner, 64) {
                    out.insert(v);
                }
            }
            Ok(MirVal::Set(out))
        }
        MirExprKind::SetLit(xs) => {
            let mut out = BTreeSet::new();
            for x in xs {
                out.insert(eval_expr(m, state, params, locals, x, fuel)?);
            }
            Ok(MirVal::Set(out))
        }
        MirExprKind::RecordLit(fs) => {
            let mut out = BTreeMap::new();
            for (k, v) in fs {
                out.insert(k.clone(), eval_expr(m, state, params, locals, v, fuel)?);
            }
            Ok(MirVal::Record(out))
        }
        MirExprKind::SetComp {
            elem,
            binders,
            src,
            filter,
        } => {
            let sv = eval_expr(m, state, params, locals, src, fuel)?;
            let mut out = BTreeSet::new();
            if let MirVal::Set(items) = sv {
                if let Some((bname, _)) = binders.first() {
                    for item in items {
                        let mut loc2 = locals.clone();
                        loc2.insert(bname.clone(), item);
                        let keep = match filter {
                            None => true,
                            Some(f) => matches!(
                                eval_expr(m, state, params, &loc2, f, fuel)?,
                                MirVal::Bool(true)
                            ),
                        };
                        if keep {
                            out.insert(eval_expr(m, state, params, &loc2, elem, fuel)?);
                        }
                    }
                }
            }
            Ok(MirVal::Set(out))
        }
        MirExprKind::StateVar(k) => state
            .get(k)
            .cloned()
            .ok_or_else(|| EvalError::MissingVar(k.clone())),
        MirExprKind::ParamVar(k) => params
            .get(k)
            .cloned()
            .ok_or_else(|| EvalError::MissingVar(k.clone())),
        MirExprKind::LocalVar(k) => locals
            .get(k)
            .cloned()
            .ok_or_else(|| EvalError::MissingVar(k.clone())),
        MirExprKind::ReplyVariant(v) => Ok(MirVal::Reply(v.clone())),
        MirExprKind::ViewCall(name, args) => {
            let view = m
                .views
                .iter()
                .find(|v| v.name == *name)
                .ok_or_else(|| EvalError::MissingVar(name.clone()))?;
            let mut vp = BTreeMap::new();
            for (p, a) in view.params.iter().zip(args.iter()) {
                vp.insert(p.name.clone(), eval_expr(m, state, params, locals, a, fuel)?);
            }
            eval_expr(m, state, &vp, &BTreeMap::new(), &view.body, fuel)
        }
        MirExprKind::PartViewCall(_, _, _) | MirExprKind::PartStateRef(_, _) => Ok(MirVal::Unit),
        MirExprKind::FieldAccess(base, field) => {
            match eval_expr(m, state, params, locals, base, fuel)? {
                MirVal::Record(map) => map
                    .get(field)
                    .cloned()
                    .ok_or_else(|| EvalError::OutOfBounds(field.clone())),
                _ => Err(EvalError::TypeError("FieldAccess on non-record".into())),
            }
        }
        MirExprKind::MapGet(map_e, key_e) => {
            let mv = eval_expr(m, state, params, locals, map_e, fuel)?;
            let kv = eval_expr(m, state, params, locals, key_e, fuel)?;
            match mv {
                MirVal::Map(map) => map
                    .get(&kv)
                    .cloned()
                    .ok_or_else(|| EvalError::OutOfBounds(kv.display_compact())),
                _ => Err(EvalError::TypeError("MapGet on non-map".into())),
            }
        }
        MirExprKind::MapWithout(map_e, key_e) => {
            let mv = eval_expr(m, state, params, locals, map_e, fuel)?;
            let kv = eval_expr(m, state, params, locals, key_e, fuel)?;
            match mv {
                MirVal::Map(mut map) => {
                    map.remove(&kv);
                    Ok(MirVal::Map(map))
                }
                _ => Err(EvalError::TypeError("MapWithout on non-map".into())),
            }
        }
        MirExprKind::BuiltinCall(id, args) => {
            let mut vals = Vec::with_capacity(args.len());
            for a in args {
                vals.push(eval_expr(m, state, params, locals, a, fuel)?);
            }
            match (*id, vals.as_slice()) {
                (0, [MirVal::Int(x)]) => x
                    .checked_abs()
                    .map(MirVal::Int)
                    .ok_or_else(|| EvalError::Overflow("abs overflow".into())),
                (1, [MirVal::Int(a), MirVal::Int(b)]) => Ok(MirVal::Int((*a).min(*b))),
                (2, [MirVal::Int(a), MirVal::Int(b)]) => Ok(MirVal::Int((*a).max(*b))),
                (3, [MirVal::Set(s)]) => Ok(MirVal::Int(s.len() as i64)),
                (3, [MirVal::Map(mp)]) => Ok(MirVal::Int(mp.len() as i64)),
                (3, [MirVal::Seq(sq)]) => Ok(MirVal::Int(sq.len() as i64)),
                (3, [MirVal::Bytes(b)]) => Ok(MirVal::Int(b.len() as i64)),
                (4, [MirVal::Map(mp)]) => Ok(MirVal::Set(mp.keys().cloned().collect())),
                (5, [MirVal::Set(s), x]) => Ok(MirVal::Bool(s.contains(x))),
                (5, [MirVal::Map(mp), k]) => Ok(MirVal::Bool(mp.contains_key(k))),
                _ => Err(EvalError::TypeError("invalid BuiltinCall".into())),
            }
        }
        MirExprKind::PinnedMathCall(_, args) => {
            let mut acc = 0i64;
            for a in args {
                if let MirVal::Int(v) = eval_expr(m, state, params, locals, a, fuel)? {
                    acc = acc.wrapping_add(v);
                }
            }
            Ok(MirVal::Int(acc))
        }
        MirExprKind::Unary { op, expr: inner } => {
            let v = eval_expr(m, state, params, locals, inner, fuel)?;
            match (op, v) {
                (MirUnaryOp::Not, MirVal::Bool(b)) => Ok(MirVal::Bool(!b)),
                (MirUnaryOp::Neg, MirVal::Int(x)) => x
                    .checked_neg()
                    .map(MirVal::Int)
                    .ok_or_else(|| EvalError::Overflow("neg overflow".into())),
                _ => Err(EvalError::TypeError("unary type mismatch".into())),
            }
        }
        MirExprKind::Binary { op, lhs, rhs } => {
            let lv = eval_expr(m, state, params, locals, lhs, fuel)?;
            let rv = eval_expr(m, state, params, locals, rhs, fuel)?;
            eval_binary(m, *op, lv, rv, &expr.ty)
        }
        MirExprKind::If {
            cond,
            then_br,
            else_br,
        } => match eval_expr(m, state, params, locals, cond, fuel)? {
            MirVal::Bool(true) => eval_expr(m, state, params, locals, then_br, fuel),
            MirVal::Bool(false) => eval_expr(m, state, params, locals, else_br, fuel),
            _ => Err(EvalError::TypeError("If cond not bool".into())),
        },
    }
}

fn eval_binary(
    m: &MirMachine,
    op: MirBinaryOp,
    lv: MirVal,
    rv: MirVal,
    res_ty: &MirType,
) -> Result<MirVal, EvalError> {
    let wrap_bits = m.has_override(SafeLaw::NoSilentWrap).and_then(|o| match o.spec {
        OverrideSpec::WrappingMod { bits } => Some(bits),
        _ => None,
    });
    let total_div = m.has_override(SafeLaw::InBounds).and_then(|o| match o.spec {
        OverrideSpec::TotalDiv { div_zero } => Some(div_zero),
        _ => None,
    });

    match (op, lv, rv) {
        (MirBinaryOp::Or, MirVal::Bool(a), MirVal::Bool(b)) => Ok(MirVal::Bool(a || b)),
        (MirBinaryOp::And, MirVal::Bool(a), MirVal::Bool(b)) => Ok(MirVal::Bool(a && b)),
        (MirBinaryOp::Eq, a, b) => Ok(MirVal::Bool(a == b)),
        (MirBinaryOp::Ne, a, b) => Ok(MirVal::Bool(a != b)),
        (MirBinaryOp::Lt, MirVal::Int(a), MirVal::Int(b)) => Ok(MirVal::Bool(a < b)),
        (MirBinaryOp::Le, MirVal::Int(a), MirVal::Int(b)) => Ok(MirVal::Bool(a <= b)),
        (MirBinaryOp::Gt, MirVal::Int(a), MirVal::Int(b)) => Ok(MirVal::Bool(a > b)),
        (MirBinaryOp::Ge, MirVal::Int(a), MirVal::Int(b)) => Ok(MirVal::Bool(a >= b)),
        (MirBinaryOp::Add, MirVal::Int(a), MirVal::Int(b)) => {
            if let Some(bits) = wrap_bits {
                let mask = if bits >= 64 { u64::MAX } else { (1u64 << bits) - 1 };
                Ok(MirVal::Int(((a as u64).wrapping_add(b as u64) & mask) as i64))
            } else {
                let r = a
                    .checked_add(b)
                    .ok_or_else(|| EvalError::Overflow("add".into()))?;
                check_int_range(r, res_ty)?;
                Ok(MirVal::Int(r))
            }
        }
        (MirBinaryOp::Sub, MirVal::Int(a), MirVal::Int(b)) => {
            if let Some(bits) = wrap_bits {
                let mask = if bits >= 64 { u64::MAX } else { (1u64 << bits) - 1 };
                Ok(MirVal::Int(((a as u64).wrapping_sub(b as u64) & mask) as i64))
            } else {
                let r = a
                    .checked_sub(b)
                    .ok_or_else(|| EvalError::Overflow("sub".into()))?;
                check_int_range(r, res_ty)?;
                Ok(MirVal::Int(r))
            }
        }
        (MirBinaryOp::Mul, MirVal::Int(a), MirVal::Int(b)) => {
            if let Some(bits) = wrap_bits {
                let mask = if bits >= 64 { u64::MAX } else { (1u64 << bits) - 1 };
                Ok(MirVal::Int(((a as u64).wrapping_mul(b as u64) & mask) as i64))
            } else {
                let r = a
                    .checked_mul(b)
                    .ok_or_else(|| EvalError::Overflow("mul".into()))?;
                check_int_range(r, res_ty)?;
                Ok(MirVal::Int(r))
            }
        }
        (MirBinaryOp::Div, MirVal::Int(a), MirVal::Int(b)) => {
            if b == 0 {
                if let Some(dz) = total_div {
                    Ok(MirVal::Int(dz))
                } else {
                    Err(EvalError::DivByZero)
                }
            } else {
                a.checked_div(b)
                    .map(MirVal::Int)
                    .ok_or_else(|| EvalError::Overflow("div".into()))
            }
        }
        (MirBinaryOp::Rem, MirVal::Int(a), MirVal::Int(b)) => {
            if b == 0 {
                if let Some(dz) = total_div {
                    Ok(MirVal::Int(dz))
                } else {
                    Err(EvalError::DivByZero)
                }
            } else {
                a.checked_rem(b)
                    .map(MirVal::Int)
                    .ok_or_else(|| EvalError::Overflow("rem".into()))
            }
        }
        (MirBinaryOp::SetUnion, MirVal::Set(mut a), MirVal::Set(b)) => {
            a.extend(b);
            Ok(MirVal::Set(a))
        }
        (MirBinaryOp::SetDiff, MirVal::Set(a), MirVal::Set(b)) => {
            Ok(MirVal::Set(a.difference(&b).cloned().collect()))
        }
        (MirBinaryOp::SetSubsetEq, MirVal::Set(a), MirVal::Set(b)) => {
            Ok(MirVal::Bool(a.is_subset(&b)))
        }
        (MirBinaryOp::SetIn, x, MirVal::Set(s)) => Ok(MirVal::Bool(s.contains(&x))),
        (MirBinaryOp::SetNotIn, x, MirVal::Set(s)) => Ok(MirVal::Bool(!s.contains(&x))),
        (MirBinaryOp::MapIn, k, MirVal::Map(mp)) => Ok(MirVal::Bool(mp.contains_key(&k))),
        (MirBinaryOp::MapNotIn, k, MirVal::Map(mp)) => Ok(MirVal::Bool(!mp.contains_key(&k))),
        _ => Err(EvalError::TypeError("binary op type mismatch".into())),
    }
}

fn check_int_range(v: i64, ty: &MirType) -> Result<(), EvalError> {
    match ty {
        MirType::U32 if !(0..=i64::from(u32::MAX)).contains(&v) => {
            Err(EvalError::Overflow("U32 range".into()))
        }
        MirType::Range { lo, hi } if v < *lo || v > *hi => {
            Err(EvalError::Overflow(format!("Range {lo}..{hi}")))
        }
        _ => Ok(()),
    }
}

pub fn finite_domain_values(ty: &MirType, cap: usize) -> Vec<MirVal> {
    match ty {
        MirType::Bool => vec![MirVal::Bool(false), MirVal::Bool(true)],
        MirType::Unit => vec![MirVal::Unit],
        MirType::Range { lo, hi } => {
            let mut out = Vec::new();
            let mut cur = *lo;
            while cur <= *hi && out.len() < cap {
                out.push(MirVal::Int(cur));
                if cur == i64::MAX {
                    break;
                }
                cur += 1;
            }
            out
        }
        MirType::Enum { variants, .. } => variants
            .iter()
            .take(cap)
            .map(|v| MirVal::Reply(v.clone()))
            .collect(),
        MirType::U32 => vec![
            MirVal::Int(0),
            MirVal::Int(1),
            MirVal::Int(2),
            MirVal::Int(i64::from(u32::MAX)),
        ],
        MirType::U64 => vec![
            MirVal::Int(0),
            MirVal::Int(1),
            MirVal::Int(-1),
            MirVal::Int(i64::MAX),
        ],
        MirType::Q16 => vec![MirVal::Int(0), MirVal::Int(1), MirVal::Int(-1)],
        MirType::Bytes => vec![MirVal::Bytes(Vec::new()), MirVal::Bytes(vec![0x41])],
        _ => vec![MirVal::Int(0)],
    }
}

/// Evaluate all legal nondeterministic outcomes of `event` given `(state, args)`.
/// Returns multiple outcomes iff `choices` admit >1 legal choice assignment.
pub fn eval_event_all_outcomes(
    m: &MirMachine,
    state: &MirState,
    ev: &EventEntry,
    args: &[MirVal],
    max_outcomes: usize,
) -> Result<Vec<StepOutcome>, EvalError> {
    let start_fuel = if ev.fuel_bound > 0 {
        ev.fuel_bound.min(1_000_000)
    } else {
        100_000
    };
    let mut params = BTreeMap::new();
    for (p, a) in ev.params.iter().zip(args.iter()) {
        params.insert(p.name.clone(), a.clone());
    }

    // 1. Authorization check (`ExplicitAuthorization` + `AtomicStep`).
    let mut fuel = start_fuel;
    if let EventAuth::Guarded { pred, fail_reply } = &ev.auth {
        match eval_expr(m, state, &params, &BTreeMap::new(), pred, &mut fuel)? {
            MirVal::Bool(true) => {}
            MirVal::Bool(false) => {
                return Ok(vec![StepOutcome {
                    accepted: false,
                    next_state: state.clone(),
                    reply: MirVal::Reply(fail_reply.clone()),
                    effects: Vec::new(),
                    fuel_used: start_fuel - fuel,
                }]);
            }
            _ => return Err(EvalError::TypeError("auth pred not bool".into())),
        }
    }

    // 2. Enumerate choice assignments deterministically.
    let mut local_envs: Vec<BTreeMap<String, MirVal>> = vec![BTreeMap::new()];
    for ch in &ev.choices {
        let mut next_envs = Vec::new();
        for env in &local_envs {
            let candidates: Vec<MirVal> = match &ch.domain {
                ChoiceDomain::SetExpr(se) => {
                    match eval_expr(m, state, &params, env, se, &mut fuel)? {
                        MirVal::Set(s) => s.into_iter().collect(),
                        _ => Vec::new(),
                    }
                }
                ChoiceDomain::FiniteType(ft) => finite_domain_values(ft, 16),
            };
            for cand in candidates {
                let mut env2 = env.clone();
                env2.insert(ch.var.clone(), cand);
                let ok = match &ch.filter {
                    None => true,
                    Some(f) => matches!(
                        eval_expr(m, state, &params, &env2, f, &mut fuel)?,
                        MirVal::Bool(true)
                    ),
                };
                if ok {
                    next_envs.push(env2);
                    if next_envs.len() >= max_outcomes {
                        break;
                    }
                }
            }
            if next_envs.len() >= max_outcomes {
                break;
            }
        }
        local_envs = next_envs;
        if local_envs.is_empty() {
            return Ok(vec![StepOutcome {
                accepted: false,
                next_state: state.clone(),
                reply: MirVal::Reply("Rejected".to_string()),
                effects: Vec::new(),
                fuel_used: start_fuel - fuel,
            }]);
        }
    }

    // 3. Evaluate guards, transitions, emits, and reply per choice env.
    let mut outcomes = Vec::new();
    for env in &local_envs {
        let mut local_fuel = fuel;
        let mut guard_failed: Option<MirVal> = None;
        for g in &ev.guards {
            match eval_expr(m, state, &params, env, &g.cond, &mut local_fuel)? {
                MirVal::Bool(true) => {}
                MirVal::Bool(false) => {
                    let fr = eval_expr(m, state, &params, env, &g.fail_reply, &mut local_fuel)?;
                    guard_failed = Some(fr);
                    break;
                }
                _ => return Err(EvalError::TypeError("guard cond not bool".into())),
            }
        }
        if let Some(fail_reply) = guard_failed {
            outcomes.push(StepOutcome {
                accepted: false,
                next_state: state.clone(),
                reply: fail_reply,
                effects: Vec::new(),
                fuel_used: start_fuel - local_fuel,
            });
            continue;
        }

        let mut next_state = state.clone();
        let mut cap_rejected = false;
        for tr in &ev.transitions {
            match &tr.kind {
                TransitionKind::Assign(e) => {
                    let v = eval_expr(m, state, &params, env, e, &mut local_fuel)?;
                    if let Some(sdecl) = m.states.iter().find(|s| s.name == tr.field) {
                        if let Some(cap) = sdecl.cap {
                            let cur_len = match &v {
                                MirVal::Set(s) => s.len() as u64,
                                MirVal::Map(mp) => mp.len() as u64,
                                MirVal::Seq(sq) => sq.len() as u64,
                                MirVal::Bytes(b) => b.len() as u64,
                                _ => 0,
                            };
                            if cur_len > cap && sdecl.evict == EvictPolicy::Reject {
                                cap_rejected = true;
                                break;
                            }
                        }
                    }
                    next_state.insert(tr.field.clone(), v);
                }
                TransitionKind::MapPut { key, val } => {
                    let kv = eval_expr(m, state, &params, env, key, &mut local_fuel)?;
                    let vv = eval_expr(m, state, &params, env, val, &mut local_fuel)?;
                    if let Some(MirVal::Map(mp)) = next_state.get_mut(&tr.field) {
                        mp.insert(kv, vv);
                        if let Some(sdecl) = m.states.iter().find(|s| s.name == tr.field) {
                            if let Some(cap) = sdecl.cap {
                                if (mp.len() as u64) > cap && sdecl.evict == EvictPolicy::Reject {
                                    cap_rejected = true;
                                    break;
                                }
                            }
                        }
                    }
                }
                TransitionKind::PartFieldAssign { .. } => {}
            }
        }
        if cap_rejected {
            outcomes.push(StepOutcome {
                accepted: false,
                next_state: state.clone(),
                reply: MirVal::Reply("Rejected".to_string()),
                effects: Vec::new(),
                fuel_used: start_fuel - local_fuel,
            });
            continue;
        }

        let mut effects = Vec::with_capacity(ev.emits.len());
        for em in &ev.emits {
            let mut eargs = Vec::with_capacity(em.args.len());
            for a in &em.args {
                eargs.push(eval_expr(m, state, &params, env, a, &mut local_fuel)?);
            }
            effects.push((em.effect.clone(), eargs));
        }
        let reply = eval_expr(m, &next_state, &params, env, &ev.reply, &mut local_fuel)?;
        outcomes.push(StepOutcome {
            accepted: true,
            next_state,
            reply,
            effects,
            fuel_used: start_fuel - local_fuel,
        });
    }
    Ok(outcomes)
}

/// Deterministic `fuel_bound` & `alloc_bound` derivation when `ev.fuel_bound == 0`
/// (`DeterministicTotal`, Lock 2 §1.1 rule 4 & §6.2).
pub fn derive_event_bounds(ev: &EventEntry) -> (u64, u64) {
    fn expr_nodes(e: &MirExpr) -> u64 {
        1 + match &e.kind {
            MirExprKind::SetLit(xs)
            | MirExprKind::ViewCall(_, xs)
            | MirExprKind::PartViewCall(_, _, xs)
            | MirExprKind::BuiltinCall(_, xs)
            | MirExprKind::PinnedMathCall(_, xs) => xs.iter().map(expr_nodes).sum::<u64>(),
            MirExprKind::RecordLit(fs) => fs.iter().map(|(_, v)| expr_nodes(v)).sum(),
            MirExprKind::SetComp {
                elem, src, filter, ..
            } => {
                expr_nodes(elem)
                    + expr_nodes(src)
                    + filter.as_ref().map_or(0, |f| expr_nodes(f))
                    + 16
            }
            MirExprKind::FieldAccess(b, _) | MirExprKind::Unary { expr: b, .. } => expr_nodes(b),
            MirExprKind::MapGet(a, b)
            | MirExprKind::MapWithout(a, b)
            | MirExprKind::Binary { lhs: a, rhs: b, .. } => expr_nodes(a) + expr_nodes(b),
            MirExprKind::If {
                cond,
                then_br,
                else_br,
            } => expr_nodes(cond) + expr_nodes(then_br).max(expr_nodes(else_br)),
            _ => 0,
        }
    }

    let mut ops = 16u64;
    if let EventAuth::Guarded { pred, .. } = &ev.auth {
        ops += expr_nodes(pred) * 4;
    }
    for ch in &ev.choices {
        ops += 64;
        if let ChoiceDomain::SetExpr(se) = &ch.domain {
            ops += expr_nodes(se) * 4;
        }
        if let Some(f) = &ch.filter {
            ops += expr_nodes(f) * 16;
        }
    }
    for g in &ev.guards {
        ops += (expr_nodes(&g.cond) + expr_nodes(&g.fail_reply)) * 4;
    }
    for tr in &ev.transitions {
        ops += match &tr.kind {
            TransitionKind::Assign(e) | TransitionKind::PartFieldAssign { val: e, .. } => {
                expr_nodes(e) * 4 + 8
            }
            TransitionKind::MapPut { key, val } => (expr_nodes(key) + expr_nodes(val)) * 4 + 16,
        };
    }
    for em in &ev.emits {
        ops += 8 + em.args.iter().map(expr_nodes).sum::<u64>() * 4;
    }
    ops += expr_nodes(&ev.reply) * 4;

    let fuel = ops.saturating_mul(16).max(1_000);
    let alloc = ((ev.transitions.len() + ev.emits.len() + 1) as u64)
        .saturating_mul(4096)
        .max(4096);
    (fuel, alloc)
}
