//! Pure `no_std` `0x07` HOL-W v2 `.hol` emitter, `WRELA-V2-HOLFILE\0` pin verifier,
//! and `CHECK_PINNED_HOL` (`op 0x05`) with 100% byte-for-byte Stage 4 parity.
//!
//! Zero external crates, zero `unsafe`, zero `tools/` or `holw_core` imports.

use alloc::boxed::Box;
use alloc::collections::BTreeMap;
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;

use super::elaborate::elaborate_wrela;
use super::hash_v2::{bytes_to_hex, hex_to_digest128, Sha3_512, Sha512, TAG_V2_HOLFILE};
use super::lexer_parser::parse_wrela;
use super::mir2::{
    BufferElem, CmpOp, DeployEntry, ErrorSpan, MirBinaryOp, MirExpr, MirExprKind, MirMachine,
    MirType, MirUnaryOp, OptDirection, OverrideSpec, SourceMap, TransitionKind,
    LAW_EXACT_EFFECT_ORDER,
};

#[path = "hol_emit_stage4.rs"]
mod stage4;

pub const V2_TY_BOOL: u32 = 0;
pub const V2_TY_FUN: u32 = 1;
pub const V2_TY_IND: u32 = 2;
pub const V2_CONST_EQ: u32 = 0;
pub const V2_CONST_CHOICE: u32 = 1;
pub const C_NIB_BASE: u32 = 0x3011_0020;
pub const C_B8: u32 = 0x3012_0002;
pub const TY_PAIR: u32 = 0x3000_0022;
pub const C_PAIR_MK: u32 = 0x3000_0025;
pub const TY_NAT: u32 = 0x3000_0104;
pub const C_NAT_ZERO: u32 = 0x3000_0107;
pub const C_NAT_SUC: u32 = 0x3000_0108;
pub const TY_LIST: u32 = 0x3000_0123;
pub const C_LIST_NIL: u32 = 0x3000_0126;
pub const C_LIST_CONS: u32 = 0x3000_0127;
pub const C_NAT_ADD_PRIM: u32 = 0x3012_0012;
pub const C_NAT_MUL_PRIM: u32 = 0x3012_0014;
pub const C_BYTE_TO_NAT: u32 = 0x3012_001E;
pub const C_POW2_8: u32 = 0x3012_0036;

const TAG_TY_VAR: u8 = 0x00;
const TAG_TY_APP: u8 = 0x01;
const TAG_TM_BVAR: u8 = 0x10;
const TAG_TM_FVAR: u8 = 0x11;
const TAG_TM_CONST: u8 = 0x12;
const TAG_TM_APP: u8 = 0x13;
const TAG_TM_ABS: u8 = 0x14;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum V2Type {
    Var(u16),
    App(u32, Vec<V2Type>),
}

impl V2Type {
    pub fn bool_ty() -> Self {
        Self::App(V2_TY_BOOL, Vec::new())
    }
    pub fn fun_ty(a: Self, b: Self) -> Self {
        Self::App(V2_TY_FUN, vec![a, b])
    }
    pub fn app(ctor: u32, args: Vec<Self>) -> Self {
        Self::App(ctor, args)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum V2Term {
    BVar(u32, V2Type),
    FVar(u32, V2Type),
    Const(u32, Vec<V2Type>),
    App(Box<V2Term>, Box<V2Term>),
    Abs(V2Type, Box<V2Term>),
}

impl V2Term {
    pub fn app(f: Self, x: Self) -> Self {
        Self::App(Box::new(f), Box::new(x))
    }
    pub fn abs(dom: V2Type, body: Self) -> Self {
        Self::Abs(dom, Box::new(body))
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum HolV2Form {
    Def {
        ext_id: u32,
        arity: u16,
        rhs: V2Term,
    },
    DefType {
        ext_id: u32,
        arity: u16,
        abs_ext: u32,
        rep_ext: u32,
        wit_digest: [u8; 128],
    },
    Formula {
        name: String,
        term: V2Term,
    },
}

// ============================================================================
// Canonical `.hol` v2 Printer & `WRELA-V2-HOLFILE\0` Pin Computation
// ============================================================================

const HEX_LOWER: &[u8; 16] = b"0123456789abcdef";

#[inline]
fn push_hex_u32(out: &mut String, v: u32) {
    let mut buf = [0u8; 8];
    let mut i = 0usize;
    while i < 8 {
        let shift = (7 - i) * 4;
        buf[i] = HEX_LOWER[((v >> shift) & 0xF) as usize];
        i += 1;
    }
    out.push_str(core::str::from_utf8(&buf).unwrap());
}

#[inline]
fn push_u32_dec(out: &mut String, mut v: u32) {
    if v == 0 {
        out.push('0');
        return;
    }
    let mut buf = [0u8; 10];
    let mut i = 10usize;
    while v > 0 {
        i -= 1;
        buf[i] = b'0' + (v % 10) as u8;
        v /= 10;
    }
    out.push_str(core::str::from_utf8(&buf[i..]).unwrap());
}

pub fn print_hol_v2_type(ty: &V2Type, out: &mut String) {
    match ty {
        V2Type::Var(v) => {
            out.push('\'');
            push_u32_dec(out, u32::from(*v));
        }
        V2Type::App(V2_TY_BOOL, args) if args.is_empty() => out.push_str("bool"),
        V2Type::App(V2_TY_IND, args) if args.is_empty() => out.push_str("ind"),
        V2Type::App(V2_TY_FUN, args) if args.len() == 2 => {
            out.push_str("(fun ");
            print_hol_v2_type(&args[0], out);
            out.push(' ');
            print_hol_v2_type(&args[1], out);
            out.push(')');
        }
        V2Type::App(ctor, args) => {
            out.push_str("(T 0x");
            push_hex_u32(out, *ctor);
            for a in args {
                out.push(' ');
                print_hol_v2_type(a, out);
            }
            out.push(')');
        }
    }
}

pub fn print_hol_v2_term(tm: &V2Term, out: &mut String) {
    match tm {
        V2Term::BVar(idx, ty) => {
            out.push_str("(bvar ");
            push_u32_dec(out, *idx);
            out.push(' ');
            print_hol_v2_type(ty, out);
            out.push(')');
        }
        V2Term::FVar(id, ty) => {
            out.push_str("(fvar ");
            push_u32_dec(out, *id);
            out.push(' ');
            print_hol_v2_type(ty, out);
            out.push(')');
        }
        V2Term::Const(ext, args) => {
            out.push_str("(const 0x");
            push_hex_u32(out, *ext);
            for a in args {
                out.push(' ');
                print_hol_v2_type(a, out);
            }
            out.push(')');
        }
        V2Term::App(f, x) => {
            out.push_str("(app ");
            print_hol_v2_term(f, out);
            out.push(' ');
            print_hol_v2_term(x, out);
            out.push(')');
        }
        V2Term::Abs(dom, body) => {
            out.push_str("(lam ");
            print_hol_v2_type(dom, out);
            out.push(' ');
            print_hol_v2_term(body, out);
            out.push(')');
        }
    }
}

struct DualHasher {
    s1: Sha512,
    s2: Sha3_512,
}

impl DualHasher {
    fn new_tagged(tag: &[u8]) -> Self {
        let mut s1 = Sha512::new();
        let mut s2 = Sha3_512::new();
        s1.update(tag);
        s2.update(tag);
        Self { s1, s2 }
    }
    fn update(&mut self, data: &[u8]) {
        self.s1.update(data);
        self.s2.update(data);
    }
    fn finalize(self) -> [u8; 128] {
        let d1 = self.s1.finalize();
        let d2 = self.s2.finalize();
        let mut out = [0u8; 128];
        out[..64].copy_from_slice(&d1);
        out[64..].copy_from_slice(&d2);
        out
    }
}

enum CanonFrame<'a> {
    Ty(&'a V2Type),
    Tm(&'a V2Term),
}

fn emit_canon_term<'a>(
    tm: &'a V2Term,
    stack: &mut Vec<CanonFrame<'a>>,
    buf: &mut Vec<u8>,
) {
    stack.clear();
    stack.push(CanonFrame::Tm(tm));
    while let Some(fr) = stack.pop() {
        match fr {
            CanonFrame::Ty(ty) => match ty {
                V2Type::Var(v) => {
                    buf.push(TAG_TY_VAR);
                    buf.extend_from_slice(&v.to_le_bytes());
                }
                V2Type::App(ctor, args) => {
                    buf.push(TAG_TY_APP);
                    buf.extend_from_slice(&ctor.to_le_bytes());
                    buf.extend_from_slice(&(args.len() as u16).to_le_bytes());
                    for a in args.iter().rev() {
                        stack.push(CanonFrame::Ty(a));
                    }
                }
            },
            CanonFrame::Tm(cur) => match cur {
                V2Term::BVar(idx, ty) => {
                    buf.push(TAG_TM_BVAR);
                    buf.extend_from_slice(&idx.to_le_bytes());
                    stack.push(CanonFrame::Ty(ty));
                }
                V2Term::FVar(id, ty) => {
                    buf.push(TAG_TM_FVAR);
                    buf.extend_from_slice(&id.to_le_bytes());
                    stack.push(CanonFrame::Ty(ty));
                }
                V2Term::Const(ext, args) => {
                    buf.push(TAG_TM_CONST);
                    buf.extend_from_slice(&ext.to_le_bytes());
                    buf.extend_from_slice(&(args.len() as u16).to_le_bytes());
                    for a in args.iter().rev() {
                        stack.push(CanonFrame::Ty(a));
                    }
                }
                V2Term::App(f, x) => {
                    buf.push(TAG_TM_APP);
                    stack.push(CanonFrame::Tm(x));
                    stack.push(CanonFrame::Tm(f));
                }
                V2Term::Abs(dom, body) => {
                    buf.push(TAG_TM_ABS);
                    stack.push(CanonFrame::Tm(body));
                    stack.push(CanonFrame::Ty(dom));
                }
            },
        }
    }
}

pub fn compute_hol_v2_pin(forms: &[HolV2Form]) -> [u8; 128] {
    let mut h = DualHasher::new_tagged(TAG_V2_HOLFILE);
    let mut buf: Vec<u8> = Vec::with_capacity(8192);
    let mut stack: Vec<CanonFrame<'_>> = Vec::with_capacity(128);
    buf.extend_from_slice(&(forms.len() as u32).to_le_bytes());
    for f in forms {
        match f {
            HolV2Form::Def { ext_id, arity, rhs } => {
                buf.push(0x01);
                buf.extend_from_slice(&ext_id.to_le_bytes());
                buf.extend_from_slice(&arity.to_le_bytes());
                emit_canon_term(rhs, &mut stack, &mut buf);
            }
            HolV2Form::DefType {
                ext_id,
                arity,
                abs_ext,
                rep_ext,
                wit_digest,
            } => {
                buf.push(0x02);
                buf.extend_from_slice(&ext_id.to_le_bytes());
                buf.extend_from_slice(&arity.to_le_bytes());
                buf.extend_from_slice(&abs_ext.to_le_bytes());
                buf.extend_from_slice(&rep_ext.to_le_bytes());
                buf.extend_from_slice(wit_digest);
            }
            HolV2Form::Formula { name, term } => {
                let nb = name.as_bytes();
                buf.push(0x03);
                buf.extend_from_slice(&(nb.len() as u32).to_le_bytes());
                buf.extend_from_slice(nb);
                emit_canon_term(term, &mut stack, &mut buf);
            }
        }
        if buf.len() >= 4096 {
            h.update(&buf);
            buf.clear();
        }
    }
    if !buf.is_empty() {
        h.update(&buf);
    }
    h.finalize()
}

pub fn print_hol_v2_file(forms: &[HolV2Form], pin: &[u8; 128]) -> String {
    let mut out = String::with_capacity(32768);
    for f in forms {
        match f {
            HolV2Form::Def { ext_id, arity, rhs } => {
                out.push_str("(def 0x");
                push_hex_u32(&mut out, *ext_id);
                out.push(' ');
                push_u32_dec(&mut out, u32::from(*arity));
                out.push(' ');
                print_hol_v2_term(rhs, &mut out);
                out.push_str(")\n");
            }
            HolV2Form::DefType {
                ext_id,
                arity,
                abs_ext,
                rep_ext,
                wit_digest,
            } => {
                out.push_str(&format!(
                    "(deftype 0x{ext_id:08x} {arity} 0x{abs_ext:08x} 0x{rep_ext:08x} {})\n",
                    bytes_to_hex(wit_digest)
                ));
            }
            HolV2Form::Formula { name, term } => {
                out.push_str(&format!("(formula {name} "));
                print_hol_v2_term(term, &mut out);
                out.push_str(")\n");
            }
        }
    }
    out.push_str(&format!("(pin {})\n", bytes_to_hex(pin)));
    out
}

/// Extract the `(pin <256hex>)` digest from a pinned `.hol` text.
pub fn extract_pinned_hol_pin(pinned_hol: &str) -> Result<[u8; 128], ErrorSpan> {
    let trimmed = pinned_hol.trim_end_matches('\n');
    let last_line = trimmed
        .rsplit('\n')
        .next()
        .ok_or_else(|| ErrorSpan::new("E_HOL_PIN", 1, 1, "empty pinned .hol"))?;
    let hex = last_line
        .strip_prefix("(pin ")
        .and_then(|s| s.strip_suffix(')'))
        .ok_or_else(|| ErrorSpan::new("E_HOL_PIN", 1, 1, "missing trailing `(pin <256hex>)`"))?;
    hex_to_digest128(hex)
        .ok_or_else(|| ErrorSpan::new("E_HOL_PIN", 1, 1, "invalid 256-hex pin in pinned .hol"))
}

// ============================================================================
// Stage 4 IR Adapter (MirMachine -> Stage 4 DomainLogic .hol Elaborator)
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum IrType {
    Bool,
    U32,
    Q16,
    Range { start: u32, end: u32 },
    Set(Box<IrType>),
    Map { key: Box<IrType>, value: Box<IrType> },
    History(Box<IrType>),
    Enum { name: String, variants: Vec<String> },
    Record { name: String, fields: BTreeMap<String, IrType> },
    Opaque(String),
    Unit,
}

impl core::fmt::Display for IrType {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "{self:?}")
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum IrUnaryOp {
    Not,
    Neg,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum IrBinaryOp {
    Or,
    And,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    SetUnion,
    SetDiff,
    SetSubsetEq,
    SetIn,
    SetNotIn,
    MapIn,
    MapNotIn,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct IrExpr {
    pub kind: IrExprKind,
    pub ty: IrType,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum IrExprKind {
    BoolLit(bool),
    IntLit(i64),
    EmptySet(IrType),
    EmptyMap { key_ty: IrType, val_ty: IrType },
    DomainAll(IrType),
    SetLit(Vec<IrExpr>),
    RecordLit(BTreeMap<String, IrExpr>),
    SetComp {
        elem: Box<IrExpr>,
        binders: Vec<(String, IrType)>,
        source: Box<IrExpr>,
        filter: Option<Box<IrExpr>>,
    },
    StateVar(String),
    ParamVar(String),
    LocalVar(String),
    ViewCall { name: String, args: Vec<IrExpr> },
    PartViewCall { part: String, view: String, args: Vec<IrExpr> },
    PartStateRef { part: String, field: String },
    ReplyVariant(String),
    FieldAccess { base: Box<IrExpr>, field: String },
    MapGet { map: Box<IrExpr>, key: Box<IrExpr> },
    MapWithout { map: Box<IrExpr>, key: Box<IrExpr> },
    BuiltinCall { name: String, args: Vec<IrExpr> },
    Unary { op: IrUnaryOp, expr: Box<IrExpr> },
    Binary { op: IrBinaryOp, lhs: Box<IrExpr>, rhs: Box<IrExpr> },
    If { cond: Box<IrExpr>, then_branch: Box<IrExpr>, else_branch: Box<IrExpr> },
}

#[derive(Debug, Clone)]
pub(crate) struct StateField {
    pub name: String,
    pub ty: IrType,
    pub init: IrExpr,
}

#[derive(Debug, Clone)]
pub(crate) struct ViewDecl {
    pub name: String,
    pub params: Vec<(String, IrType)>,
    pub ret_ty: IrType,
    pub body: IrExpr,
}

#[derive(Debug, Clone)]
pub(crate) struct Guard {
    pub cond: IrExpr,
    pub fail_reply: IrExpr,
}

#[allow(dead_code)]
#[derive(Debug, Clone)]
pub(crate) enum TransitionUpdate {
    Assign(IrExpr),
    MapPut { key: IrExpr, value: IrExpr },
    PartFieldAssign { part: String, field: String, value: IrExpr },
}

#[derive(Debug, Clone)]
pub(crate) struct Transition {
    pub field: String,
    pub update: TransitionUpdate,
}

#[derive(Debug, Clone)]
pub(crate) struct PartEventCall {
    pub part: String,
    pub event: String,
    pub args: Vec<IrExpr>,
}

#[derive(Debug, Clone)]
pub(crate) struct EffectDecl {
    pub name: String,
    pub params: Vec<(String, IrType)>,
}

#[derive(Debug, Clone)]
pub(crate) struct EmitStmt {
    pub effect: String,
    pub args: Vec<IrExpr>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum BufferElemType {
    Bytes,
    U32,
    U64,
}

impl core::fmt::Display for BufferElemType {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Bytes => write!(f, "Bytes"),
            Self::U32 => write!(f, "U32"),
            Self::U64 => write!(f, "U64"),
        }
    }
}

#[allow(dead_code)]
#[derive(Debug, Clone)]
pub(crate) struct BufferDecl {
    pub name: String,
    pub elem_ty: BufferElemType,
    pub elem_count: u64,
    pub size_bytes: u64,
    pub min_wasm_pages: u32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum EffectEquivContract {
    Exact,
    DurableBeforeReply { max_batch_ticks: u32 },
    DirtyRect { pixel_tolerance: u32 },
}

#[derive(Debug, Clone)]
pub(crate) struct EventDecl {
    pub name: String,
    pub params: Vec<(String, IrType)>,
    pub choices: Vec<()>,
    pub guards: Vec<Guard>,
    pub part_calls: Vec<PartEventCall>,
    pub transitions: Vec<Transition>,
    pub emits: Vec<EmitStmt>,
    pub reply: IrExpr,
}

#[derive(Debug, Clone)]
pub(crate) struct Invariant {
    pub name: String,
    pub expr: IrExpr,
}

#[allow(dead_code)]
#[derive(Debug, Clone)]
pub(crate) struct AccuracyContract {
    pub name: String,
    pub clauses: Vec<IrExpr>,
    pub effect_equiv: Option<EffectEquivContract>,
}

#[derive(Debug, Clone)]
pub(crate) struct PartDecl {
    pub name: String,
    pub machine: String,
    pub type_args: Vec<IrType>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum DeployTarget {
    WasmNarrow,
    WasmMem,
    WasmSimd,
    Custom(String),
}

impl core::fmt::Display for DeployTarget {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::WasmNarrow => write!(f, "wasm.narrow"),
            Self::WasmMem => write!(f, "wasm.mem"),
            Self::WasmSimd => write!(f, "wasm.simd"),
            Self::Custom(s) => write!(f, "{s}"),
        }
    }
}

#[derive(Debug, Clone)]
pub(crate) struct ResourceLimit {
    pub metric: String,
    pub op: CmpOp,
    pub normalized_value: u64,
}

#[derive(Debug, Clone)]
pub(crate) struct DeployObjective {
    pub direction: OptDirection,
    pub metric: String,
    pub workload: String,
    pub budget_fuel: Option<u64>,
}

#[derive(Debug, Clone)]
pub(crate) struct DeploySpec {
    pub machine: String,
    pub target: DeployTarget,
    pub limits: Vec<ResourceLimit>,
    pub objective: Option<DeployObjective>,
    pub effect_equiv: Option<EffectEquivContract>,
}

#[allow(dead_code)]
#[derive(Debug, Clone)]
pub(crate) struct MachineIr {
    pub name: String,
    pub types: BTreeMap<String, IrType>,
    pub reply_variants: Vec<String>,
    pub state_fields: Vec<StateField>,
    pub effects: Vec<EffectDecl>,
    pub buffers: Vec<BufferDecl>,
    pub effect_equiv: EffectEquivContract,
    pub views: Vec<ViewDecl>,
    pub invariants: Vec<Invariant>,
    pub parts: Vec<PartDecl>,
    pub contracts: Vec<AccuracyContract>,
    pub events: Vec<EventDecl>,
}

fn conv_type(ty: &MirType) -> IrType {
    match ty {
        MirType::Bool => IrType::Bool,
        MirType::U32 | MirType::U64 => IrType::U32,
        MirType::Q16 => IrType::Q16,
        MirType::Range { lo, hi } => IrType::Range {
            start: *lo as u32,
            end: *hi as u32,
        },
        MirType::Set(t) => IrType::Set(Box::new(conv_type(t))),
        MirType::Map(k, v) => IrType::Map {
            key: Box::new(conv_type(k)),
            value: Box::new(conv_type(v)),
        },
        MirType::History(t) => IrType::History(Box::new(conv_type(t))),
        MirType::Enum { name, variants } => IrType::Enum {
            name: name.clone(),
            variants: variants.clone(),
        },
        MirType::Record { name, fields } => IrType::Record {
            name: name.clone(),
            fields: fields.iter().map(|(k, v)| (k.clone(), conv_type(v))).collect(),
        },
        MirType::Opaque(n) => IrType::Opaque(n.clone()),
        MirType::Bytes => IrType::Opaque("Bytes".into()),
        MirType::Unit => IrType::Unit,
        MirType::Queue(t) | MirType::Log(t) | MirType::List(t) | MirType::Option(t) => {
            IrType::Set(Box::new(conv_type(t)))
        }
    }
}

fn conv_expr(e: &MirExpr) -> IrExpr {
    let ty = conv_type(&e.ty);
    let kind = match &e.kind {
        MirExprKind::BoolLit(b) => IrExprKind::BoolLit(*b),
        MirExprKind::IntLit(v) => IrExprKind::IntLit(*v),
        MirExprKind::EmptySet => match &ty {
            IrType::Set(inner) => IrExprKind::EmptySet((**inner).clone()),
            _ => IrExprKind::EmptySet(IrType::U32),
        },
        MirExprKind::EmptyMap => match &ty {
            IrType::Map { key, value } => IrExprKind::EmptyMap {
                key_ty: (**key).clone(),
                val_ty: (**value).clone(),
            },
            _ => IrExprKind::EmptyMap {
                key_ty: IrType::U32,
                val_ty: IrType::U32,
            },
        },
        MirExprKind::DomainAll => match &ty {
            IrType::Set(inner) => IrExprKind::DomainAll((**inner).clone()),
            other => IrExprKind::DomainAll(other.clone()),
        },
        MirExprKind::SetLit(xs) => IrExprKind::SetLit(xs.iter().map(conv_expr).collect()),
        MirExprKind::RecordLit(fs) => {
            IrExprKind::RecordLit(fs.iter().map(|(k, v)| (k.clone(), conv_expr(v))).collect())
        }
        MirExprKind::SetComp {
            elem,
            binders,
            src,
            filter,
        } => IrExprKind::SetComp {
            elem: Box::new(conv_expr(elem)),
            binders: binders
                .iter()
                .map(|(n, t)| (n.clone(), conv_type(t)))
                .collect(),
            source: Box::new(conv_expr(src)),
            filter: filter.as_ref().map(|f| Box::new(conv_expr(f))),
        },
        MirExprKind::StateVar(s) => IrExprKind::StateVar(s.clone()),
        MirExprKind::ParamVar(s) => IrExprKind::ParamVar(s.clone()),
        MirExprKind::LocalVar(s) => IrExprKind::LocalVar(s.clone()),
        MirExprKind::ViewCall(n, args) => IrExprKind::ViewCall {
            name: n.clone(),
            args: args.iter().map(conv_expr).collect(),
        },
        MirExprKind::PartViewCall(p, v, args) => IrExprKind::PartViewCall {
            part: p.clone(),
            view: v.clone(),
            args: args.iter().map(conv_expr).collect(),
        },
        MirExprKind::PartStateRef(p, f) => IrExprKind::PartStateRef {
            part: p.clone(),
            field: f.clone(),
        },
        MirExprKind::ReplyVariant(v) => IrExprKind::ReplyVariant(v.clone()),
        MirExprKind::FieldAccess(b, f) => IrExprKind::FieldAccess {
            base: Box::new(conv_expr(b)),
            field: f.clone(),
        },
        MirExprKind::MapGet(m, k) => IrExprKind::MapGet {
            map: Box::new(conv_expr(m)),
            key: Box::new(conv_expr(k)),
        },
        MirExprKind::MapWithout(m, k) => IrExprKind::MapWithout {
            map: Box::new(conv_expr(m)),
            key: Box::new(conv_expr(k)),
        },
        MirExprKind::BuiltinCall(id, args) => IrExprKind::BuiltinCall {
            name: id.as_str().to_string(),
            args: args.iter().map(conv_expr).collect(),
        },
        MirExprKind::PinnedMathCall(a, args) => IrExprKind::BuiltinCall {
            name: a.clone(),
            args: args.iter().map(conv_expr).collect(),
        },
        MirExprKind::Unary(op, x) => IrExprKind::Unary {
            op: match op {
                MirUnaryOp::Not => IrUnaryOp::Not,
                MirUnaryOp::Neg => IrUnaryOp::Neg,
            },
            expr: Box::new(conv_expr(x)),
        },
        MirExprKind::Binary(op, l, r) => IrExprKind::Binary {
            op: match op {
                MirBinaryOp::Or => IrBinaryOp::Or,
                MirBinaryOp::And => IrBinaryOp::And,
                MirBinaryOp::Eq => IrBinaryOp::Eq,
                MirBinaryOp::Ne => IrBinaryOp::Ne,
                MirBinaryOp::Lt => IrBinaryOp::Lt,
                MirBinaryOp::Le => IrBinaryOp::Le,
                MirBinaryOp::Gt => IrBinaryOp::Gt,
                MirBinaryOp::Ge => IrBinaryOp::Ge,
                MirBinaryOp::Add => IrBinaryOp::Add,
                MirBinaryOp::Sub => IrBinaryOp::Sub,
                MirBinaryOp::Mul => IrBinaryOp::Mul,
                MirBinaryOp::Div => IrBinaryOp::Div,
                MirBinaryOp::Rem => IrBinaryOp::Rem,
                MirBinaryOp::SetUnion => IrBinaryOp::SetUnion,
                MirBinaryOp::SetDiff => IrBinaryOp::SetDiff,
                MirBinaryOp::SetSubsetEq => IrBinaryOp::SetSubsetEq,
                MirBinaryOp::SetIn => IrBinaryOp::SetIn,
                MirBinaryOp::SetNotIn => IrBinaryOp::SetNotIn,
                MirBinaryOp::MapIn => IrBinaryOp::MapIn,
                MirBinaryOp::MapNotIn => IrBinaryOp::MapNotIn,
            },
            lhs: Box::new(conv_expr(l)),
            rhs: Box::new(conv_expr(r)),
        },
        MirExprKind::If(c, t, f) => IrExprKind::If {
            cond: Box::new(conv_expr(c)),
            then_branch: Box::new(conv_expr(t)),
            else_branch: Box::new(conv_expr(f)),
        },
        MirExprKind::BytesLit(_) => IrExprKind::IntLit(0),
        MirExprKind::EmptySeq => IrExprKind::EmptySet(IrType::U32),
    };
    IrExpr { kind, ty }
}

fn mir_to_stage4(m: &MirMachine) -> (MachineIr, Option<DeploySpec>) {
    let eff_eq = m
        .overrides
        .iter()
        .find(|o| o.law_id == LAW_EXACT_EFFECT_ORDER)
        .map(|o| match o.spec {
            OverrideSpec::DurableBeforeReply { max_batch_ticks } => {
                EffectEquivContract::DurableBeforeReply { max_batch_ticks }
            }
            OverrideSpec::DirtyRect { pixel_tolerance } => {
                EffectEquivContract::DirtyRect { pixel_tolerance }
            }
            _ => EffectEquivContract::Exact,
        })
        .unwrap_or(EffectEquivContract::Exact);

    let eff_eq_opt = if eff_eq == EffectEquivContract::Exact {
        None
    } else {
        Some(eff_eq)
    };

    let machine = MachineIr {
        name: m.name.clone(),
        types: m.types.iter().map(|t| (t.name.clone(), conv_type(&t.ty))).collect(),
        reply_variants: m.reply_variants.clone(),
        state_fields: m
            .states
            .iter()
            .map(|s| StateField {
                name: s.name.clone(),
                ty: conv_type(&s.ty),
                init: conv_expr(&s.init),
            })
            .collect(),
        effects: m
            .effects
            .iter()
            .map(|ef| EffectDecl {
                name: ef.name.clone(),
                params: ef
                    .params
                    .iter()
                    .map(|p| (p.name.clone(), conv_type(&p.ty)))
                    .collect(),
            })
            .collect(),
        buffers: m
            .buffers
            .iter()
            .map(|b| BufferDecl {
                name: b.name.clone(),
                elem_ty: match b.elem {
                    BufferElem::Bytes => BufferElemType::Bytes,
                    BufferElem::U32 => BufferElemType::U32,
                    BufferElem::U64 => BufferElemType::U64,
                },
                elem_count: b.elem_count,
                size_bytes: b.size_bytes,
                min_wasm_pages: b.min_wasm_pages,
            })
            .collect(),
        effect_equiv: eff_eq,
        views: m
            .views
            .iter()
            .map(|v| ViewDecl {
                name: v.name.clone(),
                params: v
                    .params
                    .iter()
                    .map(|p| (p.name.clone(), conv_type(&p.ty)))
                    .collect(),
                ret_ty: conv_type(&v.ret),
                body: conv_expr(&v.body),
            })
            .collect(),
        invariants: m
            .invariants
            .iter()
            .map(|inv| Invariant {
                name: inv.name.clone(),
                expr: conv_expr(&inv.expr),
            })
            .collect(),
        parts: m
            .parts
            .iter()
            .map(|p| PartDecl {
                name: p.name.clone(),
                machine: p.machine.clone(),
                type_args: p.type_args.iter().map(conv_type).collect(),
            })
            .collect(),
        contracts: m
            .contracts
            .iter()
            .map(|c| AccuracyContract {
                name: c.name.clone(),
                clauses: c.clauses.iter().map(conv_expr).collect(),
                effect_equiv: eff_eq_opt,
            })
            .collect(),
        events: m
            .events
            .iter()
            .map(|ev| EventDecl {
                name: ev.name.clone(),
                params: ev
                    .params
                    .iter()
                    .map(|p| (p.name.clone(), conv_type(&p.ty)))
                    .collect(),
                choices: vec![(); ev.choices.len()],
                guards: ev
                    .guards
                    .iter()
                    .map(|g| Guard {
                        cond: conv_expr(&g.cond),
                        fail_reply: conv_expr(&g.fail_reply),
                    })
                    .collect(),
                part_calls: ev
                    .part_calls
                    .iter()
                    .map(|pc| PartEventCall {
                        part: pc.part.clone(),
                        event: pc.event.clone(),
                        args: pc.args.iter().map(conv_expr).collect(),
                    })
                    .collect(),
                transitions: ev
                    .transitions
                    .iter()
                    .map(|tr| Transition {
                        field: tr.field.clone(),
                        update: match &tr.kind {
                            TransitionKind::Assign(e) => TransitionUpdate::Assign(conv_expr(e)),
                            TransitionKind::MapPut { key, val } => TransitionUpdate::MapPut {
                                key: conv_expr(key),
                                value: conv_expr(val),
                            },
                            TransitionKind::PartFieldAssign { part, pfield, val } => {
                                TransitionUpdate::PartFieldAssign {
                                    part: part.clone(),
                                    field: pfield.clone(),
                                    value: conv_expr(val),
                                }
                            }
                        },
                    })
                    .collect(),
                emits: ev
                    .emits
                    .iter()
                    .map(|em| EmitStmt {
                        effect: em.effect.clone(),
                        args: em.args.iter().map(conv_expr).collect(),
                    })
                    .collect(),
                reply: conv_expr(&ev.reply),
            })
            .collect(),
    };

    let deploy = m.deploys.first().map(|d: &DeployEntry| DeploySpec {
        machine: m.name.clone(),
        target: match d.target.as_str() {
            "wasm.narrow" => DeployTarget::WasmNarrow,
            "wasm.mem" => DeployTarget::WasmMem,
            "wasm.simd" => DeployTarget::WasmSimd,
            other => DeployTarget::Custom(other.to_string()),
        },
        limits: d
            .limits
            .iter()
            .map(|l| ResourceLimit {
                metric: l.metric.clone(),
                op: l.op,
                normalized_value: l.normalized_value,
            })
            .collect(),
        objective: d.objective.as_ref().map(|o| DeployObjective {
            direction: o.dir,
            metric: o.metric.clone(),
            workload: o.workload.clone(),
            budget_fuel: o.budget_fuel,
        }),
        effect_equiv: eff_eq_opt,
    });

    (machine, deploy)
}

/// Elaborate a `MirMachine` to canonical `0x07` HOL-W v2 `DomainLogic` `.hol` text + pin.
pub fn elaborate_domain_logic_hol(
    m: &MirMachine,
    _source_map: &SourceMap,
) -> Result<(String, [u8; 128]), ErrorSpan> {
    let (s4_m, s4_d) = mir_to_stage4(m);
    let forms = stage4::elaborate_stage4_forms(&s4_m, s4_d.as_ref())
        .map_err(|msg| ErrorSpan::new("E_HOL_ELAB", 0, 0, msg))?;
    let pin = compute_hol_v2_pin(&forms);
    let text = print_hol_v2_file(&forms, &pin);
    Ok((text, pin))
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PinnedHolCheckOut {
    pub exact: bool,
    pub expected_pin: [u8; 128],
    pub actual_pin: [u8; 128],
    pub first_diff_byte: u32,
}

/// `op 0x05 CHECK_PINNED_HOL`: checks byte-for-byte parity between elaborated `.wrela`
/// `DomainLogic` `.hol` and the supplied `pinned_hol`, failing closed on any 1-byte mutation.
pub fn check_pinned_hol_str(src: &str, pinned_hol: &str) -> Result<PinnedHolCheckOut, ErrorSpan> {
    let expected_pin = extract_pinned_hol_pin(pinned_hol)?;
    let ast = parse_wrela(src)?;
    let (mir, smap) = elaborate_wrela(&ast, &[], None)?;
    let (actual_hol, actual_pin) = elaborate_domain_logic_hol(&mir, &smap)?;

    let p_bytes = pinned_hol.as_bytes();
    let a_bytes = actual_hol.as_bytes();

    if p_bytes == a_bytes && expected_pin == actual_pin {
        return Ok(PinnedHolCheckOut {
            exact: true,
            expected_pin,
            actual_pin,
            first_diff_byte: 0,
        });
    }

    let min_len = p_bytes.len().min(a_bytes.len());
    let mut diff = min_len as u32;
    for i in 0..min_len {
        if p_bytes[i] != a_bytes[i] {
            diff = i as u32;
            break;
        }
    }
    Ok(PinnedHolCheckOut {
        exact: false,
        expected_pin,
        actual_pin,
        first_diff_byte: diff,
    })
}
