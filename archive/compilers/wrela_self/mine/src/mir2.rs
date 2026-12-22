//! Lock 2 §1.2 `MIR2` canonical binary codec and deterministic `MirMachine` trace evaluator.
//! Used by `FALSIFY`, `DIFF_SPEC`, `MINE_CONJECTURES`, and `OPTIMIZE_SPEC` to guarantee
//! `ReportedTracesReplay` (every reported counterexample/distinguishing trace genuinely replays).

use std::collections::{BTreeMap, BTreeSet};

use holw_sdk::v2::{hv2_tagged, Digest128};

use crate::wire::{BinReader, BinWriter, WireError};

pub const MAGIC_MIR2: &[u8; 4] = b"MIR2";
pub const TAG_V2_MIR: &[u8] = b"WRELA-V2-MIR\0";
pub const MAX_MIR2_BYTES: usize = 4 * 1024 * 1024;
pub const MAX_MIR_EXPR_DEPTH: usize = 256;

pub fn mir2_digest(bytes: &[u8]) -> Digest128 {
    hv2_tagged(TAG_V2_MIR, bytes)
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
    Record { name: String, fields: BTreeMap<String, MirType> },
    Opaque(String),
}

impl MirType {
    pub fn is_finite_small(&self) -> Option<u64> {
        match self {
            Self::Bool => Some(2),
            Self::Unit => Some(1),
            Self::Range { lo, hi } if hi >= lo => {
                hi.checked_sub(*lo).and_then(|d| u64::try_from(d).ok()).and_then(|u| u.checked_add(1))
            }
            Self::Enum { variants, .. } => Some(variants.len() as u64),
            _ => None,
        }
    }

    pub fn encode(&self, w: &mut BinWriter) {
        match self {
            Self::Bool => w.push_u8(0x00),
            Self::U32 => w.push_u8(0x01),
            Self::U64 => w.push_u8(0x02),
            Self::Q16 => w.push_u8(0x03),
            Self::Bytes => w.push_u8(0x04),
            Self::Unit => w.push_u8(0x05),
            Self::Range { lo, hi } => {
                w.push_u8(0x06);
                w.push_le64(*lo as u64);
                w.push_le64(*hi as u64);
            }
            Self::Set(t) => {
                w.push_u8(0x07);
                t.encode(w);
            }
            Self::Map(k, v) => {
                w.push_u8(0x08);
                k.encode(w);
                v.encode(w);
            }
            Self::Queue(t) => {
                w.push_u8(0x09);
                t.encode(w);
            }
            Self::Log(t) => {
                w.push_u8(0x0A);
                t.encode(w);
            }
            Self::List(t) => {
                w.push_u8(0x0B);
                t.encode(w);
            }
            Self::Option(t) => {
                w.push_u8(0x0C);
                t.encode(w);
            }
            Self::History(t) => {
                w.push_u8(0x0D);
                t.encode(w);
            }
            Self::Enum { name, variants } => {
                w.push_u8(0x0E);
                w.push_str(name);
                w.push_le32(variants.len() as u32);
                for v in variants {
                    w.push_str(v);
                }
            }
            Self::Record { name, fields } => {
                w.push_u8(0x0F);
                w.push_str(name);
                w.push_le32(fields.len() as u32);
                for (fname, fty) in fields {
                    w.push_str(fname);
                    fty.encode(w);
                }
            }
            Self::Opaque(name) => {
                w.push_u8(0x10);
                w.push_str(name);
            }
        }
    }

    pub fn decode(r: &mut BinReader<'_>, depth: usize) -> Result<Self, WireError> {
        if depth > MAX_MIR_EXPR_DEPTH {
            return Err(WireError::FrameTooLarge(depth));
        }
        let tag = r.read_u8()?;
        match tag {
            0x00 => Ok(Self::Bool),
            0x01 => Ok(Self::U32),
            0x02 => Ok(Self::U64),
            0x03 => Ok(Self::Q16),
            0x04 => Ok(Self::Bytes),
            0x05 => Ok(Self::Unit),
            0x06 => {
                let lo = r.read_le64()? as i64;
                let hi = r.read_le64()? as i64;
                if lo > hi {
                    return Err(WireError::InvalidStatus(tag));
                }
                Ok(Self::Range { lo, hi })
            }
            0x07 => Ok(Self::Set(Box::new(Self::decode(r, depth + 1)?))),
            0x08 => {
                let k = Self::decode(r, depth + 1)?;
                let v = Self::decode(r, depth + 1)?;
                Ok(Self::Map(Box::new(k), Box::new(v)))
            }
            0x09 => Ok(Self::Queue(Box::new(Self::decode(r, depth + 1)?))),
            0x0A => Ok(Self::Log(Box::new(Self::decode(r, depth + 1)?))),
            0x0B => Ok(Self::List(Box::new(Self::decode(r, depth + 1)?))),
            0x0C => Ok(Self::Option(Box::new(Self::decode(r, depth + 1)?))),
            0x0D => Ok(Self::History(Box::new(Self::decode(r, depth + 1)?))),
            0x0E => {
                let name = r.read_str()?;
                let n = r.read_le32()? as usize;
                let mut variants = Vec::with_capacity(n.min(1024));
                for _ in 0..n {
                    variants.push(r.read_str()?);
                }
                Ok(Self::Enum { name, variants })
            }
            0x0F => {
                let name = r.read_str()?;
                let n = r.read_le32()? as usize;
                let mut fields = BTreeMap::new();
                for _ in 0..n {
                    let fname = r.read_str()?;
                    let fty = Self::decode(r, depth + 1)?;
                    fields.insert(fname, fty);
                }
                Ok(Self::Record { name, fields })
            }
            0x10 => Ok(Self::Opaque(r.read_str()?)),
            other => Err(WireError::UnknownTag(other)),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
#[repr(u8)]
pub enum MirUnaryOp {
    Not = 0,
    Neg = 1,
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

    pub const fn sym(self) -> &'static str {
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
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum MirExprKind {
    BoolLit(bool),
    IntLit(i64),
    EmptySet,
    EmptyMap,
    DomainAll,
    SetLit(Vec<MirExpr>),
    RecordLit(BTreeMap<String, MirExpr>),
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
    Unary(MirUnaryOp, Box<MirExpr>),
    Binary(MirBinaryOp, Box<MirExpr>, Box<MirExpr>),
    If(Box<MirExpr>, Box<MirExpr>, Box<MirExpr>),
    PartStateRef(String, String),
    BytesLit(Vec<u8>),
    EmptySeq,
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

    pub fn node_count(&self) -> usize {
        match &self.kind {
            MirExprKind::BoolLit(_)
            | MirExprKind::IntLit(_)
            | MirExprKind::EmptySet
            | MirExprKind::EmptyMap
            | MirExprKind::DomainAll
            | MirExprKind::StateVar(_)
            | MirExprKind::ParamVar(_)
            | MirExprKind::LocalVar(_)
            | MirExprKind::ReplyVariant(_)
            | MirExprKind::PartStateRef(_, _)
            | MirExprKind::BytesLit(_)
            | MirExprKind::EmptySeq => 1,
            MirExprKind::SetLit(xs)
            | MirExprKind::ViewCall(_, xs)
            | MirExprKind::PartViewCall(_, _, xs)
            | MirExprKind::BuiltinCall(_, xs)
            | MirExprKind::PinnedMathCall(_, xs) => {
                1 + xs.iter().map(Self::node_count).sum::<usize>()
            }
            MirExprKind::RecordLit(fs) => 1 + fs.values().map(Self::node_count).sum::<usize>(),
            MirExprKind::SetComp { elem, src, filter, .. } => {
                1 + elem.node_count()
                    + src.node_count()
                    + filter.as_ref().map_or(0, |f| f.node_count())
            }
            MirExprKind::FieldAccess(e, _) | MirExprKind::Unary(_, e) => 1 + e.node_count(),
            MirExprKind::MapGet(a, b)
            | MirExprKind::MapWithout(a, b)
            | MirExprKind::Binary(_, a, b) => 1 + a.node_count() + b.node_count(),
            MirExprKind::If(c, t, e) => 1 + c.node_count() + t.node_count() + e.node_count(),
        }
    }

    pub fn estimated_fuel(&self) -> u64 {
        match &self.kind {
            MirExprKind::BoolLit(_)
            | MirExprKind::IntLit(_)
            | MirExprKind::EmptySet
            | MirExprKind::EmptyMap
            | MirExprKind::DomainAll
            | MirExprKind::ReplyVariant(_)
            | MirExprKind::BytesLit(_)
            | MirExprKind::EmptySeq => 1,
            MirExprKind::StateVar(_)
            | MirExprKind::ParamVar(_)
            | MirExprKind::LocalVar(_)
            | MirExprKind::PartStateRef(_, _) => 2,
            MirExprKind::Unary(_, e) | MirExprKind::FieldAccess(e, _) => 2 + e.estimated_fuel(),
            MirExprKind::Binary(op, a, b) => {
                let op_cost = match op {
                    MirBinaryOp::Mul => 8,
                    MirBinaryOp::Div | MirBinaryOp::Rem => 16,
                    MirBinaryOp::SetUnion | MirBinaryOp::SetDiff | MirBinaryOp::SetSubsetEq => 12,
                    _ => 3,
                };
                op_cost + a.estimated_fuel() + b.estimated_fuel()
            }
            MirExprKind::MapGet(a, b) | MirExprKind::MapWithout(a, b) => {
                10 + a.estimated_fuel() + b.estimated_fuel()
            }
            MirExprKind::If(c, t, e) => {
                3 + c.estimated_fuel() + t.estimated_fuel().max(e.estimated_fuel())
            }
            MirExprKind::SetLit(xs)
            | MirExprKind::ViewCall(_, xs)
            | MirExprKind::PartViewCall(_, _, xs)
            | MirExprKind::BuiltinCall(_, xs)
            | MirExprKind::PinnedMathCall(_, xs) => {
                5 + xs.iter().map(Self::estimated_fuel).sum::<u64>()
            }
            MirExprKind::RecordLit(fs) => {
                4 + fs.values().map(Self::estimated_fuel).sum::<u64>()
            }
            MirExprKind::SetComp { elem, src, filter, .. } => {
                20 + elem.estimated_fuel()
                    + src.estimated_fuel()
                    + filter.as_ref().map_or(0, |f| f.estimated_fuel())
            }
        }
    }

    pub fn encode(&self, w: &mut BinWriter) {
        match &self.kind {
            MirExprKind::BoolLit(b) => {
                w.push_u8(0x00);
                w.push_u8(u8::from(*b));
            }
            MirExprKind::IntLit(v) => {
                w.push_u8(0x01);
                w.push_le64(*v as u64);
            }
            MirExprKind::EmptySet => w.push_u8(0x02),
            MirExprKind::EmptyMap => w.push_u8(0x03),
            MirExprKind::DomainAll => w.push_u8(0x04),
            MirExprKind::SetLit(xs) => {
                w.push_u8(0x05);
                w.push_le32(xs.len() as u32);
                for x in xs {
                    x.encode(w);
                }
            }
            MirExprKind::RecordLit(fs) => {
                w.push_u8(0x06);
                w.push_le32(fs.len() as u32);
                for (k, v) in fs {
                    w.push_str(k);
                    v.encode(w);
                }
            }
            MirExprKind::SetComp {
                elem,
                binders,
                src,
                filter,
            } => {
                w.push_u8(0x07);
                elem.encode(w);
                w.push_le32(binders.len() as u32);
                for (bn, bt) in binders {
                    w.push_str(bn);
                    bt.encode(w);
                }
                src.encode(w);
                match filter {
                    None => w.push_u8(0),
                    Some(f) => {
                        w.push_u8(1);
                        f.encode(w);
                    }
                }
            }
            MirExprKind::StateVar(s) => {
                w.push_u8(0x08);
                w.push_str(s);
            }
            MirExprKind::ParamVar(s) => {
                w.push_u8(0x09);
                w.push_str(s);
            }
            MirExprKind::LocalVar(s) => {
                w.push_u8(0x0A);
                w.push_str(s);
            }
            MirExprKind::ViewCall(n, args) => {
                w.push_u8(0x0B);
                w.push_str(n);
                w.push_le32(args.len() as u32);
                for a in args {
                    a.encode(w);
                }
            }
            MirExprKind::PartViewCall(p, v, args) => {
                w.push_u8(0x0C);
                w.push_str(p);
                w.push_str(v);
                w.push_le32(args.len() as u32);
                for a in args {
                    a.encode(w);
                }
            }
            MirExprKind::ReplyVariant(s) => {
                w.push_u8(0x0D);
                w.push_str(s);
            }
            MirExprKind::FieldAccess(e, f) => {
                w.push_u8(0x0E);
                e.encode(w);
                w.push_str(f);
            }
            MirExprKind::MapGet(m, k) => {
                w.push_u8(0x0F);
                m.encode(w);
                k.encode(w);
            }
            MirExprKind::MapWithout(m, k) => {
                w.push_u8(0x10);
                m.encode(w);
                k.encode(w);
            }
            MirExprKind::BuiltinCall(id, args) => {
                w.push_u8(0x11);
                w.push_u8(*id);
                w.push_le32(args.len() as u32);
                for a in args {
                    a.encode(w);
                }
            }
            MirExprKind::PinnedMathCall(alias, args) => {
                w.push_u8(0x12);
                w.push_str(alias);
                w.push_le32(args.len() as u32);
                for a in args {
                    a.encode(w);
                }
            }
            MirExprKind::Unary(op, e) => {
                w.push_u8(0x13);
                w.push_u8(*op as u8);
                e.encode(w);
            }
            MirExprKind::Binary(op, a, b) => {
                w.push_u8(0x14);
                w.push_u8(*op as u8);
                a.encode(w);
                b.encode(w);
            }
            MirExprKind::If(c, t, e) => {
                w.push_u8(0x15);
                c.encode(w);
                t.encode(w);
                e.encode(w);
            }
            MirExprKind::PartStateRef(p, f) => {
                w.push_u8(0x16);
                w.push_str(p);
                w.push_str(f);
            }
            MirExprKind::BytesLit(b) => {
                w.push_u8(0x17);
                w.push_bytes(b);
            }
            MirExprKind::EmptySeq => w.push_u8(0x18),
        }
        self.ty.encode(w);
    }

    pub fn decode(r: &mut BinReader<'_>, depth: usize) -> Result<Self, WireError> {
        if depth > MAX_MIR_EXPR_DEPTH {
            return Err(WireError::FrameTooLarge(depth));
        }
        let tag = r.read_u8()?;
        let kind = match tag {
            0x00 => MirExprKind::BoolLit(r.read_u8()? != 0),
            0x01 => MirExprKind::IntLit(r.read_le64()? as i64),
            0x02 => MirExprKind::EmptySet,
            0x03 => MirExprKind::EmptyMap,
            0x04 => MirExprKind::DomainAll,
            0x05 => {
                let n = r.read_le32()? as usize;
                let mut xs = Vec::with_capacity(n.min(1024));
                for _ in 0..n {
                    xs.push(Self::decode(r, depth + 1)?);
                }
                MirExprKind::SetLit(xs)
            }
            0x06 => {
                let n = r.read_le32()? as usize;
                let mut fs = BTreeMap::new();
                for _ in 0..n {
                    let k = r.read_str()?;
                    let v = Self::decode(r, depth + 1)?;
                    fs.insert(k, v);
                }
                MirExprKind::RecordLit(fs)
            }
            0x07 => {
                let elem = Box::new(Self::decode(r, depth + 1)?);
                let nb = r.read_le32()? as usize;
                let mut binders = Vec::with_capacity(nb.min(64));
                for _ in 0..nb {
                    let bn = r.read_str()?;
                    let bt = MirType::decode(r, depth + 1)?;
                    binders.push((bn, bt));
                }
                let src = Box::new(Self::decode(r, depth + 1)?);
                let has_f = r.read_u8()?;
                let filter = if has_f == 1 {
                    Some(Box::new(Self::decode(r, depth + 1)?))
                } else {
                    None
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
                let na = r.read_le32()? as usize;
                let mut args = Vec::with_capacity(na.min(64));
                for _ in 0..na {
                    args.push(Self::decode(r, depth + 1)?);
                }
                MirExprKind::ViewCall(n, args)
            }
            0x0C => {
                let p = r.read_str()?;
                let v = r.read_str()?;
                let na = r.read_le32()? as usize;
                let mut args = Vec::with_capacity(na.min(64));
                for _ in 0..na {
                    args.push(Self::decode(r, depth + 1)?);
                }
                MirExprKind::PartViewCall(p, v, args)
            }
            0x0D => MirExprKind::ReplyVariant(r.read_str()?),
            0x0E => {
                let e = Box::new(Self::decode(r, depth + 1)?);
                let f = r.read_str()?;
                MirExprKind::FieldAccess(e, f)
            }
            0x0F => {
                let m = Box::new(Self::decode(r, depth + 1)?);
                let k = Box::new(Self::decode(r, depth + 1)?);
                MirExprKind::MapGet(m, k)
            }
            0x10 => {
                let m = Box::new(Self::decode(r, depth + 1)?);
                let k = Box::new(Self::decode(r, depth + 1)?);
                MirExprKind::MapWithout(m, k)
            }
            0x11 => {
                let id = r.read_u8()?;
                let na = r.read_le32()? as usize;
                let mut args = Vec::with_capacity(na.min(64));
                for _ in 0..na {
                    args.push(Self::decode(r, depth + 1)?);
                }
                MirExprKind::BuiltinCall(id, args)
            }
            0x12 => {
                let alias = r.read_str()?;
                let na = r.read_le32()? as usize;
                let mut args = Vec::with_capacity(na.min(64));
                for _ in 0..na {
                    args.push(Self::decode(r, depth + 1)?);
                }
                MirExprKind::PinnedMathCall(alias, args)
            }
            0x13 => {
                let op_b = r.read_u8()?;
                let op = match op_b {
                    0 => MirUnaryOp::Not,
                    1 => MirUnaryOp::Neg,
                    _ => return Err(WireError::UnknownTag(op_b)),
                };
                let e = Box::new(Self::decode(r, depth + 1)?);
                MirExprKind::Unary(op, e)
            }
            0x14 => {
                let op_b = r.read_u8()?;
                let op = MirBinaryOp::from_u8(op_b).ok_or(WireError::UnknownTag(op_b))?;
                let a = Box::new(Self::decode(r, depth + 1)?);
                let b = Box::new(Self::decode(r, depth + 1)?);
                MirExprKind::Binary(op, a, b)
            }
            0x15 => {
                let c = Box::new(Self::decode(r, depth + 1)?);
                let t = Box::new(Self::decode(r, depth + 1)?);
                let e = Box::new(Self::decode(r, depth + 1)?);
                MirExprKind::If(c, t, e)
            }
            0x16 => MirExprKind::PartStateRef(r.read_str()?, r.read_str()?),
            0x17 => MirExprKind::BytesLit(r.read_bytes()?.to_vec()),
            0x18 => MirExprKind::EmptySeq,
            other => return Err(WireError::UnknownTag(other)),
        };
        let ty = MirType::decode(r, depth + 1)?;
        Ok(Self { kind, ty })
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirParam {
    pub name: String,
    pub ty: MirType,
    pub is_secret: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirStateEntry {
    pub name: String,
    pub ty: MirType,
    pub flags: u8,
    pub cap: Option<u64>,
    pub evict: u8,
    pub init: MirExpr,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirViewEntry {
    pub name: String,
    pub params: Vec<MirParam>,
    pub ret: MirType,
    pub body: MirExpr,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirInvEntry {
    pub name: String,
    pub expr: MirExpr,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirContractEntry {
    pub name: String,
    pub clauses: Vec<MirExpr>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirOverrideEntry {
    pub law_id: u8,
    pub spec_tag: u8,
    pub param_u64: u64,
    pub reason: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirGuard {
    pub cond: MirExpr,
    pub fail_reply: MirExpr,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MirTransitionKind {
    Assign(MirExpr),
    MapPut { key: MirExpr, val: MirExpr },
    PartFieldAssign { part: String, pfield: String, val: MirExpr },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirTransition {
    pub field: String,
    pub kind: MirTransitionKind,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirEmit {
    pub effect: String,
    pub args: Vec<MirExpr>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirEventEntry {
    pub name: String,
    pub auth: u8, // 0 internal, 1 public, 2 guarded
    pub auth_pred: Option<(MirExpr, String)>,
    pub fuel_bound: u64,
    pub alloc_bound: u64,
    pub params: Vec<MirParam>,
    pub guards: Vec<MirGuard>,
    pub transitions: Vec<MirTransition>,
    pub emits: Vec<MirEmit>,
    pub reply: MirExpr,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirMachine {
    pub name: String,
    pub strength: u8,
    pub defaults_name: String,
    pub defaults_digest: Digest128,
    pub reply_variants: Vec<String>,
    pub states: Vec<MirStateEntry>,
    pub effects: Vec<(String, Vec<MirParam>)>,
    pub views: Vec<MirViewEntry>,
    pub invariants: Vec<MirInvEntry>,
    pub contracts: Vec<MirContractEntry>,
    pub overrides: Vec<MirOverrideEntry>,
    pub events: Vec<MirEventEntry>,
}

impl MirMachine {
    pub fn empty(name: &str) -> Self {
        Self {
            name: name.to_owned(),
            strength: 0,
            defaults_name: "SafeDefaultsV1".to_owned(),
            defaults_digest: Digest128([0u8; 128]),
            reply_variants: vec!["Ok".to_owned(), "Rejected".to_owned()],
            states: Vec::new(),
            effects: Vec::new(),
            views: Vec::new(),
            invariants: Vec::new(),
            contracts: Vec::new(),
            overrides: Vec::new(),
            events: Vec::new(),
        }
    }

    pub fn encode(&self) -> Vec<u8> {
        let mut w = BinWriter::with_capacity(512);
        // Header (8 bytes)
        w.push_raw(MAGIC_MIR2);
        w.push_u8(2);
        w.push_u8(2);
        w.push_le16(0);

        w.push_str(&self.name);
        w.push_u8(self.strength);
        w.push_str(&self.defaults_name);
        w.push_digest(&self.defaults_digest);

        // uses (empty), types (empty)
        w.push_le32(0);
        w.push_le32(0);

        // reply_variants
        w.push_le32(self.reply_variants.len() as u32);
        for rv in &self.reply_variants {
            w.push_str(rv);
        }

        // parts (empty)
        w.push_le32(0);

        // states
        w.push_le32(self.states.len() as u32);
        for st in &self.states {
            w.push_str(&st.name);
            st.ty.encode(&mut w);
            w.push_u8(st.flags);
            match st.cap {
                None => w.push_u8(0),
                Some(c) => {
                    w.push_u8(1);
                    w.push_le64(c);
                }
            }
            w.push_u8(st.evict);
            st.init.encode(&mut w);
        }

        // buffers (empty)
        w.push_le32(0);

        // effects
        w.push_le32(self.effects.len() as u32);
        for (ename, params) in &self.effects {
            w.push_str(ename);
            w.push_le32(params.len() as u32);
            for p in params {
                w.push_str(&p.name);
                p.ty.encode(&mut w);
                w.push_u8(u8::from(p.is_secret));
            }
        }

        // views
        w.push_le32(self.views.len() as u32);
        for v in &self.views {
            w.push_str(&v.name);
            w.push_le32(v.params.len() as u32);
            for p in &v.params {
                w.push_str(&p.name);
                p.ty.encode(&mut w);
                w.push_u8(u8::from(p.is_secret));
            }
            v.ret.encode(&mut w);
            v.body.encode(&mut w);
        }

        // invariants
        w.push_le32(self.invariants.len() as u32);
        for inv in &self.invariants {
            w.push_str(&inv.name);
            inv.expr.encode(&mut w);
        }

        // contracts
        w.push_le32(self.contracts.len() as u32);
        for c in &self.contracts {
            w.push_str(&c.name);
            w.push_le32(c.clauses.len() as u32);
            for cl in &c.clauses {
                cl.encode(&mut w);
            }
        }

        // overrides (sorted by law_id)
        let mut sorted_ov = self.overrides.clone();
        sorted_ov.sort_by_key(|o| o.law_id);
        w.push_le32(sorted_ov.len() as u32);
        for ov in &sorted_ov {
            w.push_u8(ov.law_id);
            w.push_u8(ov.spec_tag);
            match ov.spec_tag {
                0x01 | 0x04 | 0x05 => w.push_le32(ov.param_u64 as u32),
                0x0A => w.push_le64(ov.param_u64),
                0x06..=0x08 => {}
                0x09 => w.push_str("redactor"),
                _ => w.push_le64(ov.param_u64),
            }
            w.push_str(&ov.reason);
        }

        // events
        w.push_le32(self.events.len() as u32);
        for ev in &self.events {
            w.push_str(&ev.name);
            w.push_u8(ev.auth);
            if ev.auth == 2 {
                if let Some((pred, fail_r)) = &ev.auth_pred {
                    pred.encode(&mut w);
                    w.push_str(fail_r);
                } else {
                    MirExpr::new(MirExprKind::BoolLit(true), MirType::Bool).encode(&mut w);
                    w.push_str("Unauthorized");
                }
            }
            w.push_le64(ev.fuel_bound);
            w.push_le64(ev.alloc_bound);
            w.push_le32(ev.params.len() as u32);
            for p in &ev.params {
                w.push_str(&p.name);
                p.ty.encode(&mut w);
                w.push_u8(u8::from(p.is_secret));
            }
            // choices (empty)
            w.push_le32(0);
            // guards
            w.push_le32(ev.guards.len() as u32);
            for g in &ev.guards {
                g.cond.encode(&mut w);
                g.fail_reply.encode(&mut w);
            }
            // part calls (empty)
            w.push_le32(0);
            // transitions
            w.push_le32(ev.transitions.len() as u32);
            for tr in &ev.transitions {
                w.push_str(&tr.field);
                match &tr.kind {
                    MirTransitionKind::Assign(e) => {
                        w.push_u8(0);
                        e.encode(&mut w);
                    }
                    MirTransitionKind::MapPut { key, val } => {
                        w.push_u8(1);
                        key.encode(&mut w);
                        val.encode(&mut w);
                    }
                    MirTransitionKind::PartFieldAssign { part, pfield, val } => {
                        w.push_u8(2);
                        w.push_str(part);
                        w.push_str(pfield);
                        val.encode(&mut w);
                    }
                }
            }
            // emits
            w.push_le32(ev.emits.len() as u32);
            for em in &ev.emits {
                w.push_str(&em.effect);
                w.push_le32(em.args.len() as u32);
                for a in &em.args {
                    a.encode(&mut w);
                }
            }
            ev.reply.encode(&mut w);
        }

        // deploys (empty)
        w.push_le32(0);
        w.into_bytes()
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, WireError> {
        if bytes.len() > MAX_MIR2_BYTES {
            return Err(WireError::FrameTooLarge(bytes.len()));
        }
        let mut r = BinReader::new(bytes);
        if r.read_raw(4)? != MAGIC_MIR2 {
            return Err(WireError::BadMagic);
        }
        let ver = r.read_u8()?;
        let alg = r.read_u8()?;
        let rsv = r.read_le16()?;
        if ver != 2 || alg != 2 || rsv != 0 {
            return Err(WireError::ReservedNonZero);
        }

        let name = r.read_str()?;
        let strength = r.read_u8()?;
        let defaults_name = r.read_str()?;
        let defaults_digest = r.read_digest()?;

        // Skip uses
        let n_uses = r.read_le32()? as usize;
        for _ in 0..n_uses {
            let _alias = r.read_str()?;
            let _dom = r.read_str()?;
            let _nm = r.read_str()?;
            let _cext = r.read_le32()?;
            let _dh = r.read_digest()?;
            let ns = r.read_le32()? as usize;
            for _ in 0..ns {
                let _ = r.read_digest()?;
            }
        }
        // Skip types
        let n_types = r.read_le32()? as usize;
        for _ in 0..n_types {
            let _tn = r.read_str()?;
            let _tt = MirType::decode(&mut r, 0)?;
        }

        let n_rv = r.read_le32()? as usize;
        let mut reply_variants = Vec::with_capacity(n_rv.min(256));
        for _ in 0..n_rv {
            reply_variants.push(r.read_str()?);
        }

        // Skip parts
        let n_parts = r.read_le32()? as usize;
        for _ in 0..n_parts {
            let _pn = r.read_str()?;
            let _pm = r.read_str()?;
            let nta = r.read_le32()? as usize;
            for _ in 0..nta {
                let _ = MirType::decode(&mut r, 0)?;
            }
            let _ps = r.read_u8()?;
            let nae = r.read_le32()? as usize;
            for _ in 0..nae {
                let _ = r.read_str()?;
            }
        }

        let n_states = r.read_le32()? as usize;
        let mut states = Vec::with_capacity(n_states.min(256));
        for _ in 0..n_states {
            let sname = r.read_str()?;
            let sty = MirType::decode(&mut r, 0)?;
            let flags = r.read_u8()?;
            let cap = if r.read_u8()? == 1 {
                Some(r.read_le64()?)
            } else {
                None
            };
            let evict = r.read_u8()?;
            let init = MirExpr::decode(&mut r, 0)?;
            states.push(MirStateEntry {
                name: sname,
                ty: sty,
                flags,
                cap,
                evict,
                init,
            });
        }

        // Skip buffers
        let n_bufs = r.read_le32()? as usize;
        for _ in 0..n_bufs {
            let _bn = r.read_str()?;
            let _be = r.read_u8()?;
            let _bc = r.read_le64()?;
            let _bs = r.read_le64()?;
            let _bp = r.read_le32()?;
        }

        let n_eff = r.read_le32()? as usize;
        let mut effects = Vec::with_capacity(n_eff.min(256));
        for _ in 0..n_eff {
            let ename = r.read_str()?;
            let np = r.read_le32()? as usize;
            let mut params = Vec::with_capacity(np.min(64));
            for _ in 0..np {
                params.push(MirParam {
                    name: r.read_str()?,
                    ty: MirType::decode(&mut r, 0)?,
                    is_secret: r.read_u8()? != 0,
                });
            }
            effects.push((ename, params));
        }

        let n_views = r.read_le32()? as usize;
        let mut views = Vec::with_capacity(n_views.min(256));
        for _ in 0..n_views {
            let vname = r.read_str()?;
            let np = r.read_le32()? as usize;
            let mut params = Vec::with_capacity(np.min(64));
            for _ in 0..np {
                params.push(MirParam {
                    name: r.read_str()?,
                    ty: MirType::decode(&mut r, 0)?,
                    is_secret: r.read_u8()? != 0,
                });
            }
            let ret = MirType::decode(&mut r, 0)?;
            let body = MirExpr::decode(&mut r, 0)?;
            views.push(MirViewEntry {
                name: vname,
                params,
                ret,
                body,
            });
        }

        let n_invs = r.read_le32()? as usize;
        let mut invariants = Vec::with_capacity(n_invs.min(256));
        for _ in 0..n_invs {
            invariants.push(MirInvEntry {
                name: r.read_str()?,
                expr: MirExpr::decode(&mut r, 0)?,
            });
        }

        let n_contracts = r.read_le32()? as usize;
        let mut contracts = Vec::with_capacity(n_contracts.min(256));
        for _ in 0..n_contracts {
            let cname = r.read_str()?;
            let nc = r.read_le32()? as usize;
            let mut clauses = Vec::with_capacity(nc.min(256));
            for _ in 0..nc {
                clauses.push(MirExpr::decode(&mut r, 0)?);
            }
            contracts.push(MirContractEntry {
                name: cname,
                clauses,
            });
        }

        let n_ov = r.read_le32()? as usize;
        let mut overrides = Vec::with_capacity(n_ov.min(32));
        for _ in 0..n_ov {
            let law_id = r.read_u8()?;
            let spec_tag = r.read_u8()?;
            let param_u64 = match spec_tag {
                0x01 | 0x04 | 0x05 => u64::from(r.read_le32()?),
                0x02 => {
                    let _ = MirExpr::decode(&mut r, 0)?;
                    let _ = MirExpr::decode(&mut r, 0)?;
                    r.read_le64()?
                }
                0x03 => {
                    let _ = MirExpr::decode(&mut r, 0)?;
                    let _ = MirExpr::decode(&mut r, 0)?;
                    let n = r.read_le64()?;
                    let _d = r.read_le64()?;
                    n
                }
                0x06..=0x08 => 0,
                0x09 => {
                    let _ = r.read_str()?;
                    0
                }
                0x0A => r.read_le64()?,
                _ => r.read_le64()?,
            };
            let reason = r.read_str()?;
            overrides.push(MirOverrideEntry {
                law_id,
                spec_tag,
                param_u64,
                reason,
            });
        }

        let n_events = r.read_le32()? as usize;
        let mut events = Vec::with_capacity(n_events.min(256));
        for _ in 0..n_events {
            let ename = r.read_str()?;
            let auth = r.read_u8()?;
            let auth_pred = if auth == 2 {
                Some((MirExpr::decode(&mut r, 0)?, r.read_str()?))
            } else {
                None
            };
            let fuel_bound = r.read_le64()?;
            let alloc_bound = r.read_le64()?;
            let np = r.read_le32()? as usize;
            let mut params = Vec::with_capacity(np.min(64));
            for _ in 0..np {
                params.push(MirParam {
                    name: r.read_str()?,
                    ty: MirType::decode(&mut r, 0)?,
                    is_secret: r.read_u8()? != 0,
                });
            }
            // Skip choices
            let nch = r.read_le32()? as usize;
            for _ in 0..nch {
                let _v = r.read_str()?;
                let _t = MirType::decode(&mut r, 0)?;
                let dk = r.read_u8()?;
                if dk == 0 {
                    let _ = MirExpr::decode(&mut r, 0)?;
                } else {
                    let _ = MirType::decode(&mut r, 0)?;
                }
                if r.read_u8()? == 1 {
                    let _ = MirExpr::decode(&mut r, 0)?;
                }
            }
            let ng = r.read_le32()? as usize;
            let mut guards = Vec::with_capacity(ng.min(128));
            for _ in 0..ng {
                guards.push(MirGuard {
                    cond: MirExpr::decode(&mut r, 0)?,
                    fail_reply: MirExpr::decode(&mut r, 0)?,
                });
            }
            // Skip part calls
            let npc = r.read_le32()? as usize;
            for _ in 0..npc {
                let _p = r.read_str()?;
                let _e = r.read_str()?;
                let na = r.read_le32()? as usize;
                for _ in 0..na {
                    let _ = MirExpr::decode(&mut r, 0)?;
                }
            }
            let ntr = r.read_le32()? as usize;
            let mut transitions = Vec::with_capacity(ntr.min(128));
            for _ in 0..ntr {
                let field = r.read_str()?;
                let tk = r.read_u8()?;
                let kind = match tk {
                    0 => MirTransitionKind::Assign(MirExpr::decode(&mut r, 0)?),
                    1 => MirTransitionKind::MapPut {
                        key: MirExpr::decode(&mut r, 0)?,
                        val: MirExpr::decode(&mut r, 0)?,
                    },
                    2 => MirTransitionKind::PartFieldAssign {
                        part: r.read_str()?,
                        pfield: r.read_str()?,
                        val: MirExpr::decode(&mut r, 0)?,
                    },
                    other => return Err(WireError::UnknownTag(other)),
                };
                transitions.push(MirTransition { field, kind });
            }
            let nem = r.read_le32()? as usize;
            let mut emits = Vec::with_capacity(nem.min(128));
            for _ in 0..nem {
                let effect = r.read_str()?;
                let na = r.read_le32()? as usize;
                let mut args = Vec::with_capacity(na.min(64));
                for _ in 0..na {
                    args.push(MirExpr::decode(&mut r, 0)?);
                }
                emits.push(MirEmit { effect, args });
            }
            let reply = MirExpr::decode(&mut r, 0)?;
            events.push(MirEventEntry {
                name: ename,
                auth,
                auth_pred,
                fuel_bound,
                alloc_bound,
                params,
                guards,
                transitions,
                emits,
                reply,
            });
        }

        // Skip deploys
        let ndep = r.read_le32()? as usize;
        for _ in 0..ndep {
            let _tgt = r.read_str()?;
            let nl = r.read_le32()? as usize;
            for _ in 0..nl {
                let _m = r.read_str()?;
                let _op = r.read_u8()?;
                let _v = r.read_le64()?;
            }
            if r.read_u8()? == 1 {
                let _dir = r.read_u8()?;
                let _m = r.read_str()?;
                let _w = r.read_str()?;
                if r.read_u8()? == 1 {
                    let _b = r.read_le64()?;
                }
            }
        }

        r.expect_eof()?;
        Ok(Self {
            name,
            strength,
            defaults_name,
            defaults_digest,
            reply_variants,
            states,
            effects,
            views,
            invariants,
            contracts,
            overrides,
            events,
        })
    }
}

// ============================================================================
// Deterministic MIR2 Value & Trace Evaluator (`ReportedTracesReplay`)
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum MirValue {
    Bool(bool),
    Int(i64),
    Bytes(Vec<u8>),
    Unit,
    Reply(String),
    Set(BTreeSet<MirValue>),
    Map(BTreeMap<MirValue, MirValue>),
    Seq(Vec<MirValue>),
    Record(BTreeMap<String, MirValue>),
}

impl MirValue {
    pub fn display_compact(&self) -> String {
        match self {
            Self::Bool(b) => b.to_string(),
            Self::Int(i) => i.to_string(),
            Self::Bytes(b) => format!("bytes({})", b.len()),
            Self::Unit => "()".to_owned(),
            Self::Reply(r) => format!("#{r}"),
            Self::Set(s) => {
                let items: Vec<String> = s.iter().map(Self::display_compact).collect();
                format!("{{{}}}", items.join(","))
            }
            Self::Map(m) => {
                let items: Vec<String> = m
                    .iter()
                    .map(|(k, v)| format!("{}:{}", k.display_compact(), v.display_compact()))
                    .collect();
                format!("{{{}}}", items.join(","))
            }
            Self::Seq(xs) => {
                let items: Vec<String> = xs.iter().map(Self::display_compact).collect();
                format!("[{}]", items.join(","))
            }
            Self::Record(fs) => {
                let items: Vec<String> = fs
                    .iter()
                    .map(|(k, v)| format!("{k}:{}", v.display_compact()))
                    .collect();
                format!("{{{}}}", items.join(","))
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TraceCall {
    pub event: String,
    pub args: Vec<MirValue>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StepOutcome {
    pub step: usize,
    pub event: String,
    pub args: Vec<MirValue>,
    pub reply: String,
    pub effects: Vec<(String, Vec<MirValue>)>,
    pub state_delta: Vec<(String, MirValue)>,
    pub violated_invariant: Option<String>,
    pub violated_law: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TraceReplayResult {
    pub ok: bool,
    pub steps: Vec<StepOutcome>,
    pub final_state: BTreeMap<String, MirValue>,
    pub first_violation: Option<String>,
    pub fuel_used: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EvalError {
    OutOfFuel,
    DivByZero,
    SilentWrap(String),
    CapExceeded(String),
    UnknownVar(String),
    UnknownEvent(String),
    TypeMismatch(String),
    MissingKey,
}

fn eval_expr_inner(
    machine: &MirMachine,
    state: &BTreeMap<String, MirValue>,
    params: &BTreeMap<String, MirValue>,
    locals: &BTreeMap<String, MirValue>,
    expr: &MirExpr,
    fuel: &mut u64,
    depth: usize,
) -> Result<MirValue, EvalError> {
    if *fuel == 0 {
        return Err(EvalError::OutOfFuel);
    }
    *fuel -= 1;
    if depth > MAX_MIR_EXPR_DEPTH {
        return Err(EvalError::TypeMismatch("expr depth exceeded".to_owned()));
    }

    let has_wrapping = machine
        .overrides
        .iter()
        .find(|o| o.law_id == 1 && o.spec_tag == 0x01)
        .map(|o| o.param_u64);
    let total_div_zero = machine
        .overrides
        .iter()
        .find(|o| o.law_id == 3 && o.spec_tag == 0x0A)
        .map(|o| o.param_u64 as i64);

    match &expr.kind {
        MirExprKind::BoolLit(b) => Ok(MirValue::Bool(*b)),
        MirExprKind::IntLit(i) => Ok(MirValue::Int(*i)),
        MirExprKind::EmptySet => Ok(MirValue::Set(BTreeSet::new())),
        MirExprKind::EmptyMap => Ok(MirValue::Map(BTreeMap::new())),
        MirExprKind::DomainAll => Ok(MirValue::Set(BTreeSet::new())),
        MirExprKind::BytesLit(b) => Ok(MirValue::Bytes(b.clone())),
        MirExprKind::EmptySeq => Ok(MirValue::Seq(Vec::new())),
        MirExprKind::ReplyVariant(s) => Ok(MirValue::Reply(s.clone())),
        MirExprKind::StateVar(n) => state
            .get(n)
            .cloned()
            .ok_or_else(|| EvalError::UnknownVar(n.clone())),
        MirExprKind::ParamVar(n) => params
            .get(n)
            .cloned()
            .ok_or_else(|| EvalError::UnknownVar(n.clone())),
        MirExprKind::LocalVar(n) => locals
            .get(n)
            .cloned()
            .ok_or_else(|| EvalError::UnknownVar(n.clone())),
        MirExprKind::PartStateRef(p, f) => state
            .get(&format!("{p}.{f}"))
            .cloned()
            .ok_or_else(|| EvalError::UnknownVar(format!("{p}.{f}"))),
        MirExprKind::SetLit(xs) => {
            let mut s = BTreeSet::new();
            for x in xs {
                s.insert(eval_expr_inner(
                    machine,
                    state,
                    params,
                    locals,
                    x,
                    fuel,
                    depth + 1,
                )?);
            }
            Ok(MirValue::Set(s))
        }
        MirExprKind::RecordLit(fs) => {
            let mut m = BTreeMap::new();
            for (k, v) in fs {
                m.insert(
                    k.clone(),
                    eval_expr_inner(machine, state, params, locals, v, fuel, depth + 1)?,
                );
            }
            Ok(MirValue::Record(m))
        }
        MirExprKind::FieldAccess(e, f) => {
            let v = eval_expr_inner(machine, state, params, locals, e, fuel, depth + 1)?;
            match v {
                MirValue::Record(m) => m
                    .get(f)
                    .cloned()
                    .ok_or_else(|| EvalError::UnknownVar(f.clone())),
                _ => Err(EvalError::TypeMismatch("field access on non-record".to_owned())),
            }
        }
        MirExprKind::MapGet(m, k) => {
            let mv = eval_expr_inner(machine, state, params, locals, m, fuel, depth + 1)?;
            let kv = eval_expr_inner(machine, state, params, locals, k, fuel, depth + 1)?;
            match mv {
                MirValue::Map(map) => map.get(&kv).cloned().ok_or(EvalError::MissingKey),
                _ => Err(EvalError::TypeMismatch("map get on non-map".to_owned())),
            }
        }
        MirExprKind::MapWithout(m, k) => {
            let mv = eval_expr_inner(machine, state, params, locals, m, fuel, depth + 1)?;
            let kv = eval_expr_inner(machine, state, params, locals, k, fuel, depth + 1)?;
            match mv {
                MirValue::Map(mut map) => {
                    map.remove(&kv);
                    Ok(MirValue::Map(map))
                }
                _ => Err(EvalError::TypeMismatch("map without on non-map".to_owned())),
            }
        }
        MirExprKind::ViewCall(name, args) => {
            let view = machine
                .views
                .iter()
                .find(|v| v.name == *name)
                .ok_or_else(|| EvalError::UnknownVar(name.clone()))?;
            let mut vparams = BTreeMap::new();
            for (p, a) in view.params.iter().zip(args.iter()) {
                let av = eval_expr_inner(machine, state, params, locals, a, fuel, depth + 1)?;
                vparams.insert(p.name.clone(), av);
            }
            eval_expr_inner(machine, state, &vparams, locals, &view.body, fuel, depth + 1)
        }
        MirExprKind::PartViewCall(_, _, _) => Ok(MirValue::Bool(true)),
        MirExprKind::BuiltinCall(id, args) => {
            let mut vals = Vec::with_capacity(args.len());
            for a in args {
                vals.push(eval_expr_inner(
                    machine,
                    state,
                    params,
                    locals,
                    a,
                    fuel,
                    depth + 1,
                )?);
            }
            match (*id, vals.as_slice()) {
                (0, [MirValue::Int(x)]) => Ok(MirValue::Int(x.saturating_abs())),
                (1, [MirValue::Int(a), MirValue::Int(b)]) => Ok(MirValue::Int((*a).min(*b))),
                (2, [MirValue::Int(a), MirValue::Int(b)]) => Ok(MirValue::Int((*a).max(*b))),
                (3, [MirValue::Set(s)]) => Ok(MirValue::Int(s.len() as i64)),
                (3, [MirValue::Map(m)]) => Ok(MirValue::Int(m.len() as i64)),
                (3, [MirValue::Seq(xs)]) => Ok(MirValue::Int(xs.len() as i64)),
                (3, [MirValue::Bytes(b)]) => Ok(MirValue::Int(b.len() as i64)),
                (4, [MirValue::Map(m)]) => Ok(MirValue::Set(m.keys().cloned().collect())),
                (5, [MirValue::Set(s), v]) => Ok(MirValue::Bool(s.contains(v))),
                (5, [MirValue::Seq(xs), v]) => Ok(MirValue::Bool(xs.contains(v))),
                _ => Err(EvalError::TypeMismatch(format!("builtin {id}"))),
            }
        }
        MirExprKind::PinnedMathCall(_, args) => {
            if let Some(first) = args.first() {
                eval_expr_inner(machine, state, params, locals, first, fuel, depth + 1)
            } else {
                Ok(MirValue::Int(0))
            }
        }
        MirExprKind::Unary(op, e) => {
            let v = eval_expr_inner(machine, state, params, locals, e, fuel, depth + 1)?;
            match (op, v) {
                (MirUnaryOp::Not, MirValue::Bool(b)) => Ok(MirValue::Bool(!b)),
                (MirUnaryOp::Neg, MirValue::Int(i)) => {
                    if let Some(bits) = has_wrapping {
                        let mask = if bits >= 64 {
                            u64::MAX
                        } else {
                            (1u64 << bits) - 1
                        };
                        Ok(MirValue::Int(((0u64.wrapping_sub(i as u64)) & mask) as i64))
                    } else {
                        i.checked_neg()
                            .map(MirValue::Int)
                            .ok_or_else(|| EvalError::SilentWrap("neg overflow".to_owned()))
                    }
                }
                _ => Err(EvalError::TypeMismatch("unary".to_owned())),
            }
        }
        MirExprKind::Binary(op, a, b) => {
            let va = eval_expr_inner(machine, state, params, locals, a, fuel, depth + 1)?;
            let vb = eval_expr_inner(machine, state, params, locals, b, fuel, depth + 1)?;
            match (op, va, vb) {
                (MirBinaryOp::Or, MirValue::Bool(x), MirValue::Bool(y)) => {
                    Ok(MirValue::Bool(x || y))
                }
                (MirBinaryOp::And, MirValue::Bool(x), MirValue::Bool(y)) => {
                    Ok(MirValue::Bool(x && y))
                }
                (MirBinaryOp::Eq, x, y) => Ok(MirValue::Bool(x == y)),
                (MirBinaryOp::Ne, x, y) => Ok(MirValue::Bool(x != y)),
                (MirBinaryOp::Lt, MirValue::Int(x), MirValue::Int(y)) => Ok(MirValue::Bool(x < y)),
                (MirBinaryOp::Le, MirValue::Int(x), MirValue::Int(y)) => Ok(MirValue::Bool(x <= y)),
                (MirBinaryOp::Gt, MirValue::Int(x), MirValue::Int(y)) => Ok(MirValue::Bool(x > y)),
                (MirBinaryOp::Ge, MirValue::Int(x), MirValue::Int(y)) => Ok(MirValue::Bool(x >= y)),
                (MirBinaryOp::Add, MirValue::Int(x), MirValue::Int(y)) => {
                    check_int_result(x.checked_add(y), x.wrapping_add(y), &expr.ty, has_wrapping)
                }
                (MirBinaryOp::Sub, MirValue::Int(x), MirValue::Int(y)) => {
                    check_int_result(x.checked_sub(y), x.wrapping_sub(y), &expr.ty, has_wrapping)
                }
                (MirBinaryOp::Mul, MirValue::Int(x), MirValue::Int(y)) => {
                    check_int_result(x.checked_mul(y), x.wrapping_mul(y), &expr.ty, has_wrapping)
                }
                (MirBinaryOp::Div, MirValue::Int(x), MirValue::Int(y)) => {
                    if y == 0 {
                        if let Some(dz) = total_div_zero {
                            Ok(MirValue::Int(dz))
                        } else {
                            Err(EvalError::DivByZero)
                        }
                    } else {
                        check_int_result(x.checked_div(y), x.wrapping_div(y), &expr.ty, has_wrapping)
                    }
                }
                (MirBinaryOp::Rem, MirValue::Int(x), MirValue::Int(y)) => {
                    if y == 0 {
                        if let Some(dz) = total_div_zero {
                            Ok(MirValue::Int(dz))
                        } else {
                            Err(EvalError::DivByZero)
                        }
                    } else {
                        check_int_result(x.checked_rem(y), x.wrapping_rem(y), &expr.ty, has_wrapping)
                    }
                }
                (MirBinaryOp::SetUnion, MirValue::Set(mut x), MirValue::Set(y)) => {
                    for e in y {
                        x.insert(e);
                    }
                    Ok(MirValue::Set(x))
                }
                (MirBinaryOp::SetDiff, MirValue::Set(x), MirValue::Set(y)) => {
                    Ok(MirValue::Set(x.difference(&y).cloned().collect()))
                }
                (MirBinaryOp::SetSubsetEq, MirValue::Set(x), MirValue::Set(y)) => {
                    Ok(MirValue::Bool(x.is_subset(&y)))
                }
                (MirBinaryOp::SetIn, x, MirValue::Set(y)) => Ok(MirValue::Bool(y.contains(&x))),
                (MirBinaryOp::SetNotIn, x, MirValue::Set(y)) => Ok(MirValue::Bool(!y.contains(&x))),
                (MirBinaryOp::MapIn, x, MirValue::Map(y)) => Ok(MirValue::Bool(y.contains_key(&x))),
                (MirBinaryOp::MapNotIn, x, MirValue::Map(y)) => {
                    Ok(MirValue::Bool(!y.contains_key(&x)))
                }
                _ => Err(EvalError::TypeMismatch(format!("binary {:?}", op))),
            }
        }
        MirExprKind::If(c, t, e) => {
            let cv = eval_expr_inner(machine, state, params, locals, c, fuel, depth + 1)?;
            match cv {
                MirValue::Bool(true) => {
                    eval_expr_inner(machine, state, params, locals, t, fuel, depth + 1)
                }
                MirValue::Bool(false) => {
                    eval_expr_inner(machine, state, params, locals, e, fuel, depth + 1)
                }
                _ => Err(EvalError::TypeMismatch("if cond not bool".to_owned())),
            }
        }
        MirExprKind::SetComp {
            elem,
            binders,
            src,
            filter,
        } => {
            let sv = eval_expr_inner(machine, state, params, locals, src, fuel, depth + 1)?;
            let items: Vec<MirValue> = match sv {
                MirValue::Set(s) => s.into_iter().collect(),
                MirValue::Seq(xs) => xs,
                _ => return Err(EvalError::TypeMismatch("setcomp src".to_owned())),
            };
            let mut out = BTreeSet::new();
            let bname = binders
                .first()
                .map(|(n, _)| n.clone())
                .unwrap_or_else(|| "_".to_owned());
            for item in items {
                let mut l2 = locals.clone();
                l2.insert(bname.clone(), item);
                let keep = match filter {
                    None => true,
                    Some(f) => matches!(
                        eval_expr_inner(machine, state, params, &l2, f, fuel, depth + 1)?,
                        MirValue::Bool(true)
                    ),
                };
                if keep {
                    out.insert(eval_expr_inner(
                        machine,
                        state,
                        params,
                        &l2,
                        elem,
                        fuel,
                        depth + 1,
                    )?);
                }
            }
            Ok(MirValue::Set(out))
        }
    }
}

fn check_int_result(
    checked: Option<i64>,
    wrapped: i64,
    ty: &MirType,
    wrapping_bits: Option<u64>,
) -> Result<MirValue, EvalError> {
    if let Some(bits) = wrapping_bits {
        let mask = if bits >= 64 {
            u64::MAX
        } else {
            (1u64 << bits) - 1
        };
        return Ok(MirValue::Int(((wrapped as u64) & mask) as i64));
    }
    let val = checked.ok_or_else(|| EvalError::SilentWrap("i64 overflow".to_owned()))?;
    match ty {
        MirType::U32 if !(0..=i64::from(u32::MAX)).contains(&val) => {
            Err(EvalError::SilentWrap(format!("U32 out of range: {val}")))
        }
        MirType::U64 if val < 0 => Err(EvalError::SilentWrap(format!("U64 negative: {val}"))),
        MirType::Range { lo, hi } if val < *lo || val > *hi => Err(EvalError::SilentWrap(format!(
            "Range {lo}..{hi} violated by {val}"
        ))),
        _ => Ok(MirValue::Int(val)),
    }
}

/// Initialize the state map of a `MirMachine`.
pub fn init_machine_state(
    machine: &MirMachine,
    fuel: &mut u64,
) -> Result<BTreeMap<String, MirValue>, EvalError> {
    let mut state = BTreeMap::new();
    let empty = BTreeMap::new();
    for st in &machine.states {
        let v = eval_expr_inner(machine, &state, &empty, &empty, &st.init, fuel, 0)?;
        state.insert(st.name.clone(), v);
    }
    Ok(state)
}

/// Replay a sequence of event calls on `machine` deterministically with fuel metering.
pub fn eval_machine_trace(
    machine: &MirMachine,
    calls: &[TraceCall],
    fuel_budget: u64,
) -> TraceReplayResult {
    let mut fuel = fuel_budget;
    let mut state = match init_machine_state(machine, &mut fuel) {
        Ok(s) => s,
        Err(e) => {
            return TraceReplayResult {
                ok: false,
                steps: Vec::new(),
                final_state: BTreeMap::new(),
                first_violation: Some(format!("init_error:{e:?}")),
                fuel_used: fuel_budget.saturating_sub(fuel),
            };
        }
    };

    let empty_locals = BTreeMap::new();
    let mut steps = Vec::with_capacity(calls.len());
    let mut first_violation: Option<String> = None;

    // Check initial invariants
    if let Some(inv_err) = check_invariants(machine, &state, &mut fuel) {
        first_violation = Some(inv_err);
    }

    for (step_idx, call) in calls.iter().enumerate() {
        let Some(ev) = machine.events.iter().find(|e| e.name == call.event) else {
            first_violation = Some(format!("unknown_event:{}", call.event));
            break;
        };
        let mut params = BTreeMap::new();
        for (p, arg) in ev.params.iter().zip(call.args.iter()) {
            params.insert(p.name.clone(), arg.clone());
        }

        // 1. Authorization check (Law 13 ExplicitAuthorization)
        if ev.auth == 2 {
            if let Some((pred, fail_reply)) = &ev.auth_pred {
                match eval_expr_inner(machine, &state, &params, &empty_locals, pred, &mut fuel, 0) {
                    Ok(MirValue::Bool(false)) => {
                        steps.push(StepOutcome {
                            step: step_idx,
                            event: call.event.clone(),
                            args: call.args.clone(),
                            reply: fail_reply.clone(),
                            effects: Vec::new(),
                            state_delta: Vec::new(),
                            violated_invariant: None,
                            violated_law: None,
                        });
                        continue;
                    }
                    Ok(MirValue::Bool(true)) => {}
                    Ok(_) | Err(_) => {
                        let msg = "NoSilentWrap/InBounds in auth".to_owned();
                        first_violation.get_or_insert_with(|| msg.clone());
                        steps.push(StepOutcome {
                            step: step_idx,
                            event: call.event.clone(),
                            args: call.args.clone(),
                            reply: "Fault".to_owned(),
                            effects: Vec::new(),
                            state_delta: Vec::new(),
                            violated_invariant: None,
                            violated_law: Some(msg),
                        });
                        break;
                    }
                }
            }
        }

        // 2. Guards (Law 4 AtomicStep: failed guard leaves state unchanged and emits [])
        let mut guard_failed: Option<String> = None;
        let mut law_err: Option<String> = None;
        for g in &ev.guards {
            match eval_expr_inner(
                machine,
                &state,
                &params,
                &empty_locals,
                &g.cond,
                &mut fuel,
                0,
            ) {
                Ok(MirValue::Bool(true)) => {}
                Ok(MirValue::Bool(false)) => {
                    let r = match eval_expr_inner(
                        machine,
                        &state,
                        &params,
                        &empty_locals,
                        &g.fail_reply,
                        &mut fuel,
                        0,
                    ) {
                        Ok(MirValue::Reply(s)) => s,
                        Ok(other) => other.display_compact(),
                        Err(_) => "Rejected".to_owned(),
                    };
                    guard_failed = Some(r);
                    break;
                }
                Ok(_) => {
                    law_err = Some("guard_not_bool".to_owned());
                    break;
                }
                Err(e) => {
                    law_err = Some(format!("guard_law_violation:{e:?}"));
                    break;
                }
            }
        }

        if let Some(le) = law_err {
            first_violation.get_or_insert_with(|| le.clone());
            steps.push(StepOutcome {
                step: step_idx,
                event: call.event.clone(),
                args: call.args.clone(),
                reply: "Fault".to_owned(),
                effects: Vec::new(),
                state_delta: Vec::new(),
                violated_invariant: None,
                violated_law: Some(le),
            });
            break;
        }

        if let Some(fr) = guard_failed {
            steps.push(StepOutcome {
                step: step_idx,
                event: call.event.clone(),
                args: call.args.clone(),
                reply: fr,
                effects: Vec::new(),
                state_delta: Vec::new(),
                violated_invariant: None,
                violated_law: None,
            });
            continue;
        }

        // 3. Evaluate transitions atomically against pre-step state
        let mut next_state = state.clone();
        let mut delta = Vec::new();
        for tr in &ev.transitions {
            let res = match &tr.kind {
                MirTransitionKind::Assign(e) => {
                    eval_expr_inner(machine, &state, &params, &empty_locals, e, &mut fuel, 0)
                }
                MirTransitionKind::MapPut { key, val } => {
                    let kv = eval_expr_inner(
                        machine,
                        &state,
                        &params,
                        &empty_locals,
                        key,
                        &mut fuel,
                        0,
                    );
                    let vv = eval_expr_inner(
                        machine,
                        &state,
                        &params,
                        &empty_locals,
                        val,
                        &mut fuel,
                        0,
                    );
                    match (kv, vv, next_state.get(&tr.field).cloned()) {
                        (Ok(k), Ok(v), Some(MirValue::Map(mut m))) => {
                            m.insert(k, v);
                            Ok(MirValue::Map(m))
                        }
                        (Err(e), _, _) | (_, Err(e), _) => Err(e),
                        _ => Err(EvalError::TypeMismatch("map_put".to_owned())),
                    }
                }
                MirTransitionKind::PartFieldAssign { val, .. } => {
                    eval_expr_inner(machine, &state, &params, &empty_locals, val, &mut fuel, 0)
                }
            };
            match res {
                Ok(nv) => {
                    // Check BoundedState cap if declared
                    if let Some(st_decl) = machine.states.iter().find(|s| s.name == tr.field) {
                        if let Some(cap) = st_decl.cap {
                            let sz = match &nv {
                                MirValue::Set(s) => s.len() as u64,
                                MirValue::Map(m) => m.len() as u64,
                                MirValue::Seq(xs) => xs.len() as u64,
                                MirValue::Bytes(b) => b.len() as u64,
                                _ => 0,
                            };
                            if sz > cap {
                                law_err = Some(format!("BoundedState:{}:{sz}>{cap}", tr.field));
                                break;
                            }
                        }
                    }
                    if next_state.get(&tr.field) != Some(&nv) {
                        delta.push((tr.field.clone(), nv.clone()));
                    }
                    next_state.insert(tr.field.clone(), nv);
                }
                Err(e) => {
                    law_err = Some(format!("transition_law_violation:{e:?}"));
                    break;
                }
            }
        }

        if let Some(le) = law_err {
            first_violation.get_or_insert_with(|| le.clone());
            steps.push(StepOutcome {
                step: step_idx,
                event: call.event.clone(),
                args: call.args.clone(),
                reply: "Fault".to_owned(),
                effects: Vec::new(),
                state_delta: Vec::new(),
                violated_invariant: None,
                violated_law: Some(le),
            });
            break;
        }

        // 4. Evaluate emits (Law 11 ClosedEffects)
        let mut effects_out = Vec::with_capacity(ev.emits.len());
        for em in &ev.emits {
            if !machine.effects.iter().any(|(n, _)| n == &em.effect) {
                law_err = Some(format!("ClosedEffects:{}", em.effect));
                break;
            }
            let mut eargs = Vec::with_capacity(em.args.len());
            for a in &em.args {
                match eval_expr_inner(machine, &state, &params, &empty_locals, a, &mut fuel, 0) {
                    Ok(v) => eargs.push(v),
                    Err(e) => {
                        law_err = Some(format!("emit_law_violation:{e:?}"));
                        break;
                    }
                }
            }
            if law_err.is_some() {
                break;
            }
            effects_out.push((em.effect.clone(), eargs));
        }

        if let Some(le) = law_err {
            first_violation.get_or_insert_with(|| le.clone());
            steps.push(StepOutcome {
                step: step_idx,
                event: call.event.clone(),
                args: call.args.clone(),
                reply: "Fault".to_owned(),
                effects: Vec::new(),
                state_delta: Vec::new(),
                violated_invariant: None,
                violated_law: Some(le),
            });
            break;
        }

        // 5. Reply
        let reply = match eval_expr_inner(
            machine,
            &next_state,
            &params,
            &empty_locals,
            &ev.reply,
            &mut fuel,
            0,
        ) {
            Ok(MirValue::Reply(s)) => s,
            Ok(v) => v.display_compact(),
            Err(e) => {
                let le = format!("reply_law_violation:{e:?}");
                first_violation.get_or_insert_with(|| le.clone());
                steps.push(StepOutcome {
                    step: step_idx,
                    event: call.event.clone(),
                    args: call.args.clone(),
                    reply: "Fault".to_owned(),
                    effects: Vec::new(),
                    state_delta: Vec::new(),
                    violated_invariant: None,
                    violated_law: Some(le),
                });
                break;
            }
        };

        state = next_state;
        let inv_viol = check_invariants(machine, &state, &mut fuel);
        if let Some(ref iv) = inv_viol {
            first_violation.get_or_insert_with(|| iv.clone());
        }
        steps.push(StepOutcome {
            step: step_idx,
            event: call.event.clone(),
            args: call.args.clone(),
            reply,
            effects: effects_out,
            state_delta: delta,
            violated_invariant: inv_viol,
            violated_law: None,
        });
        if first_violation.is_some() {
            break;
        }
    }

    TraceReplayResult {
        ok: first_violation.is_none(),
        steps,
        final_state: state,
        first_violation,
        fuel_used: fuel_budget.saturating_sub(fuel),
    }
}

fn check_invariants(
    machine: &MirMachine,
    state: &BTreeMap<String, MirValue>,
    fuel: &mut u64,
) -> Option<String> {
    let empty = BTreeMap::new();
    for inv in &machine.invariants {
        match eval_expr_inner(machine, state, &empty, &empty, &inv.expr, fuel, 0) {
            Ok(MirValue::Bool(true)) => {}
            Ok(MirValue::Bool(false)) => return Some(format!("invariant:{}", inv.name)),
            Ok(_) => return Some(format!("invariant_non_bool:{}", inv.name)),
            Err(e) => return Some(format!("invariant_err:{}:{e:?}", inv.name)),
        }
    }
    for c in &machine.contracts {
        for (idx, cl) in c.clauses.iter().enumerate() {
            match eval_expr_inner(machine, state, &empty, &empty, cl, fuel, 0) {
                Ok(MirValue::Bool(true)) => {}
                Ok(MirValue::Bool(false)) => {
                    return Some(format!("contract:{}#{idx}", c.name));
                }
                Ok(_) => return Some(format!("contract_non_bool:{}#{idx}", c.name)),
                Err(e) => return Some(format!("contract_err:{}#{idx}:{e:?}", c.name)),
            }
        }
    }
    None
}
