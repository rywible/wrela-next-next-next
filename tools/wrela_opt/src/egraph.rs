use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use wrela_ir::{IrBinaryOp, IrExpr, IrExprKind, IrType, IrUnaryOp};
use wrela_lower::q16_mul;

pub type Id = u32;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ExprOp {
    Const(i64),
    Bool(bool),
    Var(String),
    EmptySet,
    UniverseSet,
    Singleton(Id),
    Add(Id, Id),
    Sub(Id, Id),
    Mul(Id, Id),
    BitAnd(Id, Id),
    BitOr(Id, Id),
    BitXor(Id, Id),
    Shl(Id, Id),
    Shr(Id, Id),
    SetUnion(Id, Id),
    SetInter(Id, Id),
    SetDiff(Id, Id),
    SetContains(Id, Id),
    Eq(Id, Id),
    Not(Id),
    Q16Mul(Id, Id),
    Select(Id, Id, Id),
}

impl ExprOp {
    fn map_children(&self, mut f: impl FnMut(Id) -> Id) -> Self {
        match self {
            Self::Const(v) => Self::Const(*v),
            Self::Bool(b) => Self::Bool(*b),
            Self::Var(s) => Self::Var(s.clone()),
            Self::EmptySet => Self::EmptySet,
            Self::UniverseSet => Self::UniverseSet,
            Self::Singleton(a) => Self::Singleton(f(*a)),
            Self::Add(a, b) => Self::Add(f(*a), f(*b)),
            Self::Sub(a, b) => Self::Sub(f(*a), f(*b)),
            Self::Mul(a, b) => Self::Mul(f(*a), f(*b)),
            Self::BitAnd(a, b) => Self::BitAnd(f(*a), f(*b)),
            Self::BitOr(a, b) => Self::BitOr(f(*a), f(*b)),
            Self::BitXor(a, b) => Self::BitXor(f(*a), f(*b)),
            Self::Shl(a, b) => Self::Shl(f(*a), f(*b)),
            Self::Shr(a, b) => Self::Shr(f(*a), f(*b)),
            Self::SetUnion(a, b) => Self::SetUnion(f(*a), f(*b)),
            Self::SetInter(a, b) => Self::SetInter(f(*a), f(*b)),
            Self::SetDiff(a, b) => Self::SetDiff(f(*a), f(*b)),
            Self::SetContains(a, b) => Self::SetContains(f(*a), f(*b)),
            Self::Eq(a, b) => Self::Eq(f(*a), f(*b)),
            Self::Not(a) => Self::Not(f(*a)),
            Self::Q16Mul(a, b) => Self::Q16Mul(f(*a), f(*b)),
            Self::Select(c, t, e) => Self::Select(f(*c), f(*t), f(*e)),
        }
    }

    fn children(&self) -> Vec<Id> {
        match *self {
            Self::Const(_) | Self::Bool(_) | Self::Var(_) | Self::EmptySet | Self::UniverseSet => {
                Vec::new()
            }
            Self::Singleton(a) | Self::Not(a) => vec![a],
            Self::Add(a, b)
            | Self::Sub(a, b)
            | Self::Mul(a, b)
            | Self::BitAnd(a, b)
            | Self::BitOr(a, b)
            | Self::BitXor(a, b)
            | Self::Shl(a, b)
            | Self::Shr(a, b)
            | Self::SetUnion(a, b)
            | Self::SetInter(a, b)
            | Self::SetDiff(a, b)
            | Self::SetContains(a, b)
            | Self::Eq(a, b)
            | Self::Q16Mul(a, b) => vec![a, b],
            Self::Select(c, t, e) => vec![c, t, e],
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum OptExpr {
    Const(i64),
    Bool(bool),
    Var(String),
    EmptySet,
    UniverseSet,
    Singleton(Box<OptExpr>),
    Add(Box<OptExpr>, Box<OptExpr>),
    Sub(Box<OptExpr>, Box<OptExpr>),
    Mul(Box<OptExpr>, Box<OptExpr>),
    BitAnd(Box<OptExpr>, Box<OptExpr>),
    BitOr(Box<OptExpr>, Box<OptExpr>),
    BitXor(Box<OptExpr>, Box<OptExpr>),
    Shl(Box<OptExpr>, Box<OptExpr>),
    Shr(Box<OptExpr>, Box<OptExpr>),
    SetUnion(Box<OptExpr>, Box<OptExpr>),
    SetInter(Box<OptExpr>, Box<OptExpr>),
    SetDiff(Box<OptExpr>, Box<OptExpr>),
    SetContains(Box<OptExpr>, Box<OptExpr>),
    Eq(Box<OptExpr>, Box<OptExpr>),
    Not(Box<OptExpr>),
    Q16Mul(Box<OptExpr>, Box<OptExpr>),
    Select(Box<OptExpr>, Box<OptExpr>, Box<OptExpr>),
}

impl OptExpr {
    pub fn from_ir_expr(expr: &IrExpr, views: &BTreeMap<String, IrExpr>) -> Result<Self, String> {
        match &expr.kind {
            IrExprKind::BoolLit(b) => Ok(Self::Bool(*b)),
            IrExprKind::IntLit(v) => Ok(Self::Const(*v)),
            IrExprKind::EmptySet(_) => Ok(Self::EmptySet),
            IrExprKind::DomainAll(_) => Ok(Self::UniverseSet),
            IrExprKind::SetLit(elems) => {
                if elems.is_empty() {
                    Ok(Self::EmptySet)
                } else {
                    let mut iter = elems.iter();
                    let first = Self::Singleton(Box::new(Self::from_ir_expr(
                        iter.next().unwrap(),
                        views,
                    )?));
                    let mut acc = first;
                    for e in iter {
                        let s = Self::Singleton(Box::new(Self::from_ir_expr(e, views)?));
                        acc = Self::SetUnion(Box::new(acc), Box::new(s));
                    }
                    Ok(acc)
                }
            }
            IrExprKind::StateVar(name)
            | IrExprKind::ParamVar(name)
            | IrExprKind::LocalVar(name) => Ok(Self::Var(name.clone())),
            IrExprKind::ViewCall { name, args } if args.is_empty() => {
                if let Some(body) = views.get(name) {
                    Self::from_ir_expr(body, views)
                } else {
                    Ok(Self::Var(format!("view.{name}")))
                }
            }
            IrExprKind::ViewCall { name, .. } => Ok(Self::Var(format!("view.{name}"))),
            IrExprKind::Unary { op, expr: inner } => {
                let x = Self::from_ir_expr(inner, views)?;
                match op {
                    IrUnaryOp::Not => Ok(Self::Not(Box::new(x))),
                    IrUnaryOp::Neg => Ok(Self::Sub(Box::new(Self::Const(0)), Box::new(x))),
                }
            }
            IrExprKind::Binary { op, lhs, rhs } => {
                let l = Self::from_ir_expr(lhs, views)?;
                let r = Self::from_ir_expr(rhs, views)?;
                match op {
                    IrBinaryOp::Add => Ok(Self::Add(Box::new(l), Box::new(r))),
                    IrBinaryOp::Sub => Ok(Self::Sub(Box::new(l), Box::new(r))),
                    IrBinaryOp::Mul => {
                        if matches!(expr.ty, IrType::Q16)
                            || matches!(lhs.ty, IrType::Q16)
                            || matches!(rhs.ty, IrType::Q16)
                        {
                            Ok(Self::Q16Mul(Box::new(l), Box::new(r)))
                        } else {
                            Ok(Self::Mul(Box::new(l), Box::new(r)))
                        }
                    }
                    IrBinaryOp::Eq => Ok(Self::Eq(Box::new(l), Box::new(r))),
                    IrBinaryOp::Ne => Ok(Self::Not(Box::new(Self::Eq(Box::new(l), Box::new(r))))),
                    IrBinaryOp::And => Ok(Self::BitAnd(Box::new(l), Box::new(r))),
                    IrBinaryOp::Or => Ok(Self::BitOr(Box::new(l), Box::new(r))),
                    IrBinaryOp::SetUnion => Ok(Self::SetUnion(Box::new(l), Box::new(r))),
                    IrBinaryOp::SetDiff => Ok(Self::SetDiff(Box::new(l), Box::new(r))),
                    IrBinaryOp::SetIn => Ok(Self::SetContains(Box::new(l), Box::new(r))),
                    IrBinaryOp::SetNotIn => Ok(Self::Not(Box::new(Self::SetContains(
                        Box::new(l),
                        Box::new(r),
                    )))),
                    other => Err(format!("unsupported IR binary op in e-graph: {other:?}")),
                }
            }
            IrExprKind::If {
                cond,
                then_branch,
                else_branch,
            } => Ok(Self::Select(
                Box::new(Self::from_ir_expr(cond, views)?),
                Box::new(Self::from_ir_expr(then_branch, views)?),
                Box::new(Self::from_ir_expr(else_branch, views)?),
            )),
            other => Err(format!("unsupported IR expr in e-graph: {other:?}")),
        }
    }

    pub fn eval(
        &self,
        int_env: &BTreeMap<String, i64>,
        set_env: &BTreeMap<String, u32>,
        universe_mask: u32,
    ) -> i64 {
        match self {
            Self::Const(v) => *v,
            Self::Bool(b) => i64::from(*b),
            Self::Var(name) => {
                if let Some(&v) = int_env.get(name) {
                    v
                } else if let Some(&mask) = set_env.get(name) {
                    i64::from(mask & universe_mask)
                } else {
                    0
                }
            }
            Self::EmptySet => 0,
            Self::UniverseSet => i64::from(universe_mask),
            Self::Singleton(x) => {
                let idx = x.eval(int_env, set_env, universe_mask) as u32;
                if idx < 32 {
                    i64::from((1u32 << idx) & universe_mask)
                } else {
                    0
                }
            }
            Self::Add(a, b) => (a.eval(int_env, set_env, universe_mask) as i32)
                .wrapping_add(b.eval(int_env, set_env, universe_mask) as i32)
                as i64,
            Self::Sub(a, b) => (a.eval(int_env, set_env, universe_mask) as i32)
                .wrapping_sub(b.eval(int_env, set_env, universe_mask) as i32)
                as i64,
            Self::Mul(a, b) => (a.eval(int_env, set_env, universe_mask) as i32)
                .wrapping_mul(b.eval(int_env, set_env, universe_mask) as i32)
                as i64,
            Self::BitAnd(a, b) => {
                a.eval(int_env, set_env, universe_mask) & b.eval(int_env, set_env, universe_mask)
            }
            Self::BitOr(a, b) => {
                a.eval(int_env, set_env, universe_mask) | b.eval(int_env, set_env, universe_mask)
            }
            Self::BitXor(a, b) => {
                a.eval(int_env, set_env, universe_mask) ^ b.eval(int_env, set_env, universe_mask)
            }
            Self::Shl(a, b) => {
                let lhs = a.eval(int_env, set_env, universe_mask) as i32;
                let rhs = (b.eval(int_env, set_env, universe_mask) as u32) & 31;
                lhs.wrapping_shl(rhs) as i64
            }
            Self::Shr(a, b) => {
                let lhs = a.eval(int_env, set_env, universe_mask) as i32;
                let rhs = (b.eval(int_env, set_env, universe_mask) as u32) & 31;
                lhs.wrapping_shr(rhs) as i64
            }
            Self::SetUnion(a, b) => {
                let la = a.eval(int_env, set_env, universe_mask) as u32;
                let rb = b.eval(int_env, set_env, universe_mask) as u32;
                i64::from((la | rb) & universe_mask)
            }
            Self::SetInter(a, b) => {
                let la = a.eval(int_env, set_env, universe_mask) as u32;
                let rb = b.eval(int_env, set_env, universe_mask) as u32;
                i64::from(la & rb & universe_mask)
            }
            Self::SetDiff(a, b) => {
                let la = a.eval(int_env, set_env, universe_mask) as u32;
                let rb = b.eval(int_env, set_env, universe_mask) as u32;
                i64::from((la & !rb) & universe_mask)
            }
            Self::SetContains(elem, set) => {
                let idx = elem.eval(int_env, set_env, universe_mask) as u32;
                let mask = set.eval(int_env, set_env, universe_mask) as u32;
                if idx < 32 {
                    i64::from(((mask >> idx) & 1) != 0)
                } else {
                    0
                }
            }
            Self::Eq(a, b) => i64::from(
                a.eval(int_env, set_env, universe_mask) == b.eval(int_env, set_env, universe_mask),
            ),
            Self::Not(a) => i64::from(a.eval(int_env, set_env, universe_mask) == 0),
            Self::Q16Mul(a, b) => i64::from(q16_mul(
                a.eval(int_env, set_env, universe_mask) as i32,
                b.eval(int_env, set_env, universe_mask) as i32,
            )),
            Self::Select(c, t, e) => {
                if c.eval(int_env, set_env, universe_mask) != 0 {
                    t.eval(int_env, set_env, universe_mask)
                } else {
                    e.eval(int_env, set_env, universe_mask)
                }
            }
        }
    }

    pub fn node_count(&self) -> usize {
        match self {
            Self::Const(_) | Self::Bool(_) | Self::Var(_) | Self::EmptySet | Self::UniverseSet => 1,
            Self::Singleton(a) | Self::Not(a) => 1 + a.node_count(),
            Self::Add(a, b)
            | Self::Sub(a, b)
            | Self::Mul(a, b)
            | Self::BitAnd(a, b)
            | Self::BitOr(a, b)
            | Self::BitXor(a, b)
            | Self::Shl(a, b)
            | Self::Shr(a, b)
            | Self::SetUnion(a, b)
            | Self::SetInter(a, b)
            | Self::SetDiff(a, b)
            | Self::SetContains(a, b)
            | Self::Eq(a, b)
            | Self::Q16Mul(a, b) => 1 + a.node_count() + b.node_count(),
            Self::Select(c, t, e) => 1 + c.node_count() + t.node_count() + e.node_count(),
        }
    }
}

impl fmt::Display for OptExpr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Const(v) => write!(f, "{v}"),
            Self::Bool(b) => write!(f, "{b}"),
            Self::Var(s) => write!(f, "{s}"),
            Self::EmptySet => write!(f, "{{}}"),
            Self::UniverseSet => write!(f, "U"),
            Self::Singleton(x) => write!(f, "{{{x}}}"),
            Self::Add(a, b) => write!(f, "({a} + {b})"),
            Self::Sub(a, b) => write!(f, "({a} - {b})"),
            Self::Mul(a, b) => write!(f, "({a} * {b})"),
            Self::BitAnd(a, b) => write!(f, "({a} & {b})"),
            Self::BitOr(a, b) => write!(f, "({a} | {b})"),
            Self::BitXor(a, b) => write!(f, "({a} ^ {b})"),
            Self::Shl(a, b) => write!(f, "({a} << {b})"),
            Self::Shr(a, b) => write!(f, "({a} >> {b})"),
            Self::SetUnion(a, b) => write!(f, "({a} ∪ {b})"),
            Self::SetInter(a, b) => write!(f, "({a} ∩ {b})"),
            Self::SetDiff(a, b) => write!(f, "({a} \\ {b})"),
            Self::SetContains(e, s) => write!(f, "({e} ∈ {s})"),
            Self::Eq(a, b) => write!(f, "({a} == {b})"),
            Self::Not(a) => write!(f, "¬{a}"),
            Self::Q16Mul(a, b) => write!(f, "q16_mul({a}, {b})"),
            Self::Select(c, t, e) => write!(f, "(if {c} then {t} else {e})"),
        }
    }
}

#[derive(Debug, Clone)]
pub struct EClass {
    pub id: Id,
    pub nodes: BTreeSet<ExprOp>,
    parents: Vec<(ExprOp, Id)>,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct RewriteConfig {
    pub allow_approx_q16: bool,
    pub enable_associativity: bool,
}

impl RewriteConfig {
    pub const EXACT: Self = Self {
        allow_approx_q16: false,
        enable_associativity: true,
    };

    pub const WITH_APPROX_Q16: Self = Self {
        allow_approx_q16: true,
        enable_associativity: true,
    };
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SaturationReport {
    pub iterations: usize,
    pub saturated: bool,
    pub eclass_count: usize,
    pub enode_count: usize,
    pub total_unions: usize,
}

#[derive(Debug, Clone, Default)]
pub struct EGraph {
    parents: Vec<Id>,
    classes: BTreeMap<Id, EClass>,
    hashcons: BTreeMap<ExprOp, Id>,
    pending: Vec<Id>,
}

impl EGraph {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn eclass_count(&self) -> usize {
        self.classes.len()
    }

    pub fn enode_count(&self) -> usize {
        self.classes.values().map(|c| c.nodes.len()).sum()
    }

    pub fn find(&self, mut id: Id) -> Id {
        while self.parents[id as usize] != id {
            id = self.parents[id as usize];
        }
        id
    }

    pub fn find_mut(&mut self, id: Id) -> Id {
        let root = self.find(id);
        let mut cur = id;
        while self.parents[cur as usize] != root {
            let next = self.parents[cur as usize];
            self.parents[cur as usize] = root;
            cur = next;
        }
        root
    }

    pub fn equiv(&self, a: Id, b: Id) -> bool {
        self.find(a) == self.find(b)
    }

    pub fn class(&self, id: Id) -> Option<&EClass> {
        let root = self.find(id);
        self.classes.get(&root)
    }

    pub fn add(&mut self, node: ExprOp) -> Id {
        let canon = node.map_children(|c| self.find_mut(c));
        if let Some(&id) = self.hashcons.get(&canon) {
            return self.find_mut(id);
        }
        let id = self.parents.len() as Id;
        self.parents.push(id);
        for child in canon.children() {
            if let Some(c) = self.classes.get_mut(&child) {
                c.parents.push((canon.clone(), id));
            }
        }
        let mut nodes = BTreeSet::new();
        nodes.insert(canon.clone());
        self.classes.insert(
            id,
            EClass {
                id,
                nodes,
                parents: Vec::new(),
            },
        );
        self.hashcons.insert(canon, id);
        id
    }

    pub fn add_expr(&mut self, expr: &OptExpr) -> Id {
        match expr {
            OptExpr::Const(v) => self.add(ExprOp::Const(*v)),
            OptExpr::Bool(b) => self.add(ExprOp::Bool(*b)),
            OptExpr::Var(s) => self.add(ExprOp::Var(s.clone())),
            OptExpr::EmptySet => self.add(ExprOp::EmptySet),
            OptExpr::UniverseSet => self.add(ExprOp::UniverseSet),
            OptExpr::Singleton(a) => {
                let ca = self.add_expr(a);
                self.add(ExprOp::Singleton(ca))
            }
            OptExpr::Add(a, b) => {
                let (ca, cb) = (self.add_expr(a), self.add_expr(b));
                self.add(ExprOp::Add(ca, cb))
            }
            OptExpr::Sub(a, b) => {
                let (ca, cb) = (self.add_expr(a), self.add_expr(b));
                self.add(ExprOp::Sub(ca, cb))
            }
            OptExpr::Mul(a, b) => {
                let (ca, cb) = (self.add_expr(a), self.add_expr(b));
                self.add(ExprOp::Mul(ca, cb))
            }
            OptExpr::BitAnd(a, b) => {
                let (ca, cb) = (self.add_expr(a), self.add_expr(b));
                self.add(ExprOp::BitAnd(ca, cb))
            }
            OptExpr::BitOr(a, b) => {
                let (ca, cb) = (self.add_expr(a), self.add_expr(b));
                self.add(ExprOp::BitOr(ca, cb))
            }
            OptExpr::BitXor(a, b) => {
                let (ca, cb) = (self.add_expr(a), self.add_expr(b));
                self.add(ExprOp::BitXor(ca, cb))
            }
            OptExpr::Shl(a, b) => {
                let (ca, cb) = (self.add_expr(a), self.add_expr(b));
                self.add(ExprOp::Shl(ca, cb))
            }
            OptExpr::Shr(a, b) => {
                let (ca, cb) = (self.add_expr(a), self.add_expr(b));
                self.add(ExprOp::Shr(ca, cb))
            }
            OptExpr::SetUnion(a, b) => {
                let (ca, cb) = (self.add_expr(a), self.add_expr(b));
                self.add(ExprOp::SetUnion(ca, cb))
            }
            OptExpr::SetInter(a, b) => {
                let (ca, cb) = (self.add_expr(a), self.add_expr(b));
                self.add(ExprOp::SetInter(ca, cb))
            }
            OptExpr::SetDiff(a, b) => {
                let (ca, cb) = (self.add_expr(a), self.add_expr(b));
                self.add(ExprOp::SetDiff(ca, cb))
            }
            OptExpr::SetContains(a, b) => {
                let (ca, cb) = (self.add_expr(a), self.add_expr(b));
                self.add(ExprOp::SetContains(ca, cb))
            }
            OptExpr::Eq(a, b) => {
                let (ca, cb) = (self.add_expr(a), self.add_expr(b));
                self.add(ExprOp::Eq(ca, cb))
            }
            OptExpr::Not(a) => {
                let ca = self.add_expr(a);
                self.add(ExprOp::Not(ca))
            }
            OptExpr::Q16Mul(a, b) => {
                let (ca, cb) = (self.add_expr(a), self.add_expr(b));
                self.add(ExprOp::Q16Mul(ca, cb))
            }
            OptExpr::Select(c, t, e) => {
                let (cc, ct, ce) = (self.add_expr(c), self.add_expr(t), self.add_expr(e));
                self.add(ExprOp::Select(cc, ct, ce))
            }
        }
    }

    pub fn union(&mut self, a: Id, b: Id) -> bool {
        let ra = self.find_mut(a);
        let rb = self.find_mut(b);
        if ra == rb {
            return false;
        }
        let (keep, drop_id) = if ra < rb { (ra, rb) } else { (rb, ra) };
        self.parents[drop_id as usize] = keep;
        if let Some(dropped) = self.classes.remove(&drop_id) {
            let kept = self.classes.get_mut(&keep).expect("canonical class exists");
            kept.nodes.extend(dropped.nodes);
            kept.parents.extend(dropped.parents);
        }
        self.pending.push(keep);
        true
    }

    pub fn rebuild(&mut self) {
        while !self.pending.is_empty() {
            let work: Vec<Id> = std::mem::take(&mut self.pending);
            let mut canonical_work = BTreeSet::new();
            for id in work {
                canonical_work.insert(self.find_mut(id));
            }
            for cid in canonical_work {
                self.repair(cid);
            }
        }

        // Canonicalize every class's node set and hashcons after congruence closure.
        let class_ids: Vec<Id> = self.classes.keys().copied().collect();
        let mut new_hashcons = BTreeMap::new();
        for cid in class_ids {
            let old_nodes: Vec<ExprOp> = self.classes[&cid].nodes.iter().cloned().collect();
            let mut canon_nodes = BTreeSet::new();
            for n in old_nodes {
                let cn = n.map_children(|c| self.find(c));
                new_hashcons.insert(cn.clone(), cid);
                canon_nodes.insert(cn);
            }
            if let Some(cls) = self.classes.get_mut(&cid) {
                cls.nodes = canon_nodes;
            }
        }
        self.hashcons = new_hashcons;
    }

    fn repair(&mut self, cid: Id) {
        let parents = match self.classes.get_mut(&cid) {
            Some(cls) => std::mem::take(&mut cls.parents),
            None => return,
        };
        let mut new_parents: BTreeMap<ExprOp, Id> = BTreeMap::new();
        for (p_node, p_id) in parents {
            self.hashcons.remove(&p_node);
            let canon_node = p_node.map_children(|c| self.find_mut(c));
            let canon_pid = self.find_mut(p_id);
            self.hashcons.insert(canon_node.clone(), canon_pid);
            if let Some(&prev_pid) = new_parents.get(&canon_node) {
                self.union(prev_pid, canon_pid);
            }
            let merged_pid = self.find_mut(canon_pid);
            new_parents.insert(canon_node, merged_pid);
        }
        let root = self.find_mut(cid);
        let resolved: Vec<(ExprOp, Id)> = new_parents
            .into_iter()
            .map(|(n, pid)| (n, self.find(pid)))
            .collect();
        if let Some(cls) = self.classes.get_mut(&root) {
            cls.parents.extend(resolved);
        }
    }

    fn const_val(&self, id: Id) -> Option<i64> {
        self.class(id)?.nodes.iter().find_map(|n| match *n {
            ExprOp::Const(v) => Some(v),
            _ => None,
        })
    }

    fn bool_val(&self, id: Id) -> Option<bool> {
        self.class(id)?.nodes.iter().find_map(|n| match *n {
            ExprOp::Bool(b) => Some(b),
            _ => None,
        })
    }

    fn has_empty_set(&self, id: Id) -> bool {
        self.class(id)
            .is_some_and(|c| c.nodes.contains(&ExprOp::EmptySet))
    }

    fn has_universe_set(&self, id: Id) -> bool {
        self.class(id)
            .is_some_and(|c| c.nodes.contains(&ExprOp::UniverseSet))
    }

    pub fn saturate(
        &mut self,
        cfg: RewriteConfig,
        max_iters: usize,
        max_nodes: usize,
    ) -> SaturationReport {
        let mut total_unions = 0usize;
        let mut iterations = 0usize;
        let mut saturated = false;

        for iter in 0..max_iters {
            iterations = iter + 1;
            let before_nodes = self.enode_count();
            let actions = self.collect_rewrites(cfg);

            let mut unions_this_iter = 0usize;
            for action in actions {
                if self.enode_count() >= max_nodes {
                    break;
                }
                let lhs = self.find_mut(action.lhs);
                let rhs = self.instantiate(&action.rhs);
                if self.union(lhs, rhs) {
                    unions_this_iter += 1;
                    total_unions += 1;
                }
            }
            self.rebuild();
            let after_nodes = self.enode_count();
            if unions_this_iter == 0 && after_nodes == before_nodes {
                saturated = true;
                break;
            }
            if after_nodes >= max_nodes {
                break;
            }
        }

        SaturationReport {
            iterations,
            saturated,
            eclass_count: self.eclass_count(),
            enode_count: self.enode_count(),
            total_unions,
        }
    }

    fn instantiate(&mut self, plan: &RhsPlan) -> Id {
        match plan {
            RhsPlan::Existing(id) => self.find_mut(*id),
            RhsPlan::Node(op) => self.add(op.clone()),
            RhsPlan::Build(build) => match build.as_ref() {
                BuildExpr::Add(a, b) => {
                    let (ia, ib) = (self.instantiate(a), self.instantiate(b));
                    self.add(ExprOp::Add(ia, ib))
                }
                BuildExpr::Sub(a, b) => {
                    let (ia, ib) = (self.instantiate(a), self.instantiate(b));
                    self.add(ExprOp::Sub(ia, ib))
                }
                BuildExpr::Mul(a, b) => {
                    let (ia, ib) = (self.instantiate(a), self.instantiate(b));
                    self.add(ExprOp::Mul(ia, ib))
                }
                BuildExpr::BitAnd(a, b) => {
                    let (ia, ib) = (self.instantiate(a), self.instantiate(b));
                    self.add(ExprOp::BitAnd(ia, ib))
                }
                BuildExpr::BitOr(a, b) => {
                    let (ia, ib) = (self.instantiate(a), self.instantiate(b));
                    self.add(ExprOp::BitOr(ia, ib))
                }
                BuildExpr::BitXor(a, b) => {
                    let (ia, ib) = (self.instantiate(a), self.instantiate(b));
                    self.add(ExprOp::BitXor(ia, ib))
                }
                BuildExpr::Shl(a, b) => {
                    let (ia, ib) = (self.instantiate(a), self.instantiate(b));
                    self.add(ExprOp::Shl(ia, ib))
                }
                BuildExpr::Shr(a, b) => {
                    let (ia, ib) = (self.instantiate(a), self.instantiate(b));
                    self.add(ExprOp::Shr(ia, ib))
                }
                BuildExpr::SetDiff(a, b) => {
                    let (ia, ib) = (self.instantiate(a), self.instantiate(b));
                    self.add(ExprOp::SetDiff(ia, ib))
                }
                BuildExpr::SetContains(a, b) => {
                    let (ia, ib) = (self.instantiate(a), self.instantiate(b));
                    self.add(ExprOp::SetContains(ia, ib))
                }
                BuildExpr::Not(a) => {
                    let ia = self.instantiate(a);
                    self.add(ExprOp::Not(ia))
                }
                BuildExpr::Q16Mul(a, b) => {
                    let (ia, ib) = (self.instantiate(a), self.instantiate(b));
                    self.add(ExprOp::Q16Mul(ia, ib))
                }
                BuildExpr::Select(c, t, e) => {
                    let (ic, it, ie) = (
                        self.instantiate(c),
                        self.instantiate(t),
                        self.instantiate(e),
                    );
                    self.add(ExprOp::Select(ic, it, ie))
                }
            },
        }
    }

    fn collect_rewrites(&self, cfg: RewriteConfig) -> Vec<RewriteAction> {
        let mut actions = Vec::new();
        for (&cid, cls) in &self.classes {
            for node in &cls.nodes {
                match *node {
                    ExprOp::Add(a, b) => {
                        if a != b {
                            actions.push(RewriteAction::node(cid, ExprOp::Add(b, a)));
                        }
                        if self.const_val(b) == Some(0) {
                            actions.push(RewriteAction::existing(cid, a));
                        }
                        if self.const_val(a) == Some(0) {
                            actions.push(RewriteAction::existing(cid, b));
                        }
                        if a == b {
                            // x + x <-> x << 1 and x * 2
                            actions.push(RewriteAction::build(
                                cid,
                                BuildExpr::Shl(
                                    RhsPlan::Existing(a),
                                    RhsPlan::Node(ExprOp::Const(1)),
                                ),
                            ));
                            actions.push(RewriteAction::build(
                                cid,
                                BuildExpr::Mul(
                                    RhsPlan::Existing(a),
                                    RhsPlan::Node(ExprOp::Const(2)),
                                ),
                            ));
                        }
                        if let (Some(va), Some(vb)) = (self.const_val(a), self.const_val(b)) {
                            let folded = (va as i32).wrapping_add(vb as i32) as i64;
                            actions.push(RewriteAction::node(cid, ExprOp::Const(folded)));
                        }
                        if cfg.enable_associativity {
                            if let Some(ac) = self.class(a) {
                                for an in &ac.nodes {
                                    if let ExprOp::Add(x, y) = *an {
                                        actions.push(RewriteAction::build(
                                            cid,
                                            BuildExpr::Add(
                                                RhsPlan::Existing(x),
                                                RhsPlan::Build(Box::new(BuildExpr::Add(
                                                    RhsPlan::Existing(y),
                                                    RhsPlan::Existing(b),
                                                ))),
                                            ),
                                        ));
                                    }
                                }
                            }
                        }
                        // Approximate Q16 hoisting (ONLY when explicit AccuracyContract permits!)
                        if cfg.allow_approx_q16 {
                            if let (Some(ac), Some(bc)) = (self.class(a), self.class(b)) {
                                for an in &ac.nodes {
                                    if let ExprOp::Q16Mul(x, dt1) = *an {
                                        for bn in &bc.nodes {
                                            if let ExprOp::Q16Mul(y, dt2) = *bn {
                                                if dt1 == dt2 {
                                                    actions.push(RewriteAction::build(
                                                        cid,
                                                        BuildExpr::Q16Mul(
                                                            RhsPlan::Build(Box::new(
                                                                BuildExpr::Add(
                                                                    RhsPlan::Existing(x),
                                                                    RhsPlan::Existing(y),
                                                                ),
                                                            )),
                                                            RhsPlan::Existing(dt1),
                                                        ),
                                                    ));
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                    ExprOp::Sub(a, b) => {
                        if self.const_val(b) == Some(0) {
                            actions.push(RewriteAction::existing(cid, a));
                        }
                        if a == b {
                            actions.push(RewriteAction::node(cid, ExprOp::Const(0)));
                        }
                        if let (Some(va), Some(vb)) = (self.const_val(a), self.const_val(b)) {
                            let folded = (va as i32).wrapping_sub(vb as i32) as i64;
                            actions.push(RewriteAction::node(cid, ExprOp::Const(folded)));
                        }
                        if cfg.allow_approx_q16 {
                            if let (Some(ac), Some(bc)) = (self.class(a), self.class(b)) {
                                for an in &ac.nodes {
                                    if let ExprOp::Q16Mul(x, dt1) = *an {
                                        for bn in &bc.nodes {
                                            if let ExprOp::Q16Mul(y, dt2) = *bn {
                                                if dt1 == dt2 {
                                                    actions.push(RewriteAction::build(
                                                        cid,
                                                        BuildExpr::Q16Mul(
                                                            RhsPlan::Build(Box::new(
                                                                BuildExpr::Sub(
                                                                    RhsPlan::Existing(x),
                                                                    RhsPlan::Existing(y),
                                                                ),
                                                            )),
                                                            RhsPlan::Existing(dt1),
                                                        ),
                                                    ));
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                    ExprOp::Mul(a, b) => {
                        if a != b {
                            actions.push(RewriteAction::node(cid, ExprOp::Mul(b, a)));
                        }
                        if self.const_val(b) == Some(1) {
                            actions.push(RewriteAction::existing(cid, a));
                        }
                        if self.const_val(a) == Some(1) {
                            actions.push(RewriteAction::existing(cid, b));
                        }
                        if self.const_val(b) == Some(0) || self.const_val(a) == Some(0) {
                            actions.push(RewriteAction::node(cid, ExprOp::Const(0)));
                        }
                        if let Some(shift) = match self.const_val(b) {
                            Some(2) => Some(1i64),
                            Some(4) => Some(2),
                            Some(8) => Some(3),
                            Some(16) => Some(4),
                            _ => None,
                        } {
                            actions.push(RewriteAction::build(
                                cid,
                                BuildExpr::Shl(
                                    RhsPlan::Existing(a),
                                    RhsPlan::Node(ExprOp::Const(shift)),
                                ),
                            ));
                            if shift == 1 {
                                actions.push(RewriteAction::node(cid, ExprOp::Add(a, a)));
                            }
                        }
                        if let (Some(va), Some(vb)) = (self.const_val(a), self.const_val(b)) {
                            let folded = (va as i32).wrapping_mul(vb as i32) as i64;
                            actions.push(RewriteAction::node(cid, ExprOp::Const(folded)));
                        }
                        if cfg.enable_associativity {
                            if let Some(ac) = self.class(a) {
                                for an in &ac.nodes {
                                    if let ExprOp::Mul(x, y) = *an {
                                        actions.push(RewriteAction::build(
                                            cid,
                                            BuildExpr::Mul(
                                                RhsPlan::Existing(x),
                                                RhsPlan::Build(Box::new(BuildExpr::Mul(
                                                    RhsPlan::Existing(y),
                                                    RhsPlan::Existing(b),
                                                ))),
                                            ),
                                        ));
                                    }
                                }
                            }
                        }
                    }
                    ExprOp::BitAnd(a, b) => {
                        if a != b {
                            actions.push(RewriteAction::node(cid, ExprOp::BitAnd(b, a)));
                        }
                        if self.const_val(b) == Some(0) || self.const_val(a) == Some(0) {
                            actions.push(RewriteAction::node(cid, ExprOp::Const(0)));
                        }
                        if a == b {
                            actions.push(RewriteAction::existing(cid, a));
                        }
                        // (x & m) & m = x & m
                        if let Some(ac) = self.class(a) {
                            for an in &ac.nodes {
                                if let ExprOp::BitAnd(x, m) = *an {
                                    if m == b {
                                        actions.push(RewriteAction::existing(cid, a));
                                    } else if cfg.enable_associativity {
                                        actions.push(RewriteAction::build(
                                            cid,
                                            BuildExpr::BitAnd(
                                                RhsPlan::Existing(x),
                                                RhsPlan::Build(Box::new(BuildExpr::BitAnd(
                                                    RhsPlan::Existing(m),
                                                    RhsPlan::Existing(b),
                                                ))),
                                            ),
                                        ));
                                    }
                                }
                            }
                        }
                        if let (Some(va), Some(vb)) = (self.const_val(a), self.const_val(b)) {
                            actions.push(RewriteAction::node(cid, ExprOp::Const(va & vb)));
                        }
                    }
                    ExprOp::BitOr(a, b) => {
                        if a != b {
                            actions.push(RewriteAction::node(cid, ExprOp::BitOr(b, a)));
                        }
                        if self.const_val(b) == Some(0) {
                            actions.push(RewriteAction::existing(cid, a));
                        }
                        if a == b {
                            actions.push(RewriteAction::existing(cid, a));
                        }
                        if let Some(ac) = self.class(a) {
                            for an in &ac.nodes {
                                if let ExprOp::BitOr(x, m) = *an {
                                    if m == b {
                                        actions.push(RewriteAction::existing(cid, a));
                                    } else if cfg.enable_associativity {
                                        actions.push(RewriteAction::build(
                                            cid,
                                            BuildExpr::BitOr(
                                                RhsPlan::Existing(x),
                                                RhsPlan::Build(Box::new(BuildExpr::BitOr(
                                                    RhsPlan::Existing(m),
                                                    RhsPlan::Existing(b),
                                                ))),
                                            ),
                                        ));
                                    }
                                }
                            }
                        }
                        if let (Some(va), Some(vb)) = (self.const_val(a), self.const_val(b)) {
                            actions.push(RewriteAction::node(cid, ExprOp::Const(va | vb)));
                        }
                    }
                    ExprOp::BitXor(a, b) => {
                        if a != b {
                            actions.push(RewriteAction::node(cid, ExprOp::BitXor(b, a)));
                        }
                        if a == b {
                            actions.push(RewriteAction::node(cid, ExprOp::Const(0)));
                        }
                        if self.const_val(b) == Some(0) {
                            actions.push(RewriteAction::existing(cid, a));
                        }
                        if cfg.enable_associativity {
                            if let Some(ac) = self.class(a) {
                                for an in &ac.nodes {
                                    if let ExprOp::BitXor(x, y) = *an {
                                        actions.push(RewriteAction::build(
                                            cid,
                                            BuildExpr::BitXor(
                                                RhsPlan::Existing(x),
                                                RhsPlan::Build(Box::new(BuildExpr::BitXor(
                                                    RhsPlan::Existing(y),
                                                    RhsPlan::Existing(b),
                                                ))),
                                            ),
                                        ));
                                    }
                                }
                            }
                        }
                        if let (Some(va), Some(vb)) = (self.const_val(a), self.const_val(b)) {
                            actions.push(RewriteAction::node(cid, ExprOp::Const(va ^ vb)));
                        }
                    }
                    ExprOp::Shl(a, b) => {
                        if self.const_val(b) == Some(0) {
                            actions.push(RewriteAction::existing(cid, a));
                        }
                        if self.const_val(b) == Some(1) {
                            actions.push(RewriteAction::node(cid, ExprOp::Add(a, a)));
                            actions.push(RewriteAction::build(
                                cid,
                                BuildExpr::Mul(
                                    RhsPlan::Existing(a),
                                    RhsPlan::Node(ExprOp::Const(2)),
                                ),
                            ));
                        }
                        if let Some(mul_c) = match self.const_val(b) {
                            Some(2) => Some(4i64),
                            Some(3) => Some(8),
                            Some(4) => Some(16),
                            _ => None,
                        } {
                            actions.push(RewriteAction::build(
                                cid,
                                BuildExpr::Mul(
                                    RhsPlan::Existing(a),
                                    RhsPlan::Node(ExprOp::Const(mul_c)),
                                ),
                            ));
                        }
                        if let (Some(va), Some(vb)) = (self.const_val(a), self.const_val(b)) {
                            let folded = (va as i32).wrapping_shl((vb as u32) & 31) as i64;
                            actions.push(RewriteAction::node(cid, ExprOp::Const(folded)));
                        }
                    }
                    ExprOp::Shr(a, b) => {
                        if self.const_val(b) == Some(0) {
                            actions.push(RewriteAction::existing(cid, a));
                        }
                        if let (Some(va), Some(vb)) = (self.const_val(a), self.const_val(b)) {
                            let folded = (va as i32).wrapping_shr((vb as u32) & 31) as i64;
                            actions.push(RewriteAction::node(cid, ExprOp::Const(folded)));
                        }
                    }
                    ExprOp::SetUnion(a, b) => {
                        if a != b {
                            actions.push(RewriteAction::node(cid, ExprOp::SetUnion(b, a)));
                        }
                        if self.has_empty_set(b) {
                            actions.push(RewriteAction::existing(cid, a));
                        }
                        if self.has_empty_set(a) {
                            actions.push(RewriteAction::existing(cid, b));
                        }
                        if a == b {
                            actions.push(RewriteAction::existing(cid, a));
                        }
                    }
                    ExprOp::SetInter(a, b) => {
                        if a != b {
                            actions.push(RewriteAction::node(cid, ExprOp::SetInter(b, a)));
                        }
                        if self.has_empty_set(a) || self.has_empty_set(b) {
                            actions.push(RewriteAction::node(cid, ExprOp::EmptySet));
                        }
                        if a == b {
                            actions.push(RewriteAction::existing(cid, a));
                        }
                        // (U - S) ∩ {x} <-> if !(x in S) then {x} else {}
                        if let (Some(ac), Some(bc)) = (self.class(a), self.class(b)) {
                            for an in &ac.nodes {
                                if let ExprOp::SetDiff(u, s) = *an {
                                    if self.has_universe_set(u) {
                                        for bn in &bc.nodes {
                                            if let ExprOp::Singleton(x) = *bn {
                                                actions.push(RewriteAction::build(
                                                    cid,
                                                    BuildExpr::Select(
                                                        RhsPlan::Build(Box::new(BuildExpr::Not(
                                                            RhsPlan::Build(Box::new(
                                                                BuildExpr::SetContains(
                                                                    RhsPlan::Existing(x),
                                                                    RhsPlan::Existing(s),
                                                                ),
                                                            )),
                                                        ))),
                                                        RhsPlan::Existing(b),
                                                        RhsPlan::Node(ExprOp::EmptySet),
                                                    ),
                                                ));
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                    ExprOp::SetDiff(a, b) => {
                        if self.has_empty_set(b) {
                            actions.push(RewriteAction::existing(cid, a));
                        }
                        if a == b {
                            actions.push(RewriteAction::node(cid, ExprOp::EmptySet));
                        }
                        // (S ∪ {x}) \ {x} = S \ {x}
                        if let (Some(ac), Some(bc)) = (self.class(a), self.class(b)) {
                            for bn in &bc.nodes {
                                if let ExprOp::Singleton(x) = *bn {
                                    for an in &ac.nodes {
                                        if let ExprOp::SetUnion(s, u_rhs) = *an {
                                            if u_rhs == b
                                                || self.class(u_rhs).is_some_and(|c| {
                                                    c.nodes.contains(&ExprOp::Singleton(x))
                                                })
                                            {
                                                actions.push(RewriteAction::build(
                                                    cid,
                                                    BuildExpr::SetDiff(
                                                        RhsPlan::Existing(s),
                                                        RhsPlan::Existing(b),
                                                    ),
                                                ));
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                    ExprOp::SetContains(elem, set) => {
                        if self.has_empty_set(set) {
                            actions.push(RewriteAction::node(cid, ExprOp::Bool(false)));
                        }
                        if self.has_universe_set(set) {
                            actions.push(RewriteAction::node(cid, ExprOp::Bool(true)));
                        }
                        if let Some(sc) = self.class(set) {
                            for sn in &sc.nodes {
                                match *sn {
                                    // x in (U - S) <-> !(x in S)
                                    ExprOp::SetDiff(u, s) if self.has_universe_set(u) => {
                                        actions.push(RewriteAction::build(
                                            cid,
                                            BuildExpr::Not(RhsPlan::Build(Box::new(
                                                BuildExpr::SetContains(
                                                    RhsPlan::Existing(elem),
                                                    RhsPlan::Existing(s),
                                                ),
                                            ))),
                                        ));
                                    }
                                    // x in ((U - S) ∩ {x}) <-> !(x in S)
                                    ExprOp::SetInter(lhs, rhs) => {
                                        let match_pair = |diff_id: Id, sing_id: Id| {
                                            let has_sing = self.class(sing_id).is_some_and(|c| {
                                                c.nodes.contains(&ExprOp::Singleton(elem))
                                            });
                                            if !has_sing {
                                                return None;
                                            }
                                            self.class(diff_id)?.nodes.iter().find_map(|dn| {
                                                match *dn {
                                                    ExprOp::SetDiff(u, s)
                                                        if self.has_universe_set(u) =>
                                                    {
                                                        Some(s)
                                                    }
                                                    _ => None,
                                                }
                                            })
                                        };
                                        if let Some(s) =
                                            match_pair(lhs, rhs).or_else(|| match_pair(rhs, lhs))
                                        {
                                            actions.push(RewriteAction::build(
                                                cid,
                                                BuildExpr::Not(RhsPlan::Build(Box::new(
                                                    BuildExpr::SetContains(
                                                        RhsPlan::Existing(elem),
                                                        RhsPlan::Existing(s),
                                                    ),
                                                ))),
                                            ));
                                        }
                                    }
                                    // x in {y} <-> (x == y)
                                    ExprOp::Singleton(y) => {
                                        actions.push(RewriteAction::node(cid, ExprOp::Eq(elem, y)));
                                    }
                                    _ => {}
                                }
                            }
                        }
                    }
                    ExprOp::Eq(a, b) => {
                        if a != b {
                            actions.push(RewriteAction::node(cid, ExprOp::Eq(b, a)));
                        }
                        if a == b {
                            actions.push(RewriteAction::node(cid, ExprOp::Bool(true)));
                        }
                        if let (Some(va), Some(vb)) = (self.const_val(a), self.const_val(b)) {
                            actions.push(RewriteAction::node(cid, ExprOp::Bool(va == vb)));
                        }
                    }
                    ExprOp::Not(a) => {
                        if let Some(bv) = self.bool_val(a) {
                            actions.push(RewriteAction::node(cid, ExprOp::Bool(!bv)));
                        }
                        if let Some(ac) = self.class(a) {
                            for an in &ac.nodes {
                                if let ExprOp::Not(inner) = *an {
                                    actions.push(RewriteAction::existing(cid, inner));
                                }
                            }
                        }
                    }
                    ExprOp::Q16Mul(a, b) => {
                        if a != b {
                            actions.push(RewriteAction::node(cid, ExprOp::Q16Mul(b, a)));
                        }
                        if self.const_val(b) == Some(0) || self.const_val(a) == Some(0) {
                            actions.push(RewriteAction::node(cid, ExprOp::Const(0)));
                        }
                        if self.const_val(b) == Some(65_536) {
                            actions.push(RewriteAction::existing(cid, a));
                        }
                        if self.const_val(a) == Some(65_536) {
                            actions.push(RewriteAction::existing(cid, b));
                        }
                        // Exact Q16 power-of-two fractional shifts: ((x as i64 * (1 << (16 - k))) >> 16) == x >>s k
                        if let Some(shift) = match self.const_val(b) {
                            Some(32_768) => Some(1i64),
                            Some(16_384) => Some(2),
                            Some(8_192) => Some(3),
                            Some(4_096) => Some(4),
                            Some(2_048) => Some(5),
                            _ => None,
                        } {
                            actions.push(RewriteAction::build(
                                cid,
                                BuildExpr::Shr(
                                    RhsPlan::Existing(a),
                                    RhsPlan::Node(ExprOp::Const(shift)),
                                ),
                            ));
                        }
                        if let (Some(va), Some(vb)) = (self.const_val(a), self.const_val(b)) {
                            let folded = i64::from(q16_mul(va as i32, vb as i32));
                            actions.push(RewriteAction::node(cid, ExprOp::Const(folded)));
                        }
                    }
                    ExprOp::Select(c, t, e) => {
                        if t == e {
                            actions.push(RewriteAction::existing(cid, t));
                        }
                        if let Some(bv) = self.bool_val(c) {
                            actions.push(RewriteAction::existing(cid, if bv { t } else { e }));
                        }
                    }
                    ExprOp::Const(_)
                    | ExprOp::Bool(_)
                    | ExprOp::Var(_)
                    | ExprOp::EmptySet
                    | ExprOp::UniverseSet
                    | ExprOp::Singleton(_) => {}
                }
            }
        }
        actions
    }
}

struct RewriteAction {
    lhs: Id,
    rhs: RhsPlan,
}

impl RewriteAction {
    fn existing(lhs: Id, target: Id) -> Self {
        Self {
            lhs,
            rhs: RhsPlan::Existing(target),
        }
    }
    fn node(lhs: Id, op: ExprOp) -> Self {
        Self {
            lhs,
            rhs: RhsPlan::Node(op),
        }
    }
    fn build(lhs: Id, b: BuildExpr) -> Self {
        Self {
            lhs,
            rhs: RhsPlan::Build(Box::new(b)),
        }
    }
}

enum RhsPlan {
    Existing(Id),
    Node(ExprOp),
    Build(Box<BuildExpr>),
}

enum BuildExpr {
    Add(RhsPlan, RhsPlan),
    Sub(RhsPlan, RhsPlan),
    Mul(RhsPlan, RhsPlan),
    BitAnd(RhsPlan, RhsPlan),
    BitOr(RhsPlan, RhsPlan),
    BitXor(RhsPlan, RhsPlan),
    Shl(RhsPlan, RhsPlan),
    Shr(RhsPlan, RhsPlan),
    SetDiff(RhsPlan, RhsPlan),
    SetContains(RhsPlan, RhsPlan),
    Not(RhsPlan),
    Q16Mul(RhsPlan, RhsPlan),
    Select(RhsPlan, RhsPlan, RhsPlan),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExprCostModel {
    pub name: String,
    pub leaf_cost: u64,
    pub add_cost: u64,
    pub sub_cost: u64,
    pub mul_cost: u64,
    pub bit_op_cost: u64,
    pub shift_cost: u64,
    pub set_op_cost: u64,
    pub set_contains_cost: u64,
    pub eq_cost: u64,
    pub not_cost: u64,
    pub q16_mul_cost: u64,
    pub select_cost: u64,
}

impl ExprCostModel {
    pub fn latency_shift_friendly() -> Self {
        Self {
            name: "latency_shift_friendly".to_owned(),
            leaf_cost: 1,
            add_cost: 3,
            sub_cost: 3,
            mul_cost: 8,
            bit_op_cost: 1,
            shift_cost: 1,
            set_op_cost: 10,
            set_contains_cost: 2,
            eq_cost: 2,
            not_cost: 1,
            q16_mul_cost: 18,
            select_cost: 4,
        }
    }

    pub fn mul_friendly() -> Self {
        Self {
            name: "mul_friendly".to_owned(),
            leaf_cost: 1,
            add_cost: 5,
            sub_cost: 5,
            mul_cost: 1,
            bit_op_cost: 2,
            shift_cost: 9,
            set_op_cost: 10,
            set_contains_cost: 2,
            eq_cost: 2,
            not_cost: 1,
            q16_mul_cost: 6,
            select_cost: 4,
        }
    }

    pub fn code_size_compact() -> Self {
        Self {
            name: "code_size_compact".to_owned(),
            leaf_cost: 1,
            add_cost: 1,
            sub_cost: 1,
            mul_cost: 3,
            bit_op_cost: 1,
            shift_cost: 3,
            set_op_cost: 6,
            set_contains_cost: 2,
            eq_cost: 1,
            not_cost: 1,
            q16_mul_cost: 14,
            select_cost: 3,
        }
    }

    pub fn op_cost(&self, op: &ExprOp) -> u64 {
        let base = match op {
            ExprOp::Const(_)
            | ExprOp::Bool(_)
            | ExprOp::Var(_)
            | ExprOp::EmptySet
            | ExprOp::UniverseSet => self.leaf_cost,
            ExprOp::Singleton(_) => self.set_op_cost,
            ExprOp::Add(_, _) => self.add_cost,
            ExprOp::Sub(_, _) => self.sub_cost,
            ExprOp::Mul(_, _) => self.mul_cost,
            ExprOp::BitAnd(_, _) | ExprOp::BitOr(_, _) | ExprOp::BitXor(_, _) => self.bit_op_cost,
            ExprOp::Shl(_, _) | ExprOp::Shr(_, _) => self.shift_cost,
            ExprOp::SetUnion(_, _) | ExprOp::SetInter(_, _) | ExprOp::SetDiff(_, _) => {
                self.set_op_cost
            }
            ExprOp::SetContains(_, _) => self.set_contains_cost,
            ExprOp::Eq(_, _) => self.eq_cost,
            ExprOp::Not(_) => self.not_cost,
            ExprOp::Q16Mul(_, _) => self.q16_mul_cost,
            ExprOp::Select(_, _, _) => self.select_cost,
        };
        base.max(1)
    }
}

pub fn extract_best(
    egraph: &EGraph,
    root: Id,
    model: &ExprCostModel,
) -> Result<(u64, OptExpr), String> {
    let root = egraph.find(root);
    let mut best: BTreeMap<Id, (u64, ExprOp)> = BTreeMap::new();

    // Fixpoint bottom-up extraction (deterministic over BTreeMap & BTreeSet).
    let max_rounds = egraph.eclass_count().saturating_mul(4).max(8);
    for _ in 0..max_rounds {
        let mut changed = false;
        for (&cid, cls) in &egraph.classes {
            for node in &cls.nodes {
                let mut total = model.op_cost(node);
                let mut all_ready = true;
                for child in node.children() {
                    let croot = egraph.find(child);
                    if let Some(&(ccost, _)) = best.get(&croot) {
                        total = total.saturating_add(ccost);
                    } else {
                        all_ready = false;
                        break;
                    }
                }
                if !all_ready {
                    continue;
                }
                let replace = match best.get(&cid) {
                    None => true,
                    Some((cur_cost, cur_node)) => {
                        total < *cur_cost || (total == *cur_cost && node < cur_node)
                    }
                };
                if replace {
                    best.insert(cid, (total, node.clone()));
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }

    let (root_cost, _) = best
        .get(&root)
        .ok_or_else(|| format!("root e-class {root} has no extractable finite expression"))?;
    let mut visiting = BTreeSet::new();
    let expr = rebuild_expr(egraph, root, &best, &mut visiting)?;
    Ok((*root_cost, expr))
}

fn rebuild_expr(
    egraph: &EGraph,
    id: Id,
    best: &BTreeMap<Id, (u64, ExprOp)>,
    visiting: &mut BTreeSet<Id>,
) -> Result<OptExpr, String> {
    let root = egraph.find(id);
    if !visiting.insert(root) {
        return Err(format!("cycle detected while extracting e-class {root}"));
    }
    let (_, op) = best
        .get(&root)
        .ok_or_else(|| format!("missing best op for e-class {root}"))?;
    let expr = match op {
        ExprOp::Const(v) => OptExpr::Const(*v),
        ExprOp::Bool(b) => OptExpr::Bool(*b),
        ExprOp::Var(s) => OptExpr::Var(s.clone()),
        ExprOp::EmptySet => OptExpr::EmptySet,
        ExprOp::UniverseSet => OptExpr::UniverseSet,
        ExprOp::Singleton(a) => {
            OptExpr::Singleton(Box::new(rebuild_expr(egraph, *a, best, visiting)?))
        }
        ExprOp::Add(a, b) => OptExpr::Add(
            Box::new(rebuild_expr(egraph, *a, best, visiting)?),
            Box::new(rebuild_expr(egraph, *b, best, visiting)?),
        ),
        ExprOp::Sub(a, b) => OptExpr::Sub(
            Box::new(rebuild_expr(egraph, *a, best, visiting)?),
            Box::new(rebuild_expr(egraph, *b, best, visiting)?),
        ),
        ExprOp::Mul(a, b) => OptExpr::Mul(
            Box::new(rebuild_expr(egraph, *a, best, visiting)?),
            Box::new(rebuild_expr(egraph, *b, best, visiting)?),
        ),
        ExprOp::BitAnd(a, b) => OptExpr::BitAnd(
            Box::new(rebuild_expr(egraph, *a, best, visiting)?),
            Box::new(rebuild_expr(egraph, *b, best, visiting)?),
        ),
        ExprOp::BitOr(a, b) => OptExpr::BitOr(
            Box::new(rebuild_expr(egraph, *a, best, visiting)?),
            Box::new(rebuild_expr(egraph, *b, best, visiting)?),
        ),
        ExprOp::BitXor(a, b) => OptExpr::BitXor(
            Box::new(rebuild_expr(egraph, *a, best, visiting)?),
            Box::new(rebuild_expr(egraph, *b, best, visiting)?),
        ),
        ExprOp::Shl(a, b) => OptExpr::Shl(
            Box::new(rebuild_expr(egraph, *a, best, visiting)?),
            Box::new(rebuild_expr(egraph, *b, best, visiting)?),
        ),
        ExprOp::Shr(a, b) => OptExpr::Shr(
            Box::new(rebuild_expr(egraph, *a, best, visiting)?),
            Box::new(rebuild_expr(egraph, *b, best, visiting)?),
        ),
        ExprOp::SetUnion(a, b) => OptExpr::SetUnion(
            Box::new(rebuild_expr(egraph, *a, best, visiting)?),
            Box::new(rebuild_expr(egraph, *b, best, visiting)?),
        ),
        ExprOp::SetInter(a, b) => OptExpr::SetInter(
            Box::new(rebuild_expr(egraph, *a, best, visiting)?),
            Box::new(rebuild_expr(egraph, *b, best, visiting)?),
        ),
        ExprOp::SetDiff(a, b) => OptExpr::SetDiff(
            Box::new(rebuild_expr(egraph, *a, best, visiting)?),
            Box::new(rebuild_expr(egraph, *b, best, visiting)?),
        ),
        ExprOp::SetContains(a, b) => OptExpr::SetContains(
            Box::new(rebuild_expr(egraph, *a, best, visiting)?),
            Box::new(rebuild_expr(egraph, *b, best, visiting)?),
        ),
        ExprOp::Eq(a, b) => OptExpr::Eq(
            Box::new(rebuild_expr(egraph, *a, best, visiting)?),
            Box::new(rebuild_expr(egraph, *b, best, visiting)?),
        ),
        ExprOp::Not(a) => OptExpr::Not(Box::new(rebuild_expr(egraph, *a, best, visiting)?)),
        ExprOp::Q16Mul(a, b) => OptExpr::Q16Mul(
            Box::new(rebuild_expr(egraph, *a, best, visiting)?),
            Box::new(rebuild_expr(egraph, *b, best, visiting)?),
        ),
        ExprOp::Select(c, t, e) => OptExpr::Select(
            Box::new(rebuild_expr(egraph, *c, best, visiting)?),
            Box::new(rebuild_expr(egraph, *t, best, visiting)?),
            Box::new(rebuild_expr(egraph, *e, best, visiting)?),
        ),
    };
    visiting.remove(&root);
    Ok(expr)
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;
    use std::path::PathBuf;

    use wrela_ir::compile_wrela_file;
    use wrela_lower::q16_mul;

    use super::{extract_best, EGraph, ExprCostModel, OptExpr, RewriteConfig};

    #[test]
    fn algebraic_and_bitwise_identities_saturate_and_preserve_semantics() {
        // ((x + 0) * 1) + ((y ^ y) + ((a & 15) & 15))  ==>  x + (a & 15)
        let expr = OptExpr::Add(
            Box::new(OptExpr::Mul(
                Box::new(OptExpr::Add(
                    Box::new(OptExpr::Var("x".into())),
                    Box::new(OptExpr::Const(0)),
                )),
                Box::new(OptExpr::Const(1)),
            )),
            Box::new(OptExpr::Add(
                Box::new(OptExpr::BitXor(
                    Box::new(OptExpr::Var("y".into())),
                    Box::new(OptExpr::Var("y".into())),
                )),
                Box::new(OptExpr::BitAnd(
                    Box::new(OptExpr::BitAnd(
                        Box::new(OptExpr::Var("a".into())),
                        Box::new(OptExpr::Const(15)),
                    )),
                    Box::new(OptExpr::Const(15)),
                )),
            )),
        );

        let mut eg = EGraph::new();
        let root = eg.add_expr(&expr);
        let rep = eg.saturate(RewriteConfig::EXACT, 16, 4000);
        assert!(rep.total_unions > 0);

        let (_, best) = extract_best(&eg, root, &ExprCostModel::latency_shift_friendly())
            .expect("extract simplified");
        assert!(
            best.node_count() < expr.node_count(),
            "simplified `{best}` should have fewer nodes than `{expr}`"
        );
        assert_eq!(best.node_count(), 5); // Add(Var(x), BitAnd(Var(a), Const(15)))

        let empty_sets = BTreeMap::new();
        for x in [-17, 0, 5, 42] {
            for y in [-3, 0, 99] {
                for a in [0, 7, 255, -1] {
                    let mut env = BTreeMap::new();
                    env.insert("x".into(), x);
                    env.insert("y".into(), y);
                    env.insert("a".into(), a);
                    assert_eq!(
                        expr.eval(&env, &empty_sets, 0xf),
                        best.eval(&env, &empty_sets, 0xf)
                    );
                }
            }
        }
    }

    #[test]
    fn set_algebra_identities_and_seats_ir_guard_simplify_soundly() {
        // 1. Seats `.wrela` guard: `s in free` (where `view free = Seat.all - taken`) -> `!(s in taken)`
        let seats_path =
            PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../archive/machines/seats.wrela");
        let prog = compile_wrela_file(&seats_path).expect("compile seats");
        let seats = &prog.machines["Seats"];
        let mut views = BTreeMap::new();
        for v in &seats.views {
            views.insert(v.name.clone(), v.body.clone());
        }
        let guard_opt = OptExpr::from_ir_expr(&seats.events[0].guards[0].cond, &views)
            .expect("lower seats guard to OptExpr");

        let mut eg = EGraph::new();
        let root = eg.add_expr(&guard_opt);
        let rep = eg.saturate(RewriteConfig::EXACT, 12, 2000);
        assert!(rep.saturated);
        let (_, best) = extract_best(&eg, root, &ExprCostModel::latency_shift_friendly())
            .expect("extract seats guard");
        assert_eq!(
            best,
            OptExpr::Not(Box::new(OptExpr::SetContains(
                Box::new(OptExpr::Var("s".into())),
                Box::new(OptExpr::Var("taken".into())),
            )))
        );

        // Exhaustively verify equivalence over all 16 masks x 4 seats!
        for mask in 0..16u32 {
            for s in 0..4i64 {
                let mut int_env = BTreeMap::new();
                int_env.insert("s".into(), s);
                let mut set_env = BTreeMap::new();
                set_env.insert("taken".into(), mask);
                assert_eq!(
                    guard_opt.eval(&int_env, &set_env, 0xF),
                    best.eval(&int_env, &set_env, 0xF)
                );
            }
        }

        // 2. `x in ((U - S) ∩ {x})` -> `!(x in S)` and `(S ∪ {x}) \ {x}` -> `S \ {x}` and `S \ {}` -> `S`
        let inter_expr = OptExpr::SetContains(
            Box::new(OptExpr::Var("x".into())),
            Box::new(OptExpr::SetInter(
                Box::new(OptExpr::SetDiff(
                    Box::new(OptExpr::UniverseSet),
                    Box::new(OptExpr::Var("S".into())),
                )),
                Box::new(OptExpr::Singleton(Box::new(OptExpr::Var("x".into())))),
            )),
        );
        let mut eg2 = EGraph::new();
        let r2 = eg2.add_expr(&inter_expr);
        eg2.saturate(RewriteConfig::EXACT, 12, 2000);
        let (_, b2) =
            extract_best(&eg2, r2, &ExprCostModel::latency_shift_friendly()).expect("extract inter");
        assert_eq!(
            b2,
            OptExpr::Not(Box::new(OptExpr::SetContains(
                Box::new(OptExpr::Var("x".into())),
                Box::new(OptExpr::Var("S".into())),
            )))
        );

        let union_diff = OptExpr::SetDiff(
            Box::new(OptExpr::SetUnion(
                Box::new(OptExpr::SetDiff(
                    Box::new(OptExpr::Var("S".into())),
                    Box::new(OptExpr::EmptySet),
                )),
                Box::new(OptExpr::Singleton(Box::new(OptExpr::Var("x".into())))),
            )),
            Box::new(OptExpr::Singleton(Box::new(OptExpr::Var("x".into())))),
        );
        let mut eg3 = EGraph::new();
        let r3 = eg3.add_expr(&union_diff);
        eg3.saturate(RewriteConfig::EXACT, 12, 2000);
        let (_, b3) = extract_best(&eg3, r3, &ExprCostModel::latency_shift_friendly())
            .expect("extract union_diff");
        assert_eq!(
            b3,
            OptExpr::SetDiff(
                Box::new(OptExpr::Var("S".into())),
                Box::new(OptExpr::Singleton(Box::new(OptExpr::Var("x".into())))),
            )
        );
    }

    #[test]
    fn q16_exact_strength_reduction_and_contract_gated_approx_hoisting() {
        // Exact Q16 rewrite: q16_mul(v, 2048) == v >>s 5 (exact for all i32!)
        let q16_step = OptExpr::Q16Mul(
            Box::new(OptExpr::Var("v".into())),
            Box::new(OptExpr::Const(2048)),
        );
        let mut eg = EGraph::new();
        let r = eg.add_expr(&q16_step);
        eg.saturate(RewriteConfig::EXACT, 8, 1000);
        let (_, best) =
            extract_best(&eg, r, &ExprCostModel::latency_shift_friendly()).expect("extract q16");
        assert_eq!(
            best,
            OptExpr::Shr(
                Box::new(OptExpr::Var("v".into())),
                Box::new(OptExpr::Const(5)),
            )
        );
        let empty_sets = BTreeMap::new();
        for v in [i32::MIN, -100_001, -33, -1, 0, 1, 31, 32, 65536, i32::MAX] {
            let mut env = BTreeMap::new();
            env.insert("v".into(), i64::from(v));
            assert_eq!(
                q16_step.eval(&env, &empty_sets, 0),
                best.eval(&env, &empty_sets, 0)
            );
            assert_eq!(best.eval(&env, &empty_sets, 0), i64::from(q16_mul(v, 2048)));
        }

        // Contract-gated approximate hoisting: q16_mul(a, dt) + q16_mul(b, dt) -> q16_mul(a + b, dt)
        let two_muls = OptExpr::Add(
            Box::new(OptExpr::Q16Mul(
                Box::new(OptExpr::Var("a".into())),
                Box::new(OptExpr::Var("dt".into())),
            )),
            Box::new(OptExpr::Q16Mul(
                Box::new(OptExpr::Var("b".into())),
                Box::new(OptExpr::Var("dt".into())),
            )),
        );
        let factored = OptExpr::Q16Mul(
            Box::new(OptExpr::Add(
                Box::new(OptExpr::Var("a".into())),
                Box::new(OptExpr::Var("b".into())),
            )),
            Box::new(OptExpr::Var("dt".into())),
        );

        let mut eg_exact = EGraph::new();
        let r_exact = eg_exact.add_expr(&two_muls);
        let f_exact = eg_exact.add_expr(&factored);
        eg_exact.saturate(RewriteConfig::EXACT, 8, 2000);
        assert!(
            !eg_exact.equiv(r_exact, f_exact),
            "exact mode (epsilon == 0) MUST NOT apply approximate Q16 factoring"
        );

        let mut eg_approx = EGraph::new();
        let r_approx = eg_approx.add_expr(&two_muls);
        let f_approx = eg_approx.add_expr(&factored);
        eg_approx.saturate(RewriteConfig::WITH_APPROX_Q16, 8, 2000);
        assert!(
            eg_approx.equiv(r_approx, f_approx),
            "explicit AccuracyContract mode MUST enable Q16 hoisting rewrite"
        );
        let (_, best_approx) = extract_best(
            &eg_approx,
            r_approx,
            &ExprCostModel::latency_shift_friendly(),
        )
        .expect("extract hoisted q16");
        assert!(
            matches!(best_approx, OptExpr::Q16Mul(_, _)),
            "expected single hoisted Q16Mul, got {best_approx}"
        );
    }

    #[test]
    fn cost_guided_extraction_returns_different_asts_under_different_cost_weights() {
        let expr = OptExpr::Mul(
            Box::new(OptExpr::Var("x".into())),
            Box::new(OptExpr::Const(2)),
        );
        let mut eg = EGraph::new();
        let root = eg.add_expr(&expr);
        eg.saturate(RewriteConfig::EXACT, 10, 1000);

        let (_, shift_ast) = extract_best(&eg, root, &ExprCostModel::latency_shift_friendly())
            .expect("extract shift");
        let (_, mul_ast) =
            extract_best(&eg, root, &ExprCostModel::mul_friendly()).expect("extract mul");
        let (_, compact_ast) =
            extract_best(&eg, root, &ExprCostModel::code_size_compact()).expect("extract compact");

        assert_eq!(
            shift_ast,
            OptExpr::Shl(
                Box::new(OptExpr::Var("x".into())),
                Box::new(OptExpr::Const(1)),
            )
        );
        assert!(matches!(mul_ast, OptExpr::Mul(_, _)));
        assert_eq!(
            compact_ast,
            OptExpr::Add(
                Box::new(OptExpr::Var("x".into())),
                Box::new(OptExpr::Var("x".into())),
            )
        );
        assert_ne!(shift_ast, mul_ast);
        assert_ne!(shift_ast, compact_ast);
        assert_ne!(mul_ast, compact_ast);
    }
}
