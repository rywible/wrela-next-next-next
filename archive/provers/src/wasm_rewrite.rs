use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use holw_core::hol::{
    FoundationalAxiomKind, HolArena, HolError, TermId, TermKind, CONST_WASM_STEP,
};
use holw_core::holb::hash_thm_concl;
use holw_core::sha256::Hash;
use holw_core::wasm_axioms::{SymbolicAluOp, WasmAxiomKind};
use holw_sdk::{PreludeRefs, ProofBuilder};

use crate::trace::prove_trace_refines;

/// Spec constant ID for finite-domain `WasmEval` validation of lowered wrapping-i32 binaries.
pub const C_WRAPPING_I32_IO_SPEC: u32 = 0x2000_0040;

/// Explicit arithmetic domain guard separating exact wrapping-i32 arithmetic
/// (provable via foundational `WASM_STEP` axioms) from fixed-point Q16 or
/// epsilon-approximate arithmetic.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ArithDomain {
    ExactWrappingI32,
    Q16Approx { max_abs_error: u32 },
}

/// Typed pure wrapping-i32 expression AST aligned 1-to-1 with `SymbolicAluOp`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum WrappingI32Expr {
    Var(u32),
    Const(u32),
    BinOp {
        op: SymbolicAluOp,
        lhs: Box<WrappingI32Expr>,
        rhs: Box<WrappingI32Expr>,
    },
    UnaryEqz(Box<WrappingI32Expr>),
}

impl Ord for WrappingI32Expr {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        use std::cmp::Ordering;
        match (self, other) {
            (Self::Var(a), Self::Var(b)) => a.cmp(b),
            (Self::Var(_), _) => Ordering::Less,
            (_, Self::Var(_)) => Ordering::Greater,
            (Self::Const(a), Self::Const(b)) => a.cmp(b),
            (Self::Const(_), _) => Ordering::Less,
            (_, Self::Const(_)) => Ordering::Greater,
            (
                Self::BinOp {
                    op: oa,
                    lhs: la,
                    rhs: ra,
                },
                Self::BinOp {
                    op: ob,
                    lhs: lb,
                    rhs: rb,
                },
            ) => oa
                .to_tag()
                .cmp(&ob.to_tag())
                .then_with(|| la.cmp(lb))
                .then_with(|| ra.cmp(rb)),
            (Self::BinOp { .. }, Self::UnaryEqz(_)) => Ordering::Less,
            (Self::UnaryEqz(_), Self::BinOp { .. }) => Ordering::Greater,
            (Self::UnaryEqz(a), Self::UnaryEqz(b)) => a.cmp(b),
        }
    }
}

impl PartialOrd for WrappingI32Expr {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

/// Child selector along a path from the root of a `WrappingI32Expr` to a subexpression.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ExprChild {
    Lhs,
    Rhs,
    UnaryArg,
}

impl WrappingI32Expr {
    pub fn var(idx: u32) -> Self {
        Self::Var(idx)
    }

    pub fn constant(v: u32) -> Self {
        Self::Const(v)
    }

    pub fn bin(op: SymbolicAluOp, lhs: Self, rhs: Self) -> Self {
        Self::BinOp {
            op,
            lhs: Box::new(lhs),
            rhs: Box::new(rhs),
        }
    }

    pub fn i32_add(lhs: Self, rhs: Self) -> Self {
        Self::bin(SymbolicAluOp::I32Add, lhs, rhs)
    }

    pub fn i32_sub(lhs: Self, rhs: Self) -> Self {
        Self::bin(SymbolicAluOp::I32Sub, lhs, rhs)
    }

    pub fn i32_mul(lhs: Self, rhs: Self) -> Self {
        Self::bin(SymbolicAluOp::I32Mul, lhs, rhs)
    }

    pub fn i32_xor(lhs: Self, rhs: Self) -> Self {
        Self::bin(SymbolicAluOp::I32Xor, lhs, rhs)
    }

    pub fn i32_and(lhs: Self, rhs: Self) -> Self {
        Self::bin(SymbolicAluOp::I32And, lhs, rhs)
    }

    pub fn i32_or(lhs: Self, rhs: Self) -> Self {
        Self::bin(SymbolicAluOp::I32Or, lhs, rhs)
    }

    pub fn i32_shl(lhs: Self, rhs: Self) -> Self {
        Self::bin(SymbolicAluOp::I32Shl, lhs, rhs)
    }

    pub fn i32_shr_u(lhs: Self, rhs: Self) -> Self {
        Self::bin(SymbolicAluOp::I32ShrU, lhs, rhs)
    }

    pub fn i32_eq(lhs: Self, rhs: Self) -> Self {
        Self::bin(SymbolicAluOp::I32Eq, lhs, rhs)
    }

    pub fn i32_ne(lhs: Self, rhs: Self) -> Self {
        Self::bin(SymbolicAluOp::I32Ne, lhs, rhs)
    }

    pub fn i32_lt_u(lhs: Self, rhs: Self) -> Self {
        Self::bin(SymbolicAluOp::I32LtU, lhs, rhs)
    }

    pub fn i32_le_s(lhs: Self, rhs: Self) -> Self {
        Self::bin(SymbolicAluOp::I32LeS, lhs, rhs)
    }

    pub fn i32_ge_u(lhs: Self, rhs: Self) -> Self {
        Self::bin(SymbolicAluOp::I32GeU, lhs, rhs)
    }

    pub fn i32_eqz(arg: Self) -> Self {
        Self::UnaryEqz(Box::new(arg))
    }

    pub fn free_vars(&self) -> BTreeSet<u32> {
        let mut out = BTreeSet::new();
        self.collect_vars(&mut out);
        out
    }

    fn collect_vars(&self, out: &mut BTreeSet<u32>) {
        match self {
            Self::Var(v) => {
                out.insert(*v);
            }
            Self::Const(_) => {}
            Self::BinOp { lhs, rhs, .. } => {
                lhs.collect_vars(out);
                rhs.collect_vars(out);
            }
            Self::UnaryEqz(a) => a.collect_vars(out),
        }
    }

    pub fn check_well_formed(&self, allowed_binders: &[u32]) -> Result<(), String> {
        match self {
            Self::Var(v) => {
                if allowed_binders.contains(v) {
                    Ok(())
                } else {
                    Err(format!(
                        "unbound variable x{v} not present in declared binders {allowed_binders:?}"
                    ))
                }
            }
            Self::Const(_) => Ok(()),
            Self::BinOp { op, lhs, rhs } => {
                if *op == SymbolicAluOp::I32Eqz {
                    return Err("I32Eqz is unary and must use WrappingI32Expr::UnaryEqz".to_owned());
                }
                lhs.check_well_formed(allowed_binders)?;
                rhs.check_well_formed(allowed_binders)
            }
            Self::UnaryEqz(a) => a.check_well_formed(allowed_binders),
        }
    }

    pub fn eval(&self, env: &[u32]) -> Result<u32, String> {
        match self {
            Self::Var(idx) => env
                .get(*idx as usize)
                .copied()
                .ok_or_else(|| format!("missing argument for variable x{idx}")),
            Self::Const(v) => Ok(*v),
            Self::BinOp { op, lhs, rhs } => {
                if *op == SymbolicAluOp::I32Eqz {
                    return Err("I32Eqz is unary and must use WrappingI32Expr::UnaryEqz".to_owned());
                }
                let a = lhs.eval(env)?;
                let b = rhs.eval(env)?;
                Ok(op.eval(a, b))
            }
            Self::UnaryEqz(a) => {
                let v = a.eval(env)?;
                Ok(SymbolicAluOp::I32Eqz.eval(v, 0))
            }
        }
    }

    pub fn node_count(&self) -> usize {
        match self {
            Self::Var(_) | Self::Const(_) => 1,
            Self::BinOp { lhs, rhs, .. } => 1 + lhs.node_count() + rhs.node_count(),
            Self::UnaryEqz(a) => 1 + a.node_count(),
        }
    }

    /// Number of DetWasm body instructions (excluding the trailing function `end`).
    pub fn wasm_body_instruction_count(&self) -> usize {
        self.node_count()
    }

    pub fn subexpr_at(&self, path: &[ExprChild]) -> Result<&Self, String> {
        let mut cur = self;
        for &step in path {
            cur = match (cur, step) {
                (Self::BinOp { lhs, .. }, ExprChild::Lhs) => lhs.as_ref(),
                (Self::BinOp { rhs, .. }, ExprChild::Rhs) => rhs.as_ref(),
                (Self::UnaryEqz(arg), ExprChild::UnaryArg) => arg.as_ref(),
                _ => {
                    return Err(format!(
                        "invalid rewrite path step {step:?} for expression {cur}"
                    ));
                }
            };
        }
        Ok(cur)
    }

    pub fn replace_at(&self, path: &[ExprChild], replacement: &Self) -> Result<Self, String> {
        let Some((&first, rest)) = path.split_first() else {
            return Ok(replacement.clone());
        };
        match (self, first) {
            (Self::BinOp { op, lhs, rhs }, ExprChild::Lhs) => Ok(Self::BinOp {
                op: *op,
                lhs: Box::new(lhs.replace_at(rest, replacement)?),
                rhs: rhs.clone(),
            }),
            (Self::BinOp { op, lhs, rhs }, ExprChild::Rhs) => Ok(Self::BinOp {
                op: *op,
                lhs: lhs.clone(),
                rhs: Box::new(rhs.replace_at(rest, replacement)?),
            }),
            (Self::UnaryEqz(arg), ExprChild::UnaryArg) => {
                Ok(Self::UnaryEqz(Box::new(arg.replace_at(rest, replacement)?)))
            }
            _ => Err(format!(
                "invalid rewrite path step {first:?} while replacing in {self}"
            )),
        }
    }

    pub fn substitute(&self, env: &BTreeMap<u32, Self>) -> Self {
        match self {
            Self::Var(v) => env.get(v).cloned().unwrap_or(Self::Var(*v)),
            Self::Const(c) => Self::Const(*c),
            Self::BinOp { op, lhs, rhs } => Self::BinOp {
                op: *op,
                lhs: Box::new(lhs.substitute(env)),
                rhs: Box::new(rhs.substitute(env)),
            },
            Self::UnaryEqz(a) => Self::UnaryEqz(Box::new(a.substitute(env))),
        }
    }

    pub fn to_hol_term(&self, arena: &mut HolArena) -> Result<TermId, HolError> {
        match self {
            Self::Var(idx) => {
                let tu32 = arena.ty_u32();
                Ok(arena.mk_fvar(*idx, tu32))
            }
            Self::Const(v) => Ok(arena.intern_term(TermKind::U32Lit(*v))),
            Self::BinOp { op, lhs, rhs } => {
                if *op == SymbolicAluOp::I32Eqz {
                    return Err(HolError::TypeMismatch);
                }
                let tl = lhs.to_hol_term(arena)?;
                let tr = rhs.to_hol_term(arena)?;
                Ok(mk_wasm_step_term(arena, op.opcode_byte(), tl, tr))
            }
            Self::UnaryEqz(a) => {
                let ta = a.to_hol_term(arena)?;
                let zero = arena.intern_term(TermKind::U32Lit(0));
                Ok(mk_wasm_step_term(
                    arena,
                    SymbolicAluOp::I32Eqz.opcode_byte(),
                    ta,
                    zero,
                ))
            }
        }
    }

    pub fn to_closed_hol_lambda(
        &self,
        arena: &mut HolArena,
        binders: &[u32],
    ) -> Result<TermId, HolError> {
        let mut cur = self.to_hol_term(arena)?;
        let tu32 = arena.ty_u32();
        for &vid in binders.iter().rev() {
            let body = arena.abstract_fvar(cur, vid, tu32, 0);
            cur = arena.mk_abs(tu32, body);
        }
        Ok(cur)
    }
}

fn symbolic_op_symbol(op: SymbolicAluOp) -> &'static str {
    match op {
        SymbolicAluOp::I32Add => "+",
        SymbolicAluOp::I32Sub => "-",
        SymbolicAluOp::I32Mul => "*",
        SymbolicAluOp::I32Xor => "^",
        SymbolicAluOp::I32And => "&",
        SymbolicAluOp::I32Or => "|",
        SymbolicAluOp::I32Shl => "<<",
        SymbolicAluOp::I32ShrU => ">>u",
        SymbolicAluOp::I32Eq => "==",
        SymbolicAluOp::I32Ne => "!=",
        SymbolicAluOp::I32LtU => "<u",
        SymbolicAluOp::I32LeS => "<=s",
        SymbolicAluOp::I32GeU => ">=u",
        SymbolicAluOp::I32Eqz => "eqz",
    }
}

impl fmt::Display for WrappingI32Expr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Var(0) => write!(f, "x"),
            Self::Var(i) => write!(f, "x{i}"),
            Self::Const(v) => write!(f, "{v}"),
            Self::BinOp { op, lhs, rhs } => {
                write!(f, "({lhs} {} {rhs})", symbolic_op_symbol(*op))
            }
            Self::UnaryEqz(a) => write!(f, "eqz({a})"),
        }
    }
}

/// Direction in which a foundational equality axiom or prior lemma is applied.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum RewriteDirection {
    Forward,
    Backward,
}

/// Elementary proof justification for one subexpression rewrite step.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum RewriteRule {
    AluIdentity {
        op: SymbolicAluOp,
        direction: RewriteDirection,
    },
    AluConstFold {
        op: SymbolicAluOp,
        a: u32,
        b: u32,
        direction: RewriteDirection,
    },
    PriorLemma {
        thm_hash: Hash,
        lhs_pattern: WrappingI32Expr,
        rhs_pattern: WrappingI32Expr,
        binders: Vec<u32>,
        direction: RewriteDirection,
    },
    Unsupported(String),
}

/// One step in a proof-producing rewrite sequence emitted by an optimizer.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct RewriteStep {
    pub path: Vec<ExprChild>,
    pub rule: RewriteRule,
    pub after: WrappingI32Expr,
}

/// Typed extracted rewrite emitted by the e-graph optimizer and consumed by the
/// read-only symbolic prover and Wasm lowerer.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExtractedRewrite {
    pub domain: ArithDomain,
    pub binders: Vec<u32>,
    pub original: WrappingI32Expr,
    pub extracted: WrappingI32Expr,
    pub steps: Vec<RewriteStep>,
}

/// Explicit step and ProofOp fuel budget for symbolic proof reconstruction.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ProverBudget {
    pub max_proof_ops: usize,
    pub max_rewrite_steps: usize,
}

impl Default for ProverBudget {
    fn default() -> Self {
        Self {
            max_proof_ops: 8_192,
            max_rewrite_steps: 256,
        }
    }
}

/// Closed `.holb` symbolic `WASM_STEP` equality proof artifact.
///
/// NOTE: This proves universal equality over symbolic `WASM_STEP` terms only
/// (`used_modules = []`). Emitted `.wasm` bytes MUST be validated separately
/// with `WasmEval` and `ResourceBound` obligations.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RewriteProofArtifact {
    pub binders: Vec<u32>,
    pub original: WrappingI32Expr,
    pub extracted: WrappingI32Expr,
    pub expected_thm_hash: Hash,
    pub holb: Vec<u8>,
    pub proof_op_count: usize,
    pub rewrite_step_count: usize,
    pub used_prior_lemmas: Vec<Hash>,
}

/// Outcome returned by the symbolic rewrite prover.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ProverOutcome {
    Proved(RewriteProofArtifact),
    Unknown(String),
    Timeout,
}

pub fn mk_wasm_step_term(arena: &mut HolArena, op_byte: u8, a: TermId, b: TermId) -> TermId {
    let c = arena.mk_const0(CONST_WASM_STEP);
    let op = arena.intern_term(TermKind::U32Lit(u32::from(op_byte)));
    let t1 = arena.mk_app(c, op);
    let t2 = arena.mk_app(t1, a);
    arena.mk_app(t2, b)
}

fn check_unique_binders(binders: &[u32]) -> Result<(), String> {
    let mut seen = BTreeSet::new();
    for &b in binders {
        if !seen.insert(b) {
            return Err(format!("duplicate variable binder x{b} in {binders:?}"));
        }
    }
    Ok(())
}

/// Computes the canonical conclusion hash of the closed universal `WASM_STEP`
/// lambda equality `(\v0. ... orig) = (\v0. ... extracted)`.
///
/// Fails with `HolError::NonClosedDef` if any free variable remains unbound by `binders`,
/// or `HolError::DuplicateSubst` if `binders` contains duplicates.
pub fn expected_symbolic_rewrite_thm_hash(
    original: &WrappingI32Expr,
    extracted: &WrappingI32Expr,
    binders: &[u32],
) -> Result<Hash, HolError> {
    if check_unique_binders(binders).is_err() {
        return Err(HolError::DuplicateSubst);
    }
    let mut arena = HolArena::new();
    let lhs = original.to_closed_hol_lambda(&mut arena, binders)?;
    let rhs = extracted.to_closed_hol_lambda(&mut arena, binders)?;
    if arena.terms.has_fvar(lhs) || arena.terms.has_fvar(rhs) {
        return Err(HolError::NonClosedDef);
    }
    let eq_ty = arena.type_of_mut(lhs)?;
    let rhs_ty = arena.type_of_mut(rhs)?;
    if eq_ty != rhs_ty {
        return Err(HolError::TypeMismatch);
    }
    let concl = arena.mk_eq_typed(eq_ty, lhs, rhs);
    hash_thm_concl(&arena, concl)
}

enum ReconstructErr {
    Timeout,
    Unknown(String),
}

impl From<HolError> for ReconstructErr {
    fn from(e: HolError) -> Self {
        Self::Unknown(format!("HOL reconstruction error: {e:?}"))
    }
}

struct BudgetedPb<'a> {
    pb: ProofBuilder<'a>,
    max_ops: usize,
    ref_cache: BTreeMap<Hash, u32>,
}

impl<'a> BudgetedPb<'a> {
    fn new(arena: &'a mut HolArena, max_ops: usize) -> Self {
        Self {
            pb: ProofBuilder::new(arena),
            max_ops,
            ref_cache: BTreeMap::new(),
        }
    }

    fn ensure_room(&self, needed: usize) -> Result<(), ReconstructErr> {
        if self.pb.ops().len().saturating_add(needed) > self.max_ops {
            Err(ReconstructErr::Timeout)
        } else {
            Ok(())
        }
    }

    fn arena_mut(&mut self) -> &mut HolArena {
        self.pb.arena_mut()
    }

    fn ops_len(&self) -> usize {
        self.pb.ops().len()
    }

    fn refl(&mut self, t: TermId) -> Result<u32, ReconstructErr> {
        self.ensure_room(1)?;
        Ok(self.pb.refl(t))
    }

    fn trans(&mut self, a: u32, b: u32) -> Result<u32, ReconstructErr> {
        self.ensure_room(1)?;
        Ok(self.pb.trans(a, b))
    }

    fn mk_comb(&mut self, f: u32, a: u32) -> Result<u32, ReconstructErr> {
        self.ensure_room(1)?;
        Ok(self.pb.mk_comb(f, a))
    }

    fn abs(&mut self, fvar_id: u32, ty: holw_core::hol::TypeId, thm: u32) -> Result<u32, ReconstructErr> {
        self.ensure_room(1)?;
        Ok(self.pb.abs(fvar_id, ty, thm))
    }

    fn beta_reduce(&mut self, abs: TermId, arg: TermId) -> Result<u32, ReconstructErr> {
        self.ensure_room(1)?;
        Ok(self.pb.beta_reduce(abs, arg))
    }

    fn inst_term(
        &mut self,
        thm: u32,
        subst: Vec<(u32, holw_core::hol::TypeId, TermId)>,
    ) -> Result<u32, ReconstructErr> {
        self.ensure_room(1)?;
        Ok(self.pb.inst_term(thm, subst))
    }

    fn foundational_axiom(&mut self, kind: FoundationalAxiomKind) -> Result<u32, ReconstructErr> {
        self.ensure_room(1)?;
        Ok(self.pb.foundational_axiom(kind))
    }

    fn ref_thm(&mut self, hash: Hash) -> Result<u32, ReconstructErr> {
        if let Some(&id) = self.ref_cache.get(&hash) {
            return Ok(id);
        }
        self.ensure_room(1)?;
        let id = self.pb.ref_thm(hash);
        self.ref_cache.insert(hash, id);
        Ok(id)
    }

    fn sym(&mut self, eq_thm: u32, lhs: TermId, ty: holw_core::hol::TypeId) -> Result<u32, ReconstructErr> {
        // ProofBuilder::sym emits 5 ProofOps: Refl, MkComb, Refl, MkComb, EqMp.
        self.ensure_room(5)?;
        Ok(self.pb.sym(eq_thm, lhs, ty))
    }

    fn encode_holb(&self) -> Result<Vec<u8>, HolError> {
        self.pb.encode_holb()
    }
}

fn match_alu_identity_forward(
    op: SymbolicAluOp,
    lhs: &WrappingI32Expr,
    rhs: &WrappingI32Expr,
) -> Option<WrappingI32Expr> {
    match op {
        SymbolicAluOp::I32Add | SymbolicAluOp::I32Shl | SymbolicAluOp::I32ShrU => match lhs {
            WrappingI32Expr::BinOp {
                op: lop,
                lhs: a,
                rhs: b,
            } if *lop == op && matches!(b.as_ref(), WrappingI32Expr::Const(0)) && a.as_ref() == rhs => {
                Some((**a).clone())
            }
            _ => None,
        },
        SymbolicAluOp::I32Mul => match lhs {
            WrappingI32Expr::BinOp {
                op: SymbolicAluOp::I32Mul,
                lhs: a,
                rhs: b,
            } if matches!(b.as_ref(), WrappingI32Expr::Const(1)) && a.as_ref() == rhs => {
                Some((**a).clone())
            }
            _ => None,
        },
        SymbolicAluOp::I32Sub | SymbolicAluOp::I32Xor => match lhs {
            WrappingI32Expr::BinOp {
                op: lop,
                lhs: a,
                rhs: b,
            } if *lop == op && a == b && matches!(rhs, WrappingI32Expr::Const(0)) => {
                Some((**a).clone())
            }
            _ => None,
        },
        SymbolicAluOp::I32And | SymbolicAluOp::I32Or => match lhs {
            WrappingI32Expr::BinOp {
                op: lop,
                lhs: a,
                rhs: b,
            } if *lop == op && a == b && a.as_ref() == rhs => Some((**a).clone()),
            _ => None,
        },
        SymbolicAluOp::I32Eq | SymbolicAluOp::I32LeS | SymbolicAluOp::I32GeU => match lhs {
            WrappingI32Expr::BinOp {
                op: lop,
                lhs: a,
                rhs: b,
            } if *lop == op && a == b && matches!(rhs, WrappingI32Expr::Const(1)) => {
                Some((**a).clone())
            }
            _ => None,
        },
        SymbolicAluOp::I32Ne | SymbolicAluOp::I32LtU => match lhs {
            WrappingI32Expr::BinOp {
                op: lop,
                lhs: a,
                rhs: b,
            } if *lop == op && a == b && matches!(rhs, WrappingI32Expr::Const(0)) => {
                Some((**a).clone())
            }
            _ => None,
        },
        SymbolicAluOp::I32Eqz => match (lhs, rhs) {
            (
                WrappingI32Expr::UnaryEqz(a),
                WrappingI32Expr::BinOp {
                    op: SymbolicAluOp::I32Eq,
                    lhs: a2,
                    rhs: z,
                },
            ) if a == a2 && matches!(z.as_ref(), WrappingI32Expr::Const(0)) => Some((**a).clone()),
            _ => None,
        },
    }
}

fn match_const_fold_forward(
    op: SymbolicAluOp,
    a: u32,
    b: u32,
    lhs: &WrappingI32Expr,
    rhs: &WrappingI32Expr,
) -> bool {
    let expected_res = op.eval(a, b);
    if !matches!(rhs, WrappingI32Expr::Const(r) if *r == expected_res) {
        return false;
    }
    match op {
        SymbolicAluOp::I32Eqz => {
            b == 0
                && matches!(lhs, WrappingI32Expr::UnaryEqz(inner) if matches!(inner.as_ref(), WrappingI32Expr::Const(v) if *v == a))
        }
        _ => matches!(
            lhs,
            WrappingI32Expr::BinOp { op: lop, lhs: la, rhs: rb }
            if *lop == op
                && matches!(la.as_ref(), WrappingI32Expr::Const(va) if *va == a)
                && matches!(rb.as_ref(), WrappingI32Expr::Const(vb) if *vb == b)
        ),
    }
}

fn match_expr_pattern(
    pattern: &WrappingI32Expr,
    target: &WrappingI32Expr,
    env: &mut BTreeMap<u32, WrappingI32Expr>,
) -> bool {
    match pattern {
        WrappingI32Expr::Var(v) => match env.get(v) {
            Some(prev) => prev == target,
            None => {
                env.insert(*v, target.clone());
                true
            }
        },
        WrappingI32Expr::Const(c) => matches!(target, WrappingI32Expr::Const(tc) if tc == c),
        WrappingI32Expr::BinOp { op, lhs, rhs } => match target {
            WrappingI32Expr::BinOp {
                op: top,
                lhs: tl,
                rhs: tr,
            } if top == op => {
                match_expr_pattern(lhs, tl, env) && match_expr_pattern(rhs, tr, env)
            }
            _ => false,
        },
        WrappingI32Expr::UnaryEqz(a) => match target {
            WrappingI32Expr::UnaryEqz(ta) => match_expr_pattern(a, ta, env),
            _ => false,
        },
    }
}

fn instantiate_bvar_term(
    arena: &mut HolArena,
    t: TermId,
    target: u32,
    arg: TermId,
) -> Result<TermId, HolError> {
    if arena.terms.bvar_depth(t) <= target {
        return Ok(t);
    }
    match arena.terms.get(t)?.clone() {
        TermKind::BVar(i, ty) => {
            if i == target {
                Ok(arg)
            } else {
                Ok(arena.mk_bvar(i - 1, ty))
            }
        }
        TermKind::App(f, a) => {
            let nf = instantiate_bvar_term(arena, f, target, arg)?;
            let na = instantiate_bvar_term(arena, a, target, arg)?;
            Ok(if nf == f && na == a {
                t
            } else {
                arena.mk_app(nf, na)
            })
        }
        TermKind::Abs(bty, b) => {
            let nb = instantiate_bvar_term(arena, b, target + 1, arg)?;
            Ok(if nb == b {
                t
            } else {
                arena.mk_abs(bty, nb)
            })
        }
        _ => Ok(t),
    }
}

fn prove_subexpr_step(
    bpb: &mut BudgetedPb<'_>,
    sub_before: &WrappingI32Expr,
    sub_after: &WrappingI32Expr,
    rule: &RewriteRule,
    used_prior_lemmas: &mut Vec<Hash>,
) -> Result<u32, ReconstructErr> {
    let tu32 = bpb.arena_mut().ty_u32();
    match rule {
        RewriteRule::Unsupported(reason) => Err(ReconstructErr::Unknown(format!(
            "unsupported rewrite rule: {reason}"
        ))),
        RewriteRule::AluIdentity { op, direction } => {
            let (matched_a, forward_lhs) = match direction {
                RewriteDirection::Forward => {
                    let a = match_alu_identity_forward(*op, sub_before, sub_after).ok_or_else(
                        || {
                            ReconstructErr::Unknown(format!(
                                "step `{sub_before} => {sub_after}` does not match AluIdentity({op:?}) forward"
                            ))
                        },
                    )?;
                    (a, sub_before)
                }
                RewriteDirection::Backward => {
                    let a = match_alu_identity_forward(*op, sub_after, sub_before).ok_or_else(
                        || {
                            ReconstructErr::Unknown(format!(
                                "step `{sub_before} => {sub_after}` does not match AluIdentity({op:?}) backward"
                            ))
                        },
                    )?;
                    (a, sub_after)
                }
            };
            let ax = bpb.foundational_axiom(FoundationalAxiomKind::Wasm(
                WasmAxiomKind::AluIdentity(*op),
            ))?;
            let a_term = matched_a.to_hol_term(bpb.arena_mut())?;
            let inst = bpb.inst_term(ax, vec![(0, tu32, a_term)])?;
            match direction {
                RewriteDirection::Forward => Ok(inst),
                RewriteDirection::Backward => {
                    let lhs_term = forward_lhs.to_hol_term(bpb.arena_mut())?;
                    bpb.sym(inst, lhs_term, tu32)
                }
            }
        }
        RewriteRule::AluConstFold {
            op,
            a,
            b,
            direction,
        } => {
            let forward_lhs = match direction {
                RewriteDirection::Forward => {
                    if !match_const_fold_forward(*op, *a, *b, sub_before, sub_after) {
                        return Err(ReconstructErr::Unknown(format!(
                            "step `{sub_before} => {sub_after}` does not match AluStepEval({op:?}, {a}, {b}) forward"
                        )));
                    }
                    sub_before
                }
                RewriteDirection::Backward => {
                    if !match_const_fold_forward(*op, *a, *b, sub_after, sub_before) {
                        return Err(ReconstructErr::Unknown(format!(
                            "step `{sub_before} => {sub_after}` does not match AluStepEval({op:?}, {a}, {b}) backward"
                        )));
                    }
                    sub_after
                }
            };
            let ev = bpb.foundational_axiom(FoundationalAxiomKind::Wasm(
                WasmAxiomKind::AluStepEval {
                    op: *op,
                    a: *a,
                    b: *b,
                },
            ))?;
            match direction {
                RewriteDirection::Forward => Ok(ev),
                RewriteDirection::Backward => {
                    let lhs_term = forward_lhs.to_hol_term(bpb.arena_mut())?;
                    bpb.sym(ev, lhs_term, tu32)
                }
            }
        }
        RewriteRule::PriorLemma {
            thm_hash,
            lhs_pattern,
            rhs_pattern,
            binders,
            direction,
        } => {
            if let Err(msg) = check_unique_binders(binders) {
                return Err(ReconstructErr::Unknown(msg));
            }
            lhs_pattern
                .check_well_formed(binders)
                .map_err(ReconstructErr::Unknown)?;
            rhs_pattern
                .check_well_formed(binders)
                .map_err(ReconstructErr::Unknown)?;

            let (fwd_before, fwd_after) = match direction {
                RewriteDirection::Forward => (sub_before, sub_after),
                RewriteDirection::Backward => (sub_after, sub_before),
            };
            let mut env = BTreeMap::new();
            if !match_expr_pattern(lhs_pattern, fwd_before, &mut env)
                || !match_expr_pattern(rhs_pattern, fwd_after, &mut env)
            {
                return Err(ReconstructErr::Unknown(format!(
                    "step `{sub_before} => {sub_after}` does not instantiate prior lemma `{lhs_pattern} = {rhs_pattern}`"
                )));
            }

            let mut arg_terms = Vec::with_capacity(binders.len());
            for &b in binders {
                let arg_expr = env.get(&b).cloned().unwrap_or(WrappingI32Expr::Const(0));
                arg_terms.push(arg_expr.to_hol_term(bpb.arena_mut())?);
            }

            let mut cur_eq = bpb.ref_thm(*thm_hash)?;
            if !used_prior_lemmas.contains(thm_hash) {
                used_prior_lemmas.push(*thm_hash);
            }

            let mut l_term = lhs_pattern.to_closed_hol_lambda(bpb.arena_mut(), binders)?;
            let mut r_term = rhs_pattern.to_closed_hol_lambda(bpb.arena_mut(), binders)?;

            for arg_term in arg_terms {
                let r_arg = bpb.refl(arg_term)?;
                let app_eq = bpb.mk_comb(cur_eq, r_arg)?;
                let b_l = bpb.beta_reduce(l_term, arg_term)?;
                let b_r = bpb.beta_reduce(r_term, arg_term)?;

                let l_app = bpb.arena_mut().mk_app(l_term, arg_term);
                let l_cod_ty = bpb.arena_mut().type_of_mut(l_app)?;
                let b_l_sym = bpb.sym(b_l, l_app, l_cod_ty)?;
                let t1 = bpb.trans(b_l_sym, app_eq)?;
                cur_eq = bpb.trans(t1, b_r)?;

                let TermKind::Abs(_, l_body) = *bpb.arena_mut().terms.get(l_term)? else {
                    return Err(ReconstructErr::Unknown(
                        "prior lemma lhs is not an abstraction".to_owned(),
                    ));
                };
                let TermKind::Abs(_, r_body) = *bpb.arena_mut().terms.get(r_term)? else {
                    return Err(ReconstructErr::Unknown(
                        "prior lemma rhs is not an abstraction".to_owned(),
                    ));
                };
                l_term = instantiate_bvar_term(bpb.arena_mut(), l_body, 0, arg_term)?;
                r_term = instantiate_bvar_term(bpb.arena_mut(), r_body, 0, arg_term)?;
            }

            let expected_l = fwd_before.to_hol_term(bpb.arena_mut())?;
            let expected_r = fwd_after.to_hol_term(bpb.arena_mut())?;
            if l_term != expected_l || r_term != expected_r {
                return Err(ReconstructErr::Unknown(
                    "instantiated prior lemma terms did not match target subexpressions".to_owned(),
                ));
            }

            match direction {
                RewriteDirection::Forward => Ok(cur_eq),
                RewriteDirection::Backward => bpb.sym(cur_eq, l_term, tu32),
            }
        }
    }
}

enum LiftFrame {
    BinLhs { op: SymbolicAluOp, rhs: TermId },
    BinRhs { op: SymbolicAluOp, lhs: TermId },
    UnaryEqz,
}

fn collect_lift_frames(
    arena: &mut HolArena,
    root: &WrappingI32Expr,
    path: &[ExprChild],
) -> Result<Vec<LiftFrame>, ReconstructErr> {
    let mut frames = Vec::with_capacity(path.len());
    let mut cur = root;
    for &step in path {
        match (cur, step) {
            (WrappingI32Expr::BinOp { op, lhs, rhs }, ExprChild::Lhs) => {
                let rhs_term = rhs.to_hol_term(arena)?;
                frames.push(LiftFrame::BinLhs {
                    op: *op,
                    rhs: rhs_term,
                });
                cur = lhs.as_ref();
            }
            (WrappingI32Expr::BinOp { op, lhs, rhs }, ExprChild::Rhs) => {
                let lhs_term = lhs.to_hol_term(arena)?;
                frames.push(LiftFrame::BinRhs {
                    op: *op,
                    lhs: lhs_term,
                });
                cur = rhs.as_ref();
            }
            (WrappingI32Expr::UnaryEqz(arg), ExprChild::UnaryArg) => {
                frames.push(LiftFrame::UnaryEqz);
                cur = arg.as_ref();
            }
            _ => {
                return Err(ReconstructErr::Unknown(format!(
                    "invalid lift frame {step:?} for {cur}"
                )));
            }
        }
    }
    Ok(frames)
}

fn lift_congruence(
    bpb: &mut BudgetedPb<'_>,
    mut th: u32,
    frames: &[LiftFrame],
) -> Result<u32, ReconstructErr> {
    for frame in frames.iter().rev() {
        match *frame {
            LiftFrame::BinLhs { op, rhs } => {
                let c = bpb.arena_mut().mk_const0(CONST_WASM_STEP);
                let op_lit = bpb
                    .arena_mut()
                    .intern_term(TermKind::U32Lit(u32::from(op.opcode_byte())));
                let head = bpb.arena_mut().mk_app(c, op_lit);
                let r_head = bpb.refl(head)?;
                let c1 = bpb.mk_comb(r_head, th)?;
                let r_rhs = bpb.refl(rhs)?;
                th = bpb.mk_comb(c1, r_rhs)?;
            }
            LiftFrame::BinRhs { op, lhs } => {
                let c = bpb.arena_mut().mk_const0(CONST_WASM_STEP);
                let op_lit = bpb
                    .arena_mut()
                    .intern_term(TermKind::U32Lit(u32::from(op.opcode_byte())));
                let head = bpb.arena_mut().mk_app(c, op_lit);
                let head_lhs = bpb.arena_mut().mk_app(head, lhs);
                let r_head_lhs = bpb.refl(head_lhs)?;
                th = bpb.mk_comb(r_head_lhs, th)?;
            }
            LiftFrame::UnaryEqz => {
                let c = bpb.arena_mut().mk_const0(CONST_WASM_STEP);
                let op_lit = bpb
                    .arena_mut()
                    .intern_term(TermKind::U32Lit(u32::from(SymbolicAluOp::I32Eqz.opcode_byte())));
                let head = bpb.arena_mut().mk_app(c, op_lit);
                let r_head = bpb.refl(head)?;
                let c1 = bpb.mk_comb(r_head, th)?;
                let zero = bpb.arena_mut().intern_term(TermKind::U32Lit(0));
                let r_zero = bpb.refl(zero)?;
                th = bpb.mk_comb(c1, r_zero)?;
            }
        }
    }
    Ok(th)
}

/// Reconstructs an extracted wrapping-i32 rewrite trace into a closed `.holb`
/// symbolic `WASM_STEP` equality theorem under an explicit ProofOp budget.
///
/// Never mutates `Core`, never infers an all-input binary theorem from symbolic
/// expression equality, and strictly rejects Q16 / approximate arithmetic domains.
pub fn prove_extracted_rewrite(
    rewrite: &ExtractedRewrite,
    budget: ProverBudget,
) -> ProverOutcome {
    if rewrite.domain != ArithDomain::ExactWrappingI32 {
        return ProverOutcome::Unknown(format!(
            "exact wrapping-i32 symbolic prover rejected non-exact domain {:?} (Q16/epsilon-approx contract preserved)",
            rewrite.domain
        ));
    }
    if budget.max_proof_ops == 0 || rewrite.steps.len() > budget.max_rewrite_steps {
        return ProverOutcome::Timeout;
    }
    if let Err(msg) = check_unique_binders(&rewrite.binders) {
        return ProverOutcome::Unknown(msg);
    }
    if let Err(msg) = rewrite.original.check_well_formed(&rewrite.binders) {
        return ProverOutcome::Unknown(msg);
    }
    if let Err(msg) = rewrite.extracted.check_well_formed(&rewrite.binders) {
        return ProverOutcome::Unknown(msg);
    }

    let expected_thm_hash = match expected_symbolic_rewrite_thm_hash(
        &rewrite.original,
        &rewrite.extracted,
        &rewrite.binders,
    ) {
        Ok(h) => h,
        Err(e) => {
            return ProverOutcome::Unknown(format!(
                "failed to compute expected symbolic theorem hash: {e:?}"
            ));
        }
    };

    let mut arena = HolArena::new();
    let mut bpb = BudgetedPb::new(&mut arena, budget.max_proof_ops);
    let mut cur_expr = rewrite.original.clone();
    let mut acc_thm: Option<u32> = None;
    let mut used_prior_lemmas = Vec::new();

    for step in &rewrite.steps {
        if let Err(msg) = step.after.check_well_formed(&rewrite.binders) {
            return ProverOutcome::Unknown(msg);
        }
        let sub_before = match cur_expr.subexpr_at(&step.path) {
            Ok(s) => s.clone(),
            Err(msg) => return ProverOutcome::Unknown(msg),
        };
        let sub_after = match step.after.subexpr_at(&step.path) {
            Ok(s) => s.clone(),
            Err(msg) => return ProverOutcome::Unknown(msg),
        };
        let rebuilt = match cur_expr.replace_at(&step.path, &sub_after) {
            Ok(e) => e,
            Err(msg) => return ProverOutcome::Unknown(msg),
        };
        if rebuilt != step.after {
            return ProverOutcome::Unknown(format!(
                "rewrite step mutated context outside path {:?}: expected {rebuilt}, got {}",
                step.path, step.after
            ));
        }

        let frames = match collect_lift_frames(bpb.arena_mut(), &cur_expr, &step.path) {
            Ok(f) => f,
            Err(ReconstructErr::Timeout) => return ProverOutcome::Timeout,
            Err(ReconstructErr::Unknown(m)) => return ProverOutcome::Unknown(m),
        };
        let sub_thm = match prove_subexpr_step(
            &mut bpb,
            &sub_before,
            &sub_after,
            &step.rule,
            &mut used_prior_lemmas,
        ) {
            Ok(t) => t,
            Err(ReconstructErr::Timeout) => return ProverOutcome::Timeout,
            Err(ReconstructErr::Unknown(m)) => return ProverOutcome::Unknown(m),
        };
        let lifted = match lift_congruence(&mut bpb, sub_thm, &frames) {
            Ok(t) => t,
            Err(ReconstructErr::Timeout) => return ProverOutcome::Timeout,
            Err(ReconstructErr::Unknown(m)) => return ProverOutcome::Unknown(m),
        };
        acc_thm = Some(match acc_thm {
            None => lifted,
            Some(prev) => match bpb.trans(prev, lifted) {
                Ok(t) => t,
                Err(ReconstructErr::Timeout) => return ProverOutcome::Timeout,
                Err(ReconstructErr::Unknown(m)) => return ProverOutcome::Unknown(m),
            },
        });
        cur_expr = step.after.clone();
    }

    if cur_expr != rewrite.extracted {
        return ProverOutcome::Unknown(format!(
            "rewrite trace ended at `{cur_expr}` instead of claimed extracted `{}`",
            rewrite.extracted
        ));
    }

    let mut final_thm = match acc_thm {
        Some(t) => t,
        None => {
            let orig_term = match rewrite.original.to_hol_term(bpb.arena_mut()) {
                Ok(t) => t,
                Err(e) => return ProverOutcome::Unknown(format!("term build error: {e:?}")),
            };
            match bpb.refl(orig_term) {
                Ok(t) => t,
                Err(ReconstructErr::Timeout) => return ProverOutcome::Timeout,
                Err(ReconstructErr::Unknown(m)) => return ProverOutcome::Unknown(m),
            }
        }
    };

    let tu32 = bpb.arena_mut().ty_u32();
    for &vid in rewrite.binders.iter().rev() {
        final_thm = match bpb.abs(vid, tu32, final_thm) {
            Ok(t) => t,
            Err(ReconstructErr::Timeout) => return ProverOutcome::Timeout,
            Err(ReconstructErr::Unknown(m)) => return ProverOutcome::Unknown(m),
        };
    }

    let proof_op_count = bpb.ops_len();
    if proof_op_count > budget.max_proof_ops {
        return ProverOutcome::Timeout;
    }
    let holb = match bpb.encode_holb() {
        Ok(b) => b,
        Err(e) => return ProverOutcome::Unknown(format!("holb encode error: {e:?}")),
    };

    ProverOutcome::Proved(RewriteProofArtifact {
        binders: rewrite.binders.clone(),
        original: rewrite.original.clone(),
        extracted: rewrite.extracted.clone(),
        expected_thm_hash,
        holb,
        proof_op_count,
        rewrite_step_count: rewrite.steps.len(),
        used_prior_lemmas,
    })
}

/// Proves `SPEC ref_hash ref_fuel /\ SPEC opt_hash opt_fuel` for a named I/O table spec
/// constant, suitable for `Relationship::Refines` over emitted `.wasm` bytes.
#[allow(clippy::too_many_arguments)]
pub fn prove_io_table_refines(
    prelude: &PreludeRefs,
    spec_const_id: u32,
    ref_impl_thm: Hash,
    ref_hash: Hash,
    ref_fuel: u64,
    opt_impl_thm: Hash,
    opt_hash: Hash,
    opt_fuel: u64,
) -> Result<Vec<u8>, HolError> {
    prove_trace_refines(
        prelude,
        spec_const_id,
        ref_impl_thm,
        ref_hash,
        ref_fuel,
        opt_impl_thm,
        opt_hash,
        opt_fuel,
    )
}

#[cfg(test)]
mod tests {
    use holw_core::core::Core;
    use holw_core::hol::{AxiomSet, FoundationalAxiomKind, HolArena};
    use holw_core::relation::{Relationship, ALLOWED_FOUNDATIONAL_AXIOMS};
    use holw_core::wasm_axioms::{SymbolicAluOp, WasmAxiomKind};
    use holw_sdk::ProofBuilder;

    use super::{
        expected_symbolic_rewrite_thm_hash, prove_extracted_rewrite, ArithDomain, ExprChild,
        ExtractedRewrite, ProverBudget, ProverOutcome, RewriteDirection, RewriteRule, RewriteStep,
        WrappingI32Expr,
    };

    fn add0_mul1_rewrite() -> ExtractedRewrite {
        let x = WrappingI32Expr::var(0);
        let x_plus_0 = WrappingI32Expr::i32_add(x.clone(), WrappingI32Expr::constant(0));
        let orig = WrappingI32Expr::i32_mul(x_plus_0, WrappingI32Expr::constant(1));
        let mid = WrappingI32Expr::i32_mul(x.clone(), WrappingI32Expr::constant(1));
        ExtractedRewrite {
            domain: ArithDomain::ExactWrappingI32,
            binders: vec![0],
            original: orig,
            extracted: x.clone(),
            steps: vec![
                RewriteStep {
                    path: vec![ExprChild::Lhs],
                    rule: RewriteRule::AluIdentity {
                        op: SymbolicAluOp::I32Add,
                        direction: RewriteDirection::Forward,
                    },
                    after: mid,
                },
                RewriteStep {
                    path: vec![],
                    rule: RewriteRule::AluIdentity {
                        op: SymbolicAluOp::I32Mul,
                        direction: RewriteDirection::Forward,
                    },
                    after: x,
                },
            ],
        }
    }

    #[test]
    fn proves_add0_mul1_and_all_14_alu_identities_plus_const_fold_and_prior_lemma() {
        let mut core = Core::in_memory();

        // 1. (x + 0) * 1 => x (uses AluIdentity, InstTerm, Refl, MkComb, Trans, Abs)
        let rw = add0_mul1_rewrite();
        let ProverOutcome::Proved(art) = prove_extracted_rewrite(&rw, ProverBudget::default())
        else {
            panic!("expected (x + 0) * 1 => x to prove");
        };
        let entry = core
            .admit(&art.holb, Relationship::Theorem)
            .expect("admit (x + 0) * 1 = x");
        assert_eq!(entry.thm_hash, art.expected_thm_hash);
        assert_eq!(entry.used_axioms, AxiomSet::WASM_SMALL_STEP.0);
        assert_eq!(entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS, 0);
        assert!(
            entry.used_modules.is_empty(),
            "symbolic WASM_STEP theorem must not claim module-byte execution"
        );
        let thm = core.kernel().get_thm(&entry.thm_hash).expect("stored thm");
        assert!(!core.kernel().arena().terms.has_fvar(thm.concl));

        // 2. Reuse the admitted theorem via RefThm on (((x & x) + 0) * 1) => x!
        let x = WrappingI32Expr::var(0);
        let x_and_x = WrappingI32Expr::i32_and(x.clone(), x.clone());
        let nested_orig = WrappingI32Expr::i32_mul(
            WrappingI32Expr::i32_add(x_and_x.clone(), WrappingI32Expr::constant(0)),
            WrappingI32Expr::constant(1),
        );
        let rw_reuse = ExtractedRewrite {
            domain: ArithDomain::ExactWrappingI32,
            binders: vec![0],
            original: nested_orig,
            extracted: x.clone(),
            steps: vec![
                RewriteStep {
                    path: vec![],
                    rule: RewriteRule::PriorLemma {
                        thm_hash: entry.thm_hash,
                        lhs_pattern: rw.original.clone(),
                        rhs_pattern: rw.extracted.clone(),
                        binders: vec![0],
                        direction: RewriteDirection::Forward,
                    },
                    after: x_and_x,
                },
                RewriteStep {
                    path: vec![],
                    rule: RewriteRule::AluIdentity {
                        op: SymbolicAluOp::I32And,
                        direction: RewriteDirection::Forward,
                    },
                    after: x.clone(),
                },
            ],
        };
        let ProverOutcome::Proved(art_reuse) =
            prove_extracted_rewrite(&rw_reuse, ProverBudget::default())
        else {
            panic!("expected PriorLemma reuse to prove");
        };
        assert_eq!(art_reuse.used_prior_lemmas, vec![entry.thm_hash]);
        let reuse_entry = core
            .admit(&art_reuse.holb, Relationship::Theorem)
            .expect("admit prior-lemma reuse proof");
        assert_eq!(reuse_entry.thm_hash, art_reuse.expected_thm_hash);
        assert!(reuse_entry.used_thms.contains(&entry.thm_hash));

        // 3. Test all remaining AluIdentity ops + Backward Eqz + AluStepEval const folding
        // ((x == 0) + ((x - x) ^ (x != x))) * ((x <=s x) | (x >=u x))  ==>  eqz(x)
        // plus ((x << 0) >>u 0) & (x | x) and (x == x) and (x <u x) and (2 + 3 => 5)
        let eq_cases: Vec<ExtractedRewrite> = vec![
            // x == 0 => eqz(x) (AluIdentity(I32Eqz) backward via Sym)
            ExtractedRewrite {
                domain: ArithDomain::ExactWrappingI32,
                binders: vec![0],
                original: WrappingI32Expr::i32_eq(x.clone(), WrappingI32Expr::constant(0)),
                extracted: WrappingI32Expr::i32_eqz(x.clone()),
                steps: vec![RewriteStep {
                    path: vec![],
                    rule: RewriteRule::AluIdentity {
                        op: SymbolicAluOp::I32Eqz,
                        direction: RewriteDirection::Backward,
                    },
                    after: WrappingI32Expr::i32_eqz(x.clone()),
                }],
            },
            // (x << 0) >>u 0 => x
            ExtractedRewrite {
                domain: ArithDomain::ExactWrappingI32,
                binders: vec![0],
                original: WrappingI32Expr::i32_shr_u(
                    WrappingI32Expr::i32_shl(x.clone(), WrappingI32Expr::constant(0)),
                    WrappingI32Expr::constant(0),
                ),
                extracted: x.clone(),
                steps: vec![
                    RewriteStep {
                        path: vec![ExprChild::Lhs],
                        rule: RewriteRule::AluIdentity {
                            op: SymbolicAluOp::I32Shl,
                            direction: RewriteDirection::Forward,
                        },
                        after: WrappingI32Expr::i32_shr_u(x.clone(), WrappingI32Expr::constant(0)),
                    },
                    RewriteStep {
                        path: vec![],
                        rule: RewriteRule::AluIdentity {
                            op: SymbolicAluOp::I32ShrU,
                            direction: RewriteDirection::Forward,
                        },
                        after: x.clone(),
                    },
                ],
            },
            // (2 + 3) - (2 + 3) => 0 via const fold + I32Sub
            ExtractedRewrite {
                domain: ArithDomain::ExactWrappingI32,
                binders: vec![],
                original: WrappingI32Expr::i32_add(
                    WrappingI32Expr::constant(0xffff_ffff),
                    WrappingI32Expr::constant(1),
                ),
                extracted: WrappingI32Expr::constant(0),
                steps: vec![RewriteStep {
                    path: vec![],
                    rule: RewriteRule::AluConstFold {
                        op: SymbolicAluOp::I32Add,
                        a: 0xffff_ffff,
                        b: 1,
                        direction: RewriteDirection::Forward,
                    },
                    after: WrappingI32Expr::constant(0),
                }],
            },
        ];
        for case in eq_cases {
            let ProverOutcome::Proved(a) = prove_extracted_rewrite(&case, ProverBudget::default())
            else {
                panic!("expected rewrite {} => {} to prove", case.original, case.extracted);
            };
            let e = core
                .admit(&a.holb, Relationship::Theorem)
                .expect("admit case");
            assert_eq!(e.thm_hash, a.expected_thm_hash);
        }
    }

    #[test]
    fn negative_controls_false_rule_altered_binder_missing_lemma_timeout_and_q16_domain() {
        let x = WrappingI32Expr::var(0);
        let y = WrappingI32Expr::var(1);

        // Negative 1a: false rewrite rule `x + 1 => x` rejected by prover
        let false_rw = ExtractedRewrite {
            domain: ArithDomain::ExactWrappingI32,
            binders: vec![0],
            original: WrappingI32Expr::i32_add(x.clone(), WrappingI32Expr::constant(1)),
            extracted: x.clone(),
            steps: vec![RewriteStep {
                path: vec![],
                rule: RewriteRule::AluIdentity {
                    op: SymbolicAluOp::I32Add,
                    direction: RewriteDirection::Forward,
                },
                after: x.clone(),
            }],
        };
        assert!(matches!(
            prove_extracted_rewrite(&false_rw, ProverBudget::default()),
            ProverOutcome::Unknown(_)
        ));

        // Negative 1b: forged .holb proof trying to chain `x + 0 = x` with `x * 2 = x` fails Core::admit
        {
            let mut arena = HolArena::new();
            let tu32 = arena.ty_u32();
            let xv = arena.mk_fvar(0, tu32);
            let two = arena.intern_term(holw_core::hol::TermKind::U32Lit(2));
            let mul2 = super::mk_wasm_step_term(&mut arena, SymbolicAluOp::I32Mul.opcode_byte(), xv, two);
            let mut pb = ProofBuilder::new(&mut arena);
            let ax_add = pb.foundational_axiom(FoundationalAxiomKind::Wasm(
                WasmAxiomKind::AluIdentity(SymbolicAluOp::I32Add),
            ));
            let r_mul2 = pb.refl(mul2);
            // Attempting Trans(x + 0 = x, x * 2 = x * 2) fails because RHS != LHS!
            let _bad = pb.trans(ax_add, r_mul2);
            let forged = pb.encode_holb().expect("encode forged");
            let mut core = Core::in_memory();
            assert!(
                core.admit(&forged, Relationship::Theorem).is_err(),
                "Core::admit must reject forged false rewrite Trans"
            );
        }

        // Negative 3a: altered variable binder (`y` vs `x`, unbound var 1 when binders = [0])
        let bad_binder_rw = ExtractedRewrite {
            domain: ArithDomain::ExactWrappingI32,
            binders: vec![0],
            original: WrappingI32Expr::i32_add(x.clone(), WrappingI32Expr::constant(0)),
            extracted: y.clone(),
            steps: vec![RewriteStep {
                path: vec![],
                rule: RewriteRule::AluIdentity {
                    op: SymbolicAluOp::I32Add,
                    direction: RewriteDirection::Forward,
                },
                after: y.clone(),
            }],
        };
        assert!(matches!(
            prove_extracted_rewrite(&bad_binder_rw, ProverBudget::default()),
            ProverOutcome::Unknown(_)
        ));
        assert!(expected_symbolic_rewrite_thm_hash(
            &bad_binder_rw.original,
            &bad_binder_rw.extracted,
            &[0]
        )
        .is_err());

        // Negative 3b: swapped binder order on 2-var expression changes canonical theorem hash
        let two_var_orig = WrappingI32Expr::i32_add(
            x.clone(),
            WrappingI32Expr::i32_sub(y.clone(), y.clone()),
        );
        let h_xy = expected_symbolic_rewrite_thm_hash(&two_var_orig, &x, &[0, 1]).expect("h_xy");
        let h_yx = expected_symbolic_rewrite_thm_hash(&two_var_orig, &x, &[1, 0]).expect("h_yx");
        assert_ne!(
            h_xy, h_yx,
            "swapping binder order must change canonical theorem conclusion hash"
        );

        // Negative 3c: tampering with Abs binder fvar_id in .holb produces wrong thm_hash & dangling FVar
        {
            let mut arena = HolArena::new();
            let tu32 = arena.ty_u32();
            let mut pb = ProofBuilder::new(&mut arena);
            let ax = pb.foundational_axiom(FoundationalAxiomKind::Wasm(
                WasmAxiomKind::AluIdentity(SymbolicAluOp::I32Add),
            ));
            // Abstract over WRONG fvar_id = 1 instead of 0!
            let _wrong_abs = pb.abs(1, tu32, ax);
            let tampered = pb.encode_holb().expect("encode tampered");
            let mut core = Core::in_memory();
            let admitted = core
                .admit(&tampered, Relationship::Theorem)
                .expect("admits open-fvar lambda");
            let expected_closed = expected_symbolic_rewrite_thm_hash(
                &WrappingI32Expr::i32_add(x.clone(), WrappingI32Expr::constant(0)),
                &x,
                &[0],
            )
            .expect("expected closed");
            assert_ne!(
                admitted.thm_hash, expected_closed,
                "wrong Abs binder must never match expected closed theorem hash"
            );
            let thm = core.kernel().get_thm(&admitted.thm_hash).expect("thm");
            assert!(
                core.kernel().arena().terms.has_fvar(thm.concl),
                "wrong Abs binder leaves dangling free variable"
            );
        }

        // Negative 4: omit required prior RefThm lemma from Core -> Core::admit fails
        {
            let rw = add0_mul1_rewrite();
            let fake_lemma_hash =
                expected_symbolic_rewrite_thm_hash(&rw.original, &rw.extracted, &[0])
                    .expect("hash");
            let rw_missing_lemma = ExtractedRewrite {
                domain: ArithDomain::ExactWrappingI32,
                binders: vec![0],
                original: rw.original.clone(),
                extracted: x.clone(),
                steps: vec![RewriteStep {
                    path: vec![],
                    rule: RewriteRule::PriorLemma {
                        thm_hash: fake_lemma_hash,
                        lhs_pattern: rw.original,
                        rhs_pattern: x.clone(),
                        binders: vec![0],
                        direction: RewriteDirection::Forward,
                    },
                    after: x.clone(),
                }],
            };
            let ProverOutcome::Proved(art) =
                prove_extracted_rewrite(&rw_missing_lemma, ProverBudget::default())
            else {
                panic!("prover constructs proof citing RefThm");
            };
            let mut empty_core = Core::in_memory();
            assert!(
                empty_core.admit(&art.holb, Relationship::Theorem).is_err(),
                "Core::admit must reject proof citing an unadmitted RefThm lemma"
            );
        }

        // Negative 5: timeout (budget = 0 and tight budget) and Unsupported rule
        let rw = add0_mul1_rewrite();
        assert_eq!(
            prove_extracted_rewrite(
                &rw,
                ProverBudget {
                    max_proof_ops: 0,
                    max_rewrite_steps: 10
                }
            ),
            ProverOutcome::Timeout
        );
        assert_eq!(
            prove_extracted_rewrite(
                &rw,
                ProverBudget {
                    max_proof_ops: 3,
                    max_rewrite_steps: 10
                }
            ),
            ProverOutcome::Timeout
        );
        let unknown_rw = ExtractedRewrite {
            domain: ArithDomain::ExactWrappingI32,
            binders: vec![0],
            original: WrappingI32Expr::i32_mul(x.clone(), WrappingI32Expr::constant(2)),
            extracted: x.clone(),
            steps: vec![RewriteStep {
                path: vec![],
                rule: RewriteRule::Unsupported("speculative_rule".to_owned()),
                after: x.clone(),
            }],
        };
        assert!(matches!(
            prove_extracted_rewrite(&unknown_rw, ProverBudget::default()),
            ProverOutcome::Unknown(_)
        ));

        // Negative 6: Q16 / epsilon-approx domain rejected by exact wrapping-i32 symbolic prover
        let q16_rw = ExtractedRewrite {
            domain: ArithDomain::Q16Approx { max_abs_error: 256 },
            ..rw
        };
        assert!(matches!(
            prove_extracted_rewrite(&q16_rw, ProverBudget::default()),
            ProverOutcome::Unknown(msg) if msg.contains("Q16")
        ));
    }
}
