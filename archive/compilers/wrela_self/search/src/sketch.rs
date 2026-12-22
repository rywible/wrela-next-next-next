//! Lock 2 §3.4 `ProofSketch` DSL parser, local one-way matcher, and compiler
//! to kernel-valid Lock 1 v2 `.holb` (zero holes) or Lock 2 §3.2 `.hld2`
//! (with `0x2E HOLE` records and zero `DEF_*` ops).
//!
//! Zero `unsafe`, zero `HashMap`/`HashSet`, zero `unwrap`/`expect`/`panic!`.

use std::collections::BTreeMap;
use std::fmt;

use holw_sdk::v2::{
    bytes_to_hex, canon_term, canon_type, encode_holb_v2, hv2_holb, hv2_tagged, print_hol_v2_term,
    Digest128, V2Holb, V2ProofOp, V2Record, V2Term, V2Type, DIGEST_ALG_V2, TAG_OP_BASE,
    TAG_TM_ABS, TAG_TM_APP, TAG_TM_BVAR, TAG_TM_CONST, TAG_TM_FVAR, TAG_TY_APP, TAG_TY_VAR,
    V2_CONST_EQ, V2_TY_BOOL, V2_TY_FUN, V2_TY_IND, WIRE_VERSION_V2,
};

use crate::wire::{write_str, write_u16, write_u32, MAGIC_HLD2, TAG_V2_HLD2};

/// Lock 2 §3.2 hole record tag inside `.hld2` streams.
pub const TAG_OP_HOLE: u8 = 0x2E;

// ============================================================================
// AST Types (Lock 2 §3.4)
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProofSketch {
    pub schema_version: u32, // 1
    pub name: String,
    pub assumptions: Vec<(String, V2Term)>,
    pub goal: V2Term,
    pub body: SketchStep,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SketchStep {
    Exact(SketchJust),
    Calc {
        start: V2Term,
        steps: Vec<(V2Term, SketchJust)>,
    },
    Have {
        name: String,
        claim: V2Term,
        by: SketchJust,
        next: Box<SketchStep>,
    },
    Hole {
        hole_id: u32,
        label: String,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SketchJust {
    Refl,
    Beta,
    Hyp(String),
    Sym(Box<SketchJust>),
    Ref {
        thm: String, // 256-hex Digest128
        inst_type: Vec<(u16, V2Type)>,
        inst_term: Vec<(u32, V2Type, V2Term)>,
    },
    Unfold {
        const_ext: u32,
    },
    Cong {
        fun: Box<SketchJust>,
        arg: Box<SketchJust>,
    },
    Rewrite {
        path: Vec<u8>, // 0=fn, 1=arg, 2=abs-body
        rtl: bool,
        eq: Box<SketchJust>,
    },
    Mp {
        imp: Box<SketchJust>,
        ant: Box<SketchJust>,
    },
    AutoMatch,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MatchKind {
    Exact,
    Instance,
    Rewrite { rtl: bool },
    Backchain,
}

impl MatchKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Exact => "exact",
            Self::Instance => "instance",
            Self::Rewrite { .. } => "rewrite",
            Self::Backchain => "backchain",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OracleHit {
    pub thm: Digest128,
    pub kind: MatchKind,
    pub inst_type: Vec<(u16, V2Type)>,
    pub inst_term: Vec<(u32, V2Type, V2Term)>,
    pub subgoals: Vec<V2Term>,
    pub canonical_name: String,
}

pub trait LemmaOracle {
    fn lookup(&self, goal: &V2Term, limit: usize) -> Vec<OracleHit>;
}

/// Theorem & definition context supplied to `compile_sketch`.
#[derive(Debug, Clone, Default)]
pub struct SketchCtx {
    /// Known admitted theorems keyed by their 128-byte `Digest128`.
    pub theorems: BTreeMap<Digest128, V2Term>,
    /// Definitional equality theorems keyed by `const_ext` (`|- Const(ext) = rhs`).
    pub unfolds: BTreeMap<u32, (Digest128, V2Term)>,
}

/// Output of `compile_sketch`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SketchOutput {
    pub is_hld2: bool,
    pub bytes: Vec<u8>,
    pub blob_digest: Digest128,
    pub steps_compiled: usize,
    pub emitted_ops: usize,
    pub hole_count: u32,
    pub final_concl: V2Term,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SketchError {
    pub code: &'static str,
    pub failing_step_index: Option<usize>,
    pub message: String,
}

impl SketchError {
    pub fn new(code: &'static str, step: Option<usize>, msg: impl Into<String>) -> Self {
        Self {
            code,
            failing_step_index: step,
            message: msg.into(),
        }
    }
}

impl fmt::Display for SketchError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl std::error::Error for SketchError {}

// ============================================================================
// Primitive HOL-W Combinators (Lock 1 §1.2)
// ============================================================================

pub fn mk_id_bool() -> V2Term {
    V2Term::abs(V2Type::bool_ty(), V2Term::BVar(0, V2Type::bool_ty()))
}

pub fn mk_k_bool() -> V2Term {
    V2Term::abs(
        V2Type::bool_ty(),
        V2Term::abs(V2Type::bool_ty(), V2Term::BVar(0, V2Type::bool_ty())),
    )
}

pub fn mk_prim_true() -> V2Term {
    let id = mk_id_bool();
    V2Term::eq_typed(
        V2Type::fun_ty(V2Type::bool_ty(), V2Type::bool_ty()),
        id.clone(),
        id,
    )
}

fn shift_free_bvars(tm: &V2Term, cutoff: u32, delta: u32) -> V2Term {
    match tm {
        V2Term::BVar(i, ty) => {
            if *i >= cutoff {
                V2Term::BVar(i + delta, ty.clone())
            } else {
                tm.clone()
            }
        }
        V2Term::FVar(_, _) | V2Term::Const(_, _) => tm.clone(),
        V2Term::App(f, a) => V2Term::app(
            shift_free_bvars(f, cutoff, delta),
            shift_free_bvars(a, cutoff, delta),
        ),
        V2Term::Abs(dom, body) => {
            V2Term::abs(dom.clone(), shift_free_bvars(body, cutoff + 1, delta))
        }
    }
}

pub fn mk_prim_and(p: V2Term, q: V2Term) -> V2Term {
    let f_ty = V2Type::fun_ty(
        V2Type::bool_ty(),
        V2Type::fun_ty(V2Type::bool_ty(), V2Type::bool_ty()),
    );
    let p_s = shift_free_bvars(&p, 0, 1);
    let q_s = shift_free_bvars(&q, 0, 1);
    let lhs = V2Term::abs(
        f_ty.clone(),
        V2Term::app(V2Term::app(V2Term::BVar(0, f_ty.clone()), p_s), q_s),
    );
    let t = mk_prim_true();
    let rhs = V2Term::abs(
        f_ty.clone(),
        V2Term::app(V2Term::app(V2Term::BVar(0, f_ty.clone()), t.clone()), t),
    );
    V2Term::eq_typed(V2Type::fun_ty(f_ty, V2Type::bool_ty()), lhs, rhs)
}

pub fn mk_prim_imp(p: V2Term, q: V2Term) -> V2Term {
    V2Term::eq_typed(V2Type::bool_ty(), mk_prim_and(p.clone(), q), p)
}

pub fn dest_eq(tm: &V2Term) -> Option<(V2Type, &V2Term, &V2Term)> {
    if let V2Term::App(f, rhs) = tm {
        if let V2Term::App(eq_c, lhs) = f.as_ref() {
            if let V2Term::Const(V2_CONST_EQ, ty_args) = eq_c.as_ref() {
                if ty_args.len() == 1 {
                    return Some((ty_args[0].clone(), lhs.as_ref(), rhs.as_ref()));
                }
            }
        }
    }
    None
}

pub fn dest_prim_imp(tm: &V2Term) -> Option<(&V2Term, &V2Term)> {
    let (ty, lhs, rhs) = dest_eq(tm)?;
    if ty != V2Type::bool_ty() {
        return None;
    }
    let (_, l_abs, _) = dest_eq(lhs)?;
    if let V2Term::Abs(_, body) = l_abs {
        if let V2Term::App(f_p, q) = body.as_ref() {
            if let V2Term::App(_, p) = f_p.as_ref() {
                if p.as_ref() == rhs {
                    return Some((p.as_ref(), q.as_ref()));
                }
            }
        }
    }
    None
}

pub fn infer_term_type(tm: &V2Term) -> Result<V2Type, SketchError> {
    match tm {
        V2Term::BVar(_, ty) | V2Term::FVar(_, ty) => Ok(ty.clone()),
        V2Term::Const(V2_CONST_EQ, tys) => {
            let t = tys
                .first()
                .ok_or_else(|| SketchError::new("E_TYPE", None, "EQ missing type arg"))?;
            Ok(V2Type::fun_ty(
                t.clone(),
                V2Type::fun_ty(t.clone(), V2Type::bool_ty()),
            ))
        }
        V2Term::Const(_, tys) => Ok(tys.first().cloned().unwrap_or_else(V2Type::bool_ty)),
        V2Term::Abs(dom, body) => Ok(V2Type::fun_ty(dom.clone(), infer_term_type(body)?)),
        V2Term::App(f, arg) => match infer_term_type(f)? {
            V2Type::App(V2_TY_FUN, args) if args.len() == 2 => Ok(args[1].clone()),
            _ => {
                let _ = arg;
                Ok(V2Type::bool_ty())
            }
        },
    }
}

pub fn subst_bvar_zero(body: &V2Term, arg: &V2Term) -> V2Term {
    subst_bvar_rec(body, 0, arg)
}

fn shift_bvars(tm: &V2Term, cutoff: u32, delta: u32) -> V2Term {
    match tm {
        V2Term::BVar(i, ty) => {
            if *i >= cutoff {
                V2Term::BVar(i.saturating_add(delta), ty.clone())
            } else {
                tm.clone()
            }
        }
        V2Term::FVar(_, _) | V2Term::Const(_, _) => tm.clone(),
        V2Term::App(f, a) => V2Term::app(shift_bvars(f, cutoff, delta), shift_bvars(a, cutoff, delta)),
        V2Term::Abs(dom, body) => V2Term::abs(dom.clone(), shift_bvars(body, cutoff + 1, delta)),
    }
}

fn subst_bvar_rec(tm: &V2Term, depth: u32, arg: &V2Term) -> V2Term {
    match tm {
        V2Term::BVar(i, ty) => {
            if *i == depth {
                shift_bvars(arg, 0, depth)
            } else if *i > depth {
                V2Term::BVar(*i - 1, ty.clone())
            } else {
                tm.clone()
            }
        }
        V2Term::FVar(_, _) | V2Term::Const(_, _) => tm.clone(),
        V2Term::App(f, a) => {
            V2Term::app(subst_bvar_rec(f, depth, arg), subst_bvar_rec(a, depth, arg))
        }
        V2Term::Abs(dom, body) => {
            V2Term::abs(dom.clone(), subst_bvar_rec(body, depth + 1, arg))
        }
    }
}

pub fn apply_type_inst_ty(ty: &V2Type, inst: &BTreeMap<u16, V2Type>) -> V2Type {
    match ty {
        V2Type::Var(v) => inst.get(v).cloned().unwrap_or(V2Type::Var(*v)),
        V2Type::App(c, args) => {
            V2Type::App(*c, args.iter().map(|a| apply_type_inst_ty(a, inst)).collect())
        }
    }
}

pub fn apply_type_inst_tm(tm: &V2Term, inst: &BTreeMap<u16, V2Type>) -> V2Term {
    match tm {
        V2Term::BVar(i, ty) => V2Term::BVar(*i, apply_type_inst_ty(ty, inst)),
        V2Term::FVar(id, ty) => V2Term::FVar(*id, apply_type_inst_ty(ty, inst)),
        V2Term::Const(c, tys) => V2Term::Const(
            *c,
            tys.iter().map(|t| apply_type_inst_ty(t, inst)).collect(),
        ),
        V2Term::App(f, a) => {
            V2Term::app(apply_type_inst_tm(f, inst), apply_type_inst_tm(a, inst))
        }
        V2Term::Abs(dom, body) => {
            V2Term::abs(apply_type_inst_ty(dom, inst), apply_type_inst_tm(body, inst))
        }
    }
}

pub fn apply_term_inst(tm: &V2Term, inst: &BTreeMap<(u32, Vec<u8>), (V2Type, V2Term)>) -> V2Term {
    match tm {
        V2Term::FVar(id, ty) => {
            let key = (*id, canon_type(ty).unwrap_or_default());
            inst.get(&key)
                .map(|(_, repl)| repl.clone())
                .unwrap_or_else(|| tm.clone())
        }
        V2Term::BVar(_, _) | V2Term::Const(_, _) => tm.clone(),
        V2Term::App(f, a) => V2Term::app(apply_term_inst(f, inst), apply_term_inst(a, inst)),
        V2Term::Abs(dom, body) => V2Term::abs(dom.clone(), apply_term_inst(body, inst)),
    }
}

// ============================================================================
// Local One-Way First-Order Matcher (Lock 2 §3.3 & §3.4)
// ============================================================================

fn has_bvar_below(tm: &V2Term, depth: u32) -> bool {
    match tm {
        V2Term::BVar(i, _) => *i >= depth,
        V2Term::FVar(_, _) | V2Term::Const(_, _) => false,
        V2Term::App(f, a) => has_bvar_below(f, depth) || has_bvar_below(a, depth),
        V2Term::Abs(_, body) => has_bvar_below(body, depth + 1),
    }
}

pub fn match_type_one_way(
    pat: &V2Type,
    goal: &V2Type,
    ty_env: &mut BTreeMap<u16, V2Type>,
) -> bool {
    match pat {
        V2Type::Var(v) => match ty_env.get(v) {
            Some(prev) => prev == goal,
            None => {
                ty_env.insert(*v, goal.clone());
                true
            }
        },
        V2Type::App(pc, pargs) => match goal {
            V2Type::App(gc, gargs) if pc == gc && pargs.len() == gargs.len() => pargs
                .iter()
                .zip(gargs.iter())
                .all(|(p, g)| match_type_one_way(p, g, ty_env)),
            _ => false,
        },
    }
}

pub fn match_term_one_way(
    pat: &V2Term,
    goal: &V2Term,
    ty_env: &mut BTreeMap<u16, V2Type>,
    tm_env: &mut BTreeMap<(u32, Vec<u8>), (V2Type, V2Term)>,
    binder_depth: u32,
) -> bool {
    match pat {
        V2Term::FVar(id, pty) => {
            if has_bvar_below(goal, binder_depth) {
                return false;
            }
            if let Ok(gty) = infer_term_type(goal) {
                if !match_type_one_way(pty, &gty, ty_env) {
                    return false;
                }
            }
            let instantiated_ty = apply_type_inst_ty(pty, ty_env);
            let key = (*id, canon_type(&instantiated_ty).unwrap_or_default());
            match tm_env.get(&key) {
                Some((_, prev)) => prev == goal,
                None => {
                    tm_env.insert(key, (instantiated_ty, goal.clone()));
                    true
                }
            }
        }
        V2Term::BVar(pi, pty) => match goal {
            V2Term::BVar(gi, gty) if pi == gi => match_type_one_way(pty, gty, ty_env),
            _ => false,
        },
        V2Term::Const(pc, ptys) => match goal {
            V2Term::Const(gc, gtys) if pc == gc && ptys.len() == gtys.len() => ptys
                .iter()
                .zip(gtys.iter())
                .all(|(p, g)| match_type_one_way(p, g, ty_env)),
            _ => false,
        },
        V2Term::App(pf, pa) => match goal {
            V2Term::App(gf, ga) => {
                match_term_one_way(pf, gf, ty_env, tm_env, binder_depth)
                    && match_term_one_way(pa, ga, ty_env, tm_env, binder_depth)
            }
            _ => false,
        },
        V2Term::Abs(pdom, pbody) => match goal {
            V2Term::Abs(gdom, gbody) => {
                match_type_one_way(pdom, gdom, ty_env)
                    && match_term_one_way(pbody, gbody, ty_env, tm_env, binder_depth + 1)
            }
            _ => false,
        },
    }
}

// ============================================================================
// Pure-Rust v2 Proof Stream Builder (HOLB / HLD2)
// ============================================================================

#[derive(Debug, Clone)]
pub enum DraftRecord {
    V2(V2Record),
    Hole {
        hole_id: u32,
        hyps: Vec<u32>,
        concl: u32,
        label: String,
    },
}

#[derive(Debug, Clone)]
pub struct StepInfo {
    pub step_idx: u32,
    pub concl: V2Term,
    pub hyps: Vec<V2Term>,
}

pub struct ProofEmitter {
    ty_map: BTreeMap<Vec<u8>, u32>,
    tm_map: BTreeMap<Vec<u8>, u32>,
    records: Vec<DraftRecord>,
    next_ty: u32,
    next_tm: u32,
    next_step: u32,
    hole_count: u32,
}

impl Default for ProofEmitter {
    fn default() -> Self {
        Self::new()
    }
}

impl ProofEmitter {
    pub fn new() -> Self {
        Self {
            ty_map: BTreeMap::new(),
            tm_map: BTreeMap::new(),
            records: Vec::new(),
            next_ty: 0,
            next_tm: 0,
            next_step: 0,
            hole_count: 0,
        }
    }

    pub fn emit_ty(&mut self, ty: &V2Type) -> u32 {
        let key = canon_type(ty).unwrap_or_default();
        if let Some(&id) = self.ty_map.get(&key) {
            return id;
        }
        let rec = match ty {
            V2Type::Var(v) => V2Record::TyVar { var_id: *v },
            V2Type::App(ctor, args) => {
                let ids: Vec<u32> = args.iter().map(|a| self.emit_ty(a)).collect();
                V2Record::TyApp {
                    ctor_ext: *ctor,
                    args: ids,
                }
            }
        };
        let id = self.next_ty;
        self.next_ty += 1;
        self.records.push(DraftRecord::V2(rec));
        self.ty_map.insert(key, id);
        id
    }

    pub fn emit_tm(&mut self, tm: &V2Term) -> u32 {
        let key = canon_term(tm).unwrap_or_default();
        if let Some(&id) = self.tm_map.get(&key) {
            return id;
        }
        let rec = match tm {
            V2Term::BVar(idx, ty) => {
                let tid = self.emit_ty(ty);
                V2Record::TmBVar {
                    idx: *idx,
                    ty_idx: tid,
                }
            }
            V2Term::FVar(vid, ty) => {
                let tid = self.emit_ty(ty);
                V2Record::TmFVar {
                    id: *vid,
                    ty_idx: tid,
                }
            }
            V2Term::Const(ext, tys) => {
                let tids: Vec<u32> = tys.iter().map(|t| self.emit_ty(t)).collect();
                V2Record::TmConst {
                    const_ext: *ext,
                    ty_args: tids,
                }
            }
            V2Term::App(f, a) => {
                let fid = self.emit_tm(f);
                let aid = self.emit_tm(a);
                V2Record::TmApp {
                    fn_idx: fid,
                    arg_idx: aid,
                }
            }
            V2Term::Abs(dom, body) => {
                let did = self.emit_ty(dom);
                let bid = self.emit_tm(body);
                V2Record::TmAbs {
                    dom_ty_idx: did,
                    body_tm_idx: bid,
                }
            }
        };
        let id = self.next_tm;
        self.next_tm += 1;
        self.records.push(DraftRecord::V2(rec));
        self.tm_map.insert(key, id);
        id
    }

    fn push_op(&mut self, op: V2ProofOp, concl: V2Term, hyps: Vec<V2Term>) -> StepInfo {
        let idx = self.next_step;
        self.next_step += 1;
        self.records.push(DraftRecord::V2(V2Record::Op(op)));
        StepInfo {
            step_idx: idx,
            concl,
            hyps,
        }
    }

    fn union_hyps(a: &[V2Term], b: &[V2Term]) -> Vec<V2Term> {
        let mut out = a.to_vec();
        for h in b {
            if !out.contains(h) {
                out.push(h.clone());
            }
        }
        out
    }

    pub fn refl(&mut self, tm: &V2Term) -> Result<StepInfo, SketchError> {
        let ty = infer_term_type(tm)?;
        let tid = self.emit_tm(tm);
        Ok(self.push_op(
            V2ProofOp::Refl { term: tid },
            V2Term::eq_typed(ty, tm.clone(), tm.clone()),
            Vec::new(),
        ))
    }

    pub fn assume(&mut self, p: &V2Term) -> StepInfo {
        let tid = self.emit_tm(p);
        self.push_op(V2ProofOp::Assume { prop: tid }, p.clone(), vec![p.clone()])
    }

    pub fn beta(&mut self, abs_t: &V2Term, arg: &V2Term) -> Result<StepInfo, SketchError> {
        let (dom, body) = match abs_t {
            V2Term::Abs(d, b) => (d.clone(), b.as_ref()),
            _ => {
                return Err(SketchError::new(
                    "E_BETA",
                    None,
                    "BETA expects an abstraction on the LHS",
                ));
            }
        };
        let _ = dom;
        let res = subst_bvar_zero(body, arg);
        let res_ty = infer_term_type(&res)?;
        let aid = self.emit_tm(abs_t);
        let arg_id = self.emit_tm(arg);
        let lhs = V2Term::app(abs_t.clone(), arg.clone());
        Ok(self.push_op(
            V2ProofOp::Beta {
                abs_t: aid,
                arg: arg_id,
            },
            V2Term::eq_typed(res_ty, lhs, res),
            Vec::new(),
        ))
    }

    pub fn trans(&mut self, s1: &StepInfo, s2: &StepInfo) -> Result<StepInfo, SketchError> {
        let (ty1, a, b1) = dest_eq(&s1.concl)
            .ok_or_else(|| SketchError::new("E_TRANS", None, "TRANS lhs is not an equality"))?;
        let (ty2, b2, c) = dest_eq(&s2.concl)
            .ok_or_else(|| SketchError::new("E_TRANS", None, "TRANS rhs is not an equality"))?;
        if ty1 != ty2 || b1 != b2 {
            return Err(SketchError::new(
                "E_TRANS_MISMATCH",
                None,
                "TRANS middle terms do not match",
            ));
        }
        let hyps = Self::union_hyps(&s1.hyps, &s2.hyps);
        Ok(self.push_op(
            V2ProofOp::Trans {
                s1: s1.step_idx,
                s2: s2.step_idx,
            },
            V2Term::eq_typed(ty1, a.clone(), c.clone()),
            hyps,
        ))
    }

    pub fn mk_comb(&mut self, s1: &StepInfo, s2: &StepInfo) -> Result<StepInfo, SketchError> {
        let (fty, f, g) = dest_eq(&s1.concl)
            .ok_or_else(|| SketchError::new("E_MK_COMB", None, "MK_COMB fn is not an equality"))?;
        let (_aty, x, y) = dest_eq(&s2.concl).ok_or_else(|| {
            SketchError::new("E_MK_COMB", None, "MK_COMB arg is not an equality")
        })?;
        let cod = match fty {
            V2Type::App(V2_TY_FUN, args) if args.len() == 2 => args[1].clone(),
            _ => {
                return Err(SketchError::new(
                    "E_MK_COMB_TY",
                    None,
                    "MK_COMB fn does not have function type",
                ));
            }
        };
        let hyps = Self::union_hyps(&s1.hyps, &s2.hyps);
        Ok(self.push_op(
            V2ProofOp::MkComb {
                s1: s1.step_idx,
                s2: s2.step_idx,
            },
            V2Term::eq_typed(
                cod,
                V2Term::app(f.clone(), x.clone()),
                V2Term::app(g.clone(), y.clone()),
            ),
            hyps,
        ))
    }

    pub fn abs(
        &mut self,
        var_id: u32,
        var_ty: &V2Type,
        s: &StepInfo,
    ) -> Result<StepInfo, SketchError> {
        let (ty, lhs, rhs) = dest_eq(&s.concl)
            .ok_or_else(|| SketchError::new("E_ABS", None, "ABS expects an equality"))?;
        let ty_id = self.emit_ty(var_ty);
        let abs_l = V2Term::abs(var_ty.clone(), abstract_fvar(lhs, var_id, var_ty, 0));
        let abs_r = V2Term::abs(var_ty.clone(), abstract_fvar(rhs, var_id, var_ty, 0));
        Ok(self.push_op(
            V2ProofOp::Abs {
                fvar_id: var_id,
                ty: ty_id,
                step: s.step_idx,
            },
            V2Term::eq_typed(V2Type::fun_ty(var_ty.clone(), ty), abs_l, abs_r),
            s.hyps.clone(),
        ))
    }

    pub fn eq_mp(&mut self, s_eq: &StepInfo, s_p: &StepInfo) -> Result<StepInfo, SketchError> {
        let (_, lhs, rhs) = dest_eq(&s_eq.concl)
            .ok_or_else(|| SketchError::new("E_EQ_MP", None, "EQ_MP first arg not equality"))?;
        if lhs != &s_p.concl {
            return Err(SketchError::new(
                "E_EQ_MP_MISMATCH",
                None,
                "EQ_MP antecedent mismatch",
            ));
        }
        let hyps = Self::union_hyps(&s_eq.hyps, &s_p.hyps);
        Ok(self.push_op(
            V2ProofOp::EqMp {
                s_eq: s_eq.step_idx,
                s_p: s_p.step_idx,
            },
            rhs.clone(),
            hyps,
        ))
    }

    pub fn deduct_antisym(&mut self, s1: &StepInfo, s2: &StepInfo) -> StepInfo {
        let mut hyps = Vec::new();
        for h in &s1.hyps {
            if h != &s2.concl && !hyps.contains(h) {
                hyps.push(h.clone());
            }
        }
        for h in &s2.hyps {
            if h != &s1.concl && !hyps.contains(h) {
                hyps.push(h.clone());
            }
        }
        self.push_op(
            V2ProofOp::DeductAntisym {
                s1: s1.step_idx,
                s2: s2.step_idx,
            },
            V2Term::eq_typed(V2Type::bool_ty(), s1.concl.clone(), s2.concl.clone()),
            hyps,
        )
    }

    pub fn inst_type(
        &mut self,
        s: &StepInfo,
        inst: &[(u16, V2Type)],
    ) -> StepInfo {
        if inst.is_empty() {
            return s.clone();
        }
        let mut map = BTreeMap::new();
        let mut pairs = Vec::with_capacity(inst.len());
        for (v, ty) in inst {
            map.insert(*v, ty.clone());
            let tid = self.emit_ty(ty);
            pairs.push((*v, tid));
        }
        let new_concl = apply_type_inst_tm(&s.concl, &map);
        let new_hyps: Vec<V2Term> = s.hyps.iter().map(|h| apply_type_inst_tm(h, &map)).collect();
        self.push_op(
            V2ProofOp::InstType {
                step: s.step_idx,
                subst: pairs,
            },
            new_concl,
            new_hyps,
        )
    }

    pub fn inst_term(
        &mut self,
        s: &StepInfo,
        inst: &[(u32, V2Type, V2Term)],
    ) -> StepInfo {
        if inst.is_empty() {
            return s.clone();
        }
        let mut map = BTreeMap::new();
        let mut triples = Vec::with_capacity(inst.len());
        for (vid, vty, repl) in inst {
            map.insert(
                (*vid, canon_type(vty).unwrap_or_default()),
                (vty.clone(), repl.clone()),
            );
            let tid = self.emit_ty(vty);
            let rid = self.emit_tm(repl);
            triples.push((*vid, tid, rid));
        }
        let new_concl = apply_term_inst(&s.concl, &map);
        let new_hyps: Vec<V2Term> = s.hyps.iter().map(|h| apply_term_inst(h, &map)).collect();
        self.push_op(
            V2ProofOp::InstTerm {
                step: s.step_idx,
                subst: triples,
            },
            new_concl,
            new_hyps,
        )
    }

    pub fn ref_thm(&mut self, digest: Digest128, concl: V2Term) -> StepInfo {
        self.push_op(V2ProofOp::RefThm { digest }, concl, Vec::new())
    }

    /// Lock 2 §3.2 exact 5-op `SYM` gadget (`Γ |- a = b` -> `Γ |- b = a`).
    pub fn sym(&mut self, s: &StepInfo) -> Result<StepInfo, SketchError> {
        let (ty, a, _) = dest_eq(&s.concl)
            .ok_or_else(|| SketchError::new("E_SYM", None, "SYM requires an equality"))?;
        let eq_c = V2Term::Const(V2_CONST_EQ, vec![ty]);
        let r1 = self.refl(&eq_c)?;
        let r2 = self.mk_comb(&r1, s)?;
        let r3 = self.refl(a)?;
        let r4 = self.mk_comb(&r2, &r3)?;
        self.eq_mp(&r4, &r3)
    }

    /// Lock 2 §3.2 exact 7-op `EQT_ELIM` gadget (`Γ |- q = T` -> `Γ |- q`).
    pub fn eqt_elim(&mut self, s: &StepInfo) -> Result<StepInfo, SketchError> {
        let t = self.sym(s)?;
        let u = self.refl(&mk_id_bool())?;
        self.eq_mp(&t, &u)
    }

    /// `EQT_INTRO` gadget (`Γ |- p` -> `Γ |- p = T`).
    pub fn eqt_intro(&mut self, s: &StepInfo) -> Result<StepInfo, SketchError> {
        let t = self.refl(&mk_id_bool())?;
        Ok(self.deduct_antisym(s, &t))
    }

    /// Lock 2 §3.2 exact 30-op `AND_ELIM2` gadget (`Γ |- and(p,q)` -> `Γ |- q`).
    pub fn and_elim2(&mut self, s: &StepInfo) -> Result<StepInfo, SketchError> {
        let (_, lhs, rhs) = dest_eq(&s.concl)
            .ok_or_else(|| SketchError::new("E_AND_ELIM2", None, "expected prim AND equality"))?;
        let (p, q) = match lhs {
            V2Term::Abs(_, body) => match body.as_ref() {
                V2Term::App(fp, q) => match fp.as_ref() {
                    V2Term::App(_, p) => (p.as_ref().clone(), q.as_ref().clone()),
                    _ => return Err(SketchError::new("E_AND_ELIM2", None, "malformed AND lhs")),
                },
                _ => return Err(SketchError::new("E_AND_ELIM2", None, "malformed AND lhs")),
            },
            _ => return Err(SketchError::new("E_AND_ELIM2", None, "malformed AND lhs")),
        };
        let k = mk_k_bool();
        let i_b = mk_id_bool();
        let t_b = mk_prim_true();
        let g1 = self.refl(&k)?;
        let g2 = self.mk_comb(s, &g1)?;
        let g3 = self.beta(lhs, &k)?;
        let g4 = self.beta(&k, &p)?;
        let g5 = self.refl(&q)?;
        let g6 = self.mk_comb(&g4, &g5)?;
        let g7 = self.beta(&i_b, &q)?;
        let g8 = self.trans(&g6, &g7)?;
        let g9 = self.trans(&g3, &g8)?;
        let g10 = self.beta(rhs, &k)?;
        let g11 = self.beta(&k, &t_b)?;
        let g12 = self.refl(&t_b)?;
        let g13 = self.mk_comb(&g11, &g12)?;
        let g14 = self.beta(&i_b, &t_b)?;
        let g15 = self.trans(&g13, &g14)?;
        let g16 = self.trans(&g10, &g15)?;
        let g17 = self.sym(&g9)?;
        let g18 = self.trans(&g17, &g2)?;
        let g19 = self.trans(&g18, &g16)?;
        self.eqt_elim(&g19)
    }

    /// Lock 2 §3.2 `MP` gadget (`Γ |- imp(p, q)` and `Δ |- p` -> `Γ ∪ Δ |- q`).
    pub fn mp(&mut self, s_imp: &StepInfo, s_ant: &StepInfo) -> Result<StepInfo, SketchError> {
        let sym_imp = self.sym(s_imp)?;
        let s_and = self.eq_mp(&sym_imp, s_ant)?;
        self.and_elim2(&s_and)
    }

    /// `DISCH` gadget (Lock 2 §3.4): discharges `p` from `Γ ∪ {p} |- q` into `Γ |- imp(p, q)`.
    pub fn disch(&mut self, p: &V2Term, s_q: &StepInfo) -> Result<StepInfo, SketchError> {
        let a_p = self.assume(p);
        let p_eq_t = self.eqt_intro(&a_p)?;
        let q_eq_t = self.eqt_intro(s_q)?;

        let f_ty = V2Type::fun_ty(
            V2Type::bool_ty(),
            V2Type::fun_ty(V2Type::bool_ty(), V2Type::bool_ty()),
        );
        let f_var_id = 0x7FFF_FFE0u32;
        let f_var = V2Term::FVar(f_var_id, f_ty.clone());
        let rf = self.refl(&f_var)?;
        let fp_eq_ft = self.mk_comb(&rf, &p_eq_t)?;
        let fpq_eq_ftt = self.mk_comb(&fp_eq_ft, &q_eq_t)?;
        // {p} ∪ Γ |- (λf. f p q) = (λf. f T T) i.e. and(p, q)
        let s_and_from_p = self.abs(f_var_id, &f_ty, &fpq_eq_ftt)?;

        // {and(p, q)} |- p via AND_ELIM1 with k1 = λx. λy. x
        let and_pq = mk_prim_and(p.clone(), s_q.concl.clone());
        let a_and = self.assume(&and_pq);
        let s_p_from_and = self.and_elim1(&a_and)?;

        // DEDUCT_ANTISYM gives Γ |- and(p, q) = p, which IS prim `imp(p, q)`!
        Ok(self.deduct_antisym(&s_and_from_p, &s_p_from_and))
    }

    /// `AND_ELIM1` (`Γ |- and(p, q)` -> `Γ |- p`) using `k1 = λx:bool. λy:bool. x`.
    pub fn and_elim1(&mut self, s: &StepInfo) -> Result<StepInfo, SketchError> {
        let (_, lhs, rhs) = dest_eq(&s.concl)
            .ok_or_else(|| SketchError::new("E_AND_ELIM1", None, "expected prim AND equality"))?;
        let (p, q) = match lhs {
            V2Term::Abs(_, body) => match body.as_ref() {
                V2Term::App(fp, q) => match fp.as_ref() {
                    V2Term::App(_, p) => (p.as_ref().clone(), q.as_ref().clone()),
                    _ => return Err(SketchError::new("E_AND_ELIM1", None, "malformed AND lhs")),
                },
                _ => return Err(SketchError::new("E_AND_ELIM1", None, "malformed AND lhs")),
            },
            _ => return Err(SketchError::new("E_AND_ELIM1", None, "malformed AND lhs")),
        };
        let k1 = V2Term::abs(
            V2Type::bool_ty(),
            V2Term::abs(V2Type::bool_ty(), V2Term::BVar(1, V2Type::bool_ty())),
        );
        let const_p = V2Term::abs(V2Type::bool_ty(), p.clone());
        let t_b = mk_prim_true();
        let const_t = V2Term::abs(V2Type::bool_ty(), t_b.clone());

        let g1 = self.refl(&k1)?;
        let g2 = self.mk_comb(s, &g1)?;
        let g3 = self.beta(lhs, &k1)?;
        let g4 = self.beta(&k1, &p)?;
        let g5 = self.refl(&q)?;
        let g6 = self.mk_comb(&g4, &g5)?;
        let g7 = self.beta(&const_p, &q)?;
        let g8 = self.trans(&g6, &g7)?;
        let g9 = self.trans(&g3, &g8)?;
        let g10 = self.beta(rhs, &k1)?;
        let g11 = self.beta(&k1, &t_b)?;
        let g12 = self.refl(&t_b)?;
        let g13 = self.mk_comb(&g11, &g12)?;
        let g14 = self.beta(&const_t, &t_b)?;
        let g15 = self.trans(&g13, &g14)?;
        let g16 = self.trans(&g10, &g15)?;
        let g17 = self.sym(&g9)?;
        let g18 = self.trans(&g17, &g2)?;
        let g19 = self.trans(&g18, &g16)?;
        self.eqt_elim(&g19)
    }

    /// Emits a `0x2E HOLE` record (Lock 2 §3.2) with canonically sorted hypotheses.
    pub fn emit_hole(
        &mut self,
        hyps: &[V2Term],
        concl: &V2Term,
        label: &str,
    ) -> Result<StepInfo, SketchError> {
        let mut canon_hyps: Vec<(Vec<u8>, V2Term)> = Vec::with_capacity(hyps.len());
        for h in hyps {
            let cb = canon_term(h)
                .map_err(|e| SketchError::new("E_CANON", None, format!("canon hyp failed: {e}")))?;
            canon_hyps.push((cb, h.clone()));
        }
        canon_hyps.sort_by(|a, b| a.0.cmp(&b.0));
        canon_hyps.dedup_by(|a, b| a.0 == b.0);

        let mut hyp_ids = Vec::with_capacity(canon_hyps.len());
        let mut ordered_hyps = Vec::with_capacity(canon_hyps.len());
        for (_, h) in canon_hyps {
            hyp_ids.push(self.emit_tm(&h));
            ordered_hyps.push(h);
        }
        let cid = self.emit_tm(concl);
        let hole_id = self.hole_count;
        self.hole_count += 1;
        let idx = self.next_step;
        self.next_step += 1;
        self.records.push(DraftRecord::Hole {
            hole_id,
            hyps: hyp_ids,
            concl: cid,
            label: label.to_owned(),
        });
        Ok(StepInfo {
            step_idx: idx,
            concl: concl.clone(),
            hyps: ordered_hyps,
        })
    }

    /// Encodes the proof stream to `.holb` (if 0 holes) or `.hld2` (if >= 1 holes).
    pub fn finish(self) -> Result<(bool, Vec<u8>, Digest128, usize, u32), SketchError> {
        let emitted_ops = self.next_step as usize;
        if self.hole_count == 0 {
            let mut v2_recs = Vec::with_capacity(self.records.len());
            for r in self.records {
                match r {
                    DraftRecord::V2(rec) => v2_recs.push(rec),
                    DraftRecord::Hole { .. } => {
                        return Err(SketchError::new(
                            "E_INTERNAL",
                            None,
                            "unexpected hole record in zero-hole stream",
                        ));
                    }
                }
            }
            let bytes = encode_holb_v2(&V2Holb { records: v2_recs }).map_err(|e| {
                SketchError::new("E_ENCODE_HOLB", None, format!("encode_holb_v2 failed: {e}"))
            })?;
            let digest = hv2_holb(&bytes);
            Ok((false, bytes, digest, emitted_ops, 0))
        } else {
            let mut out = Vec::new();
            out.extend_from_slice(MAGIC_HLD2);
            out.push(WIRE_VERSION_V2);
            out.push(DIGEST_ALG_V2);
            write_u16(&mut out, 0u16);
            write_u32(&mut out, self.records.len() as u32);
            for r in &self.records {
                encode_draft_record(r, &mut out)?;
            }
            let digest = hv2_tagged(TAG_V2_HLD2, &out);
            Ok((true, out, digest, emitted_ops, self.hole_count))
        }
    }
}

fn abstract_fvar(tm: &V2Term, var_id: u32, var_ty: &V2Type, depth: u32) -> V2Term {
    match tm {
        V2Term::FVar(id, ty) if *id == var_id && ty == var_ty => V2Term::BVar(depth, ty.clone()),
        V2Term::FVar(_, _) | V2Term::Const(_, _) => tm.clone(),
        V2Term::BVar(i, ty) => {
            if *i >= depth {
                V2Term::BVar(i + 1, ty.clone())
            } else {
                tm.clone()
            }
        }
        V2Term::App(f, a) => V2Term::app(
            abstract_fvar(f, var_id, var_ty, depth),
            abstract_fvar(a, var_id, var_ty, depth),
        ),
        V2Term::Abs(dom, body) => V2Term::abs(
            dom.clone(),
            abstract_fvar(body, var_id, var_ty, depth + 1),
        ),
    }
}

fn encode_draft_record(rec: &DraftRecord, out: &mut Vec<u8>) -> Result<(), SketchError> {
    match rec {
        DraftRecord::V2(v2) => match v2 {
            V2Record::TyVar { var_id } => {
                out.push(TAG_TY_VAR);
                write_u16(out, *var_id);
            }
            V2Record::TyApp { ctor_ext, args } => {
                out.push(TAG_TY_APP);
                write_u32(out, *ctor_ext);
                write_u16(out, args.len() as u16);
                for &a in args {
                    write_u32(out, a);
                }
            }
            V2Record::TmBVar { idx, ty_idx } => {
                out.push(TAG_TM_BVAR);
                write_u32(out, *idx);
                write_u32(out, *ty_idx);
            }
            V2Record::TmFVar { id, ty_idx } => {
                out.push(TAG_TM_FVAR);
                write_u32(out, *id);
                write_u32(out, *ty_idx);
            }
            V2Record::TmConst { const_ext, ty_args } => {
                out.push(TAG_TM_CONST);
                write_u32(out, *const_ext);
                write_u16(out, ty_args.len() as u16);
                for &t in ty_args {
                    write_u32(out, t);
                }
            }
            V2Record::TmApp { fn_idx, arg_idx } => {
                out.push(TAG_TM_APP);
                write_u32(out, *fn_idx);
                write_u32(out, *arg_idx);
            }
            V2Record::TmAbs {
                dom_ty_idx,
                body_tm_idx,
            } => {
                out.push(TAG_TM_ABS);
                write_u32(out, *dom_ty_idx);
                write_u32(out, *body_tm_idx);
            }
            V2Record::Op(op) => match op {
                V2ProofOp::Refl { term } => {
                    out.push(TAG_OP_BASE);
                    write_u32(out, *term);
                }
                V2ProofOp::Trans { s1, s2 } => {
                    out.push(TAG_OP_BASE + 1);
                    write_u32(out, *s1);
                    write_u32(out, *s2);
                }
                V2ProofOp::MkComb { s1, s2 } => {
                    out.push(TAG_OP_BASE + 2);
                    write_u32(out, *s1);
                    write_u32(out, *s2);
                }
                V2ProofOp::Abs { fvar_id, ty, step } => {
                    out.push(TAG_OP_BASE + 3);
                    write_u32(out, *fvar_id);
                    write_u32(out, *ty);
                    write_u32(out, *step);
                }
                V2ProofOp::Beta { abs_t, arg } => {
                    out.push(TAG_OP_BASE + 4);
                    write_u32(out, *abs_t);
                    write_u32(out, *arg);
                }
                V2ProofOp::Assume { prop } => {
                    out.push(TAG_OP_BASE + 5);
                    write_u32(out, *prop);
                }
                V2ProofOp::EqMp { s_eq, s_p } => {
                    out.push(TAG_OP_BASE + 6);
                    write_u32(out, *s_eq);
                    write_u32(out, *s_p);
                }
                V2ProofOp::DeductAntisym { s1, s2 } => {
                    out.push(TAG_OP_BASE + 7);
                    write_u32(out, *s1);
                    write_u32(out, *s2);
                }
                V2ProofOp::InstType { step, subst } => {
                    out.push(TAG_OP_BASE + 8);
                    write_u32(out, subst.len() as u32);
                    for &(v, t) in subst {
                        write_u16(out, v);
                        write_u32(out, t);
                    }
                    write_u32(out, *step);
                }
                V2ProofOp::InstTerm { step, subst } => {
                    out.push(TAG_OP_BASE + 9);
                    write_u32(out, subst.len() as u32);
                    for &(id, ty, tm) in subst {
                        write_u32(out, id);
                        write_u32(out, ty);
                        write_u32(out, tm);
                    }
                    write_u32(out, *step);
                }
                V2ProofOp::RefThm { digest } => {
                    out.push(TAG_OP_BASE + 13);
                    out.extend_from_slice(digest.as_bytes());
                }
                V2ProofOp::DefConst { .. }
                | V2ProofOp::DefType { .. }
                | V2ProofOp::Axiom { .. } => {
                    return Err(SketchError::new(
                        "E_FRAGMENT_DEFINES",
                        None,
                        "ProofSketch/.hld2 drafts must not emit DEF_CONST/DEF_TYPE/AXIOM",
                    ));
                }
            },
        },
        DraftRecord::Hole {
            hole_id,
            hyps,
            concl,
            label,
        } => {
            out.push(TAG_OP_HOLE);
            write_u32(out, *hole_id);
            write_u32(out, hyps.len() as u32);
            for &h in hyps {
                write_u32(out, h);
            }
            write_u32(out, *concl);
            write_str(out, label);
        }
    }
    Ok(())
}

// ============================================================================
// Sketch Compiler (`compile_sketch`, Lock 2 §3.4)
// ============================================================================

pub fn compile_sketch(
    sketch: &ProofSketch,
    ctx: &SketchCtx,
    oracle: Option<&dyn LemmaOracle>,
) -> Result<SketchOutput, SketchError> {
    if sketch.schema_version != 1 {
        return Err(SketchError::new(
            "E_SCHEMA",
            None,
            format!("unsupported ProofSketch schema_version {}", sketch.schema_version),
        ));
    }

    let mut em = ProofEmitter::new();
    let mut env: BTreeMap<String, StepInfo> = BTreeMap::new();
    let mut active_hyps: Vec<V2Term> = Vec::new();
    for (name, term) in &sketch.assumptions {
        let s = em.assume(term);
        env.insert(name.clone(), s);
        active_hyps.push(term.clone());
    }

    let mut steps_compiled = 0usize;
    let body_step = compile_step(
        &sketch.body,
        &sketch.goal,
        &mut em,
        &mut env,
        &active_hyps,
        ctx,
        oracle,
        &mut steps_compiled,
    )?;

    if body_step.concl != sketch.goal {
        let mut exp_s = String::new();
        let mut got_s = String::new();
        print_hol_v2_term(&sketch.goal, &mut exp_s);
        print_hol_v2_term(&body_step.concl, &mut got_s);
        return Err(SketchError::new(
            "E_GOAL_MISMATCH",
            Some(steps_compiled),
            format!("sketch body proved `{got_s}`, expected `{exp_s}`"),
        ));
    }

    // Discharge declared assumptions in reverse order so final theorem is
    // `|- imp(a_1, imp(a_2, ... imp(a_n, goal)))` (Lock 2 §3.4).
    let mut final_step = body_step;
    for (_, a_tm) in sketch.assumptions.iter().rev() {
        final_step = em.disch(a_tm, &final_step)?;
    }

    let final_concl = final_step.concl;
    let (is_hld2, bytes, blob_digest, emitted_ops, hole_count) = em.finish()?;
    Ok(SketchOutput {
        is_hld2,
        bytes,
        blob_digest,
        steps_compiled,
        emitted_ops,
        hole_count,
        final_concl,
    })
}

#[allow(clippy::too_many_arguments)]
fn compile_step(
    step: &SketchStep,
    goal: &V2Term,
    em: &mut ProofEmitter,
    env: &mut BTreeMap<String, StepInfo>,
    active_hyps: &[V2Term],
    ctx: &SketchCtx,
    oracle: Option<&dyn LemmaOracle>,
    steps_compiled: &mut usize,
) -> Result<StepInfo, SketchError> {
    match step {
        SketchStep::Exact(just) => {
            *steps_compiled += 1;
            compile_just(just, goal, em, env, ctx, oracle, *steps_compiled - 1)
        }
        SketchStep::Hole { hole_id: _, label } => {
            *steps_compiled += 1;
            em.emit_hole(active_hyps, goal, label)
        }
        SketchStep::Have {
            name,
            claim,
            by,
            next,
        } => {
            *steps_compiled += 1;
            let idx = *steps_compiled - 1;
            let s = compile_just(by, claim, em, env, ctx, oracle, idx)?;
            if &s.concl != claim {
                return Err(SketchError::new(
                    "E_HAVE_MISMATCH",
                    Some(idx),
                    format!("`have {name}` justification did not prove declared claim"),
                ));
            }
            env.insert(name.clone(), s);
            compile_step(next, goal, em, env, active_hyps, ctx, oracle, steps_compiled)
        }
        SketchStep::Calc { start, steps } => {
            if steps.is_empty() {
                return Err(SketchError::new(
                    "E_EMPTY_CALC",
                    Some(*steps_compiled),
                    "calc block must have at least one step",
                ));
            }
            let mut prev = start.clone();
            let mut chain: Option<StepInfo> = None;
            for (target, just) in steps {
                let step_idx = *steps_compiled;
                *steps_compiled += 1;
                let ty = infer_term_type(&prev)?;
                let step_goal = V2Term::eq_typed(ty, prev.clone(), target.clone());
                let link = compile_calc_link(&prev, target, just, &step_goal, em, env, ctx, oracle, step_idx)?;
                chain = match chain {
                    None => Some(link),
                    Some(acc) => Some(em.trans(&acc, &link)?),
                };
                prev = target.clone();
            }
            chain.ok_or_else(|| SketchError::new("E_EMPTY_CALC", None, "empty calc chain"))
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn compile_calc_link(
    lhs: &V2Term,
    rhs: &V2Term,
    just: &SketchJust,
    step_goal: &V2Term,
    em: &mut ProofEmitter,
    env: &BTreeMap<String, StepInfo>,
    ctx: &SketchCtx,
    oracle: Option<&dyn LemmaOracle>,
    step_idx: usize,
) -> Result<StepInfo, SketchError> {
    // Auto-BETA when lhs is a beta-redex reducing directly to rhs, or vice versa.
    if matches!(just, SketchJust::Beta) {
        if let V2Term::App(abs_t, arg) = lhs {
            if let V2Term::Abs(_, body) = abs_t.as_ref() {
                if &subst_bvar_zero(body, arg) == rhs {
                    return em.beta(abs_t, arg);
                }
            }
        }
        if let V2Term::App(abs_t, arg) = rhs {
            if let V2Term::Abs(_, body) = abs_t.as_ref() {
                if &subst_bvar_zero(body, arg) == lhs {
                    let fwd = em.beta(abs_t, arg)?;
                    return em.sym(&fwd);
                }
            }
        }
    }

    let raw = compile_just(just, step_goal, em, env, ctx, oracle, step_idx)?;
    if &raw.concl == step_goal {
        return Ok(raw);
    }
    // Auto-SYM when justification proved `rhs = lhs`.
    if let Some((_, a, b)) = dest_eq(&raw.concl) {
        if a == rhs && b == lhs {
            return em.sym(&raw);
        }
    }
    Err(SketchError::new(
        "E_CALC_STEP",
        Some(step_idx),
        "calc justification did not match `lhs = rhs` or `rhs = lhs`",
    ))
}

fn compile_just(
    just: &SketchJust,
    goal: &V2Term,
    em: &mut ProofEmitter,
    env: &BTreeMap<String, StepInfo>,
    ctx: &SketchCtx,
    oracle: Option<&dyn LemmaOracle>,
    step_idx: usize,
) -> Result<StepInfo, SketchError> {
    match just {
        SketchJust::Refl => {
            let (_, lhs, rhs) = dest_eq(goal).ok_or_else(|| {
                SketchError::new("E_REFL", Some(step_idx), "refl requires an equality goal")
            })?;
            if lhs != rhs {
                return Err(SketchError::new(
                    "E_REFL_MISMATCH",
                    Some(step_idx),
                    "refl sides are not identical",
                ));
            }
            em.refl(lhs)
        }
        SketchJust::Beta => {
            let (_, lhs, rhs) = dest_eq(goal).ok_or_else(|| {
                SketchError::new("E_BETA", Some(step_idx), "beta requires an equality goal")
            })?;
            if let V2Term::App(abs_t, arg) = lhs {
                let s = em.beta(abs_t, arg)?;
                if &s.concl == goal {
                    return Ok(s);
                }
            }
            if let V2Term::App(abs_t, arg) = rhs {
                let s = em.beta(abs_t, arg)?;
                let sym = em.sym(&s)?;
                if &sym.concl == goal {
                    return Ok(sym);
                }
            }
            Err(SketchError::new(
                "E_BETA_MISMATCH",
                Some(step_idx),
                "terms are not 1-step beta-convertible",
            ))
        }
        SketchJust::Hyp(name) => env.get(name).cloned().ok_or_else(|| {
            SketchError::new(
                "E_UNKNOWN_HYP",
                Some(step_idx),
                format!("unknown hypothesis `{name}`"),
            )
        }),
        SketchJust::Sym(inner) => {
            let rev_goal = match dest_eq(goal) {
                Some((ty, a, b)) => V2Term::eq_typed(ty, b.clone(), a.clone()),
                None => goal.clone(),
            };
            let s = compile_just(inner, &rev_goal, em, env, ctx, oracle, step_idx)?;
            em.sym(&s)
        }
        SketchJust::Ref {
            thm,
            inst_type,
            inst_term,
        } => {
            let digest = Digest128::from_hex(thm).map_err(|_| {
                SketchError::new("E_BAD_HEX", Some(step_idx), "invalid 256-hex thm digest")
            })?;
            let thm_concl = ctx.theorems.get(&digest).ok_or_else(|| {
                SketchError::new(
                    "E_UNKNOWN_THM",
                    Some(step_idx),
                    format!("theorem not in SketchCtx: {}", bytes_to_hex(digest.as_bytes())),
                )
            })?;
            let mut s = em.ref_thm(digest, thm_concl.clone());
            if !inst_type.is_empty() || !inst_term.is_empty() {
                s = em.inst_type(&s, inst_type);
                s = em.inst_term(&s, inst_term);
                Ok(s)
            } else {
                // Local one-way matcher (Lock 2 §3.4: Ref with empty instantiations).
                if &s.concl == goal {
                    return Ok(s);
                }
                let mut ty_env = BTreeMap::new();
                let mut tm_env = BTreeMap::new();
                if match_term_one_way(&s.concl, goal, &mut ty_env, &mut tm_env, 0) {
                    let ty_pairs: Vec<(u16, V2Type)> = ty_env.into_iter().collect();
                    let tm_triples: Vec<(u32, V2Type, V2Term)> = tm_env
                        .into_iter()
                        .map(|((id, _), (ty, tm))| (id, ty, tm))
                        .collect();
                    s = em.inst_type(&s, &ty_pairs);
                    s = em.inst_term(&s, &tm_triples);
                    return Ok(s);
                }
                // Try matching against reversed equality if goal is Eq.
                if let Some((ty, a, b)) = dest_eq(goal) {
                    let rev = V2Term::eq_typed(ty, b.clone(), a.clone());
                    let mut ty_env2 = BTreeMap::new();
                    let mut tm_env2 = BTreeMap::new();
                    if match_term_one_way(&s.concl, &rev, &mut ty_env2, &mut tm_env2, 0) {
                        let ty_pairs: Vec<(u16, V2Type)> = ty_env2.into_iter().collect();
                        let tm_triples: Vec<(u32, V2Type, V2Term)> = tm_env2
                            .into_iter()
                            .map(|((id, _), (ty, tm))| (id, ty, tm))
                            .collect();
                        s = em.inst_type(&s, &ty_pairs);
                        s = em.inst_term(&s, &tm_triples);
                        return Ok(s);
                    }
                }
                Ok(s)
            }
        }
        SketchJust::Unfold { const_ext } => {
            let (digest, def_concl) = ctx.unfolds.get(const_ext).ok_or_else(|| {
                SketchError::new(
                    "E_UNKNOWN_UNFOLD",
                    Some(step_idx),
                    format!("unknown definition 0x{const_ext:08x}"),
                )
            })?;
            let mut s = em.ref_thm(*digest, def_concl.clone());
            let mut ty_env = BTreeMap::new();
            let mut tm_env = BTreeMap::new();
            if match_term_one_way(&s.concl, goal, &mut ty_env, &mut tm_env, 0) {
                let ty_pairs: Vec<(u16, V2Type)> = ty_env.into_iter().collect();
                s = em.inst_type(&s, &ty_pairs);
            }
            Ok(s)
        }
        SketchJust::Cong { fun, arg } => {
            let (_, lhs, rhs) = dest_eq(goal).ok_or_else(|| {
                SketchError::new("E_CONG", Some(step_idx), "cong requires an equality goal")
            })?;
            let (fl, al) = match lhs {
                V2Term::App(f, a) => (f.as_ref(), a.as_ref()),
                _ => {
                    return Err(SketchError::new(
                        "E_CONG_APP",
                        Some(step_idx),
                        "cong lhs is not an application",
                    ));
                }
            };
            let (fr, ar) = match rhs {
                V2Term::App(f, a) => (f.as_ref(), a.as_ref()),
                _ => {
                    return Err(SketchError::new(
                        "E_CONG_APP",
                        Some(step_idx),
                        "cong rhs is not an application",
                    ));
                }
            };
            let fty = infer_term_type(fl)?;
            let aty = infer_term_type(al)?;
            let fgoal = V2Term::eq_typed(fty, fl.clone(), fr.clone());
            let agoal = V2Term::eq_typed(aty, al.clone(), ar.clone());
            let sf = compile_just(fun, &fgoal, em, env, ctx, oracle, step_idx)?;
            let sa = compile_just(arg, &agoal, em, env, ctx, oracle, step_idx)?;
            em.mk_comb(&sf, &sa)
        }
        SketchJust::Rewrite { path, rtl, eq } => {
            let (_, lhs, rhs) = dest_eq(goal).ok_or_else(|| {
                SketchError::new(
                    "E_REWRITE",
                    Some(step_idx),
                    "rewrite requires an equality goal",
                )
            })?;
            let sub_l = follow_path(lhs, path).ok_or_else(|| {
                SketchError::new("E_REWRITE_PATH", Some(step_idx), "invalid rewrite path on lhs")
            })?;
            let sub_r = follow_path(rhs, path).ok_or_else(|| {
                SketchError::new("E_REWRITE_PATH", Some(step_idx), "invalid rewrite path on rhs")
            })?;
            let sty = infer_term_type(sub_l)?;
            let sub_goal = if *rtl {
                V2Term::eq_typed(sty, sub_r.clone(), sub_l.clone())
            } else {
                V2Term::eq_typed(sty, sub_l.clone(), sub_r.clone())
            };
            let mut s_sub = compile_just(eq, &sub_goal, em, env, ctx, oracle, step_idx)?;
            if *rtl {
                s_sub = em.sym(&s_sub)?;
            }
            lift_eq_along_path(lhs, path, &s_sub, em, 0x7FFF_F000)
        }
        SketchJust::Mp { imp, ant } => {
            // Try compiling `imp` first (which typically references a hypothesis or theorem).
            let s_imp = compile_just(imp, goal, em, env, ctx, oracle, step_idx)?;
            let (p, _) = dest_prim_imp(&s_imp.concl).ok_or_else(|| {
                SketchError::new(
                    "E_MP",
                    Some(step_idx),
                    "mp first argument is not a primitive implication",
                )
            })?;
            let s_ant = compile_just(ant, p, em, env, ctx, oracle, step_idx)?;
            em.mp(&s_imp, &s_ant)
        }
        SketchJust::AutoMatch => {
            let oracle = oracle.ok_or_else(|| {
                SketchError::new(
                    "E_NO_ORACLE",
                    Some(step_idx),
                    "AutoMatch requires an injected LemmaOracle",
                )
            })?;
            let hits = oracle.lookup(goal, 5);
            for hit in hits {
                if let Some(thm_concl) = ctx.theorems.get(&hit.thm) {
                    let mut s = em.ref_thm(hit.thm, thm_concl.clone());
                    s = em.inst_type(&s, &hit.inst_type);
                    s = em.inst_term(&s, &hit.inst_term);
                    if &s.concl == goal {
                        return Ok(s);
                    }
                    if let MatchKind::Rewrite { rtl: true } = hit.kind {
                        if let Ok(sym_s) = em.sym(&s) {
                            if &sym_s.concl == goal {
                                return Ok(sym_s);
                            }
                        }
                    }
                }
            }
            Err(SketchError::new(
                "E_AUTOMATCH_MISS",
                Some(step_idx),
                "no catalog oracle hit discharged goal",
            ))
        }
    }
}

fn follow_path<'a>(mut tm: &'a V2Term, path: &[u8]) -> Option<&'a V2Term> {
    for &dir in path {
        tm = match (dir, tm) {
            (0, V2Term::App(f, _)) => f.as_ref(),
            (1, V2Term::App(_, a)) => a.as_ref(),
            (2, V2Term::Abs(_, b)) => b.as_ref(),
            _ => return None,
        };
    }
    Some(tm)
}

fn lift_eq_along_path(
    outer: &V2Term,
    path: &[u8],
    leaf_eq: &StepInfo,
    em: &mut ProofEmitter,
    fresh_var: u32,
) -> Result<StepInfo, SketchError> {
    if path.is_empty() {
        return Ok(leaf_eq.clone());
    }
    match (path[0], outer) {
        (0, V2Term::App(f, a)) => {
            let sf = lift_eq_along_path(f, &path[1..], leaf_eq, em, fresh_var + 1)?;
            let sa = em.refl(a)?;
            em.mk_comb(&sf, &sa)
        }
        (1, V2Term::App(f, a)) => {
            let sf = em.refl(f)?;
            let sa = lift_eq_along_path(a, &path[1..], leaf_eq, em, fresh_var + 1)?;
            em.mk_comb(&sf, &sa)
        }
        (2, V2Term::Abs(dom, body)) => {
            let fv = V2Term::FVar(fresh_var, dom.clone());
            let opened = subst_bvar_zero(body, &fv);
            let sb = lift_eq_along_path(&opened, &path[1..], leaf_eq, em, fresh_var + 1)?;
            em.abs(fresh_var, dom, &sb)
        }
        _ => Err(SketchError::new(
            "E_REWRITE_PATH",
            None,
            "rewrite path does not match term shape",
        )),
    }
}

// ============================================================================
// ProofSketch DSL Parser (Lock 2 §3.4)
// ============================================================================

struct Parser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> Parser<'a> {
    fn new(src: &'a str) -> Self {
        Self {
            bytes: src.as_bytes(),
            pos: 0,
        }
    }

    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            if b.is_ascii_whitespace() {
                self.pos += 1;
            } else if b == b'/' && self.bytes.get(self.pos + 1) == Some(&b'/') {
                while self.pos < self.bytes.len() && self.bytes[self.pos] != b'\n' {
                    self.pos += 1;
                }
            } else {
                break;
            }
        }
    }

    fn peek(&mut self) -> Option<u8> {
        self.skip_ws();
        self.bytes.get(self.pos).copied()
    }

    fn eat_char(&mut self, expected: u8) -> Result<(), SketchError> {
        self.skip_ws();
        if self.bytes.get(self.pos) == Some(&expected) {
            self.pos += 1;
            Ok(())
        } else {
            Err(SketchError::new(
                "E_PARSE",
                None,
                format!("expected '{}' at byte {}", expected as char, self.pos),
            ))
        }
    }

    fn eat_kw(&mut self, kw: &str) -> Result<(), SketchError> {
        let got = self.read_ident()?;
        if got == kw {
            Ok(())
        } else {
            Err(SketchError::new(
                "E_PARSE",
                None,
                format!("expected keyword `{kw}`, got `{got}`"),
            ))
        }
    }

    fn try_eat_str(&mut self, s: &str) -> bool {
        self.skip_ws();
        if self.bytes[self.pos..].starts_with(s.as_bytes()) {
            self.pos += s.len();
            true
        } else {
            false
        }
    }

    fn read_ident(&mut self) -> Result<String, SketchError> {
        self.skip_ws();
        let start = self.pos;
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            if b.is_ascii_alphanumeric() || b == b'_' || b == b'-' || b == b'.' {
                self.pos += 1;
            } else {
                break;
            }
        }
        if self.pos == start {
            return Err(SketchError::new(
                "E_PARSE",
                None,
                format!("expected identifier at byte {}", self.pos),
            ));
        }
        String::from_utf8(self.bytes[start..self.pos].to_vec())
            .map_err(|_| SketchError::new("E_PARSE", None, "invalid UTF-8 identifier"))
    }

    fn read_string_lit(&mut self) -> Result<String, SketchError> {
        self.eat_char(b'"')?;
        let mut out = String::new();
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            self.pos += 1;
            if b == b'"' {
                return Ok(out);
            }
            if b == b'\\' && self.pos < self.bytes.len() {
                let esc = self.bytes[self.pos];
                self.pos += 1;
                match esc {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'n' => out.push('\n'),
                    other => out.push(other as char),
                }
            } else {
                out.push(b as char);
            }
        }
        Err(SketchError::new("E_PARSE", None, "unterminated string literal"))
    }

    fn read_u32(&mut self) -> Result<u32, SketchError> {
        let tok = self.read_ident()?;
        if let Some(hex) = tok.strip_prefix("0x").or_else(|| tok.strip_prefix("0X")) {
            u32::from_str_radix(hex, 16)
                .map_err(|_| SketchError::new("E_PARSE", None, format!("bad hex u32 `{tok}`")))
        } else {
            tok.parse::<u32>()
                .map_err(|_| SketchError::new("E_PARSE", None, format!("bad u32 `{tok}`")))
        }
    }

    fn parse_ty(&mut self) -> Result<V2Type, SketchError> {
        self.skip_ws();
        if self.peek() == Some(b'\'') {
            self.pos += 1;
            let idx = self.read_u32()? as u16;
            return Ok(V2Type::Var(idx));
        }
        if self.peek() == Some(b'(') {
            self.pos += 1;
            let head = self.read_ident()?;
            let ty = match head.as_str() {
                "fun" => {
                    let a = self.parse_ty()?;
                    let b = self.parse_ty()?;
                    V2Type::fun_ty(a, b)
                }
                "T" => {
                    let ctor = self.read_u32()?;
                    let mut args = Vec::new();
                    while self.peek() != Some(b')') {
                        args.push(self.parse_ty()?);
                    }
                    V2Type::App(ctor, args)
                }
                other => {
                    return Err(SketchError::new(
                        "E_PARSE_TY",
                        None,
                        format!("unknown type form `{other}`"),
                    ));
                }
            };
            self.eat_char(b')')?;
            return Ok(ty);
        }
        let atom = self.read_ident()?;
        match atom.as_str() {
            "bool" => Ok(V2Type::App(V2_TY_BOOL, Vec::new())),
            "ind" => Ok(V2Type::App(V2_TY_IND, Vec::new())),
            other => Err(SketchError::new(
                "E_PARSE_TY",
                None,
                format!("unknown type atom `{other}`"),
            )),
        }
    }

    fn parse_tm(&mut self) -> Result<V2Term, SketchError> {
        self.eat_char(b'(')?;
        let head = self.read_ident()?;
        let tm = match head.as_str() {
            "bvar" => {
                let idx = self.read_u32()?;
                let ty = self.parse_ty()?;
                V2Term::BVar(idx, ty)
            }
            "fvar" => {
                let id = self.read_u32()?;
                let ty = self.parse_ty()?;
                V2Term::FVar(id, ty)
            }
            "const" => {
                let ext = self.read_u32()?;
                let mut tys = Vec::new();
                while self.peek() != Some(b')') {
                    tys.push(self.parse_ty()?);
                }
                V2Term::Const(ext, tys)
            }
            "app" => {
                let f = self.parse_tm()?;
                let a = self.parse_tm()?;
                V2Term::app(f, a)
            }
            "lam" => {
                let dom = self.parse_ty()?;
                let body = self.parse_tm()?;
                V2Term::abs(dom, body)
            }
            "eq" => {
                let ty = self.parse_ty()?;
                let l = self.parse_tm()?;
                let r = self.parse_tm()?;
                V2Term::eq_typed(ty, l, r)
            }
            other => {
                return Err(SketchError::new(
                    "E_PARSE_TM",
                    None,
                    format!("unknown term head `{other}`"),
                ));
            }
        };
        self.eat_char(b')')?;
        Ok(tm)
    }

    fn parse_just(&mut self) -> Result<SketchJust, SketchError> {
        let head = self.read_ident()?;
        match head.as_str() {
            "refl" => Ok(SketchJust::Refl),
            "beta" => Ok(SketchJust::Beta),
            "auto" => Ok(SketchJust::AutoMatch),
            "hyp" => {
                self.eat_char(b'(')?;
                let id = self.read_ident()?;
                self.eat_char(b')')?;
                Ok(SketchJust::Hyp(id))
            }
            "sym" => {
                self.eat_char(b'(')?;
                let inner = self.parse_just()?;
                self.eat_char(b')')?;
                Ok(SketchJust::Sym(Box::new(inner)))
            }
            "unfold" => {
                self.eat_char(b'(')?;
                let ext = self.read_u32()?;
                self.eat_char(b')')?;
                Ok(SketchJust::Unfold { const_ext: ext })
            }
            "cong" => {
                self.eat_char(b'(')?;
                let f = self.parse_just()?;
                self.eat_char(b',')?;
                let a = self.parse_just()?;
                self.eat_char(b')')?;
                Ok(SketchJust::Cong {
                    fun: Box::new(f),
                    arg: Box::new(a),
                })
            }
            "mp" => {
                self.eat_char(b'(')?;
                let imp = self.parse_just()?;
                self.eat_char(b',')?;
                let ant = self.parse_just()?;
                self.eat_char(b')')?;
                Ok(SketchJust::Mp {
                    imp: Box::new(imp),
                    ant: Box::new(ant),
                })
            }
            "rewrite" => {
                self.eat_char(b'(')?;
                let mut path = Vec::new();
                if self.peek() == Some(b'[') {
                    self.eat_char(b'[')?;
                    while self.peek() != Some(b']') {
                        path.push(self.read_u32()? as u8);
                        if self.peek() == Some(b',') {
                            self.eat_char(b',')?;
                        }
                    }
                    self.eat_char(b']')?;
                }
                self.eat_char(b',')?;
                let dir = self.read_ident()?;
                let rtl = match dir.as_str() {
                    "ltr" => false,
                    "rtl" => true,
                    other => {
                        return Err(SketchError::new(
                            "E_PARSE",
                            None,
                            format!("expected ltr|rtl, got `{other}`"),
                        ));
                    }
                };
                self.eat_char(b',')?;
                let eq = self.parse_just()?;
                self.eat_char(b')')?;
                Ok(SketchJust::Rewrite {
                    path,
                    rtl,
                    eq: Box::new(eq),
                })
            }
            "ref" => {
                self.eat_char(b'(')?;
                let thm = self.read_ident()?;
                self.eat_char(b')')?;
                let mut inst_type = Vec::new();
                if self.peek() == Some(b'[') {
                    self.eat_char(b'[')?;
                    while self.peek() != Some(b']') {
                        let v = self.read_u32()? as u16;
                        self.eat_char(b'=')?;
                        let ty = self.parse_ty()?;
                        inst_type.push((v, ty));
                        if self.peek() == Some(b',') {
                            self.eat_char(b',')?;
                        }
                    }
                    self.eat_char(b']')?;
                }
                let mut inst_term = Vec::new();
                if self.peek() == Some(b'[') {
                    self.eat_char(b'[')?;
                    while self.peek() != Some(b']') {
                        let id = self.read_u32()?;
                        self.eat_char(b':')?;
                        let ty = self.parse_ty()?;
                        self.eat_char(b'=')?;
                        let tm = self.parse_tm()?;
                        inst_term.push((id, ty, tm));
                        if self.peek() == Some(b',') {
                            self.eat_char(b',')?;
                        }
                    }
                    self.eat_char(b']')?;
                }
                Ok(SketchJust::Ref {
                    thm,
                    inst_type,
                    inst_term,
                })
            }
            other => Err(SketchError::new(
                "E_PARSE",
                None,
                format!("unknown justification `{other}`"),
            )),
        }
    }

    fn parse_step(&mut self) -> Result<SketchStep, SketchError> {
        let head = self.read_ident()?;
        match head.as_str() {
            "exact" => {
                let j = self.parse_just()?;
                self.eat_char(b';')?;
                Ok(SketchStep::Exact(j))
            }
            "hole" => {
                let hole_id = self.read_u32()?;
                let label = self.read_string_lit()?;
                self.eat_char(b';')?;
                Ok(SketchStep::Hole { hole_id, label })
            }
            "have" => {
                let name = self.read_ident()?;
                self.eat_char(b':')?;
                let claim = self.parse_tm()?;
                self.eat_kw("by")?;
                let by = self.parse_just()?;
                self.eat_char(b';')?;
                let next = self.parse_step()?;
                Ok(SketchStep::Have {
                    name,
                    claim,
                    by,
                    next: Box::new(next),
                })
            }
            "calc" => {
                self.eat_char(b'{')?;
                let start = self.parse_tm()?;
                let mut steps = Vec::new();
                while self.try_eat_str("==") {
                    let target = self.parse_tm()?;
                    self.eat_kw("by")?;
                    let just = self.parse_just()?;
                    steps.push((target, just));
                }
                self.eat_char(b'}')?;
                Ok(SketchStep::Calc { start, steps })
            }
            "cases" | "induct" => Err(SketchError::new(
                "E_UNSUPPORTED_STEP",
                None,
                format!("`{head}` is deferred to ProofSketch schema 2 (Lock 2 §3.4)"),
            )),
            other => Err(SketchError::new(
                "E_PARSE",
                None,
                format!("unknown step keyword `{other}`"),
            )),
        }
    }
}

/// Parses the Lock 2 §3.4 `ProofSketch` DSL into a `ProofSketch` AST.
pub fn parse_proof_sketch_dsl(src: &str) -> Result<ProofSketch, SketchError> {
    let mut p = Parser::new(src);
    p.eat_kw("sketch")?;
    let name = p.read_ident()?;
    p.eat_char(b'{')?;

    let mut assumptions = Vec::new();
    loop {
        let kw = p.read_ident()?;
        if kw == "assume" {
            let id = p.read_ident()?;
            p.eat_char(b':')?;
            let tm = p.parse_tm()?;
            p.eat_char(b';')?;
            assumptions.push((id, tm));
        } else if kw == "goal" {
            break;
        } else {
            return Err(SketchError::new(
                "E_PARSE",
                None,
                format!("expected `assume` or `goal`, got `{kw}`"),
            ));
        }
    }

    let goal = p.parse_tm()?;
    p.eat_char(b';')?;
    let body = p.parse_step()?;
    p.eat_char(b'}')?;
    p.skip_ws();
    if p.pos != p.bytes.len() {
        return Err(SketchError::new(
            "E_PARSE",
            None,
            "trailing tokens after sketch closing brace",
        ));
    }

    Ok(ProofSketch {
        schema_version: 1,
        name,
        assumptions,
        goal,
        body,
    })
}
