//! Reusable `0x07` HOL-W proof combinators, algebraic datatype builders,
//! Knaster-Tarski least fixed points, structural/bounded induction combinators,
//! equational rewrite-chain builder (`EqChain`), and `RefThm` factoring
//! (`archive/theories/src/proof_combinators.rs`, ID block `0x3016_xxxx`).
//!
//! Every definition is conservative (`DefConst` / witnessed `DefType`), every
//! theorem replays with `used_axioms <= 0x07` (`HOL_ETA | HOL_CHOICE |
//! HOL_INFINITY`), and zero panicking constructs (`unwrap`, `expect`, `panic!`,
//! `todo!`, `unimplemented!`, `unreachable!`, `unsafe`) appear in non-test code.

use std::collections::HashMap;
use std::fmt;

use holw_core::core::{Core, CoreError};
use holw_core::hol::{
    ConstSig, FoundationalAxiomKind, HolArena, HolError, ProofOp, TermId, TermKind, TypeId,
    CONST_CHOICE,
};
use holw_core::holb::hash_thm_concl;
use holw_core::relation::Relationship;
use holw_core::sha256::Hash;
use holw_sdk::{mk_c_and, mk_c_imp, mk_c_true, ProofBuilder, C_AND, C_IMP};

use crate::godel_switch::{
    admit_nat_arith, mk_list_len, mk_nat_add, mk_nat_bit0, mk_nat_bit1, mk_nat_div, mk_nat_le,
    mk_nat_lt, mk_nat_mod, mk_nat_mul, mk_nat_numeral, mk_nat_rec, mk_nat_sub, mk_none,
    mk_opt_case, mk_some, register_nat_arith_sigs, ty_option, NatArithHashes, C_NAT_ADD,
    C_NAT_LE, C_NAT_LT, C_NAT_MOD, C_NAT_MUL, C_OPT_CASE, C_REP_OPT, C_SOME,
};
use crate::logic::{
    dest_app, dest_binop_const, dest_quant_const, infer_term_type, instantiate_bvar, mk_app2,
    mk_app3, mk_app_many, mk_c_cond, mk_c_exists, mk_c_exists_pred, mk_c_false, mk_c_forall,
    mk_c_forall_pred, mk_c_not, mk_c_or, mk_fst, mk_lam, mk_lam_many, mk_pair, mk_snd,
    subst_fvars_in_term, subst_ty_in_term, ty_pair, LogicHashes, Step, TheoryArena,
    TypeBijectionHashes, C_COND, C_EXISTS, C_FORALL, C_FST, C_OR, C_PAIR, C_SND,
};
use crate::nat_list::{
    mk_cons, mk_nat_pred, mk_nat_suc, mk_nat_zero, mk_nil, ty_list, ty_nat, NatListHashes,
    C_NAT_SUC,
};

// ============================================================================
// Dedicated Constant & Type ID Block (`0x3016_0000..=0x3016_FFFF`)
// ============================================================================

/// Polymorphic tagged sum type `Sum<α, β>`.
pub const TY_SUM: u32 = 0x3016_0010;
pub const C_IS_SUM_REP: u32 = 0x3016_0011;
pub const C_ABS_SUM: u32 = 0x3016_0012;
pub const C_REP_SUM: u32 = 0x3016_0013;
pub const C_INL: u32 = 0x3016_0014;
pub const C_INR: u32 = 0x3016_0015;
pub const C_SUM_CASE: u32 = 0x3016_0016;

/// Knaster-Tarski least fixed point `FixLfp` and operator monotonicity.
pub const C_FIX_LFP: u32 = 0x3016_0030;
pub const C_MONOTONE: u32 = 0x3016_0031;

// ============================================================================
// Fallible Error Type (Zero Panics)
// ============================================================================

#[derive(Debug)]
pub enum CombError {
    Core(CoreError),
    Hol(HolError),
    Rule(&'static str),
}

impl fmt::Display for CombError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Core(e) => write!(f, "core error: {e}"),
            Self::Hol(e) => write!(f, "hol error: {e:?}"),
            Self::Rule(msg) => write!(f, "proof combinator error: {msg}"),
        }
    }
}

impl std::error::Error for CombError {}

impl From<CoreError> for CombError {
    fn from(e: CoreError) -> Self {
        Self::Core(e)
    }
}

impl From<HolError> for CombError {
    fn from(e: HolError) -> Self {
        Self::Hol(e)
    }
}

// ============================================================================
// Admitted Hash Catalogs
// ============================================================================

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ProofCombinatorHashes {
    pub na: NatArithHashes,

    // Extra Option constructor injectivity & disjointness
    pub opt_some_inj: Hash,
    pub opt_some_neq_none: Hash,

    // Polymorphic tagged union Sum<α, β>
    pub is_sum_rep_def: Hash,
    pub is_sum_rep_unfold: Hash,
    pub sum_bij: TypeBijectionHashes,
    pub inl_def: Hash,
    pub inl_unfold: Hash,
    pub inr_def: Hash,
    pub inr_unfold: Hash,
    pub sum_case_def: Hash,
    pub sum_case_unfold: Hash,
    pub sum_case_inl: Hash,
    pub sum_case_inr: Hash,
    pub sum_inl_inj: Hash,
    pub sum_inr_inj: Hash,
    pub sum_inl_neq_inr: Hash,
    pub sum_cases: Hash,
    pub sum_ind: Hash,

    // Knaster-Tarski least fixed point
    pub monotone_def: Hash,
    pub monotone_unfold: Hash,
    pub fix_lfp_def: Hash,
    pub fix_lfp_unfold: Hash,
    pub fix_lfp_ind: Hash,
    pub fix_lfp_intro: Hash,
    pub fix_lfp_inv: Hash,

    // Bounded induction & foundational Nat helper
    pub nat_zero_lt_suc: Hash,
    pub nat_bounded_ind: Hash,
    pub list_bounded_ind: Hash,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RecordDefTypeHashes {
    pub bij: TypeBijectionHashes,
    pub mk_def: Hash,
    pub mk_unfold: Hash,
    pub proj_defs: Vec<Hash>,
    pub proj_unfolds: Vec<Hash>,
    pub proj_mk: Vec<Hash>,
    pub surj: Hash,
    pub inj: Hash,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EnumDefTypeHashes {
    pub is_rep_def: Hash,
    pub is_rep_unfold: Hash,
    pub bij: TypeBijectionHashes,
    pub ctor_defs: Vec<Hash>,
    pub rep_ctors: Vec<Hash>,
    pub pairwise_neq: Vec<(usize, usize, Hash)>,
    pub exhaustiveness: Hash,
}

// ============================================================================
// Type & Term Constructors
// ============================================================================

pub fn ty_sum(a: &mut HolArena, left: TypeId, right: TypeId) -> TypeId {
    a.ty_app(TY_SUM, vec![left, right])
}

pub fn ty_sum_rep(a: &mut HolArena, left: TypeId, right: TypeId) -> TypeId {
    let b = a.ty_bool();
    let lr = ty_pair(a, left, right);
    ty_pair(a, b, lr)
}

pub fn mk_default_val(a: &mut HolArena, ty: TypeId) -> TermId {
    let ct = mk_c_true(a);
    let lam_t = a.mk_abs(ty, ct);
    let ch = a.mk_const(CONST_CHOICE, vec![ty]);
    a.mk_app(ch, lam_t)
}

pub fn mk_inl(a: &mut HolArena, left: TypeId, right: TypeId, x: TermId) -> TermId {
    let c = a.mk_const(C_INL, vec![left, right]);
    a.mk_app(c, x)
}

pub fn mk_inr(a: &mut HolArena, left: TypeId, right: TypeId, y: TermId) -> TermId {
    let c = a.mk_const(C_INR, vec![left, right]);
    a.mk_app(c, y)
}

pub fn mk_sum_case(
    a: &mut HolArena,
    left: TypeId,
    right: TypeId,
    res: TypeId,
    s: TermId,
    fl: TermId,
    fr: TermId,
) -> TermId {
    let c = a.mk_const(C_SUM_CASE, vec![left, right, res]);
    mk_app3(a, c, s, fl, fr)
}

pub fn mk_monotone(a: &mut HolArena, dom: TypeId, op: TermId) -> TermId {
    let c = a.mk_const(C_MONOTONE, vec![dom]);
    a.mk_app(c, op)
}

pub fn mk_fix_lfp(a: &mut HolArena, dom: TypeId, op: TermId, x: TermId) -> TermId {
    let c = a.mk_const(C_FIX_LFP, vec![dom]);
    mk_app2(a, c, op, x)
}

pub fn ty_tuple(a: &mut HolArena, tys: &[TypeId]) -> Result<TypeId, CombError> {
    let Some((&last, init)) = tys.split_last() else {
        return Err(CombError::Rule("tuple type requires at least one field"));
    };
    let mut cur = last;
    for &ty in init.iter().rev() {
        cur = ty_pair(a, ty, cur);
    }
    Ok(cur)
}

pub fn mk_tuple(
    a: &mut HolArena,
    tys: &[TypeId],
    vals: &[TermId],
) -> Result<TermId, CombError> {
    if tys.is_empty() || tys.len() != vals.len() {
        return Err(CombError::Rule("tuple values must match field types"));
    }
    let last_idx = tys.len() - 1;
    let mut cur_tm = vals[last_idx];
    let mut cur_ty = tys[last_idx];
    for idx in (0..last_idx).rev() {
        cur_tm = mk_pair(a, tys[idx], cur_ty, vals[idx], cur_tm);
        cur_ty = ty_pair(a, tys[idx], cur_ty);
    }
    Ok(cur_tm)
}

pub fn mk_tuple_proj(
    a: &mut HolArena,
    tys: &[TypeId],
    tuple_tm: TermId,
    field_idx: usize,
) -> Result<TermId, CombError> {
    if field_idx >= tys.len() {
        return Err(CombError::Rule("tuple projection index out of range"));
    }
    let mut cur_tm = tuple_tm;
    for i in 0..field_idx {
        let rest_ty = ty_tuple(a, &tys[(i + 1)..])?;
        cur_tm = mk_snd(a, tys[i], rest_ty, cur_tm);
    }
    if field_idx + 1 < tys.len() {
        let rest_ty = ty_tuple(a, &tys[(field_idx + 1)..])?;
        cur_tm = mk_fst(a, tys[field_idx], rest_ty, cur_tm);
    }
    Ok(cur_tm)
}

pub fn ty_fun_many(a: &mut HolArena, args: &[TypeId], ret: TypeId) -> TypeId {
    let mut cur = ret;
    for &ty in args.iter().rev() {
        cur = a.ty_fun(ty, cur);
    }
    cur
}

pub fn register_proof_combinator_sigs(a: &mut TheoryArena) {
    register_nat_arith_sigs(a);
    let b = a.ty_bool();
    let tv0 = a.ty_var(0);
    let tv1 = a.ty_var(1);
    let tv2 = a.ty_var(2);

    // Sum<α, β>
    a.type_arities.entry(TY_SUM).or_insert(2);
    let rep_ty = ty_sum_rep(a, tv0, tv1);
    let s01 = ty_sum(a, tv0, tv1);
    let is_rep_ty = a.ty_fun(rep_ty, b);
    let abs_ty = a.ty_fun(rep_ty, s01);
    let rep_fn_ty = a.ty_fun(s01, rep_ty);
    let inl_ty = a.ty_fun(tv0, s01);
    let inr_ty = a.ty_fun(tv1, s01);
    let fl_ty = a.ty_fun(tv0, tv2);
    let fr_ty = a.ty_fun(tv1, tv2);
    let sum_case_ty = ty_fun_many(a, &[s01, fl_ty, fr_ty], tv2);

    a.consts
        .entry(C_IS_SUM_REP)
        .or_insert(ConstSig { ty_arity: 2, ty: is_rep_ty });
    a.consts
        .entry(C_ABS_SUM)
        .or_insert(ConstSig { ty_arity: 2, ty: abs_ty });
    a.consts
        .entry(C_REP_SUM)
        .or_insert(ConstSig { ty_arity: 2, ty: rep_fn_ty });
    a.consts
        .entry(C_INL)
        .or_insert(ConstSig { ty_arity: 2, ty: inl_ty });
    a.consts
        .entry(C_INR)
        .or_insert(ConstSig { ty_arity: 2, ty: inr_ty });
    a.consts
        .entry(C_SUM_CASE)
        .or_insert(ConstSig { ty_arity: 3, ty: sum_case_ty });

    // FixLfp & Monotone
    let p0 = a.ty_fun(tv0, b);
    let op_ty = a.ty_fun(p0, p0);
    let mono_ty = a.ty_fun(op_ty, b);
    let fix_ty = a.ty_fun(op_ty, p0);
    a.consts
        .entry(C_MONOTONE)
        .or_insert(ConstSig { ty_arity: 1, ty: mono_ty });
    a.consts
        .entry(C_FIX_LFP)
        .or_insert(ConstSig { ty_arity: 1, ty: fix_ty });
}

// ============================================================================
// Zero-Panic Fallible Proof Context (`CombProof`)
// ============================================================================

pub struct CombProof<'a> {
    pb: ProofBuilder<'a>,
    consts: &'a HashMap<u32, ConstSig>,
    type_cache: HashMap<TermId, TypeId>,
    ref_cache: HashMap<Hash, Step>,
    refl_cache: HashMap<TermId, Step>,
}

impl<'a> CombProof<'a> {
    pub fn new(ta: &'a mut TheoryArena) -> Self {
        Self {
            pb: ProofBuilder::new(&mut ta.arena),
            consts: &ta.consts,
            type_cache: HashMap::new(),
            ref_cache: HashMap::new(),
            refl_cache: HashMap::new(),
        }
    }

    pub fn arena(&self) -> &HolArena {
        self.pb.arena()
    }

    pub fn arena_mut(&mut self) -> &mut HolArena {
        self.pb.arena_mut()
    }

    pub fn ops(&self) -> &[ProofOp] {
        self.pb.ops()
    }

    pub fn encode_holb(&self) -> Result<Vec<u8>, CombError> {
        Ok(self.pb.encode_holb()?)
    }

    pub fn type_of(&mut self, t: TermId) -> Result<TypeId, CombError> {
        Ok(infer_term_type(
            self.pb.arena_mut(),
            self.consts,
            &mut self.type_cache,
            t,
        )?)
    }

    pub fn raw_emit(&mut self, op: ProofOp, concl: TermId) -> Step {
        let id = self.pb.emit(op);
        Step { id, concl }
    }

    pub fn ref_thm(&mut self, hash: Hash, concl: TermId) -> Step {
        if let Some(&s) = self.ref_cache.get(&hash) {
            return s;
        }
        let id = self.pb.ref_thm(hash);
        let step = Step { id, concl };
        self.ref_cache.insert(hash, step);
        step
    }

    /// Factoring helper: cite a previously admitted theorem via `RefThm`,
    /// apply optional type and term instantiations, and cache the base `RefThm`.
    pub fn use_lemma(
        &mut self,
        hash: Hash,
        schema: TermId,
        ty_subst: Vec<(u16, TypeId)>,
        term_subst: Vec<(u32, TypeId, TermId)>,
    ) -> Result<Step, CombError> {
        let mut s = self.ref_thm(hash, schema);
        if !ty_subst.is_empty() {
            s = self.inst_type(s, ty_subst)?;
        }
        if !term_subst.is_empty() {
            s = self.inst_term(s, term_subst);
        }
        Ok(s)
    }

    pub fn refl(&mut self, t: TermId) -> Result<Step, CombError> {
        if let Some(&s) = self.refl_cache.get(&t) {
            return Ok(s);
        }
        let ty = self.type_of(t)?;
        let concl = self.pb.arena_mut().mk_eq_typed(ty, t, t);
        let id = self.pb.refl(t);
        let step = Step { id, concl };
        self.refl_cache.insert(t, step);
        Ok(step)
    }

    pub fn trans(&mut self, s1: Step, s2: Step) -> Result<Step, CombError> {
        let (ty1, l1, r1) = self.pb.arena().dest_eq(s1.concl)?;
        let (ty2, l2, r2) = self.pb.arena().dest_eq(s2.concl)?;
        if ty1 != ty2 {
            return Err(CombError::Rule("trans type mismatch"));
        }
        if r1 != l2 {
            return Err(CombError::Rule("trans middle term mismatch"));
        }
        let concl = self.pb.arena_mut().mk_eq_typed(ty1, l1, r2);
        let id = self.pb.trans(s1.id, s2.id);
        Ok(Step { id, concl })
    }

    pub fn trans_chain(&mut self, steps: &[Step]) -> Result<Step, CombError> {
        let Some((&first, rest)) = steps.split_first() else {
            return Err(CombError::Rule("trans_chain requires at least one step"));
        };
        let mut cur = first;
        for &s in rest {
            cur = self.trans(cur, s)?;
        }
        Ok(cur)
    }

    pub fn sym(&mut self, eq: Step) -> Result<Step, CombError> {
        let (ty, l, _r) = self.pb.arena().dest_eq(eq.concl)?;
        let eq_c = self.pb.arena_mut().mk_eq_const(ty);
        let r_eq = self.refl(eq_c)?;
        let c1 = self.mk_comb(r_eq, eq)?;
        let r_l = self.refl(l)?;
        let c2 = self.mk_comb(c1, r_l)?;
        self.eq_mp(c2, r_l)
    }

    pub fn mk_comb(&mut self, sf: Step, sa: Step) -> Result<Step, CombError> {
        let (fty, f, g) = self.pb.arena().dest_eq(sf.concl)?;
        let (aty, x, y) = self.pb.arena().dest_eq(sa.concl)?;
        let (dom, cod) = self.pb.arena().dest_fun(fty)?;
        if dom != aty {
            return Err(CombError::Rule("mk_comb domain type mismatch"));
        }
        let fx = self.pb.arena_mut().mk_app(f, x);
        let gy = self.pb.arena_mut().mk_app(g, y);
        let concl = self.pb.arena_mut().mk_eq_typed(cod, fx, gy);
        let id = self.pb.mk_comb(sf.id, sa.id);
        Ok(Step { id, concl })
    }

    pub fn app_eq(&mut self, f: TermId, eq: Step) -> Result<Step, CombError> {
        let rf = self.refl(f)?;
        self.mk_comb(rf, eq)
    }

    pub fn app2_eq(&mut self, f: TermId, eq1: Step, eq2: Step) -> Result<Step, CombError> {
        let rf = self.refl(f)?;
        let c1 = self.mk_comb(rf, eq1)?;
        self.mk_comb(c1, eq2)
    }

    pub fn app_many_eq(&mut self, f: TermId, eqs: &[Step]) -> Result<Step, CombError> {
        let mut cur = self.refl(f)?;
        for &eq in eqs {
            cur = self.mk_comb(cur, eq)?;
        }
        Ok(cur)
    }

    pub fn abs(&mut self, fvar_id: u32, ty: TypeId, thm: Step) -> Result<Step, CombError> {
        let (eq_ty, l, r) = self.pb.arena().dest_eq(thm.concl)?;
        let al = mk_lam(self.pb.arena_mut(), fvar_id, ty, l);
        let ar = mk_lam(self.pb.arena_mut(), fvar_id, ty, r);
        let fty = self.pb.arena_mut().ty_fun(ty, eq_ty);
        let concl = self.pb.arena_mut().mk_eq_typed(fty, al, ar);
        let id = self.pb.abs(fvar_id, ty, thm.id);
        Ok(Step { id, concl })
    }

    pub fn beta(&mut self, abs_tm: TermId, arg: TermId) -> Result<Step, CombError> {
        let TermKind::Abs(_, body) = *self.pb.arena().terms.get(abs_tm)? else {
            return Err(CombError::Hol(HolError::NotAbstraction));
        };
        let abs_ty = self.type_of(abs_tm)?;
        let (_, cod) = self.pb.arena().dest_fun(abs_ty)?;
        let lhs = self.pb.arena_mut().mk_app(abs_tm, arg);
        let rhs = instantiate_bvar(self.pb.arena_mut(), body, 0, arg);
        let concl = self.pb.arena_mut().mk_eq_typed(cod, lhs, rhs);
        let id = self.pb.beta(abs_tm, arg);
        Ok(Step { id, concl })
    }

    pub fn beta_reduce_n(&mut self, abs_tm: TermId, args: &[TermId]) -> Result<Step, CombError> {
        let Some((&first, rest)) = args.split_first() else {
            return self.refl(abs_tm);
        };
        let mut cur = self.beta(abs_tm, first)?;
        for &arg in rest {
            let (_, _, mid) = self.pb.arena().dest_eq(cur.concl)?;
            let r = self.refl(arg)?;
            let comb = self.mk_comb(cur, r)?;
            let b = self.beta(mid, arg)?;
            cur = self.trans(comb, b)?;
        }
        Ok(cur)
    }

    /// Normalize top-level `((λx. body) a1 ... ak)` beta redexes into `t = t_norm`.
    pub fn beta_normalize_eq(&mut self, t: TermId) -> Result<Step, CombError> {
        let mut cur = self.refl(t)?;
        for _ in 0..64 {
            let (_, _, rhs) = self.pb.arena().dest_eq(cur.concl)?;
            let mut head = rhs;
            let mut rev_args = Vec::new();
            while let Ok(&TermKind::App(f, a)) = self.pb.arena().terms.get(head) {
                rev_args.push(a);
                head = f;
            }
            if rev_args.is_empty() {
                break;
            }
            if matches!(self.pb.arena().terms.get(head), Ok(TermKind::Abs(_, _))) {
                rev_args.reverse();
                let mut step_eq = self.beta(head, rev_args[0])?;
                for &arg in &rev_args[1..] {
                    let ra = self.refl(arg)?;
                    step_eq = self.mk_comb(step_eq, ra)?;
                }
                cur = self.trans(cur, step_eq)?;
            } else {
                break;
            }
        }
        Ok(cur)
    }

    /// Eta reduction `⊢ (λx:dom. f x) = f` via `HOL_ETA` (`0x01`).
    pub fn eta_reduce(
        &mut self,
        dom_ty: TypeId,
        cod_ty: TypeId,
        fn_tm: TermId,
    ) -> Result<Step, CombError> {
        let eta_schema = {
            let a = self.pb.arena_mut();
            let ta = a.ty_var(0);
            let tb = a.ty_var(1);
            let ab = a.ty_fun(ta, tb);
            let vf = a.mk_fvar(0, ab);
            let bx = a.mk_bvar(0, ta);
            let fx = a.mk_app(vf, bx);
            let lhs = a.mk_abs(ta, fx);
            a.mk_eq_typed(ab, lhs, vf)
        };
        let eta = self.foundational_axiom(FoundationalAxiomKind::HolEta, eta_schema);
        let eta_t = self.inst_type(eta, vec![(0, dom_ty), (1, cod_ty)])?;
        let fty = self.pb.arena_mut().ty_fun(dom_ty, cod_ty);
        Ok(self.inst_term(eta_t, vec![(0, fty, fn_tm)]))
    }

    pub fn assume(&mut self, p: TermId) -> Step {
        let id = self.pb.assume(p);
        Step { id, concl: p }
    }

    pub fn eq_mp(&mut self, eq_thm: Step, p_thm: Step) -> Result<Step, CombError> {
        let (ty, p, q) = self.pb.arena().dest_eq(eq_thm.concl)?;
        if ty != self.pb.arena().ty_bool() {
            return Err(CombError::Hol(HolError::NotBool));
        }
        if p != p_thm.concl {
            return Err(CombError::Rule("eq_mp lhs mismatch"));
        }
        let id = self.pb.eq_mp(eq_thm.id, p_thm.id);
        Ok(Step { id, concl: q })
    }

    pub fn eq_mp_rev(&mut self, eq_thm: Step, q_thm: Step) -> Result<Step, CombError> {
        let s = self.sym(eq_thm)?;
        self.eq_mp(s, q_thm)
    }

    pub fn deduct(&mut self, a: Step, b: Step) -> Step {
        let ty_b = self.pb.arena().ty_bool();
        let concl = self.pb.arena_mut().mk_eq_typed(ty_b, a.concl, b.concl);
        let id = self.pb.deduct(a.id, b.id);
        Step { id, concl }
    }

    pub fn inst_type(&mut self, thm: Step, subst: Vec<(u16, TypeId)>) -> Result<Step, CombError> {
        let concl = subst_ty_in_term(self.pb.arena_mut(), thm.concl, &subst)?;
        let id = self.pb.inst_type(thm.id, subst);
        Ok(Step { id, concl })
    }

    pub fn inst_term(&mut self, thm: Step, subst: Vec<(u32, TypeId, TermId)>) -> Step {
        let concl = subst_fvars_in_term(self.pb.arena_mut(), thm.concl, &subst);
        let id = self.pb.inst_term(thm.id, subst);
        Step { id, concl }
    }

    pub fn def_const(
        &mut self,
        const_id: u32,
        ty_arity: u16,
        rhs: TermId,
    ) -> Result<Step, CombError> {
        let rhs_ty = self.type_of(rhs)?;
        let ty_args = (0..ty_arity)
            .map(|v| self.pb.arena_mut().ty_var(v))
            .collect();
        let lhs = self.pb.arena_mut().mk_const(const_id, ty_args);
        let concl = self.pb.arena_mut().mk_eq_typed(rhs_ty, lhs, rhs);
        let id = self.pb.def_const(const_id, ty_arity, rhs);
        Ok(Step { id, concl })
    }

    pub fn def_type_raw(
        &mut self,
        ty_id: u32,
        ty_arity: u16,
        abs_id: u32,
        rep_id: u32,
        witness: Step,
    ) -> u32 {
        self.pb.def_type(ty_id, ty_arity, abs_id, rep_id, witness.id)
    }

    pub fn foundational_axiom(&mut self, kind: FoundationalAxiomKind, concl: TermId) -> Step {
        let id = self.pb.foundational_axiom(kind);
        Step { id, concl }
    }

    /// Leibniz rewrite: from `eq_ab : a = b` and `ctx_abs = λx. body[x]`, derive `body[a] = body[b]`.
    pub fn rewrite_ctx(&mut self, ctx_abs: TermId, eq_ab: Step) -> Result<Step, CombError> {
        let (_, a, b) = self.pb.arena().dest_eq(eq_ab.concl)?;
        let c = self.app_eq(ctx_abs, eq_ab)?;
        let ba = self.beta(ctx_abs, a)?;
        let bb = self.beta(ctx_abs, b)?;
        let ba_sym = self.sym(ba)?;
        let t1 = self.trans(ba_sym, c)?;
        self.trans(t1, bb)
    }

    /// Derive `body[b]` from `eq_ab : a = b` and `th_a : body[a]`.
    pub fn subst_thm(
        &mut self,
        var_id: u32,
        var_ty: TypeId,
        template: TermId,
        eq_ab: Step,
        th_a: Step,
    ) -> Result<Step, CombError> {
        let ctx = mk_lam(self.pb.arena_mut(), var_id, var_ty, template);
        let eq_body = self.rewrite_ctx(ctx, eq_ab)?;
        self.eq_mp(eq_body, th_a)
    }

    /// Unfold a curried `DefConst` `C = λx1 ... xk. body` on arguments `[a1, ..., ak]`
    /// to derive `C a1 ... ak = body[a1, ..., ak]`.
    pub fn unfold_const_app(&mut self, def_step: Step, args: &[TermId]) -> Result<Step, CombError> {
        let mut cur = def_step;
        for &arg in args {
            let r_arg = self.refl(arg)?;
            let comb = self.mk_comb(cur, r_arg)?;
            let (_, _, rhs) = self.pb.arena().dest_eq(comb.concl)?;
            let (abs_tm, _) = dest_app(self.pb.arena(), rhs)?;
            let b = self.beta(abs_tm, arg)?;
            cur = self.trans(comb, b)?;
        }
        Ok(cur)
    }

    /// Start an equational calculation chain from `start_tm`.
    pub fn calc(&mut self, start_tm: TermId) -> EqChain<'_, 'a> {
        EqChain {
            cp: self,
            start: start_tm,
            current: start_tm,
            acc: None,
        }
    }

    // ---- Logic Combinators (using `LogicHashes`) ----

    pub fn truth(&mut self, l: &LogicHashes) -> Step {
        let c = mk_c_true(self.pb.arena_mut());
        self.ref_thm(l.prelude.refs.truth, c)
    }

    pub fn eq_to_true(&mut self, l: &LogicHashes, th_p: Step) -> Step {
        let t = self.truth(l);
        self.deduct(th_p, t)
    }

    pub fn imp_true_thm(&mut self, l: &LogicHashes) -> Step {
        let b = self.pb.arena().ty_bool();
        let p = self.pb.arena_mut().mk_fvar(0, b);
        let ct = mk_c_true(self.pb.arena_mut());
        let lhs = mk_c_imp(self.pb.arena_mut(), ct, p);
        let concl = self.pb.arena_mut().mk_eq_typed(b, lhs, p);
        self.ref_thm(l.prelude.refs.imp_true, concl)
    }

    pub fn mp(&mut self, l: &LogicHashes, th_imp: Step, th_p: Step) -> Result<Step, CombError> {
        let (p, q) = dest_binop_const(self.pb.arena(), th_imp.concl, C_IMP)?;
        if p != th_p.concl {
            return Err(CombError::Rule("mp antecedent mismatch"));
        }
        let truth = self.truth(l);
        let p_eq_t = self.deduct(th_p, truth);
        let c_imp = self.pb.arena_mut().mk_const0(C_IMP);
        let rq = self.refl(q)?;
        let imp_eq = self.app2_eq(c_imp, p_eq_t, rq)?;
        let imp_t_q = self.eq_mp(imp_eq, th_imp)?;
        let it = self.imp_true_thm(l);
        let b = self.pb.arena().ty_bool();
        let it_q = self.inst_term(it, vec![(0, b, q)]);
        self.eq_mp(it_q, imp_t_q)
    }

    pub fn mp_many(
        &mut self,
        l: &LogicHashes,
        mut th: Step,
        args: &[Step],
    ) -> Result<Step, CombError> {
        for &a in args {
            th = self.mp(l, th, a)?;
        }
        Ok(th)
    }

    pub fn conj(&mut self, l: &LogicHashes, th_p: Step, th_q: Step) -> Result<Step, CombError> {
        let truth = self.truth(l);
        let t_eq_p = self.deduct(truth, th_p);
        let t_eq_q = self.deduct(truth, th_q);
        let c_and = self.pb.arena_mut().mk_const0(C_AND);
        let eq_and = self.app2_eq(c_and, t_eq_p, t_eq_q)?;
        let ct = mk_c_true(self.pb.arena_mut());
        let and_tt_tm = mk_c_and(self.pb.arena_mut(), ct, ct);
        let th_tt = self.ref_thm(l.and_t_t, and_tt_tm);
        self.eq_mp(eq_and, th_tt)
    }

    pub fn conj_l(&mut self, l: &LogicHashes, th_and: Step) -> Result<Step, CombError> {
        let (p, q) = dest_binop_const(self.pb.arena(), th_and.concl, C_AND)?;
        let b = self.pb.arena().ty_bool();
        let vp = self.pb.arena_mut().mk_fvar(0, b);
        let vq = self.pb.arena_mut().mk_fvar(1, b);
        let apq = mk_c_and(self.pb.arena_mut(), vp, vq);
        let schema = mk_c_imp(self.pb.arena_mut(), apq, vp);
        let r = self.ref_thm(l.and_elim_l, schema);
        let inst = self.inst_term(r, vec![(0, b, p), (1, b, q)]);
        self.mp(l, inst, th_and)
    }

    pub fn conj_r(&mut self, l: &LogicHashes, th_and: Step) -> Result<Step, CombError> {
        let (p, q) = dest_binop_const(self.pb.arena(), th_and.concl, C_AND)?;
        let b = self.pb.arena().ty_bool();
        let vp = self.pb.arena_mut().mk_fvar(0, b);
        let vq = self.pb.arena_mut().mk_fvar(1, b);
        let apq = mk_c_and(self.pb.arena_mut(), vp, vq);
        let schema = mk_c_imp(self.pb.arena_mut(), apq, vq);
        let r = self.ref_thm(l.and_elim_r, schema);
        let inst = self.inst_term(r, vec![(0, b, p), (1, b, q)]);
        self.mp(l, inst, th_and)
    }

    pub fn disch(&mut self, l: &LogicHashes, hyp_p: TermId, th_q: Step) -> Result<Step, CombError> {
        let q = th_q.concl;
        let a_p = self.assume(hyp_p);
        let th_and = self.conj(l, a_p, th_q)?;
        let and_pq = mk_c_and(self.pb.arena_mut(), hyp_p, q);
        let a_and = self.assume(and_pq);
        let th_p = self.conj_l(l, a_and)?;
        let eq = self.deduct(th_and, th_p);
        let b = self.pb.arena().ty_bool();
        let vp = self.pb.arena_mut().mk_fvar(0, b);
        let vq = self.pb.arena_mut().mk_fvar(1, b);
        let lhs = {
            let apq = mk_c_and(self.pb.arena_mut(), vp, vq);
            self.pb.arena_mut().mk_eq_typed(b, apq, vp)
        };
        let rhs = mk_c_imp(self.pb.arena_mut(), vp, vq);
        let schema = self.pb.arena_mut().mk_eq_typed(b, lhs, rhs);
        let imp_eq = self.ref_thm(l.imp_eq, schema);
        let inst = self.inst_term(imp_eq, vec![(0, b, hyp_p), (1, b, q)]);
        self.eq_mp(inst, eq)
    }

    pub fn disch_many(
        &mut self,
        l: &LogicHashes,
        hyps: &[TermId],
        mut body: Step,
    ) -> Result<Step, CombError> {
        for &hyp in hyps.iter().rev() {
            body = self.disch(l, hyp, body)?;
        }
        Ok(body)
    }

    pub fn forall_unfold(
        &mut self,
        l: &LogicHashes,
        ty: TypeId,
        pred: TermId,
    ) -> Result<Step, CombError> {
        let tv0 = self.pb.arena_mut().ty_var(0);
        let b = self.pb.arena().ty_bool();
        let pty = self.pb.arena_mut().ty_fun(tv0, b);
        let vp = self.pb.arena_mut().mk_fvar(0, pty);
        let lhs = mk_c_forall_pred(self.pb.arena_mut(), tv0, vp);
        let ct = mk_c_true(self.pb.arena_mut());
        let abs_t = self.pb.arena_mut().mk_abs(tv0, ct);
        let rhs = self.pb.arena_mut().mk_eq_typed(pty, vp, abs_t);
        let schema = self.pb.arena_mut().mk_eq_typed(b, lhs, rhs);
        let r = self.ref_thm(l.forall_unfold, schema);
        let it = self.inst_type(r, vec![(0, ty)])?;
        let pty_c = self.pb.arena_mut().ty_fun(ty, b);
        Ok(self.inst_term(it, vec![(0, pty_c, pred)]))
    }

    pub fn forall_intro(
        &mut self,
        l: &LogicHashes,
        fvar_id: u32,
        var_ty: TypeId,
        body_thm: Step,
    ) -> Result<Step, CombError> {
        let truth = self.truth(l);
        let eq_t = self.deduct(body_thm, truth);
        let abs_eq = self.abs(fvar_id, var_ty, eq_t)?;
        let (_, pred, _) = self.pb.arena().dest_eq(abs_eq.concl)?;
        let unf = self.forall_unfold(l, var_ty, pred)?;
        self.eq_mp_rev(unf, abs_eq)
    }

    pub fn forall_intro_many(
        &mut self,
        l: &LogicHashes,
        vars: &[(u32, TypeId)],
        mut body: Step,
    ) -> Result<Step, CombError> {
        for &(id, ty) in vars.iter().rev() {
            body = self.forall_intro(l, id, ty, body)?;
        }
        Ok(body)
    }

    pub fn forall_elim_pred(
        &mut self,
        l: &LogicHashes,
        th_all: Step,
        arg: TermId,
    ) -> Result<Step, CombError> {
        let (ty, pred) = dest_quant_const(self.pb.arena(), th_all.concl, C_FORALL)?;
        let unf = self.forall_unfold(l, ty, pred)?;
        let pred_eq = self.eq_mp(unf, th_all)?;
        let r_arg = self.refl(arg)?;
        let app_eq = self.mk_comb(pred_eq, r_arg)?;
        let (_, _, rhs) = self.pb.arena().dest_eq(app_eq.concl)?;
        let (abs_t, _) = dest_app(self.pb.arena(), rhs)?;
        let b_rhs = self.beta(abs_t, arg)?;
        let p_arg_eq_t = self.trans(app_eq, b_rhs)?;
        let truth = self.truth(l);
        self.eq_mp_rev(p_arg_eq_t, truth)
    }

    pub fn forall_elim(
        &mut self,
        l: &LogicHashes,
        th_all: Step,
        arg: TermId,
    ) -> Result<Step, CombError> {
        let p_arg = self.forall_elim_pred(l, th_all, arg)?;
        if let Ok((pred, _)) = dest_app(self.pb.arena(), p_arg.concl) {
            if matches!(self.pb.arena().terms.get(pred), Ok(TermKind::Abs(_, _))) {
                let b = self.beta(pred, arg)?;
                return self.eq_mp(b, p_arg);
            }
        }
        Ok(p_arg)
    }

    pub fn forall_elim_many(
        &mut self,
        l: &LogicHashes,
        mut th: Step,
        args: &[TermId],
    ) -> Result<Step, CombError> {
        for &arg in args {
            th = self.forall_elim(l, th, arg)?;
        }
        Ok(th)
    }

    pub fn false_elim(
        &mut self,
        l: &LogicHashes,
        th_false: Step,
        target: TermId,
    ) -> Result<Step, CombError> {
        let b = self.pb.arena().ty_bool();
        let vp = self.pb.arena_mut().mk_fvar(0, b);
        let cf = mk_c_false(self.pb.arena_mut());
        let schema = mk_c_imp(self.pb.arena_mut(), cf, vp);
        let r = self.ref_thm(l.false_elim, schema);
        let inst = self.inst_term(r, vec![(0, b, target)]);
        self.mp(l, inst, th_false)
    }

    pub fn not_unfold(&mut self, l: &LogicHashes, p: TermId) -> Step {
        let b = self.pb.arena().ty_bool();
        let vp = self.pb.arena_mut().mk_fvar(0, b);
        let lhs = mk_c_not(self.pb.arena_mut(), vp);
        let cf = mk_c_false(self.pb.arena_mut());
        let rhs = mk_c_imp(self.pb.arena_mut(), vp, cf);
        let schema = self.pb.arena_mut().mk_eq_typed(b, lhs, rhs);
        let r = self.ref_thm(l.not_unfold, schema);
        self.inst_term(r, vec![(0, b, p)])
    }

    pub fn not_intro(
        &mut self,
        l: &LogicHashes,
        p: TermId,
        th_false: Step,
    ) -> Result<Step, CombError> {
        let imp = self.disch(l, p, th_false)?;
        let unf = self.not_unfold(l, p);
        self.eq_mp_rev(unf, imp)
    }

    pub fn not_elim(
        &mut self,
        l: &LogicHashes,
        th_not_p: Step,
        th_p: Step,
    ) -> Result<Step, CombError> {
        let p = th_p.concl;
        let unf = self.not_unfold(l, p);
        let imp = self.eq_mp(unf, th_not_p)?;
        self.mp(l, imp, th_p)
    }

    pub fn not_to_eq_false(
        &mut self,
        l: &LogicHashes,
        th_not_p: Step,
    ) -> Result<Step, CombError> {
        let (_, p) = dest_app(self.pb.arena(), th_not_p.concl)?;
        let cf = mk_c_false(self.pb.arena_mut());
        let a_p = self.assume(p);
        let f_from_p = self.not_elim(l, th_not_p, a_p)?;
        let a_f = self.assume(cf);
        let p_from_f = self.false_elim(l, a_f, p)?;
        Ok(self.deduct(p_from_f, f_from_p))
    }

    pub fn or_intro_l(
        &mut self,
        l: &LogicHashes,
        th_p: Step,
        q: TermId,
    ) -> Result<Step, CombError> {
        let b = self.pb.arena().ty_bool();
        let vp = self.pb.arena_mut().mk_fvar(0, b);
        let vq = self.pb.arena_mut().mk_fvar(1, b);
        let or_pq = mk_c_or(self.pb.arena_mut(), vp, vq);
        let schema = mk_c_imp(self.pb.arena_mut(), vp, or_pq);
        let r = self.ref_thm(l.or_intro_l, schema);
        let inst = self.inst_term(r, vec![(0, b, th_p.concl), (1, b, q)]);
        self.mp(l, inst, th_p)
    }

    pub fn or_intro_r(
        &mut self,
        l: &LogicHashes,
        p: TermId,
        th_q: Step,
    ) -> Result<Step, CombError> {
        let b = self.pb.arena().ty_bool();
        let vp = self.pb.arena_mut().mk_fvar(0, b);
        let vq = self.pb.arena_mut().mk_fvar(1, b);
        let or_pq = mk_c_or(self.pb.arena_mut(), vp, vq);
        let schema = mk_c_imp(self.pb.arena_mut(), vq, or_pq);
        let r = self.ref_thm(l.or_intro_r, schema);
        let inst = self.inst_term(r, vec![(0, b, p), (1, b, th_q.concl)]);
        self.mp(l, inst, th_q)
    }

    pub fn or_elim(
        &mut self,
        l: &LogicHashes,
        th_or: Step,
        th_pr: Step,
        th_qr: Step,
    ) -> Result<Step, CombError> {
        let (p, q) = dest_binop_const(self.pb.arena(), th_or.concl, C_OR)?;
        let (_, r_tm) = dest_binop_const(self.pb.arena(), th_pr.concl, C_IMP)?;
        let b = self.pb.arena().ty_bool();
        let vp = self.pb.arena_mut().mk_fvar(0, b);
        let vq = self.pb.arena_mut().mk_fvar(1, b);
        let vr = self.pb.arena_mut().mk_fvar(2, b);
        let or_pq = mk_c_or(self.pb.arena_mut(), vp, vq);
        let pr = mk_c_imp(self.pb.arena_mut(), vp, vr);
        let qr = mk_c_imp(self.pb.arena_mut(), vq, vr);
        let i2 = mk_c_imp(self.pb.arena_mut(), qr, vr);
        let i1 = mk_c_imp(self.pb.arena_mut(), pr, i2);
        let schema = mk_c_imp(self.pb.arena_mut(), or_pq, i1);
        let r = self.ref_thm(l.or_elim, schema);
        let inst = self.inst_term(r, vec![(0, b, p), (1, b, q), (2, b, r_tm)]);
        let s1 = self.mp(l, inst, th_or)?;
        let s2 = self.mp(l, s1, th_pr)?;
        self.mp(l, s2, th_qr)
    }

    pub fn exists_intro(
        &mut self,
        l: &LogicHashes,
        ty: TypeId,
        pred: TermId,
        witness: TermId,
        th_pw: Step,
    ) -> Result<Step, CombError> {
        let tv0 = self.pb.arena_mut().ty_var(0);
        let b = self.pb.arena().ty_bool();
        let pty = self.pb.arena_mut().ty_fun(tv0, b);
        let vp = self.pb.arena_mut().mk_fvar(0, pty);
        let vx = self.pb.arena_mut().mk_fvar(1, tv0);
        let px = self.pb.arena_mut().mk_app(vp, vx);
        let ex_p = mk_c_exists_pred(self.pb.arena_mut(), tv0, vp);
        let schema = mk_c_imp(self.pb.arena_mut(), px, ex_p);
        let r = self.ref_thm(l.exists_intro, schema);
        let it = self.inst_type(r, vec![(0, ty)])?;
        let pty_c = self.pb.arena_mut().ty_fun(ty, b);
        let inst = self.inst_term(it, vec![(0, pty_c, pred), (1, ty, witness)]);
        let p_w_app = self.pb.arena_mut().mk_app(pred, witness);
        let th_app = if th_pw.concl == p_w_app {
            th_pw
        } else {
            let b_eq = self.beta(pred, witness)?;
            self.eq_mp_rev(b_eq, th_pw)?
        };
        self.mp(l, inst, th_app)
    }

    pub fn exists_elim(
        &mut self,
        l: &LogicHashes,
        th_ex: Step,
        fvar_id: u32,
        var_ty: TypeId,
        th_q_from_px: Step,
    ) -> Result<Step, CombError> {
        let (ty, pred) = dest_quant_const(self.pb.arena(), th_ex.concl, C_EXISTS)?;
        if ty != var_ty {
            return Err(CombError::Rule("exists_elim type mismatch"));
        }
        let vx = self.pb.arena_mut().mk_fvar(fvar_id, ty);
        let px_app = self.pb.arena_mut().mk_app(pred, vx);
        let th_body = if matches!(self.pb.arena().terms.get(pred), Ok(TermKind::Abs(_, _))) {
            let b_eq = self.beta(pred, vx)?;
            let a_app = self.assume(px_app);
            let th_red = self.eq_mp(b_eq, a_app)?;
            let imp_red = self.disch(l, th_red.concl, th_q_from_px)?;
            let th_q = self.mp(l, imp_red, th_red)?;
            self.disch(l, px_app, th_q)?
        } else {
            self.disch(l, px_app, th_q_from_px)?
        };
        let all_imp = self.forall_intro(l, fvar_id, ty, th_body)?;

        let tv0 = self.pb.arena_mut().ty_var(0);
        let b = self.pb.arena().ty_bool();
        let pty = self.pb.arena_mut().ty_fun(tv0, b);
        let vp = self.pb.arena_mut().mk_fvar(0, pty);
        let vq = self.pb.arena_mut().mk_fvar(1, b);
        let x0 = self.pb.arena_mut().mk_fvar(2, tv0);
        let px0 = self.pb.arena_mut().mk_app(vp, x0);
        let px0_q = mk_c_imp(self.pb.arena_mut(), px0, vq);
        let all_px_q = mk_c_forall(self.pb.arena_mut(), 2, tv0, px0_q);
        let ex_p = mk_c_exists_pred(self.pb.arena_mut(), tv0, vp);
        let inner = mk_c_imp(self.pb.arena_mut(), all_px_q, vq);
        let schema = mk_c_imp(self.pb.arena_mut(), ex_p, inner);
        let r = self.ref_thm(l.exists_elim, schema);
        let it = self.inst_type(r, vec![(0, ty)])?;
        let pty_c = self.pb.arena_mut().ty_fun(ty, b);
        let inst = self.inst_term(it, vec![(0, pty_c, pred), (1, b, th_q_from_px.concl)]);
        let s1 = self.mp(l, inst, th_ex)?;
        self.mp(l, s1, all_imp)
    }

    pub fn choice_inst(
        &mut self,
        l: &LogicHashes,
        ty: TypeId,
        pred: TermId,
        witness: TermId,
    ) -> Result<Step, CombError> {
        let tv0 = self.pb.arena_mut().ty_var(0);
        let b = self.pb.arena().ty_bool();
        let pty = self.pb.arena_mut().ty_fun(tv0, b);
        let vp = self.pb.arena_mut().mk_fvar(0, pty);
        let vx = self.pb.arena_mut().mk_fvar(1, tv0);
        let px = self.pb.arena_mut().mk_app(vp, vx);
        let ch = self.pb.arena_mut().mk_const(CONST_CHOICE, vec![tv0]);
        let cp = self.pb.arena_mut().mk_app(ch, vp);
        let pcp = self.pb.arena_mut().mk_app(vp, cp);
        let schema = mk_c_imp(self.pb.arena_mut(), px, pcp);
        let r = self.ref_thm(l.choice_thm, schema);
        let it = self.inst_type(r, vec![(0, ty)])?;
        let pty_c = self.pb.arena_mut().ty_fun(ty, b);
        Ok(self.inst_term(it, vec![(0, pty_c, pred), (1, ty, witness)]))
    }

    pub fn cond_true(
        &mut self,
        l: &LogicHashes,
        ty: TypeId,
        t: TermId,
        e: TermId,
    ) -> Result<Step, CombError> {
        let tv0 = self.pb.arena_mut().ty_var(0);
        let ct = mk_c_true(self.pb.arena_mut());
        let vt = self.pb.arena_mut().mk_fvar(0, tv0);
        let ve = self.pb.arena_mut().mk_fvar(1, tv0);
        let lhs = mk_c_cond(self.pb.arena_mut(), tv0, ct, vt, ve);
        let schema = self.pb.arena_mut().mk_eq_typed(tv0, lhs, vt);
        let r = self.ref_thm(l.cond_true, schema);
        let it = self.inst_type(r, vec![(0, ty)])?;
        Ok(self.inst_term(it, vec![(0, ty, t), (1, ty, e)]))
    }

    pub fn cond_false(
        &mut self,
        l: &LogicHashes,
        ty: TypeId,
        t: TermId,
        e: TermId,
    ) -> Result<Step, CombError> {
        let tv0 = self.pb.arena_mut().ty_var(0);
        let cf = mk_c_false(self.pb.arena_mut());
        let vt = self.pb.arena_mut().mk_fvar(0, tv0);
        let ve = self.pb.arena_mut().mk_fvar(1, tv0);
        let lhs = mk_c_cond(self.pb.arena_mut(), tv0, cf, vt, ve);
        let schema = self.pb.arena_mut().mk_eq_typed(tv0, lhs, ve);
        let r = self.ref_thm(l.cond_false, schema);
        let it = self.inst_type(r, vec![(0, ty)])?;
        Ok(self.inst_term(it, vec![(0, ty, t), (1, ty, e)]))
    }

    pub fn excluded_middle(&mut self, l: &LogicHashes, p: TermId) -> Step {
        let b = self.pb.arena().ty_bool();
        let v0 = self.pb.arena_mut().mk_fvar(0, b);
        let nv0 = mk_c_not(self.pb.arena_mut(), v0);
        let schema = mk_c_or(self.pb.arena_mut(), v0, nv0);
        let r = self.ref_thm(l.excluded_middle, schema);
        self.inst_term(r, vec![(0, b, p)])
    }

    pub fn bool_cases(&mut self, l: &LogicHashes, p: TermId) -> Step {
        let b = self.pb.arena().ty_bool();
        let v0 = self.pb.arena_mut().mk_fvar(0, b);
        let ct = mk_c_true(self.pb.arena_mut());
        let cf = mk_c_false(self.pb.arena_mut());
        let et = self.pb.arena_mut().mk_eq_typed(b, v0, ct);
        let ef = self.pb.arena_mut().mk_eq_typed(b, v0, cf);
        let schema = mk_c_or(self.pb.arena_mut(), et, ef);
        let r = self.ref_thm(l.bool_cases, schema);
        self.inst_term(r, vec![(0, b, p)])
    }

    pub fn bool_ind(
        &mut self,
        l: &LogicHashes,
        pred: TermId,
        th_t: Step,
        th_f: Step,
    ) -> Result<Step, CombError> {
        let b = self.pb.arena().ty_bool();
        let bb = self.pb.arena_mut().ty_fun(b, b);
        let vp = self.pb.arena_mut().mk_fvar(0, bb);
        let ct = mk_c_true(self.pb.arena_mut());
        let cf = mk_c_false(self.pb.arena_mut());
        let pt = self.pb.arena_mut().mk_app(vp, ct);
        let pf = self.pb.arena_mut().mk_app(vp, cf);
        let all_p = mk_c_forall_pred(self.pb.arena_mut(), b, vp);
        let i2 = mk_c_imp(self.pb.arena_mut(), pf, all_p);
        let schema = mk_c_imp(self.pb.arena_mut(), pt, i2);
        let r = self.ref_thm(l.bool_ind, schema);
        let inst = self.inst_term(r, vec![(0, bb, pred)]);
        let pt_c = self.pb.arena_mut().mk_app(pred, ct);
        let pf_c = self.pb.arena_mut().mk_app(pred, cf);
        let s_t = if th_t.concl == pt_c {
            th_t
        } else {
            let beq = self.beta(pred, ct)?;
            self.eq_mp_rev(beq, th_t)?
        };
        let s_f = if th_f.concl == pf_c {
            th_f
        } else {
            let beq = self.beta(pred, cf)?;
            self.eq_mp_rev(beq, th_f)?
        };
        let s1 = self.mp(l, inst, s_t)?;
        self.mp(l, s1, s_f)
    }

    /// Derive `⊢ f = g` from `⊢ f x = g x` where `(var_id, dom_ty)` is not free in hyps, `f`, `g`.
    pub fn fun_ext_from_pointwise(
        &mut self,
        dom_ty: TypeId,
        cod_ty: TypeId,
        var_id: u32,
        f_tm: TermId,
        g_tm: TermId,
        pointwise_eq: Step,
    ) -> Result<Step, CombError> {
        let abs_eq = self.abs(var_id, dom_ty, pointwise_eq)?;
        let eta_f = self.eta_reduce(dom_ty, cod_ty, f_tm)?;
        let eta_g = self.eta_reduce(dom_ty, cod_ty, g_tm)?;
        let eta_f_s = self.sym(eta_f)?;
        self.trans_chain(&[eta_f_s, abs_eq, eta_g])
    }

    pub fn fst_pair(
        &mut self,
        l: &LogicHashes,
        ty_a: TypeId,
        ty_b: TypeId,
        a: TermId,
        b_tm: TermId,
    ) -> Result<Step, CombError> {
        let tv0 = self.pb.arena_mut().ty_var(0);
        let tv1 = self.pb.arena_mut().ty_var(1);
        let va = self.pb.arena_mut().mk_fvar(0, tv0);
        let vb = self.pb.arena_mut().mk_fvar(1, tv1);
        let pr = mk_pair(self.pb.arena_mut(), tv0, tv1, va, vb);
        let lhs = mk_fst(self.pb.arena_mut(), tv0, tv1, pr);
        let schema = self.pb.arena_mut().mk_eq_typed(tv0, lhs, va);
        let r = self.ref_thm(l.fst_pair, schema);
        let it = self.inst_type(r, vec![(0, ty_a), (1, ty_b)])?;
        Ok(self.inst_term(it, vec![(0, ty_a, a), (1, ty_b, b_tm)]))
    }

    pub fn snd_pair(
        &mut self,
        l: &LogicHashes,
        ty_a: TypeId,
        ty_b: TypeId,
        a: TermId,
        b_tm: TermId,
    ) -> Result<Step, CombError> {
        let tv0 = self.pb.arena_mut().ty_var(0);
        let tv1 = self.pb.arena_mut().ty_var(1);
        let va = self.pb.arena_mut().mk_fvar(0, tv0);
        let vb = self.pb.arena_mut().mk_fvar(1, tv1);
        let pr = mk_pair(self.pb.arena_mut(), tv0, tv1, va, vb);
        let lhs = mk_snd(self.pb.arena_mut(), tv0, tv1, pr);
        let schema = self.pb.arena_mut().mk_eq_typed(tv1, lhs, vb);
        let r = self.ref_thm(l.snd_pair, schema);
        let it = self.inst_type(r, vec![(0, ty_a), (1, ty_b)])?;
        Ok(self.inst_term(it, vec![(0, ty_a, a), (1, ty_b, b_tm)]))
    }

    pub fn pair_inj(
        &mut self,
        l: &LogicHashes,
        ty_a: TypeId,
        ty_b: TypeId,
        eq_pairs: Step,
    ) -> Result<Step, CombError> {
        let (_, lhs_p, rhs_p) = self.pb.arena().dest_eq(eq_pairs.concl)?;
        let (f1, b_tm) = dest_app(self.pb.arena(), lhs_p)?;
        let (_, a_tm) = dest_app(self.pb.arena(), f1)?;
        let (f2, d_tm) = dest_app(self.pb.arena(), rhs_p)?;
        let (_, c_tm) = dest_app(self.pb.arena(), f2)?;

        let tv0 = self.pb.arena_mut().ty_var(0);
        let tv1 = self.pb.arena_mut().ty_var(1);
        let va = self.pb.arena_mut().mk_fvar(0, tv0);
        let vb = self.pb.arena_mut().mk_fvar(1, tv1);
        let vc = self.pb.arena_mut().mk_fvar(2, tv0);
        let vd = self.pb.arena_mut().mk_fvar(3, tv1);
        let pab = mk_pair(self.pb.arena_mut(), tv0, tv1, va, vb);
        let pcd = mk_pair(self.pb.arena_mut(), tv0, tv1, vc, vd);
        let tp = ty_pair(self.pb.arena_mut(), tv0, tv1);
        let peq = self.pb.arena_mut().mk_eq_typed(tp, pab, pcd);
        let ac = self.pb.arena_mut().mk_eq_typed(tv0, va, vc);
        let bd = self.pb.arena_mut().mk_eq_typed(tv1, vb, vd);
        let both = mk_c_and(self.pb.arena_mut(), ac, bd);
        let schema = mk_c_imp(self.pb.arena_mut(), peq, both);
        let r = self.ref_thm(l.pair_inj, schema);
        let it = self.inst_type(r, vec![(0, ty_a), (1, ty_b)])?;
        let inst = self.inst_term(
            it,
            vec![
                (0, ty_a, a_tm),
                (1, ty_b, b_tm),
                (2, ty_a, c_tm),
                (3, ty_b, d_tm),
            ],
        );
        self.mp(l, inst, eq_pairs)
    }

    pub fn pair_surj(
        &mut self,
        l: &LogicHashes,
        ty_a: TypeId,
        ty_b: TypeId,
        p: TermId,
    ) -> Result<Step, CombError> {
        let tv0 = self.pb.arena_mut().ty_var(0);
        let tv1 = self.pb.arena_mut().ty_var(1);
        let tp = ty_pair(self.pb.arena_mut(), tv0, tv1);
        let vp = self.pb.arena_mut().mk_fvar(0, tp);
        let fp = mk_fst(self.pb.arena_mut(), tv0, tv1, vp);
        let sp = mk_snd(self.pb.arena_mut(), tv0, tv1, vp);
        let lhs = mk_pair(self.pb.arena_mut(), tv0, tv1, fp, sp);
        let schema = self.pb.arena_mut().mk_eq_typed(tp, lhs, vp);
        let r = self.ref_thm(l.pair_surj, schema);
        let it = self.inst_type(r, vec![(0, ty_a), (1, ty_b)])?;
        let tp_c = ty_pair(self.pb.arena_mut(), ty_a, ty_b);
        Ok(self.inst_term(it, vec![(0, tp_c, p)]))
    }

    pub fn pair_cases(
        &mut self,
        l: &LogicHashes,
        ty_a: TypeId,
        ty_b: TypeId,
        pred: TermId,
        th_ab: Step,
    ) -> Result<Step, CombError> {
        let tv0 = self.pb.arena_mut().ty_var(0);
        let tv1 = self.pb.arena_mut().ty_var(1);
        let b = self.pb.arena().ty_bool();
        let tp = ty_pair(self.pb.arena_mut(), tv0, tv1);
        let pty = self.pb.arena_mut().ty_fun(tp, b);
        let vp = self.pb.arena_mut().mk_fvar(0, pty);
        let va = self.pb.arena_mut().mk_fvar(1, tv0);
        let vb = self.pb.arena_mut().mk_fvar(2, tv1);
        let pr = mk_pair(self.pb.arena_mut(), tv0, tv1, va, vb);
        let p_pr = self.pb.arena_mut().mk_app(vp, pr);
        let all_b = mk_c_forall(self.pb.arena_mut(), 2, tv1, p_pr);
        let all_ab = mk_c_forall(self.pb.arena_mut(), 1, tv0, all_b);
        let all_p = mk_c_forall_pred(self.pb.arena_mut(), tp, vp);
        let schema = mk_c_imp(self.pb.arena_mut(), all_ab, all_p);
        let r = self.ref_thm(l.pair_cases, schema);
        let it = self.inst_type(r, vec![(0, ty_a), (1, ty_b)])?;
        let tp_c = ty_pair(self.pb.arena_mut(), ty_a, ty_b);
        let pty_c = self.pb.arena_mut().ty_fun(tp_c, b);
        let inst = self.inst_term(it, vec![(0, pty_c, pred)]);
        self.mp(l, inst, th_ab)
    }

    // ---- Structural & Bounded Induction Combinators ----

    pub fn nat_ind(
        &mut self,
        nl: &NatListHashes,
        pred: TermId,
        th_zero: Step,
        th_step: Step,
    ) -> Result<Step, CombError> {
        let l = &nl.logic;
        let b = self.pb.arena().ty_bool();
        let nat = ty_nat(self.pb.arena_mut());
        let pty = self.pb.arena_mut().ty_fun(nat, b);
        let vp = self.pb.arena_mut().mk_fvar(0, pty);
        let vn = self.pb.arena_mut().mk_fvar(1, nat);
        let nz = mk_nat_zero(self.pb.arena_mut());
        let pz = self.pb.arena_mut().mk_app(vp, nz);
        let pn = self.pb.arena_mut().mk_app(vp, vn);
        let sn = mk_nat_suc(self.pb.arena_mut(), vn);
        let psn = self.pb.arena_mut().mk_app(vp, sn);
        let imp_st = mk_c_imp(self.pb.arena_mut(), pn, psn);
        let all_step = mk_c_forall(self.pb.arena_mut(), 1, nat, imp_st);
        let hyp = mk_c_and(self.pb.arena_mut(), pz, all_step);
        let all_p = mk_c_forall_pred(self.pb.arena_mut(), nat, vp);
        let schema = mk_c_imp(self.pb.arena_mut(), hyp, all_p);

        let r = self.ref_thm(nl.nat_induction, schema);
        let inst = self.inst_term(r, vec![(0, pty, pred)]);
        let pz_c = self.pb.arena_mut().mk_app(pred, nz);
        let tz = if th_zero.concl == pz_c {
            th_zero
        } else {
            let bz = self.beta(pred, nz)?;
            self.eq_mp_rev(bz, th_zero)?
        };
        let both = self.conj(l, tz, th_step)?;
        self.mp(l, inst, both)
    }

    pub fn nat_strong_ind(
        &mut self,
        na: &NatArithHashes,
        pred: TermId,
        th_step: Step,
    ) -> Result<Step, CombError> {
        let l = &na.nl.logic;
        let b = self.pb.arena().ty_bool();
        let nat = ty_nat(self.pb.arena_mut());
        let pty = self.pb.arena_mut().ty_fun(nat, b);
        let vp = self.pb.arena_mut().mk_fvar(0, pty);
        let vn = self.pb.arena_mut().mk_fvar(1, nat);
        let vm = self.pb.arena_mut().mk_fvar(2, nat);
        let lt_mn = mk_nat_lt(self.pb.arena_mut(), vm, vn);
        let pm = self.pb.arena_mut().mk_app(vp, vm);
        let imp_ih = mk_c_imp(self.pb.arena_mut(), lt_mn, pm);
        let ih = mk_c_forall(self.pb.arena_mut(), 2, nat, imp_ih);
        let pn = self.pb.arena_mut().mk_app(vp, vn);
        let imp_n = mk_c_imp(self.pb.arena_mut(), ih, pn);
        let hyp = mk_c_forall(self.pb.arena_mut(), 1, nat, imp_n);
        let all_p = mk_c_forall_pred(self.pb.arena_mut(), nat, vp);
        let schema = mk_c_imp(self.pb.arena_mut(), hyp, all_p);
        let r = self.ref_thm(na.nat_strong_ind, schema);
        let inst = self.inst_term(r, vec![(0, pty, pred)]);
        self.mp(l, inst, th_step)
    }

    pub fn list_ind(
        &mut self,
        nl: &NatListHashes,
        elem_ty: TypeId,
        pred: TermId,
        th_nil: Step,
        th_cons: Step,
    ) -> Result<Step, CombError> {
        let l = &nl.logic;
        let tv0 = self.pb.arena_mut().ty_var(0);
        let b = self.pb.arena().ty_bool();
        let l0 = ty_list(self.pb.arena_mut(), tv0);
        let pty = self.pb.arena_mut().ty_fun(l0, b);
        let vp = self.pb.arena_mut().mk_fvar(0, pty);
        let ve = self.pb.arena_mut().mk_fvar(1, tv0);
        let vt = self.pb.arena_mut().mk_fvar(2, l0);
        let nil0 = mk_nil(self.pb.arena_mut(), tv0);
        let p_nil = self.pb.arena_mut().mk_app(vp, nil0);
        let p_t = self.pb.arena_mut().mk_app(vp, vt);
        let cons_et = mk_cons(self.pb.arena_mut(), tv0, ve, vt);
        let p_cons = self.pb.arena_mut().mk_app(vp, cons_et);
        let imp_step = mk_c_imp(self.pb.arena_mut(), p_t, p_cons);
        let all_t = mk_c_forall(self.pb.arena_mut(), 2, l0, imp_step);
        let all_et = mk_c_forall(self.pb.arena_mut(), 1, tv0, all_t);
        let hyp = mk_c_and(self.pb.arena_mut(), p_nil, all_et);
        let concl_all = mk_c_forall_pred(self.pb.arena_mut(), l0, vp);
        let schema = mk_c_imp(self.pb.arena_mut(), hyp, concl_all);

        let r = self.ref_thm(nl.list_induction, schema);
        let it = self.inst_type(r, vec![(0, elem_ty)])?;
        let lc = ty_list(self.pb.arena_mut(), elem_ty);
        let pty_c = self.pb.arena_mut().ty_fun(lc, b);
        let inst = self.inst_term(it, vec![(0, pty_c, pred)]);
        let nil_c = mk_nil(self.pb.arena_mut(), elem_ty);
        let p_nil_c = self.pb.arena_mut().mk_app(pred, nil_c);
        let t_nil = if th_nil.concl == p_nil_c {
            th_nil
        } else {
            let bn = self.beta(pred, nil_c)?;
            self.eq_mp_rev(bn, th_nil)?
        };
        let both = self.conj(l, t_nil, th_cons)?;
        self.mp(l, inst, both)
    }

    // ---- Nat Arithmetic `RefThm` Helpers (over `NatArithHashes`) ----

    pub fn nat_suc_neq_zero(&mut self, nl: &NatListHashes, n: TermId) -> Step {
        let nat = ty_nat(self.pb.arena_mut());
        let v0 = self.pb.arena_mut().mk_fvar(0, nat);
        let s0 = mk_nat_suc(self.pb.arena_mut(), v0);
        let z = mk_nat_zero(self.pb.arena_mut());
        let eq = self.pb.arena_mut().mk_eq_typed(nat, s0, z);
        let schema = mk_c_not(self.pb.arena_mut(), eq);
        let r = self.ref_thm(nl.nat_suc_neq_zero, schema);
        self.inst_term(r, vec![(0, nat, n)])
    }

    pub fn nat_suc_inj(&mut self, nl: &NatListHashes, eq_step: Step) -> Result<Step, CombError> {
        let l = &nl.logic;
        let nat = ty_nat(self.pb.arena_mut());
        let (_, lhs, rhs) = self.pb.arena().dest_eq(eq_step.concl)?;
        let (_, m) = dest_app(self.pb.arena(), lhs)?;
        let (_, n) = dest_app(self.pb.arena(), rhs)?;
        let v0 = self.pb.arena_mut().mk_fvar(0, nat);
        let v1 = self.pb.arena_mut().mk_fvar(1, nat);
        let s0 = mk_nat_suc(self.pb.arena_mut(), v0);
        let s1 = mk_nat_suc(self.pb.arena_mut(), v1);
        let hyp = self.pb.arena_mut().mk_eq_typed(nat, s0, s1);
        let concl = self.pb.arena_mut().mk_eq_typed(nat, v0, v1);
        let schema = mk_c_imp(self.pb.arena_mut(), hyp, concl);
        let r = self.ref_thm(nl.nat_suc_inj, schema);
        let inst = self.inst_term(r, vec![(0, nat, m), (1, nat, n)]);
        self.mp(l, inst, eq_step)
    }

    pub fn nat_pred_suc(&mut self, nl: &NatListHashes, n: TermId) -> Step {
        let nat = ty_nat(self.pb.arena_mut());
        let v0 = self.pb.arena_mut().mk_fvar(0, nat);
        let s0 = mk_nat_suc(self.pb.arena_mut(), v0);
        let ps0 = mk_nat_pred(self.pb.arena_mut(), s0);
        let schema = self.pb.arena_mut().mk_eq_typed(nat, ps0, v0);
        let r = self.ref_thm(nl.nat_pred_suc, schema);
        self.inst_term(r, vec![(0, nat, n)])
    }

    pub fn nat_rec_zero(
        &mut self,
        na: &NatArithHashes,
        ty: TypeId,
        base: TermId,
        step: TermId,
    ) -> Result<Step, CombError> {
        let nat = ty_nat(self.pb.arena_mut());
        let tv0 = self.pb.arena_mut().ty_var(0);
        let a_a = self.pb.arena_mut().ty_fun(tv0, tv0);
        let fty = self.pb.arena_mut().ty_fun(nat, a_a);
        let vz = self.pb.arena_mut().mk_fvar(0, tv0);
        let vf = self.pb.arena_mut().mk_fvar(1, fty);
        let nz = mk_nat_zero(self.pb.arena_mut());
        let lhs = mk_nat_rec(self.pb.arena_mut(), tv0, vz, vf, nz);
        let schema = self.pb.arena_mut().mk_eq_typed(tv0, lhs, vz);
        let r = self.ref_thm(na.nat_rec_zero, schema);
        let it = self.inst_type(r, vec![(0, ty)])?;
        let ty_ty = self.pb.arena_mut().ty_fun(ty, ty);
        let fty_c = self.pb.arena_mut().ty_fun(nat, ty_ty);
        Ok(self.inst_term(it, vec![(0, ty, base), (1, fty_c, step)]))
    }

    pub fn nat_rec_suc(
        &mut self,
        na: &NatArithHashes,
        ty: TypeId,
        base: TermId,
        step: TermId,
        n: TermId,
    ) -> Result<Step, CombError> {
        let nat = ty_nat(self.pb.arena_mut());
        let tv0 = self.pb.arena_mut().ty_var(0);
        let a_a = self.pb.arena_mut().ty_fun(tv0, tv0);
        let fty = self.pb.arena_mut().ty_fun(nat, a_a);
        let vz = self.pb.arena_mut().mk_fvar(0, tv0);
        let vf = self.pb.arena_mut().mk_fvar(1, fty);
        let vn = self.pb.arena_mut().mk_fvar(2, nat);
        let sn = mk_nat_suc(self.pb.arena_mut(), vn);
        let lhs = mk_nat_rec(self.pb.arena_mut(), tv0, vz, vf, sn);
        let rec = mk_nat_rec(self.pb.arena_mut(), tv0, vz, vf, vn);
        let rhs = mk_app2(self.pb.arena_mut(), vf, vn, rec);
        let schema = self.pb.arena_mut().mk_eq_typed(tv0, lhs, rhs);
        let r = self.ref_thm(na.nat_rec_suc, schema);
        let it = self.inst_type(r, vec![(0, ty)])?;
        let ty_ty = self.pb.arena_mut().ty_fun(ty, ty);
        let fty_c = self.pb.arena_mut().ty_fun(nat, ty_ty);
        Ok(self.inst_term(it, vec![(0, ty, base), (1, fty_c, step), (2, nat, n)]))
    }

    pub fn nat_add_zero_l(&mut self, na: &NatArithHashes, n: TermId) -> Step {
        let nat = ty_nat(self.pb.arena_mut());
        let v1 = self.pb.arena_mut().mk_fvar(1, nat);
        let nz = mk_nat_zero(self.pb.arena_mut());
        let lhs = mk_nat_add(self.pb.arena_mut(), nz, v1);
        let schema = self.pb.arena_mut().mk_eq_typed(nat, lhs, v1);
        let r = self.ref_thm(na.nat_add_zero_l, schema);
        self.inst_term(r, vec![(1, nat, n)])
    }

    pub fn nat_add_zero_r(&mut self, na: &NatArithHashes, m: TermId) -> Step {
        let nat = ty_nat(self.pb.arena_mut());
        let v0 = self.pb.arena_mut().mk_fvar(0, nat);
        let nz = mk_nat_zero(self.pb.arena_mut());
        let lhs = mk_nat_add(self.pb.arena_mut(), v0, nz);
        let schema = self.pb.arena_mut().mk_eq_typed(nat, lhs, v0);
        let r = self.ref_thm(na.nat_add_zero_r, schema);
        self.inst_term(r, vec![(0, nat, m)])
    }

    pub fn nat_add_suc_l(&mut self, na: &NatArithHashes, m: TermId, n: TermId) -> Step {
        let nat = ty_nat(self.pb.arena_mut());
        let v0 = self.pb.arena_mut().mk_fvar(0, nat);
        let v1 = self.pb.arena_mut().mk_fvar(1, nat);
        let s0 = mk_nat_suc(self.pb.arena_mut(), v0);
        let lhs = mk_nat_add(self.pb.arena_mut(), s0, v1);
        let a01 = mk_nat_add(self.pb.arena_mut(), v0, v1);
        let rhs = mk_nat_suc(self.pb.arena_mut(), a01);
        let schema = self.pb.arena_mut().mk_eq_typed(nat, lhs, rhs);
        let r = self.ref_thm(na.nat_add_suc_l, schema);
        self.inst_term(r, vec![(0, nat, m), (1, nat, n)])
    }

    pub fn nat_add_suc_r(&mut self, na: &NatArithHashes, m: TermId, n: TermId) -> Step {
        let nat = ty_nat(self.pb.arena_mut());
        let v0 = self.pb.arena_mut().mk_fvar(0, nat);
        let v1 = self.pb.arena_mut().mk_fvar(1, nat);
        let s1 = mk_nat_suc(self.pb.arena_mut(), v1);
        let lhs = mk_nat_add(self.pb.arena_mut(), v0, s1);
        let a01 = mk_nat_add(self.pb.arena_mut(), v0, v1);
        let rhs = mk_nat_suc(self.pb.arena_mut(), a01);
        let schema = self.pb.arena_mut().mk_eq_typed(nat, lhs, rhs);
        let r = self.ref_thm(na.nat_add_suc_r, schema);
        self.inst_term(r, vec![(0, nat, m), (1, nat, n)])
    }

    pub fn nat_add_comm(&mut self, na: &NatArithHashes, m: TermId, n: TermId) -> Step {
        let nat = ty_nat(self.pb.arena_mut());
        let v0 = self.pb.arena_mut().mk_fvar(0, nat);
        let v1 = self.pb.arena_mut().mk_fvar(1, nat);
        let lhs = mk_nat_add(self.pb.arena_mut(), v0, v1);
        let rhs = mk_nat_add(self.pb.arena_mut(), v1, v0);
        let schema = self.pb.arena_mut().mk_eq_typed(nat, lhs, rhs);
        let r = self.ref_thm(na.nat_add_comm, schema);
        self.inst_term(r, vec![(0, nat, m), (1, nat, n)])
    }

    pub fn nat_add_assoc(
        &mut self,
        na: &NatArithHashes,
        a: TermId,
        b_tm: TermId,
        c: TermId,
    ) -> Step {
        let nat = ty_nat(self.pb.arena_mut());
        let v0 = self.pb.arena_mut().mk_fvar(0, nat);
        let v1 = self.pb.arena_mut().mk_fvar(1, nat);
        let v2 = self.pb.arena_mut().mk_fvar(2, nat);
        let a01 = mk_nat_add(self.pb.arena_mut(), v0, v1);
        let lhs = mk_nat_add(self.pb.arena_mut(), a01, v2);
        let a12 = mk_nat_add(self.pb.arena_mut(), v1, v2);
        let rhs = mk_nat_add(self.pb.arena_mut(), v0, a12);
        let schema = self.pb.arena_mut().mk_eq_typed(nat, lhs, rhs);
        let r = self.ref_thm(na.nat_add_assoc, schema);
        self.inst_term(r, vec![(0, nat, a), (1, nat, b_tm), (2, nat, c)])
    }

    pub fn nat_add_cancel_l(
        &mut self,
        na: &NatArithHashes,
        a: TermId,
        b_tm: TermId,
        c: TermId,
        eq_step: Step,
    ) -> Result<Step, CombError> {
        let nat = ty_nat(self.pb.arena_mut());
        let v0 = self.pb.arena_mut().mk_fvar(0, nat);
        let v1 = self.pb.arena_mut().mk_fvar(1, nat);
        let v2 = self.pb.arena_mut().mk_fvar(2, nat);
        let a01 = mk_nat_add(self.pb.arena_mut(), v0, v1);
        let a02 = mk_nat_add(self.pb.arena_mut(), v0, v2);
        let hyp = self.pb.arena_mut().mk_eq_typed(nat, a01, a02);
        let concl = self.pb.arena_mut().mk_eq_typed(nat, v1, v2);
        let schema = mk_c_imp(self.pb.arena_mut(), hyp, concl);
        let r = self.ref_thm(na.nat_add_cancel_l, schema);
        let inst = self.inst_term(r, vec![(0, nat, a), (1, nat, b_tm), (2, nat, c)]);
        self.mp(&na.nl.logic, inst, eq_step)
    }

    pub fn nat_mul_zero_l(&mut self, na: &NatArithHashes, n: TermId) -> Step {
        let nat = ty_nat(self.pb.arena_mut());
        let v1 = self.pb.arena_mut().mk_fvar(1, nat);
        let nz = mk_nat_zero(self.pb.arena_mut());
        let lhs = mk_nat_mul(self.pb.arena_mut(), nz, v1);
        let schema = self.pb.arena_mut().mk_eq_typed(nat, lhs, nz);
        let r = self.ref_thm(na.nat_mul_zero_l, schema);
        self.inst_term(r, vec![(1, nat, n)])
    }

    pub fn nat_mul_zero_r(&mut self, na: &NatArithHashes, m: TermId) -> Step {
        let nat = ty_nat(self.pb.arena_mut());
        let v0 = self.pb.arena_mut().mk_fvar(0, nat);
        let nz = mk_nat_zero(self.pb.arena_mut());
        let lhs = mk_nat_mul(self.pb.arena_mut(), v0, nz);
        let schema = self.pb.arena_mut().mk_eq_typed(nat, lhs, nz);
        let r = self.ref_thm(na.nat_mul_zero_r, schema);
        self.inst_term(r, vec![(0, nat, m)])
    }

    pub fn nat_mul_suc_l(&mut self, na: &NatArithHashes, m: TermId, n: TermId) -> Step {
        let nat = ty_nat(self.pb.arena_mut());
        let v0 = self.pb.arena_mut().mk_fvar(0, nat);
        let v1 = self.pb.arena_mut().mk_fvar(1, nat);
        let s0 = mk_nat_suc(self.pb.arena_mut(), v0);
        let lhs = mk_nat_mul(self.pb.arena_mut(), s0, v1);
        let m01 = mk_nat_mul(self.pb.arena_mut(), v0, v1);
        let rhs = mk_nat_add(self.pb.arena_mut(), v1, m01);
        let schema = self.pb.arena_mut().mk_eq_typed(nat, lhs, rhs);
        let r = self.ref_thm(na.nat_mul_suc_l, schema);
        self.inst_term(r, vec![(0, nat, m), (1, nat, n)])
    }

    pub fn nat_mul_suc_r(&mut self, na: &NatArithHashes, m: TermId, n: TermId) -> Step {
        let nat = ty_nat(self.pb.arena_mut());
        let v0 = self.pb.arena_mut().mk_fvar(0, nat);
        let v1 = self.pb.arena_mut().mk_fvar(1, nat);
        let s1 = mk_nat_suc(self.pb.arena_mut(), v1);
        let lhs = mk_nat_mul(self.pb.arena_mut(), v0, s1);
        let m01 = mk_nat_mul(self.pb.arena_mut(), v0, v1);
        let rhs = mk_nat_add(self.pb.arena_mut(), v0, m01);
        let schema = self.pb.arena_mut().mk_eq_typed(nat, lhs, rhs);
        let r = self.ref_thm(na.nat_mul_suc_r, schema);
        self.inst_term(r, vec![(0, nat, m), (1, nat, n)])
    }

    pub fn nat_mul_one_r(&mut self, na: &NatArithHashes, m: TermId) -> Step {
        let nat = ty_nat(self.pb.arena_mut());
        let v0 = self.pb.arena_mut().mk_fvar(0, nat);
        let nz = mk_nat_zero(self.pb.arena_mut());
        let one = mk_nat_suc(self.pb.arena_mut(), nz);
        let lhs = mk_nat_mul(self.pb.arena_mut(), v0, one);
        let schema = self.pb.arena_mut().mk_eq_typed(nat, lhs, v0);
        let r = self.ref_thm(na.nat_mul_one_r, schema);
        self.inst_term(r, vec![(0, nat, m)])
    }

    pub fn nat_mul_comm(&mut self, na: &NatArithHashes, m: TermId, n: TermId) -> Step {
        let nat = ty_nat(self.pb.arena_mut());
        let v0 = self.pb.arena_mut().mk_fvar(0, nat);
        let v1 = self.pb.arena_mut().mk_fvar(1, nat);
        let lhs = mk_nat_mul(self.pb.arena_mut(), v0, v1);
        let rhs = mk_nat_mul(self.pb.arena_mut(), v1, v0);
        let schema = self.pb.arena_mut().mk_eq_typed(nat, lhs, rhs);
        let r = self.ref_thm(na.nat_mul_comm, schema);
        self.inst_term(r, vec![(0, nat, m), (1, nat, n)])
    }

    pub fn nat_mul_assoc(
        &mut self,
        na: &NatArithHashes,
        a: TermId,
        b_tm: TermId,
        c: TermId,
    ) -> Step {
        let nat = ty_nat(self.pb.arena_mut());
        let v0 = self.pb.arena_mut().mk_fvar(0, nat);
        let v1 = self.pb.arena_mut().mk_fvar(1, nat);
        let v2 = self.pb.arena_mut().mk_fvar(2, nat);
        let m01 = mk_nat_mul(self.pb.arena_mut(), v0, v1);
        let lhs = mk_nat_mul(self.pb.arena_mut(), m01, v2);
        let m12 = mk_nat_mul(self.pb.arena_mut(), v1, v2);
        let rhs = mk_nat_mul(self.pb.arena_mut(), v0, m12);
        let schema = self.pb.arena_mut().mk_eq_typed(nat, lhs, rhs);
        let r = self.ref_thm(na.nat_mul_assoc, schema);
        self.inst_term(r, vec![(0, nat, a), (1, nat, b_tm), (2, nat, c)])
    }

    pub fn nat_mul_distrib_l(
        &mut self,
        na: &NatArithHashes,
        a: TermId,
        b_tm: TermId,
        c: TermId,
    ) -> Step {
        let nat = ty_nat(self.pb.arena_mut());
        let v0 = self.pb.arena_mut().mk_fvar(0, nat);
        let v1 = self.pb.arena_mut().mk_fvar(1, nat);
        let v2 = self.pb.arena_mut().mk_fvar(2, nat);
        let a01 = mk_nat_add(self.pb.arena_mut(), v0, v1);
        let lhs = mk_nat_mul(self.pb.arena_mut(), a01, v2);
        let m02 = mk_nat_mul(self.pb.arena_mut(), v0, v2);
        let m12 = mk_nat_mul(self.pb.arena_mut(), v1, v2);
        let rhs = mk_nat_add(self.pb.arena_mut(), m02, m12);
        let schema = self.pb.arena_mut().mk_eq_typed(nat, lhs, rhs);
        let r = self.ref_thm(na.nat_mul_distrib_l, schema);
        self.inst_term(r, vec![(0, nat, a), (1, nat, b_tm), (2, nat, c)])
    }

    pub fn nat_sub_add_right(
        &mut self,
        na: &NatArithHashes,
        a: TermId,
        b_tm: TermId,
        th_le: Step,
    ) -> Result<Step, CombError> {
        let nat = ty_nat(self.pb.arena_mut());
        let v0 = self.pb.arena_mut().mk_fvar(0, nat);
        let v1 = self.pb.arena_mut().mk_fvar(1, nat);
        let hc = mk_nat_le(self.pb.arena_mut(), v1, v0);
        let sub = mk_nat_sub(self.pb.arena_mut(), v0, v1);
        let sum = mk_nat_add(self.pb.arena_mut(), sub, v1);
        let rc = self.pb.arena_mut().mk_eq_typed(nat, sum, v0);
        let schema = mk_c_imp(self.pb.arena_mut(), hc, rc);
        let r = self.ref_thm(na.nat_sub_add_right, schema);
        let inst = self.inst_term(r, vec![(0, nat, a), (1, nat, b_tm)]);
        self.mp(&na.nl.logic, inst, th_le)
    }

    pub fn nat_sub_add_cancel(
        &mut self,
        na: &NatArithHashes,
        a: TermId,
        d: TermId,
        b_tm: TermId,
        th_eq: Step,
    ) -> Result<Step, CombError> {
        let nat = ty_nat(self.pb.arena_mut());
        let v0 = self.pb.arena_mut().mk_fvar(0, nat);
        let v1 = self.pb.arena_mut().mk_fvar(1, nat);
        let v2 = self.pb.arena_mut().mk_fvar(2, nat);
        let a01 = mk_nat_add(self.pb.arena_mut(), v0, v1);
        let hyp = self.pb.arena_mut().mk_eq_typed(nat, a01, v2);
        let sub = mk_nat_sub(self.pb.arena_mut(), v2, v0);
        let concl = self.pb.arena_mut().mk_eq_typed(nat, sub, v1);
        let schema = mk_c_imp(self.pb.arena_mut(), hyp, concl);
        let r = self.ref_thm(na.nat_sub_add_cancel, schema);
        let inst = self.inst_term(r, vec![(0, nat, a), (1, nat, d), (2, nat, b_tm)]);
        self.mp(&na.nl.logic, inst, th_eq)
    }

    pub fn nat_le_unfold(&mut self, na: &NatArithHashes, a: TermId, b_tm: TermId) -> Step {
        let b = self.pb.arena().ty_bool();
        let nat = ty_nat(self.pb.arena_mut());
        let v0 = self.pb.arena_mut().mk_fvar(0, nat);
        let v1 = self.pb.arena_mut().mk_fvar(1, nat);
        let v2 = self.pb.arena_mut().mk_fvar(2, nat);
        let lhs = mk_nat_le(self.pb.arena_mut(), v0, v1);
        let a02 = mk_nat_add(self.pb.arena_mut(), v0, v2);
        let eq = self.pb.arena_mut().mk_eq_typed(nat, a02, v1);
        let rhs = mk_c_exists(self.pb.arena_mut(), 2, nat, eq);
        let schema = self.pb.arena_mut().mk_eq_typed(b, lhs, rhs);
        let r = self.ref_thm(na.nat_le_unfold, schema);
        self.inst_term(r, vec![(0, nat, a), (1, nat, b_tm)])
    }

    pub fn nat_lt_unfold(&mut self, na: &NatArithHashes, a: TermId, b_tm: TermId) -> Step {
        let b = self.pb.arena().ty_bool();
        let nat = ty_nat(self.pb.arena_mut());
        let v0 = self.pb.arena_mut().mk_fvar(0, nat);
        let v1 = self.pb.arena_mut().mk_fvar(1, nat);
        let lhs = mk_nat_lt(self.pb.arena_mut(), v0, v1);
        let s0 = mk_nat_suc(self.pb.arena_mut(), v0);
        let rhs = mk_nat_le(self.pb.arena_mut(), s0, v1);
        let schema = self.pb.arena_mut().mk_eq_typed(b, lhs, rhs);
        let r = self.ref_thm(na.nat_lt_unfold, schema);
        self.inst_term(r, vec![(0, nat, a), (1, nat, b_tm)])
    }

    pub fn nat_le_refl(&mut self, na: &NatArithHashes, a: TermId) -> Step {
        let nat = ty_nat(self.pb.arena_mut());
        let v0 = self.pb.arena_mut().mk_fvar(0, nat);
        let schema = mk_nat_le(self.pb.arena_mut(), v0, v0);
        let r = self.ref_thm(na.nat_le_refl, schema);
        self.inst_term(r, vec![(0, nat, a)])
    }

    pub fn nat_le_trans(
        &mut self,
        na: &NatArithHashes,
        a: TermId,
        b_tm: TermId,
        c: TermId,
        th_ab: Step,
        th_bc: Step,
    ) -> Result<Step, CombError> {
        let nat = ty_nat(self.pb.arena_mut());
        let v0 = self.pb.arena_mut().mk_fvar(0, nat);
        let v1 = self.pb.arena_mut().mk_fvar(1, nat);
        let v2 = self.pb.arena_mut().mk_fvar(2, nat);
        let h1 = mk_nat_le(self.pb.arena_mut(), v0, v1);
        let h2 = mk_nat_le(self.pb.arena_mut(), v1, v2);
        let c02 = mk_nat_le(self.pb.arena_mut(), v0, v2);
        let i2 = mk_c_imp(self.pb.arena_mut(), h2, c02);
        let schema = mk_c_imp(self.pb.arena_mut(), h1, i2);
        let r = self.ref_thm(na.nat_le_trans, schema);
        let inst = self.inst_term(r, vec![(0, nat, a), (1, nat, b_tm), (2, nat, c)]);
        self.mp_many(&na.nl.logic, inst, &[th_ab, th_bc])
    }

    pub fn nat_le_antisym(
        &mut self,
        na: &NatArithHashes,
        a: TermId,
        b_tm: TermId,
        th_ab: Step,
        th_ba: Step,
    ) -> Result<Step, CombError> {
        let nat = ty_nat(self.pb.arena_mut());
        let v0 = self.pb.arena_mut().mk_fvar(0, nat);
        let v1 = self.pb.arena_mut().mk_fvar(1, nat);
        let h1 = mk_nat_le(self.pb.arena_mut(), v0, v1);
        let h2 = mk_nat_le(self.pb.arena_mut(), v1, v0);
        let eq = self.pb.arena_mut().mk_eq_typed(nat, v0, v1);
        let i2 = mk_c_imp(self.pb.arena_mut(), h2, eq);
        let schema = mk_c_imp(self.pb.arena_mut(), h1, i2);
        let r = self.ref_thm(na.nat_le_antisym, schema);
        let inst = self.inst_term(r, vec![(0, nat, a), (1, nat, b_tm)]);
        self.mp_many(&na.nl.logic, inst, &[th_ab, th_ba])
    }

    pub fn nat_le_zero_iff(&mut self, na: &NatArithHashes, a: TermId) -> Step {
        let b = self.pb.arena().ty_bool();
        let nat = ty_nat(self.pb.arena_mut());
        let v0 = self.pb.arena_mut().mk_fvar(0, nat);
        let nz = mk_nat_zero(self.pb.arena_mut());
        let lhs = mk_nat_le(self.pb.arena_mut(), v0, nz);
        let rhs = self.pb.arena_mut().mk_eq_typed(nat, v0, nz);
        let schema = self.pb.arena_mut().mk_eq_typed(b, lhs, rhs);
        let r = self.ref_thm(na.nat_le_zero_iff, schema);
        self.inst_term(r, vec![(0, nat, a)])
    }

    pub fn nat_le_suc_r(
        &mut self,
        na: &NatArithHashes,
        a: TermId,
        b_tm: TermId,
        th_le: Step,
    ) -> Result<Step, CombError> {
        let nat = ty_nat(self.pb.arena_mut());
        let v0 = self.pb.arena_mut().mk_fvar(0, nat);
        let v1 = self.pb.arena_mut().mk_fvar(1, nat);
        let s1 = mk_nat_suc(self.pb.arena_mut(), v1);
        let h = mk_nat_le(self.pb.arena_mut(), v0, v1);
        let c = mk_nat_le(self.pb.arena_mut(), v0, s1);
        let schema = mk_c_imp(self.pb.arena_mut(), h, c);
        let r = self.ref_thm(na.nat_le_suc_r, schema);
        let inst = self.inst_term(r, vec![(0, nat, a), (1, nat, b_tm)]);
        self.mp(&na.nl.logic, inst, th_le)
    }

    pub fn nat_le_add_r(&mut self, na: &NatArithHashes, a: TermId, b_tm: TermId) -> Step {
        let nat = ty_nat(self.pb.arena_mut());
        let v0 = self.pb.arena_mut().mk_fvar(0, nat);
        let v1 = self.pb.arena_mut().mk_fvar(1, nat);
        let sum = mk_nat_add(self.pb.arena_mut(), v0, v1);
        let schema = mk_nat_le(self.pb.arena_mut(), v0, sum);
        let r = self.ref_thm(na.nat_le_add_r, schema);
        self.inst_term(r, vec![(0, nat, a), (1, nat, b_tm)])
    }

    pub fn nat_le_from_add(
        &mut self,
        na: &NatArithHashes,
        a: TermId,
        b_tm: TermId,
        d: TermId,
        th_eq: Step,
    ) -> Result<Step, CombError> {
        let nat = ty_nat(self.pb.arena_mut());
        let v0 = self.pb.arena_mut().mk_fvar(0, nat);
        let v1 = self.pb.arena_mut().mk_fvar(1, nat);
        let v2 = self.pb.arena_mut().mk_fvar(2, nat);
        let a02 = mk_nat_add(self.pb.arena_mut(), v0, v2);
        let hyp = self.pb.arena_mut().mk_eq_typed(nat, a02, v1);
        let concl = mk_nat_le(self.pb.arena_mut(), v0, v1);
        let schema = mk_c_imp(self.pb.arena_mut(), hyp, concl);
        let r = self.ref_thm(na.nat_le_from_add, schema);
        let inst = self.inst_term(r, vec![(0, nat, a), (1, nat, b_tm), (2, nat, d)]);
        self.mp(&na.nl.logic, inst, th_eq)
    }

    pub fn nat_lt_from_add_suc(
        &mut self,
        na: &NatArithHashes,
        a: TermId,
        b_tm: TermId,
        d: TermId,
        th_eq: Step,
    ) -> Result<Step, CombError> {
        let nat = ty_nat(self.pb.arena_mut());
        let v0 = self.pb.arena_mut().mk_fvar(0, nat);
        let v1 = self.pb.arena_mut().mk_fvar(1, nat);
        let v2 = self.pb.arena_mut().mk_fvar(2, nat);
        let s2 = mk_nat_suc(self.pb.arena_mut(), v2);
        let a0s = mk_nat_add(self.pb.arena_mut(), v0, s2);
        let hyp = self.pb.arena_mut().mk_eq_typed(nat, a0s, v1);
        let concl = mk_nat_lt(self.pb.arena_mut(), v0, v1);
        let schema = mk_c_imp(self.pb.arena_mut(), hyp, concl);
        let r = self.ref_thm(na.nat_lt_from_add_suc, schema);
        let inst = self.inst_term(r, vec![(0, nat, a), (1, nat, b_tm), (2, nat, d)]);
        self.mp(&na.nl.logic, inst, th_eq)
    }

    pub fn nat_lt_irrefl(&mut self, na: &NatArithHashes, a: TermId) -> Step {
        let nat = ty_nat(self.pb.arena_mut());
        let v0 = self.pb.arena_mut().mk_fvar(0, nat);
        let lt = mk_nat_lt(self.pb.arena_mut(), v0, v0);
        let schema = mk_c_not(self.pb.arena_mut(), lt);
        let r = self.ref_thm(na.nat_lt_irrefl, schema);
        self.inst_term(r, vec![(0, nat, a)])
    }

    pub fn nat_le_lt_trans(
        &mut self,
        na: &NatArithHashes,
        a: TermId,
        b_tm: TermId,
        c: TermId,
        th_le: Step,
        th_lt: Step,
    ) -> Result<Step, CombError> {
        let nat = ty_nat(self.pb.arena_mut());
        let v0 = self.pb.arena_mut().mk_fvar(0, nat);
        let v1 = self.pb.arena_mut().mk_fvar(1, nat);
        let v2 = self.pb.arena_mut().mk_fvar(2, nat);
        let h1 = mk_nat_le(self.pb.arena_mut(), v0, v1);
        let h2 = mk_nat_lt(self.pb.arena_mut(), v1, v2);
        let c02 = mk_nat_lt(self.pb.arena_mut(), v0, v2);
        let i2 = mk_c_imp(self.pb.arena_mut(), h2, c02);
        let schema = mk_c_imp(self.pb.arena_mut(), h1, i2);
        let r = self.ref_thm(na.nat_le_lt_trans, schema);
        let inst = self.inst_term(r, vec![(0, nat, a), (1, nat, b_tm), (2, nat, c)]);
        self.mp_many(&na.nl.logic, inst, &[th_le, th_lt])
    }

    pub fn nat_lt_le_trans(
        &mut self,
        na: &NatArithHashes,
        a: TermId,
        b_tm: TermId,
        c: TermId,
        th_lt: Step,
        th_le: Step,
    ) -> Result<Step, CombError> {
        let nat = ty_nat(self.pb.arena_mut());
        let v0 = self.pb.arena_mut().mk_fvar(0, nat);
        let v1 = self.pb.arena_mut().mk_fvar(1, nat);
        let v2 = self.pb.arena_mut().mk_fvar(2, nat);
        let h1 = mk_nat_lt(self.pb.arena_mut(), v0, v1);
        let h2 = mk_nat_le(self.pb.arena_mut(), v1, v2);
        let c02 = mk_nat_lt(self.pb.arena_mut(), v0, v2);
        let i2 = mk_c_imp(self.pb.arena_mut(), h2, c02);
        let schema = mk_c_imp(self.pb.arena_mut(), h1, i2);
        let r = self.ref_thm(na.nat_lt_le_trans, schema);
        let inst = self.inst_term(r, vec![(0, nat, a), (1, nat, b_tm), (2, nat, c)]);
        self.mp_many(&na.nl.logic, inst, &[th_lt, th_le])
    }

    pub fn nat_lt_trans(
        &mut self,
        na: &NatArithHashes,
        a: TermId,
        b_tm: TermId,
        c: TermId,
        th_ab: Step,
        th_bc: Step,
    ) -> Result<Step, CombError> {
        let nat = ty_nat(self.pb.arena_mut());
        let v0 = self.pb.arena_mut().mk_fvar(0, nat);
        let v1 = self.pb.arena_mut().mk_fvar(1, nat);
        let v2 = self.pb.arena_mut().mk_fvar(2, nat);
        let h1 = mk_nat_lt(self.pb.arena_mut(), v0, v1);
        let h2 = mk_nat_lt(self.pb.arena_mut(), v1, v2);
        let c02 = mk_nat_lt(self.pb.arena_mut(), v0, v2);
        let i2 = mk_c_imp(self.pb.arena_mut(), h2, c02);
        let schema = mk_c_imp(self.pb.arena_mut(), h1, i2);
        let r = self.ref_thm(na.nat_lt_trans, schema);
        let inst = self.inst_term(r, vec![(0, nat, a), (1, nat, b_tm), (2, nat, c)]);
        self.mp_many(&na.nl.logic, inst, &[th_ab, th_bc])
    }

    pub fn nat_lt_neq(
        &mut self,
        na: &NatArithHashes,
        a: TermId,
        b_tm: TermId,
        th_lt: Step,
    ) -> Result<Step, CombError> {
        let nat = ty_nat(self.pb.arena_mut());
        let v0 = self.pb.arena_mut().mk_fvar(0, nat);
        let v1 = self.pb.arena_mut().mk_fvar(1, nat);
        let h = mk_nat_lt(self.pb.arena_mut(), v0, v1);
        let eq = self.pb.arena_mut().mk_eq_typed(nat, v0, v1);
        let neq = mk_c_not(self.pb.arena_mut(), eq);
        let schema = mk_c_imp(self.pb.arena_mut(), h, neq);
        let r = self.ref_thm(na.nat_lt_neq, schema);
        let inst = self.inst_term(r, vec![(0, nat, a), (1, nat, b_tm)]);
        self.mp(&na.nl.logic, inst, th_lt)
    }

    pub fn nat_lt_succ_le(&mut self, na: &NatArithHashes, a: TermId, b_tm: TermId) -> Step {
        let b = self.pb.arena().ty_bool();
        let nat = ty_nat(self.pb.arena_mut());
        let v0 = self.pb.arena_mut().mk_fvar(0, nat);
        let v1 = self.pb.arena_mut().mk_fvar(1, nat);
        let s1 = mk_nat_suc(self.pb.arena_mut(), v1);
        let lhs = mk_nat_lt(self.pb.arena_mut(), v0, s1);
        let rhs = mk_nat_le(self.pb.arena_mut(), v0, v1);
        let schema = self.pb.arena_mut().mk_eq_typed(b, lhs, rhs);
        let r = self.ref_thm(na.nat_lt_succ_le, schema);
        self.inst_term(r, vec![(0, nat, a), (1, nat, b_tm)])
    }

    pub fn nat_not_le_iff_lt(&mut self, na: &NatArithHashes, a: TermId, b_tm: TermId) -> Step {
        let b = self.pb.arena().ty_bool();
        let nat = ty_nat(self.pb.arena_mut());
        let v0 = self.pb.arena_mut().mk_fvar(0, nat);
        let v1 = self.pb.arena_mut().mk_fvar(1, nat);
        let le = mk_nat_le(self.pb.arena_mut(), v0, v1);
        let lhs = mk_c_not(self.pb.arena_mut(), le);
        let rhs = mk_nat_lt(self.pb.arena_mut(), v1, v0);
        let schema = self.pb.arena_mut().mk_eq_typed(b, lhs, rhs);
        let r = self.ref_thm(na.nat_not_le_iff_lt, schema);
        self.inst_term(r, vec![(0, nat, a), (1, nat, b_tm)])
    }

    pub fn nat_add_le_add_r(
        &mut self,
        na: &NatArithHashes,
        a: TermId,
        b_tm: TermId,
        c: TermId,
        th_le: Step,
    ) -> Result<Step, CombError> {
        let nat = ty_nat(self.pb.arena_mut());
        let v0 = self.pb.arena_mut().mk_fvar(0, nat);
        let v1 = self.pb.arena_mut().mk_fvar(1, nat);
        let v2 = self.pb.arena_mut().mk_fvar(2, nat);
        let h = mk_nat_le(self.pb.arena_mut(), v0, v1);
        let a02 = mk_nat_add(self.pb.arena_mut(), v0, v2);
        let a12 = mk_nat_add(self.pb.arena_mut(), v1, v2);
        let concl = mk_nat_le(self.pb.arena_mut(), a02, a12);
        let schema = mk_c_imp(self.pb.arena_mut(), h, concl);
        let r = self.ref_thm(na.nat_add_le_add_r, schema);
        let inst = self.inst_term(r, vec![(0, nat, a), (1, nat, b_tm), (2, nat, c)]);
        self.mp(&na.nl.logic, inst, th_le)
    }

    pub fn nat_mul_le_mul_r(
        &mut self,
        na: &NatArithHashes,
        a: TermId,
        b_tm: TermId,
        c: TermId,
        th_le: Step,
    ) -> Result<Step, CombError> {
        let nat = ty_nat(self.pb.arena_mut());
        let v0 = self.pb.arena_mut().mk_fvar(0, nat);
        let v1 = self.pb.arena_mut().mk_fvar(1, nat);
        let v2 = self.pb.arena_mut().mk_fvar(2, nat);
        let h = mk_nat_le(self.pb.arena_mut(), v0, v1);
        let m02 = mk_nat_mul(self.pb.arena_mut(), v0, v2);
        let m12 = mk_nat_mul(self.pb.arena_mut(), v1, v2);
        let concl = mk_nat_le(self.pb.arena_mut(), m02, m12);
        let schema = mk_c_imp(self.pb.arena_mut(), h, concl);
        let r = self.ref_thm(na.nat_mul_le_mul_r, schema);
        let inst = self.inst_term(r, vec![(0, nat, a), (1, nat, b_tm), (2, nat, c)]);
        self.mp(&na.nl.logic, inst, th_le)
    }

    pub fn nat_div_mod_spec(
        &mut self,
        na: &NatArithHashes,
        a: TermId,
        b_tm: TermId,
        th_pos: Step,
    ) -> Result<Step, CombError> {
        let nat = ty_nat(self.pb.arena_mut());
        let v0 = self.pb.arena_mut().mk_fvar(0, nat);
        let v1 = self.pb.arena_mut().mk_fvar(1, nat);
        let nz = mk_nat_zero(self.pb.arena_mut());
        let h_pos = mk_nat_lt(self.pb.arena_mut(), nz, v1);
        let d = mk_nat_div(self.pb.arena_mut(), v0, v1);
        let m = mk_nat_mod(self.pb.arena_mut(), v0, v1);
        let c1 = mk_nat_lt(self.pb.arena_mut(), m, v1);
        let db = mk_nat_mul(self.pb.arena_mut(), d, v1);
        let dbm = mk_nat_add(self.pb.arena_mut(), db, m);
        let c2 = self.pb.arena_mut().mk_eq_typed(nat, v0, dbm);
        let both = mk_c_and(self.pb.arena_mut(), c1, c2);
        let schema = mk_c_imp(self.pb.arena_mut(), h_pos, both);
        let r = self.ref_thm(na.nat_div_mod_spec, schema);
        let inst = self.inst_term(r, vec![(0, nat, a), (1, nat, b_tm)]);
        self.mp(&na.nl.logic, inst, th_pos)
    }

    #[allow(clippy::too_many_arguments)]
    pub fn nat_div_mod_unique(
        &mut self,
        na: &NatArithHashes,
        a: TermId,
        b_tm: TermId,
        q: TermId,
        r_tm: TermId,
        th_pos: Step,
        th_rlt: Step,
        th_eq: Step,
    ) -> Result<Step, CombError> {
        let nat = ty_nat(self.pb.arena_mut());
        let v0 = self.pb.arena_mut().mk_fvar(0, nat);
        let v1 = self.pb.arena_mut().mk_fvar(1, nat);
        let v2 = self.pb.arena_mut().mk_fvar(2, nat);
        let v3 = self.pb.arena_mut().mk_fvar(3, nat);
        let nz = mk_nat_zero(self.pb.arena_mut());
        let h1 = mk_nat_lt(self.pb.arena_mut(), nz, v1);
        let h2 = mk_nat_lt(self.pb.arena_mut(), v3, v1);
        let qb = mk_nat_mul(self.pb.arena_mut(), v2, v1);
        let qbr = mk_nat_add(self.pb.arena_mut(), qb, v3);
        let h3 = self.pb.arena_mut().mk_eq_typed(nat, v0, qbr);
        let d = mk_nat_div(self.pb.arena_mut(), v0, v1);
        let m = mk_nat_mod(self.pb.arena_mut(), v0, v1);
        let c1 = self.pb.arena_mut().mk_eq_typed(nat, d, v2);
        let c2 = self.pb.arena_mut().mk_eq_typed(nat, m, v3);
        let both = mk_c_and(self.pb.arena_mut(), c1, c2);
        let i3 = mk_c_imp(self.pb.arena_mut(), h3, both);
        let i2 = mk_c_imp(self.pb.arena_mut(), h2, i3);
        let schema = mk_c_imp(self.pb.arena_mut(), h1, i2);
        let r = self.ref_thm(na.nat_div_mod_unique, schema);
        let inst = self.inst_term(
            r,
            vec![(0, nat, a), (1, nat, b_tm), (2, nat, q), (3, nat, r_tm)],
        );
        self.mp_many(&na.nl.logic, inst, &[th_pos, th_rlt, th_eq])
    }

    pub fn nat_mod_lt(
        &mut self,
        na: &NatArithHashes,
        a: TermId,
        b_tm: TermId,
        th_pos: Step,
    ) -> Result<Step, CombError> {
        let nat = ty_nat(self.pb.arena_mut());
        let v0 = self.pb.arena_mut().mk_fvar(0, nat);
        let v1 = self.pb.arena_mut().mk_fvar(1, nat);
        let nz = mk_nat_zero(self.pb.arena_mut());
        let h = mk_nat_lt(self.pb.arena_mut(), nz, v1);
        let m = mk_nat_mod(self.pb.arena_mut(), v0, v1);
        let c = mk_nat_lt(self.pb.arena_mut(), m, v1);
        let schema = mk_c_imp(self.pb.arena_mut(), h, c);
        let r = self.ref_thm(na.nat_mod_lt, schema);
        let inst = self.inst_term(r, vec![(0, nat, a), (1, nat, b_tm)]);
        self.mp(&na.nl.logic, inst, th_pos)
    }

    pub fn nat_mod_of_lt(
        &mut self,
        na: &NatArithHashes,
        a: TermId,
        b_tm: TermId,
        th_lt: Step,
    ) -> Result<Step, CombError> {
        let nat = ty_nat(self.pb.arena_mut());
        let v0 = self.pb.arena_mut().mk_fvar(0, nat);
        let v1 = self.pb.arena_mut().mk_fvar(1, nat);
        let h = mk_nat_lt(self.pb.arena_mut(), v0, v1);
        let m = mk_nat_mod(self.pb.arena_mut(), v0, v1);
        let c = self.pb.arena_mut().mk_eq_typed(nat, m, v0);
        let schema = mk_c_imp(self.pb.arena_mut(), h, c);
        let r = self.ref_thm(na.nat_mod_of_lt, schema);
        let inst = self.inst_term(r, vec![(0, nat, a), (1, nat, b_tm)]);
        self.mp(&na.nl.logic, inst, th_lt)
    }

    pub fn nat_div_mul_le(
        &mut self,
        na: &NatArithHashes,
        a: TermId,
        b_tm: TermId,
        th_pos: Step,
    ) -> Result<Step, CombError> {
        let nat = ty_nat(self.pb.arena_mut());
        let v0 = self.pb.arena_mut().mk_fvar(0, nat);
        let v1 = self.pb.arena_mut().mk_fvar(1, nat);
        let nz = mk_nat_zero(self.pb.arena_mut());
        let h = mk_nat_lt(self.pb.arena_mut(), nz, v1);
        let d = mk_nat_div(self.pb.arena_mut(), v0, v1);
        let db = mk_nat_mul(self.pb.arena_mut(), d, v1);
        let c = mk_nat_le(self.pb.arena_mut(), db, v0);
        let schema = mk_c_imp(self.pb.arena_mut(), h, c);
        let r = self.ref_thm(na.nat_div_mul_le, schema);
        let inst = self.inst_term(r, vec![(0, nat, a), (1, nat, b_tm)]);
        self.mp(&na.nl.logic, inst, th_pos)
    }

    #[allow(clippy::too_many_arguments)]
    pub fn nat_mod_mul_compat(
        &mut self,
        na: &NatArithHashes,
        m: TermId,
        x: TermId,
        y: TermId,
        k: TermId,
        th_pos: Step,
        th_eq: Step,
    ) -> Result<Step, CombError> {
        let nat = ty_nat(self.pb.arena_mut());
        let vm = self.pb.arena_mut().mk_fvar(0, nat);
        let vx = self.pb.arena_mut().mk_fvar(1, nat);
        let vy = self.pb.arena_mut().mk_fvar(2, nat);
        let vk = self.pb.arena_mut().mk_fvar(3, nat);
        let nz = mk_nat_zero(self.pb.arena_mut());
        let h_pos = mk_nat_lt(self.pb.arena_mut(), nz, vm);
        let mx = mk_nat_mod(self.pb.arena_mut(), vx, vm);
        let my = mk_nat_mod(self.pb.arena_mut(), vy, vm);
        let h_eq = self.pb.arena_mut().mk_eq_typed(nat, mx, my);
        let xk = mk_nat_mul(self.pb.arena_mut(), vx, vk);
        let yk = mk_nat_mul(self.pb.arena_mut(), vy, vk);
        let mxk = mk_nat_mod(self.pb.arena_mut(), xk, vm);
        let myk = mk_nat_mod(self.pb.arena_mut(), yk, vm);
        let concl = self.pb.arena_mut().mk_eq_typed(nat, mxk, myk);
        let i2 = mk_c_imp(self.pb.arena_mut(), h_eq, concl);
        let schema = mk_c_imp(self.pb.arena_mut(), h_pos, i2);
        let r = self.ref_thm(na.nat_mod_mul_compat, schema);
        let inst = self.inst_term(r, vec![(0, nat, m), (1, nat, x), (2, nat, y), (3, nat, k)]);
        self.mp_many(&na.nl.logic, inst, &[th_pos, th_eq])
    }

    pub fn nat_bit0_unfold(&mut self, na: &NatArithHashes, x: TermId) -> Step {
        let nat = ty_nat(self.pb.arena_mut());
        let v0 = self.pb.arena_mut().mk_fvar(0, nat);
        let lhs = mk_nat_bit0(self.pb.arena_mut(), v0);
        let rhs = mk_nat_add(self.pb.arena_mut(), v0, v0);
        let schema = self.pb.arena_mut().mk_eq_typed(nat, lhs, rhs);
        let r = self.ref_thm(na.nat_bit0_unfold, schema);
        self.inst_term(r, vec![(0, nat, x)])
    }

    pub fn nat_bit1_unfold(&mut self, na: &NatArithHashes, x: TermId) -> Step {
        let nat = ty_nat(self.pb.arena_mut());
        let v0 = self.pb.arena_mut().mk_fvar(0, nat);
        let lhs = mk_nat_bit1(self.pb.arena_mut(), v0);
        let a00 = mk_nat_add(self.pb.arena_mut(), v0, v0);
        let rhs = mk_nat_suc(self.pb.arena_mut(), a00);
        let schema = self.pb.arena_mut().mk_eq_typed(nat, lhs, rhs);
        let r = self.ref_thm(na.nat_bit1_unfold, schema);
        self.inst_term(r, vec![(0, nat, x)])
    }

    pub fn nat_zero_lt_suc(&mut self, pc: &ProofCombinatorHashes, n: TermId) -> Step {
        let nat = ty_nat(self.pb.arena_mut());
        let v0 = self.pb.arena_mut().mk_fvar(0, nat);
        let nz = mk_nat_zero(self.pb.arena_mut());
        let s0 = mk_nat_suc(self.pb.arena_mut(), v0);
        let schema = mk_nat_lt(self.pb.arena_mut(), nz, s0);
        let r = self.ref_thm(pc.nat_zero_lt_suc, schema);
        self.inst_term(r, vec![(0, nat, n)])
    }

    /// Derive `⊢ 0 < c` for any positive `u128` binary numeral `mk_nat_numeral(a, c)`.
    pub fn prove_nat_numeral_pos(
        &mut self,
        pc: &ProofCombinatorHashes,
        c: u128,
    ) -> Result<Step, CombError> {
        if c == 0 {
            return Err(CombError::Rule("prove_nat_numeral_pos requires c > 0"));
        }
        let na = &pc.na;
        let nz = mk_nat_zero(self.pb.arena_mut());
        let lt_c = self.pb.arena_mut().mk_const0(C_NAT_LT);
        if (c & 1) == 1 {
            let half = mk_nat_numeral(self.pb.arena_mut(), c >> 1);
            let hh = mk_nat_add(self.pb.arena_mut(), half, half);
            let z_lt_shh = self.nat_zero_lt_suc(pc, hh);
            let b1_u = self.nat_bit1_unfold(na, half);
            let r_nz = self.refl(nz)?;
            let eq = self.app2_eq(lt_c, r_nz, b1_u)?;
            self.eq_mp_rev(eq, z_lt_shh)
        } else {
            let half_val = c >> 1;
            let half = mk_nat_numeral(self.pb.arena_mut(), half_val);
            let th_half = self.prove_nat_numeral_pos(pc, half_val)?;
            let le_h_hh = self.nat_le_add_r(na, half, half);
            let hh = mk_nat_add(self.pb.arena_mut(), half, half);
            let z_lt_hh = self.nat_lt_le_trans(na, nz, half, hh, th_half, le_h_hh)?;
            let b0_u = self.nat_bit0_unfold(na, half);
            let r_nz = self.refl(nz)?;
            let eq = self.app2_eq(lt_c, r_nz, b0_u)?;
            self.eq_mp_rev(eq, z_lt_hh)
        }
    }

    /// Prove `⊢ mk_nat_numeral(a, n) = suc^n(0)` for small `n` (e.g. `n <= 64`).
    pub fn prove_numeral_eq_unary(
        &mut self,
        na: &NatArithHashes,
        n: u32,
    ) -> Result<Step, CombError> {
        let nz = mk_nat_zero(self.pb.arena_mut());
        if n == 0 {
            return self.refl(nz);
        }
        let half = n / 2;
        let half_num = mk_nat_numeral(self.pb.arena_mut(), u128::from(half));
        let half_eq = self.prove_numeral_eq_unary(na, half)?;
        let (_, _, half_un) = self.pb.arena().dest_eq(half_eq.concl)?;
        let add_c = self.pb.arena_mut().mk_const0(C_NAT_ADD);
        let suc_c = self.pb.arena_mut().mk_const0(C_NAT_SUC);

        // First compute half_un + half_un = unary(2*half)
        let sum_eq = self.prove_unary_add(na, half, half)?;
        let hh_eq = self.app2_eq(add_c, half_eq, half_eq)?;
        let full_even = self.trans(hh_eq, sum_eq)?;
        let _ = half_un;
        if n.is_multiple_of(2) {
            let b0_u = self.nat_bit0_unfold(na, half_num);
            self.trans(b0_u, full_even)
        } else {
            let b1_u = self.nat_bit1_unfold(na, half_num);
            let s_even = self.app_eq(suc_c, full_even)?;
            self.trans(b1_u, s_even)
        }
    }

    fn prove_unary_add(&mut self, na: &NatArithHashes, a: u32, b_val: u32) -> Result<Step, CombError> {
        let mut cur_b = mk_nat_zero(self.pb.arena_mut());
        for _ in 0..b_val {
            cur_b = mk_nat_suc(self.pb.arena_mut(), cur_b);
        }
        if a == 0 {
            return Ok(self.nat_add_zero_l(na, cur_b));
        }
        let mut cur_a_prev = mk_nat_zero(self.pb.arena_mut());
        for _ in 0..(a - 1) {
            cur_a_prev = mk_nat_suc(self.pb.arena_mut(), cur_a_prev);
        }
        let step1 = self.nat_add_suc_l(na, cur_a_prev, cur_b);
        let rec = self.prove_unary_add(na, a - 1, b_val)?;
        let suc_c = self.pb.arena_mut().mk_const0(C_NAT_SUC);
        let step2 = self.app_eq(suc_c, rec)?;
        self.trans(step1, step2)
    }

    pub fn mk_nat_unary(&mut self, n: u32) -> TermId {
        let mut cur = mk_nat_zero(self.pb.arena_mut());
        for _ in 0..n {
            cur = mk_nat_suc(self.pb.arena_mut(), cur);
        }
        cur
    }
}

// ============================================================================
// Equational Rewrite-Chain Builder (`EqChain` / `CalcChain`)
// ============================================================================

pub struct EqChain<'b, 'a> {
    cp: &'b mut CombProof<'a>,
    start: TermId,
    current: TermId,
    acc: Option<Step>,
}

impl<'b, 'a> EqChain<'b, 'a> {
    pub fn current(&self) -> TermId {
        self.current
    }

    pub fn step(mut self, eq: Step) -> Result<Self, CombError> {
        let (_, lhs, rhs) = self.cp.arena().dest_eq(eq.concl)?;
        if lhs != self.current {
            return Err(CombError::Rule("EqChain::step lhs does not match current term"));
        }
        self.acc = Some(match self.acc {
            None => eq,
            Some(prev) => self.cp.trans(prev, eq)?,
        });
        self.current = rhs;
        Ok(self)
    }

    pub fn step_sym(mut self, eq: Step) -> Result<Self, CombError> {
        let s = self.cp.sym(eq)?;
        self = self.step(s)?;
        Ok(self)
    }

    pub fn unfold(mut self, def_step: Step, args: &[TermId]) -> Result<Self, CombError> {
        let eq = self.cp.unfold_const_app(def_step, args)?;
        self = self.step(eq)?;
        Ok(self)
    }

    pub fn beta(mut self, abs_tm: TermId, args: &[TermId]) -> Result<Self, CombError> {
        let eq = self.cp.beta_reduce_n(abs_tm, args)?;
        self = self.step(eq)?;
        Ok(self)
    }

    pub fn eta(
        mut self,
        dom_ty: TypeId,
        cod_ty: TypeId,
        fn_tm: TermId,
    ) -> Result<Self, CombError> {
        let eq = self.cp.eta_reduce(dom_ty, cod_ty, fn_tm)?;
        self = self.step(eq)?;
        Ok(self)
    }

    pub fn rewrite_subterm(
        mut self,
        ctx_abs: TermId,
        sub_eq: Step,
    ) -> Result<Self, CombError> {
        let eq = self.cp.rewrite_ctx(ctx_abs, sub_eq)?;
        self = self.step(eq)?;
        Ok(self)
    }

    pub fn finish(self) -> Result<Step, CombError> {
        match self.acc {
            Some(step) => Ok(step),
            None => self.cp.refl(self.start),
        }
    }
}

// ============================================================================
// Safe Idempotent Admission Helpers & `DefTypeBuilder`
// ============================================================================

fn admit_holb_0x07_idempotent(core: &mut Core, holb: &[u8]) -> Result<Hash, CombError> {
    match core.admit(holb, Relationship::Theorem) {
        Ok(entry) => Ok(entry.thm_hash),
        Err(CoreError::DuplicateEntry(h)) => {
            if let Some(thm) = core.kernel().get_thm(&h) {
                if thm.hyps.is_empty() && (thm.used_axioms.0 & !0x07) == 0 {
                    return Ok(h);
                }
            }
            Err(CombError::Core(CoreError::DuplicateEntry(h)))
        }
        Err(e) => Err(CombError::Core(e)),
    }
}

pub fn admit_factored_thm(
    core: &mut Core,
    setup_sigs: impl Fn(&mut TheoryArena),
    build: impl FnOnce(&mut CombProof<'_>) -> Result<Step, CombError>,
) -> Result<Hash, CombError> {
    let mut a = TheoryArena::new();
    setup_sigs(&mut a);
    let mut cp = CombProof::new(&mut a);
    let _ = build(&mut cp)?;
    let holb = cp.encode_holb()?;
    admit_holb_0x07_idempotent(core, &holb)
}

pub fn admit_def_const_safe(
    core: &mut Core,
    const_id: u32,
    ty_arity: u16,
    setup_sigs: impl Fn(&mut TheoryArena),
    build_rhs: impl Fn(&mut HolArena) -> Result<TermId, CombError>,
) -> Result<Hash, CombError> {
    if core.kernel().arena().has_const(const_id) {
        let mut arena = TheoryArena::new();
        setup_sigs(&mut arena);
        let rhs = build_rhs(&mut arena)?;
        let rhs_ty = arena.type_of_mut(rhs)?;
        let ty_args: Vec<_> = (0..ty_arity).map(|v| arena.ty_var(v)).collect();
        let lhs = arena.mk_const(const_id, ty_args);
        let concl = arena.mk_eq_typed(rhs_ty, lhs, rhs);
        let expected = hash_thm_concl(&arena, concl)?;
        if core.kernel().get_thm(&expected).is_some() {
            return Ok(expected);
        }
    }
    let mut arena = TheoryArena::new();
    setup_sigs(&mut arena);
    let rhs = build_rhs(&mut arena)?;
    let mut pb = ProofBuilder::new(&mut arena.arena);
    pb.def_const(const_id, ty_arity, rhs);
    let holb = pb.encode_holb()?;
    admit_holb_0x07_idempotent(core, &holb)
}

pub fn admit_unfold_safe(
    core: &mut Core,
    const_id: u32,
    ty_arity: u16,
    def_hash: Hash,
    arg_tys_fn: impl Fn(&mut HolArena) -> Vec<TypeId>,
    setup_sigs: impl Fn(&mut TheoryArena),
    build_rhs: impl Fn(&mut HolArena) -> Result<TermId, CombError>,
) -> Result<Hash, CombError> {
    let mut arena = TheoryArena::new();
    setup_sigs(&mut arena);
    let rhs = build_rhs(&mut arena)?;
    let rhs_ty = arena.type_of_mut(rhs)?;
    let ty_args: Vec<_> = (0..ty_arity).map(|v| arena.ty_var(v)).collect();
    let lhs = arena.mk_const(const_id, ty_args);
    let def_concl = arena.mk_eq_typed(rhs_ty, lhs, rhs);
    let arg_tys = arg_tys_fn(&mut arena);
    let vars: Vec<_> = arg_tys
        .iter()
        .enumerate()
        .map(|(i, &ty)| arena.mk_fvar(i as u32, ty))
        .collect();
    let mut cp = CombProof::new(&mut arena);
    let def_step = cp.ref_thm(def_hash, def_concl);
    let _ = cp.unfold_const_app(def_step, &vars)?;
    let holb = cp.encode_holb()?;
    admit_holb_0x07_idempotent(core, &holb)
}

/// Zero-panic witnessed `DefType` + 4 standard pointwise bijection theorems:
/// `abs_rep`, `rep_abs`, `rep_prop`, `rep_inj`.
#[allow(clippy::too_many_arguments)]
pub fn admit_subtype_def_type(
    core: &mut Core,
    l: &LogicHashes,
    ty_id: u32,
    ty_arity: u16,
    abs_id: u32,
    rep_id: u32,
    setup_sigs: impl Fn(&mut TheoryArena),
    build_pred_and_rep_ty: impl Fn(&mut HolArena) -> Result<(TermId, TypeId), CombError>,
    build_witness: impl Fn(&mut CombProof<'_>) -> Result<Step, CombError>,
) -> Result<TypeBijectionHashes, CombError> {
    let register_new = |arena: &mut TheoryArena| -> Result<(), CombError> {
        setup_sigs(arena);
        let (_, rep_ty) = build_pred_and_rep_ty(arena)?;
        arena.type_arities.entry(ty_id).or_insert(ty_arity);
        let ty_args: Vec<_> = (0..ty_arity).map(|v| arena.ty_var(v)).collect();
        let new_ty = arena.ty_app(ty_id, ty_args);
        let abs_ty = arena.ty_fun(rep_ty, new_ty);
        let rep_fn_ty = arena.ty_fun(new_ty, rep_ty);
        arena.consts.entry(abs_id).or_insert(ConstSig {
            ty_arity,
            ty: abs_ty,
        });
        arena.consts.entry(rep_id).or_insert(ConstSig {
            ty_arity,
            ty: rep_fn_ty,
        });
        Ok(())
    };

    let (abs_rep_fn_expected, rep_abs_fn_expected) = {
        let mut a = TheoryArena::new();
        register_new(&mut a)?;
        let (pred, rep_ty) = build_pred_and_rep_ty(&mut a)?;
        let ty_args: Vec<_> = (0..ty_arity).map(|v| a.ty_var(v)).collect();
        let new_ty = a.ty_app(ty_id, ty_args.clone());
        let abs_c = a.mk_const(abs_id, ty_args.clone());
        let rep_c = a.mk_const(rep_id, ty_args);
        let a0 = a.mk_bvar(0, new_ty);
        let ra0 = a.mk_app(rep_c, a0);
        let ara0 = a.mk_app(abs_c, ra0);
        let ar_lhs = a.mk_abs(new_ty, ara0);
        let ar_rhs = a.mk_abs(new_ty, a0);
        let id_ty = a.ty_fun(new_ty, new_ty);
        let ar_concl = a.mk_eq_typed(id_ty, ar_lhs, ar_rhs);

        let r0 = a.mk_bvar(0, rep_ty);
        let pr0 = a.mk_app(pred, r0);
        let abs_r0 = a.mk_app(abs_c, r0);
        let rep_abs_r0 = a.mk_app(rep_c, abs_r0);
        let eq_r0 = a.mk_eq_typed(rep_ty, rep_abs_r0, r0);
        let ra_lhs = a.mk_abs(rep_ty, pr0);
        let ra_rhs = a.mk_abs(rep_ty, eq_r0);
        let ty_b = a.ty_bool();
        let pred_ty = a.ty_fun(rep_ty, ty_b);
        let ra_concl = a.mk_eq_typed(pred_ty, ra_lhs, ra_rhs);
        (hash_thm_concl(&a, ar_concl)?, hash_thm_concl(&a, ra_concl)?)
    };

    let abs_rep_fn = if core.kernel().arena().has_type(ty_id)
        && core.kernel().get_thm(&abs_rep_fn_expected).is_some()
    {
        abs_rep_fn_expected
    } else {
        let mut arena = TheoryArena::new();
        setup_sigs(&mut arena);
        let mut cp = CombProof::new(&mut arena);
        let w = build_witness(&mut cp)?;
        let _ = cp.def_type_raw(ty_id, ty_arity, abs_id, rep_id, w);
        let holb = cp.encode_holb()?;
        admit_holb_0x07_idempotent(core, &holb)?
    };

    let rep_abs_fn = {
        let mut arena = HolArena::new();
        let mut pb = ProofBuilder::new(&mut arena);
        pb.ref_thm(rep_abs_fn_expected);
        let holb = pb.encode_holb()?;
        admit_holb_0x07_idempotent(core, &holb)?
    };

    // 1. abs_rep: ⊢ abs (rep a) = a
    let abs_rep = {
        let mut arena = TheoryArena::new();
        register_new(&mut arena)?;
        let ty_args: Vec<_> = (0..ty_arity).map(|v| arena.ty_var(v)).collect();
        let new_ty = arena.ty_app(ty_id, ty_args.clone());
        let abs_c = arena.mk_const(abs_id, ty_args.clone());
        let rep_c = arena.mk_const(rep_id, ty_args);
        let a0 = arena.mk_bvar(0, new_ty);
        let ra0 = arena.mk_app(rep_c, a0);
        let ara0 = arena.mk_app(abs_c, ra0);
        let ar_lhs = arena.mk_abs(new_ty, ara0);
        let ar_rhs = arena.mk_abs(new_ty, a0);
        let id_ty = arena.ty_fun(new_ty, new_ty);
        let ar_concl = arena.mk_eq_typed(id_ty, ar_lhs, ar_rhs);
        let va = arena.mk_fvar(0, new_ty);

        let mut cp = CombProof::new(&mut arena);
        let fn_eq = cp.ref_thm(abs_rep_fn, ar_concl);
        let ra = cp.refl(va)?;
        let comb = cp.mk_comb(fn_eq, ra)?;
        let b_lhs = cp.beta(ar_lhs, va)?;
        let b_rhs = cp.beta(ar_rhs, va)?;
        let b_lhs_s = cp.sym(b_lhs)?;
        let _ = cp.trans_chain(&[b_lhs_s, comb, b_rhs])?;
        let holb = cp.encode_holb()?;
        admit_holb_0x07_idempotent(core, &holb)?
    };

    // 2. rep_abs: ⊢ pred r = (rep (abs r) = r)
    let rep_abs = {
        let mut arena = TheoryArena::new();
        register_new(&mut arena)?;
        let (pred, rep_ty) = build_pred_and_rep_ty(&mut arena)?;
        let ty_args: Vec<_> = (0..ty_arity).map(|v| arena.ty_var(v)).collect();
        let abs_c = arena.mk_const(abs_id, ty_args.clone());
        let rep_c = arena.mk_const(rep_id, ty_args);
        let r0 = arena.mk_bvar(0, rep_ty);
        let pr0 = arena.mk_app(pred, r0);
        let abs_r0 = arena.mk_app(abs_c, r0);
        let rep_abs_r0 = arena.mk_app(rep_c, abs_r0);
        let eq_r0 = arena.mk_eq_typed(rep_ty, rep_abs_r0, r0);
        let ra_lhs = arena.mk_abs(rep_ty, pr0);
        let ra_rhs = arena.mk_abs(rep_ty, eq_r0);
        let ty_b = arena.ty_bool();
        let pred_ty = arena.ty_fun(rep_ty, ty_b);
        let ra_concl = arena.mk_eq_typed(pred_ty, ra_lhs, ra_rhs);
        let vr = arena.mk_fvar(0, rep_ty);

        let mut cp = CombProof::new(&mut arena);
        let fn_eq = cp.ref_thm(rep_abs_fn, ra_concl);
        let rr = cp.refl(vr)?;
        let comb = cp.mk_comb(fn_eq, rr)?;
        let b_lhs = cp.beta(ra_lhs, vr)?;
        let b_rhs = cp.beta(ra_rhs, vr)?;
        let b_lhs_s = cp.sym(b_lhs)?;
        let _ = cp.trans_chain(&[b_lhs_s, comb, b_rhs])?;
        let holb = cp.encode_holb()?;
        admit_holb_0x07_idempotent(core, &holb)?
    };

    // 3. rep_prop: ⊢ pred (rep a)
    let rep_prop = {
        let mut arena = TheoryArena::new();
        register_new(&mut arena)?;
        let (pred, rep_ty) = build_pred_and_rep_ty(&mut arena)?;
        let ty_args: Vec<_> = (0..ty_arity).map(|v| arena.ty_var(v)).collect();
        let new_ty = arena.ty_app(ty_id, ty_args.clone());
        let abs_c = arena.mk_const(abs_id, ty_args.clone());
        let rep_c = arena.mk_const(rep_id, ty_args);
        let va = arena.mk_fvar(0, new_ty);
        let vr = arena.mk_fvar(0, rep_ty);
        let rep_a = arena.mk_app(rep_c, va);
        let abs_rep_a = arena.mk_app(abs_c, rep_a);
        let abs_rep_concl = arena.mk_eq_typed(new_ty, abs_rep_a, va);

        let p_r = arena.mk_app(pred, vr);
        let abs_r = arena.mk_app(abs_c, vr);
        let rep_abs_r = arena.mk_app(rep_c, abs_r);
        let eq_r = arena.mk_eq_typed(rep_ty, rep_abs_r, vr);
        let ty_b = arena.ty_bool();
        let rep_abs_concl = arena.mk_eq_typed(ty_b, p_r, eq_r);

        let mut cp = CombProof::new(&mut arena);
        let s_ar = cp.ref_thm(abs_rep, abs_rep_concl);
        let s_ra = cp.ref_thm(rep_abs, rep_abs_concl);
        let s_ra_inst = cp.inst_term(s_ra, vec![(0, rep_ty, rep_a)]);
        let eq_rep = cp.app_eq(rep_c, s_ar)?;
        let _ = cp.eq_mp_rev(s_ra_inst, eq_rep)?;
        let holb = cp.encode_holb()?;
        admit_holb_0x07_idempotent(core, &holb)?
    };

    // 4. rep_inj: ⊢ IMP (rep a = rep b) (a = b)
    let rep_inj = {
        let mut arena = TheoryArena::new();
        register_new(&mut arena)?;
        let (_, rep_ty) = build_pred_and_rep_ty(&mut arena)?;
        let ty_args: Vec<_> = (0..ty_arity).map(|v| arena.ty_var(v)).collect();
        let new_ty = arena.ty_app(ty_id, ty_args.clone());
        let abs_c = arena.mk_const(abs_id, ty_args.clone());
        let rep_c = arena.mk_const(rep_id, ty_args);
        let va = arena.mk_fvar(0, new_ty);
        let vb = arena.mk_fvar(1, new_ty);
        let rep_a = arena.mk_app(rep_c, va);
        let rep_b = arena.mk_app(rep_c, vb);
        let abs_rep_a = arena.mk_app(abs_c, rep_a);
        let abs_rep_concl = arena.mk_eq_typed(new_ty, abs_rep_a, va);
        let hyp = arena.mk_eq_typed(rep_ty, rep_a, rep_b);

        let mut cp = CombProof::new(&mut arena);
        let s_ar_a = cp.ref_thm(abs_rep, abs_rep_concl);
        let s_ar_b = cp.inst_term(s_ar_a, vec![(0, new_ty, vb)]);
        let h = cp.assume(hyp);
        let abs_eq = cp.app_eq(abs_c, h)?;
        let a_eq_ar = cp.sym(s_ar_a)?;
        let a_eq_b = cp.trans_chain(&[a_eq_ar, abs_eq, s_ar_b])?;
        let _ = cp.disch(l, hyp, a_eq_b)?;
        let holb = cp.encode_holb()?;
        admit_holb_0x07_idempotent(core, &holb)?
    };

    Ok(TypeBijectionHashes {
        abs_rep_fn,
        rep_abs_fn,
        abs_rep,
        rep_abs,
        rep_prop,
        rep_inj,
    })
}

/// Witnessed product/record `DefType` builder: builds a record over nested `Pair`s,
/// admits constructor + field projections, and proves `proj_i (mk ...) = x_i`,
/// surjectivity `mk (proj_0 r) ... = r`, and constructor injectivity.
#[allow(clippy::too_many_arguments)]
pub fn admit_record_def_type(
    core: &mut Core,
    l: &LogicHashes,
    ty_id: u32,
    abs_id: u32,
    rep_id: u32,
    mk_id: u32,
    proj_ids: &[u32],
    setup_sigs: impl Fn(&mut TheoryArena),
    fields_fn: impl Fn(&mut HolArena) -> Vec<TypeId>,
) -> Result<RecordDefTypeHashes, CombError> {
    if proj_ids.is_empty() {
        return Err(CombError::Rule("record type requires at least one field"));
    }

    let register_rec = |a: &mut TheoryArena| -> Result<(), CombError> {
        setup_sigs(a);
        let fields = fields_fn(a);
        if fields.len() != proj_ids.len() {
            return Err(CombError::Rule("proj_ids length mismatch vs fields"));
        }
        let rep_ty = ty_tuple(a, &fields)?;
        a.type_arities.entry(ty_id).or_insert(0);
        let rec_ty = a.ty_app(ty_id, Vec::new());
        let abs_ty = a.ty_fun(rep_ty, rec_ty);
        let rep_fn_ty = a.ty_fun(rec_ty, rep_ty);
        let mk_ty = ty_fun_many(a, &fields, rec_ty);
        a.consts
            .entry(abs_id)
            .or_insert(ConstSig { ty_arity: 0, ty: abs_ty });
        a.consts
            .entry(rep_id)
            .or_insert(ConstSig { ty_arity: 0, ty: rep_fn_ty });
        a.consts
            .entry(mk_id)
            .or_insert(ConstSig { ty_arity: 0, ty: mk_ty });
        for (&pid, &fty) in proj_ids.iter().zip(fields.iter()) {
            let pty = a.ty_fun(rec_ty, fty);
            a.consts
                .entry(pid)
                .or_insert(ConstSig { ty_arity: 0, ty: pty });
        }
        Ok(())
    };

    let bij = admit_subtype_def_type(
        core,
        l,
        ty_id,
        0,
        abs_id,
        rep_id,
        &setup_sigs,
        |a| {
            let fields = fields_fn(a);
            let rep_ty = ty_tuple(a, &fields)?;
            let ct = mk_c_true(a);
            let pred = a.mk_abs(rep_ty, ct);
            Ok((pred, rep_ty))
        },
        |cp| {
            let fields = fields_fn(cp.arena_mut());
            let rep_ty = ty_tuple(cp.arena_mut(), &fields)?;
            let def_rep = mk_default_val(cp.arena_mut(), rep_ty);
            let ct = mk_c_true(cp.arena_mut());
            let pred = cp.arena_mut().mk_abs(rep_ty, ct);
            let t = cp.truth(l);
            let b = cp.beta(pred, def_rep)?;
            cp.eq_mp_rev(b, t)
        },
    )?;

    let mk_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let fields = fields_fn(a);
        let vars: Vec<(u32, TypeId)> = fields
            .iter()
            .enumerate()
            .map(|(i, &ty)| (i as u32, ty))
            .collect();
        let vals: Vec<TermId> = vars.iter().map(|&(i, ty)| a.mk_fvar(i, ty)).collect();
        let tup = mk_tuple(a, &fields, &vals)?;
        let abs_c = a.mk_const0(abs_id);
        let body = a.mk_app(abs_c, tup);
        Ok(mk_lam_many(a, &vars, body))
    };

    let setup_rec_ignored = |a: &mut TheoryArena| {
        let _ = register_rec(a);
    };

    let mk_def = admit_def_const_safe(core, mk_id, 0, setup_rec_ignored, mk_rhs)?;
    let mk_unfold = admit_unfold_safe(
        core,
        mk_id,
        0,
        mk_def,
        &fields_fn,
        setup_rec_ignored,
        mk_rhs,
    )?;

    let mut proj_defs = Vec::with_capacity(proj_ids.len());
    let mut proj_unfolds = Vec::with_capacity(proj_ids.len());
    let mut proj_mk = Vec::with_capacity(proj_ids.len());

    for (idx, &pid) in proj_ids.iter().enumerate() {
        let proj_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
            let fields = fields_fn(a);
            let rec_ty = a.ty_app(ty_id, Vec::new());
            let vr = a.mk_fvar(0, rec_ty);
            let rep_c = a.mk_const0(rep_id);
            let rr = a.mk_app(rep_c, vr);
            let body = mk_tuple_proj(a, &fields, rr, idx)?;
            Ok(mk_lam(a, 0, rec_ty, body))
        };
        let pdef = admit_def_const_safe(core, pid, 0, setup_rec_ignored, proj_rhs)?;
        let punf = admit_unfold_safe(
            core,
            pid,
            0,
            pdef,
            |a| vec![a.ty_app(ty_id, Vec::new())],
            setup_rec_ignored,
            proj_rhs,
        )?;

        // Prove `proj_i (mk x0 ... x_{k-1}) = x_i`
        let pmk = admit_factored_thm(core, setup_rec_ignored, |cp| {
            let b = cp.arena().ty_bool();
            let fields = fields_fn(cp.arena_mut());
            let rep_ty = ty_tuple(cp.arena_mut(), &fields)?;
            let rec_ty = cp.arena_mut().ty_app(ty_id, Vec::new());
            let vals: Vec<TermId> = fields
                .iter()
                .enumerate()
                .map(|(i, &ty)| cp.arena_mut().mk_fvar(i as u32, ty))
                .collect();
            let mk_c = cp.arena_mut().mk_const0(mk_id);
            let mk_app = mk_app_many(cp.arena_mut(), mk_c, &vals);
            let tup = mk_tuple(cp.arena_mut(), &fields, &vals)?;
            let abs_c = cp.arena_mut().mk_const0(abs_id);
            let rep_c = cp.arena_mut().mk_const0(rep_id);
            let proj_c = cp.arena_mut().mk_const0(pid);

            // Unfold proj_i (mk_app) = tuple_proj(rep (mk_app))
            let punf_s = {
                let vr = cp.arena_mut().mk_fvar(0, rec_ty);
                let lhs = cp.arena_mut().mk_app(proj_c, vr);
                let rr = cp.arena_mut().mk_app(rep_c, vr);
                let rhs = mk_tuple_proj(cp.arena_mut(), &fields, rr, idx)?;
                cp.arena_mut().mk_eq_typed(fields[idx], lhs, rhs)
            };
            let pu = cp.use_lemma(punf, punf_s, vec![], vec![(0, rec_ty, mk_app)])?;

            // rep (mk_app) = rep (abs tup) = tup
            let mk_unf_s = {
                let abs_tup = cp.arena_mut().mk_app(abs_c, tup);
                cp.arena_mut().mk_eq_typed(rec_ty, mk_app, abs_tup)
            };
            let mu = cp.ref_thm(mk_unfold, mk_unf_s);
            let rep_mu = cp.app_eq(rep_c, mu)?;

            let rep_abs_tup = {
                let vr = cp.arena_mut().mk_fvar(0, rep_ty);
                let ct = mk_c_true(cp.arena_mut());
                let pred = cp.arena_mut().mk_abs(rep_ty, ct);
                let pr = cp.arena_mut().mk_app(pred, vr);
                let ar = cp.arena_mut().mk_app(abs_c, vr);
                let rar = cp.arena_mut().mk_app(rep_c, ar);
                let eq_r = cp.arena_mut().mk_eq_typed(rep_ty, rar, vr);
                let schema = cp.arena_mut().mk_eq_typed(b, pr, eq_r);
                let ra = cp.use_lemma(bij.rep_abs, schema, vec![], vec![(0, rep_ty, tup)])?;
                let bt = cp.beta(pred, tup)?;
                let t = cp.truth(l);
                let pt = cp.eq_mp_rev(bt, t)?;
                cp.eq_mp(ra, pt)?
            };
            let rep_eq_tup = cp.trans(rep_mu, rep_abs_tup)?;

            // Lift rep_eq_tup through tuple_proj
            let mut cur_eq = rep_eq_tup;
            for i in 0..idx {
                let rest_ty = ty_tuple(cp.arena_mut(), &fields[(i + 1)..])?;
                let snd_c = cp.arena_mut().mk_const(C_SND, vec![fields[i], rest_ty]);
                let step_snd = cp.app_eq(snd_c, cur_eq)?;
                let rest_tm = mk_tuple(cp.arena_mut(), &fields[(i + 1)..], &vals[(i + 1)..])?;
                let red = cp.snd_pair(l, fields[i], rest_ty, vals[i], rest_tm)?;
                cur_eq = cp.trans(step_snd, red)?;
            }
            if idx + 1 < fields.len() {
                let rest_ty = ty_tuple(cp.arena_mut(), &fields[(idx + 1)..])?;
                let fst_c = cp.arena_mut().mk_const(C_FST, vec![fields[idx], rest_ty]);
                let step_fst = cp.app_eq(fst_c, cur_eq)?;
                let rest_tm = mk_tuple(cp.arena_mut(), &fields[(idx + 1)..], &vals[(idx + 1)..])?;
                let red = cp.fst_pair(l, fields[idx], rest_ty, vals[idx], rest_tm)?;
                cur_eq = cp.trans(step_fst, red)?;
            }
            cp.trans(pu, cur_eq)
        })?;

        proj_defs.push(pdef);
        proj_unfolds.push(punf);
        proj_mk.push(pmk);
    }

    // Surjectivity: `mk (proj_0 r) ... (proj_{k-1} r) = r`
    let surj = admit_factored_thm(core, setup_rec_ignored, |cp| {
        let fields = fields_fn(cp.arena_mut());
        let rec_ty = cp.arena_mut().ty_app(ty_id, Vec::new());
        let vr = cp.arena_mut().mk_fvar(0, rec_ty);
        let abs_c = cp.arena_mut().mk_const0(abs_id);
        let rep_c = cp.arena_mut().mk_const0(rep_id);
        let mk_c = cp.arena_mut().mk_const0(mk_id);
        let rr = cp.arena_mut().mk_app(rep_c, vr);

        let projs: Vec<TermId> = proj_ids
            .iter()
            .map(|&pid| {
                let pc = cp.arena_mut().mk_const0(pid);
                cp.arena_mut().mk_app(pc, vr)
            })
            .collect();
        let proj_unfs: Vec<Step> = proj_ids
            .iter()
            .enumerate()
            .map(|(idx, &pid)| {
                let pc = cp.arena_mut().mk_const0(pid);
                let lhs = cp.arena_mut().mk_app(pc, vr);
                let rhs = mk_tuple_proj(cp.arena_mut(), &fields, rr, idx)?;
                let s = cp.arena_mut().mk_eq_typed(fields[idx], lhs, rhs);
                Ok(cp.ref_thm(proj_unfolds[idx], s))
            })
            .collect::<Result<Vec<_>, CombError>>()?;

        // Unfold mk (proj_0 r) ... = abs (tuple (proj_0 r) ...)
        let mk_unf = {
            let vars: Vec<TermId> = fields
                .iter()
                .enumerate()
                .map(|(i, &ty)| cp.arena_mut().mk_fvar(i as u32, ty))
                .collect();
            let lhs = mk_app_many(cp.arena_mut(), mk_c, &vars);
            let tup = mk_tuple(cp.arena_mut(), &fields, &vars)?;
            let rhs = cp.arena_mut().mk_app(abs_c, tup);
            let s = cp.arena_mut().mk_eq_typed(rec_ty, lhs, rhs);
            let subst: Vec<_> = fields
                .iter()
                .enumerate()
                .map(|(i, &ty)| (i as u32, ty, projs[i]))
                .collect();
            cp.use_lemma(mk_unfold, s, vec![], subst)?
        };

        // Reconstruct tuple of projections = rep r via pair_surj bottom-up
        let last_idx = fields.len() - 1;
        let mut tup_eq = proj_unfs[last_idx];
        let mut cur_ty = fields[last_idx];
        for i in (0..last_idx).rev() {
            let p_c = cp.arena_mut().mk_const(C_PAIR, vec![fields[i], cur_ty]);
            let step1 = cp.app2_eq(p_c, proj_unfs[i], tup_eq)?;
            // Target nested tail inside `rr`:
            let mut tail_tm = rr;
            for j in 0..i {
                let rty = ty_tuple(cp.arena_mut(), &fields[(j + 1)..])?;
                tail_tm = mk_snd(cp.arena_mut(), fields[j], rty, tail_tm);
            }
            let surj_step = cp.pair_surj(l, fields[i], cur_ty, tail_tm)?;
            tup_eq = cp.trans(step1, surj_step)?;
            cur_ty = ty_pair(cp.arena_mut(), fields[i], cur_ty);
        }

        let abs_eq = cp.app_eq(abs_c, tup_eq)?;
        let abs_rep_r = {
            let ara = cp.arena_mut().mk_app(abs_c, rr);
            let s = cp.arena_mut().mk_eq_typed(rec_ty, ara, vr);
            cp.ref_thm(bij.abs_rep, s)
        };
        cp.trans_chain(&[mk_unf, abs_eq, abs_rep_r])
    })?;

    // Constructor injectivity: `mk x0.. = mk y0.. ==> x0 = y0 ∧ ...`
    let inj = admit_factored_thm(core, setup_rec_ignored, |cp| {
        let fields = fields_fn(cp.arena_mut());
        let k = fields.len();
        let rec_ty = cp.arena_mut().ty_app(ty_id, Vec::new());
        let mk_c = cp.arena_mut().mk_const0(mk_id);
        let xs: Vec<TermId> = fields
            .iter()
            .enumerate()
            .map(|(i, &ty)| cp.arena_mut().mk_fvar(i as u32, ty))
            .collect();
        let ys: Vec<TermId> = fields
            .iter()
            .enumerate()
            .map(|(i, &ty)| cp.arena_mut().mk_fvar((k + i) as u32, ty))
            .collect();
        let mk_x = mk_app_many(cp.arena_mut(), mk_c, &xs);
        let mk_y = mk_app_many(cp.arena_mut(), mk_c, &ys);
        let hyp = cp.arena_mut().mk_eq_typed(rec_ty, mk_x, mk_y);
        let a_h = cp.assume(hyp);

        let mut field_eqs = Vec::with_capacity(k);
        for i in 0..k {
            let pc = cp.arena_mut().mk_const0(proj_ids[i]);
            let p_eq = cp.app_eq(pc, a_h)?;
            let pmk_s = {
                let lhs = cp.arena_mut().mk_app(pc, mk_x);
                cp.arena_mut().mk_eq_typed(fields[i], lhs, xs[i])
            };
            let px = cp.ref_thm(proj_mk[i], pmk_s);
            let py_sub: Vec<_> = fields
                .iter()
                .enumerate()
                .map(|(j, &ty)| (j as u32, ty, ys[j]))
                .collect();
            let py = cp.inst_term(px, py_sub);
            let px_s = cp.sym(px)?;
            let eq_i = cp.trans_chain(&[px_s, p_eq, py])?;
            field_eqs.push(eq_i);
        }

        let Some((&last_eq, init_eqs)) = field_eqs.split_last() else {
            return Err(CombError::Rule("empty field_eqs"));
        };
        let mut conj_step = last_eq;
        for &eq_i in init_eqs.iter().rev() {
            conj_step = cp.conj(l, eq_i, conj_step)?;
        }
        cp.disch(l, hyp, conj_step)
    })?;

    Ok(RecordDefTypeHashes {
        bij,
        mk_def,
        mk_unfold,
        proj_defs,
        proj_unfolds,
        proj_mk,
        surj,
        inj,
    })
}

/// Witnessed finite enum `DefType` builder over `Nat` (`n < variant_count`).
/// Proves `rep C_i = unary(i)`, pairwise distinctness `¬(C_i = C_j)`, and
/// exhaustiveness `∀ e. e = C_0 ∨ ... ∨ e = C_{k-1}`.
#[allow(clippy::too_many_arguments)]
pub fn admit_enum_def_type(
    core: &mut Core,
    pc: &ProofCombinatorHashes,
    ty_id: u32,
    is_rep_id: u32,
    abs_id: u32,
    rep_id: u32,
    ctor_ids: &[u32],
    setup_sigs: impl Fn(&mut TheoryArena),
) -> Result<EnumDefTypeHashes, CombError> {
    if ctor_ids.is_empty() {
        return Err(CombError::Rule("enum type requires at least one variant"));
    }
    let k = ctor_ids.len() as u32;
    let na = &pc.na;
    let l = &na.nl.logic;

    let register_enum = |a: &mut TheoryArena| {
        setup_sigs(a);
        let b = a.ty_bool();
        let nat = ty_nat(a);
        a.type_arities.entry(ty_id).or_insert(0);
        let ety = a.ty_app(ty_id, Vec::new());
        let is_ty = a.ty_fun(nat, b);
        let abs_ty = a.ty_fun(nat, ety);
        let rep_ty = a.ty_fun(ety, nat);
        a.consts
            .entry(is_rep_id)
            .or_insert(ConstSig { ty_arity: 0, ty: is_ty });
        a.consts
            .entry(abs_id)
            .or_insert(ConstSig { ty_arity: 0, ty: abs_ty });
        a.consts
            .entry(rep_id)
            .or_insert(ConstSig { ty_arity: 0, ty: rep_ty });
        for &cid in ctor_ids {
            a.consts
                .entry(cid)
                .or_insert(ConstSig { ty_arity: 0, ty: ety });
        }
    };

    let mk_unary = |a: &mut HolArena, n: u32| -> TermId {
        let mut cur = mk_nat_zero(a);
        for _ in 0..n {
            cur = mk_nat_suc(a, cur);
        }
        cur
    };

    let mk_is_rep_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let vn = a.mk_fvar(0, nat);
        let bound = mk_unary(a, k);
        let body = mk_nat_lt(a, vn, bound);
        Ok(mk_lam(a, 0, nat, body))
    };

    let is_rep_def = admit_def_const_safe(core, is_rep_id, 0, register_enum, mk_is_rep_rhs)?;
    let is_rep_unfold = admit_unfold_safe(
        core,
        is_rep_id,
        0,
        is_rep_def,
        |a| vec![ty_nat(a)],
        register_enum,
        mk_is_rep_rhs,
    )?;

    let bij = admit_subtype_def_type(
        core,
        l,
        ty_id,
        0,
        abs_id,
        rep_id,
        register_enum,
        |a| Ok((a.mk_const0(is_rep_id), ty_nat(a))),
        |cp| {
            let b = cp.arena().ty_bool();
            let nat = ty_nat(cp.arena_mut());
            let nz = mk_nat_zero(cp.arena_mut());
            let k_minus_1 = mk_unary(cp.arena_mut(), k - 1);
            let k_tm = mk_nat_suc(cp.arena_mut(), k_minus_1);
            let z_lt_k = cp.nat_zero_lt_suc(pc, k_minus_1);
            let is_c = cp.arena_mut().mk_const0(is_rep_id);
            let v0 = cp.arena_mut().mk_fvar(0, nat);
            let lhs = cp.arena_mut().mk_app(is_c, v0);
            let rhs = mk_nat_lt(cp.arena_mut(), v0, k_tm);
            let u_s = cp.arena_mut().mk_eq_typed(b, lhs, rhs);
            let u = cp.use_lemma(is_rep_unfold, u_s, vec![], vec![(0, nat, nz)])?;
            cp.eq_mp_rev(u, z_lt_k)
        },
    )?;

    let mut ctor_defs = Vec::with_capacity(ctor_ids.len());
    let mut rep_ctors = Vec::with_capacity(ctor_ids.len());

    for (idx, &cid) in ctor_ids.iter().enumerate() {
        let i = idx as u32;
        let mk_ctor_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
            let abs_c = a.mk_const0(abs_id);
            let ui = mk_unary(a, i);
            Ok(a.mk_app(abs_c, ui))
        };
        let cdef = admit_def_const_safe(core, cid, 0, register_enum, mk_ctor_rhs)?;
        // Prove `rep C_i = unary(i)`
        let rctor = admit_factored_thm(core, register_enum, |cp| {
            let b = cp.arena().ty_bool();
            let nat = ty_nat(cp.arena_mut());
            let ety = cp.arena_mut().ty_app(ty_id, Vec::new());
            let ui = cp.mk_nat_unary(i);
            let uk = cp.mk_nat_unary(k);
            let diff = cp.mk_nat_unary(k - 1 - i);
            // Prove i + S(k-1-i) = k -> i < k
            let sum_eq = cp.prove_unary_add(na, i, k - i)?;
            let th_lt = cp.nat_lt_from_add_suc(na, ui, uk, diff, sum_eq)?;

            let is_c = cp.arena_mut().mk_const0(is_rep_id);
            let v0 = cp.arena_mut().mk_fvar(0, nat);
            let u_s = {
                let lhs = cp.arena_mut().mk_app(is_c, v0);
                let rhs = mk_nat_lt(cp.arena_mut(), v0, uk);
                cp.arena_mut().mk_eq_typed(b, lhs, rhs)
            };
            let u = cp.use_lemma(is_rep_unfold, u_s, vec![], vec![(0, nat, ui)])?;
            let is_ui = cp.eq_mp_rev(u, th_lt)?;

            let abs_c = cp.arena_mut().mk_const0(abs_id);
            let rep_c = cp.arena_mut().mk_const0(rep_id);
            let ra_s = {
                let p = cp.arena_mut().mk_app(is_c, v0);
                let a0 = cp.arena_mut().mk_app(abs_c, v0);
                let ra0 = cp.arena_mut().mk_app(rep_c, a0);
                let eq = cp.arena_mut().mk_eq_typed(nat, ra0, v0);
                cp.arena_mut().mk_eq_typed(b, p, eq)
            };
            let ra = cp.use_lemma(bij.rep_abs, ra_s, vec![], vec![(0, nat, ui)])?;
            let rep_abs_ui = cp.eq_mp(ra, is_ui)?;

            let c_tm = cp.arena_mut().mk_const0(cid);
            let abs_ui = cp.arena_mut().mk_app(abs_c, ui);
            let cdef_s = cp.arena_mut().mk_eq_typed(ety, c_tm, abs_ui);
            let c_eq = cp.ref_thm(cdef, cdef_s);
            let rep_c_eq = cp.app_eq(rep_c, c_eq)?;
            cp.trans(rep_c_eq, rep_abs_ui)
        })?;
        ctor_defs.push(cdef);
        rep_ctors.push(rctor);
    }

    // Pairwise distinctness `¬(C_i = C_j)` for `i < j`
    let mut pairwise_neq = Vec::new();
    for i in 0..ctor_ids.len() {
        for j in (i + 1)..ctor_ids.len() {
            let neq_h = admit_factored_thm(core, register_enum, |cp| {
                let nat = ty_nat(cp.arena_mut());
                let ety = cp.arena_mut().ty_app(ty_id, Vec::new());
                let ci = cp.arena_mut().mk_const0(ctor_ids[i]);
                let cj = cp.arena_mut().mk_const0(ctor_ids[j]);
                let rep_c = cp.arena_mut().mk_const0(rep_id);
                let eq_ij = cp.arena_mut().mk_eq_typed(ety, ci, cj);
                let a_eq = cp.assume(eq_ij);
                let rep_eq = cp.app_eq(rep_c, a_eq)?;
                let ui = cp.mk_nat_unary(i as u32);
                let uj = cp.mk_nat_unary(j as u32);
                let ri_s = {
                    let rci = cp.arena_mut().mk_app(rep_c, ci);
                    cp.arena_mut().mk_eq_typed(nat, rci, ui)
                };
                let rj_s = {
                    let rcj = cp.arena_mut().mk_app(rep_c, cj);
                    cp.arena_mut().mk_eq_typed(nat, rcj, uj)
                };
                let ri = cp.ref_thm(rep_ctors[i], ri_s);
                let rj = cp.ref_thm(rep_ctors[j], rj_s);
                let ri_s = cp.sym(ri)?;
                let mut u_eq = cp.trans_chain(&[ri_s, rep_eq, rj])?;
                for _ in 0..i {
                    u_eq = cp.nat_suc_inj(&na.nl, u_eq)?;
                }
                let u_eq_sym = cp.sym(u_eq)?;
                let rem = cp.mk_nat_unary((j - i - 1) as u32);
                let neq_z = cp.nat_suc_neq_zero(&na.nl, rem);
                let f = cp.not_elim(l, neq_z, u_eq_sym)?;
                cp.not_intro(l, eq_ij, f)
            })?;
            pairwise_neq.push((i, j, neq_h));
        }
    }

    // Exhaustiveness: `e = C_0 ∨ ... ∨ e = C_{k-1}`
    let exhaustiveness = admit_factored_thm(core, register_enum, |cp| {
        let b = cp.arena().ty_bool();
        let nat = ty_nat(cp.arena_mut());
        let ety = cp.arena_mut().ty_app(ty_id, Vec::new());
        let ve = cp.arena_mut().mk_fvar(0, ety);
        let is_c = cp.arena_mut().mk_const0(is_rep_id);
        let abs_c = cp.arena_mut().mk_const0(abs_id);
        let rep_c = cp.arena_mut().mk_const0(rep_id);
        let re = cp.arena_mut().mk_app(rep_c, ve);
        let uk = cp.mk_nat_unary(k);

        let rp_s = {
            cp.arena_mut().mk_app(is_c, re)
        };
        let rp = cp.ref_thm(bij.rep_prop, rp_s);
        let v0 = cp.arena_mut().mk_fvar(0, nat);
        let u_s = {
            let lhs = cp.arena_mut().mk_app(is_c, v0);
            let rhs = mk_nat_lt(cp.arena_mut(), v0, uk);
            cp.arena_mut().mk_eq_typed(b, lhs, rhs)
        };
        let u = cp.use_lemma(is_rep_unfold, u_s, vec![], vec![(0, nat, re)])?;
        let re_lt_k = cp.eq_mp(u, rp)?;

        let abs_rep_e = {
            let are = cp.arena_mut().mk_app(abs_c, re);
            let s = cp.arena_mut().mk_eq_typed(ety, are, ve);
            cp.ref_thm(bij.abs_rep, s)
        };

        // Helper: from `re = unary(idx)`, derive `e = C_idx`
        let eq_from_rep = |cp: &mut CombProof<'_>, idx: usize, th_re_eq: Step| -> Result<Step, CombError> {
            let ui = cp.mk_nat_unary(idx as u32);
            let ci = cp.arena_mut().mk_const0(ctor_ids[idx]);
            let abs_ui = cp.arena_mut().mk_app(abs_c, ui);
            let cdef_s = cp.arena_mut().mk_eq_typed(ety, ci, abs_ui);
            let c_eq = cp.ref_thm(ctor_defs[idx], cdef_s);
            let c_eq_s = cp.sym(c_eq)?;
            let abs_re_eq = cp.app_eq(abs_c, th_re_eq)?;
            let ar_s = cp.sym(abs_rep_e)?;
            cp.trans_chain(&[ar_s, abs_re_eq, c_eq_s])
        };

        // Build disjunction suffix `e = C_i ∨ ... ∨ e = C_{k-1}`
        let mk_disj = |a: &mut HolArena, start: usize| -> TermId {
            let last_c = a.mk_const0(ctor_ids[ctor_ids.len() - 1]);
            let mut acc = a.mk_eq_typed(ety, ve, last_c);
            for idx in (start..(ctor_ids.len() - 1)).rev() {
                let ci = a.mk_const0(ctor_ids[idx]);
                let eqi = a.mk_eq_typed(ety, ve, ci);
                acc = mk_c_or(a, eqi, acc);
            }
            acc
        };

        // Recursive elimination on `re < unary(bound)` down from `k` to `0`
        fn elim_lt(
            cp: &mut CombProof<'_>,
            na: &NatArithHashes,
            l: &LogicHashes,
            ctor_ids: &[u32],
            re: TermId,
            bound: usize,
            th_lt: Step,
            eq_from_rep: &dyn Fn(&mut CombProof<'_>, usize, Step) -> Result<Step, CombError>,
            mk_disj: &dyn Fn(&mut HolArena, usize) -> TermId,
        ) -> Result<Step, CombError> {
            let nat = ty_nat(cp.arena_mut());
            let prev = bound - 1;
            let u_prev = cp.mk_nat_unary(prev as u32);
            let lsl = cp.nat_lt_succ_le(na, re, u_prev);
            let le_prev = cp.eq_mp(lsl, th_lt)?;
            if prev == 0 {
                let lz = cp.nat_le_zero_iff(na, re);
                let re_eq_0 = cp.eq_mp(lz, le_prev)?;
                let e_eq_0 = eq_from_rep(cp, 0, re_eq_0)?;
                if ctor_ids.len() == 1 {
                    return Ok(e_eq_0);
                }
                let rest = mk_disj(cp.arena_mut(), 1);
                return cp.or_intro_l(l, e_eq_0, rest);
            }
            // Split `re = prev` vs `¬(re = prev)` (i.e. `re < prev`)
            let eq_prev = cp.arena_mut().mk_eq_typed(nat, re, u_prev);
            let em = cp.excluded_middle(l, eq_prev);
            let case_eq = {
                let a_eq = cp.assume(eq_prev);
                let mut th = eq_from_rep(cp, prev, a_eq)?;
                if prev + 1 < ctor_ids.len() {
                    let rest = mk_disj(cp.arena_mut(), prev + 1);
                    th = cp.or_intro_l(l, th, rest)?;
                }
                for idx in (0..prev).rev() {
                    let ety = cp.arena().dest_eq(a_eq.concl).map(|_| ()).ok();
                    let _ = ety;
                    let ci = cp.arena_mut().mk_const0(ctor_ids[idx]);
                    let e_ty = cp.type_of(ci)?;
                    let ve_l = cp.arena_mut().mk_fvar(0, e_ty);
                    let eq_i = cp.arena_mut().mk_eq_typed(e_ty, ve_l, ci);
                    th = cp.or_intro_r(l, eq_i, th)?;
                }
                cp.disch(l, eq_prev, th)?
            };
            let neq_prev = mk_c_not(cp.arena_mut(), eq_prev);
            let case_lt = {
                let a_neq = cp.assume(neq_prev);
                // From re <= prev and re != prev, show re < prev via excluded middle on prev <= re
                let le_p_re = mk_nat_le(cp.arena_mut(), u_prev, re);
                let em2 = cp.excluded_middle(l, le_p_re);
                let c_anti = {
                    let a_pre = cp.assume(le_p_re);
                    let eq_p = cp.nat_le_antisym(na, re, u_prev, le_prev, a_pre)?;
                    let f = cp.not_elim(l, a_neq, eq_p)?;
                    let goal_lt = mk_nat_lt(cp.arena_mut(), re, u_prev);
                    let lt_f = cp.false_elim(l, f, goal_lt)?;
                    cp.disch(l, le_p_re, lt_f)?
                };
                let nle_p_re = mk_c_not(cp.arena_mut(), le_p_re);
                let c_nle = {
                    let a_nle = cp.assume(nle_p_re);
                    let iff = cp.nat_not_le_iff_lt(na, u_prev, re);
                    let lt_p = cp.eq_mp(iff, a_nle)?;
                    cp.disch(l, nle_p_re, lt_p)?
                };
                let th_lt_prev = cp.or_elim(l, em2, c_anti, c_nle)?;
                let rec_th = elim_lt(
                    cp,
                    na,
                    l,
                    ctor_ids,
                    re,
                    prev,
                    th_lt_prev,
                    eq_from_rep,
                    mk_disj,
                )?;
                cp.disch(l, neq_prev, rec_th)?
            };
            cp.or_elim(l, em, case_eq, case_lt)
        }

        elim_lt(
            cp,
            na,
            l,
            ctor_ids,
            re,
            ctor_ids.len(),
            re_lt_k,
            &eq_from_rep,
            &mk_disj,
        )
    })?;

    Ok(EnumDefTypeHashes {
        is_rep_def,
        is_rep_unfold,
        bij,
        ctor_defs,
        rep_ctors,
        pairwise_neq,
        exhaustiveness,
    })
}

// ============================================================================
// Private Definition RHS Builders (`Sum`, `FixLfp`, `Monotone`)
// ============================================================================

fn mk_is_sum_rep_rhs(a: &mut HolArena) -> Result<TermId, CombError> {
    let b = a.ty_bool();
    let tv0 = a.ty_var(0);
    let tv1 = a.ty_var(1);
    let lr = ty_pair(a, tv0, tv1);
    let rep_ty = ty_sum_rep(a, tv0, tv1);
    let vp = a.mk_fvar(0, rep_ty);
    let tag = mk_fst(a, b, lr, vp);
    let payload = mk_snd(a, b, lr, vp);
    let pl = mk_fst(a, tv0, tv1, payload);
    let pr = mk_snd(a, tv0, tv1, payload);
    let ct = mk_c_true(a);
    let cf = mk_c_false(a);
    let d0 = mk_default_val(a, tv0);
    let d1 = mk_default_val(a, tv1);
    let h_l = a.mk_eq_typed(b, tag, ct);
    let c_l = a.mk_eq_typed(tv1, pr, d1);
    let i_l = mk_c_imp(a, h_l, c_l);
    let h_r = a.mk_eq_typed(b, tag, cf);
    let c_r = a.mk_eq_typed(tv0, pl, d0);
    let i_r = mk_c_imp(a, h_r, c_r);
    let body = mk_c_and(a, i_l, i_r);
    Ok(mk_lam(a, 0, rep_ty, body))
}

fn mk_inl_rhs(a: &mut HolArena) -> Result<TermId, CombError> {
    let b = a.ty_bool();
    let tv0 = a.ty_var(0);
    let tv1 = a.ty_var(1);
    let lr = ty_pair(a, tv0, tv1);
    let vx = a.mk_fvar(0, tv0);
    let ct = mk_c_true(a);
    let d1 = mk_default_val(a, tv1);
    let pay = mk_pair(a, tv0, tv1, vx, d1);
    let rep = mk_pair(a, b, lr, ct, pay);
    let abs_c = a.mk_const(C_ABS_SUM, vec![tv0, tv1]);
    let body = a.mk_app(abs_c, rep);
    Ok(mk_lam(a, 0, tv0, body))
}

fn mk_inr_rhs(a: &mut HolArena) -> Result<TermId, CombError> {
    let b = a.ty_bool();
    let tv0 = a.ty_var(0);
    let tv1 = a.ty_var(1);
    let lr = ty_pair(a, tv0, tv1);
    let vy = a.mk_fvar(0, tv1);
    let cf = mk_c_false(a);
    let d0 = mk_default_val(a, tv0);
    let pay = mk_pair(a, tv0, tv1, d0, vy);
    let rep = mk_pair(a, b, lr, cf, pay);
    let abs_c = a.mk_const(C_ABS_SUM, vec![tv0, tv1]);
    let body = a.mk_app(abs_c, rep);
    Ok(mk_lam(a, 0, tv1, body))
}

fn mk_sum_case_rhs(a: &mut HolArena) -> Result<TermId, CombError> {
    let b = a.ty_bool();
    let tv0 = a.ty_var(0);
    let tv1 = a.ty_var(1);
    let tv2 = a.ty_var(2);
    let lr = ty_pair(a, tv0, tv1);
    let s01 = ty_sum(a, tv0, tv1);
    let fl_ty = a.ty_fun(tv0, tv2);
    let fr_ty = a.ty_fun(tv1, tv2);
    let vs = a.mk_fvar(0, s01);
    let vfl = a.mk_fvar(1, fl_ty);
    let vfr = a.mk_fvar(2, fr_ty);
    let rep_c = a.mk_const(C_REP_SUM, vec![tv0, tv1]);
    let rs = a.mk_app(rep_c, vs);
    let tag = mk_fst(a, b, lr, rs);
    let pay = mk_snd(a, b, lr, rs);
    let pl = mk_fst(a, tv0, tv1, pay);
    let pr = mk_snd(a, tv0, tv1, pay);
    let fl_pl = a.mk_app(vfl, pl);
    let fr_pr = a.mk_app(vfr, pr);
    let body = mk_c_cond(a, tv2, tag, fl_pl, fr_pr);
    Ok(mk_lam_many(a, &[(0, s01), (1, fl_ty), (2, fr_ty)], body))
}

fn mk_monotone_rhs(a: &mut HolArena) -> Result<TermId, CombError> {
    let b = a.ty_bool();
    let tv0 = a.ty_var(0);
    let p0 = a.ty_fun(tv0, b);
    let op_ty = a.ty_fun(p0, p0);
    let vf = a.mk_fvar(0, op_ty);
    let vp = a.mk_fvar(1, p0);
    let vq = a.mk_fvar(2, p0);
    let vx = a.mk_fvar(3, tv0);
    let px = a.mk_app(vp, vx);
    let qx = a.mk_app(vq, vx);
    let p_imp_q = mk_c_imp(a, px, qx);
    let sub_pq = mk_c_forall(a, 3, tv0, p_imp_q);
    let fp = a.mk_app(vf, vp);
    let fq = a.mk_app(vf, vq);
    let fpx = a.mk_app(fp, vx);
    let fqx = a.mk_app(fq, vx);
    let fp_imp_fq = mk_c_imp(a, fpx, fqx);
    let sub_fp_fq = mk_c_forall(a, 3, tv0, fp_imp_fq);
    let imp = mk_c_imp(a, sub_pq, sub_fp_fq);
    let all_q = mk_c_forall(a, 2, p0, imp);
    let all_pq = mk_c_forall(a, 1, p0, all_q);
    Ok(mk_lam(a, 0, op_ty, all_pq))
}

fn mk_fix_lfp_rhs(a: &mut HolArena) -> Result<TermId, CombError> {
    let b = a.ty_bool();
    let tv0 = a.ty_var(0);
    let p0 = a.ty_fun(tv0, b);
    let op_ty = a.ty_fun(p0, p0);
    let vf = a.mk_fvar(0, op_ty);
    let vx = a.mk_fvar(1, tv0);
    let vp = a.mk_fvar(2, p0);
    let vy = a.mk_fvar(3, tv0);
    let fp = a.mk_app(vf, vp);
    let fpy = a.mk_app(fp, vy);
    let py = a.mk_app(vp, vy);
    let closed_body = mk_c_imp(a, fpy, py);
    let closed = mk_c_forall(a, 3, tv0, closed_body);
    let px = a.mk_app(vp, vx);
    let imp = mk_c_imp(a, closed, px);
    let all_p = mk_c_forall(a, 2, p0, imp);
    Ok(mk_lam_many(a, &[(0, op_ty), (1, tv0)], all_p))
}

// ============================================================================
// Admitting `ProofCombinatorHashes` (`0x07` Only)
// ============================================================================

pub fn admit_proof_combinators(core: &mut Core) -> Result<ProofCombinatorHashes, CombError> {
    let na = admit_nat_arith(core)?;
    let l = na.nl.logic;

    // 1. Extra Option theorems: `opt_some_inj`, `opt_some_neq_none`
    let opt_some_inj = admit_factored_thm(core, register_proof_combinator_sigs, |cp| {
        let tv0 = cp.arena_mut().ty_var(0);
        let o0 = ty_option(cp.arena_mut(), tv0);
        let vx = cp.arena_mut().mk_fvar(0, tv0);
        let vy = cp.arena_mut().mk_fvar(1, tv0);
        let sx = mk_some(cp.arena_mut(), tv0, vx);
        let sy = mk_some(cp.arena_mut(), tv0, vy);
        let hyp = cp.arena_mut().mk_eq_typed(o0, sx, sy);
        let a_h = cp.assume(hyp);
        let vz = cp.arena_mut().mk_fvar(2, tv0);
        let id_fn = mk_lam(cp.arena_mut(), 2, tv0, vz);
        let oc_c = cp.arena_mut().mk_const(C_OPT_CASE, vec![tv0, tv0]);
        let r_x = cp.refl(vx)?;
        let r_id = cp.refl(id_fn)?;
        let oc_eq = cp.app_many_eq(oc_c, &[a_h, r_x, r_id])?;

        let ocs_s = {
            let f0 = cp.arena_mut().ty_fun(tv0, tv0);
            let zx = cp.arena_mut().mk_fvar(0, tv0);
            let zn = cp.arena_mut().mk_fvar(1, tv0);
            let zs = cp.arena_mut().mk_fvar(2, f0);
            let zsx = mk_some(cp.arena_mut(), tv0, zx);
            let lhs = mk_opt_case(cp.arena_mut(), tv0, tv0, zsx, zn, zs);
            let rhs = cp.arena_mut().mk_app(zs, zx);
            cp.arena_mut().mk_eq_typed(tv0, lhs, rhs)
        };
        let f0 = cp.arena_mut().ty_fun(tv0, tv0);
        let ocs_x = cp.use_lemma(
            na.opt_case_some,
            ocs_s,
            vec![(0, tv0), (1, tv0)],
            vec![(0, tv0, vx), (1, tv0, vx), (2, f0, id_fn)],
        )?;
        let ocs_y = cp.use_lemma(
            na.opt_case_some,
            ocs_s,
            vec![(0, tv0), (1, tv0)],
            vec![(0, tv0, vy), (1, tv0, vx), (2, f0, id_fn)],
        )?;
        let bx = cp.beta(id_fn, vx)?;
        let by = cp.beta(id_fn, vy)?;
        let lx = cp.trans(ocs_x, bx)?;
        let ly = cp.trans(ocs_y, by)?;
        let lx_s = cp.sym(lx)?;
        let eq_xy = cp.trans_chain(&[lx_s, oc_eq, ly])?;
        cp.disch(&l, hyp, eq_xy)
    })?;

    let opt_some_neq_none = admit_factored_thm(core, register_proof_combinator_sigs, |cp| {
        let b = cp.arena().ty_bool();
        let tv0 = cp.arena_mut().ty_var(0);
        let o0 = ty_option(cp.arena_mut(), tv0);
        let vx = cp.arena_mut().mk_fvar(0, tv0);
        let sx = mk_some(cp.arena_mut(), tv0, vx);
        let none0 = mk_none(cp.arena_mut(), tv0);
        let hyp = cp.arena_mut().mk_eq_typed(o0, sx, none0);
        let a_h = cp.assume(hyp);
        let ct = mk_c_true(cp.arena_mut());
        let cf = mk_c_false(cp.arena_mut());
        let const_t = cp.arena_mut().mk_abs(tv0, ct);
        let oc_c = cp.arena_mut().mk_const(C_OPT_CASE, vec![tv0, b]);
        let r_f = cp.refl(cf)?;
        let r_ct = cp.refl(const_t)?;
        let oc_eq = cp.app_many_eq(oc_c, &[a_h, r_f, r_ct])?;

        let ocs_s = {
            let tv1 = cp.arena_mut().ty_var(1);
            let f0 = cp.arena_mut().ty_fun(tv0, tv1);
            let zx = cp.arena_mut().mk_fvar(0, tv0);
            let zn = cp.arena_mut().mk_fvar(1, tv1);
            let zs = cp.arena_mut().mk_fvar(2, f0);
            let zsx = mk_some(cp.arena_mut(), tv0, zx);
            let lhs = mk_opt_case(cp.arena_mut(), tv0, tv1, zsx, zn, zs);
            let rhs = cp.arena_mut().mk_app(zs, zx);
            cp.arena_mut().mk_eq_typed(tv1, lhs, rhs)
        };
        let f_b = cp.arena_mut().ty_fun(tv0, b);
        let ocs = cp.use_lemma(
            na.opt_case_some,
            ocs_s,
            vec![(0, tv0), (1, b)],
            vec![(0, tv0, vx), (1, b, cf), (2, f_b, const_t)],
        )?;
        let b_ct = cp.beta(const_t, vx)?;
        let lhs_t = cp.trans(ocs, b_ct)?;

        let ocn_s = {
            let tv1 = cp.arena_mut().ty_var(1);
            let f0 = cp.arena_mut().ty_fun(tv0, tv1);
            let zn = cp.arena_mut().mk_fvar(0, tv1);
            let zs = cp.arena_mut().mk_fvar(1, f0);
            let lhs = mk_opt_case(cp.arena_mut(), tv0, tv1, none0, zn, zs);
            cp.arena_mut().mk_eq_typed(tv1, lhs, zn)
        };
        let ocn = cp.use_lemma(
            na.opt_case_none,
            ocn_s,
            vec![(0, tv0), (1, b)],
            vec![(0, b, cf), (1, f_b, const_t)],
        )?;
        let lhs_t_s = cp.sym(lhs_t)?;
        let t_eq_f = cp.trans_chain(&[lhs_t_s, oc_eq, ocn])?;
        let tr = cp.truth(&l);
        let th_f = cp.eq_mp(t_eq_f, tr)?;
        cp.not_intro(&l, hyp, th_f)
    })?;

    // 2. Polymorphic Tagged Sum `Sum<α, β>`
    let is_sum_rep_def = admit_def_const_safe(
        core,
        C_IS_SUM_REP,
        2,
        register_proof_combinator_sigs,
        mk_is_sum_rep_rhs,
    )?;
    let is_sum_rep_unfold = admit_unfold_safe(
        core,
        C_IS_SUM_REP,
        2,
        is_sum_rep_def,
        |a| {
            let tv0 = a.ty_var(0);
            let tv1 = a.ty_var(1);
            vec![ty_sum_rep(a, tv0, tv1)]
        },
        register_proof_combinator_sigs,
        mk_is_sum_rep_rhs,
    )?;

    let sum_bij = admit_subtype_def_type(
        core,
        &l,
        TY_SUM,
        2,
        C_ABS_SUM,
        C_REP_SUM,
        register_proof_combinator_sigs,
        |a| {
            let tv0 = a.ty_var(0);
            let tv1 = a.ty_var(1);
            let pred = a.mk_const(C_IS_SUM_REP, vec![tv0, tv1]);
            let rty = ty_sum_rep(a, tv0, tv1);
            Ok((pred, rty))
        },
        |cp| {
            let b = cp.arena().ty_bool();
            let tv0 = cp.arena_mut().ty_var(0);
            let tv1 = cp.arena_mut().ty_var(1);
            let lr = ty_pair(cp.arena_mut(), tv0, tv1);
            let rep_ty = ty_sum_rep(cp.arena_mut(), tv0, tv1);
            let ct = mk_c_true(cp.arena_mut());
            let cf = mk_c_false(cp.arena_mut());
            let d0 = mk_default_val(cp.arena_mut(), tv0);
            let d1 = mk_default_val(cp.arena_mut(), tv1);
            let pay = mk_pair(cp.arena_mut(), tv0, tv1, d0, d1);
            let w = mk_pair(cp.arena_mut(), b, lr, ct, pay);

            let vp = cp.arena_mut().mk_fvar(0, rep_ty);
            let is_c = cp.arena_mut().mk_const(C_IS_SUM_REP, vec![tv0, tv1]);
            let lhs = cp.arena_mut().mk_app(is_c, vp);
            let tag = mk_fst(cp.arena_mut(), b, lr, vp);
            let p2 = mk_snd(cp.arena_mut(), b, lr, vp);
            let pl = mk_fst(cp.arena_mut(), tv0, tv1, p2);
            let pr = mk_snd(cp.arena_mut(), tv0, tv1, p2);
            let tag_t = cp.arena_mut().mk_eq_typed(b, tag, ct);
            let pr_d1 = cp.arena_mut().mk_eq_typed(tv1, pr, d1);
            let i_l = mk_c_imp(cp.arena_mut(), tag_t, pr_d1);
            let tag_f = cp.arena_mut().mk_eq_typed(b, tag, cf);
            let pl_d0 = cp.arena_mut().mk_eq_typed(tv0, pl, d0);
            let i_r = mk_c_imp(cp.arena_mut(), tag_f, pl_d0);
            let rhs = mk_c_and(cp.arena_mut(), i_l, i_r);
            let u_s = cp.arena_mut().mk_eq_typed(b, lhs, rhs);
            let u = cp.use_lemma(is_sum_rep_unfold, u_s, vec![], vec![(0, rep_ty, w)])?;

            let snd_w = cp.snd_pair(&l, b, lr, ct, pay)?;
            let fst_c = cp.arena_mut().mk_const(C_FST, vec![tv0, tv1]);
            let snd_c = cp.arena_mut().mk_const(C_SND, vec![tv0, tv1]);
            let pr_w = {
                let s1 = cp.app_eq(snd_c, snd_w)?;
                let s2 = cp.snd_pair(&l, tv0, tv1, d0, d1)?;
                cp.trans(s1, s2)?
            };
            let pl_w = {
                let s1 = cp.app_eq(fst_c, snd_w)?;
                let s2 = cp.fst_pair(&l, tv0, tv1, d0, d1)?;
                cp.trans(s1, s2)?
            };
            let tag_w = mk_fst(cp.arena_mut(), b, lr, w);
            let hl_w = cp.arena_mut().mk_eq_typed(b, tag_w, ct);
            let hr_w = cp.arena_mut().mk_eq_typed(b, tag_w, cf);
            let th_l = cp.disch(&l, hl_w, pr_w)?;
            let th_r = cp.disch(&l, hr_w, pl_w)?;
            let both = cp.conj(&l, th_l, th_r)?;
            cp.eq_mp_rev(u, both)
        },
    )?;

    let inl_def = admit_def_const_safe(core, C_INL, 2, register_proof_combinator_sigs, mk_inl_rhs)?;
    let inl_unfold = admit_unfold_safe(
        core,
        C_INL,
        2,
        inl_def,
        |a| vec![a.ty_var(0)],
        register_proof_combinator_sigs,
        mk_inl_rhs,
    )?;
    let inr_def = admit_def_const_safe(core, C_INR, 2, register_proof_combinator_sigs, mk_inr_rhs)?;
    let inr_unfold = admit_unfold_safe(
        core,
        C_INR,
        2,
        inr_def,
        |a| vec![a.ty_var(1)],
        register_proof_combinator_sigs,
        mk_inr_rhs,
    )?;
    let sum_case_def = admit_def_const_safe(
        core,
        C_SUM_CASE,
        3,
        register_proof_combinator_sigs,
        mk_sum_case_rhs,
    )?;
    let sum_case_unfold = admit_unfold_safe(
        core,
        C_SUM_CASE,
        3,
        sum_case_def,
        |a| {
            let tv0 = a.ty_var(0);
            let tv1 = a.ty_var(1);
            let tv2 = a.ty_var(2);
            let s01 = ty_sum(a, tv0, tv1);
            let fl = a.ty_fun(tv0, tv2);
            let fr = a.ty_fun(tv1, tv2);
            vec![s01, fl, fr]
        },
        register_proof_combinator_sigs,
        mk_sum_case_rhs,
    )?;

    // Helper: prove `sum_case (inl x) fl fr = fl x`
    let sum_case_inl = admit_factored_thm(core, register_proof_combinator_sigs, |cp| {
        let b = cp.arena().ty_bool();
        let tv0 = cp.arena_mut().ty_var(0);
        let tv1 = cp.arena_mut().ty_var(1);
        let tv2 = cp.arena_mut().ty_var(2);
        let lr = ty_pair(cp.arena_mut(), tv0, tv1);
        let rep_ty = ty_sum_rep(cp.arena_mut(), tv0, tv1);
        let s01 = ty_sum(cp.arena_mut(), tv0, tv1);
        let fl_ty = cp.arena_mut().ty_fun(tv0, tv2);
        let fr_ty = cp.arena_mut().ty_fun(tv1, tv2);
        let vx = cp.arena_mut().mk_fvar(0, tv0);
        let vfl = cp.arena_mut().mk_fvar(1, fl_ty);
        let vfr = cp.arena_mut().mk_fvar(2, fr_ty);
        let ct = mk_c_true(cp.arena_mut());
        let cf = mk_c_false(cp.arena_mut());
        let d0 = mk_default_val(cp.arena_mut(), tv0);
        let d1 = mk_default_val(cp.arena_mut(), tv1);
        let pay = mk_pair(cp.arena_mut(), tv0, tv1, vx, d1);
        let w = mk_pair(cp.arena_mut(), b, lr, ct, pay);
        let inl_x = mk_inl(cp.arena_mut(), tv0, tv1, vx);
        let abs_c = cp.arena_mut().mk_const(C_ABS_SUM, vec![tv0, tv1]);
        let rep_c = cp.arena_mut().mk_const(C_REP_SUM, vec![tv0, tv1]);

        // Unfold sum_case (inl x) fl fr
        let sc_unf = {
            let vs = cp.arena_mut().mk_fvar(0, s01);
            let rs = cp.arena_mut().mk_app(rep_c, vs);
            let tag = mk_fst(cp.arena_mut(), b, lr, rs);
            let p2 = mk_snd(cp.arena_mut(), b, lr, rs);
            let pl = mk_fst(cp.arena_mut(), tv0, tv1, p2);
            let pr = mk_snd(cp.arena_mut(), tv0, tv1, p2);
            let fl_pl = cp.arena_mut().mk_app(vfl, pl);
            let fr_pr = cp.arena_mut().mk_app(vfr, pr);
            let rhs = mk_c_cond(cp.arena_mut(), tv2, tag, fl_pl, fr_pr);
            let lhs = mk_sum_case(cp.arena_mut(), tv0, tv1, tv2, vs, vfl, vfr);
            let s = cp.arena_mut().mk_eq_typed(tv2, lhs, rhs);
            cp.use_lemma(
                sum_case_unfold,
                s,
                vec![],
                vec![(0, s01, inl_x), (1, fl_ty, vfl), (2, fr_ty, vfr)],
            )?
        };

        // Prove `rep (inl x) = w`
        let rep_inl = {
            let abs_w = cp.arena_mut().mk_app(abs_c, w);
            let iu_s = cp.arena_mut().mk_eq_typed(s01, inl_x, abs_w);
            let iu = cp.ref_thm(inl_unfold, iu_s);
            let t1 = cp.app_eq(rep_c, iu)?;

            // is_sum_rep w
            let vp = cp.arena_mut().mk_fvar(0, rep_ty);
            let is_c = cp.arena_mut().mk_const(C_IS_SUM_REP, vec![tv0, tv1]);
            let u_s = {
                let lhs = cp.arena_mut().mk_app(is_c, vp);
                let tag = mk_fst(cp.arena_mut(), b, lr, vp);
                let p2 = mk_snd(cp.arena_mut(), b, lr, vp);
                let pl = mk_fst(cp.arena_mut(), tv0, tv1, p2);
                let pr = mk_snd(cp.arena_mut(), tv0, tv1, p2);
                let tag_t = cp.arena_mut().mk_eq_typed(b, tag, ct);
                let pr_d1 = cp.arena_mut().mk_eq_typed(tv1, pr, d1);
                let il = mk_c_imp(cp.arena_mut(), tag_t, pr_d1);
                let tag_f = cp.arena_mut().mk_eq_typed(b, tag, cf);
                let pl_d0 = cp.arena_mut().mk_eq_typed(tv0, pl, d0);
                let ir = mk_c_imp(cp.arena_mut(), tag_f, pl_d0);
                let rhs = mk_c_and(cp.arena_mut(), il, ir);
                cp.arena_mut().mk_eq_typed(b, lhs, rhs)
            };
            let u = cp.use_lemma(is_sum_rep_unfold, u_s, vec![], vec![(0, rep_ty, w)])?;
            let snd_w = cp.snd_pair(&l, b, lr, ct, pay)?;
            let snd_c = cp.arena_mut().mk_const(C_SND, vec![tv0, tv1]);
            let pr_w = {
                let a = cp.app_eq(snd_c, snd_w)?;
                let b_s = cp.snd_pair(&l, tv0, tv1, vx, d1)?;
                cp.trans(a, b_s)?
            };
            let tag_w = mk_fst(cp.arena_mut(), b, lr, w);
            let hl_w = cp.arena_mut().mk_eq_typed(b, tag_w, ct);
            let hr_w = cp.arena_mut().mk_eq_typed(b, tag_w, cf);
            let th_l = cp.disch(&l, hl_w, pr_w)?;
            // hr_w: fst w = FALSE => TRUE = FALSE => FALSE => pl w = d0
            let th_r = {
                let a_hr = cp.assume(hr_w);
                let fst_w = cp.fst_pair(&l, b, lr, ct, pay)?;
                let fst_w_s = cp.sym(fst_w)?;
                let t_eq_f = cp.trans(fst_w_s, a_hr)?;
                let tr = cp.truth(&l);
                let th_f = cp.eq_mp(t_eq_f, tr)?;
                let p2_w = mk_snd(cp.arena_mut(), b, lr, w);
                let pl_w_tm = mk_fst(cp.arena_mut(), tv0, tv1, p2_w);
                let goal_r = cp.arena_mut().mk_eq_typed(tv0, pl_w_tm, d0);
                let g = cp.false_elim(&l, th_f, goal_r)?;
                cp.disch(&l, hr_w, g)?
            };
            let both = cp.conj(&l, th_l, th_r)?;
            let is_w = cp.eq_mp_rev(u, both)?;
            let ra_s = {
                let lhs = cp.arena_mut().mk_app(is_c, vp);
                let aw = cp.arena_mut().mk_app(abs_c, vp);
                let raw = cp.arena_mut().mk_app(rep_c, aw);
                let rhs = cp.arena_mut().mk_eq_typed(rep_ty, raw, vp);
                cp.arena_mut().mk_eq_typed(b, lhs, rhs)
            };
            let ra = cp.use_lemma(sum_bij.rep_abs, ra_s, vec![], vec![(0, rep_ty, w)])?;
            let t2 = cp.eq_mp(ra, is_w)?;
            cp.trans(t1, t2)?
        };

        let fst_blr = cp.arena_mut().mk_const(C_FST, vec![b, lr]);
        let snd_blr = cp.arena_mut().mk_const(C_SND, vec![b, lr]);
        let fst_lr = cp.arena_mut().mk_const(C_FST, vec![tv0, tv1]);

        let tag_eq = {
            let s1 = cp.app_eq(fst_blr, rep_inl)?;
            let s2 = cp.fst_pair(&l, b, lr, ct, pay)?;
            cp.trans(s1, s2)?
        };
        let pl_eq = {
            let s1 = cp.app_eq(snd_blr, rep_inl)?;
            let s2 = cp.snd_pair(&l, b, lr, ct, pay)?;
            let s12 = cp.trans(s1, s2)?;
            let s3 = cp.app_eq(fst_lr, s12)?;
            let s4 = cp.fst_pair(&l, tv0, tv1, vx, d1)?;
            cp.trans(s3, s4)?
        };
        let fl_eq = cp.app_eq(vfl, pl_eq)?;

        let r_inl = cp.arena_mut().mk_app(rep_c, inl_x);
        let p_inl = mk_snd(cp.arena_mut(), b, lr, r_inl);
        let pr_inl = mk_snd(cp.arena_mut(), tv0, tv1, p_inl);
        let fr_pr = cp.arena_mut().mk_app(vfr, pr_inl);
        let fl_x = cp.arena_mut().mk_app(vfl, vx);
        let cond_c = cp.arena_mut().mk_const(C_COND, vec![tv2]);
        let r_fr = cp.refl(fr_pr)?;
        let c_eq = cp.app_many_eq(cond_c, &[tag_eq, fl_eq, r_fr])?;
        let ct_step = cp.cond_true(&l, tv2, fl_x, fr_pr)?;
        cp.trans_chain(&[sc_unf, c_eq, ct_step])
    })?;

    // `sum_case (inr y) fl fr = fr y`
    let sum_case_inr = admit_factored_thm(core, register_proof_combinator_sigs, |cp| {
        let b = cp.arena().ty_bool();
        let tv0 = cp.arena_mut().ty_var(0);
        let tv1 = cp.arena_mut().ty_var(1);
        let tv2 = cp.arena_mut().ty_var(2);
        let lr = ty_pair(cp.arena_mut(), tv0, tv1);
        let rep_ty = ty_sum_rep(cp.arena_mut(), tv0, tv1);
        let s01 = ty_sum(cp.arena_mut(), tv0, tv1);
        let fl_ty = cp.arena_mut().ty_fun(tv0, tv2);
        let fr_ty = cp.arena_mut().ty_fun(tv1, tv2);
        let vy = cp.arena_mut().mk_fvar(0, tv1);
        let vfl = cp.arena_mut().mk_fvar(1, fl_ty);
        let vfr = cp.arena_mut().mk_fvar(2, fr_ty);
        let ct = mk_c_true(cp.arena_mut());
        let cf = mk_c_false(cp.arena_mut());
        let d0 = mk_default_val(cp.arena_mut(), tv0);
        let d1 = mk_default_val(cp.arena_mut(), tv1);
        let pay = mk_pair(cp.arena_mut(), tv0, tv1, d0, vy);
        let w = mk_pair(cp.arena_mut(), b, lr, cf, pay);
        let inr_y = mk_inr(cp.arena_mut(), tv0, tv1, vy);
        let abs_c = cp.arena_mut().mk_const(C_ABS_SUM, vec![tv0, tv1]);
        let rep_c = cp.arena_mut().mk_const(C_REP_SUM, vec![tv0, tv1]);

        let sc_unf = {
            let vs = cp.arena_mut().mk_fvar(0, s01);
            let rs = cp.arena_mut().mk_app(rep_c, vs);
            let tag = mk_fst(cp.arena_mut(), b, lr, rs);
            let p2 = mk_snd(cp.arena_mut(), b, lr, rs);
            let pl = mk_fst(cp.arena_mut(), tv0, tv1, p2);
            let pr = mk_snd(cp.arena_mut(), tv0, tv1, p2);
            let fl_pl = cp.arena_mut().mk_app(vfl, pl);
            let fr_pr = cp.arena_mut().mk_app(vfr, pr);
            let rhs = mk_c_cond(cp.arena_mut(), tv2, tag, fl_pl, fr_pr);
            let lhs = mk_sum_case(cp.arena_mut(), tv0, tv1, tv2, vs, vfl, vfr);
            let s = cp.arena_mut().mk_eq_typed(tv2, lhs, rhs);
            cp.use_lemma(
                sum_case_unfold,
                s,
                vec![],
                vec![(0, s01, inr_y), (1, fl_ty, vfl), (2, fr_ty, vfr)],
            )?
        };

        let rep_inr = {
            let abs_w = cp.arena_mut().mk_app(abs_c, w);
            let iu_s = cp.arena_mut().mk_eq_typed(s01, inr_y, abs_w);
            let iu = cp.ref_thm(inr_unfold, iu_s);
            let t1 = cp.app_eq(rep_c, iu)?;

            let vp = cp.arena_mut().mk_fvar(0, rep_ty);
            let is_c = cp.arena_mut().mk_const(C_IS_SUM_REP, vec![tv0, tv1]);
            let u_s = {
                let lhs = cp.arena_mut().mk_app(is_c, vp);
                let tag = mk_fst(cp.arena_mut(), b, lr, vp);
                let p2 = mk_snd(cp.arena_mut(), b, lr, vp);
                let pl = mk_fst(cp.arena_mut(), tv0, tv1, p2);
                let pr = mk_snd(cp.arena_mut(), tv0, tv1, p2);
                let tag_t = cp.arena_mut().mk_eq_typed(b, tag, ct);
                let pr_d1 = cp.arena_mut().mk_eq_typed(tv1, pr, d1);
                let il = mk_c_imp(cp.arena_mut(), tag_t, pr_d1);
                let tag_f = cp.arena_mut().mk_eq_typed(b, tag, cf);
                let pl_d0 = cp.arena_mut().mk_eq_typed(tv0, pl, d0);
                let ir = mk_c_imp(cp.arena_mut(), tag_f, pl_d0);
                let rhs = mk_c_and(cp.arena_mut(), il, ir);
                cp.arena_mut().mk_eq_typed(b, lhs, rhs)
            };
            let u = cp.use_lemma(is_sum_rep_unfold, u_s, vec![], vec![(0, rep_ty, w)])?;
            let snd_w = cp.snd_pair(&l, b, lr, cf, pay)?;
            let fst_c = cp.arena_mut().mk_const(C_FST, vec![tv0, tv1]);
            let pl_w = {
                let a = cp.app_eq(fst_c, snd_w)?;
                let b_s = cp.fst_pair(&l, tv0, tv1, d0, vy)?;
                cp.trans(a, b_s)?
            };
            let tag_w = mk_fst(cp.arena_mut(), b, lr, w);
            let hl_w = cp.arena_mut().mk_eq_typed(b, tag_w, ct);
            let hr_w = cp.arena_mut().mk_eq_typed(b, tag_w, cf);
            let th_l = {
                let a_hl = cp.assume(hl_w);
                let fst_w = cp.fst_pair(&l, b, lr, cf, pay)?;
                let fst_w_s = cp.sym(fst_w)?;
                let f_eq_t = cp.trans(fst_w_s, a_hl)?;
                let tr = cp.truth(&l);
                let th_f = cp.eq_mp_rev(f_eq_t, tr)?;
                let p2_w = mk_snd(cp.arena_mut(), b, lr, w);
                let pr_w_tm = mk_snd(cp.arena_mut(), tv0, tv1, p2_w);
                let goal_l = cp.arena_mut().mk_eq_typed(tv1, pr_w_tm, d1);
                let g = cp.false_elim(&l, th_f, goal_l)?;
                cp.disch(&l, hl_w, g)?
            };
            let th_r = cp.disch(&l, hr_w, pl_w)?;
            let both = cp.conj(&l, th_l, th_r)?;
            let is_w = cp.eq_mp_rev(u, both)?;
            let ra_s = {
                let lhs = cp.arena_mut().mk_app(is_c, vp);
                let aw = cp.arena_mut().mk_app(abs_c, vp);
                let raw = cp.arena_mut().mk_app(rep_c, aw);
                let rhs = cp.arena_mut().mk_eq_typed(rep_ty, raw, vp);
                cp.arena_mut().mk_eq_typed(b, lhs, rhs)
            };
            let ra = cp.use_lemma(sum_bij.rep_abs, ra_s, vec![], vec![(0, rep_ty, w)])?;
            let t2 = cp.eq_mp(ra, is_w)?;
            cp.trans(t1, t2)?
        };

        let fst_blr = cp.arena_mut().mk_const(C_FST, vec![b, lr]);
        let snd_blr = cp.arena_mut().mk_const(C_SND, vec![b, lr]);
        let snd_lr = cp.arena_mut().mk_const(C_SND, vec![tv0, tv1]);

        let tag_eq = {
            let s1 = cp.app_eq(fst_blr, rep_inr)?;
            let s2 = cp.fst_pair(&l, b, lr, cf, pay)?;
            cp.trans(s1, s2)?
        };
        let pr_eq = {
            let s1 = cp.app_eq(snd_blr, rep_inr)?;
            let s2 = cp.snd_pair(&l, b, lr, cf, pay)?;
            let s12 = cp.trans(s1, s2)?;
            let s3 = cp.app_eq(snd_lr, s12)?;
            let s4 = cp.snd_pair(&l, tv0, tv1, d0, vy)?;
            cp.trans(s3, s4)?
        };
        let fr_eq = cp.app_eq(vfr, pr_eq)?;

        let r_inr = cp.arena_mut().mk_app(rep_c, inr_y);
        let p_inr = mk_snd(cp.arena_mut(), b, lr, r_inr);
        let pl_inr = mk_fst(cp.arena_mut(), tv0, tv1, p_inr);
        let fl_pl = cp.arena_mut().mk_app(vfl, pl_inr);
        let fr_y = cp.arena_mut().mk_app(vfr, vy);
        let cond_c = cp.arena_mut().mk_const(C_COND, vec![tv2]);
        let r_fl = cp.refl(fl_pl)?;
        let c_eq = cp.app_many_eq(cond_c, &[tag_eq, r_fl, fr_eq])?;
        let cf_step = cp.cond_false(&l, tv2, fl_pl, fr_y)?;
        cp.trans_chain(&[sc_unf, c_eq, cf_step])
    })?;

    // `sum_inl_inj`: `INL a = INL b ==> a = b`
    let sum_inl_inj = admit_factored_thm(core, register_proof_combinator_sigs, |cp| {
        let tv0 = cp.arena_mut().ty_var(0);
        let tv1 = cp.arena_mut().ty_var(1);
        let tv2 = cp.arena_mut().ty_var(2);
        let s01 = ty_sum(cp.arena_mut(), tv0, tv1);
        let va = cp.arena_mut().mk_fvar(0, tv0);
        let vb = cp.arena_mut().mk_fvar(1, tv0);
        let ia = mk_inl(cp.arena_mut(), tv0, tv1, va);
        let ib = mk_inl(cp.arena_mut(), tv0, tv1, vb);
        let hyp = cp.arena_mut().mk_eq_typed(s01, ia, ib);
        let a_h = cp.assume(hyp);
        let v5 = cp.arena_mut().mk_fvar(5, tv0);
        let id0 = mk_lam(cp.arena_mut(), 5, tv0, v5);
        let const_a = cp.arena_mut().mk_abs(tv1, va);
        let sc_c = cp.arena_mut().mk_const(C_SUM_CASE, vec![tv0, tv1, tv0]);
        let r_id = cp.refl(id0)?;
        let r_ca = cp.refl(const_a)?;
        let sc_eq = cp.app_many_eq(sc_c, &[a_h, r_id, r_ca])?;

        let sci_s = {
            let fl_ty = cp.arena_mut().ty_fun(tv0, tv2);
            let fr_ty = cp.arena_mut().ty_fun(tv1, tv2);
            let zx = cp.arena_mut().mk_fvar(0, tv0);
            let zfl = cp.arena_mut().mk_fvar(1, fl_ty);
            let zfr = cp.arena_mut().mk_fvar(2, fr_ty);
            let iz = mk_inl(cp.arena_mut(), tv0, tv1, zx);
            let lhs = mk_sum_case(cp.arena_mut(), tv0, tv1, tv2, iz, zfl, zfr);
            let rhs = cp.arena_mut().mk_app(zfl, zx);
            cp.arena_mut().mk_eq_typed(tv2, lhs, rhs)
        };
        let fl_c = cp.arena_mut().ty_fun(tv0, tv0);
        let fr_c = cp.arena_mut().ty_fun(tv1, tv0);
        let sa = cp.use_lemma(
            sum_case_inl,
            sci_s,
            vec![(0, tv0), (1, tv1), (2, tv0)],
            vec![(0, tv0, va), (1, fl_c, id0), (2, fr_c, const_a)],
        )?;
        let sb = cp.use_lemma(
            sum_case_inl,
            sci_s,
            vec![(0, tv0), (1, tv1), (2, tv0)],
            vec![(0, tv0, vb), (1, fl_c, id0), (2, fr_c, const_a)],
        )?;
        let ba = cp.beta(id0, va)?;
        let bb = cp.beta(id0, vb)?;
        let la = cp.trans(sa, ba)?;
        let lb = cp.trans(sb, bb)?;
        let la_s = cp.sym(la)?;
        let eq_ab = cp.trans_chain(&[la_s, sc_eq, lb])?;
        cp.disch(&l, hyp, eq_ab)
    })?;

    // `sum_inr_inj`: `INR a = INR b ==> a = b`
    let sum_inr_inj = admit_factored_thm(core, register_proof_combinator_sigs, |cp| {
        let tv0 = cp.arena_mut().ty_var(0);
        let tv1 = cp.arena_mut().ty_var(1);
        let tv2 = cp.arena_mut().ty_var(2);
        let s01 = ty_sum(cp.arena_mut(), tv0, tv1);
        let va = cp.arena_mut().mk_fvar(0, tv1);
        let vb = cp.arena_mut().mk_fvar(1, tv1);
        let ia = mk_inr(cp.arena_mut(), tv0, tv1, va);
        let ib = mk_inr(cp.arena_mut(), tv0, tv1, vb);
        let hyp = cp.arena_mut().mk_eq_typed(s01, ia, ib);
        let a_h = cp.assume(hyp);
        let const_a = cp.arena_mut().mk_abs(tv0, va);
        let v5 = cp.arena_mut().mk_fvar(5, tv1);
        let id1 = mk_lam(cp.arena_mut(), 5, tv1, v5);
        let sc_c = cp.arena_mut().mk_const(C_SUM_CASE, vec![tv0, tv1, tv1]);
        let r_ca = cp.refl(const_a)?;
        let r_id = cp.refl(id1)?;
        let sc_eq = cp.app_many_eq(sc_c, &[a_h, r_ca, r_id])?;

        let scr_s = {
            let fl_ty = cp.arena_mut().ty_fun(tv0, tv2);
            let fr_ty = cp.arena_mut().ty_fun(tv1, tv2);
            let zy = cp.arena_mut().mk_fvar(0, tv1);
            let zfl = cp.arena_mut().mk_fvar(1, fl_ty);
            let zfr = cp.arena_mut().mk_fvar(2, fr_ty);
            let iz = mk_inr(cp.arena_mut(), tv0, tv1, zy);
            let lhs = mk_sum_case(cp.arena_mut(), tv0, tv1, tv2, iz, zfl, zfr);
            let rhs = cp.arena_mut().mk_app(zfr, zy);
            cp.arena_mut().mk_eq_typed(tv2, lhs, rhs)
        };
        let fl_c = cp.arena_mut().ty_fun(tv0, tv1);
        let fr_c = cp.arena_mut().ty_fun(tv1, tv1);
        let sa = cp.use_lemma(
            sum_case_inr,
            scr_s,
            vec![(0, tv0), (1, tv1), (2, tv1)],
            vec![(0, tv1, va), (1, fl_c, const_a), (2, fr_c, id1)],
        )?;
        let sb = cp.use_lemma(
            sum_case_inr,
            scr_s,
            vec![(0, tv0), (1, tv1), (2, tv1)],
            vec![(0, tv1, vb), (1, fl_c, const_a), (2, fr_c, id1)],
        )?;
        let ba = cp.beta(id1, va)?;
        let bb = cp.beta(id1, vb)?;
        let la = cp.trans(sa, ba)?;
        let lb = cp.trans(sb, bb)?;
        let la_s = cp.sym(la)?;
        let eq_ab = cp.trans_chain(&[la_s, sc_eq, lb])?;
        cp.disch(&l, hyp, eq_ab)
    })?;

    // `sum_inl_neq_inr`: `¬(INL a = INR b)`
    let sum_inl_neq_inr = admit_factored_thm(core, register_proof_combinator_sigs, |cp| {
        let b = cp.arena().ty_bool();
        let tv0 = cp.arena_mut().ty_var(0);
        let tv1 = cp.arena_mut().ty_var(1);
        let tv2 = cp.arena_mut().ty_var(2);
        let s01 = ty_sum(cp.arena_mut(), tv0, tv1);
        let va = cp.arena_mut().mk_fvar(0, tv0);
        let vb = cp.arena_mut().mk_fvar(1, tv1);
        let ia = mk_inl(cp.arena_mut(), tv0, tv1, va);
        let ib = mk_inr(cp.arena_mut(), tv0, tv1, vb);
        let hyp = cp.arena_mut().mk_eq_typed(s01, ia, ib);
        let a_h = cp.assume(hyp);
        let ct = mk_c_true(cp.arena_mut());
        let cf = mk_c_false(cp.arena_mut());
        let ft = cp.arena_mut().mk_abs(tv0, ct);
        let ff = cp.arena_mut().mk_abs(tv1, cf);
        let sc_c = cp.arena_mut().mk_const(C_SUM_CASE, vec![tv0, tv1, b]);
        let r_ft = cp.refl(ft)?;
        let r_ff = cp.refl(ff)?;
        let sc_eq = cp.app_many_eq(sc_c, &[a_h, r_ft, r_ff])?;

        let fl_b = cp.arena_mut().ty_fun(tv0, b);
        let fr_b = cp.arena_mut().ty_fun(tv1, b);
        let sci_s = {
            let fl_ty = cp.arena_mut().ty_fun(tv0, tv2);
            let fr_ty = cp.arena_mut().ty_fun(tv1, tv2);
            let zx = cp.arena_mut().mk_fvar(0, tv0);
            let zfl = cp.arena_mut().mk_fvar(1, fl_ty);
            let zfr = cp.arena_mut().mk_fvar(2, fr_ty);
            let iz = mk_inl(cp.arena_mut(), tv0, tv1, zx);
            let lhs = mk_sum_case(cp.arena_mut(), tv0, tv1, tv2, iz, zfl, zfr);
            let rhs = cp.arena_mut().mk_app(zfl, zx);
            cp.arena_mut().mk_eq_typed(tv2, lhs, rhs)
        };
        let scr_s = {
            let fl_ty = cp.arena_mut().ty_fun(tv0, tv2);
            let fr_ty = cp.arena_mut().ty_fun(tv1, tv2);
            let zy = cp.arena_mut().mk_fvar(0, tv1);
            let zfl = cp.arena_mut().mk_fvar(1, fl_ty);
            let zfr = cp.arena_mut().mk_fvar(2, fr_ty);
            let iz = mk_inr(cp.arena_mut(), tv0, tv1, zy);
            let lhs = mk_sum_case(cp.arena_mut(), tv0, tv1, tv2, iz, zfl, zfr);
            let rhs = cp.arena_mut().mk_app(zfr, zy);
            cp.arena_mut().mk_eq_typed(tv2, lhs, rhs)
        };
        let s_l = cp.use_lemma(
            sum_case_inl,
            sci_s,
            vec![(0, tv0), (1, tv1), (2, b)],
            vec![(0, tv0, va), (1, fl_b, ft), (2, fr_b, ff)],
        )?;
        let s_r = cp.use_lemma(
            sum_case_inr,
            scr_s,
            vec![(0, tv0), (1, tv1), (2, b)],
            vec![(0, tv1, vb), (1, fl_b, ft), (2, fr_b, ff)],
        )?;
        let b_l = cp.beta(ft, va)?;
        let b_r = cp.beta(ff, vb)?;
        let t1 = cp.trans(s_l, b_l)?;
        let t2 = cp.trans(s_r, b_r)?;
        let t1_s = cp.sym(t1)?;
        let t_eq_f = cp.trans_chain(&[t1_s, sc_eq, t2])?;
        let tr = cp.truth(&l);
        let th_f = cp.eq_mp(t_eq_f, tr)?;
        cp.not_intro(&l, hyp, th_f)
    })?;

    // `sum_cases`: `(∃a. s = INL a) ∨ (∃b. s = INR b)`
    let sum_cases = admit_factored_thm(core, register_proof_combinator_sigs, |cp| {
        let b = cp.arena().ty_bool();
        let tv0 = cp.arena_mut().ty_var(0);
        let tv1 = cp.arena_mut().ty_var(1);
        let lr = ty_pair(cp.arena_mut(), tv0, tv1);
        let rep_ty = ty_sum_rep(cp.arena_mut(), tv0, tv1);
        let s01 = ty_sum(cp.arena_mut(), tv0, tv1);
        let vs = cp.arena_mut().mk_fvar(0, s01);
        let va = cp.arena_mut().mk_fvar(1, tv0);
        let vb = cp.arena_mut().mk_fvar(2, tv1);
        let abs_c = cp.arena_mut().mk_const(C_ABS_SUM, vec![tv0, tv1]);
        let rep_c = cp.arena_mut().mk_const(C_REP_SUM, vec![tv0, tv1]);
        let is_c = cp.arena_mut().mk_const(C_IS_SUM_REP, vec![tv0, tv1]);
        let rs = cp.arena_mut().mk_app(rep_c, vs);
        let tag = mk_fst(cp.arena_mut(), b, lr, rs);
        let pay = mk_snd(cp.arena_mut(), b, lr, rs);
        let pl = mk_fst(cp.arena_mut(), tv0, tv1, pay);
        let pr = mk_snd(cp.arena_mut(), tv0, tv1, pay);
        let ct = mk_c_true(cp.arena_mut());
        let cf = mk_c_false(cp.arena_mut());
        let d0 = mk_default_val(cp.arena_mut(), tv0);
        let d1 = mk_default_val(cp.arena_mut(), tv1);

        let abs_rep_s = {
            let ars = cp.arena_mut().mk_app(abs_c, rs);
            let s = cp.arena_mut().mk_eq_typed(s01, ars, vs);
            cp.ref_thm(sum_bij.abs_rep, s)
        };
        let is_rs = {
            let rp_s = cp.arena_mut().mk_app(is_c, rs);
            let rp = cp.ref_thm(sum_bij.rep_prop, rp_s);
            let vp = cp.arena_mut().mk_fvar(0, rep_ty);
            let u_s = {
                let lhs = cp.arena_mut().mk_app(is_c, vp);
                let t = mk_fst(cp.arena_mut(), b, lr, vp);
                let p2 = mk_snd(cp.arena_mut(), b, lr, vp);
                let xl = mk_fst(cp.arena_mut(), tv0, tv1, p2);
                let xr = mk_snd(cp.arena_mut(), tv0, tv1, p2);
                let t_ct = cp.arena_mut().mk_eq_typed(b, t, ct);
                let xr_d1 = cp.arena_mut().mk_eq_typed(tv1, xr, d1);
                let il = mk_c_imp(cp.arena_mut(), t_ct, xr_d1);
                let t_cf = cp.arena_mut().mk_eq_typed(b, t, cf);
                let xl_d0 = cp.arena_mut().mk_eq_typed(tv0, xl, d0);
                let ir = mk_c_imp(cp.arena_mut(), t_cf, xl_d0);
                let rhs = mk_c_and(cp.arena_mut(), il, ir);
                cp.arena_mut().mk_eq_typed(b, lhs, rhs)
            };
            let u = cp.use_lemma(is_sum_rep_unfold, u_s, vec![], vec![(0, rep_ty, rs)])?;
            cp.eq_mp(u, rp)?
        };
        let imp_l = cp.conj_l(&l, is_rs)?;
        let imp_r = cp.conj_r(&l, is_rs)?;
        let surj_rs = cp.pair_surj(&l, b, lr, rs)?;
        let surj_pay = cp.pair_surj(&l, tv0, tv1, pay)?;

        let ex_l_tm = {
            let inl_a = mk_inl(cp.arena_mut(), tv0, tv1, va);
            let eq = cp.arena_mut().mk_eq_typed(s01, vs, inl_a);
            mk_c_exists(cp.arena_mut(), 1, tv0, eq)
        };
        let ex_r_tm = {
            let inr_b = mk_inr(cp.arena_mut(), tv0, tv1, vb);
            let eq = cp.arena_mut().mk_eq_typed(s01, vs, inr_b);
            mk_c_exists(cp.arena_mut(), 2, tv1, eq)
        };
        let pair_blr = cp.arena_mut().mk_const(C_PAIR, vec![b, lr]);
        let pair_lr = cp.arena_mut().mk_const(C_PAIR, vec![tv0, tv1]);

        let bc = cp.bool_cases(&l, tag);
        let h_t = cp.arena_mut().mk_eq_typed(b, tag, ct);
        let case_t = {
            let a_t = cp.assume(h_t);
            let pr_eq_d1 = cp.mp(&l, imp_l, a_t)?;
            let r_pl = cp.refl(pl)?;
            let pay_eq = {
                let s1 = cp.sym(surj_pay)?;
                let s2 = cp.app2_eq(pair_lr, r_pl, pr_eq_d1)?;
                cp.trans(s1, s2)?
            };
            let rs_eq = {
                let s1 = cp.sym(surj_rs)?;
                let s2 = cp.app2_eq(pair_blr, a_t, pay_eq)?;
                cp.trans(s1, s2)?
            };
            let abs_rs_eq = cp.app_eq(abs_c, rs_eq)?;
            let inl_unf = {
                let z = cp.arena_mut().mk_fvar(0, tv0);
                let inl_z = mk_inl(cp.arena_mut(), tv0, tv1, z);
                let p = mk_pair(cp.arena_mut(), tv0, tv1, z, d1);
                let rp = mk_pair(cp.arena_mut(), b, lr, ct, p);
                let rhs = cp.arena_mut().mk_app(abs_c, rp);
                let s = cp.arena_mut().mk_eq_typed(s01, inl_z, rhs);
                cp.use_lemma(inl_unfold, s, vec![], vec![(0, tv0, pl)])?
            };
            let ar_s = cp.sym(abs_rep_s)?;
            let inl_s = cp.sym(inl_unf)?;
            let s_eq_inl = cp.trans_chain(&[ar_s, abs_rs_eq, inl_s])?;
            let pred_l = {
                let inl_a = mk_inl(cp.arena_mut(), tv0, tv1, va);
                let eq = cp.arena_mut().mk_eq_typed(s01, vs, inl_a);
                mk_lam(cp.arena_mut(), 1, tv0, eq)
            };
            let ex_l = cp.exists_intro(&l, tv0, pred_l, pl, s_eq_inl)?;
            let disj = cp.or_intro_l(&l, ex_l, ex_r_tm)?;
            cp.disch(&l, h_t, disj)?
        };

        let h_f = cp.arena_mut().mk_eq_typed(b, tag, cf);
        let case_f = {
            let a_f = cp.assume(h_f);
            let pl_eq_d0 = cp.mp(&l, imp_r, a_f)?;
            let r_pr = cp.refl(pr)?;
            let pay_eq = {
                let s1 = cp.sym(surj_pay)?;
                let s2 = cp.app2_eq(pair_lr, pl_eq_d0, r_pr)?;
                cp.trans(s1, s2)?
            };
            let rs_eq = {
                let s1 = cp.sym(surj_rs)?;
                let s2 = cp.app2_eq(pair_blr, a_f, pay_eq)?;
                cp.trans(s1, s2)?
            };
            let abs_rs_eq = cp.app_eq(abs_c, rs_eq)?;
            let inr_unf = {
                let z = cp.arena_mut().mk_fvar(0, tv1);
                let inr_z = mk_inr(cp.arena_mut(), tv0, tv1, z);
                let p = mk_pair(cp.arena_mut(), tv0, tv1, d0, z);
                let rp = mk_pair(cp.arena_mut(), b, lr, cf, p);
                let rhs = cp.arena_mut().mk_app(abs_c, rp);
                let s = cp.arena_mut().mk_eq_typed(s01, inr_z, rhs);
                cp.use_lemma(inr_unfold, s, vec![], vec![(0, tv1, pr)])?
            };
            let ar_s = cp.sym(abs_rep_s)?;
            let inr_s = cp.sym(inr_unf)?;
            let s_eq_inr = cp.trans_chain(&[ar_s, abs_rs_eq, inr_s])?;
            let pred_r = {
                let inr_b = mk_inr(cp.arena_mut(), tv0, tv1, vb);
                let eq = cp.arena_mut().mk_eq_typed(s01, vs, inr_b);
                mk_lam(cp.arena_mut(), 2, tv1, eq)
            };
            let ex_r = cp.exists_intro(&l, tv1, pred_r, pr, s_eq_inr)?;
            let disj = cp.or_intro_r(&l, ex_l_tm, ex_r)?;
            cp.disch(&l, h_f, disj)?
        };
        cp.or_elim(&l, bc, case_t, case_f)
    })?;

    // `sum_ind`: `(∀a. P (INL a)) ==> (∀b. P (INR b)) ==> ∀s. P s`
    let sum_ind = admit_factored_thm(core, register_proof_combinator_sigs, |cp| {
        let b = cp.arena().ty_bool();
        let tv0 = cp.arena_mut().ty_var(0);
        let tv1 = cp.arena_mut().ty_var(1);
        let s01 = ty_sum(cp.arena_mut(), tv0, tv1);
        let pty = cp.arena_mut().ty_fun(s01, b);
        let vp = cp.arena_mut().mk_fvar(0, pty);
        let va = cp.arena_mut().mk_fvar(1, tv0);
        let vb = cp.arena_mut().mk_fvar(2, tv1);
        let vs = cp.arena_mut().mk_fvar(3, s01);
        let inl_a = mk_inl(cp.arena_mut(), tv0, tv1, va);
        let inr_b = mk_inr(cp.arena_mut(), tv0, tv1, vb);
        let p_inl = cp.arena_mut().mk_app(vp, inl_a);
        let p_inr = cp.arena_mut().mk_app(vp, inr_b);
        let h1 = mk_c_forall(cp.arena_mut(), 1, tv0, p_inl);
        let h2 = mk_c_forall(cp.arena_mut(), 2, tv1, p_inr);
        let a_h1 = cp.assume(h1);
        let a_h2 = cp.assume(h2);

        let sc_s = {
            let z0 = cp.arena_mut().mk_fvar(0, s01);
            let eq1 = cp.arena_mut().mk_eq_typed(s01, z0, inl_a);
            let eq2 = cp.arena_mut().mk_eq_typed(s01, z0, inr_b);
            let ex1 = mk_c_exists(cp.arena_mut(), 1, tv0, eq1);
            let ex2 = mk_c_exists(cp.arena_mut(), 2, tv1, eq2);
            mk_c_or(cp.arena_mut(), ex1, ex2)
        };
        let cases_s = cp.use_lemma(sum_cases, sc_s, vec![], vec![(0, s01, vs)])?;

        let ex1_s = {
            let eq1 = cp.arena_mut().mk_eq_typed(s01, vs, inl_a);
            mk_c_exists(cp.arena_mut(), 1, tv0, eq1)
        };
        let ex2_s = {
            let eq2 = cp.arena_mut().mk_eq_typed(s01, vs, inr_b);
            mk_c_exists(cp.arena_mut(), 2, tv1, eq2)
        };
        let c1 = {
            let a_ex = cp.assume(ex1_s);
            let eq1 = cp.arena_mut().mk_eq_typed(s01, vs, inl_a);
            let a_eq = cp.assume(eq1);
            let pa = cp.forall_elim(&l, a_h1, va)?;
            let peq = cp.app_eq(vp, a_eq)?;
            let ps = cp.eq_mp_rev(peq, pa)?;
            let el = cp.exists_elim(&l, a_ex, 1, tv0, ps)?;
            cp.disch(&l, ex1_s, el)?
        };
        let c2 = {
            let a_ex = cp.assume(ex2_s);
            let eq2 = cp.arena_mut().mk_eq_typed(s01, vs, inr_b);
            let a_eq = cp.assume(eq2);
            let pb = cp.forall_elim(&l, a_h2, vb)?;
            let peq = cp.app_eq(vp, a_eq)?;
            let ps = cp.eq_mp_rev(peq, pb)?;
            let el = cp.exists_elim(&l, a_ex, 2, tv1, ps)?;
            cp.disch(&l, ex2_s, el)?
        };
        let ps = cp.or_elim(&l, cases_s, c1, c2)?;
        let all_lam = cp.forall_intro(&l, 3, s01, ps)?;
        let eta_p = cp.eta_reduce(s01, b, vp)?;
        let fa_c = cp.arena_mut().mk_const(C_FORALL, vec![s01]);
        let fa_eq = cp.app_eq(fa_c, eta_p)?;
        let all_p = cp.eq_mp(fa_eq, all_lam)?;
        cp.disch_many(&l, &[h1, h2], all_p)
    })?;

    // 3. Knaster-Tarski Least Fixed Point (`Monotone`, `FixLfp`, `ind`, `intro`, `inv`)
    let monotone_def = admit_def_const_safe(
        core,
        C_MONOTONE,
        1,
        register_proof_combinator_sigs,
        mk_monotone_rhs,
    )?;
    let monotone_unfold = admit_unfold_safe(
        core,
        C_MONOTONE,
        1,
        monotone_def,
        |a| {
            let b = a.ty_bool();
            let tv0 = a.ty_var(0);
            let p0 = a.ty_fun(tv0, b);
            vec![a.ty_fun(p0, p0)]
        },
        register_proof_combinator_sigs,
        mk_monotone_rhs,
    )?;
    let fix_lfp_def = admit_def_const_safe(
        core,
        C_FIX_LFP,
        1,
        register_proof_combinator_sigs,
        mk_fix_lfp_rhs,
    )?;
    let fix_lfp_unfold = admit_unfold_safe(
        core,
        C_FIX_LFP,
        1,
        fix_lfp_def,
        |a| {
            let b = a.ty_bool();
            let tv0 = a.ty_var(0);
            let p0 = a.ty_fun(tv0, b);
            vec![a.ty_fun(p0, p0), tv0]
        },
        register_proof_combinator_sigs,
        mk_fix_lfp_rhs,
    )?;

    let mk_fix_unf_schema = |a: &mut HolArena| -> TermId {
        let b = a.ty_bool();
        let tv0 = a.ty_var(0);
        let p0 = a.ty_fun(tv0, b);
        let op_ty = a.ty_fun(p0, p0);
        let vf = a.mk_fvar(0, op_ty);
        let vx = a.mk_fvar(1, tv0);
        let vp = a.mk_fvar(2, p0);
        let vy = a.mk_fvar(3, tv0);
        let lhs = mk_fix_lfp(a, tv0, vf, vx);
        let fp = a.mk_app(vf, vp);
        let fpy = a.mk_app(fp, vy);
        let py = a.mk_app(vp, vy);
        let imp_fpy = mk_c_imp(a, fpy, py);
        let cl = mk_c_forall(a, 3, tv0, imp_fpy);
        let px = a.mk_app(vp, vx);
        let imp_cl = mk_c_imp(a, cl, px);
        let rhs = mk_c_forall(a, 2, p0, imp_cl);
        a.mk_eq_typed(b, lhs, rhs)
    };

    let mk_mono_unf_schema = |a: &mut HolArena| -> TermId {
        let b = a.ty_bool();
        let tv0 = a.ty_var(0);
        let p0 = a.ty_fun(tv0, b);
        let op_ty = a.ty_fun(p0, p0);
        let vf = a.mk_fvar(0, op_ty);
        let vp = a.mk_fvar(1, p0);
        let vq = a.mk_fvar(2, p0);
        let vx = a.mk_fvar(3, tv0);
        let lhs = mk_monotone(a, tv0, vf);
        let px = a.mk_app(vp, vx);
        let qx = a.mk_app(vq, vx);
        let imp_pq = mk_c_imp(a, px, qx);
        let sub_pq = mk_c_forall(a, 3, tv0, imp_pq);
        let fp = a.mk_app(vf, vp);
        let fq = a.mk_app(vf, vq);
        let fpx = a.mk_app(fp, vx);
        let fqx = a.mk_app(fq, vx);
        let imp_fpq = mk_c_imp(a, fpx, fqx);
        let sub_fp_fq = mk_c_forall(a, 3, tv0, imp_fpq);
        let imp_sub = mk_c_imp(a, sub_pq, sub_fp_fq);
        let all_q = mk_c_forall(a, 2, p0, imp_sub);
        let rhs = mk_c_forall(a, 1, p0, all_q);
        a.mk_eq_typed(b, lhs, rhs)
    };

    // `fix_lfp_ind`: `(∀y. F P y ==> P y) ==> FIX_LFP F x ==> P x`
    let fix_lfp_ind = admit_factored_thm(core, register_proof_combinator_sigs, |cp| {
        let b = cp.arena().ty_bool();
        let tv0 = cp.arena_mut().ty_var(0);
        let p0 = cp.arena_mut().ty_fun(tv0, b);
        let op_ty = cp.arena_mut().ty_fun(p0, p0);
        let vf = cp.arena_mut().mk_fvar(0, op_ty);
        let vp = cp.arena_mut().mk_fvar(1, p0);
        let vx = cp.arena_mut().mk_fvar(2, tv0);
        let vy = cp.arena_mut().mk_fvar(3, tv0);
        let fp = cp.arena_mut().mk_app(vf, vp);
        let fpy = cp.arena_mut().mk_app(fp, vy);
        let py = cp.arena_mut().mk_app(vp, vy);
        let imp_fpy = mk_c_imp(cp.arena_mut(), fpy, py);
        let h_cl = mk_c_forall(cp.arena_mut(), 3, tv0, imp_fpy);
        let h_fix = mk_fix_lfp(cp.arena_mut(), tv0, vf, vx);
        let a_cl = cp.assume(h_cl);
        let a_fix = cp.assume(h_fix);

        let fu_s = mk_fix_unf_schema(cp.arena_mut());
        let fu = cp.use_lemma(fix_lfp_unfold, fu_s, vec![], vec![(0, op_ty, vf), (1, tv0, vx)])?;
        let all_p = cp.eq_mp(fu, a_fix)?;
        let imp_p = cp.forall_elim(&l, all_p, vp)?;
        let px = cp.mp(&l, imp_p, a_cl)?;
        cp.disch_many(&l, &[h_cl, h_fix], px)
    })?;

    // `fix_lfp_intro`: `MONOTONE F ==> F (FIX_LFP F) x ==> FIX_LFP F x`
    let fix_lfp_intro = admit_factored_thm(core, register_proof_combinator_sigs, |cp| {
        let b = cp.arena().ty_bool();
        let tv0 = cp.arena_mut().ty_var(0);
        let p0 = cp.arena_mut().ty_fun(tv0, b);
        let op_ty = cp.arena_mut().ty_fun(p0, p0);
        let vf = cp.arena_mut().mk_fvar(0, op_ty);
        let vx = cp.arena_mut().mk_fvar(1, tv0);
        let vp = cp.arena_mut().mk_fvar(2, p0);
        let vy = cp.arena_mut().mk_fvar(3, tv0);
        let fix_c = cp.arena_mut().mk_const(C_FIX_LFP, vec![tv0]);
        let fix_f = cp.arena_mut().mk_app(fix_c, vf);
        let f_fix_f = cp.arena_mut().mk_app(vf, fix_f);

        let h_mono = mk_monotone(cp.arena_mut(), tv0, vf);
        let h_ffx = cp.arena_mut().mk_app(f_fix_f, vx);
        let a_mono = cp.assume(h_mono);
        let a_ffx = cp.assume(h_ffx);

        let mu_s = mk_mono_unf_schema(cp.arena_mut());
        let mu = cp.ref_thm(monotone_unfold, mu_s);
        let mono_all = cp.eq_mp(mu, a_mono)?;

        let fp = cp.arena_mut().mk_app(vf, vp);
        let fpy = cp.arena_mut().mk_app(fp, vy);
        let py = cp.arena_mut().mk_app(vp, vy);
        let imp_fpy = mk_c_imp(cp.arena_mut(), fpy, py);
        let h_cl = mk_c_forall(cp.arena_mut(), 3, tv0, imp_fpy);
        let a_cl = cp.assume(h_cl);

        // From h_cl, derive ∀y. FIX_LFP F y ==> P y via fix_lfp_ind
        let ind_s = {
            let zf = cp.arena_mut().mk_fvar(0, op_ty);
            let zp = cp.arena_mut().mk_fvar(1, p0);
            let zx = cp.arena_mut().mk_fvar(2, tv0);
            let zfp = cp.arena_mut().mk_app(zf, zp);
            let zfpy = cp.arena_mut().mk_app(zfp, vy);
            let zpy = cp.arena_mut().mk_app(zp, vy);
            let imp_z = mk_c_imp(cp.arena_mut(), zfpy, zpy);
            let cl = mk_c_forall(cp.arena_mut(), 3, tv0, imp_z);
            let fx = mk_fix_lfp(cp.arena_mut(), tv0, zf, zx);
            let px = cp.arena_mut().mk_app(zp, zx);
            let inner = mk_c_imp(cp.arena_mut(), fx, px);
            mk_c_imp(cp.arena_mut(), cl, inner)
        };
        let ind_y = cp.use_lemma(
            fix_lfp_ind,
            ind_s,
            vec![],
            vec![(0, op_ty, vf), (1, p0, vp), (2, tv0, vy)],
        )?;
        let fix_imp_p = cp.mp(&l, ind_y, a_cl)?;
        let sub_fix_p = cp.forall_intro(&l, 3, tv0, fix_imp_p)?;

        // By monotonicity: ∀y. F (FIX_LFP F) y ==> F P y
        let mono_inst = cp.forall_elim_many(&l, mono_all, &[fix_f, vp])?;
        let sub_ffix_fp = cp.mp(&l, mono_inst, sub_fix_p)?;
        let ffix_x_imp_fpx = cp.forall_elim(&l, sub_ffix_fp, vx)?;
        let fpx = cp.mp(&l, ffix_x_imp_fpx, a_ffx)?;
        let cl_x = cp.forall_elim(&l, a_cl, vx)?;
        let px = cp.mp(&l, cl_x, fpx)?;
        let cl_imp_px = cp.disch(&l, h_cl, px)?;
        let all_p = cp.forall_intro(&l, 2, p0, cl_imp_px)?;

        let fu_s = mk_fix_unf_schema(cp.arena_mut());
        let fu = cp.ref_thm(fix_lfp_unfold, fu_s);
        let fix_fx = cp.eq_mp_rev(fu, all_p)?;
        cp.disch_many(&l, &[h_mono, h_ffx], fix_fx)
    })?;

    // `fix_lfp_inv`: `MONOTONE F ==> FIX_LFP F x ==> F (FIX_LFP F) x`
    let fix_lfp_inv = admit_factored_thm(core, register_proof_combinator_sigs, |cp| {
        let b = cp.arena().ty_bool();
        let tv0 = cp.arena_mut().ty_var(0);
        let p0 = cp.arena_mut().ty_fun(tv0, b);
        let op_ty = cp.arena_mut().ty_fun(p0, p0);
        let vf = cp.arena_mut().mk_fvar(0, op_ty);
        let vx = cp.arena_mut().mk_fvar(1, tv0);
        let vy = cp.arena_mut().mk_fvar(3, tv0);
        let fix_c = cp.arena_mut().mk_const(C_FIX_LFP, vec![tv0]);
        let fix_f = cp.arena_mut().mk_app(fix_c, vf);
        let f_fix_f = cp.arena_mut().mk_app(vf, fix_f);

        let h_mono = mk_monotone(cp.arena_mut(), tv0, vf);
        let h_fix = mk_fix_lfp(cp.arena_mut(), tv0, vf, vx);
        let a_mono = cp.assume(h_mono);
        let a_fix = cp.assume(h_fix);

        let mu_s = mk_mono_unf_schema(cp.arena_mut());
        let mu = cp.ref_thm(monotone_unfold, mu_s);
        let mono_all = cp.eq_mp(mu, a_mono)?;

        // By fix_lfp_intro: ∀y. F (FIX_LFP F) y ==> FIX_LFP F y
        let intro_s = {
            let zf = cp.arena_mut().mk_fvar(0, op_ty);
            let zx = cp.arena_mut().mk_fvar(1, tv0);
            let zfix = cp.arena_mut().mk_app(fix_c, zf);
            let zff = cp.arena_mut().mk_app(zf, zfix);
            let hm = mk_monotone(cp.arena_mut(), tv0, zf);
            let h1 = cp.arena_mut().mk_app(zff, zx);
            let c1 = mk_fix_lfp(cp.arena_mut(), tv0, zf, zx);
            let inner = mk_c_imp(cp.arena_mut(), h1, c1);
            mk_c_imp(cp.arena_mut(), hm, inner)
        };
        let intro_y = cp.use_lemma(
            fix_lfp_intro,
            intro_s,
            vec![],
            vec![(0, op_ty, vf), (1, tv0, vy)],
        )?;
        let ffix_imp_fix = cp.mp(&l, intro_y, a_mono)?;
        let sub_ffix_fix = cp.forall_intro(&l, 3, tv0, ffix_imp_fix)?;

        // By monotonicity: ∀y. F (F (FIX_LFP F)) y ==> F (FIX_LFP F) y
        let mono_inst = cp.forall_elim_many(&l, mono_all, &[f_fix_f, fix_f])?;
        let closed_ffix = cp.mp(&l, mono_inst, sub_ffix_fix)?;

        // Apply fix_lfp_ind with P := F (FIX_LFP F)
        let ind_s = {
            let zf = cp.arena_mut().mk_fvar(0, op_ty);
            let zp = cp.arena_mut().mk_fvar(1, p0);
            let zx = cp.arena_mut().mk_fvar(2, tv0);
            let zfp = cp.arena_mut().mk_app(zf, zp);
            let zfpy = cp.arena_mut().mk_app(zfp, vy);
            let zpy = cp.arena_mut().mk_app(zp, vy);
            let imp_z = mk_c_imp(cp.arena_mut(), zfpy, zpy);
            let cl = mk_c_forall(cp.arena_mut(), 3, tv0, imp_z);
            let fx = mk_fix_lfp(cp.arena_mut(), tv0, zf, zx);
            let px = cp.arena_mut().mk_app(zp, zx);
            let inner = mk_c_imp(cp.arena_mut(), fx, px);
            mk_c_imp(cp.arena_mut(), cl, inner)
        };
        let ind_x = cp.use_lemma(
            fix_lfp_ind,
            ind_s,
            vec![],
            vec![(0, op_ty, vf), (1, p0, f_fix_f), (2, tv0, vx)],
        )?;
        let f_fix_x = cp.mp_many(&l, ind_x, &[closed_ffix, a_fix])?;
        cp.disch_many(&l, &[h_mono, h_fix], f_fix_x)
    })?;

    // 4. `nat_zero_lt_suc`: `0 < S n`
    let nat_zero_lt_suc = admit_factored_thm(core, register_proof_combinator_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let vn = cp.arena_mut().mk_fvar(0, nat);
        let nz = mk_nat_zero(cp.arena_mut());
        let sn = mk_nat_suc(cp.arena_mut(), vn);
        let eq = cp.nat_add_zero_l(&na, sn);
        cp.nat_lt_from_add_suc(&na, nz, sn, vn, eq)
    })?;

    // 5. `nat_bounded_ind`: `P 0 ==> (∀k. k < B ==> P k ==> P (S k)) ==> ∀n. n <= B ==> P n`
    let nat_bounded_ind = admit_factored_thm(core, register_proof_combinator_sigs, |cp| {
        let b = cp.arena().ty_bool();
        let nat = ty_nat(cp.arena_mut());
        let pty = cp.arena_mut().ty_fun(nat, b);
        let vp = cp.arena_mut().mk_fvar(0, pty);
        let vb = cp.arena_mut().mk_fvar(1, nat);
        let vk = cp.arena_mut().mk_fvar(2, nat);
        let vn = cp.arena_mut().mk_fvar(3, nat);
        let nz = mk_nat_zero(cp.arena_mut());
        let h_base = cp.arena_mut().mk_app(vp, nz);
        let h_step = {
            let lt_kb = mk_nat_lt(cp.arena_mut(), vk, vb);
            let pk = cp.arena_mut().mk_app(vp, vk);
            let sk = mk_nat_suc(cp.arena_mut(), vk);
            let psk = cp.arena_mut().mk_app(vp, sk);
            let i2 = mk_c_imp(cp.arena_mut(), pk, psk);
            let i1 = mk_c_imp(cp.arena_mut(), lt_kb, i2);
            mk_c_forall(cp.arena_mut(), 2, nat, i1)
        };
        let a_base = cp.assume(h_base);
        let a_step = cp.assume(h_step);

        // Q n := n <= B ==> P n
        let q_pred = {
            let le_nb = mk_nat_le(cp.arena_mut(), vn, vb);
            let pn = cp.arena_mut().mk_app(vp, vn);
            let body = mk_c_imp(cp.arena_mut(), le_nb, pn);
            mk_lam(cp.arena_mut(), 3, nat, body)
        };
        let q_base = {
            let le_zb = mk_nat_le(cp.arena_mut(), nz, vb);
            cp.disch(&l, le_zb, a_base)?
        };
        let q_step = {
            let sk = mk_nat_suc(cp.arena_mut(), vk);
            let qk_app = cp.arena_mut().mk_app(q_pred, vk);
            let a_qk = cp.assume(qk_app);
            let bk = cp.beta(q_pred, vk)?;
            let ih = cp.eq_mp(bk, a_qk)?;
            let le_skb = mk_nat_le(cp.arena_mut(), sk, vb);
            let a_le_skb = cp.assume(le_skb);
            // S k <= B <=> k < B
            let lt_unf = cp.nat_lt_unfold(&na, vk, vb);
            let lt_kb = cp.eq_mp_rev(lt_unf, a_le_skb)?;
            // k <= S k <= B => k <= B
            let le_k_k = cp.nat_le_refl(&na, vk);
            let le_k_sk = cp.nat_le_suc_r(&na, vk, vk, le_k_k)?;
            let le_kb = cp.nat_le_trans(&na, vk, sk, vb, le_k_sk, a_le_skb)?;
            let pk = cp.mp(&l, ih, le_kb)?;
            let step_k = cp.forall_elim(&l, a_step, vk)?;
            let psk = cp.mp_many(&l, step_k, &[lt_kb, pk])?;
            let qsk_body = cp.disch(&l, le_skb, psk)?;
            let bsk = cp.beta(q_pred, sk)?;
            let qsk_app = cp.eq_mp_rev(bsk, qsk_body)?;
            let imp = cp.disch(&l, qk_app, qsk_app)?;
            cp.forall_intro(&l, 2, nat, imp)?
        };
        let all_q = cp.nat_ind(&na.nl, q_pred, q_base, q_step)?;
        let q_n = cp.forall_elim(&l, all_q, vn)?;
        let all_n = cp.forall_intro(&l, 3, nat, q_n)?;
        cp.disch_many(&l, &[h_base, h_step], all_n)
    })?;

    // 6. `list_bounded_ind`:
    //    `P NIL ==> (∀e t. LIST_LEN t < B ==> P t ==> P (CONS e t)) ==> ∀xs. LIST_LEN xs <= B ==> P xs`
    let list_bounded_ind = admit_factored_thm(core, register_proof_combinator_sigs, |cp| {
        let b = cp.arena().ty_bool();
        let nat = ty_nat(cp.arena_mut());
        let tv0 = cp.arena_mut().ty_var(0);
        let l0 = ty_list(cp.arena_mut(), tv0);
        let pty = cp.arena_mut().ty_fun(l0, b);
        let vp = cp.arena_mut().mk_fvar(0, pty);
        let vb = cp.arena_mut().mk_fvar(1, nat);
        let ve = cp.arena_mut().mk_fvar(2, tv0);
        let vt = cp.arena_mut().mk_fvar(3, l0);
        let vxs = cp.arena_mut().mk_fvar(4, l0);
        let nil0 = mk_nil(cp.arena_mut(), tv0);

        let h_nil = cp.arena_mut().mk_app(vp, nil0);
        let h_cons = {
            let len_t = mk_list_len(cp.arena_mut(), tv0, vt);
            let lt_tb = mk_nat_lt(cp.arena_mut(), len_t, vb);
            let pt = cp.arena_mut().mk_app(vp, vt);
            let cet = mk_cons(cp.arena_mut(), tv0, ve, vt);
            let pcet = cp.arena_mut().mk_app(vp, cet);
            let i2 = mk_c_imp(cp.arena_mut(), pt, pcet);
            let i1 = mk_c_imp(cp.arena_mut(), lt_tb, i2);
            let all_t = mk_c_forall(cp.arena_mut(), 3, l0, i1);
            mk_c_forall(cp.arena_mut(), 2, tv0, all_t)
        };
        let a_nil = cp.assume(h_nil);
        let a_cons = cp.assume(h_cons);

        let q_pred = {
            let len_xs = mk_list_len(cp.arena_mut(), tv0, vxs);
            let le_xs = mk_nat_le(cp.arena_mut(), len_xs, vb);
            let pxs = cp.arena_mut().mk_app(vp, vxs);
            let body = mk_c_imp(cp.arena_mut(), le_xs, pxs);
            mk_lam(cp.arena_mut(), 4, l0, body)
        };
        let q_nil = {
            let len_nil = mk_list_len(cp.arena_mut(), tv0, nil0);
            let le_nil = mk_nat_le(cp.arena_mut(), len_nil, vb);
            cp.disch(&l, le_nil, a_nil)?
        };
        let q_cons = {
            let cet = mk_cons(cp.arena_mut(), tv0, ve, vt);
            let qt_app = cp.arena_mut().mk_app(q_pred, vt);
            let a_qt = cp.assume(qt_app);
            let bt = cp.beta(q_pred, vt)?;
            let ih = cp.eq_mp(bt, a_qt)?;

            let len_c = mk_list_len(cp.arena_mut(), tv0, cet);
            let len_t = mk_list_len(cp.arena_mut(), tv0, vt);
            let s_len_t = mk_nat_suc(cp.arena_mut(), len_t);
            let le_cb = mk_nat_le(cp.arena_mut(), len_c, vb);
            let a_le_cb = cp.assume(le_cb);

            // LIST_LEN (CONS e t) = S (LIST_LEN t)
            let len_cons_s = {
                let z0 = cp.arena_mut().mk_fvar(0, tv0);
                let z1 = cp.arena_mut().mk_fvar(1, l0);
                let c01 = mk_cons(cp.arena_mut(), tv0, z0, z1);
                let lhs = mk_list_len(cp.arena_mut(), tv0, c01);
                let lt1 = mk_list_len(cp.arena_mut(), tv0, z1);
                let rhs = mk_nat_suc(cp.arena_mut(), lt1);
                cp.arena_mut().mk_eq_typed(nat, lhs, rhs)
            };
            let lc_eq = cp.use_lemma(
                na.list_len_cons,
                len_cons_s,
                vec![],
                vec![(0, tv0, ve), (1, l0, vt)],
            )?;
            let le_c_const = cp.arena_mut().mk_const0(C_NAT_LE);
            let r_vb = cp.refl(vb)?;
            let le_eq = cp.app2_eq(le_c_const, lc_eq, r_vb)?;
            let le_st_b = cp.eq_mp(le_eq, a_le_cb)?;

            let lt_unf = cp.nat_lt_unfold(&na, len_t, vb);
            let lt_tb = cp.eq_mp_rev(lt_unf, le_st_b)?;

            let le_tt = cp.nat_le_refl(&na, len_t);
            let le_t_st = cp.nat_le_suc_r(&na, len_t, len_t, le_tt)?;
            let le_tb = cp.nat_le_trans(&na, len_t, s_len_t, vb, le_t_st, le_st_b)?;
            let pt = cp.mp(&l, ih, le_tb)?;
            let step_et = cp.forall_elim_many(&l, a_cons, &[ve, vt])?;
            let pcet = cp.mp_many(&l, step_et, &[lt_tb, pt])?;
            let qc_body = cp.disch(&l, le_cb, pcet)?;
            let bc = cp.beta(q_pred, cet)?;
            let qc_app = cp.eq_mp_rev(bc, qc_body)?;
            let imp = cp.disch(&l, qt_app, qc_app)?;
            cp.forall_intro_many(&l, &[(2, tv0), (3, l0)], imp)?
        };
        let all_q = cp.list_ind(&na.nl, tv0, q_pred, q_nil, q_cons)?;
        let q_xs = cp.forall_elim(&l, all_q, vxs)?;
        let all_xs = cp.forall_intro(&l, 4, l0, q_xs)?;
        cp.disch_many(&l, &[h_nil, h_cons], all_xs)
    })?;

    Ok(ProofCombinatorHashes {
        na,
        opt_some_inj,
        opt_some_neq_none,
        is_sum_rep_def,
        is_sum_rep_unfold,
        sum_bij,
        inl_def,
        inl_unfold,
        inr_def,
        inr_unfold,
        sum_case_def,
        sum_case_unfold,
        sum_case_inl,
        sum_case_inr,
        sum_inl_inj,
        sum_inr_inj,
        sum_inl_neq_inr,
        sum_cases,
        sum_ind,
        monotone_def,
        monotone_unfold,
        fix_lfp_def,
        fix_lfp_unfold,
        fix_lfp_ind,
        fix_lfp_intro,
        fix_lfp_inv,
        nat_zero_lt_suc,
        nat_bounded_ind,
        list_bounded_ind,
    })
}

/// Re-export `C_NAT_ADD`, `C_NAT_MUL`, `C_NAT_MOD`, `C_REP_OPT`, `C_SOME` check anchor.
pub const _PROOF_COMBINATORS_ID_RANGE: (u32, u32) = (0x3016_0000, 0x3016_FFFF);

#[allow(dead_code)]
fn _keep_imports_used() {
    let _ = (C_NAT_ADD, C_NAT_MUL, C_NAT_MOD, C_REP_OPT, C_SOME, C_NAT_LE, C_NAT_LT);
}
