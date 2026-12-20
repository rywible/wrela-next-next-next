//! Higher-order logic combinators, `Unit`, `Pair`, classical logic, and proof builder utilities.
//!
//! Every constant is introduced conservatively via `ProofOp::DefConst`, every
//! type (`Unit`, `Pair`) via witnessed `ProofOp::DefType`, and every theorem
//! uses only `ALLOWED_FOUNDATIONAL_AXIOMS` (`HOL_CHOICE`, `HOL_ETA` where
//! classical/extensional reasoning is needed; zero axioms for intuitionistic
//! core connectives).

use std::collections::HashMap;
use std::ops::{Deref, DerefMut};

use archive_prelude::{admit_prelude, PreludeHashes};
use holw_core::core::{Core, CoreError};
use holw_core::hol::{
    ConstSig, FoundationalAxiomKind, HolArena, HolError, ProofOp, TermId, TermKind, TypeId,
};
use holw_core::holb::hash_thm_concl;
use holw_core::relation::Relationship;
use holw_core::sha256::Hash;
use holw_sdk::{mk_c_and, mk_c_imp, mk_c_true, ProofBuilder, C_AND, C_IMP, C_TRUE};

// Dedicated constant & type ID block for `archive/theories/src/logic.rs` (`0x3000_0000..0x3000_00FF`).
pub const C_FORALL: u32 = 0x3000_0001;
pub const C_FALSE: u32 = 0x3000_0002;
pub const C_NOT: u32 = 0x3000_0003;
pub const C_OR: u32 = 0x3000_0004;
pub const C_EXISTS: u32 = 0x3000_0005;
pub const C_COND: u32 = 0x3000_0006;

pub const TY_UNIT: u32 = 0x3000_0010;
pub const C_ABS_UNIT: u32 = 0x3000_0011;
pub const C_REP_UNIT: u32 = 0x3000_0012;
pub const C_UNIT_VAL: u32 = 0x3000_0013;

pub const C_MK_PAIR_REP: u32 = 0x3000_0020;
pub const C_IS_PAIR_REP: u32 = 0x3000_0021;
pub const TY_PAIR: u32 = 0x3000_0022;
pub const C_ABS_PAIR: u32 = 0x3000_0023;
pub const C_REP_PAIR: u32 = 0x3000_0024;
pub const C_PAIR: u32 = 0x3000_0025;
pub const C_FST: u32 = 0x3000_0026;
pub const C_SND: u32 = 0x3000_0027;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Step {
    pub id: u32,
    pub concl: TermId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TypeBijectionHashes {
    pub abs_rep_fn: Hash,
    pub rep_abs_fn: Hash,
    pub abs_rep: Hash,
    pub rep_abs: Hash,
    pub rep_prop: Hash,
    pub rep_inj: Hash,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LogicHashes {
    pub prelude: PreludeHashes,
    pub and_t_t: Hash,
    pub and_elim_l: Hash,
    pub and_elim_r: Hash,
    pub imp_eq: Hash,
    pub imp_unfold: Hash,
    pub eq_refl_true: Hash,

    pub forall_def: Hash,
    pub forall_unfold: Hash,
    pub false_def: Hash,
    pub false_elim: Hash,
    pub not_def: Hash,
    pub not_unfold: Hash,
    pub not_false: Hash,
    pub not_true_eq_false: Hash,
    pub not_t_eq: Hash,
    pub not_f_eq: Hash,
    pub and_tt_eq: Hash,
    pub and_tf_eq: Hash,
    pub and_ft_eq: Hash,
    pub and_ff_eq: Hash,

    pub or_def: Hash,
    pub or_unfold: Hash,
    pub or_intro_l: Hash,
    pub or_intro_r: Hash,
    pub or_elim: Hash,
    pub or_tt_eq: Hash,
    pub or_tf_eq: Hash,
    pub or_ft_eq: Hash,
    pub or_ff_eq: Hash,

    pub exists_def: Hash,
    pub exists_unfold: Hash,
    pub exists_intro: Hash,
    pub exists_elim: Hash,

    pub choice_thm: Hash,
    pub cond_def: Hash,
    pub cond_unfold: Hash,
    pub cond_true: Hash,
    pub cond_false: Hash,
    pub excluded_middle: Hash,
    pub bool_cases: Hash,
    pub bool_ind: Hash,
    pub not_forall: Hash,
    pub fun_ext: Hash,

    pub prim_and_eq: Hash,
    pub prim_imp_eq: Hash,
    pub prim_false_eq: Hash,
    pub prim_not_eq: Hash,
    pub prim_forall_eq: Hash,

    pub unit_bij: TypeBijectionHashes,
    pub unit_val_def: Hash,
    pub unit_unique: Hash,

    pub mk_pair_rep_def: Hash,
    pub mk_pair_rep_unfold: Hash,
    pub is_pair_rep_def: Hash,
    pub is_pair_rep_unfold: Hash,
    pub pair_bij: TypeBijectionHashes,
    pub pair_def: Hash,
    pub pair_unfold: Hash,
    pub fst_def: Hash,
    pub fst_unfold: Hash,
    pub snd_def: Hash,
    pub snd_unfold: Hash,
    pub pair_inj: Hash,
    pub fst_pair: Hash,
    pub snd_pair: Hash,
    pub pair_surj: Hash,
    pub pair_eq_iff: Hash,
    pub pair_cases: Hash,
}

// ============================================================================
// Term & Type Helpers
// ============================================================================

pub struct TheoryArena {
    pub arena: HolArena,
    pub consts: HashMap<u32, ConstSig>,
    pub type_arities: HashMap<u32, u16>,
}

impl Default for TheoryArena {
    fn default() -> Self {
        Self::new()
    }
}

impl TheoryArena {
    pub fn new() -> Self {
        Self {
            arena: HolArena::new(),
            consts: HashMap::new(),
            type_arities: HashMap::new(),
        }
    }

    pub fn type_of_mut(&mut self, t: TermId) -> Result<TypeId, HolError> {
        let mut cache = HashMap::new();
        infer_term_type(&mut self.arena, &self.consts, &mut cache, t)
    }
}

impl Deref for TheoryArena {
    type Target = HolArena;
    fn deref(&self) -> &Self::Target {
        &self.arena
    }
}

impl DerefMut for TheoryArena {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.arena
    }
}

pub fn infer_term_type(
    arena: &mut HolArena,
    extra_consts: &HashMap<u32, ConstSig>,
    cache: &mut HashMap<TermId, TypeId>,
    t: TermId,
) -> Result<TypeId, HolError> {
    if let Some(&ty) = cache.get(&t) {
        return Ok(ty);
    }
    let kind = arena.terms.get(t)?.clone();
    let ty = match kind {
        TermKind::BVar(_, ty) | TermKind::FVar(_, ty) => ty,
        TermKind::U32Lit(_) => arena.ty_u32(),
        TermKind::U64Lit(_) => arena.ty_u64(),
        TermKind::BytesLit(_) => arena.ty_bytes(),
        TermKind::HashLit(_) => arena.ty_hash(),
        TermKind::OutcomeLit(_) => arena.ty_outcome(),
        TermKind::Const(id, args) => {
            let sig = arena
                .const_sig(id)
                .or_else(|| extra_consts.get(&id).copied())
                .ok_or(HolError::UnknownConst(id))?;
            if args.len() != sig.ty_arity as usize {
                return Err(HolError::ConstTypeArityMismatch {
                    id,
                    expected: sig.ty_arity,
                    got: args.len(),
                });
            }
            if args.is_empty() {
                sig.ty
            } else {
                let subst: Vec<(u16, TypeId)> = args
                    .into_iter()
                    .enumerate()
                    .map(|(i, ty)| (i as u16, ty))
                    .collect();
                arena.subst_type_map(sig.ty, &subst)?
            }
        }
        TermKind::Abs(dom, body) => {
            let cod = infer_term_type(arena, extra_consts, cache, body)?;
            arena.ty_fun(dom, cod)
        }
        TermKind::App(f, a) => {
            let fty = infer_term_type(arena, extra_consts, cache, f)?;
            let (dom, cod) = arena.dest_fun(fty)?;
            let aty = infer_term_type(arena, extra_consts, cache, a)?;
            if dom != aty {
                return Err(HolError::TypeMismatch);
            }
            cod
        }
    };
    cache.insert(t, ty);
    Ok(ty)
}

pub fn register_prelude_sigs(arena: &mut TheoryArena) {
    let b = arena.ty_bool();
    let bb = arena.ty_fun(b, b);
    let bbb = arena.ty_fun(b, bb);
    arena
        .consts
        .entry(C_TRUE)
        .or_insert(ConstSig { ty_arity: 0, ty: b });
    arena
        .consts
        .entry(C_AND)
        .or_insert(ConstSig { ty_arity: 0, ty: bbb });
    arena
        .consts
        .entry(C_IMP)
        .or_insert(ConstSig { ty_arity: 0, ty: bbb });
}

pub fn register_logic_sigs(arena: &mut TheoryArena) {
    register_prelude_sigs(arena);
    let b = arena.ty_bool();
    let bb = arena.ty_fun(b, b);
    let bbb = arena.ty_fun(b, bb);
    let tv0 = arena.ty_var(0);
    let tv1 = arena.ty_var(1);
    let p0 = arena.ty_fun(tv0, b);
    let p0_b = arena.ty_fun(p0, b);
    let cond_ty = {
        let a_a = arena.ty_fun(tv0, tv0);
        let a_a_a = arena.ty_fun(tv0, a_a);
        arena.ty_fun(b, a_a_a)
    };
    arena.consts.entry(C_FORALL).or_insert(ConstSig {
        ty_arity: 1,
        ty: p0_b,
    });
    arena
        .consts
        .entry(C_FALSE)
        .or_insert(ConstSig { ty_arity: 0, ty: b });
    arena
        .consts
        .entry(C_NOT)
        .or_insert(ConstSig { ty_arity: 0, ty: bb });
    arena
        .consts
        .entry(C_OR)
        .or_insert(ConstSig { ty_arity: 0, ty: bbb });
    arena.consts.entry(C_EXISTS).or_insert(ConstSig {
        ty_arity: 1,
        ty: p0_b,
    });
    arena.consts.entry(C_COND).or_insert(ConstSig {
        ty_arity: 1,
        ty: cond_ty,
    });

    // Unit
    arena.type_arities.entry(TY_UNIT).or_insert(0);
    let ty_u = ty_unit(arena);
    let b_u = arena.ty_fun(b, ty_u);
    let u_b = arena.ty_fun(ty_u, b);
    arena
        .consts
        .entry(C_ABS_UNIT)
        .or_insert(ConstSig { ty_arity: 0, ty: b_u });
    arena
        .consts
        .entry(C_REP_UNIT)
        .or_insert(ConstSig { ty_arity: 0, ty: u_b });
    arena
        .consts
        .entry(C_UNIT_VAL)
        .or_insert(ConstSig { ty_arity: 0, ty: ty_u });

    // Pair
    arena.type_arities.entry(TY_PAIR).or_insert(2);
    let pair_rep_ty = {
        let t1_b = arena.ty_fun(tv1, b);
        arena.ty_fun(tv0, t1_b)
    };
    let mk_pair_rep_ty = {
        let t1_r = arena.ty_fun(tv1, pair_rep_ty);
        arena.ty_fun(tv0, t1_r)
    };
    let is_pair_rep_ty = arena.ty_fun(pair_rep_ty, b);
    let ty_p = ty_pair(arena, tv0, tv1);
    let abs_p_ty = arena.ty_fun(pair_rep_ty, ty_p);
    let rep_p_ty = arena.ty_fun(ty_p, pair_rep_ty);
    let pair_ty = {
        let t1_p = arena.ty_fun(tv1, ty_p);
        arena.ty_fun(tv0, t1_p)
    };
    let fst_ty = arena.ty_fun(ty_p, tv0);
    let snd_ty = arena.ty_fun(ty_p, tv1);
    arena.consts.entry(C_MK_PAIR_REP).or_insert(ConstSig {
        ty_arity: 2,
        ty: mk_pair_rep_ty,
    });
    arena.consts.entry(C_IS_PAIR_REP).or_insert(ConstSig {
        ty_arity: 2,
        ty: is_pair_rep_ty,
    });
    arena.consts.entry(C_ABS_PAIR).or_insert(ConstSig {
        ty_arity: 2,
        ty: abs_p_ty,
    });
    arena.consts.entry(C_REP_PAIR).or_insert(ConstSig {
        ty_arity: 2,
        ty: rep_p_ty,
    });
    arena.consts.entry(C_PAIR).or_insert(ConstSig {
        ty_arity: 2,
        ty: pair_ty,
    });
    arena.consts.entry(C_FST).or_insert(ConstSig {
        ty_arity: 2,
        ty: fst_ty,
    });
    arena.consts.entry(C_SND).or_insert(ConstSig {
        ty_arity: 2,
        ty: snd_ty,
    });
}

pub fn ty_unit(arena: &mut HolArena) -> TypeId {
    arena.ty_app(TY_UNIT, Vec::new())
}

pub fn ty_pair(arena: &mut HolArena, a: TypeId, b: TypeId) -> TypeId {
    arena.ty_app(TY_PAIR, vec![a, b])
}

pub fn mk_lam(arena: &mut HolArena, var_id: u32, var_ty: TypeId, body: TermId) -> TermId {
    let ab = arena.abstract_fvar(body, var_id, var_ty, 0);
    arena.mk_abs(var_ty, ab)
}

pub fn mk_lam_many(arena: &mut HolArena, vars: &[(u32, TypeId)], mut body: TermId) -> TermId {
    for &(id, ty) in vars.iter().rev() {
        body = mk_lam(arena, id, ty, body);
    }
    body
}

pub fn mk_forall_many(arena: &mut HolArena, vars: &[(u32, TypeId)], mut body: TermId) -> TermId {
    for &(id, ty) in vars.iter().rev() {
        body = mk_c_forall(arena, id, ty, body);
    }
    body
}

pub fn mk_exists_many(arena: &mut HolArena, vars: &[(u32, TypeId)], mut body: TermId) -> TermId {
    for &(id, ty) in vars.iter().rev() {
        body = mk_c_exists(arena, id, ty, body);
    }
    body
}

pub fn mk_app2(arena: &mut HolArena, f: TermId, a: TermId, b: TermId) -> TermId {
    let fa = arena.mk_app(f, a);
    arena.mk_app(fa, b)
}

pub fn mk_app3(arena: &mut HolArena, f: TermId, a: TermId, b: TermId, c: TermId) -> TermId {
    let fab = mk_app2(arena, f, a, b);
    arena.mk_app(fab, c)
}

pub fn mk_app_many(arena: &mut HolArena, mut f: TermId, args: &[TermId]) -> TermId {
    for &a in args {
        f = arena.mk_app(f, a);
    }
    f
}

pub fn mk_c_false(arena: &mut HolArena) -> TermId {
    arena.mk_const0(C_FALSE)
}

pub fn mk_c_not(arena: &mut HolArena, p: TermId) -> TermId {
    let c = arena.mk_const0(C_NOT);
    arena.mk_app(c, p)
}

pub fn mk_c_or(arena: &mut HolArena, p: TermId, q: TermId) -> TermId {
    let c = arena.mk_const0(C_OR);
    mk_app2(arena, c, p, q)
}

pub fn mk_c_forall_pred(arena: &mut HolArena, ty: TypeId, pred: TermId) -> TermId {
    let c = arena.mk_const(C_FORALL, vec![ty]);
    arena.mk_app(c, pred)
}

pub fn mk_c_forall(arena: &mut HolArena, var_id: u32, var_ty: TypeId, body: TermId) -> TermId {
    let lam = mk_lam(arena, var_id, var_ty, body);
    mk_c_forall_pred(arena, var_ty, lam)
}

pub fn mk_c_exists_pred(arena: &mut HolArena, ty: TypeId, pred: TermId) -> TermId {
    let c = arena.mk_const(C_EXISTS, vec![ty]);
    arena.mk_app(c, pred)
}

pub fn mk_c_exists(arena: &mut HolArena, var_id: u32, var_ty: TypeId, body: TermId) -> TermId {
    let lam = mk_lam(arena, var_id, var_ty, body);
    mk_c_exists_pred(arena, var_ty, lam)
}

pub fn mk_c_cond(arena: &mut HolArena, ty: TypeId, b: TermId, t: TermId, e: TermId) -> TermId {
    let c = arena.mk_const(C_COND, vec![ty]);
    mk_app3(arena, c, b, t, e)
}

pub fn mk_unit_val(arena: &mut HolArena) -> TermId {
    arena.mk_const0(C_UNIT_VAL)
}

pub fn mk_pair(
    arena: &mut HolArena,
    ty_a: TypeId,
    ty_b: TypeId,
    a: TermId,
    b: TermId,
) -> TermId {
    let c = arena.mk_const(C_PAIR, vec![ty_a, ty_b]);
    mk_app2(arena, c, a, b)
}

pub fn mk_fst(arena: &mut HolArena, ty_a: TypeId, ty_b: TypeId, p: TermId) -> TermId {
    let c = arena.mk_const(C_FST, vec![ty_a, ty_b]);
    arena.mk_app(c, p)
}

pub fn mk_snd(arena: &mut HolArena, ty_a: TypeId, ty_b: TypeId, p: TermId) -> TermId {
    let c = arena.mk_const(C_SND, vec![ty_a, ty_b]);
    arena.mk_app(c, p)
}

pub fn instantiate_bvar(arena: &mut HolArena, t: TermId, target: u32, arg: TermId) -> TermId {
    if arena.terms.bvar_depth(t) <= target {
        return t;
    }
    match arena.terms.get(t).ok().cloned() {
        Some(TermKind::BVar(i, ty)) => {
            if i == target {
                arg
            } else {
                arena.mk_bvar(i - 1, ty)
            }
        }
        Some(TermKind::App(f, a)) => {
            let nf = instantiate_bvar(arena, f, target, arg);
            let na = instantiate_bvar(arena, a, target, arg);
            if nf == f && na == a {
                t
            } else {
                arena.mk_app(nf, na)
            }
        }
        Some(TermKind::Abs(bty, b)) => {
            let nb = instantiate_bvar(arena, b, target + 1, arg);
            if nb == b {
                t
            } else {
                arena.mk_abs(bty, nb)
            }
        }
        _ => t,
    }
}

pub fn subst_ty_in_term(
    arena: &mut HolArena,
    t: TermId,
    subst: &[(u16, TypeId)],
) -> Result<TermId, HolError> {
    if subst.is_empty() || arena.terms.max_tyvar(t) < 0 {
        return Ok(t);
    }
    match arena.terms.get(t)?.clone() {
        TermKind::BVar(i, ty) => {
            let n = arena.subst_type_map(ty, subst)?;
            Ok(if n == ty { t } else { arena.mk_bvar(i, n) })
        }
        TermKind::FVar(id, ty) => {
            let n = arena.subst_type_map(ty, subst)?;
            Ok(if n == ty { t } else { arena.mk_fvar(id, n) })
        }
        TermKind::Const(id, args) => {
            let mut ch = false;
            let mut na = Vec::with_capacity(args.len());
            for a in args {
                let q = arena.subst_type_map(a, subst)?;
                ch |= q != a;
                na.push(q);
            }
            Ok(if ch { arena.mk_const(id, na) } else { t })
        }
        TermKind::App(f, a) => {
            let nf = subst_ty_in_term(arena, f, subst)?;
            let na = subst_ty_in_term(arena, a, subst)?;
            Ok(if nf == f && na == a {
                t
            } else {
                arena.mk_app(nf, na)
            })
        }
        TermKind::Abs(ty, b) => {
            let nty = arena.subst_type_map(ty, subst)?;
            let nb = subst_ty_in_term(arena, b, subst)?;
            Ok(if nty == ty && nb == b {
                t
            } else {
                arena.mk_abs(nty, nb)
            })
        }
        _ => Ok(t),
    }
}

pub fn subst_fvars_in_term(
    arena: &mut HolArena,
    t: TermId,
    subst: &[(u32, TypeId, TermId)],
) -> TermId {
    if subst.is_empty() || !arena.terms.has_fvar(t) {
        return t;
    }
    match arena.terms.get(t).ok().cloned() {
        Some(TermKind::FVar(id, ty)) => subst
            .iter()
            .find(|&&(k, kt, _)| k == id && kt == ty)
            .map_or(t, |&(_, _, r)| r),
        Some(TermKind::App(f, a)) => {
            let nf = subst_fvars_in_term(arena, f, subst);
            let na = subst_fvars_in_term(arena, a, subst);
            if nf == f && na == a {
                t
            } else {
                arena.mk_app(nf, na)
            }
        }
        Some(TermKind::Abs(ty, b)) => {
            let nb = subst_fvars_in_term(arena, b, subst);
            if nb == b {
                t
            } else {
                arena.mk_abs(ty, nb)
            }
        }
        _ => t,
    }
}

pub fn dest_app(arena: &HolArena, t: TermId) -> Result<(TermId, TermId), HolError> {
    match *arena.terms.get(t)? {
        TermKind::App(f, a) => Ok((f, a)),
        _ => Err(HolError::NotApplication),
    }
}

pub fn dest_binop_const(
    arena: &HolArena,
    t: TermId,
    const_id: u32,
) -> Result<(TermId, TermId), HolError> {
    let (fa, b) = dest_app(arena, t)?;
    let (c, a) = dest_app(arena, fa)?;
    match arena.terms.get(c)? {
        TermKind::Const(id, _) if *id == const_id => Ok((a, b)),
        _ => Err(HolError::TermMismatch),
    }
}

pub fn dest_quant_const(
    arena: &HolArena,
    t: TermId,
    const_id: u32,
) -> Result<(TypeId, TermId), HolError> {
    let (c, pred) = dest_app(arena, t)?;
    match arena.terms.get(c)? {
        TermKind::Const(id, args) if *id == const_id && args.len() == 1 => Ok((args[0], pred)),
        _ => Err(HolError::TermMismatch),
    }
}

// ============================================================================
// Proof Context (`TheoryProof`) — tracks conclusions & caches `RefThm`
// ============================================================================

pub struct TheoryProof<'a> {
    pb: ProofBuilder<'a>,
    consts: &'a HashMap<u32, ConstSig>,
    type_cache: HashMap<TermId, TypeId>,
    ref_cache: HashMap<Hash, Step>,
    refl_cache: HashMap<TermId, Step>,
}

impl<'a> TheoryProof<'a> {
    pub fn new(ta: &'a mut TheoryArena) -> Self {
        Self {
            pb: ProofBuilder::new(&mut ta.arena),
            consts: &ta.consts,
            type_cache: HashMap::new(),
            ref_cache: HashMap::new(),
            refl_cache: HashMap::new(),
        }
    }

    fn type_of_term(&mut self, t: TermId) -> Result<TypeId, HolError> {
        infer_term_type(self.pb.arena_mut(), self.consts, &mut self.type_cache, t)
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

    pub fn encode_holb(&self) -> Result<Vec<u8>, HolError> {
        self.pb.encode_holb()
    }

    pub fn raw_emit(&mut self, op: ProofOp, concl: TermId) -> Step {
        let id = self.pb.emit(op);
        Step { id, concl }
    }

    pub fn ref_thm_concl(&mut self, hash: Hash, concl: TermId) -> Step {
        if let Some(&s) = self.ref_cache.get(&hash) {
            return s;
        }
        let id = self.pb.ref_thm(hash);
        let step = Step { id, concl };
        self.ref_cache.insert(hash, step);
        step
    }

    pub fn refl(&mut self, t: TermId) -> Step {
        if let Some(&s) = self.refl_cache.get(&t) {
            return s;
        }
        let ty = self
            .type_of_term(t)
            .expect("TheoryProof::refl well-typed term");
        let concl = self.pb.arena_mut().mk_eq_typed(ty, t, t);
        let id = self.pb.refl(t);
        let step = Step { id, concl };
        self.refl_cache.insert(t, step);
        step
    }

    pub fn trans(&mut self, s1: Step, s2: Step) -> Step {
        let (ty1, l1, r1) = self.pb.arena().dest_eq(s1.concl).expect("trans lhs eq");
        let (ty2, l2, r2) = self.pb.arena().dest_eq(s2.concl).expect("trans rhs eq");
        assert_eq!(ty1, ty2, "trans type mismatch");
        assert_eq!(r1, l2, "trans middle term mismatch");
        let concl = self.pb.arena_mut().mk_eq_typed(ty1, l1, r2);
        let id = self.pb.trans(s1.id, s2.id);
        Step { id, concl }
    }

    pub fn sym(&mut self, eq: Step) -> Step {
        let (ty, l, r) = self.pb.arena().dest_eq(eq.concl).expect("sym eq");
        let eq_c = self.pb.arena_mut().mk_eq_const(ty);
        let r_eq = self.refl(eq_c);
        let c1 = self.mk_comb(r_eq, eq);
        let r_l = self.refl(l);
        let c2 = self.mk_comb(c1, r_l);
        let out = self.eq_mp(c2, r_l);
        debug_assert_eq!(out.concl, self.pb.arena_mut().mk_eq_typed(ty, r, l));
        out
    }

    pub fn mk_comb(&mut self, sf: Step, sa: Step) -> Step {
        let (fty, f, g) = self.pb.arena().dest_eq(sf.concl).expect("mk_comb f eq");
        let (aty, x, y) = self.pb.arena().dest_eq(sa.concl).expect("mk_comb a eq");
        let (dom, cod) = self.pb.arena().dest_fun(fty).expect("mk_comb fun");
        assert_eq!(dom, aty, "mk_comb dom mismatch");
        let fx = self.pb.arena_mut().mk_app(f, x);
        let gy = self.pb.arena_mut().mk_app(g, y);
        let concl = self.pb.arena_mut().mk_eq_typed(cod, fx, gy);
        let id = self.pb.mk_comb(sf.id, sa.id);
        Step { id, concl }
    }

    pub fn app_eq(&mut self, f: TermId, eq: Step) -> Step {
        let rf = self.refl(f);
        self.mk_comb(rf, eq)
    }

    pub fn app2_eq(&mut self, f: TermId, eq1: Step, eq2: Step) -> Step {
        let rf = self.refl(f);
        let c1 = self.mk_comb(rf, eq1);
        self.mk_comb(c1, eq2)
    }

    pub fn app_many_eq(&mut self, f: TermId, eqs: &[Step]) -> Step {
        let mut cur = self.refl(f);
        for &eq in eqs {
            cur = self.mk_comb(cur, eq);
        }
        cur
    }

    pub fn trans_chain(&mut self, steps: &[Step]) -> Step {
        let mut iter = steps.iter().copied();
        let mut cur = iter.next().expect("trans_chain non-empty");
        for s in iter {
            cur = self.trans(cur, s);
        }
        cur
    }

    pub fn beta_n(&mut self, abs_tm: TermId, args: &[TermId]) -> Step {
        let (&first, rest) = args.split_first().expect("beta_n non-empty");
        let mut cur = self.beta(abs_tm, first);
        for &arg in rest {
            let (_, _, mid) = self.pb.arena().dest_eq(cur.concl).expect("beta_n eq");
            let r = self.refl(arg);
            let comb = self.mk_comb(cur, r);
            let b = self.beta(mid, arg);
            cur = self.trans(comb, b);
        }
        cur
    }

    pub fn mp_many(&mut self, l: &LogicHashes, mut th: Step, args: &[Step]) -> Step {
        for &a in args {
            th = self.mp(l, th, a);
        }
        th
    }

    pub fn disch_many(&mut self, l: &LogicHashes, hyps: &[TermId], mut body: Step) -> Step {
        for &hyp in hyps.iter().rev() {
            body = self.disch(l, hyp, body);
        }
        body
    }

    pub fn forall_intro_many(
        &mut self,
        l: &LogicHashes,
        vars: &[(u32, TypeId)],
        mut body: Step,
    ) -> Step {
        for &(id, ty) in vars.iter().rev() {
            body = self.forall_intro(l, id, ty, body);
        }
        body
    }

    pub fn forall_elim_many(&mut self, l: &LogicHashes, mut th: Step, args: &[TermId]) -> Step {
        for &arg in args {
            th = self.forall_elim(l, th, arg);
        }
        th
    }

    pub fn abs(&mut self, fvar_id: u32, ty: TypeId, thm: Step) -> Step {
        let (eq_ty, l, r) = self.pb.arena().dest_eq(thm.concl).expect("abs eq");
        let al = mk_lam(self.pb.arena_mut(), fvar_id, ty, l);
        let ar = mk_lam(self.pb.arena_mut(), fvar_id, ty, r);
        let fty = self.pb.arena_mut().ty_fun(ty, eq_ty);
        let concl = self.pb.arena_mut().mk_eq_typed(fty, al, ar);
        let id = self.pb.abs(fvar_id, ty, thm.id);
        Step { id, concl }
    }

    pub fn beta(&mut self, abs_tm: TermId, arg: TermId) -> Step {
        let TermKind::Abs(_, body) = *self.pb.arena().terms.get(abs_tm).expect("beta abs") else {
            panic!("beta expects abstraction");
        };
        let abs_ty = self
            .type_of_term(abs_tm)
            .expect("beta abs ty");
        let (_, cod) = self.pb.arena().dest_fun(abs_ty).expect("beta fun");
        let lhs = self.pb.arena_mut().mk_app(abs_tm, arg);
        let rhs = instantiate_bvar(self.pb.arena_mut(), body, 0, arg);
        let concl = self.pb.arena_mut().mk_eq_typed(cod, lhs, rhs);
        let id = self.pb.beta(abs_tm, arg);
        Step { id, concl }
    }

    pub fn assume(&mut self, p: TermId) -> Step {
        let id = self.pb.assume(p);
        Step { id, concl: p }
    }

    pub fn eq_mp(&mut self, eq_thm: Step, p_thm: Step) -> Step {
        let (ty, p, q) = self.pb.arena().dest_eq(eq_thm.concl).expect("eq_mp eq");
        assert_eq!(ty, self.pb.arena().ty_bool(), "eq_mp not bool");
        assert_eq!(p, p_thm.concl, "eq_mp lhs mismatch");
        let id = self.pb.eq_mp(eq_thm.id, p_thm.id);
        Step { id, concl: q }
    }

    pub fn eq_mp_rev(&mut self, eq_thm: Step, q_thm: Step) -> Step {
        let s = self.sym(eq_thm);
        self.eq_mp(s, q_thm)
    }

    pub fn deduct(&mut self, a: Step, b: Step) -> Step {
        let ty_b = self.pb.arena().ty_bool();
        let concl = self.pb.arena_mut().mk_eq_typed(ty_b, a.concl, b.concl);
        let id = self.pb.deduct(a.id, b.id);
        Step { id, concl }
    }

    pub fn inst_type(&mut self, thm: Step, subst: Vec<(u16, TypeId)>) -> Step {
        let concl = subst_ty_in_term(self.pb.arena_mut(), thm.concl, &subst).expect("inst_type");
        let id = self.pb.inst_type(thm.id, subst);
        Step { id, concl }
    }

    pub fn inst_term(&mut self, thm: Step, subst: Vec<(u32, TypeId, TermId)>) -> Step {
        let concl = subst_fvars_in_term(self.pb.arena_mut(), thm.concl, &subst);
        let id = self.pb.inst_term(thm.id, subst);
        Step { id, concl }
    }

    pub fn def_const(&mut self, const_id: u32, ty_arity: u16, rhs: TermId) -> Step {
        let rhs_ty = self
            .type_of_term(rhs)
            .expect("def_const rhs ty");
        let ty_args = (0..ty_arity).map(|v| self.pb.arena_mut().ty_var(v)).collect();
        let lhs = self.pb.arena_mut().mk_const(const_id, ty_args);
        let concl = self.pb.arena_mut().mk_eq_typed(rhs_ty, lhs, rhs);
        let id = self.pb.def_const(const_id, ty_arity, rhs);
        Step { id, concl }
    }

    pub fn foundational_axiom(&mut self, kind: FoundationalAxiomKind, concl: TermId) -> Step {
        let id = self.pb.foundational_axiom(kind);
        Step { id, concl }
    }

    pub fn wasm_eval(
        &mut self,
        wasm_hash: Hash,
        input_bytes: Vec<u8>,
        fuel: u64,
        concl: TermId,
    ) -> Step {
        let id = self.pb.wasm_eval(wasm_hash, input_bytes, fuel);
        Step { id, concl }
    }

    pub fn wasm_bytes(&mut self, module_hash: Hash, concl: TermId) -> Step {
        let id = self.pb.wasm_bytes(module_hash);
        Step { id, concl }
    }

    pub fn wasm_step_refl(
        &mut self,
        module_hash: Hash,
        func_idx: u32,
        start_pc: u32,
        end_pc: u32,
        concl: TermId,
    ) -> Step {
        let id = self.pb.wasm_step_refl(module_hash, func_idx, start_pc, end_pc);
        Step { id, concl }
    }

    /// Leibniz rewrite: from `eq_ab : a = b` and a lambda `ctx = \x. body[x]`, derive `body[a] = body[b]`.
    pub fn rewrite_ctx(&mut self, ctx_abs: TermId, eq_ab: Step) -> Step {
        let (_, a, b) = self.pb.arena().dest_eq(eq_ab.concl).expect("rewrite_ctx eq");
        let c = self.app_eq(ctx_abs, eq_ab);
        let ba = self.beta(ctx_abs, a);
        let bb = self.beta(ctx_abs, b);
        let ba_sym = self.sym(ba);
        let t1 = self.trans(ba_sym, c);
        self.trans(t1, bb)
    }

    /// Derive `body[b]` from `eq_ab : a = b` and `th_a : body[a]`.
    pub fn subst_thm(&mut self, var_id: u32, var_ty: TypeId, template: TermId, eq_ab: Step, th_a: Step) -> Step {
        let ctx = mk_lam(self.pb.arena_mut(), var_id, var_ty, template);
        let eq_body = self.rewrite_ctx(ctx, eq_ab);
        self.eq_mp(eq_body, th_a)
    }

    /// Unfold a curried `DefConst` `C = \x1 ... xk. body` on concrete arguments `[a1, ..., ak]`
    /// to derive `C a1 ... ak = body[a1, ..., ak]`.
    pub fn unfold_const_app(&mut self, def_step: Step, args: &[TermId]) -> Step {
        let mut cur = def_step;
        for &arg in args {
            let r_arg = self.refl(arg);
            let comb = self.mk_comb(cur, r_arg);
            let (_, _, rhs) = self.pb.arena().dest_eq(comb.concl).expect("unfold comb eq");
            let (abs_tm, _) = dest_app(self.pb.arena(), rhs).expect("unfold beta app");
            let b = self.beta(abs_tm, arg);
            cur = self.trans(comb, b);
        }
        cur
    }

    // ---- Fast Logic Tactics (using `LogicHashes`) ----

    pub fn truth(&mut self, l: &LogicHashes) -> Step {
        let c = mk_c_true(self.pb.arena_mut());
        self.ref_thm_concl(l.prelude.refs.truth, c)
    }

    pub fn imp_true_thm(&mut self, l: &LogicHashes) -> Step {
        let b = self.pb.arena().ty_bool();
        let p = self.pb.arena_mut().mk_fvar(0, b);
        let ct = mk_c_true(self.pb.arena_mut());
        let lhs = mk_c_imp(self.pb.arena_mut(), ct, p);
        let concl = self.pb.arena_mut().mk_eq_typed(b, lhs, p);
        self.ref_thm_concl(l.prelude.refs.imp_true, concl)
    }

    pub fn mp(&mut self, l: &LogicHashes, th_imp: Step, th_p: Step) -> Step {
        let (p, q) = dest_binop_const(self.pb.arena(), th_imp.concl, C_IMP).expect("mp imp");
        assert_eq!(p, th_p.concl, "mp antecedent mismatch");
        let truth = self.truth(l);
        let p_eq_t = self.deduct(th_p, truth);
        let c_imp = self.pb.arena_mut().mk_const0(C_IMP);
        let rq = self.refl(q);
        let imp_eq = self.app2_eq(c_imp, p_eq_t, rq);
        let imp_t_q = self.eq_mp(imp_eq, th_imp);
        let it = self.imp_true_thm(l);
        let b = self.pb.arena().ty_bool();
        let it_q = self.inst_term(it, vec![(0, b, q)]);
        self.eq_mp(it_q, imp_t_q)
    }

    pub fn conj(&mut self, l: &LogicHashes, th_p: Step, th_q: Step) -> Step {
        let truth = self.truth(l);
        let t_eq_p = self.deduct(truth, th_p);
        let t_eq_q = self.deduct(truth, th_q);
        let c_and = self.pb.arena_mut().mk_const0(C_AND);
        let eq_and = self.app2_eq(c_and, t_eq_p, t_eq_q);
        let ct = mk_c_true(self.pb.arena_mut());
        let and_tt_tm = mk_c_and(self.pb.arena_mut(), ct, ct);
        let th_tt = self.ref_thm_concl(l.and_t_t, and_tt_tm);
        self.eq_mp(eq_and, th_tt)
    }

    pub fn conj_l(&mut self, l: &LogicHashes, th_and: Step) -> Step {
        let (p, q) = dest_binop_const(self.pb.arena(), th_and.concl, C_AND).expect("conj_l and");
        let b = self.pb.arena().ty_bool();
        let vp = self.pb.arena_mut().mk_fvar(0, b);
        let vq = self.pb.arena_mut().mk_fvar(1, b);
        let apq = mk_c_and(self.pb.arena_mut(), vp, vq);
        let schema = mk_c_imp(self.pb.arena_mut(), apq, vp);
        let r = self.ref_thm_concl(l.and_elim_l, schema);
        let inst = self.inst_term(r, vec![(0, b, p), (1, b, q)]);
        self.mp(l, inst, th_and)
    }

    pub fn conj_r(&mut self, l: &LogicHashes, th_and: Step) -> Step {
        let (p, q) = dest_binop_const(self.pb.arena(), th_and.concl, C_AND).expect("conj_r and");
        let b = self.pb.arena().ty_bool();
        let vp = self.pb.arena_mut().mk_fvar(0, b);
        let vq = self.pb.arena_mut().mk_fvar(1, b);
        let apq = mk_c_and(self.pb.arena_mut(), vp, vq);
        let schema = mk_c_imp(self.pb.arena_mut(), apq, vq);
        let r = self.ref_thm_concl(l.and_elim_r, schema);
        let inst = self.inst_term(r, vec![(0, b, p), (1, b, q)]);
        self.mp(l, inst, th_and)
    }

    pub fn disch(&mut self, l: &LogicHashes, hyp_p: TermId, th_q: Step) -> Step {
        let q = th_q.concl;
        let a_p = self.assume(hyp_p);
        let th_and = self.conj(l, a_p, th_q);
        let and_pq = mk_c_and(self.pb.arena_mut(), hyp_p, q);
        let a_and = self.assume(and_pq);
        let th_p = self.conj_l(l, a_and);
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
        let imp_eq = self.ref_thm_concl(l.imp_eq, schema);
        let inst = self.inst_term(imp_eq, vec![(0, b, hyp_p), (1, b, q)]);
        self.eq_mp(inst, eq)
    }

    pub fn forall_unfold_step(&mut self, l: &LogicHashes, ty: TypeId, pred: TermId) -> Step {
        let tv0 = self.pb.arena_mut().ty_var(0);
        let b = self.pb.arena().ty_bool();
        let pty = self.pb.arena_mut().ty_fun(tv0, b);
        let vp = self.pb.arena_mut().mk_fvar(0, pty);
        let lhs = mk_c_forall_pred(self.pb.arena_mut(), tv0, vp);
        let ct = mk_c_true(self.pb.arena_mut());
        let abs_t = self.pb.arena_mut().mk_abs(tv0, ct);
        let rhs = self.pb.arena_mut().mk_eq_typed(pty, vp, abs_t);
        let schema = self.pb.arena_mut().mk_eq_typed(b, lhs, rhs);
        let r = self.ref_thm_concl(l.forall_unfold, schema);
        let it = self.inst_type(r, vec![(0, ty)]);
        let pty_c = self.pb.arena_mut().ty_fun(ty, b);
        self.inst_term(it, vec![(0, pty_c, pred)])
    }

    pub fn forall_intro(&mut self, l: &LogicHashes, fvar_id: u32, var_ty: TypeId, body_thm: Step) -> Step {
        let truth = self.truth(l);
        let eq_t = self.deduct(body_thm, truth);
        let abs_eq = self.abs(fvar_id, var_ty, eq_t);
        let (_, pred, _) = self.pb.arena().dest_eq(abs_eq.concl).expect("forall_intro abs_eq");
        let unf = self.forall_unfold_step(l, var_ty, pred);
        self.eq_mp_rev(unf, abs_eq)
    }

    pub fn forall_elim_pred(&mut self, l: &LogicHashes, th_all: Step, arg: TermId) -> Step {
        let (ty, pred) = dest_quant_const(self.pb.arena(), th_all.concl, C_FORALL).expect("forall_elim");
        let unf = self.forall_unfold_step(l, ty, pred);
        let pred_eq = self.eq_mp(unf, th_all);
        let r_arg = self.refl(arg);
        let app_eq = self.mk_comb(pred_eq, r_arg);
        let (_, _, rhs) = self.pb.arena().dest_eq(app_eq.concl).expect("forall_elim rhs");
        let (abs_t, _) = dest_app(self.pb.arena(), rhs).expect("forall_elim abs_t");
        let b_rhs = self.beta(abs_t, arg);
        let p_arg_eq_t = self.trans(app_eq, b_rhs);
        let truth = self.truth(l);
        self.eq_mp_rev(p_arg_eq_t, truth)
    }

    pub fn forall_elim(&mut self, l: &LogicHashes, th_all: Step, arg: TermId) -> Step {
        let p_arg = self.forall_elim_pred(l, th_all, arg);
        if let Ok((pred, _)) = dest_app(self.pb.arena(), p_arg.concl) {
            if matches!(self.pb.arena().terms.get(pred), Ok(TermKind::Abs(_, _))) {
                let b = self.beta(pred, arg);
                return self.eq_mp(b, p_arg);
            }
        }
        p_arg
    }

    pub fn false_elim(&mut self, l: &LogicHashes, th_false: Step, target: TermId) -> Step {
        let b = self.pb.arena().ty_bool();
        let vp = self.pb.arena_mut().mk_fvar(0, b);
        let cf = mk_c_false(self.pb.arena_mut());
        let schema = mk_c_imp(self.pb.arena_mut(), cf, vp);
        let r = self.ref_thm_concl(l.false_elim, schema);
        let inst = self.inst_term(r, vec![(0, b, target)]);
        self.mp(l, inst, th_false)
    }

    pub fn not_unfold_step(&mut self, l: &LogicHashes, p: TermId) -> Step {
        let b = self.pb.arena().ty_bool();
        let vp = self.pb.arena_mut().mk_fvar(0, b);
        let lhs = mk_c_not(self.pb.arena_mut(), vp);
        let cf = mk_c_false(self.pb.arena_mut());
        let rhs = mk_c_imp(self.pb.arena_mut(), vp, cf);
        let schema = self.pb.arena_mut().mk_eq_typed(b, lhs, rhs);
        let r = self.ref_thm_concl(l.not_unfold, schema);
        self.inst_term(r, vec![(0, b, p)])
    }

    pub fn not_intro(&mut self, l: &LogicHashes, p: TermId, th_false: Step) -> Step {
        let imp = self.disch(l, p, th_false);
        let unf = self.not_unfold_step(l, p);
        self.eq_mp_rev(unf, imp)
    }

    pub fn not_elim(&mut self, l: &LogicHashes, th_not_p: Step, th_p: Step) -> Step {
        let p = th_p.concl;
        let unf = self.not_unfold_step(l, p);
        let imp = self.eq_mp(unf, th_not_p);
        self.mp(l, imp, th_p)
    }

    pub fn or_intro_l(&mut self, l: &LogicHashes, th_p: Step, q: TermId) -> Step {
        let b = self.pb.arena().ty_bool();
        let vp = self.pb.arena_mut().mk_fvar(0, b);
        let vq = self.pb.arena_mut().mk_fvar(1, b);
        let or_pq = mk_c_or(self.pb.arena_mut(), vp, vq);
        let schema = mk_c_imp(self.pb.arena_mut(), vp, or_pq);
        let r = self.ref_thm_concl(l.or_intro_l, schema);
        let inst = self.inst_term(r, vec![(0, b, th_p.concl), (1, b, q)]);
        self.mp(l, inst, th_p)
    }

    pub fn or_intro_r(&mut self, l: &LogicHashes, p: TermId, th_q: Step) -> Step {
        let b = self.pb.arena().ty_bool();
        let vp = self.pb.arena_mut().mk_fvar(0, b);
        let vq = self.pb.arena_mut().mk_fvar(1, b);
        let or_pq = mk_c_or(self.pb.arena_mut(), vp, vq);
        let schema = mk_c_imp(self.pb.arena_mut(), vq, or_pq);
        let r = self.ref_thm_concl(l.or_intro_r, schema);
        let inst = self.inst_term(r, vec![(0, b, p), (1, b, th_q.concl)]);
        self.mp(l, inst, th_q)
    }

    pub fn or_elim(&mut self, l: &LogicHashes, th_or: Step, th_pr: Step, th_qr: Step) -> Step {
        let (p, q) = dest_binop_const(self.pb.arena(), th_or.concl, C_OR).expect("or_elim or");
        let (_, r_tm) = dest_binop_const(self.pb.arena(), th_pr.concl, C_IMP).expect("or_elim pr");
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
        let r = self.ref_thm_concl(l.or_elim, schema);
        let inst = self.inst_term(r, vec![(0, b, p), (1, b, q), (2, b, r_tm)]);
        let s1 = self.mp(l, inst, th_or);
        let s2 = self.mp(l, s1, th_pr);
        self.mp(l, s2, th_qr)
    }

    pub fn exists_intro(
        &mut self,
        l: &LogicHashes,
        ty: TypeId,
        pred: TermId,
        witness: TermId,
        th_pw: Step,
    ) -> Step {
        let tv0 = self.pb.arena_mut().ty_var(0);
        let b = self.pb.arena().ty_bool();
        let pty = self.pb.arena_mut().ty_fun(tv0, b);
        let vp = self.pb.arena_mut().mk_fvar(0, pty);
        let vx = self.pb.arena_mut().mk_fvar(1, tv0);
        let px = self.pb.arena_mut().mk_app(vp, vx);
        let ex_p = mk_c_exists_pred(self.pb.arena_mut(), tv0, vp);
        let schema = mk_c_imp(self.pb.arena_mut(), px, ex_p);
        let r = self.ref_thm_concl(l.exists_intro, schema);
        let it = self.inst_type(r, vec![(0, ty)]);
        let pty_c = self.pb.arena_mut().ty_fun(ty, b);
        let inst = self.inst_term(it, vec![(0, pty_c, pred), (1, ty, witness)]);
        // If `pred` is a lambda and `th_pw` has the beta-reduced form, fold via beta.
        let p_w_app = self.pb.arena_mut().mk_app(pred, witness);
        let th_app = if th_pw.concl == p_w_app {
            th_pw
        } else {
            let b_eq = self.beta(pred, witness);
            self.eq_mp_rev(b_eq, th_pw)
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
    ) -> Step {
        let (ty, pred) = dest_quant_const(self.pb.arena(), th_ex.concl, C_EXISTS).expect("exists_elim");
        assert_eq!(ty, var_ty);
        let vx = self.pb.arena_mut().mk_fvar(fvar_id, ty);
        let px_app = self.pb.arena_mut().mk_app(pred, vx);
        let th_body = if matches!(self.pb.arena().terms.get(pred), Ok(TermKind::Abs(_, _))) {
            let b_eq = self.beta(pred, vx);
            let a_app = self.assume(px_app);
            let th_red = self.eq_mp(b_eq, a_app);
            let imp_red = self.disch(l, th_red.concl, th_q_from_px);
            let th_q = self.mp(l, imp_red, th_red);
            self.disch(l, px_app, th_q)
        } else {
            self.disch(l, px_app, th_q_from_px)
        };
        let all_imp = self.forall_intro(l, fvar_id, ty, th_body);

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
        let r = self.ref_thm_concl(l.exists_elim, schema);
        let it = self.inst_type(r, vec![(0, ty)]);
        let pty_c = self.pb.arena_mut().ty_fun(ty, b);
        let inst = self.inst_term(it, vec![(0, pty_c, pred), (1, b, th_q_from_px.concl)]);
        let s1 = self.mp(l, inst, th_ex);
        self.mp(l, s1, all_imp)
    }

    pub fn choice_inst(&mut self, l: &LogicHashes, ty: TypeId, pred: TermId, witness: TermId) -> Step {
        let tv0 = self.pb.arena_mut().ty_var(0);
        let b = self.pb.arena().ty_bool();
        let pty = self.pb.arena_mut().ty_fun(tv0, b);
        let vp = self.pb.arena_mut().mk_fvar(0, pty);
        let vx = self.pb.arena_mut().mk_fvar(1, tv0);
        let px = self.pb.arena_mut().mk_app(vp, vx);
        let ch = self.pb.arena_mut().mk_const(holw_core::hol::CONST_CHOICE, vec![tv0]);
        let cp = self.pb.arena_mut().mk_app(ch, vp);
        let pcp = self.pb.arena_mut().mk_app(vp, cp);
        let schema = mk_c_imp(self.pb.arena_mut(), px, pcp);
        let r = self.ref_thm_concl(l.choice_thm, schema);
        let it = self.inst_type(r, vec![(0, ty)]);
        let pty_c = self.pb.arena_mut().ty_fun(ty, b);
        self.inst_term(it, vec![(0, pty_c, pred), (1, ty, witness)])
    }

    pub fn cond_true_step(&mut self, l: &LogicHashes, ty: TypeId, t: TermId, e: TermId) -> Step {
        let tv0 = self.pb.arena_mut().ty_var(0);
        let ct = mk_c_true(self.pb.arena_mut());
        let vt = self.pb.arena_mut().mk_fvar(0, tv0);
        let ve = self.pb.arena_mut().mk_fvar(1, tv0);
        let lhs = mk_c_cond(self.pb.arena_mut(), tv0, ct, vt, ve);
        let schema = self.pb.arena_mut().mk_eq_typed(tv0, lhs, vt);
        let r = self.ref_thm_concl(l.cond_true, schema);
        let it = self.inst_type(r, vec![(0, ty)]);
        self.inst_term(it, vec![(0, ty, t), (1, ty, e)])
    }

    pub fn cond_false_step(&mut self, l: &LogicHashes, ty: TypeId, t: TermId, e: TermId) -> Step {
        let tv0 = self.pb.arena_mut().ty_var(0);
        let cf = mk_c_false(self.pb.arena_mut());
        let vt = self.pb.arena_mut().mk_fvar(0, tv0);
        let ve = self.pb.arena_mut().mk_fvar(1, tv0);
        let lhs = mk_c_cond(self.pb.arena_mut(), tv0, cf, vt, ve);
        let schema = self.pb.arena_mut().mk_eq_typed(tv0, lhs, ve);
        let r = self.ref_thm_concl(l.cond_false, schema);
        let it = self.inst_type(r, vec![(0, ty)]);
        self.inst_term(it, vec![(0, ty, t), (1, ty, e)])
    }

    pub fn fst_pair_step(
        &mut self,
        l: &LogicHashes,
        ty_a: TypeId,
        ty_b: TypeId,
        a: TermId,
        b: TermId,
    ) -> Step {
        let tv0 = self.pb.arena_mut().ty_var(0);
        let tv1 = self.pb.arena_mut().ty_var(1);
        let va = self.pb.arena_mut().mk_fvar(0, tv0);
        let vb = self.pb.arena_mut().mk_fvar(1, tv1);
        let pr = mk_pair(self.pb.arena_mut(), tv0, tv1, va, vb);
        let lhs = mk_fst(self.pb.arena_mut(), tv0, tv1, pr);
        let schema = self.pb.arena_mut().mk_eq_typed(tv0, lhs, va);
        let r = self.ref_thm_concl(l.fst_pair, schema);
        let it = self.inst_type(r, vec![(0, ty_a), (1, ty_b)]);
        self.inst_term(it, vec![(0, ty_a, a), (1, ty_b, b)])
    }

    pub fn snd_pair_step(
        &mut self,
        l: &LogicHashes,
        ty_a: TypeId,
        ty_b: TypeId,
        a: TermId,
        b: TermId,
    ) -> Step {
        let tv0 = self.pb.arena_mut().ty_var(0);
        let tv1 = self.pb.arena_mut().ty_var(1);
        let va = self.pb.arena_mut().mk_fvar(0, tv0);
        let vb = self.pb.arena_mut().mk_fvar(1, tv1);
        let pr = mk_pair(self.pb.arena_mut(), tv0, tv1, va, vb);
        let lhs = mk_snd(self.pb.arena_mut(), tv0, tv1, pr);
        let schema = self.pb.arena_mut().mk_eq_typed(tv1, lhs, vb);
        let r = self.ref_thm_concl(l.snd_pair, schema);
        let it = self.inst_type(r, vec![(0, ty_a), (1, ty_b)]);
        self.inst_term(it, vec![(0, ty_a, a), (1, ty_b, b)])
    }

    pub fn pair_inj_step(
        &mut self,
        l: &LogicHashes,
        ty_a: TypeId,
        ty_b: TypeId,
        eq_pairs: Step,
    ) -> Step {
        let (_, lhs_p, rhs_p) = self.pb.arena().dest_eq(eq_pairs.concl).expect("pair_inj eq");
        let (f1, b) = dest_app(self.pb.arena(), lhs_p).expect("pair_inj lhs");
        let (_, a) = dest_app(self.pb.arena(), f1).expect("pair_inj lhs a");
        let (f2, d) = dest_app(self.pb.arena(), rhs_p).expect("pair_inj rhs");
        let (_, c) = dest_app(self.pb.arena(), f2).expect("pair_inj rhs c");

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
        let r = self.ref_thm_concl(l.pair_inj, schema);
        let it = self.inst_type(r, vec![(0, ty_a), (1, ty_b)]);
        let inst = self.inst_term(it, vec![(0, ty_a, a), (1, ty_b, b), (2, ty_a, c), (3, ty_b, d)]);
        self.mp(l, inst, eq_pairs)
    }

    pub fn pair_surj_step(&mut self, l: &LogicHashes, ty_a: TypeId, ty_b: TypeId, p: TermId) -> Step {
        let tv0 = self.pb.arena_mut().ty_var(0);
        let tv1 = self.pb.arena_mut().ty_var(1);
        let tp = ty_pair(self.pb.arena_mut(), tv0, tv1);
        let vp = self.pb.arena_mut().mk_fvar(0, tp);
        let fp = mk_fst(self.pb.arena_mut(), tv0, tv1, vp);
        let sp = mk_snd(self.pb.arena_mut(), tv0, tv1, vp);
        let lhs = mk_pair(self.pb.arena_mut(), tv0, tv1, fp, sp);
        let schema = self.pb.arena_mut().mk_eq_typed(tp, lhs, vp);
        let r = self.ref_thm_concl(l.pair_surj, schema);
        let it = self.inst_type(r, vec![(0, ty_a), (1, ty_b)]);
        let tp_c = ty_pair(self.pb.arena_mut(), ty_a, ty_b);
        self.inst_term(it, vec![(0, tp_c, p)])
    }

    pub fn bool_ind_step(&mut self, l: &LogicHashes, pred: TermId, th_t: Step, th_f: Step) -> Step {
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
        let r = self.ref_thm_concl(l.bool_ind, schema);
        let inst = self.inst_term(r, vec![(0, bb, pred)]);
        let pt_c = self.pb.arena_mut().mk_app(pred, ct);
        let pf_c = self.pb.arena_mut().mk_app(pred, cf);
        let s_t = if th_t.concl == pt_c {
            th_t
        } else {
            let beq = self.beta(pred, ct);
            self.eq_mp_rev(beq, th_t)
        };
        let s_f = if th_f.concl == pf_c {
            th_f
        } else {
            let beq = self.beta(pred, cf);
            self.eq_mp_rev(beq, th_f)
        };
        let s1 = self.mp(l, inst, s_t);
        self.mp(l, s1, s_f)
    }

    pub fn pair_cases_step(
        &mut self,
        l: &LogicHashes,
        ty_a: TypeId,
        ty_b: TypeId,
        pred: TermId,
        th_ab: Step,
    ) -> Step {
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
        let r = self.ref_thm_concl(l.pair_cases, schema);
        let it = self.inst_type(r, vec![(0, ty_a), (1, ty_b)]);
        let tp_c = ty_pair(self.pb.arena_mut(), ty_a, ty_b);
        let pty_c = self.pb.arena_mut().ty_fun(tp_c, b);
        let inst = self.inst_term(it, vec![(0, pty_c, pred)]);
        self.mp(l, inst, th_ab)
    }
}

// ============================================================================
// Idempotent Admission Helpers (`DefConst` & Witnessed `DefType`)
// ============================================================================

pub fn admit_or_reuse_def_const(
    core: &mut Core,
    const_id: u32,
    ty_arity: u16,
    setup_sigs: impl Fn(&mut TheoryArena),
    build_rhs: impl Fn(&mut HolArena) -> TermId,
) -> Result<Hash, CoreError> {
    if core.kernel().arena().has_const(const_id) {
        let mut arena = TheoryArena::new();
        setup_sigs(&mut arena);
        let rhs = build_rhs(&mut arena);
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
    let rhs = build_rhs(&mut arena);
    let mut pb = ProofBuilder::new(&mut arena.arena);
    pb.def_const(const_id, ty_arity, rhs);
    let holb = pb.encode_holb()?;
    Ok(core.admit(&holb, Relationship::Theorem)?.thm_hash)
}

/// Admit a β-unfolded equation theorem `⊢ C x0 ... x_{k-1} = body[x0, ..., x_{k-1}]`
/// directly from `def_hash` (`⊢ C = \x0 ... x_{k-1}. body`).
pub fn admit_unfold_eq(
    core: &mut Core,
    const_id: u32,
    ty_arity: u16,
    def_hash: Hash,
    arg_tys_fn: impl Fn(&mut HolArena) -> Vec<TypeId>,
    setup_sigs: impl Fn(&mut TheoryArena),
    build_rhs: impl Fn(&mut HolArena) -> TermId,
) -> Result<Hash, CoreError> {
    let mut arena = TheoryArena::new();
    setup_sigs(&mut arena);
    let rhs = build_rhs(&mut arena);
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
    let mut tp = TheoryProof::new(&mut arena);
    let def_step = tp.ref_thm_concl(def_hash, def_concl);
    let _ = tp.unfold_const_app(def_step, &vars);
    let holb = tp.encode_holb()?;
    Ok(core.admit(&holb, Relationship::Theorem)?.thm_hash)
}

/// Admit a witnessed `DefType` plus its 4 standard pointwise bijection theorems:
/// - `abs_rep`: `⊢ abs (rep a) = a` (`a = FVar(0, NewTy)`)
/// - `rep_abs`: `⊢ pred r = (rep (abs r) = r)` (`r = FVar(0, RepTy)`)
/// - `rep_prop`: `⊢ pred (rep a)` (`a = FVar(0, NewTy)`)
/// - `rep_inj`: `⊢ IMP (rep a = rep b) (a = b)` (`a = FVar(0, NewTy), b = FVar(1, NewTy)`)
#[allow(clippy::too_many_arguments)]
pub fn admit_type_with_bijection(
    core: &mut Core,
    l: &LogicHashes,
    ty_id: u32,
    ty_arity: u16,
    abs_id: u32,
    rep_id: u32,
    setup_sigs: impl Fn(&mut TheoryArena),
    build_pred_and_rep_ty: impl Fn(&mut HolArena) -> (TermId, TypeId),
    build_witness: impl Fn(&mut TheoryProof<'_>) -> Step,
) -> Result<TypeBijectionHashes, CoreError> {
    let register_new = |arena: &mut TheoryArena| {
        setup_sigs(arena);
        let (_, rep_ty) = build_pred_and_rep_ty(arena);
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
    };

    // Compute canonical conclusions for abs_rep_fn and rep_abs_fn.
    let (abs_rep_fn_expected, rep_abs_fn_expected) = {
        let mut a = TheoryArena::new();
        register_new(&mut a);
        let (pred, rep_ty) = build_pred_and_rep_ty(&mut a);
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
        let mut tp = TheoryProof::new(&mut arena);
        let w = build_witness(&mut tp);
        let _ = tp.pb.def_type(ty_id, ty_arity, abs_id, rep_id, w.id);
        let holb = tp.encode_holb()?;
        core.admit(&holb, Relationship::Theorem)?.thm_hash
    };
    debug_assert_eq!(abs_rep_fn, abs_rep_fn_expected);

    // Admit rep_abs_fn into the ledger explicitly via RefThm(rep_abs_fn_expected).
    let rep_abs_fn = {
        let mut arena = HolArena::new();
        let mut pb = ProofBuilder::new(&mut arena);
        pb.ref_thm(rep_abs_fn_expected);
        let holb = pb.encode_holb()?;
        core.admit(&holb, Relationship::Theorem)?.thm_hash
    };
    debug_assert_eq!(rep_abs_fn, rep_abs_fn_expected);

    // 1. abs_rep: ⊢ abs (rep a) = a
    let abs_rep = {
        let mut arena = TheoryArena::new();
        register_new(&mut arena);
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

        let mut tp = TheoryProof::new(&mut arena);
        let fn_eq = tp.ref_thm_concl(abs_rep_fn, ar_concl);
        let ra = tp.refl(va);
        let comb = tp.mk_comb(fn_eq, ra);
        let b_lhs = tp.beta(ar_lhs, va);
        let b_rhs = tp.beta(ar_rhs, va);
        let b_lhs_s = tp.sym(b_lhs);
        let t1 = tp.trans(b_lhs_s, comb);
        let _ = tp.trans(t1, b_rhs);
        let holb = tp.encode_holb()?;
        core.admit(&holb, Relationship::Theorem)?.thm_hash
    };

    // 2. rep_abs: ⊢ pred r = (rep (abs r) = r)
    let rep_abs = {
        let mut arena = TheoryArena::new();
        register_new(&mut arena);
        let (pred, rep_ty) = build_pred_and_rep_ty(&mut arena);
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

        let mut tp = TheoryProof::new(&mut arena);
        let fn_eq = tp.ref_thm_concl(rep_abs_fn, ra_concl);
        let rr = tp.refl(vr);
        let comb = tp.mk_comb(fn_eq, rr);
        let b_lhs = tp.beta(ra_lhs, vr);
        let b_rhs = tp.beta(ra_rhs, vr);
        let b_lhs_s = tp.sym(b_lhs);
        let t1 = tp.trans(b_lhs_s, comb);
        let _ = tp.trans(t1, b_rhs);
        let holb = tp.encode_holb()?;
        core.admit(&holb, Relationship::Theorem)?.thm_hash
    };

    // 3. rep_prop: ⊢ pred (rep a)
    let rep_prop = {
        let mut arena = TheoryArena::new();
        register_new(&mut arena);
        let (pred, rep_ty) = build_pred_and_rep_ty(&mut arena);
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

        let mut tp = TheoryProof::new(&mut arena);
        let s_ar = tp.ref_thm_concl(abs_rep, abs_rep_concl);
        let s_ra = tp.ref_thm_concl(rep_abs, rep_abs_concl);
        let s_ra_inst = tp.inst_term(s_ra, vec![(0, rep_ty, rep_a)]);
        let eq_rep = tp.app_eq(rep_c, s_ar);
        let _ = tp.eq_mp_rev(s_ra_inst, eq_rep);
        let holb = tp.encode_holb()?;
        core.admit(&holb, Relationship::Theorem)?.thm_hash
    };

    // 4. rep_inj: ⊢ IMP (rep a = rep b) (a = b)
    let rep_inj = {
        let mut arena = TheoryArena::new();
        register_new(&mut arena);
        let (_, rep_ty) = build_pred_and_rep_ty(&mut arena);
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

        let mut tp = TheoryProof::new(&mut arena);
        let s_ar_a = tp.ref_thm_concl(abs_rep, abs_rep_concl);
        let s_ar_b = tp.inst_term(s_ar_a, vec![(0, new_ty, vb)]);
        let h = tp.assume(hyp);
        let abs_eq = tp.app_eq(abs_c, h);
        let a_eq_ar = tp.sym(s_ar_a);
        let t1 = tp.trans(a_eq_ar, abs_eq);
        let a_eq_b = tp.trans(t1, s_ar_b);
        let _ = tp.disch(l, hyp, a_eq_b);
        let holb = tp.encode_holb()?;
        core.admit(&holb, Relationship::Theorem)?.thm_hash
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

// ============================================================================
// Admitting the Logic Theory (`admit_logic`)
// ============================================================================

fn mk_forall_rhs(arena: &mut HolArena) -> TermId {
    let tv0 = arena.ty_var(0);
    let b = arena.ty_bool();
    let pty = arena.ty_fun(tv0, b);
    let vp = arena.mk_fvar(0, pty);
    let ct = mk_c_true(arena);
    let abs_t = arena.mk_abs(tv0, ct);
    let eq = arena.mk_eq_typed(pty, vp, abs_t);
    mk_lam(arena, 0, pty, eq)
}

fn mk_false_rhs(arena: &mut HolArena) -> TermId {
    let b = arena.ty_bool();
    let vp = arena.mk_fvar(0, b);
    mk_c_forall(arena, 0, b, vp)
}

fn mk_not_rhs(arena: &mut HolArena) -> TermId {
    let b = arena.ty_bool();
    let vp = arena.mk_fvar(0, b);
    let cf = mk_c_false(arena);
    let body = mk_c_imp(arena, vp, cf);
    mk_lam(arena, 0, b, body)
}

fn mk_or_rhs(arena: &mut HolArena) -> TermId {
    let b = arena.ty_bool();
    let vp = arena.mk_fvar(0, b);
    let vq = arena.mk_fvar(1, b);
    let vr = arena.mk_fvar(2, b);
    let pr = mk_c_imp(arena, vp, vr);
    let qr = mk_c_imp(arena, vq, vr);
    let qr_r = mk_c_imp(arena, qr, vr);
    let inner = mk_c_imp(arena, pr, qr_r);
    let all_r = mk_c_forall(arena, 2, b, inner);
    let lam_q = mk_lam(arena, 1, b, all_r);
    mk_lam(arena, 0, b, lam_q)
}

fn mk_exists_rhs(arena: &mut HolArena) -> TermId {
    let tv0 = arena.ty_var(0);
    let b = arena.ty_bool();
    let pty = arena.ty_fun(tv0, b);
    let vp = arena.mk_fvar(0, pty);
    let vq = arena.mk_fvar(1, b);
    let vx = arena.mk_fvar(2, tv0);
    let px = arena.mk_app(vp, vx);
    let px_q = mk_c_imp(arena, px, vq);
    let all_x = mk_c_forall(arena, 2, tv0, px_q);
    let outer = mk_c_imp(arena, all_x, vq);
    let all_q = mk_c_forall(arena, 1, b, outer);
    mk_lam(arena, 0, pty, all_q)
}

fn mk_cond_rhs(arena: &mut HolArena) -> TermId {
    let tv0 = arena.ty_var(0);
    let b = arena.ty_bool();
    let vb = arena.mk_fvar(0, b);
    let vt = arena.mk_fvar(1, tv0);
    let ve = arena.mk_fvar(2, tv0);
    let vx = arena.mk_fvar(3, tv0);
    let x_eq_t = arena.mk_eq_typed(tv0, vx, vt);
    let x_eq_e = arena.mk_eq_typed(tv0, vx, ve);
    let nb = mk_c_not(arena, vb);
    let c1 = mk_c_imp(arena, vb, x_eq_t);
    let c2 = mk_c_imp(arena, nb, x_eq_e);
    let body = mk_c_and(arena, c1, c2);
    let pred = mk_lam(arena, 3, tv0, body);
    let ch = arena.mk_const(holw_core::hol::CONST_CHOICE, vec![tv0]);
    let res = arena.mk_app(ch, pred);
    let l_e = mk_lam(arena, 2, tv0, res);
    let l_t = mk_lam(arena, 1, tv0, l_e);
    mk_lam(arena, 0, b, l_t)
}

fn mk_pair_rep_rhs(arena: &mut HolArena) -> TermId {
    let tv0 = arena.ty_var(0);
    let tv1 = arena.ty_var(1);
    let va = arena.mk_fvar(0, tv0);
    let vb = arena.mk_fvar(1, tv1);
    let vx = arena.mk_fvar(2, tv0);
    let vy = arena.mk_fvar(3, tv1);
    let xa = arena.mk_eq_typed(tv0, vx, va);
    let yb = arena.mk_eq_typed(tv1, vy, vb);
    let body = mk_c_and(arena, xa, yb);
    let ly = mk_lam(arena, 3, tv1, body);
    let lx = mk_lam(arena, 2, tv0, ly);
    let lb = mk_lam(arena, 1, tv1, lx);
    mk_lam(arena, 0, tv0, lb)
}

fn mk_is_pair_rep_rhs(arena: &mut HolArena) -> TermId {
    let tv0 = arena.ty_var(0);
    let tv1 = arena.ty_var(1);
    let b = arena.ty_bool();
    let t1_b = arena.ty_fun(tv1, b);
    let rep_ty = arena.ty_fun(tv0, t1_b);
    let vp = arena.mk_fvar(0, rep_ty);
    let va = arena.mk_fvar(1, tv0);
    let vb = arena.mk_fvar(2, tv1);
    let mk_c = arena.mk_const(C_MK_PAIR_REP, vec![tv0, tv1]);
    let mab = mk_app2(arena, mk_c, va, vb);
    let eq = arena.mk_eq_typed(rep_ty, vp, mab);
    let ex_b = mk_c_exists(arena, 2, tv1, eq);
    let ex_a = mk_c_exists(arena, 1, tv0, ex_b);
    mk_lam(arena, 0, rep_ty, ex_a)
}

fn mk_pair_rhs(arena: &mut HolArena) -> TermId {
    let tv0 = arena.ty_var(0);
    let tv1 = arena.ty_var(1);
    let va = arena.mk_fvar(0, tv0);
    let vb = arena.mk_fvar(1, tv1);
    let mk_c = arena.mk_const(C_MK_PAIR_REP, vec![tv0, tv1]);
    let rep = mk_app2(arena, mk_c, va, vb);
    let abs_c = arena.mk_const(C_ABS_PAIR, vec![tv0, tv1]);
    let body = arena.mk_app(abs_c, rep);
    let lb = mk_lam(arena, 1, tv1, body);
    mk_lam(arena, 0, tv0, lb)
}

fn mk_fst_rhs(arena: &mut HolArena) -> TermId {
    let tv0 = arena.ty_var(0);
    let tv1 = arena.ty_var(1);
    let tp = ty_pair(arena, tv0, tv1);
    let vp = arena.mk_fvar(0, tp);
    let va = arena.mk_fvar(1, tv0);
    let vb = arena.mk_fvar(2, tv1);
    let pr = mk_pair(arena, tv0, tv1, va, vb);
    let eq = arena.mk_eq_typed(tp, vp, pr);
    let ex_b = mk_c_exists(arena, 2, tv1, eq);
    let pred = mk_lam(arena, 1, tv0, ex_b);
    let ch = arena.mk_const(holw_core::hol::CONST_CHOICE, vec![tv0]);
    let body = arena.mk_app(ch, pred);
    mk_lam(arena, 0, tp, body)
}

fn mk_snd_rhs(arena: &mut HolArena) -> TermId {
    let tv0 = arena.ty_var(0);
    let tv1 = arena.ty_var(1);
    let tp = ty_pair(arena, tv0, tv1);
    let vp = arena.mk_fvar(0, tp);
    let vb = arena.mk_fvar(1, tv1);
    let va = arena.mk_fvar(2, tv0);
    let pr = mk_pair(arena, tv0, tv1, va, vb);
    let eq = arena.mk_eq_typed(tp, vp, pr);
    let ex_a = mk_c_exists(arena, 2, tv0, eq);
    let pred = mk_lam(arena, 1, tv1, ex_a);
    let ch = arena.mk_const(holw_core::hol::CONST_CHOICE, vec![tv1]);
    let body = arena.mk_app(ch, pred);
    mk_lam(arena, 0, tp, body)
}

pub fn admit_logic(core: &mut Core) -> Result<LogicHashes, CoreError> {
    let prelude = admit_prelude(core)?;
    let z = [0u8; 32];
    let zb = TypeBijectionHashes {
        abs_rep_fn: z,
        rep_abs_fn: z,
        abs_rep: z,
        rep_abs: z,
        rep_prop: z,
        rep_inj: z,
    };
    let mut h = LogicHashes {
        prelude,
        and_t_t: z,
        and_elim_l: z,
        and_elim_r: z,
        imp_eq: z,
        imp_unfold: z,
        eq_refl_true: z,
        forall_def: z,
        forall_unfold: z,
        false_def: z,
        false_elim: z,
        not_def: z,
        not_unfold: z,
        not_false: z,
        not_true_eq_false: z,
        not_t_eq: z,
        not_f_eq: z,
        and_tt_eq: z,
        and_tf_eq: z,
        and_ft_eq: z,
        and_ff_eq: z,
        or_def: z,
        or_unfold: z,
        or_intro_l: z,
        or_intro_r: z,
        or_elim: z,
        or_tt_eq: z,
        or_tf_eq: z,
        or_ft_eq: z,
        or_ff_eq: z,
        exists_def: z,
        exists_unfold: z,
        exists_intro: z,
        exists_elim: z,
        choice_thm: z,
        cond_def: z,
        cond_unfold: z,
        cond_true: z,
        cond_false: z,
        excluded_middle: z,
        bool_cases: z,
        bool_ind: z,
        not_forall: z,
        fun_ext: z,
        prim_and_eq: z,
        prim_imp_eq: z,
        prim_false_eq: z,
        prim_not_eq: z,
        prim_forall_eq: z,
        unit_bij: zb,
        unit_val_def: z,
        unit_unique: z,
        mk_pair_rep_def: z,
        mk_pair_rep_unfold: z,
        is_pair_rep_def: z,
        is_pair_rep_unfold: z,
        pair_bij: zb,
        pair_def: z,
        pair_unfold: z,
        fst_def: z,
        fst_unfold: z,
        snd_def: z,
        snd_unfold: z,
        pair_inj: z,
        fst_pair: z,
        snd_pair: z,
        pair_surj: z,
        pair_eq_iff: z,
        pair_cases: z,
    };

    // ---- 1. Fast Prelude Lemmas ----
    h.and_t_t = {
        let mut a = TheoryArena::new();
        register_prelude_sigs(&mut a);
        let ct = mk_c_true(&mut a);
        let mut pb = ProofBuilder::new(&mut a);
        let tr = pb.ref_thm(prelude.refs.truth);
        let ad = pb.ref_thm(prelude.refs.and_def);
        let _ = pb.conj(tr, ct, tr, ct, tr, ad);
        core.admit(&pb.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    h.imp_unfold = {
        let mut a = TheoryArena::new();
        register_prelude_sigs(&mut a);
        let b = a.ty_bool();
        let vp = a.mk_fvar(0, b);
        let vq = a.mk_fvar(1, b);
        let mut pb = ProofBuilder::new(&mut a);
        let id = pb.ref_thm(prelude.refs.imp_def);
        let _ = pb.unfold_imp(id, vp, vq);
        core.admit(&pb.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    h.imp_eq = {
        let mut a = TheoryArena::new();
        register_prelude_sigs(&mut a);
        let b = a.ty_bool();
        let vp = a.mk_fvar(0, b);
        let vq = a.mk_fvar(1, b);
        let imp_pq = mk_c_imp(&mut a, vp, vq);
        let mut pb = ProofBuilder::new(&mut a);
        let id = pb.ref_thm(prelude.refs.imp_def);
        let unf = pb.unfold_imp(id, vp, vq);
        let _ = pb.sym(unf, imp_pq, b);
        core.admit(&pb.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    h.and_elim_l = {
        let mut a = TheoryArena::new();
        register_prelude_sigs(&mut a);
        let b = a.ty_bool();
        let vp = a.mk_fvar(0, b);
        let vq = a.mk_fvar(1, b);
        let apq = mk_c_and(&mut a, vp, vq);
        let mut pb = ProofBuilder::new(&mut a);
        let tr = pb.ref_thm(prelude.refs.truth);
        let ad = pb.ref_thm(prelude.refs.and_def);
        let id = pb.ref_thm(prelude.refs.imp_def);
        let a_and = pb.assume(apq);
        let th_p = pb.conj_elim_l(a_and, vp, vq, tr, ad);
        let th_both = pb.conj(a_and, apq, th_p, vp, tr, ad);
        let apq_p = mk_c_and(pb.arena_mut(), apq, vp);
        let a_both = pb.assume(apq_p);
        let th_apq = pb.conj_elim_l(a_both, apq, vp, tr, ad);
        let eq = pb.deduct(th_both, th_apq);
        let unf = pb.unfold_imp(id, apq, vp);
        let imp_tm = mk_c_imp(pb.arena_mut(), apq, vp);
        let fold = pb.sym(unf, imp_tm, b);
        let _ = pb.eq_mp(fold, eq);
        core.admit(&pb.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    h.and_elim_r = {
        let mut a = TheoryArena::new();
        register_prelude_sigs(&mut a);
        let b = a.ty_bool();
        let vp = a.mk_fvar(0, b);
        let vq = a.mk_fvar(1, b);
        let apq = mk_c_and(&mut a, vp, vq);
        let mut pb = ProofBuilder::new(&mut a);
        let tr = pb.ref_thm(prelude.refs.truth);
        let ad = pb.ref_thm(prelude.refs.and_def);
        let id = pb.ref_thm(prelude.refs.imp_def);
        let a_and = pb.assume(apq);
        let th_q = pb.conj_elim_r(a_and, vp, vq, tr, ad);
        let th_both = pb.conj(a_and, apq, th_q, vq, tr, ad);
        let apq_q = mk_c_and(pb.arena_mut(), apq, vq);
        let a_both = pb.assume(apq_q);
        let th_apq = pb.conj_elim_l(a_both, apq, vq, tr, ad);
        let eq = pb.deduct(th_both, th_apq);
        let unf = pb.unfold_imp(id, apq, vq);
        let imp_tm = mk_c_imp(pb.arena_mut(), apq, vq);
        let fold = pb.sym(unf, imp_tm, b);
        let _ = pb.eq_mp(fold, eq);
        core.admit(&pb.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    h.eq_refl_true = {
        let mut a = TheoryArena::new();
        register_prelude_sigs(&mut a);
        let tv0 = a.ty_var(0);
        let vx = a.mk_fvar(0, tv0);
        let mut tp = TheoryProof::new(&mut a);
        let r = tp.refl(vx);
        let tr = tp.truth(&h);
        let _ = tp.deduct(r, tr);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // ---- 2. FORALL, FALSE, NOT, OR, EXISTS ----
    h.forall_def = admit_or_reuse_def_const(core, C_FORALL, 1, register_prelude_sigs, mk_forall_rhs)?;
    h.forall_unfold = admit_unfold_eq(
        core,
        C_FORALL,
        1,
        h.forall_def,
        |a| {
            let tv0 = a.ty_var(0);
            let b = a.ty_bool();
            vec![a.ty_fun(tv0, b)]
        },
        register_logic_sigs,
        mk_forall_rhs,
    )?;

    h.false_def = admit_or_reuse_def_const(core, C_FALSE, 0, register_logic_sigs, mk_false_rhs)?;
    h.false_elim = {
        let mut a = TheoryArena::new();
        register_logic_sigs(&mut a);
        let b = a.ty_bool();
        let vp = a.mk_fvar(0, b);
        let cf = mk_c_false(&mut a);
        let rhs = mk_false_rhs(&mut a);
        let f_def_concl = a.mk_eq_typed(b, cf, rhs);
        let mut tp = TheoryProof::new(&mut a);
        let f_def = tp.ref_thm_concl(h.false_def, f_def_concl);
        let a_f = tp.assume(cf);
        let all_p = tp.eq_mp(f_def, a_f);
        let th_p = tp.forall_elim(&h, all_p, vp);
        let _ = tp.disch(&h, cf, th_p);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    h.not_def = admit_or_reuse_def_const(core, C_NOT, 0, register_logic_sigs, mk_not_rhs)?;
    h.not_unfold = admit_unfold_eq(
        core,
        C_NOT,
        0,
        h.not_def,
        |a| vec![a.ty_bool()],
        register_logic_sigs,
        mk_not_rhs,
    )?;

    h.not_false = {
        let mut a = TheoryArena::new();
        register_logic_sigs(&mut a);
        let cf = mk_c_false(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let a_f = tp.assume(cf);
        let _ = tp.not_intro(&h, cf, a_f);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    h.not_true_eq_false = {
        let mut a = TheoryArena::new();
        register_logic_sigs(&mut a);
        let b = a.ty_bool();
        let ct = mk_c_true(&mut a);
        let cf = mk_c_false(&mut a);
        let teq = a.mk_eq_typed(b, ct, cf);
        let mut tp = TheoryProof::new(&mut a);
        let a_eq = tp.assume(teq);
        let tr = tp.truth(&h);
        let f = tp.eq_mp(a_eq, tr);
        let _ = tp.not_intro(&h, teq, f);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    h.not_t_eq = {
        let mut a = TheoryArena::new();
        register_logic_sigs(&mut a);
        let ct = mk_c_true(&mut a);
        let cf = mk_c_false(&mut a);
        let nt = mk_c_not(&mut a, ct);
        let mut tp = TheoryProof::new(&mut a);
        let a_nt = tp.assume(nt);
        let tr = tp.truth(&h);
        let d1 = tp.not_elim(&h, a_nt, tr);
        let a_f = tp.assume(cf);
        let d2 = tp.false_elim(&h, a_f, nt);
        let _ = tp.deduct(d2, d1);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    h.not_f_eq = {
        let mut a = TheoryArena::new();
        register_logic_sigs(&mut a);
        let cf = mk_c_false(&mut a);
        let nf = mk_c_not(&mut a, cf);
        let mut tp = TheoryProof::new(&mut a);
        let th_nf = tp.ref_thm_concl(h.not_false, nf);
        let tr = tp.truth(&h);
        let _ = tp.deduct(th_nf, tr);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // AND truth table equations
    h.and_tt_eq = {
        let mut a = TheoryArena::new();
        register_logic_sigs(&mut a);
        let ct = mk_c_true(&mut a);
        let att = mk_c_and(&mut a, ct, ct);
        let mut tp = TheoryProof::new(&mut a);
        let th_att = tp.ref_thm_concl(h.and_t_t, att);
        let tr = tp.truth(&h);
        let _ = tp.deduct(th_att, tr);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    let and_false_hashes: Vec<Hash> = [(true, false), (false, true), (false, false)]
        .into_iter()
        .map(|(b1_true, b2_true)| -> Result<Hash, CoreError> {
            let mut a = TheoryArena::new();
            register_logic_sigs(&mut a);
            let p1 = if b1_true { mk_c_true(&mut a) } else { mk_c_false(&mut a) };
            let p2 = if b2_true { mk_c_true(&mut a) } else { mk_c_false(&mut a) };
            let cf = mk_c_false(&mut a);
            let lhs = mk_c_and(&mut a, p1, p2);
            let mut tp = TheoryProof::new(&mut a);
            let a_lhs = tp.assume(lhs);
            let d1 = if !b1_true {
                tp.conj_l(&h, a_lhs)
            } else {
                tp.conj_r(&h, a_lhs)
            };
            let a_f = tp.assume(cf);
            let d2 = tp.false_elim(&h, a_f, lhs);
            let _ = tp.deduct(d2, d1);
            Ok(core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash)
        })
        .collect::<Result<_, _>>()?;
    h.and_tf_eq = and_false_hashes[0];
    h.and_ft_eq = and_false_hashes[1];
    h.and_ff_eq = and_false_hashes[2];

    // OR
    h.or_def = admit_or_reuse_def_const(core, C_OR, 0, register_logic_sigs, mk_or_rhs)?;
    h.or_unfold = admit_unfold_eq(
        core,
        C_OR,
        0,
        h.or_def,
        |a| vec![a.ty_bool(), a.ty_bool()],
        register_logic_sigs,
        mk_or_rhs,
    )?;

    let mk_or_unfold_schema = |a: &mut HolArena| {
        let b = a.ty_bool();
        let vp = a.mk_fvar(0, b);
        let vq = a.mk_fvar(1, b);
        let vr = a.mk_fvar(2, b);
        let pr = mk_c_imp(a, vp, vr);
        let qr = mk_c_imp(a, vq, vr);
        let qr_r = mk_c_imp(a, qr, vr);
        let inner = mk_c_imp(a, pr, qr_r);
        let rhs = mk_c_forall(a, 2, b, inner);
        let lhs = mk_c_or(a, vp, vq);
        a.mk_eq_typed(b, lhs, rhs)
    };

    h.or_intro_l = {
        let mut a = TheoryArena::new();
        register_logic_sigs(&mut a);
        let b = a.ty_bool();
        let vp = a.mk_fvar(0, b);
        let vq = a.mk_fvar(1, b);
        let vr = a.mk_fvar(2, b);
        let pr = mk_c_imp(&mut a, vp, vr);
        let qr = mk_c_imp(&mut a, vq, vr);
        let unf_concl = mk_or_unfold_schema(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let a_p = tp.assume(vp);
        let a_pr = tp.assume(pr);
        let th_r = tp.mp(&h, a_pr, a_p);
        let d1 = tp.disch(&h, qr, th_r);
        let d2 = tp.disch(&h, pr, d1);
        let all_r = tp.forall_intro(&h, 2, b, d2);
        let unf = tp.ref_thm_concl(h.or_unfold, unf_concl);
        let th_or = tp.eq_mp_rev(unf, all_r);
        let _ = tp.disch(&h, vp, th_or);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    h.or_intro_r = {
        let mut a = TheoryArena::new();
        register_logic_sigs(&mut a);
        let b = a.ty_bool();
        let vp = a.mk_fvar(0, b);
        let vq = a.mk_fvar(1, b);
        let vr = a.mk_fvar(2, b);
        let pr = mk_c_imp(&mut a, vp, vr);
        let qr = mk_c_imp(&mut a, vq, vr);
        let unf_concl = mk_or_unfold_schema(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let a_q = tp.assume(vq);
        let a_qr = tp.assume(qr);
        let th_r = tp.mp(&h, a_qr, a_q);
        let d1 = tp.disch(&h, qr, th_r);
        let d2 = tp.disch(&h, pr, d1);
        let all_r = tp.forall_intro(&h, 2, b, d2);
        let unf = tp.ref_thm_concl(h.or_unfold, unf_concl);
        let th_or = tp.eq_mp_rev(unf, all_r);
        let _ = tp.disch(&h, vq, th_or);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    h.or_elim = {
        let mut a = TheoryArena::new();
        register_logic_sigs(&mut a);
        let b = a.ty_bool();
        let vp = a.mk_fvar(0, b);
        let vq = a.mk_fvar(1, b);
        let vr = a.mk_fvar(2, b);
        let or_pq = mk_c_or(&mut a, vp, vq);
        let unf_concl = mk_or_unfold_schema(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let a_or = tp.assume(or_pq);
        let unf = tp.ref_thm_concl(h.or_unfold, unf_concl);
        let all_r = tp.eq_mp(unf, a_or);
        let body = tp.forall_elim(&h, all_r, vr);
        let _ = tp.disch(&h, or_pq, body);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    let or_true_hashes: Vec<Hash> = [(true, true), (true, false), (false, true)]
        .into_iter()
        .map(|(b1_true, b2_true)| -> Result<Hash, CoreError> {
            let mut a = TheoryArena::new();
            register_logic_sigs(&mut a);
            let p1 = if b1_true { mk_c_true(&mut a) } else { mk_c_false(&mut a) };
            let p2 = if b2_true { mk_c_true(&mut a) } else { mk_c_false(&mut a) };
            let mut tp = TheoryProof::new(&mut a);
            let tr = tp.truth(&h);
            let th_or = if b1_true {
                tp.or_intro_l(&h, tr, p2)
            } else {
                tp.or_intro_r(&h, p1, tr)
            };
            let _ = tp.deduct(th_or, tr);
            Ok(core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash)
        })
        .collect::<Result<_, _>>()?;
    h.or_tt_eq = or_true_hashes[0];
    h.or_tf_eq = or_true_hashes[1];
    h.or_ft_eq = or_true_hashes[2];

    h.or_ff_eq = {
        let mut a = TheoryArena::new();
        register_logic_sigs(&mut a);
        let cf = mk_c_false(&mut a);
        let lhs = mk_c_or(&mut a, cf, cf);
        let mut tp = TheoryProof::new(&mut a);
        let a_or = tp.assume(lhs);
        let a_f = tp.assume(cf);
        let f_imp_f = tp.disch(&h, cf, a_f);
        let d1 = tp.or_elim(&h, a_or, f_imp_f, f_imp_f);
        let d2 = tp.false_elim(&h, a_f, lhs);
        let _ = tp.deduct(d2, d1);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // EXISTS
    h.exists_def = admit_or_reuse_def_const(core, C_EXISTS, 1, register_logic_sigs, mk_exists_rhs)?;
    h.exists_unfold = admit_unfold_eq(
        core,
        C_EXISTS,
        1,
        h.exists_def,
        |a| {
            let tv0 = a.ty_var(0);
            let b = a.ty_bool();
            vec![a.ty_fun(tv0, b)]
        },
        register_logic_sigs,
        mk_exists_rhs,
    )?;

    let mk_exists_unfold_schema = |a: &mut HolArena| {
        let tv0 = a.ty_var(0);
        let b = a.ty_bool();
        let pty = a.ty_fun(tv0, b);
        let vp = a.mk_fvar(0, pty);
        let vq = a.mk_fvar(1, b);
        let vx = a.mk_fvar(2, tv0);
        let px = a.mk_app(vp, vx);
        let px_q = mk_c_imp(a, px, vq);
        let all_x = mk_c_forall(a, 2, tv0, px_q);
        let outer = mk_c_imp(a, all_x, vq);
        let rhs = mk_c_forall(a, 1, b, outer);
        let lhs = mk_c_exists_pred(a, tv0, vp);
        a.mk_eq_typed(b, lhs, rhs)
    };

    h.exists_intro = {
        let mut a = TheoryArena::new();
        register_logic_sigs(&mut a);
        let tv0 = a.ty_var(0);
        let b = a.ty_bool();
        let pty = a.ty_fun(tv0, b);
        let vp = a.mk_fvar(0, pty);
        let vx = a.mk_fvar(1, tv0);
        let vq = a.mk_fvar(2, b);
        let vy = a.mk_fvar(3, tv0);
        let px = a.mk_app(vp, vx);
        let py = a.mk_app(vp, vy);
        let py_q = mk_c_imp(&mut a, py, vq);
        let all_y = mk_c_forall(&mut a, 3, tv0, py_q);
        let unf_concl = mk_exists_unfold_schema(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let a_px = tp.assume(px);
        let a_all = tp.assume(all_y);
        let px_q = tp.forall_elim(&h, a_all, vx);
        let th_q = tp.mp(&h, px_q, a_px);
        let imp_q = tp.disch(&h, all_y, th_q);
        let all_q = tp.forall_intro(&h, 2, b, imp_q);
        let unf = tp.ref_thm_concl(h.exists_unfold, unf_concl);
        let th_ex = tp.eq_mp_rev(unf, all_q);
        let _ = tp.disch(&h, px, th_ex);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    h.exists_elim = {
        let mut a = TheoryArena::new();
        register_logic_sigs(&mut a);
        let tv0 = a.ty_var(0);
        let b = a.ty_bool();
        let pty = a.ty_fun(tv0, b);
        let vp = a.mk_fvar(0, pty);
        let vq = a.mk_fvar(1, b);
        let ex_p = mk_c_exists_pred(&mut a, tv0, vp);
        let unf_concl = mk_exists_unfold_schema(&mut a);
        let mut tp = TheoryProof::new(&mut a);
        let a_ex = tp.assume(ex_p);
        let unf = tp.ref_thm_concl(h.exists_unfold, unf_concl);
        let all_q = tp.eq_mp(unf, a_ex);
        let body = tp.forall_elim(&h, all_q, vq);
        let _ = tp.disch(&h, ex_p, body);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // ---- 3. Choice, COND, Classical Logic, FunExt ----
    h.choice_thm = {
        let mut a = TheoryArena::new();
        register_logic_sigs(&mut a);
        let tv0 = a.ty_var(0);
        let b = a.ty_bool();
        let pty = a.ty_fun(tv0, b);
        let vp = a.mk_fvar(0, pty);
        let vx = a.mk_fvar(1, tv0);
        let px = a.mk_app(vp, vx);
        let ch = a.mk_const(holw_core::hol::CONST_CHOICE, vec![tv0]);
        let cp = a.mk_app(ch, vp);
        let pcp = a.mk_app(vp, cp);
        let prim_concl = a.mk_imp(px, pcp);
        let mut tp = TheoryProof::new(&mut a);
        let ax = tp.foundational_axiom(FoundationalAxiomKind::HolChoice, prim_concl);
        let a_px = tp.assume(px);
        let id_pcp = tp.pb.mp_prim(ax.id, a_px.id, px, pcp);
        let th_pcp = Step { id: id_pcp, concl: pcp };
        let _ = tp.disch(&h, px, th_pcp);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    h.cond_def = admit_or_reuse_def_const(core, C_COND, 1, register_logic_sigs, mk_cond_rhs)?;
    h.cond_unfold = admit_unfold_eq(
        core,
        C_COND,
        1,
        h.cond_def,
        |a| {
            let tv0 = a.ty_var(0);
            vec![a.ty_bool(), tv0, tv0]
        },
        register_logic_sigs,
        mk_cond_rhs,
    )?;

    // COND TRUE t e = t
    h.cond_true = {
        let mut a = TheoryArena::new();
        register_logic_sigs(&mut a);
        let tv0 = a.ty_var(0);
        let b = a.ty_bool();
        let ct = mk_c_true(&mut a);
        let vb = a.mk_fvar(0, b);
        let vt = a.mk_fvar(1, tv0);
        let ve = a.mk_fvar(2, tv0);
        let vx = a.mk_fvar(3, tv0);
        let cond_unf_concl = {
            let lhs = mk_c_cond(&mut a, tv0, vb, vt, ve);
            let xt = a.mk_eq_typed(tv0, vx, vt);
            let xe = a.mk_eq_typed(tv0, vx, ve);
            let nb = mk_c_not(&mut a, vb);
            let c1 = mk_c_imp(&mut a, vb, xt);
            let c2 = mk_c_imp(&mut a, nb, xe);
            let body = mk_c_and(&mut a, c1, c2);
            let pred = mk_lam(&mut a, 3, tv0, body);
            let ch = a.mk_const(holw_core::hol::CONST_CHOICE, vec![tv0]);
            let rhs = a.mk_app(ch, pred);
            a.mk_eq_typed(tv0, lhs, rhs)
        };
        let vt0 = a.mk_fvar(0, tv0);
        let ve1 = a.mk_fvar(1, tv0);
        let mut tp = TheoryProof::new(&mut a);
        let unf_s = tp.ref_thm_concl(h.cond_unfold, cond_unf_concl);
        let unf = tp.inst_term(unf_s, vec![(0, b, ct), (1, tv0, vt0), (2, tv0, ve1)]);
        let (_, _, ch_pred) = tp.arena().dest_eq(unf.concl).expect("cond_true unf");
        let (_, pred) = dest_app(tp.arena(), ch_pred).expect("cond_true pred");

        // Show `pred vt0`
        let r_t = tp.refl(vt0);
        let imp1 = tp.disch(&h, ct, r_t);
        let not_t = mk_c_not(tp.arena_mut(), ct);
        let a_nt = tp.assume(not_t);
        let tr = tp.truth(&h);
        let f_th = tp.not_elim(&h, a_nt, tr);
        let t_eq_e = tp.arena_mut().mk_eq_typed(tv0, vt0, ve1);
        let imp2_body = tp.false_elim(&h, f_th, t_eq_e);
        let imp2 = tp.disch(&h, not_t, imp2_body);
        let both = tp.conj(&h, imp1, imp2);
        let b_w = tp.beta(pred, vt0);
        let pw = tp.eq_mp_rev(b_w, both);

        let ch_imp = tp.choice_inst(&h, tv0, pred, vt0);
        let p_ch = tp.mp(&h, ch_imp, pw);
        let b_ch = tp.beta(pred, ch_pred);
        let ch_both = tp.eq_mp(b_ch, p_ch);
        let ch_imp_t = tp.conj_l(&h, ch_both);
        let ch_eq_t = tp.mp(&h, ch_imp_t, tr);
        let _ = tp.trans(unf, ch_eq_t);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // COND FALSE t e = e
    h.cond_false = {
        let mut a = TheoryArena::new();
        register_logic_sigs(&mut a);
        let tv0 = a.ty_var(0);
        let b = a.ty_bool();
        let cf = mk_c_false(&mut a);
        let vb = a.mk_fvar(0, b);
        let vt = a.mk_fvar(1, tv0);
        let ve = a.mk_fvar(2, tv0);
        let vx = a.mk_fvar(3, tv0);
        let cond_unf_concl = {
            let lhs = mk_c_cond(&mut a, tv0, vb, vt, ve);
            let xt = a.mk_eq_typed(tv0, vx, vt);
            let xe = a.mk_eq_typed(tv0, vx, ve);
            let nb = mk_c_not(&mut a, vb);
            let c1 = mk_c_imp(&mut a, vb, xt);
            let c2 = mk_c_imp(&mut a, nb, xe);
            let body = mk_c_and(&mut a, c1, c2);
            let pred = mk_lam(&mut a, 3, tv0, body);
            let ch = a.mk_const(holw_core::hol::CONST_CHOICE, vec![tv0]);
            let rhs = a.mk_app(ch, pred);
            a.mk_eq_typed(tv0, lhs, rhs)
        };
        let vt0 = a.mk_fvar(0, tv0);
        let ve1 = a.mk_fvar(1, tv0);
        let mut tp = TheoryProof::new(&mut a);
        let unf_s = tp.ref_thm_concl(h.cond_unfold, cond_unf_concl);
        let unf = tp.inst_term(unf_s, vec![(0, b, cf), (1, tv0, vt0), (2, tv0, ve1)]);
        let (_, _, ch_pred) = tp.arena().dest_eq(unf.concl).expect("cond_false unf");
        let (_, pred) = dest_app(tp.arena(), ch_pred).expect("cond_false pred");

        let a_f = tp.assume(cf);
        let e_eq_t = tp.arena_mut().mk_eq_typed(tv0, ve1, vt0);
        let imp1_body = tp.false_elim(&h, a_f, e_eq_t);
        let imp1 = tp.disch(&h, cf, imp1_body);
        let r_e = tp.refl(ve1);
        let not_f = mk_c_not(tp.arena_mut(), cf);
        let imp2 = tp.disch(&h, not_f, r_e);
        let both = tp.conj(&h, imp1, imp2);
        let b_w = tp.beta(pred, ve1);
        let pw = tp.eq_mp_rev(b_w, both);

        let ch_imp = tp.choice_inst(&h, tv0, pred, ve1);
        let p_ch = tp.mp(&h, ch_imp, pw);
        let b_ch = tp.beta(pred, ch_pred);
        let ch_both = tp.eq_mp(b_ch, p_ch);
        let ch_imp_e = tp.conj_r(&h, ch_both);
        let th_nf = tp.ref_thm_concl(h.not_false, not_f);
        let ch_eq_e = tp.mp(&h, ch_imp_e, th_nf);
        let _ = tp.trans(unf, ch_eq_e);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // Diaconescu's theorem: `⊢ OR p (NOT p)` (FVar(0, Bool))
    h.excluded_middle = {
        let mut a = TheoryArena::new();
        register_logic_sigs(&mut a);
        let b = a.ty_bool();
        let vp = a.mk_fvar(0, b);
        let vx = a.mk_fvar(1, b);
        let ct = mk_c_true(&mut a);
        let cf = mk_c_false(&mut a);
        let x_eq_f = a.mk_eq_typed(b, vx, cf);
        let x_eq_t = a.mk_eq_typed(b, vx, ct);
        let u_body = mk_c_or(&mut a, x_eq_f, vp);
        let v_body = mk_c_or(&mut a, x_eq_t, vp);
        let u_pred = mk_lam(&mut a, 1, b, u_body);
        let v_pred = mk_lam(&mut a, 1, b, v_body);
        let ch_b = a.mk_const(holw_core::hol::CONST_CHOICE, vec![b]);
        let u_val = a.mk_app(ch_b, u_pred);
        let v_val = a.mk_app(ch_b, v_pred);
        let not_p = mk_c_not(&mut a, vp);
        let goal = mk_c_or(&mut a, vp, not_p);

        let mut tp = TheoryProof::new(&mut a);

        // 1. `(u = FALSE) ∨ p`
        let rf = tp.refl(cf);
        let u_f_red = tp.or_intro_l(&h, rf, vp);
        let b_uf = tp.beta(u_pred, cf);
        let u_f = tp.eq_mp_rev(b_uf, u_f_red);
        let ch_u = tp.choice_inst(&h, b, u_pred, cf);
        let u_u = tp.mp(&h, ch_u, u_f);
        let b_uu = tp.beta(u_pred, u_val);
        let or_u = tp.eq_mp(b_uu, u_u);

        // 2. `(v = TRUE) ∨ p`
        let rt = tp.refl(ct);
        let v_t_red = tp.or_intro_l(&h, rt, vp);
        let b_vt = tp.beta(v_pred, ct);
        let v_t = tp.eq_mp_rev(b_vt, v_t_red);
        let ch_v = tp.choice_inst(&h, b, v_pred, ct);
        let v_v = tp.mp(&h, ch_v, v_t);
        let b_vv = tp.beta(v_pred, v_val);
        let or_v = tp.eq_mp(b_vv, v_v);

        // 3. Under hyp `p`: `u = v`
        let a_p = tp.assume(vp);
        let ux_th = tp.or_intro_r(&h, x_eq_f, a_p);
        let vx_th = tp.or_intro_r(&h, x_eq_t, a_p);
        let uv_x = tp.deduct(ux_th, vx_th);
        let u_eq_v_pred = tp.abs(1, b, uv_x);
        let u_eq_v = tp.app_eq(ch_b, u_eq_v_pred);

        // 4. Case `u = FALSE` and `v = TRUE` => `NOT p` => `p ∨ NOT p`
        let u_eq_f_tm = tp.arena_mut().mk_eq_typed(b, u_val, cf);
        let v_eq_t_tm = tp.arena_mut().mk_eq_typed(b, v_val, ct);
        let a_uf = tp.assume(u_eq_f_tm);
        let a_vt = tp.assume(v_eq_t_tm);
        let t_eq_v = tp.sym(a_vt);
        let v_eq_u = tp.sym(u_eq_v);
        let t_eq_u = tp.trans(t_eq_v, v_eq_u);
        let t_eq_f = tp.trans(t_eq_u, a_uf);
        let tr = tp.truth(&h);
        let th_f = tp.eq_mp(t_eq_f, tr);
        let th_np = tp.not_intro(&h, vp, th_f);
        let g_from_uv = tp.or_intro_r(&h, vp, th_np);
        let imp_vt_g = tp.disch(&h, v_eq_t_tm, g_from_uv);

        let g_from_p = tp.or_intro_l(&h, a_p, not_p);
        let imp_p_g = tp.disch(&h, vp, g_from_p);

        let g_from_uf = tp.or_elim(&h, or_v, imp_vt_g, imp_p_g);
        let imp_uf_g = tp.disch(&h, u_eq_f_tm, g_from_uf);

        let res = tp.or_elim(&h, or_u, imp_uf_g, imp_p_g);
        debug_assert_eq!(res.concl, goal);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // `⊢ OR (b = TRUE) (b = FALSE)` (FVar(0, Bool))
    h.bool_cases = {
        let mut a = TheoryArena::new();
        register_logic_sigs(&mut a);
        let b = a.ty_bool();
        let vb = a.mk_fvar(0, b);
        let ct = mk_c_true(&mut a);
        let cf = mk_c_false(&mut a);
        let b_eq_t = a.mk_eq_typed(b, vb, ct);
        let b_eq_f = a.mk_eq_typed(b, vb, cf);
        let not_b = mk_c_not(&mut a, vb);
        let em_concl = mk_c_or(&mut a, vb, not_b);

        let mut tp = TheoryProof::new(&mut a);
        let em = tp.ref_thm_concl(h.excluded_middle, em_concl);
        let tr = tp.truth(&h);

        let a_b = tp.assume(vb);
        let th_bt = tp.deduct(a_b, tr);
        let c1 = tp.or_intro_l(&h, th_bt, b_eq_f);
        let imp1 = tp.disch(&h, vb, c1);

        let a_nb = tp.assume(not_b);
        let f1 = tp.not_elim(&h, a_nb, a_b);
        let a_f = tp.assume(cf);
        let b_from_f = tp.false_elim(&h, a_f, vb);
        let th_bf = tp.deduct(b_from_f, f1);
        let c2 = tp.or_intro_r(&h, b_eq_t, th_bf);
        let imp2 = tp.disch(&h, not_b, c2);

        let _ = tp.or_elim(&h, em, imp1, imp2);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // `⊢ IMP (P TRUE) (IMP (P FALSE) (FORALL<Bool> P))`
    h.bool_ind = {
        let mut a = TheoryArena::new();
        register_logic_sigs(&mut a);
        let b = a.ty_bool();
        let bb = a.ty_fun(b, b);
        let vp = a.mk_fvar(0, bb);
        let vb = a.mk_fvar(1, b);
        let ct = mk_c_true(&mut a);
        let cf = mk_c_false(&mut a);
        let pt = a.mk_app(vp, ct);
        let pf = a.mk_app(vp, cf);
        let b_eq_t = a.mk_eq_typed(b, vb, ct);
        let b_eq_f = a.mk_eq_typed(b, vb, cf);
        let bc_schema = {
            let v0 = a.mk_fvar(0, b);
            let e1 = a.mk_eq_typed(b, v0, ct);
            let e2 = a.mk_eq_typed(b, v0, cf);
            mk_c_or(&mut a, e1, e2)
        };
        let mut tp = TheoryProof::new(&mut a);
        let bc_s = tp.ref_thm_concl(h.bool_cases, bc_schema);
        let bc = tp.inst_term(bc_s, vec![(0, b, vb)]);

        let a_pt = tp.assume(pt);
        let a_pf = tp.assume(pf);

        let a_bt = tp.assume(b_eq_t);
        let eq_pbt = tp.app_eq(vp, a_bt);
        let pb_from_t = tp.eq_mp_rev(eq_pbt, a_pt);
        let imp1 = tp.disch(&h, b_eq_t, pb_from_t);

        let a_bf = tp.assume(b_eq_f);
        let eq_pbf = tp.app_eq(vp, a_bf);
        let pb_from_f = tp.eq_mp_rev(eq_pbf, a_pf);
        let imp2 = tp.disch(&h, b_eq_f, pb_from_f);

        let pb = tp.or_elim(&h, bc, imp1, imp2);
        let all_p_eta = tp.forall_intro(&h, 1, b, pb);
        // `all_p_eta` is `FORALL (\x. P x)`; simplify `\x. P x` -> `P` via HolEta!
        let eta_schema = {
            let ta = tp.arena_mut().ty_var(0);
            let tb = tp.arena_mut().ty_var(1);
            let ab = tp.arena_mut().ty_fun(ta, tb);
            let f = tp.arena_mut().mk_fvar(0, ab);
            let x = tp.arena_mut().mk_bvar(0, ta);
            let fx = tp.arena_mut().mk_app(f, x);
            let lhs = tp.arena_mut().mk_abs(ta, fx);
            tp.arena_mut().mk_eq_typed(ab, lhs, f)
        };
        let eta = tp.foundational_axiom(FoundationalAxiomKind::HolEta, eta_schema);
        let eta_bb = tp.inst_type(eta, vec![(0, b), (1, b)]);
        let eta_p = tp.inst_term(eta_bb, vec![(0, bb, vp)]);
        let fa_c = tp.arena_mut().mk_const(C_FORALL, vec![b]);
        let fa_eq = tp.app_eq(fa_c, eta_p);
        let all_p = tp.eq_mp(fa_eq, all_p_eta);

        let d1 = tp.disch(&h, pf, all_p);
        let _ = tp.disch(&h, pt, d1);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // `⊢ IMP (NOT (FORALL<α> P)) (EXISTS<α> (λx. NOT (P x)))`
    h.not_forall = {
        let mut a = TheoryArena::new();
        register_logic_sigs(&mut a);
        let tv0 = a.ty_var(0);
        let b = a.ty_bool();
        let pty = a.ty_fun(tv0, b);
        let vp = a.mk_fvar(0, pty);
        let vx = a.mk_fvar(1, tv0);
        let px = a.mk_app(vp, vx);
        let not_px = mk_c_not(&mut a, px);
        let neg_pred = mk_lam(&mut a, 1, tv0, not_px);
        let goal = mk_c_exists_pred(&mut a, tv0, neg_pred);
        let not_goal = mk_c_not(&mut a, goal);
        let all_p = mk_c_forall_pred(&mut a, tv0, vp);
        let not_all_p = mk_c_not(&mut a, all_p);
        let em_schema = {
            let v0 = a.mk_fvar(0, b);
            let n0 = mk_c_not(&mut a, v0);
            mk_c_or(&mut a, v0, n0)
        };

        let mut tp = TheoryProof::new(&mut a);
        let em_s = tp.ref_thm_concl(h.excluded_middle, em_schema);
        let em_goal = tp.inst_term(em_s, vec![(0, b, goal)]);
        let em_px = tp.inst_term(em_s, vec![(0, b, px)]);

        let a_not_all = tp.assume(not_all_p);
        let a_goal = tp.assume(goal);
        let imp_goal = tp.disch(&h, goal, a_goal);

        // Under `¬goal`: prove `∀x. P x`, contradict `¬(∀x. P x)`
        let a_not_goal = tp.assume(not_goal);
        let a_px = tp.assume(px);
        let imp_px = tp.disch(&h, px, a_px);
        let a_npx = tp.assume(not_px);
        let ex_npx = tp.exists_intro(&h, tv0, neg_pred, vx, a_npx);
        let f_ex = tp.not_elim(&h, a_not_goal, ex_npx);
        let px_from_f = tp.false_elim(&h, f_ex, px);
        let imp_npx = tp.disch(&h, not_px, px_from_f);
        let th_px = tp.or_elim(&h, em_px, imp_px, imp_npx);
        let all_p_eta = tp.forall_intro(&h, 1, tv0, th_px);

        let eta_schema = {
            let ta = tp.arena_mut().ty_var(0);
            let tb = tp.arena_mut().ty_var(1);
            let ab = tp.arena_mut().ty_fun(ta, tb);
            let f = tp.arena_mut().mk_fvar(0, ab);
            let x = tp.arena_mut().mk_bvar(0, ta);
            let fx = tp.arena_mut().mk_app(f, x);
            let lhs = tp.arena_mut().mk_abs(ta, fx);
            tp.arena_mut().mk_eq_typed(ab, lhs, f)
        };
        let eta = tp.foundational_axiom(FoundationalAxiomKind::HolEta, eta_schema);
        let eta_inst = tp.inst_type(eta, vec![(0, tv0), (1, b)]);
        let eta_p = tp.inst_term(eta_inst, vec![(0, pty, vp)]);
        let fa_c = tp.arena_mut().mk_const(C_FORALL, vec![tv0]);
        let fa_eq = tp.app_eq(fa_c, eta_p);
        let th_all_p = tp.eq_mp(fa_eq, all_p_eta);

        let f_all = tp.not_elim(&h, a_not_all, th_all_p);
        let g_from_ng = tp.false_elim(&h, f_all, goal);
        let imp_ng = tp.disch(&h, not_goal, g_from_ng);

        let th_goal = tp.or_elim(&h, em_goal, imp_goal, imp_ng);
        let _ = tp.disch(&h, not_all_p, th_goal);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // `⊢ IMP (FORALL<α> (λx. f x = g x)) (f = g)` (f = FVar(0), g = FVar(1) : α -> β)
    h.fun_ext = {
        let mut a = TheoryArena::new();
        register_logic_sigs(&mut a);
        let ta = a.ty_var(0);
        let tb = a.ty_var(1);
        let ab = a.ty_fun(ta, tb);
        let vf = a.mk_fvar(0, ab);
        let vg = a.mk_fvar(1, ab);
        let vx = a.mk_fvar(2, ta);
        let fx = a.mk_app(vf, vx);
        let gx = a.mk_app(vg, vx);
        let fx_gx = a.mk_eq_typed(tb, fx, gx);
        let hyp = mk_c_forall(&mut a, 2, ta, fx_gx);
        let eta_schema = {
            let x = a.mk_bvar(0, ta);
            let f_x = a.mk_app(vf, x);
            let lhs = a.mk_abs(ta, f_x);
            a.mk_eq_typed(ab, lhs, vf)
        };
        let mut tp = TheoryProof::new(&mut a);
        let a_h = tp.assume(hyp);
        let th_fx_gx = tp.forall_elim(&h, a_h, vx);
        let lam_eq = tp.abs(2, ta, th_fx_gx);
        let eta_f = tp.foundational_axiom(FoundationalAxiomKind::HolEta, eta_schema);
        let eta_g = tp.inst_term(eta_f, vec![(0, ab, vg)]);
        let eta_f_s = tp.sym(eta_f);
        let t1 = tp.trans(eta_f_s, lam_eq);
        let f_eq_g = tp.trans(t1, eta_g);
        let _ = tp.disch(&h, hyp, f_eq_g);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // ---- 4. Primitive-to-Prelude Bridges (for unpacking HolInfinity) ----
    h.prim_and_eq = {
        let mut a = TheoryArena::new();
        register_logic_sigs(&mut a);
        let b = a.ty_bool();
        let bb = a.ty_fun(b, b);
        let bbb = a.ty_fun(b, bb);
        let vp = a.mk_fvar(0, b);
        let vq = a.mk_fvar(1, b);
        let ct = mk_c_true(&mut a);
        let pt = a.mk_true();
        let true_def_concl = a.mk_eq_typed(b, ct, pt);
        let vf = a.mk_fvar(2, bbb);
        let mut tp = TheoryProof::new(&mut a);
        let td = tp.ref_thm_concl(prelude.refs.true_def, true_def_concl);
        let td_sym = tp.sym(td); // mk_true = C_TRUE
        let rf = tp.refl(vf);
        let c1 = tp.mk_comb(rf, td_sym);
        let c2 = tp.mk_comb(c1, td_sym);
        let abs_rhs_eq = tp.abs(2, bbb, c2);
        let lhs_lam = {
            let f0 = tp.arena_mut().mk_bvar(0, bbb);
            let fp = tp.arena_mut().mk_app(f0, vp);
            let fpq = tp.arena_mut().mk_app(fp, vq);
            tp.arena_mut().mk_abs(bbb, fpq)
        };
        let pty = tp.arena_mut().ty_fun(bbb, b);
        let eq_c = tp.arena_mut().mk_eq_const(pty);
        let eq_l = tp.arena_mut().mk_app(eq_c, lhs_lam);
        let prim_eq_exp = tp.app_eq(eq_l, abs_rhs_eq);
        let ad = tp.pb.ref_thm(prelude.refs.and_def);
        let unf_id = tp.pb.unfold_and(ad, vp, vq);
        let and_pq = mk_c_and(tp.arena_mut(), vp, vq);
        let (_, _, exp_rhs) = tp.arena().dest_eq(prim_eq_exp.concl).expect("prim_and_eq");
        let unf_step = Step {
            id: unf_id,
            concl: tp.arena_mut().mk_eq_typed(b, and_pq, exp_rhs),
        };
        let unf_sym = tp.sym(unf_step);
        let _ = tp.trans(prim_eq_exp, unf_sym);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    h.prim_imp_eq = {
        let mut a = TheoryArena::new();
        register_logic_sigs(&mut a);
        let b = a.ty_bool();
        let vp = a.mk_fvar(0, b);
        let vq = a.mk_fvar(1, b);
        let p_and = a.mk_and(vp, vq);
        let c_and = mk_c_and(&mut a, vp, vq);
        let pae_concl = a.mk_eq_typed(b, p_and, c_and);
        let imp_eq_concl = {
            let lhs = a.mk_eq_typed(b, c_and, vp);
            let rhs = mk_c_imp(&mut a, vp, vq);
            a.mk_eq_typed(b, lhs, rhs)
        };
        let mut tp = TheoryProof::new(&mut a);
        let pae = tp.ref_thm_concl(h.prim_and_eq, pae_concl);
        let eq_c = tp.arena_mut().mk_eq_const(b);
        let rp = tp.refl(vp);
        let eq_step = tp.app2_eq(eq_c, pae, rp);
        let ie = tp.ref_thm_concl(h.imp_eq, imp_eq_concl);
        let _ = tp.trans(eq_step, ie);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    h.prim_false_eq = {
        let mut a = TheoryArena::new();
        register_logic_sigs(&mut a);
        let b = a.ty_bool();
        let bb = a.ty_fun(b, b);
        let ct = mk_c_true(&mut a);
        let pt = a.mk_true();
        let true_def_concl = a.mk_eq_typed(b, ct, pt);
        let cf = mk_c_false(&mut a);
        let f_rhs = mk_false_rhs(&mut a);
        let f_def_concl = a.mk_eq_typed(b, cf, f_rhs);
        let id_b = {
            let bv0 = a.mk_bvar(0, b);
            a.mk_abs(b, bv0)
        };
        let mut tp = TheoryProof::new(&mut a);
        let td = tp.ref_thm_concl(prelude.refs.true_def, true_def_concl);
        let td_sym = tp.sym(td);
        let abs_t_eq = tp.abs(0, b, td_sym);
        let eq_c = tp.arena_mut().mk_eq_const(bb);
        let eq_l = tp.arena_mut().mk_app(eq_c, id_b);
        let s1 = tp.app_eq(eq_l, abs_t_eq);
        let unf = tp.forall_unfold_step(&h, b, id_b);
        let unf_s = tp.sym(unf);
        let s2 = tp.trans(s1, unf_s);
        let f_def = tp.ref_thm_concl(h.false_def, f_def_concl);
        let f_def_s = tp.sym(f_def);
        let _ = tp.trans(s2, f_def_s);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    h.prim_not_eq = {
        let mut a = TheoryArena::new();
        register_logic_sigs(&mut a);
        let b = a.ty_bool();
        let vp = a.mk_fvar(0, b);
        let pf = a.mk_false();
        let cf = mk_c_false(&mut a);
        let pfe_concl = a.mk_eq_typed(b, pf, cf);
        let pie_schema = {
            let v0 = a.mk_fvar(0, b);
            let v1 = a.mk_fvar(1, b);
            let lhs = a.mk_imp(v0, v1);
            let rhs = mk_c_imp(&mut a, v0, v1);
            a.mk_eq_typed(b, lhs, rhs)
        };
        let mut tp = TheoryProof::new(&mut a);
        let pie_s = tp.ref_thm_concl(h.prim_imp_eq, pie_schema);
        let pie = tp.inst_term(pie_s, vec![(0, b, vp), (1, b, pf)]);
        let pfe = tp.ref_thm_concl(h.prim_false_eq, pfe_concl);
        let c_imp = tp.arena_mut().mk_const0(C_IMP);
        let rp = tp.refl(vp);
        let imp_f_eq = tp.app2_eq(c_imp, rp, pfe);
        let s1 = tp.trans(pie, imp_f_eq);
        let nu = tp.not_unfold_step(&h, vp);
        let nu_s = tp.sym(nu);
        let _ = tp.trans(s1, nu_s);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    h.prim_forall_eq = {
        let mut a = TheoryArena::new();
        register_logic_sigs(&mut a);
        let tv0 = a.ty_var(0);
        let b = a.ty_bool();
        let pty = a.ty_fun(tv0, b);
        let vp = a.mk_fvar(0, pty);
        let ct = mk_c_true(&mut a);
        let pt = a.mk_true();
        let true_def_concl = a.mk_eq_typed(b, ct, pt);
        let mut tp = TheoryProof::new(&mut a);
        let td = tp.ref_thm_concl(prelude.refs.true_def, true_def_concl);
        let td_sym = tp.sym(td);
        let abs_t_eq = tp.abs(1, tv0, td_sym);
        let eq_c = tp.arena_mut().mk_eq_const(pty);
        let eq_p = tp.arena_mut().mk_app(eq_c, vp);
        let s1 = tp.app_eq(eq_p, abs_t_eq);
        let unf = tp.forall_unfold_step(&h, tv0, vp);
        let unf_s = tp.sym(unf);
        let _ = tp.trans(s1, unf_s);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // ---- 5. Unit Type ----
    let unit_pred = |a: &mut HolArena| {
        let b = a.ty_bool();
        let vb = a.mk_fvar(0, b);
        let ct = mk_c_true(a);
        let eq = a.mk_eq_typed(b, vb, ct);
        (mk_lam(a, 0, b, eq), b)
    };
    h.unit_bij = admit_type_with_bijection(
        core,
        &h,
        TY_UNIT,
        0,
        C_ABS_UNIT,
        C_REP_UNIT,
        register_logic_sigs,
        unit_pred,
        |tp| {
            let (pred, _) = unit_pred(tp.arena_mut());
            let ct = mk_c_true(tp.arena_mut());
            let rt = tp.refl(ct);
            let b_eq = tp.beta(pred, ct);
            tp.eq_mp_rev(b_eq, rt)
        },
    )?;

    h.unit_val_def = admit_or_reuse_def_const(core, C_UNIT_VAL, 0, register_logic_sigs, |a| {
        let abs_u = a.mk_const0(C_ABS_UNIT);
        let ct = mk_c_true(a);
        a.mk_app(abs_u, ct)
    })?;

    h.unit_unique = {
        let mut a = TheoryArena::new();
        register_logic_sigs(&mut a);
        let ty_u = ty_unit(&mut a);
        let vu = a.mk_fvar(0, ty_u);
        let abs_u = a.mk_const0(C_ABS_UNIT);
        let rep_u = a.mk_const0(C_REP_UNIT);
        let ct = mk_c_true(&mut a);
        let uv = mk_unit_val(&mut a);
        let (pred, _) = unit_pred(&mut a);
        let rep_u_val = a.mk_app(rep_u, vu);
        let rep_prop_concl = a.mk_app(pred, rep_u_val);
        let abs_rep_concl = {
            let ar = a.mk_app(abs_u, rep_u_val);
            a.mk_eq_typed(ty_u, ar, vu)
        };
        let uv_def_concl = {
            let rhs = a.mk_app(abs_u, ct);
            a.mk_eq_typed(ty_u, uv, rhs)
        };
        let mut tp = TheoryProof::new(&mut a);
        let rp = tp.ref_thm_concl(h.unit_bij.rep_prop, rep_prop_concl);
        let b_rp = tp.beta(pred, rep_u_val);
        let rep_eq_t = tp.eq_mp(b_rp, rp);
        let abs_rep_eq = tp.app_eq(abs_u, rep_eq_t);
        let ar = tp.ref_thm_concl(h.unit_bij.abs_rep, abs_rep_concl);
        let u_eq_ar = tp.sym(ar);
        let t1 = tp.trans(u_eq_ar, abs_rep_eq);
        let uv_def = tp.ref_thm_concl(h.unit_val_def, uv_def_concl);
        let uv_def_s = tp.sym(uv_def);
        let u_eq_uv = tp.trans(t1, uv_def_s);
        let _ = tp.forall_intro(&h, 0, ty_u, u_eq_uv);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // ---- 6. Polymorphic Pair<α, β> ----
    h.mk_pair_rep_def =
        admit_or_reuse_def_const(core, C_MK_PAIR_REP, 2, register_logic_sigs, mk_pair_rep_rhs)?;
    h.mk_pair_rep_unfold = admit_unfold_eq(
        core,
        C_MK_PAIR_REP,
        2,
        h.mk_pair_rep_def,
        |a| {
            let t0 = a.ty_var(0);
            let t1 = a.ty_var(1);
            vec![t0, t1, t0, t1]
        },
        register_logic_sigs,
        mk_pair_rep_rhs,
    )?;

    h.is_pair_rep_def =
        admit_or_reuse_def_const(core, C_IS_PAIR_REP, 2, register_logic_sigs, mk_is_pair_rep_rhs)?;
    h.is_pair_rep_unfold = admit_unfold_eq(
        core,
        C_IS_PAIR_REP,
        2,
        h.is_pair_rep_def,
        |a| {
            let t0 = a.ty_var(0);
            let t1 = a.ty_var(1);
            let b = a.ty_bool();
            let t1_b = a.ty_fun(t1, b);
            vec![a.ty_fun(t0, t1_b)]
        },
        register_logic_sigs,
        mk_is_pair_rep_rhs,
    )?;

    let pair_pred_and_rep = |a: &mut HolArena| {
        let t0 = a.ty_var(0);
        let t1 = a.ty_var(1);
        let b = a.ty_bool();
        let t1_b = a.ty_fun(t1, b);
        let rep_ty = a.ty_fun(t0, t1_b);
        let pred = a.mk_const(C_IS_PAIR_REP, vec![t0, t1]);
        (pred, rep_ty)
    };

    h.pair_bij = admit_type_with_bijection(
        core,
        &h,
        TY_PAIR,
        2,
        C_ABS_PAIR,
        C_REP_PAIR,
        register_logic_sigs,
        pair_pred_and_rep,
        |tp| {
            let t0 = tp.arena_mut().ty_var(0);
            let t1 = tp.arena_mut().ty_var(1);
            let b = tp.arena().ty_bool();
            let t1_b = tp.arena_mut().ty_fun(t1, b);
            let rep_ty = tp.arena_mut().ty_fun(t0, t1_b);
            let va = tp.arena_mut().mk_fvar(10, t0);
            let vb = tp.arena_mut().mk_fvar(11, t1);
            let mk_c = tp.arena_mut().mk_const(C_MK_PAIR_REP, vec![t0, t1]);
            let w = mk_app2(tp.arena_mut(), mk_c, va, vb);
            let r_w = tp.refl(w);
            let pred_b = {
                let b_v = tp.arena_mut().mk_fvar(2, t1);
                let mab = mk_app2(tp.arena_mut(), mk_c, va, b_v);
                let eq = tp.arena_mut().mk_eq_typed(rep_ty, w, mab);
                mk_lam(tp.arena_mut(), 2, t1, eq)
            };
            let ex_b = tp.exists_intro(&h, t1, pred_b, vb, r_w);
            let pred_a = {
                let a_v = tp.arena_mut().mk_fvar(1, t0);
                let b_v = tp.arena_mut().mk_fvar(2, t1);
                let mab = mk_app2(tp.arena_mut(), mk_c, a_v, b_v);
                let eq = tp.arena_mut().mk_eq_typed(rep_ty, w, mab);
                let eb = mk_c_exists(tp.arena_mut(), 2, t1, eq);
                mk_lam(tp.arena_mut(), 1, t0, eb)
            };
            let ex_a = tp.exists_intro(&h, t0, pred_a, va, ex_b);

            let unf_schema = {
                let vp = tp.arena_mut().mk_fvar(0, rep_ty);
                let is_c = tp.arena_mut().mk_const(C_IS_PAIR_REP, vec![t0, t1]);
                let lhs = tp.arena_mut().mk_app(is_c, vp);
                let a_v = tp.arena_mut().mk_fvar(1, t0);
                let b_v = tp.arena_mut().mk_fvar(2, t1);
                let mab = mk_app2(tp.arena_mut(), mk_c, a_v, b_v);
                let eq = tp.arena_mut().mk_eq_typed(rep_ty, vp, mab);
                let eb = mk_c_exists(tp.arena_mut(), 2, t1, eq);
                let rhs = mk_c_exists(tp.arena_mut(), 1, t0, eb);
                tp.arena_mut().mk_eq_typed(b, lhs, rhs)
            };
            let unf_s = tp.ref_thm_concl(h.is_pair_rep_unfold, unf_schema);
            let unf = tp.inst_term(unf_s, vec![(0, rep_ty, w)]);
            tp.eq_mp_rev(unf, ex_a)
        },
    )?;

    h.pair_def = admit_or_reuse_def_const(core, C_PAIR, 2, register_logic_sigs, mk_pair_rhs)?;
    h.pair_unfold = admit_unfold_eq(
        core,
        C_PAIR,
        2,
        h.pair_def,
        |a| vec![a.ty_var(0), a.ty_var(1)],
        register_logic_sigs,
        mk_pair_rhs,
    )?;

    h.fst_def = admit_or_reuse_def_const(core, C_FST, 2, register_logic_sigs, mk_fst_rhs)?;
    h.fst_unfold = admit_unfold_eq(
        core,
        C_FST,
        2,
        h.fst_def,
        |a| {
            let t0 = a.ty_var(0);
            let t1 = a.ty_var(1);
            vec![ty_pair(a, t0, t1)]
        },
        register_logic_sigs,
        mk_fst_rhs,
    )?;

    h.snd_def = admit_or_reuse_def_const(core, C_SND, 2, register_logic_sigs, mk_snd_rhs)?;
    h.snd_unfold = admit_unfold_eq(
        core,
        C_SND,
        2,
        h.snd_def,
        |a| {
            let t0 = a.ty_var(0);
            let t1 = a.ty_var(1);
            vec![ty_pair(a, t0, t1)]
        },
        register_logic_sigs,
        mk_snd_rhs,
    )?;

    // pair_inj: ⊢ IMP (PAIR a b = PAIR c d) (AND (a = c) (b = d))
    h.pair_inj = {
        let mut a = TheoryArena::new();
        register_logic_sigs(&mut a);
        let t0 = a.ty_var(0);
        let t1 = a.ty_var(1);
        let b = a.ty_bool();
        let tp_ty = ty_pair(&mut a, t0, t1);
        let t1_b = a.ty_fun(t1, b);
        let rep_ty = a.ty_fun(t0, t1_b);
        let va = a.mk_fvar(0, t0);
        let vb = a.mk_fvar(1, t1);
        let vc = a.mk_fvar(2, t0);
        let vd = a.mk_fvar(3, t1);
        let mk_c = a.mk_const(C_MK_PAIR_REP, vec![t0, t1]);
        let abs_c = a.mk_const(C_ABS_PAIR, vec![t0, t1]);
        let rep_c = a.mk_const(C_REP_PAIR, vec![t0, t1]);
        let is_c = a.mk_const(C_IS_PAIR_REP, vec![t0, t1]);

        let pab = mk_pair(&mut a, t0, t1, va, vb);
        let pcd = mk_pair(&mut a, t0, t1, vc, vd);
        let hyp = a.mk_eq_typed(tp_ty, pab, pcd);

        let pair_unf_schema = {
            let lhs = mk_pair(&mut a, t0, t1, va, vb);
            let mab = mk_app2(&mut a, mk_c, va, vb);
            let rhs = a.mk_app(abs_c, mab);
            a.mk_eq_typed(tp_ty, lhs, rhs)
        };
        let rep_abs_schema = {
            let vr = a.mk_fvar(0, rep_ty);
            let pr = a.mk_app(is_c, vr);
            let ar = a.mk_app(abs_c, vr);
            let rar = a.mk_app(rep_c, ar);
            let eq = a.mk_eq_typed(rep_ty, rar, vr);
            a.mk_eq_typed(b, pr, eq)
        };
        let is_unf_schema = {
            let vp = a.mk_fvar(0, rep_ty);
            let lhs = a.mk_app(is_c, vp);
            let a_v = a.mk_fvar(1, t0);
            let b_v = a.mk_fvar(2, t1);
            let mab = mk_app2(&mut a, mk_c, a_v, b_v);
            let eq = a.mk_eq_typed(rep_ty, vp, mab);
            let eb = mk_c_exists(&mut a, 2, t1, eq);
            let rhs = mk_c_exists(&mut a, 1, t0, eb);
            a.mk_eq_typed(b, lhs, rhs)
        };
        let mk_unf_schema = {
            let lhs = mk_app_many(&mut a, mk_c, &[va, vb, vc, vd]);
            let ca = a.mk_eq_typed(t0, vc, va);
            let db = a.mk_eq_typed(t1, vd, vb);
            let rhs = mk_c_and(&mut a, ca, db);
            a.mk_eq_typed(b, lhs, rhs)
        };

        let mut tp = TheoryProof::new(&mut a);
        let p_unf_ab = tp.ref_thm_concl(h.pair_unfold, pair_unf_schema);
        let p_unf_cd = tp.inst_term(p_unf_ab, vec![(0, t0, vc), (1, t1, vd)]);
        let ra_s = tp.ref_thm_concl(h.pair_bij.rep_abs, rep_abs_schema);
        let is_unf_s = tp.ref_thm_concl(h.is_pair_rep_unfold, is_unf_schema);
        let mk_unf_s = tp.ref_thm_concl(h.mk_pair_rep_unfold, mk_unf_schema);

        // Helper: `rep (abs (MK_PAIR_REP x y)) = MK_PAIR_REP x y`
        let prove_rep_abs_mk = |tp: &mut TheoryProof<'_>, x: TermId, y: TermId| -> Step {
            let mxy = mk_app2(tp.arena_mut(), mk_c, x, y);
            let rw = tp.refl(mxy);
            let pb = {
                let bv = tp.arena_mut().mk_fvar(20, t1);
                let mxb = mk_app2(tp.arena_mut(), mk_c, x, bv);
                let eq = tp.arena_mut().mk_eq_typed(rep_ty, mxy, mxb);
                mk_lam(tp.arena_mut(), 20, t1, eq)
            };
            let eb = tp.exists_intro(&h, t1, pb, y, rw);
            let pa = {
                let av = tp.arena_mut().mk_fvar(21, t0);
                let bv = tp.arena_mut().mk_fvar(20, t1);
                let mab = mk_app2(tp.arena_mut(), mk_c, av, bv);
                let eq = tp.arena_mut().mk_eq_typed(rep_ty, mxy, mab);
                let exb = mk_c_exists(tp.arena_mut(), 20, t1, eq);
                mk_lam(tp.arena_mut(), 21, t0, exb)
            };
            let ea = tp.exists_intro(&h, t0, pa, x, eb);
            let iu = tp.inst_term(is_unf_s, vec![(0, rep_ty, mxy)]);
            let is_mxy = tp.eq_mp_rev(iu, ea);
            let ra = tp.inst_term(ra_s, vec![(0, rep_ty, mxy)]);
            tp.eq_mp(ra, is_mxy)
        };

        let a_h = tp.assume(hyp);
        let abs_ab_eq_pab = tp.sym(p_unf_ab);
        let t1_s = tp.trans(abs_ab_eq_pab, a_h);
        let abs_eq = tp.trans(t1_s, p_unf_cd);
        let rep_eq = tp.app_eq(rep_c, abs_eq);
        let ra_ab = prove_rep_abs_mk(&mut tp, va, vb);
        let ra_cd = prove_rep_abs_mk(&mut tp, vc, vd);
        let ra_ab_s = tp.sym(ra_ab);
        let m_eq_1 = tp.trans(ra_ab_s, rep_eq);
        let m_eq = tp.trans(m_eq_1, ra_cd); // MK_PAIR_REP a b = MK_PAIR_REP c d

        // Apply both sides to `a` and `b`:
        let ra_v = tp.refl(va);
        let rb_v = tp.refl(vb);
        let m_eq_a = tp.mk_comb(m_eq, ra_v);
        let m_eq_ab = tp.mk_comb(m_eq_a, rb_v);

        let u_lhs = tp.inst_term(mk_unf_s, vec![(0, t0, va), (1, t1, vb), (2, t0, va), (3, t1, vb)]);
        let u_rhs = tp.inst_term(mk_unf_s, vec![(0, t0, vc), (1, t1, vd), (2, t0, va), (3, t1, vb)]);
        let u_lhs_s = tp.sym(u_lhs);
        let b_eq_1 = tp.trans(u_lhs_s, m_eq_ab);
        let b_eq = tp.trans(b_eq_1, u_rhs); // (a = a ∧ b = b) = (a = c ∧ b = d)

        let th_aa = tp.refl(va);
        let th_bb = tp.refl(vb);
        let th_aabb = tp.conj(&h, th_aa, th_bb);
        let th_acbd = tp.eq_mp(b_eq, th_aabb);
        let _ = tp.disch(&h, hyp, th_acbd);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // fst_pair: ⊢ FST (PAIR a b) = a
    h.fst_pair = {
        let mut a = TheoryArena::new();
        register_logic_sigs(&mut a);
        let t0 = a.ty_var(0);
        let t1 = a.ty_var(1);
        let tp_ty = ty_pair(&mut a, t0, t1);
        let va = a.mk_fvar(0, t0);
        let vb = a.mk_fvar(1, t1);
        let pab = mk_pair(&mut a, t0, t1, va, vb);
        let fst_unf_schema = {
            let vp = a.mk_fvar(0, tp_ty);
            let lhs = mk_fst(&mut a, t0, t1, vp);
            let v1 = a.mk_fvar(1, t0);
            let v2 = a.mk_fvar(2, t1);
            let pr = mk_pair(&mut a, t0, t1, v1, v2);
            let eq = a.mk_eq_typed(tp_ty, vp, pr);
            let eb = mk_c_exists(&mut a, 2, t1, eq);
            let pred = mk_lam(&mut a, 1, t0, eb);
            let ch = a.mk_const(holw_core::hol::CONST_CHOICE, vec![t0]);
            let rhs = a.mk_app(ch, pred);
            a.mk_eq_typed(t0, lhs, rhs)
        };
        let mut tp = TheoryProof::new(&mut a);
        let unf_s = tp.ref_thm_concl(h.fst_unfold, fst_unf_schema);
        let unf = tp.inst_term(unf_s, vec![(0, tp_ty, pab)]);
        let (_, _, ch_pred) = tp.arena().dest_eq(unf.concl).expect("fst_pair unf");
        let (_, pred) = dest_app(tp.arena(), ch_pred).expect("fst_pair pred");

        // Witness `a`: `∃b'. PAIR a b = PAIR a b'`
        let r_pab = tp.refl(pab);
        let pred_b = {
            let vb2 = tp.arena_mut().mk_fvar(20, t1);
            let pr = mk_pair(tp.arena_mut(), t0, t1, va, vb2);
            let eq = tp.arena_mut().mk_eq_typed(tp_ty, pab, pr);
            mk_lam(tp.arena_mut(), 20, t1, eq)
        };
        let ex_b = tp.exists_intro(&h, t1, pred_b, vb, r_pab);
        let b_a = tp.beta(pred, va);
        let pa = tp.eq_mp_rev(b_a, ex_b);

        let ch_imp = tp.choice_inst(&h, t0, pred, va);
        let p_ch = tp.mp(&h, ch_imp, pa);
        let b_ch = tp.beta(pred, ch_pred);
        let ex_ch = tp.eq_mp(b_ch, p_ch); // ∃b'. PAIR a b = PAIR ch_pred b'

        let vb2 = tp.arena_mut().mk_fvar(21, t1);
        let pr_ch = mk_pair(tp.arena_mut(), t0, t1, ch_pred, vb2);
        let eq_p = tp.arena_mut().mk_eq_typed(tp_ty, pab, pr_ch);
        let a_eq = tp.assume(eq_p);
        let both = tp.pair_inj_step(&h, t0, t1, a_eq);
        let a_eq_ch = tp.conj_l(&h, both);
        let ch_eq_a = tp.sym(a_eq_ch);
        let ch_eq_a_closed = tp.exists_elim(&h, ex_ch, 21, t1, ch_eq_a);
        let _ = tp.trans(unf, ch_eq_a_closed);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // snd_pair: ⊢ SND (PAIR a b) = b
    h.snd_pair = {
        let mut a = TheoryArena::new();
        register_logic_sigs(&mut a);
        let t0 = a.ty_var(0);
        let t1 = a.ty_var(1);
        let tp_ty = ty_pair(&mut a, t0, t1);
        let va = a.mk_fvar(0, t0);
        let vb = a.mk_fvar(1, t1);
        let pab = mk_pair(&mut a, t0, t1, va, vb);
        let snd_unf_schema = {
            let vp = a.mk_fvar(0, tp_ty);
            let lhs = mk_snd(&mut a, t0, t1, vp);
            let v1 = a.mk_fvar(1, t1);
            let v2 = a.mk_fvar(2, t0);
            let pr = mk_pair(&mut a, t0, t1, v2, v1);
            let eq = a.mk_eq_typed(tp_ty, vp, pr);
            let ea = mk_c_exists(&mut a, 2, t0, eq);
            let pred = mk_lam(&mut a, 1, t1, ea);
            let ch = a.mk_const(holw_core::hol::CONST_CHOICE, vec![t1]);
            let rhs = a.mk_app(ch, pred);
            a.mk_eq_typed(t1, lhs, rhs)
        };
        let mut tp = TheoryProof::new(&mut a);
        let unf_s = tp.ref_thm_concl(h.snd_unfold, snd_unf_schema);
        let unf = tp.inst_term(unf_s, vec![(0, tp_ty, pab)]);
        let (_, _, ch_pred) = tp.arena().dest_eq(unf.concl).expect("snd_pair unf");
        let (_, pred) = dest_app(tp.arena(), ch_pred).expect("snd_pair pred");

        let r_pab = tp.refl(pab);
        let pred_a = {
            let va2 = tp.arena_mut().mk_fvar(20, t0);
            let pr = mk_pair(tp.arena_mut(), t0, t1, va2, vb);
            let eq = tp.arena_mut().mk_eq_typed(tp_ty, pab, pr);
            mk_lam(tp.arena_mut(), 20, t0, eq)
        };
        let ex_a = tp.exists_intro(&h, t0, pred_a, va, r_pab);
        let b_b = tp.beta(pred, vb);
        let pb = tp.eq_mp_rev(b_b, ex_a);

        let ch_imp = tp.choice_inst(&h, t1, pred, vb);
        let p_ch = tp.mp(&h, ch_imp, pb);
        let b_ch = tp.beta(pred, ch_pred);
        let ex_ch = tp.eq_mp(b_ch, p_ch);

        let va2 = tp.arena_mut().mk_fvar(21, t0);
        let pr_ch = mk_pair(tp.arena_mut(), t0, t1, va2, ch_pred);
        let eq_p = tp.arena_mut().mk_eq_typed(tp_ty, pab, pr_ch);
        let a_eq = tp.assume(eq_p);
        let both = tp.pair_inj_step(&h, t0, t1, a_eq);
        let b_eq_ch = tp.conj_r(&h, both);
        let ch_eq_b = tp.sym(b_eq_ch);
        let ch_eq_b_closed = tp.exists_elim(&h, ex_ch, 21, t0, ch_eq_b);
        let _ = tp.trans(unf, ch_eq_b_closed);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // pair_surj: ⊢ PAIR (FST p) (SND p) = p
    h.pair_surj = {
        let mut a = TheoryArena::new();
        register_logic_sigs(&mut a);
        let t0 = a.ty_var(0);
        let t1 = a.ty_var(1);
        let b = a.ty_bool();
        let tp_ty = ty_pair(&mut a, t0, t1);
        let t1_b = a.ty_fun(t1, b);
        let rep_ty = a.ty_fun(t0, t1_b);
        let vp = a.mk_fvar(0, tp_ty);
        let is_c = a.mk_const(C_IS_PAIR_REP, vec![t0, t1]);
        let abs_c = a.mk_const(C_ABS_PAIR, vec![t0, t1]);
        let rep_c = a.mk_const(C_REP_PAIR, vec![t0, t1]);
        let mk_c = a.mk_const(C_MK_PAIR_REP, vec![t0, t1]);
        let rep_p = a.mk_app(rep_c, vp);
        let rep_prop_concl = a.mk_app(is_c, rep_p);
        let abs_rep_concl = {
            let ar = a.mk_app(abs_c, rep_p);
            a.mk_eq_typed(tp_ty, ar, vp)
        };
        let is_unf_schema = {
            let vr = a.mk_fvar(0, rep_ty);
            let lhs = a.mk_app(is_c, vr);
            let a_v = a.mk_fvar(1, t0);
            let b_v = a.mk_fvar(2, t1);
            let mab = mk_app2(&mut a, mk_c, a_v, b_v);
            let eq = a.mk_eq_typed(rep_ty, vr, mab);
            let eb = mk_c_exists(&mut a, 2, t1, eq);
            let rhs = mk_c_exists(&mut a, 1, t0, eb);
            a.mk_eq_typed(b, lhs, rhs)
        };
        let pair_unf_schema = {
            let va = a.mk_fvar(0, t0);
            let vb = a.mk_fvar(1, t1);
            let lhs = mk_pair(&mut a, t0, t1, va, vb);
            let mab = mk_app2(&mut a, mk_c, va, vb);
            let rhs = a.mk_app(abs_c, mab);
            a.mk_eq_typed(tp_ty, lhs, rhs)
        };

        let mut tp = TheoryProof::new(&mut a);
        let rp = tp.ref_thm_concl(h.pair_bij.rep_prop, rep_prop_concl);
        let iu_s = tp.ref_thm_concl(h.is_pair_rep_unfold, is_unf_schema);
        let iu = tp.inst_term(iu_s, vec![(0, rep_ty, rep_p)]);
        let ex_a = tp.eq_mp(iu, rp); // ∃a. ∃b. rep p = MK_PAIR_REP a b

        let va = tp.arena_mut().mk_fvar(10, t0);
        let vb = tp.arena_mut().mk_fvar(11, t1);
        let mab = mk_app2(tp.arena_mut(), mk_c, va, vb);
        let eq_rep_mab = tp.arena_mut().mk_eq_typed(rep_ty, rep_p, mab);
        let a_eq = tp.assume(eq_rep_mab);

        // From `rep p = MK_PAIR_REP a b`: `p = PAIR a b`
        let ar = tp.ref_thm_concl(h.pair_bij.abs_rep, abs_rep_concl);
        let p_eq_ar = tp.sym(ar);
        let abs_eq = tp.app_eq(abs_c, a_eq);
        let pu_s = tp.ref_thm_concl(h.pair_unfold, pair_unf_schema);
        let pu = tp.inst_term(pu_s, vec![(0, t0, va), (1, t1, vb)]);
        let pu_sym = tp.sym(pu);
        let p_eq_abs = tp.trans(p_eq_ar, abs_eq);
        let p_eq_pab = tp.trans(p_eq_abs, pu_sym);

        // Rewrite `PAIR (FST p) (SND p) = PAIR (FST (PAIR a b)) (SND (PAIR a b)) = PAIR a b = p`
        let fst_c = tp.arena_mut().mk_const(C_FST, vec![t0, t1]);
        let snd_c = tp.arena_mut().mk_const(C_SND, vec![t0, t1]);
        let fst_eq = tp.app_eq(fst_c, p_eq_pab);
        let snd_eq = tp.app_eq(snd_c, p_eq_pab);
        let fst_red = tp.fst_pair_step(&h, t0, t1, va, vb);
        let snd_red = tp.snd_pair_step(&h, t0, t1, va, vb);
        let fst_p_a = tp.trans(fst_eq, fst_red);
        let snd_p_b = tp.trans(snd_eq, snd_red);
        let pair_c = tp.arena_mut().mk_const(C_PAIR, vec![t0, t1]);
        let lhs_eq_pab = tp.app2_eq(pair_c, fst_p_a, snd_p_b);
        let pab_eq_p = tp.sym(p_eq_pab);
        let goal_step = tp.trans(lhs_eq_pab, pab_eq_p);

        let ex_b_tm = mk_c_exists(tp.arena_mut(), 11, t1, eq_rep_mab);
        let a_ex_b = tp.assume(ex_b_tm);
        let g1 = tp.exists_elim(&h, a_ex_b, 11, t1, goal_step);
        let _ = tp.exists_elim(&h, ex_a, 10, t0, g1);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // pair_eq_iff: ⊢ IMP (AND (FST p = FST q) (SND p = SND q)) (p = q)
    h.pair_eq_iff = {
        let mut a = TheoryArena::new();
        register_logic_sigs(&mut a);
        let t0 = a.ty_var(0);
        let t1 = a.ty_var(1);
        let tp_ty = ty_pair(&mut a, t0, t1);
        let vp = a.mk_fvar(0, tp_ty);
        let vq = a.mk_fvar(1, tp_ty);
        let fp = mk_fst(&mut a, t0, t1, vp);
        let fq = mk_fst(&mut a, t0, t1, vq);
        let sp = mk_snd(&mut a, t0, t1, vp);
        let sq = mk_snd(&mut a, t0, t1, vq);
        let ef = a.mk_eq_typed(t0, fp, fq);
        let es = a.mk_eq_typed(t1, sp, sq);
        let hyp = mk_c_and(&mut a, ef, es);
        let pair_c = a.mk_const(C_PAIR, vec![t0, t1]);
        let mut tp = TheoryProof::new(&mut a);
        let a_h = tp.assume(hyp);
        let s_f = tp.conj_l(&h, a_h);
        let s_s = tp.conj_r(&h, a_h);
        let pr_eq = tp.app2_eq(pair_c, s_f, s_s);
        let surj_p = tp.pair_surj_step(&h, t0, t1, vp);
        let surj_q = tp.pair_surj_step(&h, t0, t1, vq);
        let p_eq_pr = tp.sym(surj_p);
        let t1_s = tp.trans(p_eq_pr, pr_eq);
        let p_eq_q = tp.trans(t1_s, surj_q);
        let _ = tp.disch(&h, hyp, p_eq_q);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // pair_cases: ⊢ IMP (∀a b. P (PAIR a b)) (∀p. P p)
    h.pair_cases = {
        let mut a = TheoryArena::new();
        register_logic_sigs(&mut a);
        let t0 = a.ty_var(0);
        let t1 = a.ty_var(1);
        let b = a.ty_bool();
        let tp_ty = ty_pair(&mut a, t0, t1);
        let pty = a.ty_fun(tp_ty, b);
        let vp = a.mk_fvar(0, pty);
        let va = a.mk_fvar(1, t0);
        let vb = a.mk_fvar(2, t1);
        let vx = a.mk_fvar(3, tp_ty);
        let pr = mk_pair(&mut a, t0, t1, va, vb);
        let p_pr = a.mk_app(vp, pr);
        let all_b = mk_c_forall(&mut a, 2, t1, p_pr);
        let hyp = mk_c_forall(&mut a, 1, t0, all_b);

        let mut tp = TheoryProof::new(&mut a);
        let a_h = tp.assume(hyp);
        let fx = mk_fst(tp.arena_mut(), t0, t1, vx);
        let sx = mk_snd(tp.arena_mut(), t0, t1, vx);
        let s1 = tp.forall_elim(&h, a_h, fx);
        let s2 = tp.forall_elim(&h, s1, sx); // P (PAIR (FST x) (SND x))
        let surj = tp.pair_surj_step(&h, t0, t1, vx);
        let p_eq = tp.app_eq(vp, surj);
        let p_x = tp.eq_mp(p_eq, s2);
        let all_x_eta = tp.forall_intro(&h, 3, tp_ty, p_x);

        let eta_schema = {
            let ta = tp.arena_mut().ty_var(0);
            let tb = tp.arena_mut().ty_var(1);
            let ab = tp.arena_mut().ty_fun(ta, tb);
            let f = tp.arena_mut().mk_fvar(0, ab);
            let x = tp.arena_mut().mk_bvar(0, ta);
            let fx = tp.arena_mut().mk_app(f, x);
            let lhs = tp.arena_mut().mk_abs(ta, fx);
            tp.arena_mut().mk_eq_typed(ab, lhs, f)
        };
        let eta = tp.foundational_axiom(FoundationalAxiomKind::HolEta, eta_schema);
        let eta_inst = tp.inst_type(eta, vec![(0, tp_ty), (1, b)]);
        let eta_p = tp.inst_term(eta_inst, vec![(0, pty, vp)]);
        let fa_c = tp.arena_mut().mk_const(C_FORALL, vec![tp_ty]);
        let fa_eq = tp.app_eq(fa_c, eta_p);
        let all_p = tp.eq_mp(fa_eq, all_x_eta);
        let _ = tp.disch(&h, hyp, all_p);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    Ok(h)
}

#[cfg(test)]
mod tests {
    use std::fs;
    use std::sync::atomic::{AtomicU64, Ordering};

    use holw_core::core::Core;
    use holw_core::relation::ALLOWED_FOUNDATIONAL_AXIOMS;

    use super::admit_logic;

    static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

    #[test]
    fn logic_unit_pair_admit_idempotently_and_replay_from_genesis() {
        let n = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "archive_theories_logic_{}_{n}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);

        let mut core = Core::open(&dir).expect("open cas");
        let h1 = admit_logic(&mut core).expect("admit logic");
        let h2 = admit_logic(&mut core).expect("idempotent logic");
        assert_eq!(h1, h2);

        for entry in core.entries() {
            assert_eq!(entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS, 0);
        }

        let replayed = Core::replay(&dir).expect("replay logic from genesis");
        assert_eq!(replayed.entries().len(), core.entries().len());
        let _ = fs::remove_dir_all(&dir);
    }
}
