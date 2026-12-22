//! Pure-Rust HOL-W v2 proof stream builder & foundational logic combinators
//! (`archive/compilers/wrela_self/mine/src/proofs_holb.rs`).
//!
//! BTree-ordered, zero `unsafe`, total error returns, targeting `core/seed/build/holw-seed`
//! strictly within `ALLOWED_AXIOMS_V2 = 0x07` (`ETA | CHOICE | INFINITY`).

use std::collections::BTreeMap;

use holw_sdk::v2::{
    canon_term, encode_holb_v2, Digest128, V2Holb, V2ProofOp, V2Record, V2Term, V2Type,
    V2_CONST_CHOICE, V2_CONST_EQ,
};

// Shared Stage 4/5 IDs referenced by builder helpers
pub const TY_PAIR: u32 = 0x3000_0022;
pub const C_PAIR_MK: u32 = 0x3000_0025;
pub const TY_NAT: u32 = 0x3000_0104;
pub const C_NAT_ZERO: u32 = 0x3000_0107;
pub const C_NAT_SUC: u32 = 0x3000_0108;
pub const TY_LIST: u32 = 0x3000_0123;
pub const TY_EFFECT: u32 = 0x3023_0000;

pub const C_T: u32 = 0x3020_0060;
pub const C_F: u32 = 0x3020_0061;
pub const C_AND: u32 = 0x3020_0062;
pub const C_IMP: u32 = 0x3020_0063;
pub const C_NOT: u32 = 0x3020_0064;
pub const C_FORALL: u32 = 0x3020_0065;
pub const C_EXISTS: u32 = 0x3020_0066;
pub const C_OR: u32 = 0x3020_0067;

// ============================================================================
// Type & Term Constructors
// ============================================================================

pub fn ty_bool() -> V2Type {
    V2Type::bool_ty()
}
pub fn ty_ind() -> V2Type {
    V2Type::ind_ty()
}
pub fn ty_fun(a: V2Type, b: V2Type) -> V2Type {
    V2Type::fun_ty(a, b)
}
pub fn ty_pair(a: V2Type, b: V2Type) -> V2Type {
    V2Type::app(TY_PAIR, vec![a, b])
}
pub fn ty_nat() -> V2Type {
    V2Type::app(TY_NAT, vec![])
}
pub fn ty_list(a: V2Type) -> V2Type {
    V2Type::app(TY_LIST, vec![a])
}
pub fn ty_nib() -> V2Type {
    ty_pair(ty_pair(ty_bool(), ty_bool()), ty_pair(ty_bool(), ty_bool()))
}
pub fn ty_byte() -> V2Type {
    ty_pair(ty_nib(), ty_nib())
}
pub fn ty_bytes() -> V2Type {
    ty_list(ty_byte())
}
pub fn ty_effect() -> V2Type {
    V2Type::app(TY_EFFECT, vec![])
}
pub fn ty_list_rep(a: V2Type) -> V2Type {
    ty_fun(ty_nat(), ty_fun(a, ty_bool()))
}

pub fn c0(ext: u32) -> V2Term {
    V2Term::const0(ext)
}
pub fn ct(ext: u32, tys: Vec<V2Type>) -> V2Term {
    V2Term::Const(ext, tys)
}
pub fn app(f: V2Term, a: V2Term) -> V2Term {
    V2Term::app(f, a)
}
pub fn app2(f: V2Term, a: V2Term, b: V2Term) -> V2Term {
    app(app(f, a), b)
}
pub fn app3(f: V2Term, a: V2Term, b: V2Term, c: V2Term) -> V2Term {
    app(app2(f, a, b), c)
}
pub fn lam(ty: V2Type, body: V2Term) -> V2Term {
    V2Term::abs(ty, body)
}
pub fn bv(i: u32, ty: V2Type) -> V2Term {
    V2Term::BVar(i, ty)
}
pub fn fv(id: u32, ty: V2Type) -> V2Term {
    V2Term::FVar(id, ty)
}
pub fn eq(ty: V2Type, l: V2Term, r: V2Term) -> V2Term {
    V2Term::eq_typed(ty, l, r)
}
pub fn mk_pair(ta: V2Type, tb: V2Type, a: V2Term, b: V2Term) -> V2Term {
    app2(ct(C_PAIR_MK, vec![ta, tb]), a, b)
}
pub fn mk_nat_lit(n: u32) -> V2Term {
    let mut t = c0(C_NAT_ZERO);
    for _ in 0..n {
        t = app(c0(C_NAT_SUC), t);
    }
    t
}

pub fn prim_t() -> V2Term {
    let id = lam(ty_bool(), bv(0, ty_bool()));
    eq(ty_fun(ty_bool(), ty_bool()), id.clone(), id)
}
pub fn prim_f() -> V2Term {
    let id = lam(ty_bool(), bv(0, ty_bool()));
    let kt = lam(ty_bool(), prim_t());
    eq(ty_fun(ty_bool(), ty_bool()), id, kt)
}
pub fn prim_and(p: V2Term, q: V2Term) -> V2Term {
    let fty = ty_fun(ty_bool(), ty_fun(ty_bool(), ty_bool()));
    let l = lam(
        fty.clone(),
        app2(bv(0, fty.clone()), shift(p, 1, 0), shift(q, 1, 0)),
    );
    let r = lam(fty.clone(), app2(bv(0, fty), prim_t(), prim_t()));
    eq(
        ty_fun(ty_fun(ty_bool(), ty_fun(ty_bool(), ty_bool())), ty_bool()),
        l,
        r,
    )
}
pub fn prim_imp(p: V2Term, q: V2Term) -> V2Term {
    eq(ty_bool(), prim_and(p.clone(), q), p)
}
pub fn prim_not(p: V2Term) -> V2Term {
    prim_imp(p, prim_f())
}
pub fn prim_forall(dom: V2Type, body: V2Term) -> V2Term {
    eq(
        ty_fun(dom.clone(), ty_bool()),
        lam(dom.clone(), body),
        lam(dom, prim_t()),
    )
}
pub fn prim_exists(dom: V2Type, body: V2Term) -> V2Term {
    let inner = prim_forall(dom, prim_imp(shift(body, 1, 1), bv(1, ty_bool())));
    prim_forall(ty_bool(), prim_imp(inner, bv(0, ty_bool())))
}
pub fn prim_cond(ty: V2Type, c: V2Term, t_br: V2Term, f_br: V2Term) -> V2Term {
    let pred = lam(
        ty.clone(),
        prim_and(
            prim_imp(
                shift(c.clone(), 1, 0),
                eq(ty.clone(), bv(0, ty.clone()), shift(t_br, 1, 0)),
            ),
            prim_imp(
                prim_not(shift(c, 1, 0)),
                eq(ty.clone(), bv(0, ty.clone()), shift(f_br, 1, 0)),
            ),
        ),
    );
    app(ct(V2_CONST_CHOICE, vec![ty]), pred)
}

pub fn shift(t: V2Term, delta: u32, cutoff: u32) -> V2Term {
    match t {
        V2Term::BVar(i, ty) => {
            if i >= cutoff {
                V2Term::BVar(i + delta, ty)
            } else {
                V2Term::BVar(i, ty)
            }
        }
        V2Term::FVar(_, _) | V2Term::Const(_, _) => t,
        V2Term::App(f, a) => V2Term::app(shift(*f, delta, cutoff), shift(*a, delta, cutoff)),
        V2Term::Abs(dom, body) => V2Term::abs(dom, shift(*body, delta, cutoff + 1)),
    }
}

pub fn abstract_fvar(t: &V2Term, fvar_id: u32, depth: u32) -> V2Term {
    match t {
        V2Term::FVar(id, ty) if *id == fvar_id => V2Term::BVar(depth, ty.clone()),
        V2Term::FVar(_, _) | V2Term::Const(_, _) => t.clone(),
        V2Term::BVar(i, ty) => V2Term::BVar(*i, ty.clone()),
        V2Term::App(f, a) => V2Term::app(
            abstract_fvar(f, fvar_id, depth),
            abstract_fvar(a, fvar_id, depth),
        ),
        V2Term::Abs(dom, body) => {
            V2Term::abs(dom.clone(), abstract_fvar(body, fvar_id, depth + 1))
        }
    }
}

pub fn subst_bvar(t: &V2Term, depth: u32, repl: &V2Term) -> V2Term {
    match t {
        V2Term::BVar(i, ty) => {
            if *i == depth {
                shift(repl.clone(), depth, 0)
            } else if *i > depth {
                V2Term::BVar(*i - 1, ty.clone())
            } else {
                V2Term::BVar(*i, ty.clone())
            }
        }
        V2Term::FVar(_, _) | V2Term::Const(_, _) => t.clone(),
        V2Term::App(f, a) => V2Term::app(subst_bvar(f, depth, repl), subst_bvar(a, depth, repl)),
        V2Term::Abs(dom, body) => V2Term::abs(dom.clone(), subst_bvar(body, depth + 1, repl)),
    }
}

pub fn subst_tyvars_type(ty: &V2Type, subst: &[(u16, V2Type)]) -> V2Type {
    match ty {
        V2Type::Var(v) => {
            for (k, r) in subst {
                if k == v {
                    return r.clone();
                }
            }
            V2Type::Var(*v)
        }
        V2Type::App(c, args) => V2Type::App(
            *c,
            args.iter().map(|a| subst_tyvars_type(a, subst)).collect(),
        ),
    }
}

pub fn subst_tyvars_term(tm: &V2Term, subst: &[(u16, V2Type)]) -> V2Term {
    match tm {
        V2Term::BVar(i, ty) => V2Term::BVar(*i, subst_tyvars_type(ty, subst)),
        V2Term::FVar(id, ty) => V2Term::FVar(*id, subst_tyvars_type(ty, subst)),
        V2Term::Const(ext, tys) => V2Term::Const(
            *ext,
            tys.iter().map(|t| subst_tyvars_type(t, subst)).collect(),
        ),
        V2Term::App(f, a) => V2Term::app(
            subst_tyvars_term(f, subst),
            subst_tyvars_term(a, subst),
        ),
        V2Term::Abs(dom, body) => V2Term::abs(
            subst_tyvars_type(dom, subst),
            subst_tyvars_term(body, subst),
        ),
    }
}

pub fn subst_tyvar_term(tm: &V2Term, tv: u16, repl: &V2Type) -> V2Term {
    subst_tyvars_term(tm, &[(tv, repl.clone())])
}

pub fn subst_fvars_term(tm: &V2Term, subst: &[(u32, V2Type, V2Term)]) -> V2Term {
    match tm {
        V2Term::FVar(id, ty) => {
            for (fid, fty, repl) in subst {
                if fid == id && fty == ty {
                    return repl.clone();
                }
            }
            tm.clone()
        }
        V2Term::BVar(_, _) | V2Term::Const(_, _) => tm.clone(),
        V2Term::App(f, a) => V2Term::app(
            subst_fvars_term(f, subst),
            subst_fvars_term(a, subst),
        ),
        V2Term::Abs(dom, body) => {
            let shifted: Vec<(u32, V2Type, V2Term)> = subst
                .iter()
                .map(|(id, ty, r)| (*id, ty.clone(), shift(r.clone(), 1, 0)))
                .collect();
            V2Term::abs(dom.clone(), subst_fvars_term(body, &shifted))
        }
    }
}

pub fn dest_bin_const(tm: &V2Term, ext: u32) -> Result<(V2Term, V2Term), String> {
    if let V2Term::App(f, rhs) = tm {
        if let V2Term::App(c, lhs) = f.as_ref() {
            if let V2Term::Const(cid, _) = c.as_ref() {
                if *cid == ext {
                    return Ok((lhs.as_ref().clone(), rhs.as_ref().clone()));
                }
            }
        }
    }
    Err(format!("expected binary const 0x{ext:08x}"))
}

// ============================================================================
// Pure-Rust HOL-W v2 Proof Stream Builder
// ============================================================================

/// Pre-loaded step indices for `0x3020` logic constants inside a single proof builder.
#[derive(Debug, Clone, Copy)]
pub struct LogicSteps {
    pub s_t: u32,
    pub s_f: u32,
    pub s_and: u32,
    pub s_imp: u32,
    pub s_not: u32,
    pub s_fa: u32,
    pub s_ex: u32,
    pub s_or: u32,
}

pub struct HolbBuilder {
    pub records: Vec<V2Record>,
    ty_pool: BTreeMap<Vec<u8>, u32>,
    tm_pool: BTreeMap<Vec<u8>, u32>,
    n_ty: u32,
    n_tm: u32,
    n_op: u32,
    step_concls: Vec<V2Term>,
    next_fvar: u32,
}

impl HolbBuilder {
    pub fn new() -> Self {
        Self {
            records: Vec::new(),
            ty_pool: BTreeMap::new(),
            tm_pool: BTreeMap::new(),
            n_ty: 0,
            n_tm: 0,
            n_op: 0,
            step_concls: Vec::new(),
            next_fvar: 50_000,
        }
    }

    pub fn fresh_fvar(&mut self) -> u32 {
        let id = self.next_fvar;
        self.next_fvar += 1;
        id
    }

    pub fn load_logic(
        &mut self,
        def_digests: &BTreeMap<u32, (Digest128, V2Term)>,
    ) -> Result<LogicSteps, String> {
        let get = |id: u32| -> Result<(Digest128, V2Term), String> {
            def_digests
                .get(&id)
                .cloned()
                .ok_or_else(|| format!("missing logic def 0x{id:08x}"))
        };
        let (dt, ct_c) = get(C_T)?;
        let (df, cf_c) = get(C_F)?;
        let (da, ca_c) = get(C_AND)?;
        let (di, ci_c) = get(C_IMP)?;
        let (dn, cn_c) = get(C_NOT)?;
        let (dfa, cfa_c) = get(C_FORALL)?;
        let (dex, cex_c) = get(C_EXISTS)?;
        let (dor, cor_c) = get(C_OR)?;
        Ok(LogicSteps {
            s_t: self.ref_thm(dt, ct_c),
            s_f: self.ref_thm(df, cf_c),
            s_and: self.ref_thm(da, ca_c),
            s_imp: self.ref_thm(di, ci_c),
            s_not: self.ref_thm(dn, cn_c),
            s_fa: self.ref_thm(dfa, cfa_c),
            s_ex: self.ref_thm(dex, cex_c),
            s_or: self.ref_thm(dor, cor_c),
        })
    }

    pub fn intern_ty(&mut self, ty: &V2Type) -> Result<u32, String> {
        let key = holw_sdk::v2::canon_type(ty).map_err(|e| e.to_string())?;
        if let Some(&id) = self.ty_pool.get(&key) {
            return Ok(id);
        }
        let rec = match ty {
            V2Type::Var(v) => V2Record::TyVar { var_id: *v },
            V2Type::App(ctor, args) => {
                let mut a_ids = Vec::with_capacity(args.len());
                for a in args {
                    a_ids.push(self.intern_ty(a)?);
                }
                V2Record::TyApp {
                    ctor_ext: *ctor,
                    args: a_ids,
                }
            }
        };
        let id = self.n_ty;
        self.n_ty += 1;
        self.records.push(rec);
        self.ty_pool.insert(key, id);
        Ok(id)
    }

    pub fn intern_tm(&mut self, tm: &V2Term) -> Result<u32, String> {
        let key = canon_term(tm).map_err(|e| e.to_string())?;
        if let Some(&id) = self.tm_pool.get(&key) {
            return Ok(id);
        }
        let rec = match tm {
            V2Term::BVar(idx, ty) => {
                let ty_id = self.intern_ty(ty)?;
                V2Record::TmBVar {
                    idx: *idx,
                    ty_idx: ty_id,
                }
            }
            V2Term::FVar(id, ty) => {
                let ty_id = self.intern_ty(ty)?;
                V2Record::TmFVar {
                    id: *id,
                    ty_idx: ty_id,
                }
            }
            V2Term::Const(ext, tys) => {
                let mut t_ids = Vec::with_capacity(tys.len());
                for t in tys {
                    t_ids.push(self.intern_ty(t)?);
                }
                V2Record::TmConst {
                    const_ext: *ext,
                    ty_args: t_ids,
                }
            }
            V2Term::App(f, a) => {
                let f_id = self.intern_tm(f)?;
                let a_id = self.intern_tm(a)?;
                V2Record::TmApp {
                    fn_idx: f_id,
                    arg_idx: a_id,
                }
            }
            V2Term::Abs(dom, body) => {
                let d_id = self.intern_ty(dom)?;
                let b_id = self.intern_tm(body)?;
                V2Record::TmAbs {
                    dom_ty_idx: d_id,
                    body_tm_idx: b_id,
                }
            }
        };
        let id = self.n_tm;
        self.n_tm += 1;
        self.records.push(rec);
        self.tm_pool.insert(key, id);
        Ok(id)
    }

    pub fn push_op(&mut self, op: V2ProofOp, concl: V2Term) -> u32 {
        let id = self.n_op;
        self.n_op += 1;
        self.records.push(V2Record::Op(op));
        self.step_concls.push(concl);
        id
    }

    pub fn concl(&self, s: u32) -> Result<&V2Term, String> {
        self.step_concls
            .get(s as usize)
            .ok_or_else(|| format!("step {s} out of bounds"))
    }

    pub fn dest_eq(&self, s: u32) -> Result<(V2Type, V2Term, V2Term), String> {
        let c = self.concl(s)?;
        if let V2Term::App(f, rhs) = c {
            if let V2Term::App(eq_c, lhs) = f.as_ref() {
                if let V2Term::Const(V2_CONST_EQ, tys) = eq_c.as_ref() {
                    if let Some(ty) = tys.first() {
                        return Ok((ty.clone(), lhs.as_ref().clone(), rhs.as_ref().clone()));
                    }
                }
            }
        }
        Err(format!("step {s} conclusion is not an equality"))
    }

    // ---- Primitive 14 Kernel Ops ----

    pub fn refl(&mut self, t: &V2Term, ty: V2Type) -> Result<u32, String> {
        let tid = self.intern_tm(t)?;
        Ok(self.push_op(V2ProofOp::Refl { term: tid }, eq(ty, t.clone(), t.clone())))
    }

    pub fn trans(&mut self, s1: u32, s2: u32) -> Result<u32, String> {
        let (ty, lhs, _) = self.dest_eq(s1)?;
        let (_, _, rhs) = self.dest_eq(s2)?;
        Ok(self.push_op(V2ProofOp::Trans { s1, s2 }, eq(ty, lhs, rhs)))
    }

    pub fn mk_comb(&mut self, s_fn: u32, s_arg: u32) -> Result<u32, String> {
        let (fn_ty, f1, f2) = self.dest_eq(s_fn)?;
        let (_, a1, a2) = self.dest_eq(s_arg)?;
        let cod = match fn_ty {
            V2Type::App(1, args) if args.len() == 2 => args[1].clone(),
            _ => return Err("mk_comb: non-function eq".to_owned()),
        };
        Ok(self.push_op(
            V2ProofOp::MkComb {
                s1: s_fn,
                s2: s_arg,
            },
            eq(cod, app(f1, a1), app(f2, a2)),
        ))
    }

    pub fn abs(&mut self, dom: V2Type, fvar_id: u32, s: u32) -> Result<u32, String> {
        let (body_ty, l, r) = self.dest_eq(s)?;
        let al = lam(dom.clone(), abstract_fvar(&l, fvar_id, 0));
        let ar = lam(dom.clone(), abstract_fvar(&r, fvar_id, 0));
        let dom_id = self.intern_ty(&dom)?;
        Ok(self.push_op(
            V2ProofOp::Abs {
                ty: dom_id,
                fvar_id,
                step: s,
            },
            eq(ty_fun(dom, body_ty), al, ar),
        ))
    }

    pub fn beta(&mut self, abs_tm: &V2Term, arg_tm: &V2Term, res_ty: V2Type) -> Result<u32, String> {
        let V2Term::Abs(_, body) = abs_tm else {
            return Err("beta: not an abstraction".to_owned());
        };
        let reduced = subst_bvar(body, 0, arg_tm);
        let a_id = self.intern_tm(abs_tm)?;
        let x_id = self.intern_tm(arg_tm)?;
        Ok(self.push_op(
            V2ProofOp::Beta {
                abs_t: a_id,
                arg: x_id,
            },
            eq(res_ty, app(abs_tm.clone(), arg_tm.clone()), reduced),
        ))
    }

    pub fn assume(&mut self, p: &V2Term) -> Result<u32, String> {
        let pid = self.intern_tm(p)?;
        Ok(self.push_op(V2ProofOp::Assume { prop: pid }, p.clone()))
    }

    pub fn eq_mp(&mut self, s_eq: u32, s_p: u32) -> Result<u32, String> {
        let (_, _, rhs) = self.dest_eq(s_eq)?;
        Ok(self.push_op(V2ProofOp::EqMp { s_eq, s_p }, rhs))
    }

    pub fn eq_mp_rev(&mut self, s_eq: u32, s_q: u32) -> Result<u32, String> {
        let rev = self.sym(s_eq)?;
        self.eq_mp(rev, s_q)
    }

    pub fn deduct_antisym(&mut self, s1: u32, s2: u32) -> Result<u32, String> {
        let c1 = self.concl(s1)?.clone();
        let c2 = self.concl(s2)?.clone();
        Ok(self.push_op(
            V2ProofOp::DeductAntisym { s1, s2 },
            eq(ty_bool(), c1, c2),
        ))
    }

    pub fn inst_type(&mut self, step: u32, subst: &[(u16, V2Type)]) -> Result<u32, String> {
        let new_concl = subst_tyvars_term(self.concl(step)?, subst);
        let mut wire = Vec::with_capacity(subst.len());
        for (tv, ty) in subst {
            wire.push((*tv, self.intern_ty(ty)?));
        }
        Ok(self.push_op(V2ProofOp::InstType { step, subst: wire }, new_concl))
    }

    pub fn inst_term(
        &mut self,
        step: u32,
        subst: &[(u32, V2Type, V2Term)],
    ) -> Result<u32, String> {
        let new_concl = subst_fvars_term(self.concl(step)?, subst);
        let mut wire = Vec::with_capacity(subst.len());
        for (fid, ty, repl) in subst {
            let tid = self.intern_ty(ty)?;
            let rid = self.intern_tm(repl)?;
            wire.push((*fid, tid, rid));
        }
        Ok(self.push_op(V2ProofOp::InstTerm { step, subst: wire }, new_concl))
    }

    pub fn def_type(
        &mut self,
        ext_id: u32,
        arity: u16,
        abs_ext: u32,
        rep_ext: u32,
        wit_step: u32,
    ) -> Result<u32, String> {
        let tvs: Vec<V2Type> = (0..arity).map(V2Type::Var).collect();
        let tn = V2Type::app(ext_id, tvs.clone());
        let ac = ct(abs_ext, tvs.clone());
        let rc = ct(rep_ext, tvs);
        let lhs = lam(tn.clone(), app(ac, app(rc, bv(0, tn.clone()))));
        let rhs = lam(tn.clone(), bv(0, tn.clone()));
        Ok(self.push_op(
            V2ProofOp::DefType {
                ty_ext: ext_id,
                arity,
                abs_ext,
                rep_ext,
                s_wit: wit_step,
            },
            eq(ty_fun(tn.clone(), tn), lhs, rhs),
        ))
    }

    pub fn axiom(&mut self, k: u8, concl: V2Term) -> u32 {
        self.push_op(V2ProofOp::Axiom { k }, concl)
    }

    pub fn ref_thm(&mut self, digest: Digest128, concl: V2Term) -> u32 {
        self.push_op(V2ProofOp::RefThm { digest }, concl)
    }

    // ---- Equality & Beta Unfolding Helpers ----

    pub fn sym(&mut self, s: u32) -> Result<u32, String> {
        let (ty, a, _) = self.dest_eq(s)?;
        let eq_c = ct(V2_CONST_EQ, vec![ty.clone()]);
        let eq_ty = ty_fun(ty.clone(), ty_fun(ty.clone(), ty_bool()));
        let r1 = self.refl(&eq_c, eq_ty)?;
        let r2 = self.mk_comb(r1, s)?;
        let r3 = self.refl(&a, ty)?;
        let r4 = self.mk_comb(r2, r3)?;
        self.eq_mp(r4, r3)
    }

    pub fn app_eq(&mut self, f: &V2Term, f_ty: V2Type, s_arg: u32) -> Result<u32, String> {
        let rf = self.refl(f, f_ty)?;
        self.mk_comb(rf, s_arg)
    }

    pub fn app2_eq(
        &mut self,
        f: &V2Term,
        f_ty: V2Type,
        s_a: u32,
        s_b: u32,
    ) -> Result<u32, String> {
        let s1 = self.app_eq(f, f_ty, s_a)?;
        self.mk_comb(s1, s_b)
    }

    /// Apply a theorem `⊢ f = (λx. body)` to `arg` and beta-reduce: `⊢ f arg = body[arg/x]`.
    pub fn apply_def_1(
        &mut self,
        s_def: u32,
        arg: &V2Term,
        arg_ty: V2Type,
        res_ty: V2Type,
    ) -> Result<u32, String> {
        let (_, _, rhs) = self.dest_eq(s_def)?;
        let ra = self.refl(arg, arg_ty)?;
        let c1 = self.mk_comb(s_def, ra)?;
        let b1 = self.beta(&rhs, arg, res_ty)?;
        self.trans(c1, b1)
    }

    /// Apply `⊢ f = (λx y. body)` to `(a, b)` and beta-reduce both.
    pub fn apply_def_2(
        &mut self,
        s_def: u32,
        a: &V2Term,
        ta: V2Type,
        b: &V2Term,
        tb: V2Type,
        res_ty: V2Type,
    ) -> Result<u32, String> {
        let s1 = self.apply_def_1(s_def, a, ta, ty_fun(tb.clone(), res_ty.clone()))?;
        self.apply_def_1(s1, b, tb, res_ty)
    }

    /// Apply `⊢ f = (λx y z. body)` to `(a, b, c)` and beta-reduce all three.
    #[allow(clippy::too_many_arguments)]
    pub fn apply_def_3(
        &mut self,
        s_def: u32,
        a: &V2Term,
        ta: V2Type,
        b: &V2Term,
        tb: V2Type,
        c: &V2Term,
        tc: V2Type,
        res_ty: V2Type,
    ) -> Result<u32, String> {
        let s1 = self.apply_def_2(
            s_def,
            a,
            ta,
            b,
            tb,
            ty_fun(tc.clone(), res_ty.clone()),
        )?;
        self.apply_def_1(s1, c, tc, res_ty)
    }

    /// Derive `⊢ (λx:dom. f x) = f` via `AXIOM(ETA)`.
    pub fn eta_rule(&mut self, dom: V2Type, cod: V2Type, f: &V2Term) -> Result<u32, String> {
        let t0 = V2Type::Var(0);
        let t1 = V2Type::Var(1);
        let ft = ty_fun(t0.clone(), t1.clone());
        let fv0 = fv(0, ft.clone());
        let ax_concl = eq(ft, lam(t0.clone(), app(fv0.clone(), bv(0, t0))), fv0);
        let s_ax = self.axiom(0, ax_concl);
        let s_ty = self.inst_type(s_ax, &[(0, dom.clone()), (1, cod.clone())])?;
        self.inst_term(s_ty, &[(0, ty_fun(dom, cod), f.clone())])
    }

    /// Derive `⊢ prim_imp (pred wit) (pred (ε pred))` via `AXIOM(CHOICE)`.
    pub fn choice_inst(&mut self, ty: V2Type, pred: &V2Term, wit: &V2Term) -> Result<u32, String> {
        let t0 = V2Type::Var(0);
        let p_var = fv(0, ty_fun(t0.clone(), ty_bool()));
        let x_var = fv(1, t0.clone());
        let ax_concl = prim_imp(
            app(p_var.clone(), x_var),
            app(
                p_var.clone(),
                app(ct(V2_CONST_CHOICE, vec![t0]), p_var),
            ),
        );
        let s_ax = self.axiom(1, ax_concl);
        let s_ty = self.inst_type(s_ax, &[(0, ty.clone())])?;
        self.inst_term(
            s_ty,
            &[
                (0, ty_fun(ty.clone(), ty_bool()), pred.clone()),
                (1, ty, wit.clone()),
            ],
        )
    }

    /// Given `s_pw : Γ ⊢ pred wit`, derive `Γ ⊢ pred (ε pred)` via `AXIOM(CHOICE)`.
    pub fn choice_apply(
        &mut self,
        ty: V2Type,
        pred: &V2Term,
        wit: &V2Term,
        s_pw: u32,
    ) -> Result<u32, String> {
        let s_ch = self.choice_inst(ty, pred, wit)?;
        self.prim_imp_elim(s_ch, s_pw)
    }

    // ---- Primitive (`prim_*`) Logic Combinators ----

    pub fn prove_prim_true(&mut self) -> Result<u32, String> {
        let id = lam(ty_bool(), bv(0, ty_bool()));
        self.refl(&id, ty_fun(ty_bool(), ty_bool()))
    }

    pub fn eqt_intro(&mut self, s_p: u32) -> Result<u32, String> {
        let pt = self.prove_prim_true()?;
        self.deduct_antisym(s_p, pt)
    }

    pub fn eqt_elim(&mut self, s_eq: u32) -> Result<u32, String> {
        let s_sym = self.sym(s_eq)?;
        let pt = self.prove_prim_true()?;
        self.eq_mp(s_sym, pt)
    }

    pub fn prim_false_elim(&mut self, s_f: u32, target: &V2Term) -> Result<u32, String> {
        // s_f : ⊢ (λb. b) = (λb. prim_t)
        let (_, l_lam, r_lam) = self.dest_eq(s_f)?;
        let rt = self.refl(target, ty_bool())?;
        let c1 = self.mk_comb(s_f, rt)?;
        let bl = self.beta(&l_lam, target, ty_bool())?;
        let br = self.beta(&r_lam, target, ty_bool())?;
        let bl_s = self.sym(bl)?;
        let t1 = self.trans(bl_s, c1)?;
        let eq_pt = self.trans(t1, br)?;
        self.eqt_elim(eq_pt)
    }

    pub fn prim_and_intro(&mut self, s_p: u32, s_q: u32) -> Result<u32, String> {
        let p_eq = self.eqt_intro(s_p)?;
        let q_eq = self.eqt_intro(s_q)?;
        let fid = self.fresh_fvar();
        let fty = ty_fun(ty_bool(), ty_fun(ty_bool(), ty_bool()));
        let f_v = fv(fid, fty.clone());
        let rf = self.refl(&f_v, fty.clone())?;
        let fp = self.mk_comb(rf, p_eq)?;
        let fpq = self.mk_comb(fp, q_eq)?;
        self.abs(fty, fid, fpq)
    }

    pub fn prim_and_elim1(&mut self, s: u32, p: &V2Term, q: &V2Term) -> Result<u32, String> {
        let k1 = lam(ty_bool(), lam(ty_bool(), bv(1, ty_bool())));
        let fty = ty_fun(ty_bool(), ty_fun(ty_bool(), ty_bool()));
        let rk = self.refl(&k1, fty)?;
        let applied = self.mk_comb(s, rk)?;
        let (_, l_lam, r_lam) = self.dest_eq(s)?;
        let rq = self.refl(q, ty_bool())?;
        let lb1 = self.beta(&l_lam, &k1, ty_bool())?;
        let lb2 = self.beta(&k1, p, ty_fun(ty_bool(), ty_bool()))?;
        let lb3 = self.mk_comb(lb2, rq)?;
        let (_, _, kp) = self.dest_eq(lb2)?;
        let lb4 = self.beta(&kp, q, ty_bool())?;
        let l1 = self.trans(lb3, lb4)?;
        let l_full = self.trans(lb1, l1)?;

        let pt = prim_t();
        let rpt = self.refl(&pt, ty_bool())?;
        let rb1 = self.beta(&r_lam, &k1, ty_bool())?;
        let rb2 = self.beta(&k1, &pt, ty_fun(ty_bool(), ty_bool()))?;
        let rb3 = self.mk_comb(rb2, rpt)?;
        let (_, _, kpt) = self.dest_eq(rb2)?;
        let rb4 = self.beta(&kpt, &pt, ty_bool())?;
        let r1 = self.trans(rb3, rb4)?;
        let r_full = self.trans(rb1, r1)?;

        let l_sym = self.sym(l_full)?;
        let p_eq_rk = self.trans(l_sym, applied)?;
        let p_eq_pt = self.trans(p_eq_rk, r_full)?;
        self.eqt_elim(p_eq_pt)
    }

    pub fn prim_and_elim2(&mut self, s: u32, p: &V2Term, q: &V2Term) -> Result<u32, String> {
        let k2 = lam(ty_bool(), lam(ty_bool(), bv(0, ty_bool())));
        let fty = ty_fun(ty_bool(), ty_fun(ty_bool(), ty_bool()));
        let rk = self.refl(&k2, fty)?;
        let applied = self.mk_comb(s, rk)?;
        let (_, l_lam, r_lam) = self.dest_eq(s)?;
        let rq = self.refl(q, ty_bool())?;
        let lb1 = self.beta(&l_lam, &k2, ty_bool())?;
        let lb2 = self.beta(&k2, p, ty_fun(ty_bool(), ty_bool()))?;
        let lb3 = self.mk_comb(lb2, rq)?;
        let (_, _, kp) = self.dest_eq(lb2)?;
        let lb4 = self.beta(&kp, q, ty_bool())?;
        let l1 = self.trans(lb3, lb4)?;
        let l_full = self.trans(lb1, l1)?;

        let pt = prim_t();
        let rpt = self.refl(&pt, ty_bool())?;
        let rb1 = self.beta(&r_lam, &k2, ty_bool())?;
        let rb2 = self.beta(&k2, &pt, ty_fun(ty_bool(), ty_bool()))?;
        let rb3 = self.mk_comb(rb2, rpt)?;
        let (_, _, kpt) = self.dest_eq(rb2)?;
        let rb4 = self.beta(&kpt, &pt, ty_bool())?;
        let r1 = self.trans(rb3, rb4)?;
        let r_full = self.trans(rb1, r1)?;

        let l_sym = self.sym(l_full)?;
        let q_eq_rk = self.trans(l_sym, applied)?;
        let q_eq_pt = self.trans(q_eq_rk, r_full)?;
        self.eqt_elim(q_eq_pt)
    }

    pub fn prim_imp_intro(&mut self, p: &V2Term, s_q: u32) -> Result<u32, String> {
        let q = self.concl(s_q)?.clone();
        let hp = self.assume(p)?;
        let s_and = self.prim_and_intro(hp, s_q)?;
        let and_pq = prim_and(p.clone(), q.clone());
        let h_and = self.assume(&and_pq)?;
        let s_p = self.prim_and_elim1(h_and, p, &q)?;
        self.deduct_antisym(s_and, s_p)
    }

    pub fn prim_imp_elim(&mut self, s_imp: u32, s_p: u32) -> Result<u32, String> {
        // s_imp : ⊢ prim_and(p, q) = p
        let (_, and_pq, p) = self.dest_eq(s_imp)?;
        // extract q from prim_and(p, q) = ((λf. f p q) = (λf. f T T))
        let q = match &and_pq {
            V2Term::App(lhs_eq, _) => match lhs_eq.as_ref() {
                V2Term::App(_, lam_f) => match lam_f.as_ref() {
                    V2Term::Abs(_, body) => match body.as_ref() {
                        V2Term::App(_, q_shifted) => unshift_one_strict(q_shifted),
                        _ => return Err("prim_imp_elim: malformed prim_and".to_owned()),
                    },
                    _ => return Err("prim_imp_elim: malformed prim_and".to_owned()),
                },
                _ => return Err("prim_imp_elim: malformed prim_and".to_owned()),
            },
            _ => return Err("prim_imp_elim: malformed prim_and".to_owned()),
        };
        let rev = self.sym(s_imp)?;
        let s_and = self.eq_mp(rev, s_p)?;
        self.prim_and_elim2(s_and, &p, &q)
    }

    pub fn prim_not_intro(&mut self, p: &V2Term, s_f: u32) -> Result<u32, String> {
        self.prim_imp_intro(p, s_f)
    }

    pub fn prim_not_elim(&mut self, s_np: u32, s_p: u32) -> Result<u32, String> {
        self.prim_imp_elim(s_np, s_p)
    }

    pub fn prim_forall_intro(&mut self, dom: V2Type, fvar_id: u32, s: u32) -> Result<u32, String> {
        let s_pt = self.eqt_intro(s)?;
        self.abs(dom, fvar_id, s_pt)
    }

    pub fn prim_forall_elim(
        &mut self,
        dom: V2Type,
        s_fa: u32,
        arg: &V2Term,
    ) -> Result<u32, String> {
        let (_, l_lam, r_lam) = self.dest_eq(s_fa)?;
        let ra = self.refl(arg, dom)?;
        let c1 = self.mk_comb(s_fa, ra)?;
        let bl = self.beta(&l_lam, arg, ty_bool())?;
        let br = self.beta(&r_lam, arg, ty_bool())?;
        let bl_s = self.sym(bl)?;
        let t1 = self.trans(bl_s, c1)?;
        let eq_pt = self.trans(t1, br)?;
        self.eqt_elim(eq_pt)
    }

    /// Derive `Γ ⊢ prim_exists(dom, body)` from `s_body : Γ ⊢ body[wit/0]`.
    pub fn prim_exists_intro(
        &mut self,
        dom: V2Type,
        body: &V2Term,
        wit: &V2Term,
        s_body: u32,
    ) -> Result<u32, String> {
        let qid = self.fresh_fvar();
        let q = fv(qid, ty_bool());
        let fa_tm = prim_forall(dom.clone(), prim_imp(body.clone(), shift(q.clone(), 1, 0)));
        let h_fa = self.assume(&fa_tm)?;
        let s_imp_q = self.prim_forall_elim(dom, h_fa, wit)?;
        let s_q = self.prim_imp_elim(s_imp_q, s_body)?;
        let s_outer = self.prim_imp_intro(&fa_tm, s_q)?;
        self.prim_forall_intro(ty_bool(), qid, s_outer)
    }

    /// Derive `Γ1 ∪ Γ2 ⊢ goal` from `s_ex : Γ1 ⊢ prim_exists(dom, body)` and
    /// `s_goal : {body[fv(xid)/0]} ∪ Γ2 ⊢ goal` (`xid` not free in `goal` or `Γ2`).
    pub fn prim_exists_elim(
        &mut self,
        dom: V2Type,
        s_ex: u32,
        xid: u32,
        s_body_hyp: &V2Term,
        s_goal: u32,
    ) -> Result<u32, String> {
        let goal = self.concl(s_goal)?.clone();
        let s_imp = self.prim_imp_intro(s_body_hyp, s_goal)?;
        let s_fa = self.prim_forall_intro(dom, xid, s_imp)?;
        let s_inst = self.prim_forall_elim(ty_bool(), s_ex, &goal)?;
        self.prim_imp_elim(s_inst, s_fa)
    }

    // ---- Specs `0x3020` Logic Combinators ----

    pub fn c_truth(&mut self, l: LogicSteps) -> Result<u32, String> {
        let pt = self.prove_prim_true()?;
        self.eq_mp_rev(l.s_t, pt)
    }

    pub fn c_false_elim(&mut self, l: LogicSteps, s_f: u32, target: &V2Term) -> Result<u32, String> {
        // Unfold C_F = ((λb. b) = (λb. C_T))
        let lam_eq = self.eq_mp(l.s_f, s_f)?;
        let (_, l_lam, r_lam) = self.dest_eq(lam_eq)?;
        let rt = self.refl(target, ty_bool())?;
        let c1 = self.mk_comb(lam_eq, rt)?;
        let bl = self.beta(&l_lam, target, ty_bool())?;
        let br = self.beta(&r_lam, target, ty_bool())?;
        let bl_s = self.sym(bl)?;
        let t1 = self.trans(bl_s, c1)?;
        let eq_t = self.trans(t1, br)?;
        let eq_pt = self.trans(eq_t, l.s_t)?;
        self.eqt_elim(eq_pt)
    }

    pub fn c_and_intro(&mut self, l: LogicSteps, s_p: u32, s_q: u32) -> Result<u32, String> {
        let p = self.concl(s_p)?.clone();
        let q = self.concl(s_q)?.clone();
        let t_sym = self.sym(l.s_t)?;
        let p_eq = self.eqt_intro(s_p)?;
        let q_eq = self.eqt_intro(s_q)?;
        let p_eq_t = self.trans(p_eq, t_sym)?;
        let q_eq_t = self.trans(q_eq, t_sym)?;

        let fid = self.fresh_fvar();
        let fty = ty_fun(ty_bool(), ty_fun(ty_bool(), ty_bool()));
        let f_var = fv(fid, fty.clone());
        let rf = self.refl(&f_var, fty.clone())?;
        let fp = self.mk_comb(rf, p_eq_t)?;
        let fpq = self.mk_comb(fp, q_eq_t)?;
        let abs_eq = self.abs(fty, fid, fpq)?;

        let unfolded = self.apply_def_2(l.s_and, &p, ty_bool(), &q, ty_bool(), ty_bool())?;
        self.eq_mp_rev(unfolded, abs_eq)
    }

    pub fn c_and_elim1(
        &mut self,
        l: LogicSteps,
        s: u32,
        p: &V2Term,
        q: &V2Term,
    ) -> Result<u32, String> {
        let unfolded = self.apply_def_2(l.s_and, p, ty_bool(), q, ty_bool(), ty_bool())?;
        let lam_eq = self.eq_mp(unfolded, s)?;
        let k1 = lam(ty_bool(), lam(ty_bool(), bv(1, ty_bool())));
        let fty = ty_fun(ty_bool(), ty_fun(ty_bool(), ty_bool()));
        let rk = self.refl(&k1, fty)?;
        let applied = self.mk_comb(lam_eq, rk)?;
        let (_, l_lam, r_lam) = self.dest_eq(lam_eq)?;
        let rq = self.refl(q, ty_bool())?;
        let lb1 = self.beta(&l_lam, &k1, ty_bool())?;
        let lb2 = self.beta(&k1, p, ty_fun(ty_bool(), ty_bool()))?;
        let lb3 = self.mk_comb(lb2, rq)?;
        let (_, _, kp) = self.dest_eq(lb2)?;
        let lb4 = self.beta(&kp, q, ty_bool())?;
        let l1 = self.trans(lb3, lb4)?;
        let l_full = self.trans(lb1, l1)?;

        let ct_tm = c0(C_T);
        let rt = self.refl(&ct_tm, ty_bool())?;
        let rb1 = self.beta(&r_lam, &k1, ty_bool())?;
        let rb2 = self.beta(&k1, &ct_tm, ty_fun(ty_bool(), ty_bool()))?;
        let rb3 = self.mk_comb(rb2, rt)?;
        let (_, _, kt) = self.dest_eq(rb2)?;
        let rb4 = self.beta(&kt, &ct_tm, ty_bool())?;
        let r1 = self.trans(rb3, rb4)?;
        let r_full = self.trans(rb1, r1)?;

        let l_sym = self.sym(l_full)?;
        let p_eq_rk = self.trans(l_sym, applied)?;
        let p_eq_t = self.trans(p_eq_rk, r_full)?;
        let p_eq_pt = self.trans(p_eq_t, l.s_t)?;
        self.eqt_elim(p_eq_pt)
    }

    pub fn c_and_elim2(
        &mut self,
        l: LogicSteps,
        s: u32,
        p: &V2Term,
        q: &V2Term,
    ) -> Result<u32, String> {
        let unfolded = self.apply_def_2(l.s_and, p, ty_bool(), q, ty_bool(), ty_bool())?;
        let lam_eq = self.eq_mp(unfolded, s)?;
        let k2 = lam(ty_bool(), lam(ty_bool(), bv(0, ty_bool())));
        let fty = ty_fun(ty_bool(), ty_fun(ty_bool(), ty_bool()));
        let rk = self.refl(&k2, fty)?;
        let applied = self.mk_comb(lam_eq, rk)?;
        let (_, l_lam, r_lam) = self.dest_eq(lam_eq)?;
        let rq = self.refl(q, ty_bool())?;
        let lb1 = self.beta(&l_lam, &k2, ty_bool())?;
        let lb2 = self.beta(&k2, p, ty_fun(ty_bool(), ty_bool()))?;
        let lb3 = self.mk_comb(lb2, rq)?;
        let (_, _, kp) = self.dest_eq(lb2)?;
        let lb4 = self.beta(&kp, q, ty_bool())?;
        let l1 = self.trans(lb3, lb4)?;
        let l_full = self.trans(lb1, l1)?;

        let ct_tm = c0(C_T);
        let rt = self.refl(&ct_tm, ty_bool())?;
        let rb1 = self.beta(&r_lam, &k2, ty_bool())?;
        let rb2 = self.beta(&k2, &ct_tm, ty_fun(ty_bool(), ty_bool()))?;
        let rb3 = self.mk_comb(rb2, rt)?;
        let (_, _, kt) = self.dest_eq(rb2)?;
        let rb4 = self.beta(&kt, &ct_tm, ty_bool())?;
        let r1 = self.trans(rb3, rb4)?;
        let r_full = self.trans(rb1, r1)?;

        let l_sym = self.sym(l_full)?;
        let q_eq_rk = self.trans(l_sym, applied)?;
        let q_eq_t = self.trans(q_eq_rk, r_full)?;
        let q_eq_pt = self.trans(q_eq_t, l.s_t)?;
        self.eqt_elim(q_eq_pt)
    }

    pub fn c_imp_intro(&mut self, l: LogicSteps, p: &V2Term, s_q: u32) -> Result<u32, String> {
        let q = self.concl(s_q)?.clone();
        let hp = self.assume(p)?;
        let s_and = self.c_and_intro(l, hp, s_q)?;
        let and_pq = app2(c0(C_AND), p.clone(), q.clone());
        let hand = self.assume(&and_pq)?;
        let s_p = self.c_and_elim1(l, hand, p, &q)?;
        let eq_and_p = self.deduct_antisym(s_and, s_p)?;
        let unfolded = self.apply_def_2(l.s_imp, p, ty_bool(), &q, ty_bool(), ty_bool())?;
        self.eq_mp_rev(unfolded, eq_and_p)
    }

    pub fn c_imp_elim(&mut self, l: LogicSteps, s_imp: u32, s_p: u32) -> Result<u32, String> {
        let p = self.concl(s_p)?.clone();
        let q = match self.concl(s_imp)? {
            V2Term::App(_, q_tm) => q_tm.as_ref().clone(),
            _ => return Err("c_imp_elim: not an implication".to_owned()),
        };
        let unfolded = self.apply_def_2(l.s_imp, &p, ty_bool(), &q, ty_bool(), ty_bool())?;
        let eq_and_p = self.eq_mp(unfolded, s_imp)?;
        let s_and = self.eq_mp_rev(eq_and_p, s_p)?;
        self.c_and_elim2(l, s_and, &p, &q)
    }

    pub fn c_not_intro(&mut self, l: LogicSteps, p: &V2Term, s_f: u32) -> Result<u32, String> {
        let s_imp_f = self.c_imp_intro(l, p, s_f)?;
        let unfolded = self.apply_def_1(l.s_not, p, ty_bool(), ty_bool())?;
        self.eq_mp_rev(unfolded, s_imp_f)
    }

    pub fn c_not_elim(&mut self, l: LogicSteps, s_np: u32, s_p: u32) -> Result<u32, String> {
        let p = self.concl(s_p)?.clone();
        let unfolded = self.apply_def_1(l.s_not, &p, ty_bool(), ty_bool())?;
        let s_imp_f = self.eq_mp(unfolded, s_np)?;
        self.c_imp_elim(l, s_imp_f, s_p)
    }

    pub fn c_forall_intro(
        &mut self,
        l: LogicSteps,
        dom: V2Type,
        fvar_id: u32,
        s: u32,
    ) -> Result<u32, String> {
        let t_sym = self.sym(l.s_t)?;
        let s_eq_pt = self.eqt_intro(s)?;
        let s_eq_t = self.trans(s_eq_pt, t_sym)?;
        let abs_eq = self.abs(dom.clone(), fvar_id, s_eq_t)?;
        let (_, pred_lam, _) = self.dest_eq(abs_eq)?;
        let f_inst = self.inst_type(l.s_fa, &[(0, dom.clone())])?;
        let unfolded = self.apply_def_1(f_inst, &pred_lam, ty_fun(dom, ty_bool()), ty_bool())?;
        self.eq_mp_rev(unfolded, abs_eq)
    }

    pub fn c_forall_elim(
        &mut self,
        l: LogicSteps,
        dom: V2Type,
        s_fa: u32,
        arg: &V2Term,
    ) -> Result<u32, String> {
        let pred_lam = match self.concl(s_fa)? {
            V2Term::App(_, p) => p.as_ref().clone(),
            _ => return Err("c_forall_elim: not a forall".to_owned()),
        };
        let f_inst = self.inst_type(l.s_fa, &[(0, dom.clone())])?;
        let unfolded = self.apply_def_1(
            f_inst,
            &pred_lam,
            ty_fun(dom.clone(), ty_bool()),
            ty_bool(),
        )?;
        let lam_eq = self.eq_mp(unfolded, s_fa)?;
        let (_, _, kt_lam) = self.dest_eq(lam_eq)?;
        let r_arg = self.refl(arg, dom)?;
        let app_eq = self.mk_comb(lam_eq, r_arg)?;
        let b_rhs = self.beta(&kt_lam, arg, ty_bool())?;
        let pred_arg_eq_t = self.trans(app_eq, b_rhs)?;
        if matches!(pred_lam, V2Term::Abs(_, _)) {
            let b_lhs = self.beta(&pred_lam, arg, ty_bool())?;
            let b_lhs_sym = self.sym(b_lhs)?;
            let body_eq_t = self.trans(b_lhs_sym, pred_arg_eq_t)?;
            let body_eq_pt = self.trans(body_eq_t, l.s_t)?;
            self.eqt_elim(body_eq_pt)
        } else {
            let pred_arg_eq_pt = self.trans(pred_arg_eq_t, l.s_t)?;
            self.eqt_elim(pred_arg_eq_pt)
        }
    }

    /// Derive `Γ ⊢ C_EXISTS pred_lam` from `s_pw : Γ ⊢ pred_lam wit` (or reduced `body[wit/0]`).
    pub fn c_exists_intro(
        &mut self,
        l: LogicSteps,
        dom: V2Type,
        pred_lam: &V2Term,
        wit: &V2Term,
        s_body: u32,
    ) -> Result<u32, String> {
        // Ensure we have `Γ ⊢ pred_lam wit`
        let s_pw = if matches!(pred_lam, V2Term::Abs(_, _)) {
            let b = self.beta(pred_lam, wit, ty_bool())?;
            self.eq_mp_rev(b, s_body)?
        } else {
            s_body
        };
        let qid = self.fresh_fvar();
        let q = fv(qid, ty_bool());
        let x_body = app2(
            c0(C_IMP),
            app(shift(pred_lam.clone(), 1, 0), bv(0, dom.clone())),
            shift(q.clone(), 1, 0),
        );
        let fa_tm = app(ct(C_FORALL, vec![dom.clone()]), lam(dom.clone(), x_body));
        let h_fa = self.assume(&fa_tm)?;
        let s_imp_q = self.c_forall_elim(l, dom.clone(), h_fa, wit)?;
        let s_q = self.c_imp_elim(l, s_imp_q, s_pw)?;
        let s_outer = self.c_imp_intro(l, &fa_tm, s_q)?;
        let s_all_q = self.c_forall_intro(l, ty_bool(), qid, s_outer)?;
        let ex_inst = self.inst_type(l.s_ex, &[(0, dom.clone())])?;
        let unfolded = self.apply_def_1(ex_inst, pred_lam, ty_fun(dom, ty_bool()), ty_bool())?;
        self.eq_mp_rev(unfolded, s_all_q)
    }

    /// Derive `Γ1 ∪ Γ2 ⊢ goal` from `s_ex : Γ1 ⊢ C_EXISTS pred_lam` and
    /// `s_goal : {pred_lam (fv xid)} ∪ Γ2 ⊢ goal` (or with beta-reduced body if `pred_lam` is `Abs`).
    pub fn c_exists_elim(
        &mut self,
        l: LogicSteps,
        dom: V2Type,
        s_ex: u32,
        xid: u32,
        s_goal: u32,
    ) -> Result<u32, String> {
        let pred_lam = match self.concl(s_ex)? {
            V2Term::App(_, p) => p.as_ref().clone(),
            _ => return Err("c_exists_elim: not an exists".to_owned()),
        };
        let x_var = fv(xid, dom.clone());
        let px = app(pred_lam.clone(), x_var.clone());
        // If s_goal assumed beta-reduced `body[x/0]`, bridge from `pred_lam x`!
        let s_goal_from_px = if matches!(pred_lam, V2Term::Abs(_, _)) {
            let b = self.beta(&pred_lam, &x_var, ty_bool())?;
            let (_, _, reduced) = self.dest_eq(b)?;
            let h_px = self.assume(&px)?;
            let s_red = self.eq_mp(b, h_px)?;
            let s_red_imp = self.c_imp_intro(l, &reduced, s_goal)?;
            self.c_imp_elim(l, s_red_imp, s_red)?
        } else {
            s_goal
        };
        let goal = self.concl(s_goal_from_px)?.clone();
        let s_imp = self.c_imp_intro(l, &px, s_goal_from_px)?;
        let s_fa = self.c_forall_intro(l, dom.clone(), xid, s_imp)?;

        let ex_inst = self.inst_type(l.s_ex, &[(0, dom.clone())])?;
        let unfolded = self.apply_def_1(ex_inst, &pred_lam, ty_fun(dom, ty_bool()), ty_bool())?;
        let s_all_q = self.eq_mp(unfolded, s_ex)?;
        let s_inst = self.c_forall_elim(l, ty_bool(), s_all_q, &goal)?;
        self.c_imp_elim(l, s_inst, s_fa)
    }

    pub fn c_or_intro_l(&mut self, l: LogicSteps, s_p: u32, q: &V2Term) -> Result<u32, String> {
        let p = self.concl(s_p)?.clone();
        let rid = self.fresh_fvar();
        let r = fv(rid, ty_bool());
        let pr = app2(c0(C_IMP), p.clone(), r.clone());
        let qr = app2(c0(C_IMP), q.clone(), r);
        let h_pr = self.assume(&pr)?;
        let s_r = self.c_imp_elim(l, h_pr, s_p)?;
        let s1 = self.c_imp_intro(l, &qr, s_r)?;
        let s2 = self.c_imp_intro(l, &pr, s1)?;
        let s_all = self.c_forall_intro(l, ty_bool(), rid, s2)?;
        let unfolded = self.apply_def_2(l.s_or, &p, ty_bool(), q, ty_bool(), ty_bool())?;
        self.eq_mp_rev(unfolded, s_all)
    }

    pub fn c_or_intro_r(&mut self, l: LogicSteps, p: &V2Term, s_q: u32) -> Result<u32, String> {
        let q = self.concl(s_q)?.clone();
        let rid = self.fresh_fvar();
        let r = fv(rid, ty_bool());
        let pr = app2(c0(C_IMP), p.clone(), r.clone());
        let qr = app2(c0(C_IMP), q.clone(), r);
        let h_qr = self.assume(&qr)?;
        let s_r = self.c_imp_elim(l, h_qr, s_q)?;
        let s1 = self.c_imp_intro(l, &qr, s_r)?;
        let s2 = self.c_imp_intro(l, &pr, s1)?;
        let s_all = self.c_forall_intro(l, ty_bool(), rid, s2)?;
        let unfolded = self.apply_def_2(l.s_or, p, ty_bool(), &q, ty_bool(), ty_bool())?;
        self.eq_mp_rev(unfolded, s_all)
    }

    pub fn c_or_elim(
        &mut self,
        l: LogicSteps,
        s_or: u32,
        s_pr: u32,
        s_qr: u32,
    ) -> Result<u32, String> {
        let (p, q) = dest_bin_const(self.concl(s_or)?, C_OR)?;
        let (_, r) = dest_bin_const(self.concl(s_pr)?, C_IMP)?;
        let unfolded = self.apply_def_2(l.s_or, &p, ty_bool(), &q, ty_bool(), ty_bool())?;
        let s_all = self.eq_mp(unfolded, s_or)?;
        let s_inst = self.c_forall_elim(l, ty_bool(), s_all, &r)?;
        let s_mid = self.c_imp_elim(l, s_inst, s_pr)?;
        self.c_imp_elim(l, s_mid, s_qr)
    }

    pub fn finish_bytes(self) -> Result<Vec<u8>, String> {
        encode_holb_v2(&V2Holb {
            records: self.records,
        })
        .map_err(|e| e.to_string())
    }
}

fn unshift_one_strict(t: &V2Term) -> V2Term {
    match t {
        V2Term::BVar(i, ty) => V2Term::BVar(i.saturating_sub(1), ty.clone()),
        V2Term::FVar(_, _) | V2Term::Const(_, _) => t.clone(),
        V2Term::App(f, a) => V2Term::app(unshift_one_strict(f), unshift_one_strict(a)),
        V2Term::Abs(dom, body) => V2Term::abs(dom.clone(), unshift_one_strict(body)),
    }
}
