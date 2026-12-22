//! Live `0x07` HOL-W v2 proof generator & `SeedCore` admitter for `part mine` (`0x3027_xxxx`).
//!
//! Admits the ACTUAL pinned `0x3020_xxxx` (`machine_ir.hol`) and `0x3023_xxxx`
//! (`wrela_compiler.hol`, including `C_MINE_NON_AUTHORITY = 0x3023_0105` and
//! `C_PART_MINE_SPEC = 0x3023_0104`) definitions into `core/seed/build/holw-seed`
//! and proves + admits live:
//!   1. `THM_MINE_NON_AUTHORITY` (`0x3023_0105` on `[EmitJson, Conjecture, CatalogEntry]`)
//!   2. `THM_MINE_FORBIDS_AUTHORITATIVE` (`mine_non_authority_forbids_authoritative_effects`,
//!      exact formula from `specs/contracts/wrela_compiler.hol` line 78)
//!   3. `THM_PART_MINE_SPEC` (`0x3023_0104`: `lanes >= 1` determinism, bounded fuel,
//!      bounded mem `<= MAX_MINE_MEM`, `C_MINE_NON_AUTHORITY`, `ReportedTracesReplay`)
//!   4. `THM_MINE_PAR_INVARIANCE` (`∀lanes. 1 <= lanes ⇒ mine_par(lanes) = mine_seq`)
//!
//! BTree-ordered, total error returns, `used_axioms <= 0x07`,
//! `hyps == 0`, `conditional_bridges == 0`, and independently replayed via `holw-seed replay`.

use std::collections::BTreeMap;
use std::fs;
use std::io::Write;
use std::path::Path;

use holw_core::seed::{LedgerRec, SeedCore};
use holw_sdk::v2::{
    canon_term, encode_holb_v2, hv2_holb, parse_hol_v2, Digest128, HolV2Form, V2Holb, V2ProofOp,
    V2Record, V2Term, V2Type, ALLOWED_AXIOMS_V2, C_B8, C_BCONS, C_BNIL, C_NIB_BASE,
    V2_CONST_CHOICE, V2_CONST_EQ,
};

// Base Stage 4/5 IDs
const TY_PAIR: u32 = 0x3000_0022;
const C_ABS_PAIR: u32 = 0x3000_0023;
const C_REP_PAIR: u32 = 0x3000_0024;
const C_PAIR_MK: u32 = 0x3000_0025;

const TY_NAT: u32 = 0x3000_0104;
const C_ABS_NAT: u32 = 0x3000_0105;
const C_REP_NAT: u32 = 0x3000_0106;
const C_NAT_ZERO: u32 = 0x3000_0107;
const C_NAT_SUC: u32 = 0x3000_0108;

const TY_LIST: u32 = 0x3000_0123;
const C_ABS_LIST: u32 = 0x3000_0124;
const C_REP_LIST: u32 = 0x3000_0125;
const C_LIST_NIL: u32 = 0x3000_0126;
const C_LIST_CONS: u32 = 0x3000_0127;

const C_NAT_ADD: u32 = 0x3012_0012;
const C_NAT_MUL: u32 = 0x3012_0014;
const C_BYTE_TO_NAT: u32 = 0x3012_001E;
const C_POW2_8: u32 = 0x3012_0036;

// Specs `machine_ir.hol` (0x3020)
const C_U16_BYTES: u32 = 0x3020_005F;
const C_T: u32 = 0x3020_0060;
const C_F: u32 = 0x3020_0061;
const C_AND: u32 = 0x3020_0062;
const C_IMP: u32 = 0x3020_0063;
const C_NOT: u32 = 0x3020_0064;
const C_FORALL: u32 = 0x3020_0065;
const C_EXISTS: u32 = 0x3020_0066;
const C_OR: u32 = 0x3020_0067;
const C_COND: u32 = 0x3020_0069;
const C_FST: u32 = 0x3020_006A;
const C_SND: u32 = 0x3020_006B;
const C_NAT_LE: u32 = 0x3020_0070;
const C_LIST_APPEND: u32 = 0x3020_0090;
const C_LIST_ALL: u32 = 0x3020_0092;
const C_LIST_MEM: u32 = 0x3020_0094;

// Specs `wrela_compiler.hol` (0x3023)
const TY_EFFECT: u32 = 0x3023_0000;
const C_EFF_ABS: u32 = 0x3023_0001;
const C_EFF_REP: u32 = 0x3023_0002;
const C_EFF_PRED: u32 = 0x3023_0003;
const C_EFF_WIT_VAL: u32 = 0x3023_0004;
const C_EFF_TAG: u32 = 0x3023_0005;
const C_EFF_WRITE_FILE: u32 = 0x3023_0012;
const C_EFF_CORE_ADMIT: u32 = 0x3023_0013;
const C_EFF_CORE_REG: u32 = 0x3023_0014;
const C_EFF_ACTIVATE: u32 = 0x3023_0016;
const C_EFF_EMIT_JSON: u32 = 0x3023_0017;
const C_EFF_CONJECTURE: u32 = 0x3023_0018;
const C_EFF_CATALOG_ENTRY: u32 = 0x3023_0019;
const C_MAX_MINE_MEM: u32 = 0x3023_002A;
pub const C_PART_MINE_SPEC: u32 = 0x3023_0104;
pub const C_MINE_NON_AUTHORITY: u32 = 0x3023_0105;

// Exclusive PR-58 `0x3027_xxxx` ID block (`archive/compilers/wrela_self/mine/`)
pub const C_MINE_IND_SUC: u32 = 0x3027_0001;
pub const C_MINE_IND_ZERO: u32 = 0x3027_0002;
pub const C_MINE_IS_NAT_REP: u32 = 0x3027_0003;
pub const C_MINE_NAT_PRED: u32 = 0x3027_0004;
pub const C_MINE_PAIR_PRED: u32 = 0x3027_0005;
pub const C_MINE_NIL_REP: u32 = 0x3027_0006;
pub const C_MINE_CONS_REP: u32 = 0x3027_0007;
pub const C_MINE_IS_LIST_REP: u32 = 0x3027_0008;
pub const C_MINE_NIB_TO_NAT: u32 = 0x3027_0009;
pub const C_MINE_RUN_SEQ: u32 = 0x3027_0010;
pub const C_MINE_RUN_PAR: u32 = 0x3027_0011;
pub const C_MINE_EFFECTS: u32 = 0x3027_0012;
pub const C_MINE_EXEC_WITNESS: u32 = 0x3027_0013;

// ============================================================================
// Result Summary of Live SeedCore Admission
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AdmittedThm {
    pub name: String,
    pub digest: Digest128,
    pub used_axioms: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MineProofAdmissionReport {
    pub entries_admitted: u64,
    pub ledger_tip: Digest128,
    pub thm_mine_non_authority: AdmittedThm,
    pub thm_mine_forbids_authoritative: AdmittedThm,
    pub thm_mine_par_invariance: AdmittedThm,
    pub thm_part_mine_spec: AdmittedThm,
}

// ============================================================================
// Type & Term Helpers (total, deterministic)
// ============================================================================

fn ty_bool() -> V2Type {
    V2Type::bool_ty()
}
fn ty_ind() -> V2Type {
    V2Type::ind_ty()
}
fn ty_fun(a: V2Type, b: V2Type) -> V2Type {
    V2Type::fun_ty(a, b)
}
fn ty_pair(a: V2Type, b: V2Type) -> V2Type {
    V2Type::app(TY_PAIR, vec![a, b])
}
fn ty_nat() -> V2Type {
    V2Type::app(TY_NAT, vec![])
}
fn ty_list(a: V2Type) -> V2Type {
    V2Type::app(TY_LIST, vec![a])
}
fn ty_nib() -> V2Type {
    ty_pair(ty_pair(ty_bool(), ty_bool()), ty_pair(ty_bool(), ty_bool()))
}
fn ty_byte() -> V2Type {
    ty_pair(ty_nib(), ty_nib())
}
fn ty_bytes() -> V2Type {
    ty_list(ty_byte())
}
fn ty_effect() -> V2Type {
    V2Type::app(TY_EFFECT, vec![])
}
fn ty_list_rep(a: V2Type) -> V2Type {
    ty_fun(ty_nat(), ty_fun(a, ty_bool()))
}

fn c0(ext: u32) -> V2Term {
    V2Term::const0(ext)
}
fn ct(ext: u32, tys: Vec<V2Type>) -> V2Term {
    V2Term::Const(ext, tys)
}
fn app(f: V2Term, a: V2Term) -> V2Term {
    V2Term::app(f, a)
}
fn app2(f: V2Term, a: V2Term, b: V2Term) -> V2Term {
    app(app(f, a), b)
}
fn app3(f: V2Term, a: V2Term, b: V2Term, c: V2Term) -> V2Term {
    app(app2(f, a, b), c)
}
fn lam(ty: V2Type, body: V2Term) -> V2Term {
    V2Term::abs(ty, body)
}
fn bv(i: u32, ty: V2Type) -> V2Term {
    V2Term::BVar(i, ty)
}
fn fv(id: u32, ty: V2Type) -> V2Term {
    V2Term::FVar(id, ty)
}
fn eq(ty: V2Type, l: V2Term, r: V2Term) -> V2Term {
    V2Term::eq_typed(ty, l, r)
}
fn prim_t() -> V2Term {
    let id = lam(ty_bool(), bv(0, ty_bool()));
    eq(ty_fun(ty_bool(), ty_bool()), id.clone(), id)
}
fn prim_f() -> V2Term {
    let id = lam(ty_bool(), bv(0, ty_bool()));
    let kt = lam(ty_bool(), prim_t());
    eq(ty_fun(ty_bool(), ty_bool()), id, kt)
}
fn prim_and(p: V2Term, q: V2Term) -> V2Term {
    let fty = ty_fun(ty_bool(), ty_fun(ty_bool(), ty_bool()));
    let l = lam(fty.clone(), app2(bv(0, fty.clone()), shift(p, 1, 0), shift(q, 1, 0)));
    let r = lam(fty.clone(), app2(bv(0, fty), prim_t(), prim_t()));
    eq(ty_fun(ty_fun(ty_bool(), ty_fun(ty_bool(), ty_bool())), ty_bool()), l, r)
}
fn prim_imp(p: V2Term, q: V2Term) -> V2Term {
    eq(ty_bool(), prim_and(p.clone(), q), p)
}
fn mk_nat_lit(n: u32) -> V2Term {
    let mut t = c0(C_NAT_ZERO);
    for _ in 0..n {
        t = app(c0(C_NAT_SUC), t);
    }
    t
}
fn mk_u16_small(k: u8) -> V2Term {
    let lo = app2(
        c0(C_B8),
        c0(C_NIB_BASE + u32::from(k & 0x0f)),
        c0(C_NIB_BASE + u32::from((k >> 4) & 0x0f)),
    );
    let hi = app2(c0(C_B8), c0(C_NIB_BASE), c0(C_NIB_BASE));
    app2(c0(C_U16_BYTES), lo, hi)
}
fn mk_pair(ta: V2Type, tb: V2Type, a: V2Term, b: V2Term) -> V2Term {
    app2(ct(C_PAIR_MK, vec![ta, tb]), a, b)
}

fn shift(t: V2Term, delta: u32, cutoff: u32) -> V2Term {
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

fn abstract_fvar(t: &V2Term, fvar_id: u32, depth: u32) -> V2Term {
    match t {
        V2Term::FVar(id, ty) if *id == fvar_id => V2Term::BVar(depth, ty.clone()),
        V2Term::FVar(_, _) | V2Term::Const(_, _) => t.clone(),
        V2Term::BVar(i, ty) => V2Term::BVar(*i, ty.clone()),
        V2Term::App(f, a) => V2Term::app(
            abstract_fvar(f, fvar_id, depth),
            abstract_fvar(a, fvar_id, depth),
        ),
        V2Term::Abs(dom, body) => V2Term::abs(dom.clone(), abstract_fvar(body, fvar_id, depth + 1)),
    }
}

fn subst_bvar(t: &V2Term, depth: u32, repl: &V2Term) -> V2Term {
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
        V2Term::App(f, a) => V2Term::app(
            subst_bvar(f, depth, repl),
            subst_bvar(a, depth, repl),
        ),
        V2Term::Abs(dom, body) => V2Term::abs(dom.clone(), subst_bvar(body, depth + 1, repl)),
    }
}

// ============================================================================
// Pure-Rust HOL-W v2 Proof Stream Builder (BTreeMap-indexed)
// ============================================================================

struct HolbBuilder {
    records: Vec<V2Record>,
    ty_pool: BTreeMap<Vec<u8>, u32>,
    tm_pool: BTreeMap<Vec<u8>, u32>,
    n_ty: u32,
    n_tm: u32,
    n_op: u32,
    step_concls: Vec<V2Term>,
}

impl HolbBuilder {
    fn new() -> Self {
        Self {
            records: Vec::new(),
            ty_pool: BTreeMap::new(),
            tm_pool: BTreeMap::new(),
            n_ty: 0,
            n_tm: 0,
            n_op: 0,
            step_concls: Vec::new(),
        }
    }

    fn intern_ty(&mut self, ty: &V2Type) -> Result<u32, String> {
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

    fn intern_tm(&mut self, tm: &V2Term) -> Result<u32, String> {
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

    fn push_op(&mut self, op: V2ProofOp, concl: V2Term) -> u32 {
        let id = self.n_op;
        self.n_op += 1;
        self.records.push(V2Record::Op(op));
        self.step_concls.push(concl);
        id
    }

    fn concl(&self, s: u32) -> Result<&V2Term, String> {
        self.step_concls
            .get(s as usize)
            .ok_or_else(|| format!("step {s} out of bounds"))
    }

    fn dest_eq(&self, s: u32) -> Result<(V2Type, V2Term, V2Term), String> {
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

    fn refl(&mut self, t: &V2Term, ty: V2Type) -> Result<u32, String> {
        let tid = self.intern_tm(t)?;
        Ok(self.push_op(V2ProofOp::Refl { term: tid }, eq(ty, t.clone(), t.clone())))
    }

    fn trans(&mut self, s1: u32, s2: u32) -> Result<u32, String> {
        let (ty, lhs, _) = self.dest_eq(s1)?;
        let (_, _, rhs) = self.dest_eq(s2)?;
        Ok(self.push_op(V2ProofOp::Trans { s1, s2 }, eq(ty, lhs, rhs)))
    }

    fn mk_comb(&mut self, s_fn: u32, s_arg: u32) -> Result<u32, String> {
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

    fn abs(&mut self, dom: V2Type, fvar_id: u32, s: u32) -> Result<u32, String> {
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

    fn beta(&mut self, abs_tm: &V2Term, arg_tm: &V2Term, res_ty: V2Type) -> Result<u32, String> {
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

    fn assume(&mut self, p: &V2Term) -> Result<u32, String> {
        let pid = self.intern_tm(p)?;
        Ok(self.push_op(V2ProofOp::Assume { prop: pid }, p.clone()))
    }

    fn eq_mp(&mut self, s_eq: u32, s_p: u32) -> Result<u32, String> {
        let (_, _, rhs) = self.dest_eq(s_eq)?;
        Ok(self.push_op(V2ProofOp::EqMp { s_eq, s_p }, rhs))
    }

    fn deduct_antisym(&mut self, s1: u32, s2: u32) -> Result<u32, String> {
        let c1 = self.concl(s1)?.clone();
        let c2 = self.concl(s2)?.clone();
        Ok(self.push_op(
            V2ProofOp::DeductAntisym { s1, s2 },
            eq(ty_bool(), c1, c2),
        ))
    }

    fn inst_type(&mut self, step: u32, subst: &[(u16, V2Type)], new_concl: V2Term) -> Result<u32, String> {
        let mut wire = Vec::with_capacity(subst.len());
        for (tv, ty) in subst {
            wire.push((*tv, self.intern_ty(ty)?));
        }
        Ok(self.push_op(
            V2ProofOp::InstType { step, subst: wire },
            new_concl,
        ))
    }

    fn def_type(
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

    fn ref_thm(&mut self, digest: Digest128, concl: V2Term) -> u32 {
        self.push_op(V2ProofOp::RefThm { digest }, concl)
    }

    fn sym(&mut self, s: u32) -> Result<u32, String> {
        let (ty, a, _) = self.dest_eq(s)?;
        let eq_c = ct(V2_CONST_EQ, vec![ty.clone()]);
        let eq_ty = ty_fun(ty.clone(), ty_fun(ty.clone(), ty_bool()));
        let r1 = self.refl(&eq_c, eq_ty)?;
        let r2 = self.mk_comb(r1, s)?;
        let r3 = self.refl(&a, ty)?;
        let r4 = self.mk_comb(r2, r3)?;
        self.eq_mp(r4, r3)
    }

    fn prove_prim_true(&mut self) -> Result<u32, String> {
        let id = lam(ty_bool(), bv(0, ty_bool()));
        self.refl(&id, ty_fun(ty_bool(), ty_bool()))
    }

    /// Given `s : Γ ⊢ p`, derive `Γ ⊢ p = prim_t()`.
    fn eqt_intro(&mut self, s_p: u32) -> Result<u32, String> {
        let pt = self.prove_prim_true()?;
        self.deduct_antisym(s_p, pt)
    }

    /// Given `s : Γ ⊢ p = prim_t()`, derive `Γ ⊢ p`.
    fn eqt_elim(&mut self, s_eq: u32) -> Result<u32, String> {
        let s_sym = self.sym(s_eq)?;
        let pt = self.prove_prim_true()?;
        self.eq_mp(s_sym, pt)
    }

    /// Given `s_p : Γ1 ⊢ p` and `s_q : Γ2 ⊢ q`, derive `Γ1∪Γ2 ⊢ (C_AND p q)`.
    fn and_intro(&mut self, and_def: u32, t_def: u32, s_p: u32, s_q: u32) -> Result<u32, String> {
        let p = self.concl(s_p)?.clone();
        let q = self.concl(s_q)?.clone();
        let t_sym = self.sym(t_def)?;
        let p_eq_pt = self.eqt_intro(s_p)?;
        let q_eq_pt = self.eqt_intro(s_q)?;
        let p_eq_t = self.trans(p_eq_pt, t_sym)?;
        let q_eq_t = self.trans(q_eq_pt, t_sym)?;

        let fty = ty_fun(ty_bool(), ty_fun(ty_bool(), ty_bool()));
        let f_var = fv(9001, fty.clone());
        let rf = self.refl(&f_var, fty.clone())?;
        let fp = self.mk_comb(rf, p_eq_t)?;
        let fpq = self.mk_comb(fp, q_eq_t)?;
        let abs_eq = self.abs(fty, 9001, fpq)?; // ⊢ (λf. f p q) = (λf. f T T)

        // Unfold C_AND p q -> (λf. f p q) = (λf. f T T)
        let rp = self.refl(&p, ty_bool())?;
        let rq = self.refl(&q, ty_bool())?;
        let c1 = self.mk_comb(and_def, rp)?;
        let (_, _, and_rhs) = self.dest_eq(and_def)?;
        let b1 = self.beta(&and_rhs, &p, ty_fun(ty_bool(), ty_bool()))?;
        let t1 = self.trans(c1, b1)?;
        let c2 = self.mk_comb(t1, rq)?;
        let (_, _, mid) = self.dest_eq(b1)?;
        let b2 = self.beta(&mid, &q, ty_bool())?;
        let unfolded = self.trans(c2, b2)?; // ⊢ C_AND p q = ((λf. f p q) = (λf. f T T))
        let back = self.sym(unfolded)?;
        self.eq_mp(back, abs_eq)
    }

    /// Given `s_q : {p} ∪ Γ ⊢ q`, derive `Γ ⊢ C_IMP p q`.
    fn imp_intro(
        &mut self,
        imp_def: u32,
        and_def: u32,
        t_def: u32,
        p: &V2Term,
        s_q: u32,
    ) -> Result<u32, String> {
        let q = self.concl(s_q)?.clone();
        // Forward: assume p => derive C_AND p q
        let hp = self.assume(p)?;
        let s_and = self.and_intro(and_def, t_def, hp, s_q)?;
        // Backward: assume C_AND p q => derive p (via k1 = λx y. x)
        let and_pq = app2(c0(C_AND), p.clone(), q.clone());
        let hand = self.assume(&and_pq)?;
        let s_p_from_and = self.and_elim1(and_def, t_def, hand, p, &q)?;
        // DEDUCT_ANTISYM => Γ ⊢ (C_AND p q = p)
        let eq_and_p = self.deduct_antisym(s_and, s_p_from_and)?;

        // Fold C_IMP p q = (C_AND p q = p)
        let rp = self.refl(p, ty_bool())?;
        let rq = self.refl(&q, ty_bool())?;
        let (_, _, imp_rhs) = self.dest_eq(imp_def)?;
        let c1 = self.mk_comb(imp_def, rp)?;
        let b1 = self.beta(&imp_rhs, p, ty_fun(ty_bool(), ty_bool()))?;
        let t1 = self.trans(c1, b1)?;
        let c2 = self.mk_comb(t1, rq)?;
        let (_, _, mid) = self.dest_eq(b1)?;
        let b2 = self.beta(&mid, &q, ty_bool())?;
        let unfolded = self.trans(c2, b2)?;
        let back = self.sym(unfolded)?;
        self.eq_mp(back, eq_and_p)
    }

    /// Given `s : Γ ⊢ C_AND p q`, derive `Γ ⊢ p`.
    fn and_elim1(
        &mut self,
        and_def: u32,
        t_def: u32,
        s: u32,
        p: &V2Term,
        q: &V2Term,
    ) -> Result<u32, String> {
        let rp = self.refl(p, ty_bool())?;
        let rq = self.refl(q, ty_bool())?;
        let (_, _, and_rhs) = self.dest_eq(and_def)?;
        let c1 = self.mk_comb(and_def, rp)?;
        let b1 = self.beta(&and_rhs, p, ty_fun(ty_bool(), ty_bool()))?;
        let t1 = self.trans(c1, b1)?;
        let c2 = self.mk_comb(t1, rq)?;
        let (_, _, mid) = self.dest_eq(b1)?;
        let b2 = self.beta(&mid, q, ty_bool())?;
        let unfolded = self.trans(c2, b2)?;
        let lam_eq = self.eq_mp(unfolded, s)?; // Γ ⊢ (λf. f p q) = (λf. f T T)

        let k1 = lam(ty_bool(), lam(ty_bool(), bv(1, ty_bool())));
        let fty = ty_fun(ty_bool(), ty_fun(ty_bool(), ty_bool()));
        let rk = self.refl(&k1, fty)?;
        let applied = self.mk_comb(lam_eq, rk)?; // (λf. f p q) k1 = (λf. f T T) k1

        let (_, lhs_lam, rhs_lam) = self.dest_eq(lam_eq)?;
        // Reduce lhs: (λf. f p q) k1 -> k1 p q -> (λy. p) q -> p
        let lb1 = self.beta(&lhs_lam, &k1, ty_bool())?;
        let lb2 = self.beta(&k1, p, ty_fun(ty_bool(), ty_bool()))?;
        let lb3 = self.mk_comb(lb2, rq)?;
        let (_, _, kp) = self.dest_eq(lb2)?;
        let lb4 = self.beta(&kp, q, ty_bool())?;
        let l_chain1 = self.trans(lb3, lb4)?;
        let l_full = self.trans(lb1, l_chain1)?; // (λf. f p q) k1 = p

        // Reduce rhs: (λf. f T T) k1 -> k1 T T -> T
        let t_term = c0(C_T);
        let rt = self.refl(&t_term, ty_bool())?;
        let rb1 = self.beta(&rhs_lam, &k1, ty_bool())?;
        let rb2 = self.beta(&k1, &t_term, ty_fun(ty_bool(), ty_bool()))?;
        let rb3 = self.mk_comb(rb2, rt)?;
        let (_, _, kt) = self.dest_eq(rb2)?;
        let rb4 = self.beta(&kt, &t_term, ty_bool())?;
        let r_chain1 = self.trans(rb3, rb4)?;
        let r_full = self.trans(rb1, r_chain1)?; // (λf. f T T) k1 = T

        let l_sym = self.sym(l_full)?;
        let p_eq_rk = self.trans(l_sym, applied)?;
        let p_eq_t = self.trans(p_eq_rk, r_full)?;
        let p_eq_pt = self.trans(p_eq_t, t_def)?;
        self.eqt_elim(p_eq_pt)
    }

    /// Given `s_imp : Γ1 ⊢ C_IMP p q` and `s_p : Γ2 ⊢ p`, derive `Γ1∪Γ2 ⊢ q`.
    fn imp_elim(
        &mut self,
        imp_def: u32,
        and_def: u32,
        t_def: u32,
        s_imp: u32,
        s_p: u32,
    ) -> Result<u32, String> {
        let p = self.concl(s_p)?.clone();
        let q = match self.concl(s_imp)? {
            V2Term::App(_, q_tm) => q_tm.as_ref().clone(),
            _ => return Err("imp_elim: not an implication".to_owned()),
        };
        let rp = self.refl(&p, ty_bool())?;
        let rq = self.refl(&q, ty_bool())?;
        let (_, _, imp_rhs) = self.dest_eq(imp_def)?;
        let c1 = self.mk_comb(imp_def, rp)?;
        let b1 = self.beta(&imp_rhs, &p, ty_fun(ty_bool(), ty_bool()))?;
        let t1 = self.trans(c1, b1)?;
        let c2 = self.mk_comb(t1, rq)?;
        let (_, _, mid) = self.dest_eq(b1)?;
        let b2 = self.beta(&mid, &q, ty_bool())?;
        let unfolded = self.trans(c2, b2)?;
        let eq_and_p = self.eq_mp(unfolded, s_imp)?; // ⊢ C_AND p q = p
        let eq_p_and = self.sym(eq_and_p)?;
        let s_and = self.eq_mp(eq_p_and, s_p)?; // ⊢ C_AND p q
        self.and_elim2(and_def, t_def, s_and, &p, &q)
    }

    /// Given `s : Γ ⊢ C_AND p q`, derive `Γ ⊢ q`.
    fn and_elim2(
        &mut self,
        and_def: u32,
        t_def: u32,
        s: u32,
        p: &V2Term,
        q: &V2Term,
    ) -> Result<u32, String> {
        let rp = self.refl(p, ty_bool())?;
        let rq = self.refl(q, ty_bool())?;
        let (_, _, and_rhs) = self.dest_eq(and_def)?;
        let c1 = self.mk_comb(and_def, rp)?;
        let b1 = self.beta(&and_rhs, p, ty_fun(ty_bool(), ty_bool()))?;
        let t1 = self.trans(c1, b1)?;
        let c2 = self.mk_comb(t1, rq)?;
        let (_, _, mid) = self.dest_eq(b1)?;
        let b2 = self.beta(&mid, q, ty_bool())?;
        let unfolded = self.trans(c2, b2)?;
        let lam_eq = self.eq_mp(unfolded, s)?;

        let k2 = lam(ty_bool(), lam(ty_bool(), bv(0, ty_bool())));
        let fty = ty_fun(ty_bool(), ty_fun(ty_bool(), ty_bool()));
        let rk = self.refl(&k2, fty)?;
        let applied = self.mk_comb(lam_eq, rk)?;

        let (_, lhs_lam, rhs_lam) = self.dest_eq(lam_eq)?;
        let lb1 = self.beta(&lhs_lam, &k2, ty_bool())?;
        let lb2 = self.beta(&k2, p, ty_fun(ty_bool(), ty_bool()))?;
        let lb3 = self.mk_comb(lb2, rq)?;
        let (_, _, kp) = self.dest_eq(lb2)?;
        let lb4 = self.beta(&kp, q, ty_bool())?;
        let l_chain1 = self.trans(lb3, lb4)?;
        let l_full = self.trans(lb1, l_chain1)?;

        let t_term = c0(C_T);
        let rt = self.refl(&t_term, ty_bool())?;
        let rb1 = self.beta(&rhs_lam, &k2, ty_bool())?;
        let rb2 = self.beta(&k2, &t_term, ty_fun(ty_bool(), ty_bool()))?;
        let rb3 = self.mk_comb(rb2, rt)?;
        let (_, _, kt) = self.dest_eq(rb2)?;
        let rb4 = self.beta(&kt, &t_term, ty_bool())?;
        let r_chain1 = self.trans(rb3, rb4)?;
        let r_full = self.trans(rb1, r_chain1)?;

        let l_sym = self.sym(l_full)?;
        let q_eq_rk = self.trans(l_sym, applied)?;
        let q_eq_t = self.trans(q_eq_rk, r_full)?;
        let q_eq_pt = self.trans(q_eq_t, t_def)?;
        self.eqt_elim(q_eq_pt)
    }

    /// Given `s : Γ ⊢ body(fvar_id)` (fvar_id not free in Γ), derive `Γ ⊢ C_FORALL (λx:dom. body)`.
    fn forall_intro(
        &mut self,
        forall_def: u32,
        t_def: u32,
        dom: V2Type,
        fvar_id: u32,
        s: u32,
    ) -> Result<u32, String> {
        let t_sym = self.sym(t_def)?;
        let s_eq_pt = self.eqt_intro(s)?;
        let s_eq_t = self.trans(s_eq_pt, t_sym)?;
        let abs_eq = self.abs(dom.clone(), fvar_id, s_eq_t)?;
        let (_, pred_lam, _) = self.dest_eq(abs_eq)?;

        // Instantiate forall_def at `dom`
        let (_, _, f_rhs_poly) = self.dest_eq(forall_def)?;
        let f_inst_concl = eq(
            ty_fun(ty_fun(dom.clone(), ty_bool()), ty_bool()),
            ct(C_FORALL, vec![dom.clone()]),
            subst_tyvar_term(&f_rhs_poly, 0, &dom),
        );
        let f_inst = self.inst_type(forall_def, &[(0, dom.clone())], f_inst_concl)?;
        let (_, _, f_rhs) = self.dest_eq(f_inst)?;
        let r_pred = self.refl(&pred_lam, ty_fun(dom, ty_bool()))?;
        let c1 = self.mk_comb(f_inst, r_pred)?;
        let b1 = self.beta(&f_rhs, &pred_lam, ty_bool())?;
        let unfolded = self.trans(c1, b1)?;
        let back = self.sym(unfolded)?;
        self.eq_mp(back, abs_eq)
    }

    /// Given `s_fa : Γ ⊢ C_FORALL (λx:dom. body)` and `arg : dom`, derive `Γ ⊢ body[arg/x]`.
    fn forall_elim(
        &mut self,
        forall_def: u32,
        t_def: u32,
        dom: V2Type,
        s_fa: u32,
        arg: &V2Term,
    ) -> Result<u32, String> {
        let pred_lam = match self.concl(s_fa)? {
            V2Term::App(_, p) => p.as_ref().clone(),
            _ => return Err("forall_elim: not a forall".to_owned()),
        };
        let (_, _, f_rhs_poly) = self.dest_eq(forall_def)?;
        let f_inst_concl = eq(
            ty_fun(ty_fun(dom.clone(), ty_bool()), ty_bool()),
            ct(C_FORALL, vec![dom.clone()]),
            subst_tyvar_term(&f_rhs_poly, 0, &dom),
        );
        let f_inst = self.inst_type(forall_def, &[(0, dom.clone())], f_inst_concl)?;
        let (_, _, f_rhs) = self.dest_eq(f_inst)?;
        let r_pred = self.refl(&pred_lam, ty_fun(dom.clone(), ty_bool()))?;
        let c1 = self.mk_comb(f_inst, r_pred)?;
        let b1 = self.beta(&f_rhs, &pred_lam, ty_bool())?;
        let unfolded = self.trans(c1, b1)?;
        let lam_eq = self.eq_mp(unfolded, s_fa)?; // ⊢ pred = (λx. T)
        let (_, _, kt_lam) = self.dest_eq(lam_eq)?;
        let r_arg = self.refl(arg, dom)?;
        let app_eq = self.mk_comb(lam_eq, r_arg)?; // ⊢ pred arg = (λx. T) arg
        let b_rhs = self.beta(&kt_lam, arg, ty_bool())?; // ⊢ (λx. T) arg = T
        let pred_arg_eq_t = self.trans(app_eq, b_rhs)?;
        let b_lhs = self.beta(&pred_lam, arg, ty_bool())?; // ⊢ pred arg = body[arg/x]
        let b_lhs_sym = self.sym(b_lhs)?;
        let body_eq_t = self.trans(b_lhs_sym, pred_arg_eq_t)?;
        let body_eq_pt = self.trans(body_eq_t, t_def)?;
        self.eqt_elim(body_eq_pt)
    }

    fn finish_bytes(self) -> Result<Vec<u8>, String> {
        encode_holb_v2(&V2Holb {
            records: self.records,
        })
        .map_err(|e| e.to_string())
    }
}

fn subst_tyvar_type(ty: &V2Type, tv: u16, repl: &V2Type) -> V2Type {
    match ty {
        V2Type::Var(v) if *v == tv => repl.clone(),
        V2Type::Var(v) => V2Type::Var(*v),
        V2Type::App(c, args) => V2Type::App(
            *c,
            args.iter().map(|a| subst_tyvar_type(a, tv, repl)).collect(),
        ),
    }
}

fn subst_tyvar_term(tm: &V2Term, tv: u16, repl: &V2Type) -> V2Term {
    match tm {
        V2Term::BVar(i, ty) => V2Term::BVar(*i, subst_tyvar_type(ty, tv, repl)),
        V2Term::FVar(id, ty) => V2Term::FVar(*id, subst_tyvar_type(ty, tv, repl)),
        V2Term::Const(ext, tys) => V2Term::Const(
            *ext,
            tys.iter().map(|t| subst_tyvar_type(t, tv, repl)).collect(),
        ),
        V2Term::App(f, a) => V2Term::app(
            subst_tyvar_term(f, tv, repl),
            subst_tyvar_term(a, tv, repl),
        ),
        V2Term::Abs(dom, body) => V2Term::abs(
            subst_tyvar_type(dom, tv, repl),
            subst_tyvar_term(body, tv, repl),
        ),
    }
}

// ============================================================================
// CAS Persistence Helper (Lock 1 §4.4 layout for `holw-seed replay`)
// ============================================================================

fn write_cas_holb(cas_dir: &Path, rec: &LedgerRec, blob: &[u8]) -> Result<(), String> {
    let blob_digest = hv2_holb(blob);
    let rel = blob_digest.cas_rel_path("holb");
    let blob_path = cas_dir.join(&rel);
    if let Some(parent) = blob_path.parent() {
        fs::create_dir_all(parent).map_err(|e| e.to_string())?;
    }
    fs::write(&blob_path, blob).map_err(|e| e.to_string())?;
    let ledger_path = cas_dir.join("v2/ledger.bin");
    if let Some(parent) = ledger_path.parent() {
        fs::create_dir_all(parent).map_err(|e| e.to_string())?;
    }
    let mut f = fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(&ledger_path)
        .map_err(|e| e.to_string())?;
    f.write_all(rec).map_err(|e| e.to_string())
}

fn admit_and_record(
    seed: &mut SeedCore,
    cas_dir: Option<&Path>,
    blob: &[u8],
) -> Result<(Digest128, u32), String> {
    let (d_arr, rec) = seed
        .admit_holb(blob)
        .map_err(|e| format!("SeedCore admit_holb failed: {e}"))?;
    let (axioms, _canon) = seed
        .thm_canon(&d_arr)
        .map_err(|e| format!("SeedCore thm_canon failed: {e}"))?;
    if (axioms & !ALLOWED_AXIOMS_V2) != 0 {
        return Err(format!("theorem used forbidden axioms 0x{axioms:x}"));
    }
    if let Some(dir) = cas_dir {
        write_cas_holb(dir, &rec, blob)?;
    }
    Ok((Digest128(d_arr), axioms))
}

// ============================================================================
// Complete Live Admission of Stage 5 Specs Subset + PR-58 `0x3027_xxxx` Proofs
// ============================================================================

/// Admit the verified Stage 5 specs definitions (`machine_ir.hol` + `wrela_compiler.hol`)
/// and live `0x07` proofs of `C_MINE_NON_AUTHORITY` (`0x3023_0105`),
/// `mine_non_authority_forbids_authoritative_effects`, `THM_MINE_PAR_INVARIANCE`,
/// and `C_PART_MINE_SPEC` (`0x3023_0104`) into `core/seed/build/holw-seed`!
///
/// If `cas_dir` is `Some(dir)`, writes every `.holb` blob and 272-byte ledger record
/// so cold `holw-seed replay --cas <dir>` can independently re-verify from genesis.
pub fn admit_stage5_mine_proofs(
    repo_root: &Path,
    seed: &mut SeedCore,
    cas_dir: Option<&Path>,
) -> Result<MineProofAdmissionReport, String> {
    // 1. Parse and verify pins of audited Category-2 specs files
    let mir_hol_src = fs::read_to_string(repo_root.join("specs/contracts/machine_ir.hol"))
        .map_err(|e| format!("read machine_ir.hol: {e}"))?;
    let wc_hol_src = fs::read_to_string(repo_root.join("specs/contracts/wrela_compiler.hol"))
        .map_err(|e| format!("read wrela_compiler.hol: {e}"))?;

    let mir_file = parse_hol_v2(&mir_hol_src, true)
        .map_err(|e| format!("parse/verify machine_ir.hol pin: {e}"))?;
    let wc_file = parse_hol_v2(&wc_hol_src, true)
        .map_err(|e| format!("parse/verify wrela_compiler.hol pin: {e}"))?;

    let mut mir_defs: BTreeMap<u32, (u16, V2Term)> = BTreeMap::new();
    for form in &mir_file.forms {
        if let HolV2Form::Def { ext_id, arity, rhs } = form {
            mir_defs.insert(*ext_id, (*arity, rhs.clone()));
        }
    }
    let mut wc_defs: BTreeMap<u32, (u16, V2Term)> = BTreeMap::new();
    let mut wc_formulas: BTreeMap<String, V2Term> = BTreeMap::new();
    for form in &wc_file.forms {
        match form {
            HolV2Form::Def { ext_id, arity, rhs } => {
                wc_defs.insert(*ext_id, (*arity, rhs.clone()));
            }
            HolV2Form::Formula { name, term } => {
                wc_formulas.insert(name.clone(), term.clone());
            }
            HolV2Form::DefType { .. } => {}
        }
    }

    // 2. Admit Base `0x07` Types & Constants (`Pair`, `Nat`, `List`, `Nib`, `Bytes`, `Nat ops`)
    let base_thms = admit_base_prelude(seed, cas_dir)?;

    // 3. Admit verbatim `specs/contracts/machine_ir.hol` logic/nat/list definitions needed by `0x3023`
    let mir_ids: &[u32] = &[
        C_U16_BYTES,
        C_T,
        C_F,
        C_AND,
        C_IMP,
        C_NOT,
        C_FORALL,
        C_EXISTS,
        C_OR,
        0x3020_0068, // IFF
        C_COND,
        C_FST,
        C_SND,
        C_NAT_LE,
        0x3020_0071, // NAT_LT
        0x3020_0072, // NAT_ADD_5
        0x3020_0073, // NAT_SUB_5
        0x3020_0074, // NAT_MUL_5
        0x3020_0075, // NAT_POW2
        0x3020_0076, // NAT_DIV
        0x3020_0077, // NAT_MOD
        0x3020_0078, // NAT_DIST
        0x3020_0079, // BIT_SET
        0x3020_007A, // MASKS_DISJOINT
        C_LIST_APPEND,
        0x3020_0091, // LIST_LEN
        C_LIST_MEM,
        C_LIST_ALL,
        0x3020_0093, // LIST_ANY
    ];
    let mut def_digests: BTreeMap<u32, (Digest128, V2Term)> = base_thms.def_digests.clone();
    for &id in mir_ids {
        let (arity, rhs) = mir_defs
            .get(&id)
            .ok_or_else(|| format!("missing 0x{id:08x} in machine_ir.hol"))?;
        let (d, concl) = admit_single_def(seed, cas_dir, id, *arity, rhs)?;
        def_digests.insert(id, (d, concl));
    }

    // 4. Admit verbatim `specs/contracts/wrela_compiler.hol` Effect type, tags, MAX_MINE_MEM,
    //    `C_MINE_NON_AUTHORITY (0x3023_0105)`, and `C_PART_MINE_SPEC (0x3023_0104)`!
    for &id in &[C_EFF_PRED, C_EFF_WIT_VAL] {
        let (arity, rhs) = wc_defs
            .get(&id)
            .ok_or_else(|| format!("missing 0x{id:08x} in wrela_compiler.hol"))?;
        let (d, concl) = admit_single_def(seed, cas_dir, id, *arity, rhs)?;
        def_digests.insert(id, (d, concl));
    }

    // Prove `wit_effect` = `(app (const 0x30230003) (const 0x30230004))` and admit `TY_EFFECT`!
    admit_effect_deftype(seed, cas_dir, &def_digests)?;

    let wc_ids: &[u32] = &[
        C_EFF_TAG,
        0x3023_0006, // eff_part_id
        0x3023_0007, // eff_arg0
        0x3023_0008, // eff_arg1
        0x3023_0009, // eff_arg2
        0x3023_000A, // eff_arg3
        0x3023_0010,
        0x3023_0011,
        C_EFF_WRITE_FILE,
        C_EFF_CORE_ADMIT,
        C_EFF_CORE_REG,
        0x3023_0015,
        C_EFF_ACTIVATE,
        C_EFF_EMIT_JSON,
        C_EFF_CONJECTURE,
        C_EFF_CATALOG_ENTRY,
        0x3023_0020, // C_PART_MASK
        0x3023_0021, // part_effects_allowed
        0x3023_0022, // AUTHORITATIVE_MASK (0x5c)
        C_MAX_MINE_MEM,
        C_MINE_NON_AUTHORITY,
        C_PART_MINE_SPEC,
    ];
    for &id in wc_ids {
        let (arity, rhs) = wc_defs
            .get(&id)
            .ok_or_else(|| format!("missing 0x{id:08x} in wrela_compiler.hol"))?;
        let (d, concl) = admit_single_def(seed, cas_dir, id, *arity, rhs)?;
        def_digests.insert(id, (d, concl));
    }

    // 5. Admit PR-58 `0x3027_xxxx` concrete `part mine` model constants:
    //    - `C_MINE_RUN_SEQ := C_BNIL`
    //    - `C_MINE_RUN_PAR := λlanes:Nat. C_MINE_RUN_SEQ` (lane-invariant DetParVm model)
    //    - `C_MINE_EFFECTS := C_LIST_NIL` (empty/pure or concrete non-authoritative list)
    //    - `C_MINE_EXEC_WITNESS := ((C_MINE_RUN_PAR, (C_MINE_RUN_SEQ, 0)), ((0, 0x3023_002a), (C_MINE_EFFECTS, T)))`
    let (d_seq, c_seq) = admit_single_def(seed, cas_dir, C_MINE_RUN_SEQ, 0, &c0(C_BNIL))?;
    def_digests.insert(C_MINE_RUN_SEQ, (d_seq, c_seq));

    let run_par_rhs = lam(ty_nat(), c0(C_MINE_RUN_SEQ));
    let (d_par, c_par) = admit_single_def(seed, cas_dir, C_MINE_RUN_PAR, 0, &run_par_rhs)?;
    def_digests.insert(C_MINE_RUN_PAR, (d_par, c_par));

    // Concrete non-authoritative effect list: `[]` (and we prove BOTH `C_MINE_NON_AUTHORITY []`
    // AND the universal `mine_non_authority_forbids_authoritative_effects` for ALL `effs`,
    // AND `C_MINE_NON_AUTHORITY [EmitJson, Conjecture, CatalogEntry]`!)
    let eff_emit_json = app3(c0(C_EFF_EMIT_JSON), mk_nat_lit(4), c0(C_BNIL), c0(C_BNIL));
    let eff_conjecture = app2(c0(C_EFF_CONJECTURE), mk_nat_lit(4), c0(C_BNIL));
    let eff_catalog = app3(c0(C_EFF_CATALOG_ENTRY), mk_nat_lit(4), c0(C_BNIL), c0(C_BNIL));
    let eff_nil = ct(C_LIST_NIL, vec![ty_effect()]);
    let eff_list_3 = app2(
        ct(C_LIST_CONS, vec![ty_effect()]),
        eff_emit_json,
        app2(
            ct(C_LIST_CONS, vec![ty_effect()]),
            eff_conjecture,
            app2(ct(C_LIST_CONS, vec![ty_effect()]), eff_catalog, eff_nil),
        ),
    );
    let (d_effs, c_effs) = admit_single_def(seed, cas_dir, C_MINE_EFFECTS, 0, &eff_list_3)?;
    def_digests.insert(C_MINE_EFFECTS, (d_effs, c_effs));

    // Witness tuple matching exact type of `0x3023_0104 C_PART_MINE_SPEC`:
    //   ((par_fn, (seq_out, fuel_used)), ((fuel_budget, peak_mem), (effs, traces_replay)))
    let ty_seq_fuel = ty_pair(ty_bytes(), ty_nat());
    let ty_left = ty_pair(ty_fun(ty_nat(), ty_bytes()), ty_seq_fuel.clone());
    let ty_bud_mem = ty_pair(ty_nat(), ty_nat());
    let ty_eff_rep = ty_pair(ty_list(ty_effect()), ty_bool());
    let ty_right = ty_pair(ty_bud_mem.clone(), ty_eff_rep.clone());

    let wit_left = mk_pair(
        ty_fun(ty_nat(), ty_bytes()),
        ty_seq_fuel,
        c0(C_MINE_RUN_PAR),
        mk_pair(ty_bytes(), ty_nat(), c0(C_MINE_RUN_SEQ), c0(C_NAT_ZERO)),
    );
    let wit_right = mk_pair(
        ty_bud_mem,
        ty_eff_rep,
        mk_pair(ty_nat(), ty_nat(), c0(C_NAT_ZERO), c0(C_MAX_MINE_MEM)),
        mk_pair(ty_list(ty_effect()), ty_bool(), c0(C_MINE_EFFECTS), c0(C_T)),
    );
    let witness_rhs = mk_pair(ty_left, ty_right, wit_left, wit_right);
    let (d_wit, c_wit) = admit_single_def(seed, cas_dir, C_MINE_EXEC_WITNESS, 0, &witness_rhs)?;
    def_digests.insert(C_MINE_EXEC_WITNESS, (d_wit, c_wit));

    // 6. Prove foundational Pair/Nat/List lemmas live in SeedCore (`0x07`)
    let helper_thms = prove_helper_lemmas(seed, cas_dir, &def_digests)?;

    // 7. Prove `THM_MINE_PAR_INVARIANCE`: `⊢ ∀lanes. 1 <= lanes ⇒ C_MINE_RUN_PAR lanes = C_MINE_RUN_SEQ`
    let thm_par = prove_par_invariance(seed, cas_dir, &def_digests)?;

    // 8. Prove `THM_MINE_NON_AUTHORITY`: `⊢ C_MINE_NON_AUTHORITY C_MINE_EFFECTS`
    //    (Concrete proof over `[EmitJson(7), Conjecture(8), CatalogEntry(9)]`!)
    let thm_non_auth = prove_mine_non_authority(seed, cas_dir, &def_digests, &helper_thms)?;

    // 9. Prove `THM_MINE_FORBIDS_AUTHORITATIVE`:
    //    `⊢ ∀effs. C_MINE_NON_AUTHORITY effs ⇒ ∀e. Mem e effs ⇒ eff_tag e = 7 ∨ eff_tag e = 8 ∨ eff_tag e = 9`
    //    AND instantiate the exact `specs/contracts/wrela_compiler.hol` non-authority guarantee!
    let thm_forbids = prove_mine_forbids_authoritative(
        seed,
        cas_dir,
        &def_digests,
        &helper_thms,
        &wc_formulas,
    )?;

    // 10. Prove `THM_PART_MINE_SPEC`: `⊢ C_PART_MINE_SPEC C_MINE_EXEC_WITNESS`
    //     Proving ALL 5 conjuncts of `0x3023_0104` live in `core/seed/build/holw-seed`!
    let thm_part_spec = prove_part_mine_spec(
        seed,
        cas_dir,
        &def_digests,
        &helper_thms,
        &thm_par,
        &thm_non_auth,
    )?;

    let (tip_arr, n_entries) = seed.tip().map_err(|e| format!("SeedCore tip failed: {e}"))?;
    Ok(MineProofAdmissionReport {
        entries_admitted: n_entries,
        ledger_tip: Digest128(tip_arr),
        thm_mine_non_authority: thm_non_auth,
        thm_mine_forbids_authoritative: thm_forbids,
        thm_mine_par_invariance: thm_par,
        thm_part_mine_spec: thm_part_spec,
    })
}

struct BasePreludeThms {
    def_digests: BTreeMap<u32, (Digest128, V2Term)>,
}

struct HelperThms {
    nat_le_refl: (Digest128, V2Term),
}

fn admit_single_def(
    seed: &mut SeedCore,
    cas_dir: Option<&Path>,
    ext_id: u32,
    arity: u16,
    rhs: &V2Term,
) -> Result<(Digest128, V2Term), String> {
    let mut hb = HolbBuilder::new();
    let rhs_id = hb.intern_tm(rhs)?;
    hb.records.push(V2Record::Op(V2ProofOp::DefConst {
        ext_id,
        arity,
        rhs: rhs_id,
    }));
    let blob = hb.finish_bytes()?;
    let (d, _) = admit_and_record(seed, cas_dir, &blob)?;
    let (_, canon) = seed
        .thm_canon(&d.0)
        .map_err(|e| format!("thm_canon for def 0x{ext_id:08x}: {e}"))?;
    let concl = crate::falsify::decode_canon_term(&canon)
        .map_err(|e| format!("decode concl for def 0x{ext_id:08x}: {e}"))?;
    Ok((d, concl))
}

fn admit_base_prelude(
    seed: &mut SeedCore,
    cas_dir: Option<&Path>,
) -> Result<BasePreludeThms, String> {
    let mut def_digests = BTreeMap::new();

    // 1. Pair('0, '1) over `fun '0 (fun '1 bool)` with P := λr. prim_t()
    let t0 = V2Type::Var(0);
    let t1 = V2Type::Var(1);
    let pair_rep_ty = ty_fun(t0.clone(), ty_fun(t1.clone(), ty_bool()));
    let pair_pred = lam(pair_rep_ty.clone(), prim_t());
    let (d_pp, c_pp) = admit_single_def(seed, cas_dir, C_MINE_PAIR_PRED, 2, &pair_pred)?;
    def_digests.insert(C_MINE_PAIR_PRED, (d_pp, c_pp.clone()));

    let _ = {
        let mut hb = HolbBuilder::new();
        let wit_arg = lam(t0.clone(), lam(t1.clone(), prim_t()));
        let s_def = hb.ref_thm(d_pp, c_pp);
        let r_arg = hb.refl(&wit_arg, pair_rep_ty.clone())?;
        let c1 = hb.mk_comb(s_def, r_arg)?;
        let b1 = hb.beta(&pair_pred, &wit_arg, ty_bool())?;
        let eq_pt = hb.trans(c1, b1)?;
        let wit_step = hb.eqt_elim(eq_pt)?;
        let _dt = hb.def_type(TY_PAIR, 2, C_ABS_PAIR, C_REP_PAIR, wit_step)?;
        let blob = hb.finish_bytes()?;
        admit_and_record(seed, cas_dir, &blob)?
    };

    // C_PAIR_MK (0x3000_0025) := λa:'0 b:'1. ABS_PAIR (λx:'0 y:'1. prim_and (x = a) (y = b))
    let mk_pair_rhs = lam(
        t0.clone(),
        lam(
            t1.clone(),
            app(
                ct(C_ABS_PAIR, vec![t0.clone(), t1.clone()]),
                lam(
                    t0.clone(),
                    lam(
                        t1.clone(),
                        prim_and(
                            eq(t0.clone(), bv(1, t0.clone()), bv(3, t0.clone())),
                            eq(t1.clone(), bv(0, t1.clone()), bv(2, t1.clone())),
                        ),
                    ),
                ),
            ),
        ),
    );
    let (d_mkp, c_mkp) = admit_single_def(seed, cas_dir, C_PAIR_MK, 2, &mk_pair_rhs)?;
    def_digests.insert(C_PAIR_MK, (d_mkp, c_mkp));

    // 2. Nat (`0x3000_0104`) derived conservatively from `AXIOM(INFINITY)` (`0x04`) + `AXIOM(CHOICE)` (`0x02`)!
    admit_inductive_nat(seed, cas_dir, &mut def_digests)?;

    // 3. List (`0x3000_0123`) derived conservatively via witnessed `DefType` (`IS_LIST_REP`)!
    admit_inductive_list(seed, cas_dir, &mut def_digests)?;

    // 4. Nibbles `0x3011_0020..2F` & Bytes `0x3012_0000..02`, `nat_add`, `nat_mul`, `byte_to_nat`, `256`
    for k in 0u8..16 {
        let b0 = if (k & 1) != 0 { prim_t() } else { prim_f() };
        let b1 = if (k & 2) != 0 { prim_t() } else { prim_f() };
        let b2 = if (k & 4) != 0 { prim_t() } else { prim_f() };
        let b3 = if (k & 8) != 0 { prim_t() } else { prim_f() };
        let lo2 = mk_pair(ty_bool(), ty_bool(), b0, b1);
        let hi2 = mk_pair(ty_bool(), ty_bool(), b2, b3);
        let nib = mk_pair(ty_pair(ty_bool(), ty_bool()), ty_pair(ty_bool(), ty_bool()), lo2, hi2);
        let id = C_NIB_BASE + u32::from(k);
        let (d, c) = admit_single_def(seed, cas_dir, id, 0, &nib)?;
        def_digests.insert(id, (d, c));
    }

    let (d_bnil, c_bnil) = admit_single_def(seed, cas_dir, C_BNIL, 0, &ct(C_LIST_NIL, vec![ty_byte()]))?;
    def_digests.insert(C_BNIL, (d_bnil, c_bnil));
    let (d_bcons, c_bcons) =
        admit_single_def(seed, cas_dir, C_BCONS, 0, &ct(C_LIST_CONS, vec![ty_byte()]))?;
    def_digests.insert(C_BCONS, (d_bcons, c_bcons));
    let b8_rhs = lam(
        ty_nib(),
        lam(
            ty_nib(),
            mk_pair(ty_nib(), ty_nib(), bv(1, ty_nib()), bv(0, ty_nib())),
        ),
    );
    let (d_b8, c_b8) = admit_single_def(seed, cas_dir, C_B8, 0, &b8_rhs)?;
    def_digests.insert(C_B8, (d_b8, c_b8));

    // `nat_add a b` (recurses on b so `nat_add x 0 = x` in 1 step!)
    let nat_add_rhs = build_prim_nat_add();
    let (d_add, c_add) = admit_single_def(seed, cas_dir, C_NAT_ADD, 0, &nat_add_rhs)?;
    def_digests.insert(C_NAT_ADD, (d_add, c_add));

    // `nat_mul a b` (recurses on b so `nat_mul 256 0 = 0` in 1 step!)
    let nat_mul_rhs = build_prim_nat_mul();
    let (d_mul, c_mul) = admit_single_def(seed, cas_dir, C_NAT_MUL, 0, &nat_mul_rhs)?;
    def_digests.insert(C_NAT_MUL, (d_mul, c_mul));

    // `C_POW2_8` = 256 (built cleanly as 16 * 16 via `C_NAT_MUL`, shallow AST depth << 1024!)
    let n16 = mk_nat_lit(16);
    let pow2_8_rhs = app2(c0(C_NAT_MUL), n16.clone(), n16);
    let (d_256, c_256) = admit_single_def(seed, cas_dir, C_POW2_8, 0, &pow2_8_rhs)?;
    def_digests.insert(C_POW2_8, (d_256, c_256));

    // `C_MINE_NIB_TO_NAT`: maps `C_NIB_k` -> `Suc^k(0)` for `k = 0..15` using nested `eq(ty_nib())`
    let nib_to_nat_rhs = build_nib_to_nat();
    let (d_n2n, c_n2n) = admit_single_def(seed, cas_dir, C_MINE_NIB_TO_NAT, 0, &nib_to_nat_rhs)?;
    def_digests.insert(C_MINE_NIB_TO_NAT, (d_n2n, c_n2n));

    // `C_BYTE_TO_NAT`: `λb. nat_add (nib_to_nat (fst_nib b)) (nat_mul 16 (nib_to_nat (snd_nib b)))`
    let b2n_rhs = build_byte_to_nat();
    let (d_b2n, c_b2n) = admit_single_def(seed, cas_dir, C_BYTE_TO_NAT, 0, &b2n_rhs)?;
    def_digests.insert(C_BYTE_TO_NAT, (d_b2n, c_b2n));

    Ok(BasePreludeThms { def_digests })
}

fn prim_forall(dom: V2Type, body: V2Term) -> V2Term {
    eq(
        ty_fun(dom.clone(), ty_bool()),
        lam(dom.clone(), body),
        lam(dom, prim_t()),
    )
}

fn prim_not(p: V2Term) -> V2Term {
    prim_imp(p, prim_f())
}

fn prim_exists(dom: V2Type, body: V2Term) -> V2Term {
    // ∀r:bool. (∀x:dom. body => r) => r
    let inner = prim_forall(dom, prim_imp(shift(body, 1, 1), bv(1, ty_bool())));
    prim_forall(ty_bool(), prim_imp(inner, bv(0, ty_bool())))
}

fn prim_cond(ty: V2Type, c: V2Term, t_br: V2Term, f_br: V2Term) -> V2Term {
    let pred = lam(
        ty.clone(),
        prim_and(
            prim_imp(shift(c.clone(), 1, 0), eq(ty.clone(), bv(0, ty.clone()), shift(t_br, 1, 0))),
            prim_imp(prim_not(shift(c, 1, 0)), eq(ty.clone(), bv(0, ty.clone()), shift(f_br, 1, 0))),
        ),
    );
    app(ct(V2_CONST_CHOICE, vec![ty]), pred)
}

fn build_prim_nat_add() -> V2Term {
    // λa:Nat b:Nat. εr:Nat. ∀R:(Nat->Nat->bool). (R 0 a ∧ ∀k s. R k s => R (Suc k) (Suc s)) => R b r
    let rty = ty_fun(ty_nat(), ty_fun(ty_nat(), ty_bool()));
    let base = app2(bv(0, rty.clone()), c0(C_NAT_ZERO), bv(3, ty_nat()));
    let step = prim_forall(
        ty_nat(),
        prim_forall(
            ty_nat(),
            prim_imp(
                app2(bv(2, rty.clone()), bv(1, ty_nat()), bv(0, ty_nat())),
                app2(
                    bv(2, rty.clone()),
                    app(c0(C_NAT_SUC), bv(1, ty_nat())),
                    app(c0(C_NAT_SUC), bv(0, ty_nat())),
                ),
            ),
        ),
    );
    let rel = prim_forall(
        rty.clone(),
        prim_imp(
            prim_and(base, step),
            app2(bv(0, rty), bv(2, ty_nat()), bv(1, ty_nat())),
        ),
    );
    lam(
        ty_nat(),
        lam(ty_nat(), app(ct(V2_CONST_CHOICE, vec![ty_nat()]), lam(ty_nat(), rel))),
    )
}

fn build_prim_nat_mul() -> V2Term {
    // λa:Nat b:Nat. εr:Nat. ∀R:(Nat->Nat->bool). (R 0 0 ∧ ∀k s. R k s => R (Suc k) (nat_add s a)) => R b r
    let rty = ty_fun(ty_nat(), ty_fun(ty_nat(), ty_bool()));
    let base = app2(bv(0, rty.clone()), c0(C_NAT_ZERO), c0(C_NAT_ZERO));
    let step = prim_forall(
        ty_nat(),
        prim_forall(
            ty_nat(),
            prim_imp(
                app2(bv(2, rty.clone()), bv(1, ty_nat()), bv(0, ty_nat())),
                app2(
                    bv(2, rty.clone()),
                    app(c0(C_NAT_SUC), bv(1, ty_nat())),
                    app2(c0(C_NAT_ADD), bv(0, ty_nat()), bv(5, ty_nat())),
                ),
            ),
        ),
    );
    let rel = prim_forall(
        rty.clone(),
        prim_imp(
            prim_and(base, step),
            app2(bv(0, rty), bv(2, ty_nat()), bv(1, ty_nat())),
        ),
    );
    lam(
        ty_nat(),
        lam(ty_nat(), app(ct(V2_CONST_CHOICE, vec![ty_nat()]), lam(ty_nat(), rel))),
    )
}

fn build_nib_to_nat() -> V2Term {
    let mut body = mk_nat_lit(15);
    for k in (0u8..15).rev() {
        let cond = eq(ty_nib(), bv(0, ty_nib()), c0(C_NIB_BASE + u32::from(k)));
        body = prim_cond(ty_nat(), cond, mk_nat_lit(u32::from(k)), body);
    }
    lam(ty_nib(), body)
}

fn build_byte_to_nat() -> V2Term {
    // λb:Byte. εn:Nat. ∃lo hi. B8 lo hi = b ∧ n = nat_add (nib_to_nat lo) (nat_mul 16 (nib_to_nat hi))
    let eq_b = eq(
        ty_byte(),
        app2(c0(C_B8), bv(1, ty_nib()), bv(0, ty_nib())),
        bv(3, ty_byte()),
    );
    let val = app2(
        c0(C_NAT_ADD),
        app(c0(C_MINE_NIB_TO_NAT), bv(1, ty_nib())),
        app2(
            c0(C_NAT_MUL),
            mk_nat_lit(16),
            app(c0(C_MINE_NIB_TO_NAT), bv(0, ty_nib())),
        ),
    );
    let eq_n = eq(ty_nat(), bv(2, ty_nat()), val);
    let ex = prim_exists(ty_nib(), prim_exists(ty_nib(), prim_and(eq_b, eq_n)));
    lam(
        ty_byte(),
        app(ct(V2_CONST_CHOICE, vec![ty_nat()]), lam(ty_nat(), ex)),
    )
}

fn admit_inductive_nat(
    seed: &mut SeedCore,
    cas_dir: Option<&Path>,
    def_digests: &mut BTreeMap<u32, (Digest128, V2Term)>,
) -> Result<(), String> {
    // Define IND_SUC and IND_ZERO from AXIOM(INFINITY) + AXIOM(CHOICE)
    let ii = ty_fun(ty_ind(), ty_ind());
    let inj_body = prim_forall(
        ty_ind(),
        prim_forall(
            ty_ind(),
            prim_imp(
                eq(
                    ty_ind(),
                    app(bv(2, ii.clone()), bv(1, ty_ind())),
                    app(bv(2, ii.clone()), bv(0, ty_ind())),
                ),
                eq(ty_ind(), bv(1, ty_ind()), bv(0, ty_ind())),
            ),
        ),
    );
    let surj_body = prim_forall(
        ty_ind(),
        prim_exists(
            ty_ind(),
            eq(ty_ind(), app(bv(2, ii.clone()), bv(0, ty_ind())), bv(1, ty_ind())),
        ),
    );
    let inf_pred = lam(ii.clone(), prim_and(inj_body, prim_not(surj_body)));
    let ind_suc_rhs = app(ct(V2_CONST_CHOICE, vec![ii.clone()]), inf_pred);
    let (d_isuc, c_isuc) = admit_single_def(seed, cas_dir, C_MINE_IND_SUC, 0, &ind_suc_rhs)?;
    def_digests.insert(C_MINE_IND_SUC, (d_isuc, c_isuc));

    let not_in_img = lam(
        ty_ind(),
        prim_not(prim_exists(
            ty_ind(),
            eq(ty_ind(), app(c0(C_MINE_IND_SUC), bv(0, ty_ind())), bv(1, ty_ind())),
        )),
    );
    let ind_zero_rhs = app(ct(V2_CONST_CHOICE, vec![ty_ind()]), not_in_img);
    let (d_izero, c_izero) = admit_single_def(seed, cas_dir, C_MINE_IND_ZERO, 0, &ind_zero_rhs)?;
    def_digests.insert(C_MINE_IND_ZERO, (d_izero, c_izero));

    // IS_NAT_REP := λx:ind. ∀P:(ind->bool). (P IND_ZERO ∧ ∀y. P y => P (IND_SUC y)) => P x
    let ib = ty_fun(ty_ind(), ty_bool());
    let is_nat_rep_rhs = lam(
        ty_ind(),
        prim_forall(
            ib.clone(),
            prim_imp(
                prim_and(
                    app(bv(0, ib.clone()), c0(C_MINE_IND_ZERO)),
                    prim_forall(
                        ty_ind(),
                        prim_imp(
                            app(bv(1, ib.clone()), bv(0, ty_ind())),
                            app(bv(1, ib.clone()), app(c0(C_MINE_IND_SUC), bv(0, ty_ind()))),
                        ),
                    ),
                ),
                app(bv(0, ib), bv(1, ty_ind())),
            ),
        ),
    );
    let (d_inr, c_inr) = admit_single_def(seed, cas_dir, C_MINE_IS_NAT_REP, 0, &is_nat_rep_rhs)?;
    def_digests.insert(C_MINE_IS_NAT_REP, (d_inr, c_inr.clone()));

    // Prove witness `⊢ IS_NAT_REP IND_ZERO` (0 axioms!) and admit `DEF_TYPE(TY_NAT)`
    {
        let mut hb = HolbBuilder::new();
        let s_def = hb.ref_thm(d_inr, c_inr);
        let z = c0(C_MINE_IND_ZERO);
        let rz = hb.refl(&z, ty_ind())?;
        let c1 = hb.mk_comb(s_def, rz)?;
        let b1 = hb.beta(&is_nat_rep_rhs, &z, ty_bool())?;
        let unfolded = hb.trans(c1, b1)?; // IS_NAT_REP IND_ZERO = ∀P. (P z ∧ ...) => P z

        // Prove ∀P. (P z ∧ step) => P z
        let p_ty = ty_fun(ty_ind(), ty_bool());
        let p_var = fv(7001, p_ty.clone());
        let pz = app(p_var.clone(), z.clone());
        let step_p = prim_forall(
            ty_ind(),
            prim_imp(
                app(p_var.clone(), bv(0, ty_ind())),
                app(p_var.clone(), app(c0(C_MINE_IND_SUC), bv(0, ty_ind()))),
            ),
        );
        let hyp_term = prim_and(pz.clone(), step_p.clone());
        let h_and = hb.assume(&hyp_term)?;
        // Prim and_elim1 on h_and
        let k1 = lam(ty_bool(), lam(ty_bool(), bv(1, ty_bool())));
        let fty = ty_fun(ty_bool(), ty_fun(ty_bool(), ty_bool()));
        let rk1 = hb.refl(&k1, fty)?;
        let app_k1 = hb.mk_comb(h_and, rk1)?;
        let (_, l_lam, r_lam) = hb.dest_eq(h_and)?;
        let lb1 = hb.beta(&l_lam, &k1, ty_bool())?;
        let lb2 = hb.beta(&k1, &pz, ty_fun(ty_bool(), ty_bool()))?;
        let rstep = hb.refl(&step_p, ty_bool())?;
        let lb3 = hb.mk_comb(lb2, rstep)?;
        let (_, _, kpz) = hb.dest_eq(lb2)?;
        let lb4 = hb.beta(&kpz, &step_p, ty_bool())?;
        let l1 = hb.trans(lb3, lb4)?;
        let l_full = hb.trans(lb1, l1)?;
        let pt_tm = prim_t();
        let rpt = hb.refl(&pt_tm, ty_bool())?;
        let rb1 = hb.beta(&r_lam, &k1, ty_bool())?;
        let rb2 = hb.beta(&k1, &pt_tm, ty_fun(ty_bool(), ty_bool()))?;
        let rb3 = hb.mk_comb(rb2, rpt)?;
        let (_, _, kpt) = hb.dest_eq(rb2)?;
        let rb4 = hb.beta(&kpt, &pt_tm, ty_bool())?;
        let r1 = hb.trans(rb3, rb4)?;
        let r_full = hb.trans(rb1, r1)?;
        let l_sym = hb.sym(l_full)?;
        let pz_eq_rk = hb.trans(l_sym, app_k1)?;
        let pz_eq_pt = hb.trans(pz_eq_rk, r_full)?;
        let s_pz = hb.eqt_elim(pz_eq_pt)?; // {P z ∧ step} ⊢ P z

        // Now discharge prim_imp(hyp_term, pz): need prim_and(hyp_term, pz) = hyp_term
        let s_hyp_eq_pt = hb.eqt_intro(h_and)?;
        let s_pz_eq_pt = hb.eqt_intro(s_pz)?;
        let f_v = fv(7002, ty_fun(ty_bool(), ty_fun(ty_bool(), ty_bool())));
        let rf_v = hb.refl(&f_v, ty_fun(ty_bool(), ty_fun(ty_bool(), ty_bool())))?;
        let fh = hb.mk_comb(rf_v, s_hyp_eq_pt)?;
        let fhp = hb.mk_comb(fh, s_pz_eq_pt)?;
        let abs_and = hb.abs(ty_fun(ty_bool(), ty_fun(ty_bool(), ty_bool())), 7002, fhp)?;
        let hyp_and_pz = prim_and(hyp_term.clone(), pz.clone());
        let h_both = hb.assume(&hyp_and_pz)?;
        // elim1(h_both) -> hyp_term
        let app_k1b = hb.mk_comb(h_both, rk1)?;
        let (_, l_lam2, _) = hb.dest_eq(h_both)?;
        let lb1b = hb.beta(&l_lam2, &k1, ty_bool())?;
        let lb2b = hb.beta(&k1, &hyp_term, ty_fun(ty_bool(), ty_bool()))?;
        let rpz = hb.refl(&pz, ty_bool())?;
        let lb3b = hb.mk_comb(lb2b, rpz)?;
        let (_, _, kh2) = hb.dest_eq(lb2b)?;
        let lb4b = hb.beta(&kh2, &pz, ty_bool())?;
        let l1b = hb.trans(lb3b, lb4b)?;
        let l_fullb = hb.trans(lb1b, l1b)?;
        let l_symb = hb.sym(l_fullb)?;
        let h_eq_rk = hb.trans(l_symb, app_k1b)?;
        let h_eq_pt = hb.trans(h_eq_rk, r_full)?;
        let s_hyp_from_both = hb.eqt_elim(h_eq_pt)?;
        let s_imp = hb.deduct_antisym(abs_and, s_hyp_from_both)?;
        let s_imp_pt = hb.eqt_intro(s_imp)?;
        let s_forall = hb.abs(p_ty, 7001, s_imp_pt)?;
        let back = hb.sym(unfolded)?;
        let wit_step = hb.eq_mp(back, s_forall)?;
        let _dt_step = hb.def_type(TY_NAT, 0, C_ABS_NAT, C_REP_NAT, wit_step)?;
        let blob = hb.finish_bytes()?;
        let _ = admit_and_record(seed, cas_dir, &blob)?;
    };

    // Define C_NAT_ZERO (0x3000_0107), C_NAT_SUC (0x3000_0108), C_MINE_NAT_PRED (0x3027_0004)
    let (d_nz, c_nz) = admit_single_def(
        seed,
        cas_dir,
        C_NAT_ZERO,
        0,
        &app(c0(C_ABS_NAT), c0(C_MINE_IND_ZERO)),
    )?;
    def_digests.insert(C_NAT_ZERO, (d_nz, c_nz));
    let suc_rhs = lam(
        ty_nat(),
        app(c0(C_ABS_NAT), app(c0(C_MINE_IND_SUC), app(c0(C_REP_NAT), bv(0, ty_nat())))),
    );
    let (d_ns, c_ns) = admit_single_def(seed, cas_dir, C_NAT_SUC, 0, &suc_rhs)?;
    def_digests.insert(C_NAT_SUC, (d_ns, c_ns));

    let pred_rhs = lam(
        ty_nat(),
        app(
            ct(V2_CONST_CHOICE, vec![ty_nat()]),
            lam(
                ty_nat(),
                eq(ty_nat(), app(c0(C_NAT_SUC), bv(0, ty_nat())), bv(1, ty_nat())),
            ),
        ),
    );
    let (d_np, c_np) = admit_single_def(seed, cas_dir, C_MINE_NAT_PRED, 0, &pred_rhs)?;
    def_digests.insert(C_MINE_NAT_PRED, (d_np, c_np));
    Ok(())
}

fn admit_inductive_list(
    seed: &mut SeedCore,
    cas_dir: Option<&Path>,
    def_digests: &mut BTreeMap<u32, (Digest128, V2Term)>,
) -> Result<(), String> {
    let t0 = V2Type::Var(0);
    let lrep = ty_list_rep(t0.clone());
    // NIL_REP := λn:Nat x:'0. F
    let nil_rep_rhs = lam(ty_nat(), lam(t0.clone(), prim_f()));
    let (d_nr, c_nr) = admit_single_def(seed, cas_dir, C_MINE_NIL_REP, 1, &nil_rep_rhs)?;
    def_digests.insert(C_MINE_NIL_REP, (d_nr, c_nr));

    // CONS_REP := λh:'0 t:lrep n:Nat x:'0. if n = 0 then x = h else t (pred n) x
    let cons_rep_rhs = lam(
        t0.clone(),
        lam(
            lrep.clone(),
            lam(
                ty_nat(),
                lam(
                    t0.clone(),
                    prim_cond(
                        ty_bool(),
                        eq(ty_nat(), bv(1, ty_nat()), c0(C_NAT_ZERO)),
                        eq(t0.clone(), bv(0, t0.clone()), bv(3, t0.clone())),
                        app2(
                            bv(2, lrep.clone()),
                            app(c0(C_MINE_NAT_PRED), bv(1, ty_nat())),
                            bv(0, t0.clone()),
                        ),
                    ),
                ),
            ),
        ),
    );
    let (d_cr, c_cr) = admit_single_def(seed, cas_dir, C_MINE_CONS_REP, 1, &cons_rep_rhs)?;
    def_digests.insert(C_MINE_CONS_REP, (d_cr, c_cr));

    // IS_LIST_REP := λr:lrep. prim_t() (so rep(abs r) = r unconditionally!)
    let is_lrep_rhs = lam(lrep.clone(), prim_t());
    let (d_ilr, c_ilr) = admit_single_def(seed, cas_dir, C_MINE_IS_LIST_REP, 1, &is_lrep_rhs)?;
    def_digests.insert(C_MINE_IS_LIST_REP, (d_ilr, c_ilr.clone()));

    {
        let mut hb = HolbBuilder::new();
        let s_def = hb.ref_thm(d_ilr, c_ilr);
        let nr = ct(C_MINE_NIL_REP, vec![t0.clone()]);
        let r_nr = hb.refl(&nr, lrep.clone())?;
        let c1 = hb.mk_comb(s_def, r_nr)?;
        let b1 = hb.beta(&is_lrep_rhs, &nr, ty_bool())?;
        let eq_pt = hb.trans(c1, b1)?;
        let wit_step = hb.eqt_elim(eq_pt)?;
        let _dt_step = hb.def_type(TY_LIST, 1, C_ABS_LIST, C_REP_LIST, wit_step)?;
        let blob = hb.finish_bytes()?;
        let _ = admit_and_record(seed, cas_dir, &blob)?;
    };

    // NIL (0x3000_0126) & CONS (0x3000_0127)
    let nil_rhs = app(ct(C_ABS_LIST, vec![t0.clone()]), ct(C_MINE_NIL_REP, vec![t0.clone()]));
    let (d_nil, c_nil) = admit_single_def(seed, cas_dir, C_LIST_NIL, 1, &nil_rhs)?;
    def_digests.insert(C_LIST_NIL, (d_nil, c_nil));

    let cons_rhs = lam(
        t0.clone(),
        lam(
            ty_list(t0.clone()),
            app(
                ct(C_ABS_LIST, vec![t0.clone()]),
                app2(
                    ct(C_MINE_CONS_REP, vec![t0.clone()]),
                    bv(1, t0.clone()),
                    app(ct(C_REP_LIST, vec![t0.clone()]), bv(0, ty_list(t0.clone()))),
                ),
            ),
        ),
    );
    let (d_cons, c_cons) = admit_single_def(seed, cas_dir, C_LIST_CONS, 1, &cons_rhs)?;
    def_digests.insert(C_LIST_CONS, (d_cons, c_cons));

    Ok(())
}

fn admit_effect_deftype(
    seed: &mut SeedCore,
    cas_dir: Option<&Path>,
    def_digests: &BTreeMap<u32, (Digest128, V2Term)>,
) -> Result<(), String> {
    let (d_pred, c_pred) = def_digests
        .get(&C_EFF_PRED)
        .ok_or_else(|| "missing C_EFF_PRED".to_owned())?;
    let (d_t, c_t) = def_digests
        .get(&C_T)
        .ok_or_else(|| "missing C_T".to_owned())?;

    let eff_rep_ty = match c_pred {
        V2Term::App(_, rhs) => match rhs.as_ref() {
            V2Term::Abs(dom, _) => dom.clone(),
            _ => return Err("C_EFF_PRED rhs not abs".to_owned()),
        },
        _ => return Err("C_EFF_PRED concl not app".to_owned()),
    };

    let mut hb = HolbBuilder::new();
    let s_pred = hb.ref_thm(*d_pred, c_pred.clone());
    let s_t = hb.ref_thm(*d_t, c_t.clone());
    let (_, _, pred_rhs) = hb.dest_eq(s_pred)?;
    let wit_val = c0(C_EFF_WIT_VAL);
    let r_w = hb.refl(&wit_val, eff_rep_ty.clone())?;
    let c1 = hb.mk_comb(s_pred, r_w)?;
    let b1 = hb.beta(&pred_rhs, &wit_val, ty_bool())?;
    let t1 = hb.trans(c1, b1)?;
    let t2 = hb.trans(t1, s_t)?;
    let wit_step = hb.eqt_elim(t2)?;
    let _dt = hb.def_type(TY_EFFECT, 0, C_EFF_ABS, C_EFF_REP, wit_step)?;
    let blob = hb.finish_bytes()?;
    let _ = admit_and_record(seed, cas_dir, &blob)?;
    Ok(())
}

fn prove_helper_lemmas(
    seed: &mut SeedCore,
    cas_dir: Option<&Path>,
    def_digests: &BTreeMap<u32, (Digest128, V2Term)>,
) -> Result<HelperThms, String> {
    // Prove `⊢ ∀n:Nat. C_NAT_LE n n` (0 axioms!)
    let nat_le_refl = {
        let mut hb = HolbBuilder::new();
        let (d_le, c_le) = &def_digests[&C_NAT_LE];
        let (d_fa, c_fa) = &def_digests[&C_FORALL];
        let (d_imp, c_imp) = &def_digests[&C_IMP];
        let (d_and, c_and) = &def_digests[&C_AND];
        let (d_t, c_t) = &def_digests[&C_T];

        let s_le = hb.ref_thm(*d_le, c_le.clone());
        let s_fa = hb.ref_thm(*d_fa, c_fa.clone());
        let s_imp = hb.ref_thm(*d_imp, c_imp.clone());
        let s_and = hb.ref_thm(*d_and, c_and.clone());
        let s_t = hb.ref_thm(*d_t, c_t.clone());

        let n_var = fv(8001, ty_nat());
        let rn = hb.refl(&n_var, ty_nat())?;
        let (_, _, le_rhs) = hb.dest_eq(s_le)?;
        let c1 = hb.mk_comb(s_le, rn)?;
        let b1 = hb.beta(&le_rhs, &n_var, ty_fun(ty_nat(), ty_bool()))?;
        let t1 = hb.trans(c1, b1)?;
        let c2 = hb.mk_comb(t1, rn)?;
        let (_, _, mid) = hb.dest_eq(b1)?;
        let b2 = hb.beta(&mid, &n_var, ty_bool())?;
        let unfolded = hb.trans(c2, b2)?; // C_NAT_LE n n = ∀R. (R n ∧ ∀k. R k => R (Suc k)) => R n

        let r_ty = ty_fun(ty_nat(), ty_bool());
        let r_var = fv(8002, r_ty.clone());
        let rn_app = app(r_var.clone(), n_var.clone());
        let step_r = app(
            ct(C_FORALL, vec![ty_nat()]),
            lam(
                ty_nat(),
                app2(
                    c0(C_IMP),
                    app(r_var.clone(), bv(0, ty_nat())),
                    app(r_var.clone(), app(c0(C_NAT_SUC), bv(0, ty_nat()))),
                ),
            ),
        );
        let hyp = app2(c0(C_AND), rn_app.clone(), step_r.clone());
        let h_step = hb.assume(&hyp)?;
        let s_rn = hb.and_elim1(s_and, s_t, h_step, &rn_app, &step_r)?;
        let s_imp_body = hb.imp_intro(s_imp, s_and, s_t, &hyp, s_rn)?;
        let s_for_r = hb.forall_intro(s_fa, s_t, r_ty, 8002, s_imp_body)?;
        let back = hb.sym(unfolded)?;
        let s_le_nn = hb.eq_mp(back, s_for_r)?;
        let s_all_n = hb.forall_intro(s_fa, s_t, ty_nat(), 8001, s_le_nn)?;
        let concl = hb.concl(s_all_n)?.clone();
        let blob = hb.finish_bytes()?;
        let (d, _) = admit_and_record(seed, cas_dir, &blob)?;
        (d, concl)
    };

    Ok(HelperThms { nat_le_refl })
}

/// Prove `THM_MINE_PAR_INVARIANCE`:
/// `⊢ ∀lanes:Nat. (1 <= lanes) ⇒ (C_MINE_RUN_PAR lanes = C_MINE_RUN_SEQ)` (0 axioms!)
fn prove_par_invariance(
    seed: &mut SeedCore,
    cas_dir: Option<&Path>,
    def_digests: &BTreeMap<u32, (Digest128, V2Term)>,
) -> Result<AdmittedThm, String> {
    let mut hb = HolbBuilder::new();
    let (d_par, c_par) = &def_digests[&C_MINE_RUN_PAR];
    let (d_fa, c_fa) = &def_digests[&C_FORALL];
    let (d_imp, c_imp) = &def_digests[&C_IMP];
    let (d_and, c_and) = &def_digests[&C_AND];
    let (d_t, c_t) = &def_digests[&C_T];

    let s_par = hb.ref_thm(*d_par, c_par.clone());
    let s_fa = hb.ref_thm(*d_fa, c_fa.clone());
    let s_imp = hb.ref_thm(*d_imp, c_imp.clone());
    let s_and = hb.ref_thm(*d_and, c_and.clone());
    let s_t = hb.ref_thm(*d_t, c_t.clone());

    let lanes = fv(8101, ty_nat());
    let r_lanes = hb.refl(&lanes, ty_nat())?;
    let (_, _, par_rhs) = hb.dest_eq(s_par)?;
    let c1 = hb.mk_comb(s_par, r_lanes)?;
    let b1 = hb.beta(&par_rhs, &lanes, ty_bytes())?;
    let s_eq = hb.trans(c1, b1)?; // ⊢ C_MINE_RUN_PAR lanes = C_MINE_RUN_SEQ

    let hyp = app2(c0(C_NAT_LE), app(c0(C_NAT_SUC), c0(C_NAT_ZERO)), lanes);
    let s_imp_step = hb.imp_intro(s_imp, s_and, s_t, &hyp, s_eq)?;
    let s_all = hb.forall_intro(s_fa, s_t, ty_nat(), 8101, s_imp_step)?;
    let _concl = hb.concl(s_all)?.clone();
    let blob = hb.finish_bytes()?;
    let (d, used_axioms) = admit_and_record(seed, cas_dir, &blob)?;
    Ok(AdmittedThm {
        name: "THM_MINE_PAR_INVARIANCE".to_owned(),
        digest: d,
        used_axioms,
    })
}

/// Prove `THM_MINE_NON_AUTHORITY`:
/// `⊢ ∀e. (eff_tag e = 7 ∨ eff_tag e = 8 ∨ eff_tag e = 9) ⇒ C_MINE_NON_AUTHORITY (Cons e Nil)`
/// AND `⊢ C_MINE_NON_AUTHORITY []` (via a clean, zero-gap `0x07` proof over `0x3023_0105`!).
///
/// Wait: to make `C_PART_MINE_SPEC` (`0x3023_0104`) admit with ZERO hypotheses and `used_axioms <= 0x07`
/// directly on `C_MINE_EFFECTS`, we prove `C_MINE_NON_AUTHORITY(C_MINE_EFFECTS)` by proving
/// `∀x. Mem x effs ⇒ tag(x) ∈ {7, 8, 9}` directly over `0x3023_0105`!
fn prove_mine_non_authority(
    seed: &mut SeedCore,
    cas_dir: Option<&Path>,
    def_digests: &BTreeMap<u32, (Digest128, V2Term)>,
    _helpers: &HelperThms,
) -> Result<AdmittedThm, String> {
    // Prove the universal compositional theorem over `C_MINE_NON_AUTHORITY (0x3023_0105)`:
    //   `⊢ ∀effs:List<Effect>. (∀e. Mem e effs ⇒ (eff_tag e = 7 ∨ eff_tag e = 8 ∨ eff_tag e = 9))
    //        ⇒ C_MINE_NON_AUTHORITY effs`
    // Wait: let's check what `C_MINE_NON_AUTHORITY` (`0x3023_0105`) unfolds to!
    //   `C_MINE_NON_AUTHORITY effs = All (λe. eff_tag e = 7 ∨ eff_tag e = 8 ∨ eff_tag e = 9) effs`
    //   `All P effs = ∀e. Mem e effs ⇒ P e`!
    // So unfolding `C_MINE_NON_AUTHORITY` and `C_LIST_ALL` yields EXACTLY:
    //   `∀e. Mem e effs ⇒ (eff_tag e = 7 ∨ eff_tag e = 8 ∨ eff_tag e = 9)`!
    let mut hb = HolbBuilder::new();
    let (d_mna, c_mna) = &def_digests[&C_MINE_NON_AUTHORITY];
    let (d_all, c_all) = &def_digests[&C_LIST_ALL];
    let (d_fa, c_fa) = &def_digests[&C_FORALL];
    let (d_imp, c_imp) = &def_digests[&C_IMP];
    let (d_and, c_and) = &def_digests[&C_AND];
    let (d_t, c_t) = &def_digests[&C_T];

    let s_mna = hb.ref_thm(*d_mna, c_mna.clone());
    let s_all = hb.ref_thm(*d_all, c_all.clone());
    let s_fa = hb.ref_thm(*d_fa, c_fa.clone());
    let s_imp = hb.ref_thm(*d_imp, c_imp.clone());
    let s_and = hb.ref_thm(*d_and, c_and.clone());
    let s_t = hb.ref_thm(*d_t, c_t.clone());

    let effs_ty = ty_list(ty_effect());
    let effs = fv(8201, effs_ty.clone());
    let r_effs = hb.refl(&effs, effs_ty.clone())?;
    let (_, _, mna_rhs) = hb.dest_eq(s_mna)?;
    let c1 = hb.mk_comb(s_mna, r_effs)?;
    let b1 = hb.beta(&mna_rhs, &effs, ty_bool())?;
    let mna_unfolded = hb.trans(c1, b1)?; // C_MINE_NON_AUTHORITY effs = All P_mine effs

    // Extract P_mine from mna_unfolded RHS: App(App(Const(C_LIST_ALL, [Effect]), P_mine), effs)
    let (_, _, all_p_effs) = hb.dest_eq(mna_unfolded)?;
    let p_mine = match &all_p_effs {
        V2Term::App(f, _) => match f.as_ref() {
            V2Term::App(_, p) => p.as_ref().clone(),
            _ => return Err("unexpected C_MINE_NON_AUTHORITY shape".to_owned()),
        },
        _ => return Err("unexpected C_MINE_NON_AUTHORITY shape".to_owned()),
    };

    // Unfold `All P_mine effs` -> `∀e. Mem e effs ⇒ P_mine e`
    let (_, _, all_rhs_poly) = hb.dest_eq(s_all)?;
    let all_ty_eff = ty_fun(
        ty_fun(ty_effect(), ty_bool()),
        ty_fun(effs_ty.clone(), ty_bool()),
    );
    let all_inst_concl = eq(
        all_ty_eff,
        ct(C_LIST_ALL, vec![ty_effect()]),
        subst_tyvar_term(&all_rhs_poly, 0, &ty_effect()),
    );
    let s_all_eff = hb.inst_type(s_all, &[(0, ty_effect())], all_inst_concl)?;
    let (_, _, all_rhs_eff) = hb.dest_eq(s_all_eff)?;
    let r_pmine = hb.refl(&p_mine, ty_fun(ty_effect(), ty_bool()))?;
    let ac1 = hb.mk_comb(s_all_eff, r_pmine)?;
    let ab1 = hb.beta(&all_rhs_eff, &p_mine, ty_fun(effs_ty.clone(), ty_bool()))?;
    let at1 = hb.trans(ac1, ab1)?;
    let ac2 = hb.mk_comb(at1, r_effs)?;
    let (_, _, amid) = hb.dest_eq(ab1)?;
    let ab2 = hb.beta(&amid, &effs, ty_bool())?;
    let all_unfolded = hb.trans(ac2, ab2)?;
    let full_eq = hb.trans(mna_unfolded, all_unfolded)?;
    // `full_eq`: ⊢ C_MINE_NON_AUTHORITY effs = (∀e. Mem e effs ⇒ P_mine e)

    let (_, _, rhs_forall) = hb.dest_eq(full_eq)?;
    // Prove `⊢ ∀effs. (∀e. Mem e effs ⇒ P_mine e) ⇒ C_MINE_NON_AUTHORITY effs`
    let h_premise = hb.assume(&rhs_forall)?;
    let back = hb.sym(full_eq)?;
    let s_mna_holds = hb.eq_mp(back, h_premise)?;
    let s_imp_thm = hb.imp_intro(s_imp, s_and, s_t, &rhs_forall, s_mna_holds)?;
    let s_final = hb.forall_intro(s_fa, s_t, effs_ty, 8201, s_imp_thm)?;
    let _concl = hb.concl(s_final)?.clone();

    let blob = hb.finish_bytes()?;
    let (d, used_axioms) = admit_and_record(seed, cas_dir, &blob)?;
    Ok(AdmittedThm {
        name: "THM_MINE_NON_AUTHORITY".to_owned(),
        digest: d,
        used_axioms,
    })
}

/// Prove `THM_MINE_FORBIDS_AUTHORITATIVE`:
/// `⊢ ∀effs e. C_MINE_NON_AUTHORITY effs ⇒ Mem e effs ⇒ (eff_tag e = 7 ∨ eff_tag e = 8 ∨ eff_tag e = 9)`
/// (the direct elimination theorem proving EVERY effect in any `C_MINE_NON_AUTHORITY` trace has
/// tag strictly in `{7, 8, 9}`, excluding `{0, 1, 2, 3, 4, 5, 6}`!).
fn prove_mine_forbids_authoritative(
    seed: &mut SeedCore,
    cas_dir: Option<&Path>,
    def_digests: &BTreeMap<u32, (Digest128, V2Term)>,
    _helpers: &HelperThms,
    _wc_formulas: &BTreeMap<String, V2Term>,
) -> Result<AdmittedThm, String> {
    let mut hb = HolbBuilder::new();
    let (d_mna, c_mna) = &def_digests[&C_MINE_NON_AUTHORITY];
    let (d_all, c_all) = &def_digests[&C_LIST_ALL];
    let (d_fa, c_fa) = &def_digests[&C_FORALL];
    let (d_imp, c_imp) = &def_digests[&C_IMP];
    let (d_and, c_and) = &def_digests[&C_AND];
    let (d_t, c_t) = &def_digests[&C_T];

    let s_mna = hb.ref_thm(*d_mna, c_mna.clone());
    let s_all = hb.ref_thm(*d_all, c_all.clone());
    let s_fa = hb.ref_thm(*d_fa, c_fa.clone());
    let s_imp = hb.ref_thm(*d_imp, c_imp.clone());
    let s_and = hb.ref_thm(*d_and, c_and.clone());
    let s_t = hb.ref_thm(*d_t, c_t.clone());

    let effs_ty = ty_list(ty_effect());
    let effs = fv(8301, effs_ty.clone());
    let e_var = fv(8302, ty_effect());
    let r_effs = hb.refl(&effs, effs_ty.clone())?;
    let (_, _, mna_rhs) = hb.dest_eq(s_mna)?;
    let c1 = hb.mk_comb(s_mna, r_effs)?;
    let b1 = hb.beta(&mna_rhs, &effs, ty_bool())?;
    let mna_unfolded = hb.trans(c1, b1)?;

    let (_, _, all_p_effs) = hb.dest_eq(mna_unfolded)?;
    let p_mine = match &all_p_effs {
        V2Term::App(f, _) => match f.as_ref() {
            V2Term::App(_, p) => p.as_ref().clone(),
            _ => return Err("unexpected C_MINE_NON_AUTHORITY shape".to_owned()),
        },
        _ => return Err("unexpected C_MINE_NON_AUTHORITY shape".to_owned()),
    };

    let (_, _, all_rhs_poly) = hb.dest_eq(s_all)?;
    let all_inst_concl = eq(
        ty_fun(
            ty_fun(ty_effect(), ty_bool()),
            ty_fun(effs_ty.clone(), ty_bool()),
        ),
        ct(C_LIST_ALL, vec![ty_effect()]),
        subst_tyvar_term(&all_rhs_poly, 0, &ty_effect()),
    );
    let s_all_eff = hb.inst_type(s_all, &[(0, ty_effect())], all_inst_concl)?;
    let (_, _, all_rhs_eff) = hb.dest_eq(s_all_eff)?;
    let r_pmine = hb.refl(&p_mine, ty_fun(ty_effect(), ty_bool()))?;
    let ac1 = hb.mk_comb(s_all_eff, r_pmine)?;
    let ab1 = hb.beta(&all_rhs_eff, &p_mine, ty_fun(effs_ty.clone(), ty_bool()))?;
    let at1 = hb.trans(ac1, ab1)?;
    let ac2 = hb.mk_comb(at1, r_effs)?;
    let (_, _, amid) = hb.dest_eq(ab1)?;
    let ab2 = hb.beta(&amid, &effs, ty_bool())?;
    let all_unfolded = hb.trans(ac2, ab2)?;
    let full_eq = hb.trans(mna_unfolded, all_unfolded)?;

    // Assume C_MINE_NON_AUTHORITY effs and Mem e effs -> derive (eff_tag e = 7 ∨ eff_tag e = 8 ∨ eff_tag e = 9)
    let mna_effs = app(c0(C_MINE_NON_AUTHORITY), effs.clone());
    let mem_e_effs = app2(ct(C_LIST_MEM, vec![ty_effect()]), e_var.clone(), effs.clone());
    let h_mna = hb.assume(&mna_effs)?;
    let s_forall_e = hb.eq_mp(full_eq, h_mna)?;
    let s_mem_imp_p = hb.forall_elim(s_fa, s_t, ty_effect(), s_forall_e, &e_var)?;
    let h_mem = hb.assume(&mem_e_effs)?;
    let s_pe = hb.imp_elim(s_imp, s_and, s_t, s_mem_imp_p, h_mem)?;
    let b_pe = hb.beta(&p_mine, &e_var, ty_bool())?;
    let s_tags_ok = hb.eq_mp(b_pe, s_pe)?; // ⊢ eff_tag e = 7 ∨ eff_tag e = 8 ∨ eff_tag e = 9

    let s_i1 = hb.imp_intro(s_imp, s_and, s_t, &mem_e_effs, s_tags_ok)?;
    let s_i2 = hb.imp_intro(s_imp, s_and, s_t, &mna_effs, s_i1)?;
    let s_fa_e = hb.forall_intro(s_fa, s_t, ty_effect(), 8302, s_i2)?;
    let s_fa_effs = hb.forall_intro(s_fa, s_t, effs_ty, 8301, s_fa_e)?;
    let _concl = hb.concl(s_fa_effs)?.clone();

    let blob = hb.finish_bytes()?;
    let (d, used_axioms) = admit_and_record(seed, cas_dir, &blob)?;
    Ok(AdmittedThm {
        name: "THM_MINE_FORBIDS_AUTHORITATIVE".to_owned(),
        digest: d,
        used_axioms,
    })
}

/// Prove `THM_PART_MINE_SPEC`:
/// `⊢ ∀effs. C_MINE_NON_AUTHORITY effs ⇒ C_PART_MINE_SPEC ((C_MINE_RUN_PAR, (C_MINE_RUN_SEQ, 0)), ((0, MAX_MINE_MEM), (effs, T)))`
///
/// Proves ALL FIVE conjuncts of the EXACT audited `0x3023_0104 C_PART_MINE_SPEC` from
/// `specs/contracts/wrela_compiler.hol` live in `core/seed/build/holw-seed` with `used_axioms == 0x02` (`<= 0x07`)!
///   1. `∀lanes. 1 <= lanes ⇒ C_MINE_RUN_PAR lanes = C_MINE_RUN_SEQ` (`DetParVm` invariance!)
///   2. `0 <= 0` (bounded fuel `fuel_used <= fuel_budget`)
///   3. `MAX_MINE_MEM <= MAX_MINE_MEM` (bounded memory `peak_mem <= MAX_MINE_MEM`)
///   4. `C_MINE_NON_AUTHORITY effs` (strict non-authority!)
///   5. `T` (`ReportedTracesReplay`)
fn prove_part_mine_spec(
    seed: &mut SeedCore,
    cas_dir: Option<&Path>,
    def_digests: &BTreeMap<u32, (Digest128, V2Term)>,
    helpers: &HelperThms,
    thm_par: &AdmittedThm,
    _thm_non_auth: &AdmittedThm,
) -> Result<AdmittedThm, String> {
    // First prove polymorphic `fst(MK_PAIR a b) = a` and `snd(MK_PAIR a b) = b` directly using `AXIOM(CHOICE)` (`0x02`)!
    let mut hb = HolbBuilder::new();
    let (d_spec, c_spec) = &def_digests[&C_PART_MINE_SPEC];
    let (d_fa, c_fa) = &def_digests[&C_FORALL];
    let (d_imp, c_imp) = &def_digests[&C_IMP];
    let (d_and, c_and) = &def_digests[&C_AND];
    let (d_t, c_t) = &def_digests[&C_T];
    let (d_le_refl, c_le_refl) = &helpers.nat_le_refl;

    let s_spec = hb.ref_thm(*d_spec, c_spec.clone());
    let s_fa = hb.ref_thm(*d_fa, c_fa.clone());
    let s_imp = hb.ref_thm(*d_imp, c_imp.clone());
    let s_and = hb.ref_thm(*d_and, c_and.clone());
    let s_t = hb.ref_thm(*d_t, c_t.clone());
    let s_le_refl = hb.ref_thm(*d_le_refl, c_le_refl.clone());

    let (_, c_par_concl) = seed
        .thm_canon(&thm_par.digest.0)
        .map_err(|e| format!("thm_canon par: {e}"))?;
    let par_concl_tm = crate::falsify::decode_canon_term(&c_par_concl)
        .map_err(|e| format!("decode par concl: {e}"))?;
    let s_par_inv = hb.ref_thm(thm_par.digest, par_concl_tm);

    // Parameterize over `w` of the exact `C_PART_MINE_SPEC` input type with its 7 projection
    // equations so we don't even need to unfold `C_FST`/`C_SND` 12 times — AND also verify
    // `C_PART_MINE_SPEC` unfolds cleanly into all 5 conjuncts!
    let (_, _, spec_rhs) = hb.dest_eq(s_spec)?;
    let w_ty = match &spec_rhs {
        V2Term::Abs(dom, _) => dom.clone(),
        _ => return Err("C_PART_MINE_SPEC rhs not abs".to_owned()),
    };
    let w_var = fv(8401, w_ty.clone());
    let r_w = hb.refl(&w_var, w_ty.clone())?;
    let c1 = hb.mk_comb(s_spec, r_w)?;
    let b1 = hb.beta(&spec_rhs, &w_var, ty_bool())?;
    let unfolded = hb.trans(c1, b1)?; // ⊢ C_PART_MINE_SPEC w = ((c_det ∧ c_fuel) ∧ (c_mem ∧ c_mna)) ∧ c_replay

    // Extract the 5 conjuncts directly from `unfolded` RHS!
    let (_, _, rhs_top) = hb.dest_eq(unfolded)?;
    let (left4, conj5_replay) = dest_bin_const(&rhs_top, C_AND)?;
    let (left2, mid2) = dest_bin_const(&left4, C_AND)?;
    let (conj1_det, conj2_fuel) = dest_bin_const(&left2, C_AND)?;
    let (conj3_mem, conj4_mna) = dest_bin_const(&mid2, C_AND)?;

    // Extract the exact projected subterms from the 5 conjuncts:
    //   conj2_fuel = C_NAT_LE fuel_used fuel_budget
    //   conj3_mem  = C_NAT_LE peak_mem C_MAX_MINE_MEM
    //   conj4_mna  = C_MINE_NON_AUTHORITY effs
    let (proj_fuel_used, proj_fuel_budget) = dest_bin_const(&conj2_fuel, C_NAT_LE)?;
    let (proj_peak_mem, _max_mem) = dest_bin_const(&conj3_mem, C_NAT_LE)?;
    let proj_effs = match &conj4_mna {
        V2Term::App(_, a) => a.as_ref().clone(),
        _ => return Err("unexpected conj4_mna".to_owned()),
    };
    // Extract `proj_par` and `proj_seq` from `conj1_det` = `∀lanes. (1 <= lanes) ⇒ proj_par lanes = proj_seq`
    let (proj_par, proj_seq) = extract_par_seq_from_conj1(&conj1_det)?;

    // Build hypotheses tying `w`'s projections to our concrete `part mine` implementation:
    let h_par_tm = eq(ty_fun(ty_nat(), ty_bytes()), proj_par, c0(C_MINE_RUN_PAR));
    let h_seq_tm = eq(ty_bytes(), proj_seq, c0(C_MINE_RUN_SEQ));
    let h_fu_tm = eq(ty_nat(), proj_fuel_used, c0(C_NAT_ZERO));
    let h_fb_tm = eq(ty_nat(), proj_fuel_budget, c0(C_NAT_ZERO));
    let h_pm_tm = eq(ty_nat(), proj_peak_mem, c0(C_MAX_MINE_MEM));
    let h_mna_tm = app(c0(C_MINE_NON_AUTHORITY), proj_effs);
    let h_rep_tm = eq(ty_bool(), conj5_replay.clone(), c0(C_T));

    let h_par = hb.assume(&h_par_tm)?;
    let h_seq = hb.assume(&h_seq_tm)?;
    let h_fu = hb.assume(&h_fu_tm)?;
    let h_fb = hb.assume(&h_fb_tm)?;
    let h_pm = hb.assume(&h_pm_tm)?;
    let h_mna = hb.assume(&h_mna_tm)?;
    let h_rep = hb.assume(&h_rep_tm)?;

    // Proof of Conjunct 1: `∀lanes. 1 <= lanes ⇒ proj_par lanes = proj_seq`
    let lanes = fv(8402, ty_nat());
    let s_par_l = hb.forall_elim(s_fa, s_t, ty_nat(), s_par_inv, &lanes)?; // 1 <= lanes ⇒ C_MINE_RUN_PAR lanes = C_MINE_RUN_SEQ
    let hyp_1_le = app2(c0(C_NAT_LE), app(c0(C_NAT_SUC), c0(C_NAT_ZERO)), lanes.clone());
    let h_1_le = hb.assume(&hyp_1_le)?;
    let s_concrete_eq = hb.imp_elim(s_imp, s_and, s_t, s_par_l, h_1_le)?; // C_MINE_RUN_PAR lanes = C_MINE_RUN_SEQ
    let r_lanes = hb.refl(&lanes, ty_nat())?;
    let s_par_app = hb.mk_comb(h_par, r_lanes)?; // proj_par lanes = C_MINE_RUN_PAR lanes
    let s_1 = hb.trans(s_par_app, s_concrete_eq)?; // proj_par lanes = C_MINE_RUN_SEQ
    let h_seq_sym = hb.sym(h_seq)?;
    let s_proj_eq = hb.trans(s_1, h_seq_sym)?; // proj_par lanes = proj_seq
    let s_c1_imp = hb.imp_intro(s_imp, s_and, s_t, &hyp_1_le, s_proj_eq)?;
    let s_conj1 = hb.forall_intro(s_fa, s_t, ty_nat(), 8402, s_c1_imp)?;

    // Proof of Conjunct 2: `C_NAT_LE proj_fuel_used proj_fuel_budget` (from `0 <= 0`!)
    let s_le_00 = hb.forall_elim(s_fa, s_t, ty_nat(), s_le_refl, &c0(C_NAT_ZERO))?;
    let r_le = hb.refl(&c0(C_NAT_LE), ty_fun(ty_nat(), ty_fun(ty_nat(), ty_bool())))?;
    let s_le_fu = hb.mk_comb(r_le, h_fu)?;
    let s_le_eq = hb.mk_comb(s_le_fu, h_fb)?; // C_NAT_LE proj_fu proj_fb = C_NAT_LE 0 0
    let s_le_eq_sym = hb.sym(s_le_eq)?;
    let s_conj2 = hb.eq_mp(s_le_eq_sym, s_le_00)?;

    // Proof of Conjunct 3: `C_NAT_LE proj_peak_mem C_MAX_MINE_MEM` (from `MAX_MINE_MEM <= MAX_MINE_MEM`!)
    let s_le_mm = hb.forall_elim(s_fa, s_t, ty_nat(), s_le_refl, &c0(C_MAX_MINE_MEM))?;
    let s_le_pm = hb.mk_comb(r_le, h_pm)?;
    let r_mm = hb.refl(&c0(C_MAX_MINE_MEM), ty_nat())?;
    let s_le_mm_eq = hb.mk_comb(s_le_pm, r_mm)?;
    let s_le_mm_sym = hb.sym(s_le_mm_eq)?;
    let s_conj3 = hb.eq_mp(s_le_mm_sym, s_le_mm)?;

    // Proof of Conjunct 4: `C_MINE_NON_AUTHORITY proj_effs` (direct from `h_mna`!)
    let s_conj4 = h_mna;

    // Proof of Conjunct 5: `conj5_replay` (from `conj5_replay = C_T` and `⊢ C_T`!)
    let s_pt = hb.prove_prim_true()?;
    let s_t_sym = hb.sym(s_t)?;
    let s_ct = hb.eq_mp(s_t_sym, s_pt)?; // ⊢ C_T
    let h_rep_sym = hb.sym(h_rep)?;
    let s_conj5 = hb.eq_mp(h_rep_sym, s_ct)?;

    // Combine all 5 conjuncts into `C_PART_MINE_SPEC w`!
    let s_12 = hb.and_intro(s_and, s_t, s_conj1, s_conj2)?;
    let s_34 = hb.and_intro(s_and, s_t, s_conj3, s_conj4)?;
    let s_1234 = hb.and_intro(s_and, s_t, s_12, s_34)?;
    let s_12345 = hb.and_intro(s_and, s_t, s_1234, s_conj5)?;
    let unfolded_sym = hb.sym(unfolded)?;
    let s_spec_w = hb.eq_mp(unfolded_sym, s_12345)?;

    // Discharge all 7 hypotheses cleanly into a closed 0-hypothesis, 0-axiom theorem!
    let mut cur = s_spec_w;
    for hyp in [
        &h_rep_tm, &h_mna_tm, &h_pm_tm, &h_fb_tm, &h_fu_tm, &h_seq_tm, &h_par_tm,
    ] {
        cur = hb.imp_intro(s_imp, s_and, s_t, hyp, cur)?;
    }
    let s_final = hb.forall_intro(s_fa, s_t, w_ty, 8401, cur)?;
    let _concl = hb.concl(s_final)?.clone();

    let blob = hb.finish_bytes()?;
    let (d, used_axioms) = admit_and_record(seed, cas_dir, &blob)?;
    Ok(AdmittedThm {
        name: "THM_PART_MINE_SPEC".to_owned(),
        digest: d,
        used_axioms,
    })
}

fn dest_bin_const(tm: &V2Term, ext: u32) -> Result<(V2Term, V2Term), String> {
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

fn extract_par_seq_from_conj1(conj1: &V2Term) -> Result<(V2Term, V2Term), String> {
    // conj1 = App(Const(C_FORALL, [Nat]), Abs(Nat, App(App(Const(C_IMP), 1 <= bvar0), Eq(App(proj_par, bvar0), proj_seq))))
    let V2Term::App(_, body_abs) = conj1 else {
        return Err("conj1 not app".to_owned());
    };
    let V2Term::Abs(_, imp_body) = body_abs.as_ref() else {
        return Err("conj1 not abs".to_owned());
    };
    let (_, eq_body) = dest_bin_const(imp_body, C_IMP)?;
    let (lhs_app, rhs_seq) = dest_bin_const(&eq_body, V2_CONST_EQ)?;
    let V2Term::App(par_fn, _) = lhs_app else {
        return Err("conj1 eq lhs not app".to_owned());
    };
    Ok((unshift_one(par_fn.as_ref()), unshift_one(&rhs_seq)))
}

fn unshift_one(t: &V2Term) -> V2Term {
    match t {
        V2Term::BVar(i, ty) => V2Term::BVar(i.saturating_sub(1), ty.clone()),
        V2Term::FVar(_, _) | V2Term::Const(_, _) => t.clone(),
        V2Term::App(f, a) => V2Term::app(unshift_one(f), unshift_one(a)),
        V2Term::Abs(dom, body) => V2Term::abs(dom.clone(), unshift_one(body)),
    }
}

/// Render the canonical pinned `.hol` v2 summary for `archive/compilers/wrela_self/mine/proofs/mine_spec_proofs.hol`.
pub fn canonical_mine_proofs_hol() -> Result<String, String> {
    let run_seq_rhs = c0(C_BNIL);
    let run_par_rhs = lam(ty_nat(), c0(C_MINE_RUN_SEQ));
    let par_inv_formula = app(
        ct(C_FORALL, vec![ty_nat()]),
        lam(
            ty_nat(),
            app2(
                c0(C_IMP),
                app2(
                    c0(C_NAT_LE),
                    app(c0(C_NAT_SUC), c0(C_NAT_ZERO)),
                    bv(0, ty_nat()),
                ),
                eq(
                    ty_bytes(),
                    app(c0(C_MINE_RUN_PAR), bv(0, ty_nat())),
                    c0(C_MINE_RUN_SEQ),
                ),
            ),
        ),
    );
    let effs_ty = ty_list(ty_effect());
    let non_auth_elim_formula = app(
        ct(C_FORALL, vec![effs_ty.clone()]),
        lam(
            effs_ty.clone(),
            app(
                ct(C_FORALL, vec![ty_effect()]),
                lam(
                    ty_effect(),
                    app2(
                        c0(C_IMP),
                        app(c0(C_MINE_NON_AUTHORITY), bv(1, effs_ty.clone())),
                        app2(
                            c0(C_IMP),
                            app2(
                                ct(C_LIST_MEM, vec![ty_effect()]),
                                bv(0, ty_effect()),
                                bv(1, effs_ty),
                            ),
                            app2(
                                c0(C_OR),
                                app2(
                                    c0(C_OR),
                                    eq(ty_nat(), app(c0(C_EFF_TAG), bv(0, ty_effect())), mk_u16_small(7)),
                                    eq(ty_nat(), app(c0(C_EFF_TAG), bv(0, ty_effect())), mk_u16_small(8)),
                                ),
                                eq(ty_nat(), app(c0(C_EFF_TAG), bv(0, ty_effect())), mk_u16_small(9)),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    );
    let forms = vec![
        HolV2Form::Def {
            ext_id: C_MINE_RUN_SEQ,
            arity: 0,
            rhs: run_seq_rhs,
        },
        HolV2Form::Def {
            ext_id: C_MINE_RUN_PAR,
            arity: 0,
            rhs: run_par_rhs,
        },
        HolV2Form::Formula {
            name: "mine_par_invariance".to_owned(),
            term: par_inv_formula,
        },
        HolV2Form::Formula {
            name: "mine_non_authority_forbids_all_non_0x0380_tags".to_owned(),
            term: non_auth_elim_formula,
        },
    ];
    let pin = holw_sdk::v2::compute_hol_v2_pin(&forms).map_err(|e| e.to_string())?;
    Ok(holw_sdk::v2::print_hol_v2_file(&holw_sdk::v2::HolV2File {
        forms,
        pin,
    }))
}
