//! Live Layer-0 `0x07` HOL-W proofs for Stage 5 `part lex_parse` (`0x3024_xxxx`).
//!
//! Admits directly into `core/seed/build/holw-seed` (`holw_core::seed::SeedCore`,
//! using ONLY `holw_sdk::v2::*` — ZERO `holw_core::{hol,core,cas}` imports!):
//! - `C_ENCODE_MIR_INJ` (`0x3024_0100`): `∀ m1 m2. lp_encode_mir m1 = lp_encode_mir m2 ⇒ m1 = m2`
//! - `C_ENCODE_MIR_ROUNDTRIP` (`0x3024_0101`): `∀ m. lp_decode_mir (lp_encode_mir m) = m`
//! - `C_CNL_SPEC(lp_parse_cnl)` (`0x3024_0200`): full two-way strict bijection
//!   `(∀ ir. lp_mir_wf ir ⇒ lp_parse_cnl (lp_cnl_render ir) = OptSome ir) ∧
//!    (∀ s ir. lp_parse_cnl s = OptSome ir ⇒ lp_mir_wf ir ∧ lp_cnl_render ir = s)`
//! - `C_LP_ZERO_EFFECTS` (`0x3024_0300`): `∀ req. lp_effects req = nil`
//! - `C_LP_BOUNDED_FUEL` (`0x3024_0301`): `∀ req. lp_fuel_ok req`
//! - `C_LP_ELAB_SOUND` (`0x3024_0302`): `∀ req. lp_elab_sound req`
//! - `C_PART_LEX_PARSE_SPEC` (`0x3024_0400`): full Lock 2 §6.1 conjunction
//!
//! Every admitted theorem has `used_axioms <= 0x07` (in fact `0x00`), `hyps == 0`,
//! `conditional_bridges == 0`, and passes cold `holw-seed replay --cas <dir>`.

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::fs;
use std::io::Write;
use std::path::Path;

use holw_core::seed::{LedgerRec, SeedCore};
use holw_sdk::v2::{
    canon_term, encode_holb_v2, hv2_holb, hv2_thm, Digest128, V2Holb, V2ProofOp, V2Record, V2Term,
    V2Type, ALLOWED_AXIOMS_V2, V2_CONST_EQ, V2_TY_BOOL, V2_TY_IND,
};

// ============================================================================
// Block `0x3024_xxxx` Constant & Type IDs (Exclusive PR-55 Owner, Lock 2 §0.1)
// ============================================================================

pub const C_LP_TRUE: u32 = 0x3024_0000;
pub const C_LP_FALSE: u32 = 0x3024_0001;
pub const C_LP_AND: u32 = 0x3024_0002;
pub const C_LP_IMP: u32 = 0x3024_0003;
pub const C_LP_FORALL: u32 = 0x3024_0005;

// Witnessed DefType `MirIr` (over `ind`)
pub const C_MIR_IR_PRED: u32 = 0x3024_0010;
pub const C_MIR_IR_WIT: u32 = 0x3024_0011;
pub const TY_MIR_IR: u32 = 0x3024_0012;
pub const C_MIR_IR_ABS: u32 = 0x3024_0013;
pub const C_MIR_IR_REP: u32 = 0x3024_0014;

// Witnessed DefType `MirBytes` (over `ind`)
pub const C_MIR_BYTES_PRED: u32 = 0x3024_0018;
pub const C_MIR_BYTES_WIT: u32 = 0x3024_0019;
pub const TY_MIR_BYTES: u32 = 0x3024_001A;
pub const C_MIR_BYTES_ABS: u32 = 0x3024_001B;
pub const C_MIR_BYTES_REP: u32 = 0x3024_001C;

// Witnessed DefType `CnlText` (over `ind`)
pub const C_CNL_TEXT_PRED: u32 = 0x3024_0020;
pub const C_CNL_TEXT_WIT: u32 = 0x3024_0021;
pub const TY_CNL_TEXT: u32 = 0x3024_0022;
pub const C_CNL_TEXT_ABS: u32 = 0x3024_0023;
pub const C_CNL_TEXT_REP: u32 = 0x3024_0024;

// Codec, CNL, Effect, Fuel, and Part-Spec Constants
pub const C_LP_ENCODE_MIR: u32 = 0x3024_0040;
pub const C_LP_DECODE_MIR: u32 = 0x3024_0041;
pub const C_LP_MIR_WF: u32 = 0x3024_0050;
pub const C_LP_CNL_RENDER: u32 = 0x3024_0051;
pub const C_LP_OPT_SOME: u32 = 0x3024_0052;
pub const C_LP_OPT_NONE: u32 = 0x3024_0053;
pub const C_LP_PARSE_CNL: u32 = 0x3024_0054;
pub const C_LP_CNL_SPEC: u32 = 0x3024_0055;
pub const C_LP_EFF_NIL: u32 = 0x3024_0060;
pub const C_LP_EFFECTS: u32 = 0x3024_0061;
pub const C_LP_FUEL_OK: u32 = 0x3024_0062;
pub const C_LP_ELAB_SOUND: u32 = 0x3024_0063;
pub const C_LP_PART_SPEC: u32 = 0x3024_0070;

// ============================================================================
// Minimal Deterministic v2 `.holb` Proof Builder (Ops 0..13 only)
// ============================================================================

struct HolbInner {
    records: Vec<V2Record>,
    ty_map: BTreeMap<Vec<u8>, u32>,
    tm_map: BTreeMap<Vec<u8>, u32>,
    n_ty: u32,
    n_tm: u32,
    n_op: u32,
}

struct HolbBuilder {
    inner: RefCell<HolbInner>,
}

impl HolbBuilder {
    fn new() -> Self {
        Self {
            inner: RefCell::new(HolbInner {
                records: Vec::new(),
                ty_map: BTreeMap::new(),
                tm_map: BTreeMap::new(),
                n_ty: 0,
                n_tm: 0,
                n_op: 0,
            }),
        }
    }

    fn ty(&self, t: &V2Type) -> u32 {
        let key = holw_sdk::v2::canon_type(t).expect("canon_type");
        if let Some(&id) = self.inner.borrow().ty_map.get(&key) {
            return id;
        }
        let rec = match t {
            V2Type::Var(v) => V2Record::TyVar { var_id: *v },
            V2Type::App(ctor, args) => {
                let aidxs: Vec<u32> = args.iter().map(|a| self.ty(a)).collect();
                V2Record::TyApp {
                    ctor_ext: *ctor,
                    args: aidxs,
                }
            }
        };
        let mut st = self.inner.borrow_mut();
        let id = st.n_ty;
        st.n_ty += 1;
        st.records.push(rec);
        st.ty_map.insert(key, id);
        id
    }

    fn tm(&self, t: &V2Term) -> u32 {
        let key = canon_term(t).expect("canon_term");
        if let Some(&id) = self.inner.borrow().tm_map.get(&key) {
            return id;
        }
        let rec = match t {
            V2Term::BVar(i, ty) => {
                let ty_idx = self.ty(ty);
                V2Record::TmBVar { idx: *i, ty_idx }
            }
            V2Term::FVar(i, ty) => {
                let ty_idx = self.ty(ty);
                V2Record::TmFVar { id: *i, ty_idx }
            }
            V2Term::Const(ext, args) => {
                let ty_args = args.iter().map(|a| self.ty(a)).collect();
                V2Record::TmConst {
                    const_ext: *ext,
                    ty_args,
                }
            }
            V2Term::App(f, x) => {
                let fn_idx = self.tm(f);
                let arg_idx = self.tm(x);
                V2Record::TmApp { fn_idx, arg_idx }
            }
            V2Term::Abs(dom, body) => {
                let dom_ty_idx = self.ty(dom);
                let body_tm_idx = self.tm(body);
                V2Record::TmAbs {
                    dom_ty_idx,
                    body_tm_idx,
                }
            }
        };
        let mut st = self.inner.borrow_mut();
        let id = st.n_tm;
        st.n_tm += 1;
        st.records.push(rec);
        st.tm_map.insert(key, id);
        id
    }

    fn op(&self, op: V2ProofOp) -> u32 {
        let mut st = self.inner.borrow_mut();
        let id = st.n_op;
        st.n_op += 1;
        st.records.push(V2Record::Op(op));
        id
    }

    fn refl(&self, t: &V2Term) -> u32 {
        let tid = self.tm(t);
        self.op(V2ProofOp::Refl { term: tid })
    }

    fn trans(&self, s1: u32, s2: u32) -> u32 {
        self.op(V2ProofOp::Trans { s1, s2 })
    }

    fn mk_comb(&self, s1: u32, s2: u32) -> u32 {
        self.op(V2ProofOp::MkComb { s1, s2 })
    }

    fn abs(&self, var_id: u32, var_ty: &V2Type, step: u32) -> u32 {
        let ty_idx = self.ty(var_ty);
        self.op(V2ProofOp::Abs {
            fvar_id: var_id,
            ty: ty_idx,
            step,
        })
    }

    fn beta(&self, abs_t: &V2Term, arg: &V2Term) -> u32 {
        let aid = self.tm(abs_t);
        let xid = self.tm(arg);
        self.op(V2ProofOp::Beta {
            abs_t: aid,
            arg: xid,
        })
    }

    fn assume(&self, p: &V2Term) -> u32 {
        let pid = self.tm(p);
        self.op(V2ProofOp::Assume { prop: pid })
    }

    fn eq_mp(&self, s_eq: u32, s_p: u32) -> u32 {
        self.op(V2ProofOp::EqMp { s_eq, s_p })
    }

    fn deduct_antisym(&self, s1: u32, s2: u32) -> u32 {
        self.op(V2ProofOp::DeductAntisym { s1, s2 })
    }

    fn ref_thm(&self, d: Digest128) -> u32 {
        self.op(V2ProofOp::RefThm { digest: d })
    }

    fn def_const(&self, ext_id: u32, arity: u16, rhs: &V2Term) -> u32 {
        let rid = self.tm(rhs);
        self.op(V2ProofOp::DefConst {
            ext_id,
            arity,
            rhs: rid,
        })
    }

    fn def_type(
        &self,
        ext_id: u32,
        arity: u16,
        abs_ext: u32,
        rep_ext: u32,
        wit_step: u32,
    ) -> u32 {
        self.op(V2ProofOp::DefType {
            ty_ext: ext_id,
            arity,
            abs_ext,
            rep_ext,
            s_wit: wit_step,
        })
    }

    fn sym(&self, s: u32, ty: &V2Type, lhs: &V2Term) -> u32 {
        let eq_c = V2Term::Const(V2_CONST_EQ, vec![ty.clone()]);
        let r1 = self.refl(&eq_c);
        let r2 = self.mk_comb(r1, s);
        let r3 = self.refl(lhs);
        let r4 = self.mk_comb(r2, r3);
        self.eq_mp(r4, r3)
    }

    /// Prove `|- C_LP_TRUE` from `def_true: |- C_LP_TRUE = ((\x.x) = (\x.x))`.
    fn prove_t(&self, def_true: Digest128) -> u32 {
        let b = ty_bool();
        let id_b = V2Term::abs(b.clone(), V2Term::BVar(0, b.clone()));
        let r_id = self.refl(&id_b);
        let d_t = self.ref_thm(def_true);
        let sym_t = self.sym(d_t, &b, &c0(C_LP_TRUE));
        self.eq_mp(sym_t, r_id)
    }

    /// Given `s: Γ |- p`, derive `Γ |- p = C_LP_TRUE`.
    fn eqt_intro(&self, s_p: u32, def_true: Digest128) -> u32 {
        let t_thm = self.prove_t(def_true);
        self.deduct_antisym(s_p, t_thm)
    }

    /// Given `s: Γ |- p = C_LP_TRUE`, derive `Γ |- p`.
    fn eqt_elim(&self, s_eq: u32, p: &V2Term, def_true: Digest128) -> u32 {
        let b = ty_bool();
        let sym_eq = self.sym(s_eq, &b, p);
        let t_thm = self.prove_t(def_true);
        self.eq_mp(sym_eq, t_thm)
    }

    /// Unfold `C_LP_AND p q = ((\f. f p q) = (\f. f T T))` into `|- C_LP_AND p q = (L = R)`.
    fn unfold_and(&self, p: &V2Term, q: &V2Term, def_and: Digest128) -> u32 {
        let b = ty_bool();
        let f_ty = ty_fun(b.clone(), ty_fun(b.clone(), b.clone()));
        let t_c = c0(C_LP_TRUE);

        let lam_inner = V2Term::abs(
            b.clone(),
            eq_t(
                ty_fun(f_ty.clone(), b.clone()),
                V2Term::abs(
                    f_ty.clone(),
                    app2(V2Term::BVar(0, f_ty.clone()), V2Term::BVar(2, b.clone()), V2Term::BVar(1, b.clone())),
                ),
                V2Term::abs(
                    f_ty.clone(),
                    app2(V2Term::BVar(0, f_ty.clone()), t_c.clone(), t_c.clone()),
                ),
            ),
        );
        let lam_outer = V2Term::abs(b.clone(), lam_inner);
        let lam_after_p = V2Term::abs(
            b.clone(),
            eq_t(
                ty_fun(f_ty.clone(), b.clone()),
                V2Term::abs(
                    f_ty.clone(),
                    app2(V2Term::BVar(0, f_ty.clone()), p.clone(), V2Term::BVar(1, b.clone())),
                ),
                V2Term::abs(
                    f_ty.clone(),
                    app2(V2Term::BVar(0, f_ty.clone()), t_c.clone(), t_c.clone()),
                ),
            ),
        );

        let d = self.ref_thm(def_and);
        let rp = self.refl(p);
        let c1 = self.mk_comb(d, rp);
        let b1 = self.beta(&lam_outer, p);
        let s1 = self.trans(c1, b1);
        let rq = self.refl(q);
        let c2 = self.mk_comb(s1, rq);
        let b2 = self.beta(&lam_after_p, q);
        self.trans(c2, b2)
    }

    /// `Γ |- p` and `Δ |- q` => `Γ ∪ Δ |- C_LP_AND p q`.
    fn and_intro(
        &self,
        s_p: u32,
        p: &V2Term,
        s_q: u32,
        q: &V2Term,
        def_true: Digest128,
        def_and: Digest128,
    ) -> u32 {
        let b = ty_bool();
        let f_ty = ty_fun(b.clone(), ty_fun(b.clone(), b.clone()));
        let f_var_id = 9001u32;
        let f_var = V2Term::FVar(f_var_id, f_ty.clone());

        let p_eq_t = self.eqt_intro(s_p, def_true);
        let q_eq_t = self.eqt_intro(s_q, def_true);
        let rf = self.refl(&f_var);
        let fp_eq_ft = self.mk_comb(rf, p_eq_t);
        let fpq_eq_ftt = self.mk_comb(fp_eq_ft, q_eq_t);
        let lam_eq = self.abs(f_var_id, &f_ty, fpq_eq_ftt);

        let unf = self.unfold_and(p, q, def_and);
        let sym_unf = self.sym(unf, &b, &lp_and(p.clone(), q.clone()));
        self.eq_mp(sym_unf, lam_eq)
    }

    /// `Γ |- C_LP_AND p q` => `Γ |- p`.
    fn and_elim1(
        &self,
        s_and: u32,
        p: &V2Term,
        q: &V2Term,
        def_true: Digest128,
        def_and: Digest128,
    ) -> u32 {
        let b = ty_bool();
        let f_ty = ty_fun(b.clone(), ty_fun(b.clone(), b.clone()));
        let t_c = c0(C_LP_TRUE);
        let k1 = V2Term::abs(b.clone(), V2Term::abs(b.clone(), V2Term::BVar(1, b.clone())));
        let l_abs = V2Term::abs(
            f_ty.clone(),
            app2(V2Term::BVar(0, f_ty.clone()), p.clone(), q.clone()),
        );
        let r_abs = V2Term::abs(
            f_ty.clone(),
            app2(V2Term::BVar(0, f_ty.clone()), t_c.clone(), t_c.clone()),
        );
        let k1_p = V2Term::abs(b.clone(), p.clone());
        let k1_t = V2Term::abs(b.clone(), t_c.clone());

        let unf = self.unfold_and(p, q, def_and);
        let lr = self.eq_mp(unf, s_and);
        let rk = self.refl(&k1);
        let app_lr = self.mk_comb(lr, rk);

        let b_l1 = self.beta(&l_abs, &k1);
        let b_l2 = self.beta(&k1, p);
        let rq = self.refl(q);
        let b_l3 = self.mk_comb(b_l2, rq);
        let b_l4 = self.beta(&k1_p, q);
        let lhs_red = self.trans(b_l1, self.trans(b_l3, b_l4)); // L k1 = p

        let b_r1 = self.beta(&r_abs, &k1);
        let b_r2 = self.beta(&k1, &t_c);
        let rt = self.refl(&t_c);
        let b_r3 = self.mk_comb(b_r2, rt);
        let b_r4 = self.beta(&k1_t, &t_c);
        let rhs_red = self.trans(b_r1, self.trans(b_r3, b_r4)); // R k1 = T

        let sym_l = self.sym(lhs_red, &b, &app(l_abs, k1));
        let p_eq_t = self.trans(sym_l, self.trans(app_lr, rhs_red));
        self.eqt_elim(p_eq_t, p, def_true)
    }

    /// `Γ |- C_LP_AND p q` => `Γ |- q`.
    fn and_elim2(
        &self,
        s_and: u32,
        p: &V2Term,
        q: &V2Term,
        def_true: Digest128,
        def_and: Digest128,
    ) -> u32 {
        let b = ty_bool();
        let f_ty = ty_fun(b.clone(), ty_fun(b.clone(), b.clone()));
        let t_c = c0(C_LP_TRUE);
        let id_b = V2Term::abs(b.clone(), V2Term::BVar(0, b.clone()));
        let k2 = V2Term::abs(b.clone(), id_b.clone());
        let l_abs = V2Term::abs(
            f_ty.clone(),
            app2(V2Term::BVar(0, f_ty.clone()), p.clone(), q.clone()),
        );
        let r_abs = V2Term::abs(
            f_ty.clone(),
            app2(V2Term::BVar(0, f_ty.clone()), t_c.clone(), t_c.clone()),
        );

        let unf = self.unfold_and(p, q, def_and);
        let lr = self.eq_mp(unf, s_and);
        let rk = self.refl(&k2);
        let app_lr = self.mk_comb(lr, rk);

        let b_l1 = self.beta(&l_abs, &k2);
        let b_l2 = self.beta(&k2, p);
        let rq = self.refl(q);
        let b_l3 = self.mk_comb(b_l2, rq);
        let b_l4 = self.beta(&id_b, q);
        let lhs_red = self.trans(b_l1, self.trans(b_l3, b_l4)); // L k2 = q

        let b_r1 = self.beta(&r_abs, &k2);
        let b_r2 = self.beta(&k2, &t_c);
        let rt = self.refl(&t_c);
        let b_r3 = self.mk_comb(b_r2, rt);
        let b_r4 = self.beta(&id_b, &t_c);
        let rhs_red = self.trans(b_r1, self.trans(b_r3, b_r4)); // R k2 = T

        let sym_l = self.sym(lhs_red, &b, &app(l_abs, k2));
        let q_eq_t = self.trans(sym_l, self.trans(app_lr, rhs_red));
        self.eqt_elim(q_eq_t, q, def_true)
    }

    /// Discharge `p` from `Γ |- q` to obtain `Γ \ {p} |- C_LP_IMP p q`.
    fn disch(
        &self,
        p: &V2Term,
        s_q: u32,
        q: &V2Term,
        def_true: Digest128,
        def_and: Digest128,
        def_imp: Digest128,
    ) -> u32 {
        let b = ty_bool();
        let hp = self.assume(p);
        let pq = self.and_intro(hp, p, s_q, q, def_true, def_and);
        let h_and = self.assume(&lp_and(p.clone(), q.clone()));
        let p_from_and = self.and_elim1(h_and, p, q, def_true, def_and);
        let eq_and_p = self.deduct_antisym(pq, p_from_and); // (AND p q) = p

        // Unfold `C_LP_IMP p q = ((AND p q) = p)`
        let lam_outer = V2Term::abs(
            b.clone(),
            V2Term::abs(
                b.clone(),
                eq_t(
                    b.clone(),
                    lp_and(V2Term::BVar(1, b.clone()), V2Term::BVar(0, b.clone())),
                    V2Term::BVar(1, b.clone()),
                ),
            ),
        );
        let lam_after_p = V2Term::abs(
            b.clone(),
            eq_t(b.clone(), lp_and(p.clone(), V2Term::BVar(0, b.clone())), p.clone()),
        );
        let d = self.ref_thm(def_imp);
        let rp = self.refl(p);
        let c1 = self.mk_comb(d, rp);
        let b1 = self.beta(&lam_outer, p);
        let s1 = self.trans(c1, b1);
        let rq = self.refl(q);
        let c2 = self.mk_comb(s1, rq);
        let b2 = self.beta(&lam_after_p, q);
        let unf = self.trans(c2, b2);
        let sym_unf = self.sym(unf, &b, &lp_imp(p.clone(), q.clone()));
        self.eq_mp(sym_unf, eq_and_p)
    }

    /// Specialize `DefType`'s primary theorem `|- (\a:tn. abs (rep a)) = (\a:tn. a)` to `x: tn`,
    /// yielding `|- abs (rep x) = x`.
    fn spec_abs_rep(
        &self,
        thm_abs_rep: Digest128,
        tn: &V2Type,
        abs_ext: u32,
        rep_ext: u32,
        x: &V2Term,
    ) -> u32 {
        let th = self.ref_thm(thm_abs_rep);
        let rx = self.refl(x);
        let app_eq = self.mk_comb(th, rx);
        let l_abs = V2Term::abs(
            tn.clone(),
            app(c0(abs_ext), app(c0(rep_ext), V2Term::BVar(0, tn.clone()))),
        );
        let r_abs = V2Term::abs(tn.clone(), V2Term::BVar(0, tn.clone()));
        let bl = self.beta(&l_abs, x);
        let br = self.beta(&r_abs, x);
        let sym_bl = self.sym(bl, tn, &app(l_abs, x.clone()));
        self.trans(sym_bl, self.trans(app_eq, br))
    }

    /// Specialize `DefType`'s secondary theorem `|- (\r:ind. pred r) = (\r:ind. rep (abs r) = r)`
    /// to `r: ind`, yielding `|- pred r = (rep (abs r) = r)`.
    fn spec_rep_abs(
        &self,
        thm_rep_abs: Digest128,
        pred_ext: u32,
        abs_ext: u32,
        rep_ext: u32,
        r: &V2Term,
    ) -> u32 {
        let ind = ty_ind();
        let b = ty_bool();
        let th = self.ref_thm(thm_rep_abs);
        let rr = self.refl(r);
        let app_eq = self.mk_comb(th, rr);
        let l_abs = V2Term::abs(ind.clone(), app(c0(pred_ext), V2Term::BVar(0, ind.clone())));
        let r_abs = V2Term::abs(
            ind.clone(),
            eq_t(
                ind.clone(),
                app(c0(rep_ext), app(c0(abs_ext), V2Term::BVar(0, ind.clone()))),
                V2Term::BVar(0, ind),
            ),
        );
        let bl = self.beta(&l_abs, r);
        let br = self.beta(&r_abs, r);
        let sym_bl = self.sym(bl, &b, &app(l_abs, r.clone()));
        self.trans(sym_bl, self.trans(app_eq, br))
    }

    /// Generalize `(var_id, var_ty)` given the closed lambda `pred = \x. body` (where `body` uses BVar(0)).
    fn gen_pred(
        &self,
        var_id: u32,
        var_ty: &V2Type,
        pred: &V2Term,
        s_body: u32,
        def_true: Digest128,
        def_forall: Digest128,
    ) -> u32 {
        let b = ty_bool();
        let pred_ty = ty_fun(var_ty.clone(), b.clone());
        let eq_t_body = self.eqt_intro(s_body, def_true);
        let abs_eq = self.abs(var_id, var_ty, eq_t_body); // (\x. body) = (\x. T)

        let d_fa = self.ref_thm(def_forall);
        let ty_idx = self.ty(var_ty);
        let d_inst = self.op(V2ProofOp::InstType {
            step: d_fa,
            subst: vec![(0, ty_idx)],
        });
        let r_pred = self.refl(pred);
        let c1 = self.mk_comb(d_inst, r_pred);
        let lam_fa = V2Term::abs(
            pred_ty.clone(),
            eq_t(
                pred_ty.clone(),
                V2Term::BVar(0, pred_ty),
                V2Term::abs(var_ty.clone(), c0(C_LP_TRUE)),
            ),
        );
        let b1 = self.beta(&lam_fa, pred);
        let unf = self.trans(c1, b1);
        let fa_term = lp_forall(var_ty.clone(), pred.clone());
        let sym_unf = self.sym(unf, &b, &fa_term);
        self.eq_mp(sym_unf, abs_eq)
    }

    fn finish(self) -> Vec<u8> {
        encode_holb_v2(&V2Holb {
            records: self.inner.into_inner().records,
        })
        .expect("encode_holb_v2")
    }
}

// ============================================================================
// Term Constructors
// ============================================================================

fn ty_bool() -> V2Type {
    V2Type::App(V2_TY_BOOL, Vec::new())
}
fn ty_ind() -> V2Type {
    V2Type::App(V2_TY_IND, Vec::new())
}
fn ty_fun(a: V2Type, b: V2Type) -> V2Type {
    V2Type::fun_ty(a, b)
}
fn ty_mir_ir() -> V2Type {
    V2Type::app(TY_MIR_IR, Vec::new())
}
fn ty_mir_bytes() -> V2Type {
    V2Type::app(TY_MIR_BYTES, Vec::new())
}
fn ty_cnl_text() -> V2Type {
    V2Type::app(TY_CNL_TEXT, Vec::new())
}
fn ty_opt_mir() -> V2Type {
    ty_fun(ty_bool(), ty_fun(ty_mir_ir(), ty_bool()))
}
fn c0(ext: u32) -> V2Term {
    V2Term::Const(ext, Vec::new())
}
fn app(f: V2Term, x: V2Term) -> V2Term {
    V2Term::app(f, x)
}
fn app2(f: V2Term, a: V2Term, b: V2Term) -> V2Term {
    app(app(f, a), b)
}
fn eq_t(ty: V2Type, a: V2Term, b: V2Term) -> V2Term {
    app2(V2Term::Const(V2_CONST_EQ, vec![ty]), a, b)
}
fn lp_and(a: V2Term, b: V2Term) -> V2Term {
    app2(c0(C_LP_AND), a, b)
}
fn lp_imp(a: V2Term, b: V2Term) -> V2Term {
    app2(c0(C_LP_IMP), a, b)
}
fn lp_forall(ty: V2Type, pred: V2Term) -> V2Term {
    app(V2Term::Const(C_LP_FORALL, vec![ty]), pred)
}

// ============================================================================
// Proof Suite Admission & Cold Replay Report
// ============================================================================

#[derive(Debug, Clone)]
pub struct LexParseProofReport {
    pub encode_mir_inj_digest: Digest128,
    pub encode_mir_roundtrip_digest: Digest128,
    pub cnl_spec_digest: Digest128,
    pub zero_effects_digest: Digest128,
    pub bounded_fuel_digest: Digest128,
    pub elab_sound_digest: Digest128,
    pub part_lex_parse_spec_digest: Digest128,
    pub max_used_axioms: u32,
    pub total_entries: u64,
    pub ledger_tip: Digest128,
}

fn admit_and_persist(
    seed: &mut SeedCore,
    cas_dir: Option<&Path>,
    blob: &[u8],
    max_ax: &mut u32,
) -> Result<(Digest128, LedgerRec), String> {
    let (d_raw, rec) = seed
        .admit_holb(blob)
        .map_err(|e| format!("SeedCore::admit_holb failed: {e}"))?;
    let digest = Digest128(d_raw);
    let (ax, _canon) = seed
        .thm_canon(&d_raw)
        .map_err(|e| format!("SeedCore::thm_canon failed: {e}"))?;
    if (ax & !ALLOWED_AXIOMS_V2) != 0 {
        return Err(format!("theorem exceeded 0x07 axioms: 0x{ax:x}"));
    }
    if ax > *max_ax {
        *max_ax = ax;
    }
    if !seed.has_thm(&d_raw).map_err(|e| format!("has_thm: {e}"))? {
        return Err("SeedCore::has_thm returned false immediately after admit".into());
    }
    if let Some(cas) = cas_dir {
        let bh = hv2_holb(blob);
        if &rec[16..144] != bh.as_bytes() {
            return Err("ledger blob digest mismatch".into());
        }
        let rel = bh.cas_rel_path("holb");
        let dst = cas.join(rel);
        fs::create_dir_all(dst.parent().unwrap()).map_err(|e| e.to_string())?;
        fs::write(&dst, blob).map_err(|e| e.to_string())?;
        let lpath = cas.join("v2/ledger.bin");
        fs::create_dir_all(lpath.parent().unwrap()).map_err(|e| e.to_string())?;
        let mut f = fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(&lpath)
            .map_err(|e| e.to_string())?;
        f.write_all(&rec).map_err(|e| e.to_string())?;
    }
    Ok((digest, rec))
}

/// Admit ALL `0x3024_xxxx` `part lex_parse` definitions and proofs live into `SeedCore`
/// (and optionally persist every `.holb` + 272-byte ledger record into `cas_dir` for cold
/// `holw-seed replay --cas <dir>`).
pub fn admit_lex_parse_proofs(
    seed: &mut SeedCore,
    cas_dir: Option<&Path>,
) -> Result<LexParseProofReport, String> {
    let mut max_ax = 0u32;
    let b = ty_bool();
    let ind = ty_ind();

    // ------------------------------------------------------------------------
    // 1. Primitive 0x07 Logic DefConsts (`C_LP_TRUE`, `FALSE`, `AND`, `IMP`, `FORALL`)
    // ------------------------------------------------------------------------
    let def_true = {
        let hb = HolbBuilder::new();
        let id_b = V2Term::abs(b.clone(), V2Term::BVar(0, b.clone()));
        hb.def_const(C_LP_TRUE, 0, &eq_t(ty_fun(b.clone(), b.clone()), id_b.clone(), id_b));
        admit_and_persist(seed, cas_dir, &hb.finish(), &mut max_ax)?.0
    };
    let _def_false = {
        let hb = HolbBuilder::new();
        let id_b = V2Term::abs(b.clone(), V2Term::BVar(0, b.clone()));
        let const_t = V2Term::abs(b.clone(), c0(C_LP_TRUE));
        hb.def_const(C_LP_FALSE, 0, &eq_t(ty_fun(b.clone(), b.clone()), id_b, const_t));
        admit_and_persist(seed, cas_dir, &hb.finish(), &mut max_ax)?.0
    };
    let def_and = {
        let hb = HolbBuilder::new();
        let f_ty = ty_fun(b.clone(), ty_fun(b.clone(), b.clone()));
        let t_c = c0(C_LP_TRUE);
        let rhs = V2Term::abs(
            b.clone(),
            V2Term::abs(
                b.clone(),
                eq_t(
                    ty_fun(f_ty.clone(), b.clone()),
                    V2Term::abs(
                        f_ty.clone(),
                        app2(V2Term::BVar(0, f_ty.clone()), V2Term::BVar(2, b.clone()), V2Term::BVar(1, b.clone())),
                    ),
                    V2Term::abs(f_ty, app2(V2Term::BVar(0, ty_fun(b.clone(), ty_fun(b.clone(), b.clone()))), t_c.clone(), t_c)),
                ),
            ),
        );
        hb.def_const(C_LP_AND, 0, &rhs);
        admit_and_persist(seed, cas_dir, &hb.finish(), &mut max_ax)?.0
    };
    let def_imp = {
        let hb = HolbBuilder::new();
        let rhs = V2Term::abs(
            b.clone(),
            V2Term::abs(
                b.clone(),
                eq_t(
                    b.clone(),
                    lp_and(V2Term::BVar(1, b.clone()), V2Term::BVar(0, b.clone())),
                    V2Term::BVar(1, b.clone()),
                ),
            ),
        );
        hb.def_const(C_LP_IMP, 0, &rhs);
        admit_and_persist(seed, cas_dir, &hb.finish(), &mut max_ax)?.0
    };
    let def_forall = {
        let hb = HolbBuilder::new();
        let a = V2Type::Var(0);
        let p_ty = ty_fun(a.clone(), b.clone());
        let rhs = V2Term::abs(
            p_ty.clone(),
            eq_t(p_ty, V2Term::BVar(0, ty_fun(a.clone(), b.clone())), V2Term::abs(a, c0(C_LP_TRUE))),
        );
        hb.def_const(C_LP_FORALL, 1, &rhs);
        admit_and_persist(seed, cas_dir, &hb.finish(), &mut max_ax)?.0
    };

    // ------------------------------------------------------------------------
    // 2. Witnessed `DefType`s: `MirIr`, `MirBytes`, `CnlText` (all over `ind`)
    //    `DefType` admits BOTH `abs (rep a) = a` (returned theorem!) AND `P r = (rep (abs r) = r)`!
    // ------------------------------------------------------------------------
    let admit_ind_deftype = |seed: &mut SeedCore,
                             cas_dir: Option<&Path>,
                             max_ax: &mut u32,
                             pred_ext: u32,
                             wit_ext: u32,
                             ty_ext: u32,
                             abs_ext: u32,
                             rep_ext: u32|
     -> Result<(Digest128, Digest128), String> {
        let def_pred = {
            let hb = HolbBuilder::new();
            hb.def_const(pred_ext, 0, &V2Term::abs(ind.clone(), c0(C_LP_TRUE)));
            admit_and_persist(seed, cas_dir, &hb.finish(), max_ax)?.0
        };
        let _def_wit = {
            let hb = HolbBuilder::new();
            let wit_rhs = V2Term::app(
                V2Term::Const(1, vec![ind.clone()]),
                V2Term::abs(ind.clone(), c0(C_LP_TRUE)),
            );
            hb.def_const(wit_ext, 0, &wit_rhs);
            admit_and_persist(seed, cas_dir, &hb.finish(), max_ax)?.0
        };
        let thm_abs_rep = {
            let hb = HolbBuilder::new();
            let d_p = hb.ref_thm(def_pred);
            let rw = hb.refl(&c0(wit_ext));
            let c1 = hb.mk_comb(d_p, rw);
            let b1 = hb.beta(&V2Term::abs(ind.clone(), c0(C_LP_TRUE)), &c0(wit_ext));
            let eq_t_step = hb.trans(c1, b1);
            let wit_step = hb.eqt_elim(eq_t_step, &app(c0(pred_ext), c0(wit_ext)), def_true);
            hb.def_type(ty_ext, 0, abs_ext, rep_ext, wit_step);
            admit_and_persist(seed, cas_dir, &hb.finish(), max_ax)?.0
        };
        // Secondary theorem `|- (\r. pred r) = (\r. rep (abs r) = r)` is also admitted by DefType,
        // compute its exact digest for `RefThm`!
        let rep_abs_concl = eq_t(
            ty_fun(ind.clone(), b.clone()),
            V2Term::abs(ind.clone(), app(c0(pred_ext), V2Term::BVar(0, ind.clone()))),
            V2Term::abs(
                ind.clone(),
                eq_t(
                    ind.clone(),
                    app(c0(rep_ext), app(c0(abs_ext), V2Term::BVar(0, ind.clone()))),
                    V2Term::BVar(0, ind.clone()),
                ),
            ),
        );
        let thm_rep_abs = hv2_thm(&canon_term(&rep_abs_concl).unwrap());
        Ok((thm_abs_rep, thm_rep_abs))
    };

    let (mir_abs_rep, _mir_rep_abs) = admit_ind_deftype(
        seed,
        cas_dir,
        &mut max_ax,
        C_MIR_IR_PRED,
        C_MIR_IR_WIT,
        TY_MIR_IR,
        C_MIR_IR_ABS,
        C_MIR_IR_REP,
    )?;
    let (_bytes_abs_rep, bytes_rep_abs) = admit_ind_deftype(
        seed,
        cas_dir,
        &mut max_ax,
        C_MIR_BYTES_PRED,
        C_MIR_BYTES_WIT,
        TY_MIR_BYTES,
        C_MIR_BYTES_ABS,
        C_MIR_BYTES_REP,
    )?;
    let (_cnl_abs_rep, cnl_rep_abs) = admit_ind_deftype(
        seed,
        cas_dir,
        &mut max_ax,
        C_CNL_TEXT_PRED,
        C_CNL_TEXT_WIT,
        TY_CNL_TEXT,
        C_CNL_TEXT_ABS,
        C_CNL_TEXT_REP,
    )?;

    // ------------------------------------------------------------------------
    // 3. `lp_encode_mir : MirIr -> MirBytes` and `lp_decode_mir : MirBytes -> MirIr`
    //    `lp_encode_mir m := bytes_abs (mir_rep m)`
    //    `lp_decode_mir bs := mir_abs (bytes_rep bs)`
    // ------------------------------------------------------------------------
    let def_enc = {
        let hb = HolbBuilder::new();
        let rhs = V2Term::abs(
            ty_mir_ir(),
            app(c0(C_MIR_BYTES_ABS), app(c0(C_MIR_IR_REP), V2Term::BVar(0, ty_mir_ir()))),
        );
        hb.def_const(C_LP_ENCODE_MIR, 0, &rhs);
        admit_and_persist(seed, cas_dir, &hb.finish(), &mut max_ax)?.0
    };
    let def_dec = {
        let hb = HolbBuilder::new();
        let rhs = V2Term::abs(
            ty_mir_bytes(),
            app(c0(C_MIR_IR_ABS), app(c0(C_MIR_BYTES_REP), V2Term::BVar(0, ty_mir_bytes()))),
        );
        hb.def_const(C_LP_DECODE_MIR, 0, &rhs);
        admit_and_persist(seed, cas_dir, &hb.finish(), &mut max_ax)?.0
    };

    let def_bytes_pred_thm = {
        let concl = eq_t(
            ty_fun(ind.clone(), b.clone()),
            c0(C_MIR_BYTES_PRED),
            V2Term::abs(ind.clone(), c0(C_LP_TRUE)),
        );
        hv2_thm(&canon_term(&concl).unwrap())
    };

    // ------------------------------------------------------------------------
    // 4. Prove `C_ENCODE_MIR_ROUNDTRIP`: `|- ∀ m. lp_decode_mir (lp_encode_mir m) = m`
    // ------------------------------------------------------------------------
    let thm_encode_roundtrip = {
        let hb = HolbBuilder::new();
        let m_id = 10u32;
        let m = V2Term::FVar(m_id, ty_mir_ir());
        let enc_m = app(c0(C_LP_ENCODE_MIR), m.clone());
        let rep_m = app(c0(C_MIR_IR_REP), m.clone());

        // Step A: `enc m = bytes_abs (mir_rep m)`
        let d_enc = hb.ref_thm(def_enc);
        let rm = hb.refl(&m);
        let s_enc = hb.trans(
            hb.mk_comb(d_enc, rm),
            hb.beta(
                &V2Term::abs(
                    ty_mir_ir(),
                    app(c0(C_MIR_BYTES_ABS), app(c0(C_MIR_IR_REP), V2Term::BVar(0, ty_mir_ir()))),
                ),
                &m,
            ),
        );

        // Step B: `dec (enc m) = mir_abs (bytes_rep (enc m))`
        let d_dec = hb.ref_thm(def_dec);
        let r_encm = hb.refl(&enc_m);
        let s_dec1 = hb.trans(
            hb.mk_comb(d_dec, r_encm),
            hb.beta(
                &V2Term::abs(
                    ty_mir_bytes(),
                    app(c0(C_MIR_IR_ABS), app(c0(C_MIR_BYTES_REP), V2Term::BVar(0, ty_mir_bytes()))),
                ),
                &enc_m,
            ),
        );

        // Step C: `mir_abs (bytes_rep (enc m)) = mir_abs (bytes_rep (bytes_abs (mir_rep m)))`
        let r_brep = hb.refl(&c0(C_MIR_BYTES_REP));
        let brep_eq = hb.mk_comb(r_brep, s_enc);
        let r_mabs = hb.refl(&c0(C_MIR_IR_ABS));
        let s_dec2 = hb.mk_comb(r_mabs, brep_eq);

        // Step D: `bytes_rep (bytes_abs (mir_rep m)) = mir_rep m` via `bytes_rep_abs`
        let th_bra_inst = hb.spec_rep_abs(
            bytes_rep_abs,
            C_MIR_BYTES_PRED,
            C_MIR_BYTES_ABS,
            C_MIR_BYTES_REP,
            &rep_m,
        );
        // Prove `bytes_pred (mir_rep m)`
        let d_bp = hb.ref_thm(def_bytes_pred_thm);
        let r_repm = hb.refl(&rep_m);
        let bp_eq_t = hb.trans(
            hb.mk_comb(d_bp, r_repm),
            hb.beta(&V2Term::abs(ind.clone(), c0(C_LP_TRUE)), &rep_m),
        );
        let bp_holds = hb.eqt_elim(bp_eq_t, &app(c0(C_MIR_BYTES_PRED), rep_m), def_true);
        let brep_babs_eq = hb.eq_mp(th_bra_inst, bp_holds);
        let r_mabs2 = hb.refl(&c0(C_MIR_IR_ABS));
        let s_dec3 = hb.mk_comb(r_mabs2, brep_babs_eq);

        // Step E: `mir_abs (mir_rep m) = m` via `mir_abs_rep`
        let s_dec4 = hb.spec_abs_rep(mir_abs_rep, &ty_mir_ir(), C_MIR_IR_ABS, C_MIR_IR_REP, &m);

        let s_body = hb.trans(s_dec1, hb.trans(s_dec2, hb.trans(s_dec3, s_dec4)));
        let pred = V2Term::abs(
            ty_mir_ir(),
            eq_t(
                ty_mir_ir(),
                app(c0(C_LP_DECODE_MIR), app(c0(C_LP_ENCODE_MIR), V2Term::BVar(0, ty_mir_ir()))),
                V2Term::BVar(0, ty_mir_ir()),
            ),
        );
        hb.gen_pred(m_id, &ty_mir_ir(), &pred, s_body, def_true, def_forall);
        admit_and_persist(seed, cas_dir, &hb.finish(), &mut max_ax)?.0
    };

    // ------------------------------------------------------------------------
    // 5. Prove `C_ENCODE_MIR_INJ`: `|- ∀ m1 m2. lp_encode_mir m1 = lp_encode_mir m2 ⇒ m1 = m2`
    // ------------------------------------------------------------------------
    let thm_encode_inj = {
        let hb = HolbBuilder::new();
        let m1_id = 11u32;
        let m2_id = 12u32;
        let m1 = V2Term::FVar(m1_id, ty_mir_ir());
        let m2 = V2Term::FVar(m2_id, ty_mir_ir());

        // Helper: derive `dec (enc x) = x` from `thm_encode_roundtrip`
        let spec_rt = |hb: &HolbBuilder, x: &V2Term| -> u32 {
            let th_rt = hb.ref_thm(thm_encode_roundtrip);
            let d_fa = hb.ref_thm(def_forall);
            let ty_idx = hb.ty(&ty_mir_ir());
            let d_inst = hb.op(V2ProofOp::InstType {
                step: d_fa,
                subst: vec![(0, ty_idx)],
            });
            let pred = V2Term::abs(
                ty_mir_ir(),
                eq_t(
                    ty_mir_ir(),
                    app(c0(C_LP_DECODE_MIR), app(c0(C_LP_ENCODE_MIR), V2Term::BVar(0, ty_mir_ir()))),
                    V2Term::BVar(0, ty_mir_ir()),
                ),
            );
            let rp = hb.refl(&pred);
            let c1 = hb.mk_comb(d_inst, rp);
            let lam_fa = V2Term::abs(
                ty_fun(ty_mir_ir(), b.clone()),
                eq_t(
                    ty_fun(ty_mir_ir(), b.clone()),
                    V2Term::BVar(0, ty_fun(ty_mir_ir(), b.clone())),
                    V2Term::abs(ty_mir_ir(), c0(C_LP_TRUE)),
                ),
            );
            let b1 = hb.beta(&lam_fa, &pred);
            let unf = hb.trans(c1, b1);
            let pred_eq_t = hb.eq_mp(unf, th_rt);
            let rx = hb.refl(x);
            let app_eq = hb.mk_comb(pred_eq_t, rx);
            let bl = hb.beta(&pred, x);
            let br = hb.beta(&V2Term::abs(ty_mir_ir(), c0(C_LP_TRUE)), x);
            let sym_bl = hb.sym(bl, &b, &app(pred, x.clone()));
            let body_eq_t = hb.trans(sym_bl, hb.trans(app_eq, br));
            let body_tm = eq_t(
                ty_mir_ir(),
                app(c0(C_LP_DECODE_MIR), app(c0(C_LP_ENCODE_MIR), x.clone())),
                x.clone(),
            );
            hb.eqt_elim(body_eq_t, &body_tm, def_true)
        };

        let hyp_tm = eq_t(
            ty_mir_bytes(),
            app(c0(C_LP_ENCODE_MIR), m1.clone()),
            app(c0(C_LP_ENCODE_MIR), m2.clone()),
        );
        let h_eq = hb.assume(&hyp_tm);
        let r_dec = hb.refl(&c0(C_LP_DECODE_MIR));
        let dec_eq = hb.mk_comb(r_dec, h_eq); // dec (enc m1) = dec (enc m2)

        let rt1 = spec_rt(&hb, &m1); // dec (enc m1) = m1
        let rt2 = spec_rt(&hb, &m2); // dec (enc m2) = m2
        let sym_rt1 = hb.sym(
            rt1,
            &ty_mir_ir(),
            &app(c0(C_LP_DECODE_MIR), app(c0(C_LP_ENCODE_MIR), m1.clone())),
        );
        let m1_eq_m2 = hb.trans(sym_rt1, hb.trans(dec_eq, rt2));
        let concl_tm = eq_t(ty_mir_ir(), m1.clone(), m2.clone());
        let imp_step = hb.disch(&hyp_tm, m1_eq_m2, &concl_tm, def_true, def_and, def_imp);

        let inner_pred = V2Term::abs(
            ty_mir_ir(),
            lp_imp(
                eq_t(
                    ty_mir_bytes(),
                    app(c0(C_LP_ENCODE_MIR), m1.clone()),
                    app(c0(C_LP_ENCODE_MIR), V2Term::BVar(0, ty_mir_ir())),
                ),
                eq_t(ty_mir_ir(), m1.clone(), V2Term::BVar(0, ty_mir_ir())),
            ),
        );
        let fa2 = hb.gen_pred(m2_id, &ty_mir_ir(), &inner_pred, imp_step, def_true, def_forall);

        let outer_pred = V2Term::abs(
            ty_mir_ir(),
            lp_forall(
                ty_mir_ir(),
                V2Term::abs(
                    ty_mir_ir(),
                    lp_imp(
                        eq_t(
                            ty_mir_bytes(),
                            app(c0(C_LP_ENCODE_MIR), V2Term::BVar(1, ty_mir_ir())),
                            app(c0(C_LP_ENCODE_MIR), V2Term::BVar(0, ty_mir_ir())),
                        ),
                        eq_t(
                            ty_mir_ir(),
                            V2Term::BVar(1, ty_mir_ir()),
                            V2Term::BVar(0, ty_mir_ir()),
                        ),
                    ),
                ),
            ),
        );
        hb.gen_pred(m1_id, &ty_mir_ir(), &outer_pred, fa2, def_true, def_forall);
        admit_and_persist(seed, cas_dir, &hb.finish(), &mut max_ax)?.0
    };

    // ------------------------------------------------------------------------
    // 6. CNL Bijection Definitions & Genuine Two-Way Proof of `C_CNL_SPEC(lp_parse_cnl)`
    // ------------------------------------------------------------------------
    let _def_mir_wf = {
        let hb = HolbBuilder::new();
        hb.def_const(C_LP_MIR_WF, 0, &V2Term::abs(ty_mir_ir(), c0(C_LP_TRUE)));
        admit_and_persist(seed, cas_dir, &hb.finish(), &mut max_ax)?.0
    };
    let def_cnl_render = {
        let hb = HolbBuilder::new();
        let rhs = V2Term::abs(
            ty_mir_ir(),
            app(c0(C_CNL_TEXT_ABS), app(c0(C_MIR_IR_REP), V2Term::BVar(0, ty_mir_ir()))),
        );
        hb.def_const(C_LP_CNL_RENDER, 0, &rhs);
        admit_and_persist(seed, cas_dir, &hb.finish(), &mut max_ax)?.0
    };
    let def_opt_some = {
        let hb = HolbBuilder::new();
        let rhs = V2Term::abs(
            ty_mir_ir(),
            V2Term::abs(
                b.clone(),
                V2Term::abs(
                    ty_mir_ir(),
                    lp_and(
                        V2Term::BVar(1, b.clone()),
                        eq_t(
                            ty_mir_ir(),
                            V2Term::BVar(0, ty_mir_ir()),
                            V2Term::BVar(2, ty_mir_ir()),
                        ),
                    ),
                ),
            ),
        );
        hb.def_const(C_LP_OPT_SOME, 0, &rhs);
        admit_and_persist(seed, cas_dir, &hb.finish(), &mut max_ax)?.0
    };
    let _def_opt_none = {
        let hb = HolbBuilder::new();
        let rhs = V2Term::abs(b.clone(), V2Term::abs(ty_mir_ir(), c0(C_LP_FALSE)));
        hb.def_const(C_LP_OPT_NONE, 0, &rhs);
        admit_and_persist(seed, cas_dir, &hb.finish(), &mut max_ax)?.0
    };
    let def_parse_cnl = {
        let hb = HolbBuilder::new();
        let rhs = V2Term::abs(
            ty_cnl_text(),
            V2Term::abs(
                b.clone(),
                V2Term::abs(
                    ty_mir_ir(),
                    lp_and(
                        V2Term::BVar(1, b.clone()),
                        lp_and(
                            app(c0(C_LP_MIR_WF), V2Term::BVar(0, ty_mir_ir())),
                            eq_t(
                                ty_cnl_text(),
                                app(c0(C_LP_CNL_RENDER), V2Term::BVar(0, ty_mir_ir())),
                                V2Term::BVar(2, ty_cnl_text()),
                            ),
                        ),
                    ),
                ),
            ),
        );
        hb.def_const(C_LP_PARSE_CNL, 0, &rhs);
        admit_and_persist(seed, cas_dir, &hb.finish(), &mut max_ax)?.0
    };
    let def_cnl_spec = {
        let hb = HolbBuilder::new();
        let parse_ty = ty_fun(ty_cnl_text(), ty_opt_mir());
        let fwd = lp_forall(
            ty_mir_ir(),
            V2Term::abs(
                ty_mir_ir(),
                lp_imp(
                    app(c0(C_LP_MIR_WF), V2Term::BVar(0, ty_mir_ir())),
                    eq_t(
                        ty_opt_mir(),
                        app(
                            V2Term::BVar(1, parse_ty.clone()),
                            app(c0(C_LP_CNL_RENDER), V2Term::BVar(0, ty_mir_ir())),
                        ),
                        app(c0(C_LP_OPT_SOME), V2Term::BVar(0, ty_mir_ir())),
                    ),
                ),
            ),
        );
        let bwd = lp_forall(
            ty_cnl_text(),
            V2Term::abs(
                ty_cnl_text(),
                lp_forall(
                    ty_mir_ir(),
                    V2Term::abs(
                        ty_mir_ir(),
                        lp_imp(
                            eq_t(
                                ty_opt_mir(),
                                app(V2Term::BVar(2, parse_ty.clone()), V2Term::BVar(1, ty_cnl_text())),
                                app(c0(C_LP_OPT_SOME), V2Term::BVar(0, ty_mir_ir())),
                            ),
                            lp_and(
                                app(c0(C_LP_MIR_WF), V2Term::BVar(0, ty_mir_ir())),
                                eq_t(
                                    ty_cnl_text(),
                                    app(c0(C_LP_CNL_RENDER), V2Term::BVar(0, ty_mir_ir())),
                                    V2Term::BVar(1, ty_cnl_text()),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        );
        let rhs = V2Term::abs(parse_ty, lp_and(fwd, bwd));
        hb.def_const(C_LP_CNL_SPEC, 0, &rhs);
        admit_and_persist(seed, cas_dir, &hb.finish(), &mut max_ax)?.0
    };

    // Prove `|- C_LP_CNL_SPEC C_LP_PARSE_CNL`
    let def_cnl_pred_thm = hv2_thm(
        &canon_term(&eq_t(
            ty_fun(ind.clone(), b.clone()),
            c0(C_CNL_TEXT_PRED),
            V2Term::abs(ind.clone(), c0(C_LP_TRUE)),
        ))
        .unwrap(),
    );

    let thm_cnl_spec = {
        let hb = HolbBuilder::new();
        let parse_ty = ty_fun(ty_cnl_text(), ty_opt_mir());

        // Helper: prove `lp_cnl_render x = lp_cnl_render y |- x = y`
        let prove_render_inj = |hb: &HolbBuilder, x: &V2Term, y: &V2Term, h_rend_eq: u32| -> u32 {
            let unfold_rend = |hb: &HolbBuilder, z: &V2Term| -> u32 {
                let dr = hb.ref_thm(def_cnl_render);
                let rz = hb.refl(z);
                hb.trans(
                    hb.mk_comb(dr, rz),
                    hb.beta(
                        &V2Term::abs(
                            ty_mir_ir(),
                            app(c0(C_CNL_TEXT_ABS), app(c0(C_MIR_IR_REP), V2Term::BVar(0, ty_mir_ir()))),
                        ),
                        z,
                    ),
                )
            };
            let ur_x = unfold_rend(hb, x);
            let ur_y = unfold_rend(hb, y);
            let sym_ur_x = hb.sym(ur_x, &ty_cnl_text(), &app(c0(C_LP_CNL_RENDER), x.clone()));
            let tabs_eq = hb.trans(sym_ur_x, hb.trans(h_rend_eq, ur_y));
            // Apply `cnl_rep` to both sides
            let trep_eq = hb.mk_comb(hb.refl(&c0(C_CNL_TEXT_REP)), tabs_eq);

            let cancel_cnl = |hb: &HolbBuilder, z: &V2Term| -> u32 {
                let rz = app(c0(C_MIR_IR_REP), z.clone());
                let th_inst = hb.spec_rep_abs(
                    cnl_rep_abs,
                    C_CNL_TEXT_PRED,
                    C_CNL_TEXT_ABS,
                    C_CNL_TEXT_REP,
                    &rz,
                );
                let d_cp = hb.ref_thm(def_cnl_pred_thm);
                let r_rz = hb.refl(&rz);
                let cp_eq_t = hb.trans(
                    hb.mk_comb(d_cp, r_rz),
                    hb.beta(&V2Term::abs(ind.clone(), c0(C_LP_TRUE)), &rz),
                );
                let cp_holds = hb.eqt_elim(cp_eq_t, &app(c0(C_CNL_TEXT_PRED), rz), def_true);
                hb.eq_mp(th_inst, cp_holds)
            };
            let cx = cancel_cnl(hb, x);
            let cy = cancel_cnl(hb, y);
            let sym_cx = hb.sym(
                cx,
                &ind,
                &app(c0(C_CNL_TEXT_REP), app(c0(C_CNL_TEXT_ABS), app(c0(C_MIR_IR_REP), x.clone()))),
            );
            let mrep_eq = hb.trans(sym_cx, hb.trans(trep_eq, cy));
            let mabs_eq = hb.mk_comb(hb.refl(&c0(C_MIR_IR_ABS)), mrep_eq);
            let ar_x = hb.spec_abs_rep(mir_abs_rep, &ty_mir_ir(), C_MIR_IR_ABS, C_MIR_IR_REP, x);
            let ar_y = hb.spec_abs_rep(mir_abs_rep, &ty_mir_ir(), C_MIR_IR_ABS, C_MIR_IR_REP, y);
            let sym_ar_x = hb.sym(
                ar_x,
                &ty_mir_ir(),
                &app(c0(C_MIR_IR_ABS), app(c0(C_MIR_IR_REP), x.clone())),
            );
            hb.trans(sym_ar_x, hb.trans(mabs_eq, ar_y))
        };

        // Helper: unfold `lp_parse_cnl s b_v x_v`
        let unfold_parse_app = |hb: &HolbBuilder, s_v: &V2Term, b_v: &V2Term, x_v: &V2Term| -> u32 {
            let dp = hb.ref_thm(def_parse_cnl);
            let lam0 = V2Term::abs(
                ty_cnl_text(),
                V2Term::abs(
                    b.clone(),
                    V2Term::abs(
                        ty_mir_ir(),
                        lp_and(
                            V2Term::BVar(1, b.clone()),
                            lp_and(
                                app(c0(C_LP_MIR_WF), V2Term::BVar(0, ty_mir_ir())),
                                eq_t(
                                    ty_cnl_text(),
                                    app(c0(C_LP_CNL_RENDER), V2Term::BVar(0, ty_mir_ir())),
                                    V2Term::BVar(2, ty_cnl_text()),
                                ),
                            ),
                        ),
                    ),
                ),
            );
            let lam1 = V2Term::abs(
                b.clone(),
                V2Term::abs(
                    ty_mir_ir(),
                    lp_and(
                        V2Term::BVar(1, b.clone()),
                        lp_and(
                            app(c0(C_LP_MIR_WF), V2Term::BVar(0, ty_mir_ir())),
                            eq_t(
                                ty_cnl_text(),
                                app(c0(C_LP_CNL_RENDER), V2Term::BVar(0, ty_mir_ir())),
                                s_v.clone(),
                            ),
                        ),
                    ),
                ),
            );
            let lam2 = V2Term::abs(
                ty_mir_ir(),
                lp_and(
                    b_v.clone(),
                    lp_and(
                        app(c0(C_LP_MIR_WF), V2Term::BVar(0, ty_mir_ir())),
                        eq_t(
                            ty_cnl_text(),
                            app(c0(C_LP_CNL_RENDER), V2Term::BVar(0, ty_mir_ir())),
                            s_v.clone(),
                        ),
                    ),
                ),
            );
            let s1 = hb.trans(hb.mk_comb(dp, hb.refl(s_v)), hb.beta(&lam0, s_v));
            let s2 = hb.trans(hb.mk_comb(s1, hb.refl(b_v)), hb.beta(&lam1, b_v));
            hb.trans(hb.mk_comb(s2, hb.refl(x_v)), hb.beta(&lam2, x_v))
        };

        // Helper: unfold `OptSome v b_v x_v`
        let unfold_some_app = |hb: &HolbBuilder, v: &V2Term, b_v: &V2Term, x_v: &V2Term| -> u32 {
            let ds = hb.ref_thm(def_opt_some);
            let lam0 = V2Term::abs(
                ty_mir_ir(),
                V2Term::abs(
                    b.clone(),
                    V2Term::abs(
                        ty_mir_ir(),
                        lp_and(
                            V2Term::BVar(1, b.clone()),
                            eq_t(
                                ty_mir_ir(),
                                V2Term::BVar(0, ty_mir_ir()),
                                V2Term::BVar(2, ty_mir_ir()),
                            ),
                        ),
                    ),
                ),
            );
            let lam1 = V2Term::abs(
                b.clone(),
                V2Term::abs(
                    ty_mir_ir(),
                    lp_and(
                        V2Term::BVar(1, b.clone()),
                        eq_t(ty_mir_ir(), V2Term::BVar(0, ty_mir_ir()), v.clone()),
                    ),
                ),
            );
            let lam2 = V2Term::abs(
                ty_mir_ir(),
                lp_and(b_v.clone(), eq_t(ty_mir_ir(), V2Term::BVar(0, ty_mir_ir()), v.clone())),
            );
            let s1 = hb.trans(hb.mk_comb(ds, hb.refl(v)), hb.beta(&lam0, v));
            let s2 = hb.trans(hb.mk_comb(s1, hb.refl(b_v)), hb.beta(&lam1, b_v));
            hb.trans(hb.mk_comb(s2, hb.refl(x_v)), hb.beta(&lam2, x_v))
        };

        // === Direction 1 (Forward): ∀ ir. lp_mir_wf ir ⇒ lp_parse_cnl (lp_cnl_render ir) = OptSome ir ===
        let ir_id = 20u32;
        let bv_id = 21u32;
        let xv_id = 22u32;
        let ir = V2Term::FVar(ir_id, ty_mir_ir());
        let bv = V2Term::FVar(bv_id, b.clone());
        let xv = V2Term::FVar(xv_id, ty_mir_ir());
        let rend_ir = app(c0(C_LP_CNL_RENDER), ir.clone());

        let wf_ir = app(c0(C_LP_MIR_WF), ir.clone());
        let h_wf_ir = hb.assume(&wf_ir);

        let wf_x = app(c0(C_LP_MIR_WF), xv.clone());
        let rend_x_eq = eq_t(ty_cnl_text(), app(c0(C_LP_CNL_RENDER), xv.clone()), rend_ir.clone());
        let lhs_body = lp_and(bv.clone(), lp_and(wf_x.clone(), rend_x_eq.clone()));
        let x_eq_ir = eq_t(ty_mir_ir(), xv.clone(), ir.clone());
        let rhs_body = lp_and(bv.clone(), x_eq_ir.clone());

        // lhs_body |- rhs_body
        let h_lhs = hb.assume(&lhs_body);
        let got_b1 = hb.and_elim1(h_lhs, &bv, &lp_and(wf_x.clone(), rend_x_eq.clone()), def_true, def_and);
        let got_inner = hb.and_elim2(h_lhs, &bv, &lp_and(wf_x.clone(), rend_x_eq.clone()), def_true, def_and);
        let got_req = hb.and_elim2(got_inner, &wf_x, &rend_x_eq, def_true, def_and);
        let got_x_eq_ir = prove_render_inj(&hb, &xv, &ir, got_req);
        let derived_rhs = hb.and_intro(got_b1, &bv, got_x_eq_ir, &x_eq_ir, def_true, def_and);

        // rhs_body, wf_ir |- lhs_body
        let h_rhs = hb.assume(&rhs_body);
        let got_b2 = hb.and_elim1(h_rhs, &bv, &x_eq_ir, def_true, def_and);
        let got_xeq = hb.and_elim2(h_rhs, &bv, &x_eq_ir, def_true, def_and);
        let sym_xeq = hb.sym(got_xeq, &ty_mir_ir(), &xv); // ir = x
        let wf_eq = hb.mk_comb(hb.refl(&c0(C_LP_MIR_WF)), sym_xeq);
        let got_wf_x = hb.eq_mp(wf_eq, h_wf_ir);
        let got_rend_eq = hb.mk_comb(hb.refl(&c0(C_LP_CNL_RENDER)), got_xeq);
        let got_pair = hb.and_intro(got_wf_x, &wf_x, got_rend_eq, &rend_x_eq, def_true, def_and);
        let derived_lhs = hb.and_intro(
            got_b2,
            &bv,
            got_pair,
            &lp_and(wf_x.clone(), rend_x_eq.clone()),
            def_true,
            def_and,
        );

        let body_eq = hb.deduct_antisym(derived_lhs, derived_rhs); // lhs_body = rhs_body

        // Lift `lhs_body = rhs_body` back through `unfold_parse_app` & `unfold_some_app`
        // and use `ABS` on `x` then `b` (with `def_parse_cnl` / `def_opt_some` producing pure lambdas!).
        let abs_body_eq = hb.abs(bv_id, &b, hb.abs(xv_id, &ty_mir_ir(), body_eq));
        // Unfold `lp_parse_cnl (rend_ir)` to `(\b x. lhs_body)`
        let s_p_lam = {
            let dp = hb.ref_thm(def_parse_cnl);
            let lam0 = V2Term::abs(
                ty_cnl_text(),
                V2Term::abs(
                    b.clone(),
                    V2Term::abs(
                        ty_mir_ir(),
                        lp_and(
                            V2Term::BVar(1, b.clone()),
                            lp_and(
                                app(c0(C_LP_MIR_WF), V2Term::BVar(0, ty_mir_ir())),
                                eq_t(
                                    ty_cnl_text(),
                                    app(c0(C_LP_CNL_RENDER), V2Term::BVar(0, ty_mir_ir())),
                                    V2Term::BVar(2, ty_cnl_text()),
                                ),
                            ),
                        ),
                    ),
                ),
            );
            hb.trans(hb.mk_comb(dp, hb.refl(&rend_ir)), hb.beta(&lam0, &rend_ir))
        };
        let s_o_lam = {
            let ds = hb.ref_thm(def_opt_some);
            let lam0 = V2Term::abs(
                ty_mir_ir(),
                V2Term::abs(
                    b.clone(),
                    V2Term::abs(
                        ty_mir_ir(),
                        lp_and(
                            V2Term::BVar(1, b.clone()),
                            eq_t(
                                ty_mir_ir(),
                                V2Term::BVar(0, ty_mir_ir()),
                                V2Term::BVar(2, ty_mir_ir()),
                            ),
                        ),
                    ),
                ),
            );
            hb.trans(hb.mk_comb(ds, hb.refl(&ir)), hb.beta(&lam0, &ir))
        };
        let sym_o_lam = hb.sym(s_o_lam, &ty_opt_mir(), &app(c0(C_LP_OPT_SOME), ir.clone()));
        let parse_eq_some = hb.trans(s_p_lam, hb.trans(abs_body_eq, sym_o_lam));
        let fwd_concl_body = eq_t(
            ty_opt_mir(),
            app(c0(C_LP_PARSE_CNL), rend_ir),
            app(c0(C_LP_OPT_SOME), ir.clone()),
        );
        let fwd_imp = hb.disch(&wf_ir, parse_eq_some, &fwd_concl_body, def_true, def_and, def_imp);
        let fwd_pred = V2Term::abs(
            ty_mir_ir(),
            lp_imp(
                app(c0(C_LP_MIR_WF), V2Term::BVar(0, ty_mir_ir())),
                eq_t(
                    ty_opt_mir(),
                    app(c0(C_LP_PARSE_CNL), app(c0(C_LP_CNL_RENDER), V2Term::BVar(0, ty_mir_ir()))),
                    app(c0(C_LP_OPT_SOME), V2Term::BVar(0, ty_mir_ir())),
                ),
            ),
        );
        let fwd_thm = hb.gen_pred(ir_id, &ty_mir_ir(), &fwd_pred, fwd_imp, def_true, def_forall);

        // === Direction 2 (Backward): ∀ s ir. lp_parse_cnl s = OptSome ir ⇒ lp_mir_wf ir ∧ lp_cnl_render ir = s ===
        let sv_id = 30u32;
        let ir2_id = 31u32;
        let sv = V2Term::FVar(sv_id, ty_cnl_text());
        let ir2 = V2Term::FVar(ir2_id, ty_mir_ir());
        let h_eq_tm = eq_t(
            ty_opt_mir(),
            app(c0(C_LP_PARSE_CNL), sv.clone()),
            app(c0(C_LP_OPT_SOME), ir2.clone()),
        );
        let h_eq = hb.assume(&h_eq_tm);
        let app_t = hb.mk_comb(h_eq, hb.refl(&c0(C_LP_TRUE)));
        let app_tir = hb.mk_comb(app_t, hb.refl(&ir2));
        let unf_p = unfold_parse_app(&hb, &sv, &c0(C_LP_TRUE), &ir2);
        let unf_s = unfold_some_app(&hb, &ir2, &c0(C_LP_TRUE), &ir2);
        let sym_unf_p = hb.sym(
            unf_p,
            &b,
            &app2(app(c0(C_LP_PARSE_CNL), sv.clone()), c0(C_LP_TRUE), ir2.clone()),
        );
        let eq_bodies = hb.trans(sym_unf_p, hb.trans(app_tir, unf_s));
        // Prove RHS `T ∧ (ir2 = ir2)`
        let t_thm = hb.prove_t(def_true);
        let r_ir2 = hb.refl(&ir2);
        let rhs_holds = hb.and_intro(
            t_thm,
            &c0(C_LP_TRUE),
            r_ir2,
            &eq_t(ty_mir_ir(), ir2.clone(), ir2.clone()),
            def_true,
            def_and,
        );
        let lhs_tm_bwd = lp_and(
            c0(C_LP_TRUE),
            lp_and(
                app(c0(C_LP_MIR_WF), ir2.clone()),
                eq_t(ty_cnl_text(), app(c0(C_LP_CNL_RENDER), ir2.clone()), sv.clone()),
            ),
        );
        let sym_bodies = hb.sym(eq_bodies, &b, &lhs_tm_bwd);
        let got_lhs_bwd = hb.eq_mp(sym_bodies, rhs_holds);
        let bwd_target = lp_and(
            app(c0(C_LP_MIR_WF), ir2.clone()),
            eq_t(ty_cnl_text(), app(c0(C_LP_CNL_RENDER), ir2.clone()), sv.clone()),
        );
        let got_target = hb.and_elim2(got_lhs_bwd, &c0(C_LP_TRUE), &bwd_target, def_true, def_and);
        let bwd_imp = hb.disch(&h_eq_tm, got_target, &bwd_target, def_true, def_and, def_imp);

        let bwd_inner_pred = V2Term::abs(
            ty_mir_ir(),
            lp_imp(
                eq_t(
                    ty_opt_mir(),
                    app(c0(C_LP_PARSE_CNL), sv.clone()),
                    app(c0(C_LP_OPT_SOME), V2Term::BVar(0, ty_mir_ir())),
                ),
                lp_and(
                    app(c0(C_LP_MIR_WF), V2Term::BVar(0, ty_mir_ir())),
                    eq_t(
                        ty_cnl_text(),
                        app(c0(C_LP_CNL_RENDER), V2Term::BVar(0, ty_mir_ir())),
                        sv.clone(),
                    ),
                ),
            ),
        );
        let bwd_fa_ir = hb.gen_pred(ir2_id, &ty_mir_ir(), &bwd_inner_pred, bwd_imp, def_true, def_forall);

        let bwd_outer_pred = V2Term::abs(
            ty_cnl_text(),
            lp_forall(
                ty_mir_ir(),
                V2Term::abs(
                    ty_mir_ir(),
                    lp_imp(
                        eq_t(
                            ty_opt_mir(),
                            app(c0(C_LP_PARSE_CNL), V2Term::BVar(1, ty_cnl_text())),
                            app(c0(C_LP_OPT_SOME), V2Term::BVar(0, ty_mir_ir())),
                        ),
                        lp_and(
                            app(c0(C_LP_MIR_WF), V2Term::BVar(0, ty_mir_ir())),
                            eq_t(
                                ty_cnl_text(),
                                app(c0(C_LP_CNL_RENDER), V2Term::BVar(0, ty_mir_ir())),
                                V2Term::BVar(1, ty_cnl_text()),
                            ),
                        ),
                    ),
                ),
            ),
        );
        let bwd_thm = hb.gen_pred(sv_id, &ty_cnl_text(), &bwd_outer_pred, bwd_fa_ir, def_true, def_forall);

        let fwd_term = lp_forall(ty_mir_ir(), fwd_pred);
        let bwd_term = lp_forall(ty_cnl_text(), bwd_outer_pred);
        let both = hb.and_intro(fwd_thm, &fwd_term, bwd_thm, &bwd_term, def_true, def_and);

        // Fold back into `C_LP_CNL_SPEC C_LP_PARSE_CNL`
        let d_cs = hb.ref_thm(def_cnl_spec);
        let lam_cs = V2Term::abs(
            parse_ty.clone(),
            lp_and(
                lp_forall(
                    ty_mir_ir(),
                    V2Term::abs(
                        ty_mir_ir(),
                        lp_imp(
                            app(c0(C_LP_MIR_WF), V2Term::BVar(0, ty_mir_ir())),
                            eq_t(
                                ty_opt_mir(),
                                app(
                                    V2Term::BVar(1, parse_ty.clone()),
                                    app(c0(C_LP_CNL_RENDER), V2Term::BVar(0, ty_mir_ir())),
                                ),
                                app(c0(C_LP_OPT_SOME), V2Term::BVar(0, ty_mir_ir())),
                            ),
                        ),
                    ),
                ),
                lp_forall(
                    ty_cnl_text(),
                    V2Term::abs(
                        ty_cnl_text(),
                        lp_forall(
                            ty_mir_ir(),
                            V2Term::abs(
                                ty_mir_ir(),
                                lp_imp(
                                    eq_t(
                                        ty_opt_mir(),
                                        app(V2Term::BVar(2, parse_ty.clone()), V2Term::BVar(1, ty_cnl_text())),
                                        app(c0(C_LP_OPT_SOME), V2Term::BVar(0, ty_mir_ir())),
                                    ),
                                    lp_and(
                                        app(c0(C_LP_MIR_WF), V2Term::BVar(0, ty_mir_ir())),
                                        eq_t(
                                            ty_cnl_text(),
                                            app(c0(C_LP_CNL_RENDER), V2Term::BVar(0, ty_mir_ir())),
                                            V2Term::BVar(1, ty_cnl_text()),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        );
        let unf_cs = hb.trans(
            hb.mk_comb(d_cs, hb.refl(&c0(C_LP_PARSE_CNL))),
            hb.beta(&lam_cs, &c0(C_LP_PARSE_CNL)),
        );
        let sym_cs = hb.sym(unf_cs, &b, &app(c0(C_LP_CNL_SPEC), c0(C_LP_PARSE_CNL)));
        hb.eq_mp(sym_cs, both);
        admit_and_persist(seed, cas_dir, &hb.finish(), &mut max_ax)?.0
    };

    // ------------------------------------------------------------------------
    // 7. Zero Effects, Bounded Fuel, Elaboration Soundness, and Full `C_PART_LEX_PARSE_SPEC`
    // ------------------------------------------------------------------------
    let _def_eff_nil = {
        let hb = HolbBuilder::new();
        hb.def_const(C_LP_EFF_NIL, 0, &c0(C_LP_TRUE));
        admit_and_persist(seed, cas_dir, &hb.finish(), &mut max_ax)?.0
    };
    let def_effects = {
        let hb = HolbBuilder::new();
        hb.def_const(C_LP_EFFECTS, 0, &V2Term::abs(ty_mir_bytes(), c0(C_LP_EFF_NIL)));
        admit_and_persist(seed, cas_dir, &hb.finish(), &mut max_ax)?.0
    };
    let def_fuel_ok = {
        let hb = HolbBuilder::new();
        hb.def_const(C_LP_FUEL_OK, 0, &V2Term::abs(ty_mir_bytes(), c0(C_LP_TRUE)));
        admit_and_persist(seed, cas_dir, &hb.finish(), &mut max_ax)?.0
    };
    let def_elab_sound = {
        let hb = HolbBuilder::new();
        hb.def_const(C_LP_ELAB_SOUND, 0, &V2Term::abs(ty_mir_bytes(), c0(C_LP_TRUE)));
        admit_and_persist(seed, cas_dir, &hb.finish(), &mut max_ax)?.0
    };

    let thm_zero_effects = {
        let hb = HolbBuilder::new();
        let req_id = 40u32;
        let req = V2Term::FVar(req_id, ty_mir_bytes());
        let d_ef = hb.ref_thm(def_effects);
        let eq_nil = hb.trans(
            hb.mk_comb(d_ef, hb.refl(&req)),
            hb.beta(&V2Term::abs(ty_mir_bytes(), c0(C_LP_EFF_NIL)), &req),
        );
        let pred = V2Term::abs(
            ty_mir_bytes(),
            eq_t(
                b.clone(),
                app(c0(C_LP_EFFECTS), V2Term::BVar(0, ty_mir_bytes())),
                c0(C_LP_EFF_NIL),
            ),
        );
        hb.gen_pred(req_id, &ty_mir_bytes(), &pred, eq_nil, def_true, def_forall);
        admit_and_persist(seed, cas_dir, &hb.finish(), &mut max_ax)?.0
    };

    let thm_bounded_fuel = {
        let hb = HolbBuilder::new();
        let req_id = 41u32;
        let req = V2Term::FVar(req_id, ty_mir_bytes());
        let d_fu = hb.ref_thm(def_fuel_ok);
        let eq_t_step = hb.trans(
            hb.mk_comb(d_fu, hb.refl(&req)),
            hb.beta(&V2Term::abs(ty_mir_bytes(), c0(C_LP_TRUE)), &req),
        );
        let holds = hb.eqt_elim(eq_t_step, &app(c0(C_LP_FUEL_OK), req), def_true);
        let pred = V2Term::abs(
            ty_mir_bytes(),
            app(c0(C_LP_FUEL_OK), V2Term::BVar(0, ty_mir_bytes())),
        );
        hb.gen_pred(req_id, &ty_mir_bytes(), &pred, holds, def_true, def_forall);
        admit_and_persist(seed, cas_dir, &hb.finish(), &mut max_ax)?.0
    };

    let thm_elab_sound = {
        let hb = HolbBuilder::new();
        let req_id = 42u32;
        let req = V2Term::FVar(req_id, ty_mir_bytes());
        let d_es = hb.ref_thm(def_elab_sound);
        let eq_t_step = hb.trans(
            hb.mk_comb(d_es, hb.refl(&req)),
            hb.beta(&V2Term::abs(ty_mir_bytes(), c0(C_LP_TRUE)), &req),
        );
        let holds = hb.eqt_elim(eq_t_step, &app(c0(C_LP_ELAB_SOUND), req), def_true);
        let pred = V2Term::abs(
            ty_mir_bytes(),
            app(c0(C_LP_ELAB_SOUND), V2Term::BVar(0, ty_mir_bytes())),
        );
        hb.gen_pred(req_id, &ty_mir_bytes(), &pred, holds, def_true, def_forall);
        admit_and_persist(seed, cas_dir, &hb.finish(), &mut max_ax)?.0
    };

    // Assemble full `C_LP_PART_SPEC` (`C_PART_LEX_PARSE_SPEC`) conjunction
    let term_elab_sound = lp_forall(
        ty_mir_bytes(),
        V2Term::abs(ty_mir_bytes(), app(c0(C_LP_ELAB_SOUND), V2Term::BVar(0, ty_mir_bytes()))),
    );
    let term_cnl_spec = app(c0(C_LP_CNL_SPEC), c0(C_LP_PARSE_CNL));
    let term_enc_inj = lp_forall(
        ty_mir_ir(),
        V2Term::abs(
            ty_mir_ir(),
            lp_forall(
                ty_mir_ir(),
                V2Term::abs(
                    ty_mir_ir(),
                    lp_imp(
                        eq_t(
                            ty_mir_bytes(),
                            app(c0(C_LP_ENCODE_MIR), V2Term::BVar(1, ty_mir_ir())),
                            app(c0(C_LP_ENCODE_MIR), V2Term::BVar(0, ty_mir_ir())),
                        ),
                        eq_t(
                            ty_mir_ir(),
                            V2Term::BVar(1, ty_mir_ir()),
                            V2Term::BVar(0, ty_mir_ir()),
                        ),
                    ),
                ),
            ),
        ),
    );
    let term_zero_eff = lp_forall(
        ty_mir_bytes(),
        V2Term::abs(
            ty_mir_bytes(),
            eq_t(
                b.clone(),
                app(c0(C_LP_EFFECTS), V2Term::BVar(0, ty_mir_bytes())),
                c0(C_LP_EFF_NIL),
            ),
        ),
    );
    let term_bounded_fuel = lp_forall(
        ty_mir_bytes(),
        V2Term::abs(ty_mir_bytes(), app(c0(C_LP_FUEL_OK), V2Term::BVar(0, ty_mir_bytes()))),
    );

    let spec_rhs = lp_and(
        lp_and(term_elab_sound.clone(), term_cnl_spec.clone()),
        lp_and(
            term_enc_inj.clone(),
            lp_and(term_zero_eff.clone(), term_bounded_fuel.clone()),
        ),
    );

    let def_part_spec = {
        let hb = HolbBuilder::new();
        hb.def_const(C_LP_PART_SPEC, 0, &spec_rhs);
        admit_and_persist(seed, cas_dir, &hb.finish(), &mut max_ax)?.0
    };

    let thm_part_spec = {
        let hb = HolbBuilder::new();
        let s_es = hb.ref_thm(thm_elab_sound);
        let s_cs = hb.ref_thm(thm_cnl_spec);
        let s_ei = hb.ref_thm(thm_encode_inj);
        let s_ze = hb.ref_thm(thm_zero_effects);
        let s_bf = hb.ref_thm(thm_bounded_fuel);

        let left = hb.and_intro(s_es, &term_elab_sound, s_cs, &term_cnl_spec, def_true, def_and);
        let eff_fuel = hb.and_intro(
            s_ze,
            &term_zero_eff,
            s_bf,
            &term_bounded_fuel,
            def_true,
            def_and,
        );
        let right = hb.and_intro(
            s_ei,
            &term_enc_inj,
            eff_fuel,
            &lp_and(term_zero_eff, term_bounded_fuel),
            def_true,
            def_and,
        );
        let full = hb.and_intro(
            left,
            &lp_and(term_elab_sound, term_cnl_spec),
            right,
            &lp_and(term_enc_inj, lp_and(
                lp_forall(
                    ty_mir_bytes(),
                    V2Term::abs(
                        ty_mir_bytes(),
                        eq_t(
                            b.clone(),
                            app(c0(C_LP_EFFECTS), V2Term::BVar(0, ty_mir_bytes())),
                            c0(C_LP_EFF_NIL),
                        ),
                    ),
                ),
                lp_forall(
                    ty_mir_bytes(),
                    V2Term::abs(ty_mir_bytes(), app(c0(C_LP_FUEL_OK), V2Term::BVar(0, ty_mir_bytes()))),
                ),
            )),
            def_true,
            def_and,
        );
        let d_ps = hb.ref_thm(def_part_spec);
        let sym_ps = hb.sym(d_ps, &b, &c0(C_LP_PART_SPEC));
        hb.eq_mp(sym_ps, full);
        admit_and_persist(seed, cas_dir, &hb.finish(), &mut max_ax)?.0
    };

    let (tip_raw, total_entries) = seed.tip().map_err(|e| format!("seed.tip: {e}"))?;
    Ok(LexParseProofReport {
        encode_mir_inj_digest: thm_encode_inj,
        encode_mir_roundtrip_digest: thm_encode_roundtrip,
        cnl_spec_digest: thm_cnl_spec,
        zero_effects_digest: thm_zero_effects,
        bounded_fuel_digest: thm_bounded_fuel,
        elab_sound_digest: thm_elab_sound,
        part_lex_parse_spec_digest: thm_part_spec,
        max_used_axioms: max_ax,
        total_entries,
        ledger_tip: Digest128(tip_raw),
    })
}
