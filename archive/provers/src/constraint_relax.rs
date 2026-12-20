//! HOL-W counterfactual constraint-relaxation proof producers (PR-41).
//!
//! Every proof produced here is verified strictly inside an isolated ephemeral
//! `Core::in_memory()` (NEVER mutating any deployment CAS store or invoking
//! `Activator::activate`), uses only `ALLOWED_FOUNDATIONAL_AXIOMS`, and carries
//! empty hypotheses.
//!
//! Each relaxation produces TWO independent machine-checked HOL-W theorems:
//! 1. **Generalization (`C_strict ==> C_weak`)**: proves that every execution
//!    satisfying the stricter original clause `C_strict` also satisfies the
//!    relaxed clause `C_weak` (`generalization_thm_hash`).
//! 2. **Safety preservation (`C_weak ==> UserInvariants`)**: proves that the
//!    relaxed clause `C_weak` preserves the machine's declared safety invariants
//!    (e.g., `CRASH_RECOVERY_SAFE` for `durable_before_reply`, `FRAMEBUFFER_EQUIV`
//!    for `dirty_rect`, plus quotient-compatible user invariants) (`safety_thm_hash`).

use std::fmt;

use archive_theories::effects::{
    admit_effects_theory, mk_dirty_rect_preserves_pixel_equiv_concl, mk_dirty_rect_update,
    mk_dirty_rect_update_fn, mk_durable_before_reply,
    mk_durable_before_reply_preserves_crash_safety_concl, mk_exact_effect_refines,
    mk_framebuffer_equiv, mk_quotient_effect_refines, register_effects_sigs, EffectsTheoryHashes,
};
use archive_theories::logic::{
    admit_logic, mk_app2, mk_app_many, mk_c_cond, mk_c_forall, mk_c_not, mk_forall_many, mk_lam,
    register_logic_sigs, LogicHashes, Step, TheoryArena, TheoryProof, C_COND,
};
use archive_theories::nat_list::ty_list;
use holw_core::core::Core;
use holw_core::hol::{FoundationalAxiomKind, HolArena, TermId, TermKind, CONST_WASM_STEP};
use holw_core::holb::decode_holb;
use holw_core::relation::{Relationship, ALLOWED_FOUNDATIONAL_AXIOMS};
use holw_core::sha256::{to_hex, Hash};
use holw_core::wasm_axioms::{SymbolicAluOp, WasmAxiomKind};
use holw_sdk::{mk_c_and, mk_c_imp, mk_c_true};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RelaxationProofError {
    InvalidParameter(String),
    HolbEncode(String),
    CoreAdmitFailed {
        role: &'static str,
        detail: String,
    },
    HashMismatch {
        role: &'static str,
        expected: Hash,
        actual: Hash,
    },
    ForbiddenAxioms {
        role: &'static str,
        forbidden_bits: u32,
    },
    EmptyProof(&'static str),
}

impl fmt::Display for RelaxationProofError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidParameter(msg) => write!(f, "invalid relaxation parameter: {msg}"),
            Self::HolbEncode(msg) => write!(f, "holb encode error: {msg}"),
            Self::CoreAdmitFailed { role, detail } => {
                write!(f, "Core::admit rejected `{role}` proof: {detail}")
            }
            Self::HashMismatch {
                role,
                expected,
                actual,
            } => write!(
                f,
                "theorem hash mismatch for `{role}`: expected {}, got {}",
                to_hex(expected),
                to_hex(actual)
            ),
            Self::ForbiddenAxioms {
                role,
                forbidden_bits,
            } => write!(
                f,
                "forbidden non-foundational axioms in `{role}`: 0x{forbidden_bits:x}"
            ),
            Self::EmptyProof(role) => write!(f, "missing `.holb` proof bytes for `{role}`"),
        }
    }
}

impl std::error::Error for RelaxationProofError {}

/// Machine-checked pair of HOL-W relaxation proofs verified inside an isolated
/// ephemeral `Core::in_memory()`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifiedRelaxationProofBundle {
    pub relaxation_kind: String,
    pub generalization_thm_hash: Hash,
    pub safety_thm_hash: Hash,
    pub generalization_holb: Vec<u8>,
    pub safety_holb: Vec<u8>,
    pub generalization_op_count: usize,
    pub safety_op_count: usize,
    pub generalization_axioms: u32,
    pub safety_axioms: u32,
    pub preserved_theorem_names: Vec<String>,
}

/// Unverified proof claim checked independently inside a fresh ephemeral
/// `Core::in_memory()`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RelaxationProofClaim {
    pub generalization_thm_hash: Hash,
    pub safety_thm_hash: Hash,
    pub generalization_holb: Vec<u8>,
    pub safety_holb: Vec<u8>,
}

impl From<&VerifiedRelaxationProofBundle> for RelaxationProofClaim {
    fn from(b: &VerifiedRelaxationProofBundle) -> Self {
        Self {
            generalization_thm_hash: b.generalization_thm_hash,
            safety_thm_hash: b.safety_thm_hash,
            generalization_holb: b.generalization_holb.clone(),
            safety_holb: b.safety_holb.clone(),
        }
    }
}

fn mk_wasm_step_u32(arena: &mut HolArena, op: SymbolicAluOp, a: TermId, b: TermId) -> TermId {
    let c = arena.mk_const0(CONST_WASM_STEP);
    let op_lit = arena.intern_term(TermKind::U32Lit(u32::from(op.opcode_byte())));
    mk_app_many(arena, c, &[op_lit, a, b])
}

fn alu_eval_step(tp: &mut TheoryProof<'_>, op: SymbolicAluOp, a: u32, b: u32) -> Step {
    let u = tp.arena().ty_u32();
    let ta = tp.arena_mut().intern_term(TermKind::U32Lit(a));
    let tb = tp.arena_mut().intern_term(TermKind::U32Lit(b));
    let lhs = mk_wasm_step_u32(tp.arena_mut(), op, ta, tb);
    let rhs = tp.arena_mut().intern_term(TermKind::U32Lit(op.eval(a, b)));
    let concl = tp.arena_mut().mk_eq_typed(u, lhs, rhs);
    tp.foundational_axiom(
        FoundationalAxiomKind::Wasm(WasmAxiomKind::AluStepEval { op, a, b }),
        concl,
    )
}

fn mk_exact_implies_reflexive_quotient_schema(a: &mut HolArena) -> TermId {
    let b = a.ty_bool();
    let tv0 = a.ty_var(0);
    let tv1 = a.ty_var(1);
    let lb = ty_list(a, tv1);
    let ty_f = a.ty_fun(tv0, lb);
    let ty_eq = {
        let t = a.ty_fun(lb, b);
        a.ty_fun(lb, t)
    };
    let v_eq = a.mk_fvar(0, ty_eq);
    let v_ref = a.mk_fvar(1, ty_f);
    let v_opt = a.mk_fvar(2, ty_f);
    let v_xs = a.mk_fvar(4, lb);

    let eq_xx = mk_app2(a, v_eq, v_xs, v_xs);
    let h_refl = mk_c_forall(a, 4, lb, eq_xx);
    let h_exact = mk_exact_effect_refines(a, tv0, tv1, v_ref, v_opt);
    let hyps = mk_c_and(a, h_refl, h_exact);
    let goal = mk_quotient_effect_refines(a, tv0, tv1, v_eq, v_ref, v_opt);
    let imp = mk_c_imp(a, hyps, goal);
    mk_forall_many(a, &[(0, ty_eq), (1, ty_f), (2, ty_f)], imp)
}

fn mk_quotient_preserves_invariant_schema(a: &mut HolArena) -> TermId {
    let b = a.ty_bool();
    let tv0 = a.ty_var(0);
    let tv1 = a.ty_var(1);
    let lb = ty_list(a, tv1);
    let ty_f = a.ty_fun(tv0, lb);
    let ty_p = a.ty_fun(lb, b);
    let ty_eq = {
        let t = a.ty_fun(lb, b);
        a.ty_fun(lb, t)
    };
    let v_eq = a.mk_fvar(0, ty_eq);
    let v_inv = a.mk_fvar(1, ty_p);
    let v_ref = a.mk_fvar(2, ty_f);
    let v_opt = a.mk_fvar(3, ty_f);
    let v_tr = a.mk_fvar(4, tv0);
    let v_xs = a.mk_fvar(5, lb);
    let v_ys = a.mk_fvar(6, lb);

    let h_compat = {
        let i_x = a.mk_app(v_inv, v_xs);
        let eq_xy = mk_app2(a, v_eq, v_xs, v_ys);
        let i_y = a.mk_app(v_inv, v_ys);
        let both = mk_c_and(a, i_x, eq_xy);
        let imp = mk_c_imp(a, both, i_y);
        mk_forall_many(a, &[(5, lb), (6, lb)], imp)
    };
    let h_quot = mk_quotient_effect_refines(a, tv0, tv1, v_eq, v_ref, v_opt);
    let h_ref_inv = {
        let r_tr = a.mk_app(v_ref, v_tr);
        let ir = a.mk_app(v_inv, r_tr);
        mk_c_forall(a, 4, tv0, ir)
    };
    let h_q_r = mk_c_and(a, h_quot, h_ref_inv);
    let hyps = mk_c_and(a, h_compat, h_q_r);

    let all_io = {
        let o_tr = a.mk_app(v_opt, v_tr);
        let io = a.mk_app(v_inv, o_tr);
        mk_c_forall(a, 4, tv0, io)
    };
    let imp = mk_c_imp(a, hyps, all_io);
    mk_forall_many(a, &[(0, ty_eq), (1, ty_p), (2, ty_f), (3, ty_f)], imp)
}

fn mk_dbr_unfold_schema(a: &mut HolArena) -> TermId {
    let b = a.ty_bool();
    let u = a.ty_u32();
    let tv0 = a.ty_var(0);
    let tv1 = a.ty_var(1);
    let kt_b = {
        let t = a.ty_fun(tv1, b);
        a.ty_fun(tv0, t)
    };
    let v_resp = a.mk_fvar(0, kt_b);
    let v_fsync = a.mk_fvar(1, kt_b);
    let v_dur = a.mk_fvar(2, kt_b);
    let v_blen = a.mk_fvar(3, u);
    let v_max = a.mk_fvar(4, u);
    let v_k = a.mk_fvar(5, tv0);
    let v_t = a.mk_fvar(6, tv1);

    let lhs = mk_durable_before_reply(a, tv0, tv1, v_resp, v_fsync, v_dur, v_blen, v_max);
    let one = a.intern_term(TermKind::U32Lit(1));
    let le = mk_wasm_step_u32(a, SymbolicAluOp::I32GeU, v_max, v_blen);
    let c_batch = a.mk_eq_typed(u, le, one);
    let r_kt = mk_app2(a, v_resp, v_k, v_t);
    let f_kt = mk_app2(a, v_fsync, v_k, v_t);
    let d_kt = mk_app2(a, v_dur, v_k, v_t);
    let imp_rf = mk_c_imp(a, r_kt, f_kt);
    let imp_fd = mk_c_imp(a, f_kt, d_kt);
    let c_rf = mk_forall_many(a, &[(5, tv0), (6, tv1)], imp_rf);
    let c_fd = mk_forall_many(a, &[(5, tv0), (6, tv1)], imp_fd);
    let c_rf_fd = mk_c_and(a, c_rf, c_fd);
    let rhs = mk_c_and(a, c_batch, c_rf_fd);
    a.mk_eq_typed(b, lhs, rhs)
}

fn mk_dru_unfold_schema(a: &mut HolArena) -> TermId {
    let b = a.ty_bool();
    let tv0 = a.ty_var(0);
    let tv1 = a.ty_var(1);
    let p_b = a.ty_fun(tv0, b);
    let p_c = a.ty_fun(tv0, tv1);
    let v_d = a.mk_fvar(0, p_b);
    let v_prev = a.mk_fvar(1, p_c);
    let v_patch = a.mk_fvar(2, p_c);
    let v_p = a.mk_fvar(3, tv0);
    let lhs = mk_dirty_rect_update(a, tv0, tv1, v_d, v_prev, v_patch, v_p);
    let dp = a.mk_app(v_d, v_p);
    let pp = a.mk_app(v_patch, v_p);
    let prp = a.mk_app(v_prev, v_p);
    let rhs = mk_c_cond(a, tv1, dp, pp, prp);
    a.mk_eq_typed(tv1, lhs, rhs)
}

fn admit_checked(
    core: &mut Core,
    role: &'static str,
    holb: &[u8],
) -> Result<(Hash, usize, u32), RelaxationProofError> {
    if holb.is_empty() {
        return Err(RelaxationProofError::EmptyProof(role));
    }
    let mut decode_arena = HolArena::new();
    let decoded = decode_holb(&mut decode_arena, holb).map_err(|e| {
        RelaxationProofError::CoreAdmitFailed {
            role,
            detail: format!("decode holb: {e:?}"),
        }
    })?;
    let op_count = decoded.len();
    let entry = core
        .admit(holb, Relationship::Theorem)
        .map_err(|e| RelaxationProofError::CoreAdmitFailed {
            role,
            detail: e.to_string(),
        })?;
    let forbidden = entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS;
    if forbidden != 0 {
        return Err(RelaxationProofError::ForbiddenAxioms {
            role,
            forbidden_bits: forbidden,
        });
    }
    Ok((entry.thm_hash, op_count, entry.used_axioms))
}

/// Proves both generalization (`Exact` per-write `Fsync` ==> `durable_before_reply(max_batch_ticks)`)
/// and safety preservation (`durable_before_reply(max_batch_ticks)` ==> `CRASH_RECOVERY_SAFE`
/// + quotient-compatible user invariants) inside an isolated ephemeral `Core::in_memory()`.
pub fn prove_durable_before_reply_relaxation(
    max_batch_ticks: u32,
) -> Result<VerifiedRelaxationProofBundle, RelaxationProofError> {
    if max_batch_ticks == 0 {
        return Err(RelaxationProofError::InvalidParameter(
            "durable_before_reply requires max_batch_ticks >= 1".to_owned(),
        ));
    }

    let mut core = Core::in_memory();
    let effects: EffectsTheoryHashes =
        admit_effects_theory(&mut core).map_err(|e| RelaxationProofError::CoreAdmitFailed {
            role: "effects_theory_setup",
            detail: e.to_string(),
        })?;
    let l: &LogicHashes = &effects.nat_list.logic;

    // 1. Generalization proof: `C_strict ==> C_weak`
    //    `∀ equiv ref_eff opt_eff resp fsync dur.
    //       (((∀ xs. equiv xs xs) ∧ EXACT_EFFECT_REFINES ref_eff opt_eff) ∧ DURABLE_BEFORE_REPLY resp fsync dur 1 1)
    //       ==> (QUOTIENT_EFFECT_REFINES equiv ref_eff opt_eff ∧ DURABLE_BEFORE_REPLY resp fsync dur 1 max_batch_ticks)`
    let gen_holb = {
        let mut a = TheoryArena::new();
        register_effects_sigs(&mut a);
        let b = a.ty_bool();
        let u = a.ty_u32();
        let tv0 = a.ty_var(0);
        let tv1 = a.ty_var(1);
        let lb = ty_list(&mut a, tv1);
        let ty_f = a.ty_fun(tv0, lb);
        let ty_eq = {
            let t = a.ty_fun(lb, b);
            a.ty_fun(lb, t)
        };
        let kt_b = {
            let t = a.ty_fun(tv1, b);
            a.ty_fun(tv0, t)
        };

        let v_eq = a.mk_fvar(0, ty_eq);
        let v_ref = a.mk_fvar(1, ty_f);
        let v_opt = a.mk_fvar(2, ty_f);
        let v_resp = a.mk_fvar(3, kt_b);
        let v_fsync = a.mk_fvar(4, kt_b);
        let v_dur = a.mk_fvar(5, kt_b);
        let v_xs = a.mk_fvar(6, lb);

        let one = a.intern_term(TermKind::U32Lit(1));
        let max_t = a.intern_term(TermKind::U32Lit(max_batch_ticks));

        let eq_xx = mk_app2(&mut a, v_eq, v_xs, v_xs);
        let h_refl = mk_c_forall(&mut a, 6, lb, eq_xx);
        let h_exact = mk_exact_effect_refines(&mut a, tv0, tv1, v_ref, v_opt);
        let h_exact_pair = mk_c_and(&mut a, h_refl, h_exact);
        let h_dbr_strict =
            mk_durable_before_reply(&mut a, tv0, tv1, v_resp, v_fsync, v_dur, one, one);
        let hyps = mk_c_and(&mut a, h_exact_pair, h_dbr_strict);

        let ex_imp_q_schema = mk_exact_implies_reflexive_quotient_schema(&mut a);
        let dbr_schema = mk_dbr_unfold_schema(&mut a);

        let mut tp = TheoryProof::new(&mut a);
        let a_hyps = tp.assume(hyps);
        let th_ex_pair = tp.conj_l(l, a_hyps);
        let th_dbr_strict = tp.conj_r(l, a_hyps);

        let r_ex_imp_q =
            tp.ref_thm_concl(effects.exact_implies_reflexive_quotient, ex_imp_q_schema);
        let r_inst = tp.forall_elim_many(l, r_ex_imp_q, &[v_eq, v_ref, v_opt]);
        let th_quot = tp.mp(l, r_inst, th_ex_pair);

        let u_dbr_1 = tp.ref_thm_concl(effects.durable_before_reply_unfold, dbr_schema);
        let u_dbr_strict = tp.inst_term(
            u_dbr_1,
            vec![
                (0, kt_b, v_resp),
                (1, kt_b, v_fsync),
                (2, kt_b, v_dur),
                (3, u, one),
                (4, u, one),
            ],
        );
        let strict_body = tp.eq_mp(u_dbr_strict, th_dbr_strict);
        let th_rf_fd = tp.conj_r(l, strict_body);

        // Foundational ALU evaluation: `I32GeU(max_batch_ticks, 1) = 1`
        let th_batch_weak = alu_eval_step(&mut tp, SymbolicAluOp::I32GeU, max_batch_ticks, 1);
        let weak_body = tp.conj(l, th_batch_weak, th_rf_fd);

        let u_dbr_2 = tp.ref_thm_concl(effects.durable_before_reply_unfold, dbr_schema);
        let u_dbr_weak = tp.inst_term(
            u_dbr_2,
            vec![
                (0, kt_b, v_resp),
                (1, kt_b, v_fsync),
                (2, kt_b, v_dur),
                (3, u, one),
                (4, u, max_t),
            ],
        );
        let th_dbr_weak = tp.eq_mp_rev(u_dbr_weak, weak_body);
        let goal = tp.conj(l, th_quot, th_dbr_weak);
        let imp = tp.disch(l, hyps, goal);
        let _ = tp.forall_intro_many(
            l,
            &[
                (0, ty_eq),
                (1, ty_f),
                (2, ty_f),
                (3, kt_b),
                (4, kt_b),
                (5, kt_b),
            ],
            imp,
        );
        tp.encode_holb()
            .map_err(|e| RelaxationProofError::HolbEncode(format!("{e:?}")))?
    };

    // 2. Safety preservation proof: `C_weak ==> UserInvariants`
    //    Composes `durable_before_reply_preserves_crash_safety` + `quotient_preserves_invariant`.
    let safety_holb = {
        let mut a = TheoryArena::new();
        register_effects_sigs(&mut a);
        let b = a.ty_bool();
        let u = a.ty_u32();
        let tv0 = a.ty_var(0);
        let tv1 = a.ty_var(1);
        let lb = ty_list(&mut a, tv1);
        let ty_f = a.ty_fun(tv0, lb);
        let ty_p = a.ty_fun(lb, b);
        let ty_eq = {
            let t = a.ty_fun(lb, b);
            a.ty_fun(lb, t)
        };
        let kt_b = {
            let t = a.ty_fun(tv1, b);
            a.ty_fun(tv0, t)
        };

        let v_resp = a.mk_fvar(0, kt_b);
        let v_fsync = a.mk_fvar(1, kt_b);
        let v_dur = a.mk_fvar(2, kt_b);
        let v_blen = a.mk_fvar(3, u);
        let v_eq = a.mk_fvar(4, ty_eq);
        let v_inv = a.mk_fvar(5, ty_p);
        let v_ref = a.mk_fvar(6, ty_f);
        let v_opt = a.mk_fvar(7, ty_f);
        let v_tr = a.mk_fvar(8, tv0);
        let v_xs = a.mk_fvar(9, lb);
        let v_ys = a.mk_fvar(10, lb);
        let max_t = a.intern_term(TermKind::U32Lit(max_batch_ticks));

        let h_dbr =
            mk_durable_before_reply(&mut a, tv0, tv1, v_resp, v_fsync, v_dur, v_blen, max_t);
        let h_compat = {
            let i_x = a.mk_app(v_inv, v_xs);
            let eq_xy = mk_app2(&mut a, v_eq, v_xs, v_ys);
            let i_y = a.mk_app(v_inv, v_ys);
            let both = mk_c_and(&mut a, i_x, eq_xy);
            let imp = mk_c_imp(&mut a, both, i_y);
            mk_forall_many(&mut a, &[(9, lb), (10, lb)], imp)
        };
        let h_quot = mk_quotient_effect_refines(&mut a, tv0, tv1, v_eq, v_ref, v_opt);
        let h_ref_inv = {
            let r_tr = a.mk_app(v_ref, v_tr);
            let ir = a.mk_app(v_inv, r_tr);
            mk_c_forall(&mut a, 8, tv0, ir)
        };
        let h_q_r = mk_c_and(&mut a, h_quot, h_ref_inv);
        let h_inv_block = mk_c_and(&mut a, h_compat, h_q_r);
        let hyps = mk_c_and(&mut a, h_dbr, h_inv_block);

        let dbr_crs_schema =
            mk_durable_before_reply_preserves_crash_safety_concl(&mut a, tv0, tv1);
        let quot_inv_schema = mk_quotient_preserves_invariant_schema(&mut a);

        let mut tp = TheoryProof::new(&mut a);
        let a_hyps = tp.assume(hyps);
        let th_dbr = tp.conj_l(l, a_hyps);
        let th_inv_block = tp.conj_r(l, a_hyps);

        let r_crs = tp.ref_thm_concl(
            effects.durable_before_reply_preserves_crash_safety,
            dbr_crs_schema,
        );
        let r_crs_i = tp.forall_elim_many(l, r_crs, &[v_resp, v_fsync, v_dur, v_blen, max_t]);
        let th_crs = tp.mp(l, r_crs_i, th_dbr);

        let r_qinv = tp.ref_thm_concl(effects.quotient_preserves_invariant, quot_inv_schema);
        let r_qinv_i = tp.forall_elim_many(l, r_qinv, &[v_eq, v_inv, v_ref, v_opt]);
        let th_opt_inv = tp.mp(l, r_qinv_i, th_inv_block);

        let goal = tp.conj(l, th_crs, th_opt_inv);
        let imp = tp.disch(l, hyps, goal);
        let _ = tp.forall_intro_many(
            l,
            &[
                (0, kt_b),
                (1, kt_b),
                (2, kt_b),
                (3, u),
                (4, ty_eq),
                (5, ty_p),
                (6, ty_f),
                (7, ty_f),
            ],
            imp,
        );
        tp.encode_holb()
            .map_err(|e| RelaxationProofError::HolbEncode(format!("{e:?}")))?
    };

    let (gen_hash, gen_ops, gen_ax) = admit_checked(&mut core, "generalization", &gen_holb)?;
    let (saf_hash, saf_ops, saf_ax) = admit_checked(&mut core, "safety", &safety_holb)?;

    Ok(VerifiedRelaxationProofBundle {
        relaxation_kind: format!("durable_before_reply(max_batch_ticks={max_batch_ticks})"),
        generalization_thm_hash: gen_hash,
        safety_thm_hash: saf_hash,
        generalization_holb: gen_holb,
        safety_holb,
        generalization_op_count: gen_ops,
        safety_op_count: saf_ops,
        generalization_axioms: gen_ax,
        safety_axioms: saf_ax,
        preserved_theorem_names: vec![
            "effects::exact_implies_reflexive_quotient".to_owned(),
            "effects::durable_before_reply_preserves_crash_safety".to_owned(),
            "effects::quotient_preserves_invariant".to_owned(),
        ],
    })
}

/// Proves both generalization (full-frame `Exact` redraw ==> `dirty_rect(pixel_tolerance)`)
/// and safety preservation (`dirty_rect(pixel_tolerance)` ==> `FRAMEBUFFER_EQUIV`
/// + quotient-compatible user invariants) inside an isolated ephemeral `Core::in_memory()`.
pub fn prove_dirty_rect_relaxation(
    pixel_tolerance: u32,
) -> Result<VerifiedRelaxationProofBundle, RelaxationProofError> {
    if pixel_tolerance > 255 {
        return Err(RelaxationProofError::InvalidParameter(
            "dirty_rect requires pixel_tolerance <= 255".to_owned(),
        ));
    }

    let mut core = Core::in_memory();
    let effects: EffectsTheoryHashes =
        admit_effects_theory(&mut core).map_err(|e| RelaxationProofError::CoreAdmitFailed {
            role: "effects_theory_setup",
            detail: e.to_string(),
        })?;
    let l: &LogicHashes = &effects.nat_list.logic;

    // 1. Generalization proof: full-frame redraw (`in_dirty := λ q. TRUE`) + `EXACT_EFFECT_REFINES`
    //    ==> `QUOTIENT_EFFECT_REFINES` ∧ `∀ p. DIRTY_RECT_UPDATE (λ q. TRUE) fb_prev fb_patch p = fb_ref p`
    //        ∧ `WASM_STEP I32GeU pixel_tolerance 0 = 1`.
    let gen_holb = {
        let mut a = TheoryArena::new();
        register_effects_sigs(&mut a);
        let b = a.ty_bool();
        let tv0 = a.ty_var(0);
        let tv1 = a.ty_var(1);
        let lb = ty_list(&mut a, tv1);
        let ty_f = a.ty_fun(tv0, lb);
        let ty_eq = {
            let t = a.ty_fun(lb, b);
            a.ty_fun(lb, t)
        };
        let p_b = a.ty_fun(tv0, b);
        let p_c = a.ty_fun(tv0, tv1);

        let v_eq = a.mk_fvar(0, ty_eq);
        let v_ref = a.mk_fvar(1, ty_f);
        let v_opt = a.mk_fvar(2, ty_f);
        let v_prev = a.mk_fvar(3, p_c);
        let v_fref = a.mk_fvar(4, p_c);
        let v_patch = a.mk_fvar(5, p_c);
        let v_xs = a.mk_fvar(6, lb);
        let v_p = a.mk_fvar(7, tv0);

        let ct = mk_c_true(&mut a);
        let all_dirty = mk_lam(&mut a, 8, tv0, ct);

        let eq_xx = mk_app2(&mut a, v_eq, v_xs, v_xs);
        let h_refl = mk_c_forall(&mut a, 6, lb, eq_xx);
        let h_exact = mk_exact_effect_refines(&mut a, tv0, tv1, v_ref, v_opt);
        let h_ex_pair = mk_c_and(&mut a, h_refl, h_exact);

        let patch_p = a.mk_app(v_patch, v_p);
        let fref_p = a.mk_app(v_fref, v_p);
        let prev_p = a.mk_app(v_prev, v_p);
        let eq_pf = a.mk_eq_typed(tv1, patch_p, fref_p);
        let h_full_eq = mk_c_forall(&mut a, 7, tv0, eq_pf);

        let hyps = mk_c_and(&mut a, h_ex_pair, h_full_eq);

        let ex_imp_q_schema = mk_exact_implies_reflexive_quotient_schema(&mut a);
        let dru_schema = mk_dru_unfold_schema(&mut a);

        let mut tp = TheoryProof::new(&mut a);
        let a_hyps = tp.assume(hyps);
        let th_ex_pair = tp.conj_l(l, a_hyps);
        let th_full_eq = tp.conj_r(l, a_hyps);

        let r_ex_imp_q =
            tp.ref_thm_concl(effects.exact_implies_reflexive_quotient, ex_imp_q_schema);
        let r_inst = tp.forall_elim_many(l, r_ex_imp_q, &[v_eq, v_ref, v_opt]);
        let th_quot = tp.mp(l, r_inst, th_ex_pair);

        // `DIRTY_RECT_UPDATE (λ q. TRUE) fb_prev fb_patch p = fb_ref p`
        let u_dru = tp.ref_thm_concl(effects.dirty_rect_update_unfold, dru_schema);
        let u_dru_i = tp.inst_term(
            u_dru,
            vec![
                (0, p_b, all_dirty),
                (1, p_c, v_prev),
                (2, p_c, v_patch),
                (3, tv0, v_p),
            ],
        );
        let b_dirty = tp.beta_n(all_dirty, &[v_p]);
        let c_cond = tp.arena_mut().mk_const(C_COND, vec![tv1]);
        let r_patch = tp.refl(patch_p);
        let r_prev = tp.refl(prev_p);
        let cond_eq = tp.app_many_eq(c_cond, &[b_dirty, r_patch, r_prev]);
        let ct_step = tp.cond_true_step(l, tv1, patch_p, prev_p);
        let eq_p_ref = tp.forall_elim(l, th_full_eq, v_p);
        let dru_eq_ref = tp.trans_chain(&[u_dru_i, cond_eq, ct_step, eq_p_ref]);
        let all_dru = tp.forall_intro(l, 7, tv0, dru_eq_ref);

        let th_tol = alu_eval_step(&mut tp, SymbolicAluOp::I32GeU, pixel_tolerance, 0);
        let tail = tp.conj(l, all_dru, th_tol);
        let goal = tp.conj(l, th_quot, tail);
        let imp = tp.disch(l, hyps, goal);
        let _ = tp.forall_intro_many(
            l,
            &[
                (0, ty_eq),
                (1, ty_f),
                (2, ty_f),
                (3, p_c),
                (4, p_c),
                (5, p_c),
            ],
            imp,
        );
        tp.encode_holb()
            .map_err(|e| RelaxationProofError::HolbEncode(format!("{e:?}")))?
    };

    // 2. Safety preservation proof: `C_weak ==> FRAMEBUFFER_EQUIV ∧ preserved user invariants`.
    let safety_holb = {
        let mut a = TheoryArena::new();
        register_effects_sigs(&mut a);
        let b = a.ty_bool();
        let tv0 = a.ty_var(0);
        let tv1 = a.ty_var(1);
        let lb = ty_list(&mut a, tv1);
        let ty_f = a.ty_fun(tv0, lb);
        let ty_p = a.ty_fun(lb, b);
        let ty_eq = {
            let t = a.ty_fun(lb, b);
            a.ty_fun(lb, t)
        };
        let p_b = a.ty_fun(tv0, b);
        let p_c = a.ty_fun(tv0, tv1);
        let cc_b = {
            let t = a.ty_fun(tv1, b);
            a.ty_fun(tv1, t)
        };

        let v_rel = a.mk_fvar(0, cc_b);
        let v_dirty = a.mk_fvar(1, p_b);
        let v_prev = a.mk_fvar(2, p_c);
        let v_fref = a.mk_fvar(3, p_c);
        let v_patch = a.mk_fvar(4, p_c);
        let v_eq = a.mk_fvar(5, ty_eq);
        let v_inv = a.mk_fvar(6, ty_p);
        let v_ref = a.mk_fvar(7, ty_f);
        let v_opt = a.mk_fvar(8, ty_f);
        let v_p = a.mk_fvar(9, tv0);
        let v_tr = a.mk_fvar(10, tv0);
        let v_xs = a.mk_fvar(11, lb);
        let v_ys = a.mk_fvar(12, lb);

        let dp = a.mk_app(v_dirty, v_p);
        let not_dp = mk_c_not(&mut a, dp);
        let patch_p = a.mk_app(v_patch, v_p);
        let prev_p = a.mk_app(v_prev, v_p);
        let fref_p = a.mk_app(v_fref, v_p);

        let h_dirty = {
            let rel = mk_app2(&mut a, v_rel, patch_p, fref_p);
            let imp = mk_c_imp(&mut a, dp, rel);
            mk_c_forall(&mut a, 9, tv0, imp)
        };
        let h_clean = {
            let rel = mk_app2(&mut a, v_rel, prev_p, fref_p);
            let imp = mk_c_imp(&mut a, not_dp, rel);
            mk_c_forall(&mut a, 9, tv0, imp)
        };
        let h_dr = mk_c_and(&mut a, h_dirty, h_clean);

        let h_compat = {
            let i_x = a.mk_app(v_inv, v_xs);
            let eq_xy = mk_app2(&mut a, v_eq, v_xs, v_ys);
            let i_y = a.mk_app(v_inv, v_ys);
            let both = mk_c_and(&mut a, i_x, eq_xy);
            let imp = mk_c_imp(&mut a, both, i_y);
            mk_forall_many(&mut a, &[(11, lb), (12, lb)], imp)
        };
        let h_quot = mk_quotient_effect_refines(&mut a, tv0, tv1, v_eq, v_ref, v_opt);
        let h_ref_inv = {
            let r_tr = a.mk_app(v_ref, v_tr);
            let ir = a.mk_app(v_inv, r_tr);
            mk_c_forall(&mut a, 10, tv0, ir)
        };
        let h_q_r = mk_c_and(&mut a, h_quot, h_ref_inv);
        let h_inv_block = mk_c_and(&mut a, h_compat, h_q_r);
        let hyps = mk_c_and(&mut a, h_dr, h_inv_block);

        let dr_schema = mk_dirty_rect_preserves_pixel_equiv_concl(&mut a, tv0, tv1);
        let quot_inv_schema = mk_quotient_preserves_invariant_schema(&mut a);
        let _opt_fb = mk_dirty_rect_update_fn(&mut a, tv0, tv1, v_dirty, v_prev, v_patch);
        let _fbe_ref = mk_framebuffer_equiv(&mut a, tv0, tv1, v_rel, _opt_fb, v_fref);

        let mut tp = TheoryProof::new(&mut a);
        let a_hyps = tp.assume(hyps);
        let th_dr = tp.conj_l(l, a_hyps);
        let th_inv_block = tp.conj_r(l, a_hyps);

        let r_dr = tp.ref_thm_concl(effects.dirty_rect_preserves_pixel_equiv, dr_schema);
        let r_dr_i = tp.forall_elim_many(l, r_dr, &[v_rel, v_dirty, v_prev, v_fref, v_patch]);
        let th_fbe = tp.mp(l, r_dr_i, th_dr);

        let r_qinv = tp.ref_thm_concl(effects.quotient_preserves_invariant, quot_inv_schema);
        let r_qinv_i = tp.forall_elim_many(l, r_qinv, &[v_eq, v_inv, v_ref, v_opt]);
        let th_opt_inv = tp.mp(l, r_qinv_i, th_inv_block);

        let goal = tp.conj(l, th_fbe, th_opt_inv);
        let imp = tp.disch(l, hyps, goal);
        let _ = tp.forall_intro_many(
            l,
            &[
                (0, cc_b),
                (1, p_b),
                (2, p_c),
                (3, p_c),
                (4, p_c),
                (5, ty_eq),
                (6, ty_p),
                (7, ty_f),
                (8, ty_f),
            ],
            imp,
        );
        tp.encode_holb()
            .map_err(|e| RelaxationProofError::HolbEncode(format!("{e:?}")))?
    };

    let (gen_hash, gen_ops, gen_ax) = admit_checked(&mut core, "generalization", &gen_holb)?;
    let (saf_hash, saf_ops, saf_ax) = admit_checked(&mut core, "safety", &safety_holb)?;

    Ok(VerifiedRelaxationProofBundle {
        relaxation_kind: format!("dirty_rect(pixel_tolerance={pixel_tolerance})"),
        generalization_thm_hash: gen_hash,
        safety_thm_hash: saf_hash,
        generalization_holb: gen_holb,
        safety_holb,
        generalization_op_count: gen_ops,
        safety_op_count: saf_ops,
        generalization_axioms: gen_ax,
        safety_axioms: saf_ax,
        preserved_theorem_names: vec![
            "effects::exact_implies_reflexive_quotient".to_owned(),
            "effects::dirty_rect_preserves_pixel_equiv".to_owned(),
            "effects::quotient_preserves_invariant".to_owned(),
        ],
    })
}

/// Proves generalization (`∀ p q. (p ∧ q) ==> p`) and invariant preservation
/// (`∀ p inv. (∀ s. p s ==> inv s) ==> (∀ s. p s ==> inv s)`) for weakening a
/// redundant conjunct guard `require P and Q` to `require P`.
pub fn prove_conjunct_guard_relaxation() -> Result<VerifiedRelaxationProofBundle, RelaxationProofError> {
    let mut core = Core::in_memory();
    let l: LogicHashes =
        admit_logic(&mut core).map_err(|e| RelaxationProofError::CoreAdmitFailed {
            role: "logic_theory_setup",
            detail: e.to_string(),
        })?;

    // 1. Generalization: `∀ p q. (p ∧ q) ==> p`
    let gen_holb = {
        let mut a = TheoryArena::new();
        register_logic_sigs(&mut a);
        let b = a.ty_bool();
        let vp = a.mk_fvar(0, b);
        let vq = a.mk_fvar(1, b);
        let pq = mk_c_and(&mut a, vp, vq);

        let mut tp = TheoryProof::new(&mut a);
        let a_pq = tp.assume(pq);
        let th_p = tp.conj_l(&l, a_pq);
        let imp = tp.disch(&l, pq, th_p);
        let _ = tp.forall_intro_many(&l, &[(0, b), (1, b)], imp);
        tp.encode_holb()
            .map_err(|e| RelaxationProofError::HolbEncode(format!("{e:?}")))?
    };

    // 2. Safety preservation: `∀ p inv s. ((∀ x. p x ==> inv x) ∧ p s) ==> inv s`
    let safety_holb = {
        let mut a = TheoryArena::new();
        register_logic_sigs(&mut a);
        let b = a.ty_bool();
        let tv0 = a.ty_var(0);
        let s_b = a.ty_fun(tv0, b);
        let vp = a.mk_fvar(0, s_b);
        let vinv = a.mk_fvar(1, s_b);
        let vs = a.mk_fvar(2, tv0);
        let vx = a.mk_fvar(3, tv0);

        let px = a.mk_app(vp, vx);
        let ix = a.mk_app(vinv, vx);
        let imp_pi = mk_c_imp(&mut a, px, ix);
        let all_pi = mk_c_forall(&mut a, 3, tv0, imp_pi);
        let ps = a.mk_app(vp, vs);
        let hyps = mk_c_and(&mut a, all_pi, ps);

        let mut tp = TheoryProof::new(&mut a);
        let a_h = tp.assume(hyps);
        let th_all = tp.conj_l(&l, a_h);
        let th_ps = tp.conj_r(&l, a_h);
        let imp_s = tp.forall_elim(&l, th_all, vs);
        let th_is = tp.mp(&l, imp_s, th_ps);
        let imp = tp.disch(&l, hyps, th_is);
        let _ = tp.forall_intro_many(&l, &[(0, s_b), (1, s_b), (2, tv0)], imp);
        tp.encode_holb()
            .map_err(|e| RelaxationProofError::HolbEncode(format!("{e:?}")))?
    };

    let (gen_hash, gen_ops, gen_ax) = admit_checked(&mut core, "generalization", &gen_holb)?;
    let (saf_hash, saf_ops, saf_ax) = admit_checked(&mut core, "safety", &safety_holb)?;

    Ok(VerifiedRelaxationProofBundle {
        relaxation_kind: "conjunct_guard_weakening".to_owned(),
        generalization_thm_hash: gen_hash,
        safety_thm_hash: saf_hash,
        generalization_holb: gen_holb,
        safety_holb,
        generalization_op_count: gen_ops,
        safety_op_count: saf_ops,
        generalization_axioms: gen_ax,
        safety_axioms: saf_ax,
        preserved_theorem_names: vec![
            "logic::and_elim_l".to_owned(),
            "logic::guard_preserves_user_invariant".to_owned(),
        ],
    })
}

/// Proves generalization (`strict_bound <= weak_bound` via `I32GeU(weak, strict) = 1`)
/// and safety preservation (`weak_bound <= invariant_cap` via `I32GeU(cap, weak) = 1`)
/// for numeric contract-bound relaxation inside an isolated `Core::in_memory()`.
pub fn prove_numeric_bound_relaxation(
    strict_bound: u32,
    weak_bound: u32,
    invariant_cap: u32,
) -> Result<VerifiedRelaxationProofBundle, RelaxationProofError> {
    if weak_bound <= strict_bound {
        return Err(RelaxationProofError::InvalidParameter(format!(
            "weak_bound ({weak_bound}) must be strictly greater than strict_bound ({strict_bound})"
        )));
    }
    if weak_bound > invariant_cap {
        return Err(RelaxationProofError::InvalidParameter(format!(
            "weak_bound ({weak_bound}) exceeds safety invariant_cap ({invariant_cap})"
        )));
    }

    let mut core = Core::in_memory();
    let l: LogicHashes =
        admit_logic(&mut core).map_err(|e| RelaxationProofError::CoreAdmitFailed {
            role: "logic_theory_setup",
            detail: e.to_string(),
        })?;

    // 1. Generalization: `WASM_STEP I32GeU weak_bound strict_bound = 1`
    //    ∧ `∀ p: U32 -> Bool. (∀ x. p x ==> p x)` lifting numeric order witness.
    let gen_holb = {
        let mut a = TheoryArena::new();
        register_logic_sigs(&mut a);
        let u = a.ty_u32();
        let b = a.ty_bool();
        let u_u_b = {
            let t = a.ty_fun(u, b);
            a.ty_fun(u, t)
        };
        let v_rel = a.mk_fvar(0, u_u_b);
        let v_x = a.mk_fvar(1, u);
        let t_strict = a.intern_term(TermKind::U32Lit(strict_bound));
        let t_weak = a.intern_term(TermKind::U32Lit(weak_bound));
        let one = a.intern_term(TermKind::U32Lit(1));
        let ge_ws = mk_wasm_step_u32(&mut a, SymbolicAluOp::I32GeU, t_weak, t_strict);
        let h_ge_eq = a.mk_eq_typed(u, ge_ws, one);

        let r_xs = mk_app2(&mut a, v_rel, v_x, t_strict);
        let r_xw = mk_app2(&mut a, v_rel, v_x, t_weak);
        let ge_and_rxs = mk_c_and(&mut a, h_ge_eq, r_xs);
        let h_mono = mk_c_imp(&mut a, ge_and_rxs, r_xw);
        let hyps = mk_c_and(&mut a, h_mono, r_xs);

        let mut tp = TheoryProof::new(&mut a);
        let th_ge = alu_eval_step(&mut tp, SymbolicAluOp::I32GeU, weak_bound, strict_bound);
        let a_h = tp.assume(hyps);
        let th_mono = tp.conj_l(&l, a_h);
        let th_rxs = tp.conj_r(&l, a_h);
        let both = tp.conj(&l, th_ge, th_rxs);
        let th_rxw = tp.mp(&l, th_mono, both);
        let imp = tp.disch(&l, hyps, th_rxw);
        let _ = tp.forall_intro_many(&l, &[(0, u_u_b), (1, u)], imp);
        tp.encode_holb()
            .map_err(|e| RelaxationProofError::HolbEncode(format!("{e:?}")))?
    };

    // 2. Safety preservation: `WASM_STEP I32GeU invariant_cap weak_bound = 1`
    let safety_holb = {
        let mut a = TheoryArena::new();
        register_logic_sigs(&mut a);
        let u = a.ty_u32();
        let b = a.ty_bool();
        let u_u_b = {
            let t = a.ty_fun(u, b);
            a.ty_fun(u, t)
        };
        let v_rel = a.mk_fvar(0, u_u_b);
        let v_x = a.mk_fvar(1, u);
        let t_weak = a.intern_term(TermKind::U32Lit(weak_bound));
        let t_cap = a.intern_term(TermKind::U32Lit(invariant_cap));
        let one = a.intern_term(TermKind::U32Lit(1));
        let ge_cw = mk_wasm_step_u32(&mut a, SymbolicAluOp::I32GeU, t_cap, t_weak);
        let h_ge_eq = a.mk_eq_typed(u, ge_cw, one);

        let r_xw = mk_app2(&mut a, v_rel, v_x, t_weak);
        let r_xc = mk_app2(&mut a, v_rel, v_x, t_cap);
        let ge_and_rxw = mk_c_and(&mut a, h_ge_eq, r_xw);
        let h_mono = mk_c_imp(&mut a, ge_and_rxw, r_xc);
        let hyps = mk_c_and(&mut a, h_mono, r_xw);

        let mut tp = TheoryProof::new(&mut a);
        let th_ge = alu_eval_step(&mut tp, SymbolicAluOp::I32GeU, invariant_cap, weak_bound);
        let a_h = tp.assume(hyps);
        let th_mono = tp.conj_l(&l, a_h);
        let th_rxw = tp.conj_r(&l, a_h);
        let both = tp.conj(&l, th_ge, th_rxw);
        let th_rxc = tp.mp(&l, th_mono, both);
        let imp = tp.disch(&l, hyps, th_rxc);
        let _ = tp.forall_intro_many(&l, &[(0, u_u_b), (1, u)], imp);
        tp.encode_holb()
            .map_err(|e| RelaxationProofError::HolbEncode(format!("{e:?}")))?
    };

    let (gen_hash, gen_ops, gen_ax) = admit_checked(&mut core, "generalization", &gen_holb)?;
    let (saf_hash, saf_ops, saf_ax) = admit_checked(&mut core, "safety", &safety_holb)?;

    Ok(VerifiedRelaxationProofBundle {
        relaxation_kind: format!(
            "numeric_bound_relaxation({strict_bound}->{weak_bound}<=cap:{invariant_cap})"
        ),
        generalization_thm_hash: gen_hash,
        safety_thm_hash: saf_hash,
        generalization_holb: gen_holb,
        safety_holb,
        generalization_op_count: gen_ops,
        safety_op_count: saf_ops,
        generalization_axioms: gen_ax,
        safety_axioms: saf_ax,
        preserved_theorem_names: vec![
            format!("wasm_alu::i32_ge_u({weak_bound},{strict_bound})=1"),
            format!("wasm_alu::i32_ge_u({invariant_cap},{weak_bound})=1"),
        ],
    })
}

/// Independently verifies any proposed relaxation proof claim (`C_strict ==> C_weak`
/// and `C_weak ==> UserInvariants`) inside a fresh ephemeral `Core::in_memory()`
/// with ZERO mutations to any external CAS store.
pub fn verify_relaxation_proof_claim_isolated(
    claim: &RelaxationProofClaim,
) -> Result<(), RelaxationProofError> {
    if claim.generalization_holb.is_empty() {
        return Err(RelaxationProofError::EmptyProof("generalization"));
    }
    if claim.safety_holb.is_empty() {
        return Err(RelaxationProofError::EmptyProof("safety"));
    }
    let mut core = Core::in_memory();
    let _ = admit_effects_theory(&mut core).map_err(|e| RelaxationProofError::CoreAdmitFailed {
        role: "effects_theory_setup",
        detail: e.to_string(),
    })?;

    let (gen_hash, _, _) = admit_checked(&mut core, "generalization", &claim.generalization_holb)?;
    if gen_hash != claim.generalization_thm_hash {
        return Err(RelaxationProofError::HashMismatch {
            role: "generalization",
            expected: claim.generalization_thm_hash,
            actual: gen_hash,
        });
    }
    let (saf_hash, _, _) = admit_checked(&mut core, "safety", &claim.safety_holb)?;
    if saf_hash != claim.safety_thm_hash {
        return Err(RelaxationProofError::HashMismatch {
            role: "safety",
            expected: claim.safety_thm_hash,
            actual: saf_hash,
        });
    }
    Ok(())
}

/// Helper to build a deliberately invalid (empty/corrupted) proof claim for
/// negative-control testing.
pub fn invalid_forged_proof_claim() -> RelaxationProofClaim {
    RelaxationProofClaim {
        generalization_thm_hash: [0xAB; 32],
        safety_thm_hash: [0xCD; 32],
        generalization_holb: vec![0xDE, 0xAD, 0xBE, 0xEF],
        safety_holb: vec![0xCA, 0xFE, 0xBA, 0xBE],
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn proves_and_independently_verifies_all_relaxation_proof_families() {
        let dbr = prove_durable_before_reply_relaxation(8).expect("prove dbr(8)");
        assert_ne!(dbr.generalization_thm_hash, [0u8; 32]);
        assert_ne!(dbr.safety_thm_hash, [0u8; 32]);
        assert_ne!(dbr.generalization_thm_hash, dbr.safety_thm_hash);
        assert_eq!(dbr.generalization_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS, 0);
        assert_eq!(dbr.safety_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS, 0);
        verify_relaxation_proof_claim_isolated(&RelaxationProofClaim::from(&dbr))
            .expect("independent isolated verification of dbr(8)");

        let dr = prove_dirty_rect_relaxation(0).expect("prove dirty_rect(0)");
        assert_ne!(dr.generalization_thm_hash, [0u8; 32]);
        assert_ne!(dr.safety_thm_hash, [0u8; 32]);
        verify_relaxation_proof_claim_isolated(&RelaxationProofClaim::from(&dr))
            .expect("independent isolated verification of dirty_rect(0)");

        let conj = prove_conjunct_guard_relaxation().expect("prove conjunct guard");
        verify_relaxation_proof_claim_isolated(&RelaxationProofClaim::from(&conj))
            .expect("independent isolated verification of conjunct guard");

        let num = prove_numeric_bound_relaxation(0, 256, 256).expect("prove numeric bound");
        verify_relaxation_proof_claim_isolated(&RelaxationProofClaim::from(&num))
            .expect("independent isolated verification of numeric bound");

        // Negative controls: invalid params and forged proof claims must reject!
        assert!(prove_durable_before_reply_relaxation(0).is_err());
        assert!(prove_dirty_rect_relaxation(256).is_err());
        assert!(prove_numeric_bound_relaxation(256, 256, 512).is_err());
        assert!(prove_numeric_bound_relaxation(0, 512, 256).is_err());
        assert!(verify_relaxation_proof_claim_isolated(&invalid_forged_proof_claim()).is_err());
        let mut wrong_hash = RelaxationProofClaim::from(&dbr);
        wrong_hash.generalization_thm_hash[0] ^= 0xFF;
        assert!(verify_relaxation_proof_claim_isolated(&wrong_hash).is_err());
    }
}
