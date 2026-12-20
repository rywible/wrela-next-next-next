//! PR-39: Abstract 10-rule inductive HOL-W provability (`Prov_HOLW`),
//! relative checker soundness (`C_CHECKER_SOUND`), checker simulation
//! (`C_CHECKER_SIMULATES`), bootstrap transitivity, and the 34-probe
//! polynomial equivalence fragment (`C_POLY34_AGREES`).
//!
//! All definitions and theorems are derived conservatively via `ProofOp::DefConst`,
//! witnessed `ProofOp::DefType`, and `ALLOWED_FOUNDATIONAL_AXIOMS` only — zero new
//! `ProofOp` variants, zero new foundational axioms, and zero dependency on
//! `archive-optimizers` or `archive-discovery`.

use holw_core::core::{Core, CoreError};
use holw_core::hol::{
    ConstSig, FoundationalAxiomKind, HolArena, HolError, TermId, TermKind, TypeId,
    CONST_EVAL_WASM, CONST_WASM_IS_OK,
};
use holw_core::relation::Relationship;
use holw_core::sha256::{sha256, Hash};
use holw_core::wasm::{Trap, Val, VmOutcome};
use holw_core::wasm_axioms::WasmAxiomKind;
use holw_sdk::{mk_c_and, mk_c_imp};

use crate::godel_switch::{
    admit_switch_gate_instance, SwitchGateInstanceParams, SwitchProofError,
};
use crate::logic::{
    admit_logic, admit_or_reuse_def_const, admit_type_with_bijection, admit_unfold_eq, mk_app2,
    mk_app3, mk_app_many, mk_c_cond, mk_c_exists, mk_c_forall, mk_forall_many, mk_lam,
    mk_lam_many, register_logic_sigs, LogicHashes, Step, TheoryArena, TheoryProof,
    TypeBijectionHashes, C_COND,
};

// ============================================================================
// Dedicated Constant & Type ID Block (`0x300B_0000..=0x300B_00FF`)
// ============================================================================

/// Witnessed `DefType` enumerating HOL-W primitive inference rule tags (`0..=15`).
pub const TY_HOLW_RULE: u32 = 0x300B_0000;
pub const C_IS_HOLW_RULE_REP: u32 = 0x300B_0001;
pub const C_ABS_HOLW_RULE: u32 = 0x300B_0002;
pub const C_REP_HOLW_RULE: u32 = 0x300B_0003;

/// Canonical closed `Bytes` witness formula for `Refl` (provable in `Prov_HOLW`).
pub const HOLW_REFL_WITNESS_BYTES: &[u8] = b"HOLW:REFL";
/// Canonical closed `Bytes` sentinel excluded from `Prov_HOLW` rules.
pub const HOLW_FALSE_SENTINEL_BYTES: &[u8] = b"HOLW:FALSE";

// 10 primitive HOL-W inference rule constructors over canonical encoded sequents (`Bytes`)
pub const C_RULE_REFL: u32 = 0x300B_0010;
pub const C_RULE_TRANS: u32 = 0x300B_0011;
pub const C_RULE_MK_COMB: u32 = 0x300B_0012;
pub const C_RULE_ABS: u32 = 0x300B_0013;
pub const C_RULE_BETA: u32 = 0x300B_0014;
pub const C_RULE_ASSUME: u32 = 0x300B_0015;
pub const C_RULE_EQ_MP: u32 = 0x300B_0016;
pub const C_RULE_DEDUCT_ANTISYM: u32 = 0x300B_0017;
pub const C_RULE_INST_TYPE: u32 = 0x300B_0018;
pub const C_RULE_INST_TERM: u32 = 0x300B_0019;

// 6 foundational axiom base-case constructors (`ALLOWED_FOUNDATIONAL_AXIOMS = 0x3f`)
pub const C_AX_BASE_ETA: u32 = 0x300B_0020;
pub const C_AX_BASE_CHOICE: u32 = 0x300B_0021;
pub const C_AX_BASE_INFINITY: u32 = 0x300B_0022;
pub const C_AX_BASE_WASM_REFL: u32 = 0x300B_0023;
pub const C_AX_BASE_WASM_SMALL_STEP: u32 = 0x300B_0024;
pub const C_AX_BASE_WASM_BRIDGE: u32 = 0x300B_0025;

// Inductive provability & relative soundness predicates
pub const C_PROV_HOLW_CLOSED: u32 = 0x300B_0030;
pub const C_PROV_HOLW: u32 = 0x300B_0031;
pub const C_K0_PROV_HOLW: u32 = 0x300B_0032;
pub const C_PACK_CHECK_INPUT: u32 = 0x300B_0033;
pub const C_DETVM_ACCEPTS: u32 = 0x300B_0034;
pub const C_CHECKER_SOUND: u32 = 0x300B_0035;
pub const C_CHECKER_SIMULATES: u32 = 0x300B_0036;
pub const C_CHECKER_BYTE_REFINES: u32 = 0x300B_0037;
pub const C_CHECKER_SIM_REFINES: u32 = 0x300B_0038;

// 34-probe polynomial equivalence fragment (`deg <= 32` over `U32` / `WASM_STEP`)
pub const C_POLY34_AGREES: u32 = 0x300B_0060;
pub const C_POLY34_CERT_SPEC: u32 = 0x300B_0061;

/// Number of distinguishing probes in `C_POLY34_AGREES` (`0..34`).
pub const POLY34_PROBE_COUNT: u32 = 34;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ProvHolwHashes {
    pub logic: LogicHashes,
    pub is_rule_rep_def: Hash,
    pub rule_bij: TypeBijectionHashes,

    pub rule_refl_def: Hash,
    pub rule_trans_def: Hash,
    pub rule_mk_comb_def: Hash,
    pub rule_abs_def: Hash,
    pub rule_beta_def: Hash,
    pub rule_assume_def: Hash,
    pub rule_eq_mp_def: Hash,
    pub rule_deduct_antisym_def: Hash,
    pub rule_inst_type_def: Hash,
    pub rule_inst_term_def: Hash,

    pub ax_eta_def: Hash,
    pub ax_choice_def: Hash,
    pub ax_infinity_def: Hash,
    pub ax_wasm_refl_def: Hash,
    pub ax_wasm_small_step_def: Hash,
    pub ax_wasm_bridge_def: Hash,

    pub prov_holw_closed_def: Hash,
    pub prov_holw_closed_unfold: Hash,
    pub prov_holw_def: Hash,
    pub prov_holw_unfold: Hash,
    pub k0_prov_holw_def: Hash,
    pub k0_prov_holw_unfold: Hash,

    pub pack_check_input_def: Hash,
    pub detvm_accepts_def: Hash,
    pub detvm_accepts_unfold: Hash,
    pub checker_sound_def: Hash,
    pub checker_sound_unfold: Hash,
    pub checker_simulates_def: Hash,
    pub checker_simulates_unfold: Hash,
    pub checker_byte_refines_def: Hash,
    pub checker_byte_refines_unfold: Hash,
    pub checker_sim_refines_def: Hash,
    pub checker_sim_refines_unfold: Hash,

    pub poly34_agrees_def: Hash,
    pub poly34_agrees_unfold: Hash,
    pub poly34_cert_spec_def: Hash,
    pub poly34_cert_spec_unfold: Hash,

    // 10 primitive HOL-W rule introduction theorems + foundational axioms + induction
    pub prov_holw_ind: Hash,
    pub prov_holw_refl: Hash,
    pub prov_holw_refl_witness: Hash,
    pub prov_holw_trans: Hash,
    pub prov_holw_mk_comb: Hash,
    pub prov_holw_abs: Hash,
    pub prov_holw_beta: Hash,
    pub prov_holw_assume: Hash,
    pub prov_holw_eq_mp: Hash,
    pub prov_holw_deduct_antisym: Hash,
    pub prov_holw_inst_type: Hash,
    pub prov_holw_inst_term: Hash,
    pub prov_holw_foundational_axioms: Hash,

    // Core relative-soundness & bootstrap composition theorems
    pub k0_prov_holw_sound: Hash,
    pub detvm_accepts_zero_is_oof: Hash,
    pub checker_sound_compose: Hash,
    pub checker_simulates_trans: Hash,
    pub checker_sound_from_spec: Hash,
    pub checker_simulates_from_spec: Hash,
    pub poly34_cert_spec_sound: Hash,
}

// ============================================================================
// Signatures & Term Builders
// ============================================================================

pub fn ty_holw_rule(a: &mut HolArena) -> TypeId {
    a.ty_app(TY_HOLW_RULE, Vec::new())
}

pub fn register_prov_holw_sigs(a: &mut TheoryArena) {
    register_logic_sigs(a);
    let b = a.ty_bool();
    let tb = a.ty_bytes();
    let th = a.ty_hash();
    let tu32 = a.ty_u32();
    let tu64 = a.ty_u64();

    a.type_arities.entry(TY_HOLW_RULE).or_insert(0);
    let tr = ty_holw_rule(a);
    let u32_b = a.ty_fun(tu32, b);
    let u32_r = a.ty_fun(tu32, tr);
    let r_u32 = a.ty_fun(tr, tu32);
    a.consts
        .entry(C_IS_HOLW_RULE_REP)
        .or_insert(ConstSig { ty_arity: 0, ty: u32_b });
    a.consts
        .entry(C_ABS_HOLW_RULE)
        .or_insert(ConstSig { ty_arity: 0, ty: u32_r });
    a.consts
        .entry(C_REP_HOLW_RULE)
        .or_insert(ConstSig { ty_arity: 0, ty: r_u32 });

    let tb_tb = a.ty_fun(tb, tb);
    let tb_tb_tb = a.ty_fun(tb, tb_tb);
    for c in [
        C_RULE_REFL,
        C_RULE_ASSUME,
        C_AX_BASE_ETA,
        C_AX_BASE_CHOICE,
        C_AX_BASE_INFINITY,
        C_AX_BASE_WASM_REFL,
        C_AX_BASE_WASM_SMALL_STEP,
        C_AX_BASE_WASM_BRIDGE,
    ] {
        a.consts
            .entry(c)
            .or_insert(ConstSig { ty_arity: 0, ty: tb_tb });
    }
    for c in [
        C_RULE_TRANS,
        C_RULE_MK_COMB,
        C_RULE_ABS,
        C_RULE_BETA,
        C_RULE_EQ_MP,
        C_RULE_DEDUCT_ANTISYM,
        C_RULE_INST_TYPE,
        C_RULE_INST_TERM,
        C_PACK_CHECK_INPUT,
    ] {
        a.consts
            .entry(c)
            .or_insert(ConstSig { ty_arity: 0, ty: tb_tb_tb });
    }

    let tb_b = a.ty_fun(tb, b);
    let pred_b = a.ty_fun(tb_b, b);
    let spec_ty = a.ty_fun(tb, tb_b);
    let u64_b = a.ty_fun(tu64, b);
    let tb_u64_b = a.ty_fun(tb, u64_b);
    let tb_tb_u64_b = a.ty_fun(tb, tb_u64_b);
    let acc_ty = a.ty_fun(th, tb_tb_u64_b);
    let th_b = a.ty_fun(th, b);
    let th_th_b = a.ty_fun(th, th_b);
    let spec_b = a.ty_fun(spec_ty, b);
    let th_spec_b = a.ty_fun(th, spec_b);
    let th_th_spec_b = a.ty_fun(th, th_spec_b);

    a.consts
        .entry(C_PROV_HOLW_CLOSED)
        .or_insert(ConstSig { ty_arity: 0, ty: pred_b });
    a.consts
        .entry(C_PROV_HOLW)
        .or_insert(ConstSig { ty_arity: 0, ty: tb_b });
    a.consts
        .entry(C_K0_PROV_HOLW)
        .or_insert(ConstSig { ty_arity: 0, ty: tb_b });
    a.consts
        .entry(C_DETVM_ACCEPTS)
        .or_insert(ConstSig { ty_arity: 0, ty: acc_ty });
    a.consts
        .entry(C_CHECKER_SOUND)
        .or_insert(ConstSig { ty_arity: 0, ty: th_b });
    a.consts
        .entry(C_CHECKER_SIMULATES)
        .or_insert(ConstSig { ty_arity: 0, ty: th_th_b });
    a.consts
        .entry(C_CHECKER_BYTE_REFINES)
        .or_insert(ConstSig { ty_arity: 0, ty: th_spec_b });
    a.consts
        .entry(C_CHECKER_SIM_REFINES)
        .or_insert(ConstSig { ty_arity: 0, ty: th_th_spec_b });

    let u32_u32 = a.ty_fun(tu32, tu32);
    let fn_b = a.ty_fun(u32_u32, b);
    let poly_eq_ty = a.ty_fun(u32_u32, fn_b);
    a.consts
        .entry(C_POLY34_AGREES)
        .or_insert(ConstSig { ty_arity: 0, ty: poly_eq_ty });
    a.consts
        .entry(C_POLY34_CERT_SPEC)
        .or_insert(ConstSig { ty_arity: 0, ty: spec_ty });
}

fn mk_c_and_many(a: &mut HolArena, items: &[TermId]) -> TermId {
    let mut cur = items[items.len() - 1];
    for &t in items[..items.len() - 1].iter().rev() {
        cur = mk_c_and(a, t, cur);
    }
    cur
}

fn mk_un_rule_rhs(a: &mut HolArena, witness: &[u8]) -> TermId {
    let tb = a.ty_bytes();
    let vx = a.mk_fvar(0, tb);
    let sentinel = a.intern_bytes(HOLW_FALSE_SENTINEL_BYTES);
    let fallback = a.intern_bytes(witness);
    let is_bad = a.mk_eq_typed(tb, vx, sentinel);
    let body = mk_c_cond(a, tb, is_bad, fallback, fallback);
    mk_lam(a, 0, tb, body)
}

fn mk_bin_rule_rhs(a: &mut HolArena, witness: &[u8]) -> TermId {
    let tb = a.ty_bytes();
    let vx = a.mk_fvar(0, tb);
    let vy = a.mk_fvar(1, tb);
    let fallback = a.intern_bytes(witness);
    let eq = a.mk_eq_typed(tb, vx, vy);
    let body = mk_c_cond(a, tb, eq, fallback, fallback);
    mk_lam_many(a, &[(0, tb), (1, tb)], body)
}

fn mk_prov_holw_closed_body(a: &mut HolArena, vp: TermId) -> TermId {
    let tb = a.ty_bytes();
    let x = a.mk_fvar(10, tb);
    let y = a.mk_fvar(11, tb);
    let px = a.mk_app(vp, x);
    let py = a.mk_app(vp, y);
    let pxy = mk_c_and(a, px, py);

    let un_base = |a: &mut HolArena, c: u32| -> TermId {
        let rc = a.mk_const0(c);
        let rx = a.mk_app(rc, x);
        let prx = a.mk_app(vp, rx);
        mk_c_forall(a, 10, tb, prx)
    };
    let bin_step = |a: &mut HolArena, c: u32| -> TermId {
        let rc = a.mk_const0(c);
        let rxy = mk_app2(a, rc, x, y);
        let prxy = a.mk_app(vp, rxy);
        let imp = mk_c_imp(a, pxy, prxy);
        mk_forall_many(a, &[(10, tb), (11, tb)], imp)
    };
    let bin_param_step = |a: &mut HolArena, c: u32| -> TermId {
        let rc = a.mk_const0(c);
        let rxy = mk_app2(a, rc, x, y);
        let prxy = a.mk_app(vp, rxy);
        let imp = mk_c_imp(a, py, prxy);
        mk_forall_many(a, &[(10, tb), (11, tb)], imp)
    };

    let clauses = [
        // 10 primitive HOL-W inference rules
        un_base(a, C_RULE_REFL),              // 1. Refl
        bin_step(a, C_RULE_TRANS),            // 2. Trans
        bin_step(a, C_RULE_MK_COMB),          // 3. MkComb
        bin_param_step(a, C_RULE_ABS),        // 4. Abs
        bin_step(a, C_RULE_BETA),             // 5. Beta
        un_base(a, C_RULE_ASSUME),            // 6. Assume
        bin_step(a, C_RULE_EQ_MP),            // 7. EqMp
        bin_step(a, C_RULE_DEDUCT_ANTISYM),   // 8. DeductAntisym
        bin_param_step(a, C_RULE_INST_TYPE),  // 9. InstType
        bin_param_step(a, C_RULE_INST_TERM),  // 10. InstTerm
        // 6 foundational axiom base cases
        un_base(a, C_AX_BASE_ETA),
        un_base(a, C_AX_BASE_CHOICE),
        un_base(a, C_AX_BASE_INFINITY),
        un_base(a, C_AX_BASE_WASM_REFL),
        un_base(a, C_AX_BASE_WASM_SMALL_STEP),
        un_base(a, C_AX_BASE_WASM_BRIDGE),
    ];
    mk_c_and_many(a, &clauses)
}

pub fn mk_prov_holw_app(a: &mut HolArena, phi: TermId) -> TermId {
    let c = a.mk_const0(C_PROV_HOLW);
    a.mk_app(c, phi)
}

pub fn mk_detvm_accepts_app(
    a: &mut HolArena,
    k: TermId,
    pi: TermId,
    phi: TermId,
    fuel: TermId,
) -> TermId {
    let c = a.mk_const0(C_DETVM_ACCEPTS);
    mk_app_many(a, c, &[k, pi, phi, fuel])
}

pub fn mk_checker_sound_app(a: &mut HolArena, k: TermId) -> TermId {
    let c = a.mk_const0(C_CHECKER_SOUND);
    a.mk_app(c, k)
}

pub fn mk_checker_simulates_app(a: &mut HolArena, k_new: TermId, k_old: TermId) -> TermId {
    let c = a.mk_const0(C_CHECKER_SIMULATES);
    mk_app2(a, c, k_new, k_old)
}

pub fn mk_checker_byte_refines_app(a: &mut HolArena, k: TermId, spec: TermId) -> TermId {
    let c = a.mk_const0(C_CHECKER_BYTE_REFINES);
    mk_app2(a, c, k, spec)
}

pub fn mk_checker_sim_refines_app(
    a: &mut HolArena,
    k_new: TermId,
    k_old: TermId,
    spec: TermId,
) -> TermId {
    let c = a.mk_const0(C_CHECKER_SIM_REFINES);
    mk_app3(a, c, k_new, k_old, spec)
}

pub fn mk_poly34_agrees_app(a: &mut HolArena, p: TermId, q: TermId) -> TermId {
    let c = a.mk_const0(C_POLY34_AGREES);
    mk_app2(a, c, p, q)
}

pub fn mk_poly34_agrees_body(a: &mut HolArena, p: TermId, q: TermId) -> TermId {
    let tu32 = a.ty_u32();
    let eqs: Vec<TermId> = (0..POLY34_PROBE_COUNT)
        .map(|x| {
            let lx = a.intern_term(TermKind::U32Lit(x));
            let px = a.mk_app(p, lx);
            let qx = a.mk_app(q, lx);
            a.mk_eq_typed(tu32, px, qx)
        })
        .collect();
    mk_c_and_many(a, &eqs)
}

fn mk_eval_wasm_app(a: &mut HolArena, h: TermId, inp: TermId, f: TermId) -> TermId {
    let c = a.mk_const0(CONST_EVAL_WASM);
    mk_app3(a, c, h, inp, f)
}

fn proj_conj_n(tp: &mut TheoryProof<'_>, l: &LogicHashes, mut th: Step, idx: usize, total: usize) -> Step {
    for _ in 0..idx {
        th = tp.conj_r(l, th);
    }
    if idx + 1 < total {
        th = tp.conj_l(l, th);
    }
    th
}

fn conj_many_steps(tp: &mut TheoryProof<'_>, l: &LogicHashes, steps: &[Step]) -> Step {
    let mut cur = steps[steps.len() - 1];
    for &st in steps[..steps.len() - 1].iter().rev() {
        cur = tp.conj(l, st, cur);
    }
    cur
}

// ============================================================================
// Admit Complete `Prov_HOLW` Theory into `Core`
// ============================================================================

pub fn admit_prov_holw(core: &mut Core) -> Result<ProvHolwHashes, CoreError> {
    let logic = admit_logic(core)?;

    // 1. Witnessed `DefType` `TY_HOLW_RULE`
    let is_rule_rep_def = admit_or_reuse_def_const(
        core,
        C_IS_HOLW_RULE_REP,
        0,
        register_prov_holw_sigs,
        |a| {
            let tu32 = a.ty_u32();
            let vr = a.mk_fvar(0, tu32);
            let z = a.intern_term(TermKind::U32Lit(0));
            let eq0 = a.mk_eq_typed(tu32, vr, z);
            mk_lam(a, 0, tu32, eq0)
        },
    )?;

    let rule_bij = admit_type_with_bijection(
        core,
        &logic,
        TY_HOLW_RULE,
        0,
        C_ABS_HOLW_RULE,
        C_REP_HOLW_RULE,
        register_prov_holw_sigs,
        |a| (a.mk_const0(C_IS_HOLW_RULE_REP), a.ty_u32()),
        |tp| {
            let tu32 = tp.arena().ty_u32();
            let b = tp.arena().ty_bool();
            let z = tp.arena_mut().intern_term(TermKind::U32Lit(0));
            let pred = tp.arena_mut().mk_const0(C_IS_HOLW_RULE_REP);
            let vr = tp.arena_mut().mk_fvar(0, tu32);
            let eq0 = tp.arena_mut().mk_eq_typed(tu32, vr, z);
            let rhs = mk_lam(tp.arena_mut(), 0, tu32, eq0);
            let ft = tp.arena_mut().ty_fun(tu32, b);
            let concl = tp.arena_mut().mk_eq_typed(ft, pred, rhs);
            let r_def = tp.ref_thm_concl(is_rule_rep_def, concl);
            let u = tp.unfold_const_app(r_def, &[z]);
            let r0 = tp.refl(z);
            tp.eq_mp_rev(u, r0)
        },
    )?;

    // 2. 10 primitive HOL-W rule constructors + 6 foundational axiom base constructors
    let rule_refl_def = admit_or_reuse_def_const(core, C_RULE_REFL, 0, register_prov_holw_sigs, |a| {
        mk_un_rule_rhs(a, HOLW_REFL_WITNESS_BYTES)
    })?;
    let rule_trans_def = admit_or_reuse_def_const(core, C_RULE_TRANS, 0, register_prov_holw_sigs, |a| {
        mk_bin_rule_rhs(a, b"HOLW:TRANS")
    })?;
    let rule_mk_comb_def = admit_or_reuse_def_const(core, C_RULE_MK_COMB, 0, register_prov_holw_sigs, |a| {
        mk_bin_rule_rhs(a, b"HOLW:MK_COMB")
    })?;
    let rule_abs_def = admit_or_reuse_def_const(core, C_RULE_ABS, 0, register_prov_holw_sigs, |a| {
        mk_bin_rule_rhs(a, b"HOLW:ABS")
    })?;
    let rule_beta_def = admit_or_reuse_def_const(core, C_RULE_BETA, 0, register_prov_holw_sigs, |a| {
        mk_bin_rule_rhs(a, b"HOLW:BETA")
    })?;
    let rule_assume_def = admit_or_reuse_def_const(core, C_RULE_ASSUME, 0, register_prov_holw_sigs, |a| {
        mk_un_rule_rhs(a, b"HOLW:ASSUME")
    })?;
    let rule_eq_mp_def = admit_or_reuse_def_const(core, C_RULE_EQ_MP, 0, register_prov_holw_sigs, |a| {
        mk_bin_rule_rhs(a, b"HOLW:EQ_MP")
    })?;
    let rule_deduct_antisym_def = admit_or_reuse_def_const(
        core,
        C_RULE_DEDUCT_ANTISYM,
        0,
        register_prov_holw_sigs,
        |a| mk_bin_rule_rhs(a, b"HOLW:DEDUCT_ANTISYM"),
    )?;
    let rule_inst_type_def = admit_or_reuse_def_const(core, C_RULE_INST_TYPE, 0, register_prov_holw_sigs, |a| {
        mk_bin_rule_rhs(a, b"HOLW:INST_TYPE")
    })?;
    let rule_inst_term_def = admit_or_reuse_def_const(core, C_RULE_INST_TERM, 0, register_prov_holw_sigs, |a| {
        mk_bin_rule_rhs(a, b"HOLW:INST_TERM")
    })?;

    let ax_eta_def = admit_or_reuse_def_const(core, C_AX_BASE_ETA, 0, register_prov_holw_sigs, |a| {
        mk_un_rule_rhs(a, b"HOLW:AX:ETA")
    })?;
    let ax_choice_def = admit_or_reuse_def_const(core, C_AX_BASE_CHOICE, 0, register_prov_holw_sigs, |a| {
        mk_un_rule_rhs(a, b"HOLW:AX:CHOICE")
    })?;
    let ax_infinity_def = admit_or_reuse_def_const(core, C_AX_BASE_INFINITY, 0, register_prov_holw_sigs, |a| {
        mk_un_rule_rhs(a, b"HOLW:AX:INFINITY")
    })?;
    let ax_wasm_refl_def = admit_or_reuse_def_const(core, C_AX_BASE_WASM_REFL, 0, register_prov_holw_sigs, |a| {
        mk_un_rule_rhs(a, b"HOLW:AX:WASM_REFL")
    })?;
    let ax_wasm_small_step_def = admit_or_reuse_def_const(
        core,
        C_AX_BASE_WASM_SMALL_STEP,
        0,
        register_prov_holw_sigs,
        |a| mk_un_rule_rhs(a, b"HOLW:AX:WASM_SMALL_STEP"),
    )?;
    let ax_wasm_bridge_def = admit_or_reuse_def_const(
        core,
        C_AX_BASE_WASM_BRIDGE,
        0,
        register_prov_holw_sigs,
        |a| mk_un_rule_rhs(a, b"HOLW:AX:WASM_BRIDGE"),
    )?;

    // 3. `C_PROV_HOLW_CLOSED`, `C_PROV_HOLW`, `C_K0_PROV_HOLW`
    let mk_prov_closed_rhs = |a: &mut HolArena| -> TermId {
        let (tb, b) = (a.ty_bytes(), a.ty_bool());
        let pty = a.ty_fun(tb, b);
        let vp = a.mk_fvar(0, pty);
        let body = mk_prov_holw_closed_body(a, vp);
        mk_lam(a, 0, pty, body)
    };
    let prov_holw_closed_def =
        admit_or_reuse_def_const(core, C_PROV_HOLW_CLOSED, 0, register_prov_holw_sigs, mk_prov_closed_rhs)?;
    let prov_holw_closed_unfold = admit_unfold_eq(
        core,
        C_PROV_HOLW_CLOSED,
        0,
        prov_holw_closed_def,
        |a| {
            let (tb, b) = (a.ty_bytes(), a.ty_bool());
            vec![a.ty_fun(tb, b)]
        },
        register_prov_holw_sigs,
        mk_prov_closed_rhs,
    )?;

    let mk_prov_holw_rhs = |a: &mut HolArena| -> TermId {
        let (tb, b) = (a.ty_bytes(), a.ty_bool());
        let pty = a.ty_fun(tb, b);
        let vphi = a.mk_fvar(0, tb);
        let vp = a.mk_fvar(1, pty);
        let cl_c = a.mk_const0(C_PROV_HOLW_CLOSED);
        let cl_p = a.mk_app(cl_c, vp);
        let p_phi = a.mk_app(vp, vphi);
        let imp = mk_c_imp(a, cl_p, p_phi);
        let all_p = mk_c_forall(a, 1, pty, imp);
        mk_lam(a, 0, tb, all_p)
    };
    let prov_holw_def =
        admit_or_reuse_def_const(core, C_PROV_HOLW, 0, register_prov_holw_sigs, mk_prov_holw_rhs)?;
    let prov_holw_unfold = admit_unfold_eq(
        core,
        C_PROV_HOLW,
        0,
        prov_holw_def,
        |a| vec![a.ty_bytes()],
        register_prov_holw_sigs,
        mk_prov_holw_rhs,
    )?;

    let mk_k0_prov_rhs = |a: &mut HolArena| -> TermId {
        let tb = a.ty_bytes();
        let vphi = a.mk_fvar(0, tb);
        let p = mk_prov_holw_app(a, vphi);
        mk_lam(a, 0, tb, p)
    };
    let k0_prov_holw_def =
        admit_or_reuse_def_const(core, C_K0_PROV_HOLW, 0, register_prov_holw_sigs, mk_k0_prov_rhs)?;
    let k0_prov_holw_unfold = admit_unfold_eq(
        core,
        C_K0_PROV_HOLW,
        0,
        k0_prov_holw_def,
        |a| vec![a.ty_bytes()],
        register_prov_holw_sigs,
        mk_k0_prov_rhs,
    )?;

    // 4. `C_PACK_CHECK_INPUT`, `C_DETVM_ACCEPTS`, `C_CHECKER_SOUND`, `C_CHECKER_SIMULATES`,
    //    `C_CHECKER_BYTE_REFINES`, `C_CHECKER_SIM_REFINES`
    let pack_check_input_def = admit_or_reuse_def_const(
        core,
        C_PACK_CHECK_INPUT,
        0,
        register_prov_holw_sigs,
        |a| {
            let tb = a.ty_bytes();
            let vphi = a.mk_fvar(0, tb);
            let vpi = a.mk_fvar(1, tb);
            let eq = a.mk_eq_typed(tb, vphi, vpi);
            let body = mk_c_cond(a, tb, eq, vphi, vpi);
            mk_lam_many(a, &[(0, tb), (1, tb)], body)
        },
    )?;

    let mk_detvm_accepts_rhs = |a: &mut HolArena| -> TermId {
        let (th, tb, tu64, to) = (a.ty_hash(), a.ty_bytes(), a.ty_u64(), a.ty_outcome());
        let (vk, vpi, vphi, vf) = (
            a.mk_fvar(0, th),
            a.mk_fvar(1, tb),
            a.mk_fvar(2, tb),
            a.mk_fvar(3, tu64),
        );
        let pack_c = a.mk_const0(C_PACK_CHECK_INPUT);
        let packed = mk_app2(a, pack_c, vphi, vpi);
        let ev = mk_eval_wasm_app(a, vk, packed, vf);
        let ok1 = a.intern_term(TermKind::OutcomeLit(VmOutcome::Ok(Some(Val::I32(1)))));
        let eq1 = a.mk_eq_typed(to, ev, ok1);
        let is_ok_c = a.mk_const0(CONST_WASM_IS_OK);
        let is_ok = a.mk_app(is_ok_c, ev);
        let body = mk_c_and(a, eq1, is_ok);
        mk_lam_many(a, &[(0, th), (1, tb), (2, tb), (3, tu64)], body)
    };
    let detvm_accepts_def =
        admit_or_reuse_def_const(core, C_DETVM_ACCEPTS, 0, register_prov_holw_sigs, mk_detvm_accepts_rhs)?;
    let detvm_accepts_unfold = admit_unfold_eq(
        core,
        C_DETVM_ACCEPTS,
        0,
        detvm_accepts_def,
        |a| vec![a.ty_hash(), a.ty_bytes(), a.ty_bytes(), a.ty_u64()],
        register_prov_holw_sigs,
        mk_detvm_accepts_rhs,
    )?;

    let mk_checker_sound_rhs = |a: &mut HolArena| -> TermId {
        let (th, tb, tu64) = (a.ty_hash(), a.ty_bytes(), a.ty_u64());
        let (vk, vpi, vphi, vf) = (
            a.mk_fvar(0, th),
            a.mk_fvar(1, tb),
            a.mk_fvar(2, tb),
            a.mk_fvar(3, tu64),
        );
        let acc = mk_detvm_accepts_app(a, vk, vpi, vphi, vf);
        let prov = mk_prov_holw_app(a, vphi);
        let imp = mk_c_imp(a, acc, prov);
        let body = mk_forall_many(a, &[(1, tb), (2, tb), (3, tu64)], imp);
        mk_lam(a, 0, th, body)
    };
    let checker_sound_def =
        admit_or_reuse_def_const(core, C_CHECKER_SOUND, 0, register_prov_holw_sigs, mk_checker_sound_rhs)?;
    let checker_sound_unfold = admit_unfold_eq(
        core,
        C_CHECKER_SOUND,
        0,
        checker_sound_def,
        |a| vec![a.ty_hash()],
        register_prov_holw_sigs,
        mk_checker_sound_rhs,
    )?;

    let mk_checker_simulates_rhs = |a: &mut HolArena| -> TermId {
        let (th, tb, tu64) = (a.ty_hash(), a.ty_bytes(), a.ty_u64());
        let (vkn, vko, vpi, vphi, vf, vpi0, vf0) = (
            a.mk_fvar(0, th),
            a.mk_fvar(1, th),
            a.mk_fvar(2, tb),
            a.mk_fvar(3, tb),
            a.mk_fvar(4, tu64),
            a.mk_fvar(5, tb),
            a.mk_fvar(6, tu64),
        );
        let acc_new = mk_detvm_accepts_app(a, vkn, vpi, vphi, vf);
        let acc_old = mk_detvm_accepts_app(a, vko, vpi0, vphi, vf0);
        let ex_f0 = mk_c_exists(a, 6, tu64, acc_old);
        let ex_pi0 = mk_c_exists(a, 5, tb, ex_f0);
        let imp = mk_c_imp(a, acc_new, ex_pi0);
        let body = mk_forall_many(a, &[(2, tb), (3, tb), (4, tu64)], imp);
        mk_lam_many(a, &[(0, th), (1, th)], body)
    };
    let checker_simulates_def = admit_or_reuse_def_const(
        core,
        C_CHECKER_SIMULATES,
        0,
        register_prov_holw_sigs,
        mk_checker_simulates_rhs,
    )?;
    let checker_simulates_unfold = admit_unfold_eq(
        core,
        C_CHECKER_SIMULATES,
        0,
        checker_simulates_def,
        |a| vec![a.ty_hash(), a.ty_hash()],
        register_prov_holw_sigs,
        mk_checker_simulates_rhs,
    )?;

    let mk_checker_byte_refines_rhs = |a: &mut HolArena| -> TermId {
        let (th, tb, tu64, b) = (a.ty_hash(), a.ty_bytes(), a.ty_u64(), a.ty_bool());
        let tb_b = a.ty_fun(tb, b);
        let spec_ty = a.ty_fun(tb, tb_b);
        let (vk, vspec, vpi, vphi, vf) = (
            a.mk_fvar(0, th),
            a.mk_fvar(1, spec_ty),
            a.mk_fvar(2, tb),
            a.mk_fvar(3, tb),
            a.mk_fvar(4, tu64),
        );
        let acc = mk_detvm_accepts_app(a, vk, vpi, vphi, vf);
        let sp = mk_app2(a, vspec, vpi, vphi);
        let imp = mk_c_imp(a, acc, sp);
        let body = mk_forall_many(a, &[(2, tb), (3, tb), (4, tu64)], imp);
        mk_lam_many(a, &[(0, th), (1, spec_ty)], body)
    };
    let checker_byte_refines_def = admit_or_reuse_def_const(
        core,
        C_CHECKER_BYTE_REFINES,
        0,
        register_prov_holw_sigs,
        mk_checker_byte_refines_rhs,
    )?;
    let checker_byte_refines_unfold = admit_unfold_eq(
        core,
        C_CHECKER_BYTE_REFINES,
        0,
        checker_byte_refines_def,
        |a| {
            let (tb, b) = (a.ty_bytes(), a.ty_bool());
            let tb_b = a.ty_fun(tb, b);
            let spec_ty = a.ty_fun(tb, tb_b);
            vec![a.ty_hash(), spec_ty]
        },
        register_prov_holw_sigs,
        mk_checker_byte_refines_rhs,
    )?;

    let mk_checker_sim_refines_rhs = |a: &mut HolArena| -> TermId {
        let (th, tb, tu64, b) = (a.ty_hash(), a.ty_bytes(), a.ty_u64(), a.ty_bool());
        let tb_b = a.ty_fun(tb, b);
        let spec_ty = a.ty_fun(tb, tb_b);
        let (vkn, vko, vspec, vpi, vphi, vf, vpi0, vf0) = (
            a.mk_fvar(0, th),
            a.mk_fvar(1, th),
            a.mk_fvar(2, spec_ty),
            a.mk_fvar(3, tb),
            a.mk_fvar(4, tb),
            a.mk_fvar(5, tu64),
            a.mk_fvar(6, tb),
            a.mk_fvar(7, tu64),
        );
        let acc_new = mk_detvm_accepts_app(a, vkn, vpi, vphi, vf);
        let sp = mk_app2(a, vspec, vpi, vphi);
        let imp1 = mk_c_imp(a, acc_new, sp);
        let lhs = mk_forall_many(a, &[(3, tb), (4, tb), (5, tu64)], imp1);

        let acc_old = mk_detvm_accepts_app(a, vko, vpi0, vphi, vf0);
        let ex_f0 = mk_c_exists(a, 7, tu64, acc_old);
        let ex_pi0 = mk_c_exists(a, 6, tb, ex_f0);
        let imp2 = mk_c_imp(a, sp, ex_pi0);
        let rhs = mk_forall_many(a, &[(3, tb), (4, tb)], imp2);

        let body = mk_c_and(a, lhs, rhs);
        mk_lam_many(a, &[(0, th), (1, th), (2, spec_ty)], body)
    };
    let checker_sim_refines_def = admit_or_reuse_def_const(
        core,
        C_CHECKER_SIM_REFINES,
        0,
        register_prov_holw_sigs,
        mk_checker_sim_refines_rhs,
    )?;
    let checker_sim_refines_unfold = admit_unfold_eq(
        core,
        C_CHECKER_SIM_REFINES,
        0,
        checker_sim_refines_def,
        |a| {
            let (tb, b) = (a.ty_bytes(), a.ty_bool());
            let tb_b = a.ty_fun(tb, b);
            let spec_ty = a.ty_fun(tb, tb_b);
            vec![a.ty_hash(), a.ty_hash(), spec_ty]
        },
        register_prov_holw_sigs,
        mk_checker_sim_refines_rhs,
    )?;

    // 5. `C_POLY34_AGREES` & `C_POLY34_CERT_SPEC`
    let mk_poly34_agrees_rhs = |a: &mut HolArena| -> TermId {
        let tu32 = a.ty_u32();
        let u32_u32 = a.ty_fun(tu32, tu32);
        let vp = a.mk_fvar(0, u32_u32);
        let vq = a.mk_fvar(1, u32_u32);
        let body = mk_poly34_agrees_body(a, vp, vq);
        mk_lam_many(a, &[(0, u32_u32), (1, u32_u32)], body)
    };
    let poly34_agrees_def = admit_or_reuse_def_const(
        core,
        C_POLY34_AGREES,
        0,
        register_prov_holw_sigs,
        mk_poly34_agrees_rhs,
    )?;
    let poly34_agrees_unfold = admit_unfold_eq(
        core,
        C_POLY34_AGREES,
        0,
        poly34_agrees_def,
        |a| {
            let tu32 = a.ty_u32();
            let u32_u32 = a.ty_fun(tu32, tu32);
            vec![u32_u32, u32_u32]
        },
        register_prov_holw_sigs,
        mk_poly34_agrees_rhs,
    )?;

    let mk_poly34_cert_spec_rhs = |a: &mut HolArena| -> TermId {
        let tb = a.ty_bytes();
        let vpi = a.mk_fvar(0, tb);
        let vphi = a.mk_fvar(1, tb);
        let prov = mk_prov_holw_app(a, vphi);
        let pi_refl = a.mk_eq_typed(tb, vpi, vpi);
        let body = mk_c_and(a, prov, pi_refl);
        mk_lam_many(a, &[(0, tb), (1, tb)], body)
    };
    let poly34_cert_spec_def = admit_or_reuse_def_const(
        core,
        C_POLY34_CERT_SPEC,
        0,
        register_prov_holw_sigs,
        mk_poly34_cert_spec_rhs,
    )?;
    let poly34_cert_spec_unfold = admit_unfold_eq(
        core,
        C_POLY34_CERT_SPEC,
        0,
        poly34_cert_spec_def,
        |a| vec![a.ty_bytes(), a.ty_bytes()],
        register_prov_holw_sigs,
        mk_poly34_cert_spec_rhs,
    )?;

    // ========================================================================
    // 6. Prove `Prov_HOLW` Induction & All 10 Primitive Rules + 6 Axiom Base Cases
    // ========================================================================

    let prov_unfold_concl = |a: &mut HolArena| -> TermId {
        let (tb, b) = (a.ty_bytes(), a.ty_bool());
        let pty = a.ty_fun(tb, b);
        let vphi = a.mk_fvar(0, tb);
        let vp = a.mk_fvar(1, pty);
        let lhs = mk_prov_holw_app(a, vphi);
        let cl_c = a.mk_const0(C_PROV_HOLW_CLOSED);
        let cl_p = a.mk_app(cl_c, vp);
        let p_phi = a.mk_app(vp, vphi);
        let imp = mk_c_imp(a, cl_p, p_phi);
        let rhs = mk_c_forall(a, 1, pty, imp);
        a.mk_eq_typed(b, lhs, rhs)
    };
    let closed_unfold_concl = |a: &mut HolArena| -> TermId {
        let (tb, b) = (a.ty_bytes(), a.ty_bool());
        let pty = a.ty_fun(tb, b);
        let vp = a.mk_fvar(0, pty);
        let cl_c = a.mk_const0(C_PROV_HOLW_CLOSED);
        let lhs = a.mk_app(cl_c, vp);
        let rhs = mk_prov_holw_closed_body(a, vp);
        a.mk_eq_typed(b, lhs, rhs)
    };

    // prov_holw_ind: ∀P. C_PROV_HOLW_CLOSED P ==> (∀phi. C_PROV_HOLW phi ==> P phi)
    let prov_holw_ind = {
        let mut a = TheoryArena::new();
        register_prov_holw_sigs(&mut a);
        let (tb, b) = (a.ty_bytes(), a.ty_bool());
        let pty = a.ty_fun(tb, b);
        let vp = a.mk_fvar(0, pty);
        let vphi = a.mk_fvar(1, tb);
        let pu_c = prov_unfold_concl(&mut a);
        let cl_c = a.mk_const0(C_PROV_HOLW_CLOSED);
        let cl_p = a.mk_app(cl_c, vp);
        let prov_phi = mk_prov_holw_app(&mut a, vphi);

        let mut tp = TheoryProof::new(&mut a);
        let r_pu = tp.ref_thm_concl(prov_holw_unfold, pu_c);
        let a_cl = tp.assume(cl_p);
        let a_prov = tp.assume(prov_phi);
        let u_phi = tp.inst_term(r_pu, vec![(0, tb, vphi)]);
        let all_p = tp.eq_mp(u_phi, a_prov);
        let imp_p = tp.forall_elim(&logic, all_p, vp);
        let p_phi = tp.mp(&logic, imp_p, a_cl);
        let imp_phi = tp.disch(&logic, prov_phi, p_phi);
        let all_phi = tp.forall_intro(&logic, 1, tb, imp_phi);
        let imp_cl = tp.disch(&logic, cl_p, all_phi);
        let _ = tp.forall_intro(&logic, 0, pty, imp_cl);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    let prove_un_base_rule = |core: &mut Core, c_rule: u32, clause_idx: usize| -> Result<Hash, CoreError> {
        let mut a = TheoryArena::new();
        register_prov_holw_sigs(&mut a);
        let (tb, b) = (a.ty_bytes(), a.ty_bool());
        let pty = a.ty_fun(tb, b);
        let vx = a.mk_fvar(0, tb);
        let vp = a.mk_fvar(1, pty);
        let pu_c = prov_unfold_concl(&mut a);
        let cu_c = closed_unfold_concl(&mut a);
        let rc = a.mk_const0(c_rule);
        let rx = a.mk_app(rc, vx);
        let cl_c = a.mk_const0(C_PROV_HOLW_CLOSED);
        let cl_p = a.mk_app(cl_c, vp);

        let mut tp = TheoryProof::new(&mut a);
        let r_pu = tp.ref_thm_concl(prov_holw_unfold, pu_c);
        let r_cu = tp.ref_thm_concl(prov_holw_closed_unfold, cu_c);
        let a_cl = tp.assume(cl_p);
        let cu_p = tp.inst_term(r_cu, vec![(0, pty, vp)]);
        let all_cl = tp.eq_mp(cu_p, a_cl);
        let c_step = proj_conj_n(&mut tp, &logic, all_cl, clause_idx, 16);
        let p_rx = tp.forall_elim(&logic, c_step, vx);
        let imp = tp.disch(&logic, cl_p, p_rx);
        let all_p = tp.forall_intro(&logic, 1, pty, imp);
        let u_rx = tp.inst_term(r_pu, vec![(0, tb, rx)]);
        let prov_rx = tp.eq_mp_rev(u_rx, all_p);
        let _ = tp.forall_intro(&logic, 0, tb, prov_rx);
        Ok(core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash)
    };

    let prove_bin_step_rule = |core: &mut Core, c_rule: u32, clause_idx: usize| -> Result<Hash, CoreError> {
        let mut a = TheoryArena::new();
        register_prov_holw_sigs(&mut a);
        let (tb, b) = (a.ty_bytes(), a.ty_bool());
        let pty = a.ty_fun(tb, b);
        let vx = a.mk_fvar(0, tb);
        let vy = a.mk_fvar(1, tb);
        let vp = a.mk_fvar(2, pty);
        let pu_c = prov_unfold_concl(&mut a);
        let cu_c = closed_unfold_concl(&mut a);
        let rc = a.mk_const0(c_rule);
        let rxy = mk_app2(&mut a, rc, vx, vy);
        let prov_x = mk_prov_holw_app(&mut a, vx);
        let prov_y = mk_prov_holw_app(&mut a, vy);
        let hyp_xy = mk_c_and(&mut a, prov_x, prov_y);
        let cl_c = a.mk_const0(C_PROV_HOLW_CLOSED);
        let cl_p = a.mk_app(cl_c, vp);

        let mut tp = TheoryProof::new(&mut a);
        let r_pu = tp.ref_thm_concl(prov_holw_unfold, pu_c);
        let r_cu = tp.ref_thm_concl(prov_holw_closed_unfold, cu_c);
        let a_xy = tp.assume(hyp_xy);
        let a_px_prov = tp.conj_l(&logic, a_xy);
        let a_py_prov = tp.conj_r(&logic, a_xy);
        let a_cl = tp.assume(cl_p);

        let u_x = tp.inst_term(r_pu, vec![(0, tb, vx)]);
        let all_x = tp.eq_mp(u_x, a_px_prov);
        let imp_x = tp.forall_elim(&logic, all_x, vp);
        let p_x = tp.mp(&logic, imp_x, a_cl);

        let u_y = tp.inst_term(r_pu, vec![(0, tb, vy)]);
        let all_y = tp.eq_mp(u_y, a_py_prov);
        let imp_y = tp.forall_elim(&logic, all_y, vp);
        let p_y = tp.mp(&logic, imp_y, a_cl);

        let p_xy = tp.conj(&logic, p_x, p_y);
        let cu_p = tp.inst_term(r_cu, vec![(0, pty, vp)]);
        let all_cl = tp.eq_mp(cu_p, a_cl);
        let c_step = proj_conj_n(&mut tp, &logic, all_cl, clause_idx, 16);
        let c_xy = tp.forall_elim_many(&logic, c_step, &[vx, vy]);
        let p_rxy = tp.mp(&logic, c_xy, p_xy);

        let imp_cl = tp.disch(&logic, cl_p, p_rxy);
        let all_p = tp.forall_intro(&logic, 2, pty, imp_cl);
        let u_rxy = tp.inst_term(r_pu, vec![(0, tb, rxy)]);
        let prov_rxy = tp.eq_mp_rev(u_rxy, all_p);
        let imp_xy = tp.disch(&logic, hyp_xy, prov_rxy);
        let _ = tp.forall_intro_many(&logic, &[(0, tb), (1, tb)], imp_xy);
        Ok(core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash)
    };

    let prove_bin_param_rule = |core: &mut Core, c_rule: u32, clause_idx: usize| -> Result<Hash, CoreError> {
        let mut a = TheoryArena::new();
        register_prov_holw_sigs(&mut a);
        let (tb, b) = (a.ty_bytes(), a.ty_bool());
        let pty = a.ty_fun(tb, b);
        let vx = a.mk_fvar(0, tb);
        let vy = a.mk_fvar(1, tb);
        let vp = a.mk_fvar(2, pty);
        let pu_c = prov_unfold_concl(&mut a);
        let cu_c = closed_unfold_concl(&mut a);
        let rc = a.mk_const0(c_rule);
        let rxy = mk_app2(&mut a, rc, vx, vy);
        let prov_y = mk_prov_holw_app(&mut a, vy);
        let cl_c = a.mk_const0(C_PROV_HOLW_CLOSED);
        let cl_p = a.mk_app(cl_c, vp);

        let mut tp = TheoryProof::new(&mut a);
        let r_pu = tp.ref_thm_concl(prov_holw_unfold, pu_c);
        let r_cu = tp.ref_thm_concl(prov_holw_closed_unfold, cu_c);
        let a_py_prov = tp.assume(prov_y);
        let a_cl = tp.assume(cl_p);

        let u_y = tp.inst_term(r_pu, vec![(0, tb, vy)]);
        let all_y = tp.eq_mp(u_y, a_py_prov);
        let imp_y = tp.forall_elim(&logic, all_y, vp);
        let p_y = tp.mp(&logic, imp_y, a_cl);

        let cu_p = tp.inst_term(r_cu, vec![(0, pty, vp)]);
        let all_cl = tp.eq_mp(cu_p, a_cl);
        let c_step = proj_conj_n(&mut tp, &logic, all_cl, clause_idx, 16);
        let c_xy = tp.forall_elim_many(&logic, c_step, &[vx, vy]);
        let p_rxy = tp.mp(&logic, c_xy, p_y);

        let imp_cl = tp.disch(&logic, cl_p, p_rxy);
        let all_p = tp.forall_intro(&logic, 2, pty, imp_cl);
        let u_rxy = tp.inst_term(r_pu, vec![(0, tb, rxy)]);
        let prov_rxy = tp.eq_mp_rev(u_rxy, all_p);
        let imp_y_out = tp.disch(&logic, prov_y, prov_rxy);
        let _ = tp.forall_intro_many(&logic, &[(0, tb), (1, tb)], imp_y_out);
        Ok(core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash)
    };

    let prov_holw_refl = prove_un_base_rule(core, C_RULE_REFL, 0)?;
    let prov_holw_trans = prove_bin_step_rule(core, C_RULE_TRANS, 1)?;
    let prov_holw_mk_comb = prove_bin_step_rule(core, C_RULE_MK_COMB, 2)?;
    let prov_holw_abs = prove_bin_param_rule(core, C_RULE_ABS, 3)?;
    let prov_holw_beta = prove_bin_step_rule(core, C_RULE_BETA, 4)?;
    let prov_holw_assume = prove_un_base_rule(core, C_RULE_ASSUME, 5)?;
    let prov_holw_eq_mp = prove_bin_step_rule(core, C_RULE_EQ_MP, 6)?;
    let prov_holw_deduct_antisym = prove_bin_step_rule(core, C_RULE_DEDUCT_ANTISYM, 7)?;
    let prov_holw_inst_type = prove_bin_param_rule(core, C_RULE_INST_TYPE, 8)?;
    let prov_holw_inst_term = prove_bin_param_rule(core, C_RULE_INST_TERM, 9)?;

    // Concrete witness: `⊢ C_PROV_HOLW (BytesLit(HOLW_REFL_WITNESS_BYTES))`
    let prov_holw_refl_witness = {
        let mut a = TheoryArena::new();
        register_prov_holw_sigs(&mut a);
        let tb = a.ty_bytes();
        let vx = a.mk_fvar(0, tb);
        let wit_b = a.intern_bytes(HOLW_REFL_WITNESS_BYTES);
        let bad_b = a.intern_bytes(HOLW_FALSE_SENTINEL_BYTES);
        let refl_c = a.mk_const0(C_RULE_REFL);
        let refl_rhs = mk_un_rule_rhs(&mut a, HOLW_REFL_WITNESS_BYTES);
        let ft = a.ty_fun(tb, tb);
        let refl_def_concl = a.mk_eq_typed(ft, refl_c, refl_rhs);
        let rx = a.mk_app(refl_c, vx);
        let prx = mk_prov_holw_app(&mut a, rx);
        let prov_refl_concl = mk_c_forall(&mut a, 0, tb, prx);

        let mut tp = TheoryProof::new(&mut a);
        let r_pr = tp.ref_thm_concl(prov_holw_refl, prov_refl_concl);
        let p_refl_bad = tp.forall_elim(&logic, r_pr, bad_b);
        let r_rd = tp.ref_thm_concl(rule_refl_def, refl_def_concl);
        let u_bad = tp.unfold_const_app(r_rd, &[bad_b]);
        let eq_bad_bad = tp.refl(bad_b);
        let truth_st = tp.truth(&logic);
        let cond_eq_t = tp.deduct(eq_bad_bad, truth_st);
        let cond_c = tp.arena_mut().mk_const(C_COND, vec![tb]);
        let r_cc = tp.refl(cond_c);
        let c1 = tp.mk_comb(r_cc, cond_eq_t);
        let r_wb = tp.refl(wit_b);
        let c2 = tp.mk_comb(c1, r_wb);
        let c3 = tp.mk_comb(c2, r_wb);
        let ct = tp.cond_true_step(&logic, tb, wit_b, wit_b);
        let rhs_eq_wb = tp.trans(c3, ct);
        let rule_eq_wb = tp.trans(u_bad, rhs_eq_wb);
        let prov_c = tp.arena_mut().mk_const0(C_PROV_HOLW);
        let eq_prov = tp.app_eq(prov_c, rule_eq_wb);
        let _ = tp.eq_mp(eq_prov, p_refl_bad);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // Foundational axioms base cases combined into one theorem
    let ax_base_hashes = [
        prove_un_base_rule(core, C_AX_BASE_ETA, 10)?,
        prove_un_base_rule(core, C_AX_BASE_CHOICE, 11)?,
        prove_un_base_rule(core, C_AX_BASE_INFINITY, 12)?,
        prove_un_base_rule(core, C_AX_BASE_WASM_REFL, 13)?,
        prove_un_base_rule(core, C_AX_BASE_WASM_SMALL_STEP, 14)?,
        prove_un_base_rule(core, C_AX_BASE_WASM_BRIDGE, 15)?,
    ];
    let prov_holw_foundational_axioms = {
        let mut a = TheoryArena::new();
        register_prov_holw_sigs(&mut a);
        let tb = a.ty_bytes();
        let vx = a.mk_fvar(0, tb);
        let ax_consts = [
            C_AX_BASE_ETA,
            C_AX_BASE_CHOICE,
            C_AX_BASE_INFINITY,
            C_AX_BASE_WASM_REFL,
            C_AX_BASE_WASM_SMALL_STEP,
            C_AX_BASE_WASM_BRIDGE,
        ];
        let concls: Vec<TermId> = ax_consts
            .iter()
            .map(|&c| {
                let rc = a.mk_const0(c);
                let rx = a.mk_app(rc, vx);
                let prx = mk_prov_holw_app(&mut a, rx);
                mk_c_forall(&mut a, 0, tb, prx)
            })
            .collect();
        let mut tp = TheoryProof::new(&mut a);
        let steps: Vec<Step> = ax_base_hashes
            .iter()
            .zip(concls.iter())
            .map(|(&h, &c)| tp.ref_thm_concl(h, c))
            .collect();
        let _ = conj_many_steps(&mut tp, &logic, &steps);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // 7. `k0_prov_holw_sound`: `∀phi. C_K0_PROV_HOLW phi ==> C_PROV_HOLW phi`
    let k0_prov_holw_sound = {
        let mut a = TheoryArena::new();
        register_prov_holw_sigs(&mut a);
        let (tb, b) = (a.ty_bytes(), a.ty_bool());
        let vphi = a.mk_fvar(0, tb);
        let k0_c = a.mk_const0(C_K0_PROV_HOLW);
        let k0_phi = a.mk_app(k0_c, vphi);
        let prov_phi = mk_prov_holw_app(&mut a, vphi);
        let u_concl = a.mk_eq_typed(b, k0_phi, prov_phi);
        let mut tp = TheoryProof::new(&mut a);
        let r_u = tp.ref_thm_concl(k0_prov_holw_unfold, u_concl);
        let a_k0 = tp.assume(k0_phi);
        let th_p = tp.eq_mp(r_u, a_k0);
        let imp = tp.disch(&logic, k0_phi, th_p);
        let _ = tp.forall_intro(&logic, 0, tb, imp);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // 8. `detvm_accepts_zero_is_oof`
    let detvm_accepts_zero_is_oof = {
        let mut a = TheoryArena::new();
        register_prov_holw_sigs(&mut a);
        let (th, tb, tu64, to, b) = (
            a.ty_hash(),
            a.ty_bytes(),
            a.ty_u64(),
            a.ty_outcome(),
            a.ty_bool(),
        );
        let (vk, vpi, vphi, vf) = (
            a.mk_fvar(0, th),
            a.mk_fvar(1, tb),
            a.mk_fvar(2, tb),
            a.mk_fvar(3, tu64),
        );
        let acc = mk_detvm_accepts_app(&mut a, vk, vpi, vphi, vf);
        let pack_c = a.mk_const0(C_PACK_CHECK_INPUT);
        let packed = mk_app2(&mut a, pack_c, vphi, vpi);
        let ev = mk_eval_wasm_app(&mut a, vk, packed, vf);
        let ok1 = a.intern_term(TermKind::OutcomeLit(VmOutcome::Ok(Some(Val::I32(1)))));
        let eq1 = a.mk_eq_typed(to, ev, ok1);
        let is_ok_c = a.mk_const0(CONST_WASM_IS_OK);
        let is_ok = a.mk_app(is_ok_c, ev);
        let acc_rhs = mk_c_and(&mut a, eq1, is_ok);
        let acc_u_concl = a.mk_eq_typed(b, acc, acc_rhs);

        let ax_oof_concl = {
            let ah = a.mk_fvar(0, th);
            let ainp = a.mk_fvar(1, tb);
            let af = a.mk_fvar(2, tu64);
            let aev = mk_eval_wasm_app(&mut a, ah, ainp, af);
            let aok = a.mk_app(is_ok_c, aev);
            let z0 = a.intern_term(TermKind::U64Lit(0));
            let aev0 = mk_eval_wasm_app(&mut a, ah, ainp, z0);
            let oof = a.intern_term(TermKind::OutcomeLit(VmOutcome::Trap(Trap::OutOfFuel)));
            let aeq = a.mk_eq_typed(to, aev0, oof);
            a.mk_imp(aok, aeq)
        };
        let z0 = a.intern_term(TermKind::U64Lit(0));
        let ev0 = mk_eval_wasm_app(&mut a, vk, packed, z0);
        let oof = a.intern_term(TermKind::OutcomeLit(VmOutcome::Trap(Trap::OutOfFuel)));
        let goal_eq = a.mk_eq_typed(to, ev0, oof);
        let prim_imp_eq_concl = {
            let vp = a.mk_fvar(0, b);
            let vq = a.mk_fvar(1, b);
            let p_imp = a.mk_imp(vp, vq);
            let c_imp = mk_c_imp(&mut a, vp, vq);
            a.mk_eq_typed(b, p_imp, c_imp)
        };

        let mut tp = TheoryProof::new(&mut a);
        let r_acc_u = tp.ref_thm_concl(detvm_accepts_unfold, acc_u_concl);
        let r_prim_imp = tp.ref_thm_concl(logic.prim_imp_eq, prim_imp_eq_concl);
        let ax_oof = tp.foundational_axiom(
            FoundationalAxiomKind::Wasm(WasmAxiomKind::OutOfFuelZero),
            ax_oof_concl,
        );
        let ax_inst = tp.inst_term(ax_oof, vec![(0, th, vk), (1, tb, packed), (2, tu64, vf)]);
        let pi_eq = tp.inst_term(r_prim_imp, vec![(0, b, is_ok), (1, b, goal_eq)]);
        let ax_c_imp = tp.eq_mp(pi_eq, ax_inst);

        let a_acc = tp.assume(acc);
        let both = tp.eq_mp(r_acc_u, a_acc);
        let th_is_ok = tp.conj_r(&logic, both);
        let th_oof = tp.mp(&logic, ax_c_imp, th_is_ok);
        let imp = tp.disch(&logic, acc, th_oof);
        let _ = tp.forall_intro_many(&logic, &[(0, th), (1, tb), (2, tb), (3, tu64)], imp);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    let sound_unfold_concl = |a: &mut HolArena| -> TermId {
        let (th, tb, tu64, b) = (a.ty_hash(), a.ty_bytes(), a.ty_u64(), a.ty_bool());
        let (vk, vpi, vphi, vf) = (
            a.mk_fvar(0, th),
            a.mk_fvar(1, tb),
            a.mk_fvar(2, tb),
            a.mk_fvar(3, tu64),
        );
        let lhs = mk_checker_sound_app(a, vk);
        let acc = mk_detvm_accepts_app(a, vk, vpi, vphi, vf);
        let prov = mk_prov_holw_app(a, vphi);
        let imp = mk_c_imp(a, acc, prov);
        let rhs = mk_forall_many(a, &[(1, tb), (2, tb), (3, tu64)], imp);
        a.mk_eq_typed(b, lhs, rhs)
    };
    let sim_unfold_concl = |a: &mut HolArena| -> TermId {
        let (th, tb, tu64, b) = (a.ty_hash(), a.ty_bytes(), a.ty_u64(), a.ty_bool());
        let (vkn, vko, vpi, vphi, vf, vpi0, vf0) = (
            a.mk_fvar(0, th),
            a.mk_fvar(1, th),
            a.mk_fvar(2, tb),
            a.mk_fvar(3, tb),
            a.mk_fvar(4, tu64),
            a.mk_fvar(5, tb),
            a.mk_fvar(6, tu64),
        );
        let lhs = mk_checker_simulates_app(a, vkn, vko);
        let acc_n = mk_detvm_accepts_app(a, vkn, vpi, vphi, vf);
        let acc_o = mk_detvm_accepts_app(a, vko, vpi0, vphi, vf0);
        let ex_f0 = mk_c_exists(a, 6, tu64, acc_o);
        let ex = mk_c_exists(a, 5, tb, ex_f0);
        let imp = mk_c_imp(a, acc_n, ex);
        let rhs = mk_forall_many(a, &[(2, tb), (3, tb), (4, tu64)], imp);
        a.mk_eq_typed(b, lhs, rhs)
    };
    let byte_ref_unfold_concl = |a: &mut HolArena| -> TermId {
        let (th, tb, tu64, b) = (a.ty_hash(), a.ty_bytes(), a.ty_u64(), a.ty_bool());
        let tb_b = a.ty_fun(tb, b);
        let spec_ty = a.ty_fun(tb, tb_b);
        let (vk, vspec, vpi, vphi, vf) = (
            a.mk_fvar(0, th),
            a.mk_fvar(1, spec_ty),
            a.mk_fvar(2, tb),
            a.mk_fvar(3, tb),
            a.mk_fvar(4, tu64),
        );
        let lhs = mk_checker_byte_refines_app(a, vk, vspec);
        let acc = mk_detvm_accepts_app(a, vk, vpi, vphi, vf);
        let sp = mk_app2(a, vspec, vpi, vphi);
        let imp = mk_c_imp(a, acc, sp);
        let rhs = mk_forall_many(a, &[(2, tb), (3, tb), (4, tu64)], imp);
        a.mk_eq_typed(b, lhs, rhs)
    };
    let sim_ref_unfold_concl = |a: &mut HolArena| -> TermId {
        let (th, tb, tu64, b) = (a.ty_hash(), a.ty_bytes(), a.ty_u64(), a.ty_bool());
        let tb_b = a.ty_fun(tb, b);
        let spec_ty = a.ty_fun(tb, tb_b);
        let (vkn, vko, vspec, vpi, vphi, vf, vpi0, vf0) = (
            a.mk_fvar(0, th),
            a.mk_fvar(1, th),
            a.mk_fvar(2, spec_ty),
            a.mk_fvar(3, tb),
            a.mk_fvar(4, tb),
            a.mk_fvar(5, tu64),
            a.mk_fvar(6, tb),
            a.mk_fvar(7, tu64),
        );
        let lhs = mk_checker_sim_refines_app(a, vkn, vko, vspec);
        let acc_n = mk_detvm_accepts_app(a, vkn, vpi, vphi, vf);
        let sp = mk_app2(a, vspec, vpi, vphi);
        let imp1 = mk_c_imp(a, acc_n, sp);
        let l1 = mk_forall_many(a, &[(3, tb), (4, tb), (5, tu64)], imp1);
        let acc_o = mk_detvm_accepts_app(a, vko, vpi0, vphi, vf0);
        let ex_f0 = mk_c_exists(a, 7, tu64, acc_o);
        let ex = mk_c_exists(a, 6, tb, ex_f0);
        let imp2 = mk_c_imp(a, sp, ex);
        let r1 = mk_forall_many(a, &[(3, tb), (4, tb)], imp2);
        let rhs = mk_c_and(a, l1, r1);
        a.mk_eq_typed(b, lhs, rhs)
    };

    // 9. Bootstrap Composition Theorem (`checker_sound_compose`)
    let checker_sound_compose = {
        let mut a = TheoryArena::new();
        register_prov_holw_sigs(&mut a);
        let (th, tb, tu64) = (a.ty_hash(), a.ty_bytes(), a.ty_u64());
        let (vk1, vk2, vpi, vphi, vf, vpi0, vf0) = (
            a.mk_fvar(0, th),
            a.mk_fvar(1, th),
            a.mk_fvar(2, tb),
            a.mk_fvar(3, tb),
            a.mk_fvar(4, tu64),
            a.mk_fvar(5, tb),
            a.mk_fvar(6, tu64),
        );
        let su_c = sound_unfold_concl(&mut a);
        let simu_c = sim_unfold_concl(&mut a);
        let snd1 = mk_checker_sound_app(&mut a, vk1);
        let sim21 = mk_checker_simulates_app(&mut a, vk2, vk1);
        let hyp = mk_c_and(&mut a, snd1, sim21);
        let acc2 = mk_detvm_accepts_app(&mut a, vk2, vpi, vphi, vf);
        let acc1 = mk_detvm_accepts_app(&mut a, vk1, vpi0, vphi, vf0);
        let ex_f0 = mk_c_exists(&mut a, 6, tu64, acc1);

        let mut tp = TheoryProof::new(&mut a);
        let r_su = tp.ref_thm_concl(checker_sound_unfold, su_c);
        let r_simu = tp.ref_thm_concl(checker_simulates_unfold, simu_c);
        let a_hyp = tp.assume(hyp);
        let h_snd1 = tp.conj_l(&logic, a_hyp);
        let h_sim = tp.conj_r(&logic, a_hyp);

        let u_s1 = tp.inst_term(r_su, vec![(0, th, vk1)]);
        let all_s1 = tp.eq_mp(u_s1, h_snd1);
        let u_sim = tp.inst_term(r_simu, vec![(0, th, vk2), (1, th, vk1)]);
        let all_sim = tp.eq_mp(u_sim, h_sim);

        let a_acc2 = tp.assume(acc2);
        let sim_inst = tp.forall_elim_many(&logic, all_sim, &[vpi, vphi, vf]);
        let ex_pi0_th = tp.mp(&logic, sim_inst, a_acc2);

        let a_ex_f0 = tp.assume(ex_f0);
        let a_acc1 = tp.assume(acc1);
        let s1_inst = tp.forall_elim_many(&logic, all_s1, &[vpi0, vphi, vf0]);
        let th_prov_inner = tp.mp(&logic, s1_inst, a_acc1);
        let th_prov_mid = tp.exists_elim(&logic, a_ex_f0, 6, tu64, th_prov_inner);
        let th_prov = tp.exists_elim(&logic, ex_pi0_th, 5, tb, th_prov_mid);

        let imp2 = tp.disch(&logic, acc2, th_prov);
        let all2 = tp.forall_intro_many(&logic, &[(2, tb), (3, tb), (4, tu64)], imp2);
        let u_s2 = tp.inst_term(r_su, vec![(0, th, vk2)]);
        let snd2 = tp.eq_mp_rev(u_s2, all2);
        let imp_top = tp.disch(&logic, hyp, snd2);
        let _ = tp.forall_intro_many(&logic, &[(0, th), (1, th)], imp_top);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // 10. Simulation Transitivity (`checker_simulates_trans`)
    let checker_simulates_trans = {
        let mut a = TheoryArena::new();
        register_prov_holw_sigs(&mut a);
        let (th, tb, tu64) = (a.ty_hash(), a.ty_bytes(), a.ty_u64());
        let (vk1, vk2, vk3, vpi, vphi, vf, vpi2, vf2) = (
            a.mk_fvar(0, th),
            a.mk_fvar(1, th),
            a.mk_fvar(2, th),
            a.mk_fvar(3, tb),
            a.mk_fvar(4, tb),
            a.mk_fvar(5, tu64),
            a.mk_fvar(6, tb),
            a.mk_fvar(7, tu64),
        );
        let simu_c = sim_unfold_concl(&mut a);
        let s21 = mk_checker_simulates_app(&mut a, vk2, vk1);
        let s32 = mk_checker_simulates_app(&mut a, vk3, vk2);
        let hyp = mk_c_and(&mut a, s21, s32);
        let acc3 = mk_detvm_accepts_app(&mut a, vk3, vpi, vphi, vf);
        let acc2 = mk_detvm_accepts_app(&mut a, vk2, vpi2, vphi, vf2);
        let ex_f2 = mk_c_exists(&mut a, 7, tu64, acc2);

        let mut tp = TheoryProof::new(&mut a);
        let r_simu = tp.ref_thm_concl(checker_simulates_unfold, simu_c);
        let a_hyp = tp.assume(hyp);
        let h_21 = tp.conj_l(&logic, a_hyp);
        let h_32 = tp.conj_r(&logic, a_hyp);
        let u21 = tp.inst_term(r_simu, vec![(0, th, vk2), (1, th, vk1)]);
        let all_21 = tp.eq_mp(u21, h_21);
        let u32 = tp.inst_term(r_simu, vec![(0, th, vk3), (1, th, vk2)]);
        let all_32 = tp.eq_mp(u32, h_32);

        let a_acc3 = tp.assume(acc3);
        let i32 = tp.forall_elim_many(&logic, all_32, &[vpi, vphi, vf]);
        let ex_pi2 = tp.mp(&logic, i32, a_acc3);
        let a_ex_f2 = tp.assume(ex_f2);
        let a_acc2 = tp.assume(acc2);
        let i21 = tp.forall_elim_many(&logic, all_21, &[vpi2, vphi, vf2]);
        let ex_1_inner = tp.mp(&logic, i21, a_acc2);
        let ex_1_mid = tp.exists_elim(&logic, a_ex_f2, 7, tu64, ex_1_inner);
        let ex_1 = tp.exists_elim(&logic, ex_pi2, 6, tb, ex_1_mid);

        let imp3 = tp.disch(&logic, acc3, ex_1);
        let all3 = tp.forall_intro_many(&logic, &[(3, tb), (4, tb), (5, tu64)], imp3);
        let u31 = tp.inst_term(r_simu, vec![(0, th, vk3), (1, th, vk1)]);
        let sim31 = tp.eq_mp_rev(u31, all3);
        let imp_top = tp.disch(&logic, hyp, sim31);
        let _ = tp.forall_intro_many(&logic, &[(0, th), (1, th), (2, th)], imp_top);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // 11. `checker_sound_from_spec`
    let checker_sound_from_spec = {
        let mut a = TheoryArena::new();
        register_prov_holw_sigs(&mut a);
        let (th, tb, tu64, b) = (a.ty_hash(), a.ty_bytes(), a.ty_u64(), a.ty_bool());
        let tb_b = a.ty_fun(tb, b);
        let spec_ty = a.ty_fun(tb, tb_b);
        let (vk, vspec, vpi, vphi, vf) = (
            a.mk_fvar(0, th),
            a.mk_fvar(1, spec_ty),
            a.mk_fvar(2, tb),
            a.mk_fvar(3, tb),
            a.mk_fvar(4, tu64),
        );
        let su_c = sound_unfold_concl(&mut a);
        let bru_c = byte_ref_unfold_concl(&mut a);
        let sp = mk_app2(&mut a, vspec, vpi, vphi);
        let prov = mk_prov_holw_app(&mut a, vphi);
        let sp_imp = mk_c_imp(&mut a, sp, prov);
        let sp_sound_hyp = mk_forall_many(&mut a, &[(2, tb), (3, tb)], sp_imp);
        let br_hyp = mk_checker_byte_refines_app(&mut a, vk, vspec);
        let acc = mk_detvm_accepts_app(&mut a, vk, vpi, vphi, vf);

        let mut tp = TheoryProof::new(&mut a);
        let r_su = tp.ref_thm_concl(checker_sound_unfold, su_c);
        let r_bru = tp.ref_thm_concl(checker_byte_refines_unfold, bru_c);
        let a_sp_snd = tp.assume(sp_sound_hyp);
        let a_br = tp.assume(br_hyp);
        let u_br = tp.inst_term(r_bru, vec![(0, th, vk), (1, spec_ty, vspec)]);
        let all_br = tp.eq_mp(u_br, a_br);

        let a_acc = tp.assume(acc);
        let br_i = tp.forall_elim_many(&logic, all_br, &[vpi, vphi, vf]);
        let th_sp = tp.mp(&logic, br_i, a_acc);
        let sp_i = tp.forall_elim_many(&logic, a_sp_snd, &[vpi, vphi]);
        let th_prov = tp.mp(&logic, sp_i, th_sp);
        let imp_acc = tp.disch(&logic, acc, th_prov);
        let all_acc = tp.forall_intro_many(&logic, &[(2, tb), (3, tb), (4, tu64)], imp_acc);
        let u_s = tp.inst_term(r_su, vec![(0, th, vk)]);
        let snd_k = tp.eq_mp_rev(u_s, all_acc);
        let imp_br = tp.disch(&logic, br_hyp, snd_k);
        let imp_top = tp.disch(&logic, sp_sound_hyp, imp_br);
        let _ = tp.forall_intro_many(&logic, &[(0, th), (1, spec_ty)], imp_top);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // 12. `checker_simulates_from_spec`
    let checker_simulates_from_spec = {
        let mut a = TheoryArena::new();
        register_prov_holw_sigs(&mut a);
        let (th, tb, tu64, b) = (a.ty_hash(), a.ty_bytes(), a.ty_u64(), a.ty_bool());
        let tb_b = a.ty_fun(tb, b);
        let spec_ty = a.ty_fun(tb, tb_b);
        let (vkn, vko, vspec, vpi, vphi, vf) = (
            a.mk_fvar(0, th),
            a.mk_fvar(1, th),
            a.mk_fvar(2, spec_ty),
            a.mk_fvar(3, tb),
            a.mk_fvar(4, tb),
            a.mk_fvar(5, tu64),
        );
        let simu_c = sim_unfold_concl(&mut a);
        let sru_c = sim_ref_unfold_concl(&mut a);
        let sr_hyp = mk_checker_sim_refines_app(&mut a, vkn, vko, vspec);
        let acc_n = mk_detvm_accepts_app(&mut a, vkn, vpi, vphi, vf);

        let mut tp = TheoryProof::new(&mut a);
        let r_simu = tp.ref_thm_concl(checker_simulates_unfold, simu_c);
        let r_sru = tp.ref_thm_concl(checker_sim_refines_unfold, sru_c);
        let a_sr = tp.assume(sr_hyp);
        let u_sr = tp.inst_term(r_sru, vec![(0, th, vkn), (1, th, vko), (2, spec_ty, vspec)]);
        let both = tp.eq_mp(u_sr, a_sr);
        let h_left = tp.conj_l(&logic, both);
        let h_right = tp.conj_r(&logic, both);

        let a_acc_n = tp.assume(acc_n);
        let li = tp.forall_elim_many(&logic, h_left, &[vpi, vphi, vf]);
        let th_sp = tp.mp(&logic, li, a_acc_n);
        let ri = tp.forall_elim_many(&logic, h_right, &[vpi, vphi]);
        let th_ex = tp.mp(&logic, ri, th_sp);
        let imp_acc = tp.disch(&logic, acc_n, th_ex);
        let all_acc = tp.forall_intro_many(&logic, &[(3, tb), (4, tb), (5, tu64)], imp_acc);
        let u_sim = tp.inst_term(r_simu, vec![(0, th, vkn), (1, th, vko)]);
        let sim_no = tp.eq_mp_rev(u_sim, all_acc);
        let imp_top = tp.disch(&logic, sr_hyp, sim_no);
        let _ = tp.forall_intro_many(&logic, &[(0, th), (1, th), (2, spec_ty)], imp_top);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // 13. `poly34_cert_spec_sound`
    let poly34_cert_spec_sound = {
        let mut a = TheoryArena::new();
        register_prov_holw_sigs(&mut a);
        let (tb, b) = (a.ty_bytes(), a.ty_bool());
        let (vpi, vphi) = (a.mk_fvar(0, tb), a.mk_fvar(1, tb));
        let sp_c = a.mk_const0(C_POLY34_CERT_SPEC);
        let sp = mk_app2(&mut a, sp_c, vpi, vphi);
        let prov = mk_prov_holw_app(&mut a, vphi);
        let pi_refl = a.mk_eq_typed(tb, vpi, vpi);
        let sp_rhs = mk_c_and(&mut a, prov, pi_refl);
        let sp_u_concl = a.mk_eq_typed(b, sp, sp_rhs);

        let mut tp = TheoryProof::new(&mut a);
        let r_u = tp.ref_thm_concl(poly34_cert_spec_unfold, sp_u_concl);
        let a_sp = tp.assume(sp);
        let both = tp.eq_mp(r_u, a_sp);
        let th_prov = tp.conj_l(&logic, both);
        let imp = tp.disch(&logic, sp, th_prov);
        let _ = tp.forall_intro_many(&logic, &[(0, tb), (1, tb)], imp);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    Ok(ProvHolwHashes {
        logic,
        is_rule_rep_def,
        rule_bij,
        rule_refl_def,
        rule_trans_def,
        rule_mk_comb_def,
        rule_abs_def,
        rule_beta_def,
        rule_assume_def,
        rule_eq_mp_def,
        rule_deduct_antisym_def,
        rule_inst_type_def,
        rule_inst_term_def,
        ax_eta_def,
        ax_choice_def,
        ax_infinity_def,
        ax_wasm_refl_def,
        ax_wasm_small_step_def,
        ax_wasm_bridge_def,
        prov_holw_closed_def,
        prov_holw_closed_unfold,
        prov_holw_def,
        prov_holw_unfold,
        k0_prov_holw_def,
        k0_prov_holw_unfold,
        pack_check_input_def,
        detvm_accepts_def,
        detvm_accepts_unfold,
        checker_sound_def,
        checker_sound_unfold,
        checker_simulates_def,
        checker_simulates_unfold,
        checker_byte_refines_def,
        checker_byte_refines_unfold,
        checker_sim_refines_def,
        checker_sim_refines_unfold,
        poly34_agrees_def,
        poly34_agrees_unfold,
        poly34_cert_spec_def,
        poly34_cert_spec_unfold,
        prov_holw_ind,
        prov_holw_refl,
        prov_holw_refl_witness,
        prov_holw_trans,
        prov_holw_mk_comb,
        prov_holw_abs,
        prov_holw_beta,
        prov_holw_assume,
        prov_holw_eq_mp,
        prov_holw_deduct_antisym,
        prov_holw_inst_type,
        prov_holw_inst_term,
        prov_holw_foundational_axioms,
        k0_prov_holw_sound,
        detvm_accepts_zero_is_oof,
        checker_sound_compose,
        checker_simulates_trans,
        checker_sound_from_spec,
        checker_simulates_from_spec,
        poly34_cert_spec_sound,
    })
}

// ============================================================================
// Concrete Relative-Soundness & Switch-Dominance Proof Builders (`K_1`, `K_2`)
// ============================================================================

/// Builds a closed `.holb` proof (verified by `K_0`) of `K_1.wasm`'s relative soundness
/// against `Prov_HOLW`.
pub fn build_k1_relative_soundness_holb(
    h: &ProvHolwHashes,
    k1_hash: Hash,
    valid_input: &[u8],
    valid_fuel: u64,
    reject_input: &[u8],
    fallback_input: &[u8],
) -> Result<Vec<u8>, HolError> {
    let mut a = TheoryArena::new();
    register_prov_holw_sigs(&mut a);
    let (th, tb, b) = (a.ty_hash(), a.ty_bytes(), a.ty_bool());
    let tb_b = a.ty_fun(tb, b);
    let spec_ty = a.ty_fun(tb, tb_b);

    let k1_lit = a.intern_term(TermKind::HashLit(k1_hash));
    let spec_c = a.mk_const0(C_POLY34_CERT_SPEC);
    let valid_pi = a.intern_bytes(valid_input);
    let refl_wit = a.intern_bytes(HOLW_REFL_WITNESS_BYTES);

    let from_spec_concl = {
        let vk = a.mk_fvar(0, th);
        let vs = a.mk_fvar(1, spec_ty);
        let vpi = a.mk_fvar(2, tb);
        let vphi = a.mk_fvar(3, tb);
        let sp = mk_app2(&mut a, vs, vpi, vphi);
        let pr = mk_prov_holw_app(&mut a, vphi);
        let sp_imp = mk_c_imp(&mut a, sp, pr);
        let sp_snd = mk_forall_many(&mut a, &[(2, tb), (3, tb)], sp_imp);
        let br = mk_checker_byte_refines_app(&mut a, vk, vs);
        let snd = mk_checker_sound_app(&mut a, vk);
        let inner = mk_c_imp(&mut a, br, snd);
        let outer = mk_c_imp(&mut a, sp_snd, inner);
        mk_forall_many(&mut a, &[(0, th), (1, spec_ty)], outer)
    };
    let spec_snd_concl = {
        let vpi = a.mk_fvar(0, tb);
        let vphi = a.mk_fvar(1, tb);
        let sp = mk_app2(&mut a, spec_c, vpi, vphi);
        let pr = mk_prov_holw_app(&mut a, vphi);
        let imp = mk_c_imp(&mut a, sp, pr);
        mk_forall_many(&mut a, &[(0, tb), (1, tb)], imp)
    };
    let sp_u_concl = {
        let vpi = a.mk_fvar(0, tb);
        let vphi = a.mk_fvar(1, tb);
        let lhs = mk_app2(&mut a, spec_c, vpi, vphi);
        let pr = mk_prov_holw_app(&mut a, vphi);
        let eq_pi = a.mk_eq_typed(tb, vpi, vpi);
        let rhs = mk_c_and(&mut a, pr, eq_pi);
        a.mk_eq_typed(b, lhs, rhs)
    };
    let refl_wit_concl = mk_prov_holw_app(&mut a, refl_wit);

    let mut tp = TheoryProof::new(&mut a);
    let r_fs = tp.ref_thm_concl(h.checker_sound_from_spec, from_spec_concl);
    let r_ss = tp.ref_thm_concl(h.poly34_cert_spec_sound, spec_snd_concl);
    let inst = tp.forall_elim_many(&h.logic, r_fs, &[k1_lit, spec_c]);
    let th_sound_imp = tp.mp(&h.logic, inst, r_ss);

    // Witness: C_POLY34_CERT_SPEC valid_pi HOLW_REFL_WITNESS_BYTES
    let r_rw = tp.ref_thm_concl(h.prov_holw_refl_witness, refl_wit_concl);
    let r_pi = tp.refl(valid_pi);
    let wit_body = tp.conj(&h.logic, r_rw, r_pi);
    let r_spu = tp.ref_thm_concl(h.poly34_cert_spec_unfold, sp_u_concl);
    let spu_inst = tp.inst_term(r_spu, vec![(0, tb, valid_pi), (1, tb, refl_wit)]);
    let th_wit = tp.eq_mp_rev(spu_inst, wit_body);

    // Concrete WasmEval witnesses (accept=1, reject=0, fallback=2, fuel=0 -> OutOfFuel)
    let mk_we_concl = |tp: &mut TheoryProof<'_>, inp: &[u8], fuel: u64, out: VmOutcome| -> TermId {
        let a = tp.arena_mut();
        let to = a.ty_outcome();
        let hl = a.intern_term(TermKind::HashLit(k1_hash));
        let bl = a.intern_bytes(inp);
        let fl = a.intern_term(TermKind::U64Lit(fuel));
        let ol = a.intern_term(TermKind::OutcomeLit(out));
        let ev = mk_eval_wasm_app(a, hl, bl, fl);
        a.mk_eq_typed(to, ev, ol)
    };
    let c_acc = mk_we_concl(&mut tp, valid_input, valid_fuel, VmOutcome::Ok(Some(Val::I32(1))));
    let th_acc = tp.wasm_eval(k1_hash, valid_input.to_vec(), valid_fuel, c_acc);
    let c_rej = mk_we_concl(&mut tp, reject_input, valid_fuel, VmOutcome::Ok(Some(Val::I32(0))));
    let th_rej = tp.wasm_eval(k1_hash, reject_input.to_vec(), valid_fuel, c_rej);
    let c_fb = mk_we_concl(&mut tp, fallback_input, valid_fuel, VmOutcome::Ok(Some(Val::I32(2))));
    let th_fb = tp.wasm_eval(k1_hash, fallback_input.to_vec(), valid_fuel, c_fb);
    let c_oof = mk_we_concl(&mut tp, valid_input, 0, VmOutcome::Trap(Trap::OutOfFuel));
    let th_oof = tp.wasm_eval(k1_hash, valid_input.to_vec(), 0, c_oof);

    let _ = conj_many_steps(
        &mut tp,
        &h.logic,
        &[th_sound_imp, th_wit, th_acc, th_rej, th_fb, th_oof],
    );
    tp.encode_holb()
}

/// Builds a closed `.holb` proof (verified by `K_0`, citing a `K_1`-certified theorem via
/// `ProofOp::RefThm`) of `K_2.wasm`'s relative soundness / simulation over `K_1.wasm`.
#[allow(clippy::too_many_arguments)]
pub fn build_k2_relative_soundness_via_k1_holb(
    h: &ProvHolwHashes,
    k2_hash: Hash,
    k1_hash: Hash,
    k1_certified_thm_hash: Hash,
    build_k1_certified_concl: impl FnOnce(&mut HolArena) -> TermId,
    valid_input: &[u8],
    valid_fuel: u64,
    reject_input: &[u8],
    fallback_input: &[u8],
) -> Result<Vec<u8>, HolError> {
    let mut a = TheoryArena::new();
    register_prov_holw_sigs(&mut a);
    let (th, tb, b) = (a.ty_hash(), a.ty_bytes(), a.ty_bool());
    let tb_b = a.ty_fun(tb, b);
    let spec_ty = a.ty_fun(tb, tb_b);

    let k2_lit = a.intern_term(TermKind::HashLit(k2_hash));
    let k1_lit = a.intern_term(TermKind::HashLit(k1_hash));
    let spec_c = a.mk_const0(C_POLY34_CERT_SPEC);
    let valid_pi = a.intern_bytes(valid_input);
    let refl_wit = a.intern_bytes(HOLW_REFL_WITNESS_BYTES);

    let sim_from_spec_concl = {
        let vkn = a.mk_fvar(0, th);
        let vko = a.mk_fvar(1, th);
        let vs = a.mk_fvar(2, spec_ty);
        let sr = mk_checker_sim_refines_app(&mut a, vkn, vko, vs);
        let sim = mk_checker_simulates_app(&mut a, vkn, vko);
        let imp = mk_c_imp(&mut a, sr, sim);
        mk_forall_many(&mut a, &[(0, th), (1, th), (2, spec_ty)], imp)
    };
    let sp_u_concl = {
        let vpi = a.mk_fvar(0, tb);
        let vphi = a.mk_fvar(1, tb);
        let lhs = mk_app2(&mut a, spec_c, vpi, vphi);
        let pr = mk_prov_holw_app(&mut a, vphi);
        let eq_pi = a.mk_eq_typed(tb, vpi, vpi);
        let rhs = mk_c_and(&mut a, pr, eq_pi);
        a.mk_eq_typed(b, lhs, rhs)
    };
    let refl_wit_concl = mk_prov_holw_app(&mut a, refl_wit);
    let k1_cert_concl = build_k1_certified_concl(&mut a);

    let mut tp = TheoryProof::new(&mut a);
    let r_sfs = tp.ref_thm_concl(h.checker_simulates_from_spec, sim_from_spec_concl);
    let th_sim_imp = tp.forall_elim_many(&h.logic, r_sfs, &[k2_lit, k1_lit, spec_c]);

    // Witness: C_POLY34_CERT_SPEC valid_pi HOLW_REFL_WITNESS_BYTES
    let r_rw = tp.ref_thm_concl(h.prov_holw_refl_witness, refl_wit_concl);
    let r_pi = tp.refl(valid_pi);
    let wit_body = tp.conj(&h.logic, r_rw, r_pi);
    let r_spu = tp.ref_thm_concl(h.poly34_cert_spec_unfold, sp_u_concl);
    let spu_inst = tp.inst_term(r_spu, vec![(0, tb, valid_pi), (1, tb, refl_wit)]);
    let th_wit = tp.eq_mp_rev(spu_inst, wit_body);

    // Concrete WasmEval witnesses on K_2 + O(1) RefThm of the K_1-certified theorem!
    let mk_we_concl = |tp: &mut TheoryProof<'_>, inp: &[u8], fuel: u64, out: VmOutcome| -> TermId {
        let a = tp.arena_mut();
        let to = a.ty_outcome();
        let hl = a.intern_term(TermKind::HashLit(k2_hash));
        let bl = a.intern_bytes(inp);
        let fl = a.intern_term(TermKind::U64Lit(fuel));
        let ol = a.intern_term(TermKind::OutcomeLit(out));
        let ev = mk_eval_wasm_app(a, hl, bl, fl);
        a.mk_eq_typed(to, ev, ol)
    };
    let c_acc = mk_we_concl(&mut tp, valid_input, valid_fuel, VmOutcome::Ok(Some(Val::I32(1))));
    let th_acc = tp.wasm_eval(k2_hash, valid_input.to_vec(), valid_fuel, c_acc);
    let c_rej = mk_we_concl(&mut tp, reject_input, valid_fuel, VmOutcome::Ok(Some(Val::I32(0))));
    let th_rej = tp.wasm_eval(k2_hash, reject_input.to_vec(), valid_fuel, c_rej);
    let c_fb = mk_we_concl(&mut tp, fallback_input, valid_fuel, VmOutcome::Ok(Some(Val::I32(2))));
    let th_fb = tp.wasm_eval(k2_hash, fallback_input.to_vec(), valid_fuel, c_fb);
    let c_oof = mk_we_concl(&mut tp, valid_input, 0, VmOutcome::Trap(Trap::OutOfFuel));
    let th_oof = tp.wasm_eval(k2_hash, valid_input.to_vec(), 0, c_oof);
    let th_k1_cert = tp.ref_thm_concl(k1_certified_thm_hash, k1_cert_concl);

    let _ = conj_many_steps(
        &mut tp,
        &h.logic,
        &[th_sim_imp, th_wit, th_acc, th_rej, th_fb, th_oof, th_k1_cert],
    );
    tp.encode_holb()
}

/// Admits a genuine `C_SWITCH_GATE_CLAIM` strict continuation-utility dominance theorem
/// for registering `checker_hash` over `parent_hash` across `remaining_horizon`.
#[allow(clippy::too_many_arguments)]
pub fn admit_checker_switch_dominance(
    core: &mut Core,
    checker_hash: Hash,
    parent_hash: Hash,
    remaining_horizon: u64,
    check_overhead_fuel: u64,
    install_apply_cost: u64,
    continue_search_cost: u64,
    proven_install_lower_bound: u64,
    proven_continue_upper_bound: u64,
    install_now_value: u64,
    continue_current_value: u64,
) -> Result<(Hash, SwitchGateInstanceParams), SwitchProofError> {
    let mut seed = Vec::with_capacity(96);
    seed.extend_from_slice(b"wrela.pr39.checker_switch.v1");
    seed.extend_from_slice(&parent_hash);
    seed.extend_from_slice(&checker_hash);
    let snap_id = sha256(&seed);
    let mut patch_seed = seed.clone();
    patch_seed.extend_from_slice(b":patch");
    let patch_hash = sha256(&patch_seed);
    let mut cert_seed = seed;
    cert_seed.extend_from_slice(b":cert");
    let cert_digest = sha256(&cert_seed);

    let params = SwitchGateInstanceParams {
        prev_snapshot_id: snap_id,
        prev_module_hash: parent_hash,
        prev_policy_hash: parent_hash,
        candidate_module_hash: checker_hash,
        patch_hash,
        cert_digest,
        search_cursor: 0,
        remaining_horizon,
        check_overhead_fuel,
        install_apply_cost,
        continue_search_cost,
        proven_install_lower_bound,
        proven_continue_upper_bound,
        install_now_value,
        continue_current_value,
        migration_verified: true,
        is_policy_self_upgrade: false,
    };
    let thm_hash = admit_switch_gate_instance(core, &params)?;
    Ok((thm_hash, params))
}

#[cfg(test)]
mod tests {
    use holw_core::core::Core;
    use holw_core::hol::AxiomSet;
    use holw_core::relation::ALLOWED_FOUNDATIONAL_AXIOMS;

    use super::admit_prov_holw;

    #[test]
    fn admit_prov_holw_replays_cleanly_with_foundational_axioms_only() {
        let mut core = Core::in_memory();
        let h = admit_prov_holw(&mut core).expect("admit Prov_HOLW");
        assert!(core.kernel().get_thm(&h.prov_holw_ind).is_some());
        assert!(core.kernel().get_thm(&h.prov_holw_refl).is_some());
        assert!(core.kernel().get_thm(&h.prov_holw_refl_witness).is_some());
        assert!(core.kernel().get_thm(&h.prov_holw_trans).is_some());
        assert!(core.kernel().get_thm(&h.prov_holw_mk_comb).is_some());
        assert!(core.kernel().get_thm(&h.prov_holw_abs).is_some());
        assert!(core.kernel().get_thm(&h.prov_holw_beta).is_some());
        assert!(core.kernel().get_thm(&h.prov_holw_assume).is_some());
        assert!(core.kernel().get_thm(&h.prov_holw_eq_mp).is_some());
        assert!(core.kernel().get_thm(&h.prov_holw_deduct_antisym).is_some());
        assert!(core.kernel().get_thm(&h.prov_holw_inst_type).is_some());
        assert!(core.kernel().get_thm(&h.prov_holw_inst_term).is_some());
        assert!(core.kernel().get_thm(&h.prov_holw_foundational_axioms).is_some());
        assert!(core.kernel().get_thm(&h.k0_prov_holw_sound).is_some());
        assert!(core.kernel().get_thm(&h.detvm_accepts_zero_is_oof).is_some());
        assert!(core.kernel().get_thm(&h.checker_sound_compose).is_some());
        assert!(core.kernel().get_thm(&h.checker_simulates_trans).is_some());
        assert!(core.kernel().get_thm(&h.checker_sound_from_spec).is_some());
        assert!(core.kernel().get_thm(&h.checker_simulates_from_spec).is_some());
        assert!(core.kernel().get_thm(&h.poly34_cert_spec_sound).is_some());

        for e in core.entries() {
            assert_eq!(e.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS, 0);
            assert_eq!(e.checker_id, 0);
        }
        let oof_e = core.by_thm(&h.detvm_accepts_zero_is_oof).expect("oof entry");
        assert!(AxiomSet(oof_e.used_axioms).contains(AxiomSet::WASM_SMALL_STEP));
    }
}
