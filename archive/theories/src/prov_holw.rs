//! PR-39 + Option B: Structured 10-rule inductive HOL-W provability (`C_PROV_DERIV` over
//! injective derivation trees `HolDeriv` with real root conclusion extraction
//! `C_ENCODE_DERIV := λd. SND (d NIL)` + `C_AST_PARSE` + `C_POLY34_CLAIM_VALID` +
//! byte-projected `C_PROV_HOLW`), built-in `CONST_PACK_WCHK_INPUT`-grounded `C_DETVM_ACCEPTS`,
//! unconditional pack injectivity, relative checker soundness (`C_CHECKER_SOUND`),
//! checker simulation (`C_CHECKER_SIMULATES`), and bootstrap transitivity.
//!
//! All definitions and theorems of `Prov_HOLW` are derived conservatively via
//! `ProofOp::DefConst`, witnessed `ProofOp::DefType`, and `ALLOWED_FOUNDATIONAL_AXIOMS`
//! only — zero new foundational logic axioms and zero dependency on
//! `archive-optimizers` or `archive-discovery`.

use holw_core::core::{Core, CoreError};
use holw_core::hol::{
    ConstSig, FoundationalAxiomKind, HolArena, HolError, TermId, TermKind, TypeId,
    CONST_BYTES_GET32, CONST_BYTES_GET8, CONST_BYTES_LEN, CONST_CHOICE, CONST_EVAL_WASM,
    CONST_PACK_WCHK_INPUT, CONST_WASM_IS_OK, CONST_WASM_STEP,
};
use holw_core::relation::Relationship;
use holw_core::sha256::{sha256, Hash};
use holw_core::wasm::{Trap, Val, VmOutcome};
use holw_core::wasm_axioms::{BlockAluOp, WasmAxiomKind, WasmBridgeAxiomKind};
use holw_sdk::{mk_c_and, mk_c_imp, mk_c_true};

use crate::godel_switch::{
    admit_eval_rollout_switch_gate, admit_switch_gate_instance, SwitchGateInstanceParams,
    SwitchProofError, SwitchRolloutProofSpec,
};
use crate::logic::{
    admit_or_reuse_def_const, admit_type_with_bijection, admit_unfold_eq, mk_app2, mk_app3,
    mk_app_many, mk_c_cond, mk_c_exists, mk_c_false, mk_c_forall, mk_c_not, mk_c_or,
    mk_forall_many, mk_fst, mk_lam, mk_lam_many, mk_pair, mk_snd, ty_pair, LogicHashes, Step,
    TheoryArena, TheoryProof, TypeBijectionHashes, C_COND,
};
use crate::nat_list::{
    admit_nat_list, list_cons_inj_step, list_cons_neq_nil_step, mk_cons, mk_nat_suc, mk_nat_zero,
    mk_nil, not_to_eq_false, register_nat_list_sigs, ty_list, ty_nat, NatListHashes,
};

// ============================================================================
// Dedicated Constant & Type ID Block (`0x300B_0000..=0x300B_00FF`)
// ============================================================================

/// Witnessed `DefType` enumerating HOL-W primitive inference rule tags (`0..=15`).
pub const TY_HOLW_RULE: u32 = 0x300B_0000;
pub const C_IS_HOLW_RULE_REP: u32 = 0x300B_0001;
pub const C_ABS_HOLW_RULE: u32 = 0x300B_0002;
pub const C_REP_HOLW_RULE: u32 = 0x300B_0003;

// Structured derivation tree constructors (`HolDeriv = List<Bool> -> Pair<Nat, Bytes>`)
pub const C_BPATH_HEAD: u32 = 0x300B_0004;
pub const C_BPATH_TAIL: u32 = 0x300B_0005;
pub const C_DERIV_ATOM: u32 = 0x300B_0006;
pub const C_DERIV_UN: u32 = 0x300B_0007;
pub const C_DERIV_BIN: u32 = 0x300B_0008;
pub const C_DERIV_TAG: u32 = 0x300B_0009;
/// Real canonical conclusion extractor: `C_ENCODE_DERIV := λd:HolDeriv. SND (d NIL)`.
pub const C_ENCODE_DERIV: u32 = 0x300B_000A;

/// Canonical closed `Bytes` witness formula for `Refl` (provable in `Prov_HOLW`).
pub const HOLW_REFL_WITNESS_BYTES: &[u8] = b"HOLW:REFL";
/// Canonical closed `Bytes` sentinel excluded from `Prov_HOLW` rules.
pub const HOLW_FALSE_SENTINEL_BYTES: &[u8] = b"HOLW:FALSE";

// 10 injective primitive HOL-W inference rule constructors over `HolDeriv` (tags 1..=10)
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

// 6 injective foundational axiom base-case constructors over `HolDeriv` (tags 11..=16)
pub const C_AX_BASE_ETA: u32 = 0x300B_0020;
pub const C_AX_BASE_CHOICE: u32 = 0x300B_0021;
pub const C_AX_BASE_INFINITY: u32 = 0x300B_0022;
pub const C_AX_BASE_WASM_REFL: u32 = 0x300B_0023;
pub const C_AX_BASE_WASM_SMALL_STEP: u32 = 0x300B_0024;
pub const C_AX_BASE_WASM_BRIDGE: u32 = 0x300B_0025;

// Inductive provability & relative soundness predicates
pub const C_PROV_DERIV: u32 = 0x300B_002F;
pub const C_PROV_HOLW_CLOSED: u32 = 0x300B_0030;
pub const C_PROV_HOLW: u32 = 0x300B_0031;
pub const C_K0_PROV_HOLW: u32 = 0x300B_0032;
pub const C_PACK_CHECK_INPUT: u32 = 0x300B_0033;
pub const C_DETVM_ACCEPTS: u32 = 0x300B_0034;
pub const C_CHECKER_SOUND: u32 = 0x300B_0035;
pub const C_CHECKER_SIMULATES: u32 = 0x300B_0036;
pub const C_CHECKER_BYTE_REFINES: u32 = 0x300B_0037;
pub const C_CHECKER_SIM_REFINES: u32 = 0x300B_0038;

// Witnessed structured check envelope (`CheckEnvelope ≅ Pair<Bytes, Bytes>`)
pub const TY_CHECK_ENVELOPE: u32 = 0x300B_0040;
pub const C_IS_CHECK_ENVELOPE_REP: u32 = 0x300B_0041;
pub const C_ABS_CHECK_ENVELOPE: u32 = 0x300B_0042;
pub const C_REP_CHECK_ENVELOPE: u32 = 0x300B_0043;
pub const C_MK_ENVELOPE: u32 = 0x300B_0044;
pub const C_ENVELOPE_CLAIM: u32 = 0x300B_0045;
pub const C_ENVELOPE_CERT: u32 = 0x300B_0046;
pub const C_ENCODE_ENVELOPE: u32 = 0x300B_0047;

// 34-probe polynomial equivalence fragment (`deg <= 32` over `U32` / `WASM_STEP`)
pub const C_POLY34_AGREES: u32 = 0x300B_0060;
pub const C_POLY34_CERT_SPEC: u32 = 0x300B_0061;
pub const C_IS_ABS_U32: u32 = 0x300B_0062;
pub const C_AST_PARSE_CLOSED: u32 = 0x300B_0063;
pub const C_AST_PARSE: u32 = 0x300B_0064;
pub const C_POLY34_CLAIM_VALID: u32 = 0x300B_0065;

/// Number of distinguishing probes in `C_POLY34_AGREES` (`0..34`).
pub const POLY34_PROBE_COUNT: u32 = 34;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ProvHolwHashes {
    pub logic: LogicHashes,
    pub nat_list: NatListHashes,
    pub is_rule_rep_def: Hash,
    pub rule_bij: TypeBijectionHashes,

    // Structured derivation algebra & injectivity/disjointness theorems
    pub bpath_head_def: Hash,
    pub bpath_head_unfold: Hash,
    pub bpath_tail_def: Hash,
    pub bpath_tail_unfold: Hash,
    pub bpath_head_cons: Hash,
    pub bpath_tail_cons: Hash,
    pub deriv_atom_def: Hash,
    pub deriv_atom_unfold: Hash,
    pub deriv_un_def: Hash,
    pub deriv_un_unfold: Hash,
    pub deriv_bin_def: Hash,
    pub deriv_bin_unfold: Hash,
    pub deriv_tag_def: Hash,
    pub deriv_tag_unfold: Hash,
    pub deriv_tag_atom: Hash,
    pub deriv_tag_un: Hash,
    pub deriv_tag_bin: Hash,
    pub deriv_concl_atom: Hash,
    pub deriv_concl_un: Hash,
    pub deriv_concl_bin: Hash,
    pub deriv_atom_inj: Hash,
    pub deriv_un_child: Hash,
    pub deriv_bin_left: Hash,
    pub deriv_bin_right: Hash,
    pub deriv_un_inj: Hash,
    pub deriv_bin_inj: Hash,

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

    pub rule_refl_inj: Hash,
    pub rule_trans_inj: Hash,
    pub rule_mk_comb_inj: Hash,
    pub rule_abs_inj: Hash,
    pub rule_beta_inj: Hash,
    pub rule_assume_inj: Hash,
    pub rule_eq_mp_inj: Hash,
    pub rule_deduct_antisym_inj: Hash,
    pub rule_inst_type_inj: Hash,
    pub rule_inst_term_inj: Hash,
    pub rule_refl_neq_assume: Hash,
    pub rule_refl_neq_trans: Hash,
    pub rule_trans_neq_eq_mp: Hash,

    pub ax_eta_def: Hash,
    pub ax_choice_def: Hash,
    pub ax_infinity_def: Hash,
    pub ax_wasm_refl_def: Hash,
    pub ax_wasm_small_step_def: Hash,
    pub ax_wasm_bridge_def: Hash,
    pub encode_deriv_def: Hash,
    pub encode_deriv_unfold: Hash,

    // Canonical Poly34 AST parsing & claim validity
    pub poly34_agrees_def: Hash,
    pub poly34_agrees_unfold: Hash,
    pub is_abs_u32_def: Hash,
    pub is_abs_u32_unfold: Hash,
    pub ast_parse_closed_def: Hash,
    pub ast_parse_closed_unfold: Hash,
    pub ast_parse_def: Hash,
    pub ast_parse_unfold: Hash,
    pub ast_parse_var: Hash,
    pub ast_parse_lit: Hash,
    pub ast_parse_bin: Hash,
    pub poly34_claim_valid_def: Hash,
    pub poly34_claim_valid_unfold: Hash,

    pub prov_holw_closed_def: Hash,
    pub prov_holw_closed_unfold: Hash,
    pub prov_deriv_def: Hash,
    pub prov_deriv_unfold: Hash,
    pub prov_holw_def: Hash,
    pub prov_holw_unfold: Hash,
    pub k0_prov_holw_def: Hash,
    pub k0_prov_holw_unfold: Hash,

    // Witnessed structured check envelope & kernel-grounded `C_PACK_CHECK_INPUT`
    pub is_check_envelope_rep_def: Hash,
    pub check_envelope_bij: TypeBijectionHashes,
    pub mk_envelope_def: Hash,
    pub mk_envelope_unfold: Hash,
    pub envelope_claim_def: Hash,
    pub envelope_claim_unfold: Hash,
    pub envelope_cert_def: Hash,
    pub envelope_cert_unfold: Hash,
    pub encode_envelope_def: Hash,
    pub envelope_claim_mk: Hash,
    pub envelope_cert_mk: Hash,
    pub mk_envelope_inj: Hash,
    pub pack_check_input_def: Hash,
    pub pack_check_input_unfold: Hash,
    pub pack_check_input_inj: Hash,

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
    pub poly34_cert_spec_def: Hash,
    pub poly34_cert_spec_unfold: Hash,

    // 10 primitive HOL-W rule introduction theorems + foundational axioms + induction + soundness
    pub prov_holw_ind: Hash,
    pub prov_deriv_not_atom: Hash,
    pub prov_holw_sound_concl: Hash,
    pub prov_poly34_of_valid: Hash,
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

/// Derivation tree type `HolDeriv = List<Bool> -> Pair<Nat, Bytes>`.
pub fn ty_hol_deriv(a: &mut HolArena) -> TypeId {
    let b = a.ty_bool();
    let l_b = ty_list(a, b);
    let nat = ty_nat(a);
    let tb = a.ty_bytes();
    let node = ty_pair(a, nat, tb);
    a.ty_fun(l_b, node)
}

/// Witnessed structured check envelope type `CheckEnvelope ≅ Pair<Bytes, Bytes>`.
pub fn ty_check_envelope(a: &mut HolArena) -> TypeId {
    a.ty_app(TY_CHECK_ENVELOPE, Vec::new())
}

pub fn ty_ast_pred(a: &mut HolArena) -> TypeId {
    let tu32 = a.ty_u32();
    let b = a.ty_bool();
    let u32_u32 = a.ty_fun(tu32, tu32);
    let fn_b = a.ty_fun(u32_u32, b);
    let u32_fn_b = a.ty_fun(tu32, fn_b);
    a.ty_fun(tu32, u32_fn_b)
}

pub fn mk_nat_num(a: &mut HolArena, n: u32) -> TermId {
    let mut cur = mk_nat_zero(a);
    for _ in 0..n {
        cur = mk_nat_suc(a, cur);
    }
    cur
}

pub fn mk_u32_op(a: &mut HolArena, op: BlockAluOp, x: TermId, y: TermId) -> TermId {
    let sc = a.mk_const0(CONST_WASM_STEP);
    let ol = a.intern_term(TermKind::U32Lit(u32::from(op.opcode_byte())));
    mk_app3(a, sc, ol, x, y)
}

pub fn mk_u32_add(a: &mut HolArena, x: TermId, y: TermId) -> TermId {
    mk_u32_op(a, BlockAluOp::I32Add, x, y)
}

pub fn mk_u32_le(a: &mut HolArena, x: TermId, y: TermId) -> TermId {
    let lhs = mk_u32_op(a, BlockAluOp::I32LeU, x, y);
    let one = a.intern_term(TermKind::U32Lit(1));
    a.mk_eq_typed(a.ty_u32(), lhs, one)
}

pub fn mk_bytes_len(a: &mut HolArena, bs: TermId) -> TermId {
    let c = a.mk_const0(CONST_BYTES_LEN);
    a.mk_app(c, bs)
}

pub fn mk_bytes_get8(a: &mut HolArena, bs: TermId, idx: TermId) -> TermId {
    let c = a.mk_const0(CONST_BYTES_GET8);
    mk_app2(a, c, bs, idx)
}

pub fn mk_bytes_get32(a: &mut HolArena, bs: TermId, idx: TermId) -> TermId {
    let c = a.mk_const0(CONST_BYTES_GET32);
    mk_app2(a, c, bs, idx)
}

pub fn register_prov_holw_sigs(a: &mut TheoryArena) {
    register_nat_list_sigs(a);
    let b = a.ty_bool();
    let tb = a.ty_bytes();
    let th = a.ty_hash();
    let tu32 = a.ty_u32();
    let tu64 = a.ty_u64();
    let nat = ty_nat(a);
    let l_b = ty_list(a, b);
    let td = ty_hol_deriv(a);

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

    // Derivation tree builders:
    //   C_DERIV_ATOM : Bytes -> HolDeriv
    //   C_DERIV_UN   : Nat -> Bytes -> HolDeriv -> HolDeriv
    //   C_DERIV_BIN  : Nat -> Bytes -> HolDeriv -> HolDeriv -> HolDeriv
    let lb_b = a.ty_fun(l_b, b);
    let lb_lb = a.ty_fun(l_b, l_b);
    let tb_td = a.ty_fun(tb, td);
    let td_td = a.ty_fun(td, td);
    let td_td_td = a.ty_fun(td, td_td);
    let tb_td_td = a.ty_fun(tb, td_td);
    let tb_td_td_td = a.ty_fun(tb, td_td_td);
    let nat_tb_td_td = a.ty_fun(nat, tb_td_td);
    let nat_tb_td_td_td = a.ty_fun(nat, tb_td_td_td);
    let td_nat = a.ty_fun(td, nat);
    let td_tb = a.ty_fun(td, tb);
    a.consts
        .entry(C_BPATH_HEAD)
        .or_insert(ConstSig { ty_arity: 0, ty: lb_b });
    a.consts
        .entry(C_BPATH_TAIL)
        .or_insert(ConstSig { ty_arity: 0, ty: lb_lb });
    a.consts
        .entry(C_DERIV_ATOM)
        .or_insert(ConstSig { ty_arity: 0, ty: tb_td });
    a.consts
        .entry(C_DERIV_UN)
        .or_insert(ConstSig { ty_arity: 0, ty: nat_tb_td_td });
    a.consts
        .entry(C_DERIV_BIN)
        .or_insert(ConstSig { ty_arity: 0, ty: nat_tb_td_td_td });
    a.consts
        .entry(C_DERIV_TAG)
        .or_insert(ConstSig { ty_arity: 0, ty: td_nat });
    a.consts
        .entry(C_ENCODE_DERIV)
        .or_insert(ConstSig { ty_arity: 0, ty: td_tb });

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
            .or_insert(ConstSig { ty_arity: 0, ty: tb_td_td });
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
    ] {
        a.consts
            .entry(c)
            .or_insert(ConstSig { ty_arity: 0, ty: tb_td_td_td });
    }

    // CheckEnvelope DefType & operations
    a.type_arities.entry(TY_CHECK_ENVELOPE).or_insert(0);
    let te = ty_check_envelope(a);
    let p_bb = ty_pair(a, tb, tb);
    let pbb_b = a.ty_fun(p_bb, b);
    let pbb_te = a.ty_fun(p_bb, te);
    let te_pbb = a.ty_fun(te, p_bb);
    let tb_te = a.ty_fun(tb, te);
    let tb_tb_te = a.ty_fun(tb, tb_te);
    let te_tb = a.ty_fun(te, tb);
    let tb_tb = a.ty_fun(tb, tb);
    let tb_tb_tb = a.ty_fun(tb, tb_tb);
    a.consts
        .entry(C_IS_CHECK_ENVELOPE_REP)
        .or_insert(ConstSig { ty_arity: 0, ty: pbb_b });
    a.consts
        .entry(C_ABS_CHECK_ENVELOPE)
        .or_insert(ConstSig { ty_arity: 0, ty: pbb_te });
    a.consts
        .entry(C_REP_CHECK_ENVELOPE)
        .or_insert(ConstSig { ty_arity: 0, ty: te_pbb });
    a.consts
        .entry(C_MK_ENVELOPE)
        .or_insert(ConstSig { ty_arity: 0, ty: tb_tb_te });
    a.consts
        .entry(C_ENVELOPE_CLAIM)
        .or_insert(ConstSig { ty_arity: 0, ty: te_tb });
    a.consts
        .entry(C_ENVELOPE_CERT)
        .or_insert(ConstSig { ty_arity: 0, ty: te_tb });
    a.consts
        .entry(C_ENCODE_ENVELOPE)
        .or_insert(ConstSig { ty_arity: 0, ty: te_tb });
    a.consts
        .entry(C_PACK_CHECK_INPUT)
        .or_insert(ConstSig { ty_arity: 0, ty: tb_tb_tb });

    let td_b = a.ty_fun(td, b);
    let dpred_b = a.ty_fun(td_b, b);
    let tb_b = a.ty_fun(tb, b);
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
        .or_insert(ConstSig { ty_arity: 0, ty: dpred_b });
    a.consts
        .entry(C_PROV_DERIV)
        .or_insert(ConstSig { ty_arity: 0, ty: td_b });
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
    let tb_u32_b = a.ty_fun(tb, u32_b);
    let ap_ty = ty_ast_pred(a);
    let ap_b = a.ty_fun(ap_ty, b);
    let tb_ap_b = a.ty_fun(tb, ap_b);
    let tb_ap = a.ty_fun(tb, ap_ty);

    a.consts
        .entry(C_POLY34_AGREES)
        .or_insert(ConstSig { ty_arity: 0, ty: poly_eq_ty });
    a.consts
        .entry(C_POLY34_CERT_SPEC)
        .or_insert(ConstSig { ty_arity: 0, ty: spec_ty });
    a.consts
        .entry(C_IS_ABS_U32)
        .or_insert(ConstSig { ty_arity: 0, ty: tb_u32_b });
    a.consts
        .entry(C_AST_PARSE_CLOSED)
        .or_insert(ConstSig { ty_arity: 0, ty: tb_ap_b });
    a.consts
        .entry(C_AST_PARSE)
        .or_insert(ConstSig { ty_arity: 0, ty: tb_ap });
    a.consts
        .entry(C_POLY34_CLAIM_VALID)
        .or_insert(ConstSig { ty_arity: 0, ty: tb_b });
}

fn mk_c_and_many(a: &mut HolArena, items: &[TermId]) -> TermId {
    let mut cur = items[items.len() - 1];
    for &t in items[..items.len() - 1].iter().rev() {
        cur = mk_c_and(a, t, cur);
    }
    cur
}

fn mk_c_or_many(a: &mut HolArena, items: &[TermId]) -> TermId {
    let mut cur = items[items.len() - 1];
    for &t in items[..items.len() - 1].iter().rev() {
        cur = mk_c_or(a, t, cur);
    }
    cur
}

fn mk_un_rule_rhs(a: &mut HolArena, tag: u32) -> TermId {
    let (tb, td) = (a.ty_bytes(), ty_hol_deriv(a));
    let vphi = a.mk_fvar(0, tb);
    let vx = a.mk_fvar(1, td);
    let k = mk_nat_num(a, tag);
    let un_c = a.mk_const0(C_DERIV_UN);
    let body = mk_app3(a, un_c, k, vphi, vx);
    mk_lam_many(a, &[(0, tb), (1, td)], body)
}

fn mk_bin_rule_rhs(a: &mut HolArena, tag: u32) -> TermId {
    let (tb, td) = (a.ty_bytes(), ty_hol_deriv(a));
    let vphi = a.mk_fvar(0, tb);
    let vx = a.mk_fvar(1, td);
    let vy = a.mk_fvar(2, td);
    let k = mk_nat_num(a, tag);
    let bin_c = a.mk_const0(C_DERIV_BIN);
    let body = mk_app_many(a, bin_c, &[k, vphi, vx, vy]);
    mk_lam_many(a, &[(0, tb), (1, td), (2, td)], body)
}

pub fn mk_is_abs_u32_app(a: &mut HolArena, phi: TermId, pos: TermId) -> TermId {
    let c = a.mk_const0(C_IS_ABS_U32);
    mk_app2(a, c, phi, pos)
}

pub fn mk_ast_parse_closed_app(a: &mut HolArena, phi: TermId, pred: TermId) -> TermId {
    let c = a.mk_const0(C_AST_PARSE_CLOSED);
    mk_app2(a, c, phi, pred)
}

pub fn mk_ast_parse_app(
    a: &mut HolArena,
    phi: TermId,
    pos: TermId,
    end: TermId,
    f: TermId,
) -> TermId {
    let c = a.mk_const0(C_AST_PARSE);
    mk_app_many(a, c, &[phi, pos, end, f])
}

pub fn mk_poly34_claim_valid_app(a: &mut HolArena, phi: TermId) -> TermId {
    let c = a.mk_const0(C_POLY34_CLAIM_VALID);
    a.mk_app(c, phi)
}

pub fn mk_is_abs_u32_body(a: &mut HolArena, phi: TermId, pos: TermId) -> TermId {
    let tu32 = a.ty_u32();
    let max_p = a.intern_term(TermKind::U32Lit(24_576));
    let u1 = a.intern_term(TermKind::U32Lit(1));
    let u2 = a.intern_term(TermKind::U32Lit(2));
    let u4 = a.intern_term(TermKind::U32Lit(4));
    let u6 = a.intern_term(TermKind::U32Lit(6));
    let u10 = a.intern_term(TermKind::U32Lit(10));
    let u0 = a.intern_term(TermKind::U32Lit(0));
    let len_phi = mk_bytes_len(a, phi);
    let pos10 = mk_u32_add(a, pos, u10);
    let pos1 = mk_u32_add(a, pos, u1);
    let pos2 = mk_u32_add(a, pos, u2);
    let pos6 = mk_u32_add(a, pos, u6);
    let g0 = mk_bytes_get8(a, phi, pos);
    let g1 = mk_bytes_get8(a, phi, pos1);
    let g2 = mk_bytes_get32(a, phi, pos2);
    let g6 = mk_bytes_get32(a, phi, pos6);
    let c0 = mk_u32_le(a, pos, max_p);
    let c1 = mk_u32_le(a, pos10, len_phi);
    let c2 = a.mk_eq_typed(tu32, g0, u4);
    let c3 = a.mk_eq_typed(tu32, g1, u1);
    let c4 = a.mk_eq_typed(tu32, g2, u6);
    let c5 = a.mk_eq_typed(tu32, g6, u0);
    mk_c_and_many(a, &[c0, c1, c2, c3, c4, c5])
}

pub fn mk_ast_parse_closed_body(a: &mut HolArena, phi: TermId, vp: TermId) -> TermId {
    let tu32 = a.ty_u32();
    let u32_u32 = a.ty_fun(tu32, tu32);
    let max_p = a.intern_term(TermKind::U32Lit(24_576));
    let u0 = a.intern_term(TermKind::U32Lit(0));
    let u1 = a.intern_term(TermKind::U32Lit(1));
    let u2 = a.intern_term(TermKind::U32Lit(2));
    let u3 = a.intern_term(TermKind::U32Lit(3));
    let u4 = a.intern_term(TermKind::U32Lit(4));
    let u5 = a.intern_term(TermKind::U32Lit(5));
    let u6 = a.intern_term(TermKind::U32Lit(6));
    let u7 = a.intern_term(TermKind::U32Lit(7));
    let u8 = a.intern_term(TermKind::U32Lit(8));
    let u10 = a.intern_term(TermKind::U32Lit(10));
    let u12 = a.intern_term(TermKind::U32Lit(12));
    let u13 = a.intern_term(TermKind::U32Lit(13));
    let u14 = a.intern_term(TermKind::U32Lit(14));
    let u17 = a.intern_term(TermKind::U32Lit(17));
    let len_phi = mk_bytes_len(a, phi);

    let vpos = a.mk_fvar(10, tu32);
    let vmid = a.mk_fvar(11, tu32);
    let vend = a.mk_fvar(12, tu32);
    let vfl = a.mk_fvar(13, u32_u32);
    let vfr = a.mk_fvar(14, u32_u32);
    let vx = a.mk_fvar(15, tu32);

    // Clause 1: BVar(0, TY_U32) -> 14 bytes, semantics = (\x. x)
    let cl_var = {
        let p1 = mk_u32_add(a, vpos, u1);
        let p5 = mk_u32_add(a, vpos, u5);
        let p6 = mk_u32_add(a, vpos, u6);
        let p10 = mk_u32_add(a, vpos, u10);
        let p14 = mk_u32_add(a, vpos, u14);
        let g0 = mk_bytes_get8(a, phi, vpos);
        let g1 = mk_bytes_get32(a, phi, p1);
        let g5 = mk_bytes_get8(a, phi, p5);
        let g6 = mk_bytes_get32(a, phi, p6);
        let g10 = mk_bytes_get32(a, phi, p10);
        let h0 = mk_u32_le(a, vpos, max_p);
        let h1 = mk_u32_le(a, p14, len_phi);
        let h2 = a.mk_eq_typed(tu32, g0, u0);
        let h3 = a.mk_eq_typed(tu32, g1, u0);
        let h4 = a.mk_eq_typed(tu32, g5, u1);
        let h5 = a.mk_eq_typed(tu32, g6, u6);
        let h6 = a.mk_eq_typed(tu32, g10, u0);
        let hyp = mk_c_and_many(a, &[h0, h1, h2, h3, h4, h5, h6]);
        let id_fn = mk_lam(a, 15, tu32, vx);
        let conc = mk_app3(a, vp, vpos, p14, id_fn);
        let imp = mk_c_imp(a, hyp, conc);
        mk_c_forall(a, 10, tu32, imp)
    };

    // Clause 2: U32Lit(c) -> 5 bytes, semantics = (\x. GET32(phi, pos+1))
    let cl_lit = {
        let p1 = mk_u32_add(a, vpos, u1);
        let p5 = mk_u32_add(a, vpos, u5);
        let g0 = mk_bytes_get8(a, phi, vpos);
        let g1 = mk_bytes_get32(a, phi, p1);
        let h0 = mk_u32_le(a, vpos, max_p);
        let h1 = mk_u32_le(a, p5, len_phi);
        let h2 = a.mk_eq_typed(tu32, g0, u7);
        let hyp = mk_c_and_many(a, &[h0, h1, h2]);
        let c_fn = mk_lam(a, 15, tu32, g1);
        let conc = mk_app3(a, vp, vpos, p5, c_fn);
        let imp = mk_c_imp(a, hyp, conc);
        mk_c_forall(a, 10, tu32, imp)
    };

    // Clause 3: WASM_STEP(op, lhs, rhs) -> 17B header + lhs + rhs
    let cl_bin = {
        let p1 = mk_u32_add(a, vpos, u1);
        let p2 = mk_u32_add(a, vpos, u2);
        let p3 = mk_u32_add(a, vpos, u3);
        let p4 = mk_u32_add(a, vpos, u4);
        let p8 = mk_u32_add(a, vpos, u8);
        let p12 = mk_u32_add(a, vpos, u12);
        let p13 = mk_u32_add(a, vpos, u13);
        let p17 = mk_u32_add(a, vpos, u17);
        let g0 = mk_bytes_get8(a, phi, vpos);
        let g1 = mk_bytes_get8(a, phi, p1);
        let g2 = mk_bytes_get8(a, phi, p2);
        let g3 = mk_bytes_get8(a, phi, p3);
        let g4 = mk_bytes_get32(a, phi, p4);
        let g8 = mk_bytes_get32(a, phi, p8);
        let g12 = mk_bytes_get8(a, phi, p12);
        let op_t = mk_bytes_get32(a, phi, p13);
        let op_add = a.intern_term(TermKind::U32Lit(0x6a));
        let op_sub = a.intern_term(TermKind::U32Lit(0x6b));
        let op_mul = a.intern_term(TermKind::U32Lit(0x6c));
        let op_xor = a.intern_term(TermKind::U32Lit(0x73));
        let op_and = a.intern_term(TermKind::U32Lit(0x71));
        let o0 = a.mk_eq_typed(tu32, op_t, op_add);
        let o1 = a.mk_eq_typed(tu32, op_t, op_sub);
        let o2 = a.mk_eq_typed(tu32, op_t, op_mul);
        let o3 = a.mk_eq_typed(tu32, op_t, op_xor);
        let o4 = a.mk_eq_typed(tu32, op_t, op_and);
        let op_ok = mk_c_or_many(a, &[o0, o1, o2, o3, o4]);

        let h0 = mk_u32_le(a, vpos, max_p);
        let h1 = mk_u32_le(a, p17, len_phi);
        let h2 = a.mk_eq_typed(tu32, g0, u3);
        let h3 = a.mk_eq_typed(tu32, g1, u3);
        let h4 = a.mk_eq_typed(tu32, g2, u3);
        let h5 = a.mk_eq_typed(tu32, g3, u2);
        let h6 = a.mk_eq_typed(tu32, g4, u4);
        let h7 = a.mk_eq_typed(tu32, g8, u0);
        let h8 = a.mk_eq_typed(tu32, g12, u7);
        let pl = mk_app3(a, vp, p17, vmid, vfl);
        let pr = mk_app3(a, vp, vmid, vend, vfr);
        let hyp = mk_c_and_many(a, &[h0, h1, h2, h3, h4, h5, h6, h7, h8, op_ok, pl, pr]);

        let flx = a.mk_app(vfl, vx);
        let frx = a.mk_app(vfr, vx);
        let step_c = a.mk_const0(CONST_WASM_STEP);
        let step_body = mk_app3(a, step_c, op_t, flx, frx);
        let bin_fn = mk_lam(a, 15, tu32, step_body);
        let conc = mk_app3(a, vp, vpos, vend, bin_fn);
        let imp = mk_c_imp(a, hyp, conc);
        mk_forall_many(
            a,
            &[
                (10, tu32),
                (11, tu32),
                (12, tu32),
                (13, u32_u32),
                (14, u32_u32),
            ],
            imp,
        )
    };

    mk_c_and_many(a, &[cl_var, cl_lit, cl_bin])
}

pub fn mk_poly34_claim_valid_body(a: &mut HolArena, phi: TermId) -> TermId {
    let tu32 = a.ty_u32();
    let u32_u32 = a.ty_fun(tu32, tu32);
    let u0 = a.intern_term(TermKind::U32Lit(0));
    let u1 = a.intern_term(TermKind::U32Lit(1));
    let u2 = a.intern_term(TermKind::U32Lit(2));
    let u3 = a.intern_term(TermKind::U32Lit(3));
    let u7 = a.intern_term(TermKind::U32Lit(7));
    let u10 = a.intern_term(TermKind::U32Lit(10));
    let u11 = a.intern_term(TermKind::U32Lit(11));
    let u21 = a.intern_term(TermKind::U32Lit(21));
    let max_p = a.intern_term(TermKind::U32Lit(24_576));
    let cid_lit = a.intern_term(TermKind::U32Lit(C_POLY34_AGREES));
    let len_phi = mk_bytes_len(a, phi);

    let g0 = mk_bytes_get8(a, phi, u0);
    let g1 = mk_bytes_get8(a, phi, u1);
    let g2 = mk_bytes_get8(a, phi, u2);
    let g3 = mk_bytes_get32(a, phi, u3);
    let g7 = mk_bytes_get32(a, phi, u7);

    let h0 = mk_u32_le(a, u11, len_phi);
    let h1 = mk_u32_le(a, len_phi, max_p);
    let h2 = a.mk_eq_typed(tu32, g0, u3);
    let h3 = a.mk_eq_typed(tu32, g1, u3);
    let h4 = a.mk_eq_typed(tu32, g2, u2);
    let h5 = a.mk_eq_typed(tu32, g3, cid_lit);
    let h6 = a.mk_eq_typed(tu32, g7, u0);

    let vmid = a.mk_fvar(10, tu32);
    let vp = a.mk_fvar(11, u32_u32);
    let vq = a.mk_fvar(12, u32_u32);
    let mid10 = mk_u32_add(a, vmid, u10);
    let abs_p = mk_is_abs_u32_app(a, phi, u11);
    let ast_p = mk_ast_parse_app(a, phi, u21, vmid, vp);
    let abs_q = mk_is_abs_u32_app(a, phi, vmid);
    let ast_q = mk_ast_parse_app(a, phi, mid10, len_phi, vq);
    let agrees = mk_poly34_agrees_app(a, vp, vq);
    let inner = mk_c_and_many(a, &[abs_p, ast_p, abs_q, ast_q, agrees]);
    let ex_q = mk_c_exists(a, 12, u32_u32, inner);
    let ex_p = mk_c_exists(a, 11, u32_u32, ex_q);
    let ex_mid = mk_c_exists(a, 10, tu32, ex_p);

    mk_c_and_many(a, &[h0, h1, h2, h3, h4, h5, h6, ex_mid])
}

fn mk_prov_holw_closed_body(a: &mut HolArena, vp: TermId) -> TermId {
    let (tb, td) = (a.ty_bytes(), ty_hol_deriv(a));
    let vphi = a.mk_fvar(9, tb);
    let x = a.mk_fvar(10, td);
    let y = a.mk_fvar(11, td);
    let px = a.mk_app(vp, x);
    let py = a.mk_app(vp, y);
    let enc_c = a.mk_const0(C_ENCODE_DERIV);
    let enc_x = a.mk_app(enc_c, x);
    let enc_y = a.mk_app(enc_c, y);
    let wit_b = a.intern_bytes(HOLW_REFL_WITNESS_BYTES);
    let phi_eq_wit = a.mk_eq_typed(tb, vphi, wit_b);
    let phi_eq_enc_x = a.mk_eq_typed(tb, vphi, enc_x);
    let phi_eq_enc_y = a.mk_eq_typed(tb, vphi, enc_y);
    let phi_valid = mk_poly34_claim_valid_app(a, vphi);

    let un_wit_base = |a: &mut HolArena, c: u32| -> TermId {
        let rc = a.mk_const0(c);
        let rx = mk_app2(a, rc, vphi, x);
        let prx = a.mk_app(vp, rx);
        let imp = mk_c_imp(a, phi_eq_wit, prx);
        mk_forall_many(a, &[(9, tb), (10, td)], imp)
    };
    let un_poly34_base = |a: &mut HolArena, c: u32| -> TermId {
        let rc = a.mk_const0(c);
        let rx = mk_app2(a, rc, vphi, x);
        let prx = a.mk_app(vp, rx);
        let imp = mk_c_imp(a, phi_valid, prx);
        mk_forall_many(a, &[(9, tb), (10, td)], imp)
    };
    let bin_step_l = |a: &mut HolArena, c: u32| -> TermId {
        let rc = a.mk_const0(c);
        let rxy = mk_app3(a, rc, vphi, x, y);
        let prxy = a.mk_app(vp, rxy);
        let hyp = mk_c_and_many(a, &[px, py, phi_eq_enc_x]);
        let imp = mk_c_imp(a, hyp, prxy);
        mk_forall_many(a, &[(9, tb), (10, td), (11, td)], imp)
    };
    let bin_step_r = |a: &mut HolArena, c: u32| -> TermId {
        let rc = a.mk_const0(c);
        let rxy = mk_app3(a, rc, vphi, x, y);
        let prxy = a.mk_app(vp, rxy);
        let hyp = mk_c_and_many(a, &[px, py, phi_eq_enc_y]);
        let imp = mk_c_imp(a, hyp, prxy);
        mk_forall_many(a, &[(9, tb), (10, td), (11, td)], imp)
    };
    let bin_param_step = |a: &mut HolArena, c: u32| -> TermId {
        let rc = a.mk_const0(c);
        let rxy = mk_app3(a, rc, vphi, x, y);
        let prxy = a.mk_app(vp, rxy);
        let hyp = mk_c_and(a, py, phi_eq_enc_y);
        let imp = mk_c_imp(a, hyp, prxy);
        mk_forall_many(a, &[(9, tb), (10, td), (11, td)], imp)
    };

    let clauses = [
        // 10 primitive HOL-W inference rules
        un_wit_base(a, C_RULE_REFL),            // 0: Refl
        bin_step_l(a, C_RULE_TRANS),            // 1: Trans
        bin_step_l(a, C_RULE_MK_COMB),          // 2: MkComb
        bin_param_step(a, C_RULE_ABS),          // 3: Abs
        bin_step_l(a, C_RULE_BETA),             // 4: Beta
        un_wit_base(a, C_RULE_ASSUME),          // 5: Assume
        bin_step_r(a, C_RULE_EQ_MP),            // 6: EqMp
        bin_step_l(a, C_RULE_DEDUCT_ANTISYM),   // 7: DeductAntisym
        bin_param_step(a, C_RULE_INST_TYPE),    // 8: InstType
        bin_param_step(a, C_RULE_INST_TERM),    // 9: InstTerm
        // 6 foundational axiom base cases
        un_wit_base(a, C_AX_BASE_ETA),             // 10: Eta
        un_wit_base(a, C_AX_BASE_CHOICE),          // 11: Choice
        un_wit_base(a, C_AX_BASE_INFINITY),        // 12: Infinity
        un_wit_base(a, C_AX_BASE_WASM_REFL),       // 13: WasmRefl
        un_poly34_base(a, C_AX_BASE_WASM_SMALL_STEP), // 14: WasmSmallStep (Poly34)
        un_wit_base(a, C_AX_BASE_WASM_BRIDGE),     // 15: WasmBridge
    ];
    mk_c_and_many(a, &clauses)
}

pub fn mk_prov_deriv_app(a: &mut HolArena, d: TermId) -> TermId {
    let c = a.mk_const0(C_PROV_DERIV);
    a.mk_app(c, d)
}

pub fn mk_prov_holw_app(a: &mut HolArena, phi: TermId) -> TermId {
    let c = a.mk_const0(C_PROV_HOLW);
    a.mk_app(c, phi)
}

pub fn mk_pack_wchk_app(a: &mut HolArena, pi: TermId, phi: TermId) -> TermId {
    let c = a.mk_const0(CONST_PACK_WCHK_INPUT);
    mk_app2(a, c, pi, phi)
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

fn proj_conj_n(
    tp: &mut TheoryProof<'_>,
    l: &LogicHashes,
    mut th: Step,
    idx: usize,
    total: usize,
) -> Step {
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

fn fun_ext_step(
    tp: &mut TheoryProof<'_>,
    l: &LogicHashes,
    dom: TypeId,
    cod: TypeId,
    f: TermId,
    g: TermId,
    all_eq: Step,
) -> Step {
    let ta = tp.arena_mut().ty_var(0);
    let tb = tp.arena_mut().ty_var(1);
    let ab = tp.arena_mut().ty_fun(ta, tb);
    let vf = tp.arena_mut().mk_fvar(0, ab);
    let vg = tp.arena_mut().mk_fvar(1, ab);
    let vx = tp.arena_mut().mk_fvar(2, ta);
    let fx = tp.arena_mut().mk_app(vf, vx);
    let gx = tp.arena_mut().mk_app(vg, vx);
    let fx_gx = tp.arena_mut().mk_eq_typed(tb, fx, gx);
    let hyp = mk_c_forall(tp.arena_mut(), 2, ta, fx_gx);
    let fg = tp.arena_mut().mk_eq_typed(ab, vf, vg);
    let schema = mk_c_imp(tp.arena_mut(), hyp, fg);
    let r = tp.ref_thm_concl(l.fun_ext, schema);
    let it = tp.inst_type(r, vec![(0, dom), (1, cod)]);
    let dc = tp.arena_mut().ty_fun(dom, cod);
    let inst = tp.inst_term(it, vec![(0, dc, f), (1, dc, g)]);
    tp.mp(l, inst, all_eq)
}

fn prove_nat_suc_neq_zero_step(tp: &mut TheoryProof<'_>, nl: &NatListHashes, n: TermId) -> Step {
    let nat = ty_nat(tp.arena_mut());
    let vn = tp.arena_mut().mk_fvar(0, nat);
    let sn = mk_nat_suc(tp.arena_mut(), vn);
    let nz = mk_nat_zero(tp.arena_mut());
    let eq = tp.arena_mut().mk_eq_typed(nat, sn, nz);
    let schema = mk_c_not(tp.arena_mut(), eq);
    let r = tp.ref_thm_concl(nl.nat_suc_neq_zero, schema);
    tp.inst_term(r, vec![(0, nat, n)])
}

fn prove_nat_suc_inj_step(
    tp: &mut TheoryProof<'_>,
    nl: &NatListHashes,
    m: TermId,
    n: TermId,
    eq_sm_sn: Step,
) -> Step {
    let nat = ty_nat(tp.arena_mut());
    let vm = tp.arena_mut().mk_fvar(0, nat);
    let vn = tp.arena_mut().mk_fvar(1, nat);
    let sm = mk_nat_suc(tp.arena_mut(), vm);
    let sn = mk_nat_suc(tp.arena_mut(), vn);
    let hyp = tp.arena_mut().mk_eq_typed(nat, sm, sn);
    let conc = tp.arena_mut().mk_eq_typed(nat, vm, vn);
    let schema = mk_c_imp(tp.arena_mut(), hyp, conc);
    let r = tp.ref_thm_concl(nl.nat_suc_inj, schema);
    let inst = tp.inst_term(r, vec![(0, nat, m), (1, nat, n)]);
    tp.mp(&nl.logic, inst, eq_sm_sn)
}

fn prove_nat_num_neq(tp: &mut TheoryProof<'_>, nl: &NatListHashes, a: u32, b: u32) -> Step {
    assert_ne!(a, b);
    let l = &nl.logic;
    let nat = ty_nat(tp.arena_mut());
    if a > 0 && b == 0 {
        let pm = mk_nat_num(tp.arena_mut(), a - 1);
        return prove_nat_suc_neq_zero_step(tp, nl, pm);
    }
    if a == 0 && b > 0 {
        let z = mk_nat_zero(tp.arena_mut());
        let sb = mk_nat_num(tp.arena_mut(), b);
        let hyp = tp.arena_mut().mk_eq_typed(nat, z, sb);
        let a_h = tp.assume(hyp);
        let s_h = tp.sym(a_h);
        let pm = mk_nat_num(tp.arena_mut(), b - 1);
        let neq = prove_nat_suc_neq_zero_step(tp, nl, pm);
        let f = tp.not_elim(l, neq, s_h);
        return tp.not_intro(l, hyp, f);
    }
    let pa = mk_nat_num(tp.arena_mut(), a - 1);
    let pb = mk_nat_num(tp.arena_mut(), b - 1);
    let sa = mk_nat_suc(tp.arena_mut(), pa);
    let sb = mk_nat_suc(tp.arena_mut(), pb);
    let hyp = tp.arena_mut().mk_eq_typed(nat, sa, sb);
    let a_h = tp.assume(hyp);
    let eq_prev = prove_nat_suc_inj_step(tp, nl, pa, pb, a_h);
    let neq_prev = prove_nat_num_neq(tp, nl, a - 1, b - 1);
    let f = tp.not_elim(l, neq_prev, eq_prev);
    tp.not_intro(l, hyp, f)
}

fn prim_forall_elim(tp: &mut TheoryProof<'_>, th: Step, arg: TermId) -> Step {
    let (_, l_abs, r_abs) = tp.arena().dest_eq(th.concl).expect("prim_forall_elim eq");
    let r_arg = tp.refl(arg);
    let app = tp.mk_comb(th, r_arg);
    let bl = tp.beta(l_abs, arg);
    let br = tp.beta(r_abs, arg);
    let bl_s = tp.sym(bl);
    let eq_t = tp.trans_chain(&[bl_s, app, br]);
    let pt = tp.arena_mut().mk_true();
    let r_pt = {
        let (_, pl, _) = tp.arena().dest_eq(pt).expect("prim true");
        tp.refl(pl)
    };
    tp.eq_mp_rev(eq_t, r_pt)
}

// ============================================================================
// Admit Complete `Prov_HOLW` Theory into `Core`
// ============================================================================

pub fn admit_prov_holw(core: &mut Core) -> Result<ProvHolwHashes, CoreError> {
    let nat_list = admit_nat_list(core)?;
    let logic = nat_list.logic;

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

    // 2. Structured derivation tree primitives (`C_BPATH_HEAD`, `C_BPATH_TAIL`,
    //    `C_DERIV_ATOM`, `C_DERIV_UN`, `C_DERIV_BIN`, `C_DERIV_TAG`, `C_ENCODE_DERIV`)
    let mk_bpath_head_rhs = |a: &mut HolArena| -> TermId {
        let b = a.ty_bool();
        let l_b = ty_list(a, b);
        let vp = a.mk_fvar(0, l_b);
        let vh = a.mk_fvar(1, b);
        let vt = a.mk_fvar(2, l_b);
        let c_ht = mk_cons(a, b, vh, vt);
        let eq = a.mk_eq_typed(l_b, vp, c_ht);
        let ex_t = mk_c_exists(a, 2, l_b, eq);
        let pred = mk_lam(a, 1, b, ex_t);
        let ch = a.mk_const(CONST_CHOICE, vec![b]);
        let body = a.mk_app(ch, pred);
        mk_lam(a, 0, l_b, body)
    };
    let bpath_head_def = admit_or_reuse_def_const(
        core,
        C_BPATH_HEAD,
        0,
        register_prov_holw_sigs,
        mk_bpath_head_rhs,
    )?;
    let bpath_head_unfold = admit_unfold_eq(
        core,
        C_BPATH_HEAD,
        0,
        bpath_head_def,
        |a| vec![ty_list(a, a.ty_bool())],
        register_prov_holw_sigs,
        mk_bpath_head_rhs,
    )?;

    let mk_bpath_tail_rhs = |a: &mut HolArena| -> TermId {
        let b = a.ty_bool();
        let l_b = ty_list(a, b);
        let vp = a.mk_fvar(0, l_b);
        let vt = a.mk_fvar(1, l_b);
        let vh = a.mk_fvar(2, b);
        let c_ht = mk_cons(a, b, vh, vt);
        let eq = a.mk_eq_typed(l_b, vp, c_ht);
        let ex_h = mk_c_exists(a, 2, b, eq);
        let pred = mk_lam(a, 1, l_b, ex_h);
        let ch = a.mk_const(CONST_CHOICE, vec![l_b]);
        let body = a.mk_app(ch, pred);
        mk_lam(a, 0, l_b, body)
    };
    let bpath_tail_def = admit_or_reuse_def_const(
        core,
        C_BPATH_TAIL,
        0,
        register_prov_holw_sigs,
        mk_bpath_tail_rhs,
    )?;
    let bpath_tail_unfold = admit_unfold_eq(
        core,
        C_BPATH_TAIL,
        0,
        bpath_tail_def,
        |a| vec![ty_list(a, a.ty_bool())],
        register_prov_holw_sigs,
        mk_bpath_tail_rhs,
    )?;

    // `bpath_head_cons`: `∀h:Bool. ∀t:List<Bool>. C_BPATH_HEAD (CONS h t) = h`
    let bpath_head_cons = {
        let mut a = TheoryArena::new();
        register_prov_holw_sigs(&mut a);
        let b = a.ty_bool();
        let l_b = ty_list(&mut a, b);
        let vh = a.mk_fvar(0, b);
        let vt = a.mk_fvar(1, l_b);
        let cons_ht = mk_cons(&mut a, b, vh, vt);
        let head_u_concl = {
            let vp = a.mk_fvar(0, l_b);
            let h1 = a.mk_fvar(1, b);
            let t1 = a.mk_fvar(2, l_b);
            let c1 = mk_cons(&mut a, b, h1, t1);
            let eq = a.mk_eq_typed(l_b, vp, c1);
            let ex = mk_c_exists(&mut a, 2, l_b, eq);
            let pred = mk_lam(&mut a, 1, b, ex);
            let ch = a.mk_const(CONST_CHOICE, vec![b]);
            let rhs = a.mk_app(ch, pred);
            let hc = a.mk_const0(C_BPATH_HEAD);
            let lhs = a.mk_app(hc, vp);
            a.mk_eq_typed(b, lhs, rhs)
        };
        let vh2 = a.mk_fvar(2, b);
        let vt2 = a.mk_fvar(3, l_b);
        let body_ht_h2_t2 = {
            let c2 = mk_cons(&mut a, b, vh2, vt2);
            a.mk_eq_typed(l_b, cons_ht, c2)
        };
        let ex_t2 = mk_c_exists(&mut a, 3, l_b, body_ht_h2_t2);
        let pred = mk_lam(&mut a, 2, b, ex_t2);
        let ch = a.mk_const(CONST_CHOICE, vec![b]);
        let ch_p = a.mk_app(ch, pred);
        let body_at_vh_t2 = {
            let c2 = mk_cons(&mut a, b, vh, vt2);
            a.mk_eq_typed(l_b, cons_ht, c2)
        };
        let pred_t2 = mk_lam(&mut a, 3, l_b, body_at_vh_t2);
        let eq_ch_t2 = {
            let c2 = mk_cons(&mut a, b, ch_p, vt2);
            a.mk_eq_typed(l_b, cons_ht, c2)
        };

        let mut tp = TheoryProof::new(&mut a);
        let r_hu = tp.ref_thm_concl(bpath_head_unfold, head_u_concl);
        let u_cons = tp.inst_term(r_hu, vec![(0, l_b, cons_ht)]);
        let r_cons = tp.refl(cons_ht);
        let ex_wit = tp.exists_intro(&logic, l_b, pred_t2, vt, r_cons);
        let b_vh = tp.beta(pred, vh);
        let pred_vh = tp.eq_mp_rev(b_vh, ex_wit);
        let ch_imp = tp.choice_inst(&logic, b, pred, vh);
        let pred_ch = tp.mp(&logic, ch_imp, pred_vh);
        let b_ch = tp.beta(pred, ch_p);
        let ex_ch = tp.eq_mp(b_ch, pred_ch);
        let a_eq = tp.assume(eq_ch_t2);
        let inj = list_cons_inj_step(&mut tp, &nat_list, b, a_eq);
        let h_eq_ch = tp.conj_l(&logic, inj);
        let ch_eq_h = tp.sym(h_eq_ch);
        let ch_eq_h_el = tp.exists_elim(&logic, ex_ch, 3, l_b, ch_eq_h);
        let goal = tp.trans(u_cons, ch_eq_h_el);
        let _ = tp.forall_intro_many(&logic, &[(0, b), (1, l_b)], goal);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // `bpath_tail_cons`: `∀h:Bool. ∀t:List<Bool>. C_BPATH_TAIL (CONS h t) = t`
    let bpath_tail_cons = {
        let mut a = TheoryArena::new();
        register_prov_holw_sigs(&mut a);
        let b = a.ty_bool();
        let l_b = ty_list(&mut a, b);
        let vh = a.mk_fvar(0, b);
        let vt = a.mk_fvar(1, l_b);
        let cons_ht = mk_cons(&mut a, b, vh, vt);
        let tail_u_concl = {
            let vp = a.mk_fvar(0, l_b);
            let t1 = a.mk_fvar(1, l_b);
            let h1 = a.mk_fvar(2, b);
            let c1 = mk_cons(&mut a, b, h1, t1);
            let eq = a.mk_eq_typed(l_b, vp, c1);
            let ex = mk_c_exists(&mut a, 2, b, eq);
            let pred = mk_lam(&mut a, 1, l_b, ex);
            let ch = a.mk_const(CONST_CHOICE, vec![l_b]);
            let rhs = a.mk_app(ch, pred);
            let tc = a.mk_const0(C_BPATH_TAIL);
            let lhs = a.mk_app(tc, vp);
            a.mk_eq_typed(l_b, lhs, rhs)
        };
        let vt2 = a.mk_fvar(2, l_b);
        let vh2 = a.mk_fvar(3, b);
        let body_ht_h2_t2 = {
            let c2 = mk_cons(&mut a, b, vh2, vt2);
            a.mk_eq_typed(l_b, cons_ht, c2)
        };
        let ex_h2 = mk_c_exists(&mut a, 3, b, body_ht_h2_t2);
        let pred = mk_lam(&mut a, 2, l_b, ex_h2);
        let ch = a.mk_const(CONST_CHOICE, vec![l_b]);
        let ch_p = a.mk_app(ch, pred);
        let body_at_h2_vt = {
            let c2 = mk_cons(&mut a, b, vh2, vt);
            a.mk_eq_typed(l_b, cons_ht, c2)
        };
        let pred_h2 = mk_lam(&mut a, 3, b, body_at_h2_vt);
        let eq_h2_ch = {
            let c2 = mk_cons(&mut a, b, vh2, ch_p);
            a.mk_eq_typed(l_b, cons_ht, c2)
        };

        let mut tp = TheoryProof::new(&mut a);
        let r_tu = tp.ref_thm_concl(bpath_tail_unfold, tail_u_concl);
        let u_cons = tp.inst_term(r_tu, vec![(0, l_b, cons_ht)]);
        let r_cons = tp.refl(cons_ht);
        let ex_wit = tp.exists_intro(&logic, b, pred_h2, vh, r_cons);
        let b_vt = tp.beta(pred, vt);
        let pred_vt = tp.eq_mp_rev(b_vt, ex_wit);
        let ch_imp = tp.choice_inst(&logic, l_b, pred, vt);
        let pred_ch = tp.mp(&logic, ch_imp, pred_vt);
        let b_ch = tp.beta(pred, ch_p);
        let ex_ch = tp.eq_mp(b_ch, pred_ch);
        let a_eq = tp.assume(eq_h2_ch);
        let inj = list_cons_inj_step(&mut tp, &nat_list, b, a_eq);
        let t_eq_ch = tp.conj_r(&logic, inj);
        let ch_eq_t = tp.sym(t_eq_ch);
        let ch_eq_t_el = tp.exists_elim(&logic, ex_ch, 3, b, ch_eq_t);
        let goal = tp.trans(u_cons, ch_eq_t_el);
        let _ = tp.forall_intro_many(&logic, &[(0, b), (1, l_b)], goal);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    let mk_deriv_atom_rhs = |a: &mut HolArena| -> TermId {
        let (b, tb, nat) = (a.ty_bool(), a.ty_bytes(), ty_nat(a));
        let l_b = ty_list(a, b);
        let vb = a.mk_fvar(0, tb);
        let z = mk_nat_zero(a);
        let node = mk_pair(a, nat, tb, z, vb);
        mk_lam_many(a, &[(0, tb), (1, l_b)], node)
    };
    let deriv_atom_def = admit_or_reuse_def_const(
        core,
        C_DERIV_ATOM,
        0,
        register_prov_holw_sigs,
        mk_deriv_atom_rhs,
    )?;
    let deriv_atom_unfold = admit_unfold_eq(
        core,
        C_DERIV_ATOM,
        0,
        deriv_atom_def,
        |a| vec![a.ty_bytes(), ty_list(a, a.ty_bool())],
        register_prov_holw_sigs,
        mk_deriv_atom_rhs,
    )?;

    // C_DERIV_UN k phi x p := COND (p = NIL) (PAIR k phi) (x (TAIL p))
    let mk_deriv_un_rhs = |a: &mut HolArena| -> TermId {
        let (b, tb, nat) = (a.ty_bool(), a.ty_bytes(), ty_nat(a));
        let l_b = ty_list(a, b);
        let node_ty = ty_pair(a, nat, tb);
        let td = ty_hol_deriv(a);
        let vk = a.mk_fvar(0, nat);
        let vphi = a.mk_fvar(1, tb);
        let vx = a.mk_fvar(2, td);
        let vp = a.mk_fvar(3, l_b);
        let nil_b = mk_nil(a, b);
        let is_nil = a.mk_eq_typed(l_b, vp, nil_b);
        let root_node = mk_pair(a, nat, tb, vk, vphi);
        let tail_c = a.mk_const0(C_BPATH_TAIL);
        let tail_p = a.mk_app(tail_c, vp);
        let child = a.mk_app(vx, tail_p);
        let body = mk_c_cond(a, node_ty, is_nil, root_node, child);
        mk_lam_many(a, &[(0, nat), (1, tb), (2, td), (3, l_b)], body)
    };
    let deriv_un_def = admit_or_reuse_def_const(
        core,
        C_DERIV_UN,
        0,
        register_prov_holw_sigs,
        mk_deriv_un_rhs,
    )?;
    let deriv_un_unfold = admit_unfold_eq(
        core,
        C_DERIV_UN,
        0,
        deriv_un_def,
        |a| vec![ty_nat(a), a.ty_bytes(), ty_hol_deriv(a), ty_list(a, a.ty_bool())],
        register_prov_holw_sigs,
        mk_deriv_un_rhs,
    )?;

    // C_DERIV_BIN k phi x y p := COND (p = NIL) (PAIR k phi) (COND (HEAD p) (x (TAIL p)) (y (TAIL p)))
    let mk_deriv_bin_rhs = |a: &mut HolArena| -> TermId {
        let (b, tb, nat) = (a.ty_bool(), a.ty_bytes(), ty_nat(a));
        let l_b = ty_list(a, b);
        let node_ty = ty_pair(a, nat, tb);
        let td = ty_hol_deriv(a);
        let vk = a.mk_fvar(0, nat);
        let vphi = a.mk_fvar(1, tb);
        let vx = a.mk_fvar(2, td);
        let vy = a.mk_fvar(3, td);
        let vp = a.mk_fvar(4, l_b);
        let nil_b = mk_nil(a, b);
        let is_nil = a.mk_eq_typed(l_b, vp, nil_b);
        let root_node = mk_pair(a, nat, tb, vk, vphi);
        let head_c = a.mk_const0(C_BPATH_HEAD);
        let tail_c = a.mk_const0(C_BPATH_TAIL);
        let head_p = a.mk_app(head_c, vp);
        let tail_p = a.mk_app(tail_c, vp);
        let child_l = a.mk_app(vx, tail_p);
        let child_r = a.mk_app(vy, tail_p);
        let branch = mk_c_cond(a, node_ty, head_p, child_l, child_r);
        let body = mk_c_cond(a, node_ty, is_nil, root_node, branch);
        mk_lam_many(a, &[(0, nat), (1, tb), (2, td), (3, td), (4, l_b)], body)
    };
    let deriv_bin_def = admit_or_reuse_def_const(
        core,
        C_DERIV_BIN,
        0,
        register_prov_holw_sigs,
        mk_deriv_bin_rhs,
    )?;
    let deriv_bin_unfold = admit_unfold_eq(
        core,
        C_DERIV_BIN,
        0,
        deriv_bin_def,
        |a| {
            let td = ty_hol_deriv(a);
            vec![ty_nat(a), a.ty_bytes(), td, td, ty_list(a, a.ty_bool())]
        },
        register_prov_holw_sigs,
        mk_deriv_bin_rhs,
    )?;

    let mk_deriv_tag_rhs = |a: &mut HolArena| -> TermId {
        let (b, tb, nat) = (a.ty_bool(), a.ty_bytes(), ty_nat(a));
        let td = ty_hol_deriv(a);
        let vd = a.mk_fvar(0, td);
        let nil_b = mk_nil(a, b);
        let d_nil = a.mk_app(vd, nil_b);
        let tag = mk_fst(a, nat, tb, d_nil);
        mk_lam(a, 0, td, tag)
    };
    let deriv_tag_def = admit_or_reuse_def_const(
        core,
        C_DERIV_TAG,
        0,
        register_prov_holw_sigs,
        mk_deriv_tag_rhs,
    )?;
    let deriv_tag_unfold = admit_unfold_eq(
        core,
        C_DERIV_TAG,
        0,
        deriv_tag_def,
        |a| vec![ty_hol_deriv(a)],
        register_prov_holw_sigs,
        mk_deriv_tag_rhs,
    )?;

    // REAL canonical conclusion extractor: `C_ENCODE_DERIV := λd:HolDeriv. SND (d NIL)` (NO CHOICE stub!)
    let mk_encode_deriv_rhs = |a: &mut HolArena| -> TermId {
        let (b, tb, nat) = (a.ty_bool(), a.ty_bytes(), ty_nat(a));
        let td = ty_hol_deriv(a);
        let vd = a.mk_fvar(0, td);
        let nil_b = mk_nil(a, b);
        let d_nil = a.mk_app(vd, nil_b);
        let concl_b = mk_snd(a, nat, tb, d_nil);
        mk_lam(a, 0, td, concl_b)
    };
    let encode_deriv_def = admit_or_reuse_def_const(
        core,
        C_ENCODE_DERIV,
        0,
        register_prov_holw_sigs,
        mk_encode_deriv_rhs,
    )?;
    let encode_deriv_unfold = admit_unfold_eq(
        core,
        C_ENCODE_DERIV,
        0,
        encode_deriv_def,
        |a| vec![ty_hol_deriv(a)],
        register_prov_holw_sigs,
        mk_encode_deriv_rhs,
    )?;

    // Reusable unfold conclusion builders
    let deriv_tag_u_concl = |a: &mut HolArena| -> TermId {
        let (b, tb, nat) = (a.ty_bool(), a.ty_bytes(), ty_nat(a));
        let td = ty_hol_deriv(a);
        let vd = a.mk_fvar(0, td);
        let tc = a.mk_const0(C_DERIV_TAG);
        let lhs = a.mk_app(tc, vd);
        let nil_b = mk_nil(a, b);
        let d_nil = a.mk_app(vd, nil_b);
        let rhs = mk_fst(a, nat, tb, d_nil);
        a.mk_eq_typed(nat, lhs, rhs)
    };
    let encode_deriv_u_concl = |a: &mut HolArena| -> TermId {
        let (b, tb, nat) = (a.ty_bool(), a.ty_bytes(), ty_nat(a));
        let td = ty_hol_deriv(a);
        let vd = a.mk_fvar(0, td);
        let ec = a.mk_const0(C_ENCODE_DERIV);
        let lhs = a.mk_app(ec, vd);
        let nil_b = mk_nil(a, b);
        let d_nil = a.mk_app(vd, nil_b);
        let rhs = mk_snd(a, nat, tb, d_nil);
        a.mk_eq_typed(tb, lhs, rhs)
    };
    let deriv_atom_u_concl = |a: &mut HolArena| -> TermId {
        let (b, tb, nat) = (a.ty_bool(), a.ty_bytes(), ty_nat(a));
        let l_b = ty_list(a, b);
        let node_ty = ty_pair(a, nat, tb);
        let vb = a.mk_fvar(0, tb);
        let vp = a.mk_fvar(1, l_b);
        let ac = a.mk_const0(C_DERIV_ATOM);
        let lhs = mk_app2(a, ac, vb, vp);
        let z = mk_nat_zero(a);
        let rhs = mk_pair(a, nat, tb, z, vb);
        a.mk_eq_typed(node_ty, lhs, rhs)
    };
    let deriv_un_u_concl = |a: &mut HolArena| -> TermId {
        let (b, tb, nat) = (a.ty_bool(), a.ty_bytes(), ty_nat(a));
        let l_b = ty_list(a, b);
        let node_ty = ty_pair(a, nat, tb);
        let td = ty_hol_deriv(a);
        let vk = a.mk_fvar(0, nat);
        let vphi = a.mk_fvar(1, tb);
        let vx = a.mk_fvar(2, td);
        let vp = a.mk_fvar(3, l_b);
        let uc = a.mk_const0(C_DERIV_UN);
        let lhs = mk_app_many(a, uc, &[vk, vphi, vx, vp]);
        let nil_b = mk_nil(a, b);
        let is_nil = a.mk_eq_typed(l_b, vp, nil_b);
        let root_node = mk_pair(a, nat, tb, vk, vphi);
        let tail_c = a.mk_const0(C_BPATH_TAIL);
        let tail_p = a.mk_app(tail_c, vp);
        let child = a.mk_app(vx, tail_p);
        let rhs = mk_c_cond(a, node_ty, is_nil, root_node, child);
        a.mk_eq_typed(node_ty, lhs, rhs)
    };
    let deriv_bin_u_concl = |a: &mut HolArena| -> TermId {
        let (b, tb, nat) = (a.ty_bool(), a.ty_bytes(), ty_nat(a));
        let l_b = ty_list(a, b);
        let node_ty = ty_pair(a, nat, tb);
        let td = ty_hol_deriv(a);
        let vk = a.mk_fvar(0, nat);
        let vphi = a.mk_fvar(1, tb);
        let vx = a.mk_fvar(2, td);
        let vy = a.mk_fvar(3, td);
        let vp = a.mk_fvar(4, l_b);
        let bc = a.mk_const0(C_DERIV_BIN);
        let lhs = mk_app_many(a, bc, &[vk, vphi, vx, vy, vp]);
        let nil_b = mk_nil(a, b);
        let is_nil = a.mk_eq_typed(l_b, vp, nil_b);
        let root_node = mk_pair(a, nat, tb, vk, vphi);
        let head_c = a.mk_const0(C_BPATH_HEAD);
        let tail_c = a.mk_const0(C_BPATH_TAIL);
        let head_p = a.mk_app(head_c, vp);
        let tail_p = a.mk_app(tail_c, vp);
        let child_l = a.mk_app(vx, tail_p);
        let child_r = a.mk_app(vy, tail_p);
        let branch = mk_c_cond(a, node_ty, head_p, child_l, child_r);
        let rhs = mk_c_cond(a, node_ty, is_nil, root_node, branch);
        a.mk_eq_typed(node_ty, lhs, rhs)
    };

    // Tag & conclusion projection theorems for Atom / Un / Bin
    let prove_atom_proj = |core: &mut Core, is_tag: bool| -> Result<Hash, CoreError> {
        let mut a = TheoryArena::new();
        register_prov_holw_sigs(&mut a);
        let (b, tb, nat) = (a.ty_bool(), a.ty_bytes(), ty_nat(&mut a));
        let l_b = ty_list(&mut a, b);
        let td = ty_hol_deriv(&mut a);
        let vb = a.mk_fvar(0, tb);
        let ac = a.mk_const0(C_DERIV_ATOM);
        let atom_b = a.mk_app(ac, vb);
        let nil_b = mk_nil(&mut a, b);
        let z = mk_nat_zero(&mut a);
        let pair_p = a.mk_const(
            if is_tag { crate::logic::C_FST } else { crate::logic::C_SND },
            vec![nat, tb],
        );
        let pu_c = if is_tag { deriv_tag_u_concl(&mut a) } else { encode_deriv_u_concl(&mut a) };
        let au_c = deriv_atom_u_concl(&mut a);

        let mut tp = TheoryProof::new(&mut a);
        let r_pu = tp.ref_thm_concl(if is_tag { deriv_tag_unfold } else { encode_deriv_unfold }, pu_c);
        let u_p = tp.inst_term(r_pu, vec![(0, td, atom_b)]);
        let r_au = tp.ref_thm_concl(deriv_atom_unfold, au_c);
        let u_a = tp.inst_term(r_au, vec![(0, tb, vb), (1, l_b, nil_b)]);
        let p_eq = tp.app_eq(pair_p, u_a);
        let ps = if is_tag {
            tp.fst_pair_step(&logic, nat, tb, z, vb)
        } else {
            tp.snd_pair_step(&logic, nat, tb, z, vb)
        };
        let goal = tp.trans_chain(&[u_p, p_eq, ps]);
        let _ = tp.forall_intro(&logic, 0, tb, goal);
        Ok(core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash)
    };
    let deriv_tag_atom = prove_atom_proj(core, true)?;
    let deriv_concl_atom = prove_atom_proj(core, false)?;

    let prove_un_proj = |core: &mut Core, is_tag: bool| -> Result<Hash, CoreError> {
        let mut a = TheoryArena::new();
        register_prov_holw_sigs(&mut a);
        let (b, tb, nat) = (a.ty_bool(), a.ty_bytes(), ty_nat(&mut a));
        let l_b = ty_list(&mut a, b);
        let node_ty = ty_pair(&mut a, nat, tb);
        let td = ty_hol_deriv(&mut a);
        let vk = a.mk_fvar(0, nat);
        let vphi = a.mk_fvar(1, tb);
        let vx = a.mk_fvar(2, td);
        let uc = a.mk_const0(C_DERIV_UN);
        let un_kpx = mk_app3(&mut a, uc, vk, vphi, vx);
        let nil_b = mk_nil(&mut a, b);
        let root_node = mk_pair(&mut a, nat, tb, vk, vphi);
        let tail_c = a.mk_const0(C_BPATH_TAIL);
        let tail_nil = a.mk_app(tail_c, nil_b);
        let child_nil = a.mk_app(vx, tail_nil);
        let cond_c = a.mk_const(C_COND, vec![node_ty]);
        let pair_p = a.mk_const(
            if is_tag { crate::logic::C_FST } else { crate::logic::C_SND },
            vec![nat, tb],
        );
        let pu_c = if is_tag { deriv_tag_u_concl(&mut a) } else { encode_deriv_u_concl(&mut a) };
        let uu_c = deriv_un_u_concl(&mut a);

        let mut tp = TheoryProof::new(&mut a);
        let r_pu = tp.ref_thm_concl(if is_tag { deriv_tag_unfold } else { encode_deriv_unfold }, pu_c);
        let u_p = tp.inst_term(r_pu, vec![(0, td, un_kpx)]);
        let r_uu = tp.ref_thm_concl(deriv_un_unfold, uu_c);
        let u_u = tp.inst_term(
            r_uu,
            vec![(0, nat, vk), (1, tb, vphi), (2, td, vx), (3, l_b, nil_b)],
        );
        let r_nil = tp.refl(nil_b);
        let tr = tp.truth(&logic);
        let eq_tr = tp.deduct(r_nil, tr);
        let c1 = tp.app_eq(cond_c, eq_tr);
        let r_rn = tp.refl(root_node);
        let r_cn = tp.refl(child_nil);
        let c2 = tp.mk_comb(c1, r_rn);
        let c3 = tp.mk_comb(c2, r_cn);
        let ct = tp.cond_true_step(&logic, node_ty, root_node, child_nil);
        let un_eq_root = tp.trans_chain(&[u_u, c3, ct]);
        let p_eq = tp.app_eq(pair_p, un_eq_root);
        let ps = if is_tag {
            tp.fst_pair_step(&logic, nat, tb, vk, vphi)
        } else {
            tp.snd_pair_step(&logic, nat, tb, vk, vphi)
        };
        let goal = tp.trans_chain(&[u_p, p_eq, ps]);
        let _ = tp.forall_intro_many(&logic, &[(0, nat), (1, tb), (2, td)], goal);
        Ok(core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash)
    };
    let deriv_tag_un = prove_un_proj(core, true)?;
    let deriv_concl_un = prove_un_proj(core, false)?;

    let prove_bin_proj = |core: &mut Core, is_tag: bool| -> Result<Hash, CoreError> {
        let mut a = TheoryArena::new();
        register_prov_holw_sigs(&mut a);
        let (b, tb, nat) = (a.ty_bool(), a.ty_bytes(), ty_nat(&mut a));
        let l_b = ty_list(&mut a, b);
        let node_ty = ty_pair(&mut a, nat, tb);
        let td = ty_hol_deriv(&mut a);
        let vk = a.mk_fvar(0, nat);
        let vphi = a.mk_fvar(1, tb);
        let vx = a.mk_fvar(2, td);
        let vy = a.mk_fvar(3, td);
        let bc = a.mk_const0(C_DERIV_BIN);
        let bin_kpxy = mk_app_many(&mut a, bc, &[vk, vphi, vx, vy]);
        let nil_b = mk_nil(&mut a, b);
        let root_node = mk_pair(&mut a, nat, tb, vk, vphi);
        let head_c = a.mk_const0(C_BPATH_HEAD);
        let tail_c = a.mk_const0(C_BPATH_TAIL);
        let head_nil = a.mk_app(head_c, nil_b);
        let tail_nil = a.mk_app(tail_c, nil_b);
        let cl = a.mk_app(vx, tail_nil);
        let cr = a.mk_app(vy, tail_nil);
        let branch = mk_c_cond(&mut a, node_ty, head_nil, cl, cr);
        let cond_c = a.mk_const(C_COND, vec![node_ty]);
        let pair_p = a.mk_const(
            if is_tag { crate::logic::C_FST } else { crate::logic::C_SND },
            vec![nat, tb],
        );
        let pu_c = if is_tag { deriv_tag_u_concl(&mut a) } else { encode_deriv_u_concl(&mut a) };
        let bu_c = deriv_bin_u_concl(&mut a);

        let mut tp = TheoryProof::new(&mut a);
        let r_pu = tp.ref_thm_concl(if is_tag { deriv_tag_unfold } else { encode_deriv_unfold }, pu_c);
        let u_p = tp.inst_term(r_pu, vec![(0, td, bin_kpxy)]);
        let r_bu = tp.ref_thm_concl(deriv_bin_unfold, bu_c);
        let u_b = tp.inst_term(
            r_bu,
            vec![
                (0, nat, vk),
                (1, tb, vphi),
                (2, td, vx),
                (3, td, vy),
                (4, l_b, nil_b),
            ],
        );
        let r_nil = tp.refl(nil_b);
        let tr = tp.truth(&logic);
        let eq_tr = tp.deduct(r_nil, tr);
        let c1 = tp.app_eq(cond_c, eq_tr);
        let r_rn = tp.refl(root_node);
        let r_br = tp.refl(branch);
        let c2 = tp.mk_comb(c1, r_rn);
        let c3 = tp.mk_comb(c2, r_br);
        let ct = tp.cond_true_step(&logic, node_ty, root_node, branch);
        let bin_eq_root = tp.trans_chain(&[u_b, c3, ct]);
        let p_eq = tp.app_eq(pair_p, bin_eq_root);
        let ps = if is_tag {
            tp.fst_pair_step(&logic, nat, tb, vk, vphi)
        } else {
            tp.snd_pair_step(&logic, nat, tb, vk, vphi)
        };
        let goal = tp.trans_chain(&[u_p, p_eq, ps]);
        let _ = tp.forall_intro_many(&logic, &[(0, nat), (1, tb), (2, td), (3, td)], goal);
        Ok(core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash)
    };
    let deriv_tag_bin = prove_bin_proj(core, true)?;
    let deriv_concl_bin = prove_bin_proj(core, false)?;

    // `deriv_atom_inj`: `∀b1 b2:Bytes. C_DERIV_ATOM b1 = C_DERIV_ATOM b2 ==> b1 = b2`
    let deriv_atom_inj = {
        let mut a = TheoryArena::new();
        register_prov_holw_sigs(&mut a);
        let (b, tb, nat) = (a.ty_bool(), a.ty_bytes(), ty_nat(&mut a));
        let l_b = ty_list(&mut a, b);
        let td = ty_hol_deriv(&mut a);
        let vb1 = a.mk_fvar(0, tb);
        let vb2 = a.mk_fvar(1, tb);
        let ac = a.mk_const0(C_DERIV_ATOM);
        let a1 = a.mk_app(ac, vb1);
        let a2 = a.mk_app(ac, vb2);
        let hyp = a.mk_eq_typed(td, a1, a2);
        let nil_b = mk_nil(&mut a, b);
        let z = mk_nat_zero(&mut a);
        let snd_c = a.mk_const(crate::logic::C_SND, vec![nat, tb]);
        let au_c = deriv_atom_u_concl(&mut a);

        let mut tp = TheoryProof::new(&mut a);
        let a_h = tp.assume(hyp);
        let r_nil = tp.refl(nil_b);
        let at_nil = tp.mk_comb(a_h, r_nil);
        let r_au = tp.ref_thm_concl(deriv_atom_unfold, au_c);
        let u1 = tp.inst_term(r_au, vec![(0, tb, vb1), (1, l_b, nil_b)]);
        let u2 = tp.inst_term(r_au, vec![(0, tb, vb2), (1, l_b, nil_b)]);
        let u1_s = tp.sym(u1);
        let p_eq = tp.trans_chain(&[u1_s, at_nil, u2]);
        let snd_eq = tp.app_eq(snd_c, p_eq);
        let s1 = tp.snd_pair_step(&logic, nat, tb, z, vb1);
        let s2 = tp.snd_pair_step(&logic, nat, tb, z, vb2);
        let s1_s = tp.sym(s1);
        let b_eq = tp.trans_chain(&[s1_s, snd_eq, s2]);
        let imp = tp.disch(&logic, hyp, b_eq);
        let _ = tp.forall_intro_many(&logic, &[(0, tb), (1, tb)], imp);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    let bpath_head_cons_concl = |a: &mut HolArena| -> TermId {
        let b = a.ty_bool();
        let l_b = ty_list(a, b);
        let vh = a.mk_fvar(0, b);
        let vt = a.mk_fvar(1, l_b);
        let hc = a.mk_const0(C_BPATH_HEAD);
        let c = mk_cons(a, b, vh, vt);
        let lhs = a.mk_app(hc, c);
        let eq = a.mk_eq_typed(b, lhs, vh);
        mk_forall_many(a, &[(0, b), (1, l_b)], eq)
    };
    let bpath_tail_cons_concl = |a: &mut HolArena| -> TermId {
        let b = a.ty_bool();
        let l_b = ty_list(a, b);
        let vh = a.mk_fvar(0, b);
        let vt = a.mk_fvar(1, l_b);
        let tc = a.mk_const0(C_BPATH_TAIL);
        let c = mk_cons(a, b, vh, vt);
        let lhs = a.mk_app(tc, c);
        let eq = a.mk_eq_typed(l_b, lhs, vt);
        mk_forall_many(a, &[(0, b), (1, l_b)], eq)
    };

    // `deriv_un_child`: `∀k phi x p. C_DERIV_UN k phi x (CONS TRUE p) = x p`
    let deriv_un_child = {
        let mut a = TheoryArena::new();
        register_prov_holw_sigs(&mut a);
        let (b, tb, nat) = (a.ty_bool(), a.ty_bytes(), ty_nat(&mut a));
        let l_b = ty_list(&mut a, b);
        let node_ty = ty_pair(&mut a, nat, tb);
        let td = ty_hol_deriv(&mut a);
        let vk = a.mk_fvar(0, nat);
        let vphi = a.mk_fvar(1, tb);
        let vx = a.mk_fvar(2, td);
        let vp = a.mk_fvar(3, l_b);
        let ct = mk_c_true(&mut a);
        let ctp = mk_cons(&mut a, b, ct, vp);
        let root_node = mk_pair(&mut a, nat, tb, vk, vphi);
        let tail_c = a.mk_const0(C_BPATH_TAIL);
        let tail_ctp = a.mk_app(tail_c, ctp);
        let child_ctp = a.mk_app(vx, tail_ctp);
        let cond_c = a.mk_const(C_COND, vec![node_ty]);
        let uu_c = deriv_un_u_concl(&mut a);
        let tc_c = bpath_tail_cons_concl(&mut a);

        let mut tp = TheoryProof::new(&mut a);
        let r_uu = tp.ref_thm_concl(deriv_un_unfold, uu_c);
        let u = tp.inst_term(
            r_uu,
            vec![(0, nat, vk), (1, tb, vphi), (2, td, vx), (3, l_b, ctp)],
        );
        let neq = list_cons_neq_nil_step(&mut tp, &nat_list, b, ct, vp);
        let eq_f = not_to_eq_false(&mut tp, &logic, neq);
        let c1 = tp.app_eq(cond_c, eq_f);
        let r_rn = tp.refl(root_node);
        let r_cc = tp.refl(child_ctp);
        let c2 = tp.mk_comb(c1, r_rn);
        let c3 = tp.mk_comb(c2, r_cc);
        let cf = tp.cond_false_step(&logic, node_ty, root_node, child_ctp);
        let r_tc = tp.ref_thm_concl(bpath_tail_cons, tc_c);
        let tail_eq = tp.forall_elim_many(&logic, r_tc, &[ct, vp]);
        let x_eq = tp.app_eq(vx, tail_eq);
        let goal = tp.trans_chain(&[u, c3, cf, x_eq]);
        let _ = tp.forall_intro_many(&logic, &[(0, nat), (1, tb), (2, td), (3, l_b)], goal);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    let prove_deriv_bin_branch = |core: &mut Core, is_left: bool| -> Result<Hash, CoreError> {
        let mut a = TheoryArena::new();
        register_prov_holw_sigs(&mut a);
        let (b, tb, nat) = (a.ty_bool(), a.ty_bytes(), ty_nat(&mut a));
        let l_b = ty_list(&mut a, b);
        let node_ty = ty_pair(&mut a, nat, tb);
        let td = ty_hol_deriv(&mut a);
        let vk = a.mk_fvar(0, nat);
        let vphi = a.mk_fvar(1, tb);
        let vx = a.mk_fvar(2, td);
        let vy = a.mk_fvar(3, td);
        let vp = a.mk_fvar(4, l_b);
        let flag = if is_left { mk_c_true(&mut a) } else { mk_c_false(&mut a) };
        let cfp = mk_cons(&mut a, b, flag, vp);
        let root_node = mk_pair(&mut a, nat, tb, vk, vphi);
        let head_c = a.mk_const0(C_BPATH_HEAD);
        let tail_c = a.mk_const0(C_BPATH_TAIL);
        let head_cfp = a.mk_app(head_c, cfp);
        let tail_cfp = a.mk_app(tail_c, cfp);
        let cl = a.mk_app(vx, tail_cfp);
        let cr = a.mk_app(vy, tail_cfp);
        let branch = mk_c_cond(&mut a, node_ty, head_cfp, cl, cr);
        let cond_c = a.mk_const(C_COND, vec![node_ty]);
        let bu_c = deriv_bin_u_concl(&mut a);
        let hc_c = bpath_head_cons_concl(&mut a);
        let tc_c = bpath_tail_cons_concl(&mut a);

        let mut tp = TheoryProof::new(&mut a);
        let r_bu = tp.ref_thm_concl(deriv_bin_unfold, bu_c);
        let u = tp.inst_term(
            r_bu,
            vec![
                (0, nat, vk),
                (1, tb, vphi),
                (2, td, vx),
                (3, td, vy),
                (4, l_b, cfp),
            ],
        );
        let neq = list_cons_neq_nil_step(&mut tp, &nat_list, b, flag, vp);
        let eq_f = not_to_eq_false(&mut tp, &logic, neq);
        let c1 = tp.app_eq(cond_c, eq_f);
        let r_rn = tp.refl(root_node);
        let r_br = tp.refl(branch);
        let c2 = tp.mk_comb(c1, r_rn);
        let c3 = tp.mk_comb(c2, r_br);
        let cf_outer = tp.cond_false_step(&logic, node_ty, root_node, branch);

        let r_hc = tp.ref_thm_concl(bpath_head_cons, hc_c);
        let head_eq = tp.forall_elim_many(&logic, r_hc, &[flag, vp]);
        let i1 = tp.app_eq(cond_c, head_eq);
        let r_cl = tp.refl(cl);
        let r_cr = tp.refl(cr);
        let i2 = tp.mk_comb(i1, r_cl);
        let i3 = tp.mk_comb(i2, r_cr);
        let cond_in = if is_left {
            tp.cond_true_step(&logic, node_ty, cl, cr)
        } else {
            tp.cond_false_step(&logic, node_ty, cl, cr)
        };
        let r_tc = tp.ref_thm_concl(bpath_tail_cons, tc_c);
        let tail_eq = tp.forall_elim_many(&logic, r_tc, &[flag, vp]);
        let child_eq = tp.app_eq(if is_left { vx } else { vy }, tail_eq);
        let goal = tp.trans_chain(&[u, c3, cf_outer, i3, cond_in, child_eq]);
        let _ = tp.forall_intro_many(
            &logic,
            &[(0, nat), (1, tb), (2, td), (3, td), (4, l_b)],
            goal,
        );
        Ok(core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash)
    };
    let deriv_bin_left = prove_deriv_bin_branch(core, true)?;
    let deriv_bin_right = prove_deriv_bin_branch(core, false)?;

    let tag_un_concl_fn = |a: &mut HolArena| -> TermId {
        let (nat, tb, td) = (ty_nat(a), a.ty_bytes(), ty_hol_deriv(a));
        let uc = a.mk_const0(C_DERIV_UN);
        let tc = a.mk_const0(C_DERIV_TAG);
        let k = a.mk_fvar(0, nat);
        let phi = a.mk_fvar(1, tb);
        let x = a.mk_fvar(2, td);
        let ukpx = mk_app3(a, uc, k, phi, x);
        let t_ukpx = a.mk_app(tc, ukpx);
        let eq = a.mk_eq_typed(nat, t_ukpx, k);
        mk_forall_many(a, &[(0, nat), (1, tb), (2, td)], eq)
    };
    let concl_un_concl_fn = |a: &mut HolArena| -> TermId {
        let (nat, tb, td) = (ty_nat(a), a.ty_bytes(), ty_hol_deriv(a));
        let uc = a.mk_const0(C_DERIV_UN);
        let ec = a.mk_const0(C_ENCODE_DERIV);
        let k = a.mk_fvar(0, nat);
        let phi = a.mk_fvar(1, tb);
        let x = a.mk_fvar(2, td);
        let ukpx = mk_app3(a, uc, k, phi, x);
        let e_ukpx = a.mk_app(ec, ukpx);
        let eq = a.mk_eq_typed(tb, e_ukpx, phi);
        mk_forall_many(a, &[(0, nat), (1, tb), (2, td)], eq)
    };
    let tag_bin_concl_fn = |a: &mut HolArena| -> TermId {
        let (nat, tb, td) = (ty_nat(a), a.ty_bytes(), ty_hol_deriv(a));
        let bc = a.mk_const0(C_DERIV_BIN);
        let tc = a.mk_const0(C_DERIV_TAG);
        let k = a.mk_fvar(0, nat);
        let phi = a.mk_fvar(1, tb);
        let x = a.mk_fvar(2, td);
        let y = a.mk_fvar(3, td);
        let bkpxy = mk_app_many(a, bc, &[k, phi, x, y]);
        let t_bkpxy = a.mk_app(tc, bkpxy);
        let eq = a.mk_eq_typed(nat, t_bkpxy, k);
        mk_forall_many(a, &[(0, nat), (1, tb), (2, td), (3, td)], eq)
    };
    let concl_bin_concl_fn = |a: &mut HolArena| -> TermId {
        let (nat, tb, td) = (ty_nat(a), a.ty_bytes(), ty_hol_deriv(a));
        let bc = a.mk_const0(C_DERIV_BIN);
        let ec = a.mk_const0(C_ENCODE_DERIV);
        let k = a.mk_fvar(0, nat);
        let phi = a.mk_fvar(1, tb);
        let x = a.mk_fvar(2, td);
        let y = a.mk_fvar(3, td);
        let bkpxy = mk_app_many(a, bc, &[k, phi, x, y]);
        let e_bkpxy = a.mk_app(ec, bkpxy);
        let eq = a.mk_eq_typed(tb, e_bkpxy, phi);
        mk_forall_many(a, &[(0, nat), (1, tb), (2, td), (3, td)], eq)
    };

    // `deriv_un_inj`: `∀k1 k2 phi1 phi2 x1 x2. C_DERIV_UN k1 phi1 x1 = C_DERIV_UN k2 phi2 x2 ==> k1=k2 ∧ (phi1=phi2 ∧ x1=x2)`
    let deriv_un_inj = {
        let mut a = TheoryArena::new();
        register_prov_holw_sigs(&mut a);
        let (b, tb, nat) = (a.ty_bool(), a.ty_bytes(), ty_nat(&mut a));
        let l_b = ty_list(&mut a, b);
        let node_ty = ty_pair(&mut a, nat, tb);
        let td = ty_hol_deriv(&mut a);
        let (vk1, vk2, vp1, vp2, vx1, vx2, vp) = (
            a.mk_fvar(0, nat),
            a.mk_fvar(1, nat),
            a.mk_fvar(2, tb),
            a.mk_fvar(3, tb),
            a.mk_fvar(4, td),
            a.mk_fvar(5, td),
            a.mk_fvar(6, l_b),
        );
        let uc = a.mk_const0(C_DERIV_UN);
        let tc = a.mk_const0(C_DERIV_TAG);
        let ec = a.mk_const0(C_ENCODE_DERIV);
        let u1 = mk_app3(&mut a, uc, vk1, vp1, vx1);
        let u2 = mk_app3(&mut a, uc, vk2, vp2, vx2);
        let hyp = a.mk_eq_typed(td, u1, u2);
        let ct = mk_c_true(&mut a);
        let ctp = mk_cons(&mut a, b, ct, vp);
        let tu_c = tag_un_concl_fn(&mut a);
        let cu_c = concl_un_concl_fn(&mut a);
        let un_child_concl = {
            let k = a.mk_fvar(0, nat);
            let phi = a.mk_fvar(1, tb);
            let x = a.mk_fvar(2, td);
            let p = a.mk_fvar(3, l_b);
            let cp = mk_cons(&mut a, b, ct, p);
            let lhs = mk_app_many(&mut a, uc, &[k, phi, x, cp]);
            let rhs = a.mk_app(x, p);
            let eq = a.mk_eq_typed(node_ty, lhs, rhs);
            mk_forall_many(&mut a, &[(0, nat), (1, tb), (2, td), (3, l_b)], eq)
        };

        let mut tp = TheoryProof::new(&mut a);
        let a_h = tp.assume(hyp);
        let tag_eq_raw = tp.app_eq(tc, a_h);
        let r_tu = tp.ref_thm_concl(deriv_tag_un, tu_c);
        let t1 = tp.forall_elim_many(&logic, r_tu, &[vk1, vp1, vx1]);
        let t2 = tp.forall_elim_many(&logic, r_tu, &[vk2, vp2, vx2]);
        let t1_s = tp.sym(t1);
        let k_eq = tp.trans_chain(&[t1_s, tag_eq_raw, t2]);

        let enc_eq_raw = tp.app_eq(ec, a_h);
        let r_cu = tp.ref_thm_concl(deriv_concl_un, cu_c);
        let e1 = tp.forall_elim_many(&logic, r_cu, &[vk1, vp1, vx1]);
        let e2 = tp.forall_elim_many(&logic, r_cu, &[vk2, vp2, vx2]);
        let e1_s = tp.sym(e1);
        let phi_eq = tp.trans_chain(&[e1_s, enc_eq_raw, e2]);

        let r_ctp = tp.refl(ctp);
        let app_eq = tp.mk_comb(a_h, r_ctp);
        let r_ch = tp.ref_thm_concl(deriv_un_child, un_child_concl);
        let ch1 = tp.forall_elim_many(&logic, r_ch, &[vk1, vp1, vx1, vp]);
        let ch2 = tp.forall_elim_many(&logic, r_ch, &[vk2, vp2, vx2, vp]);
        let ch1_s = tp.sym(ch1);
        let xp_eq = tp.trans_chain(&[ch1_s, app_eq, ch2]);
        let all_xp = tp.forall_intro(&logic, 6, l_b, xp_eq);
        let x_eq = fun_ext_step(&mut tp, &logic, l_b, node_ty, vx1, vx2, all_xp);

        let px_eq = tp.conj(&logic, phi_eq, x_eq);
        let all = tp.conj(&logic, k_eq, px_eq);
        let imp = tp.disch(&logic, hyp, all);
        let _ = tp.forall_intro_many(
            &logic,
            &[(0, nat), (1, nat), (2, tb), (3, tb), (4, td), (5, td)],
            imp,
        );
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // `deriv_bin_inj`: `∀k1 k2 phi1 phi2 x1 y1 x2 y2. ... ==> k1=k2 ∧ (phi1=phi2 ∧ (x1=x2 ∧ y1=y2))`
    let deriv_bin_inj = {
        let mut a = TheoryArena::new();
        register_prov_holw_sigs(&mut a);
        let (b, tb, nat) = (a.ty_bool(), a.ty_bytes(), ty_nat(&mut a));
        let l_b = ty_list(&mut a, b);
        let node_ty = ty_pair(&mut a, nat, tb);
        let td = ty_hol_deriv(&mut a);
        let (vk1, vk2, vp1, vp2, vx1, vy1, vx2, vy2, vp) = (
            a.mk_fvar(0, nat),
            a.mk_fvar(1, nat),
            a.mk_fvar(2, tb),
            a.mk_fvar(3, tb),
            a.mk_fvar(4, td),
            a.mk_fvar(5, td),
            a.mk_fvar(6, td),
            a.mk_fvar(7, td),
            a.mk_fvar(8, l_b),
        );
        let bc = a.mk_const0(C_DERIV_BIN);
        let tc = a.mk_const0(C_DERIV_TAG);
        let ec = a.mk_const0(C_ENCODE_DERIV);
        let b1 = mk_app_many(&mut a, bc, &[vk1, vp1, vx1, vy1]);
        let b2 = mk_app_many(&mut a, bc, &[vk2, vp2, vx2, vy2]);
        let hyp = a.mk_eq_typed(td, b1, b2);
        let ct = mk_c_true(&mut a);
        let cf = mk_c_false(&mut a);
        let ctp = mk_cons(&mut a, b, ct, vp);
        let cfp = mk_cons(&mut a, b, cf, vp);
        let tb_c = tag_bin_concl_fn(&mut a);
        let cb_c = concl_bin_concl_fn(&mut a);
        let bin_branch_concl = |a: &mut HolArena, is_left: bool| -> TermId {
            let k = a.mk_fvar(0, nat);
            let phi = a.mk_fvar(1, tb);
            let x = a.mk_fvar(2, td);
            let y = a.mk_fvar(3, td);
            let p = a.mk_fvar(4, l_b);
            let fl = if is_left { ct } else { cf };
            let cp = mk_cons(a, b, fl, p);
            let lhs = mk_app_many(a, bc, &[k, phi, x, y, cp]);
            let rhs = a.mk_app(if is_left { x } else { y }, p);
            let eq = a.mk_eq_typed(node_ty, lhs, rhs);
            mk_forall_many(a, &[(0, nat), (1, tb), (2, td), (3, td), (4, l_b)], eq)
        };
        let bl_c = bin_branch_concl(&mut a, true);
        let br_c = bin_branch_concl(&mut a, false);

        let mut tp = TheoryProof::new(&mut a);
        let a_h = tp.assume(hyp);
        let tag_eq_raw = tp.app_eq(tc, a_h);
        let r_tb = tp.ref_thm_concl(deriv_tag_bin, tb_c);
        let t1 = tp.forall_elim_many(&logic, r_tb, &[vk1, vp1, vx1, vy1]);
        let t2 = tp.forall_elim_many(&logic, r_tb, &[vk2, vp2, vx2, vy2]);
        let t1_s = tp.sym(t1);
        let k_eq = tp.trans_chain(&[t1_s, tag_eq_raw, t2]);

        let enc_eq_raw = tp.app_eq(ec, a_h);
        let r_cb = tp.ref_thm_concl(deriv_concl_bin, cb_c);
        let e1 = tp.forall_elim_many(&logic, r_cb, &[vk1, vp1, vx1, vy1]);
        let e2 = tp.forall_elim_many(&logic, r_cb, &[vk2, vp2, vx2, vy2]);
        let e1_s = tp.sym(e1);
        let phi_eq = tp.trans_chain(&[e1_s, enc_eq_raw, e2]);

        let r_ctp = tp.refl(ctp);
        let app_l = tp.mk_comb(a_h, r_ctp);
        let r_bl = tp.ref_thm_concl(deriv_bin_left, bl_c);
        let l1 = tp.forall_elim_many(&logic, r_bl, &[vk1, vp1, vx1, vy1, vp]);
        let l2 = tp.forall_elim_many(&logic, r_bl, &[vk2, vp2, vx2, vy2, vp]);
        let l1_s = tp.sym(l1);
        let xp_eq = tp.trans_chain(&[l1_s, app_l, l2]);
        let all_xp = tp.forall_intro(&logic, 8, l_b, xp_eq);
        let x_eq = fun_ext_step(&mut tp, &logic, l_b, node_ty, vx1, vx2, all_xp);

        let r_cfp = tp.refl(cfp);
        let app_r = tp.mk_comb(a_h, r_cfp);
        let r_br = tp.ref_thm_concl(deriv_bin_right, br_c);
        let r1 = tp.forall_elim_many(&logic, r_br, &[vk1, vp1, vx1, vy1, vp]);
        let r2 = tp.forall_elim_many(&logic, r_br, &[vk2, vp2, vx2, vy2, vp]);
        let r1_s = tp.sym(r1);
        let yp_eq = tp.trans_chain(&[r1_s, app_r, r2]);
        let all_yp = tp.forall_intro(&logic, 8, l_b, yp_eq);
        let y_eq = fun_ext_step(&mut tp, &logic, l_b, node_ty, vy1, vy2, all_yp);

        let xy_eq = tp.conj(&logic, x_eq, y_eq);
        let pxy_eq = tp.conj(&logic, phi_eq, xy_eq);
        let all_eq = tp.conj(&logic, k_eq, pxy_eq);
        let imp = tp.disch(&logic, hyp, all_eq);
        let _ = tp.forall_intro_many(
            &logic,
            &[
                (0, nat),
                (1, nat),
                (2, tb),
                (3, tb),
                (4, td),
                (5, td),
                (6, td),
                (7, td),
            ],
            imp,
        );
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // 3. 10 injective primitive HOL-W rule constructors (tags 1..=10)
    //    + 6 injective foundational axiom base constructors (tags 11..=16)
    let rule_refl_def = admit_or_reuse_def_const(core, C_RULE_REFL, 0, register_prov_holw_sigs, |a| {
        mk_un_rule_rhs(a, 1)
    })?;
    let rule_trans_def = admit_or_reuse_def_const(core, C_RULE_TRANS, 0, register_prov_holw_sigs, |a| {
        mk_bin_rule_rhs(a, 2)
    })?;
    let rule_mk_comb_def = admit_or_reuse_def_const(core, C_RULE_MK_COMB, 0, register_prov_holw_sigs, |a| {
        mk_bin_rule_rhs(a, 3)
    })?;
    let rule_abs_def = admit_or_reuse_def_const(core, C_RULE_ABS, 0, register_prov_holw_sigs, |a| {
        mk_bin_rule_rhs(a, 4)
    })?;
    let rule_beta_def = admit_or_reuse_def_const(core, C_RULE_BETA, 0, register_prov_holw_sigs, |a| {
        mk_bin_rule_rhs(a, 5)
    })?;
    let rule_assume_def = admit_or_reuse_def_const(core, C_RULE_ASSUME, 0, register_prov_holw_sigs, |a| {
        mk_un_rule_rhs(a, 6)
    })?;
    let rule_eq_mp_def = admit_or_reuse_def_const(core, C_RULE_EQ_MP, 0, register_prov_holw_sigs, |a| {
        mk_bin_rule_rhs(a, 7)
    })?;
    let rule_deduct_antisym_def = admit_or_reuse_def_const(
        core,
        C_RULE_DEDUCT_ANTISYM,
        0,
        register_prov_holw_sigs,
        |a| mk_bin_rule_rhs(a, 8),
    )?;
    let rule_inst_type_def = admit_or_reuse_def_const(core, C_RULE_INST_TYPE, 0, register_prov_holw_sigs, |a| {
        mk_bin_rule_rhs(a, 9)
    })?;
    let rule_inst_term_def = admit_or_reuse_def_const(core, C_RULE_INST_TERM, 0, register_prov_holw_sigs, |a| {
        mk_bin_rule_rhs(a, 10)
    })?;

    let ax_eta_def = admit_or_reuse_def_const(core, C_AX_BASE_ETA, 0, register_prov_holw_sigs, |a| {
        mk_un_rule_rhs(a, 11)
    })?;
    let ax_choice_def = admit_or_reuse_def_const(core, C_AX_BASE_CHOICE, 0, register_prov_holw_sigs, |a| {
        mk_un_rule_rhs(a, 12)
    })?;
    let ax_infinity_def = admit_or_reuse_def_const(core, C_AX_BASE_INFINITY, 0, register_prov_holw_sigs, |a| {
        mk_un_rule_rhs(a, 13)
    })?;
    let ax_wasm_refl_def = admit_or_reuse_def_const(core, C_AX_BASE_WASM_REFL, 0, register_prov_holw_sigs, |a| {
        mk_un_rule_rhs(a, 14)
    })?;
    let ax_wasm_small_step_def = admit_or_reuse_def_const(
        core,
        C_AX_BASE_WASM_SMALL_STEP,
        0,
        register_prov_holw_sigs,
        |a| mk_un_rule_rhs(a, 15),
    )?;
    let ax_wasm_bridge_def = admit_or_reuse_def_const(
        core,
        C_AX_BASE_WASM_BRIDGE,
        0,
        register_prov_holw_sigs,
        |a| mk_un_rule_rhs(a, 16),
    )?;

    let prove_un_rule_inj = |core: &mut Core, c_rule: u32, def_h: Hash, tag: u32| -> Result<Hash, CoreError> {
        let mut a = TheoryArena::new();
        register_prov_holw_sigs(&mut a);
        let (nat, tb, td) = (ty_nat(&mut a), a.ty_bytes(), ty_hol_deriv(&mut a));
        let td_td = a.ty_fun(td, td);
        let tb_td_td = a.ty_fun(tb, td_td);
        let (vp1, vx1, vp2, vx2) = (
            a.mk_fvar(0, tb),
            a.mk_fvar(1, td),
            a.mk_fvar(2, tb),
            a.mk_fvar(3, td),
        );
        let rc = a.mk_const0(c_rule);
        let r1 = mk_app2(&mut a, rc, vp1, vx1);
        let r2 = mk_app2(&mut a, rc, vp2, vx2);
        let hyp = a.mk_eq_typed(td, r1, r2);
        let k = mk_nat_num(&mut a, tag);
        let def_rhs = mk_un_rule_rhs(&mut a, tag);
        let def_concl = a.mk_eq_typed(tb_td_td, rc, def_rhs);
        let un_inj_concl = {
            let uc = a.mk_const0(C_DERIV_UN);
            let (k1, k2, p1, p2, x1, x2) = (
                a.mk_fvar(0, nat),
                a.mk_fvar(1, nat),
                a.mk_fvar(2, tb),
                a.mk_fvar(3, tb),
                a.mk_fvar(4, td),
                a.mk_fvar(5, td),
            );
            let u1 = mk_app3(&mut a, uc, k1, p1, x1);
            let u2 = mk_app3(&mut a, uc, k2, p2, x2);
            let h = a.mk_eq_typed(td, u1, u2);
            let ke = a.mk_eq_typed(nat, k1, k2);
            let pe = a.mk_eq_typed(tb, p1, p2);
            let xe = a.mk_eq_typed(td, x1, x2);
            let pxe = mk_c_and(&mut a, pe, xe);
            let c = mk_c_and(&mut a, ke, pxe);
            let imp = mk_c_imp(&mut a, h, c);
            mk_forall_many(
                &mut a,
                &[(0, nat), (1, nat), (2, tb), (3, tb), (4, td), (5, td)],
                imp,
            )
        };

        let mut tp = TheoryProof::new(&mut a);
        let a_h = tp.assume(hyp);
        let r_def = tp.ref_thm_concl(def_h, def_concl);
        let u1 = tp.unfold_const_app(r_def, &[vp1, vx1]);
        let u2 = tp.unfold_const_app(r_def, &[vp2, vx2]);
        let u1_s = tp.sym(u1);
        let u_eq = tp.trans_chain(&[u1_s, a_h, u2]);
        let r_inj = tp.ref_thm_concl(deriv_un_inj, un_inj_concl);
        let inst = tp.forall_elim_many(&logic, r_inj, &[k, k, vp1, vp2, vx1, vx2]);
        let all = tp.mp(&logic, inst, u_eq);
        let px = tp.conj_r(&logic, all);
        let imp = tp.disch(&logic, hyp, px);
        let _ = tp.forall_intro_many(&logic, &[(0, tb), (1, td), (2, tb), (3, td)], imp);
        Ok(core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash)
    };

    let prove_bin_rule_inj = |core: &mut Core, c_rule: u32, def_h: Hash, tag: u32| -> Result<Hash, CoreError> {
        let mut a = TheoryArena::new();
        register_prov_holw_sigs(&mut a);
        let (nat, tb, td) = (ty_nat(&mut a), a.ty_bytes(), ty_hol_deriv(&mut a));
        let td_td = a.ty_fun(td, td);
        let td_td_td = a.ty_fun(td, td_td);
        let tb_td_td_td = a.ty_fun(tb, td_td_td);
        let (vp1, vx1, vy1, vp2, vx2, vy2) = (
            a.mk_fvar(0, tb),
            a.mk_fvar(1, td),
            a.mk_fvar(2, td),
            a.mk_fvar(3, tb),
            a.mk_fvar(4, td),
            a.mk_fvar(5, td),
        );
        let rc = a.mk_const0(c_rule);
        let r1 = mk_app3(&mut a, rc, vp1, vx1, vy1);
        let r2 = mk_app3(&mut a, rc, vp2, vx2, vy2);
        let hyp = a.mk_eq_typed(td, r1, r2);
        let k = mk_nat_num(&mut a, tag);
        let def_rhs = mk_bin_rule_rhs(&mut a, tag);
        let def_concl = a.mk_eq_typed(tb_td_td_td, rc, def_rhs);
        let bin_inj_concl = {
            let bc = a.mk_const0(C_DERIV_BIN);
            let (k1, k2, p1, p2, x1, y1, x2, y2) = (
                a.mk_fvar(0, nat),
                a.mk_fvar(1, nat),
                a.mk_fvar(2, tb),
                a.mk_fvar(3, tb),
                a.mk_fvar(4, td),
                a.mk_fvar(5, td),
                a.mk_fvar(6, td),
                a.mk_fvar(7, td),
            );
            let b1 = mk_app_many(&mut a, bc, &[k1, p1, x1, y1]);
            let b2 = mk_app_many(&mut a, bc, &[k2, p2, x2, y2]);
            let h = a.mk_eq_typed(td, b1, b2);
            let ke = a.mk_eq_typed(nat, k1, k2);
            let pe = a.mk_eq_typed(tb, p1, p2);
            let xe = a.mk_eq_typed(td, x1, x2);
            let ye = a.mk_eq_typed(td, y1, y2);
            let xye = mk_c_and(&mut a, xe, ye);
            let pxye = mk_c_and(&mut a, pe, xye);
            let c = mk_c_and(&mut a, ke, pxye);
            let imp = mk_c_imp(&mut a, h, c);
            mk_forall_many(
                &mut a,
                &[
                    (0, nat),
                    (1, nat),
                    (2, tb),
                    (3, tb),
                    (4, td),
                    (5, td),
                    (6, td),
                    (7, td),
                ],
                imp,
            )
        };

        let mut tp = TheoryProof::new(&mut a);
        let a_h = tp.assume(hyp);
        let r_def = tp.ref_thm_concl(def_h, def_concl);
        let u1 = tp.unfold_const_app(r_def, &[vp1, vx1, vy1]);
        let u2 = tp.unfold_const_app(r_def, &[vp2, vx2, vy2]);
        let u1_s = tp.sym(u1);
        let b_eq = tp.trans_chain(&[u1_s, a_h, u2]);
        let r_inj = tp.ref_thm_concl(deriv_bin_inj, bin_inj_concl);
        let inst = tp.forall_elim_many(&logic, r_inj, &[k, k, vp1, vp2, vx1, vy1, vx2, vy2]);
        let all = tp.mp(&logic, inst, b_eq);
        let pxy = tp.conj_r(&logic, all);
        let imp = tp.disch(&logic, hyp, pxy);
        let _ = tp.forall_intro_many(
            &logic,
            &[(0, tb), (1, td), (2, td), (3, tb), (4, td), (5, td)],
            imp,
        );
        Ok(core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash)
    };

    let rule_refl_inj = prove_un_rule_inj(core, C_RULE_REFL, rule_refl_def, 1)?;
    let rule_trans_inj = prove_bin_rule_inj(core, C_RULE_TRANS, rule_trans_def, 2)?;
    let rule_mk_comb_inj = prove_bin_rule_inj(core, C_RULE_MK_COMB, rule_mk_comb_def, 3)?;
    let rule_abs_inj = prove_bin_rule_inj(core, C_RULE_ABS, rule_abs_def, 4)?;
    let rule_beta_inj = prove_bin_rule_inj(core, C_RULE_BETA, rule_beta_def, 5)?;
    let rule_assume_inj = prove_un_rule_inj(core, C_RULE_ASSUME, rule_assume_def, 6)?;
    let rule_eq_mp_inj = prove_bin_rule_inj(core, C_RULE_EQ_MP, rule_eq_mp_def, 7)?;
    let rule_deduct_antisym_inj =
        prove_bin_rule_inj(core, C_RULE_DEDUCT_ANTISYM, rule_deduct_antisym_def, 8)?;
    let rule_inst_type_inj = prove_bin_rule_inj(core, C_RULE_INST_TYPE, rule_inst_type_def, 9)?;
    let rule_inst_term_inj = prove_bin_rule_inj(core, C_RULE_INST_TERM, rule_inst_term_def, 10)?;

    // Cross-constructor disjointness theorems (`Refl != Assume`, `Refl != Trans`, `Trans != EqMp`)
    let rule_refl_neq_assume = {
        let mut a = TheoryArena::new();
        register_prov_holw_sigs(&mut a);
        let (tb, td) = (a.ty_bytes(), ty_hol_deriv(&mut a));
        let td_td = a.ty_fun(td, td);
        let tb_td_td = a.ty_fun(tb, td_td);
        let (vp1, vx, vp2, vy) = (
            a.mk_fvar(0, tb),
            a.mk_fvar(1, td),
            a.mk_fvar(2, tb),
            a.mk_fvar(3, td),
        );
        let c1 = a.mk_const0(C_RULE_REFL);
        let c2 = a.mk_const0(C_RULE_ASSUME);
        let tc = a.mk_const0(C_DERIV_TAG);
        let lhs = mk_app2(&mut a, c1, vp1, vx);
        let rhs = mk_app2(&mut a, c2, vp2, vy);
        let hyp = a.mk_eq_typed(td, lhs, rhs);
        let d1_c = { let r = mk_un_rule_rhs(&mut a, 1); a.mk_eq_typed(tb_td_td, c1, r) };
        let d2_c = { let r = mk_un_rule_rhs(&mut a, 6); a.mk_eq_typed(tb_td_td, c2, r) };
        let k1 = mk_nat_num(&mut a, 1);
        let k6 = mk_nat_num(&mut a, 6);
        let tu_c = tag_un_concl_fn(&mut a);

        let mut tp = TheoryProof::new(&mut a);
        let a_h = tp.assume(hyp);
        let r_d1 = tp.ref_thm_concl(rule_refl_def, d1_c);
        let r_d2 = tp.ref_thm_concl(rule_assume_def, d2_c);
        let u1 = tp.unfold_const_app(r_d1, &[vp1, vx]);
        let u2 = tp.unfold_const_app(r_d2, &[vp2, vy]);
        let r_tu = tp.ref_thm_concl(deriv_tag_un, tu_c);
        let au1 = tp.app_eq(tc, u1);
        let tk1 = tp.forall_elim_many(&logic, r_tu, &[k1, vp1, vx]);
        let t1 = tp.trans(au1, tk1);
        let au2 = tp.app_eq(tc, u2);
        let tk6 = tp.forall_elim_many(&logic, r_tu, &[k6, vp2, vy]);
        let t2 = tp.trans(au2, tk6);
        let t1_s = tp.sym(t1);
        let tag_ah = tp.app_eq(tc, a_h);
        let tag_eq = tp.trans_chain(&[t1_s, tag_ah, t2]);
        let neq16 = prove_nat_num_neq(&mut tp, &nat_list, 1, 6);
        let fls = tp.not_elim(&logic, neq16, tag_eq);
        let not_h = tp.not_intro(&logic, hyp, fls);
        let _ = tp.forall_intro_many(&logic, &[(0, tb), (1, td), (2, tb), (3, td)], not_h);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    let rule_refl_neq_trans = {
        let mut a = TheoryArena::new();
        register_prov_holw_sigs(&mut a);
        let (tb, td) = (a.ty_bytes(), ty_hol_deriv(&mut a));
        let td_td = a.ty_fun(td, td);
        let tb_td_td = a.ty_fun(tb, td_td);
        let td_td_td = a.ty_fun(td, td_td);
        let tb_td_td_td = a.ty_fun(tb, td_td_td);
        let (vp1, vx, vp2, vy, vz) = (
            a.mk_fvar(0, tb),
            a.mk_fvar(1, td),
            a.mk_fvar(2, tb),
            a.mk_fvar(3, td),
            a.mk_fvar(4, td),
        );
        let c1 = a.mk_const0(C_RULE_REFL);
        let c2 = a.mk_const0(C_RULE_TRANS);
        let tc = a.mk_const0(C_DERIV_TAG);
        let lhs = mk_app2(&mut a, c1, vp1, vx);
        let rhs = mk_app3(&mut a, c2, vp2, vy, vz);
        let hyp = a.mk_eq_typed(td, lhs, rhs);
        let d1_c = { let r = mk_un_rule_rhs(&mut a, 1); a.mk_eq_typed(tb_td_td, c1, r) };
        let d2_c = { let r = mk_bin_rule_rhs(&mut a, 2); a.mk_eq_typed(tb_td_td_td, c2, r) };
        let k1 = mk_nat_num(&mut a, 1);
        let k2 = mk_nat_num(&mut a, 2);
        let tu_c = tag_un_concl_fn(&mut a);
        let tb_c = tag_bin_concl_fn(&mut a);

        let mut tp = TheoryProof::new(&mut a);
        let a_h = tp.assume(hyp);
        let r_d1 = tp.ref_thm_concl(rule_refl_def, d1_c);
        let r_d2 = tp.ref_thm_concl(rule_trans_def, d2_c);
        let u1 = tp.unfold_const_app(r_d1, &[vp1, vx]);
        let u2 = tp.unfold_const_app(r_d2, &[vp2, vy, vz]);
        let r_tu = tp.ref_thm_concl(deriv_tag_un, tu_c);
        let r_tb = tp.ref_thm_concl(deriv_tag_bin, tb_c);
        let au1 = tp.app_eq(tc, u1);
        let tk1 = tp.forall_elim_many(&logic, r_tu, &[k1, vp1, vx]);
        let t1 = tp.trans(au1, tk1);
        let au2 = tp.app_eq(tc, u2);
        let tk2 = tp.forall_elim_many(&logic, r_tb, &[k2, vp2, vy, vz]);
        let t2 = tp.trans(au2, tk2);
        let t1_s = tp.sym(t1);
        let tag_ah = tp.app_eq(tc, a_h);
        let tag_eq = tp.trans_chain(&[t1_s, tag_ah, t2]);
        let neq12 = prove_nat_num_neq(&mut tp, &nat_list, 1, 2);
        let fls = tp.not_elim(&logic, neq12, tag_eq);
        let not_h = tp.not_intro(&logic, hyp, fls);
        let _ = tp.forall_intro_many(
            &logic,
            &[(0, tb), (1, td), (2, tb), (3, td), (4, td)],
            not_h,
        );
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    let rule_trans_neq_eq_mp = {
        let mut a = TheoryArena::new();
        register_prov_holw_sigs(&mut a);
        let (tb, td) = (a.ty_bytes(), ty_hol_deriv(&mut a));
        let td_td = a.ty_fun(td, td);
        let td_td_td = a.ty_fun(td, td_td);
        let tb_td_td_td = a.ty_fun(tb, td_td_td);
        let (vp1, vx1, vy1, vp2, vx2, vy2) = (
            a.mk_fvar(0, tb),
            a.mk_fvar(1, td),
            a.mk_fvar(2, td),
            a.mk_fvar(3, tb),
            a.mk_fvar(4, td),
            a.mk_fvar(5, td),
        );
        let c1 = a.mk_const0(C_RULE_TRANS);
        let c2 = a.mk_const0(C_RULE_EQ_MP);
        let tc = a.mk_const0(C_DERIV_TAG);
        let lhs = mk_app3(&mut a, c1, vp1, vx1, vy1);
        let rhs = mk_app3(&mut a, c2, vp2, vx2, vy2);
        let hyp = a.mk_eq_typed(td, lhs, rhs);
        let d1_c = { let r = mk_bin_rule_rhs(&mut a, 2); a.mk_eq_typed(tb_td_td_td, c1, r) };
        let d2_c = { let r = mk_bin_rule_rhs(&mut a, 7); a.mk_eq_typed(tb_td_td_td, c2, r) };
        let k2 = mk_nat_num(&mut a, 2);
        let k7 = mk_nat_num(&mut a, 7);
        let tb_c = tag_bin_concl_fn(&mut a);

        let mut tp = TheoryProof::new(&mut a);
        let a_h = tp.assume(hyp);
        let r_d1 = tp.ref_thm_concl(rule_trans_def, d1_c);
        let r_d2 = tp.ref_thm_concl(rule_eq_mp_def, d2_c);
        let u1 = tp.unfold_const_app(r_d1, &[vp1, vx1, vy1]);
        let u2 = tp.unfold_const_app(r_d2, &[vp2, vx2, vy2]);
        let r_tb = tp.ref_thm_concl(deriv_tag_bin, tb_c);
        let au1 = tp.app_eq(tc, u1);
        let tk2 = tp.forall_elim_many(&logic, r_tb, &[k2, vp1, vx1, vy1]);
        let t1 = tp.trans(au1, tk2);
        let au2 = tp.app_eq(tc, u2);
        let tk7 = tp.forall_elim_many(&logic, r_tb, &[k7, vp2, vx2, vy2]);
        let t2 = tp.trans(au2, tk7);
        let t1_s = tp.sym(t1);
        let tag_ah = tp.app_eq(tc, a_h);
        let tag_eq = tp.trans_chain(&[t1_s, tag_ah, t2]);
        let neq27 = prove_nat_num_neq(&mut tp, &nat_list, 2, 7);
        let fls = tp.not_elim(&logic, neq27, tag_eq);
        let not_h = tp.not_intro(&logic, hyp, fls);
        let _ = tp.forall_intro_many(
            &logic,
            &[(0, tb), (1, td), (2, td), (3, tb), (4, td), (5, td)],
            not_h,
        );
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // 4. `C_POLY34_AGREES`, `C_IS_ABS_U32`, `C_AST_PARSE_CLOSED`, `C_AST_PARSE`, `C_POLY34_CLAIM_VALID`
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

    let mk_is_abs_u32_rhs = |a: &mut HolArena| -> TermId {
        let (tb, tu32) = (a.ty_bytes(), a.ty_u32());
        let vphi = a.mk_fvar(0, tb);
        let vpos = a.mk_fvar(1, tu32);
        let body = mk_is_abs_u32_body(a, vphi, vpos);
        mk_lam_many(a, &[(0, tb), (1, tu32)], body)
    };
    let is_abs_u32_def = admit_or_reuse_def_const(
        core,
        C_IS_ABS_U32,
        0,
        register_prov_holw_sigs,
        mk_is_abs_u32_rhs,
    )?;
    let is_abs_u32_unfold = admit_unfold_eq(
        core,
        C_IS_ABS_U32,
        0,
        is_abs_u32_def,
        |a| vec![a.ty_bytes(), a.ty_u32()],
        register_prov_holw_sigs,
        mk_is_abs_u32_rhs,
    )?;

    let mk_ast_parse_closed_rhs = |a: &mut HolArena| -> TermId {
        let (tb, ap) = (a.ty_bytes(), ty_ast_pred(a));
        let vphi = a.mk_fvar(0, tb);
        let vp = a.mk_fvar(1, ap);
        let body = mk_ast_parse_closed_body(a, vphi, vp);
        mk_lam_many(a, &[(0, tb), (1, ap)], body)
    };
    let ast_parse_closed_def = admit_or_reuse_def_const(
        core,
        C_AST_PARSE_CLOSED,
        0,
        register_prov_holw_sigs,
        mk_ast_parse_closed_rhs,
    )?;
    let ast_parse_closed_unfold = admit_unfold_eq(
        core,
        C_AST_PARSE_CLOSED,
        0,
        ast_parse_closed_def,
        |a| vec![a.ty_bytes(), ty_ast_pred(a)],
        register_prov_holw_sigs,
        mk_ast_parse_closed_rhs,
    )?;

    let mk_ast_parse_rhs = |a: &mut HolArena| -> TermId {
        let (tb, tu32, ap) = (a.ty_bytes(), a.ty_u32(), ty_ast_pred(a));
        let u32_u32 = a.ty_fun(tu32, tu32);
        let vphi = a.mk_fvar(0, tb);
        let vpos = a.mk_fvar(1, tu32);
        let vend = a.mk_fvar(2, tu32);
        let vf = a.mk_fvar(3, u32_u32);
        let vp = a.mk_fvar(4, ap);
        let cl = mk_ast_parse_closed_app(a, vphi, vp);
        let p_app = mk_app3(a, vp, vpos, vend, vf);
        let imp = mk_c_imp(a, cl, p_app);
        let all_p = mk_c_forall(a, 4, ap, imp);
        mk_lam_many(a, &[(0, tb), (1, tu32), (2, tu32), (3, u32_u32)], all_p)
    };
    let ast_parse_def = admit_or_reuse_def_const(
        core,
        C_AST_PARSE,
        0,
        register_prov_holw_sigs,
        mk_ast_parse_rhs,
    )?;
    let ast_parse_unfold = admit_unfold_eq(
        core,
        C_AST_PARSE,
        0,
        ast_parse_def,
        |a| {
            let tu32 = a.ty_u32();
            vec![a.ty_bytes(), tu32, tu32, a.ty_fun(tu32, tu32)]
        },
        register_prov_holw_sigs,
        mk_ast_parse_rhs,
    )?;

    // Prove the 3 introduction rules for `C_AST_PARSE`: `ast_parse_var`, `ast_parse_lit`, `ast_parse_bin`
    let ast_parse_u_concl = |a: &mut HolArena| -> TermId {
        let (tb, tu32, ap, b) = (a.ty_bytes(), a.ty_u32(), ty_ast_pred(a), a.ty_bool());
        let u32_u32 = a.ty_fun(tu32, tu32);
        let (vphi, vpos, vend, vf, vp) = (
            a.mk_fvar(0, tb),
            a.mk_fvar(1, tu32),
            a.mk_fvar(2, tu32),
            a.mk_fvar(3, u32_u32),
            a.mk_fvar(4, ap),
        );
        let lhs = mk_ast_parse_app(a, vphi, vpos, vend, vf);
        let cl = mk_ast_parse_closed_app(a, vphi, vp);
        let p_app = mk_app3(a, vp, vpos, vend, vf);
        let imp = mk_c_imp(a, cl, p_app);
        let rhs = mk_c_forall(a, 4, ap, imp);
        a.mk_eq_typed(b, lhs, rhs)
    };
    let ast_closed_u_concl = |a: &mut HolArena| -> TermId {
        let (tb, ap, b) = (a.ty_bytes(), ty_ast_pred(a), a.ty_bool());
        let (vphi, vp) = (a.mk_fvar(0, tb), a.mk_fvar(1, ap));
        let lhs = mk_ast_parse_closed_app(a, vphi, vp);
        let rhs = mk_ast_parse_closed_body(a, vphi, vp);
        a.mk_eq_typed(b, lhs, rhs)
    };

    let ast_parse_var = {
        let mut a = TheoryArena::new();
        register_prov_holw_sigs(&mut a);
        let (tb, tu32, ap) = (a.ty_bytes(), a.ty_u32(), ty_ast_pred(&mut a));
        let u32_u32 = a.ty_fun(tu32, tu32);
        let (vphi, vpos, vp, vx) = (
            a.mk_fvar(0, tb),
            a.mk_fvar(1, tu32),
            a.mk_fvar(4, ap),
            a.mk_fvar(15, tu32),
        );
        let apu = ast_parse_u_concl(&mut a);
        let acu = ast_closed_u_concl(&mut a);
        let max_p = a.intern_term(TermKind::U32Lit(24_576));
        let (u0, u1, u5, u6, u10, u14) = (
            a.intern_term(TermKind::U32Lit(0)),
            a.intern_term(TermKind::U32Lit(1)),
            a.intern_term(TermKind::U32Lit(5)),
            a.intern_term(TermKind::U32Lit(6)),
            a.intern_term(TermKind::U32Lit(10)),
            a.intern_term(TermKind::U32Lit(14)),
        );
        let len_phi = mk_bytes_len(&mut a, vphi);
        let p1 = mk_u32_add(&mut a, vpos, u1);
        let p5 = mk_u32_add(&mut a, vpos, u5);
        let p6 = mk_u32_add(&mut a, vpos, u6);
        let p10 = mk_u32_add(&mut a, vpos, u10);
        let p14 = mk_u32_add(&mut a, vpos, u14);
        let g0 = mk_bytes_get8(&mut a, vphi, vpos);
        let g1 = mk_bytes_get32(&mut a, vphi, p1);
        let g5 = mk_bytes_get8(&mut a, vphi, p5);
        let g6 = mk_bytes_get32(&mut a, vphi, p6);
        let g10 = mk_bytes_get32(&mut a, vphi, p10);
        let h0 = mk_u32_le(&mut a, vpos, max_p);
        let h1 = mk_u32_le(&mut a, p14, len_phi);
        let h2 = a.mk_eq_typed(tu32, g0, u0);
        let h3 = a.mk_eq_typed(tu32, g1, u0);
        let h4 = a.mk_eq_typed(tu32, g5, u1);
        let h5 = a.mk_eq_typed(tu32, g6, u6);
        let h6 = a.mk_eq_typed(tu32, g10, u0);
        let hyp = mk_c_and_many(&mut a, &[h0, h1, h2, h3, h4, h5, h6]);
        let id_fn = mk_lam(&mut a, 15, tu32, vx);
        let cl = mk_ast_parse_closed_app(&mut a, vphi, vp);

        let mut tp = TheoryProof::new(&mut a);
        let r_apu = tp.ref_thm_concl(ast_parse_unfold, apu);
        let r_acu = tp.ref_thm_concl(ast_parse_closed_unfold, acu);
        let a_hyp = tp.assume(hyp);
        let a_cl = tp.assume(cl);
        let u_cl = tp.inst_term(r_acu, vec![(0, tb, vphi), (1, ap, vp)]);
        let all_cl = tp.eq_mp(u_cl, a_cl);
        let c0 = proj_conj_n(&mut tp, &logic, all_cl, 0, 3);
        let c0_pos = tp.forall_elim(&logic, c0, vpos);
        let p_res = tp.mp(&logic, c0_pos, a_hyp);
        let imp_cl = tp.disch(&logic, cl, p_res);
        let all_p = tp.forall_intro(&logic, 4, ap, imp_cl);
        let u_ap = tp.inst_term(
            r_apu,
            vec![(0, tb, vphi), (1, tu32, vpos), (2, tu32, p14), (3, u32_u32, id_fn)],
        );
        let res = tp.eq_mp_rev(u_ap, all_p);
        let imp = tp.disch(&logic, hyp, res);
        let _ = tp.forall_intro_many(&logic, &[(0, tb), (1, tu32)], imp);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    let ast_parse_lit = {
        let mut a = TheoryArena::new();
        register_prov_holw_sigs(&mut a);
        let (tb, tu32, ap) = (a.ty_bytes(), a.ty_u32(), ty_ast_pred(&mut a));
        let u32_u32 = a.ty_fun(tu32, tu32);
        let (vphi, vpos, vp) = (a.mk_fvar(0, tb), a.mk_fvar(1, tu32), a.mk_fvar(4, ap));
        let apu = ast_parse_u_concl(&mut a);
        let acu = ast_closed_u_concl(&mut a);
        let max_p = a.intern_term(TermKind::U32Lit(24_576));
        let (u1, u5, u7) = (
            a.intern_term(TermKind::U32Lit(1)),
            a.intern_term(TermKind::U32Lit(5)),
            a.intern_term(TermKind::U32Lit(7)),
        );
        let len_phi = mk_bytes_len(&mut a, vphi);
        let p1 = mk_u32_add(&mut a, vpos, u1);
        let p5 = mk_u32_add(&mut a, vpos, u5);
        let g0 = mk_bytes_get8(&mut a, vphi, vpos);
        let g1 = mk_bytes_get32(&mut a, vphi, p1);
        let h0 = mk_u32_le(&mut a, vpos, max_p);
        let h1 = mk_u32_le(&mut a, p5, len_phi);
        let h2 = a.mk_eq_typed(tu32, g0, u7);
        let hyp = mk_c_and_many(&mut a, &[h0, h1, h2]);
        let c_fn = mk_lam(&mut a, 15, tu32, g1);
        let cl = mk_ast_parse_closed_app(&mut a, vphi, vp);

        let mut tp = TheoryProof::new(&mut a);
        let r_apu = tp.ref_thm_concl(ast_parse_unfold, apu);
        let r_acu = tp.ref_thm_concl(ast_parse_closed_unfold, acu);
        let a_hyp = tp.assume(hyp);
        let a_cl = tp.assume(cl);
        let u_cl = tp.inst_term(r_acu, vec![(0, tb, vphi), (1, ap, vp)]);
        let all_cl = tp.eq_mp(u_cl, a_cl);
        let c1 = proj_conj_n(&mut tp, &logic, all_cl, 1, 3);
        let c1_pos = tp.forall_elim(&logic, c1, vpos);
        let p_res = tp.mp(&logic, c1_pos, a_hyp);
        let imp_cl = tp.disch(&logic, cl, p_res);
        let all_p = tp.forall_intro(&logic, 4, ap, imp_cl);
        let u_ap = tp.inst_term(
            r_apu,
            vec![(0, tb, vphi), (1, tu32, vpos), (2, tu32, p5), (3, u32_u32, c_fn)],
        );
        let res = tp.eq_mp_rev(u_ap, all_p);
        let imp = tp.disch(&logic, hyp, res);
        let _ = tp.forall_intro_many(&logic, &[(0, tb), (1, tu32)], imp);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    let ast_parse_bin = {
        let mut a = TheoryArena::new();
        register_prov_holw_sigs(&mut a);
        let (tb, tu32, ap) = (a.ty_bytes(), a.ty_u32(), ty_ast_pred(&mut a));
        let u32_u32 = a.ty_fun(tu32, tu32);
        let (vphi, vpos, vmid, vend, vfl, vfr, vp, vx) = (
            a.mk_fvar(0, tb),
            a.mk_fvar(1, tu32),
            a.mk_fvar(2, tu32),
            a.mk_fvar(3, tu32),
            a.mk_fvar(5, u32_u32),
            a.mk_fvar(6, u32_u32),
            a.mk_fvar(4, ap),
            a.mk_fvar(15, tu32),
        );
        let apu = ast_parse_u_concl(&mut a);
        let acu = ast_closed_u_concl(&mut a);
        let max_p = a.intern_term(TermKind::U32Lit(24_576));
        let (u0, u1, u2, u3, u4, u7, u8, u12, u13, u17) = (
            a.intern_term(TermKind::U32Lit(0)),
            a.intern_term(TermKind::U32Lit(1)),
            a.intern_term(TermKind::U32Lit(2)),
            a.intern_term(TermKind::U32Lit(3)),
            a.intern_term(TermKind::U32Lit(4)),
            a.intern_term(TermKind::U32Lit(7)),
            a.intern_term(TermKind::U32Lit(8)),
            a.intern_term(TermKind::U32Lit(12)),
            a.intern_term(TermKind::U32Lit(13)),
            a.intern_term(TermKind::U32Lit(17)),
        );
        let len_phi = mk_bytes_len(&mut a, vphi);
        let p1 = mk_u32_add(&mut a, vpos, u1);
        let p2 = mk_u32_add(&mut a, vpos, u2);
        let p3 = mk_u32_add(&mut a, vpos, u3);
        let p4 = mk_u32_add(&mut a, vpos, u4);
        let p8 = mk_u32_add(&mut a, vpos, u8);
        let p12 = mk_u32_add(&mut a, vpos, u12);
        let p13 = mk_u32_add(&mut a, vpos, u13);
        let p17 = mk_u32_add(&mut a, vpos, u17);
        let g0 = mk_bytes_get8(&mut a, vphi, vpos);
        let g1 = mk_bytes_get8(&mut a, vphi, p1);
        let g2 = mk_bytes_get8(&mut a, vphi, p2);
        let g3 = mk_bytes_get8(&mut a, vphi, p3);
        let g4 = mk_bytes_get32(&mut a, vphi, p4);
        let g8 = mk_bytes_get32(&mut a, vphi, p8);
        let g12 = mk_bytes_get8(&mut a, vphi, p12);
        let op_t = mk_bytes_get32(&mut a, vphi, p13);
        let op_add = a.intern_term(TermKind::U32Lit(0x6a));
        let op_sub = a.intern_term(TermKind::U32Lit(0x6b));
        let op_mul = a.intern_term(TermKind::U32Lit(0x6c));
        let op_xor = a.intern_term(TermKind::U32Lit(0x73));
        let op_and = a.intern_term(TermKind::U32Lit(0x71));
        let o0 = a.mk_eq_typed(tu32, op_t, op_add);
        let o1 = a.mk_eq_typed(tu32, op_t, op_sub);
        let o2 = a.mk_eq_typed(tu32, op_t, op_mul);
        let o3 = a.mk_eq_typed(tu32, op_t, op_xor);
        let o4 = a.mk_eq_typed(tu32, op_t, op_and);
        let op_ok = mk_c_or_many(&mut a, &[o0, o1, o2, o3, o4]);

        let h0 = mk_u32_le(&mut a, vpos, max_p);
        let h1 = mk_u32_le(&mut a, p17, len_phi);
        let h2 = a.mk_eq_typed(tu32, g0, u3);
        let h3 = a.mk_eq_typed(tu32, g1, u3);
        let h4 = a.mk_eq_typed(tu32, g2, u3);
        let h5 = a.mk_eq_typed(tu32, g3, u2);
        let h6 = a.mk_eq_typed(tu32, g4, u4);
        let h7 = a.mk_eq_typed(tu32, g8, u0);
        let h8 = a.mk_eq_typed(tu32, g12, u7);
        let apl = mk_ast_parse_app(&mut a, vphi, p17, vmid, vfl);
        let apr = mk_ast_parse_app(&mut a, vphi, vmid, vend, vfr);
        let hyp = mk_c_and_many(&mut a, &[h0, h1, h2, h3, h4, h5, h6, h7, h8, op_ok, apl, apr]);

        let flx = a.mk_app(vfl, vx);
        let frx = a.mk_app(vfr, vx);
        let step_c = a.mk_const0(CONST_WASM_STEP);
        let step_body = mk_app3(&mut a, step_c, op_t, flx, frx);
        let bin_fn = mk_lam(&mut a, 15, tu32, step_body);
        let cl = mk_ast_parse_closed_app(&mut a, vphi, vp);

        let mut tp = TheoryProof::new(&mut a);
        let r_apu = tp.ref_thm_concl(ast_parse_unfold, apu);
        let r_acu = tp.ref_thm_concl(ast_parse_closed_unfold, acu);
        let a_hyp = tp.assume(hyp);
        let mut hs = Vec::with_capacity(12);
        let mut cur = a_hyp;
        for _ in 0..11 {
            hs.push(tp.conj_l(&logic, cur));
            cur = tp.conj_r(&logic, cur);
        }
        hs.push(cur);

        let a_cl = tp.assume(cl);
        let u_l = tp.inst_term(
            r_apu,
            vec![(0, tb, vphi), (1, tu32, p17), (2, tu32, vmid), (3, u32_u32, vfl)],
        );
        let all_l = tp.eq_mp(u_l, hs[10]);
        let imp_l = tp.forall_elim(&logic, all_l, vp);
        let pl = tp.mp(&logic, imp_l, a_cl);

        let u_r = tp.inst_term(
            r_apu,
            vec![(0, tb, vphi), (1, tu32, vmid), (2, tu32, vend), (3, u32_u32, vfr)],
        );
        let all_r = tp.eq_mp(u_r, hs[11]);
        let imp_r = tp.forall_elim(&logic, all_r, vp);
        let pr = tp.mp(&logic, imp_r, a_cl);

        let mut p_hs = hs[0..10].to_vec();
        p_hs.push(pl);
        p_hs.push(pr);
        let p_hyp = conj_many_steps(&mut tp, &logic, &p_hs);

        let u_cl = tp.inst_term(r_acu, vec![(0, tb, vphi), (1, ap, vp)]);
        let all_cl = tp.eq_mp(u_cl, a_cl);
        let c2 = proj_conj_n(&mut tp, &logic, all_cl, 2, 3);
        let c2_inst = tp.forall_elim_many(&logic, c2, &[vpos, vmid, vend, vfl, vfr]);
        let p_res = tp.mp(&logic, c2_inst, p_hyp);
        let imp_cl = tp.disch(&logic, cl, p_res);
        let all_p = tp.forall_intro(&logic, 4, ap, imp_cl);
        let u_ap = tp.inst_term(
            r_apu,
            vec![(0, tb, vphi), (1, tu32, vpos), (2, tu32, vend), (3, u32_u32, bin_fn)],
        );
        let res = tp.eq_mp_rev(u_ap, all_p);
        let imp = tp.disch(&logic, hyp, res);
        let _ = tp.forall_intro_many(
            &logic,
            &[
                (0, tb),
                (1, tu32),
                (2, tu32),
                (3, tu32),
                (5, u32_u32),
                (6, u32_u32),
            ],
            imp,
        );
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    let mk_poly34_claim_valid_rhs = |a: &mut HolArena| -> TermId {
        let tb = a.ty_bytes();
        let vphi = a.mk_fvar(0, tb);
        let body = mk_poly34_claim_valid_body(a, vphi);
        mk_lam(a, 0, tb, body)
    };
    let poly34_claim_valid_def = admit_or_reuse_def_const(
        core,
        C_POLY34_CLAIM_VALID,
        0,
        register_prov_holw_sigs,
        mk_poly34_claim_valid_rhs,
    )?;
    let poly34_claim_valid_unfold = admit_unfold_eq(
        core,
        C_POLY34_CLAIM_VALID,
        0,
        poly34_claim_valid_def,
        |a| vec![a.ty_bytes()],
        register_prov_holw_sigs,
        mk_poly34_claim_valid_rhs,
    )?;

    // 5. `C_PROV_HOLW_CLOSED`, `C_PROV_DERIV`, `C_PROV_HOLW`, `C_K0_PROV_HOLW`
    let mk_prov_closed_rhs = |a: &mut HolArena| -> TermId {
        let (td, b) = (ty_hol_deriv(a), a.ty_bool());
        let pty = a.ty_fun(td, b);
        let vp = a.mk_fvar(0, pty);
        let body = mk_prov_holw_closed_body(a, vp);
        mk_lam(a, 0, pty, body)
    };
    let prov_holw_closed_def = admit_or_reuse_def_const(
        core,
        C_PROV_HOLW_CLOSED,
        0,
        register_prov_holw_sigs,
        mk_prov_closed_rhs,
    )?;
    let prov_holw_closed_unfold = admit_unfold_eq(
        core,
        C_PROV_HOLW_CLOSED,
        0,
        prov_holw_closed_def,
        |a| {
            let (td, b) = (ty_hol_deriv(a), a.ty_bool());
            vec![a.ty_fun(td, b)]
        },
        register_prov_holw_sigs,
        mk_prov_closed_rhs,
    )?;

    let mk_prov_deriv_rhs = |a: &mut HolArena| -> TermId {
        let (td, b) = (ty_hol_deriv(a), a.ty_bool());
        let pty = a.ty_fun(td, b);
        let vd = a.mk_fvar(0, td);
        let vp = a.mk_fvar(1, pty);
        let cl_c = a.mk_const0(C_PROV_HOLW_CLOSED);
        let cl_p = a.mk_app(cl_c, vp);
        let p_d = a.mk_app(vp, vd);
        let imp = mk_c_imp(a, cl_p, p_d);
        let all_p = mk_c_forall(a, 1, pty, imp);
        mk_lam(a, 0, td, all_p)
    };
    let prov_deriv_def = admit_or_reuse_def_const(
        core,
        C_PROV_DERIV,
        0,
        register_prov_holw_sigs,
        mk_prov_deriv_rhs,
    )?;
    let prov_deriv_unfold = admit_unfold_eq(
        core,
        C_PROV_DERIV,
        0,
        prov_deriv_def,
        |a| vec![ty_hol_deriv(a)],
        register_prov_holw_sigs,
        mk_prov_deriv_rhs,
    )?;

    let mk_prov_holw_rhs = |a: &mut HolArena| -> TermId {
        let (tb, td) = (a.ty_bytes(), ty_hol_deriv(a));
        let vphi = a.mk_fvar(0, tb);
        let vd = a.mk_fvar(1, td);
        let pd = mk_prov_deriv_app(a, vd);
        let enc_c = a.mk_const0(C_ENCODE_DERIV);
        let enc_d = a.mk_app(enc_c, vd);
        let eq_phi = a.mk_eq_typed(tb, enc_d, vphi);
        let both = mk_c_and(a, pd, eq_phi);
        let ex_d = mk_c_exists(a, 1, td, both);
        mk_lam(a, 0, tb, ex_d)
    };
    let prov_holw_def = admit_or_reuse_def_const(
        core,
        C_PROV_HOLW,
        0,
        register_prov_holw_sigs,
        mk_prov_holw_rhs,
    )?;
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
    let k0_prov_holw_def = admit_or_reuse_def_const(
        core,
        C_K0_PROV_HOLW,
        0,
        register_prov_holw_sigs,
        mk_k0_prov_rhs,
    )?;
    let k0_prov_holw_unfold = admit_unfold_eq(
        core,
        C_K0_PROV_HOLW,
        0,
        k0_prov_holw_def,
        |a| vec![a.ty_bytes()],
        register_prov_holw_sigs,
        mk_k0_prov_rhs,
    )?;

    // 6. Witnessed `TY_CHECK_ENVELOPE` & kernel-grounded `C_PACK_CHECK_INPUT`
    let is_check_envelope_rep_def = admit_or_reuse_def_const(
        core,
        C_IS_CHECK_ENVELOPE_REP,
        0,
        register_prov_holw_sigs,
        |a| {
            let tb = a.ty_bytes();
            let p_bb = ty_pair(a, tb, tb);
            let tr = mk_c_true(a);
            mk_lam(a, 0, p_bb, tr)
        },
    )?;

    let check_envelope_bij = admit_type_with_bijection(
        core,
        &logic,
        TY_CHECK_ENVELOPE,
        0,
        C_ABS_CHECK_ENVELOPE,
        C_REP_CHECK_ENVELOPE,
        register_prov_holw_sigs,
        |a| {
            let tb = a.ty_bytes();
            (a.mk_const0(C_IS_CHECK_ENVELOPE_REP), ty_pair(a, tb, tb))
        },
        |tp| {
            let tb = tp.arena().ty_bytes();
            let b = tp.arena().ty_bool();
            let p_bb = ty_pair(tp.arena_mut(), tb, tb);
            let empty = tp.arena_mut().intern_bytes(b"");
            let wit = mk_pair(tp.arena_mut(), tb, tb, empty, empty);
            let pred = tp.arena_mut().mk_const0(C_IS_CHECK_ENVELOPE_REP);
            let tr_tm = mk_c_true(tp.arena_mut());
            let rhs = mk_lam(tp.arena_mut(), 0, p_bb, tr_tm);
            let ft = tp.arena_mut().ty_fun(p_bb, b);
            let concl = tp.arena_mut().mk_eq_typed(ft, pred, rhs);
            let r_def = tp.ref_thm_concl(is_check_envelope_rep_def, concl);
            let u = tp.unfold_const_app(r_def, &[wit]);
            let tr = tp.truth(&logic);
            tp.eq_mp_rev(u, tr)
        },
    )?;

    let mk_mk_envelope_rhs = |a: &mut HolArena| -> TermId {
        let tb = a.ty_bytes();
        let vphi = a.mk_fvar(0, tb);
        let vpi = a.mk_fvar(1, tb);
        let pr = mk_pair(a, tb, tb, vphi, vpi);
        let abs_c = a.mk_const0(C_ABS_CHECK_ENVELOPE);
        let body = a.mk_app(abs_c, pr);
        mk_lam_many(a, &[(0, tb), (1, tb)], body)
    };
    let mk_envelope_def = admit_or_reuse_def_const(
        core,
        C_MK_ENVELOPE,
        0,
        register_prov_holw_sigs,
        mk_mk_envelope_rhs,
    )?;
    let mk_envelope_unfold = admit_unfold_eq(
        core,
        C_MK_ENVELOPE,
        0,
        mk_envelope_def,
        |a| vec![a.ty_bytes(), a.ty_bytes()],
        register_prov_holw_sigs,
        mk_mk_envelope_rhs,
    )?;

    let mk_envelope_claim_rhs = |a: &mut HolArena| -> TermId {
        let (tb, te) = (a.ty_bytes(), ty_check_envelope(a));
        let ve = a.mk_fvar(0, te);
        let rep_c = a.mk_const0(C_REP_CHECK_ENVELOPE);
        let re = a.mk_app(rep_c, ve);
        let body = mk_fst(a, tb, tb, re);
        mk_lam(a, 0, te, body)
    };
    let envelope_claim_def = admit_or_reuse_def_const(
        core,
        C_ENVELOPE_CLAIM,
        0,
        register_prov_holw_sigs,
        mk_envelope_claim_rhs,
    )?;
    let envelope_claim_unfold = admit_unfold_eq(
        core,
        C_ENVELOPE_CLAIM,
        0,
        envelope_claim_def,
        |a| vec![ty_check_envelope(a)],
        register_prov_holw_sigs,
        mk_envelope_claim_rhs,
    )?;

    let mk_envelope_cert_rhs = |a: &mut HolArena| -> TermId {
        let (tb, te) = (a.ty_bytes(), ty_check_envelope(a));
        let ve = a.mk_fvar(0, te);
        let rep_c = a.mk_const0(C_REP_CHECK_ENVELOPE);
        let re = a.mk_app(rep_c, ve);
        let body = mk_snd(a, tb, tb, re);
        mk_lam(a, 0, te, body)
    };
    let envelope_cert_def = admit_or_reuse_def_const(
        core,
        C_ENVELOPE_CERT,
        0,
        register_prov_holw_sigs,
        mk_envelope_cert_rhs,
    )?;
    let envelope_cert_unfold = admit_unfold_eq(
        core,
        C_ENVELOPE_CERT,
        0,
        envelope_cert_def,
        |a| vec![ty_check_envelope(a)],
        register_prov_holw_sigs,
        mk_envelope_cert_rhs,
    )?;

    // Ground C_ENCODE_ENVELOPE & C_PACK_CHECK_INPUT directly to built-in CONST_PACK_WCHK_INPUT!
    let mk_encode_envelope_rhs = |a: &mut HolArena| -> TermId {
        let te = ty_check_envelope(a);
        let ve = a.mk_fvar(0, te);
        let claim_c = a.mk_const0(C_ENVELOPE_CLAIM);
        let cert_c = a.mk_const0(C_ENVELOPE_CERT);
        let cl = a.mk_app(claim_c, ve);
        let ce = a.mk_app(cert_c, ve);
        let body = mk_pack_wchk_app(a, ce, cl);
        mk_lam(a, 0, te, body)
    };
    let encode_envelope_def = admit_or_reuse_def_const(
        core,
        C_ENCODE_ENVELOPE,
        0,
        register_prov_holw_sigs,
        mk_encode_envelope_rhs,
    )?;

    let mk_pack_check_input_rhs = |a: &mut HolArena| -> TermId {
        let tb = a.ty_bytes();
        let vphi = a.mk_fvar(0, tb);
        let vpi = a.mk_fvar(1, tb);
        let body = mk_pack_wchk_app(a, vpi, vphi);
        mk_lam_many(a, &[(0, tb), (1, tb)], body)
    };
    let pack_check_input_def = admit_or_reuse_def_const(
        core,
        C_PACK_CHECK_INPUT,
        0,
        register_prov_holw_sigs,
        mk_pack_check_input_rhs,
    )?;
    let pack_check_input_unfold = admit_unfold_eq(
        core,
        C_PACK_CHECK_INPUT,
        0,
        pack_check_input_def,
        |a| vec![a.ty_bytes(), a.ty_bytes()],
        register_prov_holw_sigs,
        mk_pack_check_input_rhs,
    )?;

    let prove_envelope_proj = |core: &mut Core, is_claim: bool| -> Result<Hash, CoreError> {
        let mut a = TheoryArena::new();
        register_prov_holw_sigs(&mut a);
        let (b, tb, te) = (a.ty_bool(), a.ty_bytes(), ty_check_envelope(&mut a));
        let p_bb = ty_pair(&mut a, tb, tb);
        let (vphi, vpi) = (a.mk_fvar(0, tb), a.mk_fvar(1, tb));
        let pr = mk_pair(&mut a, tb, tb, vphi, vpi);
        let mk_c = a.mk_const0(C_MK_ENVELOPE);
        let abs_c = a.mk_const0(C_ABS_CHECK_ENVELOPE);
        let rep_c = a.mk_const0(C_REP_CHECK_ENVELOPE);
        let is_rep_c = a.mk_const0(C_IS_CHECK_ENVELOPE_REP);
        let proj_c = a.mk_const0(if is_claim { C_ENVELOPE_CLAIM } else { C_ENVELOPE_CERT });
        let pair_proj_c = a.mk_const(
            if is_claim { crate::logic::C_FST } else { crate::logic::C_SND },
            vec![tb, tb],
        );
        let env = mk_app2(&mut a, mk_c, vphi, vpi);

        let proj_u_concl = {
            let ve = a.mk_fvar(0, te);
            let lhs = a.mk_app(proj_c, ve);
            let re = a.mk_app(rep_c, ve);
            let rhs = a.mk_app(pair_proj_c, re);
            a.mk_eq_typed(tb, lhs, rhs)
        };
        let mk_u_concl = {
            let abs_pr = a.mk_app(abs_c, pr);
            a.mk_eq_typed(te, env, abs_pr)
        };
        let is_rep_def_concl = {
            let tr = mk_c_true(&mut a);
            let rhs = mk_lam(&mut a, 0, p_bb, tr);
            let ft = a.ty_fun(p_bb, b);
            a.mk_eq_typed(ft, is_rep_c, rhs)
        };
        let rep_abs_schema = {
            let vr = a.mk_fvar(0, p_bb);
            let p_r = a.mk_app(is_rep_c, vr);
            let ar = a.mk_app(abs_c, vr);
            let rar = a.mk_app(rep_c, ar);
            let eq = a.mk_eq_typed(p_bb, rar, vr);
            a.mk_eq_typed(b, p_r, eq)
        };

        let mut tp = TheoryProof::new(&mut a);
        let r_pu = tp.ref_thm_concl(
            if is_claim { envelope_claim_unfold } else { envelope_cert_unfold },
            proj_u_concl,
        );
        let u_proj = tp.inst_term(r_pu, vec![(0, te, env)]);
        let r_mu = tp.ref_thm_concl(mk_envelope_unfold, mk_u_concl);
        let rep_env = tp.app_eq(rep_c, r_mu);

        let r_ird = tp.ref_thm_concl(is_check_envelope_rep_def, is_rep_def_concl);
        let u_ir = tp.unfold_const_app(r_ird, &[pr]);
        let tr = tp.truth(&logic);
        let is_rep_pr = tp.eq_mp_rev(u_ir, tr);
        let r_ra = tp.ref_thm_concl(check_envelope_bij.rep_abs, rep_abs_schema);
        let ra_pr = tp.inst_term(r_ra, vec![(0, p_bb, pr)]);
        let rep_abs_eq = tp.eq_mp(ra_pr, is_rep_pr);
        let rep_eq_pr = tp.trans(rep_env, rep_abs_eq);
        let p_eq = tp.app_eq(pair_proj_c, rep_eq_pr);
        let pair_step = if is_claim {
            tp.fst_pair_step(&logic, tb, tb, vphi, vpi)
        } else {
            tp.snd_pair_step(&logic, tb, tb, vphi, vpi)
        };
        let goal = tp.trans_chain(&[u_proj, p_eq, pair_step]);
        let _ = tp.forall_intro_many(&logic, &[(0, tb), (1, tb)], goal);
        Ok(core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash)
    };
    let envelope_claim_mk = prove_envelope_proj(core, true)?;
    let envelope_cert_mk = prove_envelope_proj(core, false)?;

    let mk_envelope_inj = {
        let mut a = TheoryArena::new();
        register_prov_holw_sigs(&mut a);
        let (tb, te) = (a.ty_bytes(), ty_check_envelope(&mut a));
        let (p1, q1, p2, q2) = (
            a.mk_fvar(0, tb),
            a.mk_fvar(1, tb),
            a.mk_fvar(2, tb),
            a.mk_fvar(3, tb),
        );
        let mk_c = a.mk_const0(C_MK_ENVELOPE);
        let claim_c = a.mk_const0(C_ENVELOPE_CLAIM);
        let cert_c = a.mk_const0(C_ENVELOPE_CERT);
        let e1 = mk_app2(&mut a, mk_c, p1, q1);
        let e2 = mk_app2(&mut a, mk_c, p2, q2);
        let hyp = a.mk_eq_typed(te, e1, e2);
        let claim_mk_concl = {
            let x = a.mk_fvar(0, tb);
            let y = a.mk_fvar(1, tb);
            let exy = mk_app2(&mut a, mk_c, x, y);
            let lhs = a.mk_app(claim_c, exy);
            let eq = a.mk_eq_typed(tb, lhs, x);
            mk_forall_many(&mut a, &[(0, tb), (1, tb)], eq)
        };
        let cert_mk_concl = {
            let x = a.mk_fvar(0, tb);
            let y = a.mk_fvar(1, tb);
            let exy = mk_app2(&mut a, mk_c, x, y);
            let lhs = a.mk_app(cert_c, exy);
            let eq = a.mk_eq_typed(tb, lhs, y);
            mk_forall_many(&mut a, &[(0, tb), (1, tb)], eq)
        };

        let mut tp = TheoryProof::new(&mut a);
        let a_h = tp.assume(hyp);
        let r_cl = tp.ref_thm_concl(envelope_claim_mk, claim_mk_concl);
        let c1 = tp.forall_elim_many(&logic, r_cl, &[p1, q1]);
        let c2 = tp.forall_elim_many(&logic, r_cl, &[p2, q2]);
        let c1_s = tp.sym(c1);
        let claim_ah = tp.app_eq(claim_c, a_h);
        let p_eq = tp.trans_chain(&[c1_s, claim_ah, c2]);

        let r_ce = tp.ref_thm_concl(envelope_cert_mk, cert_mk_concl);
        let d1 = tp.forall_elim_many(&logic, r_ce, &[p1, q1]);
        let d2 = tp.forall_elim_many(&logic, r_ce, &[p2, q2]);
        let d1_s = tp.sym(d1);
        let cert_ah = tp.app_eq(cert_c, a_h);
        let q_eq = tp.trans_chain(&[d1_s, cert_ah, d2]);

        let both = tp.conj(&logic, p_eq, q_eq);
        let imp = tp.disch(&logic, hyp, both);
        let _ = tp.forall_intro_many(&logic, &[(0, tb), (1, tb), (2, tb), (3, tb)], imp);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // UNCONDITIONAL `pack_check_input_inj` grounded via `WasmBridgeAxiomKind::PackWchkInputInj`!
    let pack_check_input_inj = {
        let mut a = TheoryArena::new();
        register_prov_holw_sigs(&mut a);
        let (tb, b) = (a.ty_bytes(), a.ty_bool());
        let (p1, q1, p2, q2) = (
            a.mk_fvar(0, tb),
            a.mk_fvar(1, tb),
            a.mk_fvar(2, tb),
            a.mk_fvar(3, tb),
        );
        let pack_c = a.mk_const0(C_PACK_CHECK_INPUT);
        let pk1 = mk_app2(&mut a, pack_c, p1, q1);
        let pk2 = mk_app2(&mut a, pack_c, p2, q2);
        let hyp = a.mk_eq_typed(tb, pk1, pk2);
        let pack_u_concl = {
            let x = a.mk_fvar(0, tb);
            let y = a.mk_fvar(1, tb);
            let lhs = mk_app2(&mut a, pack_c, x, y);
            let rhs = mk_pack_wchk_app(&mut a, y, x);
            a.mk_eq_typed(tb, lhs, rhs)
        };
        let ax_concl = {
            let (pi1, phi1, pi2, phi2) = (
                a.mk_fvar(0, tb),
                a.mk_fvar(1, tb),
                a.mk_fvar(2, tb),
                a.mk_fvar(3, tb),
            );
            let w1 = mk_pack_wchk_app(&mut a, pi1, phi1);
            let w2 = mk_pack_wchk_app(&mut a, pi2, phi2);
            let h = a.mk_eq_typed(tb, w1, w2);
            let e_pi = a.mk_eq_typed(tb, pi1, pi2);
            let e_phi = a.mk_eq_typed(tb, phi1, phi2);
            let both = a.mk_and(e_pi, e_phi);
            let imp = a.mk_imp(h, both);
            let f3 = a.mk_forall(3, tb, imp);
            let f2 = a.mk_forall(2, tb, f3);
            let f1 = a.mk_forall(1, tb, f2);
            a.mk_forall(0, tb, f1)
        };
        let prim_imp_eq_concl = {
            let vp = a.mk_fvar(0, b);
            let vq = a.mk_fvar(1, b);
            let l = a.mk_imp(vp, vq);
            let r = mk_c_imp(&mut a, vp, vq);
            a.mk_eq_typed(b, l, r)
        };
        let prim_and_eq_concl = {
            let vp = a.mk_fvar(0, b);
            let vq = a.mk_fvar(1, b);
            let l = a.mk_and(vp, vq);
            let r = mk_c_and(&mut a, vp, vq);
            a.mk_eq_typed(b, l, r)
        };
        let w1_t = mk_pack_wchk_app(&mut a, q1, p1);
        let w2_t = mk_pack_wchk_app(&mut a, q2, p2);
        let w_eq_tm = a.mk_eq_typed(tb, w1_t, w2_t);
        let eq_q = a.mk_eq_typed(tb, q1, q2);
        let eq_p = a.mk_eq_typed(tb, p1, p2);
        let prim_both_tm = a.mk_and(eq_q, eq_p);

        let mut tp = TheoryProof::new(&mut a);
        let a_h = tp.assume(hyp);
        let r_pu = tp.ref_thm_concl(pack_check_input_unfold, pack_u_concl);
        let u1 = tp.inst_term(r_pu, vec![(0, tb, p1), (1, tb, q1)]);
        let u2 = tp.inst_term(r_pu, vec![(0, tb, p2), (1, tb, q2)]);
        let u1_s = tp.sym(u1);
        let w_eq = tp.trans_chain(&[u1_s, a_h, u2]);

        let ax = tp.foundational_axiom(
            FoundationalAxiomKind::WasmBridge(WasmBridgeAxiomKind::PackWchkInputInj),
            ax_concl,
        );
        let i0 = prim_forall_elim(&mut tp, ax, q1);
        let i1 = prim_forall_elim(&mut tp, i0, p1);
        let i2 = prim_forall_elim(&mut tp, i1, q2);
        let i3 = prim_forall_elim(&mut tp, i2, p2);
        let r_pie = tp.ref_thm_concl(logic.prim_imp_eq, prim_imp_eq_concl);
        let pie = tp.inst_term(r_pie, vec![(0, b, w_eq_tm), (1, b, prim_both_tm)]);
        let c_imp_th = tp.eq_mp(pie, i3);
        let p_both = tp.mp(&logic, c_imp_th, w_eq);
        let r_pae = tp.ref_thm_concl(logic.prim_and_eq, prim_and_eq_concl);
        let pae = tp.inst_term(r_pae, vec![(0, b, eq_q), (1, b, eq_p)]);
        let c_both = tp.eq_mp(pae, p_both);
        let th_q = tp.conj_l(&logic, c_both);
        let th_p = tp.conj_r(&logic, c_both);
        let res = tp.conj(&logic, th_p, th_q);
        let imp = tp.disch(&logic, hyp, res);
        let _ = tp.forall_intro_many(&logic, &[(0, tb), (1, tb), (2, tb), (3, tb)], imp);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // 7. `C_DETVM_ACCEPTS` (uses built-in `CONST_PACK_WCHK_INPUT pi phi` directly!),
    //    `C_CHECKER_SOUND`, `C_CHECKER_SIMULATES`, `C_CHECKER_BYTE_REFINES`, `C_CHECKER_SIM_REFINES`
    let mk_detvm_accepts_rhs = |a: &mut HolArena| -> TermId {
        let (th, tb, tu64, to) = (a.ty_hash(), a.ty_bytes(), a.ty_u64(), a.ty_outcome());
        let (vk, vpi, vphi, vf) = (
            a.mk_fvar(0, th),
            a.mk_fvar(1, tb),
            a.mk_fvar(2, tb),
            a.mk_fvar(3, tu64),
        );
        let packed = mk_pack_wchk_app(a, vpi, vphi);
        let ev = mk_eval_wasm_app(a, vk, packed, vf);
        let ok1 = a.intern_term(TermKind::OutcomeLit(VmOutcome::Ok(Some(Val::I32(1)))));
        let eq1 = a.mk_eq_typed(to, ev, ok1);
        let is_ok_c = a.mk_const0(CONST_WASM_IS_OK);
        let is_ok = a.mk_app(is_ok_c, ev);
        let body = mk_c_and(a, eq1, is_ok);
        mk_lam_many(a, &[(0, th), (1, tb), (2, tb), (3, tu64)], body)
    };
    let detvm_accepts_def = admit_or_reuse_def_const(
        core,
        C_DETVM_ACCEPTS,
        0,
        register_prov_holw_sigs,
        mk_detvm_accepts_rhs,
    )?;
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
    let checker_sound_def = admit_or_reuse_def_const(
        core,
        C_CHECKER_SOUND,
        0,
        register_prov_holw_sigs,
        mk_checker_sound_rhs,
    )?;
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
    // 8. Prove `C_PROV_DERIV` Induction, Consistency, Soundness, & All 10 Rules + 6 Axioms
    // ========================================================================

    let prov_deriv_unfold_concl = |a: &mut HolArena| -> TermId {
        let (td, b) = (ty_hol_deriv(a), a.ty_bool());
        let pty = a.ty_fun(td, b);
        let vd = a.mk_fvar(0, td);
        let vp = a.mk_fvar(1, pty);
        let lhs = mk_prov_deriv_app(a, vd);
        let cl_c = a.mk_const0(C_PROV_HOLW_CLOSED);
        let cl_p = a.mk_app(cl_c, vp);
        let p_d = a.mk_app(vp, vd);
        let imp = mk_c_imp(a, cl_p, p_d);
        let rhs = mk_c_forall(a, 1, pty, imp);
        a.mk_eq_typed(b, lhs, rhs)
    };
    let closed_unfold_concl = |a: &mut HolArena| -> TermId {
        let (td, b) = (ty_hol_deriv(a), a.ty_bool());
        let pty = a.ty_fun(td, b);
        let vp = a.mk_fvar(0, pty);
        let cl_c = a.mk_const0(C_PROV_HOLW_CLOSED);
        let lhs = a.mk_app(cl_c, vp);
        let rhs = mk_prov_holw_closed_body(a, vp);
        a.mk_eq_typed(b, lhs, rhs)
    };
    let prov_holw_unfold_concl = |a: &mut HolArena| -> TermId {
        let (tb, td, b) = (a.ty_bytes(), ty_hol_deriv(a), a.ty_bool());
        let vphi = a.mk_fvar(0, tb);
        let vd = a.mk_fvar(1, td);
        let lhs = mk_prov_holw_app(a, vphi);
        let pd = mk_prov_deriv_app(a, vd);
        let enc_c = a.mk_const0(C_ENCODE_DERIV);
        let ed = a.mk_app(enc_c, vd);
        let eq = a.mk_eq_typed(tb, ed, vphi);
        let conj = mk_c_and(a, pd, eq);
        let rhs = mk_c_exists(a, 1, td, conj);
        a.mk_eq_typed(b, lhs, rhs)
    };

    // prov_holw_ind: ∀P:(HolDeriv->Bool). C_PROV_HOLW_CLOSED P ==> (∀d. C_PROV_DERIV d ==> P d)
    let prov_holw_ind = {
        let mut a = TheoryArena::new();
        register_prov_holw_sigs(&mut a);
        let (td, b) = (ty_hol_deriv(&mut a), a.ty_bool());
        let pty = a.ty_fun(td, b);
        let vp = a.mk_fvar(0, pty);
        let vd = a.mk_fvar(1, td);
        let pu_c = prov_deriv_unfold_concl(&mut a);
        let cl_c = a.mk_const0(C_PROV_HOLW_CLOSED);
        let cl_p = a.mk_app(cl_c, vp);
        let prov_d = mk_prov_deriv_app(&mut a, vd);

        let mut tp = TheoryProof::new(&mut a);
        let r_pu = tp.ref_thm_concl(prov_deriv_unfold, pu_c);
        let a_cl = tp.assume(cl_p);
        let a_prov = tp.assume(prov_d);
        let u_d = tp.inst_term(r_pu, vec![(0, td, vd)]);
        let all_p = tp.eq_mp(u_d, a_prov);
        let imp_p = tp.forall_elim(&logic, all_p, vp);
        let p_d = tp.mp(&logic, imp_p, a_cl);
        let imp_d = tp.disch(&logic, prov_d, p_d);
        let all_d = tp.forall_intro(&logic, 1, td, imp_d);
        let imp_cl = tp.disch(&logic, cl_p, all_d);
        let _ = tp.forall_intro(&logic, 0, pty, imp_cl);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    let ind_concl_fn = |a: &mut HolArena| -> TermId {
        let (td, b) = (ty_hol_deriv(a), a.ty_bool());
        let pty = a.ty_fun(td, b);
        let vp = a.mk_fvar(0, pty);
        let vd = a.mk_fvar(1, td);
        let cl_c = a.mk_const0(C_PROV_HOLW_CLOSED);
        let cl_p = a.mk_app(cl_c, vp);
        let prov_d = mk_prov_deriv_app(a, vd);
        let p_d = a.mk_app(vp, vd);
        let imp_d = mk_c_imp(a, prov_d, p_d);
        let all_d = mk_c_forall(a, 1, td, imp_d);
        let imp_cl = mk_c_imp(a, cl_p, all_d);
        mk_c_forall(a, 0, pty, imp_cl)
    };

    let un_defs: [(u32, Hash, u32, bool); 8] = [
        (C_RULE_REFL, rule_refl_def, 1, false),
        (C_RULE_ASSUME, rule_assume_def, 6, false),
        (C_AX_BASE_ETA, ax_eta_def, 11, false),
        (C_AX_BASE_CHOICE, ax_choice_def, 12, false),
        (C_AX_BASE_INFINITY, ax_infinity_def, 13, false),
        (C_AX_BASE_WASM_REFL, ax_wasm_refl_def, 14, false),
        (C_AX_BASE_WASM_SMALL_STEP, ax_wasm_small_step_def, 15, true),
        (C_AX_BASE_WASM_BRIDGE, ax_wasm_bridge_def, 16, false),
    ];
    // (const_id, def_hash, tag, kind: 0=bin_l, 1=bin_r, 2=bin_param)
    let bin_defs: [(u32, Hash, u32, u8); 8] = [
        (C_RULE_TRANS, rule_trans_def, 2, 0),
        (C_RULE_MK_COMB, rule_mk_comb_def, 3, 0),
        (C_RULE_ABS, rule_abs_def, 4, 2),
        (C_RULE_BETA, rule_beta_def, 5, 0),
        (C_RULE_EQ_MP, rule_eq_mp_def, 7, 1),
        (C_RULE_DEDUCT_ANTISYM, rule_deduct_antisym_def, 8, 0),
        (C_RULE_INST_TYPE, rule_inst_type_def, 9, 2),
        (C_RULE_INST_TERM, rule_inst_term_def, 10, 2),
    ];

    // `prov_deriv_not_atom`: `∀phi:Bytes. ¬(C_PROV_DERIV (C_DERIV_ATOM phi))`
    let prov_deriv_not_atom = {
        let mut a = TheoryArena::new();
        register_prov_holw_sigs(&mut a);
        let (tb, nat, td, b) = (a.ty_bytes(), ty_nat(&mut a), ty_hol_deriv(&mut a), a.ty_bool());
        let pty = a.ty_fun(td, b);
        let td_td = a.ty_fun(td, td);
        let tb_td_td = a.ty_fun(tb, td_td);
        let td_td_td = a.ty_fun(td, td_td);
        let tb_td_td_td = a.ty_fun(tb, td_td_td);
        let tc = a.mk_const0(C_DERIV_TAG);
        let ec = a.mk_const0(C_ENCODE_DERIV);
        let z = mk_nat_zero(&mut a);
        let p_nonzero = {
            let vd = a.mk_fvar(20, td);
            let td_v = a.mk_app(tc, vd);
            let eq0 = a.mk_eq_typed(nat, td_v, z);
            let neq0 = mk_c_not(&mut a, eq0);
            mk_lam(&mut a, 20, td, neq0)
        };
        let cu_c = closed_unfold_concl(&mut a);
        let ind_c = ind_concl_fn(&mut a);
        let tu_c = tag_un_concl_fn(&mut a);
        let tb_c = tag_bin_concl_fn(&mut a);
        let ta_c = {
            let vb = a.mk_fvar(0, tb);
            let ac = a.mk_const0(C_DERIV_ATOM);
            let ab = a.mk_app(ac, vb);
            let tab = a.mk_app(tc, ab);
            let eq = a.mk_eq_typed(nat, tab, z);
            mk_c_forall(&mut a, 0, tb, eq)
        };
        let mut un_concls = Vec::new();
        for &(cid, _, tag, _) in &un_defs {
            let rc = a.mk_const0(cid);
            let rhs = mk_un_rule_rhs(&mut a, tag);
            un_concls.push(a.mk_eq_typed(tb_td_td, rc, rhs));
        }
        let mut bin_concls = Vec::new();
        for &(cid, _, tag, _) in &bin_defs {
            let rc = a.mk_const0(cid);
            let rhs = mk_bin_rule_rhs(&mut a, tag);
            bin_concls.push(a.mk_eq_typed(tb_td_td_td, rc, rhs));
        }
        let vphi9 = a.mk_fvar(9, tb);
        let vx = a.mk_fvar(10, td);
        let vy = a.mk_fvar(11, td);
        let px = a.mk_app(p_nonzero, vx);
        let py = a.mk_app(p_nonzero, vy);
        let wit_b = a.intern_bytes(HOLW_REFL_WITNESS_BYTES);
        let phi_eq_wit = a.mk_eq_typed(tb, vphi9, wit_b);
        let phi_valid = mk_poly34_claim_valid_app(&mut a, vphi9);
        let enc_x = a.mk_app(ec, vx);
        let enc_y = a.mk_app(ec, vy);
        let phi_eq_ex = a.mk_eq_typed(tb, vphi9, enc_x);
        let phi_eq_ey = a.mk_eq_typed(tb, vphi9, enc_y);
        let hyp_bin_l = mk_c_and_many(&mut a, &[px, py, phi_eq_ex]);
        let hyp_bin_r = mk_c_and_many(&mut a, &[px, py, phi_eq_ey]);
        let hyp_bin_p = mk_c_and(&mut a, py, phi_eq_ey);

        let vphi0 = a.mk_fvar(0, tb);
        let ac = a.mk_const0(C_DERIV_ATOM);
        let atom_phi = a.mk_app(ac, vphi0);
        let hyp_atom = mk_prov_deriv_app(&mut a, atom_phi);

        let mut tp = TheoryProof::new(&mut a);
        let r_tu = tp.ref_thm_concl(deriv_tag_un, tu_c);
        let r_tb = tp.ref_thm_concl(deriv_tag_bin, tb_c);

        let prove_un_cl = |tp: &mut TheoryProof<'_>, idx: usize| -> Step {
            let (cid, def_h, tag, is_poly) = un_defs[idx];
            let r_def = tp.ref_thm_concl(def_h, un_concls[idx]);
            let rc = tp.arena_mut().mk_const0(cid);
            let rx = mk_app2(tp.arena_mut(), rc, vphi9, vx);
            let u = tp.unfold_const_app(r_def, &[vphi9, vx]);
            let k = mk_nat_num(tp.arena_mut(), tag);
            let au = tp.app_eq(tc, u);
            let tk = tp.forall_elim_many(&logic, r_tu, &[k, vphi9, vx]);
            let tag_rx = tp.trans(au, tk);
            let tag_rx_tm = tp.arena_mut().mk_app(tc, rx);
            let eq0_rx = tp.arena_mut().mk_eq_typed(nat, tag_rx_tm, z);
            let a_eq0 = tp.assume(eq0_rx);
            let tag_rx_s = tp.sym(tag_rx);
            let k_eq0 = tp.trans(tag_rx_s, a_eq0);
            let pred_k = mk_nat_num(tp.arena_mut(), tag - 1);
            let neq0 = prove_nat_suc_neq_zero_step(tp, &nat_list, pred_k);
            let fls = tp.not_elim(&logic, neq0, k_eq0);
            let not_eq0 = tp.not_intro(&logic, eq0_rx, fls);
            let b_rx = tp.beta(p_nonzero, rx);
            let p_rx = tp.eq_mp_rev(b_rx, not_eq0);
            let imp = tp.disch(&logic, if is_poly { phi_valid } else { phi_eq_wit }, p_rx);
            tp.forall_intro_many(&logic, &[(9, tb), (10, td)], imp)
        };
        let prove_bin_cl = |tp: &mut TheoryProof<'_>, idx: usize| -> Step {
            let (cid, def_h, tag, kind) = bin_defs[idx];
            let r_def = tp.ref_thm_concl(def_h, bin_concls[idx]);
            let rc = tp.arena_mut().mk_const0(cid);
            let rxy = mk_app3(tp.arena_mut(), rc, vphi9, vx, vy);
            let u = tp.unfold_const_app(r_def, &[vphi9, vx, vy]);
            let k = mk_nat_num(tp.arena_mut(), tag);
            let au = tp.app_eq(tc, u);
            let tk = tp.forall_elim_many(&logic, r_tb, &[k, vphi9, vx, vy]);
            let tag_rxy = tp.trans(au, tk);
            let tag_rxy_tm = tp.arena_mut().mk_app(tc, rxy);
            let eq0_rxy = tp.arena_mut().mk_eq_typed(nat, tag_rxy_tm, z);
            let a_eq0 = tp.assume(eq0_rxy);
            let tag_rxy_s = tp.sym(tag_rxy);
            let k_eq0 = tp.trans(tag_rxy_s, a_eq0);
            let pred_k = mk_nat_num(tp.arena_mut(), tag - 1);
            let neq0 = prove_nat_suc_neq_zero_step(tp, &nat_list, pred_k);
            let fls = tp.not_elim(&logic, neq0, k_eq0);
            let not_eq0 = tp.not_intro(&logic, eq0_rxy, fls);
            let b_rxy = tp.beta(p_nonzero, rxy);
            let p_rxy = tp.eq_mp_rev(b_rxy, not_eq0);
            let hyp = match kind {
                0 => hyp_bin_l,
                1 => hyp_bin_r,
                _ => hyp_bin_p,
            };
            let imp = tp.disch(&logic, hyp, p_rxy);
            tp.forall_intro_many(&logic, &[(9, tb), (10, td), (11, td)], imp)
        };

        let clause_steps = [
            prove_un_cl(&mut tp, 0),
            prove_bin_cl(&mut tp, 0),
            prove_bin_cl(&mut tp, 1),
            prove_bin_cl(&mut tp, 2),
            prove_bin_cl(&mut tp, 3),
            prove_un_cl(&mut tp, 1),
            prove_bin_cl(&mut tp, 4),
            prove_bin_cl(&mut tp, 5),
            prove_bin_cl(&mut tp, 6),
            prove_bin_cl(&mut tp, 7),
            prove_un_cl(&mut tp, 2),
            prove_un_cl(&mut tp, 3),
            prove_un_cl(&mut tp, 4),
            prove_un_cl(&mut tp, 5),
            prove_un_cl(&mut tp, 6),
            prove_un_cl(&mut tp, 7),
        ];
        let all_clauses = conj_many_steps(&mut tp, &logic, &clause_steps);
        let r_cu = tp.ref_thm_concl(prov_holw_closed_unfold, cu_c);
        let cu_inst = tp.inst_term(r_cu, vec![(0, pty, p_nonzero)]);
        let th_closed = tp.eq_mp_rev(cu_inst, all_clauses);

        let r_ind = tp.ref_thm_concl(prov_holw_ind, ind_c);
        let ind_p = tp.forall_elim(&logic, r_ind, p_nonzero);
        let all_d = tp.mp(&logic, ind_p, th_closed);
        let imp_atom = tp.forall_elim(&logic, all_d, atom_phi);
        let a_prov_atom = tp.assume(hyp_atom);
        let p_atom = tp.mp(&logic, imp_atom, a_prov_atom);
        let b_atom = tp.beta(p_nonzero, atom_phi);
        let not_tag_z = tp.eq_mp(b_atom, p_atom);
        let r_ta = tp.ref_thm_concl(deriv_tag_atom, ta_c);
        let tag_z = tp.forall_elim(&logic, r_ta, vphi0);
        let fls = tp.not_elim(&logic, not_tag_z, tag_z);
        let not_prov = tp.not_intro(&logic, hyp_atom, fls);
        let _ = tp.forall_intro(&logic, 0, tb, not_prov);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // `prov_holw_sound_concl`: `∀phi:Bytes. C_PROV_HOLW phi ==> (phi = HOLW_REFL_WITNESS_BYTES ∨ C_POLY34_CLAIM_VALID phi)`
    let prov_holw_sound_concl = {
        let mut a = TheoryArena::new();
        register_prov_holw_sigs(&mut a);
        let (tb, td, b) = (a.ty_bytes(), ty_hol_deriv(&mut a), a.ty_bool());
        let pty = a.ty_fun(td, b);
        let td_td = a.ty_fun(td, td);
        let tb_td_td = a.ty_fun(tb, td_td);
        let td_td_td = a.ty_fun(td, td_td);
        let tb_td_td_td = a.ty_fun(tb, td_td_td);
        let ec = a.mk_const0(C_ENCODE_DERIV);
        let wit_b = a.intern_bytes(HOLW_REFL_WITNESS_BYTES);

        let valid_or = |a: &mut HolArena, t_phi: TermId| -> TermId {
            let e_w = a.mk_eq_typed(tb, t_phi, wit_b);
            let pv = mk_poly34_claim_valid_app(a, t_phi);
            mk_c_or(a, e_w, pv)
        };
        let valid_ctx = {
            let vb = a.mk_fvar(30, tb);
            let bd = valid_or(&mut a, vb);
            mk_lam(&mut a, 30, tb, bd)
        };
        let p_sound = {
            let vd = a.mk_fvar(20, td);
            let ed = a.mk_app(ec, vd);
            let bd = valid_or(&mut a, ed);
            mk_lam(&mut a, 20, td, bd)
        };
        let cu_c = closed_unfold_concl(&mut a);
        let ind_c = ind_concl_fn(&mut a);
        let phu_c = prov_holw_unfold_concl(&mut a);
        let en_un_c = concl_un_concl_fn(&mut a);
        let en_bin_c = concl_bin_concl_fn(&mut a);

        let mut un_concls = Vec::new();
        for &(cid, _, tag, _) in &un_defs {
            let rc = a.mk_const0(cid);
            let rhs = mk_un_rule_rhs(&mut a, tag);
            un_concls.push(a.mk_eq_typed(tb_td_td, rc, rhs));
        }
        let mut bin_concls = Vec::new();
        for &(cid, _, tag, _) in &bin_defs {
            let rc = a.mk_const0(cid);
            let rhs = mk_bin_rule_rhs(&mut a, tag);
            bin_concls.push(a.mk_eq_typed(tb_td_td_td, rc, rhs));
        }

        let vphi9 = a.mk_fvar(9, tb);
        let vx = a.mk_fvar(10, td);
        let vy = a.mk_fvar(11, td);
        let px = a.mk_app(p_sound, vx);
        let py = a.mk_app(p_sound, vy);
        let phi_eq_wit = a.mk_eq_typed(tb, vphi9, wit_b);
        let phi_valid = mk_poly34_claim_valid_app(&mut a, vphi9);
        let enc_x = a.mk_app(ec, vx);
        let enc_y = a.mk_app(ec, vy);
        let phi_eq_ex = a.mk_eq_typed(tb, vphi9, enc_x);
        let phi_eq_ey = a.mk_eq_typed(tb, vphi9, enc_y);
        let hyp_bin_l = mk_c_and_many(&mut a, &[px, py, phi_eq_ex]);
        let hyp_bin_r = mk_c_and_many(&mut a, &[px, py, phi_eq_ey]);
        let hyp_bin_p = mk_c_and(&mut a, py, phi_eq_ey);

        let vphi0 = a.mk_fvar(0, tb);
        let vd1 = a.mk_fvar(1, td);
        let hyp_prov = mk_prov_holw_app(&mut a, vphi0);
        let ex_body = {
            let pd = mk_prov_deriv_app(&mut a, vd1);
            let ed = a.mk_app(ec, vd1);
            let eq = a.mk_eq_typed(tb, ed, vphi0);
            mk_c_and(&mut a, pd, eq)
        };

        let mut tp = TheoryProof::new(&mut a);
        let r_eu = tp.ref_thm_concl(deriv_concl_un, en_un_c);
        let r_eb = tp.ref_thm_concl(deriv_concl_bin, en_bin_c);

        let prove_un_cl = |tp: &mut TheoryProof<'_>, idx: usize| -> Step {
            let (cid, def_h, tag, is_poly) = un_defs[idx];
            let r_def = tp.ref_thm_concl(def_h, un_concls[idx]);
            let rc = tp.arena_mut().mk_const0(cid);
            let rx = mk_app2(tp.arena_mut(), rc, vphi9, vx);
            let u = tp.unfold_const_app(r_def, &[vphi9, vx]);
            let k = mk_nat_num(tp.arena_mut(), tag);
            let au = tp.app_eq(ec, u);
            let ek = tp.forall_elim_many(&logic, r_eu, &[k, vphi9, vx]);
            let enc_rx = tp.trans(au, ek); // ENCODE_DERIV rx = vphi9
            let hyp = if is_poly { phi_valid } else { phi_eq_wit };
            let a_h = tp.assume(hyp);
            let v_phi = if is_poly {
                tp.or_intro_r(&logic, phi_eq_wit, a_h)
            } else {
                tp.or_intro_l(&logic, a_h, phi_valid)
            };
            let enc_rx_s = tp.sym(enc_rx);
            let rw = tp.rewrite_ctx(valid_ctx, enc_rx_s);
            let v_erx = tp.eq_mp(rw, v_phi);
            let b_rx = tp.beta(p_sound, rx);
            let p_rx = tp.eq_mp_rev(b_rx, v_erx);
            let imp = tp.disch(&logic, hyp, p_rx);
            tp.forall_intro_many(&logic, &[(9, tb), (10, td)], imp)
        };
        let prove_bin_cl = |tp: &mut TheoryProof<'_>, idx: usize| -> Step {
            let (cid, def_h, tag, kind) = bin_defs[idx];
            let r_def = tp.ref_thm_concl(def_h, bin_concls[idx]);
            let rc = tp.arena_mut().mk_const0(cid);
            let rxy = mk_app3(tp.arena_mut(), rc, vphi9, vx, vy);
            let u = tp.unfold_const_app(r_def, &[vphi9, vx, vy]);
            let k = mk_nat_num(tp.arena_mut(), tag);
            let au = tp.app_eq(ec, u);
            let ek = tp.forall_elim_many(&logic, r_eb, &[k, vphi9, vx, vy]);
            let enc_rxy = tp.trans(au, ek);
            let hyp = match kind {
                0 => hyp_bin_l,
                1 => hyp_bin_r,
                _ => hyp_bin_p,
            };
            let a_h = tp.assume(hyp);
            let (p_src, phi_eq_src, src_var) = match kind {
                0 => {
                    let hpx = tp.conj_l(&logic, a_h);
                    let r1 = tp.conj_r(&logic, a_h);
                    let heq = tp.conj_r(&logic, r1);
                    (hpx, heq, vx)
                }
                1 => {
                    let r1 = tp.conj_r(&logic, a_h);
                    let hpy = tp.conj_l(&logic, r1);
                    let heq = tp.conj_r(&logic, r1);
                    (hpy, heq, vy)
                }
                _ => {
                    let hpy = tp.conj_l(&logic, a_h);
                    let heq = tp.conj_r(&logic, a_h);
                    (hpy, heq, vy)
                }
            };
            let b_src = tp.beta(p_sound, src_var);
            let v_src = tp.eq_mp(b_src, p_src);
            let enc_eq = tp.trans(enc_rxy, phi_eq_src); // ENCODE_DERIV rxy = ENCODE_DERIV src
            let enc_eq_s = tp.sym(enc_eq);
            let rw = tp.rewrite_ctx(valid_ctx, enc_eq_s);
            let v_erxy = tp.eq_mp(rw, v_src);
            let b_rxy = tp.beta(p_sound, rxy);
            let p_rxy = tp.eq_mp_rev(b_rxy, v_erxy);
            let imp = tp.disch(&logic, hyp, p_rxy);
            tp.forall_intro_many(&logic, &[(9, tb), (10, td), (11, td)], imp)
        };

        let clause_steps = [
            prove_un_cl(&mut tp, 0),
            prove_bin_cl(&mut tp, 0),
            prove_bin_cl(&mut tp, 1),
            prove_bin_cl(&mut tp, 2),
            prove_bin_cl(&mut tp, 3),
            prove_un_cl(&mut tp, 1),
            prove_bin_cl(&mut tp, 4),
            prove_bin_cl(&mut tp, 5),
            prove_bin_cl(&mut tp, 6),
            prove_bin_cl(&mut tp, 7),
            prove_un_cl(&mut tp, 2),
            prove_un_cl(&mut tp, 3),
            prove_un_cl(&mut tp, 4),
            prove_un_cl(&mut tp, 5),
            prove_un_cl(&mut tp, 6),
            prove_un_cl(&mut tp, 7),
        ];
        let all_clauses = conj_many_steps(&mut tp, &logic, &clause_steps);
        let r_cu = tp.ref_thm_concl(prov_holw_closed_unfold, cu_c);
        let cu_inst = tp.inst_term(r_cu, vec![(0, pty, p_sound)]);
        let th_closed = tp.eq_mp_rev(cu_inst, all_clauses);

        let r_ind = tp.ref_thm_concl(prov_holw_ind, ind_c);
        let ind_p = tp.forall_elim(&logic, r_ind, p_sound);
        let all_d = tp.mp(&logic, ind_p, th_closed);

        let r_phu = tp.ref_thm_concl(prov_holw_unfold, phu_c);
        let u_phi = tp.inst_term(r_phu, vec![(0, tb, vphi0)]);
        let a_prov = tp.assume(hyp_prov);
        let ex_d = tp.eq_mp(u_phi, a_prov);
        let a_ex = tp.assume(ex_body);
        let th_pd = tp.conj_l(&logic, a_ex);
        let th_eq = tp.conj_r(&logic, a_ex);
        let imp_d = tp.forall_elim(&logic, all_d, vd1);
        let p_d = tp.mp(&logic, imp_d, th_pd);
        let b_d = tp.beta(p_sound, vd1);
        let v_ed = tp.eq_mp(b_d, p_d);
        let rw_phi = tp.rewrite_ctx(valid_ctx, th_eq);
        let v_phi0 = tp.eq_mp(rw_phi, v_ed);
        let v_out = tp.exists_elim(&logic, ex_d, 1, td, v_phi0);
        let imp = tp.disch(&logic, hyp_prov, v_out);
        let _ = tp.forall_intro(&logic, 0, tb, imp);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // Rule introduction helpers
    let prove_un_base_rule = |core: &mut Core, c_rule: u32, clause_idx: usize, is_poly: bool| -> Result<Hash, CoreError> {
        let mut a = TheoryArena::new();
        register_prov_holw_sigs(&mut a);
        let (tb, td, b) = (a.ty_bytes(), ty_hol_deriv(&mut a), a.ty_bool());
        let pty = a.ty_fun(td, b);
        let vphi = a.mk_fvar(0, tb);
        let vx = a.mk_fvar(1, td);
        let vp = a.mk_fvar(2, pty);
        let pu_c = prov_deriv_unfold_concl(&mut a);
        let cu_c = closed_unfold_concl(&mut a);
        let rc = a.mk_const0(c_rule);
        let rx = mk_app2(&mut a, rc, vphi, vx);
        let cl_c = a.mk_const0(C_PROV_HOLW_CLOSED);
        let cl_p = a.mk_app(cl_c, vp);
        let wit_b = a.intern_bytes(HOLW_REFL_WITNESS_BYTES);
        let side = if is_poly {
            mk_poly34_claim_valid_app(&mut a, vphi)
        } else {
            a.mk_eq_typed(tb, vphi, wit_b)
        };

        let mut tp = TheoryProof::new(&mut a);
        let r_pu = tp.ref_thm_concl(prov_deriv_unfold, pu_c);
        let r_cu = tp.ref_thm_concl(prov_holw_closed_unfold, cu_c);
        let a_side = tp.assume(side);
        let a_cl = tp.assume(cl_p);
        let cu_p = tp.inst_term(r_cu, vec![(0, pty, vp)]);
        let all_cl = tp.eq_mp(cu_p, a_cl);
        let c_step = proj_conj_n(&mut tp, &logic, all_cl, clause_idx, 16);
        let c_inst = tp.forall_elim_many(&logic, c_step, &[vphi, vx]);
        let p_rx = tp.mp(&logic, c_inst, a_side);
        let imp_cl = tp.disch(&logic, cl_p, p_rx);
        let all_p = tp.forall_intro(&logic, 2, pty, imp_cl);
        let u_rx = tp.inst_term(r_pu, vec![(0, td, rx)]);
        let prov_rx = tp.eq_mp_rev(u_rx, all_p);
        let imp = tp.disch(&logic, side, prov_rx);
        let _ = tp.forall_intro_many(&logic, &[(0, tb), (1, td)], imp);
        Ok(core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash)
    };

    let prove_bin_step_rule = |core: &mut Core, c_rule: u32, clause_idx: usize, kind: u8| -> Result<Hash, CoreError> {
        let mut a = TheoryArena::new();
        register_prov_holw_sigs(&mut a);
        let (tb, td, b) = (a.ty_bytes(), ty_hol_deriv(&mut a), a.ty_bool());
        let pty = a.ty_fun(td, b);
        let vphi = a.mk_fvar(0, tb);
        let vx = a.mk_fvar(1, td);
        let vy = a.mk_fvar(2, td);
        let vp = a.mk_fvar(3, pty);
        let pu_c = prov_deriv_unfold_concl(&mut a);
        let cu_c = closed_unfold_concl(&mut a);
        let rc = a.mk_const0(c_rule);
        let ec = a.mk_const0(C_ENCODE_DERIV);
        let rxy = mk_app3(&mut a, rc, vphi, vx, vy);
        let prov_x = mk_prov_deriv_app(&mut a, vx);
        let prov_y = mk_prov_deriv_app(&mut a, vy);
        let enc_src = a.mk_app(ec, if kind == 0 { vx } else { vy });
        let eq_src = a.mk_eq_typed(tb, vphi, enc_src);
        let hyp = if kind == 2 {
            mk_c_and(&mut a, prov_y, eq_src)
        } else {
            mk_c_and_many(&mut a, &[prov_x, prov_y, eq_src])
        };
        let cl_c = a.mk_const0(C_PROV_HOLW_CLOSED);
        let cl_p = a.mk_app(cl_c, vp);

        let mut tp = TheoryProof::new(&mut a);
        let r_pu = tp.ref_thm_concl(prov_deriv_unfold, pu_c);
        let r_cu = tp.ref_thm_concl(prov_holw_closed_unfold, cu_c);
        let a_h = tp.assume(hyp);
        let a_cl = tp.assume(cl_p);

        let p_hyp = if kind == 2 {
            let a_py = tp.conj_l(&logic, a_h);
            let a_eq = tp.conj_r(&logic, a_h);
            let u_y = tp.inst_term(r_pu, vec![(0, td, vy)]);
            let all_y = tp.eq_mp(u_y, a_py);
            let imp_y = tp.forall_elim(&logic, all_y, vp);
            let p_y = tp.mp(&logic, imp_y, a_cl);
            tp.conj(&logic, p_y, a_eq)
        } else {
            let a_px = tp.conj_l(&logic, a_h);
            let r1 = tp.conj_r(&logic, a_h);
            let a_py = tp.conj_l(&logic, r1);
            let a_eq = tp.conj_r(&logic, r1);
            let u_x = tp.inst_term(r_pu, vec![(0, td, vx)]);
            let all_x = tp.eq_mp(u_x, a_px);
            let imp_x = tp.forall_elim(&logic, all_x, vp);
            let p_x = tp.mp(&logic, imp_x, a_cl);
            let u_y = tp.inst_term(r_pu, vec![(0, td, vy)]);
            let all_y = tp.eq_mp(u_y, a_py);
            let imp_y = tp.forall_elim(&logic, all_y, vp);
            let p_y = tp.mp(&logic, imp_y, a_cl);
            conj_many_steps(&mut tp, &logic, &[p_x, p_y, a_eq])
        };

        let cu_p = tp.inst_term(r_cu, vec![(0, pty, vp)]);
        let all_cl = tp.eq_mp(cu_p, a_cl);
        let c_step = proj_conj_n(&mut tp, &logic, all_cl, clause_idx, 16);
        let c_xy = tp.forall_elim_many(&logic, c_step, &[vphi, vx, vy]);
        let p_rxy = tp.mp(&logic, c_xy, p_hyp);
        let imp_cl = tp.disch(&logic, cl_p, p_rxy);
        let all_p = tp.forall_intro(&logic, 3, pty, imp_cl);
        let u_rxy = tp.inst_term(r_pu, vec![(0, td, rxy)]);
        let prov_rxy = tp.eq_mp_rev(u_rxy, all_p);
        let imp = tp.disch(&logic, hyp, prov_rxy);
        let _ = tp.forall_intro_many(&logic, &[(0, tb), (1, td), (2, td)], imp);
        Ok(core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash)
    };

    let prov_holw_refl = prove_un_base_rule(core, C_RULE_REFL, 0, false)?;
    let prov_holw_trans = prove_bin_step_rule(core, C_RULE_TRANS, 1, 0)?;
    let prov_holw_mk_comb = prove_bin_step_rule(core, C_RULE_MK_COMB, 2, 0)?;
    let prov_holw_abs = prove_bin_step_rule(core, C_RULE_ABS, 3, 2)?;
    let prov_holw_beta = prove_bin_step_rule(core, C_RULE_BETA, 4, 0)?;
    let prov_holw_assume = prove_un_base_rule(core, C_RULE_ASSUME, 5, false)?;
    let prov_holw_eq_mp = prove_bin_step_rule(core, C_RULE_EQ_MP, 6, 1)?;
    let prov_holw_deduct_antisym = prove_bin_step_rule(core, C_RULE_DEDUCT_ANTISYM, 7, 0)?;
    let prov_holw_inst_type = prove_bin_step_rule(core, C_RULE_INST_TYPE, 8, 2)?;
    let prov_holw_inst_term = prove_bin_step_rule(core, C_RULE_INST_TERM, 9, 2)?;

    let ax_base_hashes = [
        prove_un_base_rule(core, C_AX_BASE_ETA, 10, false)?,
        prove_un_base_rule(core, C_AX_BASE_CHOICE, 11, false)?,
        prove_un_base_rule(core, C_AX_BASE_INFINITY, 12, false)?,
        prove_un_base_rule(core, C_AX_BASE_WASM_REFL, 13, false)?,
        prove_un_base_rule(core, C_AX_BASE_WASM_SMALL_STEP, 14, true)?,
        prove_un_base_rule(core, C_AX_BASE_WASM_BRIDGE, 15, false)?,
    ];
    let prov_holw_foundational_axioms = {
        let mut a = TheoryArena::new();
        register_prov_holw_sigs(&mut a);
        let (tb, td) = (a.ty_bytes(), ty_hol_deriv(&mut a));
        let (vphi, vx) = (a.mk_fvar(0, tb), a.mk_fvar(1, td));
        let wit_b = a.intern_bytes(HOLW_REFL_WITNESS_BYTES);
        let ax_specs = [
            (C_AX_BASE_ETA, false),
            (C_AX_BASE_CHOICE, false),
            (C_AX_BASE_INFINITY, false),
            (C_AX_BASE_WASM_REFL, false),
            (C_AX_BASE_WASM_SMALL_STEP, true),
            (C_AX_BASE_WASM_BRIDGE, false),
        ];
        let concls: Vec<TermId> = ax_specs
            .iter()
            .map(|&(c, is_poly)| {
                let rc = a.mk_const0(c);
                let rx = mk_app2(&mut a, rc, vphi, vx);
                let prx = mk_prov_deriv_app(&mut a, rx);
                let side = if is_poly {
                    mk_poly34_claim_valid_app(&mut a, vphi)
                } else {
                    a.mk_eq_typed(tb, vphi, wit_b)
                };
                let imp = mk_c_imp(&mut a, side, prx);
                mk_forall_many(&mut a, &[(0, tb), (1, td)], imp)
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

    // Concrete witness: `⊢ C_PROV_HOLW (BytesLit(HOLW_REFL_WITNESS_BYTES))`
    let prov_holw_refl_witness = {
        let mut a = TheoryArena::new();
        register_prov_holw_sigs(&mut a);
        let (tb, td) = (a.ty_bytes(), ty_hol_deriv(&mut a));
        let td_td = a.ty_fun(td, td);
        let tb_td_td = a.ty_fun(tb, td_td);
        let wit_b = a.intern_bytes(HOLW_REFL_WITNESS_BYTES);
        let atom_c = a.mk_const0(C_DERIV_ATOM);
        let atom_wit = a.mk_app(atom_c, wit_b);
        let refl_c = a.mk_const0(C_RULE_REFL);
        let ref_d = mk_app2(&mut a, refl_c, wit_b, atom_wit);
        let enc_c = a.mk_const0(C_ENCODE_DERIV);
        let k1 = mk_nat_num(&mut a, 1);

        let prov_refl_concl = {
            let vphi = a.mk_fvar(0, tb);
            let vx = a.mk_fvar(1, td);
            let rx = mk_app2(&mut a, refl_c, vphi, vx);
            let prx = mk_prov_deriv_app(&mut a, rx);
            let eq = a.mk_eq_typed(tb, vphi, wit_b);
            let imp = mk_c_imp(&mut a, eq, prx);
            mk_forall_many(&mut a, &[(0, tb), (1, td)], imp)
        };
        let refl_def_concl = {
            let rhs = mk_un_rule_rhs(&mut a, 1);
            a.mk_eq_typed(tb_td_td, refl_c, rhs)
        };
        let cu_c = concl_un_concl_fn(&mut a);
        let phu_c = prov_holw_unfold_concl(&mut a);
        let ex_pred = {
            let vd = a.mk_fvar(1, td);
            let pd = mk_prov_deriv_app(&mut a, vd);
            let ed = a.mk_app(enc_c, vd);
            let eq = a.mk_eq_typed(tb, ed, wit_b);
            let conj = mk_c_and(&mut a, pd, eq);
            mk_lam(&mut a, 1, td, conj)
        };

        let mut tp = TheoryProof::new(&mut a);
        let r_pr = tp.ref_thm_concl(prov_holw_refl, prov_refl_concl);
        let imp_ref = tp.forall_elim_many(&logic, r_pr, &[wit_b, atom_wit]);
        let r_wit = tp.refl(wit_b);
        let th_prov_ref = tp.mp(&logic, imp_ref, r_wit);

        let r_rd = tp.ref_thm_concl(rule_refl_def, refl_def_concl);
        let u_rd = tp.unfold_const_app(r_rd, &[wit_b, atom_wit]);
        let enc_u = tp.app_eq(enc_c, u_rd);
        let r_cu = tp.ref_thm_concl(deriv_concl_un, cu_c);
        let enc_k1 = tp.forall_elim_many(&logic, r_cu, &[k1, wit_b, atom_wit]);
        let enc_eq_wit = tp.trans(enc_u, enc_k1);

        let both = tp.conj(&logic, th_prov_ref, enc_eq_wit);
        let ex_step = tp.exists_intro(&logic, td, ex_pred, ref_d, both);
        let r_phu = tp.ref_thm_concl(prov_holw_unfold, phu_c);
        let u_p = tp.inst_term(r_phu, vec![(0, tb, wit_b)]);
        let _ = tp.eq_mp_rev(u_p, ex_step);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // Constructive `prov_poly34_of_valid`: `∀phi:Bytes. C_POLY34_CLAIM_VALID phi ==> C_PROV_HOLW phi`
    let prov_poly34_of_valid = {
        let mut a = TheoryArena::new();
        register_prov_holw_sigs(&mut a);
        let (tb, td) = (a.ty_bytes(), ty_hol_deriv(&mut a));
        let td_td = a.ty_fun(td, td);
        let tb_td_td = a.ty_fun(tb, td_td);
        let vphi = a.mk_fvar(0, tb);
        let atom_c = a.mk_const0(C_DERIV_ATOM);
        let atom_phi = a.mk_app(atom_c, vphi);
        let ax_c = a.mk_const0(C_AX_BASE_WASM_SMALL_STEP);
        let d_phi = mk_app2(&mut a, ax_c, vphi, atom_phi);
        let enc_c = a.mk_const0(C_ENCODE_DERIV);
        let k15 = mk_nat_num(&mut a, 15);
        let hyp = mk_poly34_claim_valid_app(&mut a, vphi);

        let ax_rule_concl = {
            let vp = a.mk_fvar(0, tb);
            let vx = a.mk_fvar(1, td);
            let rx = mk_app2(&mut a, ax_c, vp, vx);
            let prx = mk_prov_deriv_app(&mut a, rx);
            let pv = mk_poly34_claim_valid_app(&mut a, vp);
            let imp = mk_c_imp(&mut a, pv, prx);
            mk_forall_many(&mut a, &[(0, tb), (1, td)], imp)
        };
        let ax_def_concl = {
            let rhs = mk_un_rule_rhs(&mut a, 15);
            a.mk_eq_typed(tb_td_td, ax_c, rhs)
        };
        let cu_c = concl_un_concl_fn(&mut a);
        let phu_c = prov_holw_unfold_concl(&mut a);
        let ex_pred = {
            let vd = a.mk_fvar(1, td);
            let pd = mk_prov_deriv_app(&mut a, vd);
            let ed = a.mk_app(enc_c, vd);
            let eq = a.mk_eq_typed(tb, ed, vphi);
            let conj = mk_c_and(&mut a, pd, eq);
            mk_lam(&mut a, 1, td, conj)
        };

        let mut tp = TheoryProof::new(&mut a);
        let a_h = tp.assume(hyp);
        let r_ax = tp.ref_thm_concl(ax_base_hashes[4], ax_rule_concl);
        let imp_d = tp.forall_elim_many(&logic, r_ax, &[vphi, atom_phi]);
        let th_pd = tp.mp(&logic, imp_d, a_h);

        let r_ad = tp.ref_thm_concl(ax_wasm_small_step_def, ax_def_concl);
        let u_ad = tp.unfold_const_app(r_ad, &[vphi, atom_phi]);
        let enc_u = tp.app_eq(enc_c, u_ad);
        let r_cu = tp.ref_thm_concl(deriv_concl_un, cu_c);
        let enc_k15 = tp.forall_elim_many(&logic, r_cu, &[k15, vphi, atom_phi]);
        let enc_eq = tp.trans(enc_u, enc_k15);

        let both = tp.conj(&logic, th_pd, enc_eq);
        let ex_step = tp.exists_intro(&logic, td, ex_pred, d_phi, both);
        let r_phu = tp.ref_thm_concl(prov_holw_unfold, phu_c);
        let u_p = tp.inst_term(r_phu, vec![(0, tb, vphi)]);
        let prov_phi = tp.eq_mp_rev(u_p, ex_step);
        let imp = tp.disch(&logic, hyp, prov_phi);
        let _ = tp.forall_intro(&logic, 0, tb, imp);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // 9. `k0_prov_holw_sound`: `∀phi. C_K0_PROV_HOLW phi ==> C_PROV_HOLW phi`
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

    // 10. `detvm_accepts_zero_is_oof`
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
        let packed = mk_pack_wchk_app(&mut a, vpi, vphi);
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

    // 11. Bootstrap Composition Theorem (`checker_sound_compose`)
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

    // 12. Simulation Transitivity (`checker_simulates_trans`)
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

    // 13. `checker_sound_from_spec`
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

    // 14. `checker_simulates_from_spec`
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

    // 15. `poly34_cert_spec_sound`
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
        nat_list,
        is_rule_rep_def,
        rule_bij,
        bpath_head_def,
        bpath_head_unfold,
        bpath_tail_def,
        bpath_tail_unfold,
        bpath_head_cons,
        bpath_tail_cons,
        deriv_atom_def,
        deriv_atom_unfold,
        deriv_un_def,
        deriv_un_unfold,
        deriv_bin_def,
        deriv_bin_unfold,
        deriv_tag_def,
        deriv_tag_unfold,
        deriv_tag_atom,
        deriv_tag_un,
        deriv_tag_bin,
        deriv_concl_atom,
        deriv_concl_un,
        deriv_concl_bin,
        deriv_atom_inj,
        deriv_un_child,
        deriv_bin_left,
        deriv_bin_right,
        deriv_un_inj,
        deriv_bin_inj,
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
        rule_refl_inj,
        rule_trans_inj,
        rule_mk_comb_inj,
        rule_abs_inj,
        rule_beta_inj,
        rule_assume_inj,
        rule_eq_mp_inj,
        rule_deduct_antisym_inj,
        rule_inst_type_inj,
        rule_inst_term_inj,
        rule_refl_neq_assume,
        rule_refl_neq_trans,
        rule_trans_neq_eq_mp,
        ax_eta_def,
        ax_choice_def,
        ax_infinity_def,
        ax_wasm_refl_def,
        ax_wasm_small_step_def,
        ax_wasm_bridge_def,
        encode_deriv_def,
        encode_deriv_unfold,
        poly34_agrees_def,
        poly34_agrees_unfold,
        is_abs_u32_def,
        is_abs_u32_unfold,
        ast_parse_closed_def,
        ast_parse_closed_unfold,
        ast_parse_def,
        ast_parse_unfold,
        ast_parse_var,
        ast_parse_lit,
        ast_parse_bin,
        poly34_claim_valid_def,
        poly34_claim_valid_unfold,
        prov_holw_closed_def,
        prov_holw_closed_unfold,
        prov_deriv_def,
        prov_deriv_unfold,
        prov_holw_def,
        prov_holw_unfold,
        k0_prov_holw_def,
        k0_prov_holw_unfold,
        is_check_envelope_rep_def,
        check_envelope_bij,
        mk_envelope_def,
        mk_envelope_unfold,
        envelope_claim_def,
        envelope_claim_unfold,
        envelope_cert_def,
        envelope_cert_unfold,
        encode_envelope_def,
        envelope_claim_mk,
        envelope_cert_mk,
        mk_envelope_inj,
        pack_check_input_def,
        pack_check_input_unfold,
        pack_check_input_inj,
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
        poly34_cert_spec_def,
        poly34_cert_spec_unfold,
        prov_holw_ind,
        prov_deriv_not_atom,
        prov_holw_sound_concl,
        prov_poly34_of_valid,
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

/// Builds a closed `.holb` proof (verified by `K_0`) of `K_1.wasm`'s conditional
/// relative soundness against `Prov_HOLW` (`ByteRefines ==> CheckerSound`), with
/// concrete `Accept (1)`, `Reject (0)`, `Fallback (2)`, and `OutOfFuel` witnesses.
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

    let r_rw = tp.ref_thm_concl(h.prov_holw_refl_witness, refl_wit_concl);
    let r_pi = tp.refl(valid_pi);
    let wit_body = tp.conj(&h.logic, r_rw, r_pi);
    let r_spu = tp.ref_thm_concl(h.poly34_cert_spec_unfold, sp_u_concl);
    let spu_inst = tp.inst_term(r_spu, vec![(0, tb, valid_pi), (1, tb, refl_wit)]);
    let th_wit = tp.eq_mp_rev(spu_inst, wit_body);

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
/// `ProofOp::RefThm`) of `K_2.wasm`'s conditional simulation over `K_1.wasm`.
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

    let r_rw = tp.ref_thm_concl(h.prov_holw_refl_witness, refl_wit_concl);
    let r_pi = tp.refl(valid_pi);
    let wit_body = tp.conj(&h.logic, r_rw, r_pi);
    let r_spu = tp.ref_thm_concl(h.poly34_cert_spec_unfold, sp_u_concl);
    let spu_inst = tp.inst_term(r_spu, vec![(0, tb, valid_pi), (1, tb, refl_wit)]);
    let th_wit = tp.eq_mp_rev(spu_inst, wit_body);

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

/// Admits a real HOL-W `C_SWITCH_ROLLOUT_CLAIM` strict continuation-utility dominance theorem
/// (proving `C_SW_EVAL_ROLLOUT ... TRUE` and `C_SW_EVAL_ROLLOUT ... FALSE` inside HOL-W!)
/// for registering `checker_hash` over `parent_hash`.
#[allow(clippy::too_many_arguments)]
pub fn admit_checker_eval_rollout_switch_dominance(
    core: &mut Core,
    checker_hash: Hash,
    parent_hash: Hash,
    remaining_horizon: u64,
    check_overhead_fuel: u64,
    install_apply_cost: u64,
    candidate_jobs_per_sweep: u64,
    candidate_cost_per_sweep: u64,
    current_jobs_per_sweep: u64,
    current_cost_per_sweep: u64,
    job_reward: u64,
) -> Result<(Hash, SwitchRolloutProofSpec), SwitchProofError> {
    let mut seed = Vec::with_capacity(96);
    seed.extend_from_slice(b"wrela.pr39.checker_rollout_switch.v2");
    seed.extend_from_slice(&parent_hash);
    seed.extend_from_slice(&checker_hash);
    let snap_id = sha256(&seed);
    let mut patch_seed = seed.clone();
    patch_seed.extend_from_slice(b":patch");
    let patch_hash = sha256(&patch_seed);
    let mut cert_seed = seed;
    cert_seed.extend_from_slice(b":cert");
    let cert_digest = sha256(&cert_seed);

    let mut spec = SwitchRolloutProofSpec {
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
        install_extra_cost: 0,
        candidate_jobs_per_sweep,
        candidate_cost_per_sweep,
        continue_extra_cost: 0,
        current_jobs_per_sweep,
        current_cost_per_sweep,
        job_reward,
        proven_install_lower_bound: 0,
        proven_continue_upper_bound: 0,
        migration_verified: true,
        is_policy_self_upgrade: false,
    };
    let iv = spec.eval_install_now().and_then(|n| u64::try_from(n).ok()).ok_or_else(|| {
        SwitchProofError::InvalidPremise("invalid install cost or value overflow".to_owned())
    })?;
    let cv = spec.eval_continue_current().and_then(|n| u64::try_from(n).ok()).ok_or_else(|| {
        SwitchProofError::InvalidPremise("invalid continue cost or value overflow".to_owned())
    })?;
    spec.proven_install_lower_bound = iv;
    spec.proven_continue_upper_bound = cv;
    let thm_hash = admit_eval_rollout_switch_gate(core, &spec)?;
    Ok((thm_hash, spec))
}

/// Legacy `C_SWITCH_GATE_CLAIM` helper (retained for diagnostic/negative-control testing).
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
    use holw_core::sha256::to_hex;

    use super::admit_prov_holw;

    #[test]
    fn admit_prov_holw_replays_cleanly_with_injective_rules_and_envelope() {
        let mut core = Core::in_memory();
        let h = admit_prov_holw(&mut core).expect("admit Prov_HOLW");

        let required = [
            ("bpath_head_cons", h.bpath_head_cons),
            ("bpath_tail_cons", h.bpath_tail_cons),
            ("deriv_tag_atom", h.deriv_tag_atom),
            ("deriv_tag_un", h.deriv_tag_un),
            ("deriv_tag_bin", h.deriv_tag_bin),
            ("deriv_concl_atom", h.deriv_concl_atom),
            ("deriv_concl_un", h.deriv_concl_un),
            ("deriv_concl_bin", h.deriv_concl_bin),
            ("deriv_atom_inj", h.deriv_atom_inj),
            ("deriv_un_inj", h.deriv_un_inj),
            ("deriv_bin_inj", h.deriv_bin_inj),
            ("rule_refl_inj", h.rule_refl_inj),
            ("rule_trans_inj", h.rule_trans_inj),
            ("rule_mk_comb_inj", h.rule_mk_comb_inj),
            ("rule_abs_inj", h.rule_abs_inj),
            ("rule_beta_inj", h.rule_beta_inj),
            ("rule_assume_inj", h.rule_assume_inj),
            ("rule_eq_mp_inj", h.rule_eq_mp_inj),
            ("rule_deduct_antisym_inj", h.rule_deduct_antisym_inj),
            ("rule_inst_type_inj", h.rule_inst_type_inj),
            ("rule_inst_term_inj", h.rule_inst_term_inj),
            ("rule_refl_neq_assume", h.rule_refl_neq_assume),
            ("rule_refl_neq_trans", h.rule_refl_neq_trans),
            ("rule_trans_neq_eq_mp", h.rule_trans_neq_eq_mp),
            ("ast_parse_var", h.ast_parse_var),
            ("ast_parse_lit", h.ast_parse_lit),
            ("ast_parse_bin", h.ast_parse_bin),
            ("prov_holw_ind", h.prov_holw_ind),
            ("prov_deriv_not_atom", h.prov_deriv_not_atom),
            ("prov_holw_sound_concl", h.prov_holw_sound_concl),
            ("prov_poly34_of_valid", h.prov_poly34_of_valid),
            ("prov_holw_refl", h.prov_holw_refl),
            ("prov_holw_refl_witness", h.prov_holw_refl_witness),
            ("prov_holw_trans", h.prov_holw_trans),
            ("prov_holw_mk_comb", h.prov_holw_mk_comb),
            ("prov_holw_abs", h.prov_holw_abs),
            ("prov_holw_beta", h.prov_holw_beta),
            ("prov_holw_assume", h.prov_holw_assume),
            ("prov_holw_eq_mp", h.prov_holw_eq_mp),
            ("prov_holw_deduct_antisym", h.prov_holw_deduct_antisym),
            ("prov_holw_inst_type", h.prov_holw_inst_type),
            ("prov_holw_inst_term", h.prov_holw_inst_term),
            ("prov_holw_foundational_axioms", h.prov_holw_foundational_axioms),
            ("envelope_claim_mk", h.envelope_claim_mk),
            ("envelope_cert_mk", h.envelope_cert_mk),
            ("mk_envelope_inj", h.mk_envelope_inj),
            ("pack_check_input_inj", h.pack_check_input_inj),
            ("k0_prov_holw_sound", h.k0_prov_holw_sound),
            ("detvm_accepts_zero_is_oof", h.detvm_accepts_zero_is_oof),
            ("checker_sound_compose", h.checker_sound_compose),
            ("checker_simulates_trans", h.checker_simulates_trans),
            ("checker_sound_from_spec", h.checker_sound_from_spec),
            ("checker_simulates_from_spec", h.checker_simulates_from_spec),
            ("poly34_cert_spec_sound", h.poly34_cert_spec_sound),
        ];
        for (name, thm_h) in required {
            assert!(
                core.kernel().get_thm(&thm_h).is_some(),
                "missing admitted theorem {name}"
            );
            println!("PROV_HOLW_THM {name}={}", to_hex(&thm_h));
        }

        // Prov_HOLW itself uses ZERO Wasm axioms (100% conservative!)
        let prov_e = core.by_thm(&h.prov_holw_def).expect("prov_holw_def");
        assert!(!AxiomSet(prov_e.used_axioms).contains(AxiomSet::WASM_BYTECODE_BRIDGE));
        let sound_e = core.by_thm(&h.prov_holw_sound_concl).expect("prov_holw_sound_concl");
        assert!(!AxiomSet(sound_e.used_axioms).contains(AxiomSet::WASM_BYTECODE_BRIDGE));
        let poly_e = core.by_thm(&h.prov_poly34_of_valid).expect("prov_poly34_of_valid");
        assert!(!AxiomSet(poly_e.used_axioms).contains(AxiomSet::WASM_BYTECODE_BRIDGE));

        // Unconditional pack_check_input_inj uses WASM_BYTECODE_BRIDGE!
        let pack_e = core.by_thm(&h.pack_check_input_inj).expect("pack_check_input_inj");
        assert!(AxiomSet(pack_e.used_axioms).contains(AxiomSet::WASM_BYTECODE_BRIDGE));

        let h2 = admit_prov_holw(&mut core).expect("idempotent re-admit Prov_HOLW");
        assert_eq!(h, h2);

        for e in core.entries() {
            assert_eq!(e.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS, 0);
            assert_eq!(e.checker_id, 0);
        }
        let oof_e = core.by_thm(&h.detvm_accepts_zero_is_oof).expect("oof entry");
        assert!(AxiomSet(oof_e.used_axioms).contains(AxiomSet::WASM_SMALL_STEP));
    }
}
