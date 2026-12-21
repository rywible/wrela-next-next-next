//! Pure `0x07` DetWasm semantic laws proving all former `WASM_SMALL_STEP` and
//! `WASM_BYTECODE_BRIDGE` axiom laws conservatively from foundational `0x07`
//! HOL-W axioms (`archive/theories/src/detwasm_laws.rs`, ID block `0x3018_xxxx`).
//!
//! Every type is constructed via witnessed `DefType`, every operation via
//! conservative `DefConst`, and every theorem replays with `used_axioms <= 0x07`,
//! empty hypotheses, zero `0x38` Wasm axioms, and zero panicking constructs.

use holw_core::core::Core;
use holw_core::hol::{ConstSig, HolArena, TermId, TypeId};
use holw_core::sha256::Hash;
use holw_sdk::{mk_c_and, mk_c_imp, mk_c_true, C_AND};

use crate::abstract_vm::{
    admit_abstract_vm_theory_with_pc, mk_vm_run_halted, mk_vm_step_halted, mk_vm_step_n,
    register_abstract_vm_sigs, AbstractVmHashes, C_VM_STEP_HALTED,
};
use crate::bv::{
    admit_bv_theory_with_pc, mk_bv32_zero, mk_bv8_zero, mk_nat_pow2, ty_bv32, ty_bv64, ty_bv8,
    BvTheoryHashes, BvWidthHashes, C_ABS_BV32, C_ABS_BV64, C_BOOL_XOR, C_BV32_ADD, C_BV32_AND,
    C_BV32_MOD, C_BV32_MUL, C_BV32_OF_NAT, C_BV32_ONE, C_BV32_OR, C_BV32_SUB, C_BV32_XOR,
    C_BV32_ZERO, C_BV64_ADD, C_BV64_AND, C_BV64_MOD, C_BV64_MUL, C_BV64_OF_NAT, C_BV64_ONE,
    C_BV64_OR, C_BV64_SUB, C_BV64_XOR, C_BV64_ZERO, C_NAT_BITWISE, C_NAT_BIT_AT, C_REP_BV32,
    C_REP_BV64, TY_BV32, TY_BV64,
};
use crate::godel_switch::{
    mk_nat_add, mk_nat_bit0, mk_nat_div, mk_nat_le, mk_nat_lt, mk_nat_mod, mk_nat_mul,
    mk_nat_numeral, mk_nat_rec, mk_none, mk_opt_case, mk_some, ty_option, C_NAT_ADD, C_NAT_LE,
    C_NAT_LT, C_NAT_MOD, C_NAT_MUL,
};
use crate::linmem::{
    admit_linmem_theory_with_bv, mk_mem_grow_bounded, mk_mem_len, mk_mem_load_u32_le,
    mk_mem_load_u64_le, mk_mem_load_u8, mk_mem_max_pages, mk_mem_store_u32_le, mk_mem_store_u64_le,
    mk_mem_store_u8, mk_page_size, register_linmem_sigs, ty_linmem, LinMemHashes,
};
use crate::logic::{
    dest_app, mk_app2, mk_app3, mk_app_many, mk_c_cond, mk_c_exists, mk_c_false, mk_c_forall,
    mk_c_not, mk_c_or, mk_fst, mk_lam, mk_lam_many, mk_pair, mk_snd, ty_pair, Step, TheoryArena,
    C_COND, C_OR,
};
use crate::nat_list::{
    mk_cons, mk_list_fold, mk_nat_suc, mk_nat_zero, mk_nil, ty_list, ty_nat, C_CONS, C_NAT_SUC,
};
use crate::proof_combinators::{
    admit_def_const_safe, admit_enum_def_type, admit_factored_thm, admit_proof_combinators,
    admit_record_def_type, admit_unfold_safe, mk_inl, mk_inr, mk_sum_case, ty_fun_many, ty_sum,
    ty_tuple, CombError, CombProof, EnumDefTypeHashes, ProofCombinatorHashes, RecordDefTypeHashes,
};

// ============================================================================
// Dedicated Constant & Type ID Block (`0x3018_0000..=0x3018_FFFF`)
// ============================================================================

pub const _DETWASM_LAWS_ID_RANGE: (u32, u32) = (0x3018_0000, 0x3018_FFFF);

// Bitvector additive inverse
pub const C_BV32_NEG: u32 = 0x3018_0001;
pub const C_BV64_NEG: u32 = 0x3018_0002;

// WasmValType enum (WtI32 | WtI64)
pub const TY_WASM_VALTYPE: u32 = 0x3018_0010;
pub const C_IS_WASM_VALTYPE_REP: u32 = 0x3018_0011;
pub const C_ABS_WASM_VALTYPE: u32 = 0x3018_0012;
pub const C_REP_WASM_VALTYPE: u32 = 0x3018_0013;
pub const C_WT_I32: u32 = 0x3018_0014;
pub const C_WT_I64: u32 = 0x3018_0015;

// WasmVal (= Sum Bv32 Bv64) constructors and type classifier
pub const C_WVAL_I32: u32 = 0x3018_0021;
pub const C_WVAL_I64: u32 = 0x3018_0022;
pub const C_WVAL_TYPE: u32 = 0x3018_0023;

// WasmOutcome (= Sum Bv32 (Option Nat)) constructors, predicate, and sequencer
pub const C_WOUT_OK: u32 = 0x3018_0031;
pub const C_WOUT_TRAP: u32 = 0x3018_0032;
pub const C_WOUT_OOF: u32 = 0x3018_0033;
pub const C_WOUT_IS_OK: u32 = 0x3018_0034;
pub const C_WOUT_SEQ: u32 = 0x3018_0035;

// DwState record: (pc: Nat, stack: List WasmVal, mem: LinMem, halted: Option WasmOutcome, fuel: Nat)
pub const TY_DW_STATE: u32 = 0x3018_0040;
pub const C_ABS_DW_STATE: u32 = 0x3018_0041;
pub const C_REP_DW_STATE: u32 = 0x3018_0042;
pub const C_MK_DW_STATE: u32 = 0x3018_0043;
pub const C_DW_PC: u32 = 0x3018_0044;
pub const C_DW_STACK: u32 = 0x3018_0045;
pub const C_DW_MEM: u32 = 0x3018_0046;
pub const C_DW_HALTED: u32 = 0x3018_0047;
pub const C_DW_FUEL: u32 = 0x3018_0048;

// DetWasm stepping / evaluation / fuel order
pub const C_DW_IS_HALTED: u32 = 0x3018_0050;
pub const C_DW_RUN: u32 = 0x3018_0051;
pub const C_DW_RESULT: u32 = 0x3018_0052;
pub const C_DW_EVAL: u32 = 0x3018_0053;
pub const C_DW_FUEL_LT: u32 = 0x3018_0054;

// DetWasm lifted linear-memory operations
pub const C_DW_LOAD_U8: u32 = 0x3018_0060;
pub const C_DW_STORE_U8: u32 = 0x3018_0061;
pub const C_DW_LOAD_U32: u32 = 0x3018_0062;
pub const C_DW_STORE_U32: u32 = 0x3018_0063;
pub const C_DW_LOAD_U64: u32 = 0x3018_0064;
pub const C_DW_STORE_U64: u32 = 0x3018_0065;
pub const C_DW_GROW: u32 = 0x3018_0066;

// Typed operand stack & typed stack instructions
pub const C_STACK_TYPES: u32 = 0x3018_0070;
pub const C_STACK_HAS_TYPE: u32 = 0x3018_0071;
pub const C_OP_PRESERVES_TYPE: u32 = 0x3018_0072;
pub const C_STK_PUSH_I32: u32 = 0x3018_0073;
pub const C_STK_PUSH_I64: u32 = 0x3018_0074;
pub const C_STK_BINOP_I32: u32 = 0x3018_0075;
pub const C_STK_BINOP_I64: u32 = 0x3018_0076;
pub const C_STK_DROP: u32 = 0x3018_0077;
pub const C_STK_UNCONS: u32 = 0x3018_0078;

// ============================================================================
// Admitted Hash Catalogs
// ============================================================================

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BvAluRingHashes {
    pub neg_def: Hash,
    pub neg_unfold: Hash,

    // AluIdentity laws
    pub add_zero_r: Hash,
    pub add_zero_l: Hash,
    pub sub_zero_r: Hash,
    pub sub_self: Hash,
    pub mul_one_r: Hash,
    pub mul_one_l: Hash,
    pub mul_zero_r: Hash,
    pub mul_zero_l: Hash,
    pub xor_self: Hash,
    pub xor_zero_r: Hash,
    pub and_self: Hash,
    pub and_zero_r: Hash,
    pub or_zero_r: Hash,
    pub or_self: Hash,
    pub alu_identity_bundle: Hash,

    // Commutative ring laws (U32RingArith / U64RingArith)
    pub add_comm: Hash,
    pub add_assoc: Hash,
    pub add_neg_r: Hash,
    pub add_neg_l: Hash,
    pub sub_eq_add_neg: Hash,
    pub sub_add_cancel: Hash,
    pub add_sub_cancel: Hash,
    pub mul_comm: Hash,
    pub mul_assoc: Hash,
    pub mul_distrib_l: Hash,
    pub mul_distrib_r: Hash,
    pub ring_arith_bundle: Hash,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DetWasmLawsHashes {
    pub pc: ProofCombinatorHashes,
    pub bv: BvTheoryHashes,
    pub linmem: LinMemHashes,
    pub abstract_vm: AbstractVmHashes,

    // Shared Nat bitwise reconstruction lemmas
    pub nat_bitwise_zero: Hash,
    pub nat_bitwise_suc: Hash,
    pub nat_bitwise_all_false: Hash,
    pub nat_bit_at_zero: Hash,
    pub nat_mod_pow2_suc: Hash,
    pub nat_bitwise_proj_l: Hash,

    // 1. AluIdentity & 2. U32RingArith (proved for both Bv32 and Bv64)
    pub bv32_laws: BvAluRingHashes,
    pub bv64_laws: BvAluRingHashes,

    // Core DetWasm semantic types & definitions
    pub valtype_enum: EnumDefTypeHashes,
    pub wval_i32_def: Hash,
    pub wval_i32_unfold: Hash,
    pub wval_i64_def: Hash,
    pub wval_i64_unfold: Hash,
    pub wval_type_def: Hash,
    pub wval_type_unfold: Hash,
    pub wval_type_i32: Hash,
    pub wval_type_i64: Hash,
    pub wval_i32_inj: Hash,
    pub wval_i64_inj: Hash,
    pub wval_i32_neq_i64: Hash,

    pub wout_ok_def: Hash,
    pub wout_ok_unfold: Hash,
    pub wout_trap_def: Hash,
    pub wout_trap_unfold: Hash,
    pub wout_oof_def: Hash,
    pub wout_is_ok_def: Hash,
    pub wout_is_ok_unfold: Hash,
    pub wout_seq_def: Hash,
    pub wout_seq_unfold: Hash,

    // 4. OkIsOk & outcome laws
    pub wout_ok_is_ok: Hash,
    pub wout_ok_neq_oof: Hash,
    pub wout_ok_neq_trap: Hash,
    pub wout_ok_inj: Hash,
    pub wout_oof_not_ok: Hash,
    pub wout_trap_not_ok: Hash,
    pub wout_is_ok_exists: Hash,
    pub wout_seq_ok: Hash,
    pub wout_ok_compose_is_ok: Hash,
    pub wout_seq_det: Hash,

    // DwState record & stepping definitions
    pub dw_state_rec: RecordDefTypeHashes,
    pub dw_is_halted_def: Hash,
    pub dw_is_halted_unfold: Hash,
    pub dw_run_def: Hash,
    pub dw_run_unfold: Hash,
    pub dw_result_def: Hash,
    pub dw_result_unfold: Hash,
    pub dw_eval_def: Hash,
    pub dw_eval_unfold: Hash,
    pub dw_fuel_lt_def: Hash,
    pub dw_fuel_lt_unfold: Hash,

    // 3. FuelMonotonicity laws
    pub dw_run_zero: Hash,
    pub dw_run_compose: Hash,
    pub dw_run_halted_stable: Hash,
    pub dw_run_fuel_mono: Hash,
    pub dw_result_neq_oof_imp_halted: Hash,
    pub dw_eval_fuel_mono: Hash,
    pub dw_eval_oof_zero: Hash,
    pub dw_run_ok_mono: Hash,

    // 5. VmFuelInd & induction laws
    pub dw_fuel_trans: Hash,
    pub dw_fuel_ind: Hash,
    pub dw_run_inv: Hash,

    // 6. Determinism laws
    pub dw_decode_det: Hash,
    pub dw_run_det: Hash,
    pub dw_eval_det: Hash,
    pub dw_eval_unique_outcome: Hash,

    // 7. Memory isolation & bounded growth safety (lifted to DwState)
    pub dw_load_u8_def: Hash,
    pub dw_load_u8_unfold: Hash,
    pub dw_store_u8_def: Hash,
    pub dw_store_u8_unfold: Hash,
    pub dw_load_u32_def: Hash,
    pub dw_load_u32_unfold: Hash,
    pub dw_store_u32_def: Hash,
    pub dw_store_u32_unfold: Hash,
    pub dw_load_u64_def: Hash,
    pub dw_load_u64_unfold: Hash,
    pub dw_store_u64_def: Hash,
    pub dw_store_u64_unfold: Hash,
    pub dw_grow_def: Hash,
    pub dw_grow_unfold: Hash,
    pub dw_mem_load_store_u8_same: Hash,
    pub dw_mem_load_store_u8_diff: Hash,
    pub dw_mem_load_store_u32_same: Hash,
    pub dw_mem_load_store_u32_disjoint: Hash,
    pub dw_mem_load_store_u64_same: Hash,
    pub dw_mem_load_store_u64_disjoint: Hash,
    pub dw_mem_store_u32_preserves_frame: Hash,
    pub dw_mem_grow_preserves_u32_in_bounds: Hash,
    pub dw_mem_grow_zero_init: Hash,
    pub dw_mem_grow_len_bounded: Hash,
    pub dw_mem_grow_preserves_max_pages: Hash,

    // 8. Type soundness (well-typed operand stacks preserved across instructions & stepping)
    pub stack_types_def: Hash,
    pub stack_types_unfold: Hash,
    pub stack_has_type_def: Hash,
    pub stack_has_type_unfold: Hash,
    pub op_preserves_type_def: Hash,
    pub op_preserves_type_unfold: Hash,
    pub stk_uncons_def: Hash,
    pub stk_uncons_unfold: Hash,
    pub stk_push_i32_def: Hash,
    pub stk_push_i32_unfold: Hash,
    pub stk_push_i64_def: Hash,
    pub stk_push_i64_unfold: Hash,
    pub stk_binop_i32_def: Hash,
    pub stk_binop_i32_unfold: Hash,
    pub stk_binop_i64_def: Hash,
    pub stk_binop_i64_unfold: Hash,
    pub stk_drop_def: Hash,
    pub stk_drop_unfold: Hash,
    pub stack_types_nil: Hash,
    pub stack_types_cons: Hash,
    pub stk_list_cases: Hash,
    pub stk_uncons_nil: Hash,
    pub stk_uncons_cons: Hash,
    pub type_sound_push_i32: Hash,
    pub type_sound_push_i64: Hash,
    pub type_sound_drop: Hash,
    pub type_sound_binop_i32: Hash,
    pub type_sound_binop_i64: Hash,
    pub type_sound_seq: Hash,
    pub dw_step_n_type_sound: Hash,
}

impl DetWasmLawsHashes {
    /// Returns every distinct `0x07` theorem hash admitted by `detwasm_laws.rs`.
    pub fn detwasm_law_theorem_hashes(&self) -> Vec<Hash> {
        let mut out = Vec::new();
        let mut push = |h: Hash| {
            if !out.contains(&h) {
                out.push(h);
            }
        };
        let push_bv_laws = |push: &mut dyn FnMut(Hash), b: &BvAluRingHashes| {
            for h in [
                b.neg_def,
                b.neg_unfold,
                b.add_zero_r,
                b.add_zero_l,
                b.sub_zero_r,
                b.sub_self,
                b.mul_one_r,
                b.mul_one_l,
                b.mul_zero_r,
                b.mul_zero_l,
                b.xor_self,
                b.xor_zero_r,
                b.and_self,
                b.and_zero_r,
                b.or_zero_r,
                b.or_self,
                b.alu_identity_bundle,
                b.add_comm,
                b.add_assoc,
                b.add_neg_r,
                b.add_neg_l,
                b.sub_eq_add_neg,
                b.sub_add_cancel,
                b.add_sub_cancel,
                b.mul_comm,
                b.mul_assoc,
                b.mul_distrib_l,
                b.mul_distrib_r,
                b.ring_arith_bundle,
            ] {
                push(h);
            }
        };

        for h in [
            self.nat_bitwise_zero,
            self.nat_bitwise_suc,
            self.nat_bitwise_all_false,
            self.nat_bit_at_zero,
            self.nat_mod_pow2_suc,
            self.nat_bitwise_proj_l,
        ] {
            push(h);
        }
        push_bv_laws(&mut push, &self.bv32_laws);
        push_bv_laws(&mut push, &self.bv64_laws);

        // ValType enum
        push(self.valtype_enum.is_rep_def);
        push(self.valtype_enum.is_rep_unfold);
        push(self.valtype_enum.bij.abs_rep_fn);
        push(self.valtype_enum.bij.rep_abs_fn);
        push(self.valtype_enum.bij.abs_rep);
        push(self.valtype_enum.bij.rep_abs);
        push(self.valtype_enum.bij.rep_prop);
        push(self.valtype_enum.bij.rep_inj);
        for &h in &self.valtype_enum.ctor_defs {
            push(h);
        }
        for &h in &self.valtype_enum.rep_ctors {
            push(h);
        }
        for &(_, _, h) in &self.valtype_enum.pairwise_neq {
            push(h);
        }
        push(self.valtype_enum.exhaustiveness);

        // DwState record
        push(self.dw_state_rec.bij.abs_rep_fn);
        push(self.dw_state_rec.bij.rep_abs_fn);
        push(self.dw_state_rec.bij.abs_rep);
        push(self.dw_state_rec.bij.rep_abs);
        push(self.dw_state_rec.bij.rep_prop);
        push(self.dw_state_rec.bij.rep_inj);
        push(self.dw_state_rec.mk_def);
        push(self.dw_state_rec.mk_unfold);
        for &h in &self.dw_state_rec.proj_defs {
            push(h);
        }
        for &h in &self.dw_state_rec.proj_unfolds {
            push(h);
        }
        for &h in &self.dw_state_rec.proj_mk {
            push(h);
        }
        push(self.dw_state_rec.surj);
        push(self.dw_state_rec.inj);

        for h in [
            self.wval_i32_def,
            self.wval_i32_unfold,
            self.wval_i64_def,
            self.wval_i64_unfold,
            self.wval_type_def,
            self.wval_type_unfold,
            self.wval_type_i32,
            self.wval_type_i64,
            self.wval_i32_inj,
            self.wval_i64_inj,
            self.wval_i32_neq_i64,
            self.wout_ok_def,
            self.wout_ok_unfold,
            self.wout_trap_def,
            self.wout_trap_unfold,
            self.wout_oof_def,
            self.wout_is_ok_def,
            self.wout_is_ok_unfold,
            self.wout_seq_def,
            self.wout_seq_unfold,
            self.wout_ok_is_ok,
            self.wout_ok_neq_oof,
            self.wout_ok_neq_trap,
            self.wout_ok_inj,
            self.wout_oof_not_ok,
            self.wout_trap_not_ok,
            self.wout_is_ok_exists,
            self.wout_seq_ok,
            self.wout_ok_compose_is_ok,
            self.wout_seq_det,
            self.dw_is_halted_def,
            self.dw_is_halted_unfold,
            self.dw_run_def,
            self.dw_run_unfold,
            self.dw_result_def,
            self.dw_result_unfold,
            self.dw_eval_def,
            self.dw_eval_unfold,
            self.dw_fuel_lt_def,
            self.dw_fuel_lt_unfold,
            self.dw_run_zero,
            self.dw_run_compose,
            self.dw_run_halted_stable,
            self.dw_run_fuel_mono,
            self.dw_result_neq_oof_imp_halted,
            self.dw_eval_fuel_mono,
            self.dw_eval_oof_zero,
            self.dw_run_ok_mono,
            self.dw_fuel_trans,
            self.dw_fuel_ind,
            self.dw_run_inv,
            self.dw_decode_det,
            self.dw_run_det,
            self.dw_eval_det,
            self.dw_eval_unique_outcome,
            self.dw_load_u8_def,
            self.dw_load_u8_unfold,
            self.dw_store_u8_def,
            self.dw_store_u8_unfold,
            self.dw_load_u32_def,
            self.dw_load_u32_unfold,
            self.dw_store_u32_def,
            self.dw_store_u32_unfold,
            self.dw_load_u64_def,
            self.dw_load_u64_unfold,
            self.dw_store_u64_def,
            self.dw_store_u64_unfold,
            self.dw_grow_def,
            self.dw_grow_unfold,
            self.dw_mem_load_store_u8_same,
            self.dw_mem_load_store_u8_diff,
            self.dw_mem_load_store_u32_same,
            self.dw_mem_load_store_u32_disjoint,
            self.dw_mem_load_store_u64_same,
            self.dw_mem_load_store_u64_disjoint,
            self.dw_mem_store_u32_preserves_frame,
            self.dw_mem_grow_preserves_u32_in_bounds,
            self.dw_mem_grow_zero_init,
            self.dw_mem_grow_len_bounded,
            self.dw_mem_grow_preserves_max_pages,
            self.stack_types_def,
            self.stack_types_unfold,
            self.stack_has_type_def,
            self.stack_has_type_unfold,
            self.op_preserves_type_def,
            self.op_preserves_type_unfold,
            self.stk_uncons_def,
            self.stk_uncons_unfold,
            self.stk_push_i32_def,
            self.stk_push_i32_unfold,
            self.stk_push_i64_def,
            self.stk_push_i64_unfold,
            self.stk_binop_i32_def,
            self.stk_binop_i32_unfold,
            self.stk_binop_i64_def,
            self.stk_binop_i64_unfold,
            self.stk_drop_def,
            self.stk_drop_unfold,
            self.stack_types_nil,
            self.stack_types_cons,
            self.stk_list_cases,
            self.stk_uncons_nil,
            self.stk_uncons_cons,
            self.type_sound_push_i32,
            self.type_sound_push_i64,
            self.type_sound_drop,
            self.type_sound_binop_i32,
            self.type_sound_binop_i64,
            self.type_sound_seq,
            self.dw_step_n_type_sound,
        ] {
            push(h);
        }

        out
    }
}

// ============================================================================
// Type & Term Constructors + Signature Registration
// ============================================================================

pub fn ty_wasm_valtype(a: &mut HolArena) -> TypeId {
    a.ty_app(TY_WASM_VALTYPE, Vec::new())
}

pub fn ty_wasm_val(a: &mut HolArena) -> TypeId {
    let t32 = ty_bv32(a);
    let t64 = ty_bv64(a);
    ty_sum(a, t32, t64)
}

pub fn ty_wasm_outcome(a: &mut HolArena) -> TypeId {
    let t32 = ty_bv32(a);
    let nat = ty_nat(a);
    let onat = ty_option(a, nat);
    ty_sum(a, t32, onat)
}

pub fn ty_dw_state(a: &mut HolArena) -> TypeId {
    a.ty_app(TY_DW_STATE, Vec::new())
}

pub fn mk_bv32_neg(a: &mut HolArena, x: TermId) -> TermId {
    let c = a.mk_const0(C_BV32_NEG);
    a.mk_app(c, x)
}

pub fn mk_bv64_neg(a: &mut HolArena, x: TermId) -> TermId {
    let c = a.mk_const0(C_BV64_NEG);
    a.mk_app(c, x)
}

pub fn register_detwasm_laws_sigs(a: &mut TheoryArena) {
    register_linmem_sigs(a);
    register_abstract_vm_sigs(a);

    let b = a.ty_bool();
    let nat = ty_nat(a);
    let t32 = ty_bv32(a);
    let t64 = ty_bv64(a);
    let lm = ty_linmem(a);
    let tv0 = a.ty_var(0);
    let tv1 = a.ty_var(1);

    let neg32_ty = a.ty_fun(t32, t32);
    let neg64_ty = a.ty_fun(t64, t64);
    a.consts
        .entry(C_BV32_NEG)
        .or_insert(ConstSig { ty_arity: 0, ty: neg32_ty });
    a.consts
        .entry(C_BV64_NEG)
        .or_insert(ConstSig { ty_arity: 0, ty: neg64_ty });

    a.type_arities.entry(TY_WASM_VALTYPE).or_insert(0);
    let vt = ty_wasm_valtype(a);
    let is_vt_ty = a.ty_fun(nat, b);
    let abs_vt_ty = a.ty_fun(nat, vt);
    let rep_vt_ty = a.ty_fun(vt, nat);
    a.consts
        .entry(C_IS_WASM_VALTYPE_REP)
        .or_insert(ConstSig { ty_arity: 0, ty: is_vt_ty });
    a.consts
        .entry(C_ABS_WASM_VALTYPE)
        .or_insert(ConstSig { ty_arity: 0, ty: abs_vt_ty });
    a.consts
        .entry(C_REP_WASM_VALTYPE)
        .or_insert(ConstSig { ty_arity: 0, ty: rep_vt_ty });
    a.consts
        .entry(C_WT_I32)
        .or_insert(ConstSig { ty_arity: 0, ty: vt });
    a.consts
        .entry(C_WT_I64)
        .or_insert(ConstSig { ty_arity: 0, ty: vt });

    let wval = ty_wasm_val(a);
    let wval_i32_ty = a.ty_fun(t32, wval);
    let wval_i64_ty = a.ty_fun(t64, wval);
    let wval_type_ty = a.ty_fun(wval, vt);
    a.consts
        .entry(C_WVAL_I32)
        .or_insert(ConstSig { ty_arity: 0, ty: wval_i32_ty });
    a.consts
        .entry(C_WVAL_I64)
        .or_insert(ConstSig { ty_arity: 0, ty: wval_i64_ty });
    a.consts
        .entry(C_WVAL_TYPE)
        .or_insert(ConstSig { ty_arity: 0, ty: wval_type_ty });

    let wout = ty_wasm_outcome(a);
    let wout_ok_ty = a.ty_fun(t32, wout);
    let wout_trap_ty = a.ty_fun(nat, wout);
    let wout_is_ok_ty = a.ty_fun(wout, b);
    let k_ty = a.ty_fun(t32, wout);
    let wout_seq_ty = ty_fun_many(a, &[wout, k_ty], wout);
    a.consts
        .entry(C_WOUT_OK)
        .or_insert(ConstSig { ty_arity: 0, ty: wout_ok_ty });
    a.consts
        .entry(C_WOUT_TRAP)
        .or_insert(ConstSig { ty_arity: 0, ty: wout_trap_ty });
    a.consts
        .entry(C_WOUT_OOF)
        .or_insert(ConstSig { ty_arity: 0, ty: wout });
    a.consts
        .entry(C_WOUT_IS_OK)
        .or_insert(ConstSig { ty_arity: 0, ty: wout_is_ok_ty });
    a.consts
        .entry(C_WOUT_SEQ)
        .or_insert(ConstSig { ty_arity: 0, ty: wout_seq_ty });

    a.type_arities.entry(TY_DW_STATE).or_insert(0);
    let st = ty_dw_state(a);
    let stk_ty = ty_list(a, wval);
    let opt_out = ty_option(a, wout);
    if let Ok(rep_ty) = ty_tuple(a, &[nat, stk_ty, lm, opt_out, nat]) {
        let abs_st_ty = a.ty_fun(rep_ty, st);
        let rep_st_ty = a.ty_fun(st, rep_ty);
        a.consts
            .entry(C_ABS_DW_STATE)
            .or_insert(ConstSig { ty_arity: 0, ty: abs_st_ty });
        a.consts
            .entry(C_REP_DW_STATE)
            .or_insert(ConstSig { ty_arity: 0, ty: rep_st_ty });
    }
    let mk_st_ty = ty_fun_many(a, &[nat, stk_ty, lm, opt_out, nat], st);
    let pc_ty = a.ty_fun(st, nat);
    let stack_proj_ty = a.ty_fun(st, stk_ty);
    let mem_proj_ty = a.ty_fun(st, lm);
    let halted_proj_ty = a.ty_fun(st, opt_out);
    let fuel_proj_ty = a.ty_fun(st, nat);
    a.consts
        .entry(C_MK_DW_STATE)
        .or_insert(ConstSig { ty_arity: 0, ty: mk_st_ty });
    a.consts
        .entry(C_DW_PC)
        .or_insert(ConstSig { ty_arity: 0, ty: pc_ty });
    a.consts
        .entry(C_DW_STACK)
        .or_insert(ConstSig { ty_arity: 0, ty: stack_proj_ty });
    a.consts
        .entry(C_DW_MEM)
        .or_insert(ConstSig { ty_arity: 0, ty: mem_proj_ty });
    a.consts
        .entry(C_DW_HALTED)
        .or_insert(ConstSig { ty_arity: 0, ty: halted_proj_ty });
    a.consts
        .entry(C_DW_FUEL)
        .or_insert(ConstSig { ty_arity: 0, ty: fuel_proj_ty });

    let st_to_st = a.ty_fun(st, st);
    let dw_is_halted_ty = a.ty_fun(st, b);
    let dw_run_ty = ty_fun_many(a, &[st_to_st, st, nat], st);
    let dw_res_ty = a.ty_fun(st, wout);
    let init_ty = ty_fun_many(a, &[tv0, tv1], st);
    let prog_step_ty = a.ty_fun(tv0, st_to_st);
    let dw_eval_ty = ty_fun_many(a, &[tv0, init_ty, prog_step_ty, tv1, nat], wout);
    let dw_fuel_lt_ty = ty_fun_many(a, &[st, st], b);
    a.consts
        .entry(C_DW_IS_HALTED)
        .or_insert(ConstSig { ty_arity: 0, ty: dw_is_halted_ty });
    a.consts
        .entry(C_DW_RUN)
        .or_insert(ConstSig { ty_arity: 0, ty: dw_run_ty });
    a.consts
        .entry(C_DW_RESULT)
        .or_insert(ConstSig { ty_arity: 0, ty: dw_res_ty });
    a.consts
        .entry(C_DW_EVAL)
        .or_insert(ConstSig { ty_arity: 2, ty: dw_eval_ty });
    a.consts
        .entry(C_DW_FUEL_LT)
        .or_insert(ConstSig { ty_arity: 0, ty: dw_fuel_lt_ty });

    let t8 = crate::bv::ty_bv8(a);
    let load8_ty = ty_fun_many(a, &[st, nat], t8);
    let store8_ty = ty_fun_many(a, &[st, nat, t8], st);
    let load32_ty = ty_fun_many(a, &[st, nat], t32);
    let store32_ty = ty_fun_many(a, &[st, nat, t32], st);
    let load64_ty = ty_fun_many(a, &[st, nat], t64);
    let store64_ty = ty_fun_many(a, &[st, nat, t64], st);
    let grow_ty = ty_fun_many(a, &[st, nat], st);
    a.consts
        .entry(C_DW_LOAD_U8)
        .or_insert(ConstSig { ty_arity: 0, ty: load8_ty });
    a.consts
        .entry(C_DW_STORE_U8)
        .or_insert(ConstSig { ty_arity: 0, ty: store8_ty });
    a.consts
        .entry(C_DW_LOAD_U32)
        .or_insert(ConstSig { ty_arity: 0, ty: load32_ty });
    a.consts
        .entry(C_DW_STORE_U32)
        .or_insert(ConstSig { ty_arity: 0, ty: store32_ty });
    a.consts
        .entry(C_DW_LOAD_U64)
        .or_insert(ConstSig { ty_arity: 0, ty: load64_ty });
    a.consts
        .entry(C_DW_STORE_U64)
        .or_insert(ConstSig { ty_arity: 0, ty: store64_ty });
    a.consts
        .entry(C_DW_GROW)
        .or_insert(ConstSig { ty_arity: 0, ty: grow_ty });

    let vt_list = ty_list(a, vt);
    let stk_to_stk = a.ty_fun(stk_ty, stk_ty);
    let stk_types_ty = a.ty_fun(stk_ty, vt_list);
    let stk_has_ty = ty_fun_many(a, &[stk_ty, vt_list], b);
    let op_pres_ty = ty_fun_many(a, &[stk_to_stk, vt_list, vt_list], b);
    let push32_ty = ty_fun_many(a, &[t32, stk_ty], stk_ty);
    let push64_ty = ty_fun_many(a, &[t64, stk_ty], stk_ty);
    let bin32_fn = ty_fun_many(a, &[t32, t32], t32);
    let bin64_fn = ty_fun_many(a, &[t64, t64], t64);
    let binop32_ty = ty_fun_many(a, &[bin32_fn, stk_ty], stk_ty);
    let binop64_ty = ty_fun_many(a, &[bin64_fn, stk_ty], stk_ty);
    a.consts
        .entry(C_STACK_TYPES)
        .or_insert(ConstSig { ty_arity: 0, ty: stk_types_ty });
    a.consts
        .entry(C_STACK_HAS_TYPE)
        .or_insert(ConstSig { ty_arity: 0, ty: stk_has_ty });
    a.consts
        .entry(C_OP_PRESERVES_TYPE)
        .or_insert(ConstSig { ty_arity: 0, ty: op_pres_ty });
    a.consts
        .entry(C_STK_PUSH_I32)
        .or_insert(ConstSig { ty_arity: 0, ty: push32_ty });
    a.consts
        .entry(C_STK_PUSH_I64)
        .or_insert(ConstSig { ty_arity: 0, ty: push64_ty });
    a.consts
        .entry(C_STK_BINOP_I32)
        .or_insert(ConstSig { ty_arity: 0, ty: binop32_ty });
    a.consts
        .entry(C_STK_BINOP_I64)
        .or_insert(ConstSig { ty_arity: 0, ty: binop64_ty });
    let uncons_pair = ty_pair(a, wval, stk_ty);
    let uncons_ret = ty_option(a, uncons_pair);
    let uncons_ty = a.ty_fun(stk_ty, uncons_ret);
    a.consts
        .entry(C_STK_DROP)
        .or_insert(ConstSig { ty_arity: 0, ty: stk_to_stk });
    a.consts
        .entry(C_STK_UNCONS)
        .or_insert(ConstSig { ty_arity: 0, ty: uncons_ty });
}

// ============================================================================
// Internal Width Descriptor & Shared Proof Helpers
// ============================================================================

#[derive(Clone, Copy)]
struct WidthDesc {
    bits: u32,
    ty_id: u32,
    mod_c: u32,
    abs_id: u32,
    rep_id: u32,
    of_nat: u32,
    zero: u32,
    one: u32,
    neg: u32,
    add: u32,
    sub: u32,
    mul: u32,
    and: u32,
    or: u32,
    xor: u32,
}

const DESC_BV32: WidthDesc = WidthDesc {
    bits: 32,
    ty_id: TY_BV32,
    mod_c: C_BV32_MOD,
    abs_id: C_ABS_BV32,
    rep_id: C_REP_BV32,
    of_nat: C_BV32_OF_NAT,
    zero: C_BV32_ZERO,
    one: C_BV32_ONE,
    neg: C_BV32_NEG,
    add: C_BV32_ADD,
    sub: C_BV32_SUB,
    mul: C_BV32_MUL,
    and: C_BV32_AND,
    or: C_BV32_OR,
    xor: C_BV32_XOR,
};

const DESC_BV64: WidthDesc = WidthDesc {
    bits: 64,
    ty_id: TY_BV64,
    mod_c: C_BV64_MOD,
    abs_id: C_ABS_BV64,
    rep_id: C_REP_BV64,
    of_nat: C_BV64_OF_NAT,
    zero: C_BV64_ZERO,
    one: C_BV64_ONE,
    neg: C_BV64_NEG,
    add: C_BV64_ADD,
    sub: C_BV64_SUB,
    mul: C_BV64_MUL,
    and: C_BV64_AND,
    or: C_BV64_OR,
    xor: C_BV64_XOR,
};

fn mk_bw_app(a: &mut HolArena, op: TermId, w: TermId, x: TermId, y: TermId) -> TermId {
    let bw_c = a.mk_const0(C_NAT_BITWISE);
    let t1 = mk_app2(a, bw_c, op, w);
    mk_app2(a, t1, x, y)
}

fn mk_bitwise_step_lam(a: &mut HolArena, op: TermId, va: TermId, vb: TermId) -> TermId {
    let nat = ty_nat(a);
    let vi = a.mk_fvar(4, nat);
    let vacc = a.mk_fvar(5, nat);
    let nz = mk_nat_zero(a);
    let bit_c = a.mk_const0(C_NAT_BIT_AT);
    let ba = mk_app2(a, bit_c, va, vi);
    let bb = mk_app2(a, bit_c, vb, vi);
    let bres = mk_app2(a, op, ba, bb);
    let p2i = mk_nat_pow2(a, vi);
    let contrib = mk_c_cond(a, nat, bres, p2i, nz);
    let next = mk_nat_add(a, vacc, contrib);
    mk_lam_many(a, &[(4, nat), (5, nat)], next)
}

fn ref_pow2_pos(cp: &mut CombProof<'_>, bv: &BvTheoryHashes, k: TermId) -> Result<Step, CombError> {
    let nat = ty_nat(cp.arena_mut());
    let v0 = cp.arena_mut().mk_fvar(0, nat);
    let nz = mk_nat_zero(cp.arena_mut());
    let p2_0 = mk_nat_pow2(cp.arena_mut(), v0);
    let s = mk_nat_lt(cp.arena_mut(), nz, p2_0);
    cp.use_lemma(bv.pow2_pos, s, vec![], vec![(0, nat, k)])
}

fn ref_pow2_suc(cp: &mut CombProof<'_>, bv: &BvTheoryHashes, k: TermId) -> Result<Step, CombError> {
    let nat = ty_nat(cp.arena_mut());
    let v0 = cp.arena_mut().mk_fvar(0, nat);
    let sk = mk_nat_suc(cp.arena_mut(), v0);
    let lhs = mk_nat_pow2(cp.arena_mut(), sk);
    let p2_0 = mk_nat_pow2(cp.arena_mut(), v0);
    let rhs = mk_nat_bit0(cp.arena_mut(), p2_0);
    let s = cp.arena_mut().mk_eq_typed(nat, lhs, rhs);
    cp.use_lemma(bv.pow2_suc, s, vec![], vec![(0, nat, k)])
}

fn ref_nat_mod_add_l(
    cp: &mut CombProof<'_>,
    bv: &BvTheoryHashes,
    a_tm: TermId,
    b_tm: TermId,
    m_tm: TermId,
    th_pos: Step,
) -> Result<Step, CombError> {
    let l = &bv.pc.na.nl.logic;
    let nat = ty_nat(cp.arena_mut());
    let (v0, v1, v2) = (
        cp.arena_mut().mk_fvar(0, nat),
        cp.arena_mut().mk_fvar(1, nat),
        cp.arena_mut().mk_fvar(2, nat),
    );
    let nz = mk_nat_zero(cp.arena_mut());
    let hp = mk_nat_lt(cp.arena_mut(), nz, v2);
    let ma = mk_nat_mod(cp.arena_mut(), v0, v2);
    let mab = mk_nat_add(cp.arena_mut(), ma, v1);
    let lhs = mk_nat_mod(cp.arena_mut(), mab, v2);
    let ab = mk_nat_add(cp.arena_mut(), v0, v1);
    let rhs = mk_nat_mod(cp.arena_mut(), ab, v2);
    let eq = cp.arena_mut().mk_eq_typed(nat, lhs, rhs);
    let s = mk_c_imp(cp.arena_mut(), hp, eq);
    let imp = cp.use_lemma(
        bv.nat_mod_add_l,
        s,
        vec![],
        vec![(0, nat, a_tm), (1, nat, b_tm), (2, nat, m_tm)],
    )?;
    cp.mp(l, imp, th_pos)
}

fn ref_nat_mod_add_r(
    cp: &mut CombProof<'_>,
    bv: &BvTheoryHashes,
    a_tm: TermId,
    b_tm: TermId,
    m_tm: TermId,
    th_pos: Step,
) -> Result<Step, CombError> {
    let l = &bv.pc.na.nl.logic;
    let nat = ty_nat(cp.arena_mut());
    let (v0, v1, v2) = (
        cp.arena_mut().mk_fvar(0, nat),
        cp.arena_mut().mk_fvar(1, nat),
        cp.arena_mut().mk_fvar(2, nat),
    );
    let nz = mk_nat_zero(cp.arena_mut());
    let hp = mk_nat_lt(cp.arena_mut(), nz, v2);
    let mb = mk_nat_mod(cp.arena_mut(), v1, v2);
    let amb = mk_nat_add(cp.arena_mut(), v0, mb);
    let lhs = mk_nat_mod(cp.arena_mut(), amb, v2);
    let ab = mk_nat_add(cp.arena_mut(), v0, v1);
    let rhs = mk_nat_mod(cp.arena_mut(), ab, v2);
    let eq = cp.arena_mut().mk_eq_typed(nat, lhs, rhs);
    let s = mk_c_imp(cp.arena_mut(), hp, eq);
    let imp = cp.use_lemma(
        bv.nat_mod_add_r,
        s,
        vec![],
        vec![(0, nat, a_tm), (1, nat, b_tm), (2, nat, m_tm)],
    )?;
    cp.mp(l, imp, th_pos)
}

fn ref_of_nat_eq_from_mod(
    cp: &mut CombProof<'_>,
    w: WidthDesc,
    wh: &BvWidthHashes,
    mod_eq: Step,
) -> Result<Step, CombError> {
    let nat = ty_nat(cp.arena_mut());
    let bty = cp.arena_mut().ty_app(w.ty_id, Vec::new());
    let (_, ml, mr) = cp.arena().dest_eq(mod_eq.concl)?;
    let (fl, _) = dest_app(cp.arena(), ml)?;
    let (_, nl) = dest_app(cp.arena(), fl)?;
    let (fr, _) = dest_app(cp.arena(), mr)?;
    let (_, nr) = dest_app(cp.arena(), fr)?;
    let of_c = cp.arena_mut().mk_const0(w.of_nat);
    let abs_c = cp.arena_mut().mk_const0(w.abs_id);
    let m = cp.arena_mut().mk_const0(w.mod_c);
    let of_u_s = {
        let v0 = cp.arena_mut().mk_fvar(0, nat);
        let lhs = cp.arena_mut().mk_app(of_c, v0);
        let m0 = mk_nat_mod(cp.arena_mut(), v0, m);
        let rhs = cp.arena_mut().mk_app(abs_c, m0);
        cp.arena_mut().mk_eq_typed(bty, lhs, rhs)
    };
    let ul = cp.use_lemma(wh.of_nat_unfold, of_u_s, vec![], vec![(0, nat, nl)])?;
    let ur = cp.use_lemma(wh.of_nat_unfold, of_u_s, vec![], vec![(0, nat, nr)])?;
    let ur_s = cp.sym(ur)?;
    let abs_eq = cp.app_eq(abs_c, mod_eq)?;
    cp.trans_chain(&[ul, abs_eq, ur_s])
}

/// Prove `nat_bitwise_zero`, `nat_bitwise_suc`, `nat_bitwise_all_false`,
/// `nat_bit_at_zero`, `nat_mod_pow2_suc`, `nat_bitwise_proj_l`.
#[allow(clippy::type_complexity)]
fn admit_nat_bitwise_lemmas(
    core: &mut Core,
    bv: &BvTheoryHashes,
) -> Result<(Hash, Hash, Hash, Hash, Hash, Hash), CombError> {
    let pc = &bv.pc;
    let na = &pc.na;
    let nl = &na.nl;
    let l = &nl.logic;

    // 1. `nat_bitwise_zero`: `NAT_BITWISE op 0 a b = 0`
    let nat_bitwise_zero = admit_factored_thm(core, register_detwasm_laws_sigs, |cp| {
        let b = cp.arena().ty_bool();
        let bb = cp.arena_mut().ty_fun(b, b);
        let bbb = cp.arena_mut().ty_fun(b, bb);
        let nat = ty_nat(cp.arena_mut());
        let (vop, vw, va, vb) = (
            cp.arena_mut().mk_fvar(0, bbb),
            cp.arena_mut().mk_fvar(1, nat),
            cp.arena_mut().mk_fvar(2, nat),
            cp.arena_mut().mk_fvar(3, nat),
        );
        let nz = mk_nat_zero(cp.arena_mut());
        let step_t = mk_bitwise_step_lam(cp.arena_mut(), vop, va, vb);
        let lhs_u = mk_bw_app(cp.arena_mut(), vop, vw, va, vb);
        let rhs_u = mk_nat_rec(cp.arena_mut(), nat, nz, step_t, vw);
        let u_s = cp.arena_mut().mk_eq_typed(nat, lhs_u, rhs_u);
        let u = cp.use_lemma(bv.nat_bitwise_unfold, u_s, vec![], vec![(1, nat, nz)])?;
        let r0 = cp.nat_rec_zero(na, nat, nz, step_t)?;
        cp.trans(u, r0)
    })?;

    // 2. `nat_bitwise_suc`:
    // `NAT_BITWISE op (SUC w) a b = NAT_BITWISE op w a b + (if op (BIT_AT a w) (BIT_AT b w) then POW2 w else 0)`
    let nat_bitwise_suc = admit_factored_thm(core, register_detwasm_laws_sigs, |cp| {
        let b = cp.arena().ty_bool();
        let bb = cp.arena_mut().ty_fun(b, b);
        let bbb = cp.arena_mut().ty_fun(b, bb);
        let nat = ty_nat(cp.arena_mut());
        let (vop, vw, va, vb) = (
            cp.arena_mut().mk_fvar(0, bbb),
            cp.arena_mut().mk_fvar(1, nat),
            cp.arena_mut().mk_fvar(2, nat),
            cp.arena_mut().mk_fvar(3, nat),
        );
        let nz = mk_nat_zero(cp.arena_mut());
        let sw = mk_nat_suc(cp.arena_mut(), vw);
        let step_t = mk_bitwise_step_lam(cp.arena_mut(), vop, va, vb);
        let lhs_u = mk_bw_app(cp.arena_mut(), vop, vw, va, vb);
        let rhs_u = mk_nat_rec(cp.arena_mut(), nat, nz, step_t, vw);
        let u_s = cp.arena_mut().mk_eq_typed(nat, lhs_u, rhs_u);

        let u_sw = cp.use_lemma(bv.nat_bitwise_unfold, u_s, vec![], vec![(1, nat, sw)])?;
        let rs = cp.nat_rec_suc(na, nat, nz, step_t, vw)?;
        let br = cp.beta_reduce_n(step_t, &[vw, rhs_u])?;

        let u_w = cp.ref_thm(bv.nat_bitwise_unfold, u_s);
        let u_w_sym = cp.sym(u_w)?;
        let bit_c = cp.arena_mut().mk_const0(C_NAT_BIT_AT);
        let ba = mk_app2(cp.arena_mut(), bit_c, va, vw);
        let bb_w = mk_app2(cp.arena_mut(), bit_c, vb, vw);
        let bres = mk_app2(cp.arena_mut(), vop, ba, bb_w);
        let p2w = mk_nat_pow2(cp.arena_mut(), vw);
        let contrib = mk_c_cond(cp.arena_mut(), nat, bres, p2w, nz);
        let add_c = cp.arena_mut().mk_const0(C_NAT_ADD);
        let r_contrib = cp.refl(contrib)?;
        let fin = cp.app2_eq(add_c, u_w_sym, r_contrib)?;
        cp.trans_chain(&[u_sw, rs, br, fin])
    })?;

    // 3. `nat_bitwise_all_false`:
    // `(∀ i. op (BIT_AT a i) (BIT_AT b i) = F) ==> NAT_BITWISE op w a b = 0`
    let nat_bitwise_all_false = admit_factored_thm(core, register_detwasm_laws_sigs, |cp| {
        let b = cp.arena().ty_bool();
        let bb = cp.arena_mut().ty_fun(b, b);
        let bbb = cp.arena_mut().ty_fun(b, bb);
        let nat = ty_nat(cp.arena_mut());
        let (vop, vw, va, vb, vi) = (
            cp.arena_mut().mk_fvar(0, bbb),
            cp.arena_mut().mk_fvar(1, nat),
            cp.arena_mut().mk_fvar(2, nat),
            cp.arena_mut().mk_fvar(3, nat),
            cp.arena_mut().mk_fvar(10, nat),
        );
        let nz = mk_nat_zero(cp.arena_mut());
        let cf = mk_c_false(cp.arena_mut());
        let bit_c = cp.arena_mut().mk_const0(C_NAT_BIT_AT);
        let cond_c = cp.arena_mut().mk_const(C_COND, vec![nat]);
        let add_c = cp.arena_mut().mk_const0(C_NAT_ADD);

        let hyp_body = {
            let ba = mk_app2(cp.arena_mut(), bit_c, va, vi);
            let bb_i = mk_app2(cp.arena_mut(), bit_c, vb, vi);
            let op_ab = mk_app2(cp.arena_mut(), vop, ba, bb_i);
            cp.arena_mut().mk_eq_typed(b, op_ab, cf)
        };
        let hyp = mk_c_forall(cp.arena_mut(), 10, nat, hyp_body);
        let a_hyp = cp.assume(hyp);

        let pred_body = {
            let bw_w = mk_bw_app(cp.arena_mut(), vop, vw, va, vb);
            cp.arena_mut().mk_eq_typed(nat, bw_w, nz)
        };
        let pred = mk_lam(cp.arena_mut(), 1, nat, pred_body);

        // Base: w = 0
        let bw_0 = mk_bw_app(cp.arena_mut(), vop, nz, va, vb);
        let base_s = cp.arena_mut().mk_eq_typed(nat, bw_0, nz);
        let th_base_raw = cp.ref_thm(nat_bitwise_zero, base_s);
        let beta_0 = cp.beta(pred, nz)?;
        let th_base = cp.eq_mp_rev(beta_0, th_base_raw)?;

        // Step: assuming pred k, prove pred (SUC k)
        let vk = cp.arena_mut().mk_fvar(11, nat);
        let sk = mk_nat_suc(cp.arena_mut(), vk);
        let beta_k = cp.beta(pred, vk)?;
        let pk_tm = cp.arena_mut().mk_app(pred, vk);
        let a_pk = cp.assume(pk_tm);
        let ih = cp.eq_mp(beta_k, a_pk)?;

        let suc_s = {
            let sw = mk_nat_suc(cp.arena_mut(), vw);
            let lhs = mk_bw_app(cp.arena_mut(), vop, sw, va, vb);
            let bw_w = mk_bw_app(cp.arena_mut(), vop, vw, va, vb);
            let ba = mk_app2(cp.arena_mut(), bit_c, va, vw);
            let bb_w = mk_app2(cp.arena_mut(), bit_c, vb, vw);
            let bres = mk_app2(cp.arena_mut(), vop, ba, bb_w);
            let p2w = mk_nat_pow2(cp.arena_mut(), vw);
            let contrib = mk_c_cond(cp.arena_mut(), nat, bres, p2w, nz);
            let rhs = mk_nat_add(cp.arena_mut(), bw_w, contrib);
            cp.arena_mut().mk_eq_typed(nat, lhs, rhs)
        };
        let s1 = cp.use_lemma(nat_bitwise_suc, suc_s, vec![], vec![(1, nat, vk)])?;
        let op_k_eq_f = cp.forall_elim(l, a_hyp, vk)?;
        let p2k = mk_nat_pow2(cp.arena_mut(), vk);
        let r_p2k = cp.refl(p2k)?;
        let r_nz = cp.refl(nz)?;
        let cond_eq_f = cp.app_many_eq(cond_c, &[op_k_eq_f, r_p2k, r_nz])?;
        let cond_f = cp.cond_false(l, nat, p2k, nz)?;
        let contrib_eq_0 = cp.trans(cond_eq_f, cond_f)?;
        let s2 = cp.app2_eq(add_c, ih, contrib_eq_0)?;
        let s3 = cp.nat_add_zero_r(na, nz);
        let step_raw = cp.trans_chain(&[s1, s2, s3])?;
        let beta_sk = cp.beta(pred, sk)?;
        let step_p = cp.eq_mp_rev(beta_sk, step_raw)?;
        let step_imp = cp.disch(l, pk_tm, step_p)?;
        let step_fa = cp.forall_intro(l, 11, nat, step_imp)?;

        let all_p = cp.nat_ind(nl, pred, th_base, step_fa)?;
        let eq_w = cp.forall_elim(l, all_p, vw)?;
        cp.disch(l, hyp, eq_w)
    })?;

    // 4. `nat_bit_at_zero`: `BIT_AT 0 i = F`
    let nat_bit_at_zero = admit_factored_thm(core, register_detwasm_laws_sigs, |cp| {
        let b = cp.arena().ty_bool();
        let nat = ty_nat(cp.arena_mut());
        let (vn, vi) = (cp.arena_mut().mk_fvar(0, nat), cp.arena_mut().mk_fvar(1, nat));
        let nz = mk_nat_zero(cp.arena_mut());
        let one = mk_nat_suc(cp.arena_mut(), nz);
        let two = mk_nat_suc(cp.arena_mut(), one);
        let bit_c = cp.arena_mut().mk_const0(C_NAT_BIT_AT);
        let p2i = mk_nat_pow2(cp.arena_mut(), vi);

        let u_s = {
            let lhs = mk_app2(cp.arena_mut(), bit_c, vn, vi);
            let shifted = mk_nat_div(cp.arena_mut(), vn, p2i);
            let bit = mk_nat_mod(cp.arena_mut(), shifted, two);
            let rhs = cp.arena_mut().mk_eq_typed(nat, bit, one);
            cp.arena_mut().mk_eq_typed(b, lhs, rhs)
        };
        let u = cp.use_lemma(bv.bit_at_unfold, u_s, vec![], vec![(0, nat, nz)])?;

        let p2_pos = ref_pow2_pos(cp, bv, vi)?;
        let m0 = cp.nat_mul_zero_l(na, p2i);
        let nz_mul_p2i = mk_nat_mul(cp.arena_mut(), nz, p2i);
        let a0 = cp.nat_add_zero_r(na, nz_mul_p2i);
        let a0_m0 = cp.trans(a0, m0)?;
        let eq0 = cp.sym(a0_m0)?;
        let dm = cp.nat_div_mod_unique(na, nz, p2i, nz, nz, p2_pos, p2_pos, eq0)?;
        let div0 = cp.conj_l(l, dm)?;

        let mod_c = cp.arena_mut().mk_const0(C_NAT_MOD);
        let r_two = cp.refl(two)?;
        let s1 = cp.app2_eq(mod_c, div0, r_two)?;
        let two_pos = cp.nat_zero_lt_suc(pc, one);
        let s2 = cp.nat_mod_of_lt(na, nz, two, two_pos)?;
        let bit0 = cp.trans(s1, s2)?;

        let eq_c = cp.arena_mut().mk_eq_const(nat);
        let r_one = cp.refl(one)?;
        let eq_rew = cp.app2_eq(eq_c, bit0, r_one)?;
        let neq_10 = cp.nat_suc_neq_zero(nl, nz);
        let eq_01 = cp.arena_mut().mk_eq_typed(nat, nz, one);
        let a_01 = cp.assume(eq_01);
        let eq_10 = cp.sym(a_01)?;
        let ff = cp.not_elim(l, neq_10, eq_10)?;
        let not_01 = cp.not_intro(l, eq_01, ff)?;
        let eq_f = cp.not_to_eq_false(l, not_01)?;
        cp.trans_chain(&[u, eq_rew, eq_f])
    })?;

    // 5. `nat_mod_pow2_suc`:
    // `NAT_MOD a (POW2 (SUC w)) = NAT_ADD (NAT_MOD a (POW2 w)) (COND (BIT_AT a w) (POW2 w) 0)`
    let nat_mod_pow2_suc = admit_factored_thm(core, register_detwasm_laws_sigs, |cp| {
        let b = cp.arena().ty_bool();
        let nat = ty_nat(cp.arena_mut());
        let (va, vw) = (cp.arena_mut().mk_fvar(0, nat), cp.arena_mut().mk_fvar(1, nat));
        let nz = mk_nat_zero(cp.arena_mut());
        let one = mk_nat_suc(cp.arena_mut(), nz);
        let two = mk_nat_suc(cp.arena_mut(), one);
        let sw = mk_nat_suc(cp.arena_mut(), vw);
        let p = mk_nat_pow2(cp.arena_mut(), vw);
        let ps = mk_nat_pow2(cp.arena_mut(), sw);
        let q = mk_nat_div(cp.arena_mut(), va, p);
        let r = mk_nat_mod(cp.arena_mut(), va, p);
        let q2 = mk_nat_div(cp.arena_mut(), q, two);
        let bit_val = mk_nat_mod(cp.arena_mut(), q, two);
        let add_c = cp.arena_mut().mk_const0(C_NAT_ADD);
        let mul_c = cp.arena_mut().mk_const0(C_NAT_MUL);
        let lt_c = cp.arena_mut().mk_const0(C_NAT_LT);
        let le_c = cp.arena_mut().mk_const0(C_NAT_LE);
        let eq_c = cp.arena_mut().mk_eq_const(nat);
        let suc_c = cp.arena_mut().mk_const0(C_NAT_SUC);
        let cond_c = cp.arena_mut().mk_const(C_COND, vec![nat]);
        let bit_c = cp.arena_mut().mk_const0(C_NAT_BIT_AT);

        let p_pos = ref_pow2_pos(cp, bv, vw)?;
        let ps_pos = ref_pow2_pos(cp, bv, sw)?;
        let two_pos = cp.nat_zero_lt_suc(pc, one);

        let ps_b0 = ref_pow2_suc(cp, bv, vw)?;
        let b0_pp = cp.nat_bit0_unfold(na, p);
        let ps_eq_pp = cp.trans(ps_b0, b0_pp)?;
        let pp_eq_ps = cp.sym(ps_eq_pp)?;
        let two_mul_p = {
            let s1 = cp.nat_mul_suc_l(na, one, p);
            let s2 = cp.nat_mul_suc_l(na, nz, p);
            let s3 = cp.nat_mul_zero_l(na, p);
            let s4 = cp.nat_add_zero_r(na, p);
            let r_p = cp.refl(p)?;
            let s3_add = cp.app2_eq(add_c, r_p, s3)?;
            let m1p = cp.trans_chain(&[s2, s3_add, s4])?;
            let m1p_add = cp.app2_eq(add_c, r_p, m1p)?;
            let two_p_eq_pp = cp.trans(s1, m1p_add)?;
            cp.trans(two_p_eq_pp, pp_eq_ps)?
        };

        let sp_a = cp.nat_div_mod_spec(na, va, p, p_pos)?;
        let r_lt_p = cp.conj_l(l, sp_a)?;
        let a_eq_qpr = cp.conj_r(l, sp_a)?;

        let sp_q = cp.nat_div_mod_spec(na, q, two, two_pos)?;
        let bv_lt_2 = cp.conj_l(l, sp_q)?;
        let q_eq = cp.conj_r(l, sp_q)?;

        let bit_unfold = {
            let lhs = mk_app2(cp.arena_mut(), bit_c, va, vw);
            let rhs = cp.arena_mut().mk_eq_typed(nat, bit_val, one);
            let u_s = cp.arena_mut().mk_eq_typed(b, lhs, rhs);
            cp.ref_thm(bv.bit_at_unfold, u_s)
        };

        let goal_rhs = {
            let ba = mk_app2(cp.arena_mut(), bit_c, va, vw);
            let cond = mk_c_cond(cp.arena_mut(), nat, ba, p, nz);
            mk_nat_add(cp.arena_mut(), r, cond)
        };
        let goal_lhs = mk_nat_mod(cp.arena_mut(), va, ps);

        let ref_cases = |cp: &mut CombProof<'_>, n_tm: TermId| -> Result<Step, CombError> {
            let v0 = cp.arena_mut().mk_fvar(0, nat);
            let v1 = cp.arena_mut().mk_fvar(1, nat);
            let xz = cp.arena_mut().mk_eq_typed(nat, v0, nz);
            let s1 = mk_nat_suc(cp.arena_mut(), v1);
            let xs = cp.arena_mut().mk_eq_typed(nat, v0, s1);
            let ex = mk_c_exists(cp.arena_mut(), 1, nat, xs);
            let body = mk_c_or(cp.arena_mut(), xz, ex);
            cp.use_lemma(na.nat_cases_zero_or_suc, body, vec![], vec![(0, nat, n_tm)])
        };

        let bv_cases = ref_cases(cp, bit_val)?;

        // Branch 1: `bit_val = 0`
        let h_bv0 = cp.arena_mut().mk_eq_typed(nat, bit_val, nz);
        let branch0 = {
            let a_bv0 = cp.assume(h_bv0);
            let q22 = mk_nat_mul(cp.arena_mut(), q2, two);
            let r_q22 = cp.refl(q22)?;
            let q_add = cp.app2_eq(add_c, r_q22, a_bv0)?;
            let q_z = cp.nat_add_zero_r(na, q22);
            let q_eq_q22 = cp.trans_chain(&[q_eq, q_add, q_z])?;

            let r_p = cp.refl(p)?;
            let r_r = cp.refl(r)?;
            let r_q2 = cp.refl(q2)?;
            let qp1 = cp.app2_eq(mul_c, q_eq_q22, r_p)?;
            let qp2 = cp.nat_mul_assoc(na, q2, two, p);
            let qp3 = cp.app2_eq(mul_c, r_q2, two_mul_p)?;
            let qp_eq = cp.trans_chain(&[qp1, qp2, qp3])?;
            let qpr_eq = cp.app2_eq(add_c, qp_eq, r_r)?;
            let a_eq = cp.trans(a_eq_qpr, qpr_eq)?;

            let pp = mk_nat_add(cp.arena_mut(), p, p);
            let p_le_pp = cp.nat_le_add_r(na, p, p);
            let r_lt_pp = cp.nat_lt_le_trans(na, r, p, pp, r_lt_p, p_le_pp)?;
            let lt_eq = cp.app2_eq(lt_c, r_r, pp_eq_ps)?;
            let r_lt_ps = cp.eq_mp(lt_eq, r_lt_pp)?;
            let dm = cp.nat_div_mod_unique(na, va, ps, q2, r, ps_pos, r_lt_ps, a_eq)?;
            let mod_eq_r = cp.conj_r(l, dm)?;

            let r_one = cp.refl(one)?;
            let neq_10 = cp.nat_suc_neq_zero(nl, nz);
            let eq_01_tm = cp.arena_mut().mk_eq_typed(nat, nz, one);
            let a_01 = cp.assume(eq_01_tm);
            let eq_10 = cp.sym(a_01)?;
            let ff = cp.not_elim(l, neq_10, eq_10)?;
            let not_01 = cp.not_intro(l, eq_01_tm, ff)?;
            let eq_01_f = cp.not_to_eq_false(l, not_01)?;
            let bv_eq_rew = cp.app2_eq(eq_c, a_bv0, r_one)?;
            let bit_eq_f = cp.trans_chain(&[bit_unfold, bv_eq_rew, eq_01_f])?;
            let r_nz = cp.refl(nz)?;
            let cond_rew = cp.app_many_eq(cond_c, &[bit_eq_f, r_p, r_nz])?;
            let cond_f = cp.cond_false(l, nat, p, nz)?;
            let cond_eq_0 = cp.trans(cond_rew, cond_f)?;
            let rhs_add = cp.app2_eq(add_c, r_r, cond_eq_0)?;
            let r_z = cp.nat_add_zero_r(na, r);
            let rhs_eq_r = cp.trans(rhs_add, r_z)?;
            let r_eq_rhs = cp.sym(rhs_eq_r)?;
            cp.trans(mod_eq_r, r_eq_rhs)?
        };

        // Branch 2: `∃ k. bit_val = SUC k`
        let vk = cp.arena_mut().mk_fvar(12, nat);
        let sk_tm = mk_nat_suc(cp.arena_mut(), vk);
        let h_bvk = cp.arena_mut().mk_eq_typed(nat, bit_val, sk_tm);
        let h_ex_k = mk_c_exists(cp.arena_mut(), 12, nat, h_bvk);
        let branch1 = {
            let a_ex_k = cp.assume(h_ex_k);
            let a_bvk = cp.assume(h_bvk);
            let k_cases = ref_cases(cp, vk)?;

            // Subbranch 2a: `k = 0` => `bit_val = 1`
            let h_k0 = cp.arena_mut().mk_eq_typed(nat, vk, nz);
            let sub0 = {
                let a_k0 = cp.assume(h_k0);
                let sk_eq_1 = cp.app_eq(suc_c, a_k0)?;
                let bv_eq_1 = cp.trans(a_bvk, sk_eq_1)?;
                let q22 = mk_nat_mul(cp.arena_mut(), q2, two);
                let r_q22 = cp.refl(q22)?;
                let q_add1 = cp.app2_eq(add_c, r_q22, bv_eq_1)?;
                let q_eq_1 = cp.trans(q_eq, q_add1)?;

                let r_p = cp.refl(p)?;
                let r_q2 = cp.refl(q2)?;
                let r_r = cp.refl(r)?;
                let q22_plus_1 = mk_nat_add(cp.arena_mut(), q22, one);
                let q2_ps = mk_nat_mul(cp.arena_mut(), q2, ps);
                let r_q2ps = cp.refl(q2_ps)?;
                let distrib_r = cp.nat_mul_distrib_l(na, q22, one, p);
                let _ = q22_plus_1;
                let one_p_comm = cp.nat_mul_comm(na, one, p);
                let p_one = cp.nat_mul_one_r(na, p);
                let one_mul_p = cp.trans(one_p_comm, p_one)?;
                let q22p_assoc = cp.nat_mul_assoc(na, q2, two, p);
                let q22p_step = cp.app2_eq(mul_c, r_q2, two_mul_p)?;
                let q22_p_eq = cp.trans(q22p_assoc, q22p_step)?;
                let qp_s1 = cp.app2_eq(mul_c, q_eq_1, r_p)?;
                let qp_s3 = cp.app2_eq(add_c, q22_p_eq, one_mul_p)?;
                let qp_eq = cp.trans_chain(&[qp_s1, distrib_r, qp_s3])?;
                let a_s2 = cp.app2_eq(add_c, qp_eq, r_r)?;
                let a_s3 = cp.nat_add_assoc(na, q2_ps, p, r);
                let pr_comm = cp.nat_add_comm(na, p, r);
                let a_s4 = cp.app2_eq(add_c, r_q2ps, pr_comm)?;
                let a_eq = cp.trans_chain(&[a_eq_qpr, a_s2, a_s3, a_s4])?;

                let rp = mk_nat_add(cp.arena_mut(), r, p);
                let sr = mk_nat_suc(cp.arena_mut(), r);
                let pp = mk_nat_add(cp.arena_mut(), p, p);
                let lt_unf_rp = cp.nat_lt_unfold(na, r, p);
                let sr_le_p = cp.eq_mp(lt_unf_rp, r_lt_p)?;
                let srp_le_pp = cp.nat_add_le_add_r(na, sr, p, p, sr_le_p)?;
                let add_suc_rp = cp.nat_add_suc_l(na, r, p);
                let r_pp = cp.refl(pp)?;
                let le_eq = cp.app2_eq(le_c, add_suc_rp, r_pp)?;
                let suc_rp_le_pp = cp.eq_mp(le_eq, srp_le_pp)?;
                let lt_unf_rpp = cp.nat_lt_unfold(na, rp, pp);
                let rp_lt_pp = cp.eq_mp_rev(lt_unf_rpp, suc_rp_le_pp)?;
                let r_rp = cp.refl(rp)?;
                let lt_eq = cp.app2_eq(lt_c, r_rp, pp_eq_ps)?;
                let rp_lt_ps = cp.eq_mp(lt_eq, rp_lt_pp)?;

                let dm = cp.nat_div_mod_unique(na, va, ps, q2, rp, ps_pos, rp_lt_ps, a_eq)?;
                let mod_eq_rp = cp.conj_r(l, dm)?;

                let r_one = cp.refl(one)?;
                let eq_11_t = cp.eq_to_true(l, r_one);
                let bv_eq_rew = cp.app2_eq(eq_c, bv_eq_1, r_one)?;
                let bit_eq_t = cp.trans_chain(&[bit_unfold, bv_eq_rew, eq_11_t])?;
                let r_nz = cp.refl(nz)?;
                let cond_rew = cp.app_many_eq(cond_c, &[bit_eq_t, r_p, r_nz])?;
                let cond_t = cp.cond_true(l, nat, p, nz)?;
                let cond_eq_p = cp.trans(cond_rew, cond_t)?;
                let rhs_eq_rp = cp.app2_eq(add_c, r_r, cond_eq_p)?;
                let rp_eq_rhs = cp.sym(rhs_eq_rp)?;
                cp.trans(mod_eq_rp, rp_eq_rhs)?
            };

            // Subbranch 2b: `∃ k2. k = SUC k2` => `2 <= bit_val`, contradicting `bit_val < 2`
            let vk2 = cp.arena_mut().mk_fvar(13, nat);
            let sk2 = mk_nat_suc(cp.arena_mut(), vk2);
            let h_kk2 = cp.arena_mut().mk_eq_typed(nat, vk, sk2);
            let h_ex_k2 = mk_c_exists(cp.arena_mut(), 13, nat, h_kk2);
            let sub1 = {
                let a_ex_k2 = cp.assume(h_ex_k2);
                let a_kk2 = cp.assume(h_kk2);
                let s_kk2 = cp.app_eq(suc_c, a_kk2)?;
                let bv_eq_ssk2 = cp.trans(a_bvk, s_kk2)?;
                let t1 = cp.nat_add_suc_l(na, one, vk2);
                let t2_inner = cp.nat_add_suc_l(na, nz, vk2);
                let t2 = cp.app_eq(suc_c, t2_inner)?;
                let t3_inner = cp.nat_add_zero_l(na, vk2);
                let t3_mid = cp.app_eq(suc_c, t3_inner)?;
                let t3 = cp.app_eq(suc_c, t3_mid)?;
                let two_plus_k2 = cp.trans_chain(&[t1, t2, t3])?;
                let two_le_sum = cp.nat_le_add_r(na, two, vk2);
                let ssk2_eq_bv = cp.sym(bv_eq_ssk2)?;
                let sum_eq_bv = cp.trans(two_plus_k2, ssk2_eq_bv)?;
                let r_two = cp.refl(two)?;
                let le_eq = cp.app2_eq(le_c, r_two, sum_eq_bv)?;
                let two_le_bv = cp.eq_mp(le_eq, two_le_sum)?;
                let bv_lt_bv = cp.nat_lt_le_trans(na, bit_val, two, bit_val, bv_lt_2, two_le_bv)?;
                let not_lt = cp.nat_lt_irrefl(na, bit_val);
                let ff = cp.not_elim(l, not_lt, bv_lt_bv)?;
                let goal_eq = cp.arena_mut().mk_eq_typed(nat, goal_lhs, goal_rhs);
                let goal_th = cp.false_elim(l, ff, goal_eq)?;
                cp.exists_elim(l, a_ex_k2, 13, nat, goal_th)?
            };

            let imp_k0 = cp.disch(l, h_k0, sub0)?;
            let imp_k1 = cp.disch(l, h_ex_k2, sub1)?;
            let k_goal = cp.or_elim(l, k_cases, imp_k0, imp_k1)?;
            cp.exists_elim(l, a_ex_k, 12, nat, k_goal)?
        };

        let imp_b0 = cp.disch(l, h_bv0, branch0)?;
        let imp_b1 = cp.disch(l, h_ex_k, branch1)?;
        cp.or_elim(l, bv_cases, imp_b0, imp_b1)
    })?;

    // 6. `nat_bitwise_proj_l`:
    // `(∀ i. op (BIT_AT a i) (BIT_AT b i) = BIT_AT a i) ==> NAT_BITWISE op w a b = NAT_MOD a (POW2 w)`
    let nat_bitwise_proj_l = admit_factored_thm(core, register_detwasm_laws_sigs, |cp| {
        let b = cp.arena().ty_bool();
        let bb = cp.arena_mut().ty_fun(b, b);
        let bbb = cp.arena_mut().ty_fun(b, bb);
        let nat = ty_nat(cp.arena_mut());
        let (vop, vw, va, vb, vi) = (
            cp.arena_mut().mk_fvar(0, bbb),
            cp.arena_mut().mk_fvar(1, nat),
            cp.arena_mut().mk_fvar(2, nat),
            cp.arena_mut().mk_fvar(3, nat),
            cp.arena_mut().mk_fvar(10, nat),
        );
        let nz = mk_nat_zero(cp.arena_mut());
        let one = mk_nat_suc(cp.arena_mut(), nz);
        let bit_c = cp.arena_mut().mk_const0(C_NAT_BIT_AT);
        let cond_c = cp.arena_mut().mk_const(C_COND, vec![nat]);
        let add_c = cp.arena_mut().mk_const0(C_NAT_ADD);
        let mod_c = cp.arena_mut().mk_const0(C_NAT_MOD);

        let hyp_body = {
            let ba = mk_app2(cp.arena_mut(), bit_c, va, vi);
            let bb_i = mk_app2(cp.arena_mut(), bit_c, vb, vi);
            let op_ab = mk_app2(cp.arena_mut(), vop, ba, bb_i);
            cp.arena_mut().mk_eq_typed(b, op_ab, ba)
        };
        let hyp = mk_c_forall(cp.arena_mut(), 10, nat, hyp_body);
        let a_hyp = cp.assume(hyp);

        let pred_body = {
            let bw_w = mk_bw_app(cp.arena_mut(), vop, vw, va, vb);
            let p2w = mk_nat_pow2(cp.arena_mut(), vw);
            let mod_w = mk_nat_mod(cp.arena_mut(), va, p2w);
            cp.arena_mut().mk_eq_typed(nat, bw_w, mod_w)
        };
        let pred = mk_lam(cp.arena_mut(), 1, nat, pred_body);

        // Base: w = 0
        let th_base = {
            let bw_0 = mk_bw_app(cp.arena_mut(), vop, nz, va, vb);
            let base_s = cp.arena_mut().mk_eq_typed(nat, bw_0, nz);
            let s1 = cp.ref_thm(nat_bitwise_zero, base_s);
            let p2_0 = mk_nat_pow2(cp.arena_mut(), nz);
            let p2_0_s = cp.arena_mut().mk_eq_typed(nat, p2_0, one);
            let p2_0_eq_1 = cp.ref_thm(bv.pow2_zero, p2_0_s);
            let one_pos = cp.nat_zero_lt_suc(pc, nz);
            let a1 = mk_nat_mul(cp.arena_mut(), va, one);
            let s_a1 = cp.nat_mul_one_r(na, va);
            let s_a10 = cp.nat_add_zero_r(na, a1);
            let a10_eq_a = cp.trans(s_a10, s_a1)?;
            let a_eq_a10 = cp.sym(a10_eq_a)?;
            let dm = cp.nat_div_mod_unique(na, va, one, va, nz, one_pos, one_pos, a_eq_a10)?;
            let mod_a_1 = cp.conj_r(l, dm)?;
            let r_va = cp.refl(va)?;
            let mod_rew = cp.app2_eq(mod_c, r_va, p2_0_eq_1)?;
            let mod_a_p20 = cp.trans(mod_rew, mod_a_1)?;
            let p20_sym = cp.sym(mod_a_p20)?;
            let raw = cp.trans(s1, p20_sym)?;
            let beta_0 = cp.beta(pred, nz)?;
            cp.eq_mp_rev(beta_0, raw)?
        };

        // Step: w = SUC k
        let vk = cp.arena_mut().mk_fvar(11, nat);
        let sk = mk_nat_suc(cp.arena_mut(), vk);
        let beta_k = cp.beta(pred, vk)?;
        let pk_tm = cp.arena_mut().mk_app(pred, vk);
        let a_pk = cp.assume(pk_tm);
        let ih = cp.eq_mp(beta_k, a_pk)?;

        let suc_s = {
            let sw = mk_nat_suc(cp.arena_mut(), vw);
            let lhs = mk_bw_app(cp.arena_mut(), vop, sw, va, vb);
            let bw_w = mk_bw_app(cp.arena_mut(), vop, vw, va, vb);
            let ba = mk_app2(cp.arena_mut(), bit_c, va, vw);
            let bb_w = mk_app2(cp.arena_mut(), bit_c, vb, vw);
            let bres = mk_app2(cp.arena_mut(), vop, ba, bb_w);
            let p2w = mk_nat_pow2(cp.arena_mut(), vw);
            let contrib = mk_c_cond(cp.arena_mut(), nat, bres, p2w, nz);
            let rhs = mk_nat_add(cp.arena_mut(), bw_w, contrib);
            cp.arena_mut().mk_eq_typed(nat, lhs, rhs)
        };
        let s1 = cp.use_lemma(nat_bitwise_suc, suc_s, vec![], vec![(1, nat, vk)])?;
        let op_k_eq_ba = cp.forall_elim(l, a_hyp, vk)?;
        let p2k = mk_nat_pow2(cp.arena_mut(), vk);
        let r_p2k = cp.refl(p2k)?;
        let r_nz = cp.refl(nz)?;
        let cond_eq = cp.app_many_eq(cond_c, &[op_k_eq_ba, r_p2k, r_nz])?;
        let s2 = cp.app2_eq(add_c, ih, cond_eq)?;

        let mod_suc_s = {
            let v0 = cp.arena_mut().mk_fvar(0, nat);
            let v1 = cp.arena_mut().mk_fvar(1, nat);
            let s1_t = mk_nat_suc(cp.arena_mut(), v1);
            let p2_s1 = mk_nat_pow2(cp.arena_mut(), s1_t);
            let p2_1 = mk_nat_pow2(cp.arena_mut(), v1);
            let lhs = mk_nat_mod(cp.arena_mut(), v0, p2_s1);
            let r_t = mk_nat_mod(cp.arena_mut(), v0, p2_1);
            let ba = mk_app2(cp.arena_mut(), bit_c, v0, v1);
            let cond = mk_c_cond(cp.arena_mut(), nat, ba, p2_1, nz);
            let rhs = mk_nat_add(cp.arena_mut(), r_t, cond);
            cp.arena_mut().mk_eq_typed(nat, lhs, rhs)
        };
        let mod_suc_inst = cp.use_lemma(
            nat_mod_pow2_suc,
            mod_suc_s,
            vec![],
            vec![(0, nat, va), (1, nat, vk)],
        )?;
        let s3 = cp.sym(mod_suc_inst)?;
        let step_raw = cp.trans_chain(&[s1, s2, s3])?;
        let beta_sk = cp.beta(pred, sk)?;
        let step_p = cp.eq_mp_rev(beta_sk, step_raw)?;
        let step_imp = cp.disch(l, pk_tm, step_p)?;
        let step_fa = cp.forall_intro(l, 11, nat, step_imp)?;

        let all_p = cp.nat_ind(nl, pred, th_base, step_fa)?;
        let eq_w = cp.forall_elim(l, all_p, vw)?;
        cp.disch(l, hyp, eq_w)
    })?;

    Ok((
        nat_bitwise_zero,
        nat_bitwise_suc,
        nat_bitwise_all_false,
        nat_bit_at_zero,
        nat_mod_pow2_suc,
        nat_bitwise_proj_l,
    ))
}

/// Admit all `AluIdentity` and commutative ring laws for a fixed `Bv` width
/// (`Bv32` or `Bv64`), reusing `bv.rs` theorems via `RefThm`.
fn admit_width_alu_ring_laws(
    core: &mut Core,
    bv: &BvTheoryHashes,
    w: WidthDesc,
    wh: &BvWidthHashes,
    nat_bitwise_all_false: Hash,
    nat_bit_at_zero: Hash,
    nat_bitwise_proj_l: Hash,
) -> Result<BvAluRingHashes, CombError> {
    let na = &bv.pc.na;
    let l = &na.nl.logic;

    // `neg`: `NEG x = SUB ZERO x`
    let neg_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let bty = a.ty_app(w.ty_id, Vec::new());
        let vx = a.mk_fvar(0, bty);
        let z = a.mk_const0(w.zero);
        let sub_c = a.mk_const0(w.sub);
        let body = mk_app2(a, sub_c, z, vx);
        Ok(mk_lam(a, 0, bty, body))
    };
    let neg_def = admit_def_const_safe(core, w.neg, 0, register_detwasm_laws_sigs, neg_rhs)?;
    let neg_unfold = admit_unfold_safe(
        core,
        w.neg,
        0,
        neg_def,
        |a| vec![a.ty_app(w.ty_id, Vec::new())],
        register_detwasm_laws_sigs,
        neg_rhs,
    )?;

    let ref_add_zero_r = |cp: &mut CombProof<'_>, x: TermId| -> Result<Step, CombError> {
        let bty = cp.arena_mut().ty_app(w.ty_id, Vec::new());
        let v0 = cp.arena_mut().mk_fvar(0, bty);
        let add_c = cp.arena_mut().mk_const0(w.add);
        let z = cp.arena_mut().mk_const0(w.zero);
        let lhs = mk_app2(cp.arena_mut(), add_c, v0, z);
        let s = cp.arena_mut().mk_eq_typed(bty, lhs, v0);
        cp.use_lemma(wh.add_zero_r, s, vec![], vec![(0, bty, x)])
    };
    let ref_add_comm = |cp: &mut CombProof<'_>, x: TermId, y: TermId| -> Result<Step, CombError> {
        let bty = cp.arena_mut().ty_app(w.ty_id, Vec::new());
        let (v0, v1) = (cp.arena_mut().mk_fvar(0, bty), cp.arena_mut().mk_fvar(1, bty));
        let add_c = cp.arena_mut().mk_const0(w.add);
        let lhs = mk_app2(cp.arena_mut(), add_c, v0, v1);
        let rhs = mk_app2(cp.arena_mut(), add_c, v1, v0);
        let s = cp.arena_mut().mk_eq_typed(bty, lhs, rhs);
        cp.use_lemma(wh.add_comm, s, vec![], vec![(0, bty, x), (1, bty, y)])
    };
    let ref_add_assoc =
        |cp: &mut CombProof<'_>, x: TermId, y: TermId, z: TermId| -> Result<Step, CombError> {
            let bty = cp.arena_mut().ty_app(w.ty_id, Vec::new());
            let (v0, v1, v2) = (
                cp.arena_mut().mk_fvar(0, bty),
                cp.arena_mut().mk_fvar(1, bty),
                cp.arena_mut().mk_fvar(2, bty),
            );
            let add_c = cp.arena_mut().mk_const0(w.add);
            let l1 = mk_app2(cp.arena_mut(), add_c, v0, v1);
            let lhs = mk_app2(cp.arena_mut(), add_c, l1, v2);
            let r1 = mk_app2(cp.arena_mut(), add_c, v1, v2);
            let rhs = mk_app2(cp.arena_mut(), add_c, v0, r1);
            let s = cp.arena_mut().mk_eq_typed(bty, lhs, rhs);
            cp.use_lemma(
                wh.add_assoc,
                s,
                vec![],
                vec![(0, bty, x), (1, bty, y), (2, bty, z)],
            )
        };
    let ref_sub_add_cancel =
        |cp: &mut CombProof<'_>, x: TermId, y: TermId| -> Result<Step, CombError> {
            let bty = cp.arena_mut().ty_app(w.ty_id, Vec::new());
            let (v0, v1) = (cp.arena_mut().mk_fvar(0, bty), cp.arena_mut().mk_fvar(1, bty));
            let add_c = cp.arena_mut().mk_const0(w.add);
            let sub_c = cp.arena_mut().mk_const0(w.sub);
            let axy = mk_app2(cp.arena_mut(), add_c, v0, v1);
            let lhs = mk_app2(cp.arena_mut(), sub_c, axy, v1);
            let s = cp.arena_mut().mk_eq_typed(bty, lhs, v0);
            cp.use_lemma(wh.sub_add_cancel, s, vec![], vec![(0, bty, x), (1, bty, y)])
        };
    let ref_add_sub_cancel =
        |cp: &mut CombProof<'_>, x: TermId, y: TermId| -> Result<Step, CombError> {
            let bty = cp.arena_mut().ty_app(w.ty_id, Vec::new());
            let (v0, v1) = (cp.arena_mut().mk_fvar(0, bty), cp.arena_mut().mk_fvar(1, bty));
            let add_c = cp.arena_mut().mk_const0(w.add);
            let sub_c = cp.arena_mut().mk_const0(w.sub);
            let sxy = mk_app2(cp.arena_mut(), sub_c, v0, v1);
            let lhs = mk_app2(cp.arena_mut(), add_c, sxy, v1);
            let s = cp.arena_mut().mk_eq_typed(bty, lhs, v0);
            cp.use_lemma(wh.add_sub_cancel, s, vec![], vec![(0, bty, x), (1, bty, y)])
        };
    let ref_mul_comm = |cp: &mut CombProof<'_>, x: TermId, y: TermId| -> Result<Step, CombError> {
        let bty = cp.arena_mut().ty_app(w.ty_id, Vec::new());
        let (v0, v1) = (cp.arena_mut().mk_fvar(0, bty), cp.arena_mut().mk_fvar(1, bty));
        let mul_c = cp.arena_mut().mk_const0(w.mul);
        let lhs = mk_app2(cp.arena_mut(), mul_c, v0, v1);
        let rhs = mk_app2(cp.arena_mut(), mul_c, v1, v0);
        let s = cp.arena_mut().mk_eq_typed(bty, lhs, rhs);
        cp.use_lemma(wh.mul_comm, s, vec![], vec![(0, bty, x), (1, bty, y)])
    };
    let ref_mul_one_r = |cp: &mut CombProof<'_>, x: TermId| -> Result<Step, CombError> {
        let bty = cp.arena_mut().ty_app(w.ty_id, Vec::new());
        let v0 = cp.arena_mut().mk_fvar(0, bty);
        let mul_c = cp.arena_mut().mk_const0(w.mul);
        let one = cp.arena_mut().mk_const0(w.one);
        let lhs = mk_app2(cp.arena_mut(), mul_c, v0, one);
        let s = cp.arena_mut().mk_eq_typed(bty, lhs, v0);
        cp.use_lemma(wh.mul_one_r, s, vec![], vec![(0, bty, x)])
    };
    let ref_rep_of_nat = |cp: &mut CombProof<'_>, n_tm: TermId| -> Result<Step, CombError> {
        let nat = ty_nat(cp.arena_mut());
        let v0 = cp.arena_mut().mk_fvar(0, nat);
        let of_c = cp.arena_mut().mk_const0(w.of_nat);
        let rep_c = cp.arena_mut().mk_const0(w.rep_id);
        let m = cp.arena_mut().mk_const0(w.mod_c);
        let of_v0 = cp.arena_mut().mk_app(of_c, v0);
        let lhs = cp.arena_mut().mk_app(rep_c, of_v0);
        let rhs = mk_nat_mod(cp.arena_mut(), v0, m);
        let s = cp.arena_mut().mk_eq_typed(nat, lhs, rhs);
        cp.use_lemma(wh.rep_of_nat, s, vec![], vec![(0, nat, n_tm)])
    };
    let ref_of_nat_rep = |cp: &mut CombProof<'_>, x: TermId| -> Result<Step, CombError> {
        let bty = cp.arena_mut().ty_app(w.ty_id, Vec::new());
        let v0 = cp.arena_mut().mk_fvar(0, bty);
        let of_c = cp.arena_mut().mk_const0(w.of_nat);
        let rep_c = cp.arena_mut().mk_const0(w.rep_id);
        let rep_v0 = cp.arena_mut().mk_app(rep_c, v0);
        let lhs = cp.arena_mut().mk_app(of_c, rep_v0);
        let s = cp.arena_mut().mk_eq_typed(bty, lhs, v0);
        cp.use_lemma(wh.of_nat_rep, s, vec![], vec![(0, bty, x)])
    };

    // `add_zero_l`: `ADD ZERO x = x`
    let add_zero_l = admit_factored_thm(core, register_detwasm_laws_sigs, |cp| {
        let bty = cp.arena_mut().ty_app(w.ty_id, Vec::new());
        let vx = cp.arena_mut().mk_fvar(0, bty);
        let z = cp.arena_mut().mk_const0(w.zero);
        let s1 = ref_add_comm(cp, z, vx)?;
        let s2 = ref_add_zero_r(cp, vx)?;
        cp.trans(s1, s2)
    })?;

    // `sub_zero_r`: `SUB x ZERO = x`
    let sub_zero_r = admit_factored_thm(core, register_detwasm_laws_sigs, |cp| {
        let bty = cp.arena_mut().ty_app(w.ty_id, Vec::new());
        let vx = cp.arena_mut().mk_fvar(0, bty);
        let z = cp.arena_mut().mk_const0(w.zero);
        let sub_c = cp.arena_mut().mk_const0(w.sub);
        let azr = ref_add_zero_r(cp, vx)?;
        let x_eq_xz = cp.sym(azr)?;
        let r_z = cp.refl(z)?;
        let s1 = cp.app2_eq(sub_c, x_eq_xz, r_z)?;
        let s2 = ref_sub_add_cancel(cp, vx, z)?;
        cp.trans(s1, s2)
    })?;

    // `sub_self`: `SUB x x = ZERO`
    let sub_self = admit_factored_thm(core, register_detwasm_laws_sigs, |cp| {
        let bty = cp.arena_mut().ty_app(w.ty_id, Vec::new());
        let vx = cp.arena_mut().mk_fvar(0, bty);
        let z = cp.arena_mut().mk_const0(w.zero);
        let add_c = cp.arena_mut().mk_const0(w.add);
        let sub_c = cp.arena_mut().mk_const0(w.sub);
        let lhs = mk_app2(cp.arena_mut(), add_c, z, vx);
        let azl_s = cp.arena_mut().mk_eq_typed(bty, lhs, vx);
        let azl = cp.ref_thm(add_zero_l, azl_s);
        let x_eq_zx = cp.sym(azl)?;
        let r_vx = cp.refl(vx)?;
        let s1 = cp.app2_eq(sub_c, x_eq_zx, r_vx)?;
        let s2 = ref_sub_add_cancel(cp, z, vx)?;
        cp.trans(s1, s2)
    })?;

    // `mul_one_l`: `MUL ONE x = x`
    let mul_one_l = admit_factored_thm(core, register_detwasm_laws_sigs, |cp| {
        let bty = cp.arena_mut().ty_app(w.ty_id, Vec::new());
        let vx = cp.arena_mut().mk_fvar(0, bty);
        let one = cp.arena_mut().mk_const0(w.one);
        let s1 = ref_mul_comm(cp, one, vx)?;
        let s2 = ref_mul_one_r(cp, vx)?;
        cp.trans(s1, s2)
    })?;

    // `mul_zero_r`: `MUL x ZERO = ZERO`
    let mul_zero_r = admit_factored_thm(core, register_detwasm_laws_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let bty = cp.arena_mut().ty_app(w.ty_id, Vec::new());
        let (vx, vy) = (cp.arena_mut().mk_fvar(0, bty), cp.arena_mut().mk_fvar(1, bty));
        let z = cp.arena_mut().mk_const0(w.zero);
        let nz = mk_nat_zero(cp.arena_mut());
        let mul_c = cp.arena_mut().mk_const0(w.mul);
        let of_c = cp.arena_mut().mk_const0(w.of_nat);
        let rep_c = cp.arena_mut().mk_const0(w.rep_id);
        let nmul_c = cp.arena_mut().mk_const0(C_NAT_MUL);
        let rx = cp.arena_mut().mk_app(rep_c, vx);
        let ry = cp.arena_mut().mk_app(rep_c, vy);
        let u_s = {
            let lhs = mk_app2(cp.arena_mut(), mul_c, vx, vy);
            let prod = mk_nat_mul(cp.arena_mut(), rx, ry);
            let rhs = cp.arena_mut().mk_app(of_c, prod);
            cp.arena_mut().mk_eq_typed(bty, lhs, rhs)
        };
        let s1 = cp.use_lemma(wh.mul_unfold, u_s, vec![], vec![(1, bty, z)])?;
        let rep_z = cp.arena_mut().mk_app(rep_c, z);
        let rz_s = cp.arena_mut().mk_eq_typed(nat, rep_z, nz);
        let rz = cp.ref_thm(wh.rep_zero, rz_s);
        let r_rx = cp.refl(rx)?;
        let m_eq1 = cp.app2_eq(nmul_c, r_rx, rz)?;
        let m_eq2 = cp.nat_mul_zero_r(na, rx);
        let m_eq = cp.trans(m_eq1, m_eq2)?;
        let s2 = cp.app_eq(of_c, m_eq)?;
        let of_nz = cp.arena_mut().mk_app(of_c, nz);
        let zd_s = cp.arena_mut().mk_eq_typed(bty, z, of_nz);
        let zd = cp.ref_thm(wh.zero_def, zd_s);
        let s3 = cp.sym(zd)?;
        cp.trans_chain(&[s1, s2, s3])
    })?;

    // `mul_zero_l`: `MUL ZERO x = ZERO`
    let mul_zero_l = admit_factored_thm(core, register_detwasm_laws_sigs, |cp| {
        let bty = cp.arena_mut().ty_app(w.ty_id, Vec::new());
        let vx = cp.arena_mut().mk_fvar(0, bty);
        let z = cp.arena_mut().mk_const0(w.zero);
        let mul_c = cp.arena_mut().mk_const0(w.mul);
        let s1 = ref_mul_comm(cp, z, vx)?;
        let lhs = mk_app2(cp.arena_mut(), mul_c, vx, z);
        let mzr_s = cp.arena_mut().mk_eq_typed(bty, lhs, z);
        let s2 = cp.ref_thm(mul_zero_r, mzr_s);
        cp.trans(s1, s2)
    })?;

    // `xor_self`: `XOR x x = ZERO`
    let xor_self = admit_factored_thm(core, register_detwasm_laws_sigs, |cp| {
        let b = cp.arena().ty_bool();
        let bb = cp.arena_mut().ty_fun(b, b);
        let bbb = cp.arena_mut().ty_fun(b, bb);
        let nat = ty_nat(cp.arena_mut());
        let bty = cp.arena_mut().ty_app(w.ty_id, Vec::new());
        let (vx, vy) = (cp.arena_mut().mk_fvar(0, bty), cp.arena_mut().mk_fvar(1, bty));
        let z = cp.arena_mut().mk_const0(w.zero);
        let nz = mk_nat_zero(cp.arena_mut());
        let cf = mk_c_false(cp.arena_mut());
        let xor_c = cp.arena_mut().mk_const0(w.xor);
        let of_c = cp.arena_mut().mk_const0(w.of_nat);
        let rep_c = cp.arena_mut().mk_const0(w.rep_id);
        let bxor_c = cp.arena_mut().mk_const0(C_BOOL_XOR);
        let bit_c = cp.arena_mut().mk_const0(C_NAT_BIT_AT);
        let bits = mk_nat_numeral(cp.arena_mut(), u128::from(w.bits));
        let rx = cp.arena_mut().mk_app(rep_c, vx);
        let ry = cp.arena_mut().mk_app(rep_c, vy);

        let u_s = {
            let lhs = mk_app2(cp.arena_mut(), xor_c, vx, vy);
            let bw_t = mk_bw_app(cp.arena_mut(), bxor_c, bits, rx, ry);
            let rhs = cp.arena_mut().mk_app(of_c, bw_t);
            cp.arena_mut().mk_eq_typed(bty, lhs, rhs)
        };
        let s1 = cp.use_lemma(wh.xor_unfold, u_s, vec![], vec![(1, bty, vx)])?;

        let vi = cp.arena_mut().mk_fvar(10, nat);
        let bi = mk_app2(cp.arena_mut(), bit_c, rx, vi);
        let bx_u_s = {
            let (vp, vq) = (cp.arena_mut().mk_fvar(0, b), cp.arena_mut().mk_fvar(1, b));
            let lhs = mk_app2(cp.arena_mut(), bxor_c, vp, vq);
            let eq_pq = cp.arena_mut().mk_eq_typed(b, vp, vq);
            let rhs = mk_c_not(cp.arena_mut(), eq_pq);
            cp.arena_mut().mk_eq_typed(b, lhs, rhs)
        };
        let bx_u = cp.use_lemma(bv.bool_xor_unfold, bx_u_s, vec![], vec![(0, b, bi), (1, b, bi)])?;
        let eq_bi = cp.refl(bi)?;
        let eq_bi_tm = eq_bi.concl;
        let not_eq_tm = mk_c_not(cp.arena_mut(), eq_bi_tm);
        let a_not = cp.assume(not_eq_tm);
        let ff = cp.not_elim(l, a_not, eq_bi)?;
        let not_not = cp.not_intro(l, not_eq_tm, ff)?;
        let not_eq_f = cp.not_to_eq_false(l, not_not)?;
        let bx_f = cp.trans(bx_u, not_eq_f)?;
        let fa_f = cp.forall_intro(l, 10, nat, bx_f)?;

        let af_s = {
            let (vop, vw, va, vb) = (
                cp.arena_mut().mk_fvar(0, bbb),
                cp.arena_mut().mk_fvar(1, nat),
                cp.arena_mut().mk_fvar(2, nat),
                cp.arena_mut().mk_fvar(3, nat),
            );
            let hyp_b = {
                let b1 = mk_app2(cp.arena_mut(), bit_c, va, vi);
                let b2 = mk_app2(cp.arena_mut(), bit_c, vb, vi);
                let op_ab = mk_app2(cp.arena_mut(), vop, b1, b2);
                cp.arena_mut().mk_eq_typed(b, op_ab, cf)
            };
            let hyp = mk_c_forall(cp.arena_mut(), 10, nat, hyp_b);
            let bw_t = mk_bw_app(cp.arena_mut(), vop, vw, va, vb);
            let concl = cp.arena_mut().mk_eq_typed(nat, bw_t, nz);
            mk_c_imp(cp.arena_mut(), hyp, concl)
        };
        let imp = cp.use_lemma(
            nat_bitwise_all_false,
            af_s,
            vec![],
            vec![(0, bbb, bxor_c), (1, nat, bits), (2, nat, rx), (3, nat, rx)],
        )?;
        let bw_0 = cp.mp(l, imp, fa_f)?;
        let s2 = cp.app_eq(of_c, bw_0)?;
        let of_nz = cp.arena_mut().mk_app(of_c, nz);
        let zd_s = cp.arena_mut().mk_eq_typed(bty, z, of_nz);
        let zd = cp.ref_thm(wh.zero_def, zd_s);
        let s3 = cp.sym(zd)?;
        cp.trans_chain(&[s1, s2, s3])
    })?;

    // `and_zero_r`: `AND x ZERO = ZERO`
    let and_zero_r = admit_factored_thm(core, register_detwasm_laws_sigs, |cp| {
        let b = cp.arena().ty_bool();
        let bb = cp.arena_mut().ty_fun(b, b);
        let bbb = cp.arena_mut().ty_fun(b, bb);
        let nat = ty_nat(cp.arena_mut());
        let bty = cp.arena_mut().ty_app(w.ty_id, Vec::new());
        let (vx, vy) = (cp.arena_mut().mk_fvar(0, bty), cp.arena_mut().mk_fvar(1, bty));
        let z = cp.arena_mut().mk_const0(w.zero);
        let nz = mk_nat_zero(cp.arena_mut());
        let cf = mk_c_false(cp.arena_mut());
        let and_c = cp.arena_mut().mk_const0(w.and);
        let of_c = cp.arena_mut().mk_const0(w.of_nat);
        let rep_c = cp.arena_mut().mk_const0(w.rep_id);
        let bw_c = cp.arena_mut().mk_const0(C_NAT_BITWISE);
        let cand_c = cp.arena_mut().mk_const0(C_AND);
        let bit_c = cp.arena_mut().mk_const0(C_NAT_BIT_AT);
        let bits = mk_nat_numeral(cp.arena_mut(), u128::from(w.bits));
        let rx = cp.arena_mut().mk_app(rep_c, vx);
        let ry = cp.arena_mut().mk_app(rep_c, vy);
        let rz_tm = cp.arena_mut().mk_app(rep_c, z);

        let u_s = {
            let lhs = mk_app2(cp.arena_mut(), and_c, vx, vy);
            let bw_t = mk_bw_app(cp.arena_mut(), cand_c, bits, rx, ry);
            let rhs = cp.arena_mut().mk_app(of_c, bw_t);
            cp.arena_mut().mk_eq_typed(bty, lhs, rhs)
        };
        let s1 = cp.use_lemma(wh.and_unfold, u_s, vec![], vec![(1, bty, z)])?;

        let rz_s = cp.arena_mut().mk_eq_typed(nat, rz_tm, nz);
        let rz = cp.ref_thm(wh.rep_zero, rz_s);
        let bw_and_bits = mk_app2(cp.arena_mut(), bw_c, cand_c, bits);
        let r_rx = cp.refl(rx)?;
        let bw_rz = cp.app2_eq(bw_and_bits, r_rx, rz)?;
        let s_rz = cp.app_eq(of_c, bw_rz)?;

        let vi = cp.arena_mut().mk_fvar(10, nat);
        let b_xi = mk_app2(cp.arena_mut(), bit_c, rx, vi);
        let bit0_s = {
            let v1 = cp.arena_mut().mk_fvar(1, nat);
            let lhs = mk_app2(cp.arena_mut(), bit_c, nz, v1);
            cp.arena_mut().mk_eq_typed(b, lhs, cf)
        };
        let bit0_eq = cp.use_lemma(nat_bit_at_zero, bit0_s, vec![], vec![(1, nat, vi)])?;
        let r_bxi = cp.refl(b_xi)?;
        let and_eq_1 = cp.app2_eq(cand_c, r_bxi, bit0_eq)?;
        let and_f_r_s = {
            let v0 = cp.arena_mut().mk_fvar(0, b);
            let lhs = mk_c_and(cp.arena_mut(), v0, cf);
            cp.arena_mut().mk_eq_typed(b, lhs, cf)
        };
        let and_f_r = cp.use_lemma(na.and_f_r, and_f_r_s, vec![], vec![(0, b, b_xi)])?;
        let and_eq = cp.trans(and_eq_1, and_f_r)?;
        let fa_f = cp.forall_intro(l, 10, nat, and_eq)?;

        let af_s = {
            let (vop, vw, va, vb) = (
                cp.arena_mut().mk_fvar(0, bbb),
                cp.arena_mut().mk_fvar(1, nat),
                cp.arena_mut().mk_fvar(2, nat),
                cp.arena_mut().mk_fvar(3, nat),
            );
            let hyp_b = {
                let b1 = mk_app2(cp.arena_mut(), bit_c, va, vi);
                let b2 = mk_app2(cp.arena_mut(), bit_c, vb, vi);
                let op_ab = mk_app2(cp.arena_mut(), vop, b1, b2);
                cp.arena_mut().mk_eq_typed(b, op_ab, cf)
            };
            let hyp = mk_c_forall(cp.arena_mut(), 10, nat, hyp_b);
            let bw_t = mk_bw_app(cp.arena_mut(), vop, vw, va, vb);
            let concl = cp.arena_mut().mk_eq_typed(nat, bw_t, nz);
            mk_c_imp(cp.arena_mut(), hyp, concl)
        };
        let imp = cp.use_lemma(
            nat_bitwise_all_false,
            af_s,
            vec![],
            vec![(0, bbb, cand_c), (1, nat, bits), (2, nat, rx), (3, nat, nz)],
        )?;
        let bw_0 = cp.mp(l, imp, fa_f)?;
        let s2 = cp.app_eq(of_c, bw_0)?;
        let of_nz = cp.arena_mut().mk_app(of_c, nz);
        let zd_s = cp.arena_mut().mk_eq_typed(bty, z, of_nz);
        let zd = cp.ref_thm(wh.zero_def, zd_s);
        let s3 = cp.sym(zd)?;
        cp.trans_chain(&[s1, s_rz, s2, s3])
    })?;

    // Helper for `and x x = x`, `or x 0 = x`, `or x x = x`, `xor x 0 = x`
    let prove_bw_id = |core: &mut Core,
                       op_const: u32,
                       bv_op: u32,
                       bv_unfold: Hash,
                       rhs_is_zero: bool,
                       prove_pointwise: &dyn Fn(&mut CombProof<'_>, TermId, TermId) -> Result<Step, CombError>|
     -> Result<Hash, CombError> {
        admit_factored_thm(core, register_detwasm_laws_sigs, |cp| {
            let b = cp.arena().ty_bool();
            let bb = cp.arena_mut().ty_fun(b, b);
            let bbb = cp.arena_mut().ty_fun(b, bb);
            let nat = ty_nat(cp.arena_mut());
            let bty = cp.arena_mut().ty_app(w.ty_id, Vec::new());
            let (vx, vy) = (cp.arena_mut().mk_fvar(0, bty), cp.arena_mut().mk_fvar(1, bty));
            let z = cp.arena_mut().mk_const0(w.zero);
            let nz = mk_nat_zero(cp.arena_mut());
            let op_c = cp.arena_mut().mk_const0(op_const);
            let bv_c = cp.arena_mut().mk_const0(bv_op);
            let of_c = cp.arena_mut().mk_const0(w.of_nat);
            let rep_c = cp.arena_mut().mk_const0(w.rep_id);
            let m = cp.arena_mut().mk_const0(w.mod_c);
            let bw_c = cp.arena_mut().mk_const0(C_NAT_BITWISE);
            let bit_c = cp.arena_mut().mk_const0(C_NAT_BIT_AT);
            let bits = mk_nat_numeral(cp.arena_mut(), u128::from(w.bits));
            let rx = cp.arena_mut().mk_app(rep_c, vx);
            let ry = cp.arena_mut().mk_app(rep_c, vy);
            let y_arg = if rhs_is_zero { z } else { vx };
            let second_nat = if rhs_is_zero { nz } else { rx };

            let u_s = {
                let lhs = mk_app2(cp.arena_mut(), bv_c, vx, vy);
                let bw_t = mk_bw_app(cp.arena_mut(), op_c, bits, rx, ry);
                let rhs = cp.arena_mut().mk_app(of_c, bw_t);
                cp.arena_mut().mk_eq_typed(bty, lhs, rhs)
            };
            let s1 = cp.use_lemma(bv_unfold, u_s, vec![], vec![(1, bty, y_arg)])?;

            let s_norm = if rhs_is_zero {
                let rep_z = cp.arena_mut().mk_app(rep_c, z);
                let rz_s = cp.arena_mut().mk_eq_typed(nat, rep_z, nz);
                let rz = cp.ref_thm(wh.rep_zero, rz_s);
                let bw_op_bits = mk_app2(cp.arena_mut(), bw_c, op_c, bits);
                let r_rx = cp.refl(rx)?;
                let bw_rz = cp.app2_eq(bw_op_bits, r_rx, rz)?;
                Some(cp.app_eq(of_c, bw_rz)?)
            } else {
                None
            };

            let vi = cp.arena_mut().mk_fvar(10, nat);
            let pw = prove_pointwise(cp, rx, vi)?;
            let fa_pw = cp.forall_intro(l, 10, nat, pw)?;

            let pl_s = {
                let (vop, vw, va, vb) = (
                    cp.arena_mut().mk_fvar(0, bbb),
                    cp.arena_mut().mk_fvar(1, nat),
                    cp.arena_mut().mk_fvar(2, nat),
                    cp.arena_mut().mk_fvar(3, nat),
                );
                let hyp_b = {
                    let b1 = mk_app2(cp.arena_mut(), bit_c, va, vi);
                    let b2 = mk_app2(cp.arena_mut(), bit_c, vb, vi);
                    let op_ab = mk_app2(cp.arena_mut(), vop, b1, b2);
                    cp.arena_mut().mk_eq_typed(b, op_ab, b1)
                };
                let hyp = mk_c_forall(cp.arena_mut(), 10, nat, hyp_b);
                let bw_t = mk_bw_app(cp.arena_mut(), vop, vw, va, vb);
                let p2w = mk_nat_pow2(cp.arena_mut(), vw);
                let mod_t = mk_nat_mod(cp.arena_mut(), va, p2w);
                let concl = cp.arena_mut().mk_eq_typed(nat, bw_t, mod_t);
                mk_c_imp(cp.arena_mut(), hyp, concl)
            };
            let imp = cp.use_lemma(
                nat_bitwise_proj_l,
                pl_s,
                vec![],
                vec![
                    (0, bbb, op_c),
                    (1, nat, bits),
                    (2, nat, rx),
                    (3, nat, second_nat),
                ],
            )?;
            let bw_mod = cp.mp(l, imp, fa_pw)?;

            let p2_bits = mk_nat_pow2(cp.arena_mut(), bits);
            let mod_def_s = cp.arena_mut().mk_eq_typed(nat, m, p2_bits);
            let m_eq_p2 = cp.ref_thm(wh.mod_def, mod_def_s);
            let p2_eq_m = cp.sym(m_eq_p2)?;
            let mod_c = cp.arena_mut().mk_const0(C_NAT_MOD);
            let r_rx = cp.refl(rx)?;
            let s_m = cp.app2_eq(mod_c, r_rx, p2_eq_m)?;
            let rx_lt_s = mk_nat_lt(cp.arena_mut(), rx, m);
            let rx_lt = cp.ref_thm(wh.rep_lt_mod, rx_lt_s);
            let mod_rx = cp.nat_mod_of_lt(na, rx, m, rx_lt)?;
            let bw_eq_rx = cp.trans_chain(&[bw_mod, s_m, mod_rx])?;
            let s_of = cp.app_eq(of_c, bw_eq_rx)?;
            let s_fin = ref_of_nat_rep(cp, vx)?;

            if let Some(sn) = s_norm {
                cp.trans_chain(&[s1, sn, s_of, s_fin])
            } else {
                cp.trans_chain(&[s1, s_of, s_fin])
            }
        })
    };

    // `and_self`: `AND x x = x`
    let and_self = prove_bw_id(core, C_AND, w.and, wh.and_unfold, false, &|cp, rx, vi| {
        let bit_c = cp.arena_mut().mk_const0(C_NAT_BIT_AT);
        let p = mk_app2(cp.arena_mut(), bit_c, rx, vi);
        let pp = mk_c_and(cp.arena_mut(), p, p);
        let a_pp = cp.assume(pp);
        let p_from_pp = cp.conj_l(l, a_pp)?;
        let a_p = cp.assume(p);
        let pp_from_p = cp.conj(l, a_p, a_p)?;
        Ok(cp.deduct(pp_from_p, p_from_pp))
    })?;

    // `or_zero_r`: `OR x ZERO = x`
    let or_zero_r = prove_bw_id(core, C_OR, w.or, wh.or_unfold, true, &|cp, rx, vi| {
        let b = cp.arena().ty_bool();
        let nat = ty_nat(cp.arena_mut());
        let nz = mk_nat_zero(cp.arena_mut());
        let cf = mk_c_false(cp.arena_mut());
        let bit_c = cp.arena_mut().mk_const0(C_NAT_BIT_AT);
        let or_c = cp.arena_mut().mk_const0(C_OR);
        let p = mk_app2(cp.arena_mut(), bit_c, rx, vi);
        let bit0_s = {
            let v1 = cp.arena_mut().mk_fvar(1, nat);
            let b01 = mk_app2(cp.arena_mut(), bit_c, nz, v1);
            cp.arena_mut().mk_eq_typed(b, b01, cf)
        };
        let bit0_eq = cp.use_lemma(nat_bit_at_zero, bit0_s, vec![], vec![(1, nat, vi)])?;
        let r_p = cp.refl(p)?;
        let s1 = cp.app2_eq(or_c, r_p, bit0_eq)?;
        let pf = mk_c_or(cp.arena_mut(), p, cf);
        let a_pf = cp.assume(pf);
        let a_p1 = cp.assume(p);
        let imp_p = cp.disch(l, p, a_p1)?;
        let a_f = cp.assume(cf);
        let p_from_f = cp.false_elim(l, a_f, p)?;
        let imp_f = cp.disch(l, cf, p_from_f)?;
        let p_from_pf = cp.or_elim(l, a_pf, imp_p, imp_f)?;
        let a_p2 = cp.assume(p);
        let pf_from_p = cp.or_intro_l(l, a_p2, cf)?;
        let s2 = cp.deduct(pf_from_p, p_from_pf);
        cp.trans(s1, s2)
    })?;

    // `or_self`: `OR x x = x`
    let or_self = prove_bw_id(core, C_OR, w.or, wh.or_unfold, false, &|cp, rx, vi| {
        let bit_c = cp.arena_mut().mk_const0(C_NAT_BIT_AT);
        let p = mk_app2(cp.arena_mut(), bit_c, rx, vi);
        let pp = mk_c_or(cp.arena_mut(), p, p);
        let a_pp = cp.assume(pp);
        let a_p1 = cp.assume(p);
        let id_p = cp.disch(l, p, a_p1)?;
        let p_from_pp = cp.or_elim(l, a_pp, id_p, id_p)?;
        let a_p2 = cp.assume(p);
        let pp_from_p = cp.or_intro_l(l, a_p2, p)?;
        Ok(cp.deduct(pp_from_p, p_from_pp))
    })?;

    // `xor_zero_r`: `XOR x ZERO = x`
    let xor_zero_r = prove_bw_id(core, C_BOOL_XOR, w.xor, wh.xor_unfold, true, &|cp, rx, vi| {
        let b = cp.arena().ty_bool();
        let nat = ty_nat(cp.arena_mut());
        let nz = mk_nat_zero(cp.arena_mut());
        let cf = mk_c_false(cp.arena_mut());
        let bit_c = cp.arena_mut().mk_const0(C_NAT_BIT_AT);
        let bxor_c = cp.arena_mut().mk_const0(C_BOOL_XOR);
        let p = mk_app2(cp.arena_mut(), bit_c, rx, vi);
        let bit0_s = {
            let v1 = cp.arena_mut().mk_fvar(1, nat);
            let b01 = mk_app2(cp.arena_mut(), bit_c, nz, v1);
            cp.arena_mut().mk_eq_typed(b, b01, cf)
        };
        let bit0_eq = cp.use_lemma(nat_bit_at_zero, bit0_s, vec![], vec![(1, nat, vi)])?;
        let r_p = cp.refl(p)?;
        let s1 = cp.app2_eq(bxor_c, r_p, bit0_eq)?;
        let bx_u_s = {
            let (vp, vq) = (cp.arena_mut().mk_fvar(0, b), cp.arena_mut().mk_fvar(1, b));
            let lhs = mk_app2(cp.arena_mut(), bxor_c, vp, vq);
            let eq_pq = cp.arena_mut().mk_eq_typed(b, vp, vq);
            let rhs = mk_c_not(cp.arena_mut(), eq_pq);
            cp.arena_mut().mk_eq_typed(b, lhs, rhs)
        };
        let s2 = cp.use_lemma(bv.bool_xor_unfold, bx_u_s, vec![], vec![(0, b, p), (1, b, cf)])?;
        let pf_eq = cp.arena_mut().mk_eq_typed(b, p, cf);
        let not_pf = mk_c_not(cp.arena_mut(), pf_eq);
        let a_p = cp.assume(p);
        let a_eq = cp.assume(pf_eq);
        let ff = cp.eq_mp(a_eq, a_p)?;
        let not_pf_from_p = cp.not_intro(l, pf_eq, ff)?;
        let a_npf = cp.assume(not_pf);
        let em = cp.excluded_middle(l, p);
        let a_p2 = cp.assume(p);
        let br_t = cp.disch(l, p, a_p2)?;
        let np_tm = mk_c_not(cp.arena_mut(), p);
        let a_np = cp.assume(np_tm);
        let p_eq_f = cp.not_to_eq_false(l, a_np)?;
        let ff2 = cp.not_elim(l, a_npf, p_eq_f)?;
        let p_from_ff2 = cp.false_elim(l, ff2, p)?;
        let br_f = cp.disch(l, np_tm, p_from_ff2)?;
        let p_from_npf = cp.or_elim(l, em, br_t, br_f)?;
        let s3 = cp.deduct(not_pf_from_p, p_from_npf);
        cp.trans_chain(&[s1, s2, s3])
    })?;

    // `add_neg_l`: `ADD (NEG x) x = ZERO`
    let add_neg_l = admit_factored_thm(core, register_detwasm_laws_sigs, |cp| {
        let bty = cp.arena_mut().ty_app(w.ty_id, Vec::new());
        let vx = cp.arena_mut().mk_fvar(0, bty);
        let z = cp.arena_mut().mk_const0(w.zero);
        let neg_c = cp.arena_mut().mk_const0(w.neg);
        let sub_c = cp.arena_mut().mk_const0(w.sub);
        let add_c = cp.arena_mut().mk_const0(w.add);
        let neg_x = cp.arena_mut().mk_app(neg_c, vx);
        let sub_zx = mk_app2(cp.arena_mut(), sub_c, z, vx);
        let nu_s = cp.arena_mut().mk_eq_typed(bty, neg_x, sub_zx);
        let nu = cp.ref_thm(neg_unfold, nu_s);
        let r_vx = cp.refl(vx)?;
        let s1 = cp.app2_eq(add_c, nu, r_vx)?;
        let s2 = ref_add_sub_cancel(cp, z, vx)?;
        cp.trans(s1, s2)
    })?;

    // `add_neg_r`: `ADD x (NEG x) = ZERO`
    let add_neg_r = admit_factored_thm(core, register_detwasm_laws_sigs, |cp| {
        let bty = cp.arena_mut().ty_app(w.ty_id, Vec::new());
        let vx = cp.arena_mut().mk_fvar(0, bty);
        let z = cp.arena_mut().mk_const0(w.zero);
        let neg_c = cp.arena_mut().mk_const0(w.neg);
        let add_c = cp.arena_mut().mk_const0(w.add);
        let nx = cp.arena_mut().mk_app(neg_c, vx);
        let s1 = ref_add_comm(cp, vx, nx)?;
        let lhs = mk_app2(cp.arena_mut(), add_c, nx, vx);
        let anl_s = cp.arena_mut().mk_eq_typed(bty, lhs, z);
        let s2 = cp.ref_thm(add_neg_l, anl_s);
        cp.trans(s1, s2)
    })?;

    // `sub_eq_add_neg`: `SUB x y = ADD x (NEG y)`
    let sub_eq_add_neg = admit_factored_thm(core, register_detwasm_laws_sigs, |cp| {
        let bty = cp.arena_mut().ty_app(w.ty_id, Vec::new());
        let (vx, vy) = (cp.arena_mut().mk_fvar(0, bty), cp.arena_mut().mk_fvar(1, bty));
        let z = cp.arena_mut().mk_const0(w.zero);
        let neg_c = cp.arena_mut().mk_const0(w.neg);
        let add_c = cp.arena_mut().mk_const0(w.add);
        let sub_c = cp.arena_mut().mk_const0(w.sub);
        let ny = cp.arena_mut().mk_app(neg_c, vy);
        let x_ny = mk_app2(cp.arena_mut(), add_c, vx, ny);

        let sac = ref_sub_add_cancel(cp, x_ny, vy)?;
        let s1 = cp.sym(sac)?;
        let assoc = ref_add_assoc(cp, vx, ny, vy)?;
        let r_vy = cp.refl(vy)?;
        let s2 = cp.app2_eq(sub_c, assoc, r_vy)?;
        let anl_s = {
            let v0 = cp.arena_mut().mk_fvar(0, bty);
            let n0 = cp.arena_mut().mk_app(neg_c, v0);
            let lhs = mk_app2(cp.arena_mut(), add_c, n0, v0);
            cp.arena_mut().mk_eq_typed(bty, lhs, z)
        };
        let anl_y = cp.use_lemma(add_neg_l, anl_s, vec![], vec![(0, bty, vy)])?;
        let r_vx = cp.refl(vx)?;
        let x_anl = cp.app2_eq(add_c, r_vx, anl_y)?;
        let s3 = cp.app2_eq(sub_c, x_anl, r_vy)?;
        let azr = ref_add_zero_r(cp, vx)?;
        let s4 = cp.app2_eq(sub_c, azr, r_vy)?;
        let fwd = cp.trans_chain(&[s1, s2, s3, s4])?;
        cp.sym(fwd)
    })?;

    // `mul_distrib_l`: `MUL x (ADD y z) = ADD (MUL x y) (MUL x z)`
    let mul_distrib_l = admit_factored_thm(core, register_detwasm_laws_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let bty = cp.arena_mut().ty_app(w.ty_id, Vec::new());
        let (vx, vy, vz) = (
            cp.arena_mut().mk_fvar(0, bty),
            cp.arena_mut().mk_fvar(1, bty),
            cp.arena_mut().mk_fvar(2, bty),
        );
        let nz = mk_nat_zero(cp.arena_mut());
        let m = cp.arena_mut().mk_const0(w.mod_c);
        let add_c = cp.arena_mut().mk_const0(w.add);
        let mul_c = cp.arena_mut().mk_const0(w.mul);
        let of_c = cp.arena_mut().mk_const0(w.of_nat);
        let rep_c = cp.arena_mut().mk_const0(w.rep_id);
        let nadd_c = cp.arena_mut().mk_const0(C_NAT_ADD);
        let nmul_c = cp.arena_mut().mk_const0(C_NAT_MUL);
        let nmod_c = cp.arena_mut().mk_const0(C_NAT_MOD);

        let rx = cp.arena_mut().mk_app(rep_c, vx);
        let ry = cp.arena_mut().mk_app(rep_c, vy);
        let rz = cp.arena_mut().mk_app(rep_c, vz);
        let ayz = mk_app2(cp.arena_mut(), add_c, vy, vz);
        let mxy = mk_app2(cp.arena_mut(), mul_c, vx, vy);
        let mxz = mk_app2(cp.arena_mut(), mul_c, vx, vz);

        let pos_s = mk_nat_lt(cp.arena_mut(), nz, m);
        let th_pos = cp.ref_thm(wh.mod_pos, pos_s);

        let add_u_s = {
            let lhs = mk_app2(cp.arena_mut(), add_c, vx, vy);
            let sum = mk_nat_add(cp.arena_mut(), rx, ry);
            let rhs = cp.arena_mut().mk_app(of_c, sum);
            cp.arena_mut().mk_eq_typed(bty, lhs, rhs)
        };
        let mul_u_s = {
            let lhs = mk_app2(cp.arena_mut(), mul_c, vx, vy);
            let prod = mk_nat_mul(cp.arena_mut(), rx, ry);
            let rhs = cp.arena_mut().mk_app(of_c, prod);
            cp.arena_mut().mk_eq_typed(bty, lhs, rhs)
        };

        let u_lhs = cp.use_lemma(wh.mul_unfold, mul_u_s, vec![], vec![(1, bty, ayz)])?;
        let u_ayz = cp.use_lemma(wh.add_unfold, add_u_s, vec![], vec![(0, bty, vy), (1, bty, vz)])?;
        let ry_rz = mk_nat_add(cp.arena_mut(), ry, rz);
        let rep_u_ayz = cp.app_eq(rep_c, u_ayz)?;
        let r_of_ryz = ref_rep_of_nat(cp, ry_rz)?;
        let rep_ayz = cp.trans(rep_u_ayz, r_of_ryz)?;
        let r_rx = cp.refl(rx)?;
        let lhs_mul_eq = cp.app2_eq(nmul_c, r_rx, rep_ayz)?;
        let lhs_of_eq = cp.app_eq(of_c, lhs_mul_eq)?;
        let lhs_to_of = cp.trans(u_lhs, lhs_of_eq)?;

        let u_rhs = cp.use_lemma(wh.add_unfold, add_u_s, vec![], vec![(0, bty, mxy), (1, bty, mxz)])?;
        let u_xy = cp.ref_thm(wh.mul_unfold, mul_u_s);
        let u_xz = cp.use_lemma(wh.mul_unfold, mul_u_s, vec![], vec![(1, bty, vz)])?;
        let rx_ry = mk_nat_mul(cp.arena_mut(), rx, ry);
        let rx_rz = mk_nat_mul(cp.arena_mut(), rx, rz);
        let rep_u_xy = cp.app_eq(rep_c, u_xy)?;
        let r_of_xy = ref_rep_of_nat(cp, rx_ry)?;
        let rep_xy = cp.trans(rep_u_xy, r_of_xy)?;
        let rep_u_xz = cp.app_eq(rep_c, u_xz)?;
        let r_of_xz = ref_rep_of_nat(cp, rx_rz)?;
        let rep_xz = cp.trans(rep_u_xz, r_of_xz)?;
        let rhs_add_eq = cp.app2_eq(nadd_c, rep_xy, rep_xz)?;
        let rhs_of_eq = cp.app_eq(of_c, rhs_add_eq)?;
        let rhs_to_of = cp.trans(u_rhs, rhs_of_eq)?;

        let m_ryz = mk_nat_mod(cp.arena_mut(), ry_rz, m);
        let mod_mod_s = {
            let (v0, v1) = (cp.arena_mut().mk_fvar(0, nat), cp.arena_mut().mk_fvar(1, nat));
            let hp = mk_nat_lt(cp.arena_mut(), nz, v1);
            let m0 = mk_nat_mod(cp.arena_mut(), v0, v1);
            let mm0 = mk_nat_mod(cp.arena_mut(), m0, v1);
            let eq = cp.arena_mut().mk_eq_typed(nat, mm0, m0);
            mk_c_imp(cp.arena_mut(), hp, eq)
        };
        let mm_imp = cp.use_lemma(
            bv.nat_mod_mod,
            mod_mod_s,
            vec![],
            vec![(0, nat, ry_rz), (1, nat, m)],
        )?;
        let mm_ryz = cp.mp(l, mm_imp, th_pos)?;
        let r_m = cp.refl(m)?;
        let comm1 = cp.nat_mul_comm(na, rx, m_ryz);
        let c1 = cp.app2_eq(nmod_c, comm1, r_m)?;
        let c2 = cp.nat_mod_mul_compat(na, m, m_ryz, ry_rz, rx, th_pos, mm_ryz)?;
        let dist = cp.nat_mul_distrib_l(na, ry, rz, rx);
        let c3 = cp.app2_eq(nmod_c, dist, r_m)?;
        let cm_xy = cp.nat_mul_comm(na, ry, rx);
        let cm_xz = cp.nat_mul_comm(na, rz, rx);
        let sum_cm = cp.app2_eq(nadd_c, cm_xy, cm_xz)?;
        let c4 = cp.app2_eq(nmod_c, sum_cm, r_m)?;
        let mod_lhs = cp.trans_chain(&[c1, c2, c3, c4])?;

        let m_xz = mk_nat_mod(cp.arena_mut(), rx_rz, m);
        let r1 = ref_nat_mod_add_l(cp, bv, rx_ry, m_xz, m, th_pos)?;
        let r2 = ref_nat_mod_add_r(cp, bv, rx_ry, rx_rz, m, th_pos)?;
        let mod_rhs = cp.trans(r1, r2)?;

        let mod_rhs_sym = cp.sym(mod_rhs)?;
        let mod_eq = cp.trans(mod_lhs, mod_rhs_sym)?;
        let mid = ref_of_nat_eq_from_mod(cp, w, wh, mod_eq)?;
        let rhs_sym = cp.sym(rhs_to_of)?;
        cp.trans_chain(&[lhs_to_of, mid, rhs_sym])
    })?;

    // `mul_distrib_r`: `MUL (ADD x y) z = ADD (MUL x z) (MUL y z)`
    let mul_distrib_r = admit_factored_thm(core, register_detwasm_laws_sigs, |cp| {
        let bty = cp.arena_mut().ty_app(w.ty_id, Vec::new());
        let (vx, vy, vz) = (
            cp.arena_mut().mk_fvar(0, bty),
            cp.arena_mut().mk_fvar(1, bty),
            cp.arena_mut().mk_fvar(2, bty),
        );
        let add_c = cp.arena_mut().mk_const0(w.add);
        let mul_c = cp.arena_mut().mk_const0(w.mul);
        let axy = mk_app2(cp.arena_mut(), add_c, vx, vy);
        let s1 = ref_mul_comm(cp, axy, vz)?;
        let dl_s = {
            let ayz = mk_app2(cp.arena_mut(), add_c, vy, vz);
            let lhs = mk_app2(cp.arena_mut(), mul_c, vx, ayz);
            let mxy = mk_app2(cp.arena_mut(), mul_c, vx, vy);
            let mxz = mk_app2(cp.arena_mut(), mul_c, vx, vz);
            let rhs = mk_app2(cp.arena_mut(), add_c, mxy, mxz);
            cp.arena_mut().mk_eq_typed(bty, lhs, rhs)
        };
        let s2 = cp.use_lemma(
            mul_distrib_l,
            dl_s,
            vec![],
            vec![(0, bty, vz), (1, bty, vx), (2, bty, vy)],
        )?;
        let cm1 = ref_mul_comm(cp, vz, vx)?;
        let cm2 = ref_mul_comm(cp, vz, vy)?;
        let s3 = cp.app2_eq(add_c, cm1, cm2)?;
        cp.trans_chain(&[s1, s2, s3])
    })?;

    // Bundle 1: `alu_identity_bundle`
    let alu_identity_bundle = admit_factored_thm(core, register_detwasm_laws_sigs, |cp| {
        let bty = cp.arena_mut().ty_app(w.ty_id, Vec::new());
        let vx = cp.arena_mut().mk_fvar(0, bty);
        let z = cp.arena_mut().mk_const0(w.zero);
        let one = cp.arena_mut().mk_const0(w.one);
        let (add_c, sub_c, mul_c, xor_c, and_c, or_c) = (
            cp.arena_mut().mk_const0(w.add),
            cp.arena_mut().mk_const0(w.sub),
            cp.arena_mut().mk_const0(w.mul),
            cp.arena_mut().mk_const0(w.xor),
            cp.arena_mut().mk_const0(w.and),
            cp.arena_mut().mk_const0(w.or),
        );
        let e1 = mk_app2(cp.arena_mut(), add_c, vx, z);
        let s1 = cp.arena_mut().mk_eq_typed(bty, e1, vx);
        let r1 = cp.ref_thm(wh.add_zero_r, s1);
        let t1 = cp.forall_intro(l, 0, bty, r1)?;

        let e2 = mk_app2(cp.arena_mut(), sub_c, vx, z);
        let s2 = cp.arena_mut().mk_eq_typed(bty, e2, vx);
        let r2 = cp.ref_thm(sub_zero_r, s2);
        let t2 = cp.forall_intro(l, 0, bty, r2)?;

        let e3 = mk_app2(cp.arena_mut(), mul_c, vx, one);
        let s3 = cp.arena_mut().mk_eq_typed(bty, e3, vx);
        let r3 = cp.ref_thm(wh.mul_one_r, s3);
        let t3 = cp.forall_intro(l, 0, bty, r3)?;

        let e4 = mk_app2(cp.arena_mut(), xor_c, vx, vx);
        let s4 = cp.arena_mut().mk_eq_typed(bty, e4, z);
        let r4 = cp.ref_thm(xor_self, s4);
        let t4 = cp.forall_intro(l, 0, bty, r4)?;

        let e5 = mk_app2(cp.arena_mut(), and_c, vx, vx);
        let s5 = cp.arena_mut().mk_eq_typed(bty, e5, vx);
        let r5 = cp.ref_thm(and_self, s5);
        let t5 = cp.forall_intro(l, 0, bty, r5)?;

        let e6 = mk_app2(cp.arena_mut(), or_c, vx, z);
        let s6 = cp.arena_mut().mk_eq_typed(bty, e6, vx);
        let r6 = cp.ref_thm(or_zero_r, s6);
        let t6 = cp.forall_intro(l, 0, bty, r6)?;

        let c56 = cp.conj(l, t5, t6)?;
        let c456 = cp.conj(l, t4, c56)?;
        let c3456 = cp.conj(l, t3, c456)?;
        let c23456 = cp.conj(l, t2, c3456)?;
        cp.conj(l, t1, c23456)
    })?;

    // Bundle 2: `ring_arith_bundle`
    let ring_arith_bundle = admit_factored_thm(core, register_detwasm_laws_sigs, |cp| {
        let bty = cp.arena_mut().ty_app(w.ty_id, Vec::new());
        let (vx, vy, vz) = (
            cp.arena_mut().mk_fvar(0, bty),
            cp.arena_mut().mk_fvar(1, bty),
            cp.arena_mut().mk_fvar(2, bty),
        );
        let z = cp.arena_mut().mk_const0(w.zero);
        let neg_c = cp.arena_mut().mk_const0(w.neg);
        let add_c = cp.arena_mut().mk_const0(w.add);
        let mul_c = cp.arena_mut().mk_const0(w.mul);

        let ac = ref_add_comm(cp, vx, vy)?;
        let r1 = cp.forall_intro_many(l, &[(0, bty), (1, bty)], ac)?;
        let aa = ref_add_assoc(cp, vx, vy, vz)?;
        let r2 = cp.forall_intro_many(l, &[(0, bty), (1, bty), (2, bty)], aa)?;
        let az = ref_add_zero_r(cp, vx)?;
        let r3 = cp.forall_intro(l, 0, bty, az)?;

        let neg_x = cp.arena_mut().mk_app(neg_c, vx);
        let x_nx = mk_app2(cp.arena_mut(), add_c, vx, neg_x);
        let s4 = cp.arena_mut().mk_eq_typed(bty, x_nx, z);
        let anr = cp.ref_thm(add_neg_r, s4);
        let r4 = cp.forall_intro(l, 0, bty, anr)?;

        let mc = ref_mul_comm(cp, vx, vy)?;
        let r5 = cp.forall_intro_many(l, &[(0, bty), (1, bty)], mc)?;

        let ma_s = {
            let l1 = mk_app2(cp.arena_mut(), mul_c, vx, vy);
            let lhs = mk_app2(cp.arena_mut(), mul_c, l1, vz);
            let r1_t = mk_app2(cp.arena_mut(), mul_c, vy, vz);
            let rhs = mk_app2(cp.arena_mut(), mul_c, vx, r1_t);
            cp.arena_mut().mk_eq_typed(bty, lhs, rhs)
        };
        let ma = cp.ref_thm(wh.mul_assoc, ma_s);
        let r6 = cp.forall_intro_many(l, &[(0, bty), (1, bty), (2, bty)], ma)?;

        let mo = ref_mul_one_r(cp, vx)?;
        let r7 = cp.forall_intro(l, 0, bty, mo)?;

        let mz_lhs = mk_app2(cp.arena_mut(), mul_c, vx, z);
        let mz_s = cp.arena_mut().mk_eq_typed(bty, mz_lhs, z);
        let mz = cp.ref_thm(mul_zero_r, mz_s);
        let r8 = cp.forall_intro(l, 0, bty, mz)?;

        let dl_s = {
            let ayz = mk_app2(cp.arena_mut(), add_c, vy, vz);
            let lhs = mk_app2(cp.arena_mut(), mul_c, vx, ayz);
            let mxy = mk_app2(cp.arena_mut(), mul_c, vx, vy);
            let mxz = mk_app2(cp.arena_mut(), mul_c, vx, vz);
            let rhs = mk_app2(cp.arena_mut(), add_c, mxy, mxz);
            cp.arena_mut().mk_eq_typed(bty, lhs, rhs)
        };
        let dl = cp.ref_thm(mul_distrib_l, dl_s);
        let r9 = cp.forall_intro_many(l, &[(0, bty), (1, bty), (2, bty)], dl)?;

        let dr_s = {
            let axy = mk_app2(cp.arena_mut(), add_c, vx, vy);
            let lhs = mk_app2(cp.arena_mut(), mul_c, axy, vz);
            let mxz = mk_app2(cp.arena_mut(), mul_c, vx, vz);
            let myz = mk_app2(cp.arena_mut(), mul_c, vy, vz);
            let rhs = mk_app2(cp.arena_mut(), add_c, mxz, myz);
            cp.arena_mut().mk_eq_typed(bty, lhs, rhs)
        };
        let dr = cp.ref_thm(mul_distrib_r, dr_s);
        let r10 = cp.forall_intro_many(l, &[(0, bty), (1, bty), (2, bty)], dr)?;

        let mut acc = r10;
        for step in [r9, r8, r7, r6, r5, r4, r3, r2, r1] {
            acc = cp.conj(l, step, acc)?;
        }
        Ok(acc)
    })?;

    Ok(BvAluRingHashes {
        neg_def,
        neg_unfold,
        add_zero_r: wh.add_zero_r,
        add_zero_l,
        sub_zero_r,
        sub_self,
        mul_one_r: wh.mul_one_r,
        mul_one_l,
        mul_zero_r,
        mul_zero_l,
        xor_self,
        xor_zero_r,
        and_self,
        and_zero_r,
        or_zero_r,
        or_self,
        alu_identity_bundle,
        add_comm: wh.add_comm,
        add_assoc: wh.add_assoc,
        add_neg_r,
        add_neg_l,
        sub_eq_add_neg,
        sub_add_cancel: wh.sub_add_cancel,
        add_sub_cancel: wh.add_sub_cancel,
        mul_comm: wh.mul_comm,
        mul_assoc: wh.mul_assoc,
        mul_distrib_l,
        mul_distrib_r,
        ring_arith_bundle,
    })
}

// ============================================================================
// Term Constructors for DetWasm Values, Outcomes & VM State
// ============================================================================

pub fn mk_wval_i32(a: &mut HolArena, v: TermId) -> TermId {
    let c = a.mk_const0(C_WVAL_I32);
    a.mk_app(c, v)
}

pub fn mk_wval_i64(a: &mut HolArena, v: TermId) -> TermId {
    let c = a.mk_const0(C_WVAL_I64);
    a.mk_app(c, v)
}

pub fn mk_wval_type(a: &mut HolArena, v: TermId) -> TermId {
    let c = a.mk_const0(C_WVAL_TYPE);
    a.mk_app(c, v)
}

pub fn mk_wout_ok(a: &mut HolArena, v: TermId) -> TermId {
    let c = a.mk_const0(C_WOUT_OK);
    a.mk_app(c, v)
}

pub fn mk_wout_trap(a: &mut HolArena, code: TermId) -> TermId {
    let c = a.mk_const0(C_WOUT_TRAP);
    a.mk_app(c, code)
}

pub fn mk_wout_oof(a: &mut HolArena) -> TermId {
    a.mk_const0(C_WOUT_OOF)
}

pub fn mk_wout_is_ok(a: &mut HolArena, o: TermId) -> TermId {
    let c = a.mk_const0(C_WOUT_IS_OK);
    a.mk_app(c, o)
}

pub fn mk_wout_seq(a: &mut HolArena, o: TermId, f: TermId) -> TermId {
    let c = a.mk_const0(C_WOUT_SEQ);
    mk_app2(a, c, o, f)
}

pub fn mk_dw_state(
    a: &mut HolArena,
    pc: TermId,
    stack: TermId,
    mem: TermId,
    halted: TermId,
    fuel: TermId,
) -> TermId {
    let c = a.mk_const0(C_MK_DW_STATE);
    mk_app_many(a, c, &[pc, stack, mem, halted, fuel])
}

pub fn mk_dw_pc(a: &mut HolArena, s: TermId) -> TermId {
    let c = a.mk_const0(C_DW_PC);
    a.mk_app(c, s)
}

pub fn mk_dw_stack(a: &mut HolArena, s: TermId) -> TermId {
    let c = a.mk_const0(C_DW_STACK);
    a.mk_app(c, s)
}

pub fn mk_dw_mem(a: &mut HolArena, s: TermId) -> TermId {
    let c = a.mk_const0(C_DW_MEM);
    a.mk_app(c, s)
}

pub fn mk_dw_halted(a: &mut HolArena, s: TermId) -> TermId {
    let c = a.mk_const0(C_DW_HALTED);
    a.mk_app(c, s)
}

pub fn mk_dw_fuel(a: &mut HolArena, s: TermId) -> TermId {
    let c = a.mk_const0(C_DW_FUEL);
    a.mk_app(c, s)
}

pub fn mk_dw_is_halted(a: &mut HolArena, s: TermId) -> TermId {
    let c = a.mk_const0(C_DW_IS_HALTED);
    a.mk_app(c, s)
}

pub fn mk_dw_run(a: &mut HolArena, step: TermId, s: TermId, fuel: TermId) -> TermId {
    let c = a.mk_const0(C_DW_RUN);
    mk_app3(a, c, step, s, fuel)
}

pub fn mk_dw_result(a: &mut HolArena, s: TermId) -> TermId {
    let c = a.mk_const0(C_DW_RESULT);
    a.mk_app(c, s)
}

#[allow(clippy::too_many_arguments)]
pub fn mk_dw_eval(
    a: &mut HolArena,
    prog_ty: TypeId,
    inp_ty: TypeId,
    prog: TermId,
    init: TermId,
    step: TermId,
    inp: TermId,
    fuel: TermId,
) -> TermId {
    let c = a.mk_const(C_DW_EVAL, vec![prog_ty, inp_ty]);
    mk_app_many(a, c, &[prog, init, step, inp, fuel])
}

pub fn mk_dw_fuel_lt(a: &mut HolArena, s1: TermId, s2: TermId) -> TermId {
    let c = a.mk_const0(C_DW_FUEL_LT);
    mk_app2(a, c, s1, s2)
}

// ============================================================================
// Helpers for Sum & Option Elimination
// ============================================================================

#[allow(clippy::too_many_arguments)]
fn ref_sum_case_inl(
    cp: &mut CombProof<'_>,
    pc: &ProofCombinatorHashes,
    lt: TypeId,
    rt: TypeId,
    res: TypeId,
    x: TermId,
    fl: TermId,
    fr: TermId,
) -> Result<Step, CombError> {
    let tv0 = cp.arena_mut().ty_var(0);
    let tv1 = cp.arena_mut().ty_var(1);
    let tv2 = cp.arena_mut().ty_var(2);
    let fl_ty = cp.arena_mut().ty_fun(tv0, tv2);
    let fr_ty = cp.arena_mut().ty_fun(tv1, tv2);
    let vx = cp.arena_mut().mk_fvar(0, tv0);
    let vfl = cp.arena_mut().mk_fvar(1, fl_ty);
    let vfr = cp.arena_mut().mk_fvar(2, fr_ty);
    let ix = mk_inl(cp.arena_mut(), tv0, tv1, vx);
    let lhs = mk_sum_case(cp.arena_mut(), tv0, tv1, tv2, ix, vfl, vfr);
    let rhs = cp.arena_mut().mk_app(vfl, vx);
    let s = cp.arena_mut().mk_eq_typed(tv2, lhs, rhs);
    let fl_inst_ty = cp.arena_mut().ty_fun(lt, res);
    let fr_inst_ty = cp.arena_mut().ty_fun(rt, res);
    cp.use_lemma(
        pc.sum_case_inl,
        s,
        vec![(0, lt), (1, rt), (2, res)],
        vec![(0, lt, x), (1, fl_inst_ty, fl), (2, fr_inst_ty, fr)],
    )
}

#[allow(clippy::too_many_arguments)]
fn ref_sum_case_inr(
    cp: &mut CombProof<'_>,
    pc: &ProofCombinatorHashes,
    lt: TypeId,
    rt: TypeId,
    res: TypeId,
    y: TermId,
    fl: TermId,
    fr: TermId,
) -> Result<Step, CombError> {
    let tv0 = cp.arena_mut().ty_var(0);
    let tv1 = cp.arena_mut().ty_var(1);
    let tv2 = cp.arena_mut().ty_var(2);
    let fl_ty = cp.arena_mut().ty_fun(tv0, tv2);
    let fr_ty = cp.arena_mut().ty_fun(tv1, tv2);
    let vy = cp.arena_mut().mk_fvar(0, tv1);
    let vfl = cp.arena_mut().mk_fvar(1, fl_ty);
    let vfr = cp.arena_mut().mk_fvar(2, fr_ty);
    let iy = mk_inr(cp.arena_mut(), tv0, tv1, vy);
    let lhs = mk_sum_case(cp.arena_mut(), tv0, tv1, tv2, iy, vfl, vfr);
    let rhs = cp.arena_mut().mk_app(vfr, vy);
    let s = cp.arena_mut().mk_eq_typed(tv2, lhs, rhs);
    let fl_inst_ty = cp.arena_mut().ty_fun(lt, res);
    let fr_inst_ty = cp.arena_mut().ty_fun(rt, res);
    cp.use_lemma(
        pc.sum_case_inr,
        s,
        vec![(0, lt), (1, rt), (2, res)],
        vec![(0, rt, y), (1, fl_inst_ty, fl), (2, fr_inst_ty, fr)],
    )
}

fn ref_sum_inl_inj(
    cp: &mut CombProof<'_>,
    pc: &ProofCombinatorHashes,
    lt: TypeId,
    rt: TypeId,
    a_tm: TermId,
    b_tm: TermId,
) -> Result<Step, CombError> {
    let tv0 = cp.arena_mut().ty_var(0);
    let tv1 = cp.arena_mut().ty_var(1);
    let s01 = ty_sum(cp.arena_mut(), tv0, tv1);
    let va = cp.arena_mut().mk_fvar(0, tv0);
    let vb = cp.arena_mut().mk_fvar(1, tv0);
    let ia = mk_inl(cp.arena_mut(), tv0, tv1, va);
    let ib = mk_inl(cp.arena_mut(), tv0, tv1, vb);
    let hyp = cp.arena_mut().mk_eq_typed(s01, ia, ib);
    let concl = cp.arena_mut().mk_eq_typed(tv0, va, vb);
    let s = mk_c_imp(cp.arena_mut(), hyp, concl);
    cp.use_lemma(
        pc.sum_inl_inj,
        s,
        vec![(0, lt), (1, rt)],
        vec![(0, lt, a_tm), (1, lt, b_tm)],
    )
}

fn ref_sum_inr_inj(
    cp: &mut CombProof<'_>,
    pc: &ProofCombinatorHashes,
    lt: TypeId,
    rt: TypeId,
    a_tm: TermId,
    b_tm: TermId,
) -> Result<Step, CombError> {
    let tv0 = cp.arena_mut().ty_var(0);
    let tv1 = cp.arena_mut().ty_var(1);
    let s01 = ty_sum(cp.arena_mut(), tv0, tv1);
    let va = cp.arena_mut().mk_fvar(0, tv1);
    let vb = cp.arena_mut().mk_fvar(1, tv1);
    let ia = mk_inr(cp.arena_mut(), tv0, tv1, va);
    let ib = mk_inr(cp.arena_mut(), tv0, tv1, vb);
    let hyp = cp.arena_mut().mk_eq_typed(s01, ia, ib);
    let concl = cp.arena_mut().mk_eq_typed(tv1, va, vb);
    let s = mk_c_imp(cp.arena_mut(), hyp, concl);
    cp.use_lemma(
        pc.sum_inr_inj,
        s,
        vec![(0, lt), (1, rt)],
        vec![(0, rt, a_tm), (1, rt, b_tm)],
    )
}

fn ref_sum_inl_neq_inr(
    cp: &mut CombProof<'_>,
    pc: &ProofCombinatorHashes,
    lt: TypeId,
    rt: TypeId,
    a_tm: TermId,
    b_tm: TermId,
) -> Result<Step, CombError> {
    let tv0 = cp.arena_mut().ty_var(0);
    let tv1 = cp.arena_mut().ty_var(1);
    let s01 = ty_sum(cp.arena_mut(), tv0, tv1);
    let va = cp.arena_mut().mk_fvar(0, tv0);
    let vb = cp.arena_mut().mk_fvar(1, tv1);
    let ia = mk_inl(cp.arena_mut(), tv0, tv1, va);
    let ib = mk_inr(cp.arena_mut(), tv0, tv1, vb);
    let eq = cp.arena_mut().mk_eq_typed(s01, ia, ib);
    let s = mk_c_not(cp.arena_mut(), eq);
    cp.use_lemma(
        pc.sum_inl_neq_inr,
        s,
        vec![(0, lt), (1, rt)],
        vec![(0, lt, a_tm), (1, rt, b_tm)],
    )
}

fn ref_sum_cases(
    cp: &mut CombProof<'_>,
    pc: &ProofCombinatorHashes,
    lt: TypeId,
    rt: TypeId,
    s_tm: TermId,
) -> Result<Step, CombError> {
    let tv0 = cp.arena_mut().ty_var(0);
    let tv1 = cp.arena_mut().ty_var(1);
    let s01 = ty_sum(cp.arena_mut(), tv0, tv1);
    let vs = cp.arena_mut().mk_fvar(0, s01);
    let va = cp.arena_mut().mk_fvar(1, tv0);
    let vb = cp.arena_mut().mk_fvar(2, tv1);
    let ia = mk_inl(cp.arena_mut(), tv0, tv1, va);
    let ib = mk_inr(cp.arena_mut(), tv0, tv1, vb);
    let eq_l = cp.arena_mut().mk_eq_typed(s01, vs, ia);
    let eq_r = cp.arena_mut().mk_eq_typed(s01, vs, ib);
    let ex_l = mk_c_exists(cp.arena_mut(), 1, tv0, eq_l);
    let ex_r = mk_c_exists(cp.arena_mut(), 2, tv1, eq_r);
    let s = mk_c_or(cp.arena_mut(), ex_l, ex_r);
    let slr = ty_sum(cp.arena_mut(), lt, rt);
    cp.use_lemma(pc.sum_cases, s, vec![(0, lt), (1, rt)], vec![(0, slr, s_tm)])
}

fn ref_opt_case_none(
    cp: &mut CombProof<'_>,
    pc: &ProofCombinatorHashes,
    elem: TypeId,
    res: TypeId,
    on_none: TermId,
    on_some: TermId,
) -> Result<Step, CombError> {
    let tv0 = cp.arena_mut().ty_var(0);
    let tv1 = cp.arena_mut().ty_var(1);
    let f0 = cp.arena_mut().ty_fun(tv0, tv1);
    let vn = cp.arena_mut().mk_fvar(0, tv1);
    let vs = cp.arena_mut().mk_fvar(1, f0);
    let none0 = mk_none(cp.arena_mut(), tv0);
    let lhs = mk_opt_case(cp.arena_mut(), tv0, tv1, none0, vn, vs);
    let s = cp.arena_mut().mk_eq_typed(tv1, lhs, vn);
    let f_inst = cp.arena_mut().ty_fun(elem, res);
    cp.use_lemma(
        pc.na.opt_case_none,
        s,
        vec![(0, elem), (1, res)],
        vec![(0, res, on_none), (1, f_inst, on_some)],
    )
}

fn ref_opt_case_some(
    cp: &mut CombProof<'_>,
    pc: &ProofCombinatorHashes,
    elem: TypeId,
    res: TypeId,
    x: TermId,
    on_none: TermId,
    on_some: TermId,
) -> Result<Step, CombError> {
    let tv0 = cp.arena_mut().ty_var(0);
    let tv1 = cp.arena_mut().ty_var(1);
    let f0 = cp.arena_mut().ty_fun(tv0, tv1);
    let vx = cp.arena_mut().mk_fvar(0, tv0);
    let vn = cp.arena_mut().mk_fvar(1, tv1);
    let vs = cp.arena_mut().mk_fvar(2, f0);
    let sx = mk_some(cp.arena_mut(), tv0, vx);
    let lhs = mk_opt_case(cp.arena_mut(), tv0, tv1, sx, vn, vs);
    let rhs = cp.arena_mut().mk_app(vs, vx);
    let s = cp.arena_mut().mk_eq_typed(tv1, lhs, rhs);
    let f_inst = cp.arena_mut().ty_fun(elem, res);
    cp.use_lemma(
        pc.na.opt_case_some,
        s,
        vec![(0, elem), (1, res)],
        vec![(0, elem, x), (1, res, on_none), (2, f_inst, on_some)],
    )
}

fn ref_opt_cases(
    cp: &mut CombProof<'_>,
    pc: &ProofCombinatorHashes,
    elem: TypeId,
    opt_tm: TermId,
) -> Result<Step, CombError> {
    let tv0 = cp.arena_mut().ty_var(0);
    let o0 = ty_option(cp.arena_mut(), tv0);
    let vo = cp.arena_mut().mk_fvar(0, o0);
    let vx = cp.arena_mut().mk_fvar(1, tv0);
    let none0 = mk_none(cp.arena_mut(), tv0);
    let sx = mk_some(cp.arena_mut(), tv0, vx);
    let eq_n = cp.arena_mut().mk_eq_typed(o0, vo, none0);
    let eq_s = cp.arena_mut().mk_eq_typed(o0, vo, sx);
    let ex_s = mk_c_exists(cp.arena_mut(), 1, tv0, eq_s);
    let s = mk_c_or(cp.arena_mut(), eq_n, ex_s);
    let o_inst = ty_option(cp.arena_mut(), elem);
    cp.use_lemma(pc.na.opt_cases, s, vec![(0, elem)], vec![(0, o_inst, opt_tm)])
}

/// Admits `WasmValType`, `WasmVal`, `WasmOutcome`, and Deliverable 4 (`OkIsOk`).
#[allow(clippy::type_complexity)]
struct ValOutcomePart {
    valtype_enum: EnumDefTypeHashes,
    wval_i32_def: Hash,
    wval_i32_unfold: Hash,
    wval_i64_def: Hash,
    wval_i64_unfold: Hash,
    wval_type_def: Hash,
    wval_type_unfold: Hash,
    wval_type_i32: Hash,
    wval_type_i64: Hash,
    wval_i32_inj: Hash,
    wval_i64_inj: Hash,
    wval_i32_neq_i64: Hash,
    wout_ok_def: Hash,
    wout_ok_unfold: Hash,
    wout_trap_def: Hash,
    wout_trap_unfold: Hash,
    wout_oof_def: Hash,
    wout_is_ok_def: Hash,
    wout_is_ok_unfold: Hash,
    wout_seq_def: Hash,
    wout_seq_unfold: Hash,
    wout_ok_is_ok: Hash,
    wout_ok_neq_oof: Hash,
    wout_ok_neq_trap: Hash,
    wout_ok_inj: Hash,
    wout_oof_not_ok: Hash,
    wout_trap_not_ok: Hash,
    wout_is_ok_exists: Hash,
    wout_seq_ok: Hash,
    wout_ok_compose_is_ok: Hash,
    wout_seq_det: Hash,
}

fn admit_val_and_outcome_laws(
    core: &mut Core,
    pc: &ProofCombinatorHashes,
) -> Result<ValOutcomePart, CombError> {
    let l = &pc.na.nl.logic;

    // WasmValType enum: WtI32 | WtI64
    let valtype_enum = admit_enum_def_type(
        core,
        pc,
        TY_WASM_VALTYPE,
        C_IS_WASM_VALTYPE_REP,
        C_ABS_WASM_VALTYPE,
        C_REP_WASM_VALTYPE,
        &[C_WT_I32, C_WT_I64],
        register_detwasm_laws_sigs,
    )?;

    // WasmVal constructors & classifier
    let wval_i32_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let (t32, t64) = (ty_bv32(a), ty_bv64(a));
        let vx = a.mk_fvar(0, t32);
        let body = mk_inl(a, t32, t64, vx);
        Ok(mk_lam(a, 0, t32, body))
    };
    let wval_i32_def =
        admit_def_const_safe(core, C_WVAL_I32, 0, register_detwasm_laws_sigs, wval_i32_rhs)?;
    let wval_i32_unfold = admit_unfold_safe(
        core,
        C_WVAL_I32,
        0,
        wval_i32_def,
        |a| vec![ty_bv32(a)],
        register_detwasm_laws_sigs,
        wval_i32_rhs,
    )?;

    let wval_i64_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let (t32, t64) = (ty_bv32(a), ty_bv64(a));
        let vx = a.mk_fvar(0, t64);
        let body = mk_inr(a, t32, t64, vx);
        Ok(mk_lam(a, 0, t64, body))
    };
    let wval_i64_def =
        admit_def_const_safe(core, C_WVAL_I64, 0, register_detwasm_laws_sigs, wval_i64_rhs)?;
    let wval_i64_unfold = admit_unfold_safe(
        core,
        C_WVAL_I64,
        0,
        wval_i64_def,
        |a| vec![ty_bv64(a)],
        register_detwasm_laws_sigs,
        wval_i64_rhs,
    )?;

    let wval_type_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let (t32, t64, vt, wv) = (
            ty_bv32(a),
            ty_bv64(a),
            ty_wasm_valtype(a),
            ty_wasm_val(a),
        );
        let vv = a.mk_fvar(0, wv);
        let wt32 = a.mk_const0(C_WT_I32);
        let wt64 = a.mk_const0(C_WT_I64);
        let fl = a.mk_abs(t32, wt32);
        let fr = a.mk_abs(t64, wt64);
        let body = mk_sum_case(a, t32, t64, vt, vv, fl, fr);
        Ok(mk_lam(a, 0, wv, body))
    };
    let wval_type_def =
        admit_def_const_safe(core, C_WVAL_TYPE, 0, register_detwasm_laws_sigs, wval_type_rhs)?;
    let wval_type_unfold = admit_unfold_safe(
        core,
        C_WVAL_TYPE,
        0,
        wval_type_def,
        |a| vec![ty_wasm_val(a)],
        register_detwasm_laws_sigs,
        wval_type_rhs,
    )?;

    // `wval_type_i32`: `WVAL_TYPE (WVAL_I32 v) = WT_I32`
    let wval_type_i32 = admit_factored_thm(core, register_detwasm_laws_sigs, |cp| {
        let (t32, t64, vt, wv) = (
            ty_bv32(cp.arena_mut()),
            ty_bv64(cp.arena_mut()),
            ty_wasm_valtype(cp.arena_mut()),
            ty_wasm_val(cp.arena_mut()),
        );
        let vx = cp.arena_mut().mk_fvar(0, t32);
        let wt32 = cp.arena_mut().mk_const0(C_WT_I32);
        let wt64 = cp.arena_mut().mk_const0(C_WT_I64);
        let fl = cp.arena_mut().mk_abs(t32, wt32);
        let fr = cp.arena_mut().mk_abs(t64, wt64);
        let type_c = cp.arena_mut().mk_const0(C_WVAL_TYPE);
        let iv = mk_wval_i32(cp.arena_mut(), vx);
        let inl_x = mk_inl(cp.arena_mut(), t32, t64, vx);

        let u_i32_s = cp.arena_mut().mk_eq_typed(wv, iv, inl_x);
        let u_i32 = cp.ref_thm(wval_i32_unfold, u_i32_s);
        let s1 = cp.app_eq(type_c, u_i32)?;
        let u_wt_s = {
            let v0 = cp.arena_mut().mk_fvar(0, wv);
            let lhs = mk_wval_type(cp.arena_mut(), v0);
            let rhs = mk_sum_case(cp.arena_mut(), t32, t64, vt, v0, fl, fr);
            cp.arena_mut().mk_eq_typed(vt, lhs, rhs)
        };
        let s2 = cp.use_lemma(wval_type_unfold, u_wt_s, vec![], vec![(0, wv, inl_x)])?;
        let s3 = ref_sum_case_inl(cp, pc, t32, t64, vt, vx, fl, fr)?;
        let s4 = cp.beta(fl, vx)?;
        cp.trans_chain(&[s1, s2, s3, s4])
    })?;

    // `wval_type_i64`: `WVAL_TYPE (WVAL_I64 v) = WT_I64`
    let wval_type_i64 = admit_factored_thm(core, register_detwasm_laws_sigs, |cp| {
        let (t32, t64, vt, wv) = (
            ty_bv32(cp.arena_mut()),
            ty_bv64(cp.arena_mut()),
            ty_wasm_valtype(cp.arena_mut()),
            ty_wasm_val(cp.arena_mut()),
        );
        let vx = cp.arena_mut().mk_fvar(0, t64);
        let wt32 = cp.arena_mut().mk_const0(C_WT_I32);
        let wt64 = cp.arena_mut().mk_const0(C_WT_I64);
        let fl = cp.arena_mut().mk_abs(t32, wt32);
        let fr = cp.arena_mut().mk_abs(t64, wt64);
        let type_c = cp.arena_mut().mk_const0(C_WVAL_TYPE);
        let iv = mk_wval_i64(cp.arena_mut(), vx);
        let inr_x = mk_inr(cp.arena_mut(), t32, t64, vx);

        let u_i64_s = cp.arena_mut().mk_eq_typed(wv, iv, inr_x);
        let u_i64 = cp.ref_thm(wval_i64_unfold, u_i64_s);
        let s1 = cp.app_eq(type_c, u_i64)?;
        let u_wt_s = {
            let v0 = cp.arena_mut().mk_fvar(0, wv);
            let lhs = mk_wval_type(cp.arena_mut(), v0);
            let rhs = mk_sum_case(cp.arena_mut(), t32, t64, vt, v0, fl, fr);
            cp.arena_mut().mk_eq_typed(vt, lhs, rhs)
        };
        let s2 = cp.use_lemma(wval_type_unfold, u_wt_s, vec![], vec![(0, wv, inr_x)])?;
        let s3 = ref_sum_case_inr(cp, pc, t32, t64, vt, vx, fl, fr)?;
        let s4 = cp.beta(fr, vx)?;
        cp.trans_chain(&[s1, s2, s3, s4])
    })?;

    // `wval_i32_inj`: `WVAL_I32 a = WVAL_I32 b ==> a = b`
    let wval_i32_inj = admit_factored_thm(core, register_detwasm_laws_sigs, |cp| {
        let (t32, t64, wv) = (ty_bv32(cp.arena_mut()), ty_bv64(cp.arena_mut()), ty_wasm_val(cp.arena_mut()));
        let (va, vb) = (cp.arena_mut().mk_fvar(0, t32), cp.arena_mut().mk_fvar(1, t32));
        let wa = mk_wval_i32(cp.arena_mut(), va);
        let wb = mk_wval_i32(cp.arena_mut(), vb);
        let ia = mk_inl(cp.arena_mut(), t32, t64, va);
        let hyp = cp.arena_mut().mk_eq_typed(wv, wa, wb);
        let a_h = cp.assume(hyp);
        let u_s = cp.arena_mut().mk_eq_typed(wv, wa, ia);
        let ua = cp.ref_thm(wval_i32_unfold, u_s);
        let ub = cp.use_lemma(wval_i32_unfold, u_s, vec![], vec![(0, t32, vb)])?;
        let ua_s = cp.sym(ua)?;
        let eq_inl = cp.trans_chain(&[ua_s, a_h, ub])?;
        let inj = ref_sum_inl_inj(cp, pc, t32, t64, va, vb)?;
        let eq_ab = cp.mp(l, inj, eq_inl)?;
        cp.disch(l, hyp, eq_ab)
    })?;

    // `wval_i64_inj`: `WVAL_I64 a = WVAL_I64 b ==> a = b`
    let wval_i64_inj = admit_factored_thm(core, register_detwasm_laws_sigs, |cp| {
        let (t32, t64, wv) = (ty_bv32(cp.arena_mut()), ty_bv64(cp.arena_mut()), ty_wasm_val(cp.arena_mut()));
        let (va, vb) = (cp.arena_mut().mk_fvar(0, t64), cp.arena_mut().mk_fvar(1, t64));
        let wa = mk_wval_i64(cp.arena_mut(), va);
        let wb = mk_wval_i64(cp.arena_mut(), vb);
        let ia = mk_inr(cp.arena_mut(), t32, t64, va);
        let hyp = cp.arena_mut().mk_eq_typed(wv, wa, wb);
        let a_h = cp.assume(hyp);
        let u_s = cp.arena_mut().mk_eq_typed(wv, wa, ia);
        let ua = cp.ref_thm(wval_i64_unfold, u_s);
        let ub = cp.use_lemma(wval_i64_unfold, u_s, vec![], vec![(0, t64, vb)])?;
        let ua_s = cp.sym(ua)?;
        let eq_inr = cp.trans_chain(&[ua_s, a_h, ub])?;
        let inj = ref_sum_inr_inj(cp, pc, t32, t64, va, vb)?;
        let eq_ab = cp.mp(l, inj, eq_inr)?;
        cp.disch(l, hyp, eq_ab)
    })?;

    // `wval_i32_neq_i64`: `~(WVAL_I32 a = WVAL_I64 b)`
    let wval_i32_neq_i64 = admit_factored_thm(core, register_detwasm_laws_sigs, |cp| {
        let (t32, t64, wv) = (ty_bv32(cp.arena_mut()), ty_bv64(cp.arena_mut()), ty_wasm_val(cp.arena_mut()));
        let (va, vb) = (cp.arena_mut().mk_fvar(0, t32), cp.arena_mut().mk_fvar(1, t64));
        let wa = mk_wval_i32(cp.arena_mut(), va);
        let wb = mk_wval_i64(cp.arena_mut(), vb);
        let ia = mk_inl(cp.arena_mut(), t32, t64, va);
        let hyp = cp.arena_mut().mk_eq_typed(wv, wa, wb);
        let a_h = cp.assume(hyp);
        let ua_s0 = cp.arena_mut().mk_eq_typed(wv, wa, ia);
        let ua = cp.ref_thm(wval_i32_unfold, ua_s0);
        let ub_s = {
            let v0 = cp.arena_mut().mk_fvar(0, t64);
            let lhs = mk_wval_i64(cp.arena_mut(), v0);
            let rhs = mk_inr(cp.arena_mut(), t32, t64, v0);
            cp.arena_mut().mk_eq_typed(wv, lhs, rhs)
        };
        let ub = cp.use_lemma(wval_i64_unfold, ub_s, vec![], vec![(0, t64, vb)])?;
        let ua_s = cp.sym(ua)?;
        let eq_lr = cp.trans_chain(&[ua_s, a_h, ub])?;
        let neq = ref_sum_inl_neq_inr(cp, pc, t32, t64, va, vb)?;
        let ff = cp.not_elim(l, neq, eq_lr)?;
        cp.not_intro(l, hyp, ff)
    })?;

    // WasmOutcome definitions (`WOUT_OK`, `WOUT_TRAP`, `WOUT_OOF`, `WOUT_IS_OK`, `WOUT_SEQ`)
    let wout_ok_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let (t32, nat) = (ty_bv32(a), ty_nat(a));
        let onat = ty_option(a, nat);
        let vv = a.mk_fvar(0, t32);
        let body = mk_inl(a, t32, onat, vv);
        Ok(mk_lam(a, 0, t32, body))
    };
    let wout_ok_def =
        admit_def_const_safe(core, C_WOUT_OK, 0, register_detwasm_laws_sigs, wout_ok_rhs)?;
    let wout_ok_unfold = admit_unfold_safe(
        core,
        C_WOUT_OK,
        0,
        wout_ok_def,
        |a| vec![ty_bv32(a)],
        register_detwasm_laws_sigs,
        wout_ok_rhs,
    )?;

    let wout_trap_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let (t32, nat) = (ty_bv32(a), ty_nat(a));
        let onat = ty_option(a, nat);
        let vc = a.mk_fvar(0, nat);
        let sc = mk_some(a, nat, vc);
        let body = mk_inr(a, t32, onat, sc);
        Ok(mk_lam(a, 0, nat, body))
    };
    let wout_trap_def =
        admit_def_const_safe(core, C_WOUT_TRAP, 0, register_detwasm_laws_sigs, wout_trap_rhs)?;
    let wout_trap_unfold = admit_unfold_safe(
        core,
        C_WOUT_TRAP,
        0,
        wout_trap_def,
        |a| vec![ty_nat(a)],
        register_detwasm_laws_sigs,
        wout_trap_rhs,
    )?;

    let wout_oof_def = admit_def_const_safe(core, C_WOUT_OOF, 0, register_detwasm_laws_sigs, |a| {
        let (t32, nat) = (ty_bv32(a), ty_nat(a));
        let onat = ty_option(a, nat);
        let none_n = mk_none(a, nat);
        Ok(mk_inr(a, t32, onat, none_n))
    })?;

    let wout_is_ok_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let (b, t32, nat) = (a.ty_bool(), ty_bv32(a), ty_nat(a));
        let onat = ty_option(a, nat);
        let wout = ty_wasm_outcome(a);
        let vo = a.mk_fvar(0, wout);
        let ct = mk_c_true(a);
        let cf = mk_c_false(a);
        let fl = a.mk_abs(t32, ct);
        let fr = a.mk_abs(onat, cf);
        let body = mk_sum_case(a, t32, onat, b, vo, fl, fr);
        Ok(mk_lam(a, 0, wout, body))
    };
    let wout_is_ok_def =
        admit_def_const_safe(core, C_WOUT_IS_OK, 0, register_detwasm_laws_sigs, wout_is_ok_rhs)?;
    let wout_is_ok_unfold = admit_unfold_safe(
        core,
        C_WOUT_IS_OK,
        0,
        wout_is_ok_def,
        |a| vec![ty_wasm_outcome(a)],
        register_detwasm_laws_sigs,
        wout_is_ok_rhs,
    )?;

    let wout_seq_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let (t32, nat) = (ty_bv32(a), ty_nat(a));
        let onat = ty_option(a, nat);
        let wout = ty_wasm_outcome(a);
        let k_ty = a.ty_fun(t32, wout);
        let vo = a.mk_fvar(0, wout);
        let vf = a.mk_fvar(1, k_ty);
        let ve = a.mk_fvar(2, onat);
        let inr_e = mk_inr(a, t32, onat, ve);
        let fr = mk_lam(a, 2, onat, inr_e);
        let body = mk_sum_case(a, t32, onat, wout, vo, vf, fr);
        Ok(mk_lam_many(a, &[(0, wout), (1, k_ty)], body))
    };
    let wout_seq_def =
        admit_def_const_safe(core, C_WOUT_SEQ, 0, register_detwasm_laws_sigs, wout_seq_rhs)?;
    let wout_seq_unfold = admit_unfold_safe(
        core,
        C_WOUT_SEQ,
        0,
        wout_seq_def,
        |a| {
            let t32 = ty_bv32(a);
            let wout = ty_wasm_outcome(a);
            vec![wout, a.ty_fun(t32, wout)]
        },
        register_detwasm_laws_sigs,
        wout_seq_rhs,
    )?;

    // 4a. `wout_ok_is_ok`: `WOUT_IS_OK (WOUT_OK v)` (former `OkIsOk`)
    let wout_ok_is_ok = admit_factored_thm(core, register_detwasm_laws_sigs, |cp| {
        let (b, t32, nat) = (cp.arena().ty_bool(), ty_bv32(cp.arena_mut()), ty_nat(cp.arena_mut()));
        let onat = ty_option(cp.arena_mut(), nat);
        let wout = ty_wasm_outcome(cp.arena_mut());
        let vv = cp.arena_mut().mk_fvar(0, t32);
        let ct = mk_c_true(cp.arena_mut());
        let cf = mk_c_false(cp.arena_mut());
        let fl = cp.arena_mut().mk_abs(t32, ct);
        let fr = cp.arena_mut().mk_abs(onat, cf);
        let ok_v = mk_wout_ok(cp.arena_mut(), vv);
        let inl_v = mk_inl(cp.arena_mut(), t32, onat, vv);
        let is_ok_c = cp.arena_mut().mk_const0(C_WOUT_IS_OK);

        let u_ok_s = cp.arena_mut().mk_eq_typed(wout, ok_v, inl_v);
        let u_ok = cp.ref_thm(wout_ok_unfold, u_ok_s);
        let s1 = cp.app_eq(is_ok_c, u_ok)?;
        let u_is_s = {
            let v0 = cp.arena_mut().mk_fvar(0, wout);
            let lhs = mk_wout_is_ok(cp.arena_mut(), v0);
            let rhs = mk_sum_case(cp.arena_mut(), t32, onat, b, v0, fl, fr);
            cp.arena_mut().mk_eq_typed(b, lhs, rhs)
        };
        let s2 = cp.use_lemma(wout_is_ok_unfold, u_is_s, vec![], vec![(0, wout, inl_v)])?;
        let s3 = ref_sum_case_inl(cp, pc, t32, onat, b, vv, fl, fr)?;
        let s4 = cp.beta(fl, vv)?;
        let eq_t = cp.trans_chain(&[s1, s2, s3, s4])?;
        let tr = cp.truth(l);
        cp.eq_mp_rev(eq_t, tr)
    })?;

    // 4b. `wout_ok_neq_oof`: `~(WOUT_OK v = WOUT_OOF)` (former `OkNeqOof`)
    let wout_ok_neq_oof = admit_factored_thm(core, register_detwasm_laws_sigs, |cp| {
        let (t32, nat) = (ty_bv32(cp.arena_mut()), ty_nat(cp.arena_mut()));
        let onat = ty_option(cp.arena_mut(), nat);
        let wout = ty_wasm_outcome(cp.arena_mut());
        let vv = cp.arena_mut().mk_fvar(0, t32);
        let ok_v = mk_wout_ok(cp.arena_mut(), vv);
        let oof = mk_wout_oof(cp.arena_mut());
        let inl_v = mk_inl(cp.arena_mut(), t32, onat, vv);
        let none_n = mk_none(cp.arena_mut(), nat);
        let inr_none = mk_inr(cp.arena_mut(), t32, onat, none_n);

        let hyp = cp.arena_mut().mk_eq_typed(wout, ok_v, oof);
        let a_h = cp.assume(hyp);
        let u_ok_s = cp.arena_mut().mk_eq_typed(wout, ok_v, inl_v);
        let u_ok = cp.ref_thm(wout_ok_unfold, u_ok_s);
        let u_oof_s = cp.arena_mut().mk_eq_typed(wout, oof, inr_none);
        let u_oof = cp.ref_thm(wout_oof_def, u_oof_s);
        let u_ok_s = cp.sym(u_ok)?;
        let eq_lr = cp.trans_chain(&[u_ok_s, a_h, u_oof])?;
        let neq = ref_sum_inl_neq_inr(cp, pc, t32, onat, vv, none_n)?;
        let ff = cp.not_elim(l, neq, eq_lr)?;
        cp.not_intro(l, hyp, ff)
    })?;

    // 4c. `wout_ok_neq_trap`: `~(WOUT_OK v = WOUT_TRAP c)`
    let wout_ok_neq_trap = admit_factored_thm(core, register_detwasm_laws_sigs, |cp| {
        let (t32, nat) = (ty_bv32(cp.arena_mut()), ty_nat(cp.arena_mut()));
        let onat = ty_option(cp.arena_mut(), nat);
        let wout = ty_wasm_outcome(cp.arena_mut());
        let vv = cp.arena_mut().mk_fvar(0, t32);
        let vc = cp.arena_mut().mk_fvar(1, nat);
        let ok_v = mk_wout_ok(cp.arena_mut(), vv);
        let trap_c = mk_wout_trap(cp.arena_mut(), vc);
        let inl_v = mk_inl(cp.arena_mut(), t32, onat, vv);
        let sc = mk_some(cp.arena_mut(), nat, vc);

        let hyp = cp.arena_mut().mk_eq_typed(wout, ok_v, trap_c);
        let a_h = cp.assume(hyp);
        let u_ok_s = cp.arena_mut().mk_eq_typed(wout, ok_v, inl_v);
        let u_ok = cp.ref_thm(wout_ok_unfold, u_ok_s);
        let u_tr_s = {
            let v0 = cp.arena_mut().mk_fvar(0, nat);
            let lhs = mk_wout_trap(cp.arena_mut(), v0);
            let s0 = mk_some(cp.arena_mut(), nat, v0);
            let rhs = mk_inr(cp.arena_mut(), t32, onat, s0);
            cp.arena_mut().mk_eq_typed(wout, lhs, rhs)
        };
        let u_tr = cp.use_lemma(wout_trap_unfold, u_tr_s, vec![], vec![(0, nat, vc)])?;
        let u_ok_s = cp.sym(u_ok)?;
        let eq_lr = cp.trans_chain(&[u_ok_s, a_h, u_tr])?;
        let neq = ref_sum_inl_neq_inr(cp, pc, t32, onat, vv, sc)?;
        let ff = cp.not_elim(l, neq, eq_lr)?;
        cp.not_intro(l, hyp, ff)
    })?;

    // 4d. `wout_ok_inj`: `WOUT_OK a = WOUT_OK b ==> a = b` (former `VmOkInj`)
    let wout_ok_inj = admit_factored_thm(core, register_detwasm_laws_sigs, |cp| {
        let (t32, nat) = (ty_bv32(cp.arena_mut()), ty_nat(cp.arena_mut()));
        let onat = ty_option(cp.arena_mut(), nat);
        let wout = ty_wasm_outcome(cp.arena_mut());
        let (va, vb) = (cp.arena_mut().mk_fvar(0, t32), cp.arena_mut().mk_fvar(1, t32));
        let oa = mk_wout_ok(cp.arena_mut(), va);
        let ob = mk_wout_ok(cp.arena_mut(), vb);
        let ia = mk_inl(cp.arena_mut(), t32, onat, va);
        let hyp = cp.arena_mut().mk_eq_typed(wout, oa, ob);
        let a_h = cp.assume(hyp);
        let u_s = cp.arena_mut().mk_eq_typed(wout, oa, ia);
        let ua = cp.ref_thm(wout_ok_unfold, u_s);
        let ub = cp.use_lemma(wout_ok_unfold, u_s, vec![], vec![(0, t32, vb)])?;
        let ua_s = cp.sym(ua)?;
        let eq_inl = cp.trans_chain(&[ua_s, a_h, ub])?;
        let inj = ref_sum_inl_inj(cp, pc, t32, onat, va, vb)?;
        let eq_ab = cp.mp(l, inj, eq_inl)?;
        cp.disch(l, hyp, eq_ab)
    })?;

    // 4e. `wout_oof_not_ok`: `~(WOUT_IS_OK WOUT_OOF)`
    let wout_oof_not_ok = admit_factored_thm(core, register_detwasm_laws_sigs, |cp| {
        let (b, t32, nat) = (cp.arena().ty_bool(), ty_bv32(cp.arena_mut()), ty_nat(cp.arena_mut()));
        let onat = ty_option(cp.arena_mut(), nat);
        let wout = ty_wasm_outcome(cp.arena_mut());
        let ct = mk_c_true(cp.arena_mut());
        let cf = mk_c_false(cp.arena_mut());
        let fl = cp.arena_mut().mk_abs(t32, ct);
        let fr = cp.arena_mut().mk_abs(onat, cf);
        let oof = mk_wout_oof(cp.arena_mut());
        let none_n = mk_none(cp.arena_mut(), nat);
        let inr_none = mk_inr(cp.arena_mut(), t32, onat, none_n);
        let is_ok_c = cp.arena_mut().mk_const0(C_WOUT_IS_OK);

        let u_oof_s = cp.arena_mut().mk_eq_typed(wout, oof, inr_none);
        let u_oof = cp.ref_thm(wout_oof_def, u_oof_s);
        let s1 = cp.app_eq(is_ok_c, u_oof)?;
        let u_is_s = {
            let v0 = cp.arena_mut().mk_fvar(0, wout);
            let lhs = mk_wout_is_ok(cp.arena_mut(), v0);
            let rhs = mk_sum_case(cp.arena_mut(), t32, onat, b, v0, fl, fr);
            cp.arena_mut().mk_eq_typed(b, lhs, rhs)
        };
        let s2 = cp.use_lemma(wout_is_ok_unfold, u_is_s, vec![], vec![(0, wout, inr_none)])?;
        let s3 = ref_sum_case_inr(cp, pc, t32, onat, b, none_n, fl, fr)?;
        let s4 = cp.beta(fr, none_n)?;
        let eq_f = cp.trans_chain(&[s1, s2, s3, s4])?;
        let hyp = mk_wout_is_ok(cp.arena_mut(), oof);
        let a_h = cp.assume(hyp);
        let ff = cp.eq_mp(eq_f, a_h)?;
        cp.not_intro(l, hyp, ff)
    })?;

    // 4f. `wout_trap_not_ok`: `~(WOUT_IS_OK (WOUT_TRAP c))`
    let wout_trap_not_ok = admit_factored_thm(core, register_detwasm_laws_sigs, |cp| {
        let (b, t32, nat) = (cp.arena().ty_bool(), ty_bv32(cp.arena_mut()), ty_nat(cp.arena_mut()));
        let onat = ty_option(cp.arena_mut(), nat);
        let wout = ty_wasm_outcome(cp.arena_mut());
        let vc = cp.arena_mut().mk_fvar(0, nat);
        let ct = mk_c_true(cp.arena_mut());
        let cf = mk_c_false(cp.arena_mut());
        let fl = cp.arena_mut().mk_abs(t32, ct);
        let fr = cp.arena_mut().mk_abs(onat, cf);
        let trap_c = mk_wout_trap(cp.arena_mut(), vc);
        let sc = mk_some(cp.arena_mut(), nat, vc);
        let inr_sc = mk_inr(cp.arena_mut(), t32, onat, sc);
        let is_ok_c = cp.arena_mut().mk_const0(C_WOUT_IS_OK);

        let u_tr_s = cp.arena_mut().mk_eq_typed(wout, trap_c, inr_sc);
        let u_tr = cp.ref_thm(wout_trap_unfold, u_tr_s);
        let s1 = cp.app_eq(is_ok_c, u_tr)?;
        let u_is_s = {
            let v0 = cp.arena_mut().mk_fvar(0, wout);
            let lhs = mk_wout_is_ok(cp.arena_mut(), v0);
            let rhs = mk_sum_case(cp.arena_mut(), t32, onat, b, v0, fl, fr);
            cp.arena_mut().mk_eq_typed(b, lhs, rhs)
        };
        let s2 = cp.use_lemma(wout_is_ok_unfold, u_is_s, vec![], vec![(0, wout, inr_sc)])?;
        let s3 = ref_sum_case_inr(cp, pc, t32, onat, b, sc, fl, fr)?;
        let s4 = cp.beta(fr, sc)?;
        let eq_f = cp.trans_chain(&[s1, s2, s3, s4])?;
        let hyp = mk_wout_is_ok(cp.arena_mut(), trap_c);
        let a_h = cp.assume(hyp);
        let ff = cp.eq_mp(eq_f, a_h)?;
        cp.not_intro(l, hyp, ff)
    })?;

    // 4g. `wout_is_ok_exists`: `WOUT_IS_OK o ==> ∃ v. o = WOUT_OK v`
    let wout_is_ok_exists = admit_factored_thm(core, register_detwasm_laws_sigs, |cp| {
        let (b, t32, nat) = (cp.arena().ty_bool(), ty_bv32(cp.arena_mut()), ty_nat(cp.arena_mut()));
        let onat = ty_option(cp.arena_mut(), nat);
        let wout = ty_wasm_outcome(cp.arena_mut());
        let vo = cp.arena_mut().mk_fvar(0, wout);
        let vv = cp.arena_mut().mk_fvar(1, t32);
        let ve = cp.arena_mut().mk_fvar(2, onat);
        let ct = mk_c_true(cp.arena_mut());
        let cf = mk_c_false(cp.arena_mut());
        let fl = cp.arena_mut().mk_abs(t32, ct);
        let fr = cp.arena_mut().mk_abs(onat, cf);
        let is_ok_c = cp.arena_mut().mk_const0(C_WOUT_IS_OK);

        let hyp = mk_wout_is_ok(cp.arena_mut(), vo);
        let a_h = cp.assume(hyp);
        let ok_vv = mk_wout_ok(cp.arena_mut(), vv);
        let eq_ok_vv = cp.arena_mut().mk_eq_typed(wout, vo, ok_vv);
        let goal_ex = mk_c_exists(cp.arena_mut(), 1, t32, eq_ok_vv);
        let goal_pred = mk_lam(cp.arena_mut(), 1, t32, eq_ok_vv);

        let sc = ref_sum_cases(cp, pc, t32, onat, vo)?;
        let inl_v = mk_inl(cp.arena_mut(), t32, onat, vv);
        let inr_e = mk_inr(cp.arena_mut(), t32, onat, ve);
        let h_inl = cp.arena_mut().mk_eq_typed(wout, vo, inl_v);
        let h_ex_l = mk_c_exists(cp.arena_mut(), 1, t32, h_inl);
        let h_inr = cp.arena_mut().mk_eq_typed(wout, vo, inr_e);
        let h_ex_r = mk_c_exists(cp.arena_mut(), 2, onat, h_inr);

        // Left branch: `o = INL v` => `o = WOUT_OK v` => `∃ v. o = WOUT_OK v`
        let br_l = {
            let a_ex_l = cp.assume(h_ex_l);
            let a_inl = cp.assume(h_inl);
            let u_ok_s = {
                let v0 = cp.arena_mut().mk_fvar(0, t32);
                let l0 = mk_wout_ok(cp.arena_mut(), v0);
                let r0 = mk_inl(cp.arena_mut(), t32, onat, v0);
                cp.arena_mut().mk_eq_typed(wout, l0, r0)
            };
            let u_ok = cp.use_lemma(wout_ok_unfold, u_ok_s, vec![], vec![(0, t32, vv)])?;
            let u_ok_s = cp.sym(u_ok)?;
            let o_eq_ok = cp.trans(a_inl, u_ok_s)?;
            let ex_i = cp.exists_intro(l, t32, goal_pred, vv, o_eq_ok)?;
            cp.exists_elim(l, a_ex_l, 1, t32, ex_i)?
        };

        // Right branch: `o = INR e` => `WOUT_IS_OK (INR e) = F`, contradiction
        let br_r = {
            let a_ex_r = cp.assume(h_ex_r);
            let a_inr = cp.assume(h_inr);
            let s1 = cp.app_eq(is_ok_c, a_inr)?;
            let u_is_s = {
                let v0 = cp.arena_mut().mk_fvar(0, wout);
                let lhs = mk_wout_is_ok(cp.arena_mut(), v0);
                let rhs = mk_sum_case(cp.arena_mut(), t32, onat, b, v0, fl, fr);
                cp.arena_mut().mk_eq_typed(b, lhs, rhs)
            };
            let s2 = cp.use_lemma(wout_is_ok_unfold, u_is_s, vec![], vec![(0, wout, inr_e)])?;
            let s3 = ref_sum_case_inr(cp, pc, t32, onat, b, ve, fl, fr)?;
            let s4 = cp.beta(fr, ve)?;
            let eq_f = cp.trans_chain(&[s1, s2, s3, s4])?;
            let ff = cp.eq_mp(eq_f, a_h)?;
            let g_f = cp.false_elim(l, ff, goal_ex)?;
            cp.exists_elim(l, a_ex_r, 2, onat, g_f)?
        };

        let imp_l = cp.disch(l, h_ex_l, br_l)?;
        let imp_r = cp.disch(l, h_ex_r, br_r)?;
        let res = cp.or_elim(l, sc, imp_l, imp_r)?;
        cp.disch(l, hyp, res)
    })?;

    // 4h. `wout_seq_ok`: `WOUT_SEQ (WOUT_OK v) f = f v`
    let wout_seq_ok = admit_factored_thm(core, register_detwasm_laws_sigs, |cp| {
        let (t32, nat) = (ty_bv32(cp.arena_mut()), ty_nat(cp.arena_mut()));
        let onat = ty_option(cp.arena_mut(), nat);
        let wout = ty_wasm_outcome(cp.arena_mut());
        let k_ty = cp.arena_mut().ty_fun(t32, wout);
        let vv = cp.arena_mut().mk_fvar(0, t32);
        let vf = cp.arena_mut().mk_fvar(1, k_ty);
        let ve = cp.arena_mut().mk_fvar(2, onat);
        let inr_e = mk_inr(cp.arena_mut(), t32, onat, ve);
        let fr = mk_lam(cp.arena_mut(), 2, onat, inr_e);
        let ok_v = mk_wout_ok(cp.arena_mut(), vv);
        let inl_v = mk_inl(cp.arena_mut(), t32, onat, vv);
        let seq_c = cp.arena_mut().mk_const0(C_WOUT_SEQ);

        let u_ok_s = cp.arena_mut().mk_eq_typed(wout, ok_v, inl_v);
        let u_ok = cp.ref_thm(wout_ok_unfold, u_ok_s);
        let r_vf = cp.refl(vf)?;
        let s1 = cp.app2_eq(seq_c, u_ok, r_vf)?;
        let u_seq_s = {
            let v0 = cp.arena_mut().mk_fvar(0, wout);
            let lhs = mk_wout_seq(cp.arena_mut(), v0, vf);
            let rhs = mk_sum_case(cp.arena_mut(), t32, onat, wout, v0, vf, fr);
            cp.arena_mut().mk_eq_typed(wout, lhs, rhs)
        };
        let s2 = cp.use_lemma(wout_seq_unfold, u_seq_s, vec![], vec![(0, wout, inl_v)])?;
        let s3 = ref_sum_case_inl(cp, pc, t32, onat, wout, vv, vf, fr)?;
        cp.trans_chain(&[s1, s2, s3])
    })?;

    // 4i. `wout_ok_compose_is_ok`:
    // `WOUT_IS_OK o ==> (∀ v. o = WOUT_OK v ==> WOUT_IS_OK (f v)) ==> WOUT_IS_OK (WOUT_SEQ o f)`
    let wout_ok_compose_is_ok = admit_factored_thm(core, register_detwasm_laws_sigs, |cp| {
        let t32 = ty_bv32(cp.arena_mut());
        let wout = ty_wasm_outcome(cp.arena_mut());
        let k_ty = cp.arena_mut().ty_fun(t32, wout);
        let vo = cp.arena_mut().mk_fvar(0, wout);
        let vf = cp.arena_mut().mk_fvar(1, k_ty);
        let vv = cp.arena_mut().mk_fvar(2, t32);
        let is_ok_c = cp.arena_mut().mk_const0(C_WOUT_IS_OK);
        let seq_c = cp.arena_mut().mk_const0(C_WOUT_SEQ);

        let h1 = mk_wout_is_ok(cp.arena_mut(), vo);
        let ok_v = mk_wout_ok(cp.arena_mut(), vv);
        let eq_o_v = cp.arena_mut().mk_eq_typed(wout, vo, ok_v);
        let fv = cp.arena_mut().mk_app(vf, vv);
        let ok_fv = mk_wout_is_ok(cp.arena_mut(), fv);
        let h2_body = mk_c_imp(cp.arena_mut(), eq_o_v, ok_fv);
        let h2 = mk_c_forall(cp.arena_mut(), 2, t32, h2_body);

        let a_h1 = cp.assume(h1);
        let a_h2 = cp.assume(h2);

        let ex_s = {
            let v1 = cp.arena_mut().mk_fvar(1, t32);
            let ok1 = mk_wout_ok(cp.arena_mut(), v1);
            let eq1 = cp.arena_mut().mk_eq_typed(wout, vo, ok1);
            let ex = mk_c_exists(cp.arena_mut(), 1, t32, eq1);
            mk_c_imp(cp.arena_mut(), h1, ex)
        };
        let ex_imp = cp.ref_thm(wout_is_ok_exists, ex_s);
        let ex_th = cp.mp(l, ex_imp, a_h1)?;

        // Eliminate `∃ v. o = WOUT_OK v` using fresh fvar `2`
        let a_eq = cp.assume(eq_o_v);
        let h2_v = cp.forall_elim(l, a_h2, vv)?;
        let is_ok_fv = cp.mp(l, h2_v, a_eq)?;

        let r_vf = cp.refl(vf)?;
        let seq_eq1 = cp.app2_eq(seq_c, a_eq, r_vf)?;
        let seq_ok_s = {
            let v0 = cp.arena_mut().mk_fvar(0, t32);
            let ok0 = mk_wout_ok(cp.arena_mut(), v0);
            let lhs = mk_wout_seq(cp.arena_mut(), ok0, vf);
            let rhs = cp.arena_mut().mk_app(vf, v0);
            cp.arena_mut().mk_eq_typed(wout, lhs, rhs)
        };
        let seq_eq2 = cp.use_lemma(wout_seq_ok, seq_ok_s, vec![], vec![(0, t32, vv)])?;
        let seq_eq = cp.trans(seq_eq1, seq_eq2)?;
        let pred_eq = cp.app_eq(is_ok_c, seq_eq)?;
        let concl = cp.eq_mp_rev(pred_eq, is_ok_fv)?;
        let fin = cp.exists_elim(l, ex_th, 2, t32, concl)?;
        cp.disch_many(l, &[h1, h2], fin)
    })?;

    // 4j. `wout_seq_det`: `o1 = o2 ==> f1 = f2 ==> WOUT_SEQ o1 f1 = WOUT_SEQ o2 f2`
    let wout_seq_det = admit_factored_thm(core, register_detwasm_laws_sigs, |cp| {
        let t32 = ty_bv32(cp.arena_mut());
        let wout = ty_wasm_outcome(cp.arena_mut());
        let k_ty = cp.arena_mut().ty_fun(t32, wout);
        let (o1, o2, f1, f2) = (
            cp.arena_mut().mk_fvar(0, wout),
            cp.arena_mut().mk_fvar(1, wout),
            cp.arena_mut().mk_fvar(2, k_ty),
            cp.arena_mut().mk_fvar(3, k_ty),
        );
        let h1 = cp.arena_mut().mk_eq_typed(wout, o1, o2);
        let h2 = cp.arena_mut().mk_eq_typed(k_ty, f1, f2);
        let a1 = cp.assume(h1);
        let a2 = cp.assume(h2);
        let seq_c = cp.arena_mut().mk_const0(C_WOUT_SEQ);
        let eq = cp.app2_eq(seq_c, a1, a2)?;
        cp.disch_many(l, &[h1, h2], eq)
    })?;

    Ok(ValOutcomePart {
        valtype_enum,
        wval_i32_def,
        wval_i32_unfold,
        wval_i64_def,
        wval_i64_unfold,
        wval_type_def,
        wval_type_unfold,
        wval_type_i32,
        wval_type_i64,
        wval_i32_inj,
        wval_i64_inj,
        wval_i32_neq_i64,
        wout_ok_def,
        wout_ok_unfold,
        wout_trap_def,
        wout_trap_unfold,
        wout_oof_def,
        wout_is_ok_def,
        wout_is_ok_unfold,
        wout_seq_def,
        wout_seq_unfold,
        wout_ok_is_ok,
        wout_ok_neq_oof,
        wout_ok_neq_trap,
        wout_ok_inj,
        wout_oof_not_ok,
        wout_trap_not_ok,
        wout_is_ok_exists,
        wout_seq_ok,
        wout_ok_compose_is_ok,
        wout_seq_det,
    })
}

/// Admits `DwState` record + Deliverables 3 (`FuelMonotonicity`), 5 (`VmFuelInd`), 6 (`Determinism`).
struct VmFuelIndDetPart {
    dw_state_rec: RecordDefTypeHashes,
    dw_is_halted_def: Hash,
    dw_is_halted_unfold: Hash,
    dw_run_def: Hash,
    dw_run_unfold: Hash,
    dw_result_def: Hash,
    dw_result_unfold: Hash,
    dw_eval_def: Hash,
    dw_eval_unfold: Hash,
    dw_fuel_lt_def: Hash,
    dw_fuel_lt_unfold: Hash,
    dw_run_zero: Hash,
    dw_run_compose: Hash,
    dw_run_halted_stable: Hash,
    dw_run_fuel_mono: Hash,
    dw_result_neq_oof_imp_halted: Hash,
    dw_eval_fuel_mono: Hash,
    dw_eval_oof_zero: Hash,
    dw_run_ok_mono: Hash,
    dw_fuel_trans: Hash,
    dw_fuel_ind: Hash,
    dw_run_inv: Hash,
    dw_decode_det: Hash,
    dw_run_det: Hash,
    dw_eval_det: Hash,
    dw_eval_unique_outcome: Hash,
}

fn admit_vm_fuel_ind_det_laws(
    core: &mut Core,
    pc: &ProofCombinatorHashes,
    abstract_vm: &AbstractVmHashes,
    vo: &ValOutcomePart,
) -> Result<VmFuelIndDetPart, CombError> {
    let na = &pc.na;
    let l = &na.nl.logic;

    // 1. DwState record: (pc: Nat, stack: List WasmVal, mem: LinMem, halted: Option WasmOutcome, fuel: Nat)
    let dw_state_rec = admit_record_def_type(
        core,
        l,
        TY_DW_STATE,
        C_ABS_DW_STATE,
        C_REP_DW_STATE,
        C_MK_DW_STATE,
        &[C_DW_PC, C_DW_STACK, C_DW_MEM, C_DW_HALTED, C_DW_FUEL],
        register_detwasm_laws_sigs,
        |a| {
            let nat = ty_nat(a);
            let wv = ty_wasm_val(a);
            let stk = ty_list(a, wv);
            let lm = ty_linmem(a);
            let wout = ty_wasm_outcome(a);
            let opt_out = ty_option(a, wout);
            vec![nat, stk, lm, opt_out, nat]
        },
    )?;

    // 2. Definitions: `DW_IS_HALTED`, `DW_RUN`, `DW_RESULT`, `DW_EVAL`, `DW_FUEL_LT`
    let dw_is_halted_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let (b, st, wout) = (a.ty_bool(), ty_dw_state(a), ty_wasm_outcome(a));
        let vs = a.mk_fvar(0, st);
        let h_opt = mk_dw_halted(a, vs);
        let cf = mk_c_false(a);
        let ct = mk_c_true(a);
        let on_some = a.mk_abs(wout, ct);
        let body = mk_opt_case(a, wout, b, h_opt, cf, on_some);
        Ok(mk_lam(a, 0, st, body))
    };
    let dw_is_halted_def = admit_def_const_safe(
        core,
        C_DW_IS_HALTED,
        0,
        register_detwasm_laws_sigs,
        dw_is_halted_rhs,
    )?;
    let dw_is_halted_unfold = admit_unfold_safe(
        core,
        C_DW_IS_HALTED,
        0,
        dw_is_halted_def,
        |a| vec![ty_dw_state(a)],
        register_detwasm_laws_sigs,
        dw_is_halted_rhs,
    )?;

    let dw_run_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let (nat, st) = (ty_nat(a), ty_dw_state(a));
        let step_ty = a.ty_fun(st, st);
        let (vstep, vs, vfuel) = (
            a.mk_fvar(0, step_ty),
            a.mk_fvar(1, st),
            a.mk_fvar(2, nat),
        );
        let halted_fn = a.mk_const0(C_DW_IS_HALTED);
        let body = mk_vm_run_halted(a, st, halted_fn, vstep, vs, vfuel);
        Ok(mk_lam_many(a, &[(0, step_ty), (1, st), (2, nat)], body))
    };
    let dw_run_def =
        admit_def_const_safe(core, C_DW_RUN, 0, register_detwasm_laws_sigs, dw_run_rhs)?;
    let dw_run_unfold = admit_unfold_safe(
        core,
        C_DW_RUN,
        0,
        dw_run_def,
        |a| {
            let st = ty_dw_state(a);
            vec![a.ty_fun(st, st), st, ty_nat(a)]
        },
        register_detwasm_laws_sigs,
        dw_run_rhs,
    )?;

    let dw_result_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let (st, wout) = (ty_dw_state(a), ty_wasm_outcome(a));
        let vs = a.mk_fvar(0, st);
        let h_opt = mk_dw_halted(a, vs);
        let oof = mk_wout_oof(a);
        let vo = a.mk_fvar(1, wout);
        let id_out = mk_lam(a, 1, wout, vo);
        let body = mk_opt_case(a, wout, wout, h_opt, oof, id_out);
        Ok(mk_lam(a, 0, st, body))
    };
    let dw_result_def =
        admit_def_const_safe(core, C_DW_RESULT, 0, register_detwasm_laws_sigs, dw_result_rhs)?;
    let dw_result_unfold = admit_unfold_safe(
        core,
        C_DW_RESULT,
        0,
        dw_result_def,
        |a| vec![ty_dw_state(a)],
        register_detwasm_laws_sigs,
        dw_result_rhs,
    )?;

    let dw_eval_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let (nat, st, tv0, tv1) = (ty_nat(a), ty_dw_state(a), a.ty_var(0), a.ty_var(1));
        let st_to_st = a.ty_fun(st, st);
        let init_ty = ty_fun_many(a, &[tv0, tv1], st);
        let pstep_ty = a.ty_fun(tv0, st_to_st);
        let (vp, vinit, vstep, vinp, vfuel) = (
            a.mk_fvar(0, tv0),
            a.mk_fvar(1, init_ty),
            a.mk_fvar(2, pstep_ty),
            a.mk_fvar(3, tv1),
            a.mk_fvar(4, nat),
        );
        let s0 = mk_app2(a, vinit, vp, vinp);
        let step_p = a.mk_app(vstep, vp);
        let ran = mk_dw_run(a, step_p, s0, vfuel);
        let body = mk_dw_result(a, ran);
        Ok(mk_lam_many(
            a,
            &[(0, tv0), (1, init_ty), (2, pstep_ty), (3, tv1), (4, nat)],
            body,
        ))
    };
    let dw_eval_def =
        admit_def_const_safe(core, C_DW_EVAL, 2, register_detwasm_laws_sigs, dw_eval_rhs)?;
    let dw_eval_unfold = admit_unfold_safe(
        core,
        C_DW_EVAL,
        2,
        dw_eval_def,
        |a| {
            let (nat, st, tv0, tv1) = (ty_nat(a), ty_dw_state(a), a.ty_var(0), a.ty_var(1));
            let st_to_st = a.ty_fun(st, st);
            vec![
                tv0,
                ty_fun_many(a, &[tv0, tv1], st),
                a.ty_fun(tv0, st_to_st),
                tv1,
                nat,
            ]
        },
        register_detwasm_laws_sigs,
        dw_eval_rhs,
    )?;

    let dw_fuel_lt_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let st = ty_dw_state(a);
        let (s1, s2) = (a.mk_fvar(0, st), a.mk_fvar(1, st));
        let f1 = mk_dw_fuel(a, s1);
        let f2 = mk_dw_fuel(a, s2);
        let body = mk_nat_lt(a, f1, f2);
        Ok(mk_lam_many(a, &[(0, st), (1, st)], body))
    };
    let dw_fuel_lt_def =
        admit_def_const_safe(core, C_DW_FUEL_LT, 0, register_detwasm_laws_sigs, dw_fuel_lt_rhs)?;
    let dw_fuel_lt_unfold = admit_unfold_safe(
        core,
        C_DW_FUEL_LT,
        0,
        dw_fuel_lt_def,
        |a| {
            let st = ty_dw_state(a);
            vec![st, st]
        },
        register_detwasm_laws_sigs,
        dw_fuel_lt_rhs,
    )?;

    let mk_run_u_s = |a: &mut HolArena| -> TermId {
        let (nat, st) = (ty_nat(a), ty_dw_state(a));
        let step_ty = a.ty_fun(st, st);
        let (vstep, vs, vfuel) = (a.mk_fvar(0, step_ty), a.mk_fvar(1, st), a.mk_fvar(2, nat));
        let h_fn = a.mk_const0(C_DW_IS_HALTED);
        let lhs = mk_dw_run(a, vstep, vs, vfuel);
        let rhs = mk_vm_run_halted(a, st, h_fn, vstep, vs, vfuel);
        a.mk_eq_typed(st, lhs, rhs)
    };

    // 3a. `dw_run_zero`: `DW_RUN step s 0 = s`
    let dw_run_zero = admit_factored_thm(core, register_detwasm_laws_sigs, |cp| {
        let (b, nat, st) = (cp.arena().ty_bool(), ty_nat(cp.arena_mut()), ty_dw_state(cp.arena_mut()));
        let tv0 = cp.arena_mut().ty_var(0);
        let h_ty0 = cp.arena_mut().ty_fun(tv0, b);
        let f_ty0 = cp.arena_mut().ty_fun(tv0, tv0);
        let h_ty = cp.arena_mut().ty_fun(st, b);
        let f_ty = cp.arena_mut().ty_fun(st, st);
        let (vstep, vs) = (cp.arena_mut().mk_fvar(0, f_ty), cp.arena_mut().mk_fvar(1, st));
        let nz = mk_nat_zero(cp.arena_mut());
        let h_fn = cp.arena_mut().mk_const0(C_DW_IS_HALTED);

        let ru_s = mk_run_u_s(cp.arena_mut());
        let s1 = cp.use_lemma(dw_run_unfold, ru_s, vec![], vec![(2, nat, nz)])?;
        let rhz_s = {
            let vh = cp.arena_mut().mk_fvar(0, h_ty0);
            let vf = cp.arena_mut().mk_fvar(1, f_ty0);
            let xs = cp.arena_mut().mk_fvar(2, tv0);
            let lhs = mk_vm_run_halted(cp.arena_mut(), tv0, vh, vf, xs, nz);
            cp.arena_mut().mk_eq_typed(tv0, lhs, xs)
        };
        let s2 = cp.use_lemma(
            abstract_vm.run_halted_zero,
            rhz_s,
            vec![(0, st)],
            vec![(0, h_ty, h_fn), (1, f_ty, vstep), (2, st, vs)],
        )?;
        cp.trans(s1, s2)
    })?;

    // 3b. `dw_run_compose`: `DW_RUN step s (a + b) = DW_RUN step (DW_RUN step s a) b`
    let dw_run_compose = admit_factored_thm(core, register_detwasm_laws_sigs, |cp| {
        let (b, nat, st) = (cp.arena().ty_bool(), ty_nat(cp.arena_mut()), ty_dw_state(cp.arena_mut()));
        let tv0 = cp.arena_mut().ty_var(0);
        let h_ty0 = cp.arena_mut().ty_fun(tv0, b);
        let f_ty0 = cp.arena_mut().ty_fun(tv0, tv0);
        let h_ty = cp.arena_mut().ty_fun(st, b);
        let f_ty = cp.arena_mut().ty_fun(st, st);
        let (vstep, vs, va, vb) = (
            cp.arena_mut().mk_fvar(0, f_ty),
            cp.arena_mut().mk_fvar(1, st),
            cp.arena_mut().mk_fvar(2, nat),
            cp.arena_mut().mk_fvar(3, nat),
        );
        let h_fn = cp.arena_mut().mk_const0(C_DW_IS_HALTED);
        let ab = mk_nat_add(cp.arena_mut(), va, vb);
        let sa = mk_dw_run(cp.arena_mut(), vstep, vs, va);

        let ru_s = mk_run_u_s(cp.arena_mut());
        let s1 = cp.use_lemma(dw_run_unfold, ru_s, vec![], vec![(2, nat, ab)])?;
        let rhc_s = {
            let vh = cp.arena_mut().mk_fvar(0, h_ty0);
            let vf = cp.arena_mut().mk_fvar(1, f_ty0);
            let xs = cp.arena_mut().mk_fvar(2, tv0);
            let xa = cp.arena_mut().mk_fvar(3, nat);
            let xb = cp.arena_mut().mk_fvar(4, nat);
            let xab = mk_nat_add(cp.arena_mut(), xa, xb);
            let lhs = mk_vm_run_halted(cp.arena_mut(), tv0, vh, vf, xs, xab);
            let mid = mk_vm_run_halted(cp.arena_mut(), tv0, vh, vf, xs, xa);
            let rhs = mk_vm_run_halted(cp.arena_mut(), tv0, vh, vf, mid, xb);
            cp.arena_mut().mk_eq_typed(tv0, lhs, rhs)
        };
        let s2 = cp.use_lemma(
            abstract_vm.run_halted_compose,
            rhc_s,
            vec![(0, st)],
            vec![(0, h_ty, h_fn), (1, f_ty, vstep), (2, st, vs), (3, nat, va), (4, nat, vb)],
        )?;
        let u_a = cp.use_lemma(dw_run_unfold, ru_s, vec![], vec![(2, nat, va)])?;
        let u_a_s = cp.sym(u_a)?;
        let rh_c = cp.arena_mut().mk_const(crate::abstract_vm::C_VM_RUN_HALTED, vec![st]);
        let r_h = cp.refl(h_fn)?;
        let r_step = cp.refl(vstep)?;
        let r_vb = cp.refl(vb)?;
        let s3 = cp.app_many_eq(rh_c, &[r_h, r_step, u_a_s, r_vb])?;
        let u_b = cp.use_lemma(dw_run_unfold, ru_s, vec![], vec![(1, st, sa), (2, nat, vb)])?;
        let s4 = cp.sym(u_b)?;
        cp.trans_chain(&[s1, s2, s3, s4])
    })?;

    // 3c. `dw_run_halted_stable`: `DW_IS_HALTED s ==> DW_RUN step s n = s`
    let dw_run_halted_stable = admit_factored_thm(core, register_detwasm_laws_sigs, |cp| {
        let (b, nat, st) = (cp.arena().ty_bool(), ty_nat(cp.arena_mut()), ty_dw_state(cp.arena_mut()));
        let tv0 = cp.arena_mut().ty_var(0);
        let h_ty0 = cp.arena_mut().ty_fun(tv0, b);
        let f_ty0 = cp.arena_mut().ty_fun(tv0, tv0);
        let h_ty = cp.arena_mut().ty_fun(st, b);
        let f_ty = cp.arena_mut().ty_fun(st, st);
        let (vstep, vs, vn) = (
            cp.arena_mut().mk_fvar(0, f_ty),
            cp.arena_mut().mk_fvar(1, st),
            cp.arena_mut().mk_fvar(2, nat),
        );
        let h_fn = cp.arena_mut().mk_const0(C_DW_IS_HALTED);
        let hyp = mk_dw_is_halted(cp.arena_mut(), vs);
        let a_h = cp.assume(hyp);
        let ru_s = mk_run_u_s(cp.arena_mut());
        let s1 = cp.ref_thm(dw_run_unfold, ru_s);
        let rhs_s = {
            let vh = cp.arena_mut().mk_fvar(0, h_ty0);
            let vf = cp.arena_mut().mk_fvar(1, f_ty0);
            let xs = cp.arena_mut().mk_fvar(2, tv0);
            let xn = cp.arena_mut().mk_fvar(3, nat);
            let h_xs = cp.arena_mut().mk_app(vh, xs);
            let run_t = mk_vm_run_halted(cp.arena_mut(), tv0, vh, vf, xs, xn);
            let eq = cp.arena_mut().mk_eq_typed(tv0, run_t, xs);
            mk_c_imp(cp.arena_mut(), h_xs, eq)
        };
        let stab_imp = cp.use_lemma(
            abstract_vm.run_halted_stable,
            rhs_s,
            vec![(0, st)],
            vec![(0, h_ty, h_fn), (1, f_ty, vstep), (2, st, vs), (3, nat, vn)],
        )?;
        let s2 = cp.mp(l, stab_imp, a_h)?;
        let eq = cp.trans(s1, s2)?;
        cp.disch(l, hyp, eq)
    })?;

    // 3d. `dw_run_fuel_mono`:
    // `DW_IS_HALTED (DW_RUN step s a) ==> a <= b ==> DW_RUN step s b = DW_RUN step s a`
    let dw_run_fuel_mono = admit_factored_thm(core, register_detwasm_laws_sigs, |cp| {
        let (b, nat, st) = (cp.arena().ty_bool(), ty_nat(cp.arena_mut()), ty_dw_state(cp.arena_mut()));
        let tv0 = cp.arena_mut().ty_var(0);
        let h_ty0 = cp.arena_mut().ty_fun(tv0, b);
        let f_ty0 = cp.arena_mut().ty_fun(tv0, tv0);
        let h_ty = cp.arena_mut().ty_fun(st, b);
        let f_ty = cp.arena_mut().ty_fun(st, st);
        let (vstep, vs, va, vb) = (
            cp.arena_mut().mk_fvar(0, f_ty),
            cp.arena_mut().mk_fvar(1, st),
            cp.arena_mut().mk_fvar(2, nat),
            cp.arena_mut().mk_fvar(3, nat),
        );
        let h_fn = cp.arena_mut().mk_const0(C_DW_IS_HALTED);
        let sa = mk_dw_run(cp.arena_mut(), vstep, vs, va);
        let h1 = mk_dw_is_halted(cp.arena_mut(), sa);
        let h2 = mk_nat_le(cp.arena_mut(), va, vb);
        let a_h1 = cp.assume(h1);
        let a_h2 = cp.assume(h2);

        let ru_s = mk_run_u_s(cp.arena_mut());
        let u_a = cp.use_lemma(dw_run_unfold, ru_s, vec![], vec![(2, nat, va)])?;
        let u_b = cp.use_lemma(dw_run_unfold, ru_s, vec![], vec![(2, nat, vb)])?;
        let h_rew = cp.app_eq(h_fn, u_a)?;
        let h_rha = cp.eq_mp(h_rew, a_h1)?;

        let mono_s = {
            let vh = cp.arena_mut().mk_fvar(0, h_ty0);
            let vf = cp.arena_mut().mk_fvar(1, f_ty0);
            let xs = cp.arena_mut().mk_fvar(2, tv0);
            let xa = cp.arena_mut().mk_fvar(3, nat);
            let xb = cp.arena_mut().mk_fvar(4, nat);
            let rha = mk_vm_run_halted(cp.arena_mut(), tv0, vh, vf, xs, xa);
            let rhb = mk_vm_run_halted(cp.arena_mut(), tv0, vh, vf, xs, xb);
            let hh = cp.arena_mut().mk_app(vh, rha);
            let hl = mk_nat_le(cp.arena_mut(), xa, xb);
            let eq = cp.arena_mut().mk_eq_typed(tv0, rhb, rha);
            let i1 = mk_c_imp(cp.arena_mut(), hl, eq);
            mk_c_imp(cp.arena_mut(), hh, i1)
        };
        let mono_imp = cp.use_lemma(
            abstract_vm.run_halted_fuel_mono,
            mono_s,
            vec![(0, st)],
            vec![(0, h_ty, h_fn), (1, f_ty, vstep), (2, st, vs), (3, nat, va), (4, nat, vb)],
        )?;
        let rh_eq = cp.mp_many(l, mono_imp, &[h_rha, a_h2])?;
        let u_a_s = cp.sym(u_a)?;
        let eq = cp.trans_chain(&[u_b, rh_eq, u_a_s])?;
        cp.disch_many(l, &[h1, h2], eq)
    })?;

    // 3e. `dw_result_neq_oof_imp_halted`: `~(DW_RESULT s = WOUT_OOF) ==> DW_IS_HALTED s`
    let dw_result_neq_oof_imp_halted = admit_factored_thm(core, register_detwasm_laws_sigs, |cp| {
        let (b, st, wout) = (
            cp.arena().ty_bool(),
            ty_dw_state(cp.arena_mut()),
            ty_wasm_outcome(cp.arena_mut()),
        );
        let opt_out = ty_option(cp.arena_mut(), wout);
        let vs = cp.arena_mut().mk_fvar(0, st);
        let vout = cp.arena_mut().mk_fvar(1, wout);
        let oof = mk_wout_oof(cp.arena_mut());
        let res_s = mk_dw_result(cp.arena_mut(), vs);
        let h_opt = mk_dw_halted(cp.arena_mut(), vs);
        let eq_oof = cp.arena_mut().mk_eq_typed(wout, res_s, oof);
        let hyp = mk_c_not(cp.arena_mut(), eq_oof);
        let a_hyp = cp.assume(hyp);
        let goal = mk_dw_is_halted(cp.arena_mut(), vs);

        let oc = ref_opt_cases(cp, pc, wout, h_opt)?;
        let none_o = mk_none(cp.arena_mut(), wout);
        let some_v = mk_some(cp.arena_mut(), wout, vout);
        let h_none = cp.arena_mut().mk_eq_typed(opt_out, h_opt, none_o);
        let h_some = cp.arena_mut().mk_eq_typed(opt_out, h_opt, some_v);
        let h_ex_some = mk_c_exists(cp.arena_mut(), 1, wout, h_some);

        // Branch None: `DW_HALTED s = None` => `DW_RESULT s = WOUT_OOF`, contradiction
        let br_none = {
            let a_n = cp.assume(h_none);
            let id_out = mk_lam(cp.arena_mut(), 1, wout, vout);
            let u_res_s = {
                let rhs = mk_opt_case(cp.arena_mut(), wout, wout, h_opt, oof, id_out);
                cp.arena_mut().mk_eq_typed(wout, res_s, rhs)
            };
            let u_res = cp.ref_thm(dw_result_unfold, u_res_s);
            let oc_c = cp.arena_mut().mk_const(crate::godel_switch::C_OPT_CASE, vec![wout, wout]);
            let r_oof = cp.refl(oof)?;
            let r_id = cp.refl(id_out)?;
            let s2 = cp.app_many_eq(oc_c, &[a_n, r_oof, r_id])?;
            let s3 = ref_opt_case_none(cp, pc, wout, wout, oof, id_out)?;
            let res_eq_oof = cp.trans_chain(&[u_res, s2, s3])?;
            let ff = cp.not_elim(l, a_hyp, res_eq_oof)?;
            cp.false_elim(l, ff, goal)?
        };

        // Branch Some out: `DW_HALTED s = Some out` => `DW_IS_HALTED s = T`
        let br_some = {
            let a_ex = cp.assume(h_ex_some);
            let a_s = cp.assume(h_some);
            let cf = mk_c_false(cp.arena_mut());
            let ct = mk_c_true(cp.arena_mut());
            let on_some = cp.arena_mut().mk_abs(wout, ct);
            let u_ih_s = {
                let rhs = mk_opt_case(cp.arena_mut(), wout, b, h_opt, cf, on_some);
                cp.arena_mut().mk_eq_typed(b, goal, rhs)
            };
            let u_ih = cp.ref_thm(dw_is_halted_unfold, u_ih_s);
            let oc_c = cp.arena_mut().mk_const(crate::godel_switch::C_OPT_CASE, vec![wout, b]);
            let r_cf = cp.refl(cf)?;
            let r_os = cp.refl(on_some)?;
            let s2 = cp.app_many_eq(oc_c, &[a_s, r_cf, r_os])?;
            let s3 = ref_opt_case_some(cp, pc, wout, b, vout, cf, on_some)?;
            let s4 = cp.beta(on_some, vout)?;
            let eq_t = cp.trans_chain(&[u_ih, s2, s3, s4])?;
            let tr = cp.truth(l);
            let g_th = cp.eq_mp_rev(eq_t, tr)?;
            cp.exists_elim(l, a_ex, 1, wout, g_th)?
        };

        let imp_n = cp.disch(l, h_none, br_none)?;
        let imp_s = cp.disch(l, h_ex_some, br_some)?;
        let res = cp.or_elim(l, oc, imp_n, imp_s)?;
        cp.disch(l, hyp, res)
    })?;

    // 3f. `dw_eval_fuel_mono` (EXACT former `WasmAxiomKind::FuelMonotonicity`!):
    // `~(DW_EVAL prog init step inp f1 = WOUT_OOF) /\ ~(DW_EVAL prog init step inp f2 = WOUT_OOF)
    //   ==> DW_EVAL prog init step inp f1 = DW_EVAL prog init step inp f2`
    let dw_eval_fuel_mono = admit_factored_thm(core, register_detwasm_laws_sigs, |cp| {
        let (nat, st, wout, tv0, tv1) = (
            ty_nat(cp.arena_mut()),
            ty_dw_state(cp.arena_mut()),
            ty_wasm_outcome(cp.arena_mut()),
            cp.arena_mut().ty_var(0),
            cp.arena_mut().ty_var(1),
        );
        let st_to_st = cp.arena_mut().ty_fun(st, st);
        let init_ty = ty_fun_many(cp.arena_mut(), &[tv0, tv1], st);
        let pstep_ty = cp.arena_mut().ty_fun(tv0, st_to_st);
        let (vp, vinit, vstep, vinp, vf1, vf2) = (
            cp.arena_mut().mk_fvar(0, tv0),
            cp.arena_mut().mk_fvar(1, init_ty),
            cp.arena_mut().mk_fvar(2, pstep_ty),
            cp.arena_mut().mk_fvar(3, tv1),
            cp.arena_mut().mk_fvar(4, nat),
            cp.arena_mut().mk_fvar(5, nat),
        );
        let oof = mk_wout_oof(cp.arena_mut());
        let res_c = cp.arena_mut().mk_const0(C_DW_RESULT);
        let s0 = mk_app2(cp.arena_mut(), vinit, vp, vinp);
        let step_p = cp.arena_mut().mk_app(vstep, vp);
        let r1 = mk_dw_run(cp.arena_mut(), step_p, s0, vf1);
        let r2 = mk_dw_run(cp.arena_mut(), step_p, s0, vf2);
        let e1 = mk_dw_eval(cp.arena_mut(), tv0, tv1, vp, vinit, vstep, vinp, vf1);
        let e2 = mk_dw_eval(cp.arena_mut(), tv0, tv1, vp, vinit, vstep, vinp, vf2);

        let eq1 = cp.arena_mut().mk_eq_typed(wout, e1, oof);
        let eq2 = cp.arena_mut().mk_eq_typed(wout, e2, oof);
        let ne1 = mk_c_not(cp.arena_mut(), eq1);
        let ne2 = mk_c_not(cp.arena_mut(), eq2);
        let hyp = mk_c_and(cp.arena_mut(), ne1, ne2);
        let a_hyp = cp.assume(hyp);
        let a_ne1 = cp.conj_l(l, a_hyp)?;
        let a_ne2 = cp.conj_r(l, a_hyp)?;

        // Unfold `e1 = DW_RESULT r1`, `e2 = DW_RESULT r2`
        let eu_s = {
            let lhs = mk_dw_eval(cp.arena_mut(), tv0, tv1, vp, vinit, vstep, vinp, vf1);
            let rhs = mk_dw_result(cp.arena_mut(), r1);
            cp.arena_mut().mk_eq_typed(wout, lhs, rhs)
        };
        let u_e1 = cp.ref_thm(dw_eval_unfold, eu_s);
        let u_e2 = cp.use_lemma(dw_eval_unfold, eu_s, vec![], vec![(4, nat, vf2)])?;

        // Derive `DW_IS_HALTED r1` and `DW_IS_HALTED r2`
        let eq_c = cp.arena_mut().mk_eq_const(wout);
        let not_c = cp.arena_mut().mk_const0(crate::logic::C_NOT);
        let r_oof = cp.refl(oof)?;
        let e1_eq_rew = cp.app2_eq(eq_c, u_e1, r_oof)?;
        let ne1_rew = cp.app_eq(not_c, e1_eq_rew)?;
        let r1_ne_oof = cp.eq_mp(ne1_rew, a_ne1)?;
        let e2_eq_rew = cp.app2_eq(eq_c, u_e2, r_oof)?;
        let ne2_rew = cp.app_eq(not_c, e2_eq_rew)?;
        let r2_ne_oof = cp.eq_mp(ne2_rew, a_ne2)?;

        let imp_h_s = {
            let xs = cp.arena_mut().mk_fvar(0, st);
            let res_xs = mk_dw_result(cp.arena_mut(), xs);
            let eqo = cp.arena_mut().mk_eq_typed(wout, res_xs, oof);
            let neo = mk_c_not(cp.arena_mut(), eqo);
            let ih = mk_dw_is_halted(cp.arena_mut(), xs);
            mk_c_imp(cp.arena_mut(), neo, ih)
        };
        let h_r1_imp = cp.use_lemma(dw_result_neq_oof_imp_halted, imp_h_s, vec![], vec![(0, st, r1)])?;
        let h_r1 = cp.mp(l, h_r1_imp, r1_ne_oof)?;
        let h_r2_imp = cp.use_lemma(dw_result_neq_oof_imp_halted, imp_h_s, vec![], vec![(0, st, r2)])?;
        let h_r2 = cp.mp(l, h_r2_imp, r2_ne_oof)?;

        // Total order on `Nat`: `f1 <= f2 \/ f2 <= f1`
        let le_tot_s = {
            let (xa, xb) = (cp.arena_mut().mk_fvar(0, nat), cp.arena_mut().mk_fvar(1, nat));
            let l1 = mk_nat_le(cp.arena_mut(), xa, xb);
            let l2 = mk_nat_le(cp.arena_mut(), xb, xa);
            mk_c_or(cp.arena_mut(), l1, l2)
        };
        let le_tot = cp.use_lemma(
            na.nat_le_total,
            le_tot_s,
            vec![],
            vec![(0, nat, vf1), (1, nat, vf2)],
        )?;

        let mono_s = {
            let (xf, xs, xa, xb) = (
                cp.arena_mut().mk_fvar(0, st_to_st),
                cp.arena_mut().mk_fvar(1, st),
                cp.arena_mut().mk_fvar(2, nat),
                cp.arena_mut().mk_fvar(3, nat),
            );
            let ra = mk_dw_run(cp.arena_mut(), xf, xs, xa);
            let rb = mk_dw_run(cp.arena_mut(), xf, xs, xb);
            let ha = mk_dw_is_halted(cp.arena_mut(), ra);
            let hle = mk_nat_le(cp.arena_mut(), xa, xb);
            let eq = cp.arena_mut().mk_eq_typed(st, rb, ra);
            let i1 = mk_c_imp(cp.arena_mut(), hle, eq);
            mk_c_imp(cp.arena_mut(), ha, i1)
        };

        let h_le12 = mk_nat_le(cp.arena_mut(), vf1, vf2);
        let br1 = {
            let a_le = cp.assume(h_le12);
            let mi = cp.use_lemma(
                dw_run_fuel_mono,
                mono_s,
                vec![],
                vec![(0, st_to_st, step_p), (1, st, s0), (2, nat, vf1), (3, nat, vf2)],
            )?;
            let r2_eq_r1 = cp.mp_many(l, mi, &[h_r1, a_le])?;
            let r1_eq_r2 = cp.sym(r2_eq_r1)?;
            let res_eq = cp.app_eq(res_c, r1_eq_r2)?;
            let u_e2_s = cp.sym(u_e2)?;
            cp.trans_chain(&[u_e1, res_eq, u_e2_s])?
        };

        let h_le21 = mk_nat_le(cp.arena_mut(), vf2, vf1);
        let br2 = {
            let a_le = cp.assume(h_le21);
            let mi = cp.use_lemma(
                dw_run_fuel_mono,
                mono_s,
                vec![],
                vec![(0, st_to_st, step_p), (1, st, s0), (2, nat, vf2), (3, nat, vf1)],
            )?;
            let r1_eq_r2 = cp.mp_many(l, mi, &[h_r2, a_le])?;
            let res_eq = cp.app_eq(res_c, r1_eq_r2)?;
            let u_e2_s = cp.sym(u_e2)?;
            cp.trans_chain(&[u_e1, res_eq, u_e2_s])?
        };

        let imp1 = cp.disch(l, h_le12, br1)?;
        let imp2 = cp.disch(l, h_le21, br2)?;
        let eq_e12 = cp.or_elim(l, le_tot, imp1, imp2)?;
        cp.disch(l, hyp, eq_e12)
    })?;

    // 3g. `dw_eval_oof_zero`: `DW_HALTED (init prog inp) = None ==> DW_EVAL prog init step inp 0 = WOUT_OOF`
    let dw_eval_oof_zero = admit_factored_thm(core, register_detwasm_laws_sigs, |cp| {
        let (nat, st, wout, tv0, tv1) = (
            ty_nat(cp.arena_mut()),
            ty_dw_state(cp.arena_mut()),
            ty_wasm_outcome(cp.arena_mut()),
            cp.arena_mut().ty_var(0),
            cp.arena_mut().ty_var(1),
        );
        let opt_out = ty_option(cp.arena_mut(), wout);
        let st_to_st = cp.arena_mut().ty_fun(st, st);
        let init_ty = ty_fun_many(cp.arena_mut(), &[tv0, tv1], st);
        let pstep_ty = cp.arena_mut().ty_fun(tv0, st_to_st);
        let (vp, vinit, vstep, vinp) = (
            cp.arena_mut().mk_fvar(0, tv0),
            cp.arena_mut().mk_fvar(1, init_ty),
            cp.arena_mut().mk_fvar(2, pstep_ty),
            cp.arena_mut().mk_fvar(3, tv1),
        );
        let nz = mk_nat_zero(cp.arena_mut());
        let oof = mk_wout_oof(cp.arena_mut());
        let none_o = mk_none(cp.arena_mut(), wout);
        let s0 = mk_app2(cp.arena_mut(), vinit, vp, vinp);
        let step_p = cp.arena_mut().mk_app(vstep, vp);
        let res_c = cp.arena_mut().mk_const0(C_DW_RESULT);

        let h_opt = mk_dw_halted(cp.arena_mut(), s0);
        let hyp = cp.arena_mut().mk_eq_typed(opt_out, h_opt, none_o);
        let a_h = cp.assume(hyp);

        let eu_s = {
            let vf = cp.arena_mut().mk_fvar(4, nat);
            let lhs = mk_dw_eval(cp.arena_mut(), tv0, tv1, vp, vinit, vstep, vinp, vf);
            let ran = mk_dw_run(cp.arena_mut(), step_p, s0, vf);
            let rhs = mk_dw_result(cp.arena_mut(), ran);
            cp.arena_mut().mk_eq_typed(wout, lhs, rhs)
        };
        let s1 = cp.use_lemma(dw_eval_unfold, eu_s, vec![], vec![(4, nat, nz)])?;
        let rz_s = {
            let xf = cp.arena_mut().mk_fvar(0, st_to_st);
            let xs = cp.arena_mut().mk_fvar(1, st);
            let lhs = mk_dw_run(cp.arena_mut(), xf, xs, nz);
            cp.arena_mut().mk_eq_typed(st, lhs, xs)
        };
        let rz = cp.use_lemma(dw_run_zero, rz_s, vec![], vec![(0, st_to_st, step_p), (1, st, s0)])?;
        let s2 = cp.app_eq(res_c, rz)?;

        let vout = cp.arena_mut().mk_fvar(1, wout);
        let id_out = mk_lam(cp.arena_mut(), 1, wout, vout);
        let u_res_s = {
            let xs = cp.arena_mut().mk_fvar(0, st);
            let lhs = mk_dw_result(cp.arena_mut(), xs);
            let h_xs = mk_dw_halted(cp.arena_mut(), xs);
            let rhs = mk_opt_case(cp.arena_mut(), wout, wout, h_xs, oof, id_out);
            cp.arena_mut().mk_eq_typed(wout, lhs, rhs)
        };
        let s3 = cp.use_lemma(dw_result_unfold, u_res_s, vec![], vec![(0, st, s0)])?;
        let oc_c = cp.arena_mut().mk_const(crate::godel_switch::C_OPT_CASE, vec![wout, wout]);
        let r_oof = cp.refl(oof)?;
        let r_id = cp.refl(id_out)?;
        let s4 = cp.app_many_eq(oc_c, &[a_h, r_oof, r_id])?;
        let s5 = ref_opt_case_none(cp, pc, wout, wout, oof, id_out)?;
        let eq = cp.trans_chain(&[s1, s2, s3, s4, s5])?;
        cp.disch(l, hyp, eq)
    })?;

    // 3h. `dw_run_ok_mono`:
    // `DW_RESULT (DW_RUN step s a) = WOUT_OK v ==> a <= b ==> WOUT_IS_OK (DW_RESULT (DW_RUN step s b)) /\ DW_RESULT (DW_RUN step s b) = WOUT_OK v`
    let dw_run_ok_mono = admit_factored_thm(core, register_detwasm_laws_sigs, |cp| {
        let (nat, st, t32, wout) = (
            ty_nat(cp.arena_mut()),
            ty_dw_state(cp.arena_mut()),
            ty_bv32(cp.arena_mut()),
            ty_wasm_outcome(cp.arena_mut()),
        );
        let st_to_st = cp.arena_mut().ty_fun(st, st);
        let (vstep, vs, va, vb, vv) = (
            cp.arena_mut().mk_fvar(0, st_to_st),
            cp.arena_mut().mk_fvar(1, st),
            cp.arena_mut().mk_fvar(2, nat),
            cp.arena_mut().mk_fvar(3, nat),
            cp.arena_mut().mk_fvar(4, t32),
        );
        let ra = mk_dw_run(cp.arena_mut(), vstep, vs, va);
        let rb = mk_dw_run(cp.arena_mut(), vstep, vs, vb);
        let res_a = mk_dw_result(cp.arena_mut(), ra);
        let res_b = mk_dw_result(cp.arena_mut(), rb);
        let ok_v = mk_wout_ok(cp.arena_mut(), vv);
        let oof = mk_wout_oof(cp.arena_mut());
        let res_c = cp.arena_mut().mk_const0(C_DW_RESULT);
        let is_ok_c = cp.arena_mut().mk_const0(C_WOUT_IS_OK);

        let h1 = cp.arena_mut().mk_eq_typed(wout, res_a, ok_v);
        let h2 = mk_nat_le(cp.arena_mut(), va, vb);
        let a_h1 = cp.assume(h1);
        let a_h2 = cp.assume(h2);

        // `~(res_a = WOUT_OOF)` since `res_a = WOUT_OK v` and `~(WOUT_OK v = WOUT_OOF)`
        let eq_aoof = cp.arena_mut().mk_eq_typed(wout, res_a, oof);
        let a_aoof = cp.assume(eq_aoof);
        let h1_sym = cp.sym(a_h1)?;
        let ok_eq_oof = cp.trans(h1_sym, a_aoof)?;
        let neq_s = {
            let x0 = cp.arena_mut().mk_fvar(0, t32);
            let ok0 = mk_wout_ok(cp.arena_mut(), x0);
            let eq0 = cp.arena_mut().mk_eq_typed(wout, ok0, oof);
            mk_c_not(cp.arena_mut(), eq0)
        };
        let ok_neq = cp.use_lemma(vo.wout_ok_neq_oof, neq_s, vec![], vec![(0, t32, vv)])?;
        let ff = cp.not_elim(l, ok_neq, ok_eq_oof)?;
        let res_a_neq_oof = cp.not_intro(l, eq_aoof, ff)?;

        let imp_h_s = {
            let xs = cp.arena_mut().mk_fvar(0, st);
            let res_xs = mk_dw_result(cp.arena_mut(), xs);
            let eqo = cp.arena_mut().mk_eq_typed(wout, res_xs, oof);
            let neo = mk_c_not(cp.arena_mut(), eqo);
            let ih = mk_dw_is_halted(cp.arena_mut(), xs);
            mk_c_imp(cp.arena_mut(), neo, ih)
        };
        let imp_h = cp.use_lemma(dw_result_neq_oof_imp_halted, imp_h_s, vec![], vec![(0, st, ra)])?;
        let h_ra = cp.mp(l, imp_h, res_a_neq_oof)?;

        let mono_s = {
            let ha = mk_dw_is_halted(cp.arena_mut(), ra);
            let eq = cp.arena_mut().mk_eq_typed(st, rb, ra);
            let i1 = mk_c_imp(cp.arena_mut(), h2, eq);
            mk_c_imp(cp.arena_mut(), ha, i1)
        };
        let mi = cp.ref_thm(dw_run_fuel_mono, mono_s);
        let rb_eq_ra = cp.mp_many(l, mi, &[h_ra, a_h2])?;
        let res_b_eq_a = cp.app_eq(res_c, rb_eq_ra)?;
        let res_b_eq_ok = cp.trans(res_b_eq_a, a_h1)?;

        let is_ok_s = {
            let x0 = cp.arena_mut().mk_fvar(0, t32);
            let ok0 = mk_wout_ok(cp.arena_mut(), x0);
            mk_wout_is_ok(cp.arena_mut(), ok0)
        };
        let ok_is_ok = cp.use_lemma(vo.wout_ok_is_ok, is_ok_s, vec![], vec![(0, t32, vv)])?;
        let pred_eq = cp.app_eq(is_ok_c, res_b_eq_ok)?;
        let res_b_is_ok = cp.eq_mp_rev(pred_eq, ok_is_ok)?;
        let both = cp.conj(l, res_b_is_ok, res_b_eq_ok)?;
        let _ = res_b;
        cp.disch_many(l, &[h1, h2], both)
    })?;

    // 5a. `dw_fuel_trans`: `DW_FUEL_LT s1 s2 /\ DW_FUEL_LT s2 s3 ==> DW_FUEL_LT s1 s3` (former `VmFuelTrans`)
    let dw_fuel_trans = admit_factored_thm(core, register_detwasm_laws_sigs, |cp| {
        let (b, st) = (cp.arena().ty_bool(), ty_dw_state(cp.arena_mut()));
        let (s1, s2, s3) = (
            cp.arena_mut().mk_fvar(0, st),
            cp.arena_mut().mk_fvar(1, st),
            cp.arena_mut().mk_fvar(2, st),
        );
        let f1 = mk_dw_fuel(cp.arena_mut(), s1);
        let f2 = mk_dw_fuel(cp.arena_mut(), s2);
        let f3 = mk_dw_fuel(cp.arena_mut(), s3);
        let l12 = mk_dw_fuel_lt(cp.arena_mut(), s1, s2);
        let l23 = mk_dw_fuel_lt(cp.arena_mut(), s2, s3);
        let l13 = mk_dw_fuel_lt(cp.arena_mut(), s1, s3);
        let hyp = mk_c_and(cp.arena_mut(), l12, l23);
        let a_h = cp.assume(hyp);
        let a12 = cp.conj_l(l, a_h)?;
        let a23 = cp.conj_r(l, a_h)?;

        let u_s = {
            let lhs = mk_dw_fuel_lt(cp.arena_mut(), s1, s2);
            let rhs = mk_nat_lt(cp.arena_mut(), f1, f2);
            cp.arena_mut().mk_eq_typed(b, lhs, rhs)
        };
        let u12 = cp.ref_thm(dw_fuel_lt_unfold, u_s);
        let u23 = cp.use_lemma(dw_fuel_lt_unfold, u_s, vec![], vec![(0, st, s2), (1, st, s3)])?;
        let u13 = cp.use_lemma(dw_fuel_lt_unfold, u_s, vec![], vec![(0, st, s1), (1, st, s3)])?;
        let n12 = cp.eq_mp(u12, a12)?;
        let n23 = cp.eq_mp(u23, a23)?;
        let n13 = cp.nat_lt_trans(na, f1, f2, f3, n12, n23)?;
        let th13 = cp.eq_mp_rev(u13, n13)?;
        let _ = l13;
        cp.disch(l, hyp, th13)
    })?;

    // 5b. `dw_fuel_ind` (EXACT former `WasmBridgeAxiomKind::VmFuelInd`!):
    // `∀ P. (∀ s. (∀ s2. DW_FUEL_LT s2 s ==> P s2) ==> P s) ==> (∀ s. P s)`
    let dw_fuel_ind = admit_factored_thm(core, register_detwasm_laws_sigs, |cp| {
        let (b, nat, st) = (cp.arena().ty_bool(), ty_nat(cp.arena_mut()), ty_dw_state(cp.arena_mut()));
        let p_ty = cp.arena_mut().ty_fun(st, b);
        let (vp, vs, vs2, vn, vm) = (
            cp.arena_mut().mk_fvar(0, p_ty),
            cp.arena_mut().mk_fvar(1, st),
            cp.arena_mut().mk_fvar(2, st),
            cp.arena_mut().mk_fvar(3, nat),
            cp.arena_mut().mk_fvar(4, nat),
        );
        let lt_s2_s = mk_dw_fuel_lt(cp.arena_mut(), vs2, vs);
        let ps2 = cp.arena_mut().mk_app(vp, vs2);
        let ih_inner = mk_c_imp(cp.arena_mut(), lt_s2_s, ps2);
        let ih_s = mk_c_forall(cp.arena_mut(), 2, st, ih_inner);
        let ps = cp.arena_mut().mk_app(vp, vs);
        let step_s = mk_c_imp(cp.arena_mut(), ih_s, ps);
        let hyp = mk_c_forall(cp.arena_mut(), 1, st, step_s);
        let a_hyp = cp.assume(hyp);

        // `Q := \n. ∀ s. DW_FUEL s = n ==> P s`
        let fuel_s = mk_dw_fuel(cp.arena_mut(), vs);
        let eq_fn = cp.arena_mut().mk_eq_typed(nat, fuel_s, vn);
        let q_imp = mk_c_imp(cp.arena_mut(), eq_fn, ps);
        let q_body = mk_c_forall(cp.arena_mut(), 1, st, q_imp);
        let q_pred = mk_lam(cp.arena_mut(), 3, nat, q_body);

        // Strong induction step on `n`:
        // Assuming `IH_nat : ∀ m. m < n ==> Q m`, prove `Q n`
        let lt_mn = mk_nat_lt(cp.arena_mut(), vm, vn);
        let qm_app = cp.arena_mut().mk_app(q_pred, vm);
        let ih_imp = mk_c_imp(cp.arena_mut(), lt_mn, qm_app);
        let ih_nat_tm = mk_c_forall(cp.arena_mut(), 4, nat, ih_imp);
        let a_ih_nat = cp.assume(ih_nat_tm);
        let a_eq_fn = cp.assume(eq_fn);

        // Prove `∀ s2. DW_FUEL_LT s2 s ==> P s2`
        let a_lt = cp.assume(lt_s2_s);
        let u_fl_s = {
            let (x0, x1) = (cp.arena_mut().mk_fvar(0, st), cp.arena_mut().mk_fvar(1, st));
            let lhs = mk_dw_fuel_lt(cp.arena_mut(), x0, x1);
            let fx0 = mk_dw_fuel(cp.arena_mut(), x0);
            let fx1 = mk_dw_fuel(cp.arena_mut(), x1);
            let rhs = mk_nat_lt(cp.arena_mut(), fx0, fx1);
            cp.arena_mut().mk_eq_typed(b, lhs, rhs)
        };
        let u_fl = cp.use_lemma(dw_fuel_lt_unfold, u_fl_s, vec![], vec![(0, st, vs2), (1, st, vs)])?;
        let f2_lt_fs = cp.eq_mp(u_fl, a_lt)?;
        let fuel_s2 = mk_dw_fuel(cp.arena_mut(), vs2);
        let lt_c = cp.arena_mut().mk_const0(C_NAT_LT);
        let r_f2 = cp.refl(fuel_s2)?;
        let lt_rew = cp.app2_eq(lt_c, r_f2, a_eq_fn)?;
        let f2_lt_n = cp.eq_mp(lt_rew, f2_lt_fs)?;
        let ih_f2 = cp.forall_elim(l, a_ih_nat, fuel_s2)?;
        let q_f2_app = cp.mp(l, ih_f2, f2_lt_n)?;
        let beta_q_f2 = cp.beta(q_pred, fuel_s2)?;
        let q_f2 = cp.eq_mp(beta_q_f2, q_f2_app)?;
        let q_f2_s2 = cp.forall_elim(l, q_f2, vs2)?;
        let ps2_th = cp.mp(l, q_f2_s2, r_f2)?;
        let imp_s2 = cp.disch(l, lt_s2_s, ps2_th)?;
        let fa_s2 = cp.forall_intro(l, 2, st, imp_s2)?;

        let hyp_s = cp.forall_elim(l, a_hyp, vs)?;
        let ps_th = cp.mp(l, hyp_s, fa_s2)?;
        let qn_imp = cp.disch(l, eq_fn, ps_th)?;
        let qn_raw = cp.forall_intro(l, 1, st, qn_imp)?;
        let beta_qn = cp.beta(q_pred, vn)?;
        let qn_app = cp.eq_mp_rev(beta_qn, qn_raw)?;
        let si_imp = cp.disch(l, ih_nat_tm, qn_app)?;
        let si_step = cp.forall_intro(l, 3, nat, si_imp)?;

        let all_q = cp.nat_strong_ind(na, q_pred, si_step)?;
        let q_fs = cp.forall_elim(l, all_q, fuel_s)?;
        let q_fs_s = cp.forall_elim(l, q_fs, vs)?;
        let r_fs = cp.refl(fuel_s)?;
        let final_ps = cp.mp(l, q_fs_s, r_fs)?;
        let final_all = cp.forall_intro(l, 1, st, final_ps)?;
        let imp_fin = cp.disch(l, hyp, final_all)?;
        cp.forall_intro(l, 0, p_ty, imp_fin)
    })?;

    // 5c. `dw_run_inv`: `(∀ s. inv s ==> inv (step s)) ==> inv s0 ==> inv (DW_RUN step s0 n)`
    let dw_run_inv = admit_factored_thm(core, register_detwasm_laws_sigs, |cp| {
        let (b, nat, st) = (cp.arena().ty_bool(), ty_nat(cp.arena_mut()), ty_dw_state(cp.arena_mut()));
        let tv0 = cp.arena_mut().ty_var(0);
        let f_ty0 = cp.arena_mut().ty_fun(tv0, tv0);
        let p_ty0 = cp.arena_mut().ty_fun(tv0, b);
        let f_ty = cp.arena_mut().ty_fun(st, st);
        let p_ty = cp.arena_mut().ty_fun(st, b);
        let (vstep, vinv, vs, vn, vx) = (
            cp.arena_mut().mk_fvar(0, f_ty),
            cp.arena_mut().mk_fvar(1, p_ty),
            cp.arena_mut().mk_fvar(2, st),
            cp.arena_mut().mk_fvar(3, nat),
            cp.arena_mut().mk_fvar(4, st),
        );
        let h_fn = cp.arena_mut().mk_const0(C_DW_IS_HALTED);
        let sh_c = cp.arena_mut().mk_const(C_VM_STEP_HALTED, vec![st]);
        let sh_step = mk_app2(cp.arena_mut(), sh_c, h_fn, vstep);

        let inv_x = cp.arena_mut().mk_app(vinv, vx);
        let step_x = cp.arena_mut().mk_app(vstep, vx);
        let inv_sx = cp.arena_mut().mk_app(vinv, step_x);
        let h_pres_body = mk_c_imp(cp.arena_mut(), inv_x, inv_sx);
        let h_pres = mk_c_forall(cp.arena_mut(), 4, st, h_pres_body);
        let h_init = cp.arena_mut().mk_app(vinv, vs);
        let a_pres = cp.assume(h_pres);
        let a_init = cp.assume(h_init);

        // Show `∀ x. inv x ==> inv (VM_STEP_HALTED DW_IS_HALTED step x)`
        let a_ix = cp.assume(inv_x);
        let sh_u_s = {
            let h_ty0 = cp.arena_mut().ty_fun(tv0, b);
            let xh = cp.arena_mut().mk_fvar(0, h_ty0);
            let xf = cp.arena_mut().mk_fvar(1, f_ty0);
            let xs = cp.arena_mut().mk_fvar(2, tv0);
            let lhs = mk_vm_step_halted(cp.arena_mut(), tv0, xh, xf, xs);
            let hx = cp.arena_mut().mk_app(xh, xs);
            let fx = cp.arena_mut().mk_app(xf, xs);
            let rhs = mk_c_cond(cp.arena_mut(), tv0, hx, xs, fx);
            cp.arena_mut().mk_eq_typed(tv0, lhs, rhs)
        };
        let h_ty = cp.arena_mut().ty_fun(st, b);
        let sh_u = cp.use_lemma(
            abstract_vm.step_halted_unfold,
            sh_u_s,
            vec![(0, st)],
            vec![(0, h_ty, h_fn), (1, f_ty, vstep), (2, st, vx)],
        )?;
        let hx_tm = mk_dw_is_halted(cp.arena_mut(), vx);
        let bc = cp.bool_cases(l, hx_tm);
        let ct = mk_c_true(cp.arena_mut());
        let cf = mk_c_false(cp.arena_mut());
        let h_t = cp.arena_mut().mk_eq_typed(b, hx_tm, ct);
        let h_f = cp.arena_mut().mk_eq_typed(b, hx_tm, cf);
        let cond_c = cp.arena_mut().mk_const(C_COND, vec![st]);

        let br_t = {
            let a_t = cp.assume(h_t);
            let r_vx = cp.refl(vx)?;
            let r_sx = cp.refl(step_x)?;
            let c_rew = cp.app_many_eq(cond_c, &[a_t, r_vx, r_sx])?;
            let c_t = cp.cond_true(l, st, vx, step_x)?;
            let sh_eq_x = cp.trans_chain(&[sh_u, c_rew, c_t])?;
            let p_eq = cp.app_eq(vinv, sh_eq_x)?;
            cp.eq_mp_rev(p_eq, a_ix)?
        };
        let br_f = {
            let a_f = cp.assume(h_f);
            let r_vx = cp.refl(vx)?;
            let r_sx = cp.refl(step_x)?;
            let c_rew = cp.app_many_eq(cond_c, &[a_f, r_vx, r_sx])?;
            let c_f = cp.cond_false(l, st, vx, step_x)?;
            let sh_eq_sx = cp.trans_chain(&[sh_u, c_rew, c_f])?;
            let pres_x = cp.forall_elim(l, a_pres, vx)?;
            let inv_sx_th = cp.mp(l, pres_x, a_ix)?;
            let p_eq = cp.app_eq(vinv, sh_eq_sx)?;
            cp.eq_mp_rev(p_eq, inv_sx_th)?
        };
        let d_t = cp.disch(l, h_t, br_t)?;
        let d_f = cp.disch(l, h_f, br_f)?;
        let inv_sh_x = cp.or_elim(l, bc, d_t, d_f)?;
        let sh_pres_body = cp.disch(l, inv_x, inv_sh_x)?;
        let sh_pres = cp.forall_intro(l, 4, st, sh_pres_body)?;

        // Apply `abstract_vm.step_n_inv`
        let inv_s = {
            let (xf, xinv, xs, xn, xx) = (
                cp.arena_mut().mk_fvar(0, f_ty0),
                cp.arena_mut().mk_fvar(1, p_ty0),
                cp.arena_mut().mk_fvar(2, tv0),
                cp.arena_mut().mk_fvar(3, nat),
                cp.arena_mut().mk_fvar(4, tv0),
            );
            let ixx = cp.arena_mut().mk_app(xinv, xx);
            let fxx = cp.arena_mut().mk_app(xf, xx);
            let ifxx = cp.arena_mut().mk_app(xinv, fxx);
            let h1_b = mk_c_imp(cp.arena_mut(), ixx, ifxx);
            let h1 = mk_c_forall(cp.arena_mut(), 4, tv0, h1_b);
            let h2 = cp.arena_mut().mk_app(xinv, xs);
            let sn = mk_vm_step_n(cp.arena_mut(), tv0, xf, xs, xn);
            let c = cp.arena_mut().mk_app(xinv, sn);
            let i2 = mk_c_imp(cp.arena_mut(), h2, c);
            mk_c_imp(cp.arena_mut(), h1, i2)
        };
        let inv_imp = cp.use_lemma(
            abstract_vm.step_n_inv,
            inv_s,
            vec![(0, st)],
            vec![(0, f_ty, sh_step), (1, p_ty, vinv), (2, st, vs), (3, nat, vn)],
        )?;
        let inv_sn = cp.mp_many(l, inv_imp, &[sh_pres, a_init])?;

        // Rewrite `VM_STEP_N (VM_STEP_HALTED ...) s n` back to `DW_RUN step s n`
        let ru_s = mk_run_u_s(cp.arena_mut());
        let u_dw = cp.use_lemma(
            dw_run_unfold,
            ru_s,
            vec![],
            vec![(0, f_ty, vstep), (1, st, vs), (2, nat, vn)],
        )?;
        let rh_u_s = {
            let h_ty0 = cp.arena_mut().ty_fun(tv0, b);
            let xh = cp.arena_mut().mk_fvar(0, h_ty0);
            let xf = cp.arena_mut().mk_fvar(1, f_ty0);
            let xs = cp.arena_mut().mk_fvar(2, tv0);
            let xn = cp.arena_mut().mk_fvar(3, nat);
            let sh_c0 = cp.arena_mut().mk_const(C_VM_STEP_HALTED, vec![tv0]);
            let sh0 = mk_app2(cp.arena_mut(), sh_c0, xh, xf);
            let lhs = mk_vm_run_halted(cp.arena_mut(), tv0, xh, xf, xs, xn);
            let rhs = mk_vm_step_n(cp.arena_mut(), tv0, sh0, xs, xn);
            cp.arena_mut().mk_eq_typed(tv0, lhs, rhs)
        };
        let u_rh = cp.use_lemma(
            abstract_vm.run_halted_unfold,
            rh_u_s,
            vec![(0, st)],
            vec![(0, h_ty, h_fn), (1, f_ty, vstep), (2, st, vs), (3, nat, vn)],
        )?;
        let dw_eq_sn = cp.trans(u_dw, u_rh)?;
        let p_eq = cp.app_eq(vinv, dw_eq_sn)?;
        let concl = cp.eq_mp_rev(p_eq, inv_sn)?;
        cp.disch_many(l, &[h_pres, h_init], concl)
    })?;

    // 6a. `dw_decode_det`: `∀ dec h1 h2. h1 = h2 ==> dec h1 = dec h2` (former `DecodeDeterminism`)
    let dw_decode_det = admit_factored_thm(core, register_detwasm_laws_sigs, |cp| {
        let tv0 = cp.arena_mut().ty_var(0);
        let tv1 = cp.arena_mut().ty_var(1);
        let dec_ty = cp.arena_mut().ty_fun(tv0, tv1);
        let (vdec, vh1, vh2) = (
            cp.arena_mut().mk_fvar(0, dec_ty),
            cp.arena_mut().mk_fvar(1, tv0),
            cp.arena_mut().mk_fvar(2, tv0),
        );
        let hyp = cp.arena_mut().mk_eq_typed(tv0, vh1, vh2);
        let a_h = cp.assume(hyp);
        let eq = cp.app_eq(vdec, a_h)?;
        cp.disch(l, hyp, eq)
    })?;

    // 6b. `dw_run_det`: `s1 = s2 ==> f1 = f2 ==> DW_RUN step s1 f1 = DW_RUN step s2 f2`
    let dw_run_det = admit_factored_thm(core, register_detwasm_laws_sigs, |cp| {
        let (nat, st) = (ty_nat(cp.arena_mut()), ty_dw_state(cp.arena_mut()));
        let f_ty = cp.arena_mut().ty_fun(st, st);
        let (vstep, s1, s2, f1, f2) = (
            cp.arena_mut().mk_fvar(0, f_ty),
            cp.arena_mut().mk_fvar(1, st),
            cp.arena_mut().mk_fvar(2, st),
            cp.arena_mut().mk_fvar(3, nat),
            cp.arena_mut().mk_fvar(4, nat),
        );
        let h1 = cp.arena_mut().mk_eq_typed(st, s1, s2);
        let h2 = cp.arena_mut().mk_eq_typed(nat, f1, f2);
        let a1 = cp.assume(h1);
        let a2 = cp.assume(h2);
        let run_c = cp.arena_mut().mk_const0(C_DW_RUN);
        let r_step = cp.refl(vstep)?;
        let eq = cp.app_many_eq(run_c, &[r_step, a1, a2])?;
        cp.disch_many(l, &[h1, h2], eq)
    })?;

    // 6c. `dw_eval_det`: `prog1 = prog2 ==> inp1 = inp2 ==> f1 = f2 ==> DW_EVAL prog1 init step inp1 f1 = DW_EVAL prog2 init step inp2 f2`
    let dw_eval_det = admit_factored_thm(core, register_detwasm_laws_sigs, |cp| {
        let (nat, st, tv0, tv1) = (
            ty_nat(cp.arena_mut()),
            ty_dw_state(cp.arena_mut()),
            cp.arena_mut().ty_var(0),
            cp.arena_mut().ty_var(1),
        );
        let st_to_st = cp.arena_mut().ty_fun(st, st);
        let init_ty = ty_fun_many(cp.arena_mut(), &[tv0, tv1], st);
        let pstep_ty = cp.arena_mut().ty_fun(tv0, st_to_st);
        let (p1, p2, vinit, vstep, i1, i2, f1, f2) = (
            cp.arena_mut().mk_fvar(0, tv0),
            cp.arena_mut().mk_fvar(1, tv0),
            cp.arena_mut().mk_fvar(2, init_ty),
            cp.arena_mut().mk_fvar(3, pstep_ty),
            cp.arena_mut().mk_fvar(4, tv1),
            cp.arena_mut().mk_fvar(5, tv1),
            cp.arena_mut().mk_fvar(6, nat),
            cp.arena_mut().mk_fvar(7, nat),
        );
        let hp = cp.arena_mut().mk_eq_typed(tv0, p1, p2);
        let hi = cp.arena_mut().mk_eq_typed(tv1, i1, i2);
        let hf = cp.arena_mut().mk_eq_typed(nat, f1, f2);
        let ap = cp.assume(hp);
        let ai = cp.assume(hi);
        let af = cp.assume(hf);
        let ev_c = cp.arena_mut().mk_const(C_DW_EVAL, vec![tv0, tv1]);
        let r_init = cp.refl(vinit)?;
        let r_step = cp.refl(vstep)?;
        let eq = cp.app_many_eq(ev_c, &[ap, r_init, r_step, ai, af])?;
        cp.disch_many(l, &[hp, hi, hf], eq)
    })?;

    // 6d. `dw_eval_unique_outcome`:
    // `DW_EVAL prog init step inp f = o1 /\ DW_EVAL prog init step inp f = o2 ==> o1 = o2`
    let dw_eval_unique_outcome = admit_factored_thm(core, register_detwasm_laws_sigs, |cp| {
        let (nat, st, wout, tv0, tv1) = (
            ty_nat(cp.arena_mut()),
            ty_dw_state(cp.arena_mut()),
            ty_wasm_outcome(cp.arena_mut()),
            cp.arena_mut().ty_var(0),
            cp.arena_mut().ty_var(1),
        );
        let st_to_st = cp.arena_mut().ty_fun(st, st);
        let init_ty = ty_fun_many(cp.arena_mut(), &[tv0, tv1], st);
        let pstep_ty = cp.arena_mut().ty_fun(tv0, st_to_st);
        let (vp, vinit, vstep, vinp, vf, vo1, vo2) = (
            cp.arena_mut().mk_fvar(0, tv0),
            cp.arena_mut().mk_fvar(1, init_ty),
            cp.arena_mut().mk_fvar(2, pstep_ty),
            cp.arena_mut().mk_fvar(3, tv1),
            cp.arena_mut().mk_fvar(4, nat),
            cp.arena_mut().mk_fvar(5, wout),
            cp.arena_mut().mk_fvar(6, wout),
        );
        let ev = mk_dw_eval(cp.arena_mut(), tv0, tv1, vp, vinit, vstep, vinp, vf);
        let eq1 = cp.arena_mut().mk_eq_typed(wout, ev, vo1);
        let eq2 = cp.arena_mut().mk_eq_typed(wout, ev, vo2);
        let hyp = mk_c_and(cp.arena_mut(), eq1, eq2);
        let a_h = cp.assume(hyp);
        let a1 = cp.conj_l(l, a_h)?;
        let a2 = cp.conj_r(l, a_h)?;
        let a1_s = cp.sym(a1)?;
        let eq12 = cp.trans(a1_s, a2)?;
        cp.disch(l, hyp, eq12)
    })?;

    Ok(VmFuelIndDetPart {
        dw_state_rec,
        dw_is_halted_def,
        dw_is_halted_unfold,
        dw_run_def,
        dw_run_unfold,
        dw_result_def,
        dw_result_unfold,
        dw_eval_def,
        dw_eval_unfold,
        dw_fuel_lt_def,
        dw_fuel_lt_unfold,
        dw_run_zero,
        dw_run_compose,
        dw_run_halted_stable,
        dw_run_fuel_mono,
        dw_result_neq_oof_imp_halted,
        dw_eval_fuel_mono,
        dw_eval_oof_zero,
        dw_run_ok_mono,
        dw_fuel_trans,
        dw_fuel_ind,
        dw_run_inv,
        dw_decode_det,
        dw_run_det,
        dw_eval_det,
        dw_eval_unique_outcome,
    })
}

// ============================================================================
// Term Constructors for Memory Isolation & Stack Type Soundness
// ============================================================================

pub fn mk_dw_load_u8(a: &mut HolArena, s: TermId, addr: TermId) -> TermId {
    let c = a.mk_const0(C_DW_LOAD_U8);
    mk_app2(a, c, s, addr)
}

pub fn mk_dw_store_u8(a: &mut HolArena, s: TermId, addr: TermId, v: TermId) -> TermId {
    let c = a.mk_const0(C_DW_STORE_U8);
    mk_app3(a, c, s, addr, v)
}

pub fn mk_dw_load_u32(a: &mut HolArena, s: TermId, addr: TermId) -> TermId {
    let c = a.mk_const0(C_DW_LOAD_U32);
    mk_app2(a, c, s, addr)
}

pub fn mk_dw_store_u32(a: &mut HolArena, s: TermId, addr: TermId, v: TermId) -> TermId {
    let c = a.mk_const0(C_DW_STORE_U32);
    mk_app3(a, c, s, addr, v)
}

pub fn mk_dw_load_u64(a: &mut HolArena, s: TermId, addr: TermId) -> TermId {
    let c = a.mk_const0(C_DW_LOAD_U64);
    mk_app2(a, c, s, addr)
}

pub fn mk_dw_store_u64(a: &mut HolArena, s: TermId, addr: TermId, v: TermId) -> TermId {
    let c = a.mk_const0(C_DW_STORE_U64);
    mk_app3(a, c, s, addr, v)
}

pub fn mk_dw_grow(a: &mut HolArena, s: TermId, delta_pages: TermId) -> TermId {
    let c = a.mk_const0(C_DW_GROW);
    mk_app2(a, c, s, delta_pages)
}

pub fn mk_stack_types(a: &mut HolArena, stk: TermId) -> TermId {
    let c = a.mk_const0(C_STACK_TYPES);
    a.mk_app(c, stk)
}

pub fn mk_stack_has_type(a: &mut HolArena, stk: TermId, ts: TermId) -> TermId {
    let c = a.mk_const0(C_STACK_HAS_TYPE);
    mk_app2(a, c, stk, ts)
}

pub fn mk_op_preserves_type(a: &mut HolArena, op: TermId, ts1: TermId, ts2: TermId) -> TermId {
    let c = a.mk_const0(C_OP_PRESERVES_TYPE);
    mk_app3(a, c, op, ts1, ts2)
}

pub fn mk_stk_uncons(a: &mut HolArena, stk: TermId) -> TermId {
    let c = a.mk_const0(C_STK_UNCONS);
    a.mk_app(c, stk)
}

pub fn mk_stk_push_i32(a: &mut HolArena, v: TermId, stk: TermId) -> TermId {
    let c = a.mk_const0(C_STK_PUSH_I32);
    mk_app2(a, c, v, stk)
}

pub fn mk_stk_push_i64(a: &mut HolArena, v: TermId, stk: TermId) -> TermId {
    let c = a.mk_const0(C_STK_PUSH_I64);
    mk_app2(a, c, v, stk)
}

pub fn mk_stk_binop_i32(a: &mut HolArena, f: TermId, stk: TermId) -> TermId {
    let c = a.mk_const0(C_STK_BINOP_I32);
    mk_app2(a, c, f, stk)
}

pub fn mk_stk_binop_i64(a: &mut HolArena, f: TermId, stk: TermId) -> TermId {
    let c = a.mk_const0(C_STK_BINOP_I64);
    mk_app2(a, c, f, stk)
}

pub fn mk_stk_drop(a: &mut HolArena, stk: TermId) -> TermId {
    let c = a.mk_const0(C_STK_DROP);
    a.mk_app(c, stk)
}

// ============================================================================
// Deliverable 7: Memory Isolation & Bounded Growth Safety
// ============================================================================

struct MemIsolationPart {
    dw_load_u8_def: Hash,
    dw_load_u8_unfold: Hash,
    dw_store_u8_def: Hash,
    dw_store_u8_unfold: Hash,
    dw_load_u32_def: Hash,
    dw_load_u32_unfold: Hash,
    dw_store_u32_def: Hash,
    dw_store_u32_unfold: Hash,
    dw_load_u64_def: Hash,
    dw_load_u64_unfold: Hash,
    dw_store_u64_def: Hash,
    dw_store_u64_unfold: Hash,
    dw_grow_def: Hash,
    dw_grow_unfold: Hash,
    dw_mem_load_store_u8_same: Hash,
    dw_mem_load_store_u8_diff: Hash,
    dw_mem_load_store_u32_same: Hash,
    dw_mem_load_store_u32_disjoint: Hash,
    dw_mem_load_store_u64_same: Hash,
    dw_mem_load_store_u64_disjoint: Hash,
    dw_mem_store_u32_preserves_frame: Hash,
    dw_mem_grow_preserves_u32_in_bounds: Hash,
    dw_mem_grow_zero_init: Hash,
    dw_mem_grow_len_bounded: Hash,
    dw_mem_grow_preserves_max_pages: Hash,
}

#[allow(clippy::too_many_arguments)]
fn ref_dw_proj_mk(
    cp: &mut CombProof<'_>,
    rec: &RecordDefTypeHashes,
    field_idx: usize,
    pc_tm: TermId,
    stk_tm: TermId,
    mem_tm: TermId,
    halt_tm: TermId,
    fuel_tm: TermId,
) -> Result<Step, CombError> {
    let nat = ty_nat(cp.arena_mut());
    let wv = ty_wasm_val(cp.arena_mut());
    let stk_ty = ty_list(cp.arena_mut(), wv);
    let lm = ty_linmem(cp.arena_mut());
    let wout = ty_wasm_outcome(cp.arena_mut());
    let opt_out = ty_option(cp.arena_mut(), wout);
    let (v0, v1, v2, v3, v4) = (
        cp.arena_mut().mk_fvar(0, nat),
        cp.arena_mut().mk_fvar(1, stk_ty),
        cp.arena_mut().mk_fvar(2, lm),
        cp.arena_mut().mk_fvar(3, opt_out),
        cp.arena_mut().mk_fvar(4, nat),
    );
    let mk_t = mk_dw_state(cp.arena_mut(), v0, v1, v2, v3, v4);
    let (proj_ty, lhs, rhs) = match field_idx {
        0 => (nat, mk_dw_pc(cp.arena_mut(), mk_t), v0),
        1 => (stk_ty, mk_dw_stack(cp.arena_mut(), mk_t), v1),
        2 => (lm, mk_dw_mem(cp.arena_mut(), mk_t), v2),
        3 => (opt_out, mk_dw_halted(cp.arena_mut(), mk_t), v3),
        _ => (nat, mk_dw_fuel(cp.arena_mut(), mk_t), v4),
    };
    let s = cp.arena_mut().mk_eq_typed(proj_ty, lhs, rhs);
    let h = *rec
        .proj_mk
        .get(field_idx)
        .ok_or(CombError::Rule("missing dw_state proj_mk"))?;
    cp.use_lemma(
        h,
        s,
        vec![],
        vec![
            (0, nat, pc_tm),
            (1, stk_ty, stk_tm),
            (2, lm, mem_tm),
            (3, opt_out, halt_tm),
            (4, nat, fuel_tm),
        ],
    )
}

fn admit_mem_isolation_laws(
    core: &mut Core,
    pc: &ProofCombinatorHashes,
    linmem: &LinMemHashes,
    dw_rec: &RecordDefTypeHashes,
) -> Result<MemIsolationPart, CombError> {
    let l = &pc.na.nl.logic;

    let dw_load_u8_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let (st, nat) = (ty_dw_state(a), ty_nat(a));
        let (vs, va) = (a.mk_fvar(0, st), a.mk_fvar(1, nat));
        let m = mk_dw_mem(a, vs);
        let body = mk_mem_load_u8(a, m, va);
        Ok(mk_lam_many(a, &[(0, st), (1, nat)], body))
    };
    let dw_load_u8_def =
        admit_def_const_safe(core, C_DW_LOAD_U8, 0, register_detwasm_laws_sigs, dw_load_u8_rhs)?;
    let dw_load_u8_unfold = admit_unfold_safe(
        core,
        C_DW_LOAD_U8,
        0,
        dw_load_u8_def,
        |a| vec![ty_dw_state(a), ty_nat(a)],
        register_detwasm_laws_sigs,
        dw_load_u8_rhs,
    )?;

    let dw_store_u8_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let (st, nat, t8) = (ty_dw_state(a), ty_nat(a), ty_bv8(a));
        let (vs, va, vv) = (a.mk_fvar(0, st), a.mk_fvar(1, nat), a.mk_fvar(2, t8));
        let pc_s = mk_dw_pc(a, vs);
        let stk_s = mk_dw_stack(a, vs);
        let m_s = mk_dw_mem(a, vs);
        let m2 = mk_mem_store_u8(a, m_s, va, vv);
        let h_s = mk_dw_halted(a, vs);
        let f_s = mk_dw_fuel(a, vs);
        let body = mk_dw_state(a, pc_s, stk_s, m2, h_s, f_s);
        Ok(mk_lam_many(a, &[(0, st), (1, nat), (2, t8)], body))
    };
    let dw_store_u8_def =
        admit_def_const_safe(core, C_DW_STORE_U8, 0, register_detwasm_laws_sigs, dw_store_u8_rhs)?;
    let dw_store_u8_unfold = admit_unfold_safe(
        core,
        C_DW_STORE_U8,
        0,
        dw_store_u8_def,
        |a| vec![ty_dw_state(a), ty_nat(a), ty_bv8(a)],
        register_detwasm_laws_sigs,
        dw_store_u8_rhs,
    )?;

    let dw_load_u32_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let (st, nat) = (ty_dw_state(a), ty_nat(a));
        let (vs, va) = (a.mk_fvar(0, st), a.mk_fvar(1, nat));
        let m = mk_dw_mem(a, vs);
        let body = mk_mem_load_u32_le(a, m, va);
        Ok(mk_lam_many(a, &[(0, st), (1, nat)], body))
    };
    let dw_load_u32_def =
        admit_def_const_safe(core, C_DW_LOAD_U32, 0, register_detwasm_laws_sigs, dw_load_u32_rhs)?;
    let dw_load_u32_unfold = admit_unfold_safe(
        core,
        C_DW_LOAD_U32,
        0,
        dw_load_u32_def,
        |a| vec![ty_dw_state(a), ty_nat(a)],
        register_detwasm_laws_sigs,
        dw_load_u32_rhs,
    )?;

    let dw_store_u32_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let (st, nat, t32) = (ty_dw_state(a), ty_nat(a), ty_bv32(a));
        let (vs, va, vv) = (a.mk_fvar(0, st), a.mk_fvar(1, nat), a.mk_fvar(2, t32));
        let pc_s = mk_dw_pc(a, vs);
        let stk_s = mk_dw_stack(a, vs);
        let m_s = mk_dw_mem(a, vs);
        let m2 = mk_mem_store_u32_le(a, m_s, va, vv);
        let h_s = mk_dw_halted(a, vs);
        let f_s = mk_dw_fuel(a, vs);
        let body = mk_dw_state(a, pc_s, stk_s, m2, h_s, f_s);
        Ok(mk_lam_many(a, &[(0, st), (1, nat), (2, t32)], body))
    };
    let dw_store_u32_def = admit_def_const_safe(
        core,
        C_DW_STORE_U32,
        0,
        register_detwasm_laws_sigs,
        dw_store_u32_rhs,
    )?;
    let dw_store_u32_unfold = admit_unfold_safe(
        core,
        C_DW_STORE_U32,
        0,
        dw_store_u32_def,
        |a| vec![ty_dw_state(a), ty_nat(a), ty_bv32(a)],
        register_detwasm_laws_sigs,
        dw_store_u32_rhs,
    )?;

    let dw_load_u64_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let (st, nat) = (ty_dw_state(a), ty_nat(a));
        let (vs, va) = (a.mk_fvar(0, st), a.mk_fvar(1, nat));
        let m = mk_dw_mem(a, vs);
        let body = mk_mem_load_u64_le(a, m, va);
        Ok(mk_lam_many(a, &[(0, st), (1, nat)], body))
    };
    let dw_load_u64_def =
        admit_def_const_safe(core, C_DW_LOAD_U64, 0, register_detwasm_laws_sigs, dw_load_u64_rhs)?;
    let dw_load_u64_unfold = admit_unfold_safe(
        core,
        C_DW_LOAD_U64,
        0,
        dw_load_u64_def,
        |a| vec![ty_dw_state(a), ty_nat(a)],
        register_detwasm_laws_sigs,
        dw_load_u64_rhs,
    )?;

    let dw_store_u64_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let (st, nat, t64) = (ty_dw_state(a), ty_nat(a), ty_bv64(a));
        let (vs, va, vv) = (a.mk_fvar(0, st), a.mk_fvar(1, nat), a.mk_fvar(2, t64));
        let pc_s = mk_dw_pc(a, vs);
        let stk_s = mk_dw_stack(a, vs);
        let m_s = mk_dw_mem(a, vs);
        let m2 = mk_mem_store_u64_le(a, m_s, va, vv);
        let h_s = mk_dw_halted(a, vs);
        let f_s = mk_dw_fuel(a, vs);
        let body = mk_dw_state(a, pc_s, stk_s, m2, h_s, f_s);
        Ok(mk_lam_many(a, &[(0, st), (1, nat), (2, t64)], body))
    };
    let dw_store_u64_def = admit_def_const_safe(
        core,
        C_DW_STORE_U64,
        0,
        register_detwasm_laws_sigs,
        dw_store_u64_rhs,
    )?;
    let dw_store_u64_unfold = admit_unfold_safe(
        core,
        C_DW_STORE_U64,
        0,
        dw_store_u64_def,
        |a| vec![ty_dw_state(a), ty_nat(a), ty_bv64(a)],
        register_detwasm_laws_sigs,
        dw_store_u64_rhs,
    )?;

    let dw_grow_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let (st, nat) = (ty_dw_state(a), ty_nat(a));
        let (vs, vd) = (a.mk_fvar(0, st), a.mk_fvar(1, nat));
        let pc_s = mk_dw_pc(a, vs);
        let stk_s = mk_dw_stack(a, vs);
        let m_s = mk_dw_mem(a, vs);
        let m2 = mk_mem_grow_bounded(a, m_s, vd);
        let h_s = mk_dw_halted(a, vs);
        let f_s = mk_dw_fuel(a, vs);
        let body = mk_dw_state(a, pc_s, stk_s, m2, h_s, f_s);
        Ok(mk_lam_many(a, &[(0, st), (1, nat)], body))
    };
    let dw_grow_def =
        admit_def_const_safe(core, C_DW_GROW, 0, register_detwasm_laws_sigs, dw_grow_rhs)?;
    let dw_grow_unfold = admit_unfold_safe(
        core,
        C_DW_GROW,
        0,
        dw_grow_def,
        |a| vec![ty_dw_state(a), ty_nat(a)],
        register_detwasm_laws_sigs,
        dw_grow_rhs,
    )?;

    // Helper: `DW_MEM (DW_STORE_* s a v) = MEM_STORE_* (DW_MEM s) a v`
    let derive_mem_of_store = |cp: &mut CombProof<'_>,
                               val_ty: TypeId,
                               store_unfold: Hash,
                               mk_dw_st: fn(&mut HolArena, TermId, TermId, TermId) -> TermId,
                               mk_lm_st: fn(&mut HolArena, TermId, TermId, TermId) -> TermId,
                               vs: TermId,
                               va: TermId,
                               vv: TermId|
     -> Result<Step, CombError> {
        let st = ty_dw_state(cp.arena_mut());
        let mem_c = cp.arena_mut().mk_const0(C_DW_MEM);
        let pc_s = mk_dw_pc(cp.arena_mut(), vs);
        let stk_s = mk_dw_stack(cp.arena_mut(), vs);
        let m_s = mk_dw_mem(cp.arena_mut(), vs);
        let m2 = mk_lm_st(cp.arena_mut(), m_s, va, vv);
        let h_s = mk_dw_halted(cp.arena_mut(), vs);
        let f_s = mk_dw_fuel(cp.arena_mut(), vs);
        let lhs = mk_dw_st(cp.arena_mut(), vs, va, vv);
        let rhs = mk_dw_state(cp.arena_mut(), pc_s, stk_s, m2, h_s, f_s);
        let u_s = cp.arena_mut().mk_eq_typed(st, lhs, rhs);
        let u = cp.ref_thm(store_unfold, u_s);
        let s1 = cp.app_eq(mem_c, u)?;
        let s2 = ref_dw_proj_mk(cp, dw_rec, 2, pc_s, stk_s, m2, h_s, f_s)?;
        let _ = val_ty;
        cp.trans(s1, s2)
    };

    // 7a. `dw_mem_load_store_u8_same`: `DW_LOAD_U8 (DW_STORE_U8 s a v) a = v`
    let dw_mem_load_store_u8_same = admit_factored_thm(core, register_detwasm_laws_sigs, |cp| {
        let (st, nat, t8, lm) = (
            ty_dw_state(cp.arena_mut()),
            ty_nat(cp.arena_mut()),
            ty_bv8(cp.arena_mut()),
            ty_linmem(cp.arena_mut()),
        );
        let (vs, va, vv) = (
            cp.arena_mut().mk_fvar(0, st),
            cp.arena_mut().mk_fvar(1, nat),
            cp.arena_mut().mk_fvar(2, t8),
        );
        let s_st = mk_dw_store_u8(cp.arena_mut(), vs, va, vv);
        let u_ld_s = {
            let lhs = mk_dw_load_u8(cp.arena_mut(), vs, va);
            let mv = mk_dw_mem(cp.arena_mut(), vs);
            let rhs = mk_mem_load_u8(cp.arena_mut(), mv, va);
            cp.arena_mut().mk_eq_typed(t8, lhs, rhs)
        };
        let s1 = cp.use_lemma(dw_load_u8_unfold, u_ld_s, vec![], vec![(0, st, s_st)])?;
        let mem_eq =
            derive_mem_of_store(cp, t8, dw_store_u8_unfold, mk_dw_store_u8, mk_mem_store_u8, vs, va, vv)?;
        let ld_c = cp.arena_mut().mk_const0(crate::linmem::C_MEM_LOAD_U8);
        let r_va = cp.refl(va)?;
        let s2 = cp.app2_eq(ld_c, mem_eq, r_va)?;
        let lm_s = {
            let (xm, xa, xv) = (
                cp.arena_mut().mk_fvar(0, lm),
                cp.arena_mut().mk_fvar(1, nat),
                cp.arena_mut().mk_fvar(2, t8),
            );
            let sm = mk_mem_store_u8(cp.arena_mut(), xm, xa, xv);
            let lhs = mk_mem_load_u8(cp.arena_mut(), sm, xa);
            cp.arena_mut().mk_eq_typed(t8, lhs, xv)
        };
        let m_s = mk_dw_mem(cp.arena_mut(), vs);
        let s3 = cp.use_lemma(
            linmem.mem_load_store_u8_same,
            lm_s,
            vec![],
            vec![(0, lm, m_s), (1, nat, va), (2, t8, vv)],
        )?;
        cp.trans_chain(&[s1, s2, s3])
    })?;

    // 7b. `dw_mem_load_store_u8_diff`: `~(b = a) ==> DW_LOAD_U8 (DW_STORE_U8 s a v) b = DW_LOAD_U8 s b`
    let dw_mem_load_store_u8_diff = admit_factored_thm(core, register_detwasm_laws_sigs, |cp| {
        let (st, nat, t8, lm) = (
            ty_dw_state(cp.arena_mut()),
            ty_nat(cp.arena_mut()),
            ty_bv8(cp.arena_mut()),
            ty_linmem(cp.arena_mut()),
        );
        let (vs, va, vv, vb) = (
            cp.arena_mut().mk_fvar(0, st),
            cp.arena_mut().mk_fvar(1, nat),
            cp.arena_mut().mk_fvar(2, t8),
            cp.arena_mut().mk_fvar(3, nat),
        );
        let eq_ba = cp.arena_mut().mk_eq_typed(nat, vb, va);
        let hyp = mk_c_not(cp.arena_mut(), eq_ba);
        let a_h = cp.assume(hyp);
        let s_st = mk_dw_store_u8(cp.arena_mut(), vs, va, vv);
        let u_ld_s = {
            let lhs = mk_dw_load_u8(cp.arena_mut(), vs, va);
            let mv = mk_dw_mem(cp.arena_mut(), vs);
            let rhs = mk_mem_load_u8(cp.arena_mut(), mv, va);
            cp.arena_mut().mk_eq_typed(t8, lhs, rhs)
        };
        let s1 = cp.use_lemma(dw_load_u8_unfold, u_ld_s, vec![], vec![(0, st, s_st), (1, nat, vb)])?;
        let mem_eq =
            derive_mem_of_store(cp, t8, dw_store_u8_unfold, mk_dw_store_u8, mk_mem_store_u8, vs, va, vv)?;
        let ld_c = cp.arena_mut().mk_const0(crate::linmem::C_MEM_LOAD_U8);
        let r_vb = cp.refl(vb)?;
        let s2 = cp.app2_eq(ld_c, mem_eq, r_vb)?;
        let lm_s = {
            let (xm, xa, xv, xb) = (
                cp.arena_mut().mk_fvar(0, lm),
                cp.arena_mut().mk_fvar(1, nat),
                cp.arena_mut().mk_fvar(2, t8),
                cp.arena_mut().mk_fvar(3, nat),
            );
            let eq_ba = cp.arena_mut().mk_eq_typed(nat, xb, xa);
            let h = mk_c_not(cp.arena_mut(), eq_ba);
            let sm = mk_mem_store_u8(cp.arena_mut(), xm, xa, xv);
            let lhs = mk_mem_load_u8(cp.arena_mut(), sm, xb);
            let rhs = mk_mem_load_u8(cp.arena_mut(), xm, xb);
            let eq = cp.arena_mut().mk_eq_typed(t8, lhs, rhs);
            mk_c_imp(cp.arena_mut(), h, eq)
        };
        let m_s = mk_dw_mem(cp.arena_mut(), vs);
        let lm_imp = cp.use_lemma(
            linmem.mem_load_store_u8_diff,
            lm_s,
            vec![],
            vec![(0, lm, m_s), (1, nat, va), (2, t8, vv), (3, nat, vb)],
        )?;
        let s3 = cp.mp(l, lm_imp, a_h)?;
        let u_orig = cp.use_lemma(dw_load_u8_unfold, u_ld_s, vec![], vec![(1, nat, vb)])?;
        let s4 = cp.sym(u_orig)?;
        let eq = cp.trans_chain(&[s1, s2, s3, s4])?;
        cp.disch(l, hyp, eq)
    })?;

    // 7c. `dw_mem_load_store_u32_same`: `DW_LOAD_U32 (DW_STORE_U32 s a v) a = v`
    let dw_mem_load_store_u32_same = admit_factored_thm(core, register_detwasm_laws_sigs, |cp| {
        let (st, nat, t32, lm) = (
            ty_dw_state(cp.arena_mut()),
            ty_nat(cp.arena_mut()),
            ty_bv32(cp.arena_mut()),
            ty_linmem(cp.arena_mut()),
        );
        let (vs, va, vv) = (
            cp.arena_mut().mk_fvar(0, st),
            cp.arena_mut().mk_fvar(1, nat),
            cp.arena_mut().mk_fvar(2, t32),
        );
        let s_st = mk_dw_store_u32(cp.arena_mut(), vs, va, vv);
        let u_ld_s = {
            let lhs = mk_dw_load_u32(cp.arena_mut(), vs, va);
            let mv = mk_dw_mem(cp.arena_mut(), vs);
            let rhs = mk_mem_load_u32_le(cp.arena_mut(), mv, va);
            cp.arena_mut().mk_eq_typed(t32, lhs, rhs)
        };
        let s1 = cp.use_lemma(dw_load_u32_unfold, u_ld_s, vec![], vec![(0, st, s_st)])?;
        let mem_eq = derive_mem_of_store(
            cp,
            t32,
            dw_store_u32_unfold,
            mk_dw_store_u32,
            mk_mem_store_u32_le,
            vs,
            va,
            vv,
        )?;
        let ld_c = cp.arena_mut().mk_const0(crate::linmem::C_MEM_LOAD_U32_LE);
        let r_va = cp.refl(va)?;
        let s2 = cp.app2_eq(ld_c, mem_eq, r_va)?;
        let lm_s = {
            let (xm, xa, xv) = (
                cp.arena_mut().mk_fvar(0, lm),
                cp.arena_mut().mk_fvar(1, nat),
                cp.arena_mut().mk_fvar(2, t32),
            );
            let sm = mk_mem_store_u32_le(cp.arena_mut(), xm, xa, xv);
            let lhs = mk_mem_load_u32_le(cp.arena_mut(), sm, xa);
            cp.arena_mut().mk_eq_typed(t32, lhs, xv)
        };
        let m_s = mk_dw_mem(cp.arena_mut(), vs);
        let s3 = cp.use_lemma(
            linmem.mem_load_store_u32_same,
            lm_s,
            vec![],
            vec![(0, lm, m_s), (1, nat, va), (2, t32, vv)],
        )?;
        cp.trans_chain(&[s1, s2, s3])
    })?;

    // 7d. `dw_mem_load_store_u32_disjoint`:
    // `(b + 4 <= a \/ a + 4 <= b) ==> DW_LOAD_U32 (DW_STORE_U32 s a v) b = DW_LOAD_U32 s b`
    let dw_mem_load_store_u32_disjoint = admit_factored_thm(core, register_detwasm_laws_sigs, |cp| {
        let (st, nat, t32, lm) = (
            ty_dw_state(cp.arena_mut()),
            ty_nat(cp.arena_mut()),
            ty_bv32(cp.arena_mut()),
            ty_linmem(cp.arena_mut()),
        );
        let (vs, va, vv, vb) = (
            cp.arena_mut().mk_fvar(0, st),
            cp.arena_mut().mk_fvar(1, nat),
            cp.arena_mut().mk_fvar(2, t32),
            cp.arena_mut().mk_fvar(3, nat),
        );
        let n4 = mk_nat_numeral(cp.arena_mut(), 4);
        let b4 = mk_nat_add(cp.arena_mut(), vb, n4);
        let a4 = mk_nat_add(cp.arena_mut(), va, n4);
        let h_l = mk_nat_le(cp.arena_mut(), b4, va);
        let h_r = mk_nat_le(cp.arena_mut(), a4, vb);
        let hyp = mk_c_or(cp.arena_mut(), h_l, h_r);
        let a_h = cp.assume(hyp);

        let s_st = mk_dw_store_u32(cp.arena_mut(), vs, va, vv);
        let u_ld_s = {
            let lhs = mk_dw_load_u32(cp.arena_mut(), vs, va);
            let mv = mk_dw_mem(cp.arena_mut(), vs);
            let rhs = mk_mem_load_u32_le(cp.arena_mut(), mv, va);
            cp.arena_mut().mk_eq_typed(t32, lhs, rhs)
        };
        let s1 = cp.use_lemma(dw_load_u32_unfold, u_ld_s, vec![], vec![(0, st, s_st), (1, nat, vb)])?;
        let mem_eq = derive_mem_of_store(
            cp,
            t32,
            dw_store_u32_unfold,
            mk_dw_store_u32,
            mk_mem_store_u32_le,
            vs,
            va,
            vv,
        )?;
        let ld_c = cp.arena_mut().mk_const0(crate::linmem::C_MEM_LOAD_U32_LE);
        let r_vb = cp.refl(vb)?;
        let s2 = cp.app2_eq(ld_c, mem_eq, r_vb)?;
        let lm_s = {
            let (xm, xa, xv, xb) = (
                cp.arena_mut().mk_fvar(0, lm),
                cp.arena_mut().mk_fvar(1, nat),
                cp.arena_mut().mk_fvar(2, t32),
                cp.arena_mut().mk_fvar(3, nat),
            );
            let xb4 = mk_nat_add(cp.arena_mut(), xb, n4);
            let xa4 = mk_nat_add(cp.arena_mut(), xa, n4);
            let hl = mk_nat_le(cp.arena_mut(), xb4, xa);
            let hr = mk_nat_le(cp.arena_mut(), xa4, xb);
            let h = mk_c_or(cp.arena_mut(), hl, hr);
            let sm = mk_mem_store_u32_le(cp.arena_mut(), xm, xa, xv);
            let lhs = mk_mem_load_u32_le(cp.arena_mut(), sm, xb);
            let rhs = mk_mem_load_u32_le(cp.arena_mut(), xm, xb);
            let eq = cp.arena_mut().mk_eq_typed(t32, lhs, rhs);
            mk_c_imp(cp.arena_mut(), h, eq)
        };
        let m_s = mk_dw_mem(cp.arena_mut(), vs);
        let lm_imp = cp.use_lemma(
            linmem.mem_load_store_u32_disjoint,
            lm_s,
            vec![],
            vec![(0, lm, m_s), (1, nat, va), (2, t32, vv), (3, nat, vb)],
        )?;
        let s3 = cp.mp(l, lm_imp, a_h)?;
        let u_orig = cp.use_lemma(dw_load_u32_unfold, u_ld_s, vec![], vec![(1, nat, vb)])?;
        let s4 = cp.sym(u_orig)?;
        let eq = cp.trans_chain(&[s1, s2, s3, s4])?;
        cp.disch(l, hyp, eq)
    })?;

    // 7e. `dw_mem_load_store_u64_same`: `DW_LOAD_U64 (DW_STORE_U64 s a v) a = v`
    let dw_mem_load_store_u64_same = admit_factored_thm(core, register_detwasm_laws_sigs, |cp| {
        let (st, nat, t64, lm) = (
            ty_dw_state(cp.arena_mut()),
            ty_nat(cp.arena_mut()),
            ty_bv64(cp.arena_mut()),
            ty_linmem(cp.arena_mut()),
        );
        let (vs, va, vv) = (
            cp.arena_mut().mk_fvar(0, st),
            cp.arena_mut().mk_fvar(1, nat),
            cp.arena_mut().mk_fvar(2, t64),
        );
        let s_st = mk_dw_store_u64(cp.arena_mut(), vs, va, vv);
        let u_ld_s = {
            let lhs = mk_dw_load_u64(cp.arena_mut(), vs, va);
            let mv = mk_dw_mem(cp.arena_mut(), vs);
            let rhs = mk_mem_load_u64_le(cp.arena_mut(), mv, va);
            cp.arena_mut().mk_eq_typed(t64, lhs, rhs)
        };
        let s1 = cp.use_lemma(dw_load_u64_unfold, u_ld_s, vec![], vec![(0, st, s_st)])?;
        let mem_eq = derive_mem_of_store(
            cp,
            t64,
            dw_store_u64_unfold,
            mk_dw_store_u64,
            mk_mem_store_u64_le,
            vs,
            va,
            vv,
        )?;
        let ld_c = cp.arena_mut().mk_const0(crate::linmem::C_MEM_LOAD_U64_LE);
        let r_va = cp.refl(va)?;
        let s2 = cp.app2_eq(ld_c, mem_eq, r_va)?;
        let lm_s = {
            let (xm, xa, xv) = (
                cp.arena_mut().mk_fvar(0, lm),
                cp.arena_mut().mk_fvar(1, nat),
                cp.arena_mut().mk_fvar(2, t64),
            );
            let sm = mk_mem_store_u64_le(cp.arena_mut(), xm, xa, xv);
            let lhs = mk_mem_load_u64_le(cp.arena_mut(), sm, xa);
            cp.arena_mut().mk_eq_typed(t64, lhs, xv)
        };
        let m_s = mk_dw_mem(cp.arena_mut(), vs);
        let s3 = cp.use_lemma(
            linmem.mem_load_store_u64_same,
            lm_s,
            vec![],
            vec![(0, lm, m_s), (1, nat, va), (2, t64, vv)],
        )?;
        cp.trans_chain(&[s1, s2, s3])
    })?;

    // 7f. `dw_mem_load_store_u64_disjoint`:
    // `(b + 8 <= a \/ a + 8 <= b) ==> DW_LOAD_U64 (DW_STORE_U64 s a v) b = DW_LOAD_U64 s b`
    let dw_mem_load_store_u64_disjoint = admit_factored_thm(core, register_detwasm_laws_sigs, |cp| {
        let (st, nat, t64, lm) = (
            ty_dw_state(cp.arena_mut()),
            ty_nat(cp.arena_mut()),
            ty_bv64(cp.arena_mut()),
            ty_linmem(cp.arena_mut()),
        );
        let (vs, va, vv, vb) = (
            cp.arena_mut().mk_fvar(0, st),
            cp.arena_mut().mk_fvar(1, nat),
            cp.arena_mut().mk_fvar(2, t64),
            cp.arena_mut().mk_fvar(3, nat),
        );
        let n8 = mk_nat_numeral(cp.arena_mut(), 8);
        let b8 = mk_nat_add(cp.arena_mut(), vb, n8);
        let a8 = mk_nat_add(cp.arena_mut(), va, n8);
        let h_l = mk_nat_le(cp.arena_mut(), b8, va);
        let h_r = mk_nat_le(cp.arena_mut(), a8, vb);
        let hyp = mk_c_or(cp.arena_mut(), h_l, h_r);
        let a_h = cp.assume(hyp);

        let s_st = mk_dw_store_u64(cp.arena_mut(), vs, va, vv);
        let u_ld_s = {
            let lhs = mk_dw_load_u64(cp.arena_mut(), vs, va);
            let mv = mk_dw_mem(cp.arena_mut(), vs);
            let rhs = mk_mem_load_u64_le(cp.arena_mut(), mv, va);
            cp.arena_mut().mk_eq_typed(t64, lhs, rhs)
        };
        let s1 = cp.use_lemma(dw_load_u64_unfold, u_ld_s, vec![], vec![(0, st, s_st), (1, nat, vb)])?;
        let mem_eq = derive_mem_of_store(
            cp,
            t64,
            dw_store_u64_unfold,
            mk_dw_store_u64,
            mk_mem_store_u64_le,
            vs,
            va,
            vv,
        )?;
        let ld_c = cp.arena_mut().mk_const0(crate::linmem::C_MEM_LOAD_U64_LE);
        let r_vb = cp.refl(vb)?;
        let s2 = cp.app2_eq(ld_c, mem_eq, r_vb)?;
        let lm_s = {
            let (xm, xa, xv, xb) = (
                cp.arena_mut().mk_fvar(0, lm),
                cp.arena_mut().mk_fvar(1, nat),
                cp.arena_mut().mk_fvar(2, t64),
                cp.arena_mut().mk_fvar(3, nat),
            );
            let xb8 = mk_nat_add(cp.arena_mut(), xb, n8);
            let xa8 = mk_nat_add(cp.arena_mut(), xa, n8);
            let hl = mk_nat_le(cp.arena_mut(), xb8, xa);
            let hr = mk_nat_le(cp.arena_mut(), xa8, xb);
            let h = mk_c_or(cp.arena_mut(), hl, hr);
            let sm = mk_mem_store_u64_le(cp.arena_mut(), xm, xa, xv);
            let lhs = mk_mem_load_u64_le(cp.arena_mut(), sm, xb);
            let rhs = mk_mem_load_u64_le(cp.arena_mut(), xm, xb);
            let eq = cp.arena_mut().mk_eq_typed(t64, lhs, rhs);
            mk_c_imp(cp.arena_mut(), h, eq)
        };
        let m_s = mk_dw_mem(cp.arena_mut(), vs);
        let lm_imp = cp.use_lemma(
            linmem.mem_load_store_u64_disjoint,
            lm_s,
            vec![],
            vec![(0, lm, m_s), (1, nat, va), (2, t64, vv), (3, nat, vb)],
        )?;
        let s3 = cp.mp(l, lm_imp, a_h)?;
        let u_orig = cp.use_lemma(dw_load_u64_unfold, u_ld_s, vec![], vec![(1, nat, vb)])?;
        let s4 = cp.sym(u_orig)?;
        let eq = cp.trans_chain(&[s1, s2, s3, s4])?;
        cp.disch(l, hyp, eq)
    })?;

    // 7g. `dw_mem_store_u32_preserves_frame`:
    // `DW_PC (store s a v) = DW_PC s /\ DW_STACK (store s a v) = DW_STACK s /\ DW_HALTED (store s a v) = DW_HALTED s /\ DW_FUEL (store s a v) = DW_FUEL s /\ MEM_LEN (DW_MEM (store s a v)) = MEM_LEN (DW_MEM s)`
    let dw_mem_store_u32_preserves_frame = admit_factored_thm(core, register_detwasm_laws_sigs, |cp| {
        let (st, nat, t32, lm) = (
            ty_dw_state(cp.arena_mut()),
            ty_nat(cp.arena_mut()),
            ty_bv32(cp.arena_mut()),
            ty_linmem(cp.arena_mut()),
        );
        let (vs, va, vv) = (
            cp.arena_mut().mk_fvar(0, st),
            cp.arena_mut().mk_fvar(1, nat),
            cp.arena_mut().mk_fvar(2, t32),
        );
        let pc_s = mk_dw_pc(cp.arena_mut(), vs);
        let stk_s = mk_dw_stack(cp.arena_mut(), vs);
        let m_s = mk_dw_mem(cp.arena_mut(), vs);
        let m2 = mk_mem_store_u32_le(cp.arena_mut(), m_s, va, vv);
        let h_s = mk_dw_halted(cp.arena_mut(), vs);
        let f_s = mk_dw_fuel(cp.arena_mut(), vs);
        let lhs = mk_dw_store_u32(cp.arena_mut(), vs, va, vv);
        let rhs = mk_dw_state(cp.arena_mut(), pc_s, stk_s, m2, h_s, f_s);
        let u_s = cp.arena_mut().mk_eq_typed(st, lhs, rhs);
        let u = cp.ref_thm(dw_store_u32_unfold, u_s);

        let pc_c = cp.arena_mut().mk_const0(C_DW_PC);
        let stk_c = cp.arena_mut().mk_const0(C_DW_STACK);
        let mem_c = cp.arena_mut().mk_const0(C_DW_MEM);
        let halt_c = cp.arena_mut().mk_const0(C_DW_HALTED);
        let fuel_c = cp.arena_mut().mk_const0(C_DW_FUEL);
        let len_c = cp.arena_mut().mk_const0(crate::linmem::C_MEM_LEN);

        let a_pc = cp.app_eq(pc_c, u)?;
        let p_pc = ref_dw_proj_mk(cp, dw_rec, 0, pc_s, stk_s, m2, h_s, f_s)?;
        let e_pc = cp.trans(a_pc, p_pc)?;
        let a_stk = cp.app_eq(stk_c, u)?;
        let p_stk = ref_dw_proj_mk(cp, dw_rec, 1, pc_s, stk_s, m2, h_s, f_s)?;
        let e_stk = cp.trans(a_stk, p_stk)?;
        let a_mem = cp.app_eq(mem_c, u)?;
        let p_mem = ref_dw_proj_mk(cp, dw_rec, 2, pc_s, stk_s, m2, h_s, f_s)?;
        let e_mem = cp.trans(a_mem, p_mem)?;
        let a_halt = cp.app_eq(halt_c, u)?;
        let p_halt = ref_dw_proj_mk(cp, dw_rec, 3, pc_s, stk_s, m2, h_s, f_s)?;
        let e_halt = cp.trans(a_halt, p_halt)?;
        let a_fuel = cp.app_eq(fuel_c, u)?;
        let p_fuel = ref_dw_proj_mk(cp, dw_rec, 4, pc_s, stk_s, m2, h_s, f_s)?;
        let e_fuel = cp.trans(a_fuel, p_fuel)?;

        let len_s = {
            let (xm, xa, xv) = (
                cp.arena_mut().mk_fvar(0, lm),
                cp.arena_mut().mk_fvar(1, nat),
                cp.arena_mut().mk_fvar(2, t32),
            );
            let sm = mk_mem_store_u32_le(cp.arena_mut(), xm, xa, xv);
            let l1 = mk_mem_len(cp.arena_mut(), sm);
            let l2 = mk_mem_len(cp.arena_mut(), xm);
            cp.arena_mut().mk_eq_typed(nat, l1, l2)
        };
        let len_m2 = cp.use_lemma(
            linmem.mem_store_u32_preserves_len,
            len_s,
            vec![],
            vec![(0, lm, m_s), (1, nat, va), (2, t32, vv)],
        )?;
        let len_app = cp.app_eq(len_c, e_mem)?;
        let e_len = cp.trans(len_app, len_m2)?;

        let c45 = cp.conj(l, e_fuel, e_len)?;
        let c345 = cp.conj(l, e_halt, c45)?;
        let c2345 = cp.conj(l, e_stk, c345)?;
        cp.conj(l, e_pc, c2345)
    })?;

    // Helper: `DW_MEM (DW_GROW s d) = MEM_GROW_BOUNDED (DW_MEM s) d`
    let derive_mem_of_grow = |cp: &mut CombProof<'_>, vs: TermId, vd: TermId| -> Result<Step, CombError> {
        let st = ty_dw_state(cp.arena_mut());
        let mem_c = cp.arena_mut().mk_const0(C_DW_MEM);
        let pc_s = mk_dw_pc(cp.arena_mut(), vs);
        let stk_s = mk_dw_stack(cp.arena_mut(), vs);
        let m_s = mk_dw_mem(cp.arena_mut(), vs);
        let m2 = mk_mem_grow_bounded(cp.arena_mut(), m_s, vd);
        let h_s = mk_dw_halted(cp.arena_mut(), vs);
        let f_s = mk_dw_fuel(cp.arena_mut(), vs);
        let lhs = mk_dw_grow(cp.arena_mut(), vs, vd);
        let rhs = mk_dw_state(cp.arena_mut(), pc_s, stk_s, m2, h_s, f_s);
        let u_s = cp.arena_mut().mk_eq_typed(st, lhs, rhs);
        let u = cp.ref_thm(dw_grow_unfold, u_s);
        let s1 = cp.app_eq(mem_c, u)?;
        let s2 = ref_dw_proj_mk(cp, dw_rec, 2, pc_s, stk_s, m2, h_s, f_s)?;
        cp.trans(s1, s2)
    };

    // 7h. `dw_mem_grow_preserves_u32_in_bounds`:
    // `a + 4 <= MEM_LEN (DW_MEM s) ==> DW_LOAD_U32 (DW_GROW s d) a = DW_LOAD_U32 s a`
    let dw_mem_grow_preserves_u32_in_bounds = admit_factored_thm(core, register_detwasm_laws_sigs, |cp| {
        let (st, nat, t32, lm) = (
            ty_dw_state(cp.arena_mut()),
            ty_nat(cp.arena_mut()),
            ty_bv32(cp.arena_mut()),
            ty_linmem(cp.arena_mut()),
        );
        let (vs, vd, va) = (
            cp.arena_mut().mk_fvar(0, st),
            cp.arena_mut().mk_fvar(1, nat),
            cp.arena_mut().mk_fvar(2, nat),
        );
        let m_s = mk_dw_mem(cp.arena_mut(), vs);
        let cur_len = mk_mem_len(cp.arena_mut(), m_s);
        let n4 = mk_nat_numeral(cp.arena_mut(), 4);
        let a4 = mk_nat_add(cp.arena_mut(), va, n4);
        let hyp = mk_nat_le(cp.arena_mut(), a4, cur_len);
        let a_h = cp.assume(hyp);

        let gs = mk_dw_grow(cp.arena_mut(), vs, vd);
        let u_ld_s = {
            let x0 = cp.arena_mut().mk_fvar(0, st);
            let x1 = cp.arena_mut().mk_fvar(1, nat);
            let lhs = mk_dw_load_u32(cp.arena_mut(), x0, x1);
            let m0 = mk_dw_mem(cp.arena_mut(), x0);
            let rhs = mk_mem_load_u32_le(cp.arena_mut(), m0, x1);
            cp.arena_mut().mk_eq_typed(t32, lhs, rhs)
        };
        let s1 = cp.use_lemma(dw_load_u32_unfold, u_ld_s, vec![], vec![(0, st, gs), (1, nat, va)])?;
        let mem_eq = derive_mem_of_grow(cp, vs, vd)?;
        let ld_c = cp.arena_mut().mk_const0(crate::linmem::C_MEM_LOAD_U32_LE);
        let r_va = cp.refl(va)?;
        let s2 = cp.app2_eq(ld_c, mem_eq, r_va)?;

        let lm_s = {
            let (xm, xd, xa) = (
                cp.arena_mut().mk_fvar(0, lm),
                cp.arena_mut().mk_fvar(1, nat),
                cp.arena_mut().mk_fvar(2, nat),
            );
            let ml = mk_mem_len(cp.arena_mut(), xm);
            let xa4 = mk_nat_add(cp.arena_mut(), xa, n4);
            let h = mk_nat_le(cp.arena_mut(), xa4, ml);
            let gm = mk_mem_grow_bounded(cp.arena_mut(), xm, xd);
            let lhs = mk_mem_load_u32_le(cp.arena_mut(), gm, xa);
            let rhs = mk_mem_load_u32_le(cp.arena_mut(), xm, xa);
            let eq = cp.arena_mut().mk_eq_typed(t32, lhs, rhs);
            mk_c_imp(cp.arena_mut(), h, eq)
        };
        let lm_imp = cp.use_lemma(
            linmem.mem_grow_preserves_u32_in_bounds,
            lm_s,
            vec![],
            vec![(0, lm, m_s), (1, nat, vd), (2, nat, va)],
        )?;
        let s3 = cp.mp(l, lm_imp, a_h)?;
        let u_orig = cp.use_lemma(dw_load_u32_unfold, u_ld_s, vec![], vec![(0, st, vs), (1, nat, va)])?;
        let s4 = cp.sym(u_orig)?;
        let eq = cp.trans_chain(&[s1, s2, s3, s4])?;
        cp.disch(l, hyp, eq)
    })?;

    // 7i. `dw_mem_grow_zero_init`:
    // `(MEM_LEN (DW_MEM s) + d * PAGE_SIZE <= MEM_MAX_PAGES (DW_MEM s) * PAGE_SIZE) ==> (MEM_LEN (DW_MEM s) <= i) ==> DW_LOAD_U8 (DW_GROW s d) i = BV8_ZERO`
    let dw_mem_grow_zero_init = admit_factored_thm(core, register_detwasm_laws_sigs, |cp| {
        let (st, nat, t8, lm) = (
            ty_dw_state(cp.arena_mut()),
            ty_nat(cp.arena_mut()),
            ty_bv8(cp.arena_mut()),
            ty_linmem(cp.arena_mut()),
        );
        let (vs, vd, vi) = (
            cp.arena_mut().mk_fvar(0, st),
            cp.arena_mut().mk_fvar(1, nat),
            cp.arena_mut().mk_fvar(2, nat),
        );
        let m_s = mk_dw_mem(cp.arena_mut(), vs);
        let ps = mk_page_size(cp.arena_mut());
        let cur_len = mk_mem_len(cp.arena_mut(), m_s);
        let max_p = mk_mem_max_pages(cp.arena_mut(), m_s);
        let d_ps = mk_nat_mul(cp.arena_mut(), vd, ps);
        let new_len = mk_nat_add(cp.arena_mut(), cur_len, d_ps);
        let max_b = mk_nat_mul(cp.arena_mut(), max_p, ps);
        let h1 = mk_nat_le(cp.arena_mut(), new_len, max_b);
        let h2 = mk_nat_le(cp.arena_mut(), cur_len, vi);
        let a_h1 = cp.assume(h1);
        let a_h2 = cp.assume(h2);

        let gs = mk_dw_grow(cp.arena_mut(), vs, vd);
        let u_ld_s = {
            let x0 = cp.arena_mut().mk_fvar(0, st);
            let x1 = cp.arena_mut().mk_fvar(1, nat);
            let lhs = mk_dw_load_u8(cp.arena_mut(), x0, x1);
            let m0 = mk_dw_mem(cp.arena_mut(), x0);
            let rhs = mk_mem_load_u8(cp.arena_mut(), m0, x1);
            cp.arena_mut().mk_eq_typed(t8, lhs, rhs)
        };
        let s1 = cp.use_lemma(dw_load_u8_unfold, u_ld_s, vec![], vec![(0, st, gs), (1, nat, vi)])?;
        let mem_eq = derive_mem_of_grow(cp, vs, vd)?;
        let ld_c = cp.arena_mut().mk_const0(crate::linmem::C_MEM_LOAD_U8);
        let r_vi = cp.refl(vi)?;
        let s2 = cp.app2_eq(ld_c, mem_eq, r_vi)?;

        let lm_s = {
            let (xm, xd, xi) = (
                cp.arena_mut().mk_fvar(0, lm),
                cp.arena_mut().mk_fvar(1, nat),
                cp.arena_mut().mk_fvar(2, nat),
            );
            let cl = mk_mem_len(cp.arena_mut(), xm);
            let mp = mk_mem_max_pages(cp.arena_mut(), xm);
            let dp = mk_nat_mul(cp.arena_mut(), xd, ps);
            let nl = mk_nat_add(cp.arena_mut(), cl, dp);
            let mb = mk_nat_mul(cp.arena_mut(), mp, ps);
            let ih1 = mk_nat_le(cp.arena_mut(), nl, mb);
            let ih2 = mk_nat_le(cp.arena_mut(), cl, xi);
            let gm = mk_mem_grow_bounded(cp.arena_mut(), xm, xd);
            let lhs = mk_mem_load_u8(cp.arena_mut(), gm, xi);
            let z8 = mk_bv8_zero(cp.arena_mut());
            let eq = cp.arena_mut().mk_eq_typed(t8, lhs, z8);
            let i2 = mk_c_imp(cp.arena_mut(), ih2, eq);
            mk_c_imp(cp.arena_mut(), ih1, i2)
        };
        let lm_imp = cp.use_lemma(
            linmem.mem_grow_zero_init,
            lm_s,
            vec![],
            vec![(0, lm, m_s), (1, nat, vd), (2, nat, vi)],
        )?;
        let s3 = cp.mp_many(l, lm_imp, &[a_h1, a_h2])?;
        let eq = cp.trans_chain(&[s1, s2, s3])?;
        cp.disch_many(l, &[h1, h2], eq)
    })?;

    // 7j. `dw_mem_grow_len_bounded`:
    // `MEM_LEN (DW_MEM s) <= MEM_MAX_PAGES (DW_MEM s) * PAGE_SIZE ==> MEM_LEN (DW_MEM (DW_GROW s d)) <= MEM_MAX_PAGES (DW_MEM (DW_GROW s d)) * PAGE_SIZE`
    let dw_mem_grow_len_bounded = admit_factored_thm(core, register_detwasm_laws_sigs, |cp| {
        let (st, nat, lm) = (
            ty_dw_state(cp.arena_mut()),
            ty_nat(cp.arena_mut()),
            ty_linmem(cp.arena_mut()),
        );
        let (vs, vd) = (cp.arena_mut().mk_fvar(0, st), cp.arena_mut().mk_fvar(1, nat));
        let m_s = mk_dw_mem(cp.arena_mut(), vs);
        let ps = mk_page_size(cp.arena_mut());
        let cur_len = mk_mem_len(cp.arena_mut(), m_s);
        let max_p = mk_mem_max_pages(cp.arena_mut(), m_s);
        let max_b = mk_nat_mul(cp.arena_mut(), max_p, ps);
        let hyp = mk_nat_le(cp.arena_mut(), cur_len, max_b);
        let a_h = cp.assume(hyp);

        let lm_bnd_s = {
            let (xm, xd) = (cp.arena_mut().mk_fvar(0, lm), cp.arena_mut().mk_fvar(1, nat));
            let cl = mk_mem_len(cp.arena_mut(), xm);
            let mp = mk_mem_max_pages(cp.arena_mut(), xm);
            let mb = mk_nat_mul(cp.arena_mut(), mp, ps);
            let ih = mk_nat_le(cp.arena_mut(), cl, mb);
            let gm = mk_mem_grow_bounded(cp.arena_mut(), xm, xd);
            let gl = mk_mem_len(cp.arena_mut(), gm);
            let concl = mk_nat_le(cp.arena_mut(), gl, mb);
            mk_c_imp(cp.arena_mut(), ih, concl)
        };
        let bnd_imp = cp.use_lemma(
            linmem.mem_grow_len_bounded,
            lm_bnd_s,
            vec![],
            vec![(0, lm, m_s), (1, nat, vd)],
        )?;
        let gm_le_mb = cp.mp(l, bnd_imp, a_h)?;

        // Rewrite `gm = DW_MEM (DW_GROW s d)` and `max_p = MEM_MAX_PAGES (DW_MEM (DW_GROW s d))`
        let mem_eq = derive_mem_of_grow(cp, vs, vd)?;
        let len_c = cp.arena_mut().mk_const0(crate::linmem::C_MEM_LEN);
        let mp_c = cp.arena_mut().mk_const0(crate::linmem::C_MEM_MAX_PAGES);
        let mul_c = cp.arena_mut().mk_const0(C_NAT_MUL);
        let le_c = cp.arena_mut().mk_const0(C_NAT_LE);
        let len_eq = cp.app_eq(len_c, mem_eq)?;

        let mp_pres_s = {
            let (xm, xd) = (cp.arena_mut().mk_fvar(0, lm), cp.arena_mut().mk_fvar(1, nat));
            let gm = mk_mem_grow_bounded(cp.arena_mut(), xm, xd);
            let lhs = mk_mem_max_pages(cp.arena_mut(), gm);
            let rhs = mk_mem_max_pages(cp.arena_mut(), xm);
            cp.arena_mut().mk_eq_typed(nat, lhs, rhs)
        };
        let mp_gm = cp.use_lemma(
            linmem.mem_grow_preserves_max_pages,
            mp_pres_s,
            vec![],
            vec![(0, lm, m_s), (1, nat, vd)],
        )?;
        let mp_app = cp.app_eq(mp_c, mem_eq)?;
        let mp_dw = cp.trans(mp_app, mp_gm)?;
        let r_ps = cp.refl(ps)?;
        let mb_eq = cp.app2_eq(mul_c, mp_dw, r_ps)?;
        let le_rew = cp.app2_eq(le_c, len_eq, mb_eq)?;
        let concl = cp.eq_mp_rev(le_rew, gm_le_mb)?;
        cp.disch(l, hyp, concl)
    })?;

    // 7k. `dw_mem_grow_preserves_max_pages`:
    // `MEM_MAX_PAGES (DW_MEM (DW_GROW s d)) = MEM_MAX_PAGES (DW_MEM s)`
    let dw_mem_grow_preserves_max_pages = admit_factored_thm(core, register_detwasm_laws_sigs, |cp| {
        let (st, nat, lm) = (
            ty_dw_state(cp.arena_mut()),
            ty_nat(cp.arena_mut()),
            ty_linmem(cp.arena_mut()),
        );
        let (vs, vd) = (cp.arena_mut().mk_fvar(0, st), cp.arena_mut().mk_fvar(1, nat));
        let m_s = mk_dw_mem(cp.arena_mut(), vs);
        let mem_eq = derive_mem_of_grow(cp, vs, vd)?;
        let mp_c = cp.arena_mut().mk_const0(crate::linmem::C_MEM_MAX_PAGES);
        let s1 = cp.app_eq(mp_c, mem_eq)?;
        let mp_pres_s = {
            let (xm, xd) = (cp.arena_mut().mk_fvar(0, lm), cp.arena_mut().mk_fvar(1, nat));
            let gm = mk_mem_grow_bounded(cp.arena_mut(), xm, xd);
            let lhs = mk_mem_max_pages(cp.arena_mut(), gm);
            let rhs = mk_mem_max_pages(cp.arena_mut(), xm);
            cp.arena_mut().mk_eq_typed(nat, lhs, rhs)
        };
        let s2 = cp.use_lemma(
            linmem.mem_grow_preserves_max_pages,
            mp_pres_s,
            vec![],
            vec![(0, lm, m_s), (1, nat, vd)],
        )?;
        cp.trans(s1, s2)
    })?;

    Ok(MemIsolationPart {
        dw_load_u8_def,
        dw_load_u8_unfold,
        dw_store_u8_def,
        dw_store_u8_unfold,
        dw_load_u32_def,
        dw_load_u32_unfold,
        dw_store_u32_def,
        dw_store_u32_unfold,
        dw_load_u64_def,
        dw_load_u64_unfold,
        dw_store_u64_def,
        dw_store_u64_unfold,
        dw_grow_def,
        dw_grow_unfold,
        dw_mem_load_store_u8_same,
        dw_mem_load_store_u8_diff,
        dw_mem_load_store_u32_same,
        dw_mem_load_store_u32_disjoint,
        dw_mem_load_store_u64_same,
        dw_mem_load_store_u64_disjoint,
        dw_mem_store_u32_preserves_frame,
        dw_mem_grow_preserves_u32_in_bounds,
        dw_mem_grow_zero_init,
        dw_mem_grow_len_bounded,
        dw_mem_grow_preserves_max_pages,
    })
}

// ============================================================================
// Deliverable 8: Operand Stack Type Soundness
// ============================================================================

struct TypeSoundnessPart {
    stack_types_def: Hash,
    stack_types_unfold: Hash,
    stack_has_type_def: Hash,
    stack_has_type_unfold: Hash,
    op_preserves_type_def: Hash,
    op_preserves_type_unfold: Hash,
    stk_uncons_def: Hash,
    stk_uncons_unfold: Hash,
    stk_push_i32_def: Hash,
    stk_push_i32_unfold: Hash,
    stk_push_i64_def: Hash,
    stk_push_i64_unfold: Hash,
    stk_binop_i32_def: Hash,
    stk_binop_i32_unfold: Hash,
    stk_binop_i64_def: Hash,
    stk_binop_i64_unfold: Hash,
    stk_drop_def: Hash,
    stk_drop_unfold: Hash,
    stack_types_nil: Hash,
    stack_types_cons: Hash,
    stk_list_cases: Hash,
    stk_uncons_nil: Hash,
    stk_uncons_cons: Hash,
    type_sound_push_i32: Hash,
    type_sound_push_i64: Hash,
    type_sound_drop: Hash,
    type_sound_binop_i32: Hash,
    type_sound_binop_i64: Hash,
    type_sound_seq: Hash,
    dw_step_n_type_sound: Hash,
}

fn ref_list_fold_nil(
    cp: &mut CombProof<'_>,
    pc: &ProofCombinatorHashes,
    elem: TypeId,
    acc: TypeId,
    base: TermId,
    step: TermId,
) -> Result<Step, CombError> {
    let tv0 = cp.arena_mut().ty_var(0);
    let tv1 = cp.arena_mut().ty_var(1);
    let fty0 = ty_fun_many(cp.arena_mut(), &[tv0, tv1], tv1);
    let fty = ty_fun_many(cp.arena_mut(), &[elem, acc], acc);
    let vb = cp.arena_mut().mk_fvar(0, tv1);
    let vf = cp.arena_mut().mk_fvar(1, fty0);
    let nil0 = mk_nil(cp.arena_mut(), tv0);
    let lhs = mk_list_fold(cp.arena_mut(), tv0, tv1, vb, vf, nil0);
    let s = cp.arena_mut().mk_eq_typed(tv1, lhs, vb);
    cp.use_lemma(
        pc.na.nl.list_fold_nil,
        s,
        vec![(0, elem), (1, acc)],
        vec![(0, acc, base), (1, fty, step)],
    )
}

#[allow(clippy::too_many_arguments)]
fn ref_list_fold_cons(
    cp: &mut CombProof<'_>,
    pc: &ProofCombinatorHashes,
    elem: TypeId,
    acc: TypeId,
    base: TermId,
    step: TermId,
    e: TermId,
    t: TermId,
) -> Result<Step, CombError> {
    let tv0 = cp.arena_mut().ty_var(0);
    let tv1 = cp.arena_mut().ty_var(1);
    let l0 = ty_list(cp.arena_mut(), tv0);
    let le = ty_list(cp.arena_mut(), elem);
    let fty0 = ty_fun_many(cp.arena_mut(), &[tv0, tv1], tv1);
    let fty = ty_fun_many(cp.arena_mut(), &[elem, acc], acc);
    let vb = cp.arena_mut().mk_fvar(0, tv1);
    let vf = cp.arena_mut().mk_fvar(1, fty0);
    let ve = cp.arena_mut().mk_fvar(2, tv0);
    let vt = cp.arena_mut().mk_fvar(3, l0);
    let cet = mk_cons(cp.arena_mut(), tv0, ve, vt);
    let lhs = mk_list_fold(cp.arena_mut(), tv0, tv1, vb, vf, cet);
    let ft = mk_list_fold(cp.arena_mut(), tv0, tv1, vb, vf, vt);
    let rhs = mk_app2(cp.arena_mut(), vf, ve, ft);
    let s = cp.arena_mut().mk_eq_typed(tv1, lhs, rhs);
    cp.use_lemma(
        pc.na.nl.list_fold_cons,
        s,
        vec![(0, elem), (1, acc)],
        vec![(0, acc, base), (1, fty, step), (2, elem, e), (3, le, t)],
    )
}

fn ref_list_cons_neq_nil(
    cp: &mut CombProof<'_>,
    pc: &ProofCombinatorHashes,
    elem: TypeId,
    e: TermId,
    t: TermId,
) -> Result<Step, CombError> {
    let tv0 = cp.arena_mut().ty_var(0);
    let l0 = ty_list(cp.arena_mut(), tv0);
    let le = ty_list(cp.arena_mut(), elem);
    let ve = cp.arena_mut().mk_fvar(0, tv0);
    let vt = cp.arena_mut().mk_fvar(1, l0);
    let cet = mk_cons(cp.arena_mut(), tv0, ve, vt);
    let nil0 = mk_nil(cp.arena_mut(), tv0);
    let eq = cp.arena_mut().mk_eq_typed(l0, cet, nil0);
    let s = mk_c_not(cp.arena_mut(), eq);
    cp.use_lemma(
        pc.na.nl.list_cons_neq_nil,
        s,
        vec![(0, elem)],
        vec![(0, elem, e), (1, le, t)],
    )
}

fn ref_list_cons_inj(
    cp: &mut CombProof<'_>,
    pc: &ProofCombinatorHashes,
    elem: TypeId,
    e1: TermId,
    t1: TermId,
    e2: TermId,
    t2: TermId,
) -> Result<Step, CombError> {
    let tv0 = cp.arena_mut().ty_var(0);
    let l0 = ty_list(cp.arena_mut(), tv0);
    let le = ty_list(cp.arena_mut(), elem);
    let (ve1, vt1, ve2, vt2) = (
        cp.arena_mut().mk_fvar(0, tv0),
        cp.arena_mut().mk_fvar(1, l0),
        cp.arena_mut().mk_fvar(2, tv0),
        cp.arena_mut().mk_fvar(3, l0),
    );
    let c1 = mk_cons(cp.arena_mut(), tv0, ve1, vt1);
    let c2 = mk_cons(cp.arena_mut(), tv0, ve2, vt2);
    let hyp = cp.arena_mut().mk_eq_typed(l0, c1, c2);
    let eq_e = cp.arena_mut().mk_eq_typed(tv0, ve1, ve2);
    let eq_t = cp.arena_mut().mk_eq_typed(l0, vt1, vt2);
    let both = mk_c_and(cp.arena_mut(), eq_e, eq_t);
    let s = mk_c_imp(cp.arena_mut(), hyp, both);
    cp.use_lemma(
        pc.na.nl.list_cons_inj,
        s,
        vec![(0, elem)],
        vec![(0, elem, e1), (1, le, t1), (2, elem, e2), (3, le, t2)],
    )
}

fn mk_uncons_reconstruct_fn(a: &mut HolArena) -> TermId {
    let wv = ty_wasm_val(a);
    let stk = ty_list(a, wv);
    let p_ty = ty_pair(a, wv, stk);
    let vp = a.mk_fvar(5, p_ty);
    let fp = mk_fst(a, wv, stk, vp);
    let sp = mk_snd(a, wv, stk, vp);
    let body = mk_cons(a, wv, fp, sp);
    mk_lam(a, 5, p_ty, body)
}

fn mk_uncons_step_fn(a: &mut HolArena) -> TermId {
    let wv = ty_wasm_val(a);
    let stk = ty_list(a, wv);
    let p_ty = ty_pair(a, wv, stk);
    let opt_p = ty_option(a, p_ty);
    let ve = a.mk_fvar(3, wv);
    let vacc = a.mk_fvar(4, opt_p);
    let nil_s = mk_nil(a, wv);
    let recon = mk_uncons_reconstruct_fn(a);
    let tail_s = mk_opt_case(a, p_ty, stk, vacc, nil_s, recon);
    let pr = mk_pair(a, wv, stk, ve, tail_s);
    let body = mk_some(a, p_ty, pr);
    mk_lam_many(a, &[(3, wv), (4, opt_p)], body)
}

fn admit_type_soundness_laws(
    core: &mut Core,
    pc: &ProofCombinatorHashes,
    vo: &ValOutcomePart,
    vm: &VmFuelIndDetPart,
) -> Result<TypeSoundnessPart, CombError> {
    let nl = &pc.na.nl;
    let l = &nl.logic;

    // 1. `STACK_TYPES`: `LIST_FOLD NIL (\v acc. CONS (WVAL_TYPE v) acc) stk`
    let stack_types_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let wv = ty_wasm_val(a);
        let vt = ty_wasm_valtype(a);
        let stk = ty_list(a, wv);
        let vtl = ty_list(a, vt);
        let vstk = a.mk_fvar(0, stk);
        let vv = a.mk_fvar(1, wv);
        let vacc = a.mk_fvar(2, vtl);
        let wt = mk_wval_type(a, vv);
        let cons_wt = mk_cons(a, vt, wt, vacc);
        let step = mk_lam_many(a, &[(1, wv), (2, vtl)], cons_wt);
        let nil_vt = mk_nil(a, vt);
        let body = mk_list_fold(a, wv, vtl, nil_vt, step, vstk);
        Ok(mk_lam(a, 0, stk, body))
    };
    let stack_types_def =
        admit_def_const_safe(core, C_STACK_TYPES, 0, register_detwasm_laws_sigs, stack_types_rhs)?;
    let stack_types_unfold = admit_unfold_safe(
        core,
        C_STACK_TYPES,
        0,
        stack_types_def,
        |a| {
            let wv = ty_wasm_val(a);
            vec![ty_list(a, wv)]
        },
        register_detwasm_laws_sigs,
        stack_types_rhs,
    )?;

    // 2. `STACK_HAS_TYPE stk ts := STACK_TYPES stk = ts`
    let stack_has_type_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let wv = ty_wasm_val(a);
        let vt = ty_wasm_valtype(a);
        let stk = ty_list(a, wv);
        let vtl = ty_list(a, vt);
        let (vstk, vts) = (a.mk_fvar(0, stk), a.mk_fvar(1, vtl));
        let st = mk_stack_types(a, vstk);
        let body = a.mk_eq_typed(vtl, st, vts);
        Ok(mk_lam_many(a, &[(0, stk), (1, vtl)], body))
    };
    let stack_has_type_def = admit_def_const_safe(
        core,
        C_STACK_HAS_TYPE,
        0,
        register_detwasm_laws_sigs,
        stack_has_type_rhs,
    )?;
    let stack_has_type_unfold = admit_unfold_safe(
        core,
        C_STACK_HAS_TYPE,
        0,
        stack_has_type_def,
        |a| {
            let wv = ty_wasm_val(a);
            let vt = ty_wasm_valtype(a);
            vec![ty_list(a, wv), ty_list(a, vt)]
        },
        register_detwasm_laws_sigs,
        stack_has_type_rhs,
    )?;

    // 3. `OP_PRESERVES_TYPE op ts1 ts2 := ∀ stk. STACK_HAS_TYPE stk ts1 ==> STACK_HAS_TYPE (op stk) ts2`
    let op_preserves_type_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let wv = ty_wasm_val(a);
        let vt = ty_wasm_valtype(a);
        let stk = ty_list(a, wv);
        let vtl = ty_list(a, vt);
        let op_ty = a.ty_fun(stk, stk);
        let (vop, vts1, vts2, vstk) = (
            a.mk_fvar(0, op_ty),
            a.mk_fvar(1, vtl),
            a.mk_fvar(2, vtl),
            a.mk_fvar(3, stk),
        );
        let h1 = mk_stack_has_type(a, vstk, vts1);
        let op_stk = a.mk_app(vop, vstk);
        let h2 = mk_stack_has_type(a, op_stk, vts2);
        let imp = mk_c_imp(a, h1, h2);
        let body = mk_c_forall(a, 3, stk, imp);
        Ok(mk_lam_many(a, &[(0, op_ty), (1, vtl), (2, vtl)], body))
    };
    let op_preserves_type_def = admit_def_const_safe(
        core,
        C_OP_PRESERVES_TYPE,
        0,
        register_detwasm_laws_sigs,
        op_preserves_type_rhs,
    )?;
    let op_preserves_type_unfold = admit_unfold_safe(
        core,
        C_OP_PRESERVES_TYPE,
        0,
        op_preserves_type_def,
        |a| {
            let wv = ty_wasm_val(a);
            let vt = ty_wasm_valtype(a);
            let stk = ty_list(a, wv);
            let vtl = ty_list(a, vt);
            vec![a.ty_fun(stk, stk), vtl, vtl]
        },
        register_detwasm_laws_sigs,
        op_preserves_type_rhs,
    )?;

    // 4. `STK_UNCONS`
    let stk_uncons_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let wv = ty_wasm_val(a);
        let stk = ty_list(a, wv);
        let p_ty = ty_pair(a, wv, stk);
        let opt_p = ty_option(a, p_ty);
        let vstk = a.mk_fvar(0, stk);
        let base = mk_none(a, p_ty);
        let step = mk_uncons_step_fn(a);
        let body = mk_list_fold(a, wv, opt_p, base, step, vstk);
        Ok(mk_lam(a, 0, stk, body))
    };
    let stk_uncons_def =
        admit_def_const_safe(core, C_STK_UNCONS, 0, register_detwasm_laws_sigs, stk_uncons_rhs)?;
    let stk_uncons_unfold = admit_unfold_safe(
        core,
        C_STK_UNCONS,
        0,
        stk_uncons_def,
        |a| {
            let wv = ty_wasm_val(a);
            vec![ty_list(a, wv)]
        },
        register_detwasm_laws_sigs,
        stk_uncons_rhs,
    )?;

    // 5. Typed stack instructions (`STK_PUSH_I32`, `STK_PUSH_I64`, `STK_DROP`, `STK_BINOP_I32`, `STK_BINOP_I64`)
    let stk_push_i32_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let (t32, wv) = (ty_bv32(a), ty_wasm_val(a));
        let stk = ty_list(a, wv);
        let (vv, vstk) = (a.mk_fvar(0, t32), a.mk_fvar(1, stk));
        let wv32 = mk_wval_i32(a, vv);
        let body = mk_cons(a, wv, wv32, vstk);
        Ok(mk_lam_many(a, &[(0, t32), (1, stk)], body))
    };
    let stk_push_i32_def = admit_def_const_safe(
        core,
        C_STK_PUSH_I32,
        0,
        register_detwasm_laws_sigs,
        stk_push_i32_rhs,
    )?;
    let stk_push_i32_unfold = admit_unfold_safe(
        core,
        C_STK_PUSH_I32,
        0,
        stk_push_i32_def,
        |a| {
            let t32 = ty_bv32(a);
            let wv = ty_wasm_val(a);
            vec![t32, ty_list(a, wv)]
        },
        register_detwasm_laws_sigs,
        stk_push_i32_rhs,
    )?;

    let stk_push_i64_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let (t64, wv) = (ty_bv64(a), ty_wasm_val(a));
        let stk = ty_list(a, wv);
        let (vv, vstk) = (a.mk_fvar(0, t64), a.mk_fvar(1, stk));
        let wv64 = mk_wval_i64(a, vv);
        let body = mk_cons(a, wv, wv64, vstk);
        Ok(mk_lam_many(a, &[(0, t64), (1, stk)], body))
    };
    let stk_push_i64_def = admit_def_const_safe(
        core,
        C_STK_PUSH_I64,
        0,
        register_detwasm_laws_sigs,
        stk_push_i64_rhs,
    )?;
    let stk_push_i64_unfold = admit_unfold_safe(
        core,
        C_STK_PUSH_I64,
        0,
        stk_push_i64_def,
        |a| {
            let t64 = ty_bv64(a);
            let wv = ty_wasm_val(a);
            vec![t64, ty_list(a, wv)]
        },
        register_detwasm_laws_sigs,
        stk_push_i64_rhs,
    )?;

    let stk_drop_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let wv = ty_wasm_val(a);
        let stk = ty_list(a, wv);
        let p_ty = ty_pair(a, wv, stk);
        let vstk = a.mk_fvar(0, stk);
        let vp = a.mk_fvar(1, p_ty);
        let nil_s = mk_nil(a, wv);
        let snd_p = mk_snd(a, wv, stk, vp);
        let on_some = mk_lam(a, 1, p_ty, snd_p);
        let uc = mk_stk_uncons(a, vstk);
        let body = mk_opt_case(a, p_ty, stk, uc, nil_s, on_some);
        Ok(mk_lam(a, 0, stk, body))
    };
    let stk_drop_def =
        admit_def_const_safe(core, C_STK_DROP, 0, register_detwasm_laws_sigs, stk_drop_rhs)?;
    let stk_drop_unfold = admit_unfold_safe(
        core,
        C_STK_DROP,
        0,
        stk_drop_def,
        |a| {
            let wv = ty_wasm_val(a);
            vec![ty_list(a, wv)]
        },
        register_detwasm_laws_sigs,
        stk_drop_rhs,
    )?;

    let stk_binop_i32_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let (t32, t64, wv) = (ty_bv32(a), ty_bv64(a), ty_wasm_val(a));
        let stk = ty_list(a, wv);
        let p_ty = ty_pair(a, wv, stk);
        let f_ty = ty_fun_many(a, &[t32, t32], t32);
        let (vf, vstk) = (a.mk_fvar(0, f_ty), a.mk_fvar(1, stk));
        let (vp1, vp2) = (a.mk_fvar(2, p_ty), a.mk_fvar(3, p_ty));
        let nil_s = mk_nil(a, wv);
        let vx = a.mk_fvar(4, t32);
        let id32 = mk_lam(a, 4, t32, vx);
        let z32 = mk_bv32_zero(a);
        let c_z32 = a.mk_abs(t64, z32);
        let v1 = mk_fst(a, wv, stk, vp1);
        let r1 = mk_snd(a, wv, stk, vp1);
        let v2 = mk_fst(a, wv, stk, vp2);
        let r2 = mk_snd(a, wv, stk, vp2);
        let a32 = mk_sum_case(a, t32, t64, t32, v1, id32, c_z32);
        let b32 = mk_sum_case(a, t32, t64, t32, v2, id32, c_z32);
        let res = mk_app2(a, vf, a32, b32);
        let wres = mk_wval_i32(a, res);
        let pushed = mk_cons(a, wv, wres, r2);
        let inner_some = mk_lam(a, 3, p_ty, pushed);
        let uc2 = mk_stk_uncons(a, r1);
        let inner = mk_opt_case(a, p_ty, stk, uc2, nil_s, inner_some);
        let outer_some = mk_lam(a, 2, p_ty, inner);
        let uc1 = mk_stk_uncons(a, vstk);
        let body = mk_opt_case(a, p_ty, stk, uc1, nil_s, outer_some);
        Ok(mk_lam_many(a, &[(0, f_ty), (1, stk)], body))
    };
    let stk_binop_i32_def = admit_def_const_safe(
        core,
        C_STK_BINOP_I32,
        0,
        register_detwasm_laws_sigs,
        stk_binop_i32_rhs,
    )?;
    let stk_binop_i32_unfold = admit_unfold_safe(
        core,
        C_STK_BINOP_I32,
        0,
        stk_binop_i32_def,
        |a| {
            let t32 = ty_bv32(a);
            let wv = ty_wasm_val(a);
            let stk = ty_list(a, wv);
            vec![ty_fun_many(a, &[t32, t32], t32), stk]
        },
        register_detwasm_laws_sigs,
        stk_binop_i32_rhs,
    )?;

    let stk_binop_i64_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let (t32, t64, wv) = (ty_bv32(a), ty_bv64(a), ty_wasm_val(a));
        let stk = ty_list(a, wv);
        let p_ty = ty_pair(a, wv, stk);
        let f_ty = ty_fun_many(a, &[t64, t64], t64);
        let (vf, vstk) = (a.mk_fvar(0, f_ty), a.mk_fvar(1, stk));
        let (vp1, vp2) = (a.mk_fvar(2, p_ty), a.mk_fvar(3, p_ty));
        let nil_s = mk_nil(a, wv);
        let vx = a.mk_fvar(4, t64);
        let id64 = mk_lam(a, 4, t64, vx);
        let z64 = a.mk_const0(C_BV64_ZERO);
        let c_z64 = a.mk_abs(t32, z64);
        let v1 = mk_fst(a, wv, stk, vp1);
        let r1 = mk_snd(a, wv, stk, vp1);
        let v2 = mk_fst(a, wv, stk, vp2);
        let r2 = mk_snd(a, wv, stk, vp2);
        let a64 = mk_sum_case(a, t32, t64, t64, v1, c_z64, id64);
        let b64 = mk_sum_case(a, t32, t64, t64, v2, c_z64, id64);
        let res = mk_app2(a, vf, a64, b64);
        let wres = mk_wval_i64(a, res);
        let pushed = mk_cons(a, wv, wres, r2);
        let inner_some = mk_lam(a, 3, p_ty, pushed);
        let uc2 = mk_stk_uncons(a, r1);
        let inner = mk_opt_case(a, p_ty, stk, uc2, nil_s, inner_some);
        let outer_some = mk_lam(a, 2, p_ty, inner);
        let uc1 = mk_stk_uncons(a, vstk);
        let body = mk_opt_case(a, p_ty, stk, uc1, nil_s, outer_some);
        Ok(mk_lam_many(a, &[(0, f_ty), (1, stk)], body))
    };
    let stk_binop_i64_def = admit_def_const_safe(
        core,
        C_STK_BINOP_I64,
        0,
        register_detwasm_laws_sigs,
        stk_binop_i64_rhs,
    )?;
    let stk_binop_i64_unfold = admit_unfold_safe(
        core,
        C_STK_BINOP_I64,
        0,
        stk_binop_i64_def,
        |a| {
            let t64 = ty_bv64(a);
            let wv = ty_wasm_val(a);
            let stk = ty_list(a, wv);
            vec![ty_fun_many(a, &[t64, t64], t64), stk]
        },
        register_detwasm_laws_sigs,
        stk_binop_i64_rhs,
    )?;

    // 6. `stack_types_nil` & `stack_types_cons`
    let stack_types_nil = admit_factored_thm(core, register_detwasm_laws_sigs, |cp| {
        let wv = ty_wasm_val(cp.arena_mut());
        let vt = ty_wasm_valtype(cp.arena_mut());
        let stk = ty_list(cp.arena_mut(), wv);
        let vtl = ty_list(cp.arena_mut(), vt);
        let vv = cp.arena_mut().mk_fvar(1, wv);
        let vacc = cp.arena_mut().mk_fvar(2, vtl);
        let wt = mk_wval_type(cp.arena_mut(), vv);
        let cons_t = mk_cons(cp.arena_mut(), vt, wt, vacc);
        let step = mk_lam_many(cp.arena_mut(), &[(1, wv), (2, vtl)], cons_t);
        let nil_wv = mk_nil(cp.arena_mut(), wv);
        let nil_vt = mk_nil(cp.arena_mut(), vt);
        let u_s = {
            let v0 = cp.arena_mut().mk_fvar(0, stk);
            let lhs = mk_stack_types(cp.arena_mut(), v0);
            let rhs = mk_list_fold(cp.arena_mut(), wv, vtl, nil_vt, step, v0);
            cp.arena_mut().mk_eq_typed(vtl, lhs, rhs)
        };
        let s1 = cp.use_lemma(stack_types_unfold, u_s, vec![], vec![(0, stk, nil_wv)])?;
        let s2 = ref_list_fold_nil(cp, pc, wv, vtl, nil_vt, step)?;
        cp.trans(s1, s2)
    })?;

    let stack_types_cons = admit_factored_thm(core, register_detwasm_laws_sigs, |cp| {
        let wv = ty_wasm_val(cp.arena_mut());
        let vt = ty_wasm_valtype(cp.arena_mut());
        let stk = ty_list(cp.arena_mut(), wv);
        let vtl = ty_list(cp.arena_mut(), vt);
        let (ve, vxs) = (cp.arena_mut().mk_fvar(0, wv), cp.arena_mut().mk_fvar(1, stk));
        let vv = cp.arena_mut().mk_fvar(2, wv);
        let vacc = cp.arena_mut().mk_fvar(3, vtl);
        let wt = mk_wval_type(cp.arena_mut(), vv);
        let cons_t = mk_cons(cp.arena_mut(), vt, wt, vacc);
        let step = mk_lam_many(cp.arena_mut(), &[(2, wv), (3, vtl)], cons_t);
        let nil_vt = mk_nil(cp.arena_mut(), vt);
        let cvs = mk_cons(cp.arena_mut(), wv, ve, vxs);
        let u_s = {
            let v0 = cp.arena_mut().mk_fvar(0, stk);
            let lhs = mk_stack_types(cp.arena_mut(), v0);
            let rhs = mk_list_fold(cp.arena_mut(), wv, vtl, nil_vt, step, v0);
            cp.arena_mut().mk_eq_typed(vtl, lhs, rhs)
        };
        let s1 = cp.use_lemma(stack_types_unfold, u_s, vec![], vec![(0, stk, cvs)])?;
        let s2 = ref_list_fold_cons(cp, pc, wv, vtl, nil_vt, step, ve, vxs)?;
        let fold_xs = mk_list_fold(cp.arena_mut(), wv, vtl, nil_vt, step, vxs);
        let s3 = cp.beta_reduce_n(step, &[ve, fold_xs])?;
        let u_xs = cp.use_lemma(stack_types_unfold, u_s, vec![], vec![(0, stk, vxs)])?;
        let u_xs_s = cp.sym(u_xs)?;
        let cons_c = cp.arena_mut().mk_const(C_CONS, vec![vt]);
        let wt_ve = mk_wval_type(cp.arena_mut(), ve);
        let r_wt = cp.refl(wt_ve)?;
        let s4 = cp.app2_eq(cons_c, r_wt, u_xs_s)?;
        cp.trans_chain(&[s1, s2, s3, s4])
    })?;

    // 7. `stk_list_cases`: `stk = NIL \/ ∃ v vs. stk = CONS v vs`
    let stk_list_cases = admit_factored_thm(core, register_detwasm_laws_sigs, |cp| {
        let wv = ty_wasm_val(cp.arena_mut());
        let stk = ty_list(cp.arena_mut(), wv);
        let (vstk, vv, vvs) = (
            cp.arena_mut().mk_fvar(0, stk),
            cp.arena_mut().mk_fvar(1, wv),
            cp.arena_mut().mk_fvar(2, stk),
        );
        let nil_s = mk_nil(cp.arena_mut(), wv);
        let cvs = mk_cons(cp.arena_mut(), wv, vv, vvs);
        let eq_nil = cp.arena_mut().mk_eq_typed(stk, vstk, nil_s);
        let eq_cons = cp.arena_mut().mk_eq_typed(stk, vstk, cvs);
        let ex_vs = mk_c_exists(cp.arena_mut(), 2, stk, eq_cons);
        let ex_v = mk_c_exists(cp.arena_mut(), 1, wv, ex_vs);
        let body = mk_c_or(cp.arena_mut(), eq_nil, ex_v);
        let pred = mk_lam(cp.arena_mut(), 0, stk, body);

        // Base: `NIL = NIL \/ ∃ v vs. NIL = CONS v vs`
        let r_nil = cp.refl(nil_s)?;
        let eq_cons_nil = cp.arena_mut().mk_eq_typed(stk, nil_s, cvs);
        let ex_vs_nil = mk_c_exists(cp.arena_mut(), 2, stk, eq_cons_nil);
        let ex_v_nil = mk_c_exists(cp.arena_mut(), 1, wv, ex_vs_nil);
        let base_or = cp.or_intro_l(l, r_nil, ex_v_nil)?;
        let beta_0 = cp.beta(pred, nil_s)?;
        let th_base = cp.eq_mp_rev(beta_0, base_or)?;

        // Step: `∀ e t. pred t ==> pred (CONS e t)`
        let (ve, vt) = (cp.arena_mut().mk_fvar(10, wv), cp.arena_mut().mk_fvar(11, stk));
        let cet = mk_cons(cp.arena_mut(), wv, ve, vt);
        let pt_tm = cp.arena_mut().mk_app(pred, vt);
        let r_cet = cp.refl(cet)?;
        let c_e_vs = mk_cons(cp.arena_mut(), wv, ve, vvs);
        let eq_inner = cp.arena_mut().mk_eq_typed(stk, cet, c_e_vs);
        let pred_vs = mk_lam(cp.arena_mut(), 2, stk, eq_inner);
        let ex_vs_e = cp.exists_intro(l, stk, pred_vs, vt, r_cet)?;
        let cvs_t = mk_cons(cp.arena_mut(), wv, vv, vvs);
        let eq_inner_t = cp.arena_mut().mk_eq_typed(stk, cet, cvs_t);
        let ex_vs_t = mk_c_exists(cp.arena_mut(), 2, stk, eq_inner_t);
        let pred_v = mk_lam(cp.arena_mut(), 1, wv, ex_vs_t);
        let ex_v_th = cp.exists_intro(l, wv, pred_v, ve, ex_vs_e)?;
        let cet_eq_nil = cp.arena_mut().mk_eq_typed(stk, cet, nil_s);
        let step_or = cp.or_intro_r(l, cet_eq_nil, ex_v_th)?;
        let beta_cet = cp.beta(pred, cet)?;
        let step_p = cp.eq_mp_rev(beta_cet, step_or)?;
        let step_imp = cp.disch(l, pt_tm, step_p)?;
        let step_fa = cp.forall_intro_many(l, &[(10, wv), (11, stk)], step_imp)?;

        let all_p = cp.list_ind(nl, wv, pred, th_base, step_fa)?;
        cp.forall_elim(l, all_p, vstk)
    })?;

    // 8. `stk_uncons_nil` & `stk_uncons_cons`
    let stk_uncons_nil = admit_factored_thm(core, register_detwasm_laws_sigs, |cp| {
        let wv = ty_wasm_val(cp.arena_mut());
        let stk = ty_list(cp.arena_mut(), wv);
        let p_ty = ty_pair(cp.arena_mut(), wv, stk);
        let opt_p = ty_option(cp.arena_mut(), p_ty);
        let nil_s = mk_nil(cp.arena_mut(), wv);
        let base = mk_none(cp.arena_mut(), p_ty);
        let step = mk_uncons_step_fn(cp.arena_mut());
        let u_s = {
            let v0 = cp.arena_mut().mk_fvar(0, stk);
            let lhs = mk_stk_uncons(cp.arena_mut(), v0);
            let rhs = mk_list_fold(cp.arena_mut(), wv, opt_p, base, step, v0);
            cp.arena_mut().mk_eq_typed(opt_p, lhs, rhs)
        };
        let s1 = cp.use_lemma(stk_uncons_unfold, u_s, vec![], vec![(0, stk, nil_s)])?;
        let s2 = ref_list_fold_nil(cp, pc, wv, opt_p, base, step)?;
        cp.trans(s1, s2)
    })?;

    // Helper lemma: `opt_case NIL (\p. CONS (FST p) (SND p)) (STK_UNCONS stk) = stk`
    let stk_uncons_recon = admit_factored_thm(core, register_detwasm_laws_sigs, |cp| {
        let wv = ty_wasm_val(cp.arena_mut());
        let stk = ty_list(cp.arena_mut(), wv);
        let p_ty = ty_pair(cp.arena_mut(), wv, stk);
        let opt_p = ty_option(cp.arena_mut(), p_ty);
        let vstk = cp.arena_mut().mk_fvar(0, stk);
        let nil_s = mk_nil(cp.arena_mut(), wv);
        let base = mk_none(cp.arena_mut(), p_ty);
        let step = mk_uncons_step_fn(cp.arena_mut());
        let recon = mk_uncons_reconstruct_fn(cp.arena_mut());
        let oc_c = cp.arena_mut().mk_const(crate::godel_switch::C_OPT_CASE, vec![p_ty, stk]);
        let r_nil = cp.refl(nil_s)?;
        let r_recon = cp.refl(recon)?;

        let pred_body = {
            let uc = mk_stk_uncons(cp.arena_mut(), vstk);
            let lhs = mk_opt_case(cp.arena_mut(), p_ty, stk, uc, nil_s, recon);
            cp.arena_mut().mk_eq_typed(stk, lhs, vstk)
        };
        let pred = mk_lam(cp.arena_mut(), 0, stk, pred_body);

        // Base: `stk = NIL`
        let uc_nil = mk_stk_uncons(cp.arena_mut(), nil_s);
        let u_nil_s = cp.arena_mut().mk_eq_typed(opt_p, uc_nil, base);
        let u_nil = cp.ref_thm(stk_uncons_nil, u_nil_s);
        let b1 = cp.app_many_eq(oc_c, &[u_nil, r_nil, r_recon])?;
        let b2 = ref_opt_case_none(cp, pc, p_ty, stk, nil_s, recon)?;
        let base_raw = cp.trans(b1, b2)?;
        let beta_0 = cp.beta(pred, nil_s)?;
        let th_base = cp.eq_mp_rev(beta_0, base_raw)?;

        // Step: assuming `pred t`, prove `pred (CONS e t)`
        let (ve, vt) = (cp.arena_mut().mk_fvar(10, wv), cp.arena_mut().mk_fvar(11, stk));
        let cet = mk_cons(cp.arena_mut(), wv, ve, vt);
        let pt_tm = cp.arena_mut().mk_app(pred, vt);
        let a_pt = cp.assume(pt_tm);
        let beta_t = cp.beta(pred, vt)?;
        let ih = cp.eq_mp(beta_t, a_pt)?;

        let u_s = {
            let v0 = cp.arena_mut().mk_fvar(0, stk);
            let lhs = mk_stk_uncons(cp.arena_mut(), v0);
            let rhs = mk_list_fold(cp.arena_mut(), wv, opt_p, base, step, v0);
            cp.arena_mut().mk_eq_typed(opt_p, lhs, rhs)
        };
        let s1 = cp.use_lemma(stk_uncons_unfold, u_s, vec![], vec![(0, stk, cet)])?;
        let s2 = ref_list_fold_cons(cp, pc, wv, opt_p, base, step, ve, vt)?;
        let fold_t = mk_list_fold(cp.arena_mut(), wv, opt_p, base, step, vt);
        let s3 = cp.beta_reduce_n(step, &[ve, fold_t])?;
        let u_t = cp.use_lemma(stk_uncons_unfold, u_s, vec![], vec![(0, stk, vt)])?;
        let u_t_s = cp.sym(u_t)?;
        let s4_oc = cp.app_many_eq(oc_c, &[u_t_s, r_nil, r_recon])?;
        let tail_eq = cp.trans(s4_oc, ih)?;
        let pair_c = cp.arena_mut().mk_const(crate::logic::C_PAIR, vec![wv, stk]);
        let r_ve = cp.refl(ve)?;
        let pr_eq = cp.app2_eq(pair_c, r_ve, tail_eq)?;
        let some_c = cp.arena_mut().mk_const(crate::godel_switch::C_SOME, vec![p_ty]);
        let s4 = cp.app_eq(some_c, pr_eq)?;
        let uc_cet = cp.trans_chain(&[s1, s2, s3, s4])?;

        // Now apply `opt_case` to `SOME (PAIR e t)`
        let pr_et = mk_pair(cp.arena_mut(), wv, stk, ve, vt);
        let c1 = cp.app_many_eq(oc_c, &[uc_cet, r_nil, r_recon])?;
        let c2 = ref_opt_case_some(cp, pc, p_ty, stk, pr_et, nil_s, recon)?;
        let c3 = cp.beta(recon, pr_et)?;
        let f_eq = cp.fst_pair(l, wv, stk, ve, vt)?;
        let s_eq = cp.snd_pair(l, wv, stk, ve, vt)?;
        let cons_c = cp.arena_mut().mk_const(C_CONS, vec![wv]);
        let c4 = cp.app2_eq(cons_c, f_eq, s_eq)?;
        let step_raw = cp.trans_chain(&[c1, c2, c3, c4])?;
        let beta_cet = cp.beta(pred, cet)?;
        let step_p = cp.eq_mp_rev(beta_cet, step_raw)?;
        let step_imp = cp.disch(l, pt_tm, step_p)?;
        let step_fa = cp.forall_intro_many(l, &[(10, wv), (11, stk)], step_imp)?;

        let all_p = cp.list_ind(nl, wv, pred, th_base, step_fa)?;
        cp.forall_elim(l, all_p, vstk)
    })?;

    // `stk_uncons_cons`: `STK_UNCONS (CONS e t) = SOME (PAIR e t)`
    let stk_uncons_cons = admit_factored_thm(core, register_detwasm_laws_sigs, |cp| {
        let wv = ty_wasm_val(cp.arena_mut());
        let stk = ty_list(cp.arena_mut(), wv);
        let p_ty = ty_pair(cp.arena_mut(), wv, stk);
        let opt_p = ty_option(cp.arena_mut(), p_ty);
        let (ve, vt) = (cp.arena_mut().mk_fvar(0, wv), cp.arena_mut().mk_fvar(1, stk));
        let nil_s = mk_nil(cp.arena_mut(), wv);
        let base = mk_none(cp.arena_mut(), p_ty);
        let step = mk_uncons_step_fn(cp.arena_mut());
        let recon = mk_uncons_reconstruct_fn(cp.arena_mut());
        let cet = mk_cons(cp.arena_mut(), wv, ve, vt);
        let u_s = {
            let v0 = cp.arena_mut().mk_fvar(0, stk);
            let lhs = mk_stk_uncons(cp.arena_mut(), v0);
            let rhs = mk_list_fold(cp.arena_mut(), wv, opt_p, base, step, v0);
            cp.arena_mut().mk_eq_typed(opt_p, lhs, rhs)
        };
        let s1 = cp.use_lemma(stk_uncons_unfold, u_s, vec![], vec![(0, stk, cet)])?;
        let s2 = ref_list_fold_cons(cp, pc, wv, opt_p, base, step, ve, vt)?;
        let fold_t = mk_list_fold(cp.arena_mut(), wv, opt_p, base, step, vt);
        let s3 = cp.beta_reduce_n(step, &[ve, fold_t])?;
        let u_t = cp.use_lemma(stk_uncons_unfold, u_s, vec![], vec![(0, stk, vt)])?;
        let u_t_s = cp.sym(u_t)?;
        let oc_c = cp.arena_mut().mk_const(crate::godel_switch::C_OPT_CASE, vec![p_ty, stk]);
        let r_nil = cp.refl(nil_s)?;
        let r_recon = cp.refl(recon)?;
        let s4_oc = cp.app_many_eq(oc_c, &[u_t_s, r_nil, r_recon])?;
        let rec_s = {
            let v0 = cp.arena_mut().mk_fvar(0, stk);
            let uc0 = mk_stk_uncons(cp.arena_mut(), v0);
            let lhs = mk_opt_case(cp.arena_mut(), p_ty, stk, uc0, nil_s, recon);
            cp.arena_mut().mk_eq_typed(stk, lhs, v0)
        };
        let rec_t = cp.use_lemma(stk_uncons_recon, rec_s, vec![], vec![(0, stk, vt)])?;
        let tail_eq = cp.trans(s4_oc, rec_t)?;
        let pair_c = cp.arena_mut().mk_const(crate::logic::C_PAIR, vec![wv, stk]);
        let r_ve = cp.refl(ve)?;
        let pr_eq = cp.app2_eq(pair_c, r_ve, tail_eq)?;
        let some_c = cp.arena_mut().mk_const(crate::godel_switch::C_SOME, vec![p_ty]);
        let s4 = cp.app_eq(some_c, pr_eq)?;
        cp.trans_chain(&[s1, s2, s3, s4])
    })?;

    // Helper: unfold `STACK_HAS_TYPE s ts = (STACK_TYPES s = ts)`
    let ref_sht_unfold = |cp: &mut CombProof<'_>, s_tm: TermId, ts_tm: TermId| -> Result<Step, CombError> {
        let b = cp.arena().ty_bool();
        let wv = ty_wasm_val(cp.arena_mut());
        let vt = ty_wasm_valtype(cp.arena_mut());
        let stk = ty_list(cp.arena_mut(), wv);
        let vtl = ty_list(cp.arena_mut(), vt);
        let (v0, v1) = (cp.arena_mut().mk_fvar(0, stk), cp.arena_mut().mk_fvar(1, vtl));
        let lhs = mk_stack_has_type(cp.arena_mut(), v0, v1);
        let st0 = mk_stack_types(cp.arena_mut(), v0);
        let rhs = cp.arena_mut().mk_eq_typed(vtl, st0, v1);
        let u_s = cp.arena_mut().mk_eq_typed(b, lhs, rhs);
        cp.use_lemma(stack_has_type_unfold, u_s, vec![], vec![(0, stk, s_tm), (1, vtl, ts_tm)])
    };

    // 8a. `type_sound_push_i32`:
    // `STACK_HAS_TYPE stk ts ==> STACK_HAS_TYPE (STK_PUSH_I32 v stk) (CONS WT_I32 ts)`
    let type_sound_push_i32 = admit_factored_thm(core, register_detwasm_laws_sigs, |cp| {
        let (t32, wv, vt) = (
            ty_bv32(cp.arena_mut()),
            ty_wasm_val(cp.arena_mut()),
            ty_wasm_valtype(cp.arena_mut()),
        );
        let stk = ty_list(cp.arena_mut(), wv);
        let vtl = ty_list(cp.arena_mut(), vt);
        let (vv, vstk, vts) = (
            cp.arena_mut().mk_fvar(0, t32),
            cp.arena_mut().mk_fvar(1, stk),
            cp.arena_mut().mk_fvar(2, vtl),
        );
        let wt32 = cp.arena_mut().mk_const0(C_WT_I32);
        let pushed = mk_stk_push_i32(cp.arena_mut(), vv, vstk);
        let target_ts = mk_cons(cp.arena_mut(), vt, wt32, vts);
        let hyp = mk_stack_has_type(cp.arena_mut(), vstk, vts);
        let a_h = cp.assume(hyp);
        let sht_u = ref_sht_unfold(cp, vstk, vts)?;
        let st_eq_ts = cp.eq_mp(sht_u, a_h)?;

        let u_p_s = {
            let wv32 = mk_wval_i32(cp.arena_mut(), vv);
            let rhs = mk_cons(cp.arena_mut(), wv, wv32, vstk);
            cp.arena_mut().mk_eq_typed(stk, pushed, rhs)
        };
        let u_p = cp.ref_thm(stk_push_i32_unfold, u_p_s);
        let st_c = cp.arena_mut().mk_const0(C_STACK_TYPES);
        let s1 = cp.app_eq(st_c, u_p)?;
        let wv32 = mk_wval_i32(cp.arena_mut(), vv);
        let stc_s = {
            let (xe, xxs) = (cp.arena_mut().mk_fvar(0, wv), cp.arena_mut().mk_fvar(1, stk));
            let c_ex = mk_cons(cp.arena_mut(), wv, xe, xxs);
            let lhs = mk_stack_types(cp.arena_mut(), c_ex);
            let wt_e = mk_wval_type(cp.arena_mut(), xe);
            let st_xs = mk_stack_types(cp.arena_mut(), xxs);
            let rhs = mk_cons(cp.arena_mut(), vt, wt_e, st_xs);
            cp.arena_mut().mk_eq_typed(vtl, lhs, rhs)
        };
        let s2 = cp.use_lemma(stack_types_cons, stc_s, vec![], vec![(0, wv, wv32), (1, stk, vstk)])?;
        let wt_wv32 = mk_wval_type(cp.arena_mut(), wv32);
        let wt_s = cp.arena_mut().mk_eq_typed(vt, wt_wv32, wt32);
        let wt_eq = cp.ref_thm(vo.wval_type_i32, wt_s);
        let cons_c = cp.arena_mut().mk_const(C_CONS, vec![vt]);
        let s3 = cp.app2_eq(cons_c, wt_eq, st_eq_ts)?;
        let st_pushed = cp.trans_chain(&[s1, s2, s3])?;
        let sht_p = ref_sht_unfold(cp, pushed, target_ts)?;
        let concl = cp.eq_mp_rev(sht_p, st_pushed)?;
        cp.disch(l, hyp, concl)
    })?;

    // 8b. `type_sound_push_i64`:
    // `STACK_HAS_TYPE stk ts ==> STACK_HAS_TYPE (STK_PUSH_I64 v stk) (CONS WT_I64 ts)`
    let type_sound_push_i64 = admit_factored_thm(core, register_detwasm_laws_sigs, |cp| {
        let (t64, wv, vt) = (
            ty_bv64(cp.arena_mut()),
            ty_wasm_val(cp.arena_mut()),
            ty_wasm_valtype(cp.arena_mut()),
        );
        let stk = ty_list(cp.arena_mut(), wv);
        let vtl = ty_list(cp.arena_mut(), vt);
        let (vv, vstk, vts) = (
            cp.arena_mut().mk_fvar(0, t64),
            cp.arena_mut().mk_fvar(1, stk),
            cp.arena_mut().mk_fvar(2, vtl),
        );
        let wt64 = cp.arena_mut().mk_const0(C_WT_I64);
        let pushed = mk_stk_push_i64(cp.arena_mut(), vv, vstk);
        let target_ts = mk_cons(cp.arena_mut(), vt, wt64, vts);
        let hyp = mk_stack_has_type(cp.arena_mut(), vstk, vts);
        let a_h = cp.assume(hyp);
        let sht_u = ref_sht_unfold(cp, vstk, vts)?;
        let st_eq_ts = cp.eq_mp(sht_u, a_h)?;

        let u_p_s = {
            let wv64 = mk_wval_i64(cp.arena_mut(), vv);
            let rhs = mk_cons(cp.arena_mut(), wv, wv64, vstk);
            cp.arena_mut().mk_eq_typed(stk, pushed, rhs)
        };
        let u_p = cp.ref_thm(stk_push_i64_unfold, u_p_s);
        let st_c = cp.arena_mut().mk_const0(C_STACK_TYPES);
        let s1 = cp.app_eq(st_c, u_p)?;
        let wv64 = mk_wval_i64(cp.arena_mut(), vv);
        let stc_s = {
            let (xe, xxs) = (cp.arena_mut().mk_fvar(0, wv), cp.arena_mut().mk_fvar(1, stk));
            let c_ex = mk_cons(cp.arena_mut(), wv, xe, xxs);
            let lhs = mk_stack_types(cp.arena_mut(), c_ex);
            let wt_e = mk_wval_type(cp.arena_mut(), xe);
            let st_xs = mk_stack_types(cp.arena_mut(), xxs);
            let rhs = mk_cons(cp.arena_mut(), vt, wt_e, st_xs);
            cp.arena_mut().mk_eq_typed(vtl, lhs, rhs)
        };
        let s2 = cp.use_lemma(stack_types_cons, stc_s, vec![], vec![(0, wv, wv64), (1, stk, vstk)])?;
        let wt_wv64 = mk_wval_type(cp.arena_mut(), wv64);
        let wt_s = cp.arena_mut().mk_eq_typed(vt, wt_wv64, wt64);
        let wt_eq = cp.ref_thm(vo.wval_type_i64, wt_s);
        let cons_c = cp.arena_mut().mk_const(C_CONS, vec![vt]);
        let s3 = cp.app2_eq(cons_c, wt_eq, st_eq_ts)?;
        let st_pushed = cp.trans_chain(&[s1, s2, s3])?;
        let sht_p = ref_sht_unfold(cp, pushed, target_ts)?;
        let concl = cp.eq_mp_rev(sht_p, st_pushed)?;
        cp.disch(l, hyp, concl)
    })?;

    // Helper: eliminate `stk = NIL \/ ∃ v vs. stk = CONS v vs` when `STACK_TYPES stk = CONS t ts`,
    // yielding `∃ v vs. stk = CONS v vs /\ STACK_TYPES vs = ts` (inlined via `or_elim` + `exists_elim`).
    let ref_stk_cases = |cp: &mut CombProof<'_>, s_tm: TermId| -> Result<Step, CombError> {
        let wv = ty_wasm_val(cp.arena_mut());
        let stk = ty_list(cp.arena_mut(), wv);
        let (x0, x1, x2) = (
            cp.arena_mut().mk_fvar(0, stk),
            cp.arena_mut().mk_fvar(1, wv),
            cp.arena_mut().mk_fvar(2, stk),
        );
        let nil_s = mk_nil(cp.arena_mut(), wv);
        let c12 = mk_cons(cp.arena_mut(), wv, x1, x2);
        let eq_n = cp.arena_mut().mk_eq_typed(stk, x0, nil_s);
        let eq_c = cp.arena_mut().mk_eq_typed(stk, x0, c12);
        let ex2 = mk_c_exists(cp.arena_mut(), 2, stk, eq_c);
        let ex1 = mk_c_exists(cp.arena_mut(), 1, wv, ex2);
        let s = mk_c_or(cp.arena_mut(), eq_n, ex1);
        cp.use_lemma(stk_list_cases, s, vec![], vec![(0, stk, s_tm)])
    };

    // 8c. `type_sound_drop`:
    // `STACK_HAS_TYPE stk (CONS t ts) ==> STACK_HAS_TYPE (STK_DROP stk) ts`
    let type_sound_drop = admit_factored_thm(core, register_detwasm_laws_sigs, |cp| {
        let (wv, vt) = (ty_wasm_val(cp.arena_mut()), ty_wasm_valtype(cp.arena_mut()));
        let stk = ty_list(cp.arena_mut(), wv);
        let vtl = ty_list(cp.arena_mut(), vt);
        let p_ty = ty_pair(cp.arena_mut(), wv, stk);
        let opt_p = ty_option(cp.arena_mut(), p_ty);
        let (vstk, vt0, vts) = (
            cp.arena_mut().mk_fvar(0, stk),
            cp.arena_mut().mk_fvar(1, vt),
            cp.arena_mut().mk_fvar(2, vtl),
        );
        let nil_s = mk_nil(cp.arena_mut(), wv);
        let nil_vt = mk_nil(cp.arena_mut(), vt);
        let cons_ts = mk_cons(cp.arena_mut(), vt, vt0, vts);
        let hyp = mk_stack_has_type(cp.arena_mut(), vstk, cons_ts);
        let dropped = mk_stk_drop(cp.arena_mut(), vstk);
        let goal = mk_stack_has_type(cp.arena_mut(), dropped, vts);
        let a_h = cp.assume(hyp);
        let sht_u = ref_sht_unfold(cp, vstk, cons_ts)?;
        let st_eq_cons = cp.eq_mp(sht_u, a_h)?;

        let sc = ref_stk_cases(cp, vstk)?;
        let (vv, vvs) = (cp.arena_mut().mk_fvar(10, wv), cp.arena_mut().mk_fvar(11, stk));
        let h_nil = cp.arena_mut().mk_eq_typed(stk, vstk, nil_s);
        let cvs = mk_cons(cp.arena_mut(), wv, vv, vvs);
        let h_cons = cp.arena_mut().mk_eq_typed(stk, vstk, cvs);
        let h_ex_vs = mk_c_exists(cp.arena_mut(), 11, stk, h_cons);
        let h_ex_v = mk_c_exists(cp.arena_mut(), 10, wv, h_ex_vs);

        // Nil branch: contradiction
        let br_nil = {
            let a_nil = cp.assume(h_nil);
            let st_c = cp.arena_mut().mk_const0(C_STACK_TYPES);
            let st_nil_tm = mk_stack_types(cp.arena_mut(), nil_s);
            let st_nil_s = cp.arena_mut().mk_eq_typed(vtl, st_nil_tm, nil_vt);
            let st_nil = cp.ref_thm(stack_types_nil, st_nil_s);
            let st_a_nil = cp.app_eq(st_c, a_nil)?;
            let st_eq_nil = cp.trans(st_a_nil, st_nil)?;
            let cons_eq_st = cp.sym(st_eq_cons)?;
            let cons_eq_nil = cp.trans(cons_eq_st, st_eq_nil)?;
            let neq = ref_list_cons_neq_nil(cp, pc, vt, vt0, vts)?;
            let ff = cp.not_elim(l, neq, cons_eq_nil)?;
            cp.false_elim(l, ff, goal)?
        };

        // Cons branch: `stk = CONS v vs`
        let br_cons = {
            let a_ex_v = cp.assume(h_ex_v);
            let a_ex_vs = cp.assume(h_ex_vs);
            let a_cons = cp.assume(h_cons);
            let st_c = cp.arena_mut().mk_const0(C_STACK_TYPES);
            let stc_s = {
                let (xe, xxs) = (cp.arena_mut().mk_fvar(0, wv), cp.arena_mut().mk_fvar(1, stk));
                let c_ex = mk_cons(cp.arena_mut(), wv, xe, xxs);
                let lhs = mk_stack_types(cp.arena_mut(), c_ex);
                let wt_e = mk_wval_type(cp.arena_mut(), xe);
                let st_xs = mk_stack_types(cp.arena_mut(), xxs);
                let rhs = mk_cons(cp.arena_mut(), vt, wt_e, st_xs);
                cp.arena_mut().mk_eq_typed(vtl, lhs, rhs)
            };
            let st_cvs = cp.use_lemma(stack_types_cons, stc_s, vec![], vec![(0, wv, vv), (1, stk, vvs)])?;
            let st_a_cons = cp.app_eq(st_c, a_cons)?;
            let st_eq_1 = cp.trans(st_a_cons, st_cvs)?;
            let st_eq_1_s = cp.sym(st_eq_1)?;
            let cons_eq = cp.trans(st_eq_1_s, st_eq_cons)?;
            let wt_vv = mk_wval_type(cp.arena_mut(), vv);
            let st_vvs = mk_stack_types(cp.arena_mut(), vvs);
            let inj = ref_list_cons_inj(cp, pc, vt, wt_vv, st_vvs, vt0, vts)?;
            let both = cp.mp(l, inj, cons_eq)?;
            let st_vs_eq_ts = cp.conj_r(l, both)?;

            // Show `STK_DROP stk = vs`
            let drop_c = cp.arena_mut().mk_const0(C_STK_DROP);
            let d1 = cp.app_eq(drop_c, a_cons)?;
            let vp = cp.arena_mut().mk_fvar(1, p_ty);
            let snd_vp = mk_snd(cp.arena_mut(), wv, stk, vp);
            let on_some = mk_lam(cp.arena_mut(), 1, p_ty, snd_vp);
            let ud_s = {
                let x0 = cp.arena_mut().mk_fvar(0, stk);
                let lhs = mk_stk_drop(cp.arena_mut(), x0);
                let uc0 = mk_stk_uncons(cp.arena_mut(), x0);
                let rhs = mk_opt_case(cp.arena_mut(), p_ty, stk, uc0, nil_s, on_some);
                cp.arena_mut().mk_eq_typed(stk, lhs, rhs)
            };
            let d2 = cp.use_lemma(stk_drop_unfold, ud_s, vec![], vec![(0, stk, cvs)])?;
            let uc_s = {
                let (xe, xt) = (cp.arena_mut().mk_fvar(0, wv), cp.arena_mut().mk_fvar(1, stk));
                let c_et = mk_cons(cp.arena_mut(), wv, xe, xt);
                let lhs = mk_stk_uncons(cp.arena_mut(), c_et);
                let pr_et = mk_pair(cp.arena_mut(), wv, stk, xe, xt);
                let rhs = mk_some(cp.arena_mut(), p_ty, pr_et);
                cp.arena_mut().mk_eq_typed(opt_p, lhs, rhs)
            };
            let uc_th = cp.use_lemma(stk_uncons_cons, uc_s, vec![], vec![(0, wv, vv), (1, stk, vvs)])?;
            let oc_c = cp.arena_mut().mk_const(crate::godel_switch::C_OPT_CASE, vec![p_ty, stk]);
            let r_nil = cp.refl(nil_s)?;
            let r_os = cp.refl(on_some)?;
            let d3 = cp.app_many_eq(oc_c, &[uc_th, r_nil, r_os])?;
            let pr = mk_pair(cp.arena_mut(), wv, stk, vv, vvs);
            let d4 = ref_opt_case_some(cp, pc, p_ty, stk, pr, nil_s, on_some)?;
            let d5 = cp.beta(on_some, pr)?;
            let d6 = cp.snd_pair(l, wv, stk, vv, vvs)?;
            let drop_eq_vs = cp.trans_chain(&[d1, d2, d3, d4, d5, d6])?;

            let st_drop_a = cp.app_eq(st_c, drop_eq_vs)?;
            let st_drop = cp.trans(st_drop_a, st_vs_eq_ts)?;
            let sht_d = ref_sht_unfold(cp, dropped, vts)?;
            let g_th = cp.eq_mp_rev(sht_d, st_drop)?;
            let g1 = cp.exists_elim(l, a_ex_vs, 11, stk, g_th)?;
            cp.exists_elim(l, a_ex_v, 10, wv, g1)?
        };

        let imp_n = cp.disch(l, h_nil, br_nil)?;
        let imp_c = cp.disch(l, h_ex_v, br_cons)?;
        let res = cp.or_elim(l, sc, imp_n, imp_c)?;
        cp.disch(l, hyp, res)
    })?;

    // Helper for `type_sound_binop_i32` & `type_sound_binop_i64`
    let prove_binop_sound = |core: &mut Core, is_i64: bool| -> Result<Hash, CombError> {
        admit_factored_thm(core, register_detwasm_laws_sigs, |cp| {
            let (t32, t64, wv, vt) = (
                ty_bv32(cp.arena_mut()),
                ty_bv64(cp.arena_mut()),
                ty_wasm_val(cp.arena_mut()),
                ty_wasm_valtype(cp.arena_mut()),
            );
            let stk = ty_list(cp.arena_mut(), wv);
            let vtl = ty_list(cp.arena_mut(), vt);
            let p_ty = ty_pair(cp.arena_mut(), wv, stk);
            let opt_p = ty_option(cp.arena_mut(), p_ty);
            let elem_ty = if is_i64 { t64 } else { t32 };
            let f_ty = ty_fun_many(cp.arena_mut(), &[elem_ty, elem_ty], elem_ty);
            let (vf, vstk, vts) = (
                cp.arena_mut().mk_fvar(0, f_ty),
                cp.arena_mut().mk_fvar(1, stk),
                cp.arena_mut().mk_fvar(2, vtl),
            );
            let wt_el = cp.arena_mut().mk_const0(if is_i64 { C_WT_I64 } else { C_WT_I32 });
            let nil_s = mk_nil(cp.arena_mut(), wv);
            let nil_vt = mk_nil(cp.arena_mut(), vt);
            let ts_1 = mk_cons(cp.arena_mut(), vt, wt_el, vts);
            let ts_2 = mk_cons(cp.arena_mut(), vt, wt_el, ts_1);
            let res_stk = if is_i64 {
                mk_stk_binop_i64(cp.arena_mut(), vf, vstk)
            } else {
                mk_stk_binop_i32(cp.arena_mut(), vf, vstk)
            };
            let hyp = mk_stack_has_type(cp.arena_mut(), vstk, ts_2);
            let goal = mk_stack_has_type(cp.arena_mut(), res_stk, ts_1);
            let a_h = cp.assume(hyp);
            let sht_u = ref_sht_unfold(cp, vstk, ts_2)?;
            let st_eq_ts2 = cp.eq_mp(sht_u, a_h)?;

            let st_c = cp.arena_mut().mk_const0(C_STACK_TYPES);
            let stc_s = {
                let (xe, xxs) = (cp.arena_mut().mk_fvar(0, wv), cp.arena_mut().mk_fvar(1, stk));
                let c_ex = mk_cons(cp.arena_mut(), wv, xe, xxs);
                let lhs = mk_stack_types(cp.arena_mut(), c_ex);
                let wt_e = mk_wval_type(cp.arena_mut(), xe);
                let st_xs = mk_stack_types(cp.arena_mut(), xxs);
                let rhs = mk_cons(cp.arena_mut(), vt, wt_e, st_xs);
                cp.arena_mut().mk_eq_typed(vtl, lhs, rhs)
            };
            let uc_s = {
                let (xe, xt) = (cp.arena_mut().mk_fvar(0, wv), cp.arena_mut().mk_fvar(1, stk));
                let c_et = mk_cons(cp.arena_mut(), wv, xe, xt);
                let lhs = mk_stk_uncons(cp.arena_mut(), c_et);
                let pr_et = mk_pair(cp.arena_mut(), wv, stk, xe, xt);
                let rhs = mk_some(cp.arena_mut(), p_ty, pr_et);
                cp.arena_mut().mk_eq_typed(opt_p, lhs, rhs)
            };

            let sc1 = ref_stk_cases(cp, vstk)?;
            let (vv1, vr1) = (cp.arena_mut().mk_fvar(10, wv), cp.arena_mut().mk_fvar(11, stk));
            let h_nil1 = cp.arena_mut().mk_eq_typed(stk, vstk, nil_s);
            let c1 = mk_cons(cp.arena_mut(), wv, vv1, vr1);
            let h_c1 = cp.arena_mut().mk_eq_typed(stk, vstk, c1);
            let h_ex_r1 = mk_c_exists(cp.arena_mut(), 11, stk, h_c1);
            let h_ex_v1 = mk_c_exists(cp.arena_mut(), 10, wv, h_ex_r1);

            let br_nil1 = {
                let a_n = cp.assume(h_nil1);
                let st_nil_tm = mk_stack_types(cp.arena_mut(), nil_s);
                let st_nil_s = cp.arena_mut().mk_eq_typed(vtl, st_nil_tm, nil_vt);
                let st_nil = cp.ref_thm(stack_types_nil, st_nil_s);
                let st_a_n = cp.app_eq(st_c, a_n)?;
                let st_eq_nil = cp.trans(st_a_n, st_nil)?;
                let ts2_eq_st = cp.sym(st_eq_ts2)?;
                let c_eq_n = cp.trans(ts2_eq_st, st_eq_nil)?;
                let neq = ref_list_cons_neq_nil(cp, pc, vt, wt_el, ts_1)?;
                let ff = cp.not_elim(l, neq, c_eq_n)?;
                cp.false_elim(l, ff, goal)?
            };

            let br_c1 = {
                let a_ex_v1 = cp.assume(h_ex_v1);
                let a_ex_r1 = cp.assume(h_ex_r1);
                let a_c1 = cp.assume(h_c1);
                let st_c1 = cp.use_lemma(stack_types_cons, stc_s, vec![], vec![(0, wv, vv1), (1, stk, vr1)])?;
                let st_a_c1 = cp.app_eq(st_c, a_c1)?;
                let st_eq_1 = cp.trans(st_a_c1, st_c1)?;
                let st_eq_1_s = cp.sym(st_eq_1)?;
                let cons_eq1 = cp.trans(st_eq_1_s, st_eq_ts2)?;
                let wt_v1 = mk_wval_type(cp.arena_mut(), vv1);
                let st_r1 = mk_stack_types(cp.arena_mut(), vr1);
                let inj1 = ref_list_cons_inj(cp, pc, vt, wt_v1, st_r1, wt_el, ts_1)?;
                let both1 = cp.mp(l, inj1, cons_eq1)?;
                let st_r1_eq = cp.conj_r(l, both1)?;

                // Second case split on `r1`
                let sc2 = ref_stk_cases(cp, vr1)?;
                let (vv2, vr2) = (cp.arena_mut().mk_fvar(12, wv), cp.arena_mut().mk_fvar(13, stk));
                let h_nil2 = cp.arena_mut().mk_eq_typed(stk, vr1, nil_s);
                let c2 = mk_cons(cp.arena_mut(), wv, vv2, vr2);
                let h_c2 = cp.arena_mut().mk_eq_typed(stk, vr1, c2);
                let h_ex_r2 = mk_c_exists(cp.arena_mut(), 13, stk, h_c2);
                let h_ex_v2 = mk_c_exists(cp.arena_mut(), 12, wv, h_ex_r2);

                let br_nil2 = {
                    let a_n2 = cp.assume(h_nil2);
                    let st_nil_tm = mk_stack_types(cp.arena_mut(), nil_s);
                    let st_nil_s = cp.arena_mut().mk_eq_typed(vtl, st_nil_tm, nil_vt);
                    let st_nil = cp.ref_thm(stack_types_nil, st_nil_s);
                    let st_a_n2 = cp.app_eq(st_c, a_n2)?;
                    let st_eq_nil = cp.trans(st_a_n2, st_nil)?;
                    let ts1_eq_st = cp.sym(st_r1_eq)?;
                    let c_eq_n = cp.trans(ts1_eq_st, st_eq_nil)?;
                    let neq = ref_list_cons_neq_nil(cp, pc, vt, wt_el, vts)?;
                    let ff = cp.not_elim(l, neq, c_eq_n)?;
                    cp.false_elim(l, ff, goal)?
                };

                let br_c2 = {
                    let a_ex_v2 = cp.assume(h_ex_v2);
                    let a_ex_r2 = cp.assume(h_ex_r2);
                    let a_c2 = cp.assume(h_c2);
                    let st_c2 = cp.use_lemma(stack_types_cons, stc_s, vec![], vec![(0, wv, vv2), (1, stk, vr2)])?;
                    let st_a_c2 = cp.app_eq(st_c, a_c2)?;
                    let st_eq_2 = cp.trans(st_a_c2, st_c2)?;
                    let st_eq_2_s = cp.sym(st_eq_2)?;
                    let cons_eq2 = cp.trans(st_eq_2_s, st_r1_eq)?;
                    let wt_v2 = mk_wval_type(cp.arena_mut(), vv2);
                    let st_r2 = mk_stack_types(cp.arena_mut(), vr2);
                    let inj2 = ref_list_cons_inj(cp, pc, vt, wt_v2, st_r2, wt_el, vts)?;
                    let both2 = cp.mp(l, inj2, cons_eq2)?;
                    let st_r2_eq = cp.conj_r(l, both2)?;

                    // Reduce `STK_BINOP_I32/I64 f stk = CONS (WVAL_I32/I64 (f ...)) r2`
                    let bin_c = cp.arena_mut().mk_const0(if is_i64 { C_STK_BINOP_I64 } else { C_STK_BINOP_I32 });
                    let r_vf = cp.refl(vf)?;
                    let b1 = cp.app2_eq(bin_c, r_vf, a_c1)?;

                    let (vp1, vp2) = (cp.arena_mut().mk_fvar(2, p_ty), cp.arena_mut().mk_fvar(3, p_ty));
                    let (a_ext, b_ext, res_val) = if is_i64 {
                        let vx = cp.arena_mut().mk_fvar(4, t64);
                        let id64 = mk_lam(cp.arena_mut(), 4, t64, vx);
                        let z64 = cp.arena_mut().mk_const0(C_BV64_ZERO);
                        let c_z64 = cp.arena_mut().mk_abs(t32, z64);
                        let v1p = mk_fst(cp.arena_mut(), wv, stk, vp1);
                        let v2p = mk_fst(cp.arena_mut(), wv, stk, vp2);
                        let a64 = mk_sum_case(cp.arena_mut(), t32, t64, t64, v1p, c_z64, id64);
                        let b64 = mk_sum_case(cp.arena_mut(), t32, t64, t64, v2p, c_z64, id64);
                        let rv = mk_app2(cp.arena_mut(), vf, a64, b64);
                        (a64, b64, rv)
                    } else {
                        let vx = cp.arena_mut().mk_fvar(4, t32);
                        let id32 = mk_lam(cp.arena_mut(), 4, t32, vx);
                        let z32 = mk_bv32_zero(cp.arena_mut());
                        let c_z32 = cp.arena_mut().mk_abs(t64, z32);
                        let v1p = mk_fst(cp.arena_mut(), wv, stk, vp1);
                        let v2p = mk_fst(cp.arena_mut(), wv, stk, vp2);
                        let a32 = mk_sum_case(cp.arena_mut(), t32, t64, t32, v1p, id32, c_z32);
                        let b32 = mk_sum_case(cp.arena_mut(), t32, t64, t32, v2p, id32, c_z32);
                        let rv = mk_app2(cp.arena_mut(), vf, a32, b32);
                        (a32, b32, rv)
                    };
                    let _ = (a_ext, b_ext);
                    let r1p = mk_snd(cp.arena_mut(), wv, stk, vp1);
                    let r2p = mk_snd(cp.arena_mut(), wv, stk, vp2);
                    let wres = if is_i64 {
                        mk_wval_i64(cp.arena_mut(), res_val)
                    } else {
                        mk_wval_i32(cp.arena_mut(), res_val)
                    };
                    let pushed_p = mk_cons(cp.arena_mut(), wv, wres, r2p);
                    let inner_some = mk_lam(cp.arena_mut(), 3, p_ty, pushed_p);
                    let uc2p = mk_stk_uncons(cp.arena_mut(), r1p);
                    let inner_p = mk_opt_case(cp.arena_mut(), p_ty, stk, uc2p, nil_s, inner_some);
                    let outer_some = mk_lam(cp.arena_mut(), 2, p_ty, inner_p);

                    let u_bin_s = {
                        let x1 = cp.arena_mut().mk_fvar(1, stk);
                        let lhs = if is_i64 {
                            mk_stk_binop_i64(cp.arena_mut(), vf, x1)
                        } else {
                            mk_stk_binop_i32(cp.arena_mut(), vf, x1)
                        };
                        let uc1 = mk_stk_uncons(cp.arena_mut(), x1);
                        let rhs = mk_opt_case(cp.arena_mut(), p_ty, stk, uc1, nil_s, outer_some);
                        cp.arena_mut().mk_eq_typed(stk, lhs, rhs)
                    };
                    let b2 = cp.use_lemma(
                        if is_i64 { stk_binop_i64_unfold } else { stk_binop_i32_unfold },
                        u_bin_s,
                        vec![],
                        vec![(1, stk, c1)],
                    )?;
                    let uc1_th = cp.use_lemma(stk_uncons_cons, uc_s, vec![], vec![(0, wv, vv1), (1, stk, vr1)])?;
                    let oc_c = cp.arena_mut().mk_const(crate::godel_switch::C_OPT_CASE, vec![p_ty, stk]);
                    let r_nil = cp.refl(nil_s)?;
                    let r_os1 = cp.refl(outer_some)?;
                    let b3 = cp.app_many_eq(oc_c, &[uc1_th, r_nil, r_os1])?;
                    let pr1 = mk_pair(cp.arena_mut(), wv, stk, vv1, vr1);
                    let b4 = ref_opt_case_some(cp, pc, p_ty, stk, pr1, nil_s, outer_some)?;
                    let b5 = cp.beta(outer_some, pr1)?;

                    // In `b5`'s RHS, `SND pr1 = r1 = CONS v2 r2`, so `STK_UNCONS (SND pr1) = SOME (PAIR v2 r2)`
                    let (_, _, b5_rhs) = cp.arena().dest_eq(b5.concl)?;
                    let (b5_f1, inner_some_inst) = dest_app(cp.arena(), b5_rhs)?;
                    let _ = b5_f1;
                    let snd_pr1_eq = cp.snd_pair(l, wv, stk, vv1, vr1)?;
                    let snd_eq_c2 = cp.trans(snd_pr1_eq, a_c2)?;
                    let uc_c = cp.arena_mut().mk_const0(C_STK_UNCONS);
                    let uc2_th = cp.use_lemma(stk_uncons_cons, uc_s, vec![], vec![(0, wv, vv2), (1, stk, vr2)])?;
                    let uc_snd_a = cp.app_eq(uc_c, snd_eq_c2)?;
                    let uc_snd = cp.trans(uc_snd_a, uc2_th)?;
                    let r_is2 = cp.refl(inner_some_inst)?;
                    let b6 = cp.app_many_eq(oc_c, &[uc_snd, r_nil, r_is2])?;
                    let pr2 = mk_pair(cp.arena_mut(), wv, stk, vv2, vr2);
                    let b7 = ref_opt_case_some(cp, pc, p_ty, stk, pr2, nil_s, inner_some_inst)?;
                    let b8 = cp.beta(inner_some_inst, pr2)?;

                    // Extract `b8`'s RHS: `CONS (WVAL_I32/I64 res_val_inst) (SND pr2)`
                    let (_, _, b8_rhs) = cp.arena().dest_eq(b8.concl)?;
                    let (cons_head, _) = dest_app(cp.arena(), b8_rhs)?;
                    let (_, wval_inst) = dest_app(cp.arena(), cons_head)?;
                    let (_, val_inst) = dest_app(cp.arena(), wval_inst)?;
                    let cons_wv_c = cp.arena_mut().mk_const(C_CONS, vec![wv]);
                    let r_wval = cp.refl(wval_inst)?;
                    let snd_pr2 = cp.snd_pair(l, wv, stk, vv2, vr2)?;
                    let b9 = cp.app2_eq(cons_wv_c, r_wval, snd_pr2)?;
                    let bin_eq_cons = cp.trans_chain(&[b1, b2, b3, b4, b5, b6, b7, b8, b9])?;

                    // Compute `STACK_TYPES res_stk = CONS WT_el ts`
                    let s1 = cp.app_eq(st_c, bin_eq_cons)?;
                    let s2 = cp.use_lemma(
                        stack_types_cons,
                        stc_s,
                        vec![],
                        vec![(0, wv, wval_inst), (1, stk, vr2)],
                    )?;
                    let wt_eq = if is_i64 {
                        let x0 = cp.arena_mut().mk_fvar(0, t64);
                        let w64 = mk_wval_i64(cp.arena_mut(), x0);
                        let lhs = mk_wval_type(cp.arena_mut(), w64);
                        let s = cp.arena_mut().mk_eq_typed(vt, lhs, wt_el);
                        cp.use_lemma(vo.wval_type_i64, s, vec![], vec![(0, t64, val_inst)])?
                    } else {
                        let x0 = cp.arena_mut().mk_fvar(0, t32);
                        let w32 = mk_wval_i32(cp.arena_mut(), x0);
                        let lhs = mk_wval_type(cp.arena_mut(), w32);
                        let s = cp.arena_mut().mk_eq_typed(vt, lhs, wt_el);
                        cp.use_lemma(vo.wval_type_i32, s, vec![], vec![(0, t32, val_inst)])?
                    };
                    let cons_vt_c = cp.arena_mut().mk_const(C_CONS, vec![vt]);
                    let s3 = cp.app2_eq(cons_vt_c, wt_eq, st_r2_eq)?;
                    let st_res = cp.trans_chain(&[s1, s2, s3])?;
                    let sht_res = ref_sht_unfold(cp, res_stk, ts_1)?;
                    let g_th = cp.eq_mp_rev(sht_res, st_res)?;
                    let g1 = cp.exists_elim(l, a_ex_r2, 13, stk, g_th)?;
                    cp.exists_elim(l, a_ex_v2, 12, wv, g1)?
                };

                let imp_n2 = cp.disch(l, h_nil2, br_nil2)?;
                let imp_c2 = cp.disch(l, h_ex_v2, br_c2)?;
                let g_c1 = cp.or_elim(l, sc2, imp_n2, imp_c2)?;
                let g1 = cp.exists_elim(l, a_ex_r1, 11, stk, g_c1)?;
                cp.exists_elim(l, a_ex_v1, 10, wv, g1)?
            };

            let imp_n1 = cp.disch(l, h_nil1, br_nil1)?;
            let imp_c1 = cp.disch(l, h_ex_v1, br_c1)?;
            let res = cp.or_elim(l, sc1, imp_n1, imp_c1)?;
            cp.disch(l, hyp, res)
        })
    };

    let type_sound_binop_i32 = prove_binop_sound(core, false)?;
    let type_sound_binop_i64 = prove_binop_sound(core, true)?;

    // 8f. `type_sound_seq`:
    // `OP_PRESERVES_TYPE op1 ts1 ts2 ==> OP_PRESERVES_TYPE op2 ts2 ts3 ==> OP_PRESERVES_TYPE (\s. op2 (op1 s)) ts1 ts3`
    let type_sound_seq = admit_factored_thm(core, register_detwasm_laws_sigs, |cp| {
        let (b, wv, vt) = (
            cp.arena().ty_bool(),
            ty_wasm_val(cp.arena_mut()),
            ty_wasm_valtype(cp.arena_mut()),
        );
        let stk = ty_list(cp.arena_mut(), wv);
        let vtl = ty_list(cp.arena_mut(), vt);
        let op_ty = cp.arena_mut().ty_fun(stk, stk);
        let (vop1, vop2, vts1, vts2, vts3, vstk) = (
            cp.arena_mut().mk_fvar(0, op_ty),
            cp.arena_mut().mk_fvar(1, op_ty),
            cp.arena_mut().mk_fvar(2, vtl),
            cp.arena_mut().mk_fvar(3, vtl),
            cp.arena_mut().mk_fvar(4, vtl),
            cp.arena_mut().mk_fvar(5, stk),
        );
        let comp_op = {
            let s1 = cp.arena_mut().mk_app(vop1, vstk);
            let s2 = cp.arena_mut().mk_app(vop2, s1);
            mk_lam(cp.arena_mut(), 5, stk, s2)
        };
        let h1 = mk_op_preserves_type(cp.arena_mut(), vop1, vts1, vts2);
        let h2 = mk_op_preserves_type(cp.arena_mut(), vop2, vts2, vts3);
        let a_h1 = cp.assume(h1);
        let a_h2 = cp.assume(h2);

        let u_op_s = {
            let (xo, xt1, xt2, xs) = (
                cp.arena_mut().mk_fvar(0, op_ty),
                cp.arena_mut().mk_fvar(1, vtl),
                cp.arena_mut().mk_fvar(2, vtl),
                cp.arena_mut().mk_fvar(3, stk),
            );
            let lhs = mk_op_preserves_type(cp.arena_mut(), xo, xt1, xt2);
            let p1 = mk_stack_has_type(cp.arena_mut(), xs, xt1);
            let ox = cp.arena_mut().mk_app(xo, xs);
            let p2 = mk_stack_has_type(cp.arena_mut(), ox, xt2);
            let imp = mk_c_imp(cp.arena_mut(), p1, p2);
            let rhs = mk_c_forall(cp.arena_mut(), 3, stk, imp);
            cp.arena_mut().mk_eq_typed(b, lhs, rhs)
        };
        let u1 = cp.use_lemma(
            op_preserves_type_unfold,
            u_op_s,
            vec![],
            vec![(0, op_ty, vop1), (1, vtl, vts1), (2, vtl, vts2)],
        )?;
        let u2 = cp.use_lemma(
            op_preserves_type_unfold,
            u_op_s,
            vec![],
            vec![(0, op_ty, vop2), (1, vtl, vts2), (2, vtl, vts3)],
        )?;
        let u3 = cp.use_lemma(
            op_preserves_type_unfold,
            u_op_s,
            vec![],
            vec![(0, op_ty, comp_op), (1, vtl, vts1), (2, vtl, vts3)],
        )?;
        let fa1 = cp.eq_mp(u1, a_h1)?;
        let fa2 = cp.eq_mp(u2, a_h2)?;

        let h_stk = mk_stack_has_type(cp.arena_mut(), vstk, vts1);
        let a_stk = cp.assume(h_stk);
        let s1_tm = cp.arena_mut().mk_app(vop1, vstk);
        let fe1 = cp.forall_elim(l, fa1, vstk)?;
        let t_s1 = cp.mp(l, fe1, a_stk)?;
        let fe2 = cp.forall_elim(l, fa2, s1_tm)?;
        let t_s2 = cp.mp(l, fe2, t_s1)?;

        let beta_c = cp.beta(comp_op, vstk)?;
        let sht_c = cp.arena_mut().mk_const0(C_STACK_HAS_TYPE);
        let r_ts3 = cp.refl(vts3)?;
        let sht_rew = cp.app2_eq(sht_c, beta_c, r_ts3)?;
        let t_comp = cp.eq_mp_rev(sht_rew, t_s2)?;
        let imp_stk = cp.disch(l, h_stk, t_comp)?;
        let fa_comp = cp.forall_intro(l, 5, stk, imp_stk)?;
        let concl = cp.eq_mp_rev(u3, fa_comp)?;
        cp.disch_many(l, &[h1, h2], concl)
    })?;

    // 8g. `dw_step_n_type_sound`:
    // `(∀ s. STACK_HAS_TYPE (DW_STACK s) ts ==> STACK_HAS_TYPE (DW_STACK (step s)) ts)
    //   ==> STACK_HAS_TYPE (DW_STACK s0) ts ==> STACK_HAS_TYPE (DW_STACK (DW_RUN step s0 n)) ts`
    let dw_step_n_type_sound = admit_factored_thm(core, register_detwasm_laws_sigs, |cp| {
        let (b, nat, st, vt) = (
            cp.arena().ty_bool(),
            ty_nat(cp.arena_mut()),
            ty_dw_state(cp.arena_mut()),
            ty_wasm_valtype(cp.arena_mut()),
        );
        let vtl = ty_list(cp.arena_mut(), vt);
        let f_ty = cp.arena_mut().ty_fun(st, st);
        let p_ty = cp.arena_mut().ty_fun(st, b);
        let (vstep, vts, vs0, vn, vx) = (
            cp.arena_mut().mk_fvar(0, f_ty),
            cp.arena_mut().mk_fvar(1, vtl),
            cp.arena_mut().mk_fvar(2, st),
            cp.arena_mut().mk_fvar(3, nat),
            cp.arena_mut().mk_fvar(4, st),
        );
        let stk_x = mk_dw_stack(cp.arena_mut(), vx);
        let step_x = cp.arena_mut().mk_app(vstep, vx);
        let stk_sx = mk_dw_stack(cp.arena_mut(), step_x);
        let wt_x = mk_stack_has_type(cp.arena_mut(), stk_x, vts);
        let wt_sx = mk_stack_has_type(cp.arena_mut(), stk_sx, vts);
        let h_pres_body = mk_c_imp(cp.arena_mut(), wt_x, wt_sx);
        let h_pres = mk_c_forall(cp.arena_mut(), 4, st, h_pres_body);
        let stk_s0 = mk_dw_stack(cp.arena_mut(), vs0);
        let h_init = mk_stack_has_type(cp.arena_mut(), stk_s0, vts);
        let a_pres = cp.assume(h_pres);
        let a_init = cp.assume(h_init);

        let inv_pred = mk_lam(cp.arena_mut(), 4, st, wt_x);
        let inv_app_x = cp.arena_mut().mk_app(inv_pred, vx);
        let a_ix = cp.assume(inv_app_x);
        let beta_x = cp.beta(inv_pred, vx)?;
        let wt_x_th = cp.eq_mp(beta_x, a_ix)?;
        let pres_x = cp.forall_elim(l, a_pres, vx)?;
        let wt_sx_th = cp.mp(l, pres_x, wt_x_th)?;
        let beta_sx = cp.beta(inv_pred, step_x)?;
        let inv_sx_th = cp.eq_mp_rev(beta_sx, wt_sx_th)?;
        let inv_pres_body = cp.disch(l, inv_app_x, inv_sx_th)?;
        let inv_pres = cp.forall_intro(l, 4, st, inv_pres_body)?;

        let beta_s0 = cp.beta(inv_pred, vs0)?;
        let inv_init = cp.eq_mp_rev(beta_s0, a_init)?;

        let run_inv_s = {
            let (xf, xinv, xs, xn, xx) = (
                cp.arena_mut().mk_fvar(0, f_ty),
                cp.arena_mut().mk_fvar(1, p_ty),
                cp.arena_mut().mk_fvar(2, st),
                cp.arena_mut().mk_fvar(3, nat),
                cp.arena_mut().mk_fvar(4, st),
            );
            let ixx = cp.arena_mut().mk_app(xinv, xx);
            let fxx = cp.arena_mut().mk_app(xf, xx);
            let ifxx = cp.arena_mut().mk_app(xinv, fxx);
            let h1_b = mk_c_imp(cp.arena_mut(), ixx, ifxx);
            let h1 = mk_c_forall(cp.arena_mut(), 4, st, h1_b);
            let h2 = cp.arena_mut().mk_app(xinv, xs);
            let rn = mk_dw_run(cp.arena_mut(), xf, xs, xn);
            let c = cp.arena_mut().mk_app(xinv, rn);
            let i2 = mk_c_imp(cp.arena_mut(), h2, c);
            mk_c_imp(cp.arena_mut(), h1, i2)
        };
        let inv_imp = cp.use_lemma(
            vm.dw_run_inv,
            run_inv_s,
            vec![],
            vec![(0, f_ty, vstep), (1, p_ty, inv_pred), (2, st, vs0), (3, nat, vn)],
        )?;
        let inv_fin = cp.mp_many(l, inv_imp, &[inv_pres, inv_init])?;
        let ran = mk_dw_run(cp.arena_mut(), vstep, vs0, vn);
        let beta_fin = cp.beta(inv_pred, ran)?;
        let concl = cp.eq_mp(beta_fin, inv_fin)?;
        cp.disch_many(l, &[h_pres, h_init], concl)
    })?;

    Ok(TypeSoundnessPart {
        stack_types_def,
        stack_types_unfold,
        stack_has_type_def,
        stack_has_type_unfold,
        op_preserves_type_def,
        op_preserves_type_unfold,
        stk_uncons_def,
        stk_uncons_unfold,
        stk_push_i32_def,
        stk_push_i32_unfold,
        stk_push_i64_def,
        stk_push_i64_unfold,
        stk_binop_i32_def,
        stk_binop_i32_unfold,
        stk_binop_i64_def,
        stk_binop_i64_unfold,
        stk_drop_def,
        stk_drop_unfold,
        stack_types_nil,
        stack_types_cons,
        stk_list_cases,
        stk_uncons_nil,
        stk_uncons_cons,
        type_sound_push_i32,
        type_sound_push_i64,
        type_sound_drop,
        type_sound_binop_i32,
        type_sound_binop_i64,
        type_sound_seq,
        dw_step_n_type_sound,
    })
}

/// Admits the complete Stage 4 PR-49 Shard B1 DetWasm `0x07` theorem catalog.
pub fn admit_detwasm_laws(core: &mut Core) -> Result<DetWasmLawsHashes, CombError> {
    let pc = admit_proof_combinators(core)?;
    let bv = admit_bv_theory_with_pc(core, pc)?;
    let linmem = admit_linmem_theory_with_bv(core, bv)?;
    let abstract_vm = admit_abstract_vm_theory_with_pc(core, pc)?;
    admit_detwasm_laws_with_deps(core, pc, bv, linmem, abstract_vm)
}

/// Admits the complete Stage 4 PR-49 Shard B1 DetWasm `0x07` theorem catalog
/// reusing already-admitted PR-47 machine dependencies.
pub fn admit_detwasm_laws_with_deps(
    core: &mut Core,
    pc: ProofCombinatorHashes,
    bv: BvTheoryHashes,
    linmem: LinMemHashes,
    abstract_vm: AbstractVmHashes,
) -> Result<DetWasmLawsHashes, CombError> {
    let (
        nat_bitwise_zero,
        nat_bitwise_suc,
        nat_bitwise_all_false,
        nat_bit_at_zero,
        nat_mod_pow2_suc,
        nat_bitwise_proj_l,
    ) = admit_nat_bitwise_lemmas(core, &bv)?;

    let bv32_laws = admit_width_alu_ring_laws(
        core,
        &bv,
        DESC_BV32,
        &bv.bv32,
        nat_bitwise_all_false,
        nat_bit_at_zero,
        nat_bitwise_proj_l,
    )?;
    let bv64_laws = admit_width_alu_ring_laws(
        core,
        &bv,
        DESC_BV64,
        &bv.bv64,
        nat_bitwise_all_false,
        nat_bit_at_zero,
        nat_bitwise_proj_l,
    )?;

    let vo = admit_val_and_outcome_laws(core, &pc)?;
    let vm = admit_vm_fuel_ind_det_laws(core, &pc, &abstract_vm, &vo)?;
    let mem = admit_mem_isolation_laws(core, &pc, &linmem, &vm.dw_state_rec)?;
    let ts = admit_type_soundness_laws(core, &pc, &vo, &vm)?;

    Ok(DetWasmLawsHashes {
        pc,
        bv,
        linmem,
        abstract_vm,
        nat_bitwise_zero,
        nat_bitwise_suc,
        nat_bitwise_all_false,
        nat_bit_at_zero,
        nat_mod_pow2_suc,
        nat_bitwise_proj_l,
        bv32_laws,
        bv64_laws,
        valtype_enum: vo.valtype_enum,
        wval_i32_def: vo.wval_i32_def,
        wval_i32_unfold: vo.wval_i32_unfold,
        wval_i64_def: vo.wval_i64_def,
        wval_i64_unfold: vo.wval_i64_unfold,
        wval_type_def: vo.wval_type_def,
        wval_type_unfold: vo.wval_type_unfold,
        wval_type_i32: vo.wval_type_i32,
        wval_type_i64: vo.wval_type_i64,
        wval_i32_inj: vo.wval_i32_inj,
        wval_i64_inj: vo.wval_i64_inj,
        wval_i32_neq_i64: vo.wval_i32_neq_i64,
        wout_ok_def: vo.wout_ok_def,
        wout_ok_unfold: vo.wout_ok_unfold,
        wout_trap_def: vo.wout_trap_def,
        wout_trap_unfold: vo.wout_trap_unfold,
        wout_oof_def: vo.wout_oof_def,
        wout_is_ok_def: vo.wout_is_ok_def,
        wout_is_ok_unfold: vo.wout_is_ok_unfold,
        wout_seq_def: vo.wout_seq_def,
        wout_seq_unfold: vo.wout_seq_unfold,
        wout_ok_is_ok: vo.wout_ok_is_ok,
        wout_ok_neq_oof: vo.wout_ok_neq_oof,
        wout_ok_neq_trap: vo.wout_ok_neq_trap,
        wout_ok_inj: vo.wout_ok_inj,
        wout_oof_not_ok: vo.wout_oof_not_ok,
        wout_trap_not_ok: vo.wout_trap_not_ok,
        wout_is_ok_exists: vo.wout_is_ok_exists,
        wout_seq_ok: vo.wout_seq_ok,
        wout_ok_compose_is_ok: vo.wout_ok_compose_is_ok,
        wout_seq_det: vo.wout_seq_det,
        dw_state_rec: vm.dw_state_rec,
        dw_is_halted_def: vm.dw_is_halted_def,
        dw_is_halted_unfold: vm.dw_is_halted_unfold,
        dw_run_def: vm.dw_run_def,
        dw_run_unfold: vm.dw_run_unfold,
        dw_result_def: vm.dw_result_def,
        dw_result_unfold: vm.dw_result_unfold,
        dw_eval_def: vm.dw_eval_def,
        dw_eval_unfold: vm.dw_eval_unfold,
        dw_fuel_lt_def: vm.dw_fuel_lt_def,
        dw_fuel_lt_unfold: vm.dw_fuel_lt_unfold,
        dw_run_zero: vm.dw_run_zero,
        dw_run_compose: vm.dw_run_compose,
        dw_run_halted_stable: vm.dw_run_halted_stable,
        dw_run_fuel_mono: vm.dw_run_fuel_mono,
        dw_result_neq_oof_imp_halted: vm.dw_result_neq_oof_imp_halted,
        dw_eval_fuel_mono: vm.dw_eval_fuel_mono,
        dw_eval_oof_zero: vm.dw_eval_oof_zero,
        dw_run_ok_mono: vm.dw_run_ok_mono,
        dw_fuel_trans: vm.dw_fuel_trans,
        dw_fuel_ind: vm.dw_fuel_ind,
        dw_run_inv: vm.dw_run_inv,
        dw_decode_det: vm.dw_decode_det,
        dw_run_det: vm.dw_run_det,
        dw_eval_det: vm.dw_eval_det,
        dw_eval_unique_outcome: vm.dw_eval_unique_outcome,
        dw_load_u8_def: mem.dw_load_u8_def,
        dw_load_u8_unfold: mem.dw_load_u8_unfold,
        dw_store_u8_def: mem.dw_store_u8_def,
        dw_store_u8_unfold: mem.dw_store_u8_unfold,
        dw_load_u32_def: mem.dw_load_u32_def,
        dw_load_u32_unfold: mem.dw_load_u32_unfold,
        dw_store_u32_def: mem.dw_store_u32_def,
        dw_store_u32_unfold: mem.dw_store_u32_unfold,
        dw_load_u64_def: mem.dw_load_u64_def,
        dw_load_u64_unfold: mem.dw_load_u64_unfold,
        dw_store_u64_def: mem.dw_store_u64_def,
        dw_store_u64_unfold: mem.dw_store_u64_unfold,
        dw_grow_def: mem.dw_grow_def,
        dw_grow_unfold: mem.dw_grow_unfold,
        dw_mem_load_store_u8_same: mem.dw_mem_load_store_u8_same,
        dw_mem_load_store_u8_diff: mem.dw_mem_load_store_u8_diff,
        dw_mem_load_store_u32_same: mem.dw_mem_load_store_u32_same,
        dw_mem_load_store_u32_disjoint: mem.dw_mem_load_store_u32_disjoint,
        dw_mem_load_store_u64_same: mem.dw_mem_load_store_u64_same,
        dw_mem_load_store_u64_disjoint: mem.dw_mem_load_store_u64_disjoint,
        dw_mem_store_u32_preserves_frame: mem.dw_mem_store_u32_preserves_frame,
        dw_mem_grow_preserves_u32_in_bounds: mem.dw_mem_grow_preserves_u32_in_bounds,
        dw_mem_grow_zero_init: mem.dw_mem_grow_zero_init,
        dw_mem_grow_len_bounded: mem.dw_mem_grow_len_bounded,
        dw_mem_grow_preserves_max_pages: mem.dw_mem_grow_preserves_max_pages,
        stack_types_def: ts.stack_types_def,
        stack_types_unfold: ts.stack_types_unfold,
        stack_has_type_def: ts.stack_has_type_def,
        stack_has_type_unfold: ts.stack_has_type_unfold,
        op_preserves_type_def: ts.op_preserves_type_def,
        op_preserves_type_unfold: ts.op_preserves_type_unfold,
        stk_uncons_def: ts.stk_uncons_def,
        stk_uncons_unfold: ts.stk_uncons_unfold,
        stk_push_i32_def: ts.stk_push_i32_def,
        stk_push_i32_unfold: ts.stk_push_i32_unfold,
        stk_push_i64_def: ts.stk_push_i64_def,
        stk_push_i64_unfold: ts.stk_push_i64_unfold,
        stk_binop_i32_def: ts.stk_binop_i32_def,
        stk_binop_i32_unfold: ts.stk_binop_i32_unfold,
        stk_binop_i64_def: ts.stk_binop_i64_def,
        stk_binop_i64_unfold: ts.stk_binop_i64_unfold,
        stk_drop_def: ts.stk_drop_def,
        stk_drop_unfold: ts.stk_drop_unfold,
        stack_types_nil: ts.stack_types_nil,
        stack_types_cons: ts.stack_types_cons,
        stk_list_cases: ts.stk_list_cases,
        stk_uncons_nil: ts.stk_uncons_nil,
        stk_uncons_cons: ts.stk_uncons_cons,
        type_sound_push_i32: ts.type_sound_push_i32,
        type_sound_push_i64: ts.type_sound_push_i64,
        type_sound_drop: ts.type_sound_drop,
        type_sound_binop_i32: ts.type_sound_binop_i32,
        type_sound_binop_i64: ts.type_sound_binop_i64,
        type_sound_seq: ts.type_sound_seq,
        dw_step_n_type_sound: ts.dw_step_n_type_sound,
    })
}
