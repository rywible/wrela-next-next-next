#![forbid(unsafe_code)]

pub mod cas;
pub mod core;
mod decisions;
pub mod detwasm;
pub mod hol;
pub mod holb;
mod pins;
pub mod proof;
pub mod proofs;
pub mod relation;
pub use holw_core::seed;
pub mod sha256;
pub mod v2;
pub mod wasm_asm;
pub mod wasm_axioms;

pub const SDK_VERSION: u32 = 1;

pub const fn sdk_version() -> u32 {
    SDK_VERSION
}

pub use proof::{
    build_detvm_block_concl_sdk, build_detvm_init_concl_sdk, dest_outcome_lit, intern_outcome_lit,
    mk_and_rhs, mk_c_and, mk_c_imp, mk_c_true, mk_conj_list, mk_encode_i32_le_term,
    mk_eval_eq_term, mk_eval_wasm_term, mk_imp_rhs, mk_le32_input, mk_outcome_ok_i32_term,
    mk_pack_wchk_input_term, mk_wasm_bytes_term, mk_wasm_is_ok_term, outcome_lit_from_kind,
    PreludeRefs, ProofBuilder, C_AND, C_IMP, C_TRUE,
};
pub use proofs::{
    checker_spec_formula, policy_surjective_formula, prove_policy_refines,
    prove_policy_surjective, prove_resource_bound, prove_sound_checker,
    prove_truth_table_implements, truth_table_spec_formula, CheckerCase,
};
pub use wasm_asm::WasmBuilder;
