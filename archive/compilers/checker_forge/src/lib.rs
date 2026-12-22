#![forbid(unsafe_code)]

//! `CheckerForge`: Stage 4 PR-49 `CheckIR -> ChkISA` compiler, `pkg_reader`
//! envelope library (Lock 1 §2.5, §3.2, Rule 5.4), and compositional `0x07`
//! HOL-W proof synthesizer (`archive/compilers/checker_forge/`).

pub mod hoare;
pub mod ir;
pub mod k_policy;
pub mod k_poly34;
pub mod k_wasm_eval;
pub mod lower;
pub mod num_lemmas;
pub mod pkg_reader;
pub mod proof_helpers;
pub mod reflected_hol;
pub mod step_synth;
pub mod synth;
pub mod vm_lemmas;

pub use hoare::{
    admit_cf_hoare_theorems, close_checker_soundness, mk_bytes_lit, prove_bytes_lit_len,
    prove_bytes_lit_nth_snd, prove_mem_load32_eq_lits, prove_mem_load64_eq_lits,
    prove_mem_load8_eq_lit, prove_ro_frame_run, prove_safe_goal_at, prove_safe_nonaccept_sink,
    prove_safe_step_cont, prove_safe_step_jz, prove_safe_while_ind, prove_vm_run_compose,
    CfHoareTheorems, CheckerForgeBundle,
};

pub use ir::{BinOpKind, CheckIR, IrBuilder, LoopInvHol, MemWidth, Operand, ReturnCode, VarId};
pub use lower::{
    encode_const64, lower_check_ir, lower_check_ir_with_pins, CompiledChecker, CompiledLoop,
    LowerError, MAX_USER_REGS, TMP_REG_A, TMP_REG_B,
};
pub use num_lemmas::{
    admit_cf_num_theorems, mk_cf_num, prove_cf_add, prove_cf_byte_to_nat, prove_cf_div_mod,
    prove_cf_le, prove_cf_lt, prove_cf_mul, prove_cf_neq, prove_cf_sub, prove_cf_suc,
    register_cf_num_sigs, CfNumTheorems, C_CF_BIT0, C_CF_BIT1,
};
pub use pkg_reader::{
    emit_check_bytes_eq, emit_load_header, emit_read_u16, emit_read_u32, emit_skip_canon_type,
    emit_skip_pkg_sig, emit_verify_ctx_exact, PkgHeaderVars, OFF_CERT_LEN, OFF_CLAIM_LEN,
    OFF_PKG_START, SCRATCH_REGION_0, SCRATCH_REGION_1, SCRATCH_REGION_2, SCRATCH_REGION_3,
};
pub use reflected_hol::{
    admit_reflected_hol_theorems, mk_htm_and, mk_htm_eq, mk_htm_false, mk_htm_forall, mk_htm_imp,
    mk_htm_list, mk_htm_not, mk_htm_true, mk_hty_bool, mk_hty_fun, mk_hty_ind, mk_pkg_wf, mk_sig0,
    mk_tm_has_ty, mk_ty_wf, prove_list_mem_nth, rh_abs, rh_and_elim1, rh_and_elim2, rh_and_intro,
    rh_assume, rh_beta, rh_close_prov_holw, rh_cong_arg, rh_cong_fun, rh_ctx_nth,
    rh_deduct_antisym, rh_eq_mp, rh_eq_sym, rh_eqt_elim, rh_eqt_intro, rh_forall_elim,
    rh_inst_term, rh_inst_type, rh_mk_comb, rh_mp, rh_ref_ctx, rh_refl, rh_rewrite_lhs,
    rh_rewrite_rhs, rh_sym, rh_trans, ReflectedHolTheorems,
};
pub use step_synth::{
    admit_cf_step_theorems, build_v2_chk_blob, build_v2_reg_blob, prove_vm_step_at_pc,
    prove_vm_step_at_pc_norm, sync_core_to_seed, verify_soundness_template_exact,
    write_v2_cas_ledger, CfStepTheorems, ProgTreeNode, SeedSyncState,
};
pub use synth::{
    admit_cf_ram_theorems, emit_check_bytes_exact_chunked, mk_bytes_eq_conj, mk_inv_mem_ro,
    prove_bv64_of_num_id, prove_mem_store64_load64_nonoverlap, prove_mem_store64_load64_same,
    prove_mem_store64_preserves_ro, CfRamTheorems, CheckBytesSpec, ChunkedBytesProof, ProofSynth,
    DEFAULT_CHUNK_SIZE, MAX_CHUNK_SIZE,
};
pub use vm_lemmas::{
    admit_cf_vm_theorems, convert_to_prim_soundness_template, mk_cf_safe, mk_cf_safe_at,
    mk_cf_safe_lt, mk_mem_load32, mk_mem_load64, mk_mem_load8, mk_mem_store32, mk_mem_store64,
    mk_mem_store8, mk_reg_set, mk_vm_state, register_cf_vm_sigs, ty_cf_inv, ty_cf_mem_upd,
    ty_cf_reg_upd, CfVmTheorems, C_CF_SAFE, C_CF_SAFE_AT, C_CF_SAFE_LT,
};
