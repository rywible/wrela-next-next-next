#![forbid(unsafe_code)]

//! `CheckerForge`: Stage 4 PR-49 `CheckIR -> ChkISA` compiler, `pkg_reader`
//! envelope library (Lock 1 §2.5, §3.2, Rule 5.4), and compositional `0x07`
//! HOL-W proof synthesizer (`archive/compilers/checker_forge/`).

pub mod hoare;
pub mod ir;
pub mod lower;
pub mod num_lemmas;
pub mod pkg_reader;
pub mod proof_helpers;
pub mod step_synth;
pub mod vm_lemmas;

pub use hoare::{admit_cf_hoare_theorems, prove_safe_nonaccept_sink, CfHoareTheorems};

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
pub use step_synth::{
    admit_cf_step_theorems, build_v2_chk_blob, build_v2_reg_blob, prove_vm_step_at_pc,
    sync_core_to_seed, verify_soundness_template_exact, CfStepTheorems, ProgTreeNode,
    SeedSyncState,
};
