#![forbid(unsafe_code)]

//! Pure `0x07` `ConstantTimeSecrets`, `IsaRow` schema, and sound address-vs-value
//! taint checker (`archive/theories/src/constant_time.rs`, Stage 6 PR-60 Shard 1b).
//!
//! Strictly disjoint external ID partitions (Lock 3 §1.1, §2.4, §3.2):
//! - `0x3034_0080..=0x3034_00FF`: `IsaRow` (`C_ISA_ROW = 0x3034_0080`), field
//!   accessors, `isa_row_wf`, and `Bv16` subtype (`TY_BV16`).
//! - `0x3033_0000..=0x3033_FFFF`: `Label` (`Public`, `Secret`, `label_join`),
//!   `role_flags` bit predicates (`bit0..bit7`), `LeakEvent` (`LeakBranch`,
//!   `LeakMem`, `LeakVarLat`, `LeakSyscall`, `LeakTrap`), `CtState`, `CtEnv`,
//!   `CtInstr`, `low_equiv`, `leak_trace`, `ConstantTimeSecrets`,
//!   `ct_taint_check`, soundness, composition (`ct_seq`, `ct_for_public_bound`,
//!   `ct_call`), heap-taint anti-laundering, 3 negative controls, and 2 positive
//!   witnesses.
//!
//! Every definition is conservative (`DefConst` / witnessed `DefType`), every
//! theorem replays with `used_axioms <= 0x07` (`conditional_bridges = 0`), and
//! zero panicking constructs appear in non-test code.

use holw_core::core::Core;
use holw_core::hol::{ConstSig, HolArena, TermId, TypeId};
use holw_core::sha256::Hash;
use holw_sdk::{mk_c_and, mk_c_imp, mk_c_true, C_AND};

use crate::bv::{
    admit_bv_theory, mk_bv32_zero, mk_bv64_of_nat, mk_bv64_rep, mk_bv8_of_nat, mk_bv8_rep,
    mk_bv8_zero, mk_nat_pow2, register_bv_sigs, ty_bv32, ty_bv64, ty_bv8, BvTheoryHashes,
    C_BV64_ADD, C_BV64_DIVU, C_BV64_OR, C_BV64_SHL, C_BV64_SHRU, C_BV64_SUB, C_BV64_XOR,
    C_BV64_ZERO, C_BV8_MOD, C_NAT_BIT_AT, C_NAT_POW2,
};
use crate::godel_switch::{
    mk_list_len, mk_nat_add, mk_nat_div, mk_nat_le, mk_nat_lt, mk_nat_mod, mk_nat_mul,
    mk_nat_numeral, mk_nat_rec, mk_none, mk_opt_case, mk_some, ty_option, NatArithHashes,
    C_NAT_ADD, C_NAT_DIV, C_NAT_LE, C_NAT_LT, C_NAT_MOD, C_NAT_MUL, C_OPT_CASE,
};
use crate::logic::{
    dest_app, mk_app2, mk_app3, mk_app_many, mk_c_cond, mk_c_false, mk_c_forall, mk_c_not,
    mk_c_or, mk_fst, mk_lam, mk_lam_many, mk_pair, mk_snd, ty_pair, LogicHashes, Step, TheoryArena,
    TypeBijectionHashes, C_COND, C_FST, C_NOT, C_OR, C_PAIR, C_SND,
};
use crate::nat_list::{
    mk_append, mk_cons, mk_list_fold, mk_nat_suc, mk_nat_zero, mk_nil, ty_list, ty_nat,
    NatListHashes, C_APPEND, C_CONS, C_NAT_SUC,
};
use crate::proof_combinators::{
    admit_def_const_safe, admit_enum_def_type, admit_factored_thm, admit_record_def_type,
    admit_subtype_def_type, admit_unfold_safe, ty_fun_many, CombError, CombProof,
    EnumDefTypeHashes, RecordDefTypeHashes,
};

// ============================================================================
// Disjoint Constant & Type ID Blocks (Lock 3 §1.1, §2.4, §3.2)
// ============================================================================

/// Reserved `IsaRow` + `Bv16` sub-range inside `0x3034_xxxx`.
pub const _ISA_ROW_ID_RANGE: (u32, u32) = (0x3034_0080, 0x3034_00FF);

/// Reserved `constant_time` block (`0x3033_xxxx`).
pub const _CONSTANT_TIME_ID_RANGE: (u32, u32) = (0x3033_0000, 0x3033_FFFF);

// ---- `0x3034_0080..00FF`: `IsaRow` schema & `Bv16` ----
pub const C_ISA_ROW: u32 = 0x3034_0080;
pub const TY_ISA_ROW: u32 = 0x3034_0081;
pub const C_ABS_ISA_ROW: u32 = 0x3034_0082;
pub const C_REP_ISA_ROW: u32 = 0x3034_0083;
pub const C_ISA_OP_ID: u32 = 0x3034_0084;
pub const C_ISA_ENC_PREFIX: u32 = 0x3034_0085;
pub const C_ISA_ENC_FORM_OR_MASK: u32 = 0x3034_0086;
pub const C_ISA_OP_CLASS: u32 = 0x3034_0087;
pub const C_ISA_ROLE_FLAGS: u32 = 0x3034_0088;
pub const C_ISA_SEM_FN: u32 = 0x3034_0089;
pub const C_ISA_IS_CONSTANT_TIME: u32 = 0x3034_008A;
pub const C_ISA_ROW_WF: u32 = 0x3034_008B;

pub const TY_BV16: u32 = 0x3034_0090;
pub const C_BV16_MOD: u32 = 0x3034_0091;
pub const C_IS_BV16_REP: u32 = 0x3034_0092;
pub const C_ABS_BV16: u32 = 0x3034_0093;
pub const C_REP_BV16: u32 = 0x3034_0094;
pub const C_BV16_OF_NAT: u32 = 0x3034_0095;
pub const C_BV16_ZERO: u32 = 0x3034_0096;

// ---- `0x3033_0001..000F`: `Label` lattice ----
pub const TY_LABEL: u32 = 0x3033_0001;
pub const C_IS_LABEL_REP: u32 = 0x3033_0002;
pub const C_ABS_LABEL: u32 = 0x3033_0003;
pub const C_REP_LABEL: u32 = 0x3033_0004;
pub const C_LBL_PUBLIC: u32 = 0x3033_0005;
pub const C_LBL_SECRET: u32 = 0x3033_0006;
pub const C_LABEL_JOIN: u32 = 0x3033_0007;
pub const C_LABEL_LE: u32 = 0x3033_0008;

// ---- `0x3033_0010..001F`: `role_flags` bit predicates ----
pub const C_RF_IS_MEM: u32 = 0x3033_0010;
pub const C_RF_IS_COND_BRANCH: u32 = 0x3033_0011;
pub const C_RF_IS_INDIRECT_CF: u32 = 0x3033_0012;
pub const C_RF_IS_VARLAT: u32 = 0x3033_0013;
pub const C_RF_IS_SYSCALL: u32 = 0x3033_0014;
pub const C_RF_IS_TRAP: u32 = 0x3033_0015;
pub const C_RF_READS_FLAGS: u32 = 0x3033_0016;
pub const C_RF_WRITES_FLAGS: u32 = 0x3033_0017;
pub const C_RF_HAS_LEAK_ROLE: u32 = 0x3033_0018;

// ---- `0x3033_0030..004F`: `LeakEvent` ----
pub const TY_LEAK_EVENT: u32 = 0x3033_0030;
pub const C_ABS_LEAK_EVENT: u32 = 0x3033_0031;
pub const C_REP_LEAK_EVENT: u32 = 0x3033_0032;
pub const C_MK_LEAK_EVENT: u32 = 0x3033_0033;
pub const C_LEAK_TAG: u32 = 0x3033_0034;
pub const C_LEAK_PC: u32 = 0x3033_0035;
pub const C_LEAK_ARG1: u32 = 0x3033_0036;
pub const C_LEAK_ARG2: u32 = 0x3033_0037;
pub const C_LEAK_OP_ID: u32 = 0x3033_0038;
pub const C_LEAK_WIDTH: u32 = 0x3033_0039;
pub const C_LEAK_IS_WRITE: u32 = 0x3033_003A;
pub const C_LEAK_BRANCH: u32 = 0x3033_0040;
pub const C_LEAK_MEM: u32 = 0x3033_0041;
pub const C_LEAK_VARLAT: u32 = 0x3033_0042;
pub const C_LEAK_SYSCALL: u32 = 0x3033_0043;
pub const C_LEAK_TRAP: u32 = 0x3033_0044;

// ---- `0x3033_0050..005F`: `CtState` ----
pub const TY_CT_STATE: u32 = 0x3033_0050;
pub const C_ABS_CT_STATE: u32 = 0x3033_0051;
pub const C_REP_CT_STATE: u32 = 0x3033_0052;
pub const C_MK_CT_STATE: u32 = 0x3033_0053;
pub const C_ST_PC: u32 = 0x3033_0054;
pub const C_ST_REGS: u32 = 0x3033_0055;
pub const C_ST_FLAGS: u32 = 0x3033_0056;
pub const C_ST_STACK: u32 = 0x3033_0057;
pub const C_ST_HEAP: u32 = 0x3033_0058;

// ---- `0x3033_0060..006F`: `CtEnv` (pub_mask / taint map) ----
pub const TY_CT_ENV: u32 = 0x3033_0060;
pub const C_ABS_CT_ENV: u32 = 0x3033_0061;
pub const C_REP_CT_ENV: u32 = 0x3033_0062;
pub const C_MK_CT_ENV: u32 = 0x3033_0063;
pub const C_ENV_REGS: u32 = 0x3033_0064;
pub const C_ENV_FLAGS: u32 = 0x3033_0065;
pub const C_ENV_STACK: u32 = 0x3033_0066;
pub const C_ENV_HEAP: u32 = 0x3033_0067;

// ---- `0x3033_0070..007F`: `CtInstr` ----
pub const TY_CT_INSTR: u32 = 0x3033_0070;
pub const C_ABS_CT_INSTR: u32 = 0x3033_0071;
pub const C_REP_CT_INSTR: u32 = 0x3033_0072;
pub const C_MK_CT_INSTR: u32 = 0x3033_0073;
pub const C_IN_OP: u32 = 0x3033_0074;
pub const C_IN_DST: u32 = 0x3033_0075;
pub const C_IN_SRC1: u32 = 0x3033_0076;
pub const C_IN_SRC2: u32 = 0x3033_0077;
pub const C_IN_IMM: u32 = 0x3033_0078;
pub const C_IN_IS_SELF_ZERO: u32 = 0x3033_0079;
pub const C_IN_IS_STACK: u32 = 0x3033_007A;
pub const C_IN_IS_STORE: u32 = 0x3033_007B;

// ---- `0x3033_0080..00BF`: Semantics, `low_equiv`, `leak_trace`, `ConstantTimeSecrets`, `ct_taint_check` ----
pub const C_FN_UPDATE: u32 = 0x3033_0080;
pub const C_ALU_SEM: u32 = 0x3033_0081;
pub const C_FLAGS_SEM: u32 = 0x3033_0082;
pub const C_LOW_EQUIV: u32 = 0x3033_0083;
pub const C_CT_ENV_LE: u32 = 0x3033_0084;
pub const C_CT_STEP_LEAK_NONMEM: u32 = 0x3033_0085;
pub const C_CT_STEP_PC_NONMEM: u32 = 0x3033_0086;
pub const C_CT_STEP_STATE: u32 = 0x3033_0087;
pub const C_CT_STEP_LEAK: u32 = 0x3033_0088;
pub const C_CT_EXEC: u32 = 0x3033_0089;
pub const C_CT_EXEC_STATE: u32 = 0x3033_008A;
pub const C_LEAK_TRACE: u32 = 0x3033_008B;
pub const C_CONSTANT_TIME_SECRETS: u32 = 0x3033_008C;
pub const C_CT_WITH_POST: u32 = 0x3033_008D;
pub const C_CT_CHECK_INSTR: u32 = 0x3033_008E;
pub const C_CT_TAINT_STEP: u32 = 0x3033_008F;
pub const C_CT_TAINT_CHECK: u32 = 0x3033_0090;
pub const C_CT_TAINT_FINAL: u32 = 0x3033_0091;
pub const C_CT_REPEAT: u32 = 0x3033_0092;
pub const C_CT_CALL_PROG: u32 = 0x3033_0093;

// ---- `0x3033_0100..013F`: Concrete Reference ISA, Negative Controls & Positive Witnesses ----
pub const C_STD_ISA: u32 = 0x3033_0100;
pub const C_PROG_NEG_BRANCH: u32 = 0x3033_0110;
pub const C_ENV_NEG_BRANCH: u32 = 0x3033_0111;
pub const C_PROG_NEG_SBOX: u32 = 0x3033_0112;
pub const C_ENV_NEG_SBOX: u32 = 0x3033_0113;
pub const C_PROG_NEG_DIV: u32 = 0x3033_0114;
pub const C_ENV_NEG_DIV: u32 = 0x3033_0115;
pub const C_PROG_HEAP_LAUNDER: u32 = 0x3033_0116;
pub const C_ENV_HEAP_LAUNDER: u32 = 0x3033_0117;
pub const C_PROG_POS_CMOV: u32 = 0x3033_0120;
pub const C_ENV_POS_CMOV: u32 = 0x3033_0121;
pub const C_PROG_POS_ARX_QR: u32 = 0x3033_0122;
pub const C_ENV_POS_ARX_QR: u32 = 0x3033_0123;

/// Reference ISA op_id indices inside `C_STD_ISA`.
pub const OP_ADD: u32 = 0;
pub const OP_SUB: u32 = 1;
pub const OP_XOR: u32 = 2;
pub const OP_ROR: u32 = 3;
pub const OP_CMP: u32 = 4;
pub const OP_CMOV: u32 = 5;
pub const OP_MEM_LOAD: u32 = 6;
pub const OP_MEM_STORE: u32 = 7;
pub const OP_DIV: u32 = 8;
pub const OP_JCC: u32 = 9;
pub const OP_JMP_R: u32 = 10;
pub const OP_SYSCALL: u32 = 11;
pub const OP_TRAP: u32 = 12;

/// Role-flag bit masks (Lock 3 §2.4 & §3.2).
pub const RF_MASK_IS_MEM: u8 = 0x01;
pub const RF_MASK_IS_COND_BRANCH: u8 = 0x02;
pub const RF_MASK_IS_INDIRECT_CF: u8 = 0x04;
pub const RF_MASK_IS_VARLAT: u8 = 0x08;
pub const RF_MASK_IS_SYSCALL: u8 = 0x10;
pub const RF_MASK_IS_TRAP: u8 = 0x20;
pub const RF_MASK_READS_FLAGS: u8 = 0x40;
pub const RF_MASK_WRITES_FLAGS: u8 = 0x80;

// ============================================================================
// Admitted Hash Catalog
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConstantTimeHashes {
    pub bv: BvTheoryHashes,

    // Bv16 (`0x3034_0090..0096`)
    pub bv16_mod_def: Hash,
    pub bv16_mod_pos: Hash,
    pub bv16_is_rep_def: Hash,
    pub bv16_is_rep_unfold: Hash,
    pub bv16_bij: TypeBijectionHashes,
    pub bv16_of_nat_def: Hash,
    pub bv16_of_nat_unfold: Hash,
    pub bv16_zero_def: Hash,

    // Label (`0x3033_0001..0008`)
    pub label_enum: EnumDefTypeHashes,
    pub label_join_def: Hash,
    pub label_join_unfold: Hash,
    pub label_le_def: Hash,
    pub label_le_unfold: Hash,
    pub label_join_public_l: Hash,
    pub label_join_secret_l: Hash,
    pub label_join_public_r: Hash,
    pub label_join_secret_r: Hash,
    pub label_join_comm: Hash,
    pub label_join_assoc: Hash,
    pub label_join_idem: Hash,
    pub label_join_eq_public_iff: Hash,

    // Binary bit_at & role_flags (`0x3033_0010..0018`)
    pub bit0_lt_bit0: Hash,
    pub bit1_lt_bit0: Hash,
    pub bit_at_zero: Hash,
    pub bit_at_bit0_zero: Hash,
    pub bit_at_bit1_zero: Hash,
    pub bit_at_bit0_suc: Hash,
    pub bit_at_bit1_suc: Hash,
    pub rf_is_mem_def: Hash,
    pub rf_is_mem_unfold: Hash,
    pub rf_is_cond_branch_def: Hash,
    pub rf_is_cond_branch_unfold: Hash,
    pub rf_is_indirect_cf_def: Hash,
    pub rf_is_indirect_cf_unfold: Hash,
    pub rf_is_varlat_def: Hash,
    pub rf_is_varlat_unfold: Hash,
    pub rf_is_syscall_def: Hash,
    pub rf_is_syscall_unfold: Hash,
    pub rf_is_trap_def: Hash,
    pub rf_is_trap_unfold: Hash,
    pub rf_reads_flags_def: Hash,
    pub rf_reads_flags_unfold: Hash,
    pub rf_writes_flags_def: Hash,
    pub rf_writes_flags_unfold: Hash,
    pub rf_has_leak_role_def: Hash,
    pub rf_has_leak_role_unfold: Hash,

    // IsaRow (`0x3034_0080..008B`)
    pub isa_row_rec: RecordDefTypeHashes,
    pub isa_row_wf_def: Hash,
    pub isa_row_wf_unfold: Hash,

    // LeakEvent (`0x3033_0030..0044`)
    pub leak_event_rec: RecordDefTypeHashes,
    pub leak_branch_def: Hash,
    pub leak_branch_unfold: Hash,
    pub leak_mem_def: Hash,
    pub leak_mem_unfold: Hash,
    pub leak_varlat_def: Hash,
    pub leak_varlat_unfold: Hash,
    pub leak_syscall_def: Hash,
    pub leak_syscall_unfold: Hash,
    pub leak_trap_def: Hash,
    pub leak_trap_unfold: Hash,
    pub leak_branch_inj: Hash,
    pub leak_mem_inj: Hash,
    pub leak_varlat_inj: Hash,
    pub leak_syscall_inj: Hash,
    pub leak_branch_neq_mem: Hash,
    pub leak_branch_neq_varlat: Hash,
    pub leak_mem_neq_varlat: Hash,

    // Machine records (`CtState`, `CtEnv`, `CtInstr`)
    pub ct_state_rec: RecordDefTypeHashes,
    pub ct_env_rec: RecordDefTypeHashes,
    pub ct_instr_rec: RecordDefTypeHashes,

    // Core definitions
    pub fn_update_def: Hash,
    pub fn_update_unfold: Hash,
    pub fn_update_same: Hash,
    pub fn_update_diff: Hash,
    pub alu_sem_def: Hash,
    pub alu_sem_unfold: Hash,
    pub flags_sem_def: Hash,
    pub flags_sem_unfold: Hash,
    pub low_equiv_def: Hash,
    pub low_equiv_unfold: Hash,
    pub ct_env_le_def: Hash,
    pub ct_env_le_unfold: Hash,
    pub ct_env_le_refl: Hash,
    pub low_equiv_weaken: Hash,
    pub ct_step_leak_nonmem_def: Hash,
    pub ct_step_leak_nonmem_unfold: Hash,
    pub ct_step_pc_nonmem_def: Hash,
    pub ct_step_pc_nonmem_unfold: Hash,
    pub ct_step_state_def: Hash,
    pub ct_step_state_unfold: Hash,
    pub ct_step_leak_def: Hash,
    pub ct_step_leak_unfold: Hash,
    pub ct_exec_def: Hash,
    pub ct_exec_unfold: Hash,
    pub ct_exec_nil: Hash,
    pub ct_exec_cons_zero: Hash,
    pub ct_exec_cons_suc: Hash,
    pub ct_exec_state_def: Hash,
    pub ct_exec_state_unfold: Hash,
    pub leak_trace_def: Hash,
    pub leak_trace_unfold: Hash,
    pub constant_time_secrets_def: Hash,
    pub constant_time_secrets_unfold: Hash,
    pub ct_with_post_def: Hash,
    pub ct_with_post_unfold: Hash,
    pub ct_check_instr_def: Hash,
    pub ct_check_instr_unfold: Hash,
    pub ct_taint_step_def: Hash,
    pub ct_taint_step_unfold: Hash,
    pub ct_taint_check_def: Hash,
    pub ct_taint_check_unfold: Hash,
    pub ct_taint_check_nil: Hash,
    pub ct_taint_check_cons: Hash,
    pub ct_taint_final_def: Hash,
    pub ct_taint_final_unfold: Hash,
    pub ct_taint_final_nil: Hash,
    pub ct_taint_final_cons: Hash,
    pub ct_repeat_def: Hash,
    pub ct_repeat_unfold: Hash,
    pub ct_repeat_zero: Hash,
    pub ct_repeat_suc: Hash,
    pub ct_call_prog_def: Hash,
    pub ct_call_prog_unfold: Hash,

    // Soundness, composition & heap-taint anti-laundering theorems
    pub ct_step_sound: Hash,
    pub ct_with_post_implies_ct: Hash,
    pub ct_with_post_weaken: Hash,
    pub ct_taint_check_sound_full: Hash,
    pub ct_taint_check_implies_constant_time: Hash,
    pub ct_exec_append_le: Hash,
    pub ct_exec_append_add: Hash,
    pub ct_seq_with_post: Hash,
    pub ct_seq: Hash,
    pub ct_for_public_bound: Hash,
    pub ct_call: Hash,
    pub ct_heap_taint_sound: Hash,
    pub ct_self_zero_public: Hash,

    // Reference ISA & concrete witnesses / controls
    pub std_isa_def: Hash,
    pub std_isa_unfold: Hash,
    pub prog_neg_branch_def: Hash,
    pub env_neg_branch_def: Hash,
    pub prog_neg_sbox_def: Hash,
    pub env_neg_sbox_def: Hash,
    pub prog_neg_div_def: Hash,
    pub env_neg_div_def: Hash,
    pub prog_heap_launder_def: Hash,
    pub env_heap_launder_def: Hash,
    pub prog_pos_cmov_def: Hash,
    pub env_pos_cmov_def: Hash,
    pub prog_pos_arx_qr_def: Hash,
    pub env_pos_arx_qr_def: Hash,

    // 3 Negative Controls + Heap Laundering Rejection (0 hypotheses!)
    pub neg_ctrl_secret_branch_violates_ct: Hash,
    pub neg_ctrl_secret_branch_rejected: Hash,
    pub neg_ctrl_secret_sbox_violates_ct: Hash,
    pub neg_ctrl_secret_sbox_rejected: Hash,
    pub neg_ctrl_secret_div_violates_ct: Hash,
    pub neg_ctrl_secret_div_rejected: Hash,
    pub ct_heap_laundering_rejected: Hash,

    // 2 Positive Witnesses (0 hypotheses!)
    pub pos_witness_cmov_taint_ok: Hash,
    pub pos_witness_cmov_constant_time: Hash,
    pub pos_witness_arx_qr_taint_ok: Hash,
    pub pos_witness_arx_qr_constant_time: Hash,
}

impl ConstantTimeHashes {
    /// Returns every distinct `0x07` theorem hash admitted by `constant_time.rs`.
    pub fn constant_time_theorem_hashes(&self) -> Vec<Hash> {
        let mut out = Vec::new();
        let mut push = |h: Hash| {
            if !out.contains(&h) {
                out.push(h);
            }
        };
        let push_bij = |push: &mut dyn FnMut(Hash), b: &TypeBijectionHashes| {
            push(b.abs_rep_fn);
            push(b.rep_abs_fn);
            push(b.abs_rep);
            push(b.rep_abs);
            push(b.rep_prop);
            push(b.rep_inj);
        };
        let push_rec = |push: &mut dyn FnMut(Hash), r: &RecordDefTypeHashes| {
            push_bij(push, &r.bij);
            push(r.mk_def);
            push(r.mk_unfold);
            for &h in &r.proj_defs {
                push(h);
            }
            for &h in &r.proj_unfolds {
                push(h);
            }
            for &h in &r.proj_mk {
                push(h);
            }
            push(r.surj);
            push(r.inj);
        };
        let push_enum = |push: &mut dyn FnMut(Hash), e: &EnumDefTypeHashes| {
            push(e.is_rep_def);
            push(e.is_rep_unfold);
            push_bij(push, &e.bij);
            for &h in &e.ctor_defs {
                push(h);
            }
            for &h in &e.rep_ctors {
                push(h);
            }
            for &(_, _, h) in &e.pairwise_neq {
                push(h);
            }
            push(e.exhaustiveness);
        };

        push(self.bv16_mod_def);
        push(self.bv16_mod_pos);
        push(self.bv16_is_rep_def);
        push(self.bv16_is_rep_unfold);
        push_bij(&mut push, &self.bv16_bij);
        push(self.bv16_of_nat_def);
        push(self.bv16_of_nat_unfold);
        push(self.bv16_zero_def);

        push_enum(&mut push, &self.label_enum);
        push(self.label_join_def);
        push(self.label_join_unfold);
        push(self.label_le_def);
        push(self.label_le_unfold);
        push(self.label_join_public_l);
        push(self.label_join_secret_l);
        push(self.label_join_public_r);
        push(self.label_join_secret_r);
        push(self.label_join_comm);
        push(self.label_join_assoc);
        push(self.label_join_idem);
        push(self.label_join_eq_public_iff);

        push(self.bit0_lt_bit0);
        push(self.bit1_lt_bit0);
        push(self.bit_at_zero);
        push(self.bit_at_bit0_zero);
        push(self.bit_at_bit1_zero);
        push(self.bit_at_bit0_suc);
        push(self.bit_at_bit1_suc);
        push(self.rf_is_mem_def);
        push(self.rf_is_mem_unfold);
        push(self.rf_is_cond_branch_def);
        push(self.rf_is_cond_branch_unfold);
        push(self.rf_is_indirect_cf_def);
        push(self.rf_is_indirect_cf_unfold);
        push(self.rf_is_varlat_def);
        push(self.rf_is_varlat_unfold);
        push(self.rf_is_syscall_def);
        push(self.rf_is_syscall_unfold);
        push(self.rf_is_trap_def);
        push(self.rf_is_trap_unfold);
        push(self.rf_reads_flags_def);
        push(self.rf_reads_flags_unfold);
        push(self.rf_writes_flags_def);
        push(self.rf_writes_flags_unfold);
        push(self.rf_has_leak_role_def);
        push(self.rf_has_leak_role_unfold);

        push_rec(&mut push, &self.isa_row_rec);
        push(self.isa_row_wf_def);
        push(self.isa_row_wf_unfold);

        push_rec(&mut push, &self.leak_event_rec);
        push(self.leak_branch_def);
        push(self.leak_branch_unfold);
        push(self.leak_mem_def);
        push(self.leak_mem_unfold);
        push(self.leak_varlat_def);
        push(self.leak_varlat_unfold);
        push(self.leak_syscall_def);
        push(self.leak_syscall_unfold);
        push(self.leak_trap_def);
        push(self.leak_trap_unfold);
        push(self.leak_branch_inj);
        push(self.leak_mem_inj);
        push(self.leak_varlat_inj);
        push(self.leak_syscall_inj);
        push(self.leak_branch_neq_mem);
        push(self.leak_branch_neq_varlat);
        push(self.leak_mem_neq_varlat);

        push_rec(&mut push, &self.ct_state_rec);
        push_rec(&mut push, &self.ct_env_rec);
        push_rec(&mut push, &self.ct_instr_rec);

        push(self.fn_update_def);
        push(self.fn_update_unfold);
        push(self.fn_update_same);
        push(self.fn_update_diff);
        push(self.alu_sem_def);
        push(self.alu_sem_unfold);
        push(self.flags_sem_def);
        push(self.flags_sem_unfold);
        push(self.low_equiv_def);
        push(self.low_equiv_unfold);
        push(self.ct_env_le_def);
        push(self.ct_env_le_unfold);
        push(self.ct_env_le_refl);
        push(self.low_equiv_weaken);
        push(self.ct_step_leak_nonmem_def);
        push(self.ct_step_leak_nonmem_unfold);
        push(self.ct_step_pc_nonmem_def);
        push(self.ct_step_pc_nonmem_unfold);
        push(self.ct_step_state_def);
        push(self.ct_step_state_unfold);
        push(self.ct_step_leak_def);
        push(self.ct_step_leak_unfold);
        push(self.ct_exec_def);
        push(self.ct_exec_unfold);
        push(self.ct_exec_nil);
        push(self.ct_exec_cons_zero);
        push(self.ct_exec_cons_suc);
        push(self.ct_exec_state_def);
        push(self.ct_exec_state_unfold);
        push(self.leak_trace_def);
        push(self.leak_trace_unfold);
        push(self.constant_time_secrets_def);
        push(self.constant_time_secrets_unfold);
        push(self.ct_with_post_def);
        push(self.ct_with_post_unfold);
        push(self.ct_check_instr_def);
        push(self.ct_check_instr_unfold);
        push(self.ct_taint_step_def);
        push(self.ct_taint_step_unfold);
        push(self.ct_taint_check_def);
        push(self.ct_taint_check_unfold);
        push(self.ct_taint_check_nil);
        push(self.ct_taint_check_cons);
        push(self.ct_taint_final_def);
        push(self.ct_taint_final_unfold);
        push(self.ct_taint_final_nil);
        push(self.ct_taint_final_cons);
        push(self.ct_repeat_def);
        push(self.ct_repeat_unfold);
        push(self.ct_repeat_zero);
        push(self.ct_repeat_suc);
        push(self.ct_call_prog_def);
        push(self.ct_call_prog_unfold);

        push(self.ct_step_sound);
        push(self.ct_with_post_implies_ct);
        push(self.ct_with_post_weaken);
        push(self.ct_taint_check_sound_full);
        push(self.ct_taint_check_implies_constant_time);
        push(self.ct_exec_append_le);
        push(self.ct_exec_append_add);
        push(self.ct_seq_with_post);
        push(self.ct_seq);
        push(self.ct_for_public_bound);
        push(self.ct_call);
        push(self.ct_heap_taint_sound);
        push(self.ct_self_zero_public);

        push(self.std_isa_def);
        push(self.std_isa_unfold);
        push(self.prog_neg_branch_def);
        push(self.env_neg_branch_def);
        push(self.prog_neg_sbox_def);
        push(self.env_neg_sbox_def);
        push(self.prog_neg_div_def);
        push(self.env_neg_div_def);
        push(self.prog_heap_launder_def);
        push(self.env_heap_launder_def);
        push(self.prog_pos_cmov_def);
        push(self.env_pos_cmov_def);
        push(self.prog_pos_arx_qr_def);
        push(self.env_pos_arx_qr_def);

        push(self.neg_ctrl_secret_branch_violates_ct);
        push(self.neg_ctrl_secret_branch_rejected);
        push(self.neg_ctrl_secret_sbox_violates_ct);
        push(self.neg_ctrl_secret_sbox_rejected);
        push(self.neg_ctrl_secret_div_violates_ct);
        push(self.neg_ctrl_secret_div_rejected);
        push(self.ct_heap_laundering_rejected);

        push(self.pos_witness_cmov_taint_ok);
        push(self.pos_witness_cmov_constant_time);
        push(self.pos_witness_arx_qr_taint_ok);
        push(self.pos_witness_arx_qr_constant_time);

        out
    }
}

// ============================================================================
// Type & Term Constructors
// ============================================================================

pub fn ty_bv16(a: &mut HolArena) -> TypeId {
    a.ty_app(TY_BV16, Vec::new())
}
pub fn ty_isa_row(a: &mut HolArena) -> TypeId {
    a.ty_app(TY_ISA_ROW, Vec::new())
}
pub fn ty_label(a: &mut HolArena) -> TypeId {
    a.ty_app(TY_LABEL, Vec::new())
}
pub fn ty_leak_event(a: &mut HolArena) -> TypeId {
    a.ty_app(TY_LEAK_EVENT, Vec::new())
}
pub fn ty_ct_state(a: &mut HolArena) -> TypeId {
    a.ty_app(TY_CT_STATE, Vec::new())
}
pub fn ty_ct_env(a: &mut HolArena) -> TypeId {
    a.ty_app(TY_CT_ENV, Vec::new())
}
pub fn ty_ct_instr(a: &mut HolArena) -> TypeId {
    a.ty_app(TY_CT_INSTR, Vec::new())
}
pub fn ty_isa_table(a: &mut HolArena) -> TypeId {
    let nat = ty_nat(a);
    let row = ty_isa_row(a);
    a.ty_fun(nat, row)
}
pub fn ty_ct_prog(a: &mut HolArena) -> TypeId {
    let instr = ty_ct_instr(a);
    ty_list(a, instr)
}
pub fn ty_leak_trace(a: &mut HolArena) -> TypeId {
    let ev = ty_leak_event(a);
    ty_list(a, ev)
}

pub fn mk_bv16_of_nat(a: &mut HolArena, n: TermId) -> TermId {
    let c = a.mk_const0(C_BV16_OF_NAT);
    a.mk_app(c, n)
}
pub fn mk_bv16_rep(a: &mut HolArena, x: TermId) -> TermId {
    let c = a.mk_const0(C_REP_BV16);
    a.mk_app(c, x)
}
pub fn mk_bv16_zero(a: &mut HolArena) -> TermId {
    a.mk_const0(C_BV16_ZERO)
}
pub fn mk_bv64_zero(a: &mut HolArena) -> TermId {
    a.mk_const0(C_BV64_ZERO)
}
pub fn mk_bv64_add(a: &mut HolArena, x: TermId, y: TermId) -> TermId {
    let c = a.mk_const0(C_BV64_ADD);
    mk_app2(a, c, x, y)
}
pub fn mk_bv64_sub(a: &mut HolArena, x: TermId, y: TermId) -> TermId {
    let c = a.mk_const0(C_BV64_SUB);
    mk_app2(a, c, x, y)
}
pub fn mk_bv64_xor(a: &mut HolArena, x: TermId, y: TermId) -> TermId {
    let c = a.mk_const0(C_BV64_XOR);
    mk_app2(a, c, x, y)
}
pub fn mk_bv64_or(a: &mut HolArena, x: TermId, y: TermId) -> TermId {
    let c = a.mk_const0(C_BV64_OR);
    mk_app2(a, c, x, y)
}
pub fn mk_bv64_shl(a: &mut HolArena, x: TermId, y: TermId) -> TermId {
    let c = a.mk_const0(C_BV64_SHL);
    mk_app2(a, c, x, y)
}
pub fn mk_bv64_shru(a: &mut HolArena, x: TermId, y: TermId) -> TermId {
    let c = a.mk_const0(C_BV64_SHRU);
    mk_app2(a, c, x, y)
}
pub fn mk_bv64_divu(a: &mut HolArena, x: TermId, y: TermId) -> TermId {
    let c = a.mk_const0(C_BV64_DIVU);
    mk_app2(a, c, x, y)
}
pub fn mk_nat_bit_at(a: &mut HolArena, n: TermId, i: TermId) -> TermId {
    let c = a.mk_const0(C_NAT_BIT_AT);
    mk_app2(a, c, n, i)
}

pub fn mk_lbl_public(a: &mut HolArena) -> TermId {
    a.mk_const0(C_LBL_PUBLIC)
}
pub fn mk_lbl_secret(a: &mut HolArena) -> TermId {
    a.mk_const0(C_LBL_SECRET)
}
pub fn mk_label_join(a: &mut HolArena, x: TermId, y: TermId) -> TermId {
    let c = a.mk_const0(C_LABEL_JOIN);
    mk_app2(a, c, x, y)
}
pub fn mk_label_le(a: &mut HolArena, x: TermId, y: TermId) -> TermId {
    let c = a.mk_const0(C_LABEL_LE);
    mk_app2(a, c, x, y)
}

pub fn mk_rf_pred(a: &mut HolArena, pred_id: u32, rf: TermId) -> TermId {
    let c = a.mk_const0(pred_id);
    a.mk_app(c, rf)
}

#[allow(clippy::too_many_arguments)]
pub fn mk_isa_row(
    a: &mut HolArena,
    op_id: TermId,
    enc_prefix: TermId,
    enc_form_or_mask: TermId,
    op_class: TermId,
    role_flags: TermId,
    sem_fn: TermId,
    is_ct: TermId,
) -> TermId {
    let c = a.mk_const0(C_ISA_ROW);
    mk_app_many(
        a,
        c,
        &[
            op_id,
            enc_prefix,
            enc_form_or_mask,
            op_class,
            role_flags,
            sem_fn,
            is_ct,
        ],
    )
}
pub fn mk_isa_op_id(a: &mut HolArena, r: TermId) -> TermId {
    let c = a.mk_const0(C_ISA_OP_ID);
    a.mk_app(c, r)
}
pub fn mk_isa_role_flags(a: &mut HolArena, r: TermId) -> TermId {
    let c = a.mk_const0(C_ISA_ROLE_FLAGS);
    a.mk_app(c, r)
}
pub fn mk_isa_sem_fn(a: &mut HolArena, r: TermId) -> TermId {
    let c = a.mk_const0(C_ISA_SEM_FN);
    a.mk_app(c, r)
}
pub fn mk_isa_is_ct(a: &mut HolArena, r: TermId) -> TermId {
    let c = a.mk_const0(C_ISA_IS_CONSTANT_TIME);
    a.mk_app(c, r)
}

#[allow(clippy::too_many_arguments)]
pub fn mk_leak_event_raw(
    a: &mut HolArena,
    tag: TermId,
    pc: TermId,
    arg1: TermId,
    arg2: TermId,
    op_id: TermId,
    width: TermId,
    is_write: TermId,
) -> TermId {
    let c = a.mk_const0(C_MK_LEAK_EVENT);
    mk_app_many(a, c, &[tag, pc, arg1, arg2, op_id, width, is_write])
}
pub fn mk_leak_branch(a: &mut HolArena, pc: TermId, target: TermId) -> TermId {
    let c = a.mk_const0(C_LEAK_BRANCH);
    mk_app2(a, c, pc, target)
}
pub fn mk_leak_mem(
    a: &mut HolArena,
    pc: TermId,
    addr: TermId,
    width: TermId,
    is_write: TermId,
) -> TermId {
    let c = a.mk_const0(C_LEAK_MEM);
    mk_app_many(a, c, &[pc, addr, width, is_write])
}
pub fn mk_leak_varlat(
    a: &mut HolArena,
    pc: TermId,
    op_id: TermId,
    lhs: TermId,
    rhs: TermId,
) -> TermId {
    let c = a.mk_const0(C_LEAK_VARLAT);
    mk_app_many(a, c, &[pc, op_id, lhs, rhs])
}
pub fn mk_leak_syscall(a: &mut HolArena, pc: TermId, nr: TermId) -> TermId {
    let c = a.mk_const0(C_LEAK_SYSCALL);
    mk_app2(a, c, pc, nr)
}
pub fn mk_leak_trap(a: &mut HolArena, pc: TermId) -> TermId {
    let c = a.mk_const0(C_LEAK_TRAP);
    a.mk_app(c, pc)
}

pub fn mk_ct_state(
    a: &mut HolArena,
    pc: TermId,
    regs: TermId,
    flags: TermId,
    stack: TermId,
    heap: TermId,
) -> TermId {
    let c = a.mk_const0(C_MK_CT_STATE);
    mk_app_many(a, c, &[pc, regs, flags, stack, heap])
}
pub fn mk_st_pc(a: &mut HolArena, s: TermId) -> TermId {
    let c = a.mk_const0(C_ST_PC);
    a.mk_app(c, s)
}
pub fn mk_st_regs(a: &mut HolArena, s: TermId) -> TermId {
    let c = a.mk_const0(C_ST_REGS);
    a.mk_app(c, s)
}
pub fn mk_st_flags(a: &mut HolArena, s: TermId) -> TermId {
    let c = a.mk_const0(C_ST_FLAGS);
    a.mk_app(c, s)
}
pub fn mk_st_stack(a: &mut HolArena, s: TermId) -> TermId {
    let c = a.mk_const0(C_ST_STACK);
    a.mk_app(c, s)
}
pub fn mk_st_heap(a: &mut HolArena, s: TermId) -> TermId {
    let c = a.mk_const0(C_ST_HEAP);
    a.mk_app(c, s)
}

pub fn mk_ct_env(
    a: &mut HolArena,
    regs: TermId,
    flags: TermId,
    stack: TermId,
    heap: TermId,
) -> TermId {
    let c = a.mk_const0(C_MK_CT_ENV);
    mk_app_many(a, c, &[regs, flags, stack, heap])
}
pub fn mk_env_regs(a: &mut HolArena, e: TermId) -> TermId {
    let c = a.mk_const0(C_ENV_REGS);
    a.mk_app(c, e)
}
pub fn mk_env_flags(a: &mut HolArena, e: TermId) -> TermId {
    let c = a.mk_const0(C_ENV_FLAGS);
    a.mk_app(c, e)
}
pub fn mk_env_stack(a: &mut HolArena, e: TermId) -> TermId {
    let c = a.mk_const0(C_ENV_STACK);
    a.mk_app(c, e)
}
pub fn mk_env_heap(a: &mut HolArena, e: TermId) -> TermId {
    let c = a.mk_const0(C_ENV_HEAP);
    a.mk_app(c, e)
}

#[allow(clippy::too_many_arguments)]
pub fn mk_ct_instr(
    a: &mut HolArena,
    op: TermId,
    dst: TermId,
    src1: TermId,
    src2: TermId,
    imm: TermId,
    is_self_zero: TermId,
    is_stack: TermId,
    is_store: TermId,
) -> TermId {
    let c = a.mk_const0(C_MK_CT_INSTR);
    mk_app_many(a, c, &[op, dst, src1, src2, imm, is_self_zero, is_stack, is_store])
}
pub fn mk_in_op(a: &mut HolArena, i: TermId) -> TermId {
    let c = a.mk_const0(C_IN_OP);
    a.mk_app(c, i)
}
pub fn mk_in_dst(a: &mut HolArena, i: TermId) -> TermId {
    let c = a.mk_const0(C_IN_DST);
    a.mk_app(c, i)
}
pub fn mk_in_src1(a: &mut HolArena, i: TermId) -> TermId {
    let c = a.mk_const0(C_IN_SRC1);
    a.mk_app(c, i)
}
pub fn mk_in_src2(a: &mut HolArena, i: TermId) -> TermId {
    let c = a.mk_const0(C_IN_SRC2);
    a.mk_app(c, i)
}
pub fn mk_in_imm(a: &mut HolArena, i: TermId) -> TermId {
    let c = a.mk_const0(C_IN_IMM);
    a.mk_app(c, i)
}
pub fn mk_in_is_self_zero(a: &mut HolArena, i: TermId) -> TermId {
    let c = a.mk_const0(C_IN_IS_SELF_ZERO);
    a.mk_app(c, i)
}
pub fn mk_in_is_stack(a: &mut HolArena, i: TermId) -> TermId {
    let c = a.mk_const0(C_IN_IS_STACK);
    a.mk_app(c, i)
}
pub fn mk_in_is_store(a: &mut HolArena, i: TermId) -> TermId {
    let c = a.mk_const0(C_IN_IS_STORE);
    a.mk_app(c, i)
}

pub fn mk_fn_update(
    a: &mut HolArena,
    k_ty: TypeId,
    v_ty: TypeId,
    f: TermId,
    k: TermId,
    v: TermId,
) -> TermId {
    let c = a.mk_const(C_FN_UPDATE, vec![k_ty, v_ty]);
    mk_app3(a, c, f, k, v)
}
pub fn mk_alu_sem(
    a: &mut HolArena,
    sem_fn: TermId,
    v1: TermId,
    v2: TermId,
    fl: TermId,
    imm: TermId,
) -> TermId {
    let c = a.mk_const0(C_ALU_SEM);
    mk_app_many(a, c, &[sem_fn, v1, v2, fl, imm])
}
pub fn mk_flags_sem(
    a: &mut HolArena,
    sem_fn: TermId,
    v1: TermId,
    v2: TermId,
    imm: TermId,
) -> TermId {
    let c = a.mk_const0(C_FLAGS_SEM);
    mk_app_many(a, c, &[sem_fn, v1, v2, imm])
}
pub fn mk_low_equiv(a: &mut HolArena, env: TermId, s1: TermId, s2: TermId) -> TermId {
    let c = a.mk_const0(C_LOW_EQUIV);
    mk_app3(a, c, env, s1, s2)
}
pub fn mk_ct_env_le(a: &mut HolArena, e1: TermId, e2: TermId) -> TermId {
    let c = a.mk_const0(C_CT_ENV_LE);
    mk_app2(a, c, e1, e2)
}
#[allow(clippy::too_many_arguments)]
pub fn mk_ct_step_leak_nonmem(
    a: &mut HolArena,
    row: TermId,
    instr: TermId,
    pc: TermId,
    v1: TermId,
    v2: TermId,
    fl_used: TermId,
) -> TermId {
    let c = a.mk_const0(C_CT_STEP_LEAK_NONMEM);
    mk_app_many(a, c, &[row, instr, pc, v1, v2, fl_used])
}
#[allow(clippy::too_many_arguments)]
pub fn mk_ct_step_pc_nonmem(
    a: &mut HolArena,
    row: TermId,
    instr: TermId,
    pc: TermId,
    v1: TermId,
    fl_used: TermId,
) -> TermId {
    let c = a.mk_const0(C_CT_STEP_PC_NONMEM);
    mk_app_many(a, c, &[row, instr, pc, v1, fl_used])
}
pub fn mk_ct_step_state(a: &mut HolArena, isa: TermId, instr: TermId, s: TermId) -> TermId {
    let c = a.mk_const0(C_CT_STEP_STATE);
    mk_app3(a, c, isa, instr, s)
}
pub fn mk_ct_step_leak(a: &mut HolArena, isa: TermId, instr: TermId, s: TermId) -> TermId {
    let c = a.mk_const0(C_CT_STEP_LEAK);
    mk_app3(a, c, isa, instr, s)
}
pub fn mk_ct_exec(
    a: &mut HolArena,
    isa: TermId,
    prog: TermId,
    s: TermId,
    fuel: TermId,
) -> TermId {
    let c = a.mk_const0(C_CT_EXEC);
    mk_app_many(a, c, &[isa, prog, s, fuel])
}
pub fn mk_ct_exec_state(
    a: &mut HolArena,
    isa: TermId,
    prog: TermId,
    s: TermId,
    fuel: TermId,
) -> TermId {
    let c = a.mk_const0(C_CT_EXEC_STATE);
    mk_app_many(a, c, &[isa, prog, s, fuel])
}
pub fn mk_leak_trace(
    a: &mut HolArena,
    isa: TermId,
    prog: TermId,
    s: TermId,
    fuel: TermId,
) -> TermId {
    let c = a.mk_const0(C_LEAK_TRACE);
    mk_app_many(a, c, &[isa, prog, s, fuel])
}
pub fn mk_constant_time_secrets(
    a: &mut HolArena,
    isa: TermId,
    prog: TermId,
    env: TermId,
) -> TermId {
    let c = a.mk_const0(C_CONSTANT_TIME_SECRETS);
    mk_app3(a, c, isa, prog, env)
}
pub fn mk_ct_with_post(
    a: &mut HolArena,
    isa: TermId,
    prog: TermId,
    env_in: TermId,
    env_out: TermId,
) -> TermId {
    let c = a.mk_const0(C_CT_WITH_POST);
    mk_app_many(a, c, &[isa, prog, env_in, env_out])
}
pub fn mk_ct_check_instr(a: &mut HolArena, isa: TermId, env: TermId, instr: TermId) -> TermId {
    let c = a.mk_const0(C_CT_CHECK_INSTR);
    mk_app3(a, c, isa, env, instr)
}
pub fn mk_ct_taint_step(a: &mut HolArena, isa: TermId, env: TermId, instr: TermId) -> TermId {
    let c = a.mk_const0(C_CT_TAINT_STEP);
    mk_app3(a, c, isa, env, instr)
}
pub fn mk_ct_taint_check(a: &mut HolArena, isa: TermId, prog: TermId, env: TermId) -> TermId {
    let c = a.mk_const0(C_CT_TAINT_CHECK);
    mk_app3(a, c, isa, prog, env)
}
pub fn mk_ct_taint_final(a: &mut HolArena, isa: TermId, prog: TermId, env: TermId) -> TermId {
    let c = a.mk_const0(C_CT_TAINT_FINAL);
    mk_app3(a, c, isa, prog, env)
}
pub fn mk_ct_repeat(a: &mut HolArena, body: TermId, n: TermId) -> TermId {
    let c = a.mk_const0(C_CT_REPEAT);
    mk_app2(a, c, body, n)
}
pub fn mk_ct_call_prog(
    a: &mut HolArena,
    prologue: TermId,
    callee: TermId,
    epilogue: TermId,
) -> TermId {
    let c = a.mk_const0(C_CT_CALL_PROG);
    mk_app3(a, c, prologue, callee, epilogue)
}

fn isa_row_field_tys(a: &mut HolArena) -> Vec<TypeId> {
    vec![
        ty_bv16(a),
        ty_bv32(a),
        ty_bv32(a),
        ty_bv8(a),
        ty_bv8(a),
        ty_bv16(a),
        a.ty_bool(),
    ]
}

fn leak_event_field_tys(a: &mut HolArena) -> Vec<TypeId> {
    vec![
        ty_nat(a),
        ty_bv64(a),
        ty_bv64(a),
        ty_bv64(a),
        ty_bv16(a),
        ty_bv8(a),
        a.ty_bool(),
    ]
}

fn ct_state_field_tys(a: &mut HolArena) -> Vec<TypeId> {
    let nat = ty_nat(a);
    let b = a.ty_bool();
    let b64 = ty_bv64(a);
    let reg_ty = a.ty_fun(nat, b64);
    let stack_ty = a.ty_fun(nat, b64);
    let heap_ty = a.ty_fun(b64, b64);
    vec![nat, reg_ty, b, stack_ty, heap_ty]
}

fn ct_env_field_tys(a: &mut HolArena) -> Vec<TypeId> {
    let nat = ty_nat(a);
    let lbl = ty_label(a);
    let reg_l = a.ty_fun(nat, lbl);
    let stack_l = a.ty_fun(nat, lbl);
    vec![reg_l, lbl, stack_l, lbl]
}

fn ct_instr_field_tys(a: &mut HolArena) -> Vec<TypeId> {
    let nat = ty_nat(a);
    let b = a.ty_bool();
    vec![nat, nat, nat, nat, nat, b, b, b]
}

fn register_rec_sigs(
    a: &mut TheoryArena,
    ty_id: u32,
    abs_id: u32,
    rep_id: u32,
    mk_id: u32,
    proj_ids: &[u32],
    fields: &[TypeId],
) {
    a.type_arities.entry(ty_id).or_insert(0);
    if let Ok(rep_ty) = crate::proof_combinators::ty_tuple(a, fields) {
        let rec_ty = a.ty_app(ty_id, Vec::new());
        let abs_ty = a.ty_fun(rep_ty, rec_ty);
        let rep_fn_ty = a.ty_fun(rec_ty, rep_ty);
        let mk_ty = ty_fun_many(a, fields, rec_ty);
        a.consts
            .entry(abs_id)
            .or_insert(ConstSig { ty_arity: 0, ty: abs_ty });
        a.consts
            .entry(rep_id)
            .or_insert(ConstSig { ty_arity: 0, ty: rep_fn_ty });
        a.consts
            .entry(mk_id)
            .or_insert(ConstSig { ty_arity: 0, ty: mk_ty });
        for (&pid, &fty) in proj_ids.iter().zip(fields.iter()) {
            let pty = a.ty_fun(rec_ty, fty);
            a.consts
                .entry(pid)
                .or_insert(ConstSig { ty_arity: 0, ty: pty });
        }
    }
}

pub fn register_constant_time_sigs(a: &mut TheoryArena) {
    register_bv_sigs(a);
    let b = a.ty_bool();
    let nat = ty_nat(a);
    let b8 = ty_bv8(a);
    let b64 = ty_bv64(a);

    // Bv16
    a.type_arities.entry(TY_BV16).or_insert(0);
    let b16 = ty_bv16(a);
    let is_b16_ty = a.ty_fun(nat, b);
    let abs_b16_ty = a.ty_fun(nat, b16);
    let rep_b16_ty = a.ty_fun(b16, nat);
    a.consts
        .entry(C_BV16_MOD)
        .or_insert(ConstSig { ty_arity: 0, ty: nat });
    a.consts
        .entry(C_IS_BV16_REP)
        .or_insert(ConstSig { ty_arity: 0, ty: is_b16_ty });
    a.consts
        .entry(C_ABS_BV16)
        .or_insert(ConstSig { ty_arity: 0, ty: abs_b16_ty });
    a.consts
        .entry(C_REP_BV16)
        .or_insert(ConstSig { ty_arity: 0, ty: rep_b16_ty });
    a.consts
        .entry(C_BV16_OF_NAT)
        .or_insert(ConstSig { ty_arity: 0, ty: abs_b16_ty });
    a.consts
        .entry(C_BV16_ZERO)
        .or_insert(ConstSig { ty_arity: 0, ty: b16 });

    // Label
    a.type_arities.entry(TY_LABEL).or_insert(0);
    let lbl = ty_label(a);
    let is_lbl_ty = a.ty_fun(nat, b);
    let abs_lbl_ty = a.ty_fun(nat, lbl);
    let rep_lbl_ty = a.ty_fun(lbl, nat);
    let join_ty = ty_fun_many(a, &[lbl, lbl], lbl);
    let lbl_le_ty = ty_fun_many(a, &[lbl, lbl], b);
    a.consts
        .entry(C_IS_LABEL_REP)
        .or_insert(ConstSig { ty_arity: 0, ty: is_lbl_ty });
    a.consts
        .entry(C_ABS_LABEL)
        .or_insert(ConstSig { ty_arity: 0, ty: abs_lbl_ty });
    a.consts
        .entry(C_REP_LABEL)
        .or_insert(ConstSig { ty_arity: 0, ty: rep_lbl_ty });
    a.consts
        .entry(C_LBL_PUBLIC)
        .or_insert(ConstSig { ty_arity: 0, ty: lbl });
    a.consts
        .entry(C_LBL_SECRET)
        .or_insert(ConstSig { ty_arity: 0, ty: lbl });
    a.consts
        .entry(C_LABEL_JOIN)
        .or_insert(ConstSig { ty_arity: 0, ty: join_ty });
    a.consts
        .entry(C_LABEL_LE)
        .or_insert(ConstSig { ty_arity: 0, ty: lbl_le_ty });

    // role_flags predicates
    let rf_ty = a.ty_fun(b8, b);
    for cid in [
        C_RF_IS_MEM,
        C_RF_IS_COND_BRANCH,
        C_RF_IS_INDIRECT_CF,
        C_RF_IS_VARLAT,
        C_RF_IS_SYSCALL,
        C_RF_IS_TRAP,
        C_RF_READS_FLAGS,
        C_RF_WRITES_FLAGS,
        C_RF_HAS_LEAK_ROLE,
    ] {
        a.consts
            .entry(cid)
            .or_insert(ConstSig { ty_arity: 0, ty: rf_ty });
    }

    // IsaRow
    let isa_fields = isa_row_field_tys(a);
    register_rec_sigs(
        a,
        TY_ISA_ROW,
        C_ABS_ISA_ROW,
        C_REP_ISA_ROW,
        C_ISA_ROW,
        &[
            C_ISA_OP_ID,
            C_ISA_ENC_PREFIX,
            C_ISA_ENC_FORM_OR_MASK,
            C_ISA_OP_CLASS,
            C_ISA_ROLE_FLAGS,
            C_ISA_SEM_FN,
            C_ISA_IS_CONSTANT_TIME,
        ],
        &isa_fields,
    );
    let isa_row = ty_isa_row(a);
    let wf_ty = a.ty_fun(isa_row, b);
    a.consts
        .entry(C_ISA_ROW_WF)
        .or_insert(ConstSig { ty_arity: 0, ty: wf_ty });

    // LeakEvent
    let leak_fields = leak_event_field_tys(a);
    register_rec_sigs(
        a,
        TY_LEAK_EVENT,
        C_ABS_LEAK_EVENT,
        C_REP_LEAK_EVENT,
        C_MK_LEAK_EVENT,
        &[
            C_LEAK_TAG,
            C_LEAK_PC,
            C_LEAK_ARG1,
            C_LEAK_ARG2,
            C_LEAK_OP_ID,
            C_LEAK_WIDTH,
            C_LEAK_IS_WRITE,
        ],
        &leak_fields,
    );
    let ev = ty_leak_event(a);
    let t_br = ty_fun_many(a, &[b64, b64], ev);
    let t_mem = ty_fun_many(a, &[b64, b64, b8, b], ev);
    let t_vl = ty_fun_many(a, &[b64, b16, b64, b64], ev);
    let t_sys = ty_fun_many(a, &[b64, b64], ev);
    let t_tr = a.ty_fun(b64, ev);
    a.consts
        .entry(C_LEAK_BRANCH)
        .or_insert(ConstSig { ty_arity: 0, ty: t_br });
    a.consts
        .entry(C_LEAK_MEM)
        .or_insert(ConstSig { ty_arity: 0, ty: t_mem });
    a.consts
        .entry(C_LEAK_VARLAT)
        .or_insert(ConstSig { ty_arity: 0, ty: t_vl });
    a.consts
        .entry(C_LEAK_SYSCALL)
        .or_insert(ConstSig { ty_arity: 0, ty: t_sys });
    a.consts
        .entry(C_LEAK_TRAP)
        .or_insert(ConstSig { ty_arity: 0, ty: t_tr });

    // CtState, CtEnv, CtInstr
    let st_fields = ct_state_field_tys(a);
    register_rec_sigs(
        a,
        TY_CT_STATE,
        C_ABS_CT_STATE,
        C_REP_CT_STATE,
        C_MK_CT_STATE,
        &[C_ST_PC, C_ST_REGS, C_ST_FLAGS, C_ST_STACK, C_ST_HEAP],
        &st_fields,
    );
    let env_fields = ct_env_field_tys(a);
    register_rec_sigs(
        a,
        TY_CT_ENV,
        C_ABS_CT_ENV,
        C_REP_CT_ENV,
        C_MK_CT_ENV,
        &[C_ENV_REGS, C_ENV_FLAGS, C_ENV_STACK, C_ENV_HEAP],
        &env_fields,
    );
    let in_fields = ct_instr_field_tys(a);
    register_rec_sigs(
        a,
        TY_CT_INSTR,
        C_ABS_CT_INSTR,
        C_REP_CT_INSTR,
        C_MK_CT_INSTR,
        &[
            C_IN_OP,
            C_IN_DST,
            C_IN_SRC1,
            C_IN_SRC2,
            C_IN_IMM,
            C_IN_IS_SELF_ZERO,
            C_IN_IS_STACK,
            C_IN_IS_STORE,
        ],
        &in_fields,
    );

    // Core functions
    let tv0 = a.ty_var(0);
    let tv1 = a.ty_var(1);
    let f01 = a.ty_fun(tv0, tv1);
    let upd_ty = ty_fun_many(a, &[f01, tv0, tv1, tv0], tv1);
    a.consts
        .entry(C_FN_UPDATE)
        .or_insert(ConstSig { ty_arity: 2, ty: upd_ty });

    let alu_ty = ty_fun_many(a, &[b16, b64, b64, b, nat], b64);
    let fls_ty = ty_fun_many(a, &[b16, b64, b64, nat], b);
    a.consts
        .entry(C_ALU_SEM)
        .or_insert(ConstSig { ty_arity: 0, ty: alu_ty });
    a.consts
        .entry(C_FLAGS_SEM)
        .or_insert(ConstSig { ty_arity: 0, ty: fls_ty });

    let st = ty_ct_state(a);
    let env = ty_ct_env(a);
    let instr = ty_ct_instr(a);
    let isa = ty_isa_table(a);
    let prog = ty_ct_prog(a);
    let tr = ty_leak_trace(a);
    let opt_ev = ty_option(a, ev);
    let st_tr = ty_pair(a, st, tr);

    let leq_ty = ty_fun_many(a, &[env, st, st], b);
    let ele_ty = ty_fun_many(a, &[env, env], b);
    let lnm_ty = ty_fun_many(a, &[isa_row, instr, nat, b64, b64, b], opt_ev);
    let pnm_ty = ty_fun_many(a, &[isa_row, instr, nat, b64, b], nat);
    let ss_ty = ty_fun_many(a, &[isa, instr, st], st);
    let sl_ty = ty_fun_many(a, &[isa, instr, st], opt_ev);
    let ex_ty = ty_fun_many(a, &[isa, prog, st, nat], st_tr);
    let exs_ty = ty_fun_many(a, &[isa, prog, st, nat], st);
    let lt_ty = ty_fun_many(a, &[isa, prog, st, nat], tr);
    let cts_ty = ty_fun_many(a, &[isa, prog, env], b);
    let cwp_ty = ty_fun_many(a, &[isa, prog, env, env], b);
    let ci_ty = ty_fun_many(a, &[isa, env, instr], b);
    let ts_ty = ty_fun_many(a, &[isa, env, instr], env);
    let tc_ty = ty_fun_many(a, &[isa, prog, env], b);
    let tf_ty = ty_fun_many(a, &[isa, prog, env], env);
    let rep_ty = ty_fun_many(a, &[prog, nat], prog);
    let call_ty = ty_fun_many(a, &[prog, prog, prog], prog);

    for (cid, ty) in [
        (C_LOW_EQUIV, leq_ty),
        (C_CT_ENV_LE, ele_ty),
        (C_CT_STEP_LEAK_NONMEM, lnm_ty),
        (C_CT_STEP_PC_NONMEM, pnm_ty),
        (C_CT_STEP_STATE, ss_ty),
        (C_CT_STEP_LEAK, sl_ty),
        (C_CT_EXEC, ex_ty),
        (C_CT_EXEC_STATE, exs_ty),
        (C_LEAK_TRACE, lt_ty),
        (C_CONSTANT_TIME_SECRETS, cts_ty),
        (C_CT_WITH_POST, cwp_ty),
        (C_CT_CHECK_INSTR, ci_ty),
        (C_CT_TAINT_STEP, ts_ty),
        (C_CT_TAINT_CHECK, tc_ty),
        (C_CT_TAINT_FINAL, tf_ty),
        (C_CT_REPEAT, rep_ty),
        (C_CT_CALL_PROG, call_ty),
        (C_STD_ISA, isa),
        (C_PROG_NEG_BRANCH, prog),
        (C_ENV_NEG_BRANCH, env),
        (C_PROG_NEG_SBOX, prog),
        (C_ENV_NEG_SBOX, env),
        (C_PROG_NEG_DIV, prog),
        (C_ENV_NEG_DIV, env),
        (C_PROG_HEAP_LAUNDER, prog),
        (C_ENV_HEAP_LAUNDER, env),
        (C_PROG_POS_CMOV, prog),
        (C_ENV_POS_CMOV, env),
        (C_PROG_POS_ARX_QR, prog),
        (C_ENV_POS_ARX_QR, env),
    ] {
        a.consts.entry(cid).or_insert(ConstSig { ty_arity: 0, ty });
    }
}

// ============================================================================
// Reusable Small Proof Helpers
// ============================================================================

fn mk_unary(a: &mut HolArena, n: u32) -> TermId {
    let mut cur = mk_nat_zero(a);
    for _ in 0..n {
        cur = mk_nat_suc(a, cur);
    }
    cur
}

fn ref_pow2_pos(cp: &mut CombProof<'_>, bv: &BvTheoryHashes, k: TermId) -> Step {
    let nat = ty_nat(cp.arena_mut());
    let v0 = cp.arena_mut().mk_fvar(0, nat);
    let nz = mk_nat_zero(cp.arena_mut());
    let p0 = mk_nat_pow2(cp.arena_mut(), v0);
    let schema = mk_nat_lt(cp.arena_mut(), nz, p0);
    let r = cp.ref_thm(bv.pow2_pos, schema);
    cp.inst_term(r, vec![(0, nat, k)])
}

fn ref_pow2_zero(cp: &mut CombProof<'_>, bv: &BvTheoryHashes) -> Step {
    let nat = ty_nat(cp.arena_mut());
    let nz = mk_nat_zero(cp.arena_mut());
    let one = mk_nat_suc(cp.arena_mut(), nz);
    let lhs = mk_nat_pow2(cp.arena_mut(), nz);
    let schema = cp.arena_mut().mk_eq_typed(nat, lhs, one);
    cp.ref_thm(bv.pow2_zero, schema)
}

fn ref_pow2_suc(cp: &mut CombProof<'_>, bv: &BvTheoryHashes, k: TermId) -> Step {
    let nat = ty_nat(cp.arena_mut());
    let v0 = cp.arena_mut().mk_fvar(0, nat);
    let sk = mk_nat_suc(cp.arena_mut(), v0);
    let lhs = mk_nat_pow2(cp.arena_mut(), sk);
    let pk = mk_nat_pow2(cp.arena_mut(), v0);
    let rhs = crate::godel_switch::mk_nat_bit0(cp.arena_mut(), pk);
    let schema = cp.arena_mut().mk_eq_typed(nat, lhs, rhs);
    let r = cp.ref_thm(bv.pow2_suc, schema);
    cp.inst_term(r, vec![(0, nat, k)])
}

fn ref_bit_at_unfold(cp: &mut CombProof<'_>, bv: &BvTheoryHashes, n: TermId, i: TermId) -> Step {
    let b = cp.arena().ty_bool();
    let nat = ty_nat(cp.arena_mut());
    let v0 = cp.arena_mut().mk_fvar(0, nat);
    let v1 = cp.arena_mut().mk_fvar(1, nat);
    let nz = mk_nat_zero(cp.arena_mut());
    let one = mk_nat_suc(cp.arena_mut(), nz);
    let two = mk_nat_suc(cp.arena_mut(), one);
    let lhs = mk_nat_bit_at(cp.arena_mut(), v0, v1);
    let p2i = mk_nat_pow2(cp.arena_mut(), v1);
    let sh = mk_nat_div(cp.arena_mut(), v0, p2i);
    let md = mk_nat_mod(cp.arena_mut(), sh, two);
    let rhs = cp.arena_mut().mk_eq_typed(nat, md, one);
    let schema = cp.arena_mut().mk_eq_typed(b, lhs, rhs);
    let r = cp.ref_thm(bv.bit_at_unfold, schema);
    cp.inst_term(r, vec![(0, nat, n), (1, nat, i)])
}

fn ref_opt_case_none(
    cp: &mut CombProof<'_>,
    na: &NatArithHashes,
    elem_ty: TypeId,
    res_ty: TypeId,
    n_tm: TermId,
    s_tm: TermId,
) -> Result<Step, CombError> {
    let tv0 = cp.arena_mut().ty_var(0);
    let tv1 = cp.arena_mut().ty_var(1);
    let s_ty0 = cp.arena_mut().ty_fun(tv0, tv1);
    let vn = cp.arena_mut().mk_fvar(0, tv1);
    let vs = cp.arena_mut().mk_fvar(1, s_ty0);
    let none0 = mk_none(cp.arena_mut(), tv0);
    let lhs = mk_opt_case(cp.arena_mut(), tv0, tv1, none0, vn, vs);
    let schema = cp.arena_mut().mk_eq_typed(tv1, lhs, vn);
    let r = cp.ref_thm(na.opt_case_none, schema);
    let it = cp.inst_type(r, vec![(0, elem_ty), (1, res_ty)])?;
    let s_ty = cp.arena_mut().ty_fun(elem_ty, res_ty);
    Ok(cp.inst_term(it, vec![(0, res_ty, n_tm), (1, s_ty, s_tm)]))
}

fn ref_opt_case_some(
    cp: &mut CombProof<'_>,
    na: &NatArithHashes,
    elem_ty: TypeId,
    res_ty: TypeId,
    x_tm: TermId,
    n_tm: TermId,
    s_tm: TermId,
) -> Result<Step, CombError> {
    let tv0 = cp.arena_mut().ty_var(0);
    let tv1 = cp.arena_mut().ty_var(1);
    let s_ty0 = cp.arena_mut().ty_fun(tv0, tv1);
    let vx = cp.arena_mut().mk_fvar(0, tv0);
    let vn = cp.arena_mut().mk_fvar(1, tv1);
    let vs = cp.arena_mut().mk_fvar(2, s_ty0);
    let some0 = mk_some(cp.arena_mut(), tv0, vx);
    let lhs = mk_opt_case(cp.arena_mut(), tv0, tv1, some0, vn, vs);
    let rhs = cp.arena_mut().mk_app(vs, vx);
    let schema = cp.arena_mut().mk_eq_typed(tv1, lhs, rhs);
    let r = cp.ref_thm(na.opt_case_some, schema);
    let it = cp.inst_type(r, vec![(0, elem_ty), (1, res_ty)])?;
    let s_ty = cp.arena_mut().ty_fun(elem_ty, res_ty);
    Ok(cp.inst_term(
        it,
        vec![(0, elem_ty, x_tm), (1, res_ty, n_tm), (2, s_ty, s_tm)],
    ))
}

fn ref_list_fold_nil(
    cp: &mut CombProof<'_>,
    nl: &NatListHashes,
    elem_ty: TypeId,
    acc_ty: TypeId,
    base: TermId,
    step: TermId,
) -> Result<Step, CombError> {
    let tv0 = cp.arena_mut().ty_var(0);
    let tv1 = cp.arena_mut().ty_var(1);
    let vb = cp.arena_mut().mk_fvar(0, tv1);
    let fty0 = ty_fun_many(cp.arena_mut(), &[tv0, tv1], tv1);
    let vf = cp.arena_mut().mk_fvar(1, fty0);
    let nil0 = mk_nil(cp.arena_mut(), tv0);
    let lhs = mk_list_fold(cp.arena_mut(), tv0, tv1, vb, vf, nil0);
    let schema = cp.arena_mut().mk_eq_typed(tv1, lhs, vb);
    let r = cp.ref_thm(nl.list_fold_nil, schema);
    let it = cp.inst_type(r, vec![(0, elem_ty), (1, acc_ty)])?;
    let fty = ty_fun_many(cp.arena_mut(), &[elem_ty, acc_ty], acc_ty);
    Ok(cp.inst_term(it, vec![(0, acc_ty, base), (1, fty, step)]))
}

#[allow(clippy::too_many_arguments)]
fn ref_list_fold_cons(
    cp: &mut CombProof<'_>,
    nl: &NatListHashes,
    elem_ty: TypeId,
    acc_ty: TypeId,
    base: TermId,
    step: TermId,
    e: TermId,
    t: TermId,
) -> Result<Step, CombError> {
    let tv0 = cp.arena_mut().ty_var(0);
    let tv1 = cp.arena_mut().ty_var(1);
    let l0 = ty_list(cp.arena_mut(), tv0);
    let vb = cp.arena_mut().mk_fvar(0, tv1);
    let fty0 = ty_fun_many(cp.arena_mut(), &[tv0, tv1], tv1);
    let vf = cp.arena_mut().mk_fvar(1, fty0);
    let ve = cp.arena_mut().mk_fvar(2, tv0);
    let vt = cp.arena_mut().mk_fvar(3, l0);
    let cons_et = mk_cons(cp.arena_mut(), tv0, ve, vt);
    let lhs = mk_list_fold(cp.arena_mut(), tv0, tv1, vb, vf, cons_et);
    let rec = mk_list_fold(cp.arena_mut(), tv0, tv1, vb, vf, vt);
    let rhs = mk_app2(cp.arena_mut(), vf, ve, rec);
    let schema = cp.arena_mut().mk_eq_typed(tv1, lhs, rhs);
    let r = cp.ref_thm(nl.list_fold_cons, schema);
    let it = cp.inst_type(r, vec![(0, elem_ty), (1, acc_ty)])?;
    let fty = ty_fun_many(cp.arena_mut(), &[elem_ty, acc_ty], acc_ty);
    let lc = ty_list(cp.arena_mut(), elem_ty);
    Ok(cp.inst_term(
        it,
        vec![
            (0, acc_ty, base),
            (1, fty, step),
            (2, elem_ty, e),
            (3, lc, t),
        ],
    ))
}

fn ref_append_nil(
    cp: &mut CombProof<'_>,
    nl: &NatListHashes,
    elem_ty: TypeId,
    ys: TermId,
) -> Result<Step, CombError> {
    let tv0 = cp.arena_mut().ty_var(0);
    let l0 = ty_list(cp.arena_mut(), tv0);
    let vys = cp.arena_mut().mk_fvar(0, l0);
    let nil0 = mk_nil(cp.arena_mut(), tv0);
    let lhs = mk_append(cp.arena_mut(), tv0, nil0, vys);
    let schema = cp.arena_mut().mk_eq_typed(l0, lhs, vys);
    let r = cp.ref_thm(nl.append_nil, schema);
    let it = cp.inst_type(r, vec![(0, elem_ty)])?;
    let lc = ty_list(cp.arena_mut(), elem_ty);
    Ok(cp.inst_term(it, vec![(0, lc, ys)]))
}

fn ref_append_cons(
    cp: &mut CombProof<'_>,
    nl: &NatListHashes,
    elem_ty: TypeId,
    e: TermId,
    xs: TermId,
    ys: TermId,
) -> Result<Step, CombError> {
    let tv0 = cp.arena_mut().ty_var(0);
    let l0 = ty_list(cp.arena_mut(), tv0);
    let ve = cp.arena_mut().mk_fvar(0, tv0);
    let vxs = cp.arena_mut().mk_fvar(1, l0);
    let vys = cp.arena_mut().mk_fvar(2, l0);
    let c_ex = mk_cons(cp.arena_mut(), tv0, ve, vxs);
    let lhs = mk_append(cp.arena_mut(), tv0, c_ex, vys);
    let app_xy = mk_append(cp.arena_mut(), tv0, vxs, vys);
    let rhs = mk_cons(cp.arena_mut(), tv0, ve, app_xy);
    let schema = cp.arena_mut().mk_eq_typed(l0, lhs, rhs);
    let r = cp.ref_thm(nl.append_cons, schema);
    let it = cp.inst_type(r, vec![(0, elem_ty)])?;
    let lc = ty_list(cp.arena_mut(), elem_ty);
    Ok(cp.inst_term(it, vec![(0, elem_ty, e), (1, lc, xs), (2, lc, ys)]))
}

fn ref_list_len_nil(
    cp: &mut CombProof<'_>,
    na: &NatArithHashes,
    elem_ty: TypeId,
) -> Result<Step, CombError> {
    let nat = ty_nat(cp.arena_mut());
    let tv0 = cp.arena_mut().ty_var(0);
    let nil0 = mk_nil(cp.arena_mut(), tv0);
    let lhs = mk_list_len(cp.arena_mut(), tv0, nil0);
    let nz = mk_nat_zero(cp.arena_mut());
    let schema = cp.arena_mut().mk_eq_typed(nat, lhs, nz);
    let r = cp.ref_thm(na.list_len_nil, schema);
    cp.inst_type(r, vec![(0, elem_ty)])
}

fn ref_list_len_cons(
    cp: &mut CombProof<'_>,
    na: &NatArithHashes,
    elem_ty: TypeId,
    e: TermId,
    t: TermId,
) -> Result<Step, CombError> {
    let nat = ty_nat(cp.arena_mut());
    let tv0 = cp.arena_mut().ty_var(0);
    let l0 = ty_list(cp.arena_mut(), tv0);
    let ve = cp.arena_mut().mk_fvar(0, tv0);
    let vt = cp.arena_mut().mk_fvar(1, l0);
    let c_et = mk_cons(cp.arena_mut(), tv0, ve, vt);
    let lhs = mk_list_len(cp.arena_mut(), tv0, c_et);
    let lt = mk_list_len(cp.arena_mut(), tv0, vt);
    let rhs = mk_nat_suc(cp.arena_mut(), lt);
    let schema = cp.arena_mut().mk_eq_typed(nat, lhs, rhs);
    let r = cp.ref_thm(na.list_len_cons, schema);
    let it = cp.inst_type(r, vec![(0, elem_ty)])?;
    let lc = ty_list(cp.arena_mut(), elem_ty);
    Ok(cp.inst_term(it, vec![(0, elem_ty, e), (1, lc, t)]))
}

fn ref_list_cons_inj(
    cp: &mut CombProof<'_>,
    nl: &NatListHashes,
    elem_ty: TypeId,
    eq_step: Step,
) -> Result<Step, CombError> {
    let l = &nl.logic;
    let (_, lhs, rhs) = cp.arena().dest_eq(eq_step.concl)?;
    let (f1, t1) = dest_app(cp.arena(), lhs)?;
    let (_, e1) = dest_app(cp.arena(), f1)?;
    let (f2, t2) = dest_app(cp.arena(), rhs)?;
    let (_, e2) = dest_app(cp.arena(), f2)?;

    let tv0 = cp.arena_mut().ty_var(0);
    let l0 = ty_list(cp.arena_mut(), tv0);
    let ve1 = cp.arena_mut().mk_fvar(0, tv0);
    let vt1 = cp.arena_mut().mk_fvar(1, l0);
    let ve2 = cp.arena_mut().mk_fvar(2, tv0);
    let vt2 = cp.arena_mut().mk_fvar(3, l0);
    let c1 = mk_cons(cp.arena_mut(), tv0, ve1, vt1);
    let c2 = mk_cons(cp.arena_mut(), tv0, ve2, vt2);
    let hyp = cp.arena_mut().mk_eq_typed(l0, c1, c2);
    let ee = cp.arena_mut().mk_eq_typed(tv0, ve1, ve2);
    let tt = cp.arena_mut().mk_eq_typed(l0, vt1, vt2);
    let both = mk_c_and(cp.arena_mut(), ee, tt);
    let schema = mk_c_imp(cp.arena_mut(), hyp, both);
    let r = cp.ref_thm(nl.list_cons_inj, schema);
    let it = cp.inst_type(r, vec![(0, elem_ty)])?;
    let lc = ty_list(cp.arena_mut(), elem_ty);
    let inst = cp.inst_term(
        it,
        vec![(0, elem_ty, e1), (1, lc, t1), (2, elem_ty, e2), (3, lc, t2)],
    );
    cp.mp(l, inst, eq_step)
}

fn ref_rec_proj_mk(
    cp: &mut CombProof<'_>,
    rec: &RecordDefTypeHashes,
    mk_id: u32,
    proj_id: u32,
    field_tys: &[TypeId],
    field_idx: usize,
    args: &[TermId],
) -> Result<Step, CombError> {
    let vars: Vec<TermId> = field_tys
        .iter()
        .enumerate()
        .map(|(i, &ty)| cp.arena_mut().mk_fvar(i as u32, ty))
        .collect();
    let mk_c = cp.arena_mut().mk_const0(mk_id);
    let mk_v = mk_app_many(cp.arena_mut(), mk_c, &vars);
    let pr_c = cp.arena_mut().mk_const0(proj_id);
    let lhs = cp.arena_mut().mk_app(pr_c, mk_v);
    let schema = cp
        .arena_mut()
        .mk_eq_typed(field_tys[field_idx], lhs, vars[field_idx]);
    let r = cp.ref_thm(rec.proj_mk[field_idx], schema);
    let subst: Vec<(u32, TypeId, TermId)> = field_tys
        .iter()
        .zip(args.iter())
        .enumerate()
        .map(|(i, (&ty, &arg))| (i as u32, ty, arg))
        .collect();
    Ok(cp.inst_term(r, subst))
}

fn prove_add_shuffle4(
    cp: &mut CombProof<'_>,
    na: &NatArithHashes,
    a: TermId,
    b: TermId,
    c: TermId,
    d: TermId,
) -> Result<Step, CombError> {
    // ⊢ (a + b) + (c + d) = (a + c) + (b + d)
    let add_c = cp.arena_mut().mk_const0(C_NAT_ADD);
    let ab = mk_nat_add(cp.arena_mut(), a, b);
    let cd = mk_nat_add(cp.arena_mut(), c, d);
    let bc = mk_nat_add(cp.arena_mut(), b, c);
    let cb = mk_nat_add(cp.arena_mut(), c, b);
    let s1 = cp.nat_add_assoc(na, a, b, cd); // (a+b)+(c+d) = a+(b+(c+d))
    let s2_inner = cp.nat_add_assoc(na, b, c, d); // (b+c)+d = b+(c+d)
    let s2_sym = cp.sym(s2_inner)?;
    let ra = cp.refl(a)?;
    let s2 = cp.app2_eq(add_c, ra, s2_sym)?; // a+(b+(c+d)) = a+((b+c)+d)
    let s_bc = cp.nat_add_comm(na, b, c); // b+c = c+b
    let rd = cp.refl(d)?;
    let s3_in = cp.app2_eq(add_c, s_bc, rd)?;
    let s3 = cp.app2_eq(add_c, ra, s3_in)?; // a+((b+c)+d) = a+((c+b)+d)
    let s4_in = cp.nat_add_assoc(na, c, b, d); // (c+b)+d = c+(b+d)
    let s4 = cp.app2_eq(add_c, ra, s4_in)?; // a+((c+b)+d) = a+(c+(b+d))
    let bd = mk_nat_add(cp.arena_mut(), b, d);
    let s5 = cp.nat_add_assoc(na, a, c, bd); // (a+c)+(b+d) = a+(c+(b+d))
    let s5_sym = cp.sym(s5)?;
    let _ = (ab, bc, cb);
    cp.trans_chain(&[s1, s2, s3, s4, s5_sym])
}

/// Derive `⊢ (a = T) = a` (or from `⊢ p`, derive `⊢ p = T`, and from `⊢ ¬p`, derive `⊢ p = F`).
fn prove_bool_eq_from_iff(
    cp: &mut CombProof<'_>,
    l: &LogicHashes,
    p: TermId,
    q: TermId,
    th_pq: Step,
    th_qp: Step,
) -> Result<Step, CombError> {
    let hp = cp.assume(p);
    let q_from_p = cp.mp(l, th_pq, hp)?;
    let hq = cp.assume(q);
    let p_from_q = cp.mp(l, th_qp, hq)?;
    Ok(cp.deduct(p_from_q, q_from_p))
}

fn prove_or_t_l(cp: &mut CombProof<'_>, l: &LogicHashes, p: TermId) -> Result<Step, CombError> {
    let t = cp.truth(l);
    let ot = cp.or_intro_l(l, t, p)?;
    Ok(cp.eq_to_true(l, ot))
}

fn prove_or_f_l(cp: &mut CombProof<'_>, l: &LogicHashes, p: TermId) -> Result<Step, CombError> {
    let cf = mk_c_false(cp.arena_mut());
    let fp = mk_c_or(cp.arena_mut(), cf, p);
    let h1 = cp.assume(fp);
    let hf = cp.assume(cf);
    let pf = cp.false_elim(l, hf, p)?;
    let imp_f = cp.disch(l, cf, pf)?;
    let hp = cp.assume(p);
    let imp_p = cp.disch(l, p, hp)?;
    let p_out = cp.or_elim(l, h1, imp_f, imp_p)?;
    let h2 = cp.assume(p);
    let fp2 = cp.or_intro_r(l, cf, h2)?;
    Ok(cp.deduct(fp2, p_out))
}

fn prove_not_false_eq_true(cp: &mut CombProof<'_>, l: &LogicHashes) -> Result<Step, CombError> {
    let cf = mk_c_false(cp.arena_mut());
    let h = cp.assume(cf);
    let nf = cp.not_intro(l, cf, h)?;
    Ok(cp.eq_to_true(l, nf))
}

/// Derive `⊢ ¬(unary(a) = unary(b))` for distinct small `a != b`.
fn prove_unary_neq(
    cp: &mut CombProof<'_>,
    nl: &NatListHashes,
    a: u32,
    b: u32,
) -> Result<Step, CombError> {
    let l = &nl.logic;
    let nat = ty_nat(cp.arena_mut());
    let ua = mk_unary(cp.arena_mut(), a);
    let ub = mk_unary(cp.arena_mut(), b);
    let eq = cp.arena_mut().mk_eq_typed(nat, ua, ub);
    if a == b {
        return Err(CombError::Rule("prove_unary_neq requires a != b"));
    }
    let h = cp.assume(eq);
    let mut cur = h;
    let mut x = a;
    let mut y = b;
    while x > 0 && y > 0 {
        cur = cp.nat_suc_inj(nl, cur)?;
        x -= 1;
        y -= 1;
    }
    let th_f = if x > 0 {
        let prev = mk_unary(cp.arena_mut(), x - 1);
        let neq = cp.nat_suc_neq_zero(nl, prev);
        cp.not_elim(l, neq, cur)?
    } else {
        let prev = mk_unary(cp.arena_mut(), y - 1);
        let neq = cp.nat_suc_neq_zero(nl, prev);
        let cur_sym = cp.sym(cur)?;
        cp.not_elim(l, neq, cur_sym)?
    };
    cp.not_intro(l, eq, th_f)
}

/// Derive `⊢ (unary(a) = unary(b)) = T` (if `a == b`) or `= F` (if `a != b`).
fn prove_unary_eq_bool(
    cp: &mut CombProof<'_>,
    nl: &NatListHashes,
    a: u32,
    b: u32,
) -> Result<Step, CombError> {
    let l = &nl.logic;
    if a == b {
        let ua = mk_unary(cp.arena_mut(), a);
        let eq = cp.refl(ua)?;
        Ok(cp.eq_to_true(l, eq))
    } else {
        let neq = prove_unary_neq(cp, nl, a, b)?;
        cp.not_to_eq_false(l, neq)
    }
}

// ============================================================================
// Main Admission Entry Point (Part 1 + Part 2)
// ============================================================================

/// Admits the complete pure `0x07` `ConstantTimeSecrets`, `IsaRow`, and
/// `ct_taint_check` theory into `core`.
pub fn admit_constant_time_theory(core: &mut Core) -> Result<ConstantTimeHashes, CombError> {
    let bv = admit_bv_theory(core)?;
    admit_constant_time_theory_with_bv(core, bv)
}

pub fn admit_constant_time_theory_with_bv(
    core: &mut Core,
    bv: BvTheoryHashes,
) -> Result<ConstantTimeHashes, CombError> {
    let pc = bv.pc;
    let na = pc.na;
    let nl = na.nl;
    let l = nl.logic;

    // ------------------------------------------------------------------------
    // 1. `Bv16` subtype (`0x3034_0090..0096`)
    // ------------------------------------------------------------------------
    let bv16_mod_def = admit_def_const_safe(core, C_BV16_MOD, 0, register_constant_time_sigs, |a| {
        let k16 = mk_nat_numeral(a, 16);
        Ok(mk_nat_pow2(a, k16))
    })?;
    let bv16_mod_pos = admit_factored_thm(core, register_constant_time_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let nz = mk_nat_zero(cp.arena_mut());
        let k16 = mk_nat_numeral(cp.arena_mut(), 16);
        let p16 = mk_nat_pow2(cp.arena_mut(), k16);
        let m = cp.arena_mut().mk_const0(C_BV16_MOD);
        let m_def_s = cp.arena_mut().mk_eq_typed(nat, m, p16);
        let m_def = cp.ref_thm(bv16_mod_def, m_def_s);
        let p_pos = ref_pow2_pos(cp, &bv, k16);
        let lt_c = cp.arena_mut().mk_const0(C_NAT_LT);
        let r_nz = cp.refl(nz)?;
        let eq = cp.app2_eq(lt_c, r_nz, m_def)?;
        cp.eq_mp_rev(eq, p_pos)
    })?;
    let mk_bv16_is_rep_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let vn = a.mk_fvar(0, nat);
        let m = a.mk_const0(C_BV16_MOD);
        let body = mk_nat_lt(a, vn, m);
        Ok(mk_lam(a, 0, nat, body))
    };
    let bv16_is_rep_def =
        admit_def_const_safe(core, C_IS_BV16_REP, 0, register_constant_time_sigs, mk_bv16_is_rep_rhs)?;
    let bv16_is_rep_unfold = admit_unfold_safe(
        core,
        C_IS_BV16_REP,
        0,
        bv16_is_rep_def,
        |a| vec![ty_nat(a)],
        register_constant_time_sigs,
        mk_bv16_is_rep_rhs,
    )?;
    let bv16_bij = admit_subtype_def_type(
        core,
        &l,
        TY_BV16,
        0,
        C_ABS_BV16,
        C_REP_BV16,
        register_constant_time_sigs,
        |a| Ok((a.mk_const0(C_IS_BV16_REP), ty_nat(a))),
        |cp| {
            let b = cp.arena().ty_bool();
            let nat = ty_nat(cp.arena_mut());
            let nz = mk_nat_zero(cp.arena_mut());
            let m = cp.arena_mut().mk_const0(C_BV16_MOD);
            let lt0 = mk_nat_lt(cp.arena_mut(), nz, m);
            let th_pos = cp.ref_thm(bv16_mod_pos, lt0);
            let is_c = cp.arena_mut().mk_const0(C_IS_BV16_REP);
            let v0 = cp.arena_mut().mk_fvar(0, nat);
            let u_s = {
                let lhs = cp.arena_mut().mk_app(is_c, v0);
                let rhs = mk_nat_lt(cp.arena_mut(), v0, m);
                cp.arena_mut().mk_eq_typed(b, lhs, rhs)
            };
            let u = cp.use_lemma(bv16_is_rep_unfold, u_s, vec![], vec![(0, nat, nz)])?;
            cp.eq_mp_rev(u, th_pos)
        },
    )?;
    let mk_bv16_of_nat_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let vn = a.mk_fvar(0, nat);
        let m = a.mk_const0(C_BV16_MOD);
        let abs_c = a.mk_const0(C_ABS_BV16);
        let mn = mk_nat_mod(a, vn, m);
        let body = a.mk_app(abs_c, mn);
        Ok(mk_lam(a, 0, nat, body))
    };
    let bv16_of_nat_def = admit_def_const_safe(
        core,
        C_BV16_OF_NAT,
        0,
        register_constant_time_sigs,
        mk_bv16_of_nat_rhs,
    )?;
    let bv16_of_nat_unfold = admit_unfold_safe(
        core,
        C_BV16_OF_NAT,
        0,
        bv16_of_nat_def,
        |a| vec![ty_nat(a)],
        register_constant_time_sigs,
        mk_bv16_of_nat_rhs,
    )?;
    let bv16_zero_def = admit_def_const_safe(core, C_BV16_ZERO, 0, register_constant_time_sigs, |a| {
        let nz = mk_nat_zero(a);
        Ok(mk_bv16_of_nat(a, nz))
    })?;

    // ------------------------------------------------------------------------
    // 2. `Label` (`Public = 0`, `Secret = 1`) & lattice laws (`0x3033_0001..0008`)
    // ------------------------------------------------------------------------
    let label_enum = admit_enum_def_type(
        core,
        &pc,
        TY_LABEL,
        C_IS_LABEL_REP,
        C_ABS_LABEL,
        C_REP_LABEL,
        &[C_LBL_PUBLIC, C_LBL_SECRET],
        register_constant_time_sigs,
    )?;

    let mk_label_join_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let lbl = ty_label(a);
        let vx = a.mk_fvar(0, lbl);
        let vy = a.mk_fvar(1, lbl);
        let pub_c = mk_lbl_public(a);
        let sec_c = mk_lbl_secret(a);
        let is_pub = a.mk_eq_typed(lbl, vx, pub_c);
        let body = mk_c_cond(a, lbl, is_pub, vy, sec_c);
        Ok(mk_lam_many(a, &[(0, lbl), (1, lbl)], body))
    };
    let label_join_def =
        admit_def_const_safe(core, C_LABEL_JOIN, 0, register_constant_time_sigs, mk_label_join_rhs)?;
    let label_join_unfold = admit_unfold_safe(
        core,
        C_LABEL_JOIN,
        0,
        label_join_def,
        |a| vec![ty_label(a), ty_label(a)],
        register_constant_time_sigs,
        mk_label_join_rhs,
    )?;

    let mk_label_le_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let lbl = ty_label(a);
        let vx = a.mk_fvar(0, lbl);
        let vy = a.mk_fvar(1, lbl);
        let pub_c = mk_lbl_public(a);
        let sec_c = mk_lbl_secret(a);
        let xp = a.mk_eq_typed(lbl, vx, pub_c);
        let ys = a.mk_eq_typed(lbl, vy, sec_c);
        let body = mk_c_or(a, xp, ys);
        Ok(mk_lam_many(a, &[(0, lbl), (1, lbl)], body))
    };
    let label_le_def =
        admit_def_const_safe(core, C_LABEL_LE, 0, register_constant_time_sigs, mk_label_le_rhs)?;
    let label_le_unfold = admit_unfold_safe(
        core,
        C_LABEL_LE,
        0,
        label_le_def,
        |a| vec![ty_label(a), ty_label(a)],
        register_constant_time_sigs,
        mk_label_le_rhs,
    )?;

    let pub_neq_sec_hash = label_enum
        .pairwise_neq
        .iter()
        .find(|&&(i, j, _)| i == 0 && j == 1)
        .map(|&(_, _, h)| h)
        .ok_or(CombError::Rule("missing Public != Secret hash"))?;

    let ref_label_join_unfold = |cp: &mut CombProof<'_>, x: TermId, y: TermId| -> Step {
        let lbl = ty_label(cp.arena_mut());
        let v0 = cp.arena_mut().mk_fvar(0, lbl);
        let v1 = cp.arena_mut().mk_fvar(1, lbl);
        let pub_c = mk_lbl_public(cp.arena_mut());
        let sec_c = mk_lbl_secret(cp.arena_mut());
        let lhs = mk_label_join(cp.arena_mut(), v0, v1);
        let cond = cp.arena_mut().mk_eq_typed(lbl, v0, pub_c);
        let rhs = mk_c_cond(cp.arena_mut(), lbl, cond, v1, sec_c);
        let schema = cp.arena_mut().mk_eq_typed(lbl, lhs, rhs);
        let r = cp.ref_thm(label_join_unfold, schema);
        cp.inst_term(r, vec![(0, lbl, x), (1, lbl, y)])
    };

    let ref_pub_neq_sec = |cp: &mut CombProof<'_>| -> Step {
        let lbl = ty_label(cp.arena_mut());
        let pub_c = mk_lbl_public(cp.arena_mut());
        let sec_c = mk_lbl_secret(cp.arena_mut());
        let eq = cp.arena_mut().mk_eq_typed(lbl, pub_c, sec_c);
        let schema = mk_c_not(cp.arena_mut(), eq);
        cp.ref_thm(pub_neq_sec_hash, schema)
    };

    let ref_label_cases = |cp: &mut CombProof<'_>, x: TermId| -> Result<Step, CombError> {
        let lbl = ty_label(cp.arena_mut());
        let v0 = cp.arena_mut().mk_fvar(0, lbl);
        let pub_c = mk_lbl_public(cp.arena_mut());
        let sec_c = mk_lbl_secret(cp.arena_mut());
        let e0 = cp.arena_mut().mk_eq_typed(lbl, v0, pub_c);
        let e1 = cp.arena_mut().mk_eq_typed(lbl, v0, sec_c);
        let dis = mk_c_or(cp.arena_mut(), e0, e1);
        let r = cp.ref_thm(label_enum.exhaustiveness, dis);
        Ok(cp.inst_term(r, vec![(0, lbl, x)]))
    };

    // label_join Public x = x
    let label_join_public_l = admit_factored_thm(core, register_constant_time_sigs, |cp| {
        let lbl = ty_label(cp.arena_mut());
        let pub_c = mk_lbl_public(cp.arena_mut());
        let sec_c = mk_lbl_secret(cp.arena_mut());
        let vx = cp.arena_mut().mk_fvar(0, lbl);
        let u = ref_label_join_unfold(cp, pub_c, vx);
        let pp = cp.refl(pub_c)?;
        let pp_t = cp.eq_to_true(&l, pp);
        let cond_c = cp.arena_mut().mk_const(C_COND, vec![lbl]);
        let rvx = cp.refl(vx)?;
        let rsec = cp.refl(sec_c)?;
        let eq1 = cp.app_many_eq(cond_c, &[pp_t, rvx, rsec])?;
        let eq2 = cp.cond_true(&l, lbl, vx, sec_c)?;
        cp.trans_chain(&[u, eq1, eq2])
    })?;

    // label_join Secret x = Secret
    let label_join_secret_l = admit_factored_thm(core, register_constant_time_sigs, |cp| {
        let lbl = ty_label(cp.arena_mut());
        let pub_c = mk_lbl_public(cp.arena_mut());
        let sec_c = mk_lbl_secret(cp.arena_mut());
        let vx = cp.arena_mut().mk_fvar(0, lbl);
        let u = ref_label_join_unfold(cp, sec_c, vx);
        let neq = ref_pub_neq_sec(cp);
        let eq_sp = cp.arena_mut().mk_eq_typed(lbl, sec_c, pub_c);
        let h = cp.assume(eq_sp);
        let h_sym = cp.sym(h)?;
        let th_f = cp.not_elim(&l, neq, h_sym)?;
        let not_sp = cp.not_intro(&l, eq_sp, th_f)?;
        let sp_f = cp.not_to_eq_false(&l, not_sp)?;
        let cond_c = cp.arena_mut().mk_const(C_COND, vec![lbl]);
        let rvx = cp.refl(vx)?;
        let rsec = cp.refl(sec_c)?;
        let eq1 = cp.app_many_eq(cond_c, &[sp_f, rvx, rsec])?;
        let eq2 = cp.cond_false(&l, lbl, vx, sec_c)?;
        cp.trans_chain(&[u, eq1, eq2])
    })?;

    let ref_join_pub_l = |cp: &mut CombProof<'_>, x: TermId| -> Step {
        let lbl = ty_label(cp.arena_mut());
        let pub_c = mk_lbl_public(cp.arena_mut());
        let v0 = cp.arena_mut().mk_fvar(0, lbl);
        let lhs = mk_label_join(cp.arena_mut(), pub_c, v0);
        let schema = cp.arena_mut().mk_eq_typed(lbl, lhs, v0);
        let r = cp.ref_thm(label_join_public_l, schema);
        cp.inst_term(r, vec![(0, lbl, x)])
    };
    let ref_join_sec_l = |cp: &mut CombProof<'_>, x: TermId| -> Step {
        let lbl = ty_label(cp.arena_mut());
        let sec_c = mk_lbl_secret(cp.arena_mut());
        let v0 = cp.arena_mut().mk_fvar(0, lbl);
        let lhs = mk_label_join(cp.arena_mut(), sec_c, v0);
        let schema = cp.arena_mut().mk_eq_typed(lbl, lhs, sec_c);
        let r = cp.ref_thm(label_join_secret_l, schema);
        cp.inst_term(r, vec![(0, lbl, x)])
    };

    // Helper: case split on a Label variable `x` to prove `goal`
    let label_case_split = |cp: &mut CombProof<'_>,
                            x: TermId,
                            pub_branch: &mut dyn FnMut(&mut CombProof<'_>, Step) -> Result<Step, CombError>,
                            sec_branch: &mut dyn FnMut(&mut CombProof<'_>, Step) -> Result<Step, CombError>|
     -> Result<Step, CombError> {
        let lbl = ty_label(cp.arena_mut());
        let pub_c = mk_lbl_public(cp.arena_mut());
        let sec_c = mk_lbl_secret(cp.arena_mut());
        let cases = ref_label_cases(cp, x)?;
        let hp_tm = cp.arena_mut().mk_eq_typed(lbl, x, pub_c);
        let hs_tm = cp.arena_mut().mk_eq_typed(lbl, x, sec_c);
        let hp = cp.assume(hp_tm);
        let b1 = pub_branch(cp, hp)?;
        let imp1 = cp.disch(&l, hp_tm, b1)?;
        let hs = cp.assume(hs_tm);
        let b2 = sec_branch(cp, hs)?;
        let imp2 = cp.disch(&l, hs_tm, b2)?;
        cp.or_elim(&l, cases, imp1, imp2)
    };

    // label_join x Public = x
    let label_join_public_r = admit_factored_thm(core, register_constant_time_sigs, |cp| {
        let lbl = ty_label(cp.arena_mut());
        let pub_c = mk_lbl_public(cp.arena_mut());
        let sec_c = mk_lbl_secret(cp.arena_mut());
        let vx = cp.arena_mut().mk_fvar(0, lbl);
        let j_c = cp.arena_mut().mk_const0(C_LABEL_JOIN);
        label_case_split(
            cp,
            vx,
            &mut |cp, hp| {
                let rp = cp.refl(pub_c)?;
                let e1 = cp.app2_eq(j_c, hp, rp)?;
                let e2 = ref_join_pub_l(cp, pub_c);
                let hp_s = cp.sym(hp)?;
                cp.trans_chain(&[e1, e2, hp_s])
            },
            &mut |cp, hs| {
                let rp = cp.refl(pub_c)?;
                let e1 = cp.app2_eq(j_c, hs, rp)?;
                let e2 = ref_join_sec_l(cp, pub_c);
                let hs_s = cp.sym(hs)?;
                let _ = sec_c;
                cp.trans_chain(&[e1, e2, hs_s])
            },
        )
    })?;

    // label_join x Secret = Secret
    let label_join_secret_r = admit_factored_thm(core, register_constant_time_sigs, |cp| {
        let lbl = ty_label(cp.arena_mut());
        let sec_c = mk_lbl_secret(cp.arena_mut());
        let vx = cp.arena_mut().mk_fvar(0, lbl);
        let j_c = cp.arena_mut().mk_const0(C_LABEL_JOIN);
        label_case_split(
            cp,
            vx,
            &mut |cp, hp| {
                let rs = cp.refl(sec_c)?;
                let e1 = cp.app2_eq(j_c, hp, rs)?;
                let e2 = ref_join_pub_l(cp, sec_c);
                cp.trans(e1, e2)
            },
            &mut |cp, hs| {
                let rs = cp.refl(sec_c)?;
                let e1 = cp.app2_eq(j_c, hs, rs)?;
                let e2 = ref_join_sec_l(cp, sec_c);
                cp.trans(e1, e2)
            },
        )
    })?;

    let ref_join_pub_r = |cp: &mut CombProof<'_>, x: TermId| -> Step {
        let lbl = ty_label(cp.arena_mut());
        let pub_c = mk_lbl_public(cp.arena_mut());
        let v0 = cp.arena_mut().mk_fvar(0, lbl);
        let lhs = mk_label_join(cp.arena_mut(), v0, pub_c);
        let schema = cp.arena_mut().mk_eq_typed(lbl, lhs, v0);
        let r = cp.ref_thm(label_join_public_r, schema);
        cp.inst_term(r, vec![(0, lbl, x)])
    };
    let ref_join_sec_r = |cp: &mut CombProof<'_>, x: TermId| -> Step {
        let lbl = ty_label(cp.arena_mut());
        let sec_c = mk_lbl_secret(cp.arena_mut());
        let v0 = cp.arena_mut().mk_fvar(0, lbl);
        let lhs = mk_label_join(cp.arena_mut(), v0, sec_c);
        let schema = cp.arena_mut().mk_eq_typed(lbl, lhs, sec_c);
        let r = cp.ref_thm(label_join_secret_r, schema);
        cp.inst_term(r, vec![(0, lbl, x)])
    };

    // label_join x y = label_join y x
    let label_join_comm = admit_factored_thm(core, register_constant_time_sigs, |cp| {
        let lbl = ty_label(cp.arena_mut());
        let vx = cp.arena_mut().mk_fvar(0, lbl);
        let vy = cp.arena_mut().mk_fvar(1, lbl);
        let j_c = cp.arena_mut().mk_const0(C_LABEL_JOIN);
        label_case_split(
            cp,
            vx,
            &mut |cp, hp| {
                let ry = cp.refl(vy)?;
                let l1 = cp.app2_eq(j_c, hp, ry)?;
                let l2 = ref_join_pub_l(cp, vy);
                let r1 = cp.app2_eq(j_c, ry, hp)?;
                let r2 = ref_join_pub_r(cp, vy);
                let rhs_eq = cp.trans(r1, r2)?;
                let rhs_s = cp.sym(rhs_eq)?;
                cp.trans_chain(&[l1, l2, rhs_s])
            },
            &mut |cp, hs| {
                let ry = cp.refl(vy)?;
                let l1 = cp.app2_eq(j_c, hs, ry)?;
                let l2 = ref_join_sec_l(cp, vy);
                let r1 = cp.app2_eq(j_c, ry, hs)?;
                let r2 = ref_join_sec_r(cp, vy);
                let rhs_eq = cp.trans(r1, r2)?;
                let rhs_s = cp.sym(rhs_eq)?;
                cp.trans_chain(&[l1, l2, rhs_s])
            },
        )
    })?;

    // label_join (label_join x y) z = label_join x (label_join y z)
    let label_join_assoc = admit_factored_thm(core, register_constant_time_sigs, |cp| {
        let lbl = ty_label(cp.arena_mut());
        let vx = cp.arena_mut().mk_fvar(0, lbl);
        let vy = cp.arena_mut().mk_fvar(1, lbl);
        let vz = cp.arena_mut().mk_fvar(2, lbl);
        let j_c = cp.arena_mut().mk_const0(C_LABEL_JOIN);
        let jyz = mk_label_join(cp.arena_mut(), vy, vz);
        label_case_split(
            cp,
            vx,
            &mut |cp, hp| {
                let ry = cp.refl(vy)?;
                let rz = cp.refl(vz)?;
                let rjyz = cp.refl(jyz)?;
                let e1 = cp.app2_eq(j_c, hp, ry)?;
                let e2 = ref_join_pub_l(cp, vy);
                let e12 = cp.trans(e1, e2)?;
                let lhs = cp.app2_eq(j_c, e12, rz)?;
                let r1 = cp.app2_eq(j_c, hp, rjyz)?;
                let r2 = ref_join_pub_l(cp, jyz);
                let rhs = cp.trans(r1, r2)?;
                let rhs_s = cp.sym(rhs)?;
                cp.trans(lhs, rhs_s)
            },
            &mut |cp, hs| {
                let ry = cp.refl(vy)?;
                let rz = cp.refl(vz)?;
                let rjyz = cp.refl(jyz)?;
                let e1 = cp.app2_eq(j_c, hs, ry)?;
                let e2 = ref_join_sec_l(cp, vy);
                let e12 = cp.trans(e1, e2)?;
                let e3 = cp.app2_eq(j_c, e12, rz)?;
                let e4 = ref_join_sec_l(cp, vz);
                let lhs = cp.trans(e3, e4)?;
                let r1 = cp.app2_eq(j_c, hs, rjyz)?;
                let r2 = ref_join_sec_l(cp, jyz);
                let rhs = cp.trans(r1, r2)?;
                let rhs_s = cp.sym(rhs)?;
                cp.trans(lhs, rhs_s)
            },
        )
    })?;

    // label_join x x = x
    let label_join_idem = admit_factored_thm(core, register_constant_time_sigs, |cp| {
        let lbl = ty_label(cp.arena_mut());
        let pub_c = mk_lbl_public(cp.arena_mut());
        let sec_c = mk_lbl_secret(cp.arena_mut());
        let vx = cp.arena_mut().mk_fvar(0, lbl);
        let j_c = cp.arena_mut().mk_const0(C_LABEL_JOIN);
        label_case_split(
            cp,
            vx,
            &mut |cp, hp| {
                let e1 = cp.app2_eq(j_c, hp, hp)?;
                let e2 = ref_join_pub_l(cp, pub_c);
                let hp_s = cp.sym(hp)?;
                cp.trans_chain(&[e1, e2, hp_s])
            },
            &mut |cp, hs| {
                let e1 = cp.app2_eq(j_c, hs, hs)?;
                let e2 = ref_join_sec_l(cp, sec_c);
                let hs_s = cp.sym(hs)?;
                cp.trans_chain(&[e1, e2, hs_s])
            },
        )
    })?;

    // (label_join x y = Public) = (x = Public ∧ y = Public)
    let label_join_eq_public_iff = admit_factored_thm(core, register_constant_time_sigs, |cp| {
        let lbl = ty_label(cp.arena_mut());
        let pub_c = mk_lbl_public(cp.arena_mut());
        let sec_c = mk_lbl_secret(cp.arena_mut());
        let vx = cp.arena_mut().mk_fvar(0, lbl);
        let vy = cp.arena_mut().mk_fvar(1, lbl);
        let jxy = mk_label_join(cp.arena_mut(), vx, vy);
        let lhs = cp.arena_mut().mk_eq_typed(lbl, jxy, pub_c);
        let xp = cp.arena_mut().mk_eq_typed(lbl, vx, pub_c);
        let yp = cp.arena_mut().mk_eq_typed(lbl, vy, pub_c);
        let rhs = mk_c_and(cp.arena_mut(), xp, yp);
        let j_c = cp.arena_mut().mk_const0(C_LABEL_JOIN);

        // Forward: lhs -> rhs
        let fwd = {
            let h_lhs = cp.assume(lhs);
            let res = label_case_split(
                cp,
                vx,
                &mut |cp, hp| {
                    let ry = cp.refl(vy)?;
                    let e1 = cp.app2_eq(j_c, hp, ry)?;
                    let e2 = ref_join_pub_l(cp, vy);
                    let j_eq_y = cp.trans(e1, e2)?;
                    let y_eq_j = cp.sym(j_eq_y)?;
                    let y_eq_p = cp.trans(y_eq_j, h_lhs)?;
                    cp.conj(&l, hp, y_eq_p)
                },
                &mut |cp, hs| {
                    let ry = cp.refl(vy)?;
                    let e1 = cp.app2_eq(j_c, hs, ry)?;
                    let e2 = ref_join_sec_l(cp, vy);
                    let j_eq_s = cp.trans(e1, e2)?;
                    let s_eq_j = cp.sym(j_eq_s)?;
                    let s_eq_p = cp.trans(s_eq_j, h_lhs)?;
                    let p_eq_s = cp.sym(s_eq_p)?;
                    let neq = ref_pub_neq_sec(cp);
                    let th_f = cp.not_elim(&l, neq, p_eq_s)?;
                    cp.false_elim(&l, th_f, rhs)
                },
            )?;
            cp.disch(&l, lhs, res)?
        };

        // Backward: rhs -> lhs
        let bwd = {
            let h_rhs = cp.assume(rhs);
            let hp = cp.conj_l(&l, h_rhs)?;
            let hy = cp.conj_r(&l, h_rhs)?;
            let e1 = cp.app2_eq(j_c, hp, hy)?;
            let e2 = ref_join_pub_l(cp, pub_c);
            let res = cp.trans(e1, e2)?;
            let _ = sec_c;
            cp.disch(&l, rhs, res)?
        };
        prove_bool_eq_from_iff(cp, &l, lhs, rhs, fwd, bwd)
    })?;

    // ------------------------------------------------------------------------
    // 3. Binary `bit_at` lemmas & `role_flags` bit predicates (`0x3033_0010..0018`)
    // ------------------------------------------------------------------------
    // bit0_lt_bit0: x < y ==> bit0 x < bit0 y
    let bit0_lt_bit0 = admit_factored_thm(core, register_constant_time_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let vx = cp.arena_mut().mk_fvar(0, nat);
        let vy = cp.arena_mut().mk_fvar(1, nat);
        let vd = cp.arena_mut().mk_fvar(2, nat);
        let b0x = crate::godel_switch::mk_nat_bit0(cp.arena_mut(), vx);
        let b0y = crate::godel_switch::mk_nat_bit0(cp.arena_mut(), vy);
        let h_tm = mk_nat_lt(cp.arena_mut(), vx, vy);
        let g_tm = mk_nat_lt(cp.arena_mut(), b0x, b0y);

        let h = cp.assume(h_tm);
        let u_lt = cp.nat_lt_unfold(&na, vx, vy);
        let sx = mk_nat_suc(cp.arena_mut(), vx);
        let sx_le_y = cp.eq_mp(u_lt, h)?;
        let u_le = cp.nat_le_unfold(&na, sx, vy);
        let ex_d = cp.eq_mp(u_le, sx_le_y)?;
        let sxd = mk_nat_add(cp.arena_mut(), sx, vd);
        let eq_d_tm = cp.arena_mut().mk_eq_typed(nat, sxd, vy);
        let hd = cp.assume(eq_d_tm);

        // Show suc(bit0 x) + (d + suc d) = bit0 y
        let sd = mk_nat_suc(cp.arena_mut(), vd);
        let d_sd = mk_nat_add(cp.arena_mut(), vd, sd);
        let sb0x = mk_nat_suc(cp.arena_mut(), b0x);
        let add_c = cp.arena_mut().mk_const0(C_NAT_ADD);
        let suc_c = cp.arena_mut().mk_const0(C_NAT_SUC);

        let b0x_u = cp.nat_bit0_unfold(&na, vx); // bit0 x = x + x
        let sb0x_eq1 = cp.app_eq(suc_c, b0x_u)?; // suc(bit0 x) = suc(x+x)
        let sxx = cp.nat_add_suc_l(&na, vx, vx); // suc x + x = suc(x+x)
        let sxx_s = cp.sym(sxx)?;
        let sb0x_eq = cp.trans(sb0x_eq1, sxx_s)?; // suc(bit0 x) = suc x + x
        let rd_sd = cp.refl(d_sd)?;
        let st1 = cp.app2_eq(add_c, sb0x_eq, rd_sd)?; // suc(bit0 x)+(d+suc d) = (suc x+x)+(d+suc d)
        let st2 = prove_add_shuffle4(cp, &na, sx, vx, vd, sd)?; // = (suc x+d)+(x+suc d)
        let xsd_1 = cp.nat_add_suc_r(&na, vx, vd); // x + suc d = suc(x+d)
        let sxd_1 = cp.nat_add_suc_l(&na, vx, vd); // suc x + d = suc(x+d)
        let sxd_1s = cp.sym(sxd_1)?;
        let xsd_eq_sxd = cp.trans(xsd_1, sxd_1s)?; // x + suc d = suc x + d
        let xsd_eq_y = cp.trans(xsd_eq_sxd, hd)?; // x + suc d = y
        let st3 = cp.app2_eq(add_c, hd, xsd_eq_y)?; // (suc x+d)+(x+suc d) = y + y
        let b0y_u = cp.nat_bit0_unfold(&na, vy);
        let b0y_s = cp.sym(b0y_u)?;
        let sum_eq = cp.trans_chain(&[st1, st2, st3, b0y_s])?;
        let le_g = cp.nat_le_from_add(&na, sb0x, b0y, d_sd, sum_eq)?;
        let u_g = cp.nat_lt_unfold(&na, b0x, b0y);
        let lt_g = cp.eq_mp_rev(u_g, le_g)?;
        let out = cp.exists_elim(&l, ex_d, 2, nat, lt_g)?;
        let _ = g_tm;
        cp.disch(&l, h_tm, out)
    })?;

    // bit1_lt_bit0: x < y ==> bit1 x < bit0 y
    let bit1_lt_bit0 = admit_factored_thm(core, register_constant_time_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let vx = cp.arena_mut().mk_fvar(0, nat);
        let vy = cp.arena_mut().mk_fvar(1, nat);
        let vd = cp.arena_mut().mk_fvar(2, nat);
        let b1x = crate::godel_switch::mk_nat_bit1(cp.arena_mut(), vx);
        let b0y = crate::godel_switch::mk_nat_bit0(cp.arena_mut(), vy);
        let h_tm = mk_nat_lt(cp.arena_mut(), vx, vy);

        let h = cp.assume(h_tm);
        let u_lt = cp.nat_lt_unfold(&na, vx, vy);
        let sx = mk_nat_suc(cp.arena_mut(), vx);
        let sx_le_y = cp.eq_mp(u_lt, h)?;
        let u_le = cp.nat_le_unfold(&na, sx, vy);
        let ex_d = cp.eq_mp(u_le, sx_le_y)?;
        let sxd = mk_nat_add(cp.arena_mut(), sx, vd);
        let eq_d_tm = cp.arena_mut().mk_eq_typed(nat, sxd, vy);
        let hd = cp.assume(eq_d_tm);

        // Show suc(bit1 x) + (d + d) = bit0 y
        let dd = mk_nat_add(cp.arena_mut(), vd, vd);
        let sb1x = mk_nat_suc(cp.arena_mut(), b1x);
        let add_c = cp.arena_mut().mk_const0(C_NAT_ADD);
        let suc_c = cp.arena_mut().mk_const0(C_NAT_SUC);

        let b1x_u = cp.nat_bit1_unfold(&na, vx); // bit1 x = suc(x+x)
        let sxx = cp.nat_add_suc_l(&na, vx, vx); // suc x + x = suc(x+x)
        let sxx_s = cp.sym(sxx)?;
        let b1x_eq = cp.trans(b1x_u, sxx_s)?; // bit1 x = suc x + x
        let sb1x_eq1 = cp.app_eq(suc_c, b1x_eq)?; // suc(bit1 x) = suc(suc x + x)
        let sxsx = cp.nat_add_suc_r(&na, sx, vx); // suc x + suc x = suc(suc x + x)
        let sxsx_s = cp.sym(sxsx)?;
        let sb1x_eq = cp.trans(sb1x_eq1, sxsx_s)?; // suc(bit1 x) = suc x + suc x
        let rdd = cp.refl(dd)?;
        let st1 = cp.app2_eq(add_c, sb1x_eq, rdd)?;
        let st2 = prove_add_shuffle4(cp, &na, sx, sx, vd, vd)?;
        let st3 = cp.app2_eq(add_c, hd, hd)?;
        let b0y_u = cp.nat_bit0_unfold(&na, vy);
        let b0y_s = cp.sym(b0y_u)?;
        let sum_eq = cp.trans_chain(&[st1, st2, st3, b0y_s])?;
        let le_g = cp.nat_le_from_add(&na, sb1x, b0y, dd, sum_eq)?;
        let u_g = cp.nat_lt_unfold(&na, b1x, b0y);
        let lt_g = cp.eq_mp_rev(u_g, le_g)?;
        let out = cp.exists_elim(&l, ex_d, 2, nat, lt_g)?;
        cp.disch(&l, h_tm, out)
    })?;

    // Helper: ⊢ 0 < 2 and ⊢ 1 < 2
    let prove_zero_lt_two = |cp: &mut CombProof<'_>| -> Step {
        let nz = mk_nat_zero(cp.arena_mut());
        let one = mk_nat_suc(cp.arena_mut(), nz);
        cp.nat_zero_lt_suc(&pc, one)
    };
    let prove_one_lt_two = |cp: &mut CombProof<'_>| -> Result<Step, CombError> {
        let nz = mk_nat_zero(cp.arena_mut());
        let one = mk_nat_suc(cp.arena_mut(), nz);
        let two = mk_nat_suc(cp.arena_mut(), one);
        let eq = cp.nat_add_zero_r(&na, two);
        let le = cp.nat_le_from_add(&na, two, two, nz, eq)?;
        let u = cp.nat_lt_unfold(&na, one, two);
        cp.eq_mp_rev(u, le)
    };

    // bit_at_zero: bit_at 0 k = F
    let bit_at_zero = admit_factored_thm(core, register_constant_time_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let nz = mk_nat_zero(cp.arena_mut());
        let one = mk_nat_suc(cp.arena_mut(), nz);
        let two = mk_nat_suc(cp.arena_mut(), one);
        let vk = cp.arena_mut().mk_fvar(0, nat);
        let p = mk_nat_pow2(cp.arena_mut(), vk);
        let u = ref_bit_at_unfold(cp, &bv, nz, vk);
        // 0 = 0 * p + 0 -> 0 / p = 0
        let pos_p = ref_pow2_pos(cp, &bv, vk);
        let z_mul_p = cp.nat_mul_zero_l(&na, p);
        let zp = mk_nat_mul(cp.arena_mut(), nz, p);
        let zp_add_z = cp.nat_add_zero_r(&na, zp);
        let eq0 = cp.trans(zp_add_z, z_mul_p)?;
        let eq0_s = cp.sym(eq0)?;
        let dm1 = cp.nat_div_mod_unique(&na, nz, p, nz, nz, pos_p, pos_p, eq0_s)?;
        let div0 = cp.conj_l(&l, dm1)?;
        // 0 mod 2 = 0
        let pos_2 = prove_zero_lt_two(cp);
        let mod0 = cp.nat_mod_of_lt(&na, nz, two, pos_2)?;
        let mod_c = cp.arena_mut().mk_const0(C_NAT_MOD);
        let r2 = cp.refl(two)?;
        let m_eq1 = cp.app2_eq(mod_c, div0, r2)?;
        let m_eq = cp.trans(m_eq1, mod0)?;
        // (0 = 1) = F
        let eq_c = cp.arena_mut().mk_const(holw_core::hol::CONST_EQ, vec![nat]);
        let r1 = cp.refl(one)?;
        let b_eq1 = cp.app2_eq(eq_c, m_eq, r1)?;
        let neq01 = prove_unary_neq(cp, &nl, 0, 1)?;
        let z_eq_1_f = cp.not_to_eq_false(&l, neq01)?;
        cp.trans_chain(&[u, b_eq1, z_eq_1_f])
    })?;

    // Helper: ⊢ x / 1 = x
    let prove_div_one = |cp: &mut CombProof<'_>, x: TermId| -> Result<Step, CombError> {
        let nz = mk_nat_zero(cp.arena_mut());
        let one = mk_nat_suc(cp.arena_mut(), nz);
        let pos1 = cp.nat_zero_lt_suc(&pc, nz);
        let x1 = cp.nat_mul_one_r(&na, x);
        let x1_tm = mk_nat_mul(cp.arena_mut(), x, one);
        let x1_0 = cp.nat_add_zero_r(&na, x1_tm);
        let eq = cp.trans(x1_0, x1)?;
        let eq_s = cp.sym(eq)?;
        let dm = cp.nat_div_mod_unique(&na, x, one, x, nz, pos1, pos1, eq_s)?;
        cp.conj_l(&l, dm)
    };

    // Helper: ⊢ x * 2 = x + x
    let prove_mul_two = |cp: &mut CombProof<'_>, x: TermId| -> Result<Step, CombError> {
        let nz = mk_nat_zero(cp.arena_mut());
        let one = mk_nat_suc(cp.arena_mut(), nz);
        let add_c = cp.arena_mut().mk_const0(C_NAT_ADD);
        let s1 = cp.nat_mul_suc_r(&na, x, one); // x * 2 = x + x * 1
        let s2 = cp.nat_mul_one_r(&na, x);
        let rx = cp.refl(x)?;
        let s3 = cp.app2_eq(add_c, rx, s2)?;
        cp.trans(s1, s3)
    };

    // bit_at_bit0_zero: bit_at (bit0 x) 0 = F
    let bit_at_bit0_zero = admit_factored_thm(core, register_constant_time_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let nz = mk_nat_zero(cp.arena_mut());
        let one = mk_nat_suc(cp.arena_mut(), nz);
        let two = mk_nat_suc(cp.arena_mut(), one);
        let vx = cp.arena_mut().mk_fvar(0, nat);
        let b0x = crate::godel_switch::mk_nat_bit0(cp.arena_mut(), vx);
        let u = ref_bit_at_unfold(cp, &bv, b0x, nz);
        let p0 = ref_pow2_zero(cp, &bv);
        let div_c = cp.arena_mut().mk_const0(C_NAT_DIV);
        let rb0x = cp.refl(b0x)?;
        let d1 = cp.app2_eq(div_c, rb0x, p0)?;
        let d2 = prove_div_one(cp, b0x)?;
        let d_eq = cp.trans(d1, d2)?;
        // bit0 x = x * 2 + 0 -> (bit0 x) mod 2 = 0
        let b0x_u = cp.nat_bit0_unfold(&na, vx);
        let x2 = prove_mul_two(cp, vx)?;
        let x2_s = cp.sym(x2)?;
        let x2_tm = mk_nat_mul(cp.arena_mut(), vx, two);
        let x2_0 = cp.nat_add_zero_r(&na, x2_tm);
        let x2_0_s = cp.sym(x2_0)?;
        let eq_dm = cp.trans_chain(&[b0x_u, x2_s, x2_0_s])?;
        let pos2 = prove_zero_lt_two(cp);
        let dm = cp.nat_div_mod_unique(&na, b0x, two, vx, nz, pos2, pos2, eq_dm)?;
        let m_eq0 = cp.conj_r(&l, dm)?;
        let mod_c = cp.arena_mut().mk_const0(C_NAT_MOD);
        let r2 = cp.refl(two)?;
        let m1 = cp.app2_eq(mod_c, d_eq, r2)?;
        let m_eq = cp.trans(m1, m_eq0)?;
        let eq_c = cp.arena_mut().mk_const(holw_core::hol::CONST_EQ, vec![nat]);
        let r1 = cp.refl(one)?;
        let b_eq1 = cp.app2_eq(eq_c, m_eq, r1)?;
        let neq01 = prove_unary_neq(cp, &nl, 0, 1)?;
        let z_eq_1_f = cp.not_to_eq_false(&l, neq01)?;
        cp.trans_chain(&[u, b_eq1, z_eq_1_f])
    })?;

    // bit_at_bit1_zero: bit_at (bit1 x) 0 = T
    let bit_at_bit1_zero = admit_factored_thm(core, register_constant_time_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let nz = mk_nat_zero(cp.arena_mut());
        let one = mk_nat_suc(cp.arena_mut(), nz);
        let two = mk_nat_suc(cp.arena_mut(), one);
        let vx = cp.arena_mut().mk_fvar(0, nat);
        let b1x = crate::godel_switch::mk_nat_bit1(cp.arena_mut(), vx);
        let u = ref_bit_at_unfold(cp, &bv, b1x, nz);
        let p0 = ref_pow2_zero(cp, &bv);
        let div_c = cp.arena_mut().mk_const0(C_NAT_DIV);
        let rb1x = cp.refl(b1x)?;
        let d1 = cp.app2_eq(div_c, rb1x, p0)?;
        let d2 = prove_div_one(cp, b1x)?;
        let d_eq = cp.trans(d1, d2)?;
        // bit1 x = x * 2 + 1 -> (bit1 x) mod 2 = 1
        let b1x_u = cp.nat_bit1_unfold(&na, vx);
        let x2 = prove_mul_two(cp, vx)?;
        let x2_s = cp.sym(x2)?;
        let suc_c = cp.arena_mut().mk_const0(C_NAT_SUC);
        let s_x2 = cp.app_eq(suc_c, x2_s)?;
        let x2_tm = mk_nat_mul(cp.arena_mut(), vx, two);
        let x2_p1 = cp.nat_add_suc_r(&na, x2_tm, nz);
        let x2_p0 = cp.nat_add_zero_r(&na, x2_tm);
        let sx2_p0 = cp.app_eq(suc_c, x2_p0)?;
        let x2_p1_eq = cp.trans(x2_p1, sx2_p0)?; // x*2 + 1 = suc(x*2)
        let x2_p1_s = cp.sym(x2_p1_eq)?;
        let eq_dm = cp.trans_chain(&[b1x_u, s_x2, x2_p1_s])?;
        let pos2 = prove_zero_lt_two(cp);
        let one_lt_2 = prove_one_lt_two(cp)?;
        let dm = cp.nat_div_mod_unique(&na, b1x, two, vx, one, pos2, one_lt_2, eq_dm)?;
        let m_eq1 = cp.conj_r(&l, dm)?;
        let mod_c = cp.arena_mut().mk_const0(C_NAT_MOD);
        let r2 = cp.refl(two)?;
        let m1 = cp.app2_eq(mod_c, d_eq, r2)?;
        let m_eq = cp.trans(m1, m_eq1)?;
        let eq_c = cp.arena_mut().mk_const(holw_core::hol::CONST_EQ, vec![nat]);
        let r1 = cp.refl(one)?;
        let b_eq1 = cp.app2_eq(eq_c, m_eq, r1)?;
        let one_eq_one = cp.refl(one)?;
        let t_eq = cp.eq_to_true(&l, one_eq_one);
        cp.trans_chain(&[u, b_eq1, t_eq])
    })?;

    // Helper: ref bit0_lt_bit0 / bit1_lt_bit0
    let ref_bit0_lt = |cp: &mut CombProof<'_>, x: TermId, y: TermId, th_lt: Step| -> Result<Step, CombError> {
        let nat = ty_nat(cp.arena_mut());
        let v0 = cp.arena_mut().mk_fvar(0, nat);
        let v1 = cp.arena_mut().mk_fvar(1, nat);
        let h = mk_nat_lt(cp.arena_mut(), v0, v1);
        let b0 = crate::godel_switch::mk_nat_bit0(cp.arena_mut(), v0);
        let b1 = crate::godel_switch::mk_nat_bit0(cp.arena_mut(), v1);
        let c = mk_nat_lt(cp.arena_mut(), b0, b1);
        let schema = mk_c_imp(cp.arena_mut(), h, c);
        let r = cp.ref_thm(bit0_lt_bit0, schema);
        let inst = cp.inst_term(r, vec![(0, nat, x), (1, nat, y)]);
        cp.mp(&l, inst, th_lt)
    };
    let ref_bit1_lt = |cp: &mut CombProof<'_>, x: TermId, y: TermId, th_lt: Step| -> Result<Step, CombError> {
        let nat = ty_nat(cp.arena_mut());
        let v0 = cp.arena_mut().mk_fvar(0, nat);
        let v1 = cp.arena_mut().mk_fvar(1, nat);
        let h = mk_nat_lt(cp.arena_mut(), v0, v1);
        let b0 = crate::godel_switch::mk_nat_bit1(cp.arena_mut(), v0);
        let b1 = crate::godel_switch::mk_nat_bit0(cp.arena_mut(), v1);
        let c = mk_nat_lt(cp.arena_mut(), b0, b1);
        let schema = mk_c_imp(cp.arena_mut(), h, c);
        let r = cp.ref_thm(bit1_lt_bit0, schema);
        let inst = cp.inst_term(r, vec![(0, nat, x), (1, nat, y)]);
        cp.mp(&l, inst, th_lt)
    };

    // bit_at_bit0_suc: bit_at (bit0 x) (suc k) = bit_at x k
    let bit_at_bit0_suc = admit_factored_thm(core, register_constant_time_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let nz = mk_nat_zero(cp.arena_mut());
        let one = mk_nat_suc(cp.arena_mut(), nz);
        let two = mk_nat_suc(cp.arena_mut(), one);
        let vx = cp.arena_mut().mk_fvar(0, nat);
        let vk = cp.arena_mut().mk_fvar(1, nat);
        let sk = mk_nat_suc(cp.arena_mut(), vk);
        let b0x = crate::godel_switch::mk_nat_bit0(cp.arena_mut(), vx);
        let pk = mk_nat_pow2(cp.arena_mut(), vk);
        let psk = mk_nat_pow2(cp.arena_mut(), sk);
        let q = mk_nat_div(cp.arena_mut(), vx, pk);
        let r_tm = mk_nat_mod(cp.arena_mut(), vx, pk);
        let b0r = crate::godel_switch::mk_nat_bit0(cp.arena_mut(), r_tm);

        let pos_pk = ref_pow2_pos(cp, &bv, vk);
        let pos_psk = ref_pow2_pos(cp, &bv, sk);
        let spec = cp.nat_div_mod_spec(&na, vx, pk, pos_pk)?;
        let r_lt_pk = cp.conj_l(&l, spec)?; // r < pk
        let x_eq = cp.conj_r(&l, spec)?; // x = q*pk + r
        let b0r_lt_b0pk = ref_bit0_lt(cp, r_tm, pk, r_lt_pk)?;
        let psk_eq = ref_pow2_suc(cp, &bv, vk); // pow2(suc k) = bit0(pow2 k)
        let lt_c = cp.arena_mut().mk_const0(C_NAT_LT);
        let rb0r = cp.refl(b0r)?;
        let lt_eq = cp.app2_eq(lt_c, rb0r, psk_eq)?;
        let b0r_lt_psk = cp.eq_mp_rev(lt_eq, b0r_lt_b0pk)?;

        // Show bit0 x = q * pow2(suc k) + bit0 r
        let add_c = cp.arena_mut().mk_const0(C_NAT_ADD);
        let mul_c = cp.arena_mut().mk_const0(C_NAT_MUL);
        let b0x_u = cp.nat_bit0_unfold(&na, vx);
        let s1 = cp.app2_eq(add_c, x_eq, x_eq)?;
        let qpk = mk_nat_mul(cp.arena_mut(), q, pk);
        let s2 = prove_add_shuffle4(cp, &na, qpk, r_tm, qpk, r_tm)?;
        let c_qpk = cp.nat_mul_comm(&na, q, pk); // q*pk = pk*q
        let swap_sum = cp.app2_eq(add_c, c_qpk, c_qpk)?; // q*pk + q*pk = pk*q + pk*q
        let dist = cp.nat_mul_distrib_l(&na, pk, pk, q); // (pk+pk)*q = pk*q + pk*q
        let dist_s = cp.sym(dist)?;
        let pkpk = mk_nat_add(cp.arena_mut(), pk, pk);
        let c_back = cp.nat_mul_comm(&na, pkpk, q); // (pk+pk)*q = q*(pk+pk)
        let b0pk_u = cp.nat_bit0_unfold(&na, pk);
        let b0pk_s = cp.sym(b0pk_u)?;
        let psk_s = cp.sym(psk_eq)?;
        let pkpk_eq_psk = cp.trans(b0pk_s, psk_s)?;
        let rq = cp.refl(q)?;
        let q_psk = cp.app2_eq(mul_c, rq, pkpk_eq_psk)?;
        let lhs_q = cp.trans_chain(&[swap_sum, dist_s, c_back, q_psk])?;
        let b0r_u = cp.nat_bit0_unfold(&na, r_tm);
        let b0r_s = cp.sym(b0r_u)?;
        let s3 = cp.app2_eq(add_c, lhs_q, b0r_s)?;
        let eq_dm = cp.trans_chain(&[b0x_u, s1, s2, s3])?;
        let dm = cp.nat_div_mod_unique(&na, b0x, psk, q, b0r, pos_psk, b0r_lt_psk, eq_dm)?;
        let div_eq = cp.conj_l(&l, dm)?; // bit0 x / pow2(suc k) = x / pow2 k

        let u_lhs = ref_bit_at_unfold(cp, &bv, b0x, sk);
        let u_rhs = ref_bit_at_unfold(cp, &bv, vx, vk);
        let u_rhs_s = cp.sym(u_rhs)?;
        let mod_c = cp.arena_mut().mk_const0(C_NAT_MOD);
        let eq_c = cp.arena_mut().mk_const(holw_core::hol::CONST_EQ, vec![nat]);
        let r2 = cp.refl(two)?;
        let r1 = cp.refl(one)?;
        let m_eq = cp.app2_eq(mod_c, div_eq, r2)?;
        let b_eq = cp.app2_eq(eq_c, m_eq, r1)?;
        cp.trans_chain(&[u_lhs, b_eq, u_rhs_s])
    })?;

    // bit_at_bit1_suc: bit_at (bit1 x) (suc k) = bit_at x k
    let bit_at_bit1_suc = admit_factored_thm(core, register_constant_time_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let nz = mk_nat_zero(cp.arena_mut());
        let one = mk_nat_suc(cp.arena_mut(), nz);
        let two = mk_nat_suc(cp.arena_mut(), one);
        let vx = cp.arena_mut().mk_fvar(0, nat);
        let vk = cp.arena_mut().mk_fvar(1, nat);
        let sk = mk_nat_suc(cp.arena_mut(), vk);
        let b1x = crate::godel_switch::mk_nat_bit1(cp.arena_mut(), vx);
        let pk = mk_nat_pow2(cp.arena_mut(), vk);
        let psk = mk_nat_pow2(cp.arena_mut(), sk);
        let q = mk_nat_div(cp.arena_mut(), vx, pk);
        let r_tm = mk_nat_mod(cp.arena_mut(), vx, pk);
        let b1r = crate::godel_switch::mk_nat_bit1(cp.arena_mut(), r_tm);

        let pos_pk = ref_pow2_pos(cp, &bv, vk);
        let pos_psk = ref_pow2_pos(cp, &bv, sk);
        let spec = cp.nat_div_mod_spec(&na, vx, pk, pos_pk)?;
        let r_lt_pk = cp.conj_l(&l, spec)?;
        let x_eq = cp.conj_r(&l, spec)?;
        let b1r_lt_b0pk = ref_bit1_lt(cp, r_tm, pk, r_lt_pk)?;
        let psk_eq = ref_pow2_suc(cp, &bv, vk);
        let lt_c = cp.arena_mut().mk_const0(C_NAT_LT);
        let rb1r = cp.refl(b1r)?;
        let lt_eq = cp.app2_eq(lt_c, rb1r, psk_eq)?;
        let b1r_lt_psk = cp.eq_mp_rev(lt_eq, b1r_lt_b0pk)?;

        // Show bit1 x = q * pow2(suc k) + bit1 r
        let add_c = cp.arena_mut().mk_const0(C_NAT_ADD);
        let mul_c = cp.arena_mut().mk_const0(C_NAT_MUL);
        let suc_c = cp.arena_mut().mk_const0(C_NAT_SUC);
        let b1x_u = cp.nat_bit1_unfold(&na, vx);
        let s1_in = cp.app2_eq(add_c, x_eq, x_eq)?;
        let qpk = mk_nat_mul(cp.arena_mut(), q, pk);
        let s2_in = prove_add_shuffle4(cp, &na, qpk, r_tm, qpk, r_tm)?;
        let c_qpk = cp.nat_mul_comm(&na, q, pk);
        let swap_sum = cp.app2_eq(add_c, c_qpk, c_qpk)?;
        let dist = cp.nat_mul_distrib_l(&na, pk, pk, q);
        let dist_s = cp.sym(dist)?;
        let pkpk = mk_nat_add(cp.arena_mut(), pk, pk);
        let c_back = cp.nat_mul_comm(&na, pkpk, q);
        let b0pk_u = cp.nat_bit0_unfold(&na, pk);
        let b0pk_s = cp.sym(b0pk_u)?;
        let psk_s = cp.sym(psk_eq)?;
        let pkpk_eq_psk = cp.trans(b0pk_s, psk_s)?;
        let rq = cp.refl(q)?;
        let q_psk = cp.app2_eq(mul_c, rq, pkpk_eq_psk)?;
        let lhs_q = cp.trans_chain(&[swap_sum, dist_s, c_back, q_psk])?;
        let rr_tm = mk_nat_add(cp.arena_mut(), r_tm, r_tm);
        let r_rr = cp.refl(rr_tm)?;
        let s3_in = cp.app2_eq(add_c, lhs_q, r_rr)?;
        let in_eq = cp.trans_chain(&[s1_in, s2_in, s3_in])?;
        let s_in = cp.app_eq(suc_c, in_eq)?; // suc(x+x) = suc(q*psk + (r+r))
        let qpsk_tm = mk_nat_mul(cp.arena_mut(), q, psk);
        let add_sr = cp.nat_add_suc_r(&na, qpsk_tm, rr_tm); // q*psk + suc(r+r) = suc(q*psk + (r+r))
        let add_sr_s = cp.sym(add_sr)?;
        let b1r_u = cp.nat_bit1_unfold(&na, r_tm);
        let b1r_s = cp.sym(b1r_u)?;
        let rqpsk = cp.refl(qpsk_tm)?;
        let s4 = cp.app2_eq(add_c, rqpsk, b1r_s)?;
        let eq_dm = cp.trans_chain(&[b1x_u, s_in, add_sr_s, s4])?;
        let dm = cp.nat_div_mod_unique(&na, b1x, psk, q, b1r, pos_psk, b1r_lt_psk, eq_dm)?;
        let div_eq = cp.conj_l(&l, dm)?;

        let u_lhs = ref_bit_at_unfold(cp, &bv, b1x, sk);
        let u_rhs = ref_bit_at_unfold(cp, &bv, vx, vk);
        let u_rhs_s = cp.sym(u_rhs)?;
        let mod_c = cp.arena_mut().mk_const0(C_NAT_MOD);
        let eq_c = cp.arena_mut().mk_const(holw_core::hol::CONST_EQ, vec![nat]);
        let r2 = cp.refl(two)?;
        let r1 = cp.refl(one)?;
        let m_eq = cp.app2_eq(mod_c, div_eq, r2)?;
        let b_eq = cp.app2_eq(eq_c, m_eq, r1)?;
        cp.trans_chain(&[u_lhs, b_eq, u_rhs_s])
    })?;

    // Define the 8 role_flags bit predicates (`bit0..bit7`) + `rf_has_leak_role`
    let admit_rf_bit = |core: &mut Core, cid: u32, bit_idx: u32| -> Result<(Hash, Hash), CombError> {
        let mk_rhs = move |a: &mut HolArena| -> Result<TermId, CombError> {
            let b8 = ty_bv8(a);
            let vrf = a.mk_fvar(0, b8);
            let rep = mk_bv8_rep(a, vrf);
            let k = mk_unary(a, bit_idx);
            let body = mk_nat_bit_at(a, rep, k);
            Ok(mk_lam(a, 0, b8, body))
        };
        let d = admit_def_const_safe(core, cid, 0, register_constant_time_sigs, mk_rhs)?;
        let u = admit_unfold_safe(
            core,
            cid,
            0,
            d,
            |a| vec![ty_bv8(a)],
            register_constant_time_sigs,
            mk_rhs,
        )?;
        Ok((d, u))
    };

    let (rf_is_mem_def, rf_is_mem_unfold) = admit_rf_bit(core, C_RF_IS_MEM, 0)?;
    let (rf_is_cond_branch_def, rf_is_cond_branch_unfold) = admit_rf_bit(core, C_RF_IS_COND_BRANCH, 1)?;
    let (rf_is_indirect_cf_def, rf_is_indirect_cf_unfold) = admit_rf_bit(core, C_RF_IS_INDIRECT_CF, 2)?;
    let (rf_is_varlat_def, rf_is_varlat_unfold) = admit_rf_bit(core, C_RF_IS_VARLAT, 3)?;
    let (rf_is_syscall_def, rf_is_syscall_unfold) = admit_rf_bit(core, C_RF_IS_SYSCALL, 4)?;
    let (rf_is_trap_def, rf_is_trap_unfold) = admit_rf_bit(core, C_RF_IS_TRAP, 5)?;
    let (rf_reads_flags_def, rf_reads_flags_unfold) = admit_rf_bit(core, C_RF_READS_FLAGS, 6)?;
    let (rf_writes_flags_def, rf_writes_flags_unfold) = admit_rf_bit(core, C_RF_WRITES_FLAGS, 7)?;

    let mk_rf_has_leak_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let b8 = ty_bv8(a);
        let vrf = a.mk_fvar(0, b8);
        let b0 = mk_rf_pred(a, C_RF_IS_MEM, vrf);
        let b1 = mk_rf_pred(a, C_RF_IS_COND_BRANCH, vrf);
        let b2 = mk_rf_pred(a, C_RF_IS_INDIRECT_CF, vrf);
        let b3 = mk_rf_pred(a, C_RF_IS_VARLAT, vrf);
        let b4 = mk_rf_pred(a, C_RF_IS_SYSCALL, vrf);
        let b5 = mk_rf_pred(a, C_RF_IS_TRAP, vrf);
        let o45 = mk_c_or(a, b4, b5);
        let o35 = mk_c_or(a, b3, o45);
        let o25 = mk_c_or(a, b2, o35);
        let o15 = mk_c_or(a, b1, o25);
        let body = mk_c_or(a, b0, o15);
        Ok(mk_lam(a, 0, b8, body))
    };
    let rf_has_leak_role_def = admit_def_const_safe(
        core,
        C_RF_HAS_LEAK_ROLE,
        0,
        register_constant_time_sigs,
        mk_rf_has_leak_rhs,
    )?;
    let rf_has_leak_role_unfold = admit_unfold_safe(
        core,
        C_RF_HAS_LEAK_ROLE,
        0,
        rf_has_leak_role_def,
        |a| vec![ty_bv8(a)],
        register_constant_time_sigs,
        mk_rf_has_leak_rhs,
    )?;

    // ------------------------------------------------------------------------
    // 4. `IsaRow` (`0x3034_0080..008B`)
    // ------------------------------------------------------------------------
    let isa_row_rec = admit_record_def_type(
        core,
        &l,
        TY_ISA_ROW,
        C_ABS_ISA_ROW,
        C_REP_ISA_ROW,
        C_ISA_ROW,
        &[
            C_ISA_OP_ID,
            C_ISA_ENC_PREFIX,
            C_ISA_ENC_FORM_OR_MASK,
            C_ISA_OP_CLASS,
            C_ISA_ROLE_FLAGS,
            C_ISA_SEM_FN,
            C_ISA_IS_CONSTANT_TIME,
        ],
        register_constant_time_sigs,
        isa_row_field_tys,
    )?;
    let mk_isa_row_wf_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let rty = ty_isa_row(a);
        let vr = a.mk_fvar(0, rty);
        let ct = mk_isa_is_ct(a, vr);
        let rf = mk_isa_role_flags(a, vr);
        let has_leak = mk_rf_pred(a, C_RF_HAS_LEAK_ROLE, rf);
        let no_leak = mk_c_not(a, has_leak);
        let body = mk_c_imp(a, ct, no_leak);
        Ok(mk_lam(a, 0, rty, body))
    };
    let isa_row_wf_def =
        admit_def_const_safe(core, C_ISA_ROW_WF, 0, register_constant_time_sigs, mk_isa_row_wf_rhs)?;
    let isa_row_wf_unfold = admit_unfold_safe(
        core,
        C_ISA_ROW_WF,
        0,
        isa_row_wf_def,
        |a| vec![ty_isa_row(a)],
        register_constant_time_sigs,
        mk_isa_row_wf_rhs,
    )?;

    // ------------------------------------------------------------------------
    // 5. `LeakEvent` (`0x3033_0030..0044`) + injectivity & disjointness
    // ------------------------------------------------------------------------
    let leak_event_rec = admit_record_def_type(
        core,
        &l,
        TY_LEAK_EVENT,
        C_ABS_LEAK_EVENT,
        C_REP_LEAK_EVENT,
        C_MK_LEAK_EVENT,
        &[
            C_LEAK_TAG,
            C_LEAK_PC,
            C_LEAK_ARG1,
            C_LEAK_ARG2,
            C_LEAK_OP_ID,
            C_LEAK_WIDTH,
            C_LEAK_IS_WRITE,
        ],
        register_constant_time_sigs,
        leak_event_field_tys,
    )?;

    let mk_leak_branch_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let b64 = ty_bv64(a);
        let vpc = a.mk_fvar(0, b64);
        let vt = a.mk_fvar(1, b64);
        let t0 = mk_unary(a, 0);
        let z64 = mk_bv64_zero(a);
        let z16 = mk_bv16_zero(a);
        let z8 = mk_bv8_zero(a);
        let cf = mk_c_false(a);
        let body = mk_leak_event_raw(a, t0, vpc, vt, z64, z16, z8, cf);
        Ok(mk_lam_many(a, &[(0, b64), (1, b64)], body))
    };
    let leak_branch_def = admit_def_const_safe(
        core,
        C_LEAK_BRANCH,
        0,
        register_constant_time_sigs,
        mk_leak_branch_rhs,
    )?;
    let leak_branch_unfold = admit_unfold_safe(
        core,
        C_LEAK_BRANCH,
        0,
        leak_branch_def,
        |a| vec![ty_bv64(a), ty_bv64(a)],
        register_constant_time_sigs,
        mk_leak_branch_rhs,
    )?;

    let mk_leak_mem_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let b64 = ty_bv64(a);
        let b8 = ty_bv8(a);
        let b = a.ty_bool();
        let vpc = a.mk_fvar(0, b64);
        let vaddr = a.mk_fvar(1, b64);
        let vw = a.mk_fvar(2, b8);
        let vwr = a.mk_fvar(3, b);
        let t1 = mk_unary(a, 1);
        let z64 = mk_bv64_zero(a);
        let z16 = mk_bv16_zero(a);
        let body = mk_leak_event_raw(a, t1, vpc, vaddr, z64, z16, vw, vwr);
        Ok(mk_lam_many(a, &[(0, b64), (1, b64), (2, b8), (3, b)], body))
    };
    let leak_mem_def =
        admit_def_const_safe(core, C_LEAK_MEM, 0, register_constant_time_sigs, mk_leak_mem_rhs)?;
    let leak_mem_unfold = admit_unfold_safe(
        core,
        C_LEAK_MEM,
        0,
        leak_mem_def,
        |a| vec![ty_bv64(a), ty_bv64(a), ty_bv8(a), a.ty_bool()],
        register_constant_time_sigs,
        mk_leak_mem_rhs,
    )?;

    let mk_leak_varlat_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let b64 = ty_bv64(a);
        let b16 = ty_bv16(a);
        let vpc = a.mk_fvar(0, b64);
        let vop = a.mk_fvar(1, b16);
        let vlhs = a.mk_fvar(2, b64);
        let vrhs = a.mk_fvar(3, b64);
        let t2 = mk_unary(a, 2);
        let z8 = mk_bv8_zero(a);
        let cf = mk_c_false(a);
        let body = mk_leak_event_raw(a, t2, vpc, vlhs, vrhs, vop, z8, cf);
        Ok(mk_lam_many(a, &[(0, b64), (1, b16), (2, b64), (3, b64)], body))
    };
    let leak_varlat_def = admit_def_const_safe(
        core,
        C_LEAK_VARLAT,
        0,
        register_constant_time_sigs,
        mk_leak_varlat_rhs,
    )?;
    let leak_varlat_unfold = admit_unfold_safe(
        core,
        C_LEAK_VARLAT,
        0,
        leak_varlat_def,
        |a| vec![ty_bv64(a), ty_bv16(a), ty_bv64(a), ty_bv64(a)],
        register_constant_time_sigs,
        mk_leak_varlat_rhs,
    )?;

    let mk_leak_syscall_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let b64 = ty_bv64(a);
        let vpc = a.mk_fvar(0, b64);
        let vnr = a.mk_fvar(1, b64);
        let t3 = mk_unary(a, 3);
        let z64 = mk_bv64_zero(a);
        let z16 = mk_bv16_zero(a);
        let z8 = mk_bv8_zero(a);
        let cf = mk_c_false(a);
        let body = mk_leak_event_raw(a, t3, vpc, vnr, z64, z16, z8, cf);
        Ok(mk_lam_many(a, &[(0, b64), (1, b64)], body))
    };
    let leak_syscall_def = admit_def_const_safe(
        core,
        C_LEAK_SYSCALL,
        0,
        register_constant_time_sigs,
        mk_leak_syscall_rhs,
    )?;
    let leak_syscall_unfold = admit_unfold_safe(
        core,
        C_LEAK_SYSCALL,
        0,
        leak_syscall_def,
        |a| vec![ty_bv64(a), ty_bv64(a)],
        register_constant_time_sigs,
        mk_leak_syscall_rhs,
    )?;

    let mk_leak_trap_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let b64 = ty_bv64(a);
        let vpc = a.mk_fvar(0, b64);
        let t4 = mk_unary(a, 4);
        let z64 = mk_bv64_zero(a);
        let z16 = mk_bv16_zero(a);
        let z8 = mk_bv8_zero(a);
        let cf = mk_c_false(a);
        let body = mk_leak_event_raw(a, t4, vpc, z64, z64, z16, z8, cf);
        Ok(mk_lam(a, 0, b64, body))
    };
    let leak_trap_def =
        admit_def_const_safe(core, C_LEAK_TRAP, 0, register_constant_time_sigs, mk_leak_trap_rhs)?;
    let leak_trap_unfold = admit_unfold_safe(
        core,
        C_LEAK_TRAP,
        0,
        leak_trap_def,
        |a| vec![ty_bv64(a)],
        register_constant_time_sigs,
        mk_leak_trap_rhs,
    )?;

    // Injectivity of LeakBranch, LeakMem, LeakVarLat, LeakSyscall
    let leak_branch_inj = admit_factored_thm(core, register_constant_time_sigs, |cp| {
        let b64 = ty_bv64(cp.arena_mut());
        let ev = ty_leak_event(cp.arena_mut());
        let ftys = leak_event_field_tys(cp.arena_mut());
        let pc1 = cp.arena_mut().mk_fvar(0, b64);
        let t1 = cp.arena_mut().mk_fvar(1, b64);
        let pc2 = cp.arena_mut().mk_fvar(2, b64);
        let t2 = cp.arena_mut().mk_fvar(3, b64);
        let lb1 = mk_leak_branch(cp.arena_mut(), pc1, t1);
        let lb2 = mk_leak_branch(cp.arena_mut(), pc2, t2);
        let hyp = cp.arena_mut().mk_eq_typed(ev, lb1, lb2);
        let h = cp.assume(hyp);

        let u_s = {
            let v0 = cp.arena_mut().mk_fvar(0, b64);
            let v1 = cp.arena_mut().mk_fvar(1, b64);
            let lhs = mk_leak_branch(cp.arena_mut(), v0, v1);
            let t0 = mk_unary(cp.arena_mut(), 0);
            let z64 = mk_bv64_zero(cp.arena_mut());
            let z16 = mk_bv16_zero(cp.arena_mut());
            let z8 = mk_bv8_zero(cp.arena_mut());
            let cf = mk_c_false(cp.arena_mut());
            let rhs = mk_leak_event_raw(cp.arena_mut(), t0, v0, v1, z64, z16, z8, cf);
            cp.arena_mut().mk_eq_typed(ev, lhs, rhs)
        };
        let u1 = cp.use_lemma(leak_branch_unfold, u_s, vec![], vec![(0, b64, pc1), (1, b64, t1)])?;
        let u2 = cp.use_lemma(leak_branch_unfold, u_s, vec![], vec![(0, b64, pc2), (1, b64, t2)])?;
        let t0 = mk_unary(cp.arena_mut(), 0);
        let z64 = mk_bv64_zero(cp.arena_mut());
        let z16 = mk_bv16_zero(cp.arena_mut());
        let z8 = mk_bv8_zero(cp.arena_mut());
        let cf = mk_c_false(cp.arena_mut());
        let a1 = [t0, pc1, t1, z64, z16, z8, cf];
        let a2 = [t0, pc2, t2, z64, z16, z8, cf];

        let pc_c = cp.arena_mut().mk_const0(C_LEAK_PC);
        let arg1_c = cp.arena_mut().mk_const0(C_LEAK_ARG1);
        let p_pc1 = ref_rec_proj_mk(cp, &leak_event_rec, C_MK_LEAK_EVENT, C_LEAK_PC, &ftys, 1, &a1)?;
        let p_pc2 = ref_rec_proj_mk(cp, &leak_event_rec, C_MK_LEAK_EVENT, C_LEAK_PC, &ftys, 1, &a2)?;
        let eq_pc = {
            let e1 = cp.app_eq(pc_c, u1)?;
            let e1_full = cp.trans(e1, p_pc1)?;
            let e1_s = cp.sym(e1_full)?;
            let e_mid = cp.app_eq(pc_c, h)?;
            let e2 = cp.app_eq(pc_c, u2)?;
            let e2_full = cp.trans(e2, p_pc2)?;
            cp.trans_chain(&[e1_s, e_mid, e2_full])?
        };
        let p_t1 = ref_rec_proj_mk(cp, &leak_event_rec, C_MK_LEAK_EVENT, C_LEAK_ARG1, &ftys, 2, &a1)?;
        let p_t2 = ref_rec_proj_mk(cp, &leak_event_rec, C_MK_LEAK_EVENT, C_LEAK_ARG1, &ftys, 2, &a2)?;
        let eq_t = {
            let e1 = cp.app_eq(arg1_c, u1)?;
            let e1_full = cp.trans(e1, p_t1)?;
            let e1_s = cp.sym(e1_full)?;
            let e_mid = cp.app_eq(arg1_c, h)?;
            let e2 = cp.app_eq(arg1_c, u2)?;
            let e2_full = cp.trans(e2, p_t2)?;
            cp.trans_chain(&[e1_s, e_mid, e2_full])?
        };
        let both = cp.conj(&l, eq_pc, eq_t)?;
        cp.disch(&l, hyp, both)
    })?;

    let leak_mem_inj = admit_factored_thm(core, register_constant_time_sigs, |cp| {
        let b64 = ty_bv64(cp.arena_mut());
        let b8 = ty_bv8(cp.arena_mut());
        let b = cp.arena().ty_bool();
        let ev = ty_leak_event(cp.arena_mut());
        let ftys = leak_event_field_tys(cp.arena_mut());
        let pc1 = cp.arena_mut().mk_fvar(0, b64);
        let ad1 = cp.arena_mut().mk_fvar(1, b64);
        let w1 = cp.arena_mut().mk_fvar(2, b8);
        let wr1 = cp.arena_mut().mk_fvar(3, b);
        let pc2 = cp.arena_mut().mk_fvar(4, b64);
        let ad2 = cp.arena_mut().mk_fvar(5, b64);
        let w2 = cp.arena_mut().mk_fvar(6, b8);
        let wr2 = cp.arena_mut().mk_fvar(7, b);
        let lm1 = mk_leak_mem(cp.arena_mut(), pc1, ad1, w1, wr1);
        let lm2 = mk_leak_mem(cp.arena_mut(), pc2, ad2, w2, wr2);
        let hyp = cp.arena_mut().mk_eq_typed(ev, lm1, lm2);
        let h = cp.assume(hyp);
        let t1 = mk_unary(cp.arena_mut(), 1);
        let z64 = mk_bv64_zero(cp.arena_mut());
        let z16 = mk_bv16_zero(cp.arena_mut());
        let u_s = {
            let v0 = cp.arena_mut().mk_fvar(0, b64);
            let v1 = cp.arena_mut().mk_fvar(1, b64);
            let v2 = cp.arena_mut().mk_fvar(2, b8);
            let v3 = cp.arena_mut().mk_fvar(3, b);
            let lhs = mk_leak_mem(cp.arena_mut(), v0, v1, v2, v3);
            let rhs = mk_leak_event_raw(cp.arena_mut(), t1, v0, v1, z64, z16, v2, v3);
            cp.arena_mut().mk_eq_typed(ev, lhs, rhs)
        };
        let u1 = cp.use_lemma(
            leak_mem_unfold,
            u_s,
            vec![],
            vec![(0, b64, pc1), (1, b64, ad1), (2, b8, w1), (3, b, wr1)],
        )?;
        let u2 = cp.use_lemma(
            leak_mem_unfold,
            u_s,
            vec![],
            vec![(0, b64, pc2), (1, b64, ad2), (2, b8, w2), (3, b, wr2)],
        )?;
        let a1 = [t1, pc1, ad1, z64, z16, w1, wr1];
        let a2 = [t1, pc2, ad2, z64, z16, w2, wr2];
        let proj_eq = |cp: &mut CombProof<'_>, cid: u32, idx: usize| -> Result<Step, CombError> {
            let c = cp.arena_mut().mk_const0(cid);
            let p1 = ref_rec_proj_mk(cp, &leak_event_rec, C_MK_LEAK_EVENT, cid, &ftys, idx, &a1)?;
            let p2 = ref_rec_proj_mk(cp, &leak_event_rec, C_MK_LEAK_EVENT, cid, &ftys, idx, &a2)?;
            let e1 = cp.app_eq(c, u1)?;
            let e1f = cp.trans(e1, p1)?;
            let e1s = cp.sym(e1f)?;
            let em = cp.app_eq(c, h)?;
            let e2 = cp.app_eq(c, u2)?;
            let e2f = cp.trans(e2, p2)?;
            cp.trans_chain(&[e1s, em, e2f])
        };
        let eq_pc = proj_eq(cp, C_LEAK_PC, 1)?;
        let eq_ad = proj_eq(cp, C_LEAK_ARG1, 2)?;
        let eq_w = proj_eq(cp, C_LEAK_WIDTH, 5)?;
        let eq_wr = proj_eq(cp, C_LEAK_IS_WRITE, 6)?;
        let c3 = cp.conj(&l, eq_w, eq_wr)?;
        let c2 = cp.conj(&l, eq_ad, c3)?;
        let c1 = cp.conj(&l, eq_pc, c2)?;
        cp.disch(&l, hyp, c1)
    })?;

    let leak_varlat_inj = admit_factored_thm(core, register_constant_time_sigs, |cp| {
        let b64 = ty_bv64(cp.arena_mut());
        let b16 = ty_bv16(cp.arena_mut());
        let ev = ty_leak_event(cp.arena_mut());
        let ftys = leak_event_field_tys(cp.arena_mut());
        let pc1 = cp.arena_mut().mk_fvar(0, b64);
        let op1 = cp.arena_mut().mk_fvar(1, b16);
        let l1 = cp.arena_mut().mk_fvar(2, b64);
        let r1 = cp.arena_mut().mk_fvar(3, b64);
        let pc2 = cp.arena_mut().mk_fvar(4, b64);
        let op2 = cp.arena_mut().mk_fvar(5, b16);
        let l2 = cp.arena_mut().mk_fvar(6, b64);
        let r2 = cp.arena_mut().mk_fvar(7, b64);
        let lv1 = mk_leak_varlat(cp.arena_mut(), pc1, op1, l1, r1);
        let lv2 = mk_leak_varlat(cp.arena_mut(), pc2, op2, l2, r2);
        let hyp = cp.arena_mut().mk_eq_typed(ev, lv1, lv2);
        let h = cp.assume(hyp);
        let t2 = mk_unary(cp.arena_mut(), 2);
        let z8 = mk_bv8_zero(cp.arena_mut());
        let cf = mk_c_false(cp.arena_mut());
        let u_s = {
            let v0 = cp.arena_mut().mk_fvar(0, b64);
            let v1 = cp.arena_mut().mk_fvar(1, b16);
            let v2 = cp.arena_mut().mk_fvar(2, b64);
            let v3 = cp.arena_mut().mk_fvar(3, b64);
            let lhs = mk_leak_varlat(cp.arena_mut(), v0, v1, v2, v3);
            let rhs = mk_leak_event_raw(cp.arena_mut(), t2, v0, v2, v3, v1, z8, cf);
            cp.arena_mut().mk_eq_typed(ev, lhs, rhs)
        };
        let u1 = cp.use_lemma(
            leak_varlat_unfold,
            u_s,
            vec![],
            vec![(0, b64, pc1), (1, b16, op1), (2, b64, l1), (3, b64, r1)],
        )?;
        let u2 = cp.use_lemma(
            leak_varlat_unfold,
            u_s,
            vec![],
            vec![(0, b64, pc2), (1, b16, op2), (2, b64, l2), (3, b64, r2)],
        )?;
        let a1 = [t2, pc1, l1, r1, op1, z8, cf];
        let a2 = [t2, pc2, l2, r2, op2, z8, cf];
        let proj_eq = |cp: &mut CombProof<'_>, cid: u32, idx: usize| -> Result<Step, CombError> {
            let c = cp.arena_mut().mk_const0(cid);
            let p1 = ref_rec_proj_mk(cp, &leak_event_rec, C_MK_LEAK_EVENT, cid, &ftys, idx, &a1)?;
            let p2 = ref_rec_proj_mk(cp, &leak_event_rec, C_MK_LEAK_EVENT, cid, &ftys, idx, &a2)?;
            let e1 = cp.app_eq(c, u1)?;
            let e1f = cp.trans(e1, p1)?;
            let e1s = cp.sym(e1f)?;
            let em = cp.app_eq(c, h)?;
            let e2 = cp.app_eq(c, u2)?;
            let e2f = cp.trans(e2, p2)?;
            cp.trans_chain(&[e1s, em, e2f])
        };
        let eq_pc = proj_eq(cp, C_LEAK_PC, 1)?;
        let eq_op = proj_eq(cp, C_LEAK_OP_ID, 4)?;
        let eq_l = proj_eq(cp, C_LEAK_ARG1, 2)?;
        let eq_r = proj_eq(cp, C_LEAK_ARG2, 3)?;
        let c3 = cp.conj(&l, eq_l, eq_r)?;
        let c2 = cp.conj(&l, eq_op, c3)?;
        let c1 = cp.conj(&l, eq_pc, c2)?;
        cp.disch(&l, hyp, c1)
    })?;

    let leak_syscall_inj = admit_factored_thm(core, register_constant_time_sigs, |cp| {
        let b64 = ty_bv64(cp.arena_mut());
        let ev = ty_leak_event(cp.arena_mut());
        let ftys = leak_event_field_tys(cp.arena_mut());
        let pc1 = cp.arena_mut().mk_fvar(0, b64);
        let n1 = cp.arena_mut().mk_fvar(1, b64);
        let pc2 = cp.arena_mut().mk_fvar(2, b64);
        let n2 = cp.arena_mut().mk_fvar(3, b64);
        let ls1 = mk_leak_syscall(cp.arena_mut(), pc1, n1);
        let ls2 = mk_leak_syscall(cp.arena_mut(), pc2, n2);
        let hyp = cp.arena_mut().mk_eq_typed(ev, ls1, ls2);
        let h = cp.assume(hyp);
        let t3 = mk_unary(cp.arena_mut(), 3);
        let z64 = mk_bv64_zero(cp.arena_mut());
        let z16 = mk_bv16_zero(cp.arena_mut());
        let z8 = mk_bv8_zero(cp.arena_mut());
        let cf = mk_c_false(cp.arena_mut());
        let u_s = {
            let v0 = cp.arena_mut().mk_fvar(0, b64);
            let v1 = cp.arena_mut().mk_fvar(1, b64);
            let lhs = mk_leak_syscall(cp.arena_mut(), v0, v1);
            let rhs = mk_leak_event_raw(cp.arena_mut(), t3, v0, v1, z64, z16, z8, cf);
            cp.arena_mut().mk_eq_typed(ev, lhs, rhs)
        };
        let u1 = cp.use_lemma(leak_syscall_unfold, u_s, vec![], vec![(0, b64, pc1), (1, b64, n1)])?;
        let u2 = cp.use_lemma(leak_syscall_unfold, u_s, vec![], vec![(0, b64, pc2), (1, b64, n2)])?;
        let a1 = [t3, pc1, n1, z64, z16, z8, cf];
        let a2 = [t3, pc2, n2, z64, z16, z8, cf];
        let proj_eq = |cp: &mut CombProof<'_>, cid: u32, idx: usize| -> Result<Step, CombError> {
            let c = cp.arena_mut().mk_const0(cid);
            let p1 = ref_rec_proj_mk(cp, &leak_event_rec, C_MK_LEAK_EVENT, cid, &ftys, idx, &a1)?;
            let p2 = ref_rec_proj_mk(cp, &leak_event_rec, C_MK_LEAK_EVENT, cid, &ftys, idx, &a2)?;
            let e1 = cp.app_eq(c, u1)?;
            let e1f = cp.trans(e1, p1)?;
            let e1s = cp.sym(e1f)?;
            let em = cp.app_eq(c, h)?;
            let e2 = cp.app_eq(c, u2)?;
            let e2f = cp.trans(e2, p2)?;
            cp.trans_chain(&[e1s, em, e2f])
        };
        let eq_pc = proj_eq(cp, C_LEAK_PC, 1)?;
        let eq_nr = proj_eq(cp, C_LEAK_ARG1, 2)?;
        let both = cp.conj(&l, eq_pc, eq_nr)?;
        cp.disch(&l, hyp, both)
    })?;

    // Disjointness of LeakBranch, LeakMem, LeakVarLat via C_LEAK_TAG (0 vs 1 vs 2)
    let leak_branch_neq_mem = admit_factored_thm(core, register_constant_time_sigs, |cp| {
        let b64 = ty_bv64(cp.arena_mut());
        let b8 = ty_bv8(cp.arena_mut());
        let b = cp.arena().ty_bool();
        let ev = ty_leak_event(cp.arena_mut());
        let ftys = leak_event_field_tys(cp.arena_mut());
        let pc1 = cp.arena_mut().mk_fvar(0, b64);
        let t1 = cp.arena_mut().mk_fvar(1, b64);
        let pc2 = cp.arena_mut().mk_fvar(2, b64);
        let ad2 = cp.arena_mut().mk_fvar(3, b64);
        let w2 = cp.arena_mut().mk_fvar(4, b8);
        let wr2 = cp.arena_mut().mk_fvar(5, b);
        let lb = mk_leak_branch(cp.arena_mut(), pc1, t1);
        let lm = mk_leak_mem(cp.arena_mut(), pc2, ad2, w2, wr2);
        let hyp = cp.arena_mut().mk_eq_typed(ev, lb, lm);
        let h = cp.assume(hyp);
        let tag0 = mk_unary(cp.arena_mut(), 0);
        let tag1 = mk_unary(cp.arena_mut(), 1);
        let z64 = mk_bv64_zero(cp.arena_mut());
        let z16 = mk_bv16_zero(cp.arena_mut());
        let z8 = mk_bv8_zero(cp.arena_mut());
        let cf = mk_c_false(cp.arena_mut());
        let u1_s = {
            let v0 = cp.arena_mut().mk_fvar(0, b64);
            let v1 = cp.arena_mut().mk_fvar(1, b64);
            let lhs = mk_leak_branch(cp.arena_mut(), v0, v1);
            let rhs = mk_leak_event_raw(cp.arena_mut(), tag0, v0, v1, z64, z16, z8, cf);
            cp.arena_mut().mk_eq_typed(ev, lhs, rhs)
        };
        let u2_s = {
            let v0 = cp.arena_mut().mk_fvar(0, b64);
            let v1 = cp.arena_mut().mk_fvar(1, b64);
            let v2 = cp.arena_mut().mk_fvar(2, b8);
            let v3 = cp.arena_mut().mk_fvar(3, b);
            let lhs = mk_leak_mem(cp.arena_mut(), v0, v1, v2, v3);
            let rhs = mk_leak_event_raw(cp.arena_mut(), tag1, v0, v1, z64, z16, v2, v3);
            cp.arena_mut().mk_eq_typed(ev, lhs, rhs)
        };
        let u1 = cp.use_lemma(leak_branch_unfold, u1_s, vec![], vec![(0, b64, pc1), (1, b64, t1)])?;
        let u2 = cp.use_lemma(
            leak_mem_unfold,
            u2_s,
            vec![],
            vec![(0, b64, pc2), (1, b64, ad2), (2, b8, w2), (3, b, wr2)],
        )?;
        let a1 = [tag0, pc1, t1, z64, z16, z8, cf];
        let a2 = [tag1, pc2, ad2, z64, z16, w2, wr2];
        let tag_c = cp.arena_mut().mk_const0(C_LEAK_TAG);
        let p1 = ref_rec_proj_mk(cp, &leak_event_rec, C_MK_LEAK_EVENT, C_LEAK_TAG, &ftys, 0, &a1)?;
        let p2 = ref_rec_proj_mk(cp, &leak_event_rec, C_MK_LEAK_EVENT, C_LEAK_TAG, &ftys, 0, &a2)?;
        let e1 = cp.app_eq(tag_c, u1)?;
        let e1t = cp.trans(e1, p1)?;
        let e1s = cp.sym(e1t)?;
        let em = cp.app_eq(tag_c, h)?;
        let e2 = cp.app_eq(tag_c, u2)?;
        let e2f = cp.trans(e2, p2)?;
        let eq01 = cp.trans_chain(&[e1s, em, e2f])?;
        let neq01 = prove_unary_neq(cp, &nl, 0, 1)?;
        let th_f = cp.not_elim(&l, neq01, eq01)?;
        cp.not_intro(&l, hyp, th_f)
    })?;

    let leak_branch_neq_varlat = admit_factored_thm(core, register_constant_time_sigs, |cp| {
        let b64 = ty_bv64(cp.arena_mut());
        let b16 = ty_bv16(cp.arena_mut());
        let ev = ty_leak_event(cp.arena_mut());
        let ftys = leak_event_field_tys(cp.arena_mut());
        let pc1 = cp.arena_mut().mk_fvar(0, b64);
        let t1 = cp.arena_mut().mk_fvar(1, b64);
        let pc2 = cp.arena_mut().mk_fvar(2, b64);
        let op2 = cp.arena_mut().mk_fvar(3, b16);
        let l2 = cp.arena_mut().mk_fvar(4, b64);
        let r2 = cp.arena_mut().mk_fvar(5, b64);
        let lb = mk_leak_branch(cp.arena_mut(), pc1, t1);
        let lv = mk_leak_varlat(cp.arena_mut(), pc2, op2, l2, r2);
        let hyp = cp.arena_mut().mk_eq_typed(ev, lb, lv);
        let h = cp.assume(hyp);
        let tag0 = mk_unary(cp.arena_mut(), 0);
        let tag2 = mk_unary(cp.arena_mut(), 2);
        let z64 = mk_bv64_zero(cp.arena_mut());
        let z16 = mk_bv16_zero(cp.arena_mut());
        let z8 = mk_bv8_zero(cp.arena_mut());
        let cf = mk_c_false(cp.arena_mut());
        let u1_s = {
            let v0 = cp.arena_mut().mk_fvar(0, b64);
            let v1 = cp.arena_mut().mk_fvar(1, b64);
            let lhs = mk_leak_branch(cp.arena_mut(), v0, v1);
            let rhs = mk_leak_event_raw(cp.arena_mut(), tag0, v0, v1, z64, z16, z8, cf);
            cp.arena_mut().mk_eq_typed(ev, lhs, rhs)
        };
        let u2_s = {
            let v0 = cp.arena_mut().mk_fvar(0, b64);
            let v1 = cp.arena_mut().mk_fvar(1, b16);
            let v2 = cp.arena_mut().mk_fvar(2, b64);
            let v3 = cp.arena_mut().mk_fvar(3, b64);
            let lhs = mk_leak_varlat(cp.arena_mut(), v0, v1, v2, v3);
            let rhs = mk_leak_event_raw(cp.arena_mut(), tag2, v0, v2, v3, v1, z8, cf);
            cp.arena_mut().mk_eq_typed(ev, lhs, rhs)
        };
        let u1 = cp.use_lemma(leak_branch_unfold, u1_s, vec![], vec![(0, b64, pc1), (1, b64, t1)])?;
        let u2 = cp.use_lemma(
            leak_varlat_unfold,
            u2_s,
            vec![],
            vec![(0, b64, pc2), (1, b16, op2), (2, b64, l2), (3, b64, r2)],
        )?;
        let a1 = [tag0, pc1, t1, z64, z16, z8, cf];
        let a2 = [tag2, pc2, l2, r2, op2, z8, cf];
        let tag_c = cp.arena_mut().mk_const0(C_LEAK_TAG);
        let p1 = ref_rec_proj_mk(cp, &leak_event_rec, C_MK_LEAK_EVENT, C_LEAK_TAG, &ftys, 0, &a1)?;
        let p2 = ref_rec_proj_mk(cp, &leak_event_rec, C_MK_LEAK_EVENT, C_LEAK_TAG, &ftys, 0, &a2)?;
        let e1 = cp.app_eq(tag_c, u1)?;
        let e1t = cp.trans(e1, p1)?;
        let e1s = cp.sym(e1t)?;
        let em = cp.app_eq(tag_c, h)?;
        let e2 = cp.app_eq(tag_c, u2)?;
        let e2f = cp.trans(e2, p2)?;
        let eq02 = cp.trans_chain(&[e1s, em, e2f])?;
        let neq02 = prove_unary_neq(cp, &nl, 0, 2)?;
        let th_f = cp.not_elim(&l, neq02, eq02)?;
        cp.not_intro(&l, hyp, th_f)
    })?;

    let leak_mem_neq_varlat = admit_factored_thm(core, register_constant_time_sigs, |cp| {
        let b64 = ty_bv64(cp.arena_mut());
        let b16 = ty_bv16(cp.arena_mut());
        let b8 = ty_bv8(cp.arena_mut());
        let b = cp.arena().ty_bool();
        let ev = ty_leak_event(cp.arena_mut());
        let ftys = leak_event_field_tys(cp.arena_mut());
        let pc1 = cp.arena_mut().mk_fvar(0, b64);
        let ad1 = cp.arena_mut().mk_fvar(1, b64);
        let w1 = cp.arena_mut().mk_fvar(2, b8);
        let wr1 = cp.arena_mut().mk_fvar(3, b);
        let pc2 = cp.arena_mut().mk_fvar(4, b64);
        let op2 = cp.arena_mut().mk_fvar(5, b16);
        let l2 = cp.arena_mut().mk_fvar(6, b64);
        let r2 = cp.arena_mut().mk_fvar(7, b64);
        let lm = mk_leak_mem(cp.arena_mut(), pc1, ad1, w1, wr1);
        let lv = mk_leak_varlat(cp.arena_mut(), pc2, op2, l2, r2);
        let hyp = cp.arena_mut().mk_eq_typed(ev, lm, lv);
        let h = cp.assume(hyp);
        let tag1 = mk_unary(cp.arena_mut(), 1);
        let tag2 = mk_unary(cp.arena_mut(), 2);
        let z64 = mk_bv64_zero(cp.arena_mut());
        let z16 = mk_bv16_zero(cp.arena_mut());
        let z8 = mk_bv8_zero(cp.arena_mut());
        let cf = mk_c_false(cp.arena_mut());
        let u1_s = {
            let v0 = cp.arena_mut().mk_fvar(0, b64);
            let v1 = cp.arena_mut().mk_fvar(1, b64);
            let v2 = cp.arena_mut().mk_fvar(2, b8);
            let v3 = cp.arena_mut().mk_fvar(3, b);
            let lhs = mk_leak_mem(cp.arena_mut(), v0, v1, v2, v3);
            let rhs = mk_leak_event_raw(cp.arena_mut(), tag1, v0, v1, z64, z16, v2, v3);
            cp.arena_mut().mk_eq_typed(ev, lhs, rhs)
        };
        let u2_s = {
            let v0 = cp.arena_mut().mk_fvar(0, b64);
            let v1 = cp.arena_mut().mk_fvar(1, b16);
            let v2 = cp.arena_mut().mk_fvar(2, b64);
            let v3 = cp.arena_mut().mk_fvar(3, b64);
            let lhs = mk_leak_varlat(cp.arena_mut(), v0, v1, v2, v3);
            let rhs = mk_leak_event_raw(cp.arena_mut(), tag2, v0, v2, v3, v1, z8, cf);
            cp.arena_mut().mk_eq_typed(ev, lhs, rhs)
        };
        let u1 = cp.use_lemma(
            leak_mem_unfold,
            u1_s,
            vec![],
            vec![(0, b64, pc1), (1, b64, ad1), (2, b8, w1), (3, b, wr1)],
        )?;
        let u2 = cp.use_lemma(
            leak_varlat_unfold,
            u2_s,
            vec![],
            vec![(0, b64, pc2), (1, b16, op2), (2, b64, l2), (3, b64, r2)],
        )?;
        let a1 = [tag1, pc1, ad1, z64, z16, w1, wr1];
        let a2 = [tag2, pc2, l2, r2, op2, z8, cf];
        let tag_c = cp.arena_mut().mk_const0(C_LEAK_TAG);
        let p1 = ref_rec_proj_mk(cp, &leak_event_rec, C_MK_LEAK_EVENT, C_LEAK_TAG, &ftys, 0, &a1)?;
        let p2 = ref_rec_proj_mk(cp, &leak_event_rec, C_MK_LEAK_EVENT, C_LEAK_TAG, &ftys, 0, &a2)?;
        let e1 = cp.app_eq(tag_c, u1)?;
        let e1t = cp.trans(e1, p1)?;
        let e1s = cp.sym(e1t)?;
        let em = cp.app_eq(tag_c, h)?;
        let e2 = cp.app_eq(tag_c, u2)?;
        let e2f = cp.trans(e2, p2)?;
        let eq12 = cp.trans_chain(&[e1s, em, e2f])?;
        let neq12 = prove_unary_neq(cp, &nl, 1, 2)?;
        let th_f = cp.not_elim(&l, neq12, eq12)?;
        cp.not_intro(&l, hyp, th_f)
    })?;

    // ------------------------------------------------------------------------
    // 6. Machine records (`CtState`, `CtEnv`, `CtInstr`) & `fn_update`
    // ------------------------------------------------------------------------
    let ct_state_rec = admit_record_def_type(
        core,
        &l,
        TY_CT_STATE,
        C_ABS_CT_STATE,
        C_REP_CT_STATE,
        C_MK_CT_STATE,
        &[C_ST_PC, C_ST_REGS, C_ST_FLAGS, C_ST_STACK, C_ST_HEAP],
        register_constant_time_sigs,
        ct_state_field_tys,
    )?;
    let ct_env_rec = admit_record_def_type(
        core,
        &l,
        TY_CT_ENV,
        C_ABS_CT_ENV,
        C_REP_CT_ENV,
        C_MK_CT_ENV,
        &[C_ENV_REGS, C_ENV_FLAGS, C_ENV_STACK, C_ENV_HEAP],
        register_constant_time_sigs,
        ct_env_field_tys,
    )?;
    let ct_instr_rec = admit_record_def_type(
        core,
        &l,
        TY_CT_INSTR,
        C_ABS_CT_INSTR,
        C_REP_CT_INSTR,
        C_MK_CT_INSTR,
        &[
            C_IN_OP,
            C_IN_DST,
            C_IN_SRC1,
            C_IN_SRC2,
            C_IN_IMM,
            C_IN_IS_SELF_ZERO,
            C_IN_IS_STACK,
            C_IN_IS_STORE,
        ],
        register_constant_time_sigs,
        ct_instr_field_tys,
    )?;

    let mk_fn_update_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let tv0 = a.ty_var(0);
        let tv1 = a.ty_var(1);
        let fty = a.ty_fun(tv0, tv1);
        let vf = a.mk_fvar(0, fty);
        let vk = a.mk_fvar(1, tv0);
        let vv = a.mk_fvar(2, tv1);
        let vx = a.mk_fvar(3, tv0);
        let eq = a.mk_eq_typed(tv0, vx, vk);
        let fx = a.mk_app(vf, vx);
        let body = mk_c_cond(a, tv1, eq, vv, fx);
        Ok(mk_lam_many(a, &[(0, fty), (1, tv0), (2, tv1), (3, tv0)], body))
    };
    let fn_update_def =
        admit_def_const_safe(core, C_FN_UPDATE, 2, register_constant_time_sigs, mk_fn_update_rhs)?;
    let fn_update_unfold = admit_unfold_safe(
        core,
        C_FN_UPDATE,
        2,
        fn_update_def,
        |a| {
            let tv0 = a.ty_var(0);
            let tv1 = a.ty_var(1);
            vec![a.ty_fun(tv0, tv1), tv0, tv1, tv0]
        },
        register_constant_time_sigs,
        mk_fn_update_rhs,
    )?;

    // fn_update f k v k = v
    let fn_update_same = admit_factored_thm(core, register_constant_time_sigs, |cp| {
        let tv0 = cp.arena_mut().ty_var(0);
        let tv1 = cp.arena_mut().ty_var(1);
        let fty = cp.arena_mut().ty_fun(tv0, tv1);
        let vf = cp.arena_mut().mk_fvar(0, fty);
        let vk = cp.arena_mut().mk_fvar(1, tv0);
        let vv = cp.arena_mut().mk_fvar(2, tv1);
        let vx = cp.arena_mut().mk_fvar(3, tv0);
        let u_s = {
            let upd = mk_fn_update(cp.arena_mut(), tv0, tv1, vf, vk, vv);
            let lhs = cp.arena_mut().mk_app(upd, vx);
            let eq = cp.arena_mut().mk_eq_typed(tv0, vx, vk);
            let fx = cp.arena_mut().mk_app(vf, vx);
            let rhs = mk_c_cond(cp.arena_mut(), tv1, eq, vv, fx);
            cp.arena_mut().mk_eq_typed(tv1, lhs, rhs)
        };
        let u = cp.use_lemma(fn_update_unfold, u_s, vec![], vec![(3, tv0, vk)])?;
        let rkk = cp.refl(vk)?;
        let rkk_t = cp.eq_to_true(&l, rkk);
        let fk = cp.arena_mut().mk_app(vf, vk);
        let cond_c = cp.arena_mut().mk_const(C_COND, vec![tv1]);
        let rv = cp.refl(vv)?;
        let rfk = cp.refl(fk)?;
        let e1 = cp.app_many_eq(cond_c, &[rkk_t, rv, rfk])?;
        let e2 = cp.cond_true(&l, tv1, vv, fk)?;
        cp.trans_chain(&[u, e1, e2])
    })?;

    // ¬(x = k) ==> fn_update f k v x = f x
    let fn_update_diff = admit_factored_thm(core, register_constant_time_sigs, |cp| {
        let tv0 = cp.arena_mut().ty_var(0);
        let tv1 = cp.arena_mut().ty_var(1);
        let fty = cp.arena_mut().ty_fun(tv0, tv1);
        let vf = cp.arena_mut().mk_fvar(0, fty);
        let vk = cp.arena_mut().mk_fvar(1, tv0);
        let vv = cp.arena_mut().mk_fvar(2, tv1);
        let vx = cp.arena_mut().mk_fvar(3, tv0);
        let eq_xk = cp.arena_mut().mk_eq_typed(tv0, vx, vk);
        let hyp = mk_c_not(cp.arena_mut(), eq_xk);
        let h = cp.assume(hyp);
        let u_s = {
            let upd = mk_fn_update(cp.arena_mut(), tv0, tv1, vf, vk, vv);
            let lhs = cp.arena_mut().mk_app(upd, vx);
            let fx = cp.arena_mut().mk_app(vf, vx);
            let rhs = mk_c_cond(cp.arena_mut(), tv1, eq_xk, vv, fx);
            cp.arena_mut().mk_eq_typed(tv1, lhs, rhs)
        };
        let u = cp.ref_thm(fn_update_unfold, u_s);
        let eq_f = cp.not_to_eq_false(&l, h)?;
        let fx = cp.arena_mut().mk_app(vf, vx);
        let cond_c = cp.arena_mut().mk_const(C_COND, vec![tv1]);
        let rv = cp.refl(vv)?;
        let rfx = cp.refl(fx)?;
        let e1 = cp.app_many_eq(cond_c, &[eq_f, rv, rfx])?;
        let e2 = cp.cond_false(&l, tv1, vv, fx)?;
        let res = cp.trans_chain(&[u, e1, e2])?;
        cp.disch(&l, hyp, res)
    })?;

    // ------------------------------------------------------------------------
    // 7. Semantics, `low_equiv`, `ct_env_le`, `ct_step_*`, `ct_exec`, `leak_trace`,
    //    `ConstantTimeSecrets`, `ct_taint_check`, `ct_repeat`, `ct_call_prog`
    // ------------------------------------------------------------------------
    let mk_alu_sem_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let b16 = ty_bv16(a);
        let b64 = ty_bv64(a);
        let b = a.ty_bool();
        let nat = ty_nat(a);
        let vop = a.mk_fvar(0, b16);
        let v1 = a.mk_fvar(1, b64);
        let v2 = a.mk_fvar(2, b64);
        let vfl = a.mk_fvar(3, b);
        let vimm = a.mk_fvar(4, nat);
        let u0 = mk_unary(a, OP_ADD);
        let op0 = mk_bv16_of_nat(a, u0);
        let u1 = mk_unary(a, OP_SUB);
        let op1 = mk_bv16_of_nat(a, u1);
        let u2 = mk_unary(a, OP_XOR);
        let op2 = mk_bv16_of_nat(a, u2);
        let u3 = mk_unary(a, OP_ROR);
        let op3 = mk_bv16_of_nat(a, u3);
        let u5 = mk_unary(a, OP_CMOV);
        let op5 = mk_bv16_of_nat(a, u5);
        let sh = mk_bv64_of_nat(a, vimm);
        let n64 = mk_nat_numeral(a, 64);
        let w64 = mk_bv64_of_nat(a, n64);
        let lsh = mk_bv64_sub(a, w64, sh);
        let shr_v = mk_bv64_shru(a, v1, sh);
        let shl_v = mk_bv64_shl(a, v1, lsh);
        let ror_v = mk_bv64_or(a, shr_v, shl_v);
        let cmov_v = mk_c_cond(a, b64, vfl, v1, v2);
        let e5 = a.mk_eq_typed(b16, vop, op5);
        let c5 = mk_c_cond(a, b64, e5, cmov_v, v1);
        let e3 = a.mk_eq_typed(b16, vop, op3);
        let c3 = mk_c_cond(a, b64, e3, ror_v, c5);
        let e2 = a.mk_eq_typed(b16, vop, op2);
        let xor_v = mk_bv64_xor(a, v1, v2);
        let c2 = mk_c_cond(a, b64, e2, xor_v, c3);
        let e1 = a.mk_eq_typed(b16, vop, op1);
        let sub_v = mk_bv64_sub(a, v1, v2);
        let c1 = mk_c_cond(a, b64, e1, sub_v, c2);
        let e0 = a.mk_eq_typed(b16, vop, op0);
        let add_v = mk_bv64_add(a, v1, v2);
        let body = mk_c_cond(a, b64, e0, add_v, c1);
        Ok(mk_lam_many(
            a,
            &[(0, b16), (1, b64), (2, b64), (3, b), (4, nat)],
            body,
        ))
    };
    let alu_sem_def =
        admit_def_const_safe(core, C_ALU_SEM, 0, register_constant_time_sigs, mk_alu_sem_rhs)?;
    let alu_sem_unfold = admit_unfold_safe(
        core,
        C_ALU_SEM,
        0,
        alu_sem_def,
        |a| vec![ty_bv16(a), ty_bv64(a), ty_bv64(a), a.ty_bool(), ty_nat(a)],
        register_constant_time_sigs,
        mk_alu_sem_rhs,
    )?;

    let mk_flags_sem_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let b16 = ty_bv16(a);
        let b64 = ty_bv64(a);
        let nat = ty_nat(a);
        let v1 = a.mk_fvar(1, b64);
        let v2 = a.mk_fvar(2, b64);
        let body = a.mk_eq_typed(b64, v1, v2);
        Ok(mk_lam_many(a, &[(0, b16), (1, b64), (2, b64), (3, nat)], body))
    };
    let flags_sem_def =
        admit_def_const_safe(core, C_FLAGS_SEM, 0, register_constant_time_sigs, mk_flags_sem_rhs)?;
    let flags_sem_unfold = admit_unfold_safe(
        core,
        C_FLAGS_SEM,
        0,
        flags_sem_def,
        |a| vec![ty_bv16(a), ty_bv64(a), ty_bv64(a), ty_nat(a)],
        register_constant_time_sigs,
        mk_flags_sem_rhs,
    )?;

    let mk_low_equiv_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let b = a.ty_bool();
        let b64 = ty_bv64(a);
        let lbl = ty_label(a);
        let heap_ty = a.ty_fun(b64, b64);
        let env_ty = ty_ct_env(a);
        let st_ty = ty_ct_state(a);
        let ve = a.mk_fvar(0, env_ty);
        let vs1 = a.mk_fvar(1, st_ty);
        let vs2 = a.mk_fvar(2, st_ty);
        let vr = a.mk_fvar(3, nat);
        let voff = a.mk_fvar(4, nat);
        let pub_c = mk_lbl_public(a);

        let pc1 = mk_st_pc(a, vs1);
        let pc2 = mk_st_pc(a, vs2);
        let pc_eq = a.mk_eq_typed(nat, pc1, pc2);

        let er = mk_env_regs(a, ve);
        let er_r = a.mk_app(er, vr);
        let r1 = mk_st_regs(a, vs1);
        let r1_r = a.mk_app(r1, vr);
        let r2 = mk_st_regs(a, vs2);
        let r2_r = a.mk_app(r2, vr);
        let r_hyp = a.mk_eq_typed(lbl, er_r, pub_c);
        let r_con = a.mk_eq_typed(b64, r1_r, r2_r);
        let r_imp = mk_c_imp(a, r_hyp, r_con);
        let regs_eq = mk_c_forall(a, 3, nat, r_imp);

        let ef = mk_env_flags(a, ve);
        let f1 = mk_st_flags(a, vs1);
        let f2 = mk_st_flags(a, vs2);
        let f_hyp = a.mk_eq_typed(lbl, ef, pub_c);
        let f_con = a.mk_eq_typed(b, f1, f2);
        let fl_eq = mk_c_imp(a, f_hyp, f_con);

        let es = mk_env_stack(a, ve);
        let es_o = a.mk_app(es, voff);
        let k1 = mk_st_stack(a, vs1);
        let k1_o = a.mk_app(k1, voff);
        let k2 = mk_st_stack(a, vs2);
        let k2_o = a.mk_app(k2, voff);
        let s_hyp = a.mk_eq_typed(lbl, es_o, pub_c);
        let s_con = a.mk_eq_typed(b64, k1_o, k2_o);
        let s_imp = mk_c_imp(a, s_hyp, s_con);
        let stk_eq = mk_c_forall(a, 4, nat, s_imp);

        let eh = mk_env_heap(a, ve);
        let h1 = mk_st_heap(a, vs1);
        let h2 = mk_st_heap(a, vs2);
        let h_hyp = a.mk_eq_typed(lbl, eh, pub_c);
        let h_con = a.mk_eq_typed(heap_ty, h1, h2);
        let hp_eq = mk_c_imp(a, h_hyp, h_con);

        let c4 = mk_c_and(a, stk_eq, hp_eq);
        let c3 = mk_c_and(a, fl_eq, c4);
        let c2 = mk_c_and(a, regs_eq, c3);
        let body = mk_c_and(a, pc_eq, c2);
        Ok(mk_lam_many(a, &[(0, env_ty), (1, st_ty), (2, st_ty)], body))
    };
    let low_equiv_def =
        admit_def_const_safe(core, C_LOW_EQUIV, 0, register_constant_time_sigs, mk_low_equiv_rhs)?;
    let low_equiv_unfold = admit_unfold_safe(
        core,
        C_LOW_EQUIV,
        0,
        low_equiv_def,
        |a| vec![ty_ct_env(a), ty_ct_state(a), ty_ct_state(a)],
        register_constant_time_sigs,
        mk_low_equiv_rhs,
    )?;

    let mk_ct_env_le_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let lbl = ty_label(a);
        let env_ty = ty_ct_env(a);
        let ve1 = a.mk_fvar(0, env_ty);
        let ve2 = a.mk_fvar(1, env_ty);
        let vr = a.mk_fvar(2, nat);
        let voff = a.mk_fvar(3, nat);
        let pub_c = mk_lbl_public(a);

        let er2 = mk_env_regs(a, ve2);
        let er2_r = a.mk_app(er2, vr);
        let er1 = mk_env_regs(a, ve1);
        let er1_r = a.mk_app(er1, vr);
        let r_h = a.mk_eq_typed(lbl, er2_r, pub_c);
        let r_c = a.mk_eq_typed(lbl, er1_r, pub_c);
        let r_i = mk_c_imp(a, r_h, r_c);
        let r_imp = mk_c_forall(a, 2, nat, r_i);

        let ef2 = mk_env_flags(a, ve2);
        let ef1 = mk_env_flags(a, ve1);
        let f_h = a.mk_eq_typed(lbl, ef2, pub_c);
        let f_c = a.mk_eq_typed(lbl, ef1, pub_c);
        let f_imp = mk_c_imp(a, f_h, f_c);

        let es2 = mk_env_stack(a, ve2);
        let es2_o = a.mk_app(es2, voff);
        let es1 = mk_env_stack(a, ve1);
        let es1_o = a.mk_app(es1, voff);
        let s_h = a.mk_eq_typed(lbl, es2_o, pub_c);
        let s_c = a.mk_eq_typed(lbl, es1_o, pub_c);
        let s_i = mk_c_imp(a, s_h, s_c);
        let s_imp = mk_c_forall(a, 3, nat, s_i);

        let eh2 = mk_env_heap(a, ve2);
        let eh1 = mk_env_heap(a, ve1);
        let h_h = a.mk_eq_typed(lbl, eh2, pub_c);
        let h_c = a.mk_eq_typed(lbl, eh1, pub_c);
        let h_imp = mk_c_imp(a, h_h, h_c);

        let c3 = mk_c_and(a, s_imp, h_imp);
        let c2 = mk_c_and(a, f_imp, c3);
        let body = mk_c_and(a, r_imp, c2);
        Ok(mk_lam_many(a, &[(0, env_ty), (1, env_ty)], body))
    };
    let ct_env_le_def =
        admit_def_const_safe(core, C_CT_ENV_LE, 0, register_constant_time_sigs, mk_ct_env_le_rhs)?;
    let ct_env_le_unfold = admit_unfold_safe(
        core,
        C_CT_ENV_LE,
        0,
        ct_env_le_def,
        |a| vec![ty_ct_env(a), ty_ct_env(a)],
        register_constant_time_sigs,
        mk_ct_env_le_rhs,
    )?;

    // Helper: unfold low_equiv / ct_env_le
    let ref_low_equiv_unfold = |cp: &mut CombProof<'_>, e: TermId, s1: TermId, s2: TermId| -> Result<Step, CombError> {
        let b = cp.arena().ty_bool();
        let env_ty = ty_ct_env(cp.arena_mut());
        let st_ty = ty_ct_state(cp.arena_mut());
        let ve = cp.arena_mut().mk_fvar(0, env_ty);
        let vs1 = cp.arena_mut().mk_fvar(1, st_ty);
        let vs2 = cp.arena_mut().mk_fvar(2, st_ty);
        let lhs = mk_low_equiv(cp.arena_mut(), ve, vs1, vs2);
        let rhs_lam = mk_low_equiv_rhs(cp.arena_mut())?;
        let app = mk_app3(cp.arena_mut(), rhs_lam, ve, vs1, vs2);
        let b_eq = cp.beta_normalize_eq(app)?;
        let (_, _, rhs) = cp.arena().dest_eq(b_eq.concl)?;
        let schema = cp.arena_mut().mk_eq_typed(b, lhs, rhs);
        let r = cp.ref_thm(low_equiv_unfold, schema);
        Ok(cp.inst_term(r, vec![(0, env_ty, e), (1, st_ty, s1), (2, st_ty, s2)]))
    };

    let ref_ct_env_le_unfold = |cp: &mut CombProof<'_>, e1: TermId, e2: TermId| -> Result<Step, CombError> {
        let b = cp.arena().ty_bool();
        let env_ty = ty_ct_env(cp.arena_mut());
        let ve1 = cp.arena_mut().mk_fvar(0, env_ty);
        let ve2 = cp.arena_mut().mk_fvar(1, env_ty);
        let lhs = mk_ct_env_le(cp.arena_mut(), ve1, ve2);
        let rhs_lam = mk_ct_env_le_rhs(cp.arena_mut())?;
        let app = mk_app2(cp.arena_mut(), rhs_lam, ve1, ve2);
        let b_eq = cp.beta_normalize_eq(app)?;
        let (_, _, rhs) = cp.arena().dest_eq(b_eq.concl)?;
        let schema = cp.arena_mut().mk_eq_typed(b, lhs, rhs);
        let r = cp.ref_thm(ct_env_le_unfold, schema);
        Ok(cp.inst_term(r, vec![(0, env_ty, e1), (1, env_ty, e2)]))
    };

    // ct_env_le_refl: ct_env_le e e
    let ct_env_le_refl = admit_factored_thm(core, register_constant_time_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let lbl = ty_label(cp.arena_mut());
        let env_ty = ty_ct_env(cp.arena_mut());
        let ve = cp.arena_mut().mk_fvar(0, env_ty);
        let vr = cp.arena_mut().mk_fvar(2, nat);
        let voff = cp.arena_mut().mk_fvar(3, nat);
        let pub_c = mk_lbl_public(cp.arena_mut());
        let u = ref_ct_env_le_unfold(cp, ve, ve)?;

        let er = mk_env_regs(cp.arena_mut(), ve);
        let er_r = cp.arena_mut().mk_app(er, vr);
        let hr_tm = cp.arena_mut().mk_eq_typed(lbl, er_r, pub_c);
        let hr = cp.assume(hr_tm);
        let r_d = cp.disch(&l, hr_tm, hr)?;
        let r_imp = cp.forall_intro(&l, 2, nat, r_d)?;

        let ef = mk_env_flags(cp.arena_mut(), ve);
        let hf_tm = cp.arena_mut().mk_eq_typed(lbl, ef, pub_c);
        let hf = cp.assume(hf_tm);
        let f_imp = cp.disch(&l, hf_tm, hf)?;

        let es = mk_env_stack(cp.arena_mut(), ve);
        let es_o = cp.arena_mut().mk_app(es, voff);
        let hs_tm = cp.arena_mut().mk_eq_typed(lbl, es_o, pub_c);
        let hs = cp.assume(hs_tm);
        let s_d = cp.disch(&l, hs_tm, hs)?;
        let s_imp = cp.forall_intro(&l, 3, nat, s_d)?;

        let eh = mk_env_heap(cp.arena_mut(), ve);
        let hh_tm = cp.arena_mut().mk_eq_typed(lbl, eh, pub_c);
        let hh = cp.assume(hh_tm);
        let h_imp = cp.disch(&l, hh_tm, hh)?;

        let c3 = cp.conj(&l, s_imp, h_imp)?;
        let c2 = cp.conj(&l, f_imp, c3)?;
        let body = cp.conj(&l, r_imp, c2)?;
        cp.eq_mp_rev(u, body)
    })?;

    // low_equiv_weaken: ct_env_le e1 e2 ==> low_equiv e1 s1 s2 ==> low_equiv e2 s1 s2
    let low_equiv_weaken = admit_factored_thm(core, register_constant_time_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let lbl = ty_label(cp.arena_mut());
        let env_ty = ty_ct_env(cp.arena_mut());
        let st_ty = ty_ct_state(cp.arena_mut());
        let ve1 = cp.arena_mut().mk_fvar(0, env_ty);
        let ve2 = cp.arena_mut().mk_fvar(1, env_ty);
        let vs1 = cp.arena_mut().mk_fvar(2, st_ty);
        let vs2 = cp.arena_mut().mk_fvar(3, st_ty);
        let vr = cp.arena_mut().mk_fvar(4, nat);
        let voff = cp.arena_mut().mk_fvar(5, nat);
        let pub_c = mk_lbl_public(cp.arena_mut());

        let h_ele_tm = mk_ct_env_le(cp.arena_mut(), ve1, ve2);
        let h_leq_tm = mk_low_equiv(cp.arena_mut(), ve1, vs1, vs2);
        let h_ele = cp.assume(h_ele_tm);
        let h_leq = cp.assume(h_leq_tm);

        let u_ele = ref_ct_env_le_unfold(cp, ve1, ve2)?;
        let ele_b = cp.eq_mp(u_ele, h_ele)?;
        let er_le = cp.conj_l(&l, ele_b)?;
        let ele_r1 = cp.conj_r(&l, ele_b)?;
        let ef_le = cp.conj_l(&l, ele_r1)?;
        let ele_r2 = cp.conj_r(&l, ele_r1)?;
        let es_le = cp.conj_l(&l, ele_r2)?;
        let eh_le = cp.conj_r(&l, ele_r2)?;

        let u_leq1 = ref_low_equiv_unfold(cp, ve1, vs1, vs2)?;
        let leq1_b = cp.eq_mp(u_leq1, h_leq)?;
        let pc_eq = cp.conj_l(&l, leq1_b)?;
        let l_r1 = cp.conj_r(&l, leq1_b)?;
        let regs_1 = cp.conj_l(&l, l_r1)?;
        let l_r2 = cp.conj_r(&l, l_r1)?;
        let fl_1 = cp.conj_l(&l, l_r2)?;
        let l_r3 = cp.conj_r(&l, l_r2)?;
        let stk_1 = cp.conj_l(&l, l_r3)?;
        let hp_1 = cp.conj_r(&l, l_r3)?;

        let regs_2 = {
            let er2 = mk_env_regs(cp.arena_mut(), ve2);
            let er2_r = cp.arena_mut().mk_app(er2, vr);
            let hr2_tm = cp.arena_mut().mk_eq_typed(lbl, er2_r, pub_c);
            let hr2 = cp.assume(hr2_tm);
            let imp_le = cp.forall_elim(&l, er_le, vr)?;
            let hr1 = cp.mp(&l, imp_le, hr2)?;
            let imp_eq = cp.forall_elim(&l, regs_1, vr)?;
            let eq_r = cp.mp(&l, imp_eq, hr1)?;
            let rd = cp.disch(&l, hr2_tm, eq_r)?;
            cp.forall_intro(&l, 4, nat, rd)?
        };
        let fl_2 = {
            let ef2 = mk_env_flags(cp.arena_mut(), ve2);
            let hf2_tm = cp.arena_mut().mk_eq_typed(lbl, ef2, pub_c);
            let hf2 = cp.assume(hf2_tm);
            let hf1 = cp.mp(&l, ef_le, hf2)?;
            let eq_f = cp.mp(&l, fl_1, hf1)?;
            cp.disch(&l, hf2_tm, eq_f)?
        };
        let stk_2 = {
            let es2 = mk_env_stack(cp.arena_mut(), ve2);
            let es2_o = cp.arena_mut().mk_app(es2, voff);
            let hs2_tm = cp.arena_mut().mk_eq_typed(lbl, es2_o, pub_c);
            let hs2 = cp.assume(hs2_tm);
            let imp_le = cp.forall_elim(&l, es_le, voff)?;
            let hs1 = cp.mp(&l, imp_le, hs2)?;
            let imp_eq = cp.forall_elim(&l, stk_1, voff)?;
            let eq_s = cp.mp(&l, imp_eq, hs1)?;
            let sd = cp.disch(&l, hs2_tm, eq_s)?;
            cp.forall_intro(&l, 5, nat, sd)?
        };
        let hp_2 = {
            let eh2 = mk_env_heap(cp.arena_mut(), ve2);
            let hh2_tm = cp.arena_mut().mk_eq_typed(lbl, eh2, pub_c);
            let hh2 = cp.assume(hh2_tm);
            let hh1 = cp.mp(&l, eh_le, hh2)?;
            let eq_h = cp.mp(&l, hp_1, hh1)?;
            cp.disch(&l, hh2_tm, eq_h)?
        };

        let c4 = cp.conj(&l, stk_2, hp_2)?;
        let c3 = cp.conj(&l, fl_2, c4)?;
        let c2 = cp.conj(&l, regs_2, c3)?;
        let body = cp.conj(&l, pc_eq, c2)?;
        let u_leq2 = ref_low_equiv_unfold(cp, ve2, vs1, vs2)?;
        let leq2 = cp.eq_mp_rev(u_leq2, body)?;
        let i2 = cp.disch(&l, h_leq_tm, leq2)?;
        cp.disch(&l, h_ele_tm, i2)
    })?;

    // ct_step_leak_nonmem(row, instr, pc, v1, v2, fl_used) : Option LeakEvent
    let mk_ct_step_leak_nonmem_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let rty = ty_isa_row(a);
        let ity = ty_ct_instr(a);
        let nat = ty_nat(a);
        let b64 = ty_bv64(a);
        let b = a.ty_bool();
        let ev = ty_leak_event(a);
        let opt_ev = ty_option(a, ev);

        let vrow = a.mk_fvar(0, rty);
        let vin = a.mk_fvar(1, ity);
        let vpc = a.mk_fvar(2, nat);
        let vv1 = a.mk_fvar(3, b64);
        let vv2 = a.mk_fvar(4, b64);
        let vfl = a.mk_fvar(5, b);

        let rf = mk_isa_role_flags(a, vrow);
        let pc64 = mk_bv64_of_nat(a, vpc);
        let z64 = mk_bv64_zero(a);
        let v1_eq_z = a.mk_eq_typed(b64, vv1, z64);
        let v1_nz = mk_c_not(a, v1_eq_z);
        let r_fl = mk_rf_pred(a, C_RF_READS_FLAGS, rf);
        let taken = mk_c_cond(a, b, r_fl, vfl, v1_nz);
        let imm = mk_in_imm(a, vin);
        let imm64 = mk_bv64_of_nat(a, imm);
        let spc = mk_nat_suc(a, vpc);
        let spc64 = mk_bv64_of_nat(a, spc);
        let target = mk_c_cond(a, b64, taken, imm64, spc64);

        let lb = mk_leak_branch(a, pc64, target);
        let ev_br = mk_some(a, ev, lb);
        let lind = mk_leak_branch(a, pc64, vv1);
        let ev_ind = mk_some(a, ev, lind);
        let opid = mk_isa_op_id(a, vrow);
        let lvl = mk_leak_varlat(a, pc64, opid, vv1, vv2);
        let ev_vl = mk_some(a, ev, lvl);
        let lsys = mk_leak_syscall(a, pc64, vv1);
        let ev_sys = mk_some(a, ev, lsys);
        let ltr = mk_leak_trap(a, pc64);
        let ev_tr = mk_some(a, ev, ltr);

        let p_sys = mk_rf_pred(a, C_RF_IS_SYSCALL, rf);
        let c_sys = mk_c_cond(a, opt_ev, p_sys, ev_sys, ev_tr);
        let p_vl = mk_rf_pred(a, C_RF_IS_VARLAT, rf);
        let c_vl = mk_c_cond(a, opt_ev, p_vl, ev_vl, c_sys);
        let p_ind = mk_rf_pred(a, C_RF_IS_INDIRECT_CF, rf);
        let c_ind = mk_c_cond(a, opt_ev, p_ind, ev_ind, c_vl);
        let p_br = mk_rf_pred(a, C_RF_IS_COND_BRANCH, rf);
        let body = mk_c_cond(a, opt_ev, p_br, ev_br, c_ind);
        Ok(mk_lam_many(
            a,
            &[(0, rty), (1, ity), (2, nat), (3, b64), (4, b64), (5, b)],
            body,
        ))
    };
    let ct_step_leak_nonmem_def = admit_def_const_safe(
        core,
        C_CT_STEP_LEAK_NONMEM,
        0,
        register_constant_time_sigs,
        mk_ct_step_leak_nonmem_rhs,
    )?;
    let ct_step_leak_nonmem_unfold = admit_unfold_safe(
        core,
        C_CT_STEP_LEAK_NONMEM,
        0,
        ct_step_leak_nonmem_def,
        |a| vec![ty_isa_row(a), ty_ct_instr(a), ty_nat(a), ty_bv64(a), ty_bv64(a), a.ty_bool()],
        register_constant_time_sigs,
        mk_ct_step_leak_nonmem_rhs,
    )?;

    // ct_step_pc_nonmem(row, instr, pc, v1, fl_used) : Nat
    let mk_ct_step_pc_nonmem_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let rty = ty_isa_row(a);
        let ity = ty_ct_instr(a);
        let nat = ty_nat(a);
        let b64 = ty_bv64(a);
        let b = a.ty_bool();

        let vrow = a.mk_fvar(0, rty);
        let vin = a.mk_fvar(1, ity);
        let vpc = a.mk_fvar(2, nat);
        let vv1 = a.mk_fvar(3, b64);
        let vfl = a.mk_fvar(4, b);

        let rf = mk_isa_role_flags(a, vrow);
        let z64 = mk_bv64_zero(a);
        let v1_eq_z = a.mk_eq_typed(b64, vv1, z64);
        let v1_nz = mk_c_not(a, v1_eq_z);
        let r_fl = mk_rf_pred(a, C_RF_READS_FLAGS, rf);
        let taken = mk_c_cond(a, b, r_fl, vfl, v1_nz);
        let spc = mk_nat_suc(a, vpc);
        let imm = mk_in_imm(a, vin);
        let pc_br = mk_c_cond(a, nat, taken, imm, spc);
        let pc_ind = mk_bv64_rep(a, vv1);
        let p_vl = mk_rf_pred(a, C_RF_IS_VARLAT, rf);
        let p_sys = mk_rf_pred(a, C_RF_IS_SYSCALL, rf);
        let is_vl_or_sys = mk_c_or(a, p_vl, p_sys);
        let c_vs = mk_c_cond(a, nat, is_vl_or_sys, spc, vpc);
        let p_ind = mk_rf_pred(a, C_RF_IS_INDIRECT_CF, rf);
        let c_ind = mk_c_cond(a, nat, p_ind, pc_ind, c_vs);
        let p_br = mk_rf_pred(a, C_RF_IS_COND_BRANCH, rf);
        let body = mk_c_cond(a, nat, p_br, pc_br, c_ind);
        Ok(mk_lam_many(a, &[(0, rty), (1, ity), (2, nat), (3, b64), (4, b)], body))
    };
    let ct_step_pc_nonmem_def = admit_def_const_safe(
        core,
        C_CT_STEP_PC_NONMEM,
        0,
        register_constant_time_sigs,
        mk_ct_step_pc_nonmem_rhs,
    )?;
    let ct_step_pc_nonmem_unfold = admit_unfold_safe(
        core,
        C_CT_STEP_PC_NONMEM,
        0,
        ct_step_pc_nonmem_def,
        |a| vec![ty_isa_row(a), ty_ct_instr(a), ty_nat(a), ty_bv64(a), a.ty_bool()],
        register_constant_time_sigs,
        mk_ct_step_pc_nonmem_rhs,
    )?;

    // ct_step_state(isa, instr, s) : CtState
    let mk_ct_step_state_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let b = a.ty_bool();
        let b64 = ty_bv64(a);
        let isa_ty = ty_isa_table(a);
        let ity = ty_ct_instr(a);
        let st_ty = ty_ct_state(a);
        let reg_ty = a.ty_fun(nat, b64);

        let visa = a.mk_fvar(0, isa_ty);
        let vin = a.mk_fvar(1, ity);
        let vs = a.mk_fvar(2, st_ty);

        let op_i = mk_in_op(a, vin);
        let row = a.mk_app(visa, op_i);
        let rf = mk_isa_role_flags(a, row);
        let ct = mk_isa_is_ct(a, row);
        let sem = mk_isa_sem_fn(a, row);

        let pc = mk_st_pc(a, vs);
        let spc = mk_nat_suc(a, pc);
        let regs = mk_st_regs(a, vs);
        let fl = mk_st_flags(a, vs);
        let stk = mk_st_stack(a, vs);
        let hp = mk_st_heap(a, vs);

        let dst = mk_in_dst(a, vin);
        let s1 = mk_in_src1(a, vin);
        let s2 = mk_in_src2(a, vin);
        let imm = mk_in_imm(a, vin);
        let v1 = a.mk_app(regs, s1);
        let v2 = a.mk_app(regs, s2);
        let cf = mk_c_false(a);
        let p_rfl = mk_rf_pred(a, C_RF_READS_FLAGS, rf);
        let fl_used = mk_c_cond(a, b, p_rfl, fl, cf);

        // Case 1: is_constant_time = true
        let is_sz = mk_in_is_self_zero(a, vin);
        let s12_eq = a.mk_eq_typed(nat, s1, s2);
        let self_zero = mk_c_and(a, is_sz, s12_eq);
        let alu_v = mk_alu_sem(a, sem, v1, v2, fl_used, imm);
        let z64 = mk_bv64_zero(a);
        let dst_v = mk_c_cond(a, b64, self_zero, z64, alu_v);
        let regs_ct = mk_fn_update(a, nat, b64, regs, dst, dst_v);
        let p_wfl = mk_rf_pred(a, C_RF_WRITES_FLAGS, rf);
        let fl_sem_v = mk_flags_sem(a, sem, v1, v2, imm);
        let fl_ct = mk_c_cond(a, b, p_wfl, fl_sem_v, fl);
        let st_ct = mk_ct_state(a, spc, regs_ct, fl_ct, stk, hp);

        // Case 2: is_mem = true
        let stk_upd = mk_fn_update(a, nat, b64, stk, imm, v2);
        let stk_st = mk_ct_state(a, spc, regs, fl, stk_upd, hp);
        let stk_imm = a.mk_app(stk, imm);
        let regs_stk_ld = mk_fn_update(a, nat, b64, regs, dst, stk_imm);
        let stk_ld = mk_ct_state(a, spc, regs_stk_ld, fl, stk, hp);
        let is_st = mk_in_is_store(a, vin);
        let st_stk = mk_c_cond(a, st_ty, is_st, stk_st, stk_ld);

        let hp_upd = mk_fn_update(a, b64, b64, hp, v1, v2);
        let hp_st = mk_ct_state(a, spc, regs, fl, stk, hp_upd);
        let hp_v1 = a.mk_app(hp, v1);
        let regs_hp_ld = mk_fn_update(a, nat, b64, regs, dst, hp_v1);
        let hp_ld = mk_ct_state(a, spc, regs_hp_ld, fl, stk, hp);
        let st_hp = mk_c_cond(a, st_ty, is_st, hp_st, hp_ld);
        let is_stk = mk_in_is_stack(a, vin);
        let st_mem = mk_c_cond(a, st_ty, is_stk, st_stk, st_hp);

        // Case 3: non-mem non-CT
        let pc_nm = mk_ct_step_pc_nonmem(a, row, vin, pc, v1, fl_used);
        let is_vl = mk_rf_pred(a, C_RF_IS_VARLAT, rf);
        let is_sys = mk_rf_pred(a, C_RF_IS_SYSCALL, rf);
        let div_v = mk_bv64_divu(a, v1, v2);
        let regs_vl = mk_fn_update(a, nat, b64, regs, dst, div_v);
        let sys_v = mk_alu_sem(a, sem, v1, v2, cf, imm);
        let regs_sys = mk_fn_update(a, nat, b64, regs, dst, sys_v);
        let regs_sys_or = mk_c_cond(a, reg_ty, is_sys, regs_sys, regs);
        let regs_nm = mk_c_cond(a, reg_ty, is_vl, regs_vl, regs_sys_or);
        let vl_wf = mk_c_and(a, is_vl, p_wfl);
        let fl_nm = mk_c_cond(a, b, vl_wf, fl_sem_v, fl);
        let st_nm = mk_ct_state(a, pc_nm, regs_nm, fl_nm, stk, hp);

        let p_mem = mk_rf_pred(a, C_RF_IS_MEM, rf);
        let st_nonct = mk_c_cond(a, st_ty, p_mem, st_mem, st_nm);
        let body = mk_c_cond(a, st_ty, ct, st_ct, st_nonct);
        Ok(mk_lam_many(a, &[(0, isa_ty), (1, ity), (2, st_ty)], body))
    };
    let ct_step_state_def = admit_def_const_safe(
        core,
        C_CT_STEP_STATE,
        0,
        register_constant_time_sigs,
        mk_ct_step_state_rhs,
    )?;
    let ct_step_state_unfold = admit_unfold_safe(
        core,
        C_CT_STEP_STATE,
        0,
        ct_step_state_def,
        |a| vec![ty_isa_table(a), ty_ct_instr(a), ty_ct_state(a)],
        register_constant_time_sigs,
        mk_ct_step_state_rhs,
    )?;

    // ct_step_leak(isa, instr, s) : Option LeakEvent
    let mk_ct_step_leak_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let b = a.ty_bool();
        let b64 = ty_bv64(a);
        let ev = ty_leak_event(a);
        let opt_ev = ty_option(a, ev);
        let isa_ty = ty_isa_table(a);
        let ity = ty_ct_instr(a);
        let st_ty = ty_ct_state(a);

        let visa = a.mk_fvar(0, isa_ty);
        let vin = a.mk_fvar(1, ity);
        let vs = a.mk_fvar(2, st_ty);

        let op_i = mk_in_op(a, vin);
        let row = a.mk_app(visa, op_i);
        let rf = mk_isa_role_flags(a, row);
        let ct = mk_isa_is_ct(a, row);

        let pc = mk_st_pc(a, vs);
        let regs = mk_st_regs(a, vs);
        let fl = mk_st_flags(a, vs);
        let s1 = mk_in_src1(a, vin);
        let s2 = mk_in_src2(a, vin);
        let v1 = a.mk_app(regs, s1);
        let v2 = a.mk_app(regs, s2);
        let cf = mk_c_false(a);
        let p_rfl = mk_rf_pred(a, C_RF_READS_FLAGS, rf);
        let fl_used = mk_c_cond(a, b, p_rfl, fl, cf);

        let pc64 = mk_bv64_of_nat(a, pc);
        let imm = mk_in_imm(a, vin);
        let imm64 = mk_bv64_of_nat(a, imm);
        let stk_addr = mk_bv64_add(a, v1, imm64);
        let is_stk = mk_in_is_stack(a, vin);
        let eff_addr = mk_c_cond(a, b64, is_stk, stk_addr, v1);
        let n8 = mk_nat_numeral(a, 8);
        let w8 = mk_bv8_of_nat(a, n8);
        let is_st = mk_in_is_store(a, vin);
        let lmem = mk_leak_mem(a, pc64, eff_addr, w8, is_st);
        let leak_mem = mk_some(a, ev, lmem);
        let leak_nm = mk_ct_step_leak_nonmem(a, row, vin, pc, v1, v2, fl_used);
        let p_mem = mk_rf_pred(a, C_RF_IS_MEM, rf);
        let leak_nonct = mk_c_cond(a, opt_ev, p_mem, leak_mem, leak_nm);
        let none_ev = mk_none(a, ev);
        let body = mk_c_cond(a, opt_ev, ct, none_ev, leak_nonct);
        Ok(mk_lam_many(a, &[(0, isa_ty), (1, ity), (2, st_ty)], body))
    };
    let ct_step_leak_def = admit_def_const_safe(
        core,
        C_CT_STEP_LEAK,
        0,
        register_constant_time_sigs,
        mk_ct_step_leak_rhs,
    )?;
    let ct_step_leak_unfold = admit_unfold_safe(
        core,
        C_CT_STEP_LEAK,
        0,
        ct_step_leak_def,
        |a| vec![ty_isa_table(a), ty_ct_instr(a), ty_ct_state(a)],
        register_constant_time_sigs,
        mk_ct_step_leak_rhs,
    )?;

    // ct_exec(isa, prog, s, fuel) : Pair CtState (List LeakEvent)
    let mk_ct_exec_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let isa_ty = ty_isa_table(a);
        let ity = ty_ct_instr(a);
        let prog_ty = ty_ct_prog(a);
        let st_ty = ty_ct_state(a);
        let ev = ty_leak_event(a);
        let tr_ty = ty_leak_trace(a);
        let res_ty = ty_pair(a, st_ty, tr_ty);
        let acc_ty = ty_fun_many(a, &[st_ty, nat], res_ty);

        let visa = a.mk_fvar(0, isa_ty);
        let vprog = a.mk_fvar(1, prog_ty);
        let vs = a.mk_fvar(2, st_ty);
        let vfuel = a.mk_fvar(3, nat);

        let base = {
            let s0 = a.mk_fvar(10, st_ty);
            let nil_tr = mk_nil(a, ev);
            let p0 = mk_pair(a, st_ty, tr_ty, s0, nil_tr);
            mk_lam_many(a, &[(10, st_ty), (11, nat)], p0)
        };
        let step = {
            let vi = a.mk_fvar(12, ity);
            let vrec = a.mk_fvar(13, acc_ty);
            let s0 = a.mk_fvar(14, st_ty);
            let n0 = a.mk_fvar(15, nat);
            let vk = a.mk_fvar(16, nat);
            let nil_tr = mk_nil(a, ev);
            let z_val = mk_pair(a, st_ty, tr_ty, s0, nil_tr);
            let s1 = mk_ct_step_state(a, visa, vi, s0);
            let rec_r = mk_app2(a, vrec, s1, vk);
            let r_st = mk_fst(a, st_ty, tr_ty, rec_r);
            let r_tr = mk_snd(a, st_ty, tr_ty, rec_r);
            let ev_opt = mk_ct_step_leak(a, visa, vi, s0);
            let vev = a.mk_fvar(18, ev);
            let c_ev = mk_cons(a, ev, vev, r_tr);
            let some_lam = mk_lam(a, 18, ev, c_ev);
            let tr_out = mk_opt_case(a, ev, tr_ty, ev_opt, r_tr, some_lam);
            let s_val = mk_pair(a, st_ty, tr_ty, r_st, tr_out);
            let nat_step = mk_lam_many(a, &[(16, nat), (17, res_ty)], s_val);
            let nrec = mk_nat_rec(a, res_ty, z_val, nat_step, n0);
            mk_lam_many(a, &[(12, ity), (13, acc_ty), (14, st_ty), (15, nat)], nrec)
        };
        let folded = mk_list_fold(a, ity, acc_ty, base, step, vprog);
        let body = mk_app2(a, folded, vs, vfuel);
        Ok(mk_lam_many(
            a,
            &[(0, isa_ty), (1, prog_ty), (2, st_ty), (3, nat)],
            body,
        ))
    };
    let ct_exec_def =
        admit_def_const_safe(core, C_CT_EXEC, 0, register_constant_time_sigs, mk_ct_exec_rhs)?;
    let ct_exec_unfold = admit_unfold_safe(
        core,
        C_CT_EXEC,
        0,
        ct_exec_def,
        |a| vec![ty_isa_table(a), ty_ct_prog(a), ty_ct_state(a), ty_nat(a)],
        register_constant_time_sigs,
        mk_ct_exec_rhs,
    )?;

    let ref_ct_exec_unfold = |cp: &mut CombProof<'_>, isa: TermId, prog: TermId, s: TermId, fuel: TermId| -> Result<Step, CombError> {
        let nat = ty_nat(cp.arena_mut());
        let isa_ty = ty_isa_table(cp.arena_mut());
        let prog_ty = ty_ct_prog(cp.arena_mut());
        let st_ty = ty_ct_state(cp.arena_mut());
        let tr_ty = ty_leak_trace(cp.arena_mut());
        let res_ty = ty_pair(cp.arena_mut(), st_ty, tr_ty);
        let visa = cp.arena_mut().mk_fvar(0, isa_ty);
        let vprog = cp.arena_mut().mk_fvar(1, prog_ty);
        let vs = cp.arena_mut().mk_fvar(2, st_ty);
        let vfuel = cp.arena_mut().mk_fvar(3, nat);
        let lhs = mk_ct_exec(cp.arena_mut(), visa, vprog, vs, vfuel);
        let rhs_lam = mk_ct_exec_rhs(cp.arena_mut())?;
        let app = mk_app_many(cp.arena_mut(), rhs_lam, &[visa, vprog, vs, vfuel]);
        let b_eq = cp.beta_normalize_eq(app)?;
        let (_, _, rhs) = cp.arena().dest_eq(b_eq.concl)?;
        let schema = cp.arena_mut().mk_eq_typed(res_ty, lhs, rhs);
        let r = cp.ref_thm(ct_exec_unfold, schema);
        Ok(cp.inst_term(
            r,
            vec![(0, isa_ty, isa), (1, prog_ty, prog), (2, st_ty, s), (3, nat, fuel)],
        ))
    };

    let ct_exec_nil = admit_factored_thm(core, register_constant_time_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let isa_ty = ty_isa_table(cp.arena_mut());
        let ity = ty_ct_instr(cp.arena_mut());
        let st_ty = ty_ct_state(cp.arena_mut());
        let tr_ty = ty_leak_trace(cp.arena_mut());
        let res_ty = ty_pair(cp.arena_mut(), st_ty, tr_ty);
        let acc_ty = ty_fun_many(cp.arena_mut(), &[st_ty, nat], res_ty);
        let visa = cp.arena_mut().mk_fvar(0, isa_ty);
        let vs = cp.arena_mut().mk_fvar(1, st_ty);
        let vfuel = cp.arena_mut().mk_fvar(2, nat);
        let nil_p = mk_nil(cp.arena_mut(), ity);
        let u = ref_ct_exec_unfold(cp, visa, nil_p, vs, vfuel)?;
        let (_, _, u_rhs) = cp.arena().dest_eq(u.concl)?;
        let (f_s, _) = dest_app(cp.arena(), u_rhs)?;
        let (folded_tm, _) = dest_app(cp.arena(), f_s)?;
        let (f_step, _) = dest_app(cp.arena(), folded_tm)?;
        let (f_base, step_tm) = dest_app(cp.arena(), f_step)?;
        let (_, base_tm) = dest_app(cp.arena(), f_base)?;
        let fold_eq = ref_list_fold_nil(cp, &nl, ity, acc_ty, base_tm, step_tm)?;
        let r_vs = cp.refl(vs)?;
        let r_vf = cp.refl(vfuel)?;
        let e1 = cp.mk_comb(fold_eq, r_vs)?;
        let e2 = cp.mk_comb(e1, r_vf)?;
        let b_red = cp.beta_reduce_n(base_tm, &[vs, vfuel])?;
        cp.trans_chain(&[u, e2, b_red])
    })?;

    let ct_exec_cons_zero = admit_factored_thm(core, register_constant_time_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let isa_ty = ty_isa_table(cp.arena_mut());
        let ity = ty_ct_instr(cp.arena_mut());
        let prog_ty = ty_ct_prog(cp.arena_mut());
        let st_ty = ty_ct_state(cp.arena_mut());
        let tr_ty = ty_leak_trace(cp.arena_mut());
        let res_ty = ty_pair(cp.arena_mut(), st_ty, tr_ty);
        let acc_ty = ty_fun_many(cp.arena_mut(), &[st_ty, nat], res_ty);
        let visa = cp.arena_mut().mk_fvar(0, isa_ty);
        let vi = cp.arena_mut().mk_fvar(1, ity);
        let vrest = cp.arena_mut().mk_fvar(2, prog_ty);
        let vs = cp.arena_mut().mk_fvar(3, st_ty);
        let nz = mk_nat_zero(cp.arena_mut());
        let c_ir = mk_cons(cp.arena_mut(), ity, vi, vrest);
        let u = ref_ct_exec_unfold(cp, visa, c_ir, vs, nz)?;
        let (_, _, u_rhs) = cp.arena().dest_eq(u.concl)?;
        let (f_s, _) = dest_app(cp.arena(), u_rhs)?;
        let (folded_tm, _) = dest_app(cp.arena(), f_s)?;
        let (f_step, _) = dest_app(cp.arena(), folded_tm)?;
        let (f_base, step_tm) = dest_app(cp.arena(), f_step)?;
        let (_, base_tm) = dest_app(cp.arena(), f_base)?;
        let fold_eq = ref_list_fold_cons(cp, &nl, ity, acc_ty, base_tm, step_tm, vi, vrest)?;
        let rec_tm = mk_list_fold(cp.arena_mut(), ity, acc_ty, base_tm, step_tm, vrest);
        let r_vs = cp.refl(vs)?;
        let r_nz = cp.refl(nz)?;
        let e1 = cp.mk_comb(fold_eq, r_vs)?;
        let e2 = cp.mk_comb(e1, r_nz)?;
        let b_red = cp.beta_reduce_n(step_tm, &[vi, rec_tm, vs, nz])?;
        let (_, _, nrec_tm) = cp.arena().dest_eq(b_red.concl)?;
        let (f_nstep, _) = dest_app(cp.arena(), nrec_tm)?;
        let (f_zval, nstep_tm) = dest_app(cp.arena(), f_nstep)?;
        let (_, zval_tm) = dest_app(cp.arena(), f_zval)?;
        let nr_z = cp.nat_rec_zero(&na, res_ty, zval_tm, nstep_tm)?;
        cp.trans_chain(&[u, e2, b_red, nr_z])
    })?;

    let ct_exec_cons_suc = admit_factored_thm(core, register_constant_time_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let isa_ty = ty_isa_table(cp.arena_mut());
        let ity = ty_ct_instr(cp.arena_mut());
        let prog_ty = ty_ct_prog(cp.arena_mut());
        let st_ty = ty_ct_state(cp.arena_mut());
        let ev = ty_leak_event(cp.arena_mut());
        let tr_ty = ty_leak_trace(cp.arena_mut());
        let res_ty = ty_pair(cp.arena_mut(), st_ty, tr_ty);
        let acc_ty = ty_fun_many(cp.arena_mut(), &[st_ty, nat], res_ty);
        let visa = cp.arena_mut().mk_fvar(0, isa_ty);
        let vi = cp.arena_mut().mk_fvar(1, ity);
        let vrest = cp.arena_mut().mk_fvar(2, prog_ty);
        let vs = cp.arena_mut().mk_fvar(3, st_ty);
        let vk = cp.arena_mut().mk_fvar(4, nat);
        let sk = mk_nat_suc(cp.arena_mut(), vk);
        let c_ir = mk_cons(cp.arena_mut(), ity, vi, vrest);
        let u = ref_ct_exec_unfold(cp, visa, c_ir, vs, sk)?;
        let (_, _, u_rhs) = cp.arena().dest_eq(u.concl)?;
        let (f_s, _) = dest_app(cp.arena(), u_rhs)?;
        let (folded_tm, _) = dest_app(cp.arena(), f_s)?;
        let (f_step, _) = dest_app(cp.arena(), folded_tm)?;
        let (f_base, step_tm) = dest_app(cp.arena(), f_step)?;
        let (_, base_tm) = dest_app(cp.arena(), f_base)?;
        let fold_eq = ref_list_fold_cons(cp, &nl, ity, acc_ty, base_tm, step_tm, vi, vrest)?;
        let rec_tm = mk_list_fold(cp.arena_mut(), ity, acc_ty, base_tm, step_tm, vrest);
        let r_vs = cp.refl(vs)?;
        let r_sk = cp.refl(sk)?;
        let e1 = cp.mk_comb(fold_eq, r_vs)?;
        let e2 = cp.mk_comb(e1, r_sk)?;
        let b_red = cp.beta_reduce_n(step_tm, &[vi, rec_tm, vs, sk])?;
        let (_, _, nrec_tm) = cp.arena().dest_eq(b_red.concl)?;
        let (f_nstep, _) = dest_app(cp.arena(), nrec_tm)?;
        let (f_zval, nstep_tm) = dest_app(cp.arena(), f_nstep)?;
        let (_, zval_tm) = dest_app(cp.arena(), f_zval)?;
        let nr_s = cp.nat_rec_suc(&na, res_ty, zval_tm, nstep_tm, vk)?;
        let (_, _, nr_rhs) = cp.arena().dest_eq(nr_s.concl)?;
        let (_, prev_rec) = dest_app(cp.arena(), nr_rhs)?;
        let b_step = cp.beta_reduce_n(nstep_tm, &[vk, prev_rec])?;
        let s1 = mk_ct_step_state(cp.arena_mut(), visa, vi, vs);
        let u_rest = ref_ct_exec_unfold(cp, visa, vrest, s1, vk)?;
        let u_rest_s = cp.sym(u_rest)?;
        let vr = cp.arena_mut().mk_fvar(20, res_ty);
        let ev_opt = mk_ct_step_leak(cp.arena_mut(), visa, vi, vs);
        let vev = cp.arena_mut().mk_fvar(21, ev);
        let r_st = mk_fst(cp.arena_mut(), st_ty, tr_ty, vr);
        let r_tr = mk_snd(cp.arena_mut(), st_ty, tr_ty, vr);
        let c_ev = mk_cons(cp.arena_mut(), ev, vev, r_tr);
        let some_lam = mk_lam(cp.arena_mut(), 21, ev, c_ev);
        let tr_out = mk_opt_case(cp.arena_mut(), ev, tr_ty, ev_opt, r_tr, some_lam);
        let ctx_body = mk_pair(cp.arena_mut(), st_ty, tr_ty, r_st, tr_out);
        let ctx = mk_lam(cp.arena_mut(), 20, res_ty, ctx_body);
        let rw = cp.rewrite_ctx(ctx, u_rest_s)?;
        cp.trans_chain(&[u, e2, b_red, nr_s, b_step, rw])
    })?;

    // ct_exec_state(isa, prog, s, fuel) := fst (ct_exec isa prog s fuel)
    let mk_ct_exec_state_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let isa_ty = ty_isa_table(a);
        let prog_ty = ty_ct_prog(a);
        let st_ty = ty_ct_state(a);
        let tr_ty = ty_leak_trace(a);
        let visa = a.mk_fvar(0, isa_ty);
        let vprog = a.mk_fvar(1, prog_ty);
        let vs = a.mk_fvar(2, st_ty);
        let vfuel = a.mk_fvar(3, nat);
        let ex = mk_ct_exec(a, visa, vprog, vs, vfuel);
        let body = mk_fst(a, st_ty, tr_ty, ex);
        Ok(mk_lam_many(a, &[(0, isa_ty), (1, prog_ty), (2, st_ty), (3, nat)], body))
    };
    let ct_exec_state_def = admit_def_const_safe(
        core,
        C_CT_EXEC_STATE,
        0,
        register_constant_time_sigs,
        mk_ct_exec_state_rhs,
    )?;
    let ct_exec_state_unfold = admit_unfold_safe(
        core,
        C_CT_EXEC_STATE,
        0,
        ct_exec_state_def,
        |a| vec![ty_isa_table(a), ty_ct_prog(a), ty_ct_state(a), ty_nat(a)],
        register_constant_time_sigs,
        mk_ct_exec_state_rhs,
    )?;

    // leak_trace(isa, prog, s, fuel) := snd (ct_exec isa prog s fuel)
    let mk_leak_trace_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let isa_ty = ty_isa_table(a);
        let prog_ty = ty_ct_prog(a);
        let st_ty = ty_ct_state(a);
        let tr_ty = ty_leak_trace(a);
        let visa = a.mk_fvar(0, isa_ty);
        let vprog = a.mk_fvar(1, prog_ty);
        let vs = a.mk_fvar(2, st_ty);
        let vfuel = a.mk_fvar(3, nat);
        let ex = mk_ct_exec(a, visa, vprog, vs, vfuel);
        let body = mk_snd(a, st_ty, tr_ty, ex);
        Ok(mk_lam_many(a, &[(0, isa_ty), (1, prog_ty), (2, st_ty), (3, nat)], body))
    };
    let leak_trace_def = admit_def_const_safe(
        core,
        C_LEAK_TRACE,
        0,
        register_constant_time_sigs,
        mk_leak_trace_rhs,
    )?;
    let leak_trace_unfold = admit_unfold_safe(
        core,
        C_LEAK_TRACE,
        0,
        leak_trace_def,
        |a| vec![ty_isa_table(a), ty_ct_prog(a), ty_ct_state(a), ty_nat(a)],
        register_constant_time_sigs,
        mk_leak_trace_rhs,
    )?;

    // ConstantTimeSecrets(isa, prog, pub_mask)
    let mk_constant_time_secrets_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let isa_ty = ty_isa_table(a);
        let prog_ty = ty_ct_prog(a);
        let env_ty = ty_ct_env(a);
        let st_ty = ty_ct_state(a);
        let tr_ty = ty_leak_trace(a);
        let visa = a.mk_fvar(0, isa_ty);
        let vprog = a.mk_fvar(1, prog_ty);
        let venv = a.mk_fvar(2, env_ty);
        let vs1 = a.mk_fvar(3, st_ty);
        let vs2 = a.mk_fvar(4, st_ty);
        let vfuel = a.mk_fvar(5, nat);
        let leq = mk_low_equiv(a, venv, vs1, vs2);
        let t1 = mk_leak_trace(a, visa, vprog, vs1, vfuel);
        let t2 = mk_leak_trace(a, visa, vprog, vs2, vfuel);
        let tr_eq = a.mk_eq_typed(tr_ty, t1, t2);
        let imp = mk_c_imp(a, leq, tr_eq);
        let f3 = mk_c_forall(a, 5, nat, imp);
        let f2 = mk_c_forall(a, 4, st_ty, f3);
        let body = mk_c_forall(a, 3, st_ty, f2);
        Ok(mk_lam_many(a, &[(0, isa_ty), (1, prog_ty), (2, env_ty)], body))
    };
    let constant_time_secrets_def = admit_def_const_safe(
        core,
        C_CONSTANT_TIME_SECRETS,
        0,
        register_constant_time_sigs,
        mk_constant_time_secrets_rhs,
    )?;
    let constant_time_secrets_unfold = admit_unfold_safe(
        core,
        C_CONSTANT_TIME_SECRETS,
        0,
        constant_time_secrets_def,
        |a| vec![ty_isa_table(a), ty_ct_prog(a), ty_ct_env(a)],
        register_constant_time_sigs,
        mk_constant_time_secrets_rhs,
    )?;

    // ConstantTimeWithPost(isa, prog, env_in, env_out)
    let mk_ct_with_post_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let isa_ty = ty_isa_table(a);
        let ity = ty_ct_instr(a);
        let prog_ty = ty_ct_prog(a);
        let env_ty = ty_ct_env(a);
        let st_ty = ty_ct_state(a);
        let tr_ty = ty_leak_trace(a);
        let visa = a.mk_fvar(0, isa_ty);
        let vprog = a.mk_fvar(1, prog_ty);
        let vein = a.mk_fvar(2, env_ty);
        let veout = a.mk_fvar(3, env_ty);
        let vs1 = a.mk_fvar(4, st_ty);
        let vs2 = a.mk_fvar(5, st_ty);
        let vfuel = a.mk_fvar(6, nat);
        let leq_in = mk_low_equiv(a, vein, vs1, vs2);
        let lt1 = mk_leak_trace(a, visa, vprog, vs1, vfuel);
        let lt2 = mk_leak_trace(a, visa, vprog, vs2, vfuel);
        let lt_eq = a.mk_eq_typed(tr_ty, lt1, lt2);
        let tr_eq = mk_c_forall(a, 6, nat, lt_eq);
        let len_p = mk_list_len(a, ity, vprog);
        let es1 = mk_ct_exec_state(a, visa, vprog, vs1, len_p);
        let es2 = mk_ct_exec_state(a, visa, vprog, vs2, len_p);
        let post_leq = mk_low_equiv(a, veout, es1, es2);
        let both = mk_c_and(a, tr_eq, post_leq);
        let imp = mk_c_imp(a, leq_in, both);
        let f2 = mk_c_forall(a, 5, st_ty, imp);
        let body = mk_c_forall(a, 4, st_ty, f2);
        Ok(mk_lam_many(
            a,
            &[(0, isa_ty), (1, prog_ty), (2, env_ty), (3, env_ty)],
            body,
        ))
    };
    let ct_with_post_def = admit_def_const_safe(
        core,
        C_CT_WITH_POST,
        0,
        register_constant_time_sigs,
        mk_ct_with_post_rhs,
    )?;
    let ct_with_post_unfold = admit_unfold_safe(
        core,
        C_CT_WITH_POST,
        0,
        ct_with_post_def,
        |a| vec![ty_isa_table(a), ty_ct_prog(a), ty_ct_env(a), ty_ct_env(a)],
        register_constant_time_sigs,
        mk_ct_with_post_rhs,
    )?;

    // ct_check_instr(isa, env, instr) : bool (Lock 3 Rule 2.4!)
    let mk_ct_check_instr_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let b = a.ty_bool();
        let lbl = ty_label(a);
        let isa_ty = ty_isa_table(a);
        let env_ty = ty_ct_env(a);
        let ity = ty_ct_instr(a);
        let visa = a.mk_fvar(0, isa_ty);
        let venv = a.mk_fvar(1, env_ty);
        let vin = a.mk_fvar(2, ity);

        let op_i = mk_in_op(a, vin);
        let row = a.mk_app(visa, op_i);
        let rf = mk_isa_role_flags(a, row);
        let ct = mk_isa_is_ct(a, row);
        let er = mk_env_regs(a, venv);
        let ef = mk_env_flags(a, venv);
        let pub_c = mk_lbl_public(a);
        let s1 = mk_in_src1(a, vin);
        let s2 = mk_in_src2(a, vin);
        let l1 = a.mk_app(er, s1);
        let l2 = a.mk_app(er, s2);
        let s1_pub = a.mk_eq_typed(lbl, l1, pub_c);
        let s2_pub = a.mk_eq_typed(lbl, l2, pub_c);
        let p_rfl = mk_rf_pred(a, C_RF_READS_FLAGS, rf);
        let ef_pub = a.mk_eq_typed(lbl, ef, pub_c);
        let fl_pub = mk_c_imp(a, p_rfl, ef_pub);
        let p_leak = mk_rf_pred(a, C_RF_HAS_LEAK_ROLE, rf);
        let chk_ct = mk_c_not(a, p_leak);
        let s2_and_fl = mk_c_and(a, s2_pub, fl_pub);
        let chk_nm = mk_c_and(a, s1_pub, s2_and_fl);
        let p_mem = mk_rf_pred(a, C_RF_IS_MEM, rf);
        let chk_nonct = mk_c_cond(a, b, p_mem, s1_pub, chk_nm);
        let body = mk_c_cond(a, b, ct, chk_ct, chk_nonct);
        Ok(mk_lam_many(a, &[(0, isa_ty), (1, env_ty), (2, ity)], body))
    };
    let ct_check_instr_def = admit_def_const_safe(
        core,
        C_CT_CHECK_INSTR,
        0,
        register_constant_time_sigs,
        mk_ct_check_instr_rhs,
    )?;
    let ct_check_instr_unfold = admit_unfold_safe(
        core,
        C_CT_CHECK_INSTR,
        0,
        ct_check_instr_def,
        |a| vec![ty_isa_table(a), ty_ct_env(a), ty_ct_instr(a)],
        register_constant_time_sigs,
        mk_ct_check_instr_rhs,
    )?;

    // ct_taint_step(isa, env, instr) : CtEnv (Lock 3 Rule 2.4!)
    let mk_ct_taint_step_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let lbl = ty_label(a);
        let reg_l = a.ty_fun(nat, lbl);
        let isa_ty = ty_isa_table(a);
        let env_ty = ty_ct_env(a);
        let ity = ty_ct_instr(a);
        let visa = a.mk_fvar(0, isa_ty);
        let venv = a.mk_fvar(1, env_ty);
        let vin = a.mk_fvar(2, ity);

        let op_i = mk_in_op(a, vin);
        let row = a.mk_app(visa, op_i);
        let rf = mk_isa_role_flags(a, row);
        let ct = mk_isa_is_ct(a, row);
        let er = mk_env_regs(a, venv);
        let ef = mk_env_flags(a, venv);
        let es = mk_env_stack(a, venv);
        let eh = mk_env_heap(a, venv);
        let dst = mk_in_dst(a, vin);
        let s1 = mk_in_src1(a, vin);
        let s2 = mk_in_src2(a, vin);
        let imm = mk_in_imm(a, vin);
        let l1 = a.mk_app(er, s1);
        let l2 = a.mk_app(er, s2);
        let pub_c = mk_lbl_public(a);

        // Case 1: CT = true
        let j12 = mk_label_join(a, l1, l2);
        let p_rfl = mk_rf_pred(a, C_RF_READS_FLAGS, rf);
        let fl_contrib = mk_c_cond(a, lbl, p_rfl, ef, pub_c);
        let in_lbl = mk_label_join(a, j12, fl_contrib);
        let is_sz = mk_in_is_self_zero(a, vin);
        let s12_eq = a.mk_eq_typed(nat, s1, s2);
        let self_zero = mk_c_and(a, is_sz, s12_eq);
        let dst_lbl = mk_c_cond(a, lbl, self_zero, pub_c, in_lbl);
        let er_ct = mk_fn_update(a, nat, lbl, er, dst, dst_lbl);
        let p_wfl = mk_rf_pred(a, C_RF_WRITES_FLAGS, rf);
        let ef_ct = mk_c_cond(a, lbl, p_wfl, j12, ef);
        let env_ct = mk_ct_env(a, er_ct, ef_ct, es, eh);

        // Case 2: is_mem = true
        let es_upd = mk_fn_update(a, nat, lbl, es, imm, l2);
        let env_stk_st = mk_ct_env(a, er, ef, es_upd, eh);
        let es_imm = a.mk_app(es, imm);
        let er_stk_ld = mk_fn_update(a, nat, lbl, er, dst, es_imm);
        let env_stk_ld = mk_ct_env(a, er_stk_ld, ef, es, eh);
        let is_st = mk_in_is_store(a, vin);
        let env_stk = mk_c_cond(a, env_ty, is_st, env_stk_st, env_stk_ld);

        let eh_upd = mk_label_join(a, eh, l2);
        let env_hp_st = mk_ct_env(a, er, ef, es, eh_upd);
        let er_hp_ld = mk_fn_update(a, nat, lbl, er, dst, eh);
        let env_hp_ld = mk_ct_env(a, er_hp_ld, ef, es, eh);
        let env_hp = mk_c_cond(a, env_ty, is_st, env_hp_st, env_hp_ld);
        let is_stk = mk_in_is_stack(a, vin);
        let env_mem = mk_c_cond(a, env_ty, is_stk, env_stk, env_hp);

        // Case 3: non-mem non-CT
        let is_vl = mk_rf_pred(a, C_RF_IS_VARLAT, rf);
        let is_sys = mk_rf_pred(a, C_RF_IS_SYSCALL, rf);
        let vl_or_sys = mk_c_or(a, is_vl, is_sys);
        let er_pub_dst = mk_fn_update(a, nat, lbl, er, dst, pub_c);
        let er_nm = mk_c_cond(a, reg_l, vl_or_sys, er_pub_dst, er);
        let vl_wf = mk_c_and(a, is_vl, p_wfl);
        let ef_nm = mk_c_cond(a, lbl, vl_wf, pub_c, ef);
        let env_nm = mk_ct_env(a, er_nm, ef_nm, es, eh);

        let p_mem = mk_rf_pred(a, C_RF_IS_MEM, rf);
        let env_nonct = mk_c_cond(a, env_ty, p_mem, env_mem, env_nm);
        let body = mk_c_cond(a, env_ty, ct, env_ct, env_nonct);
        Ok(mk_lam_many(a, &[(0, isa_ty), (1, env_ty), (2, ity)], body))
    };
    let ct_taint_step_def = admit_def_const_safe(
        core,
        C_CT_TAINT_STEP,
        0,
        register_constant_time_sigs,
        mk_ct_taint_step_rhs,
    )?;
    let ct_taint_step_unfold = admit_unfold_safe(
        core,
        C_CT_TAINT_STEP,
        0,
        ct_taint_step_def,
        |a| vec![ty_isa_table(a), ty_ct_env(a), ty_ct_instr(a)],
        register_constant_time_sigs,
        mk_ct_taint_step_rhs,
    )?;

    // ct_taint_check(isa, prog, env) : bool
    let mk_ct_taint_check_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let b = a.ty_bool();
        let isa_ty = ty_isa_table(a);
        let ity = ty_ct_instr(a);
        let prog_ty = ty_ct_prog(a);
        let env_ty = ty_ct_env(a);
        let acc_ty = a.ty_fun(env_ty, b);
        let visa = a.mk_fvar(0, isa_ty);
        let vprog = a.mk_fvar(1, prog_ty);
        let venv = a.mk_fvar(2, env_ty);

        let ct_t = mk_c_true(a);
        let base = mk_lam(a, 10, env_ty, ct_t);
        let step = {
            let vi = a.mk_fvar(11, ity);
            let vrec = a.mk_fvar(12, acc_ty);
            let ve = a.mk_fvar(13, env_ty);
            let c1 = mk_ct_check_instr(a, visa, ve, vi);
            let e1 = mk_ct_taint_step(a, visa, ve, vi);
            let c2 = a.mk_app(vrec, e1);
            let both = mk_c_and(a, c1, c2);
            mk_lam_many(a, &[(11, ity), (12, acc_ty), (13, env_ty)], both)
        };
        let folded = mk_list_fold(a, ity, acc_ty, base, step, vprog);
        let body = a.mk_app(folded, venv);
        Ok(mk_lam_many(a, &[(0, isa_ty), (1, prog_ty), (2, env_ty)], body))
    };
    let ct_taint_check_def = admit_def_const_safe(
        core,
        C_CT_TAINT_CHECK,
        0,
        register_constant_time_sigs,
        mk_ct_taint_check_rhs,
    )?;
    let ct_taint_check_unfold = admit_unfold_safe(
        core,
        C_CT_TAINT_CHECK,
        0,
        ct_taint_check_def,
        |a| vec![ty_isa_table(a), ty_ct_prog(a), ty_ct_env(a)],
        register_constant_time_sigs,
        mk_ct_taint_check_rhs,
    )?;

    let ref_ct_taint_check_unfold = |cp: &mut CombProof<'_>, isa: TermId, prog: TermId, env: TermId| -> Result<Step, CombError> {
        let b = cp.arena().ty_bool();
        let isa_ty = ty_isa_table(cp.arena_mut());
        let prog_ty = ty_ct_prog(cp.arena_mut());
        let env_ty = ty_ct_env(cp.arena_mut());
        let visa = cp.arena_mut().mk_fvar(0, isa_ty);
        let vprog = cp.arena_mut().mk_fvar(1, prog_ty);
        let venv = cp.arena_mut().mk_fvar(2, env_ty);
        let lhs = mk_ct_taint_check(cp.arena_mut(), visa, vprog, venv);
        let rhs_lam = mk_ct_taint_check_rhs(cp.arena_mut())?;
        let app = mk_app3(cp.arena_mut(), rhs_lam, visa, vprog, venv);
        let b_eq = cp.beta_normalize_eq(app)?;
        let (_, _, rhs) = cp.arena().dest_eq(b_eq.concl)?;
        let schema = cp.arena_mut().mk_eq_typed(b, lhs, rhs);
        let r = cp.ref_thm(ct_taint_check_unfold, schema);
        Ok(cp.inst_term(r, vec![(0, isa_ty, isa), (1, prog_ty, prog), (2, env_ty, env)]))
    };

    let ct_taint_check_nil = admit_factored_thm(core, register_constant_time_sigs, |cp| {
        let b = cp.arena().ty_bool();
        let isa_ty = ty_isa_table(cp.arena_mut());
        let ity = ty_ct_instr(cp.arena_mut());
        let env_ty = ty_ct_env(cp.arena_mut());
        let acc_ty = cp.arena_mut().ty_fun(env_ty, b);
        let visa = cp.arena_mut().mk_fvar(0, isa_ty);
        let venv = cp.arena_mut().mk_fvar(1, env_ty);
        let nil_p = mk_nil(cp.arena_mut(), ity);
        let u = ref_ct_taint_check_unfold(cp, visa, nil_p, venv)?;
        let (_, _, u_rhs) = cp.arena().dest_eq(u.concl)?;
        let (folded_tm, _) = dest_app(cp.arena(), u_rhs)?;
        let (f_step, _) = dest_app(cp.arena(), folded_tm)?;
        let (f_base, step_tm) = dest_app(cp.arena(), f_step)?;
        let (_, base_tm) = dest_app(cp.arena(), f_base)?;
        let fold_eq = ref_list_fold_nil(cp, &nl, ity, acc_ty, base_tm, step_tm)?;
        let rv = cp.refl(venv)?;
        let e1 = cp.mk_comb(fold_eq, rv)?;
        let b_red = cp.beta(base_tm, venv)?;
        cp.trans_chain(&[u, e1, b_red])
    })?;

    let ct_taint_check_cons = admit_factored_thm(core, register_constant_time_sigs, |cp| {
        let b = cp.arena().ty_bool();
        let isa_ty = ty_isa_table(cp.arena_mut());
        let ity = ty_ct_instr(cp.arena_mut());
        let prog_ty = ty_ct_prog(cp.arena_mut());
        let env_ty = ty_ct_env(cp.arena_mut());
        let acc_ty = cp.arena_mut().ty_fun(env_ty, b);
        let visa = cp.arena_mut().mk_fvar(0, isa_ty);
        let vi = cp.arena_mut().mk_fvar(1, ity);
        let vrest = cp.arena_mut().mk_fvar(2, prog_ty);
        let venv = cp.arena_mut().mk_fvar(3, env_ty);
        let c_ir = mk_cons(cp.arena_mut(), ity, vi, vrest);
        let u = ref_ct_taint_check_unfold(cp, visa, c_ir, venv)?;
        let (_, _, u_rhs) = cp.arena().dest_eq(u.concl)?;
        let (folded_tm, _) = dest_app(cp.arena(), u_rhs)?;
        let (f_step, _) = dest_app(cp.arena(), folded_tm)?;
        let (f_base, step_tm) = dest_app(cp.arena(), f_step)?;
        let (_, base_tm) = dest_app(cp.arena(), f_base)?;
        let fold_eq = ref_list_fold_cons(cp, &nl, ity, acc_ty, base_tm, step_tm, vi, vrest)?;
        let rec_tm = mk_list_fold(cp.arena_mut(), ity, acc_ty, base_tm, step_tm, vrest);
        let rv = cp.refl(venv)?;
        let e1 = cp.mk_comb(fold_eq, rv)?;
        let b_red = cp.beta_reduce_n(step_tm, &[vi, rec_tm, venv])?;
        let e1_env = mk_ct_taint_step(cp.arena_mut(), visa, venv, vi);
        let u_rest = ref_ct_taint_check_unfold(cp, visa, vrest, e1_env)?;
        let u_rest_s = cp.sym(u_rest)?;
        let and_c = cp.arena_mut().mk_const0(C_AND);
        let chk_tm = mk_ct_check_instr(cp.arena_mut(), visa, venv, vi);
        let r_chk = cp.refl(chk_tm)?;
        let rw = cp.app2_eq(and_c, r_chk, u_rest_s)?;
        cp.trans_chain(&[u, e1, b_red, rw])
    })?;

    // ct_taint_final(isa, prog, env) : CtEnv
    let mk_ct_taint_final_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let isa_ty = ty_isa_table(a);
        let ity = ty_ct_instr(a);
        let prog_ty = ty_ct_prog(a);
        let env_ty = ty_ct_env(a);
        let acc_ty = a.ty_fun(env_ty, env_ty);
        let visa = a.mk_fvar(0, isa_ty);
        let vprog = a.mk_fvar(1, prog_ty);
        let venv = a.mk_fvar(2, env_ty);
        let ve10 = a.mk_fvar(10, env_ty);
        let base = mk_lam(a, 10, env_ty, ve10);
        let step = {
            let vi = a.mk_fvar(11, ity);
            let vrec = a.mk_fvar(12, acc_ty);
            let ve = a.mk_fvar(13, env_ty);
            let e1 = mk_ct_taint_step(a, visa, ve, vi);
            let app_rec = a.mk_app(vrec, e1);
            mk_lam_many(a, &[(11, ity), (12, acc_ty), (13, env_ty)], app_rec)
        };
        let folded = mk_list_fold(a, ity, acc_ty, base, step, vprog);
        let body = a.mk_app(folded, venv);
        Ok(mk_lam_many(a, &[(0, isa_ty), (1, prog_ty), (2, env_ty)], body))
    };
    let ct_taint_final_def = admit_def_const_safe(
        core,
        C_CT_TAINT_FINAL,
        0,
        register_constant_time_sigs,
        mk_ct_taint_final_rhs,
    )?;
    let ct_taint_final_unfold = admit_unfold_safe(
        core,
        C_CT_TAINT_FINAL,
        0,
        ct_taint_final_def,
        |a| vec![ty_isa_table(a), ty_ct_prog(a), ty_ct_env(a)],
        register_constant_time_sigs,
        mk_ct_taint_final_rhs,
    )?;

    let ref_ct_taint_final_unfold = |cp: &mut CombProof<'_>, isa: TermId, prog: TermId, env: TermId| -> Result<Step, CombError> {
        let isa_ty = ty_isa_table(cp.arena_mut());
        let prog_ty = ty_ct_prog(cp.arena_mut());
        let env_ty = ty_ct_env(cp.arena_mut());
        let visa = cp.arena_mut().mk_fvar(0, isa_ty);
        let vprog = cp.arena_mut().mk_fvar(1, prog_ty);
        let venv = cp.arena_mut().mk_fvar(2, env_ty);
        let lhs = mk_ct_taint_final(cp.arena_mut(), visa, vprog, venv);
        let rhs_lam = mk_ct_taint_final_rhs(cp.arena_mut())?;
        let app = mk_app3(cp.arena_mut(), rhs_lam, visa, vprog, venv);
        let b_eq = cp.beta_normalize_eq(app)?;
        let (_, _, rhs) = cp.arena().dest_eq(b_eq.concl)?;
        let schema = cp.arena_mut().mk_eq_typed(env_ty, lhs, rhs);
        let r = cp.ref_thm(ct_taint_final_unfold, schema);
        Ok(cp.inst_term(r, vec![(0, isa_ty, isa), (1, prog_ty, prog), (2, env_ty, env)]))
    };

    let ct_taint_final_nil = admit_factored_thm(core, register_constant_time_sigs, |cp| {
        let isa_ty = ty_isa_table(cp.arena_mut());
        let ity = ty_ct_instr(cp.arena_mut());
        let env_ty = ty_ct_env(cp.arena_mut());
        let acc_ty = cp.arena_mut().ty_fun(env_ty, env_ty);
        let visa = cp.arena_mut().mk_fvar(0, isa_ty);
        let venv = cp.arena_mut().mk_fvar(1, env_ty);
        let nil_p = mk_nil(cp.arena_mut(), ity);
        let u = ref_ct_taint_final_unfold(cp, visa, nil_p, venv)?;
        let (_, _, u_rhs) = cp.arena().dest_eq(u.concl)?;
        let (folded_tm, _) = dest_app(cp.arena(), u_rhs)?;
        let (f_step, _) = dest_app(cp.arena(), folded_tm)?;
        let (f_base, step_tm) = dest_app(cp.arena(), f_step)?;
        let (_, base_tm) = dest_app(cp.arena(), f_base)?;
        let fold_eq = ref_list_fold_nil(cp, &nl, ity, acc_ty, base_tm, step_tm)?;
        let rv = cp.refl(venv)?;
        let e1 = cp.mk_comb(fold_eq, rv)?;
        let b_red = cp.beta(base_tm, venv)?;
        cp.trans_chain(&[u, e1, b_red])
    })?;

    let ct_taint_final_cons = admit_factored_thm(core, register_constant_time_sigs, |cp| {
        let isa_ty = ty_isa_table(cp.arena_mut());
        let ity = ty_ct_instr(cp.arena_mut());
        let prog_ty = ty_ct_prog(cp.arena_mut());
        let env_ty = ty_ct_env(cp.arena_mut());
        let acc_ty = cp.arena_mut().ty_fun(env_ty, env_ty);
        let visa = cp.arena_mut().mk_fvar(0, isa_ty);
        let vi = cp.arena_mut().mk_fvar(1, ity);
        let vrest = cp.arena_mut().mk_fvar(2, prog_ty);
        let venv = cp.arena_mut().mk_fvar(3, env_ty);
        let c_ir = mk_cons(cp.arena_mut(), ity, vi, vrest);
        let u = ref_ct_taint_final_unfold(cp, visa, c_ir, venv)?;
        let (_, _, u_rhs) = cp.arena().dest_eq(u.concl)?;
        let (folded_tm, _) = dest_app(cp.arena(), u_rhs)?;
        let (f_step, _) = dest_app(cp.arena(), folded_tm)?;
        let (f_base, step_tm) = dest_app(cp.arena(), f_step)?;
        let (_, base_tm) = dest_app(cp.arena(), f_base)?;
        let fold_eq = ref_list_fold_cons(cp, &nl, ity, acc_ty, base_tm, step_tm, vi, vrest)?;
        let rec_tm = mk_list_fold(cp.arena_mut(), ity, acc_ty, base_tm, step_tm, vrest);
        let rv = cp.refl(venv)?;
        let e1 = cp.mk_comb(fold_eq, rv)?;
        let b_red = cp.beta_reduce_n(step_tm, &[vi, rec_tm, venv])?;
        let e1_env = mk_ct_taint_step(cp.arena_mut(), visa, venv, vi);
        let u_rest = ref_ct_taint_final_unfold(cp, visa, vrest, e1_env)?;
        let u_rest_s = cp.sym(u_rest)?;
        cp.trans_chain(&[u, e1, b_red, u_rest_s])
    })?;

    // ct_repeat(body, n) : List CtInstr
    let mk_ct_repeat_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let ity = ty_ct_instr(a);
        let prog_ty = ty_ct_prog(a);
        let vbody = a.mk_fvar(0, prog_ty);
        let vn = a.mk_fvar(1, nat);
        let vcur = a.mk_fvar(3, prog_ty);
        let app_bc = mk_append(a, ity, vbody, vcur);
        let step = mk_lam_many(a, &[(2, nat), (3, prog_ty)], app_bc);
        let nil_p = mk_nil(a, ity);
        let body = mk_nat_rec(a, prog_ty, nil_p, step, vn);
        Ok(mk_lam_many(a, &[(0, prog_ty), (1, nat)], body))
    };
    let ct_repeat_def =
        admit_def_const_safe(core, C_CT_REPEAT, 0, register_constant_time_sigs, mk_ct_repeat_rhs)?;
    let ct_repeat_unfold = admit_unfold_safe(
        core,
        C_CT_REPEAT,
        0,
        ct_repeat_def,
        |a| vec![ty_ct_prog(a), ty_nat(a)],
        register_constant_time_sigs,
        mk_ct_repeat_rhs,
    )?;

    let ref_ct_repeat_unfold = |cp: &mut CombProof<'_>, body: TermId, n: TermId| -> Result<Step, CombError> {
        let nat = ty_nat(cp.arena_mut());
        let prog_ty = ty_ct_prog(cp.arena_mut());
        let vb = cp.arena_mut().mk_fvar(0, prog_ty);
        let vn = cp.arena_mut().mk_fvar(1, nat);
        let lhs = mk_ct_repeat(cp.arena_mut(), vb, vn);
        let rhs_lam = mk_ct_repeat_rhs(cp.arena_mut())?;
        let app = mk_app2(cp.arena_mut(), rhs_lam, vb, vn);
        let b_eq = cp.beta_normalize_eq(app)?;
        let (_, _, rhs) = cp.arena().dest_eq(b_eq.concl)?;
        let schema = cp.arena_mut().mk_eq_typed(prog_ty, lhs, rhs);
        let r = cp.ref_thm(ct_repeat_unfold, schema);
        Ok(cp.inst_term(r, vec![(0, prog_ty, body), (1, nat, n)]))
    };

    let ct_repeat_zero = admit_factored_thm(core, register_constant_time_sigs, |cp| {
        let prog_ty = ty_ct_prog(cp.arena_mut());
        let vb = cp.arena_mut().mk_fvar(0, prog_ty);
        let nz = mk_nat_zero(cp.arena_mut());
        let u = ref_ct_repeat_unfold(cp, vb, nz)?;
        let (_, _, nrec_tm) = cp.arena().dest_eq(u.concl)?;
        let (f_step, _) = dest_app(cp.arena(), nrec_tm)?;
        let (f_z, step_tm) = dest_app(cp.arena(), f_step)?;
        let (_, z_tm) = dest_app(cp.arena(), f_z)?;
        let nr_z = cp.nat_rec_zero(&na, prog_ty, z_tm, step_tm)?;
        cp.trans(u, nr_z)
    })?;

    let ct_repeat_suc = admit_factored_thm(core, register_constant_time_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let ity = ty_ct_instr(cp.arena_mut());
        let prog_ty = ty_ct_prog(cp.arena_mut());
        let vb = cp.arena_mut().mk_fvar(0, prog_ty);
        let vn = cp.arena_mut().mk_fvar(1, nat);
        let sn = mk_nat_suc(cp.arena_mut(), vn);
        let u = ref_ct_repeat_unfold(cp, vb, sn)?;
        let (_, _, nrec_tm) = cp.arena().dest_eq(u.concl)?;
        let (f_step, _) = dest_app(cp.arena(), nrec_tm)?;
        let (f_z, step_tm) = dest_app(cp.arena(), f_step)?;
        let (_, z_tm) = dest_app(cp.arena(), f_z)?;
        let nr_s = cp.nat_rec_suc(&na, prog_ty, z_tm, step_tm, vn)?;
        let (_, _, nr_rhs) = cp.arena().dest_eq(nr_s.concl)?;
        let (_, prev_tm) = dest_app(cp.arena(), nr_rhs)?;
        let b_step = cp.beta_reduce_n(step_tm, &[vn, prev_tm])?;
        let u_n = ref_ct_repeat_unfold(cp, vb, vn)?;
        let u_ns = cp.sym(u_n)?;
        let app_c = cp.arena_mut().mk_const(C_APPEND, vec![ity]);
        let r_vb = cp.refl(vb)?;
        let rw = cp.app2_eq(app_c, r_vb, u_ns)?;
        cp.trans_chain(&[u, nr_s, b_step, rw])
    })?;

    // ct_call_prog(prologue, callee, epilogue) := append prologue (append callee epilogue)
    let mk_ct_call_prog_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let ity = ty_ct_instr(a);
        let prog_ty = ty_ct_prog(a);
        let vp = a.mk_fvar(0, prog_ty);
        let vc = a.mk_fvar(1, prog_ty);
        let ve = a.mk_fvar(2, prog_ty);
        let ce = mk_append(a, ity, vc, ve);
        let body = mk_append(a, ity, vp, ce);
        Ok(mk_lam_many(a, &[(0, prog_ty), (1, prog_ty), (2, prog_ty)], body))
    };
    let ct_call_prog_def = admit_def_const_safe(
        core,
        C_CT_CALL_PROG,
        0,
        register_constant_time_sigs,
        mk_ct_call_prog_rhs,
    )?;
    let ct_call_prog_unfold = admit_unfold_safe(
        core,
        C_CT_CALL_PROG,
        0,
        ct_call_prog_def,
        |a| vec![ty_ct_prog(a), ty_ct_prog(a), ty_ct_prog(a)],
        register_constant_time_sigs,
        mk_ct_call_prog_rhs,
    )?;

    // ------------------------------------------------------------------------
    // 8. Soundness, Composition (`ct_seq`, `ct_for_public_bound`, `ct_call`),
    //    Heap-Taint Soundness, and Self-Zeroing Soundness
    // ------------------------------------------------------------------------
    let bool_split = |cp: &mut CombProof<'_>,
                      cond: TermId,
                      t_br: &mut dyn FnMut(&mut CombProof<'_>, Step) -> Result<Step, CombError>,
                      f_br: &mut dyn FnMut(&mut CombProof<'_>, Step) -> Result<Step, CombError>|
     -> Result<Step, CombError> {
        let b = cp.arena().ty_bool();
        let ct = mk_c_true(cp.arena_mut());
        let cf = mk_c_false(cp.arena_mut());
        let cases = cp.bool_cases(&l, cond);
        let ht_tm = cp.arena_mut().mk_eq_typed(b, cond, ct);
        let hf_tm = cp.arena_mut().mk_eq_typed(b, cond, cf);
        let ht = cp.assume(ht_tm);
        let b1 = t_br(cp, ht)?;
        let imp1 = cp.disch(&l, ht_tm, b1)?;
        let hf = cp.assume(hf_tm);
        let b2 = f_br(cp, hf)?;
        let imp2 = cp.disch(&l, hf_tm, b2)?;
        cp.or_elim(&l, cases, imp1, imp2)
    };

    let cond_reduce = |cp: &mut CombProof<'_>,
                       ty: TypeId,
                       cond_eq: Step,
                       t_tm: TermId,
                       e_tm: TermId,
                       is_true: bool|
     -> Result<Step, CombError> {
        let cond_c = cp.arena_mut().mk_const(C_COND, vec![ty]);
        let rt = cp.refl(t_tm)?;
        let re = cp.refl(e_tm)?;
        let s1 = cp.app_many_eq(cond_c, &[cond_eq, rt, re])?;
        let s2 = if is_true {
            cp.cond_true(&l, ty, t_tm, e_tm)?
        } else {
            cp.cond_false(&l, ty, t_tm, e_tm)?
        };
        cp.trans(s1, s2)
    };

    let ref_fn_update_same = |cp: &mut CombProof<'_>,
                              k_ty: TypeId,
                              v_ty: TypeId,
                              f: TermId,
                              k: TermId,
                              v: TermId|
     -> Result<Step, CombError> {
        let tv0 = cp.arena_mut().ty_var(0);
        let tv1 = cp.arena_mut().ty_var(1);
        let fty0 = cp.arena_mut().ty_fun(tv0, tv1);
        let vf = cp.arena_mut().mk_fvar(0, fty0);
        let vk = cp.arena_mut().mk_fvar(1, tv0);
        let vv = cp.arena_mut().mk_fvar(2, tv1);
        let upd = mk_fn_update(cp.arena_mut(), tv0, tv1, vf, vk, vv);
        let lhs = cp.arena_mut().mk_app(upd, vk);
        let schema = cp.arena_mut().mk_eq_typed(tv1, lhs, vv);
        let r = cp.ref_thm(fn_update_same, schema);
        let it = cp.inst_type(r, vec![(0, k_ty), (1, v_ty)])?;
        let fty = cp.arena_mut().ty_fun(k_ty, v_ty);
        Ok(cp.inst_term(it, vec![(0, fty, f), (1, k_ty, k), (2, v_ty, v)]))
    };

    let ref_fn_update_diff = |cp: &mut CombProof<'_>,
                              k_ty: TypeId,
                              v_ty: TypeId,
                              f: TermId,
                              k: TermId,
                              v: TermId,
                              x: TermId,
                              th_neq: Step|
     -> Result<Step, CombError> {
        let tv0 = cp.arena_mut().ty_var(0);
        let tv1 = cp.arena_mut().ty_var(1);
        let fty0 = cp.arena_mut().ty_fun(tv0, tv1);
        let vf = cp.arena_mut().mk_fvar(0, fty0);
        let vk = cp.arena_mut().mk_fvar(1, tv0);
        let vv = cp.arena_mut().mk_fvar(2, tv1);
        let vx = cp.arena_mut().mk_fvar(3, tv0);
        let eq_xk = cp.arena_mut().mk_eq_typed(tv0, vx, vk);
        let hyp = mk_c_not(cp.arena_mut(), eq_xk);
        let upd = mk_fn_update(cp.arena_mut(), tv0, tv1, vf, vk, vv);
        let lhs = cp.arena_mut().mk_app(upd, vx);
        let rhs = cp.arena_mut().mk_app(vf, vx);
        let concl = cp.arena_mut().mk_eq_typed(tv1, lhs, rhs);
        let schema = mk_c_imp(cp.arena_mut(), hyp, concl);
        let r = cp.ref_thm(fn_update_diff, schema);
        let it = cp.inst_type(r, vec![(0, k_ty), (1, v_ty)])?;
        let fty = cp.arena_mut().ty_fun(k_ty, v_ty);
        let inst = cp.inst_term(
            it,
            vec![(0, fty, f), (1, k_ty, k), (2, v_ty, v), (3, k_ty, x)],
        );
        cp.mp(&l, inst, th_neq)
    };

    // Helper: from `∀ r. er r = Public ==> m1 r = m2 r` and `dl = Public ==> v1 = v2`,
    // derive `∀ r. fn_update er k dl r = Public ==> fn_update m1 k v1 r = fn_update m2 k v2 r`.
    let prove_map_update_low_equiv =
        |cp: &mut CombProof<'_>,
         var_id: u32,
         er: TermId,
         m1: TermId,
         m2: TermId,
         k: TermId,
         dl: TermId,
         v1: TermId,
         v2: TermId,
         map_hyp: Step,
         val_imp: Step|
         -> Result<Step, CombError> {
            let nat = ty_nat(cp.arena_mut());
            let b64 = ty_bv64(cp.arena_mut());
            let lbl = ty_label(cp.arena_mut());
            let pub_c = mk_lbl_public(cp.arena_mut());
            let vr = cp.arena_mut().mk_fvar(var_id, nat);
            let er_u = mk_fn_update(cp.arena_mut(), nat, lbl, er, k, dl);
            let m1_u = mk_fn_update(cp.arena_mut(), nat, b64, m1, k, v1);
            let m2_u = mk_fn_update(cp.arena_mut(), nat, b64, m2, k, v2);
            let er_u_r = cp.arena_mut().mk_app(er_u, vr);
            let hyp_tm = cp.arena_mut().mk_eq_typed(lbl, er_u_r, pub_c);
            let h_pub = cp.assume(hyp_tm);
            let rk_eq_tm = cp.arena_mut().mk_eq_typed(nat, vr, k);
            let rk_neq_tm = mk_c_not(cp.arena_mut(), rk_eq_tm);
            let em = cp.excluded_middle(&l, rk_eq_tm);

            // Case r = k
            let b_same = {
                let h_eq = cp.assume(rk_eq_tm);
                let eq_er1 = cp.app_eq(er_u, h_eq)?;
                let eq_er2 = ref_fn_update_same(cp, nat, lbl, er, k, dl)?;
                let eq_er = cp.trans(eq_er1, eq_er2)?;
                let eq_er_s = cp.sym(eq_er)?;
                let dl_pub = cp.trans(eq_er_s, h_pub)?;
                let v1_eq_v2 = cp.mp(&l, val_imp, dl_pub)?;
                let e1a = cp.app_eq(m1_u, h_eq)?;
                let e1b = ref_fn_update_same(cp, nat, b64, m1, k, v1)?;
                let e1 = cp.trans(e1a, e1b)?;
                let e2a = cp.app_eq(m2_u, h_eq)?;
                let e2b = ref_fn_update_same(cp, nat, b64, m2, k, v2)?;
                let e2 = cp.trans(e2a, e2b)?;
                let e2s = cp.sym(e2)?;
                let out = cp.trans_chain(&[e1, v1_eq_v2, e2s])?;
                cp.disch(&l, rk_eq_tm, out)?
            };
            // Case ¬(r = k)
            let b_diff = {
                let h_neq = cp.assume(rk_neq_tm);
                let eq_er = ref_fn_update_diff(cp, nat, lbl, er, k, dl, vr, h_neq)?;
                let eq_er_s = cp.sym(eq_er)?;
                let er_r_pub = cp.trans(eq_er_s, h_pub)?;
                let imp_r = cp.forall_elim(&l, map_hyp, vr)?;
                let m1r_eq_m2r = cp.mp(&l, imp_r, er_r_pub)?;
                let e1 = ref_fn_update_diff(cp, nat, b64, m1, k, v1, vr, h_neq)?;
                let e2 = ref_fn_update_diff(cp, nat, b64, m2, k, v2, vr, h_neq)?;
                let e2s = cp.sym(e2)?;
                let out = cp.trans_chain(&[e1, m1r_eq_m2r, e2s])?;
                cp.disch(&l, rk_neq_tm, out)?
            };
            let eq_out = cp.or_elim(&l, em, b_same, b_diff)?;
            let imp_out = cp.disch(&l, hyp_tm, eq_out)?;
            cp.forall_intro(&l, var_id, nat, imp_out)
        };

    // Helper: assemble `⊢ low_equiv (mk_ct_env er ef es eh) (mk_ct_state p1 r1 f1 k1 h1) (mk_ct_state p2 r2 f2 k2 h2)`
    let assemble_low_equiv = |cp: &mut CombProof<'_>,
                              e_args: [TermId; 4],
                              s1_args: [TermId; 5],
                              s2_args: [TermId; 5],
                              pc_eq: Step,
                              regs_eq: Step,
                              fl_eq: Step,
                              stk_eq: Step,
                              hp_eq: Step|
     -> Result<Step, CombError> {
        let nat = ty_nat(cp.arena_mut());
        let b = cp.arena().ty_bool();
        let b64 = ty_bv64(cp.arena_mut());
        let lbl = ty_label(cp.arena_mut());
        let heap_ty = cp.arena_mut().ty_fun(b64, b64);
        let e_ftys = ct_env_field_tys(cp.arena_mut());
        let s_ftys = ct_state_field_tys(cp.arena_mut());
        let env_tm = mk_ct_env(cp.arena_mut(), e_args[0], e_args[1], e_args[2], e_args[3]);
        let st1_tm = mk_ct_state(
            cp.arena_mut(),
            s1_args[0],
            s1_args[1],
            s1_args[2],
            s1_args[3],
            s1_args[4],
        );
        let st2_tm = mk_ct_state(
            cp.arena_mut(),
            s2_args[0],
            s2_args[1],
            s2_args[2],
            s2_args[3],
            s2_args[4],
        );
        let u = ref_low_equiv_unfold(cp, env_tm, st1_tm, st2_tm)?;

        // Project all 4 env fields and all 5 state fields on s1, s2
        let p_er = ref_rec_proj_mk(cp, &ct_env_rec, C_MK_CT_ENV, C_ENV_REGS, &e_ftys, 0, &e_args)?;
        let p_ef = ref_rec_proj_mk(cp, &ct_env_rec, C_MK_CT_ENV, C_ENV_FLAGS, &e_ftys, 1, &e_args)?;
        let p_es = ref_rec_proj_mk(cp, &ct_env_rec, C_MK_CT_ENV, C_ENV_STACK, &e_ftys, 2, &e_args)?;
        let p_eh = ref_rec_proj_mk(cp, &ct_env_rec, C_MK_CT_ENV, C_ENV_HEAP, &e_ftys, 3, &e_args)?;

        let p_pc1 = ref_rec_proj_mk(cp, &ct_state_rec, C_MK_CT_STATE, C_ST_PC, &s_ftys, 0, &s1_args)?;
        let p_pc2 = ref_rec_proj_mk(cp, &ct_state_rec, C_MK_CT_STATE, C_ST_PC, &s_ftys, 0, &s2_args)?;
        let p_r1 = ref_rec_proj_mk(cp, &ct_state_rec, C_MK_CT_STATE, C_ST_REGS, &s_ftys, 1, &s1_args)?;
        let p_r2 = ref_rec_proj_mk(cp, &ct_state_rec, C_MK_CT_STATE, C_ST_REGS, &s_ftys, 1, &s2_args)?;
        let p_f1 = ref_rec_proj_mk(cp, &ct_state_rec, C_MK_CT_STATE, C_ST_FLAGS, &s_ftys, 2, &s1_args)?;
        let p_f2 = ref_rec_proj_mk(cp, &ct_state_rec, C_MK_CT_STATE, C_ST_FLAGS, &s_ftys, 2, &s2_args)?;
        let p_k1 = ref_rec_proj_mk(cp, &ct_state_rec, C_MK_CT_STATE, C_ST_STACK, &s_ftys, 3, &s1_args)?;
        let p_k2 = ref_rec_proj_mk(cp, &ct_state_rec, C_MK_CT_STATE, C_ST_STACK, &s_ftys, 3, &s2_args)?;
        let p_h1 = ref_rec_proj_mk(cp, &ct_state_rec, C_MK_CT_STATE, C_ST_HEAP, &s_ftys, 4, &s1_args)?;
        let p_h2 = ref_rec_proj_mk(cp, &ct_state_rec, C_MK_CT_STATE, C_ST_HEAP, &s_ftys, 4, &s2_args)?;

        let p_pc2_s = cp.sym(p_pc2)?;
        let g_pc = cp.trans_chain(&[p_pc1, pc_eq, p_pc2_s])?;

        let pub_c = mk_lbl_public(cp.arena_mut());
        let vr = cp.arena_mut().mk_fvar(30, nat);
        let voff = cp.arena_mut().mk_fvar(31, nat);

        let g_regs = {
            let er_proj = mk_env_regs(cp.arena_mut(), env_tm);
            let er_r = cp.arena_mut().mk_app(er_proj, vr);
            let hr_tm = cp.arena_mut().mk_eq_typed(lbl, er_r, pub_c);
            let hr = cp.assume(hr_tm);
            let r_vr = cp.refl(vr)?;
            let er_eq = cp.mk_comb(p_er, r_vr)?;
            let er_eq_s = cp.sym(er_eq)?;
            let hr0 = cp.trans(er_eq_s, hr)?;
            let imp0 = cp.forall_elim(&l, regs_eq, vr)?;
            let v_eq = cp.mp(&l, imp0, hr0)?;
            let e1 = cp.mk_comb(p_r1, r_vr)?;
            let e2 = cp.mk_comb(p_r2, r_vr)?;
            let e2s = cp.sym(e2)?;
            let out = cp.trans_chain(&[e1, v_eq, e2s])?;
            let d = cp.disch(&l, hr_tm, out)?;
            cp.forall_intro(&l, 30, nat, d)?
        };
        let g_fl = {
            let ef_proj = mk_env_flags(cp.arena_mut(), env_tm);
            let hf_tm = cp.arena_mut().mk_eq_typed(lbl, ef_proj, pub_c);
            let hf = cp.assume(hf_tm);
            let p_ef_s = cp.sym(p_ef)?;
            let hf0 = cp.trans(p_ef_s, hf)?;
            let f_eq = cp.mp(&l, fl_eq, hf0)?;
            let p_f2_s = cp.sym(p_f2)?;
            let out = cp.trans_chain(&[p_f1, f_eq, p_f2_s])?;
            let _ = b;
            cp.disch(&l, hf_tm, out)?
        };
        let g_stk = {
            let es_proj = mk_env_stack(cp.arena_mut(), env_tm);
            let es_o = cp.arena_mut().mk_app(es_proj, voff);
            let hs_tm = cp.arena_mut().mk_eq_typed(lbl, es_o, pub_c);
            let hs = cp.assume(hs_tm);
            let r_vo = cp.refl(voff)?;
            let es_eq = cp.mk_comb(p_es, r_vo)?;
            let es_eq_s = cp.sym(es_eq)?;
            let hs0 = cp.trans(es_eq_s, hs)?;
            let imp0 = cp.forall_elim(&l, stk_eq, voff)?;
            let v_eq = cp.mp(&l, imp0, hs0)?;
            let e1 = cp.mk_comb(p_k1, r_vo)?;
            let e2 = cp.mk_comb(p_k2, r_vo)?;
            let e2s = cp.sym(e2)?;
            let out = cp.trans_chain(&[e1, v_eq, e2s])?;
            let d = cp.disch(&l, hs_tm, out)?;
            cp.forall_intro(&l, 31, nat, d)?
        };
        let g_hp = {
            let eh_proj = mk_env_heap(cp.arena_mut(), env_tm);
            let hh_tm = cp.arena_mut().mk_eq_typed(lbl, eh_proj, pub_c);
            let hh = cp.assume(hh_tm);
            let p_eh_s = cp.sym(p_eh)?;
            let hh0 = cp.trans(p_eh_s, hh)?;
            let h_eq = cp.mp(&l, hp_eq, hh0)?;
            let p_h2_s = cp.sym(p_h2)?;
            let out = cp.trans_chain(&[p_h1, h_eq, p_h2_s])?;
            let _ = heap_ty;
            cp.disch(&l, hh_tm, out)?
        };

        let c4 = cp.conj(&l, g_stk, g_hp)?;
        let c3 = cp.conj(&l, g_fl, c4)?;
        let c2 = cp.conj(&l, g_regs, c3)?;
        let body = cp.conj(&l, g_pc, c2)?;
        cp.eq_mp_rev(u, body)
    };

    let ref_join_pub_iff = |cp: &mut CombProof<'_>, x: TermId, y: TermId| -> Step {
        let b = cp.arena().ty_bool();
        let lbl = ty_label(cp.arena_mut());
        let pub_c = mk_lbl_public(cp.arena_mut());
        let v0 = cp.arena_mut().mk_fvar(0, lbl);
        let v1 = cp.arena_mut().mk_fvar(1, lbl);
        let j = mk_label_join(cp.arena_mut(), v0, v1);
        let lhs = cp.arena_mut().mk_eq_typed(lbl, j, pub_c);
        let p0 = cp.arena_mut().mk_eq_typed(lbl, v0, pub_c);
        let p1 = cp.arena_mut().mk_eq_typed(lbl, v1, pub_c);
        let rhs = mk_c_and(cp.arena_mut(), p0, p1);
        let schema = cp.arena_mut().mk_eq_typed(b, lhs, rhs);
        let r = cp.ref_thm(label_join_eq_public_iff, schema);
        cp.inst_term(r, vec![(0, lbl, x), (1, lbl, y)])
    };

    // Unfold helpers for ct_step_state, ct_step_leak, ct_check_instr, ct_taint_step
    let ref_unfold_3 = |cp: &mut CombProof<'_>,
                        unfold_h: Hash,
                        c_id: u32,
                        tys: [TypeId; 3],
                        ret_ty: TypeId,
                        rhs_fn: &dyn Fn(&mut HolArena) -> Result<TermId, CombError>,
                        args: [TermId; 3]|
     -> Result<Step, CombError> {
        let v0 = cp.arena_mut().mk_fvar(0, tys[0]);
        let v1 = cp.arena_mut().mk_fvar(1, tys[1]);
        let v2 = cp.arena_mut().mk_fvar(2, tys[2]);
        let c = cp.arena_mut().mk_const0(c_id);
        let lhs = mk_app3(cp.arena_mut(), c, v0, v1, v2);
        let lam = rhs_fn(cp.arena_mut())?;
        let app = mk_app3(cp.arena_mut(), lam, v0, v1, v2);
        let b_eq = cp.beta_normalize_eq(app)?;
        let (_, _, rhs) = cp.arena().dest_eq(b_eq.concl)?;
        let schema = cp.arena_mut().mk_eq_typed(ret_ty, lhs, rhs);
        let r = cp.ref_thm(unfold_h, schema);
        Ok(cp.inst_term(
            r,
            vec![(0, tys[0], args[0]), (1, tys[1], args[1]), (2, tys[2], args[2])],
        ))
    };

    // ct_step_sound:
    // ct_check_instr isa env instr ==> low_equiv env s1 s2 ==>
    //   (ct_step_leak isa instr s1 = ct_step_leak isa instr s2)
    //   ∧ low_equiv (ct_taint_step isa env instr) (ct_step_state isa instr s1) (ct_step_state isa instr s2)
    let ct_step_sound = admit_factored_thm(core, register_constant_time_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let b = cp.arena().ty_bool();
        let b64 = ty_bv64(cp.arena_mut());
        let lbl = ty_label(cp.arena_mut());
        let ev = ty_leak_event(cp.arena_mut());
        let opt_ev = ty_option(cp.arena_mut(), ev);
        let isa_ty = ty_isa_table(cp.arena_mut());
        let env_ty = ty_ct_env(cp.arena_mut());
        let ity = ty_ct_instr(cp.arena_mut());
        let st_ty = ty_ct_state(cp.arena_mut());
        let reg_ty = cp.arena_mut().ty_fun(nat, b64);
        let reg_l = cp.arena_mut().ty_fun(nat, lbl);

        let visa = cp.arena_mut().mk_fvar(0, isa_ty);
        let venv = cp.arena_mut().mk_fvar(1, env_ty);
        let vin = cp.arena_mut().mk_fvar(2, ity);
        let vs1 = cp.arena_mut().mk_fvar(3, st_ty);
        let vs2 = cp.arena_mut().mk_fvar(4, st_ty);

        let h_chk_tm = mk_ct_check_instr(cp.arena_mut(), visa, venv, vin);
        let h_leq_tm = mk_low_equiv(cp.arena_mut(), venv, vs1, vs2);
        let h_chk = cp.assume(h_chk_tm);
        let h_leq = cp.assume(h_leq_tm);

        // Unpack low_equiv env s1 s2
        let u_leq = ref_low_equiv_unfold(cp, venv, vs1, vs2)?;
        let leq_b = cp.eq_mp(u_leq, h_leq)?;
        let pc_eq = cp.conj_l(&l, leq_b)?;
        let l1 = cp.conj_r(&l, leq_b)?;
        let regs_eq = cp.conj_l(&l, l1)?;
        let l2 = cp.conj_r(&l, l1)?;
        let fl_eq = cp.conj_l(&l, l2)?;
        let l3 = cp.conj_r(&l, l2)?;
        let stk_eq = cp.conj_l(&l, l3)?;
        let hp_eq = cp.conj_r(&l, l3)?;

        // Common subterms
        let op_i = mk_in_op(cp.arena_mut(), vin);
        let row = cp.arena_mut().mk_app(visa, op_i);
        let rf = mk_isa_role_flags(cp.arena_mut(), row);
        let ct = mk_isa_is_ct(cp.arena_mut(), row);
        let sem = mk_isa_sem_fn(cp.arena_mut(), row);
        let p_mem = mk_rf_pred(cp.arena_mut(), C_RF_IS_MEM, rf);
        let p_rfl = mk_rf_pred(cp.arena_mut(), C_RF_READS_FLAGS, rf);
        let p_wfl = mk_rf_pred(cp.arena_mut(), C_RF_WRITES_FLAGS, rf);
        let is_vl = mk_rf_pred(cp.arena_mut(), C_RF_IS_VARLAT, rf);
        let is_sys = mk_rf_pred(cp.arena_mut(), C_RF_IS_SYSCALL, rf);
        let pub_c = mk_lbl_public(cp.arena_mut());
        let cf = mk_c_false(cp.arena_mut());

        let er = mk_env_regs(cp.arena_mut(), venv);
        let ef = mk_env_flags(cp.arena_mut(), venv);
        let es = mk_env_stack(cp.arena_mut(), venv);
        let eh = mk_env_heap(cp.arena_mut(), venv);

        let dst = mk_in_dst(cp.arena_mut(), vin);
        let s1_reg = mk_in_src1(cp.arena_mut(), vin);
        let s2_reg = mk_in_src2(cp.arena_mut(), vin);
        let imm = mk_in_imm(cp.arena_mut(), vin);
        let is_sz = mk_in_is_self_zero(cp.arena_mut(), vin);
        let is_stk = mk_in_is_stack(cp.arena_mut(), vin);
        let is_st = mk_in_is_store(cp.arena_mut(), vin);

        let l_s1 = cp.arena_mut().mk_app(er, s1_reg);
        let l_s2 = cp.arena_mut().mk_app(er, s2_reg);

        let pc1 = mk_st_pc(cp.arena_mut(), vs1);
        let pc2 = mk_st_pc(cp.arena_mut(), vs2);
        let suc_c = cp.arena_mut().mk_const0(C_NAT_SUC);
        let spc1 = mk_nat_suc(cp.arena_mut(), pc1);
        let spc2 = mk_nat_suc(cp.arena_mut(), pc2);
        let spc_eq = cp.app_eq(suc_c, pc_eq)?;

        let r1 = mk_st_regs(cp.arena_mut(), vs1);
        let r2 = mk_st_regs(cp.arena_mut(), vs2);
        let f1 = mk_st_flags(cp.arena_mut(), vs1);
        let f2 = mk_st_flags(cp.arena_mut(), vs2);
        let k1 = mk_st_stack(cp.arena_mut(), vs1);
        let k2 = mk_st_stack(cp.arena_mut(), vs2);
        let h1 = mk_st_heap(cp.arena_mut(), vs1);
        let h2 = mk_st_heap(cp.arena_mut(), vs2);

        let v1_1 = cp.arena_mut().mk_app(r1, s1_reg);
        let v1_2 = cp.arena_mut().mk_app(r2, s1_reg);
        let v2_1 = cp.arena_mut().mk_app(r1, s2_reg);
        let v2_2 = cp.arena_mut().mk_app(r2, s2_reg);
        let fl_u1 = mk_c_cond(cp.arena_mut(), b, p_rfl, f1, cf);
        let fl_u2 = mk_c_cond(cp.arena_mut(), b, p_rfl, f2, cf);

        // Unfold all 4 functions once
        let u_chk = ref_unfold_3(
            cp,
            ct_check_instr_unfold,
            C_CT_CHECK_INSTR,
            [isa_ty, env_ty, ity],
            b,
            &mk_ct_check_instr_rhs,
            [visa, venv, vin],
        )?;
        let u_tstep = ref_unfold_3(
            cp,
            ct_taint_step_unfold,
            C_CT_TAINT_STEP,
            [isa_ty, env_ty, ity],
            env_ty,
            &mk_ct_taint_step_rhs,
            [visa, venv, vin],
        )?;
        let u_leak1 = ref_unfold_3(
            cp,
            ct_step_leak_unfold,
            C_CT_STEP_LEAK,
            [isa_ty, ity, st_ty],
            opt_ev,
            &mk_ct_step_leak_rhs,
            [visa, vin, vs1],
        )?;
        let u_leak2 = ref_unfold_3(
            cp,
            ct_step_leak_unfold,
            C_CT_STEP_LEAK,
            [isa_ty, ity, st_ty],
            opt_ev,
            &mk_ct_step_leak_rhs,
            [visa, vin, vs2],
        )?;
        let u_st1 = ref_unfold_3(
            cp,
            ct_step_state_unfold,
            C_CT_STEP_STATE,
            [isa_ty, ity, st_ty],
            st_ty,
            &mk_ct_step_state_rhs,
            [visa, vin, vs1],
        )?;
        let u_st2 = ref_unfold_3(
            cp,
            ct_step_state_unfold,
            C_CT_STEP_STATE,
            [isa_ty, ity, st_ty],
            st_ty,
            &mk_ct_step_state_rhs,
            [visa, vin, vs2],
        )?;

        // Extract top-level COND branches from each unfold RHS
        let dest_cond = |a: &HolArena, tm: TermId| -> Result<(TermId, TermId), CombError> {
            let (f_e, e_tm) = dest_app(a, tm)?;
            let (_, t_tm) = dest_app(a, f_e)?;
            Ok((t_tm, e_tm))
        };
        let (_, _, chk_rhs) = cp.arena().dest_eq(u_chk.concl)?;
        let (chk_ct_tm, chk_nonct_tm) = dest_cond(cp.arena(), chk_rhs)?;
        let (_, _, tstep_rhs) = cp.arena().dest_eq(u_tstep.concl)?;
        let (env_ct_tm, env_nonct_tm) = dest_cond(cp.arena(), tstep_rhs)?;
        let (_, _, leak1_rhs) = cp.arena().dest_eq(u_leak1.concl)?;
        let (leak1_ct_tm, leak1_nonct_tm) = dest_cond(cp.arena(), leak1_rhs)?;
        let (_, _, leak2_rhs) = cp.arena().dest_eq(u_leak2.concl)?;
        let (leak2_ct_tm, leak2_nonct_tm) = dest_cond(cp.arena(), leak2_rhs)?;
        let (_, _, st1_rhs) = cp.arena().dest_eq(u_st1.concl)?;
        let (st1_ct_tm, st1_nonct_tm) = dest_cond(cp.arena(), st1_rhs)?;
        let (_, _, st2_rhs) = cp.arena().dest_eq(u_st2.concl)?;
        let (st2_ct_tm, st2_nonct_tm) = dest_cond(cp.arena(), st2_rhs)?;

        let low_equiv_c = cp.arena_mut().mk_const0(C_LOW_EQUIV);

        // Case split on `isa_is_constant_time row`
        let res = bool_split(
            cp,
            ct,
            // ---- Case 1: ct = T ----
            &mut |cp, h_ct_t| {
                // Leak: both None
                let cr1 = cond_reduce(cp, opt_ev, h_ct_t, leak1_ct_tm, leak1_nonct_tm, true)?;
                let lk1 = cp.trans(u_leak1, cr1)?;
                let cr2 = cond_reduce(cp, opt_ev, h_ct_t, leak2_ct_tm, leak2_nonct_tm, true)?;
                let lk2 = cp.trans(u_leak2, cr2)?;
                let lk2_s = cp.sym(lk2)?;
                let g_leak = cp.trans(lk1, lk2_s)?;

                // State & Env reductions
                let cr_ts = cond_reduce(cp, env_ty, h_ct_t, env_ct_tm, env_nonct_tm, true)?;
                let ts_eq = cp.trans(u_tstep, cr_ts)?;
                let cr_s1 = cond_reduce(cp, st_ty, h_ct_t, st1_ct_tm, st1_nonct_tm, true)?;
                let s1_eq = cp.trans(u_st1, cr_s1)?;
                let cr_s2 = cond_reduce(cp, st_ty, h_ct_t, st2_ct_tm, st2_nonct_tm, true)?;
                let s2_eq = cp.trans(u_st2, cr_s2)?;

                // Build component proofs for env_ct, st1_ct, st2_ct
                let j12 = mk_label_join(cp.arena_mut(), l_s1, l_s2);
                let fl_contrib = mk_c_cond(cp.arena_mut(), lbl, p_rfl, ef, pub_c);
                let in_lbl = mk_label_join(cp.arena_mut(), j12, fl_contrib);
                let s12_eq = cp.arena_mut().mk_eq_typed(nat, s1_reg, s2_reg);
                let self_zero = mk_c_and(cp.arena_mut(), is_sz, s12_eq);
                let dst_lbl = mk_c_cond(cp.arena_mut(), lbl, self_zero, pub_c, in_lbl);
                let er_ct = mk_fn_update(cp.arena_mut(), nat, lbl, er, dst, dst_lbl);
                let ef_ct = mk_c_cond(cp.arena_mut(), lbl, p_wfl, j12, ef);

                let z64 = mk_bv64_zero(cp.arena_mut());
                let alu1 = mk_alu_sem(cp.arena_mut(), sem, v1_1, v2_1, fl_u1, imm);
                let alu2 = mk_alu_sem(cp.arena_mut(), sem, v1_2, v2_2, fl_u2, imm);
                let dv1 = mk_c_cond(cp.arena_mut(), b64, self_zero, z64, alu1);
                let dv2 = mk_c_cond(cp.arena_mut(), b64, self_zero, z64, alu2);
                let regs1_ct = mk_fn_update(cp.arena_mut(), nat, b64, r1, dst, dv1);
                let regs2_ct = mk_fn_update(cp.arena_mut(), nat, b64, r2, dst, dv2);
                let fs1 = mk_flags_sem(cp.arena_mut(), sem, v1_1, v2_1, imm);
                let fs2 = mk_flags_sem(cp.arena_mut(), sem, v1_2, v2_2, imm);
                let fl1_ct = mk_c_cond(cp.arena_mut(), b, p_wfl, fs1, f1);
                let fl2_ct = mk_c_cond(cp.arena_mut(), b, p_wfl, fs2, f2);

                // Prove `dst_lbl = Public ==> dv1 = dv2`
                let dst_val_imp = {
                    let hd_tm = cp.arena_mut().mk_eq_typed(lbl, dst_lbl, pub_c);
                    let hd = cp.assume(hd_tm);
                    let dv_eq = bool_split(
                        cp,
                        self_zero,
                        &mut |cp, h_sz_t| {
                            let e1 = cond_reduce(cp, b64, h_sz_t, z64, alu1, true)?;
                            let e2 = cond_reduce(cp, b64, h_sz_t, z64, alu2, true)?;
                            let e2s = cp.sym(e2)?;
                            cp.trans(e1, e2s)
                        },
                        &mut |cp, h_sz_f| {
                            let dl_eq = cond_reduce(cp, lbl, h_sz_f, pub_c, in_lbl, false)?;
                            let dl_s = cp.sym(dl_eq)?;
                            let in_pub = cp.trans(dl_s, hd)?;
                            let iff1 = ref_join_pub_iff(cp, j12, fl_contrib);
                            let both1 = cp.eq_mp(iff1, in_pub)?;
                            let j12_pub = cp.conj_l(&l, both1)?;
                            let flc_pub = cp.conj_r(&l, both1)?;
                            let iff2 = ref_join_pub_iff(cp, l_s1, l_s2);
                            let both2 = cp.eq_mp(iff2, j12_pub)?;
                            let s1_pub = cp.conj_l(&l, both2)?;
                            let s2_pub = cp.conj_r(&l, both2)?;
                            let imp_v1 = cp.forall_elim(&l, regs_eq, s1_reg)?;
                            let eq_v1 = cp.mp(&l, imp_v1, s1_pub)?;
                            let imp_v2 = cp.forall_elim(&l, regs_eq, s2_reg)?;
                            let eq_v2 = cp.mp(&l, imp_v2, s2_pub)?;
                            // fl_u1 = fl_u2
                            let eq_flu = bool_split(
                                cp,
                                p_rfl,
                                &mut |cp, h_rf_t| {
                                    let fc_eq = cond_reduce(cp, lbl, h_rf_t, ef, pub_c, true)?;
                                    let fc_s = cp.sym(fc_eq)?;
                                    let ef_pub = cp.trans(fc_s, flc_pub)?;
                                    let f12 = cp.mp(&l, fl_eq, ef_pub)?;
                                    let u1 = cond_reduce(cp, b, h_rf_t, f1, cf, true)?;
                                    let u2 = cond_reduce(cp, b, h_rf_t, f2, cf, true)?;
                                    let u2s = cp.sym(u2)?;
                                    cp.trans_chain(&[u1, f12, u2s])
                                },
                                &mut |cp, h_rf_f| {
                                    let u1 = cond_reduce(cp, b, h_rf_f, f1, cf, false)?;
                                    let u2 = cond_reduce(cp, b, h_rf_f, f2, cf, false)?;
                                    let u2s = cp.sym(u2)?;
                                    cp.trans(u1, u2s)
                                },
                            )?;
                            let alu_c = cp.arena_mut().mk_const0(C_ALU_SEM);
                            let r_sem = cp.refl(sem)?;
                            let r_imm = cp.refl(imm)?;
                            let eq_alu = cp.app_many_eq(alu_c, &[r_sem, eq_v1, eq_v2, eq_flu, r_imm])?;
                            let e1 = cond_reduce(cp, b64, h_sz_f, z64, alu1, false)?;
                            let e2 = cond_reduce(cp, b64, h_sz_f, z64, alu2, false)?;
                            let e2s = cp.sym(e2)?;
                            cp.trans_chain(&[e1, eq_alu, e2s])
                        },
                    )?;
                    cp.disch(&l, hd_tm, dv_eq)?
                };
                let g_regs = prove_map_update_low_equiv(
                    cp,
                    40,
                    er,
                    r1,
                    r2,
                    dst,
                    dst_lbl,
                    dv1,
                    dv2,
                    regs_eq,
                    dst_val_imp,
                )?;

                // Prove `ef_ct = Public ==> fl1_ct = fl2_ct`
                let g_fl = {
                    let hf_tm = cp.arena_mut().mk_eq_typed(lbl, ef_ct, pub_c);
                    let hf = cp.assume(hf_tm);
                    let fl_out = bool_split(
                        cp,
                        p_wfl,
                        &mut |cp, h_wf_t| {
                            let e_ef = cond_reduce(cp, lbl, h_wf_t, j12, ef, true)?;
                            let e_ef_s = cp.sym(e_ef)?;
                            let j12_pub = cp.trans(e_ef_s, hf)?;
                            let iff2 = ref_join_pub_iff(cp, l_s1, l_s2);
                            let both2 = cp.eq_mp(iff2, j12_pub)?;
                            let s1_pub = cp.conj_l(&l, both2)?;
                            let s2_pub = cp.conj_r(&l, both2)?;
                            let fe_v1 = cp.forall_elim(&l, regs_eq, s1_reg)?;
                            let eq_v1 = cp.mp(&l, fe_v1, s1_pub)?;
                            let fe_v2 = cp.forall_elim(&l, regs_eq, s2_reg)?;
                            let eq_v2 = cp.mp(&l, fe_v2, s2_pub)?;
                            let fls_c = cp.arena_mut().mk_const0(C_FLAGS_SEM);
                            let r_sem = cp.refl(sem)?;
                            let r_imm = cp.refl(imm)?;
                            let eq_fs = cp.app_many_eq(fls_c, &[r_sem, eq_v1, eq_v2, r_imm])?;
                            let e1 = cond_reduce(cp, b, h_wf_t, fs1, f1, true)?;
                            let e2 = cond_reduce(cp, b, h_wf_t, fs2, f2, true)?;
                            let e2s = cp.sym(e2)?;
                            cp.trans_chain(&[e1, eq_fs, e2s])
                        },
                        &mut |cp, h_wf_f| {
                            let e_ef = cond_reduce(cp, lbl, h_wf_f, j12, ef, false)?;
                            let e_ef_s = cp.sym(e_ef)?;
                            let ef_pub = cp.trans(e_ef_s, hf)?;
                            let f12 = cp.mp(&l, fl_eq, ef_pub)?;
                            let e1 = cond_reduce(cp, b, h_wf_f, fs1, f1, false)?;
                            let e2 = cond_reduce(cp, b, h_wf_f, fs2, f2, false)?;
                            let e2s = cp.sym(e2)?;
                            cp.trans_chain(&[e1, f12, e2s])
                        },
                    )?;
                    cp.disch(&l, hf_tm, fl_out)?
                };

                let leq_ct = assemble_low_equiv(
                    cp,
                    [er_ct, ef_ct, es, eh],
                    [spc1, regs1_ct, fl1_ct, k1, h1],
                    [spc2, regs2_ct, fl2_ct, k2, h2],
                    spc_eq,
                    g_regs,
                    g_fl,
                    stk_eq,
                    hp_eq,
                )?;
                let rw = cp.app_many_eq(low_equiv_c, &[ts_eq, s1_eq, s2_eq])?;
                let g_leq = cp.eq_mp_rev(rw, leq_ct)?;
                cp.conj(&l, g_leak, g_leq)
            },
            // ---- Case 2: ct = F ----
            &mut |cp, h_ct_f| {
                let cr_chk = cond_reduce(cp, b, h_ct_f, chk_ct_tm, chk_nonct_tm, false)?;
                let chk_nc_eq = cp.trans(u_chk, cr_chk)?;
                let h_chk_nc = cp.eq_mp(chk_nc_eq, h_chk)?;
                let (chk_mem_tm, chk_nm_tm) = dest_cond(cp.arena(), chk_nonct_tm)?;
                let (env_mem_tm, env_nm_tm) = dest_cond(cp.arena(), env_nonct_tm)?;
                let (lk1_mem_tm, lk1_nm_tm) = dest_cond(cp.arena(), leak1_nonct_tm)?;
                let (lk2_mem_tm, lk2_nm_tm) = dest_cond(cp.arena(), leak2_nonct_tm)?;
                let (st1_mem_tm, st1_nm_tm) = dest_cond(cp.arena(), st1_nonct_tm)?;
                let (st2_mem_tm, st2_nm_tm) = dest_cond(cp.arena(), st2_nonct_tm)?;

                let cr_ts = cond_reduce(cp, env_ty, h_ct_f, env_ct_tm, env_nonct_tm, false)?;
                let ts_nc = cp.trans(u_tstep, cr_ts)?;
                let cr_lk1 = cond_reduce(cp, opt_ev, h_ct_f, leak1_ct_tm, leak1_nonct_tm, false)?;
                let lk1_nc = cp.trans(u_leak1, cr_lk1)?;
                let cr_lk2 = cond_reduce(cp, opt_ev, h_ct_f, leak2_ct_tm, leak2_nonct_tm, false)?;
                let lk2_nc = cp.trans(u_leak2, cr_lk2)?;
                let cr_st1 = cond_reduce(cp, st_ty, h_ct_f, st1_ct_tm, st1_nonct_tm, false)?;
                let st1_nc = cp.trans(u_st1, cr_st1)?;
                let cr_st2 = cond_reduce(cp, st_ty, h_ct_f, st2_ct_tm, st2_nonct_tm, false)?;
                let st2_nc = cp.trans(u_st2, cr_st2)?;

                bool_split(
                    cp,
                    p_mem,
                    // ---- Case 2a: ct = F, is_mem = T ----
                    &mut |cp, h_mem_t| {
                        let c_eq = cond_reduce(cp, b, h_mem_t, chk_mem_tm, chk_nm_tm, true)?;
                        let s1_pub = cp.eq_mp(c_eq, h_chk_nc)?;
                        let fe_v1 = cp.forall_elim(&l, regs_eq, s1_reg)?;
                        let eq_v1 = cp.mp(&l, fe_v1, s1_pub)?;

                        let cr_l1 = cond_reduce(cp, opt_ev, h_mem_t, lk1_mem_tm, lk1_nm_tm, true)?;
                        let lk1_m = cp.trans(lk1_nc, cr_l1)?;
                        let cr_l2 = cond_reduce(cp, opt_ev, h_mem_t, lk2_mem_tm, lk2_nm_tm, true)?;
                        let lk2_m = cp.trans(lk2_nc, cr_l2)?;
                        let bv64_of_c = cp.arena_mut().mk_const0(crate::bv::C_BV64_OF_NAT);
                        let add64_c = cp.arena_mut().mk_const0(C_BV64_ADD);
                        let imm64 = mk_bv64_of_nat(cp.arena_mut(), imm);
                        let r_imm64 = cp.refl(imm64)?;
                        let eq_pc64 = cp.app_eq(bv64_of_c, pc_eq)?;
                        let eq_stk_a = cp.app2_eq(add64_c, eq_v1, r_imm64)?;
                        let cond64_c = cp.arena_mut().mk_const(C_COND, vec![b64]);
                        let r_is_stk = cp.refl(is_stk)?;
                        let eq_eff = cp.app_many_eq(cond64_c, &[r_is_stk, eq_stk_a, eq_v1])?;
                        let n8 = mk_nat_numeral(cp.arena_mut(), 8);
                        let w8 = mk_bv8_of_nat(cp.arena_mut(), n8);
                        let r_w8 = cp.refl(w8)?;
                        let r_is_st = cp.refl(is_st)?;
                        let lmem_c = cp.arena_mut().mk_const0(C_LEAK_MEM);
                        let eq_lmem = cp.app_many_eq(lmem_c, &[eq_pc64, eq_eff, r_w8, r_is_st])?;
                        let some_c = cp.arena_mut().mk_const(crate::godel_switch::C_SOME, vec![ev]);
                        let eq_some = cp.app_eq(some_c, eq_lmem)?;
                        let lk2_ms = cp.sym(lk2_m)?;
                        let g_leak = cp.trans_chain(&[lk1_m, eq_some, lk2_ms])?;

                        let cr_tsm = cond_reduce(cp, env_ty, h_mem_t, env_mem_tm, env_nm_tm, true)?;
                        let ts_m = cp.trans(ts_nc, cr_tsm)?;
                        let cr_s1m = cond_reduce(cp, st_ty, h_mem_t, st1_mem_tm, st1_nm_tm, true)?;
                        let s1_m = cp.trans(st1_nc, cr_s1m)?;
                        let cr_s2m = cond_reduce(cp, st_ty, h_mem_t, st2_mem_tm, st2_nm_tm, true)?;
                        let s2_m = cp.trans(st2_nc, cr_s2m)?;

                        let (env_stk_tm, env_hp_tm) = dest_cond(cp.arena(), env_mem_tm)?;
                        let (s1_stk_tm, s1_hp_tm) = dest_cond(cp.arena(), st1_mem_tm)?;
                        let (s2_stk_tm, s2_hp_tm) = dest_cond(cp.arena(), st2_mem_tm)?;

                        let g_leq = bool_split(
                            cp,
                            is_stk,
                            // Stack access
                            &mut |cp, h_stk_t| {
                                let c1 = cond_reduce(cp, env_ty, h_stk_t, env_stk_tm, env_hp_tm, true)?;
                                let ts_sk = cp.trans(ts_m, c1)?;
                                let c2 = cond_reduce(cp, st_ty, h_stk_t, s1_stk_tm, s1_hp_tm, true)?;
                                let s1_sk = cp.trans(s1_m, c2)?;
                                let c3 = cond_reduce(cp, st_ty, h_stk_t, s2_stk_tm, s2_hp_tm, true)?;
                                let s2_sk = cp.trans(s2_m, c3)?;
                                let (e_sst, e_sld) = dest_cond(cp.arena(), env_stk_tm)?;
                                let (s1_sst, s1_sld) = dest_cond(cp.arena(), s1_stk_tm)?;
                                let (s2_sst, s2_sld) = dest_cond(cp.arena(), s2_stk_tm)?;
                                bool_split(
                                    cp,
                                    is_st,
                                    &mut |cp, h_st_t| {
                                        let d1 = cond_reduce(cp, env_ty, h_st_t, e_sst, e_sld, true)?;
                                        let ts_f = cp.trans(ts_sk, d1)?;
                                        let d2 = cond_reduce(cp, st_ty, h_st_t, s1_sst, s1_sld, true)?;
                                        let s1_f = cp.trans(s1_sk, d2)?;
                                        let d3 = cond_reduce(cp, st_ty, h_st_t, s2_sst, s2_sld, true)?;
                                        let s2_f = cp.trans(s2_sk, d3)?;
                                        let v2_imp = cp.forall_elim(&l, regs_eq, s2_reg)?;
                                        let g_stk = prove_map_update_low_equiv(
                                            cp, 41, es, k1, k2, imm, l_s2, v2_1, v2_2, stk_eq, v2_imp,
                                        )?;
                                        let es_u = mk_fn_update(cp.arena_mut(), nat, lbl, es, imm, l_s2);
                                        let k1_u = mk_fn_update(cp.arena_mut(), nat, b64, k1, imm, v2_1);
                                        let k2_u = mk_fn_update(cp.arena_mut(), nat, b64, k2, imm, v2_2);
                                        let leq_f = assemble_low_equiv(
                                            cp,
                                            [er, ef, es_u, eh],
                                            [spc1, r1, f1, k1_u, h1],
                                            [spc2, r2, f2, k2_u, h2],
                                            spc_eq,
                                            regs_eq,
                                            fl_eq,
                                            g_stk,
                                            hp_eq,
                                        )?;
                                        let rw = cp.app_many_eq(low_equiv_c, &[ts_f, s1_f, s2_f])?;
                                        cp.eq_mp_rev(rw, leq_f)
                                    },
                                    &mut |cp, h_st_f| {
                                        let d1 = cond_reduce(cp, env_ty, h_st_f, e_sst, e_sld, false)?;
                                        let ts_f = cp.trans(ts_sk, d1)?;
                                        let d2 = cond_reduce(cp, st_ty, h_st_f, s1_sst, s1_sld, false)?;
                                        let s1_f = cp.trans(s1_sk, d2)?;
                                        let d3 = cond_reduce(cp, st_ty, h_st_f, s2_sst, s2_sld, false)?;
                                        let s2_f = cp.trans(s2_sk, d3)?;
                                        let es_imm = cp.arena_mut().mk_app(es, imm);
                                        let k1_imm = cp.arena_mut().mk_app(k1, imm);
                                        let k2_imm = cp.arena_mut().mk_app(k2, imm);
                                        let val_imp = cp.forall_elim(&l, stk_eq, imm)?;
                                        let g_regs = prove_map_update_low_equiv(
                                            cp, 42, er, r1, r2, dst, es_imm, k1_imm, k2_imm, regs_eq, val_imp,
                                        )?;
                                        let er_u = mk_fn_update(cp.arena_mut(), nat, lbl, er, dst, es_imm);
                                        let r1_u = mk_fn_update(cp.arena_mut(), nat, b64, r1, dst, k1_imm);
                                        let r2_u = mk_fn_update(cp.arena_mut(), nat, b64, r2, dst, k2_imm);
                                        let leq_f = assemble_low_equiv(
                                            cp,
                                            [er_u, ef, es, eh],
                                            [spc1, r1_u, f1, k1, h1],
                                            [spc2, r2_u, f2, k2, h2],
                                            spc_eq,
                                            g_regs,
                                            fl_eq,
                                            stk_eq,
                                            hp_eq,
                                        )?;
                                        let rw = cp.app_many_eq(low_equiv_c, &[ts_f, s1_f, s2_f])?;
                                        cp.eq_mp_rev(rw, leq_f)
                                    },
                                )
                            },
                            // Dynamic heap access
                            &mut |cp, h_stk_f| {
                                let c1 = cond_reduce(cp, env_ty, h_stk_f, env_stk_tm, env_hp_tm, false)?;
                                let ts_hp = cp.trans(ts_m, c1)?;
                                let c2 = cond_reduce(cp, st_ty, h_stk_f, s1_stk_tm, s1_hp_tm, false)?;
                                let s1_hp = cp.trans(s1_m, c2)?;
                                let c3 = cond_reduce(cp, st_ty, h_stk_f, s2_stk_tm, s2_hp_tm, false)?;
                                let s2_hp = cp.trans(s2_m, c3)?;
                                let (e_hst, e_hld) = dest_cond(cp.arena(), env_hp_tm)?;
                                let (s1_hst, s1_hld) = dest_cond(cp.arena(), s1_hp_tm)?;
                                let (s2_hst, s2_hld) = dest_cond(cp.arena(), s2_hp_tm)?;
                                bool_split(
                                    cp,
                                    is_st,
                                    &mut |cp, h_st_t| {
                                        let d1 = cond_reduce(cp, env_ty, h_st_t, e_hst, e_hld, true)?;
                                        let ts_f = cp.trans(ts_hp, d1)?;
                                        let d2 = cond_reduce(cp, st_ty, h_st_t, s1_hst, s1_hld, true)?;
                                        let s1_f = cp.trans(s1_hp, d2)?;
                                        let d3 = cond_reduce(cp, st_ty, h_st_t, s2_hst, s2_hld, true)?;
                                        let s2_f = cp.trans(s2_hp, d3)?;
                                        let eh_u = mk_label_join(cp.arena_mut(), eh, l_s2);
                                        let h1_u = mk_fn_update(cp.arena_mut(), b64, b64, h1, v1_1, v2_1);
                                        let h2_u = mk_fn_update(cp.arena_mut(), b64, b64, h2, v1_2, v2_2);
                                        let g_hp = {
                                            let hh_tm = cp.arena_mut().mk_eq_typed(lbl, eh_u, pub_c);
                                            let hh = cp.assume(hh_tm);
                                            let iff = ref_join_pub_iff(cp, eh, l_s2);
                                            let both = cp.eq_mp(iff, hh)?;
                                            let eh_pub = cp.conj_l(&l, both)?;
                                            let s2_pub = cp.conj_r(&l, both)?;
                                            let eq_h = cp.mp(&l, hp_eq, eh_pub)?;
                                            let fe_v2 = cp.forall_elim(&l, regs_eq, s2_reg)?;
                                            let eq_v2 = cp.mp(&l, fe_v2, s2_pub)?;
                                            let upd_c = cp.arena_mut().mk_const(C_FN_UPDATE, vec![b64, b64]);
                                            let eq_hu = cp.app_many_eq(upd_c, &[eq_h, eq_v1, eq_v2])?;
                                            cp.disch(&l, hh_tm, eq_hu)?
                                        };
                                        let leq_f = assemble_low_equiv(
                                            cp,
                                            [er, ef, es, eh_u],
                                            [spc1, r1, f1, k1, h1_u],
                                            [spc2, r2, f2, k2, h2_u],
                                            spc_eq,
                                            regs_eq,
                                            fl_eq,
                                            stk_eq,
                                            g_hp,
                                        )?;
                                        let rw = cp.app_many_eq(low_equiv_c, &[ts_f, s1_f, s2_f])?;
                                        cp.eq_mp_rev(rw, leq_f)
                                    },
                                    &mut |cp, h_st_f| {
                                        let d1 = cond_reduce(cp, env_ty, h_st_f, e_hst, e_hld, false)?;
                                        let ts_f = cp.trans(ts_hp, d1)?;
                                        let d2 = cond_reduce(cp, st_ty, h_st_f, s1_hst, s1_hld, false)?;
                                        let s1_f = cp.trans(s1_hp, d2)?;
                                        let d3 = cond_reduce(cp, st_ty, h_st_f, s2_hst, s2_hld, false)?;
                                        let s2_f = cp.trans(s2_hp, d3)?;
                                        let hv1 = cp.arena_mut().mk_app(h1, v1_1);
                                        let hv2 = cp.arena_mut().mk_app(h2, v1_2);
                                        let val_imp = {
                                            let hh_tm = cp.arena_mut().mk_eq_typed(lbl, eh, pub_c);
                                            let hh = cp.assume(hh_tm);
                                            let eq_h = cp.mp(&l, hp_eq, hh)?;
                                            let eq_hv = cp.mk_comb(eq_h, eq_v1)?;
                                            cp.disch(&l, hh_tm, eq_hv)?
                                        };
                                        let g_regs = prove_map_update_low_equiv(
                                            cp, 43, er, r1, r2, dst, eh, hv1, hv2, regs_eq, val_imp,
                                        )?;
                                        let er_u = mk_fn_update(cp.arena_mut(), nat, lbl, er, dst, eh);
                                        let r1_u = mk_fn_update(cp.arena_mut(), nat, b64, r1, dst, hv1);
                                        let r2_u = mk_fn_update(cp.arena_mut(), nat, b64, r2, dst, hv2);
                                        let leq_f = assemble_low_equiv(
                                            cp,
                                            [er_u, ef, es, eh],
                                            [spc1, r1_u, f1, k1, h1],
                                            [spc2, r2_u, f2, k2, h2],
                                            spc_eq,
                                            g_regs,
                                            fl_eq,
                                            stk_eq,
                                            hp_eq,
                                        )?;
                                        let rw = cp.app_many_eq(low_equiv_c, &[ts_f, s1_f, s2_f])?;
                                        cp.eq_mp_rev(rw, leq_f)
                                    },
                                )
                            },
                        )?;
                        cp.conj(&l, g_leak, g_leq)
                    },
                    // ---- Case 2b: ct = F, is_mem = F (non-mem non-CT) ----
                    &mut |cp, h_mem_f| {
                        let c_eq = cond_reduce(cp, b, h_mem_f, chk_mem_tm, chk_nm_tm, false)?;
                        let chk_nm = cp.eq_mp(c_eq, h_chk_nc)?;
                        let s1_pub = cp.conj_l(&l, chk_nm)?;
                        let rest_chk = cp.conj_r(&l, chk_nm)?;
                        let s2_pub = cp.conj_l(&l, rest_chk)?;
                        let fl_pub_imp = cp.conj_r(&l, rest_chk)?;

                        let fe_v1 = cp.forall_elim(&l, regs_eq, s1_reg)?;
                        let eq_v1 = cp.mp(&l, fe_v1, s1_pub)?;
                        let fe_v2 = cp.forall_elim(&l, regs_eq, s2_reg)?;
                        let eq_v2 = cp.mp(&l, fe_v2, s2_pub)?;
                        let eq_flu = bool_split(
                            cp,
                            p_rfl,
                            &mut |cp, h_rf_t| {
                                let tr = cp.truth(&l);
                                let t_pf = cp.eq_mp_rev(h_rf_t, tr)?;
                                let ef_pub = cp.mp(&l, fl_pub_imp, t_pf)?;
                                let f12 = cp.mp(&l, fl_eq, ef_pub)?;
                                let u1 = cond_reduce(cp, b, h_rf_t, f1, cf, true)?;
                                let u2 = cond_reduce(cp, b, h_rf_t, f2, cf, true)?;
                                let u2s = cp.sym(u2)?;
                                cp.trans_chain(&[u1, f12, u2s])
                            },
                            &mut |cp, h_rf_f| {
                                let u1 = cond_reduce(cp, b, h_rf_f, f1, cf, false)?;
                                let u2 = cond_reduce(cp, b, h_rf_f, f2, cf, false)?;
                                let u2s = cp.sym(u2)?;
                                cp.trans(u1, u2s)
                            },
                        )?;

                        let cr_l1 = cond_reduce(cp, opt_ev, h_mem_f, lk1_mem_tm, lk1_nm_tm, false)?;
                        let lk1_nm = cp.trans(lk1_nc, cr_l1)?;
                        let cr_l2 = cond_reduce(cp, opt_ev, h_mem_f, lk2_mem_tm, lk2_nm_tm, false)?;
                        let lk2_nm = cp.trans(lk2_nc, cr_l2)?;
                        let lnm_c = cp.arena_mut().mk_const0(C_CT_STEP_LEAK_NONMEM);
                        let r_row = cp.refl(row)?;
                        let r_in = cp.refl(vin)?;
                        let eq_lnm = cp.app_many_eq(lnm_c, &[r_row, r_in, pc_eq, eq_v1, eq_v2, eq_flu])?;
                        let lk2_nms = cp.sym(lk2_nm)?;
                        let g_leak = cp.trans_chain(&[lk1_nm, eq_lnm, lk2_nms])?;

                        let cr_ts = cond_reduce(cp, env_ty, h_mem_f, env_mem_tm, env_nm_tm, false)?;
                        let ts_nm = cp.trans(ts_nc, cr_ts)?;
                        let cr_s1 = cond_reduce(cp, st_ty, h_mem_f, st1_mem_tm, st1_nm_tm, false)?;
                        let s1_nm = cp.trans(st1_nc, cr_s1)?;
                        let cr_s2 = cond_reduce(cp, st_ty, h_mem_f, st2_mem_tm, st2_nm_tm, false)?;
                        let s2_nm = cp.trans(st2_nc, cr_s2)?;

                        let pnm_c = cp.arena_mut().mk_const0(C_CT_STEP_PC_NONMEM);
                        let g_pc = cp.app_many_eq(pnm_c, &[r_row, r_in, pc_eq, eq_v1, eq_flu])?;
                        let pc1_nm = mk_ct_step_pc_nonmem(cp.arena_mut(), row, vin, pc1, v1_1, fl_u1);
                        let pc2_nm = mk_ct_step_pc_nonmem(cp.arena_mut(), row, vin, pc2, v1_2, fl_u2);

                        let div1 = mk_bv64_divu(cp.arena_mut(), v1_1, v2_1);
                        let div2 = mk_bv64_divu(cp.arena_mut(), v1_2, v2_2);
                        let sys1 = mk_alu_sem(cp.arena_mut(), sem, v1_1, v2_1, cf, imm);
                        let sys2 = mk_alu_sem(cp.arena_mut(), sem, v1_2, v2_2, cf, imm);
                        let r1_vl = mk_fn_update(cp.arena_mut(), nat, b64, r1, dst, div1);
                        let r2_vl = mk_fn_update(cp.arena_mut(), nat, b64, r2, dst, div2);
                        let r1_sys = mk_fn_update(cp.arena_mut(), nat, b64, r1, dst, sys1);
                        let r2_sys = mk_fn_update(cp.arena_mut(), nat, b64, r2, dst, sys2);
                        let r1_so = mk_c_cond(cp.arena_mut(), reg_ty, is_sys, r1_sys, r1);
                        let r2_so = mk_c_cond(cp.arena_mut(), reg_ty, is_sys, r2_sys, r2);
                        let regs1_nm = mk_c_cond(cp.arena_mut(), reg_ty, is_vl, r1_vl, r1_so);
                        let regs2_nm = mk_c_cond(cp.arena_mut(), reg_ty, is_vl, r2_vl, r2_so);
                        let vl_or_sys = mk_c_or(cp.arena_mut(), is_vl, is_sys);
                        let er_pub = mk_fn_update(cp.arena_mut(), nat, lbl, er, dst, pub_c);
                        let er_nm = mk_c_cond(cp.arena_mut(), reg_l, vl_or_sys, er_pub, er);

                        let vl_wf = mk_c_and(cp.arena_mut(), is_vl, p_wfl);
                        let fs1 = mk_flags_sem(cp.arena_mut(), sem, v1_1, v2_1, imm);
                        let fs2 = mk_flags_sem(cp.arena_mut(), sem, v1_2, v2_2, imm);
                        let fl1_nm = mk_c_cond(cp.arena_mut(), b, vl_wf, fs1, f1);
                        let fl2_nm = mk_c_cond(cp.arena_mut(), b, vl_wf, fs2, f2);
                        let ef_nm = mk_c_cond(cp.arena_mut(), lbl, vl_wf, pub_c, ef);

                        let g_regs = {
                            let or_c = cp.arena_mut().mk_const0(C_OR);
                            let pub_eq_pub = cp.arena_mut().mk_eq_typed(lbl, pub_c, pub_c);
                            bool_split(
                                cp,
                                is_vl,
                                &mut |cp, h_vl_t| {
                                    let r_sys = cp.refl(is_sys)?;
                                    let o1 = cp.app2_eq(or_c, h_vl_t, r_sys)?;
                                    let o2 = prove_or_t_l(cp, &l, is_sys)?;
                                    let o_t = cp.trans(o1, o2)?;
                                    let e_er = cond_reduce(cp, reg_l, o_t, er_pub, er, true)?;
                                    let e_r1 = cond_reduce(cp, reg_ty, h_vl_t, r1_vl, r1_so, true)?;
                                    let e_r2 = cond_reduce(cp, reg_ty, h_vl_t, r2_vl, r2_so, true)?;
                                    let div_c = cp.arena_mut().mk_const0(C_BV64_DIVU);
                                    let eq_div = cp.app2_eq(div_c, eq_v1, eq_v2)?;
                                    let v_imp = cp.disch(&l, pub_eq_pub, eq_div)?;
                                    let base_g = prove_map_update_low_equiv(
                                        cp, 44, er, r1, r2, dst, pub_c, div1, div2, regs_eq, v_imp,
                                    )?;
                                    let vr = cp.arena_mut().mk_fvar(45, nat);
                                    let er_nm_vr = cp.arena_mut().mk_app(er_nm, vr);
                                    let h_tm = cp.arena_mut().mk_eq_typed(lbl, er_nm_vr, pub_c);
                                    let h = cp.assume(h_tm);
                                    let r_vr = cp.refl(vr)?;
                                    let e_er_vr = cp.mk_comb(e_er, r_vr)?;
                                    let e_er_vrs = cp.sym(e_er_vr)?;
                                    let h0 = cp.trans(e_er_vrs, h)?;
                                    let fe_b = cp.forall_elim(&l, base_g, vr)?;
                                    let v_eq = cp.mp(&l, fe_b, h0)?;
                                    let a1 = cp.mk_comb(e_r1, r_vr)?;
                                    let a2 = cp.mk_comb(e_r2, r_vr)?;
                                    let a2s = cp.sym(a2)?;
                                    let out = cp.trans_chain(&[a1, v_eq, a2s])?;
                                    let d = cp.disch(&l, h_tm, out)?;
                                    cp.forall_intro(&l, 45, nat, d)
                                },
                                &mut |cp, h_vl_f| {
                                    let r_sys = cp.refl(is_sys)?;
                                    let o1 = cp.app2_eq(or_c, h_vl_f, r_sys)?;
                                    let o2 = prove_or_f_l(cp, &l, is_sys)?;
                                    let o_sys = cp.trans(o1, o2)?;
                                    let e_r1_0 = cond_reduce(cp, reg_ty, h_vl_f, r1_vl, r1_so, false)?;
                                    let e_r2_0 = cond_reduce(cp, reg_ty, h_vl_f, r2_vl, r2_so, false)?;
                                    bool_split(
                                        cp,
                                        is_sys,
                                        &mut |cp, h_sys_t| {
                                            let o_t = cp.trans(o_sys, h_sys_t)?;
                                            let e_er = cond_reduce(cp, reg_l, o_t, er_pub, er, true)?;
                                            let cr1 = cond_reduce(cp, reg_ty, h_sys_t, r1_sys, r1, true)?;
                                            let e_r1 = cp.trans(e_r1_0, cr1)?;
                                            let cr2 = cond_reduce(cp, reg_ty, h_sys_t, r2_sys, r2, true)?;
                                            let e_r2 = cp.trans(e_r2_0, cr2)?;
                                            let alu_c = cp.arena_mut().mk_const0(C_ALU_SEM);
                                            let r_sem = cp.refl(sem)?;
                                            let r_cf = cp.refl(cf)?;
                                            let r_imm = cp.refl(imm)?;
                                            let eq_sys = cp.app_many_eq(alu_c, &[r_sem, eq_v1, eq_v2, r_cf, r_imm])?;
                                            let v_imp = cp.disch(&l, pub_eq_pub, eq_sys)?;
                                            let base_g = prove_map_update_low_equiv(
                                                cp, 46, er, r1, r2, dst, pub_c, sys1, sys2, regs_eq, v_imp,
                                            )?;
                                            let vr = cp.arena_mut().mk_fvar(47, nat);
                                            let er_nm_vr = cp.arena_mut().mk_app(er_nm, vr);
                                            let h_tm = cp.arena_mut().mk_eq_typed(lbl, er_nm_vr, pub_c);
                                            let h = cp.assume(h_tm);
                                            let r_vr = cp.refl(vr)?;
                                            let e_er_vr = cp.mk_comb(e_er, r_vr)?;
                                            let e_er_vrs = cp.sym(e_er_vr)?;
                                            let h0 = cp.trans(e_er_vrs, h)?;
                                            let fe_b = cp.forall_elim(&l, base_g, vr)?;
                                            let v_eq = cp.mp(&l, fe_b, h0)?;
                                            let a1 = cp.mk_comb(e_r1, r_vr)?;
                                            let a2 = cp.mk_comb(e_r2, r_vr)?;
                                            let a2s = cp.sym(a2)?;
                                            let out = cp.trans_chain(&[a1, v_eq, a2s])?;
                                            let d = cp.disch(&l, h_tm, out)?;
                                            cp.forall_intro(&l, 47, nat, d)
                                        },
                                        &mut |cp, h_sys_f| {
                                            let o_f = cp.trans(o_sys, h_sys_f)?;
                                            let e_er = cond_reduce(cp, reg_l, o_f, er_pub, er, false)?;
                                            let cr1 = cond_reduce(cp, reg_ty, h_sys_f, r1_sys, r1, false)?;
                                            let e_r1 = cp.trans(e_r1_0, cr1)?;
                                            let cr2 = cond_reduce(cp, reg_ty, h_sys_f, r2_sys, r2, false)?;
                                            let e_r2 = cp.trans(e_r2_0, cr2)?;
                                            let vr = cp.arena_mut().mk_fvar(48, nat);
                                            let er_nm_vr = cp.arena_mut().mk_app(er_nm, vr);
                                            let h_tm = cp.arena_mut().mk_eq_typed(lbl, er_nm_vr, pub_c);
                                            let h = cp.assume(h_tm);
                                            let r_vr = cp.refl(vr)?;
                                            let e_er_vr = cp.mk_comb(e_er, r_vr)?;
                                            let e_er_vrs = cp.sym(e_er_vr)?;
                                            let h0 = cp.trans(e_er_vrs, h)?;
                                            let fe_r = cp.forall_elim(&l, regs_eq, vr)?;
                                            let v_eq = cp.mp(&l, fe_r, h0)?;
                                            let a1 = cp.mk_comb(e_r1, r_vr)?;
                                            let a2 = cp.mk_comb(e_r2, r_vr)?;
                                            let a2s = cp.sym(a2)?;
                                            let out = cp.trans_chain(&[a1, v_eq, a2s])?;
                                            let d = cp.disch(&l, h_tm, out)?;
                                            cp.forall_intro(&l, 48, nat, d)
                                        },
                                    )
                                },
                            )?
                        };

                        let g_fl = {
                            let hf_tm = cp.arena_mut().mk_eq_typed(lbl, ef_nm, pub_c);
                            let hf = cp.assume(hf_tm);
                            let fl_out = bool_split(
                                cp,
                                vl_wf,
                                &mut |cp, h_t| {
                                    let fls_c = cp.arena_mut().mk_const0(C_FLAGS_SEM);
                                    let r_sem = cp.refl(sem)?;
                                    let r_imm = cp.refl(imm)?;
                                    let eq_fs = cp.app_many_eq(fls_c, &[r_sem, eq_v1, eq_v2, r_imm])?;
                                    let e1 = cond_reduce(cp, b, h_t, fs1, f1, true)?;
                                    let e2 = cond_reduce(cp, b, h_t, fs2, f2, true)?;
                                    let e2s = cp.sym(e2)?;
                                    cp.trans_chain(&[e1, eq_fs, e2s])
                                },
                                &mut |cp, h_f| {
                                    let e_ef = cond_reduce(cp, lbl, h_f, pub_c, ef, false)?;
                                    let e_efs = cp.sym(e_ef)?;
                                    let ef_pub = cp.trans(e_efs, hf)?;
                                    let f12 = cp.mp(&l, fl_eq, ef_pub)?;
                                    let e1 = cond_reduce(cp, b, h_f, fs1, f1, false)?;
                                    let e2 = cond_reduce(cp, b, h_f, fs2, f2, false)?;
                                    let e2s = cp.sym(e2)?;
                                    cp.trans_chain(&[e1, f12, e2s])
                                },
                            )?;
                            cp.disch(&l, hf_tm, fl_out)?
                        };

                        let leq_nm = assemble_low_equiv(
                            cp,
                            [er_nm, ef_nm, es, eh],
                            [pc1_nm, regs1_nm, fl1_nm, k1, h1],
                            [pc2_nm, regs2_nm, fl2_nm, k2, h2],
                            g_pc,
                            g_regs,
                            g_fl,
                            stk_eq,
                            hp_eq,
                        )?;
                        let rw = cp.app_many_eq(low_equiv_c, &[ts_nm, s1_nm, s2_nm])?;
                        let g_leq = cp.eq_mp_rev(rw, leq_nm)?;
                        cp.conj(&l, g_leak, g_leq)
                    },
                )
            },
        )?;
        let d2 = cp.disch(&l, h_leq_tm, res)?;
        cp.disch(&l, h_chk_tm, d2)
    })?;

    // Unfold helpers for ConstantTimeSecrets, ConstantTimeWithPost, ct_exec_state, leak_trace
    let ref_ct_with_post_unfold = |cp: &mut CombProof<'_>,
                                   isa: TermId,
                                   prog: TermId,
                                   ein: TermId,
                                   eout: TermId|
     -> Result<Step, CombError> {
        let b = cp.arena().ty_bool();
        let isa_ty = ty_isa_table(cp.arena_mut());
        let prog_ty = ty_ct_prog(cp.arena_mut());
        let env_ty = ty_ct_env(cp.arena_mut());
        let v0 = cp.arena_mut().mk_fvar(0, isa_ty);
        let v1 = cp.arena_mut().mk_fvar(1, prog_ty);
        let v2 = cp.arena_mut().mk_fvar(2, env_ty);
        let v3 = cp.arena_mut().mk_fvar(3, env_ty);
        let lhs = mk_ct_with_post(cp.arena_mut(), v0, v1, v2, v3);
        let lam = mk_ct_with_post_rhs(cp.arena_mut())?;
        let app = mk_app_many(cp.arena_mut(), lam, &[v0, v1, v2, v3]);
        let b_eq = cp.beta_normalize_eq(app)?;
        let (_, _, rhs) = cp.arena().dest_eq(b_eq.concl)?;
        let schema = cp.arena_mut().mk_eq_typed(b, lhs, rhs);
        let r = cp.ref_thm(ct_with_post_unfold, schema);
        Ok(cp.inst_term(
            r,
            vec![(0, isa_ty, isa), (1, prog_ty, prog), (2, env_ty, ein), (3, env_ty, eout)],
        ))
    };

    let ref_cts_unfold = |cp: &mut CombProof<'_>, isa: TermId, prog: TermId, env: TermId| -> Result<Step, CombError> {
        let b = cp.arena().ty_bool();
        let isa_ty = ty_isa_table(cp.arena_mut());
        let prog_ty = ty_ct_prog(cp.arena_mut());
        let env_ty = ty_ct_env(cp.arena_mut());
        ref_unfold_3(
            cp,
            constant_time_secrets_unfold,
            C_CONSTANT_TIME_SECRETS,
            [isa_ty, prog_ty, env_ty],
            b,
            &mk_constant_time_secrets_rhs,
            [isa, prog, env],
        )
    };

    let ref_leak_trace_unfold = |cp: &mut CombProof<'_>,
                                 isa: TermId,
                                 prog: TermId,
                                 s: TermId,
                                 fuel: TermId|
     -> Result<Step, CombError> {
        let nat = ty_nat(cp.arena_mut());
        let isa_ty = ty_isa_table(cp.arena_mut());
        let prog_ty = ty_ct_prog(cp.arena_mut());
        let st_ty = ty_ct_state(cp.arena_mut());
        let tr_ty = ty_leak_trace(cp.arena_mut());
        let v0 = cp.arena_mut().mk_fvar(0, isa_ty);
        let v1 = cp.arena_mut().mk_fvar(1, prog_ty);
        let v2 = cp.arena_mut().mk_fvar(2, st_ty);
        let v3 = cp.arena_mut().mk_fvar(3, nat);
        let lhs = mk_leak_trace(cp.arena_mut(), v0, v1, v2, v3);
        let ex = mk_ct_exec(cp.arena_mut(), v0, v1, v2, v3);
        let rhs = mk_snd(cp.arena_mut(), st_ty, tr_ty, ex);
        let schema = cp.arena_mut().mk_eq_typed(tr_ty, lhs, rhs);
        let r = cp.ref_thm(leak_trace_unfold, schema);
        Ok(cp.inst_term(
            r,
            vec![(0, isa_ty, isa), (1, prog_ty, prog), (2, st_ty, s), (3, nat, fuel)],
        ))
    };

    let ref_exec_state_unfold = |cp: &mut CombProof<'_>,
                                 isa: TermId,
                                 prog: TermId,
                                 s: TermId,
                                 fuel: TermId|
     -> Result<Step, CombError> {
        let nat = ty_nat(cp.arena_mut());
        let isa_ty = ty_isa_table(cp.arena_mut());
        let prog_ty = ty_ct_prog(cp.arena_mut());
        let st_ty = ty_ct_state(cp.arena_mut());
        let tr_ty = ty_leak_trace(cp.arena_mut());
        let v0 = cp.arena_mut().mk_fvar(0, isa_ty);
        let v1 = cp.arena_mut().mk_fvar(1, prog_ty);
        let v2 = cp.arena_mut().mk_fvar(2, st_ty);
        let v3 = cp.arena_mut().mk_fvar(3, nat);
        let lhs = mk_ct_exec_state(cp.arena_mut(), v0, v1, v2, v3);
        let ex = mk_ct_exec(cp.arena_mut(), v0, v1, v2, v3);
        let rhs = mk_fst(cp.arena_mut(), st_ty, tr_ty, ex);
        let schema = cp.arena_mut().mk_eq_typed(st_ty, lhs, rhs);
        let r = cp.ref_thm(ct_exec_state_unfold, schema);
        Ok(cp.inst_term(
            r,
            vec![(0, isa_ty, isa), (1, prog_ty, prog), (2, st_ty, s), (3, nat, fuel)],
        ))
    };

    let ref_ct_exec_nil = |cp: &mut CombProof<'_>, isa: TermId, s: TermId, fuel: TermId| -> Step {
        let nat = ty_nat(cp.arena_mut());
        let isa_ty = ty_isa_table(cp.arena_mut());
        let ity = ty_ct_instr(cp.arena_mut());
        let st_ty = ty_ct_state(cp.arena_mut());
        let ev = ty_leak_event(cp.arena_mut());
        let tr_ty = ty_leak_trace(cp.arena_mut());
        let res_ty = ty_pair(cp.arena_mut(), st_ty, tr_ty);
        let v0 = cp.arena_mut().mk_fvar(0, isa_ty);
        let v1 = cp.arena_mut().mk_fvar(1, st_ty);
        let v2 = cp.arena_mut().mk_fvar(2, nat);
        let nil_p = mk_nil(cp.arena_mut(), ity);
        let nil_tr = mk_nil(cp.arena_mut(), ev);
        let lhs = mk_ct_exec(cp.arena_mut(), v0, nil_p, v1, v2);
        let rhs = mk_pair(cp.arena_mut(), st_ty, tr_ty, v1, nil_tr);
        let schema = cp.arena_mut().mk_eq_typed(res_ty, lhs, rhs);
        let r = cp.ref_thm(ct_exec_nil, schema);
        cp.inst_term(r, vec![(0, isa_ty, isa), (1, st_ty, s), (2, nat, fuel)])
    };

    let ref_ct_exec_cons_zero = |cp: &mut CombProof<'_>, isa: TermId, i: TermId, rest: TermId, s: TermId| -> Step {
        let isa_ty = ty_isa_table(cp.arena_mut());
        let ity = ty_ct_instr(cp.arena_mut());
        let prog_ty = ty_ct_prog(cp.arena_mut());
        let st_ty = ty_ct_state(cp.arena_mut());
        let ev = ty_leak_event(cp.arena_mut());
        let tr_ty = ty_leak_trace(cp.arena_mut());
        let res_ty = ty_pair(cp.arena_mut(), st_ty, tr_ty);
        let v0 = cp.arena_mut().mk_fvar(0, isa_ty);
        let v1 = cp.arena_mut().mk_fvar(1, ity);
        let v2 = cp.arena_mut().mk_fvar(2, prog_ty);
        let v3 = cp.arena_mut().mk_fvar(3, st_ty);
        let nz = mk_nat_zero(cp.arena_mut());
        let c_ir = mk_cons(cp.arena_mut(), ity, v1, v2);
        let nil_tr = mk_nil(cp.arena_mut(), ev);
        let lhs = mk_ct_exec(cp.arena_mut(), v0, c_ir, v3, nz);
        let rhs = mk_pair(cp.arena_mut(), st_ty, tr_ty, v3, nil_tr);
        let schema = cp.arena_mut().mk_eq_typed(res_ty, lhs, rhs);
        let r = cp.ref_thm(ct_exec_cons_zero, schema);
        cp.inst_term(r, vec![(0, isa_ty, isa), (1, ity, i), (2, prog_ty, rest), (3, st_ty, s)])
    };

    let ref_ct_exec_cons_suc = |cp: &mut CombProof<'_>,
                                isa: TermId,
                                i: TermId,
                                rest: TermId,
                                s: TermId,
                                k: TermId|
     -> Step {
        let nat = ty_nat(cp.arena_mut());
        let isa_ty = ty_isa_table(cp.arena_mut());
        let ity = ty_ct_instr(cp.arena_mut());
        let prog_ty = ty_ct_prog(cp.arena_mut());
        let st_ty = ty_ct_state(cp.arena_mut());
        let ev = ty_leak_event(cp.arena_mut());
        let tr_ty = ty_leak_trace(cp.arena_mut());
        let res_ty = ty_pair(cp.arena_mut(), st_ty, tr_ty);
        let v0 = cp.arena_mut().mk_fvar(0, isa_ty);
        let v1 = cp.arena_mut().mk_fvar(1, ity);
        let v2 = cp.arena_mut().mk_fvar(2, prog_ty);
        let v3 = cp.arena_mut().mk_fvar(3, st_ty);
        let v4 = cp.arena_mut().mk_fvar(4, nat);
        let sk = mk_nat_suc(cp.arena_mut(), v4);
        let c_ir = mk_cons(cp.arena_mut(), ity, v1, v2);
        let lhs = mk_ct_exec(cp.arena_mut(), v0, c_ir, v3, sk);
        let s1 = mk_ct_step_state(cp.arena_mut(), v0, v1, v3);
        let rec = mk_ct_exec(cp.arena_mut(), v0, v2, s1, v4);
        let r_st = mk_fst(cp.arena_mut(), st_ty, tr_ty, rec);
        let r_tr = mk_snd(cp.arena_mut(), st_ty, tr_ty, rec);
        let ev_opt = mk_ct_step_leak(cp.arena_mut(), v0, v1, v3);
        let vev = cp.arena_mut().mk_fvar(21, ev);
        let c_ev = mk_cons(cp.arena_mut(), ev, vev, r_tr);
        let some_lam = mk_lam(cp.arena_mut(), 21, ev, c_ev);
        let tr_out = mk_opt_case(cp.arena_mut(), ev, tr_ty, ev_opt, r_tr, some_lam);
        let rhs = mk_pair(cp.arena_mut(), st_ty, tr_ty, r_st, tr_out);
        let schema = cp.arena_mut().mk_eq_typed(res_ty, lhs, rhs);
        let r = cp.ref_thm(ct_exec_cons_suc, schema);
        cp.inst_term(
            r,
            vec![
                (0, isa_ty, isa),
                (1, ity, i),
                (2, prog_ty, rest),
                (3, st_ty, s),
                (4, nat, k),
            ],
        )
    };

    // ct_with_post_implies_ct: ConstantTimeWithPost isa prog ein eout ==> ConstantTimeSecrets isa prog ein
    let ct_with_post_implies_ct = admit_factored_thm(core, register_constant_time_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let isa_ty = ty_isa_table(cp.arena_mut());
        let prog_ty = ty_ct_prog(cp.arena_mut());
        let env_ty = ty_ct_env(cp.arena_mut());
        let st_ty = ty_ct_state(cp.arena_mut());
        let visa = cp.arena_mut().mk_fvar(0, isa_ty);
        let vprog = cp.arena_mut().mk_fvar(1, prog_ty);
        let vein = cp.arena_mut().mk_fvar(2, env_ty);
        let veout = cp.arena_mut().mk_fvar(3, env_ty);
        let vs1 = cp.arena_mut().mk_fvar(4, st_ty);
        let vs2 = cp.arena_mut().mk_fvar(5, st_ty);
        let vfuel = cp.arena_mut().mk_fvar(6, nat);

        let h_tm = mk_ct_with_post(cp.arena_mut(), visa, vprog, vein, veout);
        let h = cp.assume(h_tm);
        let u_wp = ref_ct_with_post_unfold(cp, visa, vprog, vein, veout)?;
        let wp_b = cp.eq_mp(u_wp, h)?;
        let s1 = cp.forall_elim(&l, wp_b, vs1)?;
        let s2 = cp.forall_elim(&l, s1, vs2)?;
        let leq_tm = mk_low_equiv(cp.arena_mut(), vein, vs1, vs2);
        let h_leq = cp.assume(leq_tm);
        let both = cp.mp(&l, s2, h_leq)?;
        let all_f = cp.conj_l(&l, both)?;
        let tr_eq = cp.forall_elim(&l, all_f, vfuel)?;
        let imp = cp.disch(&l, leq_tm, tr_eq)?;
        let f3 = cp.forall_intro(&l, 6, nat, imp)?;
        let f2 = cp.forall_intro(&l, 5, st_ty, f3)?;
        let f1 = cp.forall_intro(&l, 4, st_ty, f2)?;
        let u_ct = ref_cts_unfold(cp, visa, vprog, vein)?;
        let cts = cp.eq_mp_rev(u_ct, f1)?;
        cp.disch(&l, h_tm, cts)
    })?;

    // ct_with_post_weaken: ct_env_le eout eout2 ==> ConstantTimeWithPost isa prog ein eout ==> ConstantTimeWithPost isa prog ein eout2
    let ct_with_post_weaken = admit_factored_thm(core, register_constant_time_sigs, |cp| {
        let isa_ty = ty_isa_table(cp.arena_mut());
        let ity = ty_ct_instr(cp.arena_mut());
        let prog_ty = ty_ct_prog(cp.arena_mut());
        let env_ty = ty_ct_env(cp.arena_mut());
        let st_ty = ty_ct_state(cp.arena_mut());
        let visa = cp.arena_mut().mk_fvar(0, isa_ty);
        let vprog = cp.arena_mut().mk_fvar(1, prog_ty);
        let vein = cp.arena_mut().mk_fvar(2, env_ty);
        let veout = cp.arena_mut().mk_fvar(3, env_ty);
        let veout2 = cp.arena_mut().mk_fvar(4, env_ty);
        let vs1 = cp.arena_mut().mk_fvar(5, st_ty);
        let vs2 = cp.arena_mut().mk_fvar(6, st_ty);

        let h_le_tm = mk_ct_env_le(cp.arena_mut(), veout, veout2);
        let h_wp_tm = mk_ct_with_post(cp.arena_mut(), visa, vprog, vein, veout);
        let h_le = cp.assume(h_le_tm);
        let h_wp = cp.assume(h_wp_tm);

        let u1 = ref_ct_with_post_unfold(cp, visa, vprog, vein, veout)?;
        let wp_b = cp.eq_mp(u1, h_wp)?;
        let s1 = cp.forall_elim(&l, wp_b, vs1)?;
        let s2 = cp.forall_elim(&l, s1, vs2)?;
        let leq_tm = mk_low_equiv(cp.arena_mut(), vein, vs1, vs2);
        let h_leq = cp.assume(leq_tm);
        let both = cp.mp(&l, s2, h_leq)?;
        let tr_eq = cp.conj_l(&l, both)?;
        let post1 = cp.conj_r(&l, both)?;

        let len_p = mk_list_len(cp.arena_mut(), ity, vprog);
        let es1 = mk_ct_exec_state(cp.arena_mut(), visa, vprog, vs1, len_p);
        let es2 = mk_ct_exec_state(cp.arena_mut(), visa, vprog, vs2, len_p);
        let wk_s = {
            let e0 = cp.arena_mut().mk_fvar(0, env_ty);
            let e1 = cp.arena_mut().mk_fvar(1, env_ty);
            let x1 = cp.arena_mut().mk_fvar(2, st_ty);
            let x2 = cp.arena_mut().mk_fvar(3, st_ty);
            let p0 = mk_ct_env_le(cp.arena_mut(), e0, e1);
            let p1 = mk_low_equiv(cp.arena_mut(), e0, x1, x2);
            let p2 = mk_low_equiv(cp.arena_mut(), e1, x1, x2);
            let i2 = mk_c_imp(cp.arena_mut(), p1, p2);
            mk_c_imp(cp.arena_mut(), p0, i2)
        };
        let wk = cp.use_lemma(
            low_equiv_weaken,
            wk_s,
            vec![],
            vec![(0, env_ty, veout), (1, env_ty, veout2), (2, st_ty, es1), (3, st_ty, es2)],
        )?;
        let post2 = cp.mp_many(&l, wk, &[h_le, post1])?;
        let both2 = cp.conj(&l, tr_eq, post2)?;
        let imp = cp.disch(&l, leq_tm, both2)?;
        let f2 = cp.forall_intro(&l, 6, st_ty, imp)?;
        let f1 = cp.forall_intro(&l, 5, st_ty, f2)?;
        let u2 = ref_ct_with_post_unfold(cp, visa, vprog, vein, veout2)?;
        let wp2 = cp.eq_mp_rev(u2, f1)?;
        let d2 = cp.disch(&l, h_wp_tm, wp2)?;
        cp.disch(&l, h_le_tm, d2)
    })?;

    // ct_taint_check_sound_full:
    // ct_taint_check isa prog env ==> ConstantTimeWithPost isa prog env (ct_taint_final isa prog env)
    let ct_taint_check_sound_full = admit_factored_thm(core, register_constant_time_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let b = cp.arena().ty_bool();
        let isa_ty = ty_isa_table(cp.arena_mut());
        let ity = ty_ct_instr(cp.arena_mut());
        let prog_ty = ty_ct_prog(cp.arena_mut());
        let env_ty = ty_ct_env(cp.arena_mut());
        let st_ty = ty_ct_state(cp.arena_mut());
        let ev = ty_leak_event(cp.arena_mut());
        let tr_ty = ty_leak_trace(cp.arena_mut());

        let visa = cp.arena_mut().mk_fvar(0, isa_ty);
        let vprog = cp.arena_mut().mk_fvar(1, prog_ty);
        let venv = cp.arena_mut().mk_fvar(2, env_ty);

        // Induction predicate P(p) := ∀ e. ct_taint_check isa p e ==> ConstantTimeWithPost isa p e (ct_taint_final isa p e)
        let vp = cp.arena_mut().mk_fvar(10, prog_ty);
        let ve = cp.arena_mut().mk_fvar(11, env_ty);
        let pred_body = {
            let chk = mk_ct_taint_check(cp.arena_mut(), visa, vp, ve);
            let fin = mk_ct_taint_final(cp.arena_mut(), visa, vp, ve);
            let wp = mk_ct_with_post(cp.arena_mut(), visa, vp, ve, fin);
            let imp = mk_c_imp(cp.arena_mut(), chk, wp);
            mk_c_forall(cp.arena_mut(), 11, env_ty, imp)
        };
        let pred = mk_lam(cp.arena_mut(), 10, prog_ty, pred_body);

        // Base case: p = Nil
        let th_nil = {
            let nil_p = mk_nil(cp.arena_mut(), ity);
            let chk_tm = mk_ct_taint_check(cp.arena_mut(), visa, nil_p, ve);
            let vs1 = cp.arena_mut().mk_fvar(12, st_ty);
            let vs2 = cp.arena_mut().mk_fvar(13, st_ty);
            let vfuel = cp.arena_mut().mk_fvar(14, nat);
            let leq_tm = mk_low_equiv(cp.arena_mut(), ve, vs1, vs2);
            let h_leq = cp.assume(leq_tm);

            // leak_trace isa Nil s1 fuel = Nil = leak_trace isa Nil s2 fuel
            let tr_eq = {
                let u1 = ref_leak_trace_unfold(cp, visa, nil_p, vs1, vfuel)?;
                let u2 = ref_leak_trace_unfold(cp, visa, nil_p, vs2, vfuel)?;
                let e1 = ref_ct_exec_nil(cp, visa, vs1, vfuel);
                let e2 = ref_ct_exec_nil(cp, visa, vs2, vfuel);
                let snd_c = cp.arena_mut().mk_const(C_SND, vec![st_ty, tr_ty]);
                let nil_tr = mk_nil(cp.arena_mut(), ev);
                let s1_a = cp.app_eq(snd_c, e1)?;
                let s1_b = cp.snd_pair(&l, st_ty, tr_ty, vs1, nil_tr)?;
                let s2_a = cp.app_eq(snd_c, e2)?;
                let s2_b = cp.snd_pair(&l, st_ty, tr_ty, vs2, nil_tr)?;
                let t1 = cp.trans_chain(&[u1, s1_a, s1_b])?;
                let t2 = cp.trans_chain(&[u2, s2_a, s2_b])?;
                let t2s = cp.sym(t2)?;
                let eq = cp.trans(t1, t2s)?;
                cp.forall_intro(&l, 14, nat, eq)?
            };
            // post state: ct_exec_state isa Nil s1 (len Nil) = s1, and ct_taint_final isa Nil e = e
            let post_leq = {
                let len_nil = mk_list_len(cp.arena_mut(), ity, nil_p);
                let u1 = ref_exec_state_unfold(cp, visa, nil_p, vs1, len_nil)?;
                let u2 = ref_exec_state_unfold(cp, visa, nil_p, vs2, len_nil)?;
                let e1 = ref_ct_exec_nil(cp, visa, vs1, len_nil);
                let e2 = ref_ct_exec_nil(cp, visa, vs2, len_nil);
                let fst_c = cp.arena_mut().mk_const(C_FST, vec![st_ty, tr_ty]);
                let nil_tr = mk_nil(cp.arena_mut(), ev);
                let f1_a = cp.app_eq(fst_c, e1)?;
                let f1_b = cp.fst_pair(&l, st_ty, tr_ty, vs1, nil_tr)?;
                let f1 = cp.trans_chain(&[u1, f1_a, f1_b])?;
                let f2_a = cp.app_eq(fst_c, e2)?;
                let f2_b = cp.fst_pair(&l, st_ty, tr_ty, vs2, nil_tr)?;
                let f2 = cp.trans_chain(&[u2, f2_a, f2_b])?;
                let fin_s = {
                    let a0 = cp.arena_mut().mk_fvar(0, isa_ty);
                    let a1 = cp.arena_mut().mk_fvar(1, env_ty);
                    let lhs = mk_ct_taint_final(cp.arena_mut(), a0, nil_p, a1);
                    cp.arena_mut().mk_eq_typed(env_ty, lhs, a1)
                };
                let fin_eq = cp.use_lemma(ct_taint_final_nil, fin_s, vec![], vec![(0, isa_ty, visa), (1, env_ty, ve)])?;
                let leq_c = cp.arena_mut().mk_const0(C_LOW_EQUIV);
                let rw = cp.app_many_eq(leq_c, &[fin_eq, f1, f2])?;
                cp.eq_mp_rev(rw, h_leq)?
            };
            let both = cp.conj(&l, tr_eq, post_leq)?;
            let imp_leq = cp.disch(&l, leq_tm, both)?;
            let f2 = cp.forall_intro(&l, 13, st_ty, imp_leq)?;
            let f1 = cp.forall_intro(&l, 12, st_ty, f2)?;
            let fin_nil = mk_ct_taint_final(cp.arena_mut(), visa, nil_p, ve);
            let u_wp = ref_ct_with_post_unfold(cp, visa, nil_p, ve, fin_nil)?;
            let wp = cp.eq_mp_rev(u_wp, f1)?;
            let d = cp.disch(&l, chk_tm, wp)?;
            let all_e = cp.forall_intro(&l, 11, env_ty, d)?;
            let b_nil = cp.beta(pred, nil_p)?;
            cp.eq_mp_rev(b_nil, all_e)?
        };

        // Step case: p = Cons vi vrest
        let th_cons = {
            let vi = cp.arena_mut().mk_fvar(15, ity);
            let vrest = cp.arena_mut().mk_fvar(16, prog_ty);
            let c_ir = mk_cons(cp.arena_mut(), ity, vi, vrest);
            let ih_tm = cp.arena_mut().mk_app(pred, vrest);
            let ih_raw = cp.assume(ih_tm);
            let b_ih = cp.beta(pred, vrest)?;
            let ih = cp.eq_mp(b_ih, ih_raw)?;

            let chk_c_tm = mk_ct_taint_check(cp.arena_mut(), visa, c_ir, ve);
            let h_chk_c = cp.assume(chk_c_tm);
            // Unfold ct_taint_check on Cons
            let chk_cons_s = {
                let a0 = cp.arena_mut().mk_fvar(0, isa_ty);
                let a1 = cp.arena_mut().mk_fvar(1, ity);
                let a2 = cp.arena_mut().mk_fvar(2, prog_ty);
                let a3 = cp.arena_mut().mk_fvar(3, env_ty);
                let c0 = mk_cons(cp.arena_mut(), ity, a1, a2);
                let lhs = mk_ct_taint_check(cp.arena_mut(), a0, c0, a3);
                let ci = mk_ct_check_instr(cp.arena_mut(), a0, a3, a1);
                let e1 = mk_ct_taint_step(cp.arena_mut(), a0, a3, a1);
                let cr = mk_ct_taint_check(cp.arena_mut(), a0, a2, e1);
                let rhs = mk_c_and(cp.arena_mut(), ci, cr);
                cp.arena_mut().mk_eq_typed(b, lhs, rhs)
            };
            let chk_u = cp.use_lemma(
                ct_taint_check_cons,
                chk_cons_s,
                vec![],
                vec![(0, isa_ty, visa), (1, ity, vi), (2, prog_ty, vrest), (3, env_ty, ve)],
            )?;
            let chk_both = cp.eq_mp(chk_u, h_chk_c)?;
            let h_chk_i = cp.conj_l(&l, chk_both)?;
            let h_chk_rest = cp.conj_r(&l, chk_both)?;

            let e1 = mk_ct_taint_step(cp.arena_mut(), visa, ve, vi);
            let ih_e1 = cp.forall_elim(&l, ih, e1)?;
            let wp_rest = cp.mp(&l, ih_e1, h_chk_rest)?;
            let fin_rest = mk_ct_taint_final(cp.arena_mut(), visa, vrest, e1);
            let u_wp_rest = ref_ct_with_post_unfold(cp, visa, vrest, e1, fin_rest)?;
            let wp_rest_b = cp.eq_mp(u_wp_rest, wp_rest)?;

            let vs1 = cp.arena_mut().mk_fvar(17, st_ty);
            let vs2 = cp.arena_mut().mk_fvar(18, st_ty);
            let leq_tm = mk_low_equiv(cp.arena_mut(), ve, vs1, vs2);
            let h_leq = cp.assume(leq_tm);

            // Apply ct_step_sound
            let step_s = {
                let a0 = cp.arena_mut().mk_fvar(0, isa_ty);
                let a1 = cp.arena_mut().mk_fvar(1, env_ty);
                let a2 = cp.arena_mut().mk_fvar(2, ity);
                let a3 = cp.arena_mut().mk_fvar(3, st_ty);
                let a4 = cp.arena_mut().mk_fvar(4, st_ty);
                let h1 = mk_ct_check_instr(cp.arena_mut(), a0, a1, a2);
                let h2 = mk_low_equiv(cp.arena_mut(), a1, a3, a4);
                let l1 = mk_ct_step_leak(cp.arena_mut(), a0, a2, a3);
                let l2 = mk_ct_step_leak(cp.arena_mut(), a0, a2, a4);
                let opt_ev = ty_option(cp.arena_mut(), ev);
                let eq_l = cp.arena_mut().mk_eq_typed(opt_ev, l1, l2);
                let ts = mk_ct_taint_step(cp.arena_mut(), a0, a1, a2);
                let ss1 = mk_ct_step_state(cp.arena_mut(), a0, a2, a3);
                let ss2 = mk_ct_step_state(cp.arena_mut(), a0, a2, a4);
                let leq_n = mk_low_equiv(cp.arena_mut(), ts, ss1, ss2);
                let both = mk_c_and(cp.arena_mut(), eq_l, leq_n);
                let i2 = mk_c_imp(cp.arena_mut(), h2, both);
                mk_c_imp(cp.arena_mut(), h1, i2)
            };
            let st_snd = cp.use_lemma(
                ct_step_sound,
                step_s,
                vec![],
                vec![
                    (0, isa_ty, visa),
                    (1, env_ty, ve),
                    (2, ity, vi),
                    (3, st_ty, vs1),
                    (4, st_ty, vs2),
                ],
            )?;
            let step_both = cp.mp_many(&l, st_snd, &[h_chk_i, h_leq])?;
            let eq_ev = cp.conj_l(&l, step_both)?;
            let leq_s1 = cp.conj_r(&l, step_both)?;

            let s1_n = mk_ct_step_state(cp.arena_mut(), visa, vi, vs1);
            let s2_n = mk_ct_step_state(cp.arena_mut(), visa, vi, vs2);
            let wr1 = cp.forall_elim(&l, wp_rest_b, s1_n)?;
            let wr2 = cp.forall_elim(&l, wr1, s2_n)?;
            let rest_both = cp.mp(&l, wr2, leq_s1)?;
            let rest_tr_all = cp.conj_l(&l, rest_both)?;
            let rest_post = cp.conj_r(&l, rest_both)?;

            let tr_all = {
                let vf = cp.arena_mut().mk_fvar(19, nat);
                let lt1 = mk_leak_trace(cp.arena_mut(), visa, c_ir, vs1, vf);
                let lt2 = mk_leak_trace(cp.arena_mut(), visa, c_ir, vs2, vf);
                let eq_lt = cp.arena_mut().mk_eq_typed(tr_ty, lt1, lt2);
                let fpred = mk_lam(cp.arena_mut(), 19, nat, eq_lt);
                let nz = mk_nat_zero(cp.arena_mut());
                let f_zero = {
                    let u1 = ref_leak_trace_unfold(cp, visa, c_ir, vs1, nz)?;
                    let u2 = ref_leak_trace_unfold(cp, visa, c_ir, vs2, nz)?;
                    let e1 = ref_ct_exec_cons_zero(cp, visa, vi, vrest, vs1);
                    let e2 = ref_ct_exec_cons_zero(cp, visa, vi, vrest, vs2);
                    let snd_c = cp.arena_mut().mk_const(C_SND, vec![st_ty, tr_ty]);
                    let nil_tr = mk_nil(cp.arena_mut(), ev);
                    let t1a = cp.app_eq(snd_c, e1)?;
                    let t1b = cp.snd_pair(&l, st_ty, tr_ty, vs1, nil_tr)?;
                    let t1 = cp.trans_chain(&[u1, t1a, t1b])?;
                    let t2a = cp.app_eq(snd_c, e2)?;
                    let t2b = cp.snd_pair(&l, st_ty, tr_ty, vs2, nil_tr)?;
                    let t2 = cp.trans_chain(&[u2, t2a, t2b])?;
                    let t2s = cp.sym(t2)?;
                    let eq_z = cp.trans(t1, t2s)?;
                    let b_z = cp.beta(fpred, nz)?;
                    cp.eq_mp_rev(b_z, eq_z)?
                };
                let f_suc = {
                    let vk = cp.arena_mut().mk_fvar(20, nat);
                    let sk = mk_nat_suc(cp.arena_mut(), vk);
                    let ih_f_tm = cp.arena_mut().mk_app(fpred, vk);
                    let u1 = ref_leak_trace_unfold(cp, visa, c_ir, vs1, sk)?;
                    let u2 = ref_leak_trace_unfold(cp, visa, c_ir, vs2, sk)?;
                    let e1 = ref_ct_exec_cons_suc(cp, visa, vi, vrest, vs1, vk);
                    let e2 = ref_ct_exec_cons_suc(cp, visa, vi, vrest, vs2, vk);
                    let snd_c = cp.arena_mut().mk_const(C_SND, vec![st_ty, tr_ty]);
                    let (_, _, r1_pair) = cp.arena().dest_eq(e1.concl)?;
                    let (p1_a, tr1_out) = dest_app(cp.arena(), r1_pair)?;
                    let (_, st1_out) = dest_app(cp.arena(), p1_a)?;
                    let (_, _, r2_pair) = cp.arena().dest_eq(e2.concl)?;
                    let (p2_a, tr2_out) = dest_app(cp.arena(), r2_pair)?;
                    let (_, st2_out) = dest_app(cp.arena(), p2_a)?;
                    let t1a = cp.app_eq(snd_c, e1)?;
                    let t1b = cp.snd_pair(&l, st_ty, tr_ty, st1_out, tr1_out)?;
                    let t1 = cp.trans_chain(&[u1, t1a, t1b])?;
                    let t2a = cp.app_eq(snd_c, e2)?;
                    let t2b = cp.snd_pair(&l, st_ty, tr_ty, st2_out, tr2_out)?;
                    let t2 = cp.trans_chain(&[u2, t2a, t2b])?;
                    let rt_eq = cp.forall_elim(&l, rest_tr_all, vk)?;
                    let ur1 = ref_leak_trace_unfold(cp, visa, vrest, s1_n, vk)?;
                    let ur2 = ref_leak_trace_unfold(cp, visa, vrest, s2_n, vk)?;
                    let ur1s = cp.sym(ur1)?;
                    let r_tr_eq = cp.trans_chain(&[ur1s, rt_eq, ur2])?;
                    let vev = cp.arena_mut().mk_fvar(21, ev);
                    let cons_c = cp.arena_mut().mk_const(C_CONS, vec![ev]);
                    let r_vev = cp.refl(vev)?;
                    let c_eq = cp.app2_eq(cons_c, r_vev, r_tr_eq)?;
                    let lam_eq = cp.abs(21, ev, c_eq)?;
                    let oc_c = cp.arena_mut().mk_const(C_OPT_CASE, vec![ev, tr_ty]);
                    let out_eq = cp.app_many_eq(oc_c, &[eq_ev, r_tr_eq, lam_eq])?;
                    let t2s = cp.sym(t2)?;
                    let eq_sk = cp.trans_chain(&[t1, out_eq, t2s])?;
                    let b_sk = cp.beta(fpred, sk)?;
                    let p_sk = cp.eq_mp_rev(b_sk, eq_sk)?;
                    let d = cp.disch(&l, ih_f_tm, p_sk)?;
                    cp.forall_intro(&l, 20, nat, d)?
                };
                cp.nat_ind(&nl, fpred, f_zero, f_suc)?
            };

            let post_leq = {
                let len_c = mk_list_len(cp.arena_mut(), ity, c_ir);
                let len_r = mk_list_len(cp.arena_mut(), ity, vrest);
                let len_eq = ref_list_len_cons(cp, &na, ity, vi, vrest)?;
                let exs_c = cp.arena_mut().mk_const0(C_CT_EXEC_STATE);
                let fst_c = cp.arena_mut().mk_const(C_FST, vec![st_ty, tr_ty]);
                let slen = mk_nat_suc(cp.arena_mut(), len_r);

                let reduce_st = |cp: &mut CombProof<'_>, s_tm: TermId, sn_tm: TermId| -> Result<Step, CombError> {
                    let r_isa = cp.refl(visa)?;
                    let r_c = cp.refl(c_ir)?;
                    let r_s = cp.refl(s_tm)?;
                    let e_len = cp.app_many_eq(exs_c, &[r_isa, r_c, r_s, len_eq])?;
                    let u = ref_exec_state_unfold(cp, visa, c_ir, s_tm, slen)?;
                    let ec = ref_ct_exec_cons_suc(cp, visa, vi, vrest, s_tm, len_r);
                    let (_, _, r_pair) = cp.arena().dest_eq(ec.concl)?;
                    let (p_a, tr_out) = dest_app(cp.arena(), r_pair)?;
                    let (_, st_out) = dest_app(cp.arena(), p_a)?;
                    let fst_ec = cp.app_eq(fst_c, ec)?;
                    let fp = cp.fst_pair(&l, st_ty, tr_ty, st_out, tr_out)?;
                    let ur = ref_exec_state_unfold(cp, visa, vrest, sn_tm, len_r)?;
                    let ur_s = cp.sym(ur)?;
                    cp.trans_chain(&[e_len, u, fst_ec, fp, ur_s])
                };
                let st1_red = reduce_st(cp, vs1, s1_n)?;
                let st2_red = reduce_st(cp, vs2, s2_n)?;
                let fin_s = {
                    let a0 = cp.arena_mut().mk_fvar(0, isa_ty);
                    let a1 = cp.arena_mut().mk_fvar(1, ity);
                    let a2 = cp.arena_mut().mk_fvar(2, prog_ty);
                    let a3 = cp.arena_mut().mk_fvar(3, env_ty);
                    let c0 = mk_cons(cp.arena_mut(), ity, a1, a2);
                    let lhs = mk_ct_taint_final(cp.arena_mut(), a0, c0, a3);
                    let ts = mk_ct_taint_step(cp.arena_mut(), a0, a3, a1);
                    let rhs = mk_ct_taint_final(cp.arena_mut(), a0, a2, ts);
                    cp.arena_mut().mk_eq_typed(env_ty, lhs, rhs)
                };
                let fin_eq = cp.use_lemma(
                    ct_taint_final_cons,
                    fin_s,
                    vec![],
                    vec![(0, isa_ty, visa), (1, ity, vi), (2, prog_ty, vrest), (3, env_ty, ve)],
                )?;
                let leq_c = cp.arena_mut().mk_const0(C_LOW_EQUIV);
                let rw = cp.app_many_eq(leq_c, &[fin_eq, st1_red, st2_red])?;
                let _ = len_c;
                cp.eq_mp_rev(rw, rest_post)?
            };

            let both = cp.conj(&l, tr_all, post_leq)?;
            let imp_leq = cp.disch(&l, leq_tm, both)?;
            let f2 = cp.forall_intro(&l, 18, st_ty, imp_leq)?;
            let f1 = cp.forall_intro(&l, 17, st_ty, f2)?;
            let fin_c = mk_ct_taint_final(cp.arena_mut(), visa, c_ir, ve);
            let u_wp = ref_ct_with_post_unfold(cp, visa, c_ir, ve, fin_c)?;
            let wp_c = cp.eq_mp_rev(u_wp, f1)?;
            let d_chk = cp.disch(&l, chk_c_tm, wp_c)?;
            let all_e = cp.forall_intro(&l, 11, env_ty, d_chk)?;
            let b_c = cp.beta(pred, c_ir)?;
            let p_c = cp.eq_mp_rev(b_c, all_e)?;
            let imp_ih = cp.disch(&l, ih_tm, p_c)?;
            let f_rest = cp.forall_intro(&l, 16, prog_ty, imp_ih)?;
            cp.forall_intro(&l, 15, ity, f_rest)?
        };

        let all_p = cp.list_ind(&nl, ity, pred, th_nil, th_cons)?;
        let at_prog_b = cp.forall_elim(&l, all_p, vprog)?;
        cp.forall_elim(&l, at_prog_b, venv)
    })?;

    // ct_taint_check_implies_constant_time:
    // ct_taint_check isa prog env ==> ConstantTimeSecrets isa prog env
    let ct_taint_check_implies_constant_time =
        admit_factored_thm(core, register_constant_time_sigs, |cp| {
            let isa_ty = ty_isa_table(cp.arena_mut());
            let prog_ty = ty_ct_prog(cp.arena_mut());
            let env_ty = ty_ct_env(cp.arena_mut());
            let visa = cp.arena_mut().mk_fvar(0, isa_ty);
            let vprog = cp.arena_mut().mk_fvar(1, prog_ty);
            let venv = cp.arena_mut().mk_fvar(2, env_ty);
            let h_tm = mk_ct_taint_check(cp.arena_mut(), visa, vprog, venv);
            let h = cp.assume(h_tm);
            let fin = mk_ct_taint_final(cp.arena_mut(), visa, vprog, venv);
            let wp_tm = mk_ct_with_post(cp.arena_mut(), visa, vprog, venv, fin);
            let sf_s = mk_c_imp(cp.arena_mut(), h_tm, wp_tm);
            let sf = cp.ref_thm(ct_taint_check_sound_full, sf_s);
            let wp = cp.mp(&l, sf, h)?;
            let imp_s = {
                let a0 = cp.arena_mut().mk_fvar(0, isa_ty);
                let a1 = cp.arena_mut().mk_fvar(1, prog_ty);
                let a2 = cp.arena_mut().mk_fvar(2, env_ty);
                let a3 = cp.arena_mut().mk_fvar(3, env_ty);
                let lhs = mk_ct_with_post(cp.arena_mut(), a0, a1, a2, a3);
                let rhs = mk_constant_time_secrets(cp.arena_mut(), a0, a1, a2);
                mk_c_imp(cp.arena_mut(), lhs, rhs)
            };
            let imp = cp.use_lemma(
                ct_with_post_implies_ct,
                imp_s,
                vec![],
                vec![(0, isa_ty, visa), (1, prog_ty, vprog), (2, env_ty, venv), (3, env_ty, fin)],
            )?;
            let cts = cp.mp(&l, imp, wp)?;
            cp.disch(&l, h_tm, cts)
        })?;

    // ct_exec_append_le: fuel <= list_len p1 ==> ct_exec isa (append p1 p2) s fuel = ct_exec isa p1 s fuel
    let ct_exec_append_le = admit_factored_thm(core, register_constant_time_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let isa_ty = ty_isa_table(cp.arena_mut());
        let ity = ty_ct_instr(cp.arena_mut());
        let prog_ty = ty_ct_prog(cp.arena_mut());
        let st_ty = ty_ct_state(cp.arena_mut());
        let tr_ty = ty_leak_trace(cp.arena_mut());
        let res_ty = ty_pair(cp.arena_mut(), st_ty, tr_ty);

        let visa = cp.arena_mut().mk_fvar(0, isa_ty);
        let vp1 = cp.arena_mut().mk_fvar(1, prog_ty);
        let vp2 = cp.arena_mut().mk_fvar(2, prog_ty);
        let vs = cp.arena_mut().mk_fvar(3, st_ty);
        let vf = cp.arena_mut().mk_fvar(4, nat);

        let p_var = cp.arena_mut().mk_fvar(10, prog_ty);
        let s_var = cp.arena_mut().mk_fvar(11, st_ty);
        let f_var = cp.arena_mut().mk_fvar(12, nat);
        let pred_body = {
            let len_p = mk_list_len(cp.arena_mut(), ity, p_var);
            let le = mk_nat_le(cp.arena_mut(), f_var, len_p);
            let app = mk_append(cp.arena_mut(), ity, p_var, vp2);
            let e1 = mk_ct_exec(cp.arena_mut(), visa, app, s_var, f_var);
            let e2 = mk_ct_exec(cp.arena_mut(), visa, p_var, s_var, f_var);
            let eq12 = cp.arena_mut().mk_eq_typed(res_ty, e1, e2);
            let imp = mk_c_imp(cp.arena_mut(), le, eq12);
            let f1 = mk_c_forall(cp.arena_mut(), 12, nat, imp);
            mk_c_forall(cp.arena_mut(), 11, st_ty, f1)
        };
        let pred = mk_lam(cp.arena_mut(), 10, prog_ty, pred_body);

        let th_nil = {
            let nil_p = mk_nil(cp.arena_mut(), ity);
            let len_nil_tm = mk_list_len(cp.arena_mut(), ity, nil_p);
            let le_tm = mk_nat_le(cp.arena_mut(), f_var, len_nil_tm);
            let h_le = cp.assume(le_tm);
            let len_z = ref_list_len_nil(cp, &na, ity)?;
            let le_c = cp.arena_mut().mk_const0(C_NAT_LE);
            let rf = cp.refl(f_var)?;
            let eq_le0 = cp.app2_eq(le_c, rf, len_z)?;
            let le0 = cp.eq_mp(eq_le0, h_le)?;
            let z_iff = cp.nat_le_zero_iff(&na, f_var);
            let f_eq_0 = cp.eq_mp(z_iff, le0)?;
            let nz = mk_nat_zero(cp.arena_mut());
            let ev = ty_leak_event(cp.arena_mut());
            let nil_tr = mk_nil(cp.arena_mut(), ev);
            let p_sn = mk_pair(cp.arena_mut(), st_ty, tr_ty, s_var, nil_tr);
            let ex_p2_0 = {
                let q = cp.arena_mut().mk_fvar(20, prog_ty);
                let ex_q = mk_ct_exec(cp.arena_mut(), visa, q, s_var, nz);
                let eq_q = cp.arena_mut().mk_eq_typed(res_ty, ex_q, p_sn);
                let qpred = mk_lam(cp.arena_mut(), 20, prog_ty, eq_q);
                let q_nil_raw = ref_ct_exec_nil(cp, visa, s_var, nz);
                let b_qn = cp.beta(qpred, nil_p)?;
                let q_nil = cp.eq_mp_rev(b_qn, q_nil_raw)?;
                let q_cons = {
                    let qi = cp.arena_mut().mk_fvar(21, ity);
                    let qr = cp.arena_mut().mk_fvar(22, prog_ty);
                    let qc = mk_cons(cp.arena_mut(), ity, qi, qr);
                    let eq_c = ref_ct_exec_cons_zero(cp, visa, qi, qr, s_var);
                    let ih_q = cp.arena_mut().mk_app(qpred, qr);
                    let b_c = cp.beta(qpred, qc)?;
                    let p_c = cp.eq_mp_rev(b_c, eq_c)?;
                    let d = cp.disch(&l, ih_q, p_c)?;
                    let fr = cp.forall_intro(&l, 22, prog_ty, d)?;
                    cp.forall_intro(&l, 21, ity, fr)?
                };
                let all_q = cp.list_ind(&nl, ity, qpred, q_nil, q_cons)?;
                cp.forall_elim(&l, all_q, vp2)?
            };
            let app_nil = ref_append_nil(cp, &nl, ity, vp2)?;
            let ex_c = cp.arena_mut().mk_const0(C_CT_EXEC);
            let r_isa = cp.refl(visa)?;
            let r_s = cp.refl(s_var)?;
            let e_lhs1 = cp.app_many_eq(ex_c, &[r_isa, app_nil, r_s, f_eq_0])?;
            let e_lhs = cp.trans(e_lhs1, ex_p2_0)?;
            let e_rhs = ref_ct_exec_nil(cp, visa, s_var, f_var);
            let e_rhs_s = cp.sym(e_rhs)?;
            let eq = cp.trans(e_lhs, e_rhs_s)?;
            let d = cp.disch(&l, le_tm, eq)?;
            let f1 = cp.forall_intro(&l, 12, nat, d)?;
            let f0 = cp.forall_intro(&l, 11, st_ty, f1)?;
            let b_nil = cp.beta(pred, nil_p)?;
            cp.eq_mp_rev(b_nil, f0)?
        };

        let th_cons = {
            let vi = cp.arena_mut().mk_fvar(15, ity);
            let vrest = cp.arena_mut().mk_fvar(16, prog_ty);
            let c_ir = mk_cons(cp.arena_mut(), ity, vi, vrest);
            let ih_tm = cp.arena_mut().mk_app(pred, vrest);
            let ih_raw = cp.assume(ih_tm);
            let b_ih = cp.beta(pred, vrest)?;
            let ih = cp.eq_mp(b_ih, ih_raw)?;

            let fpred = {
                let len_c = mk_list_len(cp.arena_mut(), ity, c_ir);
                let le = mk_nat_le(cp.arena_mut(), f_var, len_c);
                let app = mk_append(cp.arena_mut(), ity, c_ir, vp2);
                let e1 = mk_ct_exec(cp.arena_mut(), visa, app, s_var, f_var);
                let e2 = mk_ct_exec(cp.arena_mut(), visa, c_ir, s_var, f_var);
                let eq12 = cp.arena_mut().mk_eq_typed(res_ty, e1, e2);
                let imp = mk_c_imp(cp.arena_mut(), le, eq12);
                mk_lam(cp.arena_mut(), 12, nat, imp)
            };
            let nz = mk_nat_zero(cp.arena_mut());
            let app_c = ref_append_cons(cp, &nl, ity, vi, vrest, vp2)?;
            let ex_c = cp.arena_mut().mk_const0(C_CT_EXEC);
            let r_isa = cp.refl(visa)?;
            let r_s = cp.refl(s_var)?;
            let f_zero = {
                let len_c = mk_list_len(cp.arena_mut(), ity, c_ir);
                let le0_tm = mk_nat_le(cp.arena_mut(), nz, len_c);
                let r_nz = cp.refl(nz)?;
                let lhs1 = cp.app_many_eq(ex_c, &[r_isa, app_c, r_s, r_nz])?;
                let app_rp = mk_append(cp.arena_mut(), ity, vrest, vp2);
                let lhs2 = ref_ct_exec_cons_zero(cp, visa, vi, app_rp, s_var);
                let rhs = ref_ct_exec_cons_zero(cp, visa, vi, vrest, s_var);
                let rhs_s = cp.sym(rhs)?;
                let eq = cp.trans_chain(&[lhs1, lhs2, rhs_s])?;
                let imp_z = cp.disch(&l, le0_tm, eq)?;
                let b_z = cp.beta(fpred, nz)?;
                cp.eq_mp_rev(b_z, imp_z)?
            };
            let f_suc = {
                let vk = cp.arena_mut().mk_fvar(23, nat);
                let sk = mk_nat_suc(cp.arena_mut(), vk);
                let ih_f_tm = cp.arena_mut().mk_app(fpred, vk);
                let len_c = mk_list_len(cp.arena_mut(), ity, c_ir);
                let le_sk_tm = mk_nat_le(cp.arena_mut(), sk, len_c);
                let h_le_sk = cp.assume(le_sk_tm);
                let len_eq = ref_list_len_cons(cp, &na, ity, vi, vrest)?;
                let le_c = cp.arena_mut().mk_const0(C_NAT_LE);
                let r_sk = cp.refl(sk)?;
                let eq_le = cp.app2_eq(le_c, r_sk, len_eq)?;
                let sk_le_sl = cp.eq_mp(eq_le, h_le_sk)?;
                let len_r = mk_list_len(cp.arena_mut(), ity, vrest);
                let slen_r = mk_nat_suc(cp.arena_mut(), len_r);
                let u_lt = cp.nat_lt_unfold(&na, vk, slen_r);
                let k_lt_sl = cp.eq_mp_rev(u_lt, sk_le_sl)?;
                let iff_le = cp.nat_lt_succ_le(&na, vk, len_r);
                let k_le_l = cp.eq_mp(iff_le, k_lt_sl)?;

                let s1 = mk_ct_step_state(cp.arena_mut(), visa, vi, s_var);
                let ih_s = cp.forall_elim(&l, ih, s1)?;
                let ih_sk = cp.forall_elim(&l, ih_s, vk)?;
                let ih_k = cp.mp(&l, ih_sk, k_le_l)?;

                let lhs1 = cp.app_many_eq(ex_c, &[r_isa, app_c, r_s, r_sk])?;
                let app_rp = mk_append(cp.arena_mut(), ity, vrest, vp2);
                let lhs2 = ref_ct_exec_cons_suc(cp, visa, vi, app_rp, s_var, vk);
                let rhs = ref_ct_exec_cons_suc(cp, visa, vi, vrest, s_var, vk);
                let ev = ty_leak_event(cp.arena_mut());
                let vr = cp.arena_mut().mk_fvar(24, res_ty);
                let vev = cp.arena_mut().mk_fvar(25, ev);
                let ev_opt = mk_ct_step_leak(cp.arena_mut(), visa, vi, s_var);
                let r_st = mk_fst(cp.arena_mut(), st_ty, tr_ty, vr);
                let r_tr = mk_snd(cp.arena_mut(), st_ty, tr_ty, vr);
                let c_ev = mk_cons(cp.arena_mut(), ev, vev, r_tr);
                let some_lam = mk_lam(cp.arena_mut(), 25, ev, c_ev);
                let tr_out = mk_opt_case(cp.arena_mut(), ev, tr_ty, ev_opt, r_tr, some_lam);
                let ctx_b = mk_pair(cp.arena_mut(), st_ty, tr_ty, r_st, tr_out);
                let ctx = mk_lam(cp.arena_mut(), 24, res_ty, ctx_b);
                let rw = cp.rewrite_ctx(ctx, ih_k)?;
                let rhs_s = cp.sym(rhs)?;
                let eq = cp.trans_chain(&[lhs1, lhs2, rw, rhs_s])?;
                let imp_k = cp.disch(&l, le_sk_tm, eq)?;
                let b_sk = cp.beta(fpred, sk)?;
                let p_sk = cp.eq_mp_rev(b_sk, imp_k)?;
                let d = cp.disch(&l, ih_f_tm, p_sk)?;
                cp.forall_intro(&l, 23, nat, d)?
            };
            let f_norm = cp.nat_ind(&nl, fpred, f_zero, f_suc)?;
            let all_sf = cp.forall_intro(&l, 11, st_ty, f_norm)?;
            let bc = cp.beta(pred, c_ir)?;
            let p_c = cp.eq_mp_rev(bc, all_sf)?;
            let d = cp.disch(&l, ih_tm, p_c)?;
            let fr = cp.forall_intro(&l, 16, prog_ty, d)?;
            cp.forall_intro(&l, 15, ity, fr)?
        };
        let all_p = cp.list_ind(&nl, ity, pred, th_nil, th_cons)?;
        let at_p1 = cp.forall_elim(&l, all_p, vp1)?;
        let at_s = cp.forall_elim(&l, at_p1, vs)?;
        cp.forall_elim(&l, at_s, vf)
    })?;

    // ct_exec_append_add:
    // ct_exec isa (append p1 p2) s (list_len p1 + k) =
    //   Pair (ct_exec_state isa p2 (ct_exec_state isa p1 s (list_len p1)) k)
    //        (append (leak_trace isa p1 s (list_len p1)) (leak_trace isa p2 (ct_exec_state isa p1 s (list_len p1)) k))
    let ct_exec_append_add = admit_factored_thm(core, register_constant_time_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let isa_ty = ty_isa_table(cp.arena_mut());
        let ity = ty_ct_instr(cp.arena_mut());
        let prog_ty = ty_ct_prog(cp.arena_mut());
        let st_ty = ty_ct_state(cp.arena_mut());
        let ev = ty_leak_event(cp.arena_mut());
        let tr_ty = ty_leak_trace(cp.arena_mut());
        let res_ty = ty_pair(cp.arena_mut(), st_ty, tr_ty);

        let visa = cp.arena_mut().mk_fvar(0, isa_ty);
        let vp1 = cp.arena_mut().mk_fvar(1, prog_ty);
        let vp2 = cp.arena_mut().mk_fvar(2, prog_ty);
        let vs = cp.arena_mut().mk_fvar(3, st_ty);
        let vk = cp.arena_mut().mk_fvar(4, nat);

        let p_var = cp.arena_mut().mk_fvar(10, prog_ty);
        let s_var = cp.arena_mut().mk_fvar(11, st_ty);
        let pred_body = {
            let len_p = mk_list_len(cp.arena_mut(), ity, p_var);
            let sum_f = mk_nat_add(cp.arena_mut(), len_p, vk);
            let app_p = mk_append(cp.arena_mut(), ity, p_var, vp2);
            let lhs = mk_ct_exec(cp.arena_mut(), visa, app_p, s_var, sum_f);
            let mid_s = mk_ct_exec_state(cp.arena_mut(), visa, p_var, s_var, len_p);
            let end_s = mk_ct_exec_state(cp.arena_mut(), visa, vp2, mid_s, vk);
            let tr1 = mk_leak_trace(cp.arena_mut(), visa, p_var, s_var, len_p);
            let tr2 = mk_leak_trace(cp.arena_mut(), visa, vp2, mid_s, vk);
            let tr_all = mk_append(cp.arena_mut(), ev, tr1, tr2);
            let rhs = mk_pair(cp.arena_mut(), st_ty, tr_ty, end_s, tr_all);
            let eq_lr = cp.arena_mut().mk_eq_typed(res_ty, lhs, rhs);
            mk_c_forall(cp.arena_mut(), 11, st_ty, eq_lr)
        };
        let pred = mk_lam(cp.arena_mut(), 10, prog_ty, pred_body);

        let th_nil = {
            let nil_p = mk_nil(cp.arena_mut(), ity);
            let len_nil = mk_list_len(cp.arena_mut(), ity, nil_p);
            let len_z = ref_list_len_nil(cp, &na, ity)?;
            let add_c = cp.arena_mut().mk_const0(C_NAT_ADD);
            let r_k = cp.refl(vk)?;
            let sum_a = cp.app2_eq(add_c, len_z, r_k)?;
            let sum_b = cp.nat_add_zero_l(&na, vk);
            let sum_eq = cp.trans(sum_a, sum_b)?;
            let app_nil = ref_append_nil(cp, &nl, ity, vp2)?;
            let ex_c = cp.arena_mut().mk_const0(C_CT_EXEC);
            let r_isa = cp.refl(visa)?;
            let r_s = cp.refl(s_var)?;
            let lhs_eq = cp.app_many_eq(ex_c, &[r_isa, app_nil, r_s, sum_eq])?;

            let e_nil = ref_ct_exec_nil(cp, visa, s_var, len_nil);
            let fst_c = cp.arena_mut().mk_const(C_FST, vec![st_ty, tr_ty]);
            let snd_c = cp.arena_mut().mk_const(C_SND, vec![st_ty, tr_ty]);
            let nil_tr = mk_nil(cp.arena_mut(), ev);
            let u_m = ref_exec_state_unfold(cp, visa, nil_p, s_var, len_nil)?;
            let fm = cp.app_eq(fst_c, e_nil)?;
            let fp = cp.fst_pair(&l, st_ty, tr_ty, s_var, nil_tr)?;
            let mid_eq = cp.trans_chain(&[u_m, fm, fp])?;
            let u_t = ref_leak_trace_unfold(cp, visa, nil_p, s_var, len_nil)?;
            let st_e = cp.app_eq(snd_c, e_nil)?;
            let sp = cp.snd_pair(&l, st_ty, tr_ty, s_var, nil_tr)?;
            let tr1_eq = cp.trans_chain(&[u_t, st_e, sp])?;
            let exs_c = cp.arena_mut().mk_const0(C_CT_EXEC_STATE);
            let lt_c = cp.arena_mut().mk_const0(C_LEAK_TRACE);
            let r_p2 = cp.refl(vp2)?;
            let es_a = cp.app_many_eq(exs_c, &[r_isa, r_p2, mid_eq, r_k])?;
            let es_b = ref_exec_state_unfold(cp, visa, vp2, s_var, vk)?;
            let end_s_eq = cp.trans(es_a, es_b)?;
            let tr2_a = cp.app_many_eq(lt_c, &[r_isa, r_p2, mid_eq, r_k])?;
            let tr2_b = ref_leak_trace_unfold(cp, visa, vp2, s_var, vk)?;
            let tr2_eq = cp.trans(tr2_a, tr2_b)?;
            let app_ev_c = cp.arena_mut().mk_const(C_APPEND, vec![ev]);
            let ex_p2 = mk_ct_exec(cp.arena_mut(), visa, vp2, s_var, vk);
            let snd_ex = mk_snd(cp.arena_mut(), st_ty, tr_ty, ex_p2);
            let tr_a = cp.app2_eq(app_ev_c, tr1_eq, tr2_eq)?;
            let tr_b = ref_append_nil(cp, &nl, ev, snd_ex)?;
            let tr_eq = cp.trans(tr_a, tr_b)?;
            let pair_c = cp.arena_mut().mk_const(C_PAIR, vec![st_ty, tr_ty]);
            let rhs_a = cp.app2_eq(pair_c, end_s_eq, tr_eq)?;
            let rhs_b = cp.pair_surj(&l, st_ty, tr_ty, ex_p2)?;
            let rhs_eq = cp.trans(rhs_a, rhs_b)?;
            let rhs_s = cp.sym(rhs_eq)?;
            let eq = cp.trans(lhs_eq, rhs_s)?;
            let all_s = cp.forall_intro(&l, 11, st_ty, eq)?;
            let b_nil = cp.beta(pred, nil_p)?;
            cp.eq_mp_rev(b_nil, all_s)?
        };

        let th_cons = {
            let vi = cp.arena_mut().mk_fvar(15, ity);
            let vrest = cp.arena_mut().mk_fvar(16, prog_ty);
            let c_ir = mk_cons(cp.arena_mut(), ity, vi, vrest);
            let ih_tm = cp.arena_mut().mk_app(pred, vrest);
            let ih_raw = cp.assume(ih_tm);
            let b_ih = cp.beta(pred, vrest)?;
            let ih = cp.eq_mp(b_ih, ih_raw)?;

            let len_r = mk_list_len(cp.arena_mut(), ity, vrest);
            let len_c = mk_list_len(cp.arena_mut(), ity, c_ir);
            let len_eq = ref_list_len_cons(cp, &na, ity, vi, vrest)?;
            let add_c = cp.arena_mut().mk_const0(C_NAT_ADD);
            let r_k = cp.refl(vk)?;
            let sum_a = cp.app2_eq(add_c, len_eq, r_k)?;
            let sum_b = cp.nat_add_suc_l(&na, len_r, vk);
            let sum_eq = cp.trans(sum_a, sum_b)?;
            let app_c = ref_append_cons(cp, &nl, ity, vi, vrest, vp2)?;
            let ex_c = cp.arena_mut().mk_const0(C_CT_EXEC);
            let r_isa = cp.refl(visa)?;
            let r_s = cp.refl(s_var)?;
            let lhs1 = cp.app_many_eq(ex_c, &[r_isa, app_c, r_s, sum_eq])?;
            let app_rp = mk_append(cp.arena_mut(), ity, vrest, vp2);
            let sum_rk = mk_nat_add(cp.arena_mut(), len_r, vk);
            let lhs2 = ref_ct_exec_cons_suc(cp, visa, vi, app_rp, s_var, sum_rk);
            let s1 = mk_ct_step_state(cp.arena_mut(), visa, vi, s_var);
            let ih_s1 = cp.forall_elim(&l, ih, s1)?;
            let (_, _, ih_rhs) = cp.arena().dest_eq(ih_s1.concl)?;
            let (ih_p, tr_rest_all) = dest_app(cp.arena(), ih_rhs)?;
            let (_, end_s_r) = dest_app(cp.arena(), ih_p)?;
            let vr = cp.arena_mut().mk_fvar(24, res_ty);
            let vev = cp.arena_mut().mk_fvar(25, ev);
            let ev_opt = mk_ct_step_leak(cp.arena_mut(), visa, vi, s_var);
            let r_st = mk_fst(cp.arena_mut(), st_ty, tr_ty, vr);
            let r_tr = mk_snd(cp.arena_mut(), st_ty, tr_ty, vr);
            let c_ev = mk_cons(cp.arena_mut(), ev, vev, r_tr);
            let some_lam = mk_lam(cp.arena_mut(), 25, ev, c_ev);
            let tr_out = mk_opt_case(cp.arena_mut(), ev, tr_ty, ev_opt, r_tr, some_lam);
            let ctx_b = mk_pair(cp.arena_mut(), st_ty, tr_ty, r_st, tr_out);
            let ctx = mk_lam(cp.arena_mut(), 24, res_ty, ctx_b);
            let lhs3 = cp.rewrite_ctx(ctx, ih_s1)?;
            let fst_p = cp.fst_pair(&l, st_ty, tr_ty, end_s_r, tr_rest_all)?;
            let snd_p = cp.snd_pair(&l, st_ty, tr_ty, end_s_r, tr_rest_all)?;
            let cons_c = cp.arena_mut().mk_const(C_CONS, vec![ev]);
            let r_vev = cp.refl(vev)?;
            let cs_eq = cp.app2_eq(cons_c, r_vev, snd_p)?;
            let lam_s = cp.abs(25, ev, cs_eq)?;
            let oc_c = cp.arena_mut().mk_const(C_OPT_CASE, vec![ev, tr_ty]);
            let r_evopt = cp.refl(ev_opt)?;
            let oc_eq = cp.app_many_eq(oc_c, &[r_evopt, snd_p, lam_s])?;
            let pair_c = cp.arena_mut().mk_const(C_PAIR, vec![st_ty, tr_ty]);
            let lhs4 = cp.app2_eq(pair_c, fst_p, oc_eq)?;
            let lhs_full = cp.trans_chain(&[lhs1, lhs2, lhs3, lhs4])?;

            let exs_c = cp.arena_mut().mk_const0(C_CT_EXEC_STATE);
            let lt_c = cp.arena_mut().mk_const0(C_LEAK_TRACE);
            let fst_c = cp.arena_mut().mk_const(C_FST, vec![st_ty, tr_ty]);
            let snd_c = cp.arena_mut().mk_const(C_SND, vec![st_ty, tr_ty]);
            let r_c = cp.refl(c_ir)?;
            let r_p2 = cp.refl(vp2)?;
            let slen_r = mk_nat_suc(cp.arena_mut(), len_r);
            let ec_c = ref_ct_exec_cons_suc(cp, visa, vi, vrest, s_var, len_r);
            let (_, _, ec_pair) = cp.arena().dest_eq(ec_c.concl)?;
            let (ec_p, tr1_c_raw) = dest_app(cp.arena(), ec_pair)?;
            let (_, mid_c_raw) = dest_app(cp.arena(), ec_p)?;

            let m1 = cp.app_many_eq(exs_c, &[r_isa, r_c, r_s, len_eq])?;
            let m2 = ref_exec_state_unfold(cp, visa, c_ir, s_var, slen_r)?;
            let m3 = cp.app_eq(fst_c, ec_c)?;
            let m4 = cp.fst_pair(&l, st_ty, tr_ty, mid_c_raw, tr1_c_raw)?;
            let m5_raw = ref_exec_state_unfold(cp, visa, vrest, s1, len_r)?;
            let m5 = cp.sym(m5_raw)?;
            let mid_eq = cp.trans_chain(&[m1, m2, m3, m4, m5])?;

            let tr1_eq = {
                let u_r = ref_leak_trace_unfold(cp, visa, vrest, s1, len_r)?;
                let u_rs = cp.sym(u_r)?;
                let cu_eq = cp.app2_eq(cons_c, r_vev, u_rs)?;
                let lam_u = cp.abs(25, ev, cu_eq)?;
                let oc_u = cp.app_many_eq(oc_c, &[r_evopt, u_rs, lam_u])?;
                let t1 = cp.app_many_eq(lt_c, &[r_isa, r_c, r_s, len_eq])?;
                let t2 = ref_leak_trace_unfold(cp, visa, c_ir, s_var, slen_r)?;
                let t3 = cp.app_eq(snd_c, ec_c)?;
                let t4 = cp.snd_pair(&l, st_ty, tr_ty, mid_c_raw, tr1_c_raw)?;
                cp.trans_chain(&[t1, t2, t3, t4, oc_u])?
            };
            let end_s_eq = cp.app_many_eq(exs_c, &[r_isa, r_p2, mid_eq, r_k])?;
            let tr2_eq = cp.app_many_eq(lt_c, &[r_isa, r_p2, mid_eq, r_k])?;
            let app_ev_c = cp.arena_mut().mk_const(C_APPEND, vec![ev]);
            let rhs_tr_step1 = cp.app2_eq(app_ev_c, tr1_eq, tr2_eq)?;

            let tr1_r = mk_leak_trace(cp.arena_mut(), visa, vrest, s1, len_r);
            let mid_r = mk_ct_exec_state(cp.arena_mut(), visa, vrest, s1, len_r);
            let tr2_r = mk_leak_trace(cp.arena_mut(), visa, vp2, mid_r, vk);
            let oc_comm = {
                let opt_ev = ty_option(cp.arena_mut(), ev);
                let tv0 = cp.arena_mut().ty_var(0);
                let opt0 = ty_option(cp.arena_mut(), tv0);
                let vo = cp.arena_mut().mk_fvar(0, opt0);
                let vx = cp.arena_mut().mk_fvar(1, tv0);
                let none0 = mk_none(cp.arena_mut(), tv0);
                let some0 = mk_some(cp.arena_mut(), tv0, vx);
                let eq_n0 = cp.arena_mut().mk_eq_typed(opt0, vo, none0);
                let eq_s0 = cp.arena_mut().mk_eq_typed(opt0, vo, some0);
                let ex_s0 = crate::logic::mk_c_exists(cp.arena_mut(), 1, tv0, eq_s0);
                let cases_s = mk_c_or(cp.arena_mut(), eq_n0, ex_s0);
                let cases = cp.use_lemma(na.opt_cases, cases_s, vec![(0, ev)], vec![(0, opt_ev, ev_opt)])?;
                let none_ev = mk_none(cp.arena_mut(), ev);
                let h_none_tm = cp.arena_mut().mk_eq_typed(opt_ev, ev_opt, none_ev);
                let ve26 = cp.arena_mut().mk_fvar(26, ev);
                let some26 = mk_some(cp.arena_mut(), ev, ve26);
                let eq26 = cp.arena_mut().mk_eq_typed(opt_ev, ev_opt, some26);
                let h_ex_tm = crate::logic::mk_c_exists(cp.arena_mut(), 26, ev, eq26);
                let c_e1 = mk_cons(cp.arena_mut(), ev, vev, tr1_r);
                let lam1 = mk_lam(cp.arena_mut(), 25, ev, c_e1);
                let c_e2 = mk_cons(cp.arena_mut(), ev, vev, tr_rest_all);
                let lam2 = mk_lam(cp.arena_mut(), 25, ev, c_e2);
                let r_tr1 = cp.refl(tr1_r)?;
                let r_tr2 = cp.refl(tr2_r)?;
                let r_tra = cp.refl(tr_rest_all)?;
                let r_lam1 = cp.refl(lam1)?;
                let r_lam2 = cp.refl(lam2)?;

                let b_none = {
                    let hn = cp.assume(h_none_tm);
                    let l1 = cp.app_many_eq(oc_c, &[hn, r_tr1, r_lam1])?;
                    let l2 = ref_opt_case_none(cp, &na, ev, tr_ty, tr1_r, lam1)?;
                    let l12 = cp.trans(l1, l2)?;
                    let l_full = cp.app2_eq(app_ev_c, l12, r_tr2)?;
                    let r1 = cp.app_many_eq(oc_c, &[hn, r_tra, r_lam2])?;
                    let r2 = ref_opt_case_none(cp, &na, ev, tr_ty, tr_rest_all, lam2)?;
                    let r_full = cp.trans(r1, r2)?;
                    let r_full_s = cp.sym(r_full)?;
                    let eq = cp.trans(l_full, r_full_s)?;
                    cp.disch(&l, h_none_tm, eq)?
                };
                let b_some = {
                    let hx_ex = cp.assume(h_ex_tm);
                    let hs = cp.assume(eq26);
                    let l1 = cp.app_many_eq(oc_c, &[hs, r_tr1, r_lam1])?;
                    let l2 = ref_opt_case_some(cp, &na, ev, tr_ty, ve26, tr1_r, lam1)?;
                    let l3 = cp.beta(lam1, ve26)?;
                    let l123 = cp.trans_chain(&[l1, l2, l3])?;
                    let l_app = cp.app2_eq(app_ev_c, l123, r_tr2)?;
                    let l_cons = ref_append_cons(cp, &nl, ev, ve26, tr1_r, tr2_r)?;
                    let l_full = cp.trans(l_app, l_cons)?;
                    let r1 = cp.app_many_eq(oc_c, &[hs, r_tra, r_lam2])?;
                    let r2 = ref_opt_case_some(cp, &na, ev, tr_ty, ve26, tr_rest_all, lam2)?;
                    let r3 = cp.beta(lam2, ve26)?;
                    let r_full = cp.trans_chain(&[r1, r2, r3])?;
                    let r_full_s = cp.sym(r_full)?;
                    let eq = cp.trans(l_full, r_full_s)?;
                    let out = cp.exists_elim(&l, hx_ex, 26, ev, eq)?;
                    cp.disch(&l, h_ex_tm, out)?
                };
                cp.or_elim(&l, cases, b_none, b_some)?
            };
            let rhs_tr = cp.trans(rhs_tr_step1, oc_comm)?;
            let rhs_full = cp.app2_eq(pair_c, end_s_eq, rhs_tr)?;
            let rhs_full_s = cp.sym(rhs_full)?;
            let eq = cp.trans(lhs_full, rhs_full_s)?;
            let all_s = cp.forall_intro(&l, 11, st_ty, eq)?;
            let bc = cp.beta(pred, c_ir)?;
            let p_c = cp.eq_mp_rev(bc, all_s)?;
            let d = cp.disch(&l, ih_tm, p_c)?;
            let fr = cp.forall_intro(&l, 16, prog_ty, d)?;
            let _ = len_c;
            cp.forall_intro(&l, 15, ity, fr)?
        };
        let all_p = cp.list_ind(&nl, ity, pred, th_nil, th_cons)?;
        let at_p1 = cp.forall_elim(&l, all_p, vp1)?;
        cp.forall_elim(&l, at_p1, vs)
    })?;

    // Helper: ref ct_exec_append_le & ct_exec_append_add
    let ref_append_le = |cp: &mut CombProof<'_>,
                         isa: TermId,
                         p1: TermId,
                         p2: TermId,
                         s: TermId,
                         f: TermId,
                         th_le: Step|
     -> Result<Step, CombError> {
        let nat = ty_nat(cp.arena_mut());
        let isa_ty = ty_isa_table(cp.arena_mut());
        let ity = ty_ct_instr(cp.arena_mut());
        let prog_ty = ty_ct_prog(cp.arena_mut());
        let st_ty = ty_ct_state(cp.arena_mut());
        let tr_ty = ty_leak_trace(cp.arena_mut());
        let res_ty = ty_pair(cp.arena_mut(), st_ty, tr_ty);
        let v0 = cp.arena_mut().mk_fvar(0, isa_ty);
        let v1 = cp.arena_mut().mk_fvar(1, prog_ty);
        let v2 = cp.arena_mut().mk_fvar(2, prog_ty);
        let v3 = cp.arena_mut().mk_fvar(3, st_ty);
        let v4 = cp.arena_mut().mk_fvar(4, nat);
        let l_v1 = mk_list_len(cp.arena_mut(), ity, v1);
        let le = mk_nat_le(cp.arena_mut(), v4, l_v1);
        let app = mk_append(cp.arena_mut(), ity, v1, v2);
        let e1 = mk_ct_exec(cp.arena_mut(), v0, app, v3, v4);
        let e2 = mk_ct_exec(cp.arena_mut(), v0, v1, v3, v4);
        let eq_e = cp.arena_mut().mk_eq_typed(res_ty, e1, e2);
        let schema = mk_c_imp(cp.arena_mut(), le, eq_e);
        let r = cp.ref_thm(ct_exec_append_le, schema);
        let inst = cp.inst_term(
            r,
            vec![(0, isa_ty, isa), (1, prog_ty, p1), (2, prog_ty, p2), (3, st_ty, s), (4, nat, f)],
        );
        cp.mp(&l, inst, th_le)
    };

    let ref_append_add = |cp: &mut CombProof<'_>,
                          isa: TermId,
                          p1: TermId,
                          p2: TermId,
                          s: TermId,
                          k: TermId|
     -> Step {
        let nat = ty_nat(cp.arena_mut());
        let isa_ty = ty_isa_table(cp.arena_mut());
        let ity = ty_ct_instr(cp.arena_mut());
        let prog_ty = ty_ct_prog(cp.arena_mut());
        let st_ty = ty_ct_state(cp.arena_mut());
        let ev = ty_leak_event(cp.arena_mut());
        let tr_ty = ty_leak_trace(cp.arena_mut());
        let res_ty = ty_pair(cp.arena_mut(), st_ty, tr_ty);
        let v0 = cp.arena_mut().mk_fvar(0, isa_ty);
        let v1 = cp.arena_mut().mk_fvar(1, prog_ty);
        let v2 = cp.arena_mut().mk_fvar(2, prog_ty);
        let v3 = cp.arena_mut().mk_fvar(3, st_ty);
        let v4 = cp.arena_mut().mk_fvar(4, nat);
        let lp1 = mk_list_len(cp.arena_mut(), ity, v1);
        let sum = mk_nat_add(cp.arena_mut(), lp1, v4);
        let app = mk_append(cp.arena_mut(), ity, v1, v2);
        let lhs = mk_ct_exec(cp.arena_mut(), v0, app, v3, sum);
        let mid = mk_ct_exec_state(cp.arena_mut(), v0, v1, v3, lp1);
        let ends = mk_ct_exec_state(cp.arena_mut(), v0, v2, mid, v4);
        let tr1 = mk_leak_trace(cp.arena_mut(), v0, v1, v3, lp1);
        let tr2 = mk_leak_trace(cp.arena_mut(), v0, v2, mid, v4);
        let tra = mk_append(cp.arena_mut(), ev, tr1, tr2);
        let rhs = mk_pair(cp.arena_mut(), st_ty, tr_ty, ends, tra);
        let schema = cp.arena_mut().mk_eq_typed(res_ty, lhs, rhs);
        let r = cp.ref_thm(ct_exec_append_add, schema);
        cp.inst_term(
            r,
            vec![(0, isa_ty, isa), (1, prog_ty, p1), (2, prog_ty, p2), (3, st_ty, s), (4, nat, k)],
        )
    };

    // Helper: prove list_len (append p1 p2) = list_len p1 + list_len p2 inline
    let prove_list_len_append = |cp: &mut CombProof<'_>, p1: TermId, p2: TermId| -> Result<Step, CombError> {
        let nat = ty_nat(cp.arena_mut());
        let ity = ty_ct_instr(cp.arena_mut());
        let prog_ty = ty_ct_prog(cp.arena_mut());
        let vp = cp.arena_mut().mk_fvar(30, prog_ty);
        let app = mk_append(cp.arena_mut(), ity, vp, p2);
        let l_app = mk_list_len(cp.arena_mut(), ity, app);
        let l1 = mk_list_len(cp.arena_mut(), ity, vp);
        let l2 = mk_list_len(cp.arena_mut(), ity, p2);
        let sum = mk_nat_add(cp.arena_mut(), l1, l2);
        let eq_ls = cp.arena_mut().mk_eq_typed(nat, l_app, sum);
        let pred = mk_lam(cp.arena_mut(), 30, prog_ty, eq_ls);
        let nil_p = mk_nil(cp.arena_mut(), ity);
        let len_c = cp.arena_mut().mk_const(crate::godel_switch::C_LIST_LEN, vec![ity]);
        let add_c = cp.arena_mut().mk_const0(C_NAT_ADD);
        let th_nil = {
            let ran = ref_append_nil(cp, &nl, ity, p2)?;
            let e1 = cp.app_eq(len_c, ran)?;
            let rln = ref_list_len_nil(cp, &na, ity)?;
            let r_l2 = cp.refl(l2)?;
            let e2a = cp.app2_eq(add_c, rln, r_l2)?;
            let az = cp.nat_add_zero_l(&na, l2);
            let e2 = cp.trans(e2a, az)?;
            let e2_s = cp.sym(e2)?;
            let eq_n = cp.trans(e1, e2_s)?;
            let b_n = cp.beta(pred, nil_p)?;
            cp.eq_mp_rev(b_n, eq_n)?
        };
        let th_cons = {
            let vi = cp.arena_mut().mk_fvar(31, ity);
            let vr = cp.arena_mut().mk_fvar(32, prog_ty);
            let c_ir = mk_cons(cp.arena_mut(), ity, vi, vr);
            let ih_tm = cp.arena_mut().mk_app(pred, vr);
            let b_vr = cp.beta(pred, vr)?;
            let a_ih = cp.assume(ih_tm);
            let ih = cp.eq_mp(b_vr, a_ih)?;
            let suc_c = cp.arena_mut().mk_const0(C_NAT_SUC);
            let rac = ref_append_cons(cp, &nl, ity, vi, vr, p2)?;
            let e1 = cp.app_eq(len_c, rac)?;
            let app_r = mk_append(cp.arena_mut(), ity, vr, p2);
            let e2 = ref_list_len_cons(cp, &na, ity, vi, app_r)?;
            let e3 = cp.app_eq(suc_c, ih)?;
            let lr = mk_list_len(cp.arena_mut(), ity, vr);
            let as_l = cp.nat_add_suc_l(&na, lr, l2);
            let e4 = cp.sym(as_l)?;
            let rlc = ref_list_len_cons(cp, &na, ity, vi, vr)?;
            let r_l2 = cp.refl(l2)?;
            let e5a = cp.app2_eq(add_c, rlc, r_l2)?;
            let e5 = cp.sym(e5a)?;
            let eq = cp.trans_chain(&[e1, e2, e3, e4, e5])?;
            let b_c = cp.beta(pred, c_ir)?;
            let p_c = cp.eq_mp_rev(b_c, eq)?;
            let d = cp.disch(&l, ih_tm, p_c)?;
            let fr = cp.forall_intro(&l, 32, prog_ty, d)?;
            cp.forall_intro(&l, 31, ity, fr)?
        };
        let all = cp.list_ind(&nl, ity, pred, th_nil, th_cons)?;
        let _ = nil_p;
        cp.forall_elim(&l, all, p1)
    };

    // ct_seq_with_post:
    // ConstantTimeWithPost isa p1 e0 e1 ==> ConstantTimeWithPost isa p2 e1 e2 ==>
    //   ConstantTimeWithPost isa (append p1 p2) e0 e2
    let ct_seq_with_post = admit_factored_thm(core, register_constant_time_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let isa_ty = ty_isa_table(cp.arena_mut());
        let ity = ty_ct_instr(cp.arena_mut());
        let prog_ty = ty_ct_prog(cp.arena_mut());
        let env_ty = ty_ct_env(cp.arena_mut());
        let st_ty = ty_ct_state(cp.arena_mut());
        let ev = ty_leak_event(cp.arena_mut());
        let tr_ty = ty_leak_trace(cp.arena_mut());

        let visa = cp.arena_mut().mk_fvar(0, isa_ty);
        let vp1 = cp.arena_mut().mk_fvar(1, prog_ty);
        let vp2 = cp.arena_mut().mk_fvar(2, prog_ty);
        let ve0 = cp.arena_mut().mk_fvar(3, env_ty);
        let ve1 = cp.arena_mut().mk_fvar(4, env_ty);
        let ve2 = cp.arena_mut().mk_fvar(5, env_ty);
        let vs1 = cp.arena_mut().mk_fvar(6, st_ty);
        let vs2 = cp.arena_mut().mk_fvar(7, st_ty);
        let vf = cp.arena_mut().mk_fvar(8, nat);

        let h1_tm = mk_ct_with_post(cp.arena_mut(), visa, vp1, ve0, ve1);
        let h2_tm = mk_ct_with_post(cp.arena_mut(), visa, vp2, ve1, ve2);
        let h1 = cp.assume(h1_tm);
        let h2 = cp.assume(h2_tm);

        let u_wp1 = ref_ct_with_post_unfold(cp, visa, vp1, ve0, ve1)?;
        let wp1 = cp.eq_mp(u_wp1, h1)?;
        let u_wp2 = ref_ct_with_post_unfold(cp, visa, vp2, ve1, ve2)?;
        let wp2 = cp.eq_mp(u_wp2, h2)?;

        let leq0_tm = mk_low_equiv(cp.arena_mut(), ve0, vs1, vs2);
        let h_leq0 = cp.assume(leq0_tm);
        let wp1_s1 = cp.forall_elim(&l, wp1, vs1)?;
        let wp1_s12 = cp.forall_elim(&l, wp1_s1, vs2)?;
        let b1 = cp.mp(&l, wp1_s12, h_leq0)?;
        let tr1_all = cp.conj_l(&l, b1)?;
        let post1_leq = cp.conj_r(&l, b1)?;

        let len1 = mk_list_len(cp.arena_mut(), ity, vp1);
        let len2 = mk_list_len(cp.arena_mut(), ity, vp2);
        let mid1 = mk_ct_exec_state(cp.arena_mut(), visa, vp1, vs1, len1);
        let mid2 = mk_ct_exec_state(cp.arena_mut(), visa, vp1, vs2, len1);
        let wp2_m1 = cp.forall_elim(&l, wp2, mid1)?;
        let wp2_m12 = cp.forall_elim(&l, wp2_m1, mid2)?;
        let b2 = cp.mp(&l, wp2_m12, post1_leq)?;
        let tr2_all = cp.conj_l(&l, b2)?;
        let post2_leq = cp.conj_r(&l, b2)?;

        let app_p = mk_append(cp.arena_mut(), ity, vp1, vp2);
        let snd_c = cp.arena_mut().mk_const(C_SND, vec![st_ty, tr_ty]);
        let fst_c = cp.arena_mut().mk_const(C_FST, vec![st_ty, tr_ty]);
        let lt_c = cp.arena_mut().mk_const0(C_LEAK_TRACE);
        let exs_c = cp.arena_mut().mk_const0(C_CT_EXEC_STATE);
        let app_ev_c = cp.arena_mut().mk_const(C_APPEND, vec![ev]);

        // 1. ∀ fuel. leak_trace isa (append p1 p2) s1 fuel = leak_trace isa (append p1 p2) s2 fuel
        let tr_all = {
            let le_tm = mk_nat_le(cp.arena_mut(), vf, len1);
            let nle_tm = mk_c_not(cp.arena_mut(), le_tm);
            let em = cp.excluded_middle(&l, le_tm);
            // Case fuel <= len1
            let b_le = {
                let h_le = cp.assume(le_tm);
                let e1 = ref_append_le(cp, visa, vp1, vp2, vs1, vf, h_le)?;
                let e2 = ref_append_le(cp, visa, vp1, vp2, vs2, vf, h_le)?;
                let lt1a = ref_leak_trace_unfold(cp, visa, app_p, vs1, vf)?;
                let lt1b = cp.app_eq(snd_c, e1)?;
                let lt1c_raw = ref_leak_trace_unfold(cp, visa, vp1, vs1, vf)?;
                let lt1c = cp.sym(lt1c_raw)?;
                let t1 = cp.trans_chain(&[lt1a, lt1b, lt1c])?;
                let lt2a = ref_leak_trace_unfold(cp, visa, app_p, vs2, vf)?;
                let lt2b = cp.app_eq(snd_c, e2)?;
                let lt2c_raw = ref_leak_trace_unfold(cp, visa, vp1, vs2, vf)?;
                let lt2c = cp.sym(lt2c_raw)?;
                let t2 = cp.trans_chain(&[lt2a, lt2b, lt2c])?;
                let mid = cp.forall_elim(&l, tr1_all, vf)?;
                let t2_s = cp.sym(t2)?;
                let eq = cp.trans_chain(&[t1, mid, t2_s])?;
                cp.disch(&l, le_tm, eq)?
            };
            // Case ¬(fuel <= len1) => len1 < fuel => len1 <= fuel => ∃k. len1 + k = fuel
            let b_gt = {
                let h_nle = cp.assume(nle_tm);
                let nle_iff = cp.nat_not_le_iff_lt(&na, vf, len1);
                let lt = cp.eq_mp(nle_iff, h_nle)?;
                let u_lt = cp.nat_lt_unfold(&na, len1, vf);
                let s_le = cp.eq_mp(u_lt, lt)?;
                let l1_refl = cp.nat_le_refl(&na, len1);
                let len1_le_s = cp.nat_le_suc_r(&na, len1, len1, l1_refl)?;
                let slen1 = mk_nat_suc(cp.arena_mut(), len1);
                let len1_le = cp.nat_le_trans(&na, len1, slen1, vf, len1_le_s, s_le)?;
                let u_le = cp.nat_le_unfold(&na, len1, vf);
                let ex_k = cp.eq_mp(u_le, len1_le)?;
                let vk = cp.arena_mut().mk_fvar(19, nat);
                let sum_k = mk_nat_add(cp.arena_mut(), len1, vk);
                let hk_tm = cp.arena_mut().mk_eq_typed(nat, sum_k, vf);
                let hk = cp.assume(hk_tm);
                let hk_s = cp.sym(hk)?;
                let r_isa = cp.refl(visa)?;
                let r_ap = cp.refl(app_p)?;
                let reduce_tr = |cp: &mut CombProof<'_>, s_tm: TermId, mid_tm: TermId| -> Result<Step, CombError> {
                    let r_s = cp.refl(s_tm)?;
                    let e_f = cp.app_many_eq(lt_c, &[r_isa, r_ap, r_s, hk_s])?;
                    let u = ref_leak_trace_unfold(cp, visa, app_p, s_tm, sum_k)?;
                    let aa = ref_append_add(cp, visa, vp1, vp2, s_tm, vk);
                    let ends = mk_ct_exec_state(cp.arena_mut(), visa, vp2, mid_tm, vk);
                    let lt_1 = mk_leak_trace(cp.arena_mut(), visa, vp1, s_tm, len1);
                    let lt_2 = mk_leak_trace(cp.arena_mut(), visa, vp2, mid_tm, vk);
                    let tr_a = mk_append(cp.arena_mut(), ev, lt_1, lt_2);
                    let aa_snd = cp.app_eq(snd_c, aa)?;
                    let sp = cp.snd_pair(&l, st_ty, tr_ty, ends, tr_a)?;
                    cp.trans_chain(&[e_f, u, aa_snd, sp])
                };
                let t1 = reduce_tr(cp, vs1, mid1)?;
                let t2 = reduce_tr(cp, vs2, mid2)?;
                let eq_t1 = cp.forall_elim(&l, tr1_all, len1)?;
                let eq_t2 = cp.forall_elim(&l, tr2_all, vk)?;
                let eq_app = cp.app2_eq(app_ev_c, eq_t1, eq_t2)?;
                let t2_s = cp.sym(t2)?;
                let eq = cp.trans_chain(&[t1, eq_app, t2_s])?;
                let out = cp.exists_elim(&l, ex_k, 19, nat, eq)?;
                cp.disch(&l, nle_tm, out)?
            };
            let eq = cp.or_elim(&l, em, b_le, b_gt)?;
            cp.forall_intro(&l, 8, nat, eq)?
        };

        // 2. post state low_equiv at len(append p1 p2) = len1 + len2
        let post_leq = {
            let len_app_eq = prove_list_len_append(cp, vp1, vp2)?;
            let sum_12 = mk_nat_add(cp.arena_mut(), len1, len2);
            let r_isa = cp.refl(visa)?;
            let r_ap = cp.refl(app_p)?;
            let reduce_st = |cp: &mut CombProof<'_>, s_tm: TermId, mid_tm: TermId| -> Result<Step, CombError> {
                let r_s = cp.refl(s_tm)?;
                let e_l = cp.app_many_eq(exs_c, &[r_isa, r_ap, r_s, len_app_eq])?;
                let u = ref_exec_state_unfold(cp, visa, app_p, s_tm, sum_12)?;
                let aa = ref_append_add(cp, visa, vp1, vp2, s_tm, len2);
                let ends = mk_ct_exec_state(cp.arena_mut(), visa, vp2, mid_tm, len2);
                let lt_1 = mk_leak_trace(cp.arena_mut(), visa, vp1, s_tm, len1);
                let lt_2 = mk_leak_trace(cp.arena_mut(), visa, vp2, mid_tm, len2);
                let tr_a = mk_append(cp.arena_mut(), ev, lt_1, lt_2);
                let aa_fst = cp.app_eq(fst_c, aa)?;
                let fp = cp.fst_pair(&l, st_ty, tr_ty, ends, tr_a)?;
                cp.trans_chain(&[e_l, u, aa_fst, fp])
            };
            let s1_eq = reduce_st(cp, vs1, mid1)?;
            let s2_eq = reduce_st(cp, vs2, mid2)?;
            let leq_c = cp.arena_mut().mk_const0(C_LOW_EQUIV);
            let r_e2 = cp.refl(ve2)?;
            let rw = cp.app_many_eq(leq_c, &[r_e2, s1_eq, s2_eq])?;
            cp.eq_mp_rev(rw, post2_leq)?
        };

        let both = cp.conj(&l, tr_all, post_leq)?;
        let imp = cp.disch(&l, leq0_tm, both)?;
        let f2 = cp.forall_intro(&l, 7, st_ty, imp)?;
        let f1 = cp.forall_intro(&l, 6, st_ty, f2)?;
        let u_out = ref_ct_with_post_unfold(cp, visa, app_p, ve0, ve2)?;
        let wp_out = cp.eq_mp_rev(u_out, f1)?;
        let d2 = cp.disch(&l, h2_tm, wp_out)?;
        cp.disch(&l, h1_tm, d2)
    })?;

    // ct_seq: ConstantTimeWithPost isa p1 e0 e1 ==> ConstantTimeWithPost isa p2 e1 e2 ==> ConstantTimeSecrets isa (append p1 p2) e0
    let ct_seq = admit_factored_thm(core, register_constant_time_sigs, |cp| {
        let isa_ty = ty_isa_table(cp.arena_mut());
        let ity = ty_ct_instr(cp.arena_mut());
        let prog_ty = ty_ct_prog(cp.arena_mut());
        let env_ty = ty_ct_env(cp.arena_mut());
        let visa = cp.arena_mut().mk_fvar(0, isa_ty);
        let vp1 = cp.arena_mut().mk_fvar(1, prog_ty);
        let vp2 = cp.arena_mut().mk_fvar(2, prog_ty);
        let ve0 = cp.arena_mut().mk_fvar(3, env_ty);
        let ve1 = cp.arena_mut().mk_fvar(4, env_ty);
        let ve2 = cp.arena_mut().mk_fvar(5, env_ty);
        let h1_tm = mk_ct_with_post(cp.arena_mut(), visa, vp1, ve0, ve1);
        let h2_tm = mk_ct_with_post(cp.arena_mut(), visa, vp2, ve1, ve2);
        let app_p = mk_append(cp.arena_mut(), ity, vp1, vp2);
        let wp_app = mk_ct_with_post(cp.arena_mut(), visa, app_p, ve0, ve2);
        let s_seq_inner = mk_c_imp(cp.arena_mut(), h2_tm, wp_app);
        let s_seq = mk_c_imp(cp.arena_mut(), h1_tm, s_seq_inner);
        let th_seq = cp.ref_thm(ct_seq_with_post, s_seq);
        let h1 = cp.assume(h1_tm);
        let h2 = cp.assume(h2_tm);
        let wp = cp.mp_many(&l, th_seq, &[h1, h2])?;
        let imp_s = {
            let a0 = cp.arena_mut().mk_fvar(0, isa_ty);
            let a1 = cp.arena_mut().mk_fvar(1, prog_ty);
            let a2 = cp.arena_mut().mk_fvar(2, env_ty);
            let a3 = cp.arena_mut().mk_fvar(3, env_ty);
            let wp_a = mk_ct_with_post(cp.arena_mut(), a0, a1, a2, a3);
            let cts_a = mk_constant_time_secrets(cp.arena_mut(), a0, a1, a2);
            mk_c_imp(cp.arena_mut(), wp_a, cts_a)
        };
        let imp = cp.use_lemma(
            ct_with_post_implies_ct,
            imp_s,
            vec![],
            vec![(0, isa_ty, visa), (1, prog_ty, app_p), (2, env_ty, ve0), (3, env_ty, ve2)],
        )?;
        let cts = cp.mp(&l, imp, wp)?;
        let d2 = cp.disch(&l, h2_tm, cts)?;
        cp.disch(&l, h1_tm, d2)
    })?;

    // ct_for_public_bound:
    // ConstantTimeWithPost isa body env env' ==> ct_env_le env' env ==>
    //   ∀ n. ConstantTimeSecrets isa (ct_repeat body n) env
    let ct_for_public_bound = admit_factored_thm(core, register_constant_time_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let isa_ty = ty_isa_table(cp.arena_mut());
        let ity = ty_ct_instr(cp.arena_mut());
        let prog_ty = ty_ct_prog(cp.arena_mut());
        let env_ty = ty_ct_env(cp.arena_mut());
        let visa = cp.arena_mut().mk_fvar(0, isa_ty);
        let vbody = cp.arena_mut().mk_fvar(1, prog_ty);
        let venv = cp.arena_mut().mk_fvar(2, env_ty);
        let venv_p = cp.arena_mut().mk_fvar(3, env_ty);

        let h_wp_tm = mk_ct_with_post(cp.arena_mut(), visa, vbody, venv, venv_p);
        let h_le_tm = mk_ct_env_le(cp.arena_mut(), venv_p, venv);
        let h_wp = cp.assume(h_wp_tm);
        let h_le = cp.assume(h_le_tm);

        // Weaken body to ConstantTimeWithPost isa body env env
        let wk_s = {
            let a0 = cp.arena_mut().mk_fvar(0, isa_ty);
            let a1 = cp.arena_mut().mk_fvar(1, prog_ty);
            let a2 = cp.arena_mut().mk_fvar(2, env_ty);
            let a3 = cp.arena_mut().mk_fvar(3, env_ty);
            let a4 = cp.arena_mut().mk_fvar(4, env_ty);
            let p0 = mk_ct_env_le(cp.arena_mut(), a3, a4);
            let p1 = mk_ct_with_post(cp.arena_mut(), a0, a1, a2, a3);
            let p2 = mk_ct_with_post(cp.arena_mut(), a0, a1, a2, a4);
            let p12 = mk_c_imp(cp.arena_mut(), p1, p2);
            mk_c_imp(cp.arena_mut(), p0, p12)
        };
        let wk = cp.use_lemma(
            ct_with_post_weaken,
            wk_s,
            vec![],
            vec![
                (0, isa_ty, visa),
                (1, prog_ty, vbody),
                (2, env_ty, venv),
                (3, env_ty, venv_p),
                (4, env_ty, venv),
            ],
        )?;
        let wp_body = cp.mp_many(&l, wk, &[h_le, h_wp])?;

        // Induct on n: P(n) := ConstantTimeWithPost isa (ct_repeat body n) env env
        let vn = cp.arena_mut().mk_fvar(10, nat);
        let rep_vn = mk_ct_repeat(cp.arena_mut(), vbody, vn);
        let wp_vn = mk_ct_with_post(cp.arena_mut(), visa, rep_vn, venv, venv);
        let pred = mk_lam(cp.arena_mut(), 10, nat, wp_vn);
        let b_ty = cp.arena().ty_bool();
        // Zero case: ct_repeat body 0 = Nil, and ct_taint_check isa Nil env = T -> ConstantTimeWithPost isa Nil env env
        let th_zero = {
            let nil_p = mk_nil(cp.arena_mut(), ity);
            let nz = mk_nat_zero(cp.arena_mut());
            let rep_z_s = {
                let b0 = cp.arena_mut().mk_fvar(0, prog_ty);
                let r0 = mk_ct_repeat(cp.arena_mut(), b0, nz);
                cp.arena_mut().mk_eq_typed(prog_ty, r0, nil_p)
            };
            let rep_z = cp.use_lemma(ct_repeat_zero, rep_z_s, vec![], vec![(0, prog_ty, vbody)])?;
            // Prove ConstantTimeWithPost isa Nil env env via ct_taint_check_sound_full
            let chk_n_s = {
                let a0 = cp.arena_mut().mk_fvar(0, isa_ty);
                let a1 = cp.arena_mut().mk_fvar(1, env_ty);
                let tc0 = mk_ct_taint_check(cp.arena_mut(), a0, nil_p, a1);
                let tt = mk_c_true(cp.arena_mut());
                cp.arena_mut().mk_eq_typed(b_ty, tc0, tt)
            };
            let chk_n_eq = cp.use_lemma(ct_taint_check_nil, chk_n_s, vec![], vec![(0, isa_ty, visa), (1, env_ty, venv)])?;
            let tr_th = cp.truth(&l);
            let chk_n = cp.eq_mp_rev(chk_n_eq, tr_th)?;
            let fin_n_s = {
                let a0 = cp.arena_mut().mk_fvar(0, isa_ty);
                let a1 = cp.arena_mut().mk_fvar(1, env_ty);
                let fn0 = mk_ct_taint_final(cp.arena_mut(), a0, nil_p, a1);
                cp.arena_mut().mk_eq_typed(env_ty, fn0, a1)
            };
            let fin_n = cp.use_lemma(ct_taint_final_nil, fin_n_s, vec![], vec![(0, isa_ty, visa), (1, env_ty, venv)])?;
            let sf_s = {
                let a0 = cp.arena_mut().mk_fvar(0, isa_ty);
                let a1 = cp.arena_mut().mk_fvar(1, prog_ty);
                let a2 = cp.arena_mut().mk_fvar(2, env_ty);
                let tc_a = mk_ct_taint_check(cp.arena_mut(), a0, a1, a2);
                let fin_a = mk_ct_taint_final(cp.arena_mut(), a0, a1, a2);
                let wp_a = mk_ct_with_post(cp.arena_mut(), a0, a1, a2, fin_a);
                mk_c_imp(cp.arena_mut(), tc_a, wp_a)
            };
            let sf = cp.use_lemma(ct_taint_check_sound_full, sf_s, vec![], vec![(0, isa_ty, visa), (1, prog_ty, nil_p), (2, env_ty, venv)])?;
            let wp_nil_fin = cp.mp(&l, sf, chk_n)?;
            let wp_c = cp.arena_mut().mk_const0(C_CT_WITH_POST);
            let r_isa = cp.refl(visa)?;
            let r_e = cp.refl(venv)?;
            let r_nil = cp.refl(nil_p)?;
            let rw_fin = cp.app_many_eq(wp_c, &[r_isa, r_nil, r_e, fin_n])?;
            let wp_nil = cp.eq_mp(rw_fin, wp_nil_fin)?;
            let rw = cp.app_many_eq(wp_c, &[r_isa, rep_z, r_e, r_e])?;
            let wp_z = cp.eq_mp_rev(rw, wp_nil)?;
            let bz = cp.beta(pred, nz)?;
            cp.eq_mp_rev(bz, wp_z)?
        };
        // Suc case: ct_repeat body (suc k) = append body (ct_repeat body k)
        let th_suc = {
            let vk = cp.arena_mut().mk_fvar(11, nat);
            let sk = mk_nat_suc(cp.arena_mut(), vk);
            let ih_tm = cp.arena_mut().mk_app(pred, vk);
            let b_vk = cp.beta(pred, vk)?;
            let a_ih = cp.assume(ih_tm);
            let ih = cp.eq_mp(b_vk, a_ih)?;
            let rep_k = mk_ct_repeat(cp.arena_mut(), vbody, vk);
            let seq_s = {
                let a0 = cp.arena_mut().mk_fvar(0, isa_ty);
                let a1 = cp.arena_mut().mk_fvar(1, prog_ty);
                let a2 = cp.arena_mut().mk_fvar(2, prog_ty);
                let a3 = cp.arena_mut().mk_fvar(3, env_ty);
                let a4 = cp.arena_mut().mk_fvar(4, env_ty);
                let a5 = cp.arena_mut().mk_fvar(5, env_ty);
                let w1 = mk_ct_with_post(cp.arena_mut(), a0, a1, a3, a4);
                let w2 = mk_ct_with_post(cp.arena_mut(), a0, a2, a4, a5);
                let ap = mk_append(cp.arena_mut(), ity, a1, a2);
                let w3 = mk_ct_with_post(cp.arena_mut(), a0, ap, a3, a5);
                let w23 = mk_c_imp(cp.arena_mut(), w2, w3);
                mk_c_imp(cp.arena_mut(), w1, w23)
            };
            let th_seq = cp.use_lemma(
                ct_seq_with_post,
                seq_s,
                vec![],
                vec![
                    (0, isa_ty, visa),
                    (1, prog_ty, vbody),
                    (2, prog_ty, rep_k),
                    (3, env_ty, venv),
                    (4, env_ty, venv),
                    (5, env_ty, venv),
                ],
            )?;
            let wp_app = cp.mp_many(&l, th_seq, &[wp_body, ih])?;
            let rep_s_s = {
                let b0 = cp.arena_mut().mk_fvar(0, prog_ty);
                let n0 = cp.arena_mut().mk_fvar(1, nat);
                let sn0 = mk_nat_suc(cp.arena_mut(), n0);
                let lhs_r = mk_ct_repeat(cp.arena_mut(), b0, sn0);
                let rk0 = mk_ct_repeat(cp.arena_mut(), b0, n0);
                let rhs_r = mk_append(cp.arena_mut(), ity, b0, rk0);
                cp.arena_mut().mk_eq_typed(prog_ty, lhs_r, rhs_r)
            };
            let rep_s = cp.use_lemma(ct_repeat_suc, rep_s_s, vec![], vec![(0, prog_ty, vbody), (1, nat, vk)])?;
            let wp_c = cp.arena_mut().mk_const0(C_CT_WITH_POST);
            let r_isa = cp.refl(visa)?;
            let r_e = cp.refl(venv)?;
            let rw = cp.app_many_eq(wp_c, &[r_isa, rep_s, r_e, r_e])?;
            let wp_sk = cp.eq_mp_rev(rw, wp_app)?;
            let b_sk = cp.beta(pred, sk)?;
            let p_sk = cp.eq_mp_rev(b_sk, wp_sk)?;
            let d = cp.disch(&l, ih_tm, p_sk)?;
            cp.forall_intro(&l, 11, nat, d)?
        };
        let all_n = cp.nat_ind(&nl, pred, th_zero, th_suc)?;
        // Convert ConstantTimeWithPost -> ConstantTimeSecrets
        let vm = cp.arena_mut().mk_fvar(12, nat);
        let wp_m = cp.forall_elim(&l, all_n, vm)?;
        let rep_m = mk_ct_repeat(cp.arena_mut(), vbody, vm);
        let imp_s = {
            let a0 = cp.arena_mut().mk_fvar(0, isa_ty);
            let a1 = cp.arena_mut().mk_fvar(1, prog_ty);
            let a2 = cp.arena_mut().mk_fvar(2, env_ty);
            let a3 = cp.arena_mut().mk_fvar(3, env_ty);
            let wp_a = mk_ct_with_post(cp.arena_mut(), a0, a1, a2, a3);
            let cts_a = mk_constant_time_secrets(cp.arena_mut(), a0, a1, a2);
            mk_c_imp(cp.arena_mut(), wp_a, cts_a)
        };
        let imp = cp.use_lemma(
            ct_with_post_implies_ct,
            imp_s,
            vec![],
            vec![(0, isa_ty, visa), (1, prog_ty, rep_m), (2, env_ty, venv), (3, env_ty, venv)],
        )?;
        let cts_m = cp.mp(&l, imp, wp_m)?;
        let all_cts = cp.forall_intro(&l, 12, nat, cts_m)?;
        let d2 = cp.disch(&l, h_le_tm, all_cts)?;
        cp.disch(&l, h_wp_tm, d2)
    })?;

    // ct_call:
    // ConstantTimeWithPost isa prologue e0 e1 ==>
    // ConstantTimeWithPost isa callee e1 e2 ==>
    // ConstantTimeWithPost isa epilogue e2 e3 ==>
    //   ConstantTimeSecrets isa (ct_call_prog prologue callee epilogue) e0
    let ct_call = admit_factored_thm(core, register_constant_time_sigs, |cp| {
        let isa_ty = ty_isa_table(cp.arena_mut());
        let ity = ty_ct_instr(cp.arena_mut());
        let prog_ty = ty_ct_prog(cp.arena_mut());
        let env_ty = ty_ct_env(cp.arena_mut());
        let visa = cp.arena_mut().mk_fvar(0, isa_ty);
        let vp = cp.arena_mut().mk_fvar(1, prog_ty);
        let vc = cp.arena_mut().mk_fvar(2, prog_ty);
        let ve = cp.arena_mut().mk_fvar(3, prog_ty);
        let ve0 = cp.arena_mut().mk_fvar(4, env_ty);
        let ve1 = cp.arena_mut().mk_fvar(5, env_ty);
        let ve2 = cp.arena_mut().mk_fvar(6, env_ty);
        let ve3 = cp.arena_mut().mk_fvar(7, env_ty);

        let h1_tm = mk_ct_with_post(cp.arena_mut(), visa, vp, ve0, ve1);
        let h2_tm = mk_ct_with_post(cp.arena_mut(), visa, vc, ve1, ve2);
        let h3_tm = mk_ct_with_post(cp.arena_mut(), visa, ve, ve2, ve3);
        let h1 = cp.assume(h1_tm);
        let h2 = cp.assume(h2_tm);
        let h3 = cp.assume(h3_tm);

        let seq_s = {
            let a0 = cp.arena_mut().mk_fvar(0, isa_ty);
            let a1 = cp.arena_mut().mk_fvar(1, prog_ty);
            let a2 = cp.arena_mut().mk_fvar(2, prog_ty);
            let a3 = cp.arena_mut().mk_fvar(3, env_ty);
            let a4 = cp.arena_mut().mk_fvar(4, env_ty);
            let a5 = cp.arena_mut().mk_fvar(5, env_ty);
            let w1 = mk_ct_with_post(cp.arena_mut(), a0, a1, a3, a4);
            let w2 = mk_ct_with_post(cp.arena_mut(), a0, a2, a4, a5);
            let ap = mk_append(cp.arena_mut(), ity, a1, a2);
            let w3 = mk_ct_with_post(cp.arena_mut(), a0, ap, a3, a5);
            let w23 = mk_c_imp(cp.arena_mut(), w2, w3);
            mk_c_imp(cp.arena_mut(), w1, w23)
        };
        let th_ce = cp.use_lemma(
            ct_seq_with_post,
            seq_s,
            vec![],
            vec![
                (0, isa_ty, visa),
                (1, prog_ty, vc),
                (2, prog_ty, ve),
                (3, env_ty, ve1),
                (4, env_ty, ve2),
                (5, env_ty, ve3),
            ],
        )?;
        let wp_ce = cp.mp_many(&l, th_ce, &[h2, h3])?;
        let app_ce = mk_append(cp.arena_mut(), ity, vc, ve);
        let th_pce = cp.use_lemma(
            ct_seq_with_post,
            seq_s,
            vec![],
            vec![
                (0, isa_ty, visa),
                (1, prog_ty, vp),
                (2, prog_ty, app_ce),
                (3, env_ty, ve0),
                (4, env_ty, ve1),
                (5, env_ty, ve3),
            ],
        )?;
        let wp_pce = cp.mp_many(&l, th_pce, &[h1, wp_ce])?;
        let app_pce = mk_append(cp.arena_mut(), ity, vp, app_ce);
        let imp_s = {
            let a0 = cp.arena_mut().mk_fvar(0, isa_ty);
            let a1 = cp.arena_mut().mk_fvar(1, prog_ty);
            let a2 = cp.arena_mut().mk_fvar(2, env_ty);
            let a3 = cp.arena_mut().mk_fvar(3, env_ty);
            let wp_a = mk_ct_with_post(cp.arena_mut(), a0, a1, a2, a3);
            let cts_a = mk_constant_time_secrets(cp.arena_mut(), a0, a1, a2);
            mk_c_imp(cp.arena_mut(), wp_a, cts_a)
        };
        let imp = cp.use_lemma(
            ct_with_post_implies_ct,
            imp_s,
            vec![],
            vec![(0, isa_ty, visa), (1, prog_ty, app_pce), (2, env_ty, ve0), (3, env_ty, ve3)],
        )?;
        let cts_app = cp.mp(&l, imp, wp_pce)?;
        let u_call = ref_unfold_3(
            cp,
            ct_call_prog_unfold,
            C_CT_CALL_PROG,
            [prog_ty, prog_ty, prog_ty],
            prog_ty,
            &mk_ct_call_prog_rhs,
            [vp, vc, ve],
        )?;
        let cts_c = cp.arena_mut().mk_const0(C_CONSTANT_TIME_SECRETS);
        let r_isa = cp.refl(visa)?;
        let r_e0 = cp.refl(ve0)?;
        let rw = cp.app_many_eq(cts_c, &[r_isa, u_call, r_e0])?;
        let cts_call = cp.eq_mp_rev(rw, cts_app)?;
        let d3 = cp.disch(&l, h3_tm, cts_call)?;
        let d2 = cp.disch(&l, h2_tm, d3)?;
        cp.disch(&l, h1_tm, d2)
    })?;

    // ct_heap_taint_sound (anti-laundering theorem!):
    // For ANY dynamic heap store of a Secret register (ct=F, is_mem=T, is_stack=F, is_store=T, env_regs[src2]=Secret)
    // followed by ANY dynamic heap load (ct=F, is_mem=T, is_stack=F, is_store=F) into dst:
    //   env_heap after store = Secret  AND  env_regs after load at dst = Secret!
    let ct_heap_taint_sound = admit_factored_thm(core, register_constant_time_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let b = cp.arena().ty_bool();
        let lbl = ty_label(cp.arena_mut());
        let isa_ty = ty_isa_table(cp.arena_mut());
        let env_ty = ty_ct_env(cp.arena_mut());
        let ity = ty_ct_instr(cp.arena_mut());
        let e_ftys = ct_env_field_tys(cp.arena_mut());

        let visa = cp.arena_mut().mk_fvar(0, isa_ty);
        let venv = cp.arena_mut().mk_fvar(1, env_ty);
        let vst = cp.arena_mut().mk_fvar(2, ity);
        let vld = cp.arena_mut().mk_fvar(3, ity);
        let ct_t = mk_c_true(cp.arena_mut());
        let ct_f = mk_c_false(cp.arena_mut());
        let sec_c = mk_lbl_secret(cp.arena_mut());

        let op_st = mk_in_op(cp.arena_mut(), vst);
        let row_st = cp.arena_mut().mk_app(visa, op_st);
        let rf_st = mk_isa_role_flags(cp.arena_mut(), row_st);
        let op_ld = mk_in_op(cp.arena_mut(), vld);
        let row_ld = cp.arena_mut().mk_app(visa, op_ld);
        let rf_ld = mk_isa_role_flags(cp.arena_mut(), row_ld);

        let is_ct_st = mk_isa_is_ct(cp.arena_mut(), row_st);
        let h1_tm = cp.arena_mut().mk_eq_typed(b, is_ct_st, ct_f);
        let is_mem_st = mk_rf_pred(cp.arena_mut(), C_RF_IS_MEM, rf_st);
        let h2_tm = cp.arena_mut().mk_eq_typed(b, is_mem_st, ct_t);
        let is_stk_st = mk_in_is_stack(cp.arena_mut(), vst);
        let h3_tm = cp.arena_mut().mk_eq_typed(b, is_stk_st, ct_f);
        let is_str_st = mk_in_is_store(cp.arena_mut(), vst);
        let h4_tm = cp.arena_mut().mk_eq_typed(b, is_str_st, ct_t);
        let er_v = mk_env_regs(cp.arena_mut(), venv);
        let s2_st = mk_in_src2(cp.arena_mut(), vst);
        let l2_v = cp.arena_mut().mk_app(er_v, s2_st);
        let h5_tm = cp.arena_mut().mk_eq_typed(lbl, l2_v, sec_c);
        let is_ct_ld = mk_isa_is_ct(cp.arena_mut(), row_ld);
        let h6_tm = cp.arena_mut().mk_eq_typed(b, is_ct_ld, ct_f);
        let is_mem_ld = mk_rf_pred(cp.arena_mut(), C_RF_IS_MEM, rf_ld);
        let h7_tm = cp.arena_mut().mk_eq_typed(b, is_mem_ld, ct_t);
        let is_stk_ld = mk_in_is_stack(cp.arena_mut(), vld);
        let h8_tm = cp.arena_mut().mk_eq_typed(b, is_stk_ld, ct_f);
        let is_str_ld = mk_in_is_store(cp.arena_mut(), vld);
        let h9_tm = cp.arena_mut().mk_eq_typed(b, is_str_ld, ct_f);

        let h1 = cp.assume(h1_tm);
        let h2 = cp.assume(h2_tm);
        let h3 = cp.assume(h3_tm);
        let h4 = cp.assume(h4_tm);
        let h5 = cp.assume(h5_tm);
        let h6 = cp.assume(h6_tm);
        let h7 = cp.assume(h7_tm);
        let h8 = cp.assume(h8_tm);
        let h9 = cp.assume(h9_tm);

        let dest_cond = |a: &HolArena, tm: TermId| -> Result<(TermId, TermId), CombError> {
            let (f_e, e_tm) = dest_app(a, tm)?;
            let (_, t_tm) = dest_app(a, f_e)?;
            Ok((t_tm, e_tm))
        };

        // Step 1: reduce env1 = ct_taint_step isa venv vst
        let env1 = mk_ct_taint_step(cp.arena_mut(), visa, venv, vst);
        let u_st = ref_unfold_3(
            cp,
            ct_taint_step_unfold,
            C_CT_TAINT_STEP,
            [isa_ty, env_ty, ity],
            env_ty,
            &mk_ct_taint_step_rhs,
            [visa, venv, vst],
        )?;
        let (_, _, st_rhs) = cp.arena().dest_eq(u_st.concl)?;
        let (c_ct, c_nc) = dest_cond(cp.arena(), st_rhs)?;
        let (c_mem, c_nm) = dest_cond(cp.arena(), c_nc)?;
        let (c_stk, c_hp) = dest_cond(cp.arena(), c_mem)?;
        let (c_hst, c_hld) = dest_cond(cp.arena(), c_hp)?;
        let cr_st1 = cond_reduce(cp, env_ty, h1, c_ct, c_nc, false)?;
        let cr_st2 = cond_reduce(cp, env_ty, h2, c_mem, c_nm, true)?;
        let cr_st3 = cond_reduce(cp, env_ty, h3, c_stk, c_hp, false)?;
        let cr_st4 = cond_reduce(cp, env_ty, h4, c_hst, c_hld, true)?;
        let e1_eq = cp.trans_chain(&[u_st, cr_st1, cr_st2, cr_st3, cr_st4])?;
        let er = mk_env_regs(cp.arena_mut(), venv);
        let ef = mk_env_flags(cp.arena_mut(), venv);
        let es = mk_env_stack(cp.arena_mut(), venv);
        let eh = mk_env_heap(cp.arena_mut(), venv);
        let s2_st2 = mk_in_src2(cp.arena_mut(), vst);
        let l2_st = cp.arena_mut().mk_app(er, s2_st2);
        let eh1_tm = mk_label_join(cp.arena_mut(), eh, l2_st);
        let eh_c = cp.arena_mut().mk_const0(C_ENV_HEAP);
        let p_eh = ref_rec_proj_mk(cp, &ct_env_rec, C_MK_CT_ENV, C_ENV_HEAP, &e_ftys, 3, &[er, ef, es, eh1_tm])?;
        let j_c = cp.arena_mut().mk_const0(C_LABEL_JOIN);
        let r_eh = cp.refl(eh)?;
        let j_a = cp.app2_eq(j_c, r_eh, h5)?;
        let j_sr = ref_join_sec_r(cp, eh);
        let j_eq = cp.trans(j_a, j_sr)?;
        let eh_e1 = cp.app_eq(eh_c, e1_eq)?;
        let heap_is_sec = cp.trans_chain(&[eh_e1, p_eh, j_eq])?;

        // Step 2: reduce env2 = ct_taint_step isa env1 vld -> env_regs env2 (in_dst vld) = Secret
        let u_ld = ref_unfold_3(
            cp,
            ct_taint_step_unfold,
            C_CT_TAINT_STEP,
            [isa_ty, env_ty, ity],
            env_ty,
            &mk_ct_taint_step_rhs,
            [visa, env1, vld],
        )?;
        let (_, _, ld_rhs) = cp.arena().dest_eq(u_ld.concl)?;
        let (l_ct, l_nc) = dest_cond(cp.arena(), ld_rhs)?;
        let (l_mem, l_nm) = dest_cond(cp.arena(), l_nc)?;
        let (l_stk, l_hp) = dest_cond(cp.arena(), l_mem)?;
        let (l_hst, l_hld) = dest_cond(cp.arena(), l_hp)?;
        let cr_ld1 = cond_reduce(cp, env_ty, h6, l_ct, l_nc, false)?;
        let cr_ld2 = cond_reduce(cp, env_ty, h7, l_mem, l_nm, true)?;
        let cr_ld3 = cond_reduce(cp, env_ty, h8, l_stk, l_hp, false)?;
        let cr_ld4 = cond_reduce(cp, env_ty, h9, l_hst, l_hld, false)?;
        let e2_eq = cp.trans_chain(&[u_ld, cr_ld1, cr_ld2, cr_ld3, cr_ld4])?;
        let er1 = mk_env_regs(cp.arena_mut(), env1);
        let ef1 = mk_env_flags(cp.arena_mut(), env1);
        let es1 = mk_env_stack(cp.arena_mut(), env1);
        let eh1 = mk_env_heap(cp.arena_mut(), env1);
        let dst_ld = mk_in_dst(cp.arena_mut(), vld);
        let er2_tm = mk_fn_update(cp.arena_mut(), nat, lbl, er1, dst_ld, eh1);
        let er_c = cp.arena_mut().mk_const0(C_ENV_REGS);
        let p_er = ref_rec_proj_mk(cp, &ct_env_rec, C_MK_CT_ENV, C_ENV_REGS, &e_ftys, 0, &[er2_tm, ef1, es1, eh1])?;
        let r_dst = cp.refl(dst_ld)?;
        let er_e2 = cp.app_eq(er_c, e2_eq)?;
        let er_e2_d = cp.mk_comb(er_e2, r_dst)?;
        let p_er_d = cp.mk_comb(p_er, r_dst)?;
        let fu_same = ref_fn_update_same(cp, nat, lbl, er1, dst_ld, eh1)?;
        let ld_dst_sec = cp.trans_chain(&[er_e2_d, p_er_d, fu_same, heap_is_sec])?;
        let both = cp.conj(&l, heap_is_sec, ld_dst_sec)?;
        cp.disch_many(&l, &[h1_tm, h2_tm, h3_tm, h4_tm, h5_tm, h6_tm, h7_tm, h8_tm, h9_tm], both)
    })?;

    // ct_self_zero_public:
    // For any CT=true self-zeroing instruction (in_is_self_zero=T, src1=src2),
    // env_regs (ct_taint_step isa env instr) (in_dst instr) = Public!
    let ct_self_zero_public = admit_factored_thm(core, register_constant_time_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let b = cp.arena().ty_bool();
        let lbl = ty_label(cp.arena_mut());
        let isa_ty = ty_isa_table(cp.arena_mut());
        let env_ty = ty_ct_env(cp.arena_mut());
        let ity = ty_ct_instr(cp.arena_mut());
        let e_ftys = ct_env_field_tys(cp.arena_mut());

        let visa = cp.arena_mut().mk_fvar(0, isa_ty);
        let venv = cp.arena_mut().mk_fvar(1, env_ty);
        let vin = cp.arena_mut().mk_fvar(2, ity);
        let ct_t = mk_c_true(cp.arena_mut());
        let pub_c = mk_lbl_public(cp.arena_mut());

        let op_in = mk_in_op(cp.arena_mut(), vin);
        let row = cp.arena_mut().mk_app(visa, op_in);
        let is_ct_r = mk_isa_is_ct(cp.arena_mut(), row);
        let h1_tm = cp.arena_mut().mk_eq_typed(b, is_ct_r, ct_t);
        let is_sz_in = mk_in_is_self_zero(cp.arena_mut(), vin);
        let h2_tm = cp.arena_mut().mk_eq_typed(b, is_sz_in, ct_t);
        let s1_h = mk_in_src1(cp.arena_mut(), vin);
        let s2_h = mk_in_src2(cp.arena_mut(), vin);
        let h3_tm = cp.arena_mut().mk_eq_typed(nat, s1_h, s2_h);
        let h1 = cp.assume(h1_tm);
        let h2 = cp.assume(h2_tm);
        let h3 = cp.assume(h3_tm);

        let u = ref_unfold_3(
            cp,
            ct_taint_step_unfold,
            C_CT_TAINT_STEP,
            [isa_ty, env_ty, ity],
            env_ty,
            &mk_ct_taint_step_rhs,
            [visa, venv, vin],
        )?;
        let (_, _, rhs) = cp.arena().dest_eq(u.concl)?;
        let (f_e, e_nc) = dest_app(cp.arena(), rhs)?;
        let (_, e_ct) = dest_app(cp.arena(), f_e)?;
        let cr_ct = cond_reduce(cp, env_ty, h1, e_ct, e_nc, true)?;
        let e_eq = cp.trans(u, cr_ct)?;

        let er = mk_env_regs(cp.arena_mut(), venv);
        let ef = mk_env_flags(cp.arena_mut(), venv);
        let es = mk_env_stack(cp.arena_mut(), venv);
        let eh = mk_env_heap(cp.arena_mut(), venv);
        let rf = mk_isa_role_flags(cp.arena_mut(), row);
        let dst = mk_in_dst(cp.arena_mut(), vin);
        let s1 = mk_in_src1(cp.arena_mut(), vin);
        let s2 = mk_in_src2(cp.arena_mut(), vin);
        let l1 = cp.arena_mut().mk_app(er, s1);
        let l2 = cp.arena_mut().mk_app(er, s2);
        let j12 = mk_label_join(cp.arena_mut(), l1, l2);
        let rfl_p = mk_rf_pred(cp.arena_mut(), C_RF_READS_FLAGS, rf);
        let fl_c = mk_c_cond(cp.arena_mut(), lbl, rfl_p, ef, pub_c);
        let in_lbl = mk_label_join(cp.arena_mut(), j12, fl_c);
        let sz_p = mk_in_is_self_zero(cp.arena_mut(), vin);
        let s12_eq = cp.arena_mut().mk_eq_typed(nat, s1, s2);
        let sz = mk_c_and(cp.arena_mut(), sz_p, s12_eq);
        let dst_lbl = mk_c_cond(cp.arena_mut(), lbl, sz, pub_c, in_lbl);
        let er_ct = mk_fn_update(cp.arena_mut(), nat, lbl, er, dst, dst_lbl);
        let wfl_p = mk_rf_pred(cp.arena_mut(), C_RF_WRITES_FLAGS, rf);
        let ef_ct = mk_c_cond(cp.arena_mut(), lbl, wfl_p, j12, ef);

        let er_c = cp.arena_mut().mk_const0(C_ENV_REGS);
        let p_er = ref_rec_proj_mk(cp, &ct_env_rec, C_MK_CT_ENV, C_ENV_REGS, &e_ftys, 0, &[er_ct, ef_ct, es, eh])?;
        let r_dst = cp.refl(dst)?;
        let tr_th = cp.truth(&l);
        let h2_b = cp.eq_mp_rev(h2, tr_th)?;
        let sz_conj = cp.conj(&l, h2_b, h3)?;
        let sz_t = cp.eq_to_true(&l, sz_conj);
        let dl_pub = cond_reduce(cp, lbl, sz_t, pub_c, in_lbl, true)?;
        let er_e = cp.app_eq(er_c, e_eq)?;
        let er_ed = cp.mk_comb(er_e, r_dst)?;
        let p_erd = cp.mk_comb(p_er, r_dst)?;
        let fu_same = ref_fn_update_same(cp, nat, lbl, er, dst, dst_lbl)?;
        let out = cp.trans_chain(&[er_ed, p_erd, fu_same, dl_pub])?;
        cp.disch_many(&l, &[h1_tm, h2_tm, h3_tm], out)
    })?;

    // ------------------------------------------------------------------------
    // 9. Reference ISA (`C_STD_ISA`), Concrete Controls & Positive Witnesses
    // ------------------------------------------------------------------------
    let mk_std_row = |a: &mut HolArena, op: u32, op_cls: u8, rf_mask: u8, is_ct: bool| -> TermId {
        let u_op = mk_unary(a, op);
        let op16 = mk_bv16_of_nat(a, u_op);
        let enc_p = mk_bv32_zero(a);
        let enc_m = mk_bv32_zero(a);
        let n_cls = mk_nat_numeral(a, u128::from(op_cls));
        let cls8 = mk_bv8_of_nat(a, n_cls);
        let n_rf = mk_nat_numeral(a, u128::from(rf_mask));
        let rf8 = mk_bv8_of_nat(a, n_rf);
        let ct_b = if is_ct { mk_c_true(a) } else { mk_c_false(a) };
        mk_isa_row(a, op16, enc_p, enc_m, cls8, rf8, op16, ct_b)
    };

    let std_rows_spec: &[(u32, u8, u8, bool)] = &[
        (OP_ADD, 1, RF_MASK_WRITES_FLAGS, true),
        (OP_SUB, 1, RF_MASK_WRITES_FLAGS, true),
        (OP_XOR, 1, RF_MASK_WRITES_FLAGS, true),
        (OP_ROR, 2, RF_MASK_WRITES_FLAGS, true),
        (OP_CMP, 3, RF_MASK_WRITES_FLAGS, true),
        (OP_CMOV, 0, RF_MASK_READS_FLAGS, true),
        (OP_MEM_LOAD, 5, RF_MASK_IS_MEM, false),
        (OP_MEM_STORE, 5, RF_MASK_IS_MEM, false),
        (OP_DIV, 1, RF_MASK_IS_VARLAT | RF_MASK_WRITES_FLAGS, false),
        (OP_JCC, 4, RF_MASK_IS_COND_BRANCH | RF_MASK_READS_FLAGS, false),
        (OP_JMP_R, 4, RF_MASK_IS_INDIRECT_CF, false),
        (OP_SYSCALL, 9, RF_MASK_IS_SYSCALL, false),
    ];

    let mk_std_isa_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let rty = ty_isa_row(a);
        let vop = a.mk_fvar(0, nat);
        let mut acc = mk_std_row(a, OP_TRAP, 8, RF_MASK_IS_TRAP, false);
        for &(op, cls, rf, ct) in std_rows_spec.iter().rev() {
            let row_tm = mk_std_row(a, op, cls, rf, ct);
            let uop = mk_unary(a, op);
            let eq = a.mk_eq_typed(nat, vop, uop);
            acc = mk_c_cond(a, rty, eq, row_tm, acc);
        }
        Ok(mk_lam(a, 0, nat, acc))
    };
    let std_isa_def =
        admit_def_const_safe(core, C_STD_ISA, 0, register_constant_time_sigs, mk_std_isa_rhs)?;
    let std_isa_unfold = admit_unfold_safe(
        core,
        C_STD_ISA,
        0,
        std_isa_def,
        |a| vec![ty_nat(a)],
        register_constant_time_sigs,
        mk_std_isa_rhs,
    )?;

    // Helper: concrete instruction builder
    let mk_in = |a: &mut HolArena,
                 op: u32,
                 dst: u32,
                 s1: u32,
                 s2: u32,
                 imm: u32,
                 sz: bool,
                 stk: bool,
                 st: bool|
     -> TermId {
        let t_op = mk_unary(a, op);
        let t_dst = mk_unary(a, dst);
        let t_s1 = mk_unary(a, s1);
        let t_s2 = mk_unary(a, s2);
        let t_imm = mk_unary(a, imm);
        let t_sz = if sz { mk_c_true(a) } else { mk_c_false(a) };
        let t_stk = if stk { mk_c_true(a) } else { mk_c_false(a) };
        let t_st = if st { mk_c_true(a) } else { mk_c_false(a) };
        mk_ct_instr(a, t_op, t_dst, t_s1, t_s2, t_imm, t_sz, t_stk, t_st)
    };

    let mk_prog_list = |a: &mut HolArena, instrs: &[TermId]| -> TermId {
        let ity = ty_ct_instr(a);
        let mut acc = mk_nil(a, ity);
        for &ins in instrs.iter().rev() {
            acc = mk_cons(a, ity, ins, acc);
        }
        acc
    };

    // Helper: concrete env with specified secret register IDs and flags/heap labels
    let mk_env_with_secrets =
        |a: &mut HolArena, secret_regs: &[u32], fl_sec: bool, hp_sec: bool| -> TermId {
            let nat = ty_nat(a);
            let lbl = ty_label(a);
            let pub_c = mk_lbl_public(a);
            let sec_c = mk_lbl_secret(a);
            let vr = a.mk_fvar(90, nat);
            let mut er_body = pub_c;
            for &r_id in secret_regs.iter().rev() {
                let ur = mk_unary(a, r_id);
                let eq = a.mk_eq_typed(nat, vr, ur);
                er_body = mk_c_cond(a, lbl, eq, sec_c, er_body);
            }
            let er = mk_lam(a, 90, nat, er_body);
            let ef = if fl_sec { sec_c } else { pub_c };
            let es = mk_lam(a, 91, nat, pub_c);
            let eh = if hp_sec { sec_c } else { pub_c };
            mk_ct_env(a, er, ef, es, eh)
        };

    // Concrete programs & environments (DefConst)
    let mk_prog_neg_branch_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let ins = mk_in(a, OP_JCC, 0, 0, 0, 0, false, false, false);
        Ok(mk_prog_list(a, &[ins]))
    };
    let prog_neg_branch_def = admit_def_const_safe(
        core,
        C_PROG_NEG_BRANCH,
        0,
        register_constant_time_sigs,
        mk_prog_neg_branch_rhs,
    )?;
    let mk_env_neg_branch_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        Ok(mk_env_with_secrets(a, &[], true, false))
    };
    let env_neg_branch_def = admit_def_const_safe(
        core,
        C_ENV_NEG_BRANCH,
        0,
        register_constant_time_sigs,
        mk_env_neg_branch_rhs,
    )?;

    let mk_prog_neg_sbox_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        // LOAD_HEAP dst=2, addr=r1(Secret), is_stack=false, is_store=false
        let ins = mk_in(a, OP_MEM_LOAD, 2, 1, 0, 0, false, false, false);
        Ok(mk_prog_list(a, &[ins]))
    };
    let prog_neg_sbox_def = admit_def_const_safe(
        core,
        C_PROG_NEG_SBOX,
        0,
        register_constant_time_sigs,
        mk_prog_neg_sbox_rhs,
    )?;
    let mk_env_neg_sbox_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        Ok(mk_env_with_secrets(a, &[1], false, false))
    };
    let env_neg_sbox_def = admit_def_const_safe(
        core,
        C_ENV_NEG_SBOX,
        0,
        register_constant_time_sigs,
        mk_env_neg_sbox_rhs,
    )?;

    let mk_prog_neg_div_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        // DIV dst=3, lhs=r1(Secret), rhs=r2(Public)
        let ins = mk_in(a, OP_DIV, 3, 1, 2, 0, false, false, false);
        Ok(mk_prog_list(a, &[ins]))
    };
    let prog_neg_div_def = admit_def_const_safe(
        core,
        C_PROG_NEG_DIV,
        0,
        register_constant_time_sigs,
        mk_prog_neg_div_rhs,
    )?;
    let mk_env_neg_div_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        Ok(mk_env_with_secrets(a, &[1], false, false))
    };
    let env_neg_div_def = admit_def_const_safe(
        core,
        C_ENV_NEG_DIV,
        0,
        register_constant_time_sigs,
        mk_env_neg_div_rhs,
    )?;

    let mk_prog_heap_launder_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        // 1. STORE_HEAP [r0(Public)], r1(Secret)
        // 2. LOAD_HEAP r2, [r0(Public)]
        // 3. DIV r3, r2, r0
        let i1 = mk_in(a, OP_MEM_STORE, 0, 0, 1, 0, false, false, true);
        let i2 = mk_in(a, OP_MEM_LOAD, 2, 0, 0, 0, false, false, false);
        let i3 = mk_in(a, OP_DIV, 3, 2, 0, 0, false, false, false);
        Ok(mk_prog_list(a, &[i1, i2, i3]))
    };
    let prog_heap_launder_def = admit_def_const_safe(
        core,
        C_PROG_HEAP_LAUNDER,
        0,
        register_constant_time_sigs,
        mk_prog_heap_launder_rhs,
    )?;
    let mk_env_heap_launder_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        Ok(mk_env_with_secrets(a, &[1], false, false))
    };
    let env_heap_launder_def = admit_def_const_safe(
        core,
        C_ENV_HEAP_LAUNDER,
        0,
        register_constant_time_sigs,
        mk_env_heap_launder_rhs,
    )?;

    let mk_prog_pos_cmov_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        // 1. CMP r0, r1(Secret), r2(Secret) -> taints flags := Secret
        // 2. CMOV r4, r2(Secret), r3(Secret) -> reads Secret flags, selects Secret value
        let i1 = mk_in(a, OP_CMP, 0, 1, 2, 0, false, false, false);
        let i2 = mk_in(a, OP_CMOV, 4, 2, 3, 0, false, false, false);
        Ok(mk_prog_list(a, &[i1, i2]))
    };
    let prog_pos_cmov_def = admit_def_const_safe(
        core,
        C_PROG_POS_CMOV,
        0,
        register_constant_time_sigs,
        mk_prog_pos_cmov_rhs,
    )?;
    let mk_env_pos_cmov_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        Ok(mk_env_with_secrets(a, &[1, 2, 3], false, false))
    };
    let env_pos_cmov_def = admit_def_const_safe(
        core,
        C_ENV_POS_CMOV,
        0,
        register_constant_time_sigs,
        mk_env_pos_cmov_rhs,
    )?;

    let mk_prog_pos_arx_qr_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        // ARX quarter-round with stack spills at fixed public [RSP(r0)+0] + self-zeroing XOR r5,r5:
        // 1. ADD r1, r1, r2
        // 2. XOR r4, r4, r1
        // 3. ROR r4, r4, 32
        // 4. STORE_STACK [r0+0], r4
        // 5. XOR r5, r5, r5 (self-zeroing -> Public)
        // 6. LOAD_STACK r4, [r0+0]
        // 7. ADD r3, r3, r4
        // 8. XOR r2, r2, r3
        // 9. ROR r2, r2, 24
        let i1 = mk_in(a, OP_ADD, 1, 1, 2, 0, false, false, false);
        let i2 = mk_in(a, OP_XOR, 4, 4, 1, 0, false, false, false);
        let i3 = mk_in(a, OP_ROR, 4, 4, 0, 32, false, false, false);
        let i4 = mk_in(a, OP_MEM_STORE, 0, 0, 4, 0, false, true, true);
        let i5 = mk_in(a, OP_XOR, 5, 5, 5, 0, true, false, false);
        let i6 = mk_in(a, OP_MEM_LOAD, 4, 0, 0, 0, false, true, false);
        let i7 = mk_in(a, OP_ADD, 3, 3, 4, 0, false, false, false);
        let i8 = mk_in(a, OP_XOR, 2, 2, 3, 0, false, false, false);
        let i9 = mk_in(a, OP_ROR, 2, 2, 0, 24, false, false, false);
        Ok(mk_prog_list(a, &[i1, i2, i3, i4, i5, i6, i7, i8, i9]))
    };
    let prog_pos_arx_qr_def = admit_def_const_safe(
        core,
        C_PROG_POS_ARX_QR,
        0,
        register_constant_time_sigs,
        mk_prog_pos_arx_qr_rhs,
    )?;
    let mk_env_pos_arx_qr_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        // r0 (RSP) = Public, r1..r5 = Secret
        Ok(mk_env_with_secrets(a, &[1, 2, 3, 4, 5], false, false))
    };
    let env_pos_arx_qr_def = admit_def_const_safe(
        core,
        C_ENV_POS_ARX_QR,
        0,
        register_constant_time_sigs,
        mk_env_pos_arx_qr_rhs,
    )?;

    // ------------------------------------------------------------------------
    // Concrete Evaluation Helpers (Fast O(log n) `bit_at` + `std_isa` lookup)
    // ------------------------------------------------------------------------

    // Prove ⊢ mk_nat_numeral(val) < pow2 (unary w) for val < 2^w
    fn prove_num_lt_pow2(
        cp: &mut CombProof<'_>,
        bv: &BvTheoryHashes,
        l: &LogicHashes,
        bit0_lt_h: Hash,
        bit1_lt_h: Hash,
        val: u32,
        w: u32,
    ) -> Result<Step, CombError> {
        let nat = ty_nat(cp.arena_mut());
        if val == 0 {
            let uw = mk_unary(cp.arena_mut(), w);
            return Ok(ref_pow2_pos(cp, bv, uw));
        }
        if w == 0 {
            return Err(CombError::Rule("prove_num_lt_pow2 overflow"));
        }
        let half = val >> 1;
        let sub = prove_num_lt_pow2(cp, bv, l, bit0_lt_h, bit1_lt_h, half, w - 1)?;
        let h_tm = mk_nat_numeral(cp.arena_mut(), u128::from(half));
        let u_prev = mk_unary(cp.arena_mut(), w - 1);
        let p_prev = mk_nat_pow2(cp.arena_mut(), u_prev);
        let v0 = cp.arena_mut().mk_fvar(0, nat);
        let v1 = cp.arena_mut().mk_fvar(1, nat);
        let step_lt = if (val & 1) == 0 {
            let b00 = crate::godel_switch::mk_nat_bit0(cp.arena_mut(), v0);
            let b01 = crate::godel_switch::mk_nat_bit0(cp.arena_mut(), v1);
            let h = mk_nat_lt(cp.arena_mut(), v0, v1);
            let c = mk_nat_lt(cp.arena_mut(), b00, b01);
            let s = mk_c_imp(cp.arena_mut(), h, c);
            let r = cp.use_lemma(bit0_lt_h, s, vec![], vec![(0, nat, h_tm), (1, nat, p_prev)])?;
            cp.mp(l, r, sub)?
        } else {
            let b10 = crate::godel_switch::mk_nat_bit1(cp.arena_mut(), v0);
            let b01 = crate::godel_switch::mk_nat_bit0(cp.arena_mut(), v1);
            let h = mk_nat_lt(cp.arena_mut(), v0, v1);
            let c = mk_nat_lt(cp.arena_mut(), b10, b01);
            let s = mk_c_imp(cp.arena_mut(), h, c);
            let r = cp.use_lemma(bit1_lt_h, s, vec![], vec![(0, nat, h_tm), (1, nat, p_prev)])?;
            cp.mp(l, r, sub)?
        };
        let ps = ref_pow2_suc(cp, bv, u_prev);
        let lt_c = cp.arena_mut().mk_const0(C_NAT_LT);
        let v_tm = mk_nat_numeral(cp.arena_mut(), u128::from(val));
        let rv = cp.refl(v_tm)?;
        let rw = cp.app2_eq(lt_c, rv, ps)?;
        cp.eq_mp_rev(rw, step_lt)
    }

    // Prove ⊢ bit_at (mk_nat_numeral val) (unary k) = T|F
    #[allow(clippy::too_many_arguments)]
    fn prove_bit_at_eval(
        cp: &mut CombProof<'_>,
        bit_at_zero_h: Hash,
        bit_at_b0z_h: Hash,
        bit_at_b1z_h: Hash,
        bit_at_b0s_h: Hash,
        bit_at_b1s_h: Hash,
        val: u32,
        k: u32,
    ) -> Result<Step, CombError> {
        let b = cp.arena().ty_bool();
        let nat = ty_nat(cp.arena_mut());
        let nz = mk_nat_zero(cp.arena_mut());
        if val == 0 {
            let v0 = cp.arena_mut().mk_fvar(0, nat);
            let lhs = mk_nat_bit_at(cp.arena_mut(), nz, v0);
            let cf = mk_c_false(cp.arena_mut());
            let s = cp.arena_mut().mk_eq_typed(b, lhs, cf);
            let uk = mk_unary(cp.arena_mut(), k);
            return cp.use_lemma(bit_at_zero_h, s, vec![], vec![(0, nat, uk)]);
        }
        let half = val >> 1;
        let h_tm = mk_nat_numeral(cp.arena_mut(), u128::from(half));
        if k == 0 {
            let v0 = cp.arena_mut().mk_fvar(0, nat);
            if (val & 1) == 0 {
                let b0 = crate::godel_switch::mk_nat_bit0(cp.arena_mut(), v0);
                let lhs = mk_nat_bit_at(cp.arena_mut(), b0, nz);
                let cf = mk_c_false(cp.arena_mut());
                let s = cp.arena_mut().mk_eq_typed(b, lhs, cf);
                cp.use_lemma(bit_at_b0z_h, s, vec![], vec![(0, nat, h_tm)])
            } else {
                let b1 = crate::godel_switch::mk_nat_bit1(cp.arena_mut(), v0);
                let lhs = mk_nat_bit_at(cp.arena_mut(), b1, nz);
                let ct = mk_c_true(cp.arena_mut());
                let s = cp.arena_mut().mk_eq_typed(b, lhs, ct);
                cp.use_lemma(bit_at_b1z_h, s, vec![], vec![(0, nat, h_tm)])
            }
        } else {
            let v0 = cp.arena_mut().mk_fvar(0, nat);
            let v1 = cp.arena_mut().mk_fvar(1, nat);
            let sv1 = mk_nat_suc(cp.arena_mut(), v1);
            let uk_prev = mk_unary(cp.arena_mut(), k - 1);
            let step1 = if (val & 1) == 0 {
                let b0 = crate::godel_switch::mk_nat_bit0(cp.arena_mut(), v0);
                let lhs = mk_nat_bit_at(cp.arena_mut(), b0, sv1);
                let rhs = mk_nat_bit_at(cp.arena_mut(), v0, v1);
                let s = cp.arena_mut().mk_eq_typed(b, lhs, rhs);
                cp.use_lemma(bit_at_b0s_h, s, vec![], vec![(0, nat, h_tm), (1, nat, uk_prev)])?
            } else {
                let b1 = crate::godel_switch::mk_nat_bit1(cp.arena_mut(), v0);
                let lhs = mk_nat_bit_at(cp.arena_mut(), b1, sv1);
                let rhs = mk_nat_bit_at(cp.arena_mut(), v0, v1);
                let s = cp.arena_mut().mk_eq_typed(b, lhs, rhs);
                cp.use_lemma(bit_at_b1s_h, s, vec![], vec![(0, nat, h_tm), (1, nat, uk_prev)])?
            };
            let step2 = prove_bit_at_eval(
                cp,
                bit_at_zero_h,
                bit_at_b0z_h,
                bit_at_b1z_h,
                bit_at_b0s_h,
                bit_at_b1s_h,
                half,
                k - 1,
            )?;
            cp.trans(step1, step2)
        }
    }

    // Prove ⊢ rep_bv8 (bv8_of_nat (mk_nat_numeral mask)) = mk_nat_numeral mask
    let prove_bv8_rep_mask = |cp: &mut CombProof<'_>, mask: u8| -> Result<Step, CombError> {
        let nat = ty_nat(cp.arena_mut());
        let n_tm = mk_nat_numeral(cp.arena_mut(), u128::from(mask));
        let m8 = cp.arena_mut().mk_const0(C_BV8_MOD);
        // 1. rep_bv8 (bv8_of_nat n) = n mod bv8_mod
        let v0 = cp.arena_mut().mk_fvar(0, nat);
        let of_v0 = mk_bv8_of_nat(cp.arena_mut(), v0);
        let lhs_r = mk_bv8_rep(cp.arena_mut(), of_v0);
        let rhs_r = mk_nat_mod(cp.arena_mut(), v0, m8);
        let s_r = cp.arena_mut().mk_eq_typed(nat, lhs_r, rhs_r);
        let rep_mod = cp.use_lemma(bv.bv8.rep_of_nat, s_r, vec![], vec![(0, nat, n_tm)])?;
        // 2. n < pow2 (unary 8) = pow2 (numeral 8) = bv8_mod
        let lt_u8 = prove_num_lt_pow2(cp, &bv, &l, bit0_lt_bit0, bit1_lt_bit0, u32::from(mask), 8)?;
        let n8_eq_u8 = cp.prove_numeral_eq_unary(&na, 8)?;
        let pow2_c = cp.arena_mut().mk_const0(C_NAT_POW2);
        let p_eq = cp.app_eq(pow2_c, n8_eq_u8)?;
        let n8 = mk_nat_numeral(cp.arena_mut(), 8);
        let p8 = mk_nat_pow2(cp.arena_mut(), n8);
        let m8_def_s = cp.arena_mut().mk_eq_typed(nat, m8, p8);
        let m8_def = cp.ref_thm(bv.bv8.mod_def, m8_def_s);
        let m8_eq_pu8 = cp.trans(m8_def, p_eq)?;
        let lt_c = cp.arena_mut().mk_const0(C_NAT_LT);
        let rn = cp.refl(n_tm)?;
        let lt_rw = cp.app2_eq(lt_c, rn, m8_eq_pu8)?;
        let lt_m8 = cp.eq_mp_rev(lt_rw, lt_u8)?;
        let mod_eq = cp.nat_mod_of_lt(&na, n_tm, m8, lt_m8)?;
        cp.trans(rep_mod, mod_eq)
    };

    // Prove ⊢ rf_pred (bv8_of_nat (mk_nat_numeral mask)) = T|F
    let rf_unfolds = [
        (C_RF_IS_MEM, rf_is_mem_unfold, 0u32),
        (C_RF_IS_COND_BRANCH, rf_is_cond_branch_unfold, 1u32),
        (C_RF_IS_INDIRECT_CF, rf_is_indirect_cf_unfold, 2u32),
        (C_RF_IS_VARLAT, rf_is_varlat_unfold, 3u32),
        (C_RF_IS_SYSCALL, rf_is_syscall_unfold, 4u32),
        (C_RF_IS_TRAP, rf_is_trap_unfold, 5u32),
        (C_RF_READS_FLAGS, rf_reads_flags_unfold, 6u32),
        (C_RF_WRITES_FLAGS, rf_writes_flags_unfold, 7u32),
    ];

    let prove_rf_bit = |cp: &mut CombProof<'_>, mask: u8, bit_idx: usize| -> Result<Step, CombError> {
        let (pred_id, unf_h, k) = rf_unfolds[bit_idx];
        let b = cp.arena().ty_bool();
        let b8 = ty_bv8(cp.arena_mut());
        let v0 = cp.arena_mut().mk_fvar(0, b8);
        let lhs_s = mk_rf_pred(cp.arena_mut(), pred_id, v0);
        let uk = mk_unary(cp.arena_mut(), k);
        let rep0 = mk_bv8_rep(cp.arena_mut(), v0);
        let rhs_s = mk_nat_bit_at(cp.arena_mut(), rep0, uk);
        let s = cp.arena_mut().mk_eq_typed(b, lhs_s, rhs_s);
        let n_tm = mk_nat_numeral(cp.arena_mut(), u128::from(mask));
        let rf_tm = mk_bv8_of_nat(cp.arena_mut(), n_tm);
        let u = cp.use_lemma(unf_h, s, vec![], vec![(0, b8, rf_tm)])?;
        let rep_eq = prove_bv8_rep_mask(cp, mask)?;
        let ba_c = cp.arena_mut().mk_const0(C_NAT_BIT_AT);
        let r_uk = cp.refl(uk)?;
        let s1 = cp.app2_eq(ba_c, rep_eq, r_uk)?;
        let s2 = prove_bit_at_eval(
            cp,
            bit_at_zero,
            bit_at_bit0_zero,
            bit_at_bit1_zero,
            bit_at_bit0_suc,
            bit_at_bit1_suc,
            u32::from(mask),
            k,
        )?;
        cp.trans_chain(&[u, s1, s2])
    };

    // Prove ⊢ rf_has_leak_role (bv8_of_nat mask) = F (for mask with bits 0..5 all 0!)
    let prove_rf_no_leak = |cp: &mut CombProof<'_>, mask: u8| -> Result<Step, CombError> {
        let b = cp.arena().ty_bool();
        let b8 = ty_bv8(cp.arena_mut());
        let v0 = cp.arena_mut().mk_fvar(0, b8);
        let lhs_s = mk_rf_pred(cp.arena_mut(), C_RF_HAS_LEAK_ROLE, v0);
        let rhs_lam = mk_rf_has_leak_rhs(cp.arena_mut())?;
        let app = cp.arena_mut().mk_app(rhs_lam, v0);
        let b_eq = cp.beta_normalize_eq(app)?;
        let (_, _, rhs_s) = cp.arena().dest_eq(b_eq.concl)?;
        let s = cp.arena_mut().mk_eq_typed(b, lhs_s, rhs_s);
        let n_tm = mk_nat_numeral(cp.arena_mut(), u128::from(mask));
        let rf_tm = mk_bv8_of_nat(cp.arena_mut(), n_tm);
        let u = cp.use_lemma(rf_has_leak_role_unfold, s, vec![], vec![(0, b8, rf_tm)])?;
        let b0 = prove_rf_bit(cp, mask, 0)?;
        let b1 = prove_rf_bit(cp, mask, 1)?;
        let b2 = prove_rf_bit(cp, mask, 2)?;
        let b3 = prove_rf_bit(cp, mask, 3)?;
        let b4 = prove_rf_bit(cp, mask, 4)?;
        let b5 = prove_rf_bit(cp, mask, 5)?;
        let or_c = cp.arena_mut().mk_const0(C_OR);
        let cf = mk_c_false(cp.arena_mut());
        let a45 = cp.app2_eq(or_c, b4, b5)?;
        let of_cf = prove_or_f_l(cp, &l, cf)?;
        let o45 = cp.trans(a45, of_cf)?;
        let a35 = cp.app2_eq(or_c, b3, o45)?;
        let o35 = cp.trans(a35, of_cf)?;
        let a25 = cp.app2_eq(or_c, b2, o35)?;
        let o25 = cp.trans(a25, of_cf)?;
        let a15 = cp.app2_eq(or_c, b1, o25)?;
        let o15 = cp.trans(a15, of_cf)?;
        let a05 = cp.app2_eq(or_c, b0, o15)?;
        let o05 = cp.trans(a05, of_cf)?;
        cp.trans(u, o05)
    };

    // Prove ⊢ std_isa (unary op) = mk_std_row(...)
    let prove_std_isa_at = |cp: &mut CombProof<'_>, op: u32| -> Result<Step, CombError> {
        let nat = ty_nat(cp.arena_mut());
        let rty = ty_isa_row(cp.arena_mut());
        let v0 = cp.arena_mut().mk_fvar(0, nat);
        let isa_c = cp.arena_mut().mk_const0(C_STD_ISA);
        let lhs_s = cp.arena_mut().mk_app(isa_c, v0);
        let lam = mk_std_isa_rhs(cp.arena_mut())?;
        let app = cp.arena_mut().mk_app(lam, v0);
        let b_eq = cp.beta_normalize_eq(app)?;
        let (_, _, rhs_s) = cp.arena().dest_eq(b_eq.concl)?;
        let s = cp.arena_mut().mk_eq_typed(rty, lhs_s, rhs_s);
        let uop = mk_unary(cp.arena_mut(), op);
        let mut cur = cp.use_lemma(std_isa_unfold, s, vec![], vec![(0, nat, uop)])?;
        for &(row_op, _, _, _) in std_rows_spec {
            let (_, _, rhs_cur) = cp.arena().dest_eq(cur.concl)?;
            let (f_e, e_tm) = dest_app(cp.arena(), rhs_cur)?;
            let (_, t_tm) = dest_app(cp.arena(), f_e)?;
            let eq_b = prove_unary_eq_bool(cp, &nl, op, row_op)?;
            if op == row_op {
                let red = cond_reduce(cp, rty, eq_b, t_tm, e_tm, true)?;
                return cp.trans(cur, red);
            } else {
                let red = cond_reduce(cp, rty, eq_b, t_tm, e_tm, false)?;
                cur = cp.trans(cur, red)?;
            }
        }
        Ok(cur)
    };

    // Prove ⊢ ¬(bv64_of_nat 0 = bv64_of_nat 1)
    let prove_bv64_zero_neq_one = |cp: &mut CombProof<'_>| -> Result<Step, CombError> {
        let nat = ty_nat(cp.arena_mut());
        let b64 = ty_bv64(cp.arena_mut());
        let nz = mk_nat_zero(cp.arena_mut());
        let one = mk_nat_suc(cp.arena_mut(), nz);
        let z64 = mk_bv64_of_nat(cp.arena_mut(), nz);
        let o64 = mk_bv64_of_nat(cp.arena_mut(), one);
        let hyp = cp.arena_mut().mk_eq_typed(b64, z64, o64);
        let h = cp.assume(hyp);
        let m64 = cp.arena_mut().mk_const0(crate::bv::C_BV64_MOD);
        let rep_c = cp.arena_mut().mk_const0(crate::bv::C_REP_BV64);
        // rep_bv64 (bv64_of_nat n) = n mod bv64_mod
        let ref_rep64 = |cp: &mut CombProof<'_>, n: TermId| -> Result<Step, CombError> {
            let v0 = cp.arena_mut().mk_fvar(0, nat);
            let of0 = mk_bv64_of_nat(cp.arena_mut(), v0);
            let lhs = mk_bv64_rep(cp.arena_mut(), of0);
            let rhs = mk_nat_mod(cp.arena_mut(), v0, m64);
            let s = cp.arena_mut().mk_eq_typed(nat, lhs, rhs);
            cp.use_lemma(bv.bv64.rep_of_nat, s, vec![], vec![(0, nat, n)])
        };
        // 0 < bv64_mod
        let lt_0_m64 = mk_nat_lt(cp.arena_mut(), nz, m64);
        let pos_m64 = cp.ref_thm(bv.bv64.mod_pos, lt_0_m64);
        let mod0 = cp.nat_mod_of_lt(&na, nz, m64, pos_m64)?;
        let rr0 = ref_rep64(cp, nz)?;
        let r0 = cp.trans(rr0, mod0)?;
        // 1 < bv64_mod = pow2 64: from 0 < 64 => ∃d. 1 + d = 64 => 64 = suc d => pow2 64 = bit0(pow2 d) > bit1 0 = 1!
        let n64 = mk_nat_numeral(cp.arena_mut(), 64);
        let pos64 = cp.prove_nat_numeral_pos(&pc, 64)?;
        let u_lt0 = cp.nat_lt_unfold(&na, nz, n64);
        let le_1_64 = cp.eq_mp(u_lt0, pos64)?;
        let u_le1 = cp.nat_le_unfold(&na, one, n64);
        let ex_d = cp.eq_mp(u_le1, le_1_64)?;
        let vd = cp.arena_mut().mk_fvar(60, nat);
        let one_add_d = mk_nat_add(cp.arena_mut(), one, vd);
        let hd_tm = cp.arena_mut().mk_eq_typed(nat, one_add_d, n64);
        let hd = cp.assume(hd_tm);
        // suc 0 + d = suc (0 + d) = suc d => suc d = 64
        let suc_c = cp.arena_mut().mk_const0(C_NAT_SUC);
        let s1 = cp.nat_add_suc_l(&na, nz, vd);
        let az_d = cp.nat_add_zero_l(&na, vd);
        let s2 = cp.app_eq(suc_c, az_d)?;
        let s12 = cp.trans(s1, s2)?;
        let s12_s = cp.sym(s12)?;
        let sd_eq_64 = cp.trans(s12_s, hd)?;
        let p_d = mk_nat_pow2(cp.arena_mut(), vd);
        let pos_pd = ref_pow2_pos(cp, &bv, vd);
        let b10_lt = {
            let v0 = cp.arena_mut().mk_fvar(0, nat);
            let v1 = cp.arena_mut().mk_fvar(1, nat);
            let b1 = crate::godel_switch::mk_nat_bit1(cp.arena_mut(), v0);
            let b0 = crate::godel_switch::mk_nat_bit0(cp.arena_mut(), v1);
            let lt_h = mk_nat_lt(cp.arena_mut(), v0, v1);
            let lt_c_tm = mk_nat_lt(cp.arena_mut(), b1, b0);
            let s = mk_c_imp(cp.arena_mut(), lt_h, lt_c_tm);
            let r = cp.use_lemma(bit1_lt_bit0, s, vec![], vec![(0, nat, nz), (1, nat, p_d)])?;
            cp.mp(&l, r, pos_pd)?
        };
        // bit1 0 = 1, bit0 (pow2 d) = pow2 (suc d) = pow2 64 = bv64_mod
        let b1u = cp.nat_bit1_unfold(&na, nz);
        let az0 = cp.nat_add_zero_l(&na, nz);
        let saz0 = cp.app_eq(suc_c, az0)?;
        let b10_eq_1 = cp.trans(b1u, saz0)?;
        let pow2_c = cp.arena_mut().mk_const0(C_NAT_POW2);
        let p64 = mk_nat_pow2(cp.arena_mut(), n64);
        let m64_eq_p64 = cp.arena_mut().mk_eq_typed(nat, m64, p64);
        let m64_def = cp.ref_thm(bv.bv64.mod_def, m64_eq_p64);
        let p2s = ref_pow2_suc(cp, &bv, vd);
        let p2s_s = cp.sym(p2s)?;
        let p_sd = cp.app_eq(pow2_c, sd_eq_64)?;
        let m64_s = cp.sym(m64_def)?;
        let b0pd_eq_m64 = cp.trans_chain(&[p2s_s, p_sd, m64_s])?;
        let lt_c = cp.arena_mut().mk_const0(C_NAT_LT);
        let lt_rw = cp.app2_eq(lt_c, b10_eq_1, b0pd_eq_m64)?;
        let one_lt_m64_in = cp.eq_mp(lt_rw, b10_lt)?;
        let one_lt_m64 = cp.exists_elim(&l, ex_d, 60, nat, one_lt_m64_in)?;
        let mod1 = cp.nat_mod_of_lt(&na, one, m64, one_lt_m64)?;
        let rr1 = ref_rep64(cp, one)?;
        let r1 = cp.trans(rr1, mod1)?;
        let r0_s = cp.sym(r0)?;
        let rep_h = cp.app_eq(rep_c, h)?;
        let eq01 = cp.trans_chain(&[r0_s, rep_h, r1])?;
        let neq01 = prove_unary_neq(cp, &nl, 0, 1)?;
        let th_f = cp.not_elim(&l, neq01, eq01)?;
        cp.not_intro(&l, hyp, th_f)
    };

    // Helper: evaluate env_regs on a concrete `mk_env_with_secrets` at register `r`
    let eval_secret_env_reg = |cp: &mut CombProof<'_>,
                               env_def_h: Hash,
                               env_cid: u32,
                               secret_regs: &[u32],
                               fl_sec: bool,
                               hp_sec: bool,
                               r: u32|
     -> Result<Step, CombError> {
        let env_ty = ty_ct_env(cp.arena_mut());
        let lbl = ty_label(cp.arena_mut());
        let e_ftys = ct_env_field_tys(cp.arena_mut());
        let e_c = cp.arena_mut().mk_const0(env_cid);
        let rhs_e = mk_env_with_secrets(cp.arena_mut(), secret_regs, fl_sec, hp_sec);
        let e_eq_rhs = cp.arena_mut().mk_eq_typed(env_ty, e_c, rhs_e);
        let e_def = cp.ref_thm(env_def_h, e_eq_rhs);
        // Extract the 4 args of mk_ct_env from rhs_e
        let (f3, eh) = dest_app(cp.arena(), rhs_e)?;
        let (f2, es) = dest_app(cp.arena(), f3)?;
        let (f1, ef) = dest_app(cp.arena(), f2)?;
        let (_, er) = dest_app(cp.arena(), f1)?;
        let er_c = cp.arena_mut().mk_const0(C_ENV_REGS);
        let ur = mk_unary(cp.arena_mut(), r);
        let r_ur = cp.refl(ur)?;
        let p_er = ref_rec_proj_mk(cp, &ct_env_rec, C_MK_CT_ENV, C_ENV_REGS, &e_ftys, 0, &[er, ef, es, eh])?;
        let er_ed = cp.app_eq(er_c, e_def)?;
        let s1 = cp.mk_comb(er_ed, r_ur)?;
        let s2 = cp.mk_comb(p_er, r_ur)?;
        let s3 = cp.beta(er, ur)?;
        let mut cur = cp.trans_chain(&[s1, s2, s3])?;
        for &sr in secret_regs {
            let (_, _, rhs_cur) = cp.arena().dest_eq(cur.concl)?;
            let (fe, e_tm) = dest_app(cp.arena(), rhs_cur)?;
            let (_, t_tm) = dest_app(cp.arena(), fe)?;
            let eq_b = prove_unary_eq_bool(cp, &nl, r, sr)?;
            if r == sr {
                let cr = cond_reduce(cp, lbl, eq_b, t_tm, e_tm, true)?;
                return cp.trans(cur, cr);
            } else {
                let cr = cond_reduce(cp, lbl, eq_b, t_tm, e_tm, false)?;
                cur = cp.trans(cur, cr)?;
            }
        }
        Ok(cur)
    };

    // Helper: evaluate env_flags / env_heap on concrete env
    let eval_secret_env_field = |cp: &mut CombProof<'_>,
                                 env_def_h: Hash,
                                 env_cid: u32,
                                 secret_regs: &[u32],
                                 fl_sec: bool,
                                 hp_sec: bool,
                                 proj_cid: u32,
                                 field_idx: usize|
     -> Result<Step, CombError> {
        let env_ty = ty_ct_env(cp.arena_mut());
        let e_ftys = ct_env_field_tys(cp.arena_mut());
        let e_c = cp.arena_mut().mk_const0(env_cid);
        let rhs_e = mk_env_with_secrets(cp.arena_mut(), secret_regs, fl_sec, hp_sec);
        let e_eq_rhs = cp.arena_mut().mk_eq_typed(env_ty, e_c, rhs_e);
        let e_def = cp.ref_thm(env_def_h, e_eq_rhs);
        let (f3, eh) = dest_app(cp.arena(), rhs_e)?;
        let (f2, es) = dest_app(cp.arena(), f3)?;
        let (f1, ef) = dest_app(cp.arena(), f2)?;
        let (_, er) = dest_app(cp.arena(), f1)?;
        let p_c = cp.arena_mut().mk_const0(proj_cid);
        let proj = ref_rec_proj_mk(cp, &ct_env_rec, C_MK_CT_ENV, proj_cid, &e_ftys, field_idx, &[er, ef, es, eh])?;
        let pe = cp.app_eq(p_c, e_def)?;
        cp.trans(pe, proj)
    };

    // Helper: evaluate `ct_step_leak std_isa ins s` for a concrete single instruction,
    // and evaluate `leak_trace std_isa [ins] s 1` -> `Cons ev Nil`
    let eval_single_instr_leak_trace = |cp: &mut CombProof<'_>,
                                        prog_cid: u32,
                                        prog_def_h: Hash,
                                        ins: TermId,
                                        s_tm: TermId,
                                        ev_step_eq: Step|
     -> Result<Step, CombError> {
        let isa_c = cp.arena_mut().mk_const0(C_STD_ISA);
        let ity = ty_ct_instr(cp.arena_mut());
        let prog_ty = ty_ct_prog(cp.arena_mut());
        let st_ty = ty_ct_state(cp.arena_mut());
        let ev = ty_leak_event(cp.arena_mut());
        let tr_ty = ty_leak_trace(cp.arena_mut());
        let nil_p = mk_nil(cp.arena_mut(), ity);
        let nil_tr = mk_nil(cp.arena_mut(), ev);
        let p_list = mk_cons(cp.arena_mut(), ity, ins, nil_p);
        let p_c = cp.arena_mut().mk_const0(prog_cid);
        let p_eq_l = cp.arena_mut().mk_eq_typed(prog_ty, p_c, p_list);
        let p_def = cp.ref_thm(prog_def_h, p_eq_l);
        let nz = mk_nat_zero(cp.arena_mut());
        let one = mk_nat_suc(cp.arena_mut(), nz);

        let lt_c = cp.arena_mut().mk_const0(C_LEAK_TRACE);
        let r_isa = cp.refl(isa_c)?;
        let r_s = cp.refl(s_tm)?;
        let r_1 = cp.refl(one)?;
        let e1 = cp.app_many_eq(lt_c, &[r_isa, p_def, r_s, r_1])?;
        let e2 = ref_leak_trace_unfold(cp, isa_c, p_list, s_tm, one)?;
        let ec = ref_ct_exec_cons_suc(cp, isa_c, ins, nil_p, s_tm, nz);
        let snd_c = cp.arena_mut().mk_const(C_SND, vec![st_ty, tr_ty]);
        let (_, _, ec_rhs) = cp.arena().dest_eq(ec.concl)?;
        let (ec_p, tr_out) = dest_app(cp.arena(), ec_rhs)?;
        let (_, st_out) = dest_app(cp.arena(), ec_p)?;
        let e3 = cp.app_eq(snd_c, ec)?;
        let e4 = cp.snd_pair(&l, st_ty, tr_ty, st_out, tr_out)?;

        let s1 = mk_ct_step_state(cp.arena_mut(), isa_c, ins, s_tm);
        let nil_ex = ref_ct_exec_nil(cp, isa_c, s1, nz);
        let sn_ex = cp.app_eq(snd_c, nil_ex)?;
        let sp_nil = cp.snd_pair(&l, st_ty, tr_ty, s1, nil_tr)?;
        let r_tr_eq = cp.trans(sn_ex, sp_nil)?;
        let vev = cp.arena_mut().mk_fvar(21, ev);
        let cons_c = cp.arena_mut().mk_const(C_CONS, vec![ev]);
        let r_vev = cp.refl(vev)?;
        let ceq = cp.app2_eq(cons_c, r_vev, r_tr_eq)?;
        let lam_eq = cp.abs(21, ev, ceq)?;
        let oc_c = cp.arena_mut().mk_const(C_OPT_CASE, vec![ev, tr_ty]);
        let e5 = cp.app_many_eq(oc_c, &[ev_step_eq, r_tr_eq, lam_eq])?;

        // opt_case (Some ev_val) Nil (λe. Cons e Nil) = Cons ev_val Nil
        let (_, _, ev_some) = cp.arena().dest_eq(ev_step_eq.concl)?;
        let (_, ev_val) = dest_app(cp.arena(), ev_some)?;
        let c_en = mk_cons(cp.arena_mut(), ev, vev, nil_tr);
        let lam_nil = mk_lam(cp.arena_mut(), 21, ev, c_en);
        let e6 = ref_opt_case_some(cp, &na, ev, tr_ty, ev_val, nil_tr, lam_nil)?;
        let e7 = cp.beta(lam_nil, ev_val)?;
        cp.trans_chain(&[e1, e2, e3, e4, e5, e6, e7])
    };

    // Helper: prove ⊢ low_equiv env_c s1 s2 where s1, s2 are concrete states differing ONLY in secret locations
    let prove_concrete_low_equiv_flags = |cp: &mut CombProof<'_>,
                                          env_def_h: Hash,
                                          env_cid: u32,
                                          s1_args: [TermId; 5],
                                          s2_args: [TermId; 5]|
     -> Result<Step, CombError> {
        // s1 and s2 have identical pc, regs, stack, heap; differ only in flags where env_flags = Secret!
        let nat = ty_nat(cp.arena_mut());
        let lbl = ty_label(cp.arena_mut());
        let env_ty = ty_ct_env(cp.arena_mut());
        let pub_c = mk_lbl_public(cp.arena_mut());
        let sec_c = mk_lbl_secret(cp.arena_mut());
        let b = cp.arena().ty_bool();
        let e_c = cp.arena_mut().mk_const0(env_cid);
        let rhs_e = mk_env_with_secrets(cp.arena_mut(), &[], true, false);
        let e_eq_rhs = cp.arena_mut().mk_eq_typed(env_ty, e_c, rhs_e);
        let e_def = cp.ref_thm(env_def_h, e_eq_rhs);
        let (f3, eh) = dest_app(cp.arena(), rhs_e)?;
        let (f2, es) = dest_app(cp.arena(), f3)?;
        let (f1, ef) = dest_app(cp.arena(), f2)?;
        let (_, er) = dest_app(cp.arena(), f1)?;
        let pc_eq = cp.refl(s1_args[0])?;
        let vr = cp.arena_mut().mk_fvar(70, nat);
        let regs_eq = {
            let er_r = cp.arena_mut().mk_app(er, vr);
            let h_tm = cp.arena_mut().mk_eq_typed(lbl, er_r, pub_c);
            let sr_r = cp.arena_mut().mk_app(s1_args[1], vr);
            let r_eq = cp.refl(sr_r)?;
            let d = cp.disch(&l, h_tm, r_eq)?;
            cp.forall_intro(&l, 70, nat, d)?
        };
        let fl_eq = {
            let h_tm = cp.arena_mut().mk_eq_typed(lbl, sec_c, pub_c);
            let h = cp.assume(h_tm);
            let pns = ref_pub_neq_sec(cp);
            let h_s = cp.sym(h)?;
            let th_f = cp.not_elim(&l, pns, h_s)?;
            let g = cp.arena_mut().mk_eq_typed(b, s1_args[2], s2_args[2]);
            let fe = cp.false_elim(&l, th_f, g)?;
            cp.disch(&l, h_tm, fe)?
        };
        let voff = cp.arena_mut().mk_fvar(71, nat);
        let stk_eq = {
            let es_o = cp.arena_mut().mk_app(es, voff);
            let h_tm = cp.arena_mut().mk_eq_typed(lbl, es_o, pub_c);
            let sk_o = cp.arena_mut().mk_app(s1_args[3], voff);
            let k_eq = cp.refl(sk_o)?;
            let d = cp.disch(&l, h_tm, k_eq)?;
            cp.forall_intro(&l, 71, nat, d)?
        };
        let hp_eq = {
            let h_tm = cp.arena_mut().mk_eq_typed(lbl, eh, pub_c);
            let r_h = cp.refl(s1_args[4])?;
            cp.disch(&l, h_tm, r_h)?
        };
        let leq_raw = assemble_low_equiv(cp, [er, ef, es, eh], s1_args, s2_args, pc_eq, regs_eq, fl_eq, stk_eq, hp_eq)?;
        let st1 = mk_ct_state(cp.arena_mut(), s1_args[0], s1_args[1], s1_args[2], s1_args[3], s1_args[4]);
        let st2 = mk_ct_state(cp.arena_mut(), s2_args[0], s2_args[1], s2_args[2], s2_args[3], s2_args[4]);
        let leq_c = cp.arena_mut().mk_const0(C_LOW_EQUIV);
        let r_s1 = cp.refl(st1)?;
        let r_s2 = cp.refl(st2)?;
        let rw = cp.app_many_eq(leq_c, &[e_def, r_s1, r_s2])?;
        cp.eq_mp_rev(rw, leq_raw)
    };

    // Helper: prove ⊢ low_equiv env_c s1 s2 where s1, s2 differ ONLY at register 1 (which is Secret!)
    let prove_concrete_low_equiv_reg1 = |cp: &mut CombProof<'_>,
                                         env_def_h: Hash,
                                         env_cid: u32,
                                         s1_args: [TermId; 5],
                                         s2_args: [TermId; 5]|
     -> Result<Step, CombError> {
        let nat = ty_nat(cp.arena_mut());
        let b64 = ty_bv64(cp.arena_mut());
        let lbl = ty_label(cp.arena_mut());
        let env_ty = ty_ct_env(cp.arena_mut());
        let pub_c = mk_lbl_public(cp.arena_mut());
        let sec_c = mk_lbl_secret(cp.arena_mut());
        let e_c = cp.arena_mut().mk_const0(env_cid);
        let rhs_e = mk_env_with_secrets(cp.arena_mut(), &[1], false, false);
        let e_eq_rhs = cp.arena_mut().mk_eq_typed(env_ty, e_c, rhs_e);
        let e_def = cp.ref_thm(env_def_h, e_eq_rhs);
        let (f3, eh) = dest_app(cp.arena(), rhs_e)?;
        let (f2, es) = dest_app(cp.arena(), f3)?;
        let (f1, ef) = dest_app(cp.arena(), f2)?;
        let (_, er) = dest_app(cp.arena(), f1)?;
        let pc_eq = cp.refl(s1_args[0])?;
        let vr = cp.arena_mut().mk_fvar(72, nat);
        let u1 = mk_unary(cp.arena_mut(), 1);
        // s1_args[1] = base_regs, s2_args[1] = fn_update base_regs 1 val
        let regs_eq = {
            let er_r = cp.arena_mut().mk_app(er, vr);
            let h_tm = cp.arena_mut().mk_eq_typed(lbl, er_r, pub_c);
            let h = cp.assume(h_tm);
            let r_eq1_tm = cp.arena_mut().mk_eq_typed(nat, vr, u1);
            let r_neq1_tm = mk_c_not(cp.arena_mut(), r_eq1_tm);
            let em = cp.excluded_middle(&l, r_eq1_tm);
            let b_eq = {
                let he = cp.assume(r_eq1_tm);
                let br = cp.beta(er, vr)?;
                let he_t = cp.eq_to_true(&l, he);
                let c_eq = cond_reduce(cp, lbl, he_t, sec_c, pub_c, true)?;
                let br_c = cp.trans(br, c_eq)?;
                let br_cs = cp.sym(br_c)?;
                let sec_eq_pub = cp.trans(br_cs, h)?;
                let pns = ref_pub_neq_sec(cp);
                let sep_s = cp.sym(sec_eq_pub)?;
                let th_f = cp.not_elim(&l, pns, sep_s)?;
                let s1r = cp.arena_mut().mk_app(s1_args[1], vr);
                let s2r = cp.arena_mut().mk_app(s2_args[1], vr);
                let g = cp.arena_mut().mk_eq_typed(b64, s1r, s2r);
                let fe = cp.false_elim(&l, th_f, g)?;
                cp.disch(&l, r_eq1_tm, fe)?
            };
            let b_neq = {
                let hne = cp.assume(r_neq1_tm);
                // s2_args[1] = fn_update base 1 new_val
                let (_, new_v) = dest_app(cp.arena(), s2_args[1])?;
                let diff = ref_fn_update_diff(cp, nat, b64, s1_args[1], u1, new_v, vr, hne)?;
                let diff_s = cp.sym(diff)?;
                cp.disch(&l, r_neq1_tm, diff_s)?
            };
            let out = cp.or_elim(&l, em, b_eq, b_neq)?;
            let d = cp.disch(&l, h_tm, out)?;
            cp.forall_intro(&l, 72, nat, d)?
        };
        let fl_eq = {
            let h_tm = cp.arena_mut().mk_eq_typed(lbl, ef, pub_c);
            let r_f = cp.refl(s1_args[2])?;
            cp.disch(&l, h_tm, r_f)?
        };
        let voff = cp.arena_mut().mk_fvar(73, nat);
        let stk_eq = {
            let es_o = cp.arena_mut().mk_app(es, voff);
            let h_tm = cp.arena_mut().mk_eq_typed(lbl, es_o, pub_c);
            let sk_o = cp.arena_mut().mk_app(s1_args[3], voff);
            let k_eq = cp.refl(sk_o)?;
            let d = cp.disch(&l, h_tm, k_eq)?;
            cp.forall_intro(&l, 73, nat, d)?
        };
        let hp_eq = {
            let h_tm = cp.arena_mut().mk_eq_typed(lbl, eh, pub_c);
            let r_h = cp.refl(s1_args[4])?;
            cp.disch(&l, h_tm, r_h)?
        };
        let leq_raw = assemble_low_equiv(cp, [er, ef, es, eh], s1_args, s2_args, pc_eq, regs_eq, fl_eq, stk_eq, hp_eq)?;
        let st1 = mk_ct_state(cp.arena_mut(), s1_args[0], s1_args[1], s1_args[2], s1_args[3], s1_args[4]);
        let st2 = mk_ct_state(cp.arena_mut(), s2_args[0], s2_args[1], s2_args[2], s2_args[3], s2_args[4]);
        let leq_c = cp.arena_mut().mk_const0(C_LOW_EQUIV);
        let r_s1 = cp.refl(st1)?;
        let r_s2 = cp.refl(st2)?;
        let rw = cp.app_many_eq(leq_c, &[e_def, r_s1, r_s2])?;
        cp.eq_mp_rev(rw, leq_raw)
    };

    // Helper: reduce `isa_is_ct (std_isa op)`, `isa_role_flags (std_isa op)`, `isa_op_id (std_isa op)`
    let std_isa_proj = |cp: &mut CombProof<'_>, op: u32, proj_cid: u32, field_idx: usize| -> Result<Step, CombError> {
        let isa_ftys = isa_row_field_tys(cp.arena_mut());
        let row_eq = prove_std_isa_at(cp, op)?;
        let (_, _, row_tm) = cp.arena().dest_eq(row_eq.concl)?;
        let (f6, a6) = dest_app(cp.arena(), row_tm)?;
        let (f5, a5) = dest_app(cp.arena(), f6)?;
        let (f4, a4) = dest_app(cp.arena(), f5)?;
        let (f3, a3) = dest_app(cp.arena(), f4)?;
        let (f2, a2) = dest_app(cp.arena(), f3)?;
        let (f1, a1) = dest_app(cp.arena(), f2)?;
        let (_, a0) = dest_app(cp.arena(), f1)?;
        let p_c = cp.arena_mut().mk_const0(proj_cid);
        let pm = ref_rec_proj_mk(cp, &isa_row_rec, C_ISA_ROW, proj_cid, &isa_ftys, field_idx, &[a0, a1, a2, a3, a4, a5, a6])?;
        let pr = cp.app_eq(p_c, row_eq)?;
        cp.trans(pr, pm)
    };

    // Helper: reduce `ct_instr` field projections on a concrete `mk_in(...)`
    let instr_proj = |cp: &mut CombProof<'_>, ins: TermId, proj_cid: u32, field_idx: usize| -> Result<Step, CombError> {
        let in_ftys = ct_instr_field_tys(cp.arena_mut());
        let (f7, a7) = dest_app(cp.arena(), ins)?;
        let (f6, a6) = dest_app(cp.arena(), f7)?;
        let (f5, a5) = dest_app(cp.arena(), f6)?;
        let (f4, a4) = dest_app(cp.arena(), f5)?;
        let (f3, a3) = dest_app(cp.arena(), f4)?;
        let (f2, a2) = dest_app(cp.arena(), f3)?;
        let (f1, a1) = dest_app(cp.arena(), f2)?;
        let (_, a0) = dest_app(cp.arena(), f1)?;
        ref_rec_proj_mk(
            cp,
            &ct_instr_rec,
            C_MK_CT_INSTR,
            proj_cid,
            &in_ftys,
            field_idx,
            &[a0, a1, a2, a3, a4, a5, a6, a7],
        )
    };

    // ------------------------------------------------------------------------
    // 10. Negative Control 1: Secret-dependent `Jcc`/`B_COND`
    // ------------------------------------------------------------------------
    let neg_ctrl_secret_branch_violates_ct = admit_factored_thm(core, register_constant_time_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let b = cp.arena().ty_bool();
        let b64 = ty_bv64(cp.arena_mut());
        let ev = ty_leak_event(cp.arena_mut());
        let opt_ev = ty_option(cp.arena_mut(), ev);
        let isa_c = cp.arena_mut().mk_const0(C_STD_ISA);
        let p_c = cp.arena_mut().mk_const0(C_PROG_NEG_BRANCH);
        let e_c = cp.arena_mut().mk_const0(C_ENV_NEG_BRANCH);
        let cts_tm = mk_constant_time_secrets(cp.arena_mut(), isa_c, p_c, e_c);
        let h_cts = cp.assume(cts_tm);

        let nz = mk_nat_zero(cp.arena_mut());
        let one = mk_nat_suc(cp.arena_mut(), nz);
        let z64 = mk_bv64_zero(cp.arena_mut());
        let regs0 = mk_lam(cp.arena_mut(), 80, nat, z64);
        let stk0 = mk_lam(cp.arena_mut(), 81, nat, z64);
        let hp0 = mk_lam(cp.arena_mut(), 82, b64, z64);
        let ct_t = mk_c_true(cp.arena_mut());
        let ct_f = mk_c_false(cp.arena_mut());
        let s1_args = [nz, regs0, ct_t, stk0, hp0];
        let s2_args = [nz, regs0, ct_f, stk0, hp0];
        let s1 = mk_ct_state(cp.arena_mut(), nz, regs0, ct_t, stk0, hp0);
        let s2 = mk_ct_state(cp.arena_mut(), nz, regs0, ct_f, stk0, hp0);

        let leq = prove_concrete_low_equiv_flags(cp, env_neg_branch_def, C_ENV_NEG_BRANCH, s1_args, s2_args)?;
        let u_cts = ref_cts_unfold(cp, isa_c, p_c, e_c)?;
        let cts_b = cp.eq_mp(u_cts, h_cts)?;
        let f_s1 = cp.forall_elim(&l, cts_b, s1)?;
        let f_s12 = cp.forall_elim(&l, f_s1, s2)?;
        let f_1 = cp.forall_elim(&l, f_s12, one)?;
        let tr_eq = cp.mp(&l, f_1, leq)?;

        // Evaluate ct_step_leak std_isa jcc_ins s1 = Some (LeakBranch 0 0) and s2 = Some (LeakBranch 0 1)
        let ins = mk_in(cp.arena_mut(), OP_JCC, 0, 0, 0, 0, false, false, false);
        let isa_ty = ty_isa_table(cp.arena_mut());
        let ity = ty_ct_instr(cp.arena_mut());
        let st_ty = ty_ct_state(cp.arena_mut());
        let s_ftys = ct_state_field_tys(cp.arena_mut());

        let eval_jcc_leak = |cp: &mut CombProof<'_>, s_tm: TermId, s_args: [TermId; 5], fl_val: bool| -> Result<Step, CombError> {
            let u = ref_unfold_3(
                cp,
                ct_step_leak_unfold,
                C_CT_STEP_LEAK,
                [isa_ty, ity, st_ty],
                opt_ev,
                &mk_ct_step_leak_rhs,
                [isa_c, ins, s_tm],
            )?;
            let (_, _, rhs) = cp.arena().dest_eq(u.concl)?;
            let (fe, leak_nc) = dest_app(cp.arena(), rhs)?;
            let (_, leak_ct) = dest_app(cp.arena(), fe)?;
            let (fe2, leak_nm) = dest_app(cp.arena(), leak_nc)?;
            let (_, leak_mem) = dest_app(cp.arena(), fe2)?;

            let op_eq = instr_proj(cp, ins, C_IN_OP, 0)?;
            let isa_op = cp.app_eq(isa_c, op_eq)?;
            let std_jcc = prove_std_isa_at(cp, OP_JCC)?;
            let row_eq = cp.trans(isa_op, std_jcc)?;
            let ct_c = cp.arena_mut().mk_const0(C_ISA_IS_CONSTANT_TIME);
            let rf_c = cp.arena_mut().mk_const0(C_ISA_ROLE_FLAGS);
            let ct_op = cp.app_eq(ct_c, isa_op)?;
            let p_ct = std_isa_proj(cp, OP_JCC, C_ISA_IS_CONSTANT_TIME, 6)?;
            let ct_eq = cp.trans(ct_op, p_ct)?;
            let rf_op = cp.app_eq(rf_c, isa_op)?;
            let p_rf = std_isa_proj(cp, OP_JCC, C_ISA_ROLE_FLAGS, 4)?;
            let rf_eq = cp.trans(rf_op, p_rf)?;
            let jcc_mask = RF_MASK_IS_COND_BRANCH | RF_MASK_READS_FLAGS;
            let mem_c = cp.arena_mut().mk_const0(C_RF_IS_MEM);
            let m_rf = cp.app_eq(mem_c, rf_eq)?;
            let m_bit = prove_rf_bit(cp, jcc_mask, 0)?;
            let is_mem_f = cp.trans(m_rf, m_bit)?;

            let cr1 = cond_reduce(cp, opt_ev, ct_eq, leak_ct, leak_nc, false)?;
            let cr2 = cond_reduce(cp, opt_ev, is_mem_f, leak_mem, leak_nm, false)?;
            let s1_step = cp.trans_chain(&[u, cr1, cr2])?;
            // Unfold ct_step_leak_nonmem
            let (_, _, nm_call) = cp.arena().dest_eq(s1_step.concl)?;
            let (f_fl, fl_used_tm) = dest_app(cp.arena(), nm_call)?;
            let (f_v2, v2_tm) = dest_app(cp.arena(), f_fl)?;
            let (f_v1, v1_tm) = dest_app(cp.arena(), f_v2)?;
            let (f_pc, pc_tm) = dest_app(cp.arena(), f_v1)?;
            let (f_in, _) = dest_app(cp.arena(), f_pc)?;
            let (_, row_tm) = dest_app(cp.arena(), f_in)?;
            let u_nm = {
                let rty = ty_isa_row(cp.arena_mut());
                let v0 = cp.arena_mut().mk_fvar(0, rty);
                let v1 = cp.arena_mut().mk_fvar(1, ity);
                let v2 = cp.arena_mut().mk_fvar(2, nat);
                let v3 = cp.arena_mut().mk_fvar(3, b64);
                let v4 = cp.arena_mut().mk_fvar(4, b64);
                let v5 = cp.arena_mut().mk_fvar(5, b);
                let lhs = mk_ct_step_leak_nonmem(cp.arena_mut(), v0, v1, v2, v3, v4, v5);
                let lam = mk_ct_step_leak_nonmem_rhs(cp.arena_mut())?;
                let app = mk_app_many(cp.arena_mut(), lam, &[v0, v1, v2, v3, v4, v5]);
                let beq = cp.beta_normalize_eq(app)?;
                let (_, _, r_rhs) = cp.arena().dest_eq(beq.concl)?;
                let sch = cp.arena_mut().mk_eq_typed(opt_ev, lhs, r_rhs);
                cp.use_lemma(
                    ct_step_leak_nonmem_unfold,
                    sch,
                    vec![],
                    vec![
                        (0, rty, row_tm),
                        (1, ity, ins),
                        (2, nat, pc_tm),
                        (3, b64, v1_tm),
                        (4, b64, v2_tm),
                        (5, b, fl_used_tm),
                    ],
                )?
            };
            let (_, _, nm_rhs) = cp.arena().dest_eq(u_nm.concl)?;
            let (fe_br, nm_else) = dest_app(cp.arena(), nm_rhs)?;
            let (_, nm_br) = dest_app(cp.arena(), fe_br)?;
            let br_c = cp.arena_mut().mk_const0(C_RF_IS_COND_BRANCH);
            let br_rf = cp.app_eq(br_c, rf_eq)?;
            let br_bit = prove_rf_bit(cp, jcc_mask, 1)?;
            let is_br_t = cp.trans(br_rf, br_bit)?;
            let rfl_c = cp.arena_mut().mk_const0(C_RF_READS_FLAGS);
            let rfl_rf = cp.app_eq(rfl_c, rf_eq)?;
            let rfl_bit = prove_rf_bit(cp, jcc_mask, 6)?;
            let is_rfl_t = cp.trans(rfl_rf, rfl_bit)?;
            let cr3 = cond_reduce(cp, opt_ev, is_br_t, nm_br, nm_else, true)?;
            let s2_step = cp.trans_chain(&[s1_step, u_nm, cr3])?;

            // Reduce pc_tm -> 0, fl_used_tm -> fl_val, imm -> 0
            let p_pc = ref_rec_proj_mk(cp, &ct_state_rec, C_MK_CT_STATE, C_ST_PC, &s_ftys, 0, &s_args)?;
            let p_fl = ref_rec_proj_mk(cp, &ct_state_rec, C_MK_CT_STATE, C_ST_FLAGS, &s_ftys, 2, &s_args)?;
            let st_fl_tm = mk_st_flags(cp.arena_mut(), s_tm);
            let cr_fl = cond_reduce(cp, b, is_rfl_t, st_fl_tm, ct_f, true)?;
            let fl_u_red = cp.trans(cr_fl, p_fl)?;
            let z64_tm = mk_bv64_zero(cp.arena_mut());
            let eq_v1_z = cp.arena_mut().mk_eq_typed(b64, v1_tm, z64_tm);
            let v1_nz = mk_c_not(cp.arena_mut(), eq_v1_z);
            let cr_tk = cond_reduce(cp, b, is_rfl_t, fl_used_tm, v1_nz, true)?;
            let taken_red = cp.trans(cr_tk, fl_u_red)?;
            let p_imm = instr_proj(cp, ins, C_IN_IMM, 4)?;
            let bv64_of_c = cp.arena_mut().mk_const0(crate::bv::C_BV64_OF_NAT);
            let suc_c = cp.arena_mut().mk_const0(C_NAT_SUC);
            let pc64_eq = cp.app_eq(bv64_of_c, p_pc)?;
            let imm64_eq = cp.app_eq(bv64_of_c, p_imm)?;
            let spc_eq = cp.app_eq(suc_c, p_pc)?;
            let spc64_eq = cp.app_eq(bv64_of_c, spc_eq)?;
            let cond64_c = cp.arena_mut().mk_const(C_COND, vec![b64]);
            let t_eq1 = cp.app_many_eq(cond64_c, &[taken_red, imm64_eq, spc64_eq])?;
            let b0 = mk_bv64_of_nat(cp.arena_mut(), nz);
            let b1 = mk_bv64_of_nat(cp.arena_mut(), one);
            let t_eq2 = if fl_val {
                cp.cond_true(&l, b64, b0, b1)?
            } else {
                cp.cond_false(&l, b64, b0, b1)?
            };
            let target_eq = cp.trans(t_eq1, t_eq2)?;
            let lb_c = cp.arena_mut().mk_const0(C_LEAK_BRANCH);
            let some_c = cp.arena_mut().mk_const(crate::godel_switch::C_SOME, vec![ev]);
            let lb_eq = cp.app2_eq(lb_c, pc64_eq, target_eq)?;
            let ev_eq = cp.app_eq(some_c, lb_eq)?;
            let _ = row_eq;
            cp.trans(s2_step, ev_eq)
        };

        let lk1 = eval_jcc_leak(cp, s1, s1_args, true)?;
        let lk2 = eval_jcc_leak(cp, s2, s2_args, false)?;
        let t1 = eval_single_instr_leak_trace(cp, C_PROG_NEG_BRANCH, prog_neg_branch_def, ins, s1, lk1)?;
        let t2 = eval_single_instr_leak_trace(cp, C_PROG_NEG_BRANCH, prog_neg_branch_def, ins, s2, lk2)?;
        let t1_s = cp.sym(t1)?;
        let list_eq = cp.trans_chain(&[t1_s, tr_eq, t2])?;
        let cinj = ref_list_cons_inj(cp, &nl, ev, list_eq)?;
        let head_eq = cp.conj_l(&l, cinj)?;
        let b0 = mk_bv64_of_nat(cp.arena_mut(), nz);
        let b1 = mk_bv64_of_nat(cp.arena_mut(), one);
        let inj_s = {
            let v0 = cp.arena_mut().mk_fvar(0, b64);
            let v1 = cp.arena_mut().mk_fvar(1, b64);
            let v2 = cp.arena_mut().mk_fvar(2, b64);
            let v3 = cp.arena_mut().mk_fvar(3, b64);
            let lb1 = mk_leak_branch(cp.arena_mut(), v0, v1);
            let lb2 = mk_leak_branch(cp.arena_mut(), v2, v3);
            let eq_lb = cp.arena_mut().mk_eq_typed(ev, lb1, lb2);
            let eq02 = cp.arena_mut().mk_eq_typed(b64, v0, v2);
            let eq13 = cp.arena_mut().mk_eq_typed(b64, v1, v3);
            let both = mk_c_and(cp.arena_mut(), eq02, eq13);
            mk_c_imp(cp.arena_mut(), eq_lb, both)
        };
        let inj = cp.use_lemma(leak_branch_inj, inj_s, vec![], vec![(0, b64, b0), (1, b64, b0), (2, b64, b0), (3, b64, b1)])?;
        let pair_eq = cp.mp(&l, inj, head_eq)?;
        let b0_eq_b1 = cp.conj_r(&l, pair_eq)?;
        let neq = prove_bv64_zero_neq_one(cp)?;
        let th_f = cp.not_elim(&l, neq, b0_eq_b1)?;
        cp.not_intro(&l, cts_tm, th_f)
    })?;

    let neg_ctrl_secret_branch_rejected = admit_factored_thm(core, register_constant_time_sigs, |cp| {
        let isa_c = cp.arena_mut().mk_const0(C_STD_ISA);
        let p_c = cp.arena_mut().mk_const0(C_PROG_NEG_BRANCH);
        let e_c = cp.arena_mut().mk_const0(C_ENV_NEG_BRANCH);
        let chk_tm = mk_ct_taint_check(cp.arena_mut(), isa_c, p_c, e_c);
        let h_chk = cp.assume(chk_tm);
        // Directly by soundness + neg_ctrl_secret_branch_violates_ct!
        let isa_ty = ty_isa_table(cp.arena_mut());
        let prog_ty = ty_ct_prog(cp.arena_mut());
        let env_ty = ty_ct_env(cp.arena_mut());
        let snd_s = {
            let a0 = cp.arena_mut().mk_fvar(0, isa_ty);
            let a1 = cp.arena_mut().mk_fvar(1, prog_ty);
            let a2 = cp.arena_mut().mk_fvar(2, env_ty);
            let tc_a = mk_ct_taint_check(cp.arena_mut(), a0, a1, a2);
            let cts_a = mk_constant_time_secrets(cp.arena_mut(), a0, a1, a2);
            mk_c_imp(cp.arena_mut(), tc_a, cts_a)
        };
        let snd = cp.use_lemma(
            ct_taint_check_implies_constant_time,
            snd_s,
            vec![],
            vec![(0, isa_ty, isa_c), (1, prog_ty, p_c), (2, env_ty, e_c)],
        )?;
        let cts = cp.mp(&l, snd, h_chk)?;
        let cts_c = mk_constant_time_secrets(cp.arena_mut(), isa_c, p_c, e_c);
        let not_cts_c = mk_c_not(cp.arena_mut(), cts_c);
        let neg_cts = cp.ref_thm(neg_ctrl_secret_branch_violates_ct, not_cts_c);
        let th_f = cp.not_elim(&l, neg_cts, cts)?;
        cp.not_intro(&l, chk_tm, th_f)
    })?;

    // ------------------------------------------------------------------------
    // 11. Negative Control 2: Secret-indexed `LOAD` (`sbox[secret]`)
    // ------------------------------------------------------------------------
    let neg_ctrl_secret_sbox_violates_ct = admit_factored_thm(core, register_constant_time_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let b = cp.arena().ty_bool();
        let b8 = ty_bv8(cp.arena_mut());
        let b64 = ty_bv64(cp.arena_mut());
        let ev = ty_leak_event(cp.arena_mut());
        let opt_ev = ty_option(cp.arena_mut(), ev);
        let isa_c = cp.arena_mut().mk_const0(C_STD_ISA);
        let p_c = cp.arena_mut().mk_const0(C_PROG_NEG_SBOX);
        let e_c = cp.arena_mut().mk_const0(C_ENV_NEG_SBOX);
        let cts_tm = mk_constant_time_secrets(cp.arena_mut(), isa_c, p_c, e_c);
        let h_cts = cp.assume(cts_tm);

        let nz = mk_nat_zero(cp.arena_mut());
        let one = mk_nat_suc(cp.arena_mut(), nz);
        let b0 = mk_bv64_of_nat(cp.arena_mut(), nz);
        let b1 = mk_bv64_of_nat(cp.arena_mut(), one);
        let regs1 = mk_lam(cp.arena_mut(), 80, nat, b0);
        let regs2 = mk_fn_update(cp.arena_mut(), nat, b64, regs1, one, b1);
        let stk0 = mk_lam(cp.arena_mut(), 81, nat, b0);
        let hp0 = mk_lam(cp.arena_mut(), 82, b64, b0);
        let ct_f = mk_c_false(cp.arena_mut());
        let s1_args = [nz, regs1, ct_f, stk0, hp0];
        let s2_args = [nz, regs2, ct_f, stk0, hp0];
        let s1 = mk_ct_state(cp.arena_mut(), nz, regs1, ct_f, stk0, hp0);
        let s2 = mk_ct_state(cp.arena_mut(), nz, regs2, ct_f, stk0, hp0);

        let leq = prove_concrete_low_equiv_reg1(cp, env_neg_sbox_def, C_ENV_NEG_SBOX, s1_args, s2_args)?;
        let u_cts = ref_cts_unfold(cp, isa_c, p_c, e_c)?;
        let cts_b = cp.eq_mp(u_cts, h_cts)?;
        let f_s1 = cp.forall_elim(&l, cts_b, s1)?;
        let f_s12 = cp.forall_elim(&l, f_s1, s2)?;
        let f_1 = cp.forall_elim(&l, f_s12, one)?;
        let tr_eq = cp.mp(&l, f_1, leq)?;

        let ins = mk_in(cp.arena_mut(), OP_MEM_LOAD, 2, 1, 0, 0, false, false, false);
        let isa_ty = ty_isa_table(cp.arena_mut());
        let ity = ty_ct_instr(cp.arena_mut());
        let st_ty = ty_ct_state(cp.arena_mut());
        let s_ftys = ct_state_field_tys(cp.arena_mut());

        let eval_mem_leak = |cp: &mut CombProof<'_>, s_tm: TermId, s_args: [TermId; 5], v1_eq: Step| -> Result<Step, CombError> {
            let u = ref_unfold_3(
                cp,
                ct_step_leak_unfold,
                C_CT_STEP_LEAK,
                [isa_ty, ity, st_ty],
                opt_ev,
                &mk_ct_step_leak_rhs,
                [isa_c, ins, s_tm],
            )?;
            let (_, _, rhs) = cp.arena().dest_eq(u.concl)?;
            let (fe, leak_nc) = dest_app(cp.arena(), rhs)?;
            let (_, leak_ct) = dest_app(cp.arena(), fe)?;
            let (fe2, leak_nm) = dest_app(cp.arena(), leak_nc)?;
            let (_, leak_mem) = dest_app(cp.arena(), fe2)?;

            let op_eq = instr_proj(cp, ins, C_IN_OP, 0)?;
            let isa_op = cp.app_eq(isa_c, op_eq)?;
            let ct_c = cp.arena_mut().mk_const0(C_ISA_IS_CONSTANT_TIME);
            let rf_c = cp.arena_mut().mk_const0(C_ISA_ROLE_FLAGS);
            let ct_op = cp.app_eq(ct_c, isa_op)?;
            let p_ct = std_isa_proj(cp, OP_MEM_LOAD, C_ISA_IS_CONSTANT_TIME, 6)?;
            let ct_eq = cp.trans(ct_op, p_ct)?;
            let rf_op = cp.app_eq(rf_c, isa_op)?;
            let p_rf = std_isa_proj(cp, OP_MEM_LOAD, C_ISA_ROLE_FLAGS, 4)?;
            let rf_eq = cp.trans(rf_op, p_rf)?;
            let mem_c = cp.arena_mut().mk_const0(C_RF_IS_MEM);
            let m_rf = cp.app_eq(mem_c, rf_eq)?;
            let m_bit = prove_rf_bit(cp, RF_MASK_IS_MEM, 0)?;
            let is_mem_t = cp.trans(m_rf, m_bit)?;
            let cr1 = cond_reduce(cp, opt_ev, ct_eq, leak_ct, leak_nc, false)?;
            let cr2 = cond_reduce(cp, opt_ev, is_mem_t, leak_mem, leak_nm, true)?;
            let s1_step = cp.trans_chain(&[u, cr1, cr2])?;
            let p_pc = ref_rec_proj_mk(cp, &ct_state_rec, C_MK_CT_STATE, C_ST_PC, &s_ftys, 0, &s_args)?;
            let p_stk = instr_proj(cp, ins, C_IN_IS_STACK, 6)?;
            let p_st = instr_proj(cp, ins, C_IN_IS_STORE, 7)?;
            let bv64_of_c = cp.arena_mut().mk_const0(crate::bv::C_BV64_OF_NAT);
            let pc64_eq = cp.app_eq(bv64_of_c, p_pc)?;
            // eff_addr reduces via is_stack = F to v1 -> v1_eq
            let (_, _, lm_some) = cp.arena().dest_eq(s1_step.concl)?;
            let (_, lm_tm) = dest_app(cp.arena(), lm_some)?;
            let (f_w, _) = dest_app(cp.arena(), lm_tm)?;
            let (f_eff, w_tm) = dest_app(cp.arena(), f_w)?;
            let (_, eff_tm) = dest_app(cp.arena(), f_eff)?;
            let (fe_a, e_a) = dest_app(cp.arena(), eff_tm)?;
            let (_, t_a) = dest_app(cp.arena(), fe_a)?;
            let cr_a = cond_reduce(cp, b64, p_stk, t_a, e_a, false)?;
            let eff_eq = cp.trans(cr_a, v1_eq)?;
            let lmem_c = cp.arena_mut().mk_const0(C_LEAK_MEM);
            let some_c = cp.arena_mut().mk_const(crate::godel_switch::C_SOME, vec![ev]);
            let r_w = cp.refl(w_tm)?;
            let lm_eq = cp.app_many_eq(lmem_c, &[pc64_eq, eff_eq, r_w, p_st])?;
            let ev_eq = cp.app_eq(some_c, lm_eq)?;
            cp.trans(s1_step, ev_eq)
        };

        let p_s1 = instr_proj(cp, ins, C_IN_SRC1, 2)?;
        let p_r1 = ref_rec_proj_mk(cp, &ct_state_rec, C_MK_CT_STATE, C_ST_REGS, &s_ftys, 1, &s1_args)?;
        let c_r1 = cp.mk_comb(p_r1, p_s1)?;
        let b_r1 = cp.beta(regs1, one)?;
        let v1_eq1 = cp.trans(c_r1, b_r1)?;
        let p_r2 = ref_rec_proj_mk(cp, &ct_state_rec, C_MK_CT_STATE, C_ST_REGS, &s_ftys, 1, &s2_args)?;
        let c_r2 = cp.mk_comb(p_r2, p_s1)?;
        let fu_r2 = ref_fn_update_same(cp, nat, b64, regs1, one, b1)?;
        let v1_eq2 = cp.trans(c_r2, fu_r2)?;

        let lk1 = eval_mem_leak(cp, s1, s1_args, v1_eq1)?;
        let lk2 = eval_mem_leak(cp, s2, s2_args, v1_eq2)?;
        let t1 = eval_single_instr_leak_trace(cp, C_PROG_NEG_SBOX, prog_neg_sbox_def, ins, s1, lk1)?;
        let t2 = eval_single_instr_leak_trace(cp, C_PROG_NEG_SBOX, prog_neg_sbox_def, ins, s2, lk2)?;
        let t1_s = cp.sym(t1)?;
        let list_eq = cp.trans_chain(&[t1_s, tr_eq, t2])?;
        let cinj = ref_list_cons_inj(cp, &nl, ev, list_eq)?;
        let head_eq = cp.conj_l(&l, cinj)?;
        let n8 = mk_nat_numeral(cp.arena_mut(), 8);
        let w8 = mk_bv8_of_nat(cp.arena_mut(), n8);
        let inj_s = {
            let v0 = cp.arena_mut().mk_fvar(0, b64);
            let v1 = cp.arena_mut().mk_fvar(1, b64);
            let v2 = cp.arena_mut().mk_fvar(2, b8);
            let v3 = cp.arena_mut().mk_fvar(3, b);
            let v4 = cp.arena_mut().mk_fvar(4, b64);
            let v5 = cp.arena_mut().mk_fvar(5, b64);
            let v6 = cp.arena_mut().mk_fvar(6, b8);
            let v7 = cp.arena_mut().mk_fvar(7, b);
            let eq26 = cp.arena_mut().mk_eq_typed(b8, v2, v6);
            let eq37 = cp.arena_mut().mk_eq_typed(b, v3, v7);
            let c3 = mk_c_and(cp.arena_mut(), eq26, eq37);
            let eq15 = cp.arena_mut().mk_eq_typed(b64, v1, v5);
            let c2 = mk_c_and(cp.arena_mut(), eq15, c3);
            let eq04 = cp.arena_mut().mk_eq_typed(b64, v0, v4);
            let c1 = mk_c_and(cp.arena_mut(), eq04, c2);
            let lm1 = mk_leak_mem(cp.arena_mut(), v0, v1, v2, v3);
            let lm2 = mk_leak_mem(cp.arena_mut(), v4, v5, v6, v7);
            let eq_lm = cp.arena_mut().mk_eq_typed(ev, lm1, lm2);
            mk_c_imp(cp.arena_mut(), eq_lm, c1)
        };
        let inj = cp.use_lemma(
            leak_mem_inj,
            inj_s,
            vec![],
            vec![(0, b64, b0), (1, b64, b0), (2, b8, w8), (3, b, ct_f), (4, b64, b0), (5, b64, b1), (6, b8, w8), (7, b, ct_f)],
        )?;
        let tup = cp.mp(&l, inj, head_eq)?;
        let tup_r = cp.conj_r(&l, tup)?;
        let b0_eq_b1 = cp.conj_l(&l, tup_r)?;
        let neq = prove_bv64_zero_neq_one(cp)?;
        let th_f = cp.not_elim(&l, neq, b0_eq_b1)?;
        cp.not_intro(&l, cts_tm, th_f)
    })?;

    let neg_ctrl_secret_sbox_rejected = admit_factored_thm(core, register_constant_time_sigs, |cp| {
        let isa_c = cp.arena_mut().mk_const0(C_STD_ISA);
        let p_c = cp.arena_mut().mk_const0(C_PROG_NEG_SBOX);
        let e_c = cp.arena_mut().mk_const0(C_ENV_NEG_SBOX);
        let chk_tm = mk_ct_taint_check(cp.arena_mut(), isa_c, p_c, e_c);
        let h_chk = cp.assume(chk_tm);
        let isa_ty = ty_isa_table(cp.arena_mut());
        let prog_ty = ty_ct_prog(cp.arena_mut());
        let env_ty = ty_ct_env(cp.arena_mut());
        let snd_s = {
            let a0 = cp.arena_mut().mk_fvar(0, isa_ty);
            let a1 = cp.arena_mut().mk_fvar(1, prog_ty);
            let a2 = cp.arena_mut().mk_fvar(2, env_ty);
            let tc_a = mk_ct_taint_check(cp.arena_mut(), a0, a1, a2);
            let cts_a = mk_constant_time_secrets(cp.arena_mut(), a0, a1, a2);
            mk_c_imp(cp.arena_mut(), tc_a, cts_a)
        };
        let snd = cp.use_lemma(
            ct_taint_check_implies_constant_time,
            snd_s,
            vec![],
            vec![(0, isa_ty, isa_c), (1, prog_ty, p_c), (2, env_ty, e_c)],
        )?;
        let cts = cp.mp(&l, snd, h_chk)?;
        let cts_c = mk_constant_time_secrets(cp.arena_mut(), isa_c, p_c, e_c);
        let not_cts_c = mk_c_not(cp.arena_mut(), cts_c);
        let neg_cts = cp.ref_thm(neg_ctrl_secret_sbox_violates_ct, not_cts_c);
        let th_f = cp.not_elim(&l, neg_cts, cts)?;
        cp.not_intro(&l, chk_tm, th_f)
    })?;

    // ------------------------------------------------------------------------
    // 12. Negative Control 3: Secret `DIV`/`UDIV`
    // ------------------------------------------------------------------------
    let neg_ctrl_secret_div_violates_ct = admit_factored_thm(core, register_constant_time_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let b = cp.arena().ty_bool();
        let b16 = ty_bv16(cp.arena_mut());
        let b64 = ty_bv64(cp.arena_mut());
        let ev = ty_leak_event(cp.arena_mut());
        let opt_ev = ty_option(cp.arena_mut(), ev);
        let isa_c = cp.arena_mut().mk_const0(C_STD_ISA);
        let p_c = cp.arena_mut().mk_const0(C_PROG_NEG_DIV);
        let e_c = cp.arena_mut().mk_const0(C_ENV_NEG_DIV);
        let cts_tm = mk_constant_time_secrets(cp.arena_mut(), isa_c, p_c, e_c);
        let h_cts = cp.assume(cts_tm);

        let nz = mk_nat_zero(cp.arena_mut());
        let one = mk_nat_suc(cp.arena_mut(), nz);
        let two = mk_nat_suc(cp.arena_mut(), one);
        let b0 = mk_bv64_of_nat(cp.arena_mut(), nz);
        let b1 = mk_bv64_of_nat(cp.arena_mut(), one);
        let regs1 = mk_lam(cp.arena_mut(), 80, nat, b0);
        let regs2 = mk_fn_update(cp.arena_mut(), nat, b64, regs1, one, b1);
        let stk0 = mk_lam(cp.arena_mut(), 81, nat, b0);
        let hp0 = mk_lam(cp.arena_mut(), 82, b64, b0);
        let ct_f = mk_c_false(cp.arena_mut());
        let s1_args = [nz, regs1, ct_f, stk0, hp0];
        let s2_args = [nz, regs2, ct_f, stk0, hp0];
        let s1 = mk_ct_state(cp.arena_mut(), nz, regs1, ct_f, stk0, hp0);
        let s2 = mk_ct_state(cp.arena_mut(), nz, regs2, ct_f, stk0, hp0);

        let leq = prove_concrete_low_equiv_reg1(cp, env_neg_div_def, C_ENV_NEG_DIV, s1_args, s2_args)?;
        let u_cts = ref_cts_unfold(cp, isa_c, p_c, e_c)?;
        let cts_b = cp.eq_mp(u_cts, h_cts)?;
        let f_s1 = cp.forall_elim(&l, cts_b, s1)?;
        let f_s12 = cp.forall_elim(&l, f_s1, s2)?;
        let f_1 = cp.forall_elim(&l, f_s12, one)?;
        let tr_eq = cp.mp(&l, f_1, leq)?;

        let ins = mk_in(cp.arena_mut(), OP_DIV, 3, 1, 2, 0, false, false, false);
        let isa_ty = ty_isa_table(cp.arena_mut());
        let ity = ty_ct_instr(cp.arena_mut());
        let st_ty = ty_ct_state(cp.arena_mut());
        let s_ftys = ct_state_field_tys(cp.arena_mut());
        let div_mask = RF_MASK_IS_VARLAT | RF_MASK_WRITES_FLAGS;

        let eval_div_leak = |cp: &mut CombProof<'_>, s_tm: TermId, s_args: [TermId; 5], v1_eq: Step, v2_eq: Step| -> Result<Step, CombError> {
            let u = ref_unfold_3(
                cp,
                ct_step_leak_unfold,
                C_CT_STEP_LEAK,
                [isa_ty, ity, st_ty],
                opt_ev,
                &mk_ct_step_leak_rhs,
                [isa_c, ins, s_tm],
            )?;
            let (_, _, rhs) = cp.arena().dest_eq(u.concl)?;
            let (fe, leak_nc) = dest_app(cp.arena(), rhs)?;
            let (_, leak_ct) = dest_app(cp.arena(), fe)?;
            let (fe2, leak_nm) = dest_app(cp.arena(), leak_nc)?;
            let (_, leak_mem) = dest_app(cp.arena(), fe2)?;

            let op_eq = instr_proj(cp, ins, C_IN_OP, 0)?;
            let isa_op = cp.app_eq(isa_c, op_eq)?;
            let ct_c = cp.arena_mut().mk_const0(C_ISA_IS_CONSTANT_TIME);
            let rf_c = cp.arena_mut().mk_const0(C_ISA_ROLE_FLAGS);
            let opid_c = cp.arena_mut().mk_const0(C_ISA_OP_ID);
            let ct_op = cp.app_eq(ct_c, isa_op)?;
            let p_ct = std_isa_proj(cp, OP_DIV, C_ISA_IS_CONSTANT_TIME, 6)?;
            let ct_eq = cp.trans(ct_op, p_ct)?;
            let rf_op = cp.app_eq(rf_c, isa_op)?;
            let p_rf = std_isa_proj(cp, OP_DIV, C_ISA_ROLE_FLAGS, 4)?;
            let rf_eq = cp.trans(rf_op, p_rf)?;
            let oid_op = cp.app_eq(opid_c, isa_op)?;
            let p_oid = std_isa_proj(cp, OP_DIV, C_ISA_OP_ID, 0)?;
            let opid_eq = cp.trans(oid_op, p_oid)?;
            let mem_c = cp.arena_mut().mk_const0(C_RF_IS_MEM);
            let m_rf = cp.app_eq(mem_c, rf_eq)?;
            let m_bit = prove_rf_bit(cp, div_mask, 0)?;
            let is_mem_f = cp.trans(m_rf, m_bit)?;
            let cr1 = cond_reduce(cp, opt_ev, ct_eq, leak_ct, leak_nc, false)?;
            let cr2 = cond_reduce(cp, opt_ev, is_mem_f, leak_mem, leak_nm, false)?;
            let s1_step = cp.trans_chain(&[u, cr1, cr2])?;
            let (_, _, nm_call) = cp.arena().dest_eq(s1_step.concl)?;
            let (f_fl, fl_used_tm) = dest_app(cp.arena(), nm_call)?;
            let (f_v2, v2_tm) = dest_app(cp.arena(), f_fl)?;
            let (f_v1, v1_tm) = dest_app(cp.arena(), f_v2)?;
            let (f_pc, pc_tm) = dest_app(cp.arena(), f_v1)?;
            let (f_in, _) = dest_app(cp.arena(), f_pc)?;
            let (_, row_tm) = dest_app(cp.arena(), f_in)?;
            let u_nm = {
                let rty = ty_isa_row(cp.arena_mut());
                let v0 = cp.arena_mut().mk_fvar(0, rty);
                let v1 = cp.arena_mut().mk_fvar(1, ity);
                let v2 = cp.arena_mut().mk_fvar(2, nat);
                let v3 = cp.arena_mut().mk_fvar(3, b64);
                let v4 = cp.arena_mut().mk_fvar(4, b64);
                let v5 = cp.arena_mut().mk_fvar(5, b);
                let lhs = mk_ct_step_leak_nonmem(cp.arena_mut(), v0, v1, v2, v3, v4, v5);
                let lam = mk_ct_step_leak_nonmem_rhs(cp.arena_mut())?;
                let app = mk_app_many(cp.arena_mut(), lam, &[v0, v1, v2, v3, v4, v5]);
                let beq = cp.beta_normalize_eq(app)?;
                let (_, _, r_rhs) = cp.arena().dest_eq(beq.concl)?;
                let sch = cp.arena_mut().mk_eq_typed(opt_ev, lhs, r_rhs);
                cp.use_lemma(
                    ct_step_leak_nonmem_unfold,
                    sch,
                    vec![],
                    vec![
                        (0, rty, row_tm),
                        (1, ity, ins),
                        (2, nat, pc_tm),
                        (3, b64, v1_tm),
                        (4, b64, v2_tm),
                        (5, b, fl_used_tm),
                    ],
                )?
            };
            let (_, _, nm_rhs) = cp.arena().dest_eq(u_nm.concl)?;
            let (fe_br, nm_ind_c) = dest_app(cp.arena(), nm_rhs)?;
            let (_, nm_br) = dest_app(cp.arena(), fe_br)?;
            let (fe_ind, nm_vl_c) = dest_app(cp.arena(), nm_ind_c)?;
            let (_, nm_ind) = dest_app(cp.arena(), fe_ind)?;
            let (fe_vl, nm_sys_c) = dest_app(cp.arena(), nm_vl_c)?;
            let (_, nm_vl) = dest_app(cp.arena(), fe_vl)?;
            let br_c = cp.arena_mut().mk_const0(C_RF_IS_COND_BRANCH);
            let br_rf = cp.app_eq(br_c, rf_eq)?;
            let br_bit = prove_rf_bit(cp, div_mask, 1)?;
            let br_f = cp.trans(br_rf, br_bit)?;
            let ind_c = cp.arena_mut().mk_const0(C_RF_IS_INDIRECT_CF);
            let ind_rf = cp.app_eq(ind_c, rf_eq)?;
            let ind_bit = prove_rf_bit(cp, div_mask, 2)?;
            let ind_f = cp.trans(ind_rf, ind_bit)?;
            let vl_c = cp.arena_mut().mk_const0(C_RF_IS_VARLAT);
            let vl_rf = cp.app_eq(vl_c, rf_eq)?;
            let vl_bit = prove_rf_bit(cp, div_mask, 3)?;
            let vl_t = cp.trans(vl_rf, vl_bit)?;
            let cr3 = cond_reduce(cp, opt_ev, br_f, nm_br, nm_ind_c, false)?;
            let cr4 = cond_reduce(cp, opt_ev, ind_f, nm_ind, nm_vl_c, false)?;
            let cr5 = cond_reduce(cp, opt_ev, vl_t, nm_vl, nm_sys_c, true)?;
            let s2_step = cp.trans_chain(&[s1_step, u_nm, cr3, cr4, cr5])?;
            let p_pc = ref_rec_proj_mk(cp, &ct_state_rec, C_MK_CT_STATE, C_ST_PC, &s_ftys, 0, &s_args)?;
            let bv64_of_c = cp.arena_mut().mk_const0(crate::bv::C_BV64_OF_NAT);
            let pc64_eq = cp.app_eq(bv64_of_c, p_pc)?;
            let lvl_c = cp.arena_mut().mk_const0(C_LEAK_VARLAT);
            let some_c = cp.arena_mut().mk_const(crate::godel_switch::C_SOME, vec![ev]);
            let lv_eq = cp.app_many_eq(lvl_c, &[pc64_eq, opid_eq, v1_eq, v2_eq])?;
            let ev_eq = cp.app_eq(some_c, lv_eq)?;
            cp.trans(s2_step, ev_eq)
        };

        let p_s1 = instr_proj(cp, ins, C_IN_SRC1, 2)?;
        let p_s2 = instr_proj(cp, ins, C_IN_SRC2, 3)?;
        let p_r1 = ref_rec_proj_mk(cp, &ct_state_rec, C_MK_CT_STATE, C_ST_REGS, &s_ftys, 1, &s1_args)?;
        let p_r2 = ref_rec_proj_mk(cp, &ct_state_rec, C_MK_CT_STATE, C_ST_REGS, &s_ftys, 1, &s2_args)?;
        let c11 = cp.mk_comb(p_r1, p_s1)?;
        let b11 = cp.beta(regs1, one)?;
        let v1_eq1 = cp.trans(c11, b11)?;
        let c12 = cp.mk_comb(p_r1, p_s2)?;
        let b12 = cp.beta(regs1, two)?;
        let v2_eq1 = cp.trans(c12, b12)?;
        let c21 = cp.mk_comb(p_r2, p_s1)?;
        let fu21 = ref_fn_update_same(cp, nat, b64, regs1, one, b1)?;
        let v1_eq2 = cp.trans(c21, fu21)?;
        let neq21 = prove_unary_neq(cp, &nl, 2, 1)?;
        let c22 = cp.mk_comb(p_r2, p_s2)?;
        let fu22 = ref_fn_update_diff(cp, nat, b64, regs1, one, b1, two, neq21)?;
        let b22 = cp.beta(regs1, two)?;
        let v2_eq2 = cp.trans_chain(&[c22, fu22, b22])?;

        let lk1 = eval_div_leak(cp, s1, s1_args, v1_eq1, v2_eq1)?;
        let lk2 = eval_div_leak(cp, s2, s2_args, v1_eq2, v2_eq2)?;
        let t1 = eval_single_instr_leak_trace(cp, C_PROG_NEG_DIV, prog_neg_div_def, ins, s1, lk1)?;
        let t2 = eval_single_instr_leak_trace(cp, C_PROG_NEG_DIV, prog_neg_div_def, ins, s2, lk2)?;
        let t1_s = cp.sym(t1)?;
        let list_eq = cp.trans_chain(&[t1_s, tr_eq, t2])?;
        let cinj = ref_list_cons_inj(cp, &nl, ev, list_eq)?;
        let head_eq = cp.conj_l(&l, cinj)?;
        let u_div = mk_unary(cp.arena_mut(), OP_DIV);
        let op8 = mk_bv16_of_nat(cp.arena_mut(), u_div);
        let inj_s = {
            let v0 = cp.arena_mut().mk_fvar(0, b64);
            let v1 = cp.arena_mut().mk_fvar(1, b16);
            let v2 = cp.arena_mut().mk_fvar(2, b64);
            let v3 = cp.arena_mut().mk_fvar(3, b64);
            let v4 = cp.arena_mut().mk_fvar(4, b64);
            let v5 = cp.arena_mut().mk_fvar(5, b16);
            let v6 = cp.arena_mut().mk_fvar(6, b64);
            let v7 = cp.arena_mut().mk_fvar(7, b64);
            let eq26 = cp.arena_mut().mk_eq_typed(b64, v2, v6);
            let eq37 = cp.arena_mut().mk_eq_typed(b64, v3, v7);
            let c3 = mk_c_and(cp.arena_mut(), eq26, eq37);
            let eq15 = cp.arena_mut().mk_eq_typed(b16, v1, v5);
            let c2 = mk_c_and(cp.arena_mut(), eq15, c3);
            let eq04 = cp.arena_mut().mk_eq_typed(b64, v0, v4);
            let c1 = mk_c_and(cp.arena_mut(), eq04, c2);
            let lv1 = mk_leak_varlat(cp.arena_mut(), v0, v1, v2, v3);
            let lv2 = mk_leak_varlat(cp.arena_mut(), v4, v5, v6, v7);
            let eq_lv = cp.arena_mut().mk_eq_typed(ev, lv1, lv2);
            mk_c_imp(cp.arena_mut(), eq_lv, c1)
        };
        let inj = cp.use_lemma(
            leak_varlat_inj,
            inj_s,
            vec![],
            vec![(0, b64, b0), (1, b16, op8), (2, b64, b0), (3, b64, b0), (4, b64, b0), (5, b16, op8), (6, b64, b1), (7, b64, b0)],
        )?;
        let tup = cp.mp(&l, inj, head_eq)?;
        let tup1 = cp.conj_r(&l, tup)?;
        let tup2 = cp.conj_r(&l, tup1)?;
        let b0_eq_b1 = cp.conj_l(&l, tup2)?;
        let neq = prove_bv64_zero_neq_one(cp)?;
        let th_f = cp.not_elim(&l, neq, b0_eq_b1)?;
        cp.not_intro(&l, cts_tm, th_f)
    })?;

    let neg_ctrl_secret_div_rejected = admit_factored_thm(core, register_constant_time_sigs, |cp| {
        let isa_c = cp.arena_mut().mk_const0(C_STD_ISA);
        let p_c = cp.arena_mut().mk_const0(C_PROG_NEG_DIV);
        let e_c = cp.arena_mut().mk_const0(C_ENV_NEG_DIV);
        let chk_tm = mk_ct_taint_check(cp.arena_mut(), isa_c, p_c, e_c);
        let h_chk = cp.assume(chk_tm);
        let isa_ty = ty_isa_table(cp.arena_mut());
        let prog_ty = ty_ct_prog(cp.arena_mut());
        let env_ty = ty_ct_env(cp.arena_mut());
        let snd_s = {
            let a0 = cp.arena_mut().mk_fvar(0, isa_ty);
            let a1 = cp.arena_mut().mk_fvar(1, prog_ty);
            let a2 = cp.arena_mut().mk_fvar(2, env_ty);
            let tc_a = mk_ct_taint_check(cp.arena_mut(), a0, a1, a2);
            let cts_a = mk_constant_time_secrets(cp.arena_mut(), a0, a1, a2);
            mk_c_imp(cp.arena_mut(), tc_a, cts_a)
        };
        let snd = cp.use_lemma(
            ct_taint_check_implies_constant_time,
            snd_s,
            vec![],
            vec![(0, isa_ty, isa_c), (1, prog_ty, p_c), (2, env_ty, e_c)],
        )?;
        let cts = cp.mp(&l, snd, h_chk)?;
        let cts_c = mk_constant_time_secrets(cp.arena_mut(), isa_c, p_c, e_c);
        let not_cts_c = mk_c_not(cp.arena_mut(), cts_c);
        let neg_cts = cp.ref_thm(neg_ctrl_secret_div_violates_ct, not_cts_c);
        let th_f = cp.not_elim(&l, neg_cts, cts)?;
        cp.not_intro(&l, chk_tm, th_f)
    })?;

    // ------------------------------------------------------------------------
    // 13. Concrete Heap-Taint Anti-Laundering Rejection (`ct_heap_laundering_rejected`)
    // ------------------------------------------------------------------------
    let ct_heap_laundering_rejected = admit_factored_thm(core, register_constant_time_sigs, |cp| {
        let b = cp.arena().ty_bool();
        let lbl = ty_label(cp.arena_mut());
        let isa_ty = ty_isa_table(cp.arena_mut());
        let ity = ty_ct_instr(cp.arena_mut());
        let prog_ty = ty_ct_prog(cp.arena_mut());
        let env_ty = ty_ct_env(cp.arena_mut());
        let isa_c = cp.arena_mut().mk_const0(C_STD_ISA);
        let p_c = cp.arena_mut().mk_const0(C_PROG_HEAP_LAUNDER);
        let e_c = cp.arena_mut().mk_const0(C_ENV_HEAP_LAUNDER);
        let chk_tm = mk_ct_taint_check(cp.arena_mut(), isa_c, p_c, e_c);
        let h_chk = cp.assume(chk_tm);

        let i1 = mk_in(cp.arena_mut(), OP_MEM_STORE, 0, 0, 1, 0, false, false, true);
        let i2 = mk_in(cp.arena_mut(), OP_MEM_LOAD, 2, 0, 0, 0, false, false, false);
        let i3 = mk_in(cp.arena_mut(), OP_DIV, 3, 2, 0, 0, false, false, false);
        let nil_p = mk_nil(cp.arena_mut(), ity);
        let p3 = mk_cons(cp.arena_mut(), ity, i3, nil_p);
        let p2 = mk_cons(cp.arena_mut(), ity, i2, p3);
        let p1 = mk_cons(cp.arena_mut(), ity, i1, p2);
        let p_eq = cp.arena_mut().mk_eq_typed(prog_ty, p_c, p1);
        let p_def = cp.ref_thm(prog_heap_launder_def, p_eq);
        let tc_c = cp.arena_mut().mk_const0(C_CT_TAINT_CHECK);
        let r_isa = cp.refl(isa_c)?;
        let r_ec = cp.refl(e_c)?;
        let tc_rw = cp.app_many_eq(tc_c, &[r_isa, p_def, r_ec])?;
        let h_p1 = cp.eq_mp(tc_rw, h_chk)?;

        let unpack_tc_cons = |cp: &mut CombProof<'_>, ins: TermId, rest: TermId, env: TermId, th: Step| -> Result<(Step, Step), CombError> {
            let a0 = cp.arena_mut().mk_fvar(0, isa_ty);
            let a1 = cp.arena_mut().mk_fvar(1, ity);
            let a2 = cp.arena_mut().mk_fvar(2, prog_ty);
            let a3 = cp.arena_mut().mk_fvar(3, env_ty);
            let c0 = mk_cons(cp.arena_mut(), ity, a1, a2);
            let lhs = mk_ct_taint_check(cp.arena_mut(), a0, c0, a3);
            let ci = mk_ct_check_instr(cp.arena_mut(), a0, a3, a1);
            let st_a = mk_ct_taint_step(cp.arena_mut(), a0, a3, a1);
            let tr = mk_ct_taint_check(cp.arena_mut(), a0, a2, st_a);
            let rhs = mk_c_and(cp.arena_mut(), ci, tr);
            let s = cp.arena_mut().mk_eq_typed(b, lhs, rhs);
            let u = cp.use_lemma(ct_taint_check_cons, s, vec![], vec![(0, isa_ty, isa_c), (1, ity, ins), (2, prog_ty, rest), (3, env_ty, env)])?;
            let both = cp.eq_mp(u, th)?;
            Ok((cp.conj_l(&l, both)?, cp.conj_r(&l, both)?))
        };

        let env1 = mk_ct_taint_step(cp.arena_mut(), isa_c, e_c, i1);
        let env2 = mk_ct_taint_step(cp.arena_mut(), isa_c, env1, i2);
        let (_, h_p2) = unpack_tc_cons(cp, i1, p2, e_c, h_p1)?;
        let (_, h_p3) = unpack_tc_cons(cp, i2, p3, env1, h_p2)?;
        let (h_chk_div, _) = unpack_tc_cons(cp, i3, nil_p, env2, h_p3)?;

        // By ct_heap_taint_sound, env_regs env2 (in_dst i2) = Secret!
        let op1 = instr_proj(cp, i1, C_IN_OP, 0)?;
        let op2 = instr_proj(cp, i2, C_IN_OP, 0)?;
        let ct_c = cp.arena_mut().mk_const0(C_ISA_IS_CONSTANT_TIME);
        let rf_c = cp.arena_mut().mk_const0(C_ISA_ROLE_FLAGS);
        let mem_c = cp.arena_mut().mk_const0(C_RF_IS_MEM);
        let isa_op1 = cp.app_eq(isa_c, op1)?;
        let h1a = cp.app_eq(ct_c, isa_op1)?;
        let h1b = std_isa_proj(cp, OP_MEM_STORE, C_ISA_IS_CONSTANT_TIME, 6)?;
        let h1 = cp.trans(h1a, h1b)?;
        let rf1a = cp.app_eq(rf_c, isa_op1)?;
        let rf1b = std_isa_proj(cp, OP_MEM_STORE, C_ISA_ROLE_FLAGS, 4)?;
        let rf1 = cp.trans(rf1a, rf1b)?;
        let h2a = cp.app_eq(mem_c, rf1)?;
        let h2b = prove_rf_bit(cp, RF_MASK_IS_MEM, 0)?;
        let h2 = cp.trans(h2a, h2b)?;
        let h3 = instr_proj(cp, i1, C_IN_IS_STACK, 6)?;
        let h4 = instr_proj(cp, i1, C_IN_IS_STORE, 7)?;
        let er_c = cp.arena_mut().mk_const0(C_ENV_REGS);
        let er_ec = mk_env_regs(cp.arena_mut(), e_c);
        let s2_i1 = instr_proj(cp, i1, C_IN_SRC2, 3)?;
        let h5a = cp.app_eq(er_ec, s2_i1)?;
        let h5b = eval_secret_env_reg(cp, env_heap_launder_def, C_ENV_HEAP_LAUNDER, &[1], false, false, 1)?;
        let h5 = cp.trans(h5a, h5b)?;
        let isa_op2 = cp.app_eq(isa_c, op2)?;
        let h6a = cp.app_eq(ct_c, isa_op2)?;
        let h6b = std_isa_proj(cp, OP_MEM_LOAD, C_ISA_IS_CONSTANT_TIME, 6)?;
        let h6 = cp.trans(h6a, h6b)?;
        let rf2a = cp.app_eq(rf_c, isa_op2)?;
        let rf2b = std_isa_proj(cp, OP_MEM_LOAD, C_ISA_ROLE_FLAGS, 4)?;
        let rf2 = cp.trans(rf2a, rf2b)?;
        let h7a = cp.app_eq(mem_c, rf2)?;
        let h7b = prove_rf_bit(cp, RF_MASK_IS_MEM, 0)?;
        let h7 = cp.trans(h7a, h7b)?;
        let h8 = instr_proj(cp, i2, C_IN_IS_STACK, 6)?;
        let h9 = instr_proj(cp, i2, C_IN_IS_STORE, 7)?;

        // Instantiate ct_heap_taint_sound
        let hts_s = {
            let a0 = cp.arena_mut().mk_fvar(0, isa_ty);
            let a1 = cp.arena_mut().mk_fvar(1, env_ty);
            let a2 = cp.arena_mut().mk_fvar(2, ity);
            let a3 = cp.arena_mut().mk_fvar(3, ity);
            let ct_t = mk_c_true(cp.arena_mut());
            let ct_f = mk_c_false(cp.arena_mut());
            let sec_c = mk_lbl_secret(cp.arena_mut());
            let op_a2 = mk_in_op(cp.arena_mut(), a2);
            let rs = cp.arena_mut().mk_app(a0, op_a2);
            let rfs = mk_isa_role_flags(cp.arena_mut(), rs);
            let op_a3 = mk_in_op(cp.arena_mut(), a3);
            let rl = cp.arena_mut().mk_app(a0, op_a3);
            let rfl = mk_isa_role_flags(cp.arena_mut(), rl);
            let c_rs = mk_isa_is_ct(cp.arena_mut(), rs);
            let p1 = cp.arena_mut().mk_eq_typed(b, c_rs, ct_f);
            let m_rfs = mk_rf_pred(cp.arena_mut(), C_RF_IS_MEM, rfs);
            let p2 = cp.arena_mut().mk_eq_typed(b, m_rfs, ct_t);
            let sk_a2 = mk_in_is_stack(cp.arena_mut(), a2);
            let p3 = cp.arena_mut().mk_eq_typed(b, sk_a2, ct_f);
            let st_a2 = mk_in_is_store(cp.arena_mut(), a2);
            let p4 = cp.arena_mut().mk_eq_typed(b, st_a2, ct_t);
            let er_a1 = mk_env_regs(cp.arena_mut(), a1);
            let s2_a2 = mk_in_src2(cp.arena_mut(), a2);
            let l2_a2 = cp.arena_mut().mk_app(er_a1, s2_a2);
            let p5 = cp.arena_mut().mk_eq_typed(lbl, l2_a2, sec_c);
            let c_rl = mk_isa_is_ct(cp.arena_mut(), rl);
            let p6 = cp.arena_mut().mk_eq_typed(b, c_rl, ct_f);
            let m_rfl = mk_rf_pred(cp.arena_mut(), C_RF_IS_MEM, rfl);
            let p7 = cp.arena_mut().mk_eq_typed(b, m_rfl, ct_t);
            let sk_a3 = mk_in_is_stack(cp.arena_mut(), a3);
            let p8 = cp.arena_mut().mk_eq_typed(b, sk_a3, ct_f);
            let st_a3 = mk_in_is_store(cp.arena_mut(), a3);
            let p9 = cp.arena_mut().mk_eq_typed(b, st_a3, ct_f);
            let e1 = mk_ct_taint_step(cp.arena_mut(), a0, a1, a2);
            let e2 = mk_ct_taint_step(cp.arena_mut(), a0, e1, a3);
            let eh_e1 = mk_env_heap(cp.arena_mut(), e1);
            let g1 = cp.arena_mut().mk_eq_typed(lbl, eh_e1, sec_c);
            let er_e2 = mk_env_regs(cp.arena_mut(), e2);
            let dst_a3 = mk_in_dst(cp.arena_mut(), a3);
            let er_d3 = cp.arena_mut().mk_app(er_e2, dst_a3);
            let g2 = cp.arena_mut().mk_eq_typed(lbl, er_d3, sec_c);
            let mut acc = mk_c_and(cp.arena_mut(), g1, g2);
            for &p in [p1, p2, p3, p4, p5, p6, p7, p8, p9].iter().rev() {
                acc = mk_c_imp(cp.arena_mut(), p, acc);
            }
            acc
        };
        let hts = cp.use_lemma(
            ct_heap_taint_sound,
            hts_s,
            vec![],
            vec![(0, isa_ty, isa_c), (1, env_ty, e_c), (2, ity, i1), (3, ity, i2)],
        )?;
        let hts_res = cp.mp_many(&l, hts, &[h1, h2, h3, h4, h5, h6, h7, h8, h9])?;
        let r2_sec_dst = cp.conj_r(&l, hts_res)?;
        let dst2_eq = instr_proj(cp, i2, C_IN_DST, 1)?;
        let er_env2 = mk_env_regs(cp.arena_mut(), env2);
        let er_d2 = cp.app_eq(er_env2, dst2_eq)?;
        let er_d2_s = cp.sym(er_d2)?;
        let r2_sec = cp.trans(er_d2_s, r2_sec_dst)?;

        // Meanwhile h_chk_div requires env_regs env2 (in_src1 i3) = Public, i.e., env_regs env2 2 = Public!
        let u_chk = ref_unfold_3(
            cp,
            ct_check_instr_unfold,
            C_CT_CHECK_INSTR,
            [isa_ty, env_ty, ity],
            b,
            &mk_ct_check_instr_rhs,
            [isa_c, env2, i3],
        )?;
        let (_, _, rhs) = cp.arena().dest_eq(u_chk.concl)?;
        let (fe, chk_nc) = dest_app(cp.arena(), rhs)?;
        let (_, chk_ct) = dest_app(cp.arena(), fe)?;
        let (fe2, chk_nm) = dest_app(cp.arena(), chk_nc)?;
        let (_, chk_mem) = dest_app(cp.arena(), fe2)?;
        let op3 = instr_proj(cp, i3, C_IN_OP, 0)?;
        let div_mask = RF_MASK_IS_VARLAT | RF_MASK_WRITES_FLAGS;
        let isa_op3 = cp.app_eq(isa_c, op3)?;
        let ct3a = cp.app_eq(ct_c, isa_op3)?;
        let ct3b = std_isa_proj(cp, OP_DIV, C_ISA_IS_CONSTANT_TIME, 6)?;
        let ct3_f = cp.trans(ct3a, ct3b)?;
        let rf3a = cp.app_eq(rf_c, isa_op3)?;
        let rf3b = std_isa_proj(cp, OP_DIV, C_ISA_ROLE_FLAGS, 4)?;
        let rf3 = cp.trans(rf3a, rf3b)?;
        let mem3a = cp.app_eq(mem_c, rf3)?;
        let mem3b = prove_rf_bit(cp, div_mask, 0)?;
        let mem3_f = cp.trans(mem3a, mem3b)?;
        let cr_c1 = cond_reduce(cp, b, ct3_f, chk_ct, chk_nc, false)?;
        let cr_c2 = cond_reduce(cp, b, mem3_f, chk_mem, chk_nm, false)?;
        let chk_eq = cp.trans_chain(&[u_chk, cr_c1, cr_c2])?;
        let chk_conj = cp.eq_mp(chk_eq, h_chk_div)?;
        let s1_pub = cp.conj_l(&l, chk_conj)?;
        let src1_i3 = instr_proj(cp, i3, C_IN_SRC1, 2)?;
        let er_s1 = cp.app_eq(er_env2, src1_i3)?;
        let er_s1_s = cp.sym(er_s1)?;
        let r2_pub = cp.trans(er_s1_s, s1_pub)?;
        let r2_pub_s = cp.sym(r2_pub)?;
        let pub_eq_sec = cp.trans(r2_pub_s, r2_sec)?;
        let _ = er_c;
        let pns = ref_pub_neq_sec(cp);
        let th_f = cp.not_elim(&l, pns, pub_eq_sec)?;
        cp.not_intro(&l, chk_tm, th_f)
    })?;

    // ------------------------------------------------------------------------
    // 14. Positive Witness 1: Branchless `CMOVcc`/`CSEL` Secret Select
    // ------------------------------------------------------------------------
    let prove_ct_instr_ok = |cp: &mut CombProof<'_>, env: TermId, ins: TermId, op: u32, rf_mask: u8| -> Result<Step, CombError> {
        let b = cp.arena().ty_bool();
        let isa_ty = ty_isa_table(cp.arena_mut());
        let env_ty = ty_ct_env(cp.arena_mut());
        let ity = ty_ct_instr(cp.arena_mut());
        let isa_c = cp.arena_mut().mk_const0(C_STD_ISA);
        let u = ref_unfold_3(
            cp,
            ct_check_instr_unfold,
            C_CT_CHECK_INSTR,
            [isa_ty, env_ty, ity],
            b,
            &mk_ct_check_instr_rhs,
            [isa_c, env, ins],
        )?;
        let (_, _, rhs) = cp.arena().dest_eq(u.concl)?;
        let (fe, chk_nc) = dest_app(cp.arena(), rhs)?;
        let (_, chk_ct) = dest_app(cp.arena(), fe)?;
        let op_eq = instr_proj(cp, ins, C_IN_OP, 0)?;
        let isa_op = cp.app_eq(isa_c, op_eq)?;
        let ct_c = cp.arena_mut().mk_const0(C_ISA_IS_CONSTANT_TIME);
        let rf_c = cp.arena_mut().mk_const0(C_ISA_ROLE_FLAGS);
        let ct_a = cp.app_eq(ct_c, isa_op)?;
        let ct_b = std_isa_proj(cp, op, C_ISA_IS_CONSTANT_TIME, 6)?;
        let ct_t = cp.trans(ct_a, ct_b)?;
        let rf_a = cp.app_eq(rf_c, isa_op)?;
        let rf_b = std_isa_proj(cp, op, C_ISA_ROLE_FLAGS, 4)?;
        let rf_eq = cp.trans(rf_a, rf_b)?;
        let leak_c = cp.arena_mut().mk_const0(C_RF_HAS_LEAK_ROLE);
        let nl_a = cp.app_eq(leak_c, rf_eq)?;
        let nl_b = prove_rf_no_leak(cp, rf_mask)?;
        let no_leak_f = cp.trans(nl_a, nl_b)?;
        let not_c = cp.arena_mut().mk_const0(C_NOT);
        let cr_ct = cond_reduce(cp, b, ct_t, chk_ct, chk_nc, true)?;
        let not_nl = cp.app_eq(not_c, no_leak_f)?;
        let nf_t = prove_not_false_eq_true(cp, &l)?;
        let chk_t = cp.trans_chain(&[u, cr_ct, not_nl, nf_t])?;
        let tr_th = cp.truth(&l);
        cp.eq_mp_rev(chk_t, tr_th)
    };

    let fold_tc_cons = |cp: &mut CombProof<'_>, ins: TermId, rest: TermId, env: TermId, h_i: Step, h_r: Step| -> Result<Step, CombError> {
        let b = cp.arena().ty_bool();
        let isa_ty = ty_isa_table(cp.arena_mut());
        let env_ty = ty_ct_env(cp.arena_mut());
        let ity = ty_ct_instr(cp.arena_mut());
        let prog_ty = ty_ct_prog(cp.arena_mut());
        let isa_c = cp.arena_mut().mk_const0(C_STD_ISA);
        let a0 = cp.arena_mut().mk_fvar(0, isa_ty);
        let a1 = cp.arena_mut().mk_fvar(1, ity);
        let a2 = cp.arena_mut().mk_fvar(2, prog_ty);
        let a3 = cp.arena_mut().mk_fvar(3, env_ty);
        let c0 = mk_cons(cp.arena_mut(), ity, a1, a2);
        let lhs = mk_ct_taint_check(cp.arena_mut(), a0, c0, a3);
        let ci = mk_ct_check_instr(cp.arena_mut(), a0, a3, a1);
        let st_a = mk_ct_taint_step(cp.arena_mut(), a0, a3, a1);
        let tr = mk_ct_taint_check(cp.arena_mut(), a0, a2, st_a);
        let rhs = mk_c_and(cp.arena_mut(), ci, tr);
        let s = cp.arena_mut().mk_eq_typed(b, lhs, rhs);
        let u = cp.use_lemma(ct_taint_check_cons, s, vec![], vec![(0, isa_ty, isa_c), (1, ity, ins), (2, prog_ty, rest), (3, env_ty, env)])?;
        let both = cp.conj(&l, h_i, h_r)?;
        cp.eq_mp_rev(u, both)
    };

    let fold_tc_nil = |cp: &mut CombProof<'_>, env: TermId| -> Result<Step, CombError> {
        let b = cp.arena().ty_bool();
        let isa_ty = ty_isa_table(cp.arena_mut());
        let env_ty = ty_ct_env(cp.arena_mut());
        let ity = ty_ct_instr(cp.arena_mut());
        let isa_c = cp.arena_mut().mk_const0(C_STD_ISA);
        let nil_p = mk_nil(cp.arena_mut(), ity);
        let a0 = cp.arena_mut().mk_fvar(0, isa_ty);
        let a1 = cp.arena_mut().mk_fvar(1, env_ty);
        let lhs = mk_ct_taint_check(cp.arena_mut(), a0, nil_p, a1);
        let tt = mk_c_true(cp.arena_mut());
        let s = cp.arena_mut().mk_eq_typed(b, lhs, tt);
        let u = cp.use_lemma(ct_taint_check_nil, s, vec![], vec![(0, isa_ty, isa_c), (1, env_ty, env)])?;
        let tr_th = cp.truth(&l);
        cp.eq_mp_rev(u, tr_th)
    };

    let pos_witness_cmov_taint_ok = admit_factored_thm(core, register_constant_time_sigs, |cp| {
        let ity = ty_ct_instr(cp.arena_mut());
        let prog_ty = ty_ct_prog(cp.arena_mut());
        let isa_c = cp.arena_mut().mk_const0(C_STD_ISA);
        let p_c = cp.arena_mut().mk_const0(C_PROG_POS_CMOV);
        let e_c = cp.arena_mut().mk_const0(C_ENV_POS_CMOV);
        let i1 = mk_in(cp.arena_mut(), OP_CMP, 0, 1, 2, 0, false, false, false);
        let i2 = mk_in(cp.arena_mut(), OP_CMOV, 4, 2, 3, 0, false, false, false);
        let nil_p = mk_nil(cp.arena_mut(), ity);
        let p2 = mk_cons(cp.arena_mut(), ity, i2, nil_p);
        let p1 = mk_cons(cp.arena_mut(), ity, i1, p2);

        let e1 = mk_ct_taint_step(cp.arena_mut(), isa_c, e_c, i1);
        let e2 = mk_ct_taint_step(cp.arena_mut(), isa_c, e1, i2);
        let ok1 = prove_ct_instr_ok(cp, e_c, i1, OP_CMP, RF_MASK_WRITES_FLAGS)?;
        let ok2 = prove_ct_instr_ok(cp, e1, i2, OP_CMOV, RF_MASK_READS_FLAGS)?;
        let ok_nil = fold_tc_nil(cp, e2)?;
        let ok_p2 = fold_tc_cons(cp, i2, nil_p, e1, ok2, ok_nil)?;
        let ok_p1 = fold_tc_cons(cp, i1, p2, e_c, ok1, ok_p2)?;

        let p_eq = cp.arena_mut().mk_eq_typed(prog_ty, p_c, p1);
        let p_def = cp.ref_thm(prog_pos_cmov_def, p_eq);
        let tc_c = cp.arena_mut().mk_const0(C_CT_TAINT_CHECK);
        let r_isa = cp.refl(isa_c)?;
        let r_ec = cp.refl(e_c)?;
        let tc_rw = cp.app_many_eq(tc_c, &[r_isa, p_def, r_ec])?;
        cp.eq_mp_rev(tc_rw, ok_p1)
    })?;

    let pos_witness_cmov_constant_time = admit_factored_thm(core, register_constant_time_sigs, |cp| {
        let isa_ty = ty_isa_table(cp.arena_mut());
        let prog_ty = ty_ct_prog(cp.arena_mut());
        let env_ty = ty_ct_env(cp.arena_mut());
        let isa_c = cp.arena_mut().mk_const0(C_STD_ISA);
        let p_c = cp.arena_mut().mk_const0(C_PROG_POS_CMOV);
        let e_c = cp.arena_mut().mk_const0(C_ENV_POS_CMOV);
        let tc_c_tm = mk_ct_taint_check(cp.arena_mut(), isa_c, p_c, e_c);
        let ok = cp.ref_thm(pos_witness_cmov_taint_ok, tc_c_tm);
        let snd_s = {
            let a0 = cp.arena_mut().mk_fvar(0, isa_ty);
            let a1 = cp.arena_mut().mk_fvar(1, prog_ty);
            let a2 = cp.arena_mut().mk_fvar(2, env_ty);
            let tc_a = mk_ct_taint_check(cp.arena_mut(), a0, a1, a2);
            let cts_a = mk_constant_time_secrets(cp.arena_mut(), a0, a1, a2);
            mk_c_imp(cp.arena_mut(), tc_a, cts_a)
        };
        let snd = cp.use_lemma(
            ct_taint_check_implies_constant_time,
            snd_s,
            vec![],
            vec![(0, isa_ty, isa_c), (1, prog_ty, p_c), (2, env_ty, e_c)],
        )?;
        cp.mp(&l, snd, ok)
    })?;

    // ------------------------------------------------------------------------
    // 15. Positive Witness 2: ARX Quarter-Round (`ADD`/`XOR`/`ROR`) with
    //     Fixed Public `[RSP+off]` Stack Spills & Self-Zeroing `XOR r5, r5`
    // ------------------------------------------------------------------------
    let pos_witness_arx_qr_taint_ok = admit_factored_thm(core, register_constant_time_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let b = cp.arena().ty_bool();
        let lbl = ty_label(cp.arena_mut());
        let isa_ty = ty_isa_table(cp.arena_mut());
        let env_ty = ty_ct_env(cp.arena_mut());
        let ity = ty_ct_instr(cp.arena_mut());
        let prog_ty = ty_ct_prog(cp.arena_mut());
        let e_ftys = ct_env_field_tys(cp.arena_mut());
        let isa_c = cp.arena_mut().mk_const0(C_STD_ISA);
        let p_c = cp.arena_mut().mk_const0(C_PROG_POS_ARX_QR);
        let e_c = cp.arena_mut().mk_const0(C_ENV_POS_ARX_QR);

        let i1 = mk_in(cp.arena_mut(), OP_ADD, 1, 1, 2, 0, false, false, false);
        let i2 = mk_in(cp.arena_mut(), OP_XOR, 4, 4, 1, 0, false, false, false);
        let i3 = mk_in(cp.arena_mut(), OP_ROR, 4, 4, 0, 32, false, false, false);
        let i4 = mk_in(cp.arena_mut(), OP_MEM_STORE, 0, 0, 4, 0, false, true, true);
        let i5 = mk_in(cp.arena_mut(), OP_XOR, 5, 5, 5, 0, true, false, false);
        let i6 = mk_in(cp.arena_mut(), OP_MEM_LOAD, 4, 0, 0, 0, false, true, false);
        let i7 = mk_in(cp.arena_mut(), OP_ADD, 3, 3, 4, 0, false, false, false);
        let i8 = mk_in(cp.arena_mut(), OP_XOR, 2, 2, 3, 0, false, false, false);
        let i9 = mk_in(cp.arena_mut(), OP_ROR, 2, 2, 0, 24, false, false, false);

        let nil_p = mk_nil(cp.arena_mut(), ity);
        let p9 = mk_cons(cp.arena_mut(), ity, i9, nil_p);
        let p8 = mk_cons(cp.arena_mut(), ity, i8, p9);
        let p7 = mk_cons(cp.arena_mut(), ity, i7, p8);
        let p6 = mk_cons(cp.arena_mut(), ity, i6, p7);
        let p5 = mk_cons(cp.arena_mut(), ity, i5, p6);
        let p4 = mk_cons(cp.arena_mut(), ity, i4, p5);
        let p3 = mk_cons(cp.arena_mut(), ity, i3, p4);
        let p2 = mk_cons(cp.arena_mut(), ity, i2, p3);
        let p1 = mk_cons(cp.arena_mut(), ity, i1, p2);

        let e0 = e_c;
        let e1 = mk_ct_taint_step(cp.arena_mut(), isa_c, e0, i1);
        let e2 = mk_ct_taint_step(cp.arena_mut(), isa_c, e1, i2);
        let e3 = mk_ct_taint_step(cp.arena_mut(), isa_c, e2, i3);
        let e4 = mk_ct_taint_step(cp.arena_mut(), isa_c, e3, i4);
        let e5 = mk_ct_taint_step(cp.arena_mut(), isa_c, e4, i5);
        let e6 = mk_ct_taint_step(cp.arena_mut(), isa_c, e5, i6);
        let e7 = mk_ct_taint_step(cp.arena_mut(), isa_c, e6, i7);
        let e8 = mk_ct_taint_step(cp.arena_mut(), isa_c, e7, i8);
        let e9 = mk_ct_taint_step(cp.arena_mut(), isa_c, e8, i9);

        // Helper: track `env_regs env 0 = Public` across a CT=true instruction whose dst != 0
        let preserve_r0_ct = |cp: &mut CombProof<'_>, env: TermId, ins: TermId, op: u32, dst_id: u32, r0_pub: Step| -> Result<Step, CombError> {
            let u = ref_unfold_3(
                cp,
                ct_taint_step_unfold,
                C_CT_TAINT_STEP,
                [isa_ty, env_ty, ity],
                env_ty,
                &mk_ct_taint_step_rhs,
                [isa_c, env, ins],
            )?;
            let (_, _, rhs) = cp.arena().dest_eq(u.concl)?;
            let (fe, e_nc) = dest_app(cp.arena(), rhs)?;
            let (_, e_ct) = dest_app(cp.arena(), fe)?;
            let op_eq = instr_proj(cp, ins, C_IN_OP, 0)?;
            let isa_op = cp.app_eq(isa_c, op_eq)?;
            let ct_c = cp.arena_mut().mk_const0(C_ISA_IS_CONSTANT_TIME);
            let ct_a = cp.app_eq(ct_c, isa_op)?;
            let ct_b = std_isa_proj(cp, op, C_ISA_IS_CONSTANT_TIME, 6)?;
            let ct_t = cp.trans(ct_a, ct_b)?;
            let cr_ct = cond_reduce(cp, env_ty, ct_t, e_ct, e_nc, true)?;
            let step_eq = cp.trans(u, cr_ct)?;
            let (f3, eh) = dest_app(cp.arena(), e_ct)?;
            let (f2, es) = dest_app(cp.arena(), f3)?;
            let (f1, ef) = dest_app(cp.arena(), f2)?;
            let (_, er_u) = dest_app(cp.arena(), f1)?;
            let er_c = cp.arena_mut().mk_const0(C_ENV_REGS);
            let u0 = mk_unary(cp.arena_mut(), 0);
            let r_u0 = cp.refl(u0)?;
            let p_er = ref_rec_proj_mk(cp, &ct_env_rec, C_MK_CT_ENV, C_ENV_REGS, &e_ftys, 0, &[er_u, ef, es, eh])?;
            let (_, dst_lbl) = dest_app(cp.arena(), er_u)?;
            let p_dst = instr_proj(cp, ins, C_IN_DST, 1)?;
            let neq_0_dst = {
                let neq_u = prove_unary_neq(cp, &nl, 0, dst_id)?;
                let eq_c = cp.arena_mut().mk_const(holw_core::hol::CONST_EQ, vec![nat]);
                let not_c = cp.arena_mut().mk_const0(C_NOT);
                let eq_rw = cp.app2_eq(eq_c, r_u0, p_dst)?;
                let rw = cp.app_eq(not_c, eq_rw)?;
                cp.eq_mp_rev(rw, neq_u)?
            };
            let er_env = mk_env_regs(cp.arena_mut(), env);
            let dst_in = mk_in_dst(cp.arena_mut(), ins);
            let diff = ref_fn_update_diff(cp, nat, lbl, er_env, dst_in, dst_lbl, u0, neq_0_dst)?;
            let er_st = cp.app_eq(er_c, step_eq)?;
            let er_st0 = cp.mk_comb(er_st, r_u0)?;
            let p_er0 = cp.mk_comb(p_er, r_u0)?;
            cp.trans_chain(&[er_st0, p_er0, diff, r0_pub])
        };

        // Track `env_regs env 0 = Public` across stack store i4 (`env_regs` unchanged!)
        let preserve_r0_stk_store = |cp: &mut CombProof<'_>, env: TermId, ins: TermId, r0_pub: Step| -> Result<Step, CombError> {
            let u = ref_unfold_3(
                cp,
                ct_taint_step_unfold,
                C_CT_TAINT_STEP,
                [isa_ty, env_ty, ity],
                env_ty,
                &mk_ct_taint_step_rhs,
                [isa_c, env, ins],
            )?;
            let (_, _, rhs) = cp.arena().dest_eq(u.concl)?;
            let (f1, e_nc) = dest_app(cp.arena(), rhs)?;
            let (_, e_ct) = dest_app(cp.arena(), f1)?;
            let (f2, e_nm) = dest_app(cp.arena(), e_nc)?;
            let (_, e_mem) = dest_app(cp.arena(), f2)?;
            let (f3, e_hp) = dest_app(cp.arena(), e_mem)?;
            let (_, e_stk) = dest_app(cp.arena(), f3)?;
            let (f4, e_sld) = dest_app(cp.arena(), e_stk)?;
            let (_, e_sst) = dest_app(cp.arena(), f4)?;
            let op_eq = instr_proj(cp, ins, C_IN_OP, 0)?;
            let isa_op = cp.app_eq(isa_c, op_eq)?;
            let ct_c = cp.arena_mut().mk_const0(C_ISA_IS_CONSTANT_TIME);
            let rf_c = cp.arena_mut().mk_const0(C_ISA_ROLE_FLAGS);
            let mem_c = cp.arena_mut().mk_const0(C_RF_IS_MEM);
            let ct_a = cp.app_eq(ct_c, isa_op)?;
            let ct_b = std_isa_proj(cp, OP_MEM_STORE, C_ISA_IS_CONSTANT_TIME, 6)?;
            let ct_f = cp.trans(ct_a, ct_b)?;
            let rf_a = cp.app_eq(rf_c, isa_op)?;
            let rf_b = std_isa_proj(cp, OP_MEM_STORE, C_ISA_ROLE_FLAGS, 4)?;
            let rf_eq = cp.trans(rf_a, rf_b)?;
            let m_a = cp.app_eq(mem_c, rf_eq)?;
            let m_b = prove_rf_bit(cp, RF_MASK_IS_MEM, 0)?;
            let mem_t = cp.trans(m_a, m_b)?;
            let stk_t = instr_proj(cp, ins, C_IN_IS_STACK, 6)?;
            let st_t = instr_proj(cp, ins, C_IN_IS_STORE, 7)?;
            let cr1 = cond_reduce(cp, env_ty, ct_f, e_ct, e_nc, false)?;
            let cr2 = cond_reduce(cp, env_ty, mem_t, e_mem, e_nm, true)?;
            let cr3 = cond_reduce(cp, env_ty, stk_t, e_stk, e_hp, true)?;
            let cr4 = cond_reduce(cp, env_ty, st_t, e_sst, e_sld, true)?;
            let step_eq = cp.trans_chain(&[u, cr1, cr2, cr3, cr4])?;
            let (g3, eh) = dest_app(cp.arena(), e_sst)?;
            let (g2, es) = dest_app(cp.arena(), g3)?;
            let (g1, ef) = dest_app(cp.arena(), g2)?;
            let (_, er) = dest_app(cp.arena(), g1)?;
            let er_c = cp.arena_mut().mk_const0(C_ENV_REGS);
            let u0 = mk_unary(cp.arena_mut(), 0);
            let r_u0 = cp.refl(u0)?;
            let p_er = ref_rec_proj_mk(cp, &ct_env_rec, C_MK_CT_ENV, C_ENV_REGS, &e_ftys, 0, &[er, ef, es, eh])?;
            let er_st = cp.app_eq(er_c, step_eq)?;
            let er_st0 = cp.mk_comb(er_st, r_u0)?;
            let p_er0 = cp.mk_comb(p_er, r_u0)?;
            cp.trans_chain(&[er_st0, p_er0, r0_pub])
        };

        // Helper: check a memory op (OP_MEM_STORE or OP_MEM_LOAD) whose address reg is r0 = Public
        let prove_mem_r0_ok = |cp: &mut CombProof<'_>, env: TermId, ins: TermId, op: u32, r0_pub: Step| -> Result<Step, CombError> {
            let u = ref_unfold_3(
                cp,
                ct_check_instr_unfold,
                C_CT_CHECK_INSTR,
                [isa_ty, env_ty, ity],
                b,
                &mk_ct_check_instr_rhs,
                [isa_c, env, ins],
            )?;
            let (_, _, rhs) = cp.arena().dest_eq(u.concl)?;
            let (fe, chk_nc) = dest_app(cp.arena(), rhs)?;
            let (_, chk_ct) = dest_app(cp.arena(), fe)?;
            let (fe2, chk_nm) = dest_app(cp.arena(), chk_nc)?;
            let (_, chk_mem) = dest_app(cp.arena(), fe2)?;
            let op_eq = instr_proj(cp, ins, C_IN_OP, 0)?;
            let isa_op = cp.app_eq(isa_c, op_eq)?;
            let ct_c = cp.arena_mut().mk_const0(C_ISA_IS_CONSTANT_TIME);
            let rf_c = cp.arena_mut().mk_const0(C_ISA_ROLE_FLAGS);
            let mem_c = cp.arena_mut().mk_const0(C_RF_IS_MEM);
            let ct_a = cp.app_eq(ct_c, isa_op)?;
            let ct_b = std_isa_proj(cp, op, C_ISA_IS_CONSTANT_TIME, 6)?;
            let ct_f = cp.trans(ct_a, ct_b)?;
            let rf_a = cp.app_eq(rf_c, isa_op)?;
            let rf_b = std_isa_proj(cp, op, C_ISA_ROLE_FLAGS, 4)?;
            let rf_eq = cp.trans(rf_a, rf_b)?;
            let m_a = cp.app_eq(mem_c, rf_eq)?;
            let m_b = prove_rf_bit(cp, RF_MASK_IS_MEM, 0)?;
            let mem_t = cp.trans(m_a, m_b)?;
            let cr1 = cond_reduce(cp, b, ct_f, chk_ct, chk_nc, false)?;
            let cr2 = cond_reduce(cp, b, mem_t, chk_mem, chk_nm, true)?;
            let chk_eq = cp.trans_chain(&[u, cr1, cr2])?;
            let s1_eq = instr_proj(cp, ins, C_IN_SRC1, 2)?;
            let er_env = mk_env_regs(cp.arena_mut(), env);
            let er_s1 = cp.app_eq(er_env, s1_eq)?;
            let s1_pub = cp.trans(er_s1, r0_pub)?;
            cp.eq_mp_rev(chk_eq, s1_pub)
        };

        let r0_e0 = eval_secret_env_reg(cp, env_pos_arx_qr_def, C_ENV_POS_ARX_QR, &[1, 2, 3, 4, 5], false, false, 0)?;
        let r0_e1 = preserve_r0_ct(cp, e0, i1, OP_ADD, 1, r0_e0)?;
        let r0_e2 = preserve_r0_ct(cp, e1, i2, OP_XOR, 4, r0_e1)?;
        let r0_e3 = preserve_r0_ct(cp, e2, i3, OP_ROR, 4, r0_e2)?;
        let r0_e4 = preserve_r0_stk_store(cp, e3, i4, r0_e3)?;
        let r0_e5 = preserve_r0_ct(cp, e4, i5, OP_XOR, 5, r0_e4)?;

        let ok1 = prove_ct_instr_ok(cp, e0, i1, OP_ADD, RF_MASK_WRITES_FLAGS)?;
        let ok2 = prove_ct_instr_ok(cp, e1, i2, OP_XOR, RF_MASK_WRITES_FLAGS)?;
        let ok3 = prove_ct_instr_ok(cp, e2, i3, OP_ROR, RF_MASK_WRITES_FLAGS)?;
        let ok4 = prove_mem_r0_ok(cp, e3, i4, OP_MEM_STORE, r0_e3)?;
        let ok5 = prove_ct_instr_ok(cp, e4, i5, OP_XOR, RF_MASK_WRITES_FLAGS)?;
        let ok6 = prove_mem_r0_ok(cp, e5, i6, OP_MEM_LOAD, r0_e5)?;
        let ok7 = prove_ct_instr_ok(cp, e6, i7, OP_ADD, RF_MASK_WRITES_FLAGS)?;
        let ok8 = prove_ct_instr_ok(cp, e7, i8, OP_XOR, RF_MASK_WRITES_FLAGS)?;
        let ok9 = prove_ct_instr_ok(cp, e8, i9, OP_ROR, RF_MASK_WRITES_FLAGS)?;

        let mut acc = fold_tc_nil(cp, e9)?;
        acc = fold_tc_cons(cp, i9, nil_p, e8, ok9, acc)?;
        acc = fold_tc_cons(cp, i8, p9, e7, ok8, acc)?;
        acc = fold_tc_cons(cp, i7, p8, e6, ok7, acc)?;
        acc = fold_tc_cons(cp, i6, p7, e5, ok6, acc)?;
        acc = fold_tc_cons(cp, i5, p6, e4, ok5, acc)?;
        acc = fold_tc_cons(cp, i4, p5, e3, ok4, acc)?;
        acc = fold_tc_cons(cp, i3, p4, e2, ok3, acc)?;
        acc = fold_tc_cons(cp, i2, p3, e1, ok2, acc)?;
        acc = fold_tc_cons(cp, i1, p2, e0, ok1, acc)?;

        let p_eq = cp.arena_mut().mk_eq_typed(prog_ty, p_c, p1);
        let p_def = cp.ref_thm(prog_pos_arx_qr_def, p_eq);
        let tc_c = cp.arena_mut().mk_const0(C_CT_TAINT_CHECK);
        let r_isa = cp.refl(isa_c)?;
        let r_ec = cp.refl(e_c)?;
        let tc_rw = cp.app_many_eq(tc_c, &[r_isa, p_def, r_ec])?;
        cp.eq_mp_rev(tc_rw, acc)
    })?;

    let pos_witness_arx_qr_constant_time = admit_factored_thm(core, register_constant_time_sigs, |cp| {
        let isa_ty = ty_isa_table(cp.arena_mut());
        let prog_ty = ty_ct_prog(cp.arena_mut());
        let env_ty = ty_ct_env(cp.arena_mut());
        let isa_c = cp.arena_mut().mk_const0(C_STD_ISA);
        let p_c = cp.arena_mut().mk_const0(C_PROG_POS_ARX_QR);
        let e_c = cp.arena_mut().mk_const0(C_ENV_POS_ARX_QR);
        let tc_c_tm = mk_ct_taint_check(cp.arena_mut(), isa_c, p_c, e_c);
        let ok = cp.ref_thm(pos_witness_arx_qr_taint_ok, tc_c_tm);
        let snd_s = {
            let a0 = cp.arena_mut().mk_fvar(0, isa_ty);
            let a1 = cp.arena_mut().mk_fvar(1, prog_ty);
            let a2 = cp.arena_mut().mk_fvar(2, env_ty);
            let tc_a = mk_ct_taint_check(cp.arena_mut(), a0, a1, a2);
            let cts_a = mk_constant_time_secrets(cp.arena_mut(), a0, a1, a2);
            mk_c_imp(cp.arena_mut(), tc_a, cts_a)
        };
        let snd = cp.use_lemma(
            ct_taint_check_implies_constant_time,
            snd_s,
            vec![],
            vec![(0, isa_ty, isa_c), (1, prog_ty, p_c), (2, env_ty, e_c)],
        )?;
        cp.mp(&l, snd, ok)
    })?;

    let _ = eval_secret_env_field;

    Ok(ConstantTimeHashes {
        bv,
        bv16_mod_def,
        bv16_mod_pos,
        bv16_is_rep_def,
        bv16_is_rep_unfold,
        bv16_bij,
        bv16_of_nat_def,
        bv16_of_nat_unfold,
        bv16_zero_def,
        label_enum,
        label_join_def,
        label_join_unfold,
        label_le_def,
        label_le_unfold,
        label_join_public_l,
        label_join_secret_l,
        label_join_public_r,
        label_join_secret_r,
        label_join_comm,
        label_join_assoc,
        label_join_idem,
        label_join_eq_public_iff,
        bit0_lt_bit0,
        bit1_lt_bit0,
        bit_at_zero,
        bit_at_bit0_zero,
        bit_at_bit1_zero,
        bit_at_bit0_suc,
        bit_at_bit1_suc,
        rf_is_mem_def,
        rf_is_mem_unfold,
        rf_is_cond_branch_def,
        rf_is_cond_branch_unfold,
        rf_is_indirect_cf_def,
        rf_is_indirect_cf_unfold,
        rf_is_varlat_def,
        rf_is_varlat_unfold,
        rf_is_syscall_def,
        rf_is_syscall_unfold,
        rf_is_trap_def,
        rf_is_trap_unfold,
        rf_reads_flags_def,
        rf_reads_flags_unfold,
        rf_writes_flags_def,
        rf_writes_flags_unfold,
        rf_has_leak_role_def,
        rf_has_leak_role_unfold,
        isa_row_rec,
        isa_row_wf_def,
        isa_row_wf_unfold,
        leak_event_rec,
        leak_branch_def,
        leak_branch_unfold,
        leak_mem_def,
        leak_mem_unfold,
        leak_varlat_def,
        leak_varlat_unfold,
        leak_syscall_def,
        leak_syscall_unfold,
        leak_trap_def,
        leak_trap_unfold,
        leak_branch_inj,
        leak_mem_inj,
        leak_varlat_inj,
        leak_syscall_inj,
        leak_branch_neq_mem,
        leak_branch_neq_varlat,
        leak_mem_neq_varlat,
        ct_state_rec,
        ct_env_rec,
        ct_instr_rec,
        fn_update_def,
        fn_update_unfold,
        fn_update_same,
        fn_update_diff,
        alu_sem_def,
        alu_sem_unfold,
        flags_sem_def,
        flags_sem_unfold,
        low_equiv_def,
        low_equiv_unfold,
        ct_env_le_def,
        ct_env_le_unfold,
        ct_env_le_refl,
        low_equiv_weaken,
        ct_step_leak_nonmem_def,
        ct_step_leak_nonmem_unfold,
        ct_step_pc_nonmem_def,
        ct_step_pc_nonmem_unfold,
        ct_step_state_def,
        ct_step_state_unfold,
        ct_step_leak_def,
        ct_step_leak_unfold,
        ct_exec_def,
        ct_exec_unfold,
        ct_exec_nil,
        ct_exec_cons_zero,
        ct_exec_cons_suc,
        ct_exec_state_def,
        ct_exec_state_unfold,
        leak_trace_def,
        leak_trace_unfold,
        constant_time_secrets_def,
        constant_time_secrets_unfold,
        ct_with_post_def,
        ct_with_post_unfold,
        ct_check_instr_def,
        ct_check_instr_unfold,
        ct_taint_step_def,
        ct_taint_step_unfold,
        ct_taint_check_def,
        ct_taint_check_unfold,
        ct_taint_check_nil,
        ct_taint_check_cons,
        ct_taint_final_def,
        ct_taint_final_unfold,
        ct_taint_final_nil,
        ct_taint_final_cons,
        ct_repeat_def,
        ct_repeat_unfold,
        ct_repeat_zero,
        ct_repeat_suc,
        ct_call_prog_def,
        ct_call_prog_unfold,
        ct_step_sound,
        ct_with_post_implies_ct,
        ct_with_post_weaken,
        ct_taint_check_sound_full,
        ct_taint_check_implies_constant_time,
        ct_exec_append_le,
        ct_exec_append_add,
        ct_seq_with_post,
        ct_seq,
        ct_for_public_bound,
        ct_call,
        ct_heap_taint_sound,
        ct_self_zero_public,
        std_isa_def,
        std_isa_unfold,
        prog_neg_branch_def,
        env_neg_branch_def,
        prog_neg_sbox_def,
        env_neg_sbox_def,
        prog_neg_div_def,
        env_neg_div_def,
        prog_heap_launder_def,
        env_heap_launder_def,
        prog_pos_cmov_def,
        env_pos_cmov_def,
        prog_pos_arx_qr_def,
        env_pos_arx_qr_def,
        neg_ctrl_secret_branch_violates_ct,
        neg_ctrl_secret_branch_rejected,
        neg_ctrl_secret_sbox_violates_ct,
        neg_ctrl_secret_sbox_rejected,
        neg_ctrl_secret_div_violates_ct,
        neg_ctrl_secret_div_rejected,
        ct_heap_laundering_rejected,
        pos_witness_cmov_taint_ok,
        pos_witness_cmov_constant_time,
        pos_witness_arx_qr_taint_ok,
        pos_witness_arx_qr_constant_time,
    })
}
